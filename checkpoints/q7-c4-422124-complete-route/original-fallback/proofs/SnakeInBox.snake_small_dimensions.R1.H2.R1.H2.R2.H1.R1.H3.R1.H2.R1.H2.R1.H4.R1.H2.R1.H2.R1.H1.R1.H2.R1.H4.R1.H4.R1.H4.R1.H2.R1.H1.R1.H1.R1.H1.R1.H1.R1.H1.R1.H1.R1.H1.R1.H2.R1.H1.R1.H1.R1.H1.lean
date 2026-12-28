import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2076024 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315234853) (lf 14966989007) (lf 2023655)) (node (lf 112711552966797) (lf 1466419) (lf 14967087323) (lf 3277083)) (node (lf 87971199107208) (lf 68723570810925) (lf 1892455) (lf 3244383)) (node (lf 125905424130181) (lf 15369609413) (lf 1648379043718479918) (lf 1490998))) (node (node (lf 11074117765) (lf 7449485359) (lf 14027448465) (lf 16846119099)) (node (lf 7674638256168252833928) (lf 32988906012708) (lf 1135028616763637916) (lf 3162411)) (node (lf 4093878285) (lf 106115557073053) (lf 1908841) (lf 3244399)) (node (lf 10847144907794660253702) (lf 15503777927) (lf 508967238281003088) (lf 100067638165556))) (node (node (lf 11208417415) (lf 16040452239) (lf 6107619411) (lf 16040845503)) (node (lf 434201) (lf 531458844581478422) (lf 6510329936) (lf 3244349)) (node (lf 53330676293649) (lf 1432179870104240174) (lf 132506789404841) (lf 100065222246416)) (node (lf 22542605918217) (lf 745549) (lf 1007715) (lf 125357211287616))) (node (node (lf 84122371432581) (lf 62126769446929) (lf 9076798002144061571270) (lf 3178761)) (node (lf 10256777044238822162438) (lf 12819341499) (lf 15436906723) (lf 3211591)) (node (lf 1351717) (lf 35738289143856) (lf 13429788191944442740780) (lf 126454038577176)) (node (lf 1044928033423917192) (lf 14832738501) (lf 2056419) (lf 138553901154406)))) (node (node (node (lf 1204357) (lf 11879686309) (lf 16040845519) (lf 16577781943)) (node (lf 113811198713999) (lf 3691405331) (lf 14698569883) (lf 3326241)) (node (lf 972865490711134344) (lf 95509714830349899919622172) (lf 61029808136231) (lf 3342687)) (node (lf 1026915284316102788) (lf 125358017388676) (lf 132507192058031) (lf 1867876))) (node (node (lf 1543577607) (lf 4228243471) (lf 16174948557) (lf 68727664902204)) (node (lf 3422740499) (lf 134152566751396) (lf 1576312652513886286) (lf 3309867)) (node (lf 8117414157133615939724) (lf 139100905971885) (lf 7584161895) (lf 3252619)) (node (lf 127005338443943) (lf 14027382981) (lf 508966138500743216) (lf 126455917625396))) (node (node (lf 1122313) (lf 62125695688745) (lf 14698569875) (lf 137454927200446)) (node (lf 434181) (lf 1107989974220161174) (lf 6510215200) (lf 3211583)) (node (lf 88521223381137) (lf 12953575611) (lf 15638241449) (lf 126453501706256)) (node (lf 26940786647049) (lf 1794253) (lf 811059) (lf 123159664394326))) (node (node (lf 10268778629) (lf 132503030849705) (lf 9076798002144061472918) (lf 3178765)) (node (lf 118207768879239) (lf 1548349) (lf 59930430971973) (lf 3342663)) (node (lf 55528894308389) (lf 106115691421857) (lf 139104396091597) (lf 92369446043676)) (node (lf 483373) (lf 15906480269) (lf 1859763) (lf 483373)))) (node (node (node (lf 2483101701) (lf 11611185293) (lf 62128917192783) (lf 8389615675)) (node (lf 2951623176328392572936) (lf 12148170899) (lf 123709890977949) (lf 3260709)) (node (lf 120409073885339) (lf 106115557187741) (lf 4353927054535982366758) (lf 3309923)) (node (lf 25841275035655) (lf 56630687883271) (lf 16040911055) (lf 98967321215016))) (node (node (lf 2617434119) (lf 11879702695) (lf 16175079633) (lf 139105067180221)) (node (lf 945853788618670227) (lf 34638307680295) (lf 123710025162959) (lf 3244337)) (node (lf 35736342732825) (lf 9298023808194401697948) (lf 62129454227497) (lf 3277179)) (node (lf 100617059360903) (lf 14564237449) (lf 1085498367919587504) (lf 117659958689846))) (node (node (lf 22541666230281) (lf 35737416605737) (lf 1761367) (lf 3187075)) (node (lf 47830433718291) (lf 4228358203) (lf 1013431976714764448) (lf 3326271)) (node (lf 123705863938193) (lf 12819325111) (lf 68727060930661) (lf 1245208)) (node (lf 468396903785332744) (lf 5436448837) (lf 2056437) (lf 125359358771296))) (node (node (lf 11342585993) (lf 132503030833321) (lf 14564384921) (lf 3293455)) (node (lf 819738705199775878) (lf 68723570860085) (lf 468429893160960036) (lf 3293515)) (node (lf 10773348923201055662084) (lf 106115624304800) (lf 139104127590573) (lf 117658213859356)) (node (lf 1532077) (lf 6376005711) (lf 16980549813) (lf 1532077)))) (node (node (node (lf 4630814725) (lf 8707709976289488437388) (lf 12396644407632502292496) (lf 16980599003)) (node (lf 7674566190327676371080) (lf 1482805) (lf 139103322218653) (lf 3227943)) (node (lf 2214830107) (lf 139100906021021) (lf 9076870068535266394278) (lf 3178861)) (node (lf 56627600613383) (lf 15503843527) (lf 1974385) (lf 125355600674856))) (node (node (lf 10134560903) (lf 12819226791) (lf 1728595) (lf 1139548161054572732)) (node (lf 434195) (lf 279253416822489110) (lf 14967038159) (lf 3277107)) (node (lf 53330676293661) (lf 35738356244535) (lf 132506789404901) (lf 85771570872336)) (node (lf 1035923583082487942) (lf 1044953874094915720) (lf 1085497268139327664) (lf 131953610063926))) (node (node (lf 9731907719) (lf 62126769446957) (lf 531472590289027094) (lf 3260675)) (node (lf 47832446984211) (lf 4228341787) (lf 1859683) (lf 3227973)) (node (lf 123708011454617) (lf 35738356260897) (lf 68726792429645) (lf 105563317338136)) (node (lf 97318121808009) (lf 14027432133) (lf 2056439) (lf 126459138850916))) (node (node (lf 95117487743109) (lf 132504104607913) (lf 8255168603) (lf 3293461)) (node (lf 1677910025) (lf 68723839311925) (lf 8707908163813707907236) (lf 3260753)) (node (lf 95119098552453) (lf 1613893) (lf 1957999) (lf 131951865233436)) (node (lf 3288703013) (lf 5302181903) (lf 974903) (lf 3288703013))))) (node (node (node (node (lf 155655) (lf 4094009357) (lf 16040730831) (lf 2023639)) (node (lf 918828892453732493) (lf 3691421747) (lf 14832853147) (lf 3178785)) (node (lf 972865490711134344) (lf 68723570810909) (lf 57731273252903) (lf 3277151)) (node (lf 99517413499013) (lf 13758931077) (lf 1648378493358686254) (lf 1572928))) (node (node (lf 13221798021) (lf 4228243495) (lf 132506252353743) (lf 2072701)) (node (lf 1204243) (lf 103366241173668) (lf 1826911) (lf 3195179)) (node (lf 270233571774644236) (lf 139101174472877) (lf 62129454243941) (lf 3285391)) (node (lf 10847144912193109417990) (lf 127008023109831) (lf 508967238281003056) (lf 105565196386356))) (node (node (lf 13355901063) (lf 1450033) (lf 5839151123) (lf 137455464202462)) (node (lf 3557007365) (lf 105015642742935) (lf 53332622835744) (lf 3277117)) (node (lf 10625612834976674545680) (lf 1432179870104207406) (lf 15638257833) (lf 105562780467216)) (node (lf 57727112241189) (lf 745551) (lf 1007699) (lf 126456722931776))) (node (node (lf 92918464454789) (lf 91882494649641645491191824) (lf 8191327264458147414166) (lf 3211529)) (node (lf 100615582834835) (lf 12685107355) (lf 1876069) (lf 3227975)) (node (lf 29140078370853) (lf 35738289143840) (lf 139104396091621) (lf 131951596797976)) (node (lf 1044931881915957384) (lf 15906480325) (lf 2056403) (lf 138554572243056)))) (node (node (node (lf 1204359) (lf 12685025453) (lf 16040714383) (lf 16577650871)) (node (lf 113261375774854) (lf 11289668611578937106450) (lf 16846119067) (lf 3178789)) (node (lf 118757994471560) (lf 95509714816837451367415836) (lf 4353927054535982596166) (lf 3162467)) (node (lf 1026919682631049348) (lf 1630279) (lf 16175194319) (lf 1884262))) (node (node (lf 2617319431) (lf 7449600047) (lf 14027432081) (lf 8389607484)) (node (lf 10403111059) (lf 1098981675319574692) (lf 1576312102422495310) (lf 3326251)) (node (lf 990895282651873420) (lf 139100905971869) (lf 62129454243881) (lf 3187075)) (node (lf 100616656707719) (lf 14564335815) (lf 132507192107217) (lf 131953475846196))) (node (node (lf 22541129293831) (lf 35737416622097) (lf 119861130453138) (lf 135255903944894)) (node (lf 10182836931263069306884) (lf 1107986125593821334) (lf 123709890896033) (lf 3244351)) (node (lf 106113677893785) (lf 106115691372719) (lf 16175145129) (lf 131951059927056)) (node (lf 57727112224777) (lf 1794255) (lf 679987) (lf 125358687682646))) (node (node (lf 11342520453) (lf 132504104607919) (lf 9076798001593970114710) (lf 3244301)) (node (lf 118209782161559) (lf 35738222026805) (lf 59930162274341) (lf 3162443)) (node (lf 55528088969221) (lf 106115557105825) (lf 139104396091565) (lf 98966515908636)) (node (lf 483375) (lf 8707854109071898083468) (lf 1728691) (lf 483375)))) (node (node (node (lf 4630585349) (lf 15906218149) (lf 62128917192781) (lf 8255135803)) (node (lf 2951695233922430500872) (lf 12550856883) (lf 139103053766813) (lf 3309861)) (node (lf 119859250954395) (lf 139101174472891) (lf 131407277777063) (lf 3342691)) (node (lf 56628003282983) (lf 1468220762757849094) (lf 16040911023) (lf 100066832859176))) (node (node (lf 4764917767) (lf 12819243183) (lf 15101206673) (lf 139104127525053)) (node (lf 204819) (lf 34638307680279) (lf 15101321431) (lf 3309873)) (node (lf 53328528777241) (lf 9298023808194401632412) (lf 7047258153) (lf 3309947)) (node (lf 127005875364007) (lf 1044953874766020804) (lf 8892402629997261095088) (lf 123157516910646))) (node (node (lf 9739988966106397196292) (lf 26941055115281) (lf 52232641372183) (lf 3195139)) (node (lf 30238247673863) (lf 4094124083) (lf 1013431976714698912) (lf 3350935)) (node (lf 123708011454621) (lf 12819292335) (lf 62129722662957) (lf 92369177608216)) (node (lf 468400752277372936) (lf 7315529805) (lf 2007267) (lf 126458870415456))) (node (node (lf 11342651529) (lf 132504104607917) (lf 15101272217) (lf 3178773)) (node (lf 963853893275631750) (lf 68723570860061) (lf 130307766132933) (lf 3342667)) (node (lf 10773348927599102173188) (lf 869299194305052832) (lf 1080994217999302828) (lf 123155772080156)) (node (lf 1532079) (lf 7449747535) (lf 16443547829) (lf 1532079)))) (node (node (node (lf 9463472261) (lf 1433647) (lf 12396716465226540220432) (lf 16980598971)) (node (lf 7674638247921714299016) (lf 4094074931) (lf 139103053652125) (lf 3260711)) (node (lf 1946378253) (lf 106115557138605) (lf 9076843046387410583718) (lf 3309933)) (node (lf 56628540203047) (lf 13893165191) (lf 62129856946225) (lf 126455112319016))) (node (node (lf 11208302727) (lf 11745419407) (lf 712787) (lf 1139548160517701820)) (node (lf 3557007385) (lf 531458844581576742) (lf 1008928926708973774) (lf 3309875)) (node (lf 35736342700049) (lf 35738356211759) (lf 15638257893) (lf 1179664)) (node (lf 1035927981531652230) (lf 1044953874766020744) (lf 1007735) (lf 138550679928886))) (node (node (lf 92919001325703) (lf 35737416572945) (lf 122609976631447) (lf 3293443)) (node (lf 47832446984199) (lf 8254906427) (lf 6913040483) (lf 3293509)) (node (lf 864779649611399312) (lf 35738356162593) (lf 68726792429613) (lf 117657945423896)) (node (lf 792726454291169416) (lf 14832771277) (lf 2023651) (lf 131956697071716))) (node (node (lf 95118293082253) (lf 132503030800529) (lf 6376087579) (lf 3326229)) (node (lf 2214797321) (lf 35738221912093) (lf 9003056068993060733092) (lf 3293521)) (node (lf 125905692598437) (lf 6778626117) (lf 62129856897103) (lf 138548935098396)) (node (lf 4094042157) (lf 7449862223) (lf 7986798679) (lf 4094042157))))) (node (node (node (node (lf 141838207991812) (lf 7315365933) (lf 14966972615) (lf 2023607)) (node (lf 1216014783430656015) (lf 3959857203) (lf 14967070931) (lf 3244321)) (node (lf 118757994471574) (lf 68723570745373) (lf 61029808365639) (lf 3293535)) (node (lf 125906229502117) (lf 15369543813) (lf 16175194343) (lf 1753174))) (node (node (lf 882795696314450053) (lf 3154436111) (lf 123709085573265) (lf 68727732019261)) (node (lf 188435) (lf 1098981675319574692) (lf 53332690034775) (lf 3244331)) (node (lf 846764701413228684) (lf 139101174472861) (lf 7047274597) (lf 3309935)) (node (lf 100617059377319) (lf 127008023044231) (lf 4169459615997977296944) (lf 123157382692916))) (node (node (lf 13356032135) (lf 35737416622121) (lf 14698602707) (lf 137455464202430)) (node (lf 237573) (lf 855784546461073558) (lf 6510329888) (lf 3309885)) (node (lf 10625756950164750401552) (lf 1432179320012849198) (lf 16175145189) (lf 117657408552976)) (node (lf 26940786663433) (lf 181425459019852) (lf 1007667) (lf 131954281152576))) (node (node (lf 9731907717) (lf 106114751783081) (lf 9076798002144061571222) (lf 3227913)) (node (lf 118207768879251) (lf 12819325083) (lf 59930162520133) (lf 3260743)) (node (lf 55528357437477) (lf 35738289045536) (lf 132507057823949) (lf 138548666662936)) (node (lf 1044931881915941000) (lf 13758931085) (lf 2056371) (lf 1044931881915941000)))) (node (node (node (lf 9798992004) (lf 15906250925) (lf 8781650092566125265038) (lf 2056315)) (node (lf 26940249612297) (lf 12282405043) (lf 9224371956933029675162) (lf 3195173)) (node (lf 1270064576834265106) (lf 95509714830349899516968988) (lf 4353927054535982596134) (lf 3195235)) (node (lf 1368103) (lf 56630687948871) (lf 16175194287) (lf 1966192))) (node (node (lf 4764803079) (lf 7449468943) (lf 132506252353741) (lf 68727664902204)) (node (lf 14161207443) (lf 134153036538020) (lf 123710025195735) (lf 3178801)) (node (lf 990895282853224588) (lf 139100905906333) (lf 7047274537) (lf 3195259)) (node (lf 127005875314855) (lf 14027382921) (lf 132507192107185) (lf 138550545711156))) (node (node (lf 22541666164743) (lf 62126769446959) (lf 680005) (lf 1126035162746568894)) (node (lf 1237015) (lf 1107989974220062870) (lf 1013431976714764496) (lf 3277119)) (node (lf 123705863938201) (lf 12953575607) (lf 1080992019110461608) (lf 138548129792016)) (node (lf 216195324652584968) (lf 14631420108) (lf 549504032302579762) (lf 126458199326806))) (node (node (lf 92919001391241) (lf 106114751766697) (lf 15101272279) (lf 3211535)) (node (lf 118209782145171) (lf 35738222026781) (lf 486445941139456068) (lf 3195211)) (node (lf 55528894341157) (lf 869299194305052832) (lf 132507057627309) (lf 100066027552796)) (node (lf 163831125229612) (lf 1695823) (lf 9224480056518695862450) (lf 163831125229612)))) (node (node (node (lf 303109) (lf 15906349229) (lf 62128917192721) (lf 1702428837122097210)) (node (lf 2951695242168969052172) (lf 12282388627) (lf 139103322218701) (lf 3326245)) (node (lf 119859250946194) (lf 103916399665309) (lf 131407143297191) (lf 3228009)) (node (lf 30239321546759) (lf 1468229558850871302) (lf 16040714415) (lf 105564391079976))) (node (node (lf 4765048839) (lf 11879702671) (lf 16174948497) (lf 1139548161054703836)) (node (lf 3557007379) (lf 30239992635415) (lf 15101321423) (lf 3162419)) (node (lf 35736342732817) (lf 9298023808193998979228) (lf 7584161833) (lf 3342715)) (node (lf 127005875298439) (lf 972891882010476680) (lf 1085498367919390896) (lf 125356540198966))) (node (node (lf 9740061028098481635332) (lf 62125695672361) (lf 531476438915366982) (lf 3227907)) (node (lf 47830433718279) (lf 8254890043) (lf 1013431976446263456) (lf 3178821)) (node (lf 106113677861009) (lf 864796144299327662) (lf 68727060930637) (lf 98966247473176)) (node (lf 468400752277356552) (lf 7315497029) (lf 2007251) (lf 131956428636256))) (node (node (lf 9887797121271134789636) (lf 132503030833297) (lf 123159866687640) (lf 3227925)) (node (lf 1253401) (lf 35738221977645) (lf 9003074085041039229124) (lf 3211601)) (node (lf 10773348927599370608644) (lf 106115624206496) (lf 1135039063399170220) (lf 125354795368476)) (node (lf 12483674284) (lf 6375989319) (lf 974951) (lf 12483674284)))) (node (node (node (lf 11074084997) (lf 3288719399) (lf 15101206735) (lf 2056411)) (node (lf 7674638256168252850316) (lf 3557187621) (lf 1135030266232520908) (lf 3309863)) (node (lf 4093878299) (lf 106115557138589) (lf 9076870068535266164902) (lf 3342701)) (node (lf 56628540137479) (lf 15503909063) (lf 62129856716849) (lf 131952670539816))) (node (node (lf 13355786375) (lf 16040452263) (lf 745555) (lf 9335178535360133824700)) (node (lf 237593) (lf 531458844581576726) (lf 1843297) (lf 3178813)) (node (lf 53328528744465) (lf 11732417495893935570990) (lf 128108608659625) (lf 92368640737296)) (node (lf 1384489) (lf 1044953874766004360) (lf 974931) (lf 117660629778496))) (node (node (lf 10268778631) (lf 62126769446953) (lf 118211661586583) (lf 3326211)) (node (lf 10256632912558071889926) (lf 8254873627) (lf 194620404039779) (lf 3342661)) (node (lf 1008894837687255184) (lf 35738221944865) (lf 13429734148748914294828) (lf 123155503644696)) (node (lf 1044931881915957412) (lf 15906513101) (lf 2023635) (lf 138553766936676))) (node (node (lf 112710479126669) (lf 132504104607889) (lf 8255135771) (lf 3211543)) (node (lf 17593863946248) (lf 68723839311917) (lf 9003074083391570215076) (lf 3342673)) (node (lf 99517145063557) (lf 6778560517) (lf 62129856897071) (lf 1376296)) (node (lf 7315267629) (lf 6375989263) (lf 7986798647) (lf 7315267629))))) (node (node (node (node (lf 1106053) (lf 3984766962290204639244) (lf 16040714439) (lf 16577781975)) (node (lf 1216014783430647814) (lf 3959873587) (lf 14967070875) (lf 3293473)) (node (lf 118757524684936) (lf 95507501207548606221221916) (lf 56631493189671) (lf 3318163)) (node (lf 125906229436549) (lf 125907840311429) (lf 132507192058063) (lf 1835104))) (node (node (lf 1105927) (lf 7449468967) (lf 15101206733) (lf 8389607532)) (node (lf 417811) (lf 134153036538034) (lf 53332690001999) (lf 3260715)) (node (lf 990879889489084556) (lf 103915996946589) (lf 57731273498665) (lf 3342703)) (node (lf 96218610196615) (lf 1035945575865442438) (lf 508967238012370992) (lf 125356405981236))) (node (node (lf 7305658333200028598407) (lf 26941189333009) (lf 14430134419) (lf 137455464071358)) (node (lf 434205) (lf 1107989974220161190) (lf 53332622835744) (lf 3326269)) (node (lf 10625756967207516209176) (lf 106115691405495) (lf 132506789388457) (lf 125353990062096)) (node (lf 57727649128487) (lf 1695949) (lf 811091) (lf 138551351017536))) (node (node (lf 92919001325701) (lf 97318524493969) (lf 9076770979996205891734) (lf 3293449)) (node (lf 100615582834823) (lf 9224227824150620029082) (lf 55531981545509) (lf 3293511)) (node (lf 29139809902597) (lf 35738154827808) (lf 132507057823917) (lf 1277980)) (node (lf 385069) (lf 15906611405) (lf 1859795) (lf 385069)))) (node (node (node (lf 73733) (lf 12684992677) (lf 1712209) (lf 8389615707)) (node (lf 1771031555610981269512) (lf 12550840499) (lf 139103322218715) (lf 3227941)) (node (lf 120407060603027) (lf 106115557187765) (lf 4353900032388126785574) (lf 3228003)) (node (lf 30239724216359) (lf 56630151012359) (lf 132507191861423) (lf 2064508))) (node (node (lf 4764852231) (lf 4058562945784431820814) (lf 123709085556881) (lf 8389492796)) (node (lf 14161240211) (lf 1499191) (lf 15101321435) (lf 3211569)) (node (lf 1318945) (lf 7084401006900703232156) (lf 7584161893) (lf 3219847)) (node (lf 127004935774343) (lf 14564253833) (lf 1085498367919587536) (lf 105565330604086))) (node (node (lf 22541666164741) (lf 62125695688721) (lf 671812) (lf 3162371)) (node (lf 30238247673875) (lf 9076653868811560468630) (lf 8302034753247350751392) (lf 3309887)) (node (lf 106113677893777) (lf 12953575599) (lf 1941613) (lf 85772107743256)) (node (lf 468400752277372964) (lf 1679437) (lf 2023669) (lf 131955757547606))) (node (node (lf 10268844169) (lf 97318390276241) (lf 123709622509721) (lf 3244303)) (node (lf 118209782145159) (lf 68723839311931) (lf 486445941139456036) (lf 3244363)) (node (lf 10773132750418941878276) (lf 106115624304816) (lf 139104127590605) (lf 105563585773596)) (node (lf 1433773) (lf 5436465223) (lf 16980549861) (lf 1433773)))) (node (node (node (lf 565253) (lf 15906218125) (lf 12396716473473078771788) (lf 2072827)) (node (lf 6493974569610265067656) (lf 12550824083) (lf 123709890863261) (lf 3211559)) (node (lf 1286173) (lf 139100906021045) (lf 9076870068535266394310) (lf 3342697)) (node (lf 56628540153895) (lf 14430101703) (lf 1080995317645164718) (lf 123156577386536))) (node (node (lf 2582715319200744800263) (lf 16040468655) (lf 132506252353681) (lf 1139548161054703804)) (node (lf 237587) (lf 34638307581975) (lf 14967070935) (lf 3227955)) (node (lf 53328528777233) (lf 1564735) (lf 13282160193960349040680) (lf 83572547584016)) (node (lf 819750800968704134) (lf 1044949476048404616) (lf 1085498367650955440) (lf 126456051843126))) (node (node (lf 9740061028098951421956) (lf 35737416605713) (lf 531476438915366934) (lf 3252619)) (node (lf 47832447000599) (lf 4228341811) (lf 1013430876934635680) (lf 3195205)) (node (lf 123705863905425) (lf 1581121) (lf 68727060930605) (lf 100065759117336)) (node (lf 97318121824421) (lf 5167947789) (lf 2007219) (lf 138553498501216))) (node (node (lf 86321394720901) (lf 106114751733905) (lf 1794139) (lf 3277077)) (node (lf 2214797335) (lf 35738221977629) (lf 9003074085041039229092) (lf 3244369)) (node (lf 99517413531813) (lf 106115489988768) (lf 1135037413527748780) (lf 126454307012636)) (node (lf 1417261) (lf 7449731143) (lf 974935) (lf 1417261)))) (node (node (node (lf 13221568645) (lf 4228259887) (lf 16174948559) (lf 2056379)) (node (lf 7674638256168252850312) (lf 4094074917) (lf 1008927827197264028) (lf 3326247)) (node (lf 4093911069) (lf 139101174472885) (lf 9076870067985174806694) (lf 3211631)) (node (lf 10846928735012546469894) (lf 14430036103) (lf 62129722499121) (lf 138549740404776))) (node (node (lf 11208351879) (lf 16040583343) (lf 679955) (lf 1139544861982818492)) (node (lf 204805) (lf 531454995955236886) (lf 53332689952801) (lf 3195197)) (node (lf 53330676293657) (lf 1432179870104240182) (lf 16175145191) (lf 98965710602256)) (node (lf 26940786663461) (lf 647245) (lf 974899) (lf 123158187999296))) (node (node (lf 11342520455) (lf 62125695639569) (lf 122609976533143) (lf 3350935)) (node (lf 10256777027746147745798) (lf 4501284810151336230938) (lf 15504023779) (lf 3162439)) (node (lf 1008911880453062800) (lf 292768064666468384) (lf 13429788193594314162220) (lf 125354526933016)) (node (lf 8560081976655523119240) (lf 14027432077) (lf 2023603) (lf 131956831289446))) (node (node (lf 112710479093893) (lf 8855301943827497320616) (lf 549490837693284378) (lf 3277079)) (node (lf 88520954929289) (lf 68723839311901) (lf 9003074085041038983332) (lf 3211615)) (node (lf 125906229469349) (lf 1459221259950268420) (lf 1648379043718676558) (lf 1474612)) (node (lf 4094009381) (lf 14027448519) (lf 7986667575) (lf 4094009381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f961c684a708a9 0x1f9e3db85290f71 0xb1616285df0599 0xa8e15185d70559) (w 0xb22166c183064e 0x5f415147e9851a 0x1fb621d84568fd7 0x1fbe10782110249)) (q (w 0x1fc631385c3089d 0xd261a4834f03e9 0x18ea3f9c543076d 0x118231dc63f0ba2) (w 0xafa31fc6030972 0x13fa3fac50f0b92 0x146227cc4f90ba6 0x190a27fc5df0bd2))) (q (q (w 0x4523fbc5dd0bc6 0xb8e093812d05c6 0x1fe62df85cb08ad 0x18d23fdc2830579) (w 0x180c23247fd8c2e 0x118c2ee84688fff 0x11a6258839708c7 0x1e9a34dc7230d35)) (q (w 0x20063d587ad0ac6 0x18e2401c4db0a15 0x1cbc37648058c2e 0x20260ac8786900f) (w 0xc7c405c5f11009 0x185c1948638901b 0x11cc23887c8901f 0x11e1cf80469023)))) (q (q (q (w 0x432409c39d0a35 0x119a086c47d05ba 0x11cc3df42dd873a 0x2056239878688fb) (w 0x118a40bc6170c6d 0x206e2598819873e 0x1d9a40ec5250fa1 0x5dc0fa481f8296)) (q (w 0x208e2ef82a69043 0x7d233ec67d01bd 0x89415d482584da 0x10c426b42258452) (w 0x20a62b1863a904f 0xf1435487070de1 0x16340fa482b83da 0x20be0d582ca905b))) (q (q (w 0xdba418c291054d 0xe7c006483384f2 0x20de0bb82a2906b 0x158c41cc58d0b61) (w 0x20f619b82c89077 0x1aae0f6865f0d55 0x78241fc6050591 0xd241b74841808a)) (q (w 0x13c2421c31f02ee 0x17c431c48458b92 0xcdc1b248478656 0xee41ec83ba9093) (w 0x213610481f49097 0x126c427c5690c75 0x1d8c297875e90a3 0x215619582a690a7))))) (q (q (q (q (w 0x1e8a42bc35103e9 0x1efa42cc7a502b2 0x1e1a42dc14d0296 0x153c31d485d829a) (w 0x2066256881890bf 0xb2a430c6190919 0x1aa40f648638c0a 0x150c0d781e28d53)) (q (w 0x219e24c884690cb 0x43e224810f0919 0x792434c27103c9 0x42a435c26d02ee) (w 0x394006486d8296 0x182c165486f81d2 0xa342f8885490e3 0x152c13c81e290ab))) (q (q (w 0x52c192837690e7 0x21de2a8862e90eb 0xd9a43cc06f0205 0x18842f6487b84c2) (w 0x21f630b86428c43 0x1a9443fc7290ca9 0x84c2ba4881800a 0x7d2441c4f509f6)) (q (w 0x1bba442c3170652 0x21fe1e2800510fe 0x1bba443c2830541 0x15bc27a48898e52) (w 0xa5c30d85ec9117 0x223e14182ba911b 0x224618c832d03e9 0x13b232ec65f0cb9)))) (q (q (q (w 0x17b232fc44f0b8e 0xde427a48938526 0x5a40e74895889e 0x7d2298c531112f) (w 0x18642f648998526 0x22761a383709137 0x1ee244fc5ff08a9 0x227a450c7b50aa2)) (q (w 0x15b41e6489f8876 0x228e2db85b107fe 0x22962db820d0b5d 0x7d2453c5af0aee) (w 0xbe41b348a98c3e 0x22b605e876a9157 0x189a457c40f0991 0x195400248b18a9e))) (q (q (w 0x8c41b746558cae 0xf742bb46578472 0x18aa459c5b10b6e 0x111431048b585d2) (w 0x22de1ea86268c43 0x22e60d988990591 0x7d245dc28d0549 0x22040f648bd8352)) (q (w 0x22fe0c288ba9103 0xaea352c6a503d9 0x1bbc1e248c18b92 0x230e18781f48ddf) (w 0x2316193831503e9 0x113c463c5c30c55 0x14c612e85309193 0x22b2465c20f054d)))))) (q (q (q (q (q (w 0x1dc09648ad8182 0x233e14082aa919b 0x1dba468c57109ed 0x12469c13f0266) (w 0x1162327c6510c9e 0x1312328c5ff01ae 0xde422748d58946 0x236606980fc91af)) (q (w 0xae246dc6170c89 0xafa15cc2c10b7e 0x1ec04e42c18506 0x23762e2862a8b7f) (w 0x189a46fc5ff08b1 0xc0431448e18aa2 0x201c37f48e38aae 0x42a403c4ab078a))) (q (q (w 0x33422c48e580e6 0x23a612d836691cf 0x230a475c5c308a9 0x7c419a48c38636) (w 0xf742d843318662 0x8ec04543358b6e 0x23be05e876c91db 0x23c6004800701e5)) (q (w 0x1182479c59303e9 0x119a47ac445095a 0x23de30580ed088e 0x23e61bb82090545) (w 0xd3447dc4b30c8d 0xc840fa48fd8c16 0x1cbc36b43118622 0x23fe0a983768daf)))) (q (q (q (w 0x1332480c1610545 0x171c28749038942 0x241e26f8518920b 0xdd2484c03b0211) (w 0xd2c188490b84d6 0x2272486c37506ee 0x9cc13581f50622 0x109c26b489d921a)) (q (w 0x39c0dc490d892a 0x243e16382c90462 0xdd2488c0690215 0x9cc0fa49138462) (w 0xdc41bb83470696 0x24164828458922b 0x245e302834d058d 0x1fa248cc5150c99))) (q (q (w 0x1040db491b8c0a 0x18da48ec2390586 0x11bc084491f8ac6 0x2136119884c9243) (w 0xddc15382ad051e 0x248e2fb87ec855b 0xa92492c31b0691 0x146a493c5d30bd2)) (q (w 0x17a415449298c02 0x8dc322492b8ba6 0x24be1a48375125b 0x24c62a284310b6d) (w 0x118a32ec65d0009 0x9ac46149338966 0xd2c48982c6926b 0x14d429987da9227))))) (q (q (q (q (w 0xdd41a588c2926f 0xd4c42b493986ee 0x17cc0c382a890af 0x24f611e82c69277) (w 0x181430b83530c8a 0x1fa411c82ca927f 0x136c2864941851a 0x251630487e89287)) (q (w 0x1ffa465c8cb0551 0xba448049478966 0x97412d874a9293 0x253642b87e89297) (w 0x25324a7c4db0a1d 0xd3448d494d8c0a 0xa3449f88849237 0x25464548644927f))) (q (q (w 0x254e3a6825f0fc5 0x255601d803f012d 0x7d24abc60511b5 0x19124acc3230626) (w 0x137c28b495b8bca 0x1d0c12f87c492bb 0x1cec17f88e892bf 0x1db2474c78f0ece)) (q (w 0x22a24b0c7bb05fe 0x258e32586470b1a 0x25963f082ff0eed 0xdfc1e288890db1) (w 0x259e2a885551113 0x245649c89351229 0x24d618d827306ed 0xab618f82ad06e1)))) (q (q (q (w 0x192632485d90c95 0x84601082110311 0x11a2325c03f11d9 0x17c4407446988da) (w 0x206e236881a901f 0x2342432c05f10c9 0x17ec3f248d18bde 0x22e630488b88fcb)) (q (w 0x1232dc65b0009 0x196400246538ca6 0x196635081ec800b 0x7b2350c6a303d9) (w 0x1adc14541ed8d4e 0x1a9e35c828a8d47 0xa2a35bc6bb0515 0x1bac1e2428b8d6a))) (q (q (w 0x1ae637683c48d6b 0xf1235dc6f10789 0x1c3c26e43c58de6 0x1bb638984dc8dd7) (w 0x1372378c70d09b9 0x1c2c26e46f38e22 0x1c2e398861489bb 0x1852386c7350c29)) (q (w 0x1ccc30a470f8e5a 0x1b7e39586de8c2b 0xa2a32cc72b0cb1 0x1cac35a428b8e56) (w 0x137639584dc8d6b 0x1afa346c72f0d19 0x1cbc32946bf8e5e 0x1a8639786a08ca7))))))) (q (q (q (q (q (q (w 0x1bc235cc72f0d71 0x1cbc38746f18e5e 0x199639486648e1f 0x1a3a33ac7290ce9) (w 0x1ca434c468f8e52 0x1b6639486d88d33 0x1c52371c7290dc5 0x1ca435147118e52)) (q (w 0x1bae39486ea8d47 0x1b92348c7230d21 0x1c8c37c46e58e46 0x1639180048df3) (w 0x199a0f6c72303d9 0x1c1c33846678e0e 0x19e638386788ce3 0x1b6a343c7070d0d))) (q (q (w 0x1c1c37346db8e0e 0x1bee38386fa8dcf 0x196a382c7070e09 0x1c1c35d465b8e0e) (w 0x1b4636986d08d77 0x1a7a34ac6d30d29 0x1b4c33d469f8da6 0x1b1e36986c68cf7)) (q (w 0xb12344c6d30d11 0x38c00646d39172 0x153c27e470781ce 0x211415047138c5e) (w 0xbe43bd471582d2 0x740c4472385ee 0xef2394c2a91196 0x1cae2a28431070a)))) (q (q (q (w 0x6b4396c6090a35 0x186c138832e8e5f 0x158c31d86350b72 0xcca398c5470bde) (w 0xaa427b828f0ace 0x5fc2f9892b0546 0x12d41e643338a8e 0xaa239ac4af0e67)) (q (w 0x20fa422c17f0522 0x152c1dd48b990ae 0xf5441548ed8862 0x24e627784f103fa) (w 0x25a62a085850b61 0x21f4323823f06a9 0x9841b2496b8c2e 0xa340be82a892db))) (q (q (w 0x14bc3d3496f8be2 0x14bc3dc49718f56 0x14bc3ef49738f6a 0xbfc3b549758a4a) (w 0xd44426497785f2 0x13fc0f181e1058e 0x6b430285850a82 0x25ee0b482a092f3)) (q (w 0xaf24bec34f06e9 0x844096497f8502 0x170431349818546 0x10f443f498389de) (w 0x104c2644985887e 0xf9c1098572930f 0x64c0cc88809313 0x263630b86469317))))) (q (q (q (q (w 0x236c2a785790b45 0x17c4156498f902e 0x264614782a6855b 0xf124c9c0cf0ca9) (w 0x250a4cac4110826 0x19fc0704997832e 0x1b241a24999800a 0x2676168899b8d42)) (q (w 0x1934167845b0bd9 0x13bc2bc818d09b2 0x154c0b285a3039e 0x180c4c7445b8c16) (w 0x267e1438880931f 0x22024d0c25d06cd 0x5940b581950166 0x26624d1c1d503a6))) (q (q (w 0x74c05f80b30062 0x53c3b649a581fa 0x11fa4d3c0bd0e82 0x268c4ca82d905b6) (w 0x6540c789850cba 0x3ec0e980bf0166 0x26a625f84110826 0xaaa4d5c0f70579)) (q (w 0x15824bfc0f712fe 0x19724d6c6bb0e36 0x3f405f80b301a6 0x13c026865c935f) (w 0xaf24d7c0b3135e 0x26ce06789b18512 0x73a4dac12f06e1 0x180c4c649b78346)))) (q (q (q (w 0x26ee26284a31373 0xd0a4dac3371369 0x26ea19fc33f03d6 0x263a1a1c337136a) (w 0x5844bf498f8be2 0x25fe2f880fb03aa 0x74c15a84e70b99 0x1aa24dac0fd03aa)) (q (w 0x63c0e084ef0aa6 0xaf415c85c9050e 0x26d402680f90cb6 0x113c23c80bf06fe) (w 0x1b744ca843d098a 0x25fc26489af0826 0x1e020e0c5f91366 0x7044c7897f869a))) (q (q (w 0x235432443438686 0x16a40e083371352 0x205c2a785a30af2 0x22ec3d841c18be2) (w 0xf9c2b982130382 0x1f2c30b88170c72 0x14d42f885990686 0xd0e1f385728383)) (q (w 0x17324c7c13f0f05 0x15e414085a309ca 0x11e41bf864d054e 0x2654262844f0946) (w 0x10444d789850dba 0xaf419b85df0826 0xa9c02680f90502 0x11e405f837f136a)))))) (q (q (q (q (q (w 0x265421e84c5089e 0x14d42fc89af0dba 0x17d428549a98826 0x1b8411181a30726) (w 0x196c32981cf0d3a 0x113c05984eb09ca 0x116c4ce49b58b46 0x1e0c3c08367051a)) (q (w 0x1344c289b50456 0x104c20889a5009e 0xcdc2f886170992 0xaaa22dc98f0f12) (w 0xd943c1499d82c2 0x26a43c2898f08b6 0x17c430b898f0992 0x18e20e0c5350382))) (q (q (w 0x7b4361445b8c36 0xbec1b349a58616 0x26d60cb850e9353 0x18fa4dec3e70c71) (w 0x2f43b749bf872e 0x234c17483671383 0x7060e0831f0656 0x267a4e1c195057d)) (q (w 0xae415e80bf032a 0xdcc3c149c59366 0x3dc4e28337138f 0x954124825d0486) (w 0x1d9a4e4c5f9025e 0x21543c049cb8266 0x70409989c90ece 0xc7c19588d29393)))) (q (q (q (w 0x25fc1b948d39392 0x9743c182431393 0x273e0a7873a939b 0xa9a4e8c0cd1235) (w 0x97c4d389d3851a 0x9743c149a78be2 0xf324d3c9cd134e 0x126c3c589cd8b22)) (q (w 0x180c40289970c86 0x1e243b384a30c2e 0x265405e8477098a 0x13242ce89af0bf2) (w 0x7044d385350be2 0x27022cec78511a6 0x9742ce831f0656 0x34c4c941c18382))) (q (q (w 0x13b62a884ec81a7 0x19642cec6bd060d 0x18bc31382d511a7 0x269e09789c89327) (w 0x183c16a86ab1329 0x272631786270992 0x27563dd87b50aa2 0x260a4ebc34d06d9)) (q (w 0x53c3bd49d98aa2 0x167c313495392a6 0x1a944a986110992 0x13405e80b30caa) (w 0x9242cc80fd009e 0x9544ea89d104aa 0x269c4ea89d70492 0x704121824904aa))))) (q (q (q (q (w 0x254e05e877a809f 0x167c31749a7863a 0x272c17489a70992 0x13e0e0804f063a) (w 0x189c2e280f7057d 0x269e4ec8551037e 0x65405f80b30ca9 0x171430882bf0d4a)) (q (w 0x18ac16888d293a3 0x1e224e2c9c513a2 0x269e2fc878f134e 0x2746313860f1329) (w 0x26bc3c784c90b3e 0x70429a804f134e 0xb5409988d2809f 0x154431786271392))) (q (q (w 0x95402787c70f82 0x70414c825d0492 0xb5435a859c809f 0x189c20884130c1e) (w 0x15440b285a90c5e 0x7b436649a793b2 0xb444ebc34113ab 0x2f44d3878893b7)) (q (w 0x13c0e082990f1e 0x1f024eec3570a6a 0x277e099813f134e 0x168c1b2822b1391) (w 0x27642a889a702ca 0x1e3c4ef80bd0f12 0x70402789dd0532 0x183c403404f8a6a)))) (q (q (q (w 0xa1c2e641c18c56 0x2726308862a934f 0x196c34949dd85e6 0x2786301864c93bf) (w 0xcac2f8854f102d 0xc432749e39396 0x2cc27580fd03a2 0x106c2278051017e)) (q (w 0x1c6c35a86fb087a 0xf4c1f8855f0e32 0x1e3a4f2c4c9098a 0x278e0fe89e513c6) (w 0x205a4d5c5c51355 0x279e1a489e58ad6 0x4bc2f8878d138e 0x4fc3c1832b027e))) (q (q (w 0xd244dc49c79396 0x1e344f4c8170ad6 0xcac25189eb8be2 0x1bd635c86f493db) (w 0x1ebc0e8828d1339 0xf1432e89af0062 0x14412d80fd0166 0x7424cec6f50836)) (q (w 0x26be02680fd0062 0x1aa407082b705bd 0x91c07e81d1061a 0x106c028825b04a6) (w 0x196c33f86c30dfa 0x17244d780050cba 0x2cc151816109de 0x27b44ce847b08f2)))))))) (q (q (q (q (q (q (q (w 0xdec14c81170656 0x17c44f1865f06fa 0x271c26484c507e2 0xd22070c04f0486) (w 0x1bd420d430d8ad6 0x1bd605e876688f7 0x157a070c78f01c2 0x7f44cec6b50e32)) (q (w 0x98c32c86ac938f 0x27b60fe855e93c7 0x1ee24f7c58510f9 0x58446749e993d2) (w 0xdbc18d896293e3 0x3b400649f3869a 0xdb24fbc0ef13eb 0x272c3c1897f063a))) (q (q (w 0xae24e5c13f025e 0x27144fcc21f043a 0x264a4e2c1fd01ee 0x189c0fd89ab043e) (w 0x272c2fc89c50c5e 0x4fc09982430532 0x271610f82ba9357 0x1bec31385590835)) (q (w 0x98c4f186b30c22 0x7ec31746b387e2 0x106a4fec55b13f7 0x2f418386c30df2) (w 0x1be626483f10382 0x27fe2ac837b0cbd 0x27f435981eb0df1 0x106a359c9ff0992)))) (q (q (q (w 0x70417786a90df6 0xbbc4e446f987e2 0x91437c84c89403 0x1ace4ff89fd0d66) (w 0x266415a85f90b99 0x13ac27289af03a2 0x264c307843d089e 0x2fc05e80b3100e)) (q (w 0x14412d824701fa 0xfc44fe89ff0d66 0x13c14c89ab0992 0x26ac26246b381c2) (w 0x143a070c0e10d66 0x8744a146b38066 0x16143f046f98442 0x26ae18f82aa9333))) (q (q (w 0x142a4d7c4db09dd 0x280e1fa89fd87f6 0x281618f831d0ef5 0x281e2f8831f13a5) (w 0x1aca504c34d06dd 0xf4c4f646b38062 0x283619b82ba9417 0x16da507c2db0681)) (q (w 0xc7c4f54a118b0a 0xf9c25c83cc93d7 0x205c4f48a138902 0x1ebc2f8831f100a) (w 0x182c16349e98f76 0x179431c4a15851a 0x1aac38e4a178556 0xa8a50dc9ed1433))))) (q (q (q (q (w 0x17c450b4a1d940a 0x287e2c28648942f 0x14fc510c39d0a2d 0x136c3594a238b0a) (w 0x10d41db4a258bea 0x253e2fa894e944f 0x2362514c0230019 0x3843c448d9809a)) (q (w 0x28ae00a81d081c3 0x250a4fdc1fd13f5 0x182c3f44a2d8bea 0x28c648081d4945f) (w 0x4cc50288050f1d 0x1bda519c78f0be2 0x14420d80b30caa 0xba40e046f7809a))) (q (q (w 0x2fc4ff86f71462 0xf4c32f41c187e2 0xcac3e34a3587a2 0x28c417483670ede) (w 0x28d405e80bf0dee 0x132426283f10382 0x189a0e0c0e1009e 0x1bbc227847909d6)) (q (w 0x2cc0188655130a 0x1bdc07e81d503a6 0x1bda518c3f1017e 0x131451a83f1017e) (w 0x2f450e46f78992 0x28c437b81d502c2 0x13c26484c5146a 0x1d020e0c1c101c2)))) (q (q (q (w 0x25fc50a87b904fa 0x1bde275862e84fb 0x3dc15e82d11345 0x13ac22788c90b96) (w 0x74c2fc818f1326 0x272a4d1c1d502ca 0x6344d1813d04fa 0x9f614c80fb03a6)) (q (w 0x263c519813f0266 0x268e070804f0382 0x127a4e5c58b10f9 0xca44f24a158902) (w 0xa0415349e58be2 0x27ac50988169463 0x27ae3c7831f0be2 0x9f24c7c98f0381))) (q (q (w 0x70409f8133009e 0x13c4f580e1131e 0x13e3c4898f1346 0x3861e883d30fe1) (w 0x70603d856b0431 0x1e2213ec2fd1101 0x13e027898f8a66 0x14624d1c60f0c55)) (q (w 0x1aa24f5c53f0b0a 0x1462509c24504a2 0x265a519c5890366 0x9cc4b14a378bf2) (w 0x27ce302834d13e6 0x26a027c04f0f09 0x179c28b4a398116 0x14fc1ce858508d6)))))) (q (q (q (q (q (w 0x28f62f0864c9477 0x185c4f288570c8d 0x47608e847e947f 0x258a21ec43d089d) (w 0xd244a84a418692 0x143a4a8c27304d6 0x136c293899707ee 0xcd24cbc1970bfa)) (q (w 0x2544521c53f0b0a 0x186c31b4a458b0a 0x29262c4851c948f 0x7d250bc32b142d) (w 0xd22525c27304d6 0x17941544a4d93ca 0x3341c5846a949f 0x294e17488c894a3))) (q (q (w 0xf3232fc5510cbd 0x17f44da4a55872e 0x295e1c183bc936b 0xd9a52cc60f0c4d) (w 0xe742314a5b85fa 0x145c11e81b694bb 0x7c1d94a5f8a36 0xe241d9401f8776)) (q (w 0x298e174862e94c3 0x21f4532c23f0b2d 0x10ac1da4a679372 0x250a534c0650706) (w 0x3bc2314a6b8af2 0x111c0064a6d873e 0x29c603e812c94df 0xd9245ac60d1169)))) (q (q (q (w 0x1be41b24a7393f2 0x280e50184c694eb 0x1c6a53bc0350725 0x29e62ae837f0db6) (w 0x1fc253dc205002e 0xaea53ec55906f6 0x29fe2fe833b0336 0x34c540c19d057d)) (q (w 0x2a0e35486a50cb6 0x280c1f983ef0a15 0x2a161a982c69407 0x6e04f801b0139) (w 0xb1a12bc25706cd 0x153c3174a87834a 0x2a2e25b84609513 0x2a0a511c6031445))) (q (q (w 0x15e42864a838bfa 0x18ac30685c10c9a 0xbe43144a8d8bea 0x1433f80dc951f) (w 0x2a4e09c84c49523 0x23e254ac05d0019 0x115247cc3490636 0x158c31a4a978946)) (q (w 0x2a6e07581049533 0x2a76300858512a1 0x119254fc5650b71 0x14bc3ce4aa181d6) (w 0x16b440b4aa38f32 0x236c2c6895906de 0x2a96030810a8b5b 0x24be190892f0621))))) (q (q (q (q (w 0x2532553c4150991 0xdc2554c28d1196 0x2ab649a8aab8692 0x13ea557c12f11a9) (w 0x1b541bf4ab19256 0xd341644ab38c9e 0x159c0c284f6956b 0x2ae626f84f6956f)) (q (w 0x1fb249ec23f1279 0x29342d645fb8bf6 0x164c4ad89168b5b 0x1040dc495b8366) (w 0x2af6020800c9577 0x2afe06880d50cb9 0x1924323893d1151 0x22bc1db4ac190ae))) (q (q (w 0x2b1611881b89587 0x22fa563c4310b71 0x148c27748bf864e 0x27ec1b3452389b6) (w 0x66c4cf4ac985fa 0x267e15c82bd1366 0x11b44d9c43109a9 0xa0c2fc82bc9597)) (q (w 0x10c423684cc959b 0x1c2e0f6870a959f 0x1644568c3990a2d 0x5fc1514ad38c02) (w 0x18042c2864295ab 0x2b6616a89a695af 0x192256dc6071441 0x211256ec58b096a)))) (q (q (q (w 0x1cc08348458be6 0xb7630382dc95bf 0x18da530c01f14c1 0x15c42f786170646) (w 0x2b8e24c880495c3 0x96c1b24ae58656 0x2ba62bc850a95cf 0x1192575c15309a5)) (q (w 0x119a576c4610086 0x29943234aef8082 0x171415e4a658c86 0xa0c2e64af18bf2) (w 0x2a662f78a9895e7 0xe8426f81af1251 0x17642f18aec95eb 0x2be60ac84d095ef))) (q (q (w 0xed257dc427099d 0x1ff257ec4270702 0x2c23fec5ef0ac6 0x2c60728291088e) (w 0x206623488190799 0x16d2523c563148d 0x1a43954aff8466 0xe7c57e88189603)) (q (w 0x15d240cc05d01d2 0x137c27d4afd842e 0x218625688609607 0x18f248fc5ef123d) (w 0x1a41da4b058c2e 0x181c1ce851c960f 0x2c2e10a85749613 0xa82586c25d0b4d))))))) (q (q (q (q (q (q (w 0x111c16e4b0f85f2 0x1ca603987289623 0x247a589c32b1051 0x16da58ac6170656) (w 0x19d43604b17883e 0x2c6e09c83629633 0x2c7622284b708c9 0x23f258fc44508c9)) (q (w 0x10c41de4b218c2e 0x2c960d681e09647 0xd82593c05d0211 0xd341624b29866e) (w 0x2cb60d682ca9657 0xaa24a3c447128d 0x41a597c28d0be6 0x12d44e547298e52))) (q (q (w 0x2cc616d83609397 0x2cba599c2db06c5 0xf8c1c44b3582fe 0xafa59bc3b3003e) (w 0xe9453747f98ff2 0x29be303846308ca 0xafc19c80a51101 0xa9259cc2bb14fe)) (q (w 0x209259dc17f051e 0x9a40f1482584ca 0x18241634b3d8352 0x2d0621d8458967f) (w 0xef4203803d074d 0x180428b4b438766 0x224e3048892968b 0x161428ec6010a39)))) (q (q (q (w 0x2d26195876e968f 0x1cea397c4df0e5d 0x4fc3a84b4b8282 0x2e4064865c969b) (w 0x123c2228860969f 0x107421383cc90c3 0x255e42b895696a3 0x18d410a82e103e9)) (q (w 0x11145454b538c72 0x1bc0804a8b8c06 0x3ac237846296ab 0x1cbe29e872e96af) (w 0x1a3c06d89c302e1 0x2d6635486a50cb6 0x248c5a784790e19 0x2d6e21d85070b9a))) (q (q (w 0x1aa45aec2010c5d 0xa8406480b90cb6 0x1c2a5adcb4116b6 0x11e45ad82f505f2) (w 0x2d0421d85070b9a 0x2d74150470b9246 0x17944894b5b8602 0xd341b88311125e)) (q (w 0xd422c49138c0a 0xe52497c0db057e 0xf642d94b5f87de 0x2d8e1a58a8696c3) (w 0x2d5a417c0ef105d 0x212441f4b578966 0x4c417f836296cb 0x3ce05580f296cf))))) (q (q (q (q (w 0x6cc4834b698356 0x18240d98a84920f 0x2dae26f8a22950b 0xaa25b6c8a90bd9) (w 0x6144684b6f8bd6 0x2dce30088da96e3 0x5042644b758b0a 0x137c5104b77882a)) (q (w 0x2de611b84fe9443 0x19345bdc5e308d5 0x2dfe300864696fb 0x22ca524c1a91491) (w 0x180452f4b818b0a 0x17cc1878b3a9707 0x230c1a4890a970b 0x1682485caad126a))) (q (q (w 0x162c58b49358af2 0x2c5e0bc81e4955b 0x209a5c3c293058d 0x85c2b9482788e6) (w 0x11cc4724b8987d2 0x2e2e039810091cb 0x40a5c6c58d12b1 0x100426b4b8f80e6)) (q (w 0x241e30489069723 0x236a263c40f098d 0xd9a5c9c605069a 0x3945884b95827e) (w 0x2e5e2fc888e9623 0xb725ccc56b0c75 0x10dc26a42dd88e2 0x18343234b9b82ae)))) (q (q (q (w 0x2bf61f48afc973b 0x2c42505c59f1415 0x14944a74b1188e2 0x28b62928a2c929f) (w 0x22fa512c5251449 0x17bc52348bf8be6 0x2c062398b00948f 0x2cf2417c60b105d)) (q (w 0x17cc59d4b3d8a82 0x29262a08a489677 0x26ba51dc6031475 0x11c440c4b9f8a4a) (w 0x28fe3028a3e9033 0x299a522c6011489 0x173c4114a678c06 0x256e304895a9047))) (q (q (w 0x13b2489c14b1225 0x17dc5a044ed8a5e 0x24be2ff892e9683 0x2b0252dc25914b5) (w 0x17fc3fc4ac18c0a 0x28de2938a368ff3 0x16b24adc35312b5 0x14cc3ec45ad8be2)) (q (w 0x14943a44ba18a5a 0x5a42784ba38e8e 0x12645894ba589b6 0x2e962928ba49627) (w 0x2e9e31d8b890259 0xb4405286b31101 0xafc0e782a1043e 0x65c2fe8283111e)))))) (q (q (q (q (q (w 0x73c0fd82a09753 0x3c0cb82831752 0x136c0cb852703a2 0x1a942a985809753) (w 0x2408a4bab8e42 0x2eb610881890256 0x211e30c8493108d 0x134a5d7c6fb0e35)) (q (w 0xb4c15d4bb18862 0x23042864bb385a2 0x2ed6110821f1183 0x2ede30b86050bd9) (w 0x2ee62b583290c75 0x123c5ddc4950799 0x12cc2378b9a977b 0x2f060188510977f))) (q (q (w 0x3445e1c38d10fd 0x12a22fdc5fb08aa 0x1ae635c8bc58dfe 0x2f1e301844508d5) (w 0xafa5e4cab3089d 0x113a5e5c0d90512 0x5c13e48b7916e 0x160a13ec44f0c56)) (q (w 0x19cc0654bcd844e 0x7e40ba4bcf8c9e 0x2f4e345817497a3 0x1fe25eac0e50209) (w 0x17e43d847f981ae 0x4dc3b34bd78bee 0x2e442684bd98e76 0x36406d8bce9723)))) (q (q (q (w 0x12cc2354bdb81ae 0x125c2694bdd8c06 0x89c2d34bdf885a 0x12bc1e64be1843a) (w 0x2f960d6891697c7 0x95a5f3c2fd0c55 0xc406f42578276 0x118a06fc2bd0576)) (q (w 0x118a5f4c041008a 0x23d201ec039007a 0xe5247ac607073a 0x10941e64beb8dd2) (w 0x120425d4bed885e 0x1ed429287b697df 0x288629d8a2097e3 0x4aa5f9cb4f0789))) (q (q (w 0x860048021022a 0x4ae10982090b65 0x5c25fac64f0cc1 0x1a640cf49df93be) (w 0x10a42d74bf78d4a 0x124c1e64bf98ad2 0xce45094bfb8936 0x23fa5fec36306ce)) (q (w 0x12041e648ff8622 0xafc2e4850c97ff 0x182c07684649803 0x158c2dc4c03888e) (w 0x18ec30c849e980b 0x2e3446d4c078c6e 0x78c00e81dc971b 0x2fa401e80469813))))) (q (q (q (q (w 0x3ac164404781d2 0x277a605c5eb0bba 0xcba4efc2a1002a 0x21e2197c1ef03e6) (w 0x2945e7487988e2 0x129c25286ee981b 0x22e40d28898981f 0x215c3264899858a)) (q (w 0x304e10b80829823 0x1462596c6091659 0x1b8c1ca4c158a72 0x65c0e94c178dde) (w 0xa0c0cb82ba9833 0x1fe260ec5f51837 0x2aec16447f9832e 0x180432242c9858e))) (q (q (w 0x14602881d29577 0x194260fc65d17d5 0x115a610c2bf0b96 0x1044844c2381b2) (w 0x309607581089213 0xb1a613c1490205 0x114c15c4c29851a 0x540b74c2b929e)) (q (w 0x7fc10284ee985b 0x30c62eb82c6985f 0x30ce1c9865d0dd1 0x14a33ec6530cf9) (w 0x36c4824bf597ea 0x4fc1b249058722 0x5bc34786a4986b 0x65c61587f8986f)))) (q (q (q (w 0x30e607582c48ff3 0xa82577c04515dd 0x15f44154c3b82c2 0x15440b48522987b) (w 0x30fe512865a8a47 0x31060b2825103a9 0x310e0b5837d09e1 0x664622c391129d)) (q (w 0x1461118050988f 0x1952267c433099d 0xd82624c6a5032a 0x35c3f64c4b84ba) (w 0x313e07b8922989b 0x248a628c3370c91 0xac6104c5381ae 0x2d02610c0d7005a))) (q (q (w 0x10ec45b4c55944a 0x31662e0850c98af 0x195262dc1971795 0x8ac2864c5d81b6) (w 0x6fc1504c5f8446 0x31861418361111e 0x37e06f80050cfd 0x2b9a56fc47115bd)) (q (w 0x32432a4c638282 0x319e01a81d298cb 0x169a634c395005a 0x25b2635c3fb07e2) (w 0xcc6064c6d8276 0x10ec2fb892308aa 0x31a40528b4098df 0x1bbc33d86e30196))))))))) (q (q (q (q (q (q (q (q (w 0x640ea4c71878a 0xd9408f836098e7 0x31de1fa845898eb 0x36c32e4c798fda) (w 0xb440ff86a898f7 0x74c0ea865b0446 0x3e406a836506ce 0xe4422c4c7d81ee)) (q (w 0x16a263fcabf0cba 0x10f2640c0e10aaa 0x1b741e28c8386fe 0x74c0148b40990b) (w 0xd82643c1990722 0x322635b82d705a6 0x1bbc645c37b089d 0x1fb422c83f508f2))) (q (q (w 0x2fc21d85f718fa 0x195464485cd0166 0x2fc21d85f70cb6 0x322626d8c870166) (w 0x1602646ca3f0fad 0x6fc4a1894f07ee 0x1c7439389ed173e 0x27b62fb8c7f0df2)) (q (w 0x1aa250bc499142d 0x2cc05f865b1402 0x17ec1c689fc991f 0x17ee21d8c7f078a) (w 0x27f622c83f50d71 0x11d262ac39118a9 0x11d61dc83b70862 0x32462c2860110f9)))) (q (q (q (w 0x1e3a4f7c60913dd 0x325619b8c9396ea 0x1152646cc8d0f65 0x323c4f64c9796be) (w 0x322412e8251048a 0x27b621d8c471916 0x322605980bf0532 0x197422c804d18cd)) (q (w 0xc2c1af4c67957e 0x74c0d181eb0446 0xc2e07b80f91882 0x326622c83f50729) (w 0x1fb422c83f518d1 0x319c3748c7d0876 0x2cc05f843b0bee 0x1e3c50b87669937))) (q (q (w 0x7440b08787193b 0x327e05e892301f2 0x7440b08c9d1919 0x128c64c80f9191b) (w 0x1ba434b81a3193e 0x10ec2fb865d0ca6 0x91405980bf017a 0x128c01a8c8c9933)) (q (w 0x35402687ed08b2 0x2f421d85f71932 0x3546474c8d9936 0x1a9264cc24504a2) (w 0x268c35c4c9d9402 0x327e02680fd06ba 0x1fb422c83f5183e 0x17dc64689ff1932))))) (q (q (q (q (w 0x326c05980bf0876 0x328612e878c991b 0x2cc05f892318fa 0x1a5c650830a9947) (w 0x35432a86530d82 0x74419589008617 0x13401a87790fc6 0xfd464d8c1f04ba)) (q (w 0x10ec2fb830b08b2 0x2f465180b3017e 0xc2e14c8c89191a 0x2cc05f8c9918f9) (w 0x327464f865498fb 0xfd464d8251048a 0xc2c4ff8c7d08b2 0x2cc05f843b0bee))) (q (q (w 0xc2e6448c8d1946 0x27b605980bf13d9 0x13146078a350991 0x28d609f80d50caa) (w 0x3f4253804d183d 0x17dc51a87ed08b2 0xc2c4f6813f0876 0x1df405980bf0532)) (q (w 0x27b62f88ae48617 0x21fe0cb8bcb10fd 0x2eac3528165173d 0x28dc32a83390676) (w 0x307a51acc470ff2 0x2b9605980bf07ea 0x13415c835b03a5 0x28d457288d9032a)))) (q (q (q (w 0x19441fa80bf0166 0x17dc06b87ed0876 0x2eae19d899e946b 0xc2e1858a350ef9) (w 0x1dba51ac31f1691 0x1ada5a4c76d1236 0x246c3c042d785ae 0x334185878318fb)) (q (w 0x8740d14c899246 0xf32646c1d103aa 0x245a64cc491092e 0x27b43d94c9b8082) (w 0x28d44e989ed8eda 0x18ac3c74c9f8be2 0x173435b82d3193e 0x17ec32d84a508f2))) (q (q (w 0x310c64580bd0166 0x10ec2fb84db188e 0x17ee644830b0532 0xfd422c80cd18f9) (w 0x327e01a81d098fb 0x328606a804d08b2 0x116434b80f91919 0x10ec6508ae50ca6)) (q (w 0x1672651c0b3017e 0x18b42e682d30516 0x11e422784eb09ce 0x167618587828517) (w 0xa2c4ff8c7d0d71 0x328c0b28161143a 0x10ec14c80bd0166 0x18441834c7d8bee)))))) (q (q (q (q (q (w 0x13ac363862f0c4e 0x31f4253844f078a 0x167450e89ff0516 0x2cc651816102ca) (w 0x17dc64485fb017a 0xa2e18582990876 0x8ac14386c90681 0x1fe451b82bf0ca6)) (q (w 0x17dc06b8197188e 0x275a2cec0b3017e 0xa1c0e98165043e 0x24bc0268ca10572) (w 0x19442ce8ae5032a 0x17dc06b87ed0876 0xa2e3be830b0516 0x54c24c8bb1174d))) (q (q (w 0x1db458a87b88617 0x1844314459d8f6a 0x74c0f381a28bf7 0x18a66468bd102ea) (w 0x79c0ff834506bd 0xd165e8817503d2 0xcac40584990f0d 0x323c3c7435f8ece)) (q (w 0x7540c9825106be 0x1e0c262834503a2 0x1a5c36486930c52 0x3dc07c86530cb6) (w 0xa2c14c80bd017e 0x248c06a80d101ae 0x2444e7836c868b 0x75410e8243010e)))) (q (q (q (w 0x25fc18e890103a2 0x113c1e883d71692 0x1a4c314838d1792 0x194c32d866d0d2e) (w 0x2f405f80f701f2 0x34406a834506ae 0x248c22a80cd01ae 0xa2c14c843b0bee)) (q (w 0x3540688ab2868b 0xd7e3298bc481a3 0xf041e884c901aa 0x10ec22780d1077e) (w 0x2cc05f83450516 0x54c3c340d181ee 0xf041df84a88c53 0x1fe61e884c88d2f))) (q (q (w 0x319c32e8bd11941 0x1c2425449018d2a 0x287630a85cc939f 0x12a4572c3c11909) (w 0x1c241a2845907ea 0x2fc05980d11202 0x10ec2fb82990516 0x7fc0fd81d49763)) (q (w 0x31a25e2c611060e 0x1a441c88ca117a2 0x1ba435e86c30c9e 0x2f440e846c39202) (w 0x307c34981971832 0xf441bf4c678cb6 0x2ec43c1813f0992 0x2fc05989010dba))))) (q (q (q (q (w 0x113c2fb82990516 0x27c46504bb18876 0xf0425449f1925e 0x1b7422c83f506fe) (w 0x17dc14c89010e12 0x2fc059843b089e 0x7445e881d298fb 0x9244fd89929913)) (q (w 0x281c3ee4c8d8b52 0x24d43244c8f8f6a 0x17cc4e987bb0b3a 0x24d6502897f191e) (w 0xa1c286822b0681 0x65c15c82bf0b92 0x27c43298c1f0d92 0x281449a87890be6))) (q (q (w 0x24d61ab85f708b2 0x189c31780fb1789 0xf441ea89350992 0x1b7422c837f0d86) (w 0xd5c2fb82991202 0xfd45d88c7d089e 0x2fc05980d108b2 0x17dc1a284a3017a)) (q (w 0x2aca068c28b0876 0x3443be428b8026 0xd161fa835e81a3 0x3441afc0c10efd) (w 0x1b0e30282ce81a3 0xc2a35bc65b0d6d 0xf44559430b864a 0x24d609f84c89203)))) (q (q (q (w 0x1d4223ac53f08e9 0x6fc4a149f181a2 0x9744e38581173e 0x14fc21883b2938f) (w 0x2c3658687aa9763 0x26025e2c22b1285 0x11cc0824c7d864e 0x1f5a650c159191f)) (q (w 0x248c0668ca1101a 0x24345c88be29943 0x1eb442c847315f2 0x3443a88ca10f4a) (w 0x15142dc490d86ae 0x17cc5544b918ac6 0x32863d187c10f5e 0x17ea651c175039d))) (q (q (w 0x97c20c45fb85de 0x329e18f8376994b 0xdd2654c1590f1e 0x1eba492c377124a) (w 0x32ae3e3876f10aa 0x32b61c681931055 0x32be3528165039d 0x1aec60b8725138d)) (q (w 0xb545984725848a 0x6fc27749c78c2a 0xa1c16f82bb0b82 0xb7e509835b06ba) (w 0x1aa41b082d50b99 0x63c15b82b509ce 0x157c16f81d303aa 0x6d428d42df9882))))))) (q (q (q (q (q (q (w 0xd1c1a581f48abf 0xd2e0078a2a868f 0x28ae007801503a9 0x2a42598c28d10c5) (w 0x14fc5a34c41818a 0x32c60ab873a968f 0x1d5c3d981590559 0x91c3524cb3940e)) (q (w 0x1e1c0ac8ca6996b 0x282e50581d4994f 0x11cc21885450765 0x25604a8bf48767) (w 0x7ec1018cb783aa 0x31060528c408407 0x2d12655ccab0f45 0x32e629c858509be))) (q (q (w 0x2ad265dc0331521 0x17bc4024ab58c0a 0x209e0a68826997b 0x32fe12a82490d49) (w 0x13e2129c2531969 0x1f0265ac5630a8a 0x1ed43af87751226 0x8745fa81d09227)) (q (w 0x330632a86a504a6 0xbce30882f30c59 0x24fe146893f054d 0x1f143e1847d1761) (w 0x98a23ec7bf0eb2 0x330e20b8bb18122 0x32966618ca50b41 0x73a04ac09503a5)))) (q (q (q (w 0x73a661c98b1982 0x1c340fd85cd0a0e 0x1b0466183010612 0xbb41b14cc58caa) (w 0x26a612889a8998f 0xcc664c0a51521 0x248c21d85f708aa 0x333600b844e9997)) (q (w 0x332e21d80d11996 0x1a92309c6130b99 0x33460e78ccf831e 0x2f2259cc1971671) (w 0x256465e4cd3877e 0x12643b34cbd8eca 0x63c0e74cd58f1e 0x33666608cd099af))) (q (q (w 0xbd41758a1319a1 0x3292668c2830542 0x8a40434ca580ea 0x173428285a099b7) (w 0x2d6404882db04c6 0xf5c04a8bb50392 0x113c55983d107aa 0xa0c0b18b39028e)) (q (w 0x336c0cb86b10d0a 0x31c6698c1f1836 0x24632a866f0876 0x7260fd8bb31981) (w 0x65c04881cf0542 0x10ec1418cd3183e 0x32dc0e28bb08123 0xb542e684e50b42))))) (q (q (q (q (w 0xc240f58bb303f7 0xfdc1fc820300ea 0x307c5af814706f6 0x2ea41508cd1089e) (w 0x10ec141809102d2 0x19ac32e86e90cb6 0x195436086b10d0a 0xcec3524091818e)) (q (w 0x96c2e6836105b6 0x2ff459c81450de6 0xa0c66882f902c6 0x333c04a41458d0a) (w 0xfe42e680750c22 0x307c5af86f3077e 0x19ac32e86e90cb6 0xf5431746b18caa))) (q (q (w 0x2d665e4844f0de7 0x2d625d8c21f0d49 0x1ac25fec43b053e 0xbc41808cc11986) (w 0x5140a38bfd0542 0x1a1432d843b0506 0x32da0a2c0c70caa 0xbc40a383f91982)) (q (w 0x2d6c60f8b5f00ea 0x2ea453e82a119a2 0x31c048814502d2 0x196c374866b0d0a) (w 0xa0c064865d0caa 0x36c06c80d10bee 0x51608087508123 0x2acc1e88095025e)))) (q (q (q (w 0x21c0cb8049089e 0x11540668c1f18ce 0x1954337843b0bee 0xfe649180db01b2) (w 0x15f435282870c25 0x33406881448c27 0x1e0a0a2c0491246 0x17dc22a8091121a)) (q (w 0x19ae66589230876 0x1c9c60f8581146d 0xb6c2e6466f8cba 0x6fc27386b18576) (w 0x2ef43c7490d850e 0x1e9465387d697fb 0x19aa653c75d0f7e 0x11540488ca717fa))) (q (q (w 0x332c491843b0bee 0x474316466b81a2 0x21fc0e7860f09d6 0x17dc22a8c1f032e) (w 0x63c17986a497fb 0x7540e9816509d6 0x336e4048100999f 0x336c3b084750ec5)) (q (w 0xe3423e8ccf0092 0xe2c066845117fa 0x36432a85f708aa 0xde44ff892301b6) (w 0x11d621d8c6f089e 0x2ff660f86f90cdd 0xfe40cb81e71945 0x2acc1df83d7183e)))))) (q (q (q (q (q (w 0x1a4c21d85f708aa 0x248c06d80d90cb6 0x319a1fcc43b089e 0x36412d8bf519a6) (w 0x115404883f901b6 0x332c491843b0bee 0xb640914ccf81a2 0x94c1438bb30576)) (q (w 0x319c0cb8bf5011a 0x2acc1df83d7183e 0x32a43bf408d8caa 0x333c65387830ea2) (w 0x24406883f90486 0x248c21d85f708aa 0x183c08e42d99996 0x328a08ec43b1346))) (q (q (w 0x31a45ac8197060a 0x113c559808d077e 0x11540488c6f05b2 0x1974374843b0bee) (w 0x34406c865b0d26 0x236665892301b6 0x2542e2811b08fd 0x105c115822d0576)) (q (w 0x65c32e86fd0cde 0x4bc3098c1f146e 0x21fc0e78165028a 0x65c51b84db1832) (w 0x36c6378655183e 0x115404880d101b2 0x332c491843b0bee 0x32ba08dc08d06f6)))) (q (q (q (w 0x31d415b833b0672 0x8b640a8104828b 0x51423e87511012 0xfbc1fb838d0b4e) (w 0xe2c06683790236 0x244637808d0caa 0x36c21d85f708aa 0x344665892301b2)) (q (w 0x2e7a08dc43b089e 0x9542cd86a5121a 0x307c5fe8a370df2 0x46416f42d98caa) (w 0x2fd419c82ed06c6 0x196c12d825d1426 0xfb4335865d0e3a 0x31bc046837b05b2))) (q (q (w 0x10ec2fb84550122 0x332c49180d901b6 0x113c08d824301a2 0x169c23a41198876) (w 0xfdc1f78655028a 0x36406d865d078a 0x29f4637811d1246 0x46e21d85f708aa)) (q (w 0xaec08ec5c50c4d 0x63c10f84eb028b 0x94c50989e31982 0x277408d89fb197e) (w 0x196c0468119089e 0x3640688c6f0caa 0x17dc22a809101b6 0x333466589230876))))) (q (q (q (q (w 0x32d43e2408d8876 0x2acc1e884c08123 0xcc22780a50192 0x248c21d85f708aa) (w 0x5c6644119811a 0x4dc5fa411b8066 0xefc1e88c670986 0xcc637811b1566)) (q (w 0x2942278455002e 0x34421d85f71246 0x1daa08cc119011a 0xcc620411b9692) (w 0x10ec2fb892308aa 0x19546688a9085bf 0x17dc22a80330cb6 0x50a1fbc9230876))) (q (q (w 0x2d1c3c543f984be 0x1de45fd8ba688eb 0x73c5d9825288fb 0x11d623a847c88ff) (w 0x11d43f18b470fc1 0x4bc0a1847f031a 0x2d7c17483ed0986 0xa0c5d482a1183e)) (q (w 0xe2c06384e31976 0x19543428b4f0dd2 0xcc06480b907ee 0x5a42fb84551246) (w 0x46421d80d1011a 0x2fd45058b9e87ef 0xfdc260841516be 0x1ba405c80c902d2)))) (q (q (q (w 0x23408c8b4f0e3a 0x17dc22a803301a2 0x268a1fbc9230876 0x2d7c66183c505e2) (w 0x260c260855b07de 0x2e437483f714fa 0x115401980c9169e 0x10ec2fb81691246)) (q (w 0xfde08c808d01a2 0x306223acb5f0981 0xfbc5af8bf505b2 0xb7c26284c1026e) (w 0xdf4637865d0dd2 0x46404680d1089e 0x115401983f7014a 0x236491843b0bee))) (q (q (w 0x258c43e82e11059 0x32d427a820f0bb6 0x247c2b185ef0a8a 0xde425181198c2e) (w 0x10ec22787890f1a 0xb6623989b2841f 0x83e046820f0f1d 0x1e1c3b38499104d)) (q (w 0xfde0168c9e85bf 0x1e3406382df0ea1 0x1e044f7878a85bf 0x303c32a8c4708fb) (w 0x128c21d844f06f6 0x2e406482df0f1a 0x11fe01481d085bf 0x34404682df0f1d)))))))) (q (q (q (q (q (q (q (w 0x1164018847e85bf 0xb7c10743f787ee 0xb7e1ea85a8841f 0x2ca223fc88907a2) (w 0x2014302864705d2 0x17bc12e87810c2e 0x31c251878719aa 0xf12261c78f0f12)) (q (w 0x26b216fc99505be 0xd9c25f85a907aa 0x2d3c1fb8163053e 0x10ec12e8c6b05be) (w 0x10ec22784a50bee 0x83c04684c30c27 0x18141a6898c8987 0x19be24c84d08cd7))) (q (q (w 0x25fc4c686050f01 0x2343c784a30f06 0xa1466144c38986 0x11e42e68553104f) (w 0x307c1e284db173e 0xdec548845907ea 0xfdc5a780b90192 0x113c2fb843b02d2)) (q (w 0x34421d820f0986 0x65c60f420f811a 0xf0c57244c3857e 0x173416d870c921b) (w 0xa0c44785110dda 0x1c2466984a8935b 0x27be2bc86489367 0x2e45a7890d1365)))) (q (q (q (w 0x24bc064808d0876 0x26ce107843b0506 0x26b415b81bf06c1 0x2ce41ca857f08b2) (w 0x184c6688163053e 0x129439386e90cb6 0x19542fb8b4f094e 0xa0c49780c90172)) (q (w 0x114c26142b78876 0x24604887c08987 0x184e3c48cb50f19 0x1e3a4d6c5851575) (w 0x5840df85a50c26 0xb6c2c182a1111e 0x173438681eb05aa 0x6fe39382830dda))) (q (q (w 0x16044c383f90b51 0x65c60d85110456 0xf5415b84c3037e 0x303c227837907a2) (w 0x1a0c4d984a7094a 0x2d3c32786550e4e 0x23406880c70172 0xa0c49785f70192)) (q (w 0x32920dfc20f0876 0x80c03a8cb7038a 0x193c3568669082e 0x1ddc24c87d2838b) (w 0x191c2e786010c72 0x97c2d142b78c2e 0x21c0e285a10832 0x5a45d4818f179a))))) (q (q (q (q (w 0x51c1bd86530cda 0x225a043c64f0d06 0x21a0e2c1690392 0xf1423c85cd09ca) (w 0x7141bd87270dfa 0xc22043c43b0506 0xfec101807503f6 0x63c04383f107fa)) (q (w 0xa0c1bd8147038a 0x2d3c06381690876 0x1af435686830cd2 0x10ec22780b90c9e) (w 0x1d46458c0e80eb 0x2e432d865519a2 0x24bc0df81690542 0x17dc10782830192))) (q (q (w 0x1d604680d10876 0x21e1e28c6b0ab9 0x18b40a3c3d51565 0xa741fb829b0b8a) (w 0x113c05c80c90876 0x21a0dfc43b0bee 0x268c5ad862f07aa 0x1c7417c8a011426)) (q (w 0x71623c85cc810f 0x1dbc3df885b05b1 0x161460a41c98eb2 0x191a0fdc60109be) (w 0x18ba101c605069a 0x331460f420f853e 0x2d6422c829f05e2 0xdfc1df83c11522)))) (q (q (q (w 0x2d3c32d86dd010e 0x6fc05c80c9018e 0x18ba12fc5f70876 0x17343088cbf0aba) (w 0x1b6c36c84dd0e36 0x74c288837f0daa 0xfec22c80290062 0x58c06486b907ea)) (q (w 0x1bcc21d83f7053e 0x97c1fb829f1346 0x1d42fb843b037e 0x22220dfc0d1011a) (w 0x1294317829d87aa 0xfdc14f81bf094e 0x23403a80c904be 0x6fe2fb843b01a2))) (q (q (w 0x19fc1fa80dd08b1 0x10ec5a78005078a 0x113a06ec0b90192 0x209a0dfc43b037e) (w 0x136c5cf85cd0ab6 0xf0c23c8459183e 0x32405c80dd1522 0x6fc0b489ff07ee)) (q (w 0x234068843b0bee 0x65c28841bf80ea 0x2d3c064890c84bf 0xb6e21d8283125e) (w 0xbc41298cd70d51 0x2d6c3178143053e 0x12a41e883d50992 0xc263848283078a)))))) (q (q (q (q (q (w 0xb6c18483bf06fd 0x1b74341844f010e 0x2d3c327865b0caa 0x31c04680d10172) (w 0xa0c49780c900ea 0x223a043c1bf0876 0x1aa40c78897043e 0x2e417883010cb6)) (q (w 0x24bc04381690542 0x1d40df82830192 0x1a4a03ac43b0bee 0x3224043c37f0db6) (w 0xfd422c80290062 0x444481bf8002 0xb6e19b8c748003 0x24ec46587071299))) (q (q (w 0x1f743dd85f3051a 0x1e32184c7ad0eca 0x1dfc3c083f9947e 0xb6c3b344178612) (w 0x1e0430b86050c8e 0x97430b878710ce 0xc24251877f082e 0x1e8433587a285b7)) (q (w 0x32cc49f87ae882f 0xb6c20b84198be2 0x11fa16dc4a30612 0x5c44443099456) (w 0x23406882da88ff 0x97418442db80ea 0x129c25183f90613 0xc242ce43f9894a)))) (q (q (q (w 0x11fc1e884c90272 0x113c25284a707f2 0x1e0a184c77f0876 0x1dfc1848781140e) (w 0x1d404682db0f1e 0x18042c9887c85b7 0x2a643ef8309910a 0x17c430b86390f12)) (q (w 0x130e29c84f487f3 0x97c1fc825d18d5 0x169625183f507f6 0x1f0a309c0d91361) (w 0x17c440688050612 0x6400981d08613 0x2f3a334cbcb0cba 0x19ae12e8a2b18ea))) (q (q (w 0xdc2336c017183d 0x322233fc15911f2 0x1ab60ca8683805a 0x36c0ca868308b1) (w 0x1dfa341c68d0ca6 0x9742d446f380ea 0x1c6e0cb83948dfb 0x1b5435686690dbe)) (q (w 0xf04642837f0d2a 0x243600b85f7104f 0xfe42e682b30cd5 0x1922159c0a50dda) (w 0x143c2bc85c9141a 0x25aa1fcc19704be 0x18cc3c484fd0bb6 0x73c0b082ab062e))))) (q (q (q (q (w 0xa0414382b51426 0xfe437682b30b9a 0xde42f88357055e 0x5c052865b0cba) (w 0x36c03a808d0946 0x34421d85f708b2 0x1d40468479121a 0x2f2c38d84588567)) (q (w 0x1a0c372800301b2 0xacc25486ff0e06 0x1d4046843b0bee 0x2ef43c342b3802e) (w 0x17dc15983ed0b4a 0x113c379808d05b6 0x209c1a242b38876 0x16960cb83911796))) (q (q (w 0x21f2159c2b30f1d 0x12a2335c601139a 0x1a0c37f86f3904e 0x28d43d4471b8876) (w 0xcdc4c682b70c02 0x128c38d80b70c26 0xade00b85a5002e 0x1bfc25483c11565)) (q (w 0x116405280db0d06 0xade00b843b056e 0x1e1c3bf8bbd0611 0xadc1f683f507f2) (w 0x137c26142b78946 0x94c0fc89e28613 0x31a4143868f13f2 0x19b449783f70d5a)))) (q (q (q (w 0x5c21d86830dc2 0xa1c3478cbe87f3 0x1b8449786ad18d2 0x5c21d86830cda) (w 0x1696406877e8987 0x17dc04682b7089d 0x188c159843b05b6 0x24215bc1bd00ea)) (q (w 0xad40e781611356 0x1ac2048c5f10502 0x2442e646ad850e 0x2fd4356870d04a6) (w 0x195432e86231912 0x752048c64f0d16 0x48c09b8bf504c6 0x4340f482d502ea))) (q (q (w 0x63c15a85cd0e1a 0x1a0432e86230122 0x16327868b000a 0x16842d482210b05) (w 0xf441ea83d7000a 0x19b437683c508b2 0x12942538bcf0cba 0x1abc1bc808d056e)) (q (w 0xb6c00b86830e3e 0x6f406880750c46 0xfe2002c5f70876 0x1406d84590986) (w 0xb6c03a85f70876 0x23415b84a70c46 0x283c2e64005837a 0x1ba437886d10123))))))) (q (q (q (q (q (q (w 0x11640c783950dc2 0x3640538bcb0c26 0x10ec3bf80050006 0x188c16d80750bee) (w 0x6f404682b7094e 0x172411582ba800b 0x65c12f850f0b02 0x2fd409b84c8821b)) (q (w 0x129425383c507a2 0x19a45e7808d056e 0x2414327868b1912 0x1d406885f71796) (w 0x188c16d8017032e 0x10ec2278005037a 0x4e43fc83c4800b 0x48e00b8bcf0cba))) (q (q (w 0xf44264835b18d1 0x65400084590572 0x1a0c370812301b6 0x34403a85f70876) (w 0x1294253862305b6 0xadc00281bd011a 0x1c3c2e64253802e 0x1b841ca42638de2)) (q (w 0x184c22c833904c6 0x94c00180d9014e 0x188c16d85f70876 0x23415b84a5094e) (w 0x10ec2278005037a 0x113c48084c884a7 0x24141a58bcf0272 0x1412981971796)))) (q (q (q (w 0x10ec31182db056e 0x6f406880750bee 0x29c0488612800b 0x5c334865d031e) (w 0x1bac00080918da2 0x129425383c5181e 0x2445f5845884a7 0x170408f892f17b6)) (q (w 0x315c31784c90b8a 0x10ec1e883d50f1e 0x129c00280750bee 0x94c00b81bd011a) (w 0x1d404685f70876 0x7fc4db4253837a 0x1a7c18381e713f6 0xe5437086e90d7e))) (q (q (w 0x5d2131cc0d08b2 0x7fc15ac6770d22 0x98c00183f70196 0x18bc2648611023e) (w 0x11fc1e883d518ae 0x17dc21d825305b6 0x1294253807501a2 0x94e00b81bd011a)) (q (w 0x5d2131c90b0f19 0x94c22742b78402 0xb4c35342538876 0x1a2c34884dd0b9a) (w 0x11e452c89a3056e 0xc00b82db08fe 0x23403a81bf07ee 0xb4e2fb843b037a))))) (q (q (q (q (w 0x29c36a84dd0b99 0x11fc23c8bc906fe 0x6f404685f70876 0x31da16ac2d3002e) (w 0x23416982d51992 0x17dc0de80d1002e 0xa464442d38876 0x31a422c803105ab)) (q (w 0x11621fcc3f717a2 0xfe466484c3872a 0x1bfc381868d0dca 0xb4c1df83c10952) (w 0x23406885f70876 0xb4e00b81bd00ea 0x24ec38344dd84a6 0x1ebc3ac828d1942))) (q (q (w 0x10ec26e844e8b07 0x4413845889bb 0x2342fb843b01b6 0x2acc334c1bd00ea) (w 0x1a040df8ab28d03 0x1d42fb843b016e 0x5c26e81bd011a 0xd04168862a8d03)) (q (w 0x11e42e686ed0da2 0x2f2c309818f0d72 0xfd43348bcf014e 0x10ec3408bdb08b2) (w 0x34403a808d0bee 0x5c26e8253037a 0x242334c0050f1e 0x1a3437886e507f2)))) (q (q (q (w 0x12a437f87030e12 0x19a41df83c1002e 0x1d404685f70876 0x94e26e8253037a) (w 0x19fc1ba82371185 0x94c22743f982b2 0x18444d342538876 0x132408f862e89bb)) (q (w 0x129c44483d107aa 0x5c0de808d094a 0x1f02334c43b089e 0x1a445e845838b06) (w 0x2f3c33b83f7190e 0x1d42fb843b0196 0x73a33fc1bd01a2 0xa8c1b681610486))) (q (q (w 0x1dfc13185828d03 0x3234097867f18b6 0x11fc1e883d50992 0x10ec22780170cd2) (w 0x94c03a80d10bee 0x6f404684a5094e 0x268a34fc0050f1e 0x20244bf868105d2)) (q (w 0x1a9c0cc8ab28d4f 0x2dc0de808d0d72 0x1a9e21d844f018a 0xe440cc82d508b1) (w 0x1d8a16ac68d0ca6 0x128c353875713e6 0x1bfc04684a90782 0x34405b80c505aa)))))) (q (q (q (q (w 0x10ec2fb81bd00ea 0x1a9e40487508ca7 0x155c174898b0d01 0x194c52c89a313ba) (w 0xb5437f808d0952 0x17dc03a80b7018a 0x344353897f0876 0x332422c42d5837a)) (q (w 0x6fe1df83f5037e 0x1a7c12982d50f05 0x1d4062844f037e 0x17dc0de80d1011a) (w 0x6f403a877f0876 0x194e18e89d285ab 0x1a060a581590ee5 0x1abe3d986530ee5))) (q (q (w 0xfe647c83f90c91 0x194c3a746b18d02 0x17cc35786b10eae 0xb543bf89130b06) (w 0x234251807501a2 0xd0216ac69f037a 0x4344ee82bb0afa 0x97c28783fb0b92)) (q (w 0xfd4379410d832e 0x1bfc364869f021a 0x113c04686830e3e 0x1d4068834b179e) (w 0x65c5e58905037a 0x10ec2fb82d504a6 0x31a2086c0050f1e 0x1a8436f82538326)))) (q (q (q (w 0x14c22c86630cc2 0xfdc0e781d51992 0x116412981d285ab 0x32c00180a500a6) (w 0x1b7c32c86670cf2 0xb540ba868b0d26 0x4e40a082fd06ba 0xf441ea84c90c5e)) (q (w 0x129c03a80d108fe 0x6f4500808d094a 0x17dc2278017021a 0x316c33f42538876) (w 0x65409142d58bee 0x22222c1c6130572 0x18ba329c4a5094e 0xf441ea84c906b2))) (q (q (w 0x19a45ed85830ca6 0x1294227801704a6 0x2342fb843b094e 0x4340de80d100ea) (w 0xf540008ab284a7 0xbfc22789a30c5e 0x17dc21d80b7018a 0x4340de8075011a)) (q (w 0x5d40c981ce8b07 0x284c31782fd0d42 0x1bfc38283d50d1a 0x23416984a90d72) (w 0x5c500825300ea 0x10ec0de810d089e 0x1ecc2f989d28ca7 0x6638fa2)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1315885540795222874830707695464215449885286407),(2,1139467887040978985),(13,7674638256168252850309),(15,1044953874766020741),(16,66498963705999737574629509),(30,999917878961578119),(35,8191327264454321750151),(39,8412530502476195242009),(40,31434395815932269334568977),(58,756661917841793065),(67,1319609671501783044),(70,756661918311833641),(72,556721560505206415059842000966741559418886),(74,1159747648657206751264525863732923117592428548),(88,968373436022988947),(104,92365956767769),(105,1787959290313760772),(110,2393559569042402349379250429296646),(111,2393537277658033766501095275806724),(112,8389271629),(121,963855542610223238),(134,468429342666915881),(135,9224371956933029240979),(140,1139543212245631172),(141,5756059726129482072092),(142,8389492787),(145,1967616584337882825502370734161926),(149,8892402627796626940069),(162,4612217502561206722598),(163,4021840605965778468868),(223,10779734350194465729753548322942301208871295975428),(224,626470504595802700874704461969),(226,4353873006391846387762),(228,72845971850894044125429784),(246,220455974060076),(253,132506655170726),(257,137453853221047),(263,68726724927525),(264,125355601207437),(274,531454995955310607),(278,87971199107168),(297,4612154447770726096937),(299,292766964148019217),(303,35667370430758767548620841),(305,106115020095600),(318,309521885084402108867679502342),(325,3689691126247949672454),(334,4021840617514677608452),(337,12617949348),(342,139101174407328),(345,415985333737669005947242553385),(346,10219946605388084060164),(347,10773389486384832880644),(348,34088551759894),(352,531454996156563478),(354,104465886920854),(356,74357424264358147099312296),(358,99517413433477),(361,257522359469540478362497499177),(362,257522661700954832029079535620),(363,14905252968024146075666),(364,1085491220153893017),(365,50779459684774047973294121),(366,1040449725516685462),(367,1010193228048634083570570797104),(369,8117549265122436989068),(377,68726724976669),(388,9003096605238333579460),(389,9335079445722031464605),(390,1139543212782264511),(392,106115557081245),(407,864795044384989340),(408,1135012671898681500),(409,76171218997795045942567068),(410,1085498367650930864),(415,174826644299830),(417,1080994217999442092),(418,29017724957488105341894660),(419,106115691372716),(420,12953575596),(421,57177356419077),(431,1474585),(473,8892362091551019008153),(482,224306412503116),(507,35667148993257142550298631),(508,8302034738401594572953),(523,9335052399374651277364),(524,9334867705610440720408),(542,745540),(557,1139544860908814523),(561,999917878962077846),(564,123709488226454),(570,12027736556553242206214),(573,4132476041012858945552),(574,1139543211774885942),(575,450409445995413573),(609,807172572689274220084423999494),(611,114905475432480),(615,8302034753247350358161),(622,4612217497064990793783),(630,563012082607079492),(636,1062977070777794724),(639,1071984270166614182),(654,1071984270166769830),(657,4612194981816908029993),(664,4169419059958408093734),(687,74357498236005667501957255),(705,4612154447770054631453),(718,76471273520681237493497884),(722,139102986444852),(726,1139545961829769397),(735,62870636653085369849487502),(765,68726725025851),(777,531472588946726931),(778,1819522427433730106),(784,74357940935341591244529842),(788,106113677893728),(797,139104060407996),(799,972895731106570438),(804,15973728446),(805,13825794191),(807,213856219611140),(808,391858252256043033),(809,309516445582409235625687826473),(810,218254266122244),(811,106115489980583),(812,213858904293420),(813,222652312633348),(814,224851335888900),(815,563012082808430660),(817,8264988121264338763830),(818,3252489),(819,3318025),(821,1139537714217697484),(822,3763487110844976873478),(823,9335065933273478987933),(824,3318031),(826,3252501),(828,3318037),(829,3350805),(830,3172948079714691497988),(831,257522661700954824331625644036),(832,869283249036984348),(835,3318049),(836,3350817),(839,3252517),(840,3285285),(842,3350821),(843,192420978090061),(844,3252519),(845,3285287),(848,216057927548972),(849,14646976032994075500562),(850,217707194990636),(851,106113677393944),(852,222105241501740),(853,224854020571180),(854,4353872999242873102374),(857,4353900032388126400519),(858,213861052039244),(859,17531416866987303042596868),(860,432397797070323788),(861,222657145061452),(865,855784546461073558),(867,3350845),(872,3350847),(873,1040435979809554582),(875,3219781),(876,3252549),(877,3318085),(881,3252551),(882,3285319),(883,3318087),(885,218259904036963),(886,224307217989731),(887,217709342736460),(890,1277977),(891,563005483389517861),(892,4353900032388327940143),(893,3318097),(894,4169450606598088564777),(898,3318111),(899,100615582834820),(901,160630392761859270800758842032052452376582),(902,1837536825943212090),(904,3252585),(905,73752924623199417563848764),(906,3837377668281373466665),(913,1134992872366907445),(914,1382806832868098009156628341257041929551814662),(916,73752887684667028473585814),(917,8892362091552226476165),(918,8560329705973257527462),(919,1040457421293019305),(920,5132046386041928847735396098187420),(921,123710025187532),(922,15101321420),(1010,463924093772251215),(1011,1080990366620786742),(1012,1107989974220185750),(1013,103366241099909),(1014,64877494984726),(1015,779213455983091866),(1016,8389492804),(1017,8523332619641111781512),(1018,35667149065308140458000406),(1019,15973728467),(1021,531458844581601302),(1022,139104396026076),(1023,999917878962176150),(1024,8744567407048492089396),(1025,4353927054535982620742),(1026,139104597278908),(1027,427891448395448396),(1029,139102986404021),(1030,139102986444981),(1031,139102986346669),(1032,119307280056406),(1033,9076843046387410722982),(1034,14563876960),(1035,139104597409980),(1036,1031448024155627655),(1037,123709487759495),(1038,1026943867390058592),(1039,106113677860892),(1040,837769048171552933),(1041,16577429685),(1042,106115355779241),(1044,1139543212245614780),(1045,3320765255823988736044),(1046,132507191689388),(1047,968374537145360519),(1048,134153036538003),(1049,1085473625820594345),(1050,118210855846020),(1051,103366241132713),(1052,1085497268139065519),(1053,9335137996365947601071),(1054,1107986125593690175),(1055,104465887019158),(1056,8560185559446818193543),(1057,9334921795542730481829),(1058,125906229469331),(1059,139102919237789),(1060,105007722922016),(1061,1044953874564694152),(1062,105015844151461),(1063,1139543211641512124),(1064,1139543210634739869),(1065,1080989265095893016),(1066,139100503318685),(1067,12819292332),(1068,6641553030194527731764),(1069,725165861937872960),(1070,88521223381088),(1071,139102986403949),(1072,1139534415481462938),(1073,100617260679318),(1074,127005405552775),(1075,1139548159779184797),(1076,8892375573760652378248),(1077,8560158544446727987336),(1078,972883632921452680),(1079,118207768879236),(1080,968374537145335958),(1081,1085473624411127944),(1082,1139516820409262233),(1083,68727060865084),(1084,968361891083763857),(1085,508942496047562769),(1086,139104731644126),(1087,19608202248872189333364267682101248004),(1088,2140029502323630850052),(1089,623995533130310267332200071364),(1090,139100905971886),(1091,32989040255012),(1092,3689754181594427990020),(1093,76473561146694288360972484),(1094,76473634987712128386293907),(1095,531458844581601318),(1096,139100905914525),(1097,75566866777478066511241399),(1098,9003074085041039229010),(1099,3837377660034230853670),(1100,855784546058444950),(1101,76473634987712128990462130),(1102,1085473625350602909),(1103,51682885550135),(1104,8855464076159572877366),(1105,72846562326915467196104877),(1106,1085498367650955437),(1107,76171219038349435975893196),(1108,16845750444),(1109,562985691106377760),(1110,12080873497),(1111,14026547232),(1112,15905824890),(1113,76171219038349435975631020),(1114,16845873277),(1115,68727664689229),(1116,100617260728470),(1117,1098981675453816996),(1118,1040433780048076967),(1119,1031424932129906845),(1120,35667370430758767011749926),(1121,106115557138606),(1122,103915996954781),(1123,8389287996),(1124,8389165116),(1125,134152566751405),(1126,8117414157133615865989),(1127,1098981675319459891),(1128,9335097462319832473764),(1129,19345063877848428137775132),(1130,14966071328),(1131,1613906),(1132,247720521641435143),(1133,139104731644094),(1134,8389099571),(1135,391858252256043030),(1136,68727664943205),(1137,563017031214342189),(1138,123706400833689),(1139,680108420758126662),(1140,9297861653860683423776),(1141,554007631661555782),(1142,8892344072204706979976),(1143,100066027552793),(1144,117657945956485),(1145,131407143190700),(1146,1040455223679320279),(1147,972895730301067411),(1148,106115691356320),(1149,1126035161874096318),(1150,1126023616330735799),(1151,1013416030843027613),(1152,3689713644246086500356),(1153,623989790068521253647259631772),(1155,8781695141208258961583),(1156,972869339471618183),(1157,132504104640672),(1159,609136019573621941037767655577),(1160,118757994471557),(1162,1085473625350774944),(1163,106115154460838),(1164,75566940564452161588019367),(1165,106115154485398),(1166,105014636109975),(1167,1139548160853319868),(1168,8302003195060381991048),(1169,6308945942),(1170,106115020226720),(1171,124807187701924),(1172,1044962122311188646),(1173,15235195044),(1174,1126035159524974767),(1175,391858251249369095),(1176,1085498367449768112),(1177,1013428677844189334),(1178,53331683188761),(1179,131956697014313),(1180,2109620692289712716710386317246500),(1181,125906229543045),(1182,1108016912255041711),(1183,139104596975797),(1184,1107986125795221654),(1185,4353927054535982620710),(1186,1040435979809628310),(1187,1013428677843796115),(1188,12147204133),(1189,1080943079768596521),(1190,100617462055062),(1191,56631627399206),(1192,1108018015457779889),(1193,138548935098393),(1194,6494006103054195196039),(1195,139104194322604),(1196,139101174472878),(1197,127006546518191),(1198,9076870068535266418886),(1199,8855301925678172479529),(1200,9297978754048064987190),(1201,1108018014384013484),(1202,9298194926832661831741),(1203,37783101318059662709923844),(1204,1085497268071956649),(1205,9335160508864043368630),(1206,508942496181780497),(1207,1139511323186765957),(1208,1080989266974941236),(1209,1080989267109158966),(1210,131956831232101),(1211,810733703222796349),(1212,1085494516071604360),(1213,454896551270432809),(1214,106114684674208),(1215,12953575478),(1216,68916889132202542184530077),(1217,563009334029361188),(1218,373841655125557252),(1219,62128917159968),(1220,1080994217999442085),(1221,31131979875570177766735876),(1222,139104731513022),(1223,15301681193),(1224,134153036587189),(1225,37782916647936049514119196),(1226,1837530776884428881),(1227,463926292258414633),(1228,1135039613288546406),(1229,283758665985802284),(1230,37480832969667857997201452),(1231,2393579367619369442409394106056708),(1232,508942496047636512),(1233,8389353532),(1234,37478951172067865758367772),(1236,292758717542432797),(1238,137455128600766),(1239,486445941273698340),(1242,3837386691973973729321),(1244,139103120842942),(1245,1139528915976200224),(1246,9335178535360200810684),(1247,118761685926095),(1248,105563585773593),(1249,4353679326865501896711),(1250,4353679326866038972454),(1251,14905527725537117085744),(1252,8389099579),(1253,1139545961830031567),(1255,1837521430901375054),(1256,15053106176230070952017),(1258,175375997321260),(1259,288265014660677676),(1260,563012082808430628),(1261,288265014862004268),(1262,8389091357),(1263,247606143699950350403966746630),(1264,1126030763626258622),(1265,33852284393686771224117264),(1266,139104395632813),(1267,9335151512110216241340),(1268,64986478234348858208944182),(1269,1108018014988288166),(1270,9334872255941459755036),(1271,14899724399),(1272,92369178132567),(1273,1085489568940482741),(1274,968374535333134468),(1275,118209782145156),(1276,30239858483222),(1277,8389009453),(1278,292182866996307241781923774486),(1279,68726456885325),(1280,8389140539),(1281,35667149065323536439697440),(1282,869298644079050780),(1284,106115490046128),(1286,860252403705200678),(1288,1085495069048963248),(1289,1819489987478298665),(1290,1008928926910218396),(1291,1139534412930908317),(1292,200664764760108),(1293,307042983687456031321362907180),(1294,1000293032796868319265371406386),(1295,132506655113406),(1296,1108016365720871127),(1297,132506655146199),(1298,56631627014151),(1299,8892375587506359509128),(1300,108312969494662),(1301,57177826205701),(1302,60480052568102),(1303,968378385771700374),(1304,134153036537907),(1305,74357830281905344559374511),(1306,1139514621720789020),(1307,495452590638030889),(1308,515045322516465967765447049350),(1309,1085494518689226902),(1310,1108016365452378302),(1311,1139543211775549621),(1312,1108018014384038060),(1313,132506654974128),(1314,132506654974145),(1315,1139543212245352635),(1316,9076883578782177681577),(1317,132504104681649),(1318,1139543209829458101),(1319,138005085331620),(1320,9076798001593969074199),(1321,12684599364),(1322,119861197504711),(1323,8560262142083711697029),(1324,8389492827),(1325,563012080190726176),(1326,1040453574210543766),(1327,609136625549358428175966994566),(1328,8560316189677488537798),(1329,12684599404),(1330,9224480054319941140686),(1331,9335133491666339160270),(1332,972890232742617221),(1333,8818075149170713075750),(1334,999917878961954951),(1335,8523395679932774531204),(1336,8117490733720645378193),(1337,2398355982998862823446),(1338,292185285143143903719556767776),(1339,1468220762757849127),(1340,33853944789819434383802372),(1341,4132561619851005173821),(1342,8389435469),(1343,463906499438460975),(1344,4353895502396998729735),(1345,2089231806845254059076751080964100),(1346,127005875388591),(1347,9076653868811560542377),(1348,15905824828),(1349,120411020517574),(1350,609133601721721462314133585958),(1351,563017030878896181),(1352,1992356458997280194564),(1353,53332622712861),(1354,84122438541444),(1355,1004367593928802374),(1356,1139548160853319900),(1357,972895729294246041),(1358,132506654875825),(1359,8892375604549595537584),(1360,74357129233564152391721113),(1361,1080989266169634856),(1362,972865490711093381),(1363,62128916791313),(1364,134152700993686),(1365,106115489956000),(1366,132506722099376),(1367,14966595681),(1368,9003056068991047344292),(1369,3689691126247949647876),(1370,106115154460822),(1371,73753367372096930460377261),(1372,9003074085041173471396),(1373,137454927274174),(1374,91819355553924),(1375,1842020078028251140),(1376,122058073063596),(1377,8560181070688718430240),(1378,1035925232349929606),(1379,1085497268139466928),(1380,68723839180832),(1381,1085491220154343584),(1382,34088551882774),(1383,1085491220154384599),(1384,9076870068535266394319),(1385,127558852821199),(1386,125906699329705),(1387,137455128600798),(1388,4353872999243007352887),(1389,1071984270166999255),(1390,132506252337342),(1391,118208842637462),(1392,139103590424749),(1393,1139544861244358813),(1395,292768063391268881),(1396,8818075149170713051206),(1397,8302034753246813757597),(1398,9076798002144061571207),(1399,9076770979996205637767),(1400,67624126308374),(1401,4501537032622733451317),(1402,1044962122512277639),(1403,1130525566757953671),(1404,8302034753247350628505),(1405,8302034753247350726816),(1406,138554573168781),(1407,8892402629995650343087),(1408,1085493419378417797),(1409,9003056070092773687460),(1410,1139544861982818492),(1411,7969930297429825101957),(1412,1071984270166909094),(1413,1135039063399170237),(1414,594265624577617304826616905769),(1415,562985691106394148),(1416,127008022667411),(1417,9335137994716411764893),(1418,1139543212245295261),(1419,8560081978854747472005),(1420,2597141),(1421,436884902144081949),(1422,1108005919353659542),(1423,9076798003793396162710),(1424,1139534415212847287),(1425,8892375602351109079176),(1426,8560329682331811217544),(1427,972865490711134343),(1429,106115154362518),(1430,1040432131183288470),(1431,125906363785380),(1432,100617462005910),(1433,553978492321488928),(1434,125906363785385),(1435,8744801651410700206278),(1437,1031427681311695017),(1438,1085494515534733448),(1439,1040435979809603750),(1440,5839044630),(1441,72241878047170970334658756),(1442,1071984270166999238),(1445,79171347292193),(1446,83569393803297),(1447,27447959558),(1448,15101280465),(1449,9335178535359059845294),(1450,87971199107217),(1451,1013428126947401881),(1452,37782621581100059621113860),(1453,68723033915437),(1454,68723503636517),(1456,72846562344937562689806512),(1457,9076667379610442653865),(1458,6752310054179102392352),(1459,562985691710201881),(1460,64684283618913795192324247),(1461,132506655170775),(1462,74357940935336640959070380),(1463,134154580041892),(1464,9335097462319832539309),(1465,139104194715838),(1466,139104396042430),(1467,62128917061649),(1468,8560329680133324923046),(1469,9261373532570748764310),(1470,74357719556396108056346774),(1471,137454457438398),(1472,76171219011327288455594156),(1473,70126220951332925597876358),(1474,1031430430090764457),(1475,1107989974488637606),(1476,131957302001805),(1477,92919471218838),(1478,9335160519309470974141),(1479,972870438983245974),(1480,1139543212245516464),(1481,139104194404535),(1482,436884902009765913),(1483,34088551882790),(1484,1139543211641372845),(1485,8892344075504449691793),(1486,135254829940859),(1487,59380540940324),(1488,126459138875433),(1489,1035953268285317136),(1490,463926291520200745),(1491,76473413554722349822247069),(1492,3800484172986658922532),(1493,19608202186965514818696072651729846276),(1494,4624934149143260406514033687306397),(1495,2990417),(1496,1783460090947706924),(1497,531458295094239270),(1498,35667149065299893718212646),(1499,9335151503865019818162),(1500,1139543211641315501),(1501,1139534415615705294),(1502,139103322218702),(1503,1085491219684073617),(1504,35667370430758767548358663),(1505,255042852133805447216663412740),(1506,35667149065325183425175590),(1507,999919528229519510),(1508,3689718151694004568068),(1509,531472588476825619),(1511,1918587497650707283972),(1513,14315123789751604518916),(1514,972895727750684819),(1515,14362787959),(1516,85771571437601),(1517,3209981195394148917252),(1518,1013428127752831126),(1519,8892344075503711551645),(1520,508963937866604583),(1521,123710025089228),(1522,1040437629077045417),(1523,68727664549933),(1524,999917878961823879),(1525,1837524728295251974),(1526,123709689569425),(1527,1008928926910300366),(1528,1035953270835454006),(1529,405366852517535750),(1530,885524789128048197636),(1531,17531416839961858464342022),(1532,1139543212849692877),(1533,139103053660317),(1535,122610379243724),(1536,35667370430758766541848598),(1537,999917878961954963),(1538,9335137996365947863216),(1539,76473561164705936614850716),(1540,1044931881915957381),(1541,968389931113570457),(1542,1918587497651042828292),(1543,1783478785128718412),(1544,9224480053219892322476),(1545,1067465272343003277),(1547,3763541157889266212870),(1548,3837386668332997222408),(1550,463904850171043881),(1551,3763487110841554223108),(1552,4353823444801282973703),(1553,4353854987594686193683),(1554,7969961814378463568008),(1555,7969700589106730508424),(1556,1107989974220185766),(1557,31133566525269388095316006),(1558,1315079681447624741),(1559,468429893160902701),(1560,1108020211259728038),(1561,3173191300482848571396),(1562,436884902143983641),(1563,17531343052985563626119172),(1564,968378385771577497),(1565,90713736257586),(1566,279808000370424894123485380652),(1567,14942326625993236824068),(1569,468429893160738821),(1570,463926292795146247),(1571,463926292795170823),(1572,143617668984422448746939432964),(1573,508942496182009897),(1574,531476438915145753),(1575,51682885247001),(1576,15973728319),(1577,51682885427225),(1578,56631627538439),(1579,68727664730189),(1580,4538430527368699109414),(1582,14647106637931078631428),(1583,4353900032388126728239),(1584,35665710034617308832768041),(1585,436884902143926289),(1586,218256615030790),(1588,98531291680769657035685929),(1589,508963938873499696),(1590,508942496181723153),(1592,1159777600484875861610389310281839627114577924),(1593,3837233542096905895941),(1594,35738289045533),(1596,531472590289100822),(1597,15089828495700107870212),(1598,68916889100672946746425501),(1599,1012670619247540833861540921348),(1600,563012082808234032),(1601,1459221260956958724),(1602,1837523628783665156),(1607,123705796796566),(1608,139104396042462),(1609,132506654851196),(1610,132506654310463),(1611,807172572689305748030863581190),(1612,123709890871453),(1613,869295345343062151),(1614,1783494176277905452),(1621,7084108205846258155548),(1622,2089311044680134223620899460161575),(1624,123705863905296),(1628,132506655170758),(1630,69219120609620348250325016),(1632,17281140446292341691412265411371122692),(1635,292768064599228445),(1636,243207575561093124),(1642,123709890199580),(1644,539024550343227673748148215000631007559684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076024,get4 s2076024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1fb82b50195 0xadc12281ce856b 0x321428386950d56 0x29c5f384590b9a) (w 0xf0423c8a59014a 0x17dc16986530cfe 0x160c1298075011a 0x43422780171402)) (q (w 0x5c0df843b037a 0x3442fb843b089e 0x6fe0de8075011a 0x1c0c37581c50951) (w 0x2f2c0c781ed0d4a 0xfd415a8bcf014e 0x1ae20e2cbdb08b2 0xbf44d1862f07aa))) (q (q (w 0xb545008253038a 0x5c5ed845907ea 0x3442c18075089e 0x10ec2fb810d037e) (w 0x1aa20dfc1bd011a 0x409141c58676 0x132422783d1016e 0x1d42fb843b0272)) (q (w 0x23425284a701a2 0x4340de81bf0566 0x7b623f844e8003 0x23425284a70876) (w 0x4340de81bf0566 0x14ec2c28b4484a7 0xf441ea86fd0fc6 0x1f841c584df04a6)))) (q (q (q (w 0x5c5ed82d508b2 0x1d42fb843b089e 0x6f408687dd05b6 0x600081bf000a) (w 0x16124824708f5 0x4360e9802908b1 0x47c264800518d2 0x13ac415862f0322)) (q (w 0x195462383f702ca 0x129c2528c0f0dc6 0x18ba002c5f713ba 0x6fe2a889831292) (w 0x13941fb86b70b99 0x94e23c8a5909d6 0xa8c3aa8859191d 0x584275862f05d2))) (q (q (w 0x1e1c0668cc907ee 0x94c35c83f508b2 0x2340688075000a 0x27fc06280b7037a) (w 0x277421d844f0002 0x16143dc40058bee 0xace617830684a7 0x32b441586f9039d)) (q (w 0x18bc275855b056b 0x136c2e686110566 0x2940538459182e 0x19d436380cb0006) (w 0xdf41bd8c0f078a 0x10ec25384a5089e 0x23406880750bee 0xade0028001037a))))) (q (q (q (q (w 0x11641fa82b5182d 0x13ac2ad83f7181a 0x268c315862f0c22 0x6f40688075011a) (w 0x17dc227837d13fe 0xaca15ac0010876 0x29c5e742d38c22 0x13ac27283f70b9a)) (q (w 0x189a16ac47914b2 0x139c27586c505a6 0x332406583f70cf2 0x1ae41fa8459014a) (w 0x1d406882b505aa 0xadc00281bd011a 0x17dc227837d13fe 0x27f2002c0010876))) (q (q (w 0xa40e942b7814a 0xc741b842d38062 0x11ee4f9875685b7 0x74c1158c6300a5) (w 0x1aac00181931286 0x284c17e80cb18e2 0xdf415a86650cea 0x303c1e286bb1402)) (q (w 0x10ec25384a5089e 0x34403a808d0bee 0x64e0de800113fe 0x284c1fa81910219) (w 0x19cc33c86b50cb2 0xb5415b80cb179e 0x280415a837d05fa 0x3442fb843b089e)))) (q (q (q (w 0x44ff8075011a 0x3042086c193037a 0x174419388c5127a 0x181414682a90546) (w 0x6463d287b30ee6 0x1a920c9c10d0009 0x195463a81cf0446 0x13ac2ad83f71982)) (q (w 0x113c31780b7018a 0x10ec0c982ff13ba 0x1400080d10bee 0xb443164005837a) (w 0x1b44048834109ca 0x65c60b8beb08f2 0xc5e58613031e 0x1422789ff0bee))) (q (q (w 0x2341fa843b0002 0x2ec40e94091837a 0xb414382b902ca 0x19d4497819507ee) (w 0x116404880cb179e 0x10ec227837d17b6 0x6f406880750bee 0x1f12048c001000a)) (q (w 0x137466c41938392 0x72632a84e50ab6 0x18b215ac65519b1 0x13bc15a85c1060a) (w 0x17dc1fb81c905e6 0x13ac52c86ee8393 0x3140e4865513fe 0x344048844f016e)))))) (q (q (q (q (q (w 0x14000843b037a 0x25410f8144856b 0xff4317811f0242 0x1a940c782b507e2) (w 0x13740b2808d0caa 0x72427585f709ce 0x6f406880b7018a 0x14048843b089e)) (q (w 0x47449740958002 0x3140e484eb012a 0x10ec048844f016e 0x400281bd01a2) (w 0xbfc37b81c88123 0x113c08680b7018a 0x140de80d10876 0x208a002c0910002))) (q (q (w 0x1e3c4c68417146a 0x2dc2518cab12fe 0x140de808d00ea 0x58418f82a28123) (w 0x195420b83f70f06 0x2562518c0f0f1e 0x2543c784190efd 0xdf41bd80910bee)) (q (w 0x6f40688075011a 0x113c21d80050002 0x21fc26140918876 0x1aa204ac00301b2) (w 0xae40b28c69043e 0xfdc6238459050e 0x195406d892f032a 0x303c35d86e3012a)))) (q (q (q (w 0x2562fb84a7094a 0x1dfc35382ad0f1d 0xdec1be80950f06 0x244000843b089e) (w 0x3440468075000a 0x271c2e64091837a 0x29c3928c1709b6 0x17dc664812308b2)) (q (w 0xbb4599410d8d76 0xb5c66341c98c2a 0x4e40e485cd0d46 0xc1fb80cb09ce) (w 0x303c35d8675021a 0x10ec227837d06f6 0x406880750bee 0x23425284a7000a))) (q (q (w 0x252068c091037a 0x10ec227837d06f6 0x3440de8001011a 0x16002878e812b) (w 0x18d421884270ae5 0x17c430b880f099a 0x17c449f878081a3 0x304449e8884821b)) (q (w 0x181430b88cb054e 0x43608680048393 0xad620784311619 0x6f403a810d0efd) (w 0x11cc15a84cc821b 0xade0de89f0856b 0x1d9a16ac0950f0d 0x11cc33742d790ce))))) (q (q (q (q (w 0x2ef440a80d085e7 0xadc00284e30946 0xdec35c83ed05aa 0x254000843b089e) (w 0x2ef415a81bd011a 0x1d435c83ed07f6 0x1404a808d0946 0x6f4048844f06f6)) (q (w 0xb5415b80010876 0x15e46288c2a8123 0xad62518a37032e 0x1e2c06884950cd5) (w 0x138c25182b5102a 0x1d404884770efe 0x140868095011a 0x6f416a82b70002))) (q (q (w 0x1663f83c48003 0x2fc22780b306f6 0x1f7a03ac5f70876 0x2363db87c313e6) (w 0x5ba048c28d17c9 0x15444ec862f03fe 0x2cc002878a812b 0x113c048837d06f6)) (q (w 0x10ec3a887830f02 0x129425389f10bee 0x169c4ce84ee800b 0x87c115862b02de) (w 0xd0425f82b303ce 0x1b1c2e285c9050e 0xae407e868f0da2 0xb437783c5125e)))) (q (q (q (w 0x19441bd8c17006a 0x2f405f844f00ea 0x1294002875101ae 0xa64000843b094e) (w 0xfd41fd8802800b 0x10ec227837b0d72 0x18a416d410d8bee 0x33408d878312fe)) (q (w 0x192208dc0bd0532 0x2464bf809104a6 0x1ae41fa811b08b1 0x17dc21d844f06f6) (w 0x1a740f5819e8237 0x14341c8865b0d6e 0x1ada0cfc4db1006 0x16040f58227188a))) (q (q (w 0x29c63f8727033e 0x17dc21d85cd017e 0x17320f5c4db0002 0x7aa0cfc4db033e) (w 0x25fc32442538532 0xad447087c6856b 0x2fc053819f0af2 0x42fb843b0b9a)) (q (w 0x67e14c825309b6 0x23604680910f05 0x67c04688e10f1d 0x128c08d83c308f2) (w 0x23600289f10ea2 0xdd41b8830f1049 0x1aa41588bc48123 0xacc316855b133e))))))) (q (q (q (q (q (q (w 0x193c32d82870d7a 0x35c26d83910b9a 0x4bc19b80908237 0x308401a80fd0572) (w 0x17dc3c7811b183e 0x194405f80d70532 0x1e0c21d80b3017a 0xdec1fa86b908f2)) (q (w 0x2343a8844f0ca2 0x164f8843b000a 0x31405b83910ca9 0x10ec4ff86ef08b2) (w 0x24bc5f9408d8bee 0x246227828306f6 0x1408dc35f0ea1 0x67e000877c800b))) (q (q (w 0x6344598a6b0f15 0x152c439886b1702 0x17dc3c6827900e6 0x2543c7425389c6) (w 0xdf41bd8c0f0d1e 0xa6421d8253089e 0x94e0028001033e 0x98e07a86a704c5)) (q (w 0x94c13181bf0f1d 0xa0c4974253800a 0xdd432a897f04c7 0x1d9c1bd814b181e) (w 0x31c06480b9089e 0x10ec3c682790efe 0x276410780948563 0x303c347878f0aa2)))) (q (q (q (w 0xac4227837d06f6 0x14000843b033e 0x23943c3409584a6 0x43be80f50d4e) (w 0x163c18005012a 0xfe204ac263169d 0x230c555420f82b2 0x94e492826504da)) (q (w 0xac6039854b1645 0x23b4083838b11cd 0x1de2159c47300e6 0x1d8c56a80bd063a) (w 0x261c44442b58fb6 0x88408f8992856f 0x320431785a113f6 0x12fc00b888912ce))) (q (q (w 0x12942538299056e 0xb5621d844f002e 0x151c16dc5f31561 0xad43c4830582fe) (w 0x10ec227837905aa 0x2f450242b593e2 0xad43ee876515aa 0x1d9a15ac00513e2)) (q (w 0x2f412982d58c52 0xad615a89f10ea2 0xdc41bb826d0691 0xad615a811a87ef) (w 0xfe600b8c811111 0x1e2422783790609 0x4bc12943fd8876 0x12942278017056e))))) (q (q (q (q (w 0x1c4a20bc43b094e 0x24ac174844f06f2 0x1f5c0bf85f315aa 0x83c21d84170fa2) (w 0xff43c6420f8946 0x2d6c4ef420f841e 0xba44bf828304c6 0x1d9c0a5837706ea)) (q (w 0x1dfc3c780c70172 0x1a021fec0010876 0x6ea20bc859018e 0x7940ee896900b6) (w 0x151c1a4817b0ace 0xd3c1a682790f4e 0x1e3413c83fc8833 0x1415a819f041e))) (q (q (w 0x2f8417886a487fb 0x98c447865513be 0xdb419b897f0506 0x1e3c1fc824313f6) (w 0x5c15b812f0002 0x2e42fb843b089e 0x93e12781428987 0xf541e2882b0d12)) (q (w 0x18ac31789fb0c22 0x113c00b82b707f2 0xb7a1fcc0c70876 0xa845a789df03f2) (w 0x421d828304c6 0xfe43c745838172 0x1dfc07a84c305d2 0x113c00b82b7097e)))) (q (q (q (w 0x83c21d84a7094a 0xff400282b5033e 0x1164066822c87f3 0x11e41ea86b907ea) (w 0x17dc227862b0c5e 0x1e3c21d83f705d2 0x1410783f9082e 0x1c4a002c2b5033e)) (q (w 0x17cc151892b05d2 0x153c53182aa841f 0x8b627d84f90bd2 0x1a92107c17f041d) (w 0x1e0a127c685049e 0x16343214005800a 0xaa446285df0bca 0x5fc2f98ad50666))) (q (q (w 0x181442b8962856b 0x17c418f8a308667 0x1d4336877f125e 0x1e0406b844f08b2) (w 0x185c10185f70876 0x1d5a03ac7510166 0x10ec03a80c10122 0x129c25286170406)) (q (w 0x1dfa03ac4a3000a 0x1d4405e82d5055a 0x1d74185874e8123 0x128c04880c1018e) (w 0x1d6002807509c6 0x1dfc18f8ad50f11 0x1d44f887510182 0xa3c4124075800a)))))) (q (q (q (q (q (w 0xc7c15182a71086 0x293441940918be2 0xd244128374855b 0xb561fb83230626) (w 0xb52156c31f0559 0x2443bf80c7103e 0x1e0c0028075033e 0x1d62f8893e800b)) (q (w 0xc2e2ef828f12d5 0x1d603a85f1054e 0x17bc43e85ab174d 0x185c31c863b0b9e) (w 0x3043ab43f989a6 0xb1a20bc7a107fb 0x7d414982e716d2 0x252261c6051132))) (q (q (w 0x36c4fc40958876 0xcec30983650caa 0x2b2435445ab8bee 0x30ec27c46299402) (w 0x18b6315854f0b8a 0x289a329c5ab0c51 0x18ba332c06d0a96 0x173430a86698ab6)) (q (w 0x68428386a908fe 0x2f2c19d833906b2 0x32c00182890c26 0x303c35d86750d32) (w 0x4e400b84a5094e 0xdec332874688ff 0x13ac0b8461586f2 0x303c1508b5b0d1e)))) (q (q (q (w 0x18bc31583d50b8a 0x87c1b1466585f2 0x1162314c62906ce 0x18ba335cbdb08fe) (w 0x1e843dd866f85f2 0x18bc1ac8af08cf3 0x4e4335467f98ae 0x197401684588cd7)) (q (w 0x4fc0598abf01fa 0x1d7a341c5f70876 0xf4449a8765041e 0x1d42344c37906f6) (w 0x129c34483c50d06 0x10ec2278017094a 0x1e3a344c19f000a 0x10ec22780170ca6))) (q (q (w 0x303c35d87810cd6 0x5c25284a70002 0x1421d85f7089e 0x19ae34480f50532) (w 0x83e3dd820f0f69 0x10ec22783d50cfd 0x5fc2a482da8cff 0x83c33f82db8fba)) (q (w 0x13240978b8b019a 0xde4335837b07a2 0x67c21d8005089e 0x5dc434466b8d12) (w 0x1e34039854b1582 0x2cd43c78789037e 0x67c344866b051a 0x1714150466b8946))))) (q (q (q (q (w 0xcec19c870a8d13 0x116456682bf0cda 0x1dfc332878e8cdb 0x113c00b80010cd6) (w 0x19b2332c0050876 0xa0c05c85f70876 0xb7c1ae85828cd7 0xf441e242df812a)) (q (w 0x113c00b89350d06 0x19443a845838876 0x199435c83f50f02 0x2eac60f466d8876) (w 0x2f9c5008c2104fa 0x9f621d85f708b2 0xae401a899f183d 0x2cc13e80fd06b2))) (q (q (w 0x1e045ed84590ea2 0x143158be705fe 0x17dc22780170532 0x19b423c83c30876) (w 0xacc3dc427d8f1e 0x1e4c3d9820f037e 0x17dc22783790002 0x4bc5c5466d8876)) (q (w 0x196c314819f0d07 0x2945ed80db05fe 0xa641fa8459019a 0x10ec2fb844f002e) (w 0x196419d82b88c53 0x32c5e78673006a 0x141c35586ec8d1b 0x2f2c2e6833b09ca)))) (q (q (q (w 0x116434680a70c26 0x268c5f382ff17b6 0x18a435c847914b2 0x19940028a010cda) (w 0x17dc22780170532 0x9f43c780f50876 0x1c04382865284fb 0xbfc5ed84a90cfe)) (q (w 0xf041df80170c5e 0x12a621d844f07aa 0xde414c820f05b6 0x83e21d844f06f6) (w 0x83c3cf84a90f25 0x14000827d0532 0x17a427d420f8cca 0x14f4581427d8556))) (q (q (w 0x142c29e87b685b7 0x1ed41fa83fb09f2 0xa840b084eb0d72 0x18ac4d185c50b82) (w 0x1e8433c82f90a9e 0xde433280010f26 0x17dc002820f089e 0x13ac4ef46298876)) (q (w 0x19bc17c8b5b0542 0x113c05c82630506 0x4314877f0876 0x12a2314c005041e) (w 0x18a41ea86790cde 0x14107844f0cca 0x11cc5c744a98876 0x194e22c80cd0c53)))))))) (q (q (q (q (q (q (q (w 0x17dc21d86b907ea 0x1a5c3eb80010f3e 0x141c0d0466d8e12 0x114c15e82bf0676) (w 0xbac17a86a88a0f 0x173428386528cf3 0x53434e866d08f2 0xa0c3b2877b0cb6)) (q (w 0x31c05c809504c6 0x1eec3d687d70182 0x199400084a90f3e 0x14107844f002e) (w 0x2b1a107c43b0bee 0x5dc13882a3042a 0x6fc3b1854b1582 0x2cd4146875d0ebe))) (q (q (w 0xdfc086878a8953 0x33455f8b2d0dba 0x199435c83f508b2 0x10ec2fb844f002e) (w 0x2b02086c20f051a 0x18bc17482a302ee 0x27c4254810d07aa 0x10ec22786650946)) (q (w 0x22e2086c20f051a 0x5f40bb800d01ce 0x23432a81910146 0x1cc4bc87d30722) (w 0xa3414c82af0faa 0x1de404687de8147 0xacc1dc814d0a86 0x17dc239807311ca)))) (q (q (q (w 0x28c21d844f06f2 0xe2c1fa84530dde 0x113c00b86650946 0x6fc21d810d033e) (w 0xacc3ef408d841e 0x218c0c6894f0fa6 0x23422c80cd165a 0x4340cf828d0cca)) (q (w 0x17dc10781bf0876 0x83c0cf8b350f12 0x28e0a688e4811b 0xa9c2f987990eea) (w 0x18bc17482ff0cc6 0x434046837b07aa 0x113c15786650002 0x83c146843b000a))) (q (q (w 0xd641ae822e811b 0xd4016802f01fa 0x1c8435284590afe 0x173435b86a301aa) (w 0x28040df81eb09ca 0xa6421d844f002e 0x2cc2fb8be70c56 0xabc4f884a90f12)) (q (w 0x18ac17482a70be6 0x28c3c3402f851a 0xbc06ac19f0ece 0x11e452c862b05fe) (w 0x1994251808d0786 0x1e92017c005041e 0x46a046c75d0182 0x1a24315410d805e))))) (q (q (q (q (w 0xbe40f5c4eb0323 0x8be3c8820f8cde 0x5343d5897710ed 0x10ec3d288e50566) (w 0x83e117820f0bee 0x5c2117c02f0efd 0x17145ad82a1010e 0x19bc17c83d50c56)) (q (w 0xbc086820f045e 0x421d844f002e 0xbe3c78665000a 0x21e239807311d9) (w 0x43625384a50b05 0x83e60f8a31125d 0x83c26d8a310b99 0x17dc21d87730656))) (q (q (w 0x1ae423c82d70be2 0x185c4f6865107ea 0x2cc05e80bf005e 0x43421d844f06f6) (w 0x13e2107c0050ea2 0xf32117c5470ac6 0x152413e42b38ade 0x1f443b9817f0656)) (q (w 0xbc30b82d70be2 0x113c1bc80bd021a 0x83c3a8843b000a 0x17c40e4420f93e2) (w 0xbc251820f051a 0x141c19c8a1c841f 0xc053861308b2 0xd9a053c0cb17b6)))) (q (q (q (w 0xaa417481611272 0xa042e48287054e 0x2dc2d58123125e 0x188c00080a70272) (w 0x5c01785f10532 0x19d425284a70d76 0x113c1bd8c0f0d32 0x3d421d85f7000a)) (q (w 0x48a13ec781041e 0xd6c30982b9006a 0x12fc23f83d50b52 0x2c5422c879d056e) (w 0xa64017876917b6 0x1294253820f01ea 0x10ec2fb844f002e 0xb5e0008799000a))) (q (q (w 0x4e426483d11111 0x43c982d70787 0x113c00b84a5094e 0xb5e13e80050876) (w 0x1ee43b68139056d 0x1ed456a83050656 0xcac56a42b786f2 0x185223fc7db0ef2)) (q (w 0xd6c2d4847f060a 0xf441ea84c90282 0xe2c1bc86131112 0x5c14c8bdb08b2) (w 0xc1621d85f7089e 0x1324174835b040d 0xf5c0b982a70d1a 0xa1c15c83d107aa)))))) (q (q (q (q (q (w 0xd444486910502 0x32c0918677125e 0x45ed8459060a 0x5c07a85f10532) (w 0xf0c21d85f7089e 0x5c13e82d7056e 0x10ec25384a5089e 0x5ce107802f000a)) (q (w 0x1cc47284cb0769 0x138c3c3881501a2 0xc2c39440d18716 0x116406685f1102a) (w 0xd5c2fb843b01a2 0xbc00284a309c6 0x83c0cf837902e6 0x5ce23982b081a3))) (q (q (w 0x113a103c4db09e1 0xaa2068c43b01a2 0x1e240bf85f10616 0x344251819f06ae) (w 0x722068c02f000a 0x34414685f10946 0x3043d540d1805e 0x31c3aa41c98ec6)) (q (w 0x1d7a107c8ad0e9e 0x34408d427d8182 0x1a6404a80a68563 0x303c35d83c50cea) (w 0x129425385f70876 0x29c1bd8788814f 0x5c3118001022e 0x1e0407a843b089e)))) (q (q (q (w 0xade002802f0562 0x11643d4838b0fe5 0x1cc06d8c55081e 0x2dc3c881230992) (w 0xf1405380950272 0x188c00085f706f6 0x113c00b8379005e 0xac407a843b01a2)) (q (w 0x48e00284a5094e 0x1e9c16bc0c70ee9 0x3443c082b70246 0x98c066866a8247) (w 0x10ec3c8873d16aa 0x2f3a15bc141025e 0xd6c30982b9006a 0xedc21a87ab0b52))) (q (q (w 0x1cc2a484590716 0xc1607a8bdb0e7e 0xb7c23fc1190f19 0x13240a082b7060a) (w 0x45c05383d107aa 0x188c25180010bee 0x10ec227801706f2 0x1e0425284a701ea)) (q (w 0x1401780d10562 0x1daa15bc12309c6 0x1de2182c0170786 0xf4426482df0232) (w 0xadc18280c7014e 0x12943c0812309c6 0x188c2518001094e 0x113c00b8379005e))))) (q (q (q (q (w 0x3d421d800501a2 0x53417940a78562 0x1e5a15bc7a50247 0x32443e941238246) (w 0xb7e06686290faa 0xfd41fd84591006 0xb7c22c42f38946 0x11e42e6850709b6)) (q (w 0xb7e25182f30d72 0x13940d086ad0d49 0x1684401824d04b2 0xfd41f883fb18d6) (w 0x223c11385a285e7 0xbd4352833b049a 0x139427382a105d6 0xbcc35c84790b9a))) (q (q (w 0x17dc09182df0506 0x195401784a30002 0x1a7404a87090d2e 0x113c00b82630cb6) (w 0xa0c42e843b0172 0xac405380050f02 0x34425182b70f12 0x48e053802f0562)) (q (w 0x1dfc113c0c70ecd 0x1dfa091c0d10246 0x21743b342b181a2 0x1c2434b8ab2856f) (w 0xac404a82630172 0x29c3c0812309c6 0x29e21d844f002e 0x48e26484150e6d)))) (q (q (q (w 0x1e2216fc47d0f19 0xbce1bc837b08fe 0x21f422c85791781 0xbcc06e82df0722) (w 0x181415784a30efe 0x10ec2fb844f094a 0x52439d42df821a 0x132420a82f38ece)) (q (w 0x17a428d4305825e 0x116442b838b167e 0x4040f180cd0412 0x1cc0d68543164a) (w 0x17dc21d8c550f16 0x37436c837f0c0a 0x43425282af181e 0xc1421d844f002e))) (q (q (w 0x43be85f7018e 0x193416181e281bb 0x15242bc824316aa 0x16842d48b4b00e6) (w 0xf441ea89870f12 0xc143be80dd06f6 0x46c16f877f018e 0x128c000843b089e)) (q (w 0x2e6206ec6050c2e 0x72424c88571122 0x26341a9820f011a 0x54439f410d8c0a) (w 0x1d544488c6d07f2 0x25b439b41c98932 0x22441fc812f02a2 0xcdc1a981c90182))))))) (q (q (q (q (q (q (w 0x83c0468499131a 0xfe2086c605021a 0xadc3b38cd51122 0x18144c683530c46) (w 0x43415880c70f0e 0xbc00284a301ba 0x1942002c0a701a2 0x54c129402f8876)) (q (w 0x17cc0bf82da814f 0x37645f8c7c81a3 0x2a1a086c0cd1681 0x231441b41c990ae) (w 0x218a107c35310ae 0x11cc08342b18356 0x9c40fa42df80e6 0xa6408d430584d2))) (q (q (w 0xfe640f87828787 0x5c21fdc1530f05 0x5343b741718d16 0x1cbc3e1447982b2) (w 0x17cc0bf88ba88fb 0xcc6278a9088ff 0x113c22a84c5002e 0x17dc21d8923014a)) (q (w 0x9b426144a9800a 0x12fe1a6836f04ca 0x1d42261c0c91991 0x1425484cb98a6) (w 0x141e34184c48953 0x263446d84090975 0x248c06685068aff 0x67e00284a9033e)))) (q (q (q (w 0x18dc2dc82371109 0x17c42b4842917f2 0xc142c685b48953 0x18dc1ed8317110a) (w 0x17c430b85690c6a 0x160e10787e88a0f 0x160a2d5c8ef0ead 0x3343c087670c0a)) (q (w 0x2f466445839246 0x115401989f10b06 0x17dc21d844f002e 0xeda2c1c0051246) (w 0x160c3bf461587ba 0xac22c1c0050996 0x90c42442b1851a 0x33416f877c8c53))) (q (q (w 0x160c00087871246 0x1152000c005033e 0x5b415045838716 0x304261416d85ea) (w 0x10ec2fb84550066 0x132c00080051246 0x9c42d84005800a 0x352261c5410b0a)) (q (w 0x140cf8001018e 0x161468b2c8003 0x35619d824d06c9 0x7920cfc2230341) (w 0x5fc5c28549104a 0x20042a385b08343 0x2502265c7ab0f4e 0x2fc32e46538c12))))) (q (q (q (q (w 0x2bf4012465d8166 0x82c42b466389f2 0x199630282c703b6 0x19ae3b980bd0eb9) (w 0x109e21383830769 0x19b63b380bd0ea1 0x19de1468b631185 0x146233fc17b11a1)) (q (w 0x163c2da45898b12 0x163e442863304d2 0x18ce2b1854709ed 0x7d2341c57103e9) (w 0x152c420468d91a2 0x1a32043c073010e 0x8c44428b3b124e 0x1524346c1e103ca))) (q (q (w 0xdb2348c17f00e6 0x16c006414f829e 0x2314151436d80ce 0x1a360bf868c8d2f) (w 0xaa234cc035183d 0xa3c410469f8bbe 0x1432351c2a70546 0x32353c57d0336)) (q (w 0xfcc2d146af908a 0xde411646b18b52 0x108c2c7422d889e 0x151c1b6868c8b1f) (w 0x9a4498436d908a 0xe0427c468d8b1a 0x8e432446b78aca 0x2214182858d03c6)))) (q (q (q (w 0x285203ac075062e 0x163426546b987ce 0x188c18c8891060a 0xfd434c44cb8b32) (w 0x10ec22c87ed057e 0x303c23a889e8d33 0x1af611881ba88eb 0x276a35fc1e503c2)) (q (w 0x28642ae46c58446 0x1b4609e8aa68d8f 0x21ea36acc970981 0xc441fb46df8276) (w 0x52c18883768dd7 0x1bae0a586ea8623 0x1bac1a7826506e9 0xe445e142658296))) (q (q (w 0x1bae0ce888086eb 0x13fa378c4150b4d 0x1bce59f829311e6 0x237a37bc54915e9) (w 0xce40e246f98722 0x12644488804838b 0x2a642f086328dfb 0x10b41e646ff8bde)) (q (w 0x1cc430c84230e03 0x185c25f47039532 0x1be606d86f8897f 0x191c384cae10691) (w 0x1914204898c8e17 0x195c164470f8c2e 0x8341a44657858e 0x52c43a881706e2)))))) (q (q (q (q (q (w 0x15ac42b4371864a 0x279c5ba471396ea 0x2dd418685b08e37 0x13ea186ca9d0b0a) (w 0x205a390c385030e 0x32f44ac84810566 0x26345b9870f0b26 0x1d7c2f78ae10692)) (q (w 0x180418687630a5e 0x429086230ec2 0x1b545a786e88567 0x16e236ac5f70876) (w 0x292c1c083cd083e 0x1f4230cc4f50c32 0x2a8a392c7970a66 0x14d43bc4729926e))) (q (q (w 0x20940f147318ed2 0x291c2f086188e7b 0x18662b185ef123e 0x2ffa39fc5210619) (w 0xf9c384898d0e1e 0x17bc3008805102e 0x1fb639f87290f4f 0x25643fcc59316e5)) (q (w 0x1fb439f87290e12 0x202606387788fdb 0xb5e404852f05ad 0x20263ea852f0fa1) (w 0x15fa16bc26505ad 0x1c24402898d0902 0xb540ac85ef0c02 0xc3422882d705ab)))) (q (q (q (w 0x164c28c42d78a42 0x62c26f86010aff 0x209445e8c0903ba 0xb5c191831312b2) (w 0x62e14c85210fda 0xc4c4ac8a4b1071 0x14d43ef8563123e 0xb5e30b85211742)) (q (w 0x994407c0c70eed 0xacc0c582d70f36 0x14cc3af418b8002 0x1eac29a879084cb) (w 0xb5e16b879a8567 0xb544b847ed8fda 0x1ae635c881685ab 0x1144186809105a9))) (q (q (w 0x25d43ec42d58a42 0xab63d48691055a 0x209445e807303c5 0xb5419183131043) (w 0x62c3a887ed055a 0x1f7a0c5c0010a42 0xb6a156c79b0a6a 0x1d7a16ac3850302)) (q (w 0x1e6216dc7630c32 0x16e230cc79d0c32 0x158c4148c0707b6 0x31c20c48278bde) (w 0x5644138775149a 0x9e443a837706de 0x148416d86190f1a 0x14b429485250002))))) (q (q (q (q (w 0x16c216dc18b0002 0x158c1bbc73d047a 0x1dd4412807312b2 0xc9418987690ef2) (w 0x2564412883a8833 0xc4c3a987630ebe 0x209c0638418904f 0x14a4296852105b6)) (q (w 0x10660c580010a4a 0x1cc4ac882506ed 0x1d543c887ab1002 0xc7c18986230832) (w 0x14a4296852105b6 0x62e0c580010a4a 0x256419183490ff1 0xc4e2188b9085b7))) (q (q (w 0x40de852d0fd9 0x1cfc29282d686ef 0xdba16bc5210c32 0x9e42fb8c4d12fe) (w 0x1ee220cc00105ae 0x10643ce84bf189a 0x10662fb80f508a2 0x12fc3f387a712e5)) (q (w 0x3d422887ed18a6 0x420c85290b32 0xd7c0c5441986ee 0x138c16b872886bf) (w 0xb5e00080910a5e 0x14a43848b7f0559 0x18643cc86170b32 0x416b80910a42)))) (q (q (q (w 0xddc20c835f0946 0xc9445640918316 0x2460c58091063e 0x62e3ed85290fb1) (w 0x130a048c0910f05 0x22f42bf42d78ad6 0x222a1afc60103ea 0x11241e683778702)) (q (w 0xd7c00682970bda 0x185c30086f715a6 0x1744088848c852f 0x161c56841118baa) (w 0xcb42c689568833 0x149c4d744499122 0x14e0a08052891b 0x16ba25fc1310ee5))) (q (q (w 0x25ac2c683cd0802 0x224418c849b0926 0x2ae218cc5630eda 0x4e41b344018a72) (w 0x15fe2cb88da8987 0x18d230cc61b0d05 0x18ea30dc56f0936 0x186644886390c32)) (q (w 0x18622bfc70f0afd 0x164c48346838932 0x1cfe2bd8c3c8def 0x126c215807d07d5) (w 0xa821f5c56f0702 0x121c08a456f82c6 0x2bc244844a8f23 0x2be149889305ce))))))))) (q (q (q (q (q (q (q (q (w 0x23d2244c3e91825 0x12dc5e347a788da 0x1fe63038a208fdb 0xfe2400c28d1275) (w 0x151435b43f9822e 0x20962ff8bca8d6f 0x184a023c471008d 0x17bc31946138bfe)) (q (w 0x1c862f987208c67 0x1062413c6091465 0x17bc30d44198a7e 0x20a60fe8a1a8c37) (w 0x304241bc52d1831 0x17f412f48398c0a 0x1a9e2fe86a684bf 0x1862410c5431041))) (q (q (w 0x17bc34146198bde 0xc2e146830a8d07 0x2ed234fc5cf0d3d 0x17fc610419b8336) (w 0x21060b48ba89077 0xa2a421c9851791 0x17f40cd428b805a 0x132e19584ca8337)) (q (w 0xad2422c52f037d 0x17fc34c42b586da 0x272c5de87fc86db 0x21665a185ae8d33) (w 0x17662ec85e5059d 0x73a42ec9bd102d 0x4fc3a7452b8a56 0x1241db48638272)))) (q (q (q (w 0x14ec37b486781fa 0x215c26f80af03ea 0x8cc2408648815f 0x151425485b1093e) (w 0x163458a8a990ac6 0x12a630b891f110a 0xd52434c0c70ed9 0xcbe197857f05c2)) (q (w 0x1d84435c0bd0eed 0x21d644286a290e7 0x2e843cc85250f35 0x1e5c29687d28f33) (w 0x99613287528f2f 0x1e76294852d0f39 0x185c37b8885015d 0x2be26f8b710be2))) (q (q (w 0x21ee3c685350ef9 0x10c4442858d0b5d 0x158c30b84a9123e 0x128c2c18b448953) (w 0x21fe43d80008b07 0x29409c80f7179d 0x113c36a84c5002e 0x10ec22b84550066)) (q (w 0x128c28080910bee 0x43cc861715ae 0x1c944e58be28dab 0x2b5c3008bf90daa) (w 0x1e6429086170b0a 0x137c44a46d58002 0x148421d85630bde 0x2402440c6d50002))))) (q (q (q (q (w 0x115426080a50066 0xde408c84a308ae 0x22043cb844f002e 0x138c00085f70876) (w 0x162c1e641198daa 0x16bc440c48f092a 0x158c29084310ffa 0x21fc08c86d50002)) (q (w 0x2dd416b88568233 0xc14451835e85af 0x16142c18ad68dab 0x4290843b0c2e) (w 0xfb460f45838bee 0x113c25d80a5002e 0xcc5248b530902 0x128c22b84550716))) (q (q (w 0x17842e98b7515ae 0x10ec22885830bb6 0xfb62fb85010232 0x29242e98bbd16a5) (w 0x128c22a838b168a 0x161456b86011396 0x10ec1f6861716ea 0x46400085210bee)) (q (w 0x4292878a87db 0x1f4a1f6c3ed0f12 0x10ec2274481903a 0xba444383188b07) (w 0x5842ed87fd102e 0x160c1bc822f09ea 0xd5c0008521018e 0xfb42b185ef0232)))) (q (q (q (w 0x11243b343198122 0x158c2f780c7102e 0x16e218cc31907da 0x4e41b38243115e) (w 0x205c26582e90ed6 0x148404883190f4a 0x158c2f784e30002 0xf3218cc11907da)) (q (w 0x132e24784951396 0x9a434188810e05 0xc6421883130b5e 0x429083ed0ac6) (w 0xc4e08c809106ae 0x255c20484850799 0x2edc4f28a3f0a0e 0x17c414682d709c2))) (q (q (w 0x129c41d8c1e85af 0x314c06b865101fa 0x10ec05980bf027e 0x102662987808633) (w 0x21d2242c7510946 0x1cc59e45078be2 0xc4c08c84850a0e 0xc4c16b861715ae)) (q (w 0x149455944858232 0x1324016831907a2 0x4fc06b865101fa 0x113c00b80010166) (w 0x14943b046838876 0x1b403a47038ebe 0x13040a084a31746 0x16342db840f0992)))))) (q (q (q (q (q (w 0x1a0c381850704d2 0xb5c242848117e2 0x2441ab80010a42 0x1dd203ac3130232) (w 0xde42c142d78a4a 0x1d4189817f045e 0x116c0fa40758232 0xf32117c5f1110a)) (q (w 0x12542f0891f0b1e 0x5fc37f8633091e 0x464189807507da 0xc4e297878c80eb) (w 0x20c5c9750315 0xc4e03a87890626 0xfb63ba852f0ef1 0x2cfc2f4829306bd))) (q (q (w 0x1e321afc1ad10ae 0x14a43c5445b80ea 0x1ea222dc45b090b 0xd7a283c7ab0a52) (w 0x137c33f80010a42 0x46418980010a42 0xa5a1afc00108b6 0x137c33f85ef05aa)) (q (w 0x429083130232 0x7a417589de852f 0x1c341e08c8285ab 0x1c3426c8af288b7) (w 0x2acc0b083c109f6 0x19e422782a106f2 0x14842fb843b14fe 0x138c14182d50002)))) (q (q (q (w 0x163e05c80c90cb6 0x163c376845b15e5 0x32404a82d50dba 0xa0c13184e30172) (w 0x141c3f385f70876 0x4311835f052e 0x1d408c81bd0122 0x1e32048c3130bde)) (q (w 0x1a0c3b142d58a52 0xc643b0435f8faa 0x41af85290fa6 0xcac46782be8633) (w 0x2f432887790a06 0x10ec3ef876301ae 0x2cd43f3817f0bde 0x408c83130122))) (q (q (w 0xd7e2fb8075052e 0x2fc19588cf06d9 0x1d8443980b301ae 0x5fc2f7835f0a52) (w 0xc4c0488b350fce 0x1d414b80010232 0x24418981190d22 0x24601581a280eb)) (q (w 0x7d208cc2db1009 0x20a427741a38466 0xbb417d86a88467 0xbee2248850852f) (w 0x12ea189c0d70f01 0x115a1afc3c70792 0x110c61144418882 0xf6420183cc8887))))) (q (q (q (q (w 0x36e06d89c287b3 0x25ea1a3c3470da5 0xb6c38d44578506 0xa0c0cb82be88b7) (w 0x17742f582c68977 0xc8c1a48b8c89df 0x163e20a87468647 0x17760f781f106a9)) (q (w 0x1332319c4af15ad 0x2ee41174651883a 0x19e64528856845f 0x1c7c51b89970b01) (w 0x1d3c09b87368cff 0x1a460158bf4826f 0xd9c1b182590389 0x110e2218c7a8da7))) (q (q (w 0x131237fc53b09e9 0x114c433470d894a 0x35414b44538716 0xd9a35dc6bb0da6) (w 0x11f43d7471b8486 0x1dae06c8c5c88fb 0x1a7214bc2970da5 0x724442469d8dce)) (q (w 0x726302828d0652 0x1b9e3b085290ec5 0x1de63bb85290ef1 0x1e963e285290f85) (w 0x1eae3e2852f0f81 0x107e20f84290799 0x8ba267c151099d 0x1824614422f83e6)))) (q (q (q (w 0x101c2cb4805835a 0x1764235823d0a2a 0x181432386490bc6 0xb7607582dc8a2b) (w 0x1766259846d08c1 0x209c28b88a303e9 0x2aec2f0861d0c3e 0x20761a68585153a)) (q (w 0x182c47e85e30bb1 0x134e0a884d2904f 0x1182414c58712b9 0x7c006483b8baa) (w 0x21d60c78c4890cf 0x6da440c3d50ab9 0x222e28c8517008a 0x299a44ac0750f09))) (q (q (w 0x10c41e588950f4e 0x1cea44cc48f099a 0x114167489f8276 0x22b62e78c309147) (w 0x1942101c4af0405 0x300c43346518962 0x11b420e839714da 0x2c8444a48b38962)) (q (w 0x11842f3851e917b 0x180c43e48bf8c0e 0x23462568898919f 0x176241dc5cf1075) (w 0xe8c5a245d98c06 0x2b2464e48df8b22 0x180c259898c91cf 0x42c037873a91db))))))) (q (q (q (q (q (q (w 0x32e402281fa91df 0x15be180856e91e7 0x3f4015802d0a1d 0x17ac230402b944a) (w 0xcdc47648f58bbe 0x241603a87b09203 0x1582486c0010f79 0x292a2b0c6ab0e3a)) (q (w 0x12dc1e649138526 0x219a498c4b9124b 0x181c588847115de 0x1ab43504867873a) (w 0xe4c4c286ad8dc2 0x12340fe81ce8dc3 0xa1c350448d82ca 0x1604359871f057e))) (q (q (w 0x1b8600085f90dc2 0xaec01680a91865 0x66c62f88370572 0xd82054c1970bf2) (w 0x11bc26a471f85f2 0x24fe25988ce9273 0x2bea4a1c617123d 0x32406f4949892e)) (q (w 0x319206fc2830172 0x12cc49c49578172 0x143453b850a9273 0x2cc05f865a92b3) (w 0x25a629a800092bb 0x2bb24b6c4b115d9 0x1b545a24975895a 0x15042f0861d0c3e)))) (q (q (q (w 0x246a30fcad70b0a 0xac236ac28d1936 0x317c53a42b181ce 0x23744bd497789b6) (w 0xa9c5bc86a291bb 0x20a61d188288d47 0x1c7a295c25d0a55 0x7f41b3471f84ba)) (q (w 0x2ac09241fd840a 0x2636241811492f3 0xeda4cec2f110e9 0x2c3a4cfc3a100b2) (w 0xfc420d49a78506 0xd9a4d5c4c9098a 0x2c7a4d7c2ff026a 0xc7c58544ad895a))) (q (q (w 0x26ce07084c89363 0x7d2120c2410115 0x16e42db8215047e 0xa1c43a49b785c2) (w 0x244e489836e937b 0xc460a5897d0621 0x1b8240ec6091039 0x10a454f40a98152)) (q (w 0x20a6303882892fb 0x9024e1c5650611 0x182c55042418816 0x12724e6c471138f) (w 0x21d415f49d38796 0x18fa4eec5cb087e 0x100c1ff89e78fee 0x1ace3598a8087ff))))) (q (q (q (q (w 0x1c2630187090e1d 0xed2385c6030e15 0x28a41dc49ed80ba 0x27e62598a6693e3) (w 0x233a4fec0691529 0x5d2502c58b0972 0x14e44144a07802a 0x282e3018a409053)) (q (w 0x182c14a80ed0595 0x283e6178c368597 0x21f250cc61d14c9 0x185c3238b53047e) (w 0x20b641688389437 0x11c4588839d13e1 0xb8410581a293e3 0x24cc22380f08347))) (q (q (w 0x82e30184b308c2 0x27ae2e985cf13d5 0x287630483a10abd 0x6cc483823f059d) (w 0xb8415349078c12 0x2b44a24a21851a 0xa345b685f31442 0x7cc2f9860909be)) (q (w 0x18741e640ad83e2 0x13dc10a82aa9443 0x7d210ac5f3030a 0x137c05682150dee) (w 0x1c8400640ad851a 0x182428c81b5144b 0x28a20dac0ad09be 0x15d444184f7143a)))) (q (q (q (w 0x22a42f6844b0792 0x17cc14684df0c12 0x6d42c280af015a 0xa3426f8214815f) (w 0x2892057c0af036b 0x6cc483872d0086 0x2b414684df015e 0x112e2f98ab6815f)) (q (w 0x157e30483a50abd 0xf3418b85870ae9 0x28a41c382ab09ee 0xc5e2f984df001a) (w 0xc5c27d81870019 0x6cc0da81f50c42 0xa34304851b0a2e 0x2bc2af80ad0be6))) (q (q (w 0x18c42ba431789be 0x7d42f681b30b12 0xaac1e68621088a 0x61c27d84f7070e) (w 0xa3430481b5001a 0x137c2af80ad0be6 0x2b605783170746 0x13f2057c4451135)) (q (w 0x6d62f98187070e 0x2b218bc0010f09 0x252c4af40ad8a76 0x13f638e8880870f) (w 0x20aa2afc25b135d 0xd8c317821f07a6 0x161e5648a0106ce 0x67e1ca869d033d)))))) (q (q (q (q (q (w 0x1932269c43709a5 0x162630685c115d2 0x2262156c79d0559 0x52446645ed895e) (w 0xdde2f783768c63 0x80a34ec1591271 0x11b432842038c3a 0x1cb622289748ca3)) (q (w 0xffa3cec54512f9 0x17fc06d43ff8972 0x22660d189b681b7 0x67a44dc4b913cd) (w 0x1514254419f806a 0x110e2ff84428953 0x3002246c5270919 0xcec53945ff8bfa))) (q (q (w 0x1ace2fe86b2920f 0xcc249cc4710209 0x1494015432f865e 0x26411a808a8057) (w 0x14943c4408b8142 0x10c450840a18f16 0xcc60ac88e4846b 0x257e23981590215)) (q (w 0x137c29080e31705 0x25d600082ad0e52 0x31c26b8c990e61 0x4144ba8399075a) (w 0x257c034805d001a 0xacc156815908e6 0x2e0a159c0010662 0xcc626f85210016)))) (q (q (q (w 0x11cc1c5810d0209 0xab405683308733 0x24a2198c0010e52 0xe64198800d1212) (w 0x148439482ad09be 0x244447284730002 0xab623981590566 0x1a8c41185d30a35)) (q (w 0x6bc432873d061e 0x17c0d0818b0742 0xace0008521001a 0x214c05380bd07d9) (w 0xab400086af014f 0x2159c2b30016 0xacc03581a1014e 0xb543c540a7855a))) (q (q (w 0x1d9406087ac8567 0x29c156811a85ab 0x2d62053c00110f6 0x19ba08dc2ff018a) (w 0xab617c83790c5a 0xb7a198cad317c5 0xee41c58459019a 0x148421d844f06f2)) (q (w 0x1cc23985f70002 0xdb21ccc87f05bf 0x1e3a10ac2150502 0xe641e1428180ea) (w 0x35c0028972875b 0x1fca1f6c18b019a 0x135e038843311ae 0x1d1a316c52f0e96))))) (q (q (q (q (w 0x3f409d862d09ae 0x2fc0598c1f005a 0x2d04491838b07ea 0x62c4b8850107da) (w 0x10ec00087ab10a6 0xeb4053887f0732 0x3f41ac862a87db 0xd401685c50572)) (q (w 0x2fc0598c1f06da 0x160c1bc80d10f42 0x1cbc280892307ea 0x15d226bcb410716) (w 0xe0405f80b3042a 0x17cc0bf80d109ee 0x137c26b87a308fa 0xa0400085210a02))) (q (q (w 0xe2c1f683ad10fe 0x29e03a80a71682 0x4290843b0459 0x29c283817f0be6) (w 0xeb443f82810002 0x2cd43f340a787da 0x2b418940d18a0e 0x21fc1d680d701a2)) (q (w 0x29c3bf83ed0002 0xe643a840a7875a 0x1a3446240a7814e 0xcc430f40d18ef6) (w 0x148405384df0d6e 0x75c0fd42158002 0x10c429082151422 0xb6210ac001014e)))) (q (q (q (w 0xe044e1422d82b2 0x296453d843c8627 0xf32198c3c11346 0x137c000852115a6) (w 0x1464118888a8733 0x173c2c283ad8b66 0x14841cc85650626 0x137c05384310002)) (q (w 0x16142d74215842a 0x182420c83cd0aca 0x10c40008521042a 0x18ca10ac4df014e) (w 0x29c10a83138c3a 0xf141c8865c842b 0x171445b43998f86 0x140c1cc82bf07db))) (q (q (w 0xfd421d80010f86 0x17dc62980d71682 0x209405f83448733 0x314c00085030722) (w 0x1e2c1a2c0d71682 0xfd623b8215097a 0x7d220cc49115d5 0xaac2f4828f0896)) (q (w 0xad406387a28557 0x1f0c0c9852d0f2a 0x1d520c9c5990eb2 0x159c06381f5170a) (w 0x1d4c34682790b72 0x10643b0874f0a5a 0x12bc2188521045a 0x2dc37c811a856b)))))))) (q (q (q (q (q (q (w 0x28c3b3411b8876 0x1afa051c11b0ea2 0x28c3b08073010e 0x64c271852102fe) (w 0x85425783f5056a 0x21e25e8001014e 0xb6408d814d0ed1 0x1dda051c7530f36)) (q (w 0xb643a4814d0abe 0x14b43b084731736 0x1ea404a87168833 0x112e27180010a6e) (w 0x12f43a882b705b1 0x21c225811b095e 0xad40c984190146 0x166400084bd07ea))) (q (q (w 0x12bc053821509c6 0x10ec46b8172810f 0x17cc0bf82aa8147 0x1d9405e82d501a2) (w 0x14b43cf868d0146 0x1d404380a38fc2 0x29c10a80010a42 0x235c27c40878f02)) (q (w 0x215c2b38ac70412 0x181430e84af0c8e 0x4290843b010e 0x1d40514087814e) (w 0x85405380010a42 0x1d544d387588147 0xedc1c58417005e 0x4290827903b2)))) (q (q (q (w 0x1adc0bf81610702 0x21c55683cc81a3 0x29c00085210f3a 0x64e1cc87ae8237) (w 0x4ec388890711cd 0x35c1a287490a6e 0x19220ecc3310002 0x162c25a813b1092)) (q (w 0x64c0ec83cd0e82 0xcc40438215097a 0x29c2cc84e30146 0x9e413d80d10ea2) (w 0x29c218811b0486 0xfb41ba40d18146 0x140c05f80b3057e 0x42fb83311682))) (q (q (w 0x8543cd80d70876 0x28c053859909c6 0x34606887930ea6 0x189a08dc2fd04ad) (w 0x16bc19b854f15e2 0x4bc229413b8c92 0x128c218838117be 0xf342c5813a8327)) (q (w 0x128c05e87770326 0x10c42908c531682 0x35c0518087014e 0x34429687610f6e) (w 0x1e2a068c2150002 0x1adc1e6413b842a 0x2294563858b0412 0xccc0c9c4310ace))))) (q (q (q (q (w 0x2e1c18241d98a42 0x1ccc35b879d03ae 0x215c3be81d90c0a 0x21c05385210326) (w 0x409d852d01a2 0xe2c46b83b281a3 0x5cc3be413b88aa 0x29c21d844f06f2)) (q (w 0x5ce000852d01a2 0x64e1c0856510b1 0x10620ebc2df01a1 0x34407a80010946) (w 0x8540b981d70f36 0x17dc09d80a3014e 0x28e06880a70876 0x1f0c11681930e65))) (q (q (w 0x34423981730146 0x14842288215010e 0x21e05384310002 0xcc4051c4e90879) (w 0x282068c00114b2 0x1d4209dc001010e 0x2a5c266417385be 0x16bc59b83e70716)) (q (w 0x9942398585114e 0x10ec03a85f702e6 0x29c21880010a42 0x1462043c13b010e) (w 0x18042f088a90462 0x128c42b840882e7 0x28440b98ad71576 0x10c400085210b0a)))) (q (q (q (w 0x64e09d8087014e 0x4ec0c985851149 0x429080a70862 0x7cc2cb8838814f) (w 0x27140e7413b83e2 0x14ec1c284fa8327 0x137c29d881283af 0x12cc57641d98c0e)) (q (w 0xea41d641f38c06 0x137c303851702fe 0x17cc29c83090802 0x8b609a8ae6842b) (w 0x1f32118c50306d9 0x4fc029425780ea 0x88c115851080a7 0x9962c988a88457))) (q (q (w 0x1fd2155c0690205 0xad62fa852d032e 0x297216ac94914a9 0x1ac58b42d988e2) (w 0x2d04281819e85bf 0x406c88250c26 0x67e0c081e481b3 0x7a182c53f074d)) (q (w 0x185427a433196a2 0x174452743458702 0xdd62ea8b6e86db 0xe660748471164d) (w 0x321d3c28d10e1 0x11c4488839917aa 0x11bc07289468753 0xe6e1cd83ba875b)))))) (q (q (q (q (q (w 0x85e10b83e90aed 0x26ba1d9c4710215 0x21bc53743e984c2 0xfd62a889d087db) (w 0x295a164c93d0591 0x1bc613440180d6 0x105e1e389d28813 0x296220cc6ab09f9)) (q (w 0xf1638e83c50aba 0x224a225c5391039 0x11aa229c1f51152 0x11c4204446b9232) (w 0x11f62c384c88813 0x135e10e82210a21 0x67a04ec07d0139 0x2944287419f80d6))) (q (q (w 0x172c21c85c7057e 0x13f619d86588873 0x265421e801706fd 0x296c47386ab0db2) (w 0x140e06a89870992 0x16ca009c01318e5 0xf2c50c45078aca 0xb5623682d48a1f)) (q (w 0xc7c2f889911495 0x200438387e88a23 0x64e0c781928abf 0x108c32481a30b69) (w 0x12541e684b50b16 0x2a642b1891f091e 0x242c3bf44238c2e 0x161e461877e8ac7)))) (q (q (q (w 0x1dfa2d7cb750f99 0x33c54145cf863e 0x1cb44b683cc819f 0x180430e86468c27) (w 0x187e2ea8aa88c2b 0xed453680650019 0xe74219846d11ee 0x1dfc05687c08c5b)) (q (w 0x1a3614489bc8c67 0x29e2351c4b70a1d 0x1afe27586af87aa 0x113c5ad81910c5e) (w 0xa0c31585c30192 0xe744f6800c8df3 0x1baa383c4711622 0x17e43fd82bf0446))) (q (q (w 0x2a5408146eb8506 0x180c58e41038556 0x1c461f884c88557 0x2b7a394c9b31355) (w 0x2624151472d81ca 0x1cbe18f8817101a 0x1dfa0d0c0730341 0x3ac49c47318daa)) (q (w 0x1cf603a87e28e67 0x67c20082df0aed 0x22f413c854b158e 0x12cc199419f8862) (w 0x1006489865685bf 0x195e29f839d003d 0x1032328c4a10ca1 0xb22206c3970962))))) (q (q (q (q (w 0x12cc47e86490bca 0x195c0cf860b069a 0x19420cfc43108da 0x1f32164c3c70796) (w 0x1d6a258c5f70bea 0xc142134087810e 0x1c23980691646 0x246a182c383078e)) (q (w 0x21c060877f11e2 0xf32043c19f060a 0x21c1a6820315ba 0x29c3b840878f1a) (w 0x80e2a28ac6833f 0x206a182c9150efd 0x3b44a3447381de 0x11ce2368473001a))) (q (q (w 0x1dfa328c0a70f99 0x29c3c2465793e6 0x21e04384730e97 0xf4c20d8baf0ab9) (w 0x106e0c182a287a7 0xdbc4198a9d1589 0xd7c03289f488e7 0x151410b85770136)) (q (w 0x85e21a85b70b6a 0x57407580010f91 0x256c11d8797042e 0x230c33b836b0b1a) (w 0x245c239831d0636 0x242c4f9891b0daa 0x5761468605069a 0x5744858aaf13e5)))) (q (q (q (w 0x5763bf80870f1a 0x57418f85111411 0x1db20aec78d0efe 0x1d43b8421791fe) (w 0x13e027877e863f 0x1d621afc98d0249 0x30402745118182 0x16de070882a8aef)) (q (w 0xeea220c4a50881 0xee61dc851d07b2 0xaf415d803101bd 0x39423240318506) (w 0xaf434682b881bf 0x11e464c84d087b3 0xc044ce44a58ede 0xb8a268c0b90192))) (q (q (w 0x35c3c242e38936 0xe402083b881af 0xee603a87bc8073 0x14762c884b910f9) (w 0xaf41ec85570239 0x155e54583cc857b 0x74a33bc5bd13b9 0x100c481468d8b3e)) (w 0x143c5328643078e 0xd410e8bf68dab 0x7538b46 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,852055),(2,1040432131384615062),(9,468412297619251205),(13,7674638256168252850309),(15,1044953874766020741),(16,66498963705999737574629509),(21,35667112162828185403334663),(23,47833453879321),(24,4353818945051959926808),(28,70126220915314025257164935),(30,999917878961578119),(35,999917325045055623),(39,8412152194057900466201),(40,31434395815932269334568977),(41,79792683055667943508590596),(58,2072663),(67,123708011634800),(69,62871743399174749788635270),(70,123157383151712),(72,10847144912193109417993),(74,224855966801973),(78,62871706577752443885592718),(80,15436906601),(81,59930430971995),(83,1843287),(84,83818490218491243024018399850365588714052774487441412),(86,127008962437301),(87,76473634987712128990503090),(88,968373436022988947),(103,2089231806845254059076751081005060),(104,68726993674327),(105,1787959290313760772),(106,508942495712141344),(107,117651435364375),(108,391856052226031635),(109,391843407506776071),(110,66497672402382233890193565),(111,74357129233564152391475347),(112,8389271629),(121,963855542610223238),(129,972865490711134354),(134,10134151238),(135,9224371956933029240979),(136,9039904516195933970589),(140,1139544861647274177),(141,562985690569318417),(142,8389492787),(145,5608458778882961834008),(149,8892402627796626940069),(155,5756068777312087449624),(157,75566719199019677915766967),(162,4612217502561206722598),(163,4021840605965778468868),(167,7121298999746992775313),(174,106115153920052),(182,454899300049502253),(184,14315123785353289572356),(185,9261337509272361509036),(197,131956832239721),(200,68723503702052),(201,35667148849124362691092516),(205,468430989786751023),(207,123709420699676),(208,1031430429688012953),(209,12819341489),(218,8707894651364148945029),(223,815220259614949477),(224,626470504595802700874704461969),(226,1819489987813892140),(228,1139514621855965353),(235,9003051565393433100421),(236,127008962699430),(245,4612176966316739493941),(246,450409446263865420),(249,1013428677844287623),(253,132506655170726),(254,59927746158624),(257,1085497267938140336),(259,468430992873914404),(261,68010047315145517354385542),(263,860288146289795229),(264,125355601207437),(266,596759038729724023150615118005),(267,68009198616287243846205468),(274,531454995955310607),(275,1278005),(277,4353900032386247680047),(278,292768063391244305),(279,1139543211641364661),(280,2129868431410723715891493056167940),(281,20605305822063862181305002000046735396),(282,1085495069049102512),(288,16040190086),(295,8032113996839893140672429026410520),(297,106115020169376),(299,139103657705574),(303,4058752127206894788649),(305,391858251249393671),(306,138004750196908),(318,125354526933045),(320,1015895),(325,3689691127350883926025),(331,122105677038002420440104989),(334,4021840617514677608452),(337,12617949348),(341,120411020517526),(342,8560320643240007573557),(344,824258248953766023),(345,16108011625),(346,463909248217456662),(347,88520954478620),(348,34088551759894),(350,309520677302267114360011931652),(352,531454996156563478),(354,104465886920854),(356,1135030815585591452),(357,118209782268051),(358,99517413433477),(361,468400752277250055),(362,68010268689594547740868765),(363,1026906483994714140),(364,1040453574142926998),(365,139103724642493),(366,1040449725516931225),(367,1085491219684319404),(369,76472601794367327743131788),(377,88520953921552),(381,1139543210634698909),(386,1085473625350602804),(388,9003096605238333579460),(389,1139532764401803443),(390,1139543212447031489),(392,106114684526745),(393,132506655138011),(395,1753192),(396,72544035688041542129819703),(399,139102583488540),(401,1139545961829769405),(407,609139043363951041951764480156),(408,8560302679978654875781),(409,132506050814124),(410,1085498367650930864),(415,174826644299830),(417,1080994217999442092),(418,73753035317191154129748104),(419,1040437629076996246),(420,12953575596),(421,57177356419077),(431,66800088347237478852345996),(438,16845807780),(440,1139544859096621209),(442,14161453220),(443,1139538264443338957),(451,1080969473349263401),(460,118208238657671),(461,8560262142083845914759),(467,968374537346662550),(468,14429716633),(470,123709487784083),(473,118208238657672),(476,139102583783488),(481,1245237),(482,123315045791168742289932332),(489,33853944789822183766851600),(492,35665599322618872151064580),(500,563012080190595089),(501,1139536613564719249),(502,8523395679932774555780),(506,15053106176229601189969),(507,106115489931424),(508,88521223381056),(509,123705863938112),(510,100065759117365),(511,118761685917903),(512,609139345595410449758844018856),(516,968360241816322193),(518,8781663607213365256334),(523,138553499295951),(524,33853944789815585354924076),(525,103366241132677),(527,16175022289),(529,139104396026081),(531,8302007723402040770693),(540,4990022472859870337451784288002086),(542,745540),(544,531478088451285014),(545,15089860038491833032708),(548,1139543209560957085),(549,1085494519158808759),(553,73752998410183410258919596),(555,454896551404675113),(557,1139544862318452929),(561,999917878962077846),(564,123709488226454),(565,5071211537235903418585006428446870),(569,8892199942722308857990),(570,980547042331892458032304939014),(572,1013398437112578076),(573,72845971855444378902773784),(574,37782510936674313141977120),(575,1031427681043259561),(576,1035953273654026336),(578,15435964521),(580,130302598054029),(582,463926289976598566),(594,557140121031331022552951160860),(596,139104396026037),(598,9076811514592278274198),(600,15436791927),(605,4353895502397200211990),(607,8264843959344669401113),(609,436884902009765917),(611,114905475432480),(613,1139545961830031581),(615,8302034753247350333585),(616,4611960768244784373799),(617,8892344075504718160017),(619,4353900032386247565359),(622,4612217497064990793783),(630,563012082607079492),(631,116011228913830),(636,1062977070777794724),(638,14351859657960319279148),(639,1071984270166614182),(641,309519165665534881642752434208),(643,72846562326921515114274992),(647,1108017465165332699),(648,105563317338165),(650,8855437072708113195158),(654,1139545961158861007),(657,4612194981816908029993),(661,4169428067156857503780),(664,4169419059958408093734),(683,972895730838110406),(687,9076829513045654282393),(688,37480722248663321169739820),(689,132504104468532),(695,562979093835259945),(699,1026874047126118425),(703,9335160518762198188206),(705,712772),(707,106115557081140),(708,609133601721712462811527700550),(711,8412363878087015538769),(718,76471273520681237493497884),(722,139102986444852),(725,100066028355638),(726,1139545961829769397),(727,9335137986467725099094),(731,37782252641724884092043308),(735,62870636653085369849487502),(743,139101174472756),(748,123709488251078),(750,105565935550637),(758,139103322202328),(765,68726725025851),(767,4058752127205888016406),(777,74357239914028594649202823),(778,127008492970174),(780,1139536614571491485),(781,1139548160047816861),(783,116010759135382),(784,74357940935341591244529842),(788,105015239254048),(790,69823768117495332068581521),(792,8117414155484079988869),(793,8523260553794293334068),(797,139104060407996),(799,972895731106570438),(804,15973728446),(805,13825794191),(807,213856219611140),(808,126458938441830),(809,1040432131384664214),(810,218254266122244),(811,1085489568940482612),(812,213858904293420),(813,222652312633348),(814,27447730182),(815,563012082808430660),(817,623994323909329218578687262853),(818,57128497286855859746668680),(819,3318025),(820,68726255222829),(821,123155772538976),(822,1278104),(823,68726725025845),(824,3318031),(826,3252501),(827,25087350827038277195972612),(828,8892402627796627087543),(829,3350805),(830,3172948079714691497988),(831,118478862856832460708495401),(832,869283249036984348),(833,436896996973273113),(835,3318049),(836,67623992074276),(838,34156176262740237086933000),(839,3252517),(840,1438954134037080383492),(842,3350821),(843,99517480599709),(844,1139545961830064353),(845,3285287),(846,1013428127618572441),(847,16577372324),(848,216057927548972),(849,1108017465165308119),(850,217707194990636),(851,4169432591651031146543),(852,222105241501740),(853,224854020571180),(854,809648452620248495200854704166),(855,4132561619850535206916),(856,508966138500735024),(857,3837386691972967055367),(858,213861052039244),(859,132506520756388),(860,76473561110662192471441564),(861,279801652587471656091822325789),(862,1035927981732978822),(863,4132561602806427197444),(865,855784546461073558),(866,288265014861987879),(867,33853944789819433645621292),(872,62128916733969),(873,14905478154053365456928),(874,5111786264497657016378855968669852),(875,3219781),(876,3252549),(877,3318085),(879,508942496047505425),(880,10231749294249419314435563430208065258578986188804),(881,3252551),(882,3285319),(883,1080990364607520792),(885,255033179546553311831286497284),(886,224307217989731),(887,217709342736460),(888,4169459613798484017169),(889,8560329686181041504422),(890,1277977),(891,1044962122512392367),(892,563011530099449909),(893,3318097),(894,1139544861244244125),(895,9003074084491283415236),(896,1085491219885859022),(897,1035953268822188056),(898,3318111),(899,8523364150336061382788),(900,1139536614236217537),(901,9335178527112857051329),(902,53332421566496),(903,139104731390142),(904,53332689936416),(905,1139543212782575799),(906,3837377668281373466665),(909,97311141625888),(911,4612194960923569856553),(912,1044961022799421573),(913,1134992872366907445),(914,1026943871617933408),(916,12396775029065400975376),(917,8892362091552226476165),(918,118208842637459),(919,9335151511562809254069),(920,106115154108468),(921,118209782218905),(922,15101321420),(926,131949717749847),(927,34156250045217882449068076),(933,1843414),(937,18777576772944821565163925595765407783),(949,1787976884513071108),(956,1080990364875956252),(968,122608030015634),(972,126459139391593),(978,1080990367291875392),(979,127008694296791),(981,1080989267780247616),(1010,463924093772251215),(1011,1080990366620786742),(1012,1107989974220185750),(1013,103366241099909),(1014,120410953269398),(1015,779213455983091866),(1016,8389492804),(1019,15973728467),(1020,130857387729111),(1022,139104396026076),(1023,999917878962176150),(1024,125906363785349),(1025,4353927054535982620742),(1026,1040435979809628329),(1027,427891448395448396),(1028,1080989269927731296),(1029,139102986404021),(1031,126454307012661),(1032,119307280056406),(1034,14563876960),(1035,139104597409980),(1036,1031448024155627655),(1038,1085495069048840375),(1039,106113677860892),(1040,8523265059048020844697),(1041,16577429685),(1042,47832447107091),(1043,1013428126947483831),(1044,1085494519158989007),(1045,3320765255823988736044),(1046,9224457526423246528684),(1047,968374537145360519),(1048,134153036538003),(1049,1085473625820594345),(1050,118210855846020),(1051,463901001410486280),(1052,1126030763625996460),(1053,1103503968993730758),(1054,1107986125593690175),(1055,104465887019158),(1056,463926290647785513),(1057,3689700137295495086084),(1058,99514191847525),(1059,139102919237789),(1061,1044953874564694152),(1062,105015844151461),(1063,1139543211641512124),(1064,1139543210634739869),(1065,1080989265095893016),(1066,139100503318685),(1067,12819292332),(1069,725165861937872960),(1070,1139548161054449852),(1071,139102986403949),(1072,1139534415481462938),(1073,702645111263600673),(1075,70126220901799928511389849),(1076,100066027552821),(1077,126454307012633),(1078,972883632921452680),(1079,118207768879236),(1081,126454307422310),(1082,17531453724441157293981700),(1083,68727060865084),(1084,968361891083763857),(1086,139104731644126),(1088,13429734148748914237484),(1089,623995533130310267332200071364),(1090,139100905971886),(1091,32989040255012),(1092,3689754181594427990020),(1094,76473634987712128386293907),(1095,531458844581601318),(1096,139100905914525),(1098,2072790),(1099,3837377660034230853670),(1100,1085495067505320125),(1101,1071975473000079558),(1102,1085473625350602909),(1103,79169199546393),(1104,8855464076159572877366),(1105,74356280566225577106915463),(1106,1085498367650955437),(1108,16845750444),(1109,562985691106377760),(1110,134702926586022),(1111,14026547232),(1112,15905824890),(1113,1044958823038181559),(1114,16845873277),(1115,68727664689229),(1116,100617260728470),(1117,1098981675453816996),(1119,71939609662750368669941926),(1120,35667370430758767011749926),(1122,103915996954781),(1123,8389287996),(1124,8389165116),(1125,134152566751405),(1126,8117414157133615865989),(1127,139104194642135),(1128,1139534415481471191),(1129,19345063877848428137775132),(1130,14966071328),(1131,1613906),(1132,247720521641435143),(1133,139104731644094),(1134,563005482785480745),(1135,1044962122311327951),(1136,68727664943205),(1137,563017031214342189),(1139,1783494176277905440),(1140,9297861653860683423776),(1141,554007631661555782),(1142,139103322169534),(1143,118757994471440),(1145,132506655170695),(1146,999917878962077875),(1148,106115691356320),(1149,1126035161874096318),(1150,1126023616330735799),(1152,139103322169407),(1154,139102583701558),(1158,117660629925952),(1159,609136019573621941037767655577),(1160,118757994471557),(1163,106115154460838),(1166,105014636109975),(1168,8302003195060381991048),(1169,6308945942),(1170,122609976590540),(1171,124807187701924),(1173,15235195044),(1174,1126035159524974767),(1175,391858251249369095),(1176,14967038156),(1177,1013428677844189334),(1178,53331683188761),(1179,131956697014313),(1180,118208238657686),(1181,125906229543045),(1182,1108016912255041711),(1183,139104194666711),(1184,1107986125795221654),(1185,139104396026044),(1186,1040435979809628310),(1189,1080943079768596521),(1190,100617462055062),(1191,56631627399206),(1192,1108018015457779889),(1193,138548935098393),(1194,6494006103054195196039),(1195,26642653190),(1196,807172572984498698003656917070),(1198,27179294726),(1200,9297978754048064987190),(1201,1108018014384013484),(1202,9298194926832661831741),(1203,37783101318059662709923844),(1204,7584014377),(1205,9335160508864043368630),(1207,1139511323186765957),(1209,1080989267109158966),(1211,35667149065325183559393312),(1212,6936696433976968110220),(1213,454896551270432809),(1215,12953575478),(1216,68916889132202542184530077),(1217,563009334029361188),(1218,373841655125557252),(1219,62128917159968),(1221,31131979875570177766735876),(1222,121508518387858),(1223,15301681193),(1225,37782916647936049514119196),(1227,463926292258414633),(1228,1135039613288546406),(1229,283758665985802284),(1231,8560329696077518348423),(1232,508942496047636512),(1233,8389353532),(1234,37478951172067865758367772),(1235,562985691240636452),(1236,292758717542432797),(1237,12396716474022498664464),(1238,137455128600766),(1240,8855504620655411175605),(1241,68725986926624),(1242,3837386691973973729321),(1244,139103120842942),(1245,1139528915976200224),(1247,118761685926095),(1248,105563585773593),(1249,9003096602489420095684),(1251,8191327264458147291289),(1252,8389099579),(1253,1139545961830031567),(1254,999917328870596761),(1255,1837521430901375054),(1258,175375997321260),(1259,288265014660677676),(1260,563012082808430628),(1261,288265014862004268),(1263,247606143699950350403966746630),(1264,1126030763626258622),(1265,33852284393686771224117264),(1266,139104395632813),(1268,64986478234348858208944182),(1269,134706349531302),(1271,14899724399),(1272,70126220901775185808523398),(1275,118209782145156),(1276,9335133491666540486862),(1277,8389009453),(1278,10268852361),(1279,68726456885325),(1280,8389140539),(1281,35667149065323536439697440),(1282,139104395911375),(1283,1315106070263595045),(1285,1085489570416959660),(1286,860252403705200678),(1287,17282012711228561125202492453550333956),(1288,1085495069048963248),(1289,1819489987478298665),(1290,1008928926910218396),(1291,1139534412930908317),(1293,1139545962031333596),(1295,132506655113406),(1296,16846012620),(1297,132506655146199),(1300,108312969494662),(1301,57177826205701),(1302,60480052568102),(1303,968378385771700374),(1307,495452590638030889),(1308,515045322516465967765447049350),(1309,1085494518689226902),(1310,1108016365452378302),(1311,1139543211775549621),(1313,132506654974128),(1314,132506654974145),(1317,132504104681649),(1321,12684599364),(1322,119861197504711),(1324,8389492827),(1325,563012080190726176),(1327,609136625549358428175966994566),(1328,8560316189677488537798),(1330,9224480054319941140686),(1331,9335133491666339160270),(1332,972890232742617221),(1334,999917878961954951),(1336,8117490733720645378193),(1340,33853944789819434383802372),(1342,8389435469),(1343,463906499438460975),(1346,127005875388591),(1348,15905824828),(1349,120411020517574),(1350,609133601721721462314133585958),(1351,563017030878896181),(1353,53332622712861),(1357,972895729294246041),(1358,132506654875825),(1362,972865490711093381),(1367,14966595681),(1369,3689691126247949647876),(1370,106115154460822),(1374,91819355553924),(1376,122058073063596),(1377,8560181070688718430240),(1378,1035925232349929606),(1380,68723839180832),(1381,1085491220154343584),(1382,34088551882774),(1383,1085491220154384599),(1385,127558852821199),(1387,137455128600798),(1388,4353872999243007352887),(1389,1071984270166999255),(1390,132506252337342),(1391,118208842637462),(1393,1139544861244358813),(1403,1130525566757953671),(1404,8302034753247350628505),(1407,8892402629995650343087),(1408,1085493419378417797),(1410,1139544861982818492),(1411,7969930297429825101957),(1412,1071984270166909094),(1416,127008022667411),(1417,9335137994716411764893),(1418,1139543212245295261),(1420,2597141),(1421,436884902144081949),(1425,8892375602351109079176),(1429,106115154362518),(1431,125906363785380),(1432,100617462005910),(1439,1040435979809603750),(1440,5839044630),(1445,79171347292193),(1446,83569393803297),(1447,27447959558),(1448,15101280465),(1451,1013428126947401881),(1453,68723033915437),(1454,68723503636517),(1456,72846562344937562689806512),(1458,6752310054179102392352),(1459,562985691710201881),(1461,132506655170775),(1466,139104396042430),(1467,62128917061649),(1469,9261373532570748764310),(1470,74357719556396108056346774),(1471,137454457438398),(1476,131957302001805),(1477,92919471218838),(1481,139104194404535),(1482,436884902009765913),(1483,34088551882790),(1486,135254829940859),(1487,59380540940324),(1488,126459138875433),(1490,463926291520200745),(1491,76473413554722349822247069),(1494,4624934149143260406514033687306397),(1497,531458295094239270),(1501,1139534415615705294),(1502,139103322218702),(1503,1085491219684073617),(1513,14315123789751604518916),(1514,972895727750684819),(1515,14362787959),(1516,85771571437601),(1517,3209981195394148917252),(1518,1013428127752831126),(1519,8892344075503711551645),(1523,68727664549933),(1524,999917878961823879),(1526,123709689569425),(1527,1008928926910300366),(1528,1035953270835454006),(1530,885524789128048197636),(1533,139103053660317),(1537,999917878961954963),(1538,9335137996365947863216),(1541,968389931113570457),(1542,1918587497651042828292),(1550,463904850171043881),(1551,3763487110841554223108),(1554,7969961814378463568008),(1558,1315079681447624741),(1559,468429893160902701),(1562,436884902143983641),(1564,968378385771577497),(1567,14942326625993236824068),(1569,468429893160738821),(1573,508942496182009897),(1577,51682885427225),(1579,68727664730189),(1580,4538430527368699109414),(1583,4353900032388126728239),(1584,35665710034617308832768041),(1596,531472590289100822),(1601,1459221260956958724),(1607,123705796796566),(1609,132506654851196),(1610,132506654310463),(1612,123709890871453),(1624,123705863905296),(1628,132506655170758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d563dc86df0e81 0xe6e1e68b510735 0x13f2295c1970a55 0x180c28744fd8672) (w 0xc7618e877e8ed3 0x17444df84b314c9 0xc6c15247938baa 0x101c43e4795830a)) (q (w 0x18fe30184b90c7e 0x19544ef85590ddd 0x183c05a80c3125e 0x2d6c315862f0b86) (w 0x130205ac2830606 0x23aa061c411094e 0xc0c05a862b07de 0x183445843038bf2))) (q (q (w 0x7b21f7c6430b6a 0x10ec62b862709d2 0x171411882be83db 0x3645a0801703da) (w 0x3662fc80010b06 0x2c22118c2a70efd 0x14fc11a42a78a7e 0x163457f8644846b)) (q (w 0xa46148877e89d3 0xd9c54781f90d11 0x1a720fcc2f503fa 0xc9c3bf41fd87fe) (w 0x60e0c1877e864f 0x1dfa0bbc1770efd 0xaa43bf42a5854a 0xb36166877e8553)))) (q (q (q (w 0x1dfa187c30f0efd 0xa8c3bf431b8636 0x15663f5877e8547 0x1dfa2f8c5f10efd) (w 0x5f43bf45f38be6 0xa36146877e82fb 0x1dfa147c28f0efd 0x5fc3bf4315862a)) (q (w 0x6160c2877e82ff 0x1dfa0c3c1870efd 0xca43bf432b8656 0x1a2645d877e8653) (w 0x1dfa377c8c50efd 0x22143bf47979196 0x1e764a6877e8f37 0x1dfa3cfc9410efd))) (q (q (w 0x249c3bf47a19276 0x1ea6495877e8f47 0x1dfa3d6c96f0efd 0x28bc3bf47eb93d2) (w 0x1fd651f877e8fe7 0x1dfa3fdc9e50efd 0x23e43bf480b9016 0x16b62d6877e901b)) (q (w 0x1dfa409c9810efd 0x2c543bf40b18162 0x2126597877e9037 0x1dfa42ccb130efd) (w 0x20043bf4847908e 0x16762ce877e9003 0x1dfa3f4c7e90efd 0x285c3bf485590aa))))) (q (q (q (q (w 0x21c6598877e90cb 0x232422c8450efd 0x25143bf408d8532 0xc2e185877e90f7) (w 0x1dfa23dc47b0efd 0x194c3bf4005800a 0x11fe23f877e8ca7 0x1dfa129c2530efd)) (q (w 0x83c3bf40dd81ba 0x208e411877e841f 0x1dfa34bc6970efd 0x20c43bf469f8d3e) (w 0x1c86390877e9063 0x1dfa14cc299065d 0x20143bf432f8952 0x7260e4877e8953))) (q (q (w 0x1dfa117c22f0efd 0xac43bf48059362 0x6d60da877e8563 0x1dfa056c0ad0efd) (w 0xe9c3bf4215842a 0xdb61b6877e874f 0x1dfa1bac3750efd 0x187c3bf455f8abe)) (q (w 0x106e20d877e8c3f 0x1dfa0d0c1a10efd 0x6fc3bf472f8e5e 0x1dfe3ca877e837f) (w 0x143a0ebc4df03ad 0x13023cac1150f22 0x2d605a84a70606 0x1c2440b82990f35)))) (q (q (q (w 0xe6c1da838909e6 0x12cc1058007007a 0x101c20e83c711a2 0x11b43c986fd13f2) (w 0x23b449f823f0c06 0xf610784a8800f 0xb1c2ac80ab1579 0x1814107828d0fd2)) (q (w 0xa6649e85968157 0xc0e14783150549 0x2b2c5a887a70ed1 0x13ea1cdc4b309aa) (w 0x16ec62c44078f52 0xe745838706883b 0x22fc48e864c8953 0x118c56985910a86))) (q (q (w 0x181c23085e70bc6 0x144c00f44f3873a 0x2fa448e800d0c9a 0x118422385e308c6) (w 0x134a00fc39d0c0e 0x119a289c4af0922 0x184c07884ad14aa 0x125452a446788da)) (q (w 0x17244da448f891e 0x6d404144ad8576 0x52c0aa831b0912 0xe1415180250f52) (w 0x61e0c3891100d2 0x180c30e84b70c85 0x17ac1488466836b 0x2b402744678bbe)))))) (q (q (q (q (q (w 0x271c075861e8913 0xafc359867c8bbf 0x12b2309c5cb087e 0x97a256c1970bfa) (w 0x187e256833713de 0x2be2321c35f0259 0x1a76259869d07b6 0xe042b2854509e9)) (q (w 0x10545a584c88a8b 0x2962359c7830f0e 0xdba1e0c3c114f2 0x13f40b8426b84d6) (w 0x324018888702e3 0x236c0d185b08dfb 0xbe415688c88e0f 0x10064198400855b))) (q (q (w 0x20ca3b4c1770691 0x15141e648338692 0x22162f0861d10ff 0x28f2021c0431145) (w 0x2a2427c45db8bb6 0x1fce4fb87f289f3 0x26a445c1850549 0x2d4426648938486)) (q (w 0xa8410085a29147 0x7a12cc2f504b2 0x1e9c259846d16a2 0xa861f883c4803f) (w 0xc2453c46f138d 0x2d6c37e48b18182 0x1bf617c85f90506 0x113c1e880bf1111)))) (q (q (q (w 0x341c28b0687a3 0x19bc0f588c89177 0x13a444841eb85f2 0xf34214856910a2) (w 0x16062c089588853 0xf3452a858b1135 0x12cc26684970922 0x18ea44dc46d0862)) (q (w 0x129c06c48bd8656 0x3661408bdb1246 0x286c27086211775 0x17c4185858512d6) (w 0x180c4e5893f0fea 0x17b445146218966 0x213a2f6c46d0966 0x181c28e4495892a))) (q (q (w 0x213e063874e8a3b 0x18e2175c2eb10e9 0x8c21a1c6370686 0x7262f8828d0392) (w 0x1df231bc2f910ed 0xd4285463988fe 0x1a942e0841d12ae 0xd617c8a010c56)) (q (w 0x4ae29f84350255 0x1762252c46f0949 0xf2c24f48a3873a 0x26fc1e643cb878e) (w 0x22fe32384b70706 0x230e0ed823d0c89 0xdb434f8369117d 0x42c01182a306ea))))) (q (q (q (q (w 0x17c42d6872e8047 0x12dc20f83b48b5b 0x27643ea8a0b08be 0x60c0be87d10e4a) (w 0x117c1da418382c2 0x20c1ef86030c8e 0xdb4012831b06d2 0x16b43c781830546)) (q (w 0x55443680230c06 0x1df2011c1070216 0x61c011408383ca 0x8e3c2881100d2) (w 0x1a7c259880d0c8d 0x11bc085801d06da 0x763c2802302b2 0x8e2f885cf0461))) (q (q (w 0x74006881117a9 0x185428741598f0a 0x44c24386031416 0x60e18d830f06d2) (w 0xa8c4378adf0311 0x44c40882aa87bf 0x8c42f983df03e2 0xd5c0ac885b0306)) (q (w 0x3414880b110de 0x205a00ec01d0f0a 0x2c62e785a507ce 0x44e1f183dd0769) (w 0x566074805d020d 0x72058c5f10161 0xa8a00ec78502b2 0x720acc3690ed2)))) (q (q (q (w 0xfdc3be401d9022 0x5fe0bf877c8307 0x3422388d508c9 0x180c1d4812f01fe) (w 0x1e1402e847100d2 0x2c4400640ff803a 0xaa614882a887bb 0x1e1423880eb020d)) (q (w 0xfde18d841a87bf 0x1e340df858f0991 0x106c1fb8a0a8837 0x1e64488812f02aa) (w 0x743c28471030e 0x11c4488812f11aa 0x1e144378785003a 0x297c4f887a887ef))) (q (q (w 0x106a22fc39d0c0e 0x55422f85210a7e 0x340c38911025e 0x11c407280e907ee) (w 0x1e1400e80ff07be 0x3fc3c28471020e 0x285438585ac81ff 0x169430b80b106e2)) (q (w 0x3fc3c785f10c06 0x7600e84bd0f0a 0x230a07fc15904a5 0x15641b6858706d6) (w 0x2b7c074800d02fa 0x94c396807301fe 0x7600e87850c06 0x73207fc28f05cd))))))) (q (q (q (q (q (q (w 0x17941184015802a 0x21143c441558ba2 0x20ca0c3c78d02b3 0x14cc3c6877d02ee) (w 0x94e3c4801d0002 0x8c3c782a302b2 0xdba011c2310be6 0xb9e1a481f5125a)) (q (w 0x1664173818504a5 0xa3c15181551046 0x6140c342538046 0x55441182e6830f) (w 0x1e3a011c023051e 0x8c0c285ad030e 0x8e12982a31046 0x684410818b0001))) (q (q (w 0x616187831b003a 0x1e340c289690ef9 0x2a242d84185803a 0x1e3c17485870b1a) (w 0x292c29081878b9e 0xc3c00e81850002 0x65c2ff401d8046 0x6165ec87868047)) (q (w 0x20d0c52d0001 0x16c3be42538a52 0x7860f0877c80b7 0x12e446f85e115ad) (w 0x1914314833485cf 0xdae42583cc861f 0xf321b8c0eb0f39 0x11bc0fe43df8ad2)))) (q (q (q (w 0xb1c0d286ee83fb 0x18404b43f7851a 0x38c11d800d00ee 0xfdc48782c701ce) (w 0xc9c37788570f3a 0x23ba030c605051a 0x284000878508e2 0xa3403082310be6)) (q (w 0x5045a687670e76 0x272030c12f0272 0x122c3264097885e 0x165c1e687350252) (w 0x9d4212842f1932 0xec03d89550132 0x25e4321403f807e 0x2660f8832700f6))) (q (q (w 0x43c280eb1241 0x5dc0f285210f0e 0x1b6036812f04de 0x4bc00688151549) (w 0x1b43ce80e30562 0x612036c75100c2 0x3ac16183f7033e 0x19c15181010cca)) (q (w 0x1814097828d02fa 0x340718b8a813b 0x276158812f013a 0x1b404e81350e75) (w 0x2d5c3a5406d8ea2 0x1e7c43881b9008a 0x149c00040458c0a 0x1e1400688010f12))))) (q (q (q (q (w 0x11407580e701c6 0x1d4403087870f16 0x1d9a022c06d0efa 0xf32030c0450262) (w 0x192425784b5012e 0x2b141a9823b047a 0x12cc3a5406d8372 0x2763fb8bdc812f)) (q (w 0xf3405384690f09 0x1ec0968491092e 0x1b43618857064e 0xa34030889f025e) (w 0x2c1af406d808a 0x143a09ac07b064e 0x4a43c8811509a6 0xd44193807b026a))) (q (q (w 0x2e005860510ae 0x445488fb0f09 0x6c4377852d007e 0x1e2c036800b059e) (w 0x4bc146877d113e 0x2e03080450c0a 0x184005820f0fd1 0x11409f87870c0a)) (q (w 0x49c18a87948017 0x1dc25988cd09a6 0x2242ca840c807f 0x90413f801a80c3) (w 0x22a4092864d0156 0x2fb456e80610dde 0x215c01f84911932 0x3bc00680770132)))) (q (q (q (w 0x227c3a584b301da 0x4fc00587870c0a 0x1d9c1ab812f008a 0x1d42005c0450262) (w 0x2b0200dc7670262 0x1d4444f8099051a 0x1d2c07584b30036 0x2d343c3403f825e)) (q (w 0x112030c0eb008b 0xd444c6406d807e 0x8445f7812516fe 0x1a5c0aa8813082e) (w 0x2154542803d0dde 0x4bc146806d01c6 0xfc030800b015a 0x1b609c8766807b))) (q (q (w 0xf401f80778f0e 0x218c25f875c807b 0x29c00f8784807f 0xe243168784803f) (w 0x125c4c68009014e 0x1ec0568125025a 0xd4c42b80970dde 0xa3400f86c306a2)) (q (w 0x4bc01e889f000a 0x11400d87510016 0x6e5a587868013 0x192c24e83db0b7e) (w 0x21343f784170906 0x1dc42a869701ba 0x21c43298005025e 0xf43ce81f110f6)))))) (q (q (q (q (q (w 0xf40048c8f0016 0x15ac45e4009825e 0x17c4571400b8932 0xba4118401f8656) (w 0xa340e4877d1342 0xf63c785f10012 0x211c432822f1759 0xcac24c88590016)) (q (w 0x206c336400b8cda 0x3d40058787009e 0xf43c6877d00ea 0x22340fa400b8f1e) (w 0x1a2423f817709c2 0x111c3cf80050f36 0x20bc3d6800d01da 0x1d43c2860b0016))) (q (q (w 0x16146878f0be2 0x26e440b84b707bd 0x17c43fd8a0510ae 0xf630b885c8017) (w 0xb8a03bc9350ead 0x152c3be40898792 0x26600e8750812f 0x1dfa055c6030d45)) (q (w 0x12e427940dd8be6 0x456236839a81db 0xb02093c46f0d39 0xd3c13541298bf2) (w 0x4c662b8280825b 0x1c2a09ac01d08f5 0xcb40e041418c2e 0x67e23884a8830b)))) (q (q (q (w 0xa020d8c5f3080d 0x16ec2c440d181a2 0x726300846a8383 0xaa0f2c0a70631) (w 0x16f421c402b89b6 0x83e136877c83e3 0x1df2108c26f0ef9 0x5e43be422f84e2)) (q (w 0x5de0bb877c82f3 0x1df211dc2770ef9 0x151c3be426b84f2 0x9be29e877c84db) (w 0x1df2138c5490ef9 0x150c3be42758a82 0x9e613d877c84ef 0x1df2134c2690ef9))) (q (q (w 0x1c43be426784ce 0x1ce039877c80e3 0x1df2033c0670ef9 0x17c3be406380c6) (w 0x5f60be877c80bf 0x1df20d2c1a50ef9 0x6a43be41a7834e 0x6be0d7877c8353)) (q (w 0x1df20d6c1ad0ef9 0x6043be417b82f6 0x1ae035877c8303 0x1df20d5c1ab0ef9) (w 0x76c3be41dd83ba 0x78e0f1877c83b7 0x6da0efc1df0ef9 0x6f40dc41b7837a))))) (q (q (q (q (w 0x6260de81888373 0xa020dec1bd0a99 0x58415241ed83da 0x9ee2a7811c82c3) (w 0x9fe2f9817f09f5 0x1002158c1ad0a35 0x8e40db42c1869a 0xac630482b08587)) (q (w 0x13241f889a308f9 0xb8e52c8806859f 0x25dc18ac65511cd 0xb3c26243198056) (w 0xd4603981e0865b 0x1ac42b817903c1 0x2ad42f281c886bf 0x9d20e4cc0b1656))) (q (q (w 0x178428b851f036e 0x2e921c4cad70b0a 0x9a40fa439b889a 0xe1433143c9845e) (w 0x25c1dd43df8302 0x6b448b43f780e6 0x192413286468803 0x101e0a58a9a84cb)) (q (w 0x6e20bcc17903b5 0xa54165883f06a6 0x1cc02e800d1622 0x176075810700d2) (w 0x1a609788790035 0x18645d341db81d6 0x1c3c1b98bfb046e 0x8de19b832511b6)))) (q (q (q (w 0xc960768a8b06d5 0x27821a9c33716fd 0x26d42bc85c9141a 0x97e0cb85fd04be) (w 0xef432583e50135 0xf1c04b827903c6 0x9e4041409b8856 0x39c0d58b2a86d7)) (q (w 0x103622e810687cb 0x105e00e80c70ee5 0x6a20dc34d0fe5 0x5f4151427984f2) (w 0x10be2238834884b 0x10e604186bd03c1 0xa4c16281a503e9 0x2122162c8b910ae))) (q (q (w 0x14cc44b444d82fe 0x117e14a8ab488bb 0x34107806702f1 0x17a42f5829508a6) (w 0x10041f281ad0bae 0x17a413b851882f3 0x5e420081ad0b26 0x38c22f41798c02)) (q (w 0xb1c0d181dc87cb 0x18e031836a88bf 0xb1a1b5c6030645 0xd34146873108e6) (w 0x1e6c1ed84e888d3 0x185c2b4803d0c6a 0x44450d43db8be2 0x180c25b849312d6)))))))) (q (q (q (q (q (q (q (w 0xf342c681b48223 0x281430183db0f36 0x2fec063876e88d7 0x11ac1b58a050ffa) (w 0xeac3f6436b9286 0x21043c443ab8556 0x12dc22289cc88e7 0x11f60bb834888f7)) (q (w 0xec0fa81770105 0x6d41e6403b834e 0x1774170834288ff 0x65c46042e186aa) (w 0x111c02388ba8687 0x185c0fe8b5705c2 0x102c31f83ff047e 0x12cc41d893f177a))) (q (q (w 0x23b42f6848f08da 0x159c11785b8808f 0x2064006423f84da 0x11ec21c42e19602) (w 0x2c8c51483830942 0xfdc039839f106a 0xeb4218846d012e 0x22940b94355829a)) (q (w 0xe7e2c28a1102e7 0x7f405581270799 0xffe0a98bde83fb 0x12cc56e8a210c8d) (w 0x33404e440b8c06 0xd0c15c838b0af2 0x27625981970c3e 0x2f7201dc03b03b9)))) (q (q (q (w 0x18041c4851f0082 0x2b5c2f085850fee 0x15b42da43898966 0xe8c1e6842d0907) (w 0x2ec3bd43898712 0xe742f282988177 0xd3441388fd0c92 0x1e5a14cc6030966)) (q (w 0x11b40f985d50bd6 0x1ec108821883e7 0x5ec27b407b82f6 0x320bdc5ef0ae2) (w 0x16e02d806780ce 0x84610682130105 0xd8a109c1770d11 0x3bc1d34219907a))) (q (q (w 0xca410940ef8356 0x1e6c11842138be2 0x84c42b82c7034a 0xca600087b08427) (w 0x3d43c781eb0df9 0xcac3b343a788a2 0x5dc34b4487960a 0x191c306862a8917)) (q (w 0x320a249c33706b2 0xbe41964499817e 0xa8c1bc8a52893b 0x6c6136817f0362) (w 0x1d5a250c0c10eb5 0x1aba254c13f0012 0x296405980bf0632 0x472257c807087a))))) (q (q (q (q (w 0x92c10e82bb07a6 0xf14355833b06ca 0x26cc56484c907e2 0x20a125ca01098a) (w 0xc0c134803b00ce 0x17cc154826d0d2e 0x30fc375403b82fe 0xd8c19c81c502e2)) (q (w 0x19e4d382f903f2 0x53419b872306c5 0x17ac084883f025e 0x12cc3dd88a701d6) (w 0x5c61d6805b08de 0x1ed20fcc8950f1d 0x1d92136c7b910ee 0x275419e40bb8176))) (q (q (w 0xcf61c7850a8553 0xd601a85550e7d 0x1cea133c26703e9 0x25740e2436382a2) (w 0x17ac0978218871f 0x11bc07588a7184a 0x70628481c08433 0x12cc1d6805b0431)) (q (w 0x132c50d405b8c06 0x15ac5de863a8433 0xb9443043c5940a 0xf142c683cd03ea) (w 0x23b449f8a05092a 0x1eec34c862085cb 0x1fd43c743c58c06 0xf342c583ee87a7)))) (q (q (q (w 0x180c2598218892b 0x1e3c1b587888433 0x12fe476878e896b 0x60e0a9831d0305) (w 0xc6c31583491739 0x15e44f0431b85d2 0x11862f184608997 0x13a60f582ad0f69)) (q (w 0x185c50281110851 0x11c402e87808223 0x13ce0898b048853 0x52408b86b305e5) (w 0x1cc1d9c78d0766 0x180c0884509844e 0x3341fc81048223 0xbc405c80c90dd6))) (q (q (w 0x1f1c3e186f916b6 0xabc2388111074e 0x10a411385990506 0x98437841058a12) (w 0x41608283c2874f 0x18ec25b856b0665 0x11245028bfb079a 0xf7c00642fb85f6)) (q (w 0x2064214c2710667 0xbe402d807304da 0x16e1d6804702e2 0x31c52a847b0ed9) (w 0x13541fb83e1029a 0x10c404b8b23159e 0x1cc23684b300b6 0x5c6023878e80b7)))))) (q (q (q (q (q (w 0x1e3447181c104b1 0x4a419b83390dd6 0x4bc49c80cd159a 0x19e141860300ce) (w 0x5343ec83990851 0x19c3ef880f0c6e 0x11c05c80c902e2 0x16c1d680730966)) (q (w 0x10c415b84d480b7 0x12cc25e80c700b6 0x2064199405b88da 0xeb403980470316) (w 0x123c1aa40678a42 0x10c456784d507ee 0x11b4259805b00ce 0x28145de405b820a))) (q (q (w 0x19c44d80ba80cf 0xf0a05dc4b3159e 0x135202dc78300b6 0x19c236843106aa) (w 0xa02082c4b3159e 0x1f820e0c7cf055a 0x7042948257055a 0x70618b85210316)) (q (w 0xa0212cc7270b01 0x1f9414e426d865a 0x10ec06885830cde 0x3242cc87850502) (w 0x1e3c4a187ca853b 0xcce17482f90502 0x1f6214ec5250539 0x95c3f081eb055a)))) (q (q (q (w 0x25c18b8787053a 0x16c3a5805b0382 0x15c403d405b8f06 0x8f449889e080f7) (w 0xfac03d81f50472 0x185c138817f03be 0xa3410941c180e2 0x1e04109c5f10c06)) (q (w 0x259a14ec78f00b6 0x23244d1862f002e 0x10543a0814912c2 0x1ecc26284c907e2) (w 0xea402e812f0c46 0xa44006435588e2 0x17cc01383df054a 0x1ed4421827102fe))) (q (q (w 0x1c405980bf0632 0xfc4167874105d2 0x132426289870da2 0x16643ab87b3027e) (w 0x5dc15143df8c46 0x128c1678ac105d2 0x10a6004828d098a 0xa741aa83df0f0e)) (q (w 0x10a43f0429d80b6 0xd563e987b70426 0xd5214ec05b053a 0xa7602d829d0bea) (w 0xd563f182130f71 0x12dc057c30b015d 0xcbc1ed84e1079a 0xc2e30185f1140a))))) (q (q (q (q (w 0xa7402d83550f1e 0x10e40be800c86ab 0x41c072c0e901ca 0xf7e039847101d3) (w 0xfc40708ac9095d 0x1d5c03b813f098a 0x1de00087b307be 0xc5202ec47100b9)) (q (w 0x25dc01580bf0166 0x240d887510f12 0x1e3404b807700ba 0x1e2c14e805b06aa) (w 0x1dc2fa878a80ef 0x67401b40778f06 0x196c02b838b019a 0x2dc06283b5020e))) (q (q (w 0x103c21e808506f2 0xfc440386670ce2 0xbcc54982970992 0x11c403980f50002) (w 0xea4097898701aa 0x1dc3c5878716ee 0x1b4c56c86a8806f 0xdf42a9898512ba)) (q (w 0x35426d8207173e 0x70202bc5f90056 0xc0c195807b04ce 0x17c439d878902fe) (w 0x30b203dc66d16ee 0x257434986d3185e 0x261c501802b00ae 0x136c2fc80450ea2)))) (q (q (q (w 0x1dc02d803700f6 0xae3c587870f1e 0xb3c20a82ff05e5 0xea409784c50992) (w 0x15e5008502806f 0x283a03dc037008a 0x136c27680190d4e 0x1a3c06a88e6810b)) (q (w 0xbf43b0816f027e 0x18bc042865f0032 0xdc03d89d90aa2 0x16c01587871402) (w 0xc2c3c6402b80ee 0xba438d40378f1e 0xea41518083025e 0x9c40bf807b80e6))) (q (q (w 0xf7a083c7db0ec6 0x41c04b8751055e 0x10f400b83c0820f 0x26cc56483f1100e) (w 0x41c09f8935098a 0x10bc3ff41078002 0x11c4072842508c6 0x1b8c12c419d80e6)) (q (w 0x136c4bb88e70d56 0xb3c174819d0ec2 0x132456484a307e2 0x25c5008001098a) (w 0x6762fc82af0f1a 0x1cc23880e50211 0x67409780450213 0x41c157878d012e))))))) (q (q (q (q (q (q (w 0x2cc18c878a833b 0x41c0ce813f017e 0xac3c385f9006e 0x1d62015c07700b6) (w 0x1e0a01bc09707be 0x1a015c3170056 0xada023c0470426 0x12f41d48cb107d2)) (q (w 0xeec24882d480ef 0x10cc03884cf02a2 0x1dc3a8410788da 0x12cc2ef40778f1e) (w 0x22cc2cb85da833b 0x69425982710e42 0x6c61468603058e 0xac2cc804700ed))) (q (q (w 0x68c041407780b6 0x1ac13886390362 0x16dc2d441a382fa 0xa920d8ca590d62) (w 0x7062f984f70bd2 0x153c2d1857d0361 0xbf417782610382 0x41c3aa874105d2)) (q (w 0x5fc1388599089a 0x300c0d1800c840f 0x68e23684b301de 0x68c3db82070b55) (w 0x1e3c07a85990966 0x20e449e86ee8347 0xa34166836d0546 0x142c3a9850c840f)))) (q (q (q (w 0x17ec31782fd0e7e 0x17d453e84db14b2 0x16643db87b51142 0x5f4103876684b3) (w 0x9640778c03001a 0x180c3c781a3017a 0x7020d1c46d0966 0xba417781b10a9e)) (q (w 0x1cec36f82610236 0x9c4083889f01aa 0x41e05e876702fe 0x2e7a08dc8770f11) (w 0x1e2c3c48551010a 0x1e3c083811b05de 0x11c25980770346 0x1e0c02d802b0b32))) (q (q (w 0x1e34082875080ef 0x5dc031800c810b 0x3bc16f8c0302b6 0x226c37a40638966) (w 0xac03b80850f1a 0x117c0d286ee8057 0xa34138817f0c72 0xec4108857480ef)) (q (w 0x9c413f84f70702 0xc5a042c5f302fe 0x148403d402b8056 0xac0c5817f0f4a) (w 0x1214015407b80b6 0xac03d86e6820f 0x11c402e80e880f7 0x11412540e980e6))))) (q (q (q (q (w 0x149403b811b8eae 0x1d743b087030bea 0x180c015852101d2 0x1ec185878f020e) (w 0x29541fb40e980b6 0xaac0af84350136 0x11c402e810901ca 0xb3c549409b80e6)) (q (w 0x1d7401f874f05fe 0xac29080e90136 0x16c03d830b0f1e 0x1d6402e80368137) (w 0xde02d807b0136 0x1142fc824b0f0d 0x28c171407b81ea 0x131449a83f1100e))) (q (q (w 0x138c53e8481027e 0x11443c7878100f6 0x26c03b80a08137 0x41c15986030616) (w 0x26e01b805b0056 0x1e0403d852510d5 0x1134050407b92a6 0xacc185809b00f6)) (q (w 0x16c0158107006e 0x226415240378f06 0x8fc35b896308ce 0x10c4301817f0be6) (w 0x45403180a10966 0x16c15981051136 0xdc236802b0a42 0x7840d38438806f)))) (q (q (q (w 0x1f3a031c0730d2e 0x1ee03a82570a52 0x26e3e986830f99 0x26c29481e50f9d) (w 0x14843f380630dce 0x1da031c18b02fe 0x18e0c580630c0a 0x286464837909f1)) (q (w 0x1e3c031877905fe 0x16c0c5817f00f6 0x18e01b802b0a42 0x206c03dc5250f95) (w 0x1d72051c07504ae 0x1664271803b0236 0x160c00b80d88077 0x1ec3e640e581a2))) (q (q (w 0x3a62408bf101ca 0x34426283f107a1 0x1ec409f89350876 0x4fc12541058f66) (w 0xe3432e89ce820f 0x314c01780d10722 0x41404d81070f92 0x12c407484e30076)) (q (w 0x1e72017c1170b32 0xee302879f0916 0x5f434b82690105 0xec07380e3001a) (w 0x6ac079403b80e6 0xb1441682c701fe 0x554151817710ae 0x131425182cf05d2)))))) (q (q (q (q (q (w 0x2403b84810076 0x1e3c0178605051a 0xac290805b0146 0x1ea017c063006e) (w 0xee03a8257065e 0xa3c15282e90141 0x1e3c03980830792 0x1d5a03bc5f302fe)) (q (w 0x19aa03dc75d0496 0xfc03d8105020e 0x12c429084e300ee 0xcb201fc78f0b32) (w 0x120407482ff0272 0xfe3c78599007e 0xb3c17f82d712c9 0x242268481098a))) (q (q (w 0xbc01d878f007e 0xdc015805b00c6 0xae01b874b0f06 0x21b2017c1390e19) (w 0x20d201bc47100e6 0xeec1c2840d01be 0x131420784a3077a 0x9c430184710992)) (q (w 0x4bc085403b80e6 0x11c401b84170076 0x94c3c2802b00e6 0xdc407403b8f1a) (w 0x1f341598000807f 0xee015803b007e 0x1e140158037044d 0xde01d818b0002)))) (q (q (q (w 0xdc05381fd0f09 0x186c1e640378056 0xee30b87090156 0xf3201bc0370785) (w 0x1c242f780ab007a 0x1f4c12987c8807f 0x18e13884f480b7 0x1704559857b0679)) (q (w 0x18bc315855512ce 0x53a03bc8c91346 0x173c01f407b8476 0x20d44df8556807f) (w 0x1c8404285eb0702 0x1e8c41882a504fe 0x17cc0bf8271063a 0x8ec03880828137))) (q (q (w 0x28e09b81228143 0x37e36880bd0e71 0x38e2fa85f90f6d 0x28433580df0145) (w 0x9c40bf803f0136 0xac01b801d0f1a 0x37e30185ac8147 0x1ee0bb834900f5)) (q (w 0x1b440df82a30e8e 0x39e04c831d0f1e 0x254c05e81bf0ee9 0xdc3c6809901ce) (w 0x28c06f87870056 0x1de2051c02b006e 0x1b9c01f80bd0136 0xdc00e80a30316))))) (q (q (q (q (w 0x200c3ee40a38056 0x19242bc831b0fc2 0x18c0c5815506d2 0x38c1f383e10716) (w 0xa641e684cd0bb2 0xb245a885e10bc6 0x2ac08a86d50f26 0x60c259846d008e)) (q (w 0xac01b86030146 0x18e3688744808f 0x121400e80010eb6 0xdc0bf82710142) (w 0xac3c6804700b6 0xc5a01bc0470e96 0xde02380370316 0x31c3a883110ecd))) (q (q (w 0x11e015803704d6 0x20c0ee805f0375 0x16e1358097025a 0x16a023c0c1008d) (w 0x574135836f08fa 0x25c13581870b32 0xae0158037008e 0x146428d83a50481)) (q (w 0xab40fc40378c96 0x340c081d6808f 0xf340fa8445111a 0x9dc1bb85ef02f6) (w 0x7640d481af09be 0x1cc238832480b7 0x1d44041c39d04ee 0x28e01580978182)))) (q (q (q (w 0x28c0158277008d 0x2e40648146808f 0x10ec2c1866f04c6 0x1f3a055c7cb0502) (w 0x2ac29781eb0e7a 0x28c023831712e6 0x82442b86f28157 0x9dc039835103c6)) (q (w 0x11c42940df835a 0x37c051875b0002 0x11e060802b0156 0x8940a1824f0125) (w 0x261c20983d700aa 0x198417880558d52 0x277c32d8ab30d0a 0x5c05c89570c9e))) (q (q (w 0x2d4131844f16b6 0x1d6406f87af0506 0x1f1c060843b0bee 0x24341dc87bd0a5e) (w 0x28c02387c50f7e 0xe400640478056 0x228c4998331088e 0xe623687a7073a)) (q (w 0x29c01582770f0a 0xc3a023c0470127 0x6d41e6833504f2 0x18043c78617140a) (w 0x205a055c2750b0a 0x161430087130e0e 0xac0558046816b 0x219c545841e8157))))))))) (q (q (q (q (q (q (q (q (w 0xa9c13a847101cf 0x288c2f3839d0b0a 0xbe437c83fc81d3 0xa9c0d685990156) (w 0xac02380e90b0a 0xac02380e90a22 0x3ce13a82ac8157 0x9d40d689eb0169)) (q (w 0x2b3406b803081ff 0xcdc07f8bd70f62 0xac140878f16ea 0x37c0f5827c8063) (w 0x1be413a80f309d2 0x1664015803105f2 0x1442018c0ab008e 0xac01887af01be))) (q (q (w 0x14dc1bd847481af 0x2544ab86e90e2e 0x10ec06b8263089e 0xc43df890d0f7a) (w 0x166401585010156 0x237c3804031808e 0x12cc56b85e1073e 0xc43a580958626)) (q (w 0xc6015804704ea 0xf425b8bfb093d 0xb6c2f781410232 0x17a415840478a3a) (w 0x14bc3c440ab8802 0x37e05181f881af 0xc401581790f01 0x1ac10781e281e7)))) (q (q (q (w 0xe842c9800d08a6 0x13bc2f4829509fe 0x6b420080ab115a 0xac13b83fd069a) (w 0x402055c0f30062 0x207c05c8c1f021a 0x24bc2c180c3002e 0x1cc3c687850876)) (q (w 0x1ce06382830f0e 0x2acc26e866100a9 0x1bb4342864f0cb6 0x255c00b80b90a5e) (w 0x24bc2c18763169e 0x1284000843b0182 0x31c14185f916b6 0x37c0558073011a))) (q (q (w 0xd5c01585010146 0xb9c1e640558062 0x2b5a039c585036a 0x189c260860d0946) (w 0xc34207854f0f1e 0x9d43c38a110b62 0xac02a826b0b0a 0x25c3a540318062)) (q (w 0x1e3a018c02b0062 0x15601887810426 0x180426f8ad300b5 0x103c449405b84ee) (w 0x2e242d085a3006e 0x15e45fd8b050a9e 0x9dc3008adb15a6 0x16c038832b0be2))))) (q (q (q (q (w 0x153c1bc87f0811b 0x5fc2f984f709f6 0xb8c262409789be 0x228426484110826) (w 0x1ecc3ab813f012e 0x32051c7b90f5e 0xb2c0778b3f06be 0x20c051828d035a)) (q (w 0xc4015805504ee 0xf6c23f405588a2 0x3a402a40a3940a 0x117c34440ab8056) (w 0x146400685d302fa 0xa340d682cb01de 0x1db437782308187 0x128c5bf833716ce))) (q (q (w 0x17842e985e9098a 0x4fc1538a230352 0x30c3d787b30eae 0x9d4051878f0156) (w 0xac30080550b0a 0x20c01540558062 0x5dc0d781de8157 0x43c2b9820d01e2)) (q (w 0xf3458284b70756 0x9dc210842b17f6 0x1c419585f10c2e 0xde40b084f08187) (w 0x17a426c80c3076e 0x1541578071011a 0x17c41ce82770156 0xc4195802b00b6)))) (q (q (q (w 0x17c035800c811b 0x1e24046873a80bf 0x1ae015805b16ee 0x1cdc038c0711585) (w 0x2f403887388187 0x1aea038c3790186 0x30e4c38a930e22 0x218c038843d0ece)) (q (w 0x2ddc1ce827700d6 0x35c02a80ab0056 0x1ae3c6802b00b6 0x1dbc04686d10e85) (w 0x1d443e087ab017a 0x16c055806b0f8a 0x16e3c787870056 0x1ac2035c26f012d))) (q (q (w 0x1a2c35a8659049a 0x29643178c2f02de 0x197c2a884e70032 0x1d7c42989ff13b2) (w 0xfd424c40199402 0x239c355882b0db2 0x3544d98ac90822 0x280400c813f126a)) (q (w 0xac03580830f1a 0x1a3c36040198062 0x18446178c2d060e 0x154447084e70c5e) (w 0x1f043d589d90cbe 0x20c3ac80bd00d6 0xc401580190f8a 0x663c3805b00aa)))))) (q (q (q (q (q (w 0x161402ac0a30f1d 0xd4a038c60100b7 0x8bc1348c351152 0x29642a785b30486) (w 0x103c25183f1100e 0x4fc49a84c51366 0x1d42041c2750b0a 0x1c4228808301d2)) (q (w 0xac00c80310f06 0x1c60fc80198f0e 0xa8a041c9730651 0x2cfc42b817708be) (w 0x9dc300828d035a 0x20e0358082811b 0x25e5ed844101b1 0x25c09c802f0185))) (q (q (w 0x1f2c3ed8583002e 0x4e417f826c805f 0x21143e7809781ca 0x1eaa017c06b005e) (w 0x20c017890d00d6 0xac038808d17ae 0xbe3c380190062 0xc4015808d0f01)) (q (w 0x1ac04b878480d7 0xbc2cc80190062 0x663c3878300e2 0x13ec1f188050545) (w 0x9bc0bf85f309ee 0x26c4a9402f89be 0x6404c802b008e 0x1ec050406b8062)))) (q (q (q (w 0x254c3a68071863a 0x1ac36885ad0132 0x9dc01886010132 0x1ae00c878d0056) (w 0x21456983e30aad 0x5fc2f984f709f6 0x5641ce827709be 0xc43c6806b0c46)) (q (w 0xcd4039406b8056 0x1ee135858504ea 0x6403d806b0f0d 0x1c4031406b8056) (w 0xa0404c80bd0ee2 0x844148805e80c7 0x13ec1f1857501ba 0x137c0bf85f309ee))) (q (q (w 0x188c422878904ee 0x6413b878d00c6 0x17e035802b0062 0x1f24000802f1011) (w 0x64018802b00be 0x4bc457402f80d6 0x9d43c385631422 0xac00c802f04d6)) (q (w 0x9200cc0930062 0xe0c03f82e90042 0x27f41b3849b0276 0x252c52a8397106a) (w 0x642048c0308c6 0x3ac23882ab0c2e 0x8607584090036 0x8425181db0989))))) (q (q (q (q (w 0xf0c06387810ece 0x8603a87850f0e 0x2d2a012c2ad0f11 0x1d44097806110f2) (w 0x1e3c3c080c1093a 0x1f3462f899a8057 0x12c429a89690e3e 0x1f7c0d087ce805f)) (q (w 0x58c2e08611005e 0x1e3c17c81910c56 0x1e1c01080190056 0xecc06987508043) (w 0x58c0b380490d4a 0x12ec29588370672 0x1e2c3b38a7f183a 0x31c1ab82830bf2))) (q (q (w 0xbe00c825d0042 0x191a018c78d112a 0xcdc066838b16f6 0x180c60e84bb0c3e) (w 0x29fc500803480bf 0xbe42b789a30cde 0x25a4017878f0f9a 0x8414185f90a6a)) (q (w 0x1be2017c0310032 0x8401787e305f2 0x30e41e140218062 0x25fc5c9857f047a) (w 0x180c01087830f02 0xc60108782805f 0x31c3c4803b0ecd 0xd603a87851082)))) (q (q (q (w 0xf1c1cb840314c1 0x504533887d037a 0xd43c5403b8c06 0x1d43c2802f0062) (w 0xebc04f402f8032 0xd615583ab0fda 0x1e0406384070ecd 0x1e1401883c308e2)) (q (w 0x97a018c01912d2 0x119423185e30716 0x21e439d40618c06 0x18425184c1082a) (w 0x33423880c7103e 0xf0c2fc85350976 0xc400c80210f06 0x8ac4ed40638f16))) (q (q (w 0x32433e80770066 0xa0c2b7852312d2 0x2e42fc84bb183a 0x1e3c3e680c10a6a) (w 0x644b4803100c6 0x1e1c3c6802f0042 0x6e2017c1710043 0x10c32686c3047a)) (q (w 0x1e0c19b871e8063 0x3ac2f185eb0062 0x180c3c08b57114e 0x6401780210966) (w 0xbe1e1802103fa 0x334030846f0785 0x84259802f0976 0xbe00c852d0bea))))))) (q (q (q (q (q (q (w 0x1e32018c0cd00c1 0x82017c78b005e 0xb62010c02f0e96 0xbe010878101d6) (w 0x164c2d1889110bd 0xa5404440338af2 0x22440a48a708087 0x1f402186c30366)) (q (w 0x312c0978b4b066e 0x27f427940439342 0x11c458882dd0baa 0x2fec02182e9073a) (w 0x843c380c70ece 0xf343c080eb0032 0x10e01784b9096e 0xb6c55a85d70079))) (q (q (w 0x12dc1e680430f06 0x3ac010802f0972 0xd340e4402f8f02 0xbe017878e807b) (w 0x10e38f83370a29 0x10c3c180eb0079 0xac3c3403d81d6 0x4bc399402b8c46)) (q (w 0x1e440924043898a 0xd1c14983210102 0x1dcc34083e5156a 0xf3401580430f7e) (w 0xf425184b9096e 0x1e04075802f018e 0x82015c0190042 0x18c439d402f85b2)))) (q (q (q (w 0x164c1d38bfb1122 0xcdc32485790b22 0x3344378acd0ece 0xac0638021005e) (w 0x1e1c3c780190a6a 0x1c7c24988aa805f 0x9740108601005e 0x2e4175402f8032)) (q (w 0x115c064853102da 0xcc3fc403d8506 0x1e3c3b3878917f6 0x12e4063825d0042) (w 0xce00c8535007a 0x71436d837f1191 0x15bc17c871f0192 0xf341e7803d0066))) (q (q (w 0x6401784b9096e 0x2722017c02b0506 0x8dc3b3403385e2 0x1e3c06388b1103e) (w 0x114401086010f06 0xf6017802b0bf2 0xfe409480cd0205 0x2e443a84711622)) (q (w 0x31c2b780330ece 0xbc1418021007a 0xf0c00c802b0192 0xadc488402b8f1a) (w 0x8423783ed018e 0xf0c01584b3097a 0x137c29d83768043 0x25a401087848057))))) (q (q (q (q (w 0x25a43c240218032 0x86010878c805f 0xa3400480eb16c9 0xafc1448bf4807b) (w 0x18412f80cd005a 0xfac3b34043832e 0x12e425b8a93079a 0x20dc00880430946)) (q (w 0x14d43c5873b0a56 0x3d4238825d0c2e 0x97401e80e30f02 0x843c7801916ee) (w 0xb435683928087 0x253c0b586a70c26 0x65c0b284db132e 0x1e2c3c4852b106e))) (q (q (w 0x1144021825d0a6a 0xf4071878101ea 0x1e1c00c802104ba 0xf845498486807b) (w 0x10ac1f6819f0946 0x2a2c1e68a690226 0xe7423880ed00de 0x1e3c2f88b770e76)) (q (w 0xf63c38021007a 0xae401183370995 0xf43c14043832e 0xf3201ec021003a) (w 0xfb40768a8b14d2 0x1e02031c39d08e2 0x269406a8751000a 0x27842bc85a3040a)))) (q (q (q (w 0x26841b2833705a2 0xf429a825d008a 0x1ae30b80210032 0x266c275852b10e5) (w 0x86c4158561087a 0x153c31e83cb0b2e 0xcdc4f085790b46 0xd941f882e905da)) (q (w 0x261c26489a11352 0x1ac08b81391526 0x6429a825d007a 0x1c601085f10c2e) (w 0x1c43ae80bd00d5 0x13143c3406b807a 0xf403584a3008a 0xfc3c1406b8f1e))) (q (q (w 0xf43a88451009e 0x1e1c03580210032 0x3ec41b403f8f1e 0x73c34881d480d7) (w 0x1d7c3a784eb016e 0xf3400b802b009e 0x13144038477087a 0x168c2a7863d17f6)) (q (w 0x192420885790b22 0xd9417483370992 0xf422889a1130e 0x14d45bb825d007e) (w 0x185c01085f10032 0x1e0a015c03d008a 0xac3a8804f008e 0xf422880210032)))))) (q (q (q (q (q (w 0x114262402b807e 0x128c49880b10f06 0x1e1c01e80210056 0x5840e7402b8f1e) (w 0x238402b899b0446 0x191c2e885e50c1a 0x131417483370946 0x180c52d89a106ca)) (q (w 0xf629a8a0104ba 0xae4008802d1819 0x14ac0cb88370c3e 0x14d412e87810f16) (w 0x242498139027e 0x84015803d0c06 0xe64045402d8032 0x1b403e842b00de))) (q (q (w 0x12e449880450036 0x8401e812f005a 0x1e0a016c02b0032 0xb4010803f803a) (w 0x664026868c808f 0x2cc403884314b2 0x1d4402780bf09c6 0x1324209841108a2)) (q (w 0x1363c58535098a 0x954011859b1325 0x8e03580f70492 0x1e0414687a10835) (w 0x11440108019009e 0x11c3c180578ea2 0x14d4011406b805a 0x1ac3a8878b0266)))) (q (q (q (w 0x8400c8047009a 0x1d0a011c02d0056 0xf4264841500c6 0xac00c8021003a) (w 0x17cc37f402d8046 0x153c2a8875f09be 0x201c21e8a5906f2 0x131426483f10826)) (q (w 0xac011802d08a2 0x23643c0402d8042 0x104c05f80b31086 0x13c26484e30822) (w 0x1144010802d0912 0x1e02016c0230032 0x1743d7403d8012 0x3032023c01d007a))) (q (q (w 0xb4c606404d8052 0x4e42498a2b057a 0x17e429a860304ba 0x8402380f5007e) (w 0xfe016802b0032 0x15c3ac84890f5d 0xb401f84510952 0x11e00c80210046)) (q (w 0x9c4cf898511ad 0x6342c9834b036e 0xabc0ec87f90a76 0xfe01f8750804f) (w 0x10401a83450799 0x169c0db824300b2 0x15e42c88593006e 0xe740ec87f90a76))))) (q (q (q (q (w 0x6429a86030e76 0x11c157812f09be 0x17cc016813d0046 0x64228803f009e) (w 0x167c08e40358042 0x210c0ca82bf03a6 0x3dc07d80bf0166 0x138c01a84110826)) (q (w 0x11c2fc803f009e 0x14d42288021005a 0xf72015c02b0032 0xe74238839914d2) (w 0x6e097801b005b 0x105400d802d0e85 0x74262812f0982 0x1e0200dc9310946))) (q (q (w 0x6c22887510912 0x6401080230056 0x13c013873a805b 0x104420a802d0ea2) (w 0xf3c00d84c1081e 0x8c01584a31262 0x6429a84510042 0xbf41c7401b8f0e)) (q (w 0x236412e89a106ca 0xe2c2f185d88047 0x33425982b50086 0x23a2013c4b300c2) (w 0xadc3c1822d1202 0x4bc0ab8cb1029a 0x12f4010801d0752 0x222a015c0190036)))) (q (q (q (w 0x992016c5f3064e 0x45400d40358692 0xfe0158750806f 0x163dd80050f8d) (w 0xbf41b180511335 0x4bc4d0836505de 0xe1c00283fb0a6a 0x8437a8151003e)) (q (w 0x6400d803f006e 0x1f0c01187e0800b 0xdc097802b000e 0x6c01f846d004e) (w 0x1415780190a6a 0x1e5c2138188800b 0x33407e804906ea 0x23d441d853b079a))) (q (q (w 0x228c3d380ed08c6 0xfc002839d0072 0x4bc25980190042 0x1600d846d006e) (w 0x6e2003c1f30415 0x2bdc48b8ac103de 0xec36a85ab0bca 0x11b425980190c06)) (q (w 0xd44138006803f 0x11b42598603073a 0x7c0138872800f 0x11b40028153000e) (w 0x14d400d802b006e 0x163c680210032 0x1e29680310085 0x187c003838b08c1)))))))) (q (q (q (q (q (q (w 0x672003c52d0c06 0x11b4013401b88de 0x14017401f8a5a 0x10fc2e640238032) (w 0x110c36e40278512 0x22241bf84a718f2 0xde44418017079e 0x2b43dc80d1089e)) (q (w 0x24dc3ef85f309be 0x1f54290852d0a66 0x29c000843b00ea 0x1401187cf0bee) (w 0xd92002c0190042 0x16bc3c740218012 0x2e845ba87dc8047 0xae00c8533000a))) (q (q (w 0x143fa89b91209 0x1e0417d8766805f 0xd63c2878f0063 0xd417b84c30f0d) (w 0x202a01bc281000a 0xbc1b382e90d72 0x1e3c09c81170be2 0xa040028787006a)) (q (w 0x1f82017c337006e 0x14b40158b6b06d6 0xdc201bc0050032 0xe63c787510ff6) (w 0xee027836b0f1d 0x1414087850072 0x11ac00540398032 0x1e143f580390fae)))) (q (q (q (w 0x2e00285990502 0x1e3c00280c70061 0xc63c2800b8016 0x1f42017c281005e) (w 0x58c357403996d6 0x113c0c881eb0cde 0xfe17c80c9118e 0xfa020cb6b0f69)) (q (w 0xbc00c80050b32 0x10602087b6807f 0x14b43b0855f1741 0x288c2f382dc8087) (w 0x10c05680478ebe 0x642998603000a 0x12617e86688087 0x10f452c80110d7d))) (q (q (w 0x88c40381cf03a6 0x26cc262899b07e2 0x1e0400484c91592 0x6400285991402) (w 0x146017803f08a2 0x10402184890f15 0x1144028852d0a66 0xfc00c8337000a)) (q (w 0x1e2c05687888087 0x15e296878a80a3 0x14cc02840598032 0x10c3c083170a5a) (w 0xfe3c3803f0032 0x17040b18c5f0551 0xdca021c62b0322 0x14654e89ad116a))))) (q (q (q (q (w 0xc044c5829f039d 0x17d406480330086 0x52c44e40438172 0x1763e187610eee) (w 0x18640e8b6b0f81 0x18e3d7801d0ead 0x1432b8aaf0609 0x1e0c225878880d7)) (q (w 0x88c048406f8f02 0x1c60b4889703aa 0x3043c0806f00b9 0x1a6c002804300e2) (w 0x31c01f833f0d9a 0x1e2a021c02f0032 0x14b4299806180c2 0x643c080430a42))) (q (q (w 0x1e0a021c03f000a 0x1c63c0806f80d6 0x1f0a021c03f0086 0x73203ac15d0c66) (w 0x15bc025829f0d8a 0xf542e281430c5e 0x255c1bf81311366 0x31c06085830192)) (q (w 0x1e0203bc0010a66 0x1b5c343807700ea 0xcfc36486cf0d96 0x1e14000852d0a66) (w 0x142cc80190086 0xbe3c3803f005e 0x12ec01480b90cf9 0xfe06485f9106e)))) (q (q (q (w 0xfc021cc930f15 0xbc19b80050032 0x2e443a407588a2 0x1d6060807480ef) (w 0x26e450283db1249 0x1f63c7807b8c06 0x1d619b800500ea 0x19bc464856f0831)) (q (w 0x1fe17c828303d6 0x2d72040c4fd17a5 0x73c008808105fa 0x18ba041c837032e) (w 0x1322042c8c91102 0xd644d984c50542 0x13f43558719010a 0x1e22044c33b0672))) (q (q (w 0x73c0c6878b03f6 0x22417e862f0402 0xcec03a807f0106 0x142cc802f0672) (w 0x310c37040838032 0x265c26d894f091a 0x14a045c197146e 0x13ac06581d50006)) (q (w 0x23243178a2b0272 0xe339866106ce 0x139400980270195 0x20ac171843d0c1e) (w 0xd6426284c907e2 0x13f4339800305fe 0x17e44ff833b0672 0x1fc22880830092)))))) (q (q (q (q (q (w 0xbc19c833b00ea 0xe00c80050b32 0x2e5427182fd0111 0x1fc2288003009e) (w 0xbc19c833b00ea 0xe00c80050b32 0x6343c58585054d 0x2e5406580a5057e)) (q (w 0xf541bf86dd0cf6 0x18bc09c85c5002e 0xbf45648be71192 0xc29685330112) (w 0x142cc807500fe 0xcec19c85f90032 0x58c0674003805e 0xce414184bb007e))) (q (q (w 0x65c0e780110676 0x4e2fc88370a5a 0xce4350867f0101 0x206c3b840278676) (w 0x12341b387cb0272 0x44009802703fe 0x14b441b8197039e 0x166414080230f1e)) (q (w 0xbc00c8337000a 0xc18b40138006 0x1f340fd87ca804f 0x29415f8c79031a) (w 0xdfc36e867b0196 0x170c00b83d51112 0x268c31781390b8a 0x2b245f38b951192)))) (q (q (q (w 0x14b4299808905fa 0xc009807f004e 0x142cc83390676 0xe01785f90032) (w 0x1414084b50f09 0x225c16880768027 0x1e1401b801308ae 0x32419b80030502)) (q (w 0xd02013c019005e 0x2e40ca865b0d9e 0x7a40f38163039e 0xbc00c80c9004e) (w 0xc1408785006e 0xa043c2807d066e 0x19f2013c337000a 0x2e406480290182))) (q (q (w 0x73414f86f8806f 0x15bc43a8129006e 0x32414180330172 0x1a545038192806f) (w 0x184438c871d0cb2 0x17e431580850b8a 0x26cc02589aa807f 0xc1c05b811f0c9e)) (q (w 0x1a4c34786fb0d82 0x73c0e981750d16 0xfe01f82d10d8a 0x1844275819313ad) (w 0x18ac464862f0b8a 0x29415f40498bf2 0x2c6406540538512 0x13ac21e4075860e))))) (q (q (w 0x13241f882e3100e 0x14c03a811f098a 0x12416886c5039e 0xfc27189ff009e) (w 0xfe2fc8a2b006e 0xd0436486d706fd 0x126464862f07aa 0x1d60f381e91456)) (q (w 0xefc07084ab0981 0x1b3c36b870506fe 0x29643f883410d92 0x28ac03a8081840a) (w 0x260a03ac1e703d2 0xfc03a81650ab6 0x7f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,852055),(1,1008859647207530544),(2,240),(3,8191327264450965594153),(4,100609676443681),(5,1008924522353000502),(9,8322318400),(10,216195324652355589),(12,40),(13,1013428125940523060),(14,12953264180),(15,1013428120571011113),(16,824194470097879088),(17,8892294518310188138582),(18,1044903839738110005),(19,1008874492761989168),(21,125357077266537),(22,1031422182813835316),(23,123149530611760),(24,1008874492023799862),(25,8389091381),(26,1085435685689016348),(27,37783064320969480729919529),(28,8892371098201657999456),(29,4888593066177224749438054068199449),(30,35737752207393),(31,20771459321535767296822465038031126569),(32,8892299017510292586550),(33,132503902847078),(34,123155503390753),(35,72846304054482386411094040),(36,309515235328302435654737182724),(38,1918587497651042852868),(39,8412152194057900466201),(40,8892371081157550538877),(41,64874877337619),(42,9076883582631608811572),(43,15435898921),(44,1884265),(45,9076883578783318114356),(46,72846266958270125366804504),(47,549710361559413160758592577577),(48,72846340889406141052518464),(49,819690320177823768),(51,1139543211977187543),(52,8265109703064470167585),(53,106115153797172),(54,85768417058849),(55,100611824025652),(56,53330609356852),(57,1085495069049020620),(59,17531453764975203342147588),(61,1139543211305844788),(62,1085485720447975476),(63,309518862142632246942428938281),(64,170157800778023219766205396173124027129860),(66,13429792697193337421868),(67,123708011634800),(69,277330004671719346467611459625),(74,1085495069049102551),(76,12952436760),(78,557138001795125442408457101353),(81,9335160519312491077684),(83,1843287),(84,83818490218491243024018399850365588714052774487441412),(86,127008962437172),(87,5132058769976014949087129548357684),(90,9335151512112833814711),(93,8892344071651863789621),(104,7516938327),(109,391843407506776071),(112,8389271629),(113,15436529783),(115,4888635188481717033192900013645977),(136,9335137987017615786141),(138,15101255840),(142,8389492787),(147,1013428127417245849),(149,8892402627244522250385),(152,8187994189),(154,8892330548751776514072),(162,4612217502561206722598),(167,7121298999746992775313),(174,106115153920052),(185,75868987583445778883543217),(194,76473450213997476484194449),(200,68723503702052),(205,468430989786751023),(218,15973703895),(219,819750800901324841),(245,68726255263797),(246,4501478481429866856517),(248,609133602643964089856338354214),(252,1753212),(253,132506655170726),(257,1085497267938140336),(266,596759038729724023150615117876),(267,68009198616287243846205468),(268,1139544862318403799),(281,20605305822063862181305002000046735396),(282,132506655137968),(317,15905824819),(320,1015895),(325,3689691127350883926025),(326,12282388532),(339,1085498367583903910),(340,2361467000100808409132),(348,34088551759894),(352,9076883578232086429879),(353,860287595594170409),(356,1135030815585591452),(367,1085491219684319404),(368,8892362091552159506578),(370,1139543211977138364),(381,1139543211305787549),(388,9003096605238333579460),(393,132506655138011),(395,1753192),(399,139102583488540),(401,1139545961829769405),(404,117659958837302),(409,8892294468828205129781),(417,35667370430758767011749929),(420,12953575596),(452,40047821158502568039735887155843940525),(461,463926292526833705),(470,123709487784083),(482,596755108945871358279897497652),(489,1085489568268910644),(492,35665599322618872151064580),(493,1139545961829867572),(503,74357830308921993313255549),(511,8892344075503711821981),(517,1085491219684491454),(524,33853944789815585354924076),(526,554003234286264358),(529,139104396026081),(557,1139544862318452929),(558,454892702644117542),(564,9076883557890785730612),(569,1026877343580725289),(572,1013398437112578076),(577,8892402614602286104749),(580,69822218027972258880102425),(586,609139345300375144466853789821),(594,557140120994437534405532057628),(598,3837386676580274069545),(607,123709488087164),(611,114905475432480),(616,4611960768244784373799),(617,8892344075504718160017),(619,4353900032386247565359),(643,72846562326921515114274992),(648,105563317338165),(649,1085491219952541841),(674,1099010815599329485),(699,1026874047126118425),(705,712772),(718,76471273209926263048142876),(725,100066028355638),(760,16980549684),(761,16443547700),(804,15973728446),(808,126458938441830),(811,1085489568940482612),(812,213858904293420),(822,1278104),(823,68726725025845),(826,3252501),(827,25087350827038277195972612),(828,8892402627796627087543),(830,3172948079714691497988),(839,3252517),(842,3350821),(844,1139545961830064353),(850,217707194990636),(852,222105241501740),(855,4132561619850535206916),(866,288265014861987879),(867,33853944789819433645621292),(875,3219781),(882,3285319),(891,1044962122512392367),(893,3318097),(906,3837377668281373466665),(916,12396775029065400975376),(917,8892362091552226476165),(933,1843414),(949,1787976884513071108),(973,139100905914420),(1016,8389492804),(1018,1139543211775549492),(1021,139104395567156),(1022,139104396026076),(1038,1085495069048840375),(1042,47832447107091),(1044,1085494519158989007),(1051,463901001410486280),(1056,463926290647785513),(1063,85772107948056),(1064,1139543210634739869),(1067,12819292332),(1076,100066027552821),(1081,126454307422310),(1086,139104731644126),(1087,9003096601389707247822),(1090,1130537663063695566),(1091,32989040255012),(1093,9003042535650968838196),(1095,531458844581601318),(1101,132506252402845),(1102,1085473625350602909),(1108,16845750444),(1115,68727664689229),(1124,8389165116),(1127,139104194642135),(1129,19345063877848428137775132),(1134,563005482785480745),(1142,139103322169534),(1145,132506655170695),(1183,139104194666711),(1185,139104396026044),(1192,1108018015457779889),(1195,26642653190),(1201,1108018014384013484),(1213,454896551270432809),(1215,12953575478),(1217,563009334029361188),(1221,31131979875570177766735876),(1223,15301681193),(1228,1135039613288546406),(1229,283758665985802284),(1237,12396716474022498664464),(1238,137455128600766),(1244,139103120842942),(1245,1139528915976200224),(1248,105563585773593),(1249,9003096602489420095684),(1252,8389099579),(1259,288265014660677676),(1261,288265014862004268),(1265,33852284393686771224117264),(1277,8389009453),(1280,8389140539),(1282,139104395911375),(1285,1085489570416959660),(1289,1819489987478298665),(1295,132506655113406),(1296,16846012620),(1297,132506655146199),(1301,57177826205701),(1302,60480052568102),(1307,495452590638030889),(1308,515045322516465967765447049350),(1309,1085494518689226902),(1313,132506654974128),(1314,132506654974145),(1334,999917878961954951),(1342,8389435469),(1350,609133601721721462314133585958),(1353,53332622712861),(1358,132506654875825),(1369,3689691126247949647876),(1383,1085491220154384599),(1387,137455128600798),(1390,132506252337342),(1421,436884902144081949),(1448,15101280465),(1456,72846562344937562689806512),(1461,132506655170775),(1466,139104396042430),(1470,74357719556396108056346774),(1471,137454457438398),(1483,34088551882790),(1488,126459138875433),(1497,531458295094239270),(1503,1085491219684073617),(1537,999917878961954963),(1538,9335137996365947863216),(1550,463904850171043881),(1584,35665710034617308832768041),(1596,531472590289100822),(1610,132506654310463),(1628,132506655170758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x232431780170d5d 0x47c047872880eb 0x1bec36083070242 0x72c0ba86930d1e) (w 0x3e433e40838a66 0x1abc08e40298052 0xa433b82bf089e 0x8a404181cd00a6)) (q (w 0xb4401b86c513ae 0x17e401f853300ea 0x14e06288d28053 0x14c0c7800f0029) (w 0xdc03a82d10052 0x122007c03f0a66 0x114404080190a66 0x79c0f480190a66))) (q (q (w 0xa600b88c8802b 0xa410280170fe1 0x114401f800f002a 0xbc00c80050b32) (w 0x1e2a007c0270006 0x38426084a316fe 0x47430680db1566 0x1b1435788250c4e)) (q (w 0xcdc002859900ea 0x5c00085330a5a 0x36a00ac0190b06 0x116409883950b8a) (w 0x1b943b5837f18f2 0x1b2436686cb0dae 0x540f481e70682 0x160c2968533002e)))) (q (q (q (w 0x3c3c280010876 0x17e400c8003004e 0x12fa001c787005e 0x29c3c28003066e) (w 0x1574313400f8006 0x440ba86950e3a 0x266c11181cf03a6 0x166431582f905de)) (q (w 0xf3c306800f0032 0x180c323861d079a 0xc19b8add0966 0x28b43c54011800a) (w 0x18ac177899b0446 0x18342bc85850022 0x180c25986470c92 0x3c19b80050006))) (q (q (w 0x3c3a58002801f 0x8d429f8172801f 0x462188585135a 0x16643dd80870f8d) (w 0x15143da4027800a 0x213a017c5e10ba2 0x143ac813507fe 0x21c2a287c0806f)) (q (w 0xf342f085d1005e 0x12cc56e86470c3a 0x16643c283370c06 0xc00780a7000a) (w 0x1edc23487c2805f 0xaa4111845d145a 0xbc31582e905a2 0x191c30685790032))))) (q (q (q (q (w 0x12cc3248585004e 0x1e1419b88ed0c06 0xc00780a7000a 0x16643638626801f) (w 0x28dc3c5402f879e 0x18741e6878f005e 0x191c2bc85850c1a 0x180c47684b30c92)) (q (w 0x1e1400c800515ba 0xbe19b83390676 0x1f0c3e0805f1115 0xfc139836e807f) (w 0x642fc862b05d2 0x161430685e50ba2 0x180c4b186470c92 0x1405387850966))) (q (q (w 0x49c1ff8872807f 0x15e400c8a370f86 0x18741e686490b0a 0x1e1425986030c8e) (w 0xfc0028add014e 0x1e14476878f007f 0xc053800f005e 0x1744442400f866e)) (q (w 0x12cc04a86471742 0x1456e80190c06 0x44328402f8a42 0x1400c852d005e) (w 0x180c25989628023 0x4400781f70f0a 0x1419b8003014e 0xd9409c80348007)))) (q (q (q (w 0xf2007c0050f0e 0xd84007802f85f2 0x3e000800306ca 0x1e043c183230581) (w 0x180c002878f16ea 0x73c14f8a8c8093 0x2e406480331316 0x17e007878280a7)) (q (w 0x287c00c80530f15 0x1ac3c04053800a 0x17c3c3805300d7 0x3e00780490c06) (w 0x143c0889d0ecd 0x128c262812f018e 0x3c02f878700d6 0x12660e878a801f))) (q (q (w 0x136515804d106d 0x2df2029ca3b0f15 0xae42bc838b019a 0x180c0cb8343095a) (w 0xf64066806880bf 0x17e41b280451456 0x3c022c0190006 0x17c4cc864880d3)) (q (w 0x3074021406b9372 0x1403e80050032 0x2e5c01980768087 0x187443f804e80ef) (w 0x1d842c585d10bc2 0x1f0c00e86490c8e 0x20630180050032 0x1e1c5158077143e)))))) (q (q (q (q (q (w 0x64000800500be 0x3c03480430bf2 0x32403b405f8006 0xfcc28280a88107) (w 0x40cb8343095a 0x1443c140898bf2 0x130409780890f16 0x142cc8a2b098a)) (q (w 0xf3c25180190006 0x1e1c25b84b9079a 0x3c034804300be 0xbec036400f8006) (w 0xd943c3878f0f02 0x1f1a028c003000a 0x1e0a02fc7bb069a 0x3c028806992fe))) (q (q (w 0xd94017836080a3 0x3c001805100d2 0x15e41a1878a805f 0x642fc88cf15ae) (w 0xf32028c0050c2e 0x14425b806d10a2 0xb0a028c005140a 0xba036c1fb11e6)) (q (w 0x12400c4045808a 0x161443e878e8093 0x12600286030092 0x1f0c46785790685) (w 0x6401d80990f1e 0x12402d80050bf2 0xee3018001000a 0x2e5c0c682a70f15)))) (q (q (q (w 0x1540028019183a 0x180c002803b0c82 0x113c275828a8077 0x2dc2e2811d116e) (w 0x13415d81cf03e2 0x17e441b8197095a 0x14029883701f2 0x64001803b0c06)) (q (w 0x103c2414049819a 0x13041e6834912a2 0x12e425b86410f06 0x28ac1ec80490946) (w 0xc002803b0106 0x17e400c800f0c06 0x1e143c38045005e 0x1443c0400f8002))) (q (q (w 0x1e1c004878f0f0a 0xd8417482fd05ea 0x3c000800306ca 0xbe00080308013) (w 0x58c01783010321 0x243c380710032 0xd243c14031801e 0x1e1401d8042808b)) (q (w 0x814313403b8002 0x2dfc04040438c56 0x26b43c540498f0a 0xaec0cb8045000a) (w 0xec02185c50c1a 0x2400781f70006 0x1e1c01885f90032 0xd9409781148013))))) (q (q (q (q (w 0x3e18b80030012 0x9e25989b9004d 0xc62598067159d 0x14018805f004d) (w 0x12cc09384a4804f 0xc406080368063 0x12cc2058add018e 0x6c0314031800a)) (q (w 0x226c4e0404381ea 0x102c0188043006e 0x1400087850966 0x16aa01bc009001e) (w 0x10c01b865707fe 0x1e14259840b0062 0x140048001001e 0x10e23c8114806f))) (q (q (w 0xd241a78273042d 0x140218511069a 0x3c3c14043818e 0xde01b897f008b) (w 0x1e14259803f00d5 0x1400c85f90002 0x2a741a78388809b 0x161418980450692)) (q (w 0x17e404e804d0f16 0x3c3c28037055e 0x1400c80010012 0x2dac01540098006) (w 0x1484012400f800a 0x15c00440258a66 0x174c05a402b8032 0x145b587dd1446)))) (q (q (q (w 0xde00c85330a42 0x940568489008d 0x1040158039006e 0x14cc296800508a2) (w 0xd82012c0190012 0x14cc00180050666 0x1e0201cc0190012 0xc01280390042)) (q (w 0x1403080408043 0x64299852d0a42 0x31c060805c804b 0x14b43db87c302ba) (w 0xe600285990032 0x32e44d684051441 0x1ebc3da8a1f148a 0x2dfc30681ec808b))) (q (q (w 0xe2c22a84a3094e 0x1efc3e085831972 0x10ec2908045103a 0x11e03687b4808b) (w 0x11c026c81d0f05 0x14cc29080d1008a 0x943c285f70032 0x9601c80050b32)) (q (w 0x1b1a010c0090042 0x172c022c11d116e 0x6dc15d821b0b8a 0x16640fd88f3031a) (w 0x263c00c4051855e 0x2ecc17e805080a7 0x7ec4a1818d0f1e 0xd84174805900a6))))))) (q (q (q (q (q (q (w 0x242998003000a 0x14601085f90032 0x174c268845b0f1d 0x7ec28c88870f82) (w 0xc447818d0386 0x6400485330a42 0x180402880210bf2 0x14e002802b0b0a)) (q (w 0x161410a856500e5 0x13c00e875e80ab 0x1422880550f82 0x7600c85330a42) (w 0x634184827b0575 0xde43c481fb0be6 0x743c282810b06 0x1e1c028802b00a6))) (q (q (w 0x1401082af0bf2 0x6400485330006 0x56c032872a8007 0x29b460182e1001a) (w 0x226c2368115010e 0x19445d087b70966 0x1400c852d0b32 0x19e2010c0030012)) (q (w 0x1614189804716a2 0x6429985210042 0xc0048011000a 0x11e1d682e08043) (w 0x254028c06d0f95 0x4401082af0056 0x14842998003014e 0xe00280190012)))) (q (q (q (w 0xcc33784191191 0xd4002400985f2 0x22008c0c70002 0x94412284e30b32) (w 0x6400180050022 0x86002807d0013 0x250c2ce82e91635 0xae27185990f76)) (q (w 0xac42b87fb0f1d 0x143c38021066e 0xd7439440098012 0x196437d8719010a) (w 0x1e1c010ca010d52 0x1664271824504a2 0xc00c825b000a 0x12c0e840098012))) (q (q (w 0xa7c4ab805d1316 0x1c6404280c10192 0x1664352865913c6 0x27ec05c80c7000a) (w 0xae00c80330006 0x304315841d00b9 0xa7c14581d0806b 0x135c2e388b7089e)) (q (w 0x2e42fa850d083a 0x1f0a025c221043a 0x12c3a48777029e 0x884123803505d2) (w 0x143c0802b043a 0x6406380030486 0x138c038802b80d2 0x263c380090016))))) (q (q (q (q (w 0xd63dd81110ed9 0x1724142837b0465 0x12e0b4897b0e2a 0x28c1e68641015d) (w 0x281403d85f107b6 0x1400880538f1e 0xd5c00484e10c06 0x1bec01e89aa8023)) (q (w 0x28040f58a7d1426 0x944122825b0042 0x640088787007b 0x4600180050b32) (w 0x15626d839b0b99 0x15202bc0e30f6e 0xa6c02b805d0bea 0x260c0c880c10c4a))) (q (q (w 0x64063802b02d2 0x1bc031402b800a 0x640158055809e 0x4400587870002) (w 0x128c3fa40098012 0x2e00280c71526 0x2600080090f09 0x10d460280210fc1)) (q (w 0x96c12282510e92 0x14cc5d080390fa6 0x6400485210a5a 0xc12180050b32) (w 0xd6c4dd878e8013 0x640018c1d066e 0x16343cd40118f16 0x1e3c30189430146)))) (q (q (q (w 0x1e2a008c0050022 0x14c015c01908e6 0x14301801109c2 0x243c3831706ae) (w 0x4c420878a8023 0xcdc03e80190012 0x443c280090076 0x463c38001000a)) (q (w 0x1dc10f807f13ad 0x4e4fd80c90066 0x8453e808b0f15 0xc4fd825b048a) (w 0xce00c80050b32 0x17142e582870089 0x275c4ed89c88073 0x65c0cd80390576))) (q (q (w 0x22a01cc5f913f6 0x1e2c0cd803914fa 0xc00285990066 0x2400887870032) (w 0x96c12280208013 0x1abc0a2401193f6 0x1e142c18015002e 0x2602c8008802b)) (q (w 0xf3200bc5ef0169 0x90c50281b51486 0x1e3c00285850006 0x4ac0c240218012) (w 0x1d1442b800b063e 0x8419480230f1e 0xc121801904b6 0x1400485850a02)))))) (q (q (q (q (q (w 0x2e01787870002 0x15a41ae84c70b69 0xcdc25183cd18c2 0x2dd405188cf036a) (w 0x16143008243140a 0xc002878f0043 0x6400585f90012 0xea017c0010f0a)) (q (w 0x14004802f192a 0xf32005c7870016 0xbe2e8861d1386 0x13041e6840f0a0d) (w 0x2d82019c4a3096e 0x22a401783cd0ace 0x1e0437b8b7f0c3a 0x161429c88290066))) (q (q (w 0x1400182430012 0xbc026806c805f 0xc005803d0f0a 0x14e400085990032) (w 0x16c2017c0050012 0x5a44c1854f0a7e 0x242c282430f12 0x1400c80030016)) (q (w 0xf40178055005e 0xc00285990032 0xf62017c00b0002 0xd7401480cb014a) (w 0x15dc4d5835b0272 0x138c53e86750df6 0x4450086a50d52 0x17e4000825b048a)))) (q (q (q (w 0x1834313402993f6 0x854019854f0092 0x90c29c882900da 0xabc00485850a02) (w 0xbc00980290f0a 0x166400c80030016 0x39a019c001000a 0x288c1ce84710bce)) (q (w 0x16143ac853f054e 0x291429f80728073 0x1e14019804f0072 0x6401780130052) (w 0x2400180050b32 0x2372000c00b0002 0x43c3400b85f2 0x1401b80408003))) (q (q (w 0x4e00c85330a02 0x1ec43c780170f95 0x14cc29080050026 0x843ee40138032) (w 0x144011401796d6 0x223c00e40218a02 0x840078017066e 0xa0400982af0bf2)) (q (w 0x71c2998009000a 0x3e00c80030002 0x14cc00285990021 0x3c00c80030002) (w 0x276a00bc001004a 0x862fc888f043e 0x1d4010801d0029 0xabc2fc89fb0022))))) (q (q (q (q (w 0x142cc800f002e 0x40e385330012 0x63c380190006 0x263dd86990f69) (w 0x400280470175 0xf4c002400f8f12 0x143018009001e 0x1e3a004c0010966)) (q (w 0x1400487cb0846 0xd2004c001014e 0x3e1ab83c5018e 0xbdc172889b0ef5) (w 0x9142cc804b05d2 0x64002800f07a6 0x425980090006 0x161449f878e8013))) (q (q (w 0x29c0048784801f 0x9c3c240098002 0x1ff2008c001014e 0x1f8432887d900ce) (w 0x2429685330026 0x29c00280190022 0xac2f840098002 0x1403382190ffa)) (q (w 0x3c3c780090002 0x260fc80050002 0x7bc2c283130711 0x1444d8868801f) (w 0x159c10140118002 0xb7c44d87750027 0xc12180c70022 0x1252008c001000a)))) (q (q (q (w 0x16ac2698513092e 0x180c3a08bbf086e 0x2f439b40158966 0xb433640178e72) (w 0x5416f828d0036 0x90c004825b0022 0x6400080050006 0x19451c40118f12)) (q (w 0x5c601800d00f2 0x10c42368a6d0592 0xb7c00d81ef1136 0x14121800b002a) (w 0x6412d80090c46 0x4400084b30006 0xc12182348017 0x1d22006c0050002))) (q (q (w 0x145df846f000e 0x1d82003c4b30032 0x7c3bb4011803e 0x1c00880bd1136) (w 0x2c001825b000a 0xfba003c0190002 0x147c1d183cd085a 0x19242f088a90472)) (q (w 0x16141898ad7001e 0x240028243000e 0x425986030006 0x43a5800b055e) (w 0x2e0218030800f 0x12cc3c086570f05 0x1c05387850016 0xfa005c0050002)))))))) (q (w 0x1e14004809d066e 0x6400080a7000e 0x26005878b0bf2 0x2e843e180131415) (w 0x12cc00680090a5a 0x405380070f0a 0x1400c80030486 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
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
  intro h10 h15 h28 h36 h44 h46 h60 h64 h79 h81 h92 h106 h127 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u100 := (R (R (R Z3969 u15 15) u36 36) u79 79)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2076024 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1083 21),(R u101 Z1986 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨Z293,Z1235,(R u101 Z2304 101),Z3446⟩,⟨(R (R Z612 u74 74) u92 92),Z1518,Z2594,Z3753⟩,⟨Z925,(R u100 Z1750 100),(R (R Z2830 u53 53) u63 63),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1133 21),(R u100 Z2044 100),(R u121 Z3150 121)⟩,⟨Z405,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2380 u106 106),Z3517⟩,⟨(R u10 Z688 10),Z1540,Z2647,Z3821⟩,⟨(R Z959 u17 17),(R u100 Z1801 100),(R (R Z2880 u64 64) u184 184),Z4034⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1171 85),(R u57 Z2076 57),(R u127 Z3257 127)⟩,⟨(R u42 (R u10 Z475 10) 42),(R (R Z1366 u28 28) u155 155),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3601⟩,⟨Z797,(R (R Z1577 u15 15) u63 63),Z2680,Z3902⟩,⟨Z992,(R u37 Z1875 37),(R u57 Z2923 57),Z4071⟩⟩,⟨⟨Z178,Z1202,Z2217,Z3351⟩,⟨(R Z538 u15 15),(R u85 Z1475 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3644⟩,⟨Z883,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2778 u53 53),Z3933⟩,⟨(R Z1039 u92 92),(R u101 Z1936 101),(R u121 Z2939 121),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1103 85),(R u101 Z1998 101),(R u121 Z3040 121)⟩,⟨Z336,(R u57 Z1251 57),(R u101 Z2320 101),Z3475⟩,⟨(R Z616 u92 92),Z1524,Z2613,Z3757⟩,⟨(R Z932 u81 81),(R (R Z1763 u97 97) u106 106),Z2839,(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1143 21),(R u100 Z2049 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z420 1),(R (R Z1338 u74 74) u92 92),(R (R Z2406 u15 15) u63 63),Z3524⟩,⟨Z721,Z1544,(R u60 Z2652 60),Z3854⟩,⟨Z969,(R u100 Z1845 100),(R (R Z2885 u64 64) u184 184),Z4043⟩⟩,⟨⟨Z141,Z1189,(R u121 Z2109 121),(R (R u127 Z3261 127) u128 128)⟩,⟨(R u42 (R u10 Z479 10) 42),(R Z1390 u92 92),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3608⟩,⟨Z814,(R u127 Z1583 127),(R u100 Z2689 100),Z3911⟩,⟨Z1001,(R u101 Z1891 101),(R u57 Z2927 57),Z4124⟩⟩,⟨⟨(R u100 Z182 100),Z1215,Z2221,Z3372⟩,⟨Z547,Z1500,Z2553,Z3651⟩,⟨Z898,Z1635,Z2793,Z3943⟩,⟨(R u21 Z1046 21),(R u101 Z1941 101),(R u121 Z2943 121),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1108 85),Z2019,(R u57 Z3112 57)⟩,⟨(R Z375 u136 136),(R u121 Z1271 121),Z2359,Z3493⟩,⟨Z654,Z1529,(R Z2619 u179 179),Z3773⟩,⟨Z942,Z1785,(R u127 Z2849 127),Z4017⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1156 85),(R u100 Z2054 100),Z3193⟩,⟨(R Z455 u74 74),Z1352,Z2413,Z3547⟩,⟨Z789,Z1549,Z2660,Z3870⟩,⟨Z979,(R u100 Z1859 100),(R Z2907 u128 128),Z4055⟩⟩,⟨⟨Z158,Z1193,Z2170,Z3318⟩,⟨Z516,(R u21 Z1449 21),(R Z2484 u128 128),Z3612⟩,⟨Z818,(R u127 Z1592 127),Z2764,(R (R Z3919 u15 15) u79 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1906 37),(R u121 Z2931 121),Z4133⟩⟩,⟨⟨(R u100 Z186 100),Z1221,(R u100 Z2258 100),Z3388⟩,⟨(R Z559 u79 79),Z1507,(R (R Z2565 u58 58) u178 178),Z3668⟩,⟨(R Z906 u17 17),(R (R Z1655 u92 92) u128 128),Z2797,Z3951⟩,⟨(R u85 Z1062 85),(R u37 Z1960 37),(R u121 Z2979 121),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1128,(R Z2033 u36 36),(R u121 Z3137 121)⟩,⟨Z401,Z1288,Z2371,Z3501⟩,⟨(R u10 Z672 10),Z1536,Z2642,Z3810⟩,⟨Z946,(R u100 Z1797 100),Z2859,Z4026⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1166 85),Z2064,(R Z3207 u128 128)⟩,⟨(R u42 (R u10 Z469 10) 42),(R (R Z1362 u28 28) u155 155),(R u127 Z2425 127),Z3559⟩,⟨Z793,Z1554,Z2674,Z3896⟩,⟨(R Z985 u81 81),(R u100 Z1868 100),(R Z2911 u128 128),Z4061⟩⟩,⟨⟨(R u100 Z174 100),Z1197,(R (R Z2194 u44 44) u171 171),Z3323⟩,⟨Z528,(R u21 Z1461 21),Z2488,Z3635⟩,⟨Z822,Z1609,Z2770,Z3925⟩,⟨Z1027,(R u101 Z1932 101),(R u121 Z2935 121),Z4141⟩⟩,⟨⟨Z285,Z1226,(R u37 Z2290 37),Z3418⟩,⟨(R u10 Z567 10),Z1513,Z2590,Z3692⟩,⟨Z921,Z1712,Z2806,Z3957⟩,⟨(R u21 Z1077 21),(R u37 Z1971 37),(R u60 (R u57 Z3003 57) 60),(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1084 21),(R u101 Z1987 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨(R Z297 u69 69),(R u57 Z1239 57),(R u101 Z2311 101),Z3469⟩,⟨(R Z613 u74 74),Z1519,Z2604,Z3754⟩,⟨Z926,(R u100 Z1751 100),(R (R Z2832 u53 53) u63 63),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1140 21),Z2045,Z3158⟩,⟨Z406,(R (R Z1335 u74 74) u92 92),Z2382,Z3519⟩,⟨(R (R Z695 u46 46) u142 142),Z1541,Z2648,Z3823⟩,⟨(R Z962 u17 17),Z1808,(R (R Z2881 u64 64) u184 184),Z4035⟩⟩,⟨⟨(R u65 Z129 65),Z1182,(R u57 Z2080 57),(R (R u127 Z3258 127) u128 128)⟩,⟨(R u10 Z476 10),Z1384,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3602⟩,⟨(R Z798 u15 15),(R (R Z1578 u15 15) u63 63),(R u100 Z2683 100),Z3903⟩,⟨Z993,(R u37 Z1879 37),(R u57 Z2924 57),Z4072⟩⟩,⟨⟨Z179,Z1206,Z2218,Z3352⟩,⟨Z541,(R u85 Z1481 85),Z2541,Z3645⟩,⟨Z894,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2790,Z3936⟩,⟨(R Z1040 u92 92),(R u101 Z1937 101),(R u121 Z2940 121),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1104 85),(R u101 Z2000 101),(R u121 Z3041 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1256 u17 17),(R u101 Z2322 101),Z3488⟩,⟨(R (R Z617 u74 74) u92 92),Z1525,(R Z2615 u179 179),Z3765⟩,⟨(R Z934 u81 81),Z1765,(R u127 Z2840 127),(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1144 21),(R u100 Z2050 100),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u65 Z443 65),(R Z1339 u74 74),(R (R Z2408 u15 15) u63 63),Z3525⟩,⟨(R Z722 u74 74),Z1545,Z2654,Z3866⟩,⟨Z970,(R u100 Z1849 100),Z2888,Z4046⟩⟩,⟨⟨Z147,Z1190,(R (R Z2112 u97 97) u106 106),(R (R u127 Z3262 127) u128 128)⟩,⟨(R u10 Z480 10),(R Z1391 u92 92),Z2476,Z3609⟩,⟨Z815,Z1584,(R u100 Z2692 100),Z3914⟩,⟨Z1005,(R u101 Z1895 101),(R u57 Z2928 57),Z4125⟩⟩,⟨⟨(R u100 Z183 100),Z1217,Z2222,Z3375⟩,⟨Z548,Z1501,Z2560,Z3661⟩,⟨Z899,Z1646,Z2794,Z3944⟩,⟨(R u21 Z1050 21),Z1957,(R u121 Z2944 121),(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1109 85),Z2025,(R u57 Z3124 57)⟩,⟨(R Z376 u136 136),(R u121 Z1274 121),Z2365,Z3495⟩,⟨(R (R Z668 u69 69) u79 79),Z1530,Z2627,Z3774⟩,⟨Z943,(R (R Z1787 u33 33) u36 36),(R u127 Z2850 127),Z4018⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1157 85),(R u100 Z2055 100),Z3204⟩,⟨(R u42 (R u10 Z463 10) 42),Z1353,(R u127 Z2414 127),Z3550⟩,⟨Z790,Z1550,(R u60 Z2662 60),Z3871⟩,⟨Z980,(R u100 Z1865 100),Z2908,Z4056⟩⟩,⟨⟨(R Z163 u36 36),Z1194,Z2188,Z3319⟩,⟨Z520,(R u21 Z1452 21),(R Z2485 u128 128),Z3613⟩,⟨Z819,(R u127 Z1597 127),Z2766,Z3922⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1908 37),(R u121 Z2932 121),Z4134⟩⟩,⟨⟨(R u100 Z187 100),Z1223,(R u100 Z2267 100),Z3412⟩,⟨(R Z560 u79 79),Z1510,Z2579,Z3670⟩,⟨(R Z907 u17 17),(R Z1656 u128 128),(R Z2802 u117 117),Z3952⟩,⟨(R u85 Z1066 85),(R u37 Z1961 37),(R u121 Z2981 121),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1129,(R Z2034 u36 36),(R u121 Z3138 121)⟩,⟨Z402,(R u10 Z1294 10),Z2375,Z3503⟩,⟨(R u10 Z676 10),Z1537,Z2644,Z3816⟩,⟨Z954,(R u100 Z1798 100),Z2863,Z4027⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1167 85),(R u57 (R u42 Z2067 42) 57),(R Z3208 u128 128)⟩,⟨(R u10 Z471 10),(R (R Z1363 u28 28) u155 155),(R Z2430 u79 79),Z3560⟩,⟨Z794,Z1558,(R u100 Z2676 100),(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z988 u81 81),(R u100 Z1869 100),(R u57 Z2919 57),Z4063⟩⟩,⟨⟨Z175,Z1199,Z2209,Z3325⟩,⟨Z532,(R u21 Z1462 21),(R u57 Z2490 57),Z3639⟩,⟨(R Z824 u79 79),Z1614,Z2771,Z3930⟩,⟨(R Z1036 u92 92),(R u101 Z1933 101),(R u121 Z2936 121),Z4144⟩⟩,⟨⟨Z287,Z1227,(R u37 Z2291 37),Z3420⟩,⟨(R u10 Z576 10),Z1514,Z2591,Z3694⟩,⟨Z922,(R u42 Z1729 42),Z2812,Z3959⟩,⟨(R u21 Z1078 21),(R u37 Z1972 37),(R u57 Z3013 57),(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1085 21),(R u101 Z1995 101),(R u127 (R u121 Z3038 121) 127)⟩,⟨(R (R Z324 u5 5) u15 15),(R u57 Z1242 57),(R u101 Z2313 101),Z3471⟩,⟨(R (R Z614 u74 74) u92 92),Z1520,Z2606,Z3755⟩,⟨Z927,(R u100 Z1754 100),(R u127 Z2837 127),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R Z87 u74 74),(R u21 Z1141 21),Z2046,Z3167⟩,⟨(R u10 (R u1 Z408 1) 10),(R Z1336 u92 92),Z2383,Z3521⟩,⟨(R Z718 u74 74),Z1542,(R u60 Z2649 60),Z3824⟩,⟨Z967,Z1811,(R Z2882 u184 184),Z4041⟩⟩,⟨⟨(R u65 Z130 65),Z1187,(R u121 Z2102 121),(R (R u127 Z3259 127) u128 128)⟩,⟨(R u42 (R u10 Z477 10) 42),(R Z1388 u92 92),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3603⟩,⟨(R Z799 u15 15),(R (R Z1579 u15 15) u63 63),(R u100 Z2685 100),Z3908⟩,⟨Z995,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2925 57),Z4075⟩⟩,⟨⟨(R u100 Z180 100),Z1213,Z2219,Z3353⟩,⟨Z542,(R u85 Z1487 85),Z2547,Z3647⟩,⟨Z896,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2791,Z3938⟩,⟨(R Z1041 u92 92),(R u101 Z1938 101),(R u121 Z2941 121),(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1106 85),Z2009,Z3105⟩,⟨Z370,(R u121 Z1265 121),Z2325,Z3489⟩,⟨(R (R Z644 u5 5) u15 15),Z1526,(R Z2616 u179 179),Z3767⟩,⟨Z936,Z1782,(R u127 Z2841 127),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1145 21),Z2051,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨(R u65 Z447 65),(R (R Z1340 u74 74) u92 92),Z2409,Z3545⟩,⟨(R Z723 u74 74),Z1546,(R u60 Z2656 60),Z3867⟩,⟨Z971,(R u100 Z1851 100),Z2889,Z4048⟩⟩,⟨⟨Z149,Z1191,(R u42 (R u10 Z2126 10) 42),(R u127 Z3263 127)⟩,⟨Z512,(R Z1392 u92 92),(R Z2482 u128 128),Z3610⟩,⟨Z816,(R u127 Z1586 127),(R Z2695 u124 124),Z3916⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4126⟩⟩,⟨⟨Z184,Z1219,(R u100 Z2254 100),Z3384⟩,⟨Z554,Z1503,(R (R Z2562 u58 58) u178 178),Z3663⟩,⟨Z901,(R Z1653 u92 92),Z2795,Z3945⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1958,(R u121 Z2945 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u85 Z1111 85),Z2031,(R (R Z3129 u53 53) u63 63)⟩,⟨(R Z377 u136 136),(R u121 Z1277 121),Z2369,Z3496⟩,⟨(R (R Z670 u69 69) u79 79),Z1532,Z2639,Z3795⟩,⟨Z944,(R (R Z1788 u33 33) u36 36),(R u127 Z2852 127),Z4019⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1158 85),(R u100 Z2056 100),(R Z3205 u128 128)⟩,⟨(R u10 Z465 10),Z1355,(R u127 Z2416 127),Z3553⟩,⟨Z791,Z1552,(R u60 Z2665 60),Z3872⟩,⟨Z982,(R u100 Z1866 100),(R Z2909 u128 128),Z4057⟩⟩,⟨⟨(R Z165 u36 36),Z1195,(R (R Z2191 u44 44) u171 171),Z3321⟩,⟨Z521,(R u21 Z1456 21),(R Z2486 u128 128),Z3632⟩,⟨Z820,(R Z1600 u79 79),Z2767,Z3923⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1911 37),(R u121 Z2933 121),Z4137⟩⟩,⟨⟨(R Z272 u5 5),Z1224,(R (R Z2272 u106 106) u124 124),Z3415⟩,⟨Z565,Z1511,Z2588,Z3690⟩,⟨(R Z908 u17 17),(R (R Z1657 u92 92) u128 128),(R Z2803 u117 117),Z3953⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1969 37),(R u60 (R u57 Z3001 57) 60),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1130 21),(R u100 Z2042 100),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z403,(R u10 Z1296 10),(R Z2376 u106 106),Z3505⟩,⟨(R u10 Z677 10),Z1538,Z2645,Z3817⟩,⟨Z956,(R u100 Z1799 100),Z2869,Z4030⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1168 85),(R u57 (R u42 Z2070 42) 57),Z3209⟩,⟨(R u42 (R u10 Z472 10) 42),(R (R Z1364 u28 28) u155 155),Z2435,Z3598⟩,⟨Z795,(R Z1575 u63 63),Z2677,Z3900⟩,⟨Z989,(R u100 Z1870 100),(R u57 Z2921 57),Z4069⟩⟩,⟨⟨(R u100 Z176 100),Z1200,Z2211,Z3327⟩,⟨(R Z533 u15 15),(R u21 Z1467 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3641⟩,⟨(R Z825 u79 79),Z1620,(R Z2776 u53 53),Z3931⟩,⟨(R Z1037 u92 92),(R u101 Z1934 101),(R u121 Z2937 121),Z4146⟩⟩,⟨⟨Z288,Z1228,(R u37 Z2296 37),Z3424⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1515,Z2592,Z3696⟩,⟨Z923,(R u42 Z1732 42),Z2813,(R (R Z3963 u15 15) u79 79)⟩,⟨(R u21 Z1080 21),(R u37 Z1973 37),(R u57 Z3014 57),(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1102 u150 150),(R u101 Z1996 101),(R u121 Z3039 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R u57 Z1248 57),(R u101 Z2317 101),Z3473⟩,⟨(R (R Z615 u74 74) u92 92),Z1521,Z2610,Z3756⟩,⟨Z929,Z1757,Z2838,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨Z88,(R u21 Z1142 21),(R u100 Z2048 100),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u10 (R u1 Z414 1) 10),(R (R Z1337 u74 74) u92 92),Z2387,Z3522⟩,⟨(R Z719 u74 74),Z1543,Z2651,Z3825⟩,⟨Z968,(R Z1817 u97 97),(R (R Z2884 u64 64) u184 184),Z4042⟩⟩,⟨⟨Z139,Z1188,(R u121 Z2106 121),(R (R u127 Z3260 127) u128 128)⟩,⟨(R u42 (R u10 Z478 10) 42),(R Z1389 u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3604⟩,⟨(R Z800 u15 15),Z1580,Z2686,Z3910⟩,⟨Z996,(R u101 Z1889 101),(R u57 Z2926 57),Z4077⟩⟩,⟨⟨Z181,Z1214,Z2220,Z3357⟩,⟨Z546,Z1496,Z2551,Z3649⟩,⟨Z897,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2792,(R (R Z3940 u15 15) u79 79)⟩,⟨(R u21 Z1044 21),(R u101 Z1939 101),(R u121 Z2942 121),(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u85 Z1107 85),Z2011,(R u57 Z3111 57)⟩,⟨(R Z374 u136 136),(R u121 Z1268 121),Z2358,Z3491⟩,⟨Z651,Z1527,(R Z2618 u179 179),Z3769⟩,⟨Z941,Z1784,Z2842,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z101 1),(R Z1154 u151 151),Z2052,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u65 Z450 65),Z1341,(R u127 Z2411 127),Z3546⟩,⟨Z777,Z1547,(R u60 Z2658 60),Z3868⟩,⟨Z972,(R u100 Z1853 100),(R Z2906 u128 128),Z4050⟩⟩,⟨⟨Z155,Z1192,(R (R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58) u170 170),Z3317⟩,⟨Z515,Z1393,Z2483,Z3611⟩,⟨Z817,(R u127 Z1588 127),Z2753,Z3918⟩,⟨(R (R Z1011 u28 28) u148 148),Z1905,(R u121 Z2930 121),Z4129⟩⟩,⟨⟨(R u100 Z185 100),Z1220,Z2256,Z3385⟩,⟨Z558,Z1504,(R (R Z2563 u58 58) u178 178),Z3665⟩,⟨(R Z904 u17 17),(R (R Z1654 u92 92) u128 128),Z2796,Z3946⟩,⟨(R u85 Z1060 85),(R u37 Z1959 37),(R u121 Z2977 121),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u85 Z1112 85),(R Z2032 u36 36),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z400,(R u121 Z1280 121),Z2370,Z3500⟩,⟨Z671,Z1533,Z2641,Z3800⟩,⟨Z945,(R u100 Z1796 100),(R Z2855 u117 117),Z4025⟩⟩,⟨⟨(R Z113 u131 131),(R u85 Z1159 85),Z2057,(R Z3206 u128 128)⟩,⟨(R u42 (R u10 Z466 10) 42),Z1358,(R u127 Z2420 127),Z3557⟩,⟨Z792,Z1553,(R Z2670 u36 36),Z3895⟩,⟨(R Z983 u81 81),(R u100 Z1867 100),(R Z2910 u128 128),Z4058⟩⟩,⟨⟨(R Z167 u36 36),Z1196,(R (R Z2193 u44 44) u171 171),Z3322⟩,⟨Z522,(R u21 Z1458 21),(R Z2487 u128 128),Z3633⟩,⟨Z821,Z1606,Z2768,Z3924⟩,⟨Z1016,(R u37 Z1912 37),(R u121 Z2934 121),Z4139⟩⟩,⟨⟨Z284,Z1225,Z2276,Z3417⟩,⟨(R u10 Z566 10),Z1512,Z2589,Z3691⟩,⟨Z920,(R (R Z1658 u92 92) u128 128),(R Z2804 u117 117),Z3954⟩,⟨Z1076,(R u37 Z1970 37),(R u60 (R u57 Z3002 57) 60),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1131 21),(R u100 Z2043 100),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z404,(R u10 Z1305 10),(R Z2377 u106 106),Z3506⟩,⟨(R u10 Z683 10),Z1539,Z2646,Z3820⟩,⟨(R Z957 u17 17),(R u100 Z1800 100),Z2875,Z4032⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1170 85),(R u57 (R u42 Z2074 42) 57),(R Z3210 u128 128)⟩,⟨(R u42 (R u10 Z474 10) 42),(R (R Z1365 u28 28) u155 155),Z2444,Z3599⟩,⟨Z796,(R (R Z1576 u15 15) u63 63),(R u100 Z2679 100),Z3901⟩,⟨Z990,(R u37 Z1873 37),(R u57 Z2922 57),Z4070⟩⟩,⟨⟨(R u100 Z177 100),Z1201,Z2214,Z3328⟩,⟨(R Z534 u15 15),(R Z1470 u157 157),(R u121 Z2516 121),Z3642⟩,⟨(R Z827 u79 79),(R (R Z1627 u28 28) u160 160),(R Z2777 u53 53),Z3932⟩,⟨Z1038,(R u101 Z1935 101),(R u121 Z2938 121),Z4150⟩⟩,⟨⟨Z291,Z1230,(R (R Z2299 u46 46) u173 173),Z3427⟩,⟨Z596,Z1516,Z2593,Z3752⟩,⟨Z924,(R (R Z1735 u33 33) u36 36),(R (R Z2827 u53 53) u63 63),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u21 Z1081 21),(R u101 Z1985 101),(R u57 Z3015 57),(R u21 Z1081 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
