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
private def s2076022 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906250925) (lf 8781650092566125265038) (lf 8389615675)) (node (lf 918828891648401540) (lf 12550840499) (lf 123709890863261) (lf 3211559)) (node (lf 87971199107208) (lf 68723570745373) (lf 7047274597) (lf 138548129792016)) (node (lf 125906229502117) (lf 13691822212) (lf 1080995317645164718) (lf 131955757547606))) (node (node (lf 13221568645) (lf 4058562945784431820814) (lf 123709085556881) (lf 139105067180221)) (node (lf 188435) (lf 134153036538020) (lf 14967070935) (lf 3309885)) (node (lf 270233571774644236) (lf 103915996946589) (lf 860201) (lf 105563585773596)) (node (lf 100617059377319) (lf 5436399685) (lf 1085498367919587504) (lf 100617059377319))) (node (node (lf 11208351879) (lf 35737416605737) (lf 1761367) (lf 3187075)) (node (lf 434205) (lf 1107986125593821334) (lf 15504023779) (lf 3244383)) (node (lf 53330676293657) (lf 106115691372719) (lf 13429734148748914294828) (lf 2064508)) (node (lf 26940786647049) (lf 1794255) (lf 2056437) (lf 26940786647049))) (node (node (lf 2751668233) (lf 132503030833321) (lf 1794139) (lf 3211543)) (node (lf 100615582834823) (lf 16845856923) (lf 1892455) (lf 3252619)) (node (lf 1351717) (lf 106115691421857) (lf 1957999) (lf 105565330604086)) (node (lf 163831125229612) (lf 5436465223) (lf 16980549813) (lf 163831125229612)))) (node (node (node (lf 1204357) (lf 15906349229) (lf 62128917192783) (lf 16980599003)) (node (lf 113811198713999) (lf 12550824083) (lf 1008927827197264028) (lf 3326247)) (node (lf 972865490711134344) (lf 106115557187765) (lf 62129454243881) (lf 100065759117336)) (node (lf 1026915284316102788) (lf 5302181895) (lf 62129722499121) (lf 131956428636256))) (node (node (lf 882795696314450053) (lf 12819226791) (lf 1008921229322190992) (lf 1139548161054572732)) (node (lf 14161207443) (lf 30239992635415) (lf 53332689952801) (lf 3309887)) (node (lf 990895282853224602) (lf 9298023808194401697964) (lf 132506789388457) (lf 126454307012636)) (node (lf 127005875314855) (lf 7047094341) (lf 1085497268139327664) (lf 127005875314855))) (node (node (lf 7305658333200028598407) (lf 35737416572945) (lf 531472590289027094) (lf 3260675)) (node (lf 30238247673875) (lf 4094124083) (lf 59930162520101) (lf 3342687)) (node (lf 10625756967207516209168) (lf 12819292335) (lf 132507057823949) (lf 123156577386536)) (node (lf 468400752277356552) (lf 7315529805) (lf 2056439) (lf 468400752277356552))) (node (node (lf 92919001325703) (lf 132504104607913) (lf 549490837693284378) (lf 3277083)) (node (lf 118209782145159) (lf 35738222026781) (lf 4353927054535982596134) (lf 3342715)) (node (lf 55528088969221) (lf 106115624304800) (lf 1648379043718479918) (lf 126456051843126)) (node (lf 12483674284) (lf 7449731143) (lf 974903) (lf 12483674284)))) (node (node (node (lf 73733) (lf 3288719399) (lf 6510223377) (lf 16846119099)) (node (lf 1187857) (lf 3557187621) (lf 53332690001999) (lf 3260715)) (node (lf 1270064576834265106) (lf 139100906021045) (lf 7584161893) (lf 125354526933016)) (node (lf 56628003282983) (lf 56630687883271) (lf 508967238012370992) (lf 138553766936676))) (node (node (lf 4764803079) (lf 16040583343) (lf 745555) (lf 16040845503)) (node (lf 204819) (lf 531458844581576726) (lf 6510215200) (lf 3342663)) (node (lf 1318945) (lf 35738356211759) (lf 131957033566376) (lf 1474612)) (node (lf 127005338427527) (lf 57179973926920) (lf 1007715) (lf 127005338427527))) (node (node (lf 22541666164743) (lf 91882494649641645491191824) (lf 9076798002144061571222) (lf 3178761)) (node (lf 47832447000599) (lf 8254873627) (lf 468429893160960036) (lf 3342691)) (node (lf 123705863938201) (lf 35738356260897) (lf 132507057627309) (lf 100067638165556)) (node (lf 1044931881915957412) (lf 15906513101) (lf 2056419) (lf 1044931881915957412))) (node (node (lf 756683911430455428) (lf 8855234388183685070992) (lf 14967070875) (lf 3293473)) (node (lf 2214797335) (lf 35738221977645) (lf 131407143297191) (lf 98965710602256)) (node (lf 10773348927599370608644) (lf 1613893) (lf 132507192058031) (lf 123158187999296)) (node (lf 3288702989) (lf 16040730831) (lf 2023655) (lf 3288702989)))) (node (node (node (lf 565253) (lf 3154436111) (lf 132506252353743) (lf 68727664902204)) (node (lf 7674638256168252850316) (lf 1098981675319574692) (lf 15101321435) (lf 3277107)) (node (lf 119859250954395) (lf 139101174472885) (lf 7047258153) (lf 1277980)) (node (lf 56628540203047) (lf 127008023044231) (lf 132507192074449) (lf 56628540203047))) (node (node (lf 9597689991) (lf 26941189333009) (lf 14698569875) (lf 137454927200446)) (node (lf 237593) (lf 105015642742935) (lf 1013431976446263456) (lf 3293515)) (node (lf 53328528777233) (lf 1432179870104207406) (lf 62129722662957) (lf 1835104)) (node (lf 1035927981531652230) (lf 745551) (lf 811059) (lf 1035927981531652230))) (node (node (lf 1677795333) (lf 106114751783057) (lf 123709622509721) (lf 3178773)) (node (lf 10256777027746147745798) (lf 16845873339) (lf 8707908163813707907236) (lf 3342701)) (node (lf 106113677861009) (lf 35738289143856) (lf 139104127393965) (lf 125356405981236)) (node (lf 1044931881915941000) (lf 13758931085) (lf 1859763) (lf 1044931881915941000))) (node (node (lf 95118293082253) (lf 3959873587) (lf 139103322218715) (lf 3227941)) (node (lf 17593863946248) (lf 68723839311917) (lf 9076870068535266164902) (lf 123154966773776)) (node (lf 99517145063557) (lf 565253) (lf 16040911055) (lf 138551351017536)) (node (lf 7315234853) (lf 13893165199) (lf 16577781943) (lf 7315234853))))) (node (node (node (node (lf 155655) (lf 12684992677) (lf 1712209) (lf 8255135803)) (node (lf 918828892453707908) (lf 12148170899) (lf 139103322218653) (lf 3227943)) (node (lf 972865490711134344) (lf 95507501207548606221221916) (lf 7047274597) (lf 85772107743256)) (node (lf 125905692565637) (lf 1630279) (lf 1974385) (lf 138552827412566))) (node (node (lf 11074117765) (lf 11879702695) (lf 132505178579089) (lf 139104127525053)) (node (lf 417811) (lf 1499191) (lf 14967038159) (lf 3162431)) (node (lf 103914654638235) (lf 139100905971885) (lf 132506789404901) (lf 117658213859356)) (node (lf 96218610196615) (lf 7047012421) (lf 8892402629997261095088) (lf 96218610196615))) (node (node (lf 11208417415) (lf 26941055115281) (lf 52232641372183) (lf 3195139)) (node (lf 434181) (lf 1107989974220062870) (lf 15436906723) (lf 3277151)) (node (lf 53330676293649) (lf 12953575607) (lf 13429788193594314162220) (lf 100066832859176)) (node (lf 468400752277372964) (lf 14631420108) (lf 2007267) (lf 468400752277372964))) (node (node (lf 79790579942186610048679940) (lf 106114751766673) (lf 8255168603) (lf 3277079)) (node (lf 118207768879239) (lf 9224227824150620029082) (lf 56631493189671) (lf 3187075)) (node (lf 29140078370853) (lf 106115557105825) (lf 62129856897103) (lf 117659958689846)) (node (lf 1433773) (lf 6376005711) (lf 16443547829) (lf 1433773)))) (node (node (node (lf 1204359) (lf 15906218125) (lf 6510223437) (lf 16980598971)) (node (lf 95667176464518) (lf 837769598330101906) (lf 1135028616763637916) (lf 3162411)) (node (lf 118757994471560) (lf 106115557187741) (lf 860263) (lf 105563317338136)) (node (lf 1368103) (lf 6912925767) (lf 508967238281003088) (lf 138553498501216))) (node (node (lf 1105927) (lf 11745419407) (lf 1080978823360118928) (lf 1139548160517701820)) (node (lf 12013756563) (lf 34638307581975) (lf 6510329936) (lf 3326271)) (node (lf 8117414157133615939724) (lf 9298023808194401632412) (lf 131957033582820) (lf 131951865233436)) (node (lf 127004935774343) (lf 5436383241) (lf 1007735) (lf 127004935774343))) (node (node (lf 1122313) (lf 62126769446953) (lf 122609976533143) (lf 3293443)) (node (lf 47830433718291) (lf 8254890043) (lf 59930162274341) (lf 3162467)) (node (lf 10625756967207516176400) (lf 864796144299327662) (lf 132507057823917) (lf 125355600674856)) (node (lf 128104447402149) (lf 7315497029) (lf 2023651) (lf 128104447402149))) (node (node (lf 84122371432581) (lf 132503030800529) (lf 14967087323) (lf 3178785)) (node (lf 819738705199775878) (lf 68723839311931) (lf 4353900032388126785574) (lf 83572547584016)) (node (lf 55528894341157) (lf 869299194305052832) (lf 1648378493358686254) (lf 131953610063926)) (node (lf 1417261) (lf 7449862223) (lf 7986798679) (lf 1417261)))) (node (node (node (lf 2483101701) (lf 4228259887) (lf 7583965201) (lf 2072701)) (node (lf 2951695233922430500872) (lf 4094074917) (lf 1576312652513886286) (lf 3309867)) (node (lf 120407060603027) (lf 139100906021021) (lf 62129454227497) (lf 126454038577176)) (node (lf 30239321546759) (lf 12027736550504854511622) (lf 508966138500743216) (lf 131956831289446))) (node (node (lf 2617434119) (lf 16040452239) (lf 679955) (lf 137455464202462)) (node (lf 237587) (lf 531454995955236886) (lf 1013431976714764496) (lf 3162443)) (node (lf 35736342732825) (lf 11732417495893935570990) (lf 1941613) (lf 1490998)) (node (lf 127005875298439) (lf 57179973910536) (lf 1007699) (lf 127005875298439))) (node (node (lf 1677795335) (lf 106114751783081) (lf 9076770979996205891734) (lf 3211529)) (node (lf 47832446984211) (lf 4501284810151336230938) (lf 486445941139210276) (lf 3178861)) (node (lf 106113677893777) (lf 35738356162593) (lf 139104127590605) (lf 105565196386356)) (node (lf 8560081976655523119240) (lf 14027432077) (lf 2056403) (lf 8560081976655523119240))) (node (node (lf 756688309476966532) (lf 1466419) (lf 14698569883) (lf 3326241)) (node (lf 1677910025) (lf 35738221977629) (lf 9076870068535266394310) (lf 100065222246416)) (node (lf 99517413531813) (lf 630853) (lf 16175194319) (lf 125357211287616)) (node (lf 7315267629) (lf 14027448463) (lf 2023639) (lf 7315267629)))) (node (node (node (lf 4630814725) (lf 7449468967) (lf 123709085573265) (lf 8389607484)) (node (lf 7674638256168252850312) (lf 134153036538034) (lf 123710025162959) (lf 3178813)) (node (lf 119859250946194) (lf 106115557073053) (lf 925801) (lf 92369446043676)) (node (lf 56628540137479) (lf 117661570228358) (lf 132507057856721) (lf 56628540137479))) (node (node (lf 10134560903) (lf 62125695688745) (lf 119861130453138) (lf 135255903944894)) (node (lf 204805) (lf 855784546461073558) (lf 1859683) (lf 3342667)) (node (lf 53330676293661) (lf 1432179320012849198) (lf 68727060930637) (lf 1867876)) (node (lf 1384489) (lf 181425459019852) (lf 679987) (lf 1384489))) (node (node (lf 2751537157) (lf 132504104607919) (lf 15034163414) (lf 3227925)) (node (lf 10256777044238822162438) (lf 12819325107) (lf 9003056068993060733092) (lf 3211631)) (node (lf 123705863905425) (lf 35738289143840) (lf 1080994217999302828) (lf 126455917625396)) (node (lf 385069) (lf 15906611405) (lf 1728691) (lf 385069))) (node (node (lf 112710479126669) (lf 3691405331) (lf 123709890977949) (lf 3260709)) (node (lf 88520954929289) (lf 68723839311901) (lf 9076870067985174806694) (lf 125353990062096)) (node (lf 125906229469349) (lf 6778626117) (lf 16040911023) (lf 123159664394326)) (node (lf 7315365933) (lf 16040845519) (lf 16577650871) (lf 7315365933))))) (node (node (node (node (lf 141838207991812) (lf 11611185293) (lf 6510223439) (lf 1702428837122097210)) (node (lf 1216014783430647814) (lf 12550856883) (lf 139103053652125) (lf 3260711)) (node (lf 118757994471574) (lf 95509714830349899919622172) (lf 57731273498665) (lf 1245208)) (node (lf 125906229436549) (lf 5839118407) (lf 62129856946225) (lf 125359358771296))) (node (node (lf 13221601413) (lf 12819243183) (lf 132506252353681) (lf 1139548161054703836)) (node (lf 679955) (lf 34638307680295) (lf 1008928926708973774) (lf 3211583)) (node (lf 846764701413228684) (lf 139100905971869) (lf 128108608659625) (lf 123155772080156)) (node (lf 127005338443943) (lf 4765294601) (lf 1085498367919390896) (lf 127005338443943))) (node (node (lf 13355901063) (lf 62125695672361) (lf 531476438915366982) (lf 3227907)) (node (lf 10182836931263069306884) (lf 9076653868811560468630) (lf 1876069) (lf 3293535)) (node (lf 10625612834976674545680) (lf 12953575599) (lf 13429788191944442740780) (lf 105564391079976)) (node (lf 468396903785332744) (lf 1679437) (lf 2007251) (lf 468396903785332744))) (node (node (lf 84122371432583) (lf 132504104607917) (lf 6376087579) (lf 3326231)) (node (lf 118209782161559) (lf 1548349) (lf 61029808136231) (lf 3219847)) (node (lf 55528357437477) (lf 869299194305052832) (lf 62129856897071) (lf 123157516910646)) (node (lf 1532077) (lf 7449747535) (lf 974951) (lf 1532077)))) (node (node (node (lf 9798992004) (lf 8707709976289488437388) (lf 62128917192781) (lf 2056411)) (node (lf 113261375783055) (lf 1482805) (lf 1826911) (lf 3195179)) (node (lf 1269787) (lf 139101174472891) (lf 7047274537) (lf 117657945423896)) (node (lf 30239724216359) (lf 5839052807) (lf 508967238281003056) (lf 126459138850916))) (node (node (lf 1543577607) (lf 16040452263) (lf 1728595) (lf 9335178535360133824700)) (node (lf 14161240211) (lf 279253416822489110) (lf 6510329888) (lf 3350935)) (node (lf 990895282651873420) (lf 1564735) (lf 128108541542568) (lf 138548935098396)) (node (lf 100617059360903) (lf 57179973926980) (lf 974931) (lf 100617059360903))) (node (node (lf 22541129293831) (lf 62125695639569) (lf 9076798002144061571270) (lf 3326211)) (node (lf 30238247673863) (lf 4228341787) (lf 486445941139456068) (lf 3228003)) (node (lf 88521223381137) (lf 1581121) (lf 139104396091597) (lf 126455112319016)) (node (lf 128104447385737) (lf 14027432133) (lf 2023635) (lf 128104447385737))) (node (node (lf 92919001325701) (lf 132504104607889) (lf 14832853147) (lf 3211553)) (node (lf 963870385950048390) (lf 68723570860085) (lf 4353927054535982366758) (lf 85771570872336)) (node (lf 10773132750418941878276) (lf 106115624206496) (lf 16175194343) (lf 138550679928886)) (node (lf 3288703013) (lf 14027448519) (lf 7986798647) (lf 3288703013)))) (node (node (node (lf 4630585349) (lf 7449485359) (lf 62128917192721) (lf 68727732019261)) (node (lf 6493974569610265067656) (lf 32988906012708) (lf 1576312102422495310) (lf 3326251)) (node (lf 120409073885339) (lf 106115557138605) (lf 860261) (lf 131951596797976)) (node (lf 56628540153895) (lf 127008023109831) (lf 132507192107217) (lf 138553901154406))) (node (node (lf 4764917767) (lf 1450033) (lf 14698602707) (lf 137455464202430)) (node (lf 434195) (lf 531458844581478422) (lf 1013431976714764448) (lf 3195211)) (node (lf 53328528777241) (lf 1432179870104240182) (lf 68727060930661) (lf 1572928)) (node (lf 819750800968704134) (lf 647245) (lf 1007667) (lf 819750800968704134))) (node (node (lf 2751537159) (lf 97318524493969) (lf 9076798002144061472918) (lf 3211535)) (node (lf 47832446984199) (lf 12819341499) (lf 9003074085041039229124) (lf 3244397)) (node (lf 123705863938193) (lf 35738221944865) (lf 139104127590573) (lf 117659824472116)) (node (lf 1044928033423917192) (lf 14832738501) (lf 2056371) (lf 1044928033423917192))) (node (node (lf 86321394720901) (lf 3691421747) (lf 16846119067) (lf 3178789)) (node (lf 18143619768329) (lf 68723839311925) (lf 9076870068535266394278) (lf 105562780467216)) (node (lf 95119098552453) (lf 6778626117) (lf 16175194287) (lf 126456722931776)) (node (lf 4094009381) (lf 14966972615) (lf 2023607) (lf 4094009381)))) (node (node (node (lf 9463472261) (lf 4228243471) (lf 132505178595473) (lf 68727664902204)) (node (lf 7674638256168252833928) (lf 134152566751396) (lf 15101321431) (lf 3244349)) (node (lf 1286173) (lf 139101174472877) (lf 7584161833) (lf 98966515908636)) (node (lf 10847144907794660253702) (lf 126457663250566) (lf 132507057660081) (lf 10847144907794660253702))) (node (node (lf 11208302727) (lf 62126769446959) (lf 680005) (lf 1126035162746568894)) (node (lf 434201) (lf 1107989974220161190) (lf 6913040483) (lf 3211601)) (node (lf 35736342700049) (lf 106115691405495) (lf 68727060930605) (lf 1884262)) (node (lf 26940786663461) (lf 1695949) (lf 549504032302579762) (lf 26940786663461))) (node (node (lf 1677860873) (lf 106114751766697) (lf 14564376728) (lf 3277077)) (node (lf 100615582834835) (lf 12819325083) (lf 9003074083391570215076) (lf 3285391)) (node (lf 123708011454617) (lf 35738289045536) (lf 1135039063399170220) (lf 131953475846196)) (node (lf 483373) (lf 15906480269) (lf 9224480056518695862450) (lf 483373))) (node (node (lf 112710479093893) (lf 11289668611578937106450) (lf 139103053766813) (lf 3309861)) (node (lf 119307817394327) (lf 68723570810925) (lf 1908841) (lf 126453501706256)) (node (lf 125905424130181) (lf 6778560517) (lf 131407143362735) (lf 125358687682646)) (node (lf 11879686309) (lf 14966972559) (lf 2056315) (lf 11879686309))))) (node (node (node (node (lf 1106053) (lf 15906218149) (lf 7583965263) (lf 2072827)) (node (lf 113809185431687) (lf 12282388627) (lf 1135030266232520908) (lf 3309863)) (node (lf 118757524684936) (lf 95509714816837451367415836) (lf 7584161895) (lf 98966247473176)) (node (lf 810742502202318980) (lf 6912860231) (lf 62129856716849) (lf 126458870415456))) (node (node (lf 13221798021) (lf 16040468655) (lf 1080987069898670284) (lf 1139548161054703804)) (node (lf 10403111059) (lf 34638307680279) (lf 1843297) (lf 3277119)) (node (lf 990879889489084556) (lf 139100905906333) (lf 132506789404841) (lf 125354795368476)) (node (lf 100616656707719) (lf 5436399625) (lf 1085498367650955440) (lf 100616656707719))) (node (node (lf 13356032135) (lf 62126769446957) (lf 531476438915366934) (lf 3252619)) (node (lf 1237015) (lf 4228358203) (lf 59930162520133) (lf 3318163)) (node (lf 10625756950164750401552) (lf 12819325111) (lf 139104396091621) (lf 117659019165736)) (node (lf 468400752277372936) (lf 5436448837) (lf 2007219) (lf 468400752277372936))) (node (node (lf 92918464454791) (lf 132503030833297) (lf 8255135771) (lf 3244315)) (node (lf 118209782145171) (lf 35738222026805) (lf 4353927054535982596166) (lf 3309947)) (node (lf 55528894308389) (lf 106115624304816) (lf 1648379043718676558) (lf 125356540198966)) (node (lf 1532079) (lf 6375989319) (lf 974935) (lf 1532079)))) (node (node (node (lf 1089541) (lf 1433647) (lf 7584096337) (lf 2056379)) (node (lf 113261375774854) (lf 4094074931) (lf 53332690034775) (lf 3244331)) (node (lf 1270064574820999186) (lf 103916399665309) (lf 7584161893) (lf 123155503644696)) (node (lf 25841275035655) (lf 6912794631) (lf 4169459615997977296944) (lf 131956697071716))) (node (node (lf 2617319431) (lf 12819226767) (lf 712787) (lf 1139544861982818492)) (node (lf 945853788618670227) (lf 531458844581576742) (lf 53332622835744) (lf 3211591)) (node (lf 990895282853224588) (lf 35738356244535) (lf 131957033582760) (lf 1376296)) (node (lf 127005875364007) (lf 57179302821896) (lf 974899) (lf 127005875364007))) (node (node (lf 1140924423) (lf 62126769446929) (lf 8191327264458147414166) (lf 3350935)) (node (lf 47830433718279) (lf 8254906427) (lf 486445941139456036) (lf 3309923)) (node (lf 106113677893785) (lf 35738356260913) (lf 139104396091565) (lf 131952670539816)) (node (lf 792726454291169416) (lf 14832771277) (lf 2023603) (lf 792726454291169416))) (node (node (lf 92919001391241) (lf 8855301943827497320616) (lf 14967070931) (lf 3244321)) (node (lf 1253401) (lf 68723570860061) (lf 128108608413863) (lf 1179664)) (node (lf 10773348923201055662084) (lf 106115489988768) (lf 132507192058063) (lf 117660629778496)) (node (lf 4094042157) (lf 14966989007) (lf 7986667575) (lf 4094042157)))) (node (node (node (lf 303109) (lf 4228243495) (lf 101553901350691461298487312) (lf 8389607532)) (node (lf 7674566190327676371080) (lf 103366241173668) (lf 123710025195735) (lf 3178801)) (node (lf 102265051635858) (lf 106115557138589) (lf 7047258153) (lf 138548666662936)) (node (lf 56627600613383) (lf 127007486173319) (lf 132507192107185) (lf 138554572243056))) (node (node (lf 4765048839) (lf 35737416622121) (lf 14430134419) (lf 137455464071358)) (node (lf 3557007385) (lf 100617327796375) (lf 1013431976714698912) (lf 3244363)) (node (lf 35736342732817) (lf 1432179870104240174) (lf 62129722662989) (lf 1753174)) (node (lf 1035923583082487942) (lf 745549) (lf 811091) (lf 1035923583082487942))) (node (node (lf 22541666164741) (lf 132503030849705) (lf 9076798001593970114710) (lf 3244303)) (node (lf 10256632912558071889926) (lf 12685107355) (lf 9003074085041039229092) (lf 3309933)) (node (lf 123708011454621) (lf 292768064666468384) (lf 130307497500845) (lf 123157382692916)) (node (lf 1044931881915957384) (lf 15906480325) (lf 1859795) (lf 1044931881915957384))) (node (node (lf 95117487743109) (lf 3959857203) (lf 9224371956933029675162) (lf 3195173)) (node (lf 2214797321) (lf 35738221912093) (lf 9076843046387410583718) (lf 117657408552976)) (node (lf 125905692598437) (lf 827461) (lf 132507191861423) (lf 131954281152576)) (node (lf 3020201997) (lf 16040714439) (lf 16577781975) (lf 3020201997)))) (node (node (node (lf 11074084997) (lf 7449600047) (lf 132506252353741) (lf 8389492796)) (node (lf 1204243) (lf 1098981675319574692) (lf 15101321423) (lf 3277117)) (node (lf 4093911069) (lf 139101174472861) (lf 7584161833) (lf 100066027552796)) (node (lf 10847144912193109417990) (lf 126458200121478) (lf 1085498367919587536) (lf 10847144912193109417990))) (node (node (lf 13355786375) (lf 62125695688721) (lf 671812) (lf 3162371)) (node (lf 237573) (lf 1107989974220161174) (lf 194620404039779) (lf 3211615)) (node (lf 53328528744465) (lf 12953575611) (lf 68726792429645) (lf 1966192)) (node (lf 22542605918217) (lf 1794253) (lf 2023669) (lf 22542605918217))) (node (node (lf 2751602697) (lf 97318390276241) (lf 15034163352) (lf 3326229)) (node (lf 118207768879251) (lf 12550824091) (lf 9003074085041038983332) (lf 3342703)) (node (lf 864779649611399312) (lf 35738154827808) (lf 1135037413527748780) (lf 138550545711156)) (node (lf 483375) (lf 1695823) (lf 16980549861) (lf 483375))) (node (node (lf 112711552966797) (lf 12282405043) (lf 139103322218701) (lf 3326245)) (node (lf 119307817394313) (lf 68723570810909) (lf 62129454243941) (lf 131951059927056)) (node (lf 99517413499013) (lf 125907840311429) (lf 16040714415) (lf 126458199326806)) (node (lf 12685025453) (lf 16040714383) (lf 8389615707) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaee15d85cf0585 0xa5e14b85c70541 0xafa161c17f0642 0x5e414b479984fe) (w 0x111e21784468f37 0x1e7610182050249 0x1e7e30b85b3087d 0xcfe19f834503d1)) (q (w 0x18ae31785c10c55 0x1132317c3170535 0xb123d0c5f30946 0x7a41a48635045a) (w 0x1e8e3158313064e 0x136626c85c309bd 0x137e2e785d909e9 0x1e962e685d30c65))) (q (q (w 0x49c09782d70235 0x1ea613a82b08f4f 0x11423d5c6070c49 0x173422a47ad8be6) (w 0x1b74342444f889e 0x1d7c2a3875888ab 0x12f427346858eba 0x1ec630386288f5f)) (q (w 0x1ce23d9c6e50d69 0x17843d847b582ba 0x16423dcc3190f6f 0x16dc26845078a0e) (w 0x119c16881108f77 0xb4630386268223 0x1c62233c5010f09 0x5cc0f447bd829e)))) (q (q (q (w 0x1f062e7829a8f7f 0x7a23e1c66101b1 0x86415747c584ba 0x151c3154219843a) (w 0x171c2ea8626843b 0x1a4c36386b88f8f 0xb023e4c1e10776 0xa0c14d47cb834e)) (q (w 0x1f3e13483668f9b 0x16823e8c173052d 0xafa3e9c5470aea 0xc6431447d5865a) (w 0x193c34a47d78bc2 0x17d415f469583c2 0x5cc19f83668fb3 0x16e426847db8632))) (q (q (w 0xc942f086288fbb 0x1f86196835c8fbf 0x7a2332c64f0cc9 0x153431547e383fa) (w 0xa6a3f3c4850fcb 0xd1c0f447e9864a 0x1fb629a87108fd7 0x1fbe3ab815d0ea5)) (q (w 0x1fc60a8814f0ee1 0xb023f9c1510e71 0x11da3fac5cd0bb6 0x17d416047f78c12) (w 0x1a4e34981e08ff3 0x18923fdc4830fbd 0x11da3d1c7a30b8e 0x32089c4390226))))) (q (q (q (q (w 0x1cdc21cc0e301be 0x1ffe2fd82c08ffb 0x1fa613f85e10fd1 0x20060a7831f06dd) (w 0xd92401c5350c3d 0xd7a402c2290446 0x18442ee4807849e 0x202630386328c23)) (q (w 0x1912405c05f0dd5 0x14347880d8dc2 0x136c103855c901f 0xc8c0f4481189aa) (w 0x203435b48138622 0xa52406c3bb000a 0x154c26b481584ea 0xa2430585dc902f))) (q (q (w 0x206613a82ae8513 0x206e189832703d1 0x1332326c64f0c99 0x1772327c43f0b6e) (w 0xdc426a481d850a 0x59c0e1481f887e 0x208e30485dc9043 0x1dca412c33d06d1)) (q (w 0x17bc222482786ee 0x1d9c29a876a9053 0x20a621788289057 0xf0a416c40f0961) (w 0x169c2d083ed0aa2 0x169c100859e905f 0x20ce2cf855f1063 0xd7a41ac60f03d1)))) (q (q (q (w 0x14f430c483785ea 0x20ee1bb843e9073 0x12c241ec0b90e39 0x14cc30b483f8806) (w 0x191c32280049083 0x8a411183668c8b 0x169c1e8855e8c8f 0xb9430d48438b42)) (q (w 0x184621a8610908b 0x1d9a423c3770eb1 0xf2c30b484986ee 0x213613f82989097) (w 0xec2427c1a503d1 0x184428c40f0a3e 0x203e40781e090a7 0x78242ac1811099))) (q (q (w 0x16e4157468f8d1e 0x21662d884cc90af 0x7a235bc6b70775 0xc3c0f4485b8612) (w 0x16cc30d485d8642 0xeb2430c43f10bf 0x135a431c3770a22 0x80c14d48658aae)) (q (w 0x20f605e883c8407 0x4ba055c0ab0515 0x155426b428b80ea 0x50409a872090cf) (w 0x190431f800490d3 0x17bc06884488c7f 0x21ae24684ac8c83 0x3e2436c371087d)))))) (q (q (q (q (q (w 0x181c31a486f819a 0xad42d782ac90e3 0xad613a82b2855b 0x1d122d7c0790131) (w 0x109a439c7610352 0x53404a809b00f6 0x14f417e861890eb 0xeec3d986be90ef)) (q (w 0x9241af4495892a 0xbfe17f87208f67 0xd7a42dc31510b5 0x168243cc2fb0266) (w 0x23a43dc5a707a2 0x147c0e3487d8456 0x1840e3487f80c2 0x220e05c871e9103))) (q (q (w 0xda41b78263067d 0x104c1d84885862e 0x22262bd81e8910f 0xda411381ff04e1) (w 0x126c226488b86da 0x39c21b8452911b 0x7f414b488f8bf6 0x127431b41fd86de)) (q (w 0x224e2fd83431123 0x2256185831b03d1 0xb0244bc15706dd 0xa5a44cc045008e) (w 0x16dc275489b82c2 0x227e26084f4913b 0x2252450c25b06d9 0x228e1b6836f0682)))) (q (q (q (w 0x96c0f488951049 0x6da412c8a304ca 0xaf415f822301c2 0x229e1c184fa914b) (w 0x104c1d948a98ac2 0x22b6111836c9157 0xcf41a0826503d1 0x1122457c36906de)) (q (w 0xcf40f4489d913a 0x17d41a182bc9163 0x22d600f82969167 0x1e6245bc4f10c79) (w 0x151c31348b98bea 0x22f622c81089177 0x1f8a45fc38b0891 0xfc27b47e3844a))) (q (q (w 0xa8414087e29183 0x111a150c36f0536 0xc5419f44478bce 0x231627d852e9187) (w 0x17c427d85d10c69 0x170c2ec8298918f 0x170c2ec829c9193 0x233611386349197)) (q (w 0x20a467c33f06da 0x1934002408387ba 0x234602f83b28c9b 0x164a469c25b10b5) (w 0x22b415e48d58826 0x6cc16048ad8682 0xdb41a0885a91af 0xd243f548d986de))))) (q (q (q (q (w 0x178c0c2829c8fd7 0x237611682bc91b7 0x17d430383490c6a 0x1e6411482c091bf) (w 0x12f427448e184fe 0x23962fc879891c7 0x1eb2101c2030539 0x1c07647ad893a)) (q (w 0xb9444d40ed8012 0x239e2b0863c9137 0x23a612582490dfd 0x1e62475c2d90bb9) (w 0x22e2476c5f50fd6 0x237c40948b98686 0x20d431a48df84fe 0x1c04126879691df))) (q (q (w 0xf4020809491e3 0x23d62fa887091e7 0x23de18e830d03d1 0x13ca47cc5d50c69) (w 0x9343bb48fb8982 0xbec3d946f58dea 0x1ece3a087190dde 0x23f63b682fb0e3d)) (q (w 0x18ec31b85751069 0x236446988ae91ff 0xc54132836e915f 0x23662e884dc91a7) (w 0xa8618c82a106d1 0x18e631c85c90c75 0x62231dc3770f21 0x21f2011c023040a)))) (q (q (q (w 0xb7c055487d8082 0xb7e2ef88168157 0x1e8a40bc5df10cd 0x17ac45f47a38c0e) (w 0x192e32580048bd7 0x12321c6430009 0x1a2c0f040058c92 0x1a2e34681e08c93)) (q (w 0x9f20f0c69103c1 0x1acc1dd427d8d32 0x1a4635a83ba8d1b 0xeea34cc6b90775) (w 0x1b3425f43bb8d76 0x1ad636884be8d67 0x12fa35cc6cf097d 0x1ba430244bf8d96))) (q (q (w 0x181637386048d77 0x1922351c6e30d45 0x1b8c34646498dc6 0x12fe37184be8d1b) (w 0x190a33bc6e50ced 0x1b9434546438dca 0x1a4637286908d17 0x19e232dc6e10cb5)) (q (w 0x1b8434146798dc2 0x1ace37086b28d07 0x1233dc6dd0cf5 0x1b740f040058dba) (w 0x19c6363867083c3 0x192a362c6c70d89 0x1b1c34c464b8d8e 0x1aae35686aa8d33))))))) (q (q (q (q (q (q (w 0x1a2233fc6ad0cfd 0x1ab432f46898d5a 0x19ce35686728cbf 0x32356c5f50f45) (w 0x1372363c0e101ba 0xa52365c61f0a66 0x1cb2366c1670fba 0x13da367c2f305ea)) (q (w 0x1b760d486d18bf2 0x135c140854b0655 0x178c4658297053a 0x167a195c52902f6) (w 0xf0a370c549083e 0xa72371c499093e 0x1f62372c17b0506 0x14d446a46e78fd6))) (q (q (w 0x8c41a546e9849e 0x1e8e30388090c6e 0xa723eec24f06b9 0x219e2f0827f02f2) (w 0x1d9a45fc5150e75 0x106425949018a2a 0x146c46a4903893e 0x24160b3829491ab)) (q (w 0x22c2483c34506d9 0xdbc1b4825904c6 0x242613982b09163 0x252485c1411059) (w 0x4ba486c225045e 0x185a487c2970046 0x2032488c4cf0b62 0xeca489c4330862)))) (q (q (q (w 0x10342584915881e 0xa5c0b084d0922f 0x156a48cc43f0b6e 0x115a48dc3db040e) (w 0x65c407491d891a 0x181c31b41918322 0x14cc2b0858c923f 0xa82490c2d110e2)) (q (w 0x9640f442a18bc2 0x10341dd492384c6 0x174c22949258812 0x24a60ca88e2924f) (w 0x24ae002866301b5 0x1a2e34586a50675 0x3e4496c2ab038d 0x24862f98920925f))) (q (q (w 0xd7a498c279101d 0x2c440749338496 0x71c0b281690326 0x54c38f49358392) (w 0x11a249bc0b90de6 0x24d449282cd059e 0x64c0c689130c9a 0x3dc0e380bb0162)) (q (w 0xb362548409081a 0xa7a49cc0f10561 0x1512484c0f11212 0x193249dc6990dae) (w 0x3e405d80b1019a 0x15c028864c819b 0xac249ec0b1019a 0x326064893f84f6))))) (q (q (q (q (w 0x247a4a0c13106d1 0x12b424689438be6 0x25061968940928b 0x77e19a81df0671) (w 0xcd619689411289 0x242219cc5e11241 0x178407b81c902c2 0x1cca484c5e9105a)) (q (w 0x242419c89218686 0x21ac31c4335866a 0x164c484832d059a 0xb44299858d0ac2) (w 0x21343b142cd8bc2 0xf6c2ad8207059a 0x1df430382d10c52 0x14742f08583066a))) (q (q (w 0xcd61ed855a859b 0x1cd219cc11b0249 0x250641689098282 0x25024a3c161053d) (w 0x182c31442cd859a 0xc1c0f0869e9283 0xbde17b835e860f 0x18a234fc19509d5)) (q (w 0x2e4390494987b6 0x21a4172835f1297 0xb361668319064a 0xaca4a6c3770765) (w 0x64c498494f8326 0x32415682b10176 0xcb41b587349263 0x92c11a80f11262)))) (q (q (q (w 0x17a409882450476 0x254e09a871892a3 0x254438c87e90e65 0x21a24a8c2cd026a) (w 0x21a64a88319064a 0x8d44a8c92106d5 0x1bba4aac24b0e6a 0x31c45c495782a6)) (q (w 0x256e13f829a92b3 0x24de2f0824d126e 0x255449b824b0e69 0x25562bc83c2926f) (w 0x24a431984850e7a 0x123430385f30f62 0x1184256873b0e32 0x24f42f489250172))) (q (q (w 0x14742f084b10b0e 0x1cdc43482cd126e 0xc64192894a8b0f 0xb36166824b0b0e) (w 0xc0a2c3c5350999 0x21a6324869b8d36 0x24de30f86170596 0x24924a8c13112a1)) (q (w 0x12c42ff82cb0d2a 0x14d44aec61f0c2e 0xd924afc76d0ece 0x14d448849618686) (w 0x23c40a9872c92c7 0x12c42c4861691e3 0x191434788f10c02 0x15c02880b90162)))))) (q (q (q (q (q (w 0x91411d858301f2 0x8ec122895f12b2 0x9144a8895f12c2 0x15e16682350476) (w 0xc5c478c0b90e59 0x12c42c4861e92a3 0xc5c4a982e512a2 0xaca02bc2cd00ae)) (q (w 0x6f430b85b501e2 0x19124a8c9630a6a 0x1a3c0c980bb0162 0x25662da86010566) (w 0x256430d82c710d1 0x254439d49319262 0x24924a8c5e90e82 0x12c42c486170bfe))) (q (q (w 0x15c4a8893d0e82 0x21a202bc2cd0a3a 0x185c4ae82cb026a 0x1de43b985350c3e) (w 0x92c11d824500ae 0x1a6a02bc2cd051a 0x10342ff82cb0d1a 0x164c30f86170812)) (q (w 0x10264b1853502ca 0xcdc206c1e10d4d 0x1cea434c2c70d37 0xa343a080b90812) (w 0xd3428e8057059a 0x5042048772927b 0x87c4ae4951826a 0x10240b2858d06ba)))) (q (q (q (w 0x2e439d89630a6a 0x24f4146874112a2 0x15e28e82cd00ae 0x186a166c32d06d5) (w 0xbbe17784098c02 0x5c449ec64b0cf9 0x25662f9863c92a3 0x24e24aec53305a1)) (q (w 0x153c16849398b6a 0x153c19f894292bf 0x178439f896185a2 0x25962a7833e92c7) (w 0x193a4b3c0b90e31 0x17844ae896986ee 0x1d040a087350632 0x1a34369854292bb))) (q (q (w 0x25b60f983c912d7 0x25b44b7c4311075 0x25a425884ad07c6 0x1a5a4aec05712ba) (w 0x150a128c2510c92 0x15b4404454383e6 0x25864b0876a8d2f 0x23fa4b6c22d1025)) (q (w 0x25c61a18367062a 0x25ce07480e70019 0x25d6490831706c9 0x50409889530e6a) (w 0x84c10882ac92a7 0x7cc078893112ef 0x24e410989369263 0x24c430f861703de))))) (q (q (q (q (w 0x8d414689530bd2 0xaba498c141026a 0x7bc30f49398426 0xf8c4b7849492f3) (w 0xdec327497b8962 0x25ee4bd897d8a7e 0x185a4bfc2eb0811 0x216629f83c710b2)) (q (w 0x25ee4ae893112f5 0x25744bd89310959 0x257601a84ea9263 0x139a4bdc56d0f29) (w 0x1cb24c0c3e707d6 0x256a4c1c319062e 0x25724c2c5e10632 0xcb4157495d8066))) (q (q (w 0x26261678336930f 0x13324c5c56d0b4d 0xc644b1498d897a 0xf6c25183c292c7) (w 0xb444b0898f88d6 0x1d842f083190f62 0x17ec15e49618eda 0x1754314499184fe)) (q (w 0x1a5436c4993853e 0x264a2a1c543132b 0x15b431c49938bc2 0x179425e895c932f) (w 0x266e03083b09333 0x21ba4cec0270019 0x24c439d499f80a2 0x268600b81c49263)))) (q (q (q (w 0x238a4bcc1f312f1 0x17ec3cc48e38bca 0x260c3d887409347 0x26963a085e1026a) (w 0x269e1e383c90c9d 0x71c21f80331225 0xecc4d3840501f2 0x24c403083770176)) (q (w 0x1dac13686f29227 0x24d2136c9211322 0x16ec07882b1058e 0x24dc265843f10c2) (w 0x5940e385e9031a 0x9b44a941658392 0x71c0c58165027e 0x4d40b2c28d01ee))) (q (q (w 0x244c48489a50282 0x2022136c93100ae 0x11ac24449358ae6 0x1784191895e92a7) (w 0x258c4c782d092bf 0x258e3a083190bc2 0x592484c9091225 0x244c0a0813500ae)) (q (w 0x15c4b189311212 0x15e39d890904da 0x5961e383c90f3d 0x9b634c86d70a81) (w 0x15c484c5170e75 0x244e2ff861a80af 0x24c611b82410d25 0x258e2b881af09e9)))))))) (q (q (q (q (q (q (q (w 0x23fa494c5e91251 0x17d41a1897104ca 0x15e02b873692e3 0x18f24c7c45f08a1) (w 0x1fac31b49918ba2 0x10fa4d2c60712be 0x182c31649a78862 0x26ae19f88fe9353)) (q (w 0x99412d833f11dd 0x26b60ca81c491df 0x71a4d7c383089d 0xc944c9418f831e) (w 0x99412d81e89363 0x26ce4af833e84b7 0x115a4dac5d50539 0x21824dbc0c70706))) (q (q (w 0x26ee48c89b985ca 0x1bba327c5350c9d 0x1a7a442c719110a 0x17fc30b469f8bda) (w 0x26fe1188580937b 0x324e0c9431012 0x15cc41949c3886e 0x271603d812e9067)) (q (w 0xe4a4e3c0b90e45 0xf9c25746b18d62 0x21124e4c405075a 0x25dc1ae48458bfa) (w 0x27361d380f89397 0x1e7a4c0c981095d 0x74a29fc53f06f6 0x66415741b98372)))) (q (q (q (w 0xaca4e7c5ed0662 0xf8427349d18336 0x26064c089d387ca 0xaf24eac3830759) (w 0x7404c49d78692 0x68415e401d8136 0x276e299861e93b3 0x5b24eec4a10899)) (q (w 0x158427449df83f2 0x186c2fe85b10c7a 0xbd430c49e18bca 0x27961fb839c93c7) (w 0x1141fa844b0735 0x1433180d68897 0x4fc20884ae93cf 0x27ae09d84ac93d3))) (q (q (w 0x7f619f831503f9 0x26ea4f6c5470c49 0x17e446b49ef86ee 0x17c42b688ee91af) (w 0xebe1bb83ae93e3 0x1332460c03d1181 0x39422849f38a66 0xd9c2cb82d093eb)) (q (w 0x27de438857511ee 0x22524fcc40f095d 0x23b2467c31b119e 0xda24fdc27f0406) (w 0x27fe46989fd867e 0x1d32435c13110d5 0x232c26d474d8a16 0x280e1a182be9403))))) (q (q (q (q (w 0x28162a5818109ad 0x27ba503c4c109ad 0x197c1dd49ef8a2a 0x8c446e4a09880a) (w 0x27de4d989f691bb 0x32505c043036d 0x7e44b54a0d8086 0x32c067864c941f)) (q (w 0x284e10083669423 0x18e431b88dd1069 0x88c0db4a158fd6 0x21561908854942f) (w 0x133a50cc24f0b21 0xd7a50dc4bd09fe 0x1f8a50ec2f912f2 0x287e1b7836905ba))) (q (q (w 0x288613a85e90561 0x18ca511c17b052d 0x1e9a512c5f10ada 0x127c31c407d80fa) (w 0x178c3724a278ae6 0x28a618f862a8dcb 0x189a50fca1f052d 0x15542ef8607063a)) (q (w 0xc9424187b09457 0x28be124835c945b 0x18da518c56109cd 0x12da170c2e105ba) (w 0x1142284a3382ae 0x151c26b4a35889a 0x28e602e80f8946f 0x26fe31989bf0c6d)))) (q (q (q (w 0xac251dc06903ad 0x27b251ec5e90b6a 0x174c51a49ed8bbe 0x57425a4a3f8b92) (w 0x177c2a387aa9483 0x290e24e84b48f57 0x37c1418437015d 0x291624e84b2815f)) (q (w 0x1572523c2250b49 0x125c3fb4a498416 0x22ee2ef88ba8fef 0x292e24c860d08ed) (w 0x29361f783f10c71 0x157241cc2f91071 0x10d451a4a4f8412 0x294e125859094a3))) (q (q (w 0x27252ac2f50529 0x87252bc42300f6 0xc9445d4a59864a 0x196c34e4a5b8c0e) (w 0x297e0dd852c94bb 0x169a530c13b06b5 0xe742264a638ae6 0x10d4250845094cb)) (q (w 0x29a621a845094cf 0x164a535c1430fb9 0xd62536c62d0a66 0x17ec1624a6f865a) (w 0x29ce1a182ba94e3 0x41a53ac1a90581 0xb543154a778042 0x29ee21b87ac94f3)))))) (q (q (q (q (q (w 0xa72509ca1305a1 0x24d253ec27f0bc6 0x5ec53e4935893e 0xef420c883294ff) (w 0x11441cc89c29067 0xa624e1c5f7089e 0x1f12540c17b0502 0x95c0eb47c584a6)) (q (w 0x17e415e4a83834a 0x2a1e2178448950b 0x2072544c5f109e5 0x17c427c481d8bf2) (w 0x61e013818689f3 0x1b72545c3250e41 0x50c37746dd8982 0x2a3e0a08704951b))) (q (q (w 0x26a60f4881b1351 0x2a4605a80c30c99 0x1fda549c20b0131 0x1e4a3fbc479086a) (w 0x23d254ac50b0a36 0xb540f448f58fd6 0x2a5e31486250412 0x27762f9843513b9)) (q (w 0x2a660728459089d 0x1b7254dc55709b9 0x253c0b746dd8a4a 0x1a3c325867901aa) (w 0x7e430f494f8d26 0x8cc1ff8580953b 0xbf454e8294953f 0x2a8e2ea88ac9543)))) (q (q (q (w 0xd0c1b48895119e 0xdc22448cf8bea 0x168a552c0d50566 0xd044ec4aa7879a) (w 0x1f2e07487ca9553 0x1f62555c49d1531 0x6bc44f4aad8fc2 0x17e40d789d6913f)) (q (w 0x2abe41a85dc93af 0x205a558c5db0539 0x17c44384ab38302 0x12c255bc56d156b) (w 0x115a55cc4150286 0x2af631e8abb8ba6 0x18da55fc4110961 0xc245404ac18be2))) (q (q (w 0xe842554ac38bc6 0x216c19f88a0958b 0xe6a450c9ff11a6 0x156a469c4f507ee) (w 0x4124ffc3dd0416 0x15d447b4ac788b6 0x227e2fc889e9593 0x21c2565c403095d)) (q (w 0xd7a566c5f50686 0x17a440c4acf8282 0x2b4e013838095a3 0x16a256ac54f0c55) (w 0x12e256bc54d083e 0x1f9a56cc15b084a 0x17f431b4adb863e 0x29261ee8a4895bb))))) (q (q (q (q (w 0x2662471c50111c5 0x178c42a49998a02 0x1f2e2fd87ca90ab 0x2a02541c5271505) (w 0x14443744a818bc6 0x26962fa89a48dd3 0x1f024e0c5f31381 0x53c46747c18b7e)) (q (w 0x161e2878586919f 0x2a92543c5e7150d 0x17d450a45ef8bde 0x24a62828928942b) (w 0x1bf24fbc5e113ed 0x1342552c6fb0a02 0x296256fc4bd02ce 0x14843a64a598906))) (q (q (w 0x202e030880a8e9b 0x4ba570c50115bd 0x2b8e31589ff93fe 0xb1c050895d101d) (w 0xacc0e182950426 0x6542f682751032 0x70c0f7829495cb 0x440ca827515ca)) (q (w 0x12f40ca8505038a 0x4b4004811a95cb 0x1c820c4c0230312 0x11f43ef4ae78906) (w 0xf5c3154ae98c12 0x2bb61ea8ad295d7 0xaba577c45d0969 0x13a2578c2c70592)))) (q (q (q (w 0x854109885790ae 0x181c2fa85dc95e7 0x153c191862a95eb 0x2be623f83c295ef) (w 0x116456c4afb88f2 0xcc2764ad9893a 0x2bfe35f849295fb 0x14dc2664b018d22)) (q (w 0x2c0e2db837586ea 0x2c162f9843508ad 0x2c1e069827b0565 0x15aa425c84b087d) (w 0x19640624b098436 0xf8c1d84b0b8c7e 0x5c2414c3851052 0x19d40b84b0d83da))) (q (q (w 0x2f40588950961f 0x71c0e281ed0176 0x37c082495180c2 0x146c28a878e9623) (w 0x2c562bd84f89627 0x2c5e37781390e31 0x22262f8888909f5 0x34406980d51615)) (q (w 0x17cc24e84569633 0x107c24084b69637 0x84410d8590963b 0x2c8617c861a963f) (w 0xac4157803301b1 0xec01f844e81b3 0x108420d83c28077 0x2c9623584a49647))))))) (q (q (q (q (q (q (w 0x2c9e32586870339 0x2ca63b385010ed1 0xb02595c38f09d5 0x24f40b74b2d89be) (w 0x2cbe2078590927b 0x1214598c47d0785 0x225e44a88969667 0x13a259ac46b0785)) (q (w 0x2baa59bc2b30b72 0x2b244384aeb87aa 0x14d426e87109593 0x2ce62ec85c70a66) (w 0x40a59dc84f09f1 0xafa59ec0e30076 0x2cfe2ed85cd01ca 0x24f614a80171279))) (q (q (w 0x1ac49180770129 0xe742b6842a9683 0x2a4435a4b4387da 0x2c2a5a2c38b071a) (w 0x123c35b4b478142 0x1fac31e4b498922 0x2d361b9880c9697 0x10bc21f80bf0166)) (q (w 0x29d25a7c38d070a 0x62c4534a758bf2 0x2d4629184f4914f 0x2d4e27a804709e5) (w 0x71a5aac0e50581 0x6541574b57832a 0x2d6e2f28b5984ea 0xafa5aec53d0f91)))) (q (q (q (w 0x18d215fc2bd1416 0x3940844a0b8be2 0x2d861c1886296bf 0xaf25b1c7f508a1) (w 0x171c15e4b6584fe 0x2da651a8a6496cf 0x2b7a5b5c2f90f91 0x190c3e14adf86ee)) (q (w 0xe4406a889c8f87 0x2db60a0835c913b 0xaea5b7c6790d1d 0x1840e44b7181ca) (w 0x2dd634a86de96e7 0xa525bbc0470739 0x15943e44b7982c2 0x14d40b38a1a96f7))) (q (q (w 0x13444ef84cc9437 0x277e13c82ae899b 0x13424ccc9990c95 0x19121bec16906fa) (w 0xd625bec68f0326 0x3c42234b7f8496 0x2e0e06884469703 0x161e25e83770b0d)) (q (w 0xbe45c2c24706b1 0x2e26217884a970f 0x13a2514c4831451 0x6545834b8b8b62) (w 0x2e3e09d84b0971b 0x2e4610b821f09d1 0xa52595c1971655 0x9d41ac8819037a))))) (q (q (q (q (w 0x36400286629727 0x2e5e1bb8918972b 0x19123ddc3770f75 0xdc0e34b998186) (w 0xfac1f185909737 0x2e7e09e87dc973b 0x11145d0c035168d 0x2e8e21785e7088e)) (q (w 0x2e961ae811f06b1 0x190a5d3c3e70891 0xb45434ba98326 0x2eae0cb8391038e) (w 0x20224d8c4831361 0x17e434b4bad8be2 0x2ebe55b87408d2f 0x1445cd4bb1865a))) (q (q (w 0x2e6e508864d0892 0xeea5d9c42f1075 0x18407c4bb592de 0x28b62f08a2c976f) (w 0x2a2a5dac64d1769 0x22e43904a8b8632 0x8440cf4bb98e3e 0xf0a5ddc1c50392)) (q (w 0x2efe23d8bbd8902 0x1d925e0c0431165 0x2a2c4ad871f145a 0x7125e1c48f0bc2) (w 0x1442248bc5806e 0x120c5774051819e 0x296c3b54aef82ae 0x18625e3c7670e3e)))) (q (q (q (w 0x76c0cf4bc98c02 0x2eec5868171038e 0x7d419d83569797 0x2c340b881dd03b6) (w 0xd5e4ba8bb88677 0x1a0433e838b1795 0x2ec07986430c96 0x111406880cb019e)) (q (w 0xa3421785e7088e 0xf8c1dd40cb9766 0x25d62218a111336 0x105a1abc34d06ad) (w 0xcec0e482490496 0x2d241dc899b0e6a 0x1a94322844312ea 0x190c325867d0d7a))) (q (q (w 0xcee14680d1019e 0x12c4067864315fd 0xcec1da83b7078e 0x32c5d9842f087e) (w 0x3cc07880b10176 0x105e0ab87388677 0x5c40fc81f50c39 0x105c1ab82350392)) (q (w 0x118c5e18bb90e82 0x31c1468b4912ea 0xdaa1abc34d01a2 0xed424946bd846a) (w 0xf1c2584975876e 0xd5c4ba843f15ff 0x191435f867d0676 0x2ecc21786430c96)))))) (q (q (q (q (q (w 0x2c405d80b90196 0x33e07980f1019e 0x2e6c3268b0d00a1 0x18142de40518cfe) (w 0x1a0433e8bca81e7 0xe3419dc6430c96 0xd5e22480610716 0x13ec14d857b10b9)) (q (w 0x17c42de818b04e6 0x1dd435a89510982 0x124c231838b071a 0x2e43b987210bc6) (w 0x32c22483e70706 0x2c406780510d92 0x179c1468bb30176 0x2c41ab4b9b885e))) (q (q (w 0xd5e2f3842f0176 0x18742f085e30c75 0x5840fc81f5053a 0x9e434989310392) (w 0x25442de818d04e6 0xe2c1c686b50c96 0xd5c249846300c2 0x32c22483e71736)) (q (w 0x2c406780510d92 0x179c1468bb30176 0x2eda1abc42f087e 0x33c1ab87350282) (w 0x7240fb809286af 0x16f413c86930486 0x634042849308c6 0x1a0433e81491796)))) (q (q (q (w 0x192c4a886550cda 0xe3407c86b50c86 0x10fc030838b0742 0x1b2422483e70172) (w 0xa3405d80b100a2 0x5261a685e7085e 0x19560e28b0d038d 0x164c11d8979126d)) (q (w 0x10fc1b983ba92a3 0xd5c0a4848f1737 0x33c22483e700a2 0x179c06580bb0162) (w 0x1cbc5d9828d085e 0xc0c0ed833680a3 0x190c32586a50d42 0x33e05e87308197))) (q (q (w 0x17d4162405180a2 0xd5e0a084b08293 0x1c3c3818a2d0e2d 0x14438246a18e0e) (w 0x2ede190890e945b 0x1ad433a86891795 0x178c4fd4689897e 0x1d4c3b987611773)) (q (w 0x2f261758bc89787 0x20361bc83851019 0x230e1b788c306d9 0x7a25e6c1b309ed) (w 0x26821a0c33d0682 0x5c0e449a18022 0x9fc3fc4bcf8022 0x2f4e0ad86ee97a3))))) (q (q (q (q (w 0x2f561f083e90b15 0x1d945ebc15d0541 0x1a3a4c2c9850e12 0x7cc0e44bd98472) (w 0x641bb833a97b7 0xe941c58bba8677 0x15b42608a889777 0x17d45014bdd8a46)) (q (w 0xe2c34c86b89407 0x1a640794bdf870a 0x1a3a5f0c38517be 0x2f625f1c2450476) (w 0x120c39342438486 0x206c3944bd98f0a 0x151c45d84dd0982 0x120c3954be58bbe))) (q (q (w 0x2b9c3b84be78f12 0x1c9c467877295cf 0xcea5f4c7670e22 0xa6a19dc38b074a) (w 0xbda5f5c27f11be 0x2844f342f78482 0x179c222803517db 0x10fa5f7c447085e)) (q (w 0x1445f78bf18032 0x6343474bef885e 0x8641104bf38386 0x253c4988331031a) (w 0x16f41b9880d0c06 0xe2c2b38b45087e 0x192c2f3842f070a 0x59c13a864d0dbe)))) (q (q (q (w 0xb2c35d421982c6 0x177c31184dc8443 0x2bc45f181c28acf 0x1d04241871897eb) (w 0x2fe60c681c297ef 0x10fc1ac83a51259 0x10bc10c82930496 0x86606980d50186)) (q (w 0xbc4173893117e5 0x191410c8275052a 0x34c06a80c30c96 0x206410981c68433) (w 0xeec301894f031a 0x58c21f83a506e6 0x24b61c28275085e 0x10fc0f783a50391))) (q (q (w 0x24b414a82cb060a 0xb2e0608275085e 0x16f416585ff1735 0x1a742178275168a) (w 0x10bc10c883b070a 0x30c322864d0bce 0x187a10cc0d301aa 0x1eac39f42cb8796)) (q (w 0x130439e43058e82 0x159a496c8bb0ace 0xe9421f45678982 0x2d3a5cdc1c9129f) (w 0xb3c2de4b4f8bfe 0x2fee3da810097e7 0x16f40a581110241 0x24c15582a906b2))))))))) (q (q (q (q (q (q (q (q (w 0x10fc1d283a10caa 0x7d40fb81db010a 0x199c32b8b9b02e2 0x192c33e86450cde) (w 0x24c4301880c810b 0xdcc32a82a90b7a 0x21433e843f074a 0xe14325838b0d72)) (q (w 0x35422282191746 0x1445f7844701a6 0x482049c5e7085e 0x90c0f781f10296) (w 0x16f408886030d1e 0x203432a818d0552 0x24c21f83a506e6 0xe141c586b9010a))) (q (q (w 0x179c22282191746 0x19143378667085e 0x144069864b0cfa 0x2165f7844701aa) (w 0x212049c5b50c2d 0x2162178bf11766 0x1de43b987ab0eed 0x1114562843e8223)) (q (w 0x216042842f0bce 0x1d643af87ab0eb9 0x7bc3eb811083df 0x111400c8ba08223) (w 0x10bc2f38447087e 0x17d43f5891e83df 0x27b4312876b0aaa 0x18aa0f8c5df0c0e)))) (q (q (q (w 0x12dc2ba85951036 0x2f642fa81511012 0x1c443b3878f0e4e 0xe3440642198f0a) (w 0x139c5f2438586e6 0x169425d85610aea 0x8d40b0840309ba 0xb40e381c50762)) (q (w 0x181c22189e70066 0x2eea301c5470bbe 0x190c2de86810522 0xe145a2838d08c6) (w 0x30c21786030892 0x2f9c0608371016a 0x304246821903e2 0x8661c2844883e3))) (q (q (w 0x1cfc1b8842f0c06 0x10fc0f8848f0e76 0x2d406180c1085e 0x14404285e70e82) (w 0x180e0188bc483e3 0x195e39986970e79 0x1124019802d0389 0x2ecc0f846038c06)) (q (w 0x199e1e5859283e3 0x17d431b82e514dd 0x92c39986070f62 0x123439c8bf70bbe) (w 0x1a5e3a0873b0182 0x199e49286670775 0x12a42c983cb1275 0x180c0b1829306be))))) (q (q (q (q (w 0x92c5ce86671522 0x10fc24785e7085e 0x7c40428697085e 0x17d41a1891e83e3) (w 0x247c2fa87328d2f 0x1d0424687351242 0x10bc41d81f1010a 0x13b410f856883e3)) (q (w 0x2d1435c819516b2 0x9d41dc84630b7a 0x1aea3ebc6df085e 0x13b435a85bd059e) (w 0x16f2167c2751032 0x6fc35a82950442 0xfac1d882cf032a 0x9d424983e707c6))) (q (q (w 0x158431c41bf8d92 0x2d64276832d0443 0x16f45a286b9032a 0x2a4424681bf08c6) (w 0x10bc13a80b50c96 0x17bc06180850bce 0x6fe0f8842f04ea 0x10fa35dc56d1415)) (q (w 0x6fc5a4892586e6 0x30c04280b50c8a 0x7c421782750bde 0x1ca42418786837f) (w 0x18dc2df85f10c52 0x2ecc0df41f18c0e 0x24ee5ce8540837f 0x24c40c74a6f8776)))) (q (q (q (w 0x63e34c87c900aa 0x71c36982370c91 0x294c01680330a82 0xf9c1f183eb0892) (w 0x2eec224418f831e 0x180c321868113ce 0x2d4061842f0522 0xa4621785e7087e)) (q (w 0x2a8430f83cb14dd 0xbd44bf89311226 0x118c2de4a538db2 0x11241c28b4514df) (w 0x10bc05a80c313ce 0x13042b68b50958b 0xd0c31b4b518be2 0xa445624b598bea))) (q (q (w 0xf2c0c742918bce 0x179c4bf89130c3e 0xb41d8418f885e 0x2b161f383e30892) (w 0xb2c2178b9b9602 0xa4430182931226 0x2140df85e7085e 0x21442a042cb80a2)) (q (w 0x1a641c680550dae 0x1244247861f0796 0x180c0b182930596 0x14404281bf0522) (w 0x1122148c5e7085e 0xeec33183e701ae 0x30c2178a91000a 0xa4421f40d7816a)))))) (q (q (q (q (q (w 0xa46217883b085e 0x2fd2165c19509d9 0x1ad448981950526 0x192c23187d70b7a) (w 0x2a4406180b50c8a 0x179c21782750bde 0x90c5fc86928cc7 0x187c0a2829305da)) (q (w 0xf1c1e584b11542 0x1b2413a83bb0926 0x70449d861e8487 0xed413a829502c6) (w 0x206410981c28daf 0xa4c17e8693031a 0x1ad42de86010dae 0xf8c1f583b10596))) (q (q (w 0x294c331824307ce 0x191436c866b087e 0x2d4548863f0c96 0x6fc060808500a2) (w 0x9d42f785e70186 0x2062121c291085e 0x1a4c0c688210426 0x2d417682fd0c96)) (q (w 0x17bc1218167052a 0x6fc14882750186 0x2f2a0dfc42f0bce 0x90e22485eb074a) (w 0x1122148c1f90391 0xe3402a86550066 0x456286990cfa 0x1b5e1968ba48cc7)))) (q (q (q (w 0x236c10186c711d9 0x1e443b685e304fe 0x90a3ebc75f0e2e 0x90e050867d0d0e) (w 0x112249dc9a50e7d 0x6421789e70676 0x1cc449d87328677 0x1b5c38c493b8fae)) (q (w 0x1ccc30385f50c6e 0x92c30387390ff6 0x1f5c24687311276 0x1d4434b87528daf) (w 0x26145f587609277 0x1f5c36b893b0bc2 0x90c19d46d7891a 0x641b986630d32))) (q (q (w 0x14436b4243885e 0x90a36bc1bf010a 0x10bc21f848f0922 0x21402886d70bce) (w 0x15ec40446d7837e 0x24ee40987d78be2 0x18a439d89ed0f26 0x13524c2c5e10c0e)) (q (w 0x92c5ce4a538a46 0xf9c1f582cb130a 0x34c49f4ba1891a 0x1ec449d8774927f) (w 0x71249dc5e10f72 0x2c1c326801b002a 0x2f3c5d28b0a802b 0x2d443ae401b8496))))) (q (q (q (q (w 0xda25d1c7590eb6 0x247a5ddc15d03fa 0xc6419f829b0b9e 0x17843c287711456) (w 0x11240188654978b 0x19dc32180d50326 0x2f960df87309797 0x26145f3c24b0b25)) (q (w 0x189429983a10bd6 0x1e4a5f7c6070bc2 0x584496829f0ace 0x24c400d81c90e76) (w 0x19541398279054a 0x192c35a86750b7a 0x17842f3864d0c7e 0xa96303801906e2))) (q (q (w 0x2fbc15280b30e31 0x17ac1c686070ff6 0x110c39c83a5085e 0x6a152c463091a) (w 0x1ad44c285bd054e 0x261c31c401b8142 0xb2c27585610b72 0x172c3d142a7832a)) (q (w 0xc44311873b09ba 0x24c40e18161053e 0x16f413982790552 0xa8c15386b50036) (w 0x19341b885e1069a 0x123400c80a10c96 0x112406a81bf010a 0xa94028842f0bce)))) (q (q (q (w 0x6fc042805108c6 0x6c1b98b008037 0x2bec39c401b810a 0x179c00d83df1742) (w 0x10fc5f280850dae 0x202200dc741085e 0x1dd2152c5f112aa 0xa96152871317ae)) (q (w 0x2e8c4c28bc508fe 0x2f8c148858e8acf 0x634584868f0ace 0x16f432a82790316) (w 0x191431f86b50cea 0xe341d083a50c9a 0x1b6c249846108c6 0x12342178bcb0d7e))) (q (q (w 0x17c4545875a8523 0x24fc196891f03e2 0x6424682910166 0x7c621784430bd6) (w 0x44423f82a50e61 0x7d409041118c0e 0x2f8c0e1817103ee 0x17c39c814b0222)) (q (w 0x16f413c82a90caa 0x124c230846308ca 0x19b435f86b50cea 0x2f2c32686450c7e) (w 0xa9c05080d51632 0x123421781f10892 0x2bec49d41118032 0xf9c15387390e62))))))) (q (q (q (q (q (q (w 0x446246811107be 0x177c090c4c114a5 0x1d643ad86850eba 0x7c63dc87308297) (w 0x1440428111087d 0x6c21786d70bce 0x4460dd81bf0c26 0x44424784911699)) (q (w 0x7de0dd8019010a 0x10bc0fb80d50431 0x123c30986d70bce 0x7de0dd80850222) (w 0x2f82148c9890b79 0x11241b98bdf17e6 0x7dc06980a3127e 0x184c36b85e7085e))) (q (q (w 0x6ec0428111091e 0x16e410f82ae8223 0x65416584eb0ad2 0x10bc088843e83ef) (w 0x4ec57f83ba8223 0xa9600c8b0b0c9a 0x6340518291127d 0x1aac00c80150c9a)) (q (w 0xeec5a486b30cc6 0x10bc1b9848f0922 0x6ec0df80850bce 0x197433d8170802b) (w 0x179c00a82428523 0x123c24881bf00a2 0x1cfa00ac1bb010a 0x7e40b842a79142)))) (q (q (q (w 0x10bc00a843e88c3 0x16f4164827c802b 0x118433a867b097e 0x90c23189bd1226) (w 0xc00c86d700a2 0x2140df8ac50c06 0x9f62f3842f0376 0x11242de83a50d11)) (q (w 0x10bc19d80a10146 0x6ec0df80510bce 0x179c12184630032 0x6ec02881bf010a) (w 0x2fb45d342c984fa 0x64042827d0592 0x10bc2f381bb00a2 0xb26016865484fb))) (q (q (w 0x9fc5e188db0d8d 0x164a232c7610e16 0x12fe2c5856b0476 0x159e217827d087d) (w 0x10bc06a838d0891 0x7ec2a0438d8bce 0x70a2c7c6171226 0x163c5f184bf08c2)) (q (w 0x6fc15486550756 0x9e40dd808508c6 0x18740fc8bda8553 0x19540c686930602) (w 0x9e41548449074a 0xeec33a84630b7a 0x18fc32586d90d6a 0x2141c6864d0c8a))))) (q (q (q (q (w 0x6ec0df8bcb0db6 0x1c12154c5e7085e 0x20a4025873517f6 0xaa41f38449018e) (w 0x1442f3842f0166 0x159c00a81bb010a 0xb1c30d42a98032 0x16f435a86ab066e)) (q (w 0x24fc0c68b0108c6 0xe3458580a3160e 0xaa458c844907ce 0x6fc04285e7085e) (w 0x159c00a81bb00a2 0xdcc08887410032 0xdb4113885a802b 0x10fa154c15d1776))) (q (q (w 0x150200ac42f002a 0x16c430b861b0602 0x154369895d10a2 0x1a3432685eb0716) (w 0x47c30f438d8776 0xe341e383cb0962 0x21424784910166 0x10bc21f80190376)) (q (w 0x284062438d8bce 0x641dd865f0bd6 0x11962328772897f 0x180c5d5867b1619) (w 0x10bc0628b0b0cba 0x6ec02881bf0bce 0x58411a81c28acf 0x11922c7c29706ca)))) (q (q (q (w 0x159c5c68731054e 0xf2c25889510262 0x641c684bf078e 0x1442f3842f087e) (w 0x123c2488015037e 0x4443a081bb010a 0xe361728912854f 0x18763da89210b1e)) (q (w 0x2c0430e81970675 0x1440df80850bce 0x10bc21f80b30376 0x65c16484488c3b) (w 0xb2633b86430722 0x187438489710e29 0x21424983b7091a 0x2cc05f82c90d7e))) (q (q (w 0x179c0dd81bf00a2 0x1ed4382461d885e 0xb940c8858e8cab 0x26f448982ef0a7a) (w 0x1afc04284930c3a 0x6fc05980bf0592 0x1954490842f0bce 0x1122164c1bb00a2)) (q (w 0x163e1f38ac517da 0xa9c00a82c90e69 0x14404280bf0b1e 0x1cc421785e70376) (w 0xafa164c1bb037e 0x9fc2fa8343115a 0x187618b895a8b1f 0x19560a7815d0e49)))))) (q (q (q (q (q (w 0x19763b2861d0e49 0xaa60fe82a90c71 0x1874381465f8caa 0x178c32e865f0e12) (w 0xb243988be908ca 0x21424681bf00a2 0xcda153c2a70376 0x7dc17782af0aca)) (q (w 0xb2c27583eb0b72 0x1b6c352838b032a 0x268458580851796 0x22740dd81bf00a2) (w 0xa9c00a8195160e 0x4443a0842f0bce 0x40402583b0802b 0x7de2f1862e8223))) (q (q (w 0x12440df80510485 0x10fc0dd8085091e 0x63a121c42f0bce 0x4ec17d82a5143a) (w 0x124402881bf0166 0x6ec00a8085091e 0x159a0c7c42f087e 0xa92153c5e7171a)) (q (w 0xb2649f82ad0326 0xbe40e484610c3d 0x1f2433c8931074a 0x123c2488b490d32) (w 0xd4430f446592fe 0x11941e383cb0962 0x2c6422482c90662 0x10fc00c8243031e)))) (q (q (q (w 0x179c2178491091e 0x6ec02881bf010a 0x198c19d418f802a 0x10fc489861f0796) (w 0x179c21780b305f6 0x6ec02881bf010a 0xa440624243802a 0x17aa148c0030c06)) (q (w 0x90c13e85670142 0x90e217843f0032 0x11845d282ab0385 0x192c22486751262) (w 0x124c2f783e70c7e 0x186c30f86bf0b6a 0xbbc17d8bcb1226 0x179c21780b3017e))) (q (q (w 0x540dd81bf010a 0x124a13ec243031e 0x1a3c36186b314de 0x28c583818d03c2) (w 0x11241f382911616 0xf2c58041e19632 0x78417c89130c3e 0xf9c153897f031e)) (q (w 0x10fc00c8b190892 0x90c028827d037e 0x21421785e7002a 0xcc4349418f8376) (w 0x2cc33182a483c3 0x4ec258843f078e 0x1440df85e7085e 0x6c042848f0922))))) (q (q (q (q (w 0x90e00a81bb031e 0x11241c280a317c1 0x6458c82c9065e 0x1244217843f0486) (w 0x6fc00d8085091e 0x63c36b85e700a2 0x10fc1b980150376 0x226c30f4015885e)) (q (w 0x5200dc5351222 0x71a00ac42f1076 0x2160198051805a 0x204a0c7c9710e11) (w 0x80c14d8b4b11ba 0x216a0dfc5f50c0e 0x33c38242438aea 0xa4600a872e84fb))) (q (q (w 0xeb2153c2750bdd 0x2a42164c3e707c6 0x90c1b3433b854e 0xaa60ae82a88487) (w 0x94c12e885b13f9 0xc5c39544659186 0x1e3c38a8a230172 0x3dc1c283b08acf)) (q (w 0x2ce430f46038162 0x5ec2f182e5053a 0x12a430187111446 0xdc42478a2d105a) (w 0x2802301c42f087e 0x18760bd85290bc6 0xdc430185670e76 0x159e516842f087e)))) (q (q (q (w 0x1c5c51180b91305 0x2ecc51685670f22 0x105e20b87188acf 0x28b438280b908ca) (w 0x97419f45678ace 0x9f2301c36906de 0x13c1d845678ace 0x19cc5488385028a)) (q (w 0x13e05a80c10cce 0x1cec21f83710c39 0x4c4232461d885e 0xdc4365462f905a) (w 0x232c172843f0cbb 0x1e2c0bd85e31446 0xaa4217862f0f0a 0x187439f42a9891a))) (q (q (w 0x2a8449e42a98552 0xb944908275054e 0x1c640a7836f06da 0x1cc43a080c1016a) (w 0x195230ec015085e 0x1872317c7ef0182 0xa44154873f04d2 0x1a3a30ecbb30ace)) (q (w 0x191449e8b1f05da 0x248413a82a71032 0x8d44bc8365065a 0x3bc00a8741009e) (w 0x10fc00c882d0262 0x195605a85e7085e 0x1f24339823f0289 0x25e430083cb0776)))))))) (q (q (q (q (q (q (q (w 0x20b4027861b0c3e 0x1d04060842f087e 0x1cc4077865505ca 0x1244247882d0952) (w 0x2ecc2b382910552 0x31c088404f8c3a 0x2c041f383e30892 0x186c30f84630796)) (q (w 0x180c17285e7087e 0x13c3178741085e 0x159c1488bb30552 0x5dc2a584d8809f) (w 0xb9436541118a52 0x5ec2f182971196 0x13e0278734847f 0x173c2ea85750c65))) (q (q (w 0x288c195829d10ba 0x23fa154c17b0bc6 0x13b2195c5f50fd6 0x2d1435c81990aca) (w 0x34410c843e8953 0x2d642f3842f0e66 0x123c38280b10c0e 0x1cc210cc48d009e)) (q (w 0x1c1405c84170542 0x1c3c57787028543 0x110415080bd0182 0x8660278219091a) (w 0xa6c3ed82810f89 0xa862f08319052e 0xdb220bc9b30f9d 0xc342b3c33f0f8a)))) (q (q (q (w 0x105a30ec603063a 0x1fbc30e44178632 0x19563de861c8c5f 0xa4415087310182) (w 0x13e39a804f0432 0x1e8a10cc5e117d5 0xa6c150c5cf0502 0x2b8a10cc2190bc2)) (q (w 0x16fc2ef88090b2a 0x12dc30386290c56 0x197e05e87088b2b 0x25da19dc42f0675) (w 0x24fc1ae864501aa 0x1a4a331c5e70662 0x1362333c97f143a 0x186c29985b516f2))) (q (q (w 0x198e33186668cdb 0x2c1c19884bf0339 0x1a0c0628003127e 0x123c2488b490cb6) (w 0x5ba25fc13b0032 0xa5455086790996 0x186c1e585b51692 0xd6a339c2f50c3e)) (q (w 0x199e333835f0426 0x1db433dc2f50c3d 0xd4451e46898ea2 0x1122355cb890c3e) (w 0x284407c864d0062 0x179c21781410162 0x1c5c11f87108d67 0xdc41bd83c706ae))))) (q (q (q (q (w 0xeec35987048d7f 0x6424784910d7e 0xa44027842f087e 0x6433187408d7f) (w 0x1ccc25f842f087e 0x124400a8b490d32 0x10bc2f3843f091e 0x1afc077828d009e)) (q (w 0x1db411f8766897f 0x10fc1e586aa847f 0xdcc25f46ab885e 0x1cea25fc42f087e) (w 0x12fc53f86bf9076 0xa5225fc42f0522 0x19cc3a046c38b6a 0x6400a84bf0e62))) (q (q (w 0x12fe027842f087e 0xd5c35983c70775 0xf1e217843f0032 0xf9c39986410e09) (w 0x19ce21784bf1602 0x10bc2f3894f0891 0xdc5da873a8d67 0x1acc07c8351055a)) (q (w 0x2c6422487050162 0xbec14b817b0e66 0xa34027861b05ca 0x10bc2f3843f0032) (w 0x19cc23183b9145a 0x131442446738e82 0xdc400a8743047e 0x20a211fc42f087e)))) (q (q (q (w 0x1944333813700c6 0x35417d863f0c96 0xf9c22480a11632 0x10fc00c828d002a) (w 0x199e077842f0bce 0xdc32483310559 0xde0628b0b0cb2 0x131c27186950d69)) (q (w 0x24fc58385bd0662 0x2c6422480370146 0x26f44898b2105f6 0x8fc3338b0108c6) (w 0xa3425f804f12fe 0x10bc2f3843f0032 0xde339874101de 0x1aac36086c50cc5))) (q (q (w 0x187c17d8b190926 0xf2c1db83b50032 0x249211fc42f087e 0x1da201bc037085e) (w 0xfac26c84e70a4a 0x132c580876707ce 0x16d42d8829502c2 0xbd4299861b1226)) (q (w 0x543a187510d12 0xdc21f8371097e 0xede21785e7009e 0x2a8414a84cb1279) (w 0xa9c13a867b05ea 0x124e217843f016a 0xdc00a83b70e62 0x19ec11f43b7809e)))))) (q (q (q (q (q (w 0x12fc1db83cb0d12 0x10bc0278037087e 0x24f40f68358847f 0x66435c43b7852a) (w 0xbc4302868f0b7a 0xb3c15583b705ce 0xfac224863b098a 0x179c2178b0107ce)) (q (w 0x25d43258645002a 0x672167c6c904ea 0xac4159833109c6 0x23542b443eb8886) (w 0xaac1af84ed028e 0x24f41db81ed03f2 0x1a4a0a3c275052a 0x273c0a382e705e2))) (q (q (w 0x112431d84c50d72 0xee423185bd07d6 0x192c3378687059e 0xa9c13a86df0c8a) (w 0x2f406080b50676 0x5411f876d0ebe 0xdc21f8019097e 0xde21785e7009e)) (q (w 0x29fc11fcbb30e75 0x1d5a155c0370522 0x9f2167c70f017a 0x1b0c30d43b98556) (w 0x1cc2263c4cb0887 0x2e6c06b42ab8556 0x19ec17a83cb1226 0x10fc1dc80ef0556)))) (q (q (q (w 0x12fc02785e7085e 0xde3a080370546 0x15ec2bc8af9152d 0x181c2f88809123e) (w 0x124424783c68557 0xf1e09e86ec8773 0x12fe294854709b1 0x11241f5832f01e5)) (q (w 0x2c6400180a3127e 0x12f42684003818a 0x1784150829c8147 0xa441a6873b02f6) (w 0xdc0278bb3091a 0x178424681be81e7 0x3ce01b80f304fe 0x6fe38a80bd0eb9))) (q (q (w 0x20f438180c10e0d 0x139e05e871089c7 0xa2b4c0f304f9 0xeec32d86830676) (w 0x179c2178b490d32 0x1cea001c48f0922 0x5408e800306f6 0x10bc21f80190c26)) (q (w 0xdc2b4873301de 0xcec4234605809e 0x3cc21f837b0776 0x19662478491085e) (w 0x19643ac80c10e4d 0x181607987330c0a 0x474001c3730005 0x10fc00c8613002a))))) (q (q (q (q (w 0x15a439980ef085e 0x17aa32cc04f006e 0x20b4152814b01aa 0x10bc38e813b0166) (w 0xa06ac3710c26 0x131432c80d50182 0x124424787330c0a 0x6401b8613002a)) (q (w 0x10bc02780f3087e 0x1c62001c56901de 0x3cc39840d58182 0x20a412780628297) (w 0x1c62152c015173a 0xbc434744918fe6 0x12a4224814705ce 0x118c2de83eb0d72))) (q (q (w 0x542f382a51602 0x25d432286df0182 0x194413a833b0d92 0x192c343863f0cd6) (w 0x51e05a842f054e 0xa9630984830609 0x22ec25f82e516f1 0x51c39c82a50e56)) (q (w 0x52c13a80c10522 0xc399823f098a 0x641b880370c0e 0x3bc217804f087e) (w 0x195c39f40038ad2 0x11242b08afc828f 0x35c0a383911012 0xa8c246873106e6)))) (q (q (q (w 0x179c21f848f0bea 0x1bba06bc3b9085e 0x10540a3c719029a 0x42a152c1310962) (w 0x20b4546845b00de 0x30415284a70882 0x35c39880150e5e 0x206c56a40d784fa)) (q (w 0xb3c0df84830fd6 0x17d448f834909c6 0x16540aa86f0837f 0x120c383881b173e) (w 0x5543ee86ea854b 0x2f440d85950262 0x247c1968349054a 0x6fc27182cf0906))) (q (q (w 0x206c2ca41bf8bea 0x184c248871917ee 0xa962fa891f0692 0x5440ad87dd0dd9) (w 0xa9439c42cf8262 0x35c0df814b0182 0x3cc01b804f091a 0x21545db40038006)) (q (w 0x13e3f589d8806f 0xd243f5885d0fa1 0x3ce0d387f881af 0x180c185831b0acd) (w 0x95c13081e88297 0x9f6146827c837f 0xa9639686550e41 0x5ba182c1570e69))))))) (q (q (q (q (q (q (w 0x52c3b0430b8cea 0x1d1218dc7430e3e 0xc6a19dc71b119e 0xc6e253871f0fe2) (w 0xe460ae81510e41 0xee62f1817b1099 0x279a1f5c8b90e69 0x12b400c80351702)) (q (w 0x111c050843f088a 0x105600185e7085e 0xd4224c0c317d9 0x123e5c1870488c7) (w 0x18ca20ac003082a 0x4c456344a987ee 0x159e2538441095a 0x247c43883fb0949))) (q (q (w 0x15a62a786ac894b 0x105422380c70acd 0x15d42d244158006 0xf3c1888813037e) (w 0x181c2a686250c4e 0x35c3cc45678bc2 0x17ae44187088b2b 0x1ccc39880c707d5)) (q (w 0xc2478003088e 0x1cd43da846487d7 0x181620a83eb0522 0x10bc30d8b4f0889) (w 0x1c7430182e50bce 0x1d4c317814b0ebe 0xfac14886050fde 0x1652148c4150006)))) (q (q (q (w 0x31c39987190bea 0x2e45f643eb888e 0x111401a8a2d07d6 0x179c217843f0032) (w 0xfae3988003088e 0xfaa234c5ff08d1 0x20321f5c003091e 0x187c30d83cb0bfe)) (q (w 0x10fc05081ef05f6 0x179c222803501de 0x3ca0f7c447085e 0x8d43f040f384fe) (w 0x181629284da8b2b 0x18143ca462f9196 0x178c0bd838b1196 0x1cf2302c3710c76))) (q (q (w 0x1afc1c5817b0c5e 0x1cbc30285e1085e 0x10bc21f844506e2 0xfac0f780150bce) (w 0x7be39880030522 0x1ce2148c3830889 0x3bc22443eb882a 0x124e01a80150926)) (q (w 0x5ae178816b0529 0x1122302c4131431 0x179c2228035017a 0x7bc0018447085e) (w 0x1ca2224c003091e 0x2fa436e8775119e 0x10bc1c1838b1076 0xc6c19d844501de))))) (q (q (q (q (w 0xc00a85e7085e 0xfac22481ef0182 0x2d142ff85bc8637 0x111421f883b070a) (w 0x179c217831b04ea 0xc6e0f780b50006 0xa941c8814b0e69 0x54060831b0e5e)) (q (w 0xa9622483eb03de 0x1ec427b81a51035 0x120c2ef85250982 0x3bc231431b8be2) (w 0x15b413085a08677 0xb7455b43858a4e 0x206c0f4812915c6 0x1a4c19788188253))) (q (q (w 0x153c571419d833a 0x83c40d81290c56 0xc6c39d816b033a 0xe2c24182750e7a) (w 0x1a0432583830e82 0x2d401a80c30c86 0x124400a84930e5e 0x10bc2f384450676)) (q (w 0xc152844707d6 0x112420a81ef0182 0xe0f780c10e32 0x29d200ac5650b21) (w 0x8f41ae403584fe 0x1a40e741298662 0x14a42d0419d8346 0x68e3ae87590d0a)))) (q (q (q (w 0x21320f7c5f911c1 0xde45a642a59026 0x2c405d864c8637 0xe2e0fc85928677) (w 0xa21f5c8d309ed 0x105626c80299492 0xaf40e781ff0fd5 0x2e438244478bea)) (q (w 0x2aa442d44498e32 0x123e24688e688c7 0x13d2231c27f08c5 0x273425844938ae2) (w 0x18be06881410c82 0x18e231dc143157d 0x1692121c2690486 0x204c31182570aee))) (q (q (w 0x151c29484d68aef 0x190619282968c47 0x2a04464881703d1 0x7540ec82231026) (w 0x54e0a983648ca3 0x195603680690019 0x1e8a32bc85d052d 0x173c14b83110632)) (q (w 0x5ec3284659853a 0x196e2e7829c8ca3 0xa6c14b82810f7d 0x199e29d8b5c8cc7) (w 0x1632335cb1f164d 0x206a337c59307ca 0x10642bb46738462 0x14a432a86508aef)))))) (q (q (q (q (q (w 0x3b453b46518dca 0x19562bc8bac81db 0x15d40eb82290c71 0x8641888813037e) (w 0x1a061ed89528433 0x68a341c5751085 0xc4c40d81bf0aea 0x13e20d1c5830c26)) (q (w 0x172c26d46858ac2 0x226400646878b7e 0x1aae10b88688d13 0x201a356c9950a81) (w 0x55c0a546b3827a 0x1ad644a86028297 0x1ae60a7889506dd 0xdb235ac14f0d69))) (q (q (w 0x53c35a834504a6 0x1afe0cd880e8d6b 0x5ba342c3830d09 0x19dc32946c196de) (w 0xcbc198880e8cef 0x78619781e08d8b 0x1b26241881b0f61 0x177c4f685d10c45)) (q (w 0x1b5e20f83c28d97 0x10441d846db8832 0x1f5c23c8a968dbb 0xaae303891f0556) (w 0x234236fc2350391 0x28ac19f46ed8822 0x247a383c6370de3 0x1c6e303863507f6)))) (q (q (q (w 0xafe15e8647057d 0xcfa323c22d0575 0x200416883690402 0x1faa3a1c31f029e) (w 0x2baa3a2cab70a9e 0x9c0c38381063a 0x151c29184d509ae 0x1682013c4c10bbe)) (q (w 0x27c42b68ab712ca 0x6145758380830f 0x1d2428b87848ea3 0x1d4e2ef8a368e93) (w 0x2ad23acc4fd030d 0x11ac252475f8af6 0x17c437887b1123e 0x11ae30e815d0bbe))) (q (q (w 0xb42252c57b09e9 0xc643a8461d8d02 0x151c01384d709aa 0x1d3c3a585df0982) (w 0x1c52013c4fd0e9a 0x11043ac8b1308d6 0xf3c1f8842888d7 0x16a42d0815d02b2)) (q (w 0x9a42a3821d06de 0x11ac54a87130f1a 0x146c28a802709fa 0x28ec1cd446b8a42) (w 0x2cec2a383ed0e22 0x23dc2b885a70b42 0xc3418e884f04d2 0x1cac060875c861b))))) (q (q (w 0xc6418f8441061a 0x9a43e988f6861b 0x11ac1868a950f1a 0x148428d8515004e) (w 0xa186c00309fa 0xc36186846b8a16 0x23dc18e833f0ebd 0x1d2e1ed8b348d03)) (q (w 0x33c186474f8e36 0x288c20b878e819f 0x145401380cf0632 0x1cd400185210a36) (w 0x33e2a78384804f 0x17c40f4884f0949 0xe1623e8628861b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,852055),(2,220453289377796),(10,4169432591649823129647),(13,815220259614949477),(14,7674638256168252850309),(17,125355601207437),(19,16979255360),(20,76171182140337893424562309),(26,1040432131384615062),(27,66497672402382233890193565),(29,999917878961578119),(39,9076622340865188528297),(40,3837138962656239214599),(43,8412530502476195242009),(62,66498963782546637051805829),(65,1067447680156934276),(66,468400752277250055),(73,8389492787),(81,468430992873914404),(85,100067639189659),(87,968373436022988947),(100,531458844581371923),(101,1298230213516915670685481588277252),(102,1842002486311985160),(103,1139543212379447465),(106,1278005),(107,860288146289795229),(108,688330328327469298499432153106),(118,7969957318476893986949),(121,824258248953741447),(136,1085493417432424617),(137,9224371956933029240979),(144,9003096605238333579460),(148,508942495712141344),(163,88520953921552),(164,855784546461073558),(165,123708011520157),(169,7121298999746992775313),(178,8389271629),(181,454899300049502253),(195,1139543212447031489),(196,4624934149143260406514033687306397),(199,72845971855444378902773784),(200,31131979875570177766735876),(206,6494042136800291659911),(209,626470504632714201221139562548),(220,4706088535477877643381044008779910),(223,132503634845865),(239,174826644299830),(240,1819489987813892140),(247,1040432131384664214),(248,139102986444852),(251,1031430429688086685),(254,106115691356320),(257,134152566751405),(268,626470506219323355390505459848),(270,1139543212245614780),(272,14899724399),(287,1867863),(289,8892330548760904376489),(296,33852284393686771224117264),(301,132504104681649),(310,33853944789827131569438764),(318,1245237),(324,76473634987712128386293907),(325,8117414157133615865989),(328,896281203341713490),(331,12617949348),(336,9335052405979640930483),(338,9335151480223573590180),(339,391858251249393671),(340,76171218997811539355279529),(341,9335160520961288839390),(342,34088551759894),(346,531454996156563478),(349,104465886920854),(351,609136019684333936175377432744),(353,99517413433477),(356,57180980633668),(357,35667370430758767548620841),(358,869298093987987519),(359,68008017894027495310082076),(360,139104597409980),(367,9335097462319832735908),(368,135254829916315),(375,8389091357),(379,292758717542432797),(383,7084252354570109820981),(386,123705863938112),(387,37478951172067865758367772),(389,14315123785353289572356),(390,8560329705972452130985),(397,405366852047486982),(405,132506050814124),(410,1080994217999442092),(412,65893393982526506971316364),(413,27447730182),(415,12953575596),(416,106115691372716),(427,53331683188761),(442,508963939276308557),(446,468429893160738821),(450,9335178535358992711837),(453,4169432579003291901989),(454,12684599387),(456,1013398437112578076),(471,57181383213064),(475,2028401911310838193864330094723078),(476,1031427681043259561),(477,224306412503116),(483,5756032705080064180249),(501,74357498236005668575559814),(516,8389099579),(518,175375997321260),(522,623994323909329218578687262853),(540,118207768879236),(545,68723503702052),(547,57128497286855859746668680),(548,1278104),(549,14966907031),(551,999917878962077846),(554,3285287),(560,10773389486384832880644),(561,9076667382909313130665),(562,106115020169376),(563,1026943867390058592),(564,563001636575395866),(565,843863),(583,1126035159524434015),(584,88520954478620),(585,74357830281905344559308966),(586,427891448395448396),(596,1126035161672704199),(607,9335137994714465509540),(611,4612176966316739493941),(614,722988418740655753939327975428),(620,1062977070777794724),(623,1071984270166614182),(625,12080873624),(627,125354526933045),(636,1071984270166769830),(643,508967237945262128),(671,8389435469),(673,307042983687456031321362907180),(691,1139543210634682537),(692,76473450412161358250614934),(699,626470505961064443005818544297),(707,68727060881509),(711,8486371569251938271392),(714,105015239254048),(727,62870636653085369849487502),(757,100066028355638),(759,391858251249369095),(769,106115489931424),(770,508967238012248081),(776,74357940935341591244529842),(782,76473561110662192471441564),(785,76473561187226685007012004),(789,139104060407996),(791,3579060208551573512217),(796,15973728446),(797,6510092305),(799,213856219611140),(800,139100368961693),(801,216055242866692),(802,218254266122244),(803,1076464776828543126),(804,213858904293420),(805,222652312633348),(806,224851335888900),(807,563012082808430660),(808,9335137994713458876569),(810,139103724880079),(811,99517480599709),(812,9335151501664117498020),(813,135806062076068),(814,73752924623181822760099900),(815,100065759117365),(817,1098981675319541929),(818,3350807),(819,37783101318059662709833774),(821,2292169807571370176393482675994628),(822,70126147029208504864309301),(823,508966138500735024),(824,3318049),(825,1139542110183596189),(827,2400521),(828,3252517),(829,68726725025845),(831,3350821),(832,139103724642493),(833,76171219011325635698483372),(834,1044962118283944007),(835,1112516666678870180),(836,9076694401208206639236),(837,283758665985802284),(838,213861052039244),(839,217707194990636),(840,216060075294796),(841,222105241501740),(842,224854020571180),(843,139103120662711),(844,222657145061452),(845,288265014660677676),(847,3837386691973973729321),(848,5608368697541545656344),(849,3187007),(853,288265014861987879),(854,33853944789819433645621292),(856,15053002578593220976646),(857,508942496047505425),(858,106114214764697),(859,217709342736460),(860,869291496783978649),(861,137455128600766),(862,869299194304921649),(863,255033179546521786635035754500),(864,30225285519868054475153412),(865,67623992074276),(866,19647369106213181461676036),(867,100615582834820),(868,1139544861244244125),(869,9335137994716076122276),(870,3837377668281373466665),(871,1134992872366907445),(872,8560329705973257527462),(875,1085491219885859022),(877,132506252427473),(878,468427692258238472),(879,797194311400980488),(880,8892402627798036652237),(881,15101321420),(882,125906229469331),(883,100617260728470),(884,563012082606809105),(886,468427692124217361),(888,139103590424767),(890,8855301925678172479529),(899,9335178536459175706817),(909,139104731390142),(929,1139544859096621209),(930,1139543212782575799),(932,1026943871617933408),(933,130307094978766),(934,15436415081),(935,9335160517112461238462),(937,9335137996365948010660),(940,1139543212379611241),(972,1107989974220185750),(973,103366241099909),(974,779213455983091866),(975,8389492804),(976,972895731106570438),(977,9335160508864043368630),(978,15973728467),(979,8117549265122436989068),(980,531458844581601302),(981,139104396026076),(982,1013428677844287638),(983,4353927054535982620742),(984,139104597278908),(985,9297861653860683423776),(987,139102986404021),(988,139102986444981),(989,57181383319588),(990,106113677860892),(992,16577429685),(993,3172948079714691497988),(994,106115355779241),(995,139104060145843),(996,3320765255823988736044),(997,968374537145360519),(998,134153036538003),(999,1085473625820594345),(1002,1107986125593690175),(1004,104465887019158),(1007,1139548159443640477),(1009,105015844151461),(1010,1139543211641512124),(1011,1139543210634739869),(1012,139100503318685),(1013,12819292332),(1014,8412399913481976782872),(1016,725165861937872960),(1018,116010759012502),(1019,1139534415481462938),(1021,1139548159779184797),(1022,84122774044758),(1023,968374537145335958),(1025,68727060865084),(1026,869298093920936096),(1028,139104731644126),(1029,83572547723273),(1032,623995533130310267332200071364),(1033,139100905971886),(1034,32989040255012),(1036,531458844581601318),(1037,139100905914525),(1038,75566866777478066511241399),(1039,9003074085041039229010),(1040,3837377660034230853670),(1041,76473634987712128990462130),(1042,1085473625350602909),(1043,125357211033664),(1045,8855464076159572877366),(1046,7584096288),(1047,72846562326915467196104877),(1048,1085498367650955437),(1049,9298244508218461790415),(1050,16845750444),(1051,562985691106377760),(1052,563017031214440493),(1053,827474),(1055,14026547232),(1056,15905824890),(1058,16845873277),(1060,125356539945014),(1061,68727664689229),(1062,1098981675453816996),(1064,508960088904769544),(1065,508960088904769561),(1067,35667370430758767011749926),(1068,563007134804615245),(1069,106115557138606),(1070,103915996954781),(1071,8389287996),(1072,8389165116),(1073,62129185620038),(1074,73753035317191154129543332),(1075,1139511323186765957),(1076,288265014862004268),(1077,14966595681),(1078,1613906),(1079,247715573369208839),(1080,139104731644094),(1081,8523260544995784310824),(1082,4868332964280174423327107244474504),(1083,563017031214342189),(1084,562985690770677785),(1085,1085498367650930864),(1086,13825794191),(1087,508933148923707417),(1088,468400752277372953),(1090,869294244622467088),(1091,508963937195270152),(1092,8523413684433733386406),(1093,72544367589844176610787472),(1094,74357239914028594649227462),(1095,972895730301067411),(1096,1126035161874096318),(1097,1126023616330735799),(1098,106115557081245),(1099,1013416030843027613),(1100,1107994922022486151),(1103,8781695141208258961583),(1104,132504104640672),(1105,869295345208918173),(1106,609136019573621941037767655577),(1107,9076870067985173766183),(1108,9076838540034976899143),(1109,508963937061052424),(1111,1085473625350774944),(1112,869298094457749649),(1113,106115154460838),(1114,103366240837765),(1115,75566940564452161588019367),(1116,106115154485398),(1117,1139548160853319868),(1118,8302003195060381991048),(1119,1867881),(1120,9076843046387410083975),(1122,609139043659283615057878253734),(1123,1071983718196297894),(1124,124807187701924),(1125,15235195044),(1126,1126035159524974767),(1128,468418346275381265),(1130,62129655119889),(1131,1040432131183132807),(1132,9261364533069014925476),(1133,125906229543045),(1134,1108016912255041711),(1135,139100905988277),(1136,1107986125795221654),(1137,60480052568102),(1138,1040435979809628310),(1140,1080943079768596521),(1141,74357940935336641697374386),(1142,100617462055062),(1143,1108018015457779889),(1144,138548935098393),(1145,6494006103054195196039),(1146,139104194322604),(1148,135255903682739),(1149,9076870068535266418886),(1150,9297978754048064987190),(1151,1108018014384013484),(1152,125356540239926),(1153,1085491220020134095),(1154,454896551270432809),(1155,106114684674208),(1156,15301681193),(1157,62128917061657),(1158,7047444454062500708488),(1159,68916889132202542184530077),(1160,563009334029361188),(1161,8389353532),(1162,508963939007627272),(1163,62128917159968),(1164,846776242728116292),(1165,1080994217999442085),(1166,9076766473646993752159),(1167,139104731513022),(1168,12953575478),(1169,106115355779217),(1170,671821),(1171,9261373529272213880982),(1172,495452590638030889),(1173,3173083187703512612868),(1175,257510570782376071020819980296),(1176,1819489987478298665),(1177,508942496047636512),(1178,1139545961830031567),(1179,37782916647936049514119196),(1180,4353679326866038972454),(1182,247606143699950350403966746630),(1184,1139544860908814523),(1185,139103120842942),(1186,1139528915976200224),(1187,1098981675319574565),(1188,9335178535360200810684),(1189,105563585773593),(1190,57181383294984),(1191,5503508489),(1193,1008928926910218396),(1195,106113677893648),(1196,1126030763626258622),(1197,134153036554421),(1198,4353900032388126400519),(1199,139104395632813),(1200,64986478234348858208944182),(1201,74357830281905344559374511),(1203,1277977),(1204,7248609381),(1205,37480832969667857997201452),(1206,1139542110049312935),(1207,827483),(1208,1085489568940482741),(1209,118209782145156),(1212,8389009453),(1213,1135039613288546406),(1214,68726456885325),(1215,8389140539),(1216,35667149065323536439697440),(1217,869298644079050780),(1219,860252403705200678),(1221,1085495069048963248),(1222,486445941273698372),(1223,74357203047562044993896598),(1224,1108016365452378302),(1225,1139531664621740196),(1227,132506655113406),(1228,14942326625993236824068),(1229,468418346409599001),(1230,108312969494662),(1231,247720521641435143),(1233,968378385771700374),(1234,1139543211775549621),(1235,745540),(1236,76473561164703735578198173),(1237,1108018014384038060),(1238,3837386668332527419400),(1239,999917878961684551),(1240,1139534412930908317),(1242,138005085331620),(1243,9076798001593969074199),(1244,12684599364),(1245,815220259010945092),(1246,8389492827),(1247,9224480054319941140686),(1248,9335133491666339160270),(1249,8523395679932774531204),(1250,8117490733720645378193),(1251,117658213859353),(1252,468427692862636064),(1253,2398355982998862823446),(1255,463906499438460975),(1256,4353895502396998729735),(1257,4353900032388126875727),(1258,109408386940996),(1259,127005875388591),(1261,15905824828),(1262,120411020517574),(1263,531458844850053158),(1264,609133601721721462314133585958),(1265,563017030878896181),(1266,131407076188294),(1268,53332622385169),(1269,53332622712861),(1270,1139548160853319900),(1271,12147728485),(1272,132506654875825),(1273,1067410293070250052),(1274,74357129233564152391721113),(1275,1139545961829769397),(1276,62128917299232),(1277,134152700993686),(1278,106115489956000),(1279,72544293960510362747142301),(1281,106115154460822),(1282,73753367372096930460377261),(1283,9003074085041173471396),(1284,1247550429136035916),(1285,137454927274174),(1286,91819355553924),(1287,37480832969667857997201445),(1289,9335151485721735823533),(1290,122058073063596),(1291,1035925232349929606),(1293,4612194981816908029993),(1294,68723839180832),(1295,869298094323531931),(1296,34088551882774),(1297,125906699329705),(1298,137455128600798),(1299,132506252337342),(1300,1139540463197888669),(1303,292768063391268881),(1304,8818075149170713051206),(1305,8302034753246813757597),(1306,9076798002144061571207),(1308,17593863946257),(1311,1130525566757953671),(1312,8302034753247350628505),(1313,1013430876934693024),(1314,1013430876934693072),(1315,8892402629995650343087),(1317,1013430877135978650),(1318,14027448510),(1319,1135039063399170237),(1320,9076798003793396162695),(1322,562985691106394148),(1323,72845344589573134576918664),(1324,9335137994716411764893),(1325,1139543212245295261),(1326,2597141),(1327,128108541542441),(1328,436884902144081949),(1329,1085495067505451184),(1330,609136020754362200886062203014),(1331,1108005919353659542),(1332,9076798003793396162710),(1333,508960088569397265),(1334,5132068673496107718019775329861680),(1336,7932955736241568268438),(1337,106115154362518),(1340,1139540462862327995),(1341,1013428677843796115),(1342,125906363785380),(1345,1085494515534733448),(1346,1040435979809603750),(1347,5839044630),(1348,1071984270166999238),(1350,79171347292193),(1351,83569393803297),(1353,71636529450430094686429326),(1354,16108011625),(1355,9335178535359059845294),(1356,8302034750497363517593),(1357,73752924623204367514050724),(1358,68723503636517),(1359,131957436235919),(1360,68723033915437),(1361,9261373516625682489504),(1362,1035953268285317136),(1363,72846562344937562689806512),(1365,1013428126947401881),(1366,6752310054179102392352),(1367,74357940935336640959070380),(1368,134154580041892),(1369,9335097462319832539309),(1370,139104194715838),(1371,139104396042430),(1372,62128917061649),(1373,9261373532570748764310),(1374,74357719556396108056346774),(1375,6509821969),(1376,137454457438398),(1377,1031430430090764457),(1380,9335160519309470974141),(1381,114905475432480),(1382,139104194404535),(1383,436884902009765913),(1384,34088551882790),(1385,13691822245),(1387,9335137996365679403184),(1388,1085491219684073617),(1389,1139543210634780829),(1390,135254829940859),(1391,468430992873791529),(1392,463926291520200745),(1394,3800484172986658922532),(1395,9335047902374241239068),(1396,139102919237789),(1398,14832672933),(1400,531458295094239270),(1401,35667149065299893718212646),(1402,9335151503865019818162),(1403,1139543211641315501),(1404,1139534415615705294),(1405,139103322218702),(1409,508963939276185677),(1410,999919528229519510),(1413,1918587497650707283972),(1415,14315123789751604518916),(1416,972895727750684819),(1417,16107995241),(1418,1044962120431952038),(1419,85771571437601),(1420,3209981195394148917252),(1421,1013428127752831126),(1422,8892344075503711551645),(1425,123709689569425),(1426,1008928926910300366),(1428,1035953270835454006),(1429,4353900032388126547975),(1430,74357719601440899416244374),(1431,508967238012510256),(1432,1139532215585702045),(1433,139103053660317),(1435,35667370430758766541848598),(1438,8191327264454791602311),(1439,968389931113570457),(1440,477901076598062975933941399685),(1441,8818485031718827982982),(1443,1918587497651042828292),(1445,9224480053219892322476),(1448,132506655170726),(1449,9076870068535266394247),(1450,9076766458802244731033),(1451,3837386668332997222408),(1452,137453853221047),(1453,463904850171043881),(1455,7969961814378463568008),(1456,109408991092816),(1457,74357129233564150579642518),(1458,1107989974220185766),(1459,1108020211259728038),(1460,74357424408491479600349390),(1461,309512213530320782689804173358),(1462,436884902143983641),(1463,161082346160172),(1464,968378385771577497),(1465,468400752277356569),(1466,201764276387884),(1467,126457663250599),(1468,90713736257586),(1469,279808000370424894123485380652),(1470,143617668984422448746939432964),(1471,508942496182009897),(1474,508942496182009901),(1475,563012080190865453),(1477,4538430527368699109414),(1479,53331683188765),(1480,4353900032388126728239),(1481,35665710034617308832768041),(1482,2393537277658033766501095275806724),(1483,103366240567397),(1484,218256615030790),(1486,508963938873499696),(1492,14499388562457818710020),(1495,132506654851196),(1496,132506654310463),(1497,827479),(1500,125906363785366),(1502,1013431426824650909),(1503,123709890871453),(1504,869295345343062151),(1507,76471273520681237493497884),(1508,68726725025851),(1510,74357498236005667501957255),(1511,57177826205701),(1512,100617462005910),(1513,123705863905296),(1514,508966138500735047),(1516,9335079443514820132892),(1518,132506655170758),(1523,4169450606598088564777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076022,get4 s2076022 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076022 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11da20bc5f91659 0x11de2e285c1022a 0x206c193857511e9 0x182423e862c894b) (w 0x1a160c586848ea3 0x15d41e183ef0b3d 0xc4c242847d0f46 0xc4e2a3871f1036)) (q (w 0x206a1f7c523140d 0xc9e19388f50af6 0x21c23aec13b06bd 0x1214312475f8b02) (w 0x1c6c3af47b58aa6 0x7a42ac862a8ebf 0x15442845599036 0x1f462bd889e8f7f))) (q (q (w 0xa523e9c56316f5 0x11c408d47d782c6 0x2b4239843a8fb7 0x2b6142881d05c6) (w 0x2c12171c055038d 0x9fc46d44738942 0x1f862888b028fbb 0x258a311c5df0c45)) (q (w 0x177c3da47ef8bf2 0x150e0f985428f6b 0x2d2a3f9c50d16ad 0x146456f47f98bea) (w 0x201e2fd8b629003 0xa82165c5ed0595 0x16fc32d42a184fe 0x20360cc8af28cb7)))) (q (q (q (w 0x32a407c16715c9 0xc943e640cb858e 0x5645a048178bc2 0x20362f6880c9053) (w 0x6a0d1c3250345 0x1944154401b8a1e 0x24d457d87aa8553 0x17242ea82c48a1f)) (q (w 0x20f64a482d08ca3 0x15aa421c5090385 0x112c3fc456b96ea 0x6bc2bd82c509f6) (w 0x17d426080ad03d2 0x8a45a840ad8fd6 0x213e0358102908f 0x264c30582070311))) (q (q (w 0x1c7a305cae90c56 0x182c3ef48558182 0x1ca2305c3250906 0x1a52441c7130172) (w 0x198a44dc247047a 0x242439746639026 0x1f4440980ac913b 0x2acc13f85e10c0e)) (q (w 0x1fac55b40ad8982 0x147439748ad92be 0xf341c048c38e7e 0x12341488a88919f) (w 0x234e46180028523 0x207a473c89d0005 0x10bc2a385df0982 0x1d34473800309fa))))) (q (q (q (q (w 0x1faa40fc8d30006 0xc32067cab7019e 0x2892186c1bf105e 0x10bc303856d0522) (w 0xa462f3800309fa 0x123422283a3087d 0x10bc14885d1144a 0x1cf2148c5e70006)) (q (w 0xa4439d80030a02 0x119e2338786888b 0xc4a469c42f087d 0x1eac16882e5102a) (w 0x12fc26a81610b96 0x13f406088d306e2 0x177c40f834d0006 0xc4e01384450a8e))) (q (q (w 0x1c62473cb790c45 0x177c06082d1094a 0xc4e18984450a8e 0xd7c11a883f0b51) (w 0xb9438e813b11ef 0xc4c3ab82d10346 0x131400184fd004e 0x207c22285470bbe)) (q (w 0x11fc49a83c28347 0x1eac2fa831388f2 0x24d238ec1a3088a 0xb9447383c30b96) (w 0xb4413a847908fe 0x151c2ef87690f56 0x207c001871d0a16 0x68e0d18291088a)))) (q (q (q (w 0x68c38ec50b0eb5 0xf0a0d1c0030522 0x159c47a83fb08de 0x130c57a895f134a) (w 0x33e2f0827f019e 0x18ba237c5e10cc5 0x14043894567885e 0x1bc10c45018e22)) (q (w 0x12ac0a1848d154a 0x15d42d384030962 0x159c280846f04ae 0x33c14884671652) (w 0x9c1a6800309fa 0x234a013c1a3103e 0x68c0bd84bf06e2 0x7a2013c81f004e))) (q (q (w 0x33e2f088131282 0x86628a850b0f19 0x174445d85770785 0x1b2c311847908fe) (w 0x68c013844502f6 0x170c3144027903e 0x146c3b541a38ba2 0x111628d873e8523)) (q (w 0x9e01384678006 0x1ec2017c02f033d 0x6bc0f4419f8d02 0x89611281e888df) (w 0x2a5a25fc543099d 0xd5453644cf8ba2 0xc14390450185ca 0x159e08983c28a87)))))) (q (q (q (q (q (w 0x25a2bbc4a50fcd 0x122311c0250042 0xe5e1cb84fb07fe 0x2412317c5df07dd) (w 0xb94482466384ea 0x9d40ca82b28d97 0xfd61fa839a8eaf 0x1d6e2e685db0579)) (q (w 0x2b2240fc4110df9 0x1c7a473c31d067e 0xd2a47ac76105e6 0x2892484c1e303ca) (w 0x127c32a492d8932 0x34606880f88cab 0x12c2067caf7019d 0x8d4166440b8816))) (q (q (w 0x1364260852e859b 0x14cc0b0893b89ba 0x23442c981c906e2 0x204a468c24d00be) (w 0x17d413f8323009e 0x22ec17288f6809f 0x1c6a47bc6070a8e 0x142c389493f8b96)) (q (w 0xe6a4a4c1411283 0x254627984f5008e 0x2d92067c1e7019d 0x16024aac1a90bf2) (w 0x8b4278896387ee 0x18e42e9865108ae 0x193a278c5f50c6e 0x1946288864f86ee)))) (q (q (q (w 0x1fbc279882f03d1 0x282c2e8860d0c1e 0x25961a1856d13e2 0x13424bac155096d) (w 0x15bc47d44d186ee 0x25de2e2844c91f7 0x2cba4c2c18d16f9 0xf2c2a0451f8a3e)) (q (w 0x12be0a184ae8797 0x144e29a85130b19 0x13d427980470369 0xb5c09181169313) (w 0x9c39b4993814e 0x113c005839c932b 0xb5e16b8993022e 0x2da24d0ca350739))) (q (q (w 0xb5e16b86290b7e 0x54421a87f7144a 0x12cc25a815b0856 0xefc23c86090782) (w 0x28944c6877e9367 0x189429989ed0efa 0xddc06087550bc2 0x26cc391877d0a2a)) (q (w 0x5440ad842b13da 0x12cc30483bf0782 0x26ce0138479096a 0x3ac1ce87ef03d1) (w 0x166c534844d146a 0x18a431585bf0a9e 0x1fdc08a81230346 0x12cc25a83c1086a))))) (q (q (q (q (w 0x44e23c86090226 0x9c38680bd0ea9 0x12d40af87df0226 0x12cc21286091366) (w 0x2754226411388f2 0x14541bb82d70bee 0x1c3438884350fee 0x9c25984030782)) (q (w 0x44c0ab860913da 0x48e4d98479096a 0x18ac19e859d06cd 0x29c4c980eb022e) (w 0xb5c2fb8a69146a 0x18241e084350fee 0x11e425a81570966 0x17428a894c82bf))) (q (q (w 0x48c0af86f70efa 0x18244f684250226 0x9c23c84b30806 0x177c2ad41139366) (w 0x18a431581e50247 0x29a40538993022e 0x10d43fb82d70bee 0x44c2158155132a)) (q (w 0x12cc30483bf0782 0x1bba089c479096a 0x11c162413d827a 0x153c18e862a82bf) (w 0xcf62df8b6685af 0x26322adc49916b1 0x1584462459d86ee 0x11bc27d47558706)))) (q (q (q (w 0x17cc404446f8982 0x126c25c83f10fbf 0x11fc22c815d0786 0x11640ae8a4308f2) (w 0x44e24b81128fdf 0x249a462c5bf12ed 0xe5454445c98b92 0x14d449e49278af2)) (q (w 0xfd431c493d8a7a 0xff404643f597ba 0x17cc24e891e87fb 0x2f740238b50929b) (w 0x1f5e17e87d692ef 0x264e430897f16d5 0x26ce2e785db0899 0x1d8a4e6c32d1299))) (q (q (w 0xc3b749d5804e 0x234620988d093b3 0x151634a86d90a89 0x199a4f3c28504b5) (w 0xf0a333c6010bfe 0xbd41ac4a018942 0x18be2a3862e940f 0x1f7a505c4590971)) (q (w 0x92c2894a11893a 0x274c1c383ac8a27 0x28662a984dc93a7 0x1ec2515c6071175) (w 0x30c5ca4a2d890a 0x2e6251bc275016a 0xe3c2764a3b816a 0x115a51ec5ed0336))))))) (q (q (q (q (q (q (w 0x12745054a43873a 0xdcc29d879e9417 0x292607584568a77 0x294e05880bb0c95) (w 0x14c2536c51d0005 0x29be27d84f30352 0x1834307830d1511 0x28942b685270ba2)) (q (w 0x29d62d9883a861b 0x29de13f8bc11171 0x3ca53aca750c2d 0x19400640f381c2) (w 0x1eee3dd843e94ff 0x25247dc39511f5 0x2252540c09d07e6 0x92c421425984b2))) (q (q (w 0x2a261258a069087 0xfee1fb83fb089d 0x22362fb83951119 0x7ce0fd81f306bd) (w 0x1b42437c05310dd 0x29c0924a8b8982 0x2a96236811a9523 0x2aa6180853d0c3d)) (q (w 0x2dca559c27514a9 0x4e455f4ac58a42 0xbec09b835e8273 0x2b1e18c8a4e957f) (w 0x16a2564c1650961 0x1f256ac5490a52 0x23a03ec3bf0902 0x222c31a4adf8466)))) (q (q (q (w 0x82411881e89117 0x2b8e16a85a90b4e 0xdaa27fc4ff1319 0x9e44c2498d912a) (w 0x279e4f3836695cb 0x1ae60a789070d71 0x96645182591161 0x14b2451c5f912c9)) (q (w 0x12b2458c5a90ada 0x17dc47d4907962e 0x25962a4812091f7 0x27764ee8a510739) (w 0x191256fc3ff15bd 0x27d202cc05900a6 0x25dc1cd46458bf6 0xf0424349f597ba))) (q (q (w 0xfb43d287a095d7 0x103c5c74aef87e2 0x25764ae89d095e7 0x1bc62f986f10e35) (w 0x115a383c5f30e0d 0x270215bc5db056e 0x39450149c1893a 0x15cc25187de93a3)) (q (w 0x5e00b817095eb 0x113247dc52311f5 0x12aa07ec45701fa 0x17cc4d54af7880a) (w 0xa1c07382c09357 0x7d42694afd8bf6 0x4fe09f8a3895ff 0x20224dfc60d137d))))) (q (q (q (q (w 0x181c31b8a970462 0x2a5e16e82249473 0x1f2580c5110c09 0x2c0e0a8807d8012) (w 0x9601283d90701 0x169c319860f037d 0xb540ff8224837f 0x20e42da87d6844b)) (q (w 0x13e422582c487b3 0x17e429381a909be 0x13e626085308897 0x227c582c2310589) (w 0xa6a583c5f9035e 0x2392584c27f05aa 0x2abc2f18b090152 0x178c2fc84c104fe))) (q (q (w 0xf0a054c1e503ce 0x82414f41e78c1a 0x2abe2f1818109ae 0x2a455787d103d1) (w 0x1c32054c27f0982 0x10ec47549c7938e 0x152c1e0829f03d2 0x1c0c284d70736)) (q (w 0xc440f448eb8bc6 0xdfc557829f0aba 0x61447584db09ae 0x13cc44f81b3001a) (w 0x9fc26085f909ea 0xe020d9c0a90bc6 0x157440884d7030a 0x20d42ee843b077e)))) (q (q (q (w 0x178c13f84c10bf2 0x6cc2b680ad0152 0x9fc2608aae815b 0xe6a056c0ad0877) (w 0x15f458386d1008a 0x9fc26080ad035e 0x178c50240ad8366 0x17e41cc8bcc8367)) (q (w 0xc442b7855c8737 0xdfc14f84d70786 0x178c260800d133a 0x136c0c2800c8adf) (w 0x10ec0f486110ade 0x17e427b84f3035e 0xe6c05485e304fe 0x15722b7c4c1015a))) (q (q (w 0x17740d784930c42 0xf0c308843503d2 0x136c26b837f053e 0x17e421d800d030a) (w 0xe6c05485e304fe 0x2b42b783950982 0x2a4291873e8153 0x10ee21a8822815b)) (q (w 0x6141e1837f1431 0x236c344456f8bc6 0x2a4277827f15fa 0x2bf400644ef8bf2) (w 0x1a2600189c68c43 0xc3a38b730e19 0x204600187368da3 0x13be05484fd09de)))))) (q (q (q (q (q (w 0x7a423781af1609 0x208e277827f0bf2 0xc2442d88dd08dd 0x9fc2fc895b0406) (w 0x2a6a237c4ef0bc6 0x235a44fc5e30302 0x2c6c22f48d781c2 0x2172447c437111e)) (q (w 0xa7c27d82c50462 0x21e40b0818b0e46 0x1e0c38686d110fe 0xc13f85f9111e) (w 0x39c39b47838496 0x2ee23c1c0030f06 0x178c260878301ba 0x13bc054852509fa))) (q (q (w 0x235c0064783815a 0x1b4243cc27f0fba 0x236c0b0800d01d2 0x92c2f1827f053a) (w 0x2a429280ad09fa 0x2182368c78310f2 0x62c43f87170cba 0xb941ac832d14e2)) (q (w 0x178c13f84c1053e 0x1fac162465d8496 0x5840c081c30316 0x2a427e827f0bf2) (w 0xc3c1908822911f 0x223c14f865d0d12 0x9fc3c188790da2 0x92c05484fd0bc6)))) (q (q (q (w 0x2a4292872f015a 0x2b42378734815b 0xa960d782a4815b 0x13ec2be8813053d) (w 0x340c2856f054a 0x13042fc843b01d2 0x2b427785e304fe 0x13be013870c854b)) (q (w 0x92c5628325128d 0x9c05c87810e46 0x15be27785e304fe 0x27642b780270e8d) (w 0x13f443c82a50adf 0x11bc05485250a46 0x3742b742a5815a 0x148c27e82a501ce))) (q (q (w 0x2b423780a90a4a 0x23a437a40a99772 0xa9640581c7015b 0xa5436782ff0ef1) (w 0x11be36c83ca85ff 0x11a22b7c03f020d 0xa143f144698862 0x84c1e487c88afb)) (q (w 0x25fc1af835b0c3e 0x2bb4317465d943a 0x25d2317c5470242 0x177c51c4689884a) (w 0x28c431e46d18906 0xff237ac5fd0b62 0x79441443fd845e 0x133e2e184ce8e8f))))) (q (q (q (q (w 0x156a3c1c15d1415 0x128c577455b8c1a 0x156624285589047 0x2b8a1d7c515075d) (w 0xddc3dd4829844a 0x19662f086588f77 0xfd243cc5ed166d 0xcc44e543f592ee)) (q (w 0x235e2fc8a6e911f 0x234246ec5ed12b9 0x142c3ca48d18376 0x23ae285876891d3) (w 0xbd41b8866d0cf5 0x251e060872c8cdb 0x26224adc0270e81 0x25762d184f50446))) (q (q (w 0x28ca496c60d1259 0x88c27a497588f6 0x88e2f885d1106a 0x15b449686db1061) (w 0x840ec46db89fa 0x5dc2d4841f0702 0x864130854b0222 0x44627e86db0e9a)) (q (w 0x15b422583f51139 0x112e285873c87eb 0x110419587eb07ea 0x1cf21fac0030222) (w 0x27d445f446b88d6 0xc220849f08d6 0x2274423883488d7 0x15b41868a250c72)))) (q (q (q (w 0x9c23d82fe861b 0x295438546db84ea 0x4bc423c1510e2e 0xb741948117017a) (w 0x1c7413a86db1496 0x18cc343816102f6 0xf0c1c080810c1a 0x9c20c841f084a)) (q (w 0x23ac10c874d09fa 0xcfc3d283f5061a 0xc088846b0c72 0x292a08bc0070016) (w 0x211c09243298db6 0x211e13a848b017a 0x12dc22e815105fd 0xca41e188471206))) (q (q (w 0x5840bd871d04ea 0x172c1c0808109b6 0x15241358a970b7e 0x167c2d381bf1052) (w 0x9c2208007022e 0x23ac10c874d09fa 0xcfc3d283f5061a 0xc088846b0c72)) (q (w 0x8bc135808a822f 0x22e20c84010b4e 0x6fe13a802705fd 0x340df86db0acd) (w 0x5840bd817d0e3a 0xf0c47582190e9a 0x21b426d41bf8006 0x18cc2df85cb037e)))))))) (q (q (q (q (q (q (q (w 0x1b8404583c30c1a 0x18e419f8117073e 0x1d3427e842f0882 0x444235830d0432) (w 0x1ca2045c00307ea 0x6fe06081178a16 0x9409642ff8006 0x11dc52585d709b6)) (q (w 0xca616a82dd08f6 0xbfc38e85e3053d 0xf0c10c84fd0652 0xb54235830d0ae6) (w 0x22c2ba81e905b6 0x4b214fc0030222 0xbfc36d86890102 0x5840bd817d0e3a))) (q (q (w 0xcfc16e82d5053e 0xfd447582190e9a 0x15cc1e1857503d2 0x444235830d0116) (w 0x45417f40818006 0x292c23d81be825b 0x1d340bd871d025a 0xf0c2ba81e90432)) (q (w 0x1734186808b0ae6 0x11ac088808111fe 0x1c0dc412d8006 0x135c1c080210b2e) (w 0x16fc2e5812d0d0e 0xfd427e808111fe 0x11ac18682190e9a 0x22c2ba80030222)))) (q (q (q (w 0x54417f871c8103 0x12dc259845d0552 0x107c56a82690882 0xc343a680810432) (w 0x22e001811108d6 0x13640bd80c10e39 0x22c24083d5022e 0x1d3410c80810a92)) (q (w 0x13f4088846b061a 0xc28d873f0006 0x22e20c83c28103 0xcea096c0270ef9) (w 0x290a029c0cd00a6 0x3362fd800b01ce 0x6e62418325025d 0x1ca14fc3410579))) (q (q (w 0x1dba039c0090016 0x24e40e142a98102 0x17cc24e8a3485b7 0x5ec467895c85ff) (w 0xfbc26085f7030a 0x4862f185230242 0x1dfa186c137145d 0x87c2764329804e)) (q (w 0x208c25c439f842e 0x12d41e784b887df 0x10064d088c487eb 0x9c222ec57b1069) (w 0xda40ff888b1546 0x26d2138c34306da 0x171455843698b82 0x165e13f87fe88d7))))) (q (q (q (q (w 0x29ea2e6cb110019 0x284a343c45901be 0xcec358431d863a 0x82c1ee855e8677) (w 0x12ac247859087bb 0x93e1278abe891f 0x18ca358c4391385 0x171420046db8b82)) (q (w 0x1b8652986928803 0x11ba38ec3bd15d5 0x15044de446f8d2a 0x266a3a6c6d90776) (w 0x126c54c47ff8a42 0x18c422b449b872a 0x228a2fcc5f911ae 0x20d440e48478a46))) (q (q (w 0x22dc22b481d83d2 0x197632e84b090db 0x13b6108821509d9 0xe7e2f2839f06ba) (w 0x9c2445c07b0131 0x2c620a5c14b04b2 0x13aa12cca870276 0x10b42db82b3136e)) (q (w 0xcc432442718b76 0x13ae2a485a2885b 0x1d32041c20b0105 0xf044df420b92de) (w 0xb6e0c682da8b47 0x106431c82250b49 0x11fc1e1849f0ae6 0x27b42a388bb08f2)))) (q (q (q (w 0x228439848b78c0e 0x216e42d87309143 0x22ee23c860913d9 0x1cc245fcac30e61) (w 0xe6444448cf8632 0x130429181b291af 0x17c430686369273 0x26262e289fa92bb)) (q (w 0x22a61d688a90b21 0x168a4cdc27b15c9 0x85c35f499d8942 0x9d42f487a90566) (w 0x26862f98a668d7f 0xb443dc891b052d 0x9fc4e843198632 0x29dc39847b98e62))) (q (q (w 0x26d624e832a9237 0x157a15fc9e7057d 0x17943bf49b787b6 0x20439145e78bce) (w 0x22be4578730937f 0x1cda4b8c9710e61 0x27c450b49c38102 0x109a4e3c3670f9e)) (q (w 0xdfc1e1442787e2 0x225e44b871e9397 0x52a1e9c3d3084d 0x9c391414b82ae) (w 0xc761a1831c884f 0x49202bc0570e61 0x2f438549d1954a 0x281605e805693cf)))))) (q (q (q (q (q (w 0x29fa0b2c1650f91 0x2e5a427c103109e 0xcc51b4a0b8a22 0x284e13a82b1055e) (w 0x266e158899b0559 0x1c841c88bbf0969 0x246648c8730896b 0x1c8a3d3c4850f4d)) (q (w 0x1dba391c76f05f6 0x128c4044a19804e 0x104437f4a2f8af2 0x28c657883068dff) (w 0xac44cd853d0125 0x28de21084b6946b 0x170446284a90801 0x122a254c49d0803))) (q (q (w 0xef425984b902a2 0x4cc1e3448b8782 0x12e60ca8842878f 0x18a2216c32f0859) (w 0x1cc2091c62b0246 0xfdc4044317862e 0x1e862f984a30f42 0x20bc2d2854b0a59)) (q (w 0x21021f6c3ed072a 0x14b631985a50bfa 0x1b8214dc29b0e61 0x18d20ccc1990336) (w 0x2772417c575148e 0x1cc2420c3c10942 0x170446c42838506 0x1af609886bc9087)))) (q (q (q (w 0xd7c4f181ed0d85 0x1e0a0f6c2f103e6 0xc8439841f39046 0x5fe0bf87308643) (w 0x1cc20b9c1730e61 0xa7439842998532 0xb0e1618730853b 0x1cc2184c3090e61)) (q (w 0xa5c3984315862a 0x1b0e3cd8730852f 0x1cc22f0c5e10e61 0x5e439845e38bc6) (w 0x9fe13f873082f3 0x1cc2140c2810e61 0xc44398430f861e 0x5ee0bd87308623))) (q (q (w 0x1cc20c0c1810e61 0xc943984185830a 0xc8e1918730864b 0x1cc23cdc84d0e61) (w 0xa34055482390ba 0x213645c87308157 0x1cc242ec8b50e61 0x204c39842038406)) (q (w 0x22d646f87309027 0x1cc245cc8ed0e61 0x236c39848d991c2 0x2326464873091b7) (w 0x1cc2465c8cb0e61 0x1b94398486790ce 0x237e4b087308dcb 0x1cc2470c9a30e61))))) (q (q (q (q (w 0x257c39848ed934a 0x1ede3db873092bf 0x1cc24b0c9830e61 0x7f4398496d92da) (w 0x1fee3fd873083fb 0x1cc24c1c9f70e61 0x243c3984885910a 0x268e5118730921f)) (q (w 0x1cc24d2ca1f0e61 0x296c39840af815e 0x278e53e873093bb 0x1cc24fbca590e61) (w 0x27bc3984a1f95d2 0x1f763ee873093df 0x1cc2511cbc70e61 0x1fa439847998f32))) (q (q (w 0x26c64d887308fd3 0x1cc2521cbd10e61 0x2394398401b8036 0x90e121873091cb) (w 0x1cc2150c2a10e61 0x163c398418f831e 0x118e23187308b1f 0x138a0fbc1f70e61)) (q (w 0xd4398428d851a 0x7be0f78730806b 0x1cc21dcc3b90e61 0xdc398446588ca) (w 0x35e06b8730806f 0x1cc2271c7c10e61 0x196c39846578cae 0x196632c87308cb7)))) (q (q (q (w 0x1cc2320c6410e61 0x182c39847c18f9a 0x1f3640b87308c17 0x1cc240bc8ad0e61) (w 0x13c39848ad92aa 0x33e0678730809f 0x1cc24aacac70e61 0x27ec39840f381e6)) (q (w 0x227e44f873093f7 0x1cc20d9c1b30e61 0x48439840a98152 0x6e60dc87308243) (w 0x1cc22cbc5970e61 0x11ac398436986d2 0x26264c4873088d7 0x1cc249cc9390e61))) (q (q (w 0x282c39843198632 0x1cc64dd87309417 0x7224ddc4591081 0x296628e8a47849a) (w 0x1a4c1d883890c95 0x187c30086670b12 0x1d5426c46678c36 0x16441d885c30316)) (q (w 0x71c1b881610a66 0x296446a841311a2 0x160c126805f1156 0xec23aac1bb0a36) (w 0x168a453c1c7114e 0x1362455c11b0fb6 0xf362a485a9079a 0x87c1f288590f91))))))) (q (q (q (q (q (q (w 0xf9629a851317ce 0x2832289c0d71159 0x1e6415e86c3014e 0x29e2fa80d704fe) (w 0x1526140830f0531 0x2e2a42cc8cb09b5 0xb8c32548ad8b56 0x2dbc23048cb930a)) (q (w 0x1a22230c5350a7a 0x186a506c49908f6 0x16e434f4a5985f6 0x5644504a5b855e) (w 0x1834250863294cf 0x2a402b4a6f8be6 0x23144d9829c94e3 0x1914072898894ef))) (q (q (w 0xfbe24e83ee9313 0x10cc15988dd0f85 0x17b452d44338b76 0x8841654a5b832a) (w 0x1eea110ca5b065a 0x274409745198a32 0x1e0c1e78a4094f7 0x1b1c4264a41893a)) (q (w 0x2136216830a8d8f 0x29f60618a13102a 0x21c643882250b41 0x19b617a866d10c1) (w 0x206253fc3250535 0x87e2f4821b043e 0x187c30085350d81 0x164229ac61b1542)))) (q (q (q (w 0x1b0628e823b043e 0xcfa15fc7cf057d 0x8ec00a4a9782e6 0x1f3e19f87ce802b) (w 0x26420afc04502bd 0x276c26c45cb8b96 0x25ce4b988e09323 0x5fe190817f0531)) (q (w 0x12ba4edc1810531 0x7e42c644af8822 0x91e1788247052a 0x12aa54dc9130f91) (w 0xf8c3a64aa3881e 0x162e203858a955f 0x402322c4590c89 0x284a558c06501c6))) (q (q (w 0xcc3d44abf817a 0x2a8453e47a99032 0x29f617a85e904ea 0x1504255823d1739) (w 0x192434686d9080a 0x13f40b786750cfe 0x19b422189250cf6 0x186c2d985ff0c02)) (q (w 0x16ce06182f5098a 0x186c2d985b51541 0x131c43045b385ea 0x18a263c2f50cf6) (w 0x1adc32982c9095e 0x2f405a8a3b0c86 0x14de29b8511134e 0x28444a686730c55))))) (q (q (q (q (w 0xc429b45ff8906 0x1446288840f075a 0x2bfa29bc2c915ed 0xa4c3dd465383f6) (w 0x10c442f896a8ce7 0x19d60fc8293087e 0x40098393075d 0x1a4433f86af099a)) (q (w 0x16dc26884310776 0xecc1f083ae8003 0xebe192862a8727 0x28e4261861115f1) (w 0x1784150856d0f46 0x17cc49a8a1111da 0x148417143e1893a 0x10c623f87e485c7))) (q (q (w 0xa32266c7ef1329 0xddc27f85331452 0x1bc438987150e22 0x1334277865515ea) (w 0x13fe2fb8a2e89df 0x67a277c0bd09dd 0x10ea308c5df08fe 0xf0a055c7f70156)) (q (w 0x13042fb80ab0c22 0xa8c5898a950bbe 0x18463ac80ab89de 0x184410c88bb0785) (w 0x13bc055826915ae 0x2654290872f09fa 0x184656d828c8157 0x16fc40284930e25)))) (q (q (q (w 0x18a42cd81e90b3a 0x28cc08a85330346 0xa340ab8a29063e 0x182416b89ed0e22) (w 0xf0c23c84970fee 0x265405584ef017a 0x1c0a055c4cd0c22 0x68e18f81158182)) (q (w 0xa36146815713fd 0x2ac23f862b0aa6 0x1554146447f8346 0x11e4304862b0246) (w 0x13bc0d1847f0786 0x7c426680bd0156 0x120c26684488157 0x232c34940ab8156))) (q (q (w 0x18a2091c331065e 0xa6a0d1c627066a 0x13e2f0827f009e 0x1cba146c2f51005) (w 0x140c2ce43358772 0x440188b0a88f3 0x123a1d6c3b3075a 0x30c185447f906a)) (q (w 0xc2e13a8a55085a 0x125e3b280810ec5 0x91a266c4590969 0x18f4222873f0ac2) (w 0x9d4158832d0616 0x272c20a42478bd2 0xef41e084888617 0x10561168634877b)))))) (q (q (q (q (q (w 0xc662f089830631 0x13be3c287490f75 0x1e1a281c16102f2 0x15d42bd87890b0e) (w 0x216c1b085f30c6a 0x1d04281829706d2 0x42c3c285f30632 0x73c297830a8a07)) (q (w 0x8b42bd85750942 0xc2e31a86370afe 0xc2a2a9c1d90e5d 0x233c42d836306c2) (w 0x6142e785d5052e 0x140e085850311b6 0x114a2cdc7550f09 0x89c1ce836d01f6))) (q (q (w 0xcfc31a857f0af6 0xda432d831510b6 0x140c00f885d08d6 0x1e244f7859a81f7) (w 0x3fc03588a10df2 0x614014893a844f 0x21843c283710bc6 0x1d0417288a113de)) (q (w 0x17f40c2830a8053 0x17cc4f7861b0f0a 0x5843dd87848617 0xa41b1830a86db) (w 0xb942f9872f044e 0x1d0418a833f10b6 0x73c1b484148053 0xa40bc806d04a6)))) (q (q (q (w 0x17cc18a885b067e 0x5840c284ee8053 0xa601482970d86 0x233c18c8185052d) (w 0x1cdc07d85f30052 0x12740fe86368053 0x42c00f83690cb6 0x1cdc014815d08b2)) (q (w 0x11640ae85cc8053 0x1cbc372878481f7 0xa6a0fec5210a2a 0x2ba113c5e1119e) (w 0x1cdc014800d134a 0x58433381c88617 0x1b9414e872f1552 0x6c3c280bf0bc6))) (q (q (w 0x1c9410788a10f12 0xc2c172831710b6 0x10e4080804b03fa 0xa0c1138741013e) (w 0x1cdc01480fb001a 0x26ac4ae85a283fb 0x464238830b8be6 0x105618a830906c2)) (q (w 0x178c21cc9ef0f09 0x7f43f884150536 0x89c3a080af069a 0x1cdc07d800d0506) (w 0xf6c16840298052 0x1cba07dc8cf03e2 0x1a454a8789148e 0x41c2bd85750096))))) (q (q (q (q (w 0x1be442d83610c6a 0x11ac14d816102b2 0x172422985c50bb6 0x3ea0fec0e30be6) (w 0x15bc0fe40fb8bc2 0x7f639b802901c6 0xf6e1b08a97052d 0x1056397805f1359)) (q (w 0x5840ac86f907b6 0xe5a1edc361052e 0x8bc07e808d0bae 0xe64071804907fa) (w 0x1cbc02f81c481fb 0x3f4117c18b0356 0x56437c83db0f0e 0xd8414b816109c6))) (q (q (w 0x1cbc4d1878481fb 0x1d921edc5210a2a 0xf6c07e83fd8d8e 0x1cdc014800706c2) (w 0x28a07ec1fd01fe 0xa5c0b0850b06ee 0x1e140bd841488a7 0x142c14b816108a6)) (q (w 0x5841b48634882b 0x9343c481c50aea 0x142c02f8195038e 0x6740bd836c88a7) (w 0xd8c2f984530e5e 0x1e1c285841510b6 0x23843b281590df2 0x8cc463436d81c6)))) (q (q (q (w 0x6c642d81b10092 0x10562e185d90535 0xe5c27d82330119 0x58420a822f0092) (w 0x56437c81b1052e 0x1cbc541885a8093 0x146c29083db0f12 0xdb42fb83990092)) (q (w 0x38c0fe80ff01fa 0x2222024c7370052 0x216c4508b1509f2 0x1b7a046c3150612) (w 0x23414b836502c2 0x1a401e872f0a42 0x1d02046c1010096 0x3f62f085e30872))) (q (q (w 0x23607183990119 0x192c1778aa90d25 0x1e2405f80ff8166 0x1d04392820f1142) (w 0x6c6467831710b6 0x248c14080fd0531 0x70c02f81610df2 0x142c11a81950fe6)) (q (w 0x22fc505878483fb 0x1cbc13487c50f12 0x1e1c0d8836503fa 0xac4708765011a) (w 0x3f414d408d81c6 0x1cbc0ca82af04e6 0x3f62f4832d0c06 0x12c0e4823506dd))))))))) (q (q (q (q (q (q (q (q (w 0x6c60b080e30202 0x115c0c5863109f5 0xa6413985db055e 0x17dc19680e30bc6) (w 0x24620fec8c90732 0x7f43c2822f86ee 0x3f43c385e90362 0x1cba07ec08d07b6)) (q (w 0x3f607e81b18c06 0xff20fec17b0e5d 0xa4024800701fa 0xc5419f40fd8e6e) (w 0x1cdc024808d01fa 0x127401d40498052 0x1240ae84590212 0xa639b802901c6))) (q (q (w 0x56425884110ddd 0x10dc48e403b8262 0x34255838301be 0xa5a024c40f10a2) (w 0x16d430d808d85ca 0x84c0e282af02c2 0x1caa07ec04b0422 0x944177815d9142)) (q (w 0x244032806b0092 0x25e42f9804b069a 0xbbc09c82508123 0x5764bc834d02ba) (w 0x5742078b170961 0x17a401d80fd0122 0x1cdc11a872f0d72 0x2f3c4c2403b8052)))) (q (q (q (w 0x186c30f860103f2 0x58404f829705ca 0xf8c1e48a9a8123 0x12b4258860103f2) (w 0xc5c58b861b0c3e 0x27e42e806b05ca 0x63404f80910019 0x1cbc02581c9038e)) (q (w 0x17dc23584568123 0x12c4256881f091a 0x27e01f806501c6 0x27a07ec317052d) (w 0x1fcc0488065162e 0x1cbc0e4816101fa 0xa439b803b0096 0x246141829c8077))) (q (q (w 0x1c204fc5210e5d 0x27c01d407194ce 0x1bcc09c871e8077 0x27e00f806b01fa) (w 0x1c43b585f30091 0x1ee4397804b013e 0x1c64f787668093 0x12ac27185db1239)) (q (w 0x104409c871f03ee 0x4e418b871e813f 0x165c3798071013e 0x38c032803d007e) (w 0xa439b803b0092 0x12607281068077 0x187c1b885331275 0x61414b82e510c2))))) (q (q (q (q (w 0x27bc450873b0bc6 0x40406f80e3001a 0x27e20786fe80cb 0x14b40c082071161) (w 0x26ac18a8265052e 0x1234201809f0be6 0x4c40ac84ad0962 0xa439b803b00ca)) (q (w 0x254c38383188077 0x7c430380fb0e86 0xec3a085e10be6 0xee01484a70e6e) (w 0x12c2032c48d120d 0x11940ac8131013e 0x1ad403289aa813f 0x19604f817314ce))) (q (q (w 0x12341218361052d 0x1944508131095a 0xa401d8737013e 0xee07288d88053) (w 0x19620584950959 0x170404fc5d50535 0x38e00d873a81bf 0x5cc3e740fd8e7e)) (q (w 0xc28b873f0e5e 0x38c083c73b0052 0x178c1138741052e 0x23341b341398536) (w 0x41a0aec33f03d2 0x138c2c1815d0302 0x4e4140829701be 0x3f60c080fc820f)))) (q (q (q (w 0xa0406f84e302b9 0x3f43a041398272 0x138c09c81810632 0xa207ec107052e) (w 0x1a0c58941078102 0x674006413989fa 0x5ec372885901da 0xc27e81390bc6)) (q (w 0xc5446780290882 0x11941b1885b01fa 0x1104083845b01fa 0x293421440ed8052) (w 0x96c2ba887b0b4e 0x216c27e88c314ce 0xa40768003067e 0x41c07e8309062a))) (q (q (w 0x41e0ca887881db 0x118a09ccb170e71 0x3b607680fd0bea 0x1cbc07ec5210005) (w 0x163a014c02901da 0x1a439740ed88ca 0x2741f9808e80d3 0x5640f182630e8e)) (q (w 0x152c2d2408f80d6 0x5ee0ea872e82b3 0x128c49385d11449 0x18d42ca887a830b) (w 0xddc33986cc833b 0x7c607288b883ab 0x8320fbc54d0785 0x11640f9420784ca)))))) (q (q (q (q (q (w 0xaf40d0882283e7 0x1ac04a422784fe 0x374115800d00ea 0x89c45282bd01c2) (w 0xc8441187eb1172 0x1cea119c5f504fe 0xa6c2f1824393de 0x1d04377827f0466)) (q (w 0x50c54787190fd2 0x222a119c1310276 0x11d431e425b8842 0x16041e186e30256) (w 0x99c20d8421177e 0xf403c88f3012e 0x2a4453d403d8082 0x1060f2832100f2))) (q (q (w 0xc39b80e51179 0x5cc0ec84fd0e72 0x766037813104be 0x1cdc00687dd047d) (w 0x22e406e81f101e6 0x766382823303b2 0xae411389bf0271 0xa5c080844701ca)) (q (w 0x4c413f817900da 0x26fc22d42278bea 0x17d43cc810501ae 0x8fc22c8138847f) (w 0x3743cc810501ae 0x17d40988227001a 0x4dc37740f381e6 0x3ce38281d901e6)))) (q (q (q (w 0x6dc0238aab1385 0x11e2fa88d91486 0x1f7439d85050005 0x38406e8737001a) (w 0x1ce439e804701ca 0x3cc39787050466 0x11c0998718808f 0x127c12d83c281c3)) (q (w 0x8ac11686390932 0x3ce0db8a170692 0xce209cc49d1385 0x1e4190809700e6) (w 0x7663d28b1a80e7 0x1cdc03983ff07f2 0x12041e1841b0102 0x1e409c812f08f6))) (q (q (w 0x5243f583470642 0x4f4077813101e6 0x1ce023827f01c2 0x1e4190800b13a1) (w 0x46c34485a281e7 0x1e4079812b0fb6 0x17d43f583470642 0x224439b400b8016)) (q (w 0x143401e8003106a 0x2c16281ad1046 0x1cbc09e873d00e6 0x11c2fa813104fe) (w 0x35c3cc400b81c2 0x1ce42fa80e10016 0x22aa005c0470282 0xa2c3448127061e))))) (q (q (q (q (w 0x1cea01ec075093a 0x7c2e0865109ba 0x188c04b85cb0ff2 0x1cfc24e80890afe) (w 0x7200fc7eb144e 0x18f40538adf04de 0x7c4118835024a 0x2efc5918a270aba)) (q (w 0x1fac3a0803d08f6 0x1d4020807d0372 0x127407380e9001a 0x1ce42fa813d1386) (w 0x4c402381410016 0x11c0998719069a 0x1c6409987048017 0x10413f8a14803f))) (q (q (w 0x127400f8705027a 0xf609889c301ca 0x394023ca8f0e71 0x1f601e804680e7) (w 0x49456083471549 0x243c38e8023164a 0x144c411865701be 0x1f406e87e913ae)) (q (w 0x2c054813104fe 0x1c62011c03d00e6 0x1f639c80738276 0x1d02011c023007a) (w 0x227439d860b0c9e 0x8c01a873f0152 0xfb41e1403d8016 0x1e9458e82671636)))) (q (q (q (w 0x24b42b6849d136a 0xd409e803d1386 0x1c14098800b0046 0x1ce200fc047003e) (w 0xf3c2d7803d951a 0x1c74236887d090e 0x195c01b87e30f3a 0xd4098807d0fd2)) (q (w 0x7944728a4303de 0x2e00580231172 0x2c08284591385 0x2e0988023003e) (w 0x3409b806b0ddd 0x153c1d7401f8e32 0xb9414d40238906 0x9fc027872f1266))) (q (q (w 0xde3a085e10016 0x287c4d880cf0311 0xc9424189f70046 0x277422440238892) (w 0x3bc011873900ae 0xdc39f872f004e 0xa240f440238e82 0x1e6c1dc81730986)) (q (w 0x10dc46c80351026 0x1f2c433800d01ce 0x9c39b85fb0046 0x8e13f87410bc2) (w 0x1ec4476874f05a1 0xd62f085f50fd6 0x250c16884a103ed 0x17844af8af50fd6))))))) (q (q (q (q (q (q (w 0x13e303883c806f 0x1c2202cc0590761 0xefc3d3407d86ae 0x218417282988113) (w 0x134c149835a812f 0x272434c896b03c2 0x5ac1bb89a70816 0xa438240a784ea)) (q (w 0x35e2e782b6819f 0x210206fc5f31339 0x178453f40e18be6 0x3ce22c8a4081cf) (w 0x63a08dc5e90569 0x177c31741278052 0x4de30387068267 0x33209cc27f053d))) (q (q (w 0x17cc4dd40cd886e 0x63e2f487a88313 0x216200ac5090029 0x1c04741ad8bc6) (w 0x6e628a8968811f 0x12a20f7c5bf0801 0x17c41f542278be6 0x8fe19f830a8457)) (q (w 0x21b212dc5ab0de9 0x53442742638be2 0x9be28a839284cf 0x1cba138c5ad04e1) (w 0x97c397425d84ba 0x986130872e84bf 0x1cba0bac1750e5d 0x94c397417382e6)))) (q (q (q (w 0x9a6134872e84a7 0x1cba141c5290e5d 0x149c39742898a4a 0x9ae135872e8517) (w 0x1cba12bc2570e5d 0x1bc397425584aa 0x1b6036872e80df 0x1cba033c0670e5d)) (q (w 0x684397417982f2 0x6960d2872e8343 0x1cba0d5c1ab0e5d 0x5dc39741a98352) (w 0x5f60be872e82ef 0x1cba0e6c1cd0e5d 0x69c39741cb8396 0x7460e8872e834f))) (q (q (w 0x1cba0e7c1cf0e5d 0x74c39741d783ae 0x6d60dd81b483a7 0x14c20dbc1bb036d) (w 0x6ec297429f8376 0xad62c188d08377 0x136a15bc1610531 0x5b215cc5e303fa)) (q (w 0x2ec33f80bd00ae 0x21841dd87bb0ca6 0x145426289a712fa 0xafe1a182be858b) (w 0xbbe2fa88f90579 0xae2184c2290369 0x28241d642b98506 0x5a405282fb018a))))) (q (q (q (q (w 0x1eec4b7883b10c2 0x2182052c53f06ee 0x5a61bb87bb0526 0x12c41f189130cb9) (w 0xc3e4de84948617 0x74a18cc30b0959 0x188219cc26102ee 0x17ec5aa435780da)) (q (w 0x280c2ea826286c3 0xa2a1b1cb3f14e6 0x174427984fb036a 0x5fa0daca250ada) (w 0xe120bfc5d50b82 0x2b821b6c609063e 0x95c0f4436f887a 0x59c28c438584c2))) (q (q (w 0xe5e2f68abe8727 0x162a1d6c1a91165 0xe404c43af8ac6 0x117431b4039813a) (w 0x3a415d409d8c72 0xbc45c243b9834e 0xf6e0d483608793 0x15842dc898712b1)) (q (w 0x6542f682cb0d3e 0xfae1a189728597 0xa5a1f6c26b0079 0x6a41ab43f382f2) (w 0xb042be81d686af 0x6840f442c18576 0x1b9c3f582850576 0xebe1d786b687f3)))) (q (q (q (w 0x75a1fec1fd13c5 0x20821ffc1a90516 0x1dc04744018a2e 0x3741438a0280ef) (w 0x734048800c811f 0x277a0e6c06900da 0x1046120893103c2 0x106e17582f91309)) (q (w 0x62c0ca8b510f0d 0x5ee160817a8843 0x89615e822503a1 0xaf2160c5f311cd) (w 0xd0c13f891b138e 0x216c0d081388853 0xf3c4174139862a 0x153402786251026))) (q (q (w 0x28e221cc5e10c0e 0x128423e87a308ee 0x28ac261443d8be6 0xf0c2ba8a6e888f) (w 0x2bd42f984391026 0x115e060872088a7 0xb0457a87ab1666 0x18aa22eca2b08a6)) (q (w 0x29bc1e1854d10e2 0x2bd42f9856d0516 0x1196407873a88c7 0x11e405189d3141d) (w 0x15dc22b40a3897a 0x1b2c231446b8872 0x9d422b84850fce 0x10e43b9846b0ec2)))))) (q (q (q (q (q (w 0x5cc19f44578be6 0xee61a183b888c7 0xa62235ca6f0785 0x175418a846d82e6) (w 0x128c31989ab03de 0xbba238c5f30ae6 0xa5a177c5750342 0x124a231c36708c6)) (q (w 0x11b223ac28b034a 0x1e8419f80570bb6 0x17842f9871b0de2 0xa8414c446d919e) (w 0x3040fe881308ef 0x68a242c5df069a 0x121e1a5890905aa 0x2b4a249c19510ad))) (q (q (w 0xe1426a875315ae 0x8744f682d90ba2 0x87614185df0a8e 0x95c25d89f30b41) (w 0x95e145857108ea 0xf0c3d183d114f1 0x1fbc32281130966 0x28e42e2894d08b2)) (q (w 0x12742f984ff15f6 0xfcc3e0800c8227 0x291448186d685b3 0x16a21e8c4590312) (w 0x1266141854b04c2 0x1064245449f8656 0xa0c0fe84d88917 0x127417f8a648953)))) (q (q (q (w 0x16fc36d42ff8be6 0x134e05c85428967 0x15b44c588310445 0x37c07983c28447) (w 0x7a40bb886489ab 0x170430783c30af6 0x130431b895d0c72 0x216c12e836689b3)) (q (w 0x18e4307857b03d2 0x1dc11f44dd8c6e 0x3cc35883c30856 0x12740f984590f06) (w 0x60c1bf884280ef 0x7cc26a41838aae 0xdfe0ab8b1c847f 0x7ce0f981890785))) (q (q (w 0xfc3d783390e21 0x2d0c2cc85610706 0x28344ba8a6f08e6 0x14cc23c403f893a) (w 0x3cc0f943398e22 0x289c0f386368857 0x297a0f3c5f3093a 0x10642b985a702b2)) (q (w 0x158406381d882b3 0x88424982ad0706 0x263226ac49d032a 0x21ec04544e382ae) (w 0x24b414582691316 0x10c58d408b8ada 0x1e942f881b509f6 0x127451285d10ada))))) (q (q (q (q (w 0x6d62a885a48087 0x10c1ca83c3083e 0x3a40af8b1a8087 0x297c0c184ef801a) (w 0x17544da85510b52 0x127444980cd0ba6 0x289c1e1841f0bea 0x1cb20c1c55b0686)) (q (w 0x5cc1a040b7816e 0x9a409c83670f36 0x13e61e683c28683 0x8d404d83d30129) (w 0xf4e2b08a9f0a0e 0x177c2aa817709ad 0x140e036800c82ef 0x21f404a406980d2))) (q (q (w 0x154c0eb82051502 0x1e6a04ac06f04be 0x22e440981d782e6 0x17842f980e511b2) (w 0x14163ea835a840b 0x141e2f280bd0e25 0x3a60d380e90b2d 0x69e2f0832303ad)) (q (w 0xaf40d088130535 0x1cfa0d0c1a70fd6 0x2a041e141a7905a 0x1564037825f00f2) (w 0x78c0988073007a 0xfe439a81a703ca 0x1ce406f873301ca 0x16cc3b34079932a)))) (q (q (q (w 0x1d843b6876b0ca2 0x1d042d9852a83af 0x69c098803d012a 0x75c39a80e507f2) (w 0x1df204ac73900f2 0x75e00184c70b66 0x2a544ec8741152a 0x1e603c80950e72)) (q (w 0x1b41f981ff0aa5 0x14ac08c80af001a 0x7940b985e30cae 0x7c401d80e913f6) (w 0x1ccc04ac5f301ca 0x1d8a057c07901be 0x20b43c041198006 0x46400587390006))) (q (q (w 0x2a5403c80af13b2 0x1cd454781a680f3 0x1d0203cc0790e72 0x226c1dd40af83ae) (w 0x7961a8839683af 0x7fe1968353091d 0x69c39f840f157e 0x2a542f984410bd2)) (q (w 0x69e03c87350c0e 0x29f215ec32d157d 0x3bc3a08323898e 0x69c39a8441072f) (w 0x1afa0d3c73900f2 0x31c19783530716 0x20540828abf016a 0x30c207813103ca)))))))) (q (q (q (q (q (q (q (w 0xc3bf8781105a 0x1ce454a89d90bd2 0x1e603c81a708b6 0x103c30385f303fd) (w 0x2ac41f9800c834f 0x1c6437783250f9a 0x2ae441681310276 0x18ca0f2c73f0e82)) (q (w 0x1bc1e981fd06d2 0x4c439e86ef0e76 0x103c55184b1091a 0x1cfc31d89ef0be6) (w 0x2a54001873703ca 0x1e639c873500f2 0x1e40f2c0471059 0x17f430d40798e7e))) (q (q (w 0x7fe19683510c6e 0x113203cc0790e69 0x18e42e98a3f13ca 0x1ce21c5c5f30c6e) (w 0xc44223407980f2 0x10d415087a30bba 0x81421c83c30942 0x17cc3038af50bc2)) (q (w 0x9ac0378552840b 0x1d9c379828303fa 0x28e4d380a28623 0x2ccc3d587671092) (w 0x184c2c187690e3e 0x12b45bb891c87a7 0x189c3e385c506c2 0x2514196835b05ca)))) (q (q (q (w 0x181c07283f90a9e 0xf4a223caf50be6 0x111c3b485e50816 0x260433a444795ea) (w 0x12f423c837709a2 0x102c2528a2b0efa 0x179c4ea877f084e 0x3040018583088e)) (q (w 0x16cc2638766884f 0xbd418c44478eda 0x109e21383198e82 0x8144ea88b50069) (w 0x195c393403592be 0x7c401d833502e6 0x1cc201dc5f30622 0xee31d803b06ee))) (q (q (w 0x1c8c037814d0215 0x18ec01d86f708b6 0x12b418582e505f6 0x1e421380350e82) (w 0x27bc18840358006 0x15dc59885688077 0x1ccc07283f900e6 0x1b52188c73715ea)) (q (w 0x21841e5816f0cf2 0x19ec26380c30886 0xfe40f5874105ea 0x111c057858301ca) (w 0x1d04119803a815f 0xd40a18311015e 0x127a01ac0790006 0x27ac258848d0806))))) (q (q (q (q (w 0x86451584a5022e 0x19b4474403b91d6 0xff427e803b015f 0xc4201dc21911d6) (w 0xff401d80af004e 0xd427e821911d6 0x295c1e1403580f2 0x10f4135806f029a)) (q (w 0x160c05387270df6 0xee57a86130546 0xea057c28311ed 0xee06080af0c76) (w 0x160c01d80a70ef9 0xee05786130006 0x102c051c3770145 0xec102877f0efa))) (q (q (w 0x17a42c18613015e 0x7f432b403b8006 0xd7440687290f1a 0x1d3434a820f0662) (w 0xf8c18582fb13de 0x287425884ad12fe 0xec18c87411592 0xee01a80790b06)) (q (w 0x21c42ba881b00e5 0x17cc14185471456 0x192c46e873c8287 0x2afc05a84c903c2) (w 0x30c0b581b90f76 0xc0a182750e76 0x1e439b81438bd2 0xee01a803b0006)))) (q (q (q (w 0xec0b7c2050e6d 0xd201dc00300f2 0x81601d8003072e 0x6b414b83711371) (w 0x1cec0d6c28303fa 0x14cc1b884a88467 0x8ce4f782328623 0x1d021cbc9ef0ef9)) (q (w 0x1e401d82050466 0xcb449f83c28077 0x284c3da847d0ea6 0x30440a811702c2) (w 0x9c30384fd0bd2 0x86451582e50f56 0x5be077802702de 0x5bc474866d0359))) (q (q (w 0xd401d84fd0432 0x15dc38c403580f2 0x141c1e28af507a6 0x1cdc57a80e10786) (w 0x29c273403b8006 0x50c3098583015e 0x29c05e870c814f 0x117c03c80c10076)) (q (w 0xf0a01dc0350006 0x2bd407080a78872 0x28c09641438be6 0x1dfc0a080af0816) (w 0xec0a185e70e1a 0x117c03c85830c26 0xc6201dc0350006 0x28e01d8035008e)))))) (q (q (q (q (q (w 0x269c4de83110ecd 0x2b24001849512de 0x2be25884ad07c6 0xb9405783350485) (w 0x1c22057c4ad0616 0x2bc096c1410016 0xc4438840af8e82 0x12544b789a7137a)) (q (w 0x82c032416f8006 0xc2c1816f00a6 0x12b41f18a1d1592 0x2bc3a080470962) (w 0xd403c803b0146 0x27ac24688fe8077 0xf3c08b84991052 0x28ac57a83c30f6a))) (q (q (w 0x86427e86070f56 0x1dfa032c0e10be6 0x23a44ad80650a16 0x19610c84fd0cda) (w 0xa62051c3fd0431 0x223c06384510bb6 0xc2c3a682e50d2a 0x2874258848d07c6)) (q (w 0x25fc2f184ad1592 0x23a405188eb008e 0x14542c185f30286 0x86422f806503fa) (w 0x45e2858328815f 0xabc13983a9012d 0x1a54198835d0422 0x287425883e30e9a)))) (q (q (q (w 0x25244bf84ad1592 0x45c47480a311d6 0x7f42f180af0bce 0xec10c851500ca) (w 0x1e42c1803508be 0x31c4d786dc806b 0x27a409f805d091a 0x1762d888dc8077)) (q (w 0x1afa01ac0350e69 0xcbc0f0884d1332 0x2acc17a81ed06b6 0xd601a873880cb) (w 0x4c41ad80e511e9 0x1b441f7832d07f6 0x12744e0894d1422 0xd6a03cc4590be6))) (q (q (w 0x4c40a8832d0d9e 0x3942ed81090fb2 0x116424e876d0c8a 0x121a04bc68700d2) (w 0x7bc2bf83fb01ca 0x27044a68a1100f2 0x127422c80970c0e 0x1b443da86e280f3)) (q (w 0x1e439b40a38c0e 0x1caa03cc0350102 0x28c1f7832d059e 0x11642f989c1129a) (w 0x121a057c0c10e82 0x253450881ef0afe 0x116424e86071382 0xa8c0578741022f))))) (q (q (q (q (w 0x4fe4ca8740815f 0x1e601a8079015e 0x7bc51c80c115cd 0x1de424e85f308b2) (w 0xd425380790552 0x5445af873280f3 0x2be343806908b2 0x1a422c80490e3d)) (q (w 0x12606080af0d0e 0x5ac43b85fd048d 0x288419786bf0e7e 0x1940988103018e) (w 0x1cf405a82750be6 0x1a1c22c80690092 0xd44e180c3093a 0x3041c8404980f2))) (q (q (w 0x14d2057c45916be 0x31c08d8a21042e 0x116406188150206 0x22f20b7c27500d2) (w 0x1a3a0d6c68700d2 0x85c0cd81ed9476 0x6b4063811b1442 0xe440b782fd05da)) (q (w 0x1a405787610182 0xaa43ba87770d0e 0x12601a80790092 0x284424183f1096d) (w 0x1c5a03cc49d1382 0x12413e40af816e 0x2de20683328093 0x45c1fb81fd14ed)))) (q (q (q (w 0x1d0404a89c11422 0x25624e84590312 0x1bac0d18a930c4d 0x204c2428131046a) (w 0xfc41ad83590c0a 0xcb42b08a9f0462 0x27044a68a110bc2 0x129c38b86a10c0e)) (q (w 0x740414117893a 0xf1c11a86270132 0xd6c1ac88130262 0xcb454f823107e2) (w 0x253450885e10ff6 0x1d0400ec6071382 0x1c52041ca95022e 0x760418797003a))) (q (q (w 0x8c431384850671 0x181c4a68a110bc2 0x127425387170d42 0x2660b082968107) (w 0x11da08bc4bd09a2 0x11e405c8bd903fa 0x17843d886270a66 0x1d0424e84a70c0e)) (q (w 0x25400e82e50106 0x12401a813f0e7a 0x2cf4281810a803b 0x1a1c38c845902a2) (w 0x1b43fe4083893a 0x93c5e9810b020a 0x1cfc22c80810106 0xf0a036c035003a))))))) (q (q (q (q (q (w 0xe404d807b010e 0xe603380df1646 0x10d41ce85671491 0x17cc1e083bf0c1a) (w 0x20e51b83c280cf 0x16c44e788dd01fd 0x1cea043c0bf0b6a 0x1cfc401873307fa)) (q (w 0xecc1bc8004812b 0xac408780f50cd2 0x2f2413c82d30b12 0x1606489130c02) (w 0x2034347838700b1 0x97c12a81e880b3 0x7f42f185490072 0x1bba01cc73b0dde))) (q (q (w 0x101c2c8409b82aa 0x14ec48987d31536 0x163427282b2817f 0x20e429e85b504b6) (w 0xcbc19685e9017e 0x101c02c40bf8662 0x3d635986ee80b3 0x3fe1af80f1017d)) (q (w 0xf7c5df80670105 0x127439e80ff03ae 0x14ec15189130be6 0x1acc04d80f5065e) (w 0x26c4018039152a 0xe638280950d66 0x2f2400285851479 0x1402c8a9a800b)))) (q (q (q (w 0xd6c5c3853b0172 0xd6411e85e90192 0x1c1404a80390e7a 0x2e438c873f152a) (w 0x6c3c640058e0a 0x10fa01cc769066a 0xe7c2c885b70742 0xd3c34585651722)) (q (w 0x179417582f906a2 0x1ccc19a873a80b3 0xe617280390b0e 0x1dac19a81170f1d) (w 0xb9454a80390f26 0x19e52981e08073 0x1b82041c35110de 0xab204ac12910de))) (q (q (w 0x20c04a80f10332 0xe439e82f905d6 0xd7440686e08073 0xe439f408390de) (w 0xd40368705000a 0xd44e1801d0092 0x4c428240058e6a 0x3943228b5f0bb6)) (q (w 0x1274343806908b2 0x28e200ec27d0be6 0x7bc3a080398626 0x1262f9849d08b2) (w 0x24d42ff843d03ed 0x2f402487170e06 0xd4002801d0182 0x18aa00ec13f0be6))))) (q (q (q (q (w 0x12657a854f15f6 0xf0c0f482dd0fed 0x2bd421880490aea 0x2ef2024c94d1422) (w 0x11640c483d10916 0x1243a0406d893a 0x1400e809585ca 0x197a00ec13f006a)) (q (w 0x1401a871f00da 0x26e00e80c10c26 0x122c2ed88990739 0x9f422c86451532) (w 0x127400e8613000a 0xe2a07ac5f3006a 0x12740408459057a 0xaf40f340ff8bd2))) (q (q (w 0x1c0c0328131163a 0x2f405a80ff0e26 0x30c07a809b0bd2 0xd424e8081000a) (w 0x20439b801d0182 0x143c1f0401d806a 0x1d02032c5f30eda 0x2bec10e409b91da)) (q (w 0xd43a083e115ea 0x1c9a07ac01d000a 0xae41ad82fb13de 0xfd4522813107aa) (w 0xbfc1e185d7083e 0x1b41c5848b065a 0x7400284590312 0x3d43098035093a)))) (q (q (q (w 0x154403f820c81ff 0x18dc0b9860d0786 0x17cc24e8a2711fe 0x15d4170834a80ff) (w 0x10d423d8a6f1496 0x298a082c5f3093a 0x7f41e683c30832 0xc8403f410f8506)) (q (w 0xd6c38c832d022f 0x1c1404682610172 0x1ccc4da81730016 0x3fc00e8005006a) (w 0x157c2b985a4811b 0x3fe07f870482df 0x1094087816f0785 0x4c409e8235163a))) (q (w 0xcb4082835b06b2 0x43e2f9849d11fe 0x43c1308909022d 0x7400280b90e32) (w 0x2341518613006a 0x87c0ff01ea 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17282033001073361721412103252881080360),(1,852055),(2,131956831944744),(5,100609676443681),(10,508963388110790697),(11,1315106070263595045),(13,68727060865076),(14,1035933471773990952),(15,47153752326257964072050721),(17,824226905892225049),(18,1613965),(19,2072663),(20,12953264180),(23,10847144912193109417993),(26,126458871152680),(27,9335137987017347358772),(28,9335160520961959928030),(29,7969961770943525363729),(30,123154966519841),(31,12103631555707196606477777925884153598827574794933052876587032),(32,6383294111765681545268),(33,40047821158502568039735887155843940525),(35,123155503390753),(36,1139543211977138364),(39,139104597156028),(40,3837138962656239214599),(41,224853819129881),(43,8412152194057900466201),(44,309519165813135855830528663606),(46,4538367473122336456711),(50,596755108945871358279897497652),(51,2398360486598288809990),(52,84122438541352),(54,76171219002316789793398937),(55,84122371432488),(56,1026920778987651124),(57,85768417058849),(59,8855477610603995472025),(60,76473413563732299667996829),(62,6715299443305320292406),(63,4888617852484504407102817441316904),(64,1843287),(65,2109625634075198738669025337016345),(66,468400752277250055),(67,309522188459730810220719824925),(68,9334975827192111579276),(69,1085494518890373160),(70,8486470653383757185064),(71,106115154256019),(72,134151425646644),(73,8389492787),(74,1085491219683835965),(75,5111724358123307434413376739385384),(76,12616892453),(77,1085489568268910644),(78,1108012516825874604),(79,138005085388852),(81,1139545961024725149),(82,309516445619334236874125680664),(83,9335160519311148826676),(84,127008962437172),(85,139103321989175),(86,1080969473349263401),(87,1134992878205894709),(91,2361467000100808409132),(95,2743293850932572043711632386641702459755855894),(100,531458844581371923),(101,158475367860924585164148883460),(102,8486502191234995904659),(103,12952436760),(104,391843406298685448),(106,1278005),(107,8191322751510859112615),(108,688330328327469298499432153106),(111,131956832166103),(112,126458535805143),(113,125352715100212),(115,139100167577652),(116,968374534258720808),(118,1035934029449527348),(121,1013428127417245849),(122,8486470653387716698152),(125,139101979811892),(126,712745),(127,8486470653383757070360),(130,596755109093548899163058913437),(131,4058752127205888040982),(135,8486470653383757234216),(136,132506252058729),(137,1139537714418999449),(138,85772107948056),(140,117659958837302),(141,30240126844950),(144,596759038729724023150615117876),(145,2109531550027491840501742693400580),(147,8892330548751776514072),(148,508942495712141344),(150,5608247083309310836769),(153,1139543212379906269),(155,1139536614706045121),(156,9076667382909312073768),(158,79169199546393),(159,1753212),(161,9335137995265563877428),(163,88520953921552),(164,855784546461073558),(165,9076879071883679948957),(169,7121298999746992775313),(172,72846267147479041594204201),(174,9224480028478599020716),(175,9076694405056833142919),(178,37782252641724884092043308),(180,68726456885301),(181,454899300049502253),(185,95118829191208),(186,95118829854760),(187,9335097462319832473640),(188,90718635196456),(189,74357498019799896817729576),(190,125905155432488),(191,1130498624762978356),(192,125905692565556),(193,596756620472184346883260809257),(194,1085495069049020623),(195,1139543212447031489),(199,34088551882759),(200,31131979875570177766735876),(206,619044377472999064940231270432),(207,1139544861647274177),(208,76473634987688486737707048),(210,127005338427432),(211,626462643810639293767379050529),(212,127005875298344),(213,127004801294376),(216,106115489857576),(217,8892375604550803234868),(218,8892402614602286104749),(219,1035923583015108649),(220,884837),(221,131957033582633),(223,126454307037237),(229,128104313167912),(230,9003060530805272379432),(231,792724804889280552),(232,1044931881714614312),(233,8560081975006121230376),(234,57181383073833),(236,8781663611062125641878),(239,174826644299830),(242,1008889886998798401),(243,1085491219684491454),(246,261237918532993030),(248,968374536742576180),(249,8486515702033743880345),(254,125905154768936),(255,9076797952106214973473),(257,134152365383732),(259,72846488364282292471103628),(268,15436906601),(271,61026586763311),(272,8190822799717834350633),(273,1130536013192290512),(274,609136623999638260204197675048),(275,1103508367644229847),(277,8560329705974331129990),(279,103361073160244),(287,8855473107004368101529),(289,15301845044),(296,33852284393686771224117264),(297,106114751782952),(298,97318524297256),(299,609139345632222825828131045416),(300,240186664340777326050155962372),(302,106114751766568),(304,132503030833192),(305,619039843300095640392799936662),(307,7969700589106730516625),(308,132504104607784),(309,132503030603816),(310,33853944789827131569438764),(311,55530639360008),(312,609133602643964089856338354214),(318,1245237),(319,12282388532),(320,12550823988),(321,132506789388328),(324,128108608659496),(325,132506789404712),(326,563012082606809141),(328,131953610006582),(331,12617809972),(332,1098981675118133300),(333,134153036513332),(334,134152365310004),(335,131957033566249),(336,1139532764401786932),(338,72542633411228370127364134),(339,391858251249393671),(340,123709420994624),(341,9335160520961288839390),(342,34088551759894),(346,9003042494414315659281),(347,1098981675117215781),(349,104465886920854),(350,860252405785616437),(351,9076883578232086429879),(352,1139543211305869501),(353,95118292983860),(354,37782658542156499128975385),(356,57180980633668),(357,619037122958247132054658932777),(358,869298092913451057),(360,139104597409980),(363,1139543211641413805),(364,1098981672164425768),(365,35667148849124362691092516),(367,9335097462319832735908),(369,26391030841351),(375,1085471976083284008),(379,292758717542432797),(386,123705863938112),(387,37478951172067865758367772),(388,860287595594170409),(389,4612122919822407729184),(390,292768063391244305),(391,4612172459419718238284),(394,106115557072948),(395,106115556941876),(397,405366852047486982),(398,1139544859096834221),(400,103915459944500),(401,37782104995702055658389528),(402,139100905775156),(403,1139537712002818205),(405,132506050814124),(413,3763523143490420809734),(414,134702926586022),(415,12953575596),(416,74357941002881289855336488),(427,69823399006939383589814312),(432,968374537145335961),(433,571995401465803549811668099222),(436,16845668404),(438,1139544860841746589),(439,463926292526833705),(442,508963939276308557),(446,468429893160738821),(447,8892344075503711821981),(450,132503634845736),(454,12684599387),(457,6778429481),(459,1026938371173957684),(461,8560329705974398378119),(470,1040437629077045288),(471,119687825592454887928184908),(475,2028401911310838193864330094723078),(476,968380035038765096),(477,224306412503116),(478,123160135065756),(484,508942496181952557),(485,13429734148748914237484),(488,8892366595152122929305),(492,4612194960922965811241),(493,8523364136590958075944),(494,138554371768461),(498,20771479603946580021890959803962196009),(501,968380035038740532),(502,8892339547155676332065),(503,1013428677844263072),(505,103363018915880),(511,8892371075659052679208),(512,454892702644117542),(516,8389099579),(517,6510190624),(520,122105861505443157737021478),(522,15235252276),(523,8781695141205171814550),(525,309504657116664303963546468356),(528,72846230249426263531135015),(532,9076883557890785730612),(533,1035951623783325849),(534,1751935993403334700),(537,19608222563471558847637949383503446020),(540,1139545961829867572),(541,76473634987712128990503090),(545,68723503702052),(546,1966185),(548,1278104),(549,1884265),(551,999917878962077846),(553,1139543211305836596),(554,3285287),(555,626470506182456901486845100096),(558,1139543212245573696),(560,309519165997400627436425879556),(561,869298093987102760),(562,1026877343580725289),(563,1966167),(564,68725785714714),(565,130856313798860),(566,5131984484808244527118305060093977),(567,33853944789815585354924076),(568,596756620140142961253740347432),(569,120410953269398),(570,9076883578784056729640),(575,4989943232307858710957149676765232),(581,76171218979797142456623257),(583,619044375590868149092443881520),(584,88520954478620),(585,35667370430758767011749929),(586,427891448395448396),(587,117659958771766),(589,8523409190181364228249),(594,1139543209560957085),(599,53332622712849),(601,16443621598),(602,557140121031331022552951160860),(604,4169428067157797052452),(607,20605305822063862181305002000046735396),(611,68726255263797),(614,557140120994437534405532057628),(615,1139535515060002990),(617,1013415480079679513),(618,557138001795125442408457101353),(620,609136625549371952170599432232),(622,74357461301966980956717096),(623,1071984270166614182),(625,8301904132362797957277),(627,125354526933045),(629,72846562326921515114274992),(630,4353900032386247565359),(631,4990029900503500637996551035306116),(632,8855437072708113195158),(636,72846340952475784269136036),(639,139103724822735),(640,42041906573280111658965842854001745953),(647,1139545961830064353),(648,18777556473201941632664912403980427268),(655,508967237542346793),(662,74357830308921993313255549),(666,2535580993041180173232057266511876),(667,57181114851396),(669,8389533773),(671,8389435469),(674,37480722248663321169739820),(681,1044931881580167208),(691,75566055071188231870718099),(693,4095636594410358423596),(699,1139543210634698909),(707,68727060881509),(752,16980549684),(753,16443547700),(757,100066028355638),(759,391858251249369095),(764,39881525674734889878969592007154393238),(767,1139540463198068893),(776,9335137981520124510261),(782,76473561110662192471441564),(789,139104060407996),(796,15973728446),(799,213856219611140),(800,139099228053556),(801,216055242866692),(802,8302034750498168823961),(803,1076464776828543126),(804,213858904293420),(805,222652312633348),(806,224851335888900),(808,8389533797),(810,139103724904655),(812,1139532763730575412),(813,16577232948),(817,454896551404675113),(818,3350807),(821,2292169807571370176393482675994628),(822,1044961016020475957),(823,508966138500735024),(824,3318049),(827,2400521),(828,3252517),(829,68726725025845),(831,3350821),(832,139103724642493),(834,1044962114592628775),(835,123709487784083),(836,8892344075504718160017),(837,283758665985802284),(839,217707194990636),(842,224854020571180),(843,139103120662711),(845,288265014660677676),(848,5608368697541545656344),(849,3187007),(853,288265014861987879),(854,33853944789819433645621292),(856,8523395679932774555780),(860,106114684526745),(861,137455128600766),(862,869299194304012321),(863,255033179546553311831286497284),(864,4169324478868675223593),(866,19647369106213181461676036),(868,1139544861244244125),(870,3837377668281373466665),(875,1085491219885859022),(884,563012082606809105),(886,468427692124217361),(888,1139536614236217537),(913,7896071240446439505981),(930,1139543212782575799),(933,130307094978766),(934,123315045791168742289932332),(936,9335151509363181977757),(938,1108011409998159889),(939,4353895502397200211990),(941,116011228913830),(942,436884902009765917),(943,9335160518762198188206),(973,1098981675453677620),(975,8389492804),(978,15973728467),(981,139104396026076),(982,1013428677844287638),(985,9297861653860683423776),(986,1139548160047816861),(987,139102986403892),(989,6980149284),(990,106113677860892),(991,508960088904769543),(993,3172948079714691497988),(996,3320765255823988736044),(998,139098758209588),(1000,1044962122512392367),(1003,562979093835259945),(1004,104465887019158),(1007,139104194642135),(1008,62129185644621),(1009,105015844151461),(1011,1139543210634739869),(1013,12819292332),(1014,8412399913481976782872),(1017,463901001410486280),(1018,116010759012502),(1020,1126030763625996460),(1023,43985163067417),(1024,56631627259945),(1025,68727060865084),(1027,8191327264456335212694),(1028,139104731644126),(1029,83572547723273),(1030,468430989786751023),(1031,463926290647785513),(1032,1753192),(1033,139100905914420),(1034,32989040255012),(1035,1139543212379529268),(1036,531458844581601318),(1037,139100905914525),(1038,73752998410183410258919596),(1040,3837377660034230853670),(1041,103915527053364),(1042,1085473625350602909),(1043,125357211033664),(1045,8855464076159572877366),(1046,7584096288),(1048,1085498367650955437),(1049,9298244508218461790415),(1050,16845750444),(1051,562985691106377760),(1053,827474),(1055,14026547232),(1057,1130533264211607716),(1058,16845873277),(1059,1085494519158808759),(1060,125356539945014),(1061,68727664689229),(1062,247607655226182268162763169796),(1065,508960088904769561),(1066,100066027552821),(1071,8389287996),(1072,8389165116),(1073,62129185620038),(1076,288265014862004268),(1077,14966595681),(1080,76473634974207928319148221),(1081,8523260544995784310824),(1082,4868332964280174423327107244474504),(1085,1085498367650930864),(1086,13825794191),(1087,508933148923707417),(1088,468400752277372953),(1089,126454307422310),(1090,869282692502618128),(1091,508963937195270152),(1094,8523409190731657134287),(1098,106115557081245),(1099,68009198616287243846205468),(1103,8449626711987856973876),(1104,132504104468532),(1105,1085495069048840375),(1107,4990062091780815244786372289306632),(1108,4990044759106894406200985020563504),(1110,554003234286264358),(1111,1085473625350602804),(1115,139104396026081),(1120,9076843046387410083975),(1122,1103503968993730758),(1125,8214633398538551623253020993798148),(1127,139101174472756),(1129,712772),(1130,62129655119889),(1131,69823804979442337566736519),(1133,125906027847732),(1135,64986477977637079157751860),(1137,60480052568102),(1139,1139545961829769405),(1141,126456051867702),(1142,1139543211775549492),(1143,1108018015457779889),(1144,138548935098393),(1149,1085494519158989007),(1150,9297978754048064987190),(1151,1108018014384013484),(1152,125356540239926),(1154,454896551270432809),(1157,62128917061657),(1158,7047444454062500708488),(1160,563009334029361188),(1161,8389353532),(1162,508963939007627272),(1163,62128917159968),(1167,139104731513022),(1168,12953575478),(1169,106115355779217),(1171,1044962122311327951),(1172,495452590638030889),(1173,3173083187703512612868),(1174,132506655138011),(1175,257510570782376071020819980296),(1177,508942496047636512),(1178,1139545961830031567),(1179,37782916647936049514119196),(1180,1085494519158644788),(1182,2535581007850779731441294495596550),(1184,126454038601752),(1185,139103120842942),(1186,1139528915976200224),(1187,138548935098421),(1189,105563585773593),(1190,139103322169534),(1191,5503508489),(1192,74357719601440902302318798),(1194,8855504620655411175476),(1195,106113677893648),(1196,1126030763626258622),(1197,1015895),(1199,139104395567156),(1200,869298640253255708),(1201,1080995317645107374),(1202,9003096602489420095684),(1203,1277977),(1206,1139542110049198132),(1207,827483),(1208,1085489568940482612),(1211,132506655170695),(1212,8389009453),(1213,1135039613288546406),(1214,68726456885325),(1215,8389140539),(1218,17531453724441157293981700),(1220,8191327264456335106100),(1221,1085495069048963248),(1223,74357203047562044993896598),(1224,8560320682279046193212),(1225,37782252628212986369548334),(1226,2072790),(1227,132506655113406),(1229,35665599322618872151064580),(1231,247720521641435143),(1232,120411020517526),(1235,745540),(1236,76473561164703735578198173),(1237,1085489570416959660),(1241,999917878962077875),(1242,1085491219684319404),(1243,1135037413527888044),(1246,8389492827),(1247,123709420699676),(1248,9335133491666540486862),(1249,1843414),(1250,8117490733720645378193),(1252,468427692862636064),(1253,1031444175261311109),(1254,139103322169407),(1258,139102583701558),(1260,117660629925952),(1261,9003042535650968838196),(1264,609133601721721462314133585958),(1267,105563317338165),(1269,53332622712861),(1271,8389435444),(1272,132506654875825),(1274,1085494519158980814),(1276,62128917299232),(1278,106115489956000),(1279,72544293960510362747142301),(1280,122609976590540),(1281,106115154460822),(1282,1026874047126118425),(1283,562985691710398512),(1286,1085491219952541841),(1288,139104194666711),(1290,122058073063596),(1292,139102583783488),(1293,4612194981816908029993),(1294,68723839180832),(1296,34088551882774),(1297,76471273209926263048142876),(1298,137455128600798),(1299,132506252337342),(1301,139104396026044),(1302,1139544859902181533),(1304,2515310963140226607498010661535772),(1306,309520677302267114360011931652),(1307,8302034753246612160657),(1309,26642653190),(1310,495453140528062471),(1319,1135039063399170237),(1320,9076798003793396162695),(1321,27179294726),(1324,68727664549917),(1325,3837386676580274069545),(1326,2597141),(1327,128108541542441),(1328,436884902144081949),(1332,9076798003793396162710),(1333,508960088569397265),(1334,7584014377),(1335,15973703895),(1336,69822218027972258880102425),(1338,8389492837),(1346,1040435979809603750),(1347,5839044630),(1348,4612194960923569856553),(1349,8560329707622524969126),(1350,79171347292193),(1354,16108011625),(1358,68723503636517),(1360,68723033915437),(1361,7584096350),(1362,121508518387858),(1363,72846562344937562689806512),(1364,68727060406301),(1365,1013428126947401881),(1366,6752310054179102392352),(1367,1010196855121254346185310306348),(1369,562985691240636452),(1370,139104194715838),(1371,139104396042430),(1373,9261373532570748764310),(1374,74357719556396108056346774),(1375,531472039190913077),(1376,137454457438398),(1378,26391030824985),(1380,68725986926624),(1381,114905475432480),(1382,139104194404535),(1383,436884902009765913),(1384,34088551882790),(1388,1085491219684073617),(1390,135254829940859),(1400,531458295094239270),(1401,62128917061661),(1402,139104395911375),(1405,139103322218702),(1406,118209782268051),(1408,508967237810921489),(1409,1013422626637553797),(1415,14315123789751604518916),(1417,16107995241),(1422,8892344075503711551645),(1429,4353900032388126547975),(1431,508967238012510256),(1433,139103053660317),(1438,8191327264454791602311),(1443,1918587497651042828292),(1448,132506655170726),(1449,9076870068535266394247),(1453,463904850171043881),(1456,109408991092816),(1462,436884902143983641),(1464,968378385771577497),(1471,508942496182009897),(1475,563012080190865453),(1480,4353900032388126728239),(1481,35665710034617308832768041),(1486,508963938873499696),(1492,14499388562457818710020),(1495,132506654851196),(1496,132506654310463),(1497,827479),(1503,123709890871453),(1511,57177826205701),(1513,123705863905296),(1514,508966138500735047),(1518,132506655170758),(1523,4169450606598088564777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076022 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0c08bc5730a59 0x2c74212826b02df 0x1cf209ec131027a 0xcb4082813d0106) (w 0x20e15185f3093a 0x20c47f826100fd 0x1fe38c85f3093a 0x20e1e18419022d)) (q (w 0xbe417d82eb00fd 0x1407f810f05ca 0x3d4046801d006a 0x1601a89c30896) (w 0x762f9849d0071 0x27f2002c0050e69 0x1ae418f814f04ba 0xe606a8028806b))) (q (q (w 0xd63a08005006a 0x23c07280690201 0x30438c8733029e 0x24f41d7407f8052) (w 0x9d448980b51476 0x23402e861a811b 0x94c23f405d84ea 0xaf41b2823504ba)) (q (w 0x1104207805d05ca 0x1cfc29d85e90be6 0xa406087bd0e72 0xd439e807f152a) (w 0x11b41e14035800a 0x1fe3a0844101f6 0x3843828739017a 0x23601a845f000a)))) (q (q (q (w 0x17cc09c83f307d5 0x14399827d011f 0x87c51e40f5806a 0x2afc35f87c310d2) (w 0x17417680b50186 0x9d455087150a76 0xa6a02ec0bd0bd2 0x23144d9831b071a)) (q (w 0xec41c1838f070e 0x123405880f7122a 0x1cfc2078aa3105a 0xd3402e87390e0a) (w 0x3d439e845f0882 0x1454a8035011a 0x9a435c8038806b 0xf0a01cc005006a))) (q (q (w 0x17638b8af50c22 0x2363a0845d0e75 0x1d0202ec0bd00b9 0x176070805d0286) (w 0xd0c15f82ef1129 0x9f207ac7090e06 0x7f427c40fb8072 0x9a438884710506)) (q (w 0x255c44240e181c2 0x142c01d80b90e32 0x3ec4f780e10e7a 0xd401c845f00ba) (w 0x1d0201ac739000a 0x52c3814039929a 0x17cc06080bd0e12 0xc5c0d8403b847e))))) (q (q (q (q (w 0x23c2f5405d82ae 0xee11f803b00ba 0x2b72047c0ab0e81 0xb9418a861b067e) (w 0x1c440fe82970157 0x9f438a87130b0e 0x127411f803b011e 0x259c00280350be6)) (q (w 0xd411f827d00ba 0x30407a403b800a 0xb04024405d8be6 0xec05e805c811f) (w 0x17600280350856 0x31c0c5803f0105 0x138c1968a211032 0x1c5c060870306fe))) (q (q (w 0x78c13485f30e26 0x10ac047849d1356 0x44402e80bd0bd2 0xd401d849d1356) (w 0xc54231403f800a 0xfc002826900bb 0xd424e803b1356 0x15844ac4035800a)) (q (w 0x94c59788350077 0xfe1b2823504ba 0x4600c80111229 0x204200cc5d30899) (w 0x6fa041c035152a 0x38600182690d72 0xc07080bd1281 0xd400280830e6e)))) (q (q (q (w 0x12c06888ea81c3 0x154c32d83410262 0x25040fe85e31142 0x1cdc00184fd0432) (w 0xa401a808304d2 0xcaa002c00501c2 0xf0c31584a10a9e 0x15dc2528af51666)) (q (w 0x20e57a8afa806b 0x17842f9827f0341 0xb940b9829681a3 0x12b4246830b142a) (w 0x1c92070c00b04fe 0xa8421d40f58172 0x21e0438a5881f7 0x164a07fc49d1311))) (q (q (w 0x43e4de866f02ca 0x2642088c7230c3d 0xf0a08bc86106e2 0x181c37880df0f6a) (w 0x37c02783c28273 0x37e46786f10bbe 0x4f62f285e90ed1 0x12520a1c5110371)) (q (w 0x27e41bb82c9134e 0x50c1d9414b8e76 0x50e061840f06ee 0x59639f87350e76) (w 0xc405a86c5157d 0x441bb8863122a 0x5ae0b585e90882 0x1ce427e828902c9)))))) (q (q (q (q (q (w 0x58443e81d28313 0x2a3440a806f10ea 0x103c599882d0a02 0x1d0438c86070bbe) (w 0x1be39a80c10cda 0x2a3429982551351 0x103c599882d0b26 0x1d0438c85df02ee)) (q (w 0x1cd411a80c10cda 0x1ccc260892700de 0x1cfc38280050312 0x9d40b5406f888a) (w 0x2c4c0b2416b881e 0x1be05e873900de 0x4fa0b2c2910231 0x1bc00282890cda))) (q (q (w 0x1e040a1877c82ef 0x1ce40bb8b130006 0x146c4ec414380de 0x1bc0a181778eee) (w 0x3941ab817a80df 0xa24260839b0352 0x6262f887050287 0x30453581470201)) (q (w 0xaec034832d0e7e 0x6a438280e515fa 0x17e2080c739000a 0x1fd42ec877316c2) (w 0x3941b081430576 0x1ddc3b8870b081e 0x1bc0d485f10202 0x5ea080c0bd000a)))) (q (q (q (w 0x2a2c11588c1008a 0x6a42f884c10512 0x50e5898810808b 0x140378101008a) (w 0x17144e584da80df 0x42a080c7ad1342 0x1a4060871f02a2 0x1362085c4590d0e)) (q (w 0x31c0858a21065a 0x1164358817d0202 0xa24493849d0be2 0x1bc13e80050982) (w 0x1c9c146872c8203 0x51e14687408217 0x5ee38281130e76 0xddc3cb82f510c1))) (q (q (w 0x5ec38a878f0226 0x2f403780050202 0x58408b41018e6a 0x28c3a08ab305ea) (w 0x26fc00285f10512 0x1bc0b282a90182 0x26540a340a38202 0xaa43c080a30efa)) (q (w 0x28e03780810202 0x28c00280bd0311 0x25e08980968203 0x1c0c2ff85330371) (w 0x25c38887170182 0x1a408440978546 0x544343845901ca 0xbd4401810b0e22))))) (q (q (q (q (w 0x25e04b86130182 0x42622c80e5100d 0x127408480970e29 0x1408080bd0352) (w 0x25e39a806f0146 0x27fa022c0450009 0xc9c386862b02a2 0x26fc32a8afb017a)) (q (w 0x1df414687410182 0x25c1548781008a 0x1403780810146 0x1be09987aa808b) (w 0x1bc145866d0e81 0xd8204bc005008a 0x672051c1a909be 0x29bc1e1887b07da))) (q (q (w 0x17c43a0860715ea 0x406002828b0ada 0x1c12084c84910c1 0xbd419181090146) (w 0xa2c2b680970202 0x25e2208005008a 0x17c43a2887105a1 0x2f404b40a38ada)) (q (w 0x2bd422b846a812f 0x1cd2080c56d0ef2 0x133c4a84097812e 0x169c2d0841d0e96) (w 0x95c25786f704d6 0x12343be83770a2a 0x1dec55b880900de 0x15b42f8895b0e82)))) (q (q (q (w 0x19b2037c0050516 0xe141ff410b8516 0x2a1406e834700d2 0xa2c0d484df082e) (w 0x2ecc27340698ada 0x42c08480690e1a 0x1bc17a8005017a 0xedc550884c80d3)) (q (w 0xc21785ef0a2a 0x9d455980b50186 0xbd405e80690646 0x1a604b804500de) (w 0x34c550864d0e99 0x10fc543837906e6 0x21cc1ef8275054e 0x2f745a889f50706))) (q (q (w 0x10bc2c185150ee6 0x276450c87790ede 0x114002809700d2 0x88c49386d680d3) (w 0x24b424e8a250ba2 0xa2c03489c300df 0x572022c005008a 0x1d042f88681063a)) (q (w 0xeb419e85d5050a 0x1439983430352 0x19443884069808a 0x25e14480bd0e2a) (w 0x207412e817503a1 0x3404b84df0af6 0x2dc419e875b0bb2 0x6a41d683b915fa))))))) (q (q (q (q (q (q (w 0x11400287330686 0x103c335406980d2 0x2b440c780b50022 0x2ccc2444097865a) (w 0x4dc0cf804f0942 0x34e27f86810bbe 0x123459786bd13f1 0x17c455a891f0ac2)) (q (w 0x138434080970a36 0x1d0428d8045000a 0x123a04bc73f00d2 0x17f455f85350426) (w 0xfc172861b102a 0x123400882750882 0x103c25881311546 0x2afa01fc51b0bd2))) (q (q (w 0xcb401f40dd8bd2 0x11400285f101ba 0x25c034873f0882 0x119c39b403f8e72) (w 0x6141e1403f807e 0x2892034c56d14de 0x185c25585fd091a 0x61c20185330e82)) (q (w 0xa2c39c898b0b42 0x1401f82690ada 0x22c03b403f808a 0xfc4e180bd0e0a) (w 0x3201fc005008a 0xa040b981cb11ae 0x1f3432083f3082a 0x2d4a022c32501ce)))) (q (q (q (w 0x5cc00681e90af6 0x19041f984150502 0x17c419280e70f9a 0x1ccc06887408117) (w 0x9fc1ed4097807e 0xf5c527829681a3 0x7f42f184d709b6 0x1c406ec4c10512)) (q (w 0x1dca073c61301a2 0x38607081098ca2 0x3d407080b90e55 0x343f587050586) (w 0x2a457e80e9150a 0x39c399827f0352 0x25e04b803f000a 0x136c29983710f3d))) (q (q (w 0x13040fe85e309ae 0x2bd421c846a81c3 0x7a4140829c81cf 0x24e40fe85e308ea) (w 0x34403880f58982 0x17c42b680e70e82 0x1c6002803f012e 0x1d9c03e84050589)) (q (w 0x1d9438480e11092 0x8943cd407d8ec2 0x13d400685c302f2 0x9fc0d48afd01d2) (w 0x39c3a0807100fa 0x17c404b856d0516 0x1c6220803f000a 0x249c16f8a010cb1))))) (q (q (q (q (w 0x1f6260828903fa 0x25e3c78af30e4d 0x11404b81610f75 0xa8c3a0807d1626) (w 0x42e002803f00e2 0x8d420783771151 0x204c1f94117839e 0x45c0d581a5001a)) (q (w 0x2c4c2f8810b0122 0x11404b85e1039a 0x1c4151874100fa 0x2048c005007e) (w 0x4ec205843f1392 0x52a085c72b06ee 0x45e25d837500e6 0x138404b810b0122))) (q (q (w 0xa8c03e8b130882 0xfc3a0804500e2 0x1f8424a4045800a 0x269c255883b0592) (w 0x1ddc3b98827081e 0x1f45898441008a 0xfc3a080710546 0x19dc0314045800a)) (q (w 0xfa429c8b0102da 0x4c4318bd50712 0x18e1bb826f080e 0x18c41d87e10001) (w 0x1e141bb80638f76 0x114048c7710f12 0x2c4c077844109c2 0x1c4151874100fa)))) (q (q (q (w 0xb62022c005007e 0x13cc27b81ab12da 0x218c1c181170bc2 0x22c22085f1081e) (w 0x25c0858005007e 0x1f4589844109c2 0x1401f808b0546 0x1f8416480008117)) (q (w 0x209c207883b0956 0x138404587770ee6 0xa8c03e8b130882 0x1140488005007e) (w 0x3bc3a0807d1626 0x110401f800509c2 0x1c42022c0710546 0x18a03ec78f1216))) (q (q (w 0x1384031c3771216 0xa2403e808b8882 0x102c1dd409189fa 0x5044d389c900a6) (w 0x244029c71506ee 0x1cd414484fd00fa 0x2407540918e72 0xe042508a5114d2)) (q (w 0x136c49382df0786 0x17842f884c103fa 0x1f40458052812f 0x25c39c87351626) (w 0x11422f80910546 0x1d04002803f00e2 0x14e14480e0808b 0x20ec1bb85370001)))))) (q (q (q (q (q (w 0x2c4c071878f12fa 0x1427080530882 0x639c8045007e 0x15b4022c0e70e81) (w 0x90a03ec5f100e3 0x401f807d00a6 0x1f609f8001800a 0xc3c080630ef9)) (q (w 0x13840bb80531626 0x401f800500fa 0x240408c40638e72 0x1fac2e182028117) (w 0x9fc0d48a8509ea 0xfc2f880530116 0x4002828b0ada 0x12c2031c07d00c6))) (q (q (w 0xc1d483a304b2 0x14c1cb88d306f2 0x14000803f00c6 0x639c873500fa) (w 0x34c14b831711e1 0x4067800503fa 0x17841b64053807e 0x258411787910e4e)) (q (w 0x14c58980b900fe 0x4014845f019e 0x255414b4053807e 0x178c26b84db07ae) (w 0x18e260828903fa 0xfc00080530486 0x21ec0344053800a 0x1a6134856d0516)))) (q (q (q (w 0x403480530e71 0x18c0a14053800a 0x14c002803f0002 0x262c098883e80a7) (w 0x9a414587391142 0xfc002800100a6 0x17c42f082aa8003 0x43a08053893a)) (q (w 0x372031c005007e 0x1401f800100a6 0x20ac53a876680d3 0x1c9c00d872a80fb) (w 0x1fac38282c30172 0x3a40688a85001a 0x1f413f81a915fa 0x18c002803f00d2))) (q (q (w 0xcb406382628037 0x176c0c582af0566 0xa640e982730baa 0x80410483810042) (w 0x135c26d83d70aba 0x130414481fd0bc6 0x6c12185e9000a 0x1424e805300c6)) (q (w 0x20439b8001007e 0x24d4053401b8002 0x18e2f880f48043 0x674098812b0221) (w 0x167c29980810552 0xf7416e82d5083e 0x167c1c289b70d76 0x107c43d88310446))))) (q (q (q (q (w 0x1d0403188330786 0xa2c496806f0042 0x142f8801b0ada 0x17200dc001007e) (w 0x127426e833f04ba 0xfc000801b1386 0x1fe2000c0050be2 0x160f183490c8e)) (q (w 0x1f644ac896301ad 0x65c171401b8576 0x8400a81ec8043 0x1cf4173824b081e) (w 0x18f41968b7f0792 0x92c28f85610c0e 0xfc24684aa807f 0x1ce439f85f3081e))) (q (q (w 0x1400d403f8002 0x9c01f8736800b 0x286c336873a8037 0x1cfc0dd873d0e82) (w 0x15aa00dc01b0002 0x18da01fc545076a 0xcb406383831576 0x17cc5ad87570442)) (q (w 0x18e237886080bb 0x9f2034c38f0f7d 0x2b343af822d16e2 0x6c39a87331242) (w 0x6c39a407d8be6 0x1cec09c871880ff 0x9c39b880f0182 0x1cdc03e807f0e7a)))) (q (q (q (w 0x2a8a013c001004e 0x1754002407d891a 0x248439980e51406 0x1cdc03f807d04fa) (w 0xb6a002c00114da 0x1f5c4f088690526 0x9d42f4807d0e82 0x2d6c19681950be6)) (q (w 0xe0c165407f8a3a 0x17cc228844f0ba6 0x9c00d807e8117 0x6e39e80050002) (w 0x1d5c03480110f85 0x2d453685e90a3a 0x1400d877f017a 0x1ce439f800114da))) (q (q (w 0x1b245558854800b 0x2534113823107ee 0x12742f988091382 0x46002874108b2) (w 0x18f40a4822d036d 0xcb4544401b82be 0x174c2ed801b0e6a 0x1ccc555864501ca)) (q (w 0x44002849d0be6 0x9f4002823f0002 0x22c22c827c8023 0x12740088757018e) (w 0x428685e5000a 0x6e063808a8023 0x4639e80110e7d 0x1600889c30009)))))))) (q (q (q (q (q (q (q (w 0x15aa008c3ef1381 0x147c5ce81c30436 0x158428f8738804f 0x92c5bf832d0c72) (w 0x12ac149802680d3 0x147400284e1081e 0xb9c17880010496 0x1cd400080690e72)) (q (w 0x222013c7330d2e 0x5344e2407f850e 0x1fc0a481af1036 0x4c4546832d00f6) (w 0x2a3203fc93316fe 0x1c644fc8131138a 0xb94044c7390182 0x30438c8b3300fe))) (q (q (w 0x39400080050e72 0x12841e1848d0e66 0x13a03fc0270946 0x1cd43408a030b8e) (w 0x128c25083c300fe 0x1ccc0728005004e 0x13e1a18362804f 0x13c2013c0270e81)) (q (w 0x13a03fca89065a 0x39403f873501ca 0x13c03e8738809f 0x40028733004e) (w 0x1b0401f8be6804f 0x103c28f82f105ce 0x14270816b00d2 0x428e824b004e)))) (q (q (q (w 0x7fc41b403f8e72 0x142f8803f1512 0x151201fc0010496 0x241414a832f02c6) (w 0x1b045f382e516fe 0xf1413a840f0112 0x1d0438c8b330a3a 0x128c1e1848d0182)) (q (w 0x13e39c80010942 0x2a2405a80c30245 0x92c01f804f0fae 0x9c13a80010a3a) (w 0x11cc1cc800c807f 0xf0c30683c30ace 0x34c0ea873a809f 0x147400080050e6a))) (q (q (w 0x1a63a0803f0002 0x14203fc2ed0811 0x46c34d87c30476 0x2d403f898515a2) (w 0x147422080690fae 0x30c01f827501de 0x1cfc13e8001004e 0xf0c58180d4804f)) (q (w 0x116424d80e51342 0x2e4c05a8122807f 0x1cd412582f507b2 0x1d0401f87330bd2) (w 0x1164358800f00ee 0x9c24e80050226 0x1cfc13e80010a3a 0x160008a6d0e6e))))) (q (q (q (q (w 0x1cfa013ca6d0e6d 0x3945564005800a 0x2dfa01fc27f0016 0x69c09d81f91462) (w 0x103c416801517ce 0x147439e84b9032a 0x92c01f813d0e66 0x1ce400287410002)) (q (w 0x92c01f8732802b 0xab201fc0050002 0x62c02d8055168e 0xe5420a84fb114e) (w 0xc9451687510786 0x4ec03981a70a66 0x2cbc4168be70ac2 0x178407785f3081e))) (q (q (w 0x43a0851d0496 0x1ce40028015007e 0x41c196803a802b 0x1cd201dc195055a) (w 0x560028029002a 0x4a438280230e65 0x15842c681fb060e 0xd7419682c712b2)) (q (w 0x147412580471266 0x181c0028001002a 0x132c25c8882807f 0x1f242a289a70d16) (w 0x18b41de8581041e 0x25642b0858d0a66 0xf8c17282e9065a 0x12c449982f706ba)))) (q (q (q (w 0x47409d89eb122e 0x14741258015007e 0x142f086070002 0x1c3c05c803e80a3) (w 0x1ce201fc01500a2 0xfc2468047095a 0x1cd201fc741002a 0x1c14220805701be)) (q (w 0xfc0028001002a 0x1fca01fc7410e72 0x540f2405181ee 0x15c069873480ab) (w 0x1400080550e0a 0x1ce401f80150882 0xc45a340158e82 0x1fcc11082ad0026))) (q (q (w 0x1ccc39e84b9032a 0x4ec0a0851d0496 0x20b42f9800b03fe 0xfe230810e8063) (w 0x12e43f985650026 0x14745c3824b0926 0x14018801480ab 0x1cd2018c07d0002)) (q (w 0xc4002805b8052 0x41c2c2893680d3 0x144078823b048a 0x9fc46d83ea80a3) (w 0x1400080570e66 0x1cd403bc7050882 0x142044c03100d2 0x1c1439e81350a3a)))))) (q (q (q (q (q (w 0x4034882d0112 0xc60188015000a 0x14601480a90211 0x1d82034c00b0e65) (w 0x146014806900a2 0x2d1a044c02d168d 0x7fc5e78a35010a 0x14742f9824b0276)) (q (w 0x144077805b0bd2 0xc400a8001000a 0x29c43b04015905a 0x110409680770e16) (w 0x14018882d002a 0x5438240518002 0x3ac015833a80b7 0xf9c226844f086e))) (q (q (w 0x1104429845f0706 0x12ac27080010be6 0xc400a80510546 0x5603e840f00b6) (w 0x4a417c82eb007d 0xae125851d1266 0x17945bf82eb00a9 0xfe01584b88063)) (q (w 0x19a00ac0150e71 0x92c499835d05f2 0xb744ac4051933e 0x2efc55285790c1e) (w 0x1d424e812f024a 0x183444683c280ab 0x24344ac405b8ba6 0x1d402a88230af6)))) (q (q (q (w 0x16c343849d00d6 0x221a033c4591606 0x3fc399406b8096 0x1d6002801508b2) (w 0x1aa008c0530021 0x99c08186fd0706 0x2fa035c08b089e 0x92c018803f06a2)) (q (w 0x31c39e87350a3a 0x1d401485f300d6 0x443a080010a3a 0x1459e800d001e) (w 0x54343849d08b2 0x1ba43aa873a8063 0xc439a80670dde 0x1d0400080290be6))) (q (q (w 0x1459e800d0022 0x54343849d08b2 0x1c64043873c801b 0xaa018c7350a3a) (w 0x40c02581c9003e 0x1d0428e84590d0e 0x1e125800f000e 0x2aa451a80b30245)) (q (w 0x17a400380c70e32 0x92c00787410a3a 0x1d0400680310d62 0x401480750022) (w 0x1400a8459093a 0x1e00280290e6a 0x1cd418689cd0f65 0x56c5e981510922))))) (q (q (q (q (w 0x1401480070262 0x1e0008015094e 0x362f1832113b5 0x12742bc839503b1) (w 0x4619f809c801f 0x1cf41ae80591265 0x1412587330016 0x5428e80790e82)) (q (w 0x3b439a401f8002 0x7e002801f0e66 0x7c015c0070891 0xbe44b783e4803f) (w 0xb1c38280230e76 0x2a407187408047 0x5400f80530e66 0x8c499401f800a))) (q (q (w 0x8e125800b06ba 0xad430789230dd5 0x1c4431b836b0bc6 0x1c5c26a8587065a) (w 0x17a424e85f30e26 0x1c12018c0010a3a 0x1843f9403f800e 0x1843f9873c8097)) (q (w 0xfc000801f0496 0xb3443f40598e6a 0xc439e819509aa 0x1c0028059062e) (w 0x428e801f0bd2 0x135200fc01500f2 0x21c3a0894d065a 0x17a438987030e16)))) (q (q (q (w 0x12c39440318a3a 0xc44a5824b0172 0x7e00f802a8063 0x3c5df8a37009d) (w 0x264562400f893a 0xda44ac404b8496 0x208c5bf857b065a 0x2b140b0804b05ca)) (q (w 0x7c00a849d000a 0x1cd401f80010496 0x23543aa87ec807f 0x2402a404b849a) (w 0x24020800e8013 0x1a8402586eb0013 0xc5c08e84a70be6 0x164414f8684801f))) (q (q (w 0x104c3aa887f0ffe 0x1bba020c51d049a 0xc5c2f980410012 0x17cc01f8011001e) (w 0x7c0008007093a 0x260158005002a 0x1dd2007c44101b5 0x3c497819506ba)) (q (w 0x28401986430cc2 0xa94056880b01f2 0x4c438280bb02aa 0x92c01040118a3a) (w 0x2c405c892b0e42 0x2ec03080f91106 0x4c422080110062 0x5400380090e0a))))))) (q (q (q (q (q (q (w 0xcc00740118002 0x24bc1ae8304801f 0xcc3218661001e 0x2b440580f90142) (w 0x4c405d8155054a 0x23f40548022801f 0x7e28e87351266 0x4c4269805111e1)) (q (w 0x44029800f003e 0x2409880050e0a 0x400a851d000e 0x55c4b380ce800f) (w 0x2400a8005000e 0x6c01d40058e7e 0xe0c00c40078a1a 0x14342f98221000e))) (q (q (w 0x2622c80fe800f 0xab2007c99f14a5 0x1044007835301e2 0x17a428681951102) (w 0x40028026801f 0x22045e7841a8023 0x4407e8780802b 0xd72002c001000a)) (q (w 0x148400040118016 0x23b44a189d48033 0xd438c401b800a 0x1cdc3a0801f8e66) (w 0xbcc3ae87388043 0x8e4ad80050042 0xd7c172861d0f6d 0x4ec08e85e10036)))) (q (q (q (w 0x1439c80210e82 0x6e196802312b6 0x1d04382895f03e1 0x15c22e87408047) (w 0x256c39b8023004f 0xda011c001000a 0x237c011878b08a6 0x142c1895b0e6e)) (q (w 0x14060801e8047 0x1cdc00fc0230e82 0x6e4ad801b0047 0x1b4c10b82e30c7d) (w 0x19ec0b183cb0d16 0x10fc22184c712fe 0xbd406180b510be 0x6c00080050b06))) (q (q (w 0x71c1d589a68057 0x1a2c1f18217092a 0x12c450e8ac9095a 0x44bf87330016) (w 0x148400d802b0882 0x2a439d40318002 0x204428685170e7a 0xac00080310e66)) (q (w 0x2e4405b402b8e72 0x186c22185b102c6 0x1aec422836a8063 0xa4c0e1403393e2) (w 0x1fc01882fd0322 0xc605a85e50186 0x1c4c394814f1049 0xa438440378eea))))) (q (q (q (q (w 0x21ac457403b8ec2 0x1cea01fc00512e2 0x1063998735108e 0x20840e48217005d) (w 0x10401b402f82ce 0xc401780bd0e66 0x77c3538455000a 0x6c00080c10056)) (q (w 0x1cd200dc0010a42 0xc6399802f807e 0x1cda00dc02b0036 0x6c39c402b81fa) (w 0xb405a87c28037 0x30c2f487f30eae 0x12e5d7873c8083 0xcb400280010082))) (q (q (w 0x2612020c4410036 0x2f4020404f816a 0x2bd421c8a008083 0x1d04028c5f31286) (w 0xcb4002804100a7 0x21843eb846e8083 0xbd413a84c70cf6 0x1662168b0e80ab)) (q (w 0x4c02c82f91539 0x1663f981950386 0x19e43083cb0c3d 0x2b242568aaf0961) (w 0x1b4c033835100d7 0xcc4197842d0d2a 0x1cf45a8873a80eb 0x187c0fc81c30316)))) (q (q (q (w 0x15402c807505f2 0x6c19783310082 0x29400080050b06 0xcbc198804100aa) (w 0x400285830036 0x131417c807480b3 0x110402c8057159e 0xcbc198804100aa)) (q (w 0x400285830036 0x148440880010a42 0x23439b40418002 0x13a02cc00512b6) (w 0x1643318821058e 0x6c06180410032 0x1aa419b40758002 0x70c05a81930c96))) (q (q (w 0x1d40ee81db02c6 0x6400d80010186 0x256c39b80530082 0x1f0a03ac32d000a) (w 0x2d4061802d017a 0xb429081c6805b 0x2d43eb89850236 0xb6061827500fe)) (q (w 0x192433f801705b5 0x16d430086d30db2 0x5e2f4861b00ce 0x1a7418180b31195) (w 0x70c0b8867d0cf2 0x5e00b82c70d56 0x180426582db0d35 0x186c430861f0b6a)))))) (q (q (q (q (q (w 0x28415940778bd2 0x2974062407984f6 0x132c4d3407d8606 0x12c41f1830f092a) (w 0x1e403e811f095a 0x1dc16386ab0386 0x5c262897d00ae 0x5e2f48bcf005a)) (q (w 0xeac02f81450961 0x19c452980b300bf 0xcdc35286a90c86 0x7e40e181c90326) (w 0x7745e788610c3e 0x19c402f407783b6 0xcdc06586a90162 0x70c0e4879f0326))) (q (q (w 0x1dc0fa830103f6 0x5c0ed81dd179e 0x160c2208521005a 0x10400d8001000a) (w 0x1ce4000802b00ea 0x5c1968038802f 0x6e00b80810e6e 0x19fc36c85410c2d)) (q (w 0x70c0e3801302e2 0xbd4175868b042e 0x6c00085830c36 0x18341e183c50bfa) (w 0x289c24e85f30c6e 0x4e0028017065a 0x1a2c10b88e30e79 0x15b4009861b05d6)))) (q (q (q (w 0x18dc31c85fd0ac2 0x1400b85f3093a 0x5a009c01b065a 0x60a009c0131386) (w 0x43b6877904ca 0x1a8c0ef401b800a 0x160c30c85410da6 0x94103402b878a)) (q (w 0x1d9c3b08843004b 0xdfc08a402d8aa2 0xe6002870b024e 0x584016864500c2) (w 0x2dc10b81c3038e 0x174c01582e5058e 0x18dc30683c30bfa 0x18e42b6801b144e))) (q (q (w 0x25342f9849d11fe 0x2040028737065a 0xae00080170026 0x238c3b484290ee9) (w 0xb1c05b82170802 0x4015861b05ca 0x6c31b85fd0ac2 0x127447f86390ada)) (q (w 0x1cdc196894d0be6 0x5c0098081000a 0x160c35686168027 0x24a439e402b878a) (w 0x18341e187410056 0x18dc2b0856d0bfa 0x17cc4a6849d0c72 0x1cdc0008005144e))))) (q (q (q (q (w 0xae196832f0662 0x1dd43b9805d13b5 0x227c0c08024805b 0xd9a012c55114be) (w 0x186c172802d04ca 0x17542e080010bd2 0x18dc31c856d0bfa 0x1cdc24e85f311fe)) (q (w 0x220a016c0050102 0x24a43ba80f306fe 0x18e42b685610002 0x17cc31b860d0786) (w 0x289c0408737093a 0x1d04016c02d000a 0x4c0158737129a 0x4e19680170102))) (q (q (w 0xae2f9849d11fd 0x6400981eb0e6e 0x1419680170102 0xd7409d80208027) (w 0x1a200bc0050e72 0xd6400b804185ea 0x5e001801306ba 0x1ccc39a88e7057d)) (q (w 0x17cc0028741156e 0x70c14989e080bb 0x2d4061807f0322 0x18600b873480bf) (w 0x265c000805f0e79 0xfc399405f800a 0x18439c805f007f 0x5e00b805d0be6)))) (q (q (q (w 0x1439988250e31 0x123425681310182 0x5c0308739007e 0xfe5ad873c802f) (w 0x143a08ab700a2 0x1fca02ec0010026 0x1cea02fcbcf0112 0x14cc0908061814a)) (q (w 0x15b456085fd0c2e 0x2f3c4cd805f0e7a 0xbd4151800516da 0x41ac805d05f6) (w 0x1a600b85e90026 0x15841c180c71579 0x6542498a5b055a 0x10843c240758be6))) (q (q (w 0x175415b81c30f76 0x1d43c38ac10b82 0xbd4172800500d2 0x4c000835900ba) (w 0x362034c0170bd2 0x1994049818d00f2 0x10141dd826d0f92 0x4940868469014a)) (q (w 0xc03984ab00f6 0xbac17a82e50262 0x11c077803d06b2 0x1ce41e285e906ba) (w 0x123425184a10786 0x142c1805d00d2 0xf600b80010026 0x250c03a897b0c71))))))))) (q (q (q (q (q (q (q (w 0x45ad804a808f 0x12e0028053000a 0x13e568807f009d 0x15c1e180250365) (w 0x1c4c2b985d10c1a 0x2ac01486390c6e 0x1400087751356 0x13c4cb80258be6)) (q (w 0x1403a8739179e 0x12c2f480010006 0x1760098017007a 0x296a034c0c3009d) (w 0x1cd203ac7f3074e 0x4c403a873d0066 0x4c00284ad0956 0x17439c848d0002))) (q (q (w 0x4c00b803d0096 0x1ccc01a8072802f 0x141ae87390e82 0xd0c3bc40338026) (w 0x248439a40358eda 0xce00b8033007b 0xf41ae804106b1 0xce00b80130066)) (q (w 0x28942b084930e79 0x181c00085e90fbe 0x1f9c1e14041800a 0x2bd402084a100e6) (w 0x25dc1844041800a 0x1cf4030805d96a2 0x4ec151800500be 0x2db4020874105ea)))) (q (q (q (w 0x41ae835905ca 0x5c5e7899b0026 0xcc2f480130002 0xfc000405f8e72) (w 0x15b44048740807f 0xfe00285f3007e 0x1dd43ef85610925 0x401380cf0e82)) (q (w 0xfc03880050bd2 0x9e2f98003000a 0xf3c16b83930f21 0xcfc47785510b4a) (w 0x2d6c39e805d0202 0x1400082a30be6 0x128431883c3008a 0x17cc00280270946))) (q (q (w 0x296c138894e804f 0x263a01fc7f3032a 0x1862f980290f4a 0x3641578ba90cc1) (w 0x209c21f80a10b76 0x15b402e805700c2 0xc002803f0e7a 0x4c5e782a30be6)) (q (w 0xfe06380010bd2 0xcfc47784030369 0x18c439a84ab0786 0xfc24684a30942) (w 0x9c0348bcf1336 0x5c2f98013000a 0x17c01985e90002 0x5e00187370e72))))) (q (q (q (q (w 0x1d0439b80410e65 0xbe417887390016 0x4c1ae835905ca 0x8a019c0170006) (w 0xbf422140238006 0xc400081630046 0xfe00b80330e72 0x12a020c33f0e69)) (q (w 0x9e0018737004e 0x12e30d81fb0c2d 0x9639b8ac10049 0x10400286bb0e79) (w 0x16d42fe82af032a 0x7ac00980270096 0x17a40008033002e 0xd6200bc739007e))) (q (q (w 0x5c0098005012a 0xfe00187370067 0x183c29687e30531 0x15cc31984b30baa) (w 0x79c08283c30832 0x2c17288fd163a 0x141ae83590262 0x12742f98613069a)) (q (w 0x4c00b803f140e 0x2c00884968017 0x129c009803f140e 0x32400a400b802e) (w 0x124394806d0e26 0x27a008c2fb05ca 0x12742b68a250966 0x13540198a070022)))) (q (q (q (w 0x17a41ac82e5000a 0x4c00080170016 0x15b400d400b9022 0x144a1802b0c72) (w 0x279c2294011893a 0x20c0248a2507a2 0x5624e8607011e 0x1400a80350021)) (q (w 0x127407984cc8023 0x6c05e80388037 0x12740f38a270182 0x2401d4033800a) (w 0x334277403581de 0x15b40158a2702fe 0x18dc2ea85d30c72 0x1d844a585f3093a))) (q (q (w 0x79c01980350072 0x140018737093a 0x17aa015c0170016 0xd4015897106fe) (w 0x1cdc24e81e70066 0x1400b80030016 0x6c0f984b48057 0xd624e84590916)) (q (w 0xcfc1a28265112d 0x5401a89e70686 0x6c02d4035800a 0x127451284590916) (w 0x27c41a288968037 0xd400d89e70686 0xd600280150182 0x248401cc00b0e69)))))) (q (q (q (q (q (w 0xb4023402b8056 0x17a40018737093a 0x279a01fc0050002 0x6e00a80c10036) (w 0x1400a89ef0ef1 0x27c41a28042802b 0x15b44968039067e 0x17a426a803f0e7a)) (q (w 0x2c39b802b0546 0x140008003002e 0x2e00085210026 0x256c3a088170ec5) (w 0x5e45187348027 0xae049884b0d59 0x19ea014c0290e21 0xe617a807f00c6))) (q (q (w 0x30400180210009 0x28ec2d88b2a8043 0x8dc4bf868f0c36 0xe201fc2f50482) (w 0x90411b84c50b06 0x400580050042 0x10600280530073 0x28ac51182e514c1)) (q (w 0x11e26285830eda 0x11c3f5895f0e81 0x1439c8041065a 0xd5403540398072) (w 0x192434a86d300ce 0x90439c804192fe 0x142c184c5046e 0x11e01c800b0002)))) (q (q (q (w 0xdc0c8804d0389 0x2f406182931476 0x192412886d300ce 0x30400285830d1e) (w 0x1fc0058979016a 0x22b401b404b8002 0x712026c0bd0c36 0x16dc21f8293074a)) (q (w 0x8442f284e909da 0x54c3ba405b842a 0xb9402d86fd0e52 0x84410a8239009a) (w 0x8d400287330096 0xf400080c10016 0x7c2628031007b 0x1d9a018c739008e))) (q (q (w 0x12fa023c7691002 0x1b342dc827706f6 0x3ea025c167120a 0x10e407383c30c62) (w 0x1d0457a80510bc2 0x17cc0028021009b 0x861a680310986 0x281402084c70149)) (q (w 0x14612082370006 0x160c00080210e72 0x86018800b000a 0x16e25e836f0b79) (w 0x16a02fc13d0ed2 0xa3c02f80370bca 0x244422180bd0c2a 0x4060803d02ce))))) (q (q (q (q (w 0xbc01d4037800a 0x401b802f80ae 0x8400f87390006 0x148400187370062) (w 0x25143a0401f8002 0x2c5ad832d06a6 0x204a010c73d0002 0x17cc51580e70aea)) (q (w 0x8600280210e82 0xc600084650e79 0x17cc01084c3009a 0x1ce4408834d000a) (w 0x203c39e4021803e 0x14c000801f00b2 0x1cdc00f8027065a 0x1ce400180050042))) (q (q (w 0x84c02a869a8043 0x25e4061807f009e 0x131450280a4806f 0x25e400182370082) (w 0x160c00580370077 0xaa01ec001000a 0xae2da85bb04f2 0xabc34d88690811)) (q (w 0x25e40ca880d0056 0x10cc41d402b8bd2 0x131425e805706fa 0xf439e81950056) (w 0x2c0028583006e 0x1ce400180010bd2 0x7e225801f0042 0x4643a085df0145)))) (q (q (q (w 0x7c00285230072 0x108c0ea86fa8043 0x29bc1e1854d0b4a 0x2c11a800115ea) (w 0x9243a080050ada 0x2c0008021003e 0x7c2b685f1008a 0x7543be402b800a)) (q (w 0x4010802b0026 0x8c0018005003e 0xd5456585a48027 0x12341e18b930a9a) (w 0x39c3ef8a6f065a 0x17c411a8af5156e 0x2c00287410ada 0x400985e9003e))) (q (q (w 0x9a010c0030e6e 0x1400f80211762 0x142009c7390026 0x8dc1208041098a) (w 0x18344b283c28043 0x100c27540238b82 0x123425084ab0786 0xf0c2a58aa6804f)) (q (w 0x2b0430688350046 0x23ec01387330fa2 0x8d400f856d0a46 0x172011c0050016) (w 0x8439b8023002e 0x160c000800b0026 0x1400f85230006 0x4c0b4873a802f))))))) (q (q (q (q (q (w 0x8400b802f002e 0x2c00285830002 0x185a00bc0130006 0x9c29980250bfa) (w 0x148c47d805d0242 0x7c2b684e1046a 0xdc01d87370546 0x40058013002e)) (q (w 0x7e00180050b06 0x942010c0290ee5 0x16ec57882af0426 0x20ec43086ed037a) (w 0x15c01083770f76 0xdc4bc803b003e 0x160c00080170bd2 0x4c001800b000a))) (q (q (w 0x70413740038e72 0xddc3dd896f1326 0xa009c53f046e 0x1d9a001c0010a42) (w 0x2ba00bc76d0a1e 0x1eac38083d10d12 0x2efc4a3401f893a 0x8d40ac801f0106)) (q (w 0x26d400580010492 0x5c39d8003000a 0x7e00280030be6 0x5c00f809b0009) (w 0xc24e80050be6 0x28442918790802f 0x1400b856d00de 0x22dc3a040178006)))) (q (q (q (w 0x20400280170efa 0x11c03240178006 0x1e5200fc4c5069a 0x12c17280491002) (w 0x7c04d82370b06 0x5c0058001000a 0x1d0200bc003093a 0x5c00fc56d1422)) (q (w 0x20439b80050006 0x4439b40178006 0x5a008c0030102 0x1782008c0110032) (w 0x20c00e87ab0062 0x1d040088003000a 0x4fc0028003003e 0x15b449680428023))) (q (q (w 0xfc3b4401783c6 0x4008800b027a 0x765df86888033 0x1ca200fc5e5007d) (w 0x56400f86fd003a 0x2c1248005046a 0x3040008003093a 0x1400c89b50022)) (q (w 0x12040b740198006 0x10942f58689141a 0x12742f986f315b2 0x240068448803b) (w 0x6400e89b504fe 0x2c11a80110492 0x1cec0008003000a 0x44009800a8013))))) (q (q (q (w 0x26004800d8002 0x1bc291800d0e75 0x148400480050006 0x1c37e40098002) (w 0x40028ad908b2 0xd3c4f04007893a 0x1c4c0ca84d5065a 0x362f4849d0be6)) (q (w 0x44006800f0e79 0x41248009000e 0x14b2003c0030016 0x13ec1ca83c3083e) (w 0x18e42e888350452 0x15b44968a25002e 0x440028235000e 0xc24e85f30016))) (q (q (w 0x429080090546 0xca003c0031386 0x25c439a4009806a 0x1cdc004849d0e66) (w 0x1400180070102 0x1354196802c8013 0x20400387370022 0x1cf42f480010006)) (q (w 0x5c4d540098012 0x12742b686390686 0x1dcc00d8014801b 0x8d40378523001a) (w 0x1400387370016 0x22001c0030102 0x80030a42 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  intro h10 h15 h28 h36 h44 h46 h60 h64 h79 h81 h92 h106 h127 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u100 := (R u36 Z1818 36)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2076022 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1106 85),Z2009,(R u57 Z3112 57)⟩,⟨(R Z296 u69 69),(R u121 Z1268 121),Z2370,Z3500⟩,⟨(R (R Z612 u74 74) u92 92),Z1520,(R u60 Z2649 60),Z3916⟩,⟨Z927,(R (R (R Z1760 u97 97) u100 100) u106 106),(R Z2855 u117 117),Z4129⟩⟩,⟨⟨(R u65 Z65 65),(R Z1154 u151 151),Z2052,Z3193⟩,⟨(R u10 (R u1 Z408 1) 10),(R (R Z1340 u74 74) u92 92),(R u127 Z2420 127),Z3603⟩,⟨(R (R Z695 u46 46) u142 142),Z1543,(R u60 (R u36 Z2667 36) 60),Z3946⟩,⟨Z967,(R u36 Z1819 36),(R Z2907 u128 128),Z967⟩⟩,⟨⟨(R u65 Z126 65),Z1193,Z2170,Z3318⟩,⟨(R u42 (R u10 Z478 10) 42),(R Z1391 u92 92),(R u121 Z2516 121),Z3753⟩,⟨Z796,Z1584,(R Z2776 u53 53),(R (R Z3979 u15 15) u79 79)⟩,⟨Z1001,(R u101 Z1895 101),(R u121 Z2931 121),Z1001⟩⟩,⟨⟨(R u36 Z161 36),Z1221,Z2276,Z3424⟩,⟨Z546,(R u85 Z1493 85),Z2594,Z3854⟩,⟨Z883,Z1635,Z2806,Z4050⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1959 37),(R u121 Z2979 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1111 85),Z2019,(R u121 Z3137 121)⟩,⟨Z336,(R u121 Z1280 121),(R Z2377 u106 106),Z3506⟩,⟨(R Z616 u92 92),Z1527,Z2654,Z3924⟩,⟨(R Z932 u81 81),(R u36 Z1772 36),Z2875,Z4137⟩⟩,⟨⟨(R Z87 u74 74),(R u85 Z1166 85),(R Z2059 u100 100),(R Z3207 u128 128)⟩,⟨(R u65 Z447 65),Z1355,Z2444,Z3611⟩,⟨(R Z720 u74 74),Z1548,Z2686,Z3954⟩,⟨Z971,(R u36 Z1830 36),(R Z2911 u128 128),Z971⟩⟩,⟨⟨Z139,Z1199,(R (R Z2194 u44 44) u171 171),Z3323⟩,⟨Z515,(R u21 Z1452 21),Z2548,Z3757⟩,⟨(R Z801 u15 15),(R u127 Z1597 127),Z2791,Z4025⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1908 37),(R u121 Z2935 121),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z175,Z1226,(R (R Z2299 u46 46) u173 173),Z3446⟩,⟨Z558,Z1503,(R Z2616 u179 179),Z3872⟩,⟨Z899,(R (R Z1655 u92 92) u128 128),(R (R Z2830 u53 53) u63 63),Z4058⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1970 37),(R u60 (R u57 Z3003 57) 60),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u21 Z1130 21),(R u36 Z2029 36),(R u121 Z3150 121)⟩,⟨Z353,(R u10 Z1296 10),Z2387,Z3522⟩,⟨(R (R Z644 u5 5) u15 15),Z1533,(R u36 Z2659 36),Z3932⟩,⟨Z943,Z1785,(R (R Z2884 u64 64) u184 184),Z4146⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1170 85),(R u57 (R u42 Z2070 42) 57),(R u127 Z3257 127)⟩,⟨(R u42 (R u10 Z463 10) 42),(R (R Z1364 u28 28) u155 155),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3651⟩,⟨Z777,Z1558,(R (R Z2699 u100 100) u124 124),(R (R Z3964 u15 15) u79 79)⟩,⟨Z981,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u57 Z2923 57),Z981⟩⟩,⟨⟨Z149,Z1206,Z2219,Z3351⟩,⟨Z522,(R u21 Z1467 21),(R (R Z2565 u58 58) u178 178),Z3774⟩,⟨Z816,Z1609,Z2795,Z4034⟩,⟨(R Z1037 u92 92),(R u101 Z1934 101),(R u121 Z2939 121),(R Z1037 u92 92)⟩⟩,⟨⟨(R Z190 u100 100),Z1231,(R u101 Z2317 101),Z3473⟩,⟨(R u10 Z566 10),Z1511,Z2639,Z3901⟩,⟨(R Z908 u17 17),Z1712,Z2839,Z4070⟩,⟨(R u21 Z1079 21),(R u101 Z1987 101),(R u127 (R u121 Z3036 121) 127),(R u21 Z1079 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u21 Z1141 21),Z2045,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z403,(R Z1336 u92 92),(R u127 Z2411 127),Z3559⟩,⟨(R (R Z668 u69 69) u79 79),Z1539,(R u36 Z2663 36),(R (R Z3940 u15 15) u79 79)⟩,⟨Z954,Z1811,Z2891,Z954⟩⟩,⟨⟨(R u65 Z115 65),Z1188,(R u121 Z2109 121),(R (R u127 Z3261 127) u128 128)⟩,⟨(R u42 (R u10 Z472 10) 42),Z1384,(R Z2486 u128 128),Z3668⟩,⟨Z792,(R (R Z1578 u15 15) u63 63),Z2766,(R (R Z3972 u15 15) u79 79)⟩,⟨(R Z988 u81 81),(R u37 Z1879 37),(R u57 Z2927 57),(R Z988 u81 81)⟩⟩,⟨⟨(R u36 Z156 36),Z1216,Z2256,Z3412⟩,⟨(R Z534 u15 15),(R u85 Z1482 85),Z2590,Z3817⟩,⟨Z820,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2799,Z4042⟩,⟨(R Z1041 u92 92),(R u101 Z1938 101),(R u121 Z2943 121),(R Z1041 u92 92)⟩⟩,⟨⟨Z287,(R u57 Z1248 57),Z2358,Z3491⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1515,Z2645,Z3909⟩,⟨Z923,(R u42 (R u36 Z1727 36) 42),(R u127 Z2849 127),Z4077⟩,⟨(R u21 Z1083 21),(R u101 Z1997 101),(R u121 Z3040 121),(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1107 85),Z2011,(R u57 Z3124 57)⟩,⟨(R Z298 u69 69),(R u121 Z1271 121),Z2371,Z3501⟩,⟨(R Z613 u74 74),Z1521,(R u36 Z2650 36),Z3918⟩,⟨Z928,Z1765,Z2859,Z4131⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1156 85),Z2053,Z3204⟩,⟨(R u10 (R u1 Z414 1) 10),Z1341,(R u127 Z2425 127),Z3606⟩,⟨Z700,Z1544,Z2674,Z3951⟩,⟨Z968,(R u36 Z1821 36),Z2908,Z968⟩⟩,⟨⟨(R u65 Z128 65),Z1194,Z2188,Z3319⟩,⟨(R u42 (R u10 Z479 10) 42),(R Z1392 u92 92),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3754⟩,⟨Z797,(R u127 Z1586 127),(R Z2777 u53 53),Z4018⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2932 121),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z162,Z1222,(R u37 Z2290 37),Z3427⟩,⟨Z547,Z1496,Z2610,Z3866⟩,⟨Z894,Z1646,Z2812,Z4055⟩,⟨(R u85 Z1060 85),(R u37 Z1960 37),(R u121 Z2981 121),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1112 85),(R u36 Z2022 36),(R u121 Z3138 121)⟩,⟨(R (R Z347 u69 69) u79 79),(R Z1282 u81 81),(R Z2380 u106 106),Z3517⟩,⟨(R (R Z617 u74 74) u92 92),Z1529,(R u60 (R u36 Z2655 36) 60),Z3925⟩,⟨Z936,(R u36 Z1773 36),(R (R Z2880 u64 64) u184 184),Z4139⟩⟩,⟨⟨Z88,(R u85 Z1167 85),(R Z2060 u100 100),(R Z3208 u128 128)⟩,⟨(R u65 Z449 65),Z1358,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3612⟩,⟨Z721,Z1550,(R (R Z2694 u100 100) u124 124),Z3957⟩,⟨Z972,(R u36 Z1831 36),(R u57 Z2919 57),Z972⟩⟩,⟨⟨Z141,Z1200,Z2214,Z3325⟩,⟨Z516,(R u21 Z1456 21),Z2560,Z3765⟩,⟨(R Z802 u15 15),(R Z1600 u79 79),Z2792,Z4026⟩,⟨Z1019,(R u37 Z1911 37),(R u121 Z2936 121),Z1019⟩⟩,⟨⟨Z178,Z1227,(R u101 Z2304 101),Z3469⟩,⟨(R Z559 u79 79),Z1504,(R Z2618 u179 179),Z3895⟩,⟨Z901,(R Z1656 u128 128),(R (R Z2832 u53 53) u63 63),Z4061⟩,⟨Z1076,(R u37 Z1972 37),(R u57 Z3013 57),Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1131 21),(R u36 Z2030 36),Z3158⟩,⟨(R Z376 u136 136),(R u10 Z1305 10),(R (R Z2406 u15 15) u63 63),Z3524⟩,⟨Z651,Z1536,Z2660,Z3933⟩,⟨Z944,(R Z1791 u33 33),(R (R Z2885 u64 64) u184 184),Z4150⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1171 85),(R u57 (R u42 Z2074 42) 57),(R (R u127 Z3258 127) u128 128)⟩,⟨(R u42 (R u10 Z466 10) 42),(R (R Z1365 u28 28) u155 155),(R Z2482 u128 128),Z3661⟩,⟨Z789,(R Z1575 u63 63),Z2753,(R (R Z3965 u15 15) u79 79)⟩,⟨Z982,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u57 Z2924 57),Z982⟩⟩,⟨⟨(R u36 Z150 36),Z1213,Z2220,Z3352⟩,⟨Z528,(R Z1470 u157 157),(R (R Z2567 u58 58) u178 178),Z3810⟩,⟨Z817,Z1614,Z2796,Z4035⟩,⟨Z1038,(R u101 Z1935 101),(R u121 Z2940 121),Z1038⟩⟩,⟨⟨(R Z191 u100 100),Z1235,(R u101 Z2320 101),Z3475⟩,⟨(R u10 Z567 10),Z1512,Z2641,Z3902⟩,⟨Z920,(R u42 (R u36 Z1723 36) 42),(R u127 Z2840 127),Z4071⟩,⟨(R u21 Z1080 21),(R u101 Z1988 101),(R u127 (R u121 Z3037 121) 127),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1142 21),Z2046,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z404,(R (R Z1337 u74 74) u92 92),Z2413,Z3598⟩,⟨(R (R Z670 u69 69) u79 79),Z1540,(R u60 (R u36 Z2664 36) 60),Z3943⟩,⟨Z956,(R (R Z1813 u97 97) u100 100),Z2897,Z956⟩⟩,⟨⟨(R u65 Z116 65),Z1189,(R (R Z2112 u97 97) u106 106),(R (R u127 Z3262 127) u128 128)⟩,⟨(R u42 (R u10 Z474 10) 42),(R Z1388 u92 92),Z2488,Z3670⟩,⟨Z793,(R (R Z1579 u15 15) u63 63),Z2767,(R (R Z3973 u15 15) u79 79)⟩,⟨Z989,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2928 57),Z989⟩⟩,⟨⟨(R u36 Z157 36),Z1217,(R (R (R Z2270 u100 100) u106 106) u124 124),Z3415⟩,⟨(R Z538 u15 15),(R u85 Z1484 85),Z2591,Z3820⟩,⟨Z821,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2802 u117 117),Z4043⟩,⟨(R u21 Z1044 21),(R u101 Z1939 101),(R u121 Z2944 121),(R u21 Z1044 21)⟩⟩,⟨⟨Z288,(R u57 Z1251 57),Z2359,Z3493⟩,⟨Z596,Z1516,Z2646,Z3910⟩,⟨Z924,(R u42 Z1729 42),(R u127 Z2850 127),Z4124⟩,⟨(R u21 Z1085 21),(R u101 Z1998 101),(R u121 Z3041 121),(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1108 85),(R u36 Z2016 36),(R (R Z3129 u53 53) u63 63)⟩,⟨(R (R Z326 u5 5) u15 15),(R u121 Z1274 121),Z2375,Z3503⟩,⟨(R (R Z614 u74 74) u92 92),Z1524,Z2651,(R (R Z3919 u15 15) u79 79)⟩,⟨Z929,(R u36 Z1770 36),Z2863,Z4133⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1157 85),Z2057,(R Z3205 u128 128)⟩,⟨(R u10 (R u1 Z415 1) 10),Z1352,(R Z2430 u79 79),Z3608⟩,⟨(R Z718 u74 74),Z1545,Z2677,Z3952⟩,⟨Z969,(R u36 Z1822 36),(R Z2909 u128 128),Z969⟩⟩,⟨⟨(R u65 Z129 65),Z1195,(R (R Z2191 u44 44) u171 171),Z3321⟩,⟨(R u10 Z480 10),Z1393,Z2541,Z3755⟩,⟨(R Z798 u15 15),(R u127 Z1588 127),(R Z2778 u53 53),Z4019⟩,⟨(R (R Z1013 u28 28) u148 148),Z1905,(R u121 Z2933 121),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z172,Z1223,(R u37 Z2291 37),Z3430⟩,⟨Z548,Z1500,Z2613,Z3868⟩,⟨Z896,(R Z1653 u92 92),Z2813,Z4056⟩,⟨(R u85 Z1062 85),(R u37 Z1961 37),(R u60 (R u57 Z3001 57) 60),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1128,Z2025,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R (R Z350 u69 69) u79 79),Z1288,Z2382,Z3519⟩,⟨Z618,Z1530,(R u60 Z2656 60),Z3930⟩,⟨Z941,(R u36 Z1774 36),(R (R Z2881 u64 64) u184 184),Z4141⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1168 85),Z2064,Z3209⟩,⟨(R u65 Z450 65),(R (R Z1362 u28 28) u155 155),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3613⟩,⟨(R Z722 u74 74),Z1553,(R (R Z2697 u100 100) u124 124),Z3959⟩,⟨Z979,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u57 Z2921 57),Z979⟩⟩,⟨⟨Z147,Z1201,Z2217,Z3327⟩,⟨Z520,(R u21 Z1461 21),(R (R Z2562 u58 58) u178 178),Z3769⟩,⟨Z814,Z1606,Z2793,Z4027⟩,⟨Z1031,(R u101 Z1932 101),(R u121 Z2937 121),Z1031⟩⟩,⟨⟨Z181,Z1228,(R u101 Z2311 101),Z3470⟩,⟨(R Z564 u79 79),Z1507,(R Z2619 u179 179),Z3896⟩,⟨(R Z904 u17 17),(R (R Z1657 u92 92) u128 128),(R u127 Z2837 127),Z4063⟩,⟨(R u21 Z1077 21),(R u101 Z1985 101),(R u57 Z3014 57),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1133 21),Z2031,Z3167⟩,⟨Z400,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2408 u15 15) u63 63),Z3525⟩,⟨Z654,Z1537,(R u60 (R u36 Z2661 36) 60),Z3936⟩,⟨Z945,Z1808,Z2888,Z4152⟩⟩,⟨⟨(R u1 Z103 1),Z1182,(R u121 Z2102 121),(R (R u127 Z3259 127) u128 128)⟩,⟨(R u42 (R u10 Z469 10) 42),(R (R Z1366 u28 28) u155 155),(R Z2484 u128 128),Z3663⟩,⟨Z790,(R (R Z1576 u15 15) u63 63),Z2764,(R (R Z3966 u15 15) u79 79)⟩,⟨(R Z983 u81 81),(R u37 Z1873 37),(R u57 Z2925 57),(R Z983 u81 81)⟩⟩,⟨⟨(R u36 Z151 36),Z1214,Z2221,Z3384⟩,⟨Z532,(R u85 Z1475 85),Z2588,Z3813⟩,⟨Z818,Z1620,Z2797,Z4040⟩,⟨(R Z1039 u92 92),(R u101 Z1936 101),(R u121 Z2941 121),(R Z1039 u92 92)⟩⟩,⟨⟨Z284,(R u57 Z1239 57),(R u101 Z2322 101),Z3488⟩,⟨Z570,Z1513,Z2642,Z3903⟩,⟨Z921,(R u36 Z1724 36),(R u127 Z2841 127),Z4072⟩,⟨(R u21 Z1081 21),(R u101 Z1995 101),(R u127 (R u121 Z3038 121) 127),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1143 21),Z2047,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z405,(R (R Z1338 u74 74) u92 92),(R u127 Z2414 127),Z3601⟩,⟨Z671,Z1541,(R u60 Z2665 60),Z3944⟩,⟨(R Z959 u17 17),(R (R Z1814 u97 97) u100 100),Z2901,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z117 65),Z1191,(R u42 (R u10 Z2126 10) 42),(R u127 Z3263 127)⟩,⟨(R u42 (R u10 Z475 10) 42),(R Z1389 u92 92),(R u57 Z2490 57),Z3690⟩,⟨Z794,Z1580,Z2768,(R (R Z3974 u15 15) u79 79)⟩,⟨Z990,(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z990⟩⟩,⟨⟨(R u36 Z159 36),Z1219,(R (R (R Z2273 u100 100) u106 106) u124 124),Z3417⟩,⟨Z541,(R u85 Z1487 85),Z2592,Z3823⟩,⟨Z822,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2803 u117 117),Z4046⟩,⟨(R u21 Z1046 21),(R u101 Z1941 101),(R u121 Z2945 121),(R u21 Z1046 21)⟩⟩,⟨⟨Z291,(R Z1256 u17 17),Z2365,Z3495⟩,⟨Z598,Z1518,Z2647,Z3911⟩,⟨Z925,(R u42 Z1732 42),Z2851,Z4125⟩,⟨(R u85 Z1103 85),(R u101 Z1999 101),Z3105,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1109 85),(R u36 Z2017 36),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z333,(R u121 Z1277 121),(R Z2376 u106 106),Z3505⟩,⟨(R (R Z615 u74 74) u92 92),Z1525,(R u60 Z2652 60),Z3923⟩,⟨(R Z930 u81 81),(R u36 Z1771 36),Z2869,Z4134⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1159 85),(R Z2058 u100 100),(R Z3206 u128 128)⟩,⟨(R u65 Z443 65),Z1353,Z2435,Z3610⟩,⟨(R Z719 u74 74),Z1546,Z2680,Z3953⟩,⟨Z970,(R u36 Z1825 36),(R Z2910 u128 128),Z970⟩⟩,⟨⟨(R u65 Z130 65),Z1197,(R (R Z2193 u44 44) u171 171),Z3322⟩,⟨Z512,(R u21 Z1449 21),Z2547,Z3756⟩,⟨(R Z799 u15 15),(R u127 Z1592 127),Z2790,Z4024⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1906 37),(R u121 Z2934 121),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z173,Z1224,(R u37 Z2296 37),Z3445⟩,⟨Z554,Z1501,(R Z2615 u179 179),Z3871⟩,⟨Z898,(R (R Z1654 u92 92) u128 128),(R (R Z2827 u53 53) u63 63),Z4057⟩,⟨(R u85 Z1066 85),(R u37 Z1969 37),(R u60 (R u57 Z3002 57) 60),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨Z35,Z1129,(R u36 Z2028 36),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R (R Z352 u69 69) u79 79),(R u10 Z1294 10),Z2383,Z3521⟩,⟨(R (R Z640 u5 5) u15 15),Z1532,(R u60 Z2658 60),Z3931⟩,⟨Z942,(R u36 Z1775 36),(R Z2882 u184 184),Z4144⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1169 85),(R u57 (R u42 Z2067 42) 57),(R Z3210 u128 128)⟩,⟨(R Z455 u74 74),(R (R Z1363 u28 28) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3644⟩,⟨(R Z723 u74 74),Z1554,(R (R Z2698 u100 100) u124 124),(R (R Z3963 u15 15) u79 79)⟩,⟨Z980,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u57 Z2922 57),Z980⟩⟩,⟨⟨(R u36 Z148 36),Z1202,Z2218,Z3328⟩,⟨Z521,(R u21 Z1462 21),(R (R Z2563 u58 58) u178 178),Z3773⟩,⟨Z815,Z1608,Z2794,Z4030⟩,⟨(R Z1036 u92 92),(R u101 Z1933 101),(R u121 Z2938 121),(R Z1036 u92 92)⟩⟩,⟨⟨Z184,Z1230,(R u101 Z2313 101),Z3471⟩,⟨Z565,Z1510,Z2630,(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z906 u17 17),(R (R Z1658 u92 92) u128 128),Z2838,Z4069⟩,⟨(R u21 Z1078 21),(R u101 Z1986 101),(R u57 Z3015 57),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u21 Z1140 21),Z2035,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z401,(R (R Z1335 u74 74) u92 92),Z2409,Z3545⟩,⟨(R (R Z665 u69 69) u79 79),Z1538,(R u60 Z2662 60),Z3938⟩,⟨Z946,Z1810,Z2889,Z4163⟩⟩,⟨⟨(R u1 Z104 1),Z1187,(R u121 Z2106 121),(R (R u127 Z3260 127) u128 128)⟩,⟨(R u10 Z471 10),Z1381,(R Z2485 u128 128),Z3665⟩,⟨Z791,(R (R Z1577 u15 15) u63 63),Z2765,(R (R Z3971 u15 15) u79 79)⟩,⟨(R Z985 u81 81),(R u37 Z1875 37),(R u57 Z2926 57),(R Z985 u81 81)⟩⟩,⟨⟨Z155,Z1215,Z2222,Z3385⟩,⟨(R Z533 u15 15),(R u85 Z1481 85),Z2589,Z3816⟩,⟨Z819,(R (R Z1627 u28 28) u160 160),Z2798,Z4041⟩,⟨(R Z1040 u92 92),(R u101 Z1937 101),(R u121 Z2942 121),(R Z1040 u92 92)⟩⟩,⟨⟨Z285,(R u57 Z1242 57),Z2325,Z3489⟩,⟨(R u10 Z576 10),Z1514,Z2644,Z3908⟩,⟨Z922,(R u42 (R u36 Z1726 36) 42),Z2842,Z4075⟩,⟨(R u21 Z1082 21),(R u101 Z1996 101),(R u121 Z3039 121),(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1144 21),Z2051,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z406,(R Z1339 u74 74),(R u127 Z2416 127),Z3602⟩,⟨(R u10 Z683 10),Z1542,(R u36 Z2666 36),Z3945⟩,⟨(R Z962 u17 17),(R (R Z1815 u97 97) u100 100),(R Z2906 u128 128),(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z118 65),Z1192,(R (R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58) u170 170),Z3317⟩,⟨(R u42 (R u10 Z477 10) 42),(R Z1390 u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3752⟩,⟨Z795,(R u127 Z1583 127),Z2770,(R (R Z3977 u15 15) u79 79)⟩,⟨Z992,(R u101 Z1891 101),(R u121 Z2930 121),Z992⟩⟩,⟨⟨(R u36 Z160 36),Z1220,(R (R (R Z2275 u100 100) u106 106) u124 124),Z3420⟩,⟨Z542,(R u85 Z1490 85),Z2593,Z3825⟩,⟨(R Z824 u79 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2804 u117 117),Z4048⟩,⟨(R u21 Z1050 21),Z1958,(R u121 Z2977 121),(R u21 Z1050 21)⟩⟩,⟨⟨Z293,(R u121 Z1265 121),Z2369,Z3496⟩,⟨Z609,Z1519,Z2648,Z3914⟩,⟨Z926,Z1757,(R u127 Z2852 127),Z4126⟩,⟨(R u85 Z1104 85),(R u101 Z2000 101),(R u57 Z3111 57),(R u85 Z1104 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
