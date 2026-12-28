import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2060365 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178845) (lf 57349) (lf 57349)) (lf 10847144904496058220550) (lf 98531217785703672605851654) (lf 61029808136231)) (node (node (lf 79790579942186610048679940) (lf 15771828248) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906250925) (lf 7315497029) (lf 1067481769849749676)) (node (node (lf 46732801122323) (lf 15301640259) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834789) (lf 6174711828) (lf 68726725247036)) (node (lf 14899478670) (lf 12685058221) (lf 15101321431) (lf 3227941))) (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (lf 216195324652584968) (lf 40136939708425) (lf 7047274597)) (node (node (lf 110511187435657) (lf 16912449571) (lf 110511187435657) (lf 110511187435657)) (lf 4058562945784431820814) (lf 6376005711) (lf 508967238281003088)) (node (node (lf 47830433718279) (lf 13422649416) (lf 47830433718279) (lf 47830433718279)) (lf 1507506) (lf 123709622509769) (lf 16846282975)) (node (lf 12953329817) (lf 141300197728441) (lf 53332555735073) (lf 3178801))) (node (node (node (lf 13221798021) (lf 3309947) (lf 13221798021) (lf 13221798021)) (lf 6789194545579406164104) (lf 128107668906181) (lf 7047028777)) (node (node (lf 11745239183) (lf 12080144436) (lf 11745239183) (lf 11745239183)) (lf 62126769446957) (lf 1712209) (lf 2056419)) (node (node (lf 828750302635262088) (lf 15772336214) (lf 828750302635262088) (lf 828750302635262088)) (lf 4228358203) (lf 14832853147) (lf 3260675)) (node (lf 319523) (lf 1630403) (lf 9445746397716005191888) (lf 3326269))) (node (node (node (lf 1122313) (lf 15771762704) (lf 1122313) (lf 1122313)) (lf 1925293) (lf 12175328519692063703106) (lf 2056427)) (node (node (lf 7674566190327676371080) (lf 117660629778496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 797232803100295312) (lf 123709085573321) (lf 13946297033705294348346)) (node (node (lf 14832378011) (lf 15435956326) (lf 14832378011) (lf 14832378011)) (lf 68723570810925) (lf 16980353243) (lf 3277077)) (node (lf 125905692598437) (lf 125907571875973) (lf 486445941139456068) (lf 3227975)))) (node (node (node (node (lf 548871) (lf 3293533) (lf 548871) (lf 548871)) (lf 127005338443943) (lf 127008023060679) (lf 4353927054535982366758)) (node (node (lf 92918464454791) (lf 12080021539) (lf 92918464454791) (lf 92918464454791)) (lf 15906349229) (lf 14832771277) (lf 62129856897071)) (node (node (lf 46732801122309) (lf 876611) (lf 46732801122309) (lf 46732801122309)) (lf 32988906012708) (lf 52232641372183) (lf 141304224719085)) (node (lf 53328528744465) (lf 9298023808194401697964) (lf 1843423) (lf 3162407))) (node (node (node (lf 4630683653) (lf 3260781) (lf 4630683653) (lf 4630683653)) (lf 468400752277356552) (lf 468418346611163204) (lf 62129454243881)) (node (node (lf 1155085) (lf 13087604776) (lf 1155085) (lf 1155085)) (lf 11745419407) (lf 5302181903) (lf 508967238012370992)) (node (node (lf 18143619768341) (lf 14362001492) (lf 18143619768341) (lf 18143619768341)) (lf 12953526453) (lf 123159866687688) (lf 17181819102)) (node (lf 15101075617) (lf 141300197695649) (lf 53332622835744) (lf 3309873))) (node (node (node (lf 2617319431) (lf 92368640737296) (lf 2617319431) (lf 2617319431)) (lf 8560118009301034123400) (lf 8560262142083443769540) (lf 128108474212521)) (node (node (lf 927837190414786694) (lf 117659824472116) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446929) (lf 53331750412305) (lf 1859763)) (node (node (lf 972878685320454280) (lf 126458870415456) (lf 972878685320454280) (lf 972878685320454280)) (lf 8254906427) (lf 1810525) (lf 3350935)) (node (lf 29140078370853) (lf 46734412161093) (lf 9445746397715736690848) (lf 3277119))) (node (node (node (lf 22541666164743) (lf 92369177608216) (lf 22541666164743) (lf 22541666164743)) (lf 128655344124076) (lf 1925325) (lf 62129722662957)) (node (node (lf 7674638256168252833928) (lf 12885778496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 114912724066449) (lf 2056411)) (node (node (lf 14832607387) (lf 16912449643) (lf 14832607387) (lf 14832607387)) (lf 106115557187765) (lf 16980353229) (lf 3227927)) (node (lf 99517413499013) (lf 1026930679425286276) (lf 130307497681061) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3244383) (lf 1597573) (lf 1597573)) (lf 15503581351) (lf 118211393151111) (lf 131407143297191)) (node (node (lf 110512261111943) (lf 13422362659) (lf 110512261111943) (lf 110512261111943)) (lf 3288719399) (lf 15906480325) (lf 16040911055)) (node (node (lf 99516071190675) (lf 1597552) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447589) (lf 64877025083414) (lf 139104127525053)) (node (lf 1297089471455625232) (lf 1581121) (lf 14967038159) (lf 3309863))) (node (node (node (lf 10000343173) (lf 3211631) (lf 10000343173) (lf 10000343173)) (lf 97318121824393) (lf 114912455614661) (lf 62129454227529)) (node (node (lf 112709673787525) (lf 123156577386536) (lf 112709673787525) (lf 112709673787525)) (lf 1450033) (lf 14966989007) (lf 1007715)) (node (node (lf 17593863946260) (lf 876628) (lf 17593863946260) (lf 17593863946260)) (lf 12953526425) (lf 1794139) (lf 17248821441)) (node (lf 12953329809) (lf 1153027620096901280) (lf 141302345490641) (lf 3277107))) (node (node (node (lf 4765048839) (lf 13087408144) (lf 4765048839) (lf 4765048839)) (lf 876589) (lf 8560262142083443769480) (lf 1925227)) (node (node (lf 2951623176328392572936) (lf 12080472116) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 106114751783081) (lf 62128917192781) (lf 16980549813)) (node (node (lf 1269907) (lf 138553498501216) (lf 1269907) (lf 1269907)) (lf 1126003273486450842) (lf 53332555767885) (lf 3293449)) (node (lf 55528088969221) (lf 55530236715013) (lf 106993846205060452603936802) (lf 3178821))) (node (node (node (lf 22541129293829) (lf 13087473688) (lf 22541129293829) (lf 22541129293829)) (lf 7315267629) (lf 1794243) (lf 68726792429613)) (node (node (lf 3422740499) (lf 13422362691) (lf 3422740499) (lf 3422740499)) (lf 11289668610479358230546) (lf 941365585509941392) (lf 68727732019293)) (node (lf 990895282853200012) (lf 139100906021045) (lf 53332690001999) (lf 3195163)) (node (lf 810742502202318980) (lf 56630151028807) (lf 9003074085041039229092) (lf 3293515)))) (node (node (node (node (lf 106662426886276) (lf 3342687) (lf 106662426886276) (lf 106662426886276)) (lf 26940786663461) (lf 8486466154191170060422) (lf 1071984270166769830)) (node (node (lf 92919001325701) (lf 15301640227) (lf 92919001325701) (lf 92919001325701)) (lf 3154436111) (lf 15906480269) (lf 62129856946257)) (node (node (lf 99516071190661) (lf 117661166649416) (lf 99516071190661) (lf 99516071190661)) (lf 9002839869819446395028) (lf 122060287959250) (lf 9445872513899808129212)) (node (lf 1319057) (lf 35738289143856) (lf 1843297) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (lf 101716705222821) (lf 128107668906183) (lf 57731139051561)) (node (node (lf 13758734477) (lf 15771959336) (lf 13758734477) (lf 13758734477)) (lf 62126769446959) (lf 13893165199) (lf 2056437)) (node (node (lf 101715094446217) (lf 123159664394326) (lf 101715094446217) (lf 101715094446217)) (lf 101716973658265) (lf 549490837760466970) (lf 3187075)) (node (lf 123705863905425) (lf 565315) (lf 141302345474257) (lf 3195197))) (node (node (node (lf 11208351879) (lf 123154966773776) (lf 11208351879) (lf 11208351879)) (lf 876603) (lf 647235) (lf 1007723)) (node (node (lf 97316511015053) (lf 12885450816) (lf 97316511015053) (lf 97316511015053)) (lf 97318390276241) (lf 62128917192721) (lf 7986798679)) (node (node (lf 12550627475) (lf 15301738596) (lf 12550627475) (lf 12550627475)) (lf 68723570860085) (lf 12839492374438441861196) (lf 3260685)) (node (lf 88255274378863047984037892) (lf 97926681079912863791333380) (lf 59930162520101) (lf 3293509))) (node (node (node (lf 22541666230281) (lf 123155503644696) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 5436448837) (lf 139104127590605)) (node (node (lf 945853788618653843) (lf 14362001475) (lf 945853788618653843) (lf 945853788618653843)) (lf 1532083) (lf 14698569875) (lf 68727664902236)) (node (lf 10738679950) (lf 139101174472885) (lf 123710025195735) (lf 3293473)) (node (lf 25841275035655) (lf 56630687948871) (lf 9003074085041038983332) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3195229) (lf 155653) (lf 155653)) (lf 10847144907794593103878) (lf 98531217821735768159698950) (lf 4353927054535982596166)) (node (node (lf 79791760533807327459983364) (lf 10201464856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12684992677) (lf 7315628109) (lf 1135037413930401964)) (node (node (lf 29138736029701) (lf 15302418532) (lf 29138736029701) (lf 29138736029701)) (lf 33538661834773) (lf 5704810516) (lf 141304224768237)) (node (lf 14899429518) (lf 139100905971885) (lf 15101321431) (lf 3260709))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1409392645) (lf 1409392645)) (lf 468400752277372964) (lf 57729259986953) (lf 57731273498665)) (node (node (lf 110512261177481) (lf 98967321215016) (lf 110512261177481) (lf 110512261177481)) (lf 11879702695) (lf 7449747535) (lf 508967238281003056)) (node (node (lf 1252013892092182534) (lf 15772221512) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 12349489318) (lf 123709622509721) (lf 140754267521246)) (node (lf 15100813465) (lf 106115557105825) (lf 53332622934096) (lf 3211569))) (node (node (node (lf 7231862348606289805445) (lf 3342715) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034123428) (lf 119310502109321) (lf 128108608659657)) (node (node (lf 13892722831) (lf 13087703092) (lf 13892722831) (lf 13892722831)) (lf 35737416572945) (lf 53331750412361) (lf 2056403)) (node (node (lf 972865490711117960) (lf 14362214486) (lf 972865490711117960) (lf 972865490711117960)) (lf 4094124083) (lf 14967070875) (lf 3293443)) (node (lf 417827) (lf 1728707) (lf 8302034753247350751392) (lf 3162431))) (node (node (node (lf 13745036271623) (lf 9664593936) (lf 13745036271623) (lf 13745036271623)) (lf 1532079) (lf 1695949) (lf 1941613)) (node (node (lf 7674638247921714299016) (lf 123158187999296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 864788446912544912) (lf 114912858284177) (lf 2072827)) (node (node (lf 10403094669) (lf 138553901154406) (lf 10403094669) (lf 10403094669)) (lf 11658630518499585720364) (lf 139103322218701) (lf 3293461)) (node (lf 99517145063557) (lf 125907840311429) (lf 486445941139456036) (lf 3260743)))) (node (node (node (node (lf 548883) (lf 3342685) (lf 548883) (lf 548883)) (lf 11342766215) (lf 118210990497927) (lf 131407277777095)) (node (node (lf 110510650499207) (lf 12885426211) (lf 110510650499207) (lf 110510650499207)) (lf 15906218125) (lf 15906513101) (lf 62129856700463)) (node (node (lf 10182836929063844724740) (lf 1925187) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 32988906012692) (lf 64877494984774) (lf 141304224719037)) (node (lf 53330676293657) (lf 174826644299834) (lf 14967070935) (lf 3211559))) (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (lf 97318121824421) (lf 468414498119122952) (lf 7047274569)) (node (node (lf 1207006484530044932) (lf 109962437656616) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 16040452263) (lf 7449862223) (lf 508966138500743216)) (node (node (lf 13745439023113) (lf 15033172052) (lf 13745439023113) (lf 13745439023113)) (lf 12416622761) (lf 123159866687640) (lf 16779165918)) (node (lf 10805780625) (lf 141300197630113) (lf 53332488618016) (lf 3162419))) (node (node (node (lf 4764803079) (lf 98965710602256) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034107016) (lf 7969930299079227113608) (lf 128108541542568)) (node (node (lf 1187857) (lf 123157382692916) (lf 1187857) (lf 1187857)) (lf 91880723694654925561987088) (lf 62127843434513) (lf 1728691)) (node (node (lf 7969822190145161560200) (lf 15033262176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959840795) (lf 53332555817045) (lf 3178761)) (node (lf 55528357437477) (lf 55530505183301) (lf 9445746396616225063072) (lf 3309887))) (node (node (node (lf 40133852209159) (lf 98966247473176) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 1695939) (lf 68727060930637)) (node (node (lf 1204243) (lf 15772155968) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 123709085556881) (lf 2056379)) (node (node (lf 846764701211852940) (lf 16913358972) (lf 846764701211852940) (lf 846764701211852940)) (lf 12953559227) (lf 1135030266232520908) (lf 3277079)) (node (lf 125906229502117) (lf 1026932878448541828) (lf 130307497435301) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (lf 15503515783) (lf 127008023044231) (lf 1071984270166999238)) (node (node (lf 84122371432581) (lf 688163) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 13758931085) (lf 16040911023)) (node (node (lf 12147925139) (lf 16912449603) (lf 12147925139) (lf 12147925139)) (lf 6936804533563976614036) (lf 119311441748167) (lf 9445872513900345131228)) (node (lf 1297089473536073752) (lf 35738356260897) (lf 14967038159) (lf 3326247))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (lf 128104984289447) (lf 119310502125765) (lf 62129454227497)) (node (node (lf 11611021453) (lf 125355600674856) (lf 11611021453) (lf 11611021453)) (lf 35737416622121) (lf 16040730831) (lf 1007667)) (node (node (lf 13745371906056) (lf 1925204) (lf 13745371906056) (lf 13745371906056)) (lf 12416524441) (lf 6376104027) (lf 141304224555201)) (node (lf 15100813457) (lf 1153027620096835744) (lf 141302345490593) (lf 3309875))) (node (node (node (lf 9597689991) (lf 109960827043856) (lf 9597689991) (lf 9597689991)) (lf 385059) (lf 8560262142083443753096) (lf 893035)) (node (node (lf 2951695233922430500872) (lf 15772057652) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 97318524493969) (lf 62128917192777) (lf 16443547829)) (node (node (lf 1532059) (lf 126459138850916) (lf 1532059) (lf 1532059)) (lf 1548349) (lf 68725987057749) (lf 3326217)) (node (lf 55528894341157) (lf 55531042086981) (lf 15504023779) (lf 3195205))) (node (node (node (lf 22541666164741) (lf 109961363914776) (lf 22541666164741) (lf 22541666164741)) (lf 4094009381) (lf 1925339) (lf 110016382146554406048989228)) (node (node (lf 14161191059) (lf 13423370312) (lf 14161191059) (lf 14161191059)) (lf 1482931) (lf 1008921229322190992) (lf 68727732019261)) (node (lf 990895282853150860) (lf 16980091067) (lf 12913153249393756520526) (lf 3244315)) (node (lf 1026915284316102788) (lf 56630687899719) (lf 8707908163813707907236) (lf 3342667)))) (node (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 8486466157489704943750) (lf 1071983720075411622)) (node (node (lf 110511187370117) (lf 15435874339) (lf 110511187370117) (lf 110511187370117)) (lf 7449468967) (lf 8707854109071898083468) (lf 62129856946225)) (node (node (lf 12147925125) (lf 123158724870216) (lf 12147925125) (lf 12147925125)) (lf 9002857884217955877012) (lf 118761685926086) (lf 9335178535360133824700)) (node (lf 1581217) (lf 35738289143840) (lf 53332690051153) (lf 3260715))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (lf 97318121808009) (lf 119310502125705) (lf 7584161865)) (node (node (lf 918828891648401540) (lf 11275206696) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416605737) (lf 16040845519) (lf 2007267)) (node (node (lf 119309428007061) (lf 125358687682646) (lf 119309428007061) (lf 119309428007061)) (lf 106115288604825) (lf 14967087323) (lf 3195139)) (node (lf 123708011454617) (lf 581699) (lf 141302345441489) (lf 3244349))) (node (node (node (lf 13355835527) (lf 125353990062096) (lf 13355835527) (lf 13355835527)) (lf 10994736881380318609442) (lf 745551) (lf 1941739)) (node (node (lf 114910844559501) (lf 13087801408) (lf 114910844559501) (lf 114910844559501)) (lf 106114751766673) (lf 101553310987325458780586000) (lf 2056315)) (node (node (lf 10805797013) (lf 138553766936676) (lf 10805797013) (lf 10805797013)) (lf 35738221977645) (lf 12839492372788973043788) (lf 3211535)) (node (lf 88255274414894044026257412) (lf 97926681115943859833552900) (lf 55531981545509) (lf 3342661))) (node (node (node (lf 40133852274697) (lf 125354526933016) (lf 40133852274697) (lf 40133852274697)) (lf 11879686309) (lf 6241787981) (lf 139104127590573)) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (lf 1466515) (lf 981902380672499858) (lf 68727664902204)) (node (lf 122056529363086) (lf 12953559213) (lf 15101321435) (lf 3326241)) (node (lf 56628003282983) (lf 56630151012359) (lf 1892455) (lf 3260753))))) (node (node (node (node (node (lf 548869) (lf 3244381) (lf 548869) (lf 548869)) (lf 11745435815) (lf 118211393167559) (lf 4353927054535982596134)) (node (node (lf 79791760605864921497911300) (lf 138548666662936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11611185293) (lf 7315496973) (lf 1957999)) (node (node (lf 46730922074117) (lf 15435874371) (lf 46730922074117) (lf 46730922074117)) (lf 29140480991253) (lf 50583239688212) (lf 141304224768221)) (node (lf 1318945) (lf 16980091061) (lf 15101321423) (lf 3309861))) (node (node (node (lf 4630618117) (lf 3195245) (lf 4630618117) (lf 4630618117)) (lf 468396903785332744) (lf 44535120437257) (lf 7584161895)) (node (node (lf 110512261243017) (lf 105564391079976) (lf 110512261243017) (lf 110512261243017)) (lf 11879702671) (lf 6375989319) (lf 4169459615997977296944)) (node (node (lf 1252047976952643590) (lf 13422690376) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 1507494) (lf 119311441666201) (lf 17181917422)) (node (lf 12953329809) (lf 141300197728433) (lf 436900847076114464) (lf 3244337))) (node (node (node (lf 1105927) (lf 83572547584016) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 128107668971721) (lf 128108608659625)) (node (node (lf 11745222791) (lf 109963242962996) (lf 11745222791) (lf 11745222791)) (lf 62126769446953) (lf 62127843434569) (lf 2056371)) (node (node (lf 972878685320454292) (lf 138552827412566) (lf 972878685320454292) (lf 972878685320454292)) (lf 8254890043) (lf 14698569883) (lf 3318163)) (node (lf 811043) (lf 1859779) (lf 9445746397716005191840) (lf 3211583))) (node (node (node (lf 22541129293831) (lf 138548129792016) (lf 22541129293831) (lf 22541129293831)) (lf 1925295) (lf 1679555) (lf 68727060930661)) (node (node (lf 7674638256168252850316) (lf 125357211287616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 864788446912512144) (lf 123709085573265) (lf 16980599003)) (node (node (lf 12684845205) (lf 917611) (lf 12684845205) (lf 12684845205)) (lf 11658900736126696767532) (lf 15101305037) (lf 3326229)) (node (lf 125906229469349) (lf 1026932878649893058) (lf 468429893160960036) (lf 3293511)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162463) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503532199) (lf 127007083520135) (lf 131407277777063)) (node (node (lf 92919001325703) (lf 548899) (lf 92919001325703) (lf 92919001325703)) (lf 8707709976289488437388) (lf 14027432077) (lf 13503521126143666798638)) (node (node (lf 10182981044251920580612) (lf 1925315) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 29140413874196) (lf 51682885550102) (lf 141304224653533)) (node (lf 53330676293649) (lf 174826644299822) (lf 14967070935) (lf 3227943))) (node (node (node (lf 2508919334607006007301) (lf 3342701) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 101716168335525) (lf 468418346611163144) (lf 7047274537)) (node (node (lf 9731940485) (lf 11274977320) (lf 9731940485) (lf 9731940485)) (lf 16040452239) (lf 6375989263) (lf 1007735)) (node (node (lf 18143619768329) (lf 15301640276) (lf 18143619768329) (lf 18143619768329)) (lf 12416622745) (lf 119311374549144) (lf 17249050849)) (node (lf 12953329817) (lf 869298094524989600) (lf 123710025179345) (lf 3195187))) (node (node (node (lf 2617434119) (lf 105562780467216) (lf 2617434119) (lf 2617434119)) (lf 385069) (lf 8560226109437932765320) (lf 128108541313192)) (node (node (lf 44533509398541) (lf 125356405981236) (lf 44533509398541) (lf 44533509398541)) (lf 91882494582086001678942224) (lf 53331750395977) (lf 1126034062429536434)) (node (node (lf 155035032051730) (lf 15772418144) (lf 155035032051730) (lf 155035032051730)) (lf 4501284810151336230938) (lf 68725987057755) (lf 3211529)) (node (lf 29139809902597) (lf 55531042054213) (lf 1859683) (lf 3326271))) (node (node (node (lf 40134925950983) (lf 105563317338136) (lf 40134925950983) (lf 40134925950983)) (lf 3288703013) (lf 1794255) (lf 68727060930605)) (node (node (lf 1543675923) (lf 12885819456) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 123709085524113) (lf 16846119099)) (node (node (lf 990879889287708812) (lf 16912449648) (lf 990879889287708812) (lf 990879889287708812)) (lf 139101174472891) (lf 1826911) (lf 3293463)) (node (lf 125905692565637) (lf 1630279) (lf 134705543946405) (lf 3244363)))) (node (node (node (node (lf 1597575) (lf 3293535) (lf 1597575) (lf 1597575)) (lf 1035923583082487942) (lf 7896134315035445444742) (lf 1071984270166999206)) (node (node (lf 92918464454789) (lf 14362001443) (lf 92918464454789) (lf 92918464454789)) (lf 7449485359) (lf 15906611405) (lf 16040714415)) (node (node (lf 10268876933) (lf 16913031292) (lf 10268876933) (lf 10268876933)) (lf 9002857885867424759972) (lf 122610110881991) (lf 9445872513900345131196)) (node (lf 1297089473536073744) (lf 35738221944865) (lf 1827031) (lf 3162411))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (lf 101716168335497) (lf 110514274869385) (lf 7047258185)) (node (node (lf 13758505101) (lf 126455112319016) (lf 13758505101) (lf 13758505101)) (lf 26941189333009) (lf 14966972615) (lf 811059)) (node (node (lf 17593863946248) (lf 917588) (lf 17593863946248) (lf 17593863946248)) (lf 106115288703145) (lf 8255152219) (lf 141304157438144)) (node (lf 15101075617) (lf 1153027619828400288) (lf 123709890961617) (lf 3326259))) (node (node (node (lf 11208302727) (lf 9664364560) (lf 11208302727) (lf 11208302727)) (lf 483375) (lf 647245) (lf 909419)) (node (node (lf 2951695242168969052168) (lf 12080513076) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 106114751783057) (lf 53331750363153) (lf 974951)) (node (node (lf 1794203) (lf 15301697636) (lf 1794203) (lf 1794203)) (lf 35738222026805) (lf 68725987057741) (lf 3178765)) (node (lf 55528894275589) (lf 55531042021381) (lf 1876069) (lf 3227973))) (node (node (node (lf 40133852209157) (lf 10201235480) (lf 40133852209157) (lf 40133852209157)) (lf 7315234853) (lf 1053962173398220994) (lf 110016824881924623630434348)) (node (node (lf 12013756563) (lf 688195) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 14698602707) (lf 68727731888189)) (node (lf 14966595727) (lf 106115557138605) (lf 1576312652513886286) (lf 3211553)) (node (lf 1026919682631049348) (lf 47833655336967) (lf 9003056068993060733092) (lf 3178833)))) (node (node (node (node (lf 1409359877) (lf 3228003) (lf 1409359877) (lf 1409359877)) (lf 26940786663433) (lf 1646665) (lf 1908841)) (node (node (lf 110512261111941) (lf 1925155) (lf 110512261111941) (lf 110512261111941)) (lf 4228243471) (lf 1695823) (lf 62129856716849)) (node (node (lf 810731505810817156) (lf 125357748158536) (lf 810731505810817156) (lf 810731505810817156)) (lf 9002857885867424645268) (lf 122060287959238) (lf 9445872510601273245884)) (node (lf 1843361) (lf 35738289045536) (lf 53332690051105) (lf 3309867))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (lf 128104984289445) (lf 128106595147913) (lf 7584161833)) (node (node (lf 1216014783430647814) (lf 138549740404776) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 26941055115281) (lf 16040714383) (lf 2007251)) (node (node (lf 119309428072601) (lf 126458199326806) (lf 119309428072601) (lf 119309428072601)) (lf 864792845361676440) (lf 14832853203) (lf 3227907)) (node (lf 123708011454609) (lf 811075) (lf 123709622460577) (lf 3277117))) (node (node (node (lf 13356032135) (lf 126453501706256) (lf 13356032135) (lf 13356032135)) (lf 1433773) (lf 745539) (lf 1958123)) (node (node (lf 114910844690577) (lf 109964048269376) (lf 114910844690577) (lf 114910844690577)) (lf 106114751733905) (lf 101553901283135817486237712) (lf 8389615707)) (node (node (lf 10805797005) (lf 15435915366) (lf 10805797005) (lf 10805797005)) (lf 68723839311925) (lf 139103322218715) (lf 3178773)) (node (lf 99517413531813) (lf 125907840344261) (lf 57731139018789) (lf 3162439))) (node (node (node (lf 40134926016521) (lf 126454038577176) (lf 40134926016521) (lf 40134926016521)) (lf 12685025453) (lf 7315529805) (lf 130307497500845)) (node (node (lf 29138736029715) (lf 15033172035) (lf 29138736029715) (lf 29138736029715)) (lf 12550824083) (lf 51132995510293) (lf 68727664771132)) (node (lf 14899478682) (lf 139101174472877) (lf 15101321435) (lf 3178789)) (node (lf 56627600613383) (lf 56630687883271) (lf 61029808365639) (lf 3293521))))) (node (node (node (node (node (lf 155655) (lf 3277149) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 127007486189767) (lf 4353900032388126785574)) (node (node (lf 84122371432583) (lf 11274616867) (lf 84122371432583) (lf 84122371432583)) (lf 15906218149) (lf 14027432133) (lf 62129856897103)) (node (node (lf 46732801155093) (lf 15436636262) (lf 46732801155093) (lf 46732801155093)) (lf 33538661720085) (lf 1761367) (lf 139105067180221)) (node (lf 35736342700049) (lf 16980091053) (lf 15101321423) (lf 3326245))) (node (node (node (lf 2483200005) (lf 3244397) (lf 2483200005) (lf 2483200005)) (lf 468400752277372936) (lf 57729259970569) (lf 62129454243913)) (node (node (lf 7379454317793297612932) (lf 11274838056) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16040468655) (lf 7449731143) (lf 508967238280806448)) (node (node (lf 1253401) (lf 138551887888456) (lf 1253401) (lf 1253401)) (lf 1458342) (lf 123709622395033) (lf 17181917406)) (node (lf 15100813457) (lf 141300197695665) (lf 53332622934048) (lf 3260721))) (node (node (node (lf 1543577607) (lf 9663963152) (lf 1543577607) (lf 1543577607)) (lf 8560118005452542083208) (lf 128107132035209) (lf 128108608430249)) (node (node (lf 13892968591) (lf 12080283700) (lf 13892968591) (lf 13892968591)) (lf 62125695639569) (lf 62128917192783) (lf 1859795)) (node (node (lf 972878684850651272) (lf 125359358771296) (lf 972878684850651272) (lf 972878684850651272)) (lf 4228341811) (lf 9224371956933029675162) (lf 3326211)) (node (lf 1351717) (lf 1613893) (lf 9445746397716005126304) (lf 3244351))) (node (node (node (lf 40133315338247) (lf 10200834072) (lf 40133315338247) (lf 40133315338247)) (lf 1925307) (lf 1794253) (lf 62129722662989)) (node (node (lf 7674638256168252850312) (lf 126456722931776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 864788446778294416) (lf 123709085556937) (lf 16980598971)) (node (node (lf 14832328853) (lf 1925232) (lf 14832328853) (lf 14832328853)) (lf 11658900734477227950124) (lf 16980386013) (lf 3211543)) (node (lf 125905424130181) (lf 918844288368394372) (lf 486445941139210276) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 127008023109831) (lf 128108608413863)) (node (node (lf 110511187370119) (lf 1597475) (lf 110511187370119) (lf 110511187370119)) (lf 1433647) (lf 14832738501) (lf 13503516619794991923246)) (node (node (lf 10268876947) (lf 917571) (lf 10268876947) (lf 10268876947)) (lf 32988905898004) (lf 64877494984726) (lf 141304224653501)) (node (lf 1297071879269580816) (lf 174826577149998) (lf 1827035) (lf 3260711))) (node (node (node (lf 9463472261) (lf 3162479) (lf 9463472261) (lf 9463472261)) (lf 101716705222823) (lf 468418346611146760) (lf 7584161893)) (node (node (lf 95117487743109) (lf 117659019165736) (lf 95117487743109) (lf 95117487743109)) (lf 1071953480082833550) (lf 14027448519) (lf 974899)) (node (node (lf 18143619751945) (lf 15435874388) (lf 18143619751945) (lf 18143619751945)) (lf 12953526441) (lf 123159866572952) (lf 17249050817)) (node (lf 15100813465) (lf 1153027620096901296) (lf 141302345490649) (lf 3227955))) (node (node (node (lf 4764917767) (lf 9664225296) (lf 4764917767) (lf 4764917767)) (lf 483373) (lf 8560262138234951729288) (lf 128108407095464)) (node (node (lf 1771031555610981269512) (lf 126455917625396) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 91882494649641645491191824) (lf 62127843418185) (lf 16980549861)) (node (node (lf 155037179535378) (lf 15033303136) (lf 155037179535378) (lf 155037179535378)) (lf 12685107355) (lf 68725718605909) (lf 3227913)) (node (lf 55528894308389) (lf 46734143692805) (lf 6913040483) (lf 3350935))) (node (node (node (lf 13745036271621) (lf 10201096216) (lf 13745036271621) (lf 13745036271621)) (lf 4094042157) (lf 1925327) (lf 68726792429645)) (node (node (lf 3422724115) (lf 138551351017536) (lf 3422724115) (lf 3422724115)) (lf 3959840787) (lf 1008921229322191048) (lf 2072701)) (node (lf 990895282853200020) (lf 12685107381) (lf 53332690034775) (lf 3326231)) (node (lf 125906229436549) (lf 47834058006599) (lf 9003074085041039229124) (lf 3260747)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 8486430125394151096454) (lf 1044962122311188646)) (node (node (lf 110510650499205) (lf 15033172003) (lf 110510650499205) (lf 110510650499205)) (lf 4228243495) (lf 14832738445) (lf 1076488969238724782)) (node (node (lf 12147957909) (lf 13422461000) (lf 12147957909) (lf 12147957909)) (lf 9002857885867424759956) (lf 999917878962176198) (lf 9445872513900345000124)) (node (lf 1319065) (lf 292768064666468384) (lf 1827023) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (lf 128105521160359) (lf 119311039013063) (lf 7047258153)) (node (node (lf 11610988677) (lf 11275165736) (lf 11610988677) (lf 11610988677)) (lf 62125695688745) (lf 16040714439) (lf 67078128943154)) (node (node (lf 17593863929864) (lf 16912449620) (lf 17593863929864) (lf 17593863929864)) (lf 106115288703129) (lf 8255168603) (lf 3162371)) (node (lf 106113677861009) (lf 1597507) (lf 141302345474265) (lf 3178813))) (node (node (node (lf 13355786375) (lf 117657408552976) (lf 13355786375) (lf 13355786375)) (lf 876591) (lf 745549) (lf 876643)) (node (node (lf 2951695242168969035784) (lf 138550545711156) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 106114751766697) (lf 62127843385361) (lf 974935)) (node (node (lf 12550627475) (lf 15772450916) (lf 12550627475) (lf 12550627475)) (lf 68723839311931) (lf 68725718556749) (lf 3244301)) (node (lf 88253503491431971867082756) (lf 97926090784102505085681668) (lf 59930162520133) (lf 3260741))) (node (node (node (lf 40134925950981) (lf 117657945423896) (lf 40134925950981) (lf 40134925950981)) (lf 4094009357) (lf 1679437) (lf 110016824868412175078228012)) (node (node (lf 14161240211) (lf 1597524) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 14430134419) (lf 68726792364093)) (node (lf 14966546575) (lf 12953559221) (lf 1576312102422495310) (lf 3244321)) (node (lf 1368103) (lf 56629748359175) (lf 9003074083391570215076) (lf 3211601)))) (node (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (lf 26940786647049) (lf 44535120453701) (lf 62129454243941)) (node (node (lf 92919001391241) (lf 917539) (lf 92919001391241) (lf 92919001391241)) (lf 7449600047) (lf 5436465223) (lf 62129722499121)) (node (node (lf 47830433718291) (lf 126457259802696) (lf 47830433718291) (lf 47830433718291)) (lf 12349489318) (lf 122060220809414) (lf 17248936159)) (node (lf 10805780625) (lf 35738154827808) (lf 53332689952801) (lf 3326251))) (node (node (node (lf 13221666949) (lf 3277179) (lf 13221666949) (lf 13221666949)) (lf 128105521225897) (lf 114912455598217) (lf 62129453998121)) (node (node (lf 9731956871) (lf 105565196386356) (lf 9731956871) (lf 9731956871)) (lf 62125695672361) (lf 8781650092566125265038) (lf 2007219)) (node (node (lf 119309428007049) (lf 14362173526) (lf 119309428007049) (lf 119309428007049)) (lf 1531963) (lf 16846135515) (lf 3252619)) (node (lf 303139) (lf 1614019) (lf 141302345441441) (lf 3309885))) (node (node (node (lf 891803995215036551) (lf 9664552976) (lf 891803995215036551) (lf 891803995215036551)) (lf 1532077) (lf 876635) (lf 1925347)) (node (node (lf 6493974569610265067656) (lf 12885590080) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 864788446912544936) (lf 101553901350691461298487312) (lf 8389615675)) (node (node (lf 12684894363) (lf 15772467302) (lf 12684894363) (lf 12684894363)) (lf 68723839311917) (lf 15101305051) (lf 3227925)) (node (lf 95119098552453) (lf 112713432342661) (lf 59930162274341) (lf 3211591))) (node (node (node (lf 40134926082057) (lf 10201423896) (lf 40134926082057) (lf 40134926082057)) (lf 11879686285) (lf 6241755205) (lf 139104127393965)) (node (node (lf 46730922074131) (lf 15033983072) (lf 46730922074131) (lf 46730922074131)) (lf 1482805) (lf 6174711876) (lf 563017030879117372)) (node (lf 122056529363086) (lf 16980123837) (lf 123710025162959) (lf 3195173)) (node (lf 10846892702916925472774) (lf 98530627489893313900199942) (lf 56631493189671) (lf 3342673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b824b7c44509dd 0xfcc28546e18cb2 0xfe42b8850a92e3 0xc4c35f831c92e7) (w 0xc7617983208627 0x25d608a811703e1 0x172a4bbc6470899 0x124c05d49798e62)) (q (w 0x25f636983ea92f7 0x1c6638e86b90e31 0xc5a38ec1070615 0x145a4bfc377066e) (w 0x41c09849818b22 0x17cc35d85f89307 0x8d411883ac8be7 0x261615680c88bf3))) (q (q (w 0x1c8a4c3c6c90c29 0x15f423a49898d86 0x44c0b5498b8b0e 0x101428e498d82a2) (w 0x20cc3c7498f8afe 0x25440d488ee8f1f 0xce419b88a49323 0x26560d081489327)) (q (w 0x1c5a4cbc5cf0c05 0x1faa4ccc6e30e5e 0x11843ad899b907a 0x26760028001017a) (w 0x1c5a414c8331051 0xde44cc499f8dc6 0xde436889989343 0x269639885c49347)))) (q (q (q (w 0x26a60d489a78b12 0x24e24d5c6250d51 0x24624d6c91b0a4a 0x26b64d685230a4e) (w 0x23924d7c40b00bd 0x26c645288dd0c92 0x22924d9c64910f5 0x21b24dac3310666)) (q (w 0x26de4da8869065e 0x10244dcc20d0c2d 0x26f6204851a9377 0x238a4dfc5830a31) (w 0x1c524e0c8dd0a4e 0x102c28e49c38dc6 0x9a24e3c595138b 0x27260ee81e512ae))) (q (q (w 0x17a4e5c5811389 0x1cb44cf49cd841e 0x1dc641e8770933f 0x5e24e7c7670245) (w 0xb5c13449d1832e 0x1524331871a93a7 0xa7425680bc93ab 0x1d163a2876c817b)) (q (w 0x228a3b6c28704d1 0x275e4c988bf0676 0x11843ce88170fe1 0x102c00c49d984b6) (w 0x27760d083b493b7 0x1e7e12d87490f3d 0xc824efc20b0649 0x1ad42f249e185f6))))) (q (q (q (q (w 0xe14368871693c7 0x279e2ca851893cb 0x228a4f4c1970285 0x11424f5c32d0666) (w 0x20424f6c44f090e 0x1dba3b4c7691072 0x18bc43d476f8e92 0x1b8c4f248119106)) (q (w 0x27be1c2831693cb 0x22fa4f8c2050649 0x276a4f9c8cb0376 0x6b447149db8782) (w 0x198c38c49f5835e 0x27e62bc89c493ef 0x14724fdc1af0285 0x1b2c19149fd8b06))) (q (q (w 0x1e763ce825a93ff 0x28060d485890301 0x27be17986d113dd 0xe7a501c0a10285) (w 0x4540a54a058592 0x28260e38222940f 0x2112505c6e30e45 0x20e439e4a0d80fa)) (q (w 0x28460068799141f 0x17bc2fa82870d05 0xa04143824a9427 0xe0c1344a158d06) (w 0x283c3f64a1786e2 0x1fb2507c461001a 0x1ac42f14a199072 0x5542b085469437)))) (q (q (q (w 0x287e33c85ee943b 0x288617e86e70d99 0x9a2511c353062d 0x1d1a1b9c373070e) (w 0xbe436647478e92 0x28961e385ee8e93 0x44c4f74a2789fe 0x28ae0e782229453)) (q (w 0xbe41344a2d8c66 0x28c608d89ee945f 0xc32519c6e50d99 0x18e42f24a35838e) (w 0xf3446e4a37839e 0x134c2d54a3991ca 0x28f637582689477 0x1bea51fc35d073d))) (q (q (w 0x66c1da4a418cda 0x291626c85a89487 0x16aa523c3cd09fd 0x1cf40064a498982) (w 0x18e4215473d8e7e 0x292e0a9817c8e7f 0x233239fc07f0e7d 0x1bf2526c8c5079a)) (q (w 0x120437c4a4f86ba 0x844517832094a3 0x2956179831494a7 0x9a252bc2f311a5) (w 0x18fc2164a598412 0x297603f8a5b89a6 0x9a252fc15302e1 0x284412d4a6182a6)))))) (q (q (q (q (q (w 0x298e0f58a549423 0x41c532c6b30615 0x228c533ca4f06ba 0xd745324a69914a) (w 0x134c2144a65949e 0x1e663cc825a94d7 0x1782536c20d1155 0x1fb42304a6f8d62)) (q (w 0x29c61b482688fdb 0x29ce1c0836f04d1 0x10a253ac56d0e55 0x151a53bc3cd0c62) (w 0x29e6374858f02aa 0x288253dc67d0be1 0xb145164a2189ee 0x29fe01980a694fb))) (q (q (w 0x5ca540c1070619 0x1ec4244a83815a 0x19ec2f84a8580fe 0x2a261e38502950f) (w 0x32545c55109fd 0x5f239bc7390e6e 0x198451e473982a2 0x6fc0e18a80947b)) (q (w 0x2a3e2c7872a951b 0xf1c27f4a918dd2 0x2a560d283ac9527 0x71c0e785f511c9) (w 0x2a660aa8474952f 0x1c9254dc2f906a1 0x40c09b4a9d8dc6 0x73c31c8224953f)))) (q (q (q (w 0x169c2b685189543 0x2cc16c80e89547 0x2a9e05980e4954b 0x2aa618586b30df9) (w 0x2292550c07f1541 0x2d42774aab841a 0x2ab60d580df01ce 0x1402557c1850b51)) (q (w 0x199437c4ab181f6 0x19b41b086fa9567 0x11844cd880e956b 0xd3c1c445778aee) (w 0x266e375872a869f 0x52a55bc2a90191 0xb0c1cf4ab9814a 0xdd61ba8a709577))) (q (q (w 0x6040be84b91531 0x170a4c5c3c11316 0x12bc2e14a718b06 0x5660ac81829533) (w 0x2af618686b50bc5 0x2afe03f863f044d 0xdd2560c07f044d 0x2b0e1da83b105aa)) (q (w 0x185a562c3790761 0x2cc0b94ac78ba6 0x2b2e34982689593 0xec4153827d05c1) (w 0xdac1344acd876a 0x2b3e1da83b104fa 0x2b4627a85790a2d 0x1c9a569c4f70a35))))) (q (q (q (q (w 0x1e44294ad58b02 0x25ac1ba4ad780fe 0xdec1344ad986f2 0x1624393436b86d6) (w 0x2b761e385f695b7 0x1f4a56fca390a05 0x71c18947d3907a 0x2b8e2e9861495c3)) (q (w 0x2b962b184e70b95 0x1bea573c09b140d 0xfb430d4ae98cca 0x2bb60fb832295d7) (w 0x2bbe0a480310289 0x10ba578c1170625 0x2bd603e8af389ae 0xaba57bc2a30769))) (q (q (w 0x54c1a84af98182 0x2bf61e3844a95f7 0x2b5257fc6110e55 0x1cc41d84ad58e62) (w 0x1904316891e9603 0x2c161f985109607 0x143a583c0570c2d 0x186c3264b098dae)) (q (w 0x2c3601a85f49617 0x32587c48b0b95 0x1f421747478e8e 0x2c4e26b86aa9623) (w 0x1c9257bcaf7063d 0x18dc4ac4b158d72 0x84c1914b178c7a 0x2c6e06081809633)))) (q (q (q (w 0xc7a58ec0bf01cd 0x1b8c3928b1f8556 0x2c8e2e786049643 0x2b82592c40d08a1) (w 0x1a143954ae186a6 0xb141618862964f 0xc9415481809653 0x2cb615183249657)) (q (w 0xb7a597c5cf0c0d 0x30c25f4b3184f6 0x2194163896c9667 0x21541638934966b) (w 0x2ce607986cc966f 0xdb61be836d04d1 0x2a7259dc3c70085 0xed259ec36d054e))) (q (q (w 0xa042f84b2d965a 0x2d0616388ec967f 0x28643ea4b43909a 0x2d161ec8a1988c2) (w 0x24925a3c6650cd6 0x17da5a4c6410c7a 0x28f43934b4b8d82 0x249c1e6895a969b)) (q (w 0xe414281f2969f 0x261625e898496a3 0x2ada4bdc03b12f5 0xf0420d4ab780b2) (w 0x1a5e32e86968837 0x105220bc3c1082d 0xefc1f244158782 0x13ee1e184fa87cb))))))) (q (q (q (q (q (q (w 0x25f21f5c3bf07d5 0xefc1f3497d877e 0xfa61df83e887cf 0x10624c7c521131d) (w 0x196c34044198782 0x1a0e32d86828d03 0xc725a9c3290639 0x45c4bf4b55865a)) (q (w 0x19de329867692ff 0x19ca33ac6530ce9 0x70410046738ca6 0x7fe0e081fe8403) (w 0xbc2101c1c10405 0xee41ed42f18386 0xf661dc83d887b7 0x100a1ffc3bb07fd))) (q (q (w 0xeec20044038776 0x75e0df81d68803 0xf5a346c6550d19 0x195434743d78772) (w 0x174632b85d08d1f 0x76a0ecc1bf03b1 0x14844e541db837e 0x2a1e3678a869397)) (q (w 0x25ca4b8c6d912e1 0x196c50a49738db2 0x262e0ce898a942b 0x2cf25abc6d90c11) (w 0x194c5a34b3d874a 0x2c1636c8b04968f 0x323a1c7430019 0x1d04006473b8e76)))) (q (q (q (w 0x1d063ca825a801b 0x96a3cac79704b5 0x1ebc178425b8f36 0x1e6e3d882f08f2f) (w 0xbc23d6c7ad05e1 0x1eac17847af8f66 0xbc63da82f08f57 0x11823d8c7e908c1)) (q (w 0x1fbc23047b38fd6 0x1fa63f884608f6b 0x1742230c7f308c1 0x20842e847eb903a) (w 0x1fc640f85d08fdf 0x1b822e8c81b0ba1 0x210c37047f3907e 0x1b8642086e09037))) (q (q (w 0x1e223e1c83b0f85 0x20ec3ee47899076 0x203641d880c8fbb 0x1d0240ec83b105d) (w 0x20ec3d547419076 0x1ec641d87b08f57 0x1dfa2e8c83b0ba1 0x20f43dc477f907a)) (q (w 0x200e41e88028f73 0x1cea40fc83d1049 0x20f43ca473b907a 0x1eb641e87ac8f2b) (w 0x1d3a3d9c83d0f65 0x20e43af474f9072 0x1e0641c87808ebf 0x1f523c6c8390f19))))) (q (q (q (q (w 0x20e43f047d59072 0x1e5e41c87968fc3 0x1e0a3f5c8390fd5 0x20cc3eb47839066) (w 0x1d6641987588faf 0x1f8a3d3c8330f4d 0x20cc3fd47e39066 0x36419800c8ff7)) (q (w 0x1ed212dc83304b5 0x205c3a847b59066 0x1d8e40b87628ea3 0x1f623bcc8170ef1) (w 0x205c3f247d9902e 0x1ff640b87fc8fcb 0x2052404c8171011 0x205c3a14815902e))) (q (q (w 0x1fa640b87e88e87 0x1e1a3e6c7cf0f99 0x1f3c3c947878f9e 0x1d4e3e787528f27) (w 0x1f023b2c7cf0ec9 0x1f3c3bd47c18f9e 0xbc63e782f08ef7 0x623e7c90d0031)) (q (w 0xf0c00c446b88d6 0xefe1df80188787 0x6240bc88f0031 0xf0400c43b7876e) (w 0xf161e280188783 0x62232c4650031 0x22a400c447188e2 0x209648180189043)))) (q (q (q (w 0x62417c8f30031 0x236c00c483391ee 0x20ee48a80189073 0x6241ec9110031) (w 0x241c00c483f91f6 0x210e43880189083 0x62438c8ff0031 0x214400c488f9186)) (q (w 0x5e00b84748033 0x11d2008c01108e9 0xcbc4ef4015802a 0x1fbe0e287ee88eb) (w 0x17423f8c1c50fe1 0x7143f545d1838a 0x214652983248fd7 0x2d1a454c63f15e9))) (q (q (w 0x1cbc56248c38772 0x23ce0e78abc91b7 0x23de0e789e30611 0x23ee17682eb1421) (w 0x23fe187830b039a 0x240e2bd85850029 0x194c138848113b1 0x233a483c5e30bca)) (q (w 0xe72486c8c507e6 0x78c18c49118592 0x23320f1c6d105e6 0x247248ac8d50c5e) (w 0x25b248ec62f0c76 0x24d24f1c95b0c5e 0x2582529c92d0c5e 0xf0a55ec6210c5e)))))) (q (q (q (q (q (w 0x2c4a57ac9ff0416 0x83430a4b138c76 0xb1c03c8228968f 0x2d6e0e7830896b3) (w 0x2cf61d88b3d0769 0x2d6e57486b316b5 0xf5a5aec18b1475 0x2d440b94b5f8fa2)) (q (w 0x1be25b1c31316c3 0x10ba5b2c5e30d62 0x13442d54b6789a6 0x2dae0e385e496d3) (w 0x2db60fd81fd1421 0x1a8a5b7c6e30e4d 0x270c54e86630d0a 0xb141cf835316e3))) (q (q (w 0x2dce52986d10316 0x16ac26c81a510a9 0xa1c0f94b75830a 0x1b1418a8317007a) (w 0x2dd42a487190e2e 0x2dcc46f8379158a 0x88a01ec6d1042e 0xc7c18ac1c703ee)) (q (w 0x2dce1798ac594aa 0x2dd63a087b706cd 0xb141cf835316e5 0x9a25b9c6d10316) (w 0x3a25bbc2db05aa 0x2d441148b7980c2 0x237a5bdc217038e 0xf45b98b7d8e5e)))) (q (q (q (w 0x1344230403d94a6 0x44c4194b73898e 0x2e0633386a096ff 0x2e0e006876b0249) (w 0xdc02c883301d6 0x1a407480e7064e 0x4dc098806100e6 0x21545bd831b01f6)) (q (w 0x23d444984c109b2 0xde17982c50316 0x27562d589d50d55 0xd043ca87c5071d) (w 0x1c6c0b3817c96f7 0x2cc4140831b0b2a 0xe44368828f05be 0xc9a0b3c6e305e6))) (q (q (w 0x2dec13582df0546 0x1b8c4ea803702ce 0xb141ce839f05e6 0x85c5be83910316) (w 0x294c49888930da2 0x7dc19340379252 0x13640cc885482cf 0x237c37182c513aa)) (q (w 0x1b4401b81850752 0x2bea01bc03d14a6 0x1b445b8403d85ea 0xac41d942f594a6) (w 0xbd617a8b37034a 0xbd446f82c516e1 0xde52986d1006e 0xda17ac2c5073d))))) (q (q (q (q (w 0x16842804037870a 0x19543514b71825e 0x6fc1114b7b8ca6 0x13d450e4b7d8382) (w 0x3e250ec6e50b1a 0x44c0a882f709ee 0x2e1e02283c4970b 0x2e260568b851049)) (q (w 0x41407f804d1705 0x2df409b8135044e 0x1fa441586769717 0x2e3e07d8502971b) (w 0x13fa0a7c14f0699 0x80c111434d8a96 0x2e4e2ca8b6e9723 0x24042f086631385))) (q (q (w 0xe325cac3b9077a 0x1ada1c5c38b04aa 0xca452a438d8bb6 0x1c5c24a8681050e) (w 0x1cbc36886e31386 0x89c5b886a8972f 0xc9c39581f70d0a 0x62c470859505e6)) (q (w 0x175c35b4b718dc6 0xffc36a86029733 0x1e443ef82970406 0x175c3a1873b0446) (w 0x140427f80ff0bbe 0x1a8c331871b0a92 0x2e762ca872a9737 0x1a45cd8b9f8d0a)))) (q (q (q (w 0x131c2698b8b00e6 0x2e8636886e313aa 0x9a408d81e90635 0x2fc06088251747) (w 0x2e140be818102a6 0x216c2ca82f30332 0x275426c8ba112ae 0x2e8636886e316e2)) (q (w 0x3ec5d2c1c70635 0x140c2f28ba785e6 0x2ea61dc83bd1202 0x2fc0608ba31071) (w 0xbcc0be818102a6 0x21342ca8199170a 0x13645d0839d11d6 0x1b4437189d51752))) (q (q (w 0x152c2d34ba196e2 0x1f142b687b31747 0x1a1414f838f0e56 0xe741cf8b9b0682) (w 0x1a45d0893b11c2 0x13445d48b8b00e6 0x2dc44ea84d3098e 0x2df45cb86d10dc6)) (q (w 0xde31e803716f6 0x6025b8c6e70e2d 0x15445b44b97817e 0x2e6e306844c96d3) (w 0x7ca5d0c72f1725 0x7441eb41f384f6 0x2b125d5c5e10bc6 0x2132562c2f30652)))))))) (q (q (q (q (q (q (q (w 0x125438b4bad8332 0x2ec62028980975f 0x4400a80171071 0x2ed62ef86aa9767) (w 0x1fc269842f0452 0xde1c28036976f 0x21045dcc0ad01d1 0x102c21b843b10ba)) (q (w 0xf3421744378812 0x25c074443b80fe 0x1cbc1d94bbb815a 0x2efe3978b6e977b) (w 0x140258ec08b1639 0x198c3504bc18a92 0x2f1619483ac9787 0x25c00884e301d1))) (q (q (w 0xac45de4bc7815a 0x13a405880e89793 0x13d41e180970022 0x147428f852f09ee) (w 0x30c15482150c22 0xc9c0c0872b017e 0xf5401640b18b2a 0xb60e88073020a)) (q (w 0x23ac37182f30161 0x16640938bc9109a 0xb1416382b1042e 0xb141638bac9797) (w 0x1a825e5cbcb16a6 0x22625e6c6530caa 0x2f3e0df81c50bc6 0xda5e8c4ab0d41)))) (q (q (q (w 0x2f244704bcb9796 0x238442b81a5058a 0xdc16282c71796 0x19942f04037870a) (w 0xef448089131793 0x154c2d54bcb8772 0x196437d896897a7 0x1edc1b14bd58ca6)) (q (w 0x2f661a2874117af 0x19942a987010df2 0xd143cf8b7297b7 0x1c0437c85ab0dba) (w 0x19942a98b6497bb 0x2f862748bba97bf 0x5cc0f484950519 0x2e2413480110236))) (q (q (w 0x3040aa8153104a 0x6040be80bf0186 0x237a5c4cb8512ae 0x239444588e917b6) (w 0xadc15f8b5311de 0x2f6e01b82ff058a 0x1b741a287b117ad 0x1c0437c84c709a2)) (q (w 0x2f7c33281cb0d56 0x16a25f1c55316f6 0x2dcc23086a90956 0x28645d54be596f6) (w 0x10a50cc6b10dba 0xf1c0568be783d2 0x13fc41d826901f6 0x2fc06081530a02))))) (q (q (q (q (w 0x664030818102fa 0x13644328b8b170a 0x25ac2d385ab0ada 0x178c2e7820297d3) (w 0x19a40e5822317d7 0x2e2c1b38069049a 0x152c5f287930f82 0xd045b482ff17d2)) (q (w 0x23bc0c5839f073a 0x23925f4cbcb12b6 0x2f725f6c18b17c6 0x72c351839d053e) (w 0x2dec5ef866517c6 0x3ec59d4bef8aa6 0x140427f8b31104a 0x60406c82a5017e))) (q (q (w 0x2e140cc80611712 0x169c2b682171716 0xd4c2d584d910b6 0x2fb45f788e5073e) (w 0x2f2c17f8be90aa6 0x15345f240d996fa 0x134414f879f17ba 0x1aac351835706be)) (q (w 0x19940c5839f073a 0x36449b892d11be 0x2f6c5be8b7b16a6 0x36631e80371796) (w 0xfb42048a5d124d 0x1be432c8bd89663 0x196437c4b3b8e02 0x1bf436e85769713)))) (q (q (q (w 0x179c03983d697b3 0xe741b14bdb8452 0x72c3478255053e 0x20c45d585cf17b6) (w 0x1ec43d987c10fa2 0x1be42a685a117ca 0x131c2688a1915d2 0x19945db86ab0d46)) (q (w 0x164c28e4a1996f6 0x2ede36f86fc9757 0xafc59d85531251 0x225417f82c5056e) (w 0x2f8a5edc93b0cca 0x2f6c50c8bef0316 0x36444a893b128a 0xdc31e82ff1796))) (q (q (w 0x3661dc84fe806f 0x198c50cc72f1385 0x62c47683850da2 0x704026873697b7) (w 0x3fc2ef8135044a 0x140427f8079020a 0x208c41587fd09ba 0x169c23e84a10cea)) (q (w 0x25b25eec0d90b56 0x10741388bdd17b6 0x6141c28bbc97b7 0x2e925dec18b11da) (w 0xbcc18d4ba585e6 0x4d4026822497bb 0x49409a4be380d2 0x1dac3ff84dd00f2)))))) (q (q (q (q (q (w 0x71c5f1800d0e8e 0x140407d80ff17ba 0x2f3c20e80d9070a 0x2f6c27f83d507a6) (w 0x16ac2d384a10da2 0x49601b82b1177a 0x25b23ffc56d177d 0x23ba092c037024a)) (q (w 0x208c33a4bbd96a6 0xf344924bcf8f62 0x49601b812509fe 0x9c45e7c653179d) (w 0xb3c3a087a097b7 0x2f9601485e68f43 0x4945f4c0371269 0x1fd63d887f4824b))) (q (q (w 0xc5a5f6c2710ce9 0x178a5f7c2f30652 0x1e5c3cc4bf18cae 0x1caa5f9c3470f2f) (w 0xddc5e24bf58dc6 0x62c0c288ed17ef 0x194c5c44bf98562 0x7040df82249713)) (q (w 0x19bc52384dc97f7 0x1ea436f87fd0df2 0x12845c482cf0f42 0x2ff613787008f43) (w 0x1fec26e4bff8ce2 0xd8c27f87bd079a 0x16ac2508b8917b2 0xf4c27f47fb81b2)))) (q (q (q (w 0x1e8412a87fa9803 0x1e8660085ab17fe 0x1ea43fdc7fd09b9 0x94c5fd82cf00fe) (w 0x16ac2508bff0f42 0xf343fd42539802 0x2f641ab84ff0f3a 0x1e8606c84a11712)) (q (w 0x16aa3fdc357176d 0x94c159889f0f42 0x2e0a129cc0117fe 0x2cec27f85df17c6) (w 0x4d45fd802d01fe 0xb0c06682b5026e 0x2ffc06c825300f2 0x29bc37c402d8b56))) (q (q (w 0x24d2066c66f08f2 0xdc17f8bf9005a 0x2fe42d3402d824a 0x181a016c037005a) (w 0xa445914125809e 0x41409b4253852a 0x173c2f147a180e6 0x2fe62558602976f)) (q (w 0xde45f74bff894a 0x1340924c038da2 0x2e4e5c988ee824b 0x17821ebc47907ad) (w 0x7445f24c058b9e 0x1b441bc8a5497cb 0x7dc1124c078652 0x11fc24185e69813))))) (q (q (q (q (w 0x201c07f855a9817 0x30363f687b50e7a 0x23a2607c2f3064d 0x23b2608c9691346) (w 0x2e4a609c96d0e5e 0x17825c9cc1316a6 0xdc5c94c158906 0x30662048612982f)) (q (w 0x306e36a85cf0249 0x259c43181990161 0xbcc15885990dc6 0x1b5459740b192da) (w 0x85c09380b0965f 0x1e2410140b18586 0xdc0584c1d9046 0x1fc21640b1982e))) (q (q (w 0x2fc63298bf0982f 0x307e338826f0df5 0x308637885d90d6d 0x10b2537ca6f0df5) (w 0x1041df4c238986 0x309e2a98be8984b 0x2c2614c07f026d 0x307a016c02d184e)) (q (w 0x3a2058c6711436 0x9c1124a1b8332 0x309e07f8500983f 0x4400b80151049) (w 0x2ff61388bfc904b 0xb601b802d12b1 0x2faa615c7350e4d 0x72c13c822317c6)))) (q (q (q (w 0x1f143e487950f1e 0x2f8e1a0838f16fa 0x2fae0e880730451 0xe3a616c6d51645) (w 0x9441b387b70f86 0x154c1a082ff17c6 0x244c3688ba897c7 0x84c08d883c9753)) (q (w 0x25b43688bdd12c2 0x1cdc17980eb064e 0x30b43db8069038e 0xa5c1b38b8b0446) (w 0x2ea45f1824d053e 0xd041a98b7d05fe 0x154c5f5839f073a 0x2e2e01b802d126a))) (q (q (w 0x24da5d4cb5311bd 0x2e2c5d44be38da2 0x23bc60989e49753 0x4dc5d3822893cb) (w 0x152401b89e4974f 0x1b4456249e58aa6 0xdc4f2837712da 0x2ea42a98b8b005a)) (q (w 0x2b165b08bdc93cb 0x25b25b0c18b11d9 0x25b436883771332 0x27945f4855316c2) (w 0x14724f2c0370a92 0x23ac5d94b618ada 0x2ea60e385e69717 0x1fe25d9c6cb0a31))))))) (q (q (q (q (q (q (w 0x140426e80ff0e7a 0x137606c806900f2 0x13745d3835317b1 0x3643d08c011712) (w 0x11e427f4bd98942 0xe7c1c288ee985f 0x1e8426e8ba706a6 0x169c2508bd9185e)) (q (w 0x2e9e01b8b7d0b56 0x10ac2d383ed16c1 0x107403f83cd0a5e 0xb42cc8127174e) (w 0x1be25b0cbe913ca 0x1fb427f85370bbe 0x89c613804d0e7a 0x2e2426e81350452))) (q (q (w 0x2e9e25080d90f42 0xd0414b81cb16e9 0xe7c1ce8229044e 0x2e9c4b488ef09ba) (w 0x16ac2d38c2f0942 0x2a8a26ecb7d0f42 0x1b4426e841d0a5e 0x16640938b610d7a)) (q (w 0x2794016803705fe 0x1b6c39544dd97d2 0x2d860fb8c0e9547 0x4bc2804bd9844e) (w 0x195c2f04c2797b2 0xe445c94c318ca6 0x16ac2d38c2f174e 0xb401b8a4716fa)))) (q (q (q (w 0x137626e8be913ca 0x279401b8c271269 0xf02016c02d09ba 0xb44ac44dd802e) (w 0xd7c508402d806e 0x28462a985a693cb 0x1bf2016cb170059 0xaec3ce4b938dba)) (q (w 0x5441f4ba78566 0x2fa64a080170022 0xb44a14c278b2e 0x1f241c7402d806e) (w 0x30ce360872a806f 0x89a61ac3ed0a39 0x546124c3783f2 0x30ee33286aa9873))) (q (q (w 0x13ba61ec4b70e55 0xfb428f4c3f895e 0x147c36386169883 0x31162a984fe9887) (w 0x1376202840b09b9 0x259c00b80151079 0x13a41ef8452988f 0x312e36d86f89893)) (q (w 0x1472626c6dd0df1 0xac45dd4c4f8812 0x312604b8c4898a3 0x314e22880350891) (w 0x2d0262ac3eb0891 0x15a40b94b418586 0xf7c274844a98af 0x13dc1e143df812e))))) (q (q (q (q (w 0x316e05a817298b3 0x100a17bc2f70635 0x12942d44c5d8fce 0xe7262fc4c30852) (w 0x19bc2f04c6184a6 0x36447a466f8796 0x2ffe5ff85a898c7 0x20aa632c05107fd)) (q (w 0x180a633c3d90fb2 0x2ffc634c4a3093e 0x31ae17486b697ff 0xeec1dc842911e1) (w 0x31be102831e98db 0x31c61ea81050a09 0x48a639c35d0df5 0x1c9263ac00d0ed6))) (q (q (w 0x12d420d4c778d2e 0x31ee047882098f3 0x85263ec1511041 0x19945374c7f80aa) (w 0x2b3e5968ace9903 0xf342154b2d8e62 0x321629189be9907 0x2082583c055160d)) (q (w 0xd746404c878022 0x22cc31788ba9913 0x2cf63978b3c9917 0x17415586110429) (w 0x323e3978a9c991b 0x146a648c4d30b51 0x13643554c9393fe 0x325e04783c2992b)))) (q (q (q (w 0x180a64cc4d90b55 0x22d264dc68707e2 0xf6264ec8ab0c56 0x1caa64fc7370fa2) (w 0x6142d34ca1930a 0x32863628ca09947 0x13fa652c37b0759 0x2d8c653c3cd0a92)) (q (w 0x32ae31d88ba9953 0x32b608781151041 0x143a657c1131041 0x7dc1924cb18db2) (w 0x32d608385009967 0x143c08f81210e8d 0x1e043f64cb788c2 0x1ca4153836a9973))) (q (q (w 0x290e521819b0762 0x1ca43938b1f1479 0x6945bb83ac9977 0x32fe0cd8180997b) (w 0x852660c07b15e5 0xe045314cc38546 0x331616486a894c7 0x178a663c3cd0a09)) (q (w 0x32ba664c5cf0c3e 0x155451d4caf8236 0xd7c5fe839e9997 0x333e2998500999b) (w 0xeec281812b0a21 0x2f2a668c6d70772 0x140a669c9010c5e 0x335e1dc8cd5820e)))))) (q (q (q (q (q (w 0x281a66cc35d16b5 0x154c06c4a078132 0x1ca4156818099b7 0x337e1dc850299bb) (w 0x33861dc8cd511e9 0x18ec5354ce39182 0x21ba672c3b90776 0x18842f04ce199c2)) (q (w 0x33a60f7831a99cf 0x33ae34884070c25 0x2a62676c6370bc9 0xeec2884a998afe) (w 0x10ac32088a699df 0xee41dd80610132 0x33ce2a48c6299e3 0x1ca267ac22b0c29))) (q (q (w 0x441db4cf78b0a 0x33c44784cf9802e 0x19042154cf18136 0x33f61dc83bb19f7) (w 0xef41dc81cf19d9 0x33fe14381f099db 0xc4a680c37f0e31 0x33f2681c1e5066a)) (q (w 0x2cbc4824d0580fe 0x34262c487289a0f 0x3152685c50311e9 0x159c4cf4c5598a6) (w 0x267a687c3851a1b 0x19e438d4d11870a 0x5cc01781429a27 0x67c501402f822a)))) (q (q (q (w 0x67c04f81409407 0x345e161839c9a2b 0x172268cc6850c05 0xeec5354d1b834e) (w 0x104428e4a6b8772 0x34760d785c48823 0xc2a68fc19d0b89 0x6245224d2181f6)) (q (w 0xee45c781429a47 0x50c1d481469a4b 0x34a64d188c09a4f 0x328a695ccdb1225) (w 0x1b446714ca38a92 0x174c107861699c7 0x1b0c28c4d2d881a 0x2c3e58787189a5f))) (q (q (w 0x170a698ccfd114d 0xf742254d3389ce 0xddc6814d3589ce 0x34e63688d109a6f) (w 0x5269dc079026d 0x33e24fcc98f13f2 0x27e267cc90b002a 0x27e6047840b1a6a)) (q (w 0x1a0a69ac0fb0285 0x174c2fa4d3d8516 0x3ec66f88f49a7f 0xee41dd842a9a83) (w 0x35162c485c29a87 0x351e25884b30e51 0x29026a4c6e30e35 0x6742e14a4186be))))) (q (q (q (q (w 0x346a6a6c5651a97 0xa243414d1b8b12 0x354627a85189a9f 0xc226a9c2c50d51) (w 0x13dc4de4d5586ba 0x26c04783b71aaf 0x356e30389049ab3 0x339e1de83b919cd)) (q (w 0x357627a858b0a31 0x24426afc1f7044d 0x6ac4274d61831a 0xee41dd842909aa) (w 0x359619983249ac7 0x24144538d67841a 0x34926b4c62b0c82 0x1b3c4894d639ac6))) (q (q (w 0x51a6b5ccdb0bde 0xcc1db4b8f971e 0x1b2417d80550bea 0x35b619083250d7e) (w 0x17ba698c3331a61 0x1af436385f519fe 0x33fc0a880f899ff 0x26c04783b705f6)) (q (w 0x18409c8cfd11e2 0x4e61968333114e 0xee428180fb13d1 0x28d209cc13911ea) (w 0x1b240a385f501f6 0xc846b682e90d7e 0x2d5446041398272 0x23c0a441398272)))) (q (q (q (w 0x350c0308b8e946b 0x4e430e88f50772 0x51c21e8c9299ff 0x140c30380fb03ee) (w 0x18741de83b90776 0x23d432189050daa 0x35b609c8cff11e2 0x24146b7ccb30c0d)) (q (w 0x18741de83bb0c86 0x35b447c86d70272 0x35b467f88f09adb 0x336c2c088fc99ff) (w 0x146448988f51adb 0x14626b8c6bd0d9e 0x183c6ad4d739ada 0x18741de83bb03ee))) (q (q (w 0x356e6b6851d064e 0x18407d89fb11f9 0x23c46a18cdf19ca 0x1b544828643121e) (w 0x18746b986cb1ab6 0x337e56983b693f7 0x34c4478843d13f2 0x6bc692806119e2)) (q (w 0x1846b149f99216 0x1aaa698c8f119fa 0xd4c26c871b0cc6 0x6140d5839f109e) (w 0x10f40478cde9ab7 0x1b8c6ad8d2519e2 0x1524698890f058a 0x244c4fc88fd18c6))))))))) (q (q (q (q (q (q (q (q (w 0xccc453861d13f6 0x23d419888d91ae2 0xe7a21eccff0272 0x8a447e8307031a) (w 0x111c594884f0b86 0x18467e88f10142 0x3ec2b681970286 0x318c281850b0a92)) (q (w 0x10f447c86d711ea 0x4e430e83b90776 0xccc453833111b2 0x4e667f832d1182) (w 0x214221ec6d719dd 0xa1c6b544479216 0x23c4672890e93f3 0x23f466fc52513f7))) (q (q (w 0x4e436b88f90a46 0x15d43b4812299df 0x23e421e850b0ed3 0x23c467288fd0a46) (w 0x11641dd8643121e 0x49c22e800b0012 0x2422c876899e3 0x1444285845d0016)) (q (w 0x33bc09383bb08b3 0x4e447e852311f2 0x27e43498a608ed3 0x65c2fa872b02fa) (w 0x336c48986cf0dc6 0x33c42e9890b11ea 0x15b43b4813919de 0x298666f813893f3)))) (q (q (q (w 0x298447c89f90a15 0x1da63b48cef0776 0x140c0dc80fb0281 0x1d443c849f9909e) (w 0x116447c4a618102 0x49c1dd85990a46 0x29ae535890e99bf 0x18ac5358cdf11f9)) (q (w 0x15b43428bf499bf 0x142c301891319e3 0x33f61de83bb19b6 0x23d467e8625121d) (w 0x149c29288fd11f2 0x33bc09c8cdf11e2 0x341a09cc769120a 0xc9445381f7041a))) (q (q (w 0x18bc5aa88c119da 0x243c09c89010776 0x33b667688a68ed3 0x33be19683331182) (w 0x4e609c89010ed2 0x1da633183730e35 0x336c2f085491226 0xef41dc890b18c6)) (q (w 0x1b2c1904cff91ea 0x33b41028cfe9a0f 0x33fe3968b6e99db 0x10ac4784d258b02) (w 0x358e10683229a63 0xc2a6b5c4f7137d 0x1b5c2854d6d85d2 0x124467c858b11f2))))) (q (q (q (q (w 0x1c94389856d0976 0x1b8c09c83bb16de 0x35ce10683249ae3 0x13fc48985490e35) (w 0xa0c67c86e919b6 0x23d41dc84470d22 0x27ec1ee85eb0bda 0x10d45c745eb8272)) (q (w 0x23d409c83b90866 0x17ac30989fb086b 0x1f44fc45eb8ba6 0xee46b48d4300c2) (w 0xb0c46c45ed91ea 0x2840dd8221109e 0x3ec0a3814500c2 0x149c30b81f70a06))) (q (q (w 0xee42f688f1086a 0x71c2f588fd11ea 0x2a1c22342218ba6 0x111e0d78144886b) (w 0x23c4293850301f6 0x17ae47a83b90bda 0x23d469585d30869 0x8862f588fd0442)) (q (w 0x8861108d73114d 0x10d667285ed11f9 0x17ae17986d30631 0x50466f844311e1) (w 0x110e36a8139028a 0xef41dd862d1add 0x65c22145ed8daa 0x23d41dc850301f6)))) (q (q (q (w 0x522110c221120a 0x135c5304443814a 0x181c636868903fe 0x241436a8d430c06) (w 0x1924322890f11e2 0x2400283bb042e 0x88430e8127077a 0x190c21a88f0800b)) (q (w 0x229c2f68905121e 0x33b2002c221000a 0x240419083250d7e 0x2d5437188c1000a) (w 0x2404487862f1796 0x35042234221800a 0x10d611088fd0a4e 0xfc01a81af0281))) (q (q (w 0x4e4002843507d2 0x1411088fc800b 0xe62110ccef000b 0x121c67c43e98692) (w 0x26fc54c85c309ea 0x4e429189fd0b02 0x23e436b8458886b 0x152409383bb086a)) (q (w 0x23d41dc81af09fe 0x1e34101443591fa 0x244c3678d70888f 0x10d427f854919b6) (w 0x88448083b911ea 0x23e4292814288b3 0x166c4bd850b0142 0x19ec38786ab02e6)))))) (q (q (q (q (q (w 0x140c07d83bb0cc6 0x23c448782c51ab6 0x13fc2a4813914d6 0x236419988a70772) (w 0x244c36786e30662 0x1421a88f519b6 0x4e622c82211202 0x142c501852511f1)) (q (w 0xe7c0c6859d109e 0xeec09c871b06a6 0x1b8c367850301f6 0x29ac478890f058a) (w 0x13fc2a48cdb1226 0x24041dc88f5086a 0x236419988a70442 0x50a09cc0050662))) (q (q (w 0x23e448285251ab2 0x356c09c86d70daa 0x29ac478890f058a 0x229c19888d90dc6) (w 0x152428180fb0666 0x244c36783b909fe 0x23d421a800519b6 0x7c209cc2211202)) (q (w 0x18f44874221850a 0x1419988a70272 0x137c3fe8790800b 0x10d60028ce08273) (w 0x2a8a22cc69f121d 0x1e5a2f6c6850ada 0x22345f9839b0686 0xe723cbc00b1212)))) (q (q (q (w 0x1f140ff82bb071e 0x93c3cd87ad0f1e 0xa6c00580090f2e 0x240948d0a8013) (w 0x180c30385ed0d6e 0x21bc1de83b90776 0xcac1904009800a 0x142c004862d114e)) (q (w 0xbcc47c83bb0a22 0x9a2004c4351182 0x5440a983b7016e 0x33cc539816f02e6) (w 0x14ac281819d01f6 0x141dc890b11ea 0xbcc19382110426 0x2448284351182))) (q (q (w 0xcac0f285ea8013 0x18b40b386068bdb 0xef41dd85ed114e 0x3ec66b88c105e6) (w 0xee4002886f0a06 0xe1418d47ad91ea 0xbcc002886f19c6 0x14840978d308ffb)) (q (w 0x336c61088fd0f2e 0x71c14d87fd1226 0x339c2f2860304ea 0x1eb44808621165e) (w 0x230400483bd0776 0x140c07d8c6319ae 0x23d4002886f0772 0x4bc22c839e8f2f))))) (q (q (q (q (w 0x14844788c6d1a86 0x244c66d86f711fa 0x17942f081c70ffa 0x335c4608009077a) (w 0xee428180fb18c6 0x116647a800510de 0xcac47e89ef1a55 0x18dc47888a70a42)) (q (w 0x230400484590c6a 0xee428180fb19ae 0x116647a800510de 0xedc373815706a1) (w 0x1ff40f581ef04d2 0x844109891314e6 0x102447e861719b6 0x341447885210c86))) (q (q (w 0x24042e985ed114e 0x3ec3cb890508b2 0x335c46082f30a06 0xee4485800911ea) (w 0x21ba004c00510de 0xc9a1dbc0051a0a 0xddc18b44598d96 0x1e5e19482f301f6)) (q (w 0x335c46086d30a06 0x1443783b911ea 0x301a3d6c00911b2 0x23043178cd316d6) (w 0xef41dc8cd7121e 0x23d4480800510de 0x2600488d90f5a 0x335c2a48d291225)))) (q (q (q (w 0x23d447e8c6319b6 0x21bc1db88f10a42 0x2436b88f9000a 0x229c1978d728f5b) (w 0x2436a89050f5a 0xbcc195831e8f5b 0x83421a88c10ffb 0x10d600486d5120a)) (q (w 0x190c18d83150c2d 0xbcc01686cf0ba6 0xd4c07d88c11226 0xe7c2818cd719b6) (w 0x102447a88fd0316 0x18f416288f10a42 0xee421a88a7076e 0x1b5448286d711f2))) (q (q (w 0x21bc3d688d90012 0xd741cd4009800a 0x26004890e876f 0x5400880171065) (w 0x104c62c44359266 0x27323d6c51d0a32 0x20ca427c413017e 0x5b2446c10f022a)) (q (w 0x274a482c565016a 0x14cc23049cd85a2 0x1040f849d38906 0x181c14d81fe93f3) (w 0x174c4dc49fb8c06 0x29ae2718b3294c3 0x10b454cc12d0b51 0x2cce3138c9a9547))))))) (q (q (q (q (q (q (w 0x2dae08081090e8d 0x4400a80171085 0xd7433b4b8f9102 0x1cb456d4bcb839e) (w 0x139c00a4bf38d86 0x18ec4b04c5989c2 0x446234c638c56 0xcc41924c4792ce)) (q (w 0xc2a64dcab718db 0x28429448fb91f6 0x31d2669c141028a 0xc2c18782ed0056) (w 0xb641224c7589fa 0x147266fc09503be 0x19f42fb4ce18a46 0x2982672c3e319c7))) (q (q (w 0x9d43804a618c8a 0xab425e869699db 0xd84676830899df 0x2bde3628af699db) (w 0x1002596c3311659 0x70c6aa4cf3893e 0x1fa43704cf9837e 0x121624280aa9a0b)) (q (w 0x70436c83f30c0d 0xb1444f4d0b838a 0xb145be4d2996fa 0x34ae2c08ce096fb) (w 0x7140df83cd0bc9 0x34c63428a9c838b 0x2b8a6a0c32b0639 0x18f444f4ae38422)))) (q (q (q (w 0x221c694cd291a87 0x222a6acc88b1a82 0x2d4c6ac4d299a52 0x356e51e86cc9ab3) (w 0x205a5bec63d16f9 0x35a60088015002e 0x1c6a6b7c1eb150d 0x15243318d7186a6)) (q (w 0x35d62d586ab073e 0x35de16484d9031a 0x3062427c089109d 0x12441f34c198ba6) (w 0x35ee361851e9af3 0x154c2804d7d8e56 0x360633986fa9aff 0x16aa6c1c4bb0029))) (q (q (w 0x107c2d14d8589aa 0x185425b84149b0f 0x362e04681409b13 0xc8c04c82fb102d) (w 0x36361068d8b0282 0x362c20e85070832 0x342e3158d0a8833 0x18444386410449)) (q (w 0x6fc0e081411b1a 0x363e34286a09b1b 0x22226c8cd891371 0x17ba67ccd5919f2) (w 0xbe418f4d938916 0x2a344334d95841a 0x356454688889b2f 0x2a4e2a48a92951b))))) (q (q (q (q (w 0x27da0e2c6350389 0xa2c3404d9986a6 0x5cc3678d9b8932 0x2ae26cec7170e32) (w 0x298444c4ab98a4e 0x342c0e284191136 0x342e05281408833 0x14a220cc4191122)) (q (w 0x367e0a28141014a 0x1846a1cd430449 0x221c0a081bf0382 0xcc469444198832) (w 0x221c54688670832 0x2a3443384190666 0x6fc0e1830c8833 0x3ec694cd591112))) (q (q (w 0x219c0cb84191b43 0x2940a14419951a 0x369625885ca9b47 0x224a6d3c2f915f5) (w 0x62c1cf44198832 0x36ae2a98aa89b53 0x26ea6b4c89d1ad1 0x26c22749bb8ba6)) (q (w 0x13d46c14dad87c2 0x2c1c4de851d13da 0x184c6d68d57102e 0x225444e85d30812) (w 0x190444c88910832 0x350c44348178c6e 0x50c0a280610666 0x6fc69480fb0382)))) (q (q (q (w 0x34c435049ed832e 0x350e36789c30cc6 0x22626abc04107cd 0x225c26981c51a86) (w 0x18ec18483530a46 0x6fc0e185251122 0x106444a89ed1126 0x27b644f8d591112)) (q (w 0x34a669481071125 0x219c6a1cd591112 0x26f629289bc9b07 0x27b66a189ed10cd) (w 0x219a587c563161d 0x27b44504d299a52 0x36b636d872693db 0x2b3a4f6ccf913d9))) (q (q (w 0x222c19881ad113a 0x35644448d9713da 0x34d4186489d9126 0x2b3e397889c93db) (w 0x6ac04f83330281 0x1b8c4438d77108e 0x1b3c567888b16fa 0xc340e280fb1132)) (q (w 0x6fc0e1889f0c76 0x225c4338d591112 0x350c43385231126 0x31fa0e2c419112a) (w 0x50419282a30bf2 0xd4c19883ad1b1a 0x70c18680fb0612 0x222c0df8d591112)))))) (q (q (q (q (q (w 0x61443388a119f2 0x16ac269889e8bf3 0x228444b85530bf2 0x219c2918893038a) (w 0x71620c88951a86 0x71444885251a51 0x35644448419112a 0x2646d08146838b)) (q (w 0x7141998af50bf3 0x224620c889509ee 0x224c4488a8d10cd 0x82c2fc84649123) (w 0xc841928d6905f6 0xccc28c858b0b22 0x22544488d4310ce 0x2eea20cc1c50832))) (q (q (w 0x219e0d985f989da 0x187431688171135 0x205e20c8887038a 0x222c16181ab108d) (w 0x88c0e28d270286 0x3ec5fd80610382 0x1064443889d061a 0x6fc6ac88890386)) (q (w 0x205c6c141bf9b06 0x1443741bf837e 0x7061de87f0800b 0x1fba0e1c3bd0fd5) (w 0xef42e841c5877a 0x174624c8d3c8833 0x78a3f5ccd70009 0x188459741e38656)))) (q (q (q (w 0x1fc63108c2c8fdf 0x1240bc6211835 0x1b4c531484799a2 0x221e0d9890490df) (w 0x362a444c65313a5 0x19144dd488b8666 0x224e3108bb69123 0x10ea44ac5571801)) (q (w 0x194c5c6443b8c72 0x226636c8510912f 0x2f2244dc1ad1659 0x1b5c288489d8c5e) (w 0x22861398bca913f 0xb9a058c26d0161 0x30ba172c2e504ba 0x11ec06642e788f6))) (q (q (w 0x24162ab8c2e819b 0x21224ddc6d719f9 0x11824e9ccaf0116 0x1792531c54b0aa2) (w 0x30e2546c5cf039e 0x2c0c64e4acf802e 0x2b5c506887295eb 0x1c646cd8172941b)) (q (w 0x2c0e0ea830c95af 0x282a596c1bf193d 0x124438c4a0b8e5a 0x140c5b58a62965f) (w 0x14425bec1bf148e 0x1b641f98b8d823e 0x20964ab88249793 0x34025e5c6e30d99))))) (q (q (q (q (w 0x2d544424bfb8e5e 0x1ad41864c1b91ae 0x2341058246985b 0x47c1fc8a0e985f) (w 0x283e0df8cb10a16 0x1ecc61cc80f0ae9 0x327627a851e98ff 0x13fa64fc1970301)) (q (w 0x335e2308cd18a9e 0x33e60df8747165a 0x29462ab8a5109fd 0x13fc37e802913c9) (w 0x1a3a4f2c1bf0a02 0x1d740854cfd8536 0x367a680c1bf0e6e 0x9b40ed4d278672))) (q (q (w 0x256431a89249a53 0x1a4c30c491d923a 0x34f6349872a9a6b 0x186c565c65d1595) (w 0x4400b80189a87 0x171200cc861002a 0x159c38d4d599b4a 0x360e2c0851e9ad3)) (q (w 0x1aa26c5c32f0649 0x358a6c6c2910536 0x41c4794d97865e 0x1aa413888969b43) (w 0xd7c37e4da58d42 0x36c602b851c9b5f 0x178c240866913b1 0x2b426d9c1bf0bca)))) (q (q (q (w 0x1f9c2004db58812 0x36e65e085c29b6f 0x4238ec2eb0e39 0x6026ddc4eb09ca) (w 0x169a6dec613130a 0x23fa6dfc5a908f6 0x6fc5b648ff837e 0x241e0df890696db)) (q (w 0x3239bc1bf0e6d 0x6fc39d400d837e 0x1d1e0df87468e77 0x1d0a39ec1bf0e79) (w 0x6fc3ce4743837e 0x1e7e0df879e8f3b 0x1d023ccc1bf0f31 0x6fc3ca4741837e))) (q (q (w 0x96e0df825a8f2b 0x2e0a59dc1bf1675 0x6fc4ec4b83837e 0x2e9e0df8ba693b3) (w 0x30325bac1bf16e9 0x6fc65b4c0d837e 0x31d60df8c74996f 0x2daa47dc1bf11f5)) (q (w 0xccc44241bf837e 0x37063da880696d7 0x246260cc6431831 0x191430a4dc389a6) (w 0x1d2a6e2c5d3041a 0x37260428dc78e6e 0x372e0ec87430f09 0x37360d5809f0291)))))))) (q (q (q (q (q (q (q (w 0x373e3cc878d03fd 0x34126e8c4d30d51 0x341635b85010a6a 0x21c23f9c7f30d6d) (w 0x253400b8011002a 0x37563a384609ba7 0x375e2b48561171d 0x2dbc29d84bb171d)) (q (w 0x268c24a872f191e 0x37661bc86d11432 0x14626edc4d31689 0x1c6c4424ddd89ee) (w 0x2cba6efc5490aa6 0x17dc43d4b2f891e 0x1b2435f86630cca 0xa2c14481729bc3))) (q (q (w 0x378e19883208517 0x9c6e54de58d96 0x7126e5c3090616 0x379e1f983f5037e) (w 0xda4e7c73b139d 0xcac52a403784b6 0x83c20986169bd3 0x37b60768d009bd7)) (q (w 0x37be2b8856f0fd9 0xc941908205145d 0x37c60fb8aea945f 0x22026f9c62f12cd) (w 0x37d607d8107028a 0x11a42f78d570be1 0x186a6abc65f0cb6 0x18ec4b34df783ee)))) (q (q (q (w 0x154c38c896a9bf3 0x17ca6fdc65b0a92 0x1854309822b0866 0x37f632f865b0cba) (w 0x73c6ffc5f312ad 0x7dc2198223038e 0x196c32e86150c26 0x1d043e84e018cbe)) (q (w 0x8427e83d70536 0x23cc2f386ab0d46 0xd645b28a2d0452 0x73c3328b5b06c2) (w 0x38160e782289c07 0x197c32e823d19e9 0x185402e8612847b 0x100267ac65f0cba))) (q (q (w 0x2b72703c7ed0fc2 0x196c114842f038e 0x41c0994add8cbe 0x197433087249c13) (w 0x140418386fc9c17 0x131c6228b450dba 0x15b42d184d309a2 0x38366e985530e56)) (q (w 0x11a432e86610e62 0x242c328847308de 0x88c0e6896b12ce 0x1b3c57688d31266) (w 0x18a415886bf0da6 0xe9c4ab88b912ce 0x37d418988d295db 0x1104499850301f6))))) (q (q (q (q (w 0x17dc1e385fb0c9a 0x196c11181c70be2 0x22e44b386290cbe 0x383e3fa84da9beb) (w 0xac45768cb31be9 0xeac1d383a512ae 0x37d632e8d0895db 0x2762576caed1c15)) (q (w 0x2d4c4694e118cda 0x22e466481cf1c27 0x2bb4397896b0cca 0x323a576ce0b12ce) (w 0xfc1f34e158cba 0x168c2a989329c2f 0x19743308b9c9c33 0x1cac2b68e189c37))) (q (q (w 0x374c26c86610cba 0x11bc00c8e0b0e62 0x259c16e846908e6 0x38544b54aed95da) (w 0x10a2576caed1c33 0x295c18f4e1d87e6 0x89c11481f7039e 0x1ec16e886094af)) (q (w 0x37e460b842d1172 0x388603c82269c3f 0xc926dbc7471b6d 0x384a711ce0b074e) (w 0x248c3218825145a 0x7dc11988b9157e 0x257c4b382b11c46 0x11bc2398b8f15da)))) (q (q (q (w 0x154c7074e2588d2 0x140448586510a9e 0x225435586a30946 0x1b44499896b0cca) (w 0x387c1f686129c4f 0xb7400c896709ae 0x257c712865f0cba 0x11bc2398b8f15da)) (q (w 0x7dc30a4e1f88d2 0x22e403f8e29844e 0x19741588df91c3e 0x11bc2398b8f0cbe) (w 0x3894576895f08d2 0x197c71286149c3f 0x38ae576895f0cba 0x1afc54081c70be1))) (q (q (w 0x2d4c19088d305d2 0x38b632f865b1266 0xc4c4b380fb1c4d 0x71c0e788d314aa) (w 0x37cc52b822300f2 0x38ac0fb8e2d104a 0xe9c1d282b11172 0x2e3c7128e1f1c16)) (q (w 0xe96234846f08e6 0x295e32e865f168d 0x2bb44af8e25074a 0x196c11e85f2874b) (w 0xe8c6fd8dd2847b 0x3ec0a581bb0756 0x8f41e3850309fe 0x24cc19d80a51bfa)))))) (q (q (q (q (q (w 0x11cc576895f074a 0x38a211ec46908de 0x17ba1d1c65f0cba 0x9841d5c5f113f2) (w 0x22e24fcc65f0cb6 0x18f44918957047a 0x257a11ecdf91be6 0x378a5a3caed14ae)) (q (w 0x255c2f88df38d7e 0x7dc1118a2d038e 0x185432f88b90cb6 0xac44b3823d168e) (w 0x2bb44af865f0cba 0x1074327423d874a 0xe9630e85d51c06 0x88c0e68e0d1265))) (q (q (w 0x1cc44b58967074a 0x19743308725191e 0x1944239846f08d2 0xe9645c861d1216) (w 0x1f3a5a3c1150281 0x7dc1d24df993c2 0xe9611e8e230562 0x1aac3328c8f12d5)) (q (w 0x64323892309ae 0x259c158861d05ba 0x8f41d28645104a 0x257c237846908e6) (w 0x66709865d15da 0xb7a11ec059193d 0x6413282610c8e 0xf1c1e68dfe874b)))) (q (q (q (w 0x145439544738cb6 0x19743308a748a2b 0xfb436b850b104b 0x45408783c095db) (w 0x25aa6fdc1ab0286 0x98416f4dfd870a 0x17c26ffc2650032 0x99c13289571392)) (q (w 0x14624e4c65f0cb6 0x2bb44a04e0393fe 0x386c20a4aed8826 0x350a576c46f15da) (w 0x383632f826704c2 0x197470682330c25 0x295a706cdff0cbe 0x37fc7068aed074a))) (q (q (w 0x17bc549871a874b 0xd744b589330d9e 0x197c32d866106a6 0xc24174831e9527) (w 0x50a576c1c70472 0x2b404f83e70a4e 0x2534440817312f6 0x311408380fb0a92)) (q (w 0x25ac1c4850309fe 0x17cc36783c71266 0xe7c0c28aed0be2 0x11a413382611526) (w 0xbfc158865f0cb6 0x29221c4c01911d6 0x14945038453030a 0xf3408389231102))))) (q (q (q (q (w 0x7d42f285010082 0x9840e382390476 0x257c4ab85cf05fe 0x1c6c2a48933074a) (w 0xd744b58d69129a 0x23ac33083530cb6 0x14dc6d940418032 0x168c4b386870d12)) (q (w 0x114c1f684c10c06 0x220429280a5089e 0xc0c18381070d6e 0x257c2e7890b0ca2) (w 0x15244998355074a 0x25ac6b4894d0e36 0x19841a9865b06ba 0x7d61e3801911d6))) (q (q (w 0x130411cc6ab12cd 0x7d4280423b8562 0x188436a84731246 0x152449983a512be) (w 0x196c1ae896b0e36 0x64475866106a6 0x1794183850483eb 0x1c6c2a4804103ea)) (q (w 0x173c310865b0cc2 0xd4c1d2895f12ae 0x23ac499835d12d6 0x152c28040418032) (w 0x1a1c34480fb1b66 0x36c4d585df02e6 0x114c260823b01ba 0x9844b382e30146)))) (q (q (q (w 0xac4485865104ca 0x257c2e786210032 0xf3449183c7074a 0x19842c0872a81b7) (w 0x162439540dd8cba 0x22020fac65d0cc2 0xe7411dc18b1aca 0x253400c88eb0562)) (q (w 0x36c281497b83ea 0x22042958121037e 0x3594658854914c6 0xe4c4998bff0b4e) (w 0x242c328835306aa 0x188400c88eb0daa 0x25341d2895f0b9e 0x19844bd872b0ada))) (q (q (w 0x255c4a081f50cba 0xe7a06dce1b0712 0x7d44a680db0476 0x36e00c88eb0562) (w 0x8ee4ab86d31391 0x36e06d87fd11a5 0xe2613982790bc5 0x25ee1aa835b0f3d)) (q (w 0x234a4e4c0a108a1 0x140c2f8810712fa 0x196c234893307d6 0x27224bec3c70cbe) (w 0xf3454649c98a4a 0x27e40e78956940f 0xc9c19686bf11a6 0x20a546c8b9064a))))))) (q (q (q (q (q (q (w 0x36c16f4aed9b8e 0x36e13282610032 0xc92658c18b0739 0x98413282df047e) (w 0x1be206dc01901b6 0xf5c11fc6dd0a9e 0x1fdc3e987b307af 0xac23c8c6909b6)) (q (w 0x19442f185e10d56 0x257c2e782b11216 0x2532634c665074a 0x62c44041f583ea) (w 0x35a62908525129a 0x8526e3c07f0451 0x17c2118c0550462 0x197c32d82330456))) (q (q (w 0x1bdc5ba4dff81b6 0x384e3cf88369c1b 0x387e119822b0be5 0xf942938cd51101) (w 0xf964998469078e 0x149c4a083f31245 0x85c16f4e238a46 0x6413282611c4b)) (q (w 0x52c2d7872a9c4f 0xe7c07d81851bea 0x19743308a930a06 0x8c400c88eb0562) (w 0x8cc49983a504ca 0x22e470f83c7045e 0x52e32d80db1c4e 0x234a549c0dd1281)))) (q (q (q (w 0x22e4119823b0296 0x52e4ab80db1c4e 0xb7c276823308a1 0x8c400c826105c6) (w 0x257c3f783ed04ca 0x114606d81f7074a 0x248c1f98d2b1281 0x1fbc1f68e2308a2)) (q (w 0x257c06d81f70296 0x374296414b874a 0xf844be40dd8296 0x36c32d822b1c3e) (w 0x64132826105be 0x25f606e814b1102 0x9846fac23305bd 0x388e06d801904ca))) (q (q (w 0x78c469497d92fa 0x25ac1f583e5007e 0x32c2768c69089a 0x388c4b382e305be) (w 0x255c31087ef07da 0x98406e841d12fa 0x36c11881f708d2 0xe944af86d504ca)) (q (w 0x2a4a06ec019129a 0x11443f7892307e6 0xe944af80db03ee 0x335206ec0dd129a) (w 0x387c46981e3878e 0x99413082df0476 0x24cc06d80190cb6 0x255c4a6814b1102))))) (q (q (q (q (w 0x9941308df501ba 0xc2206ec0db0032 0x1acc239814b838e 0x154c1ae86fd188a) (w 0x1b4c36788d312d6 0x24cc4918e231aae 0xb8e00c88eb01ba 0x2cb430383fb1689)) (q (w 0x40424086b10dba 0x311437e87010052 0x242c328835d1552 0x257c36a80db03ee) (w 0xb8c20e85d5074a 0x24cc2a9801911d6 0x28242f842e381ba 0x196c11d86d31172))) (q (q (w 0x36c0fb82b10cbe 0x37fc4fc423b8baa 0x234c171896b0d9e 0x25aa11dce230476) (w 0x387c36783c7188a 0x8ec31688b91bfe 0xe944af80db0cb6 0x8e211dc0dd1266)) (q (w 0x8ec4ab86210562 0x8e626083a512be 0x2f3c171c68913b1 0xc821f2c90b0ca2) (w 0x36c11783eb8d7e 0x37e408a8cd288a3 0x22040a485250416 0x6140c6818b10c2)))) (q (q (q (w 0x99411882b1073e 0x6447580dd0b32 0x253606d822f074a 0x1cf42608def0b45) (w 0xf541e98101089a 0x152427f8501078e 0x25ac4a0871b07fa 0x25341a9835d0082)) (q (w 0x196c328866108a2 0x24cc13282311216 0x23ac06e87ef07da 0x257c11d89570032) (w 0x10606d81f7074a 0x248c1e683f716f9 0x24cc48586510082 0x1fbc36a8b23094e))) (q (q (w 0x8ec4ab80dd0c42 0x36c0fb83a512be 0xac451588b90466 0x255c31080db03ee) (w 0x1061d2895f0476 0x35a444081171a4d 0x113c2cc81850316 0x8ac49984731246)) (q (w 0x23ac06e87ef07da 0x257c11d89570032 0x36c118823303ee 0x11461e38265074a) (w 0xd042a5855307c9 0xe7c1ce85ab0712 0x248c22684c108a2 0x179424083c708e6)))))) (q (q (q (q (q (w 0x99411882b11126 0x2c8c25385cf1266 0x18843f783ed0daa 0x255c00c88eb01ba) (w 0x7dc1d2895f0476 0x8ac119804111a6 0x8e422643e581b6 0x99411883c70bbe)) (q (w 0x8ec4ab87ef07da 0x8cc0fb83a512be 0x386c4a0423181b6 0x24cc11885028467) (w 0x234c18980fb07ca 0x36c117822b0082 0x25ac368871a8463 0x248c66385490aa6))) (q (q (w 0x198418980fb0462 0x8ec4ab89330cb6 0x8bc02088d301ba 0x37f206dc0db0456) (w 0xd4c1cf8451188a 0x37449982b101b6 0x104469801911d6 0x64132826105be)) (q (w 0x1062a98a668033 0x143206dc29713b1 0x134c1f986271546 0x19a433389d881bb) (w 0x8c602d84168457 0x154c65a42398302 0x99617583088477 0x41c1d2c3cd0a05)))) (q (q (q (w 0x11461e68cd087cb 0x2e0a239c7411045 0xaec114494d85da 0x1fd426f497d8396) (w 0x2a4e30082269413 0x2a8e08f80ff0265 0x2aa60e883d50bc9 0x7f4634c3fd0fdd)) (q (w 0xf2c60a85aa998f 0xb9c3554d57899a 0x14845384d698cce 0x37d603f842e94e3) (w 0x1be26fec4ed0b85 0x36a6ffc6dd0a66 0x24cc1ad8a2d0a96 0x1b3c368895711a6))) (q (q (w 0x131c1a983410e36 0x16a41cf8dbf0a92 0x1944330818b0b4e 0x22e4440890b0cb6) (w 0x23aa06dc96703ea 0x36e32e80db191e 0x28b658481290a01 0x28445168b9d1281)) (q (w 0x2e7632e86610aa6 0x169c2d4854d16e5 0x2e765ce89329c37 0x7d444080db12d6) (w 0x47c090874681b7 0x38665ce8e189c3f 0x220406d8cb111d6 0x1bea06dc82503ea))))) (q (q (q (q (w 0x2202711c6df06b2 0xb1447581f51c32 0x29d44b388b901b6 0xc2206dc65d0cc2) (w 0x191c52b4a758bbe 0x173c1e6889c9c33 0x38a616083989c4f 0xfb40828a890895)) (q (w 0x142c08f81210e7a 0x152c287852b0fda 0x7d42cc890b0ca2 0x36fc49989411102) (w 0x28c26384c10b4e 0x248c06d84d910c2 0x22040c585a909a6 0x165436a81f512ce))) (q (q (w 0x134c4918e1912be 0x323c475818b0b52 0x36c32e86610e56 0x25ac44081f512ce) (w 0xede0c583b681b7 0x36c4408b9d03e9 0x1ed4403855881b7 0x36e41280da8f6b)) (q (w 0x197c32d86cf0bed 0x1714276852c9103 0x11ec35549418b8e 0x386633286a0973b) (w 0x227a715cab70301 0x1b3c59c4e2d902e 0x29f403089570286 0x198419381f7044e)))) (q (q (q (w 0xbec16280db0cbe 0x38be08a80da9673 0x36a718c1f70c11 0x1cc44ee4e3396aa) (w 0x184a71ac33713bb 0x282a71bc95f0c9e 0x1b7c5744e398b12 0x65c06d4e3b8f32)) (q (w 0x38fe03e842c9c7b 0x350c174843913d9 0x8a40fb8061064e 0x190c4ab81cf14fa) (w 0x234c32f826704c2 0x99e16280db16aa 0x1f3c0308e2f0285 0x380467a83a31672))) (q (q (w 0x36c5aa88d304ce 0x2a244994267858a 0x98407d89751102 0x7c444043a381b6) (w 0x50c4b784411776 0x35dc43080a10746 0x1984130864b0d9e 0x36c00c846f08d2)) (w 0x130c1f50b32 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,548888),(4,1777731),(6,1805979735667294212),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,1925297),(22,8412530502476195242009),(23,8117540273316546420869),(27,477416199010238508),(30,137451571470517),(32,4612122914324849532953),(88,563007134804353069),(94,1216024130420334598),(102,563007134804615245),(108,6174711875),(109,1925272),(110,34155954870293305093595161),(146,4353900032388126400519),(156,89162411699641512257749008),(165,90713736257586),(167,698235057715145910666859528210),(172,122058341245070),(179,1458215),(223,15089819494550180372486),(224,222108194734179),(225,218259904036963),(226,224307217989731),(235,10773132750418941878276),(236,10773348923201055662084),(237,10773348927599370608644),(241,108307600023577),(249,1026918033095172228),(250,1925216),(255,1324083581899038726),(256,1324114368224616454),(257,1324114368627269638),(272,810740302977540228),(277,2292182188181463838263381710028846),(280,1035941177416278159),(281,1925206),(284,8486502186286791057568),(285,563003285439946777),(286,122056999116935),(287,68726725238869),(297,4353900032388327940143),(301,1806001728584532012),(304,344404806122736857752776155953865692086337),(306,32989308690468),(307,5132031531365219140488393008881705),(325,1067474069577007252),(369,18777597050402363529304283675741339692),(370,105564995911824),(371,5704917069),(376,1842004136921817106),(378,508942496047636512),(379,9002857884217016221843),(393,846777897163456660),(394,752191854459879465),(398,1507509),(422,53332421550148),(423,9298023808193998979227),(437,128655814009006),(438,1139539361538744494),(441,139103925936302),(442,1053948428361834670),(452,468429893160902701),(453,21341143103),(454,4501537034271128436773),(465,1139539913710305429),(466,55531042054164),(469,604186074354943536044875022504),(475,4612122903329531928601),(479,108311694327940),(480,109411205955716),(481,116008275722372),(482,124804368744580),(491,802222928373695967318749257732),(492,11953940561512800755716),(493,11953940565911115702276),(495,7969916788280344584325),(498,454910296507981849),(499,112163609419908),(500,553978492321488944),(501,2007224),(511,12027664488512367419398),(512,12027736546106405347334),(513,12027736550504854511622),(520,999917878962151559),(522,963883583378350214),(523,1035941177416278150),(524,213861857525859),(525,1035945575865442438),(538,119860593524820),(539,4401815258965170228012717729169424),(541,3726625152843020312601),(542,5839020054),(545,7969898764534040232089),(547,1787985130246430726),(552,563005484866117705),(556,1728678),(560,15053020595190753755202),(562,112709740839044),(565,113809252466820),(568,120406322233476),(569,1643872141999194156),(570,12953395335),(578,1207024626471903236),(622,70730204196258027646017668),(637,119861130453138),(650,1126030763290714311),(699,32040039506532928642973762),(744,16913375373),(757,1031425481885646996),(758,125906229469332),(761,1062977070777794724),(764,8301940153462161547397),(823,4612154448320548937801),(825,13429734148748914294828),(826,13429788193594314162220),(827,13429788191944442740780),(832,130307430383788),(833,138554371571884),(838,1648379043718479918),(839,1648378493358686254),(843,131407076245678),(880,1819522427433730106),(908,1153060608667254972),(910,382838957635182617),(923,1751936540138848260),(924,14899478675),(925,1769950938648330244),(926,1787965337157812228),(927,3726571104149598183449),(928,1751958533056086060),(929,1823994134176776196),(930,3318039),(931,1842008532686258180),(932,1126034062429536443),(935,3252489),(936,3318025),(937,3350793),(940,3285261),(943,3252501),(945,3318037),(946,3350805),(948,76473782561669116780200045),(950,1067481767030931621),(951,3350807),(952,3219739),(956,3318049),(957,3350817),(959,3219749),(960,3252517),(961,3285285),(963,3350821),(964,3186983),(966,3252519),(967,3285287),(969,3350823),(970,1769972931565568044),(971,134153372082197),(972,1783483730447679532),(973,1801471740275482642),(974,1819512527466643500),(975,1842030525603495980),(976,382828510462550021),(979,3285297),(981,1751932144374407186),(982,1040453574210543748),(983,1819486138784964626),(984,14352044320389790793794),(985,14499618272979467206722),(986,307041169819187842248950251586),(988,3219773),(992,3350845),(993,3187007),(998,3350847),(1001,3219781),(1002,3252549),(1003,3285317),(1004,3318085),(1006,3187015),(1008,3252551),(1009,3285319),(1010,3318087),(1012,14942340130748496445506),(1013,5704802357),(1014,14610298737421724516418),(1015,56631627399206),(1016,60480052568102),(1017,120897157285471835579170866),(1018,12433582936723997425730),(1021,68725651284027),(1022,12148088998),(1023,16980123743),(1025,3219805),(1028,3318109),(1030,3187039),(1032,125354526973976),(1034,3318111),(1035,56631627014151),(1037,1837536825943212090),(1038,3187055),(1039,3219821),(1040,756685010740740136),(1042,1925215),(1044,3285357),(1047,900800198816596040),(1049,80273342496852),(1052,864771401797632064),(1053,1134987379439861884),(1054,80273342496880),(1055,963850593599782998),(1056,1035908187637710950),(1057,684627416702812184),(1059,47834460610569),(1063,1040449722765156487),(1064,128658364104876),(1075,1013420428889301125),(1079,125906430894253),(1080,1008886589873487968),(1091,1013422626436186257),(1092,15053034108739421585474),(1093,761196308224704647),(1094,84122639843412),(1095,810728206269186100),(1096,1040457422434017449),(1097,59380540940324),(1098,68726255427661),(1099,307042076661112988414421516332),(1100,56630687875094),(1101,128657961525401),(1102,563012082607079492),(1103,5839044630),(1104,901253294632539205489865859109),(1108,508946894631018513),(1121,309519165997544756919897989124),(1133,1139516820946329760),(1145,3984965149811403989012),(1147,3837377668281373466665),(1149,2150098844208105591415719610859524),(1151,2150098844208105591415721020260358),(1153,1053966022829768839),(1154,68725181653069),(1155,17282012711237326575327518455906025508),(1158,8486403092793753395252),(1160,508942496181780497),(1162,125356406022196),(1166,15302459497),(1184,633893310382813301942974087313),(1190,25994340330651076257693700),(1208,56631157776457),(1209,56631359103055),(1211,69823140833611887920095368),(1212,8302025743848535761056),(1213,15089914069593136472110),(1214,3837377666631099293704),(1215,1098984424098644121),(1216,972895731106570438),(1217,382835107532316694),(1218,131401304367238),(1219,1071984270166614182),(1220,140753462083795),(1221,128657961615559),(1222,846776246486589580),(1223,123709488226505),(1224,1134995625105686592),(1225,833265447134036008),(1226,972883634733392008),(1227,4353927054535982620742),(1228,1139544860908855484),(1229,15973728443),(1230,32039854985043496312889349),(1231,1139544861244620988),(1232,1139544860908855477),(1233,139102986444981),(1234,8302034753247350628512),(1235,1013430876934512800),(1236,123709823844545),(1237,508967237945262128),(1238,977365238222078024),(1239,7933005266489204342919),(1240,8597047484457519939624),(1241,8597088054792686436376),(1242,101715093749800),(1243,101709120864280),(1244,1044962122311188649),(1245,3837386691425359011907),(1246,1040449725517078681),(1247,123709555400914),(1248,8006751703237483102272),(1249,1153060609204256956),(1250,999917878962102407),(1251,118761685852295),(1252,70125630574459423940616337),(1253,123709488177287),(1254,1053948428160475305),(1255,2435078316766309433348),(1256,10336018574),(1257,60755200913676459095425040),(1258,42041906573270440252408935167459459104),(1259,833250047998459944),(1260,262470492037476332793191841836),(1261,968384434159108228),(1262,1013416031379914905),(1263,12349415559),(1264,1507475),(1265,138553766936681),(1266,170161456337568176345163591477007782920198),(1267,14497276114),(1268,118757524668552),(1269,101715093651496),(1271,139100570427540),(1272,12349464745),(1273,6641553030194527731764),(1274,88520954478656),(1275,1153060607593250925),(1276,9003069581441411481768),(1277,727944410248868925175312482310),(1278,123709555400902),(1279,14161477798),(1280,15101075598),(1281,972888030699487377),(1282,508942496047562769),(1283,31435871794169839217975337),(1284,2271892347914856037619194541916176),(1285,139104194666718),(1286,900803498021822473),(1287,160630891546948053997577512417430362701828),(1288,563003286044188704),(1289,623995532908949338447685451972),(1290,76171071437359852419358856),(1291,1139539361270243502),(1292,1139544861982597308),(1293,936845489248239752),(1294,16980336855),(1295,76473561146694288360972484),(1296,9335151503865355395219),(1297,9002839869819446263869),(1298,9003074085041039228997),(1299,73753182904656193364131925),(1300,139100570427539),(1301,3837377660034230853670),(1302,3468402264857574121497),(1303,128655209889961),(1304,139100570427525),(1305,9335151503865624019122),(1306,7969898764533436194951),(1307,3726683695789549985833),(1308,8412616123095850721344),(1309,508960090381426720),(1310,16845750444),(1311,562985691106377760),(1312,563017031214440493),(1313,1153050162367045816),(1314,508960090515308561),(1315,55531511914569),(1316,114905475416096),(1317,14899699872),(1318,8412616116498780954676),(1319,563017029805154357),(1320,68727664713805),(1321,15301681236),(1322,1098981675520925860),(1323,129208187412649),(1324,8634116660276118233255),(1325,4169401049959085973512),(1326,4169401049959085973529),(1327,990895284665188492),(1328,127008962560169),(1329,123314344747336099095494722),(1330,563000535318700052),(1331,4612100396326712680473),(1332,475423382946137693177195593753),(1333,8781650092015966797969),(1334,1040441476293132328),(1335,4612172464368527114300),(1336,8302025743298780012704),(1337,128655545508014),(1338,4021845109568224796722),(1339,4169419070955336572998),(1340,14765744338),(1341,73753035317191154129543332),(1342,4169419059958408093734),(1343,7379454324941129851014),(1344,382835108740366361),(1345,8117414157133011886213),(1346,756683907134595081),(1347,9335097462319832473764),(1348,13221142548),(1349,53332018831428),(1350,8671014642127157272613),(1351,16779165915),(1352,1949915),(1353,33551528880983088688341000),(1354,869298094524989585),(1355,4949482415780776796520441406890021),(1356,3579091732646768861193),(1357,137451571470490),(1358,17181941998),(1359,238708374114467845),(1360,3726571094801937383449),(1361,391859898503290888),(1362,7674624750318179721352),(1363,7674638263316085088398),(1364,3837377684775725506565),(1365,1040437078246555688),(1366,554659404659050863697914347656),(1367,88517196365904),(1368,9999974485),(1369,563017031214735452),(1370,563017031214342189),(1371,113260906021007),(1372,68009493773195773224362132),(1373,292766963879641105),(1374,15435898981),(1375,4169292949822187552793),(1376,3837251556495415623705),(1377,77379886400858658551627921),(1378,604183656060397776692957151380),(1379,1044962122512515238),(1380,8117414164280642797713),(1381,131407143190700),(1382,77380070868299394774728848),(1383,8634058124478226407589),(1384,1013430327178879174),(1385,118761685827731),(1386,137454054727873),(1387,77380587534779238151618708),(1388,869298644079460476),(1389,17181917409),(1390,4949489844324312168205289326452744),(1391,8412616123095850680340),(1392,828761847171096613),(1393,1071984270167023791),(1394,77380587521266241387438240),(1395,7969898764533436194949),(1396,563017031214735420),(1397,1071983720075149383),(1398,178283313818643190094904737796),(1399,972878685320454277),(1400,846777897163456665),(1401,4169432575156343152648),(1402,126457260343401),(1403,9445863475360981967008),(1404,1071953480082833553),(1405,137451571470514),(1406,7969930299079226622021),(1407,1126026915335430311),(1408,1013416031648415904),(1409,454892702778163205),(1410,56630687899670),(1411,1044962122310688903),(1412,6308945942),(1413,71939683467732264783511718),(1414,73753035317191151377784965),(1415,77380587521266241387331744),(1416,3837283095438514528273),(1417,508966136420106257),(1418,17181876462),(1419,15301681193),(1420,127005942497415),(1421,122057536045201),(1422,7674750854956036792455),(1423,131403989008559),(1424,1153060605177249967),(1425,4353927054535982620710),(1426,70126220906302428157116551),(1427,16779034735),(1428,79169199677481),(1429,122058140147872),(1430,247610980104290664207699984388),(1431,1153060606586691772),(1432,5111739213405475959457847972274201),(1433,4353940564784773193801),(1434,1134986279256465449),(1435,79170474745897),(1437,37782916774043436552929324),(1438,1139539361538703520),(1439,73753035317191152250495140),(1440,105556404936721),(1441,864770297587703849),(1442,2150183033198643116711202311913476),(1443,828750302635163781),(1444,13422633001),(1445,9261364533069014925476),(1446,140752387948716),(1447,9298185943824139460677),(1448,125355601207437),(1449,1581237),(1450,1482905),(1451,4058752127208035762214),(1452,4169432557562009690129),(1453,4612194980714644938793),(1454,4169401060404647960601),(1455,14315051745353585434628),(1456,1482791),(1457,564567155771016743521914978452),(1458,4612172464368527310884),(1459,4169432588350818648072),(1460,508960089911697440),(1461,1135008822265348120),(1462,2150190453584585897409895756611588),(1463,17181941982),(1464,9445872510600199241915),(1465,123314603042287727034376258),(1466,37480611392548597437677612),(1467,1053948428160475281),(1468,7674638256168252833801),(1469,62129588469808),(1470,17614319707706164307739722080800120838),(1471,815233455163998292),(1472,4169459613798752714829),(1473,3173137230899041058820),(1474,14429888659),(1475,124804368728071),(1476,8389484636),(1477,981897982156210240),(1478,531472589483352083),(1479,981897982155882520),(1480,727940178934465571109608914950),(1481,68725651497020),(1482,77380587606841230235598915),(1483,122056529289351),(1484,4501537038671322587186),(1485,591805161919245383289701458056),(1486,4169450606598961078320),(1487,16778977391),(1488,16980304065),(1489,436900847009046560),(1490,1098981675319328805),(1491,14905446628855839596585),(1492,743153319124181060),(1493,118761685901510),(1494,105563921317904),(1495,77380587633871627382005948),(1496,972895731106570441),(1497,122060287959219),(1498,34155991781788153232621605),(1499,486445941273698340),(1500,7674638256168252801157),(1501,7674750854956036792453),(1502,138550612820032),(1503,16980361409),(1504,14831755284),(1505,1067415241476603984),(1506,869298094323663008),(1507,579421832369903868309172002949),(1508,463918595274121235),(1509,1139544861311647922),(1510,62129588469840),(1511,307042983687519092713074475052),(1512,4169450606599095320655),(1513,563003285440167968),(1514,16912310332),(1515,14314961665113761153068),(1516,815208710380265480),(1517,307042983687519092713074475057),(1518,1098981675319459988),(1519,37783101295547713162223652),(1520,7564070390513779482757),(1521,134702322122836),(1522,3984965149810598518789),(1523,59244043661675621210194053),(1524,981902380337037398),(1525,3837377657284981891077),(1526,13429788193594314162225),(1527,1098984424568430740),(1528,58830852235300),(1529,16980386003),(1530,16980492510),(1531,106115020226720),(1532,35667149065323536305479750),(1533,139104060408001),(1534,68725651152941),(1535,35667149065323536439697440),(1536,55531511914573),(1537,139101174407316),(1538,486445941273698372),(1539,139101174407332),(1540,752158315127275528),(1541,468429892825489444),(1542,168797668150216573936684183442075429158916),(1543,1482918),(1544,990891432146198592),(1545,141295566585920),(1546,3837377684776262672452),(1547,3837283095438648746009),(1548,1071983720276877513),(1549,138546787024920),(1550,1643869942170574854),(1551,3837107435808439205893),(1552,37783285785506448125870117),(1553,3837359659931050491912),(1554,108312969494662),(1555,1004422578034016342),(1556,328785314934104084),(1557,1135044560085041344),(1558,54429382639636),(1559,8560118005452407775367),(1560,58830852235332),(1561,15973769438),(1562,122060287959111),(1563,3837138965954975301639),(1564,1765463836863447118),(1565,4612194982366664065072),(1566,137453853335751),(1567,1008921229187940551),(1568,122060220809287),(1569,8560329703775375245478),(1570,68725986992196),(1571,119860593524848),(1572,8560262140434175893637),(1573,137997098778716),(1574,68726725247067),(1575,1040453574210543817),(1576,7674750846158937038897),(1577,8560262142083443769477),(1578,70126110225837986101665990),(1579,9334975842585475711116),(1580,8634089656273023344775),(1581,8117490733720645304465),(1582,15053002578593220976646),(1583,3837359659931050475552),(1584,292185285143143903719556767776),(1585,15435898953),(1586,12027664488512367419431),(1587,13466573575556983988228),(1588,463926292795146247),(1589,98414478934114),(1590,12953370777),(1591,101167016566953),(1592,454914145603756037),(1593,563017030878896181),(1594,1886474563802689492889026456379398),(1595,1153058958997045422),(1596,1035950524204638342),(1597,60754721230774898969837608),(1598,756689958543065128),(1599,32040076422541273222185026),(1600,4612194982366663966780),(1601,3837377677628094857224),(1602,123709488251033),(1603,579421832443704351003906195496),(1604,37783101295547711215902773),(1605,125355600715816),(1606,131404995559591),(1607,16980492481),(1608,508960090515644448),(1609,972895730301075622),(1610,4169450606599229276177),(1611,7785431306752970793092),(1612,508960090381090833),(1613,927847636379238543),(1614,122060489285830),(1615,14899421326),(1616,999897533231784070),(1617,121506840191070),(1618,869295894964838560),(1619,121502813560905),(1620,37886811428492233440982372511692529737),(1621,92366023761960),(1622,756688860038086696),(1623,815243901531111464),(1624,436884902143983641),(1625,1507367),(1626,50583239565337),(1627,19608263106005427629073704767505768452),(1628,10810269458237556883522),(1629,1153043562747019436),(1630,8633945524590729429137),(1631,14899749006),(1632,4169432575156343218193),(1633,1035925232349929606),(1634,4169459613797343305745),(1635,463926292795170823),(1636,508966138433806372),(1637,4612194978516762697760),(1638,563000535318634528),(1639,52232909922324),(1640,68725584339012),(1641,67707741933633084106899601),(1642,46733808017433),(1643,1010196854899825853960200683586),(1644,4612194980714980483113),(1645,68725986992195),(1646,140752387956896),(1647,8560068465856640852101),(1648,1013431976379072665),(1649,73752924623204367514050724),(1650,73752924623204365970473093),(1651,59380540940355),(1652,73752924452054386326274181),(1653,1044962122311262409),(1654,563000534513369133),(1655,16040902799),(1656,16979451999),(1657,12027736547755672788998),(1659,140753462108367),(1660,170158797759864815615706548080821821030404),(1661,328801260268757000),(1662,1648378493358686247),(1663,16980386014),(1664,19949194593122984313012228),(1665,8449478083853298245780),(1666,168799662255901385314287837108813141786644),(1667,1728696),(1668,17181819105),(1669,7416419872882147139732),(1670,139104597319868),(1671,139104597319861),(1672,1139544861244620981),(1673,76473782561666368001384636),(1674,828755250437587089),(1675,292768063391268881),(1676,8818075149170713051206),(1677,1153045214162190481),(1678,9445746397716005191833),(1679,1153045214564942040),(1680,81917643235378),(1681,508960090515251217),(1682,16980386007),(1683,67707741920127233496916116),(1684,10773348927599706152964),(1685,123709488152729),(1686,8560329707622726180999),(1687,138003609223383),(1688,17181941871),(1689,68010268698602297154412704),(1690,1044962120431952038),(1691,1031430429688012948),(1692,139103322210485),(1693,184665178586120209),(1694,137454457438383),(1695,9003056070092773687460),(1696,1482921),(1697,8523413684433733386406),(1698,1013430876934635680),(1699,17181581519),(1700,1139544861982818492),(1701,1013431976714764496),(1702,1013431976446263501),(1703,138554371571901),(1704,122060489294039),(1705,4169459613797343305769),(1706,562985691106394148),(1707,31435797993689342836023328),(1708,9445746396616225054880),(1709,9003029036946714640556),(1710,14698610903),(1711,752158315597078536),(1712,508960088569397265),(1713,127005942497449),(1714,11342758041),(1715,15503532185),(1716,4169432590550647283760),(1717,123709555400851),(1718,98410317651988),(1719,9335097462319832539309),(1720,9335178535360133824573),(1721,15503655081),(1722,42041906573247772561218232999414726688),(1723,626473226744648405331644784657),(1724,130305551278212),(1725,138003609215174),(1726,130856783634630),(1727,68725986992148),(1728,901258132033129809412350246956),(1729,123709488251078),(1730,436899746289025041),(1731,3579091739247060246597),(1732,574474002033391393989526339718),(1733,12953395366),(1734,508963937866604583),(1735,1076422440597127248),(1736,574474002033391393987513073798),(1737,73753035317191154398240964),(1738,127006143873193),(1739,127006546477225),(1740,1153060607592603709),(1741,15906668685),(1742,77380587633858429953769620),(1743,67707741933638032379027604),(1744,32644834507272614469509145),(1745,7969898756287098986644),(1746,20605326119329653072614739004164243522),(1747,16778756283),(1748,436884902009765913),(1749,4612122914324513988628),(1750,17181687931),(1751,563017029805154349),(1752,999917878961578119),(1753,153825244228829027910474014717492913881124),(1754,8523409192380991725769),(1755,252563344724350999821138575364),(1756,68010268680583497577570324),(1757,8634089656273022886021),(1758,574474002033427421684416249990),(1759,53332622811168),(1760,12876304794493026664514),(1761,7896107245602079424593),(1762,130857387729065),(1763,3837251556495415607321),(1764,178283314408939000453610389508),(1765,2028404386586195586886435954900998),(1766,972878685924434065),(1767,32038674249289998237229062),(1768,4169459613798484222000),(1769,1008926177124515936),(1770,262470492037476332790507159556),(1771,1139532215585275928),(1772,1139516820744765464),(1773,153825244147689483557369369362417890902020),(1774,122060287959187),(1775,5071206586985648889196275609280536),(1776,485326600881513494463178973208),(1777,12953469081),(1778,14161551513),(1779,2028486098790218399601680219283477),(1780,1098981675319500964),(1781,8560329705974398263431),(1782,19949194593124084025966596),(1783,119687567288493311217205314),(1784,1071983720074371111),(1785,16443252889),(1786,3837283095438514528281),(1787,1071983720075411495),(1788,129204965392516),(1789,7969889740290744451206),(1790,68010268698602296885641361),(1791,68726725271643),(1793,999917878961963174),(1794,3837377660034230853640),(1795,2150187984958800258232302042628102),(1796,382835107062530056),(1797,2097387),(1798,269902968529801836777712238636),(1799,2150173129678439523142843855552528),(1800,20771479616327491572077834781940203566),(1801,1652879341253935148),(1802,16980467905),(1803,112163609419925),(1804,4612194985665400447056),(1805,1010196855158174857030877593632),(1806,3837386685927331012676),(1807,15089828501747556081668),(1808,3837138962656239230993),(1809,68726724976693),(1810,864788446912544809),(1811,4612194981816908292169),(1812,508942496182009901),(1813,999912378182402192),(1814,463926292795408391),(1816,6161744005855139651654),(1817,1925301),(1818,1013416031178588313),(1819,589330491504476591407790096486),(1820,16980492513),(1821,980486294215325732630040002604),(1822,1925281),(1823,3837283095438648746001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2060365,get4 s2060365 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2060365 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd54084810116d9 0x88c184830d06b6 0x19441938a8d05d2 0x36c5aa88d31216) (w 0x1b3c4fc44699172 0x184294814288df 0x141c36783a315ba 0x166449188b901b6)) (q (w 0x45468a43a383ea 0x29f2328cd7710c2 0x11bc234895703ee 0x38f4133826112be) (w 0x234c45c8967058a 0x25c41d18e3684c3 0xfb4130892309a6 0x259c16289330a16))) (q (q (w 0x38f4412865f0cba 0x7d445c88eb1c66 0x166470587350dae 0x19446fc426183ea) (w 0x3594190820b0d7e 0x36c13083330cc2 0x1cd40fa896711d6 0x7d60fa85991c16)) (q (w 0x50402a80351bf1 0x255c07d81c70bee 0x196c5ad830b0612 0x98619280db0cbe) (w 0x11d46fc8099168d 0xeb41a982611172 0x68446982e90d7e 0x259c4b58b550642)))) (q (q (q (w 0x640fa83311c2a 0x15bc4ec401981b6 0xa5c14f860481b7 0x6600c823283eb) (w 0x1bf2119c5951855 0x30b451b42618aa6 0x345a133c1cf079a 0x18f44b343a3831a)) (q (w 0x259a234c0191172 0x187452b895f0c4a 0x1cf200cc4690032 0x129c35444698212) (w 0x1f7c679840108df 0x142c08f81210e76 0x72c3ce46518a1e 0x484099465b8fd2))) (q (q (w 0x144113465d80d2 0x1986200804b0cbf 0x11843ef8e1f0a22 0x127c23747cf8f66) (w 0x12ac25086a888df 0x218666787cf104b 0xc9a440c1871221 0xeec32848b98426)) (q (w 0x1f9c33048d38a16 0x1a409587470a22 0x20945ec884711d7 0x1b5c5f580ff11a6) (w 0x37b2485c2c50bf6 0x1b5c584850b009e 0x3b444f4923800a 0x1d943f0810b0cc2))))) (q (q (q (q (w 0x24ce00284610fda 0x255e00e81d10451 0x22144afc6651bfd 0x15b44128a0b1266) (w 0x21e46b489571246 0xbfc1628b7b1216 0x37fc63f490b8bf6 0x209450588bd0cca)) (q (w 0x10746b488d30ada 0x22c445b88a70dae 0x544376835092cf 0x29cc13480170ddb) (w 0x2fc06080c31042 0x2d44b5c01905e6 0x3a45dd80e70166 0xb2442484ed0366))) (q (q (w 0x22c4082896712df 0x17ec20e890b10d2 0x234c41288ea9217 0xb1408280ff17b2) (w 0x242c48088b310f6 0x242e2fd86d7083a 0x11fc1dc886111a5 0x21865bd85010a06)) (q (w 0x2214469c58919fd 0x1f7c3d9854f12eb 0xee4285846f0cc2 0x21845bd850108fe) (w 0x11be36b850307aa 0x11bc667882518fd 0xb145bd886110f2 0x140423f83b90dae)))) (q (q (q (w 0x259a237c50307aa 0x22c44b7850307aa 0x259e20e846f10d2 0x2184039802b0451) (w 0x259c459887b058a 0x1b5c20e890b0a06 0x1294288490b8bf6 0x23ac4b7c50f12cf)) (q (w 0x17ec36b8bd90256 0x311a475c0ff020a 0x20f453982690dda 0xbcc05f80c10186) (w 0x39c05980b50032 0x13b40d980e91776 0x107447586ed9652 0x17e441e48eb921e))) (q (q (w 0x6041098151156e 0x16244f6c32702fa 0x1f9c0ce8661093a 0x1074584850b1c3e) (w 0x253c48785fb0dae 0x12740ce89ec93f3 0x27e42b68ccf0f9e 0x243c2fd86d7083a)) (q (w 0x140c23f894f12ca 0xf5437682f30a02 0x256444188eb0a06 0x1bb6485894f1176) (w 0x190c376860d181d 0xd04139879c91d7 0x89c1148743052e 0x4ac090839d073e)))))) (q (q (q (q (q (w 0xff4288490b8252 0x1aaa4f6ce1f0e8e 0x13fa482c9050cd6 0x1f6c23083d90a66) (w 0x89c023889e93f3 0x85251bc1fd07fa 0xc9c0c080590552 0xe62546c19d14af)) (q (w 0x2b763d783470686 0xf4c27f88890bc1 0x144425285370fda 0x41436b890b0a1e) (w 0x2b7435b865901fe 0x1b5c4f687430e7a 0x173c51b80ff020a 0xe7c1a08e0c9673))) (q (q (w 0x4a44be81fb073a 0x10f44238ce70fde 0x2ce41dd890901b2 0xd2e1a585389673) (w 0x2d6e1e98c1509fd 0x196412c879b0d6d 0x1fbc253868c97b3 0x2fb444982191646)) (q (w 0x3056129882d106e 0x2c8a673c6d713da 0x1fb450782190956 0x1fec27e854f0bca) (w 0x173c15982bb0f3a 0x3fc082873d0e86 0x3fc082800d17b2 0x4a44b74cf58b9e)))) (q (q (q (w 0x153c1a387ed0736 0x1b7c3fd83570d6e 0x4143a1873d0f3a 0xf6466b496f81fe) (w 0x14d435b4cd78fb6 0x1d0c4058add0ab2 0x86c5914d1793da 0x1ec46b4c65517e2)) (q (w 0x333c25285591002 0x47c551850f0a22 0xee417f86d71a2e 0x140c1ea850108fe) (w 0x2fe26fcccc70b9e 0x11845fcca0f07f2 0x1d0c56e86b70cb2 0x35a43d94e0193da))) (q (q (w 0x14442528575101e 0x380408f8aa30a1e 0x331c2e786d70a9e 0xee417f8df91c03) (w 0x140c1ea850108fe 0x2a362c48a8c9bf3 0x37e44a48e0b85e6 0x38361fe8e2c9bf3)) (q (w 0x333c2528bdb1125 0x2a8c2878511043e 0xee436b8ce7023e 0x140c1ea850108fe) (w 0x2f645fc87ec9c2b 0x1ada5fcc00d0e7a 0x224c48386f105de 0x143c288821f094a))))) (q (q (q (q (w 0x153c5fc811f1546 0x1b5c2e78cc71c2a 0xf54280847f0772 0x1ed2177c2b30a06) (w 0x47c2878825199e 0xbbc4b049079a2e 0x345e17f8df9058a 0x387c667880b0ab1)) (q (w 0x11fc1dc85110a16 0x15626fcc5010a06 0x38b63308e1588b6 0x1adc14b86f50731) (w 0x1d0c3c58add0406 0x8a409085db0e76 0xee45518133044e 0x202c7164e2f87aa))) (q (q (w 0x12943e74e2d8fce 0x38b470f850f199e 0x1b5c6fc886112ca 0x1404281847f0772) (w 0x1adc2ed82229c5b 0xc9c56e86f503ee 0x47c0968743073e 0x1b5c2528b09025b)) (q (w 0x140c1ea83b90a02 0x4b42884e3380d2 0x153c03487cf1c66 0x25941798e2d1c5e) (w 0xee417f86d710c2 0xf541e6850108fe 0x1002096c5fb0a06 0x1bea716c55908b6)))) (q (q (q (w 0x80c36f82250bbe 0x1d0c5ea878b0f3a 0x4dc09083950e76 0xf541dc8aa30266) (w 0x38be37782b30576 0x1f9c4058e2d1bf1 0xee409981211c3e 0x38b6280850308fe)) (q (w 0x1134719c611064d 0x1bb617988eb0dda 0x1bb40308e2f1c59 0xb14594894f09da) (w 0x345c2fd812d0562 0xf1c2ea81270dae 0x4b628183d5079a 0x24941628e01120d))) (q (q (w 0xbfc36b85cf198e 0xf54280847f0772 0x23ae28183cd1242 0x23ac49282c510c1) (w 0xf541e686d7025a 0x9341c7412d8a06 0x32c41cf834106ce 0x33cc28548eb8316)) (q (w 0x2fc46f789078b52 0x11fc47582ef043e 0x4dc2808553079a 0x1f1470f87e70e7a) (w 0x47c3a187bf0e76 0x62c09881210772 0xbbe28183d50dae 0x2dec430897314c5))))))) (q (q (q (q (q (q (w 0x4c470f82ef058a 0xee428086d70316 0xbbe28183d5079a 0x2036252880d0ae9) (w 0x38043e7886112c9 0x1b5c40688010ab2 0xf34280847f0772 0x1294667850307aa)) (q (w 0xbbc09647cf85de 0x1d4c042412d85fe 0x21862fd8a8c901b 0x4b445888eb85e6) (w 0x4cc02584009a2f 0x1fb470f87e10a22 0x1944667882508c2 0xee436b8d171176))) (q (q (w 0xf541e6850108fe 0x194609688b70a06 0x4841ca873d1c75 0x2a8c09981371c5a) (w 0x218445a86ed00c2 0xb0415c884909da 0x194415888bb0592 0x175409386d71162)) (q (w 0x22dc1ea83b9078e 0xbcc28183cd1156 0x25cc4834651825a 0x1cf43f384611bde) (w 0x4c408f81211c3e 0x22dc328818b0a96 0x11fc1e683d5025a 0x1b5c28085030772)))) (q (q (q (w 0x243c4b78ce6825b 0xb1415d82b312ca 0x173c6638b5b1672 0x3fc08282ff0dae) (w 0x1a432f4651825a 0x197e70f87470a22 0x95414b8367072d 0x4ac4be82270406)) (q (w 0x129433046ed8252 0x242a483c50f0a22 0x1cec3c5820304ae 0x241c0958121044e) (w 0x41436b865f0fce 0x195c5ec425781fe 0x17641ab86fa920f 0x25bc3cc82250d62))) (q (q (w 0x343c589070406 0x4ac090873d0e76 0xacc15d80ff020a 0x1e642a787fa9a2f) (w 0x153c5c94e018fda 0x25b444a8d169c5b 0xb144a7858919fe 0xeec00689071216)) (q (w 0x1b5c584850b0242 0x25b2717c0ff020a 0x1bb4162894f19fe 0x1cf439d87bb0f16) (w 0x3032376c56d0242 0xfd41738c310a66 0x41421d83cd148e 0xe145d24e37894a))))) (q (q (q (q (w 0x25b41128ba58da2 0x36dc162806900a2 0x14442528e3704ae 0x41407d86d70dda) (w 0x4b43288e2f01fe 0x241c48546ed85fe 0x1b5c0908d17001a 0x345e44a80ff020a)) (q (w 0xf342288c3108c1 0x41436b82570cbe 0x31fa12bc89501fe 0x1a409a83951c5a) (w 0xacc4b28e010e7a 0x129412b82c50576 0x1bb444a8d170a22 0x38bc07f81050dae))) (q (q (w 0x95e17f812d0ca2 0xe7c14b834116e9 0x22744be8227073a 0x243c4238129058a) (w 0x24241dc83bd087a 0x95e09682ff04ae 0x2d6c1628cf519cd 0x26ec2e78cc71672)) (q (w 0x194607f81050dae 0x169c24f854b0fd9 0x1b5c2d4850b1b7e 0x298c17385aa8ddb) (w 0x1bb42b88def108f 0x1cf400689071213 0x62c36b81211c3e 0x1a403f8db69377)))) (q (q (q (w 0x143c28881350ae2 0x2ce60c586d71376 0x336c2f28ba51225 0x194459c83b9077a) (w 0x41407d82ff04ae 0x22f212bc12d01fe 0x194612782551c02 0x1b441c285671589)) (q (w 0x442b28172958b 0x5440aa8821015a 0x21240c0817d0186 0x84c14e80cf0b12) (w 0xd7c193879d0156 0xe741cf83530682 0x33e00c819d116e 0x1f9c23084510801))) (q (q (w 0x13b45dd8c7c853b 0x2ce6193817d0426 0x22ac06888490b12 0xa741f7849f0952) (w 0x22d445b88a70a16 0xae445d4ba5833a 0x31f645b88a71c02 0x3444558b391091)) (q (w 0x31f425084ad085a 0x2ac5d2856d0a12 0x225406782b10162 0x1d5c0ce8ac5117a) (w 0x48470f873d0e86 0x175436b81290256 0x218445a88a701f6 0x4b408280ff05e6)))))) (q (q (q (q (q (w 0x1b4468740b184ae 0xa763a3829c8eaf 0x19943558dff1c1d 0x2b1645b88a71176) (w 0x3e406184f9002d 0x20840a8888702f6 0x13b456282b11776 0x4d40c281871092)) (q (w 0x1141fa804b1156 0x1d5c45e8895053a 0x143c288856d094a 0x1b5c45888610162) (w 0x229c07f810501f6 0x95c179812d116e 0x300423040b18032 0x15c42b7874714c6))) (q (q (w 0x4d428785110096 0x22dc058818b1376 0x41407f8257114e 0x2c617f86d7025a) (w 0x38dc1738c310539 0x12946db843b079a 0x357a07cc0ff020a 0xddc5e283250562)) (q (w 0x7ca096c8ef0652 0x300c6038bc50236 0x4b469c88e3070a 0x7ce2ea8137030a) (w 0x2ddc1c281991789 0x6469c885911c6 0x13b4325844c84af 0x95c4a88865169e)))) (q (q (q (w 0xcfc0f9806100f2 0x153c1e386b70f5e 0x140c2a4854b0a6a 0x2c42ea82ff0a02) (w 0x17ec1f68b09023e 0x7ce2e786d70a16 0x95e359834b0f5d 0x71c173cc09064d)) (q (w 0xd2e1c28bdd05e6 0x4b2443c0fb0da2 0x1ada096c8ef0336 0x4b42a786dd04ae) (w 0x2fe40f9812b110e 0x173c5548b5b0e86 0x47c05882ff0dae 0x23b2096cb090242))) (q (q (w 0x1b44371871b1786 0x15241c286d11332 0x221e46988e283e7 0x1eba4d0c6d11342) (w 0x2c40f94347868e 0x36dc253849f0a02 0x48428183cd07aa 0x142c0968b09023e)) (q (w 0x386447641f38dae 0x31644c249bb91de 0x171c394815509da 0x16243988a0102fa) (w 0x26ea562c0190352 0x127c25381f316a6 0x140c1e683d51b6e 0x47c36b850b0162))))) (q (q (q (q (w 0x7ce0968b090242 0x89411482910405 0x1b441c28bdc9377 0x26ec0e380fb1673) (w 0x47c082873b0f16 0x48409681f30256 0x2d45c54ba59612 0x2e2a600c17314f2)) (q (w 0x238c603c55f0aca 0x1af460085490b4a 0xc9c1088a7317ba 0x239c42682f3175a) (w 0x12a40688b530032 0xa74055849d093e 0x72c5d28bbd112a 0x1d5448389bb038e))) (q (q (w 0x1cec39b800d0f16 0x3ec08281290256 0x47c090812d03e6 0xbfc36b8b090a16) (w 0x16740ca412d8162 0x12946b484610ef6 0x2a8c288813100f2 0x14046678bf9023e)) (q (w 0x4b405882ff0dae 0x173c5ad8aa9198e 0xe145f7888683e7 0x38b4477429d8da2) (w 0xddc4c88b008953 0x12a419486fd12a2 0x1adc3d78343053a 0x1d0c2b785330a6e)))) (q (q (q (w 0x7cc07d80ff17f2 0x173c6638aa916b6 0x4b405882ff0dae 0x200425287b083e7) (w 0x11fc66785591bf2 0x298a14ec5010a06 0x16742b881311c3e 0x1a409944a98a02)) (q (w 0x1002551ce1f0e8e 0x2a8c3ef8511000e 0x2d6e23087b31c3e 0x2b408d809717cd) (w 0x5440a9883904d2 0xc9c02c82a9156e 0x12740ce818102fa 0x12a45ad82f311c6))) (q (q (w 0x15b436b88e915be 0x140c23f83c7199e 0xf545a980190a02 0x2d6e2ea8503079a) (w 0x14445d2c0510449 0x26ea5f3c12100d2 0x1cec288878b0256 0x3fc0828be701f2)) (q (w 0xd0c3d58bd681f3 0x177c2ed86ff0d6e 0x2fe6299853709fe 0x31fa600c68f0d41) (w 0x72c5fc889511d2 0xbfc5ad80ff01f2 0x314441c4bf98dae 0x2adc0a8822709da)))))))) (q (q (q (q (q (q (q (w 0x6040be81f70426 0x4ac46e819d064e 0x12942508511182e 0x1b5c4718bf9093a) (w 0x239c1798b5b0ada 0x177c6258c2a97f3 0x2fe42cc855309fe 0x3ec2b68b3911de)) (q (w 0x2c45ad80f9038e 0x3e636b812d03e6 0x1c0437c86df06c5 0x3e65a980f8825b) (w 0x3ec0e383770625 0x236419485030bca 0x3e40f9c3b9077a 0x2d4c45240f98162))) (q (q (w 0x2c607c80b1077b 0x6d4399856715ad 0x2b5e2a98ab281f3 0x1eba59cc8010ab1) (w 0x1adc5adc1db049e 0x1e2c3c285351376 0x71403f83ef196e 0x387c596873b0e86)) (q (w 0x142c1dd8121023e 0x7dc30b4bf988fe 0xac46e82250c86 0x174c5fc83cf0042) (w 0x239428583ed11ce 0xac1734c0991d2 0x30241f98b2d0042 0x48408f82ff05e6)))) (q (q (q (w 0x1b5c28583bb1612 0xb9e280850308fe 0xac604cb610449 0xfcc5968c4b8042) (w 0x241c5fc4c518776 0xeec090811f001a 0x1b7c6c04bf98a16 0x1ec44ec882318fb)) (q (w 0x11fc6284cc78a9e 0x336e36f86fa98a3 0x10043ca845b0ab2 0x207c3f289070ce6) (w 0x1e3c16282bb1006 0xe54148878b0f22 0x8944dd82290316 0xf3c010802b0f42))) (q (q (w 0x11fc1738c5117f2 0x142c17f85010a06 0x2c24090811f0dae 0x2394369834a85cf) (w 0x169454688e28697 0x33e42ab84ff08f2 0xeec2fd83f307f2 0x80a401c6d70a16)) (q (w 0x34a40ed8227049a 0x200c4774c519376 0x34483834b05e6 0x1e2c3a1878518a2) (w 0x1b5c28583bb0e76 0xe3c1cb434b85fe 0x76c127824d04e6 0xd2c60483979a52))))) (q (q (q (q (w 0x1cec3a187c50f0a 0x3ec08281290256 0x47c05882ff05ce 0x142c1dd8b090242) (w 0xfcc59642e78dae 0xeec090811f17f2 0x2fda1a5c47f0a16 0x1e8411481850562)) (q (w 0x140c1a580210056 0x1b5c58482ff0a02 0x71c19483129007 0xac40cd8bc497ef) (w 0x2fde1bb8bf70452 0xb9c40180fb0256 0x1182173c0b11612 0x2cb44838c170942))) (q (q (w 0x47c1dc8e1f001a 0x382c47148038a12 0x1ec46638b3897f3 0x11fc62588029673) (w 0x2c42818ccf0cba 0xb9c28086d705fe 0x331e35089649897 0x19543ea87f909b6)) (q (w 0x16745a283d90ca6 0x129403f807300f2 0x312c28881330262 0x140c66783b908fe) (w 0xb9c05886d70a02 0x312e1ab8c7c8ff3 0x27e42558b610c11 0x1b5c00689070e8e)))) (q (q (q (w 0x1e2c3a1878518a2 0x48408280ff0e76 0x4ac27e842b05fe 0x15442ba4b618a12) (w 0xb9c2998b6108aa 0x41407f873b101e 0x2d8605881210ff2 0x8a416182c509bd)) (q (w 0x116c60b8bf9072e 0x14244018def165a 0x241c3fb87c50e7a 0x1e1462885fb001a) (w 0x48439d878b0e86 0x1cec61c439785fe 0x115c23c85ab0242 0x2d8427f839708aa))) (q (q (w 0x41417380b10dae 0x1fe4095812901fe 0x2d8622a8574872f 0x2fdc1cb4c3988ae) (w 0xe5e3fc812b01f6 0x243c5fbc2c5044d 0x1e5c46c832703ee 0xe5c48082f30da6)) (q (w 0xe5e3fc80b10256 0x197c3a38d2917cd 0x76c5f347978f0e 0x9444838783001a) (w 0x1e5c40c857484a3 0x2c408280ff087a 0xe5c28884a505fe 0x1fe417385330dae)))))) (q (q (q (q (q (w 0x1444252825114c6 0xe5c21e879705ce 0x2c43fc810501fe 0x1ada480c6d705fe) (w 0x1e1462849078dc2 0x31f639d87430f16 0x339e03f83f307ea 0x9442ba845713f2)) (q (w 0x1e5c40c8511094a 0x1b5c08280ff087a 0x1fe41cb82e704a3 0x1caa687c2ff0162) (w 0x34e637188ed1b1e 0xd8c139826f0451 0x29443808d698dbe 0x15b417f8d3911de))) (q (q (w 0x34e627f848108f2 0x19826c0c12f0b55 0x1e0c1fe8be71a52 0x1f9c3db87bd0e6e) (w 0x360469c8d8f8f2e 0x23a423083c908f2 0x10f43cb8511094a 0x1fe408280ff072e)) (q (w 0x13fc36b82ff0162 0x343c173856f1202 0x1fc23c83d89a73 0x34e40c581350b56) (w 0x10f43cb87db1a1e 0x1fe408280ff072e 0x13fc36b82ff0162 0x14cc2ba49019202)))) (q (q (q (w 0x1e5c40c8511094a 0xbfc08280ff087a 0x115c2ba4d0f8dae 0x1f6c28884a507b2) (w 0xbfc21e87971032 0x343c67384ff0dae 0x41407f843d0a22 0x252a673c6d705fe)) (q (w 0x6d45804d0f8b86 0x34e64a383770652 0x36061128d29044d 0x1aac15b8bfd1675) (w 0x298c2a98c109c03 0x300c4ad4c118a92 0x38be3698bee9c17 0x35a2705c3771c16))) (q (q (w 0x16ac37c8701025e 0x363c23c84811c16 0x1f6c28880fb07b2 0x1b5c17f843d0f2e) (w 0x36944b24d698722 0x107c23086551712 0x304427f8d690792 0x24041c88ce70ade)) (q (w 0x10f428884a50f2e 0x1fe408280ff072e 0x2c417f86d705ce 0x5ec0b180e085cf) (w 0x212465789d3017e 0x2d44b5818082f7 0xe5e18d817303d6 0x32bc5398ce91041))))) (q (q (q (q (w 0x5f4109821102a2 0x6741938589151a 0xbcc05888b30da6 0x10f600c82e71162) (w 0x1fe601084211659 0x1fe409b818b0879 0x2c24285811f0242 0x11fc45380b10dae)) (q (w 0x10f617385010a06 0x13ac0aa8151190d 0x2a34424817d0426 0x10b46dc807b064e) (w 0x107424e84a10a5a 0x141c70f8b2d08c2 0x22dc45380b1024e 0x15b4280850308fe))) (q (q (w 0x48408f819d199e 0xb9c179843d0a12 0x1b4c1cb49018032 0x2c6c539439785e6) (w 0x2124276817b072e 0x844558137030e 0x22cc480801b079e 0x14042a485030162)) (q (w 0xb9c0ce843d0ada 0x10845a2417b8032 0x144409984a50042 0x274e01081369203) (w 0x140c28084a90b3a 0x304646988bc8953 0x2404254817b1161 0x2c436b843d199e)))) (q (q (q (w 0x140c23f88b7114e 0x5e20bdc2e70a02 0x164134843d82a6 0xc944378caf0546) (w 0x1b4c1948bef178a 0x2402151c01906ee 0x140c23f850f199e 0x66c1514bc58a02)) (q (w 0x22cc0bd88a50547 0x36da0bdc2e70162 0x229c1ec845510c2 0x1b74608486185e6) (w 0x71423082570d6e 0x21841f983c907de 0x1d0c45b82ff09fa 0x1b5c28587db114e))) (q (q (w 0xac42fc882084af 0x33c0a88dbd0bf3 0x5f445e85d30c86 0x16244698a8d0426) (w 0xbcc3a188b3064e 0x67445387370eaa 0x1b5c28583ed1162 0x155c60848619156)) (q (w 0x3512430c8b110c2 0x1074217852d0982 0x95c27f854910c2 0x22c40ce80fb0a0e) (w 0x7ac1cb80ba84af 0xe1418d817303de 0x19cc15c80ce8177 0x27946d78dff151a))))))) (q (q (q (q (q (q (w 0x159c29b88bd0ff6 0x130425085c308c2 0x2cb420e842d0a5a 0x22dc28384fd1872) (w 0x20b440c874301f6 0x229c39b875505e6 0xe5e2b688b1033a 0x33c0a885f9156d)) (q (w 0x2a340be81810426 0x27e42ac849d064e 0x67440588b7114e 0x22ac299856d1162) (w 0x155c05d88bc819f 0x10ac2a480cf08ee 0x15b4284839709fe 0x1b4c458819d04ae))) (q (q (w 0xbcc3a180fb1166 0x242445387370eaa 0xa8c70f873d114a 0x49c09081290256) (w 0x2c445988b7114e 0xb9c0bd80ff020a 0xcfc108876c8177 0xbc430b85ef0bea)) (q (w 0x22d435b85d30c86 0x1f441fe85370832 0xf6459689f9168a 0x22cc45b88a71156) (w 0x641e384a507da 0x1ebc4698650819f 0x70423085370d6e 0xfd43a187470e7a)))) (q (q (q (w 0x229c36b80cf07e6 0x1b4c17f84a5116e 0x2082067c8a51166 0x7bc134896b02b2) (w 0x17d44248211050e 0x190c0c386170bde 0x12c45a81350ba6 0x206439d89ed008a)) (q (w 0x1b4c4538c39101e 0x1b5c28883ed0ada 0x6423b83c7114a 0x22cc06783c91156) (w 0x22c436b85110a1e 0x56616486aa819f 0x3fc08280b1019d 0x33e17380bb02f6))) (q (q (w 0x129445b88a718fd 0x95e29986d70a22 0x95c2ab8d111179 0x22c406784ff0a92) (w 0x143c05888b30da6 0x33e17386d70176 0x1d1c12bc84708c1 0x62c2b781350096)) (q (w 0x22dc45388a5019e 0x12940bd80ff020a 0xb9c05d850f0a22 0xddc5f740bb8dae) (w 0x1b4c0bd80fb0176 0x2c605882e71166 0x1adc05dc2e90641 0x14d46db85cf019f))))) (q (q (q (q (w 0xeec36b855908b6 0x73c37b830e82f7 0x11bc46a42a39b42 0xa8c46888bf141e) (w 0x49c1e6817b0a9e 0x1404281847f0242 0x142c1dd8aa31016 0x5ee584811f0dae)) (q (w 0x202c2ac8535019d 0xfcc3a181c11546 0xeec090811f165a 0x140c280847f0a16) (w 0x23a2067c6d71612 0xb9e329865918e6 0xfbc067854f196e 0x47c0bd834b165a))) (q (q (w 0x142c1dd8b090242 0x1404281847f0dae 0x235c46988ca819f 0xd9412d87bc82f7) (w 0xac659822485e3 0x33e28180cf0042 0x242c1cbc2c511a9 0x41c08288d1117e)) (q (w 0x2c2408f833d019e 0x2c436b850b0776 0x5c44740cf824e 0x9e417583648bf3) (w 0x36840e78a81061e 0x1d0c3df839102f6 0x1b5c28583bb023e 0x34a328cb090242)))) (q (q (q (w 0x1e7415a82270532 0x117c29a86b705d6 0x7242ac80ab032a 0xfcc20f81c11376) (w 0xd2c3fc8b2d026e 0x202c3a183910ca2 0x1cec3c587751c3e 0xeec08f87370eaa)) (q (w 0x2c2409086d70a16 0xa66280850308fe 0xa8c4658ac51499 0x19462a485d508bf) (w 0x61429689a71295 0x4dc20e83ef196e 0x153c32887f9165a 0x140c2a4847f0532))) (q (q (w 0x47c09385070a02 0x142c1dd8b090242 0x2b1446242998dae 0x153c23083ef0ca3) (w 0x1db646883bb0a92 0x211e00a8011111d 0x12f42b2855f02a2 0x2804562817d0e52)) (q (w 0x13fc52687310b12 0x642ea88950eda 0x218636283268edb 0x7dc398890995b6) (w 0x66c0bd876d1b02 0xa64083812b1196 0x47c70f87430f0a 0x142c1dd8b090242)))))) (q (q (q (q (q (w 0x194446542998dae 0xba419346518a92 0x19444b5ca810edb 0xf3c015822503ee) (w 0x41403985010a06 0x33e05880cf0532 0x1b5c6d086530539 0xa660bd85030772)) (q (w 0x197446888031201 0x14246fc46518772 0x2a8e17686b69203 0x2f143fc86590cae) (w 0x24045f7c5110266 0x197436b82990ca2 0x140c23f83b9199e 0x25c5cd42998a02))) (q (q (w 0x3234447821509da 0x6041558059156e 0xc9436282fb0e56 0x387c230849d0642) (w 0x1f3a480c8d10ada 0x6744808511072e 0xa8c45f88cb149a 0xf1c66786d70baa)) (q (w 0x1404281847f0772 0x2c4067833d0532 0x343c23042a3824e 0x4dc26084a1030a) (w 0x107403f8c170a5a 0x47c2848e1f165a 0x19742b681270a0e 0x19743288bef0772)))) (q (q (q (w 0x11fc1dc8549199e 0xa62328c5010a06 0x19442ea82a308be 0x1b5c28085030a92) (w 0x5ea14cc0cf0162 0x33d448542a3820e 0x41c36b81211a2e 0x1eba22fc89501fe)) (q (w 0x1adc5f386518e86 0x13fc3fd85d70bbe 0x31fc29985371bfe 0x225422f8511094a) (w 0x230407f86d70546 0x3e222fc10711a2 0x2ddc55b40f986fe 0x1b1425e83b3064e))) (q (q (w 0x2b1456d872902d2 0x60422888c50e62 0x15b40da817d02a6 0x159442341698032) (w 0x128421d88c5158a 0x5440b48461093a 0x15b470f817d02aa 0x640da88d11182)) (q (w 0x1f3e4af88d482d3 0x1ca41d9869306d5 0x197c46782b10e62 0x12943e7846113da) (w 0x235c44a81690a22 0x117c45f81b501f2 0x3ec2b686d70baa 0x232c46888c101fe))))) (q (q (q (q (w 0x14b207cc019020e 0x115c4fc85c5083a 0x23042b6819d0aea 0x5a640c88cb11a2) (w 0x19cc12882c51215 0x14cc29b8dff1b5e 0x41c3cb882d08ae 0xefa128c6d701fe)) (q (w 0x240417d805907c2 0x231419083250302 0x12942508511182e 0x674128857508aa) (w 0x206446688cb0ada 0x1e5c45f82a3067a 0x234436b80ff01f2 0x2c409380cf1182))) (q (q (w 0x17e2128c299020e 0x12246a38011002a 0x1cc429685c902d2 0x115c29889f9083a) (w 0x23042b6850708b6 0x6446581b511a2 0xa8e2a48ac482d3 0x48440188c509fe)) (q (w 0x12942508511182e 0x2d8446888c108c2 0x2064465812702d2 0x230407c879704a2) (w 0x1b5c14c810701fe 0xc92067c0cf0162 0x23145628127067a 0xf3c28085491196)))) (q (q (q (w 0x140c015822503ee 0x33c03980b1020a 0x1e2c30189ba81f3 0xa444ec87950956) (w 0x3e20b4c2250452 0xac11281f712d6 0x33c08280730a06 0x235415886a4819f)) (q (w 0x1cbc5fd83b30cc6 0x129c45f819b06fe 0x298c17783cd19e6 0x387c1a58a0f0fce) (w 0x1b5c28583bb0242 0x15242818b0911a2 0x154c46b85510a96 0xdfc4cc40f98a02))) (q (q (w 0x22fc14cc6cf04a3 0x1e841ea818b119a 0x15242a988d701f2 0x16a207cc5010a06) (w 0x4a470f8461093e 0xeec07c810511a2 0xbbe58486d70a16 0xbbc1a5c3d31515)) (q (w 0x2c2407c81291746 0x169423c8b2c85df 0xfcc1fc8a6309fe 0x1e2c3c282ef18a2) (w 0x4ac70f873b0e86 0x234407c81050252 0xeec5848121023e 0x26ea07cc6d70a16))))))))) (q (q (q (q (q (q (q (q (w 0x1e2c507849f1532 0x387c39d865314c6 0x47c1ea8da1039e 0x142c1dd8b090242) (w 0x15442a585030dae 0x331a177c1070a02 0x118222fc6530caa 0x47c70f8b2d07de)) (q (w 0xbc22d2c3bb0242 0x8a4175826f0522 0xac540830f044a 0x62c2d0845f0b4a) (w 0x154c17787f9026e 0x1404281854b0aa2 0x4841dd80f9020e 0x1b5c584850b023e))) (q (q (w 0x2efc09688d681f3 0x62c27f88bf0bbe 0x2f9c13681350b3a 0x1edc70f865f00d2) (w 0x37bc3d884610e7a 0x15bc2b8856d0dae 0x234425480ff020a 0x4b61a588c101f2)) (q (w 0x2352177c18b0b55 0x22fc5df88d71c02 0x13fc23c848105de 0x4b43cb846114c6) (w 0x2344254810501fe 0x15c42b686d71182 0x33c05880f90ade 0xba419e8320825b)))) (q (q (q (w 0x195c4b486b7177e 0x140425485530cb2 0x15b409687eb020e 0x2c436b80cf01f2) (w 0x74c18740cf824e 0xd7418540f986b6 0xc8445e82e9025b 0x229419e81d391a6)) (q (w 0x49c05888a3020e 0x2b1445542f1819e 0x152428183cd0697 0xbc445181070a02) (w 0x197e06780b11162 0x172c6ac8b0f09e1 0x14b41bf80cb0e66 0x1dd420e8195117a))) (q (q (w 0x169439d8b2d0a9e 0x22dc45381270a0e 0x48408f847f0a92 0x1cce45881a90722) (w 0x4dc39983cf0695 0x484178865f0ff2 0x1b5c584850b023e 0x140c23f8549114e)) (q (w 0x2c445181070a02 0x22c2178c0cf1162 0x49c452833d03a6 0x33c05888a3020e) (w 0x139c2228a1283a7 0x171c35c86c10a5a 0x1cc446987270b8a 0x74c32f88b30352))))) (q (q (q (q (w 0x141c45882f10ada 0x140428183c70a92 0x2c406788a3020e 0x1bb20e9c019024e) (w 0x1a8445d42f18316 0xbc44528bfb0cc6 0x1f9c5318cf3094e 0xf3470f873d141e)) (q (w 0x140c23f854907aa 0x22f436b850b0a96 0x48408f85010aa6 0x41c0e984a91612) (w 0x2c445388b71146 0xd4c4cc42f1819e 0xac0c5830f114a 0x1fe42d286cf026e))) (q (q (w 0x47c09082f11166 0x154c584850b117a 0x11fc0e984a90a96 0x41c28085030a92) (w 0x33c45188a7116e 0x20e2058c6d70162 0x5cc0478b5105ee 0x1b441c2802f0286)) (q (w 0x23bc4e081af022e 0x2212017c8e311ba 0x74e43588790eae 0x1d1c56e82c51829) (w 0x173c35b80f10e86 0xa5c1b3839885e3 0x88c1018255049a 0x176c4dd80830586)))) (q (q (q (w 0x1adc3dc87930ea6 0x100407887df0fce 0x13c00282f11b6e 0x11fc36b850b05e3) (w 0x74c2ea8549005e 0x316400885f8805f 0x6bc6ac85cb15ca 0x293446b85270e5a)) (q (w 0x153c0e9802f1196 0x2c422d85310a6a 0xf542ea85491612 0x1002017c019079a) (w 0x143f687e111d6 0x11bc44142f7809e 0xbdc1fc8503079a 0x2c4435886d10f2))) (q (q (w 0x1b5c285847f1612 0x1404281802f079a 0x224c10c8b2285ef 0xd2e1628bdb0d1a) (w 0x2352222cb5505ed 0x127c253846f9aa6 0x1116222817a8b4b 0xe3c0fd829f1645)) (q (w 0x1b7c37a8ba70732 0x1d1c07886b717f2 0xfe423087e90f9a 0x17e602785fb0b9e) (w 0x197e0c08cef0e55 0x3c435b86db0b12 0x381c3a385fb0b9e 0x22fc0d785a508c2)))))) (q (q (q (q (q (w 0x11fc058800516aa 0x2c2436b850b009e 0x1cce01783cd07aa 0x127c2538e19129d) (w 0x1ccc46585f91c0e 0x1401782f7088a 0x13c280847f0162 0xf5458486d70a16)) (q (w 0x2212017c503079a 0x21e217bc86b1bb2 0x2d8a222c873158a 0xcdc2fcc11706ee) (w 0xcdc4fa85f88e67 0x149c4d345f98722 0x17e44658a4d13e6 0x2c40178391088a))) (q (q (w 0xf342ea85010a92 0x345ec402f8a06 0x196432b86b701e2 0x2c400283d5005e) (w 0x1b5c285804f0a06 0x1e34628402f9612 0x1e5e3d887ed0efa 0x127c2538d531105)) (q (w 0x31423e7c005168a 0xfcc3cb48038f26 0x143e783ef0842 0xb1444147cf809e) (w 0x1f3c010802b0452 0x142c58481d30a9e 0x1404281847f0dae 0x2b1429685c48f9f)))) (q (q (q (w 0x21b439885890352 0x152428388790f9e 0xcb44f747cf8a02 0x1df44014847822e) (w 0x5ea401c419038a 0x14d43cb48eb96aa 0x31f407888030d6e 0xfbc21083f30f2f)) (q (w 0x242e3a281229203 0x100435b87e50381 0x22fa3f2c45b0a6a 0x76c111495f96aa) (w 0xe3c126829712d7 0x1b7c37a8ba70732 0x1f0c20c87870d6e 0x3c43e887db0fb2))) (q (q (w 0x2d1459683d907f2 0x2ce23e1c04f08fe 0x269e2a789d906ae 0x1e5254cc35719b5) (w 0x1e2c40fc81f1896 0xb144d383f91376 0x8a411282910576 0x2b1623f80210056)) (q (w 0x257c56289010f85 0x153c027847f0dae 0xf3c1f78dd48f87 0x280e2938a029203) (w 0x140c00287c311d5 0x2c2436b850b0a02 0x1f0e058802f0f9e 0x23ae60d89a102f5))))) (q (q (q (q (w 0x45c4d0c3771c5d 0x232a572cd3915bb 0x2b9600c8ae51136 0xbc05887cf0f86) (w 0x1f3e1628b7a8f87 0x2c3e1a9832d062d 0x1f3c4b24b39822e 0x2d444bf88e896a3)) (q (w 0x255435b86d305d2 0x196432b887f11a2 0x1b5c058802f0f86 0x381c2fd864a805f) (w 0x1aac260849f0892 0x377c4418663058a 0x21cc36883850dc6 0x21ac295888510da))) (q (q (w 0xfb405880050a0e 0x2c2436b850b009e 0x17542a9854b0b32 0x25fe42388ee8f87) (w 0x2d861fc81fb13b1 0xd2a223c4470f31 0xacc3f48e07106a 0x1b841a283e88697)) (q (w 0x143f482f10dc3 0x20d61a286b685e3 0xe5c36b85a505e1 0xf343e18b55117e) (w 0x11fc1e380b107aa 0x152c58486d70a16 0xc09142f18aa6 0xe5e5318b450ede)))) (q (q (q (w 0xf3c1f784210f2d 0x1dbe027847f12e2 0x112c70380611525 0x1aac35184c1093e) (w 0x377c4418663058a 0x1b4c1c288730dc6 0x21ec295888510da 0x11fc1e3850710d6)) (q (w 0x152c2cc804f07da 0x2c24285876f0aa6 0xe5a3cbc6d7000a 0xe5e2a5847f000a) (w 0x1e5c4af8b550b4a 0x2c400282f10ede 0x2c2436b850b009e 0x16960d6873285e3))) (q (q (w 0x1cbc1bf8df30e2d 0xbdc2d288d70dc6 0x154c2a480b10baa 0x2b742d2473385e2) (w 0xa64466476f8a92 0x1ccc17b876f11ae 0x154c2a480b105e2 0x2344423896885e3)) (q (w 0x154c178873390fe 0x2c42808503005e 0xbc64bf886c805f 0x307a3b7c2130c2d) (w 0x9c1144797803a 0x21c02f47c3803a 0x2d04426897f817e 0x8940a881f71072))))))) (q (q (q (q (q (q (w 0x7401387c302fa 0x68c2c489230036 0x142c1f688e310da 0x9c6044a938dae) (w 0x1ada5b1c923003a 0x220a5cdc6590cae 0x2f661628ba396aa 0x2f6e1bb8e2f0b49)) (q (w 0x1e625f3c527124d 0xd6c1874bef856a 0x9bc1874bf98392 0xf3463e4c098392) (w 0x9e433a4c158052 0x307e0e788f3061e 0x312e21083f31375 0x1842108be70291))) (q (q (w 0xc9415881f7044e 0x22144c88331075a 0x2fc02f4be78722 0xbc617888be98fb) (w 0x2d84643c78d1375 0x2d12663c2250f32 0x2212673c97312e2 0x253a5edc8d717b6)) (q (w 0x1b3c1b98ce9933e 0x1a9267ac01912b2 0x1a9615b82270536 0x273a687c8d3128d) (w 0x34460278005039a 0x13c68bc005139d 0x8a44858ba69a73 0xc341758d390042)))) (q (q (q (w 0x23ba485c04f1a22 0x1a9467a88851bc6 0xba41758799051e 0x14d42a786b70cee) (w 0xfcc480841f0382 0x1d0c3fc8b2d105a 0x73c0e487470e7a 0x11fc2a48005039a)) (q (w 0xe2437b83649a23 0x1e2c6258b2d11e6 0x11fc39e873b0f76 0x142c02785010a06) (w 0x1ad41878b090dae 0xd9269cc30d05d6 0x1d0466387b70a9e 0x8941148c090522))) (q (q (w 0xc3c1758d390042 0x144858d11061a 0x13c280850308fe 0x302658486d70a16) (w 0x33d2688c72d129d 0x33a267ac41f0d56 0x33d43f285fd0d46 0x343c36785f70cc6)) (q (w 0x1adc2e683c70a92 0x36344b64ce98a6a 0x33d6210841f044e 0x20ac4b688a10d45) (w 0x1f941ec85fd0fb2 0x14d435b8ce919ea 0xd4c0e781c708fe 0x17f6159828f06ba))))) (q (q (q (q (w 0x1ec43eb83ef07b1 0x11fc2ac8801100e 0x1f541f983d88fcb 0x17f435b87990386) (w 0xd541ae87e50a6a 0x7240e7847f000a 0xfcc3f481c08bfb 0xfe420c480787de)) (q (w 0x201c1ec8b450fa2 0x11fc3f286f50d6e 0x343c36789988fcb 0x2f9c4774887910e) (w 0x1f942a7888712a2 0x221e1a98549000a 0xfbc40387e9120d 0x73c2fe88869143))) (q (q (w 0xc176830d0616 0x13c28085031812 0x17f658486d70a16 0x378c443cb5111d1) (w 0x17f443f8b9b05d2 0x17f605886d7005e 0x1e62483c3310289 0x1fb25f3c2bf056e)) (q (w 0x2fba604c5570a9e 0x226c47442bd857a 0x2fbe00c887f1296 0x2392674c56711c5) (w 0x644a3887b1136 0xa44576822499eb 0x1439e8799057a 0x9961ac8264857b)))) (q (q (q (w 0x2d4c192833110d5 0xfcc2108c1495db 0xbc463681d2982b 0x34e622a8e1483a7) (w 0x88a6a2c0d1059d 0x2db60028b6d057a 0x9bc35b85ff0445 0x2db41b083651036)) (q (w 0x1eee002873d0f76 0x146b4c109139d 0x13c2fe80ed0162 0x363e58486d70a16) (w 0xb0c162847b0271 0x9c3e1842f1376 0x305427f8923003a 0x4e600283ef07e6))) (q (q (w 0x13c68bc0ed1a2d 0x368658486d70a16 0x21ac4628a031095 0x1f0c1618b631196) (w 0x3ec05881391b42 0x142c02785fd01da 0x4e66c78b090dae 0x176406886a1059d)) (q (w 0x1e4c10145d9843e 0x80e1f783f308c2 0x2f942fc866511a9 0x80c2228ae50baa) (w 0x2a4c0e985570a9e 0x13fc0fb82910a92 0x9c3e18bef044a 0x146d0801d0052)))))) (q (q (q (q (q (w 0x142c02785fd0162 0x4e46c78b090dae 0x140c23f8b2c8273 0xd1440d41d38a02) (w 0x120438044458a6a 0x302467c84ff0a6b 0x2e6c45045f98e7a 0x152c63a830106aa)) (q (w 0x107c1e482290b46 0x142c02780050842 0x6fc5a88a628603 0x1418084ff0a06) (w 0x142c1f78b09009e 0x95445043018dae 0xf24480820305da 0x23a41748de28bfb))) (q (q (w 0x17f440dc87f1736 0x168a2fec04f000a 0x107c11385fd0a96 0x2c2436b850b0842) (w 0xa644b445fd8602 0x6fc53188e912aa 0x17f427f85030a92 0x2c2402780050602)) (q (w 0xa6636b850b07de 0x107c2d4839518e9 0x298a180c04f000a 0xc0428181bf12ca) (w 0xc061f7804f000a 0xc042fecd8709fd 0x20d41854301858a 0x201c48082ed1142)))) (q (q (q (w 0x154453181bf0a06 0x17f4403c3ef0a96 0x1414c83011036 0x2c2436b850b009e) (w 0xa642a985fc8533 0x1fca14cc6d70a16 0x1f443eb83550832 0xbb44b983d90616)) (q (w 0x13c48583970006 0x152c58486d70a16 0xa645a884fd0aa2 0x1adc67381c08603) (w 0x1f041b283451736 0xc343ed87d90392 0xc17683d90616 0x89417481668bfb))) (q (q (w 0x2cb43fc81cd061a 0x1427e83010bfa 0x2c2436b850b009e 0xc062a8854b0532) (w 0x17f600280ed1ad1 0x1f5e36b850b009e 0xc0428187f39612 0x2cb423c85a28603)) (q (w 0x140427f80ed0212 0x142c02780050602 0x4e414c8b090dae 0x11e466b43018162) (w 0x168c08481bf093e 0x154c28084ff1712 0x142c02782990602 0x2c400286d71612))))) (q (q (q (q (w 0x2f6446a42998272 0x740138229058a 0xa6401780b11246 0x7dc57682f08603) (w 0x248c00e8027044a 0xc0414c802f0162 0x248a180c1390aa6 0x2c440dc4ff0052)) (q (w 0xa661808299005e 0x28ac6798d8d183d 0x1e7415e87e7105a 0xbac3a3874316da) (w 0xf541e6827905da 0xc3418785510aa6 0x14280850311e6 0x13c3f981cf17e2))) (q (q (w 0x4e436b850b1612 0x2fb215ec2990162 0xc06148804f183a 0xb141788bfb17b5) (w 0x8942e786630602 0x9c4ab8aa917ca 0x15242a88923003a 0x3ec14c81390162)) (q (w 0x142c58482bd005e 0xf5449143018dae 0xa64058830109fe 0x206a14cc2bd005e) (w 0x4e405882990aa6 0x2dba017c2bd005e 0xdcc68941399a22 0x12f46778693188e)))) (q (q (q (w 0x5f40c0872b02aa 0x25643678883032e 0x240214cc0190dc6 0x1caa15ec3c907ea) (w 0x311c180c181097a 0x220c2b08569032e 0x25b42b686e30532 0x34e23f9c0b1005e)) (q (w 0x2f3c41585711012 0x333c5fc8c0b0cea 0x19d60e7850111e6 0x2dba404c04b1749) (w 0x2e40b948358ada 0xdcc1348c470ad2 0x54c6778693097a 0x5f40c0872b02aa))) (q (q (w 0x15b43718883032e 0x892450c01901f6 0x22844b6490b808e 0x2c4002802f0cea) (w 0x1444026890a8ceb 0x19d43f948099012 0x253c44d88ec8ceb 0x25b23f9c0191106)) (q (w 0xbc33a8c13106a 0x203c2cd85748ceb 0x11fc44b87b30d56 0x14042818ccf17f2) (w 0x228616288250f9e 0x11e4485c4810d55 0x2e72501cb451247 0x882515c7b50906)))))))) (q (q (q (w 0x8862fb80398072 0x1b3c38d81730d82 0x144402689ce9527 0x2b96212841f044e) (w 0x33bc34987690d45 0x65c39581810d0a 0x1b3c39688790dc6 0x374a3b4c0191a1e)) (q (w 0x15a43958181097a 0x1c143968879032e 0x15b42988b6f0ed2 0x248c3d94531858a) (w 0x142988575101e 0x28aa298c2c5104a 0x17ba382c8250a66 0x1a8c19386630c1a))) (q (q (w 0x33bc35c86c10d8a 0x1da639487270d0a 0x249c19384251abd 0x170c39585270d8a) (w 0x1aac35184c10d0a 0xc5618a8326884b 0x1ae436086c50bee 0x149c57289269247)) (w 0x1a146a984c10b86 0x109433189230e56 0x22141e382c5000a 0x84b)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,548888),(4,1777731),(6,1805979735667294212),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,235),(22,8412530502476195242009),(23,6198574434810541547561),(27,477416199010238508),(28,98967322140813),(30,137451571470517),(32,4612122914324849532953),(88,756661917842055193),(93,1507379),(94,1216024130420334598),(102,563007134804615245),(103,6198574430962116272153),(108,6174711875),(109,17614238573116594006839822205619388460),(110,34155954870293305093595161),(124,454899300049461268),(146,4353900032388126400519),(150,562985691106394132),(156,139103119999072),(165,90713736257586),(167,698235057715145910666859528210),(172,4169450606598088564753),(179,1458215),(180,723417223406414272396168302601731627726755276753735843846),(189,98964368785460),(223,15089819494550180372486),(224,222108194734179),(225,218259904036963),(226,224307217989731),(233,247613700187371261035693522948),(235,10773132750418941878276),(236,10773348923201055662084),(237,10773348927599370608644),(241,108307600023577),(249,6678189784575146221632),(250,4353900032388126728239),(255,1324083581899038726),(256,1324114368224616454),(257,17614096576439003086086871210206224390),(272,604186074244249544311061151885),(277,2292182188181463838263381710028846),(280,1035941177416278159),(281,1135044560084984000),(284,8486502186286791057568),(285,563003285439946777),(286,122056999116935),(287,68726725238869),(296,139104597278913),(297,4353900032388327940143),(299,1010191112170163812991410651168),(301,1806001728584532012),(304,563017030140862524),(306,68723436593188),(307,3726625148993387438100),(325,1067474069577007252),(332,9335052421368105435160),(334,168799662255896436576777326550007685480452),(337,123708548587613),(350,2150158273491421285300415744196626),(369,18777597050402363529304283675741339692),(370,105564995911824),(371,105561505751093),(375,436899746759057433),(376,864759302471450648),(378,508942496047636512),(379,869278299288141848),(384,137453853335712),(393,846777897163456660),(394,801731450360954921),(398,1507509),(419,1819488887564034066),(421,760206096036009981133033378020035892985030954079949758470),(422,53332421550148),(423,9298023808193998979227),(437,128655814009006),(438,1139539361538744494),(441,139103925936302),(442,1053948428361834670),(452,468429893160902701),(453,21341143103),(454,4501537034271128436773),(459,144296340892049234050952926176814423007238),(465,436884902143926289),(466,55531042054164),(469,604186074354943536044875022504),(475,4612122903329531928601),(478,99517077127208),(479,108311694327940),(480,109411205955716),(481,116008275722372),(482,124804368744580),(491,802222928373695967318749257732),(492,11953940561512800755716),(493,11953940565911115702276),(495,7969916788280344584325),(498,454910296507981849),(499,112163609419908),(500,553978492321488944),(501,2007224),(511,12027664488512367419398),(512,12027736546106405347334),(513,12027736550504854511622),(520,999917878962151559),(522,963883583378350214),(523,1035941177416278150),(524,213861857525859),(525,1035945575865442438),(530,103678288141027336053759699654603399371988519662578060961974992900),(538,119860593524820),(539,4401815258965170228012717729169424),(541,3726625152843020312601),(542,12550668430),(545,7969898764534040232089),(546,1837536825943236669),(547,32040297616812779986280454),(552,563005484866117705),(556,1728678),(559,7181500496),(560,15053020595190753755202),(562,112709740839044),(564,119989023840511190087385094),(565,113809252466820),(567,54405720634772875037278249),(568,120406322233476),(569,1643872141999194156),(570,12953395335),(578,1207024626471903236),(596,262472608284899506942170570772),(622,70730204196258027646017668),(637,119861130453138),(650,1126030763290714311),(664,344384532819623126703575986139047259349016),(666,563000536124137532),(699,32040039506532928642973762),(722,8412706195644597207193),(744,16913375373),(748,1863596898966022293264608860182180866821342892512690421772),(757,1031425481885646996),(758,125906229469332),(761,1062977070777794724),(764,170158797759864815615558947103335845511172),(766,3136185196506557620230),(808,19949416080169151068422148),(813,17614319690372888063741565640026431525),(814,391835709247488007),(815,137454390329504),(816,807168341448865030987638505513),(823,4612154448320548937801),(825,13429734148748914294828),(826,415985334032834920577168220201),(827,13429788191944442740780),(832,130307430383788),(833,138554371571884),(838,1648379043718479918),(839,1648378493358686254),(843,131407076245678),(850,34156139369251540314693640),(880,14905527725537117085744),(886,980480551227332701892322541600),(898,2515298597342057203464388349542448),(908,1153060608667254972),(910,382838957635182617),(921,68176901996568),(923,1751936540138848260),(924,14899478675),(925,1769950938648330244),(926,1787965337157812228),(927,3726571104149598183449),(928,1751958533056086060),(929,1823994134176776196),(930,3318039),(931,1842008532686258180),(932,1126034062429536443),(935,3252489),(936,3318025),(937,3350793),(939,16980385973),(940,3285261),(943,3252501),(945,3318037),(946,3350805),(948,633894519308524791145274605616),(950,1359923),(951,1044962122311188615),(952,3219739),(956,3318049),(957,3350817),(959,3219749),(960,3252517),(961,3285285),(963,3350821),(964,3186983),(966,3252519),(967,3285287),(969,3350823),(970,1769972931565568044),(971,468396903785209861),(972,1783483730447679532),(973,1801471740275482642),(974,1819512527466643500),(975,1842030525603495980),(976,382828510462550021),(979,3285297),(981,1751932144374407186),(982,1040453574210543748),(983,1819486138784964626),(984,14352044320389790793794),(985,14499618272979467206722),(986,307041169819187842248950251586),(988,3219773),(989,11264047740786634522141810150954383008665784911188615326374134401309130756),(992,3350845),(993,468400752277233669),(998,3350847),(999,508965588744806441),(1001,3219781),(1002,3252549),(1003,28412966877247718063005717),(1004,3318085),(1006,3187015),(1008,3252551),(1009,3285319),(1010,10779756650939830535590430053608769228442752663556),(1012,14942340130748496445506),(1013,5704802357),(1014,14610298737421724516418),(1015,56631627399206),(1016,60480052568102),(1017,61579094130712),(1018,12433582936723997425730),(1020,247610980067397176060280905734),(1021,68725651284027),(1022,12148088998),(1023,16980123743),(1025,2109623168774586121568638562516996),(1027,11327953577577551814893142716603374561525231951878),(1028,4353900023588208279559),(1030,123615321566895229081010180),(1032,125354526973976),(1034,3318111),(1035,56631627014151),(1037,28413151353713248478363669),(1038,3187055),(1039,7971296493098761931034986394533932),(1040,756685010740740136),(1042,508963938873499696),(1044,3285357),(1047,900800198816596040),(1049,80273342496852),(1050,17181941855),(1052,864771401797632064),(1053,1134987379439861884),(1054,80273342496880),(1055,963850593599782998),(1056,1035908187637710950),(1057,684627416702812184),(1059,16980025497),(1063,1040449722765156487),(1064,128658364104876),(1072,2056358),(1075,1013420428889301125),(1079,125906430894253),(1080,1008886589873487968),(1088,508942496181723153),(1091,105560297766953),(1092,15053034108739421585474),(1093,761196308224704647),(1094,84122639843412),(1095,810728206269186100),(1096,1040457422434017449),(1097,59380540940324),(1098,68726255427661),(1099,307042076661112988414421516332),(1100,56630687875094),(1101,128657961525401),(1102,563012082607079492),(1103,5839044630),(1104,168798831447844155317293831319664065847316),(1108,508946894631018513),(1116,15503605895),(1121,309519165997544756919897989124),(1129,2072801),(1133,1139516820946329760),(1141,8117125891566850179096),(1145,3984965149811403989012),(1147,3837377668281373466665),(1149,2150098844208105591415719610859524),(1151,2150098844208105591415721020260358),(1152,144294679154210597108698960016868626284550),(1153,1053966022829768839),(1154,4612194982365590298672),(1155,972883633122779284),(1156,17181712550),(1157,4169432579005238255664),(1158,8486403092793753395252),(1160,508942496181780497),(1162,125356406022196),(1166,15302459497),(1177,79328117759325935279808695556452717576550173362003972),(1184,633893310382813301942974087313),(1190,25994340330651076257693700),(1195,3837377657284981858309),(1199,105563384447028),(1203,531476988671156246),(1205,5922721126019523290836145675747332),(1207,93546884545826002841092263012660262642025877200871430),(1208,56631157776457),(1209,56631359103055),(1210,123705259687960),(1211,69823140833611887920095368),(1212,8302025743848535761056),(1213,15089914069593136472110),(1214,3837377666631099293704),(1215,891803995953307783),(1216,972895731106570438),(1217,382835107532316694),(1218,131401304367238),(1219,1071984270166614182),(1220,140753462083795),(1221,128657961615559),(1222,846776246486589580),(1223,123709488226505),(1224,1134995625105686592),(1225,833265447134036008),(1226,972883634733392008),(1227,4353927054535982620742),(1228,1139544860908855484),(1229,15973728443),(1230,32039854985043496312889349),(1231,1139544861244620988),(1232,125907034874004),(1233,139102986444981),(1234,8302034753247350628512),(1235,11419230527675137635129038203120503164925473308716),(1236,123709823844545),(1237,508967237945262128),(1238,977365238222078024),(1239,7933005266489204342919),(1240,8597047484457519939624),(1241,8597088054792686436376),(1242,101715093749800),(1243,101709120864280),(1244,1044962122311188649),(1245,88859885123832280323784710),(1246,1040449725517078681),(1247,123709555400914),(1248,8006751703237483102272),(1249,1153060609204256956),(1250,999917878962102407),(1251,118761685852295),(1252,70125630574459423940616337),(1253,123709488177287),(1254,1053948428160475305),(1255,2435078316766309433348),(1256,10336018574),(1257,310765968152494085),(1258,42041906573270440252408935167459459104),(1259,833250047998459944),(1260,262470492037476332793191841836),(1261,968384434159108228),(1262,1013416031379914905),(1263,12349415559),(1264,1507475),(1265,138553766936681),(1266,170161456337568176345163591477007782920198),(1267,14497276114),(1268,118757524668552),(1269,101715093651496),(1270,1012670619247540825065447899140),(1271,139100570427540),(1272,12349464745),(1273,6641553030194527731764),(1274,88520954478656),(1275,1153060607593250925),(1276,67792777968065419576748815993490915332),(1277,727944410248868925175312482310),(1278,123709555400902),(1279,14161477798),(1280,15101075598),(1281,153825244228826549612101055849967777087492),(1282,508942496047562769),(1283,31435871794169839217975337),(1284,2271892347914856037619194541916176),(1285,139104194666718),(1286,900803498021822473),(1287,160630891546948053997577512417430362701828),(1288,563003286044188704),(1289,623995532908949338447685451972),(1290,76171071437359852419358856),(1291,1139539361270243502),(1292,1139544861982597308),(1293,936845489248239752),(1294,16980336855),(1295,76473561146694288360972484),(1296,9335151503865355395219),(1297,9002839869819446263869),(1298,9003074085041039228997),(1299,73753182904656193364131925),(1300,139100570427539),(1302,3468402264857574121497),(1303,128655209889961),(1304,139100570427525),(1305,9335151503865624019122),(1306,7969898764533436194951),(1307,3837386685925183266823),(1308,8412616123095850721344),(1309,508960090381426720),(1310,16845750444),(1311,562985691106377760),(1312,563017031214440493),(1313,1153050162367045816),(1314,508960090515308561),(1315,55531511914569),(1316,114905475416096),(1317,14899699872),(1318,8412616116498780954676),(1319,563017029805154357),(1320,68727664713805),(1321,15301681236),(1322,1098981675520925860),(1323,1035949972032651424),(1324,8634116660276118233255),(1325,4169401049959085973512),(1326,4169401049959085973529),(1327,990895284665188492),(1328,127008962560169),(1329,123314344747336099095494722),(1330,563000535318700052),(1331,4612100396326712680473),(1332,475423382946137693177195593753),(1333,8781650092015966797969),(1334,1040441476293132328),(1335,4612172464368527114300),(1336,8302025743298780012704),(1337,128655545508014),(1338,4021845109568224796722),(1339,4169419070955336572998),(1340,14765744338),(1341,73753035317191154129543332),(1342,4169419059958408093734),(1343,7379454324941129851014),(1344,382835108740366361),(1345,8117414157133011886213),(1346,756683907134595081),(1347,9335097462319832473764),(1348,13221142548),(1349,53332018831428),(1350,126458938146984),(1351,16779165915),(1352,1949915),(1353,42041622582407462419556372932489117844),(1354,869298094524989585),(1355,4949482415780776796520441406890021),(1356,68726725025851),(1357,137451571470490),(1358,17181941998),(1359,238708374114467845),(1360,3726571094801937383449),(1361,549504032302342163),(1362,7674624750318179721352),(1363,7674638263316085088398),(1364,3837377684775725506565),(1365,1040437078246555688),(1366,554659404659050863697914347656),(1367,88517196365904),(1368,9999974485),(1369,563017031214735452),(1370,563017031214342189),(1371,113260906021007),(1372,68009493773195773224362132),(1373,292766963879641105),(1374,15435898981),(1375,4169292949822187552793),(1376,3837251556495415623705),(1377,77379886400858658551627921),(1378,766327098550681462537028701310900370802328029872154263557),(1379,1044962122512515238),(1380,8117414164280642797713),(1381,131407143190700),(1382,77380070868299394774728848),(1383,8634058124478226407589),(1384,1013430327178879174),(1385,118761685827731),(1386,137454054727873),(1387,4612235519711112863829),(1388,869298644079460476),(1389,17181917409),(1390,125907034874009),(1391,8412616123095850680340),(1392,828761847171096613),(1393,1071984270167023791),(1395,7969898764533436194949),(1396,563017031214735420),(1397,1071983720075149383),(1399,972878685320454277),(1400,846777897163456665),(1401,4169432575156343152648),(1402,126457260343401),(1403,9445863475360981967008),(1404,1071953480082833553),(1405,137451571470514),(1406,7969930299079226622021),(1407,1126026915335430311),(1408,1013416031648415904),(1409,454892702778163205),(1410,56630687899670),(1411,1044962122310688903),(1412,6308945942),(1413,71939683467732264783511718),(1414,73753035317191151377784965),(1415,9002826357369618989117),(1416,3837283095438514528273),(1417,508966136420106257),(1418,17181876462),(1419,15301681193),(1420,127005942497415),(1421,122057536045201),(1422,7674750854956036792455),(1423,131403989008559),(1424,1153060605177249967),(1425,4353927054535982620710),(1426,70126220906302428157116551),(1427,16779034735),(1428,79169199677481),(1429,122058140147872),(1430,247610980104290664207699984388),(1431,1153060606586691772),(1432,5111739213405475959457847972274201),(1433,4353940564784773193801),(1434,1134986279256465449),(1435,79170474745897),(1436,1098977826827345981),(1437,37782916774043436552929324),(1438,1139539361538703520),(1439,73753035317191152250495140),(1440,105556404936721),(1441,864770297587703849),(1442,2150183033198643116711202311913476),(1443,828750302635163781),(1444,13422633001),(1445,9261364533069014925476),(1446,140752387948716),(1447,9298185943824139460677),(1449,1581237),(1450,1482905),(1451,4058752127208035762214),(1452,4169432557562009690129),(1453,1000343807017002160010809196548),(1454,4169401060404647960601),(1455,14315051745353585434628),(1456,144296839210555928168030771995941166981159),(1458,4612172464368527310884),(1459,4169432588350818648072),(1460,508960089911697440),(1461,1135008822265348120),(1462,1182081070102033059738792870109124513931247620),(1463,17181941982),(1464,9445872510600199241915),(1465,123314603042287727034376258),(1466,37480611392548597437677612),(1467,1053948428160475281),(1468,7674638256168252833801),(1469,62129588469808),(1470,17614319707706164307739722080800120838),(1471,815233455163998292),(1472,4169459613798752714829),(1473,3173137230899041058820),(1474,14429888659),(1475,124804368728071),(1476,8389484636),(1477,981897982156210240),(1478,531472589483352083),(1479,981897982155882520),(1480,727940178934465571109608914950),(1481,68725651497020),(1482,77380587606841230235598915),(1483,122056529289351),(1484,4501537038671322587186),(1485,7919722546),(1487,16778977391),(1488,16980304065),(1489,12147621912),(1491,14905446628855839596585),(1492,743153319124181060),(1493,118761685901510),(1494,105563921317904),(1495,77380587633871627382005948),(1496,972895731106570441),(1497,122060287959219),(1498,34155991781788153232621605),(1499,486445941273698340),(1500,7674638256168252801157),(1501,7674750854956036792453),(1502,138550612820032),(1503,16980361409),(1504,14831755284),(1505,1067415241476603984),(1506,2393586806745581217320862983831572),(1507,579421832369903868309172002949),(1508,463918595274121235),(1509,1139544861311647922),(1510,62129588469840),(1512,4169450606599095320655),(1513,563003285440167968),(1514,16912310332),(1515,14314961665113761153068),(1518,1098981675319459988),(1519,37783101295547713162223652),(1520,7564070390513779482757),(1521,134702322122836),(1522,3984965149810598518789),(1523,14610330271413866733609),(1524,981902380337037398),(1525,3837377657284981891077),(1527,58830315061272),(1528,58830852235300),(1529,16980386003),(1530,16980492510),(1531,4169432570756484874248),(1532,292763115857453076),(1534,68725651152941),(1535,35667149065323536439697440),(1536,906206264896267624863316426798),(1537,139101174407316),(1538,486445941273698372),(1539,1013431426019229760),(1540,119688268305299409180672066),(1541,468429892825489444),(1542,168797668150216573936684183442075429158916),(1543,1482918),(1544,123706333429800),(1545,141295566585920),(1546,1159757182711809136869282310201778059092312070),(1547,3837283095438648746009),(1548,1071983720276877513),(1549,138546787024920),(1552,37783285785506448125870117),(1553,3837359659931050491912),(1554,108312969494662),(1555,1004422578034016342),(1556,328785314934104084),(1557,1135044560085041344),(1558,54429382639636),(1559,8560118005452407775367),(1560,58830852235332),(1561,15973769438),(1562,122060287959111),(1563,3837138965954975301639),(1564,192420978090061),(1565,4612194982366664065072),(1566,137453853335751),(1567,1008921229187940551),(1568,122060220809287),(1569,8560329703775375245478),(1570,68725986992196),(1572,8560262140434175893637),(1573,5963285941298592584784126486544390),(1574,68726725247067),(1575,1040453574210543817),(1576,48855051566222284086320996748709904388),(1577,8560262142083443769477),(1578,70126110225837986101665990),(1579,9334975842585475711116),(1580,8634089656273023344775),(1581,8117490733720645304465),(1582,15053002578593220976646),(1583,3837359659931050475552),(1584,292185285143143903719556767776),(1585,15435898953),(1586,12027664488512367419431),(1587,13466573575556983988228),(1588,463926292795146247),(1589,98414478934114),(1590,12953370777),(1591,101167016566953),(1592,454914145603756037),(1593,563017030878896181),(1594,1886474563802689492889026456379398),(1595,1153058958997045422),(1596,1035950524204638342),(1597,60754721230774898969837608),(1598,891803995416363143),(1599,32040076422541273222185026),(1600,4612194982366663966780),(1601,3837377677628094857224),(1602,123709488251033),(1603,119989724978908981572468742),(1604,37783101295547711215902773),(1605,125355600715816),(1606,131404995559591),(1607,16980492481),(1608,508960090515644448),(1609,972895730301075622),(1610,4169450606599229276177),(1611,7785431306752970793092),(1612,508960090381090833),(1613,927847636379238543),(1614,122060489285830),(1615,14899421326),(1616,999897533231784070),(1617,121506840191070),(1618,869295894964838560),(1619,121502813560905),(1620,37886811428492233440982372511692529737),(1621,92366023761960),(1622,756688860038086696),(1623,815243901531111464),(1624,436884902143983641),(1625,1507367),(1626,50583239565337),(1627,19608263106005427629073704767505768452),(1628,10810269458237556883522),(1629,1153043562747019436),(1630,8633945524590729429137),(1631,14899749006),(1632,4169432575156343218193),(1633,1035925232349929606),(1634,4169459613797343305745),(1635,79328117625517378872391409611159713054468502150250502),(1636,508966138433806372),(1637,4612194978516762697760),(1638,563000535318634528),(1639,52232909922324),(1640,68725584339012),(1641,67707741933633084106899601),(1642,46733808017433),(1643,67793163348704680587185952576523223044),(1644,4612194980714980483113),(1645,68726724984891),(1646,140752387956896),(1647,8560068465856640852101),(1648,1013431976379072665),(1649,73752924623204367514050724),(1650,73752924623204365970473093),(1652,1139532214645293120),(1653,1044962122311262409),(1654,563000534513369133),(1655,16040902799),(1656,16979451999),(1657,12027736547755672788998),(1658,1026875697064837144),(1659,140753462108367),(1660,170158797759864815615706548080821821030404),(1661,328801260268757000),(1662,1648378493358686247),(1663,16980386014),(1664,19949194593122984313012228),(1665,8449478083853298245780),(1666,168799662255901385314287837108813141786644),(1667,1728696),(1668,17181819105),(1669,7416419872882147139732),(1670,139104597319868),(1674,828755250437587089),(1675,108099036849946628),(1676,8818075149170713051206),(1677,1153045214162190481),(1678,9445746397716005191833),(1679,1153045214564942040),(1680,81917643235378),(1681,508960090515251217),(1682,16980386007),(1683,67707741920127233496916116),(1684,10773348927599706152964),(1685,123709488152729),(1686,8560329707622726180999),(1687,138003609223383),(1688,17181941871),(1689,68010268698602297154412704),(1690,1044962120431952038),(1691,1031430429688012948),(1692,1567320846489067599),(1693,184665178586120209),(1694,137454457438383),(1695,9003056070092773687460),(1696,1482921),(1697,8523413684433733386406),(1698,413801968990553399821884927436806659604488),(1699,17181581519),(1700,1139544861982818492),(1701,1013431976714764496),(1702,1013431976446263501),(1703,138554371571901),(1704,122060489294039),(1705,4169459613797343305769),(1706,562985691106394148),(1707,31435797993689342836023328),(1708,9445746396616225054880),(1709,9003029036946714640556),(1710,14698610903),(1711,752158315597078536),(1712,508960088569397265),(1713,127005942497449),(1714,11342758041),(1715,15503532185),(1717,123709555400851),(1718,98410317651988),(1719,9335097462319832539309),(1720,9335178535360133824573),(1721,15503655081),(1722,42041906573247772561218232999414726688),(1723,626473226744648405331644784657),(1724,130305551278212),(1725,138003609215174),(1726,130856783634630),(1727,68725986992148),(1728,722988418703555085364703068164),(1729,123709488251078),(1730,436899746289025041),(1732,574474002033391393989526339718),(1733,12953395366),(1734,508963937866604583),(1736,574474002033391393987513073798),(1737,73753035317191154398240964),(1738,127006143873193),(1739,127006546477225),(1740,1153060607592603709),(1741,15906668685),(1742,77380587633858429953769620),(1743,67707741933638032379027604),(1745,7969898756287098986644),(1746,20605326119329653072614739004164243522),(1747,16778756283),(1748,436884902009765913),(1749,4612122914324513988628),(1750,17181687931),(1751,563017029805154349),(1752,999917878961578119),(1753,153825244228829027910474014717492913881124),(1754,8523409192380991725769),(1755,252563344724350999821138575364),(1757,8634089656273022886021),(1759,53332622811168),(1760,12876304794493026664514),(1761,7896107245602079424593),(1762,130857387729065),(1763,3837251556495415607321),(1764,178283314408939000453610389508),(1765,2028404386586195586886435954900998),(1766,972878685924434065),(1767,32038674249289998237229062),(1768,4169459613798484222000),(1769,1008926177124515936),(1771,1139532215585275928),(1773,153825244147689483557369369362417890902020),(1774,122060287959187),(1776,485326600881513494463178973208),(1777,12953469081),(1778,14161551513),(1779,2028486098790218399601680219283477),(1780,1098981675319500964),(1781,8560329705974398263431),(1782,19949194593124084025966596),(1783,119687567288493311217205314),(1784,1071983720074371111),(1786,3837283095438514528281),(1787,1071983720075411495),(1789,7969889740290744451206),(1790,68010268698602296885641361),(1791,68726725271643),(1792,2535581007550171765673003395219497),(1793,999917878961963174),(1794,3837377660034230853640),(1795,2150187984958800258232302042628102),(1796,382835107062530056),(1798,56631627538439),(1799,2150173129678439523142843855552528),(1800,20771479616327491572077834781940203566),(1801,1652879341253935148),(1803,112163609419925),(1804,4612194985665400447056),(1805,1010196855158174857030877593632),(1806,3837386685927331012676),(1807,15089828501747556081668),(1808,3837138962656239230993),(1809,68726724976693),(1810,864788446912544809),(1811,4612194981816908292169),(1812,508942496182009901),(1813,999912378182402192),(1814,68725584339004),(1816,6161744005855139651654),(1817,131407143297202),(1818,1013416031178588313),(1820,16980492513),(1823,3837283095438648746001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2060365 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7dc0498ca1064d 0x18402982271076 0x1da421285b70286 0x6bc0c0817d02a2) (w 0x14c4442895b12a2 0x1438284ff078e 0x42407d82c50ada 0x242c23040538202)) (q (w 0x120444b442596e6 0xc1c1cf859f0d56 0x10940df88090392 0x228416288250f9e) (w 0x2022298c56f0dae 0x16740df839f060e 0x1f3c29884ff14c6 0x1b5c45082c5104a))) (q (q (w 0x1b5c3e788a100a6 0x19d401780b1000a 0x14c65df88e480a7 0x25423b4c6c51bc5) (w 0x6447788851136 0x1cbc39688e29143 0x15b4450890b96de 0x146788da49143)) (q (w 0x22143b4872a9247 0x3694342892311de 0x15b400285510b36 0x19ec2b48a928ed3) (w 0x12f41b982691716 0x6040aa8153055a 0x1cbc436819702fa 0x642988b6f17ea)))) (q (q (q (w 0x248e03082268a63 0x248a298c56d0a61 0x334c0a081f7166a 0x221419881ad064a) (w 0x3ec1e3853111de 0x15bc3b4850109fe 0x141c45085990ae2 0x19d417f802f0162)) (q (w 0x1b4216405380a6 0x222417687468a63 0x140c479830d07aa 0x14423b4c1cf0a02) (w 0x248e25288a1939e 0xc343b483d505da 0x1da60e780050a06 0x19a4515c2eb16d9))) (q (q (w 0x173c44985370d6e 0x14442528db708c2 0x2fc41e683d3139e 0x1da40df81010212) (w 0x1b5c0e78809000a 0x14cc6f785589527 0x202c54984ff1816 0x42408081bf0e7a)) (q (w 0x73c5f888090ed2 0x1436b867500a6 0x19ca029c02f0162 0x208c33ac461104a) (w 0x23fc39b87470566 0xbb418781cd17f2 0x2e9c61b48ff8616 0x2d143f489d900da))))) (q (q (q (q (w 0x208c15987409527 0x11c0268673044e 0x128425585111aa6 0x1bec47f8a93094a) (w 0x2f540e686b305d6 0xd745fc830f0616 0x2282411c6ef0dae 0xbb45968bef1202)) (q (w 0x10b2450c0050dae 0x7141ec86090436 0x86c15048ff8fb6 0x7ec3044a93843e) (w 0x10b41ec87d10832 0x1f343cf838b1526 0x128425684ab11fe 0x1bd43f286b718fe))) (q (q (w 0xc3418581c906b2 0x154c36b88a11736 0x333c28085571046 0x137a450c0050a06) (w 0x10b411382b7056a 0xfd403687f703f2 0xad65a287b313b2 0xf643ea8be70fe5)) (q (w 0x11c026842d044e 0xad425284a10a22 0x72400282eb17de 0x70226fc6d71012) (w 0x10b430483d90fb2 0x12842558047009a 0x1f9415a86b70a22 0x2e6c18583590dea)))) (q (q (q (w 0x228440481c909be 0x155c41185530dae 0x142818ccf0a02 0x2fbc6638168856b) (w 0x1ad417583610522 0xc3418782250452 0xad400081cd0042 0x333c2a985571046)) (q (w 0x1436b85010a06 0x273c625851082d3 0x13f437f8481165a 0x1cec3c583030d66) (w 0x40408483051012 0x248c60442b5800a 0x40408488090e7a 0x13fc5ea84df800a))) (q (q (w 0x1b5c1828303056a 0x19d215ac1690dde 0x38b467687010902 0x2e6c1ae87fb174e) (w 0x1ada181c82d0dae 0x144415e8de70a6e 0x4040848005139e 0xc1c38046759736)) (q (w 0xd643dd8db68fef 0x273c2fc8511060e 0x19d41ec845508ae 0x6fc3a187db0606) (w 0x2e6c0808109000a 0x5a427e86d7056a 0x2f9c33987008607 0x106441586b70dbe)))))) (q (q (q (q (q (w 0xf643e887d90faa 0x13421682270c12 0x12842558511008e 0x4240028c7f094a) (w 0xc1c0e484fd1736 0xc1c71685351012 0xad427e83031012 0xbc02981690dae)) (q (w 0x296c33945358162 0x1fa41fa806d1056 0x15bc3808481168a 0x72418385350ae2) (w 0x1427e83031012 0xad45cd81690212 0x1b5c058802f00a6 0x129409185108607))) (q (q (w 0x34230876b0a6b 0x4040848005037e 0x14cc2a98c7e801b 0xe3c1cd45f98aae) (w 0x96c3bc87c90322 0x70c41346758f3a 0x336c35b87bb8ce6 0xb0c15986750dbe)) (q (w 0x11c02682270c12 0x128425585111aa6 0x2e6c00285f9094a 0x1f562ab85530dae) (w 0x2e6c411c00518fd 0x155c29985530dae 0x1adc3dd86fa904f 0x53e1c5814e8f77)))) (q (q (q (w 0x70c3e387730f32 0x1a8415b86f10d6e 0x13411386090fe6 0x12842558511008e) (w 0x343ea8827094a 0x155c26f81c9060e 0xc0c27f85530a66 0x5a408082b51736)) (q (w 0x14c01780b10dae 0x1adc3388a2a82d3 0x14446db85cf1126 0x273c523845b0a6e) (w 0x42408084df001a 0x22545f888090ed2 0x1436b8169039e 0x14e029802f0162))) (q (q (w 0x1444582842118a1 0xf643a380f102d3 0x18046d282ce856b 0x2674288839b01a2) (w 0x208c1cb859b0b3a 0x26ec12782550686 0x1ebc1a382250452 0xac1e78021004a)) (q (w 0x1ea43e882b50006 0x1ec423087850f22 0x333c00286d70fd2 0x346280850308fe) (w 0xac010878f1375 0x3c409189cf0ed6 0x129425585110c06 0x1ad400286d701a2))))) (q (q (q (q (w 0x1e145ad40d18a06 0x12942508530856b 0xad43ec87e907b2 0x34400380011012) (w 0x14042818ccf08fe 0x2542068c0050dae 0xad62b685711216 0x14c01780b101a1)) (q (w 0x14c058873281a3 0x11fc63f40d181a2 0x306c6a98138859f 0x1416784a10956) (w 0x2e6c02980b10ada 0xbc66786d701a2 0x1e12068c5010a06 0xc0e1ec82cf8fb2))) (q (q (w 0x11c026842d1b02 0x425284a10a22 0x36040268510868f 0x2d143c283f500da) (w 0xe2e00083470fd2 0x14042a480d111d5 0x3692068c0530162 0x35d226fc6e3164e)) (q (w 0x137c14c4531858a 0x14042a4859b0aa2 0x15bc2b8856d000a 0xbc05880d11836) (w 0x1e440b440d180a6 0x14420b4c0ed0f0a 0xa400289cf182a 0x1cce5aa887889bf)))) (q (q (q (w 0x1da660d817b11a6 0xe2c3f4816909bd 0x5a600280290792 0x1dae3e180051406) (w 0xa400281691689 0x17ac0e388088f1f 0x255419680ef0ca2 0x1412c887f1736)) (q (w 0x2c43b4425981f6 0x1dac27f45eb80a6 0x23546a982c50b36 0x2efc39588bf0d0a) (w 0x15c42b688d10dc6 0xb143b547698ade 0x15bc2b882591746 0x14c414c476b8052))) (q (q (w 0x15242cd859d0dc6 0x1b442b6876b09fe 0x21b214cc6d70ed2 0xa64601853196aa) (w 0xa6607d86d70ed2 0x306a3b4cbbf117d 0x2c406885eb0532 0x282a068c053005e)) (q (w 0x6ec1d842998d26 0x19ec0f845eb866e 0x1ea616286aa8ed7 0x2142134c01904d1) (w 0x641b947af8032 0x1f5600c8a7286e7 0xdd2413c0191425 0x641b543758032))))))) (q (q (q (q (q (q (w 0x214600c898a86d7 0x285a1b6c01906d9 0x6456148a18032 0x4600c801091d7) (w 0x5247fc01916ed 0x6400b40158032 0x240e00c8902802f 0x2cf2491c019178d)) (q (w 0x6426e498b8032 0x267600c8cbc89bb 0x226a501c0191485 0x644e6489b8032) (w 0x284e00c8c58939b 0x2b3a50bc0191b75 0x6452c4a2b8032 0x6600c8a2e9487))) (q (q (w 0x340246dc1a111b5 0x29660148a2f800a 0x296e10b86ef01a1 0x2e42539cb8912d1) (w 0xd8c1268bfd04e6 0x1f7c3f387b90f26 0x146f685110802 0x1d843c181da8f73)) (q (w 0x1c404810b04e6 0x294438086df0f72 0x3440b4878f0902 0x14c06786d714e6) (w 0xbc2b7857114b6 0x1ee601484fd042e 0x342549c27503b5 0x1ee610b87b9188a)))) (q (q (q (w 0x106435b83430f35 0x38b4549877d0f06 0x2e243c785371bfe 0xa427e80d1019e) (w 0x14c1a38809000e 0xd0e36b8217005e 0x144435b84211005 0x1b5c26f80ed01de)) (q (w 0xa410b8053019e 0x1f4420c86b689bf 0x137c67c83d901de 0xbc36b878f0a6e) (w 0x344067800500a6 0x137e1a18029042e 0x259a12cc25911a1 0xbc1a184df1a2e))) (q (q (w 0x33c029802904b2 0x36021a1c6d7042e 0x137e288804d008e 0x1e6e4048d290cc2) (w 0x1e6c68b84010a21 0x203c409877f0fc6 0x115422b83c90aea 0xbc06786d70686)) (q (w 0xd0e014821700a6 0x129426f44018f72 0x1d743b087b10f06 0x1c000810b04b2) (w 0x129463f4259800a 0x1468b84df8a22 0x1ecc3a285348f37 0x9c4dd878b0f22))))) (q (q (q (q (w 0x143cd8003003a 0x2d4c474453584b2 0x21b229ac53511a2 0x155c29a474592be) (w 0x34420084ff0a66 0xbc06780530dae 0x2b62200c7b9042e 0x1cc439483b10d26)) (q (w 0xed415383748a6b 0x1cc419b81bb0bd6 0xba43698a2286eb 0x255447486ff066e) (w 0x196443f88d11736 0x3b408545eb8ca6 0x11845a28765160a 0x34a237fc029000a))) (q (q (w 0x1d844048a370f06 0x14c36b810b1a02 0x1d9610b80cf000a 0x38043c1cba311a9) (w 0x17ac37f84790902 0x33c36b8553188a 0x15c420080fb00a6 0x34410b802f0ade)) (q (w 0x6a443c45eb842e 0x345c28846ff8342 0xd1e22a84a5068e 0x1ca422accef0301) (w 0x21ac45f89f30e62 0xdd4394479b9196 0x1d123dcc73106eb 0x33c3cd8cf51342)))) (q (q (q (w 0x85c017856d00a6 0x17ac20085fb01f6 0x14c06787448803 0x1ccc46545eb842e) (w 0x251c56e88ca8e67 0x85c02980cf10f2 0x1d162008d7f0bd6 0x1cc4179886f1975)) (q (w 0x21aa3cdccf50652 0x33c3a2879b1136 0x85c017856d00a6 0x10062008d7f0bd6) (w 0x223a2f5c7311405 0x100406847458022 0x7ec3304401842e 0x1d2c3ca87dd0cc3))) (q (q (w 0x345c04185110e9a 0x1d2e40482230452 0x20c2888661044d 0x1d8c085800701da) (w 0x1e143ee87410ea2 0xe543a581db0efa 0x16ac380818d06be 0x1e3c0b484790902)) (q (w 0x15bc2b88053019e 0x1fec52d8a73005e 0xa420082170aa6 0x88a0b4c6d7188a) (w 0x1e540ed866183f6 0x1dfc5d3870106be 0x31fc40788150902 0x14c01783430aea)))))) (q (q (q (q (q (w 0x1fec0b480cf000a 0x85c20084ff0052 0x2a4c15982228e97 0x27e42ff87870f3e) (w 0x36bc2888b050d6e 0x14dc6ff80ed01de 0xd0c3a5876508ae 0x14029802f0dae)) (q (w 0xa43fd8169019e 0xd1c10b840109fe 0x33c36b84ff0052 0xd0e10b8053005e) (w 0x14c36b8ded09bd 0x14cc0b480cf000a 0xd1e2ab8217005e 0x48e091881f0ecd))) (q (q (w 0xb144d384a50a22 0xc3e182b30576 0x14cc2ab8259068e 0x14c01786d70686) (w 0x100410b80cf000a 0xba4587416982d2 0x2e6c4aa8bd50da6 0x1b5c0b4887f11a2)) (q (w 0x85c52d8053019e 0x70c35b416981f6 0x70e1ab86f50f32 0xa5c12cc1910739) (w 0x76c1ec822300fa 0xacc3c3877b0fb2 0x200c0e181c50382 0x70e37a86b706be)))) (q (q (q (w 0x10b403e821d04b1 0x1de43e483d9071e 0x1e7c3ce825b0fb6 0x3c40e1860903f6) (w 0x12842558511139e 0x141c58c7f094a 0x70e1af83570dae 0x71615982c30ce9)) (q (w 0x1f640c8807d07b1 0x89c0ed87850ef2 0xa5c22342598446 0x7141cc839f04b2) (w 0xe7a0e2c7bb0dbe 0x10b403e821d0322 0x20ac3bd87d907b2 0x1ac437d8673105a))) (q (q (w 0x7160e286030c12 0x1de41ec8e3f0321 0xe3c3e287cb0fa6 0x93415d8399073e) (w 0x273c07881c5049e 0x128425585111aa6 0x141c58c7f094a 0x33c02981c30dae)) (q (w 0x35fc0178ccf0a06 0x10040b485010aae 0xb1409141c3842e 0x8a428882b30576) (w 0xc0158021158a 0x155c281838b1afe 0x10040b48ccf0a02 0x33c002802f00a6))))) (q (q (q (q (w 0x48e0e186d7042e 0x2f5417486d31671 0x21fc4688b9b12aa 0x14c06786d70246) (w 0x85c068821714b6 0x89c023851081a3 0x5a657087008247 0xd8a0e1c66516ca)) (q (w 0x94c11141c58712 0x19c410ecb6113b2 0x1b7c0e287010bbe 0x144470385cf0d6e) (w 0x42c00380ed01de 0x37bc230875f0f82 0x31141ea83cd07a6 0x14c36b85710ade))) (q (q (w 0x85c01780cf000a 0x874703424d81a2 0x20246f68511094a 0x1c0436f85df0ce2) (w 0x14c0178e2d0dfa 0x225410b80cf000a 0x1b5c27f83d5148e 0x1b7c0e2421d81a2)) (q (w 0x1adc0778d00838b 0x37fc2ef85d71012 0x1be2129c0050a6e 0x176c2ef87bf038a) (w 0x345c08588090ec6 0x208c252851101da 0x14c067821d04a6 0x22541268217005e)))) (q (q (q (w 0x34436b84ff07aa 0x169447141c58a02 0x208a126c8791196 0x9546a242598a66) (w 0x1ddc3d580ab0326 0x1d7c61087590f4e 0x2024113875d0ec2 0x345c02680470216)) (q (w 0x1284256851101da 0x19943388259094a 0x1e543e3814e84b7 0x26ec3c5878d0ee2) (w 0x1e5c35a85cf0522 0x7401389571552 0x19c412d80030002 0x14cc36b8a6f0de2))) (q (q (w 0x3442a98557005e 0x13f410b80cf00a6 0x3b426f414f838a 0x14cc00286d704b7) (w 0x7142a98557005e 0x89a159c217019e 0x9542ec804d008e 0x2ac1b181930a22)) (q (w 0x129425084ad0956 0x1d643d387bf0eee 0x1d843b1875f0f62 0xacc0858d010eba) (w 0x2f942f085e70396 0x1436b814f0dee 0x154c2ab802f0a66 0x85c067805301a2)))))))) (q (q (q (q (q (q (q (w 0x2e62055c1c509fa 0x1d045eb414f8de2 0xace5a985308327 0x1fca15dc3770761) (w 0x1444078814f0d42 0x96425284a10956 0x140c2ab802f0dae 0x33c0e285530156)) (q (w 0xba078c0d1042e 0x53e10b80cf1046 0x21ac45f833113b9 0x11c11382b30562) (w 0x129428889cf009a 0x1436b80f1029e 0xf542ab802f0a66 0x154c12680ab0a06))) (q (q (w 0x14c2ea81c50a92 0x1360688217019e 0xddc18981c717e1 0x23444748331022e) (w 0x14c067804d10fe 0x20a026c0d1042e 0x2c8c113829f0746 0x24cc3cf800703f6)) (q (w 0x1d7c5d3835f0216 0x1fec1ea821d0e9e 0x37bc23087e9148e 0x15bc2a98c451afe) (w 0x14c01786d70ae2 0x34444a80cf000a 0x1412d4083842e 0x12940fc81228157)))) (q (q (q (w 0x1d8c3d88741174e 0x140858d010eba 0xf541af82530156 0x140427f87fb043a) (w 0x14c01780cf0dae 0x20c10b80d1112a 0x12ac70c87828157 0x14c06782590942)) (q (w 0x20c10b8895005e 0x136068804d0156 0xcb40e3835315e1 0x21fc4688bf117aa) (w 0x85c02980cf009a 0x306a026c6ef01a2 0x14c2b682f1177e 0x13410b802f019e))) (q (q (w 0x254429a89628107 0x3c63b488d68157 0x167c3318d71073d 0xb143428d530d46) (w 0x15b437188830e56 0xa2c34041238da2 0x53e0b9871b0932 0x381c2e786e10d6d)) (q (w 0x296428880ef0696 0x143f486d71a2e 0x714003810a838b 0xf541e98def0ebe) (w 0x14c2808a4709fe 0x13406880cf000a 0x85c017856f0ae2 0x2d5409140078106))))) (q (q (q (q (w 0x1cac342846e81a3 0x15242cd80d10dc6 0x14c0678c1b000e 0xbc041804d0ada) (w 0x14c60d4007842e 0xbe10b804d019e 0x2282041c8d30e65 0x1b8c18b872b163e)) (q (w 0x33c029808281a3 0x1e0178217000e 0x44017c0171075 0x20e27384e11426) (w 0xe1437186d1029d 0x221c19b88da8217 0x14c46880cf10fe 0x1340038969042e))) (q (q (w 0x1c0588868800f 0x14e5a9886c809b 0x3fc1e989ed08c1 0x31c428084ff01b2) (w 0x66c47640b18dae 0x48e1798d96819f 0x11220a7c19b1759 0x48c47641c58c8e)) (q (w 0x9cc0eb421d92c2 0x9363328bdf0e02 0x934477812312c5 0xf4c3f68781043a) (w 0x7cc63884ff0162 0x15bc2b882ff000e 0xaea029c04d00a6 0x1ccc37f80b18e62)))) (q (q (q (w 0x87617f89b710da 0x31fc25284ab132d 0x1b5c27f80d907a6 0x67419a80b084a7) (w 0x2c45558c0e8163 0x2ef470c894f12c2 0x264405540b1800e 0x128425580b08157)) (q (w 0x7cc27f83d318fe 0x9540ff40b184a6 0xff43a186510f22 0x7ce2e789970c0a) (w 0x95414d8c690ca1 0x27b441b81f30d1a 0x1adc638850101de 0x7fe2e780070dae))) (q (q (w 0x7ce2e781f30d6d 0x25420ffc2ff03fd 0x94e39487311566 0x1a141298ab311dd) (w 0x31c428080ef03e6 0x173c00386d70d6e 0xec41688ad883e7 0xbfc0f981fe84a7)) (q (w 0x48c55587fc83e7 0xcd4055412392c2 0x7cc0918ab311de 0x2c422d845d0a6e) (w 0x1c10e856d000e 0x2732029c053009a 0x1cc41da83b106d2 0x2c6398894e8157)))))) (q (q (q (q (q (w 0x48e5ef86650fed 0x22144358d7f1106 0x7fe08388d483e7 0x8766bf89130951) (w 0x37bc12cc7810499 0x230446b8c4507a6 0x874083810503fe 0x7ce029800703e6)) (q (w 0x1c9c1da86eb1399 0x21e44db86ff0e62 0x96e19785ea843b 0x87428081071196) (w 0x8762b6804d000e 0x21b20f9c1f300a6 0xdaa159c8bf196a 0x1cc41da83b105a2))) (q (q (w 0x6d4161c32f0577 0x14c0f982b285e3 0x37bc12c88ba80a7 0x22f462283d507a6) (w 0xbfc0938005000e 0x141c0d08d2683e7 0x14c0f980fb0b32 0x1ee445841f38a02)) (q (w 0x2c41ba894e84b3 0x38d439882528627 0x96418981c312a2 0x7cc55881270dfe) (w 0x14c2b680071326 0x228c09188ba8387 0x2492091c007117a 0x31141e681a11a16)))) (q (q (q (w 0x15b450180fb1826 0x2f7c3fb824c83e7 0x684685424d8cca 0x37bc3c0824d124e) (w 0x291c27f83d507a6 0x14003812303e6 0x3ec0e18053024e 0x14c0938007136e)) (q (w 0x17ac45841238a02 0x2c60588a028387 0x37fc63f84a117a1 0x2ae449341f38cca) (w 0x13fc1e981f312a2 0x2c40938005148e 0x1bfc2b680070386 0x3ec02981270246))) (q (q (w 0x22540f988ba8163 0x14003833b117a 0x2c428041c3824e 0x2c602981230386) (w 0x2940cb89b70281 0x31146bf8a3901f6 0x229402981270baa 0x10a2091c8ef000e)) (q (w 0x23b20e1c4a50942 0x49c002889503e6 0x14c05888ef0246 0x2c6003825880a7) (w 0x48e07d8d3712b1 0xee42d58b691bb5 0x2ff414a8b3a849b 0x2d1446189050d42))))) (q (q (q (q (w 0x10b2129c0290772 0xee407f812f057a 0xc646f0870084b3 0x340c0f286d306a6) (w 0x167c129825910f6 0x13419a82ff049a 0xf1c07d856f0ae2 0x1340918c450052)) (q (w 0x48c69b895a8247 0x14c280804d01f6 0x2ac69b89468247 0x2ae07d83350336) (w 0x132189c6df0325 0x140409180530156 0x273451e8da68157 0x66c1d682d105ae))) (q (q (w 0x1b7c2408e108247 0xdac37e8701051e 0x48c026431986a6 0x31144418319136e) (w 0x48e0038005110a 0x9342cf825904a5 0x41c46b8c4511aa 0x15c42b78123020a)) (q (w 0x2ae02980ab043a 0x48e00b80150e89 0x8761a98e2d0631 0x512055c0ab0a01) (w 0x167c129841d0a52 0x15bc0d088bb049a 0x264c05885990ae2 0x3ec2b6850705fe)))) (q (q (q (w 0x1c28084ff0052 0x19e033842c8163 0x1dec0df82bd031e 0x144828425168a) (w 0xeb20c7c1010052 0x167c0c782b1136e 0x15c42b7821d049a 0x140427f8029000a)) (q (w 0x226c458418f800e 0x228c0d688bb031e 0x14c00388bd0162 0x2732058c0ab024e) (w 0x6b419d83ad1496 0x8761bd8018831f 0x2c42b6833b031e 0x3ec2f640ab8156))) (q (q (w 0xacc00388a50163 0x140402980ab11ca 0xc84362872680a7 0x166439a89b7031f) (w 0x93609380070ada 0xc8468a8ca10301 0x27d42b682539116 0x93400388a501f6)) (q (w 0x1c4db80530156 0x14e2808053024e 0x2082055c56d177e 0x27ba126c011002e) (w 0xcac159825981f6 0xacc00388a50a02 0x94a029c0530156 0x229407d8319832e))))))) (q (q (q (q (q (q (w 0x1c4db8501000e 0x14c09380ab0ada 0x2ae3718d9c80a7 0x27b219bce0d10f9) (w 0x1b5c43588cf01fe 0xd1e195804c8687 0x198c359814b0be5 0x166439a414b8dfa)) (q (w 0x4944fd434b8722 0xdd6056804286d3 0x7621a5c34b00a5 0xc2467687810bbe) (w 0x1bf424086b31bde 0x22f4451835d0e02 0xe2e1ae87008713 0x4d43a3804b0a21))) (q (q (w 0x1b5c0c580ff1c3e 0x111e35983088803 0x11761a5856d031d 0x21aa1a3c32d068d) (w 0x1182237c885149e 0x364177840108f2 0xbbe28084ff0052 0x36b226fc34708b9)) (q (w 0xbbc2b6846f0696 0x137c02985710ade 0xd2c199845c8697 0x36401484df0712) (w 0x14c003850109fe 0xe263228d3e8697 0xbe0088015005d 0x1e7222ec5271b45)))) (q (q (q (w 0xc7226fc35506b6 0x6bc55c4535868e 0x21e408388ca8b3f 0xe2c1ae8a748b4b) (w 0x1766237886b0d66 0x12842558e1911a9 0xf4c2ec810718fe 0x140427f80d90696)) (q (w 0x21f22ecc53500a6 0x71c30185f30c8a 0x198c18484a50956 0x1ac41c5835d18fe) (w 0x11bc435887b0d66 0x13fc1e380d90696 0x13429a86d700a6 0x10b459645eb8bb2))) (q (q (w 0x1284288812b0242 0x17ac07f8c7f094a 0x13fc01480d90696 0x17ae2ec85010dae) (w 0xd0c338c8191871 0x19c233ac3ed14c2 0x233433a85111c3e 0x17ac240838b10d6)) (q (w 0xa406c834b0bb2 0x14c28086d709fe 0x23522ecc04d0a6a 0x115c1a580d903e6) (w 0x176429b846f020e 0x17ae29a80530a02 0xd0c4678b0519ad 0x23341f6850914c2))))) (q (q (q (q (w 0xe7414b86088687 0x1adc15c86990382 0x19444f28673085a 0x4844168cd70e86) (w 0x144470f81290256 0x3fc08385eb0686 0x14dc6ff846f1b5e 0x1342ec845b08ae)) (q (w 0x13fc01487fb01b2 0x14d402985010dae 0xd0e22386fc8253 0xe2c1ae84578bbe) (w 0x2932237c8a308b7 0x116c2ea88cb0b3e 0x22aa22dc46f0666 0x11c45a8643085a))) (q (q (w 0x71c28886030be6 0xc2425284a10956 0x3435986b118fe 0x198c24086fd1c5a) (w 0x228c459838b06ba 0x116c09383c701b2 0x1b5c27f85350252 0x14c1a5850101f6)) (q (w 0x15b418c445b800e 0x116c199850101f6 0x6bc12941298252 0x3ec083888516d6) (w 0x254429a88d70a02 0x1c1a58129117a 0x15bc17741298ada 0x173c2f242ef8ae2)))) (q (q (q (w 0x116e10382468697 0x15b428080fb01a1 0x4a41a382f30da2 0x7fe0ff888281a3) (w 0x1a02237c19d0b8d 0x5cc38d80b3016a 0x17ae66e8b4c8bb3 0x6642d584d91089)) (q (w 0x2e45c74651830a 0x5bc0a9815504d2 0x1a441b98dd702e6 0x1154338c6e31a7a) (w 0x15b439581ff0ca2 0x115628080fb0dc6 0x194645d833304a5 0x3ec2b68007032e))) (q (q (w 0x19d617784550a02 0x67c0c28c991095 0x1b8645189eb04a6 0xdcc00880ad18ad) (w 0x261466983331042 0x32378c4bd055a 0x1bc4022801508ee 0x3ec283815102aa)) (q (w 0x5f40c0872b097a 0x15bc2cc86e30ada 0x115433a86e1032e 0x1b5c177850101f6) (w 0x1692006c56d000e 0xc62177c50119fe 0x1c45883198666 0x2aa22ac0fb0ada)))))) (q (q (q (q (q (w 0x234c22a40ab86e6 0x15b400682ef0a02 0x36068812900a6 0xc7a029c1050801) (w 0x79434084650416 0x28c46f4871b03ba 0x1b8c17983851452 0x26c41040d18da2)) (q (w 0x170c0a18a130253 0x2d5c4a442ef8a4e 0x12ac18f81f7041a 0x100647e8c7f094a) (w 0x31fa055c72d0155 0x14c25444558a66 0x1a061068cee8ceb 0x19d44358d650302))) (q (q (w 0x1aa4164884b0332 0x1b8c39588d50d0a 0x166c53188d701e2 0x342b685710aa6) (w 0x14d400388a31182 0x1b8603181348ceb 0x2ee222ac4550019 0x2fc4478095142e)) (q (w 0x5f40c0815102aa 0x209415882c91096 0x235416188bf08aa 0x228c460856d033a) (w 0x155c33a88cb000e 0x223a22ac535001a 0x1bfe087811513be 0x11540bd47338666)))) (q (q (q (w 0x35b222ac5350cea 0x253c35084010dee 0x2522200c533065e 0x1ad41938603041a) (w 0x238c1ae830b05d2 0x129425084ab0802 0xbfc36b85a50bf2 0x22c447e855708aa)) (q (w 0x10060068553000e 0x14d6087811510e1 0x1004199831913be 0x15b400385531162) (w 0x1a146624401801a 0x21b439585f99106 0x6640cd86e3108a 0x211233ac107110a))) (q (q (w 0x1b8c0cc872b0bf2 0x66c254888510da 0x1fac2cd856d0cea 0x36922fcc455001a) (w 0x220c3428671066e 0x6fc44286e30e56 0x166c2b680fb020e 0x14cc2a8857114c6)) (q (w 0x17e422a800d0fd6 0xc341758db2866f 0x1aa42ef85d70572 0x21b44418da50d42) (w 0x2dbc395872f0d0a 0x140c25488850dc6 0xcdc3f585710ada 0x34299859b0aa2))))) (q (q (q (q (w 0xe54382433788aa 0xad409b830f0272 0xa743da80210056 0x11fc4a885330ada) (w 0x169447e86d70a06 0xbfc006833710f2 0x22f209cc40108aa 0x94c45242b584a6)) (q (w 0x26d40cb82b51316 0xd0414f838e84a7 0xb24488839f0d52 0x22f45b582b4866f) (w 0xd5468242b5824e 0x173c39e82ed0616 0x9a21c7c50307aa 0x5bc05984a982a6))) (q (q (w 0x20ea2ebc37302e6 0x17e645e88ef08ea 0x262c45289df1071 0x65c08781150bf2) (w 0x20ea129c9b504a6 0xad44ef82fb022a 0x22f45b581970642 0x2fc42442b5824e)) (q (w 0xcdc0a881550de2 0x19440be81810e56 0x141c18c86e3032e 0x94c3e6859d0b36) (w 0x142b88a63056a 0x100409c800d024e 0x21222fcc0070ada 0x60445d80bf066e)))) (q (q (q (w 0x1caa19bc1971042 0x65c19281810d02 0xcdc328c3330dc6 0xad42fc810f022a) (w 0x94c3e6859d0b36 0x142b88a63000e 0x100409c800d024e 0x15b432842538ada)) (q (w 0x254400388b10272 0x140a09cc40104a6 0x15d423f8819037e 0xaea129c53318fe) (w 0x21b44db8337833a 0xc9c11b85f28803 0xc3c17481c70642 0x239433186f70616))) (q (q (w 0xb0c47681f30d42 0x14cc63f84ab0942 0x140c1e3819d0b32 0x11540038401020e) (w 0x342ab804d0272 0x25450b80e883e7 0x9a44218b8f0172 0x5440aa80bf0182)) (q (w 0x5f4158884502a6 0x220c41282c90302 0x762200c49d0ada 0x1cdc2ef82750efa) (w 0xc3c359802b0df6 0x48408f8cd50616 0x10022bac007020e 0xd7444f8575033a))))))))) (q (q (q (q (q (q (q (q (w 0x14cc63f84a503e6 0x13409c859908aa 0x11543f5800d0aae 0x34c137836483e7) (w 0x1f043bd819505d6 0x202c09b830d061e 0x34e4010802b004a 0x94c28184a1095a)) (q (w 0x1b5c083829d0002 0x4e42cc8455001a 0x1d0410082a0804b 0xe541c9835b0f12) (w 0x12ac40082eb0c06 0x30b418784a5095a 0x1ed42ac8137061a 0x11fc010802b0002))) (q (q (w 0x1fac2818025053a 0x1b5c0f98975020e 0x11540068533000e 0x21b2000c1390b32) (w 0x96c477402585e2 0x2292069c5991216 0x45441c41959136 0xb0c18c89df021e)) (q (w 0x7ce4da8197032a 0x28e41f98a6111cd 0x270422188dc8403 0x94c20e820084a7) (w 0x7ca100c59907da 0x4e400080070ada 0xbbc0e188aa83e7 0x15242b680fb09fa)))) (q (q (q (w 0x29b408a82ee84a7 0x2a341938821085a 0x31d41748045008e 0x55412985030616) (w 0x15242b6817d02a2 0x12842528127000a 0x15b407d831884a7 0x2ee05d830a84b7)) (q (w 0x1444129833304b6 0x1c36b8c7f094a 0x49c00285990a66 0x155c09c8001032e) (w 0x7cc22a835d001a 0x3446982b4801b 0x4e4000856d000e 0x3607d8d6c8003))) (q (q (w 0x237409cc33b0575 0x1b4c0f28de883e7 0x96e17b886c84a7 0xa40278a2d139d) (w 0x13fc06c850b0b4e 0x1b5c584850101da 0xb446cb869681b3 0x26641d784bb0d7e)) (q (w 0x235c397837f191e 0x13418e80f1117e 0x3c606c85530a92 0xa761a3832f117d) (w 0x140a078c04d01e2 0x14e0298e1f13a6 0x21ac442834701a1 0x127c53142a1809a))))) (q (q (q (q (w 0x62c029c0530b52 0x2c2428583bb0542 0x3642a4855301e2 0x329206cc0010dae) (w 0xa8600c80f185ae 0x28440838185136e 0xbbe02680071afe 0xbde1d782d70031)) (q (w 0x1cbc17b837d0031 0x32d44db8319910a 0x13400382b305de 0xc6443642b385fe) (w 0x1f9c67985a885df 0x4dc0108e1f141e 0x142c0908901030a 0x283a18cc11f0dae))) (q (q (w 0x83454088e70056 0xa84190832505d2 0x4843f585030632 0x1b5c17781071612) (w 0x15442a9854b009a 0xbbe00080d90566 0x191c1ea8a0f11cd 0x213218cc8dd1362)) (q (w 0x18405181370312 0xcbc46e8319089e 0x142c1e382bd07da 0x48408f87eb0a06) (w 0xbbc4db8b09020e 0x1b5c159854b0aa2 0x14ac0268001000e 0xace06c85990a0e)))) (q (q (q (w 0x13c6bf80410bf9 0xbbe58486d70a16 0x142c02785fd0a01 0x26ca1b2cb090dae) (w 0x21cc7038449071e 0x6fc28183c7083e 0x1bb4260849f14c6 0x1664283852b0b52)) (q (w 0x1b5c28583ed0fd6 0x21ca1bec5510a96 0x1c6c4b8867f1246 0xb6453c884310fa) (w 0xbec105820d070e 0xc9400c86bf0d96 0x220a1c9c6e30642 0x113c324887b176a))) (q (q (w 0x201a200c3c70146 0xc32221c6d7079a 0x113c20082370eda 0xe5422188730146) (w 0x17f428183c718ea 0x16840c688450726 0xd942a4837d030a 0x141c295804d110a)) (q (w 0x13c1f687eb0b32 0xbbc58486d70a16 0xbbe00080d90566 0xbbc0c580531969) (w 0xacc58487eb0a16 0x14e00086d701b2 0x29aa06cc81b0a01 0x228a159c5970d2a)))))) (q (q (q (q (q (w 0x14a2177c007077a 0x5040a280550252 0xbec28080fb035a 0x141c4528de3064a) (w 0x49c00389b70b32 0x169c0c28d9e80ab 0x1664283850101f6 0x49c00389b700aa)) (q (w 0x22f40d6898a80ab 0x4a609389b7114a 0x26dc00c81ad01e1 0x3c60038129024e) (w 0x6ac2d484d91099 0xa04120437d830a 0xc8c35f871b050e 0x45408788390416))) (q (q (w 0x512143c3870282 0x20e42948393821e 0xa1c04c808d014a 0x141c00c88ed06fa) (w 0x3c447786e30b32 0x1542a485530252 0x14c0938007136e 0x111435b40558002)) (q (w 0x2df2078c7470bb6 0x1b5c40383ef0886 0x2c0c07841298aa6 0x3c6281830d0616) (w 0x235a06cc36501b1 0x228a143c8bd1a82 0x1bfc6cf4365908e 0x166428380d1032e)))) (q (q (q (w 0x3464f5828706ca 0x17e10380c500bd 0x342103c0bf1095 0x3642a98549000e) (w 0x3460008053024e 0x2912143c59718ed 0xacc00a4365831a 0x2d4056882104d2)) (q (w 0x54c0a881550166 0x52159c16f02e6 0x58c2cb80e109d2 0x2fc4e881810b1e) (w 0xacc08a810f1042 0x17f42818c7506a6 0x15240938005032e 0x22ec1b288490142))) (q (q (w 0x1b5c285804f07da 0x22ac09380d91612 0x2c240278129000e 0x36406886d70a16) (w 0x49c002800100aa 0xe3c4ac416380a6 0x127c2268e070c92 0xfb42d486ed0982)) (q (w 0x140c1e386d70a16 0x43c4ef883c8567 0xacc0c28d9f022a 0x142cc8507014a) (w 0x1f5c4928333024e 0x1b5c285804f024e 0x5cc16983728567 0xdf627480b501d2))))) (q (q (q (q (w 0x15442a9854b0565 0x142c584804f0252 0x15406c80d10dae 0x14c09380050002) (w 0xe3c1cb42b382c6 0x1aa42538e070fda 0x142d08c75072a 0x15442a9854b009e)) (q (w 0x2a9400c43978a06 0x1134324885b0356 0xf1c1f680a50666 0x381c1c784c10a06) (w 0x142c2d4849f0dda 0xe3e36b8127000a 0x14a442983331b99 0x141c3eb8397071e))) (q (q (w 0x15442a9854b0b32 0x142c584804f0252 0x49c00280d901a2 0xacc1b2816300a6) (w 0x14e00080550dae 0x21e202ac2830e31 0xbc445f40d1804a 0xa74029831d1196)) (q (w 0x71c2f140d9809a 0x22fc15d88ca8253 0x1c4eb82ef13e6 0x36400389d7063a) (w 0xae44b740d980a6 0x1a8435481c10cda 0x118424f84a71c32 0x41470f8743141e)))) (q (q (q (w 0x1b5c285804f0776 0x38620b1cb09023e 0x1f9c2308cf3094e 0x13c1ea8e1f141e) (w 0xeec584811f057a 0x210a0e0c6d70a16 0x294214ec1130236 0x1fc43028cf90d62)) (q (w 0x1a1400d841d07f2 0x1cac447890d119e 0xc940fb820b041a 0x142c36282fb0b12) (w 0x48408f817b0642 0x230443588cb1612 0x14c00086d7063a 0x1b7429c42b3809a))) (q (q (w 0xae448281628577 0xaec5168ccd0f32 0x41439e8773029a 0x1b5c28583bb009e) (w 0x2c2408f85010ff6 0x61c103414d91aa 0x1fe400d8137111e 0x140c0e0890103a6)) (q (w 0x5f40a888d502c6 0x155c2a7819d0302 0x47c0bd8589029a 0x13c1a3886b1196) (w 0xacc584850b0776 0x36402980010dae 0x1c4f5831c8037 0x53617d888e81b3))))))) (q (q (q (q (q (q (w 0x50448680991ac6 0x27ac399888b0b3e 0x36446581af1146 0x36600386d70a16) (w 0x6a0b1c72d12d9 0x6e000805301b2 0x264206cc3ed0a15 0x26641d6873d1812)) (q (w 0xc341fc83530056 0xba435f89490616 0x64190820d05ae 0x23f4471832f1b16) (w 0x32d42a480071162 0xd742ba41c18a06 0xace01581d2840f 0x252418680f107e6))) (q (q (w 0xc94190820d05d2 0xaee28188fd0dae 0xc9c4a382e901e1 0xbbe47e82370c92) (w 0x28c09b818710b1 0xf1c177844f00c2 0x29844a342ef8a06 0x246c1f983cd1292)) (q (w 0x70410382bb05de 0x47c281850b07da 0x169465a8b090242 0x1b5c283852b10f2) (w 0x23f400d82ff0002 0x70602980071162 0xcec0d685351b3d 0x238c19d850713be)))) (q (q (q (w 0x17f215dc0071162 0x177c0e942ef824e 0xbb401582bd0df6 0xc2c18785030d66) (w 0xd7417783479c5a 0xe3e02788fd06cb 0x1afc6e9867f0e35 0xc842c7859706a6)) (q (w 0x49c47e865118ea 0x152419980190dc6 0xc3407882b2872f 0x140a078c5030a02) (w 0x25441778501072e 0x1b5c285804f071e 0xaec58480071162 0x400d80530382))) (q (q (w 0xaee26b8cc48383 0x41c01242ef8d0a 0xc3437a838c804b 0xac3f2438d8616) (w 0x1b5c185830d071a 0x16ec394438d8776 0x2aac227844d19de 0x16241938181046a)) (q (w 0xf1c1978319033a 0xc6419788dc8633 0xaf41c682e90642 0x1b5c2a780d1023e) (w 0xfb41dd8053000e 0x140c280847f009e 0x13401280011612 0x34a012c01b0382))))) (q (q (q (q (w 0x70402680250b12 0x9600086d70a16 0xd7410385fd068d 0x17f2068c04f0fd6) (w 0x1b5c285804f020e 0x34e00d80011612 0x142c06889750381 0x940008b090dae)) (q (w 0x8d422642078036 0x20c1908327046e 0x1fac078892705d2 0x258a041c503078e) (w 0x10741f98b4f14c2 0x16240be81550106 0x140c1f686d7033a 0x344027804d11a6))) (q (q (w 0x2c2408f86d70a16 0x70401280d3040e 0x2372012c0010036 0x226c473404d8586) (w 0x30245238cf514c2 0xfcc1f783f50e7a 0x142c093800507da 0x26d40ca8ab9009a)) (q (w 0x14c00080070dae 0x6bc084810101f6 0x1360e080250036 0x3240b985650029) (w 0xecc13488ff04fe 0x12f41b5815302aa 0x280466e817d0e52 0x20e45287310b12)))) (q (q (q (w 0x358a068c1af03e5 0xa6405540d385f6 0x239c2c48ce90157 0xfcc0d7813911de) (w 0x20c285845d01a2 0x1b5c07d81af009a 0x7040298001000e 0x804285404d804a)) (q (w 0x26d416186d70a06 0x400381af032a 0x13602680250382 0x13c093800506c9) (w 0x20e2b380aa80a7 0xad2055c0150499 0x14c00388d30b12 0x458486d70a16))) (q (q (w 0x6c02681c1004a 0x6e06080e08003 0x358a012c6890d51 0x1b244dc404d85e6) (w 0x210432389b880a7 0x4e61a8826881a3 0x1d1a0cac5271469 0x20ba0e0c0ff020a)) (q (w 0x9a2068c3c501a2 0x1b2419341f39496 0x81e23d84288403 0x7dc106860512b9) (w 0x167a11bc6570caa 0x2fc44aa424d822e 0x1db213fc1c703ca 0x1adc00388b7046e)))))) (q (q (q (q (q (w 0x432b86590dae 0x1e6c486168003 0x17cc11bc5d10085 0xad62b68b268533) (w 0x2a1a15eccef02fd 0x28f401e42c383c2 0x55c134403d84d2 0xc660c68d8482af)) (q (w 0x37ba1a3c67b04d1 0xfc6bc43658e7a 0x116a1c6c5f50be2 0x159400b40918122) (w 0xdfc45f438f8abe 0x1a8c2518e0e872f 0x1a5439543bd8d56 0x10061f3882687f3))) (q (q (w 0x113a221c6911415 0xf842f940d981b2 0x912222c64903ce 0x111222ac1e1167e) (w 0x8de0f383e1046e 0x276222dc02b0a05 0x140a256c5570a9e 0x11cc33945358bb6)) (q (w 0x14e60c48c9888e7 0x347a2acc1871409 0x1b2430d45758b12 0x167e26c86a88b3b) (w 0x74e186845b03a5 0xc7c17c8acb130d 0x176e3248d2c8b43 0xc2c186835b03b1)))) (q (q (q (w 0x17f620a861a8bf3 0xdf2328c2c91929 0xd4c0b9437d8ad2 0x1be0378e1e8ce3) (w 0xace28182b3061d 0x180a17bc32f05ed 0x12ec5b746758d6a 0xeca25dc6e30e4a)) (q (w 0x62469d468191fe 0x8a43c68be68ddb 0xaac19246f19376 0xc3c6cc88f28df7) (w 0x1c161768a808dff 0x7c2399cafb04d1 0x198c51247458506 0x1d3e04d8b468e97))) (q (q (w 0x1b3c2f7876b0be9 0x22c431b89468eb3 0x1d8658b8c8a8ebf 0x9223b1cb491155) (w 0xefc3ac4765939a 0x14ec00a80170022 0x270c24a8b6f0976 0x1d8436785d31332)) (q (w 0x1a4c64747598c3a 0x1d663ac876786da 0x1da64a7862f128d 0x25823b5c6930c29) (w 0x18dc43d47718c7a 0x21a431e88828ee7 0x235431e88a28eef 0x1dee3b888b48ef3))))) (q (q (q (q (w 0x1e261f081e70711 0x2a6a3c6c2a70d2d 0x1dc23c7c1530dce 0x18b410b82ff0eb2) (w 0x18f446a47718002 0x1dc6000877116a6 0x2cb23acc7590ef5 0x22ea3c8c50313a6)) (q (w 0xbdc3ac479785ee 0x2d4c00087970c4a 0xcbc4f847978ee2 0x1d6431288ba8f37) (w 0x1dc4000836d0f36 0x254a1b6c79706f2 0xdb23acc9590c4a 0x18f4476436d8e5e))) (q (q (w 0x1e5e31d88ec8ee3 0x1dae1348a430ed5 0x2e2c3cdc3dd143d 0x1dac17e86cd09f2) (w 0x1e2441c82c319d6 0x239c36785db0ba6 0x23b4317862511ca 0x22943cb88dd0dc6)) (q (w 0xdb4000861d0ee2 0xdb66d3826885fb 0x17c227cc623176d 0x17c22edc3ab0506) (w 0x1c6a311c3ab04f6 0x3823cbc6e50ac2 0x1a4c1b947a789c6 0x1a5c54e47ab953a)))) (q (q (q (w 0x38415282de8f6b 0x13242d442df81d2 0x1ee63a184de8993 0xdb21a3c6e7068d) (w 0x1a9a1b6c71b0cf6 0x15a438946a7853e 0x1a409a47138cf2 0x1efe17589d88f77)) (q (w 0xdcc38b83470e31 0x1ed625d87b4868f 0x2a1a3e2c211064d 0x137a02ac67b00aa) (w 0x1a4c57147c78572 0xb8e34382e28f93 0x15a427480b50935 0xc223e5c67907ba))) (q (q (w 0x45454147cd8392 0x3dc2a284fa8fa7 0x3de17c874906a2 0x20a2a2c06d044d) (w 0xab42fe4083835e 0x36d2062c0c7018a 0x162c64e40c78a42 0x136195804c855b)) (q (w 0x2b6a2fec333185d 0x18f43e747d78e62 0x93619c824c8f9f 0x2cb219cc6cf0e25) (w 0x18e450347138772 0x1f760028dec8fb7 0x1fe23f1c3bb1b6d 0xccc00c47e58776)))))))) (q (q (q (q (q (q (w 0xf63ea803c8fd3 0xd1a11bc09d046d 0xee45a243478d9e 0x8ae329822a8fe7) (w 0x312171c65505c5 0x28c1be40c58552 0xbde39782f686fb 0x27b2101c3f50405)) (q (w 0x1b3c1b646d98db2 0x10961dc842486db 0x262a3f2c04b0fc9 0xeec10147f78662) (w 0xdb61b9836c8407 0xdb21ddcb7b0849 0xb0c134442584ba 0x1fe61b686c10dce))) (q (q (w 0x1ff60c3807b026d 0x42400cb1b03e5 0x270a401c4e709c2 0x1a445354807975e) (w 0x384c34748098b2e 0x204e0aa817c9017 0x3dc40ac7c504d1 0x165c1fc48198ba6)) (q (w 0x207e04981429037 0x20623d3c0c30f4d 0x18b44a4482385f2 0x18b443e482b9162) (w 0x1dcc434482f90d2 0x189431688ba8ee7 0x1f244508818908f 0x35bc17986d10dc6)))) (q (q (q (w 0x47c3c848198ba6 0x2d2465587628f23 0x10c424383e68ec7 0x208e41182688863) (w 0x2a1c2f787971455 0x1b3c1b988230cf6 0x33ac3e486e30ba6 0x1d8c2e9879b0a0e)) (q (w 0x1dec3b086cf0c3a 0x25923cbc001108e 0x1712411c8b70c7a 0x289a429c55d0afa) (w 0x1c3636785490e1a 0x9a242dc6c90641 0x21be36888a116e2 0x48408f876d01e1))) (q (q (w 0x24543f586d70262 0x247420e820d009a 0x962078c18b0002 0x3c408389150656) (w 0x20443cb82fd0dde 0x2af43ac40f18002 0x3c4469876884b3 0x1daa078c00104b2)) (q (w 0x221e364875985f2 0x9ec445c20d063e 0x83419982470492 0x247405282590c3a) (w 0x3c607887970002 0x1d6446dc20d064d 0x430e85d30586 0x1e423acc0f10f2e))))) (q (q (q (q (w 0x21f45e2818b0242 0x140423f83b912ba 0x274a3c8c5030dae 0x259444187f30316) (w 0x318c3c8862512e6 0x175400087590a96 0x140c280847f01e2 0x8343b6475985fa)) (q (w 0x48408f894903a6 0x21e4312863b178a 0x1d64465894f1296 0x1e5c00085030772) (w 0x1d6636b80f10baa 0x12dc6eb87c90ff1 0xd923c8ca611b8a 0x4145b488d11182))) (q (q (w 0x1e440c58121020e 0xfb444f850b01da 0x1e5c000861d14c2 0x7fc36b82fd01e2) (w 0x233c083887c81db 0x7fc2d2862501da 0x233a076c0010eb2 0xb0a17ec8d50c4a)) (q (w 0x3c4199801910b6 0x3b43cb80010c3a 0x93c1aa8dca8033 0x66469801881db) (w 0x1c3c3888c6f10dd 0xcac17981e50be6 0x187454482530706 0x400c80f10f2e)))) (q (q (q (w 0x1e5c07880190162 0x2494312891e8033 0x228c31c88cc8163 0x93e0e786fe81e3) (w 0x3e418781d511f5 0x1bfe0458c7c86cb 0x24d2388c213081a 0x87c18747598032)) (q (w 0x2e5406d4791873e 0x152435185a7053e 0x134426386630cf6 0x1afc4ea87150e2e) (w 0x1ebc190826b0d8a 0xd4c65887cf0682 0x1d6431e82c5073e 0x641c8833d115a))) (q (q (w 0x1c5e41a85a681b7 0x1ebc2e9864300a9 0x1dc446e824f11ca 0x15661488bf067a) (w 0x16a426387e30a15 0x1b5c2fd87ff0ee3 0x1fe63a38b728f2f 0x4c4039811f0f2d)) (q (w 0x30a43ac865d026e 0x36c38b854900aa 0x237a02ac019115a 0x1c5e0c580db8032) (w 0xdfc1d9878f11fd 0x1c5c00c878f90aa 0x15602a8189030a 0x47c49a856f0ff1)))))) (q (q (w 0x4c42d385ab00e6 0x23d4498865d026e 0x222435147978032 0xe743b8829f0ae2) (w 0x137c3ac82b90c7a 0x1e5c3a387430f22 0x23d449888c711be 0x47c09b80730cba)) (w 0x17ec36b8c290262 0x65d8032 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(2,548888),(3,70126220951341722898841734),(4,1777731),(6,98416290398261),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,16979255381),(13,7674633752568625463432),(18,4169432591649823129647),(22,8412530502476195242009),(23,1135026966690889852),(27,477416199010238508),(28,98967322140813),(30,12148129964),(32,4612122914324849532953),(38,15503630505),(41,1044962120431984809),(42,42540427886729737816058039141725839380),(47,891808944829300871),(51,3837283095438648549383),(55,123615875086315979421130761),(65,9335092956520913248404),(72,70125113957524673419051143),(85,981897982156013608),(88,126457259827272),(93,101159096721428),(94,1216024130420334598),(98,8523413693230765957263),(99,1040455223679312073),(102,563007134804615245),(103,10805444672),(104,59848063728020279710761032),(105,127005942423699),(108,574469467639149535461542445143),(109,139101106528320),(110,34155954870293305093595161),(118,2028404388097574235847704354897926),(120,8412526037910505988148),(123,9224471039423030984891),(124,454899300049461268),(133,9335079442970500661396),(145,981897982156111924),(146,4353900032388126400519),(148,743153319124181090),(150,562985691106394132),(156,9224218811452934684826),(165,574473396463276071850569334837),(166,810746348211044404),(167,10805051408),(171,95669055611027),(172,4169450606598088564753),(177,141302344679536),(179,1458215),(180,55617266090229096470249509),(189,98964368785460),(199,17181687992),(201,32038895677780574549164076),(202,8301940157860208124039),(223,15089819494550180372486),(224,15089819494548301324294),(225,468426593351049284),(226,69823436013043914066395305),(233,2028451431934945519040782168899590),(235,10773132750418941878276),(236,10773348923201055662084),(237,10773348927599370608644),(241,108307600023577),(249,122057469034656),(250,4353900032388126728239),(255,810731503327289365),(256,1859750),(257,262470492369517729969126883367),(259,3837341644433029382212),(270,106115557163177),(272,604186074244249544311061151885),(277,279807395833728110513388732462),(280,1035941177416278159),(281,1135044560084984000),(283,9298190447976543060101),(284,8486502186286791057568),(285,563003285439946777),(286,122056999116935),(287,68726725238869),(294,1013420429225042073),(295,633901772789241148365995319316),(296,139104597278913),(297,125906699329705),(299,1010191112170163812991410651168),(300,15436906601),(301,684615317376630808),(304,563017030140862524),(306,68723436593188),(307,3726625148993387438100),(308,12483674284),(319,815244452360446056),(323,1153058958997184686),(325,1067474069577007252),(332,623991905946860888497117528197),(334,815235105438089240),(336,106115221495968),(337,123708548587613),(342,14698602694),(345,2028451431934945550567628827934726),(346,16778125407),(349,4169459613796873543697),(350,1076486769678221466),(353,9335097462319832473769),(359,2662693),(367,515041091128496350622567727240),(369,279808000370424893023302664236),(370,105564995911824),(371,105561505751093),(375,8818052631170562662417),(376,15101075625),(378,508942496047636512),(379,139101174464681),(382,126455917649972),(384,137453853335712),(385,10810242428942808555524),(393,309522188201296226113074610220),(394,801731450360954921),(396,436899746289295377),(398,1507509),(411,123708011643049),(412,1153060609606852813),(417,563000534983155748),(419,1153060608197492910),(421,468430992873914404),(422,53332421550148),(423,9298023808193998979227),(434,2150185501824687082370019671310342),(436,727944410248868925175312482327),(437,12953559214),(438,1139548160047939758),(441,16980091054),(442,7231862348606625349765),(446,76472122161011960788975761),(452,9003051565391419875492),(453,563009333223759925),(454,73753035317191153793925269),(455,123709890871443),(457,972878685320454291),(459,1139514621653680180),(465,436884902143926289),(466,55531042054164),(469,604186074354943536044875022504),(475,4612122903329531928601),(477,1010193228048634083570570797104),(478,153825576576400220382518374987587110961168),(479,108311694327940),(480,109411205955716),(481,116008275722372),(482,124804368744580),(491,802222928373695967318749257732),(492,11953940561512800755716),(493,11953940565911115702276),(495,7969916788280344584325),(498,454910296507981849),(499,112163609419908),(500,553978492321488944),(501,2007224),(508,137453853335727),(511,12027664488512367419398),(512,623995532835148849703221264516),(513,12027736550504854511622),(520,999917878962151559),(522,963883583378350214),(523,1035941177416278150),(524,213861857525859),(525,1035945575865442438),(530,1139548160047939757),(536,114912321380484),(538,119860593524820),(539,4401815258965170228012717729169424),(541,3726625152843020312601),(542,12550668430),(545,1139537714419056847),(546,1062975419631083653),(547,67623992074276),(552,563005484866117705),(554,604184865318429917036764512392),(555,37782953708079374922121269),(556,1728678),(557,46731727372293),(558,8301940149613870915732),(559,7181500496),(560,15053020595190753755202),(562,112709740839044),(564,119989023840511190087385094),(565,113809252466820),(567,1153045214564942032),(568,120406322233476),(569,277331515939669825596911108140),(570,12953395335),(578,1207024626471903236),(596,11678351515),(598,2535563671855448907461402672087084),(605,17181941967),(612,436900846203306001),(622,8043748802220925706372),(623,14905446628856040955950),(636,486445391383175204),(637,119861130453138),(650,1126030763290714311),(664,105565263495192),(666,454917993894551572),(668,508960090381033489),(674,3837251556495415623687),(684,508942496047505425),(698,140752589652184),(699,32040039506532928642973762),(718,1071983718196207782),(719,4169459613798484017169),(720,1044962119492403366),(722,8264952076524132671509),(744,16913375373),(747,9335043388883304874129),(748,5132068673496403010081378203238545),(749,604186074354943536045479067816),(757,140752387932320),(758,125906229469332),(761,1062977070777794724),(764,722987208486467894123423760388),(766,1044928033289609351),(785,604186074354943536044875063464),(808,4169450606599229415441),(813,17614319690372888063741565640026431525),(814,42041521078739788342979699979908751380),(815,137454390329504),(816,3837386664484639416356),(823,4612154448320548937801),(824,990879888884990013),(825,13429734148748914294828),(826,4353927054535982366771),(827,13429788191944442740780),(832,9445602263833949503633),(833,138554371571884),(838,1648379043718479918),(839,1648378493358686254),(843,131407076245678),(850,34156139369251540314693640),(851,4169450593402808041519),(876,123616465476724470424158212),(880,144128933447737351),(886,436871705521192977),(888,2292174759936801965527034092388358),(893,16040525999),(895,905332387893878919),(898,382835107800752147),(902,77682819007702244307738709),(904,127007083077767),(905,30225949719762040749342724),(907,9334917245757640941593),(908,1153060608667254972),(910,382838957635182617),(921,1126003272882438316),(923,1751936540138848260),(924,14899478675),(925,1769950938648330244),(926,1787965337157812228),(927,3726571104149598183449),(928,1751958533056086060),(929,1823994134176776196),(930,851279296895164548),(931,1842008532686258180),(932,1126034062429536443),(933,9003056068993060020293),(935,905324690909896837),(936,3318025),(937,3350793),(939,16980385973),(940,16979460183),(943,1026943871617933408),(944,15302197353),(945,13423149161),(946,70124818818631641123307656),(947,139103724642493),(948,125359358812256),(949,8560329705972452130985),(950,1359923),(951,1044962122311188615),(953,1026913084218613784),(955,92369178140696),(956,98967321649204),(957,126455112343654),(959,3219749),(960,3252517),(961,7516618776),(963,3350821),(964,9003051565391755419781),(966,131407076245681),(967,9445872482558625349648),(969,3350823),(970,1769972931565568044),(972,1783483730447679532),(973,76473561146694288360972489),(974,1819512527466643500),(975,1842030525603495980),(976,382828510462550021),(979,7637857358011517993096),(980,4169450606598088564777),(981,140754468790461),(982,1040453574210543748),(983,15503655084),(984,14352044320389790793794),(985,14499618272979467206722),(986,140754468782254),(988,2150098845719558045365482201071620),(989,184665178586136583),(991,2150158270771006118239079124811820),(992,3350845),(993,468400752277233669),(994,15503605935),(995,122105677222655503727239217),(996,127558852845743),(997,1139536613565079697),(998,270245118056177705),(999,62129588150313),(1001,8117414157133347430533),(1002,12685058222),(1003,16779059393),(1004,3318085),(1005,3800484189480675614761),(1006,1918569482702643314692),(1008,3252551),(1009,30830486416546749686530052),(1010,3689691127350883926025),(1012,11544109209),(1013,5704802357),(1014,14610298737421724516418),(1015,56631627399206),(1016,60480052568102),(1017,262473514794756239832910438404),(1018,12433582936723997425730),(1019,139101174235289),(1021,68725651284027),(1022,328798508603834385),(1024,122057334718609),(1025,1013429776953188485),(1027,9445872513900344877244),(1028,1040445326866563217),(1029,33551602663459632861003820),(1030,123615321566895229081010180),(1032,125354526973976),(1033,14899962016),(1034,127006076715180),(1035,56631627014151),(1036,9335097463419545764021),(1037,16778911919),(1038,3187055),(1039,7969714099905478402181),(1040,756685010740740136),(1041,11275165801),(1042,508963938873499696),(1043,76171329691790631067287748),(1044,3285357),(1045,1035951070872674400),(1047,1035920283473354776),(1049,80273342496852),(1052,864771401797632064),(1053,1134987379439861884),(1054,80273342496880),(1055,963850593599782998),(1056,1035908187637710950),(1057,684627416702812184),(1059,11275149415),(1063,1040449722765156487),(1064,15101165767),(1065,9445872500154771898528),(1069,1859768),(1072,2056358),(1075,1013420428889301125),(1080,1008886589873487968),(1088,508942496181723153),(1091,1044962119156859049),(1092,15053034108739421585474),(1093,1044962119492403369),(1094,84122639843412),(1095,810728206269186100),(1096,1040457422434017449),(1097,59380540940324),(1098,68726255427661),(1099,307042076661112988414421516332),(1100,56630687875094),(1101,15101075609),(1102,563012082607079492),(1103,5839044630),(1104,139100905971886),(1108,508946894631018513),(1116,15503605895),(1121,309519165997544756919897989124),(1129,2072801),(1133,15503605929),(1141,9445602261634590703761),(1145,3984965149811403989012),(1147,3837377668281373466665),(1149,2150098844208105591415719610859524),(1151,106115355779217),(1153,123710025072775),(1155,972883633122779284),(1156,17181712550),(1162,125356406022196),(1166,15302459497),(1184,633893310382813301942974087313),(1190,25994340330651076257693700),(1205,5922721126019523290836145675747332),(1208,56631157776457),(1209,56631359103055),(1211,69823140833611887920095368),(1212,8302025743848535761056),(1213,15089914069593136472110),(1214,3837377666631099293704),(1215,891803995953307783),(1216,972895731106570438),(1217,382835107532316694),(1219,1071984270166614182),(1220,140753462083795),(1222,846776246486589580),(1223,123709488226505),(1226,972883634733392008),(1227,4353927054535982620742),(1228,1139544860908855484),(1229,15973728443),(1230,869298094659272849),(1231,1139544861244620988),(1233,139102986444981),(1234,8302034753247350628512),(1236,123709823844545),(1237,508967237945262128),(1238,977365238222078024),(1239,7933005266489204342919),(1242,101715093749800),(1243,101709120864280),(1244,1044962122311188649),(1245,88859885123832280323784710),(1246,1040449725517078681),(1247,123709555400914),(1250,999917878962102407),(1251,118761685852295),(1252,70125630574459423940616337),(1253,123709488177287),(1258,42041906573270440252408935167459459104),(1260,262470492037476332793191841836),(1261,968384434159108228),(1264,1507475),(1265,138553766936681),(1267,14497276114),(1268,118757524668552),(1269,101715093651496),(1273,6641553030194527731764),(1275,1153060607593250925),(1277,727944410248868925175312482310),(1278,123709555400902),(1279,14161477798),(1284,2271892347914856037619194541916176),(1285,139104194666718),(1286,900803498021822473),(1288,563003286044188704),(1290,76171071437359852419358856),(1291,1013429776952729733),(1292,1139544861982597308),(1293,936845489248239752),(1294,16980336855),(1296,9335151503865355395219),(1303,1918569481602930360324),(1305,9335151503865624019122),(1306,7969898764533436194951),(1308,8412616123095850721344),(1309,508960090381426720),(1310,16845750444),(1311,562985691106377760),(1312,563017031214440493),(1313,1040433780048076967),(1315,55531511914569),(1316,114905475416096),(1317,14899699872),(1318,8412616116498780954676),(1320,68727664713805),(1321,15301681236),(1322,1098981675520925860),(1323,1035949972032651424),(1326,4169401049959085973529),(1327,990895284665188492),(1328,127008962560169),(1329,123314344747336099095494722),(1330,563000535318700052),(1331,4612100396326712680473),(1332,475423382946137693177195593753),(1335,4612172464368527114300),(1336,8302025743298780012704),(1337,16912310364),(1339,4169419070955336572998),(1340,14765744338),(1341,73753035317191154129543332),(1342,4169419059958408093734),(1343,7379454324941129851014),(1344,382835108740366361),(1346,756683907134595081),(1348,13221142548),(1349,53332018831428),(1350,126458938146984),(1351,16779165915),(1352,1949915),(1353,10773389486384832880644),(1354,869298094524989585),(1355,4949482415780776796520441406890021),(1356,68726725025851),(1359,238708374114467845),(1360,3726571094801937383449),(1361,549504032302342163),(1363,7674638263316085088398),(1365,1040437078246555688),(1366,554659404659050863697914347656),(1367,88517196365904),(1368,9999974485),(1369,563017031214735452),(1370,563017031214342189),(1371,113260906021007),(1373,292766963879641105),(1375,4169292949822187552793),(1376,3837251556495415623705),(1379,1044962122512515238),(1380,8117414164280642797713),(1382,77380070868299394774728848),(1384,1013430327178879174),(1385,118761685827731),(1386,137454054727873),(1387,4612235519711112863829),(1389,17181917409),(1391,8412616123095850680340),(1395,7969898764533436194949),(1396,563017031214735420),(1397,1071983720075149383),(1399,972878685320454277),(1401,4169432575156343152648),(1402,126457260343401),(1403,9445863475360981967008),(1404,1071953480082833553),(1406,7969930299079226622021),(1407,1126026915335430311),(1408,1013416031648415904),(1411,1044962122310688903),(1412,6308945942),(1413,71939683467732264783511718),(1414,73753035317191151377784965),(1416,3837283095438514528273),(1417,508966136420106257),(1418,17181876462),(1419,15301681193),(1420,127005942497415),(1422,7674750854956036792455),(1424,1153060605177249967),(1425,4353927054535982620710),(1426,70126220906302428157116551),(1427,16779034735),(1428,79169199677481),(1429,122058140147872),(1431,1153060606586691772),(1432,5111739213405475959457847972274201),(1433,4353940564784773193801),(1435,79170474745897),(1437,37782916774043436552929324),(1440,105556404936721),(1441,864770297587703849),(1445,9261364533069014925476),(1446,140752387948716),(1447,9298185943824139460677),(1449,1581237),(1450,1482905),(1452,4169432557562009690129),(1454,4169401060404647960601),(1455,14315051745353585434628),(1458,4612172464368527310884),(1459,4169432588350818648072),(1460,508960089911697440),(1463,17181941982),(1465,123314603042287727034376258),(1466,37480611392548597437677612),(1468,7674638256168252833801),(1469,62129588469808),(1471,815233455163998292),(1472,4169459613798752714829),(1473,3173137230899041058820),(1474,14429888659),(1475,124804368728071),(1476,8389484636),(1478,531472589483352083),(1481,68725651497020),(1483,122056529289351),(1487,16778977391),(1488,16980304065),(1491,14905446628855839596585),(1492,743153319124181060),(1493,118761685901510),(1496,972895731106570441),(1497,122060287959219),(1498,34155991781788153232621605),(1501,7674750854956036792453),(1503,16980361409),(1504,14831755284),(1505,1067415241476603984),(1508,463918595274121235),(1509,1139544861311647922),(1510,62129588469840),(1513,563003285440167968),(1514,16912310332),(1518,1098981675319459988),(1519,37783101295547713162223652),(1520,7564070390513779482757),(1521,134702322122836),(1523,14610330271413866733609),(1524,981902380337037398),(1525,3837377657284981891077),(1529,16980386003),(1530,16980492510),(1531,4169432570756484874248),(1532,292763115857453076),(1535,35667149065323536439697440),(1536,906206264896267624863316426798),(1538,486445941273698372),(1539,1013431426019229760),(1540,119688268305299409180672066),(1542,168797668150216573936684183442075429158916),(1543,1482918),(1544,123706333429800),(1547,3837283095438648746009),(1548,1071983720276877513),(1553,3837359659931050491912),(1554,108312969494662),(1555,1004422578034016342),(1556,328785314934104084),(1557,1135044560085041344),(1558,54429382639636),(1560,58830852235332),(1561,15973769438),(1562,122060287959111),(1565,4612194982366664065072),(1566,137453853335751),(1567,1008921229187940551),(1568,122060220809287),(1569,8560329703775375245478),(1570,68725986992196),(1572,8560262140434175893637),(1574,68726725247067),(1575,1040453574210543817),(1577,8560262142083443769477),(1578,70126110225837986101665990),(1581,8117490733720645304465),(1582,15053002578593220976646),(1583,3837359659931050475552),(1584,292185285143143903719556767776),(1585,15435898953),(1586,12027664488512367419431),(1587,13466573575556983988228),(1589,98414478934114),(1590,12953370777),(1593,563017030878896181),(1596,1035950524204638342),(1597,60754721230774898969837608),(1598,891803995416363143),(1600,4612194982366663966780),(1601,3837377677628094857224),(1602,123709488251033),(1603,119989724978908981572468742),(1604,37783101295547711215902773),(1606,131404995559591),(1607,16980492481),(1608,508960090515644448),(1609,972895730301075622),(1610,4169450606599229276177),(1611,7785431306752970793092),(1612,508960090381090833),(1613,927847636379238543),(1614,122060489285830),(1615,14899421326),(1617,121506840191070),(1619,121502813560905),(1620,37886811428492233440982372511692529737),(1622,756688860038086696),(1623,815243901531111464),(1624,436884902143983641),(1625,1507367),(1626,50583239565337),(1627,19608263106005427629073704767505768452),(1628,10810269458237556883522),(1631,14899749006),(1632,4169432575156343218193),(1633,1035925232349929606),(1636,508966138433806372),(1637,4612194978516762697760),(1638,563000535318634528),(1639,52232909922324),(1640,68725584339012),(1641,67707741933633084106899601),(1642,46733808017433),(1644,4612194980714980483113),(1645,68726724984891),(1646,140752387956896),(1647,8560068465856640852101),(1648,1013431976379072665),(1649,73752924623204367514050724),(1650,73752924623204365970473093),(1653,1044962122311262409),(1654,563000534513369133),(1655,16040902799),(1659,140753462108367),(1661,328801260268757000),(1662,1648378493358686247),(1663,16980386014),(1667,1728696),(1668,17181819105),(1670,139104597319868),(1675,108099036849946628),(1676,8818075149170713051206),(1677,1153045214162190481),(1678,9445746397716005191833),(1679,1153045214564942040),(1680,81917643235378),(1681,508960090515251217),(1682,16980386007),(1685,123709488152729),(1687,138003609223383),(1688,17181941871),(1689,68010268698602297154412704),(1690,1044962120431952038),(1693,184665178586120209),(1694,137454457438383),(1696,1482921),(1697,8523413684433733386406),(1699,17181581519),(1700,1139544861982818492),(1701,1013431976714764496),(1702,1013431976446263501),(1703,138554371571901),(1704,122060489294039),(1705,4169459613797343305769),(1706,562985691106394148),(1707,31435797993689342836023328),(1708,9445746396616225054880),(1709,9003029036946714640556),(1710,14698610903),(1711,752158315597078536),(1712,508960088569397265),(1715,15503532185),(1717,123709555400851),(1721,15503655081),(1723,626473226744648405331644784657),(1725,138003609215174),(1726,130856783634630),(1727,68725986992148),(1729,123709488251078),(1733,12953395366),(1734,508963937866604583),(1736,574474002033391393987513073798),(1737,73753035317191154398240964),(1738,127006143873193),(1739,127006546477225),(1741,15906668685),(1748,436884902009765913),(1749,4612122914324513988628),(1751,563017029805154349),(1752,999917878961578119),(1759,53332622811168),(1760,12876304794493026664514),(1761,7896107245602079424593),(1762,130857387729065),(1763,3837251556495415607321),(1764,178283314408939000453610389508),(1765,2028404386586195586886435954900998),(1767,32038674249289998237229062),(1768,4169459613798484222000),(1769,1008926177124515936),(1771,1139532215585275928),(1774,122060287959187),(1777,12953469081),(1778,14161551513),(1781,8560329705974398263431),(1783,119687567288493311217205314),(1784,1071983720074371111),(1786,3837283095438514528281),(1787,1071983720075411495),(1789,7969889740290744451206),(1790,68010268698602296885641361),(1793,999917878961963174),(1794,3837377660034230853640),(1796,382835107062530056),(1803,112163609419925),(1805,1010196855158174857030877593632),(1806,3837386685927331012676),(1807,15089828501747556081668),(1808,3837138962656239230993),(1809,68726724976693),(1810,864788446912544809),(1811,4612194981816908292169),(1812,508942496182009901),(1813,999912378182402192),(1814,68725584339004),(1816,6161744005855139651654),(1817,131407143297202),(1820,16980492513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2060365 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cbc32e80191159 0x1cbc38b465d80aa 0x21d202ac65d00aa 0x844134465d8032) (w 0x15602a865c8e2f 0x197600c88d31255 0x1dc61cd87c70739 0x23ca02ac0550cb9)) (q (w 0x30c0c046378c6e 0x38122c3c5870f23 0x19e4158892d0ec2 0x1c6645687190766) (w 0x21523cbc20d1b21 0x91452982d91aee 0xc343b581c70586 0xc9c17486c905f2))) (q (q (w 0x184371820d126a 0x64495818b026e 0x36c02a8019118e 0x1fe635f83268f8f) (w 0x1f1e02a820d0f8e 0xf161e283c11371 0x37ba3e3c8d30f8d 0x1d439e84290796)) (q (w 0x4dc08f81210a12 0x62c2698c910262 0x24ac4968935122e 0x234c00c88f51262) (w 0x187402a86450c8e 0xbda06dc0db0f8e 0x15406d82f78ece 0x36e01085e480ab)))) (q (q (q (w 0xc2a1e5c2f9064d 0x15443a450985d6 0x9b41cf40558032 0x5fa2f2c35b061e) (w 0x134c3d444a98952 0x1ffe0c5839a8f8f 0x20ca3f1c04b0fc5 0x5bc0b980ad02a2)) (q (w 0x1eee09087ba906b 0x21be0e786391375 0x1ee2479c4eb0869 0x8a41118069052e) (w 0xb4c57c47b9860e 0x6642eb86930412 0x14442b887e28413 0x2f42d447e38a1e))) (q (q (w 0xb2426c8d6101aa 0x1cac1778854817b 0x32442a4856d0412 0xbdc46f818b16ba) (w 0x300206ac63b0dc6 0x21bc1ed84810d4a 0x1cec3e8878b1062 0x37d41f783f50e6e)) (q (w 0x354456807f14ba 0x23d42fd84d30c76 0x222435340d58032 0x1d0c3a384df0ae2) (w 0x3584031839f0b52 0x62c16484d90a72 0x101c27184be80c7 0x10d42b686910186))))) (q (q (q (q (w 0x12c1be85610a1a 0x21546e481990412 0x24c447a813500c6 0x62c10b8019122e) (w 0xf0466f885480c7 0x26e43b580bd081a 0x1b2417c82fb0eb6 0x48409583270e76)) (q (w 0x191c46f818b00c6 0x40c07d82f7041a 0x6448b88f501fa 0xe743dc839e80c7) (w 0x3f4081818b058a 0x15a438c40bd8c7a 0x165c3c7843500f2 0x2efc397819b0b1e))) (q (q (w 0x22b405e88df0ece 0x40c07d80d500c6 0x6449888f501fa 0x197402a8019126a) (w 0x19a02ac019118e 0x432031c19109ae 0x19e00287370eba 0x143a05ec1990bad)) (q (w 0x15443a40d59a2e 0xb2442440558032 0xccc069410d858a 0x826198814881a7) (w 0x52177c0bf01c1 0x2c217bc4870966 0x13842e040b198c6 0x12fe322876a86fb)))) (q (q (q (w 0x110a286c3531a41 0x8643f844438b0a 0xe141cb421989f2 0x6dc19883b4872f) (w 0x175e14f803689f3 0x6645dd8b1d1041 0x1a9e6e0855a8cbb 0x1de03b83d116cd)) (q (w 0x387a1e8c2111a69 0x1f3c4b2471980e6 0x1d7659386a28eb7 0x19323c7c72f11d1) (w 0x71c2fb85f30ba6 0x1aac11483c70cc6 0x1074163807d1622 0x13a427180aa8f73))) (q (q (w 0x2a605481728f9f 0x1fc608180fd0e8d 0x7dc2ff8c6b064d 0x21be5e185ee8bff) (w 0x36e54f81d501b5 0x179a0eacbbf11d1 0x17ba00fc01f0042 0x220a47ec48b090e)) (q (w 0x239a480c87d0c4a 0x2392482c8ed0c4a 0x7d2485c8ed0c5e 0x6cc6fe490d8d6a) (w 0x4841fe88989223 0x3b617580ec87fb 0x105244cc2dd1529 0x248e309861500ba)))))) (q (q (q (q (q (w 0x222a2edc70f0bb5 0x177c114488b8666 0x134c1628b670f52 0x254e25b86969267) (w 0x218428f82ab0c22 0x255e39387290d86 0x15aa4afc3cd1889 0x12242da89678a82)) (q (w 0x25be074817302d6 0x25d62c085210a2d 0x18bc490889112a9 0x208e4b288230c76) (w 0x252a029c0531b2d 0x11244688521005a 0x30c42f183c7039e 0x24fc32b86530baa))) (q (q (w 0x2b543618974930b 0x29cc2a9893092eb 0x328c4cc498b92d2 0x1d9c367856d0766) (w 0x252c4c5878f03aa 0x21fc4c2895512ea 0x22dc163885f1392 0xac41c8840900a6)) (q (w 0x208c22f84c116f6 0x2f52029c93f12ca 0x6f45df83b306a6 0x252c42f85810e62) (w 0x23420eac4d309ae 0x25542f181cf16a6 0x14c3238643116e 0x117c15881d51242)))) (q (q (q (w 0x195c329896516f6 0x14e49f895d1046 0x75613f832b0485 0x23446398cff12d1) (w 0x1964329864503aa 0x23a20eac20d0b02 0x185a121c0530eb6 0x117a13fc4090c8e)) (q (w 0x30a23b3c96509a6 0x7544a5478f8316 0x2f345bd84d30562 0x2594029892111d2) (w 0x208c12188b71122 0x14e49f895d12aa 0x248420485210389 0x117c2608931079a))) (q (q (w 0x71661883c712ba 0x217c20480a312ed 0x130426984d91242 0x7144a5896508be) (w 0x90c45b8c31078e 0x7164ae8053127e 0x714029862f12c9 0x180c2ff860480a7)) (q (w 0x195432c89650c4a 0x14e02986d50cae 0x31ca0e2c52f0a39 0x302403341d58cc6) (w 0x3742033c0050e7a 0x120433942438c7e 0x12060c685a888bf 0x17fe33286330d45))))) (q (q (q (q (w 0x151a32bc55d1a3d 0x3104216482397e6 0x15740aa882290bf 0x1d44a646e58dca) (w 0x4c409b830b008e 0x224652685029047 0xc9a159c2ed0565 0x64464405d80ba)) (q (w 0x15ec393494b918e 0xdf62bf837c929b 0xeaa4aac3cd1809 0x2c2a142c5f1050a) (w 0x186a1d5c3ed0d0a 0x22aa38bc5d30e2e 0x257609b8a85141a 0x25de5f480190869))) (q (q (w 0x261628b86c70c35 0x262e2578015082d 0x264637486e30ad5 0x184a313c6271c39) (w 0x372a4c9c691081e 0x4c24ccc66d0cca 0x1e6200ec135003a 0xc824d0cccd0ff6)) (q (w 0x9124d3c327045e 0x26c60f385f5006a 0x26ce42580a11189 0x181a3e6c3610f99) (w 0x205c09a80490096 0x1c0418986f89373 0x1d8c1ee87608627 0x237c00088e09377)))) (q (q (q (w 0x1ee626b87b89383 0x19da372c57d0dc9 0x2e024e1c79f105a 0xd450a49c989a2) (w 0x1acc0ea85f2939b 0xd74187830b038e 0x273e00c892a83ab 0x231445180f11be9)) (q (w 0x48a078c8c7149a 0xe624e8c5910b16 0x148c2e449d386ba 0x27762758d4c93af) (w 0x20ca103c47f040d 0xb142ff49df8002 0x27b633c85f693cb 0x35f24f7c5651a65))) (q (q (w 0x60425ec4b9097a 0x11a6080846893e3 0x105a2c9c59313e1 0x16044eb49f1895e) (w 0x18ec4ef49d78e62 0x27e6083826693eb 0x2500c3c909fd 0x31943014a038c76)) (q (w 0x15346264a058c0a 0x1acc37a830a940f 0x124c24380e88deb 0xf34537448787ce) (w 0x61c69d4a0d8cca 0x284e21885f6941f 0xf0450ac5950a3d 0x152437e4a1f8786))))))) (q (q (q (q (q (q (w 0x28062ab8a009447 0x289607f81050e85 0x168a513c0c106d5 0x18f44ef4a298aa6) (w 0x11942358a1f17d2 0x199431b49df88e2 0x431280d08c6f 0x20cc4ef88210782)) (q (w 0x11942388a1f17d2 0xc1c53740d188d6 0x20ce1e683a50bce 0x287c5f489f501a1) (w 0x346238846b08ca 0x195a235c1bb1349 0x13a422644718e5a 0x11246c98826889b))) (q (q (w 0x24c043883e8caf 0x24e07e873a810f 0x86c3d4868d1645 0x20dc3be80cd03ae) (w 0x1e7c3a089d90de6 0xd14001800b16ea 0x173c0fa8c608017 0xd1604582ee8437)) (q (w 0x2762346c18d1575 0x15542d546f38436 0x269616a836a906f 0x2ba24efc2c513a5) (w 0xbe413449f58d66 0x5d40744a2b8642 0x9c41cf417581c6 0x36543b2427184f2)))) (q (q (q (w 0x371a3b2c32f041a 0x65c39c4a2d8c82 0x5b41a781729463 0x1fb40338b9282db) (w 0xd3e39e84c5099e 0xc3a267c5791aa1 0x2842137c26f04da 0x101400845798ada)) (q (w 0x288452144dd89ba 0x37ac161827f111e 0xbf436785d30f12 0x9fe30e89150ef2) (w 0x14ec25884890245 0x13ac27281228587 0x28de3658c849443 0x1c92521c1150285))) (q (q (w 0x7043fe4a45959a 0x29662698d52949f 0x29dc5b3806d0805 0x223a52dc4d30c7e) (w 0x12444e64a6b98a6 0x27360f385f10bea 0xf0a536c553118d 0x1e341d74a739b62)) (q (w 0x131c2bb43af8e4a 0x2314526873e8f1b 0x29d646683ed0812 0x2a0e31f82bf0d55) (w 0x26961da89a50761 0xe4446589f313ad 0x2a6e4e88518950f 0x2a7603a806b0e79))))) (q (q (q (q (w 0x2a7e462863b11a9 0x2324552c001118d 0x2fd255cc5231553 0x22fa55dc4b30586) (w 0x15840914abd9742 0x5f255dcabb0912 0x15245244ac38336 0x289c0bf4a499196)) (q (w 0x22fc16e832f075a 0x21ac0c4884b0316 0x15ac2a08a49030a 0x232c55d82c30912) (w 0x149428c4a278ef2 0x2b1653087789493 0x222c1e28cdf09e5 0x10343bc820d01a6))) (q (q (w 0x13bc48a861d158a 0x1f72069c2fd0912 0x289a1e2c029009e 0x12242b5846d01a6) (w 0x157c09140d39576 0x34c24487dd89c2 0x31c09140d3953e 0x14f428f488b89c2)) (q (w 0x2aec2b582c30812 0x231c00088c91116 0x15aa513c48901a6 0x1224236c4ef08da) (w 0x1c8a277ca271576 0x1b0c27a81230966 0x13bc2dc85b50a32 0x34c55484890586)))) (q (q (q (w 0x14f42928a9a89df 0x149428e848909ba 0xaf4395453d8586 0x48c29f8541057b) (w 0x14e40c2884b09c6 0xb0c2a484c10b56 0x235429e886b0912 0x1f74465453d89de)) (q (w 0x260229ec4890a7a 0x262c259853f9312 0xb0c2dc855f0246 0x11b4277853d0912) (w 0xb0e55d853d0912 0x14f416185b508d9 0x34c5548abb0912 0x12cc257853e81a7))) (q (q (w 0x9fe13f894a8587 0x252a236c5cd0e19 0x252a257c8bf1742 0x1cbc25d44ef8a3a) (w 0x14f615681228977 0x174c32186910f36 0x252c36784091832 0x150629e894a8a7f)) (q (w 0xf0a2b5c6cb0a3d 0x82c07185f50076 0xcf4117822d046a 0x13dc5fa8cef0642) (w 0x1b8c367856b0d9a 0x18241f6854109c6 0x35dc425839103ee 0x149429088cb0dc6)))))) (q (q (q (q (q (w 0x1b5446a84af04fe 0x1e6c4e8853f119e 0x147a116c94b0d9e 0x1e6c4e8822f88b2) (w 0x8d6116894b0d9e 0xb141e089b11145 0x151c35180f50562 0x17bc366846d0cc6)) (q (w 0x144c26e86030e4e 0x8d41f6840b0866 0x1b3c3cd89d1045a 0x2354257827f118e) (w 0x233c36a86e31296 0xfb450a40f58a7e 0x252c36385cd0c06 0x14fc46786d504fe))) (q (q (w 0x270c0e38660845b 0xd0433182710bee 0xb1417a86a3073a 0x3d432484411146) (w 0x234429f88cf045a 0x9fc5b486cf0baa 0x12bc292886b0316 0x148446588c711aa)) (q (w 0x1caa07ac6ef1296 0x35dc42587cb13a2 0x232c07a86850dc6 0x1b3c13f894b0a42) (w 0x48a07ac8d5095e 0x35dc42585610f96 0x235425786e30d9e 0x3d44a58bb104fe)))) (q (q (q (w 0x8d63e5884a845b 0x1374225809714e5 0x13fc1e3823513a2 0x34c2b0822d09ee) (w 0x231c07a894b0a92 0x1b8c3678d771096 0x8b613f88d5095e 0x8b426e84f514f1)) (q (w 0x3d44e884ef1296 0x35dc42587cb1296 0x235425786e30d9e 0x349446540f584fe) (w 0x346a07ac94b01ea 0x232c290872d09da 0x252c0c581871096 0x19a45cf86a2845b))) (q (q (w 0x10ce4688b74846b 0x1a446a485690245 0x198c28f872b0d7a 0x10cc14f86a30b2a) (w 0xd4c1a08409055a 0x1b8c1cf839d046a 0x252c13f80f5119a 0x86c219446d8dde)) (q (w 0x8d423688cf0daa 0x23341ce839f0682 0x9fc07a86e31296 0x4a412242358dde) (w 0x181c4cb81f70d36 0x102446786d50b9e 0x2a6c28f843907da 0x3d4466827f13a2))))) (q (q (q (q (w 0x228c05182b11296 0x3d6164884b058a 0xdcc059815d0271 0x12f434a80e301ce) (w 0x1b2c27a812309c6 0x1b8c4e880f50e56 0xb1445180a30562 0x38e4a582c91096)) (q (w 0x13a405180b51435 0xb1442588a301c6 0x38e11a82b10592 0x34207ac09b192d) (w 0x271c27b80f51486 0x8b4435852513ce 0x2af44a580e3030a 0x2a2a071c8d51296))) (q (q (w 0x66440040f58792 0x174c3228dea8253 0x172406985c48273 0x212c2ca8b9681a7) (w 0x2352116c1850312 0x231c46285531476 0x8d65d088d7138a 0x212a13fc059197d)) (q (w 0x2f4c46a84d90dfe 0x235c2cc852f0816 0x8b4093827f1742 0x8b61168235118e) (w 0x1604069c73101a5 0x105c25c8cbe846b 0x9fe6c58475041a 0xb5447f836b14bd)))) (q (q (q (w 0x10ce374872685ab 0xaea236c1b30b85 0x124c1f344af8c62 0x40c049403b8076) (w 0x1cac362831e8127 0x290435987cc897b 0x144e274834489df 0x10f60cc843d11fd)) (q (w 0x186430d85d30c9d 0x1a741f6822703ee 0x85c20e8df50856 0x324229fc07f0c7e) (w 0x15b42c4892b0316 0xac41b583b28a83 0x16d66488dd1030a 0x1c842da87d71255))) (q (q (w 0x15b434286930e3e 0x15062a088df0c7e 0x32dc3f6802b190d 0x150464789370a9a) (w 0x3741f783f5125e 0x11fc2ca89290dae 0x134c52e8b670b46 0x23d449885891256)) (q (w 0x24d403f863f0ada 0x89c3428df68a83 0x126a2dac2c51aa6 0x1ee444142218442) (w 0xc9a2dcc8690c82 0x147436583ed1c62 0x12d461e46078a32 0x10343b74415882a)))))))) (q (q (q (q (q (q (q (w 0x17c42488682896b 0xc741b883110bea 0x97c36985d301ee 0xbcc6ad84f70d86) (w 0x97c13186d30ba6 0x33ac374801681ef 0xc6c079838d0d9a 0x17d42f884910512)) (q (w 0x174c108826903d6 0x303c07b86d305e6 0x17c4144831a81e7 0xf9a07bc6d303d6) (w 0x17c40f78c25096a 0x13ec2338683104e 0xbcc2e98a3d0d9a 0x97e40c80f30da6))) (q (q (w 0xfc1c684b5077d 0x174c0f580f70bea 0x3de07986d305e6 0x97e17987c504be) (w 0x33ea144c0d11079 0x104c3b7431180fe 0x17c41b8868289f7 0xfc61283e30636)) (q (w 0xfe36985d3077e 0xfc2fa81ef143d 0x185c10880f704d2 0x13ec07986d305e6) (w 0x1a0a01fc5d304be 0x4427a86cd0e0e 0x17c41c683e30636 0x3dc1e081ef0bea)))) (q (q (q (w 0x13ec07986d305e6 0xfc20784090ba6 0x183c607403f84be 0x13d451940f3807e) (w 0x441f189ec81ef 0x211212fc6d303de 0xc6a1b8c8730b72 0xe3636981eb0706)) (q (w 0x250a1dfc2f31029 0x338a2dcc8af17ee 0xc6a30cc6d303d6 0x84411281c70faa) (w 0xc9c03f82f303ee 0x220c30e86d305e6 0x249432288bb065a 0xa2231fc03f0c86))) (q (q (w 0x1a0e08d86619172 0x18fe179831d0c7e 0x147c5aa85810a5d 0x18fc34dc4f715a6) (w 0x187449a80011286 0x18fe079803f0c86 0x2afa34ecd830a5d 0x8443ea46ff82ce)) (q (w 0xbcc383c31b064e 0xbcc18a470d8da6 0xefa18ac03f0c3a 0x1c321b7c36f0702) (w 0xc5631f82c5062a 0x3cc01f86430d35 0x1c942c087348d37 0x1bac193860d1336))))) (q (q (q (q (w 0x2d4c01f82f3077e 0xbcc1b7831b03d6 0x432288af0da6 0xc5618a803f0c3a) (w 0x21d46e381c70e0d 0x245c162831d065a 0x1b4c1798315115a 0x191431f86430c3a)) (q (w 0x44c3414315807e 0xc5618a868385e6 0xefc022833f0de1 0x71c0f781eb0512) (w 0xc6c01f861d0bf6 0x23a436982f30d36 0x187446f800111c2 0x190c46e836f00fe))) (q (q (w 0x18fc01f8645114a 0xa2219fc31516a6 0xcfa089c1130236 0x2d4c18a85310d06) (w 0x21d400c8876862b 0x22b400c88ae867f 0x14c616286fe86df 0x246231fc917126a)) (q (w 0x18fc00c89430a62 0xdbc4e082f3067e 0xe0c59786188a63 0x16bc2bf83bf002e) (w 0x1b3428f852f0dce 0x14c407b84f715a6 0x19140798b5316aa 0xc5401f861d0c86)))) (q (q (q (w 0xefe2e982f30da6 0x186638a85b70e35 0x198231fcb291685 0x14c407b859104be) (w 0x190c3228b5316aa 0x1b4c18a803f0c3a 0x3de1df85d305e6 0x3dc28e8d250a5d)) (q (w 0x2d4c18a8b550a62 0x1874321864501e6 0x1864294403f807e 0x182c71c852881e7) (w 0x19e436785d30be2 0xc5637180f281ef 0xc543a28283097d 0x174c209840d01ee))) (q (q (w 0x3de33c86cf007e 0x1c54079871f0a3d 0x350c32183870dc6 0xbe407b86170c36) (w 0x84c2e988b90d96 0x3ce00a86790d9e 0x14b207bc3310759 0xc9436583310d3a)) (q (w 0x27fc6c14315864e 0x14b4297833d077f 0x14c61098324897f 0x238415d8c7d10ad) (w 0x166469589ad1286 0xd3c6a946198002 0x9c08083051332 0xd7428083430e02)))))) (q (q (q (q (q (w 0x154c63e8858860b 0xc1602282bb060a 0x140401481010e25 0x44d68553188a) (w 0x724416845e8053 0x14041a18701037e 0x22ec4a78553188a 0x1141ae8029060a)) (q (w 0x26093800908ee 0x22f44938a5912a1 0x2964465402992da 0x2446a88c51146) (w 0x1d142fb40098052 0x2d44b784870d7a 0x2d042b6884d0a3e 0x134c12185a30562))) (q (q (w 0x237447788e30aa6 0x14a400488a511da 0x4f409f813b0c32 0x175400080530a62) (w 0x12fc30d86850c3a 0x174c30b8643062a 0xfc144821314c2 0xaec4bf88548013)) (q (w 0x2448b893511be 0x5401f8315097e 0x190c30e8a6101e6 0x174c30d86850c2e) (w 0x9a2004c2890426 0x2433e80298796 0x84c2e9861b0d26 0xa2004c289002a)))) (q (q (q (w 0x19141c487c903c2 0x104c206852c81e7 0x5ca09fc2890012 0x17c4142848f0e8a) (w 0xbe4134867d0bde 0xc9c01f85d30d7e 0x1f24298813d0276 0xa2409f80150426)) (q (w 0x1cac2d787248277 0x14a409d860b10c2 0x2420684130426 0x7842fe413b8512) (w 0x4ec09ec6450fd2 0x327a09dc289027e 0x3ec186413f8b12 0x15c19382e913d2))) (q (q (w 0x10343b18aa90426 0x4f401f81c70826 0x17c209dc2890276 0x5433e813b0ff2) (w 0xa42e982890426 0xa614482130f92 0x16cc2d880b501c1 0xec21880e08277)) (q (w 0x1cd433c819f0bee 0x9a415782e50276 0x1cac39286bf05f2 0x174c0f88861064e) (w 0x15c2068015007e 0x84c636813d00b6 0x4ee014860b0512 0x6fe12e848f06d9))))) (q (q (q (q (w 0x17dc3a285690e35 0x4f401f85d3037e 0x1afc00a813b0cfa 0xa241098861064e) (w 0x4ec09f87348277 0x31b402d88610e4a 0xa24014860b0426 0xc9401f833c8053)) (q (w 0x4ee01482890426 0x69406f848d01cd 0x1234110413d91fe 0x4fe24b84990926) (w 0x1a4c39283a7055d 0x188c3058724837f 0xeca142c5d3074e 0x182c2f887450336))) (q (q (w 0xc9414285d30e4a 0xc9c35f803f10c2 0x5ca142c2890426 0x47414283a90742) (w 0x174c01f86bf027e 0xc940df82690cfa 0xc9c17c805b10c2 0x245a08ec2890426)) (q (w 0xdc408388ad0a82 0x1cac3b18aa9061a 0x17bc2fb860b038e 0x19f408e85d3091e) (w 0xbe409e81bf04d2 0xc9c19282e90d7e 0x84c01f813b10c2 0x15c2068413002a)))) (q (q (q (w 0xa6014828900b6 0xbe42f881e10ed5 0x174c07983270922 0x84c01487f90c8a) (w 0xcf2014c289002a 0x16e193832505e6 0x1ac3c28a250749 0x233c2e985b481e7)) (q (w 0x354c07883ed0c02 0x1fc10b841d085a 0x233a08ec2c51582 0x4ee342853f0c02) (w 0x14043cc81f91449 0x1ec446b854f0ff6 0x1df43c287810d9e 0x198c13a8a930bee))) (q (q (w 0x23340e388c111a2 0x1df440e868e827b 0x160c094413f83b6 0x1a8c14d813f04d6) (w 0x2aa446785d3027a 0x23341628dc71582 0xf3c1e483c71906 0x297446584c50856)) (q (w 0x18ec21684d71096 0x160425e413d80fe 0x17cc33186a30d0a 0x232c09e85fb0c9a) (w 0x10ac52e88cd078e 0x85c554841d1906 0x71c56081f700fe 0x4f6162863b1b8e))))))) (q (q (q (q (q (q (w 0x1a8c355841f0275 0x47634c811c8277 0x4746e883bf1195 0x7dc09e83ed0276) (w 0xe44162833d1582 0x21ac10b863b1552 0x1ac468c872a823b 0x1734575413b8db6)) (q (w 0x4fe0a9817e827b 0x11c20a9c8470ef5 0x6ac3e9417f8af6 0x7e6367879a837f) (w 0x275a142c1a70b0d 0x1ba44a642af8376 0xc16290837c85cb 0x822161c5910585))) (q (q (w 0x18d464142098342 0xd3e27288f2862b 0x222a1b8c6531385 0x18e403b437d89ce) (w 0xe2638585da80ef 0xb521d0c62f1419 0x66441a42d58362 0xea631c8932874f)) (q (w 0x25721dfcb891341 0x18844dc43c9824e 0x117e10b87b88863 0x11c60dd85270291) (w 0x121e45e863d12d9 0x26c04783930511 0xcc40dd852708e2 0x11c631289628727)))) (q (q (q (w 0x11fc09987e5113d 0x1fca246c5030a02 0x12345848003094a 0x41c46b4003913e) (w 0xa8c280448d910a 0x1ddc01f8779020e 0xe4c178876102a6 0x18f445242a38002)) (q (w 0x2a240ea439391da 0x1874249c1070923 0xfc3bc44978002 0x6424384970933) (w 0x41c9876102a6 0x1d8424c8152897b 0x187424844998002 0x52c1c544918002))) (q (q (w 0x52e1ae83c709fa 0xe40b6828302e5 0x1744145816c8073 0xa0e21f814282db) (w 0x240c2bd80170511 0xf8414185c319d6 0xe40b685f31376 0x3ec0a584ff0a92)) (q (w 0x126417f81af0922 0xe4c25e87770a4e 0x1d840a984870ba6 0x6415180010c3a) (w 0x25b2145c45d0507 0x964248839388e2 0x113c206890505fa 0x4542818289078e))))) (q (q (q (q (w 0x93414580fb021e 0x6415180010c3a 0x68c14180a50a4e 0x278c01f8392849b) (w 0x74a145c0010032 0x48408f81d38eda 0x298410683ed0a22 0x175414588d7091a)) (q (w 0x221448989e30726 0x1b5c00c841d0002 0x47c55581d28517 0x23a443680030242) (w 0x1404248847f0a9e 0x17543f582170a06 0x10fe17d832683a7 0x174c10684b51086))) (q (q (w 0x74c07d8107046e 0xa2c20e80010c3a 0x641518283049a 0x241424b890083a7) (w 0x934145800103a6 0xa0e9c2a30506 0x11fc2ee82b30242 0x2f54187830b0a06)) (q (w 0xd740838a671c5a 0x1fac0e9890b1022 0xa2c00c841d0002 0xe1518283049a) (w 0xc48a804d04b1 0x44a0e9c0010506 0xcac2f687d50122 0x187417e81e504a6)))) (q (q (q (w 0xbec3c482888123 0x174c25a88db0d7e 0xa0c000861d0122 0xa2001c1d30006) (w 0x29843cb8013001e 0x24623384630ba6 0x74e493863b12d9 0x1d8c48e80910161)) (q (w 0x141c000861d0006 0xf9c3fc88268123 0x174c1068797001e 0x8de008828883cb) (w 0x792126c15502a2 0x1d8c48e80b10122 0x430e80190a0e 0x14cc37e40038006))) (q (q (w 0x6449640918dba 0xc47041e59276 0x2d4289425391be 0x1cc08281328507) (w 0xa2e00c892e80e7 0x24f2151c3710d41 0x170a1b8c0191a4a 0x24ba1f3c4e50afe)) (q (w 0xa2c49e437186e2 0x117608387fc8517 0x119e14b829f0c11 0x14743958c8d064d) (w 0x292429286c30d96 0x65c40944718b2a 0x19c224bc58f0923 0x26c52144998a92)))))) (q (q (q (q (q (w 0x11242478c54897b 0x14463628320897f 0x151a289c9ef09b9 0x313a298c1550abe) (w 0x37bc06c453f8a4a 0x842a8873d124e 0x47c0908061084e 0xf1c09881370a02)) (q (w 0x187448989690a06 0x428381270a56 0x36600189510dae 0x13c24f854b1819) (w 0x36fc2d4850f0b4e 0x254448989690a16 0x1f8a08fc1050006 0x1b6409a889f0846))) (q (q (w 0x95c36b80011c3e 0x3fc08f85710ade 0x244c4b480d9020a 0x36636b800312a2) (w 0x74c24380a30ec9 0x2194000861d0726 0x3640c588ef0312 0xe4a06cc00312a2)) (q (w 0x36444280011ace 0x113208fc001090e 0x55415e412187ba 0x2bdc17041d38dd2) (w 0xed41d8827d148a 0x251408f893684af 0xb862928a34857b 0x30121d8c5231ad5)))) (q (q (q (w 0x155c50444238c42 0x49c29644278a9e 0x1754654444d883a 0x24e40da832906ee) (w 0x3ec2ea8217005a 0x121e47081071192 0x283c09a804f0381 0x127c2308a09030e)) (q (w 0xc4444a84510876 0xe84228c07f079a 0x2324016893f11f2 0x1142287c5d513f2) (w 0x1e64560829b0bfe 0x1cf42878357174e 0xb449f88f9144a 0x25f42ea89f91192))) (q (q (w 0x41407f863900fe 0xc4402885b888a3 0x1fc1e68639042e 0x2512028c3a508a2) (w 0xb449c80510eae 0x1462ea89f91192 0x13044bc4451890e 0x14142a481b50876)) (q (w 0x17540168939079a 0x238422689f91192 0x70462e405180a2 0x1462288050889b) (w 0x4da228cc8d0a29 0x20da243c1310e32 0x15c42b7846116e6 0xad435445059c36))))) (q (q (q (q (w 0x18ac55442b58b46 0x22fc4f980d28a1f 0x6dc3fb40d39196 0x231c1e68df510d6) (w 0x18cc46988cb09a6 0x150646b80e3118a 0xd2c35b800b07d1 0x1b542e7868905c6)) (q (w 0x1d1c3f080ef14b6 0x129c1d284610fda 0x231c1e68a77069a 0x354c03686670cd2) (w 0x134c1d480770f52 0x231431988c111a2 0x235c4a5850701c6 0x3ec1d2400b858a))) (q (q (w 0x235c695894a80db 0x50c07d889080ef 0x1dc1f6831500c2 0x175408e8ab90372) (w 0x235c07188c50c66 0x150445f800b1196 0xf34454400b918e 0x2314005884b118e)) (q (w 0xc42005c8d701c6 0x1ec45af4077878e 0xa7c32d85e28697 0x2ba41cc86b10dba) (w 0xb142ff84a319b6 0x18cc33287a9019a 0x160455c87ac8753 0x154c42588cb037e)))) (q (q (q (w 0x4741a988a90a92 0x2aa41d083cd148e 0x352a0dfc00b0c66 0x232c2c0837d0a42) (w 0xfa655485490aa6 0x1a140308d5f1309 0x13fc1e385ff0896 0x148420482c50c66)) (q (w 0xfa4554858106fa 0x18cc00581bf118a 0x1a142ca87228897 0x1cd455985ff0db6) (w 0x6fc46283e90896 0x1bbc31988c71552 0xb140058391119e 0x112e0c58bd2837f))) (q (q (w 0x15242a98a711195 0x89a2a0c4c1030a 0x15042808cfd025e 0x1aac25187b31062) (w 0x2aa446088d10bfe 0x1994319823f112a 0xfa418945418016 0x23442a082b7057e)) (q (w 0x6fc31988cf0cca 0xaac0ab45418016 0x185c05680b3111e 0x5cc0b780450c26) (w 0x1524425844d0b9a 0x178426280fb06a6 0xe845238cc10e7e 0x193c52680f11122))))))))) (q (q (q (q (q (q (q (q (w 0x23040c28541118a 0x29d40008665042e 0x18cc55485d50016 0x13c2264157919e) (w 0x1fc39f84c5026a 0x231452680f11122 0x410b85d51182 0x1aaa078c1570c66)) (q (w 0xadc3d885ff0946 0x1b7c1b181930f6e 0x2d9455987010396 0x225411f80f107d2) (w 0x199431988c111a2 0x231c00581bf119e 0x18cc55240f190d6 0x22fc2a98a8682af))) (q (q (w 0x55c46488c7037e 0x2bf20b7c00b01e2 0x2a1c26c84ff1366 0x291c46284090a4a) (w 0x6fc45f88cf02de 0x3c40ab88c9118e 0x199431986ab0982 0x2ae411a41578016)) (q (w 0x55c163884b036e 0x6fc45f8aa901e2 0x154c18940f18c66 0x199446880f11196) (w 0xafc15b800b037e 0x15ec51040f182ae 0x55e0db897908d6 0x55a078c0f1118d)))) (q (q (q (w 0x29b446541579572 0x2c319854902ae 0x199410c85fe82af 0xb8c1e988c682df) (w 0x55c55986dd0dbe 0x33240e584231182 0x2c078816f0cca 0x8d402b8c7882af)) (q (w 0x34c224845313e6 0x130426b8ab9118a 0xb1c64a86ab1196 0x108c1e381571096) (w 0x85c2ea83910c96 0x17ec00586650c66 0x8fc46340d381e2 0x5bc066815785c6))) (q (q (w 0xea41ab835f0f52 0x199431988c111a2 0x2c06988bf01e2 0x27643ec83d6819b) (w 0x1812069c4790f3a 0x2aa20c9c68903f6 0x6de39887290b02 0x2b5a0dfc5551675)) (q (w 0x231a0fdc34b0dbe 0x866078800b1c4e 0x199450381fb13b1 0x199446088d1037e) (w 0x6fc0db88ca837f 0x74434286870432 0x33240c9816f0396 0x18cc1c886d50846))))) (q (q (q (q (w 0x2c07885cf0cca 0xd7c06987a882df 0x18cc21183a906ae 0x234434486870cca) (w 0x21ac1628beb1182 0x22fc31980f1019a 0x2c2ff800b02de 0x34e0b788bf058a)) (q (w 0x34c33788c102ad 0x2c33280f10b9e 0x23441d440f18c66 0x5bc45f800b1182) (w 0xd5c07885fe82af 0x34c03f897d02ae 0x21ac0b788bf058a 0x2e319800b019a))) (q (q (w 0x1462066c3ef1845 0x122c2f940d38d7a 0x55e0c58a1081e3 0x147420580a11bf5) (w 0x1184339823e82df 0x190460b4193905a 0x6fe4c38326836f 0x14841be8ad314d5)) (q (w 0x103c2bf8ce08397 0x7ee109888e83a3 0x12d210cc20d087d 0x8d610686470402) (w 0x19943518685037d 0x235422288cd122a 0x27412282b10502 0x86411a888f03be)))) (q (q (q (w 0x38c46b8647041a 0x6fe4438326813b 0x2761068647013a 0xda0dfc20d037d) (w 0x15641ce829f0682 0x212c1648187095e 0x23440df826b19be 0x85c4f5886b041a)) (q (w 0x23146b9832f117e 0x9dc01b41bf813a 0x35c1ce829f0682 0xb240c384af0ab2) (w 0x1caa10cc4d700f6 0x147a11ac59510c2 0xc9c11a86cb0c16 0x23540df820d0b2a))) (q (q (w 0x127c20141bf919a 0x704215842f0fce 0x534193412b8256 0x212c0df884f029b) (w 0x83446888d50432 0x22fc10b89eb10d6 0x2744628d73065e 0x221c4d341bf919a)) (q (w 0x79c66f8095048a 0x212c09c8645029a 0x35cc19788bf0576 0x6fc46a8dc50d0a) (w 0x2aa404e88c5041a 0x2aa204ec09d153e 0x28f43a441398ef2 0x27409c414d84d2)))))) (q (q (q (q (q (w 0x25c090853c8273 0x33ac43585391096 0x190c0e588cb0ba6 0x274451800b119a) (w 0x4864628409001e 0x26f429286bd0cad 0x48432185d30812 0xf840e588cb0aa6)) (q (w 0x235400588cd0c86 0x2314071840911ae 0x231c007809d1146 0x1a8426287b08243) (w 0x1cc44ab41bf847e 0x297446581cb8b02 0x47445f886b07da 0x4e4463812111aa))) (q (q (w 0x22fa10cc09d1146 0x48446a811d0396 0x2744518139118e 0xafe2ca851c84ef) (w 0x107410c82770a5e 0x147a10cc1390242 0x33944e8427795fe 0x1b1435f81ed04ee)) (q (w 0x378c6f28c6d0f5e 0x2c46685d30662 0x86404e88a311aa 0x1b8c39a43138272) (w 0x16544ab872b06c7 0x16642698d530d0a 0x4e446a81210c82 0x2744518313117e)))) (q (q (q (w 0x1b2c719872a8627 0x34ac4df837d8d86 0xc4c4658ab90b02 0x4e409086410432) (w 0x90a090c09d1146 0x1b8c462872b0d0a 0xb142cc873501c6 0x231210cc8d5117e)) (q (w 0x232c55c8521023a 0x4843d689570432 0x27445187790272 0x4e42ca88d5117e) (w 0x31b417d81fa823b 0x220fdc1211bc6 0x33ac156851f09ee 0x1cc429784090c86))) (q (q (w 0x7ec2ca87ad12ae 0x2c46685d3023a 0x48404e88a311aa 0x5ba004c8c70272) (w 0x1b0c32f400b8a4a 0x32142c181a3013b 0xaec425411d8012 0x197c395819f0d0a)) (q (w 0x1cd407186e3118a 0x2aa408e859512ae 0xe4400488cf0c4a 0x48608a881e823b) (w 0x4a208ec11d11a9 0x29dc42588cd084a 0x1b0c35e83ed1aee 0x15242b685190a3a))))) (q (q (q (q (w 0x134c5ae852f1922 0x47443585990316 0x2417e8aa911aa 0x235c0bd80e3118a) (w 0x197c0ce8734823b 0xe4436185950e4e 0xbf408e86ef1552 0x118c11c41398012)) (q (w 0x1cd4428819d0a42 0x165428c89570a3e 0x2aa408e86ef0272 0x4761c8800905fa) (w 0x4e62168a9d1bdd 0x5be14882950c11 0x5ee36a8467073a 0x114208ec11d118d))) (q (q (w 0x31b428f85190d8a 0x22fa0fdcde51bc6 0x233a10cc11d0336 0x85211cc0090a1e) (w 0x2cac28f805904fe 0x6041988de5064a 0x147425c841684ff 0x9fc435852f045a)) (q (w 0x22fc2cc80090302 0x107410c8595023a 0xcbc10a422d8472 0x218419080590552) (w 0x22fc004865f0d8a 0x5de10c8177023a 0x864463857902f9 0x8b446280e311ae)))) (q (q (q (w 0xb5407240e382ee 0x165c4258123016a 0x152426084d90b1e 0x22fc2b685a70b52) (w 0x60446a8219023a 0x2262071c21901c6 0x47445f832f043a 0x85411a8aa882ef)) (q (w 0x189467780bf0182 0x212c0bb8009119e 0x5de46a80e30312 0x48c27480b501c9) (w 0x5e421e85430b2e 0x62442581770302 0x86408e88bf01c6 0x2aa2071c22d118a))) (q (q (w 0x378c362865f0b2a 0x233c46a86250432 0x21ac08e88bf0012 0x269412b40e381c6) (w 0x2aa2091c731066e 0x22fc07188cb0396 0x2600482fd023a 0x2a0a071c17b0e81)) (q (w 0x144c4fe411d8cda 0x12e411841779aa2 0x866317893a82f7 0x2fa210ec3790011) (w 0x2a2116c57b0b0a 0x3ec2ac80d706a6 0xb240c3807b026e 0x9646b387608153))))))) (q (q (q (q (q (q (w 0x8d60e3828c8463 0x8e13c80230909 0x36aa11cc58b0865 0x15f42984257820e) (w 0xa46001893484ff 0x60214ac0450e25 0x39c27180150b1a 0x22c05f8283087a)) (q (w 0xb5604b83748117 0xd4217ecba112d9 0x22189c269147a 0x1bb4431433796a6) (w 0xba41a9830a86a3 0xea64f0828886f3 0xb8629282e115de 0x278414483eb1399))) (q (q (w 0x18743ac885b08ea 0x250c49a80010462 0xea2118c1a105c2 0x8c40a982130e9e) (w 0x250c19289350002 0x2118c1a105c2 0x35fc06c42e182a6 0x165413b40d98eb2)) (q (w 0x95c1a983ad1986 0x1b2c362832512da 0x41c06c89430642 0x3644a18ba1129e) (w 0xd4212bc94f020e 0x95c06c89430116 0xc84179800903fe 0x8c445d894f1106)))) (q (q (q (w 0x22e1c880cf126a 0x22e045819b0541 0x33e44181ff01b1 0x3662308def0991) (w 0xbf2067c0cf1269 0xcc44a181ff1afe 0x24944a7808b0652 0xca419880cf126a)) (q (w 0x22e492894f0116 0x25e2067c3290011 0x139c29081b50aca 0x133c26e89748463) (w 0xa444a185210462 0x24f2045c9250116 0x10d2118c6d70daa 0x137212bcbe90006))) (q (q (w 0xa462908ad3099e 0x1484267898f0029 0x24f4001892e8543 0xca6000892a85fb) (w 0x273c49c43519272 0xf5e1aa871c87a7 0xfa618580fd1b95 0x220c4b680411269)) (q (w 0xfbe2c7881287d7 0x31ca201c3e30021 0x13ac2e5440b8d66 0x44458c80d0881f) (w 0x1e7a088c2f30232 0x102c185411986be 0x237c4fc88dc8847 0x1d1c282442591ca))))) (q (q (q (q (w 0x10f624385048857 0x2512016c02d0011 0x21b221fc8e119b2 0x157c0084425884a) (w 0x15a421a44458aca 0x15448c44358ac2 0x46c5bf444d924e 0x646bf811e88a3)) (q (w 0x11d64b3816a88a7 0x20ca23cc54d0b45 0x33da242c6310cca 0x287c4bb448b8d22) (w 0x158c0088015002e 0x101e20388088023 0x2f7a257cb071649 0x5a62a9866502d2))) (q (q (w 0x12e645583cd1159 0x1326222838f0781 0x113a287c80318a5 0x8da289c40d160e) (w 0xe3c2af8015802a 0x5c00a42378aca 0x5e0d9840e802b 0x23821c7c4eb08d9)) (q (w 0x52207c8df0032 0x15a400a446d8a76 0x139c00a45318ac2 0x35642bd80148a77) (w 0x1c0229ec0170b8a 0x1506537830b09fa 0x1a8c355847b05c5 0x19944fa854088f7)))) (q (q (q (w 0xdde1bb80088a83 0x1ce22a1cba106dd 0x22b22a3c19b0b2a 0x7ec00488690476) (w 0x22f20fdc59516a6 0x2aa0fdc1fb0a86 0xbec63d45438b22 0x6b46f181410e9e)) (q (w 0xcdc11d8869136e 0x4229876301f6 0xdbc45e88af0722 0x165c18041fb83f6) (w 0x114e2cb87908603 0x4a20fdc1fb1159 0x6d447f83b306f6 0x1cc456d86eb0b12))) (q (q (w 0x22ba1bdc1fb1162 0x8dc00184b70a3e 0x14b22b1c5c7115a 0x2a1421683ed0a3e) (w 0x15d427388ab0ec6 0x13046a382370156 0x1b0c394837b0ac6 0xb9444d8adb0b12)) (q (w 0x48c1c889b70e62 0x48e0fd88b1036a 0x8da0fdc0031159 0x1cc42e489a91a8e) (w 0x16720dac589036a 0xdee20688b90426 0x41c35a85351501 0x37c02b89f0881b)))))) (q (q (q (q (q (w 0x139e0bd80b3154e 0x14d650e87cb0155 0x158e4568001115d 0x15c65b984d91019) (w 0x75a2bac6df1545 0x22ba2bcc5e71912 0x48c452457b8006 0x45e08b80088afb)) (q (w 0x56e0c1815b0301 0x357405584dd1755 0x17943df830a8b0b 0xe6e1cd839f0526) (w 0x9322a6c54d0b4d 0x5f40c089dd017e 0x16240ad4587850a 0x1ae45a5458b817e))) (q (q (w 0x31cc13684468b3b 0x9b61ad8271073e 0x111e15787310585 0x221c0c3810011) (w 0x77400441e983d2 0xc7618e800883bb 0x2218bc3170011 0x2634004431b8636)) (q (w 0x46e08d80088b63 0x222d9c6d10011 0xcd400445b58da6 0xcae1958008866b) (w 0x22196c32d0011 0x7ac00442f385e6 0x7be0f7800883d7 0x7c219ec2ff0679)))) (q (q (q (w 0xe1400441f185fe 0xe0e1c18008870b 0x29a22dcca550011 0x1f5400445c585fe) (w 0x17465aa80088b97 0x222edc8a10011 0x2f8c00445dd970a 0x17b65ee80088bc7)) (q (w 0x222fec9a30011 0x35040044601995e 0x182660780088c0b 0x222d2c2ff0b49) (w 0x134004429d853a 0xf601e8008809b 0x220ffc2ff03fd 0xbfc311410b8216))) (q (q (w 0xe2617f83888c17 0xe202ac2ff00a9 0xbfc246403985fe 0x97e12f8008891b) (w 0x22110c2ff0441 0x44c004438d871a 0xfe01f80088227 0x220b6c2ff02d9)) (q (w 0x114400441118222 0xbfe17f844c88a3 0x22226c8eb0011 0xf54281400982d2) (w 0xf56010850282d3 0x8a230cc5231ab9 0x241a310c63d058e 0x2b9c0ca883f021e))))) (q (q (q (q (w 0x116c18741958376 0x226c43b41bb8212 0x8a431e808a88b7 0x22bc15881cd145a) (w 0x6a439882f10766 0x4241ea81bb06a6 0x2afa311c45b1252 0x128c40587f30536)) (q (w 0xecc15886a30d56 0xd4c1ac854f0dee 0xc2c52885010a06 0x18dc35786ad0daa) (w 0x1fd2317c63d020e 0x1e465a84db0a9e 0x89c0fb890889b7 0x23e449f859909b6))) (q (q (w 0x14b45e0897889b7 0x19ac26084db083a 0x342434286a30d52 0x1cc44948107024e) (w 0x2d41ee849a89b7 0x132c26288571232 0x1a8c35486630982 0x2464321860a8997)) (q (w 0x24f40db86c10cc6 0x129c58a87250d56 0x132c34284a30d0e 0x136c24e8be9046e) (w 0x1cc417281a90562 0x41c31b893b0c7a 0xaf449482f1115e 0x84449e41b791a6)))) (q (q (q (w 0x1ad447d8327024a 0xdac185828f05d2 0x18bc0db83b306a6 0x6a447c893f0c7a) (w 0x22bc39881070c46 0x234c15e892905e2 0x14b40da41259286 0x6d622d8127083a)) (q (w 0x1aec0fb83ab0be5 0x71c33186a9085a 0x135c22f8227078e 0x1f457986211626) (w 0x85c31d841d058e 0x89c6f8842c80fb 0x6564d68194836f 0x72403481251c11))) (q (q (w 0x23e4185830f0566 0xef2108c929020e 0xeae2a785570dee 0x2f9c10f87050e79) (w 0x1a403c85010756 0xd840928e0900e6 0x18f431b821106b2 0xaf447c893f0b32)) (q (w 0x24a408381b511a6 0x1cc17888ae80e7 0x21dc198819480e7 0x6d448c859900e6) (w 0x33c1bb8b0080e7 0x1ce4a181a900e6 0xd8c39441259272 0x1a4461941958e56)))))))) (q (q (q (q (q (q (w 0x32020dac5911326 0x84643d88831022 0xf210fc4e10a75 0x462178c5cb1592) (w 0x1a44395411986ae 0xd8e20485170d86 0x47a1d5c08b11d9 0x28dc02d411f8032)) (q (w 0xfc016405b864e 0x102429089fc877b 0xbc2251c8dd08b7 0x21341f683d1180e) (w 0x330418a80fb030a 0x18ec46f8133026a 0xe92099c1b500fe 0xc44099804f0256))) (q (q (w 0x23942128a390c9e 0x49c2fd850711b2 0x128c31d841d11be 0x2a5a095c21711da) (w 0xba435f8a8100ee 0xcf446f84a30642 0x174c10b8127007e 0x341c6c140778256)) (q (w 0xcf403b83ed0267 0x85c093812b007e 0xfc19e813280ef 0x4ce10b81270256) (w 0xcf4099860f0649 0x85c093812b007e 0x2c3422a407780ee 0xbec44383c103c2)))) (q (q (q (w 0x2b7c19385d30d7e 0x10742c08c430826 0x4ae46f804d020e 0x41c095864515bd) (w 0x1dc4528aab009a 0x1de46f84a3083a 0x4ae3d9880f0ae5 0x4ce28d85af0a3d)) (q (w 0x1604157848908d5 0x4540878464855f 0x10963e0882c87a3 0x1156320845f1285) (w 0x1bf463984830ce5 0x154c092446586ba 0x29940a58c44824b 0xadc012446b8aa6))) (q (q (w 0x17a46a785ec804b 0x121c3dd87f08907 0x7600e842a890f 0x22d2215ccb903b1) (w 0x33741784489807e 0xc6c0f5803c8947 0x7ac18d44a78b96 0x120626a84808997)) (q (w 0x170226ac58d0a85 0x1b8c32f44db843e 0x134c2d18553117a 0x21242ca800b1156) (w 0x48c4528185031a 0x17ec17088af1176 0x14942c244e1915a 0x2c6ae85428a2f))))) (q (q (q (q (w 0x22f442487cb0a4a 0x16a4455855309b2 0x22ec2708c910b4e 0x22b42fd82e1115e) (w 0xcf430085ec89c3 0xbec5e583210bd2 0x146e27b86cf0246 0x2b404b819905bd)) (q (w 0x146e28d88208a77 0x70409b83d50109 0x1d4c45688a7008a 0xe14083839a808b) (w 0x19ec29d439b86a6 0x1141cd8d490a36 0x131c45e8b730d9e 0x2124455854b0982))) (q (q (w 0x2da42d385a91422 0x21a40c58d231922 0x22ec17088af09c2 0x17ec45688a7116e) (w 0xdba022c123114a 0x135c42f42e19a4a 0x171c0d98849150a 0x21a4455864d11fa)) (q (w 0x1b0c69785230a42 0x22ec0a987270d82 0x21221b7c5fb0b02 0xb0c27285bd0152) (w 0x11bc18288ab0982 0x148c68e42c38b02 0x2ac2c082c310d2 0x22941b788bb0472)))) (q (q (q (w 0x35741f380aa8587 0x26fa182c5230372 0x170c32688fd0d8e 0x160429181af13de) (w 0x130405488aa86df 0xe3c42485c313de 0x2c4c01180d688df 0x22ac1e48a8509ae)) (q (w 0x7bc2f640239092 0x11ba06bc8210c02 0xf2643488a5033a 0x2e4a054c4d70151) (w 0x2082237c9d9095a 0x177424d83e3172e 0x22b466d871d0cc6 0xfb46bd44e1816a))) (q (q (w 0x1a5c1cc84670e56 0x22ec2fd828f0572 0x22dc270846e8733 0x13864568477114e) (w 0x19b416086db0eb9 0xe64270451b9482 0x54c36a851b08c6 0x44a270c8bb0bf6)) (q (w 0xd4c1ae81730b16 0x160426284e10a77 0x22940548849016a 0x22c417088bb117a) (w 0x2292270c123008a 0x1b0c42f453b8a76 0x3a467780610e56 0x3961cf82b101ca)))))) (q (q (q (q (q (w 0x126c237866319b5 0x10bc21683c707e2 0x180417843f188ee 0x38417788fb0182) (w 0x18403a806b025e 0x39428d839907e2 0x212405a84e10a76 0x16fc2dd88ab0152)) (q (w 0xdbc43483c90a42 0x229445388b708c6 0x1b5445688bd0b02 0xb8416188bb02a6) (w 0x17ec09180451162 0xa0461985f08153 0x3a416f8cef04f6 0x5b424140e581c2))) (q (q (w 0xd401885f50be6 0x4ca018c0a714fe 0x3c02b84010d8e 0x1a1428a40318062) (w 0x173409983ed0c06 0xec41386c10d8e 0x193401880e5006b 0x49c2c085c30a42)) (q (w 0x22942ac88490366 0xb0c45d81530daa 0x2aa02bc5fb05c2 0x29e2dd84e51aba) (w 0x22942ac884900ae 0xd202bc2c31176 0x148432686d502a6 0x385c2f940358bf6)))) (q (q (q (w 0xb7c0b9827b0502 0x1934018803501d2 0x6cc05385c30a42 0x49c2fd82c30b02) (w 0xc6170805706a6 0xaec3aa86890e81 0x43445b88ab0046 0x35a011c849030e)) (q (w 0x8c29082a11bba 0xd7c1ab835d0062 0x1604452805706a6 0xb8445d8153117a) (w 0x262c5d540318bf6 0x170c28b861909e2 0x21a429181af060a 0x48c2fd80a90062))) (q (q (w 0xd602288b10b02 0x1174434852301a5 0x15e2c088ad1156 0x1af402b8521137d) (w 0x1604290891080af 0x148c1c78304814f 0x29c326849310d2 0xd42da80571092)) (q (w 0x22942fd88ad0b02 0x22c417088bd0246 0x114458857b008a 0x13d413f4035915a) (w 0x41c05d40458dd2 0x229401f835d067a 0x21a41708123117a 0xd445a8057915a))))) (q (q (q (q (w 0x2b408d81728153 0x32440c5857c81a7 0x22ac45d80a91162 0x55c45640a990d2) (w 0x3962698a2881af 0x1eb42e18d5d142d 0x1d8c2b185230b02 0x22ec07288b10372)) (q (w 0x22b44558035116a 0x16041c741338152 0x148c1f384cf0156 0x38ac02d41578372) (w 0x4cc0d781d10b06 0x1d8c2b180a90722 0x22d445d80e51162 0x15f445688ab006a))) (q (q (w 0x4a2054cc1100b7 0x4ce6a483870b2a 0x19ec33c84d50251 0x22c424088490266) (w 0x1b3c45588a50152 0x1d8c2b1805b117a 0xf14285405b8246 0x11ac6228d7f1612)) (q (w 0xc36b88b101ae 0x229445688af023e 0x20841ee82908153 0x87c28784af0892) (w 0x190c2e980c70a42 0x3c427941338812 0x113c3e784b30066 0x12ba019c3e118a6)))) (q (q (w 0xcc410851305ee 0x306432185d315a6 0x2aa019c1330812 0x22f4078c1f91326) (w 0xcc292886901ae 0x4cc45888a50ba6 0x16c32181230152 0x10241568035116a)) (w 0x16c32181230152 0x1ac035116a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,15100207189),(2,548888),(3,70126220951341722898841734),(4,3732329835106637126115377539620916),(5,999917328266371217),(6,98416290398261),(8,1139534415615705294),(10,14631420108),(11,9445746396616225038481),(12,16979255381),(13,7674633752568625463432),(14,170159960956085298319662189667197290430470),(15,486445941138726917),(17,2230303213532029278737377975593118351845818393),(18,4169432591649823121449),(20,69823915673428575634210948),(22,8412152194057900466201),(23,1135026966690889852),(24,332153643830302202983316841691479435182105),(25,571997517196771936391514095656),(26,1031445272221958184),(27,477416199010238508),(28,623988277804216882916081434677),(29,13423386765),(30,11678351412),(31,15504023604),(32,4612122914324849532953),(34,15101288663),(38,15503532084),(40,64681257979041852273532953),(41,876630),(42,1139537709519003701),(43,8523427210074814349352),(46,13356122247),(47,891808944829300871),(49,5841613771736172991682704268525575),(51,2535563671855190409825249164050436),(54,81920394960969),(55,123615875086315979421130761),(57,123709421002838),(59,8523409190180356620313),(62,1031386441974095889),(65,9335092956520913248404),(67,7895895594564756512854),(69,12952928328),(72,68725852823612),(73,14499438108649850052614),(78,126458737090720),(83,1013430876867469457),(85,981897982156013608),(88,15436677225),(93,101159096721428),(94,1139531663681945745),(98,8523413693230765957263),(99,1040455223679312073),(102,3837359664329499680776),(103,12953526324),(104,80273342496881),(105,8117414157132810461236),(106,35666780058343781179637764),(108,67798659881706363680014104443079622673),(109,31435797993665150559920133),(110,34155954870293305093595161),(113,7890119810544699950081014011101216),(114,4612194978517903646793),(118,247607957531442167461206704134),(120,42041541457723529160050102813785915432),(121,88557542911920581306949641),(122,53332018831433),(123,869298093987987609),(124,454899300049461268),(133,9335079442969091276852),(134,756683909819277361),(136,8523224508507888689204),(137,10000318516),(139,10268876852),(140,15089999660526313381934),(141,10000310324),(142,4612194969170645196841),(143,8322211925),(144,972865490711093381),(145,12953387048),(146,7896075727001489162325),(148,14899576977),(149,262472306053458114634320543810),(150,562985691106394132),(153,69823915704958720962527272),(156,1182081069105578630132393856218351250092269586),(157,8190908376359373692998),(158,1071983716048068679),(159,122058341351566),(165,574473393843658247406673633301),(166,1099002567986626732),(167,10805051408),(169,15436415081),(171,68010194889081612410167336),(172,4169450606598088564753),(173,14899388558),(177,141302344679536),(179,1458215),(180,55531041619973),(182,76171071383310058210361397),(183,4353900032386247565359),(186,8228184702363708260488),(187,8302034751048260329632),(189,126457260597391),(191,139103322202328),(199,17181687992),(201,67793163363561775000773786327532978220),(202,130856917909696),(218,127558852731087),(219,4827785482275393497908434744713224),(221,46733271146501),(223,529500134408599053125714860475375153651778),(224,15089819494548301324294),(225,468426593351049284),(226,8265141262350078754968),(229,15101255873),(232,1040455223410811033),(233,126458737156256),(234,70126147029208501911461908),(235,10773132750418941878276),(236,10773348923201055662084),(237,10773348927599370608644),(238,95119098552372),(241,108307600023577),(242,139103523487844),(244,95118829854772),(245,125905692565556),(247,125905155432500),(248,774711505958502453),(249,122057469034656),(250,4353900032388126728239),(252,9335097462319832735945),(253,123706333126696),(255,684608721716158485),(256,1859750),(257,262470492369517729969126883367),(259,468425493705203782),(260,118760209064072),(264,8412399913478956482584),(268,1026938370368806998),(269,35667149065325183559393312),(270,139101174472756),(271,123709689569481),(272,40546241087151246336802813209816137781),(277,279807395833728110513388732462),(278,1013432526067826774),(279,122060220711078),(280,15436791927),(281,1135044560084984000),(282,8707709976289488240677),(283,15101305038),(284,17181663447),(285,563003285439946777),(286,122056999116935),(287,68726725238869),(289,4169459609948582707241),(294,113263389139078),(295,633901772789241148365995319316),(296,139104597278913),(297,123709420994624),(299,1013429777288773836),(300,15436906601),(301,684615317376630808),(303,76473007717344430653481012),(304,563017030140862524),(306,68723436593188),(307,3726625148993387438100),(308,12483674284),(310,562985691106353184),(311,29140346839060),(312,59927746158624),(315,9224412490428919201959),(319,137454054760658),(321,923348435268149383),(322,15101190289),(323,1153058958997184686),(324,9798992004),(325,139103657705574),(330,40804936103121635286073348),(332,623991905946860888497117528197),(334,684629065969598488),(337,20605326119329653072569700807524859948),(342,14698602694),(343,8302007728900069138585),(345,2028451431934945550567630908325894),(346,75562033158502675512950832),(349,4169459613796873543697),(350,16913186940),(351,14497276102),(359,2662693),(362,7416473913328091144325),(368,139103321784360),(369,279808000370424893023302664236),(370,17181712603),(371,105561505751093),(375,7674566190327542120583),(376,8117351106738228699188),(377,1466420),(378,508942496047636512),(382,126458938441830),(383,69823362190011879207272501),(384,16778911904),(385,10810242428942808555524),(392,328801260268757017),(393,846774598158876826),(394,454910296508121096),(395,9002857885867223187508),(396,436899746289295377),(397,9002857882567748780084),(398,1507380),(404,123152282419287),(405,12416524340),(406,12416393268),(410,106115288604724),(411,1581108),(412,1153060609606852813),(414,864792844556238901),(415,139102583455768),(417,563000534983155748),(418,7674750846158937096327),(419,1153060608197492910),(421,2150158272584468679683760567369732),(422,53332421550148),(423,1013429776952729684),(424,123159664459872),(433,8523395679932774998217),(434,2150185501824687082370019671310342),(436,727944410248868925175312482327),(437,12953559214),(438,1139548160047939758),(440,139103657795686),(441,16980091054),(442,7231862348606625349765),(443,12953559092),(444,103915861745684),(445,130857387499655),(446,127008492904647),(448,12684992564),(449,139100905906228),(450,16980090932),(452,636377653311096785366848700469),(453,563009333223759925),(454,9335083923479846879284),(457,138553901154409),(459,139100905013300),(461,344397160485548416549132589746867610583065),(464,4612194980716322824252),(465,436884902143926289),(466,55531042054164),(467,8117414150535740702804),(468,12349128836),(469,7516782656),(471,77380476863314298903429304),(472,123709487784083),(475,4612122903329531928601),(477,1010193228048634083570570797104),(478,8522832658500157775897),(479,14610384306913283522592),(480,109411205955716),(481,116008275722372),(485,1532070),(488,112710210723974),(489,139103255052384),(490,46730586431493),(491,382841706414252057),(492,11953940561512800755716),(493,11953940565911115702276),(495,7969916788280344584325),(498,454910296507981849),(500,2028404386586195586886435954958342),(501,9297843621872135577653),(503,1794208),(508,137453853335727),(510,56630687506439),(511,12027664488512367419398),(513,1031444175261311109),(515,127007486189713),(517,563009331411722291),(518,454917993894682649),(519,139102583783488),(520,999917878962151559),(522,1126017568010199174),(523,1035941177416278150),(524,213861857525859),(525,1035945575865442438),(529,4612172442925298786324),(530,2990397),(531,20771459326487225480858085001590751248),(533,17614299407963284412071133995791065092),(536,35667112162828185403334663),(537,17181688027),(538,139103053660244),(539,4401815258965170228012717729169424),(541,3726625152843020312601),(542,20771479608897131142536893335381155860),(543,623986464415239727803475075113),(545,139103724904655),(546,123709890871429),(547,8302007728900203356313),(549,4612122914325856264217),(550,9445602261633181294644),(552,81922609545268),(553,13892845713),(554,73752924569095742788280337),(555,37782953708079374922121269),(556,1728678),(557,127008694264009),(558,3136275291041106698257),(559,73752924114242076028510225),(560,15053020595190753755202),(562,901258132033129809411611992108),(563,4353900032386247680047),(564,14647097636781151133702),(565,70126146709437536547643445),(566,122610379243724),(567,20771337580030681127386425495774412844),(568,118210990243993),(569,277331515939669825596911108140),(570,623989487800109796051379191948),(572,563003286044237904),(573,18777536198221792527885992874081648684),(576,436900845800923153),(578,4612194980716322824245),(579,123615875086331373792002073),(580,1031416680490106920),(581,140752992346319),(582,9297843628468399939605),(584,14899962009),(585,70126146709430938135601177),(587,1794201),(588,720657313635737661),(593,77379443800584883107143732),(595,9003042530153142059060),(596,999894786331902094),(598,2535563671855448907461402672087084),(602,1044962122311213191),(604,900812291229392936),(605,16980238529),(606,972888031169290373),(607,70126110248360382553465030),(612,1013431426019287174),(613,73752924452052736723288116),(621,77379554490089514666229961),(622,981902929958609095),(623,14905446628856040955950),(627,69520614221783755847368849),(631,4612194960922965811241),(636,1153027619291340945),(637,1044962122311327879),(642,1010196855158174857030407831584),(644,32989308690452),(646,103913848479794),(648,2056376),(664,16980353230),(666,626466878814603160349748371496),(668,508960090381033489),(670,9445746396616224669841),(671,1040453574143320217),(672,37783101295547712356712501),(674,3837251556495415623687),(675,14429986963),(678,563003286044237856),(684,508942496047505425),(689,117659019313192),(693,122060220711091),(696,153825244086824920865449173177494369517572),(698,4612217497063447240723),(699,32040039506532928642973762),(700,397470576043269976332657922074799371517956),(702,11274813480),(707,1013431976445870225),(713,14430101664),(718,1130533264211607716),(719,4169459613798484017169),(720,1044962119492403366),(722,8264825944947502260245),(728,846764700742025268),(729,16980549684),(730,16443547700),(732,1098981675520786484),(738,475419754582110236312508629017),(741,12685000756),(744,1253428),(747,499957836982730796),(748,5132068673496403010081378203238545),(749,139100905914420),(750,14429610036),(753,134698496589876),(754,292763115857379348),(757,140752387932320),(758,1098981674178478132),(761,1062977070777794724),(764,722987208486467894123423760388),(766,139102986444852),(767,4612194985665198686249),(768,756686660007526440),(770,1384500),(771,67103352950390560176013415),(772,1359924),(787,4169428079254102941764),(799,105562780344361),(808,4169450606599229415441),(814,62871559003804251517493288),(815,137454390329504),(816,127005539582084),(825,13429734148748914294828),(826,4353927054535982366771),(827,13429788191944442740780),(832,9445602263833949503633),(838,436884902009708561),(843,131407076245678),(850,34156139369251540314693640),(851,307041169708493863709275947074),(880,144128933447737351),(882,16980386011),(886,436871705521192977),(889,10779756656385511643081031379726276966579412762656),(890,563017579627978772),(893,16040525999),(904,127007083077767),(907,8781690636507039613100),(910,382838957635182617),(921,1126003272882438316),(923,1751936540138848260),(925,1769950938648330244),(926,1787965337157812228),(928,1751958533056086060),(929,1823994134176776196),(931,1842008532686258180),(933,9003056068993060020293),(935,905324690909896837),(936,3318025),(940,16979460183),(941,7181180969),(943,1026943871617933408),(944,15302197353),(945,13423149161),(947,58830852202569),(948,125359358812256),(950,1359923),(952,122105677222655503794348064),(953,1026913084218613784),(959,3219749),(960,3252517),(961,7516618776),(963,3350821),(966,2292174757820923670924331210866754),(967,3578997148809330630676),(968,122059683528849),(969,3350823),(970,1769972931565568044),(972,1783483730447679532),(975,1842030525603495980),(976,382828510462550021),(979,7637857358011517993096),(980,4169450606598088564777),(981,140754468790461),(982,1040453574210543748),(984,14352044320389790793794),(985,14499618272979467206722),(986,140754468782254),(993,468400752277233669),(994,15503605935),(995,34156139369260887908556841),(996,127558852845743),(997,1139536613565079697),(999,8043721778971679006760),(1003,16779059393),(1005,3800484189480675614761),(1012,11544109209),(1013,5704802357),(1014,14610298737421724516418),(1015,56631627399206),(1019,139101174235289),(1021,68725651284027),(1023,436884902144081945),(1027,9445872513900344877244),(1029,33551602663459632861003820),(1032,125354526973976),(1035,56631627014151),(1037,16778911919),(1040,756685010740740136),(1041,212947752088533837111596621844),(1042,508963938873499696),(1044,3285357),(1045,1035951070872674400),(1047,1035920283473354776),(1052,864771401797632064),(1053,1134987379439861884),(1056,1035908187637710950),(1057,684627416702812184),(1059,11275149415),(1065,9445872500154771898528),(1072,2056358),(1075,1013420428889301125),(1079,4949482416688577983917176231100496),(1080,1008886589873487968),(1088,508942496181723153),(1092,15053034108739421585474),(1094,84122639843412),(1097,59380540940324),(1098,68726255427661),(1099,307042076661112988414421516332),(1101,15101075609),(1102,563012082607079492),(1108,508946894631018513),(1116,15503605895),(1121,309519165997544756919897989124),(1129,2072801),(1147,3837377668281373466665),(1149,2150098844208105591415719610859524),(1151,106115355779217),(1152,126454038601752),(1154,126456722956352),(1158,4353900032385777819695),(1160,8302034753247350694033),(1166,15302459497),(1169,71939646596776410226475208),(1184,633893310382813301942974087313),(1193,131407076188334),(1194,3984965150914137202761),(1195,17181688023),(1199,563005485268770889),(1205,5922721126019523290836145675747332),(1208,56631157776457),(1209,56631359103055),(1213,15089914069593136472110),(1217,382835107532316694),(1219,1071984270166614182),(1223,123709488226505),(1224,138003743482060),(1225,1044962122311327951),(1226,972883634733392008),(1227,4353927054535982620742),(1228,20771479616315401206964439781539463174),(1230,869298094659272849),(1231,1139544861244620988),(1237,508967237945262128),(1238,977365238222078024),(1239,7933005266489204342919),(1242,101715093749800),(1247,123709555400914),(1248,117660629925952),(1250,999917878962102407),(1252,4169459613798752854093),(1253,123709488177287),(1257,562985691710398512),(1258,42041906573270440252408935167459459104),(1260,262470492037476332793191841836),(1261,968384434159108228),(1263,4612194960923569856553),(1266,4612194985665198825513),(1267,14497276114),(1269,101715093651496),(1271,8302034751047589240992),(1275,1153060607593250925),(1277,727944410248868925175312482310),(1278,123709555400902),(1280,68725181620297),(1281,62128246136905),(1282,6612357717889013334045957464637512),(1283,68726725288027),(1285,139104194666718),(1288,563003286044188704),(1289,604186074244249551459161768068),(1291,1013429776952729733),(1292,1139544861982597308),(1294,16980336855),(1295,118207298977924),(1297,121504424476732),(1298,14942245541958624911366),(1301,12349456556),(1303,1918569481602930360324),(1304,14899421331),(1309,508960090381426720),(1310,16845750444),(1311,562985691106377760),(1312,563017031214440493),(1315,55531511914569),(1317,14899699872),(1319,1012660644502629783810252873734),(1321,15301681236),(1323,1035949972032651424),(1326,4169401049959085973529),(1329,123314344747336099095494722),(1330,563000535318700052),(1331,4612100396326712680473),(1339,4169419070955336572998),(1340,14765744338),(1341,73753035317191154129543332),(1342,4169419059958408093734),(1350,126458938146984),(1351,16779165915),(1352,1949915),(1354,869298094524989585),(1356,68726725025851),(1358,14647043593583743614985),(1360,3726571094801937383449),(1366,554659404659050863697914347656),(1367,88517196365904),(1368,9999974485),(1370,563017031214342189),(1371,113260906021007),(1375,4169292949822187552793),(1376,3837251556495415623705),(1377,14899749018),(1379,1044962122512515238),(1384,1013430327178879174),(1386,137454054727873),(1389,17181917409),(1402,126457260343401),(1417,508966136420106257),(1419,15301681193),(1424,1153060605177249967),(1427,16779034735),(1432,5111739213405475959457847972274201),(1433,4353940564784773193801),(1435,79170474745897),(1446,140752387948716),(1447,9298185943824139460677),(1452,4169432557562009690129),(1454,4169401060404647960601),(1459,4169432588350818648072),(1460,508960089911697440),(1463,17181941982),(1465,123314603042287727034376258),(1466,37480611392548597437677612),(1468,7674638256168252833801),(1473,3173137230899041058820),(1475,124804368728071),(1478,531472589483352083),(1488,16980304065),(1492,743153319124181060),(1497,122060287959219),(1498,34155991781788153232621605),(1501,7674750854956036792453),(1503,16980361409),(1505,1067415241476603984),(1508,463918595274121235),(1519,37783101295547713162223652),(1520,7564070390513779482757),(1529,16980386003),(1532,292763115857453076),(1535,35667149065323536439697440),(1544,123706333429800),(1555,1004422578034016342),(1557,1135044560085041344),(1558,54429382639636),(1562,122060287959111),(1565,4612194982366664065072),(1567,1008921229187940551),(1570,68725986992196),(1572,8560262140434175893637),(1575,1040453574210543817),(1581,8117490733720645304465),(1583,3837359659931050475552),(1587,13466573575556983988228),(1590,12953370777),(1598,891803995416363143),(1607,16980492481),(1608,508960090515644448),(1609,972895730301075622),(1610,4169450606599229276177),(1612,508960090381090833),(1613,927847636379238543),(1614,122060489285830),(1619,121502813560905),(1622,756688860038086696),(1624,436884902143983641),(1625,1507367),(1626,50583239565337),(1632,4169432575156343218193),(1636,508966138433806372),(1637,4612194978516762697760),(1638,563000535318634528),(1639,52232909922324),(1640,68725584339012),(1641,67707741933633084106899601),(1642,46733808017433),(1644,4612194980714980483113),(1648,1013431976379072665),(1653,1044962122311262409),(1654,563000534513369133),(1655,16040902799),(1663,16980386014),(1667,1728696),(1668,17181819105),(1670,139104597319868),(1680,81917643235378),(1681,508960090515251217),(1682,16980386007),(1687,138003609223383),(1688,17181941871),(1694,137454457438383),(1697,8523413684433733386406),(1700,1139544861982818492),(1701,1013431976714764496),(1702,1013431976446263501),(1705,4169459613797343305769),(1706,562985691106394148),(1707,31435797993689342836023328),(1708,9445746396616225054880),(1712,508960088569397265),(1723,626473226744648405331644784657),(1727,68725986992148),(1729,123709488251078),(1734,508963937866604583),(1741,15906668685),(1748,436884902009765913),(1751,563017029805154349),(1761,7896107245602079424593),(1764,178283314408939000453610389508),(1767,32038674249289998237229062),(1768,4169459613798484222000),(1769,1008926177124515936),(1771,1139532215585275928),(1774,122060287959187),(1777,12953469081),(1778,14161551513),(1783,119687567288493311217205314),(1786,3837283095438514528281),(1793,999917878961963174),(1796,382835107062530056),(1807,15089828501747556081668),(1808,3837138962656239230993),(1809,68726724976693),(1810,864788446912544809),(1811,4612194981816908292169),(1812,508942496182009901),(1814,68725584339004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2060365 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e204856d1939 0x16c32185d301e1 0x171401f40a9806a 0x2a445e85530246) (w 0x16c019852510d2 0x22b401a81331162 0x22f4235803e8067 0x16e09188a5115a)) (q (w 0x198c6a483890bb5 0x22ec3b184d30d42 0x15b4342869316de 0xcc45585d3006a) (w 0x65202dc05b0d9e 0x16c01a856d0246 0x1314350405b8b32 0x35e29185188153))) (q (q (w 0x22c401a856d00ae 0x17c2078c6bd00b6 0x1eb408a816d0072 0x48c02b8523035e) (w 0x22c42e980350ada 0x304437780f100b6 0xe601f805b1162 0x1eb45688a170b85)) (q (w 0x15b402b85230372 0x16640ca405b806a 0x104c656814481e3 0x15c02d85230372) (w 0x1bbc39a818e80af 0x4ce69e836c80b7 0x16c0a2c8bd0dc6 0x48c02b80350ada)))) (q (q (q (w 0x15c0ab833c80af 0x51202bc03f0246 0x255a02dc0350ada 0x16c37781458e6a) (w 0x48c01a856d00ae 0x35c361872a80af 0x21a434280f11162 0x15c424845d0576)) (q (w 0x15b409188a5007e 0xe430e88bb006a 0xce45680331156 0x2e434800b1091) (w 0x26aa01cc18b031a 0x13043e7810d164e 0x88412f40579176 0x353439a405b8cf2))) (q (q (w 0x101426e872700b6 0x1af402b83e10d8e 0x48c45286c309ea 0xd42b68033116a) (w 0x15e01a856d0a3a 0x13dc02b89c50785 0x15b428c80350ada 0x127429a4057806a)) (q (w 0x35dc424857700b7 0x22f437188bb02a6 0x16ac225854b0aa2 0x22b428388a7116e) (w 0x48c452818b0066 0x149429088b110d2 0xb520abc03500ae 0x32d442481ef0c02))))) (q (q (q (q (w 0x55c2cd88bb09b2 0x21a4456800f07c2 0x15c29285211162 0xa544104157806a) (w 0x177427f80ff020a 0x3fe4568cb50a02 0x166c07f84d11175 0x22c4434841d0baa)) (q (w 0xd402b85250a42 0x152c2a8857681ff 0x22dc07f85ab02db 0x62c2838035114e) (w 0x48c45285211162 0x15c456852510d2 0x43441240ff82ae 0x22f402d88bb02a6))) (q (q (w 0xcc45684a10896 0x22c44348123114a 0xd402b85250a42 0x1b3c02088bc80b7) (w 0x21a402d80ff0b6a 0x15c29085251162 0x15e09188a5115a 0x22b445e864d08d5)) (q (w 0x11cc14782f080b7 0x8fc6d780fb0332 0x22dc2bb8537199e 0x22942a987fb114e) (w 0x3fe45688bd0246 0x21a40c281170945 0x134c5ae87350b56 0x212402d80f501fe)))) (q (q (q (w 0x175445e85530632 0xcc28380350ada 0x22ac2cc8123114a 0x197a02dc8ad00ae) (w 0x134c37185ab030a 0x15c02d88ab1176 0x5b401a856d0066 0x141c01a88a7116e)) (q (w 0x17343a5405b915a 0x1b5459981c30d42 0x1b3c45d8af50c9a 0xd42558033116a) (w 0x15c455805b0986 0x5041ae89ea81ff 0x140403086fd01f6 0x21a4301842d0d62))) (q (q (w 0x18ac2d581850316 0x3fc45e85530daa 0x16c25584a50986 0xcc45a8035115a) (w 0x15c4558123114a 0x16d432685ee80b7 0x1bf437c835d0cc6 0xb8445e8123114a)) (q (w 0x15c019805b1162 0x22ec326886e81ff 0x1b5430185cd0942 0x70c1e384a50956) (w 0xcc45a862b006a 0x16d20a9c0571156 0x3fc27e8153025a 0x1ad435885cd078e)))))) (q (q (q (q (q (w 0x1b5431586030386 0x48c4528033116a 0xb8445e80571156 0x12ac456805b1162) (w 0x316a096c035094a 0x18ac01180310366 0x3ec29b8daf0ff6 0x52c2da809106a6)) (q (w 0x14cc27f864d199e 0x4b445d8a010256 0xd445388b70a0e 0xb8445e8123114a) (w 0xcc45a805b1162 0x8e02b88ab115a 0x21a451783b1170d 0x7bc35b80ef0046))) (q (q (w 0x198c07f85f30b9a 0x8fc0a583c7079e 0x14cc29b8ccf09fe 0x4b43268a010256) (w 0x22c417088bd0daa 0x229402b88ab00b6 0x141c01988b50246 0xd445688a7116e)) (q (w 0x122442385628047 0x48c452803188d6 0x158c001861d1162 0x22b401188af023e) (w 0xf1c0f785f28047 0x19b423784ff06ba 0xaec58986890cc6 0x229c45b8849021a)))) (q (q (q (w 0x280401185490ff6 0x22d43268121115a 0x208424e8567117a 0x22ec2bf84110762) (w 0x15942af80ab0ec6 0x22bc0d785230046 0x22bc0e888ab03f6 0x15942af80ab03f6)) (q (w 0x2ac445640338046 0x22bc2bf8956806b 0x15942af80ab0006 0x15e01185b7115a) (w 0x172c37e86db07f1 0x20840f785ed06a6 0x21a42e285b51bba 0xe4445680230a92))) (q (q (w 0x15fc01a80570822 0x157c0558003115e 0x15242b388bd0aca 0x15f445680330046) (w 0x168c15c88248067 0x1ec441684c30ce6 0x7643be87870e82 0xd0c07a838b0c3a)) (q (w 0x98436e86df08d6 0x2994084835d0baa 0x15c3598cec80af 0x229402bc35d04c2) (w 0x22b445388b70246 0x22c445580230a92 0x15b42f5405b8066 0x22ec39a81eb01ca))))) (q (q (q (q (w 0x1c041e386630bee 0x6ac1c885b5188a 0x22b445583191092 0x8c37788b10a92) (w 0x16c2e988690066 0x17dc0f585ea81df 0x15b41ca86ab0cc6 0x1cd426980e50b56)) (q (w 0xe442da88bb0ec6 0x22ac18c88490356 0x1bbc4588549115a 0x174c43480330046) (w 0x11d207ac0ef00b6 0xd4c07a803b091e 0x21240d5811701de 0x1524455805b0632))) (q (q (w 0xcc01186ef1162 0x39445d403b90d2 0x123c2f740e5915a 0x1c9c3608991092a) (w 0x3942b687350c9a 0x16d401183910076 0x22c437788ab00b6 0x129a01dc57d0066)) (q (w 0x64c3cf828f05e6 0x133466680350ff6 0x2d742da85ab0986 0x48c45285c50316) (w 0x175445388b70076 0xcc45880230a92 0x1e4201ac8ad1156 0xc642d58849030a)))) (q (q (q (w 0x164409188a50a92 0x15a405588bb09a6 0xcc45880230ac2 0x47c45788bd1156) (w 0x2a019c8ad006a 0x16ac45d84d9196a 0xcc01c80230a92 0x4a2005c8ad0b2a)) (q (w 0x140442480fb071a 0x15242d588bb09b2 0x51417988ad0046 0xcc2ca80390016) (w 0xc2005c3910b32 0x22bc2b1811f0c3a 0x2e2be88ad0016 0xc600581fb1161))) (q (q (w 0x8c2b2855f0155 0x22bc4c7800b1162 0xcc00588b10062 0xe2c22b8c448017) (w 0x12fa011c55306ba 0x8dc26e83630c96 0x148400585650abe 0x16042908d4b0b02)) (q (w 0x22f430f8c3a8063 0x434063817f116a 0xc426084ed043e 0x22ec00588b30a42) (w 0x8aa018c123114a 0x1aa4412829f0682 0x16a4658839f0d56 0x28743e740338316))))))) (q (q (q (q (q (q (w 0x152c45e8033021a 0x229c3b085ab0aa6 0x62c45d800b1166 0xc44588123114a) (w 0x13042388869115a 0x281434c8cc8806b 0x16cc2f687e7038e 0x140465a80fb0382)) (q (w 0x1b5421888a70b56 0x2c45988ad0b9e 0xe643488a50316 0x1f7c09883ff06d1) (w 0x298c3d987930382 0x1b5421880390a96 0x22cc45388b70b9e 0x2da420e85070016))) (q (q (w 0x21a4452818b115a 0x1a440784039893a 0x2c3b08039116a 0x48c01888b11176) (w 0x152c65a403988e2 0x127401c83850736 0x22b45b488a7116e 0xc4458818b1176)) (q (w 0x11c44348123114a 0x179414780368073 0xdcc3ff871d020e 0xee0c58353070a) (w 0xb2432e80eb1b91 0x15c401982b1021a 0x4dc28080470a96 0x41c206898301b6)))) (q (q (q (w 0x2c45988a7116e 0xce0c588ad083a 0x16a435084ab0f65 0x152c04285710e9a) (w 0x4dc2808047003e 0x42a00fcb690262 0x198c00f80fb0332 0x16cc6bb871b1092)) (q (w 0x1b8c01c85310076 0x107445988a7116e 0x1d8401988ad0316 0xc445880350016) (w 0x21a445d8123114a 0x281c3c6403988e2 0x2da4332844b1422 0x2ea42f6405b8316))) (q (q (w 0x198c00f80fb09fa 0x35dc2d385310e36 0xe42d9856d0b22 0x16c45e86e30076) (w 0x62c01a87610066 0x48c45280311162 0x2c45988a7116e 0x21a420e8507115a)) (q (w 0xe9200fc8bb08e2 0x179c20681d7004e 0xfb418a40318bc2 0xc42e680f30c26) (w 0x329c38d40318bc2 0x22ac45683850b66 0x202019c00b1166 0x1fb43a681c30902))))) (q (q (q (q (w 0xd608084690e76 0x18c41a683a5020e 0x134c214804b0cce 0x4240b440398c62) (w 0x34944588b670072 0x199445e86e30066 0x12e445388b70cc6 0x7c4558631115a)) (q (w 0x48c452800b1166 0x10a402580348067 0x134c1a68b670aa2 0x22c42c08082806b) (w 0x103445e8869006a 0x229445388b7090a 0x255445a8a470246 0x17841d2802701f6))) (q (q (w 0x22b425c80330bce 0x22cc00f88ab0c62 0x1a140df40358016 0x29042bc80310efa) (w 0x6cc08588bd1402 0x17444348cc11092 0x229432788a7116e 0x1ac44aa88b50246)) (q (w 0x9c07d8a470a92 0xcc2f385e1074a 0x22ac31888ad0972 0xd400588b3003e) (w 0xe142d985ec8063 0xc4458895f117a 0x71c1d280fb006a 0x12e445680330bce)))) (q (q (q (w 0x22cc00f88ab0c62 0xc5200fc8bb0016 0x158a018c42f093e 0x2e005801f0ec2) (w 0x1604396817f09b5 0x1574008401f8a42 0xce32085448023 0x24b201ac33b0015)) (q (w 0x22a426b8b59176a 0x24d442a8b3708be 0xee33c80148073 0x21d202dcd9b02e1) (w 0xd742a040838002 0x8dc05388728157 0x2dcc24e84c510f2 0xae4422879f13b2))) (q (q (w 0xb8c35186a10592 0x1422053c87f000a 0x31e1ab87fb09fa 0x7641fd86750611) (w 0x3963c0810908d2 0x21da077ca3d0569 0xfac47640838106 0x215400c885681e3)) (q (w 0x214c00b801481e7 0x14b41e988571ab2 0x614093818b030e 0x3d60c2853c802f) (w 0x2f41e8824d00b5 0x30405f8373068e 0x17c068405b955a 0x12c461f83471462)))))) (q (q (q (q (q (w 0x37c07380ad1b36 0x27c02d84630186 0x1f1c355800b0562 0x61407a893909a6) (w 0x5c19f863b0cc6 0x135c0ac405b883a 0x18ec69886a280bf 0x2d411640ad8cc6)) (q (w 0x2c04f85c701d2 0x1a843428a0a813f 0x198c04f84c10b5a 0x2b415882c5030a) (w 0x5c19f805b0a52 0x18ec02f8857083a 0x176200bc9430cc6 0x2a02dc93b00da))) (q (q (w 0x62c3e3833f0fd2 0x16c33d872d1272 0x250c31d805f10ae 0x5c384870f0e06) (w 0x79200bc1850cc6 0x1cbc128824f0d9e 0x16c25d853080b7 0x1fda02dc9430c7a)) (q (w 0x41c19f805f835a 0x1caa02dc92900b6 0x2382036ca8f184e 0x92c005409f866e) (w 0x17f424a8a18815b 0xca2068c5b3043a 0x18f400040df8c7a 0x3fe316800081eb)))) (q (q (q (w 0x2a084c6250001 0x91c005408d811a 0x43629184468217 0x45e48c8109123d) (w 0x60412e80bf0429 0x20c091c5950252 0xcac41782f3064e 0x6342e88845063a)) (q (w 0x181452b4083830a 0x21e40c282f30b12 0x2a32041c5d10106 0xcac190412b85e6) (w 0xca2095c2f30256 0x181409189391056 0xbcc0958859064e 0x20c0c58187030a))) (q (q (w 0x14602889188107 0xc6c22286b90601 0xa2405b81e902e6 0x7cc2e5811302a2) (w 0x22e43e2858902fa 0x20c0c280b785e6 0x21dc35c82328227 0x21d40f480010636)) (q (w 0xbc42d88dd71086 0x63442284530166 0xe4443c829d0ee6 0x48e2e5803d030a) (w 0x4615859500a1 0xdd449586b9012e 0x7a42b4848f0636 0x16c4438811b01a6))))) (q (q (q (q (w 0x114c059875f1ba6 0x61c0c58859128e 0xfbc01e85cb0246 0xbcc08988b90f8a) (w 0x2c01f81850722 0x1362e88083009a 0x14642b800310a9 0x3432041cb4f126d)) (q (w 0x201a069c3850b66 0xf3415141138dc6 0x209462f84ab0572 0x1794411857706aa) (w 0x4269818b0b52 0x118208dc63b020e 0x13fc6688427149e 0x246048854c8247))) (q (q (w 0x8b2095c11f11e9 0x6ac090412d8b02 0x5160cc82828243 0xaba0a5c23b023d) (w 0xcb408841538a46 0x55e32a880a8223 0xd2a012c6290049 0x6cc29e41598772)) (q (w 0x5b61ae842282d3 0x74a09dc6ad0275 0x18d401841878b1e 0x41608283d48063) (w 0x2a0c9c5cf0861 0xb6400541ab85ae 0x6fe0ef800a8373 0x2a0e0c1dd0015)))) (q (q (q (w 0xb7400541d185a2 0x75e322800a83a7 0x2a0eec6490015 0xcbc00541df8c8e) (w 0x7a619a800a83cb 0x2a0f5c2d30015 0x29400540a38146 0x26604c800a814b)) (q (w 0x2a04ac0950015 0xccc00540898112 0x7ee195800a83df 0x2a102c2050015) (w 0x834005420f841e 0x7860f0800a841b 0x2a0f3c1e70015 0x904005420b8416))) (q (q (w 0x8ae124800a8443 0x852005c2450015 0x85c0f84215842e 0x8b610b864e83e3) (w 0x185a10bc2170679 0x82c41c4233841a 0x9062058d54847f 0xeb4122c20506d5)) (q (w 0x362123c1e5064a 0x1e8c1df82cd0aaa 0x3f4049873d0e8e 0xd7404883650206) (w 0x2461db82930316 0x24e17981fb0641 0x3660f780a50215 0x3822085c1e5063d)))))))) (q (q (q (q (q (q (q (w 0xd92024c8170092 0xa6c0248dcf06aa 0x1b5407c87ef132e 0x3e65ff86f28093) (w 0x21920f1c1e3126d 0x23ea124c45d0366 0x4dc34482c1072a 0x107c21086a10d56)) (q (w 0x198c281896d079e 0x244c27580b50936 0x23bc22e886512a2 0x12341fb85010a92) (w 0x360a125c969024e 0x22404a883b09ee 0x16b464e802e849b 0x74c123424f89ca))) (q (q (w 0x38c3be41b18362 0x30b418585f904e6 0xbb42fc40e38d6a 0x27ea123c77f0e76) (w 0x124123878b01c6 0x21940d888ef07ae 0x4dc03a807b00d6 0x49c24689691226)) (q (w 0x13ac12740498daa 0x139c28e824d01d2 0x160c09481b90166 0x1240c2818b12a2) (w 0x219420e85fb057a 0x744515404988ba 0x25407440758356 0xa2204ac0af0372)))) (q (q (q (w 0x1b1413b40af8416 0x38e6f28c6d1bc6 0x146428f84370a5d 0x2f8429741b18bf6) (w 0x1b0c39586110a3a 0xa2406588ff0362 0x255c3988213156e 0x6042a38a4b01c6)) (q (w 0x147a065c19b0b26 0x32c19386cb1662 0x66c0aa8593005e 0x254407188851586) (w 0x16544b689570e62 0x60404a80c8805f 0x85c2dd84130782 0x146428f85bf096e))) (q (q (w 0x2b6c395814d01ae 0x1b2c17d8d3d1856 0x182443086bf0d92 0x20a064c325064e) (w 0xc841888217007e 0xfb420486c5124e 0x324106851f04ee 0x2afc4934083910a)) (q (w 0x1844162851d0a42 0x30ac56d872b02c6 0x7dc44280830d86 0x20e47780c9041a) (w 0x30ac395861119c1 0x147c308819482ab 0x20c0aa86c301ae 0x1a4c0ca40838192))))) (q (q (q (q (w 0x58e51285008193 0xf34523849911ed 0x5ec28f41b18c72 0x84e32f81810d86) (w 0x324a126c1970b2a 0xf8414c424f8416 0x834085425183ce 0x97e05f82148217)) (q (w 0xa2a054c6870151 0x762130c50700aa 0x9941858027804e 0x1dfc3ca835905d6) (w 0x6fe0df82208503 0xc32110c35b1c51 0xea2141c0fd05da 0x23e0a3809b011e))) (q (q (w 0x93a04dc20b18d9 0x814134414793b6 0x81619082f9064a 0x378a06fc0df129d) (w 0x2640df424f85f6 0xbec0a682890356 0x83435f86c90d96 0x6fe01a810b0136)) (q (w 0x1a82148c3590a11 0x10520abc11d02ae 0x1b246a1861503be 0x97413186930d8a) (w 0x6fc085809b041a 0x253a0dfc50701be 0x6fc14ac9490c4a 0xdc4e941bf8652)))) (q (q (q (w 0x906120866d04ca 0x1b1410682870e4d 0x814190832504ba 0xf4c39a80df03de) (w 0x2a7206fc1bf0a0e 0x2e841e941bf9792 0x71620b81c4850f 0x54e11c81530029)) (q (w 0x29ea14cc1bd0899 0x54349826903c2 0x10cc39486b90dd6 0x5214dc5d30e4e) (w 0xf8c2ce429d85ca 0xa720f6c67d03da 0x30412f429d8916 0xa862ca865e84bf))) (q (q (w 0x78405981b90519 0x19ec0f085f0851b 0x26414441e18d9e 0x1b8c150408d811a) (w 0xa8e0cb87350133 0xc840a482fb0119 0xa8c294819703de 0x7060e085b88547)) (q (w 0x71208dcccf0235 0x147436584b700ba 0x7162ca85190e56 0xa8c39a852f0dc6) (w 0x2da4083811a855f 0x23e448c89291922 0x1a9a08dc18b1286 0x2d741f9856f040e)))))) (q (q (q (q (q (w 0x4ac4b989171922 0x1bbc08d80190eb2 0x1d9c490411b8316 0xcfc145811b0257) (w 0xabc1e989c10237 0xa8e15187350162 0x16cc0fd83830381 0x1cd415181fb040a)) (q (w 0x81412e87b48383 0x63a0fdc1c103de 0x8160e081ef0b2a 0x3943c086b50bf1) (w 0xb8c4ec87991666 0x246402b893a81cb 0x8e00085530046 0x63c0a4856d155d))) (q (q (w 0xfcc269842d00c2 0x245c49789351252 0x2c409380050046 0x270415e82e703de) (w 0x37c49c40578162 0x814294805701bf 0x15e2e881c103f6 0x7040c7c59512ad)) (q (w 0x46e058811a8383 0x8e47c80231251 0x134c0c58ccb0271 0x24bc1f980dd1792) (w 0x448b88f510ea 0x46c07882bd0046 0xd4405889c10256 0x24c02b80b10382)))) (q (q (q (w 0x164c1f780148047 0x3c669781c480af 0x160406b81ef1a0d 0x33fc19c812c8237) (w 0xaf2095c6e30e5a 0xdc44b1412d91a6 0x5260f781488273 0x10bc214804b0101)) (q (w 0x1d3454c80c70d3e 0xae4164828101ca 0x6ec0028a3f04da 0x28041ae85411c5a) (w 0x12e288865e800b 0x2060d781ef0b12 0x92c02b40c78046 0x2214024824903c6))) (q (q (w 0x12600185990256 0x349424683a512b5 0x8c05880c70092 0x5a2024c0230272) (w 0x1174028872d0ace 0x1242968877057a 0x12606380230006 0x19b435a81f501c9)) (q (w 0x38b4148816d0616 0xfdc033412b86ba 0x19b409d87010152 0xfdc0314067956a) (w 0x39414080ed0eea 0xfdc4cc406386ba 0x7d423380a70d6a 0x404033806304aa))))) (q (q (q (q (w 0xd7471687eb0256 0x1dd40c840639402 0x88416482b90502 0x220c002806313a6) (w 0x1636a835d0376 0x1ec44168b3308c9 0x1ad40ec877d0f0e 0xc2c187855704ea)) (q (w 0x41c533816d0dea 0x38b40dd87eb000a 0x842002c6d506ba 0x142ea83cd07ca) (w 0x1a2c354400586ba 0x1ec43a084c50572 0xc3c13a81d90efa 0x280408383d702da))) (q (q (w 0x1fac4b0887d0742 0x12031c35d1c5a 0x392002c5990b02 0x4ac4e982210572) (w 0x389c500810707ae 0x1b54002894310ee 0xd740dd8e2d00c6 0x8c001804905ce)) (q (w 0x1605880c70fd6 0x1ad455a8b330855 0x38b4185830f0d66 0x12650087eb0376) (w 0x18e05486f70a01 0x1a840b7841f0a05 0x1bdc25682e308f6 0xd840318cb50a9e)))) (q (q (q (w 0x389c50082910092 0x1b540838d2511de 0x94c47388ed10da 0x31c3f5800511d2) (w 0x249a002c0b10046 0x12600189191a4a 0xec40d7808d0291 0xc48c8599135a)) (q (w 0xb8c1fd860280c7 0x9d446186b50566 0x5b4185830f0aae 0x41c1eb8a6719aa) (w 0x23c40dd806310e6 0xd7471689250156 0x12448f86d50162 0x24c011800511ba))) (q (q (w 0x1b0c0bd8d82800b 0x6742c0865f0302 0x20443a40498046 0x170c0c3834e80c7) (w 0x69c09d86fd0a92 0x215446989370b12 0x18c09385590a5a 0x24bc49483f30162)) (q (w 0x24da031c917126a 0x24c031835d11a6 0x14024802311be 0x16540d08212800b) (w 0x7440774023800a 0x1261d682b10356 0x1b8c25d837f075d 0x66c02540638e5e))))))) (q (q (q (q (q (q (w 0x1b140e2404b8b2a 0x14bc00281e50642 0x74401e40238046 0x66c1bb83ad0356) (w 0x72c011406783d2 0x2341044023800a 0x494280408d849e 0x2a603182bc814f)) (q (w 0x23443b8107014e 0x2c4000800503ca 0x23601185290046 0x10b403080351329) (w 0x18ac1f9892b09a6 0xb2c097826e806b 0xeec23f816f1476 0x15bc3a387a51bde))) (q (q (w 0x2e3403d81bf00d6 0x8401a887501ba 0x134c4b98627085a 0x24ac47a89310722) (w 0x24a449a862b07e6 0x14a40468917125e 0x860118231000a 0x7940d480750769)) (q (w 0x1401080238e62 0xa22002c00500ce 0x23c0878115028e 0x86002852503de) (w 0x91a01ac2c90b3d 0x21401b874d0436 0x4dc2f28105008e 0x211408383d71306)))) (q (q (q (w 0xa840c28199006a 0x141c029872b0d0a 0x1ae36a85950fd6 0x1ee42281990541) (w 0x1d4408280470109 0x41c4c18771026e 0x14c6b0807b0316 0x66442e408d8a0e)) (q (w 0x1cac34280350542 0x1ae2ca808d00d6 0x10c144820b135d 0xa0c0e38503078e) (w 0x60c5c1815102ba 0x184082804702b6 0x1cac09b82a119de 0x220c0ff818b1306))) (q (q (w 0x141c20e86e300d6 0x63a035c5950fd6 0x1ae035808d8e6a 0x10c11f89af0511) (w 0x140c1e3815b02ba 0x2e0c0758283038e 0x60c0308105008e 0x6146778983026e)) (q (w 0x1cd437182a10e56 0x21b40838595031e 0x1fac283800500d6 0xdb44a340438042) (w 0x220401b828f0436 0x60c0cc816110b2 0x1cac0c28cef0bca 0x63c39a86e30542))))) (q (q (q (q (w 0x253c36a83d70b2a 0x252447188790b4a 0x8428380530086 0xac18185f88087) (w 0x1ae28085030aa2 0xdb46a486950075 0x1b3c50e816102be 0x60c37185950e56)) (q (w 0x1654150872b19de 0x1041c9803b8dc6 0xa54482890104b2 0x5da010c0210086) (w 0x10e2908581033a 0x177c1ec82cf03b1 0xc3c281855704ea 0xd74533816d0376))) (q (q (w 0x10c010408f820e 0x1a1401a4021800a 0x16540cc872b10aa 0x1894021c6e30132) (w 0x24ac046892f126a 0x4a204cc02111be 0x219a053c185012a 0x287c053839f0562)) (q (w 0x13b429089c51bba 0x21d42c0855910aa 0x237c04c89350236 0x7a053c021000a) (w 0x29c1ae89370ace 0x26401088df000a 0xc840068140803f 0x3605281ef032e)))) (q (q (q (w 0x36a42f28293006d 0x62c08383d70ffe 0x449f800d10ee 0x1d3c08780ae801b) (w 0x2940f78141064a 0x173c07c4021832e 0xa0c280806b0a96 0x4140238b8305da)) (q (w 0x41c4c1813716d2 0xd5401088770316 0x24f449f800d06b6 0x107400089391286) (w 0x3611887eb000a 0x253c4a1846b023d 0xa2c235896280d7 0x96403586251292))) (q (q (w 0x21e2006c00d0c3a 0xf4c06f8951011e 0x3600f800c80d7 0x149c0d780a50291) (w 0x21dc047812c8133 0x14001841d0132 0x21b2006c01f001a 0x238c15e80210476)) (q (w 0x140068253081e 0x114c00a400d803e 0xa32010c19f092e 0x82c44640998cf6) (w 0x7bc0cb8141064a 0x22242d540a7814a 0x63426c86510b52 0x340538004815f)))))) (q (q (q (q (q (w 0x31e1fe83e88163 0xb04149803705d6 0x23d449887ff1b52 0x12a206ec935125e) (w 0x2642cb80c31036 0x3740c38353002a 0x35dc42a87cb0332 0x1449686cf126a)) (q (w 0xd2435b40998dc6 0x36a4160803705d6 0x62c2e7821b0ffe 0x21407e813681bb) (w 0x25ec3a88743015e 0x64c10d80dd09be 0x62c2e78bff01b6 0x1420e8099126a))) (q (q (w 0x24a4498892f11ea 0xd7406340858462 0xa4c136803705d6 0x2661db818b147e) (w 0x26433281930121 0xa4c13680371532 0x24dc1db818b147e 0x24ac0588875010a)) (q (w 0x24a449788f51262 0x7c118800d11be 0x171a040c081010b 0x1b940ce8091843e) (w 0x26639685670b12 0xa44185890d006d 0x2d40618256815f 0x2c60d380e901ce)))) (q (q (q (w 0x9a43958cef027d 0x2c40dc81eb147a 0x13b405181a7030e 0x16241ae855910aa) (w 0x24d40028099126e 0x3446f808110ea 0x24d200fc085003e 0x34497801f0c4a)) (q (w 0x152c44b400d8126 0x14e42ac868704f2 0x352200fc0350ca2 0x152c2bb84ab1786) (w 0x3ec6bf40818a92 0xa2c3128942810b 0xaac11540998032 0x1b8c3da872503a2))) (q (q (w 0x44c00a40c38e5e 0x1cbc25d86cf0472 0x25240848938818f 0x3960e98a9481bb) (w 0x8aa073c1e50095 0x74c05180e5048a 0xde459040e583ca 0x1b8c25d87b5075e)) (q (w 0x39c00640eb8e5e 0xaf4042825081cf 0x93c04d80c30512 0x22c06e81e5014a) (w 0x774073841d001a 0x3ac15e4085800a 0x21443b81071afe 0x3404580dd03ca))))) (q (q (q (q (w 0x39c0008005083a 0x1c041838500810b 0x4092866517be 0x4042893b0152) (w 0x22c07380dd03ca 0x216002841d001a 0x21040f380750159 0x794052824f0136)) (q (w 0x1d40a5890080eb 0x18743128259127a 0x3404580dd010a 0x1d60738005083a) (w 0x1d4039c00300e5 0x31a03ac00d01ce 0x1d40334085843a 0x1bc09b4075801a))) (q (q (w 0x1b8400e406f8262 0x1bc08180fd1c3e 0x29c43a81890a0a 0x24dc42a80e71252) (w 0x23d4498806301ca 0x24ac002841d0116 0x77400681e500ea 0x760068023000a)) (q (w 0x134438083530091 0xac0ac819b0aaa 0x22744b98cc9140e 0x12c49b89290cca) (w 0x24c449581e500c6 0x1074006808b0c4a 0x7449685cf000a 0x340118075125e)))) (q (q (q (w 0x16aa002c00d00ce 0x365b485a90102 0x270200ec0df10f1 0xae46e88ed0c76) (w 0x834024c1ef0649 0x1b8c298836c8097 0x12c031c46b110a 0x174c0eb87c91326)) (q (w 0x29dc1f682be80cf 0x14bc441887b09a6 0x834033804910e6 0x12443c4067800a) (w 0x19e002820d00ce 0x19c43689b50649 0x532033c005041a 0x174c36781e108b2))) (q (q (w 0x1be10681d70f92 0x14bc2ca8bb3064d 0x141068067024e 0xc940f7806280cf) (w 0x75c3e486150d22 0x21da031c20d0ba6 0x18c48e80010092 0x24ea00ec20d003a)) (q (w 0x15dc09981c3079a 0x15242a585510ada 0x1b8c5ae8c910c76 0xbfc47c893f1286) (w 0x62c020811f057a 0x280c4a74049824e 0x74024891b1272 0x7600280670056))))))))) (q (q (q (q (q (q (q (q (w 0x146414485bb0129 0x1afc36582fb029a 0x1f242c0820d064e 0x6cc2e981d709f6) (w 0x18ec14d82bb108a 0x12c2c088731106 0x75c30a8685036a 0x20a015c5d3041a)) (q (w 0x1bc01581d70926 0xae00e8581000a 0x18e08d8d251109 0xd742a0811b10f5) (w 0x7bc701406380c6 0x18c44140678a46 0x2474106858100ce 0xd743b6830a80c7))) (q (q (w 0x18c08388d30106 0x1410685810056 0x1dc436402b803a 0x1604033802b00c7) (w 0xae002820d003a 0x21dc0bf84930579 0xa419281ef0a5a 0x1c3488013001e)) (q (w 0x174c0eb8ac70c2a 0x1e0018005041a 0x21dc35f81ef0645 0x4466a87ab133e) (w 0xf3415e872d0886 0x18ec003893b0156 0xac12989191286 0x1400e8003041a)))) (q (q (q (w 0x8341008232800f 0x1c007c40903be 0xdcc3994013800a 0x29e42c780c90d96) (w 0x7840fc8531002a 0x11ac67582bd0dc6 0x1ac00281df0ba6 0x760098007083a)) (q (w 0x364115827b0b41 0x8340ef80a503de 0x400e88108053 0x1c014801310ee) (w 0x6e40a6402b800a 0x35dc349800b10ae 0x1b243658987038e 0x2e0c19382830d7e))) (q (q (w 0x4c43718061008e 0x103415e80db026e 0x250c49d808f0316 0x834000893911f2) (w 0x250a005c107000a 0x1da4020811f0432 0x1074015801d0016 0x4c002800703be)) (q (w 0x8ec014886c8017 0x2c471840f11de 0x2e00280070026 0x4e0028029000d) (w 0x6745f9827f0121 0x1b8c22180110b12 0x21dc04782bd0e5a 0x1c22d841d0026))))) (q (q (q (q (w 0x94c0058003000a 0x14003800b08b6 0x7941068324800f 0x1e003800b800a) (w 0x4608586c515a9 0x3a2003c0070125 0x4e0cc80b30372 0x104c107808918f9)) (q (w 0x24dc0378004803b 0x12c0024029800e 0x355c342813c8057 0xa0a020c9c9040e) (w 0x10b43508a9d0bbe 0x70c25284ab100a 0x14cc02086a70ab6 0x21d40c58b5d1922))) (q (q (w 0x24c4002820d0056 0x134c529892d11ea 0x1c4958935122e 0x3c00388df0052) (w 0x1bbc046400f800a 0x982007c00f0053 0x24a400285fb0056 0x9a020c007001e)) (q (w 0x2a6413282910cca 0x9b415c87870f3e 0xd740c58da90a0a 0x9c0158874804f) (w 0x3c4948041057a 0x24ac47a893111be 0x2e0058007126a 0xd3c04a400f91a6)))) (q (q (q (w 0x4a402282fb0512 0x21540d98327003a 0x4403b835d0ab2 0x83449a800b0b02) (w 0x24dc0158875000a 0x161a002c007001e 0x156442a81b30a5a 0x14005858906ba)) (q (w 0xac43a800f126e 0x4a2002c007126a 0x1427680a30026 0xd742ac88550b12) (w 0x3c49b89350016 0x16003802b10ea 0x1c002802311bd 0x1caa002c0930016))) (q (q (w 0x254c2b540078df6 0xca005c3210e56 0x11a45fc400f83fa 0xa82008c8970fda) (w 0x225a009c6e3032e 0x131c01b847b0436 0x16a41ad83550a96 0x1bbc17a839d0b4e)) (q (w 0x1fac162801900a6 0x2a00ec6d50c7a 0x85c2ca8007800e 0x1b8c1c880050026) (w 0x4e10b80068017 0x1a1c2a585510021 0x90c00786ab056a 0x3e16284d30fb6)))))) (q (q (q (q (q (w 0x5d407082a50179 0x51427480b507a2 0x740c688570142 0x15b400a853108ee) (w 0x65c24b865f0602 0x23e404c800f022e 0x1bbc3718053127a 0x3e00c8943000a)) (q (w 0x740cc856d0cbd 0x62c3768b6910ae 0x250c007833f020e 0x64005893d1272) (w 0x232005c0050dc6 0x7d401b400f8722 0x18f407a89df127a 0x3fc4a140118462))) (q (q (w 0x1ac436f801112c2 0xd0c37e81c90cb2 0x3c15e855306ba 0x372007c00b000a) (w 0x1cd4007894f031e 0x14ba005c3910016 0x1494009400f849a 0x1cac3428607001e)) (q (w 0x1b8c36a8ba10b2a 0x239a007c0050c7a 0x3e005800f1742 0x3c008c05b11c1) (w 0x3e002800b0032 0x440078ba111d9 0x3e00580050032 0x3c005808d11c1)))) (q (q (q (w 0x1a009c00501ea 0x661988de30d8a 0x165400c852f01e1 0x2744f340198026) (w 0x762ca85250342 0x2184011c0c10429 0xa8402b8181028a 0x1234376814f10ca)) (q (w 0x97c55b4027910a 0xa842c9818110c2 0x61464c814e8057 0x7401385530056) (w 0x2c00c8595000a 0x3da00cc013001e 0xbe469088ff06a6 0xcc46f18cd305d2))) (q (q (w 0x136415a401d835a 0x743628857058e 0x76002863d1bc6 0x154c00e823b10ed) (w 0x3d40078019057a 0xaa009c013000a 0x32d444140198b2a 0x44a1841d049a)) (q (w 0x18b4007896d0aa6 0x2c1d5800512c2 0xa1c471400f8026 0x238c0cd80188027) (w 0x253c06e80050016 0xaac10a400b801e 0x3e02e872b064e 0x66086873102a5))))) (q (q (q (q (w 0x9e2c0819d0055 0x852020c00b000a 0x60411e80458552 0xbd40c2865f10c2) (w 0x1cc4708943000a 0xaf41ae85890006 0xc03988e111a6 0x277a023c0410016)) (q (w 0x234c15e835d015e 0x11c43b810717f2 0x238417e862d127e 0x2c001894300e6) (w 0x2e00280410462 0x1af435f8277064d 0x1a1435186631a92 0x1065df86e3032a))) (q (q (w 0x3242c983730a62 0x18f400582c5032e 0x2f2023cbbf000a 0x12e298802107a2) (w 0x18fc0cf8181017e 0x32434286910d52 0x238c46e84d30e56 0x1431e800b008e)) (q (w 0x14c2023cbbf0dc6 0x2efc0ca80410d22 0x2c29f80468083 0x1a8c1b989f6808f) (w 0x14e34286930e3e 0x20a023c595008d 0x38c477405d8722 0x2c023859500ba)))) (q (q (q (w 0x176071808c808f 0x2c02385950dde 0x3241b98040808f 0xb1400585950722) (w 0xe4404680050c7a 0xc94365827680cf 0x2e8410b832100d7 0x23ba037c5950dc6)) (q (w 0x2c033806f005e 0x1462017c047000a 0x1654297851d06fa 0x1a44065801480cf) (w 0x1b0c365872b064e 0x19c204851f055a 0xbc3778595011a 0x52017c0470016))) (q (q (w 0x3ec13340478f96 0x2e44ac80678362 0x14c402b81f30266 0x14fc3488925032e) (w 0x142ca872b1a7a 0xbc4b686e30016 0x2c002896d00de 0x165402e406f805e)) (q (w 0x17603786ef0016 0x1bc02e81ff1afd 0xc9a017c02f129e 0x1b0c365805d82aa) (w 0x349400c858101ae 0x1aa00cc02f0016 0x85c035c3210d8a 0x1be00285810722))))))) (q (q (q (q (q (q (w 0x2c03781cb00c5 0x59a00cc019005e 0x19fc38d8a7d0d7e 0x4cc0f983731276) (w 0x1b8c18085310192 0x5e40b28142805f 0x6dc38d80c100c2 0x24ec2e986cf06da)) (q (w 0x5c07980b500ce 0x14a42698c910902 0x18f40cb82c51232 0x7e200bc0f51272) (w 0x50a031c5d30c86 0x80430a861b0872 0x29f411481f700c2 0xf44031893b039e))) (q (q (w 0x15b4029801706f6 0xc042988015005e 0x16c371800b092e 0x18f40088197058a) (w 0x5e00c800501ea 0x1b6c15a86431b85 0xd7449d86fd08d6 0xbe2a982c519b2)) (q (w 0xbc47085530039 0x1407a863d1272 0x640058017057a 0x14c41b6893a802f) (w 0xa3c14b840714fa 0x2fe465880370092 0x1b8c00882c507ae 0x1bb442b893f0016)))) (q (q (q (w 0x5c43b81071272 0x4600280f50032 0x21dc008823b0579 0x1407a8939002e) (w 0x183439540118032 0xc9c0ea859d002f 0x140c17481c7078e 0x761ae830b061e)) (q (w 0x130402880870161 0xbe31e8d530576 0x1cac36281ed0cc1 0x5cc13e802f0d0a) (w 0x2e433e801d01f6 0x1244470823704ae 0x7cc48c817d02a2 0x10fc49d85d3018a))) (q (q (w 0x234c15e818100e6 0x442c481a30016 0x7600c800501ea 0xc0402886b908a9) (w 0x24ec48c801d050a 0x68c03988d3087e 0x1400c80f50022 0x27bc6758256803b)) (q (w 0x124400e85270c86 0x234c21f893b0ba6 0x68c2c4800b00e6 0x6400280f50022) (w 0x167400b831e803b 0xf1c17481c703aa 0x140c185830f0cc6 0x10fc1ae816d1276))))) (q (q (q (q (w 0x41c2c48cff057a 0x238400e8877042e 0x1407a801100e6 0xeaa005c0190016) (w 0x18743208b1708d6 0xc000811f129e 0x1400c800b1286 0xd9a005c5d10007)) (q (w 0x1a8c13c8677084a 0xe741a0872b0d0a 0x4616282f516d2 0x442ea802d00f5) (w 0x35dc0058507009a 0xc2d980050c7a 0x14bc0e240118dc6 0x664148676802f))) (q (q (w 0x2dd41b3821b0f7a 0x26ac351847d04f2 0xe741a0872b0d0a 0x1b54162863d05ea) (w 0x1b8c002875b009a 0x165400889490006 0x19dc633834c8023 0x1a8c2638279112e)) (q (w 0x1ca200ec9ab1ba2 0x2da400e86850b2a 0x62c6d487a10baa 0x258c4898735005a) (w 0xb140088951110a 0x18f428380030722 0xa22008c00b000a 0x2cc3d38345012e)))) (q (q (q (w 0x5440d802f807a 0x2374426814f0f96 0x287426084d309b2 0x1b8c31e800d0bba) (w 0x14283802d0b66 0xc1cb88e911b2 0x5e0058016801b 0x5440d84e3005d)) (q (w 0x287400b86e30f96 0x6140c4884d0bba 0xb404286e3001a 0x14005825b0a0e) (w 0x4400980110006 0x3419b88ee801b 0x1c6a006c0030022 0x1a4435186630a62))) (q (q (w 0xd4c008c1950d0a 0xb141c8800d05ea 0xc2d980050c7a 0x5e001804d0dc6) (w 0x1400b83bd04b5 0x3400585070006 0x1b8c00840178b2a 0xb1417a83530722)) (q (w 0x142ca804d0c7a 0x4c00185b3001a 0xef44424011802e 0x2c006801112a2) (w 0x3600285070006 0xc00683370051 0x16d41c084ca801b 0x342c0802a8023)))))) (q (q (q (q (q (w 0xc00680b7000a 0x3a006c00d033a 0x16044df89fd0d86 0x220c01d802c801f) (w 0x34001894f0a0e 0x2e005808d000a 0xc00583bd0f05 0x14006894f0a0e)) (q (w 0x48a005c003066e 0x4d418a8031009e 0x4e03f83cd0876 0x4c4928521189d) (w 0xfc4b68959112a 0x243c02680271a4a 0x1604002859912ca 0xc00585d11106))) (q (q (w 0xcdc476400b801a 0x2e00680030016 0x2d743c784fd1be9 0x1f2c036400d89a6) (w 0x7437188570d0a 0xb1447c82bd003e 0x24f400681170baa 0x1431e80f51272)) (q (w 0xa3c008803c801b 0xd7c6bf803701f6 0xd045b482f3001a 0x21dc3d0802d05ea) (w 0x24e4162839d0ba2 0x1407a893f009a 0x4e07a809e801b 0x2418b85b30579)))) (q (q (q (w 0x21dc49d832d0222 0xe7c1de803f06a6 0x4c162804d001a 0x24e431e800305e6) (w 0x2600280f50016 0x1a40ed81630f09 0x1a8c11382230dee 0xdc14f829713ca)) (q (w 0x361a082c506be 0x1e8400680d30579 0xbd41ce85d110ee 0xb1449f88f90c7a) (w 0x3d403988e1009a 0x2c0048003000a 0x2c5c01f89608013 0x244a180010c5a))) (q (q (w 0x600280030016 0x4a432f83870081 0xbd442a81850b2a 0x1b8c162892b0d1a) (w 0x1400089350c7a 0x18f402189368007 0x260008005126a 0xd4c00485950081)) (q (w 0x24dc162892b0006 0x1400089350c7a 0x1a001c3910052 0x378c362833101c6) (w 0x2972004c595000f 0x24ac48b852f186a 0x32c117400b90ea 0x2c01580570812))))) (q (q (q (q (w 0x2449a85950336 0xc46f80050002 0x17400740038002 0x35c36186cb1a4a) (w 0x1e2c08523000e 0x160410b806b004d 0x1400180070722 0x27f426489108013)) (q (w 0x14844e5898f10aa 0x2b04113891700f2 0xbcc2c0832703ee 0x1c43a82c50012) (w 0x1449a80030c7a 0x72c46f40078002 0xe0018001000e 0x7c438b8a1301c1))) (q (q (w 0x97413180c500c2 0x1b3c2e9836d036e 0x248c0fb8200800f 0x1c496822d14fa) (w 0x48405a8971125e 0x324400a8855030a 0x2a442b685970902 0x1a1433185490e56)) (q (w 0x134c12187a9056a 0x24ac31e89170a52 0x24dc37180031252 0x140008935058a) (w 0x9c41aa85d6800f 0x194401a868d0746 0x12a004c63d031a 0x51405a84e90036)))) (q (q (q (w 0x67c22980a10042 0x24c4003800910aa 0x24dc4958005126a 0x17c46f40078002) (w 0x1e0008937000e 0xa440fb803301a9 0xdc2b68861039a 0xa7c39487250482)) (q (w 0x13bc16282430d0a 0xa22005c6d713be 0x9ec0b5837502a2 0x3841528e2504fa) (w 0x284274888d01d2 0x2c48b814507ba 0x21542298015016a 0x1cd44968197092e))) (q (q (w 0x24c41c88cd90012 0x24a4002892b126a 0x1bbc00081270006 0x3541854009800e) (w 0x1bdc03280710ada 0x32541138181056a 0x215459b8c9b09b2 0x1449589350c7a)) (q (w 0x49c00189290dae 0xc0463681f705d2 0x40d08de30d8a 0x334c286899c8017) (w 0x378c17482f90016 0x2446f83310342 0x1e0008003000e 0x9435184d10ced)))))))) (q (q (q (q (w 0xdc130829f0436 0xd6c1aa8937105a 0x62c6d48a3f090e 0x23d449882c51962) (w 0x2643a86d70c7a 0x21540d2837f0765 0x15b434b8d23054e 0x2efc64784bb0e5e)) (q (w 0x2446f887500aa 0xc494892b000e 0x2e0008005126a 0x11e2006c4870a09) (w 0x134c6c682030ade 0x10642ba8736801f 0x7341ed87d10e82 0x2a8455f8225056e))) (q (q (w 0x134c08e807f001e 0x55a007c3f507e6 0x3c3358e230d4a 0x29746fa80cd07e6) (w 0x5e2007c4d300fe 0xbec0a883270046 0x51420d83df0512 0x4e0c38453002a)) (q (w 0xc4c11382db16f1 0xc9c3e281f706d6 0x24d431e82fb02a2 0x5e0cd80050002) (w 0x2eec30783cb11fd 0x13a40cd8c4907be 0x125411a82248037 0x3a40b8831300c2)))) (q (q (q (w 0x1f1415881f706d6 0xbec0a88017064e 0x2d4274801b0512 0x24d431e83ef002a) (w 0x4c20387110002 0x245c00280030336 0x340c48855001e 0x2446f800b126e)) (q (w 0x24c400388750a56 0x24ac49a863d11ea 0x449486d7000a 0x262e880078006) (w 0x86c3de80190d45 0xd045ba8367053e 0x206c023892c8017 0x9e4139803d1126))) (q (w 0x6640c3800b04d6 0x215465886d70bf6 0x134449489311aee 0xd4c4ea84d3122e) (w 0x1b8c00385e31b52 0x62c31e8003126e 0x14162800910ea 0x2e000892b126a))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,85),(1,215),(2,40),(3,1835061),(4,1835161),(5,123153624653889),(8,1031422182813761588),(16,13691461777),(27,477416199010238508),(28,73749788127206153642123289),(30,11678351412),(34,1035919733113798697),(38,4362502177),(62,1031386441974095889),(93,101159096721428),(98,8523413693230765957263),(103,12953526324),(104,139101979811892),(140,15089999660526313381934),(246,1130529414310109317),(249,122057469034656),(267,864792843481686057),(322,15101190289),(324,9798992004),(332,9445746381770670088244),(334,140752992346316),(375,7674566190327542120583),(377,1466420),(378,508942496047636512),(411,1581108),(423,1013429776952729684),(467,8117414150535740702804),(513,1031444175261311109),(515,127007486189713),(538,139103053660244),(542,20771479608897131142536893335381155860),(552,81922609545268),(566,122610379243724),(587,1794201),(602,1044962122311213191),(605,16980238529),(606,972888031169290373),(636,1153027619291340945),(642,1010196855158174857030407831584),(707,1013431976445870225),(718,1130533264211607716),(744,1253428),(753,134698496589876),(766,139102986444852),(767,4612194985665198686249),(815,137454390329504),(832,9445602263833949503633),(904,127007083077767),(963,3350821),(993,468400752277233669),(1003,16779059393),(1072,2056358),(1101,15101075609),(1129,2072801),(1184,633893310382813301942974087313),(1205,5922721126019523290836145675747332),(1258,42041906573270440252408935167459459104),(1266,4612194985665198825513),(1297,121504424476732),(1311,562985691106377760),(1435,79170474745897),(1446,140752387948716),(1452,4169432557562009690129),(1503,16980361409),(1624,436884902143983641),(1625,1507367),(1644,4612194980714980483113),(1668,17181819105),(1705,4169459613797343305769),(1723,626473226744648405331644784657),(1748,436884902009765913),(1808,3837138962656239230993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2060365 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x101c2288435074d 0x245c005892f0e22 0xd4c42a89d509a6 0xb140c58da91aee) (w 0x18f400488751256 0x1c2f18005126a 0x2e00089370dc6 0x12ec068846d0bf9)) (q (w 0x1c00588df177e 0x25aa005c001126e 0x1f0c14f829713ca 0x10f41af87870232) (w 0x32c40c58da90a0a 0x237a006c63d058a 0x21d4005800d066e 0x24a449580070012))) (q (q (w 0x24c447a89350006 0x234c003c001000a 0x112004c001126e 0x60432f886100b2) (w 0xa24201849a8017 0xd3c05f85b70cfa 0x2cc2c382850042 0x31403e81f310aa)) (q (w 0x40018935122e 0x5f40a88181092e 0x1c2c4800b0ba6 0x12d4144400d800a) (w 0x174c29384bd0c86 0x7b405f8288801f 0x2d34393829d10aa 0x245c062800d00fa)))) (q (q (q (w 0x54400585d3001e 0x21d42c4817d0302 0x33644968a3f030a 0x449a8003000e) (w 0x237a005c0050012 0x21d4003800b1136 0xd7405d400b8002 0x360938391042e)) (q (w 0x340978cb3044d 0x49c1c882170c7a 0x1449a8009147e 0x288a006c0010016) (w 0xc39389410db6 0xe00387310012 0xc37583530d01 0xe00387310e4e))) (q (q (w 0x17242ce84410be1 0x24b42608663038e 0x1aa43518b59122e 0x1a1442a80390bfe) (w 0x342435c86c10006 0x1cc42c487d70352 0x2431e800d11be 0x140008935000e)) (q (w 0x13e2005c00b024e 0x237c3988b370562 0x1449a800b058a 0xa006c0070002) (w 0x237c59b81bd0b12 0x1449a800b058a 0xe000800d000e 0x2e00088750ba2))))) (q (q (q (w 0x4405982ef08a1 0x1e449684c110aa 0x89c4f28d5300c2 0xa3c14b829f007a) (w 0xd7c1ab8037033a 0xb1402682f5073a 0x1c004863d1262 0xbcc0058005126a)) (q (w 0x3882004c0030002 0xa640fb8855166e 0x237c39880cf063e 0x24d431e82f30012) (w 0xc00280070002 0x16 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h41 h44 h58 h60 h64 h75 h78 h79 h81 h91 h106 h120 h127 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2060365 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3742,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z960 u27 27),Z1788,Z2613⟩,⟨⟨Z162,Z3935,Z162,Z162⟩,(R u85 Z1106 85),(R u37 Z1911 37),(R Z2802 u120 120)⟩,⟨⟨Z469,Z4087,Z469,Z469⟩,Z1293,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R u79 (R Z775 u75 75) 79) u95 95),(R u78 Z1543 78),(R u127 Z2414 127),Z3491⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1010 u28 28) u148 148),Z1822,(R u60 Z2649 60)⟩,⟨⟨Z185,Z4013,Z185,Z185⟩,(R Z1154 u151 151),(R u37 Z1960 37),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z521,Z4108,Z521,Z521⟩,(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),Z2254,(R u127 Z3251 127)⟩,⟨(R u79 Z809 79),Z1645,Z2450,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3871,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1036,Z1858,(R u60 Z2667 60)⟩,⟨⟨(R u79 Z334 79),Z4036,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1197,Z2011,(R u121 Z2939 121)⟩,⟨⟨(R Z612 u75 75),Z4128,(R Z612 u75 75),(R Z612 u75 75)⟩,(R u21 Z1449 21),(R u101 Z2311 101),Z3323⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),Z2482,Z3604⟩⟩,⟨⟨⟨Z141,Z3913,Z141,Z141⟩,(R u85 Z1064 85),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z401,Z4069,Z401,Z401⟩,(R Z1231 u120 120),Z2042,(R Z3129 u63 63)⟩,⟨⟨(R u78 Z701 78),(R Z4150 u120 120),(R u78 Z701 78),(R u78 Z701 78)⟩,Z1518,(R u78 Z2365 78),Z3417⟩,⟨Z922,Z1754,(R (R Z2562 u58 58) u178 178),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3747,(R u1 Z11 1),(R u1 Z11 1)⟩,Z969,Z1799,(R Z2619 u179 179)⟩,⟨⟨Z173,Z3983,Z173,Z173⟩,(R u85 Z1111 85),(R u101 Z1933 101),Z2813⟩,⟨⟨Z479,Z4091,Z479,Z479⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2188,Z3195⟩,⟨Z795,Z1548,(R u127 (R u79 Z2418 79) 127),Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3814,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1015 u28 28) u148 148),(R (R Z1839 u44 44) u164 164),Z2654⟩,⟨⟨Z247,Z4021,Z247,Z247⟩,(R u85 Z1167 85),(R u37 Z1971 37),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z566,(R Z4114 u106 106),Z566,Z566⟩,(R u91 Z1421 91),(R (R Z2270 u106 106) u124 124),(R u127 (R (R Z3262 u95 95) u123 123) 127)⟩,⟨(R u79 Z813 79),Z1651,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3550⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3900,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1040,Z1865,Z2689⟩,⟨⟨(R Z349 u69 69),Z4040,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1202,Z2020,(R u121 Z2943 121)⟩,⟨⟨(R Z616 u75 75),Z4134,(R Z616 u75 75),(R Z616 u75 75)⟩,(R u21 Z1462 21),Z2329,Z3328⟩,⟨Z894,Z1723,Z2486,Z3610⟩⟩,⟨⟨⟨Z149,Z3922,Z149,Z149⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1892 101),Z2766⟩,⟨⟨Z405,Z4073,Z405,Z405⟩,Z1235,Z2050,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u78 Z707 78),Z4158,(R u78 Z707 78),(R u78 Z707 78)⟩,Z1527,(R u78 Z2375 78),Z3425⟩,⟨Z926,(R Z1762 u106 106),Z2574,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3753,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z980 91),Z1809,Z2639⟩,⟨⟨Z177,Z3993,Z177,Z177⟩,(R u21 Z1130 21),(R u101 Z1937 101),(R u127 Z2849 127)⟩,⟨⟨Z488,(R Z4096 u120 120),Z488,Z488⟩,Z1325,(R (R (R Z2194 u41 41) u44 44) u171 171),Z3204⟩,⟨(R (R Z799 u14 14) u15 15),Z1606,(R u127 Z2425 127),Z3505⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3820,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1021,Z1845,Z2659⟩,⟨⟨Z286,Z4025,Z286,Z286⟩,Z1182,(R u101 Z1986 101),(R u57 Z2923 57)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z4118 u106 106),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R u91 Z1426 91),Z2276,(R u127 Z3300 127)⟩,⟨(R u78 Z817 78),(R Z1655 u95 95),Z2469,Z3559⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3905,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1048 21),Z1869,Z2700⟩,⟨⟨(R Z375 u136 136),Z4044,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1213,Z2025,(R u121 Z2979 121)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4139,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,(R Z1496 u95 95),Z2340,Z3357⟩,⟨Z899,Z1728,Z2511,Z3632⟩⟩,⟨⟨⟨Z153,Z3927,Z153,Z153⟩,(R u21 Z1080 21),(R u101 Z1898 101),Z2771⟩,⟨⟨(R u1 Z420 1),Z4079,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1256 u27 27),(R Z2060 u120 120),Z3166⟩,⟨(R u78 Z721 78),Z1533,Z2387,Z3443⟩,⟨(R Z930 u81 81),Z1771,Z2589,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3757,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z990,Z1815,(R Z2645 u123 123)⟩,⟨⟨Z181,Z4001,Z181,Z181⟩,(R u21 Z1141 21),(R u101 Z1941 101),Z2862⟩,⟨⟨Z499,Z4104,Z499,Z499⟩,Z1338,(R (R Z2219 u75 75) u123 123),Z3208⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2435,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1026,Z1852,Z2663⟩,⟨⟨(R u78 Z293 78),Z4029,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1191,(R u101 Z1997 101),(R u121 Z2931 121)⟩,⟨⟨Z605,Z4124,Z605,Z605⟩,Z1434,(R (R Z2299 u41 41) u173 173),Z3318⟩,⟨Z821,(R u37 (R u1 Z1666 1) 37),Z2475,Z3599⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3909,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1057 21),(R u37 Z1878 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z382,Z4065,Z382,Z382⟩,Z1220,Z2031,(R u57 Z3013 57)⟩,⟨⟨(R u79 Z656 79),(R Z4144 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1507,(R Z2353 u14 14),Z3376⟩,⟨Z906,Z1735,Z2548,Z3639⟩⟩,⟨⟨⟨Z158,Z3931,Z158,Z158⟩,(R u21 Z1085 21),(R u37 Z1906 37),Z2796⟩,⟨⟨(R Z455 u75 75),Z4083,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u121 (R u91 Z1274 91) 121),(R u121 Z2109 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),Z1539,Z2409,Z3473⟩,⟨Z942,Z1782,Z2593,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3743,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z962 u27 27),Z1791,(R Z2615 u179 179)⟩,⟨⟨Z163,(R Z3936 u120 120),Z163,Z163⟩,(R u85 Z1107 85),(R u37 Z1913 37),(R Z2803 u120 120)⟩,⟨⟨Z473,Z4088,Z473,Z473⟩,Z1294,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3186⟩,⟨(R (R u79 (R Z776 u75 75) 79) u95 95),Z1544,(R u79 Z2415 79),Z3493⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1011 u28 28) u148 148),Z1828,Z2651⟩,⟨⟨Z186,Z4017,Z186,Z186⟩,(R u85 Z1156 85),(R u37 Z1961 37),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z4109,(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,(R (R u91 (R Z1391 u75 75) 91) u123 123),Z2256,(R u127 (R Z3258 u123 123) 127)⟩,⟨(R u79 Z810 79),Z1646,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3546⟩⟩,⟨⟨⟨Z87,Z3872,Z87,Z87⟩,Z1037,Z1859,Z2676⟩,⟨⟨(R u79 Z335 79),Z4037,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1199,Z2016,(R u121 Z2940 121)⟩,⟨⟨(R Z613 u75 75),(R Z4129 u120 120),(R Z613 u75 75),(R Z613 u75 75)⟩,(R u21 Z1452 21),(R u101 Z2317 101),Z3325⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),Z2483,Z3606⟩⟩,⟨⟨⟨Z146,(R Z3914 u120 120),Z146,Z146⟩,(R u85 Z1066 85),(R u101 Z1889 101),Z2753⟩,⟨⟨Z402,Z4070,Z402,Z402⟩,(R Z1232 u120 120),Z2044,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u78 Z702 78),Z4152,(R u78 Z702 78),(R u78 Z702 78)⟩,(R Z1521 u14 14),Z2369,Z3418⟩,⟨Z923,Z1757,(R (R Z2563 u58 58) u178 178),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3749,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u91 Z970 91),Z1800,Z2626⟩,⟨⟨Z174,Z3987,Z174,Z174⟩,(R u85 Z1112 85),(R u101 Z1934 101),Z2816⟩,⟨⟨(R Z480 u14 14),Z4092,(R Z480 u14 14),(R Z480 u14 14)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2191 u41 41) u44 44) u171 171),Z3197⟩,⟨Z796,(R (R (R Z1576 u15 15) u27 27) u63 63),(R u127 Z2420 127),Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1016,(R (R Z1842 u44 44) u164 164),(R u60 Z2655 60)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4022,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1168 85),(R u37 Z1972 37),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z567,(R Z4115 u106 106),Z567,Z567⟩,(R u91 Z1422 91),(R (R Z2272 u106 106) u124 124),(R u127 (R (R Z3263 u95 95) u123 123) 127)⟩,⟨(R u78 Z814 78),Z1652,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3553⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3901,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1041,Z1866,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨Z353,Z4041,Z353,Z353⟩,Z1203,Z2021,(R u121 Z2944 121)⟩,⟨⟨Z617,Z4135,Z617,Z617⟩,(R u21 Z1464 21),Z2330,Z3351⟩,⟨Z896,Z1724,Z2487,Z3611⟩⟩,⟨⟨⟨Z150,Z3923,Z150,Z150⟩,Z1076,(R u101 Z1894 101),Z2767⟩,⟨⟨Z406,Z4074,Z406,Z406⟩,(R u57 Z1242 57),Z2052,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u78 Z718 78),Z4159,(R u78 Z718 78),(R u78 Z718 78)⟩,(R u78 Z1529 78),(R Z2376 u106 106),Z3427⟩,⟨Z927,(R Z1763 u106 106),Z2586,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z982 91),Z1811,(R Z2641 u123 123)⟩,⟨⟨Z178,(R Z3995 u106 106),Z178,Z178⟩,(R u21 Z1131 21),(R u101 Z1938 101),(R u127 Z2850 127)⟩,⟨⟨(R u78 Z491 78),Z4099,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1335,Z2198,Z3205⟩,⟨(R (R Z800 u14 14) u15 15),Z1609,(R u79 Z2426 79),Z3506⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1022,Z1846,Z2660⟩,⟨⟨(R u78 Z287 78),Z4026,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1187,(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z4119 u106 106),(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R u91 Z1428 91),(R u37 Z2278 37),Z3306⟩,⟨(R u78 Z818 78),(R Z1656 u95 95),Z2471,Z3560⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3906,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1049 21),Z1870,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z376 u136 136),Z4045,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1214,Z2028,(R u121 Z2981 121)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4141,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,Z1500,Z2341,Z3359⟩,⟨Z901,Z1729,(R u121 Z2516 121),Z3633⟩⟩,⟨⟨⟨Z155,Z3928,Z155,Z155⟩,(R u21 Z1081 21),(R u101 Z1901 101),Z2776⟩,⟨⟨(R u65 Z441 65),Z4080,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 (R u91 Z1265 91) 121),(R Z2061 u120 120),Z3167⟩,⟨(R u78 Z723 78),(R u78 Z1536 78),(R Z2403 u63 63),Z3445⟩,⟨(R Z932 u81 81),Z1773,Z2590,Z3670⟩⟩⟩,⟨⟨⟨⟨Z35,Z3765,Z35,Z35⟩,Z992,Z1817,(R Z2646 u123 123)⟩,⟨⟨Z182,Z4003,Z182,Z182⟩,(R u21 Z1142 21),Z1957,Z2863⟩,⟨⟨(R u78 Z502 78),Z4105,(R u78 Z502 78),(R u78 Z502 78)⟩,Z1339,(R (R Z2220 u75 75) u123 123),Z3209⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2437,Z3522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1027,Z1853,(R u60 Z2664 60)⟩,⟨⟨(R Z296 u69 69),(R Z4030 u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1193,(R u101 Z1998 101),(R u121 Z2932 121)⟩,⟨⟨Z607,Z4125,Z607,Z607⟩,Z1437,(R u101 Z2304 101),Z3319⟩,⟨Z822,(R u37 (R u1 Z1672 1) 37),Z2478,Z3601⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3910,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z395,Z4066,Z395,Z395⟩,Z1222,Z2033,Z3105⟩,⟨⟨(R u78 Z698 78),Z4146,(R u78 Z698 78),(R u78 Z698 78)⟩,Z1511,(R Z2354 u14 14),Z3384⟩,⟨Z908,Z1737,Z2551,Z3641⟩⟩,⟨⟨⟨Z159,Z3932,Z159,Z159⟩,(R u85 Z1103 85),(R u37 Z1907 37),Z2797⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,(R u121 (R u91 Z1277 91) 121),(R Z2112 u106 106),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 (R Z772 u75 75) 79),(R u78 Z1540 78),(R u127 Z2411 127),Z3475⟩,⟨Z943,Z1784,Z2594,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3745,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u91 Z967 91),Z1796,(R Z2616 u179 179)⟩,⟨⟨Z164,Z3938,Z164,Z164⟩,(R u85 Z1108 85),(R u37 Z1915 37),Z2806⟩,⟨⟨Z474,Z4089,Z474,Z474⟩,Z1296,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3187⟩,⟨Z777,(R u78 Z1545 78),(R u127 Z2416 127),Z3495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3811,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1013 u28 28) u148 148),Z1831,(R u60 Z2652 60)⟩,⟨⟨Z187,Z4019,Z187,Z187⟩,(R u85 Z1158 85),(R u37 Z1969 37),(R Z2882 u184 184)⟩,⟨⟨(R (R Z538 u15 15) u27 27),(R Z4110 u120 120),(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),Z2258,(R u127 (R (R Z3259 u95 95) u123 123) 127)⟩,⟨(R u79 Z811 79),Z1647,(R (R Z2457 u44 44) u176 176),Z3547⟩⟩,⟨⟨⟨Z88,Z3895,Z88,Z88⟩,Z1038,Z1861,Z2677⟩,⟨⟨(R u79 Z343 79),Z4038,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1200,Z2017,(R u121 Z2941 121)⟩,⟨⟨(R Z614 u75 75),Z4131,(R Z614 u75 75),(R Z614 u75 75)⟩,(R u21 Z1456 21),(R u101 Z2320 101),Z3326⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),Z2484,Z3608⟩⟩,⟨⟨⟨Z147,Z3916,Z147,Z147⟩,(R u85 Z1068 85),(R u101 Z1890 101),Z2764⟩,⟨⟨Z403,Z4071,Z403,Z403⟩,(R Z1233 u120 120),Z2046,(R u121 Z3137 121)⟩,⟨⟨(R u78 Z703 78),(R Z4154 u120 120),(R u78 Z703 78),(R u78 Z703 78)⟩,(R Z1524 u14 14),(R u78 Z2370 78),Z3420⟩,⟨Z924,(R Z1759 u106 106),(R (R Z2565 u58 58) u178 178),Z3649⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3750,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z971 91),Z1801,Z2627⟩,⟨⟨Z175,Z3989,Z175,Z175⟩,Z1128,(R u101 Z1935 101),(R Z2830 u63 63)⟩,⟨⟨(R Z481 u14 14),Z4094,(R Z481 u14 14),(R Z481 u14 14)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2192 u41 41) u44 44) u171 171),Z3198⟩,⟨Z797,(R (R (R Z1578 u15 15) u27 27) u63 63),(R u79 Z2421 79),Z3501⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3817,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1017,(R (R Z1843 u44 44) u164 164),(R u60 Z2656 60)⟩,⟨⟨(R u78 Z284 78),(R Z4023 u106 106),(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1171 85),(R u37 Z1973 37),(R u57 Z2919 57)⟩,⟨⟨Z570,(R Z4116 u106 106),Z570,Z570⟩,(R u91 Z1423 91),(R (R Z2273 u106 106) u124 124),(R u127 Z3293 127)⟩,⟨(R u78 Z815 78),(R Z1653 u95 95),Z2466,Z3555⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3903,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1044 21),Z1867,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z369,Z4042,Z369,Z369⟩,Z1205,Z2022,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z4136,(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,(R Z1470 u157 157),Z2332,Z3352⟩,⟨Z897,Z1726,Z2488,Z3612⟩⟩,⟨⟨⟨Z151,Z3925,Z151,Z151⟩,(R u21 Z1077 21),(R u101 Z1895 101),Z2768⟩,⟨⟨(R u1 Z408 1),(R Z4075 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1245 57),Z2055,(R u121 Z3150 121)⟩,⟨⟨(R u78 Z719 78),(R Z4163 u120 120),(R u78 Z719 78),(R u78 Z719 78)⟩,Z1530,Z2382,Z3428⟩,⟨Z928,Z1765,Z2587,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3755,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z985 u81 81),Z1813,(R Z2642 u123 123)⟩,⟨⟨Z179,Z3997,Z179,Z179⟩,(R u21 Z1133 21),(R u101 Z1939 101),(R u127 Z2852 127)⟩,⟨⟨(R u78 Z496 78),Z4100,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1336,Z2201,Z3206⟩,⟨(R (R Z801 u14 14) u15 15),Z1620,(R u127 (R u79 Z2427 79) 127),Z3517⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1023,Z1848,(R u60 Z2661 60)⟩,⟨⟨(R u78 Z288 78),Z4027,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1188,(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z4120 u106 106) u120 120),(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1431,(R u37 Z2284 37),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u78 Z819 78),(R Z1657 u95 95),Z2472,Z3561⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3907 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1050 21),(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z378 u136 136),(R Z4046 u120 120),(R Z378 u136 136),(R Z378 u136 136)⟩,Z1216,Z2029,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4142,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,Z1501,Z2343,Z3372⟩,⟨Z903,Z1732,Z2541,Z3635⟩⟩,⟨⟨⟨Z156,(R Z3929 u106 106),Z156,Z156⟩,(R u21 Z1083 21),(R u101 (R Z1904 u69 69) 101),Z2777⟩,⟨⟨(R u65 Z449 65),(R Z4081 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1268 121),(R u121 Z2102 121),Z3168⟩,⟨(R u79 Z759 79),Z1537,(R (R Z2406 u15 15) u63 63),Z3470⟩,⟨(R Z934 u81 81),Z1774,Z2591,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3769,(R u1 Z37 1),(R u1 Z37 1)⟩,Z995,Z1818,Z2647⟩,⟨⟨Z183,Z4006,Z183,Z183⟩,(R u21 Z1143 21),Z1958,Z2869⟩,⟨⟨(R Z509 u106 106),Z4106,(R Z509 u106 106),(R Z509 u106 106)⟩,Z1340,(R (R Z2221 u75 75) u123 123),Z3210⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2439,Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1028,Z1854,(R u60 Z2665 60)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4032,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1194,(R u101 Z2000 101),(R u121 Z2933 121)⟩,⟨⟨Z610,Z4126,Z610,Z610⟩,(R Z1446 u124 124),(R u101 Z2307 101),Z3321⟩,⟨Z823,(R u37 (R u1 Z1678 1) 37),Z2479,Z3602⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3911,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1060 85),(R u37 Z1882 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z399,Z4067,Z399,Z399⟩,Z1225,Z2034,(R u57 Z3111 57)⟩,⟨⟨(R u78 Z699 78),Z4148,(R u78 Z699 78),(R u78 Z699 78)⟩,Z1513,Z2358,Z3412⟩,⟨Z920,Z1750,Z2557,Z3642⟩⟩,⟨⟨⟨Z160,Z3933,Z160,Z160⟩,(R u85 Z1104 85),(R u37 Z1908 37),Z2798⟩,⟨⟨Z462,Z4085,Z462,Z462⟩,(R u121 Z1280 121),Z2135,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R u79 (R Z773 u75 75) 79) u95 95),Z1541,(R u79 Z2412 79),Z3488⟩,⟨Z946,Z1785,Z2606,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R u1 Z9 1),(R u1 Z9 1)⟩,Z968,Z1797,(R Z2618 u179 179)⟩,⟨⟨Z172,Z3981,Z172,Z172⟩,(R u85 Z1109 85),(R u101 Z1932 101),Z2812⟩,⟨⟨Z475,Z4090,Z475,Z475⟩,Z1305,Z2170,Z3193⟩,⟨Z794,(R u78 Z1546 78),(R u79 Z2417 79),Z3496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1014 u28 28) u148 148),Z1834,Z2653⟩,⟨⟨Z191,Z4020,Z191,Z191⟩,(R u85 Z1159 85),(R u37 Z1970 37),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z565,Z4112,Z565,Z565⟩,(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),Z2267,(R u127 (R (R Z3260 u95 95) u123 123) 127)⟩,⟨(R u79 Z812 79),Z1650,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3548⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3898,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1039,Z1863,Z2683⟩,⟨⟨(R u79 Z346 79),(R Z4039 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1201,Z2019,(R u121 Z2942 121)⟩,⟨⟨(R Z615 u75 75),Z4133,(R Z615 u75 75),(R Z615 u75 75)⟩,(R u21 Z1458 21),Z2325,Z3327⟩,⟨Z883,Z1712,Z2485,Z3609⟩⟩,⟨⟨⟨Z148,Z3920,Z148,Z148⟩,(R u85 Z1073 85),(R u101 Z1891 101),Z2765⟩,⟨⟨Z404,Z4072,Z404,Z404⟩,(R Z1234 u120 120),Z2048,(R u121 Z3138 121)⟩,⟨⟨(R u78 Z704 78),(R Z4155 u120 120),(R u78 Z704 78),(R u78 Z704 78)⟩,(R Z1525 u14 14),(R u78 Z2371 78),Z3424⟩,⟨Z925,(R Z1760 u106 106),(R (R Z2567 u58 58) u178 178),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,Z1808,Z2630⟩,⟨⟨Z176,Z3990,Z176,Z176⟩,Z1129,(R u101 Z1936 101),(R Z2832 u63 63)⟩,⟨⟨(R u78 Z486 78),(R Z4095 u120 120),(R u78 Z486 78),(R u78 Z486 78)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2193 u41 41) u44 44) u171 171),Z3199⟩,⟨(R (R Z798 u14 14) u15 15),(R (R (R Z1579 u15 15) u27 27) u63 63),(R u127 (R u79 Z2424 79) 127),Z3503⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1020,(R (R Z1844 u44 44) u164 164),(R u60 Z2658 60)⟩,⟨⟨Z285,Z4024,Z285,Z285⟩,(R Z1180 u95 95),(R u101 Z1985 101),(R u57 Z2922 57)⟩,⟨⟨Z576,(R Z4117 u106 106),Z576,Z576⟩,(R u91 Z1425 91),(R (R Z2275 u106 106) u124 124),(R u127 Z3294 127)⟩,⟨(R u78 Z816 78),(R Z1654 u95 95),Z2467,Z3557⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3904,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1046 21),Z1868,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R Z374 u136 136),Z4043,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1206,Z2023,(R u121 Z2977 121)⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z4137 u120 120),(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,(R u85 Z1481 85),Z2335,Z3353⟩,⟨Z898,Z1727,(R u57 Z2490 57),Z3613⟩⟩,⟨⟨⟨Z152,Z3926,Z152,Z152⟩,(R u21 Z1078 21),(R u101 Z1896 101),Z2770⟩,⟨⟨(R u1 Z414 1),Z4077,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1254 57),(R Z2058 u120 120),Z3158⟩,⟨(R u78 Z720 78),(R u78 Z1532 78),Z2383,Z3430⟩,⟨Z929,Z1770,Z2588,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,Z1814,(R Z2644 u123 123)⟩,⟨⟨Z180,Z3999,Z180,Z180⟩,(R u21 Z1140 21),(R u101 Z1940 101),(R Z2855 u120 120)⟩,⟨⟨(R u78 Z497 78),(R Z4103 u106 106),(R u78 Z497 78),(R u78 Z497 78)⟩,Z1337,(R Z2217 u123 123),Z3207⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R Z1627 u28 28) u160 160),(R u127 (R u79 Z2428 79) 127),Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1024,Z1849,(R u60 Z2662 60)⟩,⟨⟨(R u78 Z290 78),Z4028,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1189,(R u101 Z1996 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u185 185)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z4122 u106 106),(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1432,(R u37 Z2290 37),Z3317⟩,⟨Z820,Z1659,Z2473,Z3598⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3908,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1052 21),(R u37 Z1875 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z379 u136 136),Z4048,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1219,Z2030,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u78 Z650 78),Z4143,(R u78 Z650 78),(R u78 Z650 78)⟩,Z1504,Z2346,Z3375⟩,⟨Z904,Z1734,Z2547,Z3637⟩⟩,⟨⟨⟨Z157,Z3930,Z157,Z157⟩,(R u21 Z1084 21),Z1905,Z2778⟩,⟨⟨(R u65 Z450 65),(R Z4082 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1271 121),(R u121 Z2106 121),Z3178⟩,⟨(R u79 Z765 79),(R u78 Z1538 78),(R (R Z2408 u15 15) u63 63),Z3471⟩,⟨Z936,Z1775,Z2592,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1001,Z1819,Z2648⟩,⟨⟨Z184,(R Z4009 u120 120),Z184,Z184⟩,(R u21 Z1144 21),(R u37 Z1959 37),Z2875⟩,⟨⟨Z516,Z4107,Z516,Z516⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R Z2222 u75 75) u123 123),(R u127 Z3245 127)⟩,⟨(R u79 Z808 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2444,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3870,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1033,Z1857,Z2666⟩,⟨⟨(R u79 Z331 79),Z4035,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1195,Z2009,(R u121 Z2934 121)⟩,⟨⟨Z611,Z4127,Z611,Z611⟩,Z1447,(R u101 Z2310 101),Z3322⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),Z2480,Z3603⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3912,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1062 85),(R u37 Z1885 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z400,(R Z4068 u106 106),Z400,Z400⟩,(R Z1230 u120 120),Z2035,(R u57 Z3112 57)⟩,⟨⟨(R u78 Z700 78),Z4149,(R u78 Z700 78),(R u78 Z700 78)⟩,Z1515,(R u78 Z2359 78),Z3415⟩,⟨Z921,Z1751,Z2560,Z3644⟩⟩,⟨⟨⟨Z161,Z3934,Z161,Z161⟩,(R u85 Z1105 85),(R u37 Z1910 37),Z2799⟩,⟨⟨Z463,Z4086,Z463,Z463⟩,Z1288,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R u79 Z774 79) u95 95),(R u78 Z1542 78),Z2413,Z3489⟩,⟨(R Z957 u27 27),Z1787,Z2610,Z3696⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
