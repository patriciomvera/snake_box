import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2080943 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087703092) (lf 57349) (lf 57349)) (lf 1433773) (lf 1646665) (lf 1071984270166999238)) (node (node (lf 13490069641) (lf 131955757547606) (lf 13490069641) (lf 13490069641)) (lf 132504104607919) (lf 14027448519) (lf 62129789829200)) (node (lf 118209782145159) (lf 12953526441) (lf 531476438915268630) (lf 17248821441)) (node (lf 99517413531813) (lf 141300197744817) (lf 14967070935) (lf 3318163))) (node (node (node (lf 4630585349) (lf 125356540198966) (lf 4630585349) (lf 4630585349)) (lf 11879686285) (lf 8560262142083443769540) (lf 1080992019110461608)) (node (lf 927837190414786694) (lf 3557187603) (lf 53331750363153) (lf 1007715)) (node (lf 972878685320413320) (lf 499771) (lf 123159866687688) (lf 3211543)) (node (lf 56628003282983) (lf 811075) (lf 141302345490653) (lf 3219847))) (node (node (node (lf 4764803079) (lf 13423370312) (lf 4764803079) (lf 4764803079)) (lf 4058562945784431820814) (lf 1794255) (lf 62129722662957)) (node (lf 7748434236364146507923) (lf 103915996881045) (lf 132506252353737) (lf 1728691)) (node (lf 999903581619536014) (lf 105565801316524) (lf 6510321755) (lf 3244331)) (node (lf 127005875298439) (lf 125907840344261) (lf 1859683) (lf 11274616867))) (node (node (node (lf 22541129293829) (lf 126457259802696) (lf 22541129293829) (lf 22541129293829)) (lf 62125695688721) (lf 14027432077) (lf 13503521126143666798638)) (node (lf 1252047976952643590) (lf 100617327796375) (lf 14698602707) (lf 7315628093)) (node (lf 123708011454609) (lf 12819325111) (lf 14832845004) (lf 3342661)) (node (lf 128104984289447) (lf 56630687883271) (lf 8707908163813707907236) (lf 100066832859176)))) (node (node (node (node (lf 286739) (lf 123157382692916) (lf 286739) (lf 286739)) (lf 1925295) (lf 43985364631620) (lf 1071983720075411622)) (node (node (lf 9887797121270329483268) (lf 15772418144) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030833321) (lf 16040714439) (lf 141303419363565)) (node (lf 12416458903) (lf 4094124083) (lf 122610110881943) (lf 3187075)) (node (lf 125906229469349) (lf 141300197728417) (lf 14967038159) (lf 3228003))) (node (node (node (lf 10000343173) (lf 131953610063926) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 8560262142083443769480) (lf 1925227)) (node (lf 97316511015049) (lf 12282405043) (lf 123709085573321) (lf 811059)) (node (lf 4093911061) (lf 4362575917) (lf 6376087635) (lf 3178789)) (node (lf 56628540203047) (lf 1859779) (lf 123709890961617) (lf 100065222246416))) (node (node (node (lf 10134560903) (lf 14362894422) (lf 10134560903) (lf 10134560903)) (lf 16040468655) (lf 1053962173398220994) (lf 7315693613)) (node (lf 46732801122323) (lf 9002839869819446395028) (lf 8855446076609906966728) (lf 974935)) (node (lf 6509830161) (lf 11732417495893935570990) (lf 53332555767885) (lf 3178801)) (node (lf 1035927981531652230) (lf 1026932878649893058) (lf 1053968771944571074) (lf 548899))) (node (node (node (lf 9740205138888510980100) (lf 14362001492) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 62126769446957) (lf 15906611405) (lf 132507192058031)) (node (lf 1237127) (lf 828762948696850582) (lf 51132995510293) (lf 67077457805372)) (node (lf 811043) (lf 1564855) (lf 53332690001999) (lf 3260743)) (node (lf 6789194545579406164104) (lf 118211393167559) (lf 1892455) (lf 109962437656616)))) (node (node (node (node (lf 1597573) (lf 15772057652) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 114912455614661) (lf 132506789404873)) (node (node (lf 94567664820356) (lf 131956697071716) (lf 94567664820356) (lf 94567664820356)) (lf 106114751733905) (lf 1712209) (lf 9445818464107210014896)) (node (lf 14563844233) (lf 12685107379) (lf 999917878962176150) (lf 3260675)) (node (lf 125905692565637) (lf 9445602264933595545776) (lf 53332690051105) (lf 3309933))) (node (node (node (lf 11074117765) (lf 12885590080) (lf 11074117765) (lf 11074117765)) (lf 8707709976289488437388) (lf 876623) (lf 1007723)) (node (lf 7674638256168252850312) (lf 12282388627) (lf 123709085573265) (lf 2007267)) (node (lf 6241624085) (lf 4094074925) (lf 14967087323) (lf 3309861)) (node (lf 100617059377319) (lf 55531042054213) (lf 141302345441489) (lf 9664364560))) (node (node (node (lf 13355835527) (lf 1925187) (lf 13355835527) (lf 13355835527)) (lf 12819226767) (lf 7315529805) (lf 132507057627309)) (node (lf 46732801122309) (lf 34638307680279) (lf 8855446076609906933904) (lf 7986667575)) (node (lf 1581217) (lf 1432179320012849198) (lf 6510321741) (lf 3162431)) (node (lf 26940786647049) (lf 1630279) (lf 59930162274341) (lf 14362001443))) (node (node (node (lf 13490004103) (lf 876628) (lf 13490004103) (lf 13490004103)) (lf 62125695639569) (lf 1695823) (lf 16040911023)) (node (lf 14429642887) (lf 101717107974313) (lf 50583239688212) (lf 16040845503)) (node (lf 29139809902597) (lf 35738356260897) (lf 123710025195735) (lf 3244363)) (node (lf 8560118009301034123400) (lf 127007083520135) (lf 531481387455791142) (lf 125355600674856)))) (node (node (node (node (lf 106662426886276) (lf 109963377180726) (lf 106662426886276) (lf 106662426886276)) (lf 7315234853) (lf 128107668906183) (lf 132506789388457)) (node (node (lf 113809185431687) (lf 16107044971) (lf 113809185431687) (lf 113809185431687)) (lf 8855234388183685070992) (lf 53331750395977) (lf 9445818463007429755056)) (node (lf 972865490509791368) (lf 35738222026805) (lf 123709622509769) (lf 3350935)) (node (lf 1026919682631049348) (lf 9445602263833815416992) (lf 53332622934048) (lf 3285391))) (node (node (node (lf 13221798021) (lf 126456722931776) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 1679555) (lf 2056427)) (node (lf 3422724115) (lf 32988906012708) (lf 114912724066449) (lf 2056403)) (node (lf 855771900466610318) (lf 106115557138605) (lf 14967070875) (lf 3309863)) (node (lf 127005875314855) (lf 55531042021381) (lf 9445746397716005191840) (lf 126453501706256))) (node (node (node (lf 7305658333200028598407) (lf 13422461000) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622121) (lf 7315628109) (lf 1067481769849749676)) (node (lf 1237015) (lf 531458844581576742) (lf 6107603027) (lf 2056411)) (node (lf 15101075617) (lf 12953575607) (lf 761941) (lf 3350935)) (node (lf 26391030824968) (lf 56630687899719) (lf 59380406452260) (lf 876579))) (node (node (node (lf 11342520453) (lf 125358687682646) (lf 11342520453) (lf 11342520453)) (lf 106114751783081) (lf 6375989319) (lf 62129856946257)) (node (lf 118209782145171) (lf 12416639145) (lf 531476438915366982) (lf 140753462083774)) (node (lf 55528894275589) (lf 35738289045536) (lf 15101321431) (lf 3293521)) (node (lf 385059) (lf 8486466157489772093634) (lf 131407277777063) (lf 131952670539816))))) (node (node (node (node (node (lf 286725) (lf 109963242962996) (lf 286725) (lf 286725)) (lf 1532077) (lf 44535120453701) (lf 1071984270166999206)) (node (node (lf 13490266249) (lf 125359358771296) (lf 13490266249) (lf 13490266249)) (lf 132503030849681) (lf 14966989007) (lf 62129789829168)) (node (lf 10805764245) (lf 864792845495992488) (lf 119311441748167) (lf 141303419248833)) (node (lf 95119098552453) (lf 106115557171377) (lf 14967070935) (lf 3342687))) (node (node (node (lf 2483200005) (lf 126456051843126) (lf 2483200005) (lf 2483200005)) (lf 15906250925) (lf 7969930299079227113608) (lf 1049465172316979368)) (node (lf 1187857) (lf 3959873587) (lf 62127843385361) (lf 1007699)) (node (lf 1269787) (lf 35738221977645) (lf 1794139) (lf 3277079)) (node (lf 30239321546759) (lf 1614019) (lf 123710025179345) (lf 9663963152))) (node (node (node (lf 2617434119) (lf 688195) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 1925327) (lf 7584194637)) (node (lf 1220629) (lf 6936804533563976614036) (lf 123709085524113) (lf 1126034062429536434)) (node (lf 999903581216882830) (lf 1564735) (lf 6241869909) (lf 3260715)) (node (lf 819750800968704134) (lf 112713432342661) (lf 6913040483) (lf 12080021539))) (node (node (node (lf 40134925950981) (lf 13422649416) (lf 40134925950981) (lf 40134925950981)) (lf 35737416605737) (lf 14832738501) (lf 13503516619794991923246)) (node (lf 1237139) (lf 105015642742935) (lf 14430134419) (lf 8188166236)) (node (lf 303139) (lf 12819325111) (lf 15034196172) (lf 3162439)) (node (lf 97318121808009) (lf 98530627489893313900199942) (lf 9003056068993060733092) (lf 105564391079976)))) (node (node (node (node (lf 9518817198302440767492) (lf 125356405981236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925307) (lf 40136872591368) (lf 132506789404901)) (node (node (lf 95117487743109) (lf 131956428636256) (lf 95117487743109) (lf 95117487743109)) (lf 106114751766673) (lf 13893165199) (lf 141303419363561)) (node (lf 10805747849) (lf 4228341787) (lf 118211661586583) (lf 3195139)) (node (lf 125905424130181) (lf 141300197695665) (lf 1827031) (lf 3309923))) (node (node (node (lf 11074084997) (lf 12885450816) (lf 11074084997) (lf 11074084997)) (lf 12684992653) (lf 8560262142083443753096) (lf 893035)) (node (lf 6493974569610265067656) (lf 12550840499) (lf 132505178595529) (lf 679987)) (node (lf 6241394709) (lf 4362575917) (lf 8255168603) (lf 3195173)) (node (lf 56628540137479) (lf 1613893) (lf 141302345474257) (lf 105562780467216))) (node (node (node (lf 11208302727) (lf 15033172035) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 1679437) (lf 110016382146554406048989228)) (node (lf 3556941829) (lf 9002857884217955877012) (lf 8265082710607389065360) (lf 974903)) (node (lf 6510092321) (lf 1432179870104240182) (lf 6510321749) (lf 3211569)) (node (lf 1384489) (lf 918844288368394372) (lf 1876069) (lf 1597475))) (node (node (node (lf 9731907719) (lf 15033172052) (lf 9731907719) (lf 9731907719)) (lf 62125695672337) (lf 14832738445) (lf 16175194319)) (node (lf 1499287) (lf 855785096552431766) (lf 50583239802948) (lf 7248511036)) (node (lf 1351717) (lf 1564847) (lf 12913153249393756520526) (lf 3342663)) (node (lf 8560118009301034123428) (lf 127007486189767) (lf 61029808365639) (lf 11274977320)))) (node (node (node (node (lf 1204359) (lf 131953475846196) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 119310502125765) (lf 132506789404841)) (node (node (lf 112161729937549) (lf 15435915366) (lf 112161729937549) (lf 112161729937549)) (lf 132504104607913) (lf 53331750412361) (lf 8892402629997261095088)) (node (lf 14563942537) (lf 12685107355) (lf 972895731106496662) (lf 3293443)) (node (lf 125906229436549) (lf 9445602264933595545760) (lf 53332689952801) (lf 3342701))) (node (node (node (lf 13221601413) (lf 117660629778496) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 876635) (lf 1941739)) (node (lf 7674638256168252833928) (lf 12550824083) (lf 132505178595473) (lf 2007251)) (node (lf 414364153214615564) (lf 499765) (lf 14832853203) (lf 3326245)) (node (lf 96218610196615) (lf 46734143692805) (lf 141302345441441) (lf 117657408552976))) (node (node (node (lf 11208417415) (lf 1925315) (lf 11208417415) (lf 11208417415)) (lf 16040583343) (lf 6241755205) (lf 130307497500845)) (node (lf 12147925139) (lf 30239992635415) (lf 8855446076609772716176) (lf 2056315)) (node (lf 1843361) (lf 106115691405495) (lf 794717) (lf 3211583)) (node (lf 26391030841380) (lf 47834058006599) (lf 59380406698052) (lf 15033172003))) (node (node (node (lf 110512261111943) (lf 1925204) (lf 110512261111943) (lf 110512261111943)) (lf 62126769446929) (lf 5436465223) (lf 16040714415)) (node (lf 14429905047) (lf 12416639157) (lf 1761367) (lf 140754267521246)) (node (lf 55528894308389) (lf 35738221944865) (lf 15101321435) (lf 3293515)) (node (lf 8560118009301034107016) (lf 127008023109831) (lf 531485236082032678) (lf 126455112319016)))) (node (node (node (node (lf 1089541) (lf 12214501430) (lf 1089541) (lf 1089541)) (lf 7315365933) (lf 119310502125705) (lf 128108474212521)) (node (node (lf 11745239183) (lf 16108052592) (lf 11745239183) (lf 11745239183)) (lf 1466419) (lf 62127843418185) (lf 1007735)) (node (lf 972878685320429716) (lf 4362575931) (lf 15101272279) (lf 3178761)) (node (lf 1368103) (lf 565315) (lf 436900847076114464) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 12885778496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243495) (lf 1794253) (lf 1941613)) (node (lf 3422740499) (lf 32988906012692) (lf 132506252353741) (lf 2056371)) (node (lf 999887088542466190) (lf 105565801365684) (lf 16846119067) (lf 3326247)) (node (lf 127004935774343) (lf 97926090784102505085681668) (lf 9445746397716005126304) (lf 9664552976))) (node (node (node (lf 1122313) (lf 117661166649416) (lf 1122313) (lf 1122313)) (lf 26941189333009) (lf 14027432133) (lf 1957999)) (node (lf 47832446984211) (lf 531458844581576726) (lf 5704933395) (lf 2056379)) (node (lf 12953329809) (lf 12953575607) (lf 761933) (lf 3178821)) (node (lf 97318121824421) (lf 47833655336967) (lf 128108474179749) (lf 1925155))) (node (node (node (lf 13490004101) (lf 126458199326806) (lf 13490004101) (lf 13490004101)) (lf 97318524493969) (lf 7449731143) (lf 62129856946225)) (node (lf 12282159239) (lf 106115288703145) (lf 423386199232135190) (lf 137454927200446)) (node (lf 88253503491431971867082756) (lf 35738154827808) (lf 15101321423) (lf 3211615)) (node (lf 483375) (lf 7896134315035445444742) (lf 128108608413863) (lf 100067638165556))))) (node (node (node (node (node (lf 155655) (lf 12080283700) (lf 155655) (lf 155655)) (lf 1925293) (lf 40136939708425) (lf 1044962122311188646)) (node (node (lf 7379454313395251101828) (lf 126458870415456) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751766697) (lf 16040730831) (lf 62129789599792)) (node (lf 14563860629) (lf 1531963) (lf 119311441748119) (lf 141303352131776)) (node (lf 125905692598437) (lf 106115557105825) (lf 1827035) (lf 3162467))) (node (node (node (lf 4630683653) (lf 12214689846) (lf 4630683653) (lf 4630683653)) (lf 12684992677) (lf 8560226109437932765320) (lf 1080992019110232232)) (node (lf 26940249612297) (lf 3691405331) (lf 62128917192721) (lf 1007667)) (node (lf 119859250946194) (lf 4362575925) (lf 6376104027) (lf 3293463)) (node (lf 56628540153895) (lf 1630403) (lf 141302345490649) (lf 92368640737296))) (node (node (node (lf 4764917767) (lf 1597524) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 1794243) (lf 7584194605)) (node (lf 3556941843) (lf 9002857885867424759972) (lf 132505178546321) (lf 16443547829)) (node (lf 1318945) (lf 35738356244535) (lf 6241869909) (lf 3309867)) (node (lf 1035927981531660455) (lf 125907571875973) (lf 106993846205060452603936802) (lf 12214255651))) (node (node (node (lf 40134926016521) (lf 15772221512) (lf 40134926016521) (lf 40134926016521)) (lf 26941055115281) (lf 15906480325) (lf 16175194343)) (node (lf 12282159251) (lf 855785096552530086) (lf 14698569875) (lf 8188166204)) (node (lf 319523) (lf 1564859) (lf 1826911) (lf 3211591)) (node (lf 128104984289445) (lf 98531217785703672605851654) (lf 9003074083391570215076) (lf 11274838056)))) (node (node (node (node (lf 1106053) (lf 126455917625396) (lf 1106053) (lf 1106053)) (lf 128655344124076) (lf 43985364631560) (lf 128108608659657)) (node (node (lf 112709673787525) (lf 15301697636) (lf 112709673787525) (lf 112709673787525)) (lf 132504104607917) (lf 16040845519) (lf 141303419314353)) (node (lf 12416458901) (lf 8254906427) (lf 122609976533143) (lf 3227907)) (node (lf 99517413499013) (lf 141300197630113) (lf 1827023) (lf 3342691))) (node (node (node (lf 13221568645) (lf 13087801408) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 647245) (lf 909419)) (node (lf 7674566190327676371080) (lf 12148170899) (lf 114912858284177) (lf 549504032302579762)) (node (lf 6241624097) (lf 532541) (lf 6376087579) (lf 3227941)) (node (lf 88859811084653856798556166) (lf 46734412161093) (lf 123709890896033) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 5436448837) (lf 132507057823949)) (node (lf 5704425477) (lf 9002857885867424645268) (lf 8855378520966094717072) (lf 7986798679)) (node (lf 53330676293649) (lf 1432179870104240174) (lf 6510321749) (lf 3277107)) (node (lf 26940786663461) (lf 1026930679425286276) (lf 59930162520133) (lf 13422362659))) (node (node (node (lf 110510650499207) (lf 15301640276) (lf 110510650499207) (lf 110510650499207)) (lf 35737416572945) (lf 15906480269) (lf 16175194287)) (node (lf 1761431) (lf 855784546461073558) (lf 50583239802900) (lf 17248936159)) (node (lf 29140078370853) (lf 1581121) (lf 1576312652513886286) (lf 3162443)) (node (lf 8560081976655523119240) (lf 127008023060679) (lf 531485236082262086) (lf 117659019165736)))) (node (node (node (node (lf 1597575) (lf 105565330604086) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 128106595147973) (lf 128108608430249)) (node (node (lf 112161729912964) (lf 15772467302) (lf 112161729912964) (lf 112161729912964)) (lf 132503030800529) (lf 62127843434569) (lf 9445818464107209818288)) (node (lf 14564139145) (lf 12819325083) (lf 999917878962077846) (lf 3318163)) (node (lf 810742502202318980) (lf 9445602264933595480224) (lf 53332622934096) (lf 3162479))) (node (node (node (lf 11074183301) (lf 123158187999296) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 12175328519692063703106) (lf 1958123)) (node (lf 1204243) (lf 1482805) (lf 123709085556937) (lf 2007219)) (node (lf 414364153214566412) (lf 499757) (lf 16846135515) (lf 3211559)) (node (lf 127005338443943) (lf 55530236715013) (lf 9445746397716005191888) (lf 123154966773776))) (node (node (node (lf 13355901063) (lf 16107044931) (lf 13355901063) (lf 13355901063)) (lf 16040452239) (lf 7315497029) (lf 1080994218402152620)) (node (lf 12147925125) (lf 34638307581975) (lf 1728595) (lf 1007707)) (node (lf 12953329809) (lf 12953575611) (lf 6241820749) (lf 3277119)) (node (lf 22542538801160) (lf 56630151028807) (lf 59380406698020) (lf 15301640227))) (node (node (node (lf 9731907717) (lf 16107044948) (lf 9731907717) (lf 9731907717)) (lf 91882494582086001678942224) (lf 6376005711) (lf 8855513644349823500462)) (node (lf 12282159251) (lf 106115288719529) (lf 52232641470487) (lf 140754267521214)) (node (lf 55528088969221) (lf 35738289143856) (lf 123710025162959) (lf 3342667)) (node (lf 385069) (lf 118211393151111) (lf 4353927053985891008550) (lf 11275165736)))) (node (node (node (node (lf 1409359877) (lf 117659958689846) (lf 1409359877) (lf 1409359877)) (lf 11879686309) (lf 128106595147913) (lf 132506789159081)) (node (lf 13892722831) (lf 3691421747) (lf 62128917192781) (lf 974931)) (node (lf 972878684649324680) (lf 4362575931) (lf 14564384969) (lf 3211529)) (node (lf 30239724216359) (lf 581699) (lf 53332622835744) (lf 3252619))) (node (node (node (lf 1105927) (lf 15772155968) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 1925325) (lf 7584194661)) (node (lf 10134659219) (lf 29140413874196) (lf 123709085556881) (lf 1859795)) (node (lf 999903581619568790) (lf 105565801365676) (lf 1810525) (lf 3162411)) (node (lf 127005875364007) (lf 97926681079912863791333380) (lf 9445746397715736690848) (lf 15771762704))) (node (node (node (lf 22541129293831) (lf 123158724870216) (lf 22541129293831) (lf 22541129293831)) (lf 62125695688745) (lf 14832771277) (lf 62129856897103)) (node (lf 47832446984199) (lf 531454995955236886) (lf 6107619411) (lf 16846119099)) (node (lf 15100813457) (lf 12953575599) (lf 123160135155916) (lf 3227973)) (node (lf 101716705222823) (lf 56629748359175) (lf 9003074085041039229124) (lf 16107044899))) (node (node (node (lf 110512261111941) (lf 14362173526) (lf 110512261111941) (lf 110512261111941)) (lf 132503030849705) (lf 7449862223) (lf 62129856716849)) (node (lf 14429642887) (lf 12953526453) (lf 531476438915366934) (lf 17248952545)) (node (lf 88255274378863047984037892) (lf 106115691421857) (lf 15101321423) (lf 3277151)) (node (lf 876603) (lf 8486430125394151096454) (lf 131407143526599) (lf 105565196386356))))) (node (node (node (node (node (lf 286727) (lf 117659824472116) (lf 286727) (lf 286727)) (lf 1532079) (lf 44535120437257) (lf 1071984270166769830)) (node (node (lf 1155085) (lf 15033262176) (lf 1155085) (lf 1155085)) (lf 97318390276241) (lf 14966972615) (lf 62129655382064)) (node (lf 10805764233) (lf 4228358203) (lf 122610110881991) (lf 3162371)) (node (lf 99517145063557) (lf 141300197728433) (lf 14967038159) (lf 3195235))) (node (node (node (lf 4630814725) (lf 15772074038) (lf 4630814725) (lf 4630814725)) (lf 11611185293) (lf 8560262138234951729288) (lf 1080992018976014504)) (node (lf 2951695242168969052172) (lf 92484965266054652776169490) (lf 101553901283135817486237712) (lf 811091)) (node (lf 4093861909) (lf 4362575925) (lf 8255152219) (lf 3326231)) (node (lf 56627600613383) (lf 1728707) (lf 123710025179297) (lf 98965710602256))) (node (node (node (lf 4765048839) (lf 14362001475) (lf 4765048839) (lf 4765048839)) (lf 11879702671) (lf 1925339) (lf 7315693645)) (node (lf 5704425491) (lf 9002857885867424759956) (lf 132506252353681) (lf 974951)) (node (lf 4362346513) (lf 35738356211759) (lf 761947) (lf 3326251)) (node (lf 1035923583082487942) (lf 125907840311429) (lf 15504023779) (lf 12885426211))) (node (node (node (lf 9740061023700435124228) (lf 131954818023496) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 62125695672361) (lf 13758931085) (lf 132507192058063)) (node (lf 14429642899) (lf 855785096552530070) (lf 51132995624981) (lf 8188035132)) (node (lf 417827) (lf 12819292335) (lf 53332690034775) (lf 3227975)) (node (lf 128104447385737) (lf 98531217821735768159698950) (lf 9003074085041038983332) (lf 13087604776)))) (node (node (node (node (lf 1204357) (lf 12080472116) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 43985364615176) (lf 128108608659625)) (node (node (lf 112711552868493) (lf 15772450916) (lf 112711552868493) (lf 112711552868493)) (lf 132503030833297) (lf 16040714383) (lf 9445818464107210014928)) (node (lf 14563942549) (lf 12819341499) (lf 999917878962176198) (lf 3252619)) (node (lf 125906229502117) (lf 7121298999747529801888) (lf 1843297) (lf 3178861))) (node (node (node (lf 10000375941) (lf 109964048269376) (lf 10000375941) (lf 10000375941)) (lf 15906218125) (lf 745549) (lf 876643)) (node (lf 7674638247921714299016) (lf 12550856883) (lf 132506252353743) (lf 2056437)) (node (lf 4093812749) (lf 4094074925) (lf 4501428942933745877018) (lf 3260709)) (node (lf 88859811120685952352403462) (lf 55530505183301) (lf 141302345474209) (lf 109960827043856))) (node (node (node (lf 11208351879) (lf 15302418532) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 6241787981) (lf 132507057823917)) (node (lf 5704687637) (lf 1499191) (lf 8855446076609906966672) (lf 7986798647)) (node (lf 1319057) (lf 1432179870104207406) (lf 6510321741) (lf 3309875)) (node (lf 22542605918217) (lf 1026932878448541828) (lf 55531981545509) (lf 688163))) (node (node (node (lf 11342520455) (lf 15435874388) (lf 11342520455) (lf 11342520455)) (lf 62126769446953) (lf 8707854109071898083468) (lf 16040911055)) (node (lf 12282159239) (lf 106115288719541) (lf 46734747664404) (lf 17248805055)) (node (lf 55528357437477) (lf 35738356260913) (lf 1576312102422495310) (lf 3195211)) (node (lf 8560118005452542083208) (lf 118210990497927) (lf 531485236082262054) (lf 123156577386536)))) (node (node (node (node (lf 1597587) (lf 13087719478) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 119311039013063) (lf 132506789388489)) (node (node (lf 9731956871) (lf 131956831289446) (lf 9731956871) (lf 9731956871)) (lf 132504104607889) (lf 62128917192783) (lf 9445818464106941382832)) (node (lf 828750302433935496) (lf 1548349) (lf 999917328870719638) (lf 3326211)) (node (lf 1026915284316102788) (lf 9445602264933327044768) (lf 436900847076114464) (lf 3211631))) (node (node (node (lf 13221666949) (lf 125357211287616) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 1695949) (lf 1925347)) (node (lf 1543675923) (lf 33538661720085) (lf 132505178579145) (lf 2056419)) (node (lf 12819030159) (lf 106115557187765) (lf 14832853147) (lf 3227943)) (node (lf 100616656707719) (lf 55531042086981) (lf 8302034753247350751392) (lf 125353990062096))) (node (node (node (lf 13356032135) (lf 16107724912) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 5167947789) (lf 1080994218401956012)) (node (lf 98966046916740) (lf 279253416822489110) (lf 5839167571) (lf 1007675)) (node (lf 15100813457) (lf 106115691372719) (lf 6241820749) (lf 3326271)) (node (lf 26391030841352) (lf 43435608825863) (lf 55531914428452) (lf 15435874339))) (node (node (node (lf 110510650499205) (lf 123159664394326) (lf 110510650499205) (lf 110510650499205)) (lf 91882494649641645491191824) (lf 7449747535) (lf 1974385)) (node (lf 14429642899) (lf 12953526455) (lf 52232641372183) (lf 140754267390142)) (node (lf 55528894341157) (lf 35738289143840) (lf 15101321431) (lf 3178833)) (node (lf 483373) (lf 127008023044231) (lf 131407277777095) (lf 15771959336)))) (node (node (node (node (lf 2483101701) (lf 123157516910646) (lf 2483101701) (lf 2483101701)) (lf 12685025453) (lf 128107668906181) (lf 1080992019110461640)) (node (lf 13892706439) (lf 3959857203) (lf 62128917192777) (lf 974899)) (node (lf 972878685320429704) (lf 4094124085) (lf 15101272265) (lf 3293453)) (node (lf 25841275035655) (lf 680003) (lf 53332488618016) (lf 3187075))) (node (node (node (lf 1543577607) (lf 131954281152576) (lf 1543577607) (lf 1543577607)) (lf 7449600047) (lf 1695939) (lf 62129722662989)) (node (lf 10403094675) (lf 32988905898004) (lf 132505178579089) (lf 1859763)) (node (lf 999903581619568782) (lf 103916332548268) (lf 53332555817045) (lf 3195179)) (node (lf 127005338427527) (lf 97926681115943859833552900) (lf 9445746396616225063072) (lf 131951059927056))) (node (node (node (lf 40134925950983) (lf 125357748158536) (lf 40134925950983) (lf 40134925950983)) (lf 62126769446959) (lf 15906513101) (lf 62129856897071)) (node (lf 1252030384766599174) (lf 531458844581478422) (lf 5839151123) (lf 8255152189)) (node (lf 15101075617) (lf 1581247) (lf 15034196186) (lf 3293509)) (node (lf 97318121824393) (lf 56630687948871) (lf 9003074085041039229092) (lf 98967321215016))) (node (node (node (lf 11342585993) (lf 15772336214) (lf 11342585993) (lf 11342585993)) (lf 106114751783057) (lf 6375989263) (lf 62129722499121)) (node (lf 14429905047) (lf 12416622761) (lf 531472590289027094) (lf 17248952513)) (node (lf 88255274414894044026257412) (lf 141300197744829) (lf 1843423) (lf 3293535)) (node (lf 10994736881380318609442) (lf 8486466157489704943750) (lf 131407143297191) (lf 12080144436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb3244ec3d909f1 0xb9a161c2c30d6a 0x135c27e42cd8552 0x1b8c35184ea913f) (w 0xd541ae820c9143 0x228e38085be86ab 0x13ee280869d09f5 0xb72280c5870a1d)) (q (w 0x13ea452c5f10d52 0x1ac42f348a787b2 0x1afc30145e18bc2 0x22a635c86f28bcf) (w 0x22ae34f86ab09f9 0x13b2456c29d05b5 0x3b428848af89ae 0x38c07480189163))) (q (q (w 0x15d41f485149167 0xac41578124916b 0x22e60a9811e916f 0x22ee17f82fd0fc5) (w 0x17b245ec151023d 0xc0445e48bf8b86 0x230e3d0876e9183 0x16e2462c35f0271)) (q (w 0xdac10648c78e02 0x21ac28f88589193 0x217428e88769197 0x146c28f885a919b) (w 0xda417548cd919a 0x234635385d6919f 0x2052469c36905cd 0x1f8246ac7e305f2)))) (q (q (q (w 0x235646a82f70602 0x181246bc1b90c09 0xfb428948d987da 0x23762bc851091b7) (w 0x20d2462c1511189 0x83246fc82f0a3e 0x23860c08189111e 0x37a471c3ef0a29)) (q (w 0x1c8407048e58e42 0x23a6142820c91cf 0x16fa475c87306a9 0xa7415e48ed8982) (w 0x1c5638a872491df 0x22ec3fe83010fbd 0x1d143c087728e4b 0xb1a478c1ff086a))) (q (q (w 0xfbc00c48f3855a 0x23de1a182e691eb 0x23e60a8835f072d 0x1d1e0ff87190e8d) (w 0x22c247dc6a90bad 0xbe43fd48b18b16 0xbcc3f048fd8fbe 0x10a247ec8fd05fe)) (q (w 0x1c9a47fc42708b6 0x87410647278e32 0x240e26b84ee9203 0x1ff2482c3630419) (w 0x23d2483c80902be 0x57c41848f5874a 0x57c419490990d6 0xa4c0f9490b90ee))))) (q (q (q (q (w 0x243e2b888e2921b 0x1452488c57f0281 0x1b0417449138af2 0x245e0a88116922b) (w 0x7fa48cc6ab09dd 0x15fc2de47458e8a 0x6ec0f8491b82a6 0x1194347491d8c2a)) (q (w 0xa140c081f2923f 0x248e14983969243 0x249607688491165 0x7c2459c8451165) (w 0x1baa493c61d0526 0x20408c49298c7a 0x166e0a4859a9257 0x24b61258243071d))) (q (q (w 0xae236ec6dd0d85 0x230c3cb492f8666 0x1e743864931886a 0x24d600587411267) (w 0x17742f182290cad 0x88c11481f2926f 0x24cc3b849398cae 0xae2499c4350016)) (q (w 0x1e743b8493b853a 0x24fe35085d4927b 0xb624a0c317058d 0x1c6438b4943853a) (w 0x1c6635385d28e2f 0x894106494589d6 0xb3416482c706c2 0xabc36142258552)))) (q (q (q (w 0x251e1d585dc86c3 0x8324a4c17303a5 0x33c276494b855e 0x5cc2eb494d8a9a) (w 0x20dc1d8882e929f 0x254e36884f892a3 0x254a4aac3170729 0x1944224495389ae)) (q (w 0xe9434b86910902 0x1a5c111868e92af 0x256e347865912b3 0xdea4aec6db0419) (w 0x1914372495f864e 0x258e1d884ea92c3 0x1b8a4b2c4910b3d 0x1c3400549678c76))) (q (q (w 0x90c1c8470d8e1e 0xec4405470f8496 0xc9c37349699006 0x20841d8881892d7) (w 0x25be22a86e292db 0x25c60de894b05cd 0xb124b9c0c309e1 0x12843d349758552)) (q (w 0x25e60da820c92ef 0x7fa4bdc49f0819 0x1a9415d4935926a 0x10224b5c96b064e) (w 0x1d040ff497d893e 0x25fe35482d88e83 0x260627686a30dc5 0x10d24c1c6a10ba5)))))) (q (q (q (q (q (w 0xcdc10647718ee2 0x261e35186e6930b 0x159437d498989d6 0x263648c82bc9317) (w 0x263e24f84a50f5d 0x2a4c8c54909d5 0x13b2383c7090e0e 0x15342cc47098a9a)) (q (w 0x265606c84fa9327 0x1bea4aec63912b9 0x266636c89978b0a 0xe3a4cdc5650b31) (w 0x1a7c16b499d82aa 0xb7e1a182d785be 0x49234fc29d05b9 0x1aac27f499f817e))) (q (q (w 0x268e1b486fa9343 0x1b9a4d2c17303a9 0x26a615d89a78d4a 0xb9a4d5c5650a21) (w 0x3640a049ad8536 0x26c61b286fa935f 0x2c24d9c1450b39 0x135c4a649b580fe)) (q (w 0x26e606782ba936f 0x30c27649bb8666 0x26fe4a884ea937b 0x1b924e0c63d0dc5) (w 0x1dea4e1c6450662 0x230e2b784351186 0x2824d8c6db1361 0x20c09049c5849a)))) (q (q (q (w 0x272606c84fe938f 0x26124e5c6a309f1 0xa544da49858672 0xcec1018340936b) (w 0x14f40a285ba8677 0x27362ac86e68683 0x273e15e86a90ba9 0x274634b845f0d21)) (q (w 0x13fc4e9c6a70bd9 0xe4c13f898493ab 0xa2c1aa49d7872e 0x2c24ecc3930732) (w 0x156427649db8136 0x277e338820c93bb 0xe4c124821f0531 0x15d428749e1872e))) (q (q (w 0x13842b8850e93c7 0x3e4271851293cb 0xec446884ee93cf 0xe6410e82c293d3) (w 0x1a542fc869893d7 0xd6c2bb86f693db 0x27c62bf86f693df 0xba24f9c3ab0bc9)) (q (w 0xb0a4fac05500ae 0x15842da49f782d6 0x27ee35385f093f3 0x71a4fec5c70c05) (w 0x245417389ff8496 0x27d44ff4a018d82 0x3cc28982e905ce 0x280e140839693ff))))) (q (q (q (q (w 0x16f2502c6a10bd9 0x71a503c4af0aea 0xb94173824301de 0x282e31e86e49413) (w 0xd6c37a85f905c9 0x47c014811a941b 0x2846251840e941f 0xe62509c243072d)) (q (w 0xd741aa89850516 0xa341064a1593ae 0xe4c1cc835306ae 0x28664fd84fe942f) (w 0xb9250dc3ab0845 0xac1614a1d86b6 0x15dc28740298052 0x28862ff86fa943f))) (q (q (w 0x27ba511c0c313ed 0x14c0e149ef8e02 0x22ba512c24b05c6 0xaa450e4a278ab2) (w 0x28ae1ec84fe9453 0x1812480c2451201 0x1b2444f4a2d809a 0x28c63048624945f)) (q (w 0xb124edc38713b5 0xb22519c6b10d7e 0x25251ac6b10d7e 0x1c5c0054a3788da) (w 0x28e6032840e8e2f 0x1a1a51dc2811309 0x284c1724a3d8946 0x7041744a3f86ae)))) (q (q (q (w 0xe5c1ab89849483 0xf642f94a438732 0x291e04b80b0948b 0xb22482c3671209) (w 0x1bd2524c6c50326 0x93c1724a4b8cb6 0xb3412582e8949b 0x18ec34a4a4f8552)) (q (w 0x294e2e185ee94a3 0x27da52ac3f10851 0x196c37d49f7862e 0x20e252cc34314af) (w 0x90c1754a5b87b2 0x297e48282cc94bb 0xb32530c5c30be1 0x257437a4a6386b6))) (q (q (w 0x1ec4138887494cb 0x219c13887ae94cf 0x29ae124895c94d3 0x2772536c51f1005) (w 0x81c19f4a6f819e 0x1aec37a4a718402 0x29d62e3860094e7 0x29761ab8a5d072d)) (q (w 0x257253bc35905d5 0x29e637c86f70cda 0x1b4c16d83430ded 0x24f43ae4a7b8d4a) (w 0x190c49ec3bd086a 0x3ac4694a7d8c7a 0x232453c4a7f8552 0x285a464c6651362))))))) (q (q (q (q (q (q (w 0xe6251dca431476 0x1792521c339051a 0xd9437b4a818d6e 0x2712541c95d041a) (w 0xe941ff49c5809e 0x19d631a867487ff 0xff21fcc3a507f1 0xea42e443fd874a)) (q (w 0xfee1d283fa8b93 0xf3a1e4c3a30791 0xe8c1e543cf8746 0xf361d183cc8797) (w 0x195a45ac5191169 0x18cc32a46578c66 0x196631986588cab 0x29fa531c2ef14c5))) (q (q (w 0x18ac3254a7f85e6 0x6be0b281ae8c97 0xa9a0d6c1650359 0xe6c1df42a782ce) (w 0xef61cd83bc877f 0xf9a1f1c39d07c5 0xe741f243e7873a 0x5ee0b1817a87cb)) (q (w 0xeea330c62d0cc1 0x18b433143bb8736 0x171631785c48cc7 0x5fa0bec16302f9) (w 0x1cc48e417f82c6 0x248617d8920923b 0x255a44ec6cd1139 0x18cc49c4957840a)))) (q (q (q (w 0x29f63158a7c9273 0x89234dc69b14f5 0x1b345154225949e 0x1c4e389800a9457) (w 0x2a385c70b0015 0x1cf40ff400b8e22 0x1cf639f81fe8e23 0xa9a0ffc74303fd)) (q (w 0x1d3c153473f8e9a 0x1d0e3b68434854f 0x10d23a6c76f0869 0x1dd421a474f8ee6) (w 0x1db63c485c4886b 0x17123b7c78d0b89 0x1e2c2e247738f0e 0x17163c285c48eeb))) (q (q (w 0x1d8a3a8c79f0ea1 0x1e7c3ca47638f3e 0x1c463cf87108f0b 0x17123a1c79f0e85) (w 0x1e8439545c58f3e 0x1c2e3d0870a8e57 0x1d3239ec7a10e79 0x1e843b9474d8f42)) (q (w 0x1cb63ce872c8ee7 0x1d7239bc79d0e6d 0x1e743b3475d8f3a 0x1db63ce876c8ecf) (w 0x1da2397c7990e5d 0x1e6400547698f32 0x7fe3cc81fe8017 0x1d7a38fc7810e3d))))) (q (q (q (q (w 0x1e043bc475f8f02 0x1dfe3c0877e8ef3 0x1d3a389c7810e25 0x1d643ab474f8f02) (w 0x1cce3ac87328eaf 0x6239dc7590e75 0x10fc00c475990a6 0xe9e1d38018887f)) (q (w 0x621d1c3a30031 0xe9400c47818f96 0xea61d48018874b 0x6221cc4390031) (w 0x1f9c00c4445888a 0x1e2642780188f0f 0x623c5c8410031 0x20b400c478d908a))) (q (q (w 0x1e6642b80188f2b 0x623cec8490031 0x213400c479f902e 0x1f2e40080188f43) (w 0x112200cc7ad0031 0x442244017802e 0x5600a84488023 0x1dd2224c1690edd)) (q (w 0x5a42e2476f82d2 0x1dce0b487728b8b 0xbaa3b6c1690ed9 0xe6c53e477592e2) (w 0x1f9e0b989ce8f5b 0x2006375863b0bc9 0x205e0b988fb0571 0x20b6150829f1269)))) (q (q (q (w 0x185c26083c50855 0x193425d868e9083 0x7bc10e8198908b 0x6660dd8615123a) (w 0xb22424c29d0575 0xb9a426c189055a 0x18f451e484f920a 0x10a242bc27310a7)) (q (w 0x1c3247dc4c10c3a 0x13f427d84df07b6 0x273e139837892e3 0x29ee2bd84af0b69) (w 0x7bc17283631201 0x199430985e703e2 0x6e43014a7d8372 0x87c5354a858cca))) (q (q (w 0xe4c37b8a6b8df2 0x2a1e2c5835f072e 0x1a94544c1730571 0xd41624a8b9416) (w 0x175435086e2951b 0x136c26c8932951f 0x2a4624f840e9267 0x175a549c49d0b3d)) (q (w 0x1a9c1618a9582d6 0x2a5e27884eb0186 0xaea54cc5650a2d 0x69c49a49199232) (w 0x66c0e941a18342 0x9fc1064a9b82d6 0x6942f7427f8516 0x125c24e84348517)))))) (q (q (q (q (q (w 0x2a7e0d28a52953b 0x2a8601b8463079d 0x2a8e32d85650de5 0xdea552c35f0729) (w 0x18b43414aa784de 0x58c0e94aa98c56 0xfb43044aab82ca 0x2abe15282da955b)) (q (w 0x3fc558c35905cd 0x13aa559c2a905de 0x7ec1a74ab58a7e 0xbbc4ba41fb8696) (w 0xd3e35582da8697 0x2a4a4bac58b0df5 0xca41bd4a938a92 0x2ae60d285f0956f))) (q (q (w 0x1e5255dc3e90a01 0x2af60088015002e 0x291a55fc1a305b9 0xbbc1734a4780da) (w 0x2b0e2a6859e9583 0x58c0b485d50fa9 0x2b1e23e8680958b 0x174a471c0fd11c5)) (q (w 0x18c43724ac98c7a 0x152c5474acb8c56 0x58c3ea8acd8c7a 0x2b462a98a8e959f) (w 0x1d52569c6d51539 0x2b56183834d03fe 0x1b8a56bc35b0df5 0xa8c3564ad98c62)))) (q (q (q (w 0x2b762c4851495b7 0xc8456fc6d70dcd 0xe7c1cd84ea95c3 0x2a9637f8aa495c7) (w 0x9de13b87110e91 0x1d2625387430eed 0x29e23bbc62f0ba9 0xbbc1ad83910672)) (q (w 0x8d416b4ae58dfe 0x8dc16c4ae7846e 0x2b663158ad895d3 0x2bae0b2816303a9) (w 0x2512576c2130dd5 0x2b7a577c647076e 0x5545524adf863a 0x2bce19686e695e3))) (q (q (w 0x294a57ac0450be1 0x175257bc239046a 0x11f42f64af98b86 0x10c57a4afb88f2) (w 0x2bf62c586f695eb 0xb621ddc44d0775 0xc341a64aff8686 0x2c0e33286969603)) (q (w 0x1be2582c5c30ba5 0xfb43004b078cca 0x2c2e33286111613 0x2c3636385c315e9) (w 0x1dda530c6c714c1 0x260c37247778c56 0x2b061548ac0961f 0x1762588c0390745))))) (q (q (q (q (w 0x139c3564b138dc2 0x2c5e01181d4962b 0x4400b80150f11 0x2bb610a8aec8f13) (w 0x1bdc37d86650e09 0x294e3638a529633 0xdea58dc6650c0d 0x20f455e4b1d865a)) (q (w 0x2c7e36986fa957b 0x2c86315862f0ba5 0x2282591c0170749 0x192a592c44d08a2) (w 0x1a62593c74f0f22 0x1b543734b298c76 0x96413187449657 0x19a40de8602965b))) (q (q (w 0x2cc63658a9e965f 0xd6c572828d14f1 0x543ce4b338dfe 0x2cd643f80170022) (w 0x18021a8c75506a1 0xfb433285170d7a 0x1adc37d4b378c22 0x2cdc3008a251673)) (q (w 0x2c6e1f686651636 0x13aa093c1270a5d 0xd5453c4b3b89b2 0xd545324b3d8dfe) (w 0x299637f828d0502 0x75259fc3b50815 0x184458d4b41834a 0x2d0e454850e9637)))) (q (q (q (w 0x170c54f847b0be1 0x274254fc1a50d9e 0x29945a2c6110cca 0x71a5a3c6ff0cca) (w 0x138c28b4b498202 0x2d360cf81d69697 0x2d3e37986b70c01 0x2ad25a8c36b14f1)) (q (w 0x3fc4694ab589b2 0x2d5631e868696a7 0x28525abc4890df5 0x154c2cc4a1582aa) (w 0xa34140820c96b3 0x18d431c86f28503 0x2d7625087b096b7 0x145a5afc6bb0591))) (q (q (w 0x26225b0c0d907a2 0x25125b1ca97062e 0x1ec25b2c54b0c7a 0x2c8a5b3c873142a) (w 0x2ae2591c3e907de 0x543cc4ab98d9e 0x10aa5b4c89b002e 0x1b4c3714b6b8786)) (q (w 0x2dbe36a86e296db 0x109a5b8c3ed0a29 0x70a5b9c8ff079e 0x2dd63028601049e) (w 0x10822e4c6370b91 0x28025bbc429005a 0x2a34163450b8a16 0x2a3612986749403)))))))) (q (q (q (q (q (q (q (w 0x1dc1e184b90845 0xfbc080851480ef 0x2dee27183a696f3 0x257410683650de9) (w 0x256a5bec28f0506 0x19b437a4b7f8cd6 0x2df65be86969703 0x124c20484790b39)) (q (w 0x2e162a5881a9707 0xb725c3c4751185 0x174a5c4c16502ce 0x8325c5c3af0c8e) (w 0x1a4c4d8828904fa 0x2bee57d859c971b 0x1e425c6c6651719 0x1e4632583bd0ebe))) (q (q (w 0x1b3c1a381a905b1 0x2e460d582dc971f 0x2e4e23b84730bd9 0x184c5c64afb95f6) (w 0x2e561e88408971b 0x2e5e30986650d25 0x143a5ccc63b0dd5 0x8640bd4b9b8b02)) (q (w 0x2a163098a84973b 0x1a8437d865b0bdd 0x2e7e36386e70da6 0xff25d0c3270dc9) (w 0x14341fd4ba38912 0x157a5d2c055090e 0x264a21dc5630876 0x12a42de455f8296)))) (q (q (q (w 0x4ec12880a08ac7 0x121c1ff4ba7827a 0x1ec06a81209753 0xd5419c89ea9757) (w 0x1bf434a49eb8e02 0x2d8e1d88b62975b 0x102a5d7c66514c9 0x1341fe4bb18762)) (q (w 0x2ece28885130aea 0x2ed628d80ed11b9 0x1a62516c04b1459 0x3cc2884bb78c9a) (w 0x93c2ff81c69773 0x1d40904bbb80ae 0x3cc48a8512977b 0x2f062528686977f))) (q (q (w 0x1e1a5e1c071074d 0x3a408f4bc580ea 0x2f26035814f178f 0xe4a5e5c2490531) (w 0x266a5e6ca4306aa 0xc5c5cc4bcf828a 0x64c35f82c30bbe 0x2e6606a86c51492)) (q (w 0x65e01c85db032d 0x176e08d80490241 0xe409083890585 0x28d42f14bd1805a) (w 0x2f56248842497a7 0x2f5e383875b0779 0x22725ecc0a10281 0x63c2ef49fb93f6))))) (q (q (q (q (w 0x141c0a04bdb8c9e 0x2f7e24f859497bb 0x29325f0c5c70bbd 0x29cc50e4a4d84a6) (w 0x71a539c1bd0ce2 0x9fc1c74be380a6 0x4940a1415582aa 0x2f9612181c68287)) (q (w 0x1a125f3c4c10d31 0xec42784be984e6 0x15042b3859897d7 0xcac576837a97db) (w 0x2fc626085bc97df 0x14a42764bf38a32 0x59c16c45298a4a 0x15642754bf582ca))) (q (q (w 0x2fe61cd839f17ef 0xe641c983151201 0xa7436582da97f7 0x2ffe1938a8a97fb) (w 0x502600c54b15c5 0x13ba601c6f904aa 0x3016067839b073e 0x301e26085190b69)) (q (w 0x210a604c4c70b75 0xfac3004bf997f2 0x62416143eb8cde 0x19943794c0b85fe) (w 0x303e0ed8602981b 0x3046335857b0df1 0x33c609c3250575 0x213260bc29d182b)))) (q (q (q (w 0xc4c0924c198d8a 0x307614988f89837 0x47260fc1510235 0x2fec1614c218106) (w 0x62417d82c297f7 0x30962bf86f89847 0x309e335858d0df1 0x24aa614c6d30d59)) (q (w 0x1fc08b492b829e 0x196c2f64c2b829e 0x124429e85b6985b 0x143c02a8510985f) (w 0x30ce1fa85149863 0x1bda61ac0530a25 0xaea546c6f3151a 0x1a9416d4c378186))) (q (q (w 0xa743564c398d96 0x30f61aa838e9877 0x35a61fc6b91861 0x310608f811905fa) (w 0x310e25a83c10845 0x302622c57f0b75 0x39c06982ad09c6 0x22d448780148183)) (q (w 0x311e2bb85b4921f 0x2102619c0f11865 0x310c487484180f6 0x243e03880f107de) (w 0x178a621c22f0cad 0x1ec2114c498b8e 0x31361f686069897 0x195a4b0c32b12c1)))))) (q (q (q (q (q (w 0x13846184c4f845a 0x314e137868498a3 0x236a62ac3270571 0x12ac34b4c5789c6) (w 0x316e0e5862298b3 0x1a5a62ec14b06ed 0xff42874c5f8cd6 0x318e2a584ea98c3)) (q (w 0x462632c0d905b9 0x16042884c6781da 0x13842884c6989c2 0x273e0a689ce98d7) (w 0x7ba636c4c10855 0x1c408f4c6f8372 0xdd2639c0ef18e3 0x8f43304c758686))) (q (q (w 0x31e60dc82e898ef 0x2efa63dc4e311b9 0x13e25dfc04b009a 0x1b141644c7d8d92) (w 0x34c1644c7f8552 0x47a640c6c50312 0x89c0ca4c838106 0x32161b482ec844f)) (q (w 0x321e178818918fd 0x7ba644c6c11909 0xf3a645c61500fa 0xf3e2108b7708ca) (w 0x1bf421b84af16fd 0x323645582dc96ff 0x5400880170f19 0x3543c64c8f90e6)))) (q (q (q (w 0xfdc5bd4c9181a6 0x24d25bdc5150a22 0x2e3c16e8345016e 0xaac1624c9385b2) (w 0x9e44744c958312 0x325e26b84fe91d3 0x2a9264cc0390329 0x5645434c9b82b2)) (q (w 0x34438b4a878e02 0x152c4c44c9d8192 0xc5618a8124993f 0x2da644d801116d1) (w 0xaea650c0eb05d5 0x13845cd482d905a 0x328e18a813a9737 0x45c08d80810a41))) (q (q (w 0x11cc2018748994b 0x13e42ca86d508a2 0x152c4c486e70dd6 0x1452653c4d70d92) (w 0x1792654c0f30a36 0x32b61e38cab8ca6 0x1cb406e8abf02f9 0x32be3a287410e26)) (q (w 0x19d2658c2190dd5 0xae212ac255091e 0x28fa658c3311962 0x11c27f4cb38d76) (w 0xf9265ac0dd05ba 0xab43c04cb788e6 0x1e442687809973 0x2f43c0484d80de))))) (q (q (q (q (w 0x3545244cbb858e 0xaa407780e50f02 0x1b341ec85f0997b 0x144a65fc16902ca) (w 0xec43e74cc181e6 0x330e0b481630bae 0x1c6a662c51d0f99 0x11ec03486610f0a)) (q (w 0x7542f785f104da 0x18443eb86c71556 0x1c00181650cee 0x10040fc816902c6) (w 0x1e161378aaa8007 0x32a2001c0030fba 0x18f45624cc78aee 0x18743ea87dd1993))) (q (q (w 0xe00187c10c36 0xba406a81b70f01 0xaa465e8c871902 0x33361d885d69997) (w 0x1f42667c16902c6 0x183c3eb8cbf16a6 0xbcc1548ccf0faa 0x33463e780030f9a)) (q (w 0x10142ac832d1311 0x182c3eb86c70be2 0x333c13787d50fba 0x33443e08aab03aa) (w 0x58c0b280030f9a 0x32f2001c7cf02d2 0xc3e38a6305e6 0x28065008cba997b)))) (q (q (q (w 0x5140af85990fa5 0x2b9437f8a3b0aca 0x6f412185590c42 0x28743e787db130a) (w 0xc3e382a905e6 0x28340e34ae5997a 0x1f7265dca1d0e1e 0x1c0437f87d3159e)) (q (w 0x28043578cbb159f 0x287402987cf15ca 0x1f1c53182a905e6 0xe42500ccbd0006) (w 0x6c40f08985159e 0xd6c50e8cbd1402 0x1f3c17980030f8e 0x1e02001c2a90fb6))) (q (q (w 0x2e7a500c0ef01ca 0xb8c2ac8a2f0aca 0x31bc0f783170fae 0x61c03c87cf0586) (w 0x3cc50087d101aa 0xbc4001816501b2 0x7cc04187cc9403 0xcf42ac821f16c6)) (q (w 0xb0c3e78985061e 0xb3452780030fb6 0xbc466587d51402 0xc0c08a5e8007) (w 0xe1788a010fb6 0xc3e06980d50f01 0x280417481b70006 0xdda001c2f10552))))))) (q (q (q (q (q (q (w 0x298c3e342f1865a 0x293e31e8a8e9403 0x159427e4acf8faa 0x2c2a572c6c90df6) (w 0x15944d14c6f8b8e 0x131c0ae80b09977 0x10142268748997b 0x13b4278859f09b2)) (q (w 0x32f43e9854d0296 0x9bc13687dd0f46 0x17bc23d8a630f8e 0x1f3c3eb86c70be2) (w 0x30c18781c1009e 0x95c3ec87c902d2 0x5940ea805b1556 0xba400187c102c6))) (q (q (w 0x1f1a665c2f30552 0x33460a2815b05e2 0x33443d1826d1401 0xb341a18ccb022e) (w 0x5940ea805b1556 0xbcc00187c102c6 0x2d24172400381d6 0x2aae5df811e9403)) (q (w 0x22e25a4c6c10591 0xc3c08d4bbf81b2 0x3645df806f02a6 0x1b0c2fe8516977f) (w 0x332e2e38b088bfb 0x145a668c4650795 0x335637d8cd38d72 0x5a40b384d70d59)))) (q (q (q (w 0x33662a9859e99af 0x152c4574cdb8942 0x337e2a587ce99bb 0x159427a8c290df5) (w 0x1f14365816902ce 0x335c3e744f58006 0xc3e286cb1853 0x337e66f859899c3)) (q (w 0x196c33285f50fad 0x5a466f84f709ea 0xd0c0b3816505ba 0xc3e286cb17ea) (w 0x1bdc2b28b5889eb 0x163c1b684f50e0a 0x1f143658bf50686 0x52c67086d30006))) (q (q (w 0x13de17f8c2a89eb 0x17d60618a270f9d 0x45c03c806f0f01 0x1bf437b4b5985fe) (w 0x335c36987850fba 0x1b2c2bf8bf50686 0x13d43e980030f8a 0x1f342ac89628f0b)) (q (w 0xab4640851f0faa 0x1f0417f8b59177e 0xb7406c81530f0a 0x1b2c0b3816509ae) (w 0x13d43e980030f8a 0x1f4227ac7cf0bea 0x33523c2c4f50aee 0xd0c32d83d10b16))))) (q (q (q (q (w 0x2fd42f785f101b2 0x59c0b287d705ba 0xc3e286cb02d2 0x15ba5acc4f50fa2) (w 0xdc42cc859f08ea 0x1b4c35686e709b2 0x1f3c3c1854b1632 0xd0c070858b0e4e)) (q (w 0x5943e982dd17ea 0x5a4004800702ce 0xc3e2836d0d96 0x2627a87d116b2) (w 0x4643e0805b03a9 0x2dec50780d505fe 0x58c0b2815301da 0x13d43e8851b16b2))) (q (q (w 0x1e02004c0090f0a 0x46c09080e700f2 0x261227ac51b02be 0x62442681ef036a) (w 0x1f54362860f1816 0x1f4c3e7854b16c6 0x1f1c17e87db09ea 0xc3c1f687cd0012)) (q (w 0x56c3d144f587ee 0x36402d8065022e 0x59c0b282dd15d6 0x243e382fd0d96) (w 0x1f042b7c0030f8a 0xfdc3e6830f09ea 0x16543e944f587da 0x13c42b2851b080e)))) (q (q (q (w 0x1f3c28b85130ab2 0xb7457580c301b2 0x1b2c0b381650ade 0xf2a393c0030f8a) (w 0x177c2f187dd0c9a 0x171c0c48b99093e 0x1f542ca86c50c1e 0xbf43e78ccf0a96)) (q (w 0x159420080090f8e 0x1e1627a87270f82 0x152c3ea860f1731 0x39c3c087cf199e) (w 0xbf43c2851701e2 0x1c9c3e080090f8e 0x146c50f472789ea 0x1e1439387d28f0b))) (q (q (w 0xc3c426472789ea 0x57c4c987d28f47 0x1e045d587cf028a 0x143c07880e70aca) (w 0x1c9c3e6851d11b6 0x243e382fd09ea 0x23fc246801489eb 0xc3c07880710a2a)) (q (w 0x18141278985058e 0x1f1c17e87db0c02 0x1af436086b30012 0xfb428e84f509c2) (w 0x183456787dc891b 0x15640b1848d0c22 0x6243e0448d8f9e 0x277406182c90ade)))))) (q (q (q (q (q (w 0xbf42ac8b630faa 0x12343e680090f8e 0x1acc36084d50f9e 0x3254106448d89ea) (w 0x193c0f581b5130a 0x1f1c17d87db0526 0x1b140c485df0012 0x32e227ac60f0b8e)) (q (w 0x6d44c282c50052 0x1f6c0f581f30376 0x1c9e00487c705f6 0x145a3c0c4a10b3d) (w 0x33243ea4acf81b2 0x16c2fa811696b3 0x2e2406c8aeb02a2 0xbf400187c50d96))) (q (q (w 0x1f443e080090f8e 0x1bfc1cb4b99891a 0xbec3ed815106aa 0x1f1c14987270302) (w 0x2e6435886130012 0x20c18781168e4f 0x247416e80d902a2 0x1f14365816702ca)) (q (w 0x1f1c14982fb0006 0x330c3e64b998012 0x13d627a87d51732 0x12343e885f50add) (w 0x2efe0388b749733 0x17d408d81170836 0xb7406c815105fa 0x1f14365816702ca)))) (q (q (q (w 0x1f4400487c70006 0x1f343088727091a 0x13d627a87c11732 0x45c20d8083177d) (w 0x54417e85f50236 0x59430682dd01b2 0xc3e286cb02ce 0x12343e880090f8e)) (q (w 0x13d43ee8b590b8e 0x213423289388837 0x6242fa85df0bc6 0x2e6417e87c10c1e) (w 0x1b142e3841b0f9a 0x1f1c27a87dd16b2 0x106e24687d10012 0x3252246c1511879))) (q (q (w 0x13d617d86c5066e 0xbec30d808303e5 0x1f1c27a88e90312 0x1652393c7db0012) (w 0x1f4c2b2849f0aa6 0x1f441e887850df6 0x5a40b28cbf0be2 0x1f5c00187c50d96)) (q (w 0xb2435d86c10836 0x1b140d9824f061e 0x62400487c705f6 0x1e8a426c7270f9a) (w 0x1f1c17d86c500de 0x92c42647a38012 0xbec0c487a303d2 0x243e384f511d2))))) (q (q (q (q (w 0x100c2ca484d8fb6 0x17c43e985651273 0x1f443c2851709e2 0x1b043e78a270ab2) (w 0xb1402980570186 0x21344c281c91816 0x5a40b287a303d2 0x1b1400187c50d96)) (q (w 0x13d4474818905f6 0x1f5c3ed80090f8e 0x1c9e39387cd0836 0x1f7430c87a303e5) (w 0x62427a88e90e4e 0x243e387db05f6 0x1f1c2fa89168e4f 0x33122fac0d90012))) (q (q (w 0x2bac02d811d0ade 0x14545e787d28adf 0x1f3428e890f023e 0x1f3c2ac84f1080a) (w 0x1f442b780c3061e 0x17c402d83d10bea 0x5945c480d915d6 0x1f1436581690fb6)) (q (w 0x1f5c39387c10006 0x243e382fd0836 0x26141aa8a028013 0x1ab2187cbcd1486) (w 0x1d943a686d509b2 0x13cc3e783b107c6 0x1f643e4800702ce 0x58c2eb8ac50c8e)))) (q (q (q (w 0x5a42f885ef08f6 0x1f5400187c50d96 0x59420d87d70012 0x1b544988660800f) (w 0x191c3ec87c903f2 0x17bc23d8ac50c7a 0x1f1436581690be2 0x1f5c00487d50006)) (q (w 0x1f4461481650836 0xc3e286cb000e 0x1e1ad89228007 0x26301848907f5) (w 0x31620b2c65b0d01 0x60c0f941698cd6 0x106e22f85dc83f3 0x58c0b380cf0579))) (q (q (w 0xe3e780030f86 0x271a0b1c51f11d9 0x3ac08b41678a3e 0x45c04185208adf) (w 0x20c08c45f58236 0x1e1624185be8e4f 0x1e8e18080790241 0x250a3e0c0e718ad)) (q (w 0xe41e547c38d96 0x1f1e28e88da8f8b 0x1f260ae84c70b79 0x1dba3e6c05b081d) (w 0xe843b6476f8742 0x11261d084488edb 0x1dca2e2c3a10b89 0x11b462143a18742))))))))) (q (q (q (q (q (q (q (q (w 0x1f0628e87c08ee7 0x2bc23e7c6fd14f5 0x147c42047d1852e 0x1f563628c948fa7) (w 0x2bba3ebc2ff1901 0x147448747d98aaa 0x1f762218b7e8fb7 0x662420c2ef1475)) (q (w 0xdc5e84199801a 0xc3e37f830e909b 0x325a46dc6cd13a9 0x1b4465a48ed8d92) (w 0x248e1348ab6921f 0x1342498c6d11919 0x1f5a268c4d3086e 0x1cc0cc44d3855a))) (q (q (w 0x1f5e21e8b468333 0x29ca426c2fd1099 0x155459249c786ce 0x109c01b8b7293ab) (w 0x28ee0b988ee9407 0x14fe29f85490869 0x24d24a7c5c3129d 0x8dc18380b715ea)) (q (w 0xb740e982bd0572 0x694367829d1286 0x84c15c49358006 0x69414e893503a6) (w 0x84c00e82bc8427 0x18b4109cbf9053a 0x170c0d281d51662 0x24d60018bd6857b)))) (q (q (q (w 0x1032521c6fd1811 0xc2416c4a738922 0x25fc2f74a7b860e 0x2b1611c823712ff) (w 0x1f223c4c88f0f11 0x7ba3e4c5770a36 0x35a575c06f036e 0x15b2577c013001a)) (q (w 0x145a578c74d0ef6 0x150c2754b2589c2 0xc38b8935086a 0x36c15282dc968f) (w 0x15544b784ea96b3 0x2dfe17f85f496e7 0xf4c4a984750819 0x2e66108817e9713))) (q (q (w 0x2ef25dfc72902fd 0x34c08d4bbd81aa 0x93c0f44bcd81ce 0x2f5e338860697a3) (w 0x2fd636486cb1039 0x282a604c6710df5 0x261c27e493f927e 0x277e31a89de9853)) (q (w 0x9fc3d74c2b8c12 0x30f624f84a510ca 0x310e25284a110cd 0x5400880170031) (w 0x1e142dc4c578f7a 0x13c41d989328f0b 0xc370864309da 0x32062bb851698b3))))) (q (q (q (q (w 0x323611a823d0d09 0x1b9a64ac35f13e1 0x10c0704c978656 0x145265ac2db05b2) (w 0x279265cc049009a 0x1dac1f24cbf87da 0x12f425880109987 0x68600181a0998b)) (q (w 0x2a383c0030e0d 0xc385400b8006 0x24ce00189328e17 0x1c3238bc0030e2d) (w 0xc389470d8006 0x1d1600187448e27 0x1d023a3c0030e8d 0xc38847418006))) (q (q (w 0x1cf6001873c8e23 0x25c20ffc00303fd 0xc47849718006 0x2cb60018b2c91e3) (w 0x2b5213bc00304ed 0xc6494ad58006 0x20b6001882c9927 0x32ba64ec0031939)) (q (w 0x1ce40d640038006 0x18346654caf8e26 0x332e38987449993 0xba2667c3dd0be1) (w 0x327421a4cd78bce 0x3386383871a99bf 0x338e0be87130e61 0x1e82672c49f0d09)))) (q (q (q (w 0x222400b8011002a 0x33a638b843499cf 0xddc1bd83451659 0x13c415b898699d7) (w 0x127c49e4ced8a96 0xb7435485ee99df 0x138c07c851099e3 0x1b5432388f099e7)) (q (w 0x33d637386eb0dae 0x33de0788cb90231 0x3cc67cc2f705cd 0xff428a4cfb8d82) (w 0x8c6714cfd96f6 0x1782671c2b90576 0xbf45d54cff8322 0x239638588e49a03))) (q (q (w 0x18121a8c1ff06a1 0x24ca681c1bb07ee 0xecc2cf84ed0926 0x159c3b84d05875a) (w 0x6c44a54d078ad2 0x26a24a5c2eb109e 0x2922684c559019e 0x33fa685c0d505e6)) (q (w 0xba442785fb0ca6 0x241437d45fb878e 0x11a422f85b68ca7 0x3436117809299ff) (w 0x31c687c3ad19d1 0x135c51384eb019a 0x1822688c3db07a6 0x1f142ef4d138372)))))) (q (q (q (q (q (w 0x18dc319843d0bba 0x34560cd86088f8b 0x345e3de82971135 0x178268cc04d07f5) (w 0x180c30081db0826 0x346e31b86330c6a 0xeec11e87110eb5 0x1a1c341802109d2)) (q (w 0x25240ec87e70bb2 0x2a2c198831f151e 0x17621ddc1730c7a 0x182c30147e78c7a) (w 0x347e0b981d89a3b 0x18dc31a81e5181d 0x180c02b8600981f 0x348e31b86351a43))) (q (q (w 0xba2692c57716b5 0x289c4394d2781e6 0x6940eb4d298186 0xa740d282d89a57) (w 0x2f40904d2d8d8e 0x3bc3ac40bd823e 0x279c3ac4d2f81ca 0x69417288269a63)) (q (w 0x18e437a4d338336 0xd7c37f8d358c6a 0x152c67684ea9a6f 0x13b415b86e699db) (w 0x33b449e84d90daa 0x165424f849d092e 0x339c2a586fb0aca 0x18d431c870119db)))) (q (q (q (w 0x18a42238443087a 0x74c0b8889b10a2 0x1b14699881110e6 0x1fdc1af82570d6a) (w 0x34e61c5888f1a6e 0x2f408f80f10eb1 0x110c21e8903166a 0x204269dc05b088e)) (q (w 0x34ec06180cf0586 0x189420f83c510e6 0x177c2f283ab0bd2 0x18cc0e981d702d6) (w 0x34c269dc7f70c6e 0x33c4818b350202 0x105420f83c510e6 0x65c1a588110c4a))) (q (q (w 0x111c221843d040a 0xaa469941978756 0x8140cb85df1932 0xbac2f486370c66) (w 0x66c3fb81a5104e 0x8145148194832f 0x66c3fb81a5104e 0x287414d892e832b)) (q (w 0x209c0ca81931022 0x17940cd87f7034a 0x18dc31981cf032e 0x17a431241958fee) (w 0x65c1e28d2e832f 0x7640b585df0bca 0x69441382eb032a 0x95c69c8d3b0336))))) (q (q (q (q (w 0x34dc1af86370c66 0xe2c1c387f7111e 0x18d46124195871a 0xe361af8d34832f) (w 0x19144784195832a 0x204469482c2882b 0x2be40b5838702e6 0x226c0ca863d0fee)) (q (w 0x107e1c6838b0dfe 0x240e53182a91401 0x16c1e8851d0851 0x209c0d281d70be2) (w 0x204420f8b351206 0x1a1c0b98491187a 0x170c105820915f2 0x172c2f486210d8e))) (q (q (w 0x339c37f889b0c7a 0x111c21e84430e02 0x6541af838d0716 0x2f520cac2570fee) (w 0x2f8c173438d87a2 0xe2c37a441f85ca 0xe2e1af86350c72 0x21ca481c63d1781)) (q (w 0xdc1e5492f945e 0x16542a588729403 0x111c21e844319ce 0x129431c86351316) (w 0x315c69a870119ce 0x28a621e84470886 0x25d631a863912e9 0xa4c44d82911451)))) (q (q (q (w 0x330a0cac35f032a 0x128468b4a298e2e 0x2f56432820b187a 0x182417683d11329) (w 0x2f8e4768872932b 0x1b141618a010bc9 0x280631b8633087a 0x180a61ec3d10c01)) (q (w 0x178264cc1d70336 0x339a607c633181e 0x30c090815f0a96 0x303c1d584ef09d6) (w 0x21cc18080831a36 0x110c2238195112a 0x19468f4cc3887a 0x184430588650f12))) (q (q (w 0x345e2238443087a 0x315c12b80651931 0x225414987f7052e 0x110c2238637032a) (w 0x326268dc635087a 0x180a64cc6370c6a 0x225468fc6350c6e 0x39467c4d2f832a)) (q (w 0xf1469187590386 0x223c2ef85e10d6a 0x66c0e9816b02e6 0x18cc10482571a5e) (w 0x225414987f706be 0x346c4328637032a 0x330c26b887e99f3 0x18dc31a88731612))))))) (q (q (q (q (q (q (w 0x1022661c195112a 0x330c43284a3187a 0x18dc31a8c0f0756 0xa4462b8195112a) (w 0x303e21e84470886 0x315c61ec85310c9 0x303c3c482570522 0x10f42238cf91136)) (q (w 0x3645f14cc38886 0x4e44cf811697c7 0xa7416e80d902a2 0x347c0cd81b9104e) (w 0x66443f80a10d92 0x303c6618b090106 0x82c10482910602 0x18dc0ca889506be))) (q (q (w 0x226c31a8443088e 0x21fa09cc2b519f2 0xb9c06c80f311da 0x21cc1e881c305ee) (w 0x177c35a86011a46 0x74c4a4816b111e 0x1fdc31982090336 0x4e430186350c6e)) (q (w 0xd7c31b863504ae 0x21ca09cc195112a 0x345c62b499f8192 0x110c21e8257052e) (w 0x303e0ca8895088e 0x189a091c1230279 0xeee2e583bb0802 0x1b8408b80c31091)))) (q (q (q (w 0x25ec343859500b6 0x18344328ba517aa 0xf4467383bb111e 0x1bec61587010aca) (w 0x226c14c815b0dea 0x18e41028257181e 0x10f410582090c6a 0x18dc31484470886)) (q (w 0x4e40ca889506be 0x13ea370c38b0fee 0x3cc1e8887f1316 0x209c175860901b2) (w 0x18d431c838b0dc2 0x65444a835f0c6e 0x5c467688728717 0x1c0444d83bb03a6))) (q (q (w 0x18d431c86f50dfe 0x18a42238443087a 0x95c0cd87f710a2 0xe2e1af81390716) (w 0x30f21ddc0db09f9 0x95c1488c570c2a 0x183c3c482931136 0x10f422381390716)) (q (w 0x4e60ca88950886 0x20441af80eb1581 0x26bc27f438b8272 0x21cc4a984d70aca) (w 0xf440e18291138a 0x82430186011a46 0x110c31b86cb02a2 0x22541c588270c6a))))) (q (q (q (q (w 0x1d6221ec35f032a 0x50a370c0d301aa 0x50e009805500a2 0xe9406980e30235) (w 0x10f443f47899756 0x10f60ca889507da 0x77c0508bdd023d 0x2acc07681c30522)) (q (w 0x824697843d07f6 0xbf40a8835f0886 0x45c069812483bf 0x4f40a080a10152) (w 0x111c221820b0412 0x28617e815106be 0x141c5078bcd0749 0xbf40a880ed0142))) (q (q (w 0xfec20c87888143 0x110c17e81df0142 0x4e440840a182a2 0x15940a140a18142) (w 0x82c1c5882712a6 0x21fc1e8835f088e 0x65444a80a107ee 0xec444740a190e6)) (q (w 0x1f1c4328a010153 0x277443f84f109aa 0x14c17e8d290ab2 0x74c0b582090386) (w 0x7843fb82570716 0x21cc304819b0c02 0x18dc31a8195112a 0x4e440880c30142)))) (q (q (q (w 0x50c1c386f48287 0x50e31a835f0c72 0x50c08b83850585 0x12c3fb81d302d6) (w 0x66c0f081c300a6 0x204417e86090c02 0x82431a81390716 0x65444a82570c6e)) (q (w 0x3cc08f40a18142 0x18d431c8cba8273 0xdc05f83a48287 0x6560a58b1c817f) (w 0x1dc20efc14b06f1 0x1c340f0c5450aae 0x10f619683748717 0x18e437d85078686))) (q (q (w 0xd0c37d47898c6a 0x14423e3c6350c72 0x18d46894915922a 0xbe465049538c6e) (w 0x284196883c935f 0x2c761a18974938b 0x18d431c85770df5 0x2f760a5837a97ab)) (q (w 0x2224050883d04ae 0x18d431c86fb0afe 0x28441e825718ea 0x3b408b40a1938a) (w 0x26be1b489ae938b 0xae2607c0810851 0x1c5c3b54c3d82e2 0xcac4784c5787c6)))))) (q (q (q (q (q (w 0x303e28e8c0e98eb 0x27ea473c70b11cd 0x338403449fb87b2 0xf8406e8a1880d3) (w 0x32864c988729433 0x5ec65dc72d0e81 0x1b542a186e29987 0x2f8e5f1811699c3)) (q (w 0x13e24f8c36913e1 0x3cc1754ced8d56 0x344e076851499f3 0x1e6a61ac0571869) (w 0xf644324d178e8e 0x346e28d851f10fe 0x23c268fc16b0571 0x283c5bd4d2f8cbe))) (q (q (w 0xff2698c15301da 0x152c5b1405180a2 0x175c5ce85d29a67 0x2e7614f82b88ba7) (w 0x1c4a69cc2a305b1 0x150c59d4d3b961a 0x1e3a69fc3b11a7b 0x1c4c5964d418e22)) (q (w 0x5d41dc85d69a87 0x69c1f08a609a8b 0x3526385874a9a8f 0x1d1a6a5c5d103a5) (w 0x130c2db4d4d847a 0x1d040d1870c9a9f 0x354e13783749aa3 0x65a6aac36917a9)))) (q (q (q (w 0x1bd20cbc70106be 0x69444a4d578686 0x1b5429286e29ab3 0x35762b287c69ab7) (w 0x1b926afc35f0df5 0x2b226b0c6d7063e 0xdd2564c5c30762 0x1bd26b1c32b04d2)) (q (w 0x359631a863906d2 0x167a2a4c5490b3d 0x225224ec49d0aa2 0x1cf439a455192a6) (w 0x2b344394953835a 0x18d431c8ad69acf 0x1b84643888e95af 0x321e0cd81b714c2))) (q (q (w 0x1d626b4c4d716e5 0x35ae08f8a0f1972 0x35b620683d91129 0x46c08f806f0dc1) (w 0xf4468d85509adf 0x1bf426389ec8aa3 0x9bc136889b0f7a 0x16c02581d7038e)) (q (w 0x66c05086330412 0x169c5ad4d718fee 0x321c44a45a78b66 0x45c6b8855118f2) (w 0x154615482f305d2 0xfec44a82e31855 0x3640778a2b15ca 0x81469485a70aa2))))) (q (q (q (q (w 0x110c10586350c72 0x147c43284f30c6e 0x1f12171c87309ae 0x1894564888f0d8a) (w 0x226c4398865112a 0x226c13787888aa3 0x1fdc41e86fd0b4a 0x18e42bf86f28b4b)) (q (w 0x16962d285a78c6a 0x103c44d84911759 0x134c44783b110ae 0x1fc03c87bd0eb2) (w 0x18cc31a805b00de 0x66c16b45b38142 0x22542b287c71856 0x3641e88d1b113e))) (q (q (w 0xbfc2d9811717c6 0x209c69481530b4a 0x147c432887305c6 0x1b2431b820b040a) (w 0x107430142e3907a 0x9b469588951856 0x18d410280810f7a 0x107602d86370416)) (q (w 0x1bf42a88d191855 0x110c10582050b4e 0x20f46b884f30c6e 0x209c41e8d71083a) (w 0x54c08c441d8fee 0x29fc694841d0aa3 0xb5c3048d58883b 0x18e437d8343144a)))) (q (q (q (w 0x3643fb86370c6a 0x28bc476856507a2 0x209c20e887301b2 0x107644482e314fe) (w 0x59c43285b310e5 0x54c20e82ff0242 0x20f444482e31a52 0xbf438088f885c7)) (q (w 0xb8e44480a105c6 0x1ef437e84c70d29 0x18d4137826d1136 0x1a1a20ec0a10c66) (w 0x8646588211185e 0x1d0436b8a0a8b4b 0x214431485a519c6 0xc9c68445a58572))) (q (q (w 0xb8e1718811107a 0x8d4021870d0b49 0x21441ba894305b6 0xa7415c802302a6) (w 0x21ca2d2c3271092 0x65e444819705c6 0xbfc3fb841d0879 0x54c45884e31ad6)) (q (w 0xd0c2bb851b01da 0x3494380883d17aa 0xc9c20e837485c7 0x212406485a4883b) (w 0x10746aa88270d96 0x15dc1718811064e 0x226c41e8bd50686 0x349438088730dfa)))))))) (q (q (q (q (q (q (q (w 0x22240cb887f0a36 0x16740a687bc832f 0xb8e0cb8491098a 0x1a4a20ec4a10f79) (w 0x18cc31a861d05c6 0x267c00145a58142 0xae4011817302da 0x1b2442886291092)) (q (w 0x52c4af45a7853a 0x1fdc13785b3832e 0x29fc408883d0f13 0x22ac01288e48f8b) (w 0x253c15c82bf0542 0x22544478d4702e6 0xb8c34986110c2e 0x28442886330c6a))) (q (q (w 0x2392171c143059e 0xa8467688ab07b6 0x5cc40b82b9076a 0x50c16786c910a2) (w 0x137c61e88e48543 0x229c4fd81a70d56 0xb3c3648851113a 0x348c1fd46338286)) (q (w 0x225430588898c02 0x2194150888f0c66 0x1f1444d832705c6 0x29fc40886370fee) (w 0x20f427984430c6a 0xb8e65388728543 0x21944fd819b135d 0x1c1454285a5112a)))) (q (q (q (w 0x1b2431b883d0542 0x65c2c78d650286 0x54419f838e8287 0x50c17b835b14fe) (w 0x50e050820b040a 0x167a150c14b032d 0x141c69a433f8296 0x163c44d870504de)) (q (w 0xb8a283c197107a 0x65c4288629029a 0x35740cb8ca10cee 0xb8c62e819685c7) (w 0x355c1bb42e3865a 0x18ce41e86350c72 0xb0c447816b1acd 0xa8431983171816))) (q (q (w 0x1c1469487f705fe 0x20442c7889b0a0e 0x722283c197107a 0x18ce0f981e90c26) (w 0x141a3e2c34511e1 0x2192171c83d05c6 0x36424f81170102 0x1b246948c290b2a)) (q (w 0xd7c1c78553062e 0xb8c17e81510142 0x1a12283c1971022 0x97416c889f847e) (w 0x15a42c988f1191a 0x18a40a487bd0a0e 0x190c570882710a2 0x1b5435286eb0c8a))))) (q (q (q (q (w 0x65c36485530dce 0xd7c1c783170286 0xb8c17e81510142 0x262c2cc45079022) (w 0x18e41af85530a0e 0x141e0cb82e30c6a 0x23e428386ff1135 0x204417182fd0142)) (q (w 0x34442b487ac8a0f 0x1bac27e84ff0daa 0xc5c06c889b0dce 0x23e41c78b7f0dfe) (w 0x2144314835f02a2 0xbf436484f30142 0x21cc2a584d709d6 0x13ac01281970b1e))) (q (q (w 0x21cc26b854b115e 0xb8c69485070fee 0x169a171c1971022 0x209c1ba8345068e) (w 0xb8a283c2e30286 0x169e44d883d0f12 0x24c43c4c0dd0e19 0x154c0cb48ed96b2)) (q (w 0x165456986e6933f 0x24c406e8717133e 0x1b24428862916b2 0x25ec4324931832e) (w 0x3264304860d07a2 0x6940e781cd112a 0x5c444789310336 0x18dc31a82b91516)))) (q (q (q (w 0xb8c0a18827053a 0x262c1718333032e 0x169c1af86350c72 0x1d022d3c7f71136) (w 0x7344768943068a 0x141c0b8816d04b2 0x1b2442886290572 0xb8c0a18827053a)) (q (w 0xb8c3fb883d064e 0x169e69b85a68a0f 0x1f1c1ba81cd1285 0xc9c14e86c90572) (w 0x169c41e85070aca 0xb8c0a188270fee 0x209c16a892e8a0f 0x9a42d945a78286))) (q (q (w 0xd1c2d388ed0e82 0x1b244288629068a 0xa7415d82b90046 0x31741718143104e) (w 0x184c44445a7832e 0x16ce31b84430c6a 0x1d2c108814d04e9 0xb54385837506ee)) (q (w 0x27ec0d588a701b6 0x21942d98895171e 0x8c2d3889b0b4a 0x13cc42882bb0572) (w 0x50c413829d0d92 0x65c28381cb05c6 0x35b22d2c2e3064a 0x1ef44328c2b094a)))))) (q (q (q (q (q (w 0x16c03f80831a32 0x814498819b03d2 0x28431b84430416 0x169441e830109e6) (w 0xae4011816b0a0e 0x209c14e81970576 0x23e2102c2e30286 0xccc10244438142)) (q (w 0xc0422186ff1136 0x141c17185a5107a 0x110e0d58a18840b 0x16961a187050df1) (w 0x8142b2858f0c6a 0x65c41e8c5d032e 0x1cb467a817c8b4f 0x18a447887410a9e))) (q (q (w 0xdea2d9c19710a2 0x16cc1088cb10b22 0x65c14e8345068e 0x36c6a482748b67) (w 0x8d4108814d01ba 0xdd41bb894305b6 0x8c2d386770b66 0x1b2442882bb0572)) (q (w 0xb8c0a18827053a 0x159c2b485070396 0xc9c0cb883d040a 0x17ba0a1c2e3107a) (w 0x50a13ac23b047e 0x18e410285651abe 0x69c66741438c6a 0x250c0e682b8840b)))) (q (q (q (w 0x1c8a171c29d06ea 0x21fa283ccb50016 0x30822d3c14312ea 0xbf460f45b38a3a) (w 0x182c44746398a3a 0x102c4bd83b11136 0x2254304860307a2 0x18dc31a819b034a)) (q (w 0x152c373474b832e 0x15345f588e08f8f 0x824061811103d2 0x2860cb80a10416) (w 0x128426980a9081d 0x1fc03787bd0eb2 0x2a60cb805b00f2 0x65c43982a11325))) (q (q (w 0x69455688948413 0xa8631b86350336 0x169a104c2091079 0x752104c20906be) (w 0x84e0b985c30426 0x2a5a31ac51d1905 0x17c444a46378762 0xb641e883ed0d52)) (q (w 0x21fc28e82a10a2a 0x1b2c10485650286 0x258c1d888d08543 0x1d2e3a581d49113) (w 0x2c740cb832d18b9 0x225641e814310fe 0x253244dc6c10a2d 0x167a453cc150d56))))) (q (q (q (q (w 0x65c0a2815b083a 0x1b844798758883b 0x136c1d985068eb3 0x214427684f10d56) (w 0x65c365854d0286 0x45c02d874a8a0f 0x1d6401e85070186 0x1b14500816b0326)) (q (w 0x107417e8d33111e 0x169c1a182a110ca 0x65c2a68a63104e 0xa841bf8b5a8543) (w 0x1fdc10485650b4e 0x159456b42a1912a 0x169e14e89ba8a0f 0xa844088507104e))) (q (q (w 0xa864398209112a 0x108a393c51d0e4d 0x3414432851d07de 0x13c401e806f0756) (w 0x214431480c30dc2 0x18a60cb814310fe 0x219425084f70f79 0x167c24886290b66)) (q (w 0xa840a1887f05fe 0x65c2a6883d0296 0x18a445388108c53 0x45a314c197107a) (w 0x13c09d40a98152 0x18d46b788650142 0x8242b2814310fe 0x1b8431482a10602)))) (q (q (q (w 0x111c10580d3024a 0x28408785108143 0x21fc06184ed09aa 0x153410485650286) (w 0x107405440a1832e 0x21fc050863910ca 0xa8431483010286 0x822050c1970a9a)) (q (w 0x2042054c6290a0e 0x209a050c0a10b4e 0x3b443980a10152 0x1c32050c14310fe) (w 0x11c0eb40a981a2 0x1a12087c3e50082 0x2bc40a1c47d08ea 0x82601381d8832f))) (q (q (w 0x82e1bc812906e9 0x1b4c150c32d1399 0x111e23c84fe883b 0x2cea283c1a30e15) (w 0x1d8421a83bd0a4a 0x149e29386ac8c53 0x18e60ab857f1485 0x1b861b486fd0df1)) (q (w 0x33a23a5c5431655 0x6945988b590c5a 0x76411a81ae8eb3 0x14c50e476183aa) (w 0x11e02381d48f7b 0x1fde39e87530699 0x6ba408c6d70dc9 0x2e640bf81d703ea))))))) (q (q (q (q (q (q (w 0x1a0444c41af8ec2 0x10bc216856c8ec3 0x20f6226859e904f 0x214627f84790ad9) (w 0x1c4c39a8731035d 0x2e640ea48658e16 0x28a439881a51a56 0x2e640eb48738e26)) (q (w 0x101449a487f83aa 0x9cc343488f8042 0x23465d0883a912b 0xa9a470c62b0c62) (w 0x29fc40f42a78e26 0x2841798a5e91db 0x1844260842091e7 0x208c498c51f125f))) (q (q (w 0x20624bac96d1052 0x1cec0d7498b94fe 0x1cee2e284490e52 0x20424cfc17f03a5) (w 0xf4c6744811863a 0x147c49549af8766 0x286617b8a769403 0x290e3a0816f03a5)) (q (w 0x2ac252fca7f1051 0xd5c1064a7785ee 0x2a1605082e706a6 0x2c5a1c5c0cd0715) (w 0x8c0ec4aad803a 0x1ac02c4ab1803a 0x3344724ad3812e 0x11456bc0b717f2)))) (q (q (q (w 0x28bc26b86c909f2 0x18c431786ac95cb 0x2c7612d8740962f 0x21925adc21503b1) (w 0x1a2432c0250762 0x25c02c40a7814e 0x182c3328a74975b 0x2f8e5fc88e497ab)) (q (w 0x46a537c4d714dd 0x2412605c2f70a3e 0x9743a049058142 0x99458e4c1584ce) (w 0x8d403481d484cb 0x2fe4386874104ca 0x2e7618f8b9c963b 0x21961ec840510c9))) (q (q (w 0x307e36b83210dd1 0x20bc41c88df125d 0x2032497c835107e 0x202440989691262) (w 0x25d440f49318756 0x24bc1d5893114c6 0x29c0eb49758756 0x2ade1318ab6814f)) (q (w 0x289a610c0b717c5 0x2fe40534c2995ca 0x26bc3b78526814f 0x13b4277817308a6) (w 0x135c14e8b1711de 0x1d02293c3d90d92 0x24d23b7c1d3033a 0x30be27684ef08a6))))) (q (q (q (q (w 0x23ba3b7cb1d0edd 0x30ba61ec0d102e2 0x1c4c26b8a3b0a4e 0x11543754527987a) (w 0x1c340f08b4709d6 0x2fe4067852683c3 0x3442293c0dd01b6 0x2c841c54c2f8daa)) (q (w 0x2cc21c5c3b112c6 0x1c5c3cd8a290cc2 0xb6418686ac9643 0xa8c0e685cf061b) (w 0x174409386e8990f 0x6943ac81d30daa 0x1d6636484f91452 0x17440ce8c1f0e81))) (q (q (w 0x32660ec81d702de 0x54449882fd022d 0xf7c4978c9900b6 0xf4406c87590862) (w 0x1c3406186c909f2 0x2fe451780dd01b6 0x13ac1d587d90b96 0x2c82218c4d70ab2)) (q (w 0x4ca3acca2915ee 0xa8c53d82d90616 0x69403480a504ca 0x10b422b8a2910e6) (w 0x2fe438684e9126a 0x115e3808c94814b 0x135c3a586d5024d 0xcd44cf41278ab2)))) (q (q (q (w 0x10b408781e1034a 0x49c6888935014a 0x289c2ac84eb15b2 0x135c36484f90a4e) (w 0x1c4c39887170ed6 0x28bc06e8bf901b6 0xf4c1c540a59852 0xd1452141e189ae)) (q (w 0xe2e10582d5068e 0x19ec3a08c8715f1 0x2cc457b82670c5a 0x1d663868a290eb2) (w 0x1c341c586850861 0x10d423d847303c2 0x37438b855915b2 0x49c51780db17f2))) (q (q (w 0x135c36484f90fb2 0xe2e35286e2824f 0x8dc2e8843185b2 0x2cb413b8b1d033a) (w 0x49c5768c1504ca 0x15642758ad915c2 0x1c3438980a503c2 0x289c06e80db17f2)) (q (w 0x135c36484f90a4e 0x3112052cc29145e 0x33405241278e02 0x7864db80a5944e) (w 0x3082132c54d0149 0x1a2293c045004a 0x113443985970292 0x24e45fc8935085a)))))) (q (q (q (q (q (w 0x13e401280450a4e 0x1b2451780b709d6 0x78451380a509ae 0xbf416141e184ca) (w 0x1a43ac8d2a8a4f 0x16540a48473196e 0x1c5c3b58ae50b32 0x9944b184eb0772)) (q (w 0x2dc0f080a517f2 0x1b2427c8045144e 0x71a052ca2f09ae 0x19b433282ed009e) (w 0x78637b86f90d76 0x2fc2132c40d0779 0x7840a045978a3e 0x11a0f0c0eb06d2))) (q (q (w 0xfc0ea40478082 0x11e02384ff0086 0x29da018c031044d 0x89e0758c950d76) (w 0x2d323acc0db09fd 0x1d3c478805f165a 0x964388476b927a 0x10c32581d70f1e)) (q (w 0x11f427f8c53007e 0x1dae3b5847908ea 0x21ce2e386651a39 0x1baa497c35b0ded) (w 0x11543b54931856e 0x1b2456f874b0dd6 0x37c27f476b89ae 0x2c21a872308f2)))) (q (q (q (w 0x3445fc84d7193a 0x17c20540df8192 0x6942f9493987b6 0x28ac20281ae933f) (w 0x1d7c39841af89fe 0x103443f83bd136f 0x11d427f803f0086 0x13fa514c00108f2)) (q (w 0xf6c02f887f0086 0x28a43a7893d0e62 0x1ce40d74a438002 0x13fa0d7c0b70e62) (w 0x2fe426b88e510ca 0x219649a8739804a 0x290c3a781af0e71 0x2fe426b8025075a))) (q (q (w 0x6be0128bf9127a 0xa9c63f816b008d 0x2c5c44682f30172 0x7f60618bf903fa) (w 0x1772472c44d067d 0x36c5574ae58c16 0x9c01081d4955f 0x204a57bcb590e2e)) (q (w 0x2c86405880d10e6 0xbf40af89eb0725 0x10443f4b4d8142 0x13fa614c1a317e3) (w 0x1c2c06e81a317e2 0x9bc3434bf18e56 0x1d8c0d283e4988b 0x1ccc3ad8c2915ee))))) (q (q (q (q (w 0x10bc2198629077a 0x1ed40a781188867 0x4ac1bb46298a42 0x171c57241318262) (w 0xd5605083548ec7 0x1dd2106c0a10419 0x28411247758142 0x24de0508936844b)) (q (w 0x256a4c2c0a11309 0x284464495b8142 0x210605088409193 0x285a480c0a11201) (w 0x2845414a178142 0x275e05089d69507 0x29f2427c0a1109d 0x2840084a7d8142))) (q (q (w 0x276605089d88023 0x5213fc0a104fd 0x28400b40158142 0x29960508a64802f) (w 0x27aa572c0a11679 0x2845c649eb8142 0x28560508a14967b 0x2df2140c0a10501)) (q (w 0x2841874b7d8142 0x2e360508bae861f 0x1f6a591c0a11645 0x2840aa47db8142) (w 0x2ebe0508bfa82ab 0x3312474c0a111d1 0x2842464bfb8142 0x194e0508652891b)))) (q (q (q (w 0x252a4bcc0a112f1 0x2842fd494b8142 0xc36151830c8143 0xb622fdcb010d59) (w 0x17c433086a9047e 0x167a580c1a5133e 0x20f421a4c298292 0x945fc87170296)) (q (w 0x2e42fd8aae907b 0x9457b8717033a 0x1db452185fb8eae 0x159c2b484351a0e) (w 0x1bac094859e8eaf 0x13a457bc44d08aa 0x29436484d70eae 0x13a456c8bf914de))) (q (q (w 0x1d5c57b81ae8eaf 0x15a453786c915b2 0x1d5e27480a50ace 0x318a643c21902fd) (w 0x1cfa3abc4d70eae 0x1cbc2e286ad0612 0x356c3a58c870e52 0x13a456c81af0a56)) (q (w 0x28a40238005004a 0x1b2426b80a514de 0x1ab4202873a8e5f 0x1ce405b80b909fe) (w 0x9453786c909ae 0x1d6c2e286ac8e73 0x1ce45a383bd0172 0x1b2426b81af0a56)))))))))) (q (q (w 0x945fc8a6f014a 0x7f441240b98e5e 0x308422341af901e 0x6bc052872f0172) (w 0x135c3648a6f004a 0x7f601f887e8173 0x2e6408784ff0086 0xf9427f4447808e)) (q (w 0x1cac3b484471842 0xeb42b6877b0efa 0x135c05c842d085e 0x9453780a50d92) (w 0x11e457840b98eae 0x97434343e589fe 0x2e2c6810cc6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,10779756650938334606390874889960962898313741484036),(3,77380144655275690619642016),(4,574474002033391393989526339718),(5,1805979735667294212),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(20,846777897163235461),(24,98967322140813),(35,4353823459645763911687),(40,1035941177416278159),(52,21763099804354644795244548),(59,7969916788280344584325),(80,4685803656946319460251749147918469),(82,51682885673001),(83,108902321440319556095613549205903391113220),(84,119989023840511190087385094),(92,2069053393877600293191876914520085),(94,972878685320405128),(95,896324638145159302),(96,118209647952019),(111,160630891384678872741281714289791249588230),(135,98531217785703672605704233),(145,999903581619535899),(147,1013430876397641888),(152,51131653275669),(156,7969961814929762943112),(161,62128782958640),(170,7121298999747664085137),(177,9445818456959310438560),(178,131399223705680),(179,8301940157860812161172),(180,9445818460806728720560),(189,10773132750418941878276),(190,10773348923201055662084),(191,10773348927599370608644),(202,6510092336),(203,279806488954918483400289959984),(204,69823878703367138647023751),(208,2150190453584585897409895756611588),(214,10847144907794660253702),(215,19608283403269404873228440717695819780),(239,53330676531248),(240,9445818455307559698592),(252,70124486732196270763475077),(253,174826644299830),(254,722987208006798498413236248580),(255,1806001728584532012),(258,4353895526038042386439),(260,310774765319159813),(261,35738289045525),(262,12483674284),(265,32040334703960659788636198),(274,9002839870919159234708),(275,140752589430967),(298,131957436235919),(306,802215371554238147716746117124),(314,531481387455733807),(315,277330607695589446404865884176),(319,106115355779217),(320,132504104681649),(325,4353927053985890885673),(336,8187977793),(339,163425616602537183589726994436),(350,3800484172986658922532),(353,846777897163456660),(358,855785096552554646),(363,34088551759894),(367,105007051751446),(369,35665710034617308832768041),(376,4362584096),(390,4353872999242873102374),(391,1085473625417883808),(394,119859586490514),(413,12886450356),(415,53332488618049),(416,9445746397715198877729),(421,9002880406064719110308),(423,531470389923471382),(424,3910993502292410744876),(426,12953575596),(432,9224471039422762541239),(453,7248511027),(454,8560194581487600410695),(464,216060880781411),(465,108311694327940),(466,109411205955716),(467,116008275722372),(468,124804368744580),(477,4353854987594686193683),(478,11953940561512800755716),(479,11953940565911115702276),(484,125358017413317),(485,112163609419908),(486,125357748953220),(487,71637415128356456089854150),(497,12027664488512367419398),(498,19608263110958699054210744291680600086),(499,12027736550504854511622),(501,1044962122311262409),(508,1035945575865450695),(509,963883583378350214),(510,1035941177416278150),(511,1035945575865442438),(522,2292182188181057955849465059819566),(525,73753035317191154398240964),(526,16845021249),(527,69520245219352135872135336),(536,4353918040736906272806),(537,723412732851211657365709363813733505663587452469607997444),(538,15053020595190753755202),(540,112709740839044),(541,1835229),(542,4362584112),(543,113809252466820),(545,531481386717470727),(546,120406322233476),(547,29781351930046359301464341831414428459800241168388),(548,224307217989731),(555,16779059393),(582,869298094524989612),(590,62128917159968),(616,1080987069898621072),(617,125906229469331),(634,1031430430090764457),(635,815244451354149009),(637,51682885550102),(640,972895731106570438),(643,118779396995075568186834948),(645,569517405619501529370367164550),(659,869298094323564692),(660,52232909922324),(671,123314344747336099095494722),(676,436895898468458528),(680,1013428673481703560),(687,53332622876737),(689,77379554490087314904653984),(695,828762947488743560),(715,9445818456959444656288),(717,436900847076114449),(722,8855509135252101005375),(723,5704704053),(729,7933005276386621046932),(738,110620881945344068062658601),(740,15436906723),(745,88255311515560969450618884),(749,972878685320413319),(752,1062977070777794724),(755,1071984270166614182),(762,67707741933638032379003028),(765,4560663022661506836442569086419013403718885382),(766,5071206587893929989214439466221718),(788,554661822510572996616568700944),(793,4888516331427128422211278550925446),(794,7933005276386621128854),(795,56826302738913760392159305),(796,132506252443793),(805,13429734148748914294828),(809,1126030763625996460),(810,131957302001836),(811,131957301805228),(812,130307430383788),(816,1648379043718479918),(817,1648378493358686254),(826,1080995317645164718),(845,1153043558652370966),(847,531454996156563478),(878,9003029041896664555698),(880,1085498367181308087),(899,1751936540138848260),(900,53332018872340),(901,1769950938648330244),(902,1787965337157812228),(903,9445602263833815408807),(904,1751958533056086060),(905,1823994134176776196),(906,3318039),(907,1842008532686258180),(908,59380406575172),(911,3318029),(914,101709120962600),(915,7933005268139679858836),(917,3219749),(918,3252517),(921,3350821),(923,3252519),(926,1769972931565568044),(928,1783483730447679532),(929,14352044320389790793794),(930,1819512527466643500),(931,1842030525603495980),(932,2271892346101135253292025345753104),(933,6107603004),(934,14499618272979467206722),(935,14942340130748496445506),(936,3187007),(939,252569994738768152009562726421),(940,4353823459647710224403),(942,3252549),(943,3318085),(944,1080924390957080656),(945,9003096605238333579460),(947,3252551),(948,3285319),(949,79327752305866716618299290681829334185998049047797764),(950,218259904036963),(951,539024882934187785393132246098574684766212),(952,14610298737421724516418),(953,16108069005),(954,8523251547150365327510),(955,7181475876),(956,3318097),(959,3318111),(960,436899746289025041),(962,9445746396616225054880),(963,756685010740740136),(964,119989097627488584571437060),(965,900800198816596040),(966,80273342496852),(968,277331515718200808123054522372),(970,864771401797632064),(972,1080944183911415920),(974,963850593599782998),(975,819735405523927094),(976,1008886589873487968),(977,7969862727490079981701),(982,34156176199688195116933124),(990,7121271975400583651463),(992,127008023060627),(993,34088551882790),(994,17614096554156082120668585983660638252),(995,67076719550524),(996,1153054010859249809),(997,810728206269186100),(998,75321915809860),(999,1085491220020134095),(1000,132504104698001),(1001,1085493419378811013),(1002,8449455565305607004329),(1003,1085494517548261569),(1004,6778691661),(1005,1031448024156020871),(1006,1085495068847775951),(1011,62129185521700),(1019,3910998008641085620268),(1024,73752924623199417563578428),(1032,7248289851),(1035,454900949786730537),(1043,192420978090061),(1046,2150098844208105591415719610859524),(1054,17614238565689860465460725778475008006),(1056,9445818439364641202336),(1058,77380144857964065217847501),(1060,32989040254996),(1062,9482599339721070387333),(1063,828762948696899734),(1064,866593694353647577590737289238),(1065,508962288129409041),(1067,508962288129548305),(1074,88307218276415273619333431261733084637592206937473028),(1081,132506655170726),(1087,88255274414892394825711620),(1092,454914145604149284),(1095,247610980067397176060280905734),(1098,508966136890007569),(1101,999917328065257622),(1102,463922444504809545),(1103,508950742586228783),(1104,59379802611780),(1105,8302025743848535761056),(1106,4353895510643671613462),(1107,53332018733109),(1108,140753462083795),(1109,51682885394454),(1110,531458844581601302),(1111,50583374045204),(1112,14497276114),(1113,10134519892),(1114,1013428127551529110),(1115,119859049816219),(1116,1013428675763421320),(1117,101716972797992),(1118,972883634733367432),(1119,531485236082286662),(1120,972883633726734472),(1121,32040039506532928642973762),(1122,106113208074382),(1123,8302034753247350628512),(1124,1153054011261960364),(1125,119303454752840),(1126,119303454769224),(1127,101167352037526),(1128,864758205913063477),(1129,101167352135830),(1130,101709120978984),(1131,8560329705973257527465),(1132,8560329705974398525606),(1133,495452589698629654),(1134,1013428677844287638),(1135,977386678698704960),(1136,12885778485),(1137,999917878962102407),(1138,436899746557763649),(1139,3173137230899041058820),(1140,106115355779241),(1141,106115691282516),(1142,123157449801782),(1143,30240126828564),(1144,262470492037476332793191841836),(1145,100617462055062),(1146,968384434159108228),(1147,828762948696719423),(1148,140750441873584),(1149,72846082639502610793832584),(1150,101708449873960),(1151,8560262140434176327816),(1152,105015844151461),(1153,508962289740021777),(1154,12819292332),(1155,810736450055700532),(1156,88517129175104),(1157,963858837386477632),(1158,72846340790327503502999688),(1159,391858251249369095),(1160,1013414380501647502),(1161,1013428677844189334),(1162,67103352950426848959185046),(1163,869295893219803272),(1164,382843355748802580),(1165,140752589619408),(1166,8523301086745796616327),(1167,77380144857964063808397509),(1168,8560158544446727987336),(1169,62126769414176),(1170,10134519894),(1171,72845197092194933510815880),(1172,62129185718332),(1173,972888030498160785),(1174,7121289990348647751840),(1175,1153058958460068023),(1176,486439340847964181),(1177,262468981064678267941168398340),(1178,247610980104290664207699984388),(1179,73753330478608783041462468),(1180,391853304319385607),(1181,32989040255012),(1182,2150183033198643116711202311913476),(1183,508966138299252772),(1184,9002839869819446263869),(1185,531458844581601318),(1186,486444291267928132),(1187,9003074085041039228997),(1188,454892702644117542),(1189,7010591510957923836054),(1190,53332018872373),(1191,463926291520200745),(1192,8412616123095850721344),(1193,262474118076930293647676858374),(1194,9445602264932790042685),(1195,633898146676441616215547707565),(1196,9445818464106941382829),(1197,77380144857964065150599372),(1198,16845750444),(1199,35737685065760),(1200,67077793128493),(1201,454914145604223049),(1202,114905475416096),(1203,15905800284),(1204,8412616116498780954676),(1205,50581897388052),(1206,8412616117598292582454),(1207,67076383940677),(1208,982960057972650308992139182084),(1209,81919790981188),(1210,2542554481192389224809701849963980465361043508),(1211,6641476438213530296372),(1212,1040433780048076967),(1213,508960089106333704),(1214,508960089106333764),(1215,4353927053983474966566),(1216,59379802611732),(1217,67627213692996),(1218,106115557138606),(1219,6174695484),(1220,50583239688252),(1221,109963310071862),(1222,382843355278901268),(1223,900799097895395409),(1224,436895898602676292),(1225,53332622876704),(1226,4827785482278566801817606686490711),(1227,137454927175870),(1228,15973703870),(1229,122602056810528),(1230,7121298999747529801873),(1231,4353927053984011837481),(1232,531472589483565078),(1233,137454927200439),(1234,454892702174330888),(1235,6174507059),(1236,50581561843732),(1237,972895731106103391),(1238,855785096552300595),(1239,144294679154210597108698960016868626284550),(1240,15973728443),(1241,88517196365904),(1242,8892267485169968095374),(1243,2662693),(1244,46733271146546),(1245,5704687666),(1246,81919790981202),(1247,68916151280405058473836608),(1248,67077793423452),(1249,67077793030189),(1250,968375085693042824),(1251,9445773403368434622639),(1252,680108420758126662),(1253,554007631661555782),(1254,8187977788),(1255,508960088569397265),(1256,9445818464106941358256),(1257,531485236082139206),(1258,5704917069),(1259,77378373754333815486283921),(1260,9445602263833815285905),(1261,636364051456599911014700556424),(1262,5704925204),(1263,131407143190700),(1264,5192891141994123632034088530215056),(1265,8302007728900404797638),(1266,1013430327178879174),(1267,972895730301067411),(1268,454910296507842580),(1269,68009198656824039009681556),(1270,77380144848956314797605031),(1271,1126023616330735799),(1272,140754267414711),(1273,9003074083391569952837),(1274,896317493198864519),(1275,828761847171096613),(1276,77379554490088415020318924),(1277,4353895523839958917158),(1278,1071984270167023782),(1279,569517707998579925213238411432),(1280,1013420427144495249),(1281,70126110225834137407889544),(1282,554007632735428678),(1283,77380144799408473029337248),(1284,69520245219352135872159912),(1285,67077793423420),(1286,633900866575063791049565986994),(1287,972878685320429701),(1288,508946894630821896),(1289,77378373754333815083688096),(1290,1153027619828441233),(1291,77380144655277889710121120),(1292,106115154362518),(1293,7969930299079226622021),(1294,869295895434641574),(1295,1013428677844287686),(1296,9224412490427845296295),(1297,846777897162416149),(1298,105014636109975),(1299,5839167508),(1300,160629894463674604902762688713921931845639),(1301,463918595878494230),(1302,1044962122310688903),(1303,51682885672982),(1304,594283158540450264216363139238),(1305,1022420481855627428),(1306,1022418282630906004),(1307,130303671771268),(1308,360328106927792145),(1309,454893802491289620),(1310,508966136420106257),(1311,77378373727311667765043360),(1312,8523224525002509566087),(1313,10779756650939664321236298976961125621519092097031),(1314,4353927053985152835622),(1315,7674750854956036792455),(1316,8449437547608159715461),(1317,140754267127919),(1318,1076461478293684399),(1319,62129185718308),(1320,9445818464105330507885),(1321,60480052568102),(1322,70126220906302428157116551),(1323,137453853196399),(1324,137453852549183),(1325,8486367012868504215616),(1326,77378373727311667563593878),(1327,131953542955062),(1328,56631627399206),(1329,106115154485398),(1330,132507124637873),(1331,1080943081043664937),(1332,8855337954475728314409),(1333,9445863491304303337649),(1334,1013429225250160692),(1335,5839167541),(1336,12685050031),(1337,114903864623112),(1338,1071984270167023814),(1339,106115154460822),(1340,1153054010657718444),(1341,531458295094239270),(1342,8892371076209278525576),(1343,1499317),(1344,9261364533069014925476),(1345,140752387948716),(1346,7121271975400583823510),(1347,123709488111800),(1348,454896551270432809),(1349,508962287257034793),(1350,9445858997602965242062),(1351,59380406648868),(1352,508960089106317320),(1353,508960089911697440),(1354,90716488089668),(1355,56826302738913760392159300),(1356,968389381894357087),(1357,91820294275113),(1358,123314603042287727034376258),(1359,463926292258414633),(1360,125359158239381),(1361,140754266480735),(1362,1085473625686278304),(1363,508942496047636512),(1364,7584178224),(1365,65289927187904618030088327),(1366,22542538678277),(1367,531472588946726931),(1368,26391030702085),(1369,118210453495989),(1370,53332421550148),(1371,35737148137504),(1372,463924642386993193),(1373,972895731106570441),(1374,981897982156210240),(1375,4353679326865501896711),(1376,869299193969549462),(1377,53332018855968),(1378,4353895502396931825702),(1379,508966137896763471),(1380,508963389520388169),(1381,876604),(1382,508962289740324900),(1383,999917328870719511),(1384,59380406689828),(1385,891803995751981191),(1386,3910998008641286946860),(1387,382835656684118022),(1388,876636),(1389,4501537032622733484087),(1390,972895730905170070),(1391,6174548027),(1392,753723),(1393,6174711875),(1394,132506050896044),(1395,30239858483222),(1396,4353679326866038972454),(1397,8560118013149324804231),(1398,6174416941),(1399,12080816263),(1400,32040076422541273222185026),(1401,8188035137),(1402,531481387455406087),(1403,436899746557763605),(1404,59380540940324),(1405,4353895526039653310496),(1406,140754267332798),(1407,860252403705200678),(1408,906207776201111578945023041577),(1409,9445818460808339390640),(1410,59380540940356),(1411,1153054011261960382),(1412,8781695141208057897161),(1413,1085494518957662409),(1414,56631627014151),(1415,59380406452284),(1416,108312969494662),(1417,454914694219014180),(1418,36876591371251481760382997),(1419,64878367359026),(1420,9224412491528900444350),(1421,8892371097102147199144),(1422,17613731421257453758138504710075760644),(1423,130856783429755),(1424,6641575525653079162932),(1425,8043748802220925706372),(1426,999919528229519510),(1427,2271899778577775274351287710793772),(1428,9445818460806795624557),(1429,6174761020),(1430,14905446628855839596585),(1431,8892375605650314944687),(1432,495452590638030889),(1433,1085489568940482741),(1434,981902380337037398),(1435,8892371097102147199126),(1436,130857119236286),(1437,50583642480708),(1438,8892393620048556196009),(1439,454903699236519941),(1440,463901000940683272),(1441,9445804944510892564678),(1442,9445818460256838688944),(1443,144296340648633082010574631419854062665732),(1444,9002961468658854166676),(1445,999917328065020051),(1446,9445746381770938818708),(1447,9445804950009457393862),(1448,1153054010657595564),(1449,118209849516210),(1450,62129185620016),(1451,1126021966526472382),(1452,531472588476825619),(1453,490917101146767368),(1454,648571678293106761),(1455,9261364504478491115668),(1456,999917328869679127),(1457,6789217026189180969033),(1458,508962289740324932),(1459,9445602261634590081040),(1460,1080983771162443888),(1461,70125667467949770584162437),(1462,16845209692),(1463,7248511067),(1464,8523395679932774949014),(1465,67075914219597),(1466,70126220951332925597876358),(1467,8560262142083443769477),(1468,8191327264457543311495),(1469,8523395679932774531204),(1470,9445818464106941382801),(1471,67707741920127233496891540),(1472,1153058959735111855),(1473,436892599463739424),(1474,100062068449334),(1475,32040039506532928844300354),(1476,3210116318229397168136),(1477,55531914502217),(1478,132506654875825),(1479,463906499438460975),(1480,4353895502396998729735),(1481,531481387455881295),(1482,109406776270916),(1483,8892393620047616409769),(1485,120411020517574),(1486,3959857188),(1487,8191210109287264649254),(1488,67077457584181),(1489,1076486768202145926),(1490,122608969900183),(1491,67102983767830900373586054),(1492,1035950524204638342),(1493,7969898764534845538437),(1494,7305658333200229924999),(1495,633883637721715640168799756436),(1496,454910296508121096),(1497,569520428118590078569229238409),(1498,15101255890),(1499,77380144830940816776732848),(1500,999917878962176183),(1501,131404995559591),(1502,7969822201690503389317),(1503,14315123789751604518916),(1504,508966138030718993),(1505,950370032092782724),(1506,6198763614035793461288),(1507,972878685320315015),(1508,118759605018759),(1509,8855513613009849483408),(1510,7969961814929628725395),(1511,122606351818844),(1512,72240106916522971331068040),(1513,604184865318294815096062640276),(1514,132506655170758),(1515,1044962120431952038),(1516,549707644132965457773498335366),(1517,73753367372096930460377261),(1518,53330676514864),(1519,508960090515800137),(1520,9003074085041173471396),(1521,243207025469734916),(1522,1035925232349929606),(1523,77380144848956865694474416),(1524,508967236401635345),(1525,454914145604149268),(1526,53332421566496),(1527,50581897322528),(1528,534943488941109478790967432643633641308164),(1529,77380144799411771564171424),(1530,14362787959),(1531,5704925252),(1532,67),(1533,1013429776952729733),(1534,34088551882774),(1535,508962287592579113),(1536,6510256195),(1537,9445732869321916678294),(1538,5704802357),(1539,77380144799411771899830473),(1540,1126026915335356591),(1541,68009493813735866452066452),(1542,1153058959735447774),(1543,8560257638483816398993),(1544,1153054010859184318),(1545,35737685082132),(1546,14610330271413866733609),(1547,46733606707253),(1548,8449437547607555735699),(1549,119859452272786),(1550,1153054008711512233),(1551,7248511035),(1552,243207025671061508),(1553,8449478083853298245780),(1554,140753462108350),(1555,140753663287486),(1556,53332488618001),(1557,8523413684433733386406),(1558,1076425189040603206),(1559,304565289593016104762596712514),(1560,999917878962176135),(1561,999917878962151559),(1562,972895731106242695),(1563,81917643235378),(1564,67624126308374),(1565,4501537032622733451317),(1566,382836208453361669),(1567,1130525566757953671),(1568,65289115423060840871428228),(1569,1080973868241920017),(1570,508966136890007593),(1571,9445746396616225120464),(1572,9003056070092773687460),(1573,7969930299079227113605),(1574,8781695141207319584934),(1575,131957301805245),(1576,999919528296767623),(1577,508967236401635369),(1578,35737685082148),(1579,212949263467218831024366600196),(1580,18777556485577715617030788684892504070),(1581,1049465172316979241),(1582,53330676531260),(1583,9445818460806795878576),(1584,569519521424225367597751271558),(1585,53332018872388),(1586,680108418610380838),(1587,972895727750643848),(1588,120411020517526),(1589,999919528296767638),(1590,72846340934460285912645768),(1591,1085494519158989001),(1592,7969898764533436170375),(1593,7969898764534979756167),(1594,2150158270771006118245676865765422),(1595,1648379043718479911),(1596,8523224525002509721750),(1597,1013428677843796115),(1598,51682885648454),(1599,8449437548707872800916),(1600,1013428127752831126),(1601,7969898764534040232086),(1602,100617260679318),(1603,10773389486384832880644),(1604,116010759012502),(1605,69822882502617717389164677),(1606,62127776063527),(1607,119860593524820),(1608,99515802632276),(1609,1315888263552030488972578404796024352996900868),(1611,67076383842349),(1613,1085491218207965360),(1614,15089819494550180372486),(1615,53332018757692),(1617,67103426629303556386209934),(1618,67707741933633083905573009),(1620,1013431976379072695),(1621,73752924623204367514050724),(1622,73752924623204365970473093),(1623,252559716987521837668862312452),(1624,50581092057133),(1625,77380513590157164810723488),(1626,84024698282161779601981458),(1628,999917878961578119),(1629,1319612968828518444),(1630,8892344050210917433480),(1631,8523409192380991725769),(1632,972895731106496695),(1633,262460819671553603842240454660),(1635,123709488152759),(1636,1071983720276877513),(1637,262463237744553761983627837444),(1638,454917444139032612),(1640,130305551278212),(1641,1130525566690705558),(1642,8781650096413811916950),(1643,71939646596753318401589398),(1644,6510215200),(1645,53331213156369),(1646,53332153114644),(1647,2150158272886700134584118252052486),(1648,7248502869),(1649,2028404386586195586886435954900998),(1650,508967237542551600),(1651,1008926177124515936),(1652,262470492037476332790507159556),(1653,122105418783588137889505312),(1655,153825244147689483557369369362417890902020),(1656,4353927053983005065238),(1657,999917878961954963),(1659,8191327264454791561351),(1660,968378385838825638),(1661,968389931314954423),(1662,549710667369995835210221011076),(1663,8744770122914773704864),(1664,7969898769482647863429),(1665,8560329705974398263431),(1667,119687567288493311217205314),(1668,5704745013),(1669,1031424932129947781),(1670,130305819279501),(1671,17614096571487847391846150224063021060),(1672,262471096943157547919076810818),(1673,122060287959238),(1674,1071983720075411495),(1675,1652879341253935148),(1679,90713736257586),(1680,1071984270166999175),(1683,968375087236792486),(1685,463901001410486280),(1686,463904850171043881),(1687,18777597050402363529304283675741339692),(1688,8523409194030259167416),(1689,6789217026189516513353),(1692,531458844850053158),(1693,122407539720160235898421252),(1694,6107603012),(1695,55531444805705),(1696,1643872141999194156),(1697,2150098845719447346883892655210500),(1698,454917444138770437),(1699,463926292795170823),(1701,4021845109567419392038),(1702,15089936610131060293671),(1703,68010268698602296885641361),(1704,17613609726801645310645872814238875652),(1705,508942496182009897),(1709,7248535643),(1712,7248240693),(1713,62126769553453),(1716,67076048461901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080943,get4 s2080943 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080943 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e626b80b917ed 0x290c27f83db0865 0x29436484d701ba 0x2df2397cbf914de) (w 0x199430584c70dfa 0x20dc41c87ab107e 0x1cee10d864a8e73 0x245a39fc6e30e96)) (q (w 0x321c0e9491785fa 0x101c39f8c150b8a 0x14ac53782d310fe 0x2d6a169c2a3014a) (w 0x1d1419a86e90432 0x13fc447887f033a 0x14ac35682a305a6 0x1e4c22484350e52))) (q (q (w 0x1c343838713126a 0x1e5c052872f0e2e 0x135c5fc8a6f17e2 0x1c0458342d38d92) (w 0x245c406881306be 0x30522e2c6290e72 0x1942e2814315c2 0x3642008b8900b6)) (q (w 0x28a427f870d126a 0x13cc06382d308f2 0x2fe453786c909ae 0x1d5c06180a50aca) (w 0x2b6401284e90172 0x111c2fd42d389d2 0x1e0c39583a10ed2 0x942b6877b0efa)))) (q (q (q (w 0xb4c216842f075a 0x29bc05286c909ae 0x2e605c875717f2 0x2d341cb82491309) (w 0xb4e38082fd02be 0xbf414d86c51281 0x2c5c446883b0dd2 0xe863158631101e)) (q (w 0x2e626b80b917ed 0x1b9a223c6d715b5 0x25ec35086e30e76 0xf6402f878f15ea) (w 0x24f43a187171456 0x4a437545c5886a 0x31c57b85c48bf7 0x2942b3856917f2))) (q (q (w 0x135c63180250a96 0x95c0e945c58d92 0xb0c1c7862982d6 0x152c1d085c48e5f) (w 0x30c53786c909ae 0x29fc40a45c58172 0x1cbc18b874a8e73 0x1cbe0a8835f05fa)) (q (w 0x2bc439781a710c9 0x2fe453780a50d92 0x13ac06680c70186 0x13fa397c4d70ab2) (w 0x1c2c1f081a703fa 0x10bc39741fd8e56 0x7f43bd80a50ada 0x29bc5fc80c7019a))))) (q (q (q (q (w 0x13fa0fec4d70d92 0x10b423c8a291842 0x2e40fe8738885b 0x1564275842d0b8a) (w 0x1b240528a6f019a 0x78412a41fd89ae 0xda438086f90282 0x1fec3fe890701d6)) (q (w 0x159453781fd1012 0x2e42f481cb014a 0x28fc20f41e18b8a 0x1be20fec2a906b6) (w 0x1cae4f5842d85a6 0xd32397c7031081 0x2c0457082d90cbe 0x267c2f8847d0d52))) (q (q (w 0x10cc2b6473b834a 0x171439d847907b2 0x2fc43cb877b0ea6 0x2ab42ac84eb014a) (w 0x6945ac8a6f17f2 0x135c36481e10172 0x2e42ac83a08173 0x30c53786c909ae)) (q (w 0x23b440440b9944e 0xe8600887ca83c3 0xcb441e8bef0ed5 0x15a45fc80c70296) (w 0x152c56c80a50ace 0x135c63180250172 0x115452188648867 0x6bc275874b0dd6)))) (q (q (q (w 0x31c0668559065a 0x29bc05286c909ae 0x74a0d7c0b917f2 0x2cb4643820b05aa) (w 0x1c1c38984ff0e52 0x1a942b6890f08f2 0x1d2c37386eb0ef6 0x1564570832d17e2)) (q (w 0x1b2426b80c7019a 0x2e45fc8a6f014a 0x2b6205cc1af0866 0x2e605c81af8ab2) (w 0x289a219c3470e89 0x96c3a440b98172 0xfc27f425b84ba 0x167c12d810f03ae))) (q (q (w 0x23c4375819f0252 0x351c023816f0ba2 0x159c68387670e1a 0x1b245708bf90ad2) (w 0x67e4fb86ea821f 0x1ab212dc63d151e 0x17442e68047054e 0x1ce2153c52b1ab6)) (q (w 0x241c60545c58a4e 0xfec2e287fb0ffa 0x1bac340831712ea 0x351c023816b0ba2) (w 0x78406c8c21007a 0x11e423a847d09fe 0x43c1538af108e2 0x2945fc8a6f09e6)))))) (q (q (q (q (q (w 0x33406380c30b96 0x13ac05c89630fb2 0x13b43648ae109ae 0xfc0eb410f89ae) (w 0x6bc2ac810e854f 0x74c11d8740821f 0x11c58e870d0416 0x31c06685d10c92)) (q (w 0x289c4b184eb0dd6 0x135c2ac832d15c2 0x43c05c8bf90d92 0x111c3b7410f835e) (w 0x2fe438685cd0c92 0x2fe4386876e8b8b 0x1a8419a86e88b9b 0x171460f85d50b9a))) (q (q (w 0x1dc2023c6c9008e 0x2943ec85d11ab6 0x3340238bf90e1a 0x258c27589dd018e) (w 0x43c05c84d70ab2 0x17362ac86ea8b8b 0x4bc05382370861 0x11d423f85cd0252)) (q (w 0x1c343a0819d0b8a 0x111c0b780a517f2 0x11c2e886c90b9e 0x258c4ee80c7019a) (w 0x43c2ac84d709d6 0xe2c48740a58172 0x33402385d1014a 0x27744b184eb018e)))) (q (q (q (w 0x2e408784d70ab2 0x31c2764047835e 0x1bac10b817a814b 0xe4a053c63d159a) (w 0xda417240b9930a 0xe4c19b88e8821f 0x4be1af8701072e 0x5ee38086ff1115)) (q (w 0x337a10bc72d014d 0x85c3fc4431921e 0xee41db830f1a0e 0x11c26b8c6302a2) (w 0x1d1a2e2c2b517f2 0x1b9c11986490dae 0xb0c18b89850dd6 0x38c0748799030e))) (q (q (w 0x30722e7c15116fe 0x10d42e786ad8dfe 0x135c2798c63076e 0x11c45d858f17f2) (w 0xedc10b8d068b9f 0x30c2e784eb0772 0x15a415a8bf909ae 0x11c45d85c50ace)) (q (w 0x1c042164217915e 0x222a2e2c7ef13d6 0xd7c21645cf861e 0x96c0a8817b0b9e) (w 0x135c45d8217137a 0x1f7a10bc565008e 0x173e023842d819e 0x20a4374c29d121d))))) (q (q (q (q (w 0x20c386811701d6 0x3240a888671a0e 0x204c1dc83b1076e 0x2fe426b86ff18c6) (w 0x33c409473b8186 0x1cec3a4cc1d0e7f 0x2b3449880a68e77 0x341c39680a78c7a)) (q (w 0x1cec27583b9076e 0x2fe402384d70b9e 0x1f6421845cf842e 0x173c39288d5053a) (w 0x15a45fc804709ae 0x1d22218c8af0ace 0x11d456345cf82f6 0x1cee31e8d5b15e2))) (q (q (w 0x173c5fc84eb076e 0x85c02384d7085a 0x165c3fc42178862 0x1c044b1873b0fd2) (w 0x135c18087ef0fb2 0x5445fc8565008e 0x1cee60e88128b9f 0x10c42e7821709d9)) (q (w 0x37427f421789ae 0x31c212870d07a2 0x135c0a2859f0922 0x11c3f1808317f2) (w 0x131404944318d92 0x1094161822b096e 0x1e541e881870076 0x36407180e909fe)))) (q (q (q (w 0x22ec39c843116fe 0x30c2c784d709e6 0x1f8c30e86c90106 0x33c3fe4431808e) (w 0x29c41f84310b9f 0xedc4a88d070e5a 0x318c66e83ab0772 0x11c5fc85cb09ae)) (q (w 0x11e423a8408814f 0x59c4b1882e8773 0x11c3f184d71176 0x20d406185cf02a6) (w 0x135c10b80a709da 0x57c4de85c4814f 0x85e02384d70fde 0x10c6380815f0e55))) (q (q (w 0xe642e2c33906a9 0xd541c9472b872e 0x1cac13c8285130a 0x4741e889c88e57) (w 0x1d2628f808311f6 0xe6c2cf8a9319dd 0x943d685fa8eaf 0x18643628bd28ecf)) (q (w 0x541d047698312 0xa141aa43a1802e 0x13fa3b5c3930732 0x148408d80d91a22) (w 0x1fe43ab87670802 0x15a42b38151061e 0x13cc45d82170b1e 0x30c5fc85650d92))))))) (q (q (q (q (q (q (w 0x11c27684eb004a 0x135c276842d09ae 0x1e6210bc0a7008e 0x2dfc0f480e900f2) (w 0x1bec3808389049e 0x261435d83550dee 0x308c47482c90672 0x134c27a81890d8a)) (q (w 0xc042b284f31122 0x2fe46888766885b 0x1b2406c84ff09d6 0x1d5c0a28b7f09ae) (w 0x15a42b384eb004a 0x30c26b84f30b1e 0x13ac1d588008edf 0x1b146118a35062e))) (q (q (w 0x135c3b788830312 0x159418080c30862 0x10c4356842c8863 0x23e2216c0c30602) (w 0x33c48344318602 0x1bfc14984308d5b 0x29c10b842d0e7e 0x38c03c87ca8863)) (q (w 0x148408d81210bb6 0x51406187670802 0x13ac0128757019e 0x13cc2c785690ace) (w 0x85c216830109ae 0x50a39fc431014e 0x2fe457888f904ae 0xeb429588090e02)))) (q (q (q (w 0x200c18b89890dce 0x202438081670ed6 0x1cfc35680cf0602 0x30c053842d0862) (w 0xc5c4004217842e 0x85c457442d946a 0x1b1421682c2842f 0x10c645d842d8312)) (q (w 0x1bda295c3691295 0x3ac1b488d30d76 0xeac21885ce8d5b 0x173e06787248863) (w 0x13aa39fc90514f1 0x20dc06184d70862 0x29c10b80470fc6 0x1e1a053c4d709da))) (q (q (w 0x1c9210bc011002e 0x328c0a04431929a 0x2b9a04fc0e9013e 0x2abc1bc870d01ba) (w 0x1d123b3c6c9068e 0x1d9c3b7cadf17de 0x1a9468f85e08ecf 0x1f823bec6e70c76)) (q (w 0x18ec59e47838ece 0x2c3419688230dd6 0x10941e884ff1842 0x20844b680830c3a) (w 0x941d586c909ae 0x30c3c187690ece 0x29fc212c0250756 0x11342c98d070e9e))))) (q (q (q (q (w 0x15a42b280470922 0x13ac57188af0ace 0xdb42c7870509ae 0x1e5632486ea8ed3) (w 0x1da60538769067d 0x32c439685d102f9 0x11543528d070572 0x1f7c19386eb0dce)) (q (w 0xdec11b83768f33 0x1fec193876f8ede 0x13ac0128ae30ece 0x2032400c8af09ae) (w 0xcb40cd81b9173e 0x20f60758369119e 0x341c3a78801114e 0x15a42b2844d0b26))) (q (q (w 0x22bc01287990ace 0x11c26b84eb15c6 0x23b619386ea90cb 0xdc461c48fb8ff6) (w 0xcfa48bcd690dd6 0x29c3b4886590ca 0x1d3c0a587828ed3 0x942b385691a0e)) (q (w 0xbfc179878391ca 0x24c626b84eb15c6 0x341c3a7814b1001 0x1e6417c85670ad2) (w 0x2b8c45780251262 0x11c05384d709d6 0x13ac3b4879991ca 0x1e0a3b4c0a709ae)))) (q (q (q (w 0x2b8c2b280470d5a 0x29c45784d709d6 0x96c3ab47698ed2 0x167c24884251052) (w 0x9457180c3008e 0x52c45784d709d6 0x945718766884b 0x52c45784d709d6)) (q (w 0x1594683874f084a 0x29c57185670ad2 0x10b62168820884b 0x135c2758455122d) (w 0x5145bf80d9085a 0x10941db844d0b3e 0x22bc061858f09e6 0x135c05384eb0756))) (q (q (w 0xae2212ca7f0ed2 0x109443247578d4a 0x1e642754425814e 0x109621280a709ae) (w 0x96c4b687491051 0x1f8440f842d0b96 0xeac45780c3008e 0x10b626b86c909d6)) (q (w 0x147c02d8b890fd1 0x1fbc0a9811b022e 0x1fc3d74767808e 0x2dfc08b8b8902ce) (w 0x51c3b3814500ce 0x1c1c389871b0ede 0x36405b80dd065a 0x11c279847909fe)))))) (q (q (q (q (q (w 0x1b2427580250186 0x1d2a3b3c8af09ae 0x1d9c3b4caf1065a 0x2fe421280a7085a) (w 0x115419686ea885b 0x10b43b3c4d709d6 0x28043f4442d814e 0x51c3d280671712)) (q (w 0x1c1c389871b0ede 0x36405b80dd065a 0x30c023847909fe 0x135c36484eb004a) (w 0xbfc3f78769115e 0x2fe4212804711fa 0x1d9c053842d056a 0x183c624442d814e))) (q (q (w 0x17b430788228f07 0x208423c847d0bc2 0xae40b585d115e2 0x1b9c3a586a50d42) (w 0x1fec47d83270c76 0x2fe421280470fc2 0x29c21684eb0756 0x338a3ccc4d70d92)) (q (w 0xc9c65882b90ba2 0x324374829d11da 0x1ebe26b84eb09da 0x1fc5c48a6d0231) (w 0x1dbc0a387a700ce 0xcb438387130e36 0x36405b80dd02a6 0x1b2426b847909fe)))) (q (q (q (w 0x1da402387df0186 0x11c3cc87af1012 0x13ac0128bf9084a 0x29c21684d709da) (w 0xdd2216c0a70ece 0x1c6e15c8ce30422 0x1b9a3b3ca7f0859 0x1dbe2e887698eae)) (q (w 0x1f7c3ccc8ed064e 0x200619689288f5f 0x20244b487491026 0x1e642e586c909ae) (w 0x1fa23a4c7af05f2 0xfc3f9860d081a 0x5ac27f85ed0bc2 0xae423c847508fa))) (q (q (w 0x37c35286a115e2 0x18ec22a86e70e96 0x1f7c3f888ed064e 0x1d241d58ae3059e) (w 0x1b2426b84eb0ece 0x109421688af0186 0x20f23ccc047014e 0xbe405387670aca)) (q (w 0x9923ccc42d0f32 0x13fc398803f0ebe 0xae423c847502fa 0x37c3528af11962) (w 0xc9c22a86e70e96 0x1d9c3a4879911da 0x30c2758ae3004a 0x11c36484d7115e))))) (q (q (q (q (w 0x10b41678425014e 0x37e1ed84fe814f 0x502132c5c30bad 0xdac60143db84aa) (w 0x10b61b58c08884b 0x1d261b583650419 0x2a0a3b3c65b0df1 0x37406f4799884a)) (q (w 0x29e2ac80a681bf 0x254436281890f05 0x5ac13247838756 0x20f6394817c8f5f) (w 0x219646f8c83105d 0x17d246fc51f1a9d 0x22bc0618599028a 0x1e92472c58f09e6))) (q (q (w 0x5442c78ca50292 0x1f8c27985990862 0x153426b84ed0186 0x29c0238a2f01b2) (w 0x28bc06c88e48863 0x173e02388af0b9e 0x173a472c65b117d 0x157c2a68431014e)) (q (w 0x109405c4431814e 0x1c0406c857f06be 0x1f8c3ef8a2f02be 0x2e602387250fde) (w 0x22bc061812f0be9 0x296a212c15109e6 0x135c27584f90f06 0x54c43284010d92)))) (q (q (q (w 0x28bc06c8425106a 0x2e402387250ab2 0x200a212c0a70862 0x59c37384f9185e) (w 0x1b2426b88af0186 0x1dac18b855917f2 0x241c3fe88090e02 0x11c39280b9084a)) (q (w 0x13b2023c431014e 0xb6205cc4d715ae 0x2e41a3820b046a 0x26bc49a86490e82) (w 0x1b9c22a86a50daa 0x334196870d0dd6 0x13b42758adf016e 0x1b2427c804517f2))) (q (q (w 0x6205cca2f09ae 0x1fc03c87b709a6 0x156405c401980de 0x11e53780a7008e) (w 0x29e19181770571 0xef205cc4a317d1 0xac463c442588aa 0x85e00a82168863)) (q (w 0x1a121a9c3530419 0x97c1bc44d78cbe 0x8ec0d645cf868e 0xb92324cb59155e) (w 0xd0c0a047838372 0x186c47481f28f6f 0x45a432c18909ea 0xd4a457c06f01d2)))))))) (q (q (q (q (q (q (q (w 0x1bc0f4435386ae 0xecc68748fb8366 0x6ec30781ee922f 0x24c622784089253) (w 0x1812023c1af008d 0x1dcc01d40098012 0x108a4a0c5e1035f 0x295a4a5c4b50786)) (q (w 0x19a4301494d8aca 0x1e060a687808cd3 0x25b630a83f11405 0x33424bac9831381) (w 0xde2f185df006e 0x260e32f81a90bdd 0x1a0a20ac6430829 0x2a0a23bc68708ee))) (q (q (w 0x12445ca49af96a2 0x19341e085e09393 0x308c519803693ef 0x289e24886869407) (w 0x109c215848107fd 0x50412a86fa9453 0x24660138918945f 0x72251fc9f50749)) (q (w 0x66c16e4a438486 0x15542a188f094af 0x296e11d8ad48a87 0x1ab2536cd410c95) (w 0x12dc34c4a6f8afe 0x1b7e36f84ec9507 0xf861f083df19d1 0x179a56bc1ab1995)))) (q (q (q (w 0x277e17282af13be 0x9ee143827b0419 0x102256dccbb02f9 0xd142194ae38922) (w 0x2bde12b81d88867 0x245a580c4a11471 0x1c3c20f49178736 0x93c1754b0d85ca)) (q (w 0x2c760418920962f 0x2cf61e281930bc5 0x1a425a8c0530c09 0x23a40f84b5b8cb6) (w 0x2dfe338860296fb 0x2e261a980e50ee9 0xc04041897916f9 0x5440758a5c96fb))) (q (q (w 0x26e614e89b894bb 0x5c00880150f15 0xbec0c48a028f17 0x8344bc8b7e9407) (w 0x1ce039896c92f3 0x34ba4b6c60b17c1 0xf6c4d14b7f8cba 0xae21edc36901d6)) (q (w 0x17c0eb4b9582da 0x2f4e2368d0c9733 0x2c925f0c519197d 0xaa46854b258b02) (w 0x27de30b89f697d3 0x1f22575c2f915d5 0x1b445ac47c98dfa 0x2abe3688aae96b3))))) (q (q (q (q (w 0x2cf246fc15d11bd 0xe7c4994b3d8d8a 0x24d61cd89349267 0x223a034cbf900d1) (w 0x1b3c4cf488f873a 0x219617d8864933f 0x1caa097c2fb025d 0x1bfc003472b85f6)) (q (w 0x37e36880de800f 0x2df24c1c6cf1305 0x1b344fd4b7d8c2a 0xe6e1cd893c93f7) (w 0x34c2221c6d10885 0x1c045a6493d8af2 0x27e009809e969b 0x10520fec2ef03f9))) (q (q (w 0xe741f044158c56 0x280e3628a0287c3 0x2b125bfc62d16fd 0xc0439d41a98352) (w 0x1600286488e77 0x324a15ec1730579 0x1b4400146498d9e 0x2b164998b468007)) (q (w 0x1a447c041111d 0xbdc5c4400785ea 0x2e261998d08968f 0x27a49ec51b1279) (w 0x1b3c0d4409f8882 0x1636880048353 0x13ba5f8c62b18b1 0x1aec1764bf78762)))) (q (q (q (w 0x12d425480109807 0x74c00f80689813 0x345c331406983ae 0x48455084228cc7) (w 0x302e03a81189543 0x1046208845b0795 0x25e260fc6bf05cd 0x241417286bf055e)) (q (w 0xef459d49798372 0x30be3af84329847 0x50261cc57316d1 0x31262be809d813a) (w 0x235a62cc2450419 0x1d121d4c3a9074a 0xaea46bc31b0652 0x3234120429f853e))) (q (q (w 0x318e13681d88483 0xa740b9816d0005 0x137427e400397f2 0xeee26f83ba98f3) (w 0x320e13782730f49 0x10c617c80e50861 0x2b2646c2f7023d 0x121400a4c93812e)) (q (w 0x37455f4c9588b6 0x22be18088ae957f 0x27ca3bac3530ee9 0xa7454449f38c76) (w 0xcbe1978ad49933 0xa74650c1a505b9 0xa4c18083909947 0x32de0d289fa994f)))))) (q (q (q (q (q (w 0x32fe14982fb0721 0x331617d81810589 0x175a665c5731819 0x309a2ebc175076a) (w 0x1943da4c2786be 0x334618b8c36999f 0x84a057c0af0f49 0x235c6754213834a)) (q (w 0xd1c12c837899bb 0x1946314cdd99ba 0x2be40e68a5298c7 0x33ae556864899bf) (w 0xe52141c2830419 0x13e2676c35f02a2 0x29721cec39d073e 0xbdc1cb4a5d85ee))) (q (q (w 0x18ec2ee4cef82b6 0x34160ff875499eb 0xdec1bb82690865 0x341e035811684d3) (w 0x189252fca5f1025 0x34262f285e10b8e 0x7641d5863b02d6 0x9c40328a390d0e)) (q (w 0x12b410b4a398802 0x4ac42444ad8972 0x262c4014d0b825a 0x9a42e788d69317) (w 0x36c3c442698e9e 0x18ac316876081b7 0x102401083be8ec3 0x137c3ac4789881a)))) (q (q (q (w 0x84033871d0e16 0xf642218409081a 0x116c2ee406797f2 0xd3c515471d88be) (w 0x12ac25b8010869f 0x236c16a85f28957 0x235e2bd8c388eb3 0x1e824cec2911339)) (q (w 0x18c0ec4a2b80de 0x1cf418c82b89873 0x6b4657873502f2 0x2abc16d80dd014e) (w 0x19d20bcc29d1286 0x93c2ff81ad8912 0x1be435c8c030a2e 0xec45b243198dee))) (q (q (w 0x15dc28c850e8913 0x18044ab820c8e6b 0x1adc36c86db165e 0x1bfc3328b8d0dea) (w 0x1ae439a4b2f86b6 0x152c4384caf93de 0x32bc4438d0d95b2 0x32be412887d07da)) (q (w 0x5841ca83171595 0x128c44387bb0e02 0x218a0b0c35b093e 0x1d8412b8161195e) (w 0x209444988991552 0x20ec1968aca82c3 0x1dda554ca630f77 0x2cbc305888d02e6))))) (q (q (q (q (w 0x209444987bb02c2 0x226424f87608eef 0x1eee07f8aa88ec3 0x20940b08613165d) (w 0x1ddc3fa88d11126 0x203a0b0c6310c56 0x21f441281610f76 0x1dde07f882482c3)) (q (w 0xf440cd8c891901 0x18b436385ed0bde 0x1ddc44388250c5e 0x5860b0887d1a1a) (w 0x143a317c66714e9 0x2ddc1d146678d66 0x1dde1378bdc8747 0x35423ddc01f03a5))) (q (q (w 0x22364a18825833a 0x2fe438685470ee1 0x234607982ec9127 0x13e253ac4550c95) (w 0x2aa65c984750d4e 0x70a5c9c63d0d05 0x2f76301860100ae 0x1ec2509c24b1425)) (q (w 0x15c1764c8980ca 0x24be2b9892e995f 0x28c2686c3b11609 0x1822518c3d10cb6) (w 0x143a687c50f0d7a 0x541fe4d118d7a 0xe9c50f4d178902 0x9e40f44a1f874a)))) (q (q (q (w 0x19bc1f986009a33 0x191431e8ce29a37 0x2fbc56f87409a3b 0x1e9c04088029a3f) (w 0x2f5402b88729a47 0x2e561988b949a4b 0x31d64c48adf18e9 0x34a61d283a70a1d)) (q (w 0x34be41880471065 0x283251cc4a31471 0x87c106895d0622 0xd6c4e383970726) (w 0x271e15782808623 0x1b9c506c6d50829 0x2832698c55315c2 0x2a8c27d4a0d8dae))) (q (q (w 0x2e2c47848db91b6 0x2bac03c83a89547 0x10c417c81b903de 0x10c603c8a2a8753) (w 0xa4c47484f50c3d 0x28ae17d81e903de 0x2bae2c385810741 0x30d41d14d359636)) (q (w 0xfb43e0851d0842 0x1d94186873c8747 0x74a186c3e31266 0xf8e0b78af9042a) (w 0x1e5c16e82a30e79 0x1b2c186866115ea 0x2ec62b430d808e 0x34ac16b82d90082))))))) (q (q (q (q (q (q (w 0x69436581a904ea 0x1cf619383748cc3 0x31f23cbc51b0b79 0x24c261ac4dd0a4a) (w 0x11c3c6493188a6 0x34de25e85b698af 0x504245848f19a9 0x46c3938302891f)) (q (w 0x2a606480a89a83 0x1b3c0d583dd0be5 0x351e26d84ec8357 0x4ea247c589091d) (w 0x162628a8ba70916 0x4826a4c48107f9 0x261c2764d4f8186 0x1c042bb87969aa3))) (q (q (w 0xeb432188a08f2f 0x15062a08b6e9aab 0x2ca5b7c54b1301 0x355e1e5846708b6) (w 0x354239ac3ed0e69 0x3fc6424d598ab2 0x18f41d88b0e9ab7 0x146c07689129abb)) (q (w 0x15dc28d8d289abf 0x359e2c585169acb 0x13cc49283a7074a 0x35ae07685169ad3) (w 0x190c3714d6d8b16 0x35562aa8d549adf 0x2cd26b8c54b0b29 0x10e421f8d6918ae)))) (q (q (q (w 0x5dc3ab443f888a 0x26720bbc9c30662 0x54c04f444586be 0x15c4618457d8afa) (w 0x231e0af88c6933b 0x106e210841b126d 0x298a49bc6a312c5 0x1ef615482ef0f7a)) (q (w 0x1e7249bc9370dc5 0x1e724e1c0d301aa 0x2d8a62bc0e501de 0x1ac3ce4b638ab2) (w 0x1e43ce4d7380ea 0x1b46494d7580de 0x269e4d38a8880db 0x74a317c3f30c5d))) (q (q (w 0x9bc39e4c9384de 0x2a14157820c8e7b 0x2d465a88b74950b 0xdea4f1c3f313c5) (w 0x181210ac21b042a 0xc7c4124d778b8e 0xcd432286ea9af3 0x35f614e8c549af7)) (q (w 0x167c2cc8475094d 0x336e0a48cda894f 0xcb46bfc14706f5 0x2aae17b8aaa9b03) (w 0x33f22b8c57118d5 0x1bf45814d838af2 0x152c4ea859e9607 0x2a0e3288a829b0b))))) (q (q (q (q (w 0x2c8e59183e90021 0x14c4241845d0741 0x12f425883a08a63 0x362632d8c249b0f) (w 0x1f2a4f0c9e10de9 0x18226c5c0f101ce 0x3dc694416582ca 0xe8207bcb7b01fa)) (q (w 0x1f2a07ec4af0976 0x2a32694c10101f2 0x22fa6c6c3e907da 0x1946954d8f87a2) (w 0x364e2a588049b23 0x20926cac29711f1 0x271c1c84d978546 0x366e1e8899e9b33))) (q (q (w 0x1a1a5adc63b16b5 0x2d1469a4d9d84ce 0x363c4054b45971a 0x1a6432d864d079e) (w 0x20343fd86cb13a2 0x72c0238807168a 0x241c3cb43cf896e 0xc3269ac36d1012)) (q (w 0x17c454f86618cc2 0x170c1f18d451662 0x112c1e786171016 0x1b2c33b880f0ffe) (w 0x1fec0d2851d0802 0x11c4038b45101a 0xf445a143cf8396 0x6945988a610cb6)))) (q (q (q (w 0x196c6cd8b9a9687 0x193c0b486910742 0x1fec5a1880b0c2e 0x2b940e58b45101a) (w 0x5a6023880715d6 0x2bac0b4828d15c9 0x202a0b4c047100e 0x196c0b58a5313ee)) (q (w 0xf3c12b8a6503a6 0x2d1440681a502d2 0x11c40381cb0a3a 0x36443d341698ff6) (w 0x95c5c68297101a 0x23c2c58ae4879f 0x1e9c0ad84bf0166 0x11c403805b00ca))) (q (q (w 0x162c35c86f694cb 0xa8c16c83431162 0xec41d9887e9687 0x1d0413b872d1602) (w 0x7540d482111686 0xdb440781a51a56 0x152c4a2472d8d96 0x103c24886950c76)) (q (w 0x2744305880b12d2 0x19dc396880d0cca 0xf3c5328047100e 0x12ec69a472d9006) (w 0x336c3d34a659012 0x2dc29444bf897e 0x1c1c29f830b0a5e 0x6a410887110e86)))))) (q (q (q (q (q (w 0x34ac0ea87290e66 0x1ffc1d9840510fe 0xc2e1ea81a5101e 0x1dc455680b70e19) (w 0xb641858ab509de 0x1aa435086a707aa 0x17bc67885f30356 0x196c332880d034a)) (q (w 0x1ffc405864d0d2a 0x6ae22586cb101e 0xc2e34c86650c45 0x454059846d0d2a) (w 0x2c043d3815b1b2a 0x12fc0d585cb0762 0x201c0e58a650e5a 0x5a440183cf008e))) (q (q (w 0x2d6c68641ab8ff6 0x72c40686231662 0x24da202c5cb1006 0xe842a584b314a2) (w 0x10143328c0d0db2 0x200c1d88b010f4e 0x1994305869088db 0x345c56782d6897f)) (q (w 0x22a434a83430db2 0x2c92297c6f90de6 0x17cc1d080d907a2 0x14bc32d866b19e2) (w 0x193c25f880d034a 0x3f225fcaeb0d96 0x30344048d350db2 0x12fc405840508da)))) (q (q (q (w 0xf3c0d58aeb15ca 0x201c3fd81691006 0x1aec57e4169808e 0xbdc1ad80f305ce) (w 0x11c40381690357 0xf3e25b8bb682d3 0x1442202c64d0ec5 0x31441fe446d95d6)) (q (w 0x3fc28b44bf9736 0x14fe02388048a5f 0x1cb628d8691900e 0x2ee2528c14b0ff9) (w 0x34941fd4a658a3a 0x9cc6c04acf97aa 0x12a45f083a095fb 0x201402388070876))) (q (q (w 0x11042ae4b4388ba 0xb725a2c4c90abb 0x2d6e35584db104a 0x20140238bb5100d) (w 0x2ede22e83a10a66 0x174440585c70c11 0x76450886870336 0x1f7c138806503ae)) (q (w 0x9ac5514c519026 0x1a8436a86d704c2 0x98631e89c10d0e 0x202c2e3860f0c01) (w 0x124440787ff04c2 0x1e9c240848508e2 0x12c43d38c510962 0x12445db84850902))))) (q (q (q (q (w 0x2d0c40188130a7a 0x9865a1845d168a 0x16ac07e85351819 0x3032130c2610a62) (w 0x98421d426b8dfe 0x3b428e846c84c3 0x344c22e8b230a66 0x4ea236c5310a3a)) (q (w 0x2c946a48055012e 0x12cc1d0853701da 0x514236845d0a62 0x14f424882610b3e) (w 0x12cc2ae84ca8967 0x12ce236845d0b1e 0x2e6a265caef19ed 0x11b4265c4cb1a92))) (q (q (w 0x16b429885a901fa 0x3f613084b31012 0x98423685310995 0x22a428044b38b5a) (w 0xe8468b84850997 0x117429885ab0966 0x11745a2826108da 0x2d12130c46d01fa)) (q (w 0x11b407e82610b52 0x132a07ec69108ba 0x108a130c4850902 0x167c24884a51a46) (w 0x261c27583ab0a3a 0x201c2ac832d0296 0x201a236c401008e 0x8c2259c0471abe)))) (q (q (q (w 0x834017803504f6 0x350467f8303174e 0x283c1b5831506ca 0xe9c51783db1646) (w 0x3b435c84e309c2 0x19dc2bb81531162 0xfa428c836d0676 0x357c023880707de)) (q (w 0x2a3201ac047100e 0x11b41f486e70da6 0x1c140a585990aca 0x19dc1b680351012) (w 0xcb42ac8047100e 0xd41f6846c806b 0x20221b2c047100e 0xd41f683651abe))) (q (q (w 0x302a01ac047100e 0x9bc6c087a702ba 0x1b041d080a111fa 0x3cc5dc857119fa) (w 0xfcc2bb872d059e 0x1e418140a187ee 0x3b449e80f70232 0x25a41b680a102a6)) (q (w 0x261c4ee80c309d6 0xd42bb84b30e5a 0x11c403832d0ab2 0x1b545bf85ec8143) (w 0x35ec56f86e70d42 0xf44050880d0d8e 0x13ac1d687ff0966 0x200c2ac832d130e))))))))) (q (q (q (q (q (q (q (q (w 0x127c19f40a1806a 0x200c050880906cb 0x166a01ac559006a 0x2bd45c840a1894a) (w 0x11b654d85de86d7 0x24aa1cdc0250735 0xb8428b44b381da 0x1c421142e18d82)) (q (w 0x140603d8bc28997 0x5fc1d9802309dd 0xeb61d689908a63 0x1652299c60b0c5d) (w 0x2bbc08b45358926 0x544029830100de 0x3c406b81168a6f 0x16e206bc00d0026))) (q (q (w 0x1a4207ec5bd01fa 0x35e037830101ae 0x249c2cf84a51025 0xc0466d88030aa6) (w 0x241c0a2853700de 0x35c0ad87a706da 0x14de1fb851281af 0x157615880f905d1)) (q (w 0x15dc2cdc70101f9 0x16b60a980fc8b57 0x2c1a2f6c6d91519 0x63c63f462f8dfe) (w 0x249e17988f301a6 0x25a618081510be9 0xce01984670795 0xec431e871917ed)))) (q (q (q (w 0x1c6607688bc88cf 0x1bac350836b1a39 0x1b2c42480c50dce 0x2aa24c8c333053a) (w 0x3943c64a9b88e6 0x12e4036478d81de 0x2a8e2e3862680db 0xfee1fd848716ad)) (q (w 0x1b7208ac1150075 0xcb4418448789ca 0x1b763628bda89cb 0x1b140c983c70bc9) (w 0x2bbe02388809553 0x63c6554af590ea 0x63c1a54b078d8a 0xd2e3628353130a))) (q (q (w 0x249a520c0ef1481 0x290421f492781ca 0x249c1548be905e6 0x2d0e1798224924f) (w 0x15645a2c32d1aa1 0xcb45534b578186 0x2e9e5d687b49723 0x201a5dbc79314e9)) (q (w 0x24024ddc8691376 0x9b46c04901855e 0x8dc22888f09787 0x2b7c1bd83770dd6) (w 0xbf41c74bdb97de 0x3a46834c5182a2 0xb1c156843e9957 0x33fe16186c50326))))) (q (q (q (q (w 0x13fc1e8840302c9 0x17642ea86a70b82 0x298463b88be82cb 0xff428944ff8d8e) (w 0x176627187ca8bab 0x309a63bc0eb1919 0x3cc62b4c278dfe 0x323619c8cc498af)) (q (w 0x22ba0abc1571891 0x1b441dd48af82a2 0x1e5e0af87968777 0x2672497c6d9125d) (w 0x185c1e7499d89c2 0x9862c38260879f 0x31da1a5c3570695 0x1b4455f4c4982a2))) (q (q (w 0x2aae0778aaa957f 0x2a6a197c325065d 0xe744b84a9b8d9a 0x25c63678cf0873b) (w 0xdaa3acc6cf0eb1 0x1b3c1a7436b8d9e 0x31de28e8d40869f 0x5e2662cad91a3d)) (q (w 0xe7c5ad41798da2 0x19e3668066873f 0x28e25adcad917b5 0x1df44764a398396) (w 0x1df619383ab09d2 0x13ac2768ad90735 0x10161e084048737 0x1a4c301824317b9)))) (q (q (q (w 0x1bf436c8cca97b7 0x130437e891a9997 0x247e48f895a99e3 0x180a4adcb8d1605) (w 0x341e35b895d0486 0x1cfe37e857f0e7d 0x1e7a68bc011087d 0xe961d283a71982)) (q (w 0x253e441894f1109 0x149636a85250dcd 0xb9224cc4990a91 0x74a2a4c2ef06a6) (w 0xf142f14ae995d2 0x3c43d04cc18c1a 0xc1c16d4d1f81ce 0x183446c43098612))) (q (q (w 0x35429348d98b8e 0x30c62bb8c309a83 0x64c0c4841117b5 0x1d8c4b685c70c02) (w 0x360a4b6c6c50c16 0x54c507811f009a 0x35260768d5f0a36 0x15d625885750b6d)) (q (w 0x17ca6b7c4531add 0x32126c1c23b047e 0x1b0428a89a31776 0x3ac532851d0d72) (w 0x11742de4a658b16 0x11ac0594bbb8b72 0x234e35d88d288d7 0x229636381a51149)))))) (q (q (q (q (q (w 0x2dc2642c3fb1855 0x14742594b718a3a 0x7e603e81f88967 0x363e1498301072d) (w 0x1c3a6c8c18b03e5 0x32cc14c470f94e2 0xe5c1c9821f13c2 0x161437b4cb386b6)) (q (w 0x18441ff4d958db2 0x145c2978b509b37 0x303a2c1c4e10b06 0x34c51f4c0f87da) (w 0xdea51fc2a901aa 0x53c6554d9f828a 0x2d7e3578b5e9957 0x245a5a4c6b31691))) (q (q (w 0x13c427684d909b6 0x3c428e8c70922f 0x368615482e898e3 0x31ee28d80e718f5) (w 0x2e2c2aa86a712c5 0x368e493887a9717 0x1a123cdcd4d0f35 0x166a4a6c595129a)) (q (w 0x166e40487fd120e 0x26026a6c0351009 0x152c69a45fb8bf6 0x201c4028d4d0ffa) (w 0x348c50d4da58a7e 0x147469a84a5128a 0x369449b880307da 0x35343fe880d0c7a)))) (q (q (q (w 0x124429f8807100a 0xfb428e8422928b 0x2d944018d230756 0x12444028489094a) (w 0x18f44a2868696cb 0x56c39685aa928b 0x1a444a282710f4e 0x167a4a2cd4d0ffa)) (q (w 0x20242a58b650bf6 0x203431e8691128a 0x231c2b98d86928b 0x2012451c15b1146) (w 0x1cb44514945928a 0x228c6c988089147 0x337c5c948a38a7a 0xedc4024b658c7a))) (q (q (w 0x270436a86d716fe 0x5bc58287ff1146 0x25145b2863d15f2 0x16ac0268ba882df) (w 0x166c210842b120e 0x1244251872d1006 0x9c45e086871012 0x2c141d5816f0f4e)) (q (w 0x72c2e5836d0c42 0x25142f4863d0cee 0x5bc6a687fc82df 0x170468a81d482df) (w 0xb6a2cdc5d702ea 0x107a2ebc6d11342 0xa3c141441f949a 0xa3e22f85e08507))))) (q (q (q (q (w 0x2daa22fc07d16d5 0xfbc59187cb096e 0x145463584e30a02 0x1d1c5db43ef8a22) (w 0x10d43258ce08a03 0x60c64546218f26 0x7060e087ca9147 0xea630781850751)) (q (w 0x25e2467c1b9119d 0x1e9a1d4c60f0752 0x204c12b828710a6 0x202c0dc8a7d03d2) (w 0x3d43e542878752 0xa1c024807910a7 0x214a143c8cf1006 0x18f40b249078092))) (q (q (w 0x35a20b2c8070d92 0x3640b2855d0202 0x60c4838a7d1026 0x202c0dc828702d6) (w 0x59646783a91006 0x30ac3388ba50df5 0x1aec35f82af041a 0x6e40b289050f06)) (q (w 0x228c4294165919e 0x59430a819912f2 0x23f40dc88cf0752 0x23f20b2c1cb059e) (w 0x18c59f4199859e 0x18c1e8859a850f 0x182c5974063850e 0xea6380892e850f)))) (q (q (q (w 0xd86106895d06c1 0x145a07fc0ff0631 0x32b4575459b9442 0x1aec35a81910b36) (w 0x29dc67d8a190eea 0x5bc40585c705ee 0x3cc0b287df1026 0x1c1418c41918d22)) (q (w 0x3cc2c787758b16 0x23420c8c1910d22 0x1ae436086fb0bfe 0x1cb42bb8cc711ba) (w 0x1a4407981911012 0x20242a58af28323 0x201437c86fd0f07 0x1ff433286fb0da6))) (q (q (w 0x5a20c8c1910c5e 0x162c0c841698dfe 0x1b4c3c141918d22 0x162c37c86fb0dfa) (w 0x1f7c33281690ffa 0x1c120b2c69102ca 0x1cb440447838b1e 0x34a45bd83190f06)) (q (w 0x162c0b286910322 0xac40e041658d22 0x6446948a771432 0xda440281650d22) (w 0x64617c81c682cb 0x7061e888e5123d 0x15e40a986b907b5 0xc660b28677176a))))))) (q (q (q (q (q (q (w 0x1a4418c83690ee9 0xc66075836d0cee 0x53c2bcc9770b3d 0x6446ad472d828a) (w 0xff429786c116a6 0x6462c5866b0cda 0xff437d86b90a5d 0x1e9c04b8191091e)) (q (w 0x152c39681410f02 0xda418c881301d6 0x6460b284010b16 0x162c37e851b0b59) (w 0xfbe30e83ee8a5f 0x644401851d14ca 0x3ac2c5852f1012 0x64634883191026))) (q (q (w 0x167a18cc0351025 0x14be2a9832d16b6 0xde411a82390be5 0x201211cc6c71b06) (w 0x114437141918322 0x1ff22a7c54f0b2a 0x17ce0c885ad82a2 0x19ae14b84c5148d)) (q (w 0x201400381690fbd 0x17cc0c887fd1026 0xf6c2c58690800f 0x19dc2f98a770d76) (w 0x6443fe8165000e 0x1f46c8400781d6 0x1f7c0b4880480fb 0x1c0a28c7682cb)))) (q (q (q (w 0x1d6c11c871082d3 0x2fbc49a83bd008a 0x36405b81691b0a 0x20142a58adf101e) (w 0x5a606188030ffa 0x1a945b98c970619 0xb741a3847b0bd6 0x5a44b882d7114a)) (q (w 0x203c27684eb155a 0x20142a586cb0ffa 0x5a600387fb034a 0x1a9c16e8b610be1) (w 0x19820c8c6ab09aa 0x2a7c53085c307c6 0x5a455683b71662 0x6940c884ed09d6))) (q (q (w 0x203c4018b1b101a 0x152c27986770ffe 0x1f7c3fd86cb0b16 0x5a63488805000e) (w 0x8e62a58403067d 0x2e3c3718c970a01 0x8e42f886a90d42 0x6940c8896309d6)) (q (w 0x20142a58adf101e 0x8e600387fb0d96 0x1abc36989670ec5 0x171c5ee824b0df6) (w 0x202c59083ab0c16 0x19dc402896309d6 0x14064068665000e 0xb642f5c3470e21))))) (q (q (q (q (w 0xec453a88250f1e 0x27245ed45f38766 0x199430585c717aa 0xdc45c188f08cc3) (w 0x18c41282d9068e 0x17cc330880b0fb2 0x261c3718c970c76 0x1aac35184d909b6)) (q (w 0x8e440686650a02 0x1ffc407858b02d2 0x152c56f86910cee 0x1f7c3fd86cb100a) (w 0x20240b287fd000e 0x14a401283bc80c7 0x1d1c3ae8a9d1676 0x16642cf8923198a))) (q (q (w 0x1ff20b2c5cf1526 0x5a603188050632 0x8e635584db1969 0x7c1de89b7190d) (w 0x230c0eb81d31676 0x2b5412e819d0286 0x203c37386e30436 0x11c0b787fb0ffe)) (q (w 0x305218cc54b000e 0x940a183bd0eba 0x1b5c27684eb0736 0x1b2280c6a30daa) (w 0x17845ba83a10062 0xfb430685c70b06 0x267c0a287a7101a 0x50c23c859f04e2)))) (q (q (q (w 0x202c3fd8471092e 0xc600387df02de 0x14a4036c0c30965 0x1ffc40788c308e3) (w 0x1f7c02382710f4e 0x8601082088967 0x1e9c01084710f59 0xc42598685094a)) (q (w 0x1404371863b0756 0x200c2a5880f02de 0x2032018c7df1026 0x1fec0cd81a511b2) (w 0x19ec1534209800e 0x13ac0128031126a 0xb5c35582a509da 0x1404371831905b2))) (q (q (w 0x1c3fd86cb101e 0x200c104854b06da 0x1f7c409816f1016 0x361432185fa8063) (w 0x1a8c1cd42a78a96 0x308a18ccce10dc6 0x1ca439887430ebe 0x75c0e9801f190e)) (q (w 0x165424b83190cfe 0x152c10482a70062 0x202c3ff880f1006 0xc63ef881302de) (w 0x167c29281290a51 0x5be24f854b0b2a 0x16543ff880f1185 0x1c4c26d80a48413)))))) (q (q (q (q (q (w 0x103402f8ae10e8a 0x50c23c83b304ba 0x203c0b782090772 0x152c2ca80470ffe) (w 0x19146ce40a5893e 0xc46aa849f014a 0x18c409869102d2 0xc63ef8809100a)) (q (w 0x363a031c64d0d25 0x1bfc39d40a58dfe 0x52c29741698062 0x13544de872682df) (w 0x16640a288b101da 0x20242a5851d0062 0x82629f8807100a 0xa9e404855f1009))) (q (q (w 0x2942a58bdf1025 0xa9c3fe815106be 0x200c40280311012 0x122c1d042098412) (w 0x14fc4038c6b0a2a 0x145a153c2090aca 0x159424580990bb2 0x14fc4038d8b0412)) (q (w 0x8be1178a368133 0xe8428e80511649 0xa9e29f8807054e 0xcb43a481230265) (w 0xa9c0478ae50ffa 0x159404c822f172e 0x2024402854d0412 0xa540598087136a)))) (q (q (q (w 0x14ba047c03100fe 0x266292859f08ea 0x1ffc3928123865a 0x153410480310396) (w 0x45a153c809100a 0xa9c059808f005e 0x53c018829500fe 0x8243ff8122811f)) (q (w 0xa5640488050a9a 0x201c018851d07dd 0xc6610485650a7e 0x20142a6808f0af1) (w 0x259418c88031012 0x23e40488050a9a 0x362c03c81830c65 0xa4c5728201011e))) (q (q (w 0xa9c14a87fd01ae 0x14fc4038031000e 0x1f2a003c2090aca 0x2f409080b3005e) (w 0x348c28e815b0522 0x127c25288030f4e 0x14fc40388090922 0xbe01880d70602)) (q (w 0xbc047c0350ff9 0x153400388130b3e 0x3632003c8051012 0x22c428a87050d72) (w 0x20c28e80ed1182 0x159429f88070062 0x2944404402f8412 0xd7c24740bd800e))))) (q (q (q (q (w 0x11143d3429581da 0x30c6a883170292 0x201c40280ed022e 0x82440485910a7e) (w 0x1c0a280bd0602 0xf445a542a78062 0x1e42068d8b0f96 0x2f406b82a700b6)) (q (w 0x1594018802f1006 0x1c2c9853f100e 0x5a2017c8090412 0x1c528802f0cee) (w 0x146c07e40079012 0x201402388070aee 0x1c0a980070dfa 0xc66888b08805f))) (q (q (w 0x17b205ec6d908ad 0x16ac04740d78882 0x1a44402802f1026 0x1a44003851b000e) (w 0x1c01a85ac800f 0x1e402802f1026 0x1e72017c48b00a1 0x22c01acca501a6)) (q (w 0x2c40598137012e 0x14650a838106aa 0x125c3f680211265 0x2c444082570522) (w 0x113401e80970cd6 0x35427684f10f3a 0x124443e80c301a6 0x276c4c2408b8102)))) (q (q (q (w 0x21e412d8880811f 0xb0c1c78193052e 0x22c6528925011e 0x285424888770102) (w 0x249401a408b85fa 0x22a01acbbd1792 0xd4290808100a2 0x52424887b305fa)) (q (w 0x16642ca8833028a 0xd643b854d0abe 0x11842648483013d 0x25c03580b10156) (w 0x2fa462b82cc80a3 0x2fd43638da28117 0x27e0ce8ae8811f 0x3f600382fd061d))) (q (q (w 0xf3a09bc3331091 0x28220a4c9f70c52 0x5a617b8397138e 0x21a2104c985000d) (w 0x256a14bc849019e 0x1a153c4c10c22 0x114c4b7431989ea 0x15cc2bd8b348737)) (q (w 0x171c30586dc8743 0xfbe36c86f6879f 0xc2222c6650dc1 0x2d0a018c3ed0a32) (w 0xa946cb44538d66 0x11c60388bc6854b 0x11c4071c0e3087d 0x235c2b18b688907)))))))) (q (q (q (q (q (q (q (w 0x123e2c080d68917 0x1e42259ca7509e1 0x1bac2e884f588aa 0x3442758cb10ed2) (w 0x152c3e389a90d46 0x22c2280c875053a 0xccc280452f8a3a 0xfb4265843e8a03)) (q (w 0x2b5a265c51d0f82 0x1b2c45682dd0476 0x123c5b4453f853a 0x222c3cb817b096a) (w 0x158e57a83ed07d2 0x21d40238b9b1101 0x12d424545798a3e 0x11c440817b0f2e))) (q (q (w 0x158c2bc851f02be 0x219c28088751116 0x2f34638843e8917 0x22bc07145019756) (w 0x38e293818712d2 0xbf428e81510a01 0x15e623a859e8ac7 0x122c003856310cd)) (q (w 0x1474280448b95ea 0x39c2d9457b85fa 0x2acc003458381a6 0x164e04188648b23) (w 0x27fa2d5c7bd000d 0x10fc15887c109c6 0x14746388635141e 0x2e2443a45ad81e6)))) (q (q (q (w 0x20a40758a63000e 0xbbc003448b8916 0x117c0fc865885df 0xa4c30e8be700fa) (w 0x1f6260870305ea 0x2b04175870f1509 0x366458641f986a6 0x18441f68b7686a7)) (q (w 0x1be435d841e88bf 0x1c0c1ad857713de 0x130428c845f00fa 0x1b1c43d407d85ee) (w 0xa34541441f8d92 0x31b46cd894a88bf 0x10dc006851f00f6 0x4203ec07d0786))) (q (q (w 0x1c0c1ad892f1822 0x323a03ec48b00fa 0x24bc6088b35008e 0x1a2ecc70306b6) (w 0x176424545ed9082 0x279c2b88b228bb3 0x5207cc51901f2 0x1464080899d116a)) (q (w 0x146407c8a1e8203 0x40603e85d90202 0x176643d804710dd 0x10e22f9cb33000d) (w 0x14aa07ac0fb01ea 0x1c0c17a861d08be 0xa345a381c681f7 0x29741cb82eb0872))))) (q (q (q (q (w 0x1c0c28f82f718e6 0x3d40ac835901f6 0x1f6245807d0202 0x1a5c34a864d0c45) (w 0x12ec4f68bb281eb 0xa3411684e30aba 0x15c40fc83a50f16 0x281c50b8a0f023e)) (q (w 0xbdc079851b1556 0x2164023885b02be 0xb3c245870300fa 0x3ee1888b2e80fb) (w 0x3502080c7c1038d 0x187458e41f9831a 0x40608083a48623 0xe4465f8b8d17c9))) (q (q (w 0xe46023886a86b3 0x2c8c28b43a590ee 0x117e24380168873 0x171c1f683c50835) (w 0x461e380108837 0xfba1e3c6a51741 0x18f449b43ef8ae6 0xf1e1e382ba890f)) (q (w 0x24fa25ec4bd042d 0x2754478452b8c7a 0x159e2b38c788ae3 0x1a2fdc63d12e9) (w 0x32542144623909a 0x5e2314c4270c0e 0x8c3894179846a 0xaec053843301ba)))) (q (q (q (w 0x250c16e8b590572 0x29e368829d17f2 0xb5a06ec3470cc5 0xa965fc82db054a) (w 0x16fc3c285730979 0x35e225ec15d0b72 0x2b722b9cbf90662 0x2a5c003463381da)) (q (w 0x27642e289d68c6b 0x32406885728b8b 0x19665168a548ae7 0x152c31e819f1599) (w 0x198618b8c9e833f 0x1faa331c54b152e 0x2dda335c7e90762 0x28b421346919812))) (q (q (w 0x14c314469387e2 0xcb43f140498092 0x1b4619688328c53 0x2c405682210129) (w 0x5c00a8d168443 0x34445a88514802b 0x7bc2e08a94802f 0x288a2e0c1bb1a06)) (q (w 0x357423387e7062e 0x310c3df44678762 0xace159845e8dbb 0x2dfa22fc4b50029) (w 0x12d63418687089e 0x1b86220843713f1 0x17aa381c1a51925 0x190c3c445eb868a)))))) (q (q (q (q (q (w 0xce4162470f8c7a 0x191c3b84727831e 0x32c487870d19c6 0x1bac35186d5018a) (w 0xccc65886e71092 0x15a42ca4647853a 0x11cc4e5472d892e 0x1b2c19986470dce)) (q (w 0xa5407b83fc8e77 0x158c50785151972 0x3b42c5871902a2 0x2e24003836d1176) (w 0x1d8e3f580470fda 0x162c3bac0470fd9 0x95c36d894c8f07 0x26c4c28c5102aa))) (q (q (w 0x1fe424f8cdb0f4a 0x3b418787e90282 0x1c45d851d02a2 0x15341b6835f1712) (w 0x1d8c3f587750f06 0x1a5436989668137 0x2b9c44f47638de6 0x1e265c487ea8f07)) (q (w 0x1faa2c6c58d0139 0x1e463f6878b808e 0x1e4404d87970fdd 0x98405e82168f4f) (w 0x1e9c38085a908ba 0x26c3f780470fda 0x2f428d85b8817b 0x1c0402387ed0aee)))) (q (q (q (w 0x5643f5809b0fde 0x18ca04dc09b0fde 0x184462640bd87d2 0x16e62e884f08b53) (w 0x15b2319c0c3026d 0x39c5e2456d8a4a 0x56c08d81210bb6 0x1ef604d87e28f4f)) (q (w 0x142a3e5c58b135d 0x2ee448a851500ae 0x53c605450b81e6 0x11042c084be8fbf) (w 0xab61568006897f 0x1a3f3c6af1501 0x36445542fd85fa 0x2e8410887568ff7))) (q (q (w 0x856191821506f6 0x280a191c53d0c71 0x1c0413047578c1e 0x63400342618f2e) (w 0x6060c08006831b 0x1a162c2c5000d 0xb3400342c98592 0xb1e1638006859b)) (q (w 0x1a19bc337000d 0xb2c00343398672 0xb0e16180068597 0x1a069c0d3000d) (w 0x1b1400340d581aa 0xbee17d80068d8b 0x1a17fc2ff000d 0xbcc0034187830e))))) (q (q (q (q (w 0xaa6154800685e7 0x1a155c2ab000d 0x63c00341898312 0x64e0c98006831f) (w 0xcea181c2b50605 0xb04003433b856a 0x1ff649080068583 0x1a3ffca63000d)) (q (w 0x29fc00340298052 0x201652480069007 0x1a403c9d7000d 0x28d400348099466) (w 0x203615a8a709017 0x1a407cc19000d 0x2d9c00348139582 0x21364f580069083))) (q (q (w 0x1a429cbab000d 0x2ebc003430f861e 0x306060800690cb 0x1a44fcc91000d) (w 0x1f5400348a398fe 0x134e26980068fab 0x1a27bc4f7000d 0x2ef400348a5979a)) (q (w 0x22d66808006915f 0x1a45dcbe9000d 0x23cc00348c19a66 0x235e5a68006919f) (w 0x1a12dc25b000d 0xb4c00347398e72 0x7f60fe800685a7 0x1a097c12f000d)))) (q (q (q (w 0x1cbc003472b8e56 0x6600c80068e5f 0x1a472cb3d000d 0x28ac00348f3991a) (w 0x149e293800691fb 0x1a1a5c34b000d 0x894003490798a2 0x243e5548006844b)) (q (w 0x26ea48fcb07000d 0x33fc00342b5856a 0x249e49380069243 0x1a2a4c549000d) (w 0x3684003492f92da 0x24de5af8006926b 0x1a49fcb49000d 0x28fc00349459a82))) (q (q (w 0x256e5b180069297 0x1a045c08b000d 0x15ec00340e381c6 0xd601a80068af7) (w 0x1a047c08f000d 0x158c00345018a02 0x25964e180068ac7 0x1a229c453000d)) (q (w 0xd6400341f983f2 0x160e2c1800686b3 0x1a188c311000d 0xf3c00345938b26) (w 0x18de31b8006879f 0x1a2e2c5c5000d 0x198c003419f833e 0x119e23380068cc7))))))) (q (q (q (q (q (w 0x1a393c727000d 0x146c25f40078eae 0x259e13881d88eaf 0x4ba4b4c5c71981) (w 0xa7415a496d82b2 0x25d640e896d12df 0x25de06c857f0f31 0x25da3d6c0210f59)) (q (w 0x1b142e385e5031e 0xa9c42d49778e02 0x21e431e83b11102 0x56443483ab12ee) (w 0x33441249778c76 0x25dc27584f109b6 0x2b84434884710fa 0x20740d2887b0436))) (q (q (w 0x13b24bbc9750fda 0x2fd44bb85730472 0x6743a2871510d2 0x21f440e89750fda) (w 0x27720cecae10436 0xb6c15286ab019a 0x2fd440e887d033a 0x86c4ba87ed10d2)) (q (w 0x13b406188d6833b 0x6744a182d90d56 0xc5c4348bf5103a 0x1b8c3698456833b) (w 0x6764348559033a 0x21a446b80c31ab1 0xe5c12486f48473 0x156437386d305fa)))) (q (q (q (w 0x56411c820906ba 0x8e60ce870110d2 0x1b5c22384e70dcd 0x68c38b88250892) (w 0x3440648b951932 0xa744a18d2d1092 0x211c43e819d0472 0x1fb44348bf5103a)) (q (w 0x1564434419d92ea 0x30c16986f48473 0x1b9c36986a309da 0xd0c38088690472) (w 0x112458a4239833a 0x69436b8c9d0dce 0x326416e88250346 0x212406880c9172a))) (q (q (w 0x211c43e8239053a 0x1fb44348bf5103a 0x1b7c61d423992ea 0x23bc3b68171073e) (w 0xcc42b987411476 0x21f411d82fd034a 0x1fb44348bf5103a 0xc5c1c9830712ea)) (q (w 0x5640ce83430472 0xa7417e42d38e02 0xc5c1c982d305ba 0x2fd440e81590472) (w 0x8e60ce83430e02 0x6741a182fd0725 0x2782169c70102b2 0x1b4c17e8807061e))))) (q (q (q (q (w 0xb4c18b85590dce 0x1c044ba886902b2 0x1c4a169c19d0686 0x19fc3a2840d07ae) (w 0x1b9c37586d7141a 0xb4415a82d287af 0x67640e819d0472 0x8e60688919057d)) (q (w 0xd6c17788071965 0x56443487011712 0x178215ac677033a 0x1034358819b1462) (w 0xeac0b5863b0d0a 0x28f42518a3903ae 0x9c40328a1112ce 0xb460e584010cee))) (q (q (w 0x1fb215ac1cb0569 0x21a45c482b512da 0x22045c4872e856b 0x21a40ac819d056a) (w 0x1a6422d85e0833b 0x67443b42b58c9a 0x111e2a9864685a7 0x111c2b4873b0b29)) (q (w 0x2fe42a986e70c62 0xaac36144478666 0x12a422f44498db6 0x117c5f080d688bf) (w 0x35e2bb85bd17e6 0x132a254c80b0bc5 0x344a265c3ed1896 0x289437d44e78b16)))) (q (q (w 0xfac33786151a1e 0x143c35e86b90a2a 0xc4c19e457387da 0x1d2437d8255027e) (w 0x179435f82cb0456 0x25a401d87730fce 0x4fe1e286c50326 0x8ae4128b990e25)) (q (w 0x18f43228cbb190d 0xcf62e38b508627 0x20fa166c2f30599 0x227442c45bd8916) (w 0xb643548ab88c63 0xf4461688a88d33 0x14642bb891311ba 0x6c38dfa))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17614035657403322253988199937570127876),(2,10847144930335655264275),(3,69823915592356634777952308),(4,70126220951341722898841734),(5,1805979735667294212),(8,1031444175261311109),(10,14631420108),(11,574474001885826456845374898344),(12,761183660283428880),(16,37936372719621),(20,846777894210412596),(23,126457260597391),(24,71939646596775861007605961),(25,13423386765),(26,8265105167024954974260),(27,73753035317191153793925269),(35,712789),(36,574474001738252496559116836999),(40,72543814219039465597444231),(49,72846562326921515114274992),(51,31133049948873632766033936),(52,21762435825162877912875014),(54,118210990055445),(57,69823878770930478168055943),(59,7969916788280344584325),(62,1013416031312281672),(69,8449464570855526416436),(71,1031441970398674996),(76,29319956421396216265801760),(77,12953387048),(78,8191286718314249896081),(79,4353679326865904705572),(80,508960090515800081),(82,1085473625820438688),(83,262473816915472123455556984870),(84,14647097636781151133702),(87,515036255277526834930159779856),(92,508967235931873297),(94,118761685901513),(95,896324638145159302),(96,118207835955252),(105,10000425012),(106,10000310324),(107,9445746394417134641312),(109,14647106643980540108804),(110,2251609940124150302693580440264748),(111,391858252457369607),(113,67707741974180874989764660),(122,5192893617573335888028775853981864),(123,1040453574210543748),(124,8302003219252859297939),(125,77380144826417424329269408),(126,132504104468532),(127,9445813951710079991991),(128,4381532849360596184360135466975286),(135,101167352135846),(138,65591457671026627822321797),(145,3579096242846217805856),(147,1013430876397641888),(151,1013416030373150772),(152,51131653275669),(155,3691421716),(156,7969961814929762943112),(159,39881485095052845469056154518030426164),(161,62128782958640),(164,77380144817416823283982374),(170,7121298999747664085137),(171,1013423728363749521),(176,7181353014),(177,9445818456959310438560),(178,1260136400057872254254938735372096010692517920),(179,8301940157860812161172),(180,633898146381118055256490836128),(183,436898647113220161),(187,62129185398829),(188,1182078347511094949242299233910569138758418471),(189,141300197097568),(190,10773348923201055662084),(191,10773348927599370608644),(192,95119098552372),(195,92919806599220),(196,125905424130100),(198,95118829854772),(199,125905692565556),(200,67103315620045000752422950),(201,125905155432500),(202,6510092336),(203,279806488954918483400289959984),(204,101717106917416),(206,123709421002838),(207,55616048447481049804087348),(208,2150190453584585897409895756611588),(212,56628540219439),(213,140751918342327),(214,1080995317645107374),(215,72544293816364385661157509),(224,42540184500304882660370337931518074981),(239,53330676531248),(240,123151745204276),(252,869298093786439732),(253,174826644299830),(254,77379738826905518246985780),(255,1806001728584532012),(258,4353895526038042386439),(260,106115557081140),(261,35738289045525),(262,12483674284),(265,3911173669917072728105),(266,35737685041184),(267,981897982156013608),(272,62871669612198455084646532),(274,9002839870917078843444),(275,140752589430967),(277,551275048163643787629194193084654450524164),(279,15905955972),(284,46733271146501),(288,34156213048131548558516238),(298,131957436235919),(301,6789068413999151546420),(304,1013428677844263105),(306,56631627382820),(308,2292174755704676234238833056997408),(309,1126032413497737409),(314,531481387455733807),(315,277330607695589446404865884176),(317,102266461036689),(319,106115355779217),(320,132504104681649),(321,132503634845841),(323,1085494519158808759),(325,4353927053985890885673),(327,8560320689428623818916),(330,118211393101984),(331,963817603284262965),(335,32989308690452),(336,8187977793),(338,292185888093213519860820262916),(339,1085494518890438849),(340,12282388532),(341,12550823988),(342,12013690932),(345,9003029034749436321939),(346,77380144830940816575168676),(350,463926290647785513),(352,103914923008052),(353,846777896022474804),(354,9002857885867223318580),(355,9002857885867223187508),(356,9002839868169239298100),(357,9002857882567748780084),(358,104465886789684),(360,1031386441974095889),(361,117660696969302),(363,34088551759894),(367,105007051751446),(368,8191322751510859112615),(369,35665710034617308832768041),(375,106115288719412),(376,4362584096),(377,12416639028),(381,106115288604724),(382,12953526324),(383,12416524340),(385,864792845495894069),(388,531458295094239254),(389,5192893617875788793934959477129384),(390,686641072052567967518955442850182695172742986536658976772),(391,1085473625417711668),(392,8892235973167588646964),(393,279807396018051421767414882308),(394,119859586490514),(396,1031430430090666036),(401,132506251829341),(407,477416199211622446),(411,106115557187636),(412,106115557072948),(413,12886450229),(414,70126220964843724479987863),(415,53332488618049),(416,9445746397715198877729),(421,1031430430359216180),(423,3800421132488084480022),(424,3910993502292410744876),(425,5192893615154119108663922782560424),(426,12953575596),(428,5192893603971444587754761239969844),(432,9003029036947050184876),(434,508960090381426753),(437,463924641380319239),(453,7248511027),(454,8560194581487600410695),(456,15033172055),(461,8187912261),(462,119990241451739539671531524),(463,19608263083720390231737777557818490884),(464,1013432526067826774),(465,70126220901799928511668391),(466,15034138720),(467,116008275722372),(468,123709756547255),(470,436895898602676297),(476,52232104517700),(477,51682885427219),(478,11953940561512800755716),(479,11953940565911115702276),(483,486424497910882324),(484,125358017413317),(485,112163609419908),(486,125357748953220),(487,1085494519158644788),(491,1260136398728157416259096544525437558541320196),(493,9224453027224081588384),(496,262474421489161483201370275844),(497,463926289976598566),(498,19608263110958699054210744291680600086),(499,12027736550504854511622),(501,1044962122311262409),(503,140752589643966),(508,1035945575865450695),(509,9224335917139552092294),(510,1035941177416278150),(511,1035945575865442438),(514,9003096602489420095689),(520,114912321380484),(522,34156176199688194714189870),(525,4949502224636085530828703192916101),(526,16845021249),(527,15436791927),(530,11953981107103586623492),(534,137454457438383),(536,1008899235062554720),(537,14905446628856175190060),(538,15053020595190753755202),(540,67103426737417438858125462),(541,1835229),(542,4362584112),(543,9798992004),(545,56630687752199),(546,1085494518890610871),(547,436896996302168104),(548,1099002567986733108),(553,950360136756658228),(555,16779059393),(559,123709689569481),(563,6788910781414049914932),(565,66800826302577616448790664),(566,604186074354943536044001591337),(568,972888032779960455),(571,62129655373872),(577,7969898764533436178564),(579,508962289404780617),(580,508962289740324937),(581,131954348261448),(582,869298094524989612),(583,1153053461439013079),(588,436895898267099168),(590,62128917159968),(595,831929559901807477600748306448),(596,604184865318294815094921658420),(597,1085487370991116421),(598,8043721778971679006760),(601,901254202544546668358113001492),(602,2292179711394395754880083071205420),(606,77379554481080113032208424),(607,1035948325315731656),(613,8523368657784785150148),(616,1080987069898621072),(617,125905423982644),(619,508963388110798895),(626,12885590077),(627,14497276102),(634,33853944789817235360546820),(635,761190810330996788),(637,51682885550102),(639,13503521121745284743238),(640,7969961824275678887988),(643,118779396995075568186834948),(645,69521425955105633948065960),(658,6376087612),(659,869298093182582836),(660,52232909922324),(661,62129185456164),(663,14430126281),(664,722987209224468274106188791845),(665,1085494519158989007),(666,436900847076106313),(667,8523368657784918950023),(671,17614360195764928077464281604348329988),(672,7248552027),(673,262471398990104467996261335084),(676,7121267469051774681140),(679,67076719624269),(680,1013428673481703560),(686,968375087236694163),(687,53332622876737),(689,118210990448692),(691,531478088451285014),(694,1576312652513787964),(695,828762947488743560),(696,2150158272886810824055760099852332),(697,8523395679932774998217),(698,68010194893611054184792209),(700,436901396831920160),(701,968384433756569652),(702,15101190279),(705,7933005276386621022260),(708,549710667369788644338594611334),(710,932349587208978577),(712,118210453495860),(713,1031434828539830324),(715,9445818456959444656288),(717,619039843300095640392799936662),(722,8855509135252101005375),(723,5704704053),(724,8892402627247341117606),(725,106115154108468),(726,968384433152778400),(729,7933005276386621046932),(732,4021845122214286106644),(734,131948912115776),(736,4706091021331889351331321826025540),(738,9445602261633181294644),(740,15436906723),(742,7248453692),(743,508942495712141344),(745,88255311515560969450618884),(746,569517707998579937309006938246),(747,391851654649405462),(748,15436791910),(749,972878685320413319),(752,1062977070777794724),(755,1071984270166614182),(757,14352044306644888641580),(758,9445818439364641030196),(761,1085489568940482612),(762,67707741933638032379003028),(765,62129185718340),(766,5071206587893929989214439466221718),(784,8275500448898905409603325349347372),(785,9482599339721069994036),(788,105564391055400),(791,1085494518689046718),(792,7379161551928325472338),(793,9999671349),(794,56826302378620841930293300),(795,56826302378620841930334260),(796,132506252443793),(803,262471096832436540633604595752),(804,144296838723723621971026709771024144056324),(805,13429734148748914294828),(809,1126030763625996460),(810,131957302001836),(811,131957301805228),(812,70126220951342822947627143),(816,103910359081028),(817,6788856736019498172468),(819,1103503968993730758),(820,8892375605650314879142),(821,900812291229392936),(826,1080995317645164718),(840,70125999554385140944257157),(841,70126220951342822477824135),(844,35667112023196807289184294),(845,1153043558652370966),(847,531454996156563478),(854,140752388030647),(865,596755108945911873083955535970),(866,16443547700),(872,117660629778493),(878,8855337954478413062225),(880,9445746397715736690895),(884,391858251249393671),(897,4169428067157797052452),(899,1751936540138848260),(900,53332018872340),(901,1769950938648330244),(902,1787965337157812228),(903,97927160843884165750923334),(904,1751958533056086060),(905,1823994134176776196),(906,3318039),(908,972895729965531272),(909,16616688747296235092697038377055305734),(910,9003056068993060839629),(911,3318029),(914,101709120962600),(915,73752924474574033730773044),(917,1153027618821636148),(918,508960090381541455),(921,3350821),(922,1040455223410835657),(923,3252519),(924,105557411676212),(926,508942496181952553),(927,132506252140716),(928,1783483730447679532),(929,14352044320389790793794),(930,1819512527466643500),(931,1842030525603495980),(932,1564844),(933,6107603004),(934,14499618272979467206722),(935,14942340130748496445506),(936,3187007),(939,1035951624051941576),(940,4058747614811174461495),(942,3252549),(943,3318085),(944,131948576776265),(945,77380144857958566250020956),(947,140752388079727),(948,50581561843748),(949,9445602263833815359648),(951,4021845122213212553269),(952,14610298737421724516418),(954,117659019157544),(955,508960088569380905),(956,3318097),(958,70126146529278156947759125),(959,3318111),(960,436899746289295377),(961,4169324483266855952406),(962,9445746396616225054880),(963,756685010740740136),(964,11274723368),(965,11275001896),(966,100615448461396),(968,14362673192),(970,55531511709741),(971,123709488234689),(972,1153043561941565590),(973,13540410107939457957927),(974,963850593599782998),(975,819735405523927094),(976,1008886589873487968),(977,7969862727490079981701),(979,534855083855360532226795249704),(982,279807395427845694397916512297),(983,90716622331972),(987,999887088273965119),(989,216195324652363781),(990,11274813480),(992,127008023060627),(993,34088551882790),(994,17614096554156082120668585983660638252),(995,67076719550524),(996,132506252402833),(997,140753663353004),(998,75321915809860),(999,1085491220020134095),(1000,132504104698001),(1001,1085493419378811013),(1002,8449455565305606905908),(1003,1085494517548261569),(1004,6778691661),(1005,1031448024156020871),(1006,1085495068847775951),(1007,972859992817410181),(1011,1130533264211607716),(1019,3910998008641085620268),(1021,83019436843059),(1022,8560158540048412770356),(1023,106115154231348),(1024,62129185718337),(1025,1499188),(1026,8449437545956878884916),(1028,1022420481855488052),(1029,1022418281489924148),(1030,12685008949),(1031,8449437541009076674612),(1032,7248289851),(1033,869299193969295412),(1035,454900949786730537),(1042,2150098843603716459575852614696964),(1043,192420978090061),(1046,2150098844208105591415719610859524),(1054,14315123785353289572356),(1056,9445602261628080259088),(1058,77380144857964065217847501),(1060,32989040254996),(1062,68009198656824037600297012),(1063,828762948696899734),(1064,866593694353647577590737289238),(1065,7969898764533436031028),(1067,508962288129548305),(1074,633883637721715628623592063028),(1081,132506655170726),(1087,88255274414892394825711620),(1092,454914145604149284),(1094,160630890796419660827364190261152728629252),(1095,3689691127350883926025),(1097,32039965665507936691077124),(1098,508966136890007569),(1101,999917328065257622),(1103,81922609545268),(1104,59379802611780),(1105,8449437548706731819060),(1106,7969961814928219332660),(1107,53332018733109),(1108,140753462083795),(1109,51682885394454),(1110,531458844581601302),(1111,7969822190144624566324),(1112,14497276114),(1113,10134519892),(1114,7969898769481238356020),(1115,119859049816219),(1116,1013428675763421320),(1117,125906363392052),(1118,972883634733367432),(1119,531485236082286662),(1120,6788856736019498213428),(1121,32040039506532928642973762),(1122,106113208074382),(1123,1013431976714764481),(1124,1153054011261960364),(1125,119303454752840),(1126,119303454769224),(1127,100616857894964),(1128,968378385771675814),(1129,138001058816150),(1130,101709120978984),(1131,1013416031648120884),(1132,1040457422434017446),(1133,9445858922276820926486),(1134,1013428677844287638),(1135,1013431976714641553),(1136,12885778485),(1137,999917878962102407),(1138,8560320698774203703348),(1139,3173137230899041058820),(1140,106115355779241),(1141,106115691282516),(1142,59379802447925),(1143,30240126828564),(1144,262470492037476332793191841836),(1145,9002880400566489784372),(1146,968384434159108228),(1147,828762948696719423),(1148,140750441873584),(1149,6789194548878142374023),(1150,569512871483460069971717062708),(1151,8560262140434176327816),(1152,860288146155643045),(1153,508962289740021777),(1154,12819292332),(1155,869299194305052724),(1156,88517129175104),(1157,963858837386477632),(1158,72846340790327503502999688),(1159,8707894651364148551732),(1160,1013414380501647502),(1161,1013428677844189334),(1162,67103352950426848959185046),(1163,32039928803546089866297350),(1165,140752589619408),(1166,8523301086745796616327),(1167,8449626711987856973876),(1168,8449455563653923258420),(1169,62126769414176),(1170,10134519894),(1171,127008962437172),(1172,69823915520285844989608071),(1173,972888030498160785),(1174,7121289990348647751840),(1175,72846562344937014544482356),(1176,51132458672198),(1177,32039670540121858879045636),(1178,828762947891413044),(1179,1130504672546816052),(1180,391853304319385607),(1181,32989040255012),(1182,127008694263992),(1183,950360687451996212),(1184,594281345004011761899538546821),(1185,531458844581601318),(1186,869298093182459956),(1187,9003074085041039228997),(1188,454892702644117542),(1189,896317493198626868),(1190,75564873997622423430234160),(1191,69521647351997886754103337),(1192,8412616123095850721344),(1193,262474118076930293647676858374),(1194,9445602264932790042685),(1195,633898146676441616215547707565),(1196,9445818464106941382829),(1197,828717862478225460),(1198,16845750444),(1199,35737685065760),(1200,67077793128493),(1201,454914145604223049),(1202,963852242866847796),(1204,9003051565391755378821),(1205,50581897388052),(1207,117653515984949),(1208,495452587550883862),(1209,81919790981188),(1213,508960089106333704),(1214,508960089106333764),(1215,4353927053983474966566),(1216,59379802611732),(1217,508963389318815791),(1219,6174695484),(1220,50583239688252),(1221,109955995058228),(1222,382843355278901268),(1223,900799097895395409),(1224,34155954847759911646306344),(1225,53332622876704),(1226,4827785482278566801817606686490711),(1227,137454927175870),(1228,15973703870),(1229,122602056810528),(1231,495452588557656105),(1233,137454927200439),(1234,454892702174330888),(1235,454914143926263849),(1236,50581561843732),(1237,972895731106103391),(1238,855785096552300595),(1240,15973728443),(1241,88517196365904),(1244,46733271162933),(1247,68916151280405058473836608),(1248,67077793423452),(1250,968375085693042824),(1254,8187977788),(1255,508960088569397265),(1256,9445818464106941358256),(1257,531485236082139206),(1262,5704925204),(1263,70126220789195642498285734),(1264,5192915901097140794543243806376080),(1265,8523409190731657134287),(1266,1013430327178879174),(1267,972895730301067411),(1268,454910296507842580),(1272,140754267414711),(1273,9003042556540749717573),(1274,896317493198864519),(1277,463922444504735782),(1278,1071984270167023782),(1280,1013420427144495249),(1282,554007632735428678),(1285,67077793423420),(1287,972878685320429701),(1289,9445602261634188107936),(1292,106115154362518),(1293,7969930299079226622021),(1294,869295895434641574),(1298,105014636109975),(1299,114906549289008),(1300,574473699433001609407595872390),(1302,1044962122310688903),(1303,75566719199019676841803926),(1310,508966136420106257),(1312,1040432681274720391),(1313,1035927981732978822),(1314,4353927053985152835622),(1317,140754267127919),(1319,62129185718308),(1321,60480052568102),(1323,752166012648308758),(1324,137453852549183),(1325,3910998008641286930471),(1327,131948911968308),(1328,56631627399206),(1331,1080943081043664937),(1332,8855337954475728314409),(1333,9445863491304303337649),(1334,277331515939669825596911108140),(1335,140752589357239),(1337,114903864623112),(1338,13429734148748914237484),(1339,106115154460822),(1340,1153054010657718444),(1341,531458295094239270),(1346,7121271975400315388054),(1347,123709488111800),(1348,454896551270432809),(1349,508962287257034793),(1350,9445858997602965242062),(1351,59380406648868),(1352,508960089106317320),(1353,508960089911697440),(1356,968389381894357087),(1357,56630687965263),(1359,463926292258414633),(1360,4624936624419614004798506415685768),(1361,8855486621102590460072),(1362,1085473625686278304),(1363,508942496047636512),(1366,22542538678277),(1367,47832917008403),(1368,26391030702085),(1370,53332421550148),(1371,35737148137504),(1372,463924642386993193),(1373,972895731106570441),(1374,981897982156210240),(1375,391843407506776071),(1377,53332018855968),(1378,17614299395583884019244364937715302404),(1379,508966137896763471),(1380,508963389520388169),(1381,876604),(1383,8892371100950370828488),(1384,59380406689828),(1385,891803995751981191),(1386,3910998008641286946860),(1388,876636),(1389,262473513614020486333089488900),(1391,6174548027),(1392,753723),(1393,114903864623172),(1394,132506050896044),(1395,30239858483222),(1398,6174416941),(1399,131955757547605),(1400,32040076422541273222185026),(1403,97309530816520),(1405,4353895526039653310496),(1406,7583834129),(1407,860252403705200678),(1408,436889300593090577),(1409,8892375605650248040624),(1413,1085494518957662409),(1415,59380406452284),(1416,108312969494662),(1417,454914694219014180),(1419,8818399452329718177942),(1420,9224412491528900444350),(1421,8892371097102147199144),(1423,130856783429755),(1425,981902929958609095),(1426,120410953269398),(1427,2271899778577775274351287710793772),(1428,9445818460806795624557),(1429,6174761020),(1430,14905446628855839596585),(1431,1085495069048840375),(1432,495452590638030889),(1434,981902380337037398),(1435,8892371097102147199126),(1436,130857119236286),(1440,463901000940683272),(1442,50583239663636),(1447,9445804950009457393862),(1450,62129185620016),(1451,9999917121),(1452,47832447107091),(1454,648571678293106761),(1462,16845209692),(1463,59380138156052),(1464,1040453574143320214),(1465,67075914219597),(1466,70126220951332925597876358),(1467,8560262142083443769477),(1468,8191327264457543311495),(1470,8523301091694270054569),(1471,279808000370424893023302664236),(1472,1153058959735111855),(1474,100062068449334),(1475,32040039506532928844300354),(1476,696373),(1477,55531042086985),(1478,132506654875825),(1479,463906499438460975),(1480,62126769381408),(1482,29140413947945),(1484,328789163828887559),(1485,120411020517574),(1486,3959857188),(1487,8191210109287264649254),(1489,1076486768202145926),(1491,554656985552915934490483490832),(1494,7305658333200229924999),(1496,454910296508121096),(1498,15101255890),(1500,999917878962176183),(1501,9445746397715736666272),(1503,14315123789751604518916),(1505,4362412049),(1508,118759605018759),(1509,8855513613009849483408),(1511,122606351818844),(1512,72240106916522971331068040),(1513,15905980557),(1514,132506655170758),(1515,1044962120431952038),(1516,549707644132965457773498335366),(1517,4888650045273936100151234779332776),(1518,71939646596776408078729384),(1520,1040455223679312073),(1521,243207025469734916),(1525,454914145604149268),(1526,53332421566496),(1527,50581897322528),(1528,2292182181833754658491396832526342),(1531,454910297112125460),(1532,67),(1533,1013429776952729733),(1534,34088551882774),(1535,508962287592579113),(1536,6510256195),(1537,1130507972356915350),(1538,5704802357),(1539,77380144799411771899830473),(1542,1153058959735447774),(1543,8560329699926614810769),(1544,1153054010859184318),(1545,35737685082132),(1546,14610330271413866733609),(1547,46733606707253),(1549,119859452272786),(1550,1153054008711512233),(1551,1022421581367271574),(1552,243207025671061508),(1554,140753462108350),(1555,16174932161),(1556,53332488618001),(1557,8523413684433733386406),(1559,11990861065210066034732),(1560,1013428677844287623),(1561,999917878962151559),(1562,51133398310982),(1563,81917643235378),(1564,328789163828871173),(1566,382836208453361669),(1567,1130525566757953671),(1568,65289115423060840871428228),(1569,1080973868241920017),(1570,508966136890007593),(1571,9445746396616225120464),(1572,118760209309832),(1573,7969930299079227113605),(1575,131957301805245),(1577,508967236401635369),(1578,35737685082148),(1579,100615448461398),(1580,105015844151468),(1581,1049465172316979241),(1582,53330676531260),(1583,9445818460806795878576),(1584,569519521424225367597751271558),(1585,328798509677707281),(1586,680108418610380838),(1587,972895727750643848),(1588,120411020517526),(1590,72846340934460285912645768),(1591,1085494519158989001),(1592,968384433152589959),(1594,17614137148688570892724093505833017390),(1597,15101255827),(1598,51682885648454),(1600,1013428127752831126),(1601,756683909819277361),(1602,41543060664510647232006585043205275782),(1604,648564530729000969),(1610,1076480171736342663),(1612,454896551404675113),(1613,1085491218207965360),(1615,53332018757692),(1616,4353895502396998885398),(1617,4353895502397200211990),(1618,67707741933633083905573009),(1619,9445818439365111021737),(1620,1013431976379072695),(1621,101165003055239),(1623,7342659925882862485639),(1624,50581092057133),(1626,84024698282161779601981458),(1627,3800452665382795665449),(1628,999917878961578119),(1629,1319612968828518444),(1630,8892344050210917433480),(1633,262460819671553603842240454660),(1635,123709488152759),(1636,1071983720276877513),(1637,132506655138011),(1638,454917444139032612),(1639,8264789916149677891593),(1640,103913848479794),(1641,1130525566690705558),(1642,8781650096413811916950),(1643,71939646596753318401589398),(1644,6510215200),(1645,6510157841),(1646,14905446628855638204448),(1648,7248502869),(1650,508967237542551600),(1651,1008926177124515936),(1652,262470492037476332790507159556),(1653,144296838723723621971026709772674552471558),(1654,140750441906352),(1655,9445602264933259935889),(1656,132506252411081),(1657,999917878961954963),(1658,9003056068993060733037),(1659,8191327264454791561351),(1660,968378385838825638),(1661,968389931314954423),(1662,549710667369995835210221011076),(1665,8560329705974398263431),(1666,1436706559140151340),(1667,9261337509272361509036),(1668,604187283428337088971148689572),(1669,51130982113313),(1670,486445391383535689),(1676,58337459986447837458366600),(1677,1044962122311327951),(1678,2292182176090692842454464659079174),(1679,1008924524165496928),(1680,1071984270166999175),(1682,132506655170695),(1683,968375087236792486),(1685,463901001410486280),(1686,463904850171043881),(1687,14362869824),(1688,34156176231213392105799726),(1691,68010268698602297154076817),(1692,531458844850053158),(1693,122407539720160235898421252),(1694,6107603012),(1695,55531444805705),(1697,2150098845719447346883892655210500),(1698,454917444138770437),(1699,50583239294995),(1700,1013428127484412088),(1701,4021845109567419392038),(1703,972878685320314901),(1704,50583239622676),(1705,508942496182009897),(1706,62128111853641),(1707,60453559790618005377974404),(1708,5704744980),(1710,508962288934920252),(1711,15101255878),(1712,7248240693),(1713,62126769553453),(1714,1013428123457339524),(1715,118211594469526),(1717,122060220809414),(1718,14430126278),(1719,67077793226821),(1720,53332622876752),(1721,963850594338021462),(1722,963863238788849750),(1723,1044962122512515238),(1725,7584055341),(1726,35737819324452),(1727,35738154827793),(1728,4362469393),(1730,53332018831392),(1732,140752589406319),(1738,17181663422),(1743,88515048603696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080943 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105c4e8895918b1 0x1b6c28884390832 0x1be437988a90db2 0x106644f811a882f) (w 0x17ec57080271985 0x24a21cc63d151e 0x56c19c8bd3121e 0xf14293803b1016)) (q (w 0xbf40c988b500f6 0x1b7e19987688bf7 0x1bca38bc15b01f9 0x114a379c6d90b02) (w 0x22ba229cbb901e6 0x1dec2b5472f82ba 0xdac473456b8e9a 0x1cee35584db05ba))) (q (q (w 0x1a660d286cf0d31 0x1a641a18767133d 0x171617e85c48ecf 0x10dc22085610f09) (w 0x1e5c22e88c68883 0x2c4c444445d8aee 0x185c2ee476d8762 0xb4a3b9c3c10c9a)) (q (w 0x315c3ff42d38a96 0x167c25087b28f0b 0x20f2250c14502b6 0x22ec62b47978bd6) (w 0xc9c3be8c9e900f 0x328241ec54b12d6 0xa6c154881d0d9e 0x5ac164489d8fda)))) (q (q (q (w 0x9b405587b2915f 0x18f456848b584ae 0x24661698868918f 0xa5e18b82970411) (w 0x1b2c11e823f1285 0x1f545aa8878847b 0x21dc3d984a512de 0x1c0412b829111d2)) (q (w 0x220414b8393071e 0x354214bc35f014a 0x21a443c825b0186 0x21dc18b85930aa6) (w 0x32c436b853e8fab 0xb4c3e380c901a2 0x30c08b886901b2 0x21ec3ea829d1092))) (q (q (w 0x211c43e8b7d0106 0x2492169c877062e 0x17d629085f50f46 0x1bac36b863d15b5) (w 0x17d23eac6e71962 0xb4c18b829d186e 0x354400c8d4e8beb 0x21a42908cdb12b6)) (q (w 0xb4c42d85f50aa6 0xe3c380831710ee 0x8041038279072e 0xd7c0528881052e) (w 0x97411e86848033 0xa5e49b89e0847b 0x216c43d860d13f9 0x74c43c8065034a))))) (q (q (q (q (w 0xa5c0b5852b03b2 0x284c12b82490f66 0x22041af83970b8a 0x82418b87ed061e) (w 0x31c1a68cb485a7 0x7fc38a875510d2 0x35ec57086a50e8a 0x1c0443b85530dce)) (q (w 0xc5c104823305a6 0x2204365836d10fa 0x30c00c896f061e 0xb1c1558c2a83ff) (w 0x248436285c700aa 0x14ac46388788a57 0x66c0d2811710f6 0x21dc0ec81d300b6))) (q (q (w 0x235c12b816b043a 0x7fc295c38f0a4e 0xc3c440835f0186 0x7fe00c87ed12de) (w 0xc3c440835f0a55 0x1c24434452b8fda 0x21dc2a986e70d46 0x14ac18b82d30e02)) (q (w 0x14ae18b87c685a7 0x35bc4e08bf11589 0x50c01089811aa2 0x136c295838f04ae) (w 0x153438484f10d46 0x21a40ce803510ee 0x7fc1698965007a 0x22041af884710fa)))) (q (q (q (w 0x643f6896f061e 0x7fe1b686d08033 0x1482169c1931249 0x1864440430f997a) (w 0x14ae12b827303e6 0x1ecc43b80971221 0x5140a3814b0686 0x2a322fac37b06ea)) (q (w 0x168c258822f0fce 0x2ac0288d570b62 0x18640a78bc90162 0x7cc3d9804f0c36) (w 0x17d412b852b03d2 0x3544b289251252 0x134c6ba818903fe 0x66c63284f68b63))) (q (q (w 0x95c29581e90f66 0x20742698d75011e 0x16c4164829b1146 0x7a227bc1890d8a) (w 0x1eca13dc27b14ae 0x23c06c827b1afe 0x20742698d7503fe 0xb24155829b1146)) (q (w 0x13dc0c486c50b62 0x9ec6cf811684f7 0x35d40ff85b109ee 0x34492427b89a6) (w 0x209406389dc89a7 0xd14642820f073e 0x1fb4423887d0686 0x66c44e887b0556)))))) (q (q (q (q (q (w 0xb6c047829b05ba 0x6c44e887b12d2 0x24dc06c88690f3a 0x2594164829b1016) (w 0x23c13d881d09a6 0x259416482ad0d8a 0x2202047c6c509a6 0xb4c04742db90e6)) (q (w 0x25c4b2408f900e 0x131404080b1022e 0xab445742d3829e 0x45c02d8d7303aa) (w 0x2f24035830e89a7 0x6942698965012e 0x16341698acf10f6 0x22041a187b3029e))) (q (q (w 0x2a9c1bb825704da 0x1fb40ff86c506f6 0x2c2169c08f04f6 0x92c12181410b46) (w 0x25c1fc8059038a 0x2540c785e4838b 0x2c46ab8461045e 0x244204ac6c50156)) (q (w 0x25412b83750686 0x147c2be81c50b8e 0x2f24035814b10ee 0x9ec0ff800d012e) (w 0xb6a04ac145011e 0x6940ec887b04de 0xb24269816b0336 0x45c02d8d73055a)))) (q (q (q (w 0x51413d87ed0d8a 0x2544b240ab811e 0x25616982cf0156 0xb4c04a81470f65) (w 0x2ae1368d7e812b 0x1b1403589650449 0x25440e80ab0f66 0x7fc13d87ed011e)) (q (w 0x10dc2588220838b 0x22043db8d528443 0x1792112c4c70b46 0x74c1a1816b183e) (w 0x95c019822f06ea 0x66c11280b1015a 0x147c11083f900b2 0x21c45a40ad823e))) (q (q (w 0x52c2a6837b026a 0x259404b80ad10ee 0x1b140e281170186 0x2ac3d988691176) (w 0x23c04a881d124e 0x21e0ff827b0fda 0x2ae0a288f706ed 0x25440e82a9010e)) (q (w 0x20ca043c1ff011e 0xb9a047c0870032 0x20cc154834b100e 0x5440474095810e) (w 0x21c4198095103a 0x182c64c8878810f 0x2a9459a831713a2 0x18bc5c686650b0a))))) (q (q (q (q (w 0x23e613835f0dfe 0x52442d8a7301e9 0x267c2c2865b166a 0x239c01f80450ece) (w 0xe0c4248aad016e 0x309c37f8847062e 0x21e40d2869f0032 0x23c43d86cb057a)) (q (w 0xd7c05287ed01fa 0x2dc09b409582a2 0x34ac030805d11ce 0x1f4455287b304ae) (w 0x21ec0d2869f012a 0x1fb442386cb011e 0x54407e835f014a 0xbdc07d816880c3))) (q (q (w 0xd7c0528061103a 0xd4a030c6ff02a2 0x20ca047c2f7194e 0xd52030c88100c2) (w 0x97426b40958302 0xccc2a989a8814b 0x2c602a8cae815b 0x3d6327818f0bc1)) (q (w 0xcf207dc6ff1701 0x19e450241358c1a 0x13e20b4c6eb0dce 0x15a432e83df13a6) (w 0x7fe37e8c10838b 0x51c1bb87f90686 0x8863f1862915fa 0x1f8c112c55f0fd5)))) (q (q (q (w 0x1074546422f8136 0x9ee21b85770fd6 0x9ec25d851b0b69 0x9ee2f485770fc6) (w 0x146c3ab87cf042d 0xaf62bb85e9180e 0x88428d84bd0f49 0x9ec15e848f042e)) (q (w 0x15d410b42218bd2 0x146c46f815d097e 0x146c0ae8d370aee 0x15dc3f18afd0f4a) (w 0x23c42a18b2a84f7 0x1bf413d87f8857b 0x26c2f4822105a7 0x1fac3ba822f0fde))) (q (q (w 0x1bf44228216845f 0x14cc30586651996 0x85e3f580470fda 0x85c3f182250fdd) (w 0x89611787f30136 0x31a216dc49f1ae1 0x3dc2db8bfb01da 0x5743c8851b0aee)) (q (w 0x8943fc82db0fde 0x1fac3f4822f0fe6 0xb6c57e87a485b7 0x8963de82250ff2) (w 0x1e1c5ba83c101f1 0x117c34886590842 0x18342e38be10a32 0x279c5ba40f987da))))))) (q (q (q (q (q (q (w 0xa3c26740138026 0x12b424284ab0056 0xa3e1e28b77084e 0x1e1c3498c950cb1) (w 0x18342e38013051e 0x147407c83ed1992 0x1fcc11287910027 0x289458c428f845e)) (q (w 0xa3c2c086d9164a 0x1e4446c83ed01f2 0x8bc3f982250136 0x138428e850e844b) (w 0x89400983ed0aca 0x18ec4a38c9e8027 0x33942cf868106e6 0x1b1433287f9093e))) (q (q (w 0x152c3f485c7107a 0x249a117c65b0fd6 0xa3e3f187eb107a 0x1fe216dcb1f0dc5) (w 0x177449783ab12fa 0x20f436282db0c76 0xf441478bdd0496 0x1f8c11786010c06)) (q (w 0x1fa42e382250aca 0x26c3f5854b0026 0xa3e24a8680845f 0x33846aa856b08fa) (w 0x8943f287f50ff2 0x1fac00987e909e6 0x1fbc10b863b045e 0x16c0574217845e)))) (q (q (q (w 0x1fe4204840b0946 0x70c5ed8243049a 0xf443018d210fd2 0x146c67940af8c02) (w 0xe45888411015e 0x17742ef83ab0066 0x4c1128565042e 0x3484300822f0fde)) (q (w 0x146c5dc40af8b8e 0x1fbc1128565042f 0x90e05786b3045e 0x90c0e1824b0df5) (w 0x348430180af0d5e 0x2be2e382250aca 0x8bc3f786b31769 0x16dc1d58ae28487))) (q (q (w 0xf440c9815d0bc6 0x2e400b80f70f4a 0x19943f187f90a36 0x90c3c489270136) (w 0x8bc3f780af0cb6 0x1fa42e382250aca 0x2fec2db40178026 0x146c0ae80f713ca)) (q (w 0x2eb2057c2250aca 0x138c3c3806b01e2 0x243c48f820d0892 0x8be31d84c908b6) (w 0x138c2828ad30f0d 0x17940c7820d0892 0x1fbc24f86810c76 0x196c05c87a5015e))))) (q (q (q (q (w 0x1fe43f4809b0fc6 0x4c2fb85f90ce2 0x8942b280f70b8e 0x355a121c0170c16) (w 0x127c12183ab0f9a 0x2bc3f78ce504ae 0x26c3f180b90f4a 0x5c30587f90bee)) (q (w 0x90e32d80130fd2 0x1d42f280330165 0x18ec12b82430326 0x127c3408ce5045e) (w 0x2e43d280af0fde 0x1fa404d87e30cb6 0x17e4338866f0ff2 0x4c00b860b0bee))) (q (q (w 0x51456140b38b8e 0x2bc3f7849f0166 0x196c2fb80b90f4a 0x1fa400b860b0ff2) (w 0x26c3f187eb0026 0x127c56187ea815f 0x1fa400b860b0ff2 0x26c3f1814b0026)) (q (w 0x35403a8c668167 0x2cc3f7851b01ee 0x2ce1128565029e 0x8be2c785a5139d) (w 0x16dc1f9890f0999 0x146c6af815301ee 0x1a1c31d822f0fde 0x2cc3d28c830946)))) (q (q (q (w 0x171c1128565015e 0x1fa400b860b0ff2 0x4e04d87e30026 0x5e03580f1022d) (w 0x1f8c3f58c170025 0x1b12009c7e10136 0x1fac3f08013182e 0x249a009c09b0fc6)) (q (w 0x2c8a009c0130f12 0xac213842b0e3a 0x138435e86b30bc6 0x29641bc40af878a) (w 0x320c3f7814d0d0a 0x1244256845f0f4a 0x9ec38240b38ff2 0x185c3fc83e9151a))) (q (q (w 0x4c04d86b9015e 0x2cc62582250aca 0x15941e280af0c2e 0x1ae404d87e3044a) (w 0x238c1d340af89c2 0x8942b284e3015e 0x1492057c51d1162 0x1f943fa88c30c52)) (q (w 0x10bc0b740b38136 0x13cc11287e50166 0xcfa059c09b0fc6 0x2cc249814d8a96) (w 0x1fa404d87e30fd6 0x26c11040af815e 0x4c3f980af0fde 0x26c05787ef05a6)))))) (q (q (q (q (q (w 0x4e3f587750026 0x4c29e8b450fd5 0x64c04240af8f7a 0x57c3d381210bb6) (w 0xcb431487250a4e 0x146c0618b89062e 0x1fac02387ed015e 0x17940c983a68167)) (q (w 0xeac35e8cf70c76 0x262445881530dd6 0x146c059857718f6 0x2e2436280af0186) (w 0x11c3f680130a7a 0x10c45640af8fd6 0x97c0a140439286 0x1e4c249864b0b2a))) (q (q (w 0x1ca439987110e86 0x1da41d688ed02fa 0x1f1c35186d50dae 0x25ac06883270b96) (w 0x2cc3528cb08167 0x4a059c3270f8e 0x2be057817d8876 0xb2a0bec58f02f9)) (q (w 0x35409f422192e6 0x31ec37e878700f6 0x1e2c3f687db0606 0x1fbc2d785a1015e) (w 0xbca09fc01302fa 0x4fe3f5813f1712 0x1fbc28c815301ad 0x2bc3c587ed02fa)))) (q (q (q (w 0x142a09fc13f01af 0x1fbc28c80f90aee 0x2bc3c587ed02fa 0x16bc4dc850081f3) (w 0x4fc07c87e101ae 0x146400987eb0c52 0x1fbc057878b0fda 0x327a009c09b02fa)) (q (w 0x152c19388ed0ede 0x35e06182ca815f 0x2ec207cc3b90a69 0x174c000801f07ce) (w 0x10d43a687330eca 0x63538ccd09b2 0x4fe20784731761 0x1b9c079869b0fc1))) (q (q (w 0x3643c587ed0c52 0x14f42e186c70d86 0x15dc58d8c070fe6 0x1fb400987f10136) (w 0x15644c4417d8f16 0x1fc4335809b0c52 0x26e0be87eb0026 0x167c2498ab502dd)) (q (w 0x1fc43f287e90cd6 0x52c3f5854d0026 0x13ac26a852e82df 0x1fac2a6878b0fda) (w 0x196c20b417d82de 0xfb43f986c7117e 0x1474076851507a2 0x4c3f8855f0aca))))) (q (q (q (q (w 0x5bc3f5878b0fda 0x1bf43de809b0fde 0x167c36a8b868137 0xedc19686e70abe) (w 0x1fbc2a6814b02fa 0x1f943fa87bd0136 0x1e2c3f580130fe2 0x4c40087f08137)) (q (w 0x1fac2ac809b0ff2 0x26e18080138f7a 0x5be17d81870585 0x5f65fc822b0e89) (w 0xc2112c097113d 0x13a414f40318c22 0x2022117c31d15be 0xc044864243862e))) (q (q (w 0x9ee2528c2884bf 0x11c40e42d38f62 0x444a042db9036 0xc3e57e87b08603) (w 0x45640281930229 0x33c219ec4a31129 0x53c04e433f8a3e 0x12945618868813b)) (q (w 0x514485815b0f66 0x96a1a5c83300c2 0x20743c280d51232 0x21c43c80610032) (w 0xd2e1a5883305fa 0x2aec673435386da 0x357442e43838792 0xe0c33683c31116)))) (q (q (q (w 0x220c43586f50b02 0x93c37a43838dee 0xdf41c143ad83d2 0x24fc49b83170412) (w 0x48401c86230586 0x108a01cc0d505fa 0x222442e43838956 0x2b9428685810706)) (q (w 0x6344418a4f1116 0x2b2442e418d82d6 0x222c28688850846 0x1bd433686f70ce2) (w 0xdf404984610712 0x24dc01d83390412 0xe42ac818d0586 0x4840ad886b1106))) (q (q (w 0xe606a82fd023a 0x16040f486250601 0x19cc12786710cda 0x4a01dc6f50dee) (w 0xe2401d409383e6 0xb0c104838506fa 0x17ec40281930d76 0x35417e81210072)) (q (w 0x63616888828073 0x144a0f9c17b090e 0x9241fe8397020e 0x7cc37a86730ce2) (w 0x21743da855906aa 0x24fc49b83390412 0xa403d80750026 0xbf401c84310056)))))))) (q (q (q (q (q (q (q (w 0x3e43580d5001e 0x1ed4445895b0319 0xbf4089807501fa 0x64c0d78d088073) (w 0x262444183ab0d8a 0x35417e80fd12b6 0xea083c559062e 0x1b9c44186d30326)) (q (w 0xe141c4855912b6 0xbf40098039020e 0x82418b851d01aa 0x45a01cc33906aa) (w 0x1bd437d83890a12 0x9e40f48937049e 0xd5401c818700f2 0x35417e83390412))) (q (q (w 0x220c2ac88888073 0xe4293816b0326 0x21ac00788cd01aa 0x213437b400f86a6) (w 0xac49b85770e02 0x3c0af851b0242 0x3e1a982fd01aa 0xbf40af88a5087d)) (q (w 0x119c0bd40398a36 0x219416386c51106 0x233415680c110d6 0xe43d080d3114a) (w 0xee17e8353001e 0x35ec0b583d703b1 0x1b1440782c90026 0x96c6ac8883019a)))) (q (q (q (w 0x8cc2ac80fd1116 0x16c01d83170412 0x2fe44528117119a 0xab405a88871a3e) (w 0x21ac17e87a101a6 0x5441a9800f0072 0xe63c2881e801f 0xee35886bf058d)) (q (w 0x3f45eb8aa31855 0x41e19c83370412 0xb0c1c7816b15ed 0x1bc0258013020e) (w 0x44e17e811700b6 0x1acc360816b0589 0x444009853703b2 0x5ee078805b00de))) (q (q (w 0x1b14376889b0589 0x1814304868d0c4e 0x220a0c6c80907ee 0x7ce36281af92b6) (w 0xaac0eb827f199d 0x21740c682c50336 0x2e9a0c6c01304ae 0x74c0ec819b00ca)) (q (w 0x2174009818d02d6 0x17020c6c25707ee 0xaac1d882c503ca 0x63400388e91106) (w 0xe3c12b817b03e6 0xfdc089885d0726 0x3c443582fd18e2 0x41c0378d18800f))))) (q (q (q (q (w 0x1c10482c1037e 0xbf463883f70226 0x35ec3a2400781e2 0x41e063871315c2) (w 0x3f44458d59019a 0xc5c10482330ab2 0xb12089c88717f2 0x1ed413f82ab03e6)) (q (w 0x34ac0e9806502d6 0x5ee12b82fd034a 0x190431f854516fd 0x128c51e86370d0a) (w 0xc1418c87b51106 0xa4c47482911116 0xe3c12b817b0026 0x207c00388850226))) (q (q (w 0x3c401e8bf91026 0x21ac17e8c7110ba 0x44e1c0876a800f 0xec43d7417b85fa) (w 0xc641558883058a 0x15c3778516831b 0x60447988fd0d82 0xe640f9818d041a)) (q (w 0x2174078806f02f6 0x5ee2f482fd18e2 0x13bc0ea8557111d 0x30c0b5891717ee) (w 0x221c0f982c7058a 0xb6405d829b0d56 0x69434c83d505ae 0x217401e817b0026)))) (q (q (q (w 0x1b2c1a182fd18e2 0xe64345888a82f7 0x764304825704e2 0x1ed402d804b145a) (w 0xbf400b81170076 0xd5200bc3f701e2 0x30c4f48883031e 0x31c442e816b002e)) (q (w 0x1bc4304401785fa 0x1b0416c85170336 0x3c436282c50536 0x63640483f70686) (w 0xb6449981cf027d 0x18d435581750aae 0x220c1d88bf713d2 0x5c29380c3031a))) (q (q (w 0x1b2c1a18887007a 0x31c442e817b110a 0x5e435800705fa 0x2540dd811303d1) (w 0x221400b801300de 0x21ac17e800702f6 0xec0888512802f 0xfdc30480590d7a)) (q (w 0x2d04009403b81e2 0x4a04ac05b00de 0x1a6444181138312 0x16406183d113d2) (w 0x2560b58095022e 0x7cc16c829b0589 0x25447d8013034a 0x944122803b110a)))))) (q (q (q (q (q (w 0x1b2c00b892d04a6 0x2174003834301e2 0xe443582fd18e2 0xd4c0078151001a) (w 0x5c19c8354802f 0x3c1a98151000e 0x47c2bb8cb8800f 0x3c4003815f0a36)) (q (w 0x1e1a982fd001e 0x327c37580250849 0x217c49083171aa2 0x34c3ae885904b6) (w 0x1ac03a843f182a 0x154c5708a690916 0x3e17e886301fa 0xf4407384e31531))) (q (q (w 0x127c4bd843f0b2a 0x4443598510802f 0xe6416182c50dde 0x1a943738317071e) (w 0xb6406c816b0536 0x8d411b8ae703aa 0xe612b805b05fa 0x1d400b8ae104ed)) (q (w 0x16c1b680a300d6 0x336c13b403b95da 0x2bb456c836d15c2 0xe3c18b82bc812b) (w 0x2b843d8835f1aaa 0x25ec138859508f2 0xe401d8095131e 0xbf45fc8ad915da)))) (q (q (q (w 0x544007825700b6 0x158c00985530d96 0x21b2007c00706a6 0x209455881751aa2) (w 0x1b9c37586d70432 0xc5c3628acb0aa6 0x34c15685270592 0x5ac17e8bf9016a)) (q (w 0x162c2168a2e8073 0xce4104835501fa 0xbf406a8029126e 0x359a014c0ed02a2) (w 0xee07682fd127e 0x13401d811109cd 0x10fa01dc029010a 0xa401d806b0072))) (q (q (w 0x7640eb816b0ac6 0x16c0038353001e 0xab4164400f8026 0x1c5c042402981a6) (w 0xee66d87a88073 0x5c414408580ea 0x20640428039170a 0x206200bc59100b6)) (q (w 0x1ac02589350076 0x5e17e801701e2 0x22940a289ab1325 0x1e7c40d80e709c6) (w 0x1c403d851d05fa 0x204c1ab81008073 0x1c401c80f3126a 0x3c00b807b0a3a))))) (q (q (q (q (w 0x3e003835305fa 0x21b200bc33903f1 0xe63d88a671206 0xee47a899b0a29) (w 0xd4c17e851d0e31 0x162c1a9406b801e 0x3542c8879e810b 0x3c43ff409581a6)) (q (w 0x7ec12e82408147 0x1d1423f847d14ea 0x1b8c2ca878f0eaa 0x124c383800b0e26) (w 0x245c1d986a309b6 0xc8427884ed17d6 0x2fe401e8d51066a 0x154c061816106da))) (q (q (w 0x2540518819000e 0x2ae4430409586a6 0x28e28b83d107ee 0x1c8c0708309073d) (w 0x3c405183b30016 0x13c43158bf9007a 0x13b426d86a709aa 0x1b2c1a9843f0436)) (q (w 0x260427686a30dce 0x34c06a80c3012a 0x502005c0070aa6 0x210404b80510702) (w 0x1ec40ad858f05fa 0x336c3d8815b01fa 0x227c0788859113e 0x1c1a980850016)))) (q (q (q (w 0x167a005c06b0026 0x27140a2815b16ba 0x14642c855305fa 0x1b72042c2fd1389) (w 0x8a41854095931e 0xa341618763031e 0x25457286ff0672 0x16642cf85650922)) (q (w 0xbf4042814502b6 0x2712028c0510a96 0x2c028408582a2 0x1c1a9800f00d6) (w 0x3e0c989448017 0x8241c38bd10df5 0x5bc1aa89370a12 0x5c0c380790f46))) (q (q (w 0xbf407380f1087e 0x19cc1fe40518e56 0x1ae37d85170ce2 0x1ac29d82950029) (w 0x24432a846f0b16 0x134419c820906fe 0x10fc06084e30b1e 0xd541c7406b8af6)) (q (w 0x1ac161818103c6 0x1fc21f880f079a 0x14408b806f00f2 0x15ec395843b05fa) (w 0x17f42e440518b1e 0x1ae36d82ab0892 0x140c681825500b1 0x1b6c37d806b0d7a))))))) (q (q (q (q (q (q (w 0xaac16281db03ca 0xfd41fb867480b3 0x1bec02c86b30a2e 0x9e418c86db0b16) (w 0x1c9a02cc38f11d2 0x187c28b86c50d82 0x1ff40f481bb00ae 0xd5437783810302)) (q (w 0xb041c388fa80d7 0x310403580590412 0x34c21f80f100de 0x15ec395805101aa) (w 0x2542cf405185fa 0x40c01d4059828a 0x60400b85270077 0x160c0a2835506fa))) (q (q (w 0x1440ad80590a3a 0xea00bc2fd0aa6 0xbf42c1814501aa 0xe141d6403b8a3a) (w 0x5bc49b82090712 0x16cc078843f030e 0x160c04180170076 0x154c028815b00b2)) (q (w 0xbf460e401785fa 0x2c00380170dfe 0x1b04162400786a6 0x1ec49f85d48017) (w 0x354006811d0056 0x12644618598802f 0x1c27980e28057 0x1abc35d82c68077)))) (q (q (q (w 0x21d42a9825a80a3 0x3f202cc86b10da 0x24643a806b82a2 0x16204ac007008e) (w 0x25433b8059808e 0xb1c36288d7000e 0x3c02c409585fa 0x49446280e9087e)) (q (w 0x1444cb82ad000e 0xec10e8299048e 0x149c0aa806b11ae 0x241c04a82ab05fa) (w 0x8745e5400f86be 0xec1af890702aa 0xaac29388d705fa 0x3e007806b012a))) (q (q (w 0xa5a01dc15f01f9 0x7640b588eb0e02 0x146009804714ce 0x20402d8339000e) (w 0x59c007803b0242 0xee28f82fd02be 0x14202cc15f0b89 0x1ec442c806501fa)) (q (w 0x57c007833905fa 0x11c00380130076 0x4bc3808059000e 0x11c003403b82be) (w 0x16617e88f880a3 0x25600783370502 0x34c2051c1a512e1 0x2d62a986eb0e5a))))) (q (q (q (q (w 0x1ec443a85530141 0x92437c856510d6 0xd5404a805904fe 0xcdc19c80510412) (w 0x21d202cc03b001e 0x82437f8233016a 0xc5c0038bf900a2 0x120a007c059001e)) (q (w 0x3c1c8405990a6 0x7f2007c0070076 0x57c2f487010e56 0x232c459811e8077) (w 0x299c695805b00ca 0x1cac2e280130f62 0xec40d870101fa 0x3c06a82fd008e))) (q (q (w 0xee0af858f000e 0x1a204ac15108e1 0x306c1c7806984ae 0x2d6446281410a72) (w 0xd7c13d87b1012e 0x22cc2a981a502a2 0xbf4028886b1036 0xf4200803b000e)) (q (w 0x354069843f0b56 0x16f2050c013001e 0x10041b680a100d6 0x97c160848c80d7) (w 0xbf400780830c3a 0x10042de83110526 0x206a050c06b06da 0x35ec2d584391306)))) (q (q (q (w 0x21c443685530b86 0x28421f805110d6 0x35403581cb0b26 0x1ae01d800f01a6) (w 0x28666d8bc90f61 0x13cc290889f05fa 0x2164003803b10d6 0x1c023800f00d6)) (q (w 0x1ae03780128077 0x16fa037c2a91481 0x1ca05ac51f1542 0x3c437889f0b26) (w 0x18f451340738076 0x171443680b514ce 0x1cc0098701026a 0xbf4037851f023e))) (q (q (w 0x227c1f880710cee 0x1ce01d800f10de 0x3c0288095113d 0x1a4483409585fa) (w 0x6fc1af8b590412 0x9ec3d88bad0336 0xbf4037881b007a 0x227c1f880710802)) (q (w 0x154c01d800710de 0x254082805110d6 0xa44169403d801e 0x154c01e8013123a) (w 0xec437889f05fa 0x1cc007805110d6 0x21aa01dc15100a2 0xf627985210142)))))) (q (q (q (q (q (w 0xf40af87010b89 0x14444f803b10b2 0x1a600382fd001e 0xb4451e863d10d9) (w 0x19dc097801314ce 0xf40af80690f62 0x227c003803b10b2 0x244007805105fa)) (q (w 0x154c375400780a2 0x7bc009400f8666 0xf63e0843e8077 0x2b3c5c684810d2d) (w 0x182c37f8bd50cca 0x346c35b826a80a3 0xd7c31740698b0e 0xe94039c58b00df))) (q (q (w 0x2562c583a48123 0x268a050c1791285 0x25633286b7012a 0x233a060c2f719f1) (w 0xa3411840d381e6 0x38e28d826081c3 0x39e3d980470f61 0x49a074c6fd188d)) (q (w 0xc5c11040f182b2 0x4a07ec54b193e 0x15dc1d041018c3a 0x2f628e80bc8207) (w 0x15ca093c0cf000d 0x146c22e412f8b0e 0x566365869e826b 0x152207dc35d01f5)))) (q (q (q (w 0xbcc4a5415b8552 0x22e179808a82cf 0x132a021c6cb0085 0x18ac536416f8a3a) (w 0x5ee36284a882f3 0x3720c4c62b164d 0x1b340e240dd8c5a 0x64e19383c6831b)) (q (w 0x106a0dfc62b0625 0x5c400141c58c1a 0x73e5fc88e68007 0x4a0c8c69d0321) (w 0xa2400941d5850a 0x60e0c1801283b3 0x4a0c0c1810025 0xa4c00941db84f2))) (q (q (w 0x79630c801283c7 0x4a0f7c60f0025 0x184c00941f38c36 0x7f630a801283f3) (w 0x4a110c2f50025 0x9f4009422985f6 0x7760ee80128467 0x4a03fc07f0025)) (q (w 0x1e400940838106 0x61e0c3801280f3 0x4a11ac2f90025 0x6cc00941b18362) (w 0x6d60da80128367 0x4a0ddc1bb0025 0x61400941b98372 0x62e0c58012830b))))) (q (q (q (q (w 0x4a0f3c1e70025 0xbfc00941b7836e 0x7ae0f580128483 0x4a0f4c1e90025) (w 0x7b400941f183e2 0x70e0e581c28027 0xc0a0e3c1cb038d 0x5ac06b41cb8396)) (q (w 0x1b1408985e281af 0x42c086809283db 0x23e1ad808e8217 0x327a086c24b0385) (w 0x2faa122c3b1065a 0x152c4448c9f056e 0x150446142478762 0x94604c85988493))) (q (q (w 0x94e11a80830075 0x10fa12dc2351a4d 0x1aec2cd425f836e 0x98667d8a1914ee) (w 0x2c6437d85ff1951 0x18240e181f884d7 0x303433286b70c02 0x764119820c8387)) (q (w 0x1ae40178d6a8467 0x23b2138ca2f0282 0xc9c42442798a96 0x4640e5808284fb) (w 0xf144a0427f8236 0x40421442858316 0x88450e42898106 0x197414742918372)))) (q (q (q (w 0xa4e0c181e8851f 0x5142c580ed0f31 0xa56445826f06f6 0x15741738367038d) (w 0x1c421f87c10562 0x3cc08e807b0106 0x1ee0dc825a80e3 0x66c35d8a4b14a5)) (q (w 0x4761ad8a1914ee 0x1bea12dc3431631 0x2ae432d86a915fe 0xa5e0d286cf133e) (w 0x6ee1f881bb0c0d 0x3be07781b71431 0x61e06a81870585 0xea0dbc4e311e9))) (q (q (w 0x7c214cc0931486 0xab617582e91202 0xabc17581b10419 0x24a15ec84f120a) (w 0x113c57842c183b2 0x2e3c050871a858b 0xb8c0218375155e 0x10e3648347053a)) (q (w 0x2860dc81f903e1 0x29da163c5a710d5 0x1e414942d18562 0xac41b0843f03aa) (w 0x6e435a86bf0d82 0xa4e04d829101de 0x96013802511dd 0xfea013c31f053d))))))))) (q (q (q (q (q (q (q (q (w 0x1afc615860303fa 0x80410386710d76 0xa4c14880ef0372 0x394168420786b6) (w 0x79c014843e8523 0x34e20f3c06b00f2 0xa4e1318b2d0866 0xa7e18e832b1049)) (q (w 0x1ed40f48cab0391 0x177c57e81ef03ce 0x1b14100821f045a 0x904161880b1146) (w 0xab401d41c98226 0x20d4039888483cf 0x33c43540739116 0x33e00383171092))) (q (q (w 0x1c15d812710d5 0x207c0798a770536 0x1a067c317019e 0xd641724127858e) (w 0xd6c17782a90b56 0x49c047881e843f 0x56a048c091019e 0x33e19c82090362)) (q (w 0x49e08086650375 0x12c10681810125 0x159465b404b8366 0x1fec544415b8ece) (w 0xf640ad411d823a 0x7e40da866882b7 0x6ce0d2897e8363 0x2af20b3c16708a5)))) (q (q (q (w 0x1d5c07487cf0976 0x12bc37040e98a36 0x79408985e0836b 0x15dc6188c608377) (w 0x1f4c3ed843e8563 0x22fc3cd84fe8577 0x256468342c794c2 0x52168c6651606)) (q (w 0x832169c48f026a 0xe5436d867103aa 0xfba171c6f70df2 0x38c09a801506be) (w 0xb4e07182d285d3 0x4d407187570029 0x3644548c8081c7 0x6cc16b83d10cb6))) (q (q (w 0xbbe2bb81a50ece 0x3202025c04b03d5 0x22a40e1860900a6 0x15dc60686b70cca) (w 0x12ec328869480a7 0x14c1f980150387 0x7ae06c88da80a7 0x274434a864d18b5)) (q (w 0x33c10482810cda 0xd92067c21f066e 0x205440c8829170a 0x1e421f4209903e) (w 0x60c12f406b80d6 0xd0c4d64183855a 0xa063b0886284bf 0x2e1424480b31041))))) (q (q (q (q (w 0x205440c881b1052 0x8d42c586ac855b 0x2fe438282ad05eb 0x207a17cc4f302c2) (w 0xbd638282f905ea 0x2bc42d80b310f1 0x26ca059c0470a96 0x3ac356811f0aca)) (q (w 0xf6424f840d00b6 0x2164437887510d2 0xab411a8bf90166 0xe9469788e117f2) (w 0x2ce38282f50a42 0x2ce05988030411 0x1c142c5836901fd 0x8c2a987d481ff))) (q (q (w 0x35f4193827d171e 0xa74453886f10ea 0x169c418411f8502 0x20d208fc0b3023e) (w 0x2cc08f886b182e 0x7c4089861e8167 0x48c2cc411f83d2 0x2fe4091c54b0296)) (q (w 0x52c24f8cd883d3 0x8260f4887510b2 0x95401788a91ad9 0xa410181250276) (w 0x51436281130f32 0x152c460859f106e 0x162c0768705091e 0x20bc41f8d2f093e)))) (q (q (q (w 0x2cc12082091062 0x162c20e86f68053 0x722092c39110ee 0x220c092874916ae) (w 0x20d4445870508ce 0x904014886b10ba 0x2e8c28740298166 0x1bdc37c86b9187e)) (q (w 0xb0c1d586608167 0x4960f2811302f6 0x1f2c3a486890df5 0x7b40dd80f50d6e) (w 0x94207ac1e50b16 0x52c421855309ca 0x8c20bdc1e90277 0x6142f080330676))) (q (q (w 0x6160f281d90c9e 0x205446a80f30579 0x91c41b81850b4e 0x20c44178d2f0052) (w 0x90c6ac418582f6 0x1b1409280c3006e 0x230441b81e50226 0x20c401481850482)) (q (w 0x14fa092c17b105e 0xd1421987971a76 0xc9c10a837702f7 0xeac07a41859afa) (w 0x6bc19685591312 0x21dc41a8b890482 0x494435885d008e 0x8d409c40298052)))))) (q (q (q (q (q (w 0xf6c07588d281eb 0xd22092c2350afe 0x90404341399a0a 0x46c03c8924835f) (w 0x35640a980c30242 0xcb4120851b008e 0x1f1208dc0291712 0xdd4322823f0cba)) (q (w 0x2e6139833d0172 0x1a845c7836b020d 0x12d20e4c0cd0d4a 0x6bc43c41d999c2) (w 0x46c44085d91592 0x179208dcb89008e 0x30c1d5863b1016 0x15646ac89890dd6))) (q (q (w 0x119c41b81130d8a 0x2a0f6c83f0e4a 0x20dc61881130d8a 0x146c0c384671aca) (w 0xc5c41f872518f6 0xa408d8d2f03da 0x30cc21f400b9712 0x54c0768d49141e)) (q (w 0x163c4668c7b0482 0x11c5c4885b0aee 0x2aa005c00b0052 0x3cc10b80f50d82) (w 0x1542055c51b046a 0x206c42480c301da 0x31ec28d806b0156 0x1062055c3250aee)))) (q (q (q (w 0x54c0768d4907ea 0x2ac28d82411abe 0x3d6014800b1062 0x224a08dc1530249) (w 0x19c54d8af10776 0x1f5461a89310172 0x212449d80430046 0x46c40d829d0886)) (q (w 0xf6442188710b1e 0x216443a886f10d2 0x191461740b9864e 0x496251833d0e1e) (w 0x1b9457886a30c61 0x126c0b48679186a 0x1d6432e812500ce 0xf64363884310e2))) (q (q (w 0x66c522412590b2 0x19c03f867d023e 0xdd412b82730f62 0x200c40d8241024a) (w 0x21bc36388750b1e 0x21a401488310172 0xcb4005885901ea 0xff2005c00b1062)) (q (w 0x32a40da86c113ea 0x2e628d8235042e 0x5207ac23514dd 0x1bf40ff811f9b2a) (w 0x2eec0a282f0824b 0x2cc0da8343002a 0x2c37e851b0eae 0x317a0b4c0290aee))))) (q (q (q (q (w 0x44c15a8015095e 0x21e20c3c6fd03ca 0x11c12081af12b6 0x11c5c4816910b6) (w 0x15dc37e80b883cb 0x1bf407a881a8173 0x191c54d806681eb 0x3140c28d0b028e)) (q (w 0xc9c6be88490046 0x19e434884310e2 0x6161a18d890eb1 0x1fc65e8225022d) (w 0xdd40a382570f62 0x1394120815306ee 0x19c0c285d701b2 0x21a41ec86fd01ea))) (q (q (w 0x79442c886f02d2 0x26fa033c0290016 0x11a42d384d50376 0x6d42b082b108c6) (w 0x3a405c853d102a 0x2c37e851b0eae 0x20c40148d2f0aee 0x3b4138400b80ce)) (q (w 0x2c2c5835f02a2 0x19e04d88f88053 0xa405cc6ff03c6 0xc5c64d40298016) (w 0x7c00e88ee81d3 0x264200ec0251522 0x143a012c8430aa6 0x1ac62440f58d72)))) (q (q (q (w 0x128208bc00b0522 0xb6c04d80190a9a 0x11c43b885b022e 0x6601485210016) (w 0xcba08bc04700c1 0x30c1a788490f06 0x54445e812101b2 0x21c404d8c491036)) (q (w 0x21ac24f840d00b6 0x2e443a405b87b2 0x2164437886900b6 0xa400585210032) (w 0x2a144ae81ea8033 0xe5c0ea81db00b7 0x3474147414786b6 0x32c062855b1126))) (q (q (w 0xa7409b83331322 0x26c0a3881b0886 0x210c438870102be 0x21d40ce804707b2) (w 0x32e0ce804710b2 0x32c0f1870100cd 0xa400580190bb2 0x52005c00b000e)) (q (w 0x147405e80ed18d2 0x304c12f8c5c8033 0x3cc03880c3064a 0x20c2014c51d046a) (w 0x8440bd4067864a 0x52c4af8c5d018a 0x19c424893b0046 0x210c43880291036))))))) (q (q (q (q (q (q (w 0x5e40c940299062 0xa44354027804e 0x2ac5c4886f0016 0x20c2014cb891062) (w 0x32e43580678276 0x19dc08d413b9712 0x46c67888748237 0x105208dc00b0a3e)) (q (w 0x9cc34286870cba 0x124422f80e70a46 0x14f41a285b711be 0x21d406c87d517fa) (w 0x54c2bf833f04fe 0x9f45c780230186 0x46c40d829d1afa 0x21c4005851f064e))) (q (q (w 0x2e24418886f1086 0x13f2014c13b0052 0xb0208dc6d510a2 0x5c0db413b8302) (w 0x2f407684e71162 0xa400582410a3a 0x2b645fc8164802f 0x2dba05ec54b15be)) (q (w 0x21e40cf863d0186 0x11c43b8241035e 0xb1a0a3c0170052 0x167c5f783ab071a) (w 0x2bec2a5866315be 0x6bc43c85c30296 0x21ec01480830482 0x107c697887710fa)))) (q (q (q (w 0x5c0a388810202 0x331a0a3c00b008e 0x7246ac416582ce 0x59e2ac82a1065a) (w 0x1a1a0b2c57702c9 0x5a667084770ae2 0x18f40bdc6d10b99 0x11c0d7819f90f2)) (q (w 0x31b40e08428836b 0x220408084c10dfa 0x20c0d78879036a 0x107c43d80470a3e) (w 0x2c0238147002e 0x6be06581478052 0x206a0dac14b17d9 0x12740da82691006))) (q (q (w 0xa4435814b031a 0x21a442188711062 0x51c4378875002e 0x54c02c88b8802f) (w 0x90400b80598a3e 0x5e00580290106 0xee01d80570531 0x5ac089826510d9)) (q (w 0x31b414483ab0076 0x21bc0d784c10a3e 0x20c00b8101028e 0x200c01482410016) (w 0x75408540178052 0x16b403882bd0306 0x20c148851d01e6 0x75415e40298442))))) (q (q (q (q (w 0xa140498a29020a 0x67201dc18b078a 0x1b2c4114057808e 0x2e2400340938d8e) (w 0x944354101802e 0x122c080886f1036 0x960058401002e 0x3bc014803b087d)) (q (w 0x8840f980830522 0x2c00b80250053 0x57c3198120804b 0x5c041809b0a3e) (w 0x96012803b8016 0x40401280291035 0x3a012c00b002e 0x100400b848b0c7a))) (q (q (w 0x21ac012886d0016 0xee01d80298202 0x3bc05a844107fd 0x20c169851f02be) (w 0xea422f82210e02 0x94014803b1036 0x1c00580170202 0x2e00b80b9002e)) (q (w 0x20da00bc6bd1ad9 0x5a012c82f048e 0x245200bcd1b07e6 0xa628d80f3046a) (w 0x2e6c09788ff0029 0xfb40fe80830a3a 0x87448289de8077 0x20c11a825303e2)))) (q (q (q (w 0xe9a05ac1b903fa 0x244c34884e30092 0x14645f083ed0e6a 0xf45cd84aa8093) (w 0x49c0fc851d0746 0x1af41f686650b52 0x8cc050403d9616 0xb94072836300d6)) (q (w 0x6e42f3823519ae 0x52035c66503f2 0x1adc1688d1b0976 0x332c37e8577181a) (w 0x1bcc03480148143 0xba2034c6650dfe 0x7f402440b98e02 0x39646088208093))) (q (q (w 0x1ea077c81f1032 0x313c161407b8552 0x177c2f1803708ca 0x171c0f781130d8a) (w 0x90403d80ef0203 0x6640dc810e81df 0x3bc00541058552 0xeac45040ef9712)) (q (w 0x42e2ef85e30c76 0x43e2e381130d8a 0x3be005803b01dd 0xdc10682ab0591) (w 0xf3c08986c50362 0x394090c1f90b8e 0xf403d881f1032 0x2c5c480ef0482)))))) (q (q (q (q (q (w 0x224424f814c80f7 0x15e413440e590be 0x2a4c5fc854d0abe 0x43e0f7810e81df) (w 0x3962a5880101c9 0x258c1d880f90001 0x39443388911716 0x152c56c8bf909e6)) (q (w 0x2c2f4810f0076 0x20da000c54b1712 0x3962a58489021e 0x20fc072803b105d) (w 0x65c4800b0002 0x2e240058559021d 0x220c120846681cb 0x222c5c4885d01ca))) (q (q (w 0x6005803b0002 0xee0d886b70859 0x166416183170131 0x1e467e814b0222) (w 0x8340c0813b0096 0x5c4d8803b0466 0x2fe412080ed0b16 0x5e332854b03f2)) (q (w 0x2cdc59c80d905bd 0x16a4585819b0b16 0x5e33280170077 0x43c41b87251181) (w 0x5c01e854b105e 0x2c000807b1712 0x220c120895a802f 0x5c5c4885d01ca)))) (q (q (q (w 0x1ec00086650076 0x48c69740018016 0x41d2800117f2 0x834159843e8003) (w 0x10144b481b107d6 0x171c1e781130d8a 0x200bc12703f2 0x1a2000cb89000e)) (q (w 0x1bfc33281f913a2 0x3642cd403b83c6 0x66c16c82dd0686 0x4c14d86bb0d82) (w 0x8b41e5802d0596 0xdc23286570446 0x44c36285df0bc6 0x1b2c00585c703de))) (q (q (w 0x2c120893c8027 0x2a016c0011712 0x3940cf4037820a 0xb6023802d1102) (w 0x61c00b81dd0241 0x5ea00bcccb10e6 0x12ec347863b008e 0x5c3ee80150dfa)) (q (w 0x19940fc8ccb0142 0x45c4800b005a 0x8a45438056802f 0x65c48001002e) (w 0x9a424b85690b39 0x206c0a581b5093a 0xb600080ca802f 0xd6c0dc80c1040d))))) (q (q (q (q (w 0x30c03f8084807b 0x154c13d80ad0f62 0xb404d887510d6 0x14386404b8002) (w 0x111c43440058e6e 0x2c01e881b0096 0x12e016800110d6 0x2c025803b0059)) (q (w 0x2c035804a805b 0x21a4223886a8077 0x401d881b005a 0xa62bb8028805b) (w 0x24026805503cd 0x6e42e381ef1aee 0x57403f856e8013 0x215c0c987b10186))) (q (q (w 0xa4004886d0c7a 0xf405a883110b2 0x443a802d046a 0x20c2004c00b0372) (w 0xb400080b90156 0x1a8c37489528053 0x5dc50580a71ac2 0x1e5a01dc3270c7a)) (q (w 0x1f540988d0b042a 0x10c43a827d0046 0x210c4348871064e 0x10c01d829d18aa) (w 0x210c43885e9064e 0xb8a01dc86910ea 0xd7c22b88f914d6 0x242404d87010afe)))) (q (q (q (w 0x2c014803b1062 0x2440d802d0b1e 0x8cc4ab40098002 0x15fc4d888c9169e) (w 0x1bf466581f90cca 0x2c01680090053 0x21ac1b680668013 0x20c201dc001005b)) (q (w 0x2401d803d800e 0x2401b404b8002 0x146c39780f6806f 0x21d442b87b10482) (w 0xdc40d801310da 0x12c2bb804910b2 0x4e000800b0012 0xf4c24a8ac718f9))) (q (q (w 0xed406f80050ee2 0x2c3c35186d5075e 0x404436863d1416 0x2c2f4824109ca) (w 0xdb4004884310e2 0xdc40d801310d2 0x16000887510b2 0x14120808300b1)) (q (w 0x401e804b0012 0xa401d40058012 0x2401e800b000a 0x2c5c32940018002) (w 0xb82002c20106ce 0xbac17386fb035a 0x2e0d38b988013 0x1bda002c0050011)))))))) (q (q (q (q (q (w 0xd0c06c83d119a6 0x162c6968ca30ece 0x1ae41e882968013 0x351a009c5110a2a) (w 0x93c0e340298192 0xde05886fb05da 0x328c01dc0d90025 0x12612681c6807b)) (q (w 0x12e079835b04c1 0x1f1a026c0a91059 0x16618f80558dae 0x24f2033c26b11a1) (w 0xd0c51740698396 0x1ae5538d53028a 0x1e64128d4b0d05 0x1aac1d9882505b1))) (q (q (w 0x4b427684f11a8e 0x354c105831b0652 0x28a03dc6cb04de 0x1fe0d282d714b2) (w 0x4bc5cd80770029 0x1de1f6851d01ee 0x8ec0e980d70a51 0x270405e88c306a2)) (q (w 0x1bdc35786bb0da6 0xd0c2b28475093e 0xde42cc859f062e 0x13cc4918d85154e) (w 0x2b7c56c8c0104de 0x6fc0b440838a96 0x34ac32f801f010b 0x358c13781b30e06)))) (q (q (q (w 0x1c140a580828133 0x26e0008b8906da 0x33cc5bc80d5074d 0x14741798bb900e2) (w 0xf4450d84ea80e3 0x20540d287670322 0x1eac28e808100e2 0x124424f84a5105e)) (q (w 0x1c600080070a96 0x41a053c0070e71 0x19ec1c540a997f2 0x10405182dd1a56) (w 0x1c2455680a9008a 0x29c0d287670322 0x20ec3638071014a 0x2e2400388390e0a))) (q (q (w 0x162c04d854b0002 0x20bc03b87aa808b 0x20c2cf849f094a 0x45c480070e0a) (w 0x1eb2038c0450a96 0x152c5b784f10cfe 0x125c38484d9093e 0x34f44f98ce080ef)) (q (w 0xee44f986808107 0x63c04188c308fa 0x355441b85c70d8a 0x1e645b8882f0912) (w 0x514279859501da 0x152c56c8bf9000e 0x1b43d540838296 0x127c2528077105e))))) (q (q (q (q (w 0x1c382814b0106 0x1c402280011712 0xc7404240458b16 0x9bc55385cf0656) (w 0x354c18e809880db 0x7645cf40718d8e 0xd1c14a81bf041e 0x1c41a18371068a)) (q (w 0x1c0c695801f00da 0x9bc401881f034a 0x212c00388350e0a 0xdb407f4077910e) (w 0x20c2c888348107 0x2e2403b8884810b 0x21203bc0450002 0x20d2042c0451712))) (q (q (w 0x45c480071722 0x1ec369825a8133 0x3b45b8885d0542 0x2e2400388350132) (w 0x207c03b88871096 0x162c0008045010a 0x1b644f18014808b 0x1d43d440778d72)) (q (w 0x33dc08c8bc3087e 0x3b41968d590186 0x15dc000881502a6 0x146c0b28c7b000e) (w 0x4a03acb89008a 0x1ae4035407b81da 0x3b42bb88dd065a 0x1ec41c406b8a36)))) (q (q (q (w 0x1ae28d857700d6 0x138418a842d17b1 0x1f7c2c483f30d72 0x3546af8bb501da) (w 0x403580f7001a 0x1d463d80070aee 0x54c5c480450a36 0x3340be400d808a)) (q (w 0x354c6ac8347018e 0x35ec570826f065a 0x1ae401b40458ab2 0xde2bb88dd1226) (w 0x1ae0068b8914bd 0x3d201dc03b00fd 0xee3b3803b07a2 0x22434c836f0265))) (q (q (w 0x219c62184030016 0x14b407680130a3a 0x33422687130e9e 0x64438484eb018e) (w 0x167c2b284750e3e 0x52c2af8ab719ba 0x215444b81a50a9a 0x2e41f888b1132)) (q (w 0xc6c43f82591975 0x1c4c09981a31732 0xecc20380c70112 0x2ad4294852d12c6) (w 0x310c24c802b09b2 0x11d455b885510ce 0x1c7c2a6859f0abe 0xae44c814b19ba))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,40),(1,2150150837085366486082543937691666),(2,5071196681653200539107054826479766),(3,1581108),(4,77379185086769346858360873),(5,4868347825002251039797429607522345),(6,131955824664661),(7,7248551989),(8,1031444175261311109),(9,67103352950408151891894313),(10,14631420108),(11,450644330365429173962140041281),(12,14430077129),(14,4169401049958079438853),(16,37936372719621),(18,68916151280407807252758581),(19,277328794749613409626547912724),(20,50583239565331),(21,39880896632796094945472659977746677801),(22,15033073729),(23,126457260597391),(24,72846562322415717403254985),(25,13423386765),(26,8265105167024954974260),(27,4665511347147489833557789403955241),(28,72543961540755837296476201),(29,77379443782600718146789417),(30,549710667369599465110322454569),(33,262469584900340221157644345391),(34,34156065496703005473824809),(35,712789),(36,1035919733113798697),(37,1040453574143254711),(38,65965089436714193438302656806399295492),(40,8892371100950370779329),(41,348489191548199489154535333897286492471469),(42,53332018692155),(43,123709421002837),(44,53332018683957),(45,5192774759007331779641427198926918),(48,117655261069376),(49,72846562326921515114274992),(51,619039843300095630497195417778),(52,69823768085957489352679465),(53,131955824435254),(54,153825243843376579663412899030066224431108),(55,132506655113409),(56,18777495630921263983549346428270051369),(57,8265109680521260826688),(59,9261305980225672896716),(60,10323081998931927521660689935534660507260841771012),(61,8191327264450965594153),(62,1013416031312281672),(65,1080987070301134913),(67,1031441974760751156),(69,1031428780554108980),(71,9445818459706277462199),(72,9445818456409219014752),(73,15436529783),(74,8892371099851530100832),(78,999912929481638033),(79,4353679326865904705572),(80,1085495069049102551),(86,6509994004),(87,454916894383153205),(89,77379738957528052537032894),(92,15101255873),(95,896324638145159302),(103,5192893615154672578546726153412660),(105,118209782317108),(106,10000310324),(109,14647106643980540108804),(110,274853519207739438184538759212),(112,72846488364282292471103628),(113,1035951623783383233),(115,14362476560),(116,1085491218207866941),(119,279806488991789450800054853664),(120,123709823779009),(123,1040453574210543748),(125,137455128289455),(126,73751042776026291164971060),(129,123710025072726),(133,73753035317191151377416277),(134,860287595594170409),(138,567042129450343658537599672372),(139,117655261061184),(141,105785547646799723763482646),(142,42539210823288000650283594149882404905),(143,140751314452670),(146,132506252312766),(151,1040450275608486089),(154,123709488210113),(155,3691421716),(156,32038895686787773938122796),(159,3726625152293264719880),(161,62128782958640),(164,77380144817416823283982374),(170,7121298999747664085137),(171,1013423728363749521),(172,30240126844950),(173,9445196884334564794409),(176,7181353014),(177,9445818456959310438560),(178,1013428677844066356),(179,34156065577774395903451191),(183,1040449725382860996),(188,33853944789819433645621292),(189,963875880622014549),(191,10773348927599370608644),(194,77379553954088031552528439),(196,277331515718263861816842534956),(200,8191322699277344890918),(202,6510092336),(203,279806488954918483400289959984),(208,2150190453584585897409895756611588),(212,56628540219439),(213,140751918342327),(217,4353927053983474966569),(223,34156176055558711644823556),(225,77380144857960215316136109),(226,604187283243869657031421534341),(231,387322213545590788),(239,53330676531248),(240,123151745204276),(244,6510256193),(253,174826644299830),(255,132506252337342),(258,4353895526038042386439),(262,12483674284),(265,3911173669917072728105),(267,1013431976379170999),(271,9445818439364976762932),(275,140752589430967),(277,551275048163643787629194193084654450524164),(279,382843905840209973),(284,46733271146501),(286,4169324478868675223593),(290,454916894383218753),(292,267427088598958166599828865090),(314,531481387455733807),(315,277330607695589446404865884176),(316,486442091774746677),(318,35737819324436),(321,132503634845841),(323,1085494519158808759),(325,4353927053985890885673),(329,1000291218965268401521208664102),(335,2150098845719558054369934086127620),(338,292185888093213519860820262916),(339,1085494518890438849),(349,8892362091552159899794),(354,262472306053471627632427253826),(358,104465886789684),(363,34088551759894),(365,14362787894),(375,633893310124099456719575769129),(377,12416639028),(390,686641072052567967518955442850182695172742986536658976772),(391,79172421189697),(401,132506251829341),(415,16175079625),(416,9445746397715198877729),(421,117653516058676),(424,3910993502292410744876),(426,12953575596),(453,7248511027),(461,8187912261),(462,119990241451739539671531524),(465,70126220901799928511668391),(467,116008275722372),(468,123709756547255),(477,51682885427219),(478,11953940561512800755716),(479,11953940565911115702276),(487,1085494519158644788),(493,9224453027224081588384),(496,262474421489161483201370275844),(497,463926289976598566),(498,19608263110958699054210744291680600086),(522,34156176199688194714189870),(527,15436791927),(537,14905446628856175190060),(542,4362584112),(546,1085494518890610871),(565,66800826302577616448790664),(566,604186074354943536044001591337),(571,62129655373872),(590,62128917159968),(595,831929559901807477600748306448),(601,901254202544546668358113001492),(626,12885590077),(627,14497276102),(634,33853944789817235360546820),(637,51682885550102),(643,118779396995075568186834948),(658,6376087612),(660,52232909922324),(664,722987209224468274106188791845),(665,1085494519158989007),(673,262471398990104467996261335084),(679,67076719624269),(687,53332622876737),(691,531478088451285014),(694,1576312652513787964),(715,9445818456959444656288),(723,5704704053),(724,8892402627247341117606),(732,4021845122214286106644),(748,15436791910),(757,14352044306644888641580),(758,9445818439364641030196),(761,1085489568940482612),(784,8275500448898905409603325349347372),(791,1085494518689046718),(796,132506252443793),(804,144296838723723621971026709771024144056324),(805,13429734148748914294828),(819,1103503968993730758),(844,463909248687333417),(854,140752388030647),(866,16443547700),(872,117660629778493),(879,6174449700),(897,4169428067157797052452),(899,1751936540138848260),(901,1769950938648330244),(902,1787965337157812228),(904,1751958533056086060),(918,508960090381541455),(921,3350821),(924,105557411676212),(925,19608202268678927988761396700772614148),(926,508942496181952553),(927,132506252140716),(928,1783483730447679532),(930,1819512527466643500),(931,1842030525603495980),(932,1564844),(933,6107603004),(935,14942340130748496445506),(936,3187007),(942,3252549),(943,3318085),(945,77380144857958566250020956),(947,9445732821486113579049),(948,50581561843748),(950,454910296508047396),(952,14610298737421724516418),(953,9003096601389707141321),(955,508960088569380905),(956,3318097),(958,70126146529278156947759125),(959,3318111),(960,436899746289295377),(966,100615448461396),(970,55531511709741),(989,216195324652363781),(993,34088551882790),(996,132506252402833),(1003,1085494517548261569),(1004,6778691661),(1007,972859992817410181),(1011,1130533264211607716),(1019,3910998008641085620268),(1025,1499188),(1030,12685008949),(1032,7248289851),(1035,454900949786730537),(1042,2150098843603716459575852614696964),(1043,192420978090061),(1060,32989040254996),(1081,132506655170726),(1092,454914145604149284),(1094,160630890796419660827364190261152728629252),(1095,3689691127350883926025),(1108,140753462083795),(1109,51682885394454),(1112,14497276114),(1115,119859049816219),(1121,32040039506532928642973762),(1124,1153054011261960364),(1125,119303454752840),(1135,1013431976714641553),(1138,8560320698774203703348),(1143,30240126828564),(1156,88517129175104),(1163,32039928803546089866297350),(1165,140752589619408),(1170,10134519894),(1171,127008962437172),(1173,972888030498160785),(1175,72846562344937014544482356),(1180,391853304319385607),(1181,32989040255012),(1188,454892702644117542),(1190,75564873997622423430234160),(1191,69521647351997886754103337),(1192,8412616123095850721344),(1194,9445602264932790042685),(1197,828717862478225460),(1198,16845750444),(1199,35737685065760),(1200,67077793128493),(1201,454914145604223049),(1219,6174695484),(1221,109955995058228),(1222,382843355278901268),(1225,53332622876704),(1226,4827785482278566801817606686490711),(1228,15973703870),(1234,454892702174330888),(1235,454914143926263849),(1236,50581561843732),(1240,15973728443),(1254,8187977788),(1262,5704925204),(1272,140754267414711),(1277,463922444504735782),(1280,1013420427144495249),(1292,106115154362518),(1321,60480052568102),(1325,3910998008641286930471),(1328,56631627399206),(1331,1080943081043664937),(1338,13429734148748914237484),(1339,106115154460822),(1340,1153054010657718444),(1341,531458295094239270),(1349,508962287257034793),(1359,463926292258414633),(1363,508942496047636512),(1367,47832917008403),(1368,26391030702085),(1370,53332421550148),(1371,35737148137504),(1375,391843407506776071),(1386,3910998008641286946860),(1388,876636),(1391,6174548027),(1392,753723),(1394,132506050896044),(1398,6174416941),(1399,131955757547605),(1400,32040076422541273222185026),(1406,7583834129),(1408,436889300593090577),(1413,1085494518957662409),(1420,9224412491528900444350),(1426,120410953269398),(1428,9445818460806795624557),(1430,14905446628855839596585),(1431,1085495069048840375),(1432,495452590638030889),(1435,8892371097102147199126),(1436,130857119236286),(1452,47832447107091),(1462,16845209692),(1463,59380138156052),(1465,67075914219597),(1476,696373),(1478,132506654875825),(1482,29140413947945),(1484,328789163828887559),(1485,120411020517574),(1486,3959857188),(1487,8191210109287264649254),(1498,15101255890),(1501,9445746397715736666272),(1503,14315123789751604518916),(1505,4362412049),(1511,122606351818844),(1514,132506655170758),(1521,243207025469734916),(1532,67),(1535,508962287592579113),(1536,6510256195),(1537,1130507972356915350),(1538,5704802357),(1542,1153058959735447774),(1543,8560329699926614810769),(1545,35737685082132),(1551,1022421581367271574),(1552,243207025671061508),(1554,140753462108350),(1555,16174932161),(1564,328789163828871173),(1566,382836208453361669),(1570,508966136890007593),(1577,508967236401635369),(1581,1049465172316979241),(1585,328798509677707281),(1591,1085494519158989001),(1594,17614137148688570892724093505833017390),(1597,15101255827),(1604,648564530729000969),(1612,454896551404675113),(1615,53332018757692),(1618,67707741933633083905573009),(1626,84024698282161779601981458),(1637,132506655138011),(1640,103913848479794),(1642,8781650096413811916950),(1646,14905446628855638204448),(1652,262470492037476332790507159556),(1653,144296838723723621971026709772674552471558),(1654,140750441906352),(1655,9445602264933259935889),(1658,9003056068993060733037),(1670,486445391383535689),(1682,132506655170695),(1685,463901001410486280),(1686,463904850171043881),(1695,55531444805705),(1697,2150098845719447346883892655210500),(1698,454917444138770437),(1704,50583239622676),(1708,5704744980),(1711,15101255878),(1712,7248240693),(1718,14430126278),(1726,35737819324452),(1728,4362469393),(1730,53332018831392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080943 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3dc5cd83c30029 0x14741f6812f02de 0x1594248802b00eb 0x15340a5855f0b3e) (w 0x222c2798b890016 0x4006883f00d6 0x592005cb89000e 0x2e24005802b8a36)) (q (w 0x15dc28d807a80d7 0x3b43ef407b912e 0x3545e187bf00ff 0x1ec2bb851b01ee) (w 0x3403588291712 0x3441f80010016 0x2072005cb89000e 0x2c5c480471006))) (q (q (w 0xd1c0df86ea801b 0x1b40388adf06e2 0x9bc695801f0a96 0x21f44238b890e06) (w 0x34023800b10ee 0x2e2443d834b0002 0x1a0a035c0470016 0x181432d841319ea)) (q (w 0x1b630685c70c06 0x66c0e9816b0215 0x2394492892b00da 0x11c36285c70c1a) (w 0x31c03c83bc80db 0xc6c24f80dd0042 0xde455a85290ebe 0x2adc66e8aa70b3e)))) (q (q (q (w 0x15340a5849d01de 0x21f442380350286 0x2e24137804710ee 0x17a4000800d0016) (w 0x11c5c4834b00d6 0x1b443c40358016 0x21ec31e80e70186 0x5ec57e885b1ab2)) (q (w 0x11436881670ab2 0x9bc43e88471712 0xd400680571066 0x2bbc00080470016) (w 0x20c40d400b8016 0x12c002400d8016 0x29dc35d82f706b6 0x20c42c5800581e6))) (q (q (w 0x36005881b001a 0x1cf41a18067006d 0x85c41886b90d82 0x146c0b280f3000a) (w 0x206c006857710ea 0x1dda002c00b0002 0x443a836d09ca 0xe2006c00b10d6)) (q (w 0x2e6c0e280150972 0xfb409780f70cce 0x21d401e886f00ea 0x4dc00340358a3a) (w 0x2c002800d1062 0x3143fb888c806f 0x21c401b855315c2 0x7414e8b951086))))) (q (q (q (q (w 0xd442c849f047a 0x3441880070b16 0x21d400286cb10d6 0x1a200ec0010016) (w 0x146c01e886f0172 0x2c00e8577059e 0xd600286cb0002 0x3dc06a807f061d)) (q (w 0x21d4076801310de 0x1c418851b0aee 0x2c0028035003a 0x153c1f040058002) (w 0x13ec00d86a309be 0x3643c6856709fa 0x154c4a6401390e2 0x21d43d88a67094a))) (q (q (w 0x29dc35d800110d6 0x6e005836901d6 0x6c6528cd102a9 0x54453b829b055e) (w 0x3ac006883105ee 0x2c40d800506d2 0x296c5578824801b 0x24ec5ce81d31562)) (q (w 0x6e14e8b9511de 0x190c00ec6d519d1 0x1cb43738023018a 0x154c056800f0dbe) (w 0x21d442188710666 0x3414e8abf10d6 0x1400588690002 0x21c400b8803001b)))) (q (q (q (w 0x20c443588691086 0x21d4002800d000e 0x13c024400d8016 0x3ac0a083db1806) (w 0x5e05d8c12801f 0xefc49c8c210e1a 0x1dc4578875d073a 0x314c3418451092a)) (q (w 0x1b2429189990cb6 0x308400b8be2806b 0x22ac2a383e4802f 0x1b2460989a90d56) (w 0x1dec08d4037864e 0x4ac38589870dce 0x2e6400b8037018a 0x54176844b0336))) (q (q (w 0xc9c4af8035116e 0x1b2439e834317fe 0x5c0b88c38802f 0x10ac05f8428802f) (w 0x130c3068a010102 0x25c00b88591196 0x3c09e814102ae 0x2bf43d8857f01d6)) (q (w 0x1cf40a2886d0686 0x210c438895f17fe 0x14434800d0b1e 0x2c40d800110ea) (w 0x20c43808226801f 0x2c006881b001e 0x209c2928196801f 0x10cc001877f0776)))))) (q (q (q (q (q (w 0x1cf46be8043068a 0x743734003864e 0x12541998137018a 0x3c448d853d1196) (w 0x1a14341849108a2 0xd7c61281710cb6 0xc41887010036 0x3c14e8abf172a)) (q (w 0x342c7884310e2 0x2c43a800510d2 0xd6c67740038002 0x21641df840e801f) (w 0x1d6c50086430cfe 0x1fdc38380d91ac2 0x7443e18b5902b2 0x24ec0618023039a))) (q (q (w 0x33b418b8a8b1092 0x3c40d829d157e 0x14434884310e2 0x299c133825d04ae) (w 0xc13788310e02 0x34005800110ea 0x13f200bc8030007 0x311423b86eb058a)) (q (w 0x258432286a30daa 0x360200dc26f0656 0xc003883104de 0x76005800110ea) (w 0xb5406d87bb03ad 0xd60a1856c8047 0x105446f83d310b1 0x13744c386e50a7a)))) (q (q (q (w 0xd427e84fb0d46 0x1d043bf8023065a 0x1b242c788710866 0x14434857f04de) (w 0x34000884310ea 0xd1c1a2801d0f62 0x206c00180071062 0x1dc200ec00b002e)) (q (w 0x11dc3758023089e 0x191400d86d5188a 0x21c400e832b12c2 0x206c13786c90b1e) (w 0xc0038831002e 0x21d40028869001a 0x10f4000800b1086 0x21d4003883104de))) (q (q (w 0xe00180010016 0x5c406880211319 0x21746378882800b 0x23400881148017) (w 0x138c1d3801501aa 0x35b42738b250d82 0x53c0a0802f012e 0x10043c087a9013a)) (q (w 0x1af43b9400d81da 0x206428e80191162 0x1e52006c6c5001a 0x170c13a83510656) (w 0x208c049800d1042 0x13cc0b083430006 0x18ec497400d8b16 0x1b4c12286e31042))))) (q (q (q (q (w 0x199459b8b191316 0xd0c00180ed001a 0x162c2a58adf06da 0xb6a006cb891006) (w 0x7845c4800d1006 0x1c40a400d9712 0x5e00388368023 0x2f3c2f640198116)) (q (w 0x6e00186ff0be6 0x1ce200ec0f30599 0x2e2400880238036 0x21da017c54b001a) (w 0x20d437f80470122 0x36001800d005e 0x327c5ca845502f1 0xc9c14e80af04f2))) (q (q (w 0xd62f58bbe805f 0x152c64f8a750dd5 0xf8c6a2830c806f 0x2cc454f85c314c2) (w 0xfc0e74039834a 0x5640eb8029187a 0x1640148b95104a 0x2b645fc8c3d053a)) (q (w 0x14c404f403d8a96 0x1e4c27a87110e66 0x2ac435286d70f1e 0x327c01b86eb130e) (w 0x152c56c8d510dce 0x12cc5b7403f8d96 0x17425340438a96 0x4a4383822b1b0a)))) (q (q (q (w 0x1de43c98043018e 0x5fc39487310e66 0x2fe452d81d303ae 0xfc183854b15b2) (w 0x8455884f0807f 0x174404f87f68043 0x327c37586a50dae 0x1b2c2a58ad90dce)) (q (w 0x152c2dc8b6e8087 0x230c2e88ab4808b 0x264c2cf84750492 0x296c0e980450252) (w 0x2fe401f87d90086 0x152c010803d15b2 0x1d4c063870a807b 0x8640e981a3069a))) (q (q (w 0x845fc8d510dd6 0xcd40fa81f70a96 0xc33b84f3007a 0x45c0ca800d0002) (w 0xf60018677032a 0x2c6432d828b1109 0xfe36986a10df6 0x1b9c372855502f1)) (q (w 0x162c01f89cc8087 0x41a1803d06da 0x21dc196800d0d96 0x242006c047007a) (w 0x3441a40458dfe 0xf40238877008a 0xd04373400d8006 0x12ec196803d86f6))))))) (q (q (q (q (q (q (w 0x1bdc36986d9002a 0x1260ff86fd0aee 0x12e1a18003001a 0x12ec36986d10079) (w 0xd0c2bf812513e2 0x3400186fd008e 0x11c025881d06da 0x1e3c3a881fa807b)) (q (w 0x112c33b86e50c96 0x1f9c01980e08097 0x1abc41088150ee6 0x5ac10b86510d6e) (w 0xc1c09c823b03a6 0x1ae40b0804b062e 0x1bdc36c80150da6 0x1bf42bb8a7903fe))) (q (q (w 0xc33b80610686 0x4006803d008e 0x208c10f88388067 0x4e411d894914a6) (w 0x15643738317060e 0x196c0b080010066 0x1be433286f70da6 0x1841a186fd0aee)) (q (w 0xf402380030cee 0x1240014033801a 0x192413e8034807b 0x74c02086a9003e) (w 0x6943b385ef1662 0x196c33285d91a56 0xf443e857f184a 0x2fe400186fd0686)))) (q (q (q (w 0x2ca00fc0010d96 0x31ec28d88370576 0x5437c8665026a 0x1bf42bb86f70db2) (w 0x11c33b806103fe 0xa3407440358006 0x2cc42ac88390dce 0x196c3698a790002)) (q (w 0x15dc37b86f90cca 0x1bf4023867700c2 0x7c01ac0350006 0xd0c00680470066) (w 0x1bf42bb8a78803f 0x7c107873e8067 0x5ea01ec003001a 0x17640d281d30432))) (q (q (w 0xf416d857f1192 0x7c107803300ae 0xd0c00680470dfa 0x10f4006c0030002) (w 0xe6c44785f0803f 0x13b427886a30d4e 0x74c0eb8b9f056e 0x1402c81a11292)) (q (w 0x1ce4363854b0052 0x20ac02381610002 0x21cc31d846c800b 0x401286e30c16) (w 0x2c2c39c854b0006 0x2c6459c86af0da6 0x20d400288390cca 0x42002c01f0006))))) (q (q (q (q (w 0x2442a58b890036 0x7c00180050dfe 0x36466a40058b16 0x1a6416b865b07a2) (w 0x209200dc1a50366 0x2fe43e180590052 0x20e2012c54b15b2 0x5ac07e4029800e)) (q (w 0x24bc41b89510eda 0x20bc37386e30c76 0x2cdc35786bb0da6 0xa4332862f1632) (w 0x8415280d9004a 0x6c039854b15b2 0x416780030cee 0x34002801f0d96))) (q (q (w 0x34b40128072800b 0x11441a401b987a 0x162c580048067 0xf61af83691029) (w 0x106002800d087a 0x1264398d250219 0x2dcc27585d1111d 0x277406386a50716)) (q (w 0x1a6416c81d30322 0x152c3658d2b034a 0x13e1af88388097 0x32d416c85070e41) (w 0x13c427580b70d56 0x12459b800712a2 0x11c001804b009e 0x152c01082cf17f2)))) (q (q (q (w 0x36400086cb001a 0x2b6401082a50b16 0xc33b854b0036 0x1b2c0008005001a) (w 0x7c019801f0082 0x77c43b40058006 0xc33b800500c2 0xdd2002c047001a)) (q (w 0x6e002800d0652 0x5b42a583310ed1 0xcc03040218002 0x10602380030cee) (w 0x10401080d30021 0x11c001867700c2 0x86002820f0036 0x1b8a020c29d1729))) (q (q (w 0xa2025c6e70436 0x15e0018ae51632 0xc33b80610b16 0x1b4c16c81a50e92) (w 0x152c020804b0d4a 0x6c002820f001a 0x843658001008e 0x19dc00d80610066)) (q (w 0x1da002c0470006 0x4200dc5771776 0x860308b890056 0x140238677003e) (w 0x4244ad40418006 0x303428d85110036 0xc441786fd1152 0x169c00185770cca)))))) (q (q (q (q (q (w 0xb3c02488370037 0x1b2c1778035009e 0x18400680410002 0x1bf40238677003e) (w 0x14a018c003000a 0xc41aa8b8d06ba 0xd402786651996 0x10416786cb05de)) (q (w 0x1437e801f00c2 0xc33b8001008e 0x2dcc0bc4005801a 0xf54205400d8716) (w 0x2e7422c818903a2 0x98c4088adf045e 0x7e193874b180a 0x10c02686a10409))) (q (q (w 0x98c12c801f0e82 0x7e1938239180a 0x1882013c555004d 0x36142cf84a70926) (w 0x1de43c7803706e6 0x2b7c3a287110e8e 0x784018cc010a96 0x9b412c82631712)) (q (w 0x1400186770002 0xde2e5804702c2 0x2e2402380190021 0xdc01e80370b96) (w 0x1de40a584a68033 0x2b7c3ec8245165a 0x5842a580378062 0x98c12c826d008e)))) (q (q (q (w 0x10627482be807b 0xc9c4a78173134e 0xda400e404b9106 0x401e881f0096) (w 0x6400280030cee 0x442a580228033 0x6401980119712 0x2bc40140198006)) (q (w 0x9b412c82630062 0x6403082db10ee 0x19dc000804702c2 0x1fda00cc0050006) (w 0x1640128237005e 0x152c5768ad9187a 0x9b412c8036803b 0x8e2a58aed15b2))) (q (q (w 0x1a9435582a30019 0x1fdc56a8054801b 0x6940d4800d05b2 0x1b2c2a58aed15b2) (w 0x351439d8962804b 0x943ec85c30072 0x7a401481a50352 0x19dc2a58ad9003a)) (q (w 0x1b2c5fc80050006 0xfa012c0470002 0xd141b780430b16 0xa641a82630686) (w 0x11ec15185430019 0xa40d9869905b2 0x6a40d2888717f2 0x1d3a014c83504c6))))) (q (q (q (q (w 0x1f6454f80391a7e 0x6a441a82930052 0x221443b8045034a 0x19dc0238025110e) (w 0x1b2c5fc80050006 0x18a00cc0010032 0x16042ca80150922 0xf400840258aca)) (q (w 0x1400186770002 0x18ec5b680568023 0x1241e7892f004a 0x17a412b860b0a66) (w 0xb3c2a580190cca 0x4400e802300c2 0xc33b8001000a 0x8dc13b4025808e))) (q (q (w 0x7343558a7b05b2 0x22244b18c9f1602 0x52014c54b0762 0x4bc5cd83a3096e) (w 0x2c2c1f6851d0d7a 0x199441786110b52 0x9400b8029000e 0x2b64576802300c2)) (q (w 0x152c00886cb003a 0x1400186770002 0x350a008c0470032 0x102c0e8805f173a) (w 0x26a200bc0c90efa 0xc9c11c8017004e 0x2f54493800b07a2 0x221c42585cb0c16)))) (q (q (q (w 0x19dc039826304b2 0x10440b400b8bd2 0x5e1938173134e 0x34fc63a81d1027d) (w 0x1f6412c83b11112 0x217404a8b0a803b 0x2c4418559003a 0x1cc443884b000a)) (q (w 0x642f480030cee 0x4023801110ee 0x1b642c08b188017 0x124497864d002a) (w 0x303a011c6650a66 0x7442e8611098a 0x2e2401188830ab2 0x11413687b50016))) (q (q (w 0x212c443887700e6 0x19dc00080470022 0xc00c85e9000a 0x343462d8b288017) (w 0x14a008c5cb0802 0x80437e86651996 0x763e487a88033 0x2b8419686d30085)) (q (w 0x19dc1b486f70ab2 0x742bb826304b2 0xc00286fd04da 0x72011c0010016) (w 0x9b400180170056 0x8c00580050002 0x146c01d87b8802f 0x400186fd0f92)))))))) (q (q (q (q (q (q (w 0x5c002826d0aee 0x1d8a00ec0010016 0xfcc00a84bb0ab2 0x1adc4ae824b0c12) (w 0x332c60680190df2 0x1bf412b801d0cca 0x2c2bb80050006 0x21a00bc017059e)) (q (w 0x4443c801f05e6 0x107c43e82570cee 0x2042358102803b 0x7442d81630b2e) (w 0x1bf4023825702ba 0x413680e7098e 0x5c2ec8003000a 0x33ac48b401d8016))) (q (q (w 0x14f41ee83d5001a 0x15fc0d285bb0ece 0x1bf412b86770022 0x211c43e826304b2) (w 0x9b407384c7008e 0x17640008003000a 0x5c005801d05b6 0x3419f885a801b)) (q (w 0x9b4073804702ba 0x2c00180050002 0x18ec0bd400d802e 0x95c00686650d2a) (w 0x131c023836d0dfa 0x4136801701ce 0x36001800b000a 0x11c00186770042)))) (q (q (q (w 0xd0c01a40118016 0x3403086fd05de 0x2c02380030cee 0xd200bc6cb0002) (w 0x2c0068017009e 0x6457240118022 0x15dc33286f906b6 0x15dc22240178dfa)) (q (w 0x2c023867700c2 0x205200cc00d0006 0x5c41b80190036 0x1412b80a10c16) (w 0xc33b800d00c2 0x16008800b008e 0xc8c3d8400b805a 0x1b4c2728bc30dce))) (q (q (w 0x437e836d13e2 0x206c00280030016 0xf446af400d800a 0x2c37e857f0ece) (w 0x46000800d0006 0x21a41ec833f10b1 0x142bf87670022 0x4001800b0dfa)) (q (w 0x22a45da4011801a 0x6637e857f0cca 0xdd40ba829f03ad 0x6e1368c6300ca) (w 0x18e414181c30ac1 0xcfc42c801b0f62 0x30941a1884310e2 0x644348aaf0dfa))))) (q (q (q (q (w 0x23241a1804910da 0x332c2bf8c251362 0xb3c008886f0cca 0x1bf40008005001a) (w 0x6aa005c0030016 0x2c41880030dfe 0x185c2ef400d800a 0x83442c816b045a)) (q (w 0xabc4fd82b901f6 0x66c14d86bb0d6a 0x286453b8c1f10da 0x1b1c37f8013023a) (w 0x1c17b835b0002 0xc0058831062e 0x15943564011800a 0x1bfc17b808f0022))) (q (q (w 0x21ac001800b1062 0x14006886910de 0x1bfc0048006801b 0x2c41880010d8e) (w 0x47a004c003000a 0xd0c4368149184e 0x21c40038d2d0426 0x2c41880030dfe)) (q (w 0x4600081a5000a 0x24434815b10b2 0x1bfc437800d1036 0x400588310006) (w 0x1bc001400d800a 0x162c002800b1062 0x1444364013801a 0x5418b87d71932)))) (q (q (q (w 0x2e3437f8c2719da 0xd7c37a86d9000e 0x400588310dfe 0x4c001800d0cca) (w 0x66002881b000a 0x1c0078c891349 0x1aec42c89950336 0x21b430885650d6e)) (q (w 0xa1c597862f0dea 0x4c434801906b6 0x1bfc0068665171a 0x1400588310006) (w 0xf640c2400d8002 0x34b4434801110b2 0xc37f80070012 0x2c00680011062))) (q (q (w 0x14437881b000a 0xa341ec805a8013 0x38c406839710d2 0x1bfc48482f7011e) (w 0x20c41ad886f0b1e 0x5425d80cf0802 0xd6c1d4840103fe 0x1bfc33b800900fa)) (q (w 0x2c00688310006 0x255464c4009800a 0x20c4484800706be 0x21b42c786ff1036) (w 0xa9c5c6801700a2 0x20c400680030012 0x600080050016 0x70c4ca81bd12b9)))))) (q (w 0x542b286b70d76 0xd6c0ff862f0dea 0x332c00b88690002 0x340048665171a) (w 0x2c41880030dfe 0xa 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h60 h62 h64 h76 h79 h81 h106 h123 h126 h127 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2080943 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4037,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1060 85),Z1818,(R Z2641 u123 123)⟩,⟨⟨(R u76 Z185 76),Z4129,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1217,(R u101 Z1985 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z558,(R u76 Z1437 76),(R (R Z2195 u44 44) u171 171),(R u127 Z3300 127)⟩,⟨Z920,Z1641,(R u127 Z2420 127),Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4057,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1105 85),Z1865,(R Z2695 u124 124)⟩,⟨(R Z349 u69 69),(R u57 Z1245 57),Z2029,(R u57 Z2923 57)⟩,⟨(R u76 Z617 76),(R u62 (R u14 Z1510 14) 62),(R (R Z2270 u106 106) u124 124),Z3424⟩,⟨Z943,(R u37 (R u1 Z1678 1) 37),Z2464,Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4080,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1154 u151 151),(R u101 Z1895 101),Z2766⟩,⟨Z455,Z1331,Z2054,(R u121 Z2944 121)⟩,⟨(R u79 Z775 79),(R (R Z1552 u78 78) u126 126),(R u62 Z2332 62),Z3521⟩,⟨Z982,Z1750,Z2488,Z3981⟩⟩,⟨⟨⟨Z153,Z4107,Z153,Z153⟩,Z1192,(R u101 Z1935 101),(R Z2830 u63 63)⟩,⟨(R (R Z534 u12 12) u15 15),Z1381,(R u121 Z2102 121),(R u62 Z3178 62)⟩,⟨Z823,(R u79 Z1591 79),(R (R (R Z2380 u78 78) u106 106) u126 126),Z3641⟩,⟨Z1022,Z1785,Z2590,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4041,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1068 85),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2646 u123 123)⟩,⟨⟨(R Z270 u5 5),Z4136,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1221,(R u101 Z1996 101),Z2887⟩,⟨(R u76 Z597 76),(R u21 Z1452 21),Z2203,Z3318⟩,⟨Z924,Z1648,(R u79 Z2426 79),Z3769⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4061,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),Z1869,Z2700⟩,⟨Z385,(R u121 Z1265 121),Z2042,(R u57 Z2927 57)⟩,⟨(R u14 Z683 14),(R u14 Z1514 14),(R u37 Z2287 37),Z3488⟩,⟨Z954,(R u101 (R u65 Z1704 65) 101),Z2472,Z3902⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4084,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1159 85),(R u101 (R Z1904 u69 69) 101),(R u62 Z2771 62)⟩,⟨Z469,Z1338,Z2058,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u14 Z792 14),(R Z1575 u63 63),Z2340,Z3545⟩,⟨(R Z988 u81 81),(R Z1759 u106 106),(R Z2537 u81 81),Z3989⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4114 u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1197,(R u101 Z1939 101),Z2839⟩,⟨(R u79 (R u76 Z543 76) 79),(R Z1391 u123 123),Z2135,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u127 (R u79 Z1598 79) 127),Z2387,Z3647⟩,⟨Z1036,Z1796,Z2594,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4045,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),Z1845,Z2679⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4144,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1225,Z2011,Z2907⟩,⟨(R u76 Z606 76),(R u85 Z1478 85),(R Z2219 u123 123),Z3323⟩,⟨Z928,Z1654,Z2439,Z3816⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4068 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1128,(R u37 Z1880 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z404,(R u121 Z1277 121),Z2046,(R u121 Z2932 121)⟩,⟨(R u14 Z690 14),(R u62 Z1518 62),(R u101 Z2304 101),Z3495⟩,⟨Z967,Z1726,Z2478,(R Z3907 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4092,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1169 85),(R u37 Z1908 37),Z2795⟩,⟨Z479,Z1353,Z2062,(R u57 Z3015 57)⟩,⟨(R u79 (R u76 Z809 76) 79),(R (R Z1579 u15 15) u63 63),(R u14 Z2344 14),Z3606⟩,⟨Z1001,Z1765,Z2560,Z3997⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4118 u106 106),(R u76 Z176 76),(R u76 Z176 76)⟩,Z1201,Z1958,(R u127 Z2850 127)⟩,⟨(R u76 Z547 76),Z1422,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u127 Z3257 127)⟩,⟨Z897,Z1609,Z2409,Z3665⟩,⟨Z1040,Z1801,(R (R Z2618 u52 52) u179 179),Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4053,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1083 21),Z1852,Z2686⟩,⟨⟨Z333,Z4154,Z333,Z333⟩,Z1231,Z2022,Z2911⟩,⟨(R u76 Z613 76),Z1501,Z2254,Z3328⟩,⟨(R Z934 u81 81),Z1658,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4072,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1133 21),(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨(R u1 Z414 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2050,(R u121 Z2940 121)⟩,⟨(R u79 Z771 79),Z1537,(R u101 Z2317 101),Z3505⟩,⟨Z971,Z1732,Z2484,Z3911⟩⟩,⟨⟨⟨Z139,(R Z4103 u106 106),Z139,Z139⟩,Z1187,(R u37 Z1913 37),(R Z2804 u126 126)⟩,⟨Z512,(R (R Z1363 u28 28) u155 155),(R u57 Z2070 57),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u79 Z813 79),(R u79 Z1585 79),(R u62 (R u14 Z2348 14) 62),Z3613⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1773,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4005⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4125,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1213,(R u37 Z1969 37),Z2862⟩,⟨Z554,(R u76 Z1428 76),(R (R Z2191 u44 44) u171 171),(R u127 (R Z3262 u123 123) 127)⟩,⟨Z903,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2415 79),Z3694⟩,⟨(R u21 Z1049 21),Z1812,Z2627,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4038,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1062 85),Z1819,(R Z2642 u123 123)⟩,⟨⟨(R u76 Z187 76),Z4133,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1218,(R u101 Z1986 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u76 Z592 76),(R Z1442 u124 124),Z2198,Z3310⟩,⟨Z921,Z1643,(R u79 Z2421 79),Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4058,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1106 85),Z1866,(R Z2697 u124 124)⟩,⟨Z353,(R u57 Z1248 57),Z2030,(R u57 Z2924 57)⟩,⟨Z618,Z1511,Z2276,Z3427⟩,⟨Z944,(R u101 (R u65 Z1692 65) 101),Z2466,Z3898⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4081 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),(R u101 Z1896 101),(R u62 Z2767 62)⟩,⟨Z459,Z1335,Z2055,(R (R u121 Z2945 121) u123 123)⟩,⟨(R u79 Z776 79),Z1553,(R u62 Z2335 62),Z3522⟩,⟨(R Z983 u81 81),Z1751,(R u57 Z2490 57),Z3983⟩⟩,⟨⟨⟨Z157,Z4108,Z157,Z157⟩,Z1193,(R u101 Z1936 101),(R Z2832 u63 63)⟩,⟨(R u79 (R u76 Z539 76) 79),Z1384,(R u121 Z2106 121),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u127 Z1592 127),(R (R (R Z2381 u78 78) u106 106) u126 126),Z3642⟩,⟨Z1027,Z1787,Z2591,Z4019⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4042,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1073 85),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2674⟩,⟨⟨Z285,Z4137,Z285,Z285⟩,Z1222,(R u101 Z1997 101),Z2890⟩,⟨(R u76 Z602 76),(R u21 Z1461 21),Z2211,Z3319⟩,⟨Z925,Z1650,(R u127 (R u79 Z2427 79) 127),Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4065,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1110 85),Z1870,(R u37 (R u21 Z2710 21) 37)⟩,⟨Z400,(R u121 Z1268 121),Z2043,(R u57 Z2928 57)⟩,⟨(R u14 Z684 14),(R u62 Z1515 62),(R u37 Z2290 37),Z3489⟩,⟨Z956,Z1712,Z2475,Z3903⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4085,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),Z1905,Z2776⟩,⟨(R u14 Z476 14),Z1339,Z2059,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u14 Z793 14),(R (R Z1576 u15 15) u63 63),(R u62 Z2341 62),Z3546⟩,⟨Z989,(R Z1760 u106 106),Z2541,Z3990⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4115 u106 106),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1198,(R u101 Z1940 101),(R u127 Z2840 127)⟩,⟨(R u79 (R u76 Z544 76) 79),(R Z1392 u123 123),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z883,(R u127 (R u79 Z1599 79) 127),(R Z2403 u63 63),Z3651⟩,⟨Z1037,Z1797,Z2606,(R Z4023 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4046,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),Z1846,Z2680⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4148,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1226,Z2016,Z2908⟩,⟨(R u76 Z609 76),(R u85 Z1481 85),(R Z2220 u123 123),Z3325⟩,⟨Z929,Z1655,Z2444,Z3817⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4069,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R u37 Z1885 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z405,(R u121 Z1280 121),Z2047,(R u121 Z2933 121)⟩,⟨(R (R u14 Z695 14) u142 142),(R u62 (R u14 Z1519 14) 62),(R u101 Z2307 101),Z3496⟩,⟨Z968,Z1727,Z2480,Z3908⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4094,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1170 85),(R u37 Z1910 37),Z2798⟩,⟨(R u76 Z488 76),Z1355,Z2063,Z3105⟩,⟨(R u79 (R u76 Z810 76) 79),Z1580,(R u62 (R u14 Z2345 14) 62),Z3608⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1770,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3999⟩⟩,⟨⟨⟨Z177,(R Z4119 u106 106),Z177,Z177⟩,Z1202,(R u37 Z1959 37),(R u127 Z2852 127)⟩,⟨(R u76 Z548 76),(R u76 Z1423 76),Z2170,(R u127 (R Z3258 u123 123) 127)⟩,⟨Z898,Z1620,(R u127 Z2411 127),Z3668⟩,⟨Z1041,Z1808,(R (R Z2619 u52 52) u179 179),Z4027⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4054 u106 106),Z35,Z35⟩,(R u21 Z1085 21),Z1853,Z2689⟩,⟨⟨(R u79 Z334 79),Z4155,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1235,Z2023,(R u57 Z2919 57)⟩,⟨(R u76 Z614 76),(R u14 Z1503 14),(R u76 Z2256 76),Z3351⟩,⟨Z936,(R u37 (R u1 Z1666 1) 37),(R (R Z2459 u64 64) u176 176),Z3825⟩⟩,⟨⟨⟨Z87,Z4073,Z87,Z87⟩,(R u21 Z1140 21),(R u101 Z1891 101),Z2753⟩,⟨(R u1 Z420 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2051,(R u121 Z2941 121)⟩,⟨(R u79 Z772 79),(R (R Z1549 u78 78) u126 126),(R u101 Z2322 101),Z3506⟩,⟨Z972,Z1734,Z2485,Z3912⟩⟩,⟨⟨⟨Z141,Z4104,Z141,Z141⟩,Z1188,(R u101 Z1932 101),Z2806⟩,⟨Z528,(R (R Z1364 u28 28) u155 155),(R u57 Z2074 57),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u76 Z820 76),(R u127 Z1586 127),(R u62 (R u14 Z2349 14) 62),Z3632⟩,⟨Z1016,Z1774,Z2583,Z4006⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4126,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1214,(R u37 Z1970 37),Z2863⟩,⟨(R u79 Z555 79),Z1431,(R (R Z2192 u44 44) u171 171),(R u127 (R Z3263 u123 123) 127)⟩,⟨Z904,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u127 Z2416 127),Z3752⟩,⟨(R u21 Z1050 21),Z1813,Z2630,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4039 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1064 85),Z1822,(R Z2644 u123 123)⟩,⟨⟨Z190,Z4134,Z190,Z190⟩,Z1219,(R u101 Z1987 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u76 Z595 76),Z1447,Z2200,(R (R Z3316 u124 124) u126 126)⟩,⟨Z922,Z1646,(R u127 (R u79 Z2424 79) 127),Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4059,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1107 85),Z1867,(R Z2698 u124 124)⟩,⟨Z370,(R u57 Z1251 57),Z2031,(R u57 Z2925 57)⟩,⟨(R (R Z669 u69 69) u78 78),(R u14 Z1512 14),(R u37 Z2278 37),Z3428⟩,⟨Z945,(R u101 (R u65 Z1698 65) 101),Z2467,Z3900⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4082 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),(R u101 Z1898 101),(R u62 Z2768 62)⟩,⟨(R u14 Z465 14),Z1336,Z2056,(R u121 Z2981 121)⟩,⟨Z777,Z1554,(R u14 Z2336 14),Z3524⟩,⟨(R Z984 u81 81),Z1754,Z2511,Z3985⟩⟩,⟨⟨⟨Z160,Z4109,Z160,Z160⟩,Z1194,(R u101 Z1937 101),(R u127 Z2837 127)⟩,⟨(R u76 Z541 76),(R Z1389 u123 123),(R u121 Z2109 121),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u127 (R u79 Z1595 79) 127),Z2382,Z3644⟩,⟨Z1028,Z1788,Z2592,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4043,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2676⟩,⟨⟨Z286,Z4142,Z286,Z286⟩,Z1223,(R u101 Z1998 101),Z2903⟩,⟨(R u76 Z603 76),(R u21 Z1462 21),Z2214,Z3321⟩,⟨Z926,Z1652,(R u127 (R u79 Z2428 79) 127),Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4066,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z401,(R u121 Z1271 121),Z2044,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u14 Z687 14),(R u62 (R u14 Z1516 14) 62),(R u37 Z2291 37),Z3491⟩,⟨Z959,Z1723,Z2476,Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),(R u37 Z1906 37),Z2791⟩,⟨(R u14 Z477 14),Z1340,Z2060,(R u57 Z3013 57)⟩,⟨Z797,(R (R Z1577 u15 15) u63 63),(R u14 Z2342 14),Z3559⟩,⟨Z990,(R Z1762 u106 106),Z2547,Z3993⟩⟩,⟨⟨⟨Z174,(R Z4116 u106 106),Z174,Z174⟩,Z1199,(R u101 Z1941 101),(R u127 Z2841 127)⟩,⟨(R u79 (R u76 Z545 76) 79),(R Z1393 u123 123),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u127 Z3245 127)⟩,⟨Z894,Z1606,(R (R Z2406 u15 15) u63 63),Z3661⟩,⟨Z1038,Z1799,(R (R Z2615 u52 52) u179 179),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4050,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),Z1847,Z2683⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4149,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1227,Z2017,Z2909⟩,⟨(R u76 Z611 76),(R u85 Z1487 85),(R Z2221 u123 123),Z3326⟩,⟨(R Z930 u81 81),Z1656,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3818⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4070,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z406,Z1288,Z2048,(R u121 Z2934 121)⟩,⟨(R (R u14 Z697 14) u142 142),(R u62 (R u14 Z1520 14) 62),(R u101 Z2310 101),Z3500⟩,⟨Z969,Z1728,Z2482,Z3909⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4095,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1171 85),(R u37 Z1911 37),(R Z2801 u126 126)⟩,⟨(R u76 Z499 76),Z1358,Z2064,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u79 Z811 79),(R u127 Z1583 127),(R u62 Z2346 62),Z3610⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1771,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4001⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4120 u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1205,(R u37 Z1960 37),Z2855⟩,⟨(R u79 Z550 79),Z1425,Z2183,(R u127 (R Z3259 u123 123) 127)⟩,⟨Z899,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2413,Z3670⟩,⟨(R u21 Z1044 21),Z1809,(R Z2620 u179 179),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4055,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1103 85),Z1854,Z2692⟩,⟨(R u79 Z335 79),(R u57 Z1239 57),Z2025,(R u57 Z2921 57)⟩,⟨(R u76 Z615 76),(R u62 Z1504 62),(R u76 Z2258 76),Z3352⟩,⟨Z941,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3854⟩⟩,⟨⟨⟨Z88,Z4074,Z88,Z88⟩,(R u21 Z1142 21),(R u101 Z1892 101),(R u62 Z2764 62)⟩,⟨(R u65 Z434 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2052,(R u121 Z2942 121)⟩,⟨(R u79 Z773 79),(R (R Z1550 u78 78) u126 126),Z2329,Z3517⟩,⟨Z980,Z1735,Z2486,Z3913⟩⟩,⟨⟨⟨Z147,Z4105,Z147,Z147⟩,Z1189,(R u101 Z1933 101),Z2812⟩,⟨Z532,(R (R Z1365 u28 28) u155 155),(R u57 Z2076 57),(R u121 Z3150 121)⟩,⟨(R u76 Z821 76),(R u127 Z1588 127),(R (R Z2376 u106 106) u126 126),Z3635⟩,⟨Z1020,Z1775,Z2588,Z4009⟩⟩,⟨⟨⟨Z183,Z4127,Z183,Z183⟩,Z1215,(R u37 Z1972 37),Z2869⟩,⟨(R u79 Z556 79),(R u76 Z1432 76),(R (R Z2193 u44 44) u171 171),(R u127 Z3298 127)⟩,⟨Z906,Z1635,(R u79 Z2417 79),Z3754⟩,⟨(R u21 Z1057 21),Z1814,Z2632,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4040,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1066 85),Z1831,(R Z2645 u123 123)⟩,⟨⟨Z247,Z4135,Z247,Z247⟩,Z1220,(R u101 Z1995 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u76 Z596 76),(R u21 Z1449 21),Z2201,Z3317⟩,⟨Z923,Z1647,(R u127 Z2425 127),Z3767⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4060,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1108 85),Z1868,(R Z2699 u124 124)⟩,⟨(R Z377 u136 136),Z1256,Z2034,(R u57 Z2926 57)⟩,⟨(R u14 Z677 14),(R u62 Z1513 62),(R u37 Z2284 37),Z3430⟩,⟨Z946,(R u101 (R u65 Z1703 65) 101),Z2468,Z3901⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4083,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1158 85),(R u101 Z1901 101),(R u62 Z2770 62)⟩,⟨(R u14 Z466 14),Z1337,Z2057,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u14 Z791 14),Z1558,(R u62 (R u14 Z2339 14) 62),Z3525⟩,⟨(R Z985 u81 81),Z1757,(R u121 Z2516 121),Z3987⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4110,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1195,(R u101 Z1938 101),Z2838⟩,⟨(R u76 Z542 76),(R Z1390 u123 123),Z2124,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u127 Z1597 127),Z2383,Z3645⟩,⟨Z1031,Z1791,Z2593,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4044,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2677⟩,⟨⟨Z289,Z4143,Z289,Z289⟩,Z1224,(R u101 Z2000 101),Z2906⟩,⟨(R u76 Z604 76),(R u85 Z1475 85),(R Z2217 u123 123),Z3322⟩,⟨Z927,Z1653,Z2435,Z3810⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4067,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1112 85),(R u37 Z1875 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z402,(R u121 Z1274 121),Z2045,(R u121 Z2931 121)⟩,⟨(R u14 Z688 14),(R u14 Z1517 14),(R Z2299 u173 173),Z3493⟩,⟨Z962,Z1724,Z2477,Z3906⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4088,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),(R u37 Z1907 37),Z2792⟩,⟨(R u14 Z478 14),Z1341,Z2061,(R u57 Z3014 57)⟩,⟨(R u79 (R u76 Z808 76) 79),(R (R Z1578 u15 15) u63 63),(R u62 Z2343 62),Z3560⟩,⟨Z992,(R Z1763 u106 106),Z2551,(R Z3995 u106 106)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4117 u106 106),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1200,Z1957,(R u127 Z2849 127)⟩,⟨(R u76 Z546 76),Z1421,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u127 Z3247 127)⟩,⟨Z896,Z1608,(R (R Z2408 u15 15) u63 63),Z3663⟩,⟨Z1039,Z1800,(R (R Z2616 u52 52) u179 179),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4052,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1081 21),Z1849,Z2685⟩,⟨⟨(R u79 Z331 79),Z4150,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1228,Z2019,Z2910⟩,⟨(R u76 Z612 76),Z1500,(R Z2222 u123 123),Z3327⟩,⟨(R Z932 u81 81),Z1657,(R (R Z2457 u44 44) u176 176),Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4071,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1131 21),(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨(R u1 Z408 1),Z1305,Z2049,(R u121 Z2939 121)⟩,⟨(R u79 Z767 79),Z1527,(R u101 Z2311 101),Z3501⟩,⟨Z970,Z1729,Z2483,Z3910⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,(R u37 Z1912 37),(R Z2803 u126 126)⟩,⟨(R (R Z510 u78 78) u106 106),(R (R Z1362 u28 28) u155 155),(R u57 Z2067 57),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u79 Z812 79),Z1584,(R u14 Z2347 14),Z3612⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1772,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4003⟩⟩,⟨⟨⟨Z180,Z4124,Z180,Z180⟩,Z1206,(R u37 Z1961 37),Z2859⟩,⟨(R u79 Z551 79),(R u76 Z1426 76),Z2188,(R u127 (R Z3260 u123 123) 127)⟩,⟨Z901,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u127 Z2414 127),Z3689⟩,⟨(R u21 Z1046 21),Z1811,Z2626,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4056,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1104 85),Z1858,(R Z2694 u124 124)⟩,⟨(R u79 Z344 79),(R u57 Z1242 57),Z2028,(R u57 Z2922 57)⟩,⟨(R u76 Z616 76),(R u62 Z1507 62),(R u76 Z2267 76),Z3378⟩,⟨Z942,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4075,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1144 21),(R u101 Z1894 101),Z2765⟩,⟨(R u65 Z437 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2053,(R u121 Z2943 121)⟩,⟨(R u79 Z774 79),(R (R Z1551 u78 78) u126 126),Z2330,Z3519⟩,⟨Z981,Z1737,Z2487,Z3914⟩⟩,⟨⟨⟨Z151,Z4106,Z151,Z151⟩,Z1191,(R u101 Z1934 101),Z2813⟩,⟨(R (R Z533 u12 12) u15 15),(R (R Z1366 u28 28) u155 155),(R u57 Z2080 57),(R u62 Z3168 62)⟩,⟨(R u76 Z822 76),(R u127 (R u79 Z1589 79) 127),(R (R (R Z2378 u78 78) u106 106) u126 126),Z3639⟩,⟨Z1021,Z1782,Z2589,Z4017⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4128,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1216,(R u37 Z1973 37),Z2875⟩,⟨(R u79 Z557 79),(R u76 Z1434 76),(R (R Z2194 u44 44) u171 171),(R u127 Z3299 127)⟩,⟨Z908,Z1636,(R u127 (R u79 Z2418 79) 127),Z3755⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1817,Z2639,Z4036⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
