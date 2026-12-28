import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2080776 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211615) (lf 57349) (lf 57349)) (lf 99517413531813) (lf 35738289143856) (lf 123709890961617)) (node (node (lf 79791760605869319544422404) (lf 12080021539) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1433773) (lf 8486430125394151096454) (lf 893035)) (node (node (lf 3556974613) (lf 13422362691) (lf 3556974613) (lf 3556974613)) (lf 132504104607919) (lf 15906480269) (lf 679987)) (node (lf 14698373275) (lf 106115288719529) (lf 50583239802900) (lf 3162391))) (node (node (node (lf 872488965) (lf 3211631) (lf 872488965) (lf 872488965)) (lf 56627600613383) (lf 565315) (lf 59930162274341)) (node (node (lf 1155085) (lf 105564391079976) (lf 1155085) (lf 1155085)) (lf 15906250925) (lf 114912455614601) (lf 16175177901)) (node (node (lf 30238247673863) (lf 16107044931) (lf 30238247673863) (lf 30238247673863)) (lf 3959857203) (lf 16040714383) (lf 2023543)) (node (lf 414364153214566412) (lf 4228341811) (lf 1108004270018969750) (lf 3211559))) (node (node (node (lf 13221798021) (lf 92368640737296) (lf 13221798021) (lf 13221798021)) (lf 127005875298439) (lf 97926090784102505085681668) (lf 61029808136231)) (node (node (lf 1771031555610981269512) (lf 109963242962996) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 11879702695) (lf 745551) (lf 16175194287)) (node (node (lf 118209782161559) (lf 16107044948) (lf 118209782161559) (lf 118209782161559)) (lf 32988905898004) (lf 101553901283135817486237712) (lf 16376496348)) (node (lf 6509830161) (lf 4094074925) (lf 6376087579) (lf 3227955))) (node (node (node (lf 7305658333200028598407) (lf 92369177608216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128104447385737) (lf 56629748359175) (lf 132506789404901)) (node (node (lf 10134659219) (lf 125356540198966) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 5436448837) (lf 132507192107217)) (node (node (lf 88520954929301) (lf 15435915366) (lf 88520954929301) (lf 88520954929301)) (lf 531458844581576726) (lf 132506252353681) (lf 3293443)) (node (lf 123708011454609) (lf 106115691372719) (lf 123160135155916) (lf 3227975)))) (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (lf 125906229469349) (lf 35738154827808) (lf 123709823844512)) (node (node (lf 110511187370119) (lf 1597475) (lf 110511187370119) (lf 110511187370119)) (lf 1417261) (lf 40136939708425) (lf 1941739)) (node (node (lf 46732801155093) (lf 14362001475) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833321) (lf 6376005711) (lf 2007251)) (node (lf 4093861909) (lf 106115288703129) (lf 52232641372183) (lf 3293463))) (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (lf 88858040197222780681601030) (lf 1614019) (lf 59380406452260)) (node (node (lf 1215997189231337478) (lf 11274977320) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 12684992653) (lf 128107132035209) (lf 130307497500845)) (node (node (lf 47832446984199) (lf 123158724870216) (lf 47832446984199) (lf 47832446984199)) (lf 92484965266054652776169490) (lf 62127843434569) (lf 7986798679)) (node (lf 12819112087) (lf 4501284810151336230938) (lf 119311441666201) (lf 3326247))) (node (node (node (lf 4764803079) (lf 9664225296) (lf 4764803079) (lf 4764803079)) (lf 1035927981531652230) (lf 112713432342661) (lf 531485236082032678)) (node (node (lf 6493974569610265067656) (lf 125356405981236) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11745419407) (lf 12175328519692063703106) (lf 8855513644349823500462)) (node (node (lf 14429642887) (lf 14362173526) (lf 14429642887) (lf 14429642887)) (lf 9002857885867424759972) (lf 114912858284177) (lf 134156258083004)) (node (lf 53330676293657) (lf 106115557138605) (lf 14698569883) (lf 3211583))) (node (node (node (lf 40134925950983) (lf 10201096216) (lf 40134925950983) (lf 40134925950983)) (lf 8560081976655523119240) (lf 98531217785703672605851654) (lf 132506789404841)) (node (node (lf 12013723795) (lf 131953610063926) (lf 12013723795) (lf 12013723795)) (lf 62126769446957) (lf 7315497029) (lf 1085498367919587504)) (node (node (lf 119307817394325) (lf 16108052592) (lf 119307817394325) (lf 119307817394325)) (lf 105015642841239) (lf 5839167571) (lf 3178761)) (node (lf 811043) (lf 1581247) (lf 1576312652513886286) (lf 3162443)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309923) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436549) (lf 106115691389089) (lf 1859683)) (node (node (lf 110510650499205) (lf 15033172003) (lf 110510650499205) (lf 110510650499205)) (lf 7315267629) (lf 360328107062231048) (lf 62129722662989)) (node (node (lf 46732801122309) (lf 15301640259) (lf 46732801122309) (lf 46732801122309)) (lf 106114751733905) (lf 5302181903) (lf 2023603)) (node (lf 6241394709) (lf 864792845495992472) (lf 531472590289027094) (lf 3211553))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (lf 96218610196615) (lf 1613893) (lf 9003074085041039229124)) (node (node (lf 11745239183) (lf 126455112319016) (lf 11745239183) (lf 11745239183)) (lf 3288719399) (lf 8560262138234951729288) (lf 62129856897103)) (node (node (lf 10268893331) (lf 15772221512) (lf 10268893331) (lf 10268893331)) (lf 12550856883) (lf 62128917192781) (lf 2023639)) (node (lf 87971266216078) (lf 855787295844221082) (lf 119311374549144) (lf 3260715))) (node (node (node (lf 10134560903) (lf 117657408552976) (lf 10134560903) (lf 10134560903)) (lf 26940786663433) (lf 1026930679425286276) (lf 131407277777063)) (node (node (lf 7674638256168252850312) (lf 131953475846196) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452239) (lf 1925325) (lf 62129856716849)) (node (node (lf 18143619768341) (lf 126458870415456) (lf 18143619768341) (lf 18143619768341)) (lf 9002857885867424645268) (lf 132505178579145) (lf 1949886)) (node (lf 12953329817) (lf 864795044787683500) (lf 6510321755) (lf 3350935))) (node (node (node (lf 40134925950981) (lf 117657945423896) (lf 40134925950981) (lf 40134925950981)) (lf 385069) (lf 127008023060679) (lf 128108474212521)) (node (node (lf 1220629) (lf 12885590080) (lf 1220629) (lf 1220629)) (lf 62126769446929) (lf 14832771277) (lf 1085497268139327664)) (node (lf 7969822190145161576596) (lf 9076653869361651925158) (lf 5839151123) (lf 3326217)) (node (lf 29139809902597) (lf 1564855) (lf 53332690051105) (lf 3342667)))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1597575) (lf 1597575)) (lf 30239724216359) (lf 869299194305052832) (lf 1876069)) (node (node (lf 110511187435657) (lf 1925155) (lf 110511187435657) (lf 110511187435657)) (lf 7315365933) (lf 114912455614661) (lf 16175177957)) (node (node (lf 98966046916740) (lf 876611) (lf 98966046916740) (lf 98966046916740)) (lf 8855301943827497320616) (lf 16040730831) (lf 1108019663920054450)) (node (lf 6241624085) (lf 1531963) (lf 1108004270019068102) (lf 3227941))) (node (node (node (lf 10000375941) (lf 3309947) (lf 10000375941) (lf 10000375941)) (lf 127004935774343) (lf 46734143692805) (lf 9003074083391570215076)) (node (node (lf 13892706439) (lf 100067638165556) (lf 13892706439) (lf 13892706439)) (lf 7449468967) (lf 630851) (lf 16175194343)) (node (node (lf 12282175639) (lf 15301640276) (lf 12282175639) (lf 12282175639)) (lf 33538661720085) (lf 62127843385361) (lf 16577650871)) (node (lf 2214797329) (lf 4094124085) (lf 6241869907) (lf 3211569))) (node (node (node (lf 13355835527) (lf 9664552976) (lf 13355835527) (lf 13355835527)) (lf 26391030841352) (lf 56630151028807) (lf 9076870068535266394278)) (node (node (lf 3422724115) (lf 109963377180726) (lf 3422724115) (lf 3422724115)) (lf 26941189333009) (lf 1794243) (lf 508967238280806448)) (node (node (lf 17593863946260) (lf 126459138850916) (lf 17593863946260) (lf 17593863946260)) (lf 30239992635415) (lf 132505178579089) (lf 3195139)) (node (lf 15101075617) (lf 1432179870104240174) (lf 6510321741) (lf 3293509))) (node (node (node (lf 40134926082057) (lf 10201423896) (lf 40134926082057) (lf 40134926082057)) (lf 483375) (lf 118211393151111) (lf 1049465172316979368)) (node (node (lf 3556941843) (lf 126456722931776) (lf 3556941843) (lf 3556941843)) (lf 106114751783081) (lf 15906480325) (lf 1007715)) (node (lf 1269787) (lf 9076653868811560468630) (lf 14698569875) (lf 3293453)) (node (lf 55528894275589) (lf 35738356260897) (lf 436900847076114464) (lf 3293521))))) (node (node (node (node (node (lf 155653) (lf 3244383) (lf 155653) (lf 155653)) (lf 95119098552453) (lf 35738289143840) (lf 123709890896033)) (node (node (lf 84122371432583) (lf 12214255651) (lf 84122371432583) (lf 84122371432583)) (lf 1532077) (lf 8486466157489704943750) (lf 909419)) (node (node (lf 5704458261) (lf 13423370312) (lf 5704458261) (lf 5704458261)) (lf 132503030849681) (lf 8707854109071898083468) (lf 549504032302579762)) (node (lf 119859250946194) (lf 106115288719513) (lf 46734747664404) (lf 3211543))) (node (node (node (lf 1409359877) (lf 3244399) (lf 1409359877) (lf 1409359877)) (lf 30239724199943) (lf 581699) (lf 59380406698052)) (node (node (lf 9887797121270329483268) (lf 11274838056) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992677) (lf 128107668906183) (lf 132507057627309)) (node (node (lf 47830433718279) (lf 16107724912) (lf 47830433718279) (lf 47830433718279)) (lf 3557187603) (lf 1071971074416623758) (lf 974951)) (node (lf 10805797015) (lf 4228341787) (lf 1108003719927611542) (lf 3227943))) (node (node (node (lf 1105927) (lf 98965710602256) (lf 1105927) (lf 1105927)) (lf 819750800968704134) (lf 97926681079912863791333380) (lf 531485236082262086)) (node (node (lf 2951623176328392572936) (lf 12080283700) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12819243183) (lf 876623) (lf 16040911055)) (node (node (lf 14429642899) (lf 123159664394326) (lf 14429642899) (lf 14429642899)) (lf 103916265447589) (lf 101553901350691461298487312) (lf 16376496316)) (node (lf 6510092321) (lf 106115557187765) (lf 8255135771) (lf 3277107))) (node (node (node (lf 1122313) (lf 98966247473176) (lf 1122313) (lf 1122313)) (lf 101716705222793) (lf 56630687948871) (lf 128108608659657)) (node (node (lf 10403094675) (lf 126456051843126) (lf 10403094675) (lf 10403094675)) (lf 26941055115281) (lf 6241787981) (lf 132507192107185)) (node (node (lf 101715631349911) (lf 15772467302) (lf 101715631349911) (lf 101715631349911)) (lf 531454995955236886) (lf 8855446076609906966728) (lf 3318163)) (node (lf 303139) (lf 12953575607) (lf 53332690034775) (lf 3260743)))) (node (node (node (node (lf 286727) (lf 3342687) (lf 286727) (lf 286727)) (lf 125905424130181) (lf 106115691421881) (lf 123709823778976)) (node (node (lf 110512261111943) (lf 13422362659) (lf 110512261111943) (lf 110512261111943)) (lf 3288703013) (lf 44535120453641) (lf 1958123)) (node (node (lf 3556941829) (lf 14362894422) (lf 3556941829) (lf 3556941829)) (lf 106114751766673) (lf 7449747535) (lf 2007219)) (node (lf 6241345557) (lf 101716973658265) (lf 531476438915366982) (lf 3326231))) (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (lf 88859811084653856798556166) (lf 1630403) (lf 130307497681061)) (node (node (lf 1216014783430647814) (lf 117659019165736) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 15906349229) (lf 8560262142083443769540) (lf 15906480301)) (node (node (lf 10256632912558071889926) (lf 125357748158536) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12282405043) (lf 62128917192783) (lf 7986798647)) (node (lf 12819062935) (lf 12819341499) (lf 123709622395033) (lf 3162411))) (node (node (node (lf 2617434119) (lf 13087408144) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 125907571875973) (lf 128108608643271)) (node (node (lf 7674566190327676371080) (lf 126455917625396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452263) (lf 1695949) (lf 1974385)) (node (node (lf 14429905047) (lf 15772336214) (lf 14429905047) (lf 14429905047)) (lf 9002857885867424759956) (lf 132506252353743) (lf 2015470)) (node (lf 53330676293649) (lf 12953559221) (lf 120960977617050) (lf 3244351))) (node (node (node (lf 13745036271621) (lf 13087473688) (lf 13745036271621) (lf 13745036271621)) (lf 8560118005452542083208) (lf 98531217821735768159698950) (lf 128108608430249)) (node (node (lf 14161207443) (lf 12885450816) (lf 14161207443) (lf 14161207443)) (lf 35737416572945) (lf 5167947789) (lf 8892402629997261095088)) (node (lf 119309428007049) (lf 100617327796375) (lf 6107603027) (lf 3211529)) (node (lf 1351717) (lf 12819325111) (lf 1576312102422495310) (lf 3195211)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (lf 810742502202318980) (lf 7121298999747529801888) (lf 6913040483)) (node (node (lf 92919001325701) (lf 15301640227) (lf 92919001325701) (lf 92919001325701)) (lf 4094009381) (lf 40136872591368) (lf 62129722662957)) (node (node (lf 99516071190675) (lf 15302418532) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607913) (lf 7449862223) (lf 1859795)) (node (lf 6241624097) (lf 833265998702641304) (lf 531476438915268630) (lf 3244321))) (node (node (node (lf 10000343173) (lf 3195259) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 46734412161093) (lf 9003074085041039229092)) (node (node (lf 13892722831) (lf 11275165736) (lf 13892722831) (lf 13892722831)) (lf 4228259887) (lf 8560262142083443769480) (lf 62129856897071)) (node (node (lf 100615582834835) (lf 131954818023496) (lf 100615582834835) (lf 100615582834835)) (lf 12282388627) (lf 62127843418129) (lf 2023607)) (node (lf 104464343318678) (lf 1548349) (lf 123159866572952) (lf 3309867))) (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (lf 26940786647049) (lf 1026932878448541828) (lf 128108608413863)) (node (node (lf 7674638256168252833928) (lf 105565330604086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781505959783715618958) (lf 1695939) (lf 62129722499121)) (node (node (lf 13745439023113) (lf 15033262176) (lf 13745439023113) (lf 13745439023113)) (lf 1499191) (lf 114912724066449) (lf 16510730430)) (node (lf 15100813465) (lf 1564735) (lf 6241869909) (lf 3178821))) (node (node (node (lf 22541666230281) (lf 123155503644696) (lf 22541666230281) (lf 22541666230281)) (lf 483373) (lf 118210990497927) (lf 132506789159081)) (node (node (lf 1677893651) (lf 117660629778496) (lf 1677893651) (lf 1677893651)) (lf 91880723694654925561987088) (lf 15906513101) (lf 974947)) (node (lf 7969822186296669536392) (lf 9076653869361651925142) (lf 102157552558725185994768402) (lf 3178765)) (node (lf 55528894308389) (lf 1564847) (lf 53332689952801) (lf 3178833)))) (node (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (lf 56628003282983) (lf 869299194036617376) (lf 59930162520133)) (node (node (lf 110512261177481) (lf 16107044899) (lf 110512261177481) (lf 110512261177481)) (lf 11879686309) (lf 110514274869385) (lf 132507057823949)) (node (node (lf 1237015) (lf 1925187) (lf 1237015) (lf 1237015)) (lf 8855301943827497320592) (lf 14027448463) (lf 2007269)) (node (lf 270233571573268492) (lf 4228358203) (lf 972895731106496662) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3342715) (lf 13221601413) (lf 13221601413)) (lf 100617059360903) (lf 55530236715013) (lf 9003074085041038983332)) (node (node (lf 927837190414786694) (lf 105565196386356) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228243471) (lf 745549) (lf 132507192058063)) (node (node (lf 14429659287) (lf 15435874388) (lf 14429659287) (lf 14429659287)) (lf 32988906012708) (lf 62128917192721) (lf 8255135803)) (node (lf 4362346521) (lf 35738221977645) (lf 8255152219) (lf 3244337))) (node (node (node (lf 11208417415) (lf 15771762704) (lf 11208417415) (lf 11208417415)) (lf 26391030824968) (lf 43435608825863) (lf 9076843046387410583718)) (node (node (lf 3422740499) (lf 12214501430) (lf 3422740499) (lf 3422740499)) (lf 62125695688745) (lf 1925339) (lf 62129789599792)) (node (node (lf 13745371906056) (lf 15301697636) (lf 13745371906056) (lf 13745371906056)) (lf 34638307581975) (lf 132506252353737) (lf 3227907)) (node (lf 106113677861009) (lf 1432179320012849198) (lf 6241820749) (lf 3342661))) (node (node (node (lf 79790579942186610048679940) (lf 15771828248) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 876591) (lf 127008023044231) (lf 1080992019110232232)) (node (node (lf 5704425491) (lf 12885778496) (lf 5704425491) (lf 5704425491)) (lf 97318524493969) (lf 13758931085) (lf 1007667)) (node (lf 1270064576834265106) (lf 106115288719541) (lf 981902380672499858) (lf 3211535)) (node (lf 88253503491431971867082756) (lf 35738356162593) (lf 53332622934048) (lf 3342673))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (lf 125905692598437) (lf 292768064666468384) (lf 123709823844560)) (node (node (lf 92918464454791) (lf 12885426211) (lf 92918464454791) (lf 92918464454791)) (lf 1532079) (lf 1646665) (lf 876643)) (node (node (lf 29138736029701) (lf 688195) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766697) (lf 1695823) (lf 2023669)) (node (lf 2214813717) (lf 101717107875993) (lf 50583239688212) (lf 3227927))) (node (node (node (lf 2483101701) (lf 3260783) (lf 2483101701) (lf 2483101701)) (lf 56628540203047) (lf 680003) (lf 59380406698020)) (node (node (lf 112711552868493) (lf 13087604776) (lf 112711552868493) (lf 112711552868493)) (lf 11611185293) (lf 128106595147913) (lf 15906676941)) (node (node (lf 47832447000599) (lf 13422461000) (lf 47832447000599) (lf 47832447000599)) (lf 3959873587) (lf 1712209) (lf 974935)) (node (lf 10805797007) (lf 8254906427) (lf 123709622509769) (lf 3260711))) (node (node (node (lf 1543577607) (lf 100065222246416) (lf 1543577607) (lf 1543577607)) (lf 1035927981531660455) (lf 97926681115943859833552900) (lf 531485236082262054)) (node (node (lf 2951695233922430500872) (lf 117659824472116) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 16040468655) (lf 745539) (lf 16040911023)) (node (node (lf 118209782145171) (lf 125358687682646) (lf 118209782145171) (lf 118209782145171)) (lf 103915996881045) (lf 123709085573321) (lf 16376365244)) (node (lf 35736342700049) (lf 12953559227) (lf 4501428942933745877018) (lf 3309875))) (node (node (node (lf 22541666164743) (lf 100065759117336) (lf 22541666164743) (lf 22541666164743)) (lf 6789194545579406164104) (lf 56630687883271) (lf 128108608659625)) (node (node (lf 14161191059) (lf 12214689846) (lf 14161191059) (lf 14161191059)) (lf 62125695672361) (lf 7315529805) (lf 132507057660081)) (node (node (lf 119307817394327) (lf 131956831289446) (lf 119307817394327) (lf 119307817394327)) (lf 531458844581478422) (lf 8855378520966094717072) (lf 3326211)) (node (lf 319523) (lf 12953575607) (lf 53332690001999) (lf 3293511)))) (node (node (node (node (lf 548871) (lf 3162467) (lf 548871) (lf 548871)) (lf 99517413499013) (lf 106115691421873) (lf 123709555343520)) (node (node (lf 84122371432581) (lf 688163) (lf 84122371432581) (lf 84122371432581)) (lf 4094042157) (lf 44535120437257) (lf 1925347)) (node (node (lf 5704425477) (lf 15033172035) (lf 5704425477) (lf 5704425477)) (lf 132504104607917) (lf 6375989319) (lf 2023651)) (node (lf 6241624091) (lf 106115288604825) (lf 423386199232135190) (lf 3244315))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (lf 88859811120685952352403462) (lf 1728707) (lf 130307497435301)) (node (node (lf 9731956871) (lf 123156577386536) (lf 9731956871) (lf 9731956871)) (lf 15906218125) (lf 7969930299079227113608) (lf 8855504637150434525356)) (node (node (lf 10256777027746147745798) (lf 126457259802696) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12550840499) (lf 53331750395977) (lf 7986667575)) (node (lf 12819062927) (lf 12685107355) (lf 123159866687688) (lf 3195179))) (node (node (node (lf 4764917767) (lf 109960827043856) (lf 4764917767) (lf 4764917767)) (lf 26940786663461) (lf 125907840311429) (lf 135805726957799)) (node (node (lf 7674638247921714299016) (lf 12080472116) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819226767) (lf 1679555) (lf 62129856946257)) (node (node (lf 118209782145159) (lf 131955757547606) (lf 118209782145159) (lf 118209782145159)) (lf 9002839869819446395028) (lf 123709085573265) (lf 16510730430)) (node (lf 10625756967207516176400) (lf 12953559213) (lf 1810525) (lf 3277119))) (node (node (node (lf 22541666164741) (lf 109961363914776) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123400) (lf 118211393167559) (lf 132506789388489)) (node (node (lf 14161240211) (lf 13087801408) (lf 14161240211) (lf 14161240211)) (lf 62126769446953) (lf 7315628109) (lf 1085498367919390896)) (node (lf 6789122479188201341064) (lf 105015642742935) (lf 5704933395) (lf 3227913)) (node (lf 29140078370853) (lf 1564859) (lf 1843297) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (lf 1026915284316102788) (lf 869299194305118384) (lf 106993846205060452603936802)) (node (node (lf 110511187370117) (lf 15435874339) (lf 110511187370117) (lf 110511187370117)) (lf 3020201997) (lf 43985364631560) (lf 13429734148749316948012)) (node (node (lf 99516071190661) (lf 15435874371) (lf 99516071190661) (lf 99516071190661)) (lf 132503030800529) (lf 4058707078566841466894) (lf 1859763)) (node (lf 4093812749) (lf 864792845495894168) (lf 119311441748167) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (lf 100616656707719) (lf 55530505183301) (lf 8707908163813707907236)) (node (node (lf 113811198713999) (lf 15771959336) (lf 113811198713999) (lf 113811198713999)) (lf 7449485359) (lf 8560262142083443753096) (lf 13503521126143666798638)) (node (node (lf 118207768879251) (lf 14362001492) (lf 118207768879251) (lf 118207768879251)) (lf 12550824083) (lf 62128917192777) (lf 16577781975)) (node (lf 104464343285902) (lf 35738222026805) (lf 1794139) (lf 3326251))) (node (node (node (lf 13355786375) (lf 125353990062096) (lf 13355786375) (lf 13355786375)) (lf 26391030841380) (lf 1630279) (lf 131407143297191)) (node (node (lf 1204243) (lf 12214362166) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 1794255) (lf 62129789829200)) (node (node (lf 18143619768329) (lf 15772418144) (lf 18143619768329) (lf 18143619768329)) (lf 34638307680295) (lf 132506252353741) (lf 3162371)) (node (lf 12953329809) (lf 35738356244535) (lf 53332555767885) (lf 3195205))) (node (node (node (lf 40133852274697) (lf 125354526933016) (lf 40133852274697) (lf 40133852274697)) (lf 876589) (lf 127007083520135) (lf 1080992019110461640)) (node (node (lf 29138736029715) (lf 123158187999296) (lf 29138736029715) (lf 29138736029715)) (lf 91882494582086001678942224) (lf 14027432077) (lf 974931)) (node (lf 7969822190145161576584) (lf 9076626847213796245654) (lf 14698602707) (lf 3195149)) (node (lf 55528088969221) (lf 1581121) (lf 53332555735073) (lf 3211601)))) (node (node (node (node (lf 106662426886276) (lf 3342701) (lf 106662426886276) (lf 106662426886276)) (lf 30239321546759) (lf 869298094524989600) (lf 59930162520101)) (node (node (lf 110512261243017) (lf 98967321215016) (lf 110512261243017) (lf 110512261243017)) (lf 12685025453) (lf 119311039013063) (lf 132507057823917)) (node (node (lf 30238247673875) (lf 1597547) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 16040714439) (lf 2007221)) (node (lf 414348759649124364) (lf 4094124083) (lf 1108004270019068054) (lf 3326245))) (node (node (node (lf 11074183301) (lf 83572547584016) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 55531042086981) (lf 1892455)) (node (node (lf 1187857) (lf 12080144436) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 876621) (lf 132507192058031)) (node (node (lf 100615582834823) (lf 876628) (lf 100615582834823) (lf 100615582834823)) (lf 32988906012692) (lf 101553901350691461298487368) (lf 1702428286225432634)) (node (lf 6509830169) (lf 4362575925) (lf 6376087635) (lf 3260721))) (node (node (node (lf 13355901063) (lf 131951059927056) (lf 13355901063) (lf 13355901063)) (lf 128105521160359) (lf 56630687899719) (lf 9076870068535266164902)) (node (node (lf 5570224147) (lf 117659958689846) (lf 5570224147) (lf 5570224147)) (lf 35737416622097) (lf 1053962173398220994) (lf 62129655382064)) (node (node (lf 17593863946248) (lf 15772450916) (lf 17593863946248) (lf 17593863946248)) (lf 279253416822489110) (lf 123709085524113) (lf 3252619)) (node (lf 123705863905425) (lf 106115691405495) (lf 15101305051) (lf 3162439))) (node (node (node (lf 79791760533807327459983364) (lf 131951596797976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 876603) (lf 8486466157489772093634) (lf 1080992018976014504)) (node (node (lf 46732801122323) (lf 15772155968) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 15906611405) (lf 811091)) (node (lf 12550627475) (lf 101717107974313) (lf 51132995510293) (lf 3244303)) (node (lf 88255274378863047984037892) (lf 35738221944865) (lf 53332622835744) (lf 3342675))))) (node (node (node (node (node (lf 548869) (lf 3293535) (lf 548869) (lf 548869)) (lf 99517145063557) (lf 35738289045536) (lf 1013430876934635680)) (node (node (lf 92919001325703) (lf 548899) (lf 92919001325703) (lf 92919001325703)) (lf 128655344124076) (lf 44535120453701) (lf 1007723)) (node (node (lf 46730922074117) (lf 1597524) (lf 46730922074117) (lf 46730922074117)) (lf 97318390276241) (lf 5436465223) (lf 2007267)) (node (lf 1812111373) (lf 106115288703145) (lf 1761367) (lf 3277079))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (lf 56628540137479) (lf 811075) (lf 55531914428452)) (node (node (lf 112161729912964) (lf 109962437656616) (lf 112161729912964) (lf 112161729912964)) (lf 15906218149) (lf 119310502109321) (lf 15906676909)) (node (node (lf 47832446984211) (lf 117661166649416) (lf 47832446984211) (lf 47832446984211)) (lf 3691405331) (lf 53331750412361) (lf 974903)) (node (lf 12819112091) (lf 8254873627) (lf 123709622509721) (lf 3309863))) (node (node (node (lf 2617319431) (lf 105562780467216) (lf 2617319431) (lf 2617319431)) (lf 1035923583082487942) (lf 125907840344261) (lf 531481387455791142)) (node (node (lf 2951695242168969052172) (lf 123157382692916) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 12819226791) (lf 876635) (lf 16040714415)) (node (node (lf 12282159239) (lf 126458199326806) (lf 12282159239) (lf 12282159239)) (lf 6936804533563976614036) (lf 132505178595529) (lf 15839494332)) (node (lf 53328528744465) (lf 12685107381) (lf 14832853147) (lf 3162431))) (node (node (node (lf 40133852209159) (lf 105563317338136) (lf 40133852209159) (lf 40133852209159)) (lf 8560118009301034123428) (lf 98530627489893313900199942) (lf 132506789404873)) (node (node (lf 10403111059) (lf 15772074038) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 6241755205) (lf 1085498367919587536)) (node (node (lf 119309428007063) (lf 16107044971) (lf 119309428007063) (lf 119309428007063)) (lf 105015777091751) (lf 1728595) (lf 3350935)) (node (lf 417827) (lf 12953575599) (lf 1576312652513886294) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3195235) (lf 548883) (lf 548883)) (lf 125906229502117) (lf 106115691389105) (lf 1013430876934635680)) (node (node (lf 92918464454789) (lf 14362001443) (lf 92918464454789) (lf 92918464454789)) (lf 3288702989) (lf 43985364631620) (lf 1941613)) (node (node (lf 5704687637) (lf 15033983072) (lf 5704687637) (lf 5704687637)) (lf 132503030833297) (lf 7449731143) (lf 2023635)) (node (lf 4093911061) (lf 864792845495992488) (lf 531476438915366934) (lf 3277083))) (node (node (node (lf 4630814725) (lf 3162491) (lf 4630814725) (lf 4630814725)) (lf 100617059377319) (lf 1859779) (lf 134705543946405)) (node (node (lf 113809185431687) (lf 125355600674856) (lf 113809185431687) (lf 113809185431687)) (lf 1433647) (lf 8560226109437932765320) (lf 1957999)) (node (node (lf 10256777044238822162438) (lf 13422649416) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12148170899) (lf 62127843418185) (lf 2023655)) (node (lf 855771900466610318) (lf 12819325083) (lf 123159866687640) (lf 3244331))) (node (node (node (lf 4765048839) (lf 9664364560) (lf 4765048839) (lf 4765048839)) (lf 22542605918217) (lf 918844288368394372) (lf 131407277777095)) (node (node (lf 7674638256168252850316) (lf 15772057652) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040583343) (lf 1794253) (lf 62129856946225)) (node (node (lf 1253401) (lf 125359358771296) (lf 1253401) (lf 1253401)) (lf 9002857884217955877012) (lf 123709085556937) (lf 2015422)) (node (lf 10805780625) (lf 12685058221) (lf 53332555817045) (lf 3326271))) (node (node (node (lf 40133852209157) (lf 10201235480) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034107016) (lf 127007486189767) (lf 132506789388457)) (node (node (lf 7748434236364146507923) (lf 109964048269376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695639569) (lf 14027432133) (lf 1085498367650955440)) (node (lf 7969714099905612644488) (lf 7010591510958326464662) (lf 6107619411) (lf 3293449)) (node (lf 55528357437477) (lf 12819292335) (lf 53332690051153) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 869299194305118368) (lf 15504023779)) (node (node (lf 92919001391241) (lf 876579) (lf 92919001391241) (lf 92919001391241)) (lf 7315234853) (lf 43985364615176) (lf 13429720636300764741676)) (node (node (lf 83572884127876) (lf 15436636262) (lf 83572884127876) (lf 83572884127876)) (lf 132504104607889) (lf 14027448519) (lf 1728691)) (node (lf 6241296397) (lf 864792845361676440) (lf 118211661586583) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3277179) (lf 13221568645) (lf 13221568645)) (lf 127005875314855) (lf 55531042054213) (lf 9003056068993060733092)) (node (node (lf 11745222791) (lf 131952670539816) (lf 11745222791) (lf 11745222791)) (lf 4228243495) (lf 647245) (lf 13503516619794991923246)) (node (node (lf 10268893319) (lf 15033172052) (lf 10268893319) (lf 10268893319)) (lf 1482805) (lf 53331750363153) (lf 16577781943)) (node (lf 1318945) (lf 4362575931) (lf 6376104027) (lf 3178801))) (node (node (node (lf 11208351879) (lf 126453501706256) (lf 11208351879) (lf 11208351879)) (lf 22542538801160) (lf 47834058006599) (lf 9076870068535266394310)) (node (node (lf 1543675923) (lf 13087719478) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 1925327) (lf 62129789829168)) (node (node (lf 18143619751945) (lf 131956428636256) (lf 18143619751945) (lf 18143619751945)) (lf 34638307680279) (lf 123709085556881) (lf 3187075)) (node (lf 15100813457) (lf 35738356211759) (lf 6510321749) (lf 3227973))) (node (node (node (lf 40134926016521) (lf 126454038577176) (lf 40134926016521) (lf 40134926016521)) (lf 385059) (lf 127008023109831) (lf 1080992019110461608)) (node (node (lf 46730922074131) (lf 125357211287616) (lf 46730922074131) (lf 46730922074131)) (lf 91882494649641645491191824) (lf 14832738501) (lf 974899)) (node (lf 7969822190145161560200) (lf 9076653869361651826838) (lf 14430134419) (lf 3244301)) (node (lf 55528894341157) (lf 35738356260913) (lf 53332622934096) (lf 3244369)))) (node (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (lf 56628540153895) (lf 1597507) (lf 55531981545509)) (node (node (lf 7379454313395251101828) (lf 100066832859176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686285) (lf 128107132035271) (lf 16175177933)) (node (node (lf 47830433718291) (lf 1925315) (lf 47830433718291) (lf 47830433718291)) (lf 3691421747) (lf 13893165199) (lf 16443547829)) (node (lf 414364153214615564) (lf 8254890043) (lf 9076770979996205891734) (lf 3162407))) (node (node (node (lf 13221666949) (lf 9663963152) (lf 13221666949) (lf 13221666949)) (lf 127005338427527) (lf 55531042021381) (lf 61029808365639)) (node (node (lf 26940249612297) (lf 13087703092) (lf 26940249612297) (lf 26940249612297)) (lf 7449468943) (lf 647235) (lf 16175194319)) (node (node (lf 118207768879239) (lf 1925204) (lf 118207768879239) (lf 118207768879239)) (lf 29140413874196) (lf 101553310987325458780586000) (lf 15906611389)) (node (lf 4362346513) (lf 4362575917) (lf 8255168603) (lf 3309873))) (node (node (node (lf 13356032135) (lf 10200834072) (lf 13356032135) (lf 13356032135)) (lf 101716168319113) (lf 47833655336967) (lf 9076870067985174806694)) (node (node (lf 3025491222364862709779) (lf 123157516910646) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 62126769446959) (lf 1679437) (lf 132507192107241)) (node (node (lf 17593863929864) (lf 131956697071716) (lf 17593863929864) (lf 17593863929864)) (lf 531458844581576742) (lf 132505178546321) (lf 3260675)) (node (lf 123708011454617) (lf 12953575611) (lf 15101305037) (lf 3211591))) (node (node (node (lf 79791760605864921497911300) (lf 11274616867) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994736881380318609442) (lf 7896134315035445444742) (lf 1925227)) (node (node (lf 1677893637) (lf 131954281152576) (lf 1677893637) (lf 1677893637)) (lf 106114751783057) (lf 14832738445) (lf 811059)) (node (lf 14698111123) (lf 101717107974297) (lf 50583239802948) (lf 3293455)) (node (lf 88255274414894044026257412) (lf 292768064666468384) (lf 53332488618016) (lf 3162463))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x162a39ec6870e79 0x17942c5496b88ba 0x1c441bb496d88c6 0x1c2c1a8436f86de) (w 0xcac1b94347868e 0x25be2b4858e86ef 0xf7e1ef83e7050d 0x16324b8c66b095d)) (q (w 0xcf22c6c5930dea 0x25ce18f85938212 0xd8a4bac7310b31 0x16324bbc6470dfe) (w 0x4240ac497988ba 0x194036801092f7 0x18d4383863a92fb 0x18ee16880ba8c6b))) (q (q (w 0x25fe38887150cb1 0x1d2a4c0c12502b1 0x1c042c749838e1e 0xc7c1b049858dee) (w 0x26262b48580930f 0x4ec4c5c7310b39 0xd3c12f834a931b 0x4c409b801c84bf)) (q (w 0x166c38785a0931f 0xcf22d0c46d0b37 0x209c3d249918202 0x234434c88c88f4b) (w 0x250434c89389327 0x265e0e98174932b 0x26661c583891141 0x190a4cdc1d102e9)))) (q (q (q (w 0x20d43f5499d8c26 0x2ac264877b133f 0x1d123bdc0070002 0x1c743a249a18796) (w 0x1d124d2c3cb1347 0xfcc14349a7879e 0x24dc2d589249353 0x24a42d489429357)) (q (w 0x169c2d58926935b 0xfa43a749ad935a 0x26c61f8836e935f 0xdca4d9c6fd0c4d) (w 0x18c24dac73307e2 0x19c431849b78d32 0x22841c288d29373 0xe0c1c6889e9377))) (q (q (w 0xe0443349bb9376 0x26f64dd886510c2 0x5ea4dfc4710cb5 0x234a1d3c5c3074e) (w 0x11c42cf45c3936a 0x21841c388669383 0x16ac47a49c39332 0x11cc2cd49c591de)) (q (w 0x27263c1812a938f 0xa1a3c1c7830259 0x156c30749cb860a 0x273e18f833e939b) (w 0x17344e8c68f0e91 0x275634c874693a7 0x1d0a3b1c7630f11 0xe3444e47898e16))))) (q (q (q (q (w 0x230a4ebc9991176 0x20243f749d98e3a 0x276e13f84c90f66 0x10524eec6c1050d) (w 0x11cc00e49df8626 0x278e1e9837293c3 0x27960e883e90835 0x1ed24f3c3b30e89)) (q (w 0xdca3dac27f0ece 0x8d41b749e98e66 0xfa40da49eb87c6 0x8041ef841493db) (w 0x1bfc31349ef8796 0x27ce1e9840693e3 0x22e24fac82d0f09 0x227a4fbc89d070a))) (q (q (w 0x27de4fb838b06fe 0x27e625884ef0965 0x1e163c2882d1005 0xa1a3c5c7670f15) (w 0x1a7c3a349fb8536 0x27fe2b4858293fb 0x280611b87370cb9 0x22ea501c3eb050d)) (q (w 0x2782502c8c703be 0x77c47849e18856 0x77c4794a07926e 0x1a3c3a34a099286) (w 0x1c3c38b83749417 0x283e2ef8604941b 0x9fa508c7010b05 0x74c30647b38f66)))) (q (q (q (w 0xfbc14d831a9427 0xc6e1b7826d04d6 0x27b250ac70b0e81 0x242c4c749ed83b2) (w 0x241c4c74a178276 0x286604c816e931f 0x5ca50dc2f10811 0xcf250ec11b01e2)) (q (w 0x20b43ad4a1f8e02 0x288e00887af1443 0x28961e383cf050d 0x13240088a210fd9) (w 0x289e18f833a9443 0xa1a514c82d0fd9 0x1a943184a2b865a 0x28be1d98404945b))) (q (q (w 0x1c62518c6a50c65 0xc7c1af4335866a 0x1d963b387649467 0x15fc3b3c6fd0c45) (w 0x28de1988718946b 0xa1a51cc1f304a9 0x43c2c04a3b8662 0xcfa51fc5d7147b)) (q (w 0x7cc3134a4183d6 0x23dc21b88ee9487 0x15a4396858a948b 0x292629a85fe948f) (w 0x15fa525c2ed080d 0x14942ff4a4d886e 0x1d743ad8010949f 0xcfc380858094a3)))))) (q (q (q (q (q (w 0x2956039815c94a7 0x124a52bc5750e31 0x10dc4644a5980f2 0x46c0ac4a5b9182) (w 0x238421b88d894bb 0x8f451d837294bf 0x298e020845094c3 0x210a532c32b0691)) (q (w 0x8cc1434a678a6e 0x29ae29a849494d3 0x24aa536c109139d 0x9fa537c43f0872) (w 0x14d42474a239446 0x1ebe3d7827e94e3 0x1322539c6ff06bd 0xf0c14347ed8fda))) (q (q (w 0x29de21b848e94eb 0xd2a53cc2ed1471 0x42419f4a7b8546 0x14d429d884c94fb) (w 0x2a0618e834e94ff 0x1d6e3ae875b12f9 0x160a3aec6a70c65 0x17542bf497d8862)) (q (w 0x1d5c3aa80109507 0x1d5e2eb85808eab 0x1642542c5d70bf5 0x2a263968a87824a) (w 0x572545c3e50e99 0x18dc47b4a8d8242 0xd72547c1eb03e6 0xf4c1aec3650dee)))) (q (q (q (w 0x1bde037815e86cb 0x1642548c31f06c5 0xfc43a94a938e02 0x2a5e082815e952b) (w 0x1d4a54cc31d06e5 0x8dc4504a9b87da 0x25c0684a9d91a6 0x2a863968590953f)) (q (w 0xcf2551c569147d 0x38c0d84aa5821e 0x2aa60788580954f 0x17ac264899f1001) (w 0x90c1f58752933f 0x2740bb4aab850a 0x2abe08d8590955b 0x2a7a53ac3c914e9))) (q (q (w 0x1a3c3194a9f862a 0x2ace2bb87189563 0x2ad619f86ff0c49 0x2ade37784f30dd1) (w 0x190a55cc07904b1 0x2af62c88abb8dfa 0x106c20b82ff14e9 0x105c35383de957f)) (q (w 0xf7a560c3cb0e86 0x2b0e20b841d0616 0x1252562c2a10e85 0x2c40684ac78a72) (w 0x2b2e36282869593 0x167a566c5750b31 0x2b3e39c81450aee 0x2b4621b89b30b05))))) (q (q (q (q (w 0x1ce4569c3e50e9d 0x1e4039884c95ab 0x2b66078834a95af 0x1f5256dca450b05) (w 0x2b763fa87d5906a 0xd222e1c11b0b85 0x856141832d042a 0x2b7e02e805f06e9)) (q (w 0x191a570c1eb068d 0x185c32c4ae38dfa 0x2b7c163824695cb 0x5042cf837506e6) (w 0x177c2a7860e95cf 0x2bae347874295d3 0xdcc160813d048d 0x115432f4aed86e2))) (q (q (w 0xcc0b84aef8d5e 0xc2c20e4af182ea 0x2afc1f383df14ea 0x2bd62e6874495e7) (w 0xc341434af78afe 0x105c20e83dd07c2 0x2bee571859095f3 0xdc257ec3dd050d)) (q (w 0x1d4a57fc73307ca 0x3c45704b018caa 0x2c0e399837695c3 0xb1c1b6805b0485) (w 0x2c1634c874286db 0x27ea583c45d0b21 0xd4419689fb8586 0x12521a8c41d0696)))) (q (q (q (w 0x1c944b74b0988aa 0x2c3601b86369617 0x2c3e38387150691 0x2c4638387150699) (w 0x42589c501014d 0x1dc24b47658eca 0x2c5e29c86dc962b 0x6d258cc24106e9)) (q (w 0xfbc5014b1b8162 0x1c7c108834c9407 0x2c7e1658370963b 0x2c8639983ef0e9a) (w 0xcac1bb82c706e9 0x2c9630986449647 0xd32593c73706ed 0xbac42e4a7b94f6))) (q (q (w 0x117447c4b2985da 0x2cb650183769657 0x1174597c6130c8d 0x1d0430086ec9663) (w 0x2cb63998b2c9667 0x2c0a598c7291661 0x2cc2914b0387ca 0xcac5908a248a47)) (q (w 0x213c1778940966b 0x24cc177884c966f 0x2cee399874c9673 0x2cf61e683c5050d) (w 0x2cfe59e82c50e99 0x1f5a5a0c2a10c65 0x28a622184c91452 0x2d0e19581391369))))))) (q (q (q (q (q (q (w 0x1ae454d89a90e9d 0xfb43a749a98e5e 0x1a243a14a9b850e 0xd461e5841706a2) (w 0x120a31dc5210c75 0x1a2c36444838856 0x11f6215847c8d93 0x11fa240c42b0901)) (q (w 0x10b42bd447f8856 0x114e21484528af7 0x1142227c429089d 0x16942d044518852) (w 0x1ab634486ac8b43 0x2c0a531c42914c5 0xdfc5a14b0386f6 0x1a5e34086969687))) (q (q (w 0x8a234ac6810d29 0x794116422983ca 0x8ae0f2822a845b 0x15ca194c1e70651) (w 0x10842224573884a 0x110e2108442888b 0x11aa233c42308cd 0x108c234446b8846)) (q (w 0x7ee0f181fa88d3 0x110235ac6830d69 0x1a0c35b44418842 0x185634286148d6f) (w 0x7fa0fec1e303f9 0x1c744d341ff83c6 0x27ae0a389ea934f 0x1d72518c71b1461)))) (q (q (q (w 0x1ca44b5475d8e36 0x25b6394896c92d7 0x2982562c3cf1589 0x4942e14a618e6e) (w 0x2b0638d8ac08b87 0x2c1a57bc71d15ed 0x1d840084b078e52 0x1d663ac80108ec3)) (q (w 0x9fa008c75f0021 0x1eb413f475f8f56 0x9fe3d8827e8f57 0xca23d6c7c10651) (w 0x1f1419447b18f86 0x1f063f484c88653 0x13223e1c7eb0991 0x1fc426447c58fde))) (q (q (w 0x15ce3fe85728993 0x18523f4c8130c29 0x204430a47eb901e 0x185640686148fdf) (w 0x1cf23f8c8370e79 0x20cc39e47fd9076 0x203e41c873c901b 0x1f1a39ec82f0e79)) (q (w 0x20c43c047c79062 0x1e7e418879e8f03 0x1ffa3eec8310fb9 0x20c440f47ff9062) (w 0x1d7e418875e9023 0x18523e0c8310f81 0x20c439e46159062 0x1dd641a87748e7b))))) (q (q (q (q (w 0x205a3cbc8350f2d 0x20d43ac4813906a 0x1eae41a87aa8eb3 0x1faa3e1c8350f85) (w 0x20d440647eb906a 0x1db6416876c901b 0x1e8a3ccc82d0f31 0x20b43eb47a3905a)) (q (w 0x1f8641687e08faf 0x20923d6c82d0f59 0x209c3de4817904e 0x1f8e41387e28f7b) (w 0x9fa008c8270021 0x20243b7427f904e 0x1de640487788edf 0x1f623bfc8090efd))) (q (q (w 0x20243f247d99012 0x1fe640487f88fcb 0x1d82403c809100d 0x20243e247619012) (w 0x1f3e3e887ce8f8b 0x1ea23cec7d10f39 0x1f443b847a98fa2 0x1f4648f801c8ee3)) (q (w 0x72269c4d30039 0x10a400e442d885a 0x2026444801c8853 0x7240fc91d0039) (w 0x10ac00e441f883e 0x10be217801c8857 0x72266c4cd0039 0x229400e44d989b2)))) (q (q (q (w 0x209e489801c904b 0x72416c9030039 0x23b400e482f920e 0x20ce491801c9063) (w 0x7241ac90b0039 0x245c00e483791ae 0x20ee435801c9073 0x72435c90f0039)) (q (w 0x212c00e4889917e 0x6e00d84dc803b 0x137200ac01509b9 0xe044f540198032) (w 0x1fa60f487e889bb 0x18523f7c1e90fdd 0x7a43f5461583d2 0x212e38e8ac48fd7))) (q (q (w 0x2cfa452ca6106dd 0xe1c4f7440d881a 0x235e39c8ae6917f 0x18a2476c1f31569) (w 0x27c419d490383e6 0xc84511490783e6 0x4cc214490b8646 0x1cdc32d490f827a)) (q (w 0x1d0248bc2371227 0x1d1248ec71b0d32 0xcf248fc6ad0556 0x280c4f44923863e) (w 0x27be1de840893d7 0x12ca4f8c10f0b05 0x276a530c55b0ce6 0x189c340829109d2)))))) (q (q (q (q (q (w 0x11744654ab58c4a 0x117c5284ac59182 0x163e2c7858d0ae2 0xd32573c2f1080d) (w 0x2cfe38e832b040e 0x181248fc91f0e81 0xfac4fd4b458a96 0x25fc136826b06e2)) (q (w 0x8dc39986b90cd2 0x1cbc35c874c87d7 0x2d1e39889ae92ff 0x106a5a4c1f30675) (w 0x103659e840d07ce 0x105c17f830b15f9 0xf8420d4afd883a 0x2bf459e82ff1697))) (q (q (w 0x10362068416969b 0x29225a7c31d06c1 0xf41a44b518392 0x85610a832d007b) (w 0x105c42582c3050e 0x28825a9c351083a 0x16125aac56d0ad6 0x14d424b4b578206)) (q (w 0x2d6e081815e96b3 0x189a5aec5310bfd 0x3c437e834703d6 0x1ab25afc5850afe) (w 0x1945aa4b61854e 0x2d8627e8b6096c7 0x1c443a187450692 0x2d9e508833c96cb)))) (q (q (q (w 0x2da610d82211445 0x1a3c5b5c6af0dad 0x2d945b6c7430e9a 0x101c20483d30766) (w 0x1b2c38e81c905da 0xf2c38e8b5296cb 0x14ec0ea884e96a7 0x2d4c57a81b70bfe)) (q (w 0x92c5b288f10796 0xd2a5b2c93f0e3a 0xa1a10ac32d042a 0x2942185c30b05fe) (w 0x11c42d14b6f823a 0x14ac29884c896e3 0x2dd607f815e96e7 0x4ba5bbc21f1649))) (q (q (w 0x1b725bcc0110f0e 0x9625bdc5ff13a6 0x1d2a5bec15d06b6 0x1d0c34786d70d5e) (w 0x2db25bfc71d0e62 0xc945114b818e62 0x2e0e12b835f03ea 0xb545c2c3e90831)) (q (w 0x2dfc59b81d5170f 0xf4c5b64b7f8d96 0x1ce40e482ed080e 0x53c5bf839511e2) (w 0x24d45b2871d0496 0x2db6176840896cb 0xecc1e588f1037a 0x2d542c04b6596ca))))) (q (q (q (q (w 0x2dfe2fa852b0a62 0x2e26036806502ae 0x2e2e34086830dad 0x2e360f281e304a9) (w 0x160a5c7c1030b01 0x2e4621284210206 0x2de25c9c0110f0d 0x1b45b14b958096)) (q (w 0x175c081815f0b02 0x5445a7834e972f 0x206c34b4b4f81e2 0x4843b24b998f8a) (w 0x57408380f71737 0x3dc0ac4b9d82be 0x1943b24b9f823a 0x2e765cf8b9d00da))) (q (q (w 0x4745d0c32706c1 0x2e961f183729747 0x1ce4195837b0296 0x2ea60788582974f) (w 0x9525d5c5cf0afd 0x1cc43a74bad845a 0x2ec657586dc975f 0x282a5d9c3d3175d)) (q (w 0x17fc36e8bb58b9a 0x24445758622976f 0x2e025dcc421084e 0xbc2c24b818e3a) (w 0x7ac10e8b4f16fe 0x17d45c4825b04b2 0x17d638e8bb91762 0xd645a7c61f0e05)))) (q (q (q (w 0x2dfe0ae825b04b2 0x93c31286930f65 0xd7437f83250432 0x1940a9876106c2) (w 0x16fc083844316fe 0x15ac2fd85810afe 0x14c43ed8b730b9e 0x17d45db8b9d0a6a)) (q (w 0x1c745dc87271746 0x2e061f48b808beb 0x17d45c4c3d30ea1 0x1d0c34786d70d5e) (w 0xdec53245f58e3a 0xa9c2fa88dd1763 0x1d0c3a284fd0d5a 0x1b2c5c68b8b1702))) (q (q (w 0x1ab22facb650e3a 0x1c041b04b8189fa 0x1b5c30d8702976f 0x1d4c1a586af063a) (w 0x15fc2df80f10886 0x2dcc2e785fb0b02 0x14d45ce8b550fb6 0x189a5dcc5310a56)) (q (w 0x109c488858315c2 0x2ee2570c4250842 0xc741b083d30e22 0x2dfc1a5806502a6) (w 0x16fc07881070886 0x15ac2fd85810afe 0x2e743ed8b730b9e 0xd4c393839515c2)))))))) (q (q (q (q (q (q (q (w 0x14c429a824b029e 0x2dfe0f5834e95c3 0x189c1958bb981e2 0x109c48888d50b06) (w 0x2e5a5ddc4250842 0x2dec5dd852b0a62 0x17ea5ddc1bd0e3a 0x2b845dd4bbd8b9e)) (q (w 0x17d438e81bd16f6 0x17d65b28b8b171a 0x2e52570c5d516b9 0x57412c80f301fe) (w 0x7d42204b5d82be 0x10225cac6230c4a 0x3cc0ac4bbb877e 0x1d6c3d74bbf823a))) (q (q (w 0x101c1ea83d716fa 0x2efc5c68409077e 0x2f0610f86468eb7 0x25d25e1c4fd0e89) (w 0x3cc3b04bc588da 0x2e5c29585fe978f 0x20c25e4cae10bae 0x2f2e00a80190036)) (q (w 0x2e2c4758bc916c9 0x6f41d98409171a 0x125a2fac5f50796 0xd8a5e4c079086e) (w 0x17342c04bcd843a 0x2f4634786d4979f 0xdca5e9c37b0825 0xf8c5e94bd586f6)))) (q (q (q (w 0x2f5e2eb85fe97a7 0x78c0f486251125 0x2f6e57a85fe97b3 0x2f7634785130da9) (w 0x15fc5efcbb50c45 0x109421084271222 0x2d1c47d8b9697c3 0x14ac29886d317b2)) (q (w 0xbb438e8be117b6 0x2f6e0de8b650bea 0x7541768b8711e5 0xbbc5ed88f310a2) (w 0x2d8a5c3c5f505da 0x161401084eb0a56 0x6842ff815f0b02 0x221447d85d70206))) (q (q (w 0x2e1c1d983cb11d6 0x17d41768b65037a 0x2d8e0908b6e8beb 0x2e6a5b2c149138d) (w 0x57c5df815d01fe 0x2e1e081815896df 0xe6c1ec827f0f99 0x1894309822c9737)) (q (w 0x2f6e391899c977f 0x1c0a5f0c6d30bfd 0x1cc43a94be3864a 0x1094210857e97cb) (w 0x794025875497cf 0x3dc310815d04ae 0x16042bf8073020e 0x1f043fc856b0a82))))) (q (q (q (q (w 0x142434a88151036 0x2f9c2ff85fb09ca 0xa440de881b8d02 0x9ec17b4be9890a) (w 0xf7c5d74beb84ea 0x57a5f6c7430d42 0x7ac129834f01e2 0x1a144728ab50656)) (q (w 0x1f0c5ce827d04f6 0x2dfa13dc7f50ff6 0x12c46982570656 0x3dc2648765173a) (w 0x57c0ae88fb01e2 0x9ec2a0807305d6 0xd3c195839484f7 0x12c12b4b7f868e))) (q (q (w 0x6825f7c06502ba 0x1f0c13a80a30206 0x1dd62a087f50eea 0x1dd25f8c07316b5) (w 0x2fc45f3827b0766 0x1dd61f88bae84f7 0x2d1c13d84c7172d 0x6f42ff85fb0a12)) (q (w 0x2f642428be70e3a 0x2fa451a843f087a 0x205434a427b8bea 0xa442728b978f82) (w 0x15ac5264be98d02 0x2f9c1488be91036 0x206e2ff85fb0a12 0x1fec5ce877514bd)))) (q (q (q (w 0x2d1c52282eb0a82 0x17fc2fd8509087a 0x28d421b8be717b2 0x17d413d81bd1036) (w 0x206e036825684f7 0xa445cbc681172d 0xbdc3af87b697e7 0x15043e087f28f6f)) (q (w 0x1f0c2138b9497eb 0x2fde2a087f50faa 0x1bfc5fcc24d06bd 0x1a525fdc6230c52) (w 0x1d943ed4bfd8522 0x2ffe210802d0882 0x3006195837b0695 0x2ff45fb86851729))) (q (q (w 0x15043fa87d51026 0x300e35c874a97ef 0x23a44718c058e6a 0x30261f8874e980f) (w 0x184c603c775180d 0x204c5fe8b951817 0x14242a087f50faa 0x302c3114c0d890a)) (q (w 0x302e60684e109ca 0x30360ae825106c5 0x18a4607c02d02bd 0x4843ac81f500da) (w 0x2e5437f8c0d023a 0x1f544098bfd17b2 0x15045fb87f5098a 0x20042f54b958e4e)))))) (q (q (q (q (q (w 0x4740908bf78eb2 0x2f6437f81f5181a 0x138427286230c52 0x1c9c5ca84b90976) (w 0x302e24285091816 0x2d1c60582eb11e1 0x17ec2ff827b0bea 0x2fb44744c0b837a)) (q (w 0x1c745d38c0d91ce 0x108452c4c118796 0x1ef45f54c138846 0x1ef62f5899f100a) (w 0x189438181eb1501 0xa3c146819e9503 0x187c12b82b105ee 0x2fae21d87590f72))) (q (q (w 0x7d423587650fcd 0x184c5f5862914b2 0x16f42e085bf1502 0x2bac5ec8c130f7a) (w 0x57407880d70242 0x14245ca807902be 0x1c9c1e583f50e3a 0x13945d98bfa8f7b)) (q (w 0x1c9c3de8beb89c2 0x24c45f647bd9822 0x1ef405e85371672 0x1c742fd85ff0796) (w 0x2ce634286248f7b 0x2fee175853711dd 0x2fbc026862114b1 0x1a5440a8781025e)))) (q (q (q (w 0x5740af80d70522 0x10ec5c9478180f2 0x304c5f78629025e 0x1e40ae815f01ae) (w 0x1a2c1658a24825f 0x30465d984029727 0x7ac5bf8c158766 0x1e045ec88f1025e)) (q (w 0x1e4296815f01e2 0x17d4125814f124a 0x2fac5ca412f8e3a 0x22145b747818e4e) (w 0x1d540f3870296df 0x11ac52c843b0c36 0x2dbc16b86b516ee 0x16f42df87dd1022))) (q (q (w 0x1a545cb8815103a 0x35c60985090522 0x1e40ae812102be 0x1ae45bb88f896df) (w 0x23fc398874b0d5e 0x188c21d8758972b 0x267c2f586851002 0x1d841db87b297d7)) (q (w 0x18a41ad843b0806 0x1eca60bc0d704ae 0x7d45c1876107aa 0x2fac2638c17049a) (w 0x2f645ca82d705c2 0x57406b812116de 0x1e42968c1302be 0x2fec09787270f02))))) (q (q (q (q (w 0x9ec2fa8c0b0f7a 0x6f42ff85fb0a12 0x9ee37f8646825f 0x1e0615982b106b9) (w 0x1c0a3dec2b306bd 0x78c12b4b6f8c26 0x7545c24b8383ca 0x2b7656e8540970b)) (q (w 0x2c925fdc04d0c8d 0xd3a605c2b50562 0x41c0af4c178796 0x184c3124c1980da) (w 0x161421e8b549837 0xd1a60ecbe70b02 0xf2c5f64c1f8796 0x144c3214bed8e3a))) (q (q (w 0x303a611c50d1843 0x35c3b24c0f80da 0x94c0fa815f02ba 0x1c741e58c00984b) (w 0x2fee0258bfa984f 0x1102614c77511a5 0xf4c1af4c2b89c2 0x30be1d283d8985b)) (q (w 0x188a618c6b90ddd 0x1e412b4c338c26 0x1d54612881a986b 0xd3a40dc815103a) (w 0x2992612c71d144a 0x30de1bd871d0796 0x234c38e83cb1819 0x30ee10b82569873)))) (q (q (q (w 0x9cc61ec4ed172d 0x18a261fcab50c4a 0x2942620c4e709da 0xde2621c7ed01e6) (w 0x1a841ef4c458296 0x31262768bf2988f 0x1a045fe87b51039 0x31364d288fa9897)) (q (w 0x2ffa627c5b7133d 0x2e9c6144bff8afa 0x13b43114c519872 0x17442ec84c898a7) (w 0x57408e81210eca 0x2ffe0798bfe98ab 0x2e5462bc5cd1349 0x17d40978c510e4e))) (q (q (w 0x31462388656972b 0x2fea62cc6b90cce 0x301c62dc7230c26 0x7d42fa80d716f2) (w 0x724129815d02be 0x1a1461f4c5d972a 0x30fe62085b7189e 0x18a45fe80f31035)) (q (w 0x56403c825117fe 0x206e6208bef02ba 0x30ac34285cf0f85 0x204c5fe86290c4a) (w 0x31042a087f50faa 0x1e845fe8bbe8fab 0x35c3b28759103a 0x17f2627c25702be))))))) (q (q (q (q (q (q (w 0x2cba3eacc3f0faa 0xecc2014b2f8e46 0x301a62fc3d3187f 0x318e2868c61965e) (w 0x318c2fe850718c1 0x313c03c82510faa 0xb5c40d8c4117de 0x8b23eac1c905d6)) (q (w 0x2ff430988150f3e 0x303c12b86290c4e 0x2fbc62087d500da 0x72409785f518ba) (w 0xd1a3eacb9505ae 0x94c0af80f1182a 0xedc2014c0f83d6 0x1a143d983d5182b))) (q (q (w 0x1d8440e8bfd0c4a 0x310417082d70eca 0x2dd60368b74989f 0x2fbc40d811d189e) (w 0x1f541a98395181e 0x4bc2fa824b029e 0xe565ca81c907ea 0x1f5638e868f0e81)) (q (w 0x1f54311481b97b2 0x206c1ca8421084e 0x1252097c12f0b9a 0x1a0459c439580f2) (w 0x206e1958bd48fab 0x2ce62f585410bf9 0x57a5cac0410851 0x1945464bd580f2)))) (q (q (q (w 0x4bc2eb8938981f 0x31760158256989f 0x37607b80dd0b01 0x1d843cc81ff17dd) (w 0x2d6a630c7b30f5e 0x224c06e8b7900ca 0x2e1c0e48c191222 0x15ac2f540dd8392)) (q (w 0xe7c10f87e90e06 0xf54192840306be 0x2e7c5ce8c611016 0x24e460c80dd0e4e) (w 0xb842fd85ff0a12 0x256c19b81c905ae 0x209a06ec9111126 0x2d6e00a801b0032))) (q (q (w 0x313c06e8b4711ed 0x2fbc5df40dd825e 0x1e940f7829904aa 0x2e343e487cd0f56) (w 0x101c204839b07b6 0x7d4036825a825f 0x2e7e3918b24973b 0x101c15e82b7180e)) (q (w 0xd8a097c93d025e 0x2ffc0ac4bbf849e 0x9543148c4106b6 0x303c5c681ef0532) (w 0x202c25f8b3897df 0x17443ad85d90fe6 0x24f45f7875f0f6a 0x2df41eb807900e6))))) (q (q (q (q (w 0x101c1cd8b8d025e 0x3742fa85d70812 0x2ce639c881a825f 0x2fbe39886b90cb9) (w 0x4bc2e689a511e1 0x236a097c1bd0bae 0x24f4478875b0eea 0x28c0cf475b920a)) (q (w 0x1d9426487770b82 0x14b4293853714a2 0x17ec02580d703de 0x2e7412d82590bfe) (w 0x2ffe03c815d02be 0x1d6a5e5c8fd1795 0x47446d475b81ba 0x139451a4c078eb2))) (q (q (w 0x1fdc2a04c4f89c2 0x15b4032807314a2 0x313c081858102be 0x2f9c2ff85fb0a12) (w 0x31862fa8b8d1832 0x124c08d84550b35 0x1e421b85b302ba 0x17b40a78c61090a)) (q (w 0x2b72630c12f01ba 0xd8256ecc2b09c2 0x36461c87271766 0x1fd43ac8c0702b2) (w 0x2fda603c5090a82 0x1bcc1278363023a 0x139431186290dfe 0x1945c68c070976)))) (q (q (q (w 0x2e74284807315ba 0x1a0434286228de7 0xfd43798c0c97ef 0x1a52379cba70e3a) (w 0x15040f787f51026 0x109c25c86230c4e 0x12e41e586f28973 0x14245ce807315ba)) (q (w 0xd3c38889ae8973 0x7ac0af80f10e3a 0x17ec25c83cb04b6 0x16f454044b98bfe) (w 0x13243d783b3073e 0x14b42fd850917fe 0x96c0f780f10bfe 0x57c06b8a510eca))) (q (q (w 0x1e412c815d0096 0x15065c68b9d1826 0x187c2a084c717d5 0x87c10c846b14b2) (w 0x1d643ef8b5d0e4e 0x20542fd85090d2a 0x12c0af80d70eaa 0x2e34609825902ba)) (q (w 0x7bc2ff852d173a 0x12e438e807904b6 0x4bc06e85f50eb6 0x12e635f874a825f) (w 0xf3c2a0c6a10e85 0x318409746f38e3a 0x1d6e10a8286825f 0x10aa097c1bd025d)))))) (q (q (q (q (q (w 0x2ecc20347f58036 0x23dc06e81c91027 0x25745f640dd825e 0x1f843f64a8192be) (w 0x2a0406e4add88d6 0x168a06ec5f5025e 0x1bc2097c75306da 0x15fa540c419188e)) (q (w 0x1345bc8b5518aa 0x10dc293852d0926 0x57c06b8c191792 0x101a5aec07902ba) (w 0x208c35a82d7057a 0x2cbc28784670fc2 0x2374607821f16ee 0x1c843978733128e))) (q (q (w 0x1d2c3608a2497d7 0x1eca5ffc9a317db 0x2dda603c2d705c2 0x23744a38c0d8e4e) (w 0x1d2c50186af0d72 0x1bcc609c94b0e9e 0x253449a8b5d17d6 0x2524484888f0bea)) (q (w 0x2d7606e894511e6 0x251a5f5c73315a5 0x1d4439786af16ee 0x20d2609c7271826) (w 0x252c00d80150032 0x2fac60988dc9857 0x25344a586f307be 0x3742fa8b5d128a)))) (q (q (q (w 0x1f341ed40dd837a 0x168c38986568beb 0x1f3633384710d72 0x1f341b6c36d0ea5) (w 0x11c439a86b917de 0x2d76501874e8f9b 0x15ac2bf4bef8de6 0x1d6e512875a9827)) (q (w 0x1d3261cc3df0e9d 0x124a623c30d07be 0x199c3e64c558876 0x31864c185988f9b) (w 0xc5c2af81d51501 0x2ddc28786469503 0x2dde10f872b0c26 0x2a6a631c5090bf5))) (q (q (w 0x1bcc5d7874b059e 0x319e0a6824698cb 0x31a61438a250a81 0x17aa635c3f30e9d) (w 0x15ac5d54c6d8b6e 0x31be0a589b49757 0x2bca638c51d0ea5 0xc041434af383aa)) (q (w 0x1a2c3a54c73861a 0x31de37983de98eb 0x168a63ccc730829 0x196a63dc11b08aa) (w 0x1fd263ec5a30e26 0x2f023fac46d08e6 0x644194c7f8e56 0x12d2640c9690036))))) (q (q (q (q (w 0x32162a98c838892 0x12c2643c4710b35 0x90a644c9f908a6 0x90e32d86570596) (w 0x12aa642c0911909 0x12aa645c4b3006e 0xf41a54c8d88a6 0x323e10f8254807b)) (q (w 0x324627984f10e91 0x1d2c649c2cf0d91 0xecc5754c95975e 0x11cc0a6859a992f) (w 0x326e2bb842c9933 0x327618180b1019d 0x1b0464fc3f30e99 0x31e610a8c789943))) (q (q (w 0x149c247850d0bf9 0x32963c084069947 0x329e0f281e706c5 0x2412654cc0b080d) (w 0x308c2fe4cab97ce 0x32b602784669847 0xd7a631cc630bfd 0x32be39583d7044a)) (q (w 0x2d8c658c22706c5 0x32ce3d987af0ec2 0x142e28585070c85 0x208435a4c239846) (w 0x10842478900996b 0x1ae43754cb78846 0x102265dc6691973 0x8bc1b842e785ce)))) (q (q (q (w 0x32fe14b81fa997b 0x161262cc73118b1 0x32ca660c43f020e 0x3ac2bd4cb38e56) (w 0x443c3812a9987 0x34401880a6998b 0x70c5424031819e 0x33262a2860c998f)) (q (w 0x6cc0d882cd0175 0x13fc05340bb8a8a 0x32c068829f0072 0x25408a8176859b) (w 0xd4638e83509997 0x27a666c2a70e85 0x5c40ba8119002e 0x1ccc2064ccf95e2))) (q (q (w 0x31cc5a5440d87ca 0x2be657c83c5167a 0x311a58cc7371631 0x124a5a5c72f0d72) (w 0x4ec2ce4cd1886e 0x1a6c3784cd38b4e 0x184c347862299ab 0x33660a0859c99af)) (q (w 0x2cf420a86e30e85 0x17f2371c74d0d82 0x28342cf4cdb8a6a 0x2242164cdd8282) (w 0x338629d85fe99bf 0x73c671c13702e9 0x11643214ce58106 0x1440bb4ce78d62))))))))) (q (q (q (q (q (q (q (q (w 0x2c4431b4ce982e2 0x1d543e9844299d7 0x18ee31d875299db 0x2622677c11b1615) (w 0x2b8c4b54cf181e2 0x2b8e30b863292d7 0x25ba58fc2cf163d 0x31dc3714cf38e52)) (q (w 0x2d5e21b8b568dc7 0x33d635782d50dad 0x2e5a67bc1090b01 0x48c3b24cf9852e) (w 0x1fb4264858f023e 0x33ee3cc87ec8b1f 0x1bc267eca4f095d 0x7845a64cff8ab6))) (q (q (w 0x340617886da969b 0x1612681c7670b05 0x178c2fd4d05886e 0x34262ad860c9a0f) (w 0x16f42c04d0b8b4a 0x79c1af45bd8b6e 0x108c5434d0d83ca 0xd82687c725084a)) (q (w 0x562688c31f0e4e 0x7240ac4d138202 0x345e2eb85849a2b 0x1b043a84d198206) (w 0x1d4416881b49a37 0x347e51f89049a3b 0x268445e4d21884a 0x160a690c5c71a42)))) (q (q (q (w 0x43c691c421084a 0x2414693c8bd1a4b 0x3484695c71d1a53 0x14942d58cb69a43) (w 0x77c2e3860b0c12 0x2412690cd21121a 0x34be4348d2d9722 0x16943024d219a42)) (q (w 0x108c5384d318ab6 0x175c6554a718842 0x188a69ac9051a67 0x1a6448884270842) (w 0x34de2e387410d1e 0x202c48485e90b15 0xf5417487b5175e 0x100c20483d307ae))) (q (q (w 0x109425f84230766 0x1d142628919110e 0x34dc49087270b8e 0x6442c1480b9a6a) (w 0x1084212890517ce 0x34e62b0860a9a6f 0x23546958d371015 0x195a405cd2111d6)) (q (w 0x348639786c308de 0x34ae1c58209068d 0x2f8a601c72f1805 0x34d44864be3873e) (w 0x34ee073898a9a6f 0x181c03185250921 0x108c0e9813b02de 0x2ea448085a70842))))) (q (q (q (q (w 0x34f64828421084a 0x1684303854f0029 0x246c20f85a70276 0x350639a8c509a7f) (w 0x169c69f80ed1a75 0x164269dc1d31a7a 0x124a69ec4250846 0x34fe210842300c6)) (q (w 0x17a43818807101d 0x64420183d506ae 0x12fc4ff8cab0332 0x13142138421084a) (w 0x162c6a1c9050e4e 0x17b439384250846 0x34ec48487271a7a 0x235440588eb1a6e))) (q (q (w 0x34ee2e68caa9017 0x107a69ec6bf0ea1 0xcf26a2c01b002a 0x35260878d47877a) (w 0x34ec4054d4b863e 0x35362e68be69017 0x146e306851b0369 0x124a6a7cd3f1201)) (q (w 0x290a6a8c4210846 0x16b26a9c4270842 0x175c4864d558c16 0x35546acc5a71aaf) (w 0x149403b884903b6 0x108c242848f0926 0x355665589050842 0x24046adc5ab1aad)))) (q (q (q (w 0x35564828cab1aaa 0x18c24885250c15 0x16440ef811b02da 0x109421189090b5a) (w 0x356c6ac89010842 0x2414655858301e2 0xe343938421084a 0x5da248cd551146)) (q (w 0x355620f81d1012a 0x24140ef8d331219 0x39c6aa8d4e9a67 0x2422073c17102ee) (w 0x108c08d813b0b22 0x35563938d4f884a 0x2f024e0c7351381 0x349a5e0c4270846))) (q (q (w 0x241424880e70712 0x202c46a8d3b1a66 0x108421289051752 0x202e331824281cf) (w 0x3232693cb2f1229 0xf343a14c8d9916 0x26426acc6a70e36 0x34ba6adc31f077a)) (q (w 0x324400a40e781ce 0x324625a84b10a2e 0x2a8621284231541 0x6d250cc1cf1431) (w 0x25c0b64d5d87e6 0x1cac5e04d5f839e 0x358e17584069ac3 0x1d3a6b2c6af0c85)))))) (q (q (q (q (q (w 0x75c3064d67875e 0x166402e859c9ad3 0x35ae23c859a80bb 0x35b62ef80190292) (w 0x5726b7c6990c65 0x324c3a74d7180ea 0x3c419e4d738e96 0x10945d4816e9aeb)) (q (w 0xc7c3814d778842 0x35ee0c88caa9af3 0x2dc0e981371ab9 0x43c45e891b144a) (w 0x22f438e8745120a 0x343c4348d4d021e 0x24142c1890d120a 0x23540738421084a))) (q (q (w 0x17244c54d4d9a6a 0x74c6b686089afb 0x18226b6c5a71236 0x35f46b64d7f83be) (w 0x242469785a7027e 0x34d448680e71a9a 0x34be0dd840281cf 0x46c09f8aa11211)) (q (w 0x124669d84909a9b 0x108c5238d431541 0x24142d389090bda 0x34b4434849111d6) (w 0x8241a6449191aa 0x35b6039815e9a87 0x12442ad81d30c1d 0x183c2928cb69afb)))) (q (q (q (w 0x35f62488d7d03a6 0x35f45c8cb9110d1 0x7743074d7d920a 0x35844514d819092) (w 0x2f044514d61922a 0x15dc0774bc1922a 0x3be09a8113065e 0x108c54381d310d1)) (q (w 0x34ec6be4a87884a 0x246c00c8d449a77 0x35f616186ec9a8b 0x271a6b5c13f1ad5) (w 0x19c46b049c7827e 0x3c40b74d618cc6 0x160c5438d4d1b07 0x2243938421084a))) (q (q (w 0x353648289c71212 0x2f0633186711781 0x36162a28d610969 0x172a6b0cd6111a9) (w 0x39c6c3c5750bba 0x23542488d851a8a 0x15e439787189b13 0x18dc108841f065e)) (q (w 0x12c46c484830c2e 0x361438f8d451ac2 0x15e646a84911a9a 0x15e42a78bc10969) (w 0x15e624888d50e4e 0x2a1c0b7811b1541 0x107c08980ef1212 0x1c9c07385790896))))) (q (q (q (q (w 0x15e646a84911a9a 0x173408d80bb0c0d 0x24246558a871542 0x26404a841f01de) (w 0x1c9c0738d4d0af2 0x18da05dc49111aa 0x2ec5c845798c2e 0x348c48240bb920a)) (q (w 0x35540b74a8781e2 0x23ac6bd84089543 0x24241c483b313fe 0xcbc077834d069e) (w 0x228c424841f05de 0x27404c8089012a 0x108431381eb1542 0x1c7448280e7084e))) (q (q (w 0x248424881d311aa 0x2a1c05d89111a76 0x360205dc9051722 0x32dc2e685250a72) (w 0x248424889011956 0x34b443480bb1a76 0x39e38d8b048177 0x12b205dc0bb1a51)) (q (w 0x15d402e40ef812a 0x235617686da8923 0x1bba550c5771381 0x70c2014b058a8e) (w 0x2f0604484d29723 0xd8a05dc0bb1a6d 0x34944824d238236 0x2b3c5e084b09a5b)))) (q (q (q (w 0x2ec48d87f51a8a 0x2f062ba859c959f 0x2ec0a08739159e 0x235c10289ea959f) (w 0x235e05d81411236 0x2b9c12383d306f1 0x23ac10981cb0502 0x235c1c1837f070a)) (q (w 0x18d420f83330aee 0x11c44908849121a 0x154c2a784f308e6 0x50425a84b10aa2) (w 0x235e56780bb0e72 0x107c567c5771315 0x2ec0a088d70112 0x34ee5e08d4491af))) (q (q (w 0x353605d87390a9e 0x24846aac1cb15cd 0x358664285511092 0x35ee05d87391781) (w 0xde41d9870b1921 0x2ca41e981cb0812 0x32142a88d611092 0x191c10b8d7b1a8a)) (q (w 0xe0c1c288eb1146 0x1ce4213891b0846 0x243423889150e46 0x12d425885171a9a) (w 0x321605d8141012a 0x5cc0788d171209 0x145c6a6890d190a 0x235c04a84b50962))))))) (q (q (q (q (q (q (w 0x235e05d81410842 0x844642c9f11179 0x11e431b8905083e 0x166c38487130aee) (w 0x50421084250b3a 0x50469d80bb0e72 0x18c2648c0bb0e72 0x167434d87090e26)) (q (w 0x5046488a711242 0x235c48080bb0e72 0x3c44fb81729923 0x21242c1807713e2) (w 0x24346a88d7703ba 0xd4c21084251922 0x240405d8141120a 0x1c6c3184c9191ae))) (q (q (w 0x2ea65d481729a2f 0x14c31b8035083d 0xdbc38587150666 0x324269dc0bb06e6) (w 0x235e46b89011a7e 0x324605d837f1a51 0x2902694c55b0969 0x1c540b9863701e2)) (q (w 0x26d469d831d0e16 0x164408d873307e2 0x324405d84250846 0x235e46b89090e4a) (w 0x22f4520cb430175 0x2240ba48d791ae 0x2ea269fc13d1a77 0x10842128d5100c6)))) (q (q (q (w 0x2ec0a08ba9920a 0x5cc2528cdc9a8b 0x160c32380f1042e 0x109c21084250846) (w 0x1c8c05d81410e72 0x24044828663122a 0x212266ec8d71a8a 0x2641e988eb15ce)) (q (w 0x5cc1b781b71a66 0x3c408d821702e2 0x24142c185910c8e 0x19b43318921122a) (w 0x109c21084250846 0x242439288d70176 0x2ea448048d799ba 0x24243928aaf11ae))) (q (q (w 0x235e212842319ba 0x50448487250b21 0x10942118ba98236 0x1a3c36e4cdd8176) (w 0x235e64888d69a8b 0x2ec48d8a031149 0x345e1538d16914b 0x1a746a6ca711241)) (q (w 0x185c4528d170c6a 0x19641b38bae9a2f 0x345c53889210d72 0x185c3908cdd0176) (w 0x16a44808723122a 0x1c9448485a7121a 0x19846a64cdd91ae 0x16a4486890119ba))))) (q (q (q (q (w 0x1c8c48489150b4e 0x4aa66ec8d70e4a 0x3425f85e90f0a 0x2ec1a984c5001e) (w 0x108c007c5910b16 0x242466e814f084a 0x12fe46b890d0b4e 0x10945208d1f1179)) (q (w 0x3c40b644bf897e 0x1316424858303ba 0x1e9a3c2c73906f1 0x2be246bc07b0ede) (w 0x3c4844a418706 0x109421185ed0b4e 0x2474490400f829e 0x3c4864cdd94e2))) (q (q (w 0x3e65585cd19ba 0x2a5266ec2b90d69 0x8dc6934d178e66 0x8dc1ba4d1f842e) (w 0x353638e834c9a4f 0x1084543862703d6 0xcac25f8911084e 0x2ec69688bd06fe)) (q (w 0xdc01f8172897f 0x2ec2118d1e950f 0x34b618e833c9a3f 0x1d226b0c7250b15) (w 0x2294151857f0b9a 0x18bc4828421084a 0x2ec48784bf0c5a 0x1dc262462d897e)))) (q (q (q (w 0x10842128d5100c6 0x1d7445244c5920a 0x12fc487862f8c2e 0x2432316c0bb0c5a) (w 0x35de53888a5898a 0x12fc31680410c5d 0x2ec21284231752 0xcac38f834c8c5b)) (q (w 0x3c25389008c5f 0x1c8c25f817102da 0x66417583fe801f 0x355c0db81dd1092) (w 0xdbc69983d311d6 0x191c0788217001e 0x108c6a785830afe 0x2ec2138421084a))) (q (q (w 0xd32007c723120a 0x2ea638f82090226 0x3212699c09d02e9 0x109420f83331752) (w 0x228c48280bb0842 0x355e3168915001e 0x10413582170c8d 0x12fc2138423006e)) (q (w 0x245400788a30e46 0x8145014d7b8c5a 0x8d4043836f04d6 0x228c6bd890f1aae) (w 0x246c3168915001e 0x235a316c4bf0176 0x32dc35982290a72 0x1c8c6a886430c8e)))))) (q (q (q (q (q (w 0x19944908901122a 0x108c125866f0ce2 0xd4c213800d000e 0x36316814f0176) (w 0x24045388d4f1149 0x245433089210cc6 0x18b400688a3001e 0x24240a08d76914b)) (q (w 0x240449088a50e4a 0x3c48a86630cc2 0x2ec316800d1146 0x2a1c2d38d36801b) (w 0x3425f848508a2 0x2ec39289090282 0x18b62d48c86801f 0x24540a0800f1202))) (q (q (w 0x2ec39287231212 0x1812452cd4f001f 0x2a1c22984ef09ee 0x24342d588a5914a) (w 0x235e25f800d1a6a 0x229625f800d1149 0x24440b28d1f06e9 0xcac1a68705114a)) (q (w 0x114401f8a630176 0x243e25f800d11ae 0x10942118aaf02d9 0x114401f8037001e) (w 0x3e25f800d11ae 0x59448784c51145 0x242446b8901001e 0x109464288a50b4e)))) (q (q (q (w 0x2122007c9050842 0x99429b8921062a 0x240468f8cb714e2 0x24445318d531146) (w 0x3446b8451006e 0x3e007890d097e 0x3c45e832b1a99 0x235c2288a63007e)) (q (w 0x3625f80bb001a 0x32007c3a50801 0x1e8c116400d9922 0x11461d28402806f) (w 0x12fe39983f106f1 0x12fa262c37d0695 0x13e422948498e2e 0xd8a452c4ab1916))) (q (q (w 0x6c41748d7930a 0x240649f8019002a 0x243e0898115105d 0x166c2ce847b1935) (w 0x35c51149118e6a 0xd7c657836307aa 0x8241968348922b 0x272e17c89ca930b)) (q (w 0x1642531c73706e1 0x1542414a718ad2 0x2a1e25584b50a3a 0x1322557c72f0cad) (w 0x28da642c4ed0b6e 0x1cbc32e4a378e6e 0x84a648c6b9190f 0xae411442138082))))) (q (q (q (q (w 0x245a114c6430c8e 0x152429149178c2e 0x12540aa85fc8a47 0x3f408887648a93) (w 0x6400d883a9937 0x33a65bc87b002a 0x3845534d1f855a 0x60e1d78182954f)) (q (w 0x6269ac70f0e9d 0x2cea69bc5450a9e 0xeac1434b3b9406 0x35363a287410556) (w 0x32064b480151901 0x2b32485c90b0679 0x60c0d84d4f8e62 0x5c404c85ac9aa3))) (q (q (w 0xbc6624d5382da 0xcf41a0831f0646 0x199448b4cc58afa 0x4a45e681fc922f) (w 0x1ecc3d787610f32 0x35de2df87fc9aaf 0x35ee16885210d91 0x4a41b1804f0b21)) (q (w 0x361628384689b03 0x362607881cf02d9 0x21fa6c5c7c5101d 0xbc4176883f012e) (w 0x363e2b48b069b1b 0x36461a580e11011 0x794394845d0c8d 0x5042cf4d9383d2)))) (q (q (q (w 0x78c0f28c349b2b 0x365e1768b8c986b 0x10dc3134d999136 0x36761e989e89b37) (w 0x217a6c8c03d1b21 0x46c078816102b2 0x39c3ad4d9f836e 0x226459a8b210de6)) (q (w 0x92c3adc71d0656 0x36665f588851b32 0x191437986af1675 0x226c33388950e46) (w 0x2e3461a82ed1116 0x7946cc837f10be 0x2fac44281e91132 0x82459a83489b33))) (q (q (w 0xdf438e832b1132 0x226459a87429b43 0x224c312868f0e3a 0xdf40f481e31b42) (w 0x36666cc887f1b43 0x2cfe1be8115167d 0x368e08981151011 0x57a6d2cb031109)) (q (w 0x5626d3c1bb00c6 0x30d44454da98376 0x2b9611e8ae49b57 0x2214176875b1135) (w 0x309c6d0887f171a 0x367c064883e8eb7 0xcc42f81590372 0x8ec40481150072)))))))) (q (q (q (q (q (q (q (w 0xfbc1b882c90582 0x38408d832b01e2 0xce399875b1646 0x1bac449868f0c49) (w 0x20fc35e855f15ca 0xbb4175888b1136 0x78c5c68c3505aa 0x8ee44a873703d2)) (q (w 0x366432e84711b55 0x8f4019837f10be 0x368443f888f0e72 0x365c44242c98d8a) (w 0x19766d0887f06f6 0x1ad423387e11045 0x30d432386450a1e 0x9dc0f4800b03ca))) (q (q (w 0x21fc391837f10be 0x225432ec65d1b42 0x1bba164c0330592 0x1abc44d883f0abe) (w 0x191416a82ed05d6 0x1c940f481e5171a 0x366461a888b0eb7 0x217c1648da110fe)) (q (w 0xcc1bd888506fe 0xdfc442885f0476 0x21fc6cc803306f6 0x185c62c40339b42) (w 0x1cdc35c8a948477 0x15840ee80d08593 0x12242708bf49b3f 0x16042c285ff0ad6)))) (q (q (q (w 0x367c44885d70386 0xbb4175889b107e 0x19142878b03110a 0x223444a87230c8e) (w 0x3c46d1824100ae 0xb5444b888703d2 0x79412b8063171a 0xdd46d0887f03c6)) (q (w 0xd2a443c37f0656 0x221420183b30e3a 0x369244bc1b703b6 0x5b444b883f05d6) (w 0xcac1bb83d3110e 0x79412b8063171a 0xdfc6d0887f03c6 0x1052443c1390e66))) (q (q (w 0x21fc5c682d507ca 0x226453a837b1b42 0x157c65c48978066 0xbb43ad889b112a) (w 0xb546cc8897110a 0x20fc61a888b171a 0x95c443885f00e6 0x368443f81e303ca)) (q (w 0x196423a8aaa97eb 0x185c14386b90cae 0x225439b8bd90d3a 0x2214176875b1136) (w 0x22645fa868f112e 0x222c5c680331b32 0x21fc443885f186a 0x319c1b8475b9b42))))) (q (q (q (q (w 0x8ec44a865d06ee 0xcac44c869d1406 0x217c61a888b0066 0x1ce46d0887f110e) (w 0x1a3c5ec875b111e 0x206c0a6880886ef 0xa1c38c83dd0aee 0x2ec401e82a70c56)) (q (w 0xbb4442837b14ea 0x2f6438f83771136 0x2e34019832b1132 0x223c39c8da110fe) (w 0x36421bbc68f0eb6 0xa1c1ee881b029a 0x197634c8bd88c57 0x8ec44a87230c89))) (q (q (w 0x226c2af86eb0d5e 0x7a40f2888505da 0x83c315423b85aa 0x8ec1bd8a751762) (w 0x366419588990e3e 0x1ce40198da110fe 0x15742d284b48067 0x37431388910862)) (q (w 0x223c1bb80331126 0x1cc445883f0eb6 0x18c443885f186a 0x78c0f28b8d04ae) (w 0x368443f8d9903d2 0x8ee00a88088067 0x244428e8c651925 0x1cc42cd874b0e9e)))) (q (q (q (w 0xdde44c8013027e 0x262c28e85770475 0x5211dc8990b36 0x58c404860d0a32) (w 0x177c2ee823b026a 0x1d2c3a782cf1a9a 0x90a11dc8990e62 0x1c7411d462b8e6a)) (q (w 0x2ecc686423b86ee 0x28aa404c7270eb7 0x1d0c1a3834b054e 0x1d2c3a782cf144a) (w 0x368c398871d1132 0xd3211dc23b06ee 0x46c4cb43778e2e 0x206c0318b829037))) (q (q (w 0x223c396887f194e 0x221e01988830476 0x21c0e98da302e1 0x329a40dc11b1036) (w 0x206c01988830e5a 0x8ee11d888f110e 0x20fc0ee85610c19 0x365c5c6889b05d6)) (q (w 0xe2c1c4887f110a 0x1cbc3a7423b8476 0x364c1e988951037 0x1c9c2d5888b1a1a) (w 0x169c44780331106 0x494447423b8476 0x79c0f2880906c6 0x8ec42f87271013)))))) (q (q (q (q (q (w 0x1d7211dc0331106 0x1d6c4474887841e 0x1d6e01988830e4e 0x217c3ad812506c5) (w 0x79401988830e4e 0x1cbc3a6475b83ce 0x20ac3b8807c912f 0x95c5c686b505d6)) (q (w 0x364c322864708c6 0x226c4bf88951457 0xf4c5d7888f1b2e 0xe2443f88851a1a) (w 0x7943ad814f0716 0x7a40f1800b000a 0xcc441872704ee 0x140f28a2a8eb7))) (q (q (w 0x9dc0f481e30016 0x17f40e5883e800b 0x1972005c5250abe 0x19cc00586e70d1e) (w 0x364c35785891116 0x7a40f286450c8e 0x223c092800510fe 0x1b2c11d8891175e)) (q (w 0x220c393836307a6 0x160f381e50066 0x1054073831318f1 0x1d6c38e88990796) (w 0x2c00288848017 0x220c3938d0d07a6 0xf4c68640058066 0x1c9c002889512fe)))) (q (q (q (w 0x1052002c0331106 0x365c16a88850796 0x1444d875b171a 0x220c3938d0d07a6) (w 0x2f84204400b8066 0xf2c2e688850386 0x1a3c3a187410766 0x1c740f481e30c4a)) (q (w 0x8ec44880051136 0x8c46d18d5e83d3 0x36341788265107e 0x28940e1840905aa) (w 0x8ec44888990766 0x46c002889b0eb6 0x8240f381e506c6 0x2c43f81e91126))) (q (q (w 0x1601988830e4e 0x3c42e689891119 0x223c0028d2b0e8a 0x21fc1e9871d175e) (w 0x220c3938d0d0016 0x160f488930066 0xf2c20a89851395 0x7a44498005110a)) (q (w 0x34341e9800b10fe 0x220c393871d1132 0x217a002c75b0066 0x220c39380051012) (w 0xecc3a440058066 0x10242e6868f0017 0x14ec0e585ff0dba 0x185c628403385e2))))) (q (q (q (q (w 0x7a6357875083cb 0x357a11dc4f9089d 0x14dc2ff42778716 0x1c7c1e189848cbb) (w 0x6e40af46e7870e 0x202624385f68eb7 0x20fe09e808702d9 0x2c1242fc6af0da9)) (q (w 0x11d432d487f8d7e 0x149454348838472 0x222e1988370910b 0x78c0f3810f067d) (w 0x1644680051102 0x28f20f1c5ab1399 0xecc50541e78b9a 0x140415686ac9103))) (q (q (w 0x223e2d58aac911b 0x5c40b6809d0b59 0x224e0e986089123 0x2b2244ac6c11679) (w 0x2740b7489985f6 0x273639b8ae49137 0x28ae35787331515 0x1022543c2a10d59)) (q (w 0x11542584a8b8392 0x2ab61d98bb49557 0x28ca550c1351541 0x1042274ae58e4e) (w 0x27062d489c08083 0x21a2582c10f139d 0x109c3f7400d801a 0x1fa621387e88fdf)))) (q (q (q (w 0x1faa30ac4270c29 0x343c0064427884e 0x21a62d28b648fd7 0x2e12550c5a91541) (w 0x1a046424b83862e 0x261638f8984970b 0x20fa5c6c38b1751 0x1b4c5f4483f870a)) (q (w 0x271e2d489c69753 0x2fba5ccc6811731 0x1cc464a4bb58e66 0x2af63948abc97b3) (w 0x3602538c72514e1 0x1c746344be18e5a 0x4be398812e97d3 0x235a5aec73316b9))) (q (q (w 0xcbc5c648d78e5a 0x2fbe2718c4e971b 0x1b8a5fac73118c9 0x7cc4e746e38e3a) (w 0x30de1008c36986b 0x313e2e785d50991 0x2f1e00280ff178d 0x240a628c14b11a5)) (q (w 0x241e4838a4d155a 0xe6c06b8bfb1445 0x95419f833b0566 0x1cac18f8a3306c6) (w 0xcea511c005043e 0xc7c5118255051a 0x8c19f4a23843e 0xd4c05d831f1446))))))) (q (q (q (q (q (q (w 0x95c60686831447 0x1ad2556c613043e 0x208c34187af0d26 0x7e419f4c65800a) (w 0x31a60028cec98cf 0x2a6a5e7cbcf0e81 0x13dc0204c799942 0x15c408f85908083)) (q (w 0x3256394845d190b 0x1824305855b0b61 0x32e63998c08994f 0x33b61cd839d06bd) (w 0xacc539ca730c89 0x11743214d0d856a 0x56a6c0c6131a1f 0x25745ad4d8d824a))) (q (q (w 0x3646399871896b7 0x4626c9c6ff067d 0x28826cbc0170026 0x33cc2c5811f08c6) (w 0x20042f44a21800a 0x188a6ccc7c319e7 0x1bf421a8da18d22 0x1cc42ba85a29b47)) (q (w 0x49c19383629b4b 0x36b615c86b69b57 0x12526d7c38b1121 0x291e22b8a470a12) (w 0x7fa6d8c28b03fd 0x44c0b84db38f2a 0x49446b4db5826a 0x36e63628c869b6f)))) (q (q (q (w 0x36ee392872711b9 0x1cbc32f868b1595 0x14ec29b89329597 0x36fe39885a29b7b) (w 0x37061f1838106dd 0x370e15882b90db5 0x23b26e2c5450c15 0xa445cc4dc78212)) (q (w 0x13126e4c6d50db6 0x71417344c58656 0xd7c025812c85cf 0x1542cd4dcb86c2) (w 0x11c45664dcd80a2 0x75c0d84acd8e6a 0x373e3f384688363 0x522c9c3210b25))) (q (q (w 0x1d026e8c5570a9a 0x145b44dd38d4e 0x2ad60028ab496d3 0x423aac0050ea9) (w 0x143ac4011800a 0x2d560028b548eb3 0x29423b2c0050ec9 0x143b04a51800a)) (q (w 0x1ece00287b28ec3 0x1eba3dac0050f69 0x143af47af800a 0x1eae00287aa8ebf) (w 0x307213fc00504fd 0x145bc4c1d800a 0x276e00289da96f3 0x1eda603c005180d))))) (q (q (q (q (w 0x1462147b7800a 0x312e0028c4a9887 0x2d8a5cdc0051735 0x146594b63800a) (w 0x163e002858e9967 0x331248ac0051229 0x144854cc5800a 0x326e0028c9a9217)) (q (w 0x8aa002c0051aad 0x7926abc7610f4e 0x1d843d941e58cc6 0x25140f988aa9bab) (w 0x37663aa87689baf 0x1d843cd4ddb80fe 0x14d436d4ddd83fa 0x30742dd8d8a9bbf))) (q (q (w 0x644354d8b8e06 0x37864aa801b002a 0x301a6f1c7650991 0x3796201840907aa) (w 0xfd443089c313bd 0x1bcc43d8c389bcf 0x119460e886e9bd3 0xd3c0788b770c8e)) (q (w 0x87c60d81eb03ea 0x1ccc398886510e2 0x184c6f487110e42 0x31dc4bf8de710ee) (w 0x26942e6887910f6 0xf2c38e87430d1e 0x14d4514472190ea 0x15fc4b685311bcf)))) (q (q (q (w 0x43430c81b70bfe 0xb144c486ad0832 0x3443e86c90502 0x32dc2da887710f2) (w 0x39c390496d8ad2 0x25b443747218796 0xf2c65b85dd10e6 0x17824b6c4fd0b9a)) (q (w 0x1bfc3224de98bda 0x2ee42c04deb86c6 0x270c16a821f04aa 0x21cc0ec84170832) (w 0x1c741fa85691bd2 0x1c4427e85cd0796 0x1d0c4b684d510de 0x1ccc43283cb0e3a))) (q (q (w 0x1c844d2873110e2 0x1d4440d88770e9e 0x303443b472187d2 0x2ee6087886e92db) (w 0x15dc39c81450b39 0x37b60f9833e9bd3 0x1d0244ac8950e99 0x37c63a68def8e0a)) (q (w 0x166a6f9c37f1645 0x37726fac9110902 0x37de19d833d0056 0x37e615582a10831) (w 0xf424e4c7591391 0x17d2142c281050a 0xdf453245f584fe 0x17942f187ec9bf7)))))) (q (q (q (q (q (w 0x27ac1178a3a9bfb 0xdfc58e4a3b86de 0x280c3a94b1d822a 0x38063988c749bff) (w 0x349a701c4331bc5 0x4941b04d278e6e 0x294a702c31f0e5a 0x1c6c3a14e0783e6)) (q (w 0x85c32f4e098d12 0x38362e687469c17 0x195a707c6610cb1 0x1a34345865900be) (w 0x1fb43f084689c23 0x38560a083749c27 0x385e344871d0e85 0xd7a70cc21f04b1))) (q (q (w 0x1c8c70dc31f043e 0x17347038b5a9c3b 0x135c26887471c12 0x56a268c68909b6) (w 0x10c42c244db8212 0x381e345875096b7 0xdc26dbc21f1b6d 0x2c0c1958147048e)) (q (w 0x233c08484d0828f 0x24fa268ce17127e 0x239c1d98923021e 0x1d3438287330e86) (w 0x382634583e90d12 0x385a70fcb0b127d 0x38244674e218796 0x11742474e099c42)))) (q (q (q (w 0x373e3b28dce9c47 0x38961b187011511 0x84e31982130c61 0x389e08981150fa1) (w 0x24fa714c14102e9 0x70c2034e2b8b02 0x24fa717c3d31c5b 0x14246f14e31886e)) (q (w 0x174c2ed87ec9c67 0x115453b4e3594a2 0x38e6397874a9c6f 0x38ee0928bb71511) (w 0x1a2c71ec3d3112d 0x39061de8b669c7f 0x23f2721c3d31c0d 0x1d4a722ce09077a))) (q (q (w 0x391420083d30d16 0x391670488fd05aa 0x1f42723c11118cd 0x10223e8c131040e) (w 0x16241ae4e498386 0xa643124e4b965e 0x1cc43a54e4d8526 0xed41dd87b49c9f)) (q (w 0x24c103826a9ca3 0x395604c84b29ca7 0x395e190832316d1 0x119c72cc7650fcd) (w 0x39562d48e549cb7 0xde23c1c7590f05 0x25aa72ec3d30236 0x376403e496b88ba))))) (q (q (q (q (w 0x11940948afa9bb3 0x397e0e4840695f7 0xd7a730c7990f5d 0x36da13dc21f04f6) (w 0x360a6dbc21f1c96 0x15a458585810236 0x1c1472288ce9b07 0x10041d987431c2e)) (q (w 0x23f472182d50d12 0x28342d14e459c12 0x4ec2cd4e638296 0x1c1438883489ccb) (w 0x39a603c825a9ccf 0x1202735c7b51055 0x1acc4ed4e6d80be 0x11742a4858c9cdf))) (q (q (w 0x4245b345498a6a 0x4ec57889108b1b 0x1642404e7183a6 0x39ce1f4889680b3) (w 0x1d424c8c3b31321 0x2d8c3d74e7587d2 0x39e608e81589cef 0x51a73dc217173d)) (q (w 0x32fc311414786f6 0xc941af4cbf8c4e 0x39fe70488fc9cfb 0x3a06084843716cd) (w 0x2de2741cc5b0ec1 0x1d846034e858646 0x7bc170825a9d0f 0x47c07b815a9d13)))) (q (q (q (w 0x7d421f86269d17 0x8842328b2e9d1b 0x25542b0885a9d1f 0x1342748c1c9038a) (w 0x216c1758e43145e 0x39fc74888b50ac2 0x3914344868b0dda 0x31d2517c87b12d2)) (q (w 0x17fc2e687410e0a 0x14947488a2f12aa 0x3914344868b0dda 0x28be43d8e7f12d2) (w 0x14b421a8c530bfd 0x3a563ac87b89d27 0x216c03a8e31092d 0x1d2a718c5250ac2))) (q (q (w 0x25542ff85cd1bde 0x3a44498895d1c62 0x1bb4339866f0a4a 0x25a473f8a2f0dd2) (w 0x21ec72286890d16 0x37be3108254945f 0x1c6c3a085cd1c55 0x4041a081f312ba)) (q (w 0x13441d989910e02 0x25763448e21119e 0x29424c8c079092d 0x1002715c7af043a) (w 0x23f41e98e3185da 0x13441d9895d1c0e 0x134643d88b5145e 0x252c473812512dd)))))))))) (q (q (q (q (w 0x239a4aec7310e66 0x1a2c4b78125152a 0x5444c4495d92ba 0xfa420a4a2f9616) (w 0x47c09187649c0f 0x3a4627286969cff 0x173474bc3b30e8d 0x24fa74cc581067a)) (q (w 0x2576392887b12ba 0x25744a5ce011295 0x38060928b0a92bb 0x2a56399868b1529) (w 0x1b6c74dc2910da9 0x1db40dc807e9d3b 0x124273876d8fda 0x262428680270912))) (q (q (w 0x16f44c08d8d13fe 0x246c33f810314e2 0x4944ae84d10496 0x24fc43d8a9511ce) (w 0x17542ff44d19296 0x1240238e2490f7 0x17642ff495d824a 0x16c24ffc5310bb3)) (q (w 0x3a7e30586090aba 0x29c2750c3d30805 0x1cdc1bc4ea398b6 0x1a242b48e989d4b) (w 0x126c31a4e99863e 0x1a2c599449b894a 0x389a252ce450d12 0x13440b88175010e)))) (q (q (w 0x3a9e10b86489667 0x46c42d82771169 0x2c1c0df82ed01e2 0x258c20184011312) (w 0x1cbc4b483b30b9a 0x31d42528e170e82 0x23f4344871d1c86 0x24fc2b485ab1262)) (w 0x4a589a2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10779756650938334606390874889960962898313741484036),(5,134156258082877),(6,548888),(7,553978492321488944),(8,1805979735667294212),(10,1053962173398220933),(12,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(24,62871669684270893737582734),(25,1098940437995462673),(27,14647174191377277050886),(30,9002857885867424759941),(32,121509458256037),(44,1035941177416278159),(46,1108004270019068039),(93,1491011),(110,8412530502476195242009),(115,16175112380),(119,65289669010057028514816133),(151,8781618568467641073831),(163,609136019684333933426464112808),(193,119859586490514),(216,1013394588621217934),(241,8892344074403931488409),(242,9076870067985376272585),(243,121501739794485),(244,1556591),(253,10773132750418941878276),(254,10773348923201055662084),(255,10773348927599370608644),(265,604186074354943536044875022504),(266,73752887558569537844977832),(276,727944410211952903635519995910),(277,10847144907794660253702),(278,10847144912193109417990),(285,130305551278212),(289,609136625549358428175966994566),(303,73751411787513494880026761),(315,6678482547142590365841),(317,4353895510644141514793),(319,1806001728584532012),(322,105565801316527),(356,16175128759),(358,66800826099900788803485832),(371,292766964148019217),(389,1053948428160475281),(397,39881545868000115800210396658262999176),(404,14905230450026009223186),(410,9076897086833086128275),(419,846777897163456660),(424,869295895300276372),(430,34088551759894),(434,105007051751446),(438,1108016361492504727),(439,855785096552431766),(443,9002961468658854166676),(458,360328107062009881),(467,155039394127890),(495,128655814025388),(501,72846414748440585120850056),(518,1053948428026306720),(527,80273342496835),(531,216060880781411),(532,108311694327940),(533,109411205955716),(534,116008275722372),(535,124804368744580),(544,11953868503918762827780),(545,11953940561512800755716),(546,11953940565911115702276),(551,112163609419908),(552,553978492321488928),(553,125358017388676),(563,12027664488512367419398),(564,12027736546106405347334),(565,12027736550504854511622),(574,1035945575865450695),(575,963883583378350214),(576,1035941177416278150),(577,1035945575865442438),(584,1108005919353659527),(589,8707894637619850805385),(594,8670983143869545619543),(604,16510755023),(607,100617260679318),(610,9002857885317668872340),(612,15053020595190753755202),(614,112709740839044),(616,1925272),(617,113809252466820),(620,120406322233476),(621,382835107062530056),(622,106115154387079),(645,531481387455881295),(653,8302007724501015724182),(657,1071970524258156689),(672,134156593365165),(676,34155954870293305093595161),(697,15052948535398095282194),(700,9003056070092773687460),(701,119861130453138),(710,382843355748802585),(711,160630891364396463137371789459258297491460),(713,382838957635182617),(717,118761685827734),(720,1013428127551529110),(734,52232909922324),(737,58035228545009892223819799),(748,53331683287072),(762,3910993502292410744876),(778,213861857525859),(789,574474002033395896488501248134),(790,1040449724912705686),(791,8449437548707872800916),(794,1062977070777794724),(797,1107989971602628742),(814,436899746289025041),(842,1639371844329504812),(843,1639370194458083372),(854,1080994217999302828),(858,1648379043718479918),(859,1648378493358686254),(868,1080995317645164718),(881,9076883580431109652661),(883,1031430430090764457),(889,16174719149),(891,328780366661976069),(912,106115020029976),(926,213863266730042),(938,1751936540138848260),(939,53332018872340),(940,1769950938648330244),(941,13745237663752),(942,1044961022799356068),(943,1751958533056086060),(944,1823994134176776196),(945,3318039),(946,1842008532686258180),(947,59380406575172),(950,1182062010135729164664361580079936821027454980),(951,3318025),(952,3350793),(954,1761463),(956,3318029),(957,32039854985043496312889349),(959,3318031),(960,30239858483222),(961,25994340200031293565616132),(962,7932955736241568268438),(964,15839232179),(965,3350807),(971,3219749),(972,3252517),(974,3350821),(975,3186983),(977,3252519),(978,3285287),(980,3350823),(981,1769972931565568044),(982,14646976032994075500562),(983,1783483730447679532),(984,14757656497436332810258),(985,1819512527466643500),(986,1842030525603495980),(987,277330607695589446404865884176),(990,4353679326866038972454),(992,14352044320389790793794),(993,14499618272979467206722),(994,14942340130748496445506),(995,3187007),(998,1085494518219350184),(999,3350847),(1000,71031070384913203875471494),(1002,7181475876),(1003,3252549),(1004,3318085),(1006,3187015),(1008,3252551),(1009,3285319),(1010,3318087),(1012,224307217989731),(1013,5839020087),(1014,14610298737421724516418),(1015,222108194734179),(1016,219910580682810),(1018,70730204196258027646017668),(1020,3318097),(1022,224308627193914),(1023,3187039),(1027,3318111),(1028,3579091739247060246597),(1029,4990044760015802776569253148819590),(1030,216062289985594),(1031,222109603938362),(1032,3187055),(1033,118201862455328),(1035,3285359),(1037,1892542),(1039,80273342496875),(1042,756685010740740136),(1043,1026900988382969956),(1046,900800198816596040),(1047,80273342496852),(1048,864771401797632064),(1049,1080944183911415920),(1050,963850593599782998),(1051,819735405523927094),(1052,1035908187637710950),(1053,684627416702812184),(1055,6752269527285920596103),(1060,116010759012502),(1061,12148154541),(1071,131399223705680),(1076,123709488177287),(1077,1008886589873487968),(1085,436895898468458528),(1087,1085495067438293168),(1088,14764843069),(1089,74357498236005667703169159),(1090,591805464962424588981054767185),(1091,1044961022799421613),(1092,810728206269186100),(1093,9076653871010986516646),(1094,131957302001805),(1095,68009493773195773224362132),(1096,554661821920362761248994148500),(1097,123709823844505),(1098,9076883580431109701821),(1099,15973802174),(1100,7674633757517434462344),(1101,65289410611503914898604180),(1106,71637415128356456089854150),(1119,8633945520741767520421),(1130,508967236401635369),(1131,423386197419933718),(1142,486444288650321940),(1152,119860593524820),(1153,486444289657053225),(1155,30528513261097223467737129),(1157,2150098844208105591415719610859524),(1159,815235655193903188),(1160,1040450275608019076),(1161,8560329705973257527462),(1162,1315888263552030488972578404796024352996900868),(1163,1040457421293019305),(1166,16175112412),(1167,1099010265776357580),(1169,32989040254996),(1189,1925206),(1198,4353823444801282973703),(1205,4353895523839958917158),(1206,69518842933491073288577048),(1207,531476438915391510),(1208,69823140833611887920095368),(1209,382838957366747161),(1210,118761685926086),(1211,4353895510643671613462),(1212,463922444504735766),(1213,382835107532316694),(1214,108307600261140),(1215,16175128766),(1216,391843406298685460),(1217,1949907),(1218,8449455565305607004329),(1219,531458844581601302),(1220,50583374045204),(1221,118761685926038),(1222,118761685926041),(1223,84122774044756),(1224,360328106927792153),(1225,1067452075250319412),(1226,130299644903508),(1227,8302007711854148894856),(1228,833265447134036008),(1229,7969862735735947444360),(1230,531485236082286662),(1231,32040039506532928642973762),(1232,134155184119989),(1233,14765490357),(1234,14765531317),(1235,14765433005),(1236,132506856513708),(1237,977365238222061640),(1238,977365238222078024),(1239,2015425),(1240,101167352037526),(1241,55530907795492),(1242,101167352135830),(1243,9003096603039176081604),(1244,73753182891143743537709225),(1245,833250047998476328),(1246,833201119059836952),(1247,74357498236005668642955430),(1248,8523364151435908554902),(1249,833265441161150488),(1250,8006751703237483102272),(1251,118210990121095),(1252,19949268380100378662846468),(1253,1053948428160475305),(1254,8781695141208258961583),(1255,30240126828564),(1256,134155184078957),(1257,134153035948125),(1258,132506520879292),(1259,833250047998459944),(1260,16442359860),(1261,262470492037476332793191841836),(1262,1085498917540806828),(1263,8892199942722308997289),(1264,968384434159108228),(1265,9076626847213796114495),(1266,106115221553305),(1267,16376365117),(1268,855785096552530070),(1269,8633904989444767056022),(1270,123708011364494),(1271,35737685065760),(1272,46734747664437),(1273,105007722922016),(1274,3252503),(1275,833250047327371304),(1276,8560262140434176327816),(1277,1053947328648847525),(1278,132505916776636),(1279,62128917159968),(1280,8781695141206178586793),(1281,128655679742124),(1282,6641553030194527731764),(1283,725163659089313856),(1284,7895931627206777421888),(1285,14765490285),(1286,950360688727212182),(1287,123709555343565),(1288,46733808001044),(1289,123709555343513),(1290,15839494323),(1291,84122774044758),(1292,7969898747490334834833),(1293,508942496047562769),(1294,7969822186295728988181),(1295,45633759518740),(1296,10779756655022886570788088330953265099869750607876),(1297,262474421784165260546250407945),(1298,128655545508014),(1299,32989040255012),(1300,2150183033198643116711202311913476),(1301,12953509999),(1302,9003056068993060806852),(1303,3468402264857574121497),(1304,1044961022799618212),(1305,531458844581601318),(1306,486444291267928132),(1307,9003051563743092105399),(1308,454892702644117542),(1309,70729171038966764644147350),(1310,50583239802933),(1311,53332018872373),(1312,8892384591955962888345),(1313,454917442998018089),(1314,8412616123095850721344),(1315,3210116318229397168136),(1316,508960090381426720),(1317,508942496181854240),(1318,454914145604223049),(1319,114905475416096),(1320,1787965337157812228),(1321,414377898519330836),(1322,184665178586136593),(1323,9076897086833690337458),(1324,328801260268757017),(1325,8412616116498780954676),(1326,83015275585556),(1327,8412616117598292582454),(1328,72846082639502610793832584),(1329,8523251547150365376678),(1330,9002857885867559002276),(1331,6641476438213530296372),(1332,8634116660276118233255),(1333,508960089106333704),(1334,382836208453320729),(1335,1026930671908069381),(1336,47834460635158),(1337,4353927053983474966566),(1338,1053948428361834670),(1339,454910296977907782),(1340,4169419059958408093734),(1341,9002839869819446468756),(1342,382835108740366361),(1343,900799097895395409),(1344,72846414752953531268300945),(1345,436895898602676292),(1346,53332622876704),(1347,1080994217999302833),(1348,391858252256043033),(1349,436884902009765913),(1350,247715573369208839),(1351,4949482415780776796520441406890021),(1352,531454996156563478),(1353,531472589483565078),(1354,1925303),(1355,238708374114467845),(1356,9076653869361651695667),(1357,135255635116204),(1358,8523260544995784310824),(1359,72845455238512379174199438),(1360,1040449724912705683),(1361,53332153114677),(1362,46733271146546),(1363,87970930647182),(1364,81919790981202),(1365,8560262138234817019975),(1366,3800484172986658922532),(1367,1071984270166999238),(1368,9003056068993060470893),(1369,9076897086833421598867),(1370,2048766033420227578026672261546020),(1371,1085498367650930864),(1372,328789163828887577),(1373,531485236082139206),(1374,495452589698629654),(1375,70729281746453355025399953),(1376,8634107656925959594144),(1377,8633945524590595014801),(1378,8486403092793753395252),(1379,508946894765039624),(1380,7674638264415596716168),(1381,8523413684433733386406),(1382,1040451924943102153),(1383,118761685434515),(1384,454910296507842580),(1385,16510361783),(1386,14429986999),(1387,900799093062967305),(1388,9002857885867424759829),(1389,68916151280401209981665300),(1390,2150187984959095415146879673450502),(1391,9076694401758298259591),(1392,508960089911697440),(1393,9003074085041173471396),(1394,34088551882790),(1395,508942496181780497),(1396,1013428677173125280),(1397,16376103021),(1398,4990042272347147856988088550359193),(1399,9076838540034976899143),(1400,7969822190145161576581),(1401,1053948428026290321),(1402,16376103005),(1403,846776241452892228),(1404,8892384591956030185632),(1405,4353895519989520449543),(1406,70729281737446155904876689),(1407,869295895434641574),(1408,1108012515282370727),(1409,106115154485398),(1410,46732935602212),(1411,463918595878494230),(1412,109406776270856),(1413,51682885672982),(1414,73753035317191151377784965),(1415,1022420481855627428),(1416,1022418282630906004),(1417,130303671771268),(1418,360328106927792145),(1419,508966136420106257),(1420,8523224525002509566087),(1421,855780147206471825),(1422,8449433044008532385925),(1423,9076874545743393079471),(1424,101167352135855),(1425,9076626847213997645974),(1426,531485236082286630),(1427,8523251547150365401238),(1428,1080943079768596521),(1429,8486367012868504215616),(1430,8633904989444968382614),(1431,56631627399206),(1432,463926292795432998),(1433,71032361724561155121479830),(1434,1053946229003051189),(1435,1080943081043664937),(1436,7932969250889076744342),(1437,130857588678828),(1438,128655814009006),(1439,824258248953766021),(1440,73753035317191152250495140),(1441,12282405017),(1442,1085491220020134095),(1443,1761473),(1444,454896551270432809),(1445,1085496168560468145),(1446,8634089642527450128529),(1447,36876591384756232254799909),(1448,4169401060404647960601),(1449,70730573032049313576190112),(1450,262468981064678267941168398340),(1451,454914145604149273),(1452,508960089106317320),(1453,108308070047764),(1454,15704973484),(1455,56826302738913760392159300),(1456,1080994217999442085),(1457,14647012062339038109700),(1458,118761685852295),(1459,382843355748802580),(1460,2150190453584585897409895756611588),(1461,131399223705648),(1462,508942496047636512),(1463,4501537035372787810354),(1464,9076838533990616473750),(1465,123314603042287727034376258),(1466,22542136057861),(1467,463926292258414633),(1468,25994340335139282386731012),(1469,73751411481224184024399904),(1470,19042611016973841802141704),(1471,604172774547398091968487817364),(1472,1080994217999442092),(1473,132504104698001),(1474,15053034108739421585474),(1475,46731391868950),(1476,1949759),(1477,7584178224),(1478,1031423831812808851),(1479,50583239802905),(1480,53330676531260),(1481,131404324577447),(1482,108312969494662),(1483,33853944744784538091667500),(1484,32946918338680239438708780),(1485,3910998008641286946860),(1486,454889953395154949),(1487,60480052568102),(1488,531458844581347347),(1489,531458844581371923),(1490,9076667380160534036630),(1491,118210453495989),(1492,4021795576570601553969),(1493,53332421550148),(1494,727939572700668332718904606726),(1495,1761470),(1496,9002880406064719110308),(1497,1761343),(1498,132506856120501),(1499,531470389923471382),(1500,83566440677397),(1501,35737349496864),(1502,436900847009046560),(1503,35665341045682192544612361),(1504,1108005919353659542),(1505,134156325068988),(1506,972895731106570441),(1507,1823994134646661126),(1508,3726625152843020312601),(1509,981897982156210240),(1510,4353679326865501896711),(1511,1099008057155403796),(1512,130299712094288),(1513,7121289989799294664864),(1514,328785314934104084),(1515,53332018855968),(1516,131956832133326),(1517,60480052568134),(1518,1067415240469774415),(1519,846732261860286532),(1520,391858251249369095),(1521,4353872999243007352887),(1522,15973671102),(1523,6174711875),(1524,1085496165540470958),(1525,1581239),(1526,1108018015189311669),(1527,55531042119757),(1528,382828510462550033),(1529,33853944744784538091667505),(1530,132506856382645),(1531,7181475908),(1532,35665599322622171222974501),(1533,531481387455406087),(1534,1639371844329504817),(1535,1108018015189565621),(1536,9002880406064719110292),(1537,1974503),(1538,16175128791),(1539,14905446628855839596585),(1540,2015415),(1541,531481387656945711),(1542,495452590638030889),(1543,247720521641435143),(1544,118201862553632),(1545,50583642480708),(1546,35738289135648),(1547,9002880402216092729492),(1548,382828510462550021),(1549,59380540940324),(1550,262473817100029646078455365636),(1551,869295895300309140),(1552,4353895526039519092806),(1553,4353895526039653310496),(1554,8633891475896837374100),(1555,106115154485396),(1556,118210385412150),(1557,981902380337037398),(1558,860252403705200678),(1559,1432212305764409390),(1560,1085495069048963248),(1561,59380540940356),(1562,454893802491289620),(1563,869295345544569001),(1564,135255635271852),(1565,91811972677640),(1566,33853944758301934177763372),(1567,103908211408928),(1568,55531578957860),(1569,2150158270771006118223683948429316),(1570,9076766462650871070886),(1571,9076883582632884445361),(1572,33853944758301934177763377),(1573,33853944681723146380099628),(1574,120958426636352),(1575,123314344747336099095494722),(1576,968379483134885942),(1577,454917444675936324),(1578,454903699236519941),(1579,12953493597),(1580,1085494518957662409),(1581,56631627014151),(1582,184668476852469765),(1583,105016044560416),(1584,1108016364714123462),(1585,53332488609824),(1586,119687751809980541771923502),(1587,454892702778163205),(1588,247610980104290664207699984388),(1589,2015407),(1590,1576312102623821902),(1591,118209849516210),(1592,135253823381694),(1593,1085496166010273969),(1595,1085496166010314933),(1596,135256105369772),(1597,1108003719926571031),(1598,74357498235999620187865238),(1599,463924642386993193),(1600,1080983771162443888),(1601,70125667467949770584162437),(1602,531472589483352083),(1603,1071984270166769830),(1604,70126110225834137407783044),(1605,8560262142083443769477),(1606,70126110225837986101665990),(1607,463901001410486308),(1608,1085495069048881318),(1609,1080995317645164735),(1610,463918595274121235),(1611,16375455805),(1612,972895730502393991),(1613,15089819494550180372486),(1614,8892267488468502978700),(1615,16510730415),(1616,16510754991),(1617,436892599463739424),(1618,2398355982998862823446),(1619,8892344074404803903640),(1620,35667112162810045474922528),(1621,753731),(1622,12027664488512367419431),(1623,463906499438460975),(1624,4353895502396998729735),(1625,144296838723706290810476723457673614475268),(1626,1765472634030112814),(1627,981897982155882520),(1628,183),(1629,8892393620047616409769),(1630,74355948497810652570968233),(1631,88255311515560969450618884),(1632,454914145603756037),(1633,119861130453143),(1634,1886474563802689492889026456379398),(1635,53332622876737),(1636,1013428677307343008),(1637,65289410679069454651039877),(1638,134153036472485),(1639,4381495706021704250514751999885456),(1640,454910296508121096),(1641,1108009217821393049),(1642,8892375604549595537584),(1643,130299040931908),(1644,9076770979996205768857),(1645,508960090515644448),(1646,1648379043718479911),(1647,7785431306752970793092),(1648,508960090381090833),(1649,7969822190145161461895),(1650,972878684850626695),(1651,4353940564784773193801),(1652,7969822190145161560199),(1653,604184865318294815096062640276),(1654,531458295094239270),(1655,83019436843093),(1656,81919790997589),(1657,1765463836863447118),(1658,131403518713964),(1659,414377900465627161),(1660,33853944744784538091667493),(1661,10810269458237556883522),(1662,574464934056645516158470684704),(1663,8892393620598513279152),(1664,508967236401635345),(1665,486444290798026772),(1666,454914145604149268),(1667,436899747497435168),(1668,1085491219751575712),(1669,1085491219684466848),(1670,4353895502396931825702),(1671,4353927053985891147849),(1672,34088551882774),(1673,29139205824534),(1674,436884899660742676),(1675,1949879),(1676,53332018757657),(1677,16174792879),(1678,104465350000790),(1679,71636529450430094686429326),(1680,1044962122311262409),(1681,680108418610380838),(1682,5704802357),(1683,8523224525002509721750),(1684,72846340934460285912645768),(1685,8449455562006065258644),(1686,98410317651988),(1687,35738289143833),(1688,1085491220020125897),(1689,65289410679062857581273238),(1690,1728702),(1691,8634089656273023344775),(1692,1085491220019675281),(1693,65289410679057909309161607),(1694,16174932158),(1695,65289410679070554162667655),(1696,8781695141208057897161),(1697,73752924434039987816964244),(1698,130299711848496),(1699,35737685082132),(1700,46733606690866),(1701,46733606707253),(1702,1099006966704365742),(1703,120411020517574),(1704,8043640691637190017166),(1705,554661821920322225003855773841),(1706,508960088569397265),(1707,252559716987521837668862312452),(1708,15369511085),(1709,35737819324441),(1710,96218006077582),(1711,6789163011584847675537),(1712,51682885648454),(1713,292768063391268881),(1714,1076425189040603206),(1715,16510312603),(1716,123709555343505),(1717,972895730904801415),(1718,184665178586120209),(1719,9003096603039176081572),(1720,328780366661992465),(1721,135256038228174),(1722,81917643235378),(1723,224308627234874),(1724,4501537032622733451317),(1725,131957436235919),(1726,8892402629995650343087),(1727,1013430876934512793),(1728,4353927053986092474441),(1729,534838459649385091711076327509),(1730,12027736547755672788998),(1731,123709756727450),(1732,6789090952341206663189),(1733,88307766495652185276367204734483856806562076108570628),(1734,391843405828882440),(1735,463918596079820822),(1736,1099002567986700466),(1737,54429382639636),(1738,74356907868128918665355417),(1739,12080816263),(1740,32040076422541273222185026),(1741,454917444139032612),(1742,828762948696719423),(1743,72846082459332233862955144),(1744,508962289807368260),(1745,508962288800735305),(1746,120410953269398),(1747,75320908783636),(1748,35735805804564),(1749,531472588476825619),(1750,1648378493358686247),(1751,554661821809682296806736838804),(1752,10773348927599706152964),(1753,14315123789751604518916),(1754,65289927187903518518485139),(1755,31133566489226846711128089),(1756,1044962120431952038),(1757,14362787959),(1758,1080973868241920017),(1759,118211594469526),(1760,869295344739205270),(1761,62127776063527),(1762,1013430876330598560),(1763,3984951630216428855321),(1764,279807698028289527123580387394),(1765,688330328327469298499432153106),(1766,118761685328007),(1767,252563344724350999821138575364),(1768,8634089656273022886021),(1769,134155788320941),(1770,262463237744553761983627837444),(1771,8412679160296561352741),(1772,178283313818643190094904737796),(1773,178283314408939000453610389508),(1774,247607956756593339174915981316),(1775,508967237542551600),(1776,1008926177124515936),(1777,262470492037476332790507159556),(1778,122105418783588137889505312),(1779,153825244147689483557369369362417890902020),(1780,118761685704851),(1781,4353927053983005065238),(1782,454892702778335252),(1783,4021845109567419392038),(1784,130857723199678),(1785,9076622342514455814294),(1786,65289927286993155009855620),(1787,2028404386586195586886435954900998),(1788,1067459227310989472),(1789,9002857885317668872356),(1790,119687567288493311217205314),(1791,1108016365921820844),(1792,423386199433338905),(1793,17614096571487847391846150224063021060),(1794,391847256133115929),(1795,106115490054320),(1796,1925313),(1797,9076870067985174806567),(1798,15839232093),(1799,74357830308926942525276326),(1800,1108014716520554631),(1801,2150187984958800258232302042628102),(1802,74356870835014338048475289),(1804,463901001410486280),(1805,4353895506245625225257),(1806,463904850171043881),(1807,129198925209622),(1808,15772164277),(1809,463918595744276548),(1810,35666521727382599151853590),(1811,1058445428503257222),(1812,65289927187904618030112904),(1813,17613609726801645310645872814238875652),(1814,53330676531248),(1815,105009870544944),(1816,508942496182009897),(1817,2150170653798360943369593620054020),(1818,262471398990104467993576652804),(1819,896271856888840265),(1820,1949927),(1821,4353823453050103586841),(1822,15973802047),(1823,15772475455),(1824,382843356084346900),(1825,1925183),(1826,1925297),(1827,454910295165779973),(1828,53330676514864),(1829,31133566525269388095316006),(1830,55531914371117),(1831,1949911),(1832,15089914069593136472110),(1833,70124486754712069675884677),(1834,70125630574459423940616337),(1835,2150190453584401461496005454520324),(1836,1472713363241877508),(1837,212949263467218831024366600196),(1838,9076622340864583655447),(1839,436884902143983641),(1840,1319612968828518444),(1841,9076766467048984731814),(1842,118761685827737),(1843,1112492474403037348),(1844,328789163828871193),(1845,1652879341253935148),(1846,1035941177416278183),(1847,18777597050402363529304283675741339692),(1848,8523409190731656921241),(1849,15973802177),(1850,1949889),(1851,2150098843603716468584700197396484),(1852,247715573369307155),(1853,91816603738213),(1854,531458844850053158),(1855,15089828501747556081668),(1856,3726625148993857298457),(1857,122407539720160235898421252),(1858,212945636025596127444004290564),(1859,2150098845719447346883892655210500),(1860,454899299512557576),(1861,391859898503290888),(1862,454917444138770437),(1863,463926292795170823),(1864,1639370194458124332),(1865,3726683708984293662752),(1866,1373634171439726596),(1867,15839494205),(1868,8670361574544006094868),(1869,508967236401504301),(1870,62129789599789),(1871,8302025742745802571921),(1872,105007723020320),(1873,3800484190580992688135),(1874,8523251546600273920150),(1875,752166016339730502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080776,get4 s2080776 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080776 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cbc4b1845d04f5 0x1c943458e430e96 0x6fc573427b91ce 0x15742ad885b12d2) (w 0x46c1c58b3298eb 0x24c413d8b07116a 0x1d2c397896318ea 0x15a454a81d31426)) (q (w 0x13443458e43127e 0x74c0b7427b91fa 0x2554252827a9667 0x12961c489e484f7) (w 0x9ee2688e4504f6 0x239c49f810f1d31 0x252c13d8a95119e 0x17f40e5885a84f7))) (q (q (w 0x1bac13d85250abe 0x3914344868b0ce6 0x1410f8daa8dd7 0x70c4f7493f92c6) (w 0x384423f495584f6 0x70c13d4c758cae 0x258c1498c8e9c23 0x17ec2f18e3f13b6)) (q (w 0x1d245bd85cd0a56 0x384420489ff0766 0x1a2433f83d507ae 0x9ec54a88e71236) (w 0x38b417688cf0e3a 0x17fa647c27b05da 0x14942e68e178386 0x323c4b486ed0e82)))) (q (q (q (w 0x3914344868b0e3a 0x276a647c27b119e 0x17f42fd852b0ba2 0x9ec4ff891b0cfe) (w 0x17942f189da9d33 0xacc17483d51d32 0x246c33f84090806 0x9ec54a88e713fe)) (q (w 0x9dc3e883469d33 0x149406880ad1c4e 0xecc3a485cd0bfe 0x73c04b8e111d32) (w 0xcc45a885b0716 0x3914344871d191e 0x25a413d88cf09a2 0x38442ff47d191fa))) (q (q (w 0x1bb43a085250b9a 0x3914344868b0e3a 0x19a4124485b84f6 0x1f42647c26f04ca) (w 0x1f4646788fd10b6 0x1f4242dc2bd0db5 0x29423e8c8cf1c42 0x36ac46b88cf8252)) (q (w 0xf5c71f893e91af 0x1c9448d867f07aa 0x10041268a32927f 0x7c40f981ed127e) (w 0x24fe18f87250676 0xecc3a587050e85 0x382447e893f1c23 0x239c344868b116a))))) (q (q (q (q (w 0x387a45ac7d1152a 0x24fe54a88e706b6 0x235c3d782e912a9 0x19fc1ea83d7127e) (w 0xcec01587251236 0x2a54473831f067a 0x235e13d8b910fa2 0x1a2c334872f18e9)) (q (w 0xbd226bc68d09ae 0x100c3dc828b0396 0x49c1ad87590802 0x32bc4b5822712f2) (w 0x1bac49884d712c6 0xcec01588d712d2 0x1c942c3891b067a 0x1f4454a88e7063e))) (q (q (w 0xef413d88b50496 0x39144f244d78fa2 0x135c47e838d09a2 0x7f2268c8b509a2) (w 0x1e643f8857116de 0x1ecc3d7827f0ec2 0x9fe392891b0cfe 0xa5c20485f30db9)) (q (w 0x89c57d44d785d2 0x38fc4b1827f0be7 0x92c39283d507ae 0xcf401585e3116a) (w 0xc7c19d896909ae 0x239c3e884d111fa 0x23f45c8827b152a 0x3a5417a427f84f6)))) (q (q (q (w 0xa2c0e58129024e 0x100c51983610562 0x9fc3658e430802 0x246c19e833b0056) (w 0x2a54473831f0e4a 0x23f445a824b0fa2 0x1a243458e1104f6 0xadc15e864484f7)) (q (w 0x1a2c73a827a84ff 0x28cc126833a84f7 0x1e1a268c31f0802 0x290a26bcdcb0022) (w 0x19fe0f984371b26 0x7cc3098a2304ad 0x1a2e21b8b5e8d13 0x2934346c4371365))) (q (q (w 0x1f46244857e8dd7 0x22d66a48701147d 0x17fa13dc27b1295 0xce431348d78b9a) (w 0xce65268d050dfa 0x1b6a473c11114a1 0x361423488fd8a1e 0x47c09187590fbe)) (q (w 0x246e2b4896f0b16 0x56a498c1ef0f65 0x96249fc0650246 0x252e2348049009e) (w 0x252c3ef85d30f85 0x25565c585690b16 0x1f7c73f894b0b21 0x23f24b1c7c30992)))))) (q (q (q (q (q (w 0x15a42c589550a0e 0x144c28486da92ab 0x258e2de896312d3 0x10841768b8b12aa) (w 0x15a42c0858309ce 0x25e60dd8c1892d7 0x246a4d9c1c515cd 0x246e2b4858b0846)) (q (w 0x160c273842112c6 0x258e5c585690b02 0x23f2511c02f04b5 0x1d943f3894b1b0a) (w 0x1c94585858b009a 0x63c20048fd8ad2 0x25a448d4a43880e 0x13243b5807f05e2))) (q (q (w 0x174c2ed87650eb2 0x160c08f8123004e 0x40c0ac815f0b02 0x228c45988610376) (w 0x102248dc5690e4a 0x1c740dd8a9593ce 0x2dbe2b485810b9a 0x2bd62b48af50b01)) (q (w 0x2bd263ac2ed1485 0x10041d98c750e3a 0xde41e9891b05da 0x2bd631e84850656) (w 0xbb45ce810312c5 0x2bd444f886511c2 0x2bd631e8725090a 0x47c09183b71d0d)))) (q (q (q (w 0x30640ac84070806 0xde41e981030376 0x22dc43e88e90656 0x193457a892112ce) (w 0x199c3318e390ca2 0xbb471e8a428ca3 0x2bd631e84851236 0x1c946c6802712c5)) (q (w 0x23f26c9c5690b06 0x38263f58b0b024e 0x29c409381290ec9 0x13243f687e11296) (w 0x10fc70485bd12d2 0xbb45c58d9310ea 0x16042c184e70fd6 0x1dc42644d938ad2))) (q (q (w 0x7144ae807f0b7a 0x363421f896f0a1a 0x22bc0928a891302 0x139c6c988b310c2) (w 0x15a439285810b06 0xf4c3a74d938fd6 0x246c708cc751c13 0x12146c98af50c9a)) (q (w 0x193632886630c7a 0x16f4273895d1c25 0x40c2c085831b1a 0x494544896f0a1a) (w 0x1c94242896710fa 0x194432687eb0ad2 0x1642326c63d0cce 0x194673f876508ca))))) (q (q (q (q (w 0x132422185b71825 0x1145384af58fb6 0x304e110846504b2 0x364e21e8c530afd) (w 0x1a1c13e87b10e05 0x2cbc28786b48f63 0x2ff460d824d164a 0x1944605881d1056)) (q (w 0x1ad432246518e4a 0x387e2dd870297fb 0x308651084631841 0x39fc00887b10992) (w 0x6ec2e98159023e 0xcdc39286131d1e 0x10fc2c084e70842 0x34e2710c5690b06))) (q (q (w 0x1cc42b8e2783ae 0x3a8a71ec1bb02be 0x2fcc60d4e3f88ca 0x164412985bd0a1a) (w 0x194408f8e8b12de 0x160427384210e4a 0x19462b48583087e 0x29443d88c210fd9)) (q (w 0x38f2610c5690022 0x38f62b485810b9a 0x254471e896312c9 0x10fc21b87251c42) (w 0x25424b1c5690b06 0x19444b288571c4e 0x17344b182ed05d6 0x16ba328c5690b02)))) (q (q (q (w 0x258e25884af0ab6 0x258a713c1bb02bd 0x53c2c384551b4e 0x100c1d1819a9c7b) (w 0x28c3ea87b3076e 0x1d540af877304a6 0x47c09181bb0ec2 0x10c43928e3d0b22)) (q (w 0x10fc2c084e70842 0xb8417585690b06 0x12fa3b9c66705ae 0x193471c84af0caa) (w 0x23a42ae8da70656 0xbb43b98b2912ae 0x10c40a7865116de 0x183a326c5690b06))) (q (q (w 0x389c56b856103ae 0x24a42b485810b9a 0x10dc0a785870b62 0x24ca328c5690b06) (w 0x1934710865112d6 0x160c21f84370e4a 0x15a43ab464d8ad2 0x193408d8da88ca3)) (q (w 0x48c610464d8ca2 0x6ec2e98159023e 0x160c27384210e4a 0x1fa32ac5690b02) (w 0x19523b9c4c90ee2 0x9ec5da46558c26 0x2b5e326889f12d7 0x15a42c1843f0ca9))))))) (q (q (q (q (q (q (w 0x53c56b88b71236 0x15a42c18437066e 0x85c25f464d8c9a 0x246e34287b08cab) (w 0x2fbc5fb85b71885 0x2f2421b8a4d08be 0x2b5e28681070ad2 0x378a326c1030c99)) (q (w 0x87c6068dab0d06 0x93c3ea87c296df 0x373c2348dab0fbe 0x10dc21f895d16de) (w 0x160c6c685bd09ce 0x2a2428687eb0b02 0x1c94092896f0ad2 0x1ebc0f78c1a8fab))) (q (q (w 0xf541eb868318ca 0x3a3c6db8c0d14a2 0x143456b8dce9843 0x96256bc0f7020e) (w 0x874032835d07f6 0x3dc6108ad7181e 0x14343f587d5020e 0x4944b785691512)) (q (w 0x25743b94ad78e4a 0x139c21b843f038a 0x160c4c08d8d0b7a 0x2a2428687eb0b02) (w 0x1c94092896f0ad2 0x193456b88b30206 0x1dce61d84be8c9b 0x26843f5ccb911a5)))) (q (q (q (w 0xe8419449a18e3a 0x173432689a08743 0x8b2326c5690b02 0x2b5e12b825b0562) (w 0x182a326c1030c99 0x211446f8c218aba 0x39fc6274c3b91b2 0x16042f885e502b2)) (q (w 0x1940ad4c658ad2 0x36de73f87651b4f 0x1f52710c04f04ad 0x1db271ec64d0206) (w 0x139c21b843f12ba 0x160c4c08d8d0b7a 0x15a4544850d0b02 0x1db6392812512de))) (q (q (w 0x1db2721c3e91035 0x228c459864d0206 0x9cc194464d9c7a 0x2b5c3818e3d83fe) (w 0x163c3d0879b0b76 0x1d843f4807908ae 0x49473f8c690eb2 0x162c2118123023e)) (q (w 0x85c32d4e4589ce 0xbc47782570cc6 0x185c7228439004e 0x162c22a88f90e6e) (w 0x234c47d88f70ad2 0xbc3b94e87824a 0x3a1c22e8c69004e 0x46c19b88d30656))))) (q (q (q (q (w 0x2c2c091811f024a 0x139c392858b0846 0x1dce2b485810b06 0x108c22e897918d1) (w 0x4448d8e449d0f 0x108c091811f024a 0xcdc74389790b16 0x48c08f85690b16)) (q (w 0x16042c1877309ce 0x1dce58585690e4a 0x964116c2710459 0x25e656b8db103fe) (w 0x9c414983db07fd 0xf6e6d881ff04e6 0x1dce32681030ee5 0x16025e9c3cb17a5))) (q (q (w 0x1dcc081856918ae 0xe5428484c88ee7 0x39fc0088c691236 0x162408f81250842) (w 0x4940dd87ea9237 0x24fc273891b1832 0xcdc32685830b7a 0x1dcc2b485810e4a)) (q (w 0x6e45e98c3a9c8b 0x6dc2f882d51c8a 0x9c0178c1904b6 0x1c94092891b0872) (w 0x1dcc2de864d066e 0x160c27385cd127e 0x259a5e9c5690b02 0x14fc3368c3b8daa)))) (q (q (q (w 0x1f5c2ae87f7095e 0x256c497895310b2 0x28a422186810d06 0x1e403680730be2) (w 0x56422a850d00c6 0x139c5e9859102b6 0x160c2de84310842 0x19342b487250b02)) (q (w 0x1d6467947738ee6 0x2f4e27085fe8faf 0x25e2679c80f0e05 0x1d643b087a10f36) (w 0x38646d882569c8b 0x1d846e7879b043e 0x181e30389529d0f 0x36c612b8db104b1))) (q (q (w 0xf6242fc85f0ea1 0x40c3b943d9857a 0x9c2448c688ee7 0x47c0918e271d17) (w 0x19343928b0b0b16 0x16042c184e71146 0x28a274ac7730ad2 0x56c28680270912)) (q (w 0x9c0af4e998b22 0x160c2c08c650be2 0x32e444f4c658ad2 0x3a64754c1251d47) (w 0x19343928e950b7a 0x160c27388b31146 0x19363b985690b02 0x139c4b785bd1d31)))))) (q (q (q (q (q (w 0x25be2b485810b06 0x173432689a51141 0x19363b985690b02 0x22c430b872f1015) (w 0x229c634804308ca 0x1dce22a88af1146 0x1b723ebc50d0fad 0x40c326480b85e2)) (q (w 0x3a5665c88b88c9b 0x7cc755c3bd0681 0x3abe00d88889d5b 0x3ac658581251d29) (w 0x174c16d8a2112a9 0xa6419086950f66 0x7cc53e83410d02 0x207421b8eb11b8e))) (q (q (w 0x108c08f87611cfe 0x2c2c09187250b16 0x15a42c0858309ce 0x3ac665c88e492ab) (w 0x31a422b85d30b1e 0x108c08f812512aa 0x2c2c09187250b16 0x15a42c0858309ce)) (q (w 0x3084421458f8206 0x6dc46388c10372 0x25540c9834092ab 0x1ccc1bc4c218b9a) (w 0x10e40178c209d67 0x41c60c85810b06 0x163e32685690b1e 0x3a623eac7d51d29)))) (q (q (q (w 0x108449f88cd1236 0x1a1419187029237 0x56c4b78e8b0d0e 0x181c2644c218b22) (w 0x57c2928509036e 0x121403c83950b62 0x47c2c48e7f18d2 0x108449f814f0b0e)) (q (w 0x16f449f891b1842 0x160c27384210b9a 0x1f54303c5690b02 0xb6c4b447d58e4a) (w 0x1ecc40e84c90d2a 0xc847268db70ec2 0x186c53e83410646 0x1f546e381f30d02))) (q (q (w 0x139c21085bd127e 0x181c2b485810b06 0x181e2c7864d0e4a 0x3aba30dc7610651) (w 0x181a3eac0150032 0x255460c46078206 0x160c21c85810b9a 0x181c3268569020e)) (q (w 0x53c1cb85c29237 0x1e843218ad6927f 0xac44ed87ab0a26 0x25824aac25704b6) (w 0x239432183e31d4a 0xa3449f89550d06 0xc7437f832107fa 0x85c48d8a7d0682))))) (q (q (q (q (w 0x46c2c4825704b6 0x36340ad84e7005e 0x30642c085830b7a 0x1c000810700da) (w 0x15a4392858f0c0e 0x141c2fe40078c9a 0x23340a88e7f0992 0x162c2118651020e)) (q (w 0x163e58585690e4a 0x2ef42c7843d1505 0x15a4585865102a2 0x17e42708c688b1f) (w 0x11742318c4f0afe 0x1e843cd858f12f2 0x54c73f87590ec2 0x2334328810702a2))) (q (q (w 0x2c2c091811f024a 0x15a4392858b0846 0x17fa0a8c569147e 0x40c632458f8392) (w 0x19340a888bd119a 0x15a40038a3f000e 0xeec0fb8340800f 0x228c3b68ea282a3)) (q (w 0x193444e81091166 0x3aa44b74607800e 0x22cc45187250c0e 0x1934003889d0212) (w 0x332c69f88308c0f 0x49c469837f03a6 0x32e443240d581aa 0x327a48dc1270c9b)))) (q (q (q (w 0x21dc49fc72f0d8a 0x246c3b284c908c6 0x3438e8745144a 0x15a4392858b009a) (w 0x181c431895584f6 0x10fc27385cd1616 0x15a42c085830ba6 0x306665c88d8977b)) (q (w 0x1ad460d824d1649 0x237a5f9c2ed17e6 0x2fcc2004c219686 0x362c13c83b7074a) (w 0x11a430987eb0e06 0x1f84410812701b6 0x13243f687c30eca 0x1604273800d0e4a))) (q (q (w 0x160c21b843f009a 0xdfc5964c658ad2 0x156c2554c9f84f6 0x362e2d58d3f8cce) (w 0x78a449c9c51125 0x13cc5094db783a6 0x1d042d58db7123e 0x24b460189329b6f)) (q (w 0x1a3c36a8db79b6e 0x10dc30c871d0e82 0x143c28385cd1b8f 0x174c5de8c6508c6) (w 0x181c58585810b06 0x3a662b487250b16 0x1cbc46a8bff12ad 0x118c74c88f512a2)))))))) (q (q (q (q (q (q (q (w 0x181c63285070a1e 0x1734392858b1616 0x9ec2b485810ba6 0x319646a88d097ff) (w 0x143c23188cb1a7e 0x3a5274cc4550a0e 0x3a642648765024e 0x231c52d88bb0b56)) (q (w 0x10c4303800d17fe 0x1c942c5804d09ce 0x174c21f86191616 0x2ef42b485810b06) (w 0x2ffe5a188d8977b 0x35fa390c72110c5 0x231c52d8e998b56 0x18643038721134a))) (q (q (w 0x16042e68bbd1d4b 0x373a5dec5690b06 0x36c00887b116de 0x130c26386850e06) (w 0x10fc21b8bbd0d0e 0x160c2738607001a 0x1c942c5804d0b02 0x25e23d8cb0b0ad2)) (q (w 0x1f043f687950f46 0x1a6433686f0977b 0xbc176825a9d53 0x3a2c48e895510fa) (w 0x1734006891b0ba6 0x1c942c5804d09ce 0x21d44318b0b0ad2 0x1d9409389789237)))) (q (q (q (w 0x3abe264879d0f52 0x15a42c0891b0b05 0x246c4d288669237 0x15a42c085cd10c6) (w 0x23bc4e280d49237 0xd646d840d598d2 0x174c7574eb58e06 0x35422b848908ba)) (q (w 0x35602684e71176 0x1fa43ca87a912f1 0x35447a46158c2a 0x118c2e98a2881ab) (w 0x9e45d647a989ce 0xbac0df873d07b6 0x1fbc260807d0e06 0x15a43d4846912f2))) (q (q (w 0x31a409387d901b6 0x1e7c3e3800d009a 0x1dc43ce87d30fba 0xf6e27384430fb6) (w 0x185438185bb1779 0x3ad230ace4501b6 0x1dc63f4879b0b76 0x49c3b287610992)) (q (w 0x115c244845d0c2a 0x342b480d507b6 0x23d206ac04d09ce 0x247446843db9126) (w 0x27d409546159192 0x4aa3d4c00d0fda 0x118c56b87a70ec6 0x1ea602685d30f52))))) (q (q (q (q (w 0x16ac3e3c55d1425 0x36dc48e89331652 0x32424fac2ed0e3a 0x24a44a889570cc6) (w 0x1ea410f89f5129e 0x85c1ed82ed0c2a 0x9c017825b04ae 0x2c2c06a80030872)) (q (w 0x162c22a84e70b9a 0x95206ac5690e4a 0xbc12b43db83fe 0x3a2c22e821f18d2) (w 0x10e422b8de28f53 0x160406a858293eb 0x181c3d8891b0ad2 0x2ca634b86d481ab))) (q (q (w 0x27d43b287610ee1 0x1ea474585690872 0x1dc6273804d024e 0x17344d0c9a11d29) (w 0xf2c20e4bad87ea 0x324674c88c0977b 0x2eb43b889a5118e 0x1c942c585cd001a)) (q (w 0x246c06a8b0b0ad2 0x15a42c085830c0e 0xbb45c540d58f62 0x1dc448e89668ee3) (w 0x15a42c085cd1237 0x354466895b189a 0x15a42c085cd0f62 0x118c10d89da81ab)))) (q (q (q (w 0xde01b87ae8437 0x1ec63d781ef04a9 0x1f14709882917e5 0x2d0c4744bad85ae) (w 0x203c1cf800e97e7 0x1be41268624801f 0xff419283a906be 0x1c0a6dbcc0707f6)) (q (w 0x187c3d98401073e 0x96c10c835b06b2 0x3a2434a8db704b2 0x1e2c001812a9b6f) (w 0x139c0068c4f1452 0xe0c5d24e898b9e 0x16042eb80d4974b 0x90432d40d58ad2))) (q (q (w 0xf741f082869d33 0x38d2757c27b06e6 0x8c62e4e35821a 0x8c015825a98bb) (w 0x224c22b8e349d6b 0x219c47a88fb0b9a 0x162c02680d7001a 0x3ade58585690e4a)) (q (w 0x35c006810d1391 0x15a4392858b009a 0x34e44264eb99616 0x1a1c34287029a73) (w 0x78e0f18d389d77 0x256a4aac87912a9 0x78c22b8e3517ee 0x74c2be85cd123a)))))) (q (q (q (q (q (w 0x28941f98b1a83c7 0xbb40e981e310ba 0x13406b811b05d6 0x9ec2e6871d0e8a) (w 0x7bc23187e883c7 0x9543818e350f5e 0xd5c1ad880f1d76 0x15a41ff83d507ae)) (q (w 0x1d942e981990322 0x35c086876114a2 0x254c6f24b1b809a 0x6442e6895503c6) (w 0x1d842ed85d30332 0x2c6c02680d7021a 0x3458585690b16 0x181c75b8eb90e4a))) (q (q (w 0x143c36a41e381aa 0x27146c149558a0e 0x162c2bf80630912 0xd4269cc5690e4a) (w 0x237c75ec38903be 0x1eba75fcc2710ca 0xeec1a042d985b2 0xa341a04ec183da)) (q (w 0x10dc7224ec383da 0x17743ea4e45805a 0x3a942d58ae91992 0x218c502861914b6) (w 0x9ec30388c707ea 0x185c3368ac49d8b 0x1a52763c6390c6a 0x7cc47683410532)))) (q (q (q (w 0x2384520895e9d93 0x117456b4a4184f6 0x31c6ec4ecb8912 0x18e2767c25b1d9b) (w 0x2b40304ed18d4e 0x86c3d18ad69da7 0x23a276ac2570f5e 0x2aba76bca5f123a)) (q (w 0x3b6633086b90c2e 0x272276dccb911c1 0x1ccc5d24edd801a 0x31a42e989f49dbf) (w 0x139c00681f103e6 0x95410d88fc9dc3 0x1a543d782db0ba6 0x3b2c63488ed1c9a))) (q (q (w 0x29443ac881d0f42 0x16042c184e70eca 0x15a4392858b009a 0xc8437f83411616) (w 0x174c76a421b867e 0x95c12d8ec30562 0xcfc190821b004e 0x160c273800d1dc2)) (q (w 0x1c942c5804d0b02 0x1fba10dcb0b0ad2 0x23f622b845d0f8a 0x33ca761c71b0e89) (w 0x33ce22b88fd0f8a 0x1cf4765c7ef0e05 0x28a43e987d908c6 0x174c1dc8cf30886))))) (q (q (q (q (w 0xc8c19f833d03e6 0x139c006821b0006 0x1c942c585810b06 0x246c47d421b8ad2) (w 0x1ccc18e895b174a 0x21e44728ebb11da 0x16042e6821b0d02 0x1c9406a8b0b0236)) (q (w 0x2cea10dc6070ad2 0x9ec501473d84f6 0xb9416d87ae9407 0x2e9627686969677) (w 0xb6276aca031d65 0x19b431a42d985c6 0x34e443342e38d32 0xac46ec82569a73))) (q (q (w 0x3452887af05b2 0x17340f186149dc3 0x11742448e4483c7 0x3b8e59a834a9c8b) (w 0x34fa772c37f0656 0x23fc47788f9138a 0x232a69fc8f510ce 0x231c4688a5b1b16)) (q (w 0x1be41d44d8b8862 0x1be676682588753 0x3b72766c2e11775 0x181c75c4edd81ae) (w 0x3437c421b8436 0x3b9e39d87028df3 0x139c4fa87ef1c3d 0x273c2c0858303e6)))) (q (q (q (w 0x1c942b4831f1d76 0x8643d74ee988ba 0x139c6344eeb84aa 0x2452776c5810b06) (w 0xe7c3fe4eef843e 0x224c43345bb8b76 0x1cfc31c489391ea 0x3b847754ef18e36)) (q (w 0x4440f889ce9dc3 0x30d47748eec9dd7 0x3bce77587610ad2 0x3b3a15dc2bb0155) (w 0x43c7794ecf801a 0x4a40938607001a 0x257c4d489589de7 0x1c345f64ef584f6))) (q (q (w 0x39c34c8ec71de2 0x3bc25f6c27b0e36 0x3aec71a4ec78c2e 0x95424483590afe) (w 0x129447d4ef784b6 0x38d277cc879119a 0x3bee21b8a4d17ee 0x5ec6ec81bf033d)) (q (w 0x31a425b84bb1d0e 0x15a43928b1b0afe 0x4a40938a510f1a 0x16ac5624efd801a) (w 0x5b46c18389118e 0x1be40db8d390e42 0x18c2bf8c6909c2 0x2ac71a863d043e))))))) (q (q (q (q (q (q (w 0x162c08d8dcf1d0e 0x1df407885690e4a 0x2c2c094812714a2 0x390c4654d83801a) (w 0x17140c483fe9dff 0x3bbc0df86fb06ae 0x1ebc1928ee68313 0x1c144d743ff8d66)) (q (w 0x231a777c7411dcf 0x3bbc75b4f01934a 0x96c310857f0b9a 0x1a3c00685691bb2) (w 0x65c0c880c69ddf 0x5b41c48ec4818f 0x46c3038d390e42 0x162c77980d501e2))) (q (q (w 0x86c2bf8b0b0e4a 0x224a69cc0630ad2 0x162c77986071d4a 0x86c58585690e4a) (w 0x373c35a8c0c9d4b 0x1c0a781c7651056 0x3c1e1af8f05874a 0x936192824d0c3e)) (q (w 0x2f2c65b84a51d89 0x3bcc30385dd0bbe 0x2c2c2b487250b16 0x12944634ec58436) (w 0x3a92784c87311ea 0x162c7798f091d8a 0x86c58585690e4a 0xe240b64ea58c0e)))) (q (q (q (w 0x3c0a762c1d11b16 0x67a785cdcf1816 0x100438181cd074e 0x36c4062835b06b2) (w 0x38d42bf8489090e 0xa5413882750156 0x1df477b81ff0526 0x1e6c52887930f1a)) (q (w 0x27d2055c00d0ec2 0x3aec3818c070e76 0x12242198db106b2 0xfd417681e30afe) (w 0x11743f780ab0f36 0x35422b800d0ec2 0x49c094858b1de6 0x15a4303821b1616))) (q (q (w 0x7340cf40c58e4a 0x1ebc16c828d051e 0xd6438183a70e76 0x10cc4fa8db10432) (w 0x3be471a857f0912 0x1fbc05582d5018a 0x3bcc06a845708ba 0x1e342b487250b16)) (q (w 0x1d843cd8a510f26 0x4a4303800d024e 0x3bf2055c21b1616 0x3aec3d784eb0526) (w 0xf5c1ea8c6904aa 0x290c2bf835b06ae 0x29442b487251636 0x3160068129024e))))) (q (q (q (q (w 0x360c10f827107b5 0x12dc25e84eb1b9e 0x15a4392858b18d2 0x3409387610f36) (w 0x2332138cb0b0252 0x9cc3fe4275989a 0x1fbc1ac81ff0e06 0x144423186f91d9e)) (q (w 0x64413a8e350a0e 0x15fc2e681970ba6 0x1c942c580c504e2 0x1d843cd87650ad2) (w 0x2c2c094800d024e 0x15fc25b8c68818b 0xbb46ec81e31d0e 0x49c00683f505d6))) (q (q (w 0x35405580c50252 0x15a4392858b1de6 0x78e303821b1616 0x33b41af83a3033d) (w 0x376405f82d9064a 0x13ac6e78e87043e 0x29442be8c69096e 0x118c77f40bf801a)) (q (w 0x3adc71a8721094a 0x78c77c80bf0afe 0x3405580c505aa 0x3543038129024e) (w 0x15a4392858b1de6 0x3bea055c21b1616 0x171205fc56908ae 0xd7c37c86fb030e)))) (q (q (q (w 0x3c0c29e82bd057e 0x303410f87650ff6 0x6dc1ff800d1b9e 0x37640f781891a72) (w 0x38645b782550d06 0x373c10f8c0d0c26 0x49c09480bf14a2 0x3542be8607001a)) (q (w 0x15a4392858b1de6 0x2ac21e821b1616 0xf5c1ea87b0818b 0x307a0c3ca4306b6) (w 0xe2412d818983d6 0x1c847628d8b00c6 0x118c36d81871a7e 0x31426185070a1e))) (q (q (w 0x3c422a811b0862 0x2ac05f861914a2 0x1c942c58ef301aa 0x2c2c09381290ad2) (w 0x316303800d0436 0x3bbc3d783a90c45 0x8641ad835903de 0x144406386f91d9e)) (q (w 0x64458d8e350a0e 0x2fdc0cc81970316 0x2fc52880c50afe 0x162c77980d50156) (w 0x49c09485690e4a 0x181c006821b1616 0x1ebc1268c1a818b 0x302c17286830d9e)))))) (q (q (q (q (q (w 0x29446e78f0b181a 0x100c0c28db6818f 0x301c6ec83d5076e 0x20743b082eb05da) (w 0x130c752800d0eca 0x2fc21e80c70a0a 0x162c77980d50156 0x49c09485690e4a)) (q (w 0x181c006821b1616 0x32420c2c0c505aa 0x3adc7848721094a 0x17340cc81911bca) (w 0xb540c2857f17ee 0x2ac05f8761018a 0x1c942c58ef301aa 0x2c2c09381290ad2))) (q (q (w 0x434303800d0436 0x2c2c2c58ef301aa 0x2ae2b487250436 0x2fe47b891d11fd) (w 0x31647b8a4110e9 0x61647782e311fd 0x2aa0c3c3830819 0x175c055418b9546)) (q (w 0x1340168edc832f 0x18544d280be83c7 0x17e40e08dd8817f 0x31a425b84e11d0e) (w 0x1340f18809001a 0x35c2bf858b005a 0x181c2b487251616 0x65c0c580d50156)))) (q (q (q (w 0x86e1f4897e83c7 0x93613d8c251175 0x9c6465821b11a1 0x3862147c389068d) (w 0x141c6c28dd9018e 0x3ae42fd85f70382 0x15fc21f87650fce 0x181c0068197149a)) (q (w 0x35406b81e30156 0x1c942c5804d0316 0x2d72055cb0b0ad2 0x24743a088e90d4e) (w 0x3b6c063c27b0e36 0x15a42c085cd01ab 0x10cc22f89f48317 0x1d2c1d589dc832f))) (q (q (w 0x18c4151870d0e9e 0x1a6438d866d05c6 0x34220f1c27b01ce 0x43c0c542bf8b56) (w 0xb8e65c88de8317 0x95a172c0491c41 0x43c75643a3808a 0x164402583a28753)) (q (w 0xea40c542e585ca 0x253c0ef88f68317 0x31648e8875018a 0x3121d1c0c712bd) (w 0x16042e683a3147e 0x2062062c10f0ad2 0xc8c76483a394a2 0x160c19f8c41087e))))) (q (q (q (q (w 0xb9408781f30b02 0x1c940c580c503e6 0x3162b48607001a 0x1b7440085ef0bd1) (w 0x3b042738b990f86 0x1dc42c085830b7a 0x1b720c5c2ed12d2 0xffe27083db89d2)) (q (w 0xf6c26445119452 0x43c0c543db96e6 0x2ac303800d0ad2 0x2fac47b40c5818a) (w 0x14f6761818b91c2 0xc8c1908b690c89 0x238c0f881ed0dfe 0x1cbc3578341067a))) (q (q (w 0x1d3c3a883b30e66 0x343f583e90a7a 0x77c0c3453d8b9a 0x21e44a988fb11ca) (w 0x14f42c0418784f6 0x14f608781870ad2 0x14f22e2c06304b1 0x181c2b48725147e)) (q (w 0x1a424a40c5818a 0x7b41e083408a7b 0x2e1419187648bf3 0x160c476833f087e) (w 0x164237cc1f30b02 0x10fc191850d1392 0x15a42c1833f0df2 0xb9408781f3001a)))) (q (q (q (w 0x15a439280c503e6 0x37a062c0ab0c0e 0x19243f740df824e 0x132410c87030a26) (w 0x1d9400287f11dd2 0x37c00887611dda 0x3aec77583b9031a 0xcf42de8be10e4a)) (q (w 0x16042c184e7063e 0x1be64e781ed0ad2 0x23da3c9c1270b21 0x43c37c4185830a) (w 0x3140558607001a 0x1be40f98b048df3 0x1ae470740c5818a 0x366237cc72f0c2e))) (q (q (w 0x87c32447b1801a 0x2c1c24489788fe3 0x1d9406d87fb8b22 0x372417b48098886) (w 0x164420180c30c82 0x3a242f785f10ef6 0x9cc13c839d0f62 0xe8412b825b15ae)) (q (w 0x10e401380290652 0x1f4c4048003005e 0x13243cd87a70f7e 0x3439287c50f82) (w 0x16042c184e70b7a 0x1e9456b40298ad2 0x27243c3802f004e 0x164432180db0256))))))))) (q (q (q (q (q (q (q (q (w 0x1c94014850d0a26 0x15a42c186ff001a 0x30e3cd8e3c8053 0x110c28685090a79) (w 0xb9406187d90f8a 0x139c01480090002 0x1c942c085830b7a 0x21aa014c00d0ad2)) (q (w 0x3c0447a40c3827a 0x2ac30380288257 0x1dc40c34029818a 0x16042eb896b12ce) (w 0x259a0c3c8e50ad2 0x61c4664279976a 0xa601480c50c0e 0x31a0c3c4e71b31))) (q (q (w 0x14242898edb11aa 0x31e2e6800d030e 0x31a0c3c29704b5 0x1c940148ebb0c0e) (w 0x16042c180ab0b7a 0x1f643cd40298ad2 0x12c24a8db10886 0x14342848591008a)) (q (w 0x12c2c840c78002 0x1e6c22f80691b62 0x406387c51452 0x173401489a08653) (w 0x194406285690b02 0x6640c884088053 0xe762e680d505da 0x17742ef84b90fa9)))) (q (q (q (w 0x9ec463861511a2 0x9ec13c88e48a7b 0x1e6c3d387fa84f3 0xdfc771465181ae) (w 0x1c74195896b10fa 0x78c474477b84f6 0x1dee3bd88e111b2 0x15a44e48e450b21)) (q (w 0x31e23c3c02d001a 0xb940f58ef10e1a 0x23a437980e70f0e 0x10c42b4877b1972) (w 0x3a5406a80fb1db6 0x21ca06ac27b01e2 0x1e1c634477b9842 0x1d3c39788e31826))) (q (q (w 0x32e407d8a4307a6 0xffc016800d0e4a 0xe742bf80d505da 0x22ea06ac5690e4a) (w 0x219a1cec8b917d6 0x1c7475f88d31dca 0x9ec07880d5073a 0x1f14328878681ab)) (q (w 0x15a401684330652 0x3428883ff801a 0xffc51445119d6a 0xb921ffc02d001a) (w 0x36430d862f03d6 0x21e475d895b06fe 0x9f6078800d04fa 0x35230dc0fb1c69))))) (q (q (q (q (w 0x35601480c50c0e 0x19464b58bf310f9 0x9f432882ed0a21 0xb42f185e50ad2) (w 0xffc2708e1684fb 0x17942be827d11ca 0x175c2bf427d8bc6 0x3a542b4827d07ff)) (q (w 0x2d0c433427d8e4a 0x105a328cc270a23 0xe241f483cb03a2 0x9f4328886511a6) (w 0xa406a80f11d2a 0xa606280ab0c0e 0x182c3a085251a89 0x1c6c463861505da))) (q (q (w 0x17340e980d59192 0x9f62b48581118e 0x232c56286af0fe1 0x26bc1f4872f0ea2) (w 0x22ec6bf85ab0ca3 0x1c94463886304fa 0x9f62b485810b9a 0x25943c3c93f1449)) (q (w 0x1d041558ef5123a 0x1e9613d871d0e8a 0x25a23d8c6610c61 0x144c3f887a505da) (w 0x256a3fdc50d0f7f 0x20263fd8d991236 0x202248dc1271741 0x1e1c47c48098e4a)))) (q (q (q (w 0x9ec38e89a50e8a 0x143428987f10f0f 0x25e600682751b32 0x1d94017802704ad) (w 0x20244bc49a19b56 0x17342de872504fa 0x15a42c0858309ce 0x1be4468427d801a)) (q (w 0x373a404c8c91196 0x1d3a4bcc02d032e 0xe241ef834b0e22 0x253c47a8d590796) (w 0x277613d871d10e6 0x2b143978e110a79 0x1246d849f5890a 0x1e74551c21d1483))) (q (q (w 0x344fa8af518d2 0x9f407d802d119a 0x87c1ac8eca93eb 0x1d8403187951b62) (w 0x46c094816d0eaa 0x12ec2df89f50b22 0x3c400685690e4a 0x218c0e980fb005a)) (q (w 0x16424fac27d118e 0x1d64094821d1482 0x27d42f44a418f2e 0xb407d8a411002) (w 0x1c942b4800d04fa 0x27d428287d493eb 0x74c06a85df0bba 0xe3c13d88c710c6)))))) (q (q (q (q (q (w 0x2ac014835307ea 0x3523eac0c50c0e 0x74c3ea857f0b9a 0x3142b488c710c6) (w 0xbb436e40d58c0e 0x121c58387a50fab 0x1f7410f846893eb 0x1e743e98aa31342)) (q (w 0x12ec2638af50886 0x1d0434789f48fbb 0x3b1c4b249f58e3a 0x3bd40f58bed069e) (w 0x1ecc63a825b0512 0xc941aa8219180e 0x1e543818db1063a 0x1d943aa87610fd2))) (q (q (w 0x1c74078800d0e4a 0x27d407d802d0862 0x12242b48b0708be 0x2b5e37989a893eb) (w 0x1c942c489f50fb9 0x16fc263802d001a 0x1c0c1ab8c7493eb 0x1d4257ac7e90f4a)) (q (w 0x191c35786ff185a 0x19ea582c21f0fe2 0x18d4386861718f2 0xa2439f8ef50c72) (w 0x9540f581ff069e 0xd641ab8c0718ea 0x2bd4381831d064a 0x1c740788b050fd2)))) (q (q (q (w 0x1e543b087650862 0xb400680d70eaa 0x4a4062835784f6 0x181c2b487250b22) (w 0x35c0948c69090a 0x12ec2df89f50b22 0x342b48725098e 0xb406280ab0c0e)) (q (w 0x366421984688e7f 0x36ac2c88ebb043e 0x1f8c004812701b2 0x17a440088051482) (w 0x342b487250e7e 0xb406280ab0c0e 0x31d456b8c808e7f 0x5400d83d51072))) (q (q (w 0x177c2ee87fd0032 0x3406b876506ae 0x5ba1abc27b005a 0x21cc2d68853039e) (w 0x18c03b83570fc7 0x35c6348485148e 0x1fec2c887f10236 0x130c2868513018e)) (q (w 0x1cfc28284b70982 0x15a43928587005a 0xa413e80f1001a 0x35430380ab018a) (w 0x1cfe2ed8d9886af 0x2ff23fdc5b70ee2 0xd8c1ae86ff07ae 0x205c3fd87a5043e))))) (q (q (q (q (w 0x14342c485e9100a 0x1fee2db85cd0e4a 0x17a4400810d1481 0x1fec2c880d70b6e) (w 0x15a4392800d0afe 0x17343fd87bf04fa 0x15a439283570afe 0x2ac0628029001a)) (q (w 0x100a06ac0d50c0e 0x1f5a1abc1990322 0x11945838dab0fba 0x1b0c64047bf843e) (w 0x1cbc37c874b0ff7 0x21dc75e88f893eb 0x3bd42ef89f515af 0x1e9640487a513ba))) (q (q (w 0x1e9459d81870db1 0x8646d687af0512 0x1c0c6d88325042e 0x29443aa87e90f2a) (w 0x117c24384890eca 0x131c2da85bf0fba 0x290440088210bd2 0xb407d800d0ad2)) (q (w 0x15a42c487bf01e2 0x22ea0c3c02d001a 0x1ae43fd427184e2 0x2b5c3d2c72f0e96) (w 0x2fe05f85df04e2 0x7fc14a8293033d 0x73405f8b3b04aa 0x36c403180770fc6)))) (q (q (q (w 0x1c0c242832506b2 0x16d42df85c118d2 0x1e542f484c70976 0x1d543c888010fd2) (w 0x4a4520876514a2 0x1644582811b01ae 0x342b48587030e 0x2fe078802d0afa)) (q (w 0x32da0c3c6511175 0x17742ef8bcb1d7a 0x1dc3f181870f0e 0x31a42428a4700c6) (w 0x1644582811b01ae 0x141425b850d018e 0x342b48587017e 0x1ec205fc02d01e2))) (q (q (w 0x234438d80c78c2e 0x73646488cb1326 0xa1a138c27b07bd 0x9ec45f428784f6) (w 0x194613d8a7487bf 0x26a23c8c27b1581 0x9ec4fd47b184f6 0x1f7613d8b3c8f7f)) (q (w 0x2a6a3f1c27b1449 0x9ec59a47fb84f6 0x202613d8b2c9003 0x27aa45fc27b157d) (w 0x9ec1f549a984f6 0x5613d801487d7 0x2bf24eec27b16a5 0x9ec56149eb84f6))))))) (q (q (q (q (q (q (w 0xc2e13d830a93eb 0x6a00cc27b0031 0x9ec540401b84f6 0x289613d8bf493f7) (w 0x2fa253ac27b188d 0x9ec61c4a8184f6 0x1b8e13d86e29537 0x31ca55fc27b15e5)) (q (w 0x9ec63b4ac184f6 0x2b5e13d8b4a9587 0x1032579c27b15f1 0x9ec3fa440d84f6) (w 0x2bd613d8b5c8feb 0x353257cc27b1699 0x9ec4e54afd84f6 0x2c6e13d8d369397))) (q (q (w 0x37fa596c27b1ba1 0x9ec5344b3584f6 0x225613d889494d3 0x1eda13dc27b1475) (w 0x1e643c082d90516 0xb94551894b064a 0x1f7c4bc819717c2 0x28ee01685691482)) (q (w 0x252c19287991675 0x65c3ef8be11546 0xb42b48a4112f2 0x16dc006873e9547) (w 0x2fc2bf85cd04ea 0x1c9400380ab04fa 0x31406a85690052 0x269477f473f8496)))) (q (q (q (w 0x1434284848f1126 0x2fc2bf85cd0e7e 0x2ac062827d01aa 0x92c0148725000e) (w 0x143471a473f8ad2 0x87c5828dab15f6 0x15fc2e682750e7e 0x343928569017e)) (q (w 0x314014827d01aa 0x2fe12580070156 0x9540f58c170309 0x35638e831d06b2) (w 0x1c0a0c2c3251e0d 0x6143fe82d901aa 0x29443b28db11bb2 0x35600687550f2a))) (q (q (w 0x7046ec82f704b5 0x9cc1cf81ff033e 0xd6438187fd074e 0x1e3c3b280d50432) (w 0x343aa87950022 0x1b7415a86b68023 0x13a427580110daa 0x13242c884e10866)) (q (w 0x17943b289790fd2 0x3c405580bf0bc6 0x20843dc857d0862 0x314014802d1482) (w 0x15a41258007001a 0x2a8c51d40118e4a 0x15a400881290b22 0x1c00680c50e4a))))) (q (q (q (q (w 0x2fc2f185e50052 0x1e42008c24b0156 0x256c47d838903a2 0x92c003801110f2) (w 0x35677f88ba8023 0x109c3e78c2f0e05 0x33ca139c7df0fce 0x11a421988fd1e0a)) (q (w 0x164475d821904e6 0x49c06c8dab1236 0x15a406a80110012 0x1c00680c50e4a) (w 0x2fc2f185e50052 0x17fa008c24b0156 0x10cc6ec82738382 0x178c2f284c909c2))) (q (q (w 0x26842be80ab017e 0x2bec3aa87951b62 0x1c00687251b56 0xa4016821f018a) (w 0x1ea43f8427d8496 0x9f425e82d98d06 0x4410f8dab15f6 0xa4003800d0e4a)) (q (w 0x2fc2b483ff0496 0x4605f85690eae 0x1d940e18bd30991 0x252a13ec02d001a) (w 0x138421985ff07f6 0x874194859106ba 0x29043ef827d0252 0x3406287250ad2)))) (q (q (q (w 0x178c2f28029000e 0x2fc008824b0156 0x1c0a17bc02d0afa 0x33ca1cfc427101a) (w 0xe7c3ef84690866 0x36448d859107aa 0x15a417b8009024e 0xa4003800d0e4a)) (q (w 0x2ac05f85e30bca 0x259a17bc0110496 0xe7e3b889611806 0x203c20383550e05) (w 0xffa1aacbe3180e 0x441cf856905ee 0xd544d042f7817e 0x1f1419487ef1bca))) (q (q (w 0x160c2f885d5189e 0x15a41cf82f70b02 0x1c00680c50e4a 0x2ac2f185e50052) (w 0xbde05f80110496 0x36c4270848d18d1 0x70c3ca857f0bfe 0x3462e87550bae)) (q (w 0x268416c84c88653 0xca42c085830baa 0xbdc10f8dab15f6 0x2fc2f285e30022) (w 0x2ac39285690052 0x92c003800d018a 0xa609980c28023 0x219205fc4690b21)))))) (q (q (q (q (q (w 0x95216cc37b0712 0x234a17bc1eb05aa 0x76443943298a22 0x1dec463435583a2) (w 0x109e00a888887ff 0x23a2234c3d70f65 0x13ae43288d9057e 0x144643e87b110ed)) (q (w 0x17c60068a511dc1 0x1cfe2b480fb0b01 0xb9419482d90311 0x346fe8a51073a) (w 0x3a5475f87ea8313 0x10f439f87250312 0x1c06280ab087e 0x160407880110496))) (q (q (w 0x6262b4857f0ad2 0x240938b6f017d 0x252c15987b2817f 0x1644192835d03de) (w 0x2f8410e82e51d1e 0x1f8405f8a510252 0x17942f18dfd0f8a 0xf6472540bf8e4a)) (q (w 0x184c606821f030a 0xe244ee42d98e4a 0x354390835507b3 0x74c6648bca81ab) (w 0x23d44e285dd0bbe 0x3544338893148a 0x1864125856905b2 0x35216cc7cb01ab)))) (q (q (q (w 0x252c15987ab0f92 0xc941ae81ef0a1a 0x8741728e8f0b22 0x1f84528812917c2) (w 0x2fc07d872505b2 0x15fc21e800d087e 0x442b48581149a 0x1c05580c50312)) (q (w 0x20044d140d58496 0x269443388d306fe 0x31406a85cd073a 0x3520c4c24b000e) (w 0x186c2c142d98bae 0x186e62b80d4873b 0x186c6bf85ab030d 0x62400387250e42))) (q (q (w 0x3542e682d90256 0x2dba0c3c24b018a 0x2ddc7478d931d1a 0x3439285690c26) (w 0xb66008824b000e 0x3140c387871175 0x16dc0c482d90b9a 0x35612580ab01aa)) (q (w 0x1c0a005c00b0811 0x2eb47098613001e 0x3b7413e859101b2 0x3e00687c50e4a) (w 0x61e40783b708a1 0x1c0c3d683a11829 0xb9430f81c3030e 0x37f43e2800f0012))))) (q (q (q (q (w 0x29342bf843f087a 0x31439285690b02 0x17940088007001a 0x35412580ab0bc6) (w 0x10f405f400f8bae 0x15a4526857f087e 0x44003800d0156 0x3e2eb800f0496)) (q (w 0x1d042ad854f0d59 0x2fe38e89a70c0a 0x61e00a801b106d 0x74c5098cc91636) (w 0x20041a541898b56 0x1146195837f0743 0x2fc2ee85df0312 0xffc60c864d0b56))) (q (q (w 0x2c7c3f141898e3a 0x114446f461b966a 0x3140c444518e3a 0x29340078619000e) (w 0x15a4125858101e2 0x156c63241898022 0x62474a473f8a4a 0x2bd20c4c24b018a)) (q (w 0x218c432877b934e 0x235453b84ea8f1f 0x1434284851303a6 0x16dc2ed800d1b32) (w 0x35400883ff0ef6 0x3c0c485cd0f1e 0x92c00380c50156 0x16ac39f86048313)))) (q (q (q (w 0x3140c48e9487ff 0x1abc4b641898496 0x13ae3a787510e5e 0x1f8c1438ccd16fd) (w 0x1c7427583f307da 0x44062800710c6 0x1604078818907ea 0x1cfe12580d50ad2)) (q (w 0x255c3c7c6f30f61 0x3664284851311aa 0x3416c89510f53 0x10f40c480ab000e) (w 0x442b480d50afe 0x3c12580c5118e 0x1b5c74786b68f5b 0x1ed434787611056))) (q (q (w 0xecc1df87490f66 0x376470c47b985da 0x27423e4c00d1d1e 0x1abc36286d70fc6) (w 0x1f244a8872f0ea6 0xf543dc8409037e 0xbb452183d307ae 0x2c123dcc71d001a)) (q (w 0x25441578e8f1e06 0x268c3d8c7b10fc6 0x1c943dc89570de6 0x1d8449847b9801a) (w 0x1f2610f8e8f04aa 0x188434982e50be1 0x1cbc3a986af0dae 0xf5c1ea87c912a2)))))))) (q (q (q (q (q (w 0x1c941768a4307a6 0x1ec43a142e5801a 0x13f417289570de6 0x16d407d87b90bc2) (w 0x231c38e87ad0982 0x1c00680c50e4a 0x29342c08189001e 0x92c06a857f087e)) (q (w 0x371a172c0110ad2 0x1424289818905b2 0x15a42bf843d1b32 0x1c006800f0022) (w 0xb9439f824b0156 0x6c00c88388983 0x177c3d285f1802a 0xb9426087ad8bba))) (q (q (w 0x2354282818905b2 0x10f46cc85090a26 0x3c00885690afe 0x3540558007001a) (w 0xffc46044c18496 0x144c46a87ad0982 0xb646cc85050a12 0x2ac003800d018a)) (q (w 0x10f45268189001e 0x15a412580d50afe 0xffe172873f0022 0x87c3578b891c95) (w 0x1e9449644c1981a 0x182430585ab09e6 0xafc4b247ad8e82 0x1eb42ef87a5125a)))) (q (q (q (w 0x23542d588848f4b 0x1cbc357892d0cee 0x290c1e9874f0ea2 0x74c3d286cb05da) (w 0x161c26087a58496 0x90a3d6c71d0c32 0x5dc67484a90942 0x16ac397860d0e0e)) (q (w 0x230446581d30f4a 0x16d43d684c1071e 0x2ac062858707fe 0x6241a983f50c32) (w 0x15fc21880f1149a 0x1604172873f0022 0xb9612580d50ad2 0x25442db85db0f51))) (q (q (w 0x1fea1ffc00d118e 0x269c39784eb07e6 0x1f8a250c86310ee 0x247c370875107e6) (w 0x1d140e9860b09e6 0x1284254c71d0e82 0xb6430c800f07fe 0x62417285cd0b6e)) (q (w 0x314055801101aa 0x3192260c24b000e 0x1d2c29286af0d72 0x232c0e9872f0c16) (w 0xb641ff84a10982 0x1c17285cd0b6e 0x35400880ab018a 0x3e0c4800f0496))))) (q (q (q (q (w 0x2ae1c481d113b9 0x1dc41cf8c0d04f1 0x4430c80ab11f6 0x233400388790d06) (w 0x1e007824b018a 0x3e003860710c1 0x105a008c569171d 0xfc453140ab8ca2)) (q (w 0x105c1e189ca818b 0xd5406ac3e90836 0x16420c4c9c310ce 0x43c44e427988aa) (w 0xb9618f8be085b3 0x22ea1aac1290b21 0x1424247439f821e 0xb9464d43ff8a1a))) (q (q (w 0x13061e482708943 0x10842ff8ae11bcd 0x19bc38f8cea89d7 0x43c43146078412) (w 0x6421347078206 0xc14138473f8036 0x18ca3d2c417083a 0xfc413d47a98d3a)) (q (w 0x1eb608789d684f7 0xfc46af863b0369 0x18ee399883f0272 0x160408781030e41) (w 0xcb44e547b18ad2 0xf2c1a3834b07be 0xf144e543df8e3a 0xe340e889e50f4a)))) (q (q (w 0x1f2656189de8f73 0x1f2e00a801b1049 0x272c20d47cf9636 0x1e941e683c504e2) (w 0x1f261e587c88fd3 0x1fbe1c68a050fd1 0xd42406c1df0fd1 0x160407882d91332)) (q (w 0x1ee4003856903a2 0x40c43342d98f62 0x1fea3d8c2d91312 0xfcc68d480f9942) (w 0xd2c41fc7e31057 0x1c74379880f0e22 0x110b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,10779756650938334606390874889960962898313741484036),(3,5839167529),(5,9003074078432962150432),(6,548888),(7,92369177993301),(8,50583374045209),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,657604719426961424),(20,8264965587876461969504),(24,62871669684270893737582734),(25,1098940437995462673),(27,262474118076966323544475885574),(30,9002857885867424759941),(32,121509458256037),(44,1035941177416278159),(46,1108004270019068039),(85,7121298997548305203360),(93,1491011),(95,8412728728488490115253),(97,67706598095883977393995872),(98,1040432681274720422),(99,9003096605238333579460),(106,869295895300350112),(110,8412530502476195242009),(111,26297162090371741957390355),(115,16175112380),(119,65289669010057028514816133),(149,1008927269253021748),(151,8781618568467641073831),(163,609136019684333933426464112808),(168,454899300049461268),(193,119859586490514),(194,4353872999242873102374),(195,8043708269823003770934),(196,54710129021658808197644312),(197,125351036977206),(203,2150158273491421285300415744196626),(216,1013394588621217934),(230,7231934386406568001588),(241,132506520723652),(242,9076870067985376272585),(243,121501739794485),(244,1556591),(253,10773132750418941878276),(254,10773348923201055662084),(255,10773348927599370608644),(265,604186074354943536044875022504),(266,73752887558569537844977832),(269,16175128769),(276,727944410211952903635519995910),(277,10847144907794660253702),(278,10847144912193042309126),(285,130305551278212),(289,609136625549358428175966994566),(294,58035007166108946034851892),(303,73751411787513494880026761),(312,12953575596),(313,53332488618001),(314,120953460228148),(315,6678482547142590365841),(316,896281202871910422),(317,828762948294221974),(318,144295842330131336933054265578916734451718),(319,531481387455733807),(322,105565801316527),(323,12483674284),(327,7121289988698641997972),(349,1216014784571498502),(351,1085491218744606873),(356,16175128759),(358,66800826099900788803485832),(364,869245311456550976),(369,15033172022),(370,391858251249393671),(371,292766964148019217),(379,97317852356646),(389,106115355779217),(397,39881545868000115800210396658262999176),(404,864790638552858648),(410,9076897086833086128275),(412,30528771529025054283636789),(419,846777897163456660),(424,869295895300276372),(426,4353823459647710224391),(427,51131653275669),(430,34088551759894),(434,105007051751446),(438,1108016361492504727),(439,855785096552431766),(443,9002961468658854166676),(458,360328107062009881),(462,262471398990122488992511836166),(463,864790090206412821),(464,9002839870919159464084),(465,1643850149081956356),(467,155039394127890),(468,454910295971110953),(492,8412584591856715956377),(493,8275502924778873322417430557376560),(495,869295895300350100),(501,8892371076209278525576),(511,52232104517700),(518,106115221610656),(527,80273342496835),(531,65894058146388948185825332),(532,108311694327940),(533,109411205955716),(534,116008275722372),(535,124804368744580),(544,11953868503918762827780),(545,11953940561512800755716),(546,11953940565911115702276),(551,112163609419908),(552,8264956580677005606966),(553,125358017388676),(563,12027664488512367419398),(564,122105418783589787358388268),(565,12027736550504854511622),(574,1035945575865450695),(575,963883583378350214),(576,1035941177416278150),(577,1035945575865442438),(584,1108005919353659527),(589,8707894637619850805385),(592,1012661249408333507039676768277),(594,106115020226713),(596,1026944424864030873),(604,16510755023),(607,100617260679318),(608,106115691421877),(610,9002857885317668872340),(612,15053020595190753755202),(614,112709740839044),(616,35665710034617308832768041),(617,113809252466820),(619,19607857388480248734228877926404767748),(620,120406322233476),(621,382835107062530056),(622,106115154387079),(629,153825244147689484162164352089356153126916),(645,531481387455881295),(648,774702706308464664),(653,8302007724501015724182),(657,1071970524258156689),(670,9076608793777388912692),(672,134156593365165),(676,34155954870293305093595161),(697,15052948535398095282194),(700,9003056070092773687460),(701,119861130453138),(710,382843355748802585),(711,436899746759057433),(713,382838957635182617),(717,118761685827734),(720,1013428127551529110),(733,224308627218493),(734,52232909922324),(737,58035228545009892223819799),(738,75319768064038),(748,53331683287072),(760,1035947774888738918),(761,531481386717470727),(762,3910993502292410744876),(764,29140078370836),(771,72846230123373860933148820),(778,990890881585020980),(781,74355911604322505353216172),(789,574474002033395896488501248134),(790,1040449724912705686),(791,8449437548707872800916),(794,1062977070777794724),(797,6789226070776395014292),(806,10200989720),(808,106115557138606),(810,100617260548135),(814,436899746289025041),(831,3726625148993387438100),(836,32040334703960659788636198),(837,56826302738913760392159305),(838,454910297179234340),(842,1639371844329504812),(843,1639370194458083372),(854,1080994217999302828),(858,1648379043718479918),(859,1648378493358686254),(868,1080995317645164718),(881,1108018012437807285),(883,1031430430090764457),(885,454914145604149284),(889,16174719149),(891,328780366661976069),(892,132506655170726),(899,98966247743509),(912,106113073053720),(926,15973408940),(927,981897982156111924),(938,1751936540138848260),(939,53332018872340),(940,1769950938648330244),(941,13745237663752),(942,1044961022799356068),(943,1751958533056086060),(944,1823994134176776196),(945,3318039),(946,1842008532686258180),(947,59380406575172),(950,2150185508172285532132468093820948),(951,3318025),(952,62129588150313),(953,247753478934811069538917616339228595208196),(954,1761463),(956,3318029),(957,14765449397),(959,3318031),(960,30239858483222),(961,25994340200031293565616132),(962,7932955736241568268438),(963,120958426595392),(964,15839232179),(965,3350807),(967,16175128757),(968,1031430429889437856),(969,4353823459647710224403),(971,3219749),(972,3252517),(974,3350821),(975,3186983),(977,3252519),(978,869298094524932256),(980,73753367372096930460311716),(981,1769972931565568044),(982,6825984404749061259285),(983,1783483730447679532),(984,684597726734360640),(985,1819512527466643500),(986,1842030525603495980),(987,277330607695589446404865884176),(988,12953395353),(990,4353679326866038972454),(991,105015844151461),(992,14352044320389790793794),(993,14499618272979467206722),(994,14942340130748496445506),(995,1013428676904296593),(996,1085473625417883817),(997,8043708269822064246824),(998,1085494518219350184),(999,557138911847256997492134576168),(1000,3394583760615760257033),(1002,508966136890007593),(1003,237713202851742585349885444100),(1004,3318085),(1006,12953559214),(1008,3252551),(1009,12685058222),(1010,3318087),(1012,106115221495968),(1013,12885426230),(1014,14610298737421724516418),(1015,58337312385464849226268724),(1016,4353927053984011837481),(1018,8043748802220925706372),(1020,3318097),(1021,16510206124),(1022,224308627193914),(1023,3187039),(1024,103916198355125),(1027,3318111),(1028,828762948898226326),(1029,508966136890007569),(1030,1013416031379857561),(1031,16510754988),(1032,3187055),(1033,118201862455328),(1035,3285359),(1037,1892542),(1039,80273342496875),(1042,756685010740740136),(1043,1026900988382969956),(1045,1974447),(1046,900800198816596040),(1047,80273342496852),(1048,864771401797632064),(1049,1080944183911415920),(1050,963850593599782998),(1051,819735405523927094),(1052,1035908187637710950),(1053,684627416702812184),(1055,16174784693),(1060,116010759012502),(1061,12148154541),(1069,508950742586228783),(1071,104461188825168),(1076,123709488177287),(1077,1008886589873487968),(1085,436895898468458528),(1087,1085495067438293168),(1088,14764843069),(1089,74357498236005667703169159),(1090,132503500660884),(1091,1044961022799421613),(1092,810728206269186100),(1093,9076653871010986516646),(1094,131957302001805),(1095,68009493773195773224362132),(1096,554661821920362761248994148500),(1098,1108018012437856445),(1099,15973802174),(1100,7674633757517434462344),(1101,65289410611503914898604180),(1106,71637415128356456089854150),(1114,53332018733109),(1119,7121298997548305088657),(1127,119989097627488584571437060),(1130,508967236401635369),(1131,121502545084448),(1139,119989023840511190087385094),(1142,486444288650321940),(1152,119860593524820),(1153,486444289657053225),(1155,30528513261097223467737129),(1157,2150098844208105591415719610859524),(1159,815235655193903188),(1160,1040450275608019076),(1161,8560329705973257527462),(1162,1315888263552030488972578404796024352996900868),(1163,1040457421293019305),(1165,531472588946726931),(1166,16175112412),(1167,1099010265776357580),(1169,32989040254996),(1183,1892527),(1194,62129655373895),(1198,4353823444801282973703),(1201,596757224529202736931106128008),(1204,62128782958640),(1205,16174735541),(1207,2393586806745581217320862983831572),(1208,69823140833611887920095368),(1209,382838957366747161),(1210,118761685926086),(1211,4353895510643671613462),(1213,382835107532316694),(1214,108307600261140),(1215,16175128766),(1216,391843406298685460),(1217,1949907),(1218,8449455565305607004329),(1219,531458844581601302),(1220,50583374045204),(1221,118761685926038),(1222,118761685926041),(1223,84122774044756),(1224,360328106927792153),(1225,1067452075250319412),(1226,130299644903508),(1227,8302007711854148894856),(1229,7969862735735947444360),(1230,531485236082286662),(1231,32040039506532928642973762),(1233,14765490357),(1234,14765531317),(1235,14765433005),(1236,828762948696899734),(1237,977365238222061640),(1238,977365238222078024),(1239,2015425),(1240,101167352037526),(1241,508942496181723153),(1242,101167352135830),(1243,9003096603039176081604),(1244,73753182891143743537709225),(1245,833250047998476328),(1246,833201119059836952),(1247,74357498236005668642955430),(1248,8523364151435908554902),(1249,833265441161150488),(1250,8006751703237483102272),(1251,118210990121095),(1252,19949268380100378662846468),(1253,106115355779241),(1254,8781695141208258961583),(1255,30240126828564),(1257,134153035948125),(1258,132506520879292),(1259,833250047998459944),(1260,16442359860),(1261,262470492037476332793191841836),(1264,968384434159108228),(1265,9076626847213796114495),(1266,106115221553305),(1267,16376365117),(1268,855785096552530070),(1269,7121289990349184565393),(1270,123708011364494),(1271,35737685065760),(1272,46734747664437),(1273,105007722922016),(1274,869298094524858513),(1275,833250047327371304),(1276,8560262140434176327816),(1277,8892375589155425976465),(1278,132505916776636),(1279,62128917159968),(1280,8781695141206178586793),(1281,12819292332),(1282,6641553030194527731764),(1283,725163659089313856),(1284,7895931627206777421888),(1285,14765490285),(1286,950360688727212182),(1287,123709555343565),(1288,46733808001044),(1289,123709555343513),(1290,15839494323),(1291,84122774044758),(1292,7969898747490334834833),(1293,508942496047562769),(1294,7969822186295728988181),(1295,45633759518740),(1296,10779756655022886570788088330953265099869750607876),(1297,310774765319159813),(1298,16174997685),(1299,32989040255012),(1300,2150183033198643116711202311913476),(1301,12953509999),(1302,9003056068993060806852),(1303,3468402264857574121497),(1304,1044961022799618212),(1305,531458844581601318),(1306,486444291267928132),(1307,9003051563743092105399),(1308,454892702644117542),(1310,50583239802933),(1311,53332018872373),(1313,35738289045525),(1314,8412616123095850721344),(1315,3210116318229397168136),(1316,508960090381426720),(1317,508942496181854240),(1318,454914145604223049),(1319,114905475416096),(1320,1787965337157812228),(1321,414377898519330836),(1322,184665178586136593),(1323,9076897086833690337458),(1324,328801260268757017),(1325,8412616116498780954676),(1326,83015275585556),(1327,8412616117598292582454),(1328,72846082639502610793832584),(1329,8523251547150365376678),(1330,9002857885867559002276),(1331,6641476438213530296372),(1332,1040433780048076967),(1333,508960089106333704),(1334,382836208453320729),(1335,1026930671908069381),(1336,47834460635158),(1337,4353927053983474966566),(1338,1108018015457779889),(1339,454910296977907782),(1340,4169419059958408093734),(1341,9002839869819446468756),(1342,382835108740366361),(1343,900799097895395409),(1344,132503634878638),(1345,436895898602676292),(1346,53332622876704),(1347,1080994217999302833),(1348,391858252256043033),(1349,436884902009765913),(1350,247715573369208839),(1351,4949482415780776796520441406890021),(1352,531454996156563478),(1353,531472589483565078),(1354,1098999259719925792),(1355,238708374114467845),(1356,9076653869361651695667),(1357,16510361772),(1358,8523260544995784310824),(1359,72845455238512379174199438),(1360,1040449724912705683),(1362,46733271146546),(1363,87970930647182),(1364,81919790981202),(1365,8560262138234817019975),(1366,3800484172986658922532),(1367,1071984270166999238),(1368,9003056068993060470893),(1369,9076897086833421598867),(1370,2048766033420227578026672261546020),(1371,1085498367650930864),(1372,328789163828887577),(1373,531485236082139206),(1374,495452589698629654),(1375,106115221594257),(1376,132504104681649),(1377,132504104722613),(1378,8486403092793753395252),(1379,508946894765039624),(1380,7674638264415596716168),(1381,8523413684433733386406),(1382,1040451924943102153),(1383,118761685434515),(1384,454910296507842580),(1385,16510361783),(1386,14429986999),(1387,132506654875825),(1388,9002857885867424759829),(1389,68916151280401209981665300),(1390,2150187984959095415146879673450502),(1391,9076694401758298259591),(1392,508960089911697440),(1393,9003074085041173471396),(1394,34088551882790),(1395,508942496181780497),(1396,1013428677173125280),(1397,16376103021),(1398,4990042272347147856988088550359193),(1399,9076838540034976899143),(1400,7969822190145161576581),(1401,1085473625417900192),(1403,846776241452892228),(1404,1013416031379972241),(1406,134155184103598),(1407,869295895434641574),(1408,1108012515282370727),(1409,106115154485398),(1411,463918595878494230),(1412,109406776270856),(1413,51682885672982),(1414,73753035317191151377784965),(1415,1022420481855627428),(1416,1022418282630906004),(1417,130303671771268),(1418,360328106927792145),(1419,508966136420106257),(1420,8523224525002509566087),(1422,8449433044008532385925),(1423,9076874545743393079471),(1424,101167352135855),(1425,9076626847213997645974),(1426,531485236082286630),(1427,8523251547150365401238),(1428,110016419044542853218402348),(1429,8486367012868504215616),(1430,1013429776952729733),(1431,56631627399206),(1432,463926292795432998),(1433,8302007694811517321352),(1435,1080943081043664937),(1436,7932969250889076744342),(1439,824258248953766021),(1440,73753035317191152250495140),(1441,12282405017),(1442,1085491220020134095),(1443,1761473),(1444,454896551270432809),(1447,36876591384756232254799909),(1448,4169401060404647960601),(1450,262468981064678267941168398340),(1451,454914145604149273),(1452,508960089106317320),(1453,108308070047764),(1455,56826302738913760392159300),(1456,1080994217999442085),(1457,14647012062339038109700),(1458,118761685852295),(1459,382843355748802580),(1460,2150190453584585897409895756611588),(1461,131399223705648),(1462,508942496047636512),(1464,9076838533990616473750),(1465,123314603042287727034376258),(1466,22542136057861),(1467,463926292258414633),(1468,25994340335139282386731012),(1469,73751411481224184024399904),(1470,19042611016973841802141704),(1472,1080994217999442092),(1473,132504104698001),(1474,15053034108739421585474),(1475,46731391868950),(1476,1949759),(1477,7584178224),(1478,1031423831812808851),(1479,50583239802905),(1480,53330676531260),(1481,131404324577447),(1482,108312969494662),(1483,33853944744784538091667500),(1484,32946918338680239438708780),(1485,3910998008641286946860),(1486,454889953395154949),(1487,60480052568102),(1489,531458844581371923),(1490,1639370194458222636),(1491,118210453495989),(1492,4021795576570601553969),(1493,53332421550148),(1495,1761470),(1496,9002880406064719110308),(1497,1761343),(1499,531470389923471382),(1500,83566440677397),(1501,35737349496864),(1502,869295895300407456),(1503,35665341045682192544612361),(1504,1108005919353659542),(1505,134156325068988),(1506,972895731106570441),(1507,1823994134646661126),(1508,3726625152843020312601),(1509,981897982156210240),(1510,4353679326865501896711),(1511,1099008057155403796),(1512,130299712094288),(1513,436899746557763616),(1514,328785314934104084),(1515,53332018855968),(1516,131956832133326),(1517,60480052568134),(1518,1067415240469774415),(1519,846732261860286532),(1520,391858251249369095),(1522,15973671102),(1523,6174711875),(1525,1581239),(1527,55531042119757),(1528,382828510462550033),(1531,7181475908),(1532,35665599322622171222974501),(1533,531481387455406087),(1535,900819441544658998),(1536,9002880406064719110292),(1537,1974503),(1538,16175128791),(1539,14905446628855839596585),(1540,2015415),(1542,495452590638030889),(1543,247720521641435143),(1544,118201862553632),(1548,13422362678),(1549,59380540940324),(1550,262473817100029646078455365636),(1553,4353895526039653310496),(1556,118210385412150),(1557,981902380337037398),(1558,860252403705200678),(1560,1085495069048963248),(1561,59380540940356),(1562,454893802491289620),(1563,869295345544569001),(1565,1080924390957080656),(1566,33853944758301934177763372),(1567,103908211408928),(1568,55531578957860),(1569,2150158270771006118223683948429316),(1570,9076766462650871070886),(1572,33853944758301934177763377),(1573,33853944681723146380099628),(1575,123314344747336099095494722),(1576,968379483134885942),(1577,454917444675936324),(1578,454903699236519941),(1579,12953493597),(1580,1085494518957662409),(1581,56631627014151),(1582,22542538678277),(1583,105016044560416),(1584,1108016364714123462),(1585,53332488609824),(1587,454892702778163205),(1588,247610980104290664207699984388),(1589,2015407),(1590,1576312102623821902),(1591,118209849516210),(1592,135253823381694),(1597,1108003719926571031),(1598,74357498235999620187865238),(1599,463924642386993193),(1601,70125667467949770584162437),(1602,531472589483352083),(1603,1071984270166769830),(1604,70126110225834137407783044),(1605,8560262142083443769477),(1606,70126110225837986101665990),(1607,4888516331427128422211278550925446),(1609,1080995317645164735),(1610,463918595274121235),(1611,16375455805),(1612,972895730502393991),(1613,15089819494550180372486),(1614,8892267488468502978700),(1615,824258249155092630),(1617,436892599463739424),(1618,2398355982998862823446),(1619,8892344074404803903640),(1620,35667112162810045474922528),(1621,753731),(1622,12027664488512367419431),(1623,463906499438460975),(1624,4353895502396998729735),(1625,144296838723706290810476723457673614475268),(1626,1765472634030112814),(1627,981897982155882520),(1628,183),(1629,8892393620047616409769),(1630,74355948497810652570968233),(1631,88255311515560969450618884),(1632,454914145603756037),(1633,119861130453143),(1634,1886474563802689492889026456379398),(1635,53332622876737),(1636,1013428677307343008),(1637,65289410679069454651039877),(1639,4381495706021704250514751999885456),(1640,454910296508121096),(1641,1108009217821393049),(1642,8892375604549595537584),(1643,130299040931908),(1644,9076770979996205768857),(1645,508960090515644448),(1646,1648379043718479911),(1647,7785431306752970793092),(1648,508960090381090833),(1649,7969822190145161461895),(1650,972878684850626695),(1651,4353940564784773193801),(1653,604184865318294815096062640276),(1655,83019436843093),(1656,81919790997589),(1658,131403518713964),(1659,414377900465627161),(1660,33853944744784538091667493),(1661,10810269458237556883522),(1662,574464934056645516158470684704),(1663,8892393620598513279152),(1664,508967236401635345),(1665,486444290798026772),(1666,454914145604149268),(1667,436899747497435168),(1669,1085491219684466848),(1670,4353895502396931825702),(1671,4353927053985891147849),(1672,34088551882774),(1673,29139205824534),(1674,436884899660742676),(1675,1949879),(1676,53332018757657),(1677,16174792879),(1678,104465350000790),(1679,71636529450430094686429326),(1680,1044962122311262409),(1681,680108418610380838),(1682,5704802357),(1683,8523224525002509721750),(1684,72846340934460285912645768),(1685,8449455562006065258644),(1686,98410317651988),(1687,35738289143833),(1688,1085491220020125897),(1689,65289410679062857581273238),(1690,1728702),(1693,65289410679057909309161607),(1694,16174932158),(1696,8781695141208057897161),(1697,73752924434039987816964244),(1699,35737685082132),(1700,46733606690866),(1701,46733606707253),(1703,120411020517574),(1704,8043640691637190017166),(1705,554661821920322225003855773841),(1706,508960088569397265),(1707,252559716987521837668862312452),(1708,15369511085),(1709,35737819324441),(1710,96218006077582),(1711,6789163011584847675537),(1712,51682885648454),(1713,292768063391268881),(1714,1076425189040603206),(1715,16510312603),(1716,123709555343505),(1717,972895730904801415),(1718,184665178586120209),(1719,9003096603039176081572),(1720,328780366661992465),(1721,135256038228174),(1722,81917643235378),(1723,224308627234874),(1724,4501537032622733451317),(1725,131957436235919),(1726,8892402629995650343087),(1727,1013430876934512793),(1728,4353927053986092474441),(1731,123709756727450),(1732,6789090952341206663189),(1734,391843405828882440),(1735,463918596079820822),(1736,1099002567986700466),(1737,454917444139106381),(1738,74356907868128918665355417),(1739,12080816263),(1740,32040076422541273222185026),(1741,454917444139032612),(1742,828762948696719423),(1743,72846082459332233862955144),(1744,508962289807368260),(1745,508962288800735305),(1746,120410953269398),(1747,184661330094096391),(1748,35735805804564),(1749,531472588476825619),(1751,554661821809682296806736838804),(1752,88255274414892394825711620),(1753,14315123789751604518916),(1754,65289927187903518518485139),(1756,1044962120431952038),(1757,14362787959),(1758,1080973868241920017),(1759,118211594469526),(1760,869295344739205270),(1761,62127776063527),(1762,1013430876330598560),(1764,279807698028289527123580387394),(1765,688330328327469298499432153106),(1766,118761685328007),(1767,252563344724350999821138575364),(1769,134155788320941),(1770,262463237744553761983627837444),(1771,8412679160296561352741),(1772,178283313818643190094904737796),(1773,178283314408939000453610389508),(1774,247607956756593339174915981316),(1775,508967237542551600),(1776,1008926177124515936),(1777,262470492037476332790507159556),(1778,122105418783588137889505312),(1780,118761685704851),(1781,4353927053983005065238),(1782,454892702778335252),(1783,4021845109567419392038),(1784,130857723199678),(1785,9076622342514455814294),(1786,65289927286993155009855620),(1787,2028404386586195586886435954900998),(1788,1067459227310989472),(1789,9002857885317668872356),(1790,119687567288493311217205314),(1792,423386199433338905),(1793,17614096571487847391846150224063021060),(1794,391847256133115929),(1795,106115490054320),(1796,2015295),(1797,9076870067985174806567),(1798,15839232093),(1802,74356870835014338048475289),(1803,53332488618049),(1804,463901001410486280),(1805,4353895506245625225257),(1806,463904850171043881),(1807,4353873005292334759986),(1809,463918595744276548),(1810,35666521727382599151853590),(1811,35735805788168),(1812,65289927187904618030112904),(1813,17613609726801645310645872814238875652),(1814,53330676531248),(1815,105009870544944),(1816,508942496182009897),(1817,2150170653798360943369593620054020),(1819,896271856888840265),(1820,1949927),(1821,4353823453050103586841),(1823,463926292795531271),(1824,382843356084346900),(1825,1892545),(1827,454910295165779973),(1828,53330676514864),(1830,55531914371117),(1831,1949911),(1832,15089914069593136472110),(1833,70124486754712069675884677),(1834,70125630574459423940616337),(1835,2150190453584401461496005454520324),(1836,1472713363241877508),(1837,212949263467218831024366600196),(1838,9076622340864583655447),(1839,436884902143983641),(1840,1319612968828518444),(1841,9076766467048984731814),(1842,118761685827737),(1843,1112492474403037348),(1844,328789163828871193),(1845,1652879341253935148),(1846,1035941177416278183),(1847,18777597050402363529304283675741339692),(1848,8523409190731656921241),(1849,15973802177),(1850,1949889),(1851,2150098843603716468584700197396484),(1852,247715573369307155),(1853,91816603738213),(1854,531458844850053158),(1855,15089828501747556081668),(1856,3726625148993857298457),(1857,122407539720160235898421252),(1858,212945636025596127444004290564),(1861,247610980067397176060280905734),(1862,454917444138770437),(1864,1639370194458124332),(1865,3726683708984293662752),(1866,12080037940),(1867,15839494205),(1868,74357498236005667501957255),(1869,508967236401504301),(1870,62129789599789),(1871,8302025742745802571921),(1872,105007723020320),(1873,11274731560),(1875,752166016339730502),(1876,1085493418237960368),(1877,35737684967444),(1878,454899300049428500),(1879,74356059178275094828253334),(1880,876598),(1881,855784546461073558),(1885,64878367359026),(1889,15369732284),(1894,35737148137504),(1896,9003042556542897725604),(1897,7305658333200229924999),(1898,824256599887757462),(1899,66498299596150798966890550),(1900,132506655170758),(1901,15301640246),(1902,1992356458997481521156),(1903,869295345343078550),(1907,2007233),(1909,382836208453361669),(1910,2028451434957481487536541967368196),(1912,8449626720783950127268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080776 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211c4428ce111fd 0x992449c1b7039e 0xfcc3a982c51726 0xd1c1a687e30e22) (w 0x4dc4188093040e 0x1c744498daf0262 0x3c41cf85ed0b0e 0x15a42c080071142)) (q (w 0x23f651f89d69127 0xb6400385691126 0x200426248938f62 0x9e425649318e3a) (w 0x252e0e988f484f3 0x80427e880f0d59 0xd1c3a187450e22 0x25b638e8d2b0696))) (q (q (w 0x23e40da811b1b1d 0x1d3c3a8872f05a2 0x23bc4b687e307e6 0x1c450894b111e) (w 0xb461cf80f111ea 0x4dc05c8d510369 0x15a416885808173 0xb4616c88930f62)) (q (w 0x1ec41688a3d13ad 0x2192168c0070ad2 0x128216cc8b90212 0x4a43c0439f8ad2) (w 0xf5c48d840714a2 0x2c1c51444a18e4a 0x35c094827c8f63 0xdf400748938b22)))) (q (q (q (w 0x40c432494b86fe 0x26663388cea92f3 0x1f5a4d0c6650af1 0x16ac44d47d788ca) (w 0x37dc14584009137 0xeec3d949d18676 0x42446349dd876a 0xcc41e49df90e6)) (q (w 0x12b4339809b10fa 0x70c2ff85250956 0x224c218871d08aa 0x17b42f285e30b5e) (w 0x1d0a255c7250b0e 0x1b54362868f0fc6 0x2214397887d0e96 0x1424289899d10ee))) (q (q (w 0x1eba449c71d0a1a 0x7ac15786250d26 0xc941a5834d0fc6 0x38fc3818a51063a) (w 0x1c7439285690c26 0x2bf42ef8cb69477 0x1d2c3a786c50d86 0x28ec43b8a418e5e)) (q (w 0x16d42df888510fa 0x1c7439288931b32 0x3ec439802d01e2 0x10f4526886d0956) (w 0xb442c0800f0afe 0x2bac36a48938ad2 0x1ae4362887d0fc6 0x267443b872f0e96))))) (q (q (q (q (w 0x1c7428685090a26 0x1ecc15787e29547 0x1c7434786930e86 0x1b740df853e95eb) (w 0xa54149828b033e 0x1e5457a862503f6 0x1d543b083250fee 0x184c71f870314a2)) (q (w 0x293419b80070e4a 0x3ec2bf843d005a 0x1d3a3fbc5690b02 0x373c397804f06ca) (w 0x1b043f14afb90ee 0x97e131825f0dde 0xc74339855b12c6 0x184c3fb870310fa))) (q (q (w 0x161c22a858915f6 0xb4078800f0e3a 0x2934436857f0862 0x2a8c2b4858101f6) (w 0x3372131c72510e6 0x21dc4ce8b2f0fee 0x4a452888231482 0x16fc2e082630b22)) (q (w 0x224c5518d990b6a 0x1c94255887301f6 0x1604016800f0e3a 0x2934436857f087a) (w 0x97a131c56905a2 0x98c432425f8e3a 0x13aa008c0110176 0xb400882638386)))) (q (q (q (w 0x17942b4857f0b02 0x18d2255c2d10bc6 0x2bea3fbc66f0d32 0x160401681970fae) (w 0x1f5e2c485690afe 0x21dc2328b0718d1 0x1f5c25d85b51482 0x15fc2c0802d0b12)) (q (w 0x1fea25dc8730ad2 0x1a9c65b874b0d8e 0xd3c3a185df0e22 0x32da3ebc71d0e8a) (w 0x1c3436386390d4a 0x1f8c1f9874f0ea2 0x200c2f485b50fae 0x12ec2c8812914a2))) (q (q (w 0x3c405d871d0e4a 0x12ac07d8873005a 0x15fc21887f710fa 0x3c00888750412) (w 0x12ae2b488650b02 0xba409483a30d2d 0x144c4b485910daa 0x12ac25b850d0a12)) (q (w 0x10c43fb887d01f6 0x8242c0857f005a 0x1c942b4886510ea 0x4405d800f05a2) (w 0x186a008c569171e 0x262407884c514f6 0xcac007871d0e66 0x2ad2008c0111296)))))) (q (q (q (q (q (w 0x276c72684090516 0x9f45f086ff064a 0x227c0e180fb0942 0x17944c4802d000e) (w 0x15fc21e8dfd0bc6 0x53c006856905a2 0x25c447143a38022 0x23a2255c45508ca)) (q (w 0x9dc422853b110a 0x149425585910236 0x70c07d85ff04fa 0x3c40a78bff013a) (w 0x29344c4857f0862 0x12ae1c587250ad2 0xecc0f58ab50811 0x1bfc192834b069a))) (q (q (w 0x128413e8be1063a 0x3c438e81c301f6 0x178c2f28989005a 0xb442bf843d1bfa) (w 0x440a7800d0ad2 0x441d1838b0956 0xe8e16885e30bca 0x28a4250c45f0b21)) (q (w 0x17fc13e84e10252 0x227c255c1c301f6 0x440a7800d000e 0x15fc01685e30bca) (w 0xb444c485690e4a 0x98c47444b78746 0xe2c21888e10c0e 0xb41d184b70956)))) (q (q (q (w 0x178c4c480f10afe 0xb4439285690bca 0x98e008814f001a 0x74c5098cc90f9d) (w 0x17742ef83a38b56 0x22b445385ab017e 0x12ae1318011000e 0x5cc301811b04f1)) (q (w 0x16ac04e888f017e 0x1c942b4845114be 0x214a05fc38b0862 0x255c13b896905e2) (w 0x20b40e9888e84f3 0x177c00c80150036 0x11461c584a90bba 0x11444a8878f04f1))) (q (q (w 0x22144ab44518a0a 0x267408d8450896f 0x15a428685130b22 0x114630c84370e4a) (w 0xf1c3f18a691b71 0x19ac18e834b14f6 0x1c746e7895117c2 0x12da25dc92908aa)) (q (w 0x15a407d84bb1476 0x3c41c5814f001a 0x1cbc51d892c8977 0xfcc447874f1266) (w 0xe2c0a7800d03a6 0x180e4b687e3110a 0x3ec1c580f10976 0x10240ca80c08977))))) (q (q (q (q (w 0x30657382f10576 0x9dc0db8853096e 0x180c1c580f11b5e 0x1d543be87690102) (w 0x46c06b812914a2 0x15a42c384bb0b22 0x53c00680070e4a 0x36642df838b01e2)) (q (w 0xb4407880bf08a2 0x12ac131814f001a 0x186421b843d087e 0x2fe2b485810022) (w 0x15fa0cac6130c4d 0x31aa05fc569017e 0xaee1a687e30e22 0x1146104871d1a56))) (q (q (w 0x227c4fb88e119e2 0x31a2255c337000e 0x21021aac77306aa 0x13a436e82f10f8e) (w 0x78c45b835509c2 0x53c00688a70b56 0x1a5a0f1c8af0862 0x1abc36a86db05d2)) (q (w 0x22c440c872f0e96 0x121c22f845d14a2 0x1d446bd81b486ab 0x1fec143872f07da) (w 0x180e1f98d1c8977 0x12ec303c6a70e85 0x1c740e986030fc6 0xd542c8811b0c37)))) (q (q (q (w 0x343928569116e 0x10cc00388af029e 0xd5441f80e686ab 0x22b445780fb03c6) (w 0xb400387250ad2 0xd561c5845083c7 0x46c3978b0712b1 0x223c301874f1256)) (q (w 0x25b43f181d307e6 0x78c1c58355129e 0x16042bf80f10ad2 0x15a413180bf0956) (w 0xe82008c01105a2 0xcac38e898901e2 0x2342008c0111296 0x160205fc87d0212))) (q (q (w 0x78e2b480110e0e 0x46c0b38aab0b21 0xd561f6828684c7 0x22d445c43a187e6) (w 0x232c22a897088a3 0x4a471f85250b22 0x296c13e85ff013a 0xe7c0e180fb113a)) (q (w 0x1c392843d0992 0x16042bf84310176 0x78c0a785690022 0xe7e16885e30bca) (w 0x11441cf88b51191 0x1ec21cfc2d10022 0x9f427081cd0252 0x70c07d85ff09d6))))))) (q (q (q (q (q (q (w 0x22d401684310ad2 0x178c228839f0c32 0x16042bf80bb0bca 0x53c2b482d10022) (w 0x43c45c41cd83c6 0x9f62b480110b02 0x17740988137084d 0x3324304889b15d2)) (q (w 0x231c52d85ab03a6 0x3c4003810f113a 0x15a400885810afe 0x78a1cfc1cd03c6) (w 0x440e688c703a6 0x226c131888e884f 0x18c2131c09d0ce2 0x23444c9870d0cde))) (q (q (w 0x114638d86190a7a 0x25a452382f100f5 0x2bf442f44ab800e 0x1d0414285250d1e) (w 0x1ada275c7450c16 0x121c36e86d505be 0x12ea3b9c591160e 0x1dcc08d87b18c06)) (q (w 0x1f1e365868f0d4e 0x1a5c39782890ff5 0x23042c88773158a 0x232c6b2874a8ee7) (w 0x3bc4332870d0c22 0x162425d82a30c6a 0x1d0c14287730236 0x205441484ab0f8e)))) (q (q (q (w 0x15a43aa87610ed2 0x227430c84310e4a 0x13ac36588c1000e 0x1282151c3f50e36) (w 0x10cc15144a18252 0x98c46084510942 0x227446380fb084e 0x3c405d80070e4a)) (q (w 0x16042bf802d0862 0x53c2b482d10022 0xe7c13e81cd03c6 0x32e42b48581021e) (w 0x73641f89a28023 0x2a220f1c5d70021 0x1db44b742638ad2 0x23a42848bdc84fb))) (q (q (w 0x176c0e68d990e82 0x173438e80bb0b6e 0x2f443a042d18022 0x144c13181cd10fa) (w 0x176c6cc850d0a12 0x442db85cd05a2 0x98e0f1871d0176 0x1f8a168cdaf1159)) (q (w 0x21ac0e780ad1aba 0x44c08a88530e92 0x1b5413c82f10d1e 0x255c538811b12d2) (w 0x22b409581cd0e3a 0x144c284850d000e 0x1d1430187e28257 0x164408d82798e3a))))) (q (q (q (q (w 0x4ac0e987250ad2 0x17342ed8d990a1a 0x2ec0f180110b6e 0x8244d0412b84c6) (w 0x10c452282638e3e 0x81c0148808873f 0x280c65e40298402 0x2742d58172884f)) (q (w 0x17343bd812a88a3 0x40c13e412b8022 0x1c3928863024a 0x231a13ec12b117a) (w 0x12ae09580110bae 0x22ea25dc5ab14c1 0x16dc6cc47698fde 0xa8c30a47738bb6))) (q (q (w 0x10dc52d8439024e 0x1dcc28683ff0b22 0x12840a788bd0bb6 0x1c44e85ed0ed2) (w 0x74c30485ab1182 0x12ac13e80110b9a 0x3a542b487250256 0xc24143412b8256)) (q (w 0x4944b7427d85fa 0xb8c151c7250eda 0x78c486887313be 0xbf60958337000e) (w 0x1fa2250c1e305c5 0x1ee447a44ab871a 0x128418f8d490c2b 0x1c17e81e3115a)))) (q (q (q (w 0x1e540fe41e38256 0x12860ec87ea85fb 0x1d3c3a8872f1af5 0x1db646983e913da) (w 0x329c3b68beb0fd5 0xb744f744a18942 0xa5448580a305bb 0x1ddc3c6817b0336)) (q (w 0x164c1a0802f14a2 0x47c25083bd0376 0x14342c8811b0246 0x193469285831b32) (w 0x173439285690b0e 0x43c0f185ed0b6e 0x5ee00885db0256 0x1db64e28d3311dd))) (q (q (w 0x18ec4da80f11a59 0x74c0f1463b8272 0x1fa4469477382f6 0x227c5f588a08eef) (w 0x2bf438d8ada8ef7 0x1d3c30483ef0b56 0x1dec3bb873317d6 0x173400385691376)) (q (w 0x4ac087817b03c6 0x3a8a3bdc7730022 0x1c6c27547c7800e 0x18242d58ed714be) (w 0xe1431d44eb87ea 0xef44f887c709d6 0x15a40bd87730ef6 0x4ac19b80110b9a)))))) (q (q (q (q (q (w 0x187c0fe417b83c6 0x1d543fe87950e06 0x6341e080df0eca 0xcf42c1802f0772) (w 0xc7c05d810f139e 0x4ac0bd835305ca 0x16dc00387250ad2 0x8246fd40118022)) (q (w 0x184c11440df8e3e 0x5ee39088668257 0x6364a5838711a5 0x27220f1cb030b85) (w 0x17ec016804d145e 0x35c2bf8be70b16 0x1c942b48b0b1312 0x22e41c088ba8453))) (q (q (w 0x175c114418d831a 0x44476e42298022 0x15a451f817a89d7 0x441148cc71c02) (w 0x170e28e874a8453 0x6dc44844838906 0x161c4c480f10bf6 0x19cc258463b8bda)) (q (w 0x354c0e088408ee7 0x17ec47e81d10bda 0x160407888a10b0e 0x2c2c08d85d70ad2) (w 0x1dee0088229000e 0x18ee585811b0c75 0x1d9430f85bb0e05 0x26243d6863a8b77)))) (q (q (q (w 0x1abc4ce463b800e 0x9f436086ec8f5b 0x1d0c27883c70fc6 0x1f1e38e869f0e82) (w 0x1dec008863b0451 0x319c2dd42298bae 0x16ee2c1833f067a 0x2de11880b700c1)) (q (w 0x8a60088cc70451 0x78a31dc0111615 0x3520f1c11b0656 0x237c46988b903b2) (w 0x2c0c0f188668ef7 0x2c2c3bd8e950236 0x3c1148011031a 0x78e0f58624831b))) (q (q (w 0x634700818910c5 0x8a40088007001e 0xfa430180aa8313 0x227458581df0236) (w 0x1c4eb88ad1142 0x6360e880d48157 0x15fc2c5839f1655 0x1db424287250ad2)) (q (w 0x46c0c688f503a6 0x11743c3418d9616 0x173439285690b16 0x18ec08d81d30eda) (w 0x275c0c68c5711ea 0x8a40c480ab000e 0x62405587690022 0x26d2055c2290022))))) (q (q (q (q (w 0x24c44bc41898656 0x6364c480f1001e 0x238a1cfc2091331 0x1f8c013893f1442) (w 0x6ec3a2858302be 0x1c742ed85d30206 0x13421185cd10ca 0x18ee2b487250b16)) (q (w 0x634585811b0312 0x62674a80ab0022 0x21942b4863b171d 0x62474a8b0b1296) (w 0x20f20c4c0ab0022 0x6dc0eb840905e2 0x269c3a287b10766 0x67a0c6c87d0e3a))) (q (q (w 0xefc14a87b1036e 0x2bd43d78c1b0512 0x1bec39d83a7195e 0x2ec21e8a3b0fda) (w 0x2214086857f06a6 0x1e342b4858101e2 0xe9c1cf8874874f 0x21dc282845d10da)) (q (w 0x17742ef8a41196e 0x29443b0887d031a 0x3c40868431110a 0x3c2b485810afe) (w 0xe7e38e83530176 0xe9e2e681cd0319 0x49c08d8863073e 0x15a4392858b0252)))) (q (q (q (w 0x380443980ab1616 0xe7e11480110312 0x152c339825f095d 0x11743888cb710da) (w 0x734288880f0bba 0x115443e87c70de6 0x75c060883c84bf 0x1f5c43a40c1836e)) (q (w 0x1d0c0fd868f1836 0x1ec43f182890402 0x117404080c10c06 0x290465b88770a0a) (w 0x1b2c0c685dd0bbe 0x1df43b5879504be 0x10c452887590eaa 0x16042bf80f1021a))) (q (q (w 0x1c7400780070ad2 0xd4c05d83a710c6 0x4a4093811b10c6 0x2c2c2b487250b16) (w 0x62470088730156 0x3e1cf82290022 0x24c42a8b8d0039 0xd22040c087012e)) (q (w 0xcac4048029079e 0x1eba060c71d0716 0x2b9c1eb83d51776 0x6dc42984b705e2) (w 0xb4168827714a2 0x4a42c0857f01e2 0x46c06088df024e 0x161c456838b1616)))))))) (q (q (q (q (q (q (q (w 0x53c00680070ad2 0x22bc34c861a8313 0x1d0c1d188a7149a 0x9e43f185dd0bbe) (w 0x63638e81d30c06 0x74c4b683cf0f61 0x6341c588850716 0x2c2c08d858101e2)) (q (w 0x3c00385690312 0x62600882290156 0x18e430b8ac50b15 0x296c102871b0d4e) (w 0x1c942b4857f0862 0x1cbc3fd8007113a 0x3c4301889b158a 0x46c2c0858b03a6))) (q (q (w 0x62444e88c71616 0x3c00387250ad2 0x30a0c4c0110452 0x30459f834d01c2) (w 0x1c741c5832b0052 0x253c21f8a508053 0xefc69585830f5e 0xf5420483b30332)) (q (w 0x214c57382f107ae 0xb4413b84b7036e 0x53c00685690b0e 0x22b401488df0716) (w 0x1f8c4d140c1800e 0x21ac04380b70187 0x11540608113022a 0x46c09381290b16)))) (q (q (q (w 0x22b401488df1616 0x173400387250ad2 0x173448e84a88053 0x2dc0e987b0816f) (w 0xa4585811b134e 0x4411480ab001e 0xe72014c1890b9a 0x174c2b48457032e)) (q (w 0x2de0148e948157 0x162c2d580ab1181 0x49c09481d30c12 0xa44638b0b016e) (w 0x53c00681890b9a 0x443928569001e 0x279c19e400f8452 0x26d418e870b0053))) (q (q (w 0x1c45688f50702 0x2de2b48cf70b9a 0x1174060c02f1dd9 0xc744a8833f0b76) (w 0x1c944d889b5046e 0x6262b48583121a 0x3acc4a7831d0b75 0x636486825d0ce2)) (q (w 0x26c0af81c510a5 0x10c40c684b100c6 0x245c4a7418d8b06 0x24a422e843712a2) (w 0xfc405b8189031a 0x47c2c1858b08aa 0x2c2c46f811b0246 0x21cc4ef8cf71c02))))) (q (q (q (q (w 0x1c942b485870b5e 0x22b400783370022 0x22b205bc229000e 0x3020c4c0070c2a) (w 0x160c2c0833f0b76 0x63611482e28183 0x65e1dd81f70675 0x63212ec5391a01)) (q (w 0x8a405b81891a96 0x161c25040b7801e 0x15a42c085cd0236 0x2dc08780111616) (w 0x2ac2c04189801e 0x49c2c587070182 0xc7c17280bb1616 0x1c942b4818906a6))) (q (q (w 0x30600783370022 0x162c026810909d5 0x4458585690e4a 0xb7403f4189801e) (w 0x1d840a8876b0f66 0x57c0178e8b0eb2 0x2ac0dd83210682 0x193408f8d49077a)) (q (w 0x6242c0858309ce 0x162c0268d25000e 0x30458585690e4a 0x302055c011001e) (w 0x2ae055800f1a96 0x106a060c10f001d 0x10320c4c3e5060a 0x26ec450889f03be)))) (q (q (q (w 0x1514364874a831b 0x25f425884ad0cd6 0x9ec14087330976 0xc6a12fc5ab013a) (w 0x120c54e83eb0cd6 0x2742288d9704be 0x1c4dd85690b0e 0x77c469873303ba)) (q (w 0x173438d8dd284bf 0x97c13cc58115b6 0x77c4698cef04f6 0x1c0c689bb0ad2) (w 0x1db4242827884bf 0x2c2c08d827b0312 0x26ec0c6825f0eee 0x37720c4c0070ad2))) (q (q (w 0x160c01782930b76 0x49c4e7833d0b02 0x62418f82e51616 0x1c39285690182) (w 0x3c19b82290022 0x2ac0a7800d016e 0x341de8cc4816f 0x160c2c0804d029e)) (q (w 0x643e541898ad2 0x61e00c8186831b 0x2c2c39281890b15 0x15a406080ab0022) (w 0xa1a007c00f016e 0x1acc36d401187ba 0x2de1958d268157 0x3061eb82df080d)))))) (q (q (q (q (q (w 0xa1a0c4c2b70455 0x9c46e083b1045e 0x97e1e981b48453 0x380a008c3e10021) (w 0x41c3b242798872 0x1994135427b81ee 0x184c6c942d18472 0xb96104857885bb)) (q (w 0xc1607e81111ba9 0x123a18dc29303f9 0x19144b0439d89c6 0x1a143418217046e) (w 0xe7c1f88370873f 0x1ccc00388b30e4a 0x2334472894b0656 0x98c4ad439f801e))) (q (q (w 0x1c946878961086e 0x3c45986850d06 0x350a1d1c431000e 0x2fdc2c1895b01e2) (w 0xd340f18c68874f 0x1fca1eec0f1005a 0x17bc29f85e90ffe 0x259c5c586d505e2)) (q (w 0x12f42618681039a 0xfae2e68683098e 0xe9c1d183dd1312 0x246425e86810e3a) (w 0xc7446680071166 0x1a143438703064e 0x15a4392839f001e 0xe9c38f895a87bb)))) (q (q (q (w 0x1f8c56c43a797ee 0x1c741f5893f0b02 0x4a42c8846512c2 0xe9c1d1839f07ba) (w 0x1a143438703063a 0x1c942b480071166 0xf7a1eec00f119a 0x23ec13a85cd1552)) (q (w 0x1c459856907ba 0xfaa13ac00f119a 0x40c4c485830746 0xe1c47d838b10f2) (w 0x22cc46682750ad2 0xb9213ac00f000e 0x19ac21f895b0e3a 0xe8c4b0892f1b9e))) (q (q (w 0x162c1d386450862 0x4a4381831d06b2 0x1c942b48b0b024e 0x1a1434184c30d0e) (w 0x380443c838b1232 0x22cc466839f04ea 0x3ac2003c007001e 0x1a142b48703063e)) (q (w 0x3c34380070e4a 0x3e0818872800f 0x1d7213ac6110cb5 0x72c32e42e5840a) (w 0xe7e2b0860e86b3 0xe8e34c866f0c65 0x2614587875d050d 0x9ac13782c10fc6))))) (q (q (q (q (w 0xaee15d8346874f 0xe9a1eec5d71499 0x6ec20343a78412 0x18cc01f823a87d7) (w 0x894322423b8c6e 0x210a241c6b308a3 0x31ac3fd44a183ba 0x24c043842e8953)) (q (w 0x2e3433783a70746 0x1b0c71c43a38412 0x1a6c2238634896f 0x17742ef873e8977) (w 0x138e033815a897b 0x13ae0da8d7b0ea5 0x19c4105844b0c69 0x8145a082688a23))) (q (q (w 0x117e22f8de28a7f 0x15e6382870d0c6d 0x9222d7cadf0855 0x85c1b145bb8582) (w 0x183e30f85828bd3 0x1bc230ac1c51435 0x4cc1ba461b8aa2 0x18ee1138dd48c3f)) (q (w 0x193618382fb050d 0x11a232ec7970ed5 0x941a0446987aa 0x1bee366899c8d67) (w 0x61e2ee85df030d 0x2c5239dc2d504b5 0x7cc312475d8a6e 0x356413846258c26)))) (q (q (q (w 0x9c23b6c74f0ed3 0x1dde5de84171096 0x35b23bdc1c714a9 0xf14185477d838e) (w 0xf8c0ea89eb0836 0x9e62108278878b 0x23b23c6c2cb06dd 0x1fea3cbc3411102)) (q (w 0x1d3c1f987e30c0e 0x114e22984ae8f8f 0x18da3e5c1b71301 0x1ba23e7c44b0422) (w 0x1c6c6b747d78d5e 0x1fbe36288968fd7 0x268232cc6c50cb1 0x2a923f9c44b0416))) (q (q (w 0x9c43f747f7863e 0x3aa23f7c7dd079a 0x6441647fd8ab6 0x381a3ffc01b002a) (w 0xe1c3e448198702 0x29b418d89728f93 0x208e6bc88cc8637 0x20a62ee85df1795)) (q (w 0x1cbc1438a690cb1 0x20b62238a2c8cb3 0x18ca41fc3031591 0x3a82109c2130536) (w 0x1984571429b836e 0x215610c8a789097 0x276a42fc06502b9 0x13cc48f488f8642))))))) (q (q (q (q (q (q (w 0x22461d583d089e7 0x2732279c4f30e81 0x1ac473748938d8a 0x3b42e4857a9137) (w 0x3b61988a370762 0x2b322bdc06904b1 0x1cd40f245c98b4a 0x23f61958b1c83cb)) (q (w 0x12ea05bc37d016d 0x1cb46d544bb8cda 0x24661c58e52922f 0xf7a48dc72d1235) (w 0x1c7c3e743df870e 0x24c62128b548f9f 0x36024a5c2911895 0x1cd463e49638e52))) (q (q (w 0x25be39c8e6292db 0x3a2a4bec00d1bb1 0x1cac3f844238846 0x3561c380d4930b) (w 0xe8a241c72b0905 0x108451443a38716 0x264e3968e3a9313 0x2e22f9c72d0be5)) (q (w 0x1a0c44d40b9802e 0x26661128d0c9137 0x2ab24aec72d12b9 0x10841ed49a183e6) (w 0x1086395891487b7 0x108a002c72d0009 0xe0c20644238092 0xe8e38d83a2881b)))) (q (q (q (w 0x2e248ac5a71ce1 0xe3440640b989aa 0x26663958998901b 0x241a1edcb8b07b5) (w 0x24fc57e4907886e 0x10dc2c149a78e9e 0x12e40c3891c936b 0x271603a815e830f)) (q (w 0x27263a18a870839 0x524dbc66d136d 0x10024e6c54f0a8a 0x1d0a4f5c4070326) (w 0x1b0c29149ed9786 0x27de73586b693e3 0x3032510c38315e5 0xf1c10a4a298d5e))) (q (q (w 0x1b1439e4a2d8e3a 0x280c30b80ed050e 0x1ba416187508d8b 0x1f8c36086990cda) (w 0x2340b74a2f81ce 0x2906081886c9477 0xf62523c10310c1 0x40c43b43d983be)) (q (w 0x224c3f186c494ab 0x1b1630b88870e3a 0xdca530c5dd0c11 0xafa534c70d0e2a) (w 0x293c37842bf83a6 0x2f3a538c40905aa 0x196253cc6990e36 0x1e5a32cc7150662))))) (q (q (q (q (w 0x7e4485479783e6 0x24920a8c1510682 0x1c4544a8780f2 0x2a8e11e82869513) (w 0x1c552ccb911b5 0x2aae05981b49553 0x2ab62ee85df1201 0x100a161c2c3050d)) (q (w 0x34b40dd8da91cba 0x27740a84ab5877a 0xedc1df87b282a3 0xee41e087b2958b) (w 0x269e39789a69593 0x1e842b88ebb0f55 0xa4c1cd822b1aae 0x248c15b802512ba))) (q (q (w 0x273c70283631b1a 0xd4c05d872d063e 0xc7c4e78bbf024a 0x230a4aec1250e5a) (w 0x36344ae8acd800e 0x10224aecaa90c7a 0x2aa61dd83410516 0x2576003895d10dd)) (q (w 0x100a56cc2eb04b5 0x10d422f4ae38392 0x217a21ac497092a 0x7b400241238246) (w 0x7146b8400583e6 0x2ec18f800488bf 0x155c480400586a6 0x2576080895c90bf)))) (q (q (q (w 0x10b2579c0071186 0x2bcc437401f803e 0x3e43b04af3800e 0x2bee1c1817495eb) (w 0x2c1627785190031 0x1d82585c1291799 0x2b2458dc0f90216 0x212e38d884a9593)) (q (w 0x319a58ec31f1691 0x4e44d8410b8216 0x2cd61e08b9a9657 0xc7c59dc21f06c5) (w 0x1dea59fc125167b 0x9c444a477b824a 0xfcc57e4b41879a 0x189464b8b489697))) (q (q (w 0x87c5984625863e 0x2d4e1f48d3c969b 0x248a5aac3e70ea1 0x4947124b5d8202) (w 0x2dfe10f845d16df 0x7a2363c6c716a9 0x4944c98abd07a6 0x2e3e2a2860496ab)) (q (w 0x171257ccaf90ac9 0x1ccc46d45c585aa 0x28860ef8a209737 0x152c5d0c6a10dd9) (w 0xfb4556827d050e 0x1d2c3a887051696 0x2d0440c427d9056 0x2dfa1f6c7330626)))))) (q (q (q (q (q (w 0x4940ae4b7f8e5a 0x1af455680c2975b 0x1a9448046bb8d76 0x87c34446bd8e82) (w 0x1d1c34f89008d13 0x34f44158354976b 0xa04181803086ab 0x2ef65628de49777)) (q (w 0x101a2ecc52d0bb1 0x2ef65de83d705ae 0xb3256cc07715b1 0x2ddc35a42cd8166) (w 0x1d425dfc821181a 0xeb40d7436586ca 0xc0e1818286835f 0x1ab21d6c1bd1301))) (q (q (w 0x11c4be49819bf2 0x2f0e1208a6292fb 0x102420182e908d1 0x57c010819a979b) (w 0x1abc4b14bcf81fe 0x2f86041816c97bb 0x10ee038843b16b1 0x259a5f1c06d1cfd)) (q (w 0x2c45dd47718ee2 0x18d430b867a9777 0x10c434781eb0c72 0x1dc58a86dd04b6) (w 0x17ea177c48505de 0x2dca58ac5e30ba2 0x2f9e2fe85fb0ba2 0x1f145e680c11589)))) (q (q (q (w 0x49e09388ce97d3 0x233e341896312c1 0x2fb634086831875 0x2cc43e182b91969) (w 0x2f32467c8cf12c6 0x2d2c3a84bf3958a 0x2ff61ea87aa97eb 0x1dac3ac85710f25)) (q (w 0x123c24a802700f6 0x1e4e006845d0be6 0x2ffe3e289dd1799 0x100a605c9ff17d1) (w 0x11745aa4c13877a 0x305e0928d12982b 0x307e08280f50ec9 0x1f8a1d3c671074d))) (q (q (w 0xcac1be83cf084e 0x29744d444278e66 0x131453280f10402 0x109e1be832b084e) (w 0x39c2e683b314e1 0x2ad2538c699123a 0x1acc0af4ab58202 0xf5403880048d67)) (q (w 0x386448b825507ae 0x34d2002c21f1c3a 0x2edc58340719696 0x1d840938cb09697) (w 0x2ede1ea84690f5e 0x151e2a385510029 0x3152609c1bb1825 0x2f1c5f94c2180de))))) (q (q (q (q (w 0x1922612c1bb1b52 0x124a55ecabd06b6 0x1c541214c2780de 0x19ac44142438e22) (w 0x1d82387c7130e1e 0x9b237bcbc70dee 0x1eca1a1c2690686 0x2b245a448838dee)) (q (w 0x188412d4c2f9bda 0x14d41768b590faa 0x1eac1da833a9873 0x8ac6ab87a103f2) (w 0x246c1b08129032e 0x1b22115c31f1466 0x5044e04c3b8a3a 0x311e2d285989383))) (q (q (w 0x2fb2625c3e512fd 0x31ba626c9670a6a 0x15b42c14c558e2e 0x1a14341864498af) (w 0x31a621b8bf698cb 0x168a635c7090b31 0x287c2c04c738ace 0x31d61768e48943f)) (q (w 0x17f263bc2191c55 0x2d8c1b14c798396 0xc7c07a810518ee 0x2a544f789d898fb) (w 0x2a562ad894105e2 0x3fc24a84570869 0x1d449c815f01e6 0x2a542b28925123a)))) (q (q (q (w 0x21bc478884f120a 0x16d426a8007127a 0x10d629285dd099e 0x361c0d18b090b35) (w 0x21bc427893500ea 0x75c21a8525124a 0x18240db81d903a6 0x230a22bc5dd0c0a)) (q (w 0x127c4f784f30f9e 0x2f042cd87050e1a 0xbc40bf81a309b2 0x24d44a08d8710d2) (w 0x75c21a88f1109e 0x18240db81d903a6 0x177430284570ab6 0x1f3e50d894c88af))) (q (q (w 0x2f042bc821109b1 0x21a42cd8499093e 0x23cc3e788508933 0x10d42ad84f30932) (w 0x18140eb81b703a6 0xf440d1817f0766 0xaac30481d90302 0xf462ee87450e82)) (q (w 0x21c449381031389 0x39b416982868933 0x13545e0859b0e6a 0xb4c24c885085a7) (w 0xf442b286e50dc2 0x6040d181a7034a 0x74c21a84cf09aa 0x75c22b81b703b2))))))))) (q (q (q (q (q (q (q (q (w 0x1d1415586050c12 0x172a0d2c5dd0e82 0x6962ee81a500e2 0x12641de855b0f9d) (w 0x16744798851118a 0x1c2438e85cb0346 0x10d422b81a50e0a 0x18140ec81d303ae)) (q (w 0x68e2ee8609036e 0x390202ec05d0901 0x1c6c35641a5821e 0x1c63848070834f) (w 0x114037831f1d09 0xb4e0ac815f067a 0x6dc0dc8e9f109d 0x305c55243d190de))) (q (q (w 0x24d443788c307a2 0x19c41a144578bba 0x2fd448f82cb058a 0x18c03988a91056) (w 0x1c743a287e3099e 0xd0e0eb884f0bba 0xd0e1a18bad1549 0xd0c3058e9f0869)) (q (w 0x68c43785b107a2 0x24d42ee8457134a 0xef44ec87448687 0x1d121e8cc110766) (w 0xa540cd44359dce 0x114037890b0682 0xabc0808d1302be 0x230c21a83b30fba)))) (q (q (q (w 0x24941e888f1134a 0x23c20cdc905127a 0x66c0dd8295968e 0x16946c3817910de) (w 0x5e60d185dd0686 0x1354510838315f1 0x1abc73a419b899e 0x2d244ca86d50687)) (q (w 0xecc34787b91152 0x26bc38287450e82 0x230c0cd88db063e 0x23c430589a50a4a) (w 0x17742d585ed140e 0x24ea0cdc1a302f2 0x235400286af1c72 0x24ea002c93d05da))) (q (q (w 0x247460189391342 0x24ea002c0051282 0x300c13e893917ba 0x370c115427d923a) (w 0x1d3c49c83d31466 0x24ec4d3872f0e36 0x25042b280bd0f26 0x135400288a904fa)) (q (w 0x342f689ab099e 0x66c392893d029e 0x68c2d585a7126a 0x5e40e9860b0a4a) (w 0x1b544a040058bba 0x2fd40e6868f0d5e 0x144ec88c30e82 0x5e40e9860b0a4a))))) (q (q (q (q (w 0x2bf2002caa50bba 0x340c46440bd8e12 0x75c74f417994b6 0x9f61e687468337) (w 0x1c46243cd8d42 0x1d449243d19186 0x1c4174435909e 0x1266236859888af)) (q (w 0x126224fc4371865 0x2a8c32f44998b4a 0x169466444f38c2e 0x1ab639c8d948af3) (w 0x1f3e61580071201 0x27e08c809f02ed 0x1cd42cc87130cbd 0x271628c8e4e90d3))) (q (q (w 0x27c00a89d98c1a 0x77c667813f026a 0x27e2ee85df0b4e 0x281e28b80190901) (w 0x146438485410d91 0x166413883e70816 0x281c3988baf1c9e 0x177c2d381df0c1a)) (q (w 0x166204fc09f0bba 0x54205c42b085a 0x177c2d380190036 0x12dc04f87350bba) (w 0x169c0ef8609013e 0x281e2d38d7e813f 0x286e215842d12e9 0x153459680190036)))) (q (q (q (w 0x28862ee85df0b4e 0x2a562d381df0c19 0x2a545038a21013d 0xf641c48790813f) (w 0x27e40681df013e 0x9921ecc70518d5 0x1cc46234a0785f2 0x6421687f51443)) (q (w 0x2ba42bc80150036 0x77c2d381a3013e 0x169439a8598813f 0x1b0c23b8aae9547) (w 0x5740118158955f 0x89c2328b6e95f3 0x2e2c4b344658e5a 0x57c0228c1c9613))) (q (q (w 0x2302596ccc102b2 0x1be25a4c8430132 0x24c25b7ced900be 0x16142c08045004e) (w 0x191a5c5c15902be 0x316c0ae80470092 0xc940238dd4975b 0xd841ae8af902ba)) (q (w 0x2f763938ba3194a 0x2fd646e800711b5 0x3046478800711e5 0x1a5a177c53905dd) (w 0x2b0260bc7b5103a 0x73c4274c478662 0x31ae003893698b7 0x296c46089911139)))))) (q (q (q (q (q (w 0x6143d54c819186 0x119c49887df1923 0x306c148825488cf 0xc943d54c9783de) (w 0x1ad45fd882106c6 0x119e003872708ce 0xd7c02480db1cb5 0x266413f8e1906ba)) (q (w 0x212a650c21f0e4e 0x169c306484b8d32 0x15bc2db8d60994f 0xe76273839c996b) (w 0x32f62858459091d 0x135a662c6a50c71 0x135e18f80fd0222 0x6d439885210ea5))) (q (q (w 0x239e07e88e68a43 0x1cac11384610c91 0x33362b6858088c3 0x2e2a667c1090cfd) (w 0x32b43214cdd8a12 0x7643064cad8c8a 0x13ec27780d299c3 0x11c455144ef889e)) (q (w 0x12fe0a584be9547 0x2f7a674c5291261 0xecc2c28bdf8dfa 0x169c7324ceb936a) (w 0x169c0dd883a99db 0x168a677c7310816 0x285c398842d0856 0x33bc6f081c9196e)))) (q (q (q (w 0x161c26684d309b2 0x33c650b85a299df 0x20bc2d38b871075 0x10ac6df840b0236) (w 0x2e1e3988cef085a 0x33ce24285b30b31 0x161c216842b19e1 0x10ac6798cf18e62)) (q (w 0x33ce5c38731085a 0x222441b871d084d 0x107c40f897b17ba 0x109c08d85a2884f) (w 0x1ffc2cc85a91076 0x1cc4216842b19e6 0x101c176882505d2 0x136426684d319de))) (q (q (w 0xa6436b4427905e 0x1d843d98bcd05d2 0x34540ae804701ee 0x107c40f836315f2) (w 0xc74357882f0e4e 0x20ec38e87190ea6 0xf542d1811b0276 0x10b4215842f07ae)) (q (w 0x2e1c6f0873119de 0xf4c26c84cd09a6 0x1c746c84427884e 0x10b421388370656) (w 0x25ec4174427885e 0x46c213888919de 0x1cc4216842b0b46 0x1d82213ccf11076))))) (q (q (q (q (w 0x32b207bc0f7020e 0x136a5c3c7ed0fc2 0x205c40244db80f2 0x109c4d78bca900b) (w 0x1cc426684d909a6 0x133426c87cf102f 0x74c05c4cef89a6 0x1e9c11681fe99e7)) (q (w 0x47c3aa87610f2a 0x574025802b024a 0x1e455c825b02be 0x12456e422d85da) (w 0x14d453b8b5912aa 0x1e9e21b85d50b9e 0xcec19e811103f9 0x20d256ec3b50642))) (q (q (w 0x20d267bc113022a 0x20d2680c133027a 0x20d2046c08d0106 0xd82681c0870126) (w 0x1eac3ac83d501ae 0x32a2684c3530176 0x15fa13fc61304fe 0x1bdc5f9468d8d1a)) (q (w 0xbb412a4ca9823a 0x343e3968b3a9a1b 0xa1a68ec17f0b95 0x166a693ceaf0662) (w 0xa442044d2d8a3a 0x19c54642918532 0x244e30b8912951b 0x1022222c4e10889)))) (q (q (q (w 0xa2c1a04d33837e 0x1a8c30d4d35851a 0x218c0de815e8c37 0x7245a488628d47) (w 0x11b400a4d378396 0x4d444447f58fea 0x6a43064d39827e 0x2b846118b869a7f)) (q (w 0x2d64034846a970f 0x1cfa6a1c53514ee 0x26726a2c54b0aaa 0x1dc70c4d4d88aa) (w 0x354e6e6842c9aa3 0x1f5a6abc4551309 0x353446447d78d1e 0x1bc4357869b114a))) (q (q (w 0x232c45c8727156e 0x92c00388c50f9a 0x2814653469b8aa2 0x119a452c3f5118e) (w 0x30343238b771942 0x23243098c971d1a 0x22f426f869b0cda 0x121439386cb119a)) (q (w 0x232c45c821f0b52 0x92c00388c50f9a 0x1abc22a8c608d37 0x87c3988c0d165e) (w 0x1abc6ab8d4e98c3 0x1a7443f86e90e7e 0x22e463088c90cda 0x2a6c12587cd1196))))))) (q (q (q (q (q (q (w 0x318600388c50e62 0x3184653c30d1535 0x318600388c50e62 0x7ac5cf84bb1191) (w 0xb5453a82550d5e 0x232c10f8c610d36 0x1cc412585a90f9a 0x1a6e45c8007118a)) (q (w 0xc5c4658d511085 0x2a6a3e6c2d515ae 0x76c2ac80d3014a 0x1cc403180771086) (w 0xd7a052c007118a 0x156639883251c12 0x1d7421b84391b61 0x15643d787b70f32))) (q (q (w 0x386412b89990516 0x1c9c1fa88cd043e 0x149434f86ec8ab3 0x2adc3308a5b092e) (w 0x1b2c2ac88cb0d72 0x1f340528007118a 0x155445240a59182 0x1c46280a5118e)) (q (w 0x127a052c8b90d36 0x232c33c8c0d0fae 0x300c30c88c10496 0x1ae433086e88ab3) (w 0x46c22a8da48cf3 0x1afc6f586490e7e 0x232c10f8e4f0d5e 0x19e6393869d0cf2)))) (q (q (q (w 0x2a6c33c85591191 0x1a6c46087cd014a 0x1c46287311172 0x1c462873115a6) (w 0xfa444a8414814b 0x23143988beb0726 0x329c12580a5000e 0x29600388c50e62)) (q (w 0x39a2acc55119a9 0x1a6e18086798fba 0x12466a784910901 0x1ba6037806714a1) (w 0x22ea3aec5a707a1 0x27141e847998386 0x1f365a388ba8f6f 0x173429285ff0386))) (q (q (w 0x1edc25e88c707a2 0x1f5e39c8cd88f6f 0x2dbc23f48a58b52 0x31dc1b149999db2) (w 0x25d24e2c7010ada 0x145e28c85171306 0x22e255bc5351c2d 0x1c8c39388cb1382)) (q (w 0x1c1c0dd8b8a9383 0x32c2569c8cd10c6 0x16940d14b6f97f6 0x29c2630c3d1118e) (w 0x50c4444ca78396 0x1cfc25985a11b9a 0x177c2d2855b0fea 0x24742d084bc9963))))) (q (q (q (q (w 0x329c4634cd587a2 0x34e442188bb19aa 0xf4428883150626 0x1e12653c66d0d32) (w 0x85c10f88b91c5e 0x335422a88c70c8e 0xf444e085a90b3e 0x232c1e8889d0276)) (q (w 0x1c5438986110c2e 0x1c6c65382130e1a 0x22ec16a866d0d32 0x72453849c18d36) (w 0x231c24c84bc994f 0x1c4c38683d1194e 0x1a64336871b0426 0x2704431869b1176))) (q (q (w 0x1c6c0054213923a 0x3184658400b8d32 0x2c53883d1118e 0x144418a8843038a) (w 0x22ec4e088630426 0x19b434c82d50d36 0x84e01689888017 0x2c37887b70e81)) (q (w 0x2e38d86990cda 0x22ec24ccb4707a1 0x1db6398876c8a23 0x17bc2bf82130b01) (w 0x2b845c38dc90dfa 0x262609d8a188427 0xdac12187f319dd 0x369438c805b01d2)))) (q (q (q (w 0x1b0c416873f0aea 0x79430b86630cb6 0x2c468871b08e2 0xf42074c3d10e62) (w 0xdac2d141e597b2 0x175c56942438e2e 0x2b840f2850506d7 0x231c46188630392)) (q (w 0x234428885a90b4a 0x7961e880e90016 0xf443f9c6af1c9d 0x1d4c62f87489383) (w 0x84a50cc5ff0b9a 0x70c54285ff0a56 0x161c46688bd0b6a 0x270430c848507a2))) (q (q (w 0x2c46885111186 0x173407488cb0e46 0x167409d8ad28427 0x137c0e185ff0a56) (w 0x1cc42e682130e7e 0x2c46885111186 0x2b4e0f283d1178a 0x140c15488910ea5)) (q (w 0x1a9422385530e92 0xf4439883f50e36 0xda445c45038a22 0x1bfc30883610e32) (w 0x46c1e984550c86 0x7944c587530b32 0x1c6c1e887311382 0xda607488cb0e46)))))) (q (q (q (q (q (w 0x210c39f87f50a45 0x2344288871b0066 0xf441b485750016 0x40c07d897c8a47) (w 0xbb412d8255005a 0x22740f587570afe 0x140c4dc86390b9a 0x1c4c29186a5088e)) (q (w 0x230c24283690ace 0x144438d80331086 0x3321b4c00b11a2 0x1b2438382c51692) (w 0x230c24284cb09fe 0x2c0748d7b1086 0x2446a940cd8f6e 0x10c406687f5095a))) (q (q (w 0x159c2bb85810afe 0x17343db821315a6 0x210c46181e507a2 0x2344288871b0066) (w 0x22e2066c3690016 0xbb46f4840716fa 0x2d2444e8cef10c6 0x34dc04d80911b9a)) (q (w 0x79424283d100c6 0x144438d80331086 0x2e62048c00b11a2 0x14c429581b70522) (w 0xbb446a80d10dae 0x1b242da889d058a 0x12d423687f50ce2 0x79430c88bd095a)))) (q (q (q (w 0x1c6c01988431382 0xda46bd88d10a22 0xf44048800b01d2 0x2442928e168123) (w 0x1444461857f0862 0x84e22a86428123 0xb162b386fd0b32 0x79416285d70121)) (q (w 0x230c1e887311382 0x24607488cb0e46 0x1a9436482850e91 0xda406680910996) (w 0x2c28883f50e36 0x1284383409181d2 0x17340db858115ce 0x324c5c782c50af2))) (q (q (w 0x231c7278baf07a6 0x1cc44e081e50122 0x234428888c307a2 0x3a446587230016) (w 0x24604484ac8017 0x33bc13782030ff5 0x5240a1893f0722 0x2274335809b0296)) (q (w 0xb5417882ed1086 0x3361e8873107ea 0x35a2074cbb307a1 0x50e46385a50aba) (w 0x26cc72f81e59086 0x33443183d101d2 0xf42066c3d10276 0x342445c40e98276))))) (q (q (q (q (w 0x1fc0a580d90ed6 0x57457c8bad1bb6 0xf4446688bd02b2 0x2324309811b090a) (w 0x218c06688cb0e46 0xb7c174800b01d2 0x50a03fc2ed05e2 0xbc4421807f0392)) (q (w 0x1fe074886307a2 0xf440e481c503c9 0x39345e387b281b3 0x9fc0ac8bad0736) (w 0x1fc06c84070812 0x1c8c30980e910c6 0x22f408d80cd1196 0x1fe00588c9119a))) (q (q (w 0x9a2066c81307a1 0x267410b86cf03c6 0x232c39186130c8e 0x168c251845508e2) (w 0x1cc400588c91316 0x26c16a807f07a2 0xbc442182ed113a 0x184c611836a81d3)) (q (w 0x53c46188c90e46 0x3a406641438016 0xf4431e8bd881d3 0x10b20f1c4cb0d96) (w 0x11c438789710892 0x26c2a981e31196 0xbc442182ed113a 0xf440748577019a)))) (q (q (q (w 0x19ac3618d4083c7 0x231c57081431196 0x15d40f1873f0b42 0x230c1e880e90e26) (w 0x334176889d00fe 0x3a63838756819b 0x337a0a1cbdb1195 0x11c40a141e3812a)) (q (w 0x2324357859b08aa 0x1fc1e885a90016 0x17fc36884068287 0x232c391899d0bae) (w 0x166c1e9845508e2 0x1cc400588c90ea6 0x1fc46183d10b52 0x50e06688630286))) (q (q (w 0x262c25e82cf0179 0x231c7278baf0b42 0x33443185a90286 0x2f6205ec07f07a2) (w 0x16a42cd846d08e2 0x1fc05e80d910c6 0xf443e686cb07a2 0x169425e860480ff)) (q (w 0x23441e888c70ab6 0x1eb472740bd80fe 0x115400588c9019b 0xf4423888cb0e46) (w 0x1cc425c80bc81b3 0x2f603f88d107a2 0x18c0f187070d45 0x1cfc2bb84f7095a)))))))) (q (q (q (q (q (q (w 0x2f406c8d4f0b32 0x230c3db83d10e62 0x2e7c027893081b3 0x3a46608c23133a) (w 0x16a443188d717de 0x23342e688c301b2 0xf4472786af017a 0x300c46586130e46)) (q (w 0x2c464807f11a2 0x1a840e184031d2e 0xf4c5a3880f1176 0xf4439880bd175e) (w 0x393a005c07f11a2 0x2c1e880bd8d7e 0x2a0a005c07f11a2 0x3514302407f8866))) (q (q (w 0x3663ae84bd0346 0x14b42938b971469 0x2d0445d81c30bfe 0xa1c14486a10e8e) (w 0x22f42da85cb1ace 0x2c46087310d96 0x1b045d78afd0e12 0x3a62eb83d11c9e)) (q (w 0x28d42028bab1751 0x22ec0e185ff0a4e 0x1a7c3a383b31682 0xf4c2eb80e90e7e) (w 0xf4439888bd175e 0x3a652d800b1182 0x2c06c88c71186 0x5942cc41439192)))) (q (q (q (w 0x1e943848d4d0b46 0x2a6c44e89d70a82 0x1cc445d80a51682 0x1c8c1e88e4f0d5e) (w 0x33e20b2cc031196 0x14b451a868d1756 0x7962fd85ff0a12 0x230c52d81650386)) (q (w 0x36446381430b9a 0x232400588c1117a 0x346443140d98d96 0x12f446388c314b6) (w 0x23220a1c00b01b2 0x3a60a1800b01d2 0x123c24b804908d5 0x59615480a68287))) (q (q (w 0x230a134c11902e5 0x230429b85ff0bae 0x4fc08c816c850b 0x182208cc013002e) (w 0xf42154c60d0f6e 0x466043838d0232 0x4c00b813f04d1 0x9a61e88087071a)) (q (w 0x2b3446285a90509 0x28140ed884304d2 0x4661fa8119036e 0xdd2134c7311535) (w 0xa1639c8333028a 0x101a1b4c2930c51 0xb3c3a5428d851a 0x1fb21b5c74f15fa))))) (q (q (q (q (w 0x83c317439b8dd2 0x10161bf8c9f0226 0xb9630b866505c9 0xee01d84fb089d) (w 0x20ba223c13b1335 0xb0a250c13d0266 0x273a14ec3ab053a 0x41654b8105004a)) (q (w 0x197c161c6170cf9 0x115412c8217190e 0x12144c884930da2 0x382a251c0790496) (w 0xbb446a82590d5e 0x12b6080887084b3 0x18f446744fb918a 0x11547538c448a07))) (q (q (w 0x52c2ce859b0e2e 0x110601384408a23 0x3a62291cc7108fd 0x3b223ac73708ea) (w 0x1cdc1bc83ab1406 0xa0c38f832b0c2e 0xd2a075c0eb0aee 0xa0e19583ab06ce)) (q (w 0x1c7c30b83c701d9 0xa0c07540ed8aee 0x1c6438f80e501da 0x1c7c39b86170656) (w 0xcac072871881d7 0x39639b86170e3e 0x83c31982ab069d 0x224c14340ed8e3e)))) (q (q (q (w 0x185c07580e501da 0x11d421440e58656 0x3b431b803f0476 0x1c7c1958617041e) (w 0x33bc41940eb81ca 0x1cdc23d8e9881db 0x2e541e3834e8507 0xfe38f8429007e)) (q (w 0x84440b86b91065 0x3ac143803f0c6e 0x1cdc32d8657047a 0xa0c072871f0656) (w 0x5201fc6170d8a 0x18dc22680eb94ae 0xcac39b842b0422 0x185c14180e50e3e))) (q (q (w 0xfe362803f08ee 0x10aa072c5771b21 0xcac30b87371566 0x3aa11ec47b0e3e) (w 0x18e46228a030d52 0x185c39b8a590862 0x194c22a871f0656 0x198c499821108ee)) (q (w 0x198445b88fd10fa 0x3312075c03f0cca 0x8f2155c015089a 0x84415540eb81d6) (w 0x39440b423d8e3e 0x185c39b8a57047a 0x11dc23d871f0656 0x113431c40e581d6)))))) (q (q (q (q (q (w 0x298a075c71f0422 0xaae195837b07c6 0x1f0473f856f0b21 0x14bc29487d30fb6) (w 0x39a41ca802f088a 0xd9e39282ed14b2 0x21bc1b382ab11e1 0x24d4482893d08aa)) (q (w 0xdfc25083748557 0x22a449282ab11fa 0x198c19587370c32 0x39401f86530cca) (w 0xdfc30f85ae8557 0x1c621b3c32b11fa 0xdd423f84d51986 0x1c7c195861715be))) (q (q (w 0x1cdc01f86530cc6 0x1e4713437981ca 0x22ac43888f3124e 0x40c43843ab800e) (w 0x199433180070756 0x1cdc01f865306ce 0xaac1bc837b01ca 0xd9e003894c8557)) (q (w 0x198407282ab1282 0xf3c1a740e5807e 0x13ca155c71f041e 0xf0c3288379963e) (w 0x1cdc1bd8c0114f6 0xeae072871f0656 0x44328820f1761 0x4f458c43e38e3e)))) (q (q (q (w 0x2f0c58f83e2827b 0x90432f832b06f6 0x90607286170e6e 0x1cdc5938b2307c5) (w 0xf241bc444586f6 0x3b401e83c30ca2 0xeac120844501c2 0x1c7c195873706f6)) (q (w 0x396072803f0cc2 0x23f41bf813d01d9 0x4f601f86610656 0x9061958a7b1351) (w 0x249a1bcc6551571 0x46c0ad80790296 0x1016202813c8757 0xeac0ad8007150d))) (q (q (w 0x1c43843ab8236 0x6ec116444590de 0x24144928941126a 0xcdc30c83ab0206) (w 0x1c455422d888a 0x304411683ab9152 0x18f409e814b045b 0xfc33286610cc6)) (q (w 0x4cc116413d81ca 0x198c31e813d028a 0x39401f86650cc2 0x8b61768378827b) (w 0x249a1bcc9251282 0xde4003894d045a 0xeac608832b088a 0xde609e8404845b))))) (q (q (q (w 0x4f41bc8ab30459 0x198c330866501ca 0x185c195871f007e 0x83c76844058e6e) (w 0x45c15544758e3e 0x2ebc25b8a03047a 0xde41168a57080a 0x198433280e5027a)) (q (w 0xcac38f803f0cc6 0x28d201fc6170e6e 0xcc43df40e5886e 0x7641e58776822f) (w 0x8b6080875a827b 0x294213ec6ab04f9 0x212a1bccb750246 0x10634c80c70082))) (w 0xd8a063c13717c1 0x26d209bc3610312 0x1e6c3aa80f70ada 0x626033806f0f2a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,15101288532),(3,712789),(5,13490356276),(6,548888),(7,1008889885857849365),(8,106115691372716),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,657604719426961424),(15,116008275722245),(20,1098999258914635796),(24,62871669684270893737582734),(25,1098940437995462673),(27,262474118076966323544475885574),(29,13423386765),(30,9002857885867424759941),(31,127008962437301),(32,9003096602489420226760),(44,1035941177416278159),(46,609136020532996765652872659143),(56,1802451),(63,436895898602676297),(64,6678482547141717557264),(70,7895895594564756512854),(72,65289669010057028514816135),(79,123709488111769),(82,8892199937217837563945),(85,508963388110798895),(91,1040432131384615062),(92,113810192146567),(93,1491011),(94,16174997711),(95,8855247886883912065045),(96,508942495712141344),(97,14765433006),(98,1040432681274720422),(99,6789122479188067098759),(102,968338797983735878),(106,106115020169376),(108,8892357577504822861876),(110,8412530502476195242009),(111,1031427681043259561),(114,486444291267928137),(115,16175112380),(116,72846193274919505126662196),(117,8707894651364148945029),(118,131951194325124),(119,65289669010057028514816133),(123,14942245541958624911366),(130,247727118711201797),(133,55528894382085),(139,860288146155643045),(140,7121253953303814922292),(145,391835709717291015),(147,14647106643980540108804),(149,727944410211966414434402107398),(151,8781618568467641073831),(155,727944410174865749708068012038),(158,123708011643061),(161,98531217821736868141146180),(163,609136019684333933426464112808),(168,8194355953691415560143200380420102),(178,112162870763652),(188,68916151226370659038167060),(189,83567179104280),(193,119859586490514),(194,4353872999242873102374),(195,9076883577684478050358),(196,88557542911920581306949641),(197,125351036977206),(198,981897982156013608),(202,56631627382820),(203,454899300049502253),(205,1013430876799959185),(209,15101288664),(210,46733808115765),(211,1103513866007576748),(215,7010614031154278482062),(216,1013394588621217934),(230,16175038645),(241,950370032562618505),(242,2271879968816768443708046876098592),(243,121501739794485),(244,1556591),(253,10773132750418941878276),(254,10773348923201055662084),(255,10773348927599370608644),(265,896281204415586402),(266,73752887558569537844977832),(269,16175128769),(276,477901681429988739962983628950),(277,1315888263386586928308278557191955302624641064),(278,29138735996936),(285,73753035317191153793925269),(286,8449626719135353708677),(288,9002839870919159234708),(289,9076766467048917590183),(294,58035007166108946034851892),(300,4990044759108074997808507285479432),(302,508967235931873297),(303,87970997715007),(305,1040457421158785193),(308,14429986988),(312,12953575596),(313,53332488618001),(314,9076843046385531273315),(315,6678482547142590365841),(316,262470492295739760873408970758),(317,15089819494548301324294),(318,120960037953709),(319,4353895527686773006368),(321,8560329705974398378119),(322,968375087236694163),(323,12483674284),(326,292768064733552672),(327,7121289988698641997972),(328,59927746158624),(330,14429093952),(333,105014165512252),(334,12819341489),(337,262469585601320996808448745492),(340,1013428675495067700),(341,1031423832416952468),(349,1098979476296204436),(351,132506252288153),(353,8855486621102590460072),(354,74356907868078335224242259),(356,16175128759),(358,66800826311576018872311944),(360,69823915520285844989608071),(361,212947752088533837111596621844),(364,6715425574331791884309),(366,463926292661289037),(369,15033172022),(370,127008962355369),(371,292766964148019217),(375,604187283169807904524934127633),(379,97317852356646),(382,14315123785353289572356),(385,1085469776657350801),(386,2150145887743171664255145149112326),(389,106115355779217),(397,722987209224346665920328048644),(404,864790638552858648),(410,9076897086833086128275),(412,30528771529025054283636789),(417,1581167),(419,846777897163456660),(424,869295895300276372),(426,16174932140),(427,51131653275669),(428,436899746289295377),(430,34088551759894),(434,130845575004182),(435,131955757547605),(436,486444289657118765),(437,16510779612),(438,1108016361492504727),(439,855785096552431766),(443,9002961468658854166676),(444,119989097627480888594079762),(458,360328107062009881),(461,2150158270771006149771421596925961),(462,51132458672198),(463,8892344074404938121361),(464,1564844),(465,1085493416425758873),(467,8449514110451293954184),(468,454910295971110953),(469,14362673192),(470,436896996301938708),(482,106115221610641),(486,132505916678317),(488,14362771508),(492,134704671678662),(493,123314603001751481291939888),(494,454916894383292489),(495,106115020169364),(497,8449478085502700003502),(501,35738289045529),(502,132504104657065),(511,52232104517700),(517,9076770979991910400132),(518,106115154313369),(527,80273342496835),(528,144296838723723621971026709771024144056324),(529,3689691127350883926025),(531,7932757550916841644097),(532,108311694327940),(533,109411205955716),(534,116008275722372),(535,124804368744580),(538,900799095948648457),(541,4169419077551936315397),(544,11953868503918762827785),(545,11953940561512800755716),(546,14362542104),(547,7969961819877632319624),(551,112163609419908),(552,4353927053985890885679),(553,574473094674898860917516206212),(555,80273342496855),(559,328798508603850769),(560,495452588758982663),(562,463918594066161671),(563,686641072052567967518955442850182695172742986536658976772),(564,14905446628856175190060),(565,12027736550504854511622),(570,1031448572636602541),(574,1035945575865450695),(576,1035941177416278150),(577,508963389318815791),(584,74357424394980680718205128),(588,12953485364),(589,8707894637619850805385),(591,486445391383535689),(592,824242854582845524),(593,40878629238020317828081670484486594585),(594,106115020226713),(596,2015404),(597,106114214789273),(598,963853888912793621),(603,1892559),(604,16510755023),(605,1085493418036633764),(606,1013431426019131444),(607,118209782366374),(608,106115691421877),(610,9002857885317668872340),(612,15053020595190753755202),(614,112709740839044),(616,35665710034617308832768041),(617,113809252466820),(619,19607857435523179411169893975138148358),(620,120406322233476),(621,3136275284443231625238),(622,106115154387079),(625,328776518169952263),(629,9076879074632257503382),(631,60453559790618005377974404),(637,963869286505037845),(641,2271884921785777626877429379833922),(645,531481387455881295),(648,609131789255622021463344529511),(651,118761685917903),(653,8302007724501015724182),(656,968387732090126486),(657,9076761964549875679366),(670,9076608793777388912692),(671,604184865318429917036764512392),(675,1085487370991116421),(676,34155954870293305093595161),(684,8892375604549394178224),(697,15052948535398095282194),(701,328789163828887559),(710,382843355748802585),(711,436899746759057433),(713,382838957635182617),(717,118761685827734),(720,1013428127551529110),(733,1035927981732978822),(734,52232909922324),(737,16510476487),(738,97315973308454),(740,1040455223679312073),(748,53331481927712),(756,752166012648308758),(760,1035947774888738918),(761,56630687752199),(762,3910993502292410744876),(764,29140078370836),(769,11745362070),(771,134155788058797),(775,3726688205987186515988),(778,508942496047505425),(781,8892375591354986004653),(786,9002475034260908974121),(789,574474002033395896488501248134),(790,1040449724912705686),(791,8449437548707872800916),(794,1062977070777794724),(797,17614360195764928077432756408097587204),(806,102266461036689),(808,106115557138606),(812,8560329682332482371753),(814,2400521),(828,132506520658094),(831,3726625148993387438100),(836,3911173669917072728105),(837,56826302738913760392159305),(842,1639371844329504812),(843,1639370194458083372),(845,132506520658097),(854,7969961829224420925593),(857,2213847997219260760069),(858,1648379043718479918),(859,1648378493358686254),(861,8892407130847639412820),(862,9003042553245839507540),(867,13893116079),(868,1080995317645164718),(881,1108018012437807285),(883,1031430430090764457),(884,14647043593583743614985),(885,454914145604149284),(889,16174719149),(891,122406432757871134803902470),(892,132506655170726),(893,35667481133741210023370822),(899,98966247743509),(912,106113073053720),(925,97309530816520),(926,15973408940),(927,981897982156111924),(938,1751936540138848260),(939,53332018872340),(940,1769950938648330244),(941,13745237663752),(943,1751958533056086060),(944,1823994134176776196),(945,3318039),(946,1842008532686258180),(947,59380406575172),(948,15369511103),(950,15369691329),(951,3318025),(952,131948576514089),(953,72845750530553640209686664),(954,1761463),(956,3318029),(957,3579060193706555678737),(958,436871705521192977),(959,3318031),(960,30239858483222),(961,25994340200031293565616132),(962,7932955736241568268438),(963,120958426595392),(964,15839232179),(965,3350807),(966,8818399452329718177942),(967,16175128757),(968,1031430429889437856),(969,2393579375176078282825395001819152),(971,990847446915817492),(972,864790091011620897),(974,3350821),(975,3186983),(977,3252519),(978,869298094524932256),(979,153825576576395270133776838970697438535746),(980,73753367372096930460311716),(981,1769972931565568044),(983,1783483730447679532),(984,131952939368598),(985,1819512527466643500),(986,1842030525603495980),(988,12953395353),(990,4353679326866038972454),(993,14499618272979467206722),(994,14942340130748496445506),(995,135256306655413),(996,132504104640681),(997,725127372453650452),(998,118209580105780),(999,119861130412236),(1000,3394583760615760257033),(1002,508966136890007593),(1003,972895731106373785),(1004,3318085),(1006,12953559214),(1008,3252551),(1009,12685058222),(1010,3318087),(1012,106115221495968),(1013,1085495068914892964),(1014,14610298737421724516418),(1015,15503728829),(1016,4353927053984011837481),(1017,1761391),(1018,981902929958609095),(1019,46733271162933),(1020,3318097),(1022,1085493419378811056),(1023,981897982156275784),(1024,103916198355125),(1026,3006815),(1027,3318111),(1028,828762948898226326),(1029,508966136890007569),(1030,123708011520153),(1032,3187055),(1033,118201862455328),(1036,869298094457880745),(1037,1892542),(1039,80273342496875),(1041,54406163419695884471517239),(1042,756685010740740136),(1043,1026900988382969956),(1044,1013431426019229760),(1045,1974447),(1046,9003056068993060806857),(1047,80273342496852),(1048,864771401797632064),(1050,963850593599782998),(1051,819735405523927094),(1052,1035908187637710950),(1053,684627416702812184),(1055,8892267488468502978696),(1060,116010759012502),(1061,132506655170724),(1066,34155880939180379420876841),(1069,508950742586228783),(1071,8302016732800855711828),(1076,8781690629361354981542),(1077,1008886589873487968),(1085,436895898468458528),(1087,1085495067438293168),(1088,14764843069),(1089,17613751723476818195269630866523045894),(1090,132503500660884),(1091,1044961022799421613),(1092,810728206269186100),(1093,9076653871010986516646),(1094,131957302001805),(1095,2150158270771006118239079124811820),(1097,1044962122512392367),(1098,1108018012437856445),(1099,15973802174),(1100,7674633757517434462344),(1101,279808000370424893023302664236),(1106,968389382095954073),(1114,53332018733109),(1119,7121298997548305088657),(1130,508967236401635369),(1139,14647097636781151133702),(1142,486444288650321940),(1150,1031424932129742981),(1152,119860593524820),(1153,486444289657053225),(1155,3726625153942532038697),(1157,2150098844208105591415719610859524),(1159,815235655193903188),(1160,1040450275608019076),(1161,8560329707622524969126),(1162,1040455223410622617),(1163,47832447107091),(1164,8560104494653659881605),(1165,47832917008403),(1166,16175112412),(1167,1099010265776357580),(1169,32989040254996),(1176,32039670540121858879045636),(1183,1892527),(1189,4132561606655657517102),(1194,62129655373895),(1198,8523206493555462152217),(1201,495452590638293065),(1204,62128782958640),(1205,16174735541),(1206,8560329699925943435414),(1207,968382783885336742),(1209,382838957366747161),(1210,118761685926086),(1211,4353895510643671613462),(1212,819738700769837077),(1213,382835107532316694),(1214,21762103707197362225094660),(1215,16175128766),(1216,72544293960501566989910176),(1217,1949907),(1218,495452588557656105),(1219,531458844581601302),(1220,7969961824273598414993),(1221,118761685926038),(1222,118761685926041),(1223,84122774044756),(1225,391851654649405465),(1226,130299644903508),(1227,8302007711854148894856),(1228,8892371100950370828488),(1229,7969862735735947444360),(1230,531485236082286662),(1231,32040039506532928642973762),(1232,463926290647785513),(1233,14765490357),(1234,14765531317),(1235,16376455388),(1236,828762948696899734),(1237,977365238222061640),(1238,977365238222078024),(1239,2015425),(1240,101167352037526),(1241,508942496181723153),(1242,454910297112125460),(1243,9003096601389707108548),(1245,833250047998476328),(1246,833201119059836952),(1247,74357498236005668642955430),(1249,833265441161150488),(1250,160630891181837439196358242988596127776772),(1251,118210990121095),(1252,604187283133076589952284164256),(1253,106115355779241),(1254,1013429776953188485),(1255,30240126828564),(1256,16616688747296235092697038377055305734),(1257,134153035948125),(1258,132506520879292),(1259,833250047998459944),(1260,1013428677844263072),(1261,262470492037476332793191841836),(1262,14905446628856040955950),(1263,8264952076524132671509),(1264,968384434159108228),(1265,9076626847213796114495),(1266,106115221553305),(1267,16376365117),(1268,855785096552530070),(1269,51131653275696),(1270,16376242364),(1271,35737685065760),(1272,1040445326866563217),(1273,105007722922016),(1274,869298094524858513),(1275,33551602663459632861003820),(1276,8560262140434176327816),(1277,8892375589155425976465),(1278,132505916776636),(1279,62128917159968),(1280,8781695141206178586793),(1281,12819292332),(1283,58337459986447837458366600),(1284,7895931627206777421888),(1285,14765490285),(1286,950360688727212182),(1287,123709555343565),(1288,46733808001044),(1289,123709555343513),(1290,15839494323),(1291,84122774044758),(1292,609140252585116669559515389984),(1293,972895726811005060),(1294,7969822186295728988181),(1295,414377898989232148),(1296,1013428127752855750),(1297,310774765319159813),(1298,16174997685),(1299,32989040255012),(1300,1076416942568824873),(1301,12953509999),(1302,1026923531727184040),(1303,132506520723637),(1304,1044961022799618212),(1305,531458844581601318),(1306,486444291267928132),(1307,9003051563743092105399),(1308,454892702644117542),(1309,65287897906426778783719557),(1310,50583239802933),(1311,53332018872373),(1312,900803494062653461),(1313,35738289045525),(1314,8412616123095850721344),(1315,756688305986535445),(1316,508960090381426720),(1317,508942496181854240),(1318,454914145604223049),(1319,114905475416096),(1320,1787965337157812228),(1321,414377898519330836),(1322,1035911484024725525),(1324,328801260268757017),(1325,8412616116498780954676),(1326,83015275585556),(1327,8412616117598292582454),(1328,123709756735648),(1330,9002857885867559002276),(1331,6641476438213530296372),(1332,1022421581367271574),(1333,508960089106333704),(1334,382836208453320729),(1335,1026930671908069381),(1336,8892375604542145306656),(1337,4353927053983474966566),(1338,1108018015457779889),(1339,454910296977907782),(1340,1085493409982595092),(1342,382835108740366361),(1343,900799097895395409),(1344,132503634878638),(1346,53332622876704),(1348,11275001896),(1349,436884902009765913),(1350,328793011515498503),(1351,4949482415780776796520441406890021),(1352,531454996156563478),(1353,531472589483565078),(1354,1013428127618572441),(1356,9076653869361651695667),(1358,8523260544995784310824),(1359,72845455238512379174199438),(1360,1040449724912705683),(1361,1040455223410835657),(1362,688182),(1363,87970930647182),(1364,292763115857379348),(1365,932349587208978577),(1366,123709890871380),(1367,1044962122311327951),(1368,9003056068993060470893),(1370,9076622334260735811609),(1371,508960090381426753),(1372,328789163828887577),(1373,531485236082139206),(1374,35667370426246371828293687),(1375,106115221594257),(1376,132504104681649),(1377,132504104722613),(1378,1819512527936528430),(1379,508946894765039624),(1380,32038969464754120205443078),(1381,8523413684433733386406),(1382,12080308276),(1383,118761685434515),(1384,454910296507842580),(1386,14429986999),(1387,132506654875825),(1388,328798509677707281),(1389,68916151280401209981665300),(1390,722987209224391705216009207848),(1392,508960089911697440),(1393,436884902144081945),(1394,34088551882790),(1395,508942496181780497),(1396,1013428677173125280),(1397,16376103021),(1398,4990042272347147856988088550359193),(1399,9076838540034976899143),(1400,7969822190145161576581),(1401,127005673848919),(1402,14942159966418610733060),(1403,846776241452892228),(1404,17593863946245),(1405,65289115526649130328965256),(1407,869295895434641574),(1408,1108012515282370727),(1409,106115154485398),(1410,1076480171736342663),(1411,463918595878494230),(1412,16107003952),(1413,4353823444802960957447),(1414,73753035317191151377784965),(1415,1022420481855627428),(1416,1022418282630906004),(1417,130303671771268),(1418,53332421566496),(1419,508966136420106257),(1421,1823994136525709318),(1422,454896551404675113),(1424,101167352135855),(1426,531485236082286630),(1428,110016419044542853218402348),(1429,101167352037529),(1430,262473817100029646079260827668),(1431,56631627399206),(1432,463926292795432998),(1433,8302007694811517321352),(1434,3910998008641287004206),(1435,1080943081043664937),(1436,7932969250889076744342),(1437,4353895502396998885398),(1438,4353895502397200211990),(1439,35667112099754152529567769),(1440,135256105033917),(1441,12282405017),(1442,1085491220020134095),(1443,1761473),(1445,35667112099764048738312214),(1446,3800484190580187258921),(1447,36876591384756232254799909),(1448,4169401060404647960601),(1449,16174932161),(1450,463918595073040409),(1451,454914145604149273),(1452,508960089106317320),(1453,108308070047764),(1454,32989040255001),(1455,56826302738913760392159300),(1456,1080994217999442085),(1457,14647012062339038109700),(1458,118761685852295),(1459,382843355748802580),(1460,2150190453584585897409895756611588),(1461,131399223705648),(1462,508942496047636512),(1463,4353895526036834500615),(1464,9076838533990616473750),(1465,123314603042287727034376258),(1466,22542136057861),(1467,463926292258414633),(1468,25994340335139282386731012),(1469,73751411481224184024399904),(1470,19042611016973841802141704),(1471,3800421132487614603289),(1472,1080994217999442092),(1473,132504104698001),(1474,15053034108739421585474),(1476,1949759),(1477,262471096758649569834780794900),(1478,1031423831812808851),(1480,53330676531260),(1481,131404324577447),(1483,33853944744784538091667500),(1484,32946918338680239438708780),(1485,16576577590),(1486,454889953395154949),(1487,60480052568102),(1488,1085498366040080557),(1489,531458844581371923),(1490,1639370194458222636),(1491,118210453495989),(1493,53332421550148),(1494,35667112162828185403334663),(1495,1761470),(1497,1761343),(1498,8892321555306618781780),(1499,10779756655021723009459470030107578196837483560964),(1500,83566440677397),(1501,8892267504412428337297),(1502,14905446628855638204448),(1503,118478862856832460708495401),(1504,1108005919353659542),(1507,1823994134646661126),(1508,3726625152843020312601),(1509,981897982156210240),(1510,122105677222655503660146720),(1511,270233571573309445),(1512,130299712094288),(1513,436899746557763616),(1514,328785314934104084),(1515,53332018855968),(1516,131956832133326),(1518,2150098845719594947859730302967830),(1519,846732261524660292),(1521,123615875086324775648419849),(1522,15973671102),(1523,123314603042287727302688800),(1524,2292174755704676234238833056997408),(1525,1581239),(1526,16107003984),(1527,55531042119757),(1528,382828510462550033),(1529,122105677222655503324528672),(1530,14362787894),(1531,7181475908),(1532,35665599322622171222974501),(1533,531481387455406087),(1534,118780872779649556926545964),(1535,153825243944818341567565991140744711487520),(1537,1974503),(1538,16175128791),(1539,14905446628855839596585),(1540,2015415),(1541,2292174757820739149429402396712992),(1542,495452590638030889),(1543,247720521641435143),(1544,14362869824),(1545,35738289086489),(1546,463918595274367001),(1547,32947139744644019507281964),(1548,13422362678),(1549,59380540940324),(1550,262473817100029646078455365636),(1551,15089733919008555704326),(1552,454903699236659205),(1553,4353895526039653310496),(1554,2292174748450641606618551584735238),(1555,328801260268625925),(1556,118210385412150),(1557,981902380337037398),(1558,860252403705200678),(1559,262473816140654823666065154054),(1560,1085495069048963248),(1561,59380540940356),(1562,454893802491289620),(1563,869295345544569001),(1564,34155881083305463906639880),(1565,1080995317645107374),(1566,33853944758301934177763372),(1567,103908211408928),(1568,55531578957860),(1569,2150158270771006118223683948429316),(1571,1085473625350758577),(1572,33853944758301934177763377),(1573,132506654875831),(1574,131948576776265),(1575,123314344747336099095494722),(1576,968379483134885942),(1577,454917444675936324),(1578,118211661463735),(1579,46733807747091),(1580,1085494518957662409),(1581,88520954380304),(1582,22542538678277),(1585,53332488609824),(1586,64878367531046),(1587,454892702778163205),(1588,58830650777673),(1589,15033172055),(1590,1576312102623821902),(1591,118209849516210),(1593,1108003719121911891),(1594,508960088569380905),(1595,2150098843603716459575852614696964),(1596,436900846270685201),(1597,1108003719926571031),(1598,540388006933486951092680707865685717622805),(1599,463924642386993193),(1600,68916151226403644051456025),(1601,70125667467949770584162437),(1602,531472589483352083),(1603,1071984270166769830),(1604,70126110225834137407783044),(1605,8560262142083443769477),(1606,70126110225837986101665990),(1607,4888516331427128422211278550925446),(1608,7971279160124527977307675252064294),(1610,463918595274121235),(1611,463926289976598566),(1612,972895730502393991),(1613,15089819494550180372486),(1614,8892267488468502978700),(1616,140212619958855378489810073670331843026948),(1617,436892599463739424),(1618,2398355982998862823446),(1620,153825243599987664419592826916152837070854),(1621,753731),(1622,807172572984494191654445105224),(1623,463906499438460975),(1625,144296838723706290810476723457673614475268),(1626,51133398310982),(1627,981897982155882520),(1628,183),(1629,8892393620047616409769),(1630,4353895526038445301828),(1631,88255311515560969450618884),(1635,53332622876737),(1636,1013428677307343008),(1637,65289410679069454651039877),(1638,50583239294995),(1639,3726625148993387438105),(1640,454910296508121096),(1641,1108009217821393049),(1643,130299040931908),(1645,508960090515644448),(1646,2150170654402971449652994518491156),(1648,123709555343553),(1649,7969822190145161461895),(1650,972878684850626695),(1651,4353940564784773193801),(1652,2292174754193703449684779915591684),(1653,3726625148994394234900),(1654,123709488152729),(1655,80273342496881),(1656,968358042323173508),(1657,123708950913159),(1658,131403518713964),(1659,7896021699202881994838),(1660,33853944744784538091667493),(1661,10810269458237556883522),(1662,574464934056645516158470684704),(1663,8892393620598513279152),(1664,7896030706402270937174),(1665,7895967656007152246870),(1666,454914145604149268),(1667,436899747497435168),(1669,1085491219684466848),(1670,508942494772543524),(1671,3800421122591674408982),(1672,34088551882774),(1673,29139205824534),(1674,436884899660742676),(1675,1949879),(1676,53332018757657),(1677,16174792879),(1678,120960977617043),(1679,71636529450430094686429326),(1680,1044962122311262409),(1681,680108418610380838),(1682,5704802357),(1683,74356059178275094559817878),(1684,72846340934460285912645768),(1685,8449455562006065258644),(1686,1076479072627450006),(1687,35738289143833),(1688,1085491220020125897),(1689,35738154827793),(1690,29140346839060),(1692,7932910683750807928884),(1693,65289410679057909309161607),(1694,16174932158),(1695,1013428677374369943),(1696,8781695141208057897161),(1697,443746983879400091072975632908191170854953),(1699,35737685082132),(1700,46733606690866),(1701,46733606707253),(1703,120411020517574),(1706,508960088569397265),(1708,15369511085),(1709,35737819324441),(1711,6789163011584847675537),(1713,292768063391268881),(1716,123709555343505),(1717,972895730904801415),(1721,135256038228174),(1722,81917643235378),(1723,224308627234874),(1725,131957436235919),(1726,8892402629995650343087),(1727,1013430876934512793),(1731,123709756727450),(1732,6789090952341206663189),(1736,1099002567986700466),(1741,454917444139032612),(1742,828762948696719423),(1743,72846082459332233862955144),(1744,508962289807368260),(1745,508962288800735305),(1746,120410953269398),(1747,184661330094096391),(1748,35735805804564),(1752,88255274414892394825711620),(1753,14315123789751604518916),(1754,65289927187903518518485139),(1756,1044962120431952038),(1757,14362787959),(1758,1080973868241920017),(1759,118211594469526),(1761,62127776063527),(1762,1013430876330598560),(1765,688330328327469298499432153106),(1766,118761685328007),(1770,262463237744553761983627837444),(1771,8412679160296561352741),(1773,178283314408939000453610389508),(1775,508967237542551600),(1780,118761685704851),(1781,4353927053983005065238),(1782,454892702778335252),(1783,4021845109567419392038),(1784,130857723199678),(1785,9076622342514455814294),(1786,65289927286993155009855620),(1790,119687567288493311217205314),(1794,391847256133115929),(1796,2015295),(1798,15839232093),(1802,74356870835014338048475289),(1803,53332488618049),(1804,463901001410486280),(1805,4353895506245625225257),(1806,463904850171043881),(1807,4353873005292334759986),(1809,463918595744276548),(1812,65289927187904618030112904),(1814,53330676531248),(1815,105009870544944),(1816,508942496182009897),(1817,2150170653798360943369593620054020),(1819,896271856888840265),(1825,1892545),(1827,454910295165779973),(1828,53330676514864),(1830,55531914371117),(1831,1949911),(1832,15089914069593136472110),(1834,70125630574459423940616337),(1835,2150190453584401461496005454520324),(1836,1472713363241877508),(1839,436884902143983641),(1840,1319612968828518444),(1842,118761685827737),(1843,1112492474403037348),(1844,328789163828871193),(1846,1035941177416278183),(1849,15973802177),(1850,1949889),(1851,2150098843603716468584700197396484),(1852,247715573369307155),(1853,91816603738213),(1854,531458844850053158),(1855,15089828501747556081668),(1856,3726625148993857298457),(1857,122407539720160235898421252),(1862,454917444138770437),(1864,1639370194458124332),(1865,3726683708984293662752),(1869,508967236401504301),(1870,62129789599789),(1877,35737684967444),(1878,454899300049428500),(1880,876598),(1889,15369732284),(1894,35737148137504),(1897,7305658333200229924999),(1898,824256599887757462),(1901,15301640246),(1903,869295345343078550),(1909,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080776 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x962202c4810b3d 0x115432088cb0c2e 0x121424a88d51902 0xbb455c80790496) (w 0x128c32088ca84b3 0x22e223fc6cb0d5e 0x18e2251ce1912de 0x23240f5868f0e36)) (q (w 0x1e5440886b689e7 0x6ec5b641ff83fe 0x1b5c15c81ff0526 0x2ae4465861709e6) (w 0x334446482ed1cd2 0x14a424984390862 0x345a0ffc079092a 0x18d434786d70d5e))) (q (q (w 0x18f470c867b1172 0x124c464843103fe 0x92c365848519a2 0xbb473481eb00f2) (w 0x232c39a847e83ff 0x1b5c36e8641090e 0x96439a88ca88ff 0xbb455c86cd0c82)) (q (w 0x9ec2b5858284b3 0x13ce3ef87e70f86 0x121c27984a308d5 0x96436d852f0a52) (w 0x7fc22a804f08fe 0xbb41cb8ab9042e 0x1c45e88cd07ea 0x218c03c824b07a2)))) (q (q (q (w 0x7fe2bb8888809f 0x340212cc13915f5 0x1c6c416447f8282 0x13ce0eb8aaa8947) (w 0xf8a2a0c66d0ab1 0x74412c43e187c2 0xf8e3968b3e84b3 0x217a2a9c72d1615)) (q (w 0x1a0460b45598a9a 0x15be1de8b348abb 0xaea2bcc72318c9 0x1c743e342bb8e3a) (w 0x16be3958dea8b23 0x32922e5c72b1579 0x1cac5b7461f87ae 0xb1637a82c48c87))) (q (q (w 0x135a32ac72b1695 0x1cb411544d7801a 0x109621289c48457 0x302a32fc7290f25) (w 0x1ca45db46818386 0xbbe12582ee8d1b 0x2392351c55b1861 0x1aae34386851046)) (q (w 0x30c2362ca031115 0x5407646cd95ae 0x10b435688368d9f 0x1c49c46ad8856) (w 0x9ea3aec9450e1f 0x1dde0af815d0242 0x34523c9c52d10f5 0x1bc0338b631886))))) (q (q (q (q (w 0x7243f684c90eee 0x39e23d6c5d50b9e 0x1bc033876504f6 0x441b8427b8eee) (w 0x1ef412a401186f6 0x198c225863686f7 0x185c33189be8eef 0x45414747b78e6a)) (q (w 0x1efe0df8d628f7b 0x41e036810702b5 0x2bc40ba80551be9 0x4ec67685a703a6) (w 0x1f1e003893a8f83 0x251a3f3c55d0da9 0x1741ec47c78f8e 0x1fee08489b480bb))) (q (q (w 0x203e391821f12ed 0x344a408c3a51aed 0x148c5654817837a 0x208e09d862c8a47) (w 0x106a416c5a91311 0x1a32419c313071a 0x2b244e7468d995e 0x37f45f34843944e)) (q (w 0x21ee528876510bf 0x31a445c1b70811 0x1c241bb40c7839e 0x22462eb86ea86ef) (w 0x16042b5856d04f1 0x16a469d48cf8b0a 0x4d456748d7827e 0x10cc2ae496f8b4e)))) (q (q (q (w 0x26d4276893092e3 0x16c24bbc4370b0a 0x18224c4c485029e 0x57c0db85850b9a) (w 0x3744a18079086e 0x40c4c48ccf118a 0xfc4a346098c32 0x5645f1815e9313)) (q (w 0x143c49883dc9323 0x1a434888c314ee 0x30e421d87d511aa 0x2c46088cd0a6a) (w 0x1864081817887bb 0xf4404f88630016 0x8744bb41799176 0x1b4c5ce8ab90e0e))) (q (q (w 0x218c5e4852902f2 0x23041e888cd013e 0x22ec65c88b90016 0x189c39a827482f3) (w 0x85c10f824f1196 0x61444d8d4284eb 0x143c3f689310fc2 0x2244129861d1bbe)) (q (w 0x22f446686910d26 0x1a421d8bab0b0e 0x14d4247845504ea 0x1c9c0bc88c716b2) (w 0x32e445c88c1086e 0x1864005867d07a2 0x1e9a0c2c24b0d96 0x231c0c28a35093e)))))) (q (q (q (q (q (w 0x161c45e88cd02f2 0x2c460843707a2 0x61648a83d082f3 0x61446587f31819) (w 0xf74027838f118e 0x2304125817907ea 0x32e445c83d10016 0x10c452c404f9186)) (q (w 0x1cb4549836082f3 0x9d61878302830b 0x320a02ec70900b9 0x11cc3fa88890aa2) (w 0x166c5e0857703c6 0x1cdc2d141e38b3a 0x62437e8cbe8607 0x1be0af89b500de))) (q (q (w 0x23020c4ca37050d 0x2c042d1430f8016 0x10ee29385fc87bb 0x36605e891d01b1) (w 0x78a239ca670bfd 0x1ba46fe41e38ce6 0xac415a86488a4f 0x227405288c28c3b)) (q (w 0xd8c63d8646814b 0x191e38085670dfa 0x2e42324c3d70ebd 0x3a23d3cbaf07a6) (w 0x2f43d383b301ce 0x231c05288bb07a2 0x70c50c40a59186 0x377c3ea86af0d1e)))) (q (q (q (w 0x2c38d88c10a6a 0x1cc4176804f1192 0x1fce01684428f4f 0x22ec46387a711a1) (w 0x29644e80a507a2 0x1e9e380856d1b95 0x292444c0271445 0x230a052c3d1168e)) (q (w 0x23143e688c7198e 0x19bc53847cd959a 0x231405280bd01d2 0x2ca2074c8c7159a) (w 0x25a4289843705d2 0x292429a87ad07fe 0x1e4c40e80e911a2 0x230c00588c104f6))) (q (q (w 0x22f446688bb0392 0x218c3e688c71172 0x31ca3d6c4991972 0x1f3653b89b508aa) (w 0x2f042cd851f0e7d 0x224656688c50e62 0x147c05781ff0b45 0x2b344628d390e62)) (q (w 0xab458940af8f5a 0x16a402c8da483ff 0x2b3446288910e7e 0x13fc06c40598f5a) (w 0x2bc0ff8cbb00b2 0x34c54f8acd118a 0x1eb40528097062a 0x92c07489d680b3))))) (q (q (q (q (w 0x2be3d688c3014a 0x34c02c803902d9 0xc543d68097015e 0xe63d681cf014a) (w 0x78a02cc0e91185 0x231439880a50b52 0x11ca069c7ad159a 0x231c46185d70072)) (q (w 0x175c52780d31182 0x323a01cc8c71186 0xe469c80930406 0x46418982690502) (w 0x32e405780591176 0x1eb456688c5014a 0x17fc29a830e8073 0x231c2eb803911a2))) (q (q (w 0x1e6446340399186 0xe40db84ab0072 0xaa201cc0a50f5a 0x230c00388c50b4e) (w 0xe402cc1d30072 0x2be72783d0814b 0x11546df40d38d72 0x46c0928c7f118a)) (q (w 0x260c1af835d0dfe 0x22e410f87271712 0x2ecc1af40d99972 0x191409286ff118a) (w 0x1c9c06c86af0b5e 0x32e445c821f10c6 0x29444e80d31196 0x3660dd806e81a7)))) (q (q (q (w 0x2304461810314b6 0x22f429e800b0c32 0x218c45d86cb0bda 0xe4069824b014a) (w 0x23145a383d10e62 0x138a052c8c3000e 0x3a646780d38242 0x2f7208cc4d51ae5)) (q (w 0x6ec0f1c403077e 0x32e445c88bd119a 0x80c02c88628407 0x2ebc1e984991176) (w 0xe202cc03907a2 0x1bdc56242038552 0x22ec0dd84030182 0x4745d78b4707a6))) (q (q (w 0x80c2d388630242 0x22f4466800b1182 0x2944688cb91172 0x80e01c83d100b2) (w 0x13c431870700dd 0x262c4648a5b0b4e 0x12f41b587090e36 0x234445e80af0a3a)) (q (w 0x230410181b70e62 0xf4402c811b1186 0x2e00580a50072 0x1c1c2c085cd00e1) (w 0x166c6df85a70ace 0x16408d88c30016 0x23ca005c03907a2 0x7044288cc7157e))))))) (q (q (q (q (q (q (w 0xe244a185d70bf6 0x17ec47981bd10e2 0xe64a185d7198e 0x32427a80b90ac5) (w 0x13e056808301a2 0x35434d82151581 0xe2438e83cb094a 0x36ec391898880b3)) (q (w 0x1c610c837a80df 0x2965748a611855 0x1f3a057c69b0ff9 0x2ba405cc1a31992) (w 0x1f7c27087c28407 0x1abc16a8cad0db2 0x24244a487510832 0x8543828aea842b))) (q (q (w 0x1bf42b583e90e9e 0x251c08185850b02 0x1b1c25b85cd0fba 0x12146dd85051b8a) (w 0x279a10accb9126a 0x18f408c833d0e0a 0x390c4a342198bba 0x2c18f81090432)) (q (w 0x85461585dd134a 0x253405c85ab10e2 0x85649a8cb911ba 0x8542ef854f0c15) (w 0x6ec59642159286 0x1d4414e86ec8433 0x177c61586bf0a96 0x247434c80e70bba)))) (q (q (q (w 0x16602c800a853b 0xaa625d82f70a81 0xe0c20d8c4715d9 0xbde328800a855b) (w 0x248c187c10f1269 0xc5665c88dd0766 0x1041e98e1b128d 0x1a6c05789d50832)) (q (w 0xc5465c88dd0e36 0x25141878dec8083 0x237418f88ab0082 0x25fc4a340419972) (w 0x156c33386cc815f 0xdee373800a861f 0x30aa1c1c6091269 0x2a1e8c5dd0bbe))) (q (q (w 0xc5618a84738796 0x194400584fb1245 0x32ca24cc3b3029e 0x1ed440844a5823a) (w 0x2bbc36d43a5874a 0x22467144ab891e 0x12ec09880ec8977 0x12f60828b628263)) (q (w 0x2532271c0071281 0x3b227dc4e3168e 0x16a455084710122 0xd8c15b863a8123) (w 0x13fe18f8727130e 0x3b228ec7311781 0x147e6658db511ae 0x9c27081211c65))))) (q (q (q (q (w 0x17fc0af856d0ad6 0x1d5c68c8a8502b2 0x14f60de85d70206 0x2cb22b1c5090bfd) (w 0x2d841a3460998c6 0xf2e1e58743134a 0x18ee18e83b30679 0x5160a6814501d9)) (q (w 0x251a0a6c79b197d 0x186a328c7250e46 0x2fc4428461b861a 0x294a34dc9351156) (w 0x2a0400546bf8212 0x83610687bc8d8f 0x1102366cc6b1285 0x1b6660d819509d2))) (q (q (w 0x1e122c9c3b50b25 0x113400a45978b2e 0xb6452f8582889b 0xb664708a5f0ece) (w 0x23dc4788ccf11dd 0x37606e800a8dcf 0x12ca373c6e710cd 0x12c62588c87160a)) (q (w 0x11a4094802b0ec1 0x245c19d833d032e 0xd4c05d8a3306c6 0x135a094c72d063e) (w 0xc7c1b0835f0096 0x1cfe09f80ec89af 0xc123b3c3d713ed 0x28e442a8ded043a)))) (q (q (q (w 0x2ec18f83b50776 0x1f3a182c2ed06a6 0x5400c801b084e 0x1cfc48844278bbe) (w 0x1c42a98c2e8e7f 0x7cc18f83530176 0x1cfc09a89108f0b 0x1e665af800a8e7f)) (q (w 0x22fa3c2c72d0f09 0x27c2260c9f50982 0xac4200446f88de 0x229c21b88a88563) (w 0x1ef64e68c8a8f5b 0x12c6028805b0961 0x344065829f014d 0x1b3e00c86ce853f))) (q (q (w 0x1b3a1c1c3831289 0x1b0c3a546cf8036 0x20466de885c8ffb 0x1b3a42ac43502b9) (w 0x34fc696454f8a9e 0x21765ec8e4f0a2e 0x1761ec85c300b9 0x19221ecc21f1a19)) (q (w 0x1cc408c464987aa 0x1d1c0d3874490c7 0x133e267891e834f 0x22463b0879b0635) (w 0x170e39885c312e9 0x22a40038b471155 0x1e063c0885a913b 0x2e2a01ec03d0015)))))) (q (q (q (q (q (w 0x291c68c85d717a6 0x399242dc8611166 0x270c00548b988da 0x1bf43078a7c9177) (w 0x1a8a307c1090dfe 0x155450746a38cce 0x22fe05e818d117b 0x1d32460c89d1141)) (q (w 0x10ea461c6c11afa 0x73c51d443b8bca 0x124626a8490918b 0xcf2197c32f0015) (w 0x10241598aa9111e 0x2ab44d2488f8806 0x180a463c4b715e6 0x2e0c42748c98236))) (q (q (w 0x233672187c69197 0x2aa21c4c3890015 0x2a52468c1bb0202 0x80400549118a2e) (w 0xd261a4800a8403 0x2a1a6c34d0015 0xf0c005434b8696 0xf261e4800a8787)) (q (w 0x2a1a7c34f0015 0x44c0054347868e 0x45608a800a8227 0x2a38ec71d0015) (w 0xe1c005471f8e3e 0xe2e1c5800a870f 0x2a103c2070015 0xdfc005437d86fa)))) (q (q (q (w 0xcae195800a86ff 0x2a196c32d0015 0x82400543c7878e 0x83e107800a8413) (w 0xe5a108c2110015 0xcdc1c94397866e 0xe4619b83908727 0x2a1c7c337071d)) (q (w 0xf3c0054345868a 0x245e532800a879f 0x2a3c8c7910015 0x2d0c005491f9606) (w 0x262657b800a92eb 0x2a3f1c7e30015 0x202400548019002 0x26e6587800a9013))) (q (q (w 0x2a4dfcb110015 0x2ce4005435186a2 0x25ae4b5800a9383 0x2a379c6f30015) (w 0x268c00549c3944a 0x27165d3800a9347 0x2a4d2c9a50015 0x1b8c00549cd9726)) (q (w 0x2756665800a8dc7 0x2a4ebcac30015 0x243c00549e79a56 0x18be317800a921f) (w 0x2a4f8cb8d0015 0x9dc00549f5986e 0x1316262800a84ef 0x2a502cdb50015))))) (q (q (q (q (w 0x399c0054147828e 0x288e6f9800a9433 0x2a48cc9190015 0x1e1c00548fd91fa) (w 0xca6194800a8f0f 0x2a4efc33713bd 0x221400541cd839a 0x1c1e19b8706910b)) (q (w 0x2a05bc0b70015 0xcdc05f426384c6 0x37e06f800a817f 0x2a06ac0d50015) (w 0xf7c00540818102 0x1f263e4800a87bf 0x2a15dc2bb0015 0x164400543a38746))) (q (q (w 0x221e443800a8b23 0x2a512ca2d0015 0xcdc4ae478f8f1e 0x28b6517800a92bb) (w 0x2a1d3c3a70015 0xcdc57940c38186 0xa3e147800a945f 0x2a1f0c3e10015)) (q (w 0x904005413d827a 0x3ae075800a8483 0x1aaa11ec23d0015 0xaac00546ab866e) (w 0x11d623a800a8557 0x2a01fc03f0015 0xddc00540118022 0xe601c800a86ef)))) (q (q (q (w 0x2a037c06f0015 0x33dc005451f8a3e 0x836106800a946f 0xb621e5c3cb0015) (w 0x1a2c00542d9866e 0x1306260800a866f 0x319a005c6bb0015 0x124221fc43f1422)) (q (w 0xe241a8468b8b4e 0x2e235dc0f1021e 0x40c07440b98bbe 0x874691851a81d3) (w 0x20343d388ab07a6 0x13243c5870110e2 0x16142c084330ad6 0x249c0748909119e))) (q (q (w 0x17341e885050172 0x36ec49a894917ea 0x3a443886bb1972 0x24d44a480b9124e) (w 0x14142e68cb917ea 0x10c51b40b987a2 0x26b41c488cf06a2 0x369a074c9490d76)) (q (w 0xb3442843518242 0x5640ad81b900c6 0x554166869a8a37 0x2a9c0c1415580c6) (w 0x214427980b30362 0x46c0aa815f0372 0x55649a81030a36 0x33c152832f069d)))))))) (q (q (q (q (q (q (q (w 0x6c420782710306 0x1a6a067c4f30166 0x1dda0c1c8510372 0x251410881b18c2e) (w 0x87c60e829f128e 0x56c1b1810700c6 0x60c05980cf0236 0x4f4380835102aa)) (q (w 0x11142d881030b02 0x1c7423988ab01d2 0x2fd44a485ed01aa 0x173465c8dbb126a) (w 0xf4428285df0bba 0x852059c0b90c02 0x2e61e885ed16a6 0x25340fe82db0af5))) (q (q (w 0x276c073879b0446 0x10dc21989450f8a 0xbc4848949119e 0x33e2c0856b0b0a) (w 0xee406780b9124d 0x294c3fb82930766 0xf4428280b3021e 0x32e449a8bf50b9a)) (q (w 0x2e613884188167 0xc5402083cd0626 0x32e46dd85ed042a 0x10605989a50166) (w 0x188c37e810f1369 0x249c49a875d086e 0x1d1c3478041134a 0x1060598ec30166)))) (q (q (q (w 0x104067c3b30fed 0x2fd449a80b3134a 0x5b2020c1d91972 0x8b2059c41b0b8a) (w 0x39445c240e980ea 0x1c4c0978c86820f 0x11dc55786c31402 0x4a423482b0825f)) (q (w 0x2ebc2d2885c827b 0x60e196871882ab 0x218a10ac5450a9d 0x183468582150b92) (w 0x11c407780908447 0x19ac1b688688123 0x1c4c2cd8d210d86 0xa9623887350b32))) (q (q (w 0xac663b857b0ec1 0x1fd2166c4fb11fd 0x338218ac5dd0bbe 0x31fa1a8c5a50ab6) (w 0x11741b6c35f0dfe 0x103e10f8725124a 0x24ea20dc3d31035 0x390c49d4477918e)) (q (w 0x146e0ca893889e7 0xf7c3f480f10f95 0x38c11443df870e 0x137401e80ed01c2) (w 0xe1c19584c513ea 0x21ba070c4730e3a 0x38446d83df0f72 0x5c2070c7c9126a))))) (q (q (q (q (w 0x129c2cc40e3921e 0xfc06e41718936 0x16940a5859a8453 0x1e1a1efc8ef08e2) (w 0x1b9c33e812f1052 0xf7c242814f0c7a 0x1aa4318449b8496 0x11365e5844d1352)) (q (w 0x1c2c53e8179151d 0x23c41ef8c6f063a 0x92c0a7803f072e 0x10b20bcc49b0c2e) (w 0x1c2438b8577089a 0x5e422a8dbf1b4a 0xe5c30b814b0506 0x92c0a7849b007e))) (q (q (w 0x52c62a8dbe82f3 0x53c24d803f072e 0x194c4d8444d8496 0xfc1cb814b089a) (w 0x1136125814f0936 0x4be226812f02f1 0x10ac1028b0d0a7d 0x185c38583330cb2)) (q (w 0xe6e294839a82f3 0x5e60bc82e51da9 0x15b42b58da30735 0x23dc56d87cd19a2) (w 0x25b422a847b02f2 0x121439a88fb11d6 0x5e647880b70212 0x159c2d1864f1c9d)))) (q (q (q (w 0x4240bc866515b6 0x4bc4508a9d016e 0xd4c1ef84850296 0x2de47f88f10e6a) (w 0x308453b8da319d1 0x23bc47d88f715b6 0x24c413c8c26825f 0x15ac2b685290a5e)) (q (w 0x10e4448826282f3 0x15b40bc848f0862 0x47409b41798c32 0xc6c3ca879f0eaa) (w 0x10c421c8263063e 0x23ac45081790b06 0x1c9c069863d11f6 0x174c13c41798c32))) (q (q (w 0x124c294811d119e 0x5e403c839502b6 0x23bc47d80d3025e 0x115423888ff0206) (w 0xd32097c8f111a6 0x1e0a0bcc7050e22 0x1c042b683630c86 0x87c395836c84c7)) (q (w 0xf4c0f4898484f3 0x13c46bf42e584f2 0x28fc4a1436d952a 0x3ab447943958082) (w 0x370c2468441072a 0x23b431384e90e02 0xdc19187650fb6 0x11c19089091cae)))))) (q (q (q (q (q (w 0x1bfc1a08e4d1292 0x28e40f989cf1bda 0x1d9440e86951156 0x96c51c8889008e) (w 0xd0472683231212 0x37b437f862709d2 0xde45588ed03e6 0x2532023c3131031)) (q (w 0x11fc48f434185de 0xc061808414872b 0x76c2ff853710a1 0x192417e439b836e) (w 0xf7e29d894c85fb 0x2cea220c8fd08fd 0xc7419588dd0e56 0x7ac1a6444d9156))) (q (q (w 0xbac064885088ff 0xaf4519449385aa 0x1b6c15cc7270572 0x46c059449b85b6) (w 0x248c10f80f11522 0x105c1d987ef128e 0x1fa445583e90e4e 0x2ce1f4841708e6)) (q (w 0xe9a253c32f0695 0x26b21d3c9f11a06 0xcc4a144c58066 0x6d2262c4c5132e) (w 0x21440e784dd815a 0x1c7c073894d098a 0x45450b84850766 0x13161e98a370112)))) (q (q (q (w 0x6dc0e189ad0975 0x121451b84c5080e 0x17fc07383de8977 0x5b44d681b70bae) (w 0x31c044885102e6 0x8441978a17106a 0x1c7c25d83470696 0xf7e24283b3126a)) (q (w 0x5b425dc211142d 0x3440568a37068e 0x21442af81cf0132 0xb5417682eb129a) (w 0x21421efc3b307be 0xcbc41a80c715b2 0xd1c1a581eb0422 0xf7c49383b30e3e))) (q (q (w 0x33cc1e88744898b 0x2144297cce50b5a 0xecc0f5825b00ee 0x251a29fca37124e) (w 0x1dc1a08e191096 0x245c46e852f10a2 0x249c1d9871f0a7e 0xd062628a3707be)) (q (w 0x339429fcd9f0b59 0x2534428808d015a 0xd0416a82ed05d6 0xf7c2628a370226) (w 0x20745d288ce8683 0xbc43da86dd0d62 0x2144657853904ba 0x25341db83bf0a5e))))) (q (q (q (q (w 0x19943378043128e 0x28dc46e8927063a 0x26e41a4823b01e2 0x8244f380df074e) (w 0x25241d983411156 0xd0649a871f0c32 0xbc4137866f1299 0x137442843a785aa)) (q (w 0x10040db81bf07a6 0x28646b943df8812 0x13c2ab854d02ca 0x19bc0e780d10192) (w 0x9bc42880570ce2 0xf7c16a83a704ca 0x45451b8a1705a2 0x27c468182090682))) (q (q (w 0x85c691827682cb 0xb541d3826510a2 0x23744f88d0300de 0x5941a6831d0c5e) (w 0x99213bc2090e3e 0x2142168c64d0bd2 0x1bc08d82d11a66 0x23744f88d030682)) (q (w 0xd34196831d0c5e 0x9dc104871f02ca 0xb44445816c85a3 0x340c1a0816504ee) (w 0x4c50b416593e2 0xf4c1e7852284ef 0x85c2268947065a 0xd84037831d06c6)))) (q (q (q (w 0x20d422689470362 0x26fc0bc83470236 0x9dc51b834d063a 0x1c7c037816511ba) (w 0x9dc51b834d065e 0x1be44a6406f8e3e 0x110425d806e82f3 0x5b40568a3680df)) (q (w 0x73c2af809901a2 0x95c197847e84ef 0xb460b68063011a 0x2b467280830a7d) (w 0x251c10f82d1146e 0x73c55582771332 0xbac4a683d310a2 0x10245b6840305aa))) (q (q (w 0x59445583410e3e 0xb1c0da427780de 0x2b423e8061048a 0x29c1078638848b) (w 0x34427784f503fe 0x1002053c71f0192 0x185c05382d504be 0x250c2d58cf3048a)) (q (w 0x2b467280830386 0x1bc0b283410026 0xbb40bc40a7836e 0x85c10f825b128e) (w 0xcbc1a682d103d6 0x1c7c0b68063011a 0x1bc0db81651156 0x2340538a36811b))))))) (q (q (q (q (q (q (w 0x2142046c27706a6 0x23613b808d037e 0x902053c2eb1a65 0x214438f8083146e) (w 0x1bc04688dd014e 0x20e1a081651156 0x5e6265854d053d 0x15844a6825f1c61)) (q (w 0x7ac53486388483 0x7fc200825507a6 0x34406582d50076 0x11f403082170482) (w 0xee0ba85ab02f2 0x10240d080a10925 0xec4a181c30bae 0x5b40788a37015a))) (q (q (w 0x24d447e871f0106 0x237401f80a710a2 0x594455806f011a 0x3674201403b8682) (w 0x2374195803b036e 0xee1a0806f011a 0xfe01d80b311e5 0xcac1f0844113d1)) (q (w 0xfa030c03b11e6 0x23cc03088dd03a2 0x134172403b8076 0x248c62e80d70f06) (w 0x2a440a789090766 0x86c4a38727043e 0xfa441988ab00b2 0x26844a280e703a2)))) (q (q (q (w 0x20cc455821b128e 0xfe0e8805907d2 0x23743998c4b0559 0x7441f48833007e) (w 0x1fea01fc94d11e6 0xf0473b40619262 0xc7c19e81590772 0x6dc08284ad036e)) (q (w 0x237443889091292 0x1bc24c841880df 0x1f2443888dd07d2 0x2e7c112894d0626) (w 0x1abc479803f11ba 0x253435c89470d82 0x39c24c887080df 0x20e4a288dd129a))) (q (q (w 0x23cc01f86c100de 0x1be4798e75129a 0x1b044a38c0d0105 0x22ac73a86af0d72) (w 0x253447988dd00de 0x94401b406f807e 0x251459284ad02be 0x1f7420c81b70cf2)) (q (w 0x1ae44a38651028e 0x22ac39983e50d5e 0x1ccc1f2874d10e2 0x2144039822c806f) (w 0xdc56b8317028e 0x21c4455873307ca 0xa04360873c806f 0x23cc01f894d006e))))) (q (q (q (q (w 0x2254023403780de 0x1bc1f28733006e 0x2aa01bc94d11e6 0x3cc43d403f85b6) (w 0x39fc1bc885e808f 0x1be4ff8b75023e 0x27fc03780471b51 0x307a037cb750246)) (q (w 0x162a039c9910246 0x179435884631576 0x2362da86ce8107 0x31e2050c31d13d1) (w 0x85430240a78a6e 0xcec14b86d68157 0xdaa065c3bb05d2 0x48e1d5871b0e62))) (q (q (w 0x1f5a0a3c5290da9 0x42426b41658b4e 0x10cc296848e82f3 0x7fe14684028343) (w 0x29e210dc10f143d 0x8960878d490e02 0x25a2116c7390a21 0x158a120c5091d36)) (q (w 0x916454885b0bae 0x2182128c2110859 0x6dc0dd89d90b4e 0x22ac5d783d30806) (w 0x17740c688a9000e 0x164212fc1230bbe 0x22a400388ab0e62 0x2274450825f077a)))) (q (q (q (w 0x1c5c0b1803c84bf 0x170c69689d9104a 0x169c6b58e4f12de 0x15ac2198cfa82c7) (w 0x16042c2802f03fa 0x261a13bc1090d7e 0x1f8a025ca330096 0x22dc07386991186)) (q (w 0x70c2ff85250a6a 0x97c45681230b9a 0x1c4558731114e 0x97e44e88a11152) (w 0x43c146c3bd143d 0x97c44e88a11152 0x396212fc1230b9a 0x50c2b680490222))) (q (q (w 0x1fc0d0858516b2 0x2e2a03fc5350866 0x3aaa0a1c58509c2 0x3ac31c810f03d6) (w 0x178441284fd09ee 0x147464c8de90e26 0x22a42d481410fae 0x48c38d83ab04be)) (q (w 0x22a4523828c81d7 0x22dc5708b8a851b 0x2184523828d145a 0x22cc542850901d6) (w 0x48c454825f0b9a 0x20b2075c1c30bda 0x14ec2de884101e2 0x352c51688b70d02)))))) (q (q (q (q (q (w 0x142444f853d10c2 0xeac54285ff01d6 0x173445188b30386 0x2304454825f0246) (w 0x17742d0818c81d7 0x22846d4811b0bbe 0x21840918a47113a 0x22b454488ab1152)) (q (w 0x3ba146c25f01d6 0x168409a88250896 0x177418a818d0a8a 0x271c2d281230bbe) (w 0x22ac07588ad051a 0xd3a075c25f1512 0x19dc64640ef81e2 0x11b426580eb054a))) (q (q (w 0xffc053807a8247 0x239c3ac87ed0ed6 0xff436d418d81fa 0x25dc5b3850f1946) (w 0x63212fc535091e 0x1a445d5825f0212 0x63629a848f0092 0xda2088c111087d)) (q (w 0x11ac668425f8532 0x1f7c65f8001004a 0x15ac26487c30f3a 0x3342000c6fd1b36) (w 0x22fa146c4970a0e 0x2a2445585a50346 0x22840d289c2853f 0x1eb454488ab113a)))) (q (q (q (w 0xa7c45480eb115e 0x36608180d8853f 0x228c45387ad03c9 0x22a42eb80eb115e) (w 0x1c8c06641e58386 0x166c22a84711162 0x331c12285a90276 0x2a2445580eb115e)) (q (w 0x22b40f281c31152 0x33646086cb053e 0x10c422a86fb1469 0x19dc39184b51caa) (w 0x3ac45788a91162 0x2640668525116e 0x208c54488ab0b52 0x14ac453884110b6))) (q (q (w 0x70c2ff85350a76 0x2a2445588a90bae 0x48a04cc0cd116e 0x33454488ab0a32) (w 0x85421386048247 0x22dc72781a30246 0x22ac04c88ad0b4a 0x2aa091c0cd1512)) (q (w 0x109a055c5a50346 0xb3c1b587e302c6 0x1cc47278baf0346 0x21842d3871d116e) (w 0x3343d681a501b2 0x3ac4578123114e 0x26445688a31152 0x109a04cca891156))))) (q (q (q (q (w 0x26446040cd8bba 0x233c28286ce8133 0x3ae2e685df0bba 0x1b3a091c5df13f9) (w 0x393c0aa85df0d86 0x68c1a881638156 0x1c02041e58b4a 0xa7e1d98b5c848b)) (q (w 0x2a4449182b70add 0xab63938101130e 0x87c2d786af06c9 0x24f415680e10132) (w 0x1041228477024a 0x80a070c14f03ca 0x91443785ab03be 0x2f45078cb683cb))) (q (q (w 0x16940d181630ab6 0x38607081e5013e 0x2620b1c38d0131 0x13cc22e880d05ca) (w 0x27c1228041124a 0x1c1c4bb41e581c2 0x10dc61981110096 0x2ebc43b887507a6)) (q (w 0x1c9c28284b70eda 0x21bc43c80e110da 0x1fda101c1e5088a 0xab621b870719d6) (w 0x80c5a38c150081 0xade39a87fc8407 0x182101c20309e5 0x7e419c8bf718a6)))) (q (q (q (w 0x912030c4370c1e 0x80e10182c7968e 0x38410182c71249 0x248c0808bb88407) (w 0x177c34f87470766 0xc5e002890085a3 0xcee4978c6912b5 0x6421b80e7104d)) (q (w 0x16143ff80150036 0x2e21a0c5cd0bba 0xf343a3860b0dca 0x4241d981d90682) (w 0x2e610180e112e6 0x2474156c2ad10e9 0x2e44368cb70bba 0xb4418b820301c2))) (q (q (w 0x26546f840b98406 0x9e43c286af07a6 0x203422e8099130a 0x2ab4279893d124a) (w 0x2e404f82450082 0x2e6365820301c2 0x32402a808f09b1 0x26040d581ad0b46)) (q (w 0x6041858575111a 0x1a94156405582fe 0x33c43685df0e8e 0xab2047c0e110de) (w 0x17743a381a70d4e 0x21bc067808f0d9e 0x38405c820310da 0x32613e8268811f))))))))) (q (q (q (q (q (q (q (q (w 0x10742b280550725 0xa8438281d90c16 0x1d1c0d387450d4e 0xd4c36785dd1b0e) (w 0x25cc1d980b90406 0x32202ac0e1011e 0xc5a02ac0550bbe 0x80c02a8aad0192)) (q (w 0x13ca047c24500ab 0x23c49a8925182a 0x1560708055088a 0x2643448ec30eb9) (w 0x2ab449e84f3101a 0x80c02a809f048a 0x2644648d0e811f 0x1f740ef831f101a))) (q (q (w 0x91449a808f09e6 0x2b1a02ac055013e 0x1f244a0408f88ba 0x7844278435011e) (w 0x13cc5bf809901aa 0x7944378055126a 0x1565a380e1124a 0x132c01880b5050d)) (q (w 0x2ec15887b28063 0x7bc375408f86a6 0x1561638054813f 0xd1c197820708ad) (w 0xe2c38e890f0696 0x2ab45da40b5800e 0x1c05a800519e6 0x1e645ef89888173)))) (q (q (q (w 0x33cc06640c9886e 0x2d405c89411346 0x11141c580c9126a 0x2d602a8c110eba) (w 0x24d405cc43701b1 0xd4c02a8c110176 0x17742ac8d688193 0x49422f884f0e8a)) (q (w 0x1d742d880c9000e 0x15405a814f1822 0x2d638e824b090a 0x75c2ac883f1281) (w 0x21540028c2500c6 0x1f8c546861f02ba 0x24f422281bb024a 0x1541a980bb11e2))) (q (q (w 0x32605a8007090a 0x3094067c11d0ded 0xf4c68d894d179a 0x6ec1578a8d0806) (w 0x252447988710fc6 0x1541a980bb0192 0x2462064c0b50766 0x1d4450b86750596)) (q (w 0xf4c301893f1a36 0x133c36740d583a6 0x15342ab894d019a 0x25c05888991b3e) (w 0x10040df82d510a2 0x23cc0e980d50806 0x1f8c1d9871d090a 0x35605a80550192))))) (q (q (q (q (w 0x156427180cd099d 0x2c444c8d9f0a9a 0x1c7442780970c9a 0x2c600387e3078e) (w 0x138a06cc1b7037e 0x74c05882f11056 0x3641d984090fc6 0x23c405a80c901aa)) (q (w 0x2c602a80d5000e 0x3a045368cbd00c1 0xc7c3098643086e 0x2d66a58c1080c3) (w 0xf5c5fe40c980aa 0x35c09b89870f42 0x26393831f0012 0x32605880c91269))) (q (q (w 0x3d43e383d509fd 0x53c4ae81251c0a 0x1c49e83530176 0xd6c2b88b0681ab) (w 0x35e1a980bb0d1a 0x6fc17a86d10cbd 0x100c20081270f76 0x11744b180d7030a)) (q (w 0x35e1a980bb195e 0x12c11587610279 0x35c3e380090836 0x289c09481f901aa) (w 0x65c1a980bb1246 0x154608831f0e4e 0x3241de8007127a 0x154058875d1822)))) (q (q (q (w 0x2ab43a240098496 0x2c61d9804b896e 0x106c4a080c99c62 0x35638e8099000e) (w 0x327437685011775 0xb54175884f0ac2 0xecc2018401036e 0x304404c89a30186)) (q (w 0xc206bc00700aa 0x213c0ee82751742 0x35c55687bf0a96 0x304451280d50016) (w 0x2d343e3841b00aa 0x1c00480990eba 0x1c25b8aac8017 0x1540648c108063))) (q (q (w 0x1d745a687c70836 0x1c7400380090132 0x15840b5883e8193 0x1efc42781dd073e) (w 0xc406484e30186 0x106c02a8c110016 0x2643ae8b4d0f8e 0x24f43c280070012)) (q (w 0x243ae8099000e 0x31044a5808e8017 0x1c407e8305076a 0x2c7419c81111206) (w 0xc7c6eb867f032e 0xc621b89490132 0x94c212804d19a1 0x1bac52682b10ec2)))))) (q (q (q (q (q (w 0x63c1db8199177a 0x1c9c1a980bb077e 0x150a026c10d01f6 0x1a424b828d17de) (w 0x1a621b87f90ec2 0x6441928bf90dd5 0x1a45de8c0708d2 0xd4c05d82e105d6)) (q (w 0x1a608680fb0e4e 0x7341e98d3d07a1 0x17b44a680690802 0x252402687270062) (w 0x2404c8c110eba 0x27c047403180aa 0x38c40c883d707aa 0x1340188b6d05da))) (q (q (w 0x15460880fb021a 0x2524004875d0132 0xf5c1ea808e8063 0xa32047c9eb00d3) (w 0x23c1768c4904a6 0x3a346cd862303de 0x161437e856d0ad6 0x24d421b8031136a)) (q (w 0xd4c05d800b1292 0x2404c8c110eba 0xe0c438400b80aa 0xc6004800b0132) (w 0x49403c81bb02b9 0x30440058031088a 0x2602a80090132 0x1fc2005c0b10801)))) (q (q (q (w 0x1abc33087c708ba 0x213c2b086ed0de2 0xbb417584e3132a 0x1cb4004861905aa) (w 0xc602a800711e2 0x1f1c047c45d05c9 0x12c3e3409f8836 0x27c200840f0766)) (q (w 0x2438d84850062 0xc602a800711e2 0x23c438d841b0015 0x1ec2005c055000e) (w 0x39c04fc7430d4e 0x100432a83b30236 0x2400587c70e36 0x2c602a800711e2))) (q (q (w 0x3261e981e90b95 0x2c3e3845d0162 0x2ab435e400b8012 0x1c38d8005096e) (w 0x2ec18f89d08163 0x2b448740d586a6 0x2046af855901a2 0xe2c4a082f1109e)) (q (w 0x111400280d50746 0x17cc32a89930236 0x186405887c708ba 0xfec48d83fd05aa) (w 0xc404c81b70016 0x15400388f10012 0x39c0e9809e800b 0x264c1d9811b088a))))) (q (q (q (q (w 0x117406484030caa 0x23c400280b10f8e 0x1c004871b00aa 0x2e0e7804e800b) (w 0xc62cc81670b45 0x13e3a18b810e89 0x1d52040c0df0131 0x236a04fc11d0242)) (q (w 0x1abc6ef40b18bae 0x34629d82728193 0x356427800710a1 0x35e26584d50bc1) (w 0x191206cc5391015 0x1abc46e87c718ee 0x1da43a88beb1036 0x15b40f88dd70772))) (q (q (w 0x294c50f86f50dfa 0x25242eb87570bf2 0x24d44a1824b1212 0x37e49a810f0082) (w 0x251449a84370349 0x30a070c927053a 0x384195837f1642 0x237439984b907a2)) (q (w 0xafc14e89270012 0x14ec5eb89348187 0x6dc50481db10a2 0x2372070c8f3006e) (w 0x23cc1c480b3081a 0x49e1fa80e181c2 0xf2a094c473068d 0x1cc409bc71d0dc6)))) (q (q (q (w 0x26209ec1150712 0x844094416784de 0x49c08a8389027a 0x281402c80ec8253) (w 0x4f62d3838903be 0xcbc38e84730695 0x4f41c4886b0226 0x1d0a094c1270252)) (q (w 0x1c7423989a509fa 0x5ae1ca88de827b 0x1646dc82c31595 0x5fe1e483c305ee) (w 0xd1c20981eb0e75 0x21c029809902fe 0x14e1c4816d00c6 0x281a0c2c389082d))) (q (q (w 0xd1411f817f010e 0x11ec029818505ee 0x14e09f838911ae 0xc2c196871d0691) (w 0x95403b81eb10a6 0xb541c4821f1c32 0x1a442e9889a80ef 0x2c5c19b86db0d26)) (q (w 0xdec429894f0a72 0x272c18889570732 0xb5403b80990626 0x14c4a884730826) (w 0x53c00689c111be 0xe2446b8929027e 0xe243d24053926e 0x95c2ed842280ef))))))) (q (q (q (q (q (q (w 0x7ac46789b50b06 0x1c741a5834901e2 0x36c18e870112a6 0x9e422c835d06be) (w 0x10c03b8099043e 0xf4c1c488d71252 0xb5420e40778e4e 0xe240b6806304b6)) (q (w 0x83c13840db827e 0x36c0788ad1129e 0xe2446b892903d6 0xd2438b85a281b7) (w 0x11ec39a813f0e3e 0x24c4127828c82ff 0x1c040fa85db06be 0x10dc4da8ad10f32))) (q (q (w 0xa3c078817f129e 0xf4c4a9804301b6 0x24a403b89510e4e 0x24dc029838911ae) (w 0x1dc3d2809880ef 0x82404c40778712 0x5aa0bfc94f01b7 0x4a40e8801300ee)) (q (w 0xf241384077824e 0x49c0e8805300ee 0x37340ba40538252 0x4fc02981df0b4e) (w 0x14e09383890252 0x1de089832f0699 0x111a094c3c90419 0x29fc408413f8b52)))) (q (q (q (w 0x4a40b4873e82d7 0x1db413881371392 0x35c3678119175e 0x1cc437189a5027a) (w 0x49c1c4871d08e6 0x17fa029c0530bda 0x175c492411982d6 0x4a608984a6824f)) (q (w 0x10120b5c9e10b3d 0x5cc01a809506ee 0x17ea01ac1150026 0x1620bac793133e) (w 0x16ba02cc94103a2 0x27540984185843e 0x14e00380528263 0x2722043c0870131))) (q (q (w 0x1c74239813d0f22 0x1640e886cb0712 0x9ac04c405380a6 0x10a4215877280b3) (w 0x4846ed418f81da 0x6960ac815f023a 0x242a0d3c5a71221 0x11420188d10566)) (q (w 0xef40af81590812 0xe7429341ab8202 0x336c5a88589092a 0x2ec08f85350392) (w 0x21ca08fc12511ca 0x214a0d6c1c30376 0x21ca0eec83d0392 0x234a0e2c1c50396))))) (q (q (q (q (w 0x1c46e8b51168e 0x10dc3f341df91b6 0x25a4651851305be 0x2aa4169899f076a) (w 0x1c29a81c90bfa 0x2c40ef41e58212 0x326c0a88adc83bf 0x313c3e289db0f3a)) (q (w 0x2d64247804912aa 0x1b5415a85cf0baa 0x7a629a86dd05d2 0x63a0fcc58f10c9) (w 0x18aa0c7c09d0b52 0xb7423342038cce 0x31fc5bb82631942 0x20bc64b8e8d181a))) (q (q (w 0x161c20f881f19de 0x264395821f090a 0x17c44138613029e 0x10bc21583530406) (w 0x133426c84d301da 0x82638d89b68407 0x83665c8055106d 0x71c33989fb0039)) (q (w 0x1afc0f986090132 0x10a41048827103e 0x3b44178109085e 0x10ac51085e0803b) (w 0x13643e787ff085a 0x20c20e3c4d3099a 0xecc304801d0392 0x824413881f143e)))) (q (q (q (w 0x20bc084842f0852 0x1ab200ec86b01da 0x1f3c2d4818f0406 0x82426984cd09b2) (w 0x63e076842f0852 0x20bc084831f0051 0x3642014c18f1076 0x10bc21687450c76)) (q (w 0x20bc0c7883b0212 0x262014c029106e 0x71c01442038ce6 0x136426684d30ffe) (w 0x1f144ee888e8053 0x10b4510801c838f 0x1ffc0c7883b0856 0x134c26684d90f9e))) (q (q (w 0x1d1c35084a8803b 0xa438289730766 0x63c41d801d0b9a 0x133426c80ed0ffe) (w 0x71a014c82f09a6 0x20c40e48c2304fe 0x264014883707da 0x17342ea85cf0f2e)) (q (w 0x21ac3918613003a 0x42462c8a211072 0x824413818f1076 0x10bc40f80ed0ffe) (w 0x10b42158429083e 0x134c26684d90f9e 0x286c3e7401d905e 0x16cc26984cd09b2)))))) (q (q (q (q (q (w 0x17b400e8485029e 0x1cc409d85a2803b 0x32dc67887ce8053 0x134c26684d9003a) (w 0x20ec0848da8803b 0x36fc205811b0b4e 0x1f3c216842b0e62 0x20bc26984cd09b2)) (q (w 0x74435820d1062 0x63e0038904803b 0x1c820e3c55b0429 0x16a445c420980a6) (w 0x7760e281dc841b 0xe92107c7110485 0x1cc424842118d0e 0x88e2d28222842b))) (q (q (w 0xc02115c5a706d9 0xcac008423f87ce 0x90e2d4851e8023 0x27da127c7310d15) (w 0x1cc425442538d06 0x2462d4809084af 0x172135c6830ecd 0x1ca4041405d8e0a)) (q (w 0x9be39783dc8107 0x1e0a052ccc90149 0x184c5d64273801a 0x9f637a864684eb) (w 0x262147c3070131 0x80404c42a18612 0xab617c80988403 0x262158c3130131)))) (q (q (q (w 0x199404c42b38cde 0xafe3388098856b 0x262161c6690131 0xe0404c42c78cd6) (w 0xb461c380988597 0x262169c2fb0131 0x26c04c4097812e 0x27604e80988137)) (q (w 0x262049c0930131 0x22c04c4085810a 0x81e10380988117 0x26216ec3850131) (w 0x8bc04c42f586fa 0x8c61188098845f 0x262119c2330131 0x8dc04c42398472))) (q (q (w 0x8161028098846f 0x262105c20b0131 0x8d404c426184c2 0xbe61c58098846b) (w 0x262133c2670131 0x9b404c426584ca 0x91e12582468133 0x19ea136c24b0631)) (q (w 0x92c1cb42fb8496 0x92e125838e8603 0x3b2177c6cb05dd 0x13643e7801d1386) (w 0x3ba00ec4cd09a6 0x36c31b40ef83d6 0x8dc32d43058e3e 0x234c11a8830860f))))) (q (q (q (q (w 0xc1e39b8306846b 0x3b435c842b0cad 0x1cbc07682c3085e 0xc261d9834a8587) (w 0xc2e19582f518dd 0xc462c388cd1821 0xb7404982850039 0x7760ee815e8627)) (q (w 0xc5e39c82dd1c29 0x1d540ac81931999 0x1d6a069c0d3013e 0x1acc0d543198206) (w 0x6ec0d5c101077a 0xcbe1688414864b 0x4b43ca800303f9 0xed41dd87630ebe))) (q (q (w 0x89c19e833f13ba 0x1cac1af817906c2 0x80c259412d863e 0xb2c57f41fd813a) (w 0x1ac40a34227846e 0x161c51787c6828f 0xd0608d8d108673 0x1a3c49b8e0d0d7d)) (q (w 0xcfa1a2c94f03e6 0x91a07ac0f50646 0xccc14289e907de 0x274044801d1542) (w 0x2260a08173012a 0x237a04ac31d1a91 0x30b45f241738eea 0x261463f86af0dfe)))) (q (q (q (w 0xdca142c21f0e56 0x1cc420183d3012a 0x58438b816a812b 0x4a41a38349022a) (w 0x1bb4514820282c3 0x81c1a3416b8de2 0x15dc4f04207822a 0xc4e11b8312867f)) (q (w 0xd2e0b385bb00b1 0xdbc1ba81170131 0xdbc1178286822f 0xcc64d48a030662) (w 0x6ba1a8c2a102cd 0xcb41a6834902d2 0x15e1188057050e 0x273a0b4c3331dbd))) (q (q (w 0x5a2017c02f005a 0x1dc00e41338266 0x5a6043809304c2 0x39f20d7c7330d89) (w 0x8c61708c0708d2 0x1ba208bc11700b1 0x300c4a84261992a 0x2d1c366433392ae)) (q (w 0x26d40778d9a869b 0xd6e3988b4081df 0x6dc57c8c0f0eb1 0x29d435a84191042) (w 0x143c15e832707a6 0x6141b1835d0d5e 0x87c39186cb101e 0x349c02d8246864f)))))))) (q (q (q (q (q (q (w 0xac4560830d035e 0x16e1f28415047e 0xf2417b822f0021 0x6be4e186cc8023) (w 0x1d043f184f11185 0x91e38e869f13da 0x3aac0f98225129d 0x6be0d78937021e)) (q (w 0x352c49b42f791ea 0x393a186c8f505c6 0x23c21b0c7e30d82 0x24741d985cd0436) (w 0xd96073836106b6 0x12042d981351b49 0x84c6d24369842a 0x1c8c0de810314ba))) (q (q (w 0x16a409a898a8427 0x23c41b4821310ce 0x18f42bb8e4f0d5e 0x84e5228584826b) (w 0xda637882a104ad 0xda41018d0511dd 0x91c27888f1021e 0x184c09a8bcb0d3e)) (q (w 0x17341b288f70e62 0x301447c436d817a 0x84a1b6c01d06da 0x43c2eb83690aa2) (w 0x23c439882470d3e 0x1634014886686d3 0xda41018481148a 0x91c47887470766)))) (q (q (q (w 0x15dc05e87310d3e 0x2f2a1b4cc05003a 0x2f41b683691a3a 0xda61b2801d0aee) (w 0x7cc08785d714a5 0x4d21b6c8f103e7 0x2f460188f90c26 0x91a09ac36511ee)) (q (w 0xda409a8bcb06da 0xd9405e873111ee 0x32f45cb4135803a 0x1bac51a8bab03ee) (w 0x16a1b4c4370c26 0x12746d2405b8596 0x2d1c09a43738a3a 0x2ebc1e98d10826b))) (q (q (w 0x189447c43758236 0x1c244f6835b11ee 0x1cc45e0859d002a 0x159c4834377817a) (w 0x168c49d892d12b2 0x16a45728481043e 0xf4c05e873106ee 0xda44774377975e)) (q (w 0x173447b88f911e2 0x137c4f6836b06b6 0x36942d180150e12 0xda605e87310902) (w 0x2f0400a85471905 0x24c1b485a90406 0x2ec05e873106ee 0x32f467c43698e4e))))) (q (q (q (q (w 0xdde309849f032a 0xc5c38385d7143d 0x4c00b88d3046a 0x28541d987f70766) (w 0x8d647b836d0e8e 0x8d611a86a104ad 0x29443d782b908a1 0x7dc50f8ccd0772)) (q (w 0x1c8c18f89cf1c8e 0x30a40fbc10f0c26 0x23ac02182350b9a 0x23dc60188f911f6) (w 0x804138404386ca 0x14434e8452846b 0x278400c8da504d2 0x1b8436f80170026))) (q (q (w 0x46c54c833c802f 0x1642028c8170202 0x87c53941019a96 0x6400d801c84af) (w 0x177c2ee8015802a 0x23dc02a818a8033 0x136c37e8bfa8037 0x62e13b8581119e)) (q (w 0x9c647880551549 0x641b5870919a5 0x168a13bc731056e 0x2dc09788d30682) (w 0x16940d4859a816f 0x88c5d780ab062a 0x6a62aa8bca825f 0x15ac65e825f1879)))) (q (q (q (w 0x184c740849f0b0a 0x247447b8a4515b6 0x23bc47586cb0212 0xf045ab818a84bf) (w 0x1bc20c5c103143e 0xa86159869d0542 0x93c3028b450351 0x40c5ea41a98b4e)) (q (w 0x218c11586ce8573 0xc56667895e8457 0x8aa0f0c1e10981 0x1a3c24f41a7834e) (w 0x260c6df422b90ea 0xd7422a86af0236 0xb9610f82e504ae 0x2ebc124841104cd))) (q (q (w 0x9a430d82a7002e 0x1b0443f8cff061e 0x80c2ad82b10dde 0x23a40588ab6802f) (w 0xa9e46f88d311b2 0x1c6c35382050c65 0x21c049801c861f 0xcf629a8bd68127)) (q (w 0x245a050c3d30141 0x20243f1836d8402 0x1c7439881411446 0x77c432437985f2) (w 0x77e46f88d911d2 0x13aa1bdc9e30805 0x7921bec73307e2 0x336c57081090b7a)))))) (q (q (q (q (q (w 0x25344848927126a 0x63c0d5437f8392 0x24ba0c7c1c906fe 0x11140c7837f989a) (w 0xbd41e7836c831f 0x3024153436d8e3a 0x32e45fa43818e62 0x13a1c0c3810707)) (q (w 0xe16400836d0102 0xe120c7c18f1821 0x248a1c2c2f50e3a 0x184c2be855d076a) (w 0x328c35881470482 0x17fc2db8bff1846 0x2ec393853519b6 0xc7c657879306a6))) (q (q (w 0x4b43208a76870f 0xff41fc8ddf15ca 0x4b618f8caf0a6a 0xf4c1788c5b09d5) (w 0xef44a084030812 0x22d40e1813b0e62 0x23bc19e88fe8713 0x23dc38d86068717)) (q (w 0x5e449187cd0766 0x6dc27583d30742 0x23fc29a813b0716 0x1c9c1c488f111de) (w 0xe261c087310b0e 0x23d21c6c3d302f1 0xe2449b838f9a96 0x22d460843898702)))) (q (q (q (w 0xd6408384088727 0x72c17880a701b2 0x20c65785350cbe 0x249449d8941126a) (w 0xd4c05d837f0726 0x1b34608831f029e 0x19d2083c3810712 0xd66132809901b6)) (q (w 0x15743a483d5187d 0x90421b86d50d1e 0x17344cf8ca30a26 0x336c06085ff0b6e) (w 0x1c1a980bb0f26 0xe260e182418a6a 0x73c08cc5d70231 0xe4e09d873109d6))) (q (q (w 0x4a400e800b0231 0x101c1e782d5040e 0xbe41c983d30742 0x53208cc1c30e3a) (w 0x2eac5ac87c5004a 0x10dc6cd869119ce 0xec4a28613093e 0x1c9c08c8947129a)) (q (w 0xdfc17c83530176 0x2c00e4119800e 0xe8408a8113051e 0x4ec0e784eb02da) (w 0x1c74019884d012e 0x249c398893305f2 0x2a08cc119000e 0x13ac48783a1051e))))) (q (q (q (q (w 0x213c04b81cf02da 0x250417c871d0066 0x41c08c87310276 0xf5444d414d8702) (w 0x13a420485e30532 0x29c06c825d1aaa 0x197c71181cb05e2 0x250429a814d126a)) (q (w 0x2ec08c89251276 0x41c0a7838106a6 0x3c45ad8474814f 0xcdc1a389b911ee) (w 0x13ac1d083cf0402 0xbe41c585d7036e 0x304409d88ef0e62 0x29e08380a711e2))) (q (q (w 0x1c04077817f0691 0x85c1af831d0dfe 0x101c1d982d506b2 0x36649487270806) (w 0x2b9c06c809710a5 0x214a06cc95705f2 0x2f940e786af04ba 0x4ec398895709d6)) (q (w 0x99208ccc6b1286 0x6fc10b8853051e 0x7418e808706be 0x80410381290692) (w 0xf4c1d080d9079e 0x1c9c17c871d0232 0x29c49b88f51252 0x792043c381020e)))) (q (q (q (w 0x336c2ff88770b6e 0xd4c05d8535070e 0x47452840a78f26 0x32bc55487af01b3) (w 0x164c546810512f6 0x29c43e8965017e 0x29e18f83530176 0xf4c1fd80c90ea5)) (q (w 0x21dc096892302f2 0x1c9c05381c910fa 0x29e398858706fe 0x4144bd83bb0949) (w 0x32bc4b981c90b26 0xd4c05d892d10da 0x29e1bf80a7063e 0x29c05fcd5b10dd))) (q (q (w 0xc6c0698794814f 0x34e29e88668193 0xdfc053810591e2 0x21c1a980bb031e) (w 0x352447a40a78702 0xe0418f80a7126e 0x21c0d6833c814f 0x46629e887c820f)) (w 0x21c1bf80bb020e 0x83c38106a6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9683585822810724056103795356985412945772724781096),(2,1013427569741602871),(3,712789),(4,1026944424460492855),(5,72543814219039465127682183),(6,548888),(7,1008889885857849365),(8,9076667382909312073768),(10,14631420108),(11,596755108945911896727750975528),(12,15101305038),(13,125359425880128),(14,9798992004),(15,116008275722245),(20,118211594469529),(23,37936842579973),(24,9076766473646994038937),(25,1098940437995462673),(26,40878426359450087310965444868456882228),(27,117655261069376),(28,8265105167024954974260),(29,8449572657244570042420),(30,9002857885867223064628),(31,508963388110790697),(32,123709421002838),(33,596752085782515342405699895349),(35,153825244086817491713834672318041129271300),(37,1099005317772443732),(38,2150185507567379895967084391505941),(39,1099010265776095404),(40,609123930094064821323432370201),(41,12953264180),(42,15101075511),(43,2720986310888120687014319945606689579927502888),(44,8560118003803140194344),(45,74357830272877252033568808),(46,1103508367040241864),(48,292184982837829970570963755033),(52,17613751721002449606032802926618099716),(55,2292174757820628414921213244342297),(56,4353679326865904705572),(57,123615875086331373792002073),(59,9002839860471919697972),(63,153824579472831981679306806722807531585589),(64,1031427681042202664),(65,508963389251969103),(66,79723788034088),(67,72544035688067937456037928),(68,65289927264466362994729108),(69,110510113611816),(70,131955221430363),(71,463918595274367017),(72,72544072541028086879649945),(73,84122438541352),(74,4361173682033456814522925993861152),(75,84122371432488),(76,8560118009300832550952),(77,110510650499112),(78,110511187370024),(79,14351864157159685283844),(80,828762946816958515),(82,8302007728350044618838),(83,72544035688067937455218728),(85,1080987620392755401),(87,1085485170691981398),(88,100062068449334),(89,64684652621345415368458295),(90,963875879078256693),(91,334877730575870751972873318503781123923993),(92,250089580302835534474204479513),(93,1491011),(94,16174997711),(95,684593327211208757),(96,508942495712141344),(97,8892344071102174773313),(98,1040432681274720422),(99,828746454008995975),(100,136127071296609927706405186751133917544452),(101,4169459592355054501933),(102,1013431426018582593),(103,1002753497152583922953759154182),(104,62128917282833),(105,475414918177878020993856307255),(106,14362476560),(107,15034196175),(108,119988322814681400194678788),(109,125905154768936),(110,8412152194057900466201),(111,963876428901163049),(112,963854438668697652),(113,534845713462633788500867711028),(114,486444291267928137),(115,16175112380),(116,40135731388433),(117,594279229088274163716923228166),(118,131951194325124),(119,4949373462546704542979877218361396),(122,29139474259987),(123,14942245541958624911366),(128,1108011408119308343),(130,58034047629135499334516791),(131,39881505382413907046129434492215500840),(133,55528894382085),(136,55531041890309),(137,84122639949876),(138,84122639835188),(139,609136623815170812868958421032),(140,594257162170675995263678038071),(143,450644330033342736941237608471),(145,132506252320956),(147,109957673099336),(148,9002857885865545457716),(149,727944410211966414434402107398),(151,131956496589001),(152,594276508267661589860888797236),(153,106115154256019),(154,72846045741474025678053440),(155,9076825011095361191988),(158,13758898228),(159,7933005281335430029448),(161,262471096758663081733174534164),(162,1080982120351064196),(163,508966138433626185),(168,8194355953691415560143200380420102),(170,1080990369507369161),(176,334878394885607737343196945078344387600436),(177,106115288473640),(178,1013428127752708249),(179,8560118009300698333224),(180,73753072007977181578166312),(181,596758433233661410574896767031),(184,4990057139415789842536427450302601),(185,123159731503158),(186,17614238565689860760680695702181396512),(189,83567179104280),(193,9076897086833086128180),(194,495452587550908438),(195,9076883577684478050358),(196,73752998410183410258919596),(197,19608263128288952725333379086171938841),(198,84566596391398021728695372393403682661696432104349700),(202,56631627382820),(203,454899300049502253),(205,1013430876799959185),(208,436895898267099206),(209,15101288664),(210,1460496916172311844076470006841348),(211,8855473107004368101529),(212,4888630234908318736196948370595904),(213,3911007016939516330009),(214,123155503390753),(215,1085490661941583913),(216,9003051565391755378821),(226,1008889883777048593),(227,123709689569481),(230,16175038516),(238,67705454357171723634376712),(239,8855446071660493602870),(240,1013416031379660852),(241,262463238002880242657853120534),(243,121501739794485),(244,1260139123313728621077213462520067206746120232),(249,454916894383054889),(251,2150190464163941382296242976366598),(252,55011733039563781911879734),(253,10773132750418941878276),(254,72845750562080487002808360),(255,35738289020960),(256,95118829191208),(257,132506789158952),(258,125905692565544),(259,6936804518167793008680),(260,12952436760),(261,125905155432488),(262,118211393167513),(263,968382783818195111),(264,553994985197125676),(265,68916151280405058473689108),(266,1035948325315731656),(268,262473817100029646081475420180),(269,50583239622709),(273,123709488177312),(274,1085493409982455861),(275,1040437629077045288),(276,69822218027972258880102425),(277,71637267212068164070875160),(278,65289927214926212975411303),(279,100617059360808),(280,1000291218965268401521208664102),(281,127005338427432),(282,869299742516346920),(283,127005875298344),(284,127004801294376),(285,73753035317191153793925269),(286,8449626719135353315380),(287,1085473625686343855),(288,4949187749779999350369334162022432),(289,72543482182154136499462196),(290,123709421002837),(291,135256105132084),(293,864792845494951977),(294,58035007166108946034851892),(295,8486515704233505390745),(296,8449559135999858098228),(297,4095636594410358423596),(299,4353927053983474966569),(300,972883634666283144),(302,508967235931873297),(303,40047455998367442546109587136876814361),(304,119989688017884433942257673),(305,160630392985017778083933361772729255264260),(306,6789194543930004275240),(307,8560118009300832780328),(308,14429986988),(309,274853519207739438184538759212),(310,8855301943827497320489),(311,8523364151435170472086),(312,15100182592),(313,3172948079714691497988),(314,4353895527684558233607),(315,127008694263961),(316,463909248687333417),(317,123615801330887424110493721),(318,9076766414815403368486),(319,4353895527686773006368),(321,8560329705974398378119),(322,968330549431558185),(323,12483674284),(326,3726625152293264719880),(327,97318390079528),(328,59927746158624),(330,14429093952),(333,105014165512252),(334,1085493419378917462),(335,103907540246553),(336,1085493418237730856),(337,262469585601320996808448745492),(338,1040450275608486089),(339,8855446071661164937270),(340,8892362080556102787110),(341,1031422182813761588),(342,106114751782952),(344,132504104607784),(345,132506789388328),(346,128108608659496),(347,15503909071),(348,382846103252631577),(349,101166076821556),(351,128108474212392),(353,1040411787265081384),(354,9076770979989494227027),(355,128108608430120),(356,16175128759),(357,106115288719400),(358,16107044928),(360,106115287646248),(361,97318524297256),(364,564561110920413586165705654325),(366,101717107744808),(369,15033172022),(370,7932631433080146944041),(371,292766964148019217),(375,9003042494412235284497),(378,101717106917416),(379,1085490668384288809),(380,101715093651496),(381,1080992019110232105),(382,2150183025642303247206571399487492),(384,864792843481686057),(385,8523364151435707474070),(386,8560320698773867495464),(387,8560329705973257527336),(388,9002839868168164843572),(389,118209781334056),(390,123158187999285),(391,1044961022799355944),(392,6845816896),(393,69823399006939383589814312),(394,594280131761154084429535453209),(395,7932924208294592192552),(396,46730922041352),(402,477417848747499545),(403,40878649409002321622369459072349184022),(404,864726316451528728),(405,12282388532),(406,12550823988),(407,7121298999746991915048),(408,828762948294066216),(409,123152819339360),(410,9076897086833086128275),(411,56826302378620841930334260),(412,83569729527861),(413,125357748215893),(415,968389931851899012),(416,83017289097269),(417,1581167),(418,564568364696498541442074222617),(420,9002857885867223318580),(421,574473698252265853157117050920),(422,15033966688),(423,9002857882567748780084),(424,72846340749789059206938664),(426,16174932140),(427,51131653275669),(429,132505581134013),(430,34088551759894),(432,132505581101108),(434,132506520838208),(435,131955757547605),(436,180358621662149030323521786260358798220124108246933557),(437,16510779612),(438,100616924201000),(439,855785096552431766),(441,986406529921523862),(442,118207633874997),(443,19608384822749294902949023269547180098),(444,968374535466680360),(445,609122116668419422371508092960),(446,1080990366688346262),(447,131954817982561),(448,1080987069294575670),(449,1753142),(450,131953676681256),(452,604148895236816326949381611575),(453,72542928739251694776877088),(454,57730561705556239435866133),(455,8265006088932597096501),(456,864792845495762997),(461,529896673425479859324456714313),(462,51132458672198),(464,1564844),(468,454910295971110953),(470,436896996301938708),(482,106115221610641),(484,106115557072948),(488,1013431426556215382),(492,4169428067157797052452),(493,123314603001751481291939888),(497,3800421122591875735577),(501,35738289045529),(511,52232104517700),(518,106115154313369),(528,144296838723723621971026709771024144056324),(534,116008275722372),(538,900799095948648457),(541,436896997912944672),(545,11953940561512800755716),(546,14362542104),(551,112163609419908),(560,495452588758982663),(562,463918594066161671),(563,686641072052567967518955442850182695172742986536658976772),(564,14905446628856175190060),(567,127007486189713),(569,12953559092),(570,1031448572636536884),(577,508963389318815791),(589,4169324478868675223593),(592,824242854582845524),(593,1044961022799618249),(594,144296838723706290810476723457673614516228),(597,4990044759106894406187790411268144),(600,574474001738252496559116836999),(603,1892559),(604,16510755023),(606,119988322814696793961603095),(607,118209782366374),(612,15053020595190753755202),(614,112709740839044),(616,35665710034617308832768041),(629,9076879074632257503382),(637,16107708528),(639,17614360195764928077464281604348329988),(641,2271884921785777626877429379833922),(645,531481387455881295),(651,118761685917903),(653,1026877345527005220),(656,968387732090126486),(670,3911146639523953696793),(672,1085493418036633776),(676,34155954870293305093595161),(681,391843407506776071),(686,4021840609816753848364),(689,436901396831920160),(695,477416199211622446),(697,15052948535398095282194),(700,7181492262),(701,328789163828887559),(712,16510656564),(713,382841706414252057),(715,64987548226606215304986790),(717,118761685827734),(734,52232909922324),(737,118761685926095),(740,1040455223679312073),(748,53331481927712),(761,56630687752199),(762,3910993502292410744876),(764,29140078370836),(778,508942496047505425),(782,531481385576570927),(783,292764215503224854),(790,1040449724912705686),(794,1062977070777794724),(801,463924641380319239),(804,14352044306644888641580),(808,15436791927),(810,3800421132488084480022),(814,2400521),(836,3911173669917072728105),(843,1639370194458083372),(849,1085494518890438832),(853,819720010548789301),(858,1648379043718479918),(859,1648378493358686254),(867,132503634821172),(868,1080995317645164718),(870,15034138720),(871,131956026753228),(876,97926791872973894003752969),(883,68916151280438042413146153),(885,454914145604149284),(889,16174653492),(891,122406432757871134803902470),(903,15301640279),(910,2007092),(926,15973408940),(927,8855477605656192819332),(939,53332018872340),(942,15302574180),(944,1823994134176776196),(946,1842008532686258180),(950,15369691329),(951,3318025),(952,131948576514089),(954,1761463),(956,3318029),(957,3579060193706555678737),(958,436871705521192977),(959,3318031),(960,4169324483266855952406),(962,3911164655021236592681),(964,15839232179),(966,8818399452329718177942),(967,16175128628),(969,436895898267099168),(977,3252519),(980,73753367372096930460311716),(981,1769972931565568044),(983,1783483730447679532),(984,131952939368598),(986,1842030525603495980),(987,1040457422434017446),(990,70125999554385140944257157),(992,8302003220352303825049),(994,14942340130748496445506),(995,15436791910),(1000,3394583760615760257033),(1002,508966136890007593),(1004,3318085),(1006,12953559214),(1008,3252551),(1009,12685000756),(1010,3318087),(1013,1085495068914892964),(1014,14610298737421724516418),(1015,15503728829),(1017,11953940561512800755733),(1019,46733271162933),(1026,3006815),(1027,3318111),(1033,118201862455328),(1035,53329870921750),(1037,1892542),(1044,1013431426019229760),(1045,1974447),(1057,32038969437732522441342982),(1060,116010759012502),(1073,131956832166103),(1087,1085495067438293168),(1088,14764843069),(1089,17613751723476818195269630866523045894),(1090,132503500390452),(1091,1044961022799355956),(1092,37936372719621),(1097,1044962122512392367),(1099,15973802174),(1106,968389382095954073),(1114,53332018733109),(1117,833201118925619224),(1118,132506252411085),(1122,7969682573058819367045),(1125,1085473625685524496),(1130,508967236401635369),(1139,14647097636781151133702),(1142,486444288650321940),(1157,2150098844208105591415719610859524),(1159,689132665597231156),(1161,8560329707622524969126),(1162,1040455223410622617),(1166,16175112412),(1169,32989040254996),(1183,1892527),(1189,4132561606655657517102),(1194,62129655373895),(1204,62128782958640),(1205,16174735412),(1206,8560329699925943435414),(1207,123709487784083),(1208,269901154845978558897842405420),(1209,382838957366747161),(1210,12282175540),(1212,819738700769837077),(1214,21762103707197362225094660),(1215,16175128766),(1218,495452588557656105),(1222,118761685926041),(1223,84122774044756),(1227,8302007711854148894856),(1229,7969862735735947444360),(1230,531485236082286662),(1231,32040039506532928642973762),(1234,14765531188),(1235,16376455388),(1236,828762948696899734),(1237,977365238222061640),(1238,977365238222078024),(1239,2015425),(1240,101167352037526),(1241,508942496181723153),(1242,454910297112125460),(1245,833250047998476328),(1246,833201119059836952),(1249,16174997556),(1250,118210453495860),(1252,604187283133076589952284164256),(1254,131404324462644),(1255,30240126828564),(1257,134153035948125),(1259,132504104722484),(1260,1013428677844263072),(1261,262470492037476332793191841836),(1263,8264825944947502260245),(1266,106115221553305),(1268,855785096552530070),(1270,16376242364),(1271,35737685065760),(1273,105007722922016),(1276,8560262140434176327816),(1279,62128917159968),(1281,12819292332),(1285,14765490285),(1286,950360688727212182),(1289,123709555343513),(1294,7969822186295728988181),(1295,414377898989232148),(1299,32989040255012),(1301,12953509999),(1303,127003794268213),(1304,1044961022799618212),(1310,50583239802933),(1311,53332018872373),(1312,900803494062653461),(1313,35738289045525),(1314,8412616123095850721344),(1316,508960090381426720),(1317,508942496181854240),(1318,454914145604223049),(1322,1035911484024725525),(1326,83015275585556),(1327,8412616117598292582454),(1333,508960089106333704),(1335,1026930671908069381),(1336,8892375604542145306656),(1339,454910296977907782),(1346,53332622876704),(1349,436884902009765913),(1350,328793011515498503),(1361,1040455223410835657),(1362,688182),(1366,123709890871380),(1367,1044962122311327951),(1368,9003056068993060470893),(1370,9076622334260735811609),(1372,328789163828887577),(1378,1819512527936528430),(1384,454910296507842580),(1386,14429986999),(1392,508960089911697440),(1393,436884902144081945),(1394,34088551882790),(1400,7969822190145161576581),(1402,14942159966418610733060),(1404,17593863946245),(1407,869295895434641574),(1412,16107003952),(1418,53332421566496),(1421,1823994136525709318),(1426,531485236082286630),(1429,101167352037529),(1431,56631627399206),(1432,463926292795432998),(1433,8302007694811517321352),(1435,1080943081043664937),(1438,4353895502397200211990),(1440,135256105033917),(1443,1761473),(1447,36876591384756232254799909),(1448,4169401060404647960601),(1449,16174932161),(1450,463918595073040409),(1452,508960089106317320),(1457,14647012062339038109700),(1458,118761685852295),(1460,2150190453584585897409895756611588),(1461,131399223705648),(1462,508942496047636512),(1464,9076838533990616473750),(1465,123314603042287727034376258),(1466,22542136057861),(1467,463926292258414633),(1468,25994340335139282386731012),(1469,73751411481224184024399904),(1470,19042611016973841802141704),(1480,53330676531260),(1483,33853944744784538091667500),(1484,32946918338680239438708780),(1485,16576577590),(1487,60480052568102),(1489,531458844581371923),(1493,53332421550148),(1495,1761470),(1497,1761343),(1502,14905446628855638204448),(1503,118478862856832460708495401),(1507,1823994134646661126),(1509,981897982156210240),(1510,122105677222655503660146720),(1511,270233571573309445),(1512,130299712094288),(1514,328785314934104084),(1516,131956832133326),(1518,2150098845719594947859730302967830),(1522,15973671102),(1523,123314603042287727302688800),(1524,2292174755704676234238833056997408),(1525,1581239),(1526,16107003984),(1527,55531042119757),(1529,122105677222655503324528672),(1530,14362787894),(1531,7181475908),(1537,1974503),(1538,16175128791),(1542,495452590638030889),(1543,247720521641435143),(1544,14362869824),(1545,35738289086489),(1546,463918595274367001),(1548,13422362678),(1549,59380540940324),(1553,4353895526039653310496),(1554,2292174748450641606618551584735238),(1556,118210385412150),(1561,59380540940356),(1562,454893802491289620),(1565,1080995317645107374),(1568,55531578957860),(1574,131948576776265),(1575,123314344747336099095494722),(1576,968379483134885942),(1579,46733807747091),(1582,22542538678277),(1590,1576312102623821902),(1591,118209849516210),(1594,508960088569380905),(1595,2150098843603716459575852614696964),(1598,540388006933486951092680707865685717622805),(1602,531472589483352083),(1604,70126110225834137407783044),(1608,7971279160124527977307675252064294),(1611,463926289976598566),(1617,436892599463739424),(1620,153825243599987664419592826916152837070854),(1621,753731),(1622,807172572984494191654445105224),(1623,463906499438460975),(1625,144296838723706290810476723457673614475268),(1626,51133398310982),(1628,183),(1635,53332622876737),(1638,50583239294995),(1643,130299040931908),(1645,508960090515644448),(1646,2150170654402971449652994518491156),(1654,123709488152729),(1658,131403518713964),(1662,574464934056645516158470684704),(1667,436899747497435168),(1675,1949879),(1677,16174792879),(1679,71636529450430094686429326),(1680,1044962122311262409),(1682,5704802357),(1684,72846340934460285912645768),(1687,35738289143833),(1688,1085491220020125897),(1690,29140346839060),(1694,16174932158),(1696,8781695141208057897161),(1699,35737685082132),(1701,46733606707253),(1703,120411020517574),(1708,15369511085),(1709,35737819324441),(1717,972895730904801415),(1722,81917643235378),(1725,131957436235919),(1731,123709756727450),(1732,6789090952341206663189),(1744,508962289807368260),(1745,508962288800735305),(1746,120410953269398),(1748,35735805804564),(1752,88255274414892394825711620),(1753,14315123789751604518916),(1758,1080973868241920017),(1759,118211594469526),(1770,262463237744553761983627837444),(1773,178283314408939000453610389508),(1775,508967237542551600),(1782,454892702778335252),(1783,4021845109567419392038),(1790,119687567288493311217205314),(1796,2015295),(1803,53332488618049),(1804,463901001410486280),(1806,463904850171043881),(1807,4353873005292334759986),(1809,463918595744276548),(1812,65289927187904618030112904),(1814,53330676531248),(1815,105009870544944),(1816,508942496182009897),(1819,896271856888840265),(1825,1892545),(1828,53330676514864),(1830,55531914371117),(1831,1949911),(1839,436884902143983641),(1840,1319612968828518444),(1842,118761685827737),(1846,1035941177416278183),(1849,15973802177),(1850,1949889),(1853,91816603738213),(1856,3726625148993857298457),(1857,122407539720160235898421252),(1862,454917444138770437),(1864,1639370194458124332),(1865,3726683708984293662752),(1870,62129789599789),(1878,454899300049428500),(1880,876598),(1894,35737148137504),(1897,7305658333200229924999),(1901,15301640246),(1909,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2080776 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41c096c53d10d9 0xd4c043837f0176 0x14344ce41078702 0x3a74276855d13b6) (w 0xf5c3a986af0daa 0xd4c05d83d307aa 0xe744cf414d8b6e 0x166c3478455028e)) (q (w 0x2f741d9811b0e92 0x1cc40a68ae303fe 0xd4c05d87270b0e 0x336c2db85cd0a6a) (w 0x187c61241478392 0x24d408f814d8be6 0xd4c05d871d028e 0x24ec4a08b510392))) (q (q (w 0xdfc083892510de 0x29c04385b30702 0x29c47d8104814f 0x21c1c083530176) (w 0x3c6548da8814f 0x21cc4a983530176 0x21cc4ab8a8d0182 0x23d40d6892911ea)) (q (w 0xe0404380a7126e 0x29e5d58376810f 0x1c2418b8e6d0b45 0x100c1d987430f12) (w 0xcc43508baf07a6 0x2f439882dd0282 0x41e4b58bf4820b 0x47e04388b51386)))) (q (q (q (w 0x29a0a3c2b314e1 0x25143c980a7886e 0x352c4e18947124e 0x53c00686cb028e) (w 0x47c04380070e4e 0x91c00a411f8386 0x5e639880bd042a 0x51c3c980a70eb9)) (q (w 0x251c49389090392 0x22d40bc865110e2 0x1c2d980870d96 0x41446d40a7823e) (w 0x16e470f41058386 0xf541ab8150823f 0x65c08f89db0f8a 0x252c619411f863e))) (q (q (w 0x100c2038487076a 0x1d3c35783d3133a 0x190c08f85ff1c9e 0x24e43098c231d26) (w 0x241449e86cb028e 0xc7c65787310e46 0x21c4e181050386 0x416053893b124a)) (q (w 0x3a4c2818cb51a0d 0x51c21d870f0c26 0x70c08fc45d0d96 0x21c0828935120a) (w 0x41605389251276 0x241449e81ab02f1 0x21bc2d980870392 0x24d20a8c0a7020a))))) (q (q (q (q (w 0x21bc0e48151023e 0x2494482893b020a 0x234a053c087014e 0x16cc0a089c306ea) (w 0x2f2c22a82151b4a 0x2eac1bb84df0342 0x2f41b28a4511ee 0x1c8c47580870d96)) (q (w 0x23bc47888f91822 0x14f446940a7814e 0xbf474184fe820b 0x270a08fc3d508d2) (w 0x24dc0038943061a 0x284a043c087014e 0x29e2d38bd90a2e 0x5466a580870706))) (q (q (w 0x170c2e685671479 0x169c5ec805d06d6 0x21c0a88c110e62 0x5e616e8e2882a3) (w 0x21945d783d31825 0x160c2b38dbe82ff 0x57c0ac84890236 0x32e40bf418f88aa)) (q (w 0x1c241b541a182a2 0x6866a581a0837f 0x68443889490649 0x6860a88d25000e) (w 0x9ec0c782750255 0x1c6c0db87a30036 0xdac30587ed0992 0x62c2e685db0ba6)))) (q (q (q (w 0x2f6472785050a32 0x1c8c39888fb1a4a 0x3044433810911f2 0x6e04381510342) (w 0x4ae00380a7124d 0x23bc0958c1310d9 0x1c4938baf07a6 0x1d0a00dc0870036)) (q (w 0xb5441e804f1a3e 0x9743f18101036e 0x146443284030802 0xf4c3578d7b059e) (w 0x2ebc727871d070a 0x34ba027c73117b2 0x33a095cbaf07a6 0x13a067cbf3151a))) (q (q (w 0x4ac43e404f8256 0x404115404f809e 0x1c741c2874310ca 0x50c36a41018e62) (w 0x17344bc868f0376 0xe1428286af0e86 0x2f64727871d0e8a 0x118408180ea8287)) (q (w 0x393c38e87450d5e 0x2a3408e888282a3 0x36a41df83b70182 0xd4c05d81bb0206) (w 0x13c1d981010286 0x5444744143814e 0xecc0808143070a 0xcea027c0a7009e)))))) (q (q (q (q (q (w 0x13e398804f0b22 0xdac0af806701d5 0x21dc38e8a550376 0x1cc4053804f12c2) (w 0xee17c803a809f 0x40c6d480c1019d 0x2401d88710376 0x2524484838517ea)) (q (w 0x21c003804f129a 0x1cc4275404f8036 0x3ae0538866819f 0xb3c46987e302a1) (w 0x23ec5d78e4f070a 0x13c60888f901d6 0x72027c01b010e 0x4ec3e08af11ad6))) (q (q (w 0x26b44b782f903a6 0x21b200ec9270bda 0x23bc00d801d0256 0x13c0438007124e) (w 0x24ac5208218803b 0x1d142c885050b9a 0x1cc44978bd90e3a 0x741d980a710da)) (q (w 0x6c02788ef124e 0xdea00dc087000e 0x5940bc8717036e 0x762d382dd0282) (w 0x2f645d7829b13b1 0x3c409d8b32809f 0x24c00e88db1246 0x76398896f0b4e)))) (q (q (q (w 0x75c075c14b019d 0x250430a884f07a6 0x3ae1f880ea8203 0x4060808403036e) (w 0x4040a1cd5b11b5 0x761de801d10de 0x4ec3e0847901c5 0x169c17c8ced03a6)) (q (w 0x21c00d88f1003a 0x38c095886e81c7 0x2fca071c01b11e2 0x6ec36b86f705be) (w 0x1a3c46d8ba308c2 0x1d0c1c283d30d5e 0x24f438e8baf1c9e 0x29c4378941120a))) (q (q (w 0x21c00e80e30766 0x24ec39188f1124a 0x14552401d8036 0x7449280a7926a) (w 0x5200dc0870036 0x12e42d3824f117a 0x6200ec73102fe 0x72071c36b0972)) (q (w 0x21c00d8cb91a96 0x1114740875c803b 0x74493829d0186 0x7604380070036) (w 0x2f435080190e8d 0xa1c1d78d868203 0x48c08086c1002a 0x4065d78e4f017a))))) (q (q (q (q (w 0x6a00ec3bd0039 0x22091c01d1386 0x249c0838009853a 0x21c003801d0246) (w 0x41e552801d8036 0x38a091c01906d5 0x169c02e80e38e62 0x40414f89c282a3)) (q (w 0x6c083815110de 0x2494053801d010e 0x6a00ec087003a 0x740438c1102a2) (w 0x270c00c825e814f 0x23c43918c11017a 0x7447c80a710ce 0x2d1c00dc0870036))) (q (q (w 0x21e0b189e4803b 0x25cc1a980bb0191 0x3261ad8100814f 0x273a083c6af17c9) (w 0xbc5ac80250046 0x4cc04982588047 0xf1407480d48127 0x6c165809310e2)) (q (w 0x24e00e8007124e 0x58c05985d70735 0x42403080a681d3 0x2fd401180e910e2) (w 0x25344a389270126 0x16b400d80071286 0xda011c01d0ca2 0x8c3658061800e)))) (q (q (q (w 0x8e00e801b07ea 0x195449187810add 0x266c0bb811b01e2 0x58c12c88db03a2) (w 0x14d424a8063127a 0x34d2049c45d126e 0x187452482f302ae 0x1eec6fe83db09ce)) (q (w 0x98403385e30eca 0x21bc2a48c8500ea 0x388c24a80270126 0x24f41fa85350106) (w 0x19e22e8937120a 0xb2c02d83b300a1 0x2d5446d83e90e66 0x2504158808710de))) (q (q (w 0x24d449b845d00ce 0x16b401189251276 0x8e00e86510036 0x8c020800704e1) (w 0x8e00e801b07ea 0x85c4a28a2b1649 0xcac0088aff0102 0x14600382d10e66)) (q (w 0x21c4028853d17e9 0x250c4a389491212 0x14c00e8651000e 0x24e2028c01b0046) (w 0x2bfc04082171662 0xb44399832b0022 0x19c60a88da80cf 0x249449d893510de))))))) (q (q (q (q (q (q (w 0x8c029801d00a2 0x6e40ae40518036 0x236c06a8435024a 0x2494437806703c2) (w 0x14402087c7000e 0x74011805305a2 0x22d446f401b8036 0x159c452401d91a6)) (q (w 0x252011c8f5147e 0xb740a08023077a 0x16a404e8179036e 0x3752011c01d0036) (w 0xee401784830c86 0x33342c286fd0782 0x43c2eb8a3f0fee 0xc7c47d88f911fe))) (q (q (w 0x53c0068d4b005f 0x146011838f0046 0xd9409a837506d1 0x8c1a98d4b0086) (w 0x8c1c780510d96 0xc3445a8c288047 0x14647d80d28087 0x19e1a980bb1a96)) (q (w 0xd4c05d84bd02b1 0x10c033838e80eb 0x2f400c40238046 0x6a033cd310087) (w 0x19c097408782aa 0x2e42011c01b0046 0x3c41de8d470142 0x16a416e81410112)))) (q (q (q (w 0x72448281aa80cf 0x23c2044c86f127a 0xa2c08f4093877a 0x70c4f78b9101f2) (w 0x24c4918a270056 0x241449e806711b6 0x7240d5402b91e2 0x241449e802b10de)) (q (w 0x24ec00d893711e2 0x1694027402b8046 0x8c00d88f10056 0x8e01188f1077a) (w 0x8c2ad80430c09 0x8e00d802b0b4a 0x1b32015c8b51285 0x71c509404f916a))) (q (q (w 0x24e2d580678346 0x352c5fa40958036 0x2512053ccb90143 0x8c05340bd853a) (w 0xcc2069c0231822 0x59c102820b0942 0x70c1de840905aa 0x6c15f809d05ba)) (q (w 0x2fcc58d8d4681d3 0xc7c65785f30386 0x24f44a080e911b6 0x3a649c893b120a) (w 0x24e407481c3028d 0x5b41908d7481d3 0x213c09c81cf0bea 0x102413f82e905e2))))) (q (q (q (q (w 0xb740e183bd1722 0x27449b893d11b6 0x351c0858af4823f 0x32bc2f981c317e6) (w 0x241449e811f063e 0x1abc73d411f926e 0xf4c16a874d0132 0x70c1de8b9113de)) (q (w 0x11a2099c73305ba 0x2e446a3810b15ea 0xc7c2f98197077a 0x2504101813311b6) (w 0x241449e80e9023e 0x6c04e89371276 0x8c32888f1126a 0x23c449b808901a6))) (q (q (w 0x6aa011c09501a6 0x21bc0dd8905127a 0x8e06988f10046 0x1fac3868e091721) (w 0x32e446d8a2703d6 0x22649b80e70766 0x58402c82c10fc5 0x1c7415f80db02ce)) (q (w 0x25617c85a9013a 0x2c406881cf1089 0xbe41bc824311be 0x8bc3f140d38d96) (w 0x280c0a28371007a 0xcac17a836d1352 0x7e201ec71d0e62 0x2c44bc8cc719ba)))) (q (q (q (w 0x2b8443281c91d62 0x2c643288df0392 0x8c00d80d3007a 0xf447440d38d96) (w 0x34c01189c301d3 0x42e100835081a7 0x8c069830b11a5 0x263401a833e81a7)) (q (w 0x1cc4106813b1cca 0x47e17c80358b52 0x2f92099c0230036 0x32b435786d113e6) (w 0x175c5f985ff0fca 0x1c9c61180c1000e 0x57c01281a4826b 0xc1209cc3530176))) (q (q (w 0x267c3088bab0862 0x331c09a85ff0a12 0x121443a82bf0bae 0x2b841a980bb000e) (w 0xd4c05d81ad0a7a 0x184c0d68134828b 0x4cc00d8485028a 0x331a09ac0d30046)) (q (w 0x32b43f088030bd6 0x130c26386830d0a 0x121409a8727000e 0x157209ac0d30036) (w 0x1b6c36b85330532 0xf4c1ea8be50d5e 0x18544d982f10182 0x142c28a4145838a)))))) (q (q (q (q (q (w 0x1f142f384550d62 0x1bf42b585db0b46 0x2a42c185850ace 0x201c08d8121004e) (w 0x57c0ac81a50efe 0x6b400780c117e6 0x1cc40038485028a 0x254c43983530176)) (q (w 0x1ac06c40a98e4e 0xedc18c8c250f5e 0x71430a82751c9a 0x184c24183530176) (w 0x9c0ca40d98e4e 0x3c0af81a50272 0x21cc1a980bb090a 0x21cc05480d9035a))) (q (q (w 0x34c00d813512a6 0x14f443b40a98266 0x4cc054895112c2 0x2a606983530176) (w 0x25617c80950485 0x270c4b3811f0231 0x14f206cc3530176 0x255a08fc3530176)) (q (w 0x6c05480d91386 0xd2054c0d30046 0x2f443a440359176 0x17342e7899f0a26) (w 0x4d621e8da081b3 0x23d429e803510cd 0xd4c05d80a911f6 0xd6011801b01a6)))) (q (q (q (w 0x1b4418e83090811 0x16fc65680f10e06 0x17fc3f2856b0b7a 0xe42eb8bf317d2) (w 0xbe448489491846 0x184c09a8bf50906 0x304438e803b128a 0x250c0e180071286)) (q (w 0x2a624280071822 0x2424069c9490a79 0x2fd40548871000e 0x251c011801b1972) (w 0xd432880071286 0x3c42de899e8153 0x175c2ff888517de 0x24244a48c230072))) (q (q (w 0x251430982f91286 0x251c32880070076 0x250c01181c3000e 0xd4054894d1822) (w 0x47c5fa4135800e 0x1c4a6894912d6 0x250c054813510e2 0xd60038023006a)) (q (w 0x21e01189c3010d 0x17340cd40a9806a 0x1ac01380d50b0a 0x2fcc090811d0ec2) (w 0x40c0608da902be 0x25241c28bf50376 0x1b2c00388711212 0x7341aa83d0804f))))) (q (q (q (q (w 0x24c013894d0de6 0x1c01a80a91822 0x2ac2013c0230036 0x1ac461186d50c22) (w 0xba405140358a56 0x27fc5458bcf033e 0x840ce406b8386 0x32ca010c15f034a)) (q (w 0x3cc07f834f063a 0xefc1db802101e2 0x2fcc3bc806b0766 0x17ec2e081c30182) (w 0xcc01a8be90ba2 0x36c04a886f13fe 0x241449e8485057e 0x1c740e189410e46))) (q (q (w 0x57c09c86d88043 0x21bc0198275178e 0x9fc5f987d90266 0xf446d80211272) (w 0x8c00d84850e3a 0x1cc43918905127a 0x24dc0e1893b1282 0x270c043802711e2)) (q (w 0x70c58a40218046 0x2fa44ba88da806b 0x70c04189ff006a 0x24f44788023126e) (w 0x25040108935120a 0x265a041c0271276 0x20c2d581d30262 0x6c011809d05f2)))) (q (q (q (w 0x6ec092814c8107 0x21c1c288da810f 0x8c4a0808310de 0x24ec482893d11e2) (w 0x20e0138021126a 0x146c14884e9172d 0x3222049c9051836 0x16402f898f00ae)) (q (w 0xd2c009809d05f2 0x184c611809303d6 0xd438e81470e1e 0x24ec39183a10386) (w 0x27408586cb126a 0x6c041820305f2 0x9c49b88f10046 0x17c1a540138042))) (q (q (w 0x36c28d405780b2 0x7f4218805703d6 0x4c2ad85ab1a52 0x20c10180271276) (w 0x8c17c801b013a 0xb9a009c02312ea 0x78c6ed8469158a 0x3fc5e3861f02ba)) (q (w 0x11940dd8da901e6 0x23c424288db024a 0x32e449a8905127a 0x24ec010801310de) (w 0x4fa009c01b004e 0x6c0098163013a 0x21442eb80d08043 0x1b345fa80b303b6)))))))) (q (q (q (q (q (q (q (w 0x58c27d80070042 0x69c02040218026 0x860098021000e 0x7da011cb470025) (w 0x21d42eb86130c86 0x21c2013c31f10f2 0x8405d800701a6 0x250a010c02317ea)) (q (w 0x860118021000e 0x8400381550081 0x4a010c0130036 0x238a010c02117d6) (w 0x1782020c7230e4e 0x15e09e89a510c6 0x20202fc53d10e1 0x2e7a008c7330022))) (q (q (w 0xcac1b882171456 0x205a040c73307ca 0x24e4378083824a 0x279420b82ad0fb9) (w 0x2560b183e903a2 0x20c49a40a98026 0x24dc054886f168e 0x2a601080838026)) (q (w 0x4c0548beb11b5 0x841fa82710042 0x4c02b80a98026 0x27fc57c804680af) (w 0x49423281bd075a 0x24f449b8057126a 0x21bc27d893b120a 0x8400980a900a6)))) (q (q (q (w 0x4c1fa88db04e2 0x20449c40478042 0x2a416880470022 0x4600980211276) (w 0xfd443289bd13c9 0x8600980110562 0x1a740b381710c69 0x542ba8269040a)) (q (w 0x80c158887f0a82 0x28741b140478e62 0x2640f58217139e 0xc7c04e85a902ce) (w 0x21cc013887680af 0xac4101804700ae 0xdca023c0410176 0x1d3c15083d30682))) (q (q (w 0x21fc2a0801504d2 0x9c39882030562 0x11c0b1887310ee 0x4c008801b0042) (w 0x1b2c1fa80610176 0x922010c0130022 0x8fc0b382670116 0x2fd2013c2b10406)) (q (w 0xdc2b486ab0546 0x10401081090046 0x1b2c00983f50176 0x2d0402d40218022) (w 0x8400880238e66 0x5c11140218026 0x6c01082451972 0x236a00bc0130022))))) (q (q (q (q (w 0xfd413880170106 0x4401180170026 0x8d401340178026 0x2fac16882b1065e) (w 0x4c008801708e6 0x7a407240118036 0x297c0888b59031a 0x234c47488df11c2)) (q (w 0x4e05d88d911ca 0x2b842fe80d90bfd 0x22d42eb8212802f 0x861c7801b821e) (w 0x82011c7130051 0x4e15a8013056a 0xffc5d5807f1731 0x175c31885f70862))) (q (q (w 0x1abc74e86d50d1e 0x1c6c18783a1112e 0x14d430b86190c7a 0x161c05d8d4b11de) (w 0x4e0088013003a 0x740098d4b11fd 0x4e00e838f0036 0x4e0098c110142)) (q (w 0x50416e8313022d 0xad430b8283046e 0x50416e89b08037 0x8dc45a88730043) (w 0x38dc18140278022 0x50400d8a0d11ee 0x23d443389bb0a6a 0x1cbc01388ef11fe)))) (q (q (q (w 0x44009823706a6 0x1cbc11b8ab48037 0x1c5c2cb40278022 0x1c6c1878a030312) (w 0xad448988930c2e 0x21242ce4041846e 0x53c2d9802718a2 0x8dc1a9872f0036)) (q (w 0x2caa009c0110026 0x13c608401b85ba 0x352c43240138026 0x4c0088277004f) (w 0x352c0a7817e808f 0x6fc05b4047808e 0x9dc1e9882910ce 0x1cbc0238baf096e))) (q (q (w 0x2fd2009c0130022 0x4e65c8013016a 0xcd4161820b0361 0xc3c00a82870aea) (w 0x185c16384a30e36 0x34843db82330472 0x11e163872f0c2e 0x353c15289f90d9d)) (q (w 0x11c4163809d0b52 0x33d2013c02700af 0x160c6a081670c42 0x3d42b6871303d6) (w 0x11408d8b790b46 0x4440af815900c6 0x23a446f88e10392 0x2ec2388587058e)))))) (q (q (q (q (q (w 0x26c0ee405b8212 0x2c243d7406180c6 0x2b941eb83f900ea 0x1640b3821705aa) (w 0x273c14981eb00c2 0xb1c2c9805b12e6 0x11c1c880270212 0x12fa013c0570e5e)) (q (w 0x16611b83070e2a 0x9e23882c7004e 0x219c47d88eb0209 0x9c47a805900ae) (w 0x4400982c708e2 0x9c608804f004f 0x15dc258842c804f 0x11c4551859b0f7a))) (q (q (w 0x29c027c5a50b92 0x9c0088013058e 0xb1c013804f1822 0x42009c0110026) (w 0x282a009c0131806 0xb6425b87ef0032 0x447218012804f 0x4c01e82a68027)) (q (w 0xf405888d2809f 0x13c02b801301d2 0x8dc062404f8022 0x13a02dc32b05ea) (w 0xaea027c011180a 0x185c15a80db0476 0x175c70b40618e3a 0x1d6495895f0a6a)))) (q (q (q (w 0x2fa42de813b1b11 0x1fe2ff8ae10a12 0x1bac42681c3198e 0xcec05d81eb0bae) (w 0x1c74019807502d2 0x13c1a982f900c2 0x20600880570026 0x20e29a84370955)) (q (w 0x1f8c143832d0691 0x20c426828f05a6 0x20e38e826505aa 0x8cc16187e3040d) (w 0x20403b80830472 0x1c740b4872f0066 0x4c17c806100ea 0x203bc01100ae))) (q (q (w 0x70c2ec857f1946 0x20649984370bae 0x1dc389864b0051 0x161c31e80750102) (w 0x15c030833b0176 0x4c027835305f2 0x368c4cf40778022 0x175c2fb8a4d07fe)) (q (w 0x23dc52285351756 0x161c03b88ff11de 0x15c030833b0176 0x4c027835305f2) (w 0x116c53b40778022 0x2f345f486d30ec2 0x64462085d30812 0x18a408680fb0332))))) (q (q (q (q (w 0xd4c05d8ad10dd6 0x6444da4083886e 0xd4c05d8be90002 0x22e2ed85d3086e) (w 0x9740fd865d00f5 0x255422d850f0d26 0xa34294802514ee 0x368c000407b886e)) (q (w 0x20c03d808b149a 0x255c494894f086e 0x18f403b808b91ea 0xcec0a780bb0b0e) (w 0xd4c17c805700c2 0x1de0088013009e 0x273410381290585 0xbe432b865b0472))) (q (q (w 0x29dc22a80230e3a 0x44009872f0a6a 0x331c04b807e8047 0x8c093884d0386) (w 0x18f403a80810066 0xcec38e80bb0b0e 0xd4c17c805700c2 0x2011c0110026)) (q (w 0x29342fb8da307fe 0x23dc52285350bae 0x18f401188ff11de 0x18419d80bb0b0e) (w 0x4c1a982f900ae 0xcec03b808b0022 0x53c17c805700c2 0x161c00980110c7a)))) (q (q (q (w 0x8e02783530176 0x21d4030c1c90481 0x1d619d892b12be 0x1bac6d1807b0001) (w 0x621b8b51149a 0x4b403bc71d0711 0xcec03dc3530176 0x1e4c264407f856a)) (q (w 0x7245d58ca304f6 0x206499887d086e 0xd4c05d807500fe 0x1fe38e82b50676) (w 0x1fc045c53d02f5 0xad419d83530176 0x21cc05c894e80ff 0x1fc04cc8f51252))) (q (q (w 0x1fe15a83530176 0x15d40c1893f050d 0xc3c5578a310d9e 0x1c74397861701b6) (w 0xcec03d8080813b 0x1c741a980bb00ea 0x1ee47d808a80eb 0x2641a980bb00ea)) (q (w 0x1fc1a980bb013a 0x44009804f0046 0x256c29e887480eb 0x33f203fc3530176) (w 0x14f441e85d70136 0x2061a980bb0862 0x175c663856317d1 0x22e57083530176))))))) (q (q (q (q (q (q (w 0xb1c0e180811756 0x4438e803308e2 0x4c027802300ea 0x10c404d84ae8103) (w 0x2fb45fb88590a4a 0xb1c019807f0102 0x11c009871d08e2 0x13c011801100ea)) (q (w 0x1fc4b3811880ff 0x8c02783530176 0x13c1a980bb00f6 0x7a03dc0130046) (w 0x168c3b082390aee 0x46c090811d12da 0x3c0608bf302b2 0x23d44ab8873035a))) (q (q (w 0x2ec397807b12a6 0xb1c011804f06a6 0x3014008807508e2 0x175c000401f8022) (w 0x253447989491212 0xec03088708003 0x25344938001128a 0x1c479871d1292)) (q (w 0x81c09484cc8003 0x11bc06387e30d9e 0x16d42de80f1127e 0x70c068808b10a2) (w 0x253417c80390bae 0x16c5fa871d1292 0x2fd4000805f11e6 0x1c484894900b6)))) (q (q (q (w 0x7c00980110c7a 0x1e3a000c01f0d9a 0x600880010026 0x200fc32b044d) (w 0xcec29e40238eda 0x77c05d82090046 0x4c000801f00a6 0x29746d2403b8022)) (q (w 0xadc00a80f1036e 0x11cc38e81371392 0x1cbc1048023027a 0x44238801305a2) (w 0x300c1a680010076 0x2fd2011c0110002 0x2ec003820901a6 0x440098001003e))) (q (q (w 0x601186cd0046 0x1cbc38e84b70245 0x2140a48ed2803f 0x42011c47b0472) (w 0x60008013003e 0x18c426f820b089d 0xb7c347855d0c66 0x1abc0658ddf0daa)) (q (w 0xe8414388970732 0x249418f8535127e 0x1c6c023830f11b6 0x186430b82b50082) (w 0x23c44a089370022 0x8dc01040138002 0x2ad443740218022 0x4439782370042))))) (q (q (q (q (w 0x2d3c1ff40218002 0x16dc4cf87b50ae6 0x289c10883d501f2 0x336c06085ff0bb2) (w 0x70c1de8b911a8e 0xc7c0cb87270a6a 0x24f4492802111b6 0x161c4a08937120a)) (q (w 0x447880131272 0x11c416380588027 0x21bc0a180110026 0x23c4008801300ae) (w 0x8dc00d40138002 0x17942fe401b8022 0xd44ff8be90a56 0xd646d80218386))) (q (q (w 0x4431e83390036 0x24d44a08905127a 0x447889370026 0x4a00dcb470027) (w 0x28bc49a4013812a 0x400880130036 0x19a009c0111806 0x1600289251356)) (q (w 0x17b40088277126a 0x40098cb911b6 0x236c0098271017e 0xf4009c0011972) (w 0x8c487816c8037 0x213c04b813b039e 0x4c17c871d0066 0x24dc00089410022)))) (q (q (q (w 0x201463640238002 0x1a3c36a85130d6e 0x1f8c5bd874905be 0x2d4466d85cd127e) (w 0x2504008863d0a6a 0x8c43781c90b0e 0x4c38e8001126e 0x267c27b808c8077)) (q (w 0x17ec292852b095e 0x1aa01ec5cd0bfe 0x1b542f78b730b82 0x225c3da86af17ce) (w 0x2b8c17483d307aa 0x1060e480c11516 0x12bc2da84f90029 0x31b2023c52516e6))) (q (q (w 0x11c2ff86d50a26 0xefc1db87b517ce 0xf43a4868f0082 0x27fc5f98779100e) (w 0x24fc237809b0fc6 0x11c40608033109e 0x1c7401d8925058e 0x4c482893d0022)) (q (w 0x6c46d85871282 0x24dc011886f0392 0x6e00082950002 0x2504482893d0041) (w 0x16c46d8935126e 0x400d80110026 0x6c4d788f08037 0x6e00080110e5e)))))) (q (q (q (q (q (w 0x1c7425b80cd134d 0x6c4a080130022 0x400d82710002 0x600880130f1e) (w 0xa041f7878d0e79 0x2f9461d820e8023 0x15ea009c36f13d2 0x44009401b8442)) (q (w 0x22d40b940118602 0x4e6a580070056 0x863988e091c39 0x8b41c585a90021) (w 0x345c1f881b70d5e 0x2d1c62888d306fa 0x4600080130e46 0x44011cb4711f1))) (q (q (w 0x37c47940118026 0x44692802e8057 0x400980070056 0x4c003802b168e) (w 0x115414240118002 0x3f4666402f8b36 0xf61a688f48077 0x79a008c0110026)) (q (w 0x174357836b058a 0x169c398874b025e 0x5fc46940138022 0x845a380131972) (w 0x46c01740138002 0xef47184041967a 0x352c011404787a6 0x4e0098cb911c6)))) (q (q (q (w 0xe0a023c0470e9d 0x9144798d4b0026 0x4600880070026 0x2382009c9d917b1) (w 0x400e876d03e6 0x174c5cc401d91be 0x43c75685f9143e 0x235436b84e50a52)) (q (w 0x38c41e988970d5e 0x441de82ed1a4a 0x22d4494404f8002 0x175c10d404f809e) (w 0xee44b8858480af 0x15c08785d703e6 0x1b6c36a8e9d05b6 0x23bc29a8d170d5e))) (q (q (w 0x2fac000804f11ea 0x3a4436b404f803a 0x15e357881511aa 0x740a0862d009d) (w 0x239c485401d8022 0x1666a5801c809f 0x31dc24d856f15c9 0x16e1dc8c4d0a6a)) (q (w 0x2d1c09d862d11dd 0x273c01d81f100b6 0x43c2eb85f90fee 0x740008d250022) (w 0x7602c803d00b2 0x31bc4d8871704dd 0xc04628805987e2 0x4445a8b4711a6))))) (q (q (q (q (w 0x23b202dc01d0002 0x1fbc3b6894f068a 0x16202ec0010022 0x4402e83010296) (w 0x277c43988df0002 0x352c02cc01d00b6 0x16c5a3805080b7 0x7602c801d1a4a)) (q (w 0x16400e8d4b0079 0x23a46a582cc803b 0x23a200ec01d0eea 0x92c48a40518a7a) (w 0x7413b801080b3 0x38c444086d680b7 0x154013405d85da 0x1c6c02e86e715aa))) (q (q (w 0x48c35783d30156 0x12dc7278baf0032 0x400e80110e5e 0xc54499402780b6) (w 0x48c43e80ab0e36 0x1cbc25b82770032 0x44000801d004e 0x185c33184a28033)) (q (w 0x250c45a802a803b 0x9e00080070032 0x914479872f008d 0x9c0088001000e) (w 0x4600c83670032 0x4ec0e78e2f09d5 0x1cc446f8033108a 0x417680110e3a)))) (q (q (q (w 0x6dc1e984ea8033 0x2132013cb6d1c62 0xfe42758241039e 0x9f43e8402b87a6) (w 0x1cc470c821f050a 0x9c0158e2c808f 0x32e400c87310276 0x4019877105da)) (q (w 0x2312015c0110e3a 0x15dc2168857022a 0x4ec4c68b65005e 0x1c74019802b0b52) (w 0x40088cb90032 0x11c4e987d48057 0xbc1d989ad0916 0x386409d8285004e))) (q (q (w 0x161c00c802b12a2 0xbb465c871d0e62 0x2dea00cc0110002 0x1f8c46c85350386) (w 0x237c09d893f0c5a 0x41768cb90e3a 0x1dc403b40278022 0x440008019004e)) (q (w 0x16f43ec87f28057 0x22c5de89ff1756 0x430c81c3198e 0x31dc6f786d6808f) (w 0x29bc07d825300b7 0x14245d585bd076e 0x3b340608b6d002e 0x24ac0e18cc70116))))))))) (q (q (q (q (q (q (q (w 0x18b43f1802b008e 0x342c3813b127e 0xbb43b8871d029e 0x64013863d0002) (w 0x15c5f2402b8022 0x101c76683d30c92 0x5f4076404785da 0xa242e38287047a)) (q (w 0x1394347855d0e92 0x1abc05688d50dae 0xf5c5f281b50366 0xbb438e83d307aa) (w 0xd7a02bc6190fc6 0x3334380843918ee 0xefc0c985810b0a 0xbb47188a43076e))) (q (q (w 0x148402b405d8e4e 0x73c023805d07a6 0x186430b82ef10a6 0x1dc438e814f001a) (w 0x18b4494893f004e 0x4400c802b0276 0x315c03440478002 0xbb45b68407009a)) (q (w 0x20c0fa81ef086e 0x1a407d8c56809b 0x7bc0fa804d00ba 0x11c4a784370106) (w 0xac09d862d1252 0xbb43b88019004e 0x66000814f001a 0xd740c283d3020d)))) (q (q (q (w 0x3bc47b4027843e 0x95c3f188870c7e 0x13ac1e983f30742 0x23bc0db87170e26) (w 0x16a41c5802905f6 0xa1413e802f08aa 0x1c8c194821f0276 0x1c740a7873111f2)) (q (w 0x14c00c88f50002 0x11ec014402b8022 0x44c3ab80ed0ace 0xa1a023c0f1022a) (w 0x5bc23a85950306 0x29ac24780630862 0x14d438e873108aa 0x9b40058250809b))) (q (q (w 0x1c5c2bb824d0556 0x23d430b804d0052 0x2e02988ef0276 0xcdc22a85670061) (w 0x2c47b8a77149a 0x175c0e08847008e 0x23bc29a8017036e 0x4ec49f862d0fc6)) (q (w 0x40a7800d0b0e 0x1c7401588fb11ea 0x4402980190e62 0x18841ec8a548017) (w 0x15745d585bd0bea 0x35c36482af13b6 0x1abc36b868f0e92 0xecc1db83d317ca))))) (q (q (q (q (w 0x2db476684070a12 0x331c4ff8cab0bfe 0xbb400585d70386 0x4438e80010ee2) (w 0x2da413e8b78801b 0x1d242e68ccd0b02 0x2f9435786d70d1e 0xecc1db83d300ca)) (q (w 0x2db4766840702be 0x6ec0818da916ea 0x34486895110e6 0xbb400587310b0e) (w 0x4438e80010ee2 0x2a1466e85fe801b 0x175c0de89ff0206 0x161c06e876d11f6))) (q (q (w 0x2c008800d02f6 0x36006803d0002 0x3ec12a897d04b5 0x7406e88750c42) (w 0x16f400a802d1482 0x32ac4cf85b51756 0x1a3c3a485cd0bf6 0x14ac35786c30dae)) (q (w 0xf4c5bd88970a6a 0x2db457084070766 0xbb4006800b0b0e 0x1c7400080330ee2) (w 0x5e00581ad0022 0x2ec3b688fb0209 0x5c0bd822901ba 0x2c2c380110002)))) (q (q (q (w 0x159c5b84017801a 0x2f542c0811b1252 0x1d242e6800f02b2 0x225c35786d70d1e) (w 0xf4c5b683b30e62 0x6b443982ed080e 0x1c74006800b0002 0x5c01e80170022)) (q (w 0x3600f80128017 0x3e017811b004d 0x32009c13b005d 0x74c008800b0b4e) (w 0xfa4067400d8016 0x56c0dd811b11a6 0x23644bc807917aa 0x4075815510ca))) (q (q (w 0x2c00f800d0016 0x17452540178022 0xb94496896111f2 0xd4c05d8baf07a6) (w 0x402a80198e4e 0x2c0aa800b002e 0x5e008800b003e 0x6dc43382ed1025)) (q (w 0x6415c8c18803b 0x3400b801d036e 0x2c008801f0002 0x3600b800b03b2) (w 0x2c008801f02a9 0x32e4474400b801a 0xfdc0cf400d8016 0x121c00d80a304f2)))))) (q (q (q (q (q (w 0xbc2d489331b7a 0x1d843e285c10276 0x15fc07d810d09c2 0x14243bc827d0eae) (w 0x331c7668bbd0bfe 0x259410f85d70386 0x255c4b389210e62 0xb5c730401791fe)) (q (w 0x8742bd83b71b62 0x3ec0518761033e 0x17045268439091a 0x5d42b58bab0b7a) (w 0x24844998dbd0f26 0x17fc66385091d9a 0x70c5de87790bae 0x1124367401992ce))) (q (q (w 0xa94048873f1a9e 0x149400c85a908e2 0x5c2eb81c30bfe 0x344ab85870022) (w 0x464000800b11fe 0x255c4b38921001a 0x2714028400d8016 0x255c006805310fa)) (q (w 0x2c4b389210022 0x4e2d38012801b 0x5e60780f717a9 0x4aa007c5a5001d) (w 0x2ae4118801707fa 0x4c43e800f1266 0x259c4908965043e 0x4447f801f0e4e)))) (q (q (q (w 0x32e4474800d0002 0x2e00584fb0016 0x1c006ccb911b9 0x124597400f8016) (w 0x1dbc3ec807d0886 0x22c5de82411756 0x9410f81c313fe 0x25241ec82ed1c32)) (q (w 0x1c7400389430066 0x252448480110a7a 0x3c003800b1286 0x38402f40138002) (w 0x444a38013002f 0x2c4a189491212 0x110a009c00f000e 0x9ac44480fb00b6))) (q (q (w 0x16f43ec83b70a6a 0x2db42ff84071756 0x27fc0458ecd177a 0xe44b485d70386) (w 0x1c4a189491212 0x3c005801105da 0x5c009863d0002 0x24240088943001e)) (q (w 0x4e00580071292 0x1d0c3478b6b0ea1 0x102420383b307a6 0x139414b855c802f) (w 0x1b6c36b8c0d07b2 0x1d4439786af0f8e 0xf4c1ea83d70e9e 0x29200cc00105da))))) (q (q (q (q (w 0x6402e8927135a 0x2424008871d002e 0x3c0e985ed1292 0x4c12288f305da) (w 0x21c4000800b000e 0xfaa008c0070016 0x4400082ed0032 0x4c12288f3001e)) (q (w 0x2c1b3800b000e 0x250463a89368017 0x3e1de80010016 0x23c2008c00b1549) (w 0xbb44f7401397d6 0x70c00580011282 0x14d43168924802f 0xecc1e98b7b09d6))) (q (q (w 0x4ec3988b6d080e 0xbb4019884f039e 0x70c00580011282 0x2c49b80170e3a) (w 0x37463e8158802f 0x15743d7861916c6 0x1b5c46a82990a62 0x2df43a9806d0d5e)) (q (w 0x101c1e983d507ae 0x5c43781c91516 0x1cc42c38905127a 0xbb449b80110e4e) (w 0x5e000800b1282 0x1c9c18f80711085 0x2c00b82948033 0x54c3ca8db0802f)))) (q (q (q (w 0x16200dcc5d013e 0x169c020893b1c86 0x4005801706a6 0x9c200ec0110e4e) (w 0x21bc00880171ab6 0x24ea00ec00b003a 0x7c35783d304ae 0x1c9c0058e4f175e)) (q (w 0x7400b80010022 0x23c40e8840c8023 0x5e00588db001e 0xfc36b85310d2d) (w 0x17d419c82bd04fe 0x1cc1dd83b5103a 0xbb472f81c91516 0x21bc3928905127a))) (q (q (w 0x24d449b80170026 0x236c00089410022 0xd0c36d40178016 0x25044278b370a76) (w 0x760058001126e 0x24ea00fc08f0621 0x46c4c78b3d0362 0x24e438d8d590f62)) (q (w 0x249400c878503d6 0x23c400e81db003e 0x154c482893d001e 0x1c940008017063e) (w 0x24c008800b126a 0x2c49b8935002e 0xd44ba800f8022 0x24dc49a8905127a))))))) (q (q (q (q (q (q (w 0x44007805311e2 0x1ba00bc00b1282 0x24d4482893d0392 0x4400b886f126e) (w 0x7600580011282 0x1b22009c00b0026 0x35c17f8e751036 0x11cc1f481d50832)) (q (w 0x213c00e88f1134a 0x24d400988db0ef6 0x5c437800f126e 0x3e000800b0022) (w 0x24d465c800511b5 0x2c00785ed0022 0xce41f18aa4800b 0x21bc0008011126a))) (q (q (w 0x2e6a009c00b000a 0x12c3e3874f010e 0x2db420383b307a6 0x21bc009871d0376) (w 0x24d4482893d000a 0x3c13882ed0022 0x16000800b1282 0x160c6f685d50885)) (q (w 0x3f42b6803b0646 0x2ebc5fa40038006 0xc32005c00512d6 0x2c1de83f51c92) (w 0x30a401b400b87a6 0x372007c0070d96 0x2d1c614401186ca 0x1b2c003800b006e)))) (q (q (q (w 0x144c4c2400b800a 0x313c24684890bfa 0xec1fc80030b06 0x9cc02787d30ada) (w 0x19243d787b50842 0x1142bc825503da 0x2ec70c8b3d043e 0xf5c1ea872706a6)) (q (w 0x36ca001c31f1dd6 0x3a3423340138c92 0x2ddc3098b2f192e 0x129200bc21f181a) (w 0xc7c59e800303da 0xf5c1ea83530176 0x386410f8255004a 0x2efc00940038e4e))) (q (q (w 0x4e1eb83d50f56 0xc00982931c91 0x386410f8255004a 0x1b2c00380af1292) (w 0x2c00083d3000a 0x2ebc01b40039766 0xf4c00286cb000e 0x250a001c0030017)) (q (w 0xc009c007175e 0x2ecc006400387a6 0x303405e400d800e 0x1d4435786b90f8e) (w 0x400283d3175e 0xe0018007001a 0x360018e2d05c5 0x1200ec0031c59))))) (q (q (q (q (w 0x34007c3e9001e 0x6bc002400d975e 0x8a00ec01d0002 0x1460180011c3a) (w 0x82417288f8803f 0x1439380010022 0x1c002801f180a 0x7400680030023)) (q (w 0x8e70e89d6803f 0x7400f88f50666 0x1b2c0008baf001a 0x250a006c003000a) (w 0x1b2c00680371c5a 0x360038003000a 0xda007c00f175d 0x1c00286cb0022))) (q (q (w 0x10041d981008023 0x760068003000a 0x1406181bb10e1 0x3400e8007080e) (w 0x1b9c1b040038006 0x300c48e8d310352 0xdc06480430202 0x1400386cb003b)) (q (w 0x34001801f8002 0x3660180048007 0x417b88b51385 0x3e00783f5000a) (w 0xdc00288b512d5 0x250c00380050d96 0x3e003800f17ea 0x146a5836101cd)))) (q (q (q (w 0x2ebc1c68c34804b 0x1c393802112b2 0x944e180278002 0xf4c68d4025800a) (w 0xecc6a587e31722 0x3242014c00501ce 0x1ad4746882104c6 0x1a24606861301ba)) (q (w 0x87c014894516ee 0xbdc01289471292 0x1b2c1fa82d705c2 0xd4c05d8003000a) (w 0x1c000800f0e4e 0x3c0058010804b 0xf4c011400b804a 0x2c4a882f70026))) (q (q (w 0x34000800f000a 0x360c388e08017 0x3e76d82250009 0x34007896b0009) (w 0x2f400580050e62 0x360058007000a 0x400283a91385 0x2a006c383001a)) (q (w 0x1c72006c00d003e 0x10c071891d004e 0x300c006800b000a 0x10f466b400f800a) (w 0x1a8c3e3801702d6 0x243ae8561124e 0x3c4a480d5053a 0xb5436582eb05ae)))))) (q (q (q (q (w 0x2c00280070006 0x400e800d0002 0x2c00380050d96 0x95a003caa50007) (w 0x393c5d786af07a6 0x24ec00380010e46 0x19b404440098006 0x1400086891272)) (q (w 0x52005c003127a 0xcb41d889ed0302 0x1b1c3f183a106aa 0x249400586f30e3a) (w 0x24ec002882b011e 0x2449a8001000e 0x1416480098006 0x1342005c00311b6))) (q (q (w 0x144bf83d3077a 0x400587270012 0x2600480050f1e 0x24e469e8aad1239) (w 0x470e868907a6 0x2e001893d000a 0x1bcc0e683551559 0x2e00180050016)) (q (w 0xc0058c031275 0x1e00380050012 0x23c4000802100a5 0x232a004c003000e) (w 0x1864193801b0efa 0x21bc01080dd0792 0x161c39882690012 0x1c4788005120a)))) (q (q (q (w 0x26000821f0006 0x6040f587a9050d 0x6cc382870d0032 0x74400a874f1a36) (w 0x46c154866d16a6 0x1a2459e83d31272 0x241449e80531c3a 0xc00388f1000a)) (q (w 0x2e000821f0e46 0x21bc09283430309 0x23c2f989250016 0x32e446d8009126a) (w 0x400388f11276 0x23c2000c003126e 0x435c80071ce6 0x9c2000c003000a))) (w 0x8003000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h60 h64 h79 h81 h106 h111 h126 h127 h128 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080776 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3752,(R u1 Z3 1),(R u1 Z3 1)⟩,Z920,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2472⟩,⟨⟨Z165,Z3983,Z165,Z165⟩,(R u85 Z1060 85),Z1814,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u14 Z471 14),Z4079,(R u14 Z471 14),(R u14 Z471 14)⟩,Z1217,(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨(R u79 Z660 79),Z1425,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3422⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3820,(R u1 Z36 1),(R u1 Z36 1)⟩,Z946,(R u37 (R u1 Z1666 1) 37),Z2560⟩,⟨⟨Z247,Z4019,Z247,Z247⟩,(R u85 Z1106 85),Z1851,(R u126 Z2794 126)⟩,⟨⟨Z520,Z4095,Z520,Z520⟩,(R u57 Z1242 57),(R u101 Z2000 101),Z2999⟩,⟨(R (R u14 Z697 14) u142 142),(R u21 Z1458 21),(R Z2221 u111 111),Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3900,(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,Z1734,Z2613⟩,⟨⟨(R Z374 u136 136),Z4038,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u85 Z1156 85),(R u37 Z1879 37),(R u127 Z2841 127)⟩,⟨⟨Z548,(R Z4120 u106 106),Z548,Z548⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2034,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨(R u14 Z792 14),(R u14 Z1517 14),(R u37 Z2291 37),Z3557⟩⟩,⟨⟨⟨Z139,Z3922,Z139,Z139⟩,Z1031,Z1775,Z2674⟩,⟨⟨(R u65 Z434 65),Z4057,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1193,(R u37 Z1906 37),Z2888⟩,⟨⟨Z592,Z4148,Z592,Z592⟩,(R (R Z1364 u28 28) u155 155),Z2057,Z3325⟩,⟨Z823,Z1584,(R (R Z2377 u78 78) u106 106),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,Z924,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z176,Z3990,Z176,Z176⟩,Z1076,Z1822,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z475,Z4083,Z475,Z475⟩,Z1221,(R u37 Z1960 37),(R u121 Z2933 121)⟩,⟨(R u14 Z677 14),Z1432,Z2188,Z3428⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,Z957,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R Z4023 u106 106),(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u85 Z1110 85),Z1863,Z2798⟩,⟨⟨Z532,Z4105,Z532,Z532⟩,Z1256,Z2017,(R u57 Z3013 57)⟩,⟨(R u79 Z756 79),(R Z1470 u157 157),Z2258,Z3506⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3904,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z988 u81 81),Z1751,(R (R Z2619 u52 52) u179 179)⟩,⟨⟨Z400,Z4042,Z400,Z400⟩,(R u85 Z1167 85),(R u37 (R Z1888 u5 5) 37),Z2855⟩,⟨⟨(R u79 Z556 79),Z4127,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1336,Z2044,(R u126 (R Z3209 u125 125) 126)⟩,⟨Z796,Z1537,(R u101 Z2320 101),Z3608⟩⟩,⟨⟨⟨Z151,Z3926,Z151,Z151⟩,Z1038,Z1788,Z2680⟩,⟨⟨(R u65 Z446 65),Z4061,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1197,(R u37 Z1911 37),(R Z2907 u128 128)⟩,⟨⟨Z604,Z4155,Z604,Z604⟩,Z1379,(R u57 Z2067 57),Z3351⟩,⟨(R u21 (R u1 Z849 1) 21),(R u127 (R u79 Z1589 79) 127),(R (R Z2406 u15 15) u63 63),Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3773,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z929,Z1638,Z2488⟩,⟨⟨Z180,Z3999,Z180,Z180⟩,(R u21 Z1080 21),(R (R Z1840 u44 44) u164 164),Z2765⟩,⟨⟨Z479,Z4087,Z479,Z479⟩,Z1225,(R u37 Z1971 37),(R u121 Z2938 121)⟩,⟨(R u14 Z684 14),(R Z1443 u124 124),(R (R Z2194 u44 44) u171 171),Z3470⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,Z968,Z1712,Z2588⟩,⟨⟨(R u79 Z334 79),Z4027,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1130 21),Z1868,Z2812⟩,⟨⟨(R u79 Z539 79),Z4109,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u121 Z1274 121),Z2025,(R u127 (R u121 Z3037 121) 127)⟩,⟨(R (R u79 Z772 79) u111 111),(R Z1496 u125 125),(R (R Z2273 u106 106) u124 124),Z3522⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3908,(R u65 Z116 65),(R u65 Z116 65)⟩,Z995,(R Z1762 u106 106),Z2627⟩,⟨⟨Z404,Z4046,Z404,Z404⟩,(R u85 Z1171 85),(R u101 Z1892 101),Z2869⟩,⟨⟨Z566,Z4134,Z566,Z566⟩,Z1340,Z2049,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨(R u79 Z809 79),(R Z1547 u78 78),(R u14 Z2333 14),Z3613⟩⟩,⟨⟨⟨Z157,Z3930,Z157,Z157⟩,(R u21 Z1044 21),Z1799,Z2689⟩,⟨⟨Z459,(R Z4068 u106 106),Z459,Z459⟩,Z1202,(R u101 Z1933 101),(R Z2911 u128 128)⟩,⟨Z614,Z1389,(R u57 Z2080 57),Z3359⟩,⟨Z897,(R u127 (R u79 Z1598 79) 127),Z2439,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R u65 Z27 65),(R u65 Z27 65)⟩,Z941,(R Z1656 u128 128),Z2541⟩,⟨⟨Z185,Z4006,Z185,Z185⟩,(R u21 Z1085 21),Z1845,(R u126 Z2790 126)⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4091,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,Z1230,(R u101 Z1987 101),(R (R u121 Z2945 121) u125 125)⟩,⟨(R u14 Z690 14),Z1447,(R Z2217 u111 111),Z3491⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3871,(R u65 Z66 65),(R u65 Z66 65)⟩,Z972,Z1727,Z2592⟩,⟨⟨(R u79 Z344 79),Z4034,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1142 21),(R u37 Z1874 37),(R u127 Z2837 127)⟩,⟨⟨(R u79 Z544 79),(R Z4116 u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1305,Z2030,(R u121 Z3041 121)⟩,⟨(R u14 Z788 14),(R u14 Z1506 14),(R u37 Z2281 37),Z3546⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3912,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1771,Z2642⟩,⟨⟨(R u1 Z414 1),Z4053,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1188,(R u101 Z1898 101),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4141,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,Z1355,Z2053,Z3319⟩,⟨(R u79 Z813 79),(R (R Z1577 u15 15) u63 63),(R u14 Z2344 14),Z3639⟩⟩,⟨⟨⟨Z161,Z3934,Z161,Z161⟩,(R u21 Z1050 21),Z1809,(R Z2697 u124 124)⟩,⟨⟨(R u14 Z465 14),Z4072,(R u14 Z465 14),(R u14 Z465 14)⟩,Z1213,(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨Z618,Z1393,(R u121 Z2109 121),Z3378⟩,⟨Z903,Z1609,(R (R Z2457 u44 44) u176 176),Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3753,(R u1 Z5 1),(R u1 Z5 1)⟩,Z921,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2476⟩,⟨⟨Z172,Z3985,Z172,Z172⟩,(R u85 Z1062 85),Z1817,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u14 Z472 14),Z4080,(R u14 Z472 14),(R u14 Z472 14)⟩,Z1218,Z1957,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R (R Z669 u69 69) u78 78),Z1426,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3424⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,(R u1 Z37 1),(R u1 Z37 1)⟩,Z953,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z270 u5 5),Z4020,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1107 85),Z1852,Z2795⟩,⟨⟨Z521,Z4096,Z521,Z521⟩,(R u57 Z1245 57),(R Z2009 u111 111),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u79 Z751 79),(R u21 Z1461 21),(R Z2222 u111 111),Z3501⟩⟩,⟨⟨⟨Z88,Z3901,Z88,Z88⟩,(R Z983 u81 81),Z1735,(R (R Z2615 u52 52) u179 179)⟩,⟨⟨(R Z375 u136 136),(R Z4039 u106 106),(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1157 85),(R u37 Z1880 37),(R u127 Z2849 127)⟩,⟨⟨(R u79 Z551 79),Z4124,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1325,Z2035,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨(R u14 Z793 14),Z1527,(R u37 Z2296 37),Z3559⟩⟩,⟨⟨⟨Z141,Z3923,Z141,Z141⟩,Z1032,Z1782,Z2676⟩,⟨⟨(R u65 Z437 65),Z4058,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1194,(R u37 Z1907 37),Z2889⟩,⟨⟨Z597,Z4149,Z597,Z597⟩,(R (R Z1365 u28 28) u155 155),Z2058,Z3326⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1585 79),Z2383,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3757,(R u1 Z10 1),(R u1 Z10 1)⟩,Z925,Z1633,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z177,Z3993,Z177,Z177⟩,(R u21 Z1077 21),Z1825,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u14 Z476 14),Z4084,(R u14 Z476 14),(R u14 Z476 14)⟩,Z1222,(R u37 Z1961 37),(R u121 Z2934 121)⟩,⟨(R u14 Z678 14),Z1434,(R (R Z2191 u44 44) u171 171),Z3430⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,Z959,(R u101 (R u65 Z1698 65) 101),Z2574⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4024,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1111 85),Z1865,(R u126 Z2799 126)⟩,⟨⟨(R Z533 u15 15),Z4106,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u121 Z1265 121),Z2019,(R u57 Z3014 57)⟩,⟨(R u79 Z762 79),(R u85 Z1475 85),Z2267,Z3517⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3905,(R u1 Z102 1),(R u1 Z102 1)⟩,Z989,Z1754,Z2623⟩,⟨⟨Z401,Z4043,Z401,Z401⟩,(R u85 Z1168 85),(R u101 Z1889 101),Z2859⟩,⟨⟨(R u79 Z557 79),Z4128,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1337,Z2045,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨Z797,(R u126 Z1539 126),(R (R Z2325 u111 111) u125 125),Z3609⟩⟩,⟨⟨⟨Z152,Z3927,Z152,Z152⟩,Z1039,Z1791,Z2683⟩,⟨⟨(R u65 Z447 65),Z4065,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1199,(R u37 Z1912 37),Z2908⟩,⟨Z611,Z1381,(R u57 Z2070 57),Z3352⟩,⟨Z883,(R u127 Z1592 127),(R (R Z2408 u15 15) u63 63),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z930 u81 81),Z1653,(R u57 Z2490 57)⟩,⟨⟨Z181,Z4001,Z181,Z181⟩,(R u21 Z1081 21),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2766⟩,⟨⟨Z488,Z4088,Z488,Z488⟩,Z1226,(R u37 Z1972 37),(R u121 Z2942 121)⟩,⟨(R u14 Z687 14),(R Z1444 u124 124),(R (R Z2195 u44 44) u171 171),Z3471⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3867,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,Z1723,Z2589⟩,⟨⟨(R u79 Z335 79),Z4028,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1131 21),Z1869,Z2813⟩,⟨⟨Z541,Z4110,Z541,Z541⟩,(R u121 Z1277 121),Z2027,(R u127 (R u121 Z3038 121) 127)⟩,⟨(R (R u79 Z773 79) u111 111),Z1500,(R (R Z2275 u106 106) u124 124),Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3909,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1001,(R Z1763 u106 106),Z2630⟩,⟨⟨Z405,Z4050,Z405,Z405⟩,Z1180,(R u101 Z1894 101),Z2875⟩,⟨⟨Z567,Z4135,Z567,Z567⟩,Z1341,Z2050,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨(R u79 Z810 79),Z1553,(R u14 Z2336 14),Z3632⟩⟩,⟨⟨⟨Z158,Z3931,Z158,Z158⟩,(R u21 Z1046 21),Z1800,Z2692⟩,⟨⟨(R u14 Z460 14),Z4069,(R u14 Z460 14),(R u14 Z460 14)⟩,Z1203,(R u101 Z1934 101),(R u57 Z2920 57)⟩,⟨Z615,Z1390,Z2086,Z3372⟩,⟨Z898,(R u127 (R u79 Z1599 79) 127),Z2444,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,Z943,(R Z1657 u128 128),Z2547⟩,⟨⟨Z186,Z4009,Z186,Z186⟩,(R u85 Z1103 85),Z1848,Z2791⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,Z1232,(R u101 Z1988 101),(R u126 (R u121 Z2977 121) 126)⟩,⟨(R (R u14 Z692 14) u142 142),(R u21 Z1449 21),(R Z2218 u111 111),Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3872,(R u65 Z68 65),(R u65 Z68 65)⟩,Z979,Z1728,Z2593⟩,⟨⟨(R Z349 u69 69),Z4035,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1143 21),(R u37 Z1875 37),Z2838⟩,⟨⟨(R u79 Z545 79),(R Z4117 u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2031,(R u57 Z3124 57)⟩,⟨(R u14 Z789 14),Z1511,(R u37 Z2284 37),Z3547⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3913,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1772,Z2644⟩,⟨⟨(R u1 Z420 1),(R Z4054 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1189,(R u101 Z1901 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4142,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,Z1358,Z2054,Z3321⟩,⟨Z820,(R (R Z1579 u15 15) u63 63),(R u14 Z2347 14),Z3641⟩⟩,⟨⟨⟨Z162,Z3935,Z162,Z162⟩,(R u21 Z1052 21),Z1811,(R Z2698 u124 124)⟩,⟨⟨(R u14 Z466 14),Z4073,(R u14 Z466 14),(R u14 Z466 14)⟩,Z1214,(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨(R (R Z644 u5 5) u15 15),Z1421,(R Z2112 u106 106),Z3384⟩,⟨Z904,Z1614,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,Z922,(R (R Z1630 u64 64) u160 160),(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z173,Z3987,Z173,Z173⟩,(R u85 Z1066 85),Z1818,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z473,(R Z4081 u106 106),Z473,Z473⟩,Z1219,Z1958,(R u121 Z2930 121)⟩,⟨(R u14 Z672 14),Z1428,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3425⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3822,(R u1 Z38 1),(R u1 Z38 1)⟩,Z954,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z289,Z4021,Z289,Z289⟩,(R u85 Z1108 85),Z1854,(R u126 Z2796 126)⟩,⟨⟨Z522,(R Z4103 u106 106),Z522,Z522⟩,(R u57 Z1248 57),Z2011,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u79 Z752 79),(R u21 Z1462 21),Z2254,Z3503⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3902,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z984 u81 81),Z1737,(R (R Z2616 u52 52) u179 179)⟩,⟨⟨(R Z376 u136 136),Z4040,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1159 85),(R u37 Z1882 37),(R u127 Z2850 127)⟩,⟨⟨Z554,Z4125,Z554,Z554⟩,Z1331,Z2042,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨Z794,(R u126 Z1530 126),(R Z2299 u173 173),Z3560⟩⟩,⟨⟨⟨Z149,Z3924,Z149,Z149⟩,Z1036,Z1785,Z2677⟩,⟨⟨(R u65 Z441 65),Z4059,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1195,(R u37 Z1908 37),Z2901⟩,⟨⟨Z598,Z4150,Z598,Z598⟩,(R (R Z1366 u28 28) u155 155),Z2060,Z3327⟩,⟨(R u21 (R u1 Z842 1) 21),(R u127 Z1586 127),Z2387,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3765,(R u1 Z11 1),(R u1 Z11 1)⟩,Z926,Z1634,(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z178,(R Z3995 u106 106),Z178,Z178⟩,(R u21 Z1078 21),Z1831,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u14 Z477 14),Z4085,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1223,(R u37 Z1969 37),(R u121 Z2936 121)⟩,⟨(R u14 Z681 14),Z1437,(R (R Z2192 u44 44) u171 171),Z3445⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,Z962,(R u101 (R u65 Z1703 65) 101),Z2586⟩,⟨⟨(R u79 Z331 79),Z4025,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1112 85),Z1866,Z2802⟩,⟨⟨(R Z534 u15 15),Z4107,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u121 Z1268 121),Z2022,(R u57 Z3015 57)⟩,⟨(R u79 Z764 79),(R u85 Z1481 85),(R (R Z2270 u106 106) u124 124),Z3519⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3906,(R u1 Z103 1),(R u1 Z103 1)⟩,Z990,Z1757,Z2625⟩,⟨⟨Z402,Z4044,Z402,Z402⟩,(R u85 Z1169 85),(R u101 Z1890 101),Z2862⟩,⟨⟨Z558,Z4129,Z558,Z558⟩,Z1338,Z2046,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨(R Z802 u15 15),(R u126 Z1541 126),Z2329,Z3610⟩⟩,⟨⟨⟨Z155,Z3928,Z155,Z155⟩,Z1040,Z1796,Z2685⟩,⟨⟨(R u65 Z450 65),Z4066,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1200,(R u37 Z1913 37),(R Z2909 u128 128)⟩,⟨Z612,Z1384,(R u57 Z2074 57),Z3353⟩,⟨Z894,(R u127 (R u79 Z1595 79) 127),Z2435,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z932 u81 81),(R Z1654 u128 128),Z2511⟩,⟨⟨Z182,Z4003,Z182,Z182⟩,(R u21 Z1082 21),(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2777 u62 62)⟩,⟨⟨Z499,Z4089,Z499,Z499⟩,Z1227,(R Z1983 u167 167),(R u121 Z2943 121)⟩,⟨(R u14 Z688 14),(R Z1445 u124 124),Z2198,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,Z1724,Z2590⟩,⟨⟨Z336,Z4029,Z336,Z336⟩,(R u21 Z1133 21),Z1870,(R Z2830 u63 63)⟩,⟨⟨Z542,(R Z4114 u106 106),Z542,Z542⟩,(R u121 Z1280 121),Z2028,(R u121 Z3039 121)⟩,⟨(R (R u79 Z775 79) u111 111),Z1501,Z2276,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3910,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1765,Z2639⟩,⟨⟨Z406,Z4051,Z406,Z406⟩,Z1182,(R u101 Z1895 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z570,Z4136,Z570,Z570⟩,Z1352,Z2051,Z3317⟩,⟨(R u79 Z811 79),Z1554,Z2340,Z3633⟩⟩,⟨⟨⟨Z159,Z3932,Z159,Z159⟩,(R u21 Z1048 21),Z1801,(R Z2694 u124 124)⟩,⟨⟨Z462,Z4070,Z462,Z462⟩,Z1205,(R u101 Z1935 101),(R u57 Z2921 57)⟩,⟨Z616,Z1391,(R u121 Z2102 121),Z3373⟩,⟨Z899,Z1606,Z2450,Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3817,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z944,(R Z1658 u128 128),Z2548⟩,⟨⟨Z187,Z4017,Z187,Z187⟩,(R u85 Z1104 85),Z1849,Z2792⟩,⟨⟨Z515,Z4093,Z515,Z515⟩,Z1235,(R u101 Z1996 101),(R u126 (R u121 Z2979 121) 126)⟩,⟨(R (R u14 Z693 14) u142 142),(R u21 Z1452 21),(R Z2219 u111 111),Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3895,(R u65 Z69 65),(R u65 Z69 65)⟩,Z980,Z1729,Z2594⟩,⟨⟨Z353,Z4036,Z353,Z353⟩,(R u21 Z1144 21),(R u37 Z1876 37),Z2839⟩,⟨⟨Z546,(R Z4118 u106 106),Z546,Z546⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2032,(R (R Z3129 u62 62) u63 63)⟩,⟨(R u14 Z790 14),(R u14 Z1512 14),(R u37 Z2287 37),Z3548⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3914,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1024,Z1773,Z2645⟩,⟨⟨(R u1 Z421 1),Z4055,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1190,(R u101 (R Z1904 u69 69) 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4143,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R (R Z1362 u28 28) u155 155),Z2055,Z3322⟩,⟨Z821,Z1580,(R u126 Z2358 126),Z3642⟩⟩,⟨⟨⟨Z163,Z3936,Z163,Z163⟩,(R u21 Z1057 21),Z1812,(R Z2699 u124 124)⟩,⟨⟨Z469,Z4074,Z469,Z469⟩,Z1215,(R u101 Z1939 101),(R u57 Z2926 57)⟩,⟨(R u79 Z656 79),Z1422,Z2135,Z3385⟩,⟨Z906,Z1620,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3755,(R u1 Z7 1),(R u1 Z7 1)⟩,Z923,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2483 u111 111)⟩,⟨⟨Z175,Z3989,Z175,Z175⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1819,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z474,(R Z4082 u106 106),Z474,Z474⟩,Z1220,(R u37 Z1959 37),(R u121 Z2932 121)⟩,⟨(R u14 Z676 14),Z1431,Z2170,Z3427⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,Z956,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4022,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u85 Z1109 85),Z1859,(R u126 Z2797 126)⟩,⟨⟨Z528,Z4104,Z528,Z528⟩,(R u57 Z1251 57),Z2016,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u79 Z753 79),(R u21 Z1467 21),Z2256,Z3505⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3903,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z985 u81 81),Z1750,(R (R Z2618 u52 52) u179 179)⟩,⟨⟨(R Z377 u136 136),Z4041,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1166 85),(R u37 Z1885 37),(R u127 Z2852 127)⟩,⟨⟨(R u79 Z555 79),Z4126,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1335,Z2043,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨Z795,(R u126 Z1533 126),(R u101 Z2311 101),Z3606⟩⟩,⟨⟨⟨Z150,Z3925,Z150,Z150⟩,Z1037,Z1787,Z2679⟩,⟨⟨(R u65 Z443 65),Z4060,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1196,(R u37 Z1910 37),(R Z2906 u128 128)⟩,⟨⟨Z601,Z4154,Z601,Z601⟩,Z1372,Z2064,Z3328⟩,⟨(R u21 (R u1 Z847 1) 21),(R u127 Z1588 127),(R (R Z2405 u15 15) u63 63),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3767,(R u1 Z16 1),(R u1 Z16 1)⟩,Z927,Z1637,(R Z2487 u128 128)⟩,⟨⟨Z179,Z3997,Z179,Z179⟩,(R u21 Z1079 21),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2753⟩,⟨⟨(R u14 Z478 14),Z4086,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1224,(R u37 Z1970 37),(R u121 Z2937 121)⟩,⟨(R u14 Z683 14),(R Z1442 u124 124),(R (R Z2193 u44 44) u171 171),Z3446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3865,(R u1 Z45 1),(R u1 Z45 1)⟩,Z967,(R u101 (R u65 Z1704 65) 101),Z2587⟩,⟨⟨Z333,Z4026,Z333,Z333⟩,Z1129,Z1867,Z2806⟩,⟨⟨(R Z538 u15 15),Z4108,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u121 Z1271 121),Z2023,(R u127 (R u121 Z3036 121) 127)⟩,⟨(R u79 Z771 79),(R u85 Z1487 85),(R (R Z2272 u106 106) u124 124),Z3521⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3907 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,Z992,(R Z1760 u106 106),Z2626⟩,⟨⟨Z403,Z4045,Z403,Z403⟩,(R u85 Z1170 85),(R u101 Z1891 101),Z2863⟩,⟨⟨Z565,Z4133,Z565,Z565⟩,Z1339,Z2048,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨(R u79 Z808 79),(R u126 Z1544 126),Z2330,Z3612⟩⟩,⟨⟨⟨Z156,(R Z3929 u106 106),Z156,Z156⟩,Z1041,Z1797,Z2686⟩,⟨⟨Z455,Z4067,Z455,Z455⟩,Z1201,(R u101 Z1932 101),(R Z2910 u128 128)⟩,⟨Z613,Z1388,(R u57 Z2076 57),Z3357⟩,⟨Z896,(R u127 Z1597 127),Z2437,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,(R Z1655 u128 128),(R u121 Z2516 121)⟩,⟨⟨Z184,Z4005,Z184,Z184⟩,(R u21 Z1083 21),(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2778 u62 62)⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4090,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,Z1228,(R u101 Z1985 101),(R u121 Z2944 121)⟩,⟨(R u14 Z689 14),(R Z1446 u124 124),Z2211,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3870,(R u65 Z65 65),(R u65 Z65 65)⟩,Z971,Z1726,Z2591⟩,⟨⟨(R u79 Z343 79),Z4030,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1140 21),(R u37 Z1873 37),(R Z2832 u63 63)⟩,⟨⟨(R u79 Z543 79),(R Z4115 u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,Z1288,Z2029,(R u121 Z3040 121)⟩,⟨Z777,(R u14 Z1503 14),(R u37 Z2278 37),Z3545⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3911,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1770,Z2641⟩,⟨⟨(R u1 Z408 1),Z4052,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1187,(R u101 Z1896 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z576,Z4137,Z576,Z576⟩,Z1353,Z2052,Z3318⟩,⟨(R u79 Z812 79),Z1558,(R u14 Z2342 14),Z3635⟩⟩,⟨⟨⟨Z160,Z3933,Z160,Z160⟩,(R u21 Z1049 21),Z1808,(R Z2695 u124 124)⟩,⟨⟨Z463,Z4071,Z463,Z463⟩,Z1206,(R u101 Z1936 101),(R u57 Z2922 57)⟩,⟨Z617,Z1392,(R u121 Z2106 121),Z3375⟩,⟨Z901,Z1608,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3691⟩⟩⟩,⟨⟨⟨⟨Z35,Z3818,Z35,Z35⟩,Z945,Z1659,Z2551⟩,⟨⟨Z190,Z4018,Z190,Z190⟩,(R u85 Z1105 85),Z1850,(R u126 Z2793 126)⟩,⟨⟨Z516,Z4094,Z516,Z516⟩,(R u57 Z1239 57),(R u101 Z1997 101),(R u121 Z2981 121)⟩,⟨(R (R u14 Z695 14) u142 142),(R u21 Z1456 21),Z2220,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3898,(R u65 Z70 65),(R u65 Z70 65)⟩,Z981,Z1732,Z2606⟩,⟨⟨Z370,Z4037,Z370,Z370⟩,(R u21 Z1145 21),(R u37 Z1878 37),(R u127 Z2840 127)⟩,⟨⟨Z547,(R Z4119 u106 106),Z547,Z547⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2033,(R u126 Z3204 126)⟩,⟨(R u14 Z791 14),(R u14 Z1514 14),(R u37 Z2290 37),Z3550⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3920,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1029,Z1774,Z2646⟩,⟨⟨(R Z429 u137 137),Z4056,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1191,Z1905,Z2886⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4144,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R (R Z1363 u28 28) u155 155),Z2056,Z3323⟩,⟨Z822,(R u127 Z1583 127),(R u126 Z2369 126),Z3644⟩⟩,⟨⟨⟨Z164,Z3981,Z164,Z164⟩,(R u21 (R Z1059 u5 5) 21),Z1813,Z2700⟩,⟨⟨(R u14 Z470 14),Z4075,(R u14 Z470 14),(R u14 Z470 14)⟩,Z1216,(R u101 Z1940 101),(R u57 Z2927 57)⟩,⟨(R u79 Z657 79),Z1423,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3388⟩,⟨Z908,(R (R Z1627 u28 28) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3750⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
