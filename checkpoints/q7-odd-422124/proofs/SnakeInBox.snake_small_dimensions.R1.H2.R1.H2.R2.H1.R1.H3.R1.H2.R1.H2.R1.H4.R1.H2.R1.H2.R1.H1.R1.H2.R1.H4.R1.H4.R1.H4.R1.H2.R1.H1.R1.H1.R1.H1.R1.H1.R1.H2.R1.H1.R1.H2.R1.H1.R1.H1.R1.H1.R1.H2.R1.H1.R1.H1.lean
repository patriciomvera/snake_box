import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2080269 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553766936676) (lf 57349) (lf 57349)) (lf 1368103) (lf 119311039013063) (lf 2023669)) (node (lf 110510650499207) (lf 1433647) (lf 62128917192721) (lf 3195173)) (node (lf 86321931657363) (lf 9002857884217955877012) (lf 139103053766813) (lf 126453501706256)) (node (lf 86322065875085) (lf 12953559201) (lf 128108608659657) (lf 12080283700))) (node (node (lf 2483200005) (lf 22542605918217) (lf 1794253) (lf 16980549813)) (node (lf 95118293082253) (lf 16040452263) (lf 5839167571) (lf 3309873)) (node (lf 47830433718279) (lf 4094124083) (lf 15101321431) (lf 15771828248)) (node (lf 423372451578298382) (lf 55531042054213) (lf 2056427) (lf 1925312))) (node (node (lf 4764803079) (lf 8560081976655523119240) (lf 14027432077) (lf 8389607484)) (node (lf 6493974569610265067656) (lf 106114751766697) (lf 47834259308566) (lf 3244363)) (node (lf 17593863946248) (lf 68723570810909) (lf 6913040483) (lf 138548935098396)) (node (lf 123708011454621) (lf 56630151028807) (lf 8855504637150434525356) (lf 16107044931))) (node (node (lf 13745036271623) (lf 3288703013) (lf 13893165199) (lf 16980385985)) (node (lf 29138736029715) (lf 12148170899) (lf 9076798001593970114710) (lf 3342703)) (node (lf 7969714099905612644488) (lf 139100905971869) (lf 9003056068993060733092) (lf 12886278184)) (node (lf 55528894341157) (lf 118211393151111) (lf 62129722499121) (lf 1925204)))) (node (node (node (node (lf 9518817198302440767492) (lf 16108052592) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613383) (lf 128107668971721) (lf 2007219)) (node (lf 84122371432581) (lf 4228243495) (lf 114912858284177) (lf 3326245)) (node (lf 99516339658901) (lf 4161159206) (lf 1008927827197264028) (lf 85772107743256)) (node (lf 6936696433977169445004) (lf 7121298999747529801888) (lf 128108608430249) (lf 126455917625396))) (node (node (lf 10000343173) (lf 22542538801160) (lf 1925327) (lf 16577781975)) (node (lf 918828892453732493) (lf 8781505959783715618958) (lf 5839151123) (lf 3326269)) (node (lf 188423) (lf 8254906427) (lf 1008928926708973774) (lf 92369446043676)) (node (lf 2214797329) (lf 46734412128261) (lf 62129722662957) (lf 688195))) (node (node (lf 9597689991) (lf 385069) (lf 15906611405) (lf 1958111)) (node (lf 7674638256168252850312) (lf 132504104607913) (lf 122610110881943) (lf 3211601)) (node (lf 119307280507029) (lf 11658900734477227884572) (lf 59930162520133) (lf 548899)) (node (lf 123708011454609) (lf 56629748359175) (lf 62129856897071) (lf 13422461000))) (node (node (lf 13745036271621) (lf 7315234853) (lf 53331750412361) (lf 3195139)) (node (lf 46732801122323) (lf 33538661720085) (lf 123709622395033) (lf 83572547584016)) (node (lf 7969822190145161560200) (lf 516155) (lf 60480052543558) (lf 11274977320)) (node (lf 88255274414894044026257412) (lf 1646665) (lf 62129655382064) (lf 125358687682646)))) (node (node (node (lf 1204359) (lf 96218610196615) (lf 8560262138234951729288) (lf 2056419)) (node (lf 110511187370117) (lf 7449600047) (lf 114912724066449) (lf 3162411)) (node (lf 1237015) (lf 106115288703145) (lf 53332690001999) (lf 12886147096)) (node (lf 2214813719) (lf 811075) (lf 132506789159081) (lf 1572931))) (node (node (lf 11074117765) (lf 97318121824393) (lf 1679437) (lf 2072827)) (node (lf 113809185431687) (lf 26941055115281) (lf 46734814781461) (lf 3227973)) (node (lf 118207768879251) (lf 12819325083) (lf 53332622835744) (lf 109961632350236)) (node (lf 53328528777241) (lf 125907840344261) (lf 68726792429613) (lf 15033172035))) (node (node (lf 10134610055) (lf 1433773) (lf 6376005711) (lf 1126035162746568894)) (node (lf 3025491222364862709779) (lf 8855234388183685070992) (lf 122609976631495) (lf 3178861)) (node (lf 119309428007063) (lf 139100906021045) (lf 59380406698020) (lf 14362001443)) (node (lf 417827) (lf 98531217785703672605851654) (lf 132507192058063) (lf 126457259802696))) (node (node (lf 22541666230281) (lf 12685025453) (lf 62127843434513) (lf 3326211)) (node (lf 46730922074117) (lf 32988905898004) (lf 8255168603) (lf 98965710602256)) (node (lf 119857237680274) (lf 105565935583406) (lf 131407143526599) (lf 126455112319016)) (node (lf 125906229469349) (lf 43985364631620) (lf 8892402629997261095088) (lf 138552827412566)))) (node (node (node (lf 1089541) (lf 95668787273862) (lf 745539) (lf 1859763)) (node (lf 110512261177481) (lf 11879702671) (lf 132505178546321) (lf 3309867)) (node (lf 1677910023) (lf 105565532881064) (lf 6376054863) (lf 117657945423896)) (node (lf 6375858209) (lf 1859779) (lf 1080992018976014504) (lf 14362869846))) (node (node (lf 7231862348606289805445) (lf 128104447385737) (lf 5167947789) (lf 2072701)) (node (lf 1187857) (lf 11216124826914795126800) (lf 5704810516) (lf 3227975)) (node (lf 13745439023113) (lf 68723570860085) (lf 15101272273) (lf 125354795368476)) (node (lf 106113677893785) (lf 918844288368394372) (lf 132507057823949) (lf 15435874371))) (node (node (lf 13355901063) (lf 1925295) (lf 7449862223) (lf 1974497)) (node (lf 14161240211) (lf 3959857203) (lf 8191327264458147414166) (lf 3211631)) (node (lf 119307280490633) (lf 106115557073053) (lf 128108474179749) (lf 1925155)) (node (lf 55528357437477) (lf 127008023060679) (lf 8855513644349823500462) (lf 14362001492))) (node (node (lf 79791760533807327459983364) (lf 15906218149) (lf 53331750395921) (lf 3326217)) (node (lf 46732801187861) (lf 6936804533563976614036) (lf 14967070875) (lf 9664364560)) (node (lf 33537319477269) (lf 12953575585) (lf 9076843046387410583718) (lf 12886376500)) (node (lf 125906229436549) (lf 114912455614661) (lf 811091) (lf 131956428636256))))) (node (node (node (node (node (lf 286725) (lf 15772467302) (lf 286725) (lf 286725)) (lf 3154452519) (lf 128106595147913) (lf 2056437)) (node (lf 92919001325703) (lf 3288719399) (lf 101553901283135817486237712) (lf 3227941)) (node (lf 99516071190675) (lf 9002857885867424645268) (lf 123709890863261) (lf 15771762704)) (node (lf 121506572230805) (lf 12953526449) (lf 128108608659625) (lf 117659824472116))) (node (node (lf 4630683653) (lf 26940786663433) (lf 1925325) (lf 16443547829)) (node (lf 112710479126669) (lf 12819226767) (lf 6107603027) (lf 3178813)) (node (lf 5838675991) (lf 8254890043) (lf 15101321423) (lf 131951596797976)) (node (lf 1318945) (lf 46734143692805) (lf 1941613) (lf 16107700336))) (node (node (lf 2617434119) (lf 8560118005452542083208) (lf 14832738501) (lf 8389492796)) (node (lf 7674566190327676371080) (lf 97318390276241) (lf 51682885550102) (lf 3293515)) (node (lf 17593863929864) (lf 68723570745373) (lf 15504023779) (lf 11274616867)) (node (lf 106113677861009) (lf 43435608825863) (lf 9298240007368015970476) (lf 16107724912))) (node (node (lf 22541666164743) (lf 4094042157) (lf 16040845519) (lf 138554573062336)) (node (lf 46730922074131) (lf 12550824083) (lf 123709622509769) (lf 3252619)) (node (lf 7969822190145161576596) (lf 9298023808194401632412) (lf 9003074083391570215076) (lf 11274838056)) (node (lf 55528894275589) (lf 127007486173319) (lf 62129789829200) (lf 16107044948)))) (node (node (node (node (lf 1106053) (lf 16913358972) (lf 1106053) (lf 1106053)) (lf 6912598055) (lf 8560262142083443769540) (lf 2023651)) (node (lf 92918464454789) (lf 3154436111) (lf 123709085573265) (lf 3162407)) (node (lf 99516071190661) (lf 4161159190) (lf 1826911) (lf 10200834072)) (node (lf 8117288054694580748428) (lf 565315) (lf 132506789388489) (lf 15772057652))) (node (node (lf 11074084997) (lf 26391030841352) (lf 1794243) (lf 2056315)) (node (lf 918828892453707908) (lf 1450033) (lf 14698602707) (lf 3350935)) (node (lf 5838659591) (lf 12819341499) (lf 1843297) (lf 98966515908636)) (node (lf 6509830169) (lf 55531042021381) (lf 68727060930637) (lf 1597524))) (node (node (lf 10134560903) (lf 385059) (lf 15906480269) (lf 1958079)) (node (lf 7674638256168252833928) (lf 132503030800529) (lf 135804250415303) (lf 3244369)) (node (lf 88520954929289) (lf 106115557187765) (lf 55531981545509) (lf 1597475)) (node (lf 1008911880453062800) (lf 56630687948871) (lf 1648379043718479918) (lf 117661166649416))) (node (node (lf 22541666164741) (lf 7315365933) (lf 62127843434569) (lf 3227907)) (node (lf 29139004497941) (lf 32988906012708) (lf 123159866687688) (lf 85771570872336)) (node (lf 1269787) (lf 516143) (lf 60480052543526) (lf 117659019165736)) (node (lf 99517413531813) (lf 44535120453701) (lf 16175194345) (lf 126458199326806)))) (node (node (node (lf 1597575) (lf 127005338443943) (lf 8560262142083443769480) (lf 2056403)) (node (lf 110512261111941) (lf 4058562945784431820814) (lf 123709085556881) (lf 3195179)) (node (lf 1677910035) (lf 106115288703129) (lf 6510338135) (lf 13087473688)) (node (lf 4228128795) (lf 1614019) (lf 1080992019110461640) (lf 1597632))) (node (node (lf 11074183301) (lf 128104984289447) (lf 5436448837) (lf 16980598971)) (node (lf 113811198713999) (lf 62125695672361) (lf 5704925252) (lf 3293509)) (node (lf 118207768879239) (lf 9224227824150620029082) (lf 6510329888) (lf 10469670940)) (node (lf 53328528777233) (lf 112713432342661) (lf 13429734148748914294828) (lf 15033983072))) (node (node (lf 11208351879) (lf 1532077) (lf 7449747535) (lf 2072817)) (node (lf 10134659219) (lf 8855301943827497320592) (lf 118211661586583) (lf 3195245)) (node (lf 88520954912905) (lf 106115557138605) (lf 55531914428452) (lf 15033172003)) (node (lf 811043) (lf 98531217821735768159698950) (lf 16040911055) (lf 15772221512))) (node (node (lf 40133852274697) (lf 15906250925) (lf 53331750395977) (lf 3350935)) (node (lf 46732801155093) (lf 101716973740181) (lf 549490837693284378) (lf 12886081552)) (node (lf 119859250954395) (lf 12953575613) (lf 131407143297191) (lf 15771959336)) (node (lf 125905424130181) (lf 40136872591368) (lf 1007715) (lf 125359358771296)))) (node (node (node (lf 1409359877) (lf 126455515504774) (lf 1486237360290627650) (lf 1728691)) (node (lf 110512261243017) (lf 16040468655) (lf 8855446076609906966728) (lf 3326251)) (node (lf 204823) (lf 105565532782744) (lf 123710025195735) (lf 123155503644696)) (node (lf 6375563287) (lf 1613893) (lf 1941739) (lf 15033958496))) (node (node (lf 1105927) (lf 128105521225897) (lf 14027432133) (lf 68727732019261)) (node (lf 44533509398541) (lf 106114751783081) (lf 1761367) (lf 3342663)) (node (lf 18143619751945) (lf 68723570860061) (lf 15101206689) (lf 126454307012636)) (node (lf 123705863938201) (lf 1026932878448541828) (lf 139104127590605) (lf 15436636262))) (node (node (lf 13356032135) (lf 1925307) (lf 14027448519) (lf 1974465)) (node (lf 7748434236364146507923) (lf 483379) (lf 9076798002144061571222) (lf 3244399)) (node (lf 119307817394313) (lf 139101174472861) (lf 9003074085041039229124) (lf 16107044899)) (node (lf 29139809902597) (lf 118210990497927) (lf 1974385) (lf 15033172052))) (node (node (lf 79791760605864921497911300) (lf 12684992653) (lf 62128917192777) (lf 3178773)) (node (lf 46732801122309) (lf 9002857885867424759972) (lf 16846119067) (lf 117657408552976)) (node (lf 144131132739452940) (lf 12953559225) (lf 9076870068535266164902) (lf 12080144436)) (node (lf 810742502202318980) (lf 119310502125765) (lf 811059) (lf 138553498501216))))) (node (node (node (node (node (lf 155655) (lf 131956831289446) (lf 155655) (lf 155655)) (lf 2751782919) (lf 128107668906181) (lf 2007267)) (node (lf 110511187370119) (lf 4228259887) (lf 123709085573321) (lf 3260709)) (node (lf 99516339626131) (lf 3422871575) (lf 139103053652125) (lf 131951059927056)) (node (lf 88521223348365) (lf 12953526433) (lf 132506789404873) (lf 123157382692916))) (node (node (lf 4630814725) (lf 26940786647049) (lf 1695939) (lf 2023655)) (node (lf 112710479093893) (lf 16040583343) (lf 5704933395) (lf 3277117)) (node (lf 188435) (lf 4228341811) (lf 14967070935) (lf 138548666662936)) (node (lf 2214830105) (lf 55530236715013) (lf 68727060930661) (lf 16913006716))) (node (node (lf 4764917767) (lf 8560118009301034123400) (lf 15906480325) (lf 16980484285)) (node (lf 7674638247921714299016) (lf 106114751766673) (lf 119311441748167) (lf 3342667)) (node (lf 88520954929301) (lf 11658617006051033448476) (lf 1053968771944571074) (lf 12080021539)) (node (lf 123705863905425) (lf 56630687899719) (lf 1957999) (lf 16912449603))) (node (node (lf 40133852209159) (lf 7315267629) (lf 16040714383) (lf 3162371)) (node (lf 29139004465171) (lf 102266662445202) (lf 123709622509721) (lf 3187075)) (node (lf 7969822186296669536392) (lf 9298010295745849426076) (lf 9003074085041038983332) (lf 13087604776)) (node (lf 88253503491431971867082756) (lf 127008023044231) (lf 62129789829168) (lf 16912449620)))) (node (node (node (node (lf 1204357) (lf 138554572243056) (lf 1204357) (lf 1204357)) (lf 6912532487) (lf 7969930299079227113608) (lf 2023635)) (node (lf 110510650499205) (lf 7449468967) (lf 123709085556937) (lf 3211559)) (node (lf 99516339626117) (lf 3355754518) (lf 53332690034775) (lf 92369177608216)) (node (lf 8117414157133615939732) (lf 581699) (lf 132506789388457) (lf 131953475846196))) (node (node (lf 13221568645) (lf 26391030824968) (lf 1925339) (lf 8389615707)) (node (lf 1171471) (lf 26941189333009) (lf 14430134419) (lf 3178821)) (node (lf 712727) (lf 12685107355) (lf 53332689952801) (lf 12886179868)) (node (lf 6509830161) (lf 97926090784102505085681668) (lf 68727060930605) (lf 14362001475))) (node (node (lf 11208302727) (lf 483375) (lf 8707854109071898083468) (lf 1827007)) (node (lf 1204243) (lf 132504104607889) (lf 119311441649815) (lf 3293521)) (node (lf 101715631349911) (lf 106115557187741) (lf 59930162274341) (lf 13422362659)) (node (lf 303139) (lf 56630687883271) (lf 1648378493358686254) (lf 123158724870216))) (node (node (lf 40133852209157) (lf 3984766962290204639244) (lf 62128917192783) (lf 3252619)) (node (lf 46731190542357) (lf 32988906012692) (lf 123159866687640) (lf 9663963152)) (node (lf 120407060603027) (lf 12953575611) (lf 56631426072614) (lf 123156577386536)) (node (lf 125905692598437) (lf 40136939708425) (lf 132507191877809) (lf 15772336214)))) (node (node (node (lf 1597587) (lf 127004935774343) (lf 8560262142083443753096) (lf 2056371)) (node (lf 92919001391241) (lf 11879702695) (lf 132506252353737) (lf 3244331)) (node (lf 1677910035) (lf 101716973658265) (lf 6510338127) (lf 109961363914776)) (node (lf 4228128791) (lf 1630403) (lf 1080992019110461608) (lf 13423345736))) (node (node (lf 13221666949) (lf 97318121808009) (lf 7315529805) (lf 2056411)) (node (lf 113261375783055) (lf 62125695639569) (lf 5704925204) (lf 3342661)) (node (lf 83573018345606) (lf 1548349) (lf 53332622835744) (lf 117658213859356)) (node (lf 53328528744465) (lf 125907571875973) (lf 13429788193594314162220) (lf 15301640259))) (node (node (lf 13355835527) (lf 1925293) (lf 6375989319) (lf 2072801)) (node (lf 12013707411) (lf 1466419) (lf 122609976533143) (lf 3309933)) (node (lf 119307817394325) (lf 106115557138589) (lf 59380406452260) (lf 15301640227)) (node (lf 1351717) (lf 118211393167559) (lf 16040911023) (lf 131954818023496))) (node (node (lf 40134926016521) (lf 12684992677) (lf 62127843418185) (lf 3178761)) (node (lf 29139004465157) (lf 99517816152213) (lf 16846135515) (lf 13087408144)) (node (lf 119859250946194) (lf 12953575609) (lf 9076870068535266394310) (lf 131952670539816)) (node (lf 99517413499013) (lf 43985364631560) (lf 1007699) (lf 126458870415456)))) (node (node (node (lf 2483101701) (lf 1384489) (lf 1695949) (lf 9224480056518695862450)) (node (lf 1155085) (lf 12819226791) (lf 8855446076609906966672) (lf 3178801)) (node (lf 5838675991) (lf 1531963) (lf 15101321435) (lf 125354526933016)) (node (lf 6375858199) (lf 46734412161093) (lf 1958123) (lf 15302393956))) (node (node (lf 1543577607) (lf 6789194545579406164104) (lf 14832771277) (lf 8389607532)) (node (lf 26940249612297) (lf 97318524493969) (lf 51682885648454) (lf 3162443)) (node (lf 17593863946260) (lf 33538661785629) (lf 8302034753247350751392) (lf 15771861020)) (node (lf 106113677893777) (lf 1630279) (lf 139104127590573) (lf 1925187))) (node (node (lf 7305658333200028598407) (lf 128655344124076) (lf 16040730831) (lf 1843393)) (node (lf 1220629) (lf 417811) (lf 9076770979996205891734) (lf 3285391)) (node (lf 119309428007049) (lf 103915996946589) (lf 9003074085041039229092) (lf 16912449571)) (node (lf 55528894308389) (lf 127007083520135) (lf 62129856946257) (lf 15301640276))) (node (node (lf 84122371432583) (lf 15906349229) (lf 53331750363153) (lf 3326229)) (node (lf 83417800140907063963435012) (lf 9002857885867424759956) (lf 9224371956933029675162) (lf 123154966773776)) (node (lf 270233571774644236) (lf 106115557105825) (lf 9076870067985174806694) (lf 13087703092)) (node (lf 1026915284316102788) (lf 128106595147973) (lf 679987) (lf 15772450916))))) (node (node (node (node (node (lf 286727) (lf 138553901154406) (lf 286727) (lf 286727)) (lf 6912548903) (lf 119310502109321) (lf 2007251)) (node (lf 110512261111943) (lf 7449485359) (lf 132505178595529) (lf 3309861)) (node (lf 86321931657349) (lf 4228177943) (lf 1135030266232520908) (lf 138548129792016)) (node (lf 103914386137229) (lf 12953460897) (lf 132506789404841) (lf 125356405981236))) (node (node (lf 2508919334607006007301) (lf 26391030841380) (lf 1794255) (lf 2023639)) (node (lf 918828891648401540) (lf 16040452239) (lf 6107619411) (lf 3309885)) (node (lf 5838659603) (lf 4228341787) (lf 14967038159) (lf 10469269532)) (node (lf 6509830173) (lf 55531042086981) (lf 62129722662989) (lf 13423370312))) (node (node (lf 4765048839) (lf 8560118009301034107016) (lf 13758931085) (lf 9335178535360133824700)) (node (lf 7674638256168252850316) (lf 106114751733905) (lf 122610110881991) (lf 3178833)) (node (lf 101715094462613) (lf 11658900734477227950108) (lf 1876069) (lf 1572899)) (node (lf 123708011454617) (lf 47833655336967) (lf 62129856897103) (lf 16913031292))) (node (node (lf 40134925950983) (lf 4094009381) (lf 1712209) (lf 3187075)) (node (lf 46731190509587) (lf 1482805) (lf 119311441666201) (lf 3219847)) (node (lf 7969822190145161576584) (lf 1564735) (lf 1892455) (lf 109962437656616)) (node (lf 88255274378863047984037892) (lf 8486430125394151096454) (lf 62129789599792) (lf 123159664394326)))) (node (node (node (lf 1597573) (lf 88859811084653856798556166) (lf 8560226109437932765320) (lf 2023603)) (node (lf 92919001325701) (lf 4228243471) (lf 132505178579145) (lf 3309863)) (node (lf 810733704834072708) (lf 4161060886) (lf 6510338139) (lf 98966247473176)) (node (lf 8117414157133615890572) (lf 680003) (lf 128108474212521) (lf 138550545711156))) (node (node (lf 10000375941) (lf 97318121824421) (lf 1053962173398220994) (lf 8389615675)) (node (lf 96216999387271) (lf 62125695688745) (lf 14698569875) (lf 3195205)) (node (lf 5838659591) (lf 16845873339) (lf 6510329936) (lf 13087506460)) (node (lf 18143888220177) (lf 97926681079912863791333380) (lf 68726792429645) (lf 14362894422))) (node (node (lf 13355786375) (lf 1342104577880981538) (lf 5436465223) (lf 16040845503)) (node (lf 1543675923) (lf 8855301943827497320616) (lf 135804250415255) (lf 3318163)) (node (lf 119307280507017) (lf 103916399665309) (lf 59380406698052) (lf 688163)) (node (lf 319523) (lf 98530627489893313900199942) (lf 16175194343) (lf 125357748158536))) (node (node (lf 40134925950981) (lf 11879686309) (lf 53331750412305) (lf 3293443)) (node (lf 29138736029701) (lf 29140413874196) (lf 123159866572952) (lf 92368640737296)) (node (lf 120409073885339) (lf 12953575599) (lf 60480052314150) (lf 125355600674856)) (node (lf 99517145063557) (lf 44535120437257) (lf 16175145137) (lf 131955757547606)))) (node (node (node (lf 106662426886276) (lf 127005338427527) (lf 647245) (lf 1859795)) (node (lf 110511187435657) (lf 12819243183) (lf 123709085524113) (lf 3260715)) (node (lf 47830433718291) (lf 106115288604825) (lf 6376087639) (lf 10201235480)) (node (lf 6375612439) (lf 1728707) (lf 1080992019110232232) (lf 1572948))) (node (node (lf 13221798021) (lf 128104984289445) (lf 7315497029) (lf 2056379)) (node (lf 113261375774854) (lf 11215841098488869093392) (lf 46734747664404) (lf 3211591)) (node (lf 1253401) (lf 33539064504349) (lf 6510215200) (lf 123155772080156)) (node (lf 88521223381137) (lf 125907840311429) (lf 13429788191944442740780) (lf 15302418532))) (node (node (lf 11208417415) (lf 1532079) (lf 7449731143) (lf 2072769)) (node (lf 10403111059) (lf 434227) (lf 9076798002144061571270) (lf 3342701)) (node (lf 101715094446217) (lf 139101174472885) (lf 130307766132901) (lf 15435874339)) (node (lf 29140078370853) (lf 127007486189767) (lf 16040714415) (lf 138551887888456))) (node (node (lf 40134926082057) (lf 11611185293) (lf 62128917192781) (lf 3211529)) (node (lf 46731190509573) (lf 103915996881045) (lf 14832853147) (lf 109960827043856)) (node (lf 1286173) (lf 12953575601) (lf 9076870068535266394278) (lf 138549740404776)) (node (lf 125906229502117) (lf 43985364615176) (lf 1007667) (lf 15772418144)))) (node (node (node (lf 4630585349) (lf 26940786663461) (lf 1679555) (lf 16980549861)) (node (lf 86321394720901) (lf 11745419407) (lf 1728595) (lf 3211569)) (node (lf 1677910023) (lf 4228358203) (lf 123710025162959) (lf 126454038577176)) (node (lf 6375858191) (lf 55530505183301) (lf 1925347) (lf 15436611686))) (node (node (lf 2617319431) (lf 8560118009301034123428) (lf 15906513101) (lf 68727664902204)) (node (lf 2951695242168969052172) (lf 106114751783057) (lf 51682885648406) (lf 3195211)) (node (lf 13745371906056) (lf 68723570810925) (lf 1859683) (lf 131951865233436)) (node (lf 123705863938193) (lf 47834058006599) (lf 9298240007368016167084) (lf 1925315))) (node (node (lf 1122313) (lf 1417261) (lf 14027448463) (lf 16980517057)) (node (lf 15944596496403) (lf 12550840499) (lf 9076798002144061472918) (lf 3309935)) (node (lf 6789122479188201341064) (lf 139100905971885) (lf 8707908163813707907236) (lf 98967321215016)) (node (lf 55528088969221) (lf 127008023109831) (lf 62129856946225) (lf 15435874388))) (node (node (lf 92918464454791) (lf 15906218125) (lf 62127843385361) (lf 3178789)) (node (lf 83418980732527781374738436) (lf 9002839869819446395028) (lf 123709890977949) (lf 125353990062096)) (node (lf 103914654638235) (lf 12953559217) (lf 132506789404901) (lf 109963242962996)) (node (lf 1026919682631049348) (lf 110514274869385) (lf 67076786634802) (lf 131956697071716))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe617c86090605 0x622181c4a1097d 0x12ca304c27504ee 0x972407c63d0bea) (w 0xbb2408c36d06de 0xbf2409c2d701e6 0x135a40ac3550626 0xc3240bc6270a4e)) (q (w 0x4f240cc56d0bf6 0x18142b2481b81e6 0x18642bb455f8abe 0xcb40ba45658c1e) (w 0x12fa0c5c18b031e 0xb5c185481d8bfa 0x12d2410c12d103f 0x189c26d48238942))) (q (q (w 0x128409684c0904b 0x136430684de904f 0x137e28f83d509b3 0x183618a83130ec1) (w 0x1afa414c5410ad1 0x139c3f3482b8dce 0x13a43e5482d8f9a 0x154a416c82d09ca)) (q (w 0x163c3ce482f8bf2 0x15e2418c7610f2a 0xf6426e483387b2 0x1c341888710906b) (w 0x13a43cd48378c1a 0x1ff412e48398f2a 0x136241dc1eb03e2 0x20fe290883d87b6)))) (q (q (q (w 0x972420c60f05f9 0xa2c18448438582 0xb5c177428b851e 0x1de418b875e851f) (w 0x1b3c36148458c1a 0x211e127841b0d32 0x5a424c2e105f9 0x19cc34d484b87b6)) (q (w 0x4040af469b849e 0x1ccc0848780909b 0x104421d8412909f 0x214e25084b690a3) (w 0x21563c281c70ef1 0x1e62425c3951095 0x1e6a42bc7e7038e 0x20f242cc1bb0372))) (q (q (w 0x17f425b483d8a36 0x1a6634c824e90b7 0x21762c482150489 0x217e257816d09f9) (w 0x218616081eb048d 0x218e0dc810902d1 0x1872432c5a50c85 0x25c0b044f589ea)) (q (w 0x21a604b816690cf 0x21ae14e82950711 0xbaa436c10702d1 0x17f4176486f8682) (w 0x106c41586d890e3 0x21ce03a86e89057 0x170a43ac6e30cd5 0x21de2ad856104f2))))) (q (q (q (q (w 0xd461a8835f04b9 0x106c00488750d81 0x21d616b82ea86bf 0x156a43cc6e30d81) (w 0x18cc30e487b8b76 0xb5c18442e385c6 0x19c633986708c67 0x153a339c2e101b5)) (q (w 0x21fe259887d8bf2 0x12d2440c1051091 0xe843ca488381f2 0x11ec29b48858f3a) (w 0x222631b825c910f 0x12ca445c4810a69 0x3b4395488d8742 0x22462338536911f))) (q (q (w 0x19ae336866b0011 0x19b617785fd0969 0x224e3e785a50fa9 0x18f244ac07707e5) (w 0x37425c4897886e 0x226e109825c9133 0xa3a44ec47b07e9 0x1a54127489f81e6)) (q (w 0x22862fd83088d2b 0x228e25a85f50c79 0x106a452c5f30a9d 0xd2c12e46c18d82) (w 0xd741a7825c914f 0x22ae2fa86409153 0xe841f848ad8966 0x22c60768730915f)))) (q (q (q (w 0xbba13ac27505f9 0x3cc44748b381e6 0x11ec24086f6911f 0x22de2de855c916b) (w 0x2245cc1b10e59 0xe22332c6670cca 0x48c2604667866a 0x22262d088889177)) (q (w 0x22f60e681d11165 0x12ca45fc50b0a65 0x47c0a048c18736 0x23161b3830e9187) (w 0xc32463c2d70619 0x3bc0a148c98bfa 0x233605080c69197 0xbb4467c5f70c81))) (q (q (w 0x324051849a91a3 0x30a469c1b70182 0x3e417648d58112 0x12d246cc34111af) (w 0x69c29948db81ba 0x237e2d2863c91bb 0x23862d6833f0c7d 0x12f2471c09b02d1)) (q (w 0xd4c45348e58bea 0xa7e14f80b6914f 0x1304473c5f90ad1 0x23ae2ea825c91d3) (w 0x135a476c51f09ad 0x12da477c4ab0a36 0x1bda478c3a1105e 0x229a479c07700e2)))))) (q (q (q (q (q (w 0x97247ac3571016 0x12da1a6c34d06b2 0x1b9c35748f7910a 0xbea47cc6c90d5f) (w 0x23ee12982df03fa 0xe2247ec1d505f1 0x17e42b648ff86aa 0x240e02681669203)) (q (w 0xfda436c09110d9 0x241e03a890588fe 0x1032480c9010981 0xac17c49098736) (w 0x148426b490b8052 0x15ce2b98650921b 0x862487c0dd11f9 0x244e14e891180ae))) (q (q (w 0x15e248ac3c50981 0x15f42cb4917809e 0x181430c82fa9233 0x247631285789237) (w 0x247e302861905fd 0x15da338c6710011 0x148426c49218c4a 0x249603a83f69247)) (q (w 0xd8a493c47f0bd1 0x7e417f436384ae 0x15042b549298c46 0x9d613a82fe9257) (w 0x23f2496c5211049 0x171432848fd866a 0x24c62a0856c925f 0x24ce37482b50e45)))) (q (q (q (w 0x24d637c82b50fc5 0x24de02680530181 0x24e63ea82b50ded 0xd9249dc47f0dd1) (w 0x15d21b2c25104ae 0xad43d1493d8a86 0x21e4358493f8de6 0x25061d788798836)) (q (w 0x20024a1c5a50b56 0x7f24a2c7d70742 0xa7a4a3c03104ee 0x16742ec405380a6) (w 0xf9e1ca83e6853f 0xeea2a2c3990a89 0xe4c1dc43bb8726 0x137e27184de8773))) (q (q (w 0x170a2e0c59b0b81 0x166c2df45c38b36 0x176608488148b7f 0xeba107c1cf041d) (w 0xe341e743af8716 0xf4e1c683d2879f 0x7921e8c38d07a1 0xe2c1d641e5839a)) (q (w 0x79e0e681e6875b 0x20fa0f4c1cd03d1 0xc4c431481589c6 0x2176043885c907f) (w 0x22da430c31110c1 0x19bc00448638c3e 0x2633480088cdf 0x93a334c691049d))))) (q (q (q (q (w 0x1a5c12746918d26 0x1a4e35e841a849f 0x106a34bc6bf0835 0x1b1420d46bd8d86) (w 0x1a2e372868a8837 0x1a4a334c6e50cd1 0x1b9c34046938dca 0x1afe37386d28d03)) (q (w 0x1a42004c6e70011 0x1b9c34b46918dce 0x1a0e37186828d2f 0x1ae2358c6e30d61) (w 0x1b7434246b98dc6 0x93e36e824e8d0b 0x1b32359c6cf0d65 0x1b3c33746c38d9e))) (q (q (w 0x1af636786bc8cdf 0x19e2344c6ab0d11 0x1aac33e46798d56 0x1aa635586a88cfb) (w 0x5a355c7bf002d 0xe5c00b4425884a 0xe4e1c98016872f 0x5a362c74b002d)) (q (w 0xe6400b4395872a 0x107e20f80168733 0x5a215c42b002d 0x1edc00b46cd8eca) (w 0x1b4e3d380168d9f 0x5a36ec7ab002d 0x1f1c00b46e38f26 0x1b9e3e180168dcb)))) (q (q (q (w 0x5a3a5c7af002d 0x1c4c00b47658f76 0x1e4e3d980168e27 0x5a3bec77d002d) (w 0x1cbc00b46f58dea 0x5600a842e802f 0x10ba007c00f085d 0xe2c4a140138026)) (q (w 0x190c2d18562885f 0x1e9e0ee85548e5f 0x7fa3d5c3b50829 0x162442e824304de) (w 0xb5c17647af842a 0x7c417082fe8f67 0x146428b86bc8f6f 0x1efe23380ca8f77))) (q (q (w 0x1f0e14b82a30181 0xb7c3e3c03305f5 0x251c0c7485d91f6 0x17cc31e48b785f2) (w 0x128c1af48fb8aa2 0x3b425c4943894a 0x252623d83f6928f 0x154a4a5c4770a6d)) (q (w 0x17e417c894d83aa 0x253e25c84b301ba 0x13824a8c0631285 0x216c17649538a16) (w 0xb7c42e82fc92ab 0xb1415f825c90bb 0x256608a866a92af 0x1e5a4adc3670711))))))) (q (q (q (q (q (q (w 0x11dc20d495d8cae 0x88c187495f88da 0x258e103892a92c3 0x89a4b2c50f0a65) (w 0x12d24b3c1cf039a 0xe2c259496981da 0x1ac4a8496b871e 0x25460768143096a)) (q (w 0x16da4b6c3d90af9 0x12e22dbc6bd0daa 0x47c338496f886e 0x50c0a080f101c6) (w 0x454071813c92e3 0x1ac031867092e7 0xc2a4b8c97312e2 0x25de08a897585ba))) (q (q (w 0x12e24bcc1130279 0x152c2ff497b804a 0x504116822b060a 0x25944b8895e860b) (w 0x25fe08d813c92fb 0xb542f285490bfd 0xebc32882fd0b8a 0x12cc28584f101ba)) (q (w 0x1ad44af8533096a 0x11b423d89711286 0x243c2a9454988ee 0xe2c1c887b5096e) (w 0x183c2a44981871e 0x4e416a830b06ce 0xebc18282fd00c6 0x12cc27880dd01e2)))) (q (q (q (w 0x257c2518533096a 0xc6c4c089710d6a 0x11dc23d821d026e 0x188431881ab0a6e) (w 0xc164ae89670cae 0xeb2278c11b0281 0x15262a7855103be 0x205a4c0c2070ad9)) (q (w 0x11b429b498387aa 0x261e4a58951130b 0x3c00980150dc5 0x8b42a685e89313) (w 0x262e03b847b07ee 0x1e44396898712b9 0xd5c1b088b912ce 0x2340654305860a))) (q (q (w 0x122406548b9813e 0x261e04f808d001e 0x1ac07883ab004d 0x18c461402783be) (w 0x74c2a887549187 0x25944af498d839a 0x46c1128140931f 0x17844c6897c844b)) (q (w 0x14da4bec96b0a6e 0x25f4182498f931e 0x2562182c1ab12ba 0x1dc0a04959823e) (w 0x25864b0814092fb 0x153a4c8c11b0615 0x1ed43e289938b4a 0xd124cac38b0722))))) (q (q (q (q (w 0xc8c33489978d46 0xc8c34d895e9333 0x190c31e85370c5a 0x266e2d288fa8647) (w 0x26760e687550eba 0x263a4cfc5150a69 0x18b44af49a1932a 0x25c44d049a38c7a)) (q (w 0x26764ce89950356 0x1d3c2d281ab0645 0x26544ce87e50fba 0xc8e18282b3055e) (w 0x14d24cec693132d 0x257c20d85e708b2 0x26544a5897112ca 0xc8c18281ab12ce))) (q (q (w 0x18b443c85489343 0x11b423b863d0be6 0x1f742d2898b0bd2 0xc144ca89a10fca) (w 0x266431e43058646 0x18bc32043238c86 0x194219dc33b10f3 0x10c332498b8c4e)) (q (w 0x15340a08229039e 0x12cc03880f101c6 0x1b0c2518483096a 0x16d436886d50d26) (w 0x14dc299843508a2 0x9940d5899592d6 0x4641af499987d2 0x1c4278435f92ca)))) (q (q (q (w 0x25944b8841a9343 0x21fc1d3898d12d6 0x14dc29984511332 0x16d24ccc3050356) (w 0x99421a86930da2 0x269e251888c934b 0x25ac13289a5132a 0x265629b853308a2)) (q (w 0x265443f86571109 0x6ac4ca887f128a 0x1a724cac3051332 0x1b1a4ccc2b90cd2) (w 0x1f044d2c4830d26 0x1a5c1c885489353 0xe4624186c90d5e 0x26ae31483d909ad))) (q (q (w 0xe422dac2650b69 0x1b2435f85b50a1e 0x26b61f484510906 0x10cc21a82250aa9) (w 0x14dc29989a1135a 0x1afc2da8390844b 0xc321c8c4830d92 0x50a111c1410446)) (q (w 0x77c03585550046 0x88c08a811f0012 0x16d44c685490bf6 0x1b2420c86af0d7e) (w 0x8921c8c4830722 0x8960d58995060a 0x10661c6838b1129 0xe442a4c07709e1)))))) (q (q (q (q (q (w 0x197c3ea439188a2 0x24e21c8c39108e6 0xe4405c847d0cbe 0x8943cb85330a6e) (w 0x8960d58995060a 0x1f921c8c5fb0ad9 0xc3a112c995044a 0xc222dac2850506)) (q (w 0x734114465f850a 0x98c32146af839e 0x21fa364c5b10d7f 0x22b244ac5af074e) (w 0x120c12683a1068a 0x1a7435186c70572 0x1b244a889650d26 0x22544b5853708a2))) (q (q (w 0x1a843618482849b 0x92c35782b900ee 0x14dc22886c9049a 0x38c1af424d912a) (w 0x50c0a086af004e 0x225412680710176 0x9e29b845112d6 0x120c20c850f0d2d)) (q (w 0x18bc361863d0b5e 0xae44cc869f0d42 0x2ee29b84510d92 0x44c08c81df0cd5) (w 0x120c03b81410452 0x93634986c10d8e 0xd7e3e0865b0f21 0xd7c228850f0499)))) (q (q (q (w 0x229431e424d8a6e 0x9321afc5af0866 0x14dc1af80bb0506 0x1acc35040bb8356) (w 0x154c15c8077075a 0x7340e9824b0d5e 0xd7c36480bb0006 0x120a001c1ab0a6e)) (q (w 0x268400140bb91f2 0xc1417381ab004e 0x6ac2994003844a 0x15b2001c003004f) (w 0x3c40a14225808a 0x15042a8424d80d6 0x115422c85688573 0xd5c1aa874086bf))) (q (q (w 0x89602182248833 0xc221d6c4330759 0x15042a7469f86ce 0x1b0e32b87a28d43) (w 0x196c3d246c78ca6 0x15d2364c6c7101a 0x173c2c288f987b2 0x26562a0822492a3)) (q (w 0xfd224cc499081d 0x229431f49ad80ee 0x26c601b8392935f 0x1b3a4d9c0210451) (w 0x26d600780150026 0x1afa4dbc0030fb9 0x10cc25946bf84ca 0x2594111841b0bfa))))) (q (q (q (q (w 0x14dc22889710236 0x6ac3da87550a66 0x198a001c003136e 0x8b2111c6510b9e) (w 0x4f23dac1df00d6 0x6742994971833a 0x26263d08988936f 0x26e6219843510fd)) (q (w 0x1c433586cb0905 0x12cc02189429377 0x11a40a0822b12d6 0x50c07883f71372) (w 0x1dc1d0822d039a 0xeb421980ba937b 0x1c432d89a88177 0x26a608d830c875b))) (q (q (w 0x153c2aa85fb0442 0x1c405d83ad086a 0x11443da850f09e2 0x106a05dc5370a66) (w 0x152405d43ad8a1e 0x2ee00183050f2e 0x13c446189731375 0x14cc4dc8451049a)) (q (w 0x26f44b3896b0a6e 0x6ac05d8003060a 0x2ee00a83948007 0x203a2a4c0030f39) (w 0x16ca3dac433086a 0x1ffa4b3c6bd0daa 0xc1400185490cb6 0xc1631686408007)))) (q (q (q (w 0x5400780130e95 0x185c2ba45498fda 0x16141ec85cf09c2 0x26ee30886509373) (w 0x15f24dec4a30965 0xe941f949bf87be 0x27061038228874b 0x15044b184570ad9)) (q (w 0x1aec1e749c3840e 0x271e1de84d8938b 0x1382197c32f10b9 0x934335485d895a) (w 0x17924e4c8c312e6 0x11e429b49cb8b9a 0x273e23e86f8939b 0x13824e8c61505fd))) (q (q (w 0x22b24e9c111077a 0x275e4a789d5866a 0x2ea4ecc5a510fd 0x14da05dc3d507b6) (w 0x18b431e49db92be 0x277e1ec84d893bb 0x15e42ba82a10431 0x15162cf854493c3)) (q (w 0x278e209802d0815 0xbf24f2c3350c85 0x124420647c78f8e 0xe5a4f3c08d0766) (w 0x1a240f249e9895a 0x73c0e8830c93d7 0x27be4b587a893db 0xf3a1afc35f0a69)))))))) (q (q (q (q (q (q (q (w 0x1acc36a49f1808e 0xc224f9c5b3075e 0x83418649f58416 0x114c227856893ef) (w 0xef41f8435f86be 0x27ee2d1864293f3 0x7924fec52509ad 0x189c4a849ff84d2)) (q (w 0xeac07884b892a3 0x280e06b81749403 0x28160da847d0a69 0x281e048810b02d1) (w 0xfca4ebc3a113ad 0x13448b4a098742 0x282e23d8534922f 0x17a2506c08902d1))) (q (q (w 0x2141cb4a0f8902 0x284e28985329423 0x15a250ac4810a6d 0x22fa50bc5c70782) (w 0x144c1814a198346 0x287609683029437 0x27ea50fc62305f9 0x186417c855d066a)) (q (w 0x42c311892903f2 0x58c025816893f7 0x199435683ae9443 0x289623380c89447) (w 0x14d2513c47b0a5d 0x150c2ae4a298a26 0x28b607984b49457 0x12e2517c6830d81)))) (q (q (q (w 0x7441844a318742 0x6a42784a33839e 0x3ae075813c946b 0x2372445c1ad1115) (w 0xe344134a378a26 0xf5c2ba4a398f52 0xbe21ebc6250ba6 0x62a51dc31503e2)) (q (w 0x121429e4a3d814a 0x18a447c4a3f8a3e 0xe3c1c684c09483 0x291611785769487) (w 0x1372523c6230f6d 0x26c0b24a498c52 0x20d631488349497 0x29360f8831105f1))) (q (q (w 0x2642527c58113c1 0x2540af4a5185ae 0x205e1ef881694a7 0x295626b805909b5) (w 0x50252bc05709b9 0x17dc1854a5980e6 0x5841c2816494b7 0x150c10a891c870b)) (q (w 0xc4c087491d87ba 0x4f252ec16702c2 0x14f252fc0ed034a 0xec42064a61891a) (w 0xd545264a63891a 0xb8425680da94cb 0x4a533c1310206 0xf6c53184df107a))))) (q (q (q (q (w 0x170a26fc0850266 0x150c2b0483d84fe 0x147431a84fc94c7 0x29a6318864689fb) (w 0x15ea535c0910819 0x170a536c62907b2 0x12ac52a4a6f84fa 0x29ce256883494e3)) (q (w 0x136a53ac1d50abd 0x136a53bc4ab0a4a 0x125420a4a798956 0x29f6042816694f7) (w 0x24b253fc28d0b95 0x40c17f4a81895a 0x59a541c62303e2 0x9dc0fd4a858136))) (q (q (w 0x207640e830c950f 0x136426d83e513d1 0xb7c17d49e98c52 0xaec4214a8983e2) (w 0x2a2e25084c09087 0x15ea546c6250ae9 0xdc0fd457b8c4a 0x2a3e1b0872c83f7)) (q (w 0x2a4607480fb0ce1 0x3c00980150e25 0x3cc3f14a938e42 0x35417982e4952b) (w 0x3ae0d280ea81ab 0xb9631384ab13f9 0xbce23e81ad0a69 0x27f6250811d097d)))) (q (q (q (w 0x57c0b1809709d5 0x2a661348642952f 0x2a6e1538465053d 0x2a6619f8a9905d5) (w 0x4bc18680470981 0x23c3db86c4953b 0x6140624a9f8106 0xf142b641858192)) (q (w 0x1d32550c1d3039e 0xe842a94aa389ce 0x2a9e0e981cd154b 0x2aa6081810b0d89) (w 0xbfa555c99b0ea9 0x4b41864aad8c36 0x2ac60e881cf155f 0x73c4d44ab38ea2))) (q (q (w 0x2ade3858ab583a2 0x138255cc67900f1 0x1d1a2b8c61d0ae2 0x150c47c4abb8cae) (w 0x2af622283b891f3 0x2afe328861309c1 0x74c0e884a10bfd 0x2b0e23e85369583)) (q (w 0x229a560cac10e9d 0x7c454f82430426 0x1d5431185831476 0x1d743ac874f13ae) (w 0x1d343a383131576 0x2b161f28aa907b2 0x1d40af81c30dd9 0xc34357811100be)))))) (q (q (q (q (q (w 0x1d1c18981d1039e 0x2aa45628743158f 0x2b161ec83e50e9a 0x13941f7852f0ea5) (w 0x138426e84b90a16 0x1abc06e81110e9e 0x7440e78ac7061a 0x1d6c2dc83b89593)) (q (w 0x27ec23d855d0ac2 0x188c2c1854303e2 0x1d3c55387550a5e 0x1d1c1898abb0eba) (w 0x2b243a1850b07d2 0x27ea565c629158a 0x1d3c55387550b06 0x138409981310d8a))) (q (q (w 0xc4c55d875d1596 0x2b1456487430e8e 0x139448649fb8c52 0x24344fd8752921b) (w 0x2a7a4fdcac50c52 0x14cc3a94a9f9552 0x1b1450381a3038e 0x135c09981310a16)) (q (w 0x27ec3a684e7106a 0x1d1c1898629158a 0x2144231801293f7 0x2aa4099808509b2) (w 0x15e415088a705fa 0xc4c31487590aea 0x185c30d86070e8e 0xf6427389fb0956)))) (q (q (q (w 0x1604555875a88c7 0x1d740e684630b0a 0x7c43a144639576 0x12d406e82ff158e) (w 0x1d1c18989d70eaa 0x118c3a68abb0eba 0x181c30d849f0e9e 0x1382231cab713f6)) (q (w 0x118c55949fb8222 0x188c1a58a8888c7 0x6bc0a14aa78622 0x1edc06e81050e4e) (w 0x24c38586ed0d8a 0x17c04d80870132 0xc44311858f048e 0x1d1c553884303e2))) (q (q (w 0x142c51341af8eb2 0xef448686510ea6 0x73c550856d0ea2 0x186c231875703a6) (w 0x2aa417f860f0c2a 0xc4431182110542 0x6bc3a681f10e8e 0x188c0418a9e8d8b)) (q (w 0x1b12376c7470622 0x7c4376823d053a 0x1d1c55388430622 0xfac29746c58eb2) (w 0x12e42b687530a16 0x208c3a8890d09c2 0x374307861b0e9e 0x28ec17d805700b6))))) (q (q (q (q (w 0x8f436288a70436 0x188c0e981cf0dda 0x2a9c42181f10622 0x118c3ab87590e8e) (w 0x6be55b81af0e9a 0x163412386ed156d 0x2a9c42181af0eb6 0x1d1c3ac831103e2)) (q (w 0x5945638aa2835f 0x1d4a362c6af00be 0x137c0b384d91432 0x12e41f6874d09ce) (w 0x1b1406e8aa90e9e 0x17c1de812d0ea2 0x27b408886af0ada 0x1d0c0e98759039e))) (q (q (w 0x2adc2318757035e 0x6bc1898ab6835f 0x128c2ff41af8e8e 0xf3c35b86970c5a) (w 0x74425d874f0742 0x26342d78749000e 0x2aec3ae81cd0aa6 0x74c2b6856b08ae)) (q (w 0x118c3ab81af0eaa 0x20ac2e54007839e 0x16bc3a4824b0c5a 0x2aec3ae898d0b4a) (w 0x74c2b6856b08ae 0x118c3ab81af0eaa 0x1c3a88ac1039e 0xb242c38244800f)))) (q (q (q (w 0x73e0d58a12835f 0x1d120e9c43f0ab5 0x1702125c007117a 0x238a231c44b04fe) (w 0x26c27544df89d2 0xbba274c16302be 0x1c3a281cd03a2 0x1bb604d81608d8b)) (q (w 0x1c9e18b808f02d1 0x29ca3a4c11113d9 0x37414747558262 0xde01b83b88eaf) (w 0x1b1636280f30e9d 0x1c2a3acc4e71069 0x65451946c58d8a 0x196c3a3475d93da))) (q (q (w 0x1d7429b847b0eb6 0x1c2c27287538ea6 0x1d6e5588751156a 0x1d6c3a684e70d89) (w 0x1c3a28ab10ea2 0x1d4632e87468d8b 0x1d1c3a6809b0709 0x1c2c3a486c50ea6)) (q (w 0x73414780dd0496 0x1d3c00387450ea2 0x1d241c287468497 0x374357805f0d8a) (w 0x744125874305de 0x2adc0e680070e8a 0x736225883c800f 0x28fa0e8c4e70ea9))))))) (q (q (q (q (q (q (w 0x188c544424b89c6 0x1abe18a8a82870b 0x1eba362c6271371 0x18a42b8470b8016) (w 0x88e31282228ae3 0x1c2a357c2e10d5d 0x774147470b810e 0x23cc43987148e87)) (q (w 0x1d1e231818e8e8b 0x1d2607d80f70689 0x288a0f1c1e305dd 0x45c260474d800e) (w 0xc223a7c3c50952 0x15aa3a8c31f0642 0xa1c14287539142 0x1d6e091813e8eab))) (q (q (w 0x12d23aec7fd1369 0x2c08747af8bf2 0x169c2a747b78022 0xe7e2fc839f0b4f) (w 0x20ae31384ab09c1 0xc3241ec74d0965 0x12ca439c12705ba 0xa342e648bd912e)) (q (w 0x199433d80fc8b9b 0x9840f448e3800e 0x24360858a0c91e7 0x2636098810302c5) (w 0x15ea4dac2a10479 0x6b437549b98baa 0x167447549ed834e 0x1bda475c6250afa)))) (q (q (q (w 0x11ec24087d312ae 0x120423e87d4941b 0x3c00a86f49427 0x250a50cc7030026) (w 0x16ac25a84b90746 0x14842704a23800e 0xa342f34a338c4e 0x7744cd4a3b8506)) (q (w 0x179c13285b6947f 0x13c26c45b78bc6 0xf644774a738096 0x145c25f4a838c52) (w 0x1aec1e84a89823a 0x1040788671153f 0x1c4b98141027a 0x3c41d484b69543))) (q (q (w 0xf4435b86970012 0x6641878977008e 0xc0c28b88bb1542 0xea6003811d0942) (w 0x2a86249848b001d 0x22332c0070cc9 0x1c4a14009800e 0x19c600386709287)) (q (w 0x19ba335c0070cd5 0x1c34c466f800e 0x1a6e003869a8d33 0x19a234ac0070d29) (w 0x1c3484669800e 0x93e003824e8d23 0x211a191c0070645 0x1c4cc4847800e))))) (q (q (q (q (w 0x272600389c89333 0x2a424acc00712b1 0x1a3c1074007800e 0x160447c468f8cde) (w 0x2a46337869891f3 0x2a8e3eb847d0e0d 0x19d2554c0070835 0x2ac603d8aab8cca)) (q (w 0x79c559c66f0d0d 0x2ade23d85e6956b 0x5400780130f25 0x19c420d4abb8fee) (w 0x12e417488aa9583 0xc342fd856a958b 0x2082564c207158f 0x24ec38a4acb86ce))) (q (q (w 0x9f40c7493b8e46 0x29cc0b04acd84fe 0x8455a4acf8266 0x281a55ac2eb05da) (w 0xf942bc4ad18626 0x219a569c629042a 0x33c471486789ce 0x2b5e234894295ab)) (q (w 0xe741d18537096a 0x2b6e07c88d095b3 0x2b0213fc27f0151 0x48c1854add873a) (w 0x8642be4adf85ae 0x35c053818895c3 0x5a40b186ab012e 0x1c8439e886d1442)))) (q (q (q (w 0x95406e80f301f2 0xdc2ae4ae38846 0x167c2cd84230ab6 0x1c0c1668808806f) (w 0x2b9e100863295cb 0x57a574c5a50aa9 0x18cc08882210eae 0x1d5e02f82d70616)) (q (w 0x8b2575c57f0aed 0x8dc5224aed83ba 0x15d2522c59f0b3a 0x167c2ce857700b6) (w 0x1b0435c83d095df 0x29142668ae095e3 0x42c17c815f02d2 0x242c2cf82590b3a))) (q (q (w 0x180430787c6899b 0x37441187e08f8f 0x2bce103822a95c3 0x2bd616b82070611) (w 0x207a57bc1dd0eb9 0x34c0b44af98222 0x6b429b4afb82ce 0xc3a57fc47f15fb)) (q (w 0x14da580c2070236 0x6d429b4b038366 0x6a40a04b059526 0x2c2603a8af2960f) (w 0x136a585c0f3027d 0x2b142594b0d89ce 0x12d41748640958b 0x2b144a084a30c5a)))))) (q (q (q (q (q (w 0x14bc23d847708da 0x197455d86510a16 0x10a4211859d0b42 0x202c40487bd085a) (w 0x1e2c3f0822703b6 0x1804311861f040e 0x196c3b983770556 0x4cc3554b0f8ffa)) (q (w 0x2712588cafb02ce 0x15ac2b686710b8e 0x18c25b85f9094a 0x214c2a48b111526) (w 0x1ef421684290846 0xbe43c5485380be 0x1f8442980dd15c6 0x165c1f48405076a))) (q (q (w 0xe6c40487730ace 0x75400e855d0ac6 0x167c2cd82270456 0xaac58782070ee6) (w 0xdfc3b987fd0cb6 0x211a202c3870706 0x2b8417f48538b5a 0x7540ee878b0626)) (q (w 0x1e2a4e2c2ab044e 0x89c0ea81dd05f6 0x2b8e300860f040e 0x2b8c32884bb0a51) (w 0xaac21684290cba 0x16741bb877306fe 0x2b8e1c184050b42 0x17c1de84e70825)))) (q (q (q (w 0xc115856d0e42 0x1e2c5718549040e 0x17a40ee8467141a 0x16542a0825b0572) (w 0x202c2d285470ace 0x2aec32d88090cae 0x10b421184290cba 0x10161558773080a)) (q (w 0x17a4240865d0fed 0xaac32b880b0b4a 0x10b421482c71432 0x101416488090846) (w 0x2b8e2d28a0e8b2b 0xee2587c6571015 0x14bc55d4b13806a 0x144c21684230852))) (q (q (w 0x286432e8abb0902 0x2c56211842d0852 0x26c27387ab1621 0x6b450587d30b1e) (w 0x168431386510a16 0x2c543f647ab8b3a 0x197455d87fd0f56 0x108c21684291432)) (q (w 0x2aec24e8481160a 0xb1c50c83870cba 0x2024211842d0852 0xddc1c184050592) (w 0xf141f844058b2a 0x1cc1638702893b 0x16564d683f50ee6 0x2b923d5c671153d))))) (q (q (q (q (w 0x1f4c12d8a0d08fa 0x1f4c23f8594941b 0x108c16385891432 0x1014401842d0852) (w 0x2a2e54587e0953f 0x202c572c5a51145 0x19840018aba960b 0x2c1421684290846)) (q (w 0x10a4211842d0eba 0xbe406e87e1160b 0x1d740ea81dd0f16 0x2c562148423085a) (w 0xf6425888bb0fd9 0x1f1c2be894f077a 0x2c1406e82f903fa 0x8043f0889f0f16))) (q (q (w 0x16043ae8b15044e 0xdfc2cf859d0556 0x101440188090706 0x108c214842d1526) (w 0x12c62f782550ee6 0x188c17c8b130ac5 0x1f1e2cf859b0846 0x3cc582c11b027d)) (q (w 0xdfc3f087c70f16 0x7542f785990706 0x12c43e98077045a 0x108c214842d1526) (w 0x23aa258c7730556 0x12c41198a9f077a 0x96c12a85ef1012 0x10a42168a930b3e)))) (q (q (q (w 0x12c620288030846 0x1fb43c58123118d 0x1804307862905f6 0x15ec2ba8201045e) (w 0x202423f8595077a 0x167416382c91432 0x12c41c1837f0b3e 0x10b454984051006)) (q (w 0x1e2a2cac4230852 0x180417d855d15ee 0x8040ea85770aca 0x1dcc03b822b045a) (w 0x166c2ce82ab0b2a 0x2a4c1c1837f0b3e 0x200c2118429085a 0x17922cac4b1080a))) (q (q (w 0x2bbc10c4a9f8b4a 0xc342fe88ba95df 0xef40918a8a95ef 0x167c52087ed0aea) (w 0x16543e986250b3a 0x2a4c20288030962 0x12c62118429085a 0x157c2ad86011489)) (q (w 0x23042cac59f0b36 0x291620288030fc2 0x1f4c3ae807515d9 0x10a421185850afe) (w 0x18042ae4aed885a 0x7742bb87fd1627 0x8ac116820103aa 0x2c562cf859b0b3a))))))))) (q (q (q (q (q (q (q (q (w 0x9542ae81fb0ab5 0x24820fdc59f0b36 0x200c490c59d0b3e 0x18045774b17880a) (w 0x7540ee87fd0aba 0x2c5c577c201044e 0x1dcc2cd82590556 0x167c20288030592)) (q (w 0x291425087ec962f 0x167c2ce87e11482 0x2c4a522c4051006 0xef42bd8575045e) (w 0x29143e9847f07e2 0x166c2ce85950736 0x286420288030b3e 0x108c2168429058e))) (q (q (w 0x17a42d28b0e8b2b 0x2864522c7d308fe 0x16543ae82ab058e 0x108c2168b171012) (w 0xb5c55745958852 0x29043f689210402 0x167c20288030b2a 0x96457745958b3a)) (q (w 0x24862cf87730b36 0xef43ab83071515 0x15dc31487ed0af6 0x27141c1859d0b3e) (w 0x18a40fd87ed0eba 0x24842bb85650c02 0x1dcc16881c3162a 0x9541558b170b2a)))) (q (q (q (w 0x10a421182590b3a 0x1014401859f085a 0x28620fdc2e70962 0x108c15582cd15da) (w 0x1014401842d0852 0x1604506852e859b 0x202c55d8a3f0ffa 0x194432b865d0a16)) (q (w 0x168416688090c4a 0x10b421484230b3a 0x7ec202880306ee 0x49c25f42cd8ee6) (w 0x28642c48a44860f 0xb2440482ab058e 0x7ec16685830eba 0x200c2148423085a))) (q (q (w 0x197429441fb880a 0x16742d086250ca2 0x1aaa166c42d0852 0xb322b2c1030216) (w 0xb36202880306ee 0x26341ca837f0999 0xb3431484e5038e 0x1e2c18984051006)) (q (w 0x57a266c4b103f6 0xe540e181310206 0x158c2c181f905a2 0x1ff431180370afe) (w 0xfc402f839b0742 0x13343fb8a0d07ea 0x167c2cd825904aa 0x7ec3c58313077a))))) (q (q (q (q (w 0xb341ec87d30962 0xb363f084051006 0xf943f683bd104d 0x1f842028803059a) (w 0x18842848646859b 0x108c2d0880b0cc2 0x1ff2168c59b085a 0x1f4c3e384cd8742)) (q (w 0x1fb425c849f0eb2 0x15c1898ae1096a 0x89c0ea82590432 0x15d411987730556) (w 0x1f84312857d0402 0x167c2ce84051006 0x7ec3c580dd059a 0xbe22cac37f0962))) (q (q (w 0x7542ca815f06fa 0x15c0268773044e 0x15d410082330432 0x1e2c18986250afa) (w 0x167c12c859d03f6 0x101440184b10556 0x15c48141fb859a 0xb362288ac08467)) (q (w 0x1e82202c4a11119 0x9ac2a841fb83f6 0x25c20944b184ce 0x2aac03c459589ce) (w 0xf3409789008eb3 0x209e08086aa8ebb 0x794480c6830d29 0x81c1c883089207)))) (q (q (q (w 0x180430782fa8723 0x271603b822c9243 0x211a506c05b14ad 0x1f45884a198b92) (w 0x70c4c6890d0d56 0x29161aa873c921b 0xf9a52bc49f0969 0x3cc518405580aa)) (q (w 0x154c4ff854e9517 0x202432d87a08a9f 0x2aae33486d093ff 0x2abe0ef83ab0aa5) (w 0x82610483cd1261 0xf3a570c4730a6d 0x125c29e4aed80ee 0x1a54102866a95df))) (q (q (w 0x191a589c30d1623 0x19743d04b158c3e 0x9c39047f78fee 0x4843384b178fee) (w 0x9a434c4117822e 0x257c2b585e90522 0x19bc33885fb05b6 0x18c1138873061a)) (q (w 0x48c579820700d6 0x18943f688030a1a 0x16841b386510c4e 0x1dcc39087bd0b3a) (w 0x2c5c28589ff0fee 0x37450f80029633 0x46c09e82d50f16 0xdcc0d5899114a2)))))) (q (q (q (q (q (w 0x1fb4313865106ea 0x142c58c87a10a26 0x1c842ce85a1162e 0x18fa50fc7f70ee6) (w 0x258258cc62f0672 0x19441b381ab0236 0x142c28987ed0c4e 0x1dcc3fb8a1f162e)) (q (w 0x2586390859d0b42 0x287e2a083a11325 0x1ff441d86230ac5 0x166c30f85629637) (w 0x3cc4bf4b1d8b3e 0x2c8658787a0963f 0x48c020803f15ed 0x2c6e1cd8b1a9647))) (q (q (w 0x18f2346c6910d19 0x1a341074b258b56 0x1fdc2898b168d1b 0x7544cd883a964f) (w 0x46c09e80dd05f2 0x198c1b983750356 0x2c9c3f686270ca2 0x96c12c859d0b42)) (q (w 0x2c5c28589610bb6 0x1c843fb852b0c72 0x1fb24b0c9ff1642 0xd9c32886270a26) (w 0x2c5c285859d0b42 0x25843c58a510fee 0x128445e47218e42 0x100c1ff855e92c3)))) (q (q (q (w 0x59c041856487ff 0x1c0a201c72102c6 0x196c40449ff88fa 0x286e0968a1a962f) (w 0x2072590c7f70fc2 0xb41dc481d825a 0x2c9e390842302be 0x68c0d98a450711)) (q (w 0x1c8418987f703f6 0x1cf2522c7f70a66 0xe241aa8b2991ba 0x7ec52287030386) (w 0x2cae39083130fee 0x1c8443381ad0e05 0x2c4a596c1a30fee 0x3a41b4836b032a))) (q (q (w 0x1dcc3f082d70f7a 0x70c4334b138f16 0x11ec24087d30e06 0x2c4c29a865b1012) (w 0x2c843f687f70e42 0x2c4e06e83671656 0x194440184d50af9 0x244418682070c4e)) (q (w 0x9642ce85a10222 0x2c4a488c7730b3e 0x244417581db03ae 0x2cac3c582d70f66) (w 0x2c843f687a106ce 0x2c6c4564b138ee6 0x139c47a87d313ae 0x1c0c0e1890d0712))))) (q (q (q (q (w 0x96c12c87e1148a 0xd9c0fd859f0b36 0x2c4c18b8b210fda 0x1c0a522c7a10e42) (w 0x1f4c58dc09505e6 0x68c596815f165f 0x2cc606e87f70e42 0x294a525c4e71495)) (q (w 0x1f4c23e87030386 0x1fdc59885351496 0x294e06e8721062e 0x1aac100808f0479) (w 0x4440998131061a 0x754529872103f6 0x1fb416b87b305d6 0x1c8458983171642))) (q (q (w 0x2916522878b0f42 0x299a529cb2b0f41 0x2440dc86ab02e6 0x96c0b28163010a) (w 0x1c842738313085a 0x1cf40d985329627 0x24343818b130212 0x1c8418987f709ce)) (q (w 0x20242bf87fc921b 0xef41f9889d0742 0x200c314857d0aee 0x167c2ce8201040e) (w 0x2cc659087ed0fee 0xc242fb8641161d 0x70c2b2815e9667 0x18a42be870307ca)))) (q (q (q (w 0x2cc4401805f00ea 0x16745998201040e 0x1c841898a450b3e 0x1fb43d0890d0fa6) (w 0x1a62599c7e11642 0x19bc31f87fd0b62 0x81458780191252 0xb5416d82dd0406)) (q (w 0x296c18785650d56 0x44409981310616 0x2c843f687bd1666 0x1e843908313148a) (w 0x28c441d4b338ee6 0x96406e8159047a 0x20ee39081fb04b6 0x2cd63fb81a30a65))) (q (q (w 0x11f435784cd07ed 0x25404187030d56 0x1fdc390805f011e 0x24dc0d98702899b) (w 0x20ec39e80ab0a66 0x57c08581090aca 0x24343e98403099a 0x1fb40fd842304aa)) (q (w 0x1f8459a83131642 0xbe2486c7210fee 0x159435581ef06e6 0x2ccc48681330262) (w 0x1fb4390831314a6 0x2022529c7a11642 0xf642bf87d3113a 0x15f42bb87fd077a))))))) (q (q (q (q (q (q (w 0x200c0ee82210c52 0x18cc57a82eb0402 0x1fdc2cf859d05ae 0x2c9a110cb210fda) (w 0x2c9e390816309ce 0x1e2c3b98a450441 0x2cbc11e422194a6 0x37410081d51496)) (q (w 0xb5c3d9863305d6 0x2c843f687f703f6 0xc5c529878b148a 0x2be43d087210442) (w 0x886529878b148a 0x81c401862912d9 0x25b62cf859d0402 0x2ca24a7c3a1129d))) (q (q (w 0x29163fb87210212 0x57c02f8b310451 0x7543b98b3514a7 0xcd4390831305f2) (w 0x291458987d30442 0x1f8459087ed0f42 0x291448687a0948b 0x1f4c4b6830e921b)) (q (w 0x1f841b38b0f13ae 0x7bc3fe87731656 0x159435582f903f2 0x243408881330262) (w 0x2c843f687210626 0x24363d08221066a 0x14bc1cd84670819 0x1aac1ed8b0f158a)))) (q (q (q (w 0x2c843f684e70202 0x7ec1b3838902ae 0x1fdc59a8221066a 0x1c843d0890d0f16) (w 0xd0458a880a82af 0x108c2d0873d0a12 0x1fdc295859b085a 0x55c3194a45866a)) (q (w 0x41c59087ed12da 0xbbc0ee87fd148a 0x24343c582d701ba 0x2b5a0abc7210442) (w 0x2b1429784b5073a 0x1f4c1dc8b1d1016 0x7543de842302ae 0x404355803b03b6))) (q (q (w 0x7743fe8a45020e 0x1fdc16b80dd05de 0x1c84110890d0f16 0x1fb4596853282af) (w 0x55e3fb81571642 0x2c5a562c26b0bd1 0x1e843fb852f08f6 0x1dcc3f081570fa6)) (q (w 0xc2c1b3891082af 0x55c16b89118222 0x24343c58b210fda 0x2a162738a8482af) (w 0xa3c0ea8b1b0479 0x1fdc39081fb01ba 0x2b5c58d815e95af 0x18cc1008a850fa6))))) (q (q (q (q (w 0x7ec59a838906ce 0x1fdc39083170fda 0x1e2c11083351642 0x2b5e3d08157121a) (w 0xc2c1b38b350711 0xc5c110833503f6 0xb5c08887a102ae 0x24343c5872115ae)) (q (w 0x17ec2b6880282af 0x136418483bd07b2 0x1fb439084e712da 0x8860ab850b1642) (w 0x12b417086270c39 0x2c843f6859f0b42 0x22341d0882e9007 0x243630d84e0905f))) (q (q (w 0x209e3908107104d 0x186c355804f09c1 0x188c17e88030c1e 0x57c17c890b03fa) (w 0x9540dc83550212 0x55c2858b210fda 0x14da401c7210626 0x1c840d181c313fe)) (q (w 0x16844c5496d8fee 0x142c59087ed0b3a 0x2124355459d82ae 0x2b62424c7210aca) (w 0x1fdc3de84b9034e 0x27fc06e8a5293ff 0x7540fc88490076 0x275c3fe86230f8e)))) (q (q (q (w 0x25b4390831305a2 0x16741b382210fa6 0x200c2ce83730e7a 0x1d5a168c7a10ee6) (w 0x18cc3e98b3106ea 0x167439083670442 0x1e2c3b987210372 0x1ff2110c7a105a2)) (q (w 0xa3c17681dd148a 0xb5c110873d01f2 0x1f843b982d10f16 0x9641b8859c8443) (w 0x139c37642d184b6 0x1336266815e86eb 0x6e454287d30212 0x1fb411082d1062e))) (q (q (w 0x2b9a376c7211642 0x7541c4823d06ce 0xb5c176828f066a 0x7ec06e88270106) (w 0x1d5e39081b9062e 0x180401b82390ac5 0xef41d084e10ffa 0x11f425683f507ee)) (q (w 0x25404187030d56 0x2c9c0af805f011e 0x1f4c376878b0eae 0x167c2cd81b9150a) (w 0x55c2858b210fda 0x1c8416883170fee 0x24dc4f640378442 0x100c3e9883b15b2)))))) (q (q (q (q (q (w 0x1fb40fd87bd150a 0x12e411083171642 0xec16887f701ba 0x108c08580ab0aca) (w 0x2ae01b872104aa 0x127c05581551049 0x1fb439080dd096a 0x2ae0ab850b1642)) (q (w 0x2c4c3e9896d0999 0xc5c59087ed0156 0x2ae110872105a2 0x191c3e986011619) (w 0x127c3fe880b0742 0x12e419a8a450682 0x168416b82ed1106 0x2c843f687210b36))) (q (q (w 0x108c28481570a16 0x3e43fb852b085a 0xdc39e80ab0f16 0x16ac36040378fc2) (w 0x81431e82dd0cd6 0x1dcc1878a5b1222 0x145428781110f7a 0xd9c32d88090032)) (q (w 0xb4432b880b0b3a 0x4c435581570fee 0x1fb439080370266 0x209c0c640ab9642) (w 0xde41b9825b1406 0x1674168842d0266 0x1c8459087ed006e 0x1204064870282af)))) (q (q (q (w 0x1cf40d3853708ce 0x141c055808f02ae 0x96405b852b03f6 0x196c404859d06f2) (w 0x4cc09886ab0cae 0x1fdc21684230852 0x1fb4390803705a2 0x3ec33540379642)) (q (w 0x55e023822a8157 0x179a0fdc3d10082 0x8b2110c45908a2 0xf342604239804a) (w 0x12ca12ac1170ce2 0x12542764259874e 0x55a12dc411081e 0x45c33884c100c6))) (q (q (w 0x55e544841a822f 0x3c422a84050f55 0xf1c1d442d181c6 0x100e1ab8a8e87a3) (w 0x101627f85031311 0x1304023c0470451 0x55a090c12100c6 0x22ec22a825504b2)) (q (w 0x3c409183030942 0xb4212cc82301c6 0x1154411825907a2 0x48c18184a11176) (w 0x482168c9ef04b3 0x1a2408b867111e6 0xf4632a87a4822f 0x98c11644238f36))))) (q (q (q (q (w 0x190c317834504ce 0x23cc0fd4429917a 0x199434283cd0242 0x45c35d86a30d4a) (w 0x2bcc47982288243 0x19bc3d58687040e 0x12cc21b8428885b 0x98c2f444298942)) (q (w 0x162c31783450f46 0x125c20788bd0c86 0x10a402f80710de6 0x10dc3ca81210846) (w 0x1e6c20d839d0866 0x45c26083bd0f3a 0x12cc1cd82e71486 0x96a211c4a11512))) (q (q (w 0x144c211425b8b16 0x38c07880ed05a2 0x47426084551046 0x2002211c9fd0942) (w 0x8aa214c7f30cc2 0xc8a266c22911e6 0x13b62f482af0d7e 0x10a40ea86230601)) (q (w 0xacc20c834704da 0x1a642b585cb09da 0xdac1b482d50bf6 0x81c580866f061a) (w 0x10dc21c83a9079a 0x13041d781210866 0x290c08b86e10d6a 0x48625084b305ce)))) (q (q (q (w 0x12cc090839d0835 0x115407680dd1512 0x38c52181170982 0x144c25082e701e2) (w 0x27f4411811d0846 0xfb43a6412185a2 0x1894527426d803e 0xec1e687710a86)) (q (w 0x1d8c3b3874d068f 0x1d82211c3bd0ede 0x19c40ab44298242 0x3c43b18423078e) (w 0x1284260845501c6 0x208c168811d0606 0x55e25084b30242 0x22f21a3c3bd068d))) (q (q (w 0x12840cc830b0bee 0x18bc13183448847 0x1dd44b086430bd2 0x108c0a0805f04b6) (w 0x19bc35386610eee 0x10cc21b8767068e 0x4dc25d839b073a 0x38c078876305ce)) (q (w 0xc0c25084c1077a 0x1db4168876f023a 0x48441180ed0852 0x144c25084b302ae) (w 0x1a9208ec11d0606 0x962090c349049e 0x1de20abc0f30ef6 0x93e411811d01e6)))))))) (q (q (q (q (q (q (q (w 0x1e34216805f04b5 0x1dfc1d484ed079a 0xe6c1ce8433086e 0x1154544841b0966) (w 0x19843c788bb077a 0x55c3c38117049e 0x3b4071877b0f0a 0x128425d882301e6)) (q (w 0x45e4fe8137023a 0x1ac1268197027d 0x45e4fe811701e2 0x45e08b851313f9) (w 0x4743af80f31045 0x1254205411d822e 0x195c39241578b0a 0x4241aa88b6849f))) (q (q (w 0xefc56042598626 0x6e412c425b8746 0xb4600d89b284b3 0xc0e00d80210459) (w 0xd1e22784570bc5 0x1d621a4c2ad0d29 0x150c54640bf817e 0x1a521dfc57f0b9e)) (q (w 0xd221e6c2b3055e 0x20e40ab43498562 0x1c443d187950f3e 0x2fc11541578f36) (w 0xa2c14940bf93de 0x3ec0ed828e8517 0xc2419485fe8527 0xc24193817c8653)))) (q (q (q (w 0x2f41a482db0ea2 0x1eac21682070eb2 0x19ac3a684170872 0x17dc31e40bd93de) (w 0xc9e18982f882fb 0x96e1ce83c704b5 0x106c260812b000d 0x3a4250839d04b6)) (q (w 0x108e28c8517082f 0x4ac2608041008d 0x4ae01e8228808f 0x250421984370bd1) (w 0x145c07d82210846 0x10b60188a868853 0x115e32b86550f35 0x130418682070f55))) (q (q (w 0x128409685190846 0x12cc4f780e905ae 0x2a741498a1d1046 0x2baa284c4a105ae) (w 0x159631285430b9e 0x15ba2c5c2e90c85 0x1acc343456f840e 0x10c1fa84cd075e)) (q (w 0x115422884c1007a 0x10c260459b8002 0x1a1c1e38067099a 0x42cd86bd1282) (w 0x10e28b85191582 0x25d22cdc57f0ab5 0x96c3d5459d824e 0x1594406459f8046))))) (q (q (q (q (w 0x17fe32e87a48b43 0x1332330c4570ff6 0x1a9610286858082 0x4bc10286850981) (w 0x166a340c6810012 0xdc408459b8a86 0x97601b825c8d0b 0x21da353c0371151)) (q (w 0xdc45346ab806e 0xd3601b834c8dc3 0x3a1a8c03706a1 0xdc4ab400f806e) (w 0x4e01b80128ddb 0x261a00ac0370029 0xdc05d4703806e 0x1c8601b88428177))) (q (q (w 0x226a39ec0371541 0x9844cc4037806e 0xb6c34185b50692 0x2a7402386a503f6) (w 0x1a0435b859f04b6 0xf32130c0230942 0x1a940fd82db0d06 0x167c12d86b7153a)) (q (w 0x96e01184a10d02 0x115a194c2db0651 0x1a0650e859f8a26 0x179a352c26903d1) (w 0x15943d187578566 0x1fe23b8c79d0f3e 0x19743f987f50aca 0x1a643b887570ee7)))) (q (q (q (w 0x1734100820306d2 0x1b7c439859d07d6 0x27bc3dd80431282 0x286c28b85190046) (w 0x4b42608a1d0a12 0x160435543eb8942 0x1e5431185db0a86 0x1de43ce81570f3e)) (q (w 0x21cc100877282af 0x145c28c89ef04c2 0xfac218839d02ae 0x4b426083bd143a) (w 0x1a0450d839b0942 0x55e10e81170a12 0x27bc27680e704b5 0x4b426085170a32))) (q (q (w 0x19841f584370866 0x12842848a1d1436 0x55e25084b302ae 0x96e0dc81c70e6d) (w 0x6640cf80bd017d 0x245426084330872 0x12840968043061e 0x27bc16888e3143a)) (q (w 0x1d7410e8509022e 0x1284259820710e6 0x10e25084b502ae 0x168205ec6230bb1) (w 0x81c2e688070b6e 0x1af436f88010402 0x23ec47e8642817f 0xf411541178b4a)))))) (q (q (q (q (q (w 0x67e334899682af 0x211a130c51715e1 0x115413043eb86d2 0x49c43984c1040e) (w 0x164f784a1000a 0x27bc28c85170d81 0x145c1f54127874e 0x76422a81fb050a)) (q (w 0x11c10484c1061e 0x1ae4335812f040a 0x27bc1d58005024e 0x128444684b3074e) (w 0x1702002ca1d0086 0x194c323844b159a 0x543724043831e 0x18c43108042808f))) (q (q (w 0x474386404386c2 0x95420d411d800a 0x12cc4b580e3074e 0x49e2508a01096a) (w 0x19740fdc65b0ff1 0x95632e871a8413 0x49c1d442618e22 0x9842508a39111a)) (q (w 0x49e28b85190a26 0x1c42130ca9d1551 0x12d21d4c779145a 0xb5c54e88951552) (w 0x10e632e876c87d7 0x982276c2d71539 0xfc2130c2d7112a 0x10e222ac45508a2)))) (q (q (q (w 0x45c1044509800a 0x167606e80050c1a 0x208c2ce865d0ff5 0x1ddc1f5875e8b3b) (w 0xfae4f780050942 0x8242d2858b11f5 0x19742508785096a 0x22343eb458b8a26)) (q (w 0x12d43fd80dd09be 0x12842c587fb038e 0x146428b859d07d6 0xfac18b81270a26) (w 0x146428981270b3a 0x164453d43eb8a2e 0x1e5441c839b0136 0x1e8c3cd888d0966))) (q (q (w 0x1e943b084a1022e 0x128446d80050c1a 0x27bc25082608b17 0x1e942c58779096a) (w 0x144c28c851707d6 0x1cda093c4a1024e 0x1c6c07687f314ca 0x49c08e865d01ba)) (q (w 0x47625084b50a26 0x1e1212ac51304a9 0x95407982618cba 0x128425a811d0a26) (w 0x9562898508823b 0xcd4259839b0e5d 0x7c43118a4d123e 0x128428987f30ff6))))) (q (q (q (q (w 0xfae18b80dd0cba 0x137c3ea84230965 0x1cfc0dc85130ff2 0x27bc250878d01f2) (w 0x96a211c0dd062e 0x108a284c85501f2 0x47412a83eb0cb6 0x2b2c1c44423824e)) (q (w 0x10bc1558643066a 0x128425984170852 0x10a628b851901f6 0x137c3eb84170965) (w 0x146428b84290ff6 0x98418b89ef0942 0xfac21185130a12 0x47412a80dd024e))) (q (q (w 0x247c19a872e823b 0x47608e882284ab 0x956311825505f1 0x20c42c189150f3d) (w 0xc021f5c79d0ec2 0x157c30c85a313ca 0x12cc1cd83eb0ac2 0x1c443d280dd0246)) (q (w 0x188c002876103e2 0x4743ce84a10752 0xea625084b5024e 0x95630681f104a9) (w 0xce434a836b1041 0x13b454c866b156a 0x9543bc80e905ae 0x374259839b0046)))) (q (q (q (w 0x143b087910942 0x474093879d0f4a 0x1625084b50752 0x47600780150d99) (w 0x2102002c59f0009 0x39c33841278c02 0xea62fb82ea84ab 0x11a1f5c58314c5)) (q (w 0x1e12023c00f0026 0x190220bc71b01e6 0x15042a944238752 0x1c8c079878c8853) (w 0x1c2407c870e8943 0x120437444df911e 0x7c41f544ed8a6e 0x144c3c243eb8c46))) (q (q (w 0x19c403081408a13 0x1cb228bc0f101c6 0x1c4228cc1c70376 0x195c3c7458b849e) (w 0x160028a1c8b3b 0x1bca2cfc5011311 0x68c0db85350902 0x13ce31684f28a6b)) (q (w 0x23c37f86af0de9 0xeba2d0c083012a 0x4c08e45b7886e 0x83e144820e823b) (w 0x2a9c2c78721048d 0x20c11e45cd83e2 0x16340ff42118422 0x2b72330c23d048a))))))) (q (q (q (q (q (q (w 0x3c433846818746 0x99c0f346df81c6 0x1d5e1cd840e8e5f 0x157c0e6c1cd0071) (w 0x1cdc076871a8ebb 0x1dc61d9840c8edb 0x9ac0cf4773891a 0x1e86285892e8f17)) (q (w 0xe1448d886304b9 0x90c123829506a2 0xe160f8809b0b1e 0x237a3d5c1bd0711) (w 0x20c37247bb914a 0x1b7c20d47bd811e 0x157401a8abc8f8f 0x82c2b540358ac2))) (q (q (w 0x214a3f0c5c90fa7 0x140c00a47ed8b56 0xd6c3bc47f789fe 0x2bec3be435b8e56) (w 0x114c2f247fd90da 0xfc34748038bd2 0x202e23389f89013 0x2046526891b0069)) (q (w 0x2552411c065027d 0xa5410d4827804a 0x20e612382431063 0x12da41dc2ab0bcd) (w 0x2aac2d9454b8a96 0x210e0da8a149083 0x2472424c20d1521 0x24040f348538b1e)))) (q (q (q (w 0x486133812090c7 0xfd2439c099048d 0x14142cf487788fa 0x223e155822c8b3f) (w 0x1a0244dc47d1249 0xa8414f46818716 0x229e236852e914b 0x22a61da81f90ac1)) (q (w 0x91245bc0570af1 0x26c01b88bb8e42 0xb5c46b4037862e 0x3c00986d291af) (w 0x1cbc40948f3802a 0x7c4408472f913e 0xec443d48118622 0x1c4441b838490f7))) (q (q (w 0x15fc51543858ec2 0x24462e38a1891fb 0x5d20ebc1d705d5 0x19c11542eb89f2) (w 0x9fe225827e922b 0x20aa225c4e31505 0x18a447c482b8a4a 0x22a631188a891f3)) (q (w 0x238a48ec38f1285 0xe2c3a648e393de 0x1d664f787588e9b 0x9b2497c9ef15a9) (w 0xc442e6426d871a 0xde2c48036871b 0x20421c5c38b1281 0x82c3aa45cd8c46))))) (q (q (q (q (w 0x14d629a88588eab 0x2fa408c91d1079 0x10413640bf8f8a 0x20f61a08ada84db) (w 0x12da29ac1b90a69 0x121400749378742 0x22c438a4941891a 0xfe421d83b89163)) (q (w 0x250e1d789bc87f3 0x2556391809b0fa9 0xbb24abc29704b9 0xc7c34642d985b2) (w 0x1ecc1448b2304ce 0xa3c56f830d0eb6 0x1e02346c12305ae 0x10cc1f9475b800a))) (q (q (w 0x25b642f801492c3 0x14a620e84210a51 0x3fa253c4a7097d 0x3fe4f786650cf6) (w 0x172183c4a9060d 0xf8e1f1857d08ca 0x10ee21d845d0025 0x12a616b82070619)) (q (w 0x12fe380847d0fa1 0xbea33dc12d0985 0x1bfa4bac31103d6 0x94c1b849878902) (w 0x121c209437184a2 0x26ce0918af6932f 0x24aa4f2c0750df9 0x1ba24fcc2b9043e)))) (q (q (q (w 0xd6a4fec7090366 0x25c206435b8806 0x27fe03588ca8807 0x158c2af85430b2d) (w 0xe6c2d181d51433 0x1d449285e9045a 0x472492c3e9056a 0x156a515c4910912)) (q (w 0x804462455b8b02 0xaa62eb82a8918b 0x121e243848f001d 0x2bba1d2c06d0749) (w 0x1b41f94a2d837e 0x290e22286469473 0x1e4a522c0cf01fd 0xe844ec4a4d8106))) (q (q (w 0x148427184d6949f 0x298e0d5813c94a7 0x135a2e8c5d11279 0x6644b8493d8c0e) (w 0x29964f1839292e3 0x2c42438c8710969 0x10dc2d94a7b8406 0x15d402d82189507)) (q (w 0x4643384a878aee 0x1bca089c41b0226 0x143c141198352 0x1436e4a898f02) (w 0x138c1ea84d6951f 0x171448c4aa18a3e 0x1c45834919877a 0x135c30b857c80e3)))))) (q (q (q (q (w 0x180449e4aab8c52 0x2af615d823c927b 0x4d2529c62714a5 0x18c42834acb8016) (w 0xf7c5464acd8c6a 0x169455a4a8d8ba6 0x6c09e4ad58b5a 0x144274ad78282)) (q (w 0x25c3bf4ad98f06 0x16c2b24adb8de2 0xcfc0eb43bf877e 0xf400f891c83af) (w 0x4f40a184b9096a 0xfc020856c95bb 0x26564ca814115bf 0x2b9e307861b09ad))) (q (q (w 0x2bae3cb80050f31 0x1fb2577c47f1249 0xcec3208af18c5a 0x2bc63178af095ef) (w 0x2be62f3847f0df9 0x1f6a526c08f1499 0x2a9c2c94b0d800a 0x8f412182c90e42)) (q (w 0x28345324b0f8622 0x18a40e884e70816 0xca43484a0d87b2 0xca61e7891d0d6e) (w 0x76415c8265044d 0xc3416d869084cb 0xca42e582250db2 0x16ec2b14329800a)))) (q (q (q (w 0x29862818a608d23 0x194c32385bb0e8d 0xdd418c45bb8a0a 0x3a4055437582c6) (w 0x1d1e25284b48157 0x299629781990a6d 0xf9a588c3e709c1 0x3740b4445b88b6)) (q (w 0x2c5645584b49627 0x203a58bc5150a5d 0x138258dc39d0b56 0x27c42b44b1d826a) (w 0x3b458a49f18ad6 0x2c8e235891c9643 0x2c9e2d283a1135d 0x2ca607180f10cdd))) (q (q (w 0x100a40dc1ab1035 0x120447986f509ce 0xe4c215846708f6 0x100e20f8425072a) (w 0x2aec201850b0a5d 0x10ac20f84250a42 0x23cc013871291e7 0x109428585211576)) (w 0x2c74479c41f0856 0x2c763138397072a 0xb2b826e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227352682521),(2,712789),(3,15089819494550180372486),(4,1769950938648330244),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(19,6510329881),(26,73753035317191153793925269),(27,69822882543159460287029401),(33,76472970796814341418229908),(35,1135026966690889852),(41,13825794191),(42,1035941177416278159),(56,22541666271249),(85,14647097636781151133702),(93,8043748802220925706372),(94,8449478080004806123673),(95,5111474259476429985772735637561383),(106,102266997989525),(117,29139004497942),(127,25388475337673277540712452),(137,27203708975714512362725380),(139,6789217052029919043685),(140,105562780213273),(142,981897982156013608),(144,4575067281746162917404),(147,1112492474403037332),(149,184668477859225607),(171,216195324652478471),(190,8389492787),(194,62870636581021727692275848),(197,66498963579883003948712076),(207,2250764014361342476316),(215,72846303896839356083912840),(230,623994324093648022934819766405),(231,6510272537),(232,1040449724912705683),(233,73753035317191154398240964),(235,562979093835259945),(241,454892702778163205),(242,10773132750418941878276),(243,10773348923201055662084),(244,10773348927599370608644),(253,123158255239264),(260,12952928352),(263,10847144917140509089798),(264,55617081744409742328144007),(272,62128782958640),(273,76171551048213166906933438),(274,56631425687559),(281,7969822193993922060423),(284,310774765319159813),(293,8302025743298712903840),(294,382828510462550021),(295,106113073643544),(298,123615801299341883471872004),(300,68916889154720540321357977),(301,869283249036984348),(302,12483674284),(304,106114952462388),(306,463926289976598566),(310,3689691127350883926025),(314,9002839869819446468756),(319,130302598054029),(325,4058562946884010631206),(327,3557064724),(329,46732801286149),(335,1080995317645164718),(340,7637807827213723418766),(348,59380540940324),(358,235235811283878431184983736324),(360,22542538678277),(364,32989308690452),(369,76473634987712128386293907),(370,120411020517574),(373,122608030015634),(377,53332622778385),(380,846777897163456660),(385,26391030702085),(386,8389353532),(387,6308945939),(401,4612172435777533607964),(403,7121289988698641997972),(404,10231749292887458815583119156499251983866428440580),(407,75869098218849482701185192),(413,8389091357),(419,62129655373895),(420,1783457341564592145),(422,106115557081245),(424,139100905971886),(429,139100904914972),(431,463924644199129120),(433,9298023808193663434908),(434,1135011022027219100),(440,12886466733),(442,4381532849361260321186137523798164),(450,76473007604740144639574040),(453,30226466255621554296102916),(454,8449514115399096279176),(456,56629546958889),(457,108311694327940),(458,109411205955716),(459,116008275722372),(460,124804368744580),(463,508962288800735305),(466,454903699236659205),(468,67623992074276),(470,15052980065542886490178),(471,11953940561512800755716),(476,112163609419908),(477,125358017388676),(479,132506655170695),(486,1783487578738401321),(487,12027664488512367419398),(488,15101067388),(489,12027736550504854511622),(491,1044962122311262409),(497,609136323133350497794323972231),(499,1035941177416278150),(501,1040457421158785193),(508,114912321380484),(511,8707894637619850805385),(513,532360463692366602221164175441),(514,1013431426019229853),(523,8264952076524132671509),(524,869298644079050780),(525,1837518131225526338),(527,112709740839044),(529,68723503702052),(530,113809252466820),(532,56631627382820),(533,120406322233476),(534,98967322140813),(535,309519165997544756919897989124),(540,106114147156008),(541,1076480171736342663),(549,1040455223679312073),(554,52232104517700),(555,2072672),(557,1035942826683719814),(561,131957302001805),(579,1085487370991116421),(588,72846340826363998915141768),(590,463918595744276548),(592,8855247886883912065045),(595,51683154124822),(596,56628405936150),(600,55531914371117),(607,8486403073003550941265),(614,88255274414892394825711620),(620,999917878962077846),(623,810733705034899477),(628,554661821920362761248994148500),(630,5608458778882961834008),(632,2147688456),(633,563001636575395866),(634,74357940935342691024781490),(638,1013430877135978650),(644,1008905278953545780),(651,1012660644244222222400554704913),(652,123705863905308),(660,123160269340877),(666,725165861938012254),(674,15436906723),(676,981902380337037398),(677,3726688205987186515988),(679,88255311515560969450618884),(685,73753182900152593737654468),(687,1062977070777794724),(690,132506655170726),(695,60480052314153),(696,5071206587893929989214439466221718),(697,75566940564452161588019367),(701,1071984270166769830),(709,10201563160),(714,70125630574459423940616337),(717,9003096605238333579460),(718,106114952691764),(719,1139532215585603741),(720,6678482547141717557264),(723,508962289807368260),(730,3288719382),(731,11953981107103586623492),(733,626473226745062782681079849108),(735,1135039063399366828),(736,1080994217999302828),(737,1135039063399170220),(742,70126147047260292071727273),(744,74357830281905344760897734),(748,9002880402216092672153),(767,16913277052),(772,6383316631413488566420),(774,101716973527080),(793,4161183782),(815,27491079413798),(816,4888516330822665503396764843049092),(818,1751936540138848260),(819,7121298997547969544253),(820,213858904293420),(821,1787965337157812228),(822,46732801245204),(823,1823994134176776196),(824,1842008532686258180),(825,7748447747163028619411),(828,3350793),(829,6308945990),(830,3350805),(832,27203967239142594794635270),(833,3252517),(834,12953575596),(836,3350821),(837,3186983),(838,3763527633344072458260),(839,252559716987521837668862312452),(840,76473561133181838802059428),(841,1751949738305486914),(842,217707194990636),(843,1769964136814968898),(844,222105241501740),(845,224854020571180),(847,12818202662),(848,59380540940356),(850,10773389486384832880644),(851,103915996954781),(852,3350845),(853,623995533130310267332200071364),(855,1031423831812808851),(856,3252549),(857,3318085),(860,3252551),(862,1824007332343414850),(863,8389009453),(864,1783474935697080386),(865,16980508784),(866,8892371097102147199126),(867,2072688),(868,1015920),(870,756685010740740136),(871,1026900988382969956),(873,900800198816596040),(878,80273342496852),(879,15089819494548301324294),(880,106115557138606),(881,105562915258500),(882,1134987379439861884),(883,1080944183911415920),(886,106115355779217),(890,657604719426961424),(897,539803519761609985081052635269),(901,69823878703367138647023751),(905,684627416702812184),(912,106115355779241),(915,65289115463598735545761925),(919,88255274563517779733061636),(926,1013429776952729733),(929,55528894308372),(930,900803498021822473),(931,5704417299),(932,95508275970799701485330437),(933,963850593599782998),(934,30225949719762040749342724),(935,463918595274121235),(936,4094124070),(937,60480052248614),(938,6912614447),(939,8560226109437932273733),(940,21761550277852453192908804),(941,12080308276),(942,5111761501465224958596606862622853),(946,1035908187637710950),(950,8264843990133075779605),(952,65289669028073076425818245),(953,68010047270111171421732997),(958,810728206269186100),(965,4021664959535279095836),(969,1008886589873487968),(976,1126035159524434015),(979,486444289657053225),(981,58337681405931764137042065),(983,6644473876),(985,4026966036),(986,68725181653069),(987,98966516703367),(989,563012083076866116),(990,9297920205609078169724),(991,6493974569610130817105),(993,7047444454062500708488),(995,222854899623069645707736686598),(1001,60480052543535),(1008,62129319985199),(1014,309519165997544756919495245870),(1019,1013431426018943123),(1022,35893233106139404576725856351138398260),(1025,62129655373872),(1028,252559716987521837668862337028),(1029,114912320364612),(1031,68726725189700),(1032,2028451433748703268921389000736772),(1033,46733271146521),(1034,1013428127148458119),(1035,1040450275608510671),(1036,56629546762262),(1037,436895896656093206),(1038,6308945958),(1039,4161183766),(1040,5838979125),(1041,328776518169952263),(1042,999917878962176150),(1043,3136216737647807332357),(1044,60480052568134),(1045,120410953269398),(1046,977365238222078024),(1047,55531042054180),(1048,126455716831366),(1049,74357498236005668642955430),(1050,8523368657784919367830),(1051,101716972601368),(1052,70126183868677649702387846),(1053,97314363261008),(1054,68725181423645),(1055,7969862734086948462728),(1056,33853944789819433645621292),(1057,62128916733969),(1058,101715093651496),(1059,27203708975714514577506348),(1060,255035597508841480335642476548),(1061,968384434159108228),(1062,55616491367525793297227912),(1063,689132662241525788),(1064,8560262140434176327816),(1065,1040457421494231175),(1066,810736453881167924),(1067,963858841211764822),(1068,88521223381088),(1069,46733808001044),(1070,9076798001593164415123),(1071,9224371956933029240979),(1072,8560158544446727987336),(1073,30225285519868054475153412),(1074,68727060865084),(1075,64987179116064012466552977),(1076,65289410679057909309161617),(1077,7121289990348647751840),(1078,65289410679057909577621637),(1079,562979093835186205),(1080,46733271146516),(1081,70125113957525223174865041),(1082,4026966052),(1083,436889300727111688),(1084,8389099579),(1085,76473561146694288360972489),(1086,59380406575172),(1087,59380406591556),(1088,9002857885867424587923),(1089,46734747541533),(1090,1026930679088848965),(1091,62128917127200),(1092,16845750444),(1093,62128917299217),(1094,55531042127945),(1095,97309530816520),(1096,14026547232),(1097,8855464086055177527368),(1098,68726255427661),(1099,68727664648261),(1100,9999917124),(1101,436889300593090577),(1102,508960089106333704),(1103,46732801245209),(1104,6644285478),(1105,68726725189652),(1106,1080995317645164711),(1107,62128917299279),(1108,8560320698774204096645),(1109,8389287996),(1110,68725181546556),(1111,454910296977907782),(1112,7379400274594278998037),(1113,382835108740366361),(1114,900799097895395409),(1115,74357498236005667501695111),(1116,62871559003799854209179781),(1117,70124818818631641123307656),(1118,563017029335531597),(1119,14966071328),(1120,13221142610),(1121,22542136057863),(1122,12819161110),(1123,3557081110),(1124,5570347030),(1125,238708374114467845),(1126,62870636653085369849487502),(1127,8389099571),(1128,68723503702036),(1129,39881383643390443131807643919503704200),(1130,62870046267194771252543621),(1131,46733271146525),(1132,562996686222671901),(1133,9999917138),(1134,6510329885),(1135,68727664943205),(1136,563017031214342189),(1137,15717068780756244143063044),(1138,67626274054214),(1139,60480052420678),(1140,495452589698629654),(1141,8523413684433733386406),(1142,74357239914028594649227462),(1143,9076811514592278274246),(1144,454910296507842580),(1145,8228216211067687174257),(1146,869298644079460476),(1147,8412616123095850827796),(1148,1071983720276877513),(1149,68726725320740),(1150,9003096605238333579428),(1151,58337681387915716360143005),(1152,161082346160172),(1153,17531343052985563626119172),(1154,508946894630821896),(1155,508946894631018513),(1156,7969930299079226622021),(1157,846777897163235461),(1158,9076798001593164652694),(1159,846777897162416149),(1160,279808000370424893023302664236),(1161,105014636109975),(1162,328789163828887559),(1163,9076843046387410083975),(1164,4990067044145435728508737131765831),(1165,1022420481855627428),(1166,3136320334185749331972),(1167,1022418282630906004),(1168,1112492474403037348),(1169,1013428677844189334),(1170,4949502223727066353872110811947025),(1171,508966136420106257),(1172,8449437547608159715461),(1173,60480052568102),(1174,1013428677844287638),(1175,15717068780757343856017412),(1176,56631627399206),(1177,8855121781692070961176),(1178,1080943081043664937),(1179,454910297112125460),(1180,8855337954475728314409),(1181,8855337958878606925848),(1182,1103503968993730758),(1183,1080969473349263401),(1184,1013429776953188485),(1185,97926681147474005497282564),(1186,9298185943824139460677),(1187,46733807820825),(1188,508960089106317320),(1189,62128917159968),(1190,90716488089668),(1191,6936804533558808584265),(1192,1085494518957662409),(1193,9076766473646993752159),(1194,8855198339041673674776),(1195,105015844151468),(1196,1787965337627713540),(1197,7121289990348714803263),(1198,2072660),(1199,15053052124237241393218),(1200,364833905914200072),(1201,60480052568105),(1202,6510305312),(1203,277331515718263861816842534956),(1204,46734747344921),(1205,696387),(1206,75566055071188231870718099),(1207,59929088598036),(1208,52231030382612),(1209,46731391868947),(1210,73751596286481079238762665),(1211,4160954387),(1212,17593863929875),(1213,46731727372293),(1214,328785314934104086),(1215,2147688468),(1216,56631426072617),(1217,972895731106570441),(1218,62128917176352),(1219,8412363878087015538769),(1220,119860593524928),(1221,1126030763626258622),(1222,65289927187903518518485139),(1223,1837530776884232224),(1224,4161159193),(1225,563012082607079492),(1226,3800484196624749502471),(1227,72846340893922941464002696),(1228,4132331908230449299472),(1229,68727060865060),(1230,1825610005946804675125287456178204),(1231,53331683303456),(1232,22542136057873),(1233,123315045795676741238923330),(1234,277325772619590373231991210000),(1235,55531444805705),(1236,3355754521),(1237,8523395679932775022793),(1238,360328107062009881),(1239,563009333827764284),(1240,108312969494662),(1241,47833453740057),(1242,72240106916522971331068040),(1243,53330542067735),(1244,1044962120431952038),(1245,1108016365452378302),(1246,6107603012),(1247,74357719596934553157623974),(1248,56627600588808),(1249,56631627472937),(1250,328789163828871193),(1251,999917878961684551),(1252,14647097636780345917465),(1253,110620881945344067928195118),(1254,53331481591825),(1255,648571678293106761),(1256,9261364504478491115668),(1257,9076798001593969074199),(1258,103912238129220),(1259,6789217039383924482121),(1260,563012082606972996),(1261,15053052124237241270304),(1262,8389492827),(1263,8523395679932774949014),(1264,74357498236005667501834374),(1265,8560262142083443769477),(1266,8264789916149677891593),(1267,7969916788280344584325),(1268,8523395679932774531204),(1269,15089670863666976956420),(1270,85771571437601),(1271,67),(1272,98531513046213137300832328),(1273,277331515718200808123054522372),(1274,56629009989679),(1275,56628204453895),(1276,4058770141607484596265),(1277,9076798001593970114583),(1278,5756068777312087449624),(1279,238713322386694149),(1280,55531041660933),(1281,119859250946199),(1282,436900845800595473),(1283,65289410679069454651039877),(1284,454910296508121096),(1285,508960090515644448),(1286,574474001627545014367587459225),(1287,508966138030718993),(1288,7785431306752970793092),(1289,1080973868241920017),(1290,62128916791313),(1291,508963389319012425),(1292,604187283428337088971148689572),(1293,6510272597),(1294,6308946005),(1295,4612194981816908292169),(1296,7969822190145161560199),(1297,2535581007851702181247616786006022),(1298,6493974569610265034833),(1299,62128917299273),(1300,53332153073696),(1301,8043721778971679006760),(1302,68010268698602296885616785),(1303,1319604174077919298),(1304,55531042054164),(1305,1013428127752831126),(1306,1677860872),(1307,6510272541),(1308,328801260268625925),(1309,62127776063527),(1310,544759511306622050728527675525),(1311,563012082606710825),(1312,8781695141208057897161),(1313,76473782561661419192361148),(1314,25388475337674377253666820),(1315,8449437547607555735699),(1316,8523368657784919343254),(1317,64987179224159199817810068),(1318,8264902537481343279200),(1319,563012082606973001),(1320,4161183769),(1321,1013428127752855750),(1322,9076798002144061571207),(1323,14160666644),(1324,328780366661992465),(1325,8254898198),(1326,4381478367606713826228097866858628),(1327,46731190542358),(1328,68010268680581851062206621),(1329,53327991848980),(1330,6510215231),(1331,968373436022988947),(1332,1139544861982818492),(1333,65289669010057028514816133),(1334,8781695141207319584934),(1335,1135039063399170237),(1336,9076798003793396162695),(1337,999917878961578119),(1338,1062977070777794597),(1339,1108005919353659542),(1340,9076798003793396162710),(1341,19949416044134857900703748),(1342,65289410679057909309161607),(1343,1648379043718479911),(1344,1013428677843796115),(1345,13429734148748914237484),(1346,64987179224159200287596694),(1347,74357719601440902301991080),(1348,14362771508),(1349,454910296507981849),(1350,1044962122311327951),(1351,80273342496855),(1352,19949416053143705013501956),(1353,981897982155882520),(1354,1080925486777049109),(1355,554661821920322225003855773841),(1356,68723033915437),(1357,131957436235919),(1358,47834259144711),(1359,563012083211083824),(1360,9076811512392852299977),(1361,9298059812248247607377),(1362,454917444139032612),(1363,1031430430090764457),(1364,222854899623069645709615734790),(1365,71939609662750368669941926),(1366,9002961468658854166676),(1367,454917444138770437),(1368,178283314408939000453610389508),(1369,1319590975911280644),(1370,2028404386586195586886435954900998),(1371,508967237542551600),(1372,123615321494837635043082244),(1373,1008926177124515936),(1374,58337459986447837458366600),(1375,74357719556396108056346774),(1376,27203708975714511892824068),(1377,53331213156369),(1378,508950742452011053),(1379,60480052051990),(1380,60480052076566),(1381,83573018345605),(1382,138003743482060),(1383,67103352950413652806238343),(1384,65289410719601851297374341),(1385,8560329705974398263431),(1386,20771479616315401206964439781539463174),(1387,17593863946245),(1388,7896017195603253952540),(1389,6641516992599805034512),(1390,3136297815085148217364),(1391,56631425572871),(1392,53331481927712),(1393,4612194980717127925777),(1394,563012082606972948),(1395,999917878962077875),(1396,563012082606833700),(1397,1753280),(1398,807162900397201507375384698886),(1399,604187283169807904524934127633),(1400,37783470270965980770877486),(1401,56628070391816),(1402,56629010014249),(1403,309519165997490707126494281757),(1404,67705159069679699609854000),(1405,7969822190145161552008),(1406,6510215185),(1407,62128917127185),(1408,56629009915929),(1409,53331682893841),(1410,1677885448),(1411,13745371881480),(1412,463910897015136273),(1413,382835107062530056),(1414,15033172055),(1415,569512871483514114816647397512),(1416,4990042282019698233650276585357446),(1417,7969822190145161461781),(1418,68725181480980),(1419,6510215247),(1420,68726724976693),(1421,563012081533165641),(1422,7932784579111810007153),(1423,46732801212441),(1424,562996686692261913),(1425,279800141614687102589108011012),(1426,68727664943181),(1427,4612194980716322824252),(1428,14942245541958624911366),(1429,7932757550916841644057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080269,get4 s2080269 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080269 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c431b88eb0b2d 0x9d417f86ab0c3a 0x8043be86230cae 0xc2c18782d505ae) (w 0x139c0a4815114ca 0x176c5958a930806 0x10944c483930732 0x44426b841f0856)) (q (w 0xe5c1ca88f309c2 0x139409a41498c4e 0x10940a48abb02a3 0x135c270841f0856) (w 0x189c1cb839511e6 0x293c32b86e48293 0x2c7427386d30dba 0x10944c481490d9e))) (q (q (w 0x23cc26b841f0856 0x5263138397072a 0x238419f81e10751 0x52454785488753) (w 0x526212841f0856 0x17a435f82870645 0x2952143c63b0bc6 0x146c52a44038a3e)) (q (w 0x13062fa84c08a3f 0x74e20581d30d55 0x181430884431485 0x40c085874a8b2f) (w 0x22403e874a8c77 0x20c047874a8d57 0x17461ef85d08d9f 0x1d2e065845f0181)))) (q (q (q (w 0x22dc4f048f3837a 0x18a41ef88ec916f 0x278618a8a4a91db 0x34e06980d70311) (w 0x29ea0bac4f702e9 0x2042074a438672 0x5e43214a8f87ba 0x16b43214a938646)) (q (w 0x120a1a1c343163b 0x120e29b853308a2 0x29e2595c1b31585 0xd5c537451b8a36) (w 0x29e63da853694df 0x2ee05d83d5001d 0x28f621085031479 0x2da596c10702c1))) (q (q (w 0x4c43be4b2f854e 0xb040ff4b318266 0x2cd616d8a7a9667 0x1bc259bc2b30bd1) (w 0x27b42994b3995fa 0x2cf64e486c09677 0x174259fc0270f09 0x29c41f345d18c52)) (q (w 0x11945974a7185ca 0x2cbe28a841a88cb 0x2d0603680650cd5 0x14da5a1c4e51511) (w 0x109c2834b45834e 0x129453d830c8a0f 0xf043404b478bfa 0x89611289f69693))))) (q (q (q (q (w 0x1de24fbc0230715 0x27dc25a4b4b8cae 0x1d5c25949f78966 0x135c1de85688eaf) (w 0x10322b4c49f0bf2 0x2445084b4d810a 0xe8c01084b69423 0xe742594b4f83d2)) (q (w 0x17462bf85d096a3 0x8ca5a9c4690a5d 0xc5c3c288551686 0x440bb810e9687) (w 0x15c041815f0016 0x139c56c4b55862e 0x12942518b4895b3 0x1ebc25a84b90ada))) (q (q (w 0x3744278ad90efe 0x1cac0dc823302be 0x80404183170076 0x8ce10a878900ae) (w 0x1e0a56ccb2b0efd 0x2b6656c84e7146e 0x2b645a4c10f02c9 0x2d0c5aa81c30de2)) (q (w 0x2c18b80570106 0x8ce11981770022 0x234a561cac30efd 0xdbc59c80af0552) (w 0x1e343bf847b0a56 0x19840ff858f0e56 0x95c15d82111176 0x20c18b800b04a2)))) (q (q (q (w 0x2bfc37841ff8466 0xe2416482c70f1a 0x7fc1a681b9062e 0x1a120ffc77f0e56) (w 0x7fc1bb823d03da 0x7fe1198083062e 0xaa61228b330485 0x7fc154865b0b25)) (q (w 0x8cc04183170016 0x1e0c0998a8483ff 0xc5c0ff8781000a 0x1c2a0ffc72b0372) (w 0xaa60ff831710a6 0xb262a1858315a5 0x1e1c3bf8a4f0b39 0xaa400287830592))) (q (q (w 0x8cc0ff81af0f1a 0x9843c083170106 0x4cc087815e835f 0xc5c544800b0022) (w 0x43e0d781770106 0x2c00881331691 0x6bc0bb8083062e 0x139c56141af9512)) (q (w 0x1bc40d7875b0f06 0x43c0d188550386 0x3c448e84b2821f 0x7fe2878ac0835f) (w 0x240a119c3e51491 0x99c2aa42a98962 0x15560da8a588593 0x2da2cec469133d)))))) (q (q (q (q (q (w 0x2d0436046618546 0x131c26586508e17 0x340838a3c898f 0x42438a44cb8376) (w 0x24da429c77f0e62 0x21561d085a510fa 0x190c2f9822515a9 0xb5c3d980e50c82)) (q (w 0x9c44ab487d8682 0x7414742718656 0x1662195c8cb01de 0x12bc27a48bb8a86) (w 0x13d60a486e6895f 0x7e400783b70d21 0xedc2b146918c46 0x23aa373c62303f2))) (q (q (w 0x43427a48cb8c6e 0x143b54105820a 0x1fc446c873492af 0x1cc24cfc7d90f06) (w 0x23663e487d711b2 0x13ca51ec3a110fd 0x161420844f38946 0x29261ca839309ea)) (q (w 0x5223c5c31f0f15 0x188c0fc82fd05c2 0x19643d14a5985f2 0x20a256cc79b1587) (w 0xc3253fc93114fe 0x24da107c30b041e 0x1a1c3328b29094a 0x1b6032806d0cfe)))) (q (q (q (w 0x21ea0d7c1af0971 0xd4c4ba487b8c3e 0x147e255851e926f 0x232a197c603065d) (w 0x18c42dd46118c22 0xdd627383748b77 0x2d1a465c073160d 0x874577438f871e)) (q (w 0x30c14c80b692eb 0xa545434aef8196 0x13d214ac5f10aee 0x9441b14a87801e) (w 0x50408f86de86c7 0x1b7c4bc4aff8286 0x197c11349798ce2 0x16041da85608cbf))) (q (q (w 0x4c40998792960f 0xc8418f830a9653 0x150c2c088329667 0x42c19348338c52) (w 0x189c2908a549673 0x7c41fc82949687 0x150c314857503f2 0x188c2bf859b11fa)) (q (w 0x1ac078813e852b 0xfe60398a3480d7 0xe540b6813101b5 0x28a206dc0bb07b6) (w 0x26720b6c481035a 0x18f4599826b0b56 0x143f8459b8c82 0x267627288fd8fca))))) (q (q (q (q (w 0x2cb2514c94507ed 0x81c40c4a358122 0x2d1e53080ba965b 0x42c0b481c70f49) (w 0x139c4ef499d933a 0x42c08186e493bf 0x22403e86e49693 0x4cc09886e496ab)) (q (w 0x2d66417880096af 0x68c29988150ff5 0xf6c26c850b150a 0xc5427381030dca) (w 0x1f9400287f116ae 0x17b45204a858216 0x164441c89e3048e 0x12040e187068bdb))) (q (q (w 0x68c40685370f4a 0x17b41ec883896b7 0x1fec48f8b5b0b22 0x4cc5ab899d03de) (w 0x139c18a89e102d2 0x26c3f280050fe2 0x180c4e845ed950a 0x1b240d38a0a9073)) (q (w 0x14843fd87a50832 0x17b43eb86510a16 0x1f9400287f10c4e 0x26741b987a4933b) (w 0x27463038aac933b 0x1e9447a837d1369 0x20e44ce87bd02d2 0x5ca1bec31505f2)))) (q (q (q (w 0x2094196817f09f2 0xdf40988673131a 0xbe43f280050fe2 0x2d120bfc31513a2) (w 0x1064364832d88f6 0xdf62f687d70f4a 0x1ef455186af1451 0x17b43eb805f012a)) (q (w 0x2a8c29b44198fca 0xc541be82f889f3 0x13941be87fa8d5f 0x143f882f902fe) (w 0x13e20bfc7e5062a 0x17b43d281a30386 0xdf420c815e86fb 0x143f88b57062a))) (q (q (w 0x10660bf81ef0fca 0x10643fd84e51259 0x7bc5ab86e5095a 0x1f9400287f102fe) (w 0x7540f88b5882ff 0x1fec2f687d70d5e 0x4cc041816509ca 0x143f8831502fe)) (q (w 0x221c406417f8fca 0x295c5a144198fae 0x1b9406e80050fe2 0x5fc0aa810b0206) (w 0xdf61be87fb0fca 0x1e9432d81a70831 0x13943fd81090e82 0x42c5ab837d02ce))))))) (q (q (q (q (q (q (w 0x5fc08187bd062a 0x17b43f280050fe2 0x128c252868082ff 0x29f218ac4b9096a) (w 0x1b921bec13309ce 0x2a8c58144198056 0xd2c0b945ed8e0e 0x12b43398a59017a)) (q (w 0x1f45aa8b4905c2 0x20ac31189250e0e 0x22744a483bd128a 0x1fc40bf877700be) (w 0x11ec1f487e5000a 0x69c3a04673901a 0x19cc0af81090a6e 0x1e9432d880d08f6))) (q (q (w 0x19cc18987a48ce7 0x196c513880c8ce7 0x145436046af8f4a 0x2d44357850f0f7b) (w 0x8142fe82dd0cd6 0x2d5c187830b0032 0x1fc43e286730222 0x1f940bf8777000a)) (q (w 0x16a405f82268ce7 0x11ec1598b3704d2 0x2b84423865b101a 0x66428785150f4a) (w 0x1ddc3e2836b06d2 0x2fe3fd867302fe 0x1fec05f8a270d91 0xdf44c686e4817f)))) (q (q (q (w 0x1fc4273831315a2 0x1f5c3d287e5000a 0x4c454040bf817e 0x17fc05f45a989ca) (w 0x12b420c89d0817f 0x59445f84db14e6 0x1fc431383130346 0x1e940e387fb000a)) (q (w 0x14c220cc7e5017e 0x137428583db1546 0x2d2446d849f104a 0x1fc431381c30346) (w 0x1e940e387fb000a 0x106620c87e5017e 0x11c23387711545 0x135429285270a62))) (q (q (w 0xf642f640478a16 0x24f41de8b2d100e 0xef457389288a63 0x1d444d83f5128a) (w 0x143f887d71546 0x1c1c189817f0eee 0x1e940e387fb0386 0xbf22f6c7e5017e)) (q (w 0x201a2ffcae70702 0x17fc1de83d9165a 0x52c02385310bda 0x10640888b57028a) (w 0x68c3bb80050fe2 0x1d040e1831302fe 0x71c3fd87e50372 0x13e2023c0bf0f4a))))) (q (q (q (q (w 0x143f8804709ce 0x1fec3f281c30346 0x11e05f87a5038e 0x2cba05fc1f110e5) (w 0x1454453417f92ca 0x1066320864315e2 0xc2a27cc48115f9 0x143c31e87ed0642)) (q (w 0x6641438515032e 0x1dec20c85370a5e 0x14bc3d085e68643 0x139c1be87fc8a63) (w 0x69c387872b15b6 0x17b60d1877f0356 0x1a5c5a0896107e9 0x172e2e586d90db6))) (q (q (w 0x1de2339c3e711dd 0x70c43446af8cba 0x1dc65a5878e8dcb 0x17a23d0ca931145) (w 0xabc3498a9f08a6 0x3b41a2819f0d46 0x190c45181d90c5e 0x22544ee88fb11be)) (q (w 0x1e043b885a50ef6 0x2b6c48444538e1e 0x139c130848110fe 0x169451e877f07b2) (w 0x1e043b887790f12 0x119c229875b0f06 0xf64273840c84c3 0x27643bf8adb0736)))) (q (q (q (w 0x119c3c08a4f0902 0x169413085e88d47 0x1e8429b42618ee2 0x2a2435787850d46) (w 0x114c3b887890b4a 0x1e0413082b3055e 0x16944fc8a9e84c3 0x24441d3878088a7)) (q (w 0x1dec46f862d0c5e 0x169415c81d90d42 0x9863b8826108a6 0x237a229c5a51345) (w 0x16944ee88470c5e 0x141e20e85068d43 0x1b5c20d85b313b9 0x3f625280fc8b67))) (q (q (w 0x1382351c0610cd5 0x18c433145738ae6 0x1b045a08afe8eb7 0x2b842ce89730836) (w 0x21343be477192ca 0x1dc60d587708f43 0x17e418689d30ad9 0x1de22b6c5fd093e)) (q (w 0x6644c747fd8cb6 0x9ac1b5831f0d36 0x1e3c3bd86410c7a 0x1ac41e6484d9696) (w 0x27dc0118221075e 0x18b431784b50966 0x69c19048698bea 0x1d7c15785e10a6e)))))) (q (q (q (q (q (w 0x8e2190cb4b0f1e 0x25942174239803e 0xc842f3852d0472 0x984434863d0a2a) (w 0x1d7c3c68b4b0f1e 0x81c41987888643 0x177c0ab48738402 0x12cc01183210e9a)) (q (w 0xc3c2fe82dd096a 0x21a431e884d0612 0x1dfc4398b4b0f1e 0x1d7c3c682610f0e) (w 0x228c0bc828682af 0x1ed42d5863d0c86 0x17d44fb417994f2 0x250a143c9dd0c7a))) (q (q (w 0x19fc34386930d66 0x8ac113801d0d4a 0x14bc23682870bc2 0x1e3c439817902ae) (w 0x1e1c3bd877f1696 0x55e3af878d04c2 0x5e623d850f0a5d 0x65c0d38a5b0b35)) (q (w 0x14bc29b877b14ca 0x11ec29781790a2a 0x1de40ab86570f1e 0x1e043fe878d1512) (w 0x16e42f841578f0a 0x142450e878082f3 0x6b442285ec84c3 0x1e0c0ab821d0f0a)))) (q (q (q (w 0xfa4299832184c2 0x196c3c645098f0a 0x14243bf852f08f6 0x1c3a284c7790f0a) (w 0x1d5a284c509167e 0xc343c485fd07b2 0x47c0a0803f158e 0x17743c388110b1e)) (q (w 0x264233877b0b4a 0x210c37888870efe 0x2b7407180f102ae 0x29e4284853708a2) (w 0x1e143c08b4b0f1e 0x16e638782610f06 0x266c22984b113d5 0x18f432182870be6))) (q (q (w 0x114456e80f10b72 0x1dec53c8537110e 0x1c3c2848157043a 0x1e143c08b4b0f1e) (w 0x16e61008832850f 0x1e1438781ab050d 0x1c3c0d58784850f 0x106c28b89a48bdb)) (q (w 0x2b7428787710236 0x17b453c853708a2 0x2d2c3c0878f050e 0x14243c2877b0e1e) (w 0x32c017877c850f 0x70c1638afb02d2 0x1dfc3788adb09ce 0x1e14233847b0902))))) (q (q (q (q (w 0x43c18b82610f06 0x14dc3bc8157050e 0x145e3c287fd0f1a 0x145c14383e90641) (w 0x27c59887a08643 0x1bc439582c711e6 0x1e340d184f9034e 0x9843c187850a2e)) (q (w 0xa1c3bc810f062e 0x199c20c45ed82ae 0x234c05b828106de 0x69c378872b058e) (w 0x1e143c6877b09f2 0x1e3c08783170642 0x145c0d187790cae 0x10662f68157050e))) (q (q (w 0x2cc43be83bd10b9 0x106402f808f07ea 0xc843bf8779021e 0xa1c285862702ae) (w 0x145c29682610f06 0x1de432d87850a12 0x55e0d1897e821f 0x43a130c11f1045)) (q (w 0x138c5a3410f8d5e 0x1562308054850f 0xc863f388dd0e69 0x1eca20cc2030cbd) (w 0x20bc41644618682 0x145e370810e8a13 0x1ecc39a80f90fb1 0x17b6553810e8a5b)))) (q (q (q (w 0x15221abc357021d 0x4a28ec51d0a46 0x2022201c51f0806 0x16943d3452386d6) (w 0x17c609982328a93 0x2cd215bc69d056d 0xce443c465f85ba 0x1abe08d8a628d3b)) (q (w 0x482359c209152a 0xc341858b330512 0x1b8621b89f28243 0x2a6421186430a9a) (w 0x23442fa80fb0966 0x1f8c378c2d70c82 0x4ac186470f901a 0x3ec34c8a7b0cde))) (q (q (w 0x7743a1841901d2 0x225c1d7412b85ae 0x1ac425a84b90bea 0x8a41a482e903b6) (w 0x744402820715e6 0x17c042870509ea 0x1f5451a816110ce 0xcfc09583410e7e)) (q (w 0x143f787c10672 0x81c41988048693 0xd24088830d0402 0xb5c3ea80050fde) (w 0xce419f812b0ffe 0xd0439f81b90f82 0x1c3c3f186b30e46 0x143f7412b901a)))))))) (q (q (q (q (q (q (q (w 0x4ac395c4e70693 0x1f8c35987230faa 0x255439581688257 0x1f540958775062e) (w 0x1c3c1a0873f0372 0x1f8c3598723101a 0x153401d874c8257 0x13d42528437004a)) (q (w 0xa3c25a88a30972 0x1cae06e8101020e 0x12e4012854d13e5 0x4aa3a1c28f1146) (w 0xd0439f87e30e56 0x1acc391880d0e1e 0xf645a684f48257 0x2372359c4e703a2))) (q (q (w 0xa24424470f8a16 0x1d5e16b881f061a 0x28d40b0808509e9 0x1de63138a768ebf) (w 0x13d2095c6c70255 0x1dee503898d06fa 0x1fba3beca2109e9 0x1f8c32e87f91436)) (q (w 0x10cc08f82cc8eff 0x50c25284a3003e 0x251c299813d0a6e 0xb360d880ed096a) (w 0x1a603489790835 0x1e0618984e70ef5 0x273428a806100d1 0x1f04299814112ca)))) (q (q (q (w 0x1c8c3f181ad0236 0x1f8a3c1c78100d3 0x1e1e3e08785859a 0x120a3c1c7830ff1) (w 0x1b1c365880d14f2 0x1e0c3e087e31392 0x1dfc3c087230356 0x43c32e87f90faa)) (q (w 0x2fa241c7750256 0x120c18882c70b1e 0x19743bf87830e0a 0x2fe3ea812b021e) (w 0xe244d48335119d 0x218412286850402 0x1cfa241c6c90622 0x25dc06f836711fe))) (q (q (w 0x20142a089951562 0x4f456b84830b12 0x50418882c70132 0x2fc3ff80030eea) (w 0x46c3c181ab0e0a 0x1f043ea87810e46 0x19743fc812b021e 0x1e1439f40bf8efe)) (q (w 0x1f040e181bd0e46 0x37e05f865d0ff2 0x97434288890665 0x40c0988a4a8907) (w 0x1b2e45f84d88d8f 0x1e0e27383db0266 0x42c0f78381064d 0x1fe4363878309ea))))) (q (q (q (q (w 0x1fe403483110346 0x1f5406f8705021e 0x2fc3bf865d0256 0x37e3c184f480d3) (w 0x68c0de89a10e09 0x1e0c3c3873e8f07 0x67445047838eea 0x20141038b2d1302)) (q (w 0x142c2ff83bd07b2 0x188c3ba81a30a66 0x42c08180de8bff 0x37e0d187f9021e) (w 0x1c8c27383130bfe 0x17fe08787f90f06 0x5fe34d817f0a65 0x106447d85b10b5e))) (q (q (w 0xbf417c82d503aa 0x1fe4406833b0f82 0x68c32b83810e7e 0x1e163ff81b90626) (w 0xef41ec8a7f1009 0x145434b893d0db2 0x14cc4b28a790a16 0x1e14310880d0fc6)) (q (w 0x1fe408787c101be 0x17fc3ff84e70346 0x1a43ba87830e46 0x19743fc877f017e) (w 0xe32034c7d50256 0x145456e40bf8136 0x6ac079853314f2 0x168c1cd8a7481bf)))) (q (q (q (w 0xe3602387248257 0x1f9a0fac1f51671 0x38455a45ff961a 0xed40e946d985da) (w 0x126a0e9c54307b2 0xedc007449b88ba 0x126e220849a876f 0x622001c003021d)) (q (w 0x13fc007477f82ea 0xbcc37c47838a06 0x1e163da884685e7 0x1eea253c50d094d) (w 0xf1c261450d8b4a 0x10ec209412f825e 0x136a1e3c4110af6 0x4cc27a443b8262))) (q (q (w 0xc2c32f830e8f0f 0x1e1c4f4465f93de 0x27bc19f8a428f13 0x1e2409889e88f1b) (w 0x2634485877c8f13 0x6e441f810906aa 0x3a407d878c8efb 0x1e8610b88ea8f1f)) (q (w 0x278a3d3c5050315 0x15c1e347bb9282 0xd3c3d043c78096 0x2a1a3d0c6a706ba) (w 0x1fdc27f87fd8026 0x543fe45038a06 0x90c29f894c8fef 0x5023fec21515a6)))))) (q (q (q (q (q (w 0xcd4487480993f6 0xe84593885515d2 0x212650987049047 0xc2c32f85ad02f9) (w 0x21763548344909b 0x1fda434c74d035d 0x3aa280c5010a0a 0xb943fb40eb8236)) (q (w 0x123624687f68a0b 0x1e721a3c3471051 0xd5408748298b4a 0x7dc1a982fa86ab) (w 0x19bc343872e90e7 0x2ad42d786c08d0f 0x39407a8a9d0cd6 0x1ecc32185f50c5a))) (q (q (w 0xb5c1a08a990c82 0x11b4288852e81cb 0x190422788e481eb 0x1d9a1a0c34101ca) (w 0x1bbc23d81c30ef6 0x18340d384f90a6e 0x43c386865b0eea 0x1dac3b1883d059a)) (q (w 0x195c3bb45af946e 0x1d9a2d7c7690b5e 0xb3438684e7110e 0x196c3ba460d8ec6) (w 0x255c0d3860d0c5b 0x1b022d7c5af0ed2 0x25cc28a89a50d46 0x14cc29b877112ca)))) (q (q (q (w 0x50453c8ad70356 0x26a2306c1ab0236 0x2ac42cd803f0bee 0x37c4b9896509f2) (w 0x46c0d58ad70282 0x1a8e0d588868b37 0x14cc29b84510b35 0x1d8c0d586a30ed2)) (q (w 0x16bc32b87770c5a 0x29940cb881e8b37 0x11ec351c52f0a6e 0x36a3bac7670ec7) (w 0x135c57788b90146 0x25c3958983159e 0x1dd41f484e71456 0x1ddc27c86ef0dda))) (q (q (w 0x6e42ed86270cae 0x43c31b86350c26 0x1da430a86030bb2 0x176623280c081b7) (w 0xd9c04f86510706 0x444098881f0d9a 0x1cac567816910ce 0x1dd41f484e7012e)) (q (w 0x1bbc06d85db0c4e 0x1ddc0dc876909f2 0x65c18540db8cae 0x14bc29b8a6505aa) (w 0x1d9c3b7847b017a 0x21143c08109022e 0x195c3bb80db021e 0x1d7a05ec1b90bb6))))) (q (q (q (q (w 0x43c00881330e56 0x139c3c0809715de 0x11ec37787670146 0x176c29784f908ce) (w 0x149408e87690372 0x1c3405e850b0a4e 0x195c3bb862d0b36 0x1da205ec5af0e52)) (q (w 0x10e405e876b1436 0x36e2798846817b 0x43a08ec58514d9 0x152c4594439906e) (w 0x152e07985fb0bf2 0x2334060804f08b5 0x1d8202ac0550142 0x1d3c38540bd817a))) (q (q (w 0x426084810e88b7 0x166e213852514e1 0x43a170c2e1021d 0x160c2e643138626) (w 0xd761ae810e8b5f 0x43a0f5c1eb021d 0xbfc08742fb85f6 0xbf617e810e85ff)) (q (w 0x43a1a5c34b021d 0xc04087435386a6 0xbe617c810e8603 0x43a086c10d021d) (w 0x42c08741038206 0x1736310810e8217 0x43a310c623021d 0x7bc08743118622)))) (q (q (q (w 0xbd617a810e83df 0x43a16fc2df021d 0x7c4087434f869e 0x7de0fb810e83e3) (w 0xc620fcc1f9021d 0xbdc087431985ce 0xd861b0810e85ef 0x43a311c83f021d)) (q (w 0x1a9c087462d90c2 0x1b36485810e8d4f 0x43a13ac275021d 0x246c087435186a2) (w 0x1c2e48f810e8ddf 0x43a1b2c2e706c9 0x299c087470d948e 0x1d9e4c6810e8e53))) (q (q (w 0x1eda3b4c9d7021d 0x2b44087476f85ce 0x1dde490810e8eeb 0x43a12cc259021d) (w 0xb9c20b4117822e 0x137e17384de882f 0x12821f5c3eb021d 0x10c08744a185ce)) (q (w 0x16862d0810e8087 0x43a093c127021d 0xe1408747b79102 0x20de454810e870b) (w 0x43a41fc937021d 0xc9c0874861961e 0xdd61738374864f 0x10b243fca6f021d))))))) (q (q (q (q (q (q (w 0xcbc087442d85ce 0x1b9e373810e865f 0x267a348c691021d 0x41408742e785ce) (w 0x220652c810e820b 0x43a14ac295021d 0x20e40874047808e 0x22864e8810e9073)) (q (w 0x43a3c0c781021d 0x1dec087438d871a 0x18ee31d810e8ef7 0x43a0fac1f5021d) (w 0x2fc08746c78d8e 0x229e4a7810e817f 0x43a3bec77d021d 0x208c08747a18f42))) (q (q (w 0x21ce439810e9047 0x78a087c5af021d 0x22ca1d5c3ab10b6 0x7c00e84b70bfa) (w 0x166e272859a803f 0xa3c09281db0f19 0x16be40f86330f66 0x288242dc2b50459)) (q (w 0x150c583476f8ede 0x10be11c842e9153 0x29ea45cc0dd1629 0x3ec07481d710f2) (w 0x233616b86330f66 0x1a641fa83c30cdd 0x190c3178af10bc2 0xdac34c43c38c82)))) (q (q (q (w 0xbc2467c66f06d2 0x157a413c0fb104e 0xfd430282011232 0xe6c0ea85a30bce) (w 0x249c23f89750456 0xad403a890510b6 0x216e10e83e90bb6 0xbb2468c5f90ad5)) (q (w 0x1d6c32848d381ba 0xd04297475b8c4a 0x3964f780e50a22 0xd0631b82df0c39) (w 0x1432242c4850919 0x16944ee8847074e 0xb7c1a78300891b 0x239638585608c3b))) (q (q (w 0x1ace1ec8a6b0d65 0x162455589130ca1 0x184c26c83d70ba6 0xf6431484d70c2e) (w 0x29ec48a866e91eb 0x16b448086a491ff 0x37409f46a58b4a 0x146c05d84dc920b)) (q (w 0x100e2718403026a 0x1c5a484c0690f45 0x94481490b839e 0x169447d850d0676) (w 0xde61bc86509207 0xd4c13f86e70151 0xe438581b90386 0x1dd404883b5064e))))) (q (q (q (q (w 0x1f8a054c31303f2 0xb84201427f8cb6 0x2c8a201c60f0c36 0x23dc1d288af073e) (w 0x28e21d2c7950f3a 0x11ac23a891d0d02 0xfaa373c4a3094a 0xfc41cd83a30d0e)) (q (w 0x1a1e2a384a50dce 0x1a2c3328115041d 0xfac16b872f0cfe 0x1a1c25b839b0746) (w 0x9842b387910ec2 0x1dc58243a38a8e 0x1e5413083a50746 0x1a0418287a48747))) (q (q (w 0x2204235833506b6 0xfac3b0831b135a 0xf941de839b110a 0xf643ca87a3026e) (w 0x38c07980ed01ba 0x11ac23a81ae874b 0xe8c3ca83a507e2 0x1e5c1de83d90f46)) (q (w 0xc941598900835f 0xc3411584cd050a 0xfac3b08205061e 0x28241f9879d0736) (w 0x3c40d7811f00ca 0xef43cb83a301e6 0x1961ec87950f46 0x2b9c26c814d05fd)))) (q (q (q (w 0x183c17f41af927a 0x25bc3a143258c02 0x6cc4e643a39146 0x2ec4cb89888367) (w 0xc2411288ce8177 0x63a1d2c5fd094a 0x94c1ac83eb8efe 0x6440c9830a87e7)) (q (w 0x814094830c8323 0x180627c879a88eb 0x214273813302c1 0x29e01880a68c1f) (w 0xafe15f81c30711 0x14cc239850f0d79 0x11f437d46818a6e 0x1a1e0d181c30a6e))) (q (q (w 0xbf235ec1d505fd 0xe92373c3610212 0x266c3f847438bf2 0x7540fb87e90cae) (w 0x1a1432d83270fde 0x1dfe16b886e8ec3 0x34c27c8a970df5 0x1fbc3bf873507e6)) (q (w 0x197432d87f10fce 0x1a140ea82770cae 0x1e3c3ec477f8ec2 0x1dac2118633051e) (w 0x29ec3c688788847 0x76c319881f024a 0x108e3d6876b0846 0x8f404a84f90df5)))))) (q (q (q (q (q (w 0x196c3f786330402 0x97c1b384230582 0x108e3bf87610d0a 0x108c3b0c6570fe1) (w 0xb9a211c65d0fce 0x1d823bfc2d70cae 0x16be1b3876b0b5e 0x16bc16086cf0479)) (q (w 0x4040ea86330402 0x1a141b3877f051e 0x5ea2d7c42301ba 0x17f404e830b0336) (w 0x12d435586ed0196 0x14cc23384810df6 0x1cd43f781a70a6e 0x16bc084865b0206))) (q (q (w 0x3743ec865d0fce 0x2761b683670846 0x27428b83590efd 0x14b204ec68506de) (w 0x5ee19a8517069a 0x66e14682910c65 0x1f9c37d84f90fdd 0x5ec1c4865d058e)) (q (w 0x45a0bdc09d0cb6 0x2fc3ec87e91172 0x18bc3ab40bf866a 0x190407480fb1532) (w 0x3740af87d90222 0x1fac05f82d70f66 0xcd43d680370136 0x14bc0cc881e806f)))) (q (q (q (w 0x1f9c27481110a6e 0x18bc2d28862817f 0xa363208a990c86 0xcd416b88d3017d) (w 0xdc3e587e708f6 0x168458940bf8fe2 0x13ac5958769162a 0x2fc1aa87350fb2)) (q (w 0xcd43f380370f96 0x95c15d83890cba 0x195c3f8817b04a2 0xde04e865b0fde) (w 0x157c37d842d15dd 0x17942f385a30902 0xf7420083fb0b8a 0x150c45b83d70aee))) (q (q (w 0x81c3f586250b02 0x57c08888c70402 0x2fe155876b02d2 0x150c2bc85a307fd) (w 0x75450786250b02 0x8b437d82010fd6 0x17c04b822b15e6 0x176c1f4872b017e)) (q (w 0xb5c31c876b05ce 0x2fe155865d0fce 0x190419c850f0fd9 0x14bc2f4822115e2) (w 0x1f2c55b847b0336 0xdc3d682ab017e 0x299205fc65d0fce 0x23341408af108da))))) (q (q (q (q (w 0xcd41a686410c86 0xb9c3f380bf0712 0x18e404e87ad0cba 0x1f6401b876b05ae) (w 0xdc3b58a3f0fd2 0x2fe32d87ef0ec2 0x190c57b85150641 0x1cd43f8865d0fce)) (q (w 0x145c1aa83570502 0x196c3f787ad066a 0xb7c475417b817e 0x18842a1805905fa) (w 0x266c3f440599102 0x81c0af87eb00b2 0x8b4113805f0402 0xaac0ea826f0fe2))) (q (q (w 0x1661c483270cae 0x1fbc04e80dd02f6 0xdc3b580bf0cb6 0x1fbc04e805882f7) (w 0x1f6202cc76b0cb6 0x1fc432085f5096a 0x16602c833506ae 0xcd41ab86410fe1)) (q (w 0x237c511881084a3 0x88411c88a3164a 0xe2432b82ab0fe2 0x12e42fa84a504a2) (w 0x1f6432e8321096a 0x164084863b0076 0x1fbc04e87ad02f6 0xdc3b580bf0cb6)))) (q (q (q (w 0x16617082fc806f 0x2763f7865b0f31 0x26ea05fc1eb0d09 0x239c25e417b8c16) (w 0x88628885c70796 0x312128ca2f03cd 0x127c25b42578556 0xc8618288468523)) (q (w 0xd6604f810d031d 0x57a1b6c46b0bc5 0x2b7a1b7c07d0266 0x256425981410bf2) (w 0x2b7407886df0716 0xc521e5c41b0d82 0xe7451743fb8076 0x12e401281e70946))) (q (q (w 0xe76079889f096a 0xe2a1ffc0ab0629 0x12cc25a843301e2 0x10b644c83008847) (w 0x2d4a1d5c0fb0755 0x9ac164443388aa 0x741e98a088593 0x1a2435b854f0002)) (q (w 0x2a94251841b0d2e 0x113c50440018bf2 0x3456543d387ee 0xc5e18b80bc889f) (w 0x12f618881ef05f1 0x3b408d88cb0dd5 0x23fc34c44e99162 0xda441044eb93de))))))))) (q (q (q (q (q (q (q (q (w 0x14b619a86ee8a23 0x238a2a7c59d0d01 0xfdc1f8801b0082 0xfde444853087e3) (w 0x168608a811f0cc9 0x231c585803f041d 0x1cbc33f868b0b42 0x168610089a8841f)) (q (w 0x202a2d7c4811605 0x294a305c53d0736 0xb5c107463b87b2 0x70c50a86fa8d03) (w 0x1e6404e81a310ae 0x1e6418980368d17 0x266c0fd468b8d16 0xbe20fdc1d50fe6))) (q (q (w 0x11c0fd86978702 0x42c18981690cae 0x91e12380bc83f7 0x5a40fd81f90d2d) (w 0x1fca0fdc10b0626 0x824527869790b6 0xd5c3e686fd008e 0x24404480bd064a)) (q (w 0x7ec526802b0d9a 0x1f6c085800d0626 0x1fe43b48696801b 0xc4c044865b0dfa) (w 0x7e40e68a1883f7 0x22b43f9839b0c42 0x42c189865b0ed2 0x1fca0e6c047066a)))) (q (q (q (w 0x7ec0e64325905e 0x11c31384e7017a 0xe04264815e839b 0x8f441c82a10ca2) (w 0x7340f7808f0576 0xc4c1a985170d0a 0xc920e6c6270216 0x73419381d503f2)) (q (w 0x3441686570216 0x3632e868b0fb6 0x1d9c0e6c65b09e9 0x7ee2728313038e) (w 0xa862e6835705f9 0x18843f988230411 0xa8402387db05fa 0x40c3b3882d05c2))) (q (q (w 0x1a2c00681fb0f26 0xf0c11643258626 0xbfc05e834303aa 0x1fcc07b86210e1a) (w 0x196c3fc8117162a 0xd5428b87370502 0x20b402f8325066a 0x2ca44f7876702be)) (q (w 0xb841508047019a 0x1f6c18987930206 0xc96345800d03f6 0x7f452587690f99) (w 0x1fcc1938b290626 0x5cc28487788787 0x18843f983c304a6 0xe0419382fd03aa))))) (q (q (q (q (w 0x1f6c594832510b2 0xb8415080470e52 0x1a2c0fd87930206 0x2182006c313001a) (w 0x1fcc03a80bd03e2 0x13c02d88af07ea 0x1f3423f83bd07ca 0x111421f840c83f7)) (q (w 0xe0446d82fc864b 0x1374303861b093e 0x1f6c09986270626 0xf6c0fd82088787) (w 0x1f6c345800d0786 0x27020fdc1c30dfa 0x8a21e1c0bd00ea 0x80410a80bd00ea))) (q (q (w 0x7541d0842887b7 0x10fe18982f90853 0x10fc3f981f10785 0xe0418982f903aa) (w 0xf0e0e186fd0fea 0x10fe302861905f9 0xf8c2be82a70169 0x75421f83db00ba)) (q (w 0x1bf4189838105f2 0xf0c31483e50386 0x7ec416815502b6 0x1a2c00687db0266) (w 0x26e445d88ea816b 0xd4c1a585170cb6 0xe240ea888e82ab 0x13405e815505f2)))) (q (q (q (w 0xc4c0af805f0106 0x186c0ea82fa82b7 0x2f4119822d0c0e 0x4cc02f808302b2) (w 0x192448682fa83f7 0x15f42f785990c42 0x1bbc1f286290af2 0x11c3b487f28467)) (q (w 0x2792153c5cd0c42 0x80416f822b0dda 0xaac3e6823305f6 0x5c42414233817a) (w 0x80402e82991056 0x75417a826f044e 0xf9400880bd0466 0x8dc3fe42338556))) (q (q (w 0x1fcc16f83a105f6 0xa9c119810f0e42 0x1f341c482ab03f6 0xdf41f2815b0212) (w 0x43e09987db0626 0x85c0aa80831579 0x56c087851705ee 0x4cc189837d07ca)) (q (w 0xcec1a18698821f 0x3dc0aac0e70cde 0xa0432d87f9162a 0xd5428b80470e6e) (w 0x56e4f7833506ae 0x1bb416f82a705f5 0x89c03a81d50dfa 0xaac189820715e6)))))) (q (q (q (q (q (w 0x7ee45387f280eb 0x1d405e87210bda 0x43c3fa815b0712 0xc4c1be87cd0076) (w 0x10a417d40758fb6 0x43e2f682df0fe6 0x186c02d864d09c1 0x7ac41f877710c2)) (q (w 0x20c153810f04ba 0xc4c1be87cd0266 0x37418a410f8ace 0xc2416a82a705fa) (w 0x2f410383910782 0xdf43e6803b021e 0x1fe2087c3670626 0x8b42be82b50bd6))) (q (q (w 0x1bf402f804d122e 0xc4c1b7815f087e 0x1361f286290266 0x23c43f981f70d09) (w 0x1f340ea804d01ba 0x15f2026c31306fa 0xc2427082010c9e 0x188417d82d50c36)) (q (w 0xf9431483670266 0x1fd402681fb0dde 0xc4c1be87cd021e 0x8f2026c7db00ea) (w 0x20c05f821506ee 0x43c3fa804d017a 0x1363ed831300ea 0x185c21f815909b9)))) (q (q (q (w 0x18a41f2857d00ba 0x270405e40bf8266 0x2f2087c05f0106 0xe443f9815b83e2) (w 0x17406e83bd11e2 0x43e0ea810f02be 0xa9c18482d505f5 0x43c10880bd040e)) (q (w 0xa8c14b80bf0fea 0x4cc026886b054a 0xdf43e6807506ce 0x3405a87db0626) (w 0xd4c342404d8d16 0x1a2c05a8075009a 0x1484539404d801a 0x1340e384e502ce))) (q (q (w 0x1a2c189800d0266 0x11f432d8704801b 0xeb2026c537116a 0x6cc29b853308de) (w 0xac4156833b0d36 0x70c02686f70e62 0x1364f781a30372 0x22b432180230b6d)) (q (w 0x1f3c4408335162a 0x40c35887c9022e 0x1f40448149079a 0x196c19d893900d2) (w 0x254a03ac3130e62 0x14bc1de8131095a 0x2d623d889d0292 0x19340ac86071049))))) (q (q (q (q (w 0xcd41c482f905f6 0x75416a85f70c82 0x16d411483090222 0x17c1898283050a) (w 0x196c39f40bf8556 0x2d44cc833b021f 0x17c05c807d0112 0x266205ac6bf0c4e)) (q (w 0x1afc087833b1656 0x22d44f685368173 0x1d405f80b50172 0x445884075809a) (w 0x36410085770a0e 0x8a42cc825907e6 0x53c0fb82770c12 0x1a14326864b03aa))) (q (q (w 0x10fc1c482f90efa 0x1d408483550cb6 0x14ac1898627009a 0xaac05e805f0c72) (w 0xc4c32d877c8023 0x1d632d8780809b 0x13d425688bf09b5 0x1d40d1814b0cb6)) (q (w 0x21427380910c4e 0x46006868b0022 0xd2c3b281730e51 0x1de44508327106a) (w 0x13403a814b02a6 0xc4c04884e7010a 0x77c58a87dc809b 0x18bc1348a7b0606)))) (q (q (q (w 0xcd431086410c86 0x40c170832705fe 0x75418989ef019a 0x114421a832080eb) (w 0x14cc29b862f04d2 0xd544f686410c86 0x27bc3668089066a 0x1d40e640858626)) (q (w 0x8b41158203010a 0x228203ac0bd00be 0x18a453984e102b2 0x14dc29984bf0a16) (w 0x13e027807d0266 0x2160848355064d 0x1d403e89ed009d 0x214579804d0626))) (q (q (w 0x17c05e822d03aa 0x46006868b0022 0x1032026c35303e9 0x4c427381af1362) (w 0x2b8c3ee404f8266 0x14da03ac6f9126a 0x196c0348117130e 0x2a43ba81a30386)) (q (w 0xfa4345810b09ce 0x103203ec313001a 0xe541c981a71122 0x139c311807d002e) (w 0x4cc098800d0022 0x212c36540178d16 0x27b4085810300fb 0x188c00b86e502ca))))))) (q (q (q (q (q (q (w 0x34345831309ce 0x28c454140178022 0x214a054c4b9144e 0x1c3c42740b5834e) (w 0x11a44b340b9801a 0x2d405fca271462 0x10d413584b50946 0x14bc29989ef1146)) (q (w 0x2d606e8b150a16 0x2fe2978435017d 0x5c09b80b50171 0x26043e840b5801a) (w 0x189c27083bd07ca 0x2fc28a83148173 0x27bc01d81330172 0x12d425185f9093e))) (q (q (w 0x190434581cd04d6 0x3445184b50bea 0x2e6081810b01ba 0x196c3e4832d0fc5) (w 0x3405a80b9109e 0x14da05ac017017a 0x2e60d181c3139e 0x9fc23d8a651099)) (q (w 0x4c409986dd0032 0xc4c05c815f0222 0x14c205cc0bd0f92 0x1ffc0ba847b065e) (w 0x7e41558189031e 0xd5404283890062 0x13418986850cb6 0x1ce419687fe8063)))) (q (q (q (w 0xe6c2d18a18817f 0xc9c19a88ad0c86 0xc405f862103f2 0x73418987690cb6) (w 0x32423286508063 0x2204233883906fe 0x1f3c37b8a6503f2 0x1a408b84f9109a)) (q (w 0x64026865b0d0a 0x4cc26480310da6 0x5a408884cf0262 0x2e405e831302be) (w 0x2e645a88488063 0x68c0e185370cb6 0x4400b80b50062 0x11a008c00d0d16))) (q (q (w 0x1e1a008c0110cae 0x18dc199815f01ae 0xe24390823505be 0x21425e81eb0d0a) (w 0xc4c08483550372 0xdfc4da8650802f 0x1a1441c84c90a2e 0x7bc0478727097a)) (q (w 0x4c409984f5009a 0xf9a018c6270626 0x194427085d50bae 0x142c59d404d8c4e) (w 0x13427d8172810b 0xd2c28b8373010a 0x1e0427a8729095a 0x8d43428388809b))))) (q (q (q (q (w 0x25402682f903d6 0xc40af8083011e 0x1512018c0170626 0xb7c31383410ae2) (w 0x2a6c02e404d8c6e 0x13430b84c515a6 0x13631b86270ca2 0x13202ec52502e1)) (q (w 0xb7c17d822f046e 0xf841f2829e809b 0x1944026860709c2 0xb7c31b833300ba) (w 0xe2439082bb0bda 0x186c439404d8c4e 0x16c2c984e10c42 0x7ac316823d042a))) (q (q (w 0x189c342864d06ee 0xbdc1bf821080b7 0x297402d804d0a2e 0x40c27a81330106) (w 0xc4c3c080310216 0x2e429b4017802e 0x51403e40318346 0xc4c36381a30216)) (q (w 0xe0425e404d89ce 0x134525813309ea 0x5c0e180310d8e 0x44006865b0626) (w 0x40c02c400d8d16 0x5e42584dc8023 0x181c018c61b05f5 0x166084836e809b)))) (q (q (q (w 0xbf202dc2df0665 0x1f8a02ec6030c2a 0x1403ec7dd022e 0x34002827e810b) (w 0x2d42ed8084816b 0x18841508047001a 0x2d205fc31305fa 0x28dc39f40b58bb6)) (q (w 0x7dc04240d98ff2 0x1459d87da810b 0x214342825d057e 0xb7c006865d016a) (w 0x40e1898327017e 0x21434286510a16 0xc4c02e8127001a 0x29a087c0b5064e))) (q (q (w 0xe240c486090dda 0x29e326852905d6 0x1944342827707e5 0x3425d81b9014e) (w 0x1974189805d024e 0x2fc17082df064e 0x17632b8047021e 0x40c053c5130fb5)) (q (w 0xe2402381b9000a 0xc4c12e829b0cae 0x2fc16f800d0cba 0x214023405d80ba) (w 0x3402e80858cae 0x17605a83270626 0x2d402e80850d09 0x1761938313001a)))))) (q (q (q (q (q (w 0x21632180f515ed 0x2d632e8b0d0019 0x27bc00280850e65 0x11c1aa833501b2) (w 0x3405a865d06ae 0x17432d85170502 0x213c51b87da80bb 0x17432e800d000a)) (q (w 0x17604180bc801b 0x198405b83650711 0x20e06080cb08be 0x1fea042c2430179) (w 0x74452440b588c2 0x43418040b789ce 0x45408f8ab0817f 0x3a06cc13d0286))) (q (q (w 0x23cc06584f7087a 0xdec1c1818f0312 0x8452240f5813e 0x28406983ea8207) (w 0x412086c25306ba 0x1fda087c18f0cb2 0x1e9a08ac5250a4e 0xcd4216411f8842)) (q (w 0x164405e4127915a 0x52e24a84848293 0x14720a7c00d049d 0x188443941538a42) (w 0x5c629388f482b3 0x1dea0b9c5cd0dcd 0x189c2cd41af89ce 0x71e27386b28367)))) (q (q (q (w 0x78a0f8c62111c9 0x18942b941e381f6 0x74e2c081d283eb 0x233a00fc0f1003d) (w 0x15044ca41f993de 0x846395810883f7 0x2f210bc2c10179 0x7ac05e422f8586)) (q (w 0x8ce15d80bc83d7 0x2f211ac2c70179 0x160c05e42378b1a 0x93e2c780bc8487) (w 0x2f2129c5870179 0xc4405e42598b12 0x9de16580bc84df 0x2f213fc2bd0179))) (q (q (w 0x8c405e423b8476 0x25604a80bc8463 0x2f204cc0990179 0x23c05e409b8136) (w 0x22e04580bc811f 0x2f203fc07f0179 0x7bc05e4087810e 0x84e10980bc83df)) (q (w 0x2f210ac2150179 0x7cc05e41ed83da 0x24e04980bc83e7 0x2f211fc23f0179) (w 0x91405e423d847a 0x2f612080bc848b 0x7f210cc21d0431 0x87418d41fd843a))))) (q (q (q (q (w 0xa0610e82ce8483 0xc62141c21d0b31 0x176c4ba421d843a 0x6560ca89b6852f) (w 0x81c57a829b918e 0x138c0a5840a8543 0x18840ad85608547 0x28cc0a884d6854b)) (q (w 0x54625d862702a6 0x5420a9c1cd0dc5 0x54620f8397072a 0x736273809b0821) (w 0x73438983971011 0xe5436984f50292 0x14cc28586270726 0x14dc233840f00be))) (q (q (w 0x109421582a31576 0x1b4c27a8149083e 0x1262153c393072a 0xa9a156c1490132) (w 0x1c4c15686f5036a 0x5241518abb039a 0xe5427a83930da6 0x6d6212842b083e)) (q (w 0x1a24079800303c9 0x20bc1648a011462 0x26f444a88ad0836 0xa7410c41cd8a8e) (w 0xa9e01e81f88547 0x20bc45682e91461 0xe542ba42ad8742 0x94c1cc84f50b9e)))) (q (q (q (w 0xbba158c62509ea 0xaee077813f003a 0xaf613087470cc9 0x19dc239847900f5) (w 0xfc36f80090836 0x87404d400981e2 0xdb201fc16302c2 0x1bb44ad407b8b8e)) (q (w 0x3c616a82df0616 0x1260658049018d 0x17142fd869f1315 0x31e103856f1302) (w 0x15ea0b1c2ab0179 0x31215fc3dd042a 0x91420a8053088e 0x124420e814904ee))) (q (q (w 0x186c00b40c58396 0xbe417d810b028a 0x229411e40178022 0x59c0198379070e) (w 0xf5442584d102ca 0x184c313831709a6 0x3e405a4033895a 0x2d600687370fb6)) (q (w 0x72e08581ef05f1 0x21612388310109 0x27d203dc07b0d81 0x9163fa800d05ae) (w 0x8e0128023051d 0x1e6a13bc33905b1 0xb0e3fc82c18cb6 0x7e40ed82d1051d)))))))) (q (q (q (q (q (q (w 0xb5c1038af503ae 0x19b20fcc1250252 0x20aa0eec1dd01f2 0x2c7a163c7790802) (w 0x1e5c38882cb8356 0x1a540cd87d2859f 0x21c43a383370cd6 0xb5c14781e303c2)) (q (w 0xafa0f0c0f90a82 0x1d4a0f1c1490b9e 0x22c2ec42bf840e 0x44371408b8016) (w 0x13c2008c8450396 0x56216cc0770346 0x3c0a9415984de 0x19ca007c0150026))) (q (q (w 0x126c06040138a3e 0x2a6c2f382ab0192 0x7b42ae40158b8a 0x54a175c61f0b7a) (w 0x91a02ec05d011e 0x1c7a13cc27304f2 0x1ee43e887df0ee2 0x1e5c40d871085df)) (q (w 0x1e543b8871085eb 0x1dc41c642f78f2e 0x14ba17fc7c50fae 0x98c5624311832e) (w 0x1e543b187a28627 0x16400843198f36 0x69c379835b0e5a 0x173429b84f90346)))) (q (q (q (w 0x1e8c331847b108a 0x1e6c18c8aeb0f2a 0x1cbc15e867e8023 0xaf63b8872280b3) (w 0x1e6c00889ef05ed 0xbe41cd89d48023 0x7c611b815b03e2 0x21da17bc6530021)) (q (w 0x1cc2858111138e 0x892039ca050aaa 0xffc31e831b8be6 0xb5c54c86c112ce) (w 0x14dc2348965064f 0xab43c885db15c2 0xcbe2348b16865b 0x1a8a199c50f09e5))) (q (q (w 0xcbc19983270f6a 0xab419682d70322 0x1e7c3c880110bb6 0x1e5c17b87a50f2a) (w 0xd42968b14864f 0x56c31081f101ba 0x21143b4879d046e 0x1e543cb8011064e)) (q (w 0x12e20f8c2f70f4a 0x1c42095c8a30256 0x1e940f882378c1a 0x176c3c8879705ee) (w 0xf44008c79b0022 0x207c144828c83e3 0x3740b08111118e 0x139441388750f66))))) (q (q (q (q (w 0x236a146c2d700ba 0x24b40b082f7893e 0xc9e2d4805d09ca 0x19fc05581e7051d) (w 0x83400c86690d2a 0x231c40f81510512 0xce419381110266 0x20f428c828d067e)) (q (w 0x1e7c3d185a9143e 0x444f781f115d6 0xa2624f8a3283e3 0x942146c111096e) (w 0x17dc2fd88e1142e 0x209c18282ed05e2 0x285a128cb1b13de 0xcfc1ce82ed8f5e))) (q (q (w 0x19543d28a1f04a2 0x1e7c3d1871101e6 0x1e5400881f113de 0x94632a804683e3) (w 0x2b3c0b4808f02a1 0x211427281090376 0x2bc03f80c0811f 0x61e3538105030e)) (q (w 0x32405180b10fed 0x122c3fb40b18092 0x972058c0b10926 0x12406480a1015e) (w 0x2c421380130a72 0x16a009c62700fe 0x4c058863702de 0x41403f81bf030e)))) (q (q (q (w 0xa7c22e80c28027 0x16c4c581811536 0x9fc353825d1112 0x6fc03f8013045e) (w 0x179a009c1050a42 0xc14488832108d6 0xc5203fcb1b13de 0x2c613080af85da)) (q (w 0xe6c2d1870b0ac5 0x2c54456864301ba 0x208c3ce815b0c42 0x1e8c388843904a2) (w 0x19a415b807e830f 0xda41b58b1d00ff 0x1e7c32a87a507f2 0x1fa117c1870f46))) (q (q (w 0xb6c105863f0b5a 0x46c4c8830f14b6 0x19543d2822f07f2 0x1fe3cf87a3030e) (w 0x2d0c0ad86210061 0x72c41181510f3a 0x10e42d484e504a2 0x1fc19a87a30e22)) (q (w 0x171430a898a8063 0x98c00985e50602 0x297c0cf878b0e5a 0xfe408d836b0de6) (w 0x1e74310815b0a42 0x1e7c32a87a5143e 0xd9c01883350f46 0x2c2009c07f063e)))))) (q (q (q (q (q (w 0xfbc25b40b181da 0x67c06e89050626 0xb542fe820b0602 0x46c4c88b33061e) (w 0x18840588013066a 0x1e9450f879d02b6 0x1e8c03f80310caa 0x7c40088aeb0f3e)) (q (w 0x4432c87970f2a 0x4e100823e8023 0x1f5a018c6570021 0xc43fd880d0ec6) (w 0x206203fc011001a 0x2c61e48129041a 0x3a40558ad500f5 0x1ee16b83050f66))) (q (q (w 0x66c2e383ff0d29 0x8d437e847f0bce 0x1ec19c833f0556 0x2ac05741519636) (w 0xe241b382450d2a 0xcd419f833902a2 0xc5c58d876300f6 0x1ee00680b113de)) (q (w 0x1a645a8820b0e85 0x2ad433785b30672 0xc5407480fb000e 0x1fe4156832f1532) (w 0x1ea057c2d713de 0x2c4057876304b6 0xfda03dc00d107a 0xe2415582170466)))) (q (q (q (w 0x299404f87be82a3 0x444098881f02a6 0x8d404a836f02be 0x8440dc84f90dee) (w 0xc5c3e689090e62 0x201204ac00d107a 0x25403d87f50ec6 0x1ee008800d00fe)) (q (w 0x1fe4f787630579 0x46c44f8a5f0241 0xb5c03f871b1026 0x25632b87fa80ff) (w 0x27bc03f814f0ee2 0x57e32b87d680ff 0x195c17f407f80fe 0x1ec03f8010830f))) (q (q (w 0x37e06f871480ff 0x2be0588763015d 0xbb41b5897101b5 0x294413b8191067e) (w 0x105c4bf8b1b1026 0x27bc05787f90e36 0x37c3e640af85ae 0xfec08240af815e)) (q (w 0x1c241aa82f901ba 0x11ec0ad8537034e 0xcbc13787230e3a 0x9bc4f787690ee2) (w 0xd5407882fa81b7 0x56c3108737037a 0xfe43f98a5f0dfa 0x1fe438d8a1f0236))))) (q (q (q (q (w 0xf2a06dc26f01b6 0x29e44b280dd022e 0x46c0d5898514c6 0x36c3e689090e2a) (w 0x2be4f780af04de 0x1fc05782ef0fe9 0x4432d801100f6 0x1664f7805880f7)) (q (w 0x1ee03d865d0021 0x222403fc5c51315 0xaac10b8233156e 0x6c14740af8712) (w 0x6e0118949003a 0x334100805d0479 0x75408180ff118e 0xcd41bf88750f66))) (q (q (w 0x1a5200ec317026e 0x82c33580ff04ee 0x207c319825f024a 0xbca066c3670d0a) (w 0xe2405782350a16 0x6e4058801d019a 0xc5c09b87a902ee 0x4400d80310fca)) (q (w 0x1f243ef87db0fc6 0x21f4399401d80f6 0x74057c7e50f52 0x1ec3f187df0062) (w 0x2b8407081fe803b 0x1abc0588a0b0b3a 0x7438b801b0356 0x1f243ed87a90fc6)))) (q (q (w 0x4432d807b0fbe 0x24f457382fa803b 0x1a14326805503d6 0x9bc1aa81bd0712) (w 0x6c44434031846a 0x1cc37c80310e66 0x13bc3ed87170fc6 0x1f24008801d001a)) (q (w 0x1974008865b00f6 0x1a1c01b401d8022 0x2a2c02c4031862e 0x6c018871901e6) (w 0x143f387ef0f96 0x18c01d0022 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1137475493492223004383340240037940552171683880),(1,1026874044844417049),(2,712789),(3,15089819494550180372486),(4,1081708657905517283742550966447555005611393033),(6,12953264180),(7,14631420108),(8,126457260539944),(9,8560118009300697546791),(10,39881687938962874232937166036769054800),(11,334878394885607737343196945078344387600436),(13,508960089106194437),(14,126458267238440),(15,382835107062423557),(17,4630945797),(19,6510329881),(24,72544035688067930274570280),(25,326709291930512593640092604790052637179944),(26,73753035317191153793925269),(27,7896075759441579024470),(31,534850852577990298240004816949),(33,76472970796802796344737844),(35,138548733771828),(36,7674638256168252833927),(38,950362887817560116),(39,302206469047418984472669723915337593847860),(41,13825794191),(45,9224227824150619832372),(46,84122438541352),(50,8855477605105363583001),(52,131954348261448),(53,382828509992763397),(54,88557542911920581306949641),(56,22541666271249),(58,594280132941925871125227274281),(62,72543961720919065723830324),(63,1126021967063269487),(65,343036697214103452595040042334695627735093),(66,70126183868674899044253736),(67,110510113611816),(69,72239811696543703319486504),(71,557140120994216836582844301352),(73,110510113595432),(74,123158255337568),(76,110510650499112),(77,110511187370024),(78,14362214486),(83,123151678365780),(84,901253295407433074170342506516),(85,14647097636781151133702),(87,76168082528836023765868584),(88,6912811015),(90,9298167925579487322208),(91,69823399088004176815374468),(92,1080973871396167761),(93,4888635184552708119442056862498952),(94,8560081975006121230376),(95,73751411773994998611091508),(98,328069424477174746983609059757500413313064),(99,9224371954176464830505),(105,6936696433976968110220),(106,102266997989525),(108,178283314409002055796934180868),(114,4612122915423555747869),(117,3557007385),(120,477901681466886725111348887574),(122,477900773886979212812538151045),(126,683368594421590441425461485572),(130,1080950232232017972),(132,86321931657268),(133,84122639835188),(134,52291945363584463420923956),(135,557139515535196362285444546612),(137,27203708975714512362725380),(138,131956362371276),(139,6789068420597026693172),(140,105562780213273),(142,8892402627247341117606),(143,76472121976357778191696012),(144,4575067277347512352790),(147,73751042776041684327759924),(149,8560320643241081085972),(151,51682885574663),(164,132506789158952),(165,123709689569481),(167,106111194005528),(168,40877675845913709095272738150408650792),(169,9798992004),(170,2535581000597446143145660423127044),(171,10804731924),(172,8449478078355202277416),(173,125905154768936),(175,109964115804232),(177,8560036937908456136744),(182,62128917241873),(184,1040450275608486089),(185,9334881261495541506100),(186,121508518387858),(188,72846562326921515114274992),(189,130857119236286),(190,8389492787),(191,29319255328023425669496864),(194,62870636581021727692275848),(195,7379566892388134330420),(197,66498963579883003948712076),(202,6510075927),(205,7449518127),(207,2250764014361342476316),(215,72543482182154136499462196),(217,8486515704233505390745),(218,7932757550916841308200),(227,72544072541028086879649945),(229,6936804518167793008680),(230,2535551293663981873277131817500697),(231,6510272537),(232,1040449724912705683),(233,5111771407403464816491738745610373),(235,562979093835259945),(238,454910295165706269),(240,31133566480221846345326598),(241,1085494517279285288),(242,10773132750418941878276),(243,10773348923201055662084),(244,10773348927599370608644),(245,95118829191208),(246,125905692565544),(247,90718635196456),(249,125905155432488),(250,619039843300095640392799936662),(251,125905692565556),(252,563006581827248151),(253,463926289104052231),(254,1026915284114505769),(260,12952928352),(263,2069053393272436335044469805228036),(264,72541342143649560274837576),(265,127005338427432),(266,127004801294376),(267,106114751766568),(268,95668719894569),(270,105565531840553),(272,508963389251969103),(273,76171551048213166906933438),(274,56631425908743),(280,97317987360808),(282,106114751537192),(283,58034047714712140672311362),(284,37936372719621),(285,128105521225768),(286,6789194543930004275240),(288,105565532651561),(289,128108608659496),(291,8560118009300698333224),(293,8302025743298712903840),(294,382828510462550021),(295,128108474212392),(297,132506789404712),(298,123615801299341883471872004),(299,7674498634683864121393),(300,128108608430120),(302,12483674284),(306,463926289976598566),(310,3689691127350883926025),(311,106115287646248),(312,12819341489),(314,9002839868169843277876),(315,68723436593172),(316,8744801627218558124072),(320,8855301943827497320489),(321,1080992018976014377),(323,557140121105158536195325821085),(324,1013428126947131475),(325,4058562946884010631206),(326,68010010345034046211547156),(327,3557064724),(328,116004181540884),(329,46732801286149),(330,72846562344937014544752692),(331,9003042494412235284497),(333,53330542239782),(336,56631358824489),(337,105014568730665),(338,8560320698773867495464),(339,2324487924316599558148),(340,2048766024654777453000669905854468),(342,563005484463366197),(344,1040411787265081384),(348,59380540940324),(349,238718269719232517),(350,72541157491532648470356034),(351,60480052248617),(352,16175071328),(353,15033303136),(355,986406529921523862),(356,55529901105197),(357,53332018634777),(358,436895897528541209),(359,105563317608501),(360,22542538678277),(364,88515585318937),(367,12550823988),(368,12013690932),(369,76473634987712128386293907),(370,120411020517574),(371,9298122869237550063666),(373,9335097462319832473640),(378,864774697848840214),(379,14161190997),(380,846777896022474804),(381,9002857885867223318580),(382,9002857885867223187508),(384,9002857882567748780084),(385,26391030702085),(386,8389353532),(387,6308945939),(392,53331682926615),(395,106115288473640),(396,1080987069294575669),(397,67626877730823),(400,309508586679029923762187649068),(401,4612172435777533607964),(402,8744729581171271843976),(404,10231749292887458815583119156499251983866428440580),(405,29139205824517),(407,6510207049),(409,563003285842862106),(413,8389091357),(417,68727060406301),(419,4169459615997910360143),(420,131955757547605),(422,106115557081245),(423,103916399468596),(424,139100905914420),(426,106115556941876),(427,139101174472756),(428,66497856775238581174181940),(429,139100904914972),(430,103915459944500),(431,463924644199129120),(432,139100905775156),(433,1135012671898640540),(440,12886466733),(442,532374972499419537690206568501),(446,7933005276386017091719),(450,76473007604740135982530584),(453,30226466255621554296102916),(454,138546787024920),(455,25692736087560076143017988),(456,56629546958889),(459,116008275722372),(463,508962288800735305),(465,37783064316475226951352340),(466,255045269911689222630532235268),(468,563012082606710829),(469,55531041890309),(471,11953940561512800755716),(475,1031444175261311109),(476,112163609419908),(477,125358017388676),(479,132506655170695),(483,574474001738252496559116836999),(485,17115838909546056653748559635261161497),(486,1783487578738401321),(487,12027664488512367419398),(488,15101067388),(489,3726625152293264719880),(491,1044962122311262409),(504,198092471690860207566194122770),(513,68010010372119423100321844),(514,1013431426019229853),(523,8264825944947502260245),(524,27490945146916),(525,1837518131225526338),(529,247615211824333216371779895321),(534,73751411773994993778720820),(535,2535581007851886648687804327264297),(537,53331616145476),(540,101708315557912),(541,74357129233564152391475347),(549,1040455223679312073),(551,10201784453),(553,123315045795672892948226114),(554,52232104517700),(555,2072672),(557,2089311044680208033123440248692745),(561,131957302001805),(562,16040190086),(570,3355779079),(577,7121289987050045800602),(579,1085487370991116421),(582,2535581005433850542014509609238572),(590,463918595744276548),(592,8855121764102300934165),(595,53332421566486),(596,56628405936150),(599,74357940935342691024519315),(600,55531914371117),(608,67625804152854),(611,9224444012877531635902),(613,1013422626637553797),(614,88255274414892394825711620),(620,999917878962077846),(623,702645110458195989),(628,60452047049508770017386517),(629,180756776931144553109288796164),(630,5608458778882961834008),(633,563001636575420442),(634,131951194325124),(636,7584096273),(638,1013430877135978650),(640,1139542661952815261),(641,1080987620459790493),(642,8855410051111422886086),(646,68727060865092),(648,5838954549),(652,123705863905308),(653,9076811514592278274198),(657,252559717614711136174987091972),(666,725165861938012254),(676,4612194980715181809705),(677,454917993894682649),(679,1824011180298485792),(685,73753182900152593737654468),(687,1062977070777794724),(690,132506655170726),(692,74357129233564145680179283),(694,9076798001586788524070),(695,60480052314153),(701,1071984270166769830),(709,10201563160),(714,70125630574459423940616337),(715,1139535514053419196),(719,1139532215585603741),(720,11207589913),(723,508962289807368260),(724,123709487784083),(727,62128916766737),(729,1010196855121254336839125844012),(732,1040457422434017319),(733,76473561025074554004021396),(735,1135039063399366828),(736,1080994217999302828),(737,1135039063399170220),(741,18611443511307611374461214762048102418),(742,16980549684),(744,1085494519158989007),(760,8523368657784918974599),(767,15034138720),(768,123158188138513),(773,557140121178950014990145552457),(774,4612190474917672140825),(775,7933005263191407755399),(776,1130530513351966886),(782,9002853371271070253108),(784,16443547700),(793,4161183782),(797,1040455223410835657),(815,279247368904425476),(819,7121298997547969544253),(820,213858904293420),(821,1787965337157812228),(823,1823994134176776196),(824,1842008532686258180),(828,3350793),(829,6308945990),(830,3350805),(832,252569994295951701054561918980),(833,3252517),(834,12953575596),(836,3350821),(837,117658012532788),(838,3763527633344072458260),(839,252559716987521837668862312452),(840,76473007717344430653481012),(841,1751949738305486914),(842,217707194990636),(844,222105241501740),(845,224854020571180),(846,8389091381),(848,309519165702342807445102247980),(849,6510215221),(850,309519165997400627436425879556),(851,103915527053364),(852,3350845),(855,6509764628),(860,3252551),(862,9002839868168164769829),(863,8389009453),(864,1783474935697080386),(865,16980508784),(866,8892371097102147199126),(868,1015920),(876,2028404386586195586886435954958342),(880,33853944789817235360546820),(886,106115355779217),(887,1022420481855488052),(888,4612190468319729909813),(897,539803519761609985081052635269),(926,1013429776952729733),(930,900803498021822473),(931,5704417299),(932,95508275970799701485330437),(933,7637744768020833730696),(934,30225949719762040749342724),(935,463918595274121235),(936,4094124070),(938,6912614447),(939,255035597508873005531893219332),(940,21761550277852453192908804),(941,72544330867511510353576126),(942,5111761501465224958596606862622853),(943,4868313155727798286914064020045970),(945,62128917127221),(948,6788964824609578360884),(950,8264843990133075779605),(951,65288783381670813104136245),(952,436895897998606361),(953,68010047270111171421732997),(956,120411020517526),(961,1013431426018943109),(962,2535524055356192562110757874286636),(963,8855405513423243591812),(964,72544072572557683256926340),(976,69823804902882792161992756),(981,58337681405931764137042065),(985,4026966036),(986,68725181653069),(987,9002857885865813893172),(989,70125999554385140944257157),(990,14610258207774662557762),(993,7047444454062500708488),(995,222854899623069645707736686598),(1008,62129319985199),(1014,309519165997544756919495245870),(1019,131956026753228),(1025,62129655373872),(1031,68726725189700),(1032,2028451433748703268921389000736772),(1033,46733271146521),(1034,1013428127148458119),(1035,1040450275608510671),(1036,56629546762262),(1038,6308945958),(1039,4161183766),(1040,5838979125),(1041,55615199897253658359308340),(1042,999917878962176150),(1044,1026926276546273389),(1045,120410953269398),(1047,55531042054180),(1049,1040457422434017446),(1051,8560320698774203703348),(1053,97314363261008),(1054,68725181423645),(1056,33853944789819433645621292),(1057,62128916733969),(1058,101715093651496),(1061,968384434159108228),(1062,4612194959272892874756),(1064,8560262140434176327816),(1066,4612194980716322824212),(1069,9076829470707073490961),(1070,15089711403761010049052),(1071,9224371956933029240979),(1074,68727060865084),(1075,64987179116064012466552977),(1076,2028451433748703268898849012367364),(1078,65289410679057909577621637),(1082,4026966052),(1085,9335097462319832735945),(1087,8855504620655411175476),(1089,46734747541533),(1090,1026930679088848965),(1092,16845750444),(1093,62128917299217),(1094,55531042127945),(1097,8855464086055177527368),(1098,68726255427661),(1099,68727664648261),(1101,436889300593090577),(1103,46732801245209),(1104,950360687451996212),(1105,68726725189652),(1107,6936804489577269633076),(1108,9003051565391755378821),(1109,8389287996),(1110,68725181546556),(1111,454910296977907782),(1113,382835108740366361),(1118,563017029335531597),(1120,13221142610),(1121,22542136057863),(1122,12819161110),(1123,3557081110),(1124,5570347030),(1128,60480052420646),(1130,62870046267194771252543621),(1131,46733271146525),(1132,9298059818841827352626),(1133,9999917138),(1134,6510329885),(1135,68727664943205),(1137,15717068780756244143063044),(1140,495452589698629654),(1141,8523413684433733386406),(1142,8523409190731657134287),(1143,9076811514592278274246),(1148,1071983720276877513),(1149,68726725320740),(1150,16913186940),(1153,309519165702225697360639754269),(1154,81915294171144),(1155,508946894631018513),(1157,83569393983572),(1160,279808000370424893023302664236),(1166,3136320334185749331972),(1169,1013428677844189334),(1171,508966136420106257),(1173,60480052568102),(1174,1013428677844287638),(1175,15717068780757343856017412),(1176,56631627399206),(1177,8855121781692070961176),(1181,8855337958878606925848),(1182,1103503968993730758),(1183,1080969473349263401),(1189,62128917159968),(1192,1085494518957662409),(1196,1787965337627713540),(1198,2072660),(1199,15053052124237241393218),(1201,60480052568105),(1202,6510305312),(1204,46734747344921),(1205,696387),(1206,75566055071188231870718099),(1209,46731391868947),(1213,46731727372293),(1214,328785314934104086),(1215,2147688468),(1217,972895731106570441),(1218,62128917176352),(1221,1126030763626258622),(1223,1837530776884232224),(1225,563012082607079492),(1228,4132331908230449299472),(1229,68727060865060),(1235,55531444805705),(1236,3355754521),(1237,8523395679932775022793),(1239,563009333827764284),(1241,47833453740057),(1246,6107603012),(1247,74357719596934553157623974),(1249,56631627472937),(1250,328789163828871193),(1252,14647097636780345917465),(1253,110620881945344067928195118),(1261,15053052124237241270304),(1262,8389492827),(1263,8523395679382079217814),(1267,7969916788280344584325),(1268,8523395679932774531204),(1270,85771571437601),(1271,67),(1272,98531513046213137300832328),(1278,5756068777312087449624),(1279,238713322386694149),(1281,119859250946199),(1284,454910296508121096),(1286,574474001627545014367587459225),(1288,950370032562618505),(1293,6510272597),(1298,6493974569610265034833),(1299,62128917299273),(1302,68010268698602296885616785),(1305,1013428127752831126),(1309,62127776063527),(1312,8781695141208057897161),(1319,563012082606973001),(1320,4161183769),(1321,1013428127752855750),(1322,9076798002144061571207),(1325,8254898198),(1327,46731190542358),(1328,68010268680581851062206621),(1330,6510215231),(1332,1139544861982818492),(1340,563003285440143392),(1341,19949416044134857900703748),(1345,13429734148748914237484),(1350,1044962122311327951),(1351,70126220870269782511984775),(1352,19949416053143705013501956),(1356,68723033915437),(1357,131957436235919),(1359,563012083211083824),(1360,9076811512392852299977),(1364,222854899623069645709615734790),(1367,454917444138770437),(1369,1319590975911280644),(1371,508967237542551600),(1372,123615321494837635043082244),(1375,74357719556396108056346774),(1376,27203708975714511892824068),(1377,15101067376),(1379,60480052051990),(1380,60480052076566),(1382,138003743482060),(1383,67103352950413652806238343),(1387,17593863946245),(1388,12885819488),(1390,3136297815085148217364),(1394,563012082606972948),(1395,999917878962077875),(1396,563012082606833700),(1397,1753280),(1398,807162900397201507375384698886),(1399,62871743399174749788635270),(1401,56628070391816),(1402,56629010014249),(1404,67705159069679699609854000),(1405,7969822190145161552008),(1408,56629009915929),(1410,1677885448),(1412,463910897015136273),(1418,68725181480980),(1420,68726724976693),(1421,563012081533165641),(1424,562996686692261913),(1427,4612194980716322824252),(1430,56629546786838),(1438,222854899623069645708810518553),(1442,6510215197),(1447,722987209224468274106188791845)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080269 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc42ed80050139 0x29c33d4031803a 0x1f7c3ec87c9078a 0x4432e801d0062) (w 0x1eb43b887188063 0x7400287e70f96 0x1560088031001a 0x12741fa889708b5)) (q (w 0x1661e2847b0442 0x23f402c84590b95 0x1d3c25384c10986 0x26cc10588e90cae) (w 0x1f6c38b83c50246 0x1f243d487df0fb2 0xc4006801d00aa 0x46008865d0022))) (q (q (w 0x21b457d837d02a5 0xc94534401d89ce 0x1e8c27c86f28063 0xc202ac01d036e) (w 0x149c30387f70a02 0x212c19a84d909ba 0x40408387b30ef2 0x139c31380dd028e)) (q (w 0x171441d808a8063 0x1354577898b08ce 0x8ec2ca405987aa 0xb943fb87030912) (w 0x26c04f811f00b2 0x4c4307863109ce 0x84401887a480b3 0x1804379403187d2)))) (q (q (q (w 0x1e8c008805900e7 0x1d5c055874680b3 0x1643d28a990d2a 0xdac1b4820d0032) (w 0x207c463815306ce 0xdd430781110262 0x15416b89ef0062 0x1e8a018c0110136)) (q (w 0x1e7c01881b700e6 0x1f841128a908063 0x17e419e83370046 0x220c46b87470972) (w 0x1e7c3d1872d01f2 0x27bc018805985ae 0x2a641d140318f36 0x1144554407385ae))) (q (q (w 0x14dc29989650252 0x44401f81a314f2 0x37407480fb0eae 0x1bc454c833900e6) (w 0xfa432987a50f3e 0x176c16b89ef09ce 0xc63cd80310022 0x50c360801f12b1)) (q (w 0x6ac4b289851296 0x1c4407989ef05ea 0xcac42180d8803f 0x1e6a01fc0f313de) (w 0x342018c031059e 0x5ac00c8757094a 0x23bc27e81111096 0x92c3fb84ab0a36))))) (q (q (q (q (w 0x1ee16b84e30c4e 0x101425a849f1541 0x9dc19f807b0117 0x29843c886270f66) (w 0x1d5a03dc52109c6 0x44440f83691532 0x37407480fb06ea 0x1cb428c82d700f6)) (q (w 0x1e4432a87a5107a 0xc432c85a90f3e 0x46409e407b8022 0x92c3fb851b0222) (w 0x138c5308627145a 0x1cb404581570a42 0x189c32a87a5107a 0x1ec32c871101e6))) (q (q (w 0x2bac3cb80310022 0x2140f781528063 0x1ee42281330262 0x264c01287e10551) (w 0x1ec0b340858a82 0x22e04d84e7108a 0xd44138829d0479 0x262c15c81d5002e)) (q (w 0x1ae44f885c50bba 0x14cc36085370a16 0x15044a5835f12ca 0x139c0d7879d0346) (w 0x162c21c83850136 0x1e7c313800507d2 0x1e942e686310bb6 0x83416a89a8802f)))) (q (q (q (w 0x374360866b0602 0x25944c2897315ae 0x252c4f7811b0d5e 0x1e6c166835b0b9a) (w 0x1e6c0d5815b13de 0x1abc4b287c68157 0x3360fd835f13de 0x1e742a0879b1296)) (q (w 0xe9c2d340ab8156 0x5c0d580aa81a3 0x1e6c3cf89ef0f4a 0x19043a483ae802f) (w 0x17cc2a084b50966 0xcec48889f10ad2 0x1ae40db872d0686 0x142c37986a90d5a))) (q (q (w 0x13e44c786930d82 0x252c2998965130a 0x10e427381af0346 0x1e7c31383e90e22) (w 0x25941e540ab8bb6 0xfa40d589851296 0x18bc04240d98f3e 0x266c2d288df0c86)) (q (w 0x5c05580d9010b 0x1e6c3cf89ef000a 0x42406280ba802f 0x22c03d81650ef2) (w 0x1c4421c809b09ce 0x194c3d2860d0292 0x27bc3cd80170f46 0x228a00bc0310022)))))) (q (q (q (q (q (w 0x45c2d2808b81ba 0x5e00b8aea8157 0x6fc20984ff050d 0x138c24b8099145a) (w 0x200c3c285e88177 0x186421640c593ba 0x18842af855d0736 0x20540a940d98b46)) (q (w 0x36e2d4810b028a 0x86c13d82d30479 0x72c1fe83630072 0x14ec0da804f03de) (w 0x36c0b2813300f6 0x16a40d7808f038a 0xfa438884390136 0x195400884e30a42))) (q (q (w 0x8040b140398062 0x171c2388ac70bce 0x1b042d5864280f7 0x100c180408f860a) (w 0x23c40883350862 0x17c030866b00f6 0x25cc56b814101ba 0x1bcc08c811b12fe)) (q (w 0x1e443d283e90176 0x56c1278547026e 0x225c48840618c42 0x128c2b4833b0686) (w 0x3b44b484b90bea 0x190c133832280f7 0x16942a082b90fc2 0x1ec39680610f3a)))) (q (q (q (w 0x1e943c8879f0072 0x189c01885db0caa 0x4400b84e30a42 0x170a00bc0171586) (w 0x15741d8840704f2 0x18840ad824f054a 0x5e00b8aea8063 0x27bc3fd82cd0e81)) (q (w 0x186166873a8073 0x7200bc0170f2d 0x1ee18b809b0372 0xed4019843b1095) (w 0x119c28584150826 0x189c27385370a66 0x5c008809b049e 0x20c01781528067))) (q (q (w 0x1dbc0b48afb046a 0xcc017c1a313da 0x139c03d8657016a 0x4400b83170136) (w 0x1cd42d786fa8067 0x17fc01b81b90386 0x1a400280330107 0x5c18b801107d2)) (q (w 0xa3c09281208067 0x894003866b0f66 0xeac2a0841b0d82 0xb5c39c8965130a) (w 0x24442b440079296 0xcdc19e84a30a16 0x1c46b88830a66 0x1f8435040079296))))) (q (q (q (q (w 0x2a6423687390a82 0x252c0038537107a 0x189c32b802f05ae 0xc5c008809b09ce) (w 0x8940f04007802e 0x1cdc3f9802f8a82 0xfa403482d7000e 0x5c03d803313de)) (q (w 0x195c40340078022 0x1ec003873b107a 0x1404180170022 0xc5c00883e900d2) (w 0x1e00b865d002e 0x199a019c1ab0e49 0x7540f688750d0a 0x13e43744083848e))) (q (q (w 0x23c0d5803e811f 0x2cc3fb40b58132 0x262c059c6351112 0x2a6c05080a30d0a) (w 0x142c23380c90196 0x14cc11a81bd0a6e 0xfe034803f011e 0x28c4c58525001d)) (q (w 0x2ee06480cb1536 0x2a6c05d85271315 0x28c05986850192 0x119c06480cb0142) (w 0x28604782350d46 0x284079812b113d 0x195c01f81a30066 0x5c003824f00d2)))) (q (q (q (w 0x1c05a801107d2 0x441f4801700d2 0x1bf411a80bc807f 0x25fc4d481a90402) (w 0x1c6c16b8011049e 0x105c14781d5002e 0x2c12059c03f000e 0x105c38d80b300be)) (q (w 0x2aca01fc007007e 0x8c2fc81e7044a 0x99c25c84b50e8e 0x27bc16b87b3051e) (w 0x1c01f84df0a8e 0x186030871e8167 0xfc00389ef0166 0x1cdc41e80948167))) (q (q (w 0xfe00b803f0166 0x23c04c81bd0141 0x28616583e900d2 0x2ce4cd82e91145) (w 0x1c9438e88650b4a 0x2ee08d8120816b 0x169424685c7068d 0x12c43f080bb0672)) (q (w 0x1fcc3d9828f0a96 0x2843fa84170e36 0xb5c1f4806902ee 0x1c24017871c8143) (w 0x137c4f786af05ae 0x1c4f78061000e 0x1cdc075871a805f 0x5c01f80a1005e))))))) (q (q (q (q (q (q (w 0xbe00389ef0022 0x1c00282cb0e31 0x143f34007805e 0x19740178007007f) (w 0x8d43d54007802e 0x212c4c18504805f 0x20dc018861b0762 0x1bbc3db82fb054a)) (q (w 0x56c127826f06aa 0x26412340618c42 0x27f427640a1846a 0x210c16686ea8197) (w 0x362065c0cb13de 0x1fec59088a3066a 0x32c39b871b0eda 0x56c32b80610142))) (q (q (w 0x441f48069049e 0x5c003826f001a 0x1c7c042871c80c3 0x332042c00d029e) (w 0x20042a080d10066 0x1a1401740cb900e 0xbe437f80cd83d6 0x210c35780dd022e)) (q (w 0x9bc00683550196 0x2ac39c40cb810a 0x2140658039059a 0x9bc00883e900d2) (w 0x2164f78017000e 0x9bc1aa808b05f1 0x1cdc1a189028117 0x1f842a881d50116)))) (q (q (q (w 0x1fec3f985410b4a 0x18432b80850fea 0x1c00883e900d2 0x18600b865d002e) (w 0x1c64045c8430df5 0x93c050800d000a 0xfc003826f02b6 0xfa400b806900c2)) (q (w 0x1e00b865d0022 0x197401f86570109 0x1e00b8061000e 0x20a030c2670c85) (w 0x93c11a8099037a 0x190418d86d88107 0x1d5a042c2d71532 0x38404283390236))) (q (q (w 0x1c5c54c86af01de 0x195c3f280af00f6 0xb5c3ed85470f52 0x5c03480070fbe) (w 0x1be203dc01107d2 0x1a418b808302da 0x1c00883e9002e 0x2ba042c0071216)) (q (w 0x1ec3ec80850cae 0xfa400b80690fbe 0x197400387db0022 0x114c351407b802e) (w 0x16941d48b190d36 0x1f6c3d486570fca 0x1ec3ee85410fc2 0x441f4801700d2))))) (q (q (q (q (w 0x5c32e80070fbe 0xae42d287e480f7 0x7540ad87dd0cae 0x1f7c00883e900d2) (w 0x21600b807b000e 0xd5417c80dd0d5d 0x2be006871704de 0x1f7449585c91205)) (q (w 0x28411e824f0402 0xd0c37c82350132 0x1ccc32b87e51086 0x1f6c1378085015e) (w 0x1f7c03d800d0e2e 0xfa400b8069000e 0x29c01340078022 0x1a008c7d90fb6))) (q (q (w 0x5c32d80170cba 0x15e41f28464800f 0x158200bc0530aee 0x24b43bc8607076e) (w 0x15e4305875c804f 0x146410081070a06 0x44441e88c70e5a 0x1740f980270f4a)) (q (w 0x16a427287890caa 0x90c54685210c4a 0x44414440278a86 0x9414682ba80bb) (w 0x19407988b30d02 0x159c2a380270e22 0xf42013c2d713de 0x9c442879d0a1a)))) (q (q (q (w 0xc6400387950f46 0x7cc454402795d6 0x97425582e30562 0x21ec30f82eb001e) (w 0x84c10a854304b2 0x21443fb407b9066 0x26c27382e502e2 0x1e6a042c3d904b2)) (q (w 0x9c04287a3003e 0x286c3cc40a7800e 0xe5a053c0a70f36 0x248c3dd84ad078e) (w 0x138c22583d90c76 0x9640538aeb015f 0xc22013c007004e 0xb5c46380a7832a))) (q (q (w 0x1c01385650402 0x3462ed86c88197 0x1e6c065879d055a 0x121a065c0270f2a) (w 0x139c50680b705ca 0x4740f182530136 0x254430b83d90b9e 0x3cc03980d08137)) (q (w 0x32c1f4809b0e22 0x2bac00380270bb6 0x59a013c0270cb2 0x222432884c709aa) (w 0xc5c1c482170462 0x15dc2ba8213069a 0x1c72039c1b90c4a 0x2de38a8723149e)))))) (q (q (q (q (q (w 0x9c0af87630d91 0xbc05c86a28197 0xc5c03985d5069a 0x85c0f6801281b3) (w 0x4e1b386850c66 0x90c2a1831701b2 0x22cc4bd868081b3 0x36439184a101b7)) (q (w 0xb5c2b382ad0ffe 0x1d8c41e873f13de 0x3660658027000e 0xd340a8802f0171) (w 0xc5c31280730baa 0x4c12185430372 0x219205cc3170486 0x1f543e788930166))) (q (q (w 0x36e07980da8167 0x2cc2a380b90e2a 0x1f544f782d70ace 0x32c31c80d911b2) (w 0x2ce16b8027000e 0xe2401782ab15f1 0x1cc2e285d5069a 0x90c2a181b9062e)) (q (w 0x4e18b82430026 0x1fcc00980db0e35 0x1fec41e8737149e 0x2cc3fc87cd0cae) (w 0x1c2b382d713de 0xb2c3924013804e 0x4c04280270cae 0x8c107402f800e)))) (q (q (q (w 0x804053830c8047 0x8a039c2d71066 0x3cc45184b90b4a 0x1cc05a802385ae) (w 0x1a42b3802f0c72 0x21401389ef07d2 0x2ea017c0070026 0x20ca039c2d701d6)) (q (w 0x1fca053c2d70b42 0xa3c03980a715ca 0xbc38d84171026 0x4c1f4808500d2) (w 0x23f2009c027000e 0xbe00980270cae 0xb5c01b81b905cd 0x18e418b85ff1436))) (q (q (w 0x1fbc0118718806f 0x1f9a011ca1b13de 0x8c38d84170d1a 0x159c009802f006e) (w 0x9c32d8027000e 0x8e12c80ae8027 0x4e013865d0025 0x157401a864505f1)) (q (w 0x9e2e6854302b6 0x18942a183d700f5 0x119c12b402f84b2 0x118c2f185e5002e) (w 0x17142808a690b46 0x9643128a4107ae 0xbc04c83610b9a 0x168c1cd880e802f))))) (q (q (q (q (w 0x56c310855d0ac2 0x90c01340378a86 0xe7c22a8000804f 0x221423d888d0a5e) (w 0x159c3d187950f3a 0x21401389ef0976 0x1e6c0038013108a 0x1e52000c013008e)) (q (w 0x1e6c4f7858b0ee2 0x85405e40278002 0x1704139813503d6 0x29a429282c710be) (w 0x122424885010fee 0xd842e6863104b2 0x75405f40738132 0xe6c2cb85530776))) (q (q (w 0x186429f8073081e 0x9640008099002e 0x9c01785cd07b2 0x5e0098361000e) (w 0x1ce04380930561 0x1cb400b88430de5 0x1e8c2c5879d059a 0x9c017800113de)) (q (w 0x63d2879b000e 0x198a00bc243006d 0x1e92000c0010c72 0x10cc0e640278ca6) (w 0x1e7444287690872 0x8da00bc795002e 0x4c01380170136 0x1c00085db13de)))) (q (q (q (w 0x61c000caeb0f36 0x21fc17c40178026 0x15742b08035088a 0x150c121815b0c42) (w 0x1dc43e7402784de 0x1da405587d4805f 0x5c01380b7005e 0x44f7826f001a)) (q (w 0x28200bc0070026 0x1c1c1aa802f819a 0x195c0a7826f0072 0x964009814f1086) (w 0x5c1f48069000e 0x111428240378002 0x15742b0803107ae 0x9642a1815b0c42))) (q (q (w 0x24464403187b2 0x14dc09e81410846 0x259408d8973130a 0xc4055871d0356) (w 0xfa403480370c72 0x27bc137800d002e 0x2600380130002 0x208c3fd8357114d)) (q (w 0x9bc3e680270fe6 0x432d80090ff2 0x25201bc0070026 0xe6000865b0012) (w 0xbe1aa826f005d 0x18e401880ab0fe5 0x243fc80370072 0x4c000826f0cb6)))))))) (q (q (q (q (q (q (q (w 0xbc0454009800e 0x140a782cd0e6a 0xb84039402f93de 0x11142e1815904f2) (w 0x56c310855d0ac2 0xc612c826f0a86 0xc43f481cf0e39 0x1a401786390156)) (q (w 0x3400b83e904b2 0x1c009800104de 0x196c004803f0012 0x261e880018002) (w 0x19fc03683d30d25 0x7d200bc02103ca 0xc2418683670222 0xb5430a861b0402))) (q (q (w 0xee40168301017a 0x11142e1827304fa 0x18842ae8561006a 0x1c2a1824302b6) (w 0x211441187a28043 0xb6011879d0f2a 0x215457482c9002d 0x1c4458d8b27134e)) (q (w 0x14ac56c879d110a 0x1e54016802313de 0x195400480210046 0x4c00385210046) (w 0x432c8aeb0002 0x1e5c000c0010cba 0x4e3b187c88013 0x1c3f187db010a)))) (q (q (q (w 0x195c00440178002 0x4bc183868e8043 0x2084289881d06d6 0x1c3d485670036) (w 0x7544cd401b8002 0x1be404180a10fba 0x394399831702da 0x6c3e4800704b2)) (q (w 0x1f9400b87d90002 0x43f187db0042 0x38429140098012 0x46c4d48ad70282) (w 0x159c0d586af14a2 0xb5c38b87a9000e 0x2600087db0012 0x400bc65b0f2d))) (q (q (w 0x19743cb40098012 0x2600480010037 0x1f94137802700f9 0x6ac08d813d01ba) (w 0x1c5c00387db0042 0x40048797001a 0x8c018807c8047 0x6ac08d813d01ba)) (q (w 0x1c5c01087e504de 0x1c0048797001a 0x400d80010fb6 0x1e62000c001002e) (w 0x25c37940078cae 0xb3c445800980aa 0x1e54000821d033a 0x16457a84a90ec6))))) (q (q (q (q (w 0x1400389ef0f3e 0x5e36186570002 0x7409880f502a5 0x84404b88670c1e) (w 0x1cec3e887010372 0x1c7c41e876309f2 0xb2c15088070f3e 0x31a00bc001002e)) (q (w 0x136c26c8613077a 0x3a43a3401d8c4e 0x5c15087ea8043 0x201200bc001000a) (w 0x5e00080170542 0x12a404a81f90fe9 0x400b87f50f36 0x8e0fc84a8802f))) (q (q (w 0x5c32a865d0f4a 0x44400e40278002 0x19743cf402d8952 0x1e6200bc017004e) (w 0x200c4e540278cba 0x20ac1f28152805f 0x1e52018c7f712da 0x15439640358cae)) (q (w 0x26ac5088657043a 0x1d8c01a84e703a2 0x1d3201ac001002e 0x1a8c4a581db08f6) (w 0x77414784b90042 0xb5c23a80f9034e 0x1fdc31a8030806f 0x71c21e818a8063)))) (q (q (q (w 0x3c1d98107014a 0x74417281710f12 0x1d8c3eb83d909ce 0xd43a087a50372) (w 0xd600b8001006e 0x87439680090f29 0x11dc22988108013 0x1d8c351867108da)) (q (w 0xa4c16b89ef08ea 0x401a80398042 0xabc1b5828a806b 0xfe16b82030336) (w 0x84335869d0d29 0x11d401f805593de 0x16616b81d70526 0xd4036c4570ff6))) (q (q (w 0x37414840358002 0x103430785f10736 0x28c1ec84e715de 0x1f5c0dc80970922) (w 0x2432b87410e0e 0x5c01b888b0ec6 0x1494007850b0002 0x401c80350a4e)) (q (w 0x7a004c00100da 0xb2c01c87250cae 0x403680010012 0x18ca00bc6c90013) (w 0x8402a8a7b06d6 0xa4c34e8a9908ea 0x5c3e0800105ae 0x1643d240098012)))))) (q (q (q (q (q (w 0x2432a865d0002 0x5c32e87a2802f 0x1400380098012 0x1c01c88fc800f) (w 0x400280090fce 0xd240048005004e 0x75430e40078012 0x80414e825d044e)) (q (w 0xd643c3882a8013 0x18c42cf87f712da 0x1cb408481b70b76 0x5e1ad85cd001a) (w 0x197c25b812507e1 0x262c03783ed06ce 0x5740ea80150452 0x138430d81730602))) (q (q (w 0x15b42e68137003a 0x31c1de82070c4e 0x560db81090c62 0xc3c564836700fd) (w 0x5449f401f840e 0xc040ea82270566 0x17341ad872d0212 0x189c270861b040e)) (q (w 0x1e5423d80c7077a 0x7c088801d09ce 0x343cd879f0c62 0x139c3ca847b168a) (w 0x18c400f8111003a 0x56006879f0f36 0x1cb408485350b75 0x23742e6800d06b6)))) (q (q (q (w 0x5401ac50b022a 0x4006879b008e 0x26fc2804015800e 0x1d6c32383710012) (w 0x2adc2f485c50b46 0x11ec2e686310c4e 0x167c1ac80308013 0xc3a018c72d06b6)) (q (w 0xf7c2be82010622 0x14dc53280310ba6 0xa5c37981b70b76 0x173400a80010a86) (w 0x424023835b0c4e 0x343cd847b0e5a 0x185c5464031800e 0xef437984e1002e))) (q (q (w 0xa0c44288af1136 0x11c31380310f3a 0x1e5423d80150002 0xc6003800d0f36) (w 0x241598a650cbd 0xd6c00a80010a86 0x11ec3968109008e 0x1c006879b0f2a)) (q (w 0x4cc0a980190222 0x280a004c0310262 0x174c0c4875b0662 0x5c0db809f084e) (w 0x22bc44d83bd0de6 0x54c004879d110a 0x11ec01881310266 0x543cd80010f2a))))) (q (q (q (q (w 0x1cb4084804706b6 0x10a004c007001a 0x167c0b98691029a 0x5c457382e50c2e) (w 0x139c4ef89ab0f12 0x1cb4084800907b2 0x540038047001a 0xb944f3800e8013)) (q (w 0xf64273878902e2 0x14dc379847b0f2a 0x1e6c00481a70b5e 0xd4003800d002a) (w 0x1c00680470f36 0x26144b28b3c8013 0x1e4400080159296 0x5e2c586570356))) (q (q (w 0x3d2018c1ab0029 0x1f1400a4035811a 0x2bcc09d84b4806f 0x115c00480168073) (w 0x1c940198036802f 0x400480170ff6 0x5e49784b48013 0x198a019c60f15dd)) (q (w 0x2431c8007001a 0x9943178910806f 0x10e1c588df1256 0x33c02281390eb1) (w 0x1784564856f15e6 0xb4402189dd0bba 0x81c2b684b50966 0x120423b847b13de)))) (q (q (q (w 0x38c2a38868808b 0xc56e824d1186 0x11ec23b80450e3e 0x189c299853708a2) (w 0x1560d58710808f 0x14bc5328197061d 0x164236804480b3 0x6ac313871f040e)) (q (w 0x1c0008037008e 0x25c01940458012 0x289c297879508ce 0x1cb437981090146) (w 0x142c00681a7035a 0x177446840338346 0x12ca023c8a3096a 0x257c021867d01fa))) (q (q (w 0xb440c4816b0666 0xd54051804701ba 0x23c0d382070e12 0x11b44b581a30862) (w 0x10e513852f0356 0x15402181ab0e3d 0x149c08a85330066 0x400380450a16)) (q (w 0x178421740338012 0x10e23d88a30972 0xb4401d80790999 0x20cc2ea82010432) (w 0xd12022c54711f2 0x764317847504aa 0x77c46f864302fa 0x11438e85a51336))))))) (q (q (q (q (q (q (w 0x1a2433c86a90086 0x11444f7850f131e 0x11ec38a84810a66 0x18842ad40458a6e) (w 0xdc02240478a86 0x400380090066 0x1144f78014808b 0x128c02140158002)) (q (w 0x5f2021c46d096a 0x28ec18582db0fda 0x29942878515032e 0x2302022c52f00b2) (w 0x86401d8a8f123a 0x160410085d505a2 0x217201dc83311f2 0x114c32181d90c5e))) (q (q (w 0x1c742d2899b11be 0x11dc02187150076 0x114233847b08da 0x244b581a7011e) (w 0xcc00a80370002 0x6ac00a4033800e 0x343cd40158066 0x1aec2e38aec8067)) (q (w 0x19c45968ac90282 0x93446189730236 0x1c6c3d884bb0077 0x400387f50066) (w 0xacc01c4043802a 0x13cc45e89108073 0xda40c985f71592 0x2c044d4811b0332)))) (q (q (q (w 0x10c01cc039040e 0xcc38d82070ada 0x431380070fea 0x10e00a87b10012) (w 0x1384100810d11d5 0x186430d82df1352 0x1a52022c62705aa 0x16632f836906d6)) (q (w 0x92415985ad005d 0x272408d86db00b2 0x1ec4004802f849a 0x1c6c00080430ace) (w 0x2092036c015006e 0xf641f284ef026a 0xb8407880d5008a 0xd5408d861b05be))) (q (q (w 0xc0401580f480df 0x136c4f4860705fa 0x1884257407386aa 0x6343f9800f0a86) (w 0x34c06b8a090146 0x135c40b8153077a 0x30203dc62714aa 0xe0c06487f70882)) (q (w 0xbf4028804b0ba6 0x12ac25683971316 0x1a1403d86130c0e 0x189c039844f021a) (w 0x1f3403b890506aa 0x1c38d800109de 0x262c462857c80e7 0x1ee30b86130c4e))))) (q (q (q (q (w 0xe0c01a8049072d 0x28c24888db05fa 0x12b403d85d30fee 0x13844158607093e) (w 0xd61ec83550c4e 0x178c15584670309 0x32203dc5a5153e 0x15ec0bd840906ee)) (q (w 0x1fcc03d85c50afa 0x14402b804b1066 0x1ee1ec8627020a 0x17141c18a250bc5) (w 0x7f44c585a505f2 0x12c41986110fe6 0x1461ec805100ae 0x120c56685d51315))) (q (q (w 0x34c06b80a3031a 0x434342805102a6 0x26aa028c3550002 0x113c028807b05ee) (w 0x1c0378073006a 0x69439b81a90dfa 0x243cd871b0236 0x5401b806d0346)) (q (w 0x17f401c40358086 0x81c01d811b061a 0x12ec3fa80330e36 0x1a9403040378f62) (w 0x2d3a021c9c509d6 0xe3c3418229149e 0x10c15983cd14f6 0x38c426836906d6)))) (q (q (q (w 0x46c0358077027e 0x31416489ae8087 0x11342d2836b0736 0x60c3f985bf0342) (w 0x18dc02d883302d6 0x2b40298685063a 0x30c15582c50dda 0x18e408280810092)) (q (w 0x124405183550f62 0x266c0ec83228093 0x11c3f940518b4a 0x1124426836b00a2) (w 0x1f34024818f0886 0x1cdc1aa80a30086 0x1ac52f81a30dfa 0x1e6c08d802f00e2))) (q (q (w 0xdc2b380330e36 0xd42858527022a 0x1c00480150f62 0xcc44c540098002) (w 0x1e0c0ba85d30c6e 0x2c290810f0312 0x23b4007400b813e 0x262a00ac6130c6a)) (q (w 0x2c35385d50f86 0x16a42908089013e 0x139426580150216 0x112c0b8800e8017) (w 0x1e7c5848794802b 0xa64140402f856a 0x43439e874b11aa 0x1bcc00e8089013e)))))) (q (q (q (q (q (w 0x6cc007802f0f3e 0x2b3c27a84cb001a 0x16a429084e50212 0xef43098a52805f) (w 0x7e2908b2d003e 0xbc3af81110f3e 0x16a42728109001a 0x249c42d8828805f)) (q (w 0x1bcc00a80338f2a 0x189c017800b127e 0x19541c68001001a 0x2b3c27a84cb026e) (w 0x148427280070212 0x552005c0090b52 0x12d456480f70b92 0x81c00e856d0222))) (q (q (w 0x1e7c3ca872d0162 0xad401940158c4e 0x29ec0338228805f 0x1a0c073815503d2) (w 0x1641b584b5149e 0x584088884d071e 0xd0c01786f30112 0x42c3ca872d0676)) (q (w 0x189c00a87890032 0x7a00ac9ef001a 0x7e290801d0222 0x5c404887730fed) (w 0x1e7c3c483d90896 0x342908015003e 0x104579401589ca 0x1a542b5866b0bbe)))) (q (q (q (w 0x17ec16e817d0032 0x206418684f506d6 0xd0c0888133061e 0x1cb4103801d0676) (w 0x5200cc9ef0f3e 0x432a838d0016 0x2e0048007026e 0x1bca00ac6550011)) (q (w 0x13a00ec1c5005e 0x112c4ef80910296 0x1e24085801d07b2 0x6ec00a838d0032) (w 0x148400086270016 0x16a4003800d026e 0x1fda005c00909ca 0x138c530844b02e2))) (q (q (w 0xec2b68038802b 0x1c443d2879f040e 0x189c32e89ef0976 0x2432a80010a42) (w 0x2c38840198016 0x4440268a32803b 0xbe4082890507ca 0x604249844c805f)) (q (w 0x5bc281800f05fa 0x155c2ac82df00b6 0x23ac30885d30c96 0x8a4100857d0af2) (w 0x189c01781d503ee 0xbe310854300ee 0x80402286bd0451 0xd743d088eb020a))))) (q (q (q (q (w 0xbc3108543069e 0x1e7431082970de6 0x1e5403280771046 0x1484120801d0f4a) (w 0x2400c86550002 0x2432e800b000e 0x640048521002a 0xbe32e8710802b)) (q (w 0x25a409f806500b9 0xbc03b872d01da 0x2c0048019002a 0x2432e87950002) (w 0xa401588a0802b 0x110c206804b09ea 0x52c00782410a7a 0x5c432e84d9095a))) (q (q (w 0x138c1ec863b0896 0x1c0008019002a 0x5600580090a42 0x5438882d90f29) (w 0x1a9200cc0010016 0x241c2f48a3b004a 0x24ec19d822b045a 0x53c38489330dd2)) (q (w 0x50a012c7450e2a 0x7243a2802509d2 0x2400380190382 0x540d1800b0002) (w 0x138c00f879e8033 0x7e00080090032 0x228413a877303f9 0x4f40a080dd00be)))) (q (q (q (w 0x24f42c0800f0222 0x112c0b884d915ce 0x7c1ec80af0c76 0x4003801d0482) (w 0x540d1800b0a42 0x1974004801909c6 0xecc3fb40098012 0x5c40e3878905ca)) (q (w 0x1e8a005c4e707b2 0xaf403440158012 0x1c3fc8015001a 0x5200cc0090f82) (w 0x2400c852b0412 0x1a2c01887188013 0x243f387ad000e 0x140138001000a))) (q (q (w 0x1e00483490012 0x18c070867113b5 0x25944ff8141027a 0x27fc4c289650226) (w 0x2572004c1ab1296 0x4c3f14015800e 0x3c24880748027 0x1e2449e82e503a6)) (q (w 0x1f7c00583d902e2 0x139c3f287e3005a 0xec42a487dc8017 0x8c3ef81c70736) (w 0x45444586f90922 0x1f6c009800b0a16 0x43f180150fca 0x2e0038797001a))))))))) (q (q (q (q (q (q (w 0x1f6c00580090e2d 0x1c00087a90fc6 0x26a42dc87de8013 0x19ac1e782dd165a) (w 0x25f436087c90d72 0x252c4b288c3130a 0x1ea408d81ab15ae 0x1c5c00480030976)) (q (w 0x1f8c00087db0016 0x26003801b000e 0x1f92005c00d0f2d 0x1a8a009c00712ba) (w 0x1444253869b12be 0xb5c0eb812d007e 0x243ec87db0026 0x1c00087a90fc6))) (q (q (w 0x4c003800a8027 0x1c5c00480108017 0x6a004c0070016 0x1ef2003c009000e) (w 0x27242998a7912ca 0x190a004c96b0356 0xca2005c8ad1506 0x15044988265155e)) (q (w 0x4610389631386 0xa9a009c0d1000d 0xb5c0eb80210526 0x75c53d88c70456) (w 0xa4c16b869d0042 0x2d3c20c401593de 0x1b5c37086690d12 0xc0c2fb862f0da2)))) (q (q (q (w 0x22b400586431156 0xeba005cb150c82 0x1ab40d384b30a9e 0x1a640cf838f0f6a) (w 0xdac0ca8a650cd2 0x2e005831f13de 0x6611c83030971 0x299433a846f00f1)) (q (w 0x8b43348321040a 0xe842a68419044e 0x22b432185f70c5e 0x225400c89ef0c82) (w 0x67c0d3817e8037 0x6c18f89ef06d6 0x2c2a388950006 0x2ae2005c019002a))) (q (q (w 0xebc1c586b508de 0x260048a6507de 0x9a4113822d040a 0x22b41828643086e) (w 0x1ed400440158032 0x2774407820514ca 0x99c1358227045a 0x23ea004c019002a)) (q (w 0x2c00481d90b62 0x4c00080070bb6 0x1c32c80070582 0xf42b680168013) (w 0x2e00c8af3040e 0x17141de8111157d 0x81c15f8391061e 0x8453d40158c4e))))) (q (q (q (q (w 0x5e4f786330d3a 0x6e003865b0f3d 0x221441781d5024d 0x18f42d182950f3a) (w 0x180c30a862b0f2a 0x173c32d82230d8a 0x197c08880170036 0x400380150032)) (q (w 0x5600480130c72 0x1c7a00ec293002d 0x7e3cf800d0236 0x42405488670f29) (w 0x1cb437986d51146 0x69c0d6866f11c6 0x15408d81250252 0x142c29981a313de))) (q (q (w 0x6432f865b0222 0xb040008009000e 0x40098015003a 0xa8a00ac009000e) (w 0x9b2011c565077e 0x5f445e84b30a9a 0x15b425a80e70bee 0xe440058309044e)) (q (w 0x12d2005caf3040e 0x81c00581390ada 0x2254560400b95e6 0x49409489bd065e) (w 0x27bc44287950f3a 0x8c36280258cb6 0x189c003800b003e 0x400480130032)))) (q (q (q (w 0x6432f864d0222 0x540048013003a 0x1c2ed82c30002 0x1400385db013a) (w 0x5616b81d68017 0x76320826b0c79 0x1c32d82230035 0x474012401b8c72)) (q (w 0x27400f85cf0aca 0x80410380070bb6 0x742fb8a5b0612 0x240098019002a) (w 0xb0c00080050016 0x1c32c80070bb6 0x5f445e88408013 0x56306871e8017))) (q (q (w 0xa6a00cc00d0e39 0x1a74010801714f6 0x5e35f89ef0526 0x1a6c23c846f0b65) (w 0x27bc1b48a651332 0xb6c005401d8d7e 0xc22005c5f70bfa 0x81c3aa800b003a)) (q (w 0x3400a400b8d7e 0x27bc00385db0f3e 0x2abc1d2888c801b 0x2c44a85410022) (w 0x5c00682070eaa 0x2400385db0d7e 0x4c160800113de 0x119c0bc400b800e)))))) (q (q (q (w 0x142c292852f001e 0x6c315863c801b 0x8c14a800d0b46 0x159c155857f0ba2) (w 0x5c04e800b0b9e 0x176c00080090026 0x1e72006c005000e 0xa144cc40118032)) (q (w 0x87c2fe87510612 0x20bc44688ad1136 0x123c00740158742 0x185c0b882e5141a) (w 0x4744a883d909ce 0x173c38887950b0a 0xc00880150cb6 0x5c35f809d001a))) (q (w 0x2400385db0002 0xb0c00980050016 0x1a000c0070bb6 0x1a000c0010cb2) (w 0x87970cb6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h27 h28 h32 h44 h46 h52 h53 h58 h60 h64 h81 h91 h106 h127 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080269 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4146,(R u1 Z3 1),(R u1 Z3 1)⟩,Z936,Z1849,(R u121 Z2930 121)⟩,⟨Z174,Z1129,Z2031,Z3489⟩,⟨Z486,Z1339,Z2365,Z3911⟩,⟨Z702,(R u128 Z1648 128),Z2676,(R Z4039 u106 106)⟩⟩,⟨⟨(R u1 Z43 1),Z992,(R u101 Z1891 101),(R u121 Z2979 121)⟩,⟨Z287,(R u85 Z1168 85),(R u57 Z2067 57),Z3550⟩,⟨Z521,(R u21 Z1452 21),(R u127 Z2414 127),Z3935⟩,⟨(R (R u15 Z750 15) u143 143),Z1726,(R u101 (R u85 Z2746 85) 101),(R Z4074 u32 32)⟩⟩,⟨⟨(R u1 Z92 1),Z1038,(R u101 Z1935 101),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z400,Z1219,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3665⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1519,(R u57 Z2490 57),Z3959⟩,⟨Z819,Z1771,Z2802,Z4095⟩⟩,⟨⟨Z146,(R u21 Z1077 21),(R u101 Z1997 101),(R u128 Z3306 128)⟩,⟨Z462,(R u121 Z1271 121),Z2222,Z3825⟩,⟨Z613,Z1545,Z2591,(R Z4019 u32 32)⟩,⟨Z901,Z1809,Z2875,(R Z4119 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4155,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z946,Z1861,(R u121 Z2934 121)⟩,⟨Z178,(R u21 Z1140 21),Z2044,Z3496⟩,⟨Z497,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2377 u106 106),Z3918⟩,⟨Z718,Z1653,Z2683,Z4043⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1896 101),(R u121 Z3039 121)⟩,⟨(R Z297 u69 69),Z1180,(R u57 Z2080 57),Z3604⟩,⟨(R u27 (R u15 Z529 15) 27),(R u21 Z1462 21),(R Z2430 u79 79),Z3943⟩,⟨(R u15 Z782 15),Z1730,Z2766,(R Z4081 u106 106)⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1044 21),(R u101 Z1939 101),(R u128 (R u127 Z3245 127) 128)⟩,⟨Z404,Z1226,Z2203,Z3690⟩,⟨Z595,(R Z1524 u32 32),Z2547,Z3989⟩,⟨Z823,Z1775,Z2813,(R Z4103 u106 106)⟩⟩,⟨⟨Z152,(R u21 Z1083 21),Z2016,Z3319⟩,⟨Z469,Z1305,Z2267,Z3895⟩,⟨Z617,(R u27 (R u15 Z1565 15) 27),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z4023 u106 106)⟩,⟨Z908,Z1818,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4125⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z968,Z1868,(R u121 Z2939 121)⟩,⟨Z182,(R u21 Z1144 21),Z2050,Z3517⟩,⟨Z512,Z1431,Z2387,(R Z3925 u32 32)⟩,⟨(R u15 Z725 15),(R u37 (R u1 Z1678 1) 37),Z2692,(R Z4065 u32 32)⟩⟩,⟨⟨(R u65 Z67 65),Z1021,Z1905,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z333,Z1194,Z2126,Z3635⟩,⟨Z542,(R u85 Z1487 85),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3949⟩,⟨Z790,Z1750,Z2771,Z4085⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1060 85),(R u37 Z1960 37),(R u127 Z3263 127)⟩,⟨(R Z429 u137 137),Z1231,Z2207,Z3810⟩,⟨Z601,Z1533,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3997⟩,⟨(R u21 (R u1 Z847 1) 21),Z1788,Z2838,Z4107⟩⟩,⟨⟨Z158,(R u85 Z1104 85),Z2021,Z3327⟩,⟨Z474,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3901⟩,⟨(R (R Z666 u69 69) u79 79),(R (R Z1600 u79 79) u91 91),Z2632,Z4027⟩,⟨Z924,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2908,Z4131⟩⟩⟩,⟨⟨⟨Z35,(R (R Z983 u81 81) u91 91),(R u37 Z1882 37),(R u121 Z2943 121)⟩,⟨Z186,(R u85 Z1158 85),Z2056,Z3524⟩,⟨(R u15 Z517 15),(R (R Z1442 u91 91) u124 124),(R u15 Z2400 15),Z3930⟩,⟨(R u15 Z734 15),(R u101 (R u65 Z1704 65) 101),(R Z2699 u124 124),(R Z4069 u32 32)⟩⟩,⟨⟨Z87,Z1031,(R u37 Z1912 37),Z3158⟩,⟨Z353,(R Z1206 u32 32),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3645⟩,⟨Z567,Z1507,(R u128 Z2478 128),Z3953⟩,⟨Z815,(R Z1760 u106 106),Z2791,Z4089⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1068 85),(R u37 Z1972 37),(R u128 (R u127 Z3298 127) 128)⟩,⟨(R u65 Z450 65),(R u57 Z1242 57),Z2218,Z3820⟩,⟨Z606,Z1540,Z2583,Z4006⟩,⟨Z896,Z1799,Z2855,(R Z4114 u106 106)⟩⟩,⟨⟨Z163,(R u85 Z1109 85),Z2026,Z3359⟩,⟨Z478,Z1335,(R u101 Z2317 101),(R Z3907 u106 106)⟩,⟨Z683,(R u128 Z1642 128),Z2644,(R Z4035 u32 32)⟩,⟨Z929,Z1845,(R u57 Z2926 57),Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4149,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u27 Z941 27),Z1854,(R u121 Z2931 121)⟩,⟨Z175,(R u21 Z1130 21),Z2034,Z3491⟩,⟨Z488,Z1340,Z2370,Z3913⟩,⟨Z704,(R u128 Z1650 128),Z2677,Z4040⟩⟩,⟨⟨(R u1 Z44 1),Z995,(R u101 Z1892 101),(R u121 Z2981 121)⟩,⟨Z288,(R u85 Z1169 85),(R u57 Z2070 57),Z3598⟩,⟨(R u27 Z522 27),(R u21 Z1456 21),(R u127 Z2416 127),Z3936⟩,⟨Z777,Z1727,Z2753,(R Z4075 u32 32)⟩⟩,⟨⟨(R u1 Z102 1),Z1039,(R u101 Z1936 101),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z401,Z1220,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3668⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1520,(R u121 Z2516 121),Z3981⟩,⟨Z820,Z1772,Z2803,Z4096⟩⟩,⟨⟨Z149,(R u21 Z1078 21),(R u101 Z1998 101),(R u128 (R Z3316 u124 124) 128)⟩,⟨Z463,(R u121 Z1280 121),Z2254,Z3854⟩,⟨Z614,Z1550,Z2592,Z4020⟩,⟨Z903,Z1810,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4120 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4159,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z954 27),Z1865,(R u121 Z2936 121)⟩,⟨Z179,(R u21 Z1141 21),Z2046,Z3498⟩,⟨Z499,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2382,Z3920⟩,⟨Z719,(R u37 (R u1 Z1666 1) 37),Z2685,Z4045⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1898 101),Z3105⟩,⟨(R Z298 u69 69),Z1182,(R u121 Z2102 121),Z3613⟩,⟨(R u15 Z530 15),(R u85 Z1475 85),Z2435,Z3944⟩,⟨(R u15 Z784 15),Z1732,Z2767,(R Z4082 u106 106)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1049 21),(R u101 Z1941 101),(R u128 (R u127 Z3246 127) 128)⟩,⟨Z405,Z1227,Z2204,Z3691⟩,⟨Z596,Z1527,Z2551,Z3990⟩,⟨(R Z827 u79 79),Z1782,(R (R Z2830 u53 53) u63 63),Z4104⟩⟩,⟨⟨Z155,(R u21 Z1085 21),Z2017,Z3321⟩,⟨Z471,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2270 u106 106) u124 124),Z3896⟩,⟨Z618,(R u27 (R u15 Z1570 15) 27),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4024⟩,⟨Z920,Z1819,(R u128 Z2890 128),Z4126⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z969,Z1869,(R u121 Z2940 121)⟩,⟨Z183,(R Z1154 u151 151),Z2052,Z3519⟩,⟨(R u15 Z513 15),Z1432,(R u15 Z2389 15),Z3927⟩,⟨(R u15 Z727 15),(R u101 (R u65 Z1692 65) 101),(R Z2694 u124 124),(R Z4066 u32 32)⟩⟩,⟨⟨(R u65 Z69 65),Z1022,(R u37 Z1906 37),(R u121 Z3138 121)⟩,⟨Z336,Z1195,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3639⟩,⟨Z547,Z1496,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),(R Z3950 u106 106)⟩,⟨Z792,Z1751,(R Z2776 u53 53),Z4086⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1062 85),(R u37 Z1961 37),(R u128 (R u127 Z3292 127) 128)⟩,⟨(R u65 Z434 65),Z1232,Z2211,Z3811⟩,⟨Z602,Z1537,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3999⟩,⟨(R u21 (R u1 Z849 1) 21),Z1791,(R u127 Z2849 127),Z4109⟩⟩,⟨⟨Z159,(R u85 Z1106 85),Z2022,Z3328⟩,⟨Z475,Z1317,(R (R Z2299 u46 46) u173 173),(R Z3903 u32 32)⟩,⟨(R (R Z668 u69 69) u79 79),(R u128 Z1636 128),Z2639,Z4029⟩,⟨Z925,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z2923 57),Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z988 u81 81) u91 91),(R (R u37 (R Z1888 u5 5) 37) u53 53),(R u121 Z2944 121)⟩,⟨Z187,(R u85 Z1159 85),Z2058,Z3525⟩,⟨(R u27 (R u15 Z518 15) 27),(R (R Z1445 u91 91) u124 124),Z2409,Z3931⟩,⟨(R u15 Z737 15),Z1712,(R u101 (R u85 Z2736 85) 101),(R Z4070 u32 32)⟩⟩,⟨⟨Z88,Z1033,(R u101 Z1932 101),Z3167⟩,⟨Z369,Z1213,Z2170,Z3651⟩,⟨Z576,Z1510,(R u128 Z2481 128),Z3954⟩,⟨Z816,(R Z1763 u106 106),Z2796,Z4090⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1073 85),(R u101 Z1985 101),(R u128 (R u127 Z3299 127) 128)⟩,⟨Z455,(R u57 (R u27 Z1248 27) 57),Z2219,Z3821⟩,⟨Z609,Z1542,Z2588,Z4009⟩,⟨Z897,Z1800,Z2859,(R Z4115 u106 106)⟩⟩,⟨⟨Z164,(R u85 Z1110 85),Z2028,Z3412⟩,⟨Z479,Z1336,(R u101 Z2322 101),Z3908⟩,⟨(R (R Z693 u46 46) u142 142),(R u128 Z1645 128),Z2645,Z4036⟩,⟨(R Z930 u81 81),Z1846,(R u57 Z2927 57),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4150,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u27 Z944 27),Z1858,(R u121 Z2932 121)⟩,⟨Z176,(R u21 Z1131 21),Z2042,Z3493⟩,⟨Z491,(R u27 Z1355 27),Z2375,Z3914⟩,⟨Z708,(R u128 Z1651 128),Z2679,Z4041⟩⟩,⟨⟨(R u1 Z45 1),Z1001,(R u101 Z1894 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨Z291,(R u85 Z1170 85),(R u57 Z2074 57),Z3602⟩,⟨(R u27 (R u15 Z524 15) 27),(R u21 Z1458 21),(R u127 Z2420 127),Z3938⟩,⟨(R u15 Z778 15),Z1728,Z2764,(R Z4077 u32 32)⟩⟩,⟨⟨(R u1 Z103 1),Z1040,(R u101 Z1937 101),(R u128 Z3199 128)⟩,⟨Z402,Z1222,Z2198,Z3670⟩,⟨Z592,(R Z1521 u32 32),(R Z2537 u81 81),Z3983⟩,⟨Z821,Z1773,Z2806,Z4099⟩⟩,⟨⟨Z150,(R u21 Z1080 21),(R u101 Z2000 101),Z3317⟩,⟨Z465,(R (R Z1282 u81 81) u91 91),Z2256,Z3866⟩,⟨Z615,Z1551,Z2593,Z4021⟩,⟨Z904,Z1811,(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4122 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4163,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z956 27),Z1866,(R u121 Z2937 121)⟩,⟨Z180,(R u21 Z1142 21),Z2048,Z3500⟩,⟨Z502,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2383,Z3922⟩,⟨Z720,(R u37 (R u1 Z1672 1) 37),Z2686,Z4046⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1901 101),(R u57 Z3111 57)⟩,⟨Z300,Z1188,(R u121 Z2106 121),Z3632⟩,⟨(R u27 (R u15 Z531 15) 27),(R u85 Z1481 85),Z2444,(R Z3946 u32 32)⟩,⟨(R u15 Z786 15),Z1734,Z2768,Z4083⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1050 21),Z1957,(R u128 (R u127 Z3247 127) 128)⟩,⟨Z406,Z1228,Z2205,Z3694⟩,⟨Z597,Z1529,Z2560,Z3993⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,(R (R Z2832 u53 53) u63 63),Z4105⟩⟩,⟨⟨Z156,(R Z1102 u150 150),Z2019,Z3322⟩,⟨Z472,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2272 u106 106) u124 124),Z3898⟩,⟨Z651,(R u127 Z1583 127),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4025⟩,⟨Z922,Z1822,Z2895,Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z972,Z1870,(R u121 Z2941 121)⟩,⟨Z184,(R u85 Z1156 85),Z2054,Z3521⟩,⟨(R u27 Z515 27),Z1434,(R u15 Z2391 15),Z3928⟩,⟨(R u15 Z730 15),(R u101 (R u65 Z1698 65) 101),(R Z2695 u124 124),(R Z4067 u32 32)⟩⟩,⟨⟨(R u65 Z70 65),Z1027,(R u37 Z1908 37),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R (R Z350 u69 69) u79 79),Z1201,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3641⟩,⟨(R (R Z559 u79 79) u91 91),Z1500,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3951⟩,⟨Z795,Z1754,(R Z2777 u53 53),Z4087⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1064 85),(R u37 Z1969 37),(R u128 (R u127 Z3293 127) 128)⟩,⟨(R u65 Z440 65),Z1235,Z2214,Z3816⟩,⟨Z604,Z1538,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4001⟩,⟨Z883,Z1796,(R u127 Z2850 127),Z4110⟩⟩,⟨⟨Z160,(R u85 Z1107 85),Z2023,Z3351⟩,⟨Z476,Z1322,(R u101 Z2310 101),Z3905⟩,⟨(R (R Z670 u69 69) u79 79),(R u128 Z1639 128),Z2641,Z4030⟩,⟨Z926,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z2924 57),Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z989,(R u101 Z1889 101),(R u121 Z2945 121)⟩,⟨Z247,(R u85 Z1166 85),Z2061,Z3545⟩,⟨(R u15 Z519 15),Z1447,(R u127 Z2411 127),Z3932⟩,⟨(R u15 Z743 15),Z1723,(R u101 (R u85 Z2742 85) 101),(R Z4071 u32 32)⟩⟩,⟨⟨(R u1 Z90 1),Z1036,(R u101 Z1933 101),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z370,Z1214,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3661⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1517,Z2483,Z3956⟩,⟨Z817,Z1765,Z2797,Z4092⟩⟩,⟨⟨Z139,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1987 101),(R u128 (R u127 Z3300 127) 128)⟩,⟨Z459,(R u57 (R u27 Z1251 27) 57),Z2220,Z3823⟩,⟨Z611,Z1543,Z2589,Z4013⟩,⟨Z898,Z1801,Z2862,(R Z4116 u106 106)⟩⟩,⟨⟨Z172,(R u85 Z1111 85),Z2029,Z3420⟩,⟨Z480,Z1337,Z2325,Z3909⟩,⟨(R (R Z695 u46 46) u142 142),Z1646,Z2646,Z4037⟩,⟨(R Z932 u81 81),Z1847,(R u57 Z2928 57),Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4152,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u27 Z945 27),Z1859,(R u121 Z2933 121)⟩,⟨Z177,(R u21 Z1133 21),Z2043,Z3495⟩,⟨Z496,(R u27 Z1358 27),(R Z2376 u106 106),Z3916⟩,⟨Z714,(R u128 Z1652 128),Z2680,Z4042⟩⟩,⟨⟨(R Z61 u130 130),(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1895 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨(R Z296 u69 69),(R u85 Z1171 85),(R u57 Z2076 57),Z3603⟩,⟨(R u27 Z528 27),(R u21 Z1461 21),(R u127 Z2425 127),Z3941⟩,⟨(R u15 Z781 15),Z1729,Z2765,Z4080⟩⟩,⟨⟨(R u1 Z104 1),Z1041,(R u101 Z1938 101),Z3209⟩,⟨Z403,Z1225,Z2201,Z3689⟩,⟨Z594,(R Z1523 u32 32),Z2541,(R Z3987 u32 32)⟩,⟨Z822,Z1774,Z2812,Z4100⟩⟩,⟨⟨Z151,(R u21 Z1081 21),Z2011,Z3318⟩,⟨Z466,Z1288,Z2258,Z3868⟩,⟨Z616,Z1553,Z2594,Z4022⟩,⟨Z906,Z1814,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4124⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z959,Z1867,(R u121 Z2938 121)⟩,⟨Z181,(R u21 Z1143 21),Z2049,Z3505⟩,⟨(R Z510 u106 106),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u15 Z2386 15),Z3923⟩,⟨Z723,(R u37 (R u1 Z1677 1) 37),Z2689,Z4048⟩⟩,⟨⟨(R u65 Z66 65),Z1016,(R u101 (R Z1904 u69 69) 101),(R u57 Z3112 57)⟩,⟨Z332,Z1189,(R u121 Z2109 121),Z3633⟩,⟨(R u27 Z532 27),(R u85 Z1482 85),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3948⟩,⟨Z788,Z1735,Z2770,Z4084⟩⟩,⟨⟨(R u65 Z118 65),(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u37 Z1959 37),(R u127 Z3257 127)⟩,⟨(R u1 Z408 1),Z1230,Z2206,Z3756⟩,⟨Z600,Z1532,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3995 u106 106)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1787,(R u127 Z2837 127),Z4106⟩⟩,⟨⟨Z157,(R u85 Z1103 85),Z2020,Z3325⟩,⟨Z473,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2275 u106 106) u124 124),Z3900⟩,⟨Z654,(R u127 Z1588 127),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4026⟩,⟨Z923,Z1831,(R u128 Z2903 128),Z4129⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z981,(R u37 Z1873 37),(R u121 Z2942 121)⟩,⟨Z185,(R u85 Z1157 85),Z2055,Z3522⟩,⟨Z516,Z1437,(R u15 Z2395 15),(R Z3929 u106 106)⟩,⟨(R u15 Z731 15),(R u101 (R u65 Z1703 65) 101),(R Z2698 u124 124),(R (R Z4068 u32 32) u106 106)⟩⟩,⟨⟨(R u65 Z71 65),Z1028,(R u37 Z1911 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1203 u32 32),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3644⟩,⟨Z565,Z1506,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3952⟩,⟨Z814,Z1757,(R Z2778 u53 53),Z4088⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1066 85),(R u37 Z1970 37),(R u128 (R u127 Z3294 127) 128)⟩,⟨(R u65 Z443 65),(R u57 (R u27 Z1239 27) 57),Z2217,Z3817⟩,⟨Z605,Z1539,Z2580,Z4003⟩,⟨Z894,Z1797,(R u127 Z2852 127),Z4112⟩⟩,⟨⟨Z161,(R u85 Z1108 85),Z2025,Z3352⟩,⟨Z477,Z1331,(R u101 Z2311 101),Z3906⟩,⟨Z671,(R u128 Z1641 128),Z2642,Z4032⟩,⟨Z927,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z2925 57),Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z990,(R u101 Z1890 101),(R u121 Z2977 121)⟩,⟨Z284,(R u85 Z1167 85),Z2064,Z3546⟩,⟨(R u27 Z520 27),(R u21 Z1449 21),Z2413,Z3933⟩,⟨(R u15 Z744 15),Z1724,(R u101 (R u85 Z2745 85) 101),(R Z4072 u32 32)⟩⟩,⟨⟨(R u1 Z91 1),Z1037,(R u101 Z1934 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z377 u136 136),Z1216,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3663⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1518,Z2488,Z3957⟩,⟨Z818,Z1770,Z2801,Z4094⟩⟩,⟨⟨Z141,Z1076,(R u101 Z1988 101),(R u128 Z3305 128)⟩,⟨Z460,(R u121 Z1268 121),Z2221,Z3824⟩,⟨Z612,Z1544,Z2590,Z4017⟩,⟨Z899,Z1808,Z2863,(R Z4117 u106 106)⟩⟩,⟨⟨Z173,(R u85 Z1112 85),Z2030,Z3488⟩,⟨Z481,Z1338,Z2359,Z3910⟩,⟨Z700,(R u128 Z1647 128),Z2674,Z4038⟩,⟨(R Z934 u81 81),Z1848,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4144⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
