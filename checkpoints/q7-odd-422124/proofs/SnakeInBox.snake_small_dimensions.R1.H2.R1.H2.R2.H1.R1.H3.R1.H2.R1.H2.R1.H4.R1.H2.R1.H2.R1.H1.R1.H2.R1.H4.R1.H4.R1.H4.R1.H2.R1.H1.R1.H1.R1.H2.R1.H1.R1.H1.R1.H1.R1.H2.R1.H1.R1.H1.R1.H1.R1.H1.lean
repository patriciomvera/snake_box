import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1969571 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109961363914776) (lf 57349) (lf 57349)) (lf 99517145063557) (lf 112713432342661) (lf 128108474212521)) (node (node (lf 110512261243017) (lf 12080283700) (lf 110512261243017) (lf 110512261243017)) (lf 3288703013) (lf 1925327) (lf 2023603)) (node (node (lf 702645114753925252) (lf 125358687682646) (lf 702645114753925252) (lf 702645114753925252)) (lf 33538661834773) (lf 972895731106496662) (lf 3326223)) (node (lf 52231030431759) (lf 139101174472885) (lf 123709890961617) (lf 3293521))) (node (node (node (lf 4630683653) (lf 109961632350236) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 127007486189767) (lf 13429788191944845393964)) (node (node (lf 113810124972175) (lf 15435874358) (lf 113810124972175) (lf 113810124972175)) (lf 1433647) (lf 15906480325) (lf 8389615675)) (node (node (lf 2147688456) (lf 138553901154406) (lf 2147688456) (lf 2147688456)) (lf 34088551858214) (lf 8255168603) (lf 3326245)) (node (lf 53328528793625) (lf 35738356146207) (lf 55531981545509) (lf 3228003))) (node (node (node (lf 11208302727) (lf 10603888670) (lf 11208302727) (lf 11208302727)) (lf 26940786647049) (lf 468418346611163204) (lf 1958095)) (node (node (lf 3422724115) (lf 13423370312) (lf 3422724115) (lf 3422724115)) (lf 8781505959783715618958) (lf 1071971074416623758) (lf 139104664527069)) (node (lf 10404369013426501156891) (lf 8254906427) (lf 51132995575837) (lf 3162419)) (node (lf 123705863954585) (lf 292768064666468384) (lf 57731273252903) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 11274838056) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034123400) (lf 8560262142083443753096) (lf 1071986469257216176)) (node (node (lf 29139004497941) (lf 13422461000) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766673) (lf 14027399313) (lf 211114554818624)) (node (lf 33537051025429) (lf 68723839311925) (lf 53332690034775) (lf 3293509)) (node (lf 319523) (lf 811075) (lf 57731273498665) (lf 109960827043856)))) (node (node (node (node (lf 9518817198302440767492) (lf 125354526933016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229502117) (lf 1026932878448541828) (lf 893035)) (node (node (lf 9887797121271134789636) (lf 126455917625396) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3020201997) (lf 1679437) (lf 1859795)) (node (node (lf 118207768879251) (lf 138552827412566) (lf 118207768879251) (lf 118207768879251)) (lf 32988906012692) (lf 1108003719927611542) (lf 3277077)) (node (lf 88521357615255) (lf 103915996946589) (lf 1013430876934635680) (lf 3277149))) (node (node (node (lf 11074084997) (lf 125354795368476) (lf 11074084997) (lf 11074084997)) (lf 96218610196615) (lf 127007083520135) (lf 16980484301)) (node (node (lf 927837191354310790) (lf 12885450816) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228243495) (lf 1695823) (lf 16980599003)) (node (lf 101715631349911) (lf 106115288703145) (lf 14698569883) (lf 3309863)) (node (lf 53328528777241) (lf 106115691405471) (lf 486445941139456036) (lf 3195245))) (node (node (node (lf 11208417415) (lf 126454441230366) (lf 11208417415) (lf 11208417415)) (lf 468400752277356552) (lf 468418346611146760) (lf 16040911023)) (node (node (lf 10403111059) (lf 14362894422) (lf 10403111059) (lf 10403111059)) (lf 35737416622097) (lf 12396644407632502292496) (lf 1139548161054572732)) (node (lf 120407194837147) (lf 12819325107) (lf 139103322218715) (lf 3244349)) (node (lf 106113677893785) (lf 106115691389089) (lf 495453140528414758) (lf 3342715))) (node (node (node (lf 84122371432583) (lf 117659019165736) (lf 84122371432583) (lf 84122371432583)) (lf 876589) (lf 876621) (lf 1007715)) (node (node (lf 46732801155093) (lf 126457259802696) (lf 46732801155093) (lf 46732801155093)) (lf 12953460881) (lf 14430134419) (lf 3227907)) (node (lf 3394471143134332141580) (lf 68723570810909) (lf 53332689936415) (lf 3227975)) (node (lf 29140078370853) (lf 1859779) (lf 7047258185) (lf 125353990062096)))) (node (node (node (node (lf 1204359) (lf 138548666662936) (lf 1204359) (lf 1204359)) (lf 1026919682362613892) (lf 56630687899719) (lf 1941739)) (node (node (lf 918820095555379332) (lf 12885426230) (lf 918820095555379332) (lf 918820095555379332)) (lf 12685025453) (lf 6241755205) (lf 16980549861)) (node (node (lf 118208171532435) (lf 15772418144) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 123709622395033) (lf 3211553)) (node (lf 105014031999119) (lf 7084401006900703232156) (lf 1013430876934635680) (lf 3211615))) (node (node (node (lf 11074183301) (lf 138548935098396) (lf 11074183301) (lf 11074183301)) (lf 95668787273862) (lf 127008023044231) (lf 139104127590573)) (node (node (lf 2951695242168969052172) (lf 117660629778496) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 11879702695) (lf 6375989319) (lf 2072701)) (node (lf 119307817394313) (lf 101716906541208) (lf 53332555817045) (lf 3244331)) (node (lf 53330676293657) (lf 12953575583) (lf 130307497435301) (lf 3162479))) (node (node (node (lf 1122313) (lf 442403) (lf 1122313) (lf 1122313)) (lf 101716168319113) (lf 114912455598217) (lf 16040960177)) (node (node (lf 1220629) (lf 15302418532) (lf 1220629) (lf 1220629)) (lf 35737416572945) (lf 123709085573265) (lf 137455464202430)) (node (lf 120409073901723) (lf 9224227824150620029082) (lf 123709890863261) (lf 3211583)) (node (lf 123708011454621) (lf 869299194305118384) (lf 9076870068535266394310) (lf 85771570872336))) (node (node (node (lf 110512261111943) (lf 11275165736) (lf 110512261111943) (lf 110512261111943)) (lf 1433773) (lf 876635) (lf 2023669)) (node (node (lf 83417800140907063963435012) (lf 14362001492) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959857203) (lf 6174711828) (lf 3326211)) (node (lf 6936696433977169445004) (lf 106115557187765) (lf 12913148743045081579550) (lf 3195211)) (node (lf 55528088969221) (lf 55531042054213) (lf 15638257893) (lf 85772107743256)))) (node (node (node (node (lf 1409359877) (lf 10469425180) (lf 1409359877) (lf 1409359877)) (lf 56628003282983) (lf 56630687883271) (lf 1941613)) (node (node (lf 9961593105863934074886) (lf 688182) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906218149) (lf 14027432133) (lf 2023639)) (node (node (lf 1253401) (lf 15772450916) (lf 1253401) (lf 1253401)) (lf 9002839869819446395028) (lf 123159866572952) (lf 3195173)) (node (lf 35736342749213) (lf 1564735) (lf 15504023779) (lf 3318163))) (node (node (node (lf 4764803079) (lf 105563719991326) (lf 4764803079) (lf 4764803079)) (lf 26940786663461) (lf 8486466157489704943750) (lf 1648378493627121710)) (node (node (lf 7674638256168252850312) (lf 12885778496) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452263) (lf 14027448519) (lf 8389369917)) (node (lf 7969822186296669536392) (lf 4094124083) (lf 68725987057749) (lf 3211569)) (node (lf 88521357631641) (lf 1581121) (lf 9003056068993060733092) (lf 3285391))) (node (node (node (lf 13745036271621) (lf 16912449571) (lf 13745036271621) (lf 13745036271621)) (lf 6789194545579406164104) (lf 7969930299079227113608) (lf 15906709713)) (node (node (lf 29139004465171) (lf 1925187) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783057) (lf 123709085556881) (lf 137455464202430)) (node (lf 981886983952629915) (lf 68723570860085) (lf 1008927827197264028) (lf 3350935)) (node (lf 123708011454609) (lf 869298094524989600) (lf 9076870067985174806694) (lf 9664118800))) (node (node (node (lf 110511187370117) (lf 105565196386356) (lf 110511187370117) (lf 110511187370117)) (lf 1925295) (lf 1794253) (lf 2007219)) (node (node (lf 99516339626131) (lf 876628) (lf 99516339626131) (lf 99516339626131)) (lf 92484965266054652776169490) (lf 6308945990) (lf 3326217)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 6510338081) (lf 3342667)) (node (lf 88255274378863047984037892) (lf 55531042021381) (lf 15638257833) (lf 10200989720))))) (node (node (node (node (node (lf 155653) (lf 10201235480) (lf 155653) (lf 155653)) (lf 125906229469349) (lf 125907571875973) (lf 15638012073)) (node (node (lf 7379382255801213173892) (lf 117659824472116) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094042157) (lf 1794243) (lf 2056419)) (node (node (lf 810731505810817156) (lf 126458199326806) (lf 810731505810817156) (lf 810731505810817156)) (lf 29140480991253) (lf 1108004270019068054) (lf 3178773)) (node (lf 279240771163602958) (lf 106115557073053) (lf 123709890961569) (lf 3342673))) (node (node (node (lf 4630814725) (lf 10469670940) (lf 4630814725) (lf 4630814725)) (lf 56628540137479) (lf 113812943986823) (lf 16980484325)) (node (node (lf 113810124955783) (lf 876598) (lf 113810124955783) (lf 113810124955783)) (lf 3288719399) (lf 13758931085) (lf 8255135803)) (node (node (lf 17593863929864) (lf 16912449643) (lf 17593863929864) (lf 17593863929864)) (lf 4161200178) (lf 14832853203) (lf 3211559)) (node (lf 53328528793617) (lf 34638576148511) (lf 57731139018789) (lf 3309923))) (node (node (node (lf 13355786375) (lf 117658348077086) (lf 13355786375) (lf 13355786375)) (lf 468400752277372964) (lf 360328107062231048) (lf 1958063)) (node (node (lf 27489535688723) (lf 688195) (lf 27489535688723) (lf 27489535688723)) (lf 1450033) (lf 1712209) (lf 139104127525053)) (node (lf 10404369013426366930962) (lf 12819341499) (lf 68725718556701) (lf 3277107)) (node (lf 106113677910161) (lf 106115691421881) (lf 56631493189671) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 13087604776) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034107016) (lf 647245) (lf 130857723101360)) (node (node (lf 46731190542357) (lf 117661166649416) (lf 46731190542357) (lf 46731190542357)) (lf 12953460909) (lf 15101206673) (lf 3162371)) (node (lf 51131384569883) (lf 35738221912093) (lf 53332690034719) (lf 3342661)) (node (lf 417827) (lf 1614019) (lf 7047274569) (lf 9664364560)))) (node (node (node (node (lf 1106053) (lf 126454038577176) (lf 1106053) (lf 1106053)) (lf 125906229436549) (lf 1630279) (lf 909419)) (node (node (lf 86321394720901) (lf 12080472116) (lf 86321394720901) (lf 86321394720901)) (lf 7315234853) (lf 5436448837) (lf 1859763)) (node (node (lf 87421443301511) (lf 125359358771296) (lf 87421443301511) (lf 87421443301511)) (lf 29140413874196) (lf 123709622509769) (lf 3277083)) (node (lf 88521357615247) (lf 139100905971885) (lf 123709823844512) (lf 3293533))) (node (node (node (lf 13221568645) (lf 126454307012636) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 127008023109831) (lf 16980484269)) (node (node (lf 26940249612297) (lf 13087801408) (lf 26940249612297) (lf 26940249612297)) (lf 7449468967) (lf 5436465223) (lf 16980598971)) (node (lf 119307817394327) (lf 106115288703129) (lf 16846119067) (lf 3326247)) (node (lf 53328528777233) (lf 12953575611) (lf 468429893160960036) (lf 3244397))) (node (node (node (lf 13355901063) (lf 10604077086) (lf 13355901063) (lf 13355901063)) (lf 97318121824421) (lf 114912455614661) (lf 16040714415)) (node (node (lf 12013756563) (lf 15033172035) (lf 12013756563) (lf 12013756563)) (lf 35737416605737) (lf 123709085573321) (lf 1139548160517701820)) (node (lf 120407060603027) (lf 12819325083) (lf 123709890977949) (lf 3277117)) (node (lf 123705863938201) (lf 106115691323553) (lf 468430992672604198) (lf 3211649))) (node (node (node (lf 110510650499207) (lf 123156577386536) (lf 110510650499207) (lf 110510650499207)) (lf 876591) (lf 647235) (lf 1007667)) (node (node (lf 46731190509573) (lf 13422649416) (lf 46731190509573) (lf 46731190509573)) (lf 7084346957107568115856) (lf 14698569875) (lf 3252619)) (node (lf 88521223397525) (lf 68723570745373) (lf 52232909938719) (lf 3260743)) (node (lf 55528357437477) (lf 1613893) (lf 7047258153) (lf 9664552976)))) (node (node (node (node (lf 1597575) (lf 86871887822876) (lf 1597575) (lf 1597575)) (lf 1368103) (lf 47833655336967) (lf 1958123)) (node (node (lf 918828891648401540) (lf 548918) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906250925) (lf 7315497029) (lf 16980549813)) (node (node (lf 118208171532423) (lf 138553498501216) (lf 118208171532423) (lf 118208171532423)) (lf 6936804533563976614036) (lf 123159866687688) (lf 3244321)) (node (lf 720663361889681550) (lf 9298023808194401697964) (lf 1859683) (lf 3244383))) (node (node (node (lf 13221666949) (lf 92369580261406) (lf 13221666949) (lf 13221666949)) (lf 126455515512999) (lf 7896134315035445444742) (lf 139104127393965)) (node (node (lf 97316511015049) (lf 123158187999296) (lf 97316511015049) (lf 97316511015049)) (lf 12819243183) (lf 7449731143) (lf 8389615709)) (node (lf 6789122479188201341064) (lf 105565532782744) (lf 68725718605909) (lf 3260715)) (node (lf 87046201075363972919820312) (lf 12819325087) (lf 9003074085041039229124) (lf 3211631))) (node (node (node (lf 22541666164743) (lf 12885426211) (lf 22541666164743) (lf 22541666164743)) (lf 128105521160357) (lf 128106595131529) (lf 16040927441)) (node (node (lf 15944596496403) (lf 15435874371) (lf 15944596496403) (lf 15944596496403)) (lf 11215908654132681342992) (lf 123709085556937) (lf 16779231422)) (node (lf 120409073868947) (lf 1548349) (lf 139103322218653) (lf 3244351)) (node (lf 106113677861009) (lf 869299194305118368) (lf 9076870068535266394278) (lf 86871082516496))) (node (node (node (lf 84122371432581) (lf 15771959336) (lf 84122371432581) (lf 84122371432581)) (lf 1532077) (lf 12175328519692063703106) (lf 2056437)) (node (node (lf 83418980840616371454885892) (lf 15033172052) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3557187603) (lf 5704810516) (lf 3350935)) (node (lf 8117414157133615939732) (lf 106115557187741) (lf 1843297) (lf 3244363)) (node (lf 55528894341157) (lf 46734143692805) (lf 128108608659657) (lf 86871619387416)))) (node (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (lf 30239321546759) (lf 98530627489893313900199942) (lf 68726792429645)) (node (node (lf 9961593105864873598982) (lf 14362001462) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 15906349229) (lf 14832771277) (lf 16577781975)) (node (node (lf 18143619751945) (lf 138553766936676) (lf 18143619751945) (lf 18143619751945)) (lf 9002857884217955877012) (lf 1794139) (lf 3227941)) (node (lf 53328528793629) (lf 35738356244535) (lf 1053968771944571074) (lf 3342687))) (node (node (node (lf 4764852231) (lf 10603749406) (lf 4764852231) (lf 4764852231)) (lf 22542605918217) (lf 1646665) (lf 1958119)) (node (node (lf 7674638256168252833928) (lf 15772155968) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226767) (lf 16040730831) (lf 68726792364093)) (node (lf 7969822190145161576584) (lf 8254890043) (lf 53332555767837) (lf 3244337)) (node (lf 106113677910173) (lf 35738356162593) (lf 9003074083391570215076) (lf 3309935))) (node (node (node (lf 22541666164741) (lf 98967321215016) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123428) (lf 8560226109437932765320) (lf 15906513073)) (node (node (lf 46731190509587) (lf 1597547) (lf 46731190509587) (lf 46731190509587)) (lf 12953460911) (lf 14027432081) (lf 1024097)) (node (lf 981886983818403986) (lf 68723570860061) (lf 1135030266232520860) (lf 3178821)) (node (lf 7084274890716363292816) (lf 1597507) (lf 1908841) (lf 105562780467216))) (node (node (node (lf 110512261111941) (lf 12080144436) (lf 110512261111941) (lf 110512261111941)) (lf 1925307) (lf 1925325) (lf 2056439)) (node (node (lf 99516339658901) (lf 1925204) (lf 99516339658901) (lf 99516339658901)) (lf 12550840499) (lf 770135) (lf 3178765)) (node (lf 1302559) (lf 139100906021021) (lf 53332555735073) (lf 3178833)) (node (lf 88255274414894044026257412) (lf 97926090784102505085681668) (lf 128108608430249) (lf 105563317338136))))) (node (node (node (node (node (lf 548869) (lf 117657945423896) (lf 548869) (lf 548869)) (lf 125905424130181) (lf 125907840311429) (lf 1049465172316979368)) (node (node (lf 7379454313395251101828) (lf 123157382692916) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315267629) (lf 1925339) (lf 2056403)) (node (node (lf 810733704834072708) (lf 14362173526) (lf 810733704834072708) (lf 810733704834072708)) (lf 33538661720085) (lf 9076770979996205891734) (lf 3195157)) (node (lf 423355959239458830) (lf 139101174472877) (lf 123709890896033) (lf 3178845))) (node (node (node (lf 9463472261) (lf 117658213859356) (lf 9463472261) (lf 9463472261)) (lf 88859811084653856798556166) (lf 127008023060679) (lf 15906676941)) (node (node (lf 783713206245908614) (lf 1925174) (lf 783713206245908614) (lf 783713206245908614)) (lf 4228259887) (lf 15906611405) (lf 13946297033705294348346)) (node (node (lf 88520954929301) (lf 16913358972) (lf 88520954929301) (lf 88520954929301)) (lf 3691397158) (lf 16846135515) (lf 3227943)) (node (lf 18143888220177) (lf 34638307647519) (lf 59930162274341) (lf 3342691))) (node (node (node (lf 11208351879) (lf 123155906297886) (lf 11208351879) (lf 11208351879)) (lf 468396903785332744) (lf 468414498119122952) (lf 16040714415)) (node (node (lf 10134659219) (lf 1597524) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 53331750363153) (lf 1139548161054703836)) (node (lf 87421711769747) (lf 12685107355) (lf 105181121531399715726917660) (lf 3309875)) (node (lf 123705863954577) (lf 106115691421857) (lf 61029808136231) (lf 3277179))) (node (node (node (lf 79791760533807327459983364) (lf 109962437656616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 385069) (lf 630851) (lf 130857454665904)) (node (node (lf 29138736029701) (lf 123158724870216) (lf 29138736029701) (lf 29138736029701)) (lf 12953460905) (lf 8265082710607389065360) (lf 3187075)) (node (lf 33537319477269) (lf 33538661785629) (lf 53332690001999) (lf 3162439)) (node (lf 811043) (lf 1630403) (lf 7047274537) (lf 117657408552976)))) (node (node (node (node (lf 1204357) (lf 10201423896) (lf 1204357) (lf 1204357)) (lf 810742502202318980) (lf 47834058006599) (lf 876643)) (node (node (lf 95118293082253) (lf 15772057652) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 6241787981) (lf 1728691)) (node (node (lf 118208171548823) (lf 126458870415456) (lf 118208171548823) (lf 118208171548823)) (lf 32988905898004) (lf 123709622509721) (lf 3326235)) (node (lf 105014166282395) (lf 139100905971869) (lf 123709823778976) (lf 3342685))) (node (node (node (lf 11074117765) (lf 10469859356) (lf 11074117765) (lf 11074117765)) (lf 127004935774343) (lf 118211393151111) (lf 15906480301)) (node (node (lf 44533509529617) (lf 109964048269376) (lf 44533509529617) (lf 44533509529617)) (lf 4228243471) (lf 6376005711) (lf 2056411)) (node (lf 88520954912905) (lf 101716973658265) (lf 1126020867820241050) (lf 3162411)) (node (lf 35736342700049) (lf 106115691307167) (lf 486444291670442020) (lf 3309933))) (node (node (node (lf 13356032135) (lf 15771877406) (lf 13356032135) (lf 13356032135)) (lf 101716168335525) (lf 119311039013063) (lf 16040960233)) (node (node (lf 14161240211) (lf 15033983072) (lf 14161240211) (lf 14161240211)) (lf 26941055115281) (lf 14027448521) (lf 1139544861982818492)) (node (lf 120409073885339) (lf 12550824091) (lf 139103053766813) (lf 3309885)) (node (lf 106113677893777) (lf 106115557105825) (lf 495453140528185382) (lf 3342721))) (node (node (node (lf 92919001325703) (lf 125355600674856) (lf 92919001325703) (lf 92919001325703)) (lf 876603) (lf 745551) (lf 811059)) (node (node (lf 46732801187861) (lf 15772221512) (lf 46732801187861) (lf 46732801187861)) (lf 1466419) (lf 51132995510293) (lf 3260675)) (node (lf 103914654638235) (lf 95507501207548606221221916) (lf 52232641437727) (lf 3342663)) (node (lf 29139809902597) (lf 46734412161093) (lf 57731139051561) (lf 15771762704)))) (node (node (node (node (lf 1597587) (lf 92369446043676) (lf 1597587) (lf 1597587)) (lf 30239724216359) (lf 56629748359175) (lf 1925347)) (node (node (lf 1171471) (lf 1597494) (lf 1171471) (lf 1171471)) (lf 12684992677) (lf 5167947789) (lf 16443547829)) (node (node (lf 711652314142883974) (lf 126459138850916) (lf 711652314142883974) (lf 711652314142883974)) (lf 9002857885867424759972) (lf 123159866687640) (lf 3326241)) (node (lf 1318945) (lf 9298023808194401632412) (lf 6913040483) (lf 3277151))) (node (node (node (lf 13221798021) (lf 98966650126366) (lf 13221798021) (lf 13221798021)) (lf 126455515504774) (lf 8486430125394151096454) (lf 9298226494919463764140)) (node (node (lf 7674638247921714299016) (lf 125357211287616) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040468655) (lf 7449862223) (lf 68727731888189)) (node (lf 7969714099905612644488) (lf 1531963) (lf 51133398294557) (lf 3309867)) (node (lf 87046201075363972919820304) (lf 12819226783) (lf 9003074085041039229092) (lf 3244399))) (node (node (node (lf 40133852209159) (lf 548899) (lf 40133852209159) (lf 40133852209159)) (lf 101716705222793) (lf 119311039013001) (lf 16040927409)) (node (node (lf 29138736029715) (lf 15436636262) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783081) (lf 14027432137) (lf 16779165886)) (node (lf 837756402579759250) (lf 35738222026805) (lf 139103053652125) (lf 3277119)) (node (lf 123705863905425) (lf 869299194305052832) (lf 9076843046387410583718) (lf 92368640737296))) (node (node (node (lf 110510650499205) (lf 138549740404776) (lf 110510650499205) (lf 110510650499205)) (lf 1925293) (lf 1695949) (lf 2007267)) (node (node (lf 86321931657363) (lf 15301640276) (lf 86321931657363) (lf 86321931657363)) (lf 3959873587) (lf 50583239688212) (lf 3178761)) (node (lf 8117414157133615939724) (lf 139101174472891) (lf 6510338141) (lf 3260747)) (node (lf 55528894275589) (lf 55531042086981) (lf 128108608659625) (lf 92369177608216)))) (node (node (node (node (lf 4630585349) (lf 10469531676) (lf 4630585349) (lf 4630585349)) (lf 56628540153895) (lf 98531217785703672605851654) (lf 68726792429613)) (node (node (lf 87420906365063) (lf 15033172022) (lf 87420906365063) (lf 87420906365063)) (lf 15906218125) (lf 15906513101) (lf 2056315)) (node (node (lf 2147688468) (lf 15435915366) (lf 2147688468) (lf 2147688468)) (lf 9002857885867424645268) (lf 6376104027) (lf 3260709)) (node (lf 18144022437905) (lf 35738356211759) (lf 1876069) (lf 3162467))) (node (node (node (lf 4765048839) (lf 13087522846) (lf 4765048839) (lf 4765048839)) (lf 57727112241189) (lf 44535120453701) (lf 16040911055)) (node (node (lf 1204243) (lf 138551351017536) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 16040714439) (lf 563017030879117372)) (node (lf 7969822190145161560200) (lf 4228341811) (lf 68725987057693) (lf 3260721)) (node (lf 123705863954589) (lf 4362592289) (lf 9003074085041038983332) (lf 3342703))) (node (node (node (lf 22541666230281) (lf 11274731560) (lf 22541666230281) (lf 22541666230281)) (lf 8560081976655523119240) (lf 8560262138234951729288) (lf 130857723298000)) (node (node (lf 46732801122323) (lf 16912449603) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766697) (lf 15101206729) (lf 1024065)) (node (lf 981886983952621714) (lf 35738221977645) (lf 1135028616763637916) (lf 3227973)) (node (lf 8264866511433774596240) (lf 565315) (lf 7047274597) (lf 9664225296))) (node (node (node (lf 110511187435657) (lf 13087703092) (lf 110511187435657) (lf 110511187435657)) (lf 128655344124076) (lf 1695939) (lf 2023651)) (node (node (lf 99516071190661) (lf 16912449620) (lf 99516071190661) (lf 99516071190661)) (lf 12148170899) (lf 712774) (lf 3244301)) (node (lf 52231030448159) (lf 106115557138605) (lf 6510321697) (lf 3211601)) (node (lf 99517413531813) (lf 97926681079912863791333380) (lf 15638241481) (lf 10201096216))))) (node (node (node (node (node (lf 155655) (lf 123155503644696) (lf 155655) (lf 155655)) (lf 99517413499013) (lf 918844288368394372) (lf 1925227)) (node (node (lf 7379454317793297612932) (lf 125356405981236) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4094009381) (lf 1053962173398220994) (lf 2056371)) (node (node (lf 87421443301523) (lf 15772336214) (lf 87421443301523) (lf 87421443301523)) (lf 32988906012708) (lf 1108004270018969750) (lf 3227925)) (node (lf 423372451981025294) (lf 139101174472861) (lf 123709823844560) (lf 3244381))) (node (node (node (lf 10000343173) (lf 123155772080156) (lf 10000343173) (lf 10000343173)) (lf 88859811120685952352403462) (lf 118210990497927) (lf 15906676909)) (node (node (lf 927837191354318991) (lf 16912449590) (lf 927837191354318991) (lf 927837191354318991)) (lf 7449485359) (lf 14832738445) (lf 2072827)) (node (lf 88520954929289) (lf 4161200166) (lf 14832853147) (lf 3260711)) (node (lf 35736342732825) (lf 11732417495893935505438) (lf 486445941139456068) (lf 3178861))) (node (node (node (lf 13355835527) (lf 125354929586206) (lf 13355835527) (lf 13355835527)) (lf 468400752277372936) (lf 468418346611163144) (lf 16040911055)) (node (node (lf 10403094675) (lf 14362001475) (lf 10403094675) (lf 10403094675)) (lf 26941189333009) (lf 12396644407632502292552) (lf 1139548161054703804)) (node (lf 102815008792731) (lf 16845873339) (lf 105181121517887267174711324) (lf 3178813)) (node (lf 123708011454623) (lf 106115691389105) (lf 495453140528414790) (lf 3309947))) (node (node (node (lf 79791760605864921497911300) (lf 11274977320) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 483373) (lf 745549) (lf 129757943038128)) (node (node (lf 46730922074117) (lf 125357748158536) (lf 46730922074117) (lf 46730922074117)) (lf 11879653521) (lf 14698602707) (lf 3195139)) (node (lf 33537050976269) (lf 68723570810925) (lf 53332690001951) (lf 3211591)) (node (lf 1351717) (lf 1728707) (lf 57731273269289) (lf 123154966773776)))) (node (node (node (node (lf 1597573) (lf 15771828248) (lf 1597573) (lf 1597573)) (lf 1026915284316102788) (lf 56630151028807) (lf 1007723)) (node (node (lf 112711552966797) (lf 138550545711156) (lf 112711552966797) (lf 112711552966797)) (lf 11879686309) (lf 7315529805) (lf 9224480056518695862450)) (node (node (lf 118207768879239) (lf 15033262176) (lf 118207768879239) (lf 118207768879239)) (lf 101716973625493) (lf 119311441666201) (lf 3178785)) (node (lf 105014032031887) (lf 139100905906333) (lf 123709555343520) (lf 3162463))) (node (node (node (lf 13221601413) (lf 15771861020) (lf 13221601413) (lf 13221601413)) (lf 127005338427527) (lf 127007486173319) (lf 139104127590605)) (node (node (lf 2951695233922430500872) (lf 12885590080) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 7449600047) (lf 7449747535) (lf 2056379)) (node (lf 119307817394325) (lf 106115288604825) (lf 1810525) (lf 3195179)) (node (lf 53328528744465) (lf 12953575599) (lf 486445941139210276) (lf 3342701))) (node (node (node (lf 7305658333200028598407) (lf 138549069316126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121808009) (lf 119311039013061) (lf 16040960209)) (node (node (lf 7748434236364146507923) (lf 15301640259) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416605713) (lf 15101206735) (lf 16779231470)) (node (lf 120407194820755) (lf 16845856923) (lf 139103322218701) (lf 3162431)) (node (lf 123705863938193) (lf 106115288670369) (lf 131407277777095) (lf 83572547584016))) (node (node (node (lf 110511187370119) (lf 126455112319016) (lf 110511187370119) (lf 110511187370119)) (lf 10994736881380318609442) (lf 876623) (lf 8188084274)) (node (node (lf 46732801122309) (lf 138551887888456) (lf 46732801122309) (lf 46732801122309)) (lf 3691421747) (lf 6174711876) (lf 3293443)) (node (lf 121506840682645) (lf 95509714830349899919622172) (lf 12913153249393756454942) (lf 3162443)) (node (lf 55528894308389) (lf 55530505183301) (lf 7047028777) (lf 138548129792016)))) (node (node (node (node (lf 106662426886276) (lf 98966515908636) (lf 106662426886276) (lf 106662426886276)) (lf 25841275035655) (lf 56630687948871) (lf 2056427)) (node (node (lf 25840603750407) (lf 13422362678) (lf 25840603750407) (lf 25840603750407)) (lf 11611185293) (lf 7315628109) (lf 2023655)) (node (node (lf 963857191810515078) (lf 15301697636) (lf 963857191810515078) (lf 963857191810515078)) (lf 9002857885867424759956) (lf 119311374549144) (lf 3178789)) (node (lf 18144022470681) (lf 9298010295745849426076) (lf 106993846205060452603936802) (lf 3293535))) (node (node (node (lf 1105927) (lf 10603642910) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 8486466154191170060422) (lf 1957999)) (node (node (lf 7674638256168252850316) (lf 126456722931776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 6375989263) (lf 8389501021)) (node (lf 7969822190145161576596) (lf 4228358203) (lf 53332555767885) (lf 3178801)) (node (lf 87046201075363972785569808) (lf 864796144299262110) (lf 8707908163813707907236) (lf 3260783))) (node (node (node (lf 40134925950983) (lf 1925155) (lf 40134925950983) (lf 40134925950983)) (lf 128105521160329) (lf 8560262142083443769540) (lf 16040730801)) (node (node (lf 46730922074131) (lf 876611) (lf 46730922074131) (lf 46730922074131)) (lf 11879702697) (lf 15101206733) (lf 16510730430)) (node (lf 981871590655615122) (lf 33539064504349) (lf 1135030266232520908) (lf 3326271)) (node (lf 123708011454617) (lf 869299194036617376) (lf 9076870068535266164902) (lf 98965710602256))) (node (node (node (lf 92919001325701) (lf 12080037940) (lf 92919001325701) (lf 92919001325701)) (lf 1532079) (lf 1679555) (lf 2007251)) (node (node (lf 99516071190675) (lf 15435874388) (lf 99516071190675) (lf 99516071190675)) (lf 3691405331) (lf 1761367) (lf 3227913)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 53332690051105) (lf 3293515)) (node (lf 88253503491431971867082756) (lf 46734412128261) (lf 15638257865) (lf 98966247473176)))) (node (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (lf 56627600613383) (lf 118211393167559) (lf 13429720636300764741676)) (node (node (lf 96216999387271) (lf 15301640246) (lf 96216999387271) (lf 96216999387271)) (lf 8707709976289488437388) (lf 14832738501) (lf 8389615707)) (node (node (lf 1677885448) (lf 15772467302) (lf 1677885448) (lf 1677885448)) (lf 34638307680295) (lf 8255152219) (lf 3309861)) (node (lf 35736342749209) (lf 35738356211743) (lf 59930162520133) (lf 3195235))) (node (node (node (lf 10134560903) (lf 109961766567966) (lf 10134560903) (lf 10134560903)) (lf 26940786663433) (lf 40136939708425) (lf 16040911023)) (node (node (lf 1812111379) (lf 13422362691) (lf 1812111379) (lf 1812111379)) (lf 16040452239) (lf 16040714383) (lf 139105067180253)) (node (lf 17044376608787) (lf 4228341787) (lf 68725718556749) (lf 3326257)) (node (lf 106113677910169) (lf 4362575905) (lf 1892455) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 105564391079976) (lf 40133852274697) (lf 40133852274697)) (lf 8560118005452542083208) (lf 8560262142083443769480) (lf 130857723297968)) (node (node (lf 15944596496389) (lf 16913031292) (lf 15944596496389) (lf 15944596496389)) (lf 11879686313) (lf 123709085524113) (lf 794689)) (node (lf 1286173) (lf 35738221977629) (lf 1135030266232406172) (lf 3260741)) (node (lf 303139) (lf 581699) (lf 57731273498697) (lf 13087408144))) (node (node (node (lf 110512261177481) (lf 109963242962996) (lf 110512261177481) (lf 110512261177481)) (lf 1417261) (lf 1794255) (lf 2023635)) (node (node (lf 99516339626117) (lf 123159664394326) (lf 99516339626117) (lf 99516339626117)) (lf 1482805) (lf 1108004270019068102) (lf 3211535)) (node (lf 52231030431771) (lf 106115557138589) (lf 436900847076114464) (lf 3244369)) (node (lf 125905692598437) (lf 125907840344261) (lf 15638241449) (lf 13087473688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc72352c60f0d49 0x9f2189c3130cf2 0x1b2a493c3ab075e 0xc22365c6cd0ce6) (w 0xc5a366c2ef01d2 0x13fa494c37f0656 0x19b4192492b8d32 0x3a408e492d8b96)) (q (w 0x16dc33a85bc925f 0x19fc34286ce8b6f 0x5ac06381548b7b 0x5ae1778322818f) (w 0x140a498c6a70d89 0x94418b49338d32 0x19fc28342518636 0x141e20f85018a02))) (q (q (w 0x1c9a49ac0e10611 0x188c44347278f72 0x188c47a4937911e 0x19ec362493991fa) (w 0x22f40e3884e9277 0xcac42f493d9226 0xeb413e493f865a 0x16542e343ad8752)) (q (w 0x250e35386c89283 0x21124a2c7c30ee1 0x161a4a3c1d7037e 0xe044a1494989ba) (w 0x253634989429297 0xe2c364494f8702 0xed413e49518d4e 0x23cc28888e092a7)))) (q (q (q (w 0x239428788fe92ab 0x143428888e292af 0x109c027495792ae 0x256e1d886d292b3) (w 0x217c45686011169 0x257e31185b292bb 0x2586448832f10b9 0x109428249638ff2)) (q (w 0x1fd419487fa92cb 0x14444594967927e 0x1a9c3634969915a 0x25b6213850092d7) (w 0x204a4b7c5dd1215 0x1a0418b49718392 0x25d616e827c92e7 0x25de40d832f1029))) (q (q (w 0xf624bcc8fb124d 0x13742c8497b85ca 0x2084288882692fb 0x2606177830a92ff) (w 0x1b1a4c1c6230d95 0x216a4c2c6790d0e 0x261e49f8879065e 0x1dda4c4c6931101)) (q (w 0x9bc23987350f32 0x2636321827c9317 0x197c1ba83850c26 0xb941e8498f8d8e) (w 0x264e21380169323 0x188c4cac6430cbd 0x26661c086c8932f 0xec41eb499b8d26))))) (q (q (q (q (w 0x249c1e8499d837e 0x16aa4cfc38103fa 0x1a4c36449a18cda 0x1aac13e49a3871a) (w 0x21a41968882934b 0x21dc196885c934f 0x117424c845e9353 0x26ae147827c8933)) (q (w 0x26b628286770d91 0x26be2aa86290d95 0x21e24d8c6a71345 0x264a4d9c88503ae) (w 0x75c458499387ca 0xb9413149b591fe 0x72c0e488b2936f 0x72c0dc88449373))) (q (q (w 0x26f630c86ca9377 0x161a4dfc6a90a59 0x1cd413749c18a9e 0x270e0e0858e8e6b) (w 0x268a4e2c5270b15 0x128432e49c78aa6 0x13ac0a5852c9393 0xb740fe82628297)) (q (w 0x18ac16f866689d7 0x20f641e80169397 0x180c13182990cbd 0x180c1728260939b) (w 0x7241c383d8939f 0x11cc4a287b293a3 0x275635386ce93a7 0x1ba24ebc0610f9d)))) (q (q (q (w 0x276600487310f7e 0x276e1bc838b04f9 0x1dca4eec2ef060d 0x153429649df8f7e) (w 0xd4c18b49e18292 0x2796177832093c7 0xe3e1bd838f04f9 0x33a378c6f30de1)) (q (w 0xfac2d946f385fa 0x7bc12149e789de 0x27ae354868e93d3 0x14ec4f6c0ed09e1) (w 0x7bc2f685aa93df 0x22d41f888ac93e3 0x27d61a983d493e7 0x197c25c862d090d))) (q (q (w 0x19724fbc3e50cca 0x18d44fcc6650526 0x1abc13e49fb8cba 0xf5c1c183ac93fb) (w 0x13ba4ffc1bb07b2 0x38c40b4a0187e2 0x28160dd83d29407 0x1ba637586e90011)) (q (w 0x1bae15b82b107a1 0x281e15b82b107a9 0x197c332849d0c69 0x18c2f684448c6b) (w 0x21fc1f888869413 0x227c1f888969417 0x283e06884f4941b 0x2602508c22b04f9)))))) (q (q (q (q (q (w 0x27641374a1381d2 0x1cc6398826e93b3 0x11ca50ac66d0641 0xdc413e47738ee6) (w 0xe241bb827c942f 0xe2645d881b06ef 0x286635681490a59 0xc5a50dc0e31041)) (q (w 0x3a41854a1d852a 0x280e0748a02943f 0x1f52510c2ed0635 0x16d2511c06300be) (w 0x6a440d4a258c62 0x1b8c0044a278362 0x14ec27846e38dca 0x27f2514c8310dcb))) (q (q (w 0xfac27749fd8c2e 0x28b61cf83269457 0xc9a517c6a70da1 0xbbc1924a318732) (w 0x28d61d986d89467 0x13c251bc0ed0611 0x27cc2774a3981a2 0xd3c1a6868e9477)) (q (w 0x11cc4a28790869b 0x1abc51a49458ae2 0x28f6040813c946b 0x285a51fc3691035) (w 0x19b42d44a1786fa 0x197a521c30b1483 0x285a522c665093a 0x291e1eb83d305b2)))) (q (q (q (w 0x249a524c0e31031 0xe0436383d30c62 0xa3c18a4a4b8d4e 0x293614986c70d0e) (w 0x9f2527c54309e1 0x139c27f4a518c92 0x29561f884f294a7 0x295e1ec828f0625)) (q (w 0x2966031805d0fc1 0x296e1c08925142d 0x29761b9838304f9 0x9cc17d820f0629) (w 0x29860e883d894bf 0x1642531c2db07ad 0xeb2532c54f09a6 0x299e1e983d905c6))) (q (q (w 0x4da534c4cf0b1d 0xc5a535c13b004e 0x51c1a84a6d8d0e 0x9c014831294df) (w 0x17bc2f288e8804f 0x29ce024823094e3 0x188c3634a75856e 0x29e620884fc94ef)) (q (w 0x26aa53dc0d10625 0xc7417d89ab8566 0x111a18ec3d9062e 0x1a0c3684a7d8816) (w 0x2a0634b85d914ff 0x2a0e33a868b0629 0x2a1633a868b0631 0x1642543c2b50da1))))) (q (q (q (q (w 0x13743324a89893a 0x1bc40044a8b8bfa 0x2a3603084488de3 0xc62547c09d0171) (w 0x1722548c6950416 0x287418c4a938b2a 0x340058116943b 0xe6431b86d8822f)) (q (w 0x2a5e2ca85ca952b 0xf5a54cc9fd0da1 0x40254dc1c7075a 0x27f254ec0110016) (w 0xdd413e4a9f856a 0x3b45274aa1870a 0x9c413b83969547 0x2a9e2cc85d0954b))) (q (q (w 0x1b5c369864313f9 0x176446a84869553 0x1b3c30b86830d5a 0xc8c1cc86d29557) (w 0x1d72556c66b0d3a 0x1d761fe847313be 0x18ec51a89531551 0xb8c1ec49538d2e)) (q (w 0x1a0c2dd49df86fa 0x9f41d986d2946b 0x18443634aaf93fa 0xf4c18b831d0d0e) (w 0x19ec36b431d8702 0xfc448d46d58daa 0xa5c10746d791de 0xf9421c402d805a)))) (q (q (q (w 0x10d61f28434852f 0x10ca21cc3e90b35 0xf8c204443387ca 0x101e1f184068813) (w 0x10da283c50b0a0d 0x3ec494443787ca 0x188630486208b37 0x89a30fc6090c3d)) (q (w 0x784112422783c2 0xbe60f182f8844b 0x106a1fec3dd07f9 0xf7c20e441b87be) (w 0x7de0ef81f6883b 0xfea31cc60b0c71 0x18342cb43fb87ba 0x7e60ef81f88b2f))) (q (q (w 0x25420fdc1df03f5 0xca427549298d26 0x25463488a2489d7 0x2732512c38b1499) (w 0x9d44fb49cd85be 0x292e3488a4a93ef 0x22526c8a5124d 0x1b9c00446ef8dde)) (q (w 0x2637680088dcf 0x9ba376c72d04dd 0x1ccc137472d8e5e 0x1cbe3a182f884df) (w 0xbe2399c74505f1 0x1dbc23942f98e82 0x1d0e3b884728e83 0x11ca3a2c77508e5))))))) (q (q (q (q (q (q (w 0x1de4239476f8eee 0x1dc63d0859688e7 0x165a3bac7a50b2d 0x1e8c2cb47778f3e) (w 0x165e3ce85968ef3 0x1a923cec7c50d49 0x1f1c352479f8f92 0x1d3e3e0874e8d4b)) (q (w 0x1e3a3b2c7c10ec9 0x1f043d8478f8f82 0x1bb63e086ec8f43 0x1d0217cc7c105f1) (w 0x1f042cb47418f82 0x1c163e187048b2f 0x1ea238cc7c30e31 0x1f0c37347a38f86))) (q (q (w 0x1cb63e1872c8dcf 0x1dda3a1c7c30e85 0x1efc37b47778f86 0x1c1e3df87068def) (w 0x1c9238dc7bf0e35 0x1efc3b447258f7e 0x1dc63df87708ed3 0x1eda38ec7b90e39)) (q (w 0x1ee43af47a58f72 0x1cf63dc873c8ebf 0x223b5c7b90ed5 0x1ee413740098f72) (w 0x1d163dc874484df 0x1e023b0c7990ec1 0x1e643c547818f32 0x1e5e3cc87968f17)))) (q (q (q (w 0x1dba377c7990ddd 0x1d643ab476f8f32 0x1c063ac87008eaf 0x1c32390c7590e41) (w 0x1d64395470d8eb2 0x1be63ac86f88e57 0x1cfa38ac7590e29 0x11f400b473f8eb2)) (q (w 0xf9e1f3801688fb 0x5a1f1c3e3002d 0xf6c00b475991b6 0xf961f2801687b7) (w 0x5a1f4c3e9002d 0x120c00b447788ee 0x1e6643180168907 0x5a3d4c8d1002d))) (q (q (w 0x231400b47b19182 0x1ee645580168f6f 0x5a3dfc8df002d 0x225400b47c19192) (w 0x1f1646a80168f87 0x5a3e3c7ff002d 0x21f400b47c9919a 0x1f7e3ef80168fff)) (q (w 0x121a00bc81f002d 0x3c2434015802a 0x4e0098486801f 0x1de2243c1e50ee9) (w 0x7942cb477583ca 0x1dde0f287768b2f 0x28920f2c1e50ee1 0xca44cf47718d26))))) (q (q (q (q (w 0x207e0f78a428ef3 0x16ba431c39f02d5 0x2684183487d83de 0xd84418489583de) (w 0x17ac47348ab86be 0x100c23048c18bde 0xc8a462c5fd09ba 0xb7c1c848c9873e)) (q (w 0x1b2c36286670d56 0xe462ff86910c46 0x16d417d86270729 0x1a5454283130632) (w 0x1972466c5ff0406 0xc5a468c62509ae 0x1a1c3578a1d072a 0x236e177830891ab))) (q (q (w 0x117a46fc0ed09e5 0x262a4cfc4dd0c06 0x16ac30482850926 0x104444449a18b52) (w 0x18ec32f4a2590fe 0xeda558c5f91487 0x1a9c4ea86d3057a 0x15b42b5876e9567)) (q (w 0x23d42f488e0956b 0x235633988d4956f 0x221a55cc4cf0b0d 0x23ba55dc87f0bd2) (w 0x27f255ec91b0bd2 0x1b442e986270456 0x166434b863b1562 0x1741244abf8bfe)))) (q (q (q (w 0x1b541488a9e9583 0xec41eb83d30da6 0x7bc1834a9f8d32 0x2b161d783d69587) (w 0xc52563c2ed0645 0x297c17d8ac98062 0x1dc4159827d14bf 0x2b2e18e83d907a6)) (q (w 0xc4c566c02d02f1 0x29065208322959f 0x2692568c0e309e9 0xa4e36586c90526) (w 0x269610c821f13b1 0x2b2a569c6a70da5 0x83a565c3810d26 0xc5418b80310532))) (q (q (w 0xc636586c90d0e 0x297e17d8a5f062d 0xb6617082d904f9 0xb412480510175) (w 0x172256ac23703ce 0x8745494ad7843a 0x2b6e24f840895b3 0x276256ec2fb14dd)) (q (w 0x77c12149d985ea 0x139c4f041df83c2 0x44406749e18d52 0x3e40a282fd09d2) (w 0x1f6445282d881f3 0x2b8607184f095bf 0xc8a571c0d70239 0x3442794ae585ee)))))) (q (q (q (q (q (w 0x2ba634c8ad295cf 0x20da575c52f1379 0x1aac3644aed8762 0x2bc61d88ae895df) (w 0x172a384c0090e11 0x543dc4af3843a 0xc9257ac00f0026 0x11220f0c1e103c6)) (q (w 0x2bde03181e387e2 0x2ea57cc21b0649 0x2a3a045c08b00ea 0x14bc2784a8f80d6) (w 0x2bf61d883d495f7 0x48257fc1a91031 0x18c0904b0180a6 0x2c163a3836c9607))) (q (q (w 0x2c1e07380d70dd1 0x1d52584c09d0f7d 0x1d5619b83a704de 0x19ba585c39907a9) (w 0x1bbc38f4b0d85ea 0xf742774b0f83f6 0x22c54787be9623 0xb4a547c0f909c2)) (q (w 0x2ba2589c26904d6 0x2c564b5862b124e 0x249a58bc3330625 0x2a3c3f74b198c56) (w 0x6840d78831109e 0x2bf2547c1950352 0x1e8c39c4b1b8376 0x123c58ec2d30c42)))) (q (q (q (w 0x2bc441f448f850a 0x1d043d38620963f 0xa8c02d82448f4f 0x1cfc3b082d307f6) (w 0x124c31087af0f5a 0x1e9a590c2850b4a 0xeb41ea47a78c12 0x6c44574b238c56)) (q (w 0xb4c3768736964b 0x2ca601085ae964f 0x1882595c7410ef5 0x1bc43b14b2d850a) (w 0xfee1ee802107f6 0x2cbe34d863b13a9 0x8fc1924b319142 0x229458a4b338242))) (q (q (w 0xf7c1ee8a08966b 0x1e5439e8b12966f 0x288239ec571128a 0x16a4337894583ce) (w 0x2c4e30685a89443 0x2ce630982b913b5 0x18dc31d8ad9116d 0x172a59dc69913aa)) (q (w 0x2bf441b4b3d8cda 0x22445a0c37f167f 0x6840d8819515fe 0xa9415183269687) (w 0x2d1e1fa84ee968b 0x208a079c70901e5 0x229a384c8411636 0x9040904b319662))))) (q (q (q (q (w 0x16545a5c5a91693 0x1ce43d18b2d1662 0x118c23385708e73 0x15c639b878f0e72) (w 0x1ce615382a31525 0x15c6598857105a6 0x1e8e59382f51665 0x2d3636a863b1241)) (q (w 0x48a59dcb3b1179 0x1e8a5a7c05b01ce 0x16a22b8c571168a 0x235c39e47a38b2a) (w 0x15c4237846908e2 0x15c65a3847288df 0x2d3c27880d70de2 0x228c39ecb011622))) (q (q (w 0x2d4e52d831296a3 0x90439e826b1341 0x48433682f51622 0x2c52135cb511666) (w 0x214c39ec6930702 0x171a42bc85710b2 0x215c23749a1896a 0x16a43368b3288df)) (q (w 0xa1414087a31662 0x1ce4598446f88de 0xe041bf8830962b 0x18e42e68b3096a3) (w 0x1cdc3b287a10836 0x18c11f8b1505a6 0x2cc220dcb010242 0x106c14282810f46)))) (q (q (q (w 0x16ac59085a88837 0x48433680630482 0x15a4135841b1666 0x215c2bc846f0ac6) (w 0x482135c6df0db6 0x15e4135841b80ba 0x11be34c86d284d7 0x158e0ca8b4115fd)) (q (w 0x1ce42bf848f1695 0x22442b18b310b2a 0x22442b1841b0586 0x2d44384441b8586) (w 0xa041d38a408ac7 0x1cec1698267050a 0x13c239dcb450ea6 0x158c45747a1960e))) (q (q (w 0x1d3c39b45638352 0xa0417a82d3074e 0x86c1938245064a 0x1cec27887a10236) (w 0x7842b18b11168a 0x16a239bc2c3035e 0x2d14120866d091e 0x2882247c1211666)) (q (w 0x19b433586930702 0x1d3e36d88fc8e77 0x1b7c36d8737091d 0x215e1cc83208f43) (w 0x28864278b1b1061 0x25ac520c6111631 0x288457fc69315d2 0x28861618b3b16a2)))))))) (q (q (q (q (q (q (q (w 0x1992583c341074d 0x38c5104b158c76 0x16542d34a218246 0x2bfe1c08afe9633) (w 0x1b6c36f8b3b0e9e 0x15fc3d0805d1442 0x1b6c36f841b0e6e 0x1cde0f88b288837)) (q (w 0x1e86349838112d5 0x2cd2510c0150f85 0x229c44886930702 0x15fc02e848e9643) (w 0x106c0d08b210242 0x9ae36f86db04d6 0x106e24884970b5d 0x1e2406b80d30a8d))) (q (q (w 0x123e3b987450dd2 0x1b2a2a3c2851639 0x1a1c364457f9646 0x1a4c1c08b1d8636) (w 0x169c1c089bc9647 0x248c4a788b8937b 0xfee27683fa9653 0x2d1459382f50649)) (q (w 0x2ca40d782810472 0x2cc61618b430a5e 0x19b4192823f023d 0x151c2d785a909da) (w 0x2cc42b18b450836 0xb0c0d081af1686 0x125c2d3423f84d6 0x158e3498b1c8a8f)))) (q (q (q (w 0x2b6258ec63b0da9 0xec45a686d50c6e 0xfec2d54b31909e 0x47433682f700c6) (w 0x106c5808b330242 0x9ac11f8b491642 0x21644a78852847f 0x8fe135852f047e)) (q (w 0x17dc135c4250ba1 0x1b7c11f43fb8c76 0x214e30e85ae847f 0xf8a42cc6091625) (w 0x18c0914b13806a 0x2cd626284489667 0x83a11fc6db047d 0xe344a14b418c56))) (q (q (w 0x2d2600f82449687 0x3c00a80130f51 0x1b6c39e891a9697 0x1b7c45a873d9232) (w 0x16c124423f847e 0x1a4c47e4b4d83e2 0x1a6431d85d696ab 0x116c251840896af)) (q (w 0x17dc21281790116 0x23dc0e684e105d2 0xc9410e88e10fc6 0x47406880f305ee) (w 0x208c1bf8b0105fe 0x22bc02e805103be 0x2d34461812100c6 0x23ba5a6c53d0a5e))))) (q (q (q (q (w 0x26f446e4b599286 0x23f24dec3dd07c2 0x2d344578b551296 0x1b7c297823f1132) (w 0x2d564d888bc969b 0x2d762978b5b9036 0xbf413e809f0f7d 0x47204fc92505f6)) (q (w 0x23404f831b01a2 0x22c56a80b90176 0x1fbc0e684e105d2 0x1740288b511062) (w 0x2b560dd815c813f 0x2d445ac8943013d 0x3e4584409f80c6 0x61c19f81429613))) (q (q (w 0x2c244278569030a 0xba404580b9012a 0x1fbc3b981cd09c2 0x1a4c491883111de) (w 0x144031805d013e 0x2b8c004870b0dd2 0x4845808b4f03be 0x14ec2988b5d137a)) (q (w 0x1b7c5a685390a6e 0x1c2204ac52f047e 0x208c1bf87e305d2 0x6a40d081af164a) (w 0x2b3458b409f812a 0x2e41588292830b 0x44c03584e112b2 0x61407f87b9013a)))) (q (q (q (w 0x22b407c8693071a 0x22ec41c87db117a 0x6c40ca8119144e 0x15fa04ec1af0342) (w 0x23b43f0883f05d2 0xba454740f991de 0x250c07fc1af0fde 0x6bc0d48b5101f2)) (q (w 0x3fc34981950342 0x2bdc04e8b5101f2 0x6bc2bd809f0a72 0x2540ca81a90342) (w 0x22ba04ac2370a5e 0x22ec57a409d8dbe 0x3e624584ee813f 0x3fe36f86db1179))) (q (q (w 0x2ec1ea808d124d 0x24945a88831039a 0x2ee4ad884e811b 0x1fbc27082e90119) (w 0x474028805d01c6 0xba43ec408d8242 0x182430685a6830b 0x27457f88fc830f)) (q (w 0x1cec19141df8db6 0x25ac56986190732 0x275211fc3810d32 0x2cec44842938c82) (w 0x15ee315896a8ad3 0x25aa1c5c6930716 0xbb418b457f894a 0x15a636d85688e13)))))) (q (q (q (q (q (w 0xa644b5470b8dbe 0x26f61dc8b208e77 0x23ba547caff1661 0x1a4c11f408d811a) (w 0x280408e80d1011a 0x77c38586db137a 0x6c42b4408d812a 0x2a3c5904095811a)) (q (w 0x2340d081b10db6 0x541f2408d812a 0x23436f88b4812b 0x2aa417183d483bf) (w 0x187a11fc3b10376 0x77a2b4c76f0f5a 0x1422046c08d0e7a 0x1a0c34486d914ea))) (q (q (w 0x1a6c5ab863b0ba2 0x176c11b81df884a 0x23042f585e5122a 0xb2c39a408d811a) (w 0x2b6448142c5858a 0x18dc31d889b0e17 0x22c239ec5eb13aa 0x1c2a4dec08d0dbe)) (q (w 0x1cf436a86970c6e 0x4c3e0470b8bd6 0x1cf64838015001e 0xe2c493870b1135) (w 0x240436d8909120e 0x2aa2046c08d137a 0x249c54c470b924e 0x9124dec2e305b6)))) (q (q (q (w 0x17dc0ef4a75843a 0x2a3e2de84fe83bf 0x70e17481c307a9 0x178456c84b30b95) (w 0x291254cc21d0b2a 0x26f4566c5f70c76 0x109422f4af58c76 0x1aac3634aff8bee)) (q (w 0x275415e8aae9613 0x1b1a590c38b15d2 0x2c9613e89db0c56 0x2aa2598c0131625) (w 0xe342b14b3b876a 0x2d3e071811c969b 0x2d5e17182db04f9 0x2d6630986170d9d))) (q (q (w 0xc625aec38b124d 0x192436a4b5f8d0e 0xba41ec4b61924e 0x107c213809496c7) (w 0x1264204845c812b 0x174415c82308933 0x185421c45d58baa 0x117c01584568873)) (q (w 0x2d9e204845696cb 0xf9a564cac9062d 0x19044fd4b6989d2 0x2db632186d096d7) (w 0x2dbe32183b50da1 0x1b1c5648b410629 0x2cd25b8c67b0d02 0x38c5274b3580be))))) (q (q (q (q (w 0x2dd620789a096e7 0xfbe1f7861b0b4d 0x97230dcb111185 0x88c1924b77846a) (w 0x2dee39a86ef16f3 0x12be25784ab0b8d 0x19ba5bec40b0881 0x110445f4b7f85da)) (q (w 0x2da5c0c3df07ba 0x208a012c0b9004a 0x7da05bc5390a7a 0x1a641fd453d8516) (w 0xfe407384f487f7 0x173c25e84349707 0x157c23c855a8b9f 0x157e265858e8ab7))) (q (q (w 0x295e493837d14ad 0x1b1218ec6930639 0x440424b858c46 0x29ac09b813b020a) (w 0x1a5c31d89bc94d7 0x2e261f88444970f 0x18943334b8b8822 0x2e3e30c85a6971b)) (q (w 0x2a841e8865112d5 0xf9a5c8ca2f0c86 0x249c1e94b9380de 0x159c27d4b9593be) (w 0x21942f1886e972f 0x2e6e54285b89733 0x2e76371875b07f9 0x16d25cfc52f09dd)))) (q (q (q (w 0x16d25d0c6270412 0x2d745c84ba38b32 0x2b461f88ad09723 0x29725d2c0e909e1) (w 0xec41e986d5056a 0x21d24ffc9ff0376 0x13743334ba7929e 0x2eae1f884f49753)) (q (w 0xc8c572822113b1 0x13742c749d9864e 0x13c25d7c50b175b 0x17c3ee4bb18a3a) (w 0xf7c26184e30886 0xf7c27e444387ba 0x2ed607484f29767 0x16b44674bb787ba))) (q (q (w 0x1b2c0f386190c46 0x2ee61f083dd0ac6 0x26aa5ddc32912f5 0x2ef61ec83d30696) (w 0x2ebc2c68443117d 0x237429c88cb03a2 0x38c40e837f1772 0x186c279852f01a2)) (q (w 0x21ec1ee8bb3118e 0x14e45884443976e 0x2efe070811c9773 0x2f06071853b09e9) (w 0x230a5e1c6430da9 0x250c1c3881d13de 0x21ea5e2c8dd0a4e 0x149c2958bc51332))))))) (q (q (q (q (q (q (w 0xf74279499991ba 0xcbc0f78860978b 0x18645ab83d90b5a 0x233c1f083dd0d96) (w 0x7240a6838711b2 0x21ec5e280ed103a 0x266434886931186 0x230a2d6c52711ba)) (q (w 0x16b62d689999772 0x14345e2cbb3118d 0x232c0eb858b178f 0x230a2d6c5270b5a) (w 0x2ed446144438886 0x110c3fe4bc987ba 0x161a2d6c5ad0887 0x2ab25e5c4dd0a16))) (q (q (w 0x2f243fe4bcd8d32 0x233c2f485a69793 0xf841ee86190c46 0x2f462ee85a6979f) (w 0x190c367869711a6 0x9f446783e107ba 0xd1414d86190c46 0x14ac46c86c90d8a)) (q (w 0x80c18d452b8a4e 0x14ae29588dc97a7 0x20ea5eac4e30b19 0x224c17788a91192) (w 0x52446f881c97af 0x230c43d83dd17ae 0x16b446e852b0d26 0x14ae2d688a90dba)))) (q (q (q (w 0x17422d6c9991195 0x108634b86470842 0xc4a5ebc5eb0b55 0x1b3a5ecc32d0406) (w 0x22a25edc6970c76 0x1b7c4654bdd8dbe 0x7040ab4bdf9152 0x1a6c1354be18396)) (q (w 0x21ec4a688dc84d7 0xd141cf816b0dba 0x72c0e081591076 0x34427988c29077) (w 0x11142f7886097c7 0xf741ef805100ee 0x135c267800e97cb 0x22a441d88d90b1a))) (q (q (w 0x2f9e295889317be 0x163426b84cf0029 0x20ec5f383db11b2 0x224c29588a917be) (w 0x2f7e297861a9077 0x140a5f3c6410da9 0x163c5f080cd0192 0x2fa65d988c70d32)) (q (w 0x2fae00a800f07b5 0x2fb6076835f0611 0x2f7c41d4bef85de 0xd141bf815a9077) (w 0x2f965f288be97e3 0x2fce0e481bf02ad 0xf7c5fac5ef0889 0x7bc5eb4bf787ba))))) (q (q (q (q (w 0x17525fcc3e107ba 0x233c34d84250b32 0x17942f588bf11a6 0x2fee43085db0bde) (w 0x1b2a5fec58d0a25 0x20745e78bff870e 0x232c5dc853b11ba 0x1f740e98bfd0a1a)) (q (w 0x110422284c300c2 0xf741ef843b0bde 0x2f125e7c61b1186 0x2f3e5e788bf0a1e) (w 0x20745fec2e513a1 0x232c5dc853b11ba 0x230c30d8bc50a1a 0x2f3e5e78861065e))) (q (q (w 0x4e2600c2e51339 0x1e409e4c038102 0x186a602c3db17e6 0x232c603c81d0a76) (w 0x302646181d70392 0x3241ed8c0517c9 0x25925f2c137027a 0xf7c57949658d36)) (q (w 0xe1c3644c0587c2 0x27bc46e881d0d22 0x1a742c588cb1772 0xbbc5fc866f119e) (w 0xcac197887b10c2 0x230c5e783e117ca 0x224c2958bdf1812 0xf744618ae71076)))) (q (q (q (w 0x2f9633889429077 0x2a6a5decbbd0625 0xdf450b815905aa 0x23645de834506fe) (w 0x80c19483129817 0x303e0318bf6981b 0x30142dc85f311a5 0x231c45f8bfb0806)) (q (w 0x21844498bb3181e 0x303c27e808c981f 0x56c1ed89c71196 0x1a2c17d82fd10c2) (w 0xc4c18d83290d0e 0x14ac41d87fd07be 0x2182607c3810d26 0xf6c1008c1197ae))) (q (q (w 0x304e0f383e107ba 0x32c18b83291821 0xf841ee88cf1826 0x30460f383810d26) (w 0x25aa2f9c5f30ba9 0xe046078c110c46 0x2d8413e4c0f8d26 0x234c2cc869b069a)) (q (w 0x224c46c8bfb180a 0x3345e2834d90c2 0x82c104820307b6 0xf745eb4b618d2a) (w 0x2d3c40e4bd787c2 0x232c605819503a2 0x218419488c31772 0x79c5b088cf17ae)))))) (q (q (q (q (q (w 0x2374295883b0ffa 0x13745b24b61981e 0x17dc465850b084a 0x231c04688d3117e) (w 0x17ac27e8c05166e 0x2fc4189832910c2 0x2f5e46783df07b6 0xb94194860304b5)) (q (w 0x301454b88610426 0x2fee46783df0bba 0x234c4b2850b0b59 0x234a4b2c8dd17f6) (w 0x9642fc8213152e 0x144172832904c6 0x17a459b844510c2 0x2cde46783dd07be))) (q (q (w 0x2cdc45f89651789 0x3365eb80cd0192 0x1a342748bf10635 0xbb45e6866e92cb) (w 0x1a541f08bf10636 0x14ac6078b61019a 0x2cde41d87fd1126 0xc6c194837d0699)) (q (w 0x259459b80cb0632 0x303c5b080cd0d2a 0x20ec3fe88930a56 0x32e1ee8be3178a) (w 0x32c43d883b1791 0x3365b28b668197 0x1a4435383850d8d 0x14ae1cc8322869b)))) (q (q (q (w 0x22a21a6c6310699 0x237406589658dba 0x2cde35389c68197 0xf7446180e309e5) (w 0xf745e088c296c3 0x154c4a14b678ffa 0x20725e6c38d1793 0x186c071852f1686)) (q (w 0x2edc43d869309e6 0x2f5e3fe88c307ba 0x2532065c0cb1076 0x20ee1c6861b0a5e) (w 0x2fc61ee8bc1103a 0x30125fdc6a716dd 0x18dc2e34c0b8bce 0xd3c1a586d2981f))) (q (q (w 0x304621288c6869f 0x140a609c1d10b19 0x1402025c4ff0096 0x55c0098113085a) (w 0x44e00885530a9e 0x16e260ac3610d99 0x17c0904c17880e 0x26664cc88dc9833)) (q (w 0x26b260dc2ef0cdd 0x207409a83870086 0x14bc29d80d1179e 0x1a9c58884f31812) (w 0x43c1ee8bb911ba 0x32c5ee88c30d32 0x2edc43d49ad978a 0x26b45b3881c97bb))))) (q (q (q (q (w 0x21ec5ef89a296cf 0x1a9c5b388c3176e 0x26664cc89ad0ffa 0x20724d6c6911709) (w 0x14a44994b6196c2 0x1a9c4e38bdc8a53 0x19ec342804a96cf 0x2f84089858a970b)) (q (w 0x44e286801111b2 0x44a5eec1d70b15 0x2f5c286810f0a52 0x232c0658bb3118e) (w 0x1b7446e41139332 0x43c5e241138226 0x1b45fb88608a53 0x2f8c09a4bc580a2))) (q (q (w 0x2f7c5e74bd787ba 0x2f140eb852917ae 0x2fa42658012978b 0x23644e2858b0aa2) (w 0x2f1445f851103ae 0x4d41958104938b 0x14444e285290276 0x75c5e288bf00de)) (q (w 0x22a4221800b0022 0x32c4cc88cb0226 0x44e1bf8c0c8197 0x110e0e8837f02e5) (w 0x21ec36e89b111b9 0x2372294c8c3176e 0x14a24ccc6dd16ce 0x2072294cb6117be)))) (q (q (q (w 0x344071887b0886 0x186c2798bb70a5e 0x32c4e2c8c307ba 0x1ff2294c5291152) (w 0xc625b0c529178e 0x188c4984b678406 0x267a5e2c6911263 0xf6c203825f009a)) (q (w 0x233407b80fd025a 0x16d42dc84a10c46 0x72c34a832d0406 0x75c4b243db83ae) (w 0x2ea415a865c92cb 0x23744c1862313b6 0x2f1e46c84dd12ca 0x2f1c45f806117ed))) (q (q (w 0x2f1e43081d50fba 0x48a1edcb6107b6 0x24c446e4bcf80ba 0x20740e888a90dba) (w 0x654461811d01c6 0x162c34a83db0ffa 0x2d844a443db96c2 0x16442618b809263)) (q (w 0x80c573831897af 0x178c5eb8bc7065a 0xf744618931117e 0x234c345869516c2) (w 0x20721edc3db0b32 0x13cc45480e31332 0x1ff406583dd138a 0x16421edc8c307b6))))))))) (q (q (q (q (q (q (q (q (w 0x130c3fe87dd03aa 0x2fdc5c0806300c2 0x302c43047dd917e 0x17f42ff88d3117e) (w 0xf6e44983db0be2 0xac41598a7f0ba5 0x18ec4fc866505d6 0x16440eb81d50d2e)) (q (w 0x24c64308c0511a6 0x3dc17e84e9019d 0xcd413e40cf8212 0x1c5c16f82d70dda) (w 0x18dc15581f70cc2 0x171c2e586190516 0x218430185ab0b4e 0x2bfc46985dd180a))) (q (q (w 0x23641ef8bb3118e 0xf7400288d710aa 0x215626e82ff07c2 0x204294c5290ff9) (w 0xf6c46788551333 0x14a24e2c89316c2 0x271443085eb1262 0xf6c467885508a6)) (q (w 0x114e4498b6109ba 0x17dc22b84fd1821 0x21842f58c0511a6 0x1182294c4dd07be) (w 0x114c29486031332 0x233c5b0889309ba 0x25943fe445387b6 0x1ebc264862100be)))) (q (q (q (w 0x11ac38f87210f02 0x7da232c57308ca 0x130c2c884650fba 0x169c5c084450516) (w 0x114c45f85e90b56 0x141ef83db119e 0xbfc5b083e107ba 0x4c5f5400597be)) (q (w 0xf6e3118b0883ef 0x198a0fbc8d903ed 0x1e446244538566 0x11ae087896c88cb) (w 0x29da294c5990b71 0x72c2c547818d22 0x14bc076881d0fbb 0x2edc3fe861b09e6))) (q (q (w 0x14461887b07ba 0x1ab4296400596c2 0x215625d86d48c37 0x231634d84250bad) (w 0xc1a498c4e70095 0xe343c0496586c2 0x2fc446e496d8d4e 0x21ec00288cb1772)) (q (w 0x13343324999976e 0x26664cc88c2938b 0x197a2d6c0050b59 0x8dc3024a778c8a) (w 0x2b9e21a84fe94ff 0x5ce0e480fb02e5 0x13ba2d6c5ad11b9 0xf745e84b098a72))))) (q (q (q (q (w 0x139c2964b6187c2 0x143c57f84cd03ee 0x17a445f86290102 0x169c34e886111a6) (w 0xf743378bf916c2 0x26643fe80cb07c2 0x2ecc46385ad17be 0x32e30c889305de)) (q (w 0x249c353869916d9 0x1b2c4548aa1070a 0x1446588d90dbe 0x2ecc46385ad17be) (w 0x16b2065c0cb03ef 0x301c065887b1076 0x1446588cf1186 0x16b431181f6800b))) (q (q (w 0x139c2814005800a 0x7de27489328197 0x18e22d6c4dd08c1 0xcc09c42ab8556) (w 0x3dc18c47fd8056 0x102241dc6950406 0x224e22b8b650942 0x22fe23a84cf16d5)) (q (w 0x4c00780150f6d 0xecc56e48cf91f6 0x140c2188b6891a7 0xc524ccc69b0a02) (w 0x25d256ec20305f6 0xb5c130497585aa 0x10c14b4aff8456 0x2da622b8461097a)))) (q (q (q (w 0x11ca5b5c6970ba1 0x175a5c0c4970a3a 0x268c43c45d78d2e 0x2ede07180e91036) (w 0x206a106c0350419 0x71c57e4bb9871a 0x37407786f0978f 0x4c00a87c697a3)) (q (w 0x26fa5ebc80f001e 0x1b4a5efc54909ce 0x4a5f0c6850cfe 0x9f25f1c4cb09a6) (w 0x1b24362829b0686 0xc4c0b783d897d3 0x2fae0cb8bbe82df 0x7e2529c69914a5))) (q (q (w 0x1cc4377871b15f2 0xf427e4af98e6a 0xfc42d54bf1864a 0x2fe62cc83fa97ef) (w 0x1752602c62912d5 0x1a3418c45d58d36 0x7860f08850980f 0x21460ea84e30b1d)) (q (w 0x2542604c6970da5 0x1a5c5174c0b8412 0x18dc36a4c118c76 0x307e2508406983b) (w 0x13c2610c1d707ad 0x18ec31a4c238a72 0x1a541b88adc984b 0x6940914c278652)))))) (q (q (q (q (q (w 0x11ae287846a9853 0x277c50b892714c5 0x274c31c4a63972a 0x271632089c493a7) (w 0x25f2515c52f1455 0x144451e497d8a22 0x4cc0408512947b 0x7042c54137826e)) (q (w 0x2e563218aa08a27 0x2baa615c0810269 0xd42034aeb86a6 0x18a426b8666985b) (w 0x30c61c38780985f 0x1dd2619c387135d 0xf840f2477587c2 0x121e1f0848683cb))) (q (q (w 0x1dda2cbc3e10b2d 0x177454b43e187c2 0x2a5e2ee8a928eef 0x11921edc69107b5) (w 0x17e457f44658a22 0x5ce1bf817295ff 0x2b725c0c6091701 0xcb441d4add8d2a)) (q (w 0x235635388d49077 0x22fa61ac5dd0f45 0x17b457b44818902 0x2bd634b8af4917f) (w 0xc257bc67116e1 0xdfc0b740318d26 0x2c963498b2482df 0x2b6241dc2fd1075)))) (q (q (q (w 0x11ec57a4ad98bc2 0x2dc629f8b4695eb 0x2c8207cc48d01f1 0x1a4c5c84b218d32) (w 0x117401984989723 0x17942f58914986f 0x14c429b84729873 0x2cc600a8b308a63)) (q (w 0x20025ccca711731 0x21f24ebca5913ae 0x17a444a8a0115d6 0x19c432386ce94b3) (w 0x8745194c3b8ce6 0x1ed63da8638987b 0x2e720fac1f50615 0x2bec3624b9d83c2))) (q (q (w 0x31065fd8aae987f 0x5e400681bd02b9 0xb6016820f02ee 0x268a621c5531035) (w 0x1b2a622c6a90a9a 0x137428b4c478942 0xc82624c58b0b1a 0x1722625c3370672)) (q (w 0xa9c1528a15942a 0x313620885c6854f 0x22744868ad910d5 0x2d2e48c8b4a989f) (w 0x2aa2628c5490a9e 0x2754321829b17d2 0xa4c62889430d8a 0xc2a628c6a71232))))) (q (q (q (q (w 0x1e442b74c538cda 0x142262bc74318ab 0x13ba62cc69909ce 0x2e742398c5b8a66) (w 0xc9262ec1e10de2 0x1c0c0784c5f85ee 0x7ea630c1e10dc6 0xb342644c638502)) (q (w 0x3a406b8b0e98cb 0x91408f828101ce 0x2c3e0f08063048e 0x1b62633c2b904b1) (w 0x6ac40946d98c92 0x68c3e84c698fa6 0x2942634cc690336 0x294634b85d90c26))) (q (q (w 0x4c00780150fbd 0x1a642844c6b8fda 0x135c2a8858c98db 0x31c6074881e98df) (w 0x31ce024804d0a01 0x31d601f80430a01 0x13ea0c9c1c50325 0x1db420e4c778ad6)) (q (w 0xe407386f118f3 0x7845718121023a 0x39c1fb84f298f7 0x10743b387430dce) (w 0x5f41938ae5007a 0x13ec2b584fd18f6 0x134400743f783c2 0x67c09044d989b2)))) (q (q (q (w 0x26960f089a498f7 0x22371c1e10dc5 0x784373400983c2 0x1bc60f086f08dcf) (w 0x1bba374c1e10dd1 0x78439a46ef83c2 0x1cc60f087308e6b 0x1cb2376c1e10dd9)) (q (w 0x784137472d83c2 0x262e0f0898a84df 0x2c9a162c1e10589 0x7842474b2783c2) (w 0x3ce0f080f2891f 0x2dea3aac1e10ea9 0x7844ec4b7b83c2 0x2f460f08bd093b3))) (q (q (w 0x22820f0c1e115f1 0x1fba57cc89f0bba 0x11ca63ec8ef098a 0x1b8c37a4c7f97a2) (w 0x7e4377871e8deb 0x3c00987c89903 0x11ca641c911002a 0x29745304c858de2)) (q (w 0xe2c407870a94c3 0x3442788802990f 0x1a0461a81e70636 0x2d74608880b190e) (w 0x18644a7852f101e 0x20241c0869312d6 0x321e1c086a70f02 0x1722644c1cd07a9))))))) (q (q (q (q (q (q (w 0x2752645c3250cda 0x2b644054c8d8d32 0x1fc40768802991f 0x311e24f8c469923) (w 0x1b1c36586a90ab1 0x32560f7830a9927 0x208a5cacb95145d 0x32660748c9781c2)) (q (w 0x326e14e829b02f1 0x32760878c750269 0x43c6398c7512b1 0x266421a850098e7) (w 0xc2400f8c809333 0x2f442434c81860e 0x47264fc4110826 0x15843b94ca1833e))) (q (q (w 0x12945444ca38aca 0x36c1f68c849513 0x103452784ef01d6 0xcc09e4ca58826) (w 0x21ca653c4070056 0x14bc2c54ca985ca 0x184c26e865c9957 0x30b42da4cad8c22)) (q (w 0x1854308847b0b66 0x32be10985d8985b 0x9225acc69716b1 0x17c42e94cb180c2) (w 0x1dcc3b4841c9967 0x185c34986c6996b 0x1b6c6414cb78c22 0x91a65dc50d1973)))) (q (q (q (w 0x8741904cbd843a 0x2bec3654cbf85de 0x8741934cc18c22 0x22340748cc09987) (w 0x330c6544cc191f6 0x2d6448f8399114a 0x33160ce81209953 0x1b52663c3eb09e9)) (q (w 0x32a66548cc98c26 0x32da660ccb71981 0x32de13c892514b6 0x31e2665c6970da1) (w 0x8342d94c798de2 0xd4c18d4ccd8b6a 0x334636f8910999f 0x23ea669c6df1175))) (q (q (w 0x1b744924cd587e2 0x185c1cc8cca99af 0xa342d44cd98c26 0x1a643674cdb850e) (w 0x337e309861719bb 0x275448c86711859 0x23b4309844107e2 0x337c483841111f6)) (q (w 0x197447684c30bc6 0x1b7c4928911195a 0x22ec30886130dba 0x30b65ac891f1952) (w 0x32a603b820104bd 0x192573c04b15cd 0x106427e40658dea 0x32b61cc86d48deb))))) (q (q (q (q (w 0x2cf41904ce18c26 0x330c4524b3d843a 0x21cc6708b59123e 0x339653c88ec99c7) (w 0x241c6168ce30c06 0x2d665ac891f19be 0x23b2616c04d0869 0x143428889070822)) (q (w 0x339e0f3830699c7 0x86c0cb802101e5 0x48408f88bf0892 0x2134572816b064e) (w 0xe641d88063114a 0x332c439891911da 0x185c55885f10bee 0x130c32f85db11b2))) (q (q (w 0x2d6430886130cc6 0x185e0748a5481e7 0x23b465b888d11f6 0x33ae36d891099d3) (w 0x1fb4208805f088d 0x33ac66f84e3120e 0x246467488ed0986 0x3cc48f86030bfe)) (q (w 0x184c331865f0bb6 0x330a674cb590c22 0x21cc6648ceb8732 0x3cc48f88a519d2) (w 0x16ac29e85a681e7 0x33a617883068a7b 0x22ea676c2f50641 0x316a079c80f01e6)))) (q (q (q (w 0x2cac2644c5b87e2 0x33be06b811e9657 0x7c60f883f90b55 0x33c610f84190eed) (w 0x6b448884e30fd9 0x1b740794cf38362 0x33de1a983c099eb 0x1fb41688ce11982)) (q (w 0x21cc67a892509c6 0x184c33180f319e6 0x33444078b590c22 0x3354224487381e6) (w 0x130c27187ed00be 0x17fc476891919a2 0x197c33185db0c06 0x184430980f310e6))) (q (q (w 0x1122079c80f16b2 0x86c374461180c6 0x337c48347ed8e62 0x21ce34c86d0901f) (w 0x1bc2483c03909f9 0xcfc0a04919807a 0x2496061819d0283 0x2ffa660c3530625)) (q (w 0x84c1934bff8aa6 0x247c66c8a5119a3 0x229427e840b19c6 0x3cc30a827b04ea) (w 0x247c26e8ce484eb 0xedc4e189d50d2e 0x9ec13c86131992 0x9d445d8cd701e6)))))) (q (q (q (q (q (w 0x329427e42759222 0x236430384fb0ad6 0x144447688fb0a86 0x20bc4ce884d196e) (w 0x2d6419583d906fe 0x162a13cc0f303ae 0x1ac4242847b0aba 0x2d6419583d906fe)) (q (w 0x32dc13c80f303ae 0x5aa079c91104ea 0x9e666482758732 0x203c079888d114a) (w 0x9ee030844681e7 0x3ca03ec07d0171 0x1b6c65b447b99a6 0x9e4446847b01e6))) (q (q (w 0xabc2e440f3914a 0x143c60142798552 0xfc462989f088f7 0x3bc374448583de) (w 0x184e0f389808c0f 0x91a30ac053023d 0x107401c880f807a 0x1d9c426c4fd105f)) (q (w 0x1db4417488d8e86 0x229602986f109fa 0x22ee01c8c7b0add 0x1b9a46cc4b109f9) (w 0x22943b382470436 0x35c27d84b1105e 0x229600284fd01ce 0x1bc2476cb9d09dd)))) (q (q (q (w 0x147427748fb8dea 0x24463b1847307fa 0x24344158b371241 0xfd42a384ee923f) (w 0x27c636e88a68a8f 0x16344f885531031 0xcf419c83c1032a 0x105c27e49f18e66)) (q (w 0x27c25acc5210ee6 0x13f42e28c4f09ba 0xce41e0811b048e 0x2d643378733067a) (w 0x16542a382ff09f6 0x33c407386e90dde 0x35c07186dd123e 0x9b4397866e8237))) (q (q (w 0x2408d833d8c1e 0x165406b80e705fe 0x38c36e891f19e2 0x1ddc25986388237) (w 0x2cb461a82391526 0x8e639c87af0f7a 0x14bc30c838d0d95 0x2c445b0881d11ba)) (q (w 0x171447d82388b8b 0x151c06b80e701c6 0x154c5a642398b2a 0x207631c85c88e5f) (w 0x15142b7878f0f09 0x13ec27e8bb10962 0x13cc27884911942 0x27c628f866e8f1f))))) (q (q (q (q (w 0x268627d84171341 0x1e3c596c1a70239 0x7145ea478f8dba 0x2d660de8c48969b) (w 0x1ba419e89a10ee5 0x1e242a249a18012 0x137428a4b618e8a 0x2752601c45d08b6)) (q (w 0x13f2627c63b0d2e 0x32966018c538816 0x47a65bc46d0a89 0x1b7c3c74cc980a2) (w 0x11cc37c80668f1f 0x335636e887499a7 0x2064472872f0dad 0x38c068859d0236))) (q (q (w 0x30d40f386dd0f1e 0x19bc39982670c42 0x13ec28e852109de 0x23ec3d786ef0b7e) (w 0x38c36e85c51342 0x1e3c0738cf101ae 0x46e17f85950a8e 0x8e22e2c0631715)) (q (w 0x17143c7811b0dba 0x13f4029880e8237 0x12c420e42398de2 0x12c4417480f89fa) (w 0x8e43b684fb09fa 0x13ea5c5c0d701ce 0x282420684730a3a 0xfc450080f9030e)))) (q (q (q (w 0x1411c8b8b117e 0x20625c5c0d701ce 0x79c44e88a70e5e 0x183419e472f848a) (w 0x1db440784fa867b 0x203e06b80e70de2 0x14c27e803d0e5d 0x1b7407180d1101e)) (q (w 0x1bc43c184c88e5f 0x3e45048413081a 0x39c39788bf07e2 0x145c582d101ae) (w 0x61c28e848e8e5f 0xfc4500841301f2 0x1e0e25880e7117e 0x1b7c3c7811b0e5d))) (q (q (w 0x11cc62d841c8237 0x203e378872f8eda 0x2e2e4358b3719a9 0x46c3c780e3102a) (w 0x182c642411b8dbe 0x1e3e10e8ad918be 0x1d9c11d88590e85 0x1e3c63c841d18be)) (q (w 0x12441f883f9120e 0x13c4279811f1762 0x13ec27e84b1000a 0x1ba41ce87b499af) (w 0x1ed66788cc315b2 0x1e0c07c8187101d 0x12c463c88bf07e2 0x91a07cc0d701ce)))))))) (q (q (q (q (q (q (q (w 0x86c02983270776 0x35c3da80f91602 0x12c40028cd701ce 0x334a1ddc4fb09fa) (w 0xfc41fc81ad120e 0x47408f8bb10922 0x12c400284f109e6 0x2e2a3c1c4fb09fa)) (q (w 0x10642a386e91946 0x13ec27e80050b2a 0x38c40a80d701ce 0x46c1dd88710f06) (w 0x2dc459b88748f6b 0x1474298847310d6 0x143788c791402 0x39c27d84fd0962))) (q (q (w 0x1e0c071881501ae 0x1ed408d83bb10e2 0x4841de83268f07 0x13f43c18907007a) (w 0xe045dc411b8236 0x1a4c4a58890877b 0x1ed626f858c8f07 0x91412482a3044d)) (q (w 0x152c2a8809e9297 0x1f643da889c9717 0x6542978bb9912e 0x33bc08e805d0aee) (w 0xbfc2788bb11342 0x7c42e28cf109f6 0x22722e2c5950a8e 0x2b7a669c819166e)))) (q (q (q (w 0xf542d282c31582 0x22741bf81d10d7a 0x22445768819114e 0x1ccc19c833519a6) (w 0x147429084ef0cde 0x2684377856118ee 0x151c2e280e301ae 0xbfc2ca8cf103e2)) (q (w 0x1d0219ac4fb0236 0x151427e87850962 0x13c427984911762 0x13c42bb811c8b8b) (w 0x2b0630a86f09343 0x1d9c27e80070839 0x236423987431582 0x12441f883f91146))) (q (q (w 0x2b7e27884f31762 0x13f466cc03d0489 0x3e427e4cdf80a6 0xbe45824ce199be) (w 0x168435e866f0672 0x147429084ef0b4a 0x2c1608d889085f3 0x22742b38aed0da5)) (q (w 0xc6c3408687138e 0x338e34983bd1032 0x4840ce81951771 0x13f4120856f0826) (w 0x1d1411c86f10f2a 0x61c46c8bb988e6 0x35c073852f09da 0x5461d831a99cb))))) (q (q (q (q (w 0x152c04587c305fa 0x225c26f837f0aa2 0x1f644508819113a 0x15bc090819d032a) (w 0x1e541618241006e 0x11cc3a2888d0de2 0x236407981e71772 0x39c6728a011146)) (q (w 0x338c45382f916e2 0x33840f580d103ce 0xbfc56f80e301ae 0x2c1467188a70db6) (w 0x3440718ce103ce 0x46c27d833515be 0x1d4463b83a68117 0x1b9c157847305ea))) (q (q (w 0x2b6447d8547064a 0x165410e8cf11986 0x39c27d84fd0962 0xe9a120ccd701ae) (w 0xfdc152872d0ea2 0xc9c17a824703d6 0x2fc40298cdf0826 0x335c12080f90436)) (q (w 0x90627d84fd0962 0xb0c0ca8b0b064d 0x3e44528b010436 0x20b456c83f106fe) (w 0x90430581871172 0x13f466b84fb01c6 0x22e08d80050116 0x217207cc3810061)))) (q (q (q (w 0x69449242f98116 0x1bc40338ae505ee 0x241c239870d0df2 0x2ec424883f107f2) (w 0x13c4279811d023e 0xcd627d84fd0962 0x9fc4fe8a6f04f9 0x18dc54982210e6a)) (q (w 0xec41ea86d5056a 0x19bc0e882ed05ea 0x31dc290886b1066 0x151c23986ef0ac2) (w 0x21842ca88fb0832 0x13ec27e84b110e2 0x154c62446f981e6 0xec4608488d83a2))) (q (q (w 0x21ac2b38833114b 0x8fa492c4f7111a 0xfdc56fc8330d2e 0x13f4258880f0826) (w 0x1be4437892510ea 0x38c40a80e701ae 0x13ec4308871066a 0x249443a8b710232)) (q (w 0x20541bf86f910de 0xcd407180e701ae 0x21c442f82f909f6 0x46408d808b10c2) (w 0x7ec13387328117 0x227c4b688188237 0x91c132822685f3 0x89e4a58c6303f6)))))) (q (q (q (q (q (w 0x23ac48787b50fd5 0x1740ca85770eba 0x474258806300b6 0xf7424884fd023e) (w 0x13c42798bb10a5e 0x2242132c4fb0116 0x74442246f98dba 0x118c2b747338376)) (q (w 0x229a492c4670f6b 0x318c66f4b0585f2 0x8e639082390de2 0x1c7400481fb19bd) (w 0x15ba0fdc269067a 0x35c5d982390f36 0x12c417f808b01ce 0x99427d851d09fa))) (q (q (w 0x2d0a19ec4fb0aea 0x22d440d88bd0d2a 0x1fbc0e78c488e3b 0x227c5e288311226) (w 0x1a96352866e9617 0x1c7463d805d1615 0x13dc0fd84730a7e 0x2ecc11c80e30232)) (q (w 0x14bc17f80e701ae 0x1c7429f84729617 0x31e25dcc52f1172 0xe7c58080631986) (w 0x2c2c5dc819f18f6 0x38c28e833d0ace 0x8e427d84fd0962 0x99407380d71766)))) (q (q (q (w 0x89a19ec2ff0116 0x1b9c37787230e3e 0x18c20884131617 0x2ee62b784671222) (w 0x176418b864906ed 0x1a5c337821305da 0x22dc2438b0f0b32 0x148448884110826)) (q (w 0x1a54199856f08ce 0x46445a88b91036 0x12c420580e301a2 0x8e43cd84fb09fa) (w 0x99407380d71766 0x338607982ff0116 0x13f425881fb1771 0x35c5d982390f36))) (q (q (w 0x1a5436b4bb981ce 0xa1c18c86bd0d26 0xb1412481e70516 0x85417682f50e6a) (w 0x121c3778b0f0cde 0x10ec03184110826 0x11c423385211222 0x33845dc83330ade)) (q (w 0x13f425880d10232 0x2ecc11c879b09f6 0x22c13280e701ae 0x2ee619e84ef05fe) (w 0x11722bcc5790241 0x912670c0510bfa 0x1c7c10e8cbd18c6 0x15e2671c6ef18f2))))) (q (q (q (q (w 0x11cc1f688ad19c2 0x12c420588b51172 0x35c5d9823909fa 0xbfc045826501ce) (w 0x158419e84ef07d6 0x2ee42b9851509f6 0x2ee436f811909ee 0x2a2c059845a9773)) (q (w 0x27c32084c10bfa 0x2ce26f858d0a96 0x4840ca819d0fb6 0x206c1f584fd0816) (w 0x13bc1f688ad0912 0x1f6c0e780b299c3 0xfb44568ce100ba 0x206c45984730912))) (q (q (w 0x13f420588b51172 0xfac17f8bb30472 0x300a059cc7709de 0x227c44b8ce18bfa) (w 0xfac205811909ee 0x18c27e84ef00a2 0x8745164ce598f6 0x14c63c8ce519df)) (q (w 0x159c0598c7b00c6 0x38c045833d1772 0x2ecc13280d701ce 0x14e27d84fd0962) (w 0x20a4485888d1235 0x2fc44a28cde8167 0x12c428e856e867b 0x2ecc11c879b09fa)))) (q (q (q (w 0x251617f80e701ae 0x12c41fe84670add 0x8e43cd876309fa 0x2ee627782ff1766) (w 0xb341248289015d 0x148433782f50e6a 0x85404d856f08e2 0x1c8c38f81b5044e)) (q (w 0x1bbc58786ff0e22 0x104c09084870dce 0x2ee40318411087a 0x12c4071894509de) (w 0x2ecc11c879b09fa 0xee417f80e701ae 0xcf456b8c78815f 0x20b40fd869506fe))) (q (q (w 0xbfc305860d122e 0x7ee4a788a6836b 0xc941d2866d1039 0xa261fb821d1986) (w 0x6d4239853f03f6 0x2ecc11c87bd09fa 0x10f62978c7705fe 0x6543b98589121d)) (q (w 0x48437484c3091a 0x18c20986110a2e 0x14bc276843d0876 0x38c068811909ee) (w 0x13f45d980d701ce 0x318c123443d98ee 0x27145104589848a 0x1f640c2807500d6))))))) (q (q (q (q (q (q (w 0x152c0288121033a 0x7446248ce10bfa 0x227c40c889d112e 0x13f4205811909ee) (w 0xa2407984ef07d6 0x13f41fe81b50912 0x2ecc11c87bd0ec6 0x248a035c4ef05fe)) (q (w 0xdb435e858b0aa6 0x9a4487882d0e9a 0x654304860f04da 0x145c09084730dde) (w 0x10ec03183ed0826 0x31dc21e84ef00d6 0x34408c84f7015e 0x8e427e84b101c6))) (q (q (w 0xbfc07380d71766 0x194436a406b8772 0xec4349896b07aa 0x20a4423891b0376) (w 0xabc1d3407596a2 0x19b417a85c9015f 0x1d4410e8327064a 0x1a5419e86e718f2)) (q (w 0x13f45a88b0500ea 0x2ecc06886db0772 0x1d4031857880eb 0x12c4029806b0ace) (w 0x38c07380d709fa 0x14e04584fb04ca 0x1ae00e843f1739 0x12c400e843f0eb9)))) (q (q (q (w 0x2ec403ac4fd023e 0x2184045818589f6 0x13c4279849110e2 0x12440c241b580a6) (w 0x17ca0c2c4f109e6 0x106443785990d2e 0x21945ce8265806e 0x9a6205886d10c2)) (q (w 0xbb418b838d19a9 0x1dd423985210cde 0x104420986ef0de2 0x21c4430833304d2) (w 0x217c258886d0d2a 0xa263738c5484db 0x2194132833d8962 0x464136846707da))) (q (q (w 0x102c27d886d10c2 0x3384432426d89fa 0x9b463d8051087e 0x21b408c84f707d6) (w 0x35c07380d10116 0x102c0da80e3102a 0x9b6029885f09fa 0x11cc3ca88bb0de1)) (q (w 0x12c443888610e8a 0x10f628e885f09fa 0x10f429f8b4310e9 0x1a5413684ef0a5e) (w 0x35c073808b10da 0x13ec0da80e3102a 0x14c42f86df00a6 0x11cc63b8ade84db))))) (q (q (q (q (w 0x1044209886f0de2 0x39c438886104d2 0x13ec27e84b101ae 0x2054136808b06fe) (w 0x9a602981b501c6 0xc6c0a2820b0f31 0x2fc41fb82ed1066 0x1bc447d80370826)) (q (w 0x14bc28e844308e6 0x21c4430826909de 0x13f425880d701ce 0x20541bf885d09f6) (w 0x1a540da80d101c6 0x21ac136808b10da 0x2184144414580a6 0x102c13242698962))) (q (q (w 0x249c17483d484cb 0x5f43ea89d904fe 0x3cc4388861033a 0x10f60288ce08513) (w 0x31e413482890242 0xfac1f6886504ca 0x39c430811909ee 0x13f4258840b01ae)) (q (w 0x21b41bf885d09f6 0x9b443581d10116 0x14c0da80e3102a 0x24a132c14508ce) (w 0x1634105851709be 0x2ffc5918c9b0b16 0x14bc29f817910ea 0x514244826509de)))) (q (q (q (w 0x46427b886b03a2 0xdfc068808b10da 0x6d4071881504da 0x1b6c43a414580a6) (w 0x20540a2896d04cb 0x14c43681b501c6 0x1aec18640538116 0x51663881ef0117)) (q (w 0xc320dac6dd10f1 0x1d2a134c1ef06be 0x1f5a136c36f04de 0x3a443b428997aa) (w 0x17ce00a87fe8887 0xa36186828d0c41 0x21da0a2c14510ed 0x222c03a461199ae))) (q (q (w 0xbcc337407587ba 0x614035860f0c1a 0x185403a84fd023e 0x13cc24883dd1762) (w 0x1846308807589e2 0x2b0430ac7af0c41 0x287c18682f319b6 0x184463881ef0b3e)) (q (w 0x13c4279849107ba 0x1d466b814500ea 0x1d627d805309e2 0x2aa20a2c3bb0885) (w 0x21da11fc23f0706 0x222c43d81450482 0x24dc362414581d2 0x280c44285530d4e)))))) (q (q (q (q (q (w 0x514443888f0d22 0x10ec28b424181d2 0x15bc23389110b16 0x222c43d8835037a) (w 0x9021ddc79b110a 0x14c07488790dba 0x3c049424180ea 0x1aa428b84cb09be)) (q (w 0x5e42c5829d0c5e 0xe1c34886c90b1a 0x3cc0e8855317fe 0x3c00985f287bb) (w 0xeec24d885509bf 0x244421d85170b1e 0x13dc23684670a36 0x22140e8888b10f6))) (q (q (w 0x236423943bb81e6 0x1ed4445887b0c23 0xec43cd81190776 0x10f467143bb906a) (w 0xfb443f83f70832 0x11cc29f84ef07d6 0x102c25883bb18ee 0xf74447887709fa)) (q (w 0x51444382390482 0x35c43d888b110a 0x1d406880e91406 0x13ec08c805309ee) (w 0x1c8c2e3894a80eb 0xa8c4c5872d096a 0x47a0a2c2450492 0x1d402dc0e700b6)))) (q (q (q (w 0x8e61c3894280eb 0x6ec1c3833107a5 0x1b6c44742418762 0x1b7c43c82410777) (w 0x159c41a89a11406 0x1d4029811909f6 0x90407489a08483 0xc3203ac07509f6)) (q (w 0x2172120c35d03e6 0x3a44388861066a 0x61403a805310b6 0x216c074887110c2) (w 0x2042029c05300ea 0x1fdc40387f1166e 0x18be4d88912887b 0x17ce5f1800f0be5))) (q (q (w 0x115a35dc5110fb9 0x1d162fb871189ba 0x144e4b485131071 0x19ba3a5c2af1525) (w 0x321c408474d8d66 0xdfc56747b58fee 0x162a3eec32b01f6 0x22ee0eb87dd12fe)) (q (w 0x251631185fd0ccd 0x121c38b872b044d 0x2f14443472b8b2e 0x8c122496d911e) (w 0x1ac208821d173a 0xfcc2068c849443 0x229c3c188769527 0x2b061c083d88f07))))) (q (q (q (w 0x3ec0b9837f1779 0xee419588191372 0x262a567c87701e6 0x19ba10cc4170432) (w 0x1b7c43c4ad78676 0x2f144d1882895bf 0x7243ee4b058d4e 0xcac01888310fbb)) (q (w 0x3212018c7b516a2 0x14d607585350a82 0x922587c0191691 0x25a2591c019003e) (w 0x16342c584c30892 0x73c5ea4b439166 0x201c3f887cf1693 0x1fbc0e08bd48f9f))) (w 0x5dcc84f1226 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(18,7674638256168252850309),(19,846777897163235461),(22,310374907631947240924395466014091417723028),(24,4624934141587215698414380054183960),(37,1108004270019068039),(41,756661917842055193),(45,46731995848709),(50,178283313818643190094904737796),(53,247610980067397176060280905734),(58,6198574430962116272153),(62,62871559003799853940744334),(69,4612176961917619044372),(70,8412530502476195242009),(74,70730204196258027646017668),(78,12885696596),(79,981897982156210240),(87,11732629165626513375262),(89,564565342566610615786527260700),(91,85770296369245),(93,9298285048309339881502),(99,837758051981418645),(101,1108005919353659542),(102,70126110225837986101665990),(103,968373436022988947),(121,235),(124,76472970796820940098805928),(127,16913006689),(137,8449478080004202143892),(139,117658348609669),(141,8194816467083355486296141260275716),(155,554661821920362761248994148500),(160,10404369016175280226331),(162,649855940319078408425519405348397537324635987579183890438),(165,1126020867819806867),(181,4161200181),(183,66800272805682562840428701),(185,8117436686676624883865),(194,32040223960462316294840340),(195,58830852235332),(201,8301750990182512992398),(218,105565196886068),(225,869299194304913553),(239,127008023060648),(240,144296340263207871467024384530026814652420),(241,3837377677628564643848),(242,218259904036963),(248,3837377684775725506565),(250,454892702778163205),(251,118761685434515),(252,10773348923201055662084),(253,990898033041309750),(262,887308094182588581),(268,144296839210555928168030771995941166981159),(274,10847144907794660253702),(275,400220582430492951235215441899464352120836),(284,1139544860908855453),(287,1107991623957209245),(288,454899300049461268),(296,73751411787513494880026761),(306,138549740183592),(308,3726535066004918345748),(309,8781695141208057897161),(310,307041168638452088749129302044),(311,1806001728584532012),(314,12818243637),(316,468430992672546863),(317,3837283095438648746001),(324,8302025724054104080400),(326,110016824868395679249367060),(329,16980558031),(331,1035945575865442438),(339,3837386668333064380454),(341,201218077605927),(354,14905446628855839596585),(364,1053948428160475281),(380,1139510218238378012),(393,846777897163456660),(398,9334921797192333394068),(410,2150185508172285532132468093820948),(414,1947346557761475259192859433156612),(422,139103590424749),(423,16510312603),(443,1053946228801650845),(452,7084401004151520624668),(453,16980025517),(455,1139539361270186141),(456,626466878999079603339101806748),(470,1053948428495978655),(477,138550545489972),(478,1139514621720789020),(493,139103590383803),(494,626466879183574066222173716628),(496,216060880781411),(497,108311694327940),(498,109411205955716),(499,116008275722372),(500,124804368744580),(503,4612154448320548937801),(507,17614339965356967173698035830191546393),(509,127008761372873),(510,11953940561512800755716),(515,112163609419908),(516,125358017388676),(525,468429892825489444),(526,12027736546106405347334),(528,1044962122311262409),(537,963883583378350214),(538,1035941177416278150),(539,1035945575462789254),(540,15436906723),(542,5608368697541545656344),(545,810694665794953237),(553,1071986467646464175),(562,1031448023216103557),(565,118210990121095),(567,16778977470),(569,15053020595190753755202),(571,112709740839044),(573,64987179224159199817810068),(574,113809252466820),(576,1135034664748851407),(577,120406322233476),(578,3726625148993387438100),(579,224307217989731),(583,168797668150216573936684183442075429158916),(588,70126110225834137407783044),(599,468430992672694351),(620,8634089656273022886021),(623,8634058124478226268212),(629,8560158544446727987336),(640,118761685827734),(643,1013428127551529110),(649,557139515682738756138060742686),(660,9003056070092773687460),(661,12818243634),(664,123314344747336099095494722),(666,2150165700526935801809428260470790),(670,722988418740655753939327975428),(675,468429893161099341),(685,138553499295900),(687,1013428677307343008),(689,9335043396581295685780),(692,269902968788186869195566759980),(696,1010191112317746775529590734914),(700,53332689494024),(701,139104597016749),(703,1139544860976062652),(708,722988418703555085364703068164),(715,213861857525859),(717,9002880402216092672153),(726,8560302678878136598664),(731,1062977070777794724),(734,1949907),(738,2515281263158860577172744036384788),(743,1076488417469587590),(746,70126220951342272520454278),(747,1071984270166769830),(761,4746640986166338136201148935602228),(771,119989023840511190087385094),(776,123314344738327250707513410),(777,90713400713236),(778,1837536825003573292),(779,454910296507981849),(781,120960977617050),(783,1639370194458083372),(784,1639378441399271468),(791,8265132236456240054368),(794,76171108339870595208839340),(796,201218077605934),(850,14905527711793221681202),(861,1013430875927584921),(869,139104060407996),(870,382838957366747161),(874,1949886),(875,9298185943824139460677),(876,1126035162276544687),(881,1751936540138848260),(882,53332018438164),(883,1769950938648330244),(884,1787965337157812228),(885,869298094524981415),(886,1751958533056086060),(887,1823994134176776196),(888,1842008532686258180),(889,7748447747163028619411),(890,6912925703),(891,3252489),(892,12885925942),(896,3350799),(898,3219733),(899,3252501),(900,9002857885867424514099),(901,135255635271852),(902,3350811),(904,8560302678878136615108),(906,3350817),(908,3219749),(909,3252517),(910,66498004443748618063052828),(912,3350821),(914,3252519),(915,3285287),(917,17282032998601409581726821136954605572),(918,1769972931565568044),(919,555361594152593699966346006912925086269446),(920,1783483730447679532),(921,869283249305419806),(922,1819512527466643500),(923,3984965149810598518789),(924,468430992873758767),(925,1139544858761207973),(926,981902380337037398),(927,3350833),(928,14352044320389790793794),(929,14499618272979467206722),(930,8523409190730717511876),(933,3837386693622771343398),(934,68726054166578),(935,16912228436),(938,32038895686789422668677150),(939,3350847),(940,80273342496875),(942,2150183033198643116711202311913476),(943,3285317),(944,3318085),(946,3187015),(948,3252551),(949,3285319),(951,14942340130748496445506),(952,1139511872942645421),(953,14610298737421724516418),(954,222108194734179),(955,56631627399206),(956,76473192036146037067686053),(960,139105000005820),(961,990860092037840948),(965,3318109),(967,17115859191953544611402636342818029572),(971,3318111),(972,756685010740740136),(974,1801508028924248122),(975,1837536825943212090),(976,139104060186805),(977,486445941273698340),(978,3285359),(979,37480722203628425615786028),(980,1026900988382969956),(984,900800198816596040),(986,869278299288141848),(987,80273342496852),(988,864771401797632064),(991,1134987379439861884),(992,963850593599782998),(993,80273342496822),(994,1035908187637710950),(995,684627416702812184),(996,1008886589873487968),(999,8117251992354000404496),(1006,68916889154720540321357977),(1007,657604719426961424),(1014,17613609726801645310645872814238875652),(1022,7969880750134456926341),(1023,810728206269186100),(1031,1393940871581444104355520597332455419044478980),(1038,110620549881430543996141606),(1039,3984965149811403989012),(1047,807168341448865030987638505513),(1053,1031423831812808851),(1054,711649014467035166),(1062,807168341448905566682886832169),(1064,123709554892945),(1065,4612154448318535409700),(1066,14027448510),(1067,105007051849766),(1068,58830852235300),(1073,35737819324447),(1081,137454927143102),(1086,3984965149812410720297),(1094,9335065928873888948376),(1097,71637415128356456089854150),(1098,3837377668281373466665),(1106,139103724642463),(1109,1134992872366907445),(1117,37887561966782878638445659702161899548),(1119,3726625152843020312601),(1120,125357748199465),(1122,8781695141207319584934),(1124,35737819299871),(1126,623990997887383082222459519124),(1127,119860593524820),(1128,1071984270032773325),(1129,9224218816401206665373),(1130,9261130317297867784340),(1132,6376054863),(1133,32989040254996),(1135,46733808017437),(1142,2028468767024873448570838644211716),(1149,15089900570889217523716),(1155,5838544903),(1160,67792777968065419576748815993490915332),(1164,15089756444154457636868),(1167,8486317493615514615836),(1170,1576312652513779742),(1171,128655814025388),(1172,139102986346669),(1173,118761685926086),(1174,468430990793433126),(1175,46732801212441),(1176,1108005919353659527),(1177,118761685926038),(1178,270245118056046617),(1179,1067452076055625780),(1180,130300450209876),(1181,1139546511787262172),(1182,9297884160865784561694),(1183,833265447134036008),(1184,495453140528439366),(1185,139104597278908),(1186,1139536613766406320),(1187,869283249036984350),(1188,123709823844553),(1189,727940178934492589958258294790),(1190,139102986404021),(1191,139102986444981),(1192,9335097462319832473764),(1193,128658364006559),(1194,977365238222061640),(1195,977365238222078024),(1196,64987179143083960426365063),(1197,137455463833759),(1198,8597047484457519939624),(1199,9335151507164830122180),(1200,833250047998476328),(1201,833201119059836952),(1202,562985691106394148),(1203,833265441161150488),(1204,8006751703237483102272),(1205,139104597409980),(1206,990890882390327348),(1207,1026943867390058592),(1208,7121168378863580069916),(1209,9113790554088039424148),(1210,1053948428160475305),(1211,6825997952931338715164),(1212,106115691282516),(1213,869298094524932256),(1214,1013430875927609497),(1215,8006589573650897764380),(1216,30240126828564),(1217,139103590645948),(1218,139104060145843),(1219,833250047998459944),(1220,139104663273524),(1221,262470492037476332793191841836),(1222,131407344517292),(1223,76473782561670217097289904),(1224,869299194305118377),(1225,968384434159108228),(1226,129757942775983),(1227,1139538264442929327),(1228,65289927286993155009855620),(1229,1139548159443738805),(1230,869295894964723865),(1231,8302007721203017785480),(1232,436901396361715732),(1233,1139548159443640477),(1234,2150190453584585897409895756611588),(1235,7896039713597162946600),(1236,833250047327371304),(1237,1053947328648847525),(1238,139105000005852),(1239,139101979771037),(1240,139102986346653),(1241,6641553030194527731764),(1242,7895931627206777421888),(1243,8560158546095726952584),(1244,725165861937872960),(1245,725165861937872926),(1246,1108016365921902769),(1247,1139531666702352538),(1248,1139534415280079053),(1249,1013428677374107801),(1250,127557242003632),(1251,1139548159779184797),(1252,1071984268623323333),(1253,1139538263033618601),(1254,8781555503777529012360),(1255,7416460413525734768776),(1256,9334921797191997825177),(1257,33551602609416438540681262),(1258,16980558062),(1259,900803498021822473),(1260,262474420603605166125943406596),(1261,1139539361270243502),(1262,32989040255012),(1263,869295895300382880),(1264,1139531116677685405),(1265,9002839869819446263869),(1266,34088551882790),(1267,73753182904656193364131925),(1268,3837377660034230853670),(1269,76473634987712128990462130),(1270,50583239565341),(1271,53332018634781),(1272,53882311630898),(1273,8412616123095850721344),(1274,869299193499615293),(1275,8781695134059420057773),(1276,130857454665901),(1277,76171108339870595209101516),(1278,16845750444),(1279,1053948428026110109),(1280,55531511914569),(1281,810733700538114069),(1282,7121298999747529662621),(1283,869298093920936096),(1284,3726571104149598183449),(1285,8412616116498780954676),(1286,1026930671908069430),(1287,81919790981188),(1288,8634116660276118233255),(1289,382836208453320729),(1290,4058752127206357917734),(1291,1053948428361834670),(1292,990912328638914717),(1293,7379400237759766667285),(1294,9002839869819446468756),(1295,382835108740366361),(1296,1159778963275878535142117317764359790344159238),(1297,756683907134595081),(1298,8486403092793753395252),(1299,864776896871931929),(1300,9297861642867714990100),(1301,14832672853),(1302,35737819201567),(1303,139104731644094),(1304,12818243622),(1305,3691421734),(1306,9261364533069014925476),(1307,382838957232504861),(1308,9999974485),(1309,8412616123096320614464),(1310,68009493773195773224362132),(1311,7084252354570109820981),(1312,139104127295679),(1313,129757943226544),(1314,130857454641328),(1315,70729281746453355025399953),(1316,702608274738061333),(1317,76473192198282221259759776),(1318,106115691282486),(1319,68725181227028),(1320,8523413684433733386406),(1321,120411020517574),(1322,55531042054164),(1323,70729281750956954652770452),(1324,76468284715774289694335017),(1325,869298644079460476),(1326,1053948428361777309),(1327,73752887558569537844977832),(1328,70730462351584870983385245),(1329,1053948428026290336),(1330,9335065929974206242976),(1331,8633945524590595014815),(1332,123709555335328),(1333,35893212823729801220216850032530473104),(1334,9261364506677715837076),(1335,75564874335441879278280861),(1336,126457259827241),(1337,95668787273879),(1338,3837386668332527419400),(1339,1062977069301235887),(1340,6912925769),(1341,846777897163456533),(1342,896273505820680200),(1343,1049465172316979241),(1344,1071983718196297894),(1345,1022420481855627428),(1346,1022418282630906004),(1347,1126035159524974767),(1348,1067476821242126496),(1349,1071982620496699568),(1350,3837283095438514528273),(1351,1108016364714123462),(1352,8449437547608159715461),(1353,144294679154210597108698960016868626284550),(1354,137455463161919),(1355,60480052568102),(1356,463926292258414633),(1357,70730462351584870983368863),(1358,85772108734599),(1359,968380035106078879),(1360,1139539361538744494),(1361,68725181423645),(1362,1135011022027219100),(1363,9076870068535266418886),(1364,16510337196),(1365,74357719484332466704269414),(1366,16509788215),(1367,1108014162871943327),(1368,129757875667113),(1369,1139545958541377694),(1370,122407650373614628820762655),(1371,125357748199508),(1372,123709823844559),(1373,1026930678283706420),(1374,1135032463845720169),(1375,1040457420756091049),(1376,9334921797192333525152),(1377,454896551270432809),(1378,869295894964854944),(1379,12012994615),(1380,9002857885867424759941),(1381,626468390451434468412533047456),(1382,127007351972016),(1383,66498041211120579665887260),(1384,3726656680789190877209),(1385,16980558014),(1386,65893578449967793822720146),(1387,53880163885106),(1388,495452590638030889),(1389,125359158239364),(1390,8449455565305607004329),(1391,105565196656692),(1392,50583239368729),(1393,46731391868947),(1394,4161200147),(1395,74357424381469331744735432),(1396,16980304062),(1397,139095536541757),(1398,106115690315806),(1399,1139544860908814523),(1400,139102650900639),(1401,3837386691973973729321),(1402,127007351972033),(1403,76473671809121789301661864),(1404,126459138875446),(1405,14831755284),(1406,869298093987987615),(1407,1040432680737775752),(1408,22542136057863),(1409,40134926139417),(1410,1139531664151314460),(1411,11732683208822041722910),(1412,68725986992196),(1413,141574414324461043250913283661286479020036),(1414,67076786446391),(1415,468396903785209861),(1416,6174711875),(1417,108312969494662),(1418,127558852673712),(1419,58035376132517817715196052),(1420,486445941273698372),(1421,869298093987979421),(1422,1892542),(1423,9335020885181033152542),(1424,1139539363015073951),(1425,468400752277233669),(1426,9335178529859219923118),(1427,32038895664264827462058000),(1428,990891432146198592),(1429,262472305868950137102397882384),(1430,35736074264596),(1431,16980435159),(1432,8634058124478226407589),(1433,328785314934104084),(1434,3837359656632179695633),(1435,139103321890973),(1436,1139542110049312935),(1437,135251675676831),(1438,3837386676580274069545),(1439,7121289985949593681950),(1440,9335119979764321132676),(1441,4462605530141131035992821026258952),(1442,3691388975),(1443,55531511914573),(1444,123709823361169),(1445,1026940575633997924),(1446,123709823377553),(1447,46731391901721),(1448,869298644079050780),(1449,58337460013472183867310204),(1450,8117432183076997267520),(1451,128655813984433),(1452,8302025742745735504024),(1453,8117432183074782183452),(1454,1139539361538760885),(1455,9261364504478491115668),(1456,2515281263158786803703400460992540),(1457,869298094524858513),(1458,8560262142083443769477),(1459,73752924434039987816964244),(1460,591805464962424588981524570308),(1461,1071984270166999238),(1462,137455463809199),(1463,137455463686303),(1464,68726255427661),(1465,68725181227033),(1466,3837386691975651647561),(1467,574473697957081921931403395206),(1468,56628540227591),(1469,17614360195764928077450771906454241284),(1470,896273505820680260),(1471,12013486178),(1472,15053034108739421585474),(1473,454914145603756037),(1474,138003206561927),(1475,128658364178609),(1476,3837377677628094857224),(1477,8302030241949530955840),(1478,1044961021591658672),(1479,1067410293070250052),(1480,9335160515461180227765),(1481,7785431306752970793092),(1482,9335160515461180276925),(1483,6510272543),(1484,126457260343401),(1485,604184865318294815096062640276),(1486,247610980104290664207699984388),(1487,14831755332),(1488,9003056068993060610221),(1489,9003074085041173471396),(1490,50583239565337),(1491,8117436686677362835496),(1492,1062977070509400240),(1493,454914145604149268),(1494,123709555286176),(1495,123709488177312),(1496,52232909922324),(1497,712771),(1498,46733808017433),(1499,626473225859560463716573192213),(1500,76170443892232989360504848),(1501,869298094323605664),(1502,579414275993158908073238290580),(1503,29139205857305),(1504,436895897662758937),(1505,1556655),(1506,16980418780),(1507,1013416031648350367),(1508,1139544861244358813),(1509,123709823836361),(1510,1139544861244301469),(1511,184665178586120209),(1512,15089819494550180372486),(1513,73752924452054386326446228),(1514,123709823385745),(1515,981897982155882520),(1516,8449455562006065258644),(1517,2048231),(1518,1013430876934512793),(1519,1139534415481462938),(1520,1728702),(1521,8634089656273023344775),(1522,139104798605500),(1523,1695934),(1524,76473782561669116780339374),(1525,29139138748441),(1526,382841706011574301),(1527,382841706145816605),(1528,47832447205383),(1529,8043649699386536173714),(1530,328801260268757000),(1531,3837377684775725768740),(1532,127008962699465),(1533,139104731127967),(1534,9334921797191528063129),(1535,1139540463197888669),(1536,869295894494961817),(1537,70125593649444429728252040),(1538,139104597156028),(1539,9002961468658854166676),(1540,16779108542),(1541,9335097462319832539309),(1542,8449478083853298245780),(1543,1076417492459208774),(1544,16980435134),(1545,1013430876397641885),(1546,4612068860133533720601),(1547,604184865318429934081275101316),(1548,40134322102289),(1549,67076786413621),(1550,1556591),(1551,130305551278212),(1552,8301904132363334844569),(1553,68725986992148),(1554,76170960756910256521871532),(1555,1031430430090764457),(1556,130618134431408136),(1557,65289410611503914898604180),(1558,1035941177416278183),(1559,1139538264174731440),(1560,1139548160047718557),(1561,139101979811997),(1562,59380540940324),(1563,70126110225834137407889544),(1564,126459138875433),(1565,16443564239),(1566,56628540252201),(1567,9335178535360132718612),(1568,1139545961359835295),(1569,9335065932722111774748),(1570,139102919237789),(1571,139101979844796),(1572,1013430876800024728),(1573,33539064520742),(1574,4058752127208774099017),(1575,2072807),(1576,9335160520961087512676),(1577,1630295),(1578,14462679751585358790686),(1579,262472306053458110236139733022),(1580,120410953269398),(1581,563005484866117705),(1582,170158797759864815615706548080821821030404),(1583,3691298835),(1584,163423802254450952530827460612),(1585,10773348927599706152964),(1586,831924723608170158329017245737),(1587,72240106916522971331068040),(1588,711654512695975969),(1589,981897982155816976),(1590,118211594469526),(1591,123708816752797),(1593,7969961824273598365831),(1594,118761685328007),(1596,252563344724350999821138575364),(1597,35736208482312),(1598,9298059812248247607377),(1599,2150158272886700134584118252052486),(1600,2028404386586195586886435954900998),(1601,1008926177124515936),(1602,262470492037476332790507159556),(1604,7121298999746992775313),(1605,495453140528062502),(1606,16980492503),(1607,69518842933491073288577048),(1608,702645108310474773),(1609,76473561164705936614850716),(1610,454892702778335252),(1611,702607724915138581),(1612,85765463941141),(1614,7969961801733610045575),(1615,2028486098790218399601680219283477),(1616,35736208482324),(1617,119687567288493311217205314),(1618,70125593649443327263703127),(1619,65289521431600288649969817),(1620,70124486754712069675884677),(1621,123709554950237),(1622,1949759),(1623,9076870067985174806567),(1624,3837251556495415607313),(1625,9076870067985376362662),(1626,2150187984958800258232302042628102),(1627,105181121531399714988720156),(1628,1008926177124515965),(1629,65894464024312463240667261),(1630,3837386668332997222408),(1631,463904850171043881),(1632,828761848245551165),(1633,56629010030633),(1634,17044108091400),(1635,108308070047764),(1636,9194119188),(1637,137454927274174),(1638,604186074354943536044875022504),(1639,9002826357370357186621),(1640,11207688247),(1641,1139510217969942556),(1644,3837242545447534395399),(1645,468429893160902701),(1646,16779165911),(1648,69218899284733457847222408),(1649,9500875786090858470990399611101419866932400668676),(1651,90713736257586),(1652,32989308690468),(1653,105010273116201),(1654,34088820334630),(1655,463906499438387231),(1656,463926292795170823),(1659,851216067862069280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1969571,get4 s1969571 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1969571 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ba638cbd50fc1 0x31c263bc60f0c1a 0xfb42394c7192fa 0xcac0eb831c990f) (w 0x33563fc889d1937 0x2b0266bc2c70e61 0xc32560c32b03ae 0x92266fc1e906ba)) (q (w 0xfc45854ce5850a 0x17f45124b0b8042 0x33ce2dd85b70b32 0x144426e85fd08ad) (w 0x7bc146881e99eb 0x21f45758894851b 0x10444a5487d89de 0x2c40324895887e))) (q (q (w 0x864392894a8163 0x283210cc2450e62 0x16645b54aeb978a 0xff267cc5f10c76) (w 0x1e243a0875f081a 0x1d7e24885450f0a 0x1034208876f0ee9 0x1d6c20b85968f0b)) (q (w 0x19bc3c283fd0eba 0x1e26248875f0d6a 0x10343c2876f0d49 0x33f65e2889e99f7) (w 0x33fe40c83871121 0x340629f85330ee5 0x20a2166c2cd19ad 0x208266bc90b0aa6)))) (q (q (q (w 0x16da681c8e50aa6 0x23ba682c6230bfa 0x154c5e24d0799ea 0x310e62188b29a13) (w 0xb3415180650489 0x342e00286e90e62 0x22b2674c35919d1 0x22cc3fd88b519ea)) (q (w 0x225c67a889e9a1b 0x2c2a67ac7f9113a 0x21da585c411087e 0x1b8266ac8a719aa) (w 0xd6c35e47cd8f9a 0x25a43a2435b8d42 0x22cc3fd88ad116e 0x32de2318cb68e8b))) (q (q (w 0x90a058c0b1048d 0x343e00289a51a16 0x27c2058c0050161 0x7bc2488a930eea) (w 0x31dc4c084f109e6 0x1122688c41105de 0x1cc2689c9e50476 0x2e7268ac243042a)) (q (w 0x345e27884f30922 0x23b268cc21d0649 0x1e7a476c463196e 0x347628f8d1b8676) (w 0x144e45985130ff5 0x22cc40d88bd0aa6 0x1a4436185ba9a3f 0x342e6858d149a43))))) (q (q (q (q (w 0x348e07781ed1301 0xd741aa82c51a29 0x27921aac2ef060e 0xd046894d158476) (w 0x147c2a2879f091a 0x147e076878d09da 0x8544f282a5048d 0xfb423986a303c2)) (q (w 0x7a428f84ef087e 0x92228fc40d05de 0xdbc2778283087e 0x147c183833b1a3a) (w 0x13ba141c0ed05de 0xa0c680869f190e 0xbbc63b8c9f0cde 0x23b2141c40d0e92))) (q (q (w 0x26a19dc6f10f1a 0xa94398409b855a 0x24544a9884686df 0x2fec424440d81e6) (w 0x348433e859913b6 0x1a443c0862319e6 0x18e456c451f81e6 0x151637887bd18f2)) (q (w 0xc8434fc3410cdd 0x1d26594888a8d47 0x312c190833f02d1 0x19405582cd05ea) (w 0x125463c8ce3043a 0x1ba42768b9d08c6 0x2f1445a40ab800a 0x2b5c1844169917a)))) (q (q (q (w 0x1e1454982f319f6 0x31dc17788a2867f 0x1a9c67f878091db 0x266c0b44ad7913e) (w 0x30c440b4b2992da 0x1bc43d7828c9863 0x20d2146c3f905e6 0xc4a3d7c889114a)) (q (w 0xcac5a948a58656 0x312e2978cfc96a7 0x1fbc47784c304f5 0x9ee5ea897d0b1a) (w 0x229a19fc413067d 0x321e278852f19fa 0x338e48785531059 0x33ce1f684131525))) (q (q (w 0x2aa44ea83431319 0x34142d982950cfa 0x1e0431186910bfa 0x13f24c6c0f30d4e) (w 0x341606e856b19e6 0x19bc39183031129 0x327c20985210dce 0x263468184fd19e6)) (q (w 0xfac06e80ef000a 0x227c5e280ed19c6 0x33cc67c891c9a27 0x225c27e8a790816) (w 0x227c1f58005131a 0x312c2778d130ac2 0x14445d64d1381ba 0x321c68988a6975b)))))) (q (q (q (q (q (w 0x1e2c65b4d1389f6 0x1e9c1af87ad0aca 0x337c186841b0c42 0x7bc278881f1762) (w 0x1aee2a986ba8f17 0x1aec3d6c1c11025 0x337e44b889d175a 0x336627e803919b1)) (q (w 0x15b42b5847317a2 0x347466f87f89a3b 0x7bc00283f107ea 0x7bc42c887d01da) (w 0x33c462788a099bf 0xfd46518d1d8dd2 0x337c0f7885910fa 0x229c06e80ef000a))) (q (q (w 0x1427d878b10fb 0x340a3c5cd1300a6 0x2b5a66fccd7131a 0x2b5e64388a701da) (w 0x340e3f883dd1011 0x13cc185841b0519 0x336443e81ef09e2 0x13ec3c58ad703de)) (q (w 0x201a146c053000a 0xbcc378478b9a06 0xc2c1fc8b8110fb 0x7bc27884f3103e) (w 0x343a40fc00511b2 0x1d7c27e4ad785e2 0x12d42e687748ebf 0x344423982150cde)))) (q (q (q (w 0x345c37881e10f3a 0x58c06180090dde 0x2fc463b8d2306ae 0x124417783091762) (w 0x26040f484f109e6 0x1d7419f84fc8013 0x1244004875f0aca 0x348c27884f31762)) (q (w 0x111a004c2ef18ee 0x12b419d839b1a2a 0x1e6c2b7879f0962 0x3464243866f0a42) (w 0x3b463b88c906aa 0x37437486ef17a2 0x141778bf10012 0x87463c433f9a46))) (q (q (w 0x1e7627e83250ebf 0x374177856d1a0a 0x173415786389703 0x327c3ba821d197e) (w 0x119c29089110cde 0x1ef41778c7708da 0x19bc1a0879e9a07 0xbbc4f285cd090e)) (q (w 0xc1c68d866e8683 0xd0410e823b090e 0x12b425a833b088e 0x1e6c177856f0962) (w 0x17341cc8c1c8477 0x327c3ba821d197e 0x119c29089110cde 0x2f44076823b08da))))) (q (q (q (q (w 0x31dc5c080dd0dde 0x1d7a11dc00505de 0xbbc27e83250506 0x32dc06e86e917a2) (w 0x3b419f823b09de 0x13ec0048bd10f1a 0xa341778bf11a46 0xfb43ce423b800a)) (q (w 0x1594651853109de 0x3745e886e90476 0x348c27d80050012 0xa341778bf118ee) (w 0x20ac2a9890c8013 0x1b4c33886970d92 0x2f443e6423b8d4e 0x14c45a34283800a))) (q (q (w 0xd5414185651946 0x3745e886ef0dd2 0x2fc400481ef1302 0xa341778d2318ee) (w 0x13f2004c4fb000a 0x2e7445182839526 0x13f2146c00505e6 0x31dc184833b8f12)) (q (w 0x14e4551828d067f 0x13cc5d884f10a7e 0xb1c264428d800a 0x1df410b8447048e) (w 0x1d0c4c5841300ae 0xbc445188d90eba 0xcfc66c81e9000a 0x14fc29c8aa3051a)))) (q (q (q (w 0x142798bb109e2 0x228c10c8144842f 0x19b417883670546 0xc2c18682450492) (w 0x85c00081ed003a 0x13c42798bb10a7e 0x225427e4145800a 0x13b435e8493173a)) (q (w 0x1b9c39183010cd6 0x374077830319b2 0x236468041ed800a 0x3740778cd90dd2) (w 0x13bc4518217800a 0x7b60a2830303da 0x33cc64f85210cdd 0x31dc06e800509fa))) (q (q (w 0x19f431385ba8433 0x1b543678a4d0ce2 0x34344d285c90c6e 0xa36002840b18f2) (w 0x22b4151c9b91759 0xc063fd881b1166 0x1a5c2cc863b1965 0x1a8414684fc867f)) (q (w 0xc1435e869d0cd2 0xa3644f81e703d2 0x343c1a0c41d09f9 0xa34183835906ce) (w 0xff423184930db6 0x1d8c3b686dd0432 0x374077800517a2 0x13b41f581ed18ee))))))) (q (q (q (q (q (q (w 0x2bb44484219828a 0x16ec33886730da6 0x19bc35e85930c32 0x3152146c56b0a42) (w 0x3bc3ae87431a0a 0xd5663b800511b2 0x206444e82a3112d 0xa341aa83ed0ff2)) (q (w 0x79c1f58aa3113e 0x86466c83050dba 0x240a281ed09da 0x2436d805309f6) (w 0x145e886108433 0x104c02b8444851b 0xa940db818280af 0x1a844c58143058e))) (q (q (w 0xec12381e50cde 0x13f401c803d0832 0x1423987150e1a 0x1d0c3c8856f18ee) (w 0x14e463b80051a02 0x1b7446c853f0a3a 0x14fc10b81e9051a 0x31dc10c84ef0a3a)) (q (w 0x14c0a280dd03da 0xee0048aa309f6 0x30d4337861d15ad 0x148427e8c790b2a) (w 0x85c1468a0108da 0x336440f80ef01ba 0xec0f78b7110b2 0x2427d8053000a)))) (q (q (q (w 0xc2429c833a8077 0x2a8c27884f31762 0x50e1778c771a46 0x2c20a2c21d0b99) (w 0x78410a89e5054a 0x1bec17781e90112 0xc1a0f0c0050dc6 0x19bc35081e10d6a)) (q (w 0x1b740d98145090e 0x12dc25a856d0882 0x14fc68084b1095a 0x31dc551853909da) (w 0x1b8c38786e917a2 0xbbc5f8814301ba 0x340a0f0cd23000a 0x2f4469180dd0dde))) (q (q (w 0x7b61778bf10286 0x23643cd86db0add 0x7842778b8103da 0x14c002814317a2) (w 0x31dc691800909f6 0x50e01d82ef17e2 0x8544f482a513c9 0xd641b386ef0e6a)) (q (w 0x7bc4c0830701ba 0x348c63b8bf10286 0x14004803b05de 0x29e421f82268013) (w 0x3124403403b89fa 0x46e38f811a8287 0x244c459894f1109 0x4fe09f80c283c3))))) (q (q (q (q (w 0x1d740f6c41309f9 0x1e0a10bc00111b2 0x15d427842198a5e 0xa8e297896c844f) (w 0x318c27e8419105d 0x3ac29a8cd900ae 0x2d8438f876701b6 0x15e276876f0e86)) (q (w 0x15242a7829309bd 0xb1e079888512da 0x15ac2b682171909 0x1c7c394803a860b) (w 0x2ad410b875d0077 0xcee2b5856d0042 0xd5644f898d112d 0xd52222c4bd0cb9))) (q (q (w 0x14451833b07da 0x312c27783eb114e 0x2c2c27e4493914e 0x19f462044c9800a) (w 0x132466c81e71a42 0xd5441b838b0f02 0x36c44f83eb0d4e 0x229c43b8cfd05f2)) (q (w 0x13245ce42f981e6 0x13bc24982f886ab 0xea17cc8a71896 0x841f682170ede) (w 0x84002875d000a 0x124e0e08bac8077 0x16ca2e4c8131042 0x2eb444b45cd8d06)))) (q (q (q (w 0x1ad606d85348c23 0x321c00482f909f5 0xbdc5498cb485f3 0x28b446484fd043a) (w 0xa8c27846fb8ada 0xc1417b813e8e1f 0x1d7e31b81448e3f 0x1d8e48e833f122d)) (q (w 0x84c10d821d0df6 0x13cc2488bb1145a 0x288420e477d89e2 0x1c7c3b3800307e6) (w 0x1d2410b8b610e86 0x2ec42b684fd0efa 0x13c427984910a5e 0x1a5c32489d48007))) (q (q (w 0x10323a1c9db0e3f 0x1b24362829b135a 0x16ca3bec6930d4e 0x5143be47838be2) (w 0x245a3c4c4b1096a 0x1e263c48c57178a 0x253c4a18743116d 0x9123a1c0f30d26)) (q (w 0x317c3788023003a 0x2ec43c4870e8f3b 0x13c427984910a5e 0x9ea387c0050006) (w 0x7044918c570962 0x204413dc913109e 0x14bc24880030e1e 0x1427884f31762)))))) (q (q (q (q (q (w 0x221c19f88888007 0x846798c788e1f 0x14bc35a8b048f13 0x1c3c3b1878909de) (w 0x2b94109821b043a 0x13f4002839f145a 0x21fc06d8cf28ec7 0x2f741c38511102e)) (q (w 0x17ca3e6c88b0d92 0x21fc288858f0996 0x152440b80db19e6 0x222c3e6854f0aa6) (w 0xe1c40b45f381e6 0x14bc02b86c90a82 0x1a4435385f309de 0x222c44388791366))) (q (q (w 0x17ce00288850fee 0x30457283a319f5 0x15ac2b683050eba 0xf4a3e6c02109fa) (w 0x3cc19581d714ae 0xa64340870a903f 0xcac4b58313062e 0x1a4c68687b50702)) (q (w 0x1a04569489581e6 0xe041958927062e 0x201c48588b3069a 0x22524d2c0f30d26) (w 0x102c00287cd07da 0x15ac3b184fd0be6 0xfac00180d10ada 0x203464d88b8912b)))) (q (q (q (w 0x253c2a0871c93d3 0x2254277852f00ae 0x1d8c2f989a513d2 0x15b400180d1000a) (w 0x24822f9c4fd0ad6 0x1c76109821d067e 0xfb46834763945a 0x13f420583eb0f9a)) (q (w 0x207a3e6c91b1246 0x13bc02b854116a2 0x244c3b188bd0f9a 0x248c44788111236) (w 0x142b6856b0be6 0xb1a02bc00301a2 0x17ce21d8a250d2e 0x86c3b1c0390b11))) (q (q (w 0x24445ce87210f9b 0x8444580050be6 0x25b42a9881701b6 0x119c27e8003110a) (w 0x86c3b184fc8be7 0x15ba3b1c7190dce 0x36c3b187910be6 0x15c4b68553102e)) (q (w 0x140018021110a 0x17cc25484de8be7 0x22144b6854f0a92 0x14c27d82f901e6) (w 0xa8c27744df8012 0x1df2151c00909be 0x87420e44df94f2 0x1d6c3e6879d0eca))))) (q (q (q (q (w 0x11c448883fd0e42 0x79c28f45f388ce 0x1cd4124827f081a 0x162417a8215058a) (w 0x1bbc24387170cde 0xfac00286f10dc6 0x3022124c6a70042 0x36c572882b0732)) (q (w 0x1a9c4e384df0492 0x92621f8a790826 0x2114486838b12a5 0x142f98a790492) (w 0x3cc29084710042 0x19b442b86d48493 0x8740a285cb0c6e 0x13ec12484fc89bf))) (q (q (w 0xfb420e42498012 0x13f463b821d18ae 0x1dac00380c118be 0x15bc3c887950ec6) (w 0x2427d80050492 0x15c00188d90042 0x14c27d800905f2 0xe7440e42498546)) (q (w 0x87419283270cda 0x15bc3ca87a50efa 0x13f428e852f0962 0xbe4124805709de) (w 0xa8c02984fb0012 0xa8e109833e8493 0x10fc37187170b12 0x1e442b785f30826)))) (q (q (q (w 0x317a28fc91b0ec6 0xa8e48d851f0546 0x29e462f85f30679 0x248428fc21d0832) (w 0x15c00284fd0546 0xbe400180210492 0x236402984fb0012 0x2a3447742a389f6)) (q (w 0x9ec2468bb912fa 0xa8c277852f0a3a 0x2044489884f0382 0xbe402b80050492) (w 0x92602984fb0012 0xcfc4058c9b116d 0x9fc38789a5081a 0xbd410982150e62))) (q (q (w 0x121c38b866f0b12 0x10fc37886e90dc6 0x11c429085f30826 0x143b187910ade) (w 0x1a5c1de88888547 0x2b941cc8ad30476 0x34401082a301b6 0x8ee01080050a3e)) (q (w 0x13f2151c7af10f1 0x1e0a11dc8d90476 0x24dc348840d8b32 0x249a28fc8871112) (w 0x3cc13e472181e6 0xeb607983ac84fb 0x18d23b2c0f30ef1 0x3cc1c7463581e6)))))))) (q (q (q (q (q (q (q (w 0xdde0798376871f 0x29723bcc0f3142d 0x3cc525477d81e6 0x1e9607989fa8f07) (w 0x254a3d7c0f314cd 0x3cc4d5481d81e6 0x22560798a9a90af 0x276a493c0f31541)) (q (w 0x3cc557495381e6 0x26960798a4692fb 0x2b2a007c0f3001d 0x3cc16c49ab81e6) (w 0x4e079801285b3 0x2c8200ac0f30029 0x3cc4de49db81e6 0x27a60798b24937b))) (q (q (w 0x295a385c0f30e15 0x3cc5c849fb81e6 0x291e0798b56942f 0x2d72525c0f314c5) (w 0x3cc5c34a4d81e6 0x256079809494af 0x27fa52ec0f31779 0x3cc5f449ff81e6)) (q (w 0x25d6079897494c7 0x1362533c0f317c5 0x3cc59844d981e6 0x2a6e0798c249527) (w 0x2842530c0f314c1 0x3cc5ca4a1181e6 0xb341408b2681e7 0x20bc17a871b168a)))) (q (q (q (w 0x33cc5f88cd90f9a 0x843b187670f12 0x13bc2978b288f9b 0x92402b823b0d4e) (w 0x2435882f90006 0x8ee11b807509f6 0x13f2351c2f50d45 0xbe400280090f9a)) (q (w 0x8ec2b085650d62 0x1e0a550c23709f6 0x212c45c832b037e 0x1d4550880d122e) (w 0x8dc27d823b0ace 0x2a86583866e9097 0x1d9c3b683e10eae 0x1e1434f8cfa8edb))) (q (q (w 0x8543b6841d07da 0x317c57284fd18ee 0xa8c42580070182 0x1ac417c80050012) (w 0x8ec2b085650ace 0xc823b6c23709f6 0x172c31c866d055e 0x2c2190c21d028a)) (q (w 0xc8405583270136 0xfb424a80650356 0x15942b384730916 0x318427d823b0ac2) (w 0x1d8c37f879d0f7a 0x1bd437187170b12 0x2403a800518be 0x1ac417c8021043a))))) (q (q (q (q (w 0x28840a24065846e 0x1bd403284690c16 0x143b6821d18be 0x19611b86b105f2) (w 0x26e358894f16b5 0x6ae62f8b0f01e1 0xc8610e809b0545 0x1d243a087030356)) (q (w 0x13bc297853b0a6e 0x1d4002800900ca 0x15942b386b105f2 0x8dc27d823b0ac2) (w 0x14c4190879c80cb 0x14ec29b8749042e 0x19427884f30a5e 0x1ac417c80050012))) (q (q (w 0x8ec2b085650ace 0x2472032c23709f6 0x1b7c0324321989e 0x2a8457240658476) (w 0x1e7437882150182 0x292a11dc7570042 0x22f4427832b037e 0x2436d888f1022)) (q (w 0x13ec2b3806500ea 0x46c3374531846e 0xff43ad87610b2e 0x3364003802103da) (w 0x183c290803a8237 0x2427d88d90236 0x10fc395411b846e 0x132406084fd0cde)))) (q (q (q (w 0x10fe01082370012 0x3043ad85970cdd 0x148421f8c5d07fa 0x1400484fb0076) (w 0x46c010823705f2 0xee45184fb11b2 0x46e66c8c631099 0x1e5438c876b0682)) (q (w 0x119c1f6856f0f22 0x2427d803b08c6 0x60a01dc021046e 0x1fe20b0c16102ca) (w 0x1de418983fd8656 0x13f42058cf4887f 0x228c01d833b07da 0x14c427d800507d6))) (q (q (w 0xee11b80750012 0x132638188d90e81 0x1c00080f11146 0x12c462b4001800a) (w 0x172e002859789fa 0x26cc14446ff9146 0x3043a642898fee 0x252a381c00518c2)) (q (w 0x7943818019003e 0x15b44518d010e4a 0x147429f80010dfe 0xbe401d84ef0a86) (w 0x13ec03a80050012 0x17ca000c531046e 0x13ec10b84fd0826 0xee11b80050012)))))) (q (q (q (q (q (w 0xdac35e828b19c9 0x1ac2c482150e6a 0x148433782f509fa 0x1bbc24384730e2e) (w 0x13ec01d86f10dc6 0x236411b80050012 0x13b400084fb01b6 0x187c35e406b8042)) (q (w 0x1eac1d38267066e 0x19bc24381e50eae 0x2b9410a8c570a42 0xec63080c118be) (w 0x13ec03584fd0962 0x8dc03a80050012 0x8427680010a62 0x1af41a9881e8077))) (q (q (w 0x2034445890f1172 0x1d401d86090c1e 0x14c406882370012 0x192452d403b89da) (w 0x1ae1d886d507a6 0x2484427893d0656 0x223c4088267917a 0x8dc03a80090076)) (q (w 0x8ea01dc53100ca 0x1c641f0876b0236 0x15bc3c887950f36 0x118c23383ed0042) (w 0x1400484fb0076 0xee0008531046e 0x243208dcc09116d 0x1de2243c90b067e)))) (q (q (q (w 0x75c40f83d7056a 0x1a5c405861f8656 0x121e24386d5155a 0xe6434e811b0e1e) (w 0x317c572866f0426 0x2ad418287750182 0x14c401080d1000a 0x8dc03a84fb0012)) (q (w 0x278a08dc0010076 0x1af419582ed0d2a 0x222c63b89171172 0x1bfe304860f101a) (w 0x1d9c24383e10cdd 0x2b9420e82130732 0x1f3400380c118be 0x1d142b5856d000a))) (q (q (w 0x15c37f811b07da 0x102c06884ed09f6 0xfac000803b09fa 0x8dc03a80090a62) (w 0x317c109870e8237 0x13f437f87cd0236 0xec2b6856b00ae 0x1400484fb09da)) (q (w 0x14c4068823700ea 0x99c447403b8002 0x315c2a0853f087a 0x13ec03a851d000a) (w 0x14c403282370012 0x13ec46c803b09de 0x99e19f88b68237 0xe6424343e1916a))))) (q (q (q (q (w 0x3440608ae50cde 0x121e3508b0c883b 0x645918c650891 0x1c3c20e83e08d43) (w 0x121c39a86a101e2 0x84c10d8215196a 0x1c1c0f2877b0356 0x14fc6808ab50e82)) (q (w 0x15b402b84fd0a86 0x1d400280090236 0xec277851d0a62 0x611b84fb0002) (w 0x1a542a1859b1059 0x248c45c811b85da 0x20344458c77122e 0x1d401d84ef0002))) (q (q (w 0x603282370012 0xee0f382c30485 0x1b540f386551735 0xf5c34a82c30486) (w 0x8dc03a83fd113e 0xd520d5c94715da 0x1400481ab043e 0x3ac06d80d1046e)) (q (w 0x6ae2a184ef07d6 0x1fe20f2c6f50dcd 0x13ec2b784670356 0x36c07581e50f22) (w 0x6ae11b8075000a 0x251c40381c70fe5 0x40d5889083cb 0x21dc27d88d90a62)))) (q (q (q (w 0x18420d5c2370012 0x22443fc889d03ae 0x6ac19d83ed043f 0x13ec03a80050012) (w 0x150c2778531046e 0x7240eb88268357 0x27ec30f86d48677 0x22743fc833b06ab)) (q (w 0x6ac43b889107fa 0x34411b800900ea 0x17cc2b741ab8a62 0x14c426f84b10822) (w 0x13bc27d87630f22 0x145878c610a86 0x1bd411b800900ea 0x6ac000821d18be))) (q (q (w 0x60405580b087c3 0x13f4245849502fa 0x13ec182832714f2 0x1d40028b0f18c2) (w 0x317c37a82370012 0x150c27783e1043a 0x317c37a8b0f18c2 0x1400481ab043a)) (q (w 0x2ae000823700ea 0x245c45c811b0dfd 0x2ac406888b18ee 0x34411b800900ea) (w 0x144453c88ee8157 0x1c5c2c48051027a 0x317c58786f50dc6 0x15c49e821d0656))))))) (q (q (q (q (q (q (w 0x223c40888bd1226 0x429880ab05f2 0x1400484fb01a2 0x6032823700ea) (w 0x13ec5d888b90b95 0x427885390a7e 0x99a02bc065117a 0x11cc3ce8213043a)) (q (w 0x85c45a80570ada 0x19445e84f10a7e 0x45d884f31172 0x15e00284fb1122) (w 0x293c2978acf0ff1 0x8dc004807509e2 0x2ae0008c2300ae 0xcac611833b1495))) (q (q (w 0x46e0008a4f00ae 0xbdc061817f15c9 0x1fc40e8814282ff 0x1d427b811b100e) (w 0x293c6118057046e 0x15e00084f10a5e 0x13ea08dc00f0ffd 0x8dc004888b0b96)) (q (w 0x6040bf83048303 0x162c288887f07e6 0x22143fb888b1366 0x2ec4297853f00ae) (w 0x308c05584f109e6 0x13ec03a80050012 0xa02bc001046e 0x13ec02b82f9044e)))) (q (q (q (w 0x411b80750012 0xe1ce87348003 0x92202bc6dd0001 0x41dc805701fe) (w 0x20ba000c23700ca 0x33c40b084fd054a 0x262c3b486e9012e 0x2eb202bc77318ae)) (q (w 0x1963fb8a0b1366 0x436d8a01043d 0xdb204bc23700ea 0x1f7441340ab99b6) (w 0x58640388851166 0x2660db80990305 0x2620bfc43f1121 0x5fc1508643195a))) (q (q (w 0x26e440c40998512 0x130c2c3858d0a2e 0x1c5421d8099151a 0x1cbc65a8c570e02) (w 0x1c05f84fd0962 0x13ec28e800509ee 0x169c2ca80d10a7e 0x13b435b85af03ce)) (q (w 0x14bc29c854302c2 0x24000859d012e 0x3c204cc23700ea 0x1cdc04c80bf8992) (w 0x13ec28e80050d6e 0x404b85430a7e 0x26611b80750012 0x1fe20bfc37f07a5))))) (q (q (q (q (w 0x58403283011176 0x150c04c84f307e2 0x167404b852f0a72 0x411b80750012) (w 0xc4c0f38858812f 0x25a04cc0fb06fe 0x18443fc40979146 0x25e36e80968303)) (q (w 0xe9c2cf83370d79 0x15ac29087570476 0x85410e8cb50e5e 0x140038c5f15ca) (w 0x13bc50084f116e2 0x13ec2588001012e 0x7ac1b782468307 0x336401c82f5064e))) (q (q (w 0x31843838bf10436 0xfe427e818301e2 0x1400484f109de 0x404b823700ea) (w 0x262c1d18c568307 0x6ac0f588528357 0x8742588cb507e2 0x317c57284fd042a)) (q (w 0x25c5b88005000e 0x13ec28e85390002 0x1fcc40e880a836f 0x87e3ee85c8842f) (w 0x19418081e50286 0x33643748d010ada 0x58427d800509ee 0x242ce85390a5e)))) (q (q (q (w 0x60c0db823700ea 0x89e00083f107f2 0x1f3c032821f0601 0x8540d980b1059a) (w 0x22425684b70ada 0x1bf43898d010e62 0x2dc427d80050dd2 0x167429c852f02c2)) (q (w 0x6dc11b80750012 0x7ac1f883f90306 0x411385a1090e 0xe9462b4089812e) (w 0x13f419384b10356 0x89c0f580890436 0x404b8b71000a 0x13ec0c1851d0a72))) (q (q (w 0x13ec0d583228113 0x404b8b71000a 0x3184587821511b2 0x16ac66c861d0cda) (w 0x1d400280090b5e 0x8dc27d851d0a72 0x2242798183036e 0x2fa0b0c001012e)) (q (w 0x2242798161003e 0x13ec0c1851d036e 0x8dc03a80050012 0x342a044c00116e2) (w 0x1ba42cf861d090e 0x1ba468540bf800a 0xdac35e4161800a 0xd6c2d481610cd2)))))) (q (q (q (q (q (w 0x2c205fccd9017e 0x8545a28327055a 0x1af40b28167098e 0x1dfc2d287730a42) (w 0x1cc427d8b711946 0x168424380050dd2 0x36c07580bf03d6 0x150c50084ef149e)) (q (w 0x411b80750112 0x2c627d88d9012e 0x2d1402b856b0ea9 0xe435e82470db6) (w 0x13f4193866b0962 0x121c0588bf10436 0x2fc0f585a10b4a 0x280427780db01d6))) (q (q (w 0x13ec0448543149e 0x2dc411b8075000a 0x330202bc001012e 0x150c52786bd01a2) (w 0xcac0f38099105a 0x203444588b910b2 0x1d402b86090c1e 0x1b7400082370012)) (q (w 0x21dc1de8af680af 0x224457688a715a6 0x159c3da88770656 0x335444840899122) (w 0x34406d8089012f 0x13ec03a800909e2 0x402b859d046e 0x79c1c083128113)))) (q (q (q (w 0x21dc66c889107fa 0x1465188a70dd2 0xfe41fa8089012e 0x8dc03a800909f6) (w 0x13c406880570002 0x1e3c1a0408989de 0xa9439a4097800e 0xbd419381eb105e)) (q (w 0x86c66c8cf109fa 0x1da404b86e917e2 0x15942b08ca30ede 0x2d4419583d2812f) (w 0x2c6151888e8133 0x347c21e81e50132 0xe642588cb50ad6 0x2b9406d84fd043a))) (q (q (w 0x266002800718be 0x87435180af064d 0x2482057c59515b2 0xcac4d5884f00d6) (w 0x1ae05887b503ca 0x153c0e0855f013d 0x22cc41c89690a92 0x1fec45e851313e6)) (q (w 0x167411b80af00d6 0x15b42b5877280d7 0xfd4002875300d6 0x15ac3a8806a815f) (w 0x20bc15281ab0e5a 0xbd419381eb0962 0x86c66c8cf109fa 0x2bc3b486e917e2))))) (q (q (q (q (w 0x141fc80970132 0x13c450084ef07ea 0x2402b80890002 0x1ae11b807509f6) (w 0x8dc00480570432 0x13ec2ba806a8113 0x104c35a84f2812f 0x13f428888ef0dae)) (q (w 0x3e413d856d0b16 0x14018832b0a82 0x427d851d0b3a 0x78403a87b503ae) (w 0x15c035852f012e 0xa22018c2370012 0x130c43f8a0b151a 0xc45ee858d0a22))) (q (q (w 0x167403a87b503ae 0x14bc04b81e10002 0x8dc004805700d6 0x151c0f8878e8063) (w 0x142ca8a9919e2 0x1d0c45e40978002 0x15c004803110f2 0x147404480970a5e)) (q (w 0xc611b84fb00d6 0x15c453406b8dbe 0x3c00a87c28113 0x270c2af8a670133) (w 0x153c28888370382 0x1fe428889490a92 0x3472057c89d112e 0x13c40358cd301b6)))) (q (q (q (w 0xfd42b6877307f2 0x13ec2b5800109de 0x1ac03a80af000a 0x22400082371402) (w 0x2be11b800910ee 0x7040c083f10881 0x315c41b84b1095a 0x14444a440b1800a)) (q (w 0x22842ca85a7141a 0x2c40bd8ab30d2e 0x150436283790c32 0x167466986a71286) (w 0x1a4c28e852f0772 0xc40008089113a 0x13ec03580af0ff2 0x2222044c23700ea))) (q (q (w 0x22443b40af8c76 0x28b2044c2370012 0x25c62b8cb50436 0x2804044806b000a) (w 0x401884ef07ea 0x1efa058c4fb0962 0x299c00780bf802a 0x213c4e184d30996)) (q (w 0x13ec058851b0ad6 0x450088ef0a22 0x244c11b80751022 0x3e627e806b00ae) (w 0xe741cd826f0f29 0x19b446483230ade 0x2d8420d854703d6 0xc402b8001000a))))))))) (q (q (q (q (q (q (q (q (w 0x13ec28e808900d6 0x118c2b6827a82c3 0x19b40f886e882cb 0x28b44648ae50436) (w 0x150413d8773073e 0x14bc28e816502c2 0x1427d881101f2 0xc402b800100ea)) (q (w 0x3e6044806b046e 0x22404b8c4f1015 0x59611b807501f2 0x1b5434b8637191d) (w 0x1cec58b416795a6 0xed41d9895304fa 0x5942b587f302ce 0x2403a87f70d26))) (q (q (w 0x2241dc800109f6 0xc427880d101f2 0xe2c40e4165846e 0x2c427e4181908a) (w 0x33c462f8c608163 0x27520c1c005043a 0x6de34b81b38c8e 0x15546418183121a)) (q (w 0x60e44288271362 0xa84678854509bd 0x7c640e8953121a 0x866002838b129a) (w 0x12941c581f112d5 0x57c06d82190ab2 0x146c2b588450306 0x221434980b108da)))) (q (q (q (w 0x13ec03a80050012 0x13c407c808900d6 0x8dc27783f91402 0x4c3e241838002) (w 0xc9a0f8c00f002a 0x87e31b8219995a 0x23a2113cad9043a 0x8ee0e08c4f175a)) (q (w 0x89c11d8c4f1091 0x450080f90112 0x2c20b2c18302ca 0x2c627d81650ad6) (w 0x150429a86fb09e5 0x28b40b08ae50436 0xc4002856d073e 0x13ec058851d0112))) (q (q (w 0x22140c0890c82c3 0x59c1da897c82cb 0x202c3f989290d2e 0xed44a941678fee) (w 0x7042c6864f0daa 0x1a9c34986c51286 0x212434b8ab28303 0x1a4c4a183790302)) (q (w 0x5940b383b90303 0x147404b816100d6 0x22407c80b10a5e 0x2427d80010062) (w 0x2222018c23700ea 0x147404b8031189e 0x13ec00480f90162 0x228a004c089046e))))) (q (q (q (q (w 0x182c000832115b2 0x602b80091246 0x2600080530fe9 0x35c1fa88fb08e5) (w 0x2e0c27884ef1622 0x13f401c85788063 0x35c1fa87730dd2 0x14e5c184f109de)) (q (w 0x14c02bc6db1021 0x14e2b28561000a 0x6f419483b102fd 0x2bb4399817e80d7) (w 0x38c40c88910652 0x14c00487f909e2 0xf4c1b8897480eb 0x7941d8808987ae))) (q (q (w 0x25e4b387fb0fe6 0x213c489806b1061 0x1cd418f874a80d7 0x2ac35e861d13b2) (w 0x1b8c37782f50e8e 0x142ca84190cde 0x6541cc80888157 0x241c01e8121064e)) (q (w 0xca403580ab101e 0x13f45c1800505fe 0xfd427880d701c6 0x31bc04f408989de) (w 0x206c30181bd0902 0x22441c88b3115a 0x13c40718a010b3a 0x1ae03588bc8113)))) (q (q (q (w 0x315c28d85210111 0x13bc27e83f50962 0x14c03a8005012e 0x1ba2029c0090002) (w 0x13f407580db0832 0x145b884f10ee6 0x29143568bd680eb 0x17e431d84810d9e)) (q (w 0x1fc403a880b0d2e 0x16741728a4b03a2 0x1fec40380091022 0x2eea03ac00112ce) (w 0x2062044c37f03a2 0x1d444e808915c2 0xc41fb40978012 0x2242058cbb31402))) (q (q (w 0x159c03a80b1012e 0x14e029856b0ada 0x14c02b84431341 0x25e5f88c7e80eb) (w 0x2c2461182ef07ea 0x3e600288110fee 0x26840b0c0e90775 0x1d42b0856501f2)) (q (w 0x110c278407580a6 0x2f5a0b2c7f901f3 0x50c63786410a96 0x2a8c3f88167900e) (w 0x1fdc0f283b10daa 0x5fe27b88110fe6 0x148436a80ab015d 0x223c41a8c570762)))))) (q (q (q (q (q (w 0x38c06b83f50962 0x13c427784fd01d2 0x594002817f1706 0x1fea03ac07500a6) (w 0x13c2055c879174a 0xbbc5f88b7118fe 0x1440887f70ff2 0x2bc05880f8815f)) (q (w 0x2ac03a856d0ad6 0x4132405380a6 0x1b6c600884e80eb 0x14c03a8001127e) (w 0x3e61aa886a815f 0x2bc08c81e51495 0x2be0298001127e 0x2bb40b2c2ef17e1))) (q (q (w 0x72465183d70dd2 0x374584881307ea 0x20d442780ed01de 0x1d400282e5133a) (w 0x25a03ac0af00a6 0x258c43a82ef16e2 0x403a832f130e 0x15940298119000a)) (q (w 0x205203ac4f10ac2 0x20cc42d80ed13fe 0x28f4500883e812f 0x794172899d108a) (w 0x404b80d10232 0x25e0298075015e 0x2804057cbad10c9 0x794000832f10d6)))) (q (q (q (w 0x25c278417f8232 0x1d6029807502fe 0x24fc51e8a011159 0x25e0e0800110be) (w 0x21e40768a010601 0x22cc08c80d1012e 0x1d407f84f11072 0x5945e8407580a6)) (q (w 0x75c51c80f8812f 0x8d20bfc00110d6 0x273c31a8a9b0c86 0x204301803709d6) (w 0x280423988e50de2 0xb94002859d16e2 0x75c19d80eb01b6 0x292c000893f02fe))) (q (q (w 0xd5206dc001127e 0x34406d891303ae 0x1c8206dc001127e 0xf5c1ec818386fa) (w 0x1de439083d283cb 0x7960f282d505ba 0x217206dc0db09e1 0x13c42398bd102ca)) (q (w 0x443a885b16e2 0x2a8c19d4227800a 0x1c8211dc5671366 0xb941eb83d90706) (w 0x13c407688270493 0x1942774267910a 0x3b4500882080cb 0x1674530806504df))))) (q (q (q (q (w 0xb941eb83af05ca 0x4640688a3d04ce 0x159c11d84f104ce 0x28f450088ee80cb) (w 0x75c278891301a2 0x36c11380651226 0x1d42b3856d0ad6 0x36c113832f00a6)) (q (w 0x15ac2b6856700a6 0x180c2d6406580ea 0x25a41f580db8102 0x22cc50084ef115a) (w 0x204629899e844f 0x89c42f423b8a22 0x1d42b380650002 0x1a545cd405380a6))) (q (q (w 0x2d42032c2030bfe 0x246c4088c0d01c6 0x13c400480d10db6 0x71c409407580a6) (w 0x209a113c733104e 0x201c071890b0226 0x1a04385411381a2 0x1a54606831906fa)) (q (w 0xca440482678406 0x38c133882884f7 0x344194808904f6 0x1d402980090226) (w 0x190c3be407589e2 0xec417286d51636 0x15e0b080568227 0x197c0b0c6270e41)))) (q (q (q (w 0x59c17285ff0daa 0x3b43f8880703a2 0x2427b88090fee 0x59e029807500ae) (w 0x9ee00a80130235 0x15ac679887f138a 0x44c637854b106a 0x13dc17285ff1892)) (q (w 0x13bc27e81d110f6 0x35c0748885110e 0x14c02b81671406 0x15e27880750012) (w 0x449f86db02fd 0x194432a85b280eb 0x19f4321877d15fa 0xec411f86d50ce2))) (q (q (w 0x3414057886a82cf 0x140b388330ace 0x3b440a81c907d6 0x13bc03a80af90b6) (w 0x443a886d09e2 0x19203ac05700a6 0x213c4238b0907d6 0x99c48541678ace)) (q (w 0x5fe1978a4b03ae 0xb940bf899d02cd 0x213a0b3c0d1065e 0xcbc4ce85670db6) (w 0x99e076833a82ff 0x1b411a42899366 0xa96131825b1562 0x17fc39081ff0c4e))))))) (q (q (q (q (q (q (w 0xebc172832f110e 0x189c2ff82a4855b 0x1df4390882903fe 0x3b41d782e5065e) (w 0xa241ec83d7055a 0x59c19782e502fe 0x15e029805700ea 0x7fc03ac6270b6d)) (q (w 0x15c27841678bfe 0xc6c1a986bc80af 0x19f43458619155a 0x80c2ff85b90b6e) (w 0x29e445b417f8d2a 0x13bc1f5817e854b 0x217c45e80d11122 0x15c45a80ab0002))) (q (q (w 0xa920bfc4f100a6 0x22b46828839103a 0x22a4032823b10f2 0xfac0b388b301a2) (w 0x14845ba8c56859b 0xa2c35e42dd8cd2 0xd4217cc3071902 0x25f40a383b30d02)) (q (w 0x1cc4150827d13fa 0xbe41a9835906ce 0x20e440e88b705ba 0xc043748d0507da) (w 0x37417781651036 0xb344c3896301da 0x13bc1f5802102ce 0x22f4000885f1152)))) (q (q (q (w 0x5fc07f8119116a 0x1b3a029c05700a6 0xddc34086870c86 0x1a545ec88cd0632) (w 0x19442da40578406 0xd0c36986d50cfa 0xb7c13e89fd15ba 0x1b412f82630452)) (q (w 0x1a5402b80fd0f72 0x51e2ff883b0406 0x2812029c05309e1 0x2064576883719fe) (w 0x1a4c1c0870882ff 0xc43c482a317e2 0x140bf84ef09fa 0xa8606b80e301a2))) (q (q (w 0xa8419480310545 0xa8600486b10f6a 0xa8e0b28bd10ae1 0x1415080e90ff2) (w 0x159c2b2856109e2 0x334c22142a180a6 0x27fc41a42cd81c6 0x344113831d1406)) (q (w 0x15ac058422781c6 0x22144468a028163 0x89c2b680b085bb 0x1ed416682dd0652) (w 0x89e00486b109ee 0x3b4403888d0fe1 0x13c427b822701d2 0x1fc2113c0530542))))) (q (q (q (q (w 0x1ed43f980ed0226 0xa862b380090d62 0x303442389ff1051 0x221a166c3290702) (w 0x38c07482cd1862 0x1a9c00480d10542 0x14c11384f10ace 0x1e2c07687b48543)) (q (w 0x280a166c0d10d62 0x344443888507ba 0x303405942f981d2 0xb3407182f90702) (w 0xa8427886b101a2 0x89c004805309ee 0x216c4c3831c8167 0xfd420c847317a2))) (q (q (w 0x18dc277886f1282 0xec456986d50d2e 0x140008833037e 0x3442b085650ace) (w 0x1d9417d8974844f 0x1a4c1c08313062e 0x25ec1ba89748543 0xcbc41a81bf133a)) (q (w 0x3b4151817e859b 0x89c19782a1059a 0x14c059800501a2 0x5fe2b085650ace) (w 0x89e1c08a4d1321 0x1e620bfc17f09e1 0x299c151c00f002a 0x163c2a484cb05f3)))) (q (q (q (w 0x21942888bdd14ca 0x443581d71402 0x1c844ba83d6860b 0xc7e4bd838506ea) (w 0xcbc06882a10512 0xc8619782268513 0x13c21a0c1d7063d 0x5fc18282898512)) (q (w 0xc720bfc0530166 0x13bc06880af127e 0x21b441981bf09e2 0xa82057c5670002) (w 0xc7619783059472 0xcbc18f81bf12e1 0x2bc18e82cd13de 0x5fc02980b30ace))) (q (q (w 0x20541c38bc8815f 0x34430f885b01da 0xd3439086d509e2 0x4436886b0d22) (w 0x14c0bf80af0512 0xe045dd40af8166 0x1e24018895c8167 0xfac028890708ba)) (q (w 0x13f467988ad0816 0x5fe45480d709de 0x17ec4ae8031116d 0x6bc3ed807f08ba) (w 0x33cc456817f0242 0x13bc27e83eb0816 0x158428a84f101ae 0x22a427b85730aca)))))) (q (q (q (q (q (w 0xc63fd800110be 0x22cc4e38ae11035 0x1a9c3fd80ab0062 0x25f2018c053015e) (w 0xed45e140ab96de 0xc5c144c95302ff 0x1a9c1c580ab0d02 0x81412f42cd8d26)) (q (w 0x42c19287b90426 0x22b40408133020e 0xfd41f688b512ba 0x5945e884ef08e6) (w 0x206c0dc889105de 0x344166887901da 0x13c4000885f1152 0x263445641b99072))) (q (q (w 0x11cc1fa83ed116a 0x13c42778bd107d6 0x6e44c3896302ca 0x42b385650ac2) (w 0x46405788a900a6 0xbec55941b98062 0x314c22c431d8d02 0x153c2c2840906ab)) (q (w 0x22b44b480811292 0x2acc34b88b714f2 0xc5c101820106f2 0x22cc0e0831d0632) (w 0xd66000885f0d26 0xc740fe8bfb12f9 0x1a4c18b83130d02 0xa9634b82a486b7)))) (q (q (q (w 0x2aca1b5c3b515a6 0x254c1b582a5854a 0x28f4456835b06f2 0x22cc000885f06b2) (w 0x193c4ea435981a2 0x1a9c36486cb0ce2 0x1274362435b8b1a 0x215450c8671013e)) (q (w 0x1a9c1da8be115a6 0xd6c1bd838f054a 0x26e42c6858b12d2 0xa96076881b1886) (w 0x13c4459835910f2 0x2bc0dc80530062 0x261c15284f086b3 0xc40dc88b306b2))) (q (q (w 0xc60008053015e 0x1fe2029c67112e5 0x6e643b80af81d2 0xa963f980e91069) (w 0xc21acc9070de1 0xd6463d436b8dbe 0x246427e436d81ae 0x11cc1cf8a2d15ca)) (q (w 0x1a2c2dc436f98ae 0x17d429443a78636 0x3c00980be877b 0x1efc03d8c02817f) (w 0x63c28b86f30c06 0x16f42c780a30322 0x190426784c10daa 0x213c0de8c6f017e))))) (q (q (q (q (w 0x12c41b7851b0ad6 0x38c27e88310816 0x34448984f71022 0x19411d86d68147) (w 0x213a032c3eb065a 0x19f43418c7b0156 0x59c67085b900a2 0x23bc10186950bfe)) (q (w 0xfd41f6840b1236 0x19440880a309fa 0x13bc06883eb0042 0x21d4453891309e2) (w 0xc400084f70dba 0x30aa032c00506d6 0x170c11240a38a22 0xc8c192839d031f))) (q (q (w 0xed41d9827c87bb 0x2fc32086d507c3 0x23bc0b382830a36 0x24946378bad0dae) (w 0x1e6c46481cb109e 0x59417788111062 0x3a407680dd012e 0x21d4453888f1226)) (q (w 0x13c427783eb0dba 0xc4000800500ca 0xdb4239406586d6 0x3a4442428398ae) (w 0x2044cf436d900e 0x190c4a943ed8a22 0x95612a82510cca 0x12d42b68941042d)))) (q (q (q (w 0x1a4c12a42178962 0xb340558681194a 0x85c1b7856b0fe6 0x201c1c5860309ba) (w 0xfac1fa88010dbe 0x13bc50080d10042 0x13dc3fc86a709e2 0x1400480650062)) (q (w 0x9461288c02842f 0x1a5c01e8a310da5 0x94212ac82b18f2 0x2ac301838d0d02) (w 0x1a4c4728845104e 0x1f42055c38b0d4e 0x14403f8121035a 0x208430184dd08b6))) (q (q (w 0x12c405880ab138e 0x1a9c66984fd0816 0x344500800909ee 0x13bc1f584f101c6) (w 0x19401882170dbe 0x17fc31185b680ff 0x80c27783eb0157 0x1fc00480651012)) (q (w 0xe3430083a68163 0x242c41388e50406 0x1dd45bf42178d26 0x104c208831b0dde) (w 0x209c10b8203071a 0x95210bc6931216 0x94627e891111f6 0x94420883bd1055)))))))) (q (q (q (q (q (w 0x85c4e388290406 0x1a9c34984670a42 0x337c582421789fa 0x334c27e821719e6) (w 0x34436f800500ca 0x13c406b80e30042 0x236401884ef07d6 0x1fe004807f0162)) (q (w 0x13f41ee839b0d49 0x3c400380c115ca 0x270c2af82f8800f 0xdba058c5110382) (w 0x20cc060c56d0ad6 0x25242a4854f0162 0x21ac42e88650a22 0x1403280310002))) (q (q (w 0xd52058c36b00fe 0x20451e89490b0a 0xfac44e8a0d0a22 0x70451e40f1865a) (w 0x543d8883d042f 0x15242a78013001e 0x21120c0c32d0302 0x25040c08251859a)) (q (w 0x12a425884b50ada 0x60619683f10772 0x85e40982171041 0x20fa166c32d0599) (w 0x15ac12882cd0476 0x344078818106de 0xdac00280650062 0xfd41fc80b1065a)))) (q (q (q (w 0x2c603f859d07e2 0x13c206dc51101b5 0x16542d540b18162 0x2c605884ee8303) (w 0x254c3408bfb0639 0x80c3498bd90632 0x2452166c32d04a3 0x29e443742f994f2)) (q (w 0x21b44c68865189e 0x1a5c17c88e686ab 0xb344858c510476 0x3441f583550d26) (w 0xdac05884f109de 0x19401883b90002 0x3b43fb407f80fe 0x2022058ca030fe2))) (q (q (w 0x30211dc88701d2 0x6f411d82a507ea 0x2c42a98c49178a 0x13dc0dc86df06da) (w 0x13bc010800500ca 0x8ee018807f09e2 0xa9634b83b50db1 0xbe62c5851115d5)) (q (w 0x3b440c81cb0aa6 0x13c42778877113a 0xdac032823b00fe 0x221435d8a0a86ab) (w 0x21ac35d886486df 0x19bc1ee84fc874f 0x232446c8c570a42 0x25c3cd89250002))))) (q (q (w 0x840b286ef0e52 0x13c406e800509de 0xc41aa82ef1192 0x1fc277836f06d6) (w 0xdbe1b580650476 0x1524083810b0235 0x157c2c580a314ca 0xfd406088350382)) (q (w 0x221450588870a22 0x28042e440a390b6 0x3b44648829104e 0x41b780a305de) (w 0x84068800500ca 0xc403f84f109de 0xc61aa836b0476 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,57180443811881),(1,122105418783589787358388268),(2,67),(3,302335548848880194572516255160956848436429329984036868),(4,756688307261988949),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(18,7674638256168252850309),(19,846777897163235461),(22,310374907631947240924395466014091417723028),(24,68912682896204083606773845),(29,797227850733527078),(37,1108004270019068039),(41,1112492474403037332),(43,623990997887383082222459494548),(45,46731995848709),(50,76166237813891858655010901),(53,623976489928727216567789797404),(58,1044961020786090148),(62,62871559003799853940744334),(63,54707804515732190803976277),(68,1013416031178530973),(69,4612176961917619044372),(70,8412530502476195242009),(74,8043748802220925706372),(75,123615875171906914477318165),(76,981897982155735094),(77,1139531664151019548),(78,12885696596),(79,981897982156210240),(85,1139536612960837796),(87,684593876228808725),(88,810733705034899477),(89,1139516820744904864),(91,85770296369245),(93,9298285048309339881502),(95,1135026966690889852),(96,17614218290706990281337385417298927620),(99,837758051981418645),(101,1108005919353659542),(102,70126110225837986101665990),(103,968373436022988947),(109,1013420430231675033),(120,37886669414478343481832667369024561206),(121,1139545958608519357),(124,3914960670149321575993781892415528),(127,16913006689),(137,106114214781085),(139,117658348609669),(155,554661821920362761248994148500),(159,225197025745076243),(160,10404369016175280226331),(161,8117531250723591553048),(162,4058752127206894788649),(163,623990997887383082222459494464),(165,1126020867819806867),(176,130307497402559),(178,47832447229959),(179,125907236135081),(180,990897479460094016),(181,4161200181),(183,66800272805682562840428701),(185,8117436686676624883865),(191,1433759),(192,468430992873914404),(193,106115691421877),(194,32040223960462316294840340),(195,58830852235332),(199,88859700516782703827542022),(201,8301750990182512992398),(213,144295676237479092629783422816950273032236),(217,139104731586767),(218,105565196886068),(219,16980435151),(220,810731501515096085),(225,869299194304913553),(239,127008023060648),(240,8265132205116064530484),(241,3837377677628564643848),(242,869295895300350112),(246,5839069191),(248,1035947774888738918),(250,454892702778163205),(251,118761685434515),(252,10773348923201055662084),(253,990898033041309750),(262,887308094182588581),(267,4563997773838954817330486108733468),(268,15972360230),(271,7449534502),(274,10847144907794660253702),(275,1139516820946329769),(284,1139544860908855453),(287,1107991623957209245),(288,454899300049461268),(292,869295894494970013),(296,626466877965953842772257742996),(298,340308288935855189304779622224553329180676),(306,138549740183592),(307,58336611337101117405700117),(308,3726535066004918345748),(309,8781695141208057897161),(310,307041168638452088749129302044),(311,60452046819796601719398421),(314,12818243637),(316,468430992672546863),(317,981897982156111924),(318,12483674284),(321,9683518912409016312699511052106507168000598253572),(324,139100905971871),(326,2150170653798582344836374688079878),(329,16980558031),(331,1035945575865442438),(336,9334921797192333467796),(337,8043708269822064246824),(338,137454457053343),(339,3837386668333064380454),(341,201218077605927),(342,58337718263382866656002100),(354,14905446628855839596585),(355,76473634699425669758844980),(358,76473007564201699874906260),(364,106115355779217),(366,42041176280252408372335658121730138133),(380,626465670073043794480960413750),(384,7083982109455409184792),(386,76471679362599595767726165),(393,846777897163456660),(398,1139516270989172894),(399,1139516820946231456),(400,1139516820744904857),(410,2150185508172285532132468093820948),(413,869283249036984348),(414,1947346557761475259192859433156612),(415,15504023718),(416,9335065917328412975257),(422,139103590424749),(423,16510312603),(426,32040371570447552690692150),(428,15089828501747086204932),(429,1139534415548350624),(437,32040371579456401548435541),(438,8264952076524132671509),(443,103915996954781),(452,7084401004151520624668),(453,16980025517),(455,139100905914525),(456,626466878999079603339101806748),(467,76470756903783322289242152),(470,106115691282591),(477,138550545489972),(478,9003051565391419875492),(493,139103590383803),(496,12819202207),(497,108311694327940),(498,109411205955716),(499,116008275722372),(500,124804368744580),(502,1013420430365892761),(503,4612154448320548937801),(509,127008761372873),(515,112163609419908),(516,125358017388676),(518,1099008066954502340),(528,1044962122311262409),(537,963883583378350214),(538,1035941177416278150),(539,1035945575462789254),(540,15436906723),(542,5608368697541545656344),(546,1062977069368598727),(553,1071986467646464175),(562,1031448023216103557),(565,118210990121095),(567,16778977470),(569,15053020595190753755202),(571,112709740839044),(573,64987179224159199817810068),(574,113809252466820),(576,1135034664748851407),(577,120406322233476),(578,3726625148993387438100),(583,168797668150216573936684183442075429158916),(585,123708548309145),(588,70126110225834137407783044),(599,468430992672694351),(620,1013429776952729733),(623,468430990793433129),(640,118761685827734),(643,1013428127551529110),(655,76471790025018298937933876),(661,12818243634),(670,722988418740655753939327975428),(675,468429893161099341),(685,138553499295900),(687,1013428677307343008),(689,9335043396581295685780),(692,269902968788186869195566759980),(701,139104597016749),(703,1139544860976062652),(715,262472306053458115183942058014),(726,8560302678878136598664),(731,1062977070777794724),(734,1949907),(738,2515281263158860577172744036384788),(742,9261364533069216522436),(743,1076488417469587590),(746,70126220951342272520454278),(747,1071984270166769830),(771,119989023840511190087385094),(777,90713400713236),(778,1837536825003573292),(779,454910296507981849),(781,120960977617050),(784,1639378441399271468),(791,8265132236456240054368),(794,9298230997419579277484),(796,201218077605934),(847,53880298102834),(858,262471398990104467994314973190),(861,1139534414273028249),(869,139104060407996),(870,382838957366747161),(874,1949886),(875,9298185943824139460677),(881,1751936540138848260),(882,53332018438164),(883,1769950938648330244),(884,1787965337157812228),(885,869298094524981415),(886,1751958533056086060),(887,1823994134176776196),(888,1842008532686258180),(891,3252489),(892,12885925942),(898,3219733),(901,16510361772),(902,3350811),(903,810739199237718068),(904,8560302678878136615108),(909,3252517),(910,9298190405637694103591),(911,16980435119),(912,12953575596),(915,3285287),(918,1769972931565568044),(921,869283249305419806),(922,1819512527466643500),(924,468430992873758767),(926,981902380337037398),(927,3350833),(929,1139531664151330880),(935,16912228436),(938,32038895686789422668677150),(940,80273342496875),(942,2150183033198643116711202311913476),(943,8818012098223959105577),(951,14942340130748496445506),(952,1139511872942645421),(953,14610298737421724516418),(955,56631627399206),(956,106115557138606),(958,106115557081245),(960,139105000005820),(961,9335083931726922555552),(971,3318111),(975,1837536825943212090),(976,139104060186805),(977,486445941273698340),(978,9298230997419579539660),(979,37480722203628425615786028),(980,1026900988382969956),(982,8301759998481479745564),(983,869298094524858527),(984,900800198816596040),(986,869278299288141848),(987,80273342496852),(988,864771401797632064),(991,1134987379439861884),(992,963850593599782998),(993,80273342496822),(994,1035908187637710950),(995,684627416702812184),(996,1008886589873487968),(1007,657604719426961424),(1014,17613609726801645310645872814238875652),(1022,7969880750134456926341),(1023,810728206269186100),(1039,8301904131263621701780),(1053,1031423831812808851),(1054,711649014467035166),(1064,123709554892945),(1066,14027448510),(1067,105015844151461),(1068,58830852235300),(1073,35737819324447),(1081,137454927143102),(1086,15089733919010300411908),(1097,71637415128356456089854150),(1098,8301904129064263057567),(1106,7121289988698641997972),(1109,1134992872366907445),(1119,3726625152843020312601),(1120,125357748199465),(1122,8781695141207319584934),(1124,35737819299871),(1127,119860593524820),(1128,1071984270032773325),(1129,9224218816401206665373),(1130,9261130317297867784340),(1132,6376054863),(1133,32989040254996),(1135,46733808017437),(1142,876597),(1149,15089900570889217523716),(1155,5838544903),(1167,8486317493615514615836),(1171,139101174472878),(1172,139102986346669),(1173,118761685926086),(1174,468430990793433126),(1175,46732801212441),(1176,1108005919353659527),(1177,118761685926038),(1178,270245118056046617),(1179,1067452076055625780),(1180,130300450209876),(1181,1139546511787262172),(1184,495453140528439366),(1185,139104597278908),(1186,1139536613766406320),(1187,869283249036984350),(1188,123709823844553),(1190,139102986404021),(1191,139102986444981),(1192,9335097462319832473764),(1193,139100905971886),(1194,977365238222061640),(1195,977365238222078024),(1196,64987179143083960426365063),(1197,137455463833759),(1199,9335151507164830122180),(1200,833250047998476328),(1201,833201119059836952),(1202,562985691106394148),(1204,8006751703237483102272),(1205,139104597409980),(1206,990890882390327348),(1207,1026943867390058592),(1210,106115355779241),(1211,6825997952931338715164),(1212,106115691282516),(1213,869298094524932256),(1214,135251608567967),(1215,8006589573650897764380),(1216,30240126828564),(1217,139103590645948),(1218,139104060145843),(1219,833250047998459944),(1220,139104663273524),(1221,262470492037476332793191841836),(1222,139103590490308),(1223,76473782561670217097289904),(1224,869299194305118377),(1225,968384434159108228),(1226,129757942775983),(1227,1139538264442929327),(1228,65289927286993155009855620),(1229,1139548159443738805),(1231,8302007721203017785480),(1232,436901396361715732),(1233,1139548159443640477),(1234,7121298997548305088657),(1235,7896039713597162946600),(1236,833250047327371304),(1237,76472970675218802156044448),(1238,139105000005852),(1239,139101979771037),(1240,139102986346653),(1241,6641553030194527731764),(1242,7895931627206777421888),(1243,8560158546095726952584),(1244,725165861937872960),(1245,725165861937872926),(1246,135255903707313),(1247,1139531666702352538),(1248,1139534415280079053),(1249,1013428677374107801),(1250,127557242003632),(1251,1139548159779184797),(1252,1071984268623323333),(1253,1139538263033618601),(1254,8781555503777529012360),(1255,7416460413525734768776),(1256,9334921797191997825177),(1257,33551602609416438540681262),(1258,16980558062),(1259,900803498021822473),(1260,262474420603605166125943406596),(1261,139102650802335),(1262,32989040255012),(1263,869295895300382880),(1264,1139531116677685405),(1266,34088551882790),(1267,73753182904656193364131925),(1268,1139548157161939118),(1269,76473634987712128990462130),(1270,50583239565341),(1271,53332018634781),(1272,53882311630898),(1273,8412616123095850721344),(1274,869299193499615293),(1275,8781695134059420057773),(1276,130857454665901),(1277,7121303501147932459156),(1278,16845750444),(1279,106115221414045),(1280,55531511914569),(1281,810733700538114069),(1283,869298093920936096),(1284,3726571104149598183449),(1285,8412616116498780954676),(1286,1026930671908069430),(1287,81919790981188),(1288,1040433780048076967),(1289,382836208453320729),(1290,4058752127206357917734),(1291,1139545958608470197),(1292,990912328638914717),(1293,7379400237759766667285),(1294,9002839869819446468756),(1295,382835108740366361),(1297,756683907134595081),(1298,8486403092793753395252),(1299,864776896871931929),(1300,9297861642867714990100),(1301,14832672853),(1302,35737819201567),(1303,139104731644094),(1305,3691421734),(1306,9261364533069014925476),(1307,382838957232504861),(1308,9999974485),(1309,8412616123096320614464),(1310,68009493773195773224362132),(1311,7084252354570109820981),(1312,139104127295679),(1313,129757943226544),(1314,130857454641328),(1315,12953534641),(1316,702608274738061333),(1317,106115221594272),(1318,139101174489269),(1319,68725181227028),(1320,8523413684433733386406),(1321,120411020517574),(1322,55531042054164),(1323,15503728817),(1324,76468284715774289694335017),(1325,869298644079460476),(1326,58337607600939420448153748),(1327,73752887558569537844977832),(1328,8301904129064263073949),(1329,9335178535359059845294),(1330,9335065929974206242976),(1332,123709555335328),(1333,35893212823729801220216850032530473104),(1334,9261364506677715837076),(1335,75564874335441879278280861),(1336,126457259827241),(1337,95668787273879),(1338,3837386668332527419400),(1339,1062977069301235887),(1340,6912925769),(1341,846777897163456533),(1342,896273505820680200),(1343,1049465172316979241),(1344,1071983718196297894),(1345,1022420481855627428),(1346,1022418282630906004),(1347,1126035159524974767),(1348,1067476821242126496),(1349,1071982620496699568),(1350,3837283095438514528273),(1351,1108016364714123462),(1352,8449437547608159715461),(1353,981897982156251301),(1354,137455463161919),(1355,60480052568102),(1356,463926292258414633),(1357,9298203975272059240620),(1358,85772108734599),(1359,968380035106078879),(1361,68725181423645),(1362,1135011022027219100),(1363,9076870068535266418886),(1364,16510337196),(1365,74357719484332466704269414),(1368,129757875667113),(1369,1139545958541377694),(1371,125357748199508),(1372,123709823844559),(1373,1026930678283706420),(1374,1135032463845720169),(1375,1040457420756091049),(1376,9335065917328211706009),(1377,454896551270432809),(1378,869295894964854944),(1379,12012994615),(1380,9002857885867424759941),(1382,127007351972016),(1384,3726656680789190877209),(1385,16980558014),(1386,65893578449967793822720146),(1388,495452590638030889),(1389,125359158239364),(1390,8449455565305607004329),(1391,105565196656692),(1392,50583239368729),(1393,46731391868947),(1394,4161200147),(1395,74357424381469331744735432),(1396,16980304062),(1397,9335043403171922223158),(1398,106115690315806),(1399,1139544860908814523),(1400,139102650900639),(1401,3837386691973973729321),(1402,127007351972033),(1403,76473671809121789301661864),(1404,126459138875446),(1405,14831755284),(1407,1040432680737775752),(1408,22542136057863),(1409,40134926139417),(1410,1139531664151314460),(1417,108312969494662),(1418,127558852673712),(1420,486445941273698372),(1421,869298093987979421),(1422,1892542),(1423,9335020885181033152542),(1429,262472305868950137102397882384),(1430,35736074264596),(1431,16980435159),(1433,328785314934104084),(1434,3837359656632179695633),(1435,139103321890973),(1436,1139542110049312935),(1437,135251675676831),(1438,3837386676580274069545),(1439,7121289985949593681950),(1440,9335119979764321132676),(1441,4462605530141131035992821026258952),(1442,3691388975),(1444,123709823361169),(1445,1026940575633997924),(1446,123709823377553),(1447,46731391901721),(1448,869298644079050780),(1449,58337349301477045922070652),(1450,8117432183076997267520),(1452,8302025742745735504024),(1455,9261364504478491115668),(1456,2515281263158786803703400460992540),(1457,869298094524858513),(1458,8560262142083443769477),(1459,73752924434039987816964244),(1460,591805464962424588981524570308),(1461,1071984270166999238),(1462,137455463809199),(1463,137455463686303),(1464,68726255427661),(1465,68725181227033),(1467,574473697957081921931403395206),(1468,56628540227591),(1469,17614360195764928077450771906454241284),(1470,896273505820680260),(1474,138003206561927),(1476,3837377677628094857224),(1477,8302030241949530955840),(1478,1044961021591658672),(1479,1067410293070250052),(1481,7785431306752970793092),(1483,6510272543),(1484,126457260343401),(1486,247610980104290664207699984388),(1487,14831755332),(1488,9003056068993060610221),(1489,9003074085041173471396),(1490,50583239565337),(1491,8117436686677362835496),(1492,1062977070509400240),(1493,454914145604149268),(1494,123708548317337),(1495,123709488177312),(1497,712771),(1498,46733808017433),(1499,626473225859560463716573192213),(1503,29139205857305),(1504,436895897662758937),(1505,1556655),(1506,16980418780),(1507,1013416031648350367),(1508,1139544861244358813),(1509,123709823836361),(1510,1139544861244301469),(1511,184665178586120209),(1512,15089819494550180372486),(1513,73752924452054386326446228),(1514,123709823385745),(1515,981897982155882520),(1517,2048231),(1518,1013430876934512793),(1519,1139534415481462938),(1520,1728702),(1522,139104798605500),(1523,1695934),(1525,29139138748441),(1526,382841706011574301),(1527,382841706145816605),(1529,8043649699386536173714),(1530,328801260268757000),(1531,3837377684775725768740),(1532,127008962699465),(1534,9334921797191528063129),(1535,1139540463197888669),(1537,70125593649444429728252040),(1538,139104597156028),(1539,9002961468658854166676),(1541,9335097462319832539309),(1542,8449478083853298245780),(1543,1076417492459208774),(1544,16980435134),(1545,1013430876397641885),(1546,4612068860133533720601),(1547,604184865318429934081275101316),(1548,40134322102289),(1549,67076786413621),(1550,1556591),(1551,130305551278212),(1552,8301904132363334844569),(1553,68725986992148),(1555,1031430430090764457),(1556,130618134431408136),(1558,1035941177416278183),(1559,1139538264174731440),(1561,139101979811997),(1562,59380540940324),(1563,70126110225834137407889544),(1564,126459138875433),(1565,16443564239),(1566,56628540252201),(1567,9335178535360132718612),(1570,139102919237789),(1571,139101979844796),(1572,1013430876800024728),(1574,4058752127208774099017),(1575,2072807),(1577,1630295),(1579,262472306053458110236139733022),(1580,120410953269398),(1581,563005484866117705),(1582,170158797759864815615706548080821821030404),(1583,3691298835),(1584,163423802254450952530827460612),(1587,72240106916522971331068040),(1588,711654512695975969),(1589,981897982155816976),(1590,118211594469526),(1591,123708816752797),(1592,8302025713058518204432),(1593,7969961824273598365831),(1594,118761685328007),(1595,876594),(1596,252563344724350999821138575364),(1597,35736208482312),(1598,9298059812248247607377),(1601,1008926177124515936),(1602,262470492037476332790507159556),(1604,7121298999746992775313),(1605,495453140528062502),(1606,16980492503),(1608,702645108310474773),(1609,76473561164705936614850716),(1610,454892702778335252),(1611,702607724915138581),(1612,85765463941141),(1614,7969961801733610045575),(1616,35736208482324),(1617,119687567288493311217205314),(1619,65289521431600288649969817),(1620,70124486754712069675884677),(1621,123709554950237),(1623,9076870067985174806567),(1624,3837251556495415607313),(1626,2150187984958800258232302042628102),(1627,12839492374438441771036),(1628,1008926177124515965),(1629,65894464024312463240667261),(1630,3837386668332997222408),(1631,463904850171043881),(1633,56629010030633),(1634,17044108091400),(1635,108308070047764),(1636,9194119188),(1637,137454927274174),(1638,604186074354943536044875022504),(1639,9002826357370357186621),(1640,11207688247),(1641,1139510217969942556),(1643,9335079443514820132892),(1645,468429893160902701),(1646,16779165911),(1649,1139532208941039644),(1651,90713736257586),(1652,68723436593188),(1653,105010273116201),(1654,34088820334630),(1655,463906499438387231),(1657,2150158273491421285300415744196626),(1659,851216067862069280),(1660,15504023750),(1663,1139514613868970012),(1664,119688268305299409180672066),(1668,139103590686877),(1675,247613700187371261035693522948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1969571 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24dc33e85ff0b65 0x1a442ce86b1058e 0xfac032800110b6 0xc41b5807f09de) (w 0x26ec3d6882680ff 0x21ac68488148147 0xd4c67341078002 0x3b408387810156)) (q (w 0xd54018807f05de 0xfac03286a706d6 0x1b2a018c4f109de 0xe3c1ad4065871e) (w 0x41e1d3881480ff 0x39c0908907091d 0x46e144894c8217 0x165a11dc5750061))) (q (q (w 0x14fc144c0050a3a 0x39c14143558062 0x14018851d1942 0x22444842838ada) (w 0x243fc889d0506 0x2b8c073835886d7 0x6121acc11d0242 0x1ba40738335866a)) (q (w 0x5f45728327007a 0x5f600084fd06b2 0x50c0e886dd0ff5 0x13dc1b5817d100e) (w 0x15b423987730a5e 0xc428e853f000a 0x20640be87f08287 0x15b43b984730286)))) (q (q (q (w 0xc428e853f06aa 0x2d644274143800a 0x20c4489852f09ee 0x1a541018cce86ab) (w 0x151c167891b0782 0x31e4176866d13b2 0x241c02f839f1192 0x73c09088bd0fde)) (q (w 0x312427e819503a2 0x34407380d706aa 0x12c45b0849109e6 0x2044489883109fa) (w 0x14bc27b8143114e 0x2400280310a3a 0x12c40cb8c568013 0x204407184fd023a))) (q (q (w 0x147400485430a82 0x20da004c0050062 0xc429780090236 0xc429789a28287) (w 0x7b412a41cf8d4e 0x39c06b86e911f6 0x12443cd879309e6 0x13f42588b610ade)) (q (w 0x1ac4018851d087a 0x15042cb42558d4e 0x50c0e7825506ab 0x2400280310a3a) (w 0x150414141438476 0x253c3fc8cd31122 0x73e018852f0012 0x232433685471609))))) (q (q (q (q (w 0x12442798bb704ab 0x8ec28e843d16c2 0x14bc4a786a70d62 0x13ca141c56d0062) (w 0x2f14075880907f2 0x11cc0be87fb0182 0x73c14185410ee6 0x244a781430ada)) (q (w 0x8ec018851d0a5e 0x14fc2cb4009800a 0x147466988a70287 0x73e11d80050062) (w 0x73c2a1811b114d 0x73e018852f106e 0x1ae04d806b10e9 0x244c477832d1479))) (q (q (w 0x85c413409b90ea 0x26c08389b1065a 0x34400380190892 0x1c14393806b09e6) (w 0x12443c887950f2e 0x315c2b7853f091a 0xc428e852f0002 0x28c0e78119000a)) (q (w 0x217a003c0090476 0xdfc52e406b81f2 0x1a04dc0fb02e6 0x2e9c42f400791b2) (w 0x14741aa80068147 0x1e002823b0062 0x14bc4dc86dd0c5d 0x209c196824881f3)))) (q (q (q (w 0x5ce36e88b2820f 0x3e44d88913020e 0x4435852f104e 0x80c300825e81f3) (w 0xfe4472890b0102 0x84c07584f319e6 0x28b40608ae509fa 0x150c2a081e1073e)) (q (w 0x21ac44e832d01f2 0xc428e852f0002 0x1c00480050476 0x1b744c3806a81f3) (w 0x440a80fb0396 0x1b7440d406b8a86 0x150c0eb81cb020f 0x1a5410183bc839f))) (q (q (w 0x1ee20f0c3eb13e6 0x45c05e8aab0092 0x318463784cf0c76 0x2d0c02880190266) (w 0x22dc34b81e109e6 0x13f420584130822 0x22b408c800509ee 0x26c07d8a3d0b1a)) (q (w 0x1b742978543065a 0x5ec0e7823b00d6 0xc4004800701f2 0x2f40f28106817b) (w 0x150c035832d039e 0x3e4004823b0062 0x4c159885480d7 0x186c114849d04b2)))))) (q (q (q (q (q (w 0x31c3e18587017b 0x3f4096812f0622 0x79c0c040c781ee 0x94418c889f01e2) (w 0x228418e800110ba 0x250c1bc8ab30d2e 0x5ec018852f0d26 0x163403680bc81e3)) (q (w 0xc4406387c302aa 0x19fc07880f701fa 0x1b141bc89531566 0x1a4c669894302be) (w 0x26a445381fb0d4e 0xc4297800110ba 0x1c0bd80090476 0x21b205ec06b01f2))) (q (q (w 0x1ad42798bc507f2 0x13f42a0803d0182 0x1a9c4d18815145a 0x14bc00088750146) (w 0x20c2051c56d0062 0x14bc5b0881b04aa 0x22b44b48948818f 0x3c645e874314f2)) (q (w 0x2f143f4410783ae 0xd8c1e082cf0fde 0xfe465a82211316 0xbd407584f319e6) (w 0x2b9406084fd007a 0x41c1cf8a2d1192 0x72c0ea80c70a82 0x1474297819503ae)))) (q (q (q (w 0x31e002856d0062 0x26e196809b16a9 0x26c418894f1035 0x23bc16688e68137) (w 0x642a38a3d0892 0xf43368c6101a2 0x232457284f309fa 0x26c1dc839f145a)) (q (w 0x14bc5b0848d0922 0x26e1968119000a 0x3c619681e501e1 0xd8c1e082cf18e1) (w 0x33cc65a82211316 0xf417a80eb09e6 0x23240608ae509fa 0x3c41cf8199145a))) (q (q (w 0x28c063809b0a82 0x15b407c806b017a 0x14bc0028009000e 0x1e11d80310a3a) (w 0x3404239817d18ad 0xc428e85390a7e 0x2682004c4fd0962 0x14742bb85370216)) (q (w 0x25b201ec4fd0962 0x21e4464866d0a8e 0x2d840de81d1106a 0x65408e80e30162) (w 0x13f4258851d0a5e 0x1fdc004803d110a 0x2214624803110f6 0x13dc3fb8009007a))))) (q (q (q (q (w 0x1c43d80310a5e 0x216c12481b4807b 0x150c40b81cb0002 0xc429c8885007a) (w 0x1b744c3406b800e 0x1ae01e800100d6 0x1c01885751109 0x289420583ec8137)) (q (w 0x442d8bdb09fa 0xf4035888f0d4e 0x1c43b80070136 0xfe401c8066800f) (w 0x13f408f819d07e2 0x315c37b811d030a 0x14fc29c851d1a02 0x2444e403989e6))) (q (q (w 0xc429c88cb100e 0xf636e89b88013 0x236c1d283670355 0x19e239809702d6) (w 0x2401e832f0491 0x150c413800110d6 0x14e40b980310a72 0xb7c13e40098062)) (q (w 0x180c12e803d85ae 0x2b940a080c280d7 0xc2c27980230dd2 0x1c340b282ef012e) (w 0xdb419a889c8137 0x411d88cb100e 0x2272051c00705fe 0x2f4427940bd8476)))) (q (q (q (w 0x315c2b784910f36 0x26c3c340c18a3a 0x14740608cb70f1a 0xcbc18f409b82ca) (w 0x232445989b90183 0x244c00288270136 0x15b43b940c785de 0xc7c06189470dd2)) (q (w 0x22cc0118163065e 0x2fb44c0830909e6 0xbbc06380ed0a82 0x21ac48980bd02ca) (w 0x2405180050476 0x1c018851d0002 0x6f40e888388013 0xc428e81428147))) (q (q (w 0x2f600280090ae6 0x15cc00380e90b89 0x2f43fc80050012 0x2ecc01c85c4818f) (w 0x1c018800101d2 0x1fe42b680090ae6 0x15cc1444039818e 0xc401c85410012)) (q (w 0x3ae0cb811c818f 0xe407680c70ff2 0x9244484039800e 0x20644dc885d1032) (w 0x206a063c9610ae6 0x31a078c1d70396 0x31e01c80090002 0x31a07cc1cb1031))))))) (q (q (q (q (q (q (w 0x14bc57540c78dba 0x1c7c4504107914e 0x41c220841100fe 0x163428884c3112e) (w 0x14bc06388a70b16 0xc4004803901f2 0xc241f9887c818f 0x11cc0f6828d09e6)) (q (w 0x206207cc0050ada 0x75c44840c7818e 0x20da083c0390012 0xb243ec410b8382) (w 0x9044c583a10782 0x42c2b680f90eba 0x2fb418682f10046 0x754083835f11be))) (q (q (w 0x14004851d032a 0x150400380ed0072 0x229a07cc031018e 0x150c07c88df05f2) (w 0xc42978039018e 0x19a01cc009000e 0x14fc002851d0ada 0x242b98031017a)) (q (w 0x19ba033c0070072 0x1b9c3cf8723031e 0x13cc07780dd012e 0x13f41d283a30922) (w 0x15b40b58b61064a 0x147400080670136 0x59400485730062 0x1c01c800505de)))) (q (q (q (w 0x19bc2d081f88013 0x1bc4371879f0e2e 0xd5c0b183650186 0x260418484f30046) (w 0x1400480ed0a86 0x1c01c816505de 0x1e018851d0002 0x13ea004c7b50ff5)) (q (w 0x12f43674007800e 0xe62a6809e8063 0x192033c60308b9 0x2502032c64f0c86) (w 0x190c33140978c6e 0x126c1bc8953007a 0x1a9c31486c50d8e 0x4c00b409b8d26))) (q (q (w 0x1fe205ec00f002a 0x79c2d440c79492 0x1a4c4a986c881f3 0x13743018664820f) (w 0x4b6179813e8217 0x4fe1ae81f3060d 0xa8a0a0cd0109dd 0x4c04c41438026)) (q (w 0x5f616e87f68133 0x1a4c1c08a6d1335 0x18044ba8262830b 0x9620c7c203184e) (w 0x1bc20ccc22900da 0x16320d5c0d701ce 0x1a442e641cf899e 0x7864d685ff0c46))))) (q (q (q (q (w 0x22b44778bfd1041 0x7ee451800683db 0x13cc48b80d116cd 0x3e45ce4217830e) (w 0x8606880210632 0x61c10b8695122d 0x85e297830481f3 0x75c4168b4f1019)) (q (w 0x243c0f28089032a 0x21c436e86db1172 0x8a6003888b0002 0x846018cc91019) (w 0x10641f5860301b6 0x171c07c88eb0816 0x247417682f7189a 0x1b7c4878bdb0cde))) (q (q (w 0x11a4307860909ee 0x21c446b860d0c16 0x1a4c35381fb0002 0x1c44582291246) (w 0x34408e880c8043 0x7941508321032a 0x8a449180211172 0x1c445800110e2)) (q (w 0x241c00e833c8043 0x76279811f1942 0x79c1018859122d 0xc6c1c6882c81f3) (w 0x7434980d101c6 0x3e436e86df1246 0x13f433782ed05ee 0xcb4194880d1172)))) (q (q (q (w 0x1834238860f0042 0x222c000887111ae 0x23b427d81fb000e 0x38c4034001800e) (w 0x18fc2e94007904e 0x9f44fe88d2803b 0xb5c32286628043 0x16d207cc9530d86)) (q (w 0x9f20fdc6230bfe 0x254413e42298c62 0x36c04d84088477 0x2b74541823a8483) (w 0x97c13182b112a6 0x80c04086010477 0x1dc03687be8493 0x8ee101823a84a3))) (q (q (w 0x307a12ac1ab08e5 0xce2dc85b50066 0x3e2141cb3b12f9 0x1b41f440f9899e) (w 0x17fc11d81fb00ee 0x1ff203bc2031076 0xb5c5454117822e 0xffc2db423b8c86)) (q (w 0xecc01e42898c4a 0x30345418032851b 0xe0c32186348543 0x17c3eb42a38efa) (w 0xb3621180128593 0xb3e2a4854f04f5 0x180410284030b6d 0x19c433e85b885bb)))))) (q (q (q (q (q (w 0xbce158823485e3 0x13ca17cc26304be 0x135c2c843058b42 0xcf626a86668643) (w 0x199a1aac19f125d 0x1df44bd43578c4e 0x7243be83d886b3 0xd660e4835886bf)) (q (w 0xd641d782d507ad 0x105c64243598392 0x8c27943638832 0x7e21b2c30b1a2e) (w 0x7e6184830b06ba 0x7ea001c39b0005 0xd7634889ad0d06 0xdec1c7803d14ed))) (q (q (w 0x133c26b8a9286d7 0xd741c881e10d52 0xe644fa41e1935a 0xe0e143826c86df) (w 0x2a3201cc5550071 0xd343904391898a 0xe9e2a481428743 0x20ca1dec40908b5)) (q (w 0x65408e43c1838e 0xd4c1cc83d307bb 0x3a4177830902d6 0xf545378a4687e7) (w 0x101c1c28c4687eb 0x16cc2da8035041a 0x166434886230be2 0xfde15885d6841b)))) (q (q (q (w 0x18ec6088a410cbd 0x311c20343f994ae 0x197a204c20b07fb 0x1c8456944138c6e) (w 0xfe4405441b869a 0x199a20ec0010bb6 0x291c1ff8a93099a 0x108e2da85b30d52)) (q (w 0x10f643585eb1215 0x108a21fc97504c1 0x1a443c083db0d06 0x176c1fc44238c46) (w 0x249c52389948887 0x30e4311878106ea 0x243222ec6a70bb6 0xc7c41581d713de))) (q (q (w 0x1174437832f06b2 0xc7e000841d0886 0x107644385eb10b5 0x110c22ec45d10dd) (w 0xcbc113888888c7 0xc7c00484630886 0x1022004c0010d62 0x8342da85b30702)) (q (w 0x21b434885990c46 0x16ca106c5db1732 0x7ec311820507fa 0x30a18fc6910b32) (w 0x13c41b2830902c6 0x2022061c2ef01da 0x21b20b1c8010846 0x211a1b2c8650846))))) (q (q (q (q (w 0x199a1fec83f0846 0x188c4c18c930936 0x3b430944098d22 0x204156889f04c6) (w 0x10244738829149a 0x27441ec83d103ae 0x58c1b2832f05ca 0x17942ee80010bb6)) (q (w 0x1fc20b1c0090002 0xae432f42ad92ee 0x249c3118469887e 0x7b441489750102) (w 0xe1c1ba86b1102a 0x197c311890a83db 0x20421f82b90216 0x11c61778a36887f))) (q (q (w 0xe1c1a98963055a 0x2400085e502c6 0x249c4ba8996855b 0x121e1ba87f51012) (w 0x2392245c99710d9 0x122c4f7843f0682 0x17742f285db148e 0x7b41ba89270002)) (q (w 0x176c0b182ad090e 0x2400085dd0bca 0x249c4ba846883db 0x216c4c389370102) (w 0x1ac40f6887f0fee 0x176c0b1838106ea 0x2400085dd0bca 0x14bc34189e682c7)))) (q (q (q (w 0x1a4431189830f02 0x58c2f1800083db 0x17dc1fc40098012 0xab62fe842282c7) (w 0x227a211c4dd1289 0x118a21fc897055a 0x118e00085e5046e 0x1ec2234c19507a9)) (q (w 0x121e00a800f0026 0xd9422185dd08b9 0xfe444443658bb6 0x225c0b188a088bb) (w 0x89e19482268917 0x5f608c80e902f9 0x12364c085a309e5 0x183c3068c1b1115))) (q (q (w 0xfca247c005066a 0x46442d885d0662 0x1c2a1f9c00908c6 0x1b2c31589430ce2) (w 0x176c22e8ba50a5e 0x124600085dd0012 0x102450186e51051 0x15cc17283fd0226)) (q (w 0x13ec00085db0ace 0x44e004849107e6 0x13dc089817d091d 0x1b4a089c00908c6) (w 0x2e941cc852f17ca 0x10fa0bec6a702d6 0x253a089c4910226 0x41b28329042e)))))))) (q (q (q (q (q (q (q (w 0x221a089c4630226 0x176c22e42178d9a 0x1b3424543658bba 0xd9600085dd06ca) (w 0x205c372823b1109 0x85c366885b10fe 0xe1c501892706ca 0x227a10bc3530702)) (q (w 0x85c42e8975132e 0x42ed892706ca 0xe041ba835308c6 0x249a089c0090226) (w 0x85e18f865f0c7e 0x2aec444893705ca 0x85a18fc5db0d62 0xb9444f88a10c46))) (q (q (w 0xd961ed8a46842f 0xa8619482030541 0x8342f1817d063d 0x10ec00085e90bde) (w 0x85a0bec0090226 0x8342f1817d0bb6 0x44c21d85ef0bd2 0x1b3410b417d8002)) (q (w 0x2418f817d06a6 0x17a410685e30bb6 0x4089843b0bde 0x17bc2f4820d044e) (w 0x26089843b0002 0x197c354863d013d 0xa541478c470f02 0x16642da8ccd0b66)))) (q (q (q (w 0x22d445b86910c46 0x176c11b85eb0bca 0x5f624680008227 0x206a106c36b0071) (w 0x14bc106821793da 0x22d40b486230f02 0x1ac462788b70bba 0x44c42f88790bb6)) (q (w 0x44e00480010d4e 0x1a9c2ee8bdb116d 0x720b4c0090002 0x83634b827d1422) (w 0x27c31f84cd0cb9 0x1e041ed86a904fa 0x112c1fb42958c46 0x254c31f865d0cbe))) (q (q (w 0x302c2d983ff052a 0x179445688b70b32 0x188c34985db0bde 0x2ce4228806a852b) (w 0xb5c456865f0cce 0x22dc4a983790bc6 0x16d434185990f02 0xa5442f82030156)) (q (w 0x176c0b488b50c46 0x44c34980090002 0x1ae315827c8013 0x19dc339814d0a59) (w 0x5a6158865e8227 0x5a214ac5e10f45 0x2dbc1c741698572 0x188c34886a712d6))))) (q (q (q (q (w 0x333414785b48573 0xae41bd8ab2863f 0x17c45d1436b9032 0x1b2c355822886eb) (w 0x8a62a9838f0d92 0xa220f4c1e9060d 0x143c63942898bfa 0xdee1968ca886f3)) (q (w 0x32f20fdc69103f5 0x1ac428f43f38bca 0x63e194818e87ef 0x792010c3770041) (w 0x36409641e58652 0x4b6196824881b3 0x1da124c32f06b1 0x1a441144077865a))) (q (q (w 0xb1e163888e8453 0xa821acc3df06c5 0x88415342a18d2a 0x8fe1d8823e854f) (w 0xd6a03fc55300fd 0xcb40a3435b8aa6 0x15e1968056828f 0xa8a03bc69100ed)) (q (w 0x1dc0a342a3870e 0xd8e1f88a58828f 0x1aa02bc07700ad 0x1de36486cb0d56) (w 0x191433243df871e 0x17c09143fd899a 0x1b5221fc1ad0813 0xa3632089c5051a)))) (q (q (q (w 0x254a22ec5fd12bd 0x135c623865d0c7e 0xdd42d9820b080e 0x188c34985f10b32) (w 0x90408b80da86eb 0x188c2228296822f 0x906300899f09ba 0x45e196812d022d)) (q (w 0xcfa096c63715b1 0xacc36a4297856e 0x190c31185fd0cbe 0x1116353878112a6) (w 0x158c35582990059 0x2002016cc450d96 0x38c40a44639436 0x6f42c6448b8fea))) (q (q (w 0x123e0768818891b 0x124641080ed10fd 0x125644480ed1055 0x268a254c0ed1051) (w 0xb61c68553005a 0xe360eb832b1355 0x12b640580e31055 0x21ba258c8c110c9)) (q (w 0x12d661c886d0bba 0x12de43585e51219 0x230425885e910d9 0x462784b48963) (w 0x176c18f8a42898b 0x166431186910002 0x19ec00e44c7898a 0x254c2978169135a)))))) (q (q (q (q (q (w 0x16cc1f581ed09de 0x131c31186910b32 0x5a626280010bb6 0x40b486df096d) (w 0x17940a141698012 0x15242a7864103e2 0x2e6426e8bc50cba 0xdd20f6c6230bb6)) (q (w 0x40f684c7088a 0x8320b4c169098a 0x2f6a0f6c03d13ee 0x1774444420d8d06) (w 0x25bc4864375910e 0x2400086df096f 0x1aec40544c5989e 0x23a40be849501d2))) (q (q (w 0x42f485dd1142 0x335c246882882fb 0x59447380c309ba 0x5f448a889f0bc6) (w 0xdd400284c50ae6 0x227a061c001189e 0x30c0be884710c6 0x240008c4f06ea)) (q (w 0x14bc5e240c3898a 0x5f6061816589de 0x25ac1a989dd06d5 0x2ac2d981e70cfa) (w 0x176c4f7817d07d6 0x1a440b483b90002 0x5f600480c30c46 0x209a1b5cce703f5)))) (q (q (q (w 0xdac33e82b917da 0x22744b582ef06a6 0x30c311869102fa 0x2b4a15cc00902d2) (w 0xdac33e8ab30686 0x22744b582ef06a6 0x241dc82b902fa 0x30c311869102d2)) (q (w 0xae636f888482fb 0x30fa0bec00902fa 0x125631186910d4e 0xdac0f8867d0525) (w 0xbbc2a4854f06a6 0x1a444508bc512d6 0xb34120436b8c46 0x12444bf83ed0102))) (q (q (w 0x154c24a80ed0162 0x178c5e285490a9e 0x5a400084f706d6 0x5f42b98c4f0186) (w 0x78432082ce8483 0x108c32e82d70452 0x22242f1887f09ba 0x188c627817d0482)) (q (w 0xee400085db0186 0x202a061c1690012 0x20a20bec8090bba 0xfac0b241e18bba) (w 0x131406182030156 0x2bbc13e40ab82d2 0x23a20b2c69312a6 0x2452120c5e90bba))))) (q (q (q (q (w 0x90612088e70bc6 0x247a166c0151079 0x271c59681e183c2 0x15cc06186b10d4e) (w 0x313c0be80090156 0x2cdc0f040098002 0x2407185730d62 0x30c0008c4f02fa)) (q (w 0x124c08b40098156 0x313c12041178a22 0x427b8009022e 0x2605580c302d2) (w 0x4c00a800f07d1 0x153c341878101f2 0x80c1ae81fb0a92 0x5a406180ab0012))) (q (q (w 0x1a0c33a86c88013 0x30e35486c48157 0x3e62a4854f119d 0x208a0b4c2b304f9) (w 0x31dc39641e18aa6 0xa1c19b82250e46 0x47c46d82a9120e 0xbbc4c0816b064a)) (q (w 0x28e051881a83f7 0x52112c1ad1831 0x12fc02742878296 0x2b0a1aec42f0bb2) (w 0x2f0c493436b85de 0xb940b5839907a2 0x2044e7442f865e 0xcbc1e84491865e)))) (q (q (q (w 0x79c61a449385ca 0xb9419483d0897f 0xca40fe8314898b 0xece1d98be6898f) (w 0x13261c2872101e5 0xed635383b514c5 0x1da265c6a91359 0xebc36a4077924e)) (q (w 0x13ae07088da89a7 0x1bba276c4d70b0d 0x1cd406a80e5120e 0x474090839d0736) (w 0xe6e177816b027e 0xc521cec64b09a5 0xca44cd82030d0e 0x2b540bb44d38702))) (q (q (w 0x14760b588988a27 0x1a9c53c8bdb11ed 0x147e00488e10012 0x263a290c92902c9) (w 0x24e417286a70bfe 0x167435886df115e 0xcbc1a045298d22 0x220452686d48683)) (q (w 0x23d456c8637187a 0x147c0b188f710ce 0x58e00488990012 0xab4666867d01e5) (w 0xd341d085fd088a 0x1a442ce86b11272 0x58e004851f02c6 0xe8600488f3013a))))))) (q (q (q (q (q (q (w 0x2264113842f1101 0xc22217c0090742 0x11161a98387192e 0x97403380350931) (w 0xf540ca812100a2 0x102c1cc8213088a 0x145427e816b064a 0x2264177842f1006)) (q (w 0x89c30182e51102 0x241d0851f09ee 0xe8400488f30a52 0xd600488f3013a) (w 0x270c04ec8631081 0x13742b9843b12aa 0x147c0048163115e 0xefc56143a1806a))) (q (q (w 0xbbc1d088030736 0x58c45788f91186 0x27a21d0c00910ce 0x46c0bf80f90766) (w 0x313c47b8cef1082 0x219c35383a11102 0x23d40b188af006a 0x25542c341638012)) (q (w 0xe8626e85730876 0x58e00481631131 0x17f432e864101f1 0x1ac449c8bc509ba) (w 0x240b183b38b3a 0x1b4a0b1c0350a3e 0x190c07c80770ce2 0xb944bc810b138a)))) (q (q (q (w 0x180c26e89cb0d4e 0xe6c0ca8c4880ef 0x230c27b83a11006 0x1dc45788f511f2) (w 0x2428f803502c6 0x3e4146809c8743 0x1dc45786030742 0x2428f803502c6)) (q (w 0x14f204ec0091132 0x1c5c028845b07d6 0x102c20c86e30242 0x47427e80df01a6) (w 0x208c08b8803034e 0x177404e8881138e 0x22bc62788f70b2a 0x13dc26e860300ee))) (q (q (w 0x8dc01a851f1186 0x1a9c00488f502c6 0x2763388ad280ef 0x1da069c1d71759) (w 0x2401a851f0766 0x1de301828c806b 0x37e45b85dd1169 0x45e44485e310fd)) (q (w 0x2f820b1c3c110bd 0x142c27f428d876a 0xece0d0811c8743 0x4c00780150eb1) (w 0xefe2f285c6876b 0x2a9a0c3c3f1030d 0x19dc27f43c18c7a 0x15242a783b4885f))))) (q (q (q (q (w 0xf441a88a46876b 0x85610a87ec888b 0xbbc06a80e5064a 0x174402682308933) (w 0xdc4523451f8ba6 0xdc64ef87af112a 0x3241a2816d02a9 0x29f428045298312)) (q (w 0x17c55b8bdf0312 0x26b440187e311e2 0xd426186a911c2 0x161c2c581c1038a) (w 0x15242c384dd0a92 0x14d62a489488a63 0x201447180e30811 0xb0413e4539904a))) (q (q (w 0x32c280869b185a 0x14e43f2453f88fe 0x14d432d864f0a7e 0x5440c4818d0316) (w 0x6540de81c1006a 0x161c2c581c50a62 0x152436286c90536 0xa34296418b8d52)) (q (w 0x62e2a486a90316 0x140c3f284dd0a71 0x19c433b852d0312 0x71401a85310316) (w 0x161c35481bd0382 0x6262a4858b032a 0x55428080110869 0x10d20c5c3450a52)))) (q (q (q (w 0x19c4573418d8096 0x2f6c0c5c18b0d92 0x6242738bdf038b 0x1aa423f858b0396) (w 0x240a1a2c5350a92 0x26b44808bdb1632 0x220c34986c50c32 0x24042f483f111be)) (q (w 0x26b41a288e3104a 0x15242c586a90396 0x4521a2c5350012 0x1b2433880cb0096) (w 0x162c2738bdf02da 0x1524354814b0312 0x238c20487e482db 0x24402888301d2))) (q (q (w 0x6540ed89a302da 0xd1429a81890b16 0x15242c384e30d52 0x1a6c5be84fe8a53) (w 0x2f7c2f483f10316 0x2004402880909ce 0x6242c384c308fe 0x1aa44d685350012)) (q (w 0x15242c5852903a2 0x32408a4531868a 0x62c34d80cb0096 0x1aa423f84e717be) (w 0x15242c581d10312 0x17c2f481e28193 0x3243f2890111c6 0x26b427185290a62)))))) (q (q (q (q (q (w 0x15242c384c30d52 0x62e29a83450012 0x162c27180c903b5 0x5b40c485490b0e) (w 0x3240e581c48193 0x1aa423f84e717be 0x3260c485490b16 0x62c0b6c03511e1)) (q (w 0x15242c384dd0192 0x62660c88e08193 0x200c3f1819d09ba 0x200c0ce81888317) (w 0x23c41cd88988313 0x230c47c81890a16 0x7444578803033a 0x32447a818b0b1a))) (q (q (w 0x1aa42a489a31102 0x1aa42a489ad0fc6 0x6262a488411692 0x52429686770519) (w 0x52635485490312 0xaf45318bbf1311 0x62634c8ae913aa 0x22bc0c5c69912b5)) (q (w 0x6240cb81a71082 0x5240b688031046 0x5b20a4c5490d52 0x52606481490a1a) (w 0x6260d6819f0fa5 0x62441c819d0fb5 0x18ac1c286ca8313 0x22040048882833f)))) (q (q (q (w 0x1f8c02f88e0838b 0xa3600487b683c7 0x2c621a2c41f09fd 0x12f4331438587e2) (w 0xd1628583448737 0x48c51189d710c9 0x14c6285855e8a53 0x14d639e8009119d)) (q (w 0x41608280850279 0x323229cc68909fd 0x3c2c7853f8976 0x29ac0878109020a) (w 0x154c2a7850d03ae 0x4c21a41058a92 0x19dc2bd45418972 0x2ba427f87210786))) (q (q (w 0x75c2c785410d32 0x4142a4854f0a1a 0xf941f384fe820b 0x4c00a800f0787) (w 0x15242a7850d0a83 0x4140db81050d36 0x41628681d70b16 0x24aa2a2c50d17b9)) (q (w 0x542a3c3e507ce 0x143426884d90026 0x163a26cc5490a9e 0x4122aac50d03ae) (w 0x4162aa854509b2 0x4141c6832b0f05 0x19c449d410583ae 0x4161a08104871b))))) (q (q (q (q (w 0xe821a0c671085d 0xf9c04a83a18d32 0x14c400780150026 0x1434064810514ca) (w 0x2c08a410583ae 0x191c2158b6a885f 0x13ae1b484ea89b3 0x6609080190239)) (q (w 0x8142dc802b04b9 0x33e4026833e8a63 0x7a61b381e88a8b 0x1586340868d09fd) (w 0x9622b1c00911e5 0x90a2b2c32905ca 0x7ae0f58295050a 0x1ecc19282f50e59))) (q (q (w 0x9e419342858c72 0x16f41d04279843a 0x15ae286858e852b 0x11022b6c6dd0f71) (w 0x1e02207c4af081e 0x37430344418d4e 0x15be25c8434895f 0x12122b8c1a11605)) (q (w 0x434280457581d2 0x39c37745778a1a 0x215c1ec457981ae 0x7b45b5458987a6) (w 0x17e434186ad0d5e 0xe520f6cbdb0c76 0x165e1a18271075e 0x15cc4ab83f111e1)))) (q (q (q (w 0x167e06a86e68b37 0x26021e0c42b0781 0x12f428045a181c2 0x16a60318a74897b) (w 0x16ae34d842b09fd 0x96a23dc32d08f5 0xcf22e1c32905ca 0x17fc333433d8c5a)) (q (w 0x6a409145c58c4a 0x42428245c78fee 0x25420f800e8b93 0x43c08487fe812b) (w 0x172e15e827c883f 0x9ea2e6c1cd16c5 0x32453482cf0642 0x133c26b827a8643))) (q (q (w 0x178620589408baf 0x199c332829b0b95 0x1841f9429b8686 0x1f5c0588bce8b97) (w 0x75c0ec81d10fee 0xbd410a45f3832a 0x724562835e842b 0x516205814486bf)) (q (w 0x104a2fdc77d102d 0x14ac1ea44138c32 0xebc35686d08c03 0x2b3431d823104f6) (w 0x1a5c52b85450842 0x21fc44485990e1e 0x17ac20e85ef0bca 0x107611b80010bb6))))))))) (q (q (q (q (q (q (q (q (w 0x221c2058595077d 0x199c31b86251126 0x220c0ef8889148a 0xefe26a8237083a) (w 0xee444289b30ad5 0x2a6413c82848ad7 0x16540f5c1eb15b2 0x222c1df85fd110e)) (q (w 0x179443b821d0a1e 0x107444181df1112 0x102c5474279846e 0x1a6456c87770c6e) (w 0x5145294285843a 0x271432f827b0c6e 0xa1444385fd0c4e 0x77c44485e510ee))) (q (q (w 0x220c34c870b046e 0xb8c3854145883a 0x220c34c8145050b 0xa244434145883a) (w 0x90c31b81e7152e 0x51413c82c3137a 0x77c444821d0bca 0x220c34c82370a1e)) (q (w 0x1f5a0a2c877083a 0x295c17488890b96 0x87464542438586 0x2b64209838484f3) (w 0x21fc11b88890c0a 0x27541dd43bf8b3a 0x21fc2f783bf0c76 0x18ec2f8865e8827)))) (q (q (q (w 0x86431b8c8a8b97 0x172c4448219843a 0x172e43f85ef0c4e 0x22142b586ad0bad) (w 0x221c1df841317b6 0x17bc121870b0b96 0x1a6443b814510fe 0x22120a2c41d1106)) (q (w 0x1b6c44242438776 0x3cc2f98242877f 0xcc467583d107ae 0x1074441869910ee) (w 0xa144448237028a 0x3ce20e88830d32 0x6540cb85fb07b1 0xec419888350242))) (q (q (w 0x18c38586d504e2 0x295c31d81df10fe 0x1a640a287f701e6 0x3ce20e8883046e) (w 0xd920a2c4d51719 0xf020efc2db124e 0x189420642858d36 0x294c498843486cb)) (q (w 0x220c00088808783 0x223a209c50d081b 0x71220ec6db191a 0x8d4248453f8a7e) (w 0x74c27280a706f2 0x3cc42d898707b2 0x1a6431d84c915e2 0x107443c86570c86))))) (q (q (q (q (w 0x220424d81c50dbe 0xde629f82cf110a 0x2c420ec1a90239 0x221440b83790fee) (w 0x9ec167854d1102 0x10ca1bcc49b0a7e 0x90a272ccf90a8a 0x1b74447424386f2)) (q (w 0xe5a2b5c3790a7f 0x329c1eb834302ce 0x216c172898707b2 0x694204439790f2) (w 0x205c1cb87f70162 0x2aec2f785d70a96 0x16041bc849b10fe 0x90c27187d70b0a))) (q (q (w 0x90c26e856b1102 0xe5e23f85568487 0xefc2eb852517b5 0xefa204c379111e) (w 0xefe1bc888f09ba 0x15ba292c56f14a5 0x1a6452985230096 0x1b6c44285810bae)) (q (w 0xefc2048379111e 0xde62de892a8097 0x12e121804b0819 0x90e25d84b906f1) (w 0xdd21bcc9270559 0x132c13d43bf989e 0x199c1fe804b0813 0x176c0ef8379028a)))) (q (q (q (w 0x1022206c3bf0c46 0x514333804b099a 0x10261df86230bb6 0x100c42d85e507ed) (w 0xefc311859d05ba 0x17942cc888887ef 0x12ee2ed885b063e 0x714442850b0191)) (q (w 0x31d408887fe8a47 0x117c1f6850703b6 0x142c26e809504f6 0x26b419081118a9e) (w 0x2214291850b0452 0xb9c1fb840d0bb6 0x12ec01e86ab05ae 0x7141df86910c46))) (q (q (w 0x103443c86df0812 0x22141a282ce8453 0x1a2433e81c50dbe 0x188c2fe8691063e) (w 0x1a0c4d681df10f2 0x17f43118691063e 0xc842a98110863f 0x71444285230a16)) (q (w 0xf435589ad0dbe 0x21e418f82dd05ce 0x4462fe862303be 0xae608884230571) (w 0xff413d804b0185 0x21e41bc81450cce 0x188c2fe81110572 0x1a6420d40c38d22)))))) (q (q (q (q (q (w 0xae603c8b928223 0x137428582cf0b0d 0x323216ec1c5110a 0x30c4438229012e) (w 0x71421288890816 0x1a6414982dc812f 0x2c42e340c3838a 0x127c22c80510572)) (q (w 0x294c27f827b09d2 0x71434c80c3012e 0x8a6440804b102e 0x143c3fb80b10239) (w 0x71444082290573 0x262415c83408453 0x205c0cd822914c6 0x2ba415e80c3012e))) (q (q (w 0x25e35381c5191a 0xf7c365811300d5 0xe3c4d7827b0a9a 0x20d45788ade80d7) (w 0x323415e806b012e 0x25e0e280c315d2 0x3232061c2e91911 0x25c0e282298c82)) (q (w 0xa162f88284812f 0xb3c06485d70b0d 0x132456f42b98826 0x9f431582dd8d96) (w 0x19dc34c89bf069e 0x32343218ae914c6 0xb7218fc6a7038a 0x1a6418f827b0c52)))) (q (q (q (w 0x4ac27f42dd838a 0x19dc2f0831f8a12 0x216c4c3857b12f6 0x21e407984c90e16) (w 0x25c43f86990bd2 0x22240e28c8d0c6e 0x220436f86a717b6 0x21fc2f482b9110a)) (q (w 0x205a190c887012e 0x3234321806b1782 0x220450587f7038a 0x25c19082cf110a) (w 0x7141dd42dd85ba 0x163c025858a868b 0xd1627b834486f3 0x15ea1ddc6990e15))) (q (q (w 0xefe34c83bb0992 0x27521efc5ff0cc1 0x1a9c3698a63057a 0xff61a5816887ef) (w 0xe3c4018bbf1045 0x1634365850d032a 0x262426b86290b0e 0xaf40a483f7119e)) (q (w 0x8a4646869901f2 0x23cc01a88f115d2 0x3e636e86df11fa 0x4de19781bf026d) (w 0xbe01784a3080d 0x21fc41080fb1001 0x1036072859e8813 0x199436786af0079))))) (q (q (q (q (w 0xd0c14881688827 0x2014070882482d3 0xb0c332441b9106 0x10cc10984b9048e) (w 0x33e42a2833f0c76 0x1a545d044238be2 0x128e0318bf48867 0x16ea25dc4e713d5)) (q (w 0x101634a820b080a 0x2942283c1a70245 0x2440245238d5e 0x2443445579006) (w 0x28fc45e456b90ce 0x30a2183c3071156 0x7b442f40e181c2 0x1ddc15589408adf))) (q (q (w 0x2f6c15989fc8557 0xdf4263459f962a 0x5162fe8144898f 0x17222cdc50d0b35) (w 0x1a4c26945c789d2 0x17262f48b8889a7 0x148a14dc1690535 0x179c2d445238d06)) (q (w 0x172e02f8cc48b53 0x2482294c1190a51 0x246a2f3c8ef0bc6 0x2c522f9c9210bba) (w 0x178c45045fb89ba 0xcd44534607912e 0xcd600280091022 0x182640880e9111d)))) (q (q (q (w 0xc944c0823d03f5 0x7ee00080e905de 0x8f6418823b06ed 0x80c6138a110b85) (w 0xd921bbc5990866 0xf9467c436587fe 0x54009800f0b87 0x42ed84210c17)) (q (w 0xac428f460d8b32 0x19c431d86610ba6 0x176c306862506ca 0x7b42cc84dd0002) (w 0x183e3568bda8c1b 0x1832246c54b0919 0x152c609460d8c1e 0x187635c84f08c23))) (q (q (w 0x309c05888170d9a 0xb94333862704fa 0x42ed88150476 0x17945b9811909ba) (w 0x12b4527461f8002 0x184430f862f9056 0x18c608c860d09ba 0x9f231acb731035)) (q (w 0xc6c34582fb0866 0x1a5410183890867 0x47406880e910f2 0x57c2a5858d032a) (w 0x179442f823b0c6a 0x176c36e8631116e 0x18c630684dd0002 0x217c0a38aa310f1))))))) (q (q (q (q (q (q (w 0x1fec45b83010bca 0x9f461387f6828f 0xb9433386271546 0x1fc42f287f50476) (w 0x176c06986111016 0x1b740a3430189ba 0x42b986310602 0x161a318c60d0876)) (q (w 0x137428880db1456 0x1a5410184328c7b 0x3440718609047a 0xf742c6423d9022) (w 0x8f4278852f0867 0x21d411d863d1022 0x2431889210bca 0x183426e80010bb6))) (q (q (w 0xfac37481408c63 0x14402c845b15c6 0x2d243ec81890242 0x20642a5848d1826) (w 0x137400085db16e6 0x228c00488a7000a 0x105c20c84fd0816 0x18c430688a109fa)) (q (w 0x16418086f880b3 0x240008631114e 0x179442f40598c1a 0x8f419a4141916e) (w 0x179443a823b0c7a 0x176c00489231242 0x116a11ec60d0002 0x42ed824f18a6)))) (q (q (q (w 0x2f5a127c28907fe 0x3a430e4301938a 0x9f4613827b0d9a 0x8ec4e28099013e) (w 0x199c313814500b2 0x1b7426e80010bb6 0x176c0a28301047a 0x21e213dc0590002)) (q (w 0x47449780d117a6 0xa6c1a486710312 0xf436a841300ee 0x1b743fd809f0c82) (w 0xb9402c80010bb6 0x137411e824f05ce 0xf1c36a403d84f6 0x50c03bc9c50c82))) (q (q (w 0x216c1ac8a4b0912 0x21c407380e901ae 0x13c42978c128313 0x74426e85db0312) (w 0x164000861f09fa 0x183443786dd10be 0x39c62e4189847a 0x119c23687f510e2)) (q (w 0x170420c8c5f09e2 0x21bc0c4853309fa 0x401e885d0fea 0x8f4306859d0876) (w 0x1dc0f8403d800a 0x18bc0e88a4b18de 0x7ec44486dd0282 0x8dc2f2880b1142))))) (q (q (q (q (w 0x183400085db007a 0x2ea201ec23d00b2 0x51a02cc62705be 0x46421d857301a6) (w 0x8f430680010dba 0x24240403d807a 0x1de01e80010bb6 0x5060e882a307a9)) (q (w 0x2a8c44487790989 0x190c39081411056 0x42c00485f30c5a 0xf425a82e50cce) (w 0x50626e80010bb6 0x5040f886110c5d 0x34c00485f300ee 0x1de01e800109ba))) (q (q (w 0x5f40048b730be5 0x506000803d01a6 0xbbc366836f0645 0x22457c8887028f) (w 0x17740a0882903a2 0x34c172817d00ee 0x1de01e8001096a 0x17cc03b86dd01bd)) (q (w 0x1de0008009007a 0x22648d85eb10e9 0x295c42f85eb1169 0x176c04486dd162a) (w 0x18ec4e487a481a7 0x13742ed80d301b6 0x36e52b8b1481a7 0x34c40886dd0ff6)))) (q (q (q (w 0x137400085db0012 0x174a01ec077007a 0x1a5c34189fd0562 0x18ec58a8bdb01a7) (w 0x1dc26e80010bb6 0x50431d89f88283 0x42ed84dd00ee 0x182c2f48b4a80ef)) (q (w 0x27e426784d7090e 0x5062ed863b0c1e 0x101c005802b16ed 0x59c0ff866709ae) (w 0x2e6412082df0c4e 0x5062ed82710282 0x1b54258829713f9 0x59e31d81ed17b6))) (q (q (w 0x305a0bec4cf0981 0x197433286250496 0x4ec05889808313 0x79c101824d06f2) (w 0x16e42c085850a96 0x135c00984070c36 0x19c433e817d0312 0x134022834b0d9e)) (q (w 0x27f400580410092 0x16f415b823504fa 0x152c18341898daa 0x1fea0fdc2ef0012) (w 0x8f60e5881112ca 0x260406880e902f2 0x186c1a5839302aa 0x80c08b82ef03f6)))))) (q (q (q (q (q (w 0x1ab436782f103ce 0x138c00984070126 0x176c00484cf09ae 0x59c30382411732) (w 0x1b541f087210b7a 0x4400080770282 0x7ec30d41558016 0x3a411e81708497)) (q (w 0xbbc2ae898101a2 0x145c0e5830682e3 0x4c0b88ab90b1a 0x80c08b82ef0496) (w 0x101c04985b903ce 0xb9c1fe86710cfa 0x1994209829b0c4a 0x13dc00581550cba))) (q (q (w 0x9045cc85db0012 0x1c842de81670c0e 0x403b81410daa 0x7c42f1848682ab) (w 0xaec17380a482e3 0x29626784c10cca 0x8f61778009060d 0x120c11e81fb050d)) (q (w 0x79c1018205022e 0x5c430382411732 0x186a11ec00100ee 0x101c29883fd173e) (w 0x19f411e85b907d6 0x5c435686cf0ce2 0x55421b88d1014a 0x16f439083e10312)))) (q (q (q (w 0x2e642ed84f70daa 0x5040b386070482 0x20aa052c00100ee 0x213a0aac8210bc6) (w 0x6260048aa310c6 0x5540c48aa31179 0x5da0c4c0090002 0x1a2401985b9005e)) (q (w 0xd2c2a581130c36 0x2bec30d424b8686 0xc6c06880330d12 0x92c0c481170d2a) (w 0x5c430382410bb6 0xf8439081670c82 0x9f41a483430696 0x1dc0a080a50c86))) (q (q (w 0x72c08140338002 0x2d24049817502ee 0x45c008818903f6 0x79c1018205047a) (w 0xf841a583430066 0x181c1208b990e42 0x5c432189fd04fa 0x5040b380a50c82)) (q (w 0x145a019c00100ee 0x16342c3818903ae 0x13dc2938151029a 0x3b40aa409380ee) (w 0x24c30d854b1302 0x45c20385b30c9e 0x176c0f38203040a 0x9f430382411732))))) (q (q (q (q (w 0x29432081710c86 0x19fc33e867102ce 0x1dc0a080331552 0x2c5bb40938002) (w 0x16d4203802b0ca2 0x19c433e809305e2 0x2e642ed80331552 0x40a081670482)) (q (w 0xae052864300ee 0x72c0e08189022d 0x161c28b812f00ae 0xb9430384f70b1a) (w 0xac12084d70b8a 0x40a081671732 0x3b44c0403380ee 0x16dc0f38203022e))) (q (q (w 0xcc2a8849f02aa 0x904303802b0c4a 0x176c0a081671732 0x21d2015c0770002) (w 0x472019c8ef0bde 0x15609080550356 0x15e0068011010d 0x1de457802b1161)) (q (w 0x1f22049c3691269 0xc8a052c109021e 0x22920a8c339066e 0x28d43c0415581fa) (w 0x2fa0b3c6910c46 0x5c633986ad06ca 0x143447e802b1211 0x626121858e82ef)))) (q (q (q (w 0x2fa0c6c18d0681 0x1a0c65741ab89ae 0x115c24f80cc83f7 0x8162f284de819b) (w 0x1b8c17a869f15c9 0xa2c29e87170dda 0x16540c08b19003e 0x8f60d787ee803f)) (q (w 0xc6432a86710da1 0x5a41ca82fb068e 0xc4c1bd82590522 0x33441dc80fd0402) (w 0x92e45e88a7073e 0x9361cf8cf70625 0x2f6c367812d1241 0x82c48d88d50d32))) (q (q (w 0x92c43a82d1049a 0x6540158909114e 0x70442781d50fde 0x4f40e581d7117a) (w 0x82096c17701fa 0x213c0bf8b1b05c6 0x20c45a884fb0ace 0xac48980e30c12)) (q (w 0x244c07f811d0232 0x5fc3be40218056 0x6bc3f783b10386 0x6a441881b1117a) (w 0x244c01081a1109e 0xcbc1eb40218056 0x184c131417785ca 0x3d407d8251111e)))))))) (q (q (q (q (q (q (w 0xac4898a2901a2 0x8440880010bb6 0x3fa07ac8a701a2 0xac489817f85ca) (w 0x3dc3df40f581ea 0x328c27d41a981fa 0x7e4278871b0a6e 0x13cc17785a30046)) (q (w 0xcb445e888f1302 0x34407a832f114e 0xac48988dd1246 0x8dc01088110002) (w 0xac07f89128047 0x84408832f01eb 0xd7c55286ea835f 0x63c1728049046a))) (q (q (w 0x179c2f980810922 0x2ac40b08abe8363 0x2e5c427416185ca 0x3d40b081b08383) (w 0x40108811035e 0x2044e68a9a8387 0x70c55e82e50c76 0x204400085db0362)) (q (w 0x6be07a81af0042 0x3d40d781370381 0xac48984f70046 0x147a010c0211022) (w 0x159c4278171054a 0x33e4210840b09f2 0x248434b863b0b32 0x21d404480330bca)))) (q (q (q (w 0x244c00085db0042 0x3ec51440218056 0x1a43df402381a2 0xfec484406980e6) (w 0x166401988fd0042 0x22443a85e51242 0x242401088fc8067 0x43c08487be80e7)) (q (w 0x3d615982ea8113 0x2041018603186d 0x143c07b87bf084e 0x3f447e80211212) (w 0x98c32b826a826f 0x5c630182f916ca 0x180c0b8842505f1 0x43c0448201150a))) (q (q (w 0x2424287832d08f6 0x5c604088fd0042 0x180c489817f04c5 0x109c040832d133e) (w 0x3f428780f70f7e 0x4dc47e80211212 0x19cc5af413782e2 0x84439890882e3)) (q (w 0x3374484417f91fa 0x301a0d7c8fd0042 0xf3463341b18cee 0x4b448980ff14b6) (w 0x6bc12887bf027a 0x23f4196831302e2 0x7060848932835f 0x23f40108909035e))))) (q (q (q (q (w 0x3fa0d7c32d0362 0x75619681c39496 0x296c1e2864302fd 0x143448981d501fe) (w 0x24241898171035e 0x5fe47e832d0042 0x5fc0fe83bb01fd 0x6be47e80211212)) (q (w 0x6bc489850d1265 0x80404487bf09d2 0x23f4010890902fe 0x6be500891a82ff) (w 0x6645a941d58406 0xb94418853b03aa 0x143448980ff0392 0x43c03681390266))) (q (q (w 0x23f4010890902fe 0x5fe09b88ef065a 0x98c2ff86d709e9 0x14ec07f82e503aa) (w 0x3ec41880d1065a 0x23bc0bf80f704a2 0x5fa09bc8fd026e 0x2fa0e4c8fd1472)) (q (w 0x1404065842d09da 0x244c0e4852f0d32 0x2424044812f026e 0x3dc3df88fd0042) (w 0x244a09bc17f01fa 0x4dc09d850d0386 0x94419680fd0112 0x84484817f01ee)))) (q (q (q (w 0x14ec489413791fa 0x4ec07d850d1062 0x23f401089090266 0x4ce01487be81f7) (w 0x244c0e1832b01fd 0x143408481f682ff 0x7265d6817e8387 0x163c534860f0355)) (q (w 0xe7c193821d1242 0x24242868875117a 0xcac52541d58042 0x213c45381d503ef) (w 0x24240bf8137021a 0x1b3a0eac8fd0042 0x7544998685097a 0x24240bf86990a1a))) (q (q (w 0x246a0fcc8fd0042 0x1a404285c9080a 0x4dc09a8c9d00a2 0x1a240e488ef0386) (w 0x2a24280840b1266 0x75406581f9017e 0x84484850d0d32 0x16ea034c17f11fa)) (q (w 0x246c1f580fb061e 0x295427984f10086 0x23bc03480d10352 0x1a2433b85010392) (w 0x7e405f8a891266 0x143434c81d50196 0x5fc47e80211212 0x13a409981b080d3)))))) (q (q (q (q (w 0x4b2042c50318ea 0x844848089024e 0x248207dc06911fa 0x102c5ed85bd0ebe) (w 0xcc49985010d0a 0x84484813710ea 0x4a407d412d91fa 0x2424286812d00d2)) (q (w 0x23f407f89130042 0x21409c40fb914e 0x8448486990656 0x244a042c8fd01f6) (w 0x1a407d81d70046 0x2482011c08511fa 0xd04205820517b6 0x158454840858ce6))) (q (q (w 0xe4422386d70816 0x24244778c7d00c2 0x4dc01988750042 0x244c0e987ef0656) (w 0x23f403480fb03ae 0xc5c1e286d2825b 0x1a6427f85610d0a 0x109410289208267)) (q (w 0x21409681330816 0x8c0448125114e 0x4dc43a80211212 0x1a407d88fd0656) (w 0xeec3468a1c8047 0x1b5c20586950a12 0x31f40308391088e 0x143c097812b11de)))) (q (q (w 0x8448486990046 0xcac09b803310ea 0x244c47e81d30fde 0x8e03480fb03ae) (w 0xce21d81190a2d 0xa045a280ad05a5 0x15410d8247048a 0x1dcc23986e90e7e)) (q (w 0x316c45f8a090956 0xb4484889b16e2 0x2414463808d11fe 0xfc42f6859d046e) (w 0x35c07380d100c6 0x38c41280e91106 0x5b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,14905446628856175190060),(2,67),(3,8264843990133075779605),(4,16979255381),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(12,2147688453),(14,9076843046387410395302),(15,1182081070102621274382749162847808696671707142),(16,138546787311701),(17,138550613057660),(18,7674638256168252850309),(19,846777897163235461),(21,15100207189),(22,4340685745064434514545259200061461),(23,13423386765),(24,137455463948487),(25,119311373508633),(26,2072663),(28,9335047910077265846336),(29,797227850733527078),(30,1013420422916120600),(37,121510062096436),(41,1112492474403037332),(43,900812294652584073),(44,8560320698224448217257),(45,46731995848709),(50,1139542112129917085),(51,7969898772232433639560),(53,9334980341787996168244),(57,16913186940),(58,1044961020786090148),(59,123709420994624),(62,62871559003799853940744334),(63,1139534412461113501),(69,4612176961917619044372),(70,8412530502476195242009),(73,562979093835128857),(74,981902929958609095),(75,139101711269940),(76,119860593524790),(77,139101979713705),(78,16980549822),(79,981897982156210240),(81,8301899612812734611484),(82,8265109703064537825376),(85,139103456428220),(87,684593876228808725),(88,810733705034899477),(89,1139516820744904864),(91,85770296369245),(93,9298285048309339881502),(94,981897982155915292),(95,1135026966690889852),(96,1139516819939524761),(97,869299194304897169),(99,702645110458204181),(100,139103322202328),(101,1108005919353659542),(102,70126110248360382553465030),(103,968373436022988947),(105,9261337509272361509036),(108,29139138748435),(109,127558852673729),(111,1035953271506542656),(112,238706724847099912),(117,17044376592404),(120,1013398437112578076),(121,869293689833685033),(122,7084410009151618744464),(124,688193),(127,16913006689),(130,1139534415212847257),(131,1139548159443640494),(133,1071980419862626473),(136,139103590604993),(137,1103502869683200157),(139,1035937877538447412),(141,139102986346655),(159,454899300049502253),(160,123708481314921),(161,981897982156013608),(162,125907840344240),(163,58337164770942476756623385),(164,139103322202196),(165,1126020867819806867),(168,4094124087),(170,7121289988698641997957),(176,127008962519209),(177,8301791526421677801502),(178,1139531664151920812),(179,1139536612960993444),(180,12819341489),(181,4161200181),(182,16980295764),(183,66800272805682562840428701),(184,1130504673687797908),(185,123158188236896),(187,869299193029853337),(190,1071980420265459854),(192,468430992873914404),(193,106115691421877),(194,9335043399330276221076),(195,481942341511979081),(196,1013428677844263072),(197,137453383458975),(198,609140554521333660924820177096),(199,8449514115399096279176),(201,8301750990182512992398),(204,55617081744409742328144007),(207,139102986444973),(213,9298172442926567243900),(215,9298185902040550121545),(216,950360688592978068),(217,139104731586767),(218,105565196886068),(219,16980435151),(220,810731501515096085),(224,972895731106128019),(225,123709487784083),(226,139102583685172),(231,123709823770784),(239,139103590424753),(240,1139534415614607388),(241,900799095948648457),(242,106115020169376),(244,562979093835259945),(245,262474724200294795263449833510),(246,1892521),(248,1035947774888738918),(250,454892702778163205),(251,106115020095641),(253,9261373541367915528231),(258,56629546901545),(262,1892579),(266,2150098842696874520912291057254404),(267,7084252336429577273397),(268,57181517307945),(271,7449534502),(274,40136536694801),(275,139101174407337),(276,16980304079),(284,1139544860908855453),(285,1031448023216283817),(286,9297807599672186118169),(287,135252883529885),(288,126459139653737),(289,118761685917903),(292,106114214764697),(298,2150158272886700134584116373004294),(306,138549740183592),(307,58336611337101117405700117),(308,3726535066004918345748),(310,307041168638452088749129302044),(311,60452046819796601719398421),(314,12818243637),(316,495453140528062505),(318,12483674284),(321,16510189727),(322,127008962699471),(324,125907840344228),(326,1139490979067232343),(329,16980558031),(330,1071980420802355398),(333,127557309030589),(336,70126147047260292071727273),(337,8560316177031829520541),(339,468430989786751023),(341,13503485092948265779270),(342,1139536613296578748),(348,76472860053298954151723060),(354,14905446628855839596585),(355,9076608800374458679348),(356,6641476425017444212745),(358,65894058146376852752597022),(359,9335065932723052249140),(364,106115355779217),(366,9335079435273851641908),(377,126455716831366),(386,454917993894551572),(393,846777897163456660),(398,1139516270989172894),(399,9076766473646993842329),(400,9335079435273852100660),(413,869283249036984348),(414,1044947826982125741),(415,15504023718),(416,134704671678662),(418,98962556772404),(422,139103590424749),(423,16510312603),(426,382841706011418649),(427,1044961021591421101),(429,1139534413400637597),(430,609136323133350497794323972231),(431,869295894964707481),(433,9334507411593541099561),(437,454896551404675113),(438,8264952076524132671509),(440,8301904129064598503583),(442,1035953270701236276),(443,8560329707622189408425),(444,1013428675495067700),(449,307041168638452088749129244700),(450,3984965150914137202761),(452,7084401004151520624668),(453,16980025517),(454,139104798736604),(455,139100905914525),(456,3837359656632179826705),(459,1135030266232430796),(461,1062963875161890992),(462,13893116079),(464,1013428127752855750),(467,76472860120867245636517928),(470,106115691282591),(473,53328394526740),(474,1139534415615606891),(477,14429986988),(478,574473094674898860917516206212),(479,139104597237953),(480,74357424394980680718205128),(481,9076770979991910400132),(493,139103590383803),(494,10804731924),(495,8781713154505847472297),(496,12819202207),(497,108311694327940),(498,109411205955716),(499,116008275722372),(500,124804368744580),(502,1013420430365892761),(503,4612154448320548937801),(505,463901001410486280),(506,619028357324096065914090545309),(507,139104731693276),(508,139103792062657),(509,127008761372873),(516,7379368705414207340568),(518,14499438108649850052614),(519,3837386691974577856580),(525,7896017197252722999317),(526,53328260309012),(527,7932910683750807928884),(528,1044962122311262409),(529,69823915655410872213643272),(535,711652314142883973),(537,1013430876396265492),(538,1035941177416278150),(540,15436906723),(542,1026943871617933408),(543,328798508603834385),(544,16980418748),(545,139103724642409),(546,75564985024914070948954266),(553,1071986467646464175),(558,9335151505515361149124),(561,7379400274594278998037),(562,1031448023216103557),(564,869299194305052705),(565,118210990121095),(567,16778977470),(568,382838957366747165),(571,112709740839044),(574,113809252466820),(576,1135034664748851407),(577,120406322233476),(578,3726625148993387438100),(579,981897982156275784),(581,6198808653876867432469),(583,702608274738290709),(584,905329639316308121),(585,869299194304995481),(586,139103589539860),(588,2150098843603716500109898662748181),(593,328801260268757017),(596,8412417914134711410709),(598,8486204919017993052181),(599,14647097636781151133702),(602,126459139391593),(603,1035953273654026336),(605,76473634987712128990503090),(606,1076479072627450006),(607,90716957892709),(610,869299194305093801),(611,9002880402216092803241),(612,139104731275453),(613,139103590645979),(617,9335083946570933510313),(620,1044962122311327951),(623,468430990793433129),(626,1040457422366949576),(629,562980193548083225),(640,118761685827734),(643,292749920375570440),(649,36558191927280464109599749622318907532),(654,5637652533),(655,74357719601440902301991080),(656,139102986346670),(657,1130530513351966886),(658,69521315274641193368617094),(660,7379454313388203778068),(661,12818243634),(666,1139530566855147724),(668,1108010317400170694),(671,138550545227828),(672,9076779987745552056524),(674,15504023687),(675,972895726811005060),(682,1013428127618572441),(683,139102583455768),(685,138553499295900),(687,1013428677307343008),(688,118761685827763),(689,139103254085719),(690,7121258456904314945672),(692,269902968788186869195566759980),(693,139102583586856),(694,864771401797632125),(695,127006478434344),(696,436889298781069337),(698,3726625148993387438105),(699,1013428126947205273),(700,14942245541958624911366),(701,139104597016749),(703,1139544860976062652),(708,7121289991448763343008),(715,1135012122142826652),(717,8302012198407855849541),(719,1044962121103171756),(720,247727118979670041),(724,3800358072196287201305),(725,1040450275608510671),(726,8560302678878136598664),(731,1062977070777794724),(734,1949907),(737,1040457417802956932),(739,9076770979995400216723),(741,40134254993425),(742,869298094524833937),(743,1076488417469587590),(746,70126220951342272520454278),(747,1013429776953016372),(752,896276805966422117),(755,1135033563357347945),(765,1044962122244104368),(768,7121289985949593690162),(772,9297969744653746610197),(775,1892571),(776,1013430326641827997),(778,1837536825003573292),(779,454910296507981849),(781,120960977617050),(784,1639378441399271468),(794,7084252354571519131673),(796,201218077605934),(869,139104060407996),(870,382838957366747161),(874,1949886),(875,9298185943824139460677),(883,1769950938648330244),(885,869298094524981415),(888,1842008532686258180),(901,16510361772),(904,8560302678878136615108),(910,9298190405637694103591),(912,12953575596),(921,869283249305419806),(922,1819512527466643500),(924,468430992873758767),(926,981902380337037398),(935,16912228436),(938,32038895686789422668677150),(940,80273342496875),(951,14942340130748496445506),(952,1139511872942645421),(956,106115557138606),(958,106115557081245),(960,139105000005820),(976,139104060186805),(979,37480722203628425615786028),(980,1026900988382969956),(984,900800198816596040),(986,869278299288141848),(987,80273342496852),(988,864771401797632064),(991,1134987379439861884),(992,963850593599782998),(993,80273342496822),(994,1035908187637710950),(995,684627416702812184),(996,1008886589873487968),(1007,657604719426961424),(1039,8301904131263621701780),(1054,711649014467035166),(1064,123709554892945),(1066,14027448510),(1067,105015844151461),(1106,7121289988698641997972),(1119,3726625152843020312601),(1122,8781695141207319584934),(1124,35737819299871),(1127,119860593524820),(1128,1071984270032773325),(1133,32989040254996),(1135,46733808017437),(1174,468430990793433126),(1175,46732801212441),(1176,1108005919353659527),(1177,118761685926038),(1184,495453140528439366),(1185,139104597278908),(1190,139102986404021),(1191,139102986444981),(1193,139100905971886),(1195,977365238222078024),(1196,64987179143083960426365063),(1201,833201119059836952),(1205,139104597409980),(1210,106115355779241),(1212,106115691282516),(1216,30240126828564),(1217,139103590645948),(1218,139104060145843),(1222,139103590490308),(1224,869299194305118377),(1225,968384434159108228),(1228,65289927286993155009855620),(1229,1139548159443738805),(1234,7121298997548305088657),(1235,7896039713597162946600),(1238,139105000005852),(1239,139101979771037),(1241,6641553030194527731764),(1242,7895931627206777421888),(1243,8560158546095726952584),(1244,725165861937872960),(1246,135255903707313),(1248,1139534415280079053),(1250,127557242003632),(1256,9334921797191997825177),(1257,33551602609416438540681262),(1258,16980558062),(1261,139102650802335),(1262,32989040255012),(1263,869295895300382880),(1264,1139531116677685405),(1266,34088551882790),(1268,1139548157161939118),(1270,50583239565341),(1271,53332018634781),(1272,53882311630898),(1273,8412616123095850721344),(1275,8781695134059420057773),(1276,130857454665901),(1277,7121303501147932459156),(1278,16845750444),(1279,106115221414045),(1280,55531511914569),(1281,810733700538114069),(1283,869298093920936096),(1285,8412616116498780954676),(1286,1026930671908069430),(1287,81919790981188),(1289,382836208453320729),(1290,4058752127206357917734),(1291,1139545958608470197),(1292,990912328638914717),(1295,382835108740366361),(1299,864776896871931929),(1302,35737819201567),(1303,139104731644094),(1305,3691421734),(1308,9999974485),(1309,8412616123096320614464),(1314,130857454641328),(1315,12953534641),(1317,106115221594272),(1318,139101174489269),(1319,68725181227028),(1322,55531042054164),(1323,15503728817),(1327,73752887558569537844977832),(1328,8301904129064263073949),(1329,9335178535359059845294),(1332,123709555335328),(1336,126457259827241),(1337,95668787273879),(1338,3837386668332527419400),(1340,6912925769),(1341,846777897163456533),(1343,1049465172316979241),(1344,1071983718196297894),(1347,1126035159524974767),(1350,3837283095438514528273),(1352,8449437547608159715461),(1354,137455463161919),(1356,463926292258414633),(1358,85772108734599),(1359,968380035106078879),(1361,68725181423645),(1362,1135011022027219100),(1364,16510337196),(1368,129757875667113),(1369,1139545958541377694),(1372,123709823844559),(1374,1135032463845720169),(1376,9335065917328211706009),(1379,12012994615),(1380,9002857885867424759941),(1384,3726656680789190877209),(1385,16980558014),(1388,495452590638030889),(1389,125359158239364),(1391,105565196656692),(1392,50583239368729),(1395,74357424381469331744735432),(1396,16980304062),(1398,106115690315806),(1400,139102650900639),(1401,3837386691973973729321),(1402,127007351972033),(1403,76473671809121789301661864),(1405,14831755284),(1407,1040432680737775752),(1408,22542136057863),(1409,40134926139417),(1417,108312969494662),(1418,127558852673712),(1420,486445941273698372),(1422,1892542),(1423,9335020885181033152542),(1429,262472305868950137102397882384),(1431,16980435159),(1433,328785314934104084),(1434,3837359656632179695633),(1438,3837386676580274069545),(1439,7121289985949593681950),(1440,9335119979764321132676),(1444,123709823361169),(1446,123709823377553),(1447,46731391901721),(1457,869298094524858513),(1460,591805464962424588981524570308),(1462,137455463809199),(1464,68726255427661),(1468,56628540227591),(1469,17614360195764928077450771906454241284),(1474,138003206561927),(1477,8302030241949530955840),(1479,1067410293070250052),(1484,126457260343401),(1487,14831755332),(1490,50583239565337),(1492,1062977070509400240),(1493,454914145604149268),(1494,123708548317337),(1495,123709488177312),(1498,46733808017433),(1503,29139205857305),(1505,1556655),(1506,16980418780),(1507,1013416031648350367),(1508,1139544861244358813),(1509,123709823836361),(1510,1139544861244301469),(1511,184665178586120209),(1514,123709823385745),(1515,981897982155882520),(1517,2048231),(1518,1013430876934512793),(1519,1139534415481462938),(1523,1695934),(1525,29139138748441),(1526,382841706011574301),(1527,382841706145816605),(1529,8043649699386536173714),(1531,3837377684775725768740),(1532,127008962699465),(1535,1139540463197888669),(1538,139104597156028),(1543,1076417492459208774),(1544,16980435134),(1545,1013430876397641885),(1546,4612068860133533720601),(1549,67076786413621),(1550,1556591),(1552,8301904132363334844569),(1553,68725986992148),(1556,130618134431408136),(1559,1139538264174731440),(1561,139101979811997),(1562,59380540940324),(1564,126459138875433),(1565,16443564239),(1566,56628540252201),(1575,2072807),(1580,120410953269398),(1581,563005484866117705),(1588,711654512695975969),(1589,981897982155816976),(1590,118211594469526),(1591,123708816752797),(1594,118761685328007),(1597,35736208482312),(1601,1008926177124515936),(1605,495453140528062502),(1606,16980492503),(1608,702645108310474773),(1610,454892702778335252),(1611,702607724915138581),(1612,85765463941141),(1621,123709554950237),(1624,3837251556495415607313),(1628,1008926177124515965),(1629,65894464024312463240667261),(1631,463904850171043881),(1633,56629010030633),(1634,17044108091400),(1635,108308070047764),(1637,137454927274174),(1645,468429893160902701),(1649,1139532208941039644),(1652,68723436593188),(1653,105010273116201),(1654,34088820334630),(1655,463906499438387231),(1660,15504023750),(1663,1139514613868970012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1969571 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ac59581ad0241 0x128c5b88c5b117e 0x2414463806307e2 0x16742ba8883011a) (w 0x38c5e6882480ab 0x154484869314aa 0x15d4441808d11fe 0x13d2016c02d0b3a)) (q (w 0xfc409181951956 0x220c04688ff00c6 0x167401680330aea 0x10541f78254805b) (w 0xaac2b440338b2a 0x220202ac76f0f76 0x167a034c8830056 0x183c36a85d713f2))) (q (q (w 0xf9c49940858c76 0x220c21381c3083e 0x144442d802b07da 0xdd42f284651102) (w 0x176c0428889022e 0x2260ce8834810b 0x1b3a056c57909e1 0x19dc0c640d78ce6)) (q (w 0x3ee2bc873481cf 0x2952095c475072d 0x205c440812d81c6 0x4d631383de8267) (w 0xb7209bc3451109 0x1b6c44781110452 0x2b7c09b8883110a 0x17e458a4137910a)))) (q (q (q (w 0x14341bc413985ca 0x4dc440802b1106 0x71411482b882ff 0x4dc04286dd111e) (w 0x32340e2408590f2 0x1ac099887e831b 0x15cc44782c7012e 0x190432180850fee)) (q (w 0x8d2035c699026e 0x7fc12d82630082 0x1aa020c2df0bfe 0x1a609b8069036a) (w 0x21e4034818d0a7d 0x138c164844880d3 0xe1430c86630986 0x21fc09b88871416))) (q (q (w 0x1540198a5480d7 0x282c1c28c5b081e 0x21fc1f7887b1116 0x45c44488870b2a) (w 0x1a41dd827f1102 0x4840c580888067 0x175c3eb86ad00be 0x15609b806909c6)) (q (w 0xeec17183570065 0x304c40b403380d2 0x282c277852f0a86 0x332042c1371102) (w 0x16431b88870bc2 0x220c285810b0c06 0xb9409b88810056 0x212044c04b00d2))))) (q (q (q (q (w 0xb3c44780330bfe 0x2224044804b0c82 0xac44183bb03da 0x1a444080f310b6) (w 0x4d40354033826e 0xb941dd80890066 0xac44181ed1112 0x1a444080f310b6)) (q (w 0xdd2019c04b026e 0xeec2ed814100b2 0xac44181ed00d2 0xf72025c1371102) (w 0x154609858d1406 0x12c0198bcb10fe 0xac079888310b6 0xce09b80691102))) (q (q (w 0xcc3fb89b302fd 0x4dc2b980690772 0x77c52f8a468067 0x12e17283810d26) (w 0xe040258a4d07a1 0x157c29a40558656 0x2b8441240698192 0x20941a9847080d7)) (q (w 0x22611c8943010b 0x153c32e86410e79 0x26b431184dd0a92 0x17742f1890111c6) (w 0x201204bc6a70bb6 0x2094034851115c2 0x23c429785530a9e 0x13ba034c4dd0b1a)))) (q (q (q (w 0x7cc18187a713e2 0x2fdc19084f3081e 0x145c34983f1070a 0x18a42c886c511e2) (w 0x231c39e848909ae 0x165447186a70d62 0x237c41240f39202 0x1a4c4ea803300ca)) (q (w 0xe1430c86c5071a 0x3cc0a4858d07e2 0x1a447186a7039e 0x1b1a032c0971202) (w 0x1b54331867102d2 0x190426782930c32 0x153c478873d070a 0x1a9c48080650a92))) (q (q (w 0x19603488e3012e 0x1b54034c1690cc5 0x153c39e8641099e 0x26b431187810a92) (w 0x1a436540f38d4e 0x1cf426b854f0c52 0x3044307863b036e 0x19607980651206)) (q (w 0x1632034c1f70065 0x194c151411789ae 0x14ac41286d507aa 0x2802099c2ef09d6) (w 0x166c58c88f10d6e 0xb940198133100a 0x22c444d858b03ca 0x177403289090dba)))))) (q (q (q (q (q (w 0x238c480860f1206 0x73c39e858d09ba 0x1ce44e94133822e 0x91c1f78ad91532) (w 0x4cc434821d00c2 0x13742ca85dd11c6 0x1634481889b0fca 0x1cf428d860f17aa)) (q (w 0x231c4828117039e 0x45e48080651212 0xca099ca8d10d1 0xfc409981e511be) (w 0x17a42a588f1104a 0x138c471873d0fca 0x130c26e84cf0936 0x163c08585168267))) (q (q (w 0x1cf42ae86410492 0xda446d413585ca 0x152c09a413781da 0x23c409b88250aa2) (w 0x4cc0f280331136 0x28044ab41359212 0x291c530833102ff 0xe742c786d50756)) (q (w 0x15442a5873d0c82 0x20920c5c52f0ae6 0x4cc297818b13da 0x45c09a88f105fe) (w 0x242436e88b11202 0x14bc035413380ca 0x240a0c5c8f100d7 0x1b542fb83991986)))) (q (q (q (w 0x152c39e86410902 0xb4471818b0aa2 0x7dc44d880511e2 0x4d443481330066) (w 0x1b744588901022e 0x291a016c0651212 0x19044e286d50756 0xa2401d8144822f)) (q (w 0x1844035858c8077 0x137410e803b0e7a 0x240c2f285fd022e 0xee26e85fd01b6) (w 0xf54551877d1049 0x8ec02c80330e42 0xec43481e505ca 0x51c019403b8bfa))) (q (q (w 0x1de202cc1e505ca 0xf5c1ea83311786 0x240c1f982c319d6 0x21a42f780630846) (w 0x46401d88e300b2 0x16661e80328077 0x2c74481406b83ee 0x1ae01d880500d6)) (q (w 0x18ec2cc85f10a3d 0x32fc48141178d2e 0x1ac1cc83af022e 0x20140fb8033046e) (w 0x104390406b8076 0x5840bb832f075e 0xec402806b10d2 0x22c401688f11136))))) (q (q (q (q (w 0xb603289090dba 0xca01dc7790065 0x10644d8a4d04ea 0xe0440287810119) (w 0x240c353805900aa 0x21a444d80559822 0x106c18440598082 0xf541778353070e)) (q (w 0x89c17280331136 0x242402080590182 0x23fc36f86db1162 0x1524265402d805a) (w 0x20940ca8b4e8083 0xb40eb880503a2 0x224019405991e2 0x14545b44065929e))) (q (q (w 0x238c1f584930c06 0x30f443483851632 0x240a035c8f10b7e 0x1b44327806b1822) (w 0x1b2c30c862b0e42 0x1a9c03286710992 0x253c5e289010066 0xfe4481406591e2)) (q (w 0x226c03285db0bba 0x19602c8bc51202 0x212035c0ed1755 0x25aa042c4930492) (w 0x20143668353013a 0x30f44348275010a 0x240c47887a10066 0x2e944024085989e)))) (q (q (q (w 0x21a411384930066 0x18ac361872100aa 0x23fc032852f010a 0x15644d805911e2) (w 0x16626e85f701b5 0x74441280e311e1 0x1b6c4da880511fe 0xb41dc80551212)) (q (w 0x1b6c4da880507ba 0x154484802d0772 0xe340b486d280cb 0x1a9c2a786290d96) (w 0x1b7c47f86dd1212 0xe32042c0651162 0x152436a8ad30ca2 0x2752044cbe70e7a))) (q (q (w 0x298c36586710ca2 0x5a415986a70a92 0x269c25f8314813b 0x240c07989010066) (w 0x25ac30c8681189e 0xf8417381db046e 0xa4c3388bc90af6 0x2240b4809d0e7a)) (q (w 0x23fc36e8909010a 0xb403288b10dbe 0x3d442883328183 0x2fbc01980c115ee) (w 0x15ec44d8583104a 0xa4c33889431792 0x5a4478809d0e7a 0x3cc01680850112))))))) (q (q (q (q (q (q (w 0x1b7448486df11fe 0x1cf2042c0651162 0x46c5f385490a9e 0x238a044c38b07c2) (w 0x1cf4320810b1402 0x3cc480852f0a92 0x1b7c47f86dd1212 0x27604280651162)) (q (w 0x1864085838511c5 0x27429086c50c86 0x25c07989010d4e 0x1b7c47f8c4f1206) (w 0x242404d8693010a 0x23c403288b10dba 0x33bc43440858066 0x210c6278903010a))) (q (q (w 0x1b7c47f80330112 0x19445886dd1212 0x2fb445840859136 0x22604282ef00ca) (w 0x6f440283551085 0x23fc04488250396 0xb403288b10dbe 0xb644d88f1010a)) (q (w 0x1d3a042c3810065 0xb841ea4089806a 0x14ec47e409786fa 0x27617b82148137) (w 0xfd2060c0e91845 0x8d206dc6790ce6 0xaa41c140f3856e 0x3d6192832302a2)))) (q (q (q (w 0xd42085c6990195 0x45e13e872113fa 0x63a08dc10f0a01 0x280c64b41338102) (w 0xb8c19e41358066 0x200c01e8804828f 0x20940158822807b 0x1cf401588ce82a3)) (q (w 0x240c01588f682c3 0x62e36d802082ef 0x27a4019418d8012 0x6a60118810831f) (w 0x23ca0aac20702a9 0x6d647f81ad8002 0x23fa02ac03500a9 0x14bc5d241b78ac6))) (q (q (w 0x6e450684f2837b 0x71607185068373 0x213a046c08d0065 0xc320e4c8ef0ae2) (w 0x73e0f7836901da 0x7560048c230041 0xc9a0edca191071 0x160028323013a)) (q (w 0x206c0788b8b0b15 0x2d8c0c189a4813b 0x5e628981788307 0x219a0efc1e713b9) (w 0x120f2c86507e2 0x78c090400580b6 0x208c075884080b7 0x39a09ac2ff026a))))) (q (q (q (q (w 0xc633983410062 0x161c2c781cb0ab9 0xca0f1c47f08ea 0x12d42f041ed86fe) (w 0x2f6c31b834110de 0x1e0443689d5077e 0x21d434c84c90d4e 0x219c0c688690db6)) (q (w 0x21a42b5818a831b 0x62c57882648317 0x21b4035803283ef 0x1b6c43a834d0716) (w 0x1ae0c583bb0a76 0x7e63fa848b0239 0x57c03588650a1e 0x7dc419819b0316))) (q (q (w 0xeea035c18d10ce 0x50c2a686cb0c56 0xe1c2b58229135e 0x1ae035881504ca) (w 0x219a0afcac90065 0x48a0c5c8690056 0x172c432418d81d2 0x25c19883d68337)) (q (w 0x88411180fa812f 0x21b419f886e81f7 0x13c450080fb0426 0xe64191832705ea) (w 0x2f54297885d012e 0x21840cd87d503b2 0xb8c13f886510e2 0x219c01588690776)))) (q (q (q (w 0x25e08c806b10d6 0x2a7c5e3837d0661 0x46404b883302c6 0x21a41dd82e30772) (w 0x1ac43588670056 0x183c4988524812f 0x155453484d70286 0x25c3fa850d03ae)) (q (w 0x219c01588690d32 0x62a04bc06b10d6 0x21ac04b84dd0aaa 0x2ebc43440fb80d6) (w 0x7e20b1c8670056 0x58c0e8819501f6 0x1ae035886b012e 0x219a04bca7b0065))) (q (q (w 0x17dc462406b80d6 0x19b41828a1e81f7 0x94043416381d2 0x17dc2fd40258172) (w 0x50c26b89c0810f 0x1b7443a80c90452 0x1ae035885e8287 0x7945da41438286)) (q (w 0x2f14083886d0066 0xe9a083c6a710ce 0xaf411481070a9e 0x1fd42858c8d15d2) (w 0x1aa083c1430a1a 0x41c43441438dba 0x41e0a18875006a 0x41c43586df00d5)))))) (q (q (q (q (q (w 0x190c22986d080d7 0x50e23f83c0820f 0xca0c5c2fd0065 0x17d4150419b8656) (w 0x7de121855483cb 0x7e612e830f04c1 0xca103c2070065 0xc5401941fd83fa)) (q (w 0x88e18c8032842b 0xca11cc3170065 0xc6c019423b86fa 0x93618980328497) (w 0xca081c2ff0205 0x3f401940f781ee 0x93e349803281fb 0xca128c6950065))) (q (q (w 0x80401942558652 0x99617d80328403 0xca101c2030065 0x82c01942098412) (w 0x9ae17f83308417 0xca108c2ff0421 0xe24019427b8622 0xa264ef8032850f)) (q (w 0xca013c0270065 0x254c019428b8ee2 0xa4e54880328523 0xca14bc2ff1549) (w 0x276c01942a18716 0xa964a680328547 0xca155c94f0065 0x285c01942b193f6)))) (q (q (q (w 0xae657b80328567 0xca163ca4b0065 0x266c01942c9949a 0x33e0678032859f) (w 0xca0b7c16f0065 0x207c01942d39582 0xb8617f836c85bb 0x2c2175c31d0065)) (q (w 0x2cc01940b185fe 0x6160c280328167 0xca029c0530065 0x134c0194227844e) (w 0x5960b2803285e3 0xca17ac4c50065 0x148401942f9898e 0xbf62b2803285f7))) (q (q (w 0xca180c3710065 0xbfc3044303914a 0xc1e1bb8032860b 0xca011c0230065) (w 0x6c4019417182e2 0x6a60d480328363 0xca0aac1550065 0x1e84019404b8096)) (q (w 0x4ce0998032861b 0xca0dcc2ff0371 0x79401941838306 0xce0fc803283cb) (w 0x3820fcc50d0285 0x65c59940e180be 0x4c00782cc85ff 0x1abc132868e859b))))) (q (q (q (q (w 0x165c1e682c0861f 0x2d2213bc277072a 0x303c2de42c18a96 0x142c28089330816) (w 0x23dc60e8ad88623 0xab447a82c91822 0x89e1138867010a 0xab634c86ad0d9d)) (q (w 0x88a010c0090041 0xd042b085010252 0x19c434082228627 0x322c54a83268447) (w 0x87434c83a10d0a 0x102c49643158bca 0xc562f2821d062a 0xc5e2aa849b17b9))) (q (q (w 0xffc31285fd0b65 0xc6e16d83d08633 0xc7651781690cbd 0x206a180c1c70601) (w 0x26420edc09f03b6 0x8f440843218e42 0x27144de88b2847b 0x320a194c6410dba)) (q (w 0xc6634186ad0632 0xcae31382090b6d 0x2e92073c67101cd 0x1252045c0e90116) (w 0x283c125432d81da 0xcd6068824a8663 0x1f8219bcafb1699 0x3d219cc529034a)))) (q (q (q (w 0x260408e8309032e 0x27042a040f585de 0x32426e86990452 0x2403243418a16) (w 0xd061a08054868b 0x1aa006c00d085d 0x41402a4347865e 0x154114855680ab)) (q (w 0xd460588a54869b 0x1965788a7900c9 0x23dc0b6869b0365 0xd6a032c84100ca) (w 0x3d464c81d1070e 0xd341dc86b100ca 0x4441a2406591f2 0x295442341b380ca))) (q (q (w 0xd340d98af101d2 0x16320d9c065068a 0x6540cb84d119c6 0x3d42e5811d0fd6) (w 0x15cc03280e90366 0x1961a683b90d62 0xee435880f5163d 0x2384074834511d6)) (q (w 0x1961a6834100ca 0x238c57481410e41 0xd0447083410012 0x90402081f08283) (w 0xd041728c2f0886 0x1ac2f185db00ca 0x2ba2020c1410bde 0x326464841418e42)))))))) (q (q (q (q (q (q (q (w 0x30cc365835311b6 0x233a0d9c54f0c52 0x58c2d341498292 0xd3641f884707e2) (w 0x3d44758187122d 0x1b2c4c18619069a 0x3a41a083b90d62 0x61e02086cd06a6)) (q (w 0x15241da80f50599 0x1941dc86b1030e 0x59c3d440f581d2 0x5400983eb07e2) (w 0x152427a8487001e 0xeb41ea41678a5e 0x67c365858d0cb6 0x79c07a81c702ce))) (q (q (w 0x1b340748a1306a6 0x202a07ac0650682 0xe143388a07003a 0x2ac364865904fa) (w 0xe1c609814d0c32 0x20241a881d117fe 0x2f7c354819f135a 0x3d44008bd70a92)) (q (w 0xd1402080650682 0x15403281b30292 0xf4c14589788083 0x75c1a2819b05a6) (w 0x1560208085020a 0x250c420819703c1 0x1ac031812115e2 0x21440188e1049e)))) (q (q (q (w 0x6540ec805a80cb 0x15440180650166 0x16e1a0804102da 0x2662032c0410555) (w 0x4c0078015022a 0x19943c086048157 0x3d628184bd0cf6 0x4163c08b410d8d)) (q (w 0x19ec35f839b09fd 0x92c12a83cf020a 0x13a412780850472 0xf3c15c41498316) (w 0x140c33d878101ea 0xe1440540f5810a 0x176c08e88011012 0x186407a82e50cca))) (q (q (w 0x12f433d87810d8e 0x52406880c50a06 0x93c04284e90b56 0x654267805b0082) (w 0x1942a780ab14d2 0x3161a080550192 0x8e412582550209 0x11f45c2842d0ac2)) (q (w 0x93c04280c50202 0x153c05585530082 0xd0402a80c900ca 0x12e1e7804a818b) (w 0x80401380f305f9 0x188c302825505ea 0x10ac02586650cc6 0x2c0068501097a))))) (q (q (q (q (w 0x2ac2678a69018a 0x10402a80850682 0x2bc4032854f0192 0x20241f885ae801b) (w 0x9842ed811d1002 0x59404181e70dd6 0xbe40af821512ea 0x2a7434386ab0c32)) (q (w 0xb3c36582f101a2 0x7440ec8583030a 0x2140598255032a 0x15402d8041049e) (w 0x64a025c00d0682 0x9402b803f02b6 0xea405082d90172 0x20245708828804b))) (q (q (w 0xce441040579402 0x9402b880108c6 0x16042c185490a5e 0x12c02a8553001a) (w 0x2082006c34100b6 0x2004231883f01d6 0x154c297800d00ae 0x2ba41a0805b00aa)) (q (w 0xcdc635400d8222 0x48c07581a5059a 0x121c05e806301c6 0x153c2a4800d17ae) (w 0x1ac1a080550aa6 0x104155805b0096 0x1f2006c05b068a 0x177c1c2402583a6)))) (q (q (q (w 0x12e19789b68083 0x15605b809b1061 0x227444c802b1135 0x16e10383ba80af) (w 0x9340b883c508dd 0x3f40cd813d00b6 0x196131806a80b7 0x10d41eb81270a09)) (q (w 0x1b443258649056a 0x88c11d803b0e42 0x9c03c81b102e2 0x3f40cd805b0052) (w 0x1e6500890a80b7 0x190c36886870526 0xec34c80fd0336 0x209c2a1823b0e42))) (q (q (w 0xf4a03ec02303da 0x26e0aa87210336 0x26c19d85431401 0x1f4181820b1216) (w 0x1a6415980fd0046 0x23cc02d89570336 0xac4369405b805a 0x4f401481710446)) (q (w 0x3f402d81d70a1a 0x1ea2014c02d0336 0x17a43e2806b060e 0x16e2ed85e30bde) (w 0x8e203ec1d700d1 0xeea04dc24f010a 0xc8410740a18476 0x42a055c3030336)))))) (q (q (q (q (q (w 0x2ac139815902fe 0x28411c82511216 0x26e40df833b0a86 0x23cc05283b900d2) (w 0x62c04d8023019e 0xb403e87c901ee 0xaaa014c19b0052 0x1aa050c0850afe)) (q (w 0xa3c08b82d51962 0x1a1c10a81e70586 0x291a052c19b0ce6 0xf44052844504ca) (w 0x29648685e30336 0x8ec01d864304ed 0x2ae1dc89b9010a 0x2cf2050c24f0141))) (q (q (w 0x7f412c40b38bc6 0x1c841e580b300d6 0x243405580a50732 0x10c026804711ca) (w 0x46c20584270862 0x66c085889d17e6 0xb4014810f0022 0x1c82021c1d30fce)) (q (w 0x66c1e2824d03fa 0x1ac0308a74808f 0x74c3f38047009b 0x66c1e2824d03ce) (w 0x29c344835c808f 0x43c02782bb063e 0x18412240a58862 0x2ae109822d00d6)))) (q (q (q (w 0x6fc023890d014a 0x79c02981d30fce 0x11e0cd83c5049a 0x243403581e51215) (w 0x2962f185ef0bd2 0xf1405280471139 0x255c016850f0052 0x11e0218131025e)) (q (w 0x79c2f183f10301 0x132059c19b049a 0x79c059890b0406 0x1362f1819b049a) (w 0x190c0f381710da1 0x178c030821d048a 0x66410180788167 0x150c34c80b300d6))) (q (q (w 0x21401d83cd0046 0xcec0cd890d009a 0x13644e81d30fce 0x8bc02782bf1501) (w 0x1a2c11c40798076 0xafc05340b38cea 0x2ac027835d0bb2 0x1e412681e70166)) (q (w 0x74c3f381bf0336 0x1ac57f803a809f 0x10c402785ef014a 0x4c4023804d0d36) (w 0x10c2878957025e 0xa4479810f0336 0x80c0354043805a 0x10e0218068808f))))) (q (q (q (q (w 0x75c2868c750275 0x66c014810f0086 0x1162014c6db005a 0x42428783131626) (w 0x1a641594043821e 0xb40cd80290046 0x13636d80228053 0x1ea43db85eb0001)) (q (w 0x19cc3438238809f 0x10f40fe832080d3 0x66c02688f30002 0xc0c16e80798052) (w 0x66c11c82510136 0x9f454383d08137 0x82403c40a58e42 0x1a402982b3014a))) (q (q (w 0x99418182dd0336 0x2f0c01d40538136 0x14e029823b0e42 0x1ac01485e50001) (w 0x2264113804c80d3 0x13603e806911e6 0x1f4014808911e5 0x1a4004807880d3)) (q (w 0xa4301804b04f6 0x4cc040807d00a6 0x80c0254009809a 0x176c1208b9900da) (w 0x3f401487b10002 0x242df805301ee 0x1a400085e300d2 0x8b448a40098052)))) (q (q (q (w 0xb9402580330406 0x1ac036800900a6 0x3f42f485ef00b6 0xce2ed805301ee) (w 0x8400486db1219 0x1242004c0290056 0x33e421e404b845a 0x344214804b03aa)) (q (w 0x24014802b00a6 0x2452784088013 0x8402980d10232 0x1f22004c0290066) (w 0x344015800903aa 0xa402980f701fa 0x2603480290002 0x1aa019c6270cc5))) (q (q (w 0xf94033404b84be 0x12e4332404d87c6 0x33e431d84e514ae 0x291464140538be2) (w 0x180202dc2850be2 0xda424c88070676 0x7bc465890f19d2 0xdac1a982ef192a)) (q (w 0x1a624d866280cf 0x1c846418633033e 0x295c34c8a2f0452 0x19a036c63b055a) (w 0x1362033c2ef03d2 0x17e424e8c83041a 0xab452b8ab10272 0x29cc2ec40798c76))))))) (q (q (q (q (q (q (w 0x16f41d786830a12 0x18ec2158b1d17b6 0x172c403407d8d2e 0x19c26d80290fce) (w 0x18b444e88450cc6 0x1a5c58e870b0762 0x1b4489806b09ee 0x239452b805b1216)) (q (w 0x1e403e8c8315ea 0xc9a014c63b055a 0x13f42058bdb03f6 0x23fc1cc86970c76) (w 0xc6202dc89d0052 0xa42f880530842 0x16c36886830ce6 0x320a029c63b0d2e))) (q (q (w 0x295c5228b1510aa 0x1a5c02d86d10d5a 0x10f40d6405b8c76 0x17e401488ff00a6) (w 0x126c32e405380b6 0xfec212853880b7 0x19b466d40678d2e 0x1b61c1826d0616)) (q (w 0xa7a03cc36300d5 0x1c841ea407d85c6 0x26e28681f68113 0x136040850f0099) (w 0x7c2052c5f70ba9 0x1e424380a5187a 0xa343e083e90f86 0x11dc241847d07ca)))) (q (q (q (w 0x1e63db806b0f52 0x179410e875903d5 0x7c43d4859500d6 0x11f41f483e5014a) (w 0x1172052c4770906 0x30f404640ab8d22 0x2de00687c28167 0x1f0a05cc6db0f91)) (q (w 0x120c29a804d014a 0x1efc055847d08ee 0x1aa026c3e907c6 0x2e943e340a58c06) (w 0x11dc2418487009a 0x472055c7b708fa 0xe843e480ab0afa 0x121c02687c701d2))) (q (q (w 0x120c29a83e707ca 0x1edc23e84770f7e 0x2bc408a8504809b 0xf9436f87b90d32) (w 0x1efc241853507ce 0x46428c847d08ee 0x1362b9804d0876 0x2ae34c810d0a11)) (q (w 0x9241908559033d 0x13242208079065e 0x2f5c36f87b90d32 0x120c29a8573009a) (w 0x13623e84770f7e 0x6540d3807f002d 0x14343e380e9023a 0x1a6464683c30c86))))) (q (q (q (q (w 0x11f423b84830a6a 0x1f2405b87b90f6e 0x1ed2026c7bf009a 0x99c00440798012) (w 0x2de060802080ff 0xc5a05ec6990285 0xebc18d40c18a1a 0x3261d78b6c818b)) (q (w 0xa0a067c69903f1 0x19c401840eb8d32 0x3ce07781f48063 0x1aa06dc1bb01b5) (w 0x7f403540f585be 0x3f6172806a81ef 0x1aa080c5ff00d5 0x95403541058bf2))) (q (q (w 0x446173806a821b 0x1aa08dc2d700d5 0x1c403540818102 0x4be12b806a80e3) (w 0x1aa098c25300d5 0x7fc03541338456 0x1ee03d806a8273 0x1aa09dc25b00d5)) (q (w 0x984035413d84b2 0x1ae12e806a8287 0x8c20a4c2370465 0x8dc108414d846e) (w 0x56611b833282ab 0x1ee20adc23704d5 0x20f417680c91192 0xc3c151868f031e)))) (q (q (q (w 0x93c1f486990d4e 0x120c29a83e7009a 0x1f0c3df847708fa 0x320c0afc6db009b) (w 0xf9408a8c6c82cb 0x120c23b8cbb07ce 0x4562a3804d08fa 0x59e1f383e50155)) (q (w 0x79c2dd862701d5 0x59c0b6c7c70b52 0x4541f183e904a2 0x17c43e285fd0f62) (w 0x2ac3e3417f8202 0xf9c1f2817f182a 0x5fe3db804d022a 0x5c0b3815b13fd))) (q (q (w 0x1f0c3db804d026e 0x944004816c82cf 0x1f0c0bf87b902ce 0x45408083e307d2) (w 0x17f43d885f10f8a 0x1b343aa89e482cf 0x16e412887b7182a 0xfcc0f38281054e)) (q (w 0xfa43ac821d0b52 0x1f0c026806307c6 0xf9405581670f8e 0x1c42055c83d07ce) (w 0x1ec465c816d8a16 0xf8c2e187c50156 0x11f4241847707ca 0x16e2055c04d02ce)))))) (q (q (q (q (q (w 0x36a0bfc251008e 0x16e42db8627075a 0xd840f380170f72 0xc244c0835306d2) (w 0x1f0c3db82ef01d2 0x57c3e485770f8e 0xf8c1f480ab02fe 0x20f40b383e5009a)) (q (w 0x178c67c87c48157 0xf8c3e4816d0f62 0x2ac0af816707ca 0x2ac0bd81148157) (w 0x1d609c80748157 0x11f4241816d02c9 0xf943d880a508ee 0xd1c1af40db87c6))) (q (q (w 0x596080817e822b 0x1f240b0850d0a8d 0x11dc241847d02be 0x7bc0458c3482bf) (w 0x59e0af87c7009a 0x59c0b6c0ab0f51 0x15d41fd87b082cf 0x1f1c0b387c507d2)) (q (w 0x36a0b3c16d02be 0x17420bfc7a90bd2 0x6061f4863b07ca 0x22e04585a51769) (w 0x22c2d383f101b5 0x1f1c026817f02c6 0x2ac3d4816702be 0x2ae08281808117)))) (q (q (q (w 0x2aa045c08b0f6d 0x2dc3e440ab8d2e 0x1f040af87c70056 0x1ec2045c7b70116) (w 0x4843e340b7975e 0x142c1e140db82be 0xf5a0b1c6990f62 0x1f7c0ec82890e42)) (q (w 0x18c02f810d01fa 0x36c36e87b902c6 0x22c0af87c7009a 0x1f7c0f685cc81b7) (w 0x1f1c0cb819d002e 0x20f20b1c08b02be 0x22c06d81630602 0x150c568816c82c7))) (q (q (w 0x57c3e3804d002e 0x130c5cf8c12802f 0x1f1c0b683f1117e 0x58c045810d02be) (w 0x36c0ca80b7002e 0x5e3db804d0ada 0x1f12026c04d0172 0xf8c0b285e50b86)) (q (w 0x1f04000808b07d2 0x2ac3e240b7809a 0x2dc3d4804f0bba 0x1edc02687c10002) (w 0x47c00d830a8003 0x38c614401b81ca 0x17640a68104809b 0x2f6c31d86830ba2))))) (q (q (q (q (w 0x2ae08683d0809f 0x2de07a811b04f9 0x2e604080a508bd 0x189407e81010ccd) (w 0x14c45940db89ae 0x195c15640e58dba 0x194179804a823f 0x57e55188268097)) (q (w 0x13dc0db80e51225 0x24342f281ac82c7 0xd7c0af416382c6 0x6dc48980fd11e6) (w 0x58c1a3800909ee 0xb140018cec82bf 0x57c0b940038596 0x57e27b81b71226))) (q (q (w 0xa645980291219 0x58e0728c4f1225 0x596225844f09fd 0x139c574898d0536) (w 0x110434c82291906 0x59c1ff898c82cf 0x16dc0b2866682cf 0x139c1dd81390c4e)) (q (w 0x22cc07e81451906 0x59c48986dd0652 0x179425b85db0d32 0x58c48685e311ca) (w 0x4341098a3282cb 0x13ca032c06500d6 0x1144032804705c2 0x16ca0b3c15f07d6)))) (q (q (q (w 0x19c433e86d50c9e 0x59c03a870b0e42 0x156a03ac0fd113a 0x54c08b852d06e6) (w 0x19fc34080710002 0x9f4201870b00ca 0x190c5b486270b62 0x227403a86650cce)) (q (w 0x57c28a81b711e6 0x51464186ad11fe 0x39425b80fd138a 0x176c27b85631226) (w 0x1940b2802c80cb 0x5940db40659166 0x19603286dd1226 0x179403ac1631219))) (q (q (w 0x178c03a406580ca 0x852032c06511ca 0x18dc13c810d158e 0x1c844ea889d0532) (w 0x93c0428ad30732 0x1d60db8699061a 0xe94206806d0611 0x5ac5f58b790746)) (q (w 0x1e04485807505de 0x1b8442284c90f96 0x1a9c57886990052 0xee4032890f1196) (w 0x1b644e81b70d62 0x1d607e834713a1 0x1b9c03a80d9104d 0xbbc0798b79187a))))))))) (q (q (q (q (q (q (q (q (w 0x211448588f3113a 0x1b8457884410f96 0x1ac41dc88cb0052 0x1b44038009036e) (w 0x1b634c84c88053 0xd1a014c1b70052 0xb6c1d783d7187a 0x3b403f88270efa)) (q (w 0x14c48688db11e6 0x1d644e800906a6 0x65c08e800711e5 0x7b40758827108a) (w 0x1e03a88070476 0x1fe3be83af1785 0x227400384eb104e 0x1e4898075100e))) (q (q (w 0x2941b381df00d5 0x239406a805116f6 0x172c08e81210746 0xf543f381950e66) (w 0x3f410982a90186 0x30f4519801b0732 0x209c48788cb02d6 0x14c48682ef0126)) (q (w 0x1d634c823e8037 0xe6407e834707a1 0x6c403816b187a 0x47200dc053121a) (w 0x1c840ca80f7012e 0x3f408680ab058e 0x1b9a042c009100e 0x1ecc0ca80191602)))) (q (q (q (w 0xe644de863907aa 0x18dc25982af05ee 0x81413c8325064e 0x201c0428019843a) (w 0x2434465801b0012 0x1c44e869900a6 0xa403281b51226 0xa4424d8106800f)) (q (w 0x1a9c3148c050d8a 0xf6c21c401b849e 0x12ec57480298686 0x320c5ed82eb1566) (w 0x1a9c151824f0036 0x244c0db86990452 0x243465f889c80a7 0x6dc5748bdb0732))) (q (q (w 0x14e48980530d4e 0x2784559811307ed 0x2392032c6990a9a 0x1eac26a86210082) (w 0xe3c46d8107095e 0x18a44d788f306a6 0x4fc0328c830912 0x209c44e82ef16f2)) (q (w 0x1a6411486a71196 0x6dc627890d1166 0x2fbc47940859226 0x22cc4858085113a) (w 0x209c321838e810b 0x11041968101063a 0x14c34c80850c46 0x14e48981b711e6))))) (q (q (q (q (w 0xbac55980290d1d 0x6c64184e715d2 0x313c02982a3049e 0x6dc35382290d32) (w 0x1c45986dd1226 0x27c32182ac800f 0x8a434c801b0522 0x27b4457402980da)) (q (w 0x2f1401c881b0a5e 0x1104014806d0452 0x4245a787fa80a7 0x3162042c4e91266) (w 0x2f421a85190212 0x25e5138b4e8127 0x25c3fd850f0381 0x206c27488af0126))) (q (q (w 0x118204bc5bf0072 0x30e2e384350102 0x143c06ac9f309e9 0x4743fd40c38186) (w 0x4440758c690186 0x16fc34c866701ea 0x30e457881b01da 0x30c0528bab1159)) (q (w 0x6c24d88af01da 0x1a6404b809f0c52 0x206c2978053116a 0x16a06cc2290072) (w 0x414156809f0c52 0x2b6c06c88b70c76 0x16e00080530452 0x27c314831d0d95)))) (q (q (q (w 0x1a6431d8105055a 0x331c06140d98452 0x206c29d80ed0002 0x135406a40c3915e) (w 0x206c076853b0186 0x8a418e8643071e 0x1a6400d8629116e 0x42428440c3915e)) (q (w 0x10d44f98bb50ff6 0x22bc36580c3014a 0x8a434c86290036 0x30e06c800109d2) (w 0x190c1a7814f076d 0x27c1568ae90a5a 0x1a64353805b0186 0x14c00084e90452))) (q (q (w 0x206c4f788ae80b7 0x22dc04b814b05f6 0x1a9c1568bdb0c86 0xdac67f40978452) (w 0x27bc40d89af06a6 0x25c04f801b115e 0x8a434c88b500b6 0x146202dc00100a6)) (q (w 0x1a641ec8031063e 0x2d40ee80888063 0xd1c098812f00fa 0x18ec05285cf0062) (w 0x25e07e86630cce 0x25c0aa807d0775 0x3014365849b094e 0x14c3148c330142)))))) (q (q (q (q (q (w 0x2a4036800109d2 0x2bc434c86a70192 0x226204bc22900b6 0x202a050c8f704f2) (w 0x206205ac279125e 0x28405a80c393de 0x940ad83d9032a 0x30e403e809109c2)) (q (w 0x3162012c2e302aa 0x206205ac10b089a 0x2c44c08963177e 0x22642d088028163) (w 0x7742c480b11046 0x1f40f380b50212 0x199c270809118d2 0x15340498025014a))) (q (q (w 0xeac0cf82e30c56 0x2f6c1dd86370592 0x25c00a82ad15d2 0x2bc4064806d0152) (w 0x1a64353800100b6 0x2ba2012c0530452 0x16e01a802d04ea 0x30cc048c0c31131)) (q (w 0x67c2a680908127 0x2244049800f0776 0xb4012822900b6 0x16e00386df006a) (w 0x3c25d83bb05d5 0xa8c12782a10036 0x8a434c843900b6 0xd4016802500a6)))) (q (q (q (w 0xb459780070dbe 0x9bc4c04025806a 0x123c5d5889680b7 0x12a44c0405b80b6) (w 0x23d202dc05b113e 0x102c02d88f71282 0x176c05281310062 0x55433186670c6e)) (q (w 0x45c03e82e303ce 0x19dc297849b094e 0x3014365898502ae 0x11e4314801b1866) (w 0x1a9c0648af100a6 0x13c200dc06d0d32 0xb241cc816b091e 0x67c2a6852f15d2))) (q (q (w 0xb241cc851d0776 0x8a400d801315d2 0x94597800b0022 0x1c36f8035005a) (w 0x18844f98b188037 0x4c083848909aa 0x206c3d58065071e 0x236c23881f3095e)) (q (w 0x1b2c1a9889113ba 0x22a401b86990d4e 0x22d459788b701be 0xd2c29640318452) (w 0x4c2738ae91566 0xc4315862901d6 0xc611486990d4e 0x12ec57483491565))))) (q (q (q (q (w 0x18a436080eb0026 0x16e11486990c56 0xc42978039042d 0x25aa018c22900a6) (w 0x93c01482a500b6 0x10e400d88af0062 0xb40298025165e 0x1c36d86df006a)) (q (w 0x9607b87208037 0x3f408680ab02de 0x179400c402983da 0x2342a280319242) (w 0x6a40f688a70052 0x1cc34c802111ba 0xe60d0892e8053 0x14e0a4806f12b1))) (q (q (w 0x16e4908c3d114d 0x45440883050765 0x1d4427805b01fa 0x1294034405b80e6) (w 0x18ec52b82ad0026 0x156c095802900b6 0xc1408e402980e6 0x16c07f40659022)) (q (w 0x1b5c00f405b8db6 0x40405282211236 0x229c08e82791916 0x248402d81a90342) (w 0x198c2ed86370c76 0xdc49188dd0cce 0x3fc0398075109e 0x172c0d4401f8db6)))) (q (q (q (w 0x1cc03a884f00b6 0xde36d88ef01fe 0x2af436b83910209 0xdc31d85450cbe) (w 0x135426d88ef0fde 0x1462034c6db003e 0x13342de8509021e 0x198c00984b90486)) (q (w 0x22036c699055a 0x18ec07f851900b6 0x190400986991262 0x6c039806900da) (w 0x50a037c0070db6 0x24bc19580b3021a 0x113c408823d0092 0x143c27080b508aa))) (q (q (w 0xeec49888a700de 0x248400f80130ca6 0x1a4036863b0c82 0x1cc34c802101fe) (w 0x7e00386db0036 0xeec01f86270779 0x2c4c9801318b2 0xfe327864d0022)) (q (w 0x189422d80b300e1 0x1934327803f0942 0x1cc00589930042 0x2cc05240698022) (w 0xab40098625148a 0x229c039802100d2 0x1a636d80ff1242 0x18ec57a82ad0025))))))) (q (q (q (q (q (q (w 0x1a402d807880db 0x1b6c03980ff00da 0x229c00c810c80d3 0x16c3f781a90b9a) (w 0x237449085e7006e 0x1b6c07f80730d32 0x1c844fe8cca8033 0x18ec15680130c5a)) (q (w 0x1cc07f80690032 0xf2410a40378db6 0x5e408781750206 0x142414c829d02ba) (w 0xeec33986870d5e 0x10b436786d50b7a 0x2c008847f0c82 0x148a005c0750d32))) (q (q (w 0x9c4064822f0862 0x2c03480370032 0xa40398699003e 0x1c36d801b01fe) (w 0x91c10e88a68017 0x4649085e500c2 0x229a00cc10f00a5 0x17404682470e3a)) (q (w 0x23bc00c881100ca 0x29c2f281a30022 0xba449086410fde 0x3f416d8a57137a) (w 0x1a64010800b0586 0x3fc0398075109e 0x1fc00d80070db6 0x2e003801b01fe)))) (q (q (q (w 0x27b40d480e30839 0x1b6c00580551062 0x6c3a780070036 0x5ec0e4400b800e) (w 0x6c3a740118876 0x125c30a4019800e 0x86c50086f10b5e 0x12144f280ef01ba)) (q (w 0x1b5c55e88ef03de 0x53419f80fb1236 0xe6439083af04fe 0x1e446e863b163a) (w 0x248200fc073114e 0x1e4453801f187a 0x24842f28278803f 0xa636a86370c76))) (q (q (w 0x23401d8bf90061 0x440d088ef125e 0xa41d883af109e 0x1cc34c802111ba) (w 0x1b6c00c801f114e 0x2c003801b01fe 0x271428c82428023 0x2c541568a45017e)) (q (w 0x1cc07e863b020a 0x190412186648033 0x1894020891a803f 0x4ea010c8ef0c32) (w 0x2ac11a872101ee 0xa607e810d0076 0x1fbc11e805f031a 0x190c010866709b6))))) (q (q (q (q (w 0x2f400f80bf148a 0x1cc07e88ef0a32 0x7e08c80191242 0x8607e833d0775) (w 0x1a6435680390175 0x8405f403180e6 0x3f44e280730062 0xab452280be8043)) (q (w 0x271401080290c86 0x6403980fd003e 0x2d3c41840198232 0x65459a87ef039a) (w 0x2ed4477810d058e 0x176c08080a50dae 0x9412640198032 0x23f200fc10d0156))) (q (q (w 0x4400586db0032 0x2e003801b01fe 0x20c200cc2970189 0x3f408a802193da) (w 0x204408a88fd00aa 0x4407e800b00f2 0x1c36d801b01fe 0x414099801c800f)) (q (w 0x4610e8a148017 0x3c0098015002d 0x6e200bc54f0a92 0x2f14574839902d6) (w 0x1434646864305f6 0x2f6c34c83f701ce 0x8a400b8bcb0d4e 0x6e01a802d000e)))) (q (q (q (w 0x3e200ec16b112d 0xb441f9401b8036 0x2e3c32f402580c2 0x18fc005811b0b26) (w 0x3444c400b820a 0x27cc5da400d915e 0x502018cbc50ff6 0x39c2868031033e)) (q (w 0x5c5e583f705f6 0x323415e822917b6 0xb457486a70d32 0x1c00d800d006a) (w 0x5e26b809e801b 0x33c2c38ab90355 0x2fbc453401b8a1a 0x10fc3f78b491062))) (q (q (w 0x344088007060a 0x3d433340318dba 0xcd201ac1010c4e 0xa6c464811d05da) (w 0x3ac55488a7109e 0x1c2c68195006a 0x40412886dd0d32 0x1fba01bc047001a)) (q (w 0x229a01cc4e3044a 0x20c45a487ef004a 0x1b7401b8b3301c6 0x1c006858d032a) (w 0x20c45a487ee804b 0x1b74003812d044a 0x23bc012891b001a 0xc401c800d0dba)))))) (q (q (q (q (q (w 0x2484477801b1022 0x3400386dd01f2 0x161c55c80168037 0x1a00bc50d019e) (w 0x139c0ed40258866 0x48c0ce84cf013e 0x138c3ed805f01c2 0x1c074802509ae)) (q (w 0x2d242e587da8063 0x94071881b0146 0x22b43fd80070b1a 0xa7c0268286804b) (w 0x22bc104832b005e 0x1122017c8ad00be 0xd3c13e802f13e6 0x186c32186530c9e))) (q (q (w 0x139c156811f00be 0x135c271809f0fb6 0xc401284c3099e 0x22dc2f180170ff6) (w 0x1c00d88af115a 0x62405f40178d32 0x33c01081cb0aa2 0x14bc003850d0046)) (q (w 0x13c200dc00d0dba 0x8636e800d060a 0x1443f7811100d5 0x28b463d85cb0426) (w 0xd407588a7109e 0x1b740068101008e 0x10540568002804b 0x18c10e84df07e6)))) (q (q (q (w 0x248c46e8025114e 0x23ba001c00d0dba 0xe40014025835e 0x6c4088021004a) (w 0x3e449088ef0bce 0x14bc00680070dba 0x27b404e4003802e 0x78a00dc0070a1a)) (q (w 0x11c2db4021899e 0x1a6457340258202 0x940088890805f 0x13bc31b839913e6) (w 0xbc34285bd0da6 0x27c00d849f094a 0x1c28680cf0042 0x3400b852f0d32))) (q (q (w 0x22b445b85e3115e 0x28e412540118006 0xe6414d832305da 0x11c01a8aa91122) (w 0x6e12886990202 0x5642d481e702e1 0x1b3c06887fb1122 0x1a645c5864109e2)) (q (w 0x1c3fd81bd0a5e 0x6f4297801b0c6a 0x963fd800d117a 0x135c05e8b8b0ab9) (w 0x28ec0128581099e 0x22bc45688b70022 0x1c00b852f0006 0x11ac0004003801a))))) (q (q (q (q (w 0x4a4025401188ca 0x2c4c200855d0196 0x20421389930b5a 0x142c34c80a50172) (w 0x5e0e581c309ba 0x20c407682691235 0x72c36e80f90046 0x2f2c00b81c30022)) (q (w 0x1c0068003175e 0x440e788b48047 0x102c02140258386 0xc445798125024e) (w 0x22d42ca889109ba 0x445d780f1004a 0x22bc45e88b70386 0x4400b802301be))) (q (q (w 0xc5e58baf0386 0xa52008c007001a 0x152c05f80950c82 0x2eba00bcbcb0aa2) (w 0x5c41880e307ba 0x3e40068811000e 0x5e00880030dba 0x8e00381bd1795)) (q (w 0x6c012c3151121 0x1c5e5852f09ba 0x1ec66385ac8037 0x206c07180850002) (w 0x12040668b8b084e 0x65426e850b014a 0x1c5e5852f175e 0x6c01288af001a)))) (q (q (q (w 0x8c45787fb000e 0x5c45788b70ff6 0x1da001c0030022 0x1c00180730dba) (w 0x19c406b4003801a 0xa1446880be8023 0x27dc4fe40178be2 0x41400580b70ba2)) (q (w 0x1abc34186970c76 0x2fc0e58c6e8017 0x3b428680211062 0x121403988fd060a) (w 0x654581401b91fa 0x6c0d4858d0043 0x2f6c36b8abd0016 0x1cc31d80171236))) (q (q (w 0xc30788ef11fa 0x3400384d70dba 0x15440e288308047 0x6c0d480630046) (w 0x1b5c48d8abd0016 0x1cc5ed863b002e 0x183c36e88ef11fa 0x2e0068003000e)) (q (w 0x142415b8191076d 0x2fc21585d902fa 0x1b5434186af0016 0x183c0398bdb0b7a) (w 0xc34b863b000e 0x1b3a005c6dd001a 0x17dc04389f901a6 0x1c005801789ba)))))))) (q (q (q (q (q (q (w 0x2e00186970c76 0x1fea00dc5f111a1 0x161c2c6850d0042 0x2c03b856f115a) (w 0x86003800309ae 0x73c0b488570661 0x2e2c252881b0cc6 0x27cc45a80210a5e)) (q (w 0x183c04f84d70036 0x4436a88af117a 0x1abc343856f0c76 0xc003800b17b6) (w 0x1140274011801a 0x10ac2ec817d056e 0x2f6c36a86830022 0x1a5c31d800700ee))) (q (q (w 0x1a5c00b800b0006 0xe00380030c76 0xc241a983dd07a9 0x2044453830505de) (w 0x2e001800d11fa 0x3082008c1d90305 0x1c0058017868e 0x3445382750006)) (q (w 0x22a005c00301fa 0x6e00780150026 0x1fe440485951835 0x185c44f40219016) (w 0x185c41440239132 0x74463740259046 0x8c27580250063 0x143400d80db0042)))) (q (q (q (w 0x1a1434e86ad005e 0x2c00186990da6 0x5da012c00717ce 0x1c012802d14f2) (w 0xa7c0478820804b 0x18b40f3835306d2 0x1ab400d89810612 0xb434c86d30776)) (q (w 0x200401580e905de 0x5c01288e1112e 0xc07e800717ce 0x33c00d40178016) (w 0x5ac3fc40258136 0xc01280170732 0xfac279402f800e 0x40409c86270b6e))) (q (q (w 0x5ac44c80af0046 0xe64012802f0047 0x1c00180170e42 0x20243598a00805f) (w 0x36c01188030042 0xe64005802f0182 0x1c00180170e42 0x15cc0b580568017)) (q (w 0x2c00e4021800e 0x2e00b83990042 0xb8c5308aa31031 0x229c44c83bb04e2) (w 0x56c0038003001a 0x1b4c356801a802f 0x14ac00dc69917ce 0xc012801705de))))) (q (q (q (q (w 0x1fc200ec00b000e 0x200c523813714c2 0xc00680071022 0x1b5431b82788047) (w 0x202c275882a804b 0xe64012402f9242 0x5c018802f197e 0x34003801d0182)) (q (w 0x760058a710006 0xac470841109bd 0x74016817700ae 0x1c2b9800b14e2) (w 0x2f0c01d80aa8017 0x4f40138082803b 0x29841268a9d046a 0xebc07b823b0022))) (q (q (w 0x3f400480070e42 0x740058003021a 0x46001800b01fa 0x1ab40f880250131) (w 0x7634c8be70da6 0x9e1608cc50fb1 0x1904332803314fd 0xbfc40c402f899e)) (q (w 0x18c04c8027018e 0x22643fc889715da 0x7439082e3005e 0xc005800914e2) (w 0x202a013c0070022 0x330c48e88f7000a 0x9c1cc872104fe 0xc0058009003a)))) (q (q (q (w 0x2cfa002c01114e2 0xb8c11d8195032e 0x31c40c83bb1666 0x2444c87f9112e) (w 0x1401880110016 0x2cca00ec0070006 0x12b4523803b08d2 0x1abc47488f71016)) (q (w 0x1a645e186d3004a 0x9653880030012 0x202c25682ff1055 0x330c42488e911ee) (w 0x7401283990762 0x1c00880050062 0x16001800b0012 0x5dc0158a7911c1))) (q (q (w 0x160038005005a 0x54009800f0001 0x2c5452284cf0003 0x18ec307810501fa) (w 0x3e58e80048017 0x13c2ec804918d9 0x1a0c31d85bd0d2e 0x18b4331401197b6)) (q (w 0x10ac000c00109ae 0xebc17180210022 0xc00783990e42 0x1431d80070c1e) (w 0x145c21580108027 0x1a1c10a83c90b1e 0x30ec3318bdb0532 0xebc004863b099e)))))) (w 0xb8c000823b05c6 0xc009800f0e42 0x1431d80070c1e 0x3))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,200),(1,192),(3,224),(4,12953264180),(5,127008694083624),(6,253),(11,968357486392680489),(12,9298028309044511604789),(13,118211191750709),(15,7121289985948788359208),(17,56221839797609283476430872),(20,70126183909212793113837608),(21,15100207189),(22,1753174),(29,106115557081140),(30,1013427577392660504),(31,591806975566251743562404733063),(43,14362083382),(44,127008694149313),(51,127008090284233),(68,869298093988085920),(80,1035888394414751785),(82,15638011944),(99,702645110458204181),(126,12953460776),(134,106115287646248),(154,711654508669083673),(157,8560118009300832780328),(163,1044947826982265005),(168,123709420699676),(173,101715026550825),(176,1013429777288773836),(187,126458938441830),(268,57181517307945),(271,7449534502),(477,14429986988),(598,8486204919017993052181),(629,562980193548083225),(776,1013430326641827997),(958,106115557081245),(1250,127557242003632),(1328,8301904129064263073949),(1358,85772108734599),(1492,1062977070509400240),(1494,123708548317337),(1495,123709488177312),(1511,184665178586120209),(1566,56628540252201),(1612,85765463941141)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1969571 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0xb40158bad1005 0x160038001175e 0x2240a3861102c1 0x190c4e280030efa) (w 0x1c5d784dd0cca 0x13ac0a8400f8002 0x29407e8057001e 0xc006857311fa)) (q (w 0x2ebc01680050056 0x15a002c001000e 0x164007c177187a 0x1c2b98baf000a) (w 0x4ea002c0010006 0xfc00d82350792 0x1641dd81470532 0x199432189c51752))) (q (q (w 0x4605284dd01fa 0xb401e802b0269 0x71c0e880010022 0x1c001800503ae) (w 0x140eb80168023 0x4e00180070022 0xc0eb815b0045 0x47200ac005000e)) (q (w 0x9cc00980151932 0x56c00c81950776 0x140e8801103ae 0x3c0068003000e) (w 0xc000857300b2 0xa2002c011000e 0xec530801f153a 0x3f400586650c86)))) (q (q (q (w 0x1c08684dd014a 0xc00280090002 0x31c5e787d88017 0x862006c7f91132) (w 0x34405800f8bca 0x2ebc0ca81d103b2 0x1c000850b00ce 0xc00280090016)) (q (w 0x23dc256811c8023 0x7440ec800d001e 0x142c0338baf032a 0x2400580070002) (w 0x160088003000a 0x8742f2821f0141 0x15c015805911ee 0x15cc0058005005a))) (w 0x18001000e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h11 h28 h41 h44 h58 h59 h60 h64 h81 h91 h106 h111 h120 h127 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1969571 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3928,(R u1 Z3 1),(R u1 Z3 1)⟩,Z923,Z1751,Z2689⟩,⟨⟨Z187,(R Z4039 u106 106),Z187,Z187⟩,(R u21 Z1077 21),(R u101 Z1896 101),(R u121 Z2938 121)⟩,⟨⟨(R Z507 u106 106),Z4125,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1294,(R Z2218 u111 111),Z3390⟩,⟨Z744,Z1539,Z2472,Z3694⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3949,(R u1 Z44 1),(R u1 Z44 1)⟩,Z954,Z1797,(R Z2777 u56 56)⟩,⟨⟨Z335,(R Z4058 u91 91),Z335,Z335⟩,Z1129,(R u101 Z1937 101),(R u57 Z3112 57)⟩,⟨⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),Z4152,(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2290 37),Z3496⟩,⟨Z784,Z1561,Z2551,Z3769⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3970 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1001,(R (R Z1839 u44 44) u164 164),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R u1 Z414 1),Z4080,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1180,(R Z2009 u111 111),Z3201⟩,⟨(R Z642 u5 5),(R u21 Z1462 21),Z2347,Z3553⟩,⟨Z810,(R (R Z1627 u28 28) u160 160),Z2604,Z3866⟩⟩,⟨⟨⟨Z160,Z4020,Z160,Z160⟩,Z1040,Z1870,(R u120 Z2908 120)⟩,⟨⟨Z471,(R Z4103 u106 106),Z471,Z471⟩,Z1222,(R u120 Z2056 120),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨Z677,Z1513,Z2383,Z3639⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1678 1) 37),Z2651,Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3932,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z927,(R Z1763 u106 106),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z272 u5 5),Z4043,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1082 21),Z1905,(R u121 Z2942 121)⟩,⟨⟨Z542,Z4131,Z542,Z542⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2222 u111 111),Z3417⟩,⟨Z751,Z1543,(R Z2483 u111 111),Z3746⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3953,(R u65 Z64 65),(R u65 Z64 65)⟩,Z968,Z1801,(R u120 Z2793 120)⟩,⟨⟨(R Z352 u69 69),Z4065,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1140 21),Z1958,(R u121 Z3137 121)⟩,⟨Z597,Z1431,(R u101 Z2320 101),Z3505⟩,⟨Z790,Z1582,(R (R Z2563 u58 58) u178 178),Z3811⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3974,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1015 u28 28) u148 148),(R (R Z1844 u44 44) u164 164),(R u127 Z2850 127)⟩,⟨⟨(R u65 Z443 65),Z4084,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1190,(R Z2035 u56 56),(R Z3207 u128 128)⟩,⟨Z648,(R u85 Z1484 85),Z2358,Z3601⟩,⟨Z815,Z1638,(R (R Z2616 u59 59) u179 179),Z3872⟩⟩,⟨⟨⟨Z172,Z4024,Z172,Z172⟩,(R u21 Z1048 21),(R u37 Z1876 37),(R u57 Z2923 57)⟩,⟨⟨Z475,Z4107,Z475,Z475⟩,(R u120 Z1228 120),(R u121 Z2106 121),Z3321⟩,⟨(R Z695 u142 142),Z1519,Z2391,Z3645⟩,⟨Z894,(R u101 (R u65 Z1704 65) 101),(R u60 Z2661 60),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3938,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z933 u81 81),Z1773,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z295 u69 69),(R Z4050 u91 91),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1104 85),(R u37 Z1910 37),(R u121 Z2977 121)⟩,⟨⟨Z551,Z4136,Z551,Z551⟩,Z1331,Z2267,Z3470⟩,⟨Z767,Z1547,(R Z2487 u128 128),Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3959,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z983 u81 81) u91 91),Z1811,Z2797⟩,⟨⟨(R Z377 u136 136),Z4069,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1156 85),(R u37 Z1969 37),Z3158⟩,⟨Z609,(R (R Z1444 u91 91) u124 124),Z2330,Z3521⟩,⟨Z796,(R u127 Z1589 127),Z2586,Z3818⟩⟩,⟨⟨⟨Z141,(R Z3985 u91 91),Z141,Z141⟩,Z1029,Z1857,(R u120 Z2889 120)⟩,⟨⟨Z459,Z4088,Z459,Z459⟩,Z1199,Z2046,(R (R u127 Z3259 127) u128 128)⟩,⟨Z660,Z1496,Z2370,Z3608⟩,⟨Z819,(R Z1654 u128 128),Z2641,Z3896⟩⟩,⟨⟨⟨Z177,Z4028,Z177,Z177⟩,(R u85 Z1060 85),(R u37 Z1885 37),(R u121 Z2930 121)⟩,⟨⟨Z480,(R Z4114 u106 106),Z480,Z480⟩,(R u57 Z1242 57),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3327⟩,⟨Z718,Z1527,(R Z2408 u63 63),Z3663⟩,⟨Z899,Z1726,(R u120 Z2674 120),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3945 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,Z943,Z1785,Z2753⟩,⟨⟨(R Z323 u5 5),(R (R Z4054 u91 91) u106 106),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1109 85),(R u101 Z1932 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z565,Z4143,Z565,Z565⟩,Z1338,(R (R Z2275 u106 106) u124 124),Z3489⟩,⟨Z780,Z1553,(R u121 Z2516 121),Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3966,(R u1 Z92 1),(R u1 Z92 1)⟩,Z990,Z1817,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z404,Z4073,Z404,Z404⟩,(R u85 Z1168 85),(R u101 Z1985 101),(R u64 Z3174 64)⟩,⟨Z615,(R u21 Z1452 21),Z2341,Z3546⟩,⟨Z804,Z1606,Z2591,Z3823⟩⟩,⟨⟨⟨Z152,Z4013,Z152,Z152⟩,Z1036,Z1866,(R u120 Z2897 120)⟩,⟨⟨Z465,Z4092,Z465,Z465⟩,Z1216,Z2052,(R u127 (R Z3263 u111 111) 127)⟩,⟨(R Z668 u69 69),Z1507,(R Z2377 u106 106),Z3613⟩,⟨Z823,(R Z1658 u128 128),Z2646,(R Z3902 u91 91)⟩⟩,⟨⟨⟨Z182,Z4035,Z182,Z182⟩,(R u85 Z1068 85),(R u101 Z1891 101),(R u121 Z2934 121)⟩,⟨⟨Z491,(R Z4118 u106 106),Z491,Z491⟩,Z1256,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3359⟩,⟨Z723,Z1533,(R u64 Z2445 64),Z3670⟩,⟨Z906,Z1732,(R u120 Z2680 120),(R Z3924 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3929 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,Z924,Z1754,(R u120 Z2692 120)⟩,⟨⟨Z189,Z4040,Z189,Z189⟩,(R u21 Z1078 21),(R u101 Z1898 101),(R u121 Z2939 121)⟩,⟨⟨(R Z509 u106 106),Z4126,(R Z509 u106 106),(R Z509 u106 106)⟩,Z1296,(R Z2219 u111 111),Z3412⟩,⟨(R (R Z745 u11 11) u143 143),Z1540,Z2474,Z3696⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3950 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,Z956,Z1798,(R u120 Z2790 120)⟩,⟨⟨Z344,(R Z4059 u91 91),Z344,Z344⟩,(R u21 Z1130 21),(R u101 Z1938 101),(R u57 Z3124 57)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4158,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R u101 Z2307 101),Z3500⟩,⟨Z786,Z1565,Z2557,Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3971,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1011 u28 28) u148 148),(R (R Z1840 u44 44) u164 164),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R (R (R Z429 u11 11) u41 41) u137 137),(R Z4081 u106 106),(R (R (R Z429 u11 11) u41 41) u137 137),(R (R (R Z429 u11 11) u41 41) u137 137)⟩,Z1182,Z2011,Z3204⟩,⟨(R Z643 u5 5),(R u85 Z1475 85),Z2348,Z3559⟩,⟨Z811,Z1633,Z2610,Z3868⟩⟩,⟨⟨⟨Z161,Z4021,Z161,Z161⟩,Z1041,(R u37 Z1873 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z472,Z4104,Z472,Z472⟩,(R u120 Z1223 120),(R u120 Z2057 120),Z3317⟩,⟨Z681,Z1514,Z2386,Z3641⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1692 65) 101),(R u60 Z2655 60),(R Z3907 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3933,(R u65 Z19 65),(R u65 Z19 65)⟩,Z929,Z1765,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z284,Z4044,Z284,Z284⟩,(R u21 Z1083 21),(R u37 Z1906 37),(R u121 Z2943 121)⟩,⟨⟨Z543,Z4133,Z543,Z543⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2254,Z3446⟩,⟨Z752,Z1544,(R (R Z2484 u111 111) u128 128),Z3747⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3954,(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,Z1808,(R u120 Z2794 120)⟩,⟨⟨Z370,Z4066,Z370,Z370⟩,(R u21 Z1142 21),(R u37 Z1959 37),(R u121 Z3138 121)⟩,⟨Z598,Z1432,(R u101 Z2322 101),Z3506⟩,⟨Z792,(R u127 Z1583 127),(R (R Z2565 u58 58) u178 178),Z3813⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3975,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1016,Z1845,(R u127 Z2852 127)⟩,⟨⟨(R u65 Z449 65),Z4085,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1193,Z2042,(R Z3208 u128 128)⟩,⟨Z651,(R u85 Z1487 85),Z2359,Z3602⟩,⟨Z816,Z1640,(R (R Z2618 u59 59) u179 179),Z3888⟩⟩,⟨⟨⟨Z174,Z4025,Z174,Z174⟩,(R u21 Z1052 21),(R u37 Z1878 37),(R u57 Z2925 57)⟩,⟨⟨Z477,Z4108,Z477,Z477⟩,Z1229,(R u121 Z2109 121),Z3322⟩,⟨Z698,Z1520,Z2395,Z3647⟩,⟨Z896,Z1712,(R u60 Z2662 60),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3940,(R u65 Z27 65),(R u65 Z27 65)⟩,Z936,Z1774,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z296 u69 69),(R Z4051 u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1106 85),(R u37 Z1911 37),(R u121 Z2979 121)⟩,⟨⟨Z556,Z4139,Z556,Z556⟩,Z1335,(R (R Z2270 u106 106) u124 124),Z3471⟩,⟨(R Z772 u111 111),Z1548,Z2488,Z3753⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3963,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z984 u81 81) u91 91),Z1813,Z2799⟩,⟨⟨Z385,Z4070,Z385,Z385⟩,(R u85 Z1157 85),(R u37 Z1970 37),(R u64 Z3161 64)⟩,⟨Z612,(R (R Z1445 u91 91) u124 124),Z2335,Z3522⟩,⟨Z800,(R u127 Z1595 127),Z2588,Z3820⟩⟩,⟨⟨⟨Z149,Z3987,Z149,Z149⟩,Z1030,Z1860,(R u120 Z2891 120)⟩,⟨⟨Z460,Z4089,Z460,Z460⟩,(R Z1206 u56 56),Z2048,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨Z663,Z1500,Z2371,Z3609⟩,⟨Z820,(R Z1655 u128 128),Z2642,Z3897⟩⟩,⟨⟨⟨Z178,Z4029,Z178,Z178⟩,(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2931 121)⟩,⟨⟨Z484,(R Z4115 u106 106),Z484,Z484⟩,(R u57 Z1245 57),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3328⟩,⟨Z720,Z1529,Z2435,Z3665⟩,⟨Z901,Z1727,Z2676,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3946,(R u1 Z38 1),(R u1 Z38 1)⟩,Z944,Z1787,Z2770⟩,⟨⟨(R Z326 u5 5),(R Z4055 u91 91),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1111 85),(R u101 Z1933 101),(R u121 Z3039 121)⟩,⟨⟨Z576,Z4146,Z576,Z576⟩,Z1339,Z2276,Z3491⟩,⟨Z781,Z1554,(R Z2537 u81 81),Z3757⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3967,(R u1 Z101 1),(R u1 Z101 1)⟩,Z992,Z1818,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z405,Z4074,Z405,Z405⟩,(R u85 Z1169 85),(R u101 Z1987 101),Z3178⟩,⟨Z616,(R u21 Z1456 21),Z2342,Z3547⟩,⟨Z806,Z1614,Z2592,Z3824⟩⟩,⟨⟨⟨Z155,Z4017,Z155,Z155⟩,Z1037,Z1867,(R u120 Z2901 120)⟩,⟨⟨Z466,Z4093,Z466,Z466⟩,(R u120 Z1217 120),(R u120 Z2053 120),(R u64 (R u60 Z3276 60) 64)⟩,⟨(R Z669 u69 69),Z1510,(R Z2378 u106 106),Z3632⟩,⟨Z824,Z1659,Z2647,Z3903⟩⟩,⟨⟨⟨Z183,Z4036,Z183,Z183⟩,(R u85 Z1073 85),(R u101 Z1892 101),(R u121 Z2935 121)⟩,⟨⟨Z497,(R Z4119 u106 106),Z497,Z497⟩,(R u121 Z1268 121),(R (R (R (R (R Z2193 u11 11) u41 41) u44 44) u59 59) u171 171),Z3372⟩,⟨Z724,Z1536,Z2450,Z3689⟩,⟨Z908,Z1734,Z2683,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3930,(R u1 Z7 1),(R u1 Z7 1)⟩,Z925,Z1757,(R Z2697 u124 124)⟩,⟨⟨Z190,Z4041,Z190,Z190⟩,(R u21 Z1080 21),(R u101 Z1901 101),(R u121 Z2940 121)⟩,⟨⟨(R Z510 u106 106),Z4127,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1305,Z2220,Z3413⟩,⟨(R (R Z746 u11 11) u143 143),Z1541,Z2476,Z3742⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3951,(R u65 Z62 65),(R u65 Z62 65)⟩,Z959,Z1799,(R u120 Z2791 120)⟩,⟨⟨(R Z347 u69 69),(R Z4060 u91 91),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1131 21),(R u101 Z1939 101),(R Z3129 u63 63)⟩,⟨⟨Z592,Z4159,Z592,Z592⟩,(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),(R u101 Z2310 101),Z3501⟩,⟨Z788,Z1570,Z2560,Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3972,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1013 u28 28) u148 148),(R (R Z1842 u44 44) u164 164),(R u120 Z2842 120)⟩,⟨⟨(R u65 Z434 65),(R Z4082 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1187,Z2029,(R Z3205 u128 128)⟩,⟨Z645,(R u85 Z1481 85),Z2353,Z3560⟩,⟨Z812,Z1635,Z2613,Z3870⟩⟩,⟨⟨⟨Z163,Z4022,Z163,Z163⟩,(R u21 Z1044 21),(R u37 Z1874 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z473,Z4105,Z473,Z473⟩,(R u120 Z1226 120),Z2059,Z3318⟩,⟨Z683,Z1517,Z2387,Z3642⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1698 65) 101),(R u60 Z2656 60),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3934,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z930 u81 81),Z1770,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z287,Z4045,Z287,Z287⟩,(R u21 Z1085 21),(R u37 Z1907 37),(R u121 Z2944 121)⟩,⟨⟨Z545,Z4134,Z545,Z545⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2256,Z3449⟩,⟨Z753,Z1545,(R (R Z2485 u111 111) u128 128),Z3749⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3955,(R u65 Z67 65),(R u65 Z67 65)⟩,Z972,Z1809,(R u120 Z2795 120)⟩,⟨⟨Z373,Z4067,Z373,Z373⟩,(R u21 Z1143 21),(R u37 Z1960 37),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z602,Z1434,(R Z2325 u111 111),Z3517⟩,⟨Z794,Z1587,(R (R Z2566 u58 58) u178 178),Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3976,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1017,Z1849,(R u120 Z2886 120)⟩,⟨⟨(R u65 Z450 65),Z4086,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1194,(R u120 Z2043 120),(R Z3210 u128 128)⟩,⟨Z654,(R u85 Z1490 85),Z2365,Z3603⟩,⟨Z817,Z1646,(R (R Z2619 u59 59) u179 179),Z3892⟩⟩,⟨⟨⟨Z175,Z4026,Z175,Z175⟩,(R u21 Z1057 21),(R u37 Z1879 37),(R u57 Z2927 57)⟩,⟨⟨Z478,Z4109,Z478,Z478⟩,Z1235,Z2135,Z3323⟩,⟨Z700,Z1521,Z2400,Z3651⟩,⟨Z897,Z1723,Z2663,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3943,(R u65 Z32 65),(R u65 Z32 65)⟩,Z941,Z1775,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z300,(R Z4052 u91 91),Z300,Z300⟩,(R u85 Z1107 85),(R u37 Z1912 37),(R u121 Z2981 121)⟩,⟨⟨(R Z559 u91 91),Z4141,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1336,(R (R Z2272 u106 106) u124 124),Z3475⟩,⟨Z777,Z1550,(R u57 Z2490 57),Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3964,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z988 u81 81) u91 91),Z1814,Z2804⟩,⟨⟨Z402,Z4071,Z402,Z402⟩,(R u85 Z1159 85),(R u37 Z1972 37),Z3168⟩,⟨Z613,Z1447,Z2336,Z3524⟩,⟨Z801,(R u127 Z1599 127),Z2589,Z3821⟩⟩,⟨⟨⟨Z150,Z3989,Z150,Z150⟩,Z1032,Z1862,(R u120 Z2892 120)⟩,⟨⟨Z462,Z4090,Z462,Z462⟩,Z1213,(R u120 Z2049 120),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨(R Z665 u69 69),Z1501,Z2375,Z3610⟩,⟨Z821,(R Z1656 u128 128),Z2644,Z3900⟩⟩,⟨⟨⟨Z180,Z4032,Z180,Z180⟩,(R u85 Z1064 85),(R u101 Z1889 101),(R u121 Z2932 121)⟩,⟨⟨Z486,(R Z4116 u106 106),Z486,Z486⟩,(R u57 Z1248 57),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3351⟩,⟨Z721,Z1530,(R u64 Z2438 64),Z3666⟩,⟨Z903,Z1729,Z2677,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,Z945,Z1788,Z2771⟩,⟨⟨Z331,(R Z4056 u91 91),Z331,Z331⟩,(R u85 Z1112 85),(R u101 Z1934 101),Z3105⟩,⟨⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),Z4148,(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140)⟩,Z1340,(R u37 Z2278 37),Z3493⟩,⟨Z782,Z1558,Z2541,Z3765⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3968,(R u1 Z104 1),(R u1 Z104 1)⟩,Z993,Z1819,(R u120 Z2838 120)⟩,⟨⟨Z406,Z4077,Z406,Z406⟩,(R u85 Z1170 85),(R u101 Z1996 101),(R (R Z3183 u58 58) u190 190)⟩,⟨Z617,(R u21 Z1458 21),Z2345,Z3548⟩,⟨Z807,(R u64 Z1616 64),Z2593,Z3825⟩⟩,⟨⟨⟨Z158,(R Z4018 u91 91),Z158,Z158⟩,Z1038,Z1868,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z469,Z4099,Z469,Z469⟩,Z1219,(R u120 Z2054 120),(R u64 (R u60 Z3277 60) 64)⟩,⟨(R Z670 u69 69),Z1511,(R Z2380 u106 106),Z3635⟩,⟨Z825,(R u37 (R u1 Z1666 1) 37),(R u60 Z2649 60),Z3904⟩⟩,⟨⟨⟨Z185,Z4037,Z185,Z185⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1894 101),(R u121 Z2936 121)⟩,⟨⟨Z499,(R Z4122 u106 106),Z499,Z499⟩,(R u121 Z1271 121),(R (R (R (R (R Z2194 u11 11) u41 41) u44 44) u59 59) u171 171),Z3375⟩,⟨Z734,Z1537,(R u64 Z2451 64),Z3690⟩,⟨Z920,Z1735,(R u120 Z2685 120),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3931,(R u1 Z9 1),(R u1 Z9 1)⟩,Z926,(R Z1760 u106 106),Z2700⟩,⟨⟨Z191,Z4042,Z191,Z191⟩,(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121)⟩,⟨⟨Z539,Z4128,Z539,Z539⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2221 u111 111),Z3415⟩,⟨(R (R Z749 u11 11) u143 143),Z1542,(R (R Z2482 u111 111) u128 128),Z3745⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3952,(R u65 Z63 65),(R u65 Z63 65)⟩,Z962,Z1800,(R u120 Z2792 120)⟩,⟨⟨(R Z350 u69 69),(R Z4063 u91 91),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1133 21),(R u101 Z1940 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z596,(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3503⟩,⟨Z789,(R Z1577 u63 63),(R (R Z2562 u58 58) u178 178),Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3973,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1014 u28 28) u148 148),(R (R Z1843 u44 44) u164 164),(R u127 Z2849 127)⟩,⟨⟨(R u65 Z437 65),Z4083,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1188,(R Z2032 u56 56),(R Z3206 u128 128)⟩,⟨Z647,(R u85 Z1482 85),Z2354,Z3598⟩,⟨Z813,Z1637,(R (R Z2615 u59 59) u179 179),Z3871⟩⟩,⟨⟨⟨Z164,(R Z4023 u106 106),Z164,Z164⟩,(R u21 Z1046 21),(R u37 Z1875 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z474,Z4106,Z474,Z474⟩,(R u120 Z1227 120),(R u121 Z2102 121),Z3319⟩,⟨Z688,Z1518,Z2389,Z3644⟩,⟨Z883,(R u101 (R u65 Z1703 65) 101),Z2657,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3935,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z932 u81 81),Z1771,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z293,Z4048,Z293,Z293⟩,(R u85 Z1103 85),(R u37 Z1908 37),(R u121 Z2945 121)⟩,⟨⟨Z547,Z4135,Z547,Z547⟩,Z1328,Z2258,Z3469⟩,⟨Z764,Z1546,(R (R Z2486 u111 111) u128 128),Z3750⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3956,(R u65 Z68 65),(R u65 Z68 65)⟩,Z981,Z1810,Z2796⟩,⟨⟨(R Z376 u136 136),(R Z4068 u106 106),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1144 21),(R u37 Z1961 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z604,Z1437,Z2329,Z3519⟩,⟨Z795,(R u127 Z1588 127),(R (R Z2567 u58 58) u178 178),Z3817⟩⟩,⟨⟨⟨Z139,Z3979,Z139,Z139⟩,Z1027,Z1855,(R u120 Z2888 120)⟩,⟨⟨Z455,Z4087,Z455,Z455⟩,Z1196,(R u120 Z2045 120),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨Z657,(R u85 Z1493 85),Z2369,Z3606⟩,⟨Z818,Z1649,Z2626,Z3895⟩⟩,⟨⟨⟨Z176,Z4027,Z176,Z176⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1880 37),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z479,Z4112,Z479,Z479⟩,(R u57 Z1239 57),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3325⟩,⟨Z710,Z1524,(R Z2406 u63 63),Z3661⟩,⟨Z898,Z1724,(R u60 Z2667 60),Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3944,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z942,Z1782,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z317,(R Z4053 u91 91),Z317,Z317⟩,(R u85 Z1108 85),(R u37 Z1913 37),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R Z564 u91 91),Z4142,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1337,(R (R Z2273 u106 106) u124 124),Z3488⟩,⟨Z778,Z1551,Z2511,Z3755⟩⟩,⟨⟨⟨Z88,(R Z3965 u91 91),Z88,Z88⟩,Z989,Z1815,Z2806⟩,⟨⟨Z403,Z4072,Z403,Z403⟩,(R u85 Z1166 85),(R u37 Z1973 37),(R u64 Z3172 64)⟩,⟨Z614,(R u21 Z1449 21),Z2340,Z3545⟩,⟨Z803,(R Z1600 u91 91),Z2590,Z3822⟩⟩,⟨⟨⟨Z151,Z4006,Z151,Z151⟩,Z1035,Z1865,(R u120 Z2895 120)⟩,⟨⟨Z463,Z4091,Z463,Z463⟩,(R u120 Z1215 120),(R u120 Z2051 120),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨(R Z666 u69 69),Z1506,(R Z2376 u106 106),Z3612⟩,⟨Z822,(R Z1657 u128 128),Z2645,Z3901⟩⟩,⟨⟨⟨Z181,(R Z4034 u91 91),Z181,Z181⟩,(R u85 Z1066 85),(R u101 Z1890 101),(R u121 Z2933 121)⟩,⟨⟨Z488,(R Z4117 u106 106),Z488,Z488⟩,(R u57 Z1251 57),Z2170,Z3353⟩,⟨Z722,Z1532,Z2439,Z3668⟩,⟨Z904,Z1730,(R u120 Z2679 120),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3948,(R u1 Z43 1),(R u1 Z43 1)⟩,Z946,Z1796,(R Z2776 u56 56)⟩,⟨⟨Z332,(R Z4057 u91 91),Z332,Z332⟩,Z1128,(R u101 Z1936 101),(R u57 Z3111 57)⟩,⟨⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),Z4149,(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140)⟩,Z1352,(R u37 Z2284 37),Z3495⟩,⟨Z783,Z1559,Z2547,Z3767⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3969,(R u65 Z116 65),(R u65 Z116 65)⟩,Z995,Z1822,(R u120 Z2839 120)⟩,⟨⟨(R u1 Z411 1),Z4079,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1171 85),(R u101 Z2000 101),Z3192⟩,⟨Z619,(R u21 Z1461 21),Z2346,Z3551⟩,⟨Z809,(R u64 Z1622 64),Z2594,Z3854⟩⟩,⟨⟨⟨Z159,Z4019,Z159,Z159⟩,Z1039,Z1869,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z470,Z4100,Z470,Z470⟩,(R u120 Z1221 120),Z2055,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z671,Z1512,(R Z2381 u106 106),Z3637⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),Z2650,Z3905⟩⟩,⟨⟨⟨Z186,Z4038,Z186,Z186⟩,Z1076,(R u101 Z1895 101),(R u121 Z2937 121)⟩,⟨⟨Z502,Z4124,Z502,Z502⟩,Z1288,(R Z2217 u111 111),Z3384⟩,⟨Z740,Z1538,(R (R Z2457 u44 44) u176 176),Z3691⟩,⟨Z922,Z1750,(R u120 Z2686 120),Z3927⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
