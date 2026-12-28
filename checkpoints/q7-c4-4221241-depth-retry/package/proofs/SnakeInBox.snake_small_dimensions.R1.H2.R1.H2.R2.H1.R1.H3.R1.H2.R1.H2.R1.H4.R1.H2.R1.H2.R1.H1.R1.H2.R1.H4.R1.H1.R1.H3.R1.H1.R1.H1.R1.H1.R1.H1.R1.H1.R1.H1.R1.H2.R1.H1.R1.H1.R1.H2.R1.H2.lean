import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2755178 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16643981412) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218125) (lf 132506252353741) (lf 1121531562716496056)) (node (lf 112711552966797) (lf 4161060886) (lf 1024077) (lf 3260709)) (node (lf 5838725143) (lf 12752191664) (lf 1892455) (lf 126453501706256)) (node (lf 417827) (lf 1695949) (lf 132507192058031) (lf 13087703092))) (node (node (node (lf 4630618117) (lf 17047576702) (lf 4630618117) (lf 4630618117)) (lf 11745419407) (lf 14698569875) (lf 8389500989)) (node (lf 2951623176328392572936) (lf 68723570860085) (lf 69825364451359) (lf 3211583)) (node (lf 87421711769747) (lf 5167947781) (lf 132506789404873) (lf 126454307012636)) (node (lf 94569074278532) (lf 630797) (lf 132507192107241) (lf 15033172035))) (node (node (lf 4765048839) (lf 132503030833297) (lf 9076798002144061571270) (lf 69826371108926)) (node (lf 7748434236364146507923) (lf 12685058205) (lf 140202699612375) (lf 3211601)) (node (lf 103364630364300) (lf 98531217785703672605851654) (lf 1941613) (lf 126454441230366)) (node (lf 2550431752) (lf 4058707078566841466894) (lf 2023669) (lf 17047249022))) (node (node (lf 73735) (lf 32988906012692) (lf 1007707) (lf 3326211)) (node (lf 99516339626117) (lf 11732696719070832476190) (lf 123709958062288) (lf 3244399)) (node (lf 999903581552459926) (lf 360328107062231048) (lf 1135039063399415980) (lf 15033720928)) (node (lf 1925307) (lf 62127843418185) (lf 16980582645) (lf 131955757547606)))) (node (node (node (node (lf 1597573) (lf 15772467302) (lf 1597573) (lf 1597573)) (lf 3288719375) (lf 123709085524113) (lf 8389615675)) (node (lf 87420906365063) (lf 4228358203) (lf 12839492374438240419868) (lf 3244331)) (node (lf 86871553228934) (lf 581699) (lf 56631426072614) (lf 136349106503696)) (node (lf 1466531) (lf 1695939) (lf 140203773452463) (lf 12080414772))) (node (node (node (lf 2508919334607006007301) (lf 138555109113976) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 8781505959783715618958) (lf 565269) (lf 139105000128700)) (node (lf 936845489248256136) (lf 68723570810909) (lf 105784551419033653416149022) (lf 3178821)) (node (lf 102815008776339) (lf 109964384813188) (lf 131957033582792) (lf 136349911810076)) (node (lf 319495) (lf 15906480269) (lf 1085498367919587504) (lf 15435874371))) (node (node (lf 11208302727) (lf 434227) (lf 9076798002144061472918) (lf 1148555360443678910)) (node (lf 29139004465171) (lf 16980091037) (lf 122609976598687) (lf 3342685)) (node (lf 34636831121431) (lf 127007486189767) (lf 68727060930637) (lf 136350046027806)) (node (lf 483373) (lf 14966972615) (lf 2007219) (lf 126457259802696))) (node (node (lf 139273) (lf 9002857885867424759972) (lf 1126021967331868826) (lf 3326221)) (node (lf 2080563219) (lf 17114325167) (lf 15101264080) (lf 3187075)) (node (lf 53328528793629) (lf 119311039013063) (lf 69826572574823) (lf 15436374118)) (node (lf 4094042157) (lf 62127843385361) (lf 16712130791) (lf 15033204832)))) (node (node (node (node (lf 1335443) (lf 139653412798566) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 1728595) (lf 16980599003)) (node (lf 113810124972175) (lf 4501284810151336230938) (lf 53332690001999) (lf 3178801)) (node (lf 2214764553) (lf 1630403) (lf 131407143297191) (lf 10940022812)) (node (lf 3020201989) (lf 1925339) (lf 62129856946257) (lf 131953475846196))) (node (node (lf 11074183301) (lf 3288702993) (lf 51682885648454) (lf 2089087)) (node (lf 5570207763) (lf 11658900734476825231388) (lf 140202833862875) (lf 3342663)) (node (lf 981886983818403986) (lf 56630151028807) (lf 893035) (lf 10940039198)) (node (lf 6912532487) (lf 6376005711) (lf 1085497268139327664) (lf 1925315))) (node (node (lf 13355835527) (lf 417811) (lf 136903762043081) (lf 9408965512754617893054)) (node (lf 237589) (lf 139100905906333) (lf 1843297) (lf 3309923)) (node (lf 52231030431767) (lf 127008023109831) (lf 68726792429613) (lf 12080930868)) (node (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 2023603) (lf 136352864600136))) (node (node (lf 110510650499207) (lf 9002857885867424645268) (lf 1024091) (lf 3277083)) (node (lf 253975) (lf 1144019321196232862) (lf 59930162520101) (lf 10939924496)) (node (lf 2214830097) (lf 128107668906121) (lf 69826572574767) (lf 16107044899)) (node (lf 7315365933) (lf 123709085573321) (lf 16577781975) (lf 131956428636256)))) (node (node (node (node (lf 1409359877) (lf 16644923512) (lf 1409359877) (lf 1409359877)) (lf 11879702695) (lf 6107619411) (lf 16846119099)) (node (lf 927837190414786694) (lf 16845856923) (lf 53332689936415) (lf 3244349)) (node (lf 2147647496) (lf 5167980613) (lf 9076843046387410583718) (lf 109961632350236)) (node (lf 6778298373) (lf 7315529805) (lf 62129789829200) (lf 13422362691))) (node (node (lf 2617319431) (lf 11879702673) (lf 122610110882003) (lf 69826438225983)) (node (lf 14161191059) (lf 103916399665309) (lf 123710025162911) (lf 3260747)) (node (lf 4093911069) (lf 56629748359175) (lf 1941739) (lf 109961766567966)) (node (lf 2617548809) (lf 5302181903) (lf 811091) (lf 16644595832))) (node (node (lf 7305658333200028598407) (lf 837768498751226002) (lf 1117015867454570696) (lf 3227907)) (node (lf 29139004465157) (lf 69823216705567) (lf 6510223393) (lf 3244397)) (node (lf 87421577519247) (lf 8486430125394151096454) (lf 139104396091597) (lf 13423108168)) (node (lf 1433763) (lf 62128917192783) (lf 1859795) (lf 14362116182))) (node (node (lf 86321394720901) (lf 4228177943) (lf 1024097) (lf 3277089)) (node (lf 712727) (lf 104466222612656) (lf 59380406698020) (lf 109960827043856)) (node (lf 10625756950164884652048) (lf 8560262138234951729288) (lf 110620845065368920025317422) (lf 16912769148)) (node (lf 15906250925) (lf 123709085573265) (lf 136904835801273) (lf 15435874404))))) (node (node (node (node (node (lf 1106053) (lf 16912449636) (lf 1106053) (lf 1106053)) (lf 8707709976289488437388) (lf 123709085556881) (lf 1121530463204868280)) (node (lf 1171471) (lf 16711622837) (lf 630813) (lf 3326245)) (node (lf 5838659591) (lf 12617973936) (lf 61029808136231) (lf 9664552976)) (node (lf 811043) (lf 1679555) (lf 140203907735759) (lf 109963242962996))) (node (node (node (lf 2483200005) (lf 136355548954736) (lf 2483200005) (lf 2483200005)) (lf 16040452263) (lf 680005) (lf 68727664902204)) (node (lf 792713258540826760) (lf 68723570860061) (lf 69825364418639) (lf 3244351)) (node (lf 102815008792731) (lf 6778560517) (lf 136904835915977) (lf 10469859356)) (node (lf 1368103) (lf 14027432133) (lf 132507057660081) (lf 15033983072))) (node (node (lf 2582715319200744800263) (lf 16174686353) (lf 8191327264458147414166) (lf 572024230268092478)) (node (lf 1220629) (lf 16980091061) (lf 122610245099679) (lf 3244381)) (node (lf 103364630315148) (lf 98531217821732469624815622) (lf 68727060930661) (lf 10604077086)) (node (lf 3221536776) (lf 14027448519) (lf 2056437) (lf 117661166649416))) (node (node (lf 4899020807) (lf 29140413874196) (lf 745499) (lf 3350935)) (node (lf 85771907383428) (lf 12819325087) (lf 15101313240) (lf 3285391)) (node (lf 999903581552459918) (lf 40136872591368) (lf 1080994218401956012) (lf 819235)) (node (lf 1053944579064430754) (lf 62128917192781) (lf 16712114357) (lf 136353804124246)))) (node (node (node (node (lf 1204359) (lf 131956831289446) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 132505178546321) (lf 8523833435)) (node (lf 96216999387271) (lf 4094124083) (lf 1826911) (lf 3260715)) (node (lf 2214780949) (lf 680003) (lf 60480052314150) (lf 138548129792016)) (node (lf 1859747) (lf 1794255) (lf 8855513644349823500462) (lf 126455917625396))) (node (node (node (lf 10000343173) (lf 139654620758136) (lf 10000343173) (lf 10000343173)) (lf 1450033) (lf 5503483924) (lf 139105000063164)) (node (lf 936845489248239752) (lf 68723570745373) (lf 105785658228184424664121374) (lf 3227973)) (node (lf 120409073901723) (lf 112163408068740) (lf 136355080093896) (lf 138548935098396)) (node (lf 843815) (lf 1062963875027648652) (lf 8892402629997261095088) (lf 15436636262))) (node (node (lf 13355786375) (lf 3959857203) (lf 9076798001593970114710) (lf 1148555360443547838)) (node (lf 3556941843) (lf 103915996946589) (lf 140202699579551) (lf 3211615)) (node (lf 52229017165847) (lf 127008023060679) (lf 68727060930605) (lf 138549069316126)) (node (lf 876589) (lf 13893165199) (lf 2056439) (lf 13422649416))) (node (node (lf 4899086345) (lf 9002857885867424759956) (lf 794715) (lf 3211535)) (node (lf 188435) (lf 17114325151) (lf 1859683) (lf 3219847)) (node (lf 2214846481) (lf 128107668906183) (lf 62129856897103) (lf 1925155)) (node (lf 7315267629) (lf 62128917192721) (lf 16712130775) (lf 126458870415456)))) (node (node (node (node (lf 1597587) (lf 16107044971) (lf 1597587) (lf 1597587)) (lf 4228243471) (lf 712787) (lf 16980598971)) (node (lf 113811198713999) (lf 12819341499) (lf 69825498701911) (lf 3211569)) (node (lf 2147663892) (lf 1728707) (lf 9076870068535266394310) (lf 98966515908636)) (node (lf 6778363941) (lf 1053962173398220994) (lf 62129856946225) (lf 136351522422836))) (node (node (lf 13221666949) (lf 7583703085) (lf 51682885648406) (lf 69827243663455)) (node (lf 3422740499) (lf 12685107381) (lf 123710025195679) (lf 3162443)) (node (lf 981886983952621714) (lf 43435608825863) (lf 909419) (lf 98966650126366)) (node (lf 127005338427527) (lf 7449747535) (lf 1007715) (lf 16107044931))) (node (node (lf 11208417415) (lf 12550840499) (lf 136904298930377) (lf 3162371)) (node (lf 3556941829) (lf 1564735) (lf 6510338129) (lf 3342691)) (node (lf 3468132018089646800910) (lf 118211393151111) (lf 110016382146554406048989228) (lf 1335363)) (node (lf 1433773) (lf 1712209) (lf 2056419) (lf 138551887888456))) (node (node (lf 110510650499205) (lf 4228276263) (lf 745501) (lf 3326235)) (node (lf 5838725143) (lf 12819341497) (lf 55531981545509) (lf 98965710602256)) (node (lf 6509830173) (lf 8560262142083443769540) (lf 69826438291535) (lf 16107462768)) (node (lf 11879686309) (lf 132505178595529) (lf 2039929) (lf 136354475212896)))) (node (node (node (node (lf 2483101701) (lf 16912449643) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 5839151123) (lf 2072701)) (node (lf 927837191354310790) (lf 9224227824150620029082) (lf 69825498701855) (lf 3277117)) (node (lf 1269787) (lf 6778593349) (lf 9076870068535266164902) (lf 117658213859356)) (node (lf 55528894275589) (lf 630853) (lf 62129789829168) (lf 13423370312))) (node (node (lf 4764803079) (lf 16174686383) (lf 119311441748167) (lf 69827176546398)) (node (lf 10403111059) (lf 139100906021045) (lf 140202833862863) (lf 3293515)) (node (lf 1946329101) (lf 56630687948871) (lf 1958123) (lf 117658348077086)) (node (lf 3288653833) (lf 7449862223) (lf 811059) (lf 16912449603))) (node (node (lf 1122313) (lf 1482805) (lf 136354476007624) (lf 3252619)) (node (lf 3557007381) (lf 4228243487) (lf 53332622835744) (lf 3309933)) (node (lf 105014032031887) (lf 1646665) (lf 139104396091565) (lf 14362001443)) (node (lf 1532079) (lf 53331750412305) (lf 1859763) (lf 126458199326806))) (node (node (lf 95118293082253) (lf 4161159206) (lf 794653) (lf 3293473)) (node (lf 2080563219) (lf 104466222612656) (lf 55531914428452) (lf 117657408552976)) (node (lf 1335331) (lf 8560262142083443769480) (lf 110621361574202983892762670) (lf 17046683683)) (node (lf 11611185293) (lf 123709085556937) (lf 1121531563521933528) (lf 876644))))) (node (node (node (node (node (lf 1204357) (lf 17046683748) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 132505178579089) (lf 2056315)) (node (lf 9961448981879765196806) (lf 16644513972) (lf 1024029) (lf 3162411)) (node (lf 118208171532435) (lf 1597507) (lf 60480052543558) (lf 15771762704)) (node (lf 1351843) (lf 1794253) (lf 140203907735727) (lf 117659824472116))) (node (node (node (lf 4630683653) (lf 138554572243056) (lf 4630683653) (lf 4630683653)) (lf 16040583343) (lf 679957) (lf 139105000128748)) (node (lf 936828446616682632) (lf 33538661785629) (lf 69825364418591) (lf 3277119)) (node (lf 120407194837147) (lf 97926681079912863791333380) (lf 136905372803273) (lf 15771861020)) (node (lf 385063) (lf 15906513101) (lf 132506789224625) (lf 819267))) (node (node (lf 9597689991) (lf 1080961229026328720) (lf 9076798002144061571222) (lf 140203773386943)) (node (lf 3556941843) (lf 12684992669) (lf 140202699612319) (lf 3277149)) (node (lf 1302559) (lf 98531217821735768159698950) (lf 62129722662989) (lf 15771877406)) (node (lf 3221520392) (lf 14966989007) (lf 2007267) (lf 123158724870216))) (node (node (lf 73733) (lf 32988905898004) (lf 14967070875) (lf 3178765)) (node (lf 98966046916740) (lf 17114325179) (lf 15101313232) (lf 3342703)) (node (lf 999903581552427150) (lf 43985364631560) (lf 1135037413930401964) (lf 1335396)) (node (lf 1417261) (lf 62128917192777) (lf 16980549813) (lf 138552827412566)))) (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 132506252353681) (lf 8523833403)) (node (lf 113809185431687) (lf 4228341787) (lf 53332690034775) (lf 3309867)) (node (lf 1543675913) (lf 811075) (lf 128108608413863) (lf 139647641436176)) (node (lf 1351717) (lf 1925327) (lf 9372026984762365821102) (lf 12080472116))) (node (node (node (lf 13221568645) (lf 139654889193596) (lf 13221568645) (lf 13221568645)) (lf 3288719377) (lf 1761367) (lf 1139548161054703804)) (node (lf 1204243) (lf 11658617006051033448476) (lf 105785658223678075989245982) (lf 3211591)) (node (lf 837756402579759250) (lf 1630279) (lf 136355549880520) (lf 139648446742556)) (node (lf 6912532487) (lf 1695823) (lf 1085498367919390896) (lf 1925187))) (node (node (lf 10134610055) (lf 3557187603) (lf 123709622509769) (lf 1148555359906676926)) (node (lf 1946329093) (lf 139100905971885) (lf 140202699514015) (lf 3318163)) (node (lf 34636831121423) (lf 118210990497927) (lf 62129722466349) (lf 139648580960286)) (node (lf 385059) (lf 16040845519) (lf 2023651) (lf 15772221512))) (node (node (lf 4899086345) (lf 9002839869819446395028) (lf 8389402715) (lf 3244303)) (node (lf 5838659603) (lf 140200551866527) (lf 6913040483) (lf 85771570872336)) (node (lf 6509830175) (lf 119310502125705) (lf 62129856897071) (lf 1335403)) (node (lf 4094009381) (lf 101553310987325458780586000) (lf 17114783975) (lf 15033262176)))) (node (node (node (node (lf 873787397950718084) (lf 16108052592) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 745555) (lf 17114816731)) (node (lf 96217938911367) (lf 12685107355) (lf 53332690001951) (lf 3326257)) (node (lf 1476558856) (lf 1859779) (lf 9076870068535266394278) (lf 10469531676)) (node (lf 3557072901) (lf 1679437) (lf 62129856716849) (lf 138550545711156))) (node (node (lf 1105927) (lf 7583703057) (lf 47834259308566) (lf 69827243663423)) (node (lf 3025491222364862709779) (lf 12685107357) (lf 123710025162959) (lf 3195211)) (node (lf 1286173) (lf 56630687899719) (lf 876643) (lf 10603749406)) (node (lf 95668720124038) (lf 6375989319) (lf 1007699) (lf 16107724912))) (node (node (lf 13355901063) (lf 12148170899) (lf 123159866687688) (lf 3187075)) (node (lf 172037) (lf 4228341791) (lf 6510338081) (lf 3178861)) (node (lf 3468267126628559273998) (lf 127008023044231) (lf 110016824881924623630434348) (lf 1597603)) (node (lf 1532077) (lf 53331750412361) (lf 2056403) (lf 139651399532616))) (node (node (lf 79174032212100) (lf 4228276247) (lf 8389353501) (lf 3211553)) (node (lf 188423) (lf 12819341489) (lf 59930162274341) (lf 9664225296)) (node (lf 53328528777233) (lf 7969930299079227113608) (lf 69826438291503) (lf 16644333688)) (node (lf 12685025453) (lf 114912858284177) (lf 136905775456441) (lf 138553498501216)))) (node (node (node (node (lf 4630585349) (lf 16913358972) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 14698602707) (lf 8389615725)) (node (lf 1187857) (lf 1548349) (lf 69825364451415) (lf 3309885)) (node (lf 10404368998033204142098) (lf 4899512325) (lf 9076870067985174806694) (lf 123155772080156)) (node (lf 88255274414894044026257412) (lf 7315497029) (lf 62129789599792) (lf 14362001475))) (node (node (lf 2617434119) (lf 11879686289) (lf 122610110881991) (lf 69827176546366)) (node (lf 12013756563) (lf 139100906021021) (lf 123710025097375) (lf 3342667)) (node (lf 846763051944411276) (lf 56630687883271) (lf 1925347) (lf 123155906297886)) (node (lf 3288637449) (lf 6375989263) (lf 679987) (lf 16913031292))) (node (node (lf 1140924423) (lf 33538661720085) (lf 778331) (lf 3260675)) (node (lf 3556941829) (lf 8523341871) (lf 123710025179345) (lf 3342701)) (node (lf 122606218076303) (lf 40136939708425) (lf 132507057627309) (lf 14362632278)) (node (lf 1925295) (lf 62127843434513) (lf 1728691) (lf 14362173526))) (node (node (lf 112710479126669) (lf 4161159190) (lf 8389402701) (lf 3326241)) (node (lf 5838659603) (lf 12752224440) (lf 486444291670442020) (lf 123154966773776)) (node (lf 303139) (lf 630851) (lf 140203907735783) (lf 17046986878)) (node (lf 15906218149) (lf 132505178579145) (lf 1121531563521933496) (lf 1925220))))) (node (node (node (node (node (lf 1335429) (lf 15435915366) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 132506252353737) (lf 8523849851)) (node (lf 9961593105864873598982) (lf 1531963) (lf 8389238813) (lf 3195179)) (node (lf 118208171532423) (lf 565315) (lf 60480052543526) (lf 131951059927056)) (node (lf 1368227) (lf 1925325) (lf 140203773452495) (lf 123157382692916))) (node (node (node (lf 4630814725) (lf 139654083887216) (lf 4630814725) (lf 4630814725)) (lf 16040452239) (lf 5570600981) (lf 1139548161054703804)) (node (lf 936845489248256140) (lf 68723570810925) (lf 69825364353055) (lf 3350935)) (node (lf 120407060603027) (lf 112713432342661) (lf 136355549880550) (lf 131951865233436)) (node (lf 6912598055) (lf 14027432077) (lf 1085498367919587536) (lf 1597540))) (node (node (lf 10134560903) (lf 1466419) (lf 9076770979996205891734) (lf 1148555360443678942)) (node (lf 172051) (lf 16980091053) (lf 140202699579599) (lf 3293533)) (node (lf 18144022421519) (lf 118211393167559) (lf 62129722662957) (lf 131951999451166)) (node (lf 385069) (lf 16040730831) (lf 2007251) (lf 13422592072))) (node (node (lf 4899020805) (lf 6936804533563976614036) (lf 16846119067) (lf 3244301)) (node (lf 1237015) (lf 12819226783) (lf 123709958062288) (lf 3252619)) (node (lf 2214846493) (lf 43985364615176) (lf 1957999) (lf 15435874339)) (node (lf 3288703013) (lf 53331750363153) (lf 17114800375) (lf 139652339056726)))) (node (node (node (node (lf 1597575) (lf 138553901154406) (lf 1597575) (lf 1597575)) (lf 3154436111) (lf 8265082710607389065360) (lf 17114833147)) (node (lf 96217938927759) (lf 8254906427) (lf 69825498701915) (lf 3326251)) (node (lf 2214780937) (lf 1614019) (lf 127008828350631) (lf 86871887822876)) (node (lf 3557138469) (lf 1794243) (lf 1974385) (lf 15772057652))) (node (node (lf 11074117765) (lf 7583703087) (lf 52232641372183) (lf 139104597409980)) (node (lf 1543675923) (lf 11658900734477227884572) (lf 123710025195735) (lf 3227975)) (node (lf 981871590655615122) (lf 47834058006599) (lf 1925227) (lf 10603487262)) (node (lf 6912598055) (lf 5436465223) (lf 1085498367650955440) (lf 1597547))) (node (node (lf 11208351879) (lf 483379) (lf 136904298930391) (lf 1148553160883421374)) (node (lf 3557007381) (lf 139100905971869) (lf 8265145767599913156766) (lf 3228003)) (node (lf 52231030448159) (lf 127007083520135) (lf 68726792429645) (lf 12080021539)) (node (lf 876603) (lf 16040714383) (lf 2023635) (lf 131954818023496))) (node (node (lf 598025) (lf 9002857884217955877012) (lf 6510305309) (lf 3244315)) (node (lf 2080563207) (lf 140200551768223) (lf 106993846205060452603936802) (lf 86871082516496)) (node (lf 53328528793617) (lf 128107668971721) (lf 69826572574799) (lf 1925283)) (node (lf 7315234853) (lf 101553901350691461298487312) (lf 17114783959) (lf 15772418144)))) (node (node (node (node (lf 1089541) (lf 16643981419) (lf 1089541) (lf 1089541)) (lf 4058562945784431820814) (lf 679955) (lf 17114816699)) (node (lf 113811198828687) (lf 12819325083) (lf 69825498701903) (lf 3178813)) (node (lf 2147663880) (lf 1613893) (lf 8781695141208057757862) (lf 13087506460)) (node (lf 6778429477) (lf 663629) (lf 62129722499121) (lf 139650057355316))) (node (node (lf 1543577607) (lf 11216124826914795126800) (lf 51682885550102) (lf 69827243532351)) (node (lf 10403094675) (lf 16980091067) (lf 140202833862871) (lf 3244363)) (node (lf 2214830107) (lf 47833655336967) (lf 1007723) (lf 13087522846)) (node (lf 3288653861) (lf 7449731143) (lf 1007667) (lf 16643981379))) (node (node (lf 13356032135) (lf 12550824083) (lf 136354006221000) (lf 3195139)) (node (lf 434197) (lf 8523341883) (lf 53332689952801) (lf 3195245)) (node (lf 3468267126078467915790) (lf 7896134315035445444742) (lf 110016824868412175078228012) (lf 13422362659)) (node (lf 1925293) (lf 62127843434569) (lf 2056371) (lf 123159664394326))) (node (node (lf 9887797121271134789636) (lf 3422871575) (lf 794701) (lf 3244321)) (node (lf 5838659591) (lf 12819308721) (lf 59380406698052) (lf 13087408144)) (node (lf 6509830161) (lf 8560226109437932765320) (lf 110621361578709332567834670) (lf 16912449571)) (node (lf 11879686285) (lf 132506252353743) (lf 136905641238745) (lf 139653010145376)))) (node (node (node (node (lf 1409392645) (lf 17046683755) (lf 1409392645) (lf 1409392645)) (lf 12819226791) (lf 14430134419) (lf 8389615677)) (node (lf 44533509529617) (lf 33539064504349) (lf 52232909938719) (lf 3326269)) (node (lf 10404369013426366930962) (lf 6778626117) (lf 136905372803303) (lf 10469802012)) (node (lf 99517413499013) (lf 893005) (lf 62129655382064) (lf 14362894422))) (node (node (lf 4764917767) (lf 16174686381) (lf 119311441649815) (lf 69827176415294)) (node (lf 14161240211) (lf 12685058221) (lf 140202833862815) (lf 3178833)) (node (lf 103364630364308) (lf 98530627489893313900199942) (lf 2056427) (lf 10604019742)) (node (lf 3221536804) (lf 7449731087) (lf 67076786634802) (lf 17046683715))) (node (node (lf 1140924423) (lf 32988906012708) (lf 745555) (lf 3293443)) (node (lf 99516339626131) (lf 8523341855) (lf 123709958062288) (lf 3211631)) (node (lf 999886538786652302) (lf 43985364631620) (lf 139104127393965) (lf 15033172003)) (node (lf 1532067) (lf 53331750395977) (lf 9224480056518695862450) (lf 15772336214))) (node (node (lf 95118293049477) (lf 3355754518) (lf 8389402653) (lf 3178789)) (node (lf 2080563207) (lf 12752224432) (lf 59380406452260) (lf 9664495632)) (node (lf 319523) (lf 12175328519692063703106) (lf 132507192058063) (lf 12080144436)) (node (lf 15906349229) (lf 114912724066449) (lf 1121531563521802424) (lf 16107044964))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c2417c3350861 0xb2c133c2670b92 0x18fa418c0e1033e 0x20d616f88338c0e) (w 0x78a41bc4130865 0x18fa41cc2e505d2 0x170c315483b8b6a 0x35c130462b8c5e)) (q (w 0x110241ec2490c5f 0x9fa41fc5ef098e 0x10da420c5090b76 0x35c0894843866a) (w 0xb740d2827a908b 0x196432d868903a2 0x89c04c48478002 0x17442ed85148133))) (q (q (w 0x212e07c81129093 0x191a426c5690c79 0x9f2427c5cf0baa 0x214e31f88518b6e) (w 0x215625e84b30725 0x9f242bc5bd0865 0x129421948598492 0x112242dc4130202)) (q (w 0xd1c221c4430b9e 0xb9c0f14449896a 0x13b4282485d85c6 0x2186307862890bf) (w 0x180630185c10c01 0x2182301c6eb0d69 0x219616188638bca 0x138a433c5e10bf5)))) (q (q (q (w 0xd3402c4869897e 0x132c175864a90d7 0x21be1a5844690db 0x18ea438c5e10bfd) (w 0x21d621888738b6a 0x180243bc60f0c4d 0x83c13d48798a4a 0x101c274420f8426)) (q (w 0x21ee12482628427 0x1f9a43ec5410c59 0x1e5243fc5e70bd6 0x1aea440c5e30bc2) (w 0x7441bf868d0d9a 0x22162f585fe9107 0x21d2443c25504d5 0x521dcc3b9077e))) (q (q (w 0xb0c31443bf869a 0x198c34748758bca 0x171c223468f83a2 0x222e17581649113) (w 0x18a2446c5bb09f5 0x78a447c2cf0bca 0xe8c1bd48918c26 0x7cc0f143a386f2)) (q (w 0x1dd43dc80149127 0x22562ac862a8f73 0xefa44bc5e70bf9 0x150431543bf8622) (w 0x226e209842a9133 0x10aa44ec60b0c7d 0x1a340e8489f8b7a 0x22862f385fe8d1b))))) (q (q (q (q (w 0x49e210812708d1 0x52210c4bf1115 0x97a39bc7310e6e 0x86417c488b8492) (w 0x180c36f48a3843e 0x191a452c57906fe 0x1b9c32c48a78c1e 0x22ae00086891153)) (q (w 0xaee15d82cd03c5 0xdfc00088a90d6d 0x22b637386b69153 0x11a2457c5b309f1) (w 0x92413d48b1824a 0xaf416881e29167 0xb460cb84fa857b 0x13da330c6630cc1))) (q (q (w 0x37c44346638b72 0x22d60cb81be910f 0x177a45bc5b90855 0xb2417f48b98c22) (w 0x17f245dc21f0432 0x13fa45ec5e30506 0x8640da48bf832e 0x192410f81b49183)) (q (w 0x23160c381b49187 0x183c46148c780ae 0x10c620984309187 0x23262d781f90b4d) (w 0x192421e85c30bf5 0x23242b248cb8c9e 0x185c0f145a78b4e 0xc04162885c9193)))) (q (q (q (w 0xfac26d48cd8606 0x23460688712919f 0x196632d86590001 0x196e3ea831b1009) (w 0x1f62469c5430fb1 0x86417f48d5832e 0xe942b248d7843e 0x58246cc5a90b5e)) (q (w 0x150c3e748db8246 0x1a408b48dd8f8e 0x2386037836291bf 0x238e3c1831b0f11) (w 0x502472c3e506c9 0x35c43d48e78246 0x22ae45581d091d3 0x9ea344c68903a1))) (q (q (w 0x16cc27b48eb8b76 0x1ade35b837e91db 0x78a477c2b303c5 0xd7a15cc2cb0572) (w 0x175c13748f18636 0x23d618d88e091e7 0x98a47bc32d100a 0x34438c48f9913e)) (q (w 0x23f606b826291f7 0x234247fc0f11089 0x2f412c48d181ae 0x96603c8142817b) (w 0x2396196806f11c9 0x5b4480c1650e71 0x240c47f89009207 0x1e0c0da8221043e)))))) (q (q (q (q (q (w 0x17f421e843f0506 0x178402b81870bf6 0x240e07882809203 0x14342f488e51201) (w 0x17a42fe49018696 0x1d1a483c5e1120b 0x242e47f890982ca 0x1e44485816d1211)) (q (w 0x2f423449098506 0x61c0da81db0506 0x18442ef861100ae 0x24242d485590726) (w 0x17a4188843d087e 0x7742f083510a22 0x6d410c821f0442 0x24044838057030e))) (q (q (w 0x18fa05ec50d0a1e 0x11ac45442218b6e 0x17a405e85fa887f 0x17ea05ec5e10a1a) (w 0x17a42f080bd0876 0x194c00040bd8a1a 0x86446c450f8caa 0x15c0c381b503a6)) (q (w 0x209440e85110a1a 0x195616f89028ca7 0x194c1a588e50fa5 0x23960cb88028ca7) (w 0x2f432949019102 0xb0439540bd88f2 0x241e07c84348ca7 0x2f43f28413065a)))) (q (q (q (w 0x239647288e89213 0x1bea464c53f1191 0x11e4484490b80d2 0x243607a81169213) (w 0x2302487c60f0c91 0x104c48348c1830e 0x244446187e69223 0x11ec38948c3830e)) (q (w 0x245624984309227 0x245423d88bb0e35 0x24244618187036a 0x15c2f4832d017a) (w 0x92413f40bd8a22 0x242606981189187 0x29a48ac1970381 0x1bc48a491780f6))) (q (q (w 0x246e17686509233 0x24762a582a70c45 0x180e1bf86030d95 0x185c48d44ad895a) (w 0x23be15f88ee9237 0xd5c22984310fad 0x170c24583c90bf6 0x87c46586490c9e)) (q (w 0xc441968187036a 0x144428685e900ae 0x24443f343c9817a 0x1f52286c32d0696) (w 0xf261e4850d11ee 0x1112286c4b909c1 0x16ec27c45118996 0xe942d448cb84c6))))) (q (q (q (q (w 0xd2422a48f78b5e 0x1bc0e1491f86a2 0x10d42dc85049243 0xbf411c88ee9247) (w 0x8f441c49258602 0x2212493c2fd0606 0x7cc1344885889e 0x24a60fc86270bae)) (q (w 0x17f2495c5690c75 0x50a2fec5e90a3e 0x178c442492d80f6 0x10742578440925f) (w 0x24ce25b864a9263 0x24d603780690df1 0x24de161881d11dd 0x24e615a82c503c5))) (q (q (w 0x141a49dc4bf0c95 0x684134493d89da 0x220a49fc1d504a6 0x14222b9c5730aea) (w 0x6ac28549418b72 0x250e25288348a17 0x13a24a2c23b0601 0x149440a494787f6)) (q (w 0x181c31d49498f9a 0x1e3c42a87329297 0x8fc42e48558f02 0x10aa4a6c2fd0606) (w 0x14224a7c41311c6 0x12d427349518356 0x12bc271495387ee 0x255e2a1862292ab)))) (q (q (q (w 0xd9a4acc3d309d1 0xc024adc06d07d2 0xafc477885d0432 0xc0c11e885c92bb) (w 0x23c114495f85fa 0x23bc4ae885d0472 0x9aa4aec95f057e 0x258e31489618bae)) (q (w 0x6342eb887d09fd 0xa6a4b2c27104d6 0x48c09f49678246 0x87c02981b492d3) (w 0x87e19a8434836b 0x1ca2449c21b1125 0x12c28c496b890a 0x9c4129889292db))) (q (q (w 0x592138c30304d6 0x15a44a5496f812a 0x14742e9864892e3 0x176c13449738bda) (w 0x17c428e45db8b8a 0x25de1d284e892eb 0xd9a330c6610001 0xb4c17e497980da)) (q (w 0x8d4386497b853a 0x224054497d904e 0x26062e5862892ff 0x50a4c1c5e30bfe) (w 0x13743234985805e 0x261e276850889bb 0x26262a086050c59 0x20924c5c8c90c91))))))) (q (q (q (q (q (q (w 0x28a4c6c70b046a 0x1be24c7c049009e 0xc024c8c7cf046a 0x874464499390ba) (w 0x265e24584e2932b 0x266616382b703c5 0x23224cdc6070c79 0x2676327864b0b0a)) (q (w 0xc941bf88ad0d55 0xafc11f83028d57 0x78c176864a915b 0x14e4313499f9192) (w 0xbf413582710bae 0x172c32742718586 0xc6c401464d8c9a 0x1294419464f8fa6))) (q (q (w 0xbc0fd81a0894b 0x2661e7809883f7 0x7ea0dac1870369 0x14ec2c541fb830a) (w 0xd6618883588b17 0xcaa1abc31106ad 0xc3c194432b861e 0xca62268448861f)) (q (w 0x158a224c53b0b19 0x14e42b045638a72 0x159629c85648ac3 0x24020d0c1850341) (w 0x614449458d8bc2 0x155e29885569127 0x154a2aac5310aa9 0xc1c19245538a62)))) (q (q (q (w 0xcfe184833e864b 0xd121a1c3090685 0xc241a043458612 0x15ee299857a8683) (w 0x15e22bbc5330aed 0x14d427745798a66 0x6760be819c89df 0x24fa480c2cd1251)) (q (w 0x128c1dc492983be 0x15ce29985728773 0x211a49fc5e512c9 0x197c000484782fa) (w 0x195e32b80008cbf 0x742000c65d0001 0x1a1c0e8465d8d0a 0x74634581d08d0b))) (q (q (w 0xdfa343c6b306fd 0x1ae41bf468b8d6a 0x1ad635d837e8d67 0x13ba1bfc6bd06fd) (w 0x1b4c27746b98d9e 0x13be36884ee8d77 0x1a1a32ec6e90cb9 0x1bac36b46878dd2)) (q (w 0x195e37586568d7b 0x1a2a342c6eb0d09 0x1b9c357468b8dd6 0x1ae637386b88d5f) (w 0x2340c6e30d01 0x1b8c0e840018dc6 0x1ace37186b283a3 0x1b1a33dc6cd0cf5))))) (q (q (q (q (w 0x1b3432f46c78d9a 0x1ad636686b48cbf 0x19ca341c6a70d05 0x1a9c34f46738d4e) (w 0x19a635386688d3f 0x1a5233ec6a70cf9 0x1ec400a46958d4e 0xe261c480148d4f)) (q (w 0x52189c3130029 0xc1400a46cd8f5e 0xc461888014860b 0x5218ac3150029) (w 0xe3c00a43838706 0x1b3e3d38014871f 0x52368c79b0029 0x1f0400a46d38f7a))) (q (q (w 0x1b8e3da80148daf 0x52373c79f0029 0x1e8c00a46e98f56 0x1e063c080148dd7) (w 0x5237bc6f70029 0x4c1c940158e2e 0x1c5e3aa83928027 0xe4a004c0090725)) (q (w 0x1dbc38b400f801e 0x1a9e3b786a68727 0xc12366c76d0d99 0x62c18a43058ea6) (w 0x1aee0c186ba862b 0x1ae2277c18309dd 0x1d9436746b98306 0x1b463ac86d08d9f)))) (q (q (q (w 0x1b5a369c7790da5 0x1dcc37146d78efa 0x1b9e3ae86e68dc7 0x1baa374c7690dd1) (w 0x1d443c046eb8ec2 0x1bde37886f68e2f 0x240200ac7110029 0x65c46547558bca)) (q (w 0x65c446825e8f03 0x93412588aa8f37 0x3c00987b88f3f 0x18a23d1c8190012) (w 0x9823d3c56303fe 0xcdc32c47ab8492 0x1ebe21984370836 0x1ec63c885690f15))) (q (q (w 0x167a3d3c7a70c49 0x7d44ca47b587d2 0xc0417e864b0c9a 0x7d62f784cb05d6) (w 0x16dc3dec19704bd 0x91c13e47c192ae 0x232e1e980aa911b 0x94c480c03104d1)) (q (w 0x86c0f189299252 0x9c418182fd0eaa 0x25960fd81428437 0x265620b84151151) (w 0x1bc4d0c3e506cd 0x269632787d31347 0x167a4d3c48b0895 0x227c13049a99132)))))) (q (q (q (q (q (w 0x18a40fc8890913f 0x183c32548918c56 0x26b62b3859a9357 0x86e16185e50435) (w 0x9ac01881fd0341 0x18ac31485d704d2 0x94c494826a8063 0x8f411c81e29253)) (q (w 0x71402d80aa935f 0x19624d8c18d03f6 0xd2c22549b381d6 0x15a40d58506936b) (w 0xd2c29649b789da 0x64c34649b98a3a 0xb7413c82d7037e 0x2276247889c9377))) (q (q (w 0x26f61ec83e306fd 0x167c24b854506fd 0x26ec44e89bd09b6 0x18407586610cbe) (w 0x26fe08c811300ca 0x167427886350b7d 0x197c05884d90b3e 0x91c13e82d70d1a)) (q (w 0x6640d481a504de 0x7140e1818d0326 0x2c606181110216 0x13c60e182790229) (w 0x118c31ac2510169 0x43c1bf865f08be 0x1a3c346806500c2 0x18b2231c2d709e2)))) (q (q (q (w 0x1f413785630bae 0x17940a181fb00f6 0x27062a2859883f7 0xa024e1c0c303f5) (w 0x271e08a89c58376 0x167a4e4c1ab1279 0x94c4b3487d90fa 0xbfc4d786131397)) (q (w 0x45c13c81c2939b 0x274607588a8939f 0x214e16f80f110a5 0x14524e9c6050c51) (w 0x6dc27c84eb1372 0x93c45549b98346 0x70413d819913ab 0x159c2c989b893af))) (q (q (w 0x18e426d49b98b1e 0x15bc23149d98b3a 0x167c2ce85470a8a 0x2c616e80b109b2) (w 0xd540f181b300b1 0x79402d8089020e 0x37c34784f10d9e 0xdfc30980c301c2)) (q (w 0x11dc235862d03f6 0x15042b4856f0ff2 0x1bfc26c859f0b3a 0x1d943fe871f0e7e) (w 0x5cc2f2858f0162 0xb5c16e817702da 0x14c4299859a80b3 0x5fc0be81be8367))))) (q (q (q (q (w 0x1c544e1842a88c7 0x16418583070dea 0x5cc2c781b308c6 0x31c455405982ee) (w 0x13c40c981990352 0x22c2278c1c50386 0x270e30884c3083a 0x95420f81050181)) (q (w 0x1c22060c0df0242 0x276e3ba8819135e 0x3540638061087d 0xb5c16e89bf09e2) (w 0xf8c1ec81b308c6 0x7ec38a44f193b2 0x1bd421580c301a2 0x26ea4dfc30b060e))) (q (q (w 0x19403080eb0cbe 0x273a4ddc9cf0226 0x11ec39649d980d2 0x42c446826e93bb) (w 0x1514454488d8186 0x1b6c2ab49df8332 0x277c23b85578d6a 0x6a4446811501d6)) (q (w 0x7140e1818d03de 0x1b6e23185e50c36 0x9f42db84d50c7d 0x16742b786db021e) (w 0x22740d984d90b3e 0x1b6e0bb858f137e 0x35406380f50cc1 0x44a446c119022e)))) (q (q (q (w 0x19824efc0eb018e 0x277c446806500c2 0x11dc24b837e911b 0x278644689bd09b6) (w 0x150406188f30c59 0x13ec27b842b031a 0xc2c183830d0f4a 0x118c44e81b313c2)) (q (w 0x94413e48f38bca 0x27824f2c0eb13c7 0x30c21549e788d6 0x27ae23589bc93d3) (w 0x1e74058c0b109e1 0x1b6c47944f18fb2 0x279a278c4f10db7 0x163c02c89d9137e))) (q (q (w 0x13c40d984630db6 0x1660d984630bca 0x13c62f784cb1355 0x26aa36dc8050e7e) (w 0x22344f548f38bde 0x13dc2a0887693b3 0xc1c18687a50f7e 0x279e4ec89a88f7f)) (q (w 0x1efc4f384d91351 0x3a408949a98bca 0x26a24f6c0c713cf 0x16623181b300b2) (w 0x13d42b789950855 0x13642cf859d0a8a 0x70c00d80610222 0x184c31449a9837e)))))))) (q (q (q (q (q (q (q (w 0x132c17588f293df 0x7ce0f981a093e3 0x18fa4f9c0f1022d 0x13b44a849f58916) (w 0x20fe1a3883e93ef 0x18ea02cc2c300b1 0xdfc2b785991312 0x1a3c23b846b09aa)) (q (w 0x2aa4c4c4d905ae 0xdb438086e900f2 0xda61a5834d06d2 0x220a1b6c5b704f5) (w 0x18fc2b7860d08ee 0x13544fcc89d0c82 0x8bc2f2898913f7 0x163c11a89bf0466))) (q (q (w 0x27f608781c09313 0x5fc0c0817d04fe 0x166426b863a93ff 0x135e29885370a66) (w 0x2806037831b06cd 0x280e26b89ff1311 0x9f406a81a913a9 0x271e4f289c70502)) (q (w 0x2084004800f0dad 0x1e403980aa93ab 0x8ac4be86d7140b 0xfd41ff89d4940f) (w 0x1c44bf4a0992fa 0x25f45048a0712ff 0x8ac17f4a078456 0x1c4044886a9413)))) (q (q (q (w 0x3041758a069417 0x15042cc4a0d9386 0x1d042f789b910ee 0x275c0d58a0d0e9a) (w 0x27944e380f5021e 0x8bc2f28a0905a6 0x163c11a89bf0466 0x275e17582fe9373)) (q (w 0x5b40b9872d0e1e 0x1ce417589cc9413 0x1f544c887590f9a 0x163c26c8a011372) (w 0x8ac50489ff02da 0x207c4eb87429323 0x1cfc17586da9373 0x280c4dc8991100a))) (q (q (w 0x141236dc16d0456 0x2aa4c8c4ed0ad2 0x1e4039800907ea 0x282603d80a29407) (w 0x1cec4c489d70fcd 0x8ac36d875b0fba 0x1b6e161816d00b2 0xa216cc2d90c7d)) (q (w 0x66403280d50646 0x18407781168053 0x18dc21185be9313 0x60c3b1827b09f6) (w 0x18de0bf818102fa 0x283629885330b31 0x11ac26d863713c2 0x60c27c87628c6f))))) (q (q (q (q (w 0x109c2df4a0f82fa 0x6f408b811904ea 0x1fec31e84f909ee 0x283c4f085370a6a) (w 0x11ac31b85950b2e 0x1d344e18a0684eb 0x37c3ea837f0932 0x1dec0fd8a01111a)) (q (w 0x1cb44be881f100a 0x11dc23d846b10c2 0x27620fdc5e509b6 0x109e11581451372) (w 0x13e407881bd022d 0x276429a87fb0e86 0x7ec2cb8a0f084e 0x163c11a89bf04ea))) (q (q (w 0x15041dd859883f7 0x11dc235862d06fe 0x7ec02c442789b6 0x27ac21341fb8db6) (w 0x223413a87e70c1e 0x1f743ce875b0bca 0xb0c36d805903f6 0x7ee07a89b280b3)) (q (w 0x45a213c06f022d 0x3c413e4637938a 0x8cc11789fa8db7 0x26ce2a184f692fb) (w 0xc1c18689b98f76 0x11e4401497d92fa 0x27fc26b897d137f 0x135e11582ff05a6)))) (q (q (q (w 0xc1c18689b90f49 0x25f426b827492fb 0x14dc311881a89af 0x181c4ab49b98a62) (w 0x276623c872a938b 0x135c160827502e6 0x1a5c156427592fa 0x278623c877689af)) (q (w 0x1e405181590279 0x41c369807301c2 0xffc50240a38182 0x24409286d30012) (w 0x28c0b281610112 0x1d2c26582eb0182 0x26944c6872b105a 0x5cc115858f103a))) (q (q (w 0x1b4a0acc47902da 0x67c10149eb8112 0x48c36981e300f2 0x5940b08089011e) (w 0xbac06080a30a82 0x12641dd874b0b32 0x1cac4de84db0916 0x11dc23d846b06fe)) (q (w 0x20744d2898d105a 0x25f42c787791036 0x56444684790456 0x27620acc9e112fa) (w 0x564160820388f6 0x27e20acc05904ea 0x147426a85c50162 0x167c2ce85470ace)))))) (q (q (q (q (q (w 0x203c2f8834b09b2 0x26a44db81a3034a 0xda2058c1b308c6 0x1114225832d13ee) (w 0x19444d785d50146 0x13642ce85671236 0x20b42f784cb05d6 0x1d2c16080c10162)) (q (w 0x20744d2870b0e56 0x5cc4be87791006 0x1a92051c17702da 0x2c614482e103a2) (w 0x136a051c4790145 0x26f41bf859d0776 0x11dc446846b0366 0x164051846312fa))) (q (q (w 0xb4c17f40a382b2 0x9d62f7865082b3 0x16405184790fc9 0x28144bf87b880b3) (w 0xda617289ca8147 0x246e08281070f71 0x1a124c6c4791051 0x8dc4e3869305ae)) (q (w 0x18f24d4c1eb0a62 0x19024e3c2070416 0x263a4e5c2070416 0x224083886b00f6) (w 0x273436b885d00e2 0x2084386840b140a 0x30416788270efa 0x28144bf86d2931f)))) (q (q (q (w 0x263a4ecc0c10816 0xdfa4c7c2cf13ae 0x18f24f0c813111a 0x3bc45449fb8a66) (w 0x156c41c88f2940f 0xf40e04a1190ee 0x1c2a509c061022e 0x5dc395874b13b2)) (q (w 0x1a4a4ecc17302da 0x1af611b85550d7a 0x155250ac1eb0732 0x70250bc6870daa) (w 0x14c450b4a1980ca 0x156c42e82fe942f 0x28761a9800e9437 0x271a50fc1eb142d))) (q (q (w 0xdb6103820506da 0x16cc27685790c75 0x8dc32e86909443 0x288e01284fe8d23) (w 0x9ea512c6870d7d 0x6dc13d4a2785ae 0x28a627b84ff0b76 0x289a515c1eb0aa9)) (q (w 0x6ec13f4a27849e 0x462517c117145b 0xc1c4704a31804a 0x14d427c4a338612) (w 0x28de2dd8508946b 0xa02503ca070959 0x9ea51cc207040a 0x5f40e04a3b840e))))) (q (q (q (q (w 0xfc2844a3d82fe 0x82c102893c947f 0x195c07a8a2e9483 0x8dc3488693049e) (w 0x1f544c7872c9487 0x15f4407498f905a 0x19406a8118948b 0x292627684f8948f)) (q (w 0x2842454c0c71151 0x1dec3b885e50586 0x5ee0bd876b0eee 0x1dae1da83bb0a09) (w 0x19823b8c0651461 0x66408c8117015e 0xb0c3294a11837a 0x28c601e8a3e8ca7))) (q (q (w 0x6f42dd8a1509f1 0x28fe08b8a2f1472 0x1d32525ca2b09f1 0x132c3a5498f931e) (w 0xe661cc8a2a949b 0x283a526ca4d1059 0x9ea0e6c1cd142a 0x15f42d74a4f85a6)) (q (w 0x294e27684f694a3 0x288a52ac06f0381 0x284450c4a238332 0x286636a86dd0a1e) (w 0x1efa52bc3d50d6d 0x1efe3dd85e50586 0x29661cd839f09fd 0x195a35ec1eb0d79)))) (q (q (q (w 0x297607a8a5b81d6 0x66411b81170d26 0x297e0be81e7037a 0x14d43b889d1145d) (w 0x283c27c84ff0b76 0x27465098a59143e 0xe8403bc13b00ed 0x19ac33280870142)) (q (w 0x3d407586570a1e 0x66452f81170232 0x27440be81e7037a 0x134c22e849b092e) (w 0x26a427b408789aa 0x45413f85bb0852 0x1a4c52e81b7037a 0x4ee0f38199046e))) (q (q (w 0x9fc0dd84290229 0x43c13c81c08743 0x16ec2d9863f0742 0x296435e84f909fe) (w 0xdb40bb89ff0276 0x1b841d985788277 0x16cc3b886590c76 0x13e427f8a1301d6)) (q (w 0x73452f8a3f1492 0x13da0e6c36d142a 0x1b941cc8a210852 0xe660db8a111432) (w 0x7044e882791139 0x28f407a80eb0732 0x1a41ed81170232 0x4ea0e6c4db039a))))))) (q (q (q (q (q (q (w 0x13da09dc4d500b2 0xc1c186837d0d7a 0x5dc26a89cb0276 0x156c42e413b80b2) (w 0xe6650d862a86fb 0x18a2043c36d010d 0xb0c1edc26f0bae 0x272c0e646658bca)) (q (w 0x21e09d8059010e 0x1eec27b82c31131 0x21c09dc307061a 0x7361cf8a1e810f) (w 0xef433480770141 0x28ac50f86bd0dba 0x207a334c45d073e 0x1da335c81b10ca))) (q (q (w 0x290c32c80a10cce 0x45c08c80af01ea 0x6f40cc81e70cd6 0x134c3358a07077a) (w 0x464057819908ba 0x11dc26a81bd022e 0x10a42dd84f680ef 0x3d450c8a2b04f6)) (q (w 0x45c08c80af036e 0x11dc03b8207037a 0x288c503407789aa 0x199e057845d039a) (w 0x19a435e801f0141 0xef421484ff03d6 0x296408b81190cce 0x22a44f38660803f)))) (q (q (q (w 0x28622e84ad06fe 0xef611b8a5b0d25 0x196435182e104f5 0x28bc1de81c901d6) (w 0x13e42dd80a10932 0x19403481bb0d7a 0x284c269866b003e 0x7e03b8a5909aa)) (q (w 0x27942dd8a191495 0x7c103820504f6 0x135403b8a1314b2 0x7e245817b0f7e) (w 0x8dc349846b0d15 0x1de0f381770cd6 0x28e44f280f5087d 0x6643358077040e))) (q (q (w 0x1a4c52e827e80ef 0x2863488237049e 0x1dc1e08a010685 0x1ac452082090416) (w 0x3d410389e50cc2 0x79c0db80a11472 0x66426c866b02ee 0xe6c1cf8a2880ef)) (q (w 0x664050820700ee 0x5dc33581e7036e 0x10fc010802880ef 0x19ac1d080eb01ea) (w 0x13e42dd84ff14b2 0x452010c46b039a 0xf02014c27f0376 0x1ac404285770686))))) (q (q (q (q (w 0x1964330866d0dc2 0x16ec01480eb01ea 0x13e452483230852 0xa652c86bd09fe) (w 0xa410289fd1471 0x136403b8a010042 0x21c00f816d02ee 0xe7c27b401f80b2)) (q (w 0x11ac23b837e8043 0x3ac07a86610053 0x17941ed4077822e 0x2862be864c810b) (w 0x2094416880f149a 0x19342b389c882f7 0x1d2c52682eb02f6 0x3c40618665105a))) (q (q (w 0x6340de81170232 0x16ec21484fa82f7 0x13fa0deca2f0226 0x196436c8a2b0852) (w 0x6f40758a591426 0x290a0e6ca470232 0x9ec10382e10392 0x1a9451584f90b76)) (q (w 0x1a40dd80011432 0x3ac07881cd00ca 0x5ec5098a59037a 0x164043866b003e) (w 0x1ddc432877a803f 0x5ec3df801e82f7 0xd2c289401f810e 0x5ee2be8521010f)))) (q (q (q (w 0x18ea0ddc06f06c9 0x6f624b84db0766 0x188a0e4c5311469 0x188a0e6c55103d2) (w 0x22bc0e6420991da 0x11e400f41cd8aa2 0xd0e030890c803f 0x223c40286050379)) (q (w 0xb3c446837f10c2 0x11dc23d846b0e3e 0x17943d287630ff6 0xdf44e643a19006) (w 0x1bfc167837d8c56 0x5b40bb871f0e7e 0x11e440183a102e6 0xe863ff87fd0eca))) (q (q (w 0x70200fc059003e 0x3c36743bd8046 0x7121edc0090026 0x24da21fc19900ca) (w 0x146a256c2c30ef2 0x20ca2bbc5ef0afa 0x274c0de46678916 0x1f2c3ea86698d6e)) (q (w 0x1b4a336c7d310c2 0x94c12a81e30116 0x1d2a045c81d0ef2 0x44c36980f10112) (w 0x22c13780c301be 0x26c405480ab00f6 0x1c2c2058243140a 0x16c32988250e56)))))) (q (q (q (q (q (w 0x2594332408b80d2 0xb4c4fd86b68d47 0x194c4c782ff037a 0x8ec37881e28d4b) (w 0x184c35286bd8486 0x223c29c855b0c0a 0x1902352c6530c56 0x26ec24b84db0766)) (q (w 0x1a94409882713c2 0x1a8c061811301e2 0x19b4045886100d2 0x291c4ef83430cb2) (w 0x1a96329806f08c6 0x1a9439186690e59 0x194c336808b10c2 0x291c4ef83430cb2))) (q (q (w 0x27aa045c06f08c6 0xa3408f46698182 0x3c424c815302aa 0x2a404186690e96) (w 0x1adc2058243140a 0x206c39587d30e16 0x1a404585e5104a 0x19c432c805b00de)) (q (w 0x291c23189df0002 0xa44344408b8686 0x155427b85b30a6a 0x69413b811d0562) (w 0x70c07884290326 0x273c08b8119038a 0x19c434d86d90116 0x118c09d80010cb2)))) (q (q (q (w 0x11ac1a18a4713be 0x96c23c847708f6 0xe62000c01f00b2 0x1f3437c87390486) (w 0x22e3e987cf0eb2 0x2094385824313b1 0xb4c31f411f82ee 0x54e329898f05fe)) (q (w 0x156c30286130d7a 0x194c315888f0a72 0x94416e88aa82ab 0x9fc1408193049e) (w 0x22443581a3037e 0x209c3718747020e 0x43c0aa88130e0e 0x10fc231805b00c2))) (q (q (w 0x1a8c06f80e10116 0x282c3a343998ca6 0x39c0aa87070dc6 0xe640e181150346) (w 0x1a8c06180e101be 0x4ee329808b0276 0x90c314860502a5 0x218409d87270dda)) (q (w 0x5cc329808b023e 0x47c2f2816d02ee 0x11e450086530116 0x5b40bb84d909aa) (w 0x7c02c800102e6 0x7e0c684fe8003 0x13da045c28904f9 0x18f208fc5310a6a))))) (q (q (q (q (w 0x3c413f413b8c1a 0xb342ad887682a7 0x4c18841558bca 0x267411f82fe8733) (w 0x1b942bc466985d6 0x19c635786b68cdb 0x602c80010741 0x1f9438d82cf10c5)) (q (w 0x1b9a1d0c47908f6 0x1f7c0098009001e 0x46451180768d4b 0xfcc04980a880ef) (w 0x1bc03487c30df6 0x6f411d807700b6 0x184c30886a503c6 0x15042ac855b0c0a))) (q (q (w 0x1d743ef862b0c52 0x1f643ee879d0eb6 0x1f843f282c30bca 0x16423c83a10fce) (w 0xdf43f240778002 0x1cec37d82c108f2 0x5cc0b681770e36 0x1f843ef875d00ee)) (q (w 0x144a000c0590002 0xd2c2be844b0bb2 0x174c32840598a42 0x15dc02c8513036a) (w 0x1de1a585f10afa 0x262a049c8391339 0xdf611f823b1072 0xbfa1d0c31b06c5)))) (q (q (q (w 0x6ac0e045778476 0x1de29080768d7b 0x142236ec24305fd 0x6ac27689c9076e) (w 0x14842be88f68de3 0x1dc62be837d0ec7 0x1dde1f983fd0f45 0x78c15d855b0c4d)) (q (w 0x27b452386588ef7 0x174c28a47bf9312 0x218e28f857d0c8e 0x2f432385d30a25) (w 0x218e28f88630afa 0x1ada435c2ef1339 0x275243bc497091e 0x166a446c8210026))) (q (q (w 0x894477457b8af6 0x22764af895d124a 0x22be11f823b03c5 0x23b629f86471041) (w 0x23de0c4818504d1 0x23b249bc8af0605 0x11e440e48ed8a76 0x14e44b2c62712bb)) (q (w 0x24a447b89370a7e 0x11ec23c8652926f 0x178c14189371313 0x11e440749378002) (w 0x5560aa88389317 0x20924c7c6ad0689 0xcb422549a5934a 0x26924d8c0e71353))))))))) (q (q (q (q (q (q (q (q (w 0x178c4c4803108f2 0x24de49b80010506 0x136a4c4c4791049 0xb0c01849a587ca) (w 0x272e12183029377 0x273638882c111ed 0xd361a3834d0731 0x2054009800f0dc5)) (q (w 0xd1c26484408733 0xe8c1958378939f 0x62445c839286f3 0x231245cc3150622) (w 0x274628c85130446 0xb61bd802d06e5 0x20b24e9c32b06e5 0x240413549d588f2))) (q (q (w 0x2766112858a9203 0xa024efc8f3114e 0xdd24f0c44301ce 0xc9e039832707fe) (w 0xdd24f3c41f0625 0xa0c2ff49eb8656 0x11442f585e313f7 0x169a49bc001126e)) (q (w 0x3c439d45a78b06 0x27fe1e3844893fb 0x1f92503c6b10689 0x24dc14184791376) (w 0x136a000c0010bc6 0x10419f476b8ed6 0xecc1d785049377 0x126426d476b8ed6)))) (q (q (q (w 0x5ee2f7817a9417 0x18c428983c90a29 0xf9c26d43c98bce 0xfc42734a0f82ee) (w 0x284e2a1859a9423 0xdf2138c5e504e1 0x25b250ac5ed0afa 0x15a4320496d8092)) (q (w 0x22b441c82fc9433 0x143c35483249437 0x1aa6306863e864b 0xbf2417c941105d) (w 0x10444d3494185d6 0x144c05e8514934f 0xad44d788cc817b 0x28862b7863a943f))) (q (q (w 0x1ebc07680f70cc1 0xf023d7c6b706fe 0xee62b7832f0772 0x26ca511c9af0605) (w 0x287c4af4a2989da 0x193410e893892bf 0x287e46682eb05fa 0xbe2515c31b09f5)) (q (w 0x101c2d84a2f935e 0x28f6331842a946b 0x28fe226840709cd 0x29060bf818104f5) (w 0x10341b0806b0de9 0xd86183830907a6 0x290e1858309120d 0xc1c18580d70855))))) (q (q (q (q (w 0x150427e87a49497 0xc1c042862b031a 0x5ac4f944fd861a 0x1bd439a806913e7) (w 0x1d4c45782430246 0x148451a46f58f5a 0x238427b87990a82 0xa040d587a90f4a)) (q (w 0x28d618683070612 0x28fc27283610f31 0x28d407887350972 0x4fc37a82ff05a6) (w 0x13f43dd84790f42 0x30c06887150582 0x1ecc521879d0856 0x292c3bf83070616))) (q (q (w 0x13f60b6811686c3 0x5cc37ac0cf0225 0x28d6521879c8e6b 0x59252dc45309c5) (w 0x25f252ec64d044e 0x10ac0688715111e 0x119c183830b06c2 0x298622684de94bf)) (q (w 0x297c531ca4b0efd 0x150427b87a494bf 0x1452532c30d060e 0x10342724a678be2) (w 0x17b42be864694d3 0x284625a8a1094d7 0x1932043c5f1010d 0x29be2c18a6d8976)))) (q (q (q (w 0x18aa538c48b09c9 0x1c545328a738592 0x299623c847b0f76 0x2542437c5f110dd) (w 0x4c253ac30d0612 0x175c1298255111e 0xb0c2f28a5f04de 0xc3418384fa94bf)) (q (w 0x297e52f87a5031a 0x11341a584070059 0x1ea43cc85210f42 0x28cc3d9879d0002) (w 0xc144be890714ea 0x1e8253bc30b0612 0x1ea4437844d08f2 0x1e6451a87bb14ea))) (q (q (w 0x29dc05f80bb1466 0xc1c18589e914be 0xb601689d28177 0x240205dc0bb14c5) (w 0xfe427347a98506 0xc2c184843493a7 0x28ce2f086288613 0x17ea51ac2490db5)) (q (w 0x1ea252fc5230bd2 0xbac09947a98bc6 0xa6414b864a94eb 0x29de12485be8533) (w 0x29e62f4851f0bf5 0x192a53dc2df1469 0xa642ea841d14ea 0x110402a84448533)))))) (q (q (q (q (q (w 0xf1420e800e80ab 0xdec1d184470886 0x12402985eb08a2 0xe8e083844a8093) (w 0x17ec2e2896d06f1 0x17a40018523069e 0x19242e983c886f3 0x29d60358116888f)) (q (w 0x276632389d90c95 0xa0c4c1c2c31305 0x29fe0bb88ce94fb 0x1d4c42e896f03c5) (w 0xd4c225496f8f5a 0x184c233813086a7 0x112c1d28a1c9503 0x4cc25c810709ca))) (q (q (w 0x172c2ea861308ce 0x223c53144678016 0x1eb4164862b08ce 0x119425c812e88cf) (w 0xe942d18562825f 0xa5c272862b05fe 0x4c609881d5052a 0xa5e31485e514c5)) (q (w 0x41c095896f058e 0x4b414a829692df 0x4bc540813112de 0x1e8405d84670016) (w 0x2ee521879d14ca 0x1382096c9770c55 0x25f41b0412f87f6 0xb0409f40bb8176)))) (q (q (q (w 0xa5625f84e48263 0x3443bf81310e29 0xc2c2158a4b0186 0x193205dc0bb060e) (w 0x146a098c3c5078e 0x17fa14bc5f10696 0x14621b0c5eb08a2 0xd2c2f589d10092)) (q (w 0xfcc2d740498a46 0x1c5620e844488cf 0x191a4b7c3d309c9 0x4a414d4977896e) (w 0x25f6167826e8253 0x169a50ec0d71095 0x9fa2d3c38107ee 0xd544f34a4390ae))) (q (q (w 0x279e2f88443088a 0x10d2525c21d0891 0x17b42894a638826 0xe7c22e837e94cb) (w 0xb5c16e88829503 0x74434d82ae9507 0xd82542c2150512 0x37433043618bc6)) (q (w 0xfec0074a878196 0x215c13e4a8987e2 0xa4c0f1485781f2 0xa4e314862503fe) (w 0xe6640a80090731 0x162a3cfc79f04c1 0x10d2113c227079e 0x162e081827f0082))))) (q (q (q (q (w 0x2282545c413043d 0x5fc52a48a188a6 0x21cc2194a5582fa 0x2a36034811890e7) (w 0x2a3e0c0817f04fd 0xcb41a585090ecd 0x1cbc22684b90886 0x39c07c80f10eb6)) (q (w 0x60e0c1817f151e 0x60e0c18a550ead 0x9fa397c0f9106d 0x24dc3af475781f2) (w 0x5fc3ab875b0306 0x17b4487417f8302 0x19323abc57d0307 0x1754225475b8916))) (q (q (w 0x11123b3c6510ebf 0x104c2df49378baa 0x2a3e2f388bc94ab 0x2512548c0e70895) (w 0x286c45688ef1072 0x118e1158462928b 0xf22233c58308cd 0x114c2fd4a1b8afa)) (q (w 0x2a5614e88989527 0x2a5e1d482010ac5 0xbfa54cc62b0286 0xa7452082d308c6) (w 0x5fc3a7817d04be 0xa7417d417d8302 0x6061e284e882ff 0x138a231c51f1435)))) (q (q (q (w 0xb2444a474f896e 0x13be18684ee9437 0x1aea35cc30d0d71 0x17b4431430d861a) (w 0x2f62f480bc8d77 0x2842431c5e70c95 0x14c45404a41889a 0x1662f780589503)) (q (w 0x26022d3c38d0b4d 0x14c42ab49818b82 0x1dc62f687708aaf 0xc24efc5ef13bd) (w 0x173c14c40318bca 0x1dee2f2877a8533 0xee20e6c1e70399 0x173428d43b98946))) (q (q (w 0xe1c3b845178a2e 0x2fe05f82988a37 0x21ea14cc3d70771 0x13b416843b9832e) (w 0x1e6c54a88be85a3 0x2bc51888aa8b9b 0x98c12f82070512 0x924459827f037e)) (q (w 0x97a057c17d0356 0x92405781bf03d2 0x6413140af8356 0x1dc605d8249015e) (w 0x6ac0e089c90a66 0x66c13148ab89da 0xc960be83249463 0x223a54dc1ab04fd))))))) (q (q (q (q (q (q (w 0x1bc08a4a9d8c22 0x115a550c0f9153f 0x2a8e27184e5080e 0x2a96144828b04f5) (w 0x81c475c8eb0a0d 0x3e408a4aa78416 0xf6e3fe83da9553 0xb362ad82cd0c55)) (q (w 0x12aa555c2c91531 0x112a255c68b0d96 0x166a556c5ef083a 0x11c41bf4aaf8ad2) (w 0x3f4128827e9563 0x2ad60f3819c9567 0x194255bc0f91485 0x5d43874ab98b12))) (q (q (w 0x5bc37641758dde 0x1be20b7c17502d2 0xf941f587cd135e 0x454012836682eb) (w 0x10dc19787af00ce 0x138a3d7c17d01f2 0x12dc22541818302 0x10042724abb8bde)) (q (w 0x16d62da8a20957b 0x1e0249dc2eb1275 0x2afe2a18a2181ae 0x16642ce81eb0aad) (w 0x14c02b84428aaf 0x11c02584429583 0xe742a388828097 0xe760be84fb09f2)))) (q (q (q (w 0x2b0e2f8834b1261 0x40616f81010501 0x2b16079849f0865 0xd02563c8510c79) (w 0x2b2e3308ac98d62 0x45c089803b01aa 0x10aa566c17d13da 0x1a2c32b80d50642)) (q (w 0x279402083410d5a 0x241c566814f0502 0x3cc2098837093e 0x8bc0e8414f82fa) (w 0x70c12786790466 0xd0c030858b02f2 0x2b2c0be89070082 0x241c06a80c701a2))) (q (q (w 0x220a190c17d0826 0x12760be849d0946 0x136a24fc24b0c5d 0x17ac433462f872e) (w 0x15ce0be857290cf 0x143a4fcc17d13f1 0x5f432b450f82fa 0x26560be89948caf)) (q (w 0x1962330c17d0cc1 0x5f432f465982fa 0x1a360be868c8cbf 0x1a22347c17d0d1d) (w 0x5f432e468982fa 0x1a160be86848cbb 0x220a0e8c17d03a1 0x5f4348488382fa))))) (q (q (q (q (w 0x1efe0be87be8d23 0x2c2454c17d1151 0x5f40fd40b182fa 0x2a160be8a8483f7) (w 0x1e7a541c17d1505 0x5f4543479f82fa 0x2a1e1ea888282fb 0x1b82565c65f0d19)) (q (w 0x21c2566c5790cb2 0xf942ce4acf889e 0x179c2f4881095a3 0x2400786ea95a7) (w 0xdfa56ac7ef0026 0x16ec2834ad78cc2 0x98a56cc1ab04fe 0x7fc0a14adb832e))) (q (q (w 0x7e417f4add8402 0xec42cc41ff83fe 0x2b5a56fc56f0c76 0x12143924ae18632) (w 0x113c23c8ad495c7 0xc462851d06ae 0x77429d81d70342 0xe1c1c885e90a7a)) (q (w 0x226c3ef4ae5871a 0x2b9e0008ad49137 0xe341c3842d089e 0xc6c44d4ae98722) (w 0x2b9413380c315d2 0x148c40e83db0f9a 0x178c45e86270bfe 0xe441c683870a7e)))) (q (q (q (w 0x17a417a82f70a72 0x2b9607c827c9137 0xc6c3fe4ae98492 0x2bb606b842b15d7) (w 0x2bbe20984530f9a 0x14fc05e85f712c9 0x17de29e85390a76 0x1fbc2278aef0fbd)) (q (w 0x226c3c782f50bee 0x259618d88be8bef 0x2bc640a87cd0a86 0xf6c28f8523103a) (w 0x1e3c2fb860110e2 0xe341c385e91136 0x18aa2fbc2f70722 0x2afc40a489b8a72))) (q (q (w 0x71403687050486 0x1472036c1970456 0x18ac40e4af3918a 0x1c14121881495eb) (w 0x2be657487de95ef 0xb4c29e853b010e 0x205455f8af495f7 0xe1c57d852107b6)) (q (w 0xbd429c8391071a 0x2bee17a889a95eb 0x122c21e84310fbd 0x20ca218c32d11da) (w 0xd941e9843114e2 0x14f429d851d065a 0x1b43fe443185a6 0x2bec40e8af50f9a)))))) (q (q (q (q (q (w 0x199e333882080db 0x2a7a476c1970389 0x91c1358a9f8186 0x144a57ac0f904fa) (w 0x14f429d851500ae 0x2bfe48887de95fb 0x9a2580c32d06aa 0x3e40c686a51112)) (q (w 0x68c0da8281037e 0x14ec1158b010a3a 0x14f41c8838d070e 0xab4311488985a6) (w 0x64c24284f5055b 0x1a641ed881d0856 0x99c32c85e50186 0x9440c6801b04d2))) (q (q (w 0x70c2db85bd049e 0x8ac0d1827b037e 0x1eb41c8838d070e 0xd5422b44f58f1e) (w 0x222427a851d06d6 0x14f429d803515fa 0xd7a27ac78f05a6 0xc6c23c87ef12de)) (q (w 0x177c2f283db103a 0x1f341ab843d0876 0xe341c3853f06d6 0xd5e196853d0722) (w 0x11e43f7895906bd 0xf6c18d85e5103a 0x1f341c683870722 0xd2c57f443b865a)))) (q (q (q (w 0x10ee196843b087b 0x9ac2ef80b90d4d 0x2e629e853f1202 0x77429d843b15e5) (w 0x10ee036878f0a7a 0x14ec28a83570a39 0x77421d88c50a7a 0xbdc17a84f50172)) (q (w 0x2e62fb806d0f1e 0xd021abc0df15c5 0x2bd422e86b70d5e 0x298c1db848110ae) (w 0x1eb429780f91336 0xd5c35380350a02 0x9ac3ef8821103a 0x17c42f686271202))) (q (q (w 0x14e429f80b90b82 0x1e3c17a82f705a6 0x1bc218406d80da 0x14741b587cd08b6) (w 0x14ec13d81a30a2a 0x91c2e882d30a7a 0xbd42e48627103a 0x1b42fb85390a7e)) (q (w 0xbac33384448173 0x1b6c13e874501ce 0x91c2e880b905a6 0x1724313881d0bba) (w 0x1b429c853f05ea 0x2e457287de8173 0x1b6169806d048e 0x2e62e085d11201))))) (q (q (q (q (w 0x14e429f85e50c4d 0xbd60d581c284d7 0xb4c1abc1ab1165 0x10ee2f086268863) (w 0x240a27ac5c70895 0x1a457b45df8356 0x6ac4cd81c30ad2 0xb4c11582eb1042)) (q (w 0x1d122fbc06d1012 0xb4c2fb86678bbe 0x2132036c06d1012 0x1b440e45f78c0e) (w 0x15a4509406d95f6 0x14e429f843a909b 0x222603482f48877 0x45a480c19711d1))) (q (q (w 0x35c08a490382d6 0x298e51283ec92df 0x1922571c54b1105 0x6ac55b4af58bce) (w 0x17bc24587df15f7 0x14ec03686490c9a 0x10fc0574b018a7e 0x8ac000878f032e)) (q (w 0x1ff427687ad0a5e 0xdec1968990815f 0x90c20488150a4e 0x1a403787050f9a) (w 0x20843fe850100b6 0x1bc3e6844d1602 0x2bc3f782f50be6 0xe341c886a50456)))) (q (q (q (w 0x6ac45a40af870e 0x8ac141878f06f7 0x8ac1bd4b038ffa 0x2b9a583c7fd160b) (w 0x1a942f18ae7910a 0x2c261c3838d0722 0x2c0c5848b070f1d 0x10ea057c0af1032)) (q (w 0x20660ee881d095a 0x2952581c0690385 0x1a243068a55849e 0x14242ba833d0cb2) (w 0x6640c98ab3127a 0x1eb429781ab037e 0x20843fe822b09da 0x1c92057c0af1602))) (q (q (w 0x9aa2bac261019e 0x2c060ee881d095a 0xde429188c10a29 0x20242f4853d0a76) (w 0x23b43c74b07815e 0x2c2e11582831613 0x2c2c2ff85e31611 0xe441ed85e90456)) (q (w 0x2024037838d070e 0x2c22585c7cd015e 0xa744ab48199032 0x17e440c82fd0c0e) (w 0x20541ed806f1616 0xe341c3822b0a3e 0x208405788090722 0x14fc29d806d15ea)))))))) (q (q (q (q (q (q (q (w 0x2bf446048198f9a 0x14f429d88190a2a 0x206605788090bd2 0x2f43f78453160d) (w 0x14f429d88190a46 0x192240cc0af1012 0x7744624af58bda 0x13c0298164960f)) (q (w 0x2c1e2458745160e 0x1bc1b1831b07b5 0xe441c683870f9a 0x2bfa585c32d1613) (w 0x14f41968b0b010e 0x2bfe05788090a76 0x3e45218101160d 0x144c0d185f10fbe))) (q (q (w 0x208429e8aff0a2e 0x1b4057880915ea 0x139257fc53f0a76 0x2064245845706de) (w 0xdbe397842d15fe 0x115c583c5210489 0x1f340d189209617 0x1a942f8844d0a3a)) (q (w 0x202429e822b06de 0xe341c8853b015e 0x43c7436f870e 0x122c45a8ab7161b) (w 0x14c027816507b6 0x68c32a88c50e8a 0xe341c381dd0456 0x2b22027c06d0722)))) (q (q (q (w 0x16d421f8ab78cc2 0x10440a83db0836 0xd6c2908a430866 0x116407c84931222) (w 0x13c28e85f10fbe 0x14f4115836f15aa 0x202457a88210f5a 0x14fc29d806d015e)) (q (w 0xe341c8881915fe 0xf9c57b436f870e 0x1f340f0876f02ea 0xcb41b58b0882eb) (w 0x2c221b7caff06de 0x2bc404832d087a 0x1d140d18654887b 0x14ec2f884b90a3a))) (q (q (w 0x1cbc3ef44598a7a 0x1024273848b08b2 0x20840ee81d7160e 0x1b4057880915ea) (w 0x20da0ebc53f0a76 0x139c07c8ac98916 0x2bdc2d2852c95ef 0x23120ebc1d71032)) (q (w 0x17c422c851d1582 0x77421e81d70d4a 0x202457a88210a7a 0x14fc29d806d015e) (w 0xe1c1c6839115fe 0x5d40dd41d786de 0x1474196834b0f9a 0x202429e853b0be2))))) (q (q (q (q (w 0x189440e436f815e 0x1f340ba87af08fa 0x10643d685390a5e 0x208424980f90866) (w 0x1b4057880915ea 0x195a0bac53f0a76 0xd041ed86ad087e 0x14742e0817506b6)) (q (w 0x106c1968041076e 0x10cc21b8a4310e6 0xdbc3ef80f90926 0x8ac0eb8ad5009e) (w 0x2bd441087ad0a7a 0x14ec03680af1012 0xe1c1c683910a7e 0x11c423c8a62809f))) (q (q (w 0xecc036c7ad0a5e 0xdac28e40af872e 0x75e57e88c482eb 0xdbe13f85bd120d) (w 0x14e429f85e10c49 0x11e420dc81d0723 0x75e0eb8514887b 0x9ea22cc0531189)) (q (w 0x10bc14042218442 0x7c427c45a5930e 0x17bc4bb47af83da 0xb4240cc53b0a7e) (w 0xcd441742d18636 0x17bc24587df0356 0x14ec29f86490c9a 0x21ce51b827a905f)))) (q (q (q (w 0x16960d585a515f5 0x23162e085d104d1 0x220a4bbc06f0389 0x17a40eb456d8ada) (w 0x33c0cb826483af 0x292251bc7250ffa 0x14ec0eb4ac1832e 0x2b020ebc53d03ba)) (q (w 0x20243fe8af78a86 0x75e141878f03ae 0x106a57ec6070c45 0x13c2d4881503ae) (w 0x248a0ebc5390a76 0x202441083350ad2 0x16a440a8905112e 0x1f3429c853b009e))) (q (q (w 0x180422787df08a6 0xc6c215441b83ae 0x1e3a491c0d7112f 0x104c20d85e315da) (w 0x113c3e687df01f2 0x180421e87ef08a6 0x10b422a41d783ae 0x121416087248837)) (q (w 0x13c1818aef0f1e 0x20742ff88850fbe 0x221621e87ef0722 0x75c291851f15e1) (w 0x178c3c78391103a 0xb444a44aed910a 0x2bb44048af703ae 0x207444285e30f1e)))))) (q (q (q (q (q (w 0xcd44a848858722 0x26dc27681d71292 0x17ac41088090fbe 0x1ff444285e70bd2) (w 0x2bb61448882910b 0x10ec40e84790fdd 0x17d4410864905e6 0x14ec29f81d7110a)) (q (w 0x10ec40c8af88877 0x192416982830f1e 0x75c44285f51042 0x245221dc53b0a7e) (w 0x2214141878f0356 0x147c40487fd00de 0x17d60eb88151292 0x279a4a4c9b70875))) (q (q (w 0x1a3425c865f002e 0x6a40d280e70fbe 0x22cc13e89e515d2 0xa9c17f82d305e2) (w 0x20743e0829d0542 0x202421e87ef0722 0x7840ee876f1292 0x17e402787ad0a5e)) (q (w 0x10ec2fa863103ae 0x2214141878f0492 0x1441ac41d78ffa 0x1ff450087cc80a3) (w 0x16b41e985a90a42 0x13c29c81dd8a76 0xa74164857483c3 0xd9419a87de8723)))) (q (q (q (w 0x1c14207806b1032 0x1f341e9838d070e 0x65c07c8b0c8877 0x1a40bb81c1022e) (w 0x10f620587fd0e0a 0x20bc16982eb0ccd 0x13c2d6843d0f9a 0x20240d585390a76)) (q (w 0x103421d457583c2 0x20242ba87ef080e 0x14e429d85ad03c2 0x77440a41e1809e) (w 0x10f20eec04f0a72 0x279432b443b8356 0x9c348869305ae 0xce40f38aa7046e))) (q (q (w 0x6ec0e181c106ce 0x103c04e81ab00de 0xe341c3843b0f9a 0x16b41e987ad0a5e) (w 0x14e429d804f1012 0x1fbc40a81e11042 0x7860fd8688813b 0x1ac1e98aeb06cd)) (q (w 0x101c3e6840d0e0a 0x13c29c853b0b5a 0x27640a81dd013a 0x1a9a0eec0eb0225) (w 0x211a19cc0ad0112 0x289c348438781d6 0x103e32e86d4871b 0x19821f7ca2507dd))))) (q (q (q (q (w 0x19403080a90672 0xce602787ad00b6 0x45221dc1971115 0x15d6076843d818e) (w 0x13ee0cc832309f5 0x6b60d6833d130d 0x1adc08980b30cb1 0x291c23580d711fa)) (q (w 0xd9a059c7ad0a5e 0x44a1efc3df0736 0x113428645f583f6 0xa741648a368ccf) (w 0x186c580878f1136 0x1a9e03481788d27 0x19f40c981c5106a 0x14bc238837f1106))) (q (q (w 0x2b7c41982890f5a 0x15c430389570272 0x150c2cf83970b36 0x1b5604e8693103a) (w 0x2be0378069015d 0x15d43b7c1a90cc1 0x1eb43e6844d0fbe 0x14b453384568aeb)) (q (w 0x70c0d1857506b6 0x1174270837f015e 0xf4c1cb86d50916 0x14ec21f859b0b3e) (w 0x163c3d6853d0a5e 0x2074303854315be 0x75c04e87ef0d26 0x19ec41a8178815f)))) (q (q (q (w 0x14bc41982890d1a 0x207430389570272 0x8cc11782350d26 0x1f7a29ec09d015e) (w 0x1f34252840914c2 0xdfc33e8a0102f2 0x1c143f787ad0a5e 0x2b7c2cc86390902)) (q (w 0x122c11a89570272 0x2074303854308ba 0x266a252c09d0d26 0xe5c2ca88830512) (w 0x8cc29e845d094a 0x1eb429780af045e 0x181c2a18adf12ae 0x2be04e8693103a))) (q (q (w 0x129649e81b71491 0x202429ec569155e 0x1a4c40e8543015e 0x11c454140af813a) (w 0x15bc2bac7ad0a5e 0x1a403646d5813a 0x220c0f681c500de 0xe5c3d6852f08e2)) (q (w 0x2be05787fc80db 0x188c238848115d9 0x20cc31d856f0b26 0x205630387ad0a5e) (w 0x20ca417c06f067d 0x2074303863b0daa 0x1a4c40e854b0d26 0xa2403646d5813a))))))) (q (q (q (q (q (q (w 0x221604e86230b3e 0x15bc44285490da9 0x181c419863b0ae2 0x1b5604e8693103a) (w 0x1efc3658a550951 0x1adc345888309de 0x1eb4297845d0d6a 0x2216349881d0c0e)) (q (w 0x1eb4297845d1105 0x16fc20984a89137 0x1a2c27787bf0d96 0xa2c22e86b50d6e) (w 0x181c3d6852f1136 0x15a42b888849137 0x167c2ce85430a96 0x1b5404e8693103a))) (q (q (w 0x266c2a58574910b 0x274349881d0b22 0xa2c57284a89293 0x1a2c03687bf0d96) (w 0x11742b886390d6e 0x22144a486230b36 0x207430387ad0a5e 0x1b636a809d0d26)) (q (w 0xec4442c56f0b39 0x2524240806c9293 0x274349881d0daa 0x150c3fe406d815e) (w 0x1b5604e8693103a 0x165450083211095 0x17dc4cd84a91136 0x1a2c2ba87bf0d96)))) (q (q (q (w 0x188c22e84810d6e 0x14bc40a86d515be 0x1a4c40e86070f5a 0x27411a8233045e) (w 0x15d603783668643 0x1b2349c40909c1 0x1e3a036c0af0642 0x18b444185e5093e)) (q (w 0x14bc29f857108d6 0x15142a387ad0a72 0x13642ce40af813a 0xc842b780ae8643) (w 0x5cc39282c9013a 0x8340e140af8ffa 0x28143a288830672 0x18ec32087bf0c1a))) (q (q (w 0x26f438287250d6e 0x1f341e983d90b22 0x269426d88cf08f6 0x11ac02787ad0a5e) (w 0x136604e85450a8e 0x124c000843b0f1d 0x207405787fd09b2 0x15c454289f8815f)) (q (w 0x2743d6852f0642 0x13540b980af03e2 0x46403080b2815f 0x43c780d7032e) (w 0x2bc26c84970926 0x2be3fe809d0a8a 0xbe431685e50509 0x14bc29f89f905a6))))) (q (q (q (q (w 0x27402787ad0a72 0x5cc39282c903ae 0xa2424f40b380da 0x220c000813b0f1e) (w 0x14bc24784970926 0x2cc26d43218f5a 0x151419040b380da 0x6a432c4321813a)) (q (w 0xe7c2ab449f8d12 0x2cc24784970642 0x8bc11985930b2e 0x27403687ad015e) (w 0x9ac3c740af903a 0x5cc39282c91442 0x45a059c7fd103a 0x1d14502833903f6))) (q (q (w 0x26f435b87250f7e 0x2cc2358a4708f6 0x15bc02787ad0a5e 0x1f341f183d30b36) (w 0x167c1f5870507ca 0x28843c7426b813a 0x183444143218002 0xf642ca863b0c16)) (q (w 0xce63d6852f07c6 0x8bc19c80b309b5 0x2ce04e826b0466 0x2cc24983210ff9) (w 0x1b423c806d015e 0x6ac57a880880db 0x14fc42b8a4305a6 0x2022057c0f90a76)))) (q (q (q (w 0x1f7a059c2810356 0x208440c80af815e 0x1932135c7ef00da 0x208429d832185a6) (w 0xce6135848b00da 0x2ce2f680f90165 0xce440c86470fbe 0x1b4410853b0a7e)) (q (w 0x9ae3f7826b0916 0x14ec48785ef015d 0x2574169806d1042 0xbac17d40af84d6) (w 0x92451a83910e8a 0x2074580878f050a 0x75c0368821009e 0x3b407b8660809f))) (q (q (w 0x2bc23c804e83af 0x7bc34640af84d6 0x26f4283859f042a 0x197c33085bb049e) (w 0x1840df8ab304fe 0x3e417a81ab00ca 0x17b43ef8809091a 0x14fc16986510bde)) (q (w 0x20843d6852f0a76 0x122c04e826b00da 0x2cc32842fb815e 0x14fc24a874505d6) (w 0x2c32059c48b0a76 0x19441758745146a 0xbec05987df0bde 0x14ec29f80af0916)))))) (q (q (q (q (w 0xbee135806d1042 0xce630482a10c45 0x208429d8321009d 0x13e057848b00da) (w 0x9fc127847d1105 0x17b440480f90356 0x123405982d30ca2 0x14bc29d853f0922)) (q (w 0x2ce24588210f5a 0x1d140b680f10c6d 0x17bc32882d305d6 0x122c02780b30fbe) (w 0xbec1178233015e 0x14fc036882104d6 0x1a22027c09d0a76 0x7a4441406d8ae2))) (q (q (w 0x2be0f58598813b 0xcdc32c40b38b3a 0xec01c836e84d7 0x102422b42fb81f2) (w 0x1662190c4e509c6 0x16b21c8c549072e 0x79c12f43eb881a 0x13662d98506891b)) (q (w 0x141a297c5691256 0x167a29cc20d042a 0x70229dc23303e2 0x14fe0cb84ed0ee2) (w 0x4522abc0dd0cb1 0x70a2c9c06101ee 0xd0431bc03b0082 0xeec1d8859c8dab)))) (q (q (w 0x198419e84348e0b 0xc7c010472583ae 0x1d1623085be863f 0x12223b8c3b71295) (w 0x10d2362c6b30d8a 0x18de0eb86610c6e 0xe5c08f845d1151 0x354500831b066e)) (q (w 0x14cc56b478f876a 0x1eb60d589c91566 0x1ab40dc81c90d15 0x1eb455b83411566) (w 0xe6c18d832305f6 0x2ec2158aa908ba 0x20dc2098907076a 0x2fb81f2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12147499094),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(15,90716957876292),(16,55531914502212),(20,1837526928593633346),(22,8560262142083645120710),(24,139100838887605),(36,9187532518028922773705),(37,999917878961578119),(39,235),(40,1035941177416278159),(42,9076798002144061571207),(44,77077913371529712034717846),(54,119688342123810798424244268),(59,9408924972110560551113),(66,1139514071965794452),(67,8781695141208057897161),(69,33539064479766),(73,77078097884013042943230114),(76,131401304367238),(78,2150158270771006118243477641109550),(80,1148550411634589886),(81,5030552625516973389041000359534712),(87,508967236401504301),(88,38085074311364760144543774),(89,62129789599789),(92,1112492474403037317),(93,67),(94,9187550532977523703905),(95,1148539965200294043),(96,968373436358566035),(128,69824827146271),(143,7181475908),(147,1126021967331434643),(148,75564874335441879278280851),(150,1139534415280054460),(151,1013431976446238921),(152,140201759989950),(157,69826370846779),(167,32040297747434763245338655),(169,3355754527),(170,77078356138430072796651682),(172,12617908287),(183,711654512695975969),(186,609138439011897359808215982246),(189,9408924972110828986569),(190,1842008535035191302),(191,104465954111549),(192,15101264079),(193,1148557009174192318),(206,10773348927599370608644),(208,11544076420),(214,56631627538439),(217,7584178224),(218,12819161239),(221,5369307206),(222,572024229395554336),(228,7181475876),(230,68726255132717),(232,1806001728584532012),(235,1842020080779714564),(238,2147647507),(240,32038969451239472898433028),(249,11879620740),(250,1148536114828820639),(253,218257487486980),(255,15906357421),(257,16912711777),(260,563009333827764284),(263,3355828239),(265,132506252411081),(269,1139539360934699170),(271,463918595878494230),(272,69825297104934),(275,131957436235919),(300,846763051541733509),(307,846777897163456660),(309,119989097659022580941733892),(312,1139511872942522516),(314,9408965508355497582782),(329,76473782561669114834043042),(330,140202833739935),(331,8781695141207319584934),(332,572019280922140745),(342,782415888261715265532169912348),(348,8633927506343123763357),(349,9335106447525834768546),(350,9335106447525364908189),(358,139104395632813),(360,56631627423797),(364,572024229194063903),(378,6912606216),(381,6778707988),(386,80273342496835),(388,5839020054),(390,224307217989731),(391,13423386756),(392,896305396087570564),(393,950348591616016516),(394,124804368744580),(399,6778798157),(400,1117016417545928849),(402,247610980104290664207699984388),(403,7969916788280344584325),(404,1013428127551529110),(405,13691822212),(412,68726724976693),(415,12027664488512367419398),(416,12027736546106405347334),(417,262151),(418,12027736550504854511622),(422,579421832775745762476176982148),(425,74357129229057803783684231),(427,6912720949),(428,1035941177416278150),(432,1121514518205628597),(436,77078245219249011094184093),(438,8523227183),(439,47833453740054),(444,1121523315305422983),(445,56631627259952),(446,77078097884015242771832994),(447,15053020595190753755202),(449,923326993851793540),(451,21103644531929143014340069997372555268),(452,932334193106534532),(454,314470623812366244741155962896),(455,986377388634980484),(456,68727060938829),(457,119860593524899),(460,1080983771162443888),(462,18777495625973433720823837405930176548),(464,55530236723208),(465,74357129229057803179778183),(476,6778429460),(478,20892130279429),(479,7933005284632488460420),(484,9408961004756541432034),(493,119860593524836),(495,53331481927688),(501,8892402629996791070865),(503,2271892347914856037619194541916176),(519,1643872141999194156),(525,123159866572887),(528,1148541610709139598),(531,4899209238),(536,12818636853),(541,6778486837),(542,1476550664),(543,6778388485),(545,999917878962077846),(547,77078208586997683032219838),(548,1144046262788145326),(556,11678310551),(561,1148554810352263394),(563,9408924972659309617328),(582,270245118056210477),(590,2576128491667288936085707345477676),(591,262463237744553761985037221892),(594,495455339551694897),(597,2555846082366163931527589801771038),(598,103915996954748),(619,14314948152665208881180),(620,67627347927078),(622,77078245480485829981446353),(631,222108194734179),(632,1148557007630352543),(634,9076901588234025877654),(637,6778798085),(638,53328394502152),(645,7382818886),(646,1013428677844271263),(647,1751936540138848260),(648,77078097771412606093090966),(651,1071984270166769830),(653,9408924972109419585698),(663,572019281996005414),(668,56631426015279),(669,62127776178221),(670,572019282331623525),(671,477438192128532518),(681,13429734148748914294828),(682,13429788193594314162220),(683,14647012061239258005510),(688,138554573168812),(689,131957301805228),(690,138554371571884),(694,18777597050402363529304283675741339692),(697,314470321470415540720478142508),(698,5369307204),(699,132503903371439),(700,13503521126143398363182),(701,906210194089666827543604756526),(709,47834259144711),(710,136905640345637),(713,5838635015),(722,56631627538494),(723,9408974517204690936015),(730,572019281391935567),(742,139094999466037),(749,1022420481855627428),(751,6912720927),(762,1787965338097451012),(763,572025879736934462),(766,1121530463808970936),(768,136904768684216),(769,12950091770787864870978),(789,16980476092),(791,53332622811168),(794,369309464572100627),(795,123615875158396115125157892),(806,140203706269886),(807,138551887888453),(809,103915996545052),(810,8523137055),(811,1769950938648330244),(812,1787965337157812228),(813,139651399532613),(814,1751958533056086060),(815,1823994134176776196),(816,1842008532686258180),(817,59380406575172),(818,139100368961684),(819,1013428127618637983),(820,77078097884006443591680159),(821,99514259046507),(822,15053047628335000698926),(824,12064648055249806393410),(825,3350811),(829,3318049),(830,3350817),(832,3285285),(833,3350821),(834,1769972931565568044),(835,14352044320389790793794),(836,1783483730447679532),(837,14499618272979467206722),(838,1819512527466643500),(839,1842030525603495980),(840,33853833920188962826453008),(841,1013431976446206097),(842,3350833),(847,3350845),(849,1139514071965737108),(850,981902380337037398),(851,10625756950164884652041),(852,69825297104955),(853,2150183033198643116711202311913476),(855,3252551),(857,14794766178158820032578),(858,14942340130748496445506),(859,14610298737421724516418),(860,218259904036963),(861,9408961006405741690977),(862,6912507912),(866,307041169819174324852864073756),(867,3318109),(870,80273342496875),(871,80273342496868),(872,900800198816596040),(873,1134987379439861884),(874,12027736546106405347376),(875,1143994578694602878),(877,4161159199),(878,132503903371409),(881,1080944183911415920),(883,963850593599782998),(884,1035908187637710950),(885,1008886589873487968),(888,6913040463),(890,29139205857302),(891,657604719426961424),(898,62128782958640),(906,9076798003793396162710),(907,810728206269186100),(914,123616465476733269268643844),(919,770135),(922,53329870954518),(923,711649014467035166),(930,53882177339442),(935,140202833805527),(938,1139511872942645421),(939,1148557009375518910),(941,140203706007647),(943,9261373532570748764310),(945,9408924972109419585712),(947,631423777755100336306609701014),(949,463924644199129120),(951,1842008534095642628),(952,572025878461669447),(955,9150670547930928717944),(957,626473226634512921529914081442),(960,59380406329364),(967,30528882218496695997054997),(973,55529901097013),(975,2150098844208105591415719610859524),(977,1117012568181407864),(979,1139548161054736588),(980,1121499673456427141),(981,4026966036),(983,55531914371117),(984,8855473082259450224692),(986,508966136420106257),(988,1116972980930379896),(990,55529364168754),(991,218257487560735),(992,563012082606768181),(1047,12027664488512299802630),(1048,828761848849604741),(1049,69827377741886),(1050,69827377741855),(1051,6308945942),(1052,1148546560659128482),(1053,69825297276990),(1054,491573),(1055,9408812373322977894601),(1056,56629546762262),(1057,463922444504735766),(1058,3557031958),(1059,21103644531929143014340069997037010948),(1060,1071984270166614182),(1062,4686036006804967432240),(1063,140203706269907),(1064,8254898198),(1065,8523595807),(1066,8302039248048467902494),(1067,6308945982),(1068,4161183766),(1069,8523538463),(1070,1053947327709200543),(1071,60480052568134),(1072,140204713083068),(1073,1148555360644874430),(1074,17114833077),(1075,1139547610493419735),(1076,140202833805471),(1077,631423777865780778756889395359),(1078,1148555360443490463),(1079,8523368657784919367830),(1080,1139547611432943800),(1081,56629546958886),(1082,16980590773),(1083,119688342092277903713206338),(1084,1121528812863561912),(1085,3557064724),(1086,76473782561643820831342640),(1087,136905774579798),(1088,136905640345652),(1089,262470492037476332793191841836),(1090,572019280452378672),(1091,9002857885867424587923),(1092,6912606225),(1093,4026966052),(1094,1144034165945630846),(1095,139104999612573),(1096,76473561155678944338755746),(1097,1053947328648847525),(1098,139104395829436),(1099,55530840727572),(1100,16980082797),(1102,8633904988344181579921),(1103,37387422310420),(1104,9408961008054606307512),(1105,103366442475687),(1106,2271904730338006202848682145497134),(1107,1148557009711120606),(1108,262470492037476332790708486148),(1109,56631627259940),(1110,132503500660909),(1111,1085496165540438178),(1112,9224371956382669463709),(1113,4161183782),(1114,55528894365734),(1115,6644334612),(1116,42041825443638678169279933591151755396),(1117,139099966333085),(1118,136905708339381),(1119,59380406452277),(1120,11879637126),(1121,3557081110),(1122,1112492474403037348),(1123,13356089511),(1124,1148555905367113890),(1125,792713258406576209),(1126,8633904985595402510493),(1127,508960090515308561),(1128,12080873493),(1129,963839047318216790),(1130,117653515968549),(1131,12617900199),(1132,76171219038350535755694252),(1133,8191210155471250104470),(1134,1080973870121197640),(1135,2147663889),(1136,4899520580),(1137,109963242938420),(1138,16912449589),(1139,846779544954445964),(1140,434212),(1141,60480052248614),(1142,55528894365704),(1143,1053946228801650850),(1144,55530706509894),(1145,1148557008100319422),(1146,6778593350),(1147,1098981675520925859),(1148,37386952409108),(1149,109961632350229),(1150,3557179428),(1151,3557031967),(1152,827445),(1153,17043906764808),(1154,1121530463204991160),(1155,5839142982),(1156,29139205685253),(1157,117657408552969),(1158,2147549191),(1159,1148557009711120574),(1160,712774),(1161,98966516277300),(1162,55528894283784),(1163,7674638263315883761806),(1164,55530236583974),(1165,9150553421901131186296),(1166,563017031214342189),(1167,1040454673789214919),(1168,4899340326),(1169,55530840727605),(1170,8633932011592488337553),(1171,9408893423271118389393),(1172,1098981675722277045),(1173,572024230469492830),(1174,846771848238760081),(1175,1121520016703291573),(1176,9076811514592278274246),(1177,9408965512753745420478),(1178,13422952457),(1179,9261373532570816012438),(1180,1053946228331790493),(1181,1148555360443572383),(1182,60480052568102),(1183,76471494895158857262997572),(1184,140200350515359),(1185,69827377684511),(1186,9408924973757277577378),(1187,123709555318985),(1189,69827377872990),(1190,8892384589207250944159),(1191,900818887359496212),(1192,6913015878),(1193,1085491219751690447),(1194,123709756735703),(1195,563017031214735420),(1196,15101263953),(1197,62127306473489),(1199,8633904977898619773073),(1200,9261364506677715837076),(1201,9335151482972554043540),(1202,59380406493237),(1203,75564874335441879278280861),(1204,846779544954445972),(1205,136349911851128),(1206,9076843046387410083975),(1207,3556950024),(1208,572025879736934494),(1209,9408911461310067622054),(1210,8781690634858913120422),(1211,4899340324),(1212,43985364615185),(1213,12348547133),(1214,76473560916982665657426068),(1215,7674750854955969683591),(1216,16980566204),(1217,1139547609419415733),(1218,846767450192248965),(1219,56631627399206),(1220,138554572144737),(1221,138553900974177),(1222,138555109081185),(1223,14462706768234515324934),(1224,572019281996062790),(1225,8633904985596073623711),(1226,32039596730626465721270276),(1227,15101263967),(1228,1139539361270186146),(1229,69827377872958),(1230,77078097884006443725979810),(1231,631423777607526361175199858847),(1232,508960089106317320),(1233,62128917127236),(1234,508960090515644448),(1235,9076766467046702309459),(1236,9076798001593969721415),(1237,1148557009710989502),(1238,131399223705648),(1239,1053944579265675409),(1240,9076798001593969074199),(1241,563012082607079492),(1242,74357461301979076928020630),(1243,69826572509285),(1244,16912310332),(1245,12027664488512367419431),(1247,16912253025),(1248,508967237811044429),(1249,1139531116677685405),(1250,572025879736918076),(1251,69827176046639),(1252,7382818917),(1253,132503769120913),(1254,1098979476296196124),(1255,74356907868128919269482655),(1256,9076843046387410583686),(1257,1013431976446255249),(1258,139654889193569),(1259,140200350449823),(1260,77078245480486929828659406),(1261,1116994974048518160),(1262,139648446742625),(1263,77078356133924276226678990),(1264,8191327264457340993574),(1265,4160929811),(1266,507923),(1267,69823657410009289765077124),(1268,9999892548),(1269,65289669023569476798447748),(1270,2147737619),(1271,139104597016763),(1272,140204712845471),(1273,2080514056),(1274,122604070322238),(1275,6913040454),(1277,1121531563521802421),(1278,117658348077079),(1279,1144046262788169902),(1280,6778650697),(1281,579421832369903868308970676357),(1282,7674750854955835465861),(1283,15053002578593220976646),(1284,6494033123002691993736),(1285,436893149621911583),(1286,7584178256),(1287,53332622778385),(1288,1013428677844263113),(1289,563012083211083824),(1290,9408924973760431661218),(1291,307042983687519092713074475052),(1292,572019281996005438),(1293,139104395829405),(1294,5838905376),(1295,77077655076559389176619165),(1297,8633923005492946550929),(1300,563012082741321796),(1301,55531914469412),(1302,27491079208969),(1303,70729171056982813226320017),(1304,454892702778163205),(1305,139105000169660),(1306,4161183775),(1308,3288719382),(1309,27491079413798),(1310,59380406452244),(1311,1085491220154343625),(1312,123709488226505),(1314,9408974517205159870566),(1315,262149),(1316,59380540940324),(1317,1144046262788145329),(1318,9298163434072474353694),(1319,12818202662),(1320,9408924972660920287408),(1321,59380540940356),(1323,980480551227314684194674253890),(1324,6778626084),(1325,136904298971337),(1326,9408839381174497566870),(1327,1121530463137759433),(1328,1013431976379154633),(1329,2150173129678439523142843855552528),(1330,9408911461862038323398),(1332,132506252460177),(1333,1148555360108077278),(1334,1148548761964372158),(1335,1148550411231813822),(1336,15101198431),(1337,16980476061),(1338,40134322077713),(1339,67076786634805),(1340,1121530463808970968),(1341,8523259935),(1342,139104932790453),(1343,62128917299217),(1344,1837528577726857282),(1345,314468809833471633322033012780),(1347,17614238560735380151456110419145769004),(1348,8634089656273023344775),(1349,56630687899670),(1350,2147647505),(1351,140204444549301),(1352,9076798001593970114583),(1353,9187586568371679535305),(1354,16979435581),(1355,16108069005),(1356,1139542659737821332),(1357,6912622614),(1358,139102919237789),(1359,9999818774),(1360,5839069204),(1361,1117025213840343254),(1362,4094124070),(1363,56628137549862),(1364,5838635016),(1365,139104328327316),(1366,9408839397120100843670),(1368,15053106172379766816834),(1369,5838782483),(1370,10773348927599706152964),(1371,252563344724350999821138575364),(1372,77078245480481981489201327),(1373,9408852905719624155286),(1374,132506252460237),(1375,68727060865077),(1376,59380540940341),(1377,8523409192380991725769),(1378,50033618206751),(1379,69826370846742),(1380,14965989398),(1381,262463237744553761983627837444),(1382,2271904729128194831414527776571396),(1383,9335174032859279843512),(1384,508967237542551600),(1385,136905774579814),(1386,1008926177124515936),(1388,7382818838),(1389,55528894382100),(1390,130303739011220),(1391,572024230469533775),(1392,2150158270770895451292580360273924),(1393,20771479616327491572077834781940203566),(1395,5050924171942827397939687245389910),(1396,5838979125),(1401,74357719596934552016502918),(1402,1148555359906750654),(1403,563012082741321781),(1405,6912983127),(1406,69827377856572),(1409,3221536785),(1410,97313692098613),(1413,5030614531587394185887484810199184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755178,get4 s2755178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3541da878f156d 0x2a2404c478f818e 0x139432681250812 0x13c25f842102c2) (w 0x108603481c48133 0x124408981d70051 0x18408a47ad89aa 0x10d402081c08f9b)) (q (w 0xb8207bc0f700c2 0xdfc12786a1158a 0x9fc32b82150c72 0x16944e48725063e) (w 0xed427681ab035a 0x3e441b8413120e 0x6b617d80c701aa 0x1274170c6a105c1))) (q (q (w 0x53c103831f0d0a 0x16ec12781c30326 0x18407b83370502 0x6b43c781a90b16) (w 0x104c48383b505f6 0x47a0a7c0f9106e 0x2ec17d814f0852 0x81e1618030835b)) (q (w 0x204a24ecaa31531 0x1fec355458b8b32 0x4541da806f00ca 0xc1c1cd80f9086a) (w 0x6b4209842b08ba 0x2ad407b45a58e5e 0x18de34186370cc2 0xcf407b8ab50da9)))) (q (q (q (w 0x1a5c34d850f0d02 0x200a07bc6370d62 0x127638f87e9093a 0x14dc0e781cb0559) (w 0x72e364837f0912 0x72c24086530939 0x122c21685f301ee 0x10d41da845d1502)) (q (w 0x104c12d83090c6e 0xe5c34e81ca81ef 0x3dc19b85750cbe 0x30c214845d1502) (w 0x18dc21a83b501a2 0x96c06a80c70612 0x13843f640f78826 0x70455a81c28397))) (q (q (w 0xa423c866a839f 0xed431b80f70926 0x31c07c8309086a 0x104c39785a501aa) (w 0xc9207bc1ad04b6 0x1aaa0d6c01d06ba 0x4541da801d06ba 0x7408c42ad886a)) (q (w 0x104c21587ad09aa 0x20dc22e82ac8613 0xd76209842b0736 0xabc0e8c1d10d35) (w 0x1e3407c82ac893b 0x9342df42ad860e 0xd740d685370a6a 0xdfa0d6c435022a))))) (q (q (q (q (w 0x115c1e983b10396 0x75c192835b0376 0x122c21680ed085e 0xab40d683070b26) (w 0xe6c183845d0b26 0x3dc17d84130856 0x2672076c72f0be6 0x53a0d6c669058a)) (q (w 0x35c0a7c78d0efe 0x3dc07680d70f12 0x3540328aa881db 0xa1417e40ed81da) (w 0x53c31b80288397 0x1e3418480d5018e 0x1cbc24884130efe 0x287207bc0ed01ee))) (q (q (w 0x3b439780f709aa 0x3de1fd839881db 0x2620a7c24f0d19 0x150400f409985d6) (w 0xef200fc62b010a 0x14d42df40858032 0xedc2cc41d78a6e 0x8b434442ad875e)) (q (w 0xb6630682d8845b 0x190217dc1eb0389 0xc6c2e643098ae2 0xef616b86a886bb) (w 0x10be124818f108d 0x1a22248c6b509dd 0x1ada29bc233045e 0x8b22d2c48108e2)))) (q (q (q (w 0x65443d422d8462 0x19642d2423181ba 0x9ec14785be8b9b 0x3f607e89e2851f) (w 0x78a31bc04f1071 0x13c42e41e3809e 0x19a602788cc8c73 0xaf2335c04f11b1)) (q (w 0x13c15c42bd809e 0x1a0602788ee8573 0x2532341c04f1271 0x13c4494685809e) (w 0x1a7602789928d37 0xaea350c04f1331 0x13c4cf42bb809e 0x1aae02789248d53))) (q (q (w 0x86a004c04f0011 0x13c493421b809e 0x1c9602788908dab 0x3a3c7c04f135d) (w 0x13c009400f809e 0xdf6027837c8027 0x280a3bdc04f0ef5 0x13c04947ad809e)) (q (w 0x1f7e027889c8127 0x25123f7c04f115d 0x13c0aa47fd809e 0x20260278a1482ab) (w 0x28ba1a6c04f0699 0x13c4af4815809e 0x20760278a1e9033 0xa4a410c04f1445)))))) (q (q (q (q (q (w 0x13c0244293809e 0x13e0278a888093 0xa3a41cc24f0b7d 0x7bc0ce428f849e) (w 0xb0417e419d837e 0x20e630488389097 0x266a42ec0090e2d 0x135a448c211041a)) (q (w 0xb54255465d8cba 0x1b4a255ca831106 0x13c00488938026 0x191a44dc3fb07e2) (w 0xafc31b489d8ba6 0x4c007885c915f 0x17944e6827090bb 0x233606b873284e3))) (q (q (w 0x224e004800f1125 0x9b246cc3370869 0x592136c189030a 0x17b4176864d044e) (w 0x2972477c6a903c6 0x35c3c8492585de 0x1ec03e8562924f 0x2ae249cc1430c5a)) (q (w 0x19324a2c5ed05de 0x249447749498ace 0x40e08188d891df 0x4fc03d812303c5) (w 0x10aa46cc2bd0286 0x17244b349258736 0x4c0078014929b 0xb0c4b1495d8012)))) (q (q (q (w 0xc74570495f8bca 0x31c06a866092c7 0x26662b8863c9327 0x267e25984bd10b9) (w 0x166a4d7c3f709c9 0x7a424649bd8ae2 0x27363f782fe891b 0x1cb24f1c0d10e51)) (q (w 0x34438e49f981a2 0x2856068870e9407 0x145250ec39b0d89 0x23241b44a1f8b02) (w 0x12f43d1436983c6 0x288e1d284e49443 0x9a613e824704d1 0x26f2512c5670a29))) (q (q (w 0x264c1bf49bd938e 0x223c1678960944f 0x178c06180d10e32 0x28be0f3859a92c3) (w 0x2b8a51bc5b70c79 0xbac43145498a92 0x1c4a521c73310c7 0x84431e4a558592)) (q (w 0x167c1d9859a94bb 0x1aa643586a894cf 0x19aa435c4850e39 0x2a0634182c50b0a) (w 0x290e24584951485 0x145a542c0630229 0x89c3284a898ace 0x9c44f422782ca))))) (q (q (q (q (w 0x12042388882913f 0x13ce279842a955f 0x2c613f820d0161 0x236a207c40f0aa5) (w 0x100427442ed85da 0x2ad60b587088aa7 0x2b2a55bc3fd0b61 0xcb45444ab98362)) (q (w 0xabc16e81d09513 0xa740a141d183da 0x2b5e0f6849c958b 0x124c41b4ae18512) (w 0x20dc26a884495c7 0x10be0ca842e908b 0x18a2455c1971155 0x17a42ff4ae58592))) (q (q (w 0x144c196843495d7 0xbe017813c886b 0x13e21f3c3e712f1 0xb244304979832e) (w 0x2bbe2f0886095db 0xc24afc28312bd 0x24fa578c2c30506 0x1d5431c493f8636)) (q (w 0x237e0bb88de8eab 0x1c9257cc4930e5d 0x2a32392c2ff0472 0x206438f4a8d82ee) (w 0x2bfe3b286ff0e7e 0x9fc47481b90229 0x2c0606b80f90492 0x258a549c5231525)))) (q (q (q (w 0x22f43c34963860e 0x1e1a583c5231526 0x27243c44b0995e2 0xa0c292878b0f62) (w 0x2c2422988710bf6 0x2c2658085e1160e 0x2b740f188d7143d 0x29cc2e986131532)) (q (w 0x1d4446882c90c52 0x30c2f082830bf2 0x2aae55588d0943f 0x17f406880c304e2) (w 0x2aaa138c5e1143e 0x21c42fd82830a3e 0x9c606185e104e2 0x9c4438caf1129d))) (q (q (w 0x1e0c07c821e84e3 0x24fc4b0421f8f16 0x104c10f82830586 0x257c3c4493f8186) (w 0x9c443880c3127e 0x9c657c8b011612 0x44a438c2c31301 0x253e079893f82ce)) (q (w 0x114c4a3899f09c5 0x2344389894f0e66 0x1e1c10f8a330592 0x17a42e5841310e2) (w 0x87e5808af904e2 0x2112138c9011009 0xa0c10d484581f2 0x244a10dc7970efa))))))) (q (q (q (q (q (q (w 0x86c57782c90586 0x1e5a422c845043e 0x26ac138487190e2 0x2ba4169872f0916) (w 0x1784572495f843e 0x1c4c468894e92c3 0x1e1c49d873312c2 0x87c10d8af10c1e)) (q (w 0x230a10dc95f108a 0x6ac438884581f2 0x87c10d85e715a6 0x99454a87808437) (w 0x21c62bf8516843f 0x78a4afc32b06ed 0x15fc2d7496192ce 0x184c3d187770fde))) (q (q (w 0x1fba3bbc7750c22 0x78a4c0c2ff12ce 0x16240c14095812a 0x104c44b88008307) (w 0x226644c8780943f 0x2262519c25b0509 0x226610d880101ae 0x148450d8777111d)) (q (w 0x1dde06189e31532 0x1c224f1cac909c9 0x122c08a80690642 0x1ddc57187f30e5e) (w 0x3e440687d1085a 0x1dde10d88990f26 0x1ddc54ac8651055 0x1dde10d88990f26)))) (q (q (q (w 0x46244cc2c30509 0x276c0348aab82e2 0x1d2431c88990602 0x1dd415b82c7129e) (w 0xb0c164872911a2 0x60a3bbc21b0eee 0x60e35082c70c6e 0x1e4c422c1ab1089)) (q (w 0x8d444448998436 0xc8455187091046 0x124c3f9848b085a 0x226454a821b0e5e) (w 0x1b42190c7770436 0x1dde0098009001e 0x7a190c0ed0641 0xc6c21580c30636))) (q (q (w 0x7e16188010826 0x7c3c980d7143d 0x7e07683210436 0x78a10dc34910e1) (w 0x184431643218ab6 0x22660d18a8890e3 0x2a4a4a7c3f50149 0xe943d34a1f8bd2)) (q (w 0x157c3154a898c4a 0x15b62b5856c9527 0x2b0a12fc18f04bd 0x13045564a95889a) (w 0x2b0e2f58ace955b 0x265210dc5210435 0xc1c19249958616 0xda615c8368864b))))) (q (q (q (q (w 0x2872564c5e9160d 0x14c42a44307860e 0x15b6299856c8a93 0x6b20d7c1af154d) (w 0xb5c09d41ad85d6 0xe760e4839c8277 0xdca50ec2c91501 0xc821b9c317065a)) (q (w 0xc86314862b0c26 0x12cc5104a81857a 0x2a9e0f8859a9443 0x2b3e1fd83f10011) (w 0x98a56ec12502c1 0x3443884ae3832a 0x253e048894e8e23 0x2882351c2cf0d45))) (q (q (w 0x2ba627484e30802 0x11a2578c0d10e41 0x27bc0f1412b8256 0x18a215dc5e50576) (w 0x87a234c5d30b8a 0x18443d3421f832e 0x2be60c188608f4f 0x2a02583c06f0231)) (q (w 0x29a584c2c90aee 0x79c2cf4b0d8f1e 0xa943464b0f83de 0x92c1304b11853e) (w 0x2c5612185ae9627 0x2c22093c1270025 0x1b2584ca8105ce 0xf842cf859d0a9a)))) (q (q (q (w 0x295a036c6b70a6e 0x11be31784db08de 0x153616e81a51165 0x19b252bc0890149) (w 0x36432f466d8d1e 0x28c2588cb110192 0x92454d40d981b2 0x2a6e07c88de9463)) (q (w 0x2c5e0e981d505e1 0x2c660c584630ed1 0xc8258dc4b114d5 0x5c453a43218d42) (w 0x2c7606787aa94eb 0x6ac1b7c0f906dd 0x6ac19a836e963f 0xb3616682ba866b))) (q (q (w 0x1a8229fc1ab0a7d 0x7fc2b146a18476 0x29561618a549643 0x14ba591c22b02b1) (w 0x15a456c4b258356 0x1eb61ff87ac964f 0xcee2b5833b10bd 0x2ca631d82150af1)) (q (w 0x162e29885330b15 0x13da595c5d30a39 0x19c1b14b2d804e 0x108611a8420965f) (w 0x77e0ef81db0599 0x2cc625b844d0881 0x162a4bcc9790ff5 0x28aa599c81307ca)))))) (q (q (q (q (q (w 0x14cc2834a2b832e 0xc6c08f4b358a6a 0x2ce62918512966f 0x9fa24fc1a5093d) (w 0x314069849f03f6 0x170c4a64b3b8492 0x14544638512929b 0x172c2e88966918f)) (q (w 0xace15987ee8ba3 0x1a7645686850d3a 0x1d2400f89431051 0x2cfe25f881c967b) (w 0x19825a0c0f10225 0x3a61bf80e901de 0x24ea5a1c0e70229 0x28f43c4493b8bde))) (q (q (w 0xc6c4ad4a3d91c6 0x156c163862a968b 0x2d2600f8784968f 0x7125a5c01f0fc5) (w 0x65c0378915040a 0x245618d8a52838b 0x2de0a080b70265 0x462099c4b909c9)) (q (w 0x1a44814b4d926a 0x2d4600f875c969f 0x14725a9c01f0d49 0x2d562f884410bb2) (w 0x229a5abc5d90881 0x12d44e94b598bde 0x2cc62f78b3093a7 0x4225adc0e7164d)))) (q (q (q (w 0x17c443784410972 0xb7c2ef486f889a 0xe625aec4b90e6e 0x2d742218b5b147e) (w 0x21bc374844d12aa 0x25541a686d70712 0x12c4f54b5d889a 0x12e027800f096a)) (q (w 0x11344aa834d16ba 0xe4e520839293d7 0xd344f5804b0625 0x251c22689550726) (w 0x4c004804b889a 0xe4e0018108869b 0x27ae2c3835114c9 0xdba154c2a91639))) (q (q (w 0x2aa0d8c1b1067a 0x26aa19ec40b0482 0x18e21b7c5ef096e 0xadc0944a65858e) (w 0xa9c12f41298c26 0xc44189844084bf 0xf8e1f189c0856f 0x270647185750f05)) (q (w 0x28ae51585b9112d 0x2d7626384c110b9 0x2b0c5a8407780ee 0x2d4616080e29587) (w 0x64c52481eb037d 0x62c0c389749493 0x180e30184a8830f 0x220a4bac4b716b1))))) (q (q (q (q (w 0xf3c3b34b5f876a 0x2d860b285ef0796 0x1de22abc0cb0aad 0x3b43ae4b6388f2) (w 0x56242801496cb 0x28aa5b3c0ed0f71 0x25f43a84b6981ae 0x62406180d70e22)) (q (w 0x19c419f4711830a 0x141c4dd8504867f 0x1c442f287508a0b 0xee438b467181ae) (w 0x7c36786710002 0x2d8c00680070022 0xa0c48087168e23 0x25f6008800d000e))) (q (q (w 0x1ba45618af70ef1 0x114c4be86010a46 0x1c00887110ec2 0x26dc3be49bb801a) (w 0x26ec3a885e31142 0x25f430085230dd2 0x34003801108a6 0x1b42300c7110ec2)) (q (w 0x1c00886cf122a 0x11c4513497d801a 0xdfc4c988969377 0xcdc2ba83e108e2) (w 0x289e2098363065e 0x1d4c227875d00de 0xc6c56187790eda 0x180436887110ec2)))) (q (q (q (w 0x2d8e008800d000e 0x17fc2f188bf0e2d 0x1da42f4831b16c6 0x150c30086d112fa) (w 0x1c443b08ac30ef2 0x3400380110d9e 0x2b0e0f68a8292fb 0x25f41418b690e2d)) (q (w 0x4436786010da2 0x9ba300c00d000e 0x6140c484ad01c6 0x1c2f2861b03b2) (w 0x543bc40e38022 0x34008800701c6 0x1c3008b66802b 0x1432071c00d0022))) (q (q (w 0x1bdc398844d0812 0x2c1c03480f10eb2 0x1c443b081190226 0x7660068011000e) (w 0x822256c34b10dd 0x1d3a4bec5430636 0x1d643be8b63889a 0x1d844ab897d0c0e)) (q (w 0x26ca5b5c7650e22 0x13a25b6c5bb0852 0x1bc3ac844d0812 0x454089816b0dee) (w 0x20ca37bc73701e2 0x5e425484211586 0x2b7c34586750d96 0x12a6388876d0ea6)))))))) (q (q (q (q (q (q (q (w 0x11341e98a010da1 0x12a43be886909ca 0x1c443b081450972 0x187c0ec8481085a) (w 0x44003854308e2 0x1c443b086f7001a 0x7660068011000e 0xb4c16f89330ef9)) (q (w 0xd0c32c46758db6 0x1df456f84a90b4a 0x1cc449d861f08e2 0x9bc2e085c30cea) (w 0x30c06a80c716da 0x6140c4848103b2 0x1c443b0876d0ea6 0xa742168015026a))) (q (q (w 0x1c00886cf0a86 0x22e20c2cb6b001a 0x139422583a50786 0x39c07887310972) (w 0x1754368806f022a 0x223c539804b0b96 0x218400680070022 0x1de433882cf0bca)) (q (w 0x543888761030a 0x1c30087b916ca 0x1b3a00ac00d0022 0x5438b8185957e) (w 0x6260068011000e 0x28d439b41d98ef2 0x7641b789f105a6 0x5438b80e30dce)))) (q (q (q (w 0x1c00687110ec2 0xd7438b41d98022 0x4400680070da2 0x6243bc804b0eca) (w 0x540ec87110ec2 0x4400380e30dce 0x113c2204015801a 0x147437440e38bd6)) (q (w 0xa042b385690346 0xc5422580e7158e 0x62600a83130622 0x7662f88b250dd1) (w 0x16642ce81eb1105 0x123c24b84d308ee 0xb7416b83050d9a 0xdbe2f886e90ad2))) (q (q (w 0x7ac25583b50375 0xb742cc859d073e 0x180a254c45d0ad2 0x117425483e107ae) (w 0x35432f44a985be 0x12a436844ab818e 0x1b341b78ad5089a 0xe3c1c4842d060a)) (q (w 0x17c437480150706 0xc445ad844286df 0x1ba41b7848b002a 0x112a0ecc1d90be2) (w 0x88c224436f96b6 0x14b2111c5190a26 0x38e43784b901c6 0xc540248b690da1))))) (q (q (q (q (w 0x8cc59d85368953 0x1c5c0cb83b9037e 0x1cdc0718ad50002 0xc1436682d705be) (w 0x10b41898383071e 0x18c40ec82230d9e 0xc5400a83110712 0x1ef2071c1a30b1e)) (q (w 0x292c169828502fe 0x1b3c12d80e30a3a 0xc441c4863103b2 0x9242c78315002a) (w 0x2b9a071c6cf0952 0x5fe21685e30506 0x1c5c254c42d0001 0x12b4296451981c6))) (q (q (w 0x1c5c0bf851915aa 0xc542c7822301c6 0xe3c1c483130622 0x76431880150706) (w 0x1adc357850481c7 0x12b623c86d282ff 0x764189831106dd 0x76607186e9002a)) (q (w 0x122c2978279164d 0x38e07186e903b2 0x6220ecc06f12dd 0x122c2b486e90be2) (w 0xdbe071863f0c7a 0x17c413d81ab0dd1 0x16dc071848b0312 0x68c110418986de)))) (q (q (q (w 0x1ba42b385f10a3a 0xc540c48a190c82 0x38e00a80e30622 0x1b3c54c80c30f01) (w 0xb2453987170a82 0x1b4c4ae860f10ea 0x2b542c7847908f6 0xe2407186d7096e)) (q (w 0x62600a838f0706 0xc6c27283d30ae9 0x4264f881088443 0x62459882210da1) (w 0x1b5c00a83130622 0x424256431581c6 0xe3c1c4831515aa 0xc440c4844b0706))) (q (q (w 0x1b5c2f780150626 0x1b4a071c6cf01c6 0x38c0c2810996a6 0x541c783830712) (w 0x6144fd8716830b 0x1ddc23c8ad508a6 0x541c783830712 0x1ba44db86d68313)) (q (w 0x1b3c0c485e90bce 0xe3c07186a516ce 0x42400a83830712 0xe0c1c4838f01c6) (w 0x178c5b34109802a 0xe2407186a50212 0x1c5c00a838f0706 0xf5c4784109830a)))))) (q (q (q (q (q (w 0x40c4c94185865e 0x6141bf8413060a 0x1b3424084710856 0x1b3c18d8413060a) (w 0x38c3528b530da6 0x541c783830712 0x26f444140e38212 0x121c23a82a30556)) (q (w 0x42625780548207 0x237a0c2c3090d19 0x176405e418981e2 0x2b7c08189568547) (w 0x38a081c5430c0e 0x4c182c3990012 0x12c4027c3fb009e 0x114c271818109d2))) (q (q (w 0xc460388a568613 0xb629183490059 0x275218ac51f0b5d 0xcd4569436f803e) (w 0xf34220439990fe 0x11d603786bc879b 0x127a243c0631219 0x2c413e44ad8542)) (q (w 0x146625787148163 0x14be228852510cd 0x2ada2e0c5e11001 0x5cc08c45d98aba) (w 0xe041e3802c8c03 0x188a016cb390446 0x21341158303053a 0x215233ac6070a86)))) (q (q (q (w 0x1af627184e90802 0x1b2e20183f910b9 0x15bc55746cd89d2 0x1c4644e851c8def) (w 0x22043a882e90525 0x2d0238ac7950c1e 0xb2452a88d102ce 0x1c5457784f10e66)) (q (w 0x1e2a38ac7951692 0x17ec2918789136e 0x17ac38a87971102 0x1c56297879108a2) (w 0x1a2c43b860b1255 0x5fa38bc6ad0d5e 0xe720bfc4770ed6 0x1c545a4439d8326))) (q (q (w 0x2d2238ac7830f2a 0xada3a9c795085a 0xade4f38107020a 0x1dae3a885811501) (w 0x1dac05ec4690179 0x244c09a8a550a3e 0x1e423b5c8810f2a 0x238c38a876b1346)) (q (w 0x28023b5c71506b6 0x1e2438a879107ca 0xf4c58a86f28edb 0xd6c47189c107ce) (w 0x17e43c489c90ace 0x1c543b6876b0f16 0x272c1f386f28efb 0x244c09a8a550efa))))) (q (q (q (q (w 0xd6c47187950eda 0x150427b477d8e2a 0x17541e6885c8f7b 0x1ef431388710b5a) (w 0xf9c1e986f30486 0x238c4c3832d1382 0x1df452a8a1b0356 0x1e2c3c484ed0eda)) (q (w 0x17ac48981350ed6 0x22043ca87530f0a 0x21721e6c71506b6 0xf9e4aa89530aa6) (w 0x1b2c399816b0de5 0x255427184e90972 0x13a41e983668c4f 0x113c037835b11c6))) (q (q (w 0x1e1c00f87850e2a 0x1b2a1e6c795079a 0x1c5627184e9095e 0xf323a9c6150d95) (w 0x1d4c273476b890a 0x12c436644e78c8e 0xe661cc879709ce 0x139e25f8b4f0e65)) (q (w 0x171423146cd81f2 0x17142fd475394f2 0x163c291834b005a 0xb62f5878308a6) (w 0x238c4ad87150de5 0x113c318802d06b6 0x113c4cb8970805b 0x1d3a38ac78b079a)))) (q (q (q (w 0x177c399474f889e 0x1e423b6c2d305d6 0x1c56227871507ce 0x1af21f3c44f07cd) (w 0x1af622981ab0202 0x1e1435e83350f05 0x1c543c489b70f22 0x150c29e46bd8f16)) (q (w 0x1c560a586028a7b 0x1e2a3bec4790799 0x1ef6196834b1322 0xba4324821d0601) (w 0x1e1a426c5c30bce 0x1cbc3c2485588f2 0x20845a786f290c3 0x192c40e82e50e66))) (q (q (w 0x179c07c88610916 0x1e1442686830b86 0x1e4a172c7510f26 0x3cc481477d8efa) (w 0x1ccc03780f38de6 0x228459f87830daa 0x1e4c3a8877d0f0e 0x1bc3c780f2903b)) (q (w 0x2cfc3c183010e66 0xba415a87931142 0x21543a8881d0d06 0x1e143c983cd05ca) (w 0x50c019830e81e7 0x1b2c03e83ab0612 0x158432584b110ba 0x186c3a888c9048a))))))) (q (q (q (q (q (q (w 0x256a019c5e7079a 0x1bcc184878311c6 0x163c2c38033047a 0xce2f3844705fe) (w 0x289a122c26b0b49 0x1e143c6877f11c6 0x1e0c03783cd0f12 0x1df43c380330a46)) (q (w 0x139c32640338f26 0xcc11c85890de6 0x1e1c3c280f905fe 0x1b3437940338efa) (w 0xf243c185f90732 0x19342e185d31592 0xcc34185890c92 0x3cc3c286310ea2))) (q (q (w 0x1df43c387930bce 0xad6127849e8067 0x1e0a172c0f9169d 0x16c03780ab0812) (w 0xe660618114861f 0x1ec18783c98286 0x18dc39982e50de6 0x1d4417982f705d6)) (q (w 0x1e1c079878501f2 0xc243c140f38efa 0x3cc019878b066a 0x1e4c3c2877d0f0e) (w 0x114c10940338b1e 0x174c26e831481e7 0x118c2be88090ea6 0x3cc3c183350f16)))) (q (q (q (w 0x1e4c3c285e70ea2 0x502187c0330f22 0xf14267820108ca 0xc5450e89d70b52) (w 0x1aec404851f0cd6 0xf3430d87510afa 0x237c37943158f0e 0x20da1e2c0f90816)) (q (w 0xc3c3c380f91486 0x2322223c7930f0a 0x16bc42e85850bb2 0x185c30a87ef08ce) (w 0x14941e284470ea2 0xc543c583350f06 0xcc3c8830f0f0e 0x6b2019c7930f0a))) (q (q (w 0x1d3c42a41ad8996 0xce3c983cd0066 0xcc389876b0f25 0xc3e11a8b028067) (w 0xc5616b82dd0cb9 0xd2c3c188e311c1 0x1c5c28243c5865a 0x118e3418712888f)) (q (w 0x19a4342823b0d05 0x145402b88c088cb 0x79415a40578a26 0xb4c31c827d0502) (w 0x1df41f3878688cf 0xb43c843e78f26 0x1df43c386bd07ce 0xb63c980330f2e))))) (q (q (q (q (w 0x31c06a826b06c5 0x1bc550831b0b4a 0x128c3c6877f0f12 0xf3401687850e5e) (w 0xce3c980330f2e 0x1e4c0198a5b0f05 0xb43c2872f0916 0x3b4016c77d0f0e)) (q (w 0x20243b180768067 0x175432540778ea2 0xf9e23c879484d7 0xc02251c8550f29) (w 0x17cc3cb82850eda 0x1bca267c02d0f16 0x133c11582431112 0x286c1f344cf8f16))) (q (q (w 0x2d743c3847b0e26 0xcc3c28797096e 0x59c231830287cf 0xa1439980f1022e) (w 0x24c32681d305d6 0x1dc3c1806f07ce 0x17bc26788090afa 0xb42f987510f2e)) (q (w 0x1962019c0330f0a 0x1e1203bc06700c6 0x2a5442e43e781da 0xa1417c446387e2) (w 0x105c24f827e899f 0x27dc3c444dd8b7a 0x2172273c78b065a 0x277a282c4c30992)))) (q (q (q (w 0xc441894513896e 0x141403e83ff064e 0x27c43cb87bd0886 0x5dc38987330de6) (w 0x1e243a8817302da 0x2812189cb49083e 0x24e409180e50f1e 0xc9e03e83ff0282)) (q (w 0x48c31c878f122d 0xfd4048815f02ca 0x2954399832710ba 0x5cc0b686f30e26) (w 0x1d44189843902ee 0x107c2e385d50b1e 0x253a0afcb49083a 0x38c42e807300f2))) (q (q (w 0x29543998107064e 0x1d440b9816d0e26 0x107c2e385d50b1e 0x57c0bb86f3083a) (w 0x93c148415f9692 0x47410586330d1a 0x134c24d887d0b32 0x171c2ea862d0a82)) (q (w 0xc4c1de81848627 0x19cc34f89e50562 0x79401486b51506 0x1dfc42e8563075a) (w 0x4d420e858f0f1a 0x18b45a4846b08ee 0x2bb43cb82c90baa 0x61630d85c71226)))))) (q (q (q (q (q (w 0x214c37983270e65 0x17542c78751119e 0x1e5c5a482c9083e 0x171c0af891315da) (w 0x18e4267415f830a 0x126c43e87330456 0x6142af815f09a6 0x18b457687970ea2)) (q (w 0xf3448982c90baa 0x18a20afc5c70c36 0x3c408980d114aa 0x189c544850d0e66) (w 0x171c0af8787089a 0x57e2c78b490baa 0x2554508894710b9 0x214a0c2cb49089a))) (q (q (w 0xc4e3cb82b18936 0x2c92163c2c71525 0x1ec41f18447092e 0x1e343bf89f10f2e) (w 0x2d242c7835b085a 0x6143c3878b09da 0xb1c5ae43e38f12 0x17bc48788a70c6e)) (q (w 0x5fc2b387b10f2e 0xf8c399816d08d6 0x1e343bf878b09da 0x1e241ad842d0ea2) (w 0x2d240c287870b1e 0xf643df86b682ff 0x11dc3c6877f09b6 0x6143c3816d08d6)))) (q (q (q (w 0xa0401c899287c7 0x3c416981170226 0x122c24c89ab06fe 0x1dfc23b846b07c6) (w 0x5b40bf85f10f1a 0x1e5c0c287871692 0xf8e0c287870562 0x5040ae81231619)) (q (w 0x11ec3898a5500fa 0x29fc37983ff0ea2 0x14140c287870916 0x24442e415d9692) (w 0x48c4a68163064e 0x8f43c786390c26 0x112c082858f0ea2 0x57c0bf85f102ba))) (q (q (w 0x270c0bb86f314aa 0x6143c381730e26 0x2461f187331692 0x270c04887ad1409) (w 0x5cc0bb87130de6 0x41407181850f0e 0x17c40ae844b020e 0xf8c399815f02fe)) (q (w 0x125c45440919692 0x96437988cf00ba 0x30c06888d114aa 0x11dc23581170226) (w 0x41407180170122 0x57422580e7020e 0xf8c39989f10f2e 0x1e1c0af878d0efe))))) (q (q (q (q (w 0x2d240bf85f1030a 0x5e5a4817f0696 0x1765a4834b09cd 0x24600b80330f21) (w 0x1802082c1850f0d 0x270c489415d91a2 0x217450d891282bf 0x270c429873282ff)) (q (w 0x11ec3898a1b10ba 0x41400b87911692 0x57c5a441858122 0x2440c2849b0e66) (w 0x5c3c8817f020a 0x160c5ac4091820a 0x172431c896082bf 0x29cc190855b0b86))) (q (q (w 0x5c3c88751057a 0x1741e880971226 0x5c3c8809107e6 0x27243c5405d820a) (w 0x1e2402e85670afe 0x17600b87910122 0x1e44048815f0625 0x1ccc0828b49002e)) (q (w 0xac4399401780ba 0x5c26384c90f2e 0x5e04881051692 0x1762c184c716b1) (w 0xd7a048cb290c7d 0x125c1ea863b076e 0xd9c01d8344820b 0x17bc049415f86be)))) (q (q (q (w 0x61612183ea82ff 0x217212cc1ed09fd 0x11ba15ec4af096a 0x1a0c473431390ee) (w 0x276211cc2390f1e 0x89445343278c2a 0xa4e307864b0526 0x11221dbc3d51415)) (q (w 0x150c51e4225844a 0x198c44b43d18f12 0xc421f1c31b0a86 0x68c512431187fe) (w 0x4521f5c1c30b36 0x29d437943f3926a 0x10ac1cd8324883f 0x10e607186e2864b))) (q (q (w 0x10e2223c0150ee5 0x1c6a237c0df01c2 0x126e3f28499890a 0x1e4a267c4850e4d) (w 0xcb447a43e787ce 0x1dcc2be81870eca 0x177c3b44187802a 0x139a0c3c18709cf)) (q (w 0xb4c0c386d102f6 0x62c00680070022 0x543b982eb0e62 0x2a1a00ac63716ca) (w 0x61e31784db08da 0x1a2c4c984150855 0x252a0c5c6ad0d62 0x58a273c833042a))))))))) (q (q (q (q (q (q (q (q (w 0x2c6422345058246 0x157e2f08b4a8ab7 0x24ba2c2c5e114f1 0x12c427145a98506) (w 0x4a617181288bb3 0x2d82084c41d0211 0x17c415b44cd899a 0x118e1fd8462856f)) (q (w 0x23ba300c5330cd9 0xc2c26e4627888e 0x137606b87948617 0x2942317c6151635) (w 0x86428a46339012 0x8662f685d31192 0x75e0eb84910b7d 0xa9c57e81ef1115))) (q (q (w 0x12e456782b683df 0x124654a844d0a1a 0x198e20083f707b5 0x264a334c01f0fb1) (w 0x19ae08c811701ea 0x18c330899303b9 0x6fa031c66b00ce 0xa2c04540679476)) (q (w 0x77603e83108117 0xa2e1fc84030eed 0xed41a086af0b49 0x9fc48384330356) (w 0x164c12484130f32 0x3e43e5801f0fa6 0xa0c425431181ae 0xc443c182d30683)))) (q (q (q (w 0x121438c80ed0fa2 0x4522c9c01f0fa6 0xfca335c06501aa 0x1d64355834111f6) (w 0x3f4233466d8506 0x1d642c9866b0cda 0x1e0c07c87990f96 0x3f607687d10622)) (q (w 0x3f607e885b0e71 0x138a233c4850e31 0xed43b845938972 0xecc1d8894a8cdb) (w 0x9f44bd82608ce7 0x19ac330469f8492 0x1aee2c488c88d5f 0x200a35ec3b91005))) (q (q (w 0x13a2365c825136e 0x2da440146cd8806 0xd1238bc8810dc7 0x164c3a5418b8316) (w 0x1e54124827f01e2 0xcd43f2844f0b52 0x230c3ca43458356 0x27ea398c1ab0b52)) (q (w 0x230c3a9c3cd1102 0xd143e984530356 0xa0c34e86ca8ec7 0x9fc3a58249079a) (w 0x1f940d587790202 0x1d8c2f3882d0e62 0x146444d850c8203 0x3c43f2874b0bd6))))) (q (q (q (q (w 0x114c08080e701f2 0x23a2080c3450fa6 0x114c50f87530b1a 0xd16080880f0bd2) (w 0x203c2f486e30ea5 0x4061a287d30202 0xc0c494869b04cd 0x1cac32982678682)) (q (w 0xa0c55080c301a2 0x1f9438b86e3079a 0xd143e98101089e 0xd160d588408203) (w 0x20a219ec07b0679 0x146608083cd81da 0x11522c6c8e50f29 0x10b445e87530a46))) (q (q (w 0x17a42c6825b0a32 0xb821e6c3cd101e 0x2acc14086570a72 0x19ac27681ab051e) (w 0x6c407c84950926 0x3e440188370826 0xf3428c87f50f76 0x222c588887a851f)) (q (w 0x1cac23d87f485c3 0x124e16f86da879b 0x125644b839f1329 0xc0c3f783e30fc1) (w 0x178c3ae82c11252 0xd6c22b8b690f0a 0x1f9416780308a33 0xc65b487850a32)))) (q (q (q (w 0xa0c5b482070f09 0x115c5b487850fca 0xc424c42cf86b6 0x1e1422b82cf0506) (w 0x99a018c35b16d2 0x99e16085e30506 0x28e404f8b6d046d 0x70c0e0827f03ce)) (q (w 0x7ec34a80630352 0xebc35b837f0cb2 0x12042388a0111c2 0x1f743ce86a30fca) (w 0x354061806f0636 0x1c6c06b8785018e 0x2564500423781a2 0x2da43c280010fae))) (q (q (w 0x264c50340318062 0xc611b8030859f 0x80610083a90ac9 0x8de2a887af15f9) (w 0x2a6224cc5f30059 0x30c06888d114aa 0x1e5400b858f147a 0x23440d484948a33)) (q (w 0x165c539843f1242 0x28041eb85190a82 0x1e5400b87830f1a 0x12dc2318a60892b) (w 0x17cc1f384790f0e 0x199c0b587328a33 0xd6c23c878707da 0xecc34386bf07a6)))))) (q (q (q (q (q (w 0x1dfc3c68a130b3e 0x11c424085f307ce 0xece24a802d0a86 0x1974399848b05b1) (w 0x2714231866709c2 0x1e1c28c844d0f2e 0x8bc119848508f2 0xf9c3c5878d0766)) (q (w 0xb6624a802d0be6 0xb3c275803513a1 0xf4447084f707ae 0x1e0c29688e31382) (w 0x150c2c7877f05b2 0x12541e285f101da 0x1e2c01685f307ce 0x45c01f82ce806b))) (q (q (w 0xf4403788e107ae 0x1dfc3c188e31382 0xd424a802d01da 0x1efc56f86b6859f) (w 0x199c3cb87330c0e 0x11e43c3851908c6 0x17cc1f3877f0f1a 0xd4167802d08e2)) (q (w 0x12543c585430902 0x150c2528a12805b 0x12dc3b6864c806b 0x1db43ad8afa859f) (w 0x11e43c382cf0f0a 0x14f43cb80350ace 0xca016c495005a 0x3bc4c940358c62)))) (q (q (q (w 0x1adc03b8119022e 0x11dc1db89ed06fe 0x102c4bf407788d6 0x57452a40ef8486) (w 0xa1439986850592 0x1e5c3a8806f0562 0x126400b8783006a 0x142201ac7870946)) (q (w 0x10442dc827f1362 0xb43c4415d8b7a 0x229201ac0350f22 0x6ac52442cf8cda) (w 0x1de0b6807685b3 0xd2043cb57010d 0x107c38943b389ca 0x156450d8567030a))) (q (q (w 0x20cc2db87950c86 0x1ccc16f80f10db6 0xecc24584b9057a 0xb3a0c2c033006a) (w 0x210c27383950832 0x267c21984371296 0x250c39984e50916 0x1e145a480f90f2a)) (q (w 0x163c3bf878d030a 0xd9a0c2c033006a 0x1034379806b11c6 0xd43c1818507a6) (w 0x126451f83e6830b 0x12e41f342bd806a 0xaf424588350e66 0xd40c280170f2a))))) (q (q (q (q (w 0x2a1200bc0330932 0x1ac481403381ea 0x1ae1c58326806b 0x1e2400b802d0f21) (w 0xb61e58050802f 0xc02028c2c305f9 0x1fba0c2c2fd0566 0xace16185e51252)) (q (w 0x1cea033c1a500cd 0xaf616982eb0db6 0x1f6a167c4bb135d 0x242c17a43278bbe) (w 0x5a1d9c22b0486 0x235447e43c58d02 0xc9c39d43cb8492 0x235c1738b530436))) (q (q (w 0x18ac16686110ab2 0xb4c161875d10ea 0xc43e182c305fe 0x86c0ef87ee8437) (w 0x77e00b875d0fb2 0x86e20385210c65 0x1f64166c0310f85 0xf461618016864f)) (q (w 0xf9e25884bb0d49 0x1b2189c3df0625 0x8f417f406d8cb2 0x18543254419857e) (w 0x7ec213441f8bda 0x5cc1898b07019a 0x113404340cd80de 0xf6a043c5f10696)))) (q (q (q (w 0x1412189c4c90986 0x10ce3c7823d0c72 0xa3a15ac2510569 0x231221bc01f08f2) (w 0xc0c17e89290d36 0xb0426744638bfe 0x1f242ef8738892b 0x18e416985e30bfa)) (q (w 0x126614188ad030a 0x128e3f585df0e79 0x11e425dc28f0fc9 0xc0a251c4a3099f) (w 0x128a159c2c30566 0x18e416985e30bfa 0xa0c15988ad030a 0x126443c845308a2))) (q (q (w 0x2d4413641858506 0x614008800711ee 0x1f820c2c5e30506 0x11443f8826d886e) (w 0x178c231449988a6 0x260c41284950506 0x1f3c00b82830932 0x1cba0c2c017030a)) (q (w 0x1f3c231c453132e 0xd2c2e289d0892b 0x148c1bc8a1f0933 0x3da251c5eb08a6) (w 0x290427184e9095e 0x1254273c7e101ef 0x1aa24ac7cf08a6 0x24dc43145098982))))))) (q (q (q (q (q (q (w 0x9fc3a380e70996 0x17ac12481ab02a6 0x14f603486908a33 0x2a940f881c10a9a) (w 0x6ac560843b06f6 0x65c4098519104e 0xde424c8a5e8a33 0x1ffc28c880b0a46)) (q (w 0x9b224cc26d0bd6 0x1f3c3f8849908a2 0xf2a136c185092a 0x11e425d8495803e) (w 0x2a9429e4499830a 0x70429881eb0a9a 0x65c560837b0876 0x170c4c041eb8356))) (q (q (w 0x7ac4df437b8b92 0x1bfc0c4873e8a33 0xf6a0c4c243160a 0x6242d883fd1202) (w 0x170c32584c10996 0x14942fd85c7107e 0x62621884510bd6 0x54c07385110e7d)) (q (w 0x2b0412481ab04fe 0x146413881890a82 0x11442fd85c70a5e 0x14bc4c585eb0a4a) (w 0x11442fd85c50092 0x61424c85eb0a4a 0x2b6c3e3418984da 0x61424cc24901ae)))) (q (q (q (w 0x1fa20c4c1890a23 0x1f1a28cc0d70772 0x3cc28c45258772 0x14440c2826d0312) (w 0x62600087d6830b 0x124136c5c514bd 0x3c4518404988a2 0x3c40fa87468a23)) (q (w 0x21143f084471462 0x21ec08681c08a7b 0xb5c07580f5085e 0x10be0d588b31462) (w 0x14f441381eb0ffd 0x7ae405825b050a 0x3da29ec4b31161 0x6140f540f7889a))) (q (q (w 0x3c40b6811283d7 0x1f844f880d70e8e 0x1f822b2c989003e 0x1fc407b858d81da) (w 0x1f3c0c288230aca 0x124453d874681ef 0x209c22380ed0fc2 0x1596226858c8923)) (q (w 0x9f4045820d15ad 0xef4157459784fe 0x7ec2dec69910ee 0x10ac1cd80270b2e) (w 0x7b412e824908f6 0x44c0b985968b8f 0x11ec0e8883a8b93 0x1044225848b077a))))) (q (q (q (q (w 0xd2c2e480e70b8e 0x20f43f0825d0be2 0x204c30d801f11d2 0x72a0e8c2490f66) (w 0x7444c441cb84b6 0x3dc41384910fe2 0x61441187cf03d6 0x746595865081ef)) (q (w 0x216413f820d1571 0x17bc28441eb8492 0x1246245883484bb 0x614284c0ed1045) (w 0x208c2b287cf09ce 0x208a273c7cf030a 0x5a2b2c1850b1a 0x1fc407b858d8002))) (q (q (w 0x3de2b2842d09ce 0x1c6a273c0ed0fcd 0x12bc51f456581da 0x1cec5a786fa8b8f) (w 0xce444145c981da 0x179e3bd80168673 0x8ec3f7868312d1 0x18ce00f87d68bfb)) (q (w 0x27fc22483cf122d 0x131456e43cf83a6 0x190e22789548893 0x107a329c1010fe9) (w 0x2da43e1441f8962 0x2da438f46838fb2 0x2da43ea46878e32 0x2da439c4695900a)))) (q (q (q (w 0x15fc1a885168d33 0xa0c2f18aea8a2f 0x1b2e24088828d7f 0x1bce2f4851f1179) (w 0x1c4e14185e31209 0x2a84061826713f1 0x1f9c38985230faa 0x1c5e07c81d88e27)) (q (w 0x45403486930e19 0x122c38b87d508a6 0x35c21b872f0fee 0x1c4c00b87e701f2) (w 0x1a5400b85a90e27 0x5c25487128e5f 0x12439787f70d2a 0x132c15b40498e26))) (q (q (w 0xce648e8338856f 0x2ec13e82b50501 0x12a62c38a6c856b 0x12b605d82a70959) (w 0x1aae36a88af0d55 0x1b5606580dd0959 0x23e04782ef02c5 0x23c09e807b06d1)) (q (w 0xbbe33582b482c7 0xc12389c0f913f9 0xc43ec4305801e 0xc1600983048063) (w 0x1b36366895513a6 0x2d4a35fc6bf002d 0x228c463472f8c22 0x1ea40d047318a2a)))))) (q (q (q (q (q (w 0x87428a88490bb6 0x1c7416082f91146 0xb9c0e98283090a 0x2a3c02489430e7a) (w 0x11542918633051e 0x5c2f4842d0d7e 0x27fc1c0895e8e67 0xd3c398896d0446)) (q (w 0x176c0c684f88447 0x20c421c822309d6 0x1a04443892903c6 0x150c242871d088e) (w 0x148c54787330fd2 0x10b422a8633051e 0xa0c35f85e30bd2 0x88e00b86f30fe2))) (q (q (w 0x24a4410895b0df9 0xc6c22382830bc6 0x88c3eb84510f8a 0xb0437987f10d7e) (w 0x1156435834f802e 0x14418187550e79 0x194c161811902ce 0x280c38e806f08aa)) (q (w 0x1bcc2238283069e 0x1f5c22887c5002e 0x1463f486bf0446 0x24a4169869b04d1) (w 0x1c7c16083410606 0x16a43ec80f9090a 0x1692111c2830bc6 0xcdc13386590e46)))) (q (q (q (w 0x30c06a80c7065e 0x2ec0378aa106c6 0x81c32982230636 0x88e00b80510506) (w 0x99c35580c307e5 0x88c07e87190092 0x114c14186f3088e 0x3e400b80510d7e)) (q (w 0xa0c1038653090a 0x16a42298327002e 0x14635f801700a2 0x106c000c0170002) (w 0xd6c02884d10d7e 0x12ec22887d281fb 0x88e5478016840f 0x1522028c47900a1))) (q (q (w 0x264c2fa42678ade 0x9a605d8343148e 0x144103801f0001 0x2be2000c6bf01fa) (w 0x14042ad80518bc2 0x2161c04901fb 0xd3e22883378932 0x220dc9010001)) (q (w 0xd3e1a78455892a 0x7c1a7835b0d05 0x5b447f44998002 0x22ec22c844a8ab7) (w 0x145c2bf82a30626 0x286c4e183db123e 0x113c2f4871f0e7e 0x156c5b4851f0932))))) (q (q (q (q (w 0xa8e000834f08f6 0xa8c189cb690fd1 0x1264227834f0002 0x18e41e780bc8547) (w 0x111c318878f05fe 0x156c39f82a30592 0xb242fc89ef0002 0x5dc34386ff15fe)) (q (w 0x2da41ad85e102e6 0x464000855b069e 0x41a780d700de 0xa8e5b487fe817b) (w 0xd3c00080bd0625 0x1cfa05ec499089e 0x2f4161434f93e2 0x8cc0c78976817b))) (q (q (w 0x7ec0b985bc8587 0x35c05d81d90232 0xc7418c82c300de 0x2da43fd883d1346) (w 0x5ce30d8001066e 0xb0e05e85e114bd 0xb0c0b982a30f9d 0x2f42c280010092)) (q (w 0x2f42c2844700a2 0x1fa45b487c480a3 0xb0e53d869882e7 0xb0c18cca7b0e7d) (w 0x422a81730b26 0x3f40248051017a 0x1262f080bd14be 0x148c2f4837913a1)))) (q (q (q (w 0x11e448887d680a3 0x144196834b0976 0x11e43eb40518092 0x1461368050817b) (w 0xbfa07ecabf0fb1 0x10d414e8a4b044a 0x3f407c8413107a 0x128c02481010002)) (q (w 0xd241ad81850b1e 0x17142f4837913a2 0x3f6291805114be 0xd6c0c2858f0611) (w 0x1fa2028c05101fa 0x144103845308f2 0x14620d835b0092 0x12402886e30fa5))) (q (q (w 0x1f1a07ec4790002 0x6142c788dd0f02 0x12432980510002 0x3c42c9873e8093) (w 0x113c0008b6903b2 0x35c024805102e6 0x14419380fd0002 0x3f600087170093)) (q (w 0x2103c40309c9 0x3f402480510622 0x1eac59d86888003 0x12612480bb04be) (w 0x14639f84b90fb1 0xa3a07ec3b50c05 0x24c2112c01f090a 0x130c095426d8bd6)))))))) (q (q (q (q (q (q (q (w 0x158c315412b883a 0xc2616080168587 0x5a18ec2830ff9 0xe143d342838506) (w 0xd2630b878e866f 0xb0412982e312cd 0xde619883c085c7 0xa74160883d002d)) (q (w 0xc041608284870b 0x3c401a428585fe 0xa5e29082968583 0xbf618086a105f9) (w 0x16ec2dc84f311f9 0x28bc27c43c181ae 0x1b7c04843cf8a8e 0x2461ea84d30d16))) (q (q (w 0x5a20dc4cb0d51 0x83c10b425584aa 0x85e1658016841f 0x5a0cfc19f002d) (w 0x9bc00b42bf857e 0x39612d80e484df 0x5a070c0e1002d 0x178c00b40df81be)) (q (w 0x10d62f280168597 0x5a129c253002d 0x30400b42b98572 0x115643280168183) (w 0x5a24cc665002d 0x55400b44a38fbe 0x130e43a801682ab 0x5a1b0c361002d)))) (q (q (q (w 0x231400b44d3953a 0x2e605c801689e7 0x234228bc25b1199 0xda400b451f84b6) (w 0x148e12d892686d3 0x5a2c2c6a3002d 0xaec00b45bd94fa 0x171634e80168577)) (q (w 0x13722d4c5a9002d 0x11bc00b425b84b6 0xd061a0801688df 0x5a159c2b3002d) (w 0x1aac00b44198832 0x58e0b1801689bb 0x5a0c4c189002d 0xc7400b45db917a))) (q (q (w 0x5e1718016863b 0x7600e801b11f1 0xb8e3f18b3d1055 0x178e0c0872f0c51) (w 0x14522f2c0f50f99 0x122c31d856702ea 0x251c1fd88d709ca 0x11a431585630576)) (q (w 0x130c30285cb07a2 0x12f41f884e482eb 0xb1c0ff82f116a6 0x26dc3ed817503a6) (w 0x139c0ef87e10cd2 0x115431586110c26 0x1d741e583d10986 0x115c09685e282eb))))) (q (q (q (q (w 0x13fa096c43507a2 0x1f0c334831b11aa 0x15042f98175025a 0x2c742b241df8c56) (w 0x4b40ef829d0592 0xce2096c5f302ea 0x150c56f8471137a 0x12fc31341758c0e)) (q (w 0x180a0efc0e70e26 0x181c31e88330776 0x9a4210817883ff 0xdfc33c862303da) (w 0x2a0c2d286b30a92 0x120423884850c0e 0xaee16b82dd05be 0x1f7415d88d315bd))) (q (q (w 0x15a15dc6070f3a 0x100427485d31616 0x1f6c00b85d10ace 0x1fbc11f894b0d4a) (w 0x12f4259823b0766 0x1b7455182ff0916 0x134418482bb0fc2 0x12142b2875d0be6)) (q (w 0x1cec169812d0976 0x28cc232405785be 0x12142b2875d0be6 0x29da15dc12d0976) (w 0x188418687ab084a 0x5d42b78adf0a16 0x1a3c33682bb0fc2 0x1cec02b81ef155e)))) (q (q (q (w 0x1f7416f82dd05ae 0x12ec24086070f3a 0x16ec36d4057825a 0x10a43ec854309ee) (w 0x3c42f286ae82eb 0x129c1bf817513ca 0x134402b81ff1066 0x12ec238879d0902)) (q (w 0x1f820bac7dd025a 0x20cc24581751546 0x4b425d85f300ae 0x19cc336836480af) (w 0xaee0fd811482eb 0x1c4c04c845710d1 0x139c2f9809981ce 0x12ec242856500ae))) (q (q (w 0x299c3f042f1825a 0x198417f837f1012 0x7940f4866b002a 0x9f404582510cba) (w 0x6943ed82f110b2 0x1d743ee81a90356 0xa7402b84e70f3a 0x1214310848108e2)) (q (w 0xa0219cc12d0976 0x12142b283390132 0x139c09684bb0be6 0x12142b2409980ae) (w 0x15443ec43398612 0x2144311866b056a 0x12ec3ee809905e2 0x19dc3534099825a)))))) (q (q (q (q (q (w 0x196408a811305aa 0x19ac20b84250616 0x1a3c14680b485e3 0x16fc18686611326) (w 0x188c4ab854b05e2 0x2bd205ac66b090a 0x2d4302861d135a 0x9cc3ed88090fc2)) (q (w 0x1f740d481ab041a 0x8ac169879d0eba 0x6764ab819c816b 0x1b7430b89670b91) (w 0x184287428d8fde 0x1f840ce81c30cfe 0x16dc1288623051a 0x19ac05a827f048e))) (q (q (w 0x159418482ff0456 0x1e743ae84d1090a 0x15c273812d0976 0x16fa05ac09905a6) (w 0x18240be830d084a 0x9fc24f81a90356 0x374065825f0876 0x1f7405a82490f56)) (q (w 0x2d609684bb0f3a 0x654185861f14ed 0x1a241dc887b0d72 0x6760d582a70daa) (w 0x25cc3e1836b0431 0x159c4bb84e90c92 0x166c0f281ed07a6 0x1214310865d0b3e)))) (q (q (q (w 0xa2409684bb0fba 0x20243f085ed0456 0xb4c14e82ff0eba 0x67402b84e70132) (w 0x68c0d5820d0fb6 0xa2409684bb0fba 0x135a0cec099016a 0x6fc03081ed0a1e)) (q (w 0x94433584850386 0x8ac0ce827f0492 0x2d414e828905fe 0xb4c09684bb0f3a) (w 0x106448540b58132 0x9e42c781df0386 0xb4c17f822b016a 0x2d602b84e70132))) (q (q (w 0x67640483b30fb5 0x1d7417f80b50fc2 0x264169805709ce 0x15e09684bb0672) (w 0x126c2f983850395 0x4b404c82d300ae 0x37444f826480af 0x2d622e86028133)) (q (w 0x99206ec45d0e29 0x34449f412d831e 0x72e0b38b06837f 0x92413f854d03c1) (w 0x7860698ae283bf 0xa0c46a88e90505 0x22cc16b81de841b 0x2720cac195031e))))) (q (q (q (q (w 0x166c22e8289138e 0x252c4cd8afd15be 0x13a04ec6070722 0x1b041f6404f87e2) (w 0x20a40c1862a83bf 0x6d432842198eea 0x1754221858716aa 0x6d61a585f10882)) (q (w 0x23e0b1808f0571 0x14320b1c4b114d1 0x191a123c44d080e 0x9962f786150982) (w 0x2cba146c01f051d 0xf5c1f0899512c6 0x2782147c415082e 0x21ca15cc32d0a06))) (q (q (w 0x252428542f18356 0x1ca2185c2f105a6 0x276c50443398aca 0x9fa0eac1d50e12) (w 0xbea1b5c1a901fe 0x299434242fb831e 0x2bdc3ec42fd85fa 0x85445943918fb6)) (q (w 0x265449142158422 0x5b4262873a8767 0x101409884db0d4a 0xc02098c48b07a6) (w 0x622180c5f31466 0x1632180c30109a2 0xc0618082bd0492 0x1c6c02d8167022d)))) (q (q (q (w 0x2d3c37d82850156 0xf9c39d87130752 0x16b42f9864d097e 0x13e2180c3010fae) (w 0x1c4c15a87d9165a 0xaf417581e50b76 0x1f7418082d3002a 0x136a15ec5ad0a82)) (q (w 0xf4c20586fb02ee 0x283c37d41778916 0x122c0bb87c30262 0x1f5c20083e68263) (w 0x622098c64d0262 0x2d3c37d840d146a 0xb4c175873b0e26 0x1d740ce41318262))) (q (q (w 0x5dc09882bc82ef 0x1f6c4e487d88263 0x1f8409885670afa 0x5de01881848263) (w 0x1f8a098c1310fc6 0xf2c0bb818900ae 0xee01d866082ef 0x62610b819f04dd)) (q (w 0x2aba0cec04f09bd 0x50a0cfcafd0a96 0xc0603c82bd81c2 0x113c136810906b1) (w 0x129c1bf41098bd6 0x81426c426d8942 0x2bc3824205938e 0xe2c08440af8762))))))) (q (q (q (q (q (w 0xf442c41098002 0x184c00b403d9166 0x7c60f88258802f 0x1ab42d9809102bd) (w 0x285c345891509ee 0x155c36c409188ee 0x13dc199815f8aaa 0x4141ea85b306be)) (q (w 0xe82048c4770122 0x672082c367075e 0x67622684b70bb2 0x1be212cc29d0f55) (w 0x165a0b8cb4d02e2 0x21ec5a0826102ce 0x2232199c24901e2 0x11344aa8a41128e))) (q (q (w 0xd6425b84de86b3 0xd621c5c44d080e 0x1f9a0cec38b033a 0x8321acc19d003e) (w 0x157c5a588a1003e 0xe2e00f8056841b 0x6760ce8359041a 0xd32106c44d128d)) (q (w 0xdd21a6c44d12aa 0x12c195800b00ea 0xd341f8834713a6 0x141c9400b889a) (w 0xfc4194850d0016 0x674318820d069a 0x2e1c58005889a 0x114c2de80050929)))) (q (q (q (w 0x16002800b1696 0x200422784b509c5 0xeca005c9010cd2 0xf040cd811f0042) (w 0x6dc45940218636 0xf4c2a082d30b3e 0x139431587ff1642 0xa740198021135e)) (q (w 0xe04124826110f6 0xe2c1d684b501ae 0x118453b40218016 0xf0427b8423060e) (w 0x1c6453985410f8e 0x186c3e583ad09a2 0x982019c0050042 0xcc06b82490272))) (q (q (w 0xdc00e83868097 0xa7c02581190dea 0x7b44f887d50066 0xccc130887b0e72) (w 0x1f2c124861b0176 0x8406b800b0716 0x28cc17e400b800a 0x163c00f8176803b)) (q (w 0x29a425787a28043 0x5ac39487091436 0x8400588ff02ce 0x12dc31b88f28067) (w 0xcc00e8748806f 0x2da4331401d8eea 0x614227864309d2 0x762c78021003a))))) (q (q (w 0x8639c89650e7d 0xce3e58b370ff5 0x18ac2a080210666 0xa7406b80050c36) (w 0x28cc1814021907a 0x18ac27285a30097 0x20f414e80210972 0x741c5801d0be6)) (q (w 0x17ac29485fa803b 0x8622780010bc2 0x60c025c1f90095 0x186c28980370432) (w 0x2e005801d088e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(2,16980385993),(4,119860593524869),(5,77078356169950323996033077),(7,119860593524871),(9,119860593524883),(10,140200551743609),(11,1139513520733528116),(14,139104395993141),(15,2072663),(16,9335174029560744960200),(20,1837526928593633346),(22,126457260597391),(23,6936718951975306297477),(24,14362001481),(25,1638507),(26,40134254968849),(27,9408979012007083999394),(29,15089756444153048276996),(30,4161183751),(36,4612163432977130758190),(37,1117023012333658165),(39,1080987620258488521),(40,1013432518416449566),(42,9076798002144061571207),(43,123709420413014),(44,77077913371529712034717846),(46,1148557009375387855),(49,224855027367968),(51,3355828260),(53,9408947495057036656859),(54,172882219891435472146994504627448142938116),(59,477434891714707487),(66,2550308869),(67,71939646596775861007605961),(69,4094124054),(71,5172564143275981133106339327909940),(72,95044010352479973475652918325824609828135857417453589),(73,9408947495606255190178),(74,6862963503626974257287),(76,4026966021),(78,38388006967750141965844546),(80,1148550411634589886),(81,5030552625516973389041000359534712),(87,508967237408383021),(88,38085074302351513441517590),(89,62129789599789),(90,262472306053440095837630251038),(91,65893393982525407459713164),(92,1112492474402644020),(93,67),(94,123159664631894),(95,1148539965200294043),(96,968361341596360756),(102,4685950429613940817949),(108,454892702778236933),(110,2150173131189781265101867016527895),(111,86321663205428),(112,86321663090740),(113,80273342496881),(114,81923415244853),(116,262470492037476332791379714052),(118,991319),(119,1085478021786378375),(121,136905372737737),(123,16107044936),(126,2150173131189928875083254047719454),(128,138555177050236),(129,38388006967747942472499229),(130,454906997973221384),(132,1121520016971981000),(147,9224371949235441213587),(148,1139513522008613011),(149,1126020317795803295),(150,32988905971732),(151,1013431976446238921),(152,140202094755926),(153,123709488234655),(157,8523726907),(167,1819512526996881452),(169,3355754527),(170,9408979020801566326836),(172,12617908287),(174,9076798001586788524070),(175,2515296122367639844615600843431942),(177,1148550411231912081),(183,711654512695975969),(184,900799095143374868),(185,123158724870197),(186,572025877454987272),(189,9408924972110828986569),(190,1842008535035191302),(191,9408924967162288111778),(192,15101264079),(194,16711024712),(195,20771337609746077662833545067477958688),(196,73751042816591677388529716),(197,2150187983749874438617122910781446),(202,4685950412570168180773),(207,2576175538829648954083985150394414),(208,11544076420),(214,77078097884002593556127901),(215,6912614447),(216,6912925703),(217,7584178224),(218,77077544396112542662516937),(221,5369307206),(222,572024229395554336),(223,2080612374),(226,55530236583983),(228,7181475876),(229,40134255026196),(230,68726255132717),(231,10773348927598967717892),(232,631423777755140872551546732710),(234,74959784096699728287170576),(235,2474706541639984282934696663859250),(236,4899381270),(238,7564070381167729320071),(239,118478272461930267226472464),(240,3557179397),(241,102266259734690),(245,2150190453584585937943940529537028),(247,69827377405997),(248,55529901105197),(249,11879620740),(250,1148536114828820639),(253,218257487486980),(255,21104029996758301810123584488713207838),(256,16913375373),(257,16912711777),(258,572017632728195119),(259,123709957972113),(260,563009333827764284),(263,4058562946884010631206),(265,132506252411081),(266,7449518127),(267,103915459944500),(269,9408924972110761762978),(271,139094999343124),(272,123709957120073),(273,140204444549172),(274,712733),(275,5172633493308612027649046307135638),(278,1783483730447704081),(280,434181),(283,572025878931587117),(284,6530877072654526980236),(290,2535563670041801901107178155163652),(291,1085491219684466847),(297,12550823988),(298,12013690932),(300,12684009492),(301,138546787033109),(302,1148549861811642583),(303,68723033915437),(306,140203706245335),(307,2576175538829833561149505236582446),(308,27450777632),(309,1148553159809589438),(310,123315119551120690450546719),(311,9002857882567748780084),(312,17046683701),(314,9408965508355497582782),(321,16711622708),(322,136352193970333),(325,8302016732800453058632),(326,1015895),(327,34156065487700204802588678),(329,9408979023553902657698),(330,140202833739935),(331,8892402627247341117606),(332,572019280922140745),(337,131948912123957),(340,8389042205),(342,62129655373895),(344,8523620383),(345,1139543209225240628),(346,477415648314703876),(347,77077544369090391585316996),(348,67103352950386711415283774),(349,1787965337292046340),(350,846763051004764212),(351,12684992564),(352,4899201041),(353,1139542660811817132),(355,16980222125),(357,16712114228),(358,117661166772310),(359,140203907621071),(360,56631627423797),(364,6913040429),(368,32038969428721474224758790),(369,1144050659156541560),(370,5838725137),(374,9408839379524156366998),(375,58278277382166),(376,6912786494),(378,6912606216),(381,59926940852232),(384,846763051340308532),(386,131956026753228),(388,12684861492),(389,140202631553094),(390,224307217989731),(391,7583612945),(392,109957001838645),(393,123151745359925),(394,38387305766268417840873500),(396,86869942239285),(398,1148554810351697972),(399,6778798157),(400,1139544862317985954),(402,30226171080663987229081604),(403,14362935382),(409,558504631467237396),(410,6912925769),(411,139104597442779),(412,136353804419100),(413,508963389520404559),(414,8892235962171398430856),(415,2150158273188931589491075288940550),(416,136901949628468),(417,262151),(418,6912786454),(420,1148555905568358545),(423,1148557007629615134),(425,74357129229057803783684231),(427,6912720949),(430,139094999506997),(432,1121514518205628468),(436,77075441242078467832651828),(437,3355697159),(438,8523227183),(439,139646433239127),(441,8560262142083442729029),(444,33249260492063837212188686),(445,74055598637826859120976029),(446,9408947495607328972962),(447,15053020595190753755202),(449,923326993851793540),(450,1548445),(452,932334193106534532),(454,314470623812366244741155962896),(455,986377388634980484),(456,8486466112953711771701),(460,9999400968),(462,2292162378722577750530310229311533),(464,55530236723208),(465,74357129229057803179778183),(475,436892599463444511),(476,6778429460),(478,8523595835),(479,7933005284632488460420),(482,103915527094324),(484,846763051003854856),(485,14362001461),(486,138553498763388),(487,508967237811191853),(488,16980090932),(493,119860593524836),(495,53331481927688),(497,563012082606874644),(501,609136625549358381441755774984),(503,2271892347914856037619194541916176),(505,109960826634260),(519,277331515939669825596911108140),(524,104465215660084),(525,77078097884002594227241119),(527,1148544913673773246),(528,7583596561),(531,4899209238),(535,572015433705078837),(536,12818636853),(537,67101913865684573723173006),(538,16980549684),(539,794711),(540,131951194325124),(541,6778486837),(542,1476550664),(543,6778388485),(545,999917878962077846),(547,1966243),(548,9408825870374541697174),(554,17114832948),(556,11678310551),(561,136904298799191),(562,1085468676138983581),(563,109961632784456),(567,1080950232232017972),(570,6912811044),(579,4899209223),(582,29140413980717),(584,122604070346783),(585,8523235359),(586,16980295733),(588,139099227979828),(590,37480611392548597035008028),(591,32038969451238373051219972),(593,828751402549518388),(594,495455339551694897),(596,1148544913673674942),(597,222655533981702),(598,37782842847449505079640068),(605,16913186940),(609,16980590644),(614,9408807865323961442454),(615,16913186913),(617,139102919041076),(622,1148519070922055732),(631,222108194734179),(632,1148557007630352543),(633,1112492474402897972),(634,9076901588234025877654),(637,6778798085),(638,53328394502152),(642,8191210155471250104462),(644,136355548889175),(645,7382818886),(646,1013428677844271263),(647,1751936540138848260),(648,6912647199),(649,77078356133924276428005582),(651,86864975609877),(652,15033172021),(653,9408924972109419585698),(655,10469416981),(657,131948911960085),(658,109955995050004),(663,1139547611097391305),(667,1783487581959700529),(668,56631426015279),(669,62127776178221),(670,9224385467181551575197),(671,58281029312565),(678,8523259951),(681,132506252411085),(683,1787965339506745350),(685,6509994015),(688,138554573168812),(689,131957301805228),(694,279808000370424893023302664236),(697,314470321470415540720478142508),(698,5369307204),(699,132503903371439),(700,13503521126143398363182),(701,906210194089666827543604756526),(706,139098758217780),(709,16107003984),(710,6510264372),(713,123709555400863),(715,37480611392544198384386070),(723,9408974517204690936015),(724,136904298913844),(730,572019281391935567),(736,139104663568484),(738,1085468676138983476),(739,1085491219953017033),(742,37782842924017844161134596),(749,136905708339252),(751,6912720927),(754,163847),(755,76473782548131926531915828),(763,572025879736934462),(766,8892127869733161902228),(768,33854018585804027250196524),(769,2150173131189928875084353894891550),(789,16980476092),(791,1148550411634614491),(794,369309464572100627),(795,140200551743650),(796,105014904504479),(806,140203706269886),(807,138551887888453),(809,138555176222816),(810,8523137055),(811,1769950938648330244),(812,1787965337157812228),(813,139651399532613),(814,32038784983802034472189980),(815,1823994134176776196),(816,1842008532686258180),(819,1013428127618637983),(820,16980295780),(821,180229),(822,69827377619015),(824,16979877909),(825,69827377635407),(826,6788973845004851929189),(829,3318049),(830,3350817),(834,1085470876638658719),(835,109961632194588),(836,1783483730447679532),(837,14499618272979467206722),(838,1819512527466643500),(839,1842030525603495980),(840,33853833920188962826453008),(841,1013431976446206097),(842,139651399532597),(847,101158626705428),(858,14942340130748496445506),(859,14610298737421724516418),(860,218259904036963),(861,9408970012505484394658),(862,138546787033108),(866,307041169819174324852864073756),(867,3318109),(869,309517049676330106724341366828),(870,1080987620124319889),(871,80273342496868),(872,900800198816596040),(873,1134987379439861884),(875,1143994578694602878),(877,4161159199),(878,132503903371409),(881,138546787196981),(883,963850593599782998),(884,1035908187637710950),(885,1008886589873487968),(888,6913040463),(891,2576175538829833547625511677968428),(898,62128782958640),(904,77078097870500594793889958),(907,5839069237),(914,9335151484072333951121),(922,53329870954518),(923,711649014467035166),(930,53882177339442),(935,140204444491991),(939,1148557009375518910),(943,9261373532570748764310),(947,631423777755100336306609701014),(951,1842008534095642628),(967,102266460979345),(973,55529901097013),(975,2150098844208105591415719610859524),(981,4026966036),(986,508966136420106257),(988,1116972980930379896),(991,218257487560735),(992,563012082606768181),(1015,132503634845858),(1028,1148550411634221218),(1034,7010609527006506008721),(1036,828751402549616785),(1047,12027664488512299802630),(1049,69827377741886),(1050,69827377741855),(1051,6308945942),(1052,68726054076475),(1054,491573),(1058,6912925749),(1059,21103644531929143014340069997037010948),(1063,140203706269907),(1064,8254898198),(1065,8523595807),(1067,6308945982),(1068,4161183766),(1069,8523538463),(1071,60480052568134),(1075,1139547610493419735),(1077,123155772317792),(1078,1148555360443490463),(1083,119688342092277903713206338),(1085,3557064724),(1089,262470492037476332793191841836),(1090,572019280452378672),(1093,4026966052),(1096,69827377356839),(1097,1135026966690889852),(1098,139104395829436),(1099,55530840727572),(1100,1044962114592628775),(1104,9408961008054606307512),(1106,2271904730338006202848682145497134),(1107,1148557009711120606),(1109,6913040437),(1113,4161183782),(1114,55528894365734),(1115,6644334612),(1117,139099966333085),(1119,59380406452277),(1121,3557081110),(1124,1148555905367113890),(1125,792713258406576209),(1132,76470978287233507569860753),(1133,8191210155471250104470),(1136,4899520580),(1138,16912449589),(1140,434212),(1141,60480052248614),(1142,55528894365704),(1145,1148557008100319422),(1148,37386952409108),(1149,109961632350229),(1150,3557179428),(1152,827445),(1156,29139205685253),(1159,1148557009711120574),(1163,7674638263315883761806),(1164,55530236583974),(1165,9150553421901131186296),(1168,4899340326),(1170,5503557652),(1174,846771848238760081),(1178,13422952457),(1181,1148555359034204319),(1182,60480052568102),(1184,140200350515359),(1186,9408965504507206557855),(1188,140202632265839),(1189,69827377872990),(1192,6913015878),(1193,1085491219751690447),(1194,123709756735703),(1197,62127306473489),(1201,32039854985041848588976134),(1205,136349911851128),(1208,572025879736934494),(1210,1148557009174143191),(1211,4899340324),(1212,59380809351221),(1214,563012082606874684),(1215,7674750854955969683591),(1218,846767450192248965),(1221,138553900974177),(1222,138555109081185),(1223,14462706768234515324934),(1225,224854557237254),(1226,3911083585281550499844),(1228,572024230469156911),(1229,69827377872958),(1230,77078097884006443725979810),(1232,508960089106317320),(1234,508960090515644448),(1235,9076766467046702309459),(1236,9076798001593969721415),(1239,132506252460239),(1241,563012082607079492),(1242,74357461301979076928020630),(1243,69826572509285),(1244,16912310332),(1245,37782842924023344940621830),(1249,1139531116677685405),(1250,572025879736918076),(1251,69827176046639),(1253,132503769120913),(1254,1085471976418918562),(1255,74356907868128919269482655),(1259,140200350449823),(1262,139648446742625),(1265,123709017481238),(1266,507923),(1268,9999892548),(1269,9408884439714182652111),(1270,2147737619),(1272,140204712845471),(1273,2080514056),(1274,122604070322238),(1275,6913040454),(1276,139648446742549),(1280,6778650697),(1281,123155772080149),(1282,7674750854955835465861),(1285,436893149621911583),(1286,7584178256),(1289,563012083211083824),(1290,86871887822869),(1293,139104395829405),(1296,9150598493085333971064),(1297,130307229204685),(1300,563012082741321796),(1301,55530236583956),(1302,27491079208969),(1304,6912647190),(1305,16644513845),(1307,69826370846771),(1311,1085491220154343625),(1314,9408974517205159870566),(1315,262149),(1316,56631627194406),(1318,9298163434072474353694),(1319,12818202662),(1321,59380540940356),(1324,6778626084),(1326,572024227046481959),(1329,2150173129678439523142843855552528),(1331,62129655373872),(1332,132506252460177),(1333,1148555360108077278),(1335,1148550411231813822),(1336,15101198431),(1337,16980476061),(1339,67076786634805),(1341,8523259935),(1343,62128917299217),(1345,314468809833471633322033012780),(1349,56630687899670),(1350,6509723665),(1352,9076798001593970114583),(1354,1040455223679312073),(1355,16108069005),(1356,1139542659737821332),(1357,6510272529),(1359,9999818774),(1360,5839069204),(1363,508967235126427693),(1364,5838635016),(1365,15944260919304),(1366,1148538315932745878),(1367,37782842924017846845816876),(1368,15053106172379766816834),(1370,1116971880478416927),(1373,9408852905719624155286),(1374,132506252460237),(1375,68727060865077),(1378,86321596039229),(1379,69826370846742),(1381,262463237744553761983627837444),(1382,2271904729128194831414527776571396),(1384,508967237542551600),(1386,1008926177124515936),(1387,37480611392548597034950684),(1388,7382818838),(1389,55528894382100),(1391,572024230469533775),(1392,37480611401557445557133340),(1394,139105000128669),(1396,9150670551779688833144),(1398,140204713083037),(1400,126454307012629),(1401,74357719596934552016502918),(1402,1148555359906750654),(1406,69827377856572),(1408,712757),(1411,4899209236),(1412,9335151512108135604381),(1415,62127776047141),(1417,32989308690452),(1419,139650795937950),(1422,4026966045),(1423,6912925766),(1425,12616982577),(1426,69826572509278),(1427,69826572509206),(1433,131948576776265),(1434,7181492262),(1437,119989798603765036815319061),(1438,1116979577530286167),(1440,2147737620),(1441,10133602312),(1442,62129185562641),(1443,16980517037),(1447,2080555025),(1449,1139530566855147724),(1455,2150170653798176453410861072367660),(1457,140202833797321),(1460,6778593333)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d240058a7b1055 0x2e00e80050042 0x2002010c44f0b25 0x1403ac7d116d2) (w 0xb0a005c00b0042 0x17cc00e862b0096 0x2e005883d053a 0x201453d805109c9)) (q (w 0xb1c3158037074a 0x10b400e84470016 0x18aa005c83d053a 0x2b6c00540219446) (w 0x2e24a824901ae 0x2aaa01bc52b0b5d 0x5c438c404b81a2 0x16e44f4411f91f6))) (q (q (w 0xc6c0d084f70932 0x2d1c2ac83db0012 0x18ac2a084c30c22 0x374592413987a2) (w 0xa3c08c81150316 0x1bc2f2857507ae 0x16e427b88050ffe 0x1420b8c0bb0856)) (q (w 0x1bc08a84e501e2 0x7c26881710636 0xe941ca854108aa 0x184409c83050066) (w 0x2c1e8862b0986 0xb7c50a4051800a 0x8424584b90c7e 0x144061858513f2)))) (q (q (q (w 0xf4422a8139060a 0x2c26186110c0a 0xe044d7856280a3 0x30c24c81fd096a) (w 0x14400583d10c56 0xf0c54883f28273 0x172c00284e507f2 0x12d400584c30baa)) (q (w 0x3a028c13900a2 0x84272844b0786 0x5ac07387390972 0x37c08c83f30da2) (w 0x1be42c280c301c2 0x27d2010c935023e 0xa2c39284e505a6 0x172c1e884350042))) (q (q (w 0x130c30886050baa 0x14422a87d50eb2 0x7c193800b000a 0x1041d04005800a) (w 0x2974459400b8072 0x1484043402185ba 0xd7c00c803a8073 0x3d4287403b86ce)) (q (w 0xf2c2c6404181d6 0x21e00280518fae 0xb2438d80db04b1 0x4e61dc8668823f) (w 0x30c06d8a990e35 0x4c42c7811f0272 0xcb41d087e881b7 0x4e6129829a823f))))) (q (q (q (q (w 0x1fca0b8c5410755 0x121419c4177886e 0x62e076882a8307 0x1fa20cdc47910d5) (w 0x67611a87b50a86 0x1c720f6c4850e59 0x29aa0fcc437044a 0x7f626389eb0ba6)) (q (w 0x174c22584590a39 0x284535884f05d2 0x17b42be84c706a2 0x101416086fc841b) (w 0x157439e82198b5a 0x17b4050809305d6 0x2b5428d87c51012 0x1d842be8265041a))) (q (q (w 0x59c142871c84b3 0x403780f1022e 0x2b5428d87c51012 0x1d842be8265041a) (w 0xa1612c84cb0e7a 0xa1400a855d0431 0x1f1412c84cb0e7a 0x9941068ad50a36)) (q (w 0x202400087f30afa 0x3b43eb420d8ec2 0x86600087f3041a 0xbfa12cc1bb0f89) (w 0xb744cc42858c6e 0xa3e00087da8517 0x11ba10bc2171259 0x1c2214dc14314d2)))) (q (q (q (w 0x4fa161c6fb01da 0xc1217ec12101be 0x1632183c4c1098e 0x1437543279202) (w 0xc9e367842d064e 0xa3433883b90b19 0x1b4c00286eb0d9e 0xe3c1938b528653)) (q (w 0x1b4c19483890706 0x13e203804e864f 0x4a2194c0110651 0x1864095412984ae) (w 0x6d626381b48257 0x103a12bc5ef0835 0x14cc452432b8a62 0x8161058204868f))) (q (q (w 0x61a105c57104cd 0x52416a815105b6 0x9241ab88c304be 0xbec57e41518356) (w 0x93c3484187854e 0xdea133c2c102a6 0x240436742fb8c72 0x419a86e8869b)) (q (w 0x38e3dc80e3030a 0x1b9c2c685a90dd5 0x38e1a687b901c6 0xd66240847103fd) (w 0xd7e4c984811561 0x1b5a110c2210d9d 0x12dc1b3c737106a 0xc9c110848b0972)))))) (q (q (q (q (q (w 0x2d8c24583668443 0x8843688a3f048e 0x1632110c439064e 0x884375842d069a) (w 0x1b9c07680e2864f 0x174c5794327864e 0x6221a6ca6b0afa 0x6262eb85c301c2)) (q (w 0x1e6a1b3c61115c9 0x254a1bac31b158a 0x1140534381889e 0x1aec32540458156) (w 0x4cc3a540a78c9a 0x4ce07680568157 0x936062824d04c5 0x159c2dd8a4f04e9))) (q (q (w 0xe0e0d5850b12a2 0x1e8459280fd0a15 0x120423885690fda 0x28dc36d40fd94f6) (w 0x254071438785be 0x5840b281210246 0x9c012887a812b 0x9e1508b12804b)) (q (w 0x2d7a071c39f0655 0x18f442f894b0a72 0x58630384ed0ae6 0x1fc43fb820d0fd5) (w 0xcae034804a841b 0x22d40e0805f0d21 0xa7c17080c9093e 0x65c56d8067054a)))) (q (q (q (w 0x17e12480d90876 0x1cf40b38a031681 0xafc18482570e3a 0x144439e40678ec2) (w 0xaa438e82c504ae 0x1fac3fa876100ce 0x17bc0d640678432 0xb4c1be82fe8193)) (q (w 0x6ac56c82810ace 0xc2c2ea89a881b3 0x1cf426582eb0c96 0x1d8406c80e701e2) (w 0x19c2f782190fd6 0x183c2ac862480cf 0x3419441ad886a 0xd5c3fc4257800e))) (q (q (w 0x146c1328892854b 0x28212bc2570afa 0xb163a58a4d05d6 0xb86078806f09f9) (w 0x1e6c0f8836b02bd 0x193c0cb8a2b09fe 0x224c3e983951006 0x2842e984c702f6)) (q (w 0x99412487bb15ea 0x23aa050c4bb0afa 0xbc415c815f8356 0x15fc01c42b985be) (w 0x177c3a54039896a 0x3c41774329901e 0x12a420f83048713 0xfdc2c180368717))))) (q (q (q (q (w 0xe3e4278aba806f 0xa04196856701ce 0x12dc0d5830b02be 0x1d0401a87008727) (w 0x2419340358f92 0x2aea004c013001e 0x17b41a6851d00a6 0x29ac2e9857d109e)) (q (w 0x15742d6400f896e 0x3c1a880090802 0x4e59987ca801f 0x1eec3e980770e95) (w 0x32c214803a80ef 0x258c00d89a08077 0x3fc07d834d8cc2 0xec3d5887b0b2e))) (q (q (w 0x11ac1db847b0052 0x3fe1f282490176 0xec059856b06fd 0xb540f5846b08ee) (w 0x2641f280bb0292 0xde204cc7ab0196 0x5f401480b38ad6 0x216401e81470296)) (q (w 0xf9405d87ab0132 0xb5416d849c8133 0x11ac1a6802883d7 0xd3401d88f8869b) (w 0x11ac059802912c6 0xf40a3814b01f6 0x26429d81eb10b2 0xf9405d80ff02d2)))) (q (q (q (w 0x133422480088077 0x2ce22f87448133 0x144c4ba83c709c9 0x7ec31a40fb896e) (w 0x1f4046830481ff 0x2aea046c0450152 0x89c0b285d5005a 0x41c016c5ef096e)) (q (w 0x185420e853c828f 0x52c16780088297 0x8820a5c4b7157a 0x7d40088007001a) (w 0x5a62b3827482cb 0x268400d801910f5 0xf645054019804a 0x9607382268037))) (q (q (w 0x29da0fac04f0ccd 0x299c3654221882e 0x12dc51f422788e2 0x1c006832684eb) (w 0x130400440078022 0x2d1c2608092801b 0x462f78a1b0012 0x15f413281fd0011)) (q (w 0x17b421a82928127 0x8ac46541fd896e 0x192a132c59b0b32 0xb4c073832d0ebe) (w 0x17bc1ab8a310616 0x6c235833e8527 0xfc1a7803b0292 0x242b383950a16))))))) (q (q (q (q (q (q (w 0x2cd416984c7121e 0xd5c51888ab0526 0x2ec2f7861b0356 0xee00f80db04ba) (w 0x27c401d855b0e81 0x1ffa01dc01f01b6 0xec40580f705a2 0xfe23c8a4c8077)) (q (w 0x5f412ec18f10f5 0x11dc23580291106 0xb5416d81490036 0x6ac1ab8a31166a) (w 0x262c124836b0176 0xcb41c1401b8076 0x17bc22284430baa 0x17cc01f814988b6))) (q (q (w 0x3d419242cf8c62 0x92412d81e101d6 0x28c42f7815d08f2 0xd6c01f81ab1156) (w 0x18c451880e7059e 0xec4c5801b0076 0x52200dc03b099e 0x54407387470996)) (q (w 0xd6c07681311462 0x202c40980f7104a 0x17cc01d801b0f66 0x1fac45587e88037) (w 0x12dc149401b8036 0x3c434f403b8036 0x35c51981650e82 0x4cc00d85f30076)))) (q (q (q (w 0x299c2bd401b8036 0xfe2ab879e8077 0x49c5568355064d 0x3d61828615060a) (w 0x1094344830d1071 0x49e3d5803f02fa 0x1a2435c82210cb1 0x49e09382a10c3e)) (q (w 0x85411782db041d 0x49a0a4c249034a 0x2ec1b58149157e 0x49e124825f0462) (w 0x27c428b83b90e7d 0xbb440a41498ab6 0xa7438580e705d6 0x20f423d8a8d0b2e))) (q (q (w 0x206c3a5887b079a 0x18c40a4825b149a 0x17cc5198249000e 0x12b20a4c4790ab6) (w 0x5460ec892101d6 0x28aa0a4c1490a31 0x522107c3750186 0x206c1994221800a)) (q (w 0x23f212dc22104b6 0x9240d98153036e 0x6c280825b024e 0x8840b2874a8037) (w 0x17cc519801b0292 0x54e0fd8536824f 0x54605d81d902a2 0x1ce441e81e1004e))))) (q (q (q (q (w 0x5945b185170e86 0x6c1248a33024e 0x1d1a00dc1490be6 0x28cc0b2869f01e2) (w 0x17cc0a4801b0a46 0x133c07680db0037 0x4cc076801b0fae 0xb4c0b4401b8036)) (q (w 0x36e0d5828115b2 0x36a093c01b08a9 0xe8a012c5ef004a 0x1fd206dc439077e) (w 0x6c21681270b1a 0x9fc1288324824f 0x194030810f0222 0x1960d582f51242))) (q (q (w 0x23c091878f13ad 0x11e4093408f8612 0x1ac42b5882e821f 0x19841a28ad9022e) (w 0x291c1a189ed01e2 0x3844c2826e8223 0x36c22d80548293 0x52402ac0070872)) (q (w 0x3042e185d50bae 0x9639e82eb004a 0x10b42f983090222 0x17bc242871d0f42) (w 0x43c093801b0fd6 0x8cc524806481b7 0x12042b640658356 0x3c416a8ad908e2)))) (q (q (q (w 0x94032c0650bbe 0x121438e80db0612 0x17cc3f581ab02ba 0x1e8409385ef0036) (w 0xb6c3444025821e 0xea06dc2b505aa 0x36c0e382330a96 0x291c3df80f10dc2)) (q (w 0x1fe03f82bc8077 0x44c3e280e71369 0x78c03f8a03160e 0x9544a28055078a) (w 0x17cc2eb85dd04a6 0x1cf42f7801b000e 0x2640ee86fc80ab 0x46408387c500d2))) (q (q (w 0x1fe061846f160e 0xadc0ce83010df9 0x1c2f9845b0f8a 0x9ba08cc3090e7a) (w 0x45c0c680e709ea 0x23c37e80690842 0xc242f780070696 0x1cf408c82eb00fe)) (q (w 0x18c401d805510d6 0x1fb43d081270036 0xee08780250a02 0x1562f7811f0881) (w 0x85c02a801504d5 0x116c3e2806f0732 0x15600d85ef0be6 0x1f41ff817104c9)))))) (q (q (q (q (q (w 0xc5c2b38587060a 0x30c237842b00e2 0x8ac1e980a880ff 0x2a62a18a130b32) (w 0x1fc09e807b0029 0x104405f884f0c96 0x17bc2258aad0baa 0x1c4203fc34b0612)) (q (w 0x11c3f480a90ace 0x17bc237804d00a6 0xd2417f40478696 0x11c10b80150c96) (w 0x1bf4184805500fe 0x59c078816b0e3a 0xec2f7801b000e 0xee093810f004a))) (q (q (w 0x1fa4509856703a1 0x8d403481c30346 0x262023c34b0bde 0x23c237810703ba) (w 0x1c08c80470dfa 0xec39e82eb0036 0x21ac093810f004a 0xf22012c10f024e)) (q (w 0x82201dc0f100de 0xb6c18b822703e2 0x15840ab83ab0a86 0x185c09c811b0fd2) (w 0x1e3c0418015050e 0x114052822b047a 0x1e8430d846f00e2 0x1f4184873d0fda)))) (q (q (q (w 0xec3e2814307fe 0x1bf438e830900fa 0x1cf40788b4f037e 0x9424584cb060e) (w 0x6c0038127021e 0xc25b829a804b 0xd441c7400380f2 0x29a023c4b70b0e)) (q (w 0xe6410b4053802a 0x2a540da830480ab 0x72a03ec44d025e 0x1fe39587d301a2) (w 0x6ac088815d00c9 0xb4c4a48ad880cb 0x1972041c329101e 0x6944be81930116))) (q (q (w 0xbd449089770ff2 0xb4c15a408f80de 0x23c115823305fe 0x23e18481350066) (w 0x20c04780650f91 0x6c0a280f10cd6 0x2ec25b85ef085a 0x2482041c02501f6)) (q (w 0x1ce40d583931646 0x6241b4408f8e82 0x51c326821d064e 0x30449d82eb13ae) (w 0x1c0418309011e 0x2d8c01284b70036 0x1943904083804a 0x14078807f037e))))) (q (q (q (q (w 0x2ec25b85ef085a 0x23e5a1802c80cb 0x1f4c17580d100de 0x2b6204cc74b0e56) (w 0x1c3c2b3802d01ce 0xe4c16984850c9a 0xbac047402d896e 0x1f243a08af100de)) (q (w 0x1940028099005a 0x945b18083004a 0x11c10380f4805b 0x14b444c4047896e) (w 0xfa449081bb0b3a 0x562032c5f3046a 0xec33582b503ee 0xee0f2830901e2))) (q (q (w 0x10e41aa81071575 0x30449d85d50312 0x1c0c01d86ee8107 0x11c07380548077) (w 0x1bc032803b0006 0x1062001c0830612 0x1be401dc2b505a6 0x1ce40788b4f0cd6)) (q (w 0x79404180030f96 0xb425b85ef00a6 0x1f4003801b004a 0xe0168025096e) (w 0x1c2c3a582eb0831 0xe24387404780fe 0x1bb420c82d305d6 0x11c24281e50e46)))) (q (q (q (w 0x119c3e9404780ca 0x12dc2f78053008e 0x6c012802d03fa 0x945b18003000e) (w 0x6c2c687f08007 0x275a012c003085a 0x99c39387470612 0x8ac0d781e7090a)) (q (w 0x204c0d5847505ea 0x1c1a016c0f700de 0x3c4160866b0076 0xee0f280f71026) (w 0x1064393804b0e0d 0xec3a382eb0106 0x2094016880b00a6 0x12dc07b800500de))) (q (q (w 0x1c2f78003004a 0x6c2c640038036 0x4cc07680030fae 0x19fc0e740038006) (w 0x6e0428041021a 0x963fa87570fd5 0xb640784f10e81 0x3201dc0cb093d)) (q (w 0x36479805d035a 0xb541b5803f0d11 0xfe12480bb05b6 0xfc38f80c90e7d) (w 0x1fec1188007163a 0xc2c7828d0262 0x11e23d81ea807f 0x1cfc27880c90799)))))))) (q (q (q (q (q (q (q (w 0x1c3fd803f008e 0xc2c7828d0262 0x72401d403f85a6 0x65c1dc88b50512) (w 0x8c405d803f0876 0xc44a88028077 0x11c21481f0808f 0x131c260829d0012)) (q (w 0x63c4ce887b1116 0x17bc003803b03ca 0xc2c7828d0262 0x11e4146858d05a6) (w 0x3429f87e88077 0xa343fa80250fae 0x1f5a012c7ed0006 0x186c076804780ce))) (q (q (w 0xb4c001803b004a 0x14ac11f85b08077 0x17cc2ae8401147e 0x19342be8007133a) (w 0x17bc32586150012 0x3b42c78131096e 0xec029c00314de 0x39c3b3403b85a6)) (q (w 0xbc41408567065a 0x1562f781ab02be 0x23cc02a8a450c99 0x286c23d872080ab) (w 0x284526407d901e 0x18c41ab807d0eae 0x131c00480030b1e 0x95c03b407f8982)))) (q (q (q (w 0x1fc006881b0652 0x9402a84cb098e 0x3c43a0400d8006 0x186c23c806680ab) (w 0x1fe01d8003001a 0xa9402f80110e41 0x1c407880700ba 0xd5c001858f0176)) (q (w 0x1f4c17082c48023 0x442be8059114e 0x18c42f7885901ce 0x46076858d0006) (w 0x2d1c401820f0fa5 0x10141d384db02de 0xdf42ae85ad07a6 0x68c03e8297002a))) (q (q (w 0x17bc00383571166 0x1914004858d0006 0x122c26584c70982 0x152008c0ed0022) (w 0x11e4008405585d6 0x55202cc07f0076 0x834033805d86ae 0x1c318807f00b2)) (q (w 0x4c401d80030b1e 0x16607680030b1e 0x163c09880110019 0x5fa006c0ed0006) (w 0x18540044011800e 0x12dc2f78a6f0c96 0x79402a82ee80bf 0x3a033c807002a))))) (q (q (q (q (w 0x18bc00a880905d2 0xe4c02980670afa 0x1c07680590262 0x5601d80030b1e) (w 0x14cc3fd84a5100d 0x123401f403b8a62 0x7a40f5403f802a 0x14fc21d847b005a)) (q (w 0xb4c00a8249007e 0x54006803b0b1a 0x3b4001858f0262 0x1fd4169805c805b) (w 0x1c01687eb004a 0x11e402340258006 0xc07680250c36 0x132c0bd8076804b))) (q (q (w 0x2bd4326881b0ba6 0x3409882d30eae 0xc012857d0b1e 0x94001821901da) (w 0xaec344400d88f2 0x3410687d6805b 0x14042c7863101da 0xbfa006c003004a)) (q (w 0xe4c14982d3057e 0x12dc0bf80150456 0x3b4001858f0262 0x3a012c00d000e) (w 0x3e0e9857d0c5e 0x2af41c982d300bd 0x36201dc4b70e82 0x3c42f780350612)))) (q (q (q (w 0x163c098814b0076 0x1c001800d01da 0xec07881d914d2 0x4c41ad84b70296) (w 0x3407680030b1e 0xe4c1698052806b 0x45402a80528077 0xd4037802515e2)) (q (w 0xec3e44025801a 0x3b4001858f0262 0x4c413a8025001a 0x3407680030b1e) (w 0x12dc007817e804b 0x54115800f800e 0x3b4001858f0262 0x22006c025001a))) (q (q (w 0x9d40b18abd006e 0x11f407440158482 0x5b42368427076e 0x960b6806f1212) (w 0x1eaa01ac10706a5 0x190201bc87b15ae 0xef401b82dd042a 0x1bfa01dc4d508f2)) (q (w 0x63c157403f96d2 0x1e6a023c26104c6 0xc6c515809103e2 0x9c2029c46b08f2) (w 0x26540eb4055801a 0xb5c0de8357007a 0x92401b803b0c1a 0x11dc23584790462)))))) (q (q (q (q (q (w 0xf606b803b8a9a 0x4c02a8901026a 0xd7440240598176 0x14c01e405d905a) (w 0x1642c7805d0066 0x2ec006842d08f2 0xee401d403d826a 0x150445f87c68077)) (q (w 0x1f4c01d842914e6 0x1f2c09a80bb08f2 0xf601e800d0faa 0x11ec39180d70075) (w 0xf405d800d13ba 0x15c41178ad08077 0x9845708262807b 0x1662e3810880a7))) (q (q (w 0x1761fc84030011 0xc4a02fc52f02e5 0x19e0c286e308f2 0x1b8a03bc47b0d0d) (w 0xc4c2c7818508f2 0x8a203ec58f030a 0x168400480971176 0x8ec5398a1b06ce)) (q (w 0x1c5a386390642 0x1fc03b87e880ff 0x219c0c28b690632 0x19c2c785e10a5e) (w 0x1c58440678b1e 0x1fc5b4831880ff 0x1dc02f40838bc2 0x11442c781850106)))) (q (q (q (w 0x1bfa02fc07d00ce 0xb1c31c87250772 0x17544e78a8d0012 0x178406b82c90c52) (w 0x1c7a033c0070bd6 0x2dc54c40778772 0x14a4033862b152e 0x184c19b85eb0bf6)) (q (w 0x1dc16485e10c52 0x1c92033c00101ae 0x2da401f87f90862 0x11445468525000e) (w 0x35c03b82c900ce 0x17c2f0800108f6 0x35c029403f8a32 0xd5c16e84791036))) (q (q (w 0x262c10181350492 0xa9c09640538002 0x1fac21680fc80cf 0x14c32987f10002) (w 0x201201fc05f007e 0x2bb438f405396d2 0x11ec06b83b9100a 0x11e435e405f8bc2)) (q (w 0x146401f805f01ae 0x21dc1348028807f 0xa623b84d5092e 0x8e446c807901c9) (w 0x205417c81db0252 0x75202fc0070592 0x4840ad80e50056 0x18e446c807b0282))))) (q (q (q (q (w 0x29fc384805f05ce 0x156c51987490052 0x1ca416487b7102e 0x1fcc411800708f6) (w 0xbec03f4029807e 0xae0038b470592 0xa4015855b0e91 0xfc3f9847b0e52)) (q (w 0x2bb410f85c08053 0x35c39480291056 0xa601f87f308f6 0x3c41bf817d0225) (w 0x1fcc014898c8057 0xcc40154029807e 0xae0b5848706ca 0x1c2201fc5710ded))) (q (q (w 0x1f4422686930842 0x17e0cb882316d2 0x17c245803f1295 0x20043e082a1054e) (w 0x20a43db88171056 0x17e4118029000a 0xa402f8b6300e9 0x1de226821280bf)) (q (w 0x17e014805f00ea 0x1d1c3a689710e81 0x1f54015870c80f3 0x1e453d8811103e) (w 0xe5449a80bb08e2 0x12e400483d3009e 0x60427489550916 0x1408084e30d9a)))) (q (q (q (w 0x17c3a7844f0002 0x154c004402b8052 0xac227838100b2 0x1a22014c02900be) (w 0x21b2015c2a1054e 0x1c31b40598bde 0x1e600381e280bf 0x232203ec0070c71)) (q (w 0x1c342407f800e 0x216003878e8107 0x146a047c0070bcd 0x1c3f74091800e) (w 0x2660038818812f 0x2732050c0070641 0x1c15940a5800e 0x2a60038464814f))) (q (q (w 0x10ca05bc0070bf9 0x1c10d40bf800e 0x366003837a8197 0x128a072c0070639) (w 0x1c26e40e9800e 0x3ee00385c481eb 0x25207ec0070509 0x1c0644095800e)) (q (w 0x69c10281c2800f 0x275c30b80848193 0xa343f1405980b2 0x2afc40041018052) (w 0x1f8a080c8230202 0x1f8a083c029108a 0x2a2084c029086e 0x20a424287291466))))))) (q (q (q (q (q (q (w 0x40401487e3003e 0x41e083880c821b 0x41c065885b1055 0x1f8c086874900ea) (w 0x4243f981010052 0x17c179892c80eb 0x28403e85768203 0xbdc46d40a1968e)) (q (w 0x11404d4107812e 0x20a2022c07b122e 0xcd43ea407b800a 0x401483908137) (w 0x21c3f2410980ea 0x4361fa8008810f 0xa4043c28d010d 0x26e04d8810821f))) (q (q (w 0x2f608780290179 0x21143f54111886e 0x1d400080bd0222 0x44601483ca817b) (w 0x44e00087170f91 0x44408983350621 0x424087411380ea 0x1d423181128213)) (q (w 0x13a05ec109017a 0x211440541098a7a 0x2f43f080750002 0x1c5c08840298052) (w 0xa42c78075030a 0x4740fd866e8053 0xb5c148848f10b2 0xac405d860d077a)))) (q (q (q (w 0x314067888b0046 0x21da011c24904c2 0x2a9a03ac1fb07be 0x1d44d240bd83d2) (w 0x1d603780bb084e 0xde1de80d7006d 0x4c00c84d500e9 0x33401e803706b6)) (q (w 0xde1ad80130176 0x542011c0230091 0x6401b80230542 0x6601e835b0026) (w 0xa201bc0d7160d 0x3b43f3803d8076 0x6600c802906b6 0x209400f803d0fc1))) (q (q (w 0x2cec546403d86b6 0x264150802b0e0e 0x28cc2a681ef0046 0x11fc39380290be6) (w 0x209c01e80250e8e 0xd6c00980bb0032 0x132401a40138626 0xa400180128033)) (q (w 0x8e002881a8027 0x4e37180050025 0x20f2012c0270059 0x35c013823102a2) (w 0x28cc17c40278026 0x266c14e822b05a6 0x14cc40f89b90366 0x17cc009861b004e))))) (q (q (q (q (w 0x143f240138052 0xa40018012804f 0x3441640038546 0x14c429a89788027) (w 0xa41ad803a8057 0x22c0f48aca805b 0x6a412680d30216 0xee40e2843b11da)) (q (w 0xdc3f48919032e 0xac03780bb005a 0x76001801d0062 0x1d2c041829d1079) (w 0xa42f98a3314f6 0x1a5200ec003003a 0x74014835b001a 0x22440e1401d851a))) (q (q (w 0x1d02016c607138e 0x92018c7210152 0xd615487230a3e 0x2a43a180d70049) (w 0x61c12481e1006a 0xa42f98a33005a 0x2ec00e800314f6 0x343a6400380de)) (q (w 0x340018052803b 0x343fb40038052 0x6ac59a842e805b 0xa7c13040358176) (w 0x143fb40378496 0x1fe2009c013001a 0x1f1201ec0d70772 0xc01480050076)))) (q (q (q (w 0x3ac01588468077 0x78405d80370e6a 0xae43d85e50492 0x3ac1de89a70649) (w 0x1fec2cb849d01ce 0x21ec2f282610056 0xd2c2f880030772 0x35c12481e10a9a)) (q (w 0xee400287e88057 0xec01e802b01ae 0xde02a80288057 0x35c12e402b8056) (w 0xffc086402b8056 0xae01588e48077 0x343f3403d892a 0xac01e84ba8093))) (q (q (w 0x1a5c14480468057 0x10406b847b107a 0x9241ab8a3103c2 0x1f1201ec02b0176) (w 0x8c3f64041800a 0xa401a80128047 0xc9a014c02b007a 0xae12180ef140a)) (q (w 0x281419380710119 0xf601d8085006b 0x294a015c40b0055 0x162a023c39b0a9e) (w 0x1f74123866707a6 0x6e40ca40538f96 0x14c3a14025804a 0x8c401088e9004a)))))) (q (q (q (q (q (w 0x181c06b80bb00ce 0xe53d80030052 0x8c42a6802511d1 0x2ec3f680d700ce) (w 0x2c04014800308f2 0x19641164003806e 0x9601d80348043 0x53a014c211068d)) (q (w 0xd6140827d034a 0xd416a82db0d1d 0xd605d837f0d6a 0x32459a81e70719) (w 0x1bc0d5847505ea 0xee00180f4806f 0x5a029c0e315f9 0x270c01e80178006))) (q (q (w 0xc9a01ec0030182 0xa0a02ac07100e6 0xc13740678006 0x1ce00182ca80e3) (w 0x94a03ac0030869 0xc1e840838006 0x22e00180c0810b 0x1632046c003011d)) (q (w 0xc1b0408f8006 0x30600184d28133 0x13ca062c0030445 0xc05c40cd8006) (w 0x33e00183148173 0xd02069c0030b51 0xc05340d78006 0x37e00180de814f)))) (q (q (q (w 0x392071c0030bb5 0xc07440e58006 0x38600180e081cf 0xc02074c00301f5) (w 0xc17e40ef8006 0x3ee001841881eb 0x6a086c0030311 0x124415c40038006)) (q (w 0x1e62c080788037 0x14e16b80cf00a5 0x43e13d824f155d 0x7fa070c0e1064d) (w 0x1952088c99b0a66 0x266c08883bb0052 0x1d2a014c6070c7e 0x129c5664113800a))) (q (q (w 0x2b1c4f281a9034a 0xb7c32a88530cd6 0x14c087411981e2 0x5d417a80c903ce) (w 0xdc03784750096 0x37201bc1ab166a 0x195c031866b0902 0x6942bc86df0dca)) (q (w 0x79c087404b8352 0x12c0e181c106da 0x5d44cd883313ca 0x12e4cd853300de) (w 0x11c430183471295 0xf437e40538902 0x163c32a830f0e7a 0x16e44928602807b))))) (q (q (q (q (w 0x142c283845d076a 0x19540018569164a 0x1b2001c1ab164e 0x27940d483bb049e) (w 0x1b6c1c384a10cd6 0x3c416f865510a6 0xaac3da817880db 0x67c0f4867d00c6)) (q (w 0x15bc1058a8306fe 0x32616e82df05ae 0x221206ec0410fa5 0x121c255410f87ae) (w 0x46e33d8179160e 0x476119822f0d19 0x5e42df8277022d 0x265435b86770c16))) (q (q (w 0x2c3c0c883e10cb2 0x24840d481a50d1a 0x1bc08e810f12ee 0x10f2087c06d0236) (w 0x15bc05a40eb81d6 0x45e240899b1066 0x121408d84ef021d 0x19ac0d485cc823f)) (q (w 0x3c432a89e5094e 0x47a090c2df106a 0x203208fc06f01d6 0xa3c3f1412781a6) (w 0x2f605e80ce8253 0x1f8a016c02d0fe5 0x162403f40498092 0x17e02f864d0c96)))) (q (q (q (w 0x220a03fc0df01c1 0x93c2dd8481046e 0x214c25084a70db6 0xb7c0788ac70422) (w 0xb6402940df8caa 0x1e42d540e1955e 0x80400483fd0102 0x4fc0a18123024a)) (q (w 0x1e62908385016e 0x7040e181990041 0x30c2f2811504f2 0x1bf403480eb00f2) (w 0x1fb43d087e90056 0x19cc37887eb04b2 0xb7407083ad0cda 0x1204238811105ae))) (q (q (w 0x1fb43fa80df0e7a 0x863f887e90f42 0x324345842103bd 0x27456f81930a76) (w 0x4442a189c5019e 0x4d404584710042 0x37c39e84810c0e 0x1fa43d087ed0fea)) (q (w 0x23c3fa819b011e 0xb7c2ef81188043 0x43400c83268057 0x1f404685cb0baa) (w 0x22c00b80a505ce 0x304004802b0e7a 0x2143d087f11436 0x16ec127839c802f))))))))) (q (q (q (q (q (q (q (w 0x21444cc856f0942 0x214c36d866b056a 0x6607882df070e 0x167c02081b70079) (w 0xe5c2a28a591402 0xf742ce40798fd2 0x9a409d8179023a 0x1b0c363856f0cfa)) (q (w 0x1f624486c50d92 0x9cc28e84eb0165 0x17c41a5803d0346 0xf63f489b70fd6) (w 0x164408784eb07d5 0x280403280eb0b2a 0xf43e2852d00de 0xef431f863b0ace))) (q (q (w 0x1e403e860b08ba 0x17c42c781350c36 0x5c00c89b70fd6 0x5e3f487a10fda) (w 0x1a418780eb0edd 0x1adc33e826902f2 0x54c382403d86fe 0x15bc09d8641158e)) (q (w 0xac050873c80f3 0x21403a87a10fe2 0x19844ca80fe8057 0x9a408e8137087e) (w 0xdfc35b86b5077a 0x120c23985e5016a 0x18f42d984fa80fb 0x13ea03cc56f00f2)))) (q (q (q (w 0x152040c323116e 0x1a34132865f015a 0x18b41e78541152e 0x163c03a86050b66) (w 0x94451680ea80ab 0x1a34344865f03f6 0x10203ac0af0e0a 0x16d431d889700aa)) (q (w 0x4ec03c82dd00ea 0x642f2807d0ade 0xcac37e802b0102 0x21400b871d1406) (w 0x1fa43f687a10042 0x1fca00bc051011e 0x1bf200bc017011e 0x2a44e5873d13e6))) (q (q (w 0x19c0c2806f070a 0x8604780170fe2 0x1fc424280a70fe9 0x23c03380210e3a) (w 0x2642944021802e 0xae2f5800101c6 0x842c7804180ce 0xa3400bc051002e)) (q (w 0xbc0d0402188f2 0x1560768016805f 0x43f58a8b0309 0x8407c80550fe6) (w 0x9cc2fb4055802e 0x181c20985bf127a 0x1fac2b484ed051a 0x5c07687f30002))))) (q (q (q (q (w 0x5e02a80210fd2 0x1cfa010c803000a 0x1ffc22682470036 0x6e01080170fb2) (w 0x1e9400d80370f8d 0xb7c014401b8042 0x2439f839508e2 0x134454a8039048e)) (q (w 0x5c00d87f90f4a 0xa63ff87d90042 0x14a01bc7a50231 0x1bc0ba804b05ba) (w 0x6c01487c7006e 0x1fec3d2801709a2 0x34c400401b8042 0xa6076801a8043))) (q (q (w 0x1fe400d83350309 0x6e01488010002 0x382014c0471105 0x37a01bc2dd05ae) (w 0xe605d83870a66 0x1b12025c077002d 0x16ec25384a1063e 0x3c42498853037e)) (q (w 0x15605d801709a2 0x1450083d30155 0x134401180dd00aa 0x156025801b002e) (w 0x93c11b80290c01 0x129c25082110b76 0x20d432a84930a66 0xa600d80bb070e)))) (q (q (q (w 0x134408882d702c1 0x8dc02380bb002e 0x4ac04b404789da 0xe1455e82ff0012) (w 0x280439c87190972 0xb7402983ad0ce6 0x11c4088804705a6 0xa405d801709a2)) (q (w 0x15400d84810066 0x2602a84850096 0x24023c057002d 0x12c1ad80f68097) (w 0x5d401b835880a7 0x1ecc268802900de 0x6c02987cf1026 0x12c00b8005104a))) (q (q (w 0xde07881148053 0x70c32b81ab131d 0xb32025c0bb087e 0xa43f1801b01e6) (w 0x208a004c0170012 0x1f8400b802901a6 0x6e07680098012 0xa600d8b3d0011)) (q (w 0x101c0048a7110ad 0xbc0384053802e 0x41c0268504805f 0xbc03f88370916) (w 0x25c11f80830246 0xe1407480d905fe 0x14c22b8ae8805f 0x3e4216802f05a6)))))) (q (q (q (q (q (w 0x2400d80170052 0xa411287288053 0x1d0200dc01b0012 0x216c01840299516) (w 0x419a822500ce 0x6e004801b030a 0xc600d85090011 0x4405833501ed)) (q (w 0x26004801b0062 0x6e0c9854709fd 0x22018c0051005 0x5c018804d936e) (w 0x64068807c80a7 0x5c01884d10046 0x2a540fa40558012 0x1a342d9828a80af))) (q (q (w 0x46c03780eb021e 0x134400480310032 0x2d41de4071802e 0x4141f0805500e2) (w 0x1bc50080650036 0x44c02b80dd0c9e 0x163c002880f0032 0x2401180bb004e)) (q (w 0x14c00b84d10062 0x64020807a8033 0x5c00480270b1e 0x2426880028033) (w 0x1cfa001c0170ff6 0x6454a812103ea 0xc3fc80170ff6 0x47c16b81168037)))) (q (q (q (w 0x6c3e3806500da 0x13443fd80030ff2 0x2ec004858f002e 0x35404040038032) (w 0x120401c8471007a 0x150c56f801709a2 0x2400c81030c0e 0xca001c0030176)) (q (w 0xe1c1e987430cce 0x5c0018533141a 0x12443a440038012 0x113406981f509c2) (w 0x49c54a8017009e 0x6e00b8021009a 0x12e448d81e50129 0xef43a4803f05a6))) (q (q (w 0x5c41a894b1066 0x1952011c8170012 0xdc13689930352 0x25f2013c48100de) (w 0x180c0ff856f017a 0x11c42688023004e 0x256c38480ef0902 0x121439483850636)) (q (w 0x6c3e880bb102e 0x5c06980210012 0x11c001c0190006 0x6402681288033) (w 0x3b4001c0030fb2 0x6e01487388033 0x25fa010c28d0005 0x3d405140238812))))) (q (q (q (q (w 0x8ac11a82c30812 0x64001842d0012 0xce42cf8385002e 0xb8c4008543090a) (w 0x240108003085a 0xa013c0190c62 0x9c1ee89bb1552 0x8424080bb102e)) (q (w 0x9e00c80690012 0x2401381a9061d 0x8c51080be804f 0x6400b808903ba) (w 0x3d407783268047 0xb8c01382c30046 0x121419c83850c62 0x64001842d0042))) (q (q (w 0xa6412283628047 0x1bc18d80d5018e 0x200401187d11542 0x2ec00c8003102e) (w 0x1fe200cc0090042 0xc07c8009164e 0x2e40d080cc8047 0x18c406b8385162e)) (q (w 0x1c3a013c01900ce 0x9c242800310b6 0x6403380730bfe 0x42427440278042) (w 0x9c33a84850e42 0x17fc2e585cf0046 0x4004802108a6 0x5c00c806700e6)))) (q (q (q (w 0x1c045a287c8802f 0x216c00d80e70cea 0x3e403380170046 0x2401080190002) (w 0x260f680038006 0x26cc0f885bb0161 0x5e00185430412 0x1fdc4088335011d)) (q (w 0x149c1b940198006 0x163c2808a5313ee 0xc047802c8037 0x167c1cb8a628043) (w 0x169a011c54314ce 0x34400402786e2 0x82014c003100a 0x3b4016c04900ee))) (q (q (w 0xd6c2c781850063 0x61401640338006 0xb6001835b0b1e 0x9c0224037886e) (w 0x1b7407e82e9067a 0x9e1c284070486 0x1a40e18b230501 0x20ac0d580270586)) (q (w 0xb407c801f085a 0x1fcc20384e9070a 0x163c0c28033006e 0xba00fc00306b6) (w 0x3e4415801f05d6 0x163c0c28033005a 0xa340c1800306b6 0x163c0c2802d085a))))))) (q (q (q (q (q (w 0xc4415401f86b6 0xc1ad858f030a 0x1fcc23c8086804f 0x24406585210126) (w 0x7c013800d101a 0x7e1ad858f030a 0x6c18784090e19 0x84024844d0356)) (q (w 0x3b404780130a86 0x7c07b80291056 0x10a00dc00306b6 0x53432c849f00c2) (w 0x2b415687bf05aa 0x9401a80db056a 0x1c34011822b0466 0x2ec0788b4f0cd6))) (q (q (w 0x242388481103e 0x23c00980290a86 0x8400d8811152a 0x3dc41580ed0092) (w 0x26001835b003e 0x13c004850d0039 0x113400d8811152a 0x20ac07680490042)) (q (w 0x5dc01040098006 0x6e0048013801a 0x2aa200ec00916c6 0xcec0d880bb06be) (w 0xddc18b8a288043 0xb0c204802100b6 0x6ac40b8029061e 0x6c03d85010a4e)))) (q (q (q (w 0x2c7c1968009001a 0x7c07b801d0092 0x278a00ec00306b6 0xfec14a40218812) (w 0xb943a482eb0716 0x12407c80210586 0x74406801b16c6 0xc00f8009001a)) (q (w 0x23c06987f68013 0x14200dc0030fce 0x7c00d88a10056 0x76004806700e6) (w 0x7ca00fc00306de 0xe1418180cd0172 0x1fdc22985ff03da 0x240338073003e))) (q (q (w 0x7e001801d051a 0x7421b82e50df9 0x19c039801f1142 0x2a6c00e40218012) (w 0xe144a0873c8047 0x8c4a086ee804b 0xe1401d8021004a 0x19c039801f1142)) (q (w 0x7c45081f90012 0x74004806700e6 0x23c000818a8013 0x243ea87f70032) (w 0x4e00980198006 0x7606280e50a51 0x2400c80130002 0x70c005804a8027))))) (q (q (q (q (w 0x41407580ed11c2 0x20ac03780290cb6 0x2e00180090faa 0x5a00cc0f10069) (w 0xfbc1f180190216 0x18c00581cd013e 0x11c42ba810506fe 0x196c416806f0902)) (q (w 0x134405d881f0faa 0xa40048013000a 0x5455a40058006 0x8fc078800f084e) (w 0x1f4400380110e92 0x1425b8009001a 0x2d143e840078026 0x1400688230012))) (q (q (w 0x174272400b8052 0x4c25b850100d6 0x17bc003800b0e12 0x1f42007c005001a) (w 0x24002800d153e 0x203402f80fb0202 0x1643a480f1001e 0x1c00587090076)) (q (w 0x12dc2f7800d070a 0x1ec4b58013000a 0x1e002800d0026 0x31c06a832f0489) (w 0x1c0248aa106c6 0x1f4440b806f0636 0xa4002800d00f6 0xc00980090176)))) (w 0x2404d801a800b 0x7400180050002 0x480050002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h28 h32 h42 h44 h46 h52 h58 h59 h64 h80 h96 h106 h114 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755178 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4145 u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1112 85),Z2051,(R Z3103 u128 128)⟩,⟨Z293,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u46 (R u42 Z2346 42) 46),Z3493⟩,⟨(R u27 Z531 27),(R (R u96 (R Z1657 u80 80) 96) u128 128),Z2594,Z3911⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1889 101),Z2839,Z4037⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4161,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1167 85),(R u121 Z2109 121),(R u46 Z3178 46)⟩,⟨(R Z375 u136 136),Z1507,Z2398,Z3608⟩,⟨Z645,(R u42 Z1730 42),Z2679,Z3954⟩,⟨(R (R Z932 u84 84) u114 114),(R u46 (R u37 Z1914 37) 46),Z2886,Z4085⟩⟩,⟨⟨(R u1 Z104 1),Z1224,Z2217,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z455,(R u96 Z1538 96),Z2420,Z3690⟩,⟨(R (R Z721 u80 80) u110 110),Z1788,Z2753,Z3974⟩,⟨(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),(R Z1983 u167 167),(R u121 Z2930 121),Z4102⟩⟩,⟨⟨(R u20 (R u12 Z149 12) 20),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u46 (R u37 Z2284 37) 46),Z3327⟩,⟨Z502,(R Z1577 u32 32),(R (R Z2483 u80 80) u110 110),Z3821⟩,⟨(R Z773 u80 80),(R (R Z1840 u44 44) u164 164),(R Z2801 u114 114),Z4000⟩,⟨(R u85 Z1073 85),Z2023,(R u121 Z2973 121),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4149,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1132 21),Z2055,(R u57 Z3112 57)⟩,⟨Z331,(R u21 Z1449 21),(R u46 Z2353 46),Z3521⟩,⟨(R (R Z559 u76 76) u91 91),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3915⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1894 101),Z2850,(R Z4042 u114 114)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4165,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1180,(R u46 (R u42 Z2135 42) 46),(R (R Z3207 u110 110) u128 128)⟩,⟨(R Z404 u80 80),Z1519,Z2404,Z3632⟩,⟨Z656,(R (R Z1762 u106 106) u114 114),(R (R Z2696 u84 84) u114 114),Z3958⟩,⟨(R u27 (R u20 Z944 20) 27),(R u101 Z1941 101),(R Z2907 u128 128),Z4089⟩⟩,⟨⟨(R u65 Z117 65),(R u57 (R u27 Z1239 27) 57),Z2221,(R Z3259 u128 128)⟩,⟨Z465,(R u96 Z1542 96),Z2426,Z3749⟩,⟨Z730,Z1797,Z2767,Z3978⟩,⟨(R u21 Z1046 21),(R u101 Z1995 101),(R u121 Z2934 121),Z4107⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),Z1336,(R Z2325 u110 110),Z3380⟩,⟨(R u12 Z513 12),(R u96 Z1588 96),(R (R (R Z2487 u80 80) u110 110) u128 128),Z3866⟩,⟨Z781,Z1849,Z2811,Z4004⟩,⟨(R u21 Z1078 21),Z2030,(R u121 Z3027 121),(R Z4133 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4153,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1142 21),Z2064,(R u121 Z3137 121)⟩,⟨Z335,(R Z1470 u157 157),Z2387,Z3545⟩,⟨(R u12 Z576 12),(R u101 (R u65 Z1698 65) 101),Z2639,Z3942⟩,⟨(R u20 Z895 20),(R u101 Z1901 101),Z2862,Z4046⟩⟩,⟨⟨(R u65 Z69 65),(R u20 Z1194 20),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3211⟩,⟨(R u1 Z415 1),(R Z1526 u32 32),Z2411,Z3651⟩,⟨(R Z669 u69 69),Z1771,(R u37 (R u21 Z2710 21) 37),Z3962⟩,⟨(R u27 Z956 27),(R u37 Z1960 37),(R Z2911 u128 128),Z4094⟩⟩,⟨⟨(R u65 Z127 65),(R u57 (R u27 Z1251 27) 57),Z2257,Z3263⟩,⟨(R u42 (R u12 Z472 12) 42),Z1546,Z2435,Z3773⟩,⟨Z743,Z1808,Z2771,Z3984⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2009,(R u121 Z2938 121),Z4111⟩⟩,⟨⟨Z174,Z1340,(R u46 (R u42 Z2335 42) 46),Z3446⟩,⟨(R u27 (R u12 Z518 12) 27),(R Z1605 u91 91),Z2548,Z3899⟩,⟨(R u12 Z788 12),Z1864,Z2815,Z4009⟩,⟨(R u21 Z1085 21),Z2042,(R u121 Z3039 121),Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4157,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1156 85),(R u57 Z2076 57),(R u121 Z3150 121)⟩,⟨(R Z349 u69 69),(R u85 Z1493 85),Z2391,Z3601⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u42 Z1723 42),Z2644,Z3949⟩,⟨(R u20 Z899 20),(R u37 Z1908 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4079⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1216 96),Z2197,Z3231⟩,⟨(R u65 Z441 65),Z1532,Z2415,Z3666⟩,⟨(R u46 Z687 46),Z1775,(R u101 (R u85 Z2736 85) 101),Z3969⟩,⟨(R u20 Z992 20),(R u37 Z1971 37),(R u57 Z2926 57),Z4098⟩⟩,⟨⟨Z139,(R Z1282 u91 91),(R Z2274 u76 76),Z3321⟩,⟨Z476,Z1569,(R u46 Z2450 46),Z3813⟩,⟨Z761,Z1814,Z2793,Z3994⟩,⟨(R u85 Z1065 85),Z2019,(R u121 Z2942 121),(R Z4125 u114 114)⟩⟩,⟨⟨Z284,(R u27 Z1358 27),(R u46 (R u42 Z2341 42) 46),Z3472⟩,⟨(R u27 (R u12 Z522 12) 27),(R u96 (R Z1653 u80 80) 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3906⟩,⟨(R Z801 u32 32),Z1868,Z2829,Z4014⟩,⟨(R u85 Z1106 85),Z2046,Z3098,(R Z4141 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4146 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1128,Z2052,(R Z3104 u128 128)⟩,⟨Z300,(R u96 Z1433 96),(R u46 (R u42 Z2347 42) 46),Z3496⟩,⟨(R u27 Z532 27),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2613,Z3912⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1890 101),Z2840,Z4038⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4162,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1168 85),(R u46 (R u42 Z2122 42) 46),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z400 u80 80),Z1510,Z2399,Z3609⟩,⟨Z647,(R u42 Z1732 42),Z2681,Z3955⟩,⟨Z936,(R u101 Z1932 101),Z2901,Z4086⟩⟩,⟨⟨(R Z113 u131 131),(R u96 Z1228 96),Z2218,(R (R Z3237 u59 59) u191 191)⟩,⟨Z459,(R u96 Z1539 96),Z2421,Z3745⟩,⟨(R (R Z723 u80 80) u110 110),Z1789,Z2764,Z3975⟩,⟨(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148),(R u101 Z1985 101),(R u121 Z2931 121),Z4104⟩⟩,⟨⟨(R u12 Z150 12),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u46 (R u37 Z2285 37) 46),Z3328⟩,⟨(R (R Z507 u76 76) u106 106),(R u96 Z1582 96),(R (R (R Z2484 u80 80) u110 110) u128 128),Z3823⟩,⟨(R Z774 u80 80),(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2802 u114 114),(R Z4001 u114 114)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2025,(R u121 Z2976 121),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4150,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),Z2056,(R u57 Z3117 57)⟩,⟨Z332,(R u21 Z1452 21),Z2382,Z3522⟩,⟨(R u12 Z566 12),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3916⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1895 101),Z2855,Z4043⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4166,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1182,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R (R Z3208 u110 110) u128 128)⟩,⟨(R Z405 u80 80),Z1520,Z2406,Z3635⟩,⟨Z660,(R (R Z1763 u106 106) u114 114),(R (R Z2697 u84 84) u114 114),Z3959⟩,⟨(R u27 (R u20 Z945 20) 27),(R Z1957 u110 110),Z2908,Z4090⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1242 57),Z2222,(R Z3260 u128 128)⟩,⟨(R u42 Z469 42),Z1543,Z2427,Z3752⟩,⟨Z731,Z1799,Z2768,Z3979⟩,⟨(R u21 Z1048 21),(R u101 Z1997 101),(R u121 Z2935 121),Z4108⟩⟩,⟨⟨(R u12 Z159 12),Z1337,(R u46 (R u42 Z2330 42) 46),Z3384⟩,⟨(R u27 (R u12 Z515 12) 27),(R u96 Z1589 96),Z2488,Z3868⟩,⟨(R u12 Z782 12),Z1852,Z2812,Z4006⟩,⟨(R u21 Z1080 21),Z2031,(R u121 Z3028 121),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4154,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1143 21),(R u57 (R u42 Z2067 42) 57),(R u121 Z3138 121)⟩,⟨Z336,(R u85 Z1475 85),Z2388,Z3546⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),Z2641,Z3944⟩,⟨(R u20 Z896 20),(R u101 (R Z1904 u69 69) 101),Z2863,Z4047⟩⟩,⟨⟨(R u65 Z70 65),(R u20 Z1195 20),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3225⟩,⟨(R u1 Z420 1),(R u96 Z1527 96),Z2412,Z3661⟩,⟨(R Z670 u69 69),Z1772,(R u37 (R u21 Z2716 21) 37),Z3964⟩,⟨Z981,(R u37 Z1961 37),(R u57 Z2923 57),Z4095⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1268 121),Z2266,Z3317⟩,⟨(R u12 Z473 12),Z1553,(R u46 Z2437 46),Z3774⟩,⟨(R Z746 u143 143),Z1809,Z2776,Z3991⟩,⟨(R u85 Z1060 85),Z2011,(R u121 Z2939 121),Z4112⟩⟩,⟨⟨Z180,(R u27 Z1352 27),(R u46 (R u42 Z2336 42) 46),Z3449⟩,⟨(R u12 Z519 12),(R u96 Z1633 96),Z2551,Z3901⟩,⟨(R u12 Z790 12),Z1865,Z2823,Z4010⟩,⟨(R u85 Z1103 85),Z2043,Z3052,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4158,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1157 85),(R u57 Z2080 57),Z3158⟩,⟨(R Z352 u69 69),Z1496,Z2392,Z3602⟩,⟨Z618,(R u42 Z1726 42),Z2645,Z3951⟩,⟨Z903,(R u46 (R u37 Z1910 37) 46),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4080⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1217 96),Z2198,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z443 65),Z1533,Z2416,Z3668⟩,⟨(R u46 Z689 46),Z1782,(R u101 (R u85 Z2742 85) 101),Z3971⟩,⟨(R u20 Z995 20),(R u37 Z1972 37),(R u57 Z2927 57),Z4099⟩⟩,⟨⟨Z141,Z1288,(R (R Z2275 u76 76) u106 106),Z3322⟩,⟨(R u42 Z478 42),(R u27 Z1570 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3816⟩,⟨Z764,Z1818,Z2794,Z3997⟩,⟨(R u85 Z1066 85),Z2020,(R u121 Z2943 121),Z4126⟩⟩,⟨⟨Z287,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u46 (R u42 Z2342 42) 46),Z3473⟩,⟨(R u27 Z524 27),(R (R u96 Z1654 96) u128 128),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3908⟩,⟨Z830,Z1869,Z2832,Z4015⟩,⟨(R u85 Z1108 85),Z2048,(R Z3099 u128 128),(R Z4142 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4147 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1130 21),Z2053,Z3105⟩,⟨(R Z321 u5 5),(R (R (R Z1444 u76 76) u84 84) u91 91),(R u46 (R u42 Z2348 42) 46),Z3517⟩,⟨Z551,Z1659,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3913⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),Z2841,Z4040⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4163,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1170 85),(R u46 (R u42 Z2124 42) 46),(R (R Z3205 u110 110) u128 128)⟩,⟨(R Z401 u80 80),Z1517,Z2401,Z3610⟩,⟨Z648,Z1735,Z2690,Z3956⟩,⟨(R u27 (R u20 Z941 20) 27),(R u101 Z1934 101),Z2904,(R Z4087 u114 114)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1231 u84 84),Z2219,Z3257⟩,⟨(R u12 Z462 12),(R u96 Z1540 96),Z2424,Z3746⟩,⟨Z724,Z1791,Z2765,Z3976⟩,⟨(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148),(R u101 Z1986 101),(R u121 Z2932 121),Z4105⟩⟩,⟨⟨(R u20 (R u12 Z155 12) 20),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3372⟩,⟨(R (R Z509 u76 76) u106 106),(R u96 Z1583 96),(R (R (R Z2485 u80 80) u110 110) u128 128),Z3825⟩,⟨(R Z775 u80 80),(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2804 u114 114),(R Z4002 u114 114)⟩,⟨Z1076,Z2028,(R u121 Z2979 121),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4151,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1140 21),Z2057,(R u57 Z3118 57)⟩,⟨Z333,(R u21 Z1461 21),Z2383,Z3524⟩,⟨(R u12 Z567 12),(R u37 (R u1 Z1678 1) 37),Z2630,Z3917⟩,⟨Z883,(R u101 Z1896 101),Z2856,Z4044⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4167,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u20 Z1188 20),Z2170,(R Z3209 u110 110)⟩,⟨Z406,(R Z1521 u32 32),Z2408,Z3644⟩,⟨(R Z665 u69 69),Z1765,(R (R Z2699 u84 84) u114 114),Z3960⟩,⟨(R u20 Z946 20),Z1958,(R Z2909 u128 128),Z4092⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1245 57),Z2254,(R Z3261 u128 128)⟩,⟨(R u12 Z470 12),Z1544,Z2428,Z3756⟩,⟨Z732,Z1800,Z2769,Z3980⟩,⟨(R u21 Z1049 21),(R u101 Z1998 101),(R u121 Z2936 121),Z4109⟩⟩,⟨⟨(R u20 Z160 20),Z1338,(R u46 Z2332 46),Z3385⟩,⟨(R u12 Z516 12),Z1595,(R u57 Z2490 57),Z3896⟩,⟨(R u12 Z784 12),Z1853,Z2813,Z4007⟩,⟨(R u21 Z1081 21),Z2033,(R u121 Z3036 121),Z4135⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4155,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1144 21),(R u57 (R u42 Z2070 42) 57),(R u121 Z3143 121)⟩,⟨Z343,(R u85 Z1481 85),Z2389,Z3551⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),Z2642,Z3947⟩,⟨(R u20 Z897 20),Z1905,Z2869,Z4048⟩⟩,⟨⟨Z88,(R u20 Z1201 20),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3226⟩,⟨(R Z429 u137 137),(R u96 Z1529 96),Z2413,Z3663⟩,⟨Z671,Z1773,(R u37 (R u21 Z2719 21) 37),Z3967⟩,⟨(R (R Z983 u84 84) u91 91),(R u37 Z1969 37),(R u57 Z2924 57),Z4096⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1271 121),(R (R Z2271 u76 76) u106 106),Z3318⟩,⟨(R u42 (R u12 Z474 12) 42),(R u27 Z1565 27),(R u46 Z2439 46),Z3810⟩,⟨(R Z749 u143 143),Z1811,Z2777,Z3992⟩,⟨(R u85 Z1062 85),Z2016,(R u121 Z2940 121),Z4113⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R u27 Z1353 27),(R u46 Z2339 46),Z3470⟩,⟨(R u27 (R u12 Z520 12) 27),(R u96 Z1634 96),Z2560,Z3904⟩,⟨Z792,Z1866,Z2824,Z4012⟩,⟨(R u85 Z1104 85),Z2044,Z3087,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4159,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1159 85),(R u121 Z2102 121),(R u46 Z3166 46)⟩,⟨Z353,Z1500,Z2394,Z3603⟩,⟨(R Z640 u5 5),(R u42 Z1727 42),Z2646,Z3952⟩,⟨Z908,(R u37 Z1911 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4083⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1222 96),Z2201,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z449 65),Z1536,Z2417,Z3670⟩,⟨(R Z718 u80 80),Z1785,(R u101 (R u85 Z2745 85) 101),Z3972⟩,⟨(R u20 Z1001 20),(R u37 Z1973 37),(R u57 Z2928 57),Z4100⟩⟩,⟨⟨(R u12 Z146 12),Z1305,(R u46 (R u37 Z2278 37) 46),Z3323⟩,⟨(R u42 Z479 42),(R u27 Z1571 27),Z2466,Z3817⟩,⟨Z765,Z1822,Z2795,Z3998⟩,⟨(R u85 Z1068 85),Z2021,(R u121 Z2944 121),Z4127⟩⟩,⟨⟨Z288,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u46 Z2343 46),Z3475⟩,⟨(R u27 Z528 27),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R Z2566 u58 58) u178 178),Z3909⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1874 37),Z2837,Z4016⟩,⟨(R u85 Z1109 85),Z2049,(R Z3100 u128 128),(R Z4143 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1131 21),Z2054,(R u57 Z3106 57)⟩,⟨(R Z326 u5 5),Z1447,(R u46 Z2349 46),Z3519⟩,⟨Z556,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3914⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1892 101),Z2849,Z4041⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4164,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1171 85),(R u42 Z2126 42),(R Z3206 u128 128)⟩,⟨(R Z403 u80 80),Z1518,Z2402,Z3613⟩,⟨Z651,Z1751,(R (R Z2695 u84 84) u114 114),Z3957⟩,⟨(R u20 Z943 20),(R u101 Z1935 101),(R Z2906 u128 128),(R Z4088 u114 114)⟩⟩,⟨⟨(R u65 Z116 65),Z1235,Z2220,(R Z3258 u128 128)⟩,⟨(R u42 (R u12 Z463 12) 42),(R u96 Z1541 96),Z2425,Z3747⟩,⟨Z729,Z1796,Z2766,Z3977⟩,⟨(R u21 Z1044 21),(R u101 Z1987 101),(R u121 Z2933 121),(R Z4106 u114 114)⟩⟩,⟨⟨(R u12 Z156 12),Z1335,(R u101 Z2322 101),Z3375⟩,⟨Z512,(R u96 Z1587 96),(R (R Z2486 u80 80) u128 128),Z3854⟩,⟨(R u12 Z778 12),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2806,Z4003⟩,⟨(R u21 Z1077 21),Z2029,(R u121 Z3026 121),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4152,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1141 21),Z2059,(R u121 Z3132 121)⟩,⟨Z334,(R u21 Z1462 21),Z2385,Z3525⟩,⟨(R u12 Z570 12),(R u101 (R u65 Z1692 65) 101),Z2636,Z3940⟩,⟨(R u20 Z894 20),(R u101 Z1898 101),Z2859,Z4045⟩⟩,⟨⟨(R u65 Z67 65),(R u20 Z1189 20),Z2188,(R (R Z3210 u110 110) u128 128)⟩,⟨(R u1 Z408 1),(R Z1524 u32 32),Z2409,Z3645⟩,⟨(R Z666 u69 69),Z1770,Z2700,Z3961⟩,⟨(R u27 Z954 27),(R u37 Z1959 37),(R Z2910 u128 128),Z4093⟩⟩,⟨⟨(R u65 Z126 65),(R u57 (R u27 Z1248 27) 57),Z2255,(R Z3262 u128 128)⟩,⟨(R u12 Z471 12),Z1545,Z2430,Z3769⟩,⟨Z734,Z1801,Z2770,Z3983⟩,⟨(R u21 Z1057 21),(R u101 Z2000 101),(R u121 Z2937 121),Z4110⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),Z1339,(R u46 Z2333 46),Z3445⟩,⟨(R u12 Z517 12),Z1599,Z2511,Z3897⟩,⟨Z786,Z1861,Z2814,Z4008⟩,⟨(R u21 Z1083 21),Z2035,(R u121 Z3037 121),Z4136⟩⟩⟩,⟨⟨⟨⟨Z35,Z4156,Z35,Z35⟩,(R Z1154 u151 151),(R u57 (R u42 Z2074 42) 57),(R u121 Z3144 121)⟩,⟨Z346,(R u85 Z1487 85),Z2390,Z3598⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1712,Z2643,Z3948⟩,⟨(R u20 Z898 20),(R u46 (R u37 Z1907 37) 46),Z2875,Z4049⟩⟩,⟨⟨(R u1 Z90 1),(R Z1206 u32 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3227⟩,⟨(R u65 Z437 65),(R u96 Z1530 96),Z2414,Z3665⟩,⟨(R u46 Z675 46),Z1774,(R u37 (R u21 Z2720 21) 37),Z3968⟩,⟨(R u20 Z990 20),(R u37 Z1970 37),(R u57 Z2925 57),Z4097⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1280 121),(R (R Z2273 u76 76) u106 106),Z3319⟩,⟨(R u42 (R u12 Z475 12) 42),(R u27 Z1566 27),Z2444,Z3811⟩,⟨(R Z750 u143 143),Z1813,Z2778,Z3993⟩,⟨(R u85 Z1064 85),Z2017,(R u121 Z2941 121),Z4124⟩⟩,⟨⟨(R Z272 u5 5),(R u27 Z1355 27),(R u46 (R u42 Z2340 42) 46),Z3471⟩,⟨(R u12 Z521 12),(R u96 Z1637 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3905⟩,⟨(R u12 Z795 12),Z1867,Z2828,Z4013⟩,⟨(R u85 Z1105 85),Z2045,Z3092,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4160,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1166 85),(R u121 Z2106 121),(R u46 Z3168 46)⟩,⟨Z373,Z1506,Z2395,Z3604⟩,⟨(R Z643 u5 5),(R u42 Z1729 42),Z2678,(R Z3953 u114 114)⟩,⟨Z926,(R u46 (R u37 Z1913 37) 46),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4084⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1223 96),Z2205,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z450 65),(R u96 Z1537 96),Z2418,Z3689⟩,⟨(R (R Z720 u80 80) u110 110),Z1787,(R u101 (R u85 Z2746 85) 101),(R Z3973 u114 114)⟩,⟨(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148),(R u37 Z1974 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4101⟩⟩,⟨⟨(R u20 Z147 20),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u46 (R u37 Z2281 37) 46),Z3325⟩,⟨Z491,(R u27 Z1572 27),(R (R Z2482 u110 110) u128 128),Z3820⟩,⟨(R Z772 u80 80),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2799,Z3999⟩,⟨(R u85 Z1069 85),Z2022,(R u121 Z2945 121),Z4128⟩⟩,⟨⟨Z290,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u46 Z2345 46),Z3488⟩,⟨(R u27 Z529 27),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3910 u114 114)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),Z2838,Z4036⟩,⟨(R u85 Z1111 85),Z2050,(R Z3101 u128 128),(R Z4144 u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
