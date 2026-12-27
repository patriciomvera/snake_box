import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2550303 : Store4 := (node (node (node (node (node (lf 155655) (lf 1548465) (lf 811059) (lf 15436374118)) (node (lf 29139004465157) (lf 5436448837) (lf 3187075) (lf 16107044960)) (node (lf 95668720124038) (lf 999917328870719638) (lf 3391829) (lf 95668720124038)) (node (lf 3959857203) (lf 136905372803273) (lf 3359103) (lf 3959857203))) (node (node (lf 2483200005) (lf 565253) (lf 16980549813) (lf 117659824472116)) (node (lf 1237141) (lf 7449862223) (lf 3522845) (lf 17046683755)) (node (lf 1532079) (lf 69825498701915) (lf 3440993) (lf 1532079)) (node (lf 9002857885867424759956) (lf 7584194637) (lf 15435874320) (lf 9002857885867424759956))) (node (node (lf 4765048839) (lf 127008023060679) (lf 8523833435) (lf 15436636262)) (node (lf 33537050976269) (lf 53331750395921) (lf 3391797) (lf 33537050976269)) (node (lf 15906349229) (lf 140202699579599) (lf 3539303) (lf 15906349229)) (node (lf 94905178124558541550665754) (lf 69826572574799) (lf 876572) (lf 94905178124558541550665754))) (node (node (lf 24740957921293) (lf 8560262142083443769540) (lf 1139548160517701820) (lf 15772221512)) (node (lf 3557138469) (lf 22817685524) (lf 3211591) (lf 3557138469)) (node (lf 12819226767) (lf 195719646969892) (lf 3375481) (lf 12819226767)) (node (lf 16980091053) (lf 1657386792662171728) (lf 16107044894) (lf 16980091053)))) (node (node (node (lf 1204357) (lf 680003) (lf 2007267) (lf 1925283)) (node (lf 12147925139) (lf 14832771277) (lf 3293443) (lf 15435915366)) (node (lf 2617548809) (lf 16711885001) (lf 3539285) (lf 2617548809)) (node (lf 12148170899) (lf 136355549880520) (lf 3473791) (lf 12148170899))) (node (node (lf 11074084997) (lf 112163408068740) (lf 3080313) (lf 15772057652)) (node (lf 1220745) (lf 16040730831) (lf 3457321) (lf 139654083887216)) (node (lf 1053944579064430754) (lf 53332690001951) (lf 3539297) (lf 1053944579064430754)) (node (lf 170428463464486) (lf 8389501005) (lf 16643981328) (lf 170428463464486))) (node (node (lf 13355835527) (lf 118211393151111) (lf 17114816731) (lf 16107044931)) (node (lf 10551960982613777399822) (lf 62128917192721) (lf 3522869) (lf 10551960982613777399822)) (node (lf 7449485359) (lf 193520556818512) (lf 3285391) (lf 7449485359)) (node (lf 68723570860085) (lf 110620845065368920025317422) (lf 16912449564) (lf 68723570860085))) (node (node (lf 25840603766799) (lf 12175328519692063703106) (lf 1720444884832075870) (lf 139651399532616)) (node (lf 303109) (lf 1761367) (lf 3408201) (lf 303109)) (node (lf 1450033) (lf 1612349146651181094) (lf 3473785) (lf 1450033)) (node (lf 4228341791) (lf 132507192107241) (lf 12080021539) (lf 4228341791)))) (node (node (node (lf 1335431) (lf 1728707) (lf 2056403) (lf 16644333688)) (node (lf 5838659603) (lf 15906480325) (lf 3449251) (lf 138553901154406)) (node (lf 162730271342600) (lf 14967070931) (lf 3473751) (lf 162730271342600)) (node (lf 1387137825643986964) (lf 876643) (lf 245776) (lf 1387137825643986964))) (node (node (lf 13221798021) (lf 56630687899719) (lf 136905574121656) (lf 139650057355316)) (node (lf 972878684649324680) (lf 14966972559) (lf 3244331) (lf 972878684649324680)) (node (lf 4094009381) (lf 52232909938719) (lf 3457381) (lf 4094009381)) (node (lf 1396149972701069334) (lf 139104396091565) (lf 286748) (lf 1396149972701069334))) (node (node (lf 1122313) (lf 8486430125394151096454) (lf 208915598884972) (lf 16912449603)) (node (lf 319523) (lf 1728595) (lf 3506487) (lf 319523)) (node (lf 4228243471) (lf 23623114832) (lf 3408241) (lf 4228243471)) (node (lf 68723570810909) (lf 140203907735759) (lf 12080021534) (lf 68723570810909))) (node (node (lf 10035389090457605734408) (lf 1925325) (lf 140204578824415) (lf 15772336214)) (node (lf 1368103) (lf 1540282755446259734) (lf 3539273) (lf 1368103)) (node (lf 7583703085) (lf 1071984270166999238) (lf 3219847) (lf 7583703085)) (node (lf 8523341871) (lf 1085498367919587504) (lf 1335363) (lf 8523341871)))) (node (node (node (lf 873787397950718084) (lf 598085) (lf 1728691) (lf 17046986878)) (node (lf 10256777031044682629126) (lf 6376005711) (lf 3383707) (lf 16643981419)) (node (lf 10994736881380318609442) (lf 16913244378) (lf 3211615) (lf 10994736881380318609442)) (node (lf 103915996881045) (lf 1925347) (lf 1597456) (lf 103915996881045))) (node (node (lf 4764803079) (lf 98530627489893313900199942) (lf 2056315) (lf 14362894422)) (node (lf 50029859676187) (lf 62128917192783) (lf 3391789) (lf 50029859676187)) (node (lf 11879686309) (lf 69825364353055) (lf 3408231) (lf 11879686309)) (node (lf 2039993) (lf 1957999) (lf 13422362652) (lf 2039993))) (node (node (lf 9740205138888510980100) (lf 12101424440460528091144) (lf 208915598770236) (lf 117661166649416)) (node (lf 1368227) (lf 6107619411) (lf 3277117) (lf 1368227)) (node (lf 12819243183) (lf 6644342821) (lf 3359091) (lf 12819243183)) (node (lf 16980091067) (lf 140203773255855) (lf 786462) (lf 16980091067))) (node (node (lf 1220629) (lf 1794243) (lf 140204511576254) (lf 139652339056726)) (node (lf 6912532487) (lf 999917878962176198) (lf 3293515) (lf 6912532487)) (node (lf 16174686381) (lf 1071983720075411622) (lf 3441021) (lf 16174686381)) (node (lf 17114325167) (lf 1007715) (lf 14362632278) (lf 17114325167))))) (node (node (node (node (lf 286727) (lf 104466222612656) (lf 679987) (lf 876579)) (node (lf 1946329093) (lf 7315529805) (lf 3227907) (lf 16643981408)) (node (lf 126455515504802) (lf 136903762043081) (lf 3424597) (lf 126455515504802)) (node (lf 483379) (lf 136355549880550) (lf 3383707) (lf 483379))) (node (node (lf 4630683653) (lf 112713432342661) (lf 2039929) (lf 12080382004)) (node (lf 1237129) (lf 100949364644900102929432590) (lf 3522847) (lf 17047576702)) (node (lf 1925295) (lf 53332690034719) (lf 3473761) (lf 1925295)) (node (lf 9002839869819446395028) (lf 7584194605) (lf 876560) (lf 9002839869819446395028))) (node (node (lf 10134560903) (lf 118210990497927) (lf 8523833403) (lf 1925187)) (node (lf 1279055281468424204) (lf 62128917192777) (lf 3424565) (lf 1279055281468424204)) (node (lf 1433647) (lf 122610177982670) (lf 3178861) (lf 1433647)) (node (lf 9224227824150620029082) (lf 69826572574767) (lf 1925148) (lf 9224227824150620029082))) (node (node (lf 42333143965709) (lf 7969930299079227113608) (lf 1139544861982818492) (lf 131954818023496)) (node (lf 368677) (lf 186922480205844) (lf 3227975) (lf 368677)) (node (lf 16040583343) (lf 195720318058532) (lf 3408249) (lf 16040583343)) (node (lf 139100905971885) (lf 1657386792662171696) (lf 16643981342) (lf 139100905971885)))) (node (node (node (lf 1335429) (lf 811075) (lf 2007251) (lf 16107044899)) (node (lf 12147925125) (lf 15906513101) (lf 3326211) (lf 15772467302)) (node (lf 3288653833) (lf 1794139) (lf 3359063) (lf 3288653833)) (node (lf 837768498751226002) (lf 1925227) (lf 3506559) (lf 837768498751226002))) (node (node (lf 13221568645) (lf 1630279) (lf 3080313) (lf 131953475846196)) (node (lf 1777813) (lf 14966972615) (lf 3522857) (lf 138555109113976)) (node (lf 1417261) (lf 69825498701903) (lf 3375461) (lf 1417261)) (node (lf 170428463464470) (lf 8389500973) (lf 16912449552) (lf 170428463464470))) (node (node (lf 11208417415) (lf 127007486173319) (lf 17114816699) (lf 16107724912)) (node (lf 10551960982613777367054) (lf 132505178595529) (lf 3359031) (lf 10551960982613777367054)) (node (lf 4228243495) (lf 23623114846) (lf 3309935) (lf 4228243495)) (node (lf 68723570860061) (lf 110621361578709332567638062) (lf 17046683676) (lf 68723570860061))) (node (node (lf 43432789811215) (lf 1695949) (lf 1720444884832075838) (lf 14362083414)) (node (lf 3557072901) (lf 1540282755446358086) (lf 3424585) (lf 3557072901)) (node (lf 3288719377) (lf 1612345298024710182) (lf 3506553) (lf 3288719377)) (node (lf 8523341883) (lf 132507192107185) (lf 12080930868) (lf 8523341883)))) (node (node (node (lf 1597575) (lf 1859779) (lf 2056371) (lf 16912449571)) (node (lf 2080563207) (lf 15906611405) (lf 3482023) (lf 139653412798566)) (node (lf 162730942447624) (lf 14967070875) (lf 3490135) (lf 162730942447624)) (node (lf 11363464594523139899412) (lf 1007723) (lf 286736) (lf 11363464594523139899412))) (node (node (lf 7231862348606289805445) (lf 56629748359175) (lf 136905573990584) (lf 13422362691)) (node (lf 1269787) (lf 16040714383) (lf 3260715) (lf 1269787)) (node (lf 7315234853) (lf 69825364451359) (lf 3506533) (lf 7315234853)) (node (lf 1515701) (lf 1135039063399415980) (lf 1335324) (lf 1515701))) (node (node (lf 1140924423) (lf 1646665) (lf 1711436586065690684) (lf 16913031292)) (node (lf 417827) (lf 712787) (lf 3522871) (lf 417827)) (node (lf 7449600047) (lf 1859683) (lf 3441009) (lf 7449600047)) (node (lf 68723570745373) (lf 140203907735727) (lf 1597470) (lf 68723570745373))) (node (node (lf 1543675923) (lf 1695939) (lf 140203773386943) (lf 131955757547606)) (node (lf 385063) (lf 122610110881991) (lf 3162443) (lf 385063)) (node (lf 7583703057) (lf 1071984270166999206) (lf 3375485) (lf 7583703057)) (node (lf 8523341855) (lf 1085498367919390896) (lf 13422362659) (lf 8523341855)))) (node (node (node (lf 1089541) (lf 4899512325) (lf 1126034062429536434) (lf 12080144436)) (node (lf 14429642899) (lf 7449747535) (lf 3178761) (lf 16644923512)) (node (lf 1433773) (lf 16913244364) (lf 3318163) (lf 1433773)) (node (lf 134702859460773) (lf 2056427) (lf 13422362640) (lf 134702859460773))) (node (node (lf 1543626759) (lf 98531217785703672605851654) (lf 8523849851) (lf 786499)) (node (lf 12483518610) (lf 53331750412305) (lf 3457327) (lf 12483518610)) (node (lf 15906250925) (lf 105785658228184424664121374) (lf 3424615) (lf 15906250925)) (node (lf 4228358203) (lf 69826572574823) (lf 14362001436) (lf 4228358203))) (node (node (lf 13490004103) (lf 1477220814650114056) (lf 1139548161054703836) (lf 13422559304)) (node (lf 1466531) (lf 14698602707) (lf 3211583) (lf 1466531)) (node (lf 16040468655) (lf 7315431461) (lf 3391859) (lf 16040468655)) (node (lf 139100906021045) (lf 8855513644349823500462) (lf 15435874334) (lf 139100906021045))) (node (node (lf 29139004465171) (lf 1925339) (lf 140203706269886) (lf 15435874400)) (node (lf 6912598055) (lf 999917878962176150) (lf 3342667) (lf 6912598055)) (node (lf 131953275027628) (lf 136905372803303) (lf 3473789) (lf 131953275027628)) (node (lf 139650796044462) (lf 1007699) (lf 786467) (lf 139650796044462))))) (node (node (node (node (lf 9518817198302440767492) (lf 565315) (lf 1666398938913718322) (lf 1925155)) (node (lf 3557007381) (lf 7315497029) (lf 3252619) (lf 16912449632)) (node (lf 126455045701766) (lf 14564384969) (lf 3473749) (lf 126455045701766)) (node (lf 417811) (lf 131957033582792) (lf 3408255) (lf 417811))) (node (node (lf 4630814725) (lf 112163609419970) (lf 3080313) (lf 126455917625396)) (node (lf 1515671) (lf 14027448519) (lf 3375401) (lf 136355548954736)) (node (lf 1532067) (lf 53332690001999) (lf 3490145) (lf 1532067)) (node (lf 9002857885867424645268) (lf 68727060930637) (lf 1925136) (lf 9002857885867424645268))) (node (node (lf 11208302727) (lf 127007083520135) (lf 8255135803) (lf 1597547)) (node (lf 52231030431767) (lf 53331750363153) (lf 3473717) (lf 52231030431767)) (node (lf 3288719399) (lf 139652943790286) (lf 3244397) (lf 3288719399)) (node (lf 1548349) (lf 69826438291535) (lf 16107044892) (lf 1548349))) (node (node (lf 13691617421) (lf 8560262138234951729288) (lf 2089087) (lf 136352864600136)) (node (lf 3557072901) (lf 186922480205844) (lf 3342663) (lf 3557072901)) (node (lf 16040452239) (lf 1892455) (lf 3424633) (lf 16040452239)) (node (lf 1135011022429913260) (lf 1657386792661942320) (lf 16912449566) (lf 1135011022429913260)))) (node (node (node (lf 1597573) (lf 1614019) (lf 2007219) (lf 16107462768)) (node (lf 1237015) (lf 14027432077) (lf 3350935) (lf 131956831289446)) (node (lf 3288637449) (lf 12765696389844703002650) (lf 3408215) (lf 3288637449)) (node (lf 1387141674136125476) (lf 893035) (lf 3539327) (lf 1387141674136125476))) (node (node (lf 11074117765) (lf 47834058006599) (lf 3080313) (lf 136351522422836)) (node (lf 14563844233) (lf 13893165199) (lf 3162411) (lf 139654620758136)) (node (lf 4094042157) (lf 53332689936415) (lf 3391845) (lf 4094042157)) (node (lf 170427658059798) (lf 110016824881924623630434348) (lf 17046683664) (lf 170427658059798))) (node (node (lf 13356032135) (lf 127008023044231) (lf 2072701) (lf 16643981379)) (node (lf 1335331) (lf 132505178579145) (lf 3408183) (lf 1335331)) (node (lf 3154436111) (lf 193520556818512) (lf 3342703) (lf 3154436111)) (node (lf 33538661785629) (lf 140203907735783) (lf 286750) (lf 33538661785629))) (node (node (lf 13825597574) (lf 1679555) (lf 1720444884831944766) (lf 126458199326806)) (node (lf 99517413499013) (lf 1540282755446358038) (lf 3457353) (lf 99517413499013)) (node (lf 7583703087) (lf 128108608413863) (lf 3539321) (lf 7583703087)) (node (lf 69823216705567) (lf 132507192074449) (lf 548899) (lf 69823216705567)))) (node (node (node (lf 1335443) (lf 1613893) (lf 1859795) (lf 16912769148)) (node (lf 5838725143) (lf 8707854109071898083468) (lf 3514795) (lf 16107044971)) (node (lf 162730942431240) (lf 9224371956933029675162) (lf 3539287) (lf 162730942431240)) (node (lf 1387141674136010772) (lf 1941739) (lf 1335312) (lf 1387141674136010772))) (node (node (lf 1105927) (lf 56630687948871) (lf 1121530463204868280) (lf 13423370312)) (node (lf 17044376608787) (lf 1712209) (lf 3309867) (lf 17044376608787)) (node (lf 7315365933) (lf 52232641437727) (lf 3539301) (lf 7315365933)) (node (lf 16711622837) (lf 1080994218401956012) (lf 12080021532) (lf 16711622837))) (node (node (lf 4899020807) (lf 44535120437257) (lf 208915598884924) (lf 17046683715)) (node (lf 811043) (lf 745555) (lf 3359035) (lf 811043)) (node (lf 91277957943850287122137102) (lf 843875) (lf 3457393) (lf 91277957943850287122137102)) (node (lf 11658900734477227884572) (lf 140203773452495) (lf 13422362654) (lf 11658900734477227884572))) (node (node (lf 3422740499) (lf 1794255) (lf 140204511707358) (lf 136353804124246)) (node (lf 319495) (lf 122609976631447) (lf 3195211) (lf 319495)) (node (lf 11216124826914795126800) (lf 1044962122311188646) (lf 3391869) (lf 11216124826914795126800)) (node (lf 11732696719070832476190) (lf 1085498367650955440) (lf 13423108168) (lf 11732696719070832476190)))) (node (node (node (lf 1409359877) (lf 4899512325) (lf 16980582645) (lf 13087703092)) (node (lf 14429642887) (lf 6375989319) (lf 3522833) (lf 16912449643)) (node (lf 1532077) (lf 1826911) (lf 3375457) (lf 1532077)) (node (lf 6936804533563976614036) (lf 1941613) (lf 14362001424) (lf 6936804533563976614036))) (node (node (lf 2617434119) (lf 118211393167559) (lf 8389615707) (lf 1597536)) (node (lf 14631002258) (lf 53331750395977) (lf 3178801) (lf 14631002258)) (node (lf 11611185293) (lf 105785658223678075989245982) (lf 3457383) (lf 11611185293)) (node (lf 4094124083) (lf 62129856897103) (lf 786460) (lf 4094124083))) (node (node (lf 13490004101) (lf 1477224663142154248) (lf 1139548161054703804) (lf 126457259802696)) (node (lf 1859747) (lf 14430134419) (lf 3277119) (lf 1859747)) (node (lf 12819226791) (lf 195720318304324) (lf 3539315) (lf 12819226791)) (node (lf 12685058221) (lf 1974385) (lf 876574) (lf 12685058221))) (node (node (lf 1946329107) (lf 1053962173398220994) (lf 1148555359906676926) (lf 876640)) (node (lf 6912532487) (lf 972895731106496662) (lf 3359055) (lf 6912532487)) (node (lf 1466419) (lf 132506789404873) (lf 3506557) (lf 1466419)) (node (lf 1564861) (lf 1007667) (lf 1335392) (lf 1564861))))) (node (node (node (node (lf 1106053) (lf 581699) (lf 2056437) (lf 1335403)) (node (lf 3556941829) (lf 14027432133) (lf 3260675) (lf 17046683744)) (node (lf 3288653861) (lf 16711885015) (lf 3490133) (lf 3288653861)) (node (lf 12550840499) (lf 136355080093896) (lf 3441023) (lf 12550840499))) (node (node (lf 10000343173) (lf 109964384813188) (lf 3080313) (lf 12080472116)) (node (lf 1777815) (lf 14966989007) (lf 3408169) (lf 138554572243056)) (node (lf 1925307) (lf 69825498701911) (lf 3514795) (lf 1925307)) (node (lf 4228177943) (lf 68727060930605) (lf 16107044880) (lf 4228177943))) (node (node (lf 13355786375) (lf 127008023109831) (lf 17114833147) (lf 1925315)) (node (lf 10551960982613777399830) (lf 62127843385361) (lf 3506485) (lf 10551960982613777399830)) (node (lf 4228259887) (lf 193520556818512) (lf 3211631) (lf 4228259887)) (node (lf 33539064504349) (lf 69826438291503) (lf 16643981340) (lf 33539064504349))) (node (node (lf 17043571204103) (lf 8560262142083443769480) (lf 69826438225983) (lf 138551887888456)) (node (lf 434213) (lf 22817570836) (lf 3375433) (lf 434213)) (node (lf 8781505959783715618958) (lf 1612349146651181126) (lf 3449251) (lf 8781505959783715618958)) (node (lf 1564735) (lf 1657386792527724592) (lf 17046683678) (lf 1564735)))) (node (node (node (lf 1204359) (lf 1630403) (lf 2056419) (lf 16643981347)) (node (lf 2080563219) (lf 14832738501) (lf 3416479) (lf 136354877866086)) (node (lf 162730942447652) (lf 14967087323) (lf 3424599) (lf 162730942447652)) (node (lf 1387141674136125460) (lf 909419) (lf 229392) (lf 1387141674136125460))) (node (node (lf 11074183301) (lf 56630151028807) (lf 136905574121688) (lf 138550545711156)) (node (lf 1777801) (lf 16040845519) (lf 3195179) (lf 139654889193596)) (node (lf 7315267629) (lf 69825498701855) (lf 3424613) (lf 7315267629)) (node (lf 170428463366166) (lf 139104396091597) (lf 245788) (lf 170428463366166))) (node (node (lf 7305658333200028598407) (lf 7896134315035445444742) (lf 68727732019261) (lf 16644595832)) (node (lf 303139) (lf 114912791199944) (lf 3473719) (lf 303139)) (node (lf 7449468967) (lf 193520556818512) (lf 3375473) (lf 7449468967)) (node (lf 68723570810925) (lf 132507192058063) (lf 1335326) (lf 68723570810925))) (node (node (lf 13825851535) (lf 1794253) (lf 1720444884026638398) (lf 14362173526)) (node (lf 94569074278532) (lf 1540278906820018198) (lf 3490121) (lf 94569074278532)) (node (lf 3288702993) (lf 131407143297191) (lf 3187075) (lf 3288702993)) (node (lf 4228243487) (lf 132507192074417) (lf 1597475) (lf 4228243487)))) (node (node (node (lf 1597587) (lf 5167980613) (lf 1859763) (lf 17046683683)) (node (lf 5838659591) (lf 5436465223) (lf 3547567) (lf 16108052592)) (node (lf 385059) (lf 14832845004) (lf 3391835) (lf 385059)) (node (lf 103915996995749) (lf 1958123) (lf 12080021520) (lf 103915996995749))) (node (node (lf 1543577607) (lf 56630687883271) (lf 136904768684216) (lf 14362001475)) (node (lf 32437673631771) (lf 53331750412361) (lf 3326251) (lf 32437673631771)) (node (lf 90673421238059478307602444) (lf 69825364418591) (lf 3359079) (lf 90673421238059478307602444)) (node (lf 16711622837) (lf 1135037413930401964) (lf 1597468) (lf 16711622837))) (node (node (lf 4899086345) (lf 1477224663142154308) (lf 1711436586065690684) (lf 17047249022)) (node (lf 1351843) (lf 679955) (lf 3391803) (lf 1351843)) (node (lf 11879702695) (lf 1053968771877191842) (lf 3482023) (lf 11879702695)) (node (lf 12685107381) (lf 140203773452463) (lf 14362001438) (lf 12685107381))) (node (node (lf 7748434236364146507923) (lf 1925327) (lf 140204511707326) (lf 138552827412566)) (node (lf 843815) (lf 122609976533143) (lf 3244363) (lf 843815)) (node (lf 16174686383) (lf 1071984270166769830) (lf 3416479) (lf 16174686383)) (node (lf 17114325179) (lf 1085497268139327664) (lf 14362001443) (lf 17114325179)))) (node (node (node (lf 4630585349) (lf 630853) (lf 16712114357) (lf 109963242962996)) (node (lf 117657878806662) (lf 7449731143) (lf 3277079) (lf 16913358972)) (node (lf 1925293) (lf 53332690034775) (lf 3408225) (lf 1925293)) (node (lf 9002857885867424759972) (lf 8389533805) (lf 786448) (lf 9002857885867424759972))) (node (node (lf 4764917767) (lf 127007486189767) (lf 8389615675) (lf 15435874371)) (node (lf 14631256219) (lf 62128917192781) (lf 3375413) (lf 14631256219)) (node (lf 15906218149) (lf 140202699612375) (lf 3506535) (lf 15906218149)) (node (lf 8254906427) (lf 62129856897071) (lf 15435874332) (lf 8254906427))) (node (node (lf 109960357789828) (lf 1477224663142137864) (lf 1139548161054572732) (lf 13422649416)) (node (lf 1351717) (lf 22817685572) (lf 3547567) (lf 1351717)) (node (lf 16040452263) (lf 195720318304292) (lf 3252619) (lf 16040452263)) (node (lf 16980091061) (lf 62129856946225) (lf 1925150) (lf 16980091061))) (node (node (lf 3556941843) (lf 1679437) (lf 3162371) (lf 1925216)) (node (lf 127005338427527) (lf 999917878962077846) (lf 3375445) (lf 127005338427527)) (node (lf 434227) (lf 136904835915977) (lf 3539325) (lf 434227)) (node (lf 1564849) (lf 811091) (lf 15435874339) (lf 1564849))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x692358c23105d5 0x11b20cec19d081a 0x1ad60f986b38876 0xb7a35bc2d305d9) (w 0x141435cc45107f6 0x14c424884930af2 0xe7c10c83630a5e 0x7dc0fc81288d77)) (q (w 0x1afe1fd846c8d7b 0x1182360c5770a59 0xbe2230c463080e 0x160c28544638682) (w 0xdac20081ac8d87 0x125429e84d10d8b 0xbc428885130926 0x132a249c23101ee))) (q (q (w 0xcbc35a46c78b06 0x1b2e2bb85748d93 0x1b3e22886cd8a3e 0x4640f880f30351) (w 0x1424184850962 0x1b4e20884748da3 0x1b5623683fd0355 0x6aa36bc40305d9)) (q (w 0xb4c17046d982fe 0x1b762c185808db7 0xf8422886cb0aa1 0x107c21086aa8dbf) (w 0x1b8e1aa83668dc3 0x1b9634183090cb5 0x10a42c085830ac1 0x1ba6223845e8dcf)))) (q (q (q (w 0x1bae285858309fd 0x1ba2376c57109e9 0x1472377c1df0842 0x1bce2c086f18b06) (w 0x156420246f5869e 0xdfc21745598932 0x196c182866a8def 0x1bee121804e8df3)) (q (w 0x1bf629e85570a21 0x140237fc3ff06c1 0x1c0e28f87018aee 0x142a382c51d0691) (w 0x1c1e1a486f18de2 0xbf2384c5270a49 0x1074219470b8482 0x140e2b385028e1b))) (q (q (w 0xbfa387c44708b9 0x160c2b947118486 0x1c561c084368e27 0x1c5e30f83090c59) (w 0x5360a8814d0351 0x6420a8c4cb0351 0x160c2a7471982fe 0x107c20e862e8a9f)) (q (w 0x10a424a856a8e37 0x146c27c45258a4a 0x1c7608c8269096a 0x1c7e1cb83d30251) (w 0x1c86332841f0c3d 0x117a391c2430031 0x12da392c42103be 0x158a25bc119091a))))) (q (q (q (q (w 0x1c6421484c10aee 0x1ca620083608e4f 0xa1e132828704cd 0x62260c5770981) (w 0x131a327c6110c9e 0x644395c5070a4e 0x19d2397c2e30e5b 0x1962398c3050612)) (q (w 0x1cce3988665060e 0x1cd629885570a09 0xd4239bc36105c6 0xc4c1a247398e06) (w 0x64c20182e48e77 0x1ce639c82e68e7b 0x1c8a39fc5270a0d 0x159c2b24723841e))) (q (q (w 0x1d0e38085628e83 0x14ac3a2c5830a6d 0x1d26220846c8e8f 0x160225ac4b50231) (w 0x1d0c212454f8a9e 0x1d2e35f82ec8b03 0x174e2e785d30031 0x1d362eb809d0136)) (q (w 0x6d408081210315 0x159c2bc418b81b2 0x1d460bf818c8e9f 0x1d4e13486ed0a8d) (w 0x159c28747558792 0x159c275450f8b0e 0x97612e84eb8a42 0x120a3abc44708e9)))) (q (q (q (w 0x1425887598abe 0x76c0f181288eb7 0x143ac84f68ebb 0x1b3c1a3475984d2) (w 0x123c2ba84548d9f 0x1d8636684548ebf 0xc9c175476386a2 0x14042bb84e88ecb)) (q (w 0x1da60bf81a88ecf 0x11b23b5c0e706c1 0x123424546f38de6 0xb7c1ff835c8917) (w 0x123624785010a5a 0x14b6364832f0de9 0x134437ac5270a25 0x1dbe073810e8edb))) (q (q (w 0x11423b8c0e70d75 0x21417047738876 0x107c0da84308eeb 0xb1410c87388eef) (w 0x1de607383628e73 0xd423bdc2c3069d 0x57408046cd8d9a 0x4023bfc4770efb)) (q (w 0x1e0e026878181b2 0x142c24c851d0695 0x1e1e16982ea8f0b 0xd2a3c4c2c306a1) (w 0x101c21747618ec2 0xbce23d847705e6 0x6b2225c44b0251 0x149c277478b8eda)))))) (q (q (q (q (q (w 0x1e36164834e89df 0x15e23c7c21905bd 0xfec17045038a06 0x12542bc850708aa) (w 0x124626184c70922 0x120e24284830009 0x19a20a8c49902a1 0x1d9c12c44858432)) (q (w 0xe7c228425985ce 0x12660738190892b 0x130e0ae81570405 0x141e0c8840305c1) (w 0xfc41fa828b076d 0xc9c3c287648f23 0x187a3c9c2d30f0b 0xc411347958432))) (q (q (w 0x12ae24b84aa844f 0x1322269c49709a5 0x1d6c08c4497892e 0x1d6e1ce84508993) (w 0x95a248c491031d 0x12c408c47978586 0x1e6620081a88963 0x11443cdc50305c1)) (q (w 0xb841fd84508f3b 0x1e861fc835c8f3f 0x4a227bc4f704d1 0xfec22a47a383ae) (w 0x123c280857505be 0x15562ab85548a03 0xd441f387a58a46 0x1ea610c82568f4f)))) (q (q (q (w 0x13a20c5c18b0835 0x155c27647ab8d82 0xb0c164859a89db 0x1ebe20e84308f5b) (w 0x11b212cc21904b1 0x11fc00247b187fa 0x155c254447f8902 0x12a63c582ee8903)) (q (w 0xd2a225c39b0895 0x111c23b47b3863a 0x1ede16987648f6b 0x187a3dcc17f0359) (w 0x15d422847bb8586 0x39c088448f891e 0x23418e82fa8aeb 0x1efe0dc84308f7b))) (q (q (w 0x1c6e38d87c186da 0x17223e1c0950bc9 0x142c2c184ff0eea 0x1aba3e2c2d30f6e) (w 0x36433b87c50efe 0x1c6c1b7804d0456 0x1c6e3e0841d080e 0xc1c3bfc1b9086d)) (q (w 0x124238dc36d0e36 0x1aa2248c1d1010a 0xc2412747c18ee2 0x1f1e18484348f8b) (w 0xcf413486ed0a31 0x6c43b682ee867b 0x6dc20f84348ddb 0x1f262be84948edb))))) (q (q (q (q (w 0x19ca3d1c1dd0f45 0x188407387330d76 0xc1c11584230f26 0x18c43e086688f27) (w 0xf8a3c9c3090f26 0x10ba3e0c4690a9e 0x11ec20382ab0f8a 0xbce10782f308ee)) (q (w 0x6e4218841f0f25 0xc2412782a507ea 0xbcc3bf820f060e 0x1e0c0ab804d02ba) (w 0x55e38d836d06de 0x364343877d05e5 0xdb41b78157009a 0xa96255810e849f))) (q (q (w 0xbce26585830a55 0x6441b6c40106bd 0x7cc04a86ec86df 0xfd414583f08997) (w 0x1df617c86208e37 0x11742098139033d 0xeec23441398276 0x2dc05c871c8277)) (q (w 0x153e2a783e48f27 0x97a3e2c3d70251 0x1d3c29747678ece 0x77c34f87a28f97) (w 0x14de38985368f9b 0xbba389c79b08a9 0x3bc0cf479b8dfa 0x6723e7c11d030e)))) (q (q (q (w 0xf1c38e47d181be 0xffc1b547d3878a 0x1f5e1bf84348fab 0xf8c2a9c5670aa5) (w 0x1ad23ecc3690a76 0x14fc1b547db866e 0x144e28984010a4e 0x149e04281d10e79)) (q (w 0x144e17785130dd9 0xd7a297c5670a5d 0xeac07184570f96 0x19841c0869688af) (w 0x1cf639a835c8ddb 0xbaa3e5c39d08b9 0x155c29e47dd8a22 0x1f7e07b836a8a7b))) (q (q (w 0x1e4a22bc1d308ad 0x1a426447e180d2 0x32c05b80b500ce 0x13142934067818e) (w 0x155c29840698a0a 0x14c61bd84368a4f 0x1f8e22f84130341 0x37c20987cb06c5)) (q (w 0x15920d2c1a50342 0x109422a874f8e9e 0x1ada3f2c43b0f97 0x1b9c359450f8a1e) (w 0x9c014819c8fcf 0x10943a182e0804f 0x57402581008e87 0xcdc28787da8203))))))) (q (q (q (q (q (q (w 0x1e4170415d812a 0x1f6e02383748a1f 0x1fa616f850308a1 0x1b6e36d86eb0d6d) (w 0x1bae1bc840f08ed 0x1fae2048417033d 0x68a3f6c2c704bd 0x11da3f7c409082e)) (q (w 0x122c00247f182b6 0x1fce02b825e8917 0x1782289c2310a25 0x13fc16f47f5812a) (w 0x864176850b0b06 0xd541b4450b85a6 0x1fe616987428fef 0x27a2a9c5530ac9))) (q (q (w 0x10ca004c009000e 0x7143e8409f883e 0x1f461aa836a8acb 0x112c23b47fb8462) (w 0x14ee2b3853a8ffb 0x7660f081d90251 0x48608d812103c9 0x112a0f2c4df0945)) (q (w 0x112e23d847907a6 0x402251c2190ccd 0x364082410181b2 0x40e06c8102820b) (w 0x9421edc39707b5 0x84c1ab4251841e 0x896106822486af 0xed2114c20d0451)))) (q (q (q (w 0xe541d943b5872a 0xede1ca83b68767 0x89a077c0d701dd 0xe341d64227841a) (w 0x8e61038238875b 0xf2a11dc2070475 0xe3c1e443cb871e 0x4e60f181388793)) (q (w 0x1f4a092c1250f9d 0x10840d24567871e 0x1b4606786d0834b 0x12244c4890009) (w 0x12b408c4005890e 0x12b62578118890f 0x4da08cc4b30231 0x12ec0aa41378972))) (q (q (w 0x12be26a81c082ab 0x9a20e0c4d70381 0x13d413444b389e6 0x12ee27c82688973) (w 0xa8a134c4fb04d1 0x145c18642a389fa 0x13562ad8404861b 0x12ba202c55d0809)) (q (w 0x160c15144af8b06 0x4de2bb81368547 0xc320e0c5770381 0x15dc26a430d8aee) (w 0x5562ab815489ab 0x1272250c4df0941 0x15bc243449d89be 0x12ce2b784b2890f))))) (q (q (q (q (w 0x12e2256c5710959 0x157c27144b98ae2 0x162a4800489af 0x122208cc5490231) (w 0x146c25d44898a36 0x137e32380188977 0x62139c2730031 0x83400c42118422)) (q (w 0x138e2f78018841b 0x62279c6450031 0x84c00c420f841e 0x9b613680188427) (w 0x6213cc2790031 0x194c00c44f58c6a 0x13ee32b801889f3 0x6227ec64b0031))) (q (q (w 0x190400c45178c72 0x152631e80188a37 0x622abc61d0031 0x16dc00c455b8b32) (w 0x5e00b827c8033 0x9f2006c00d04f9 0x182426f40138026 0xd5e06e835684fb)) (q (w 0x13ca26fc0cd09c5 0x37410944e38c0e 0x13ce2fa84f48427 0x13ea27ac61509f1) (w 0x183427e44f98c32 0x13f62fc851689f7 0x152228bc6010a35 0x17ac2ab451b8bfa)))) (q (q (q (w 0x155e2ca855a8a93 0x4e200cc5b30031 0x39c1b741398842 0x39c394818c86df) (w 0x193a2adc4c10d82 0x1a6c0068013002e 0x14bc1b6818c8abb 0x114c2bf8579092e)) (q (w 0x6aa1b6c0e7073e 0x123c2c2455f89a6 0x4bc142871c891f 0x15be1af8361071a) (w 0x15c631583bb0c49 0x1ac06387e10195 0x149c1af45778196 0x6341fc84c50b07))) (q (q (w 0x16561cf80e706da 0x67a1b6c36d07fa 0x4940c38599805e 0xd7c1fc8450824b) (w 0x1d622dbc6c10d96 0xd822f7c2d705aa 0x1e41ff819d01be 0xed230cc2e705be)) (q (w 0x1b0430c461d827e 0xa4c30e46358e02 0x18e622384788c3b 0x684017813f01dd) (w 0x118422f8413033e 0x61c09281a0805f 0xeec07b8368824b 0xc843a4463d86aa)))))) (q (q (q (q (q (w 0xae415f82688c83 0x191620882fc857f 0xd2a323c0f70fed 0xc7423a464b8646) (w 0x33c08746538772 0x81416f465781a2 0x9041bc47298412 0x1f3e2f782de8eb3)) (q (w 0x10b43e9c4810ad1 0x154e2a9842c8fc3 0x1c0436e86bf05c1 0x1ffe1a5851f0a3a) (w 0xabc400c33f0ab9 0x11ba401c7b50c72 0x117a402c1f3065e 0x1c3c401845f8526))) (q (q (w 0x8f42314803888e 0x201e07a81ac88c7 0x20261aa83bb06cd 0xd420f6c1ed08d9) (w 0x202e216856b0e12 0x203606780d506bd 0x147426986dd0da9 0xe7c1ae480f8a52)) (q (w 0x2046102820b0ca2 0xe341c984530d39 0x20561cf85b69027 0x1a7240bc0cf0c26) (w 0x20661c6839308a2 0x6ec0fa811909b9 0x206e1c9845089bb 0x20760e5843f08a9)))) (q (q (q (w 0x207e0a3814908d5 0xeb2410c3b10e1d 0x1e3a259c4b30a86 0xe34259482385aa) (w 0x5d424384bc8967 0x12f60f581a882eb 0x12f2412c12f0759 0xe441af44bd8306)) (q (w 0x20a6200836a904f 0x206a415c1470351 0x33c088481b871a 0x4b422c482d81a2) (w 0x87c246482f8756 0xfc1b548318752 0x5240a287f6807f 0x20d61e686909067))) (q (q (w 0xd7c41bc5270ad1 0xfa41cc3550856 0x79c0d4403f807a 0xdf412083749077) (w 0x20f635486690d26 0xd721fac3cd07e9 0xe3c234483f86aa 0xf3423d43938726)) (q (w 0x210e1dc86469083 0xf341be824106e1 0x209e1c68826908b 0x832229c7a108a5) (w 0x8408847a18062 0x77c30a87cc908f 0x21261e683768f9b 0x1e823f0c7e10229))))) (q (q (q (q (w 0x6ec0d547a181ae 0xd4e1a983609097 0x78e21081e31041 0x1ae2410c1250251) (w 0x13f2140c2810506 0x19c400b800d0026 0xd3c275825e8d73 0xc0420a837089d7)) (q (w 0x21361be8241079a 0xdc4080840f08f9 0x9041e68849109a 0x97612e8350909b) (w 0x2082427c2d505bd 0x1af422548218eba 0x5dc35e87fc90a3 0x86412d47fd82f2))) (q (q (w 0x21361be884c90a7 0xdaa42ac6d305f1 0x3dc1aa8647053e 0xdf41e6871a90af) (w 0x216e1e687fd10b3 0x157242ec2b50691 0x1aba42fc2cb059a 0x1232430c5e5065e)) (q (w 0x10ec3b04863873a 0x11d4207837290cb 0xdc2433c37b079a 0xf340ab8475081e) (w 0x1502433c37b10ce 0x544252486989a6 0x218e431870e82a3 0x4a2435c2c106a1)))) (q (q (q (w 0x13aa436c17902ee 0x11d435144eb858a 0x35c0cf486f8736 0xe5c437487181b6) (w 0x78e0f186bc90df 0x1172439c4130345 0xd2243ac4130c3a 0x71428048778a3e)) (q (w 0xe7c24648798c6a 0x21ee360835c891b 0x1a5c00b801309f5 0xf9c3d2834c90fb) (w 0x220621e845090ff 0x992441c24105fd 0x1e02442c2870452 0x221e1ba837102be))) (q (q (w 0x9821abc39906ad 0x982015c2670056 0x16640d048898452 0x222e0b183da8b33) (w 0x1c3a446c6390eae 0x14dc228445f88be 0x41c1f145378c7a 0xf8e2aa835f0fee)) (q (w 0x11a231ec2dd0421 0x6d4219488f8876 0x224e1e984769123 0x225610b83a906b9) (w 0x14ce299873f05bd 0xa5e14d829706cd 0x81c10282570c65 0xd3e196834e912f)))))))) (q (q (q (q (q (q (q (w 0xdc244cc33f05f1 0x10a244dc3cd06fa 0xfec3e5489d8e82 0x1496292834a913f) (w 0x11941b8824f06e5 0x22861838432849f 0xc6618d826f0631 0xd2c18dc7090ad5)) (q (w 0xeec21d86de9147 0xeec21d87c0914b 0x229e2c5846e8f83 0xb92454c55507c9) (w 0xf343fe42e58e7e 0x1f6e02287da9157 0x1bc61a586f105d9 0x76410183eb0e1d))) (q (q (w 0xd9a1f5c7b507a6 0x11ba117c3bd045e 0x1e941a848ad8776 0x25435b47a587ca) (w 0x1ac43298366915f 0x1b3422c46538462 0x22c6221846c8d9b 0xc6e212831b068d)) (q (w 0xdca3eac7d50d61 0x229a0abc37102ae 0x229e35883bb0dea 0xd2a459c1e307d5) (w 0xc0c3eb46f38de6 0x22d639e82e28faf 0xd7a45bc21905cd 0x1b9c23548b986aa)))) (q (q (q (w 0x34c0d448bb8876 0x20dc21248bd81a2 0x158c3808728917f 0x1b1c2b048c18852) (w 0x6840c487a09187 0x1f7c31f48c5833a 0x95c161864906f6 0x13b41058205040e)) (q (w 0x141439448c78a7a 0x1dd4395818e9193 0xf4c23d48cb810a 0x25419486f0919b) (w 0x1936460864c919f 0x1e5a460c5630855 0xd723cbc205040e 0xdc241bc427106e))) (q (q (w 0xf3423a423f847e 0x234e2c082de91a3 0x235610582050ed5 0x235e10582070fbd) (w 0x1452444c02b1111 0x149c46a455f8abe 0x81410482df0a0a 0x125c29a48d98c36)) (q (w 0x23760db81a091b7 0x18fa46fc1b91141 0x149c40848e191ae 0x2372472c50511c7) (w 0x1dac30d48dd883e 0x82c10283810eda 0x231c282878e8edb 0x23a608e80ee91cf))))) (q (q (q (q (w 0x4a475c1b90e19 0xbf417f82a705b6 0x12c1818267050e 0xc1c2174045808a) (w 0x23be02582fc91db 0xdfc31988c70fb9 0x22123eec209040e 0x91421784090fb6)) (q (w 0x1daa122c00706fe 0xdec32487970f56 0x1922105c20b040a 0x93c1e6872911ca) (w 0x82c3df8409083a 0x1eae18486330c76 0x11e23dfc70105bd 0x1db23edc4751116))) (q (q (w 0x1ca639485050a4e 0x6ac3b6c8c30851 0x63a445c3fd110b 0x7cc3f3418f82fe) (w 0x62416e80768fcf 0xfca03bc09b0112 0xaa423d415982b2 0x17413148c7854e)) (q (w 0x23c6120837691cb 0x23ce27687970c75 0x23cc319837f11c1 0xc0c21948e18a7a) (w 0x23d6184843291e7 0x235430d88f7836e 0x18fc46b85390d82 0x1d7443148d586fe)))) (q (q (q (w 0x1954408875707ae 0x1f743b286c1063a 0xc1c44b863709d2 0x81c1c281b70866) (w 0x81410486430be2 0xb0c470851107ba 0x81631d88d50c66 0x235c29f84ef0f2d)) (q (w 0x1e5e31d88d50c66 0x186c3cb820b0c7d 0x18ec46a8633040a 0x814184877e840b) (w 0x6dc3d5861a8417 0x195431f8431085e 0x1b0c3a2876511ae 0x18cc161889709ce))) (q (q (w 0x18ec10482070416 0x23b431b420b840a 0x238a102c2050416 0x8164648205083a) (w 0xdd2105c2dd0e15 0xdfc1208887008a 0x19241848728808b 0x107c46c4205840a)) (q (w 0x10c40db88d8885f 0x18ec10488e7085e 0x98a102c2050c66 0x27417f805b054e) (w 0x139e46383f2885f 0xbea102c2050c99 0x53c1e5463385b6 0x18fe13783448c77)))))) (q (q (q (q (q (w 0x6b2326c37b0f5d 0x93431e46558dae 0x10d231ec2ff05f6 0x96a394c309083a) (w 0x4263fd82310212 0x1dfe0f581f10e39 0x21f23cbc39f106d 0x22623d5c697001a)) (q (w 0x74422a47dd85b6 0x201e04b88069023 0x1b0c0d6804105dd 0x25c2b6856109a6) (w 0x134437a86b6906f 0x1fec37e82f089a3 0x8ac17846fd8462 0x1e6e3cd836a85e3))) (q (q (w 0xd2a431c2c304b9 0x8c41b5487d865e 0xd7a44bc0d501a2 0xd8244cc6c1073e) (w 0x33c36088c78432 0xeec1b448c981aa 0x35406788c691ab 0x23660b9865691af)) (q (w 0x137e044808b09bd 0x182a470c5b70ac5 0x225c1dd85f30702 0x238e06a80d106d2) (w 0x6b2473c4190345 0x34c068842b1186 0x23e63c586b691db 0x111c23b815b1041)))) (q (q (q (w 0x7cc10186170272 0x108430280cd03ce 0x4e60db85cd03be 0xca409c84d10361) (w 0x34c06885cd012a 0x108445041398bf6 0x4e60da81390bee 0x183a268c3cd0f69)) (q (w 0x4e609c88218856 0x195c0b481df0405 0x22f40f384ab0366 0x4e609c856d09a6) (w 0x228247dc28504ad 0xc020dbc41f036e 0x135247ec47d0822 0x35406988ff85a6))) (q (q (w 0x23de20f88f69203 0x35406788990999 0x173604a85cc9133 0x17dc06980d1035a) (w 0x184c44c8903836e 0x134c48148998272 0xdec2ff88970a82 0x6dc2fb88990c16)) (q (w 0x14e244bc8f70be6 0x34446a48999192 0x225c3bb48c981aa 0x10ec1938468912f) (w 0x23de3e9811091ab 0x230610c88791181 0x12ac41680570b25 0x20b42b6842a905b))))) (q (q (q (q (w 0x225c30782410be6 0x241644b88209207 0x20b6482882d0ad9 0xbe418e85250bf5) (w 0x240c41685f3060a 0x4a2fdc8970c1e 0x16c17f8287055e 0x1e8c0d084df013a)) (q (w 0x3341b8837502be 0x106420581b30c0a 0xc142fd82db082a 0x238421342878482) (w 0xdf430582db873e 0x225c30780cf050e 0x17ca143c1390c26 0x184c0d982871182))) (q (q (w 0xa1e44b860f0272 0x137e30785cd11d9 0xa1e14385f7112e 0x13522e6c39f1019) (w 0x138425c843d05aa 0x34c17482190472 0xea430185ed0006 0x158c3608361101a)) (q (w 0xa7c09c8613019e 0x15843a2836b06d2 0xa1c2ff80d5120a 0x1d4c1e5400381a2) (w 0x17b408b843b087a 0x20341cf83a90c06 0x4e430985630d82 0x1d141b58369053e)))) (q (q (q (w 0x17fc06a89050ac2 0x17dc48080d1050e 0xe48285630006 0x10dc18486bb0be5) (w 0x93a08bc1b9019e 0x10ec2ff8617079a 0x13fc3a285590ff6 0x102418485f30f1e)) (q (w 0x34c0688431086e 0x182c0dc82d301aa 0x22643fd4117822e 0xe041bd85f30bfe) (w 0x6e4101413981a2 0x1dbc0e281e702d2 0x205c2538595117a 0x17a422680d301a2))) (q (q (w 0x45c09c860b0006 0x634227835e822f 0x158c24b86c11202 0x33c069842b0ada) (w 0x183c00185e901aa 0x113c4064117822e 0x17a406780d3031a 0x133436084c10006)) (q (w 0x45e08b84cd1202 0x17ca143c1c50405 0x23242ff837f11ae 0x156430b85390a56) (w 0x34c21c844709aa 0x1cd43c7429f81aa 0x135616988d7089f 0x6340f38169050d))))))) (q (q (q (q (q (q (w 0x12ac24b88bd0cae 0x17a406780d309a6 0x7e40ec42878006 0x185c1dc845d0f6a) (w 0x20344718369073a 0x17fc14385350a82 0xa7c26a85f306fe 0x33406881390c16)) (q (w 0x107416980d50c0a 0x10c408b861309be 0x45c30984df083a 0x762066c4df0372) (w 0x102412740d187a6 0x3561bd83cd0862 0x10da08bc72b05c1 0x6e406685f7060e))) (q (q (w 0x14d40dc82868273 0x4e41c085f311ae 0x12ac46c85928273 0x23ac30985cd0a6a) (w 0x182c06685f7060e 0x2142d840cd8272 0x17a406780d30322 0x33441040038006)) (q (w 0xe00184c10ac6 0x1c2a066c09b0415 0x107438740cf860a 0x33618280cc81a7) (w 0x117a09cc37f0e51 0x1084017420b888e 0x93e138885a805f 0x22ca143c327114d)))) (q (q (q (w 0x39c393429f8842 0xadc02a87ce88bf 0x21c12b825b057a 0xd543b5425b8006) (w 0x1cc01f84c889ab 0x6440c681470376 0x125c3b481ad021e 0x3dc0bf84d30956)) (q (w 0x4b40c644c98006 0x12ac24b84c9021e 0x43a264c0f702fe 0x3dc419815302a2) (w 0x1cc24441518c8e 0xd840d68023007e 0x130436086c70322 0x8140bf84a7094a))) (q (q (w 0xc07b80e706aa 0x132400e819080e7 0x137e102817f092e 0x122421e82d70809) (w 0x7c14283df104a 0x14d41b0835f0ade 0x444087803909be 0x12d4243854300e6)) (q (w 0x3dc1b58857040a 0x39c0bf815106aa 0x1ce0018647071e 0x12cc21f85ef0809) (w 0x10120a8c003050a 0x1cc0a8844505aa 0xd841af83df025e 0x215c10284df0a6a))))) (q (q (q (q (w 0xe40878647071e 0xd5407b836b0222 0x15341cf83c882a3 0x6ec0f88135096e) (w 0x114422a822d0462 0xbac35984690726 0x1cfc36186dd0afa 0xb4c10c82df09fe)) (q (w 0x3ac0c8422d8006 0xe4e3b382de81d7 0x1fa21efc2d30432 0xd661fc83ff06b2) (w 0x149c084c10906c1 0x13fc282874509da 0x10161aa82d30f1e 0x1952222c29108c1))) (q (q (w 0xd82259c6c70d86 0x1c4a2a1c19111b6 0x6a22a6c3fd0806 0xda22b7c1bb037a) (w 0x5240a3857d8f32 0xd5411883668293 0xbec155873a86cf 0x146419d42ab85fa)) (q (w 0xe841ae433b8972 0x6b210bc3ff042e 0x202a28cc091030a 0xca433c4593858a) (w 0xc9c2f34595865e 0x1d2a2cac5950bae 0xcde04a833703e6 0x16c61bc83970f89)))) (q (q (q (w 0x173616482c50cc5 0x4c00680170aad 0x86c2f745e98b4a 0xc1d282e105ce) (w 0x5140a783e48bdb 0x17ce07382da828b 0x6ac0d4803d0131 0x12c02682fe8bef)) (q (w 0x10c02382fe8bf7 0x153e2a7846e8087 0xd7c14283a30e39 0x11aa142c00306c2) (w 0xc03345ff9116 0x180e001879280cf 0x11fa2b3c0030acd 0xc002447f8006))) (q (q (w 0x17be00185ee800b 0x120a245c0030915 0xc24444838006 0x12d600184b48913) (w 0x12da2bbc0030aed 0xc25844b78006 0x121e00184868963 0x462256c0030959)) (q (w 0xc38e41198006 0x5d600181748c0b 0x1dfa26ec00309b9 0xec06440038006) (w 0xc3c1a2403b818e 0x183e24484b48c17 0x184e33382c50b55 0x146a23fc47f0935)))))) (q (q (q (q (q (w 0x19fc00b800d0026 0x195624582688c2f 0x111232bc0790e85 0x5fc24c428f851e) (w 0x141429384d4888b 0x1ed2389c8b70432 0xea430240d181a2 0x10c37d471d887a)) (q (w 0x13da2fdc09d0bf6 0x3237dc325063e 0x1c04283472990de 0x141e2b68563092e) (w 0x45239ac0f10edd 0x1e43fc473b81ce 0x13dc26b823a8e87 0x10ac152856c8e97))) (q (q (w 0xe6c210845c854b 0xc9c1164753872a 0x21ba3b3c43b045b 0x1dfe13d82770686) (w 0x1e4e21587d30225 0x1da23ccc41d08b9 0xa1c3bf47c581ee 0x198430b867105a6)) (q (w 0x9dc1388309060e 0x11aa143c1e704f6 0xe6c3cc477f8ace 0xccc2b34799872a) (w 0x18123e7c46b0d66 0x7fc23b47d3874e 0x44a3f4c39b072e 0x21f42ef47f981ee)))) (q (q (q (w 0x1a8c212856b0e12 0x1ca406c67f0fd2 0x1f140c681eb026a 0x1d1436384c102fe) (w 0x129c360835f094a 0x1a8c40bc35501ce 0x3dc08748218fd2 0x20860b480e71042)) (q (w 0x9dc13d81b70d71 0x2084314482d84e2 0x2036406869b105a 0x48c34f87cd0f31) (w 0x185c11686608f33 0x1e6421d809f0612 0x1a8c13d827704e2 0x23fa04fc80d0fd2))) (q (q (w 0x120c25884430306 0x1fdc1b583c7046e 0x38c26987450a32 0x15b42b1856101d2) (w 0xe2c07b842b054a 0x1a8c0b483550c86 0x27c34d880d0fd2 0x3dc40b810e813f)) (q (w 0x27c314822d81ce 0x27e3f486a302d2 0x27c41081b30c51 0x1a7c3e68752813f) (w 0xb142d242a58246 0x1c043cf45a58cc2 0x55c30b47538d96 0x1e641bd817a8f33))))) (q (q (q (q (w 0x47c215869b0f3f 0x9dc1388123072e 0x27c345839904f6 0xe5c08f879e8f9b) (w 0x9dc13d83990246 0x1e7e04f868b04e2 0xdf433080570e75 0xe5c1cc83728e77)) (q (w 0x5a439a809f0d16 0x1cd63e6856d0956 0x9c40b4873b0bd1 0x27c345827b04ee) (w 0x1fa6073818c8e77 0x1cec091811f02f5 0x1f3439a856d0956 0xcdc23b86a282f7))) (q (q (w 0x1b0c36e83970736 0x7fc33887cd0ac2 0x16943d441ff8bbe 0x15ac277822b0cfe) (w 0x7fc12086610f9a 0x1e020ffc09f0d16 0x86433045a58096 0x19c417382d1019e)) (q (w 0x1e04025874305c2 0xde43cf869b0246 0x1a2c3e685630e02 0x7fc1cc8397013e) (w 0x8040ce404b80f2 0x3c408780df0096 0x15b40d984ab06f2 0xe5c0bd87cd0c52)))) (q (q (q (w 0x27c34581690732 0x1ec40d4404b83fe 0x15b42b084d30dba 0x4c409a835e813f) (w 0x8e424584e48247 0x7fe10c84d482f7 0x162272c2310fa9 0xe6c23b447f88fe)) (q (w 0x20a40d44735872e 0x23ba39dc4d30e8a 0x1d14272404d809a 0xefc30244e58d86) (w 0x1ce3a380728e87 0x73c0e480e71172 0x1a8a3cfc39f06da 0xb4c11884770f0a))) (q (q (w 0x19fc3388661050e 0x1e6418383090d16 0x9ec13b82710736 0x12c1f886970732) (w 0x6e421b8395072e 0x9ec13883168097 0x10741cd839508b6 0x45e1698116850f)) (q (w 0x8643c783590e79 0x237c33882d30d76 0x19841bd8697073e 0xa1c34f804b06fe) (w 0x194c3db86a286b3 0x1e3c27f86c30e8a 0x19c4330823105a6 0xd541cd88df0612))))))))) (q (q (q (q (q (q (q (q (w 0x41c1b443958866 0x161c360853b1172 0x1a2a329c7c10b0a 0xf8a1acc359072a) (w 0x15e42bd87450a5e 0x1a5a1cac3550ae6 0xdfc1bd86610ee2 0xbcc3e243e38096)) (q (w 0x12c376821909aa 0x1a8c23b81e70f3e 0xf8c34583970736 0x1a7c1ac841f0c52) (w 0x1d1426442f3850e 0x1c4c29a852b010e 0x1bb410c84d501ce 0xd5402586430716))) (q (q (w 0xe7c29b404b8d16 0x1a2c179843b0096 0xd6420f862907c6 0x1012025c2870d3e) (w 0x12c33f42878432 0xb0c19383468097 0xe8c1d0860485e7 0x1144281878e86b3)) (q (w 0x12602482508717 0x632025c1b90095 0xf1423441818302 0x8841b0439b8656) (w 0x8dc3e843a181d2 0x1b2c24a40f981f2 0x41c45c43a38876 0xe9422841078fee)))) (q (q (q (w 0x12c407a848287c7 0x4ee21d813a880b 0x11a61aa82190f2d 0xf8e2b186cb07c5) (w 0x1b7436183370bbd 0x1a6c351842d0ac2 0xfe41b443378096 0x69c17885b08993)) (q (w 0x49c304811f01e2 0x6ac07b868b0732 0xca404a84b30dae 0x1b0c2b684d30cfe) (w 0xcdc21285df0ac2 0xda208fc04b0d36 0x127a093c14b02a6 0x19fa0d3c5f7000a))) (q (q (w 0x10b42b587090696 0x1a2a178c04b0d36 0xe5c07880f70eb2 0x4d41f343378732) (w 0x9541a3436982e2 0x137c088425584b6 0x18d212dc0e706aa 0xdac34543978432)) (q (w 0x6a411582410802 0x19c4182833705fe 0xcde178831d023e 0x177a1ccc2190dfd) (w 0x19fc39a86a3065e 0x230415244d585e2 0x79c19b86610366 0x134c2b0874509aa))))) (q (q (q (q (w 0x12c34d842d0ada 0x170c0428444854b 0x18a4215856d092e 0x12e025869b054a) (w 0x19fc2ef832f0e51 0x26c13e82f1063a 0x47c338804b013a 0x12e13d827104ee)) (q (w 0x44a08fc0870905 0x9c611d80390082 0xb7a13bc0970915 0x10f43e5427b843e) (w 0x14641c7865484fb 0x442152c0f70c8e 0x136c0fa40418082 0x75408c84d883eb))) (q (q (w 0x75600e88468233 0x8600e80210229 0x12c208ac37d1091 0x22bc2ec42f182d6) (w 0xcde21585610d86 0x22c20f6c44303d9 0x38436844d583d6 0x149419b44d982fe)) (q (w 0x5c40b684b0866f 0xbc60b782f082e3 0x15620c0c1c90301 0x11420dfc1a9037e) (w 0x6cc0ce44db87fa 0x10601c804089bf 0xf4281c0370221 0x1512020c04105de)))) (q (q (q (w 0x12c35e45378906 0x4a602581288b63 0x1e8a2e1c04b0f21 0x12c0ec45df8096) (w 0x17de025875c83b3 0x4a006c04b0019 0x12c00b40138096 0x182602587fc802f)) (q (w 0xa7a314c04b10a1 0x12c1f5429f8096 0x190e025886c87d7 0x22aa0f1c04b03c5) (w 0x12c02246618096 0x12e02580d0808b 0x11fc08584bd05e1 0x6fa068c2050906))) (q (q (w 0x8ec177410b8306 0x8ee0068548837f 0x16dc178c56508b1 0x18140f4833a897b) (w 0xa940df433b8006 0x12d20dfc0010122 0x6bc0718271028e 0x10407c82ef0306)) (q (w 0x120c04b883701ea 0x1bec25d84d7037e 0x12ac2698325063e 0x15843a286c30ada) (w 0xcc42ec41bf8856 0x3dc14e874b054b 0x4048851905de 0x13da000c20505a6)))))) (q (q (q (q (q (w 0x8142ec83350662 0xa9419d431f843e 0x38c14e8271028e 0x10407c82ef035e) (w 0x135c241809701ea 0x43a284ab063e 0x87c1028221037e 0x158c380878f05be)) (q (w 0x134c2b086c305a6 0x619b842b0ada 0x145a07cc01709e9 0x6fe00680170026) (w 0xcdc2ee83290cf9 0x1b2c25e40018002 0x9c61cf84250ac6 0x95e14e829904ad))) (q (q (w 0x8ee00b80130475 0x11f214ec0850b79 0xa9620981870e3e 0x3e2177c3fd0319) (w 0x115207cc00d0026 0xd541b042ef85de 0xc961cf8362863f 0x3400b80130031)) (q (w 0xc3621e830c8663 0x1f8a19ac2c10ca9 0x183a19bc42103be 0x98a19dc07f010e) (w 0xca435b44bd8446 0x77c0ce44f7812a 0x69629981a48acb 0x14ce10583b501a5)))) (q (q (q (w 0xbce3c7870305e5 0x1f4a338c0030efd 0x1cf416f43a5874a 0x1cfc1fc87c88cff) (w 0x1a2e1cf82df0cfe 0xf22142c3f90509 0xc3c18b4697829e 0x1a7e10c867e8d37)) (q (w 0x22d2351c3290ba1 0x13a43d446bd80f2 0x1a2e10c868a8da3 0x181226ec14b09b9) (w 0x1c1c35846d7903a 0xb241a846ed8586 0xb8438183468df7 0x8dc11a86548dff))) (q (q (w 0x1c0e07e860e846b 0x64a2afc55f0d6d 0xb8c39587370802 0x3f411b84a885c7) (w 0x1c1e09881188953 0x1d5a389c0850b95 0x1e1c1b3831d0772 0x8643df850d0a72)) (q (w 0x5421b3c23105a6 0x12fc110871f8e8a 0xd5440b81910a86 0x1362394c17f01ce) (w 0x1e2c17644d981ca 0x54443480d08e57 0x39c11688170222 0x12a2068c0f702fe))))) (q (q (q (q (w 0x1fc06884a9812e 0x5fc1698729010e 0x64412a811081a3 0x146425481eb09b2) (w 0x13b428e80f70f8a 0x134c25584970e02 0x145428685110d86 0x5fc16983270eca)) (q (w 0x132c2ec42558462 0x344118825501ee 0x3460bf820505a6 0x95607382190e5d) (w 0xa74254c17f05a6 0x25404285ae8997 0x157c0f985ae8a33 0xc9c25480850a32))) (q (q (w 0xb82254c17f0996 0x16fa265c0e70e5a 0x132a09cc5b90272 0x4e2265c17f05a6) (w 0x34425484cb010a 0xb4c17940d18372 0xbce02b87ec8273 0x1c7a254c2c50fe5)) (q (w 0xd7c29a852b0956 0x14660bf835501ce 0x16e21f7c3ef0c11 0x1de22afc8eb0612) (w 0x864387839d089e 0x16c41eb8476889f 0x16fc2d9871f83b2 0x113a394c44703c2)))) (q (q (q (w 0x1c4c1b38729083a 0xd9e042855f05a6 0x1074387839d06dd 0xdbc0f0871e86df) (w 0x23ac18485f50cba 0xfa43ed436f888e 0xc5c13a830f08ea 0x1074387820b0dd2)) (q (w 0xfac1c2430f888e 0xd9418781e10b62 0x141424b852706de 0x17d433487750a12) (w 0xb4c47584310612 0xdbe2af81b9083a 0x39c39b840104a9 0xdbc1698253090a))) (q (q (w 0x1074169844e84ab 0x86407382e287d3 0xb8e16983e9038a 0x6e420e830f0861) (w 0xdbc1718254861f 0x42a068c0d106ce 0x3dc0d8410b8d8e 0x14541bd84d30cba)) (q (w 0xa4c09f86b7076a 0x175422e81f3012a 0xc9c46e817d0826 0x19a40ef8337033a) (w 0x10c418487170dca 0x6e420e842311d6 0x95606888eb0156 0xb8e31181390c55))))))) (q (q (q (q (q (q (w 0xcdc0ce887511b9 0xb8e0dc841d05c6 0x18940d2c2190349 0x14f4084433786f6) (w 0x143428886c109da 0x188c3ca876506aa 0x426118825305a6 0xb4c1718337034a)) (q (w 0xb8e0dc841d0862 0xb4c17181a50c61 0xdec31542e38372 0x188c08481390c4a) (w 0x10c417181df0c62 0x23aa084c1b9083a 0x34412a81090156 0x4fc05585648213))) (q (q (w 0x77c14f870f0a66 0x107421187170bea 0x4e60dc88eb0612 0x188c19480950a15) (w 0x4fc055819d0ba2 0x1c3c18780d50a66 0x4e40dc88eb083a 0x18ac376862484ab)) (q (w 0x1a8c23b83eb07ae 0x17ac31181d90b62 0x4e412a81e103be 0xb4c08484470372) (w 0x1ada068c0d1083a 0x2142e040918122 0x42410c88b48213 0xb4c47583090cbe)))) (q (q (q (w 0x4260688391071a 0xb4c0d282190d79 0x197a09cc391071a 0x77c38681390612) (w 0x3440848627036a 0x42608b819081a3 0x11b41e183c10509 0x1ed208bc1ed08de)) (q (w 0xe840a8413987ae 0x133c36084810a7a 0x5fc0738355099a 0x178c16988ce8323) (w 0x56c1ed41a58d06 0x406881a482b7 0x7842d8813881a3 0x4c279413983b2))) (q (q (w 0x19920ecc017001a 0x8fa0f6c37b06fa 0x6443e2423f879e 0xa1602d804e84ab) (w 0x106253850d0081 0x632171c3bd0e85 0xc142fd430f81c2 0x8fe1be823e866f)) (q (w 0x11fa1b3c2090bdd 0xe341d2436f840a 0xd661c68358874b 0xb8a11ac2070469) (w 0x3ec0a442e3871e 0x526073815081f7 0x17b206dc0db0549 0xc2421b4151871a))))) (q (q (q (q (w 0x1d142408148854b 0xfa60f38576876b 0x76e21081db0249 0x187a227c0f70a25) (w 0x18c223fc5b9010a 0x3410944858e26 0x12d2285c013002e 0xd0a289c1c7039a)) (q (w 0x1da2137c26b04de 0x13a299c1f101e6 0x92e12583790566 0x1222159c0e706bd) (w 0x144e289807b0102 0x3aa2afc17f0fd1 0x2040a440eb8102 0x1304240853d0932))) (q (q (w 0x2060bf84cd099e 0x9a20a4c4e70685 0x4740fd42d985b2 0x16c402543438236) (w 0xec4069404b83c2 0x1262025c04b0b62 0x14d4255849703aa 0x5fc07385191172)) (q (w 0x3dc3fd40d381ee 0x3a410e836083ab 0x12ac07b825a81d3 0x876073882703c3) (w 0x81e103820905d5 0x9da104c8710bd5 0x109a048c2070122 0xb340064207813e)))) (q (q (q (w 0x12c1f5425b8596 0x45e3a481168097 0x1cda13bc2190919 0x39c10c85430806) (w 0xd863a7842685d7 0xbe21d8c3070e19 0xac10643eb8816 0x80c0e186428057)) (q (w 0x101607984048903 0xdc205bc0b70381 0x1aaa0e0c3730f06 0xdc62f180d102ba) (w 0x20fa1b9c0d10c41 0x3442fc448d8432 0x139e06886b8899f 0xbe428cc41506f1))) (q (q (w 0x170646187688acb 0x17b60f9876d035d 0xd122f7c41d11bd 0xc4617f82fd0622) (w 0x194a158c2b100dd 0xe7c1aa813b0776 0xd160dc862c8277 0xbe2187c1cf061d)) (q (w 0x84417c45fb8832 0x22fc2294653841e 0xe92229c89d0af2 0x1af640e8455087a) (w 0x90406c80dd06e9 0xcfc11d46e98bf2 0x1bb6426823b8682 0xc14130804d0055)))))) (q (q (q (q (q (w 0xa92015c241019a 0x135c25842a58702 0x42c25644d78472 0x8e611c836709c2) (w 0x38c45c812f021d 0x158c360856d0956 0x6b40c184ac825f 0x8e41e5803f0a8e)) (q (w 0x15b426985610002 0xe403a817a8797 0x49c3fc81af0352 0x12ac26980f701f6) (w 0x1ed424a861480eb 0x6b40d783fd03ce 0x1d411c83cb007e 0x158c2b084d30d96))) (q (q (w 0x181c2f884270ada 0x4400a84f90002 0x1f4442b83550016 0xfe32383b901ee) (w 0x5ee06e80d906f1 0x5fc03f8087034d 0x47e03f811e834f 0x1812270c2d705c1)) (q (w 0x17c41ff82d5024e 0x1d140f047138c0e 0x10ac0f0c56d0ac2 0x6b2394c6070e3f) (w 0x25407b817f0322 0x7fc0f480728e5b 0xa942fa407384aa 0xe7c1d584fb00e6)))) (q (q (q (w 0xc1c386861501a6 0x2c00a872d09fa 0x1ce0dc85cf0022 0x2c03987290c9d) (w 0x17e2039c011002a 0x6e415240d38002 0x17f436485ce8e53 0x6cc46045cf8dce)) (q (w 0xb82396c6150bd6 0xeac01f4735913e 0x71428084590442 0x20c42b087450d96) (w 0x6c201fc4250ac6 0x3f404981d30e26 0xd9c201889f103a 0x1e411082e10032))) (q (q (w 0x20c401f819d0c32 0x1b0436587450ba6 0x158c2b084d30e02 0x1cb430384250ada) (w 0x17ac0d986150b9e 0x5400580d700e6 0x108410440198022 0x17e201fc5eb03be)) (q (w 0x3f630881b7050e 0x17ac0d9803f0032 0x23d42fa420980e6 0x64308841f0412) (w 0x1cc2f581b3007e 0xcb414b83468033 0x1d1438485d306aa 0x6421285610ad6))))) (q (q (q (q (w 0x1ce0058011002a 0x158436087450439 0x826215856d0ac6 0x185420f879f0a91) (w 0x1ca438684330c1a 0x17d403986110612 0x1ce008800b002a 0x6442b874703fd)) (q (w 0x1cb407e421d80e6 0x8742f5803f00e6 0x1b9c44740738bfa 0x15843a2885681fb) (w 0x6e4327842b0032 0x2c008801500e6 0x1ce0e8836c8033 0x876161827710ed))) (q (q (w 0x186606885cf8c2a 0xc6a373c0010c9d 0x23ac2e7431b8586 0x13f418d8611060e) (w 0x4400580150c32 0xf9c086825e8b9f 0x1aec1cf84e90aa2 0x43610c82c304ee)) (q (w 0x43430a85ef099d 0x85c00e8654821b 0x17c43c788b705ae 0x1c0442786c10c0e) (w 0xe42e782570ac6 0x15ac277825f0f52 0x864086864f085a 0xb0c008800b002a)))) (q (q (q (w 0x4361bf84368073 0x85e00c81b90c02 0xfe2f581b3007d 0xfc22f80850b65) (w 0x4400a800b0c9e 0x137c2f9854884af 0x95c30a80d7038a 0x2c00a864f00f2)) (q (w 0x6cc13844cf8022 0x193c267836d0bd6 0x185400880150016 0x158a138c07904ae) (w 0x9c41cf84290ea6 0x2c32782570c2a 0x160a12bc011002a 0xed4262427187f2))) (q (q (w 0x85a1dac17f097e 0xe42fa82570612 0x160439a40398bfa 0xe7c10c8452842f) (w 0x3c41bc851684af 0x17fc0d783b90776 0x83c1098301011a 0x185a229c0390422)) (q (w 0x9e4180874d065e 0x8441368273041e 0xc6c27944cf85d2 0xc1c18286170c9e) (w 0xe4136827904e6 0x7cc3a6431b863a 0x83c17e458185d2 0xc6c2c080390422)))))))) (q (q (q (q (q (q (q (w 0x84410785810602 0x62c386431b8072 0x13d421c8379083a 0x1acc23685170772) (w 0x83c10988ad08de 0x15220c5c0390422 0x16060da81ab02fe 0x1c3427a843b0929)) (q (w 0x161426986cb0b02 0xbf4046818b0b1a 0xe418d8211041e 0xc74267418b860e) (w 0x114a0c5c0390316 0x15b4269831b063a 0x114e0c5864f0852 0xee41bc80f1013d))) (q (q (w 0x114c456846f0a2e 0xc6c10782130852 0xc6e01c818b0c9e 0x62c229c4250c9d) (w 0x62e18d85870e82 0x7641bf879f0a2d 0x10dc2a4831d043a 0xc1c0db84f50ca6)) (q (w 0x9cc30b81b90762 0xc6e01c826d04f2 0xc7430b88a308a6 0xe4136827904e6) (w 0x22341c488868763 0xc14279827709ea 0x9cc10983dd0ac6 0x83c1d882f90636)))) (q (q (q (w 0x62c27c80390422 0x62e18d864f0856 0x9cc0c580010d71 0xc6e01c827904da) (w 0xb843ce82710a09 0xb240b983e684e3 0x9c404283308713 0xb4c27a839f01ce)) (q (w 0x9cc0c586b909ce 0xcc601c827904da 0x9b4139830903b1 0x15221d8c03904f2) (w 0x15741d883311122 0x9b413982790636 0x107c373431b8072 0x9cc0c586b90636))) (q (q (w 0x152401c827904da 0xb4c1c5431b8662 0x1ae427384f5073e 0x9e413682730316) (w 0x19fa198c31b0072 0xe7c10c833107f2 0x13d418d86b905a6 0x9b413c818b09ce)) (q (w 0x1b420c5c03904e6 0x1a7a18dc2c304ee 0x158a198c3fb07f2 0xcc422843a38746) (w 0x1eac006818a8663 0x130436582ee8763 0x114e0e888ca85df 0x1c04360839905bd))))) (q (q (q (q (w 0x13061aa85428733 0x1162267c1c90809 0x13022a4c1d3074e 0xa0440544c181ce) (w 0x160619388648503 0x1b7c2a883f910f5 0xdca1f0c39f07c2 0x15f21b9c62f0bde)) (q (w 0xf822c1c4d30a76 0x13bc3f945b38772 0xee4323853f0b2e 0x11d418e821c8b9f) (w 0x55a2f8c373080e 0x10c61bd84310812 0x8ac12088090c49 0x18942b883948be7))) (q (q (w 0x1d142f983eb0fae 0x18ac1cf83030ae6 0x4ac2d845f386e6 0xb8e1dc82e308ee) (w 0x56e23b815b0405 0xb4c2e880950de1 0x10e43b045ff8d46 0xdec38d823a8c0f)) (q (w 0x17ac1e688670cc2 0x134c41d46158c46 0xe4c27884770806 0xb1402b84a90b9e) (w 0x228420380f70b2e 0x94c30a86250f2a 0x16ca1c9c62d0c46 0xdcc12985f10f2a)))) (q (q (q (w 0xe4c31588a10586 0xd321c9c62d0c46 0x5b438486050572 0xe543ec853f0a92) (w 0x10f421f82e30c8e 0xae607b8355073e 0x180c11c81e70075 0xefc1b583a108ee)) (q (w 0x1d1429783b9077a 0x15cc2bc839503ca 0xae424a84570afe 0x8ec2e8827f01ee) (w 0x18943ed8355063a 0x18ac1bf8463073e 0x1c5421b84070816 0xe4c30f830311e6))) (q (q (w 0xba42f586270c36 0x18b41b985b50c46 0x188a01dc62d0372 0xec31082398bfe) (w 0xae61d580028077 0xeac1d4856f0ce1 0x1b2c2c4845108aa 0x150429c853d09a6)) (q (w 0x160c2c342e38876 0x1eea1c9c46b0b1a 0x114445283958be6 0xc74190832b074a) (w 0xe4c0f881eb0c36 0x4ec31583730876 0x7c631580f706e6 0x7c431083270275)))))) (q (q (q (q (q (w 0xd1431683730c56 0xb8a0f8c03b0c62 0x1c042c488230736 0x187c3fb85390a7a) (w 0x189c30d81f10e2a 0xd1431683730876 0x7c607b803b0c62 0x14e417187011045)) (q (w 0x614074860e85c7 0x156408585270756 0xb5427f85050716 0xae4246410b9046) (w 0x134c29381af112a 0xae61aa85090a0a 0x1b0441880e906cd 0x1e3c20181ad099a))) (q (q (w 0xbf4046810b0572 0xb8c1b5822b0466 0x189c30d84330816 0xdcc30f80f70876) (w 0x24416c410b86aa 0x1bd407488950d62 0x139437e853f0a56 0x42c310832703aa)) (q (w 0xf1c38a861f06aa 0x3dc0f88571078a 0xdcc313861b06ca 0xec31883450c5a) (w 0xe7c3ca835c8123 0x186c25d854b0792 0x187c1b988950c4e 0x149c2bd849481d3)))) (q (q (q (w 0xf041b9843b01d2 0x10ec23386ce81d3 0x6a413b84cc8217 0xf0c07484010216) (w 0xdcc1cf861f0586 0x3a419086ce81d3 0xb0c1b9839f0876 0x18ac01d86310c3e)) (q (w 0x24431283b90862 0x10d2074c62d068a 0xdca085c1570812 0x42c1bf861f0636) (w 0x18941dc84310c56 0x8ac31683450122 0xc74193877c82af 0x55c1bc8415043a))) (q (q (w 0xdfc30f80e901e2 0xee4218862b0216 0x244312803b0c62 0x3a63168373068a) (w 0xdcc1cf85310c55 0x18c421d848e8217 0xd1408583730076 0xe5436f41578c5a)) (q (w 0xc74298862b092a 0x55c46a888f0c42 0x24431280e90216 0xdcc01d86310876) (w 0x1882048c3450c5a 0x18c41b98767060e 0x1c5c31680910076 0x1bb201dc6230122))))) (q (q (q (q (w 0x2462f5866110b2 0xdac42b80750795 0x1b043a283a10c8e 0x15b42b18561025e) (w 0x186c13f83550856 0x3dc12983dd0c4e 0x188431880910c4a 0x215203ac03b0472)) (q (w 0x191c3e883b90456 0x10ac2b0874501ee 0x8ec01d80910c4a 0xc1403a82390c42) (w 0x1d611c86210c62 0xe1a048c41108f1 0x165a074c3f7079a 0x13bc31182190952))) (q (q (w 0x187c01d842b0ad6 0xaec1a3407580ea 0x55e19682688217 0x17420eac2b51015) (w 0x3dc10341f1865e 0x87c0718604840f 0xf0c1e0835906ba 0x1354313861b022e)) (q (w 0x11b422083f908de 0x10942b186c103e6 0x8e635a83730c5a 0x151c1038697013d) (w 0x189c30d829b0972 0x110423783470c5a 0x15ac38481f308da 0x1ad41b9862d084a)))) (q (q (q (w 0x1afc13d82390c46 0x10942b1870103e6 0x27e35a83730c5a 0x992103c05b04c5) (w 0xb2440542398f42 0xdcc31685970477 0x60c2574277889a 0x9de13b86228537)) (q (w 0x158436e809f0ba1 0x27e31881f1085a 0x18fa15cc31d0a49 0x1d431542d584d6) (w 0x1494311427784ee 0x7c422683730c5a 0x1d5a0f8c62304ee 0xb661e882778682))) (q (q (w 0xfca171c3ff0f1d 0x29c17c434588e6 0x93417e40a78602 0xd660988362868f) (w 0xd3a1aec4490fb5 0x90411c42b7856e 0x13ea11cc305019a 0xe4306418b8316)) (q (w 0x1244042854c869f 0xdce02b87e086d7 0x8340c5837d04c9 0x15c2ab4387841e) (w 0x10ac2b584ef10a6 0x5ec422822b0bea 0x5400c8601079a 0x183406e80110016))))))) (q (q (q (q (q (q (w 0xe62d880d30072 0x34e3e8863b0dc5 0x23ea06ec25105f9 0x158c36587730506) (w 0x5ee212856b09de 0xdaa158c1610561 0x1074025436b83a2 0xae06c802a8097)) (q (w 0x69a06cc2190731 0x209c08b41a7840a 0xe2e415810e822f 0x1764068815d0d09) (w 0x26c04e851a8727 0x6f60de884a872b 0x150a1ccc08b09bd 0x4441da801f003a))) (q (q (w 0x5fc07b88170ea2 0x1a3200ec0e706aa 0x5fc084425584aa 0xe6e0bf872e8213) (w 0x1b12172c3ff05c9 0x15b42b084d30e8a 0xf0607b842b074b 0x1aaa1e2c3051105)) (q (w 0x22427a43c98002 0x8841da43cb8116 0x43c0b9836e876b 0x2142e4436f8222) (w 0x39c317810907ef 0xdec3bb41098c5e 0xf2434881090803 0xf7c02b85aa8807)))) (q (q (q (w 0x1ddc1bf86670586 0xf2434881090d0a 0x1f1a084c4030d4e 0xdbc41243c986fe) (w 0x12d4071835f021e 0x14f424481af024e 0x14440c2818309a6 0x124c35b872b0a2a)) (q (w 0x129407b86510d3a 0xe8416984ff04f6 0x49e08483550a56 0x1cac09381850a6d) (w 0x3dc16986510f86 0x4241aa852b0742 0x8dc04b879a824f 0x49c3e184b2812f))) (q (q (w 0x42407b8355012e 0xca42f2409785a6 0x1c6204bc685012e 0x13d2084c7510a26) (w 0x21ca093c09d0136 0x102c4734183880e 0x8de18980be830b 0x13bc13dc4a30951)) (q (w 0xd7e33384250ad6 0x202a1efc02909e9 0x7cc36a44038c26 0xb741ef8184883b) (w 0x19da1efc2fb0086 0x10c63558097036e 0xc7412186130691 0x143c16882fb05fa))))) (q (q (q (q (w 0x1c0404b86770796 0x10ac2b587090ac6 0xf7a1e5c4310d0a 0x1c241e580b10f66) (w 0x10c40d9842b0ad6 0xf2e04b86770d0a 0x3e415a84bd0c25 0xbdc19f83410692)) (q (w 0x90420143df863a 0xfac11583c10d22 0x16ac13d86668807 0x7f423c427b8d0a) (w 0xbe42fd84110342 0x9041e086908883 0x100c13d84410456 0x15ac277870907be))) (q (q (w 0x49c05080a30856 0x25c33b83cb011a 0x28634284310366 0x19dc050830506bd) (w 0x1a1421885ab012e 0x28443085248143 0x1302050c4310d0a 0xd9a093c08502fe)) (q (w 0x9ee1ff88950742 0xea0abc64b02ad 0x7c4317435f8846 0x188c164859683e3) (w 0xec1cf855307ce 0x5cc2cb403b83e2 0x220415f403b8076 0x8ac1f541f1873e)))) (q (q (q (w 0xafe10e831b063a 0x188c04f846500e9 0x1f8203ac35f0c5a 0x18aa00fc01f004a) (w 0x202a01dc0750076 0x9d41ae40758586 0x1261568048813f 0x77c21081250c85)) (q (w 0x9c39980b0824b 0x3bc21582190012 0x1d041a186bf05be 0x14840ce87010dba) (w 0xd2c03c851f0a3a 0x165433c81e70ffe 0x49410181e30cd6 0x262fc81b303be))) (q (q (w 0x3cc26984ab0715 0x2140e8818e855b 0xd762ef803a8687 0x4da1afc5c10855) (w 0x48c071816f00c2 0xea091c6c10756 0x112423c413783be 0xe2e1a0880086cf)) (q (w 0x6e435482a50cd1 0x178415285d48743 0x210c30442a58372 0x180c18682348783) (w 0xd5414b87df0246 0x177c1a4859b0286 0x80c2dc847f00fa 0x1b241d0821f0782)))))) (q (q (q (q (q (w 0x1bd429e851d0b16 0x25417685110d86 0x197c2fa82050372 0xa9419482df0046) (w 0x34404b870105c2 0x1ccc184866305a6 0x16e2011c4230dca 0xb4c068809708a6)) (q (w 0x5fc18484230e66 0x48c1f4421f8076 0x14340f280231062 0xca404a82ed0a2a) (w 0x8142cd82a50b72 0x25c169865f0dca 0xd54211873301a2 0x87c3bb837b0cba))) (q (q (w 0x64a011c3090cc6 0x11fc0e88127076a 0x199c0bf80e70b72 0x10cc386841f0e42) (w 0x108c33185310cba 0xf6a091c0230372 0x11e4157815b0242 0xec12a81e708ee)) (q (w 0x10dc203841f06fe 0x8c0dc870d0866 0x1da2090c1230e52 0x80c0f385c50102) (w 0x7411681c502d2 0x10dc1bf868d01ee 0x4841d087290372 0x115200ec1230046)))) (q (q (q (w 0x10ec102857703a6 0x14b416081f3065e 0x1614365858d03ca 0x135c3ef41938d92) (w 0xd541e3881d08ae 0x64c3fa80930c8e 0x161c15d86cb0a76 0x1714364852d0b0a)) (q (w 0x10ec34085a7054a 0xf24346870d0d4e 0x6e400e803b083e 0x48c39486950046) (w 0x19da00ec1210742 0x10244434023812e 0xcfc04f41218482 0x12641da84c0813f))) (q (q (w 0x48437b412382fe 0x112090c37f048a 0xc0c09040458812 0x72421f87ca8243) (w 0x87e00086728327 0x6f43ba814b0e0d 0x23416881ad0356 0x6f60bf82ff05f2)) (q (w 0x1b2c177835b08b1 0x10a41fd856311a6 0x7435286a70f96 0x122428181ac845b) (w 0x1fc04384b5080a 0x5fc073845f055a 0x10a42b684ab09a6 0x73c0e486490d2a))))) (q (q (q (q (w 0x7435286a7045a 0x904103818a845b 0x1712103c305019a 0x1ecc0de4235810a) (w 0x6f618286950482 0x1b640d6814b0e05 0x1ecc17d414b82fe 0x1a340a5808d048b)) (q (w 0xb4416b8025037a 0x17140e3877505ce 0x8d4393818f0262 0xc1422686490d2a) (w 0x125c26980d10ce6 0x1c242b187010ada 0x18ca012c4290ad6 0x941164131867e))) (q (q (w 0x96331801d0d4a 0xbfc0a5c31d0fcd 0x960128680831f 0x6f600e821f0d49) (w 0x27410fc2b905fd 0x2240c583050486 0x1a0401d86a50116 0x1bbc30e819c845b)) (q (w 0x149211ac1df0e1e 0xea40abc4b702ae 0x37c15685b70756 0x1a540d0819d02fa) (w 0x15ac384856d0c92 0x109c2b186cb103a 0x9562e286810d4e 0x9a41eb88570d19)))) (q (w 0x10e421e84b708ee 0x11540a183ab0752 0x7142ef81fd08b2 0x8d4353881d04aa) (w 0x6cc3248695069e 0x1d142b186cb0b8a 0x12ac4270ac2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,991319),(1,314468809833471633322033012780),(2,1805979735667294212),(4,1139543211238662230),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1335399),(14,16711024712),(15,66525084385285),(16,162730942308357),(17,16913186940),(18,131948912115765),(19,846777897163235461),(21,70126220901799928511668391),(23,1139531664621764789),(28,140200551743609),(29,1474612),(31,16979877940),(32,1873545279245156359),(33,999917878961578119),(34,1121531012893565129),(36,126457260597391),(37,9408979025202968461474),(38,972895731106242695),(51,389300641935207681905832873525591345864708),(52,15643401961846073491485),(57,68727060471837),(58,66528037576777),(59,118209647952019),(64,170980970766365),(72,140202632437950),(75,16912449623),(79,1148549861811642583),(80,16912916604),(83,122060220809414),(91,1032478867289171909012273487901),(102,127008023060627),(103,1040449725517078678),(104,2072663),(105,110629920931010478137262150),(106,1148554810352263352),(108,27984994340),(109,77077913330979720920457388),(110,569517707998579937309006938246),(116,631424382328767180802662924464),(117,1387137825643929605),(119,11544076420),(124,1135026966690889852),(125,1612459097813557295),(126,572025880273862750),(128,12819161239),(129,15436464295),(130,15436406918),(131,13209472098723770982449),(132,762603103169222970812085280774),(133,1585320401457242129),(134,1121523315305423032),(138,9408924972109151125670),(139,7748761920290473453003365840879647),(140,37480611392548597035008028),(143,1787965339506745350),(144,136904701567177),(145,6912647188),(146,9335137969974447317154),(147,56629412667421),(148,102266259734690),(151,207264854417446),(152,1148538315999994006),(155,16980090932),(156,1148557008704086178),(157,572025879736934494),(162,1657386790648406055),(164,5172611207969905646094855293092016),(165,1004372544281583647),(166,170427658133519),(168,6896328784407565434853040624664582),(170,128452426897000134244352014),(171,58488486248570947843717449974024601631),(172,8892402629995650343087),(173,631424986754742951079302365368),(174,69827377684511),(184,1783487581959700529),(186,33853833920188962826453008),(189,4686036011201268883526),(192,1387177408666705956),(193,1130504673687797908),(194,950360688592978068),(197,131951194325124),(199,534855084039674828035028099103),(200,20871700533),(201,68727597391925),(206,846777897163456660),(210,16643981399),(211,93694924139366755051151366),(219,16711868597),(222,131955757547592),(223,1035947774888738918),(224,1071984270166999214),(234,14026743905),(236,981897982156275784),(237,139100771778741),(240,207265056219189),(241,9408979020801566482594),(242,3547423),(246,1085495618804056136),(248,1010273924621928677555189719106),(250,14462814841979846115358),(255,195719982555189),(258,67),(259,72544072541028086879649924),(260,8121016373),(261,1148557009576632508),(262,887298196832829572),(263,896305396087570564),(264,950348591616016516),(265,124804368744580),(267,68727597400084),(270,563012082338611273),(271,7969961822624129425505),(274,13691846853),(275,13423386789),(276,13691822212),(278,74962256221646820219945012),(279,13208377720165357969481),(282,77078356151944169743884436),(283,14966800539),(284,70126220901794977823129734),(285,66528037576721),(287,1085494518957596873),(290,12987480723622630441057),(293,69823804943402543954854023),(295,9408924972109419585698),(296,1035941177416278150),(298,631423173365792820863330811935),(299,563016481458692156),(300,360328107061837832),(301,1085487370991116421),(302,436893149219569672),(308,15053020595190753755202),(310,923326993851793540),(311,14967029965),(312,563009332552433684),(313,932334193106534532),(315,1148557009174061263),(316,986377388634980484),(317,107599010109147619405668358),(318,68727597654076),(320,14021056788620162900045),(322,7416482921626991706247),(323,6912925769),(327,139101979844796),(333,15237560078127516311578),(334,6442885141),(335,9408979020801096720546),(337,124825649582289029129879566),(341,9371918885175558365334),(342,238047623241764),(344,14966841487),(345,195720318304309),(347,1585320400450560031),(348,14966268001),(351,74054676413178526422540361),(362,17047478477),(364,1148557009375387855),(365,68727597834276),(369,22817824841),(370,235851888492564),(373,53880969142292),(375,1878069768117198884),(376,114854742080441801516089381),(377,1477242805083996177),(391,1387177408264028205),(392,9371918885175290282134),(396,2064605),(397,563012082338439238),(399,195719982514212),(402,1603350194404491300),(408,208915598770249),(410,17614238560735380225211535125561524228),(411,999917328266281095),(413,262463237744585288282276012038),(414,2555846082063747991168796903096350),(417,169333179719709),(418,77077913394048259457540272),(419,8523368657784918950023),(425,195728304013348),(427,1884387),(428,1603340845535698989),(430,103915527094324),(431,66524614664230),(432,3121273),(435,140202632503486),(436,1657386790648520749),(437,8389042205),(438,68727060529205),(439,732894658067851539206899810308),(440,136347965653079),(441,544975690307764241),(451,571993587560425658023180025988),(452,1657386792527863825),(453,9408956492909435781240),(457,8523612247),(458,118207634505824),(459,1878104411056021577),(460,103366241058949),(461,369332556396789780),(465,207266465685617),(466,1697913689065439254),(470,13429788193594314162220),(472,8855419053362740609158),(473,138554573168812),(475,138554371571884),(482,1040453574143320214),(496,563012083210911812),(497,1697925787183620173),(501,1103503968993730758),(503,1148550411768438946),(506,9408924972660920287408),(507,138546787033109),(512,136905372786869),(514,32038969451238373051219972),(526,14094708658023879139350),(535,65289927291497307614773383),(536,138550612820088),(546,20669964308),(549,9408924967160610390178),(551,3800421137436625059862),(559,8120606740),(560,139104060407996),(561,9408812373322977894601),(564,563016481458937929),(576,619042864433931444763929886874),(577,1787965337157812228),(578,139650057355285),(579,1751958533056086060),(580,1823994134176776196),(581,1842008532686258180),(585,463922444504735766),(587,3547445),(588,169328347856916),(590,3547409),(592,3547421),(593,138551887888453),(596,1477234008990973969),(597,3547433),(598,1769972931565568044),(600,1783483730447679532),(602,1819512527466643500),(603,1842030525603495980),(604,14499618272979467206722),(605,14942340130748496445506),(609,103366442475687),(612,1612356293946564646),(613,5838905364),(615,2535563663694314068745031096877060),(616,1148557009375518910),(617,3547447),(620,6287861445940965769256792995545094),(621,208915598770227),(622,38085074311364760010285086),(623,103366241058964),(624,22817177619),(625,80273342496875),(627,1139530566855147724),(629,3579091728801363795976),(630,3481929),(633,900800198816596040),(634,1134987379439861884),(635,188022998622239),(636,1143994578694602878),(638,963850593599782998),(640,229256563556412),(643,207261498900500),(645,124809201172684),(647,22818234450),(651,1035908187637710950),(652,1071983719068778662),(653,80273342496864),(658,8120967262),(659,3481957),(663,3449189),(664,1121528813870317752),(665,170432825565231),(679,38387564232372776082063408),(682,3481969),(685,229252738285621),(686,1117012568181407864),(687,20670021685),(690,71939609662750368669941926),(691,314470321470415540720478142508),(698,162731277991944),(699,389300641935232441916208542080267184160785),(702,13209264933140576059430),(704,572025878663061564),(713,66526963638289),(714,139652338819167),(716,9002857885867424759941),(722,11678310551),(728,140200551743650),(731,229256563884068),(737,9298244511517264707756),(742,1080973868241920017),(745,80273342496798),(756,119860593524752),(758,572023675679924246),(759,16980582615),(763,1139514621721690274),(765,999917878962077875),(770,262470492037476332793191841836),(771,1130472232457060412),(772,1148550412103983266),(773,139652943814862),(779,119860593524832),(788,1148550411030200482),(794,1878104411056021572),(796,140204712902846),(798,69823657410009289765077124),(800,1720444883154198590),(801,132503634845858),(802,1130522268155822230),(805,193520556793887),(806,1139547611097522360),(807,1116972980930379896),(809,67103352950414751847989380),(811,10000212050),(816,1148550411634221218),(837,68727060709449),(845,14967087308),(858,1720444885033271327),(859,188022797295638),(862,7707625168553632251807081982967837),(864,3416421),(865,3383639),(867,3383607),(868,1720444885033295903),(869,3416445),(870,563009333559427132),(873,140203706269907),(875,63140865363454452459210161562113638429),(876,170428463489046),(877,51682885156884),(878,3383679),(880,134702322122872),(882,119305065463880),(884,1044962120633180246),(885,9408911461310067622054),(887,140204712886453),(889,572024229395677246),(892,119303454769224),(893,193521630584849),(895,436900846405025812),(896,3416405),(898,226505905651792),(900,3514721),(901,8523368657784919367830),(903,1148557009576886460),(904,8191327264457543041159),(910,2535605766653262652100361742303276),(911,66527567863861),(912,1103491867922202676),(913,7933005284632488460420),(914,139104999932085),(915,66524010545172),(920,119310501478486),(921,119305065381960),(924,53331213058065),(925,15976740411108122673190),(927,3514709),(930,3383655),(938,2271904730338006202848682145497134),(939,140204713033950),(941,208923115102330),(943,229256563998780),(944,563017030140936252),(945,563017030140821564),(947,572025878663061577),(948,170428463489062),(949,195719646969909),(951,162731278073894),(953,208915733127276),(955,16712007861),(956,195720318058549),(957,1585329197751713865),(960,11678310534),(964,193521630584905),(966,1585329197751713809),(969,66523675017224),(975,68727060881461),(976,108312969494662),(978,508967237542608944),(979,508966138030981168),(982,109958746873937),(983,139104932921528),(985,23624147041),(988,170427859386390),(990,972895731105652759),(994,170431215026229),(999,519972560685230346670207241320874834755615),(1003,9187577554024458166456),(1006,1148538315999994054),(1007,196819494387782),(1008,66523675000840),(1010,69827377963068),(1011,572025880273731615),(1012,169328817643570),(1013,1022420481855627428),(1015,1022418282630906004),(1016,1148555356685082799),(1017,1477224663142137873),(1019,196819964190758),(1020,162734633517064),(1025,631425893744318622573121732728),(1026,1720444884026662943),(1027,170430141186055),(1029,8120967248),(1031,1589840493758890006),(1032,1711436586065240093),(1033,208924121587772),(1034,229256563925028),(1036,25503432811),(1037,25502392427),(1038,208915598368797),(1039,1720444884831576111),(1043,23891632164),(1047,208915598286893),(1048,27985420365),(1050,9408974517205159870566),(1052,66527702081572),(1054,628941852198629024707126280264),(1056,1148550411634589886),(1058,9408924972110828986569),(1062,9408924972110560551113),(1063,22817759300),(1067,24025817167),(1070,193528073035870),(1071,9150670547930928717944),(1073,508960089106333704),(1076,2941239),(1077,193520556679185),(1083,228704928907344),(1084,1878102211830980676),(1086,193522570108959),(1087,4169450602750737514544),(1088,208915598770267),(1090,66524614639638),(1091,1044962122311188614),(1092,8560262142083645120710),(1094,9408979020254428250318),(1096,136905573990581),(1097,1148555360107741359),(1101,9408924972110828871878),(1108,1914091971422060592),(1115,22817611796),(1116,195720318345252),(1117,572025880273862718),(1119,2924665),(1120,828761845628084297),(1122,73751743860435318383739014),(1123,195719647010852),(1126,1148550411030347951),(1127,53332153090079),(1128,1148555360108077278),(1133,2924853),(1134,1121499673456427156),(1138,7969930299079227113605),(1140,12550709380),(1141,16980582616),(1144,8781695141207319584934),(1146,136905573867704),(1147,207260492267528),(1148,423386197084389398),(1150,77077802650529023699435670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2550303,get4 s2550303 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2550303 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ac12080d30d19 0xcb425c83eb0a8e 0x14943258281063a 0x8b412a84210d4e) (w 0xec324869508ca 0x1b2c38083050d02 0x1c242b087450ac6 0x34e35284270ad6)) (q (w 0x1c24069887d0d51 0x6f42f084270ad6 0x7435280250d02 0xd843b940258cc6) (w 0x6f61be86e881a7 0x10942b5870910f9 0x9561918268845b 0x19aa134c0ed0731))) (q (q (w 0xb4417c429781a2 0x1f5a152c22b063a 0xa943454045808a 0x1a2152c21d0636) (w 0xb5e07387790a4e 0x231a176c0d10b75 0x1cfc262852705c6 0xffc1cd42e3898e)) (q (w 0x1d7c28642eb85d6 0x131c172876a8607 0x21403481950a4e 0x9ea034c0e703a2) (w 0x13b4293825f00aa 0x39c17541958432 0x91c1bb425f8432 0x1a2c334427b879e)))) (q (q (q (w 0x10d41bd837f0d52 0x19e416980d1012e 0x1aa20dac1b5083e 0xb4c06880970d16) (w 0x19e40da83090cd2 0x132c33c41b58802 0x6d424281b50076 0x86403485ca836b)) (q (w 0x17bc35742e58cd2 0x6d2172c1b505ca 0x484172803b036e 0x5041db4121836a) (w 0x126446d83248283 0xf40d341b581ce 0xf60bf81ab0352 0x16140d887bd0d69))) (q (q (w 0x16f20d3c1f3099a 0xe7c0db803b05ae 0x11432d86810432 0x62a16bc1b90a62) (w 0x47c0b842e5813a 0x10142ba876f00aa 0x12ac24b830f0302 0xd8c03f80870a6a)) (q (w 0x5fc102839f036a 0xb5a02ac0e70432 0xe4c0904171860e 0x1a0216bc1b901aa) (w 0x19ac16982d70d16 0x5c621186e502e2 0xdfc01d80550cb5 0x1a042198437083e))))) (q (q (q (q (w 0x19f40dc81710a62 0xc3c0c0833a80ab 0x134c24b82ad100e 0x8143bc81b50a6a) (w 0x5c6073817f073e 0x15434285ef052d 0x60620f889080ab 0xdba0dac2e50c79)) (q (w 0x104110807f080a 0x9c40e781c9094e 0x39c1b6881502e2 0x1061698205073e) (w 0x5c610281cf099d 0x26c31e418d831a 0x36427441b5836a 0x1a42e241c98952))) (q (q (w 0xa940e7c01d0432 0xc1c29881810076 0x16e2110c0550372 0x114110836d03a2) (w 0x14c40c0803b039e 0x97a110c1b9060e 0x10c401d866707ee 0x108c2f780450442)) (q (w 0x21412f40458372 0x13a4179859c8443 0x88401d81df072e 0x1ccc339821905da) (w 0x8c47580d10c9a 0x77e02281b90846 0xcc415081950af5 0x86410e868b07c2)))) (q (q (q (w 0x65633982c3073e 0x154022866f0802 0xec11085ba84e3 0x482138c04504e2) (w 0x6e402a80d50ece 0x12a42d340d584e2 0x86416f850509da 0x354138805505a6)) (q (w 0x486169868a81ab 0x3560ef80d504e2 0xb4c138c8cf0ba9 0x108c18480d50e66) (w 0x10439040d580aa 0x197c00e84230866 0x4340dc80450cb2 0x19bc0ca40418372))) (q (q (w 0xec09081ce821b 0x11402a810d0302 0x35402081b90a62 0x21c0b8404183be) (w 0x237401d404580fe 0x1b2c178881480ab 0x4c1d840d5873e 0xf5413b410d802e)) (q (w 0x5c62e685a68243 0x6b20cac7770075 0x5fc2698497031a 0xfcc21c875a831b) (w 0x166401d41cf88ea 0x9de1be88f083bf 0x11da150c23d085d 0xea0acc3d302b2)))))) (q (q (q (q (q (w 0x207c1f241898312 0x6cc01d42d78786 0x5360a681548367 0xea076c0ed0075) (w 0x68c01d4155833e 0x6860d0803a833f 0xea0d1c1d70075 0x67401d41d783ba)) (q (w 0x226044803a833b 0xea045c08b0075 0x108401d41dd883e 0x65e0cb803a85bf) (w 0xea0c3c1870075 0x66c01d41998332 0xb96370803a8337 0xea013c0270075))) (q (q (w 0x1fac01d42eb8bee 0xbc63f7803a85db 0xea179c6350075 0xa7c01d430d8dde) (w 0xbe017803a853f 0xea0f1c1e30075 0x1c9401d431b918a 0x1de03b803a864b)) (q (w 0xea0dbc1b70075 0x36c01d432d9182 0x76e0ed803a81b7 0xea198c4df0075) (w 0x60c01d40a18142 0x6160c2803a8307 0xea19dc3990075 0x9a401d40098012)))) (q (q (q (w 0x496092803a84d3 0xea11ac2350075 0x60401d434f872e 0x35606a803a8303) (w 0x1ab201dc8790075 0x4421aac67506e2 0x12d21b0c727008a 0x127c04c81e903de)) (q (w 0x1c9a002c0050912 0x59a04cc08701ca 0x9820b3c1f90402 0x80633281ed10be) (w 0x81e12088e5040d 0x1844355813908c1 0x5cc43f839f04c3 0xc7419d81b486df))) (q (q (w 0x37c07381c506de 0x154436585b708b2 0x1844130839f07ce 0x11f21b8c17307ba) (w 0xbfc1ea85650202 0x40612082f90822 0x158217cc43b0f9d 0x22ea1bbc56d0e76)) (q (w 0xc8409a85670006 0x158c36587e50ee6 0xcfc23a4003884e 0x34404b43218892) (w 0xbfc052819e812f 0xdda052c3eb0bf6 0x24c0d6437781ee 0x164c335409381ea))))) (q (q (q (q (w 0xaf419184ba835b 0x1f1215ec3510696 0x10433680090102 0x5cc2a740818cea) (w 0x16ea191c3bb0592 0x19ac19186730102 0x167433a80410cda 0x206335832f03e6)) (q (w 0x23ac3d787310709 0x19dc33a80410372 0xc8c0dc804a8647 0x17e433b80810cf2) (w 0x7f406d404b8cea 0xbcc0cf831d03ae 0x37c1a4807903ba 0x36429188b703fe))) (q (q (w 0x13a427687010d82 0x7416282190fe6 0x6e4020866d07ba 0x1c406081508103) (w 0x1c0436586bd0466 0xefc1de825d093a 0x1e9c02b85290a3e 0xb2439983510f4a)) (q (w 0x1e7c0c0407182e6 0x1674040867300e2 0x10433686370b76 0x1c602586750cd6) (w 0x1e341a682c50039 0x1c242ca86750b3a 0x19e402586c90b16 0x12e2eb866b00e2)))) (q (q (q (w 0xd7a038c08508bd 0x682040c14f02a6 0x39c08440c18312 0x19bc0f381a901e6) (w 0x204206dc17f0c6e 0x134423b86770872 0x125c365809301b6 0x109c2b6856309a6)) (q (w 0x70206dc3cd02fe 0x50409f811b05da 0x93c1be83f10b86 0x6cc00481ad0cb2) (w 0x17e433083cd01b6 0x16742dd804b0bae 0xe740ea83f281b7 0x80c0f381a909b6))) (q (q (w 0x15b426980090cee 0x6cc21385630d96 0x5062fc86090096 0x115422c81430e39) (w 0xee40a081c506ba 0x1d1440e87f710ae 0x4bc2b185610d96 0x19bc0048677084e)) (q (w 0x3dc02586370bf2 0x38407280048013 0x24c0f7808f0212 0x134c24b87c50f72) (w 0x240bf84270ada 0x19bc06d866d01ee 0x16ec33585d70c6e 0x1812004c6730096))))))) (q (q (q (q (q (q (w 0x51426440db84fa 0x1b743a283bb05ae 0x3862b485550ac2 0x105428582cd0055) (w 0x1f7408a88450682 0xdf41208305109a 0x4be09a835881cb 0x47e1d6811f0a89)) (q (w 0xba433287330e21 0xadc15e4141813a 0x9ac13a8316828b 0x117c04285ba829f) (w 0xce403580c882a3 0x19ac11d859c8193 0x54e02586790012 0x175a085c32b0215))) (q (q (w 0x19ac0a9804b045a 0x894231861682a7 0x1a0412b865a835b 0xcfc0d683d30446) (w 0xc743f3868708ee 0xce41998754835b 0xddc0dcc39f0752 0x34c3f384271176)) (q (w 0x11e4115868703e6 0x22c10281ad014a 0x50c05080310cfa 0xd740fe81b70d06) (w 0x6140c181c5026e 0x17640058031033a 0x6e20d6c08b0366 0x1f9c45d80f701e6)))) (q (q (q (w 0x7cc33e85ed01a6 0x6e60db868281a7 0x2212069c20501a6 0x17bc0d0868302fa) (w 0x34c05082df026e 0x2c404685d903e6 0x8d2069c08b0366 0x98a0e0c2df053e)) (q (w 0x3642b141ff84b6 0x7fc32d82238856 0x1a0431482f7067e 0x37c076800b05b6) (w 0x98c234865a81db 0xf5c34082f70cf6 0xa3423b83d308f2 0x75c1ae81fd00ca))) (q (q (w 0x3b40ce81830066 0x70405081b70d06 0x2c0d680d30d0e 0xce04581b30162) (w 0x11540be86cb034d 0x77433d819f01ee 0x10ec3f286830082 0x28c17e4065830a)) (q (w 0x11dc1ec83d704a2 0x28403286870b62 0x71409b81d706ba 0x9c02e81850306) (w 0x6cc2ec80330052 0x158a019c08b0016 0x4dc10c842b05e6 0xcb2069c1b300cb))))) (q (q (q (q (w 0x1a0c06980a10366 0x54c01986f9060e 0xb7c09b81a08067 0x18414d860481a7) (w 0x128406480c300c6 0x11542bf857303ca 0xd9c343843b03e6 0x2fc0a1830b0626)) (q (w 0x7140d1835d03fa 0x186059867d0bfa 0x119419686f90555 0x1dc06980a105ba) (w 0x146c0448189072a 0x18e0a980330366 0x1be2059c0ef0661 0x47405f81310446))) (q (q (w 0x37c03186870166 0x16f42cf80610662 0x1dc1ca82050bb2 0x2240c480d30142) (w 0x6cc01981530a36 0x1812019c1530372 0x72c0e983390666 0x1f9407e83e301c2)) (q (w 0xeec21d8425058e 0xbfc18e813a80c3 0x814030865b0486 0x167c2ec867d013a) (w 0x1860db86830b7a 0x18433d814b0c79 0x1a0c04e80070022 0x196a030c5d9036e)))) (q (q (q (w 0xc4420a823f065a 0x18e2328347049a 0x1c059c2290541 0x1a0c0c785d88187) (w 0xbe2064c09d036e 0x7cc0e581d30dba 0x10943f2817b0ac2 0x32411582430cb6)) (q (w 0x18434080630cf6 0x176404e81b3040a 0x1860db86830b7a 0x191416a869b0649) (w 0x19432d406385fe 0x90c03140658d06 0x119403080a100ca 0x1860db809d0366))) (q (q (w 0x4dc18682930e1d 0xa44145826280c7 0x57c0b2804e80cb 0x2a41ae81fd08ee) (w 0x440d9818502aa 0x1f82064c4190816 0xf4c028868102e6 0x7f40cc84770162)) (q (w 0x167c00881b306ba 0x195c0d040e181be 0x106416880c901c2 0x6cc32282fd0816) (w 0x1a0c04e80610d0e 0x5a41b940e1836e 0x101c209815501be 0x61c32140ed8366)))))) (q (q (q (q (q (w 0x80c076815b0902 0x85c05040ed8366 0x18a07ec1c5026e 0xddc215406385be) (w 0x1e407e80ed03ce 0x11c32d867b0162 0x8ac1218249049a 0x1a1c09880bd01c2)) (q (w 0x4400781b300c2 0xcc0db8683013a 0x10aa030c59f02a6 0x15c07b80e191ee) (w 0x7f40ce80df0b3e 0x105412540ed8366 0xac40b080a700de 0x29e126809d009e))) (q (q (w 0x386078805701c1 0x167c076867b014e 0x6cc0fe819d01be 0x54c01981b70d06) (w 0x18405780ab0df2 0x86445f831e814f 0x3b60d9819d01be 0x37c07ec18308ed)) (q (w 0x12ac340811107a6 0x10ac3c9856d02e6 0x1f94343805701ee 0x71409b835d0142) (w 0x440d9867b01da 0x3b60db86830b3e 0x1f940b286eb0d0d 0xd7405080ff009e)))) (q (q (q (w 0x3fe00881c5026e 0x4ee20484170341 0x92c1bc816500dd 0x37c09d80e1009e) (w 0x167c0d980ff033a 0x2bc05380ed049a 0x27403086f90156 0x54c01981b70d06)) (q (w 0x19a42c985ac8067 0x102c20c81a080c3 0x16442c985d4814f 0x158436e80610d92) (w 0xf342d04061884e 0xc7425a81cf01f6 0x514417834b103a 0x169c2d185910b1e))) (q (q (w 0xd4415a87ad058a 0x158c365856d09a6 0x15ac38485610e8a 0x952057c169084e) (w 0x21ac405834b0576 0x3860b5881d096e 0x17542cd85b902de 0x1b2c10280af0cbe)) (q (w 0x109c2b587090ac6 0x64300406180c2 0x168407085da815f 0x20bc22688190b7e) (w 0xd740fe889281c3 0x44406f83310306 0x39405780e101ee 0x15b425581b3040a))))) (q (q (q (q (w 0x15ac38485630d96 0xb7412240e5884e 0x28c05480e50316 0x109c2b5870900a2) (w 0x18402d830500ba 0x16b4364859081cb 0xaec36b85ca81db 0x1a84140864b1016)) (q (w 0x1b2c38082050d92 0x1c242b086dd0ac6 0xa07dc4270ad6 0x384140834b103a) (w 0x174c066810b0b5e 0x5ac07d85e70bba 0x1c0410280ed02de 0x15ac38485630d96))) (q (q (w 0x39421385610dba 0x54c030805d00b6 0x1b242e940038066 0x1b242ed406189f2) (w 0x18603080cd0d26 0x68c28b80bf00ed 0x4c40c283310e16 0x16c03080a30152)) (q (w 0x1860d9805d060a 0x4cc14c828301b5 0x1164292880b087e 0x9c0e2881308aa) (w 0x1b2c22681b3040a 0x18402f84270ac6 0x158436e87f901be 0x15b4255811301e6)))) (q (q (q (w 0x17e02887e1084e 0x10c18080ad0309 0x11c04e834b063a 0x15ac38481b300be) (w 0x1443f080df084e 0x17e19684f280a3 0xcc0a9800300a1 0x1460eb82688007)) (q (w 0xc1405287a104c5 0x20f2030c09d0136 0x182052c5db045a 0xe94115880b056a) (w 0xf7431480a501ee 0xd5c057808d04a6 0x186028808b084e 0x109c2b180d50049))) (q (q (w 0x2740828060814b 0x54c001808b014a 0xae40d9803304a6 0x75413140618066) (w 0x2bc030820f041a 0x26c0198003060a 0x62a030c153013a 0xbc2056c387037a)) (q (w 0x35612088870472 0x22c06a837d0149 0x26c04e8061015a 0xc18282530366) (w 0x90410f406182a6 0x1c8c10f40a5860a 0x22c04480a5015e 0x6cc18280610162)))))))) (q (q (q (q (q (q (q (w 0xe001803302a6 0x1972030c2b90065 0xc04115824d0fbe 0xffc168809d116e) (w 0x54c0d9805f05c2 0x158c38085610e8a 0x22404580790852 0x5c202fc00300c2)) (q (w 0x8b433440618f5a 0x1b7407682c50baa 0x3a2052c4290ac2 0x5e40ce81cf027e) (w 0x210430040ad83ae 0x2b431480390032 0xc7415a8061014a 0x158c36585251016))) (q (q (w 0x17c21181b30852 0x158a001c0330006 0x21f43344019869e 0x15ac38480190baa) (w 0x28409b81b30856 0x34a00cc0330006 0x17e0d980890312 0xd2c45c832f0bb5)) (q (w 0x158c2b586c10e12 0x20e43494061884a 0x104c22e839d00c2 0x194c19d81df01be) (w 0x5840b1833704ee 0x53c0fd860b0986 0x494017820303b6 0x4dc182805f05be)))) (q (q (q (w 0x16b2017c1b3007e 0xb242c8405f8df6 0x1c2402f880b10fa 0xbc01284250ad6) (w 0x284019801904a6 0x6d200cc1530006 0xe40e080510156 0x43434d809f0c72)) (q (w 0xa7c1868063029e 0xc050803f0032 0x21da001c1530366 0x66162821905e6) (w 0xbe0d888690fbd 0x178a01fc0890181 0x15cc36e805f8d92 0x10ec0e2806188aa))) (q (q (w 0xec2c286c8813f 0x74c2bb403b8432 0x16a422a82c103e6 0x7943658709069a) (w 0x16142c585c7011a 0x1ccc02f80b10b1a 0x9c2f1832f0076 0x6cc102843b013e)) (q (w 0x22c00186990066 0x2e403583348077 0x32c1a680f5016a 0x79438481b1018e) (w 0x17e2c6858b09a6 0x1d5411580f7005d 0xaec16082c904c6 0x203c1a6402f856a))))) (q (q (q (q (w 0x11b432083f9005e 0x2342d4805f100a 0x81418280b10b8e 0xcbc069817d0d32) (w 0xbe0d985e303e6 0x8642d4805709d5 0x178c197802f0cca 0xc6c01381290286)) (q (w 0x284172813703b6 0x6c04580510076 0xcc0a981b3000e 0xbf200dc0030c22) (w 0x184433287330e46 0x552017c64f013a 0x1ce4017840b0832 0x6cc0ce80790112))) (q (q (w 0xee00181530066 0x1c8c16a80c30621 0x1ce433287330282 0x1e4044864f013a) (w 0x16a40a986110066 0x17e00186ad0036 0x26e04d809d0c9d 0xcbc05880190e65)) (q (w 0xcc0d9805f0bc6 0x6c2d481530136 0x72200cc0030d5a 0x8dc17d405f8432) (w 0x16c32782dd00ee 0x6402f86650e66 0xec06f80ef023a 0x54c356801b0136)))) (q (q (q (w 0x6600185a90066 0x4dc050843b00c1 0xc3568019038a 0xb5405940198066) (w 0x6dc00c401b8622 0x60c23c401982a6 0x15e429788b901be 0x6cc045839f08b2)) (q (w 0x16c409b80a1038a 0x184431486a50d1e 0xbea01dc1b703ae 0x16c401d809b0122) (w 0xee0db861103ae 0x8bc11582850cc9 0xfe435e806b0546 0x1b2c3a2845508b2))) (q (q (w 0xb243c6851f0a3a 0xf4c3524061840a 0x57c0b285a900c2 0x59a030c1430772) (w 0x191402687230092 0x9b403084770822 0x2841ae81c50136 0x75c2d885c7026e)) (q (w 0xe2c18e868f0c22 0x2fc03b81b70bc6 0x12601d833f0346 0xa402e818501b9) (w 0x13604580070162 0x1e3429181731151 0xee41e986a50592 0x59a030c18308ee)))))) (q (q (q (q (q (w 0x4141ab841b08e2 0x1b4030819b032e 0x22c02682f50b52 0xc741a08049000e) (w 0x16c41ae81b30076 0xee0db861103ae 0x98c35282b506dd 0x17c332820100ca)) (q (w 0x60c18c80df0062 0x16c40d985a908ee 0xec1eb813703ae 0xcfc18e861106ba) (w 0x28c04581b70716 0xa407e404985ee 0x6cc04580490162 0xec1eb81d70b62))) (q (q (w 0xa60db861106ba 0x9b41a3841108ed 0x2fc03b80290136 0x16c40d1833f0716) (w 0xd7401d83d703ae 0xf5c23d81b70c22 0x75c2d8835d0076 0x1d8a014c1b70c22)) (q (w 0x1a9416184790872 0x75c2d881c50c52 0x4dc05081b70c22 0x12618e86068077) (w 0x12c410d807d0905 0x10fc1d385010dfe 0x1d84366851f07f6 0x224c35282c30ef6)))) (q (q (q (w 0x1a6410280350092 0x17a01ac31d0286 0x16a40c1804981be 0x22c10e86a51126) (w 0x2fc03b80350c9e 0x1ccc01d831d067e 0x2842e385b10052 0x4dc0eb81a306ba)) (q (w 0x184401981b3038a 0xc0a98019036e 0xd602483308053 0x1dc01dc8e9017d) (w 0x2ac01a85a88093 0x1e24352404d836e 0xa4026873280c3 0x1360a980330006))) (q (q (w 0x16c444680510369 0xa7c401814f0716 0x284172830d00c6 0x1ae0db86110366) (w 0x40a036c2a50d49 0x1bc164804f06e2 0x16c39180650b52 0xd041c5806d0cca)) (q (w 0x193c0368140809f 0x13c0d9803f00a2 0x46c028809b0c9e 0x1a9422683190c22) (w 0x640db804d00d6 0xfc01981530006 0x147a027c1b30052 0x16a406f878d102a))))) (q (q (q (q (w 0xbc39184110192 0xc7403586110cca 0xa402681b3007e 0x640db80030066) (w 0xa940a9809d000e 0xa4026806b0d4a 0x54c00c81b70066 0x147c42e405b8006)) (q (w 0xecc06f8815052a 0x9b419d802d0062 0x184418e838b00b6 0x1ac352844d0632) (w 0xc00c81b7009a 0xa401f803302a6 0x16a2016c04f0366 0xe7c40a85510712))) (q (q (w 0x143a027c33b01be 0x2c402dc51f0e02 0x50402182d100c2 0xfc016864f05f6) (w 0x1a94027809b0366 0xcc014804d00d6 0x54c0018019036e 0x1dc01d8330805b)) (q (w 0x102c15f802f0112 0x13c04d8131005a 0x6dc026806b0d4a 0xcc00180190052) (w 0x4c4024402d82a6 0xee0db809b0c9e 0x199419f82f703fd 0xc401a86290162)))) (q (q (q (w 0xcc401d8051004e 0x6dc30885a90366 0x22c044864e804f 0xd12013c1b7004e) (w 0x99c240806507de 0x1c8c42f84110716 0x1844332802f0282 0x2740988007001e)) (q (w 0xb4402d83488063 0xd617f82fd063a 0xd4115805704b1 0xd603c809d058a) (w 0xd401784190061 0x1c2d481b30152 0x3c04e8131017a 0xcc014804d004e))) (q (q (w 0x54c00c81b7005a 0x29c17e400f8006 0x27400780b1008e 0xa4026802d004e) (w 0x54c01980030032 0x3e00080038366 0x6620384130341 0x154013c1a50005)) (q (w 0x4a43f882028053 0xc241c2402d8b62 0xbe02081950866 0xc014840d034a) (w 0xc61ee80298366 0xbe20681b3005d 0x145404181e500cd 0x79c04a84f70db6))))))) (q (q (q (q (q (q (w 0x190c01682030256 0x1572019c3290d32 0x11dc1378313055e 0x4740fb81c30896) (w 0x1a942d485c70066 0x81402a86830bc6 0x6cc00c800305d2 0xd6018833101ae)) (q (w 0x1a942d480330b8d 0xc10286830bc6 0xcc406b81b30032 0xce01a81870062) (w 0xfcc13782a7059d 0x17c2f4403b88ea 0xfb418a82950c2e 0x2ec01d847307a2))) (q (q (w 0x80c18c813f027a 0xfbc016829f044e 0x654017801d0702 0x10640c381890066) (w 0xc1748031006a 0x35c06f81b30032 0xa2007c00f0662 0xd5200cc0030002)) (q (w 0xa600182e90002 0xa2016c15d0bb1 0x113c3494029801e 0xbe2f3809505a6) (w 0xe4c21d85950de5 0x79c06880a1005e 0x740c386430406 0xba4014804100aa)))) (q (q (q (w 0xcc406b81b30006 0x3e00c83dd001e 0x66001802d0d0d 0x16a436182c50e09) (w 0xc2f1832909ee 0xc00086830cca 0xb4c138865a8053 0x1040bb8384805b)) (q (w 0x19ea017c35d032a 0xc60208003050e 0xce19480950925 0x17842c8805710c5) (w 0x176a019c2310066 0x522019c033119e 0x224c1378449076e 0xc201ac8cd07a6))) (q (q (w 0xc02082d30066 0xba40178035005a 0x16c41ae81370006 0x75c0148041015e) (w 0x77447a4029801e 0x40d2402d8366 0xa60148003005a 0x642c088cf0bcd)) (q (w 0x2840e2800305a6 0x3e0078029026e 0x660018001004d 0x3c00c80ab0301) (w 0x1e7c03985be801f 0x6600e8041001e 0x6400780e700bd 0x864093858e803b))))) (q (q (q (q (w 0x104007801d0b42 0x1a42de401d8032 0x7400c800f0432 0x1a44091800e8033) (w 0x25c02585ef0082 0x172404280190846 0x25c02585ef001e 0x36200cc0190846)) (q (w 0x76215856301ce 0xde2013c0410d06 0x7e420783010b4a 0x91c42088d10da6) (w 0xa014c3cd0682 0x93c32d82e9004e 0xf3419080290c2e 0x433540038bfa))) (q (q (w 0x9e02086830006 0x13ca014c37d110d 0x13f4182802d803a 0x23417e402f81a2) (w 0x6fc07b81910f72 0xbc00e81d90052 0x34427e82130316 0x9e41398211041e)) (q (w 0x6f4016402984da 0x3c00c80af0c9e 0x13d2016c0970316 0x1572014c02d0052) (w 0x9e427380290bde 0xb4139826d09ea 0xb614e800e8053 0x81a017c3410201)))) (q (q (q (w 0x8140024031860a 0xa6014800e800b 0x1f143dc80c50695 0x744366403381ee) (w 0xd7c01b8004806b 0x4d41b08045031a 0x1fc25585b705de 0x141c2b68563010e)) (q (w 0x138c0738001085a 0x1b62014c00f0052 0x64327403b83e6 0x1dcc19e40298052) (w 0x23401d403f9102 0x12b40fa403b8bb2 0x1a1c001867a8083 0x1be43ee40038d02))) (q (q (w 0x1262021c29701a2 0x15b424b817f005a 0x10c30b80630856 0xa5c09082530482) (w 0x86401682e68087 0xb621585630e02 0x1dbc088805302e9 0x71c084807b080a)) (q (w 0x39c24c82ad039a 0x125c07584ab0abe 0xd0c2de404582fe 0x3c215856d092e) (w 0x562024c685008f 0x82c22d82eb0512 0x12e16f8447075e 0x156c0978093023d)))))) (q (q (q (q (q (w 0x1b04073825f06c6 0x15b42b184a309a6 0x3e4333827f0856 0x21042078341108a) (w 0xc840bf865108ee 0x199a026c023079a 0x7e43c08277003a 0x3c1e685e5009a)) (q (w 0x1c7c34840238046 0x8e34e800f0046 0x15f2027c01d001d 0x1d142b684d301ee) (w 0x3401440518ac2 0x462006c0170026 0xa2009c1e903de 0x2e00a800b0022))) (q (q (w 0x1492006c33f0019 0xaa44444011818a 0x1d5c1c1826b047a 0x197418282b9111a) (w 0x5442118209003a 0x1c24019401581a2 0x10b42b684d30ad6 0x1a441b585be802f)) (q (w 0x176a00ac015002e 0x138200ac0150412 0x82433d401780fe 0x79c31c4015802a) (w 0x16e41e2808d0db2 0x15b4269801500ea 0xce03885c9085a 0x24c405848b03e1)))) (q (q (q (w 0x5fc102856d09a6 0x5c365881b0132 0x14e21685630e02 0x140b680370f25) (w 0x10141af87b90082 0x206c00b80530326 0xba42328033061e 0x1b2c2b6849709a6)) (q (w 0x10b42b18701040a 0x196a002c09902fe 0x532016c02d0086 0x3cc040816d03de) (w 0x10b42b684d30ad2 0x64c258403382fe 0xcc10280170906 0x158c38084d30126))) (q (q (w 0x15b424b830f0132 0x1a142ec817f085a 0x14016c67d005a 0x1e342c74005802a) (w 0x10b42b5870900e2 0x540168005063a 0x140278024800b 0x16007800102a2)) (q (w 0x125c0bf82ad0211 0xc200ac4270ada 0x134433d402d842a 0x1fc20240338d0a) (w 0xb64025800c806f 0x209c01b400d8c72 0x39c22f876f0376 0x125c25582050abe))))) (q (q (q (q (w 0x10a42b186c10ada 0x1ecc22540378132 0x1c2400580370256 0x79c00284290ad6) (w 0x10e00680a0806f 0x2c04b8009006e 0xde0f3800507ba 0x12ac00f802105cd)) (q (w 0x10a42b187010ada 0x126c15d8058803f 0x121c06d80f51016 0xd6c156810f0fc2) (w 0x11641fe843f0432 0x12ac10284550a02 0x1b2c22688190ada 0x10a42b18831003e))) (q (q (w 0x8140f781568043 0xd6c427404b8376 0x202c14c803f067a 0x12c26e810f0a4a) (w 0x12ac10288310042 0x15ac38487010ada 0x158c365844d1032 0xeac2db40218852)) (q (w 0x10a42b1802101c6 0x8601b846505d2 0xf7401080010011 0x7840064021800a) (w 0x25c34280330cd6 0x19f421480050016 0x79c01080470067 0x8ac04688fc8043)))) (q (q (q (w 0x1441bb81af0772 0xde2b684d301ee 0x18e401b883508f5 0x109400280330572) (w 0x64c00b8404806f 0x2064380820506be 0x10942b186cb089a 0xdc00f800f007f)) (q (w 0x26401f401f8042 0x1a2402285be806f 0x1f1400283dd040a 0x116212856d09a6) (w 0x1b4c180824d0045 0x23402283cd0eae 0x10942b684d30db2 0xae4007800507ba))) (q (q (w 0x8c01b800e8047 0x1f140f140378042 0xdc0018049008b 0x7c212856d09a6) (w 0x141ee800b08ca 0x141ee80090042 0x8c004401f8002 0x8e000800507ba)) (q (w 0x8c007817f061d 0x15b424b801f0042 0x1f140064037884a 0xdc00180490072) (w 0x24212856d09a6 0x2c232801f0256 0x4010800507ba 0xe3c0838688801b))))))))) (q (q (q (q (q (w 0x4b4009401f871a 0x7842af80710bb6 0x10a42b68497001a 0x8c0f3801f0086) (w 0x158c360800d0016 0x2421485610e8a 0x26000800507ba 0xcc34281e70089)) (q (w 0x1400580090cf6 0x26214856d09a6 0x51c3dc80110081 0x64c00b803f080a) (w 0x15b426982050132 0x20bc22688190e02 0x3c21485630d96 0x124006c00d08ca))) (q (q (w 0x282004c009089a 0x79c26885e5009a 0x1400483dd0046 0x340048005004e) (w 0x34001866a801b 0xd941ee84650002 0x16e2001c0050012 0x171a002c01d00e2)) (q (w 0x2635586a500e6 0x18f2006c00b0cc1 0x2c09c40118016 0x199411085c68017) (w 0x214091868e8027 0xcbc2f140178b8e 0x1c243c685a8803b 0x740bf8499098e)))) (q (q (q (w 0x171c34180850d4a 0xa2c1448260803b 0x1f742ae828f0062 0x74356802f0016) (w 0xc1422680170482 0xb2004c0090026 0x9ec188400b856a 0x6a40d580f1011a)) (q (w 0x21422284bf0d8e 0xc142e3817f03e6 0x90435685e306fa 0x760048013002e) (w 0x1f7420a885f0055 0x90400e889b022a 0xc14004801706fa 0xb2c44440098026))) (q (q (w 0x22009c37d04d6 0x25c33a40098032 0xc0c35b40178012 0x7e1b686a4803b) (w 0x1ab4193843b0039 0x5a00ec0090cea 0xb8c3f4401f803e 0x86332817f01ce)) (q (w 0x2433a83290bc5 0x19d407b88f88047 0x171a013c17f0012 0xfc415a839d006a) (w 0x7b41e6800d07ea 0x9c347400d84a6 0x8c010801d001a 0x178a006c017003e))))) (q (q (q (q (w 0x340048675012a 0x361b481188013 0x2400b81d10b8d 0x14004c0190d06) (w 0xe341c882b2800b 0x6600185ca802f 0x136422181c7016d 0x24c0d58015011e)) (q (w 0x158c102817f03e6 0x24213856d09a6 0x1740668028802b 0x7e1048008803b) (w 0x1a4c34480150b7d 0x24001801f0bb6 0x27400d8010802b 0x1e1208305000e))) (q (q (w 0x3c41ba80e706a5 0xc4410a808d0f72 0x134c1be801304ca 0x9042b186c10ada) (w 0xc1828007003a 0x146406740038012 0x1da41dc808d01e2 0xcbc0f98805083a)) (q (w 0x2c09740078482 0xf40f58119001a 0x157c22283a300e2 0x1b7424b82e9000e) (w 0x14cc2b485550ac2 0x94c012856d09a6 0x109c2b186c1002e 0xc7408b40078012)))) (q (q (w 0xec07381f3078a 0xc01280070bb2 0x15b42698253040a 0x158436e85630d82) (w 0xe00a8009084e 0x2400180710031 0x40048151000a 0xf0012)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h20 h27 h28 h32 h42 h44 h46 h50 h52 h58 h59 h64 h76 h80 h96 h106 h114 h123 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2550303 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u96 (R u80 Z1646 80) 96),(R u57 Z2927 57),Z4004⟩,⟨Z476,(R u37 Z1906 37),Z3318,(R Z4137 u112 112)⟩,⟨(R (R Z983 u84 84) u91 91),(R Z2222 u123 123),Z3708,(R (R Z983 u84 84) u91 91)⟩,⟨(R u57 Z1242 57),Z2690,Z3880,(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z43 1),(R u50 (R u42 Z1732 42) 50),(R u121 Z2979 121),Z4040⟩,⟨(R u80 (R u76 Z592 76) 80),(R u37 Z1972 37),Z3458,Z4160⟩,⟨(R u85 Z1066 85),Z2385,Z3760,(R u85 Z1066 85)⟩,⟨Z1337,(R u50 Z2765 50),(R Z3911 u72 72),Z1337⟩⟩,⟨⟨(R u1 Z104 1),Z1799,(R u57 Z3117 57),Z4090⟩,⟨Z688,Z2026,Z3564,Z688⟩,⟨(R u85 Z1111 85),Z2425,Z3792,(R u85 Z1111 85)⟩,⟨Z1470,Z2814,(R Z3955 u78 78),Z1470⟩⟩,⟨⟨Z261,Z1865,(R Z3208 u128 128),Z4109⟩,⟨(R u20 Z894 20),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3644,(R u20 Z894 20)⟩,⟨(R u85 Z1169 85),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3858,(R u85 Z1169 85)⟩,⟨(R u96 Z1541 96),(R (R Z2880 u52 52) u64 64),(R Z3977 u79 79),(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u37 (R u1 Z1677 1) 37),(R u121 Z2932 121),Z4008⟩,⟨(R u76 Z488 76),(R u101 Z1933 101),Z3325,Z4148⟩,⟨(R u20 Z992 20),(R u76 Z2269 76),Z3715,(R u20 Z992 20)⟩,⟨(R u121 Z1271 121),(R (R Z2699 u84 84) u114 114),Z3884,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1763 u106 106) u114 114),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4045⟩,⟨(R u80 (R u76 Z602 76) 80),(R u101 Z1987 101),Z3512,Z4164⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2389,Z3764,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u50 Z2770 50),(R Z3915 u72 72),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z127 65),Z1809,(R u121 Z3143 121),Z4095⟩,⟨(R Z748 u16 16),Z2031,Z3570,(R Z748 u16 16)⟩,⟨(R u21 Z1133 21),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3823,(R u21 Z1133 21)⟩,⟨Z1507,Z2829,(R Z3959 u78 78),Z1507⟩⟩,⟨⟨Z308,(R u37 (R Z1888 u5 5) 37),(R (R Z3232 u59 59) u64 64),Z4113⟩,⟨(R u50 (R u20 Z899 20) 50),Z2170,Z3653,(R u50 (R u20 Z899 20) 50)⟩,⟨Z1182,(R (R Z2616 u52 52) u59 59),Z3862,Z1182⟩,⟨(R u27 Z1565 27),Z2886,Z3983,(R u27 Z1565 27)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 (R u65 Z1703 65) 101),(R u121 Z2940 121),Z4012⟩,⟨(R u27 Z528 27),(R u101 Z1937 101),Z3333,Z4152⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u101 Z2313 101),Z3721,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u37 (R u21 Z2719 21) 37),(R (R Z3897 u72 72) u79 79),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z71 65),Z1773,(R (R Z3100 u123 123) u128 128),Z4049⟩,⟨(R u76 Z615 76),(R u101 Z1999 101),Z3521,(R u76 Z615 76)⟩,⟨(R u21 Z1081 21),Z2395,Z3780,(R u21 Z1081 21)⟩,⟨(R (R u27 Z1367 27) u59 59),Z2794,(R Z3941 u78 78),(R (R u27 Z1367 27) u59 59)⟩⟩,⟨⟨Z141,Z1814,(R (R (R Z3179 u46 46) u58 58) u64 64),Z4099⟩,⟨(R u21 (R u1 Z842 1) 21),Z2064,Z3578,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1143 21),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3827,(R u21 Z1143 21)⟩,⟨Z1519,Z2840,(R Z3964 u79 79),Z1519⟩⟩,⟨⟨(R Z379 u16 16),(R u101 Z1892 101),Z3251,Z4128⟩,⟨Z936,(R (R Z2195 u44 44) u59 59),Z3660,Z936⟩,⟨(R u20 Z1195 20),(R Z2641 u123 123),Z3868,(R u20 Z1195 20)⟩,⟨(R u27 Z1571 27),(R Z2907 u128 128),Z3991,(R u27 Z1571 27)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u50 (R u42 Z1726 42) 50),(R u121 Z2944 121),Z4016⟩,⟨(R Z534 u12 12),(R u37 Z1960 37),Z3341,Z4156⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2378 u78 78) u106 106) u112 112),Z3752,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1331,(R u101 (R u85 Z2745 85) 101),(R Z3905 u72 72),Z1331⟩⟩,⟨⟨(R u1 Z92 1),Z1787,Z3105,Z4084⟩,⟨Z622,Z2019,Z3528,Z622⟩,⟨(R u85 Z1103 85),Z2402,Z3786,(R u85 Z1103 85)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z2806,(R Z3949 u78 78),(R u96 (R u76 Z1439 76) 96)⟩⟩,⟨⟨(R Z163 u12 12),(R Z1840 u44 44),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4104⟩,⟨(R u85 (R u65 Z868 65) 85),(R u57 Z2076 57),Z3602,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1157 85),(R u50 Z2551 50),Z3833,(R u85 Z1157 85)⟩,⟨(R u96 Z1530 96),Z2852,(R (R Z3972 u79 79) u112 112),(R u96 Z1530 96)⟩⟩,⟨⟨Z459,(R u101 Z1898 101),(R (R Z3260 u123 123) u128 128),Z4132⟩,⟨(R u20 Z946 20),(R Z2217 u123 123),Z3668,(R u20 Z946 20)⟩,⟨(R u96 Z1223 96),(R Z2646 u123 123),Z3876,(R u96 Z1223 96)⟩,⟨(R u96 Z1588 96),(R u57 Z2923 57),Z3998,(R u96 Z1588 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R u96 Z1654 96) u128 128),(R u57 Z2928 57),Z4005⟩,⟨(R u42 Z477 42),(R u37 Z1908 37),Z3321,(R Z4138 u112 112)⟩,⟨(R (R Z984 u84 84) u91 91),Z2257,Z3710,(R (R Z984 u84 84) u91 91)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z2695 u84 84) u114 114),Z3881,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u1 Z44 1),Z1751,Z3052,(R Z4041 u112 112)⟩,⟨(R u80 (R u76 Z596 76) 80),Z1983,Z3467,Z4161⟩,⟨(R u85 Z1068 85),Z2386,Z3761,(R u85 Z1068 85)⟩,⟨Z1338,(R u50 Z2766 50),(R Z3912 u72 72),Z1338⟩⟩,⟨⟨(R u65 Z116 65),Z1800,(R u57 Z3118 57),Z4092⟩,⟨(R (R Z695 u16 16) u46 46),Z2028,Z3566,(R (R Z695 u16 16) u46 46)⟩,⟨Z1129,(R (R Z2430 u79 79) u112 112),Z3810,Z1129⟩,⟨Z1496,Z2815,(R Z3956 u78 78),Z1496⟩⟩,⟨⟨Z262,Z1866,(R Z3210 u128 128),Z4110⟩,⟨(R u50 (R u20 Z896 20) 50),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3645,(R u50 (R u20 Z896 20) 50)⟩,⟨(R u85 Z1170 85),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3859,(R u85 Z1170 85)⟩,⟨Z1544,(R (R Z2881 u52 52) u64 64),(R Z3978 u79 79),Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u37 (R u1 Z1678 1) 37),(R u121 Z2933 121),Z4009⟩,⟨(R u76 Z499 76),(R u101 Z1934 101),Z3327,Z4149⟩,⟨(R u20 Z995 20),Z2276,Z3716,(R u20 Z995 20)⟩,⟨(R Z1282 u91 91),Z2700,Z3885,(R Z1282 u91 91)⟩⟩,⟨⟨(R u65 Z65 65),Z1765,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4046⟩,⟨(R u80 (R u76 Z604 76) 80),(R u101 Z1995 101),Z3515,Z4165⟩,⟨Z1076,Z2390,Z3775,Z1076⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R u50 Z2771 50),(R Z3916 u72 72),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z128 65),Z1810,(R u121 Z3144 121),Z4096⟩,⟨(R Z749 u16 16),Z2043,Z3572,(R Z749 u16 16)⟩,⟨(R u21 Z1140 21),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3824,(R u21 Z1140 21)⟩,⟨Z1510,Z2830,(R Z3960 u78 78),Z1510⟩⟩,⟨⟨Z309,(R u101 Z1889 101),(R (R Z3233 u59 59) u64 64),(R Z4124 u112 112)⟩,⟨(R u50 Z903 50),(R (R Z2191 u44 44) u59 59),Z3654,(R u50 Z903 50)⟩,⟨(R u20 Z1188 20),(R (R Z2618 u52 52) u59 59),Z3863,(R u20 Z1188 20)⟩,⟨(R u27 Z1566 27),Z2889,Z3984,(R u27 Z1566 27)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 (R u65 Z1704 65) 101),(R u121 Z2941 121),Z4013⟩,⟨(R u27 Z529 27),(R u101 Z1939 101),Z3335,Z4153⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u101 Z2317 101),Z3722,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩,⟨(R Z1313 u58 58),(R u37 (R u21 Z2720 21) 37),(R Z3898 u72 72),(R Z1313 u58 58)⟩⟩,⟨⟨Z87,Z1775,(R (R Z3101 u123 123) u128 128),Z4079⟩,⟨Z618,(R u101 Z2000 101),Z3522,Z618⟩,⟨(R u21 Z1083 21),Z2398,Z3782,(R u21 Z1083 21)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z2801 u114 114),(R Z3942 u78 78),(R u96 (R u76 Z1432 76) 96)⟩⟩,⟨⟨(R u20 Z147 20),Z1818,(R (R Z3180 u58 58) u64 64),Z4100⟩,⟨(R u21 (R u1 Z847 1) 21),(R u57 (R u42 Z2067 42) 57),Z3579,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1144 21),Z2488,Z3828,(R u21 Z1144 21)⟩,⟨Z1520,Z2841,(R Z3968 u79 79),Z1520⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1894 101),Z3257,Z4129⟩,⟨(R u27 (R u20 Z941 20) 27),Z2201,Z3661,(R u27 (R u20 Z941 20) 27)⟩,⟨(R u20 Z1201 20),(R Z2642 u123 123),Z3873,(R u20 Z1201 20)⟩,⟨(R u27 Z1572 27),(R Z2909 u128 128),Z3993,(R u27 Z1572 27)⟩⟩⟩,⟨⟨⟨Z35,(R u42 Z1727 42),(R (R u121 Z2945 121) u123 123),Z4036⟩,⟨(R u76 Z542 76),(R u37 Z1961 37),Z3351,Z4157⟩,⟨(R u85 Z1060 85),(R (R (R Z2381 u78 78) u106 106) u112 112),Z3756,(R u85 Z1060 85)⟩,⟨Z1332,(R u101 (R u85 Z2746 85) 101),(R Z3906 u72 72),Z1332⟩⟩,⟨⟨(R u1 Z99 1),Z1788,(R u57 Z3106 57),(R Z4085 u112 112)⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z2020,Z3540,(R (R (R Z665 u69 69) u78 78) u79 79)⟩,⟨(R u85 Z1106 85),Z2406,Z3787,(R u85 Z1106 85)⟩,⟨(R u21 Z1449 21),Z2811,(R Z3951 u78 78),(R u21 Z1449 21)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z1842 u44 44) u52 52),(R Z3205 u128 128),(R Z4105 u112 112)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u121 Z2102 121),Z3608,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1159 85),(R u50 Z2560 50),Z3835,(R u85 Z1159 85)⟩,⟨Z1533,Z2855,(R Z3974 u79 79),Z1533⟩⟩,⟨⟨Z465,(R u101 Z1901 101),(R (R Z3262 u123 123) u128 128),(R Z4134 u112 112)⟩,⟨(R u27 Z954 27),(R Z2219 u123 123),Z3670,(R u27 Z954 27)⟩,⟨(R (R Z1231 u72 72) u84 84),Z2678,Z3877,(R (R Z1231 u72 72) u84 84)⟩,⟨(R (R Z1605 u79 79) u91 91),(R u57 Z2924 57),(R Z3999 u112 112),(R (R Z1605 u79 79) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 (R u1 Z1666 1) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4006⟩,⟨(R u42 Z478 42),(R u37 Z1911 37),Z3322,(R Z4139 u112 112)⟩,⟨(R (R Z986 u84 84) u91 91),(R u76 Z2258 76),Z3712,(R (R Z986 u84 84) u91 91)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z2696 u84 84) u114 114),Z3882,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1759 u106 106) u114 114),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4043⟩,⟨(R u80 (R u76 Z597 76) 80),(R u101 Z1985 101),Z3508,Z4162⟩,⟨(R u85 Z1069 85),Z2387,Z3762,(R u85 Z1069 85)⟩,⟨Z1340,Z2767,(R Z3913 u72 72),Z1340⟩⟩,⟨⟨(R u65 Z117 65),Z1801,(R u57 Z3124 57),Z4093⟩,⟨Z743,Z2029,Z3568,Z743⟩,⟨(R u21 Z1130 21),(R (R Z2432 u79 79) u112 112),Z3813,(R u21 Z1130 21)⟩,⟨Z1500,Z2823,(R Z3957 u78 78),Z1500⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z1868,Z3211,Z4111⟩,⟨(R u20 Z897 20),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3651,(R u20 Z897 20)⟩,⟨(R u85 Z1171 85),Z2594,Z3860,(R u85 Z1171 85)⟩,⟨(R Z1551 u78 78),(R (R Z2884 u52 52) u64 64),(R Z3979 u79 79),(R Z1551 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 (R u65 Z1692 65) 101),(R u121 Z2934 121),Z4010⟩,⟨Z512,(R u101 Z1935 101),Z3328,Z4150⟩,⟨(R u20 Z1001 20),(R Z2299 u46 46),Z3718,(R u20 Z1001 20)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u37 (R u21 Z2710 21) 37),Z3886,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z67 65),Z1770,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4047⟩,⟨(R u76 Z606 76),(R u101 Z1997 101),Z3517,Z4166⟩,⟨(R u21 Z1078 21),Z2391,Z3776,(R u21 Z1078 21)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z2777,(R Z3917 u72 72),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z130 65),Z1811,Z3158,Z4097⟩,⟨Z830,Z2049,Z3574,Z830⟩,⟨(R u21 Z1141 21),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3825,(R u21 Z1141 21)⟩,⟨Z1517,Z2837,(R Z3961 u79 79),Z1517⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u79 79),(R u101 Z1890 101),(R (R Z3234 u59 59) u64 64),Z4126⟩,⟨Z926,(R (R Z2193 u44 44) u59 59),Z3656,Z926⟩,⟨(R u20 Z1189 20),Z2630,Z3864,(R u20 Z1189 20)⟩,⟨Z1569,Z2891,Z3989,Z1569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1712,(R u121 Z2942 121),Z4014⟩,⟨(R u27 Z531 27),Z1957,Z3337,Z4154⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2325,Z3724,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u101 (R u85 Z2736 85) 101),(R Z3899 u72 72),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z88,Z1782,(R Z3102 u123 123),Z4080⟩,⟨Z619,Z2011,Z3524,Z619⟩,⟨(R u21 Z1085 21),Z2400,Z3783,(R u21 Z1085 21)⟩,⟨(R u96 Z1433 96),(R Z2802 u114 114),(R Z3944 u78 78),(R u96 Z1433 96)⟩⟩,⟨⟨(R u20 Z151 20),Z1831,(R (R (R Z3181 u46 46) u58 58) u64 64),Z4101⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 (R u42 Z2070 42) 57),Z3589,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1154,(R u57 (R u50 Z2490 50) 57),Z3829,Z1154⟩,⟨(R Z1524 u32 32),Z2849,(R Z3969 u79 79),(R Z1524 u32 32)⟩⟩,⟨⟨(R u1 Z420 1),(R u101 Z1895 101),(R (R Z3258 u123 123) u128 128),Z4130⟩,⟨(R u27 (R u20 Z944 20) 27),Z2209,Z3663,(R u27 (R u20 Z944 20) 27)⟩,⟨(R Z1206 u32 32),(R Z2644 u123 123),Z3874,(R Z1206 u32 32)⟩,⟨(R Z1577 u32 32),(R Z2910 u128 128),Z3994,(R Z1577 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u50 Z1728 50),(R u121 Z2973 121),Z4037⟩,⟨(R u76 Z547 76),(R u37 Z1969 37),Z3399,Z4158⟩,⟨(R u85 Z1062 85),Z2382,Z3758,(R u85 Z1062 85)⟩,⟨Z1335,Z2753,(R Z3908 u72 72),Z1335⟩⟩,⟨⟨(R u1 Z102 1),Z1796,(R u57 Z3111 57),(R Z4086 u112 112)⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z2022,Z3545,(R (R (R Z666 u69 69) u78 78) u79 79)⟩,⟨(R u85 Z1108 85),Z2408,Z3789,(R u85 Z1108 85)⟩,⟨(R u21 Z1452 21),Z2812,(R (R Z3952 u78 78) u112 112),(R u21 Z1452 21)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z1843 u44 44) u52 52),(R Z3206 u128 128),Z4107⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2106 121),Z3610,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1166 85),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3841,(R u85 Z1166 85)⟩,⟨(R u96 Z1537 96),Z2859,(R Z3975 u79 79),(R u96 Z1537 96)⟩⟩,⟨⟨(R u42 Z466 42),(R u101 (R Z1904 u69 69) 101),(R Z3263 u123 123),(R Z4135 u112 112)⟩,⟨(R u27 Z956 27),(R Z2220 u123 123),Z3680,(R u27 Z956 27)⟩,⟨Z1235,Z2679,Z3878,Z1235⟩,⟨(R u96 (R u80 Z1635 80) 96),(R u57 Z2925 57),(R Z4000 u112 112),(R u96 (R u80 Z1635 80) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u37 (R u1 Z1672 1) 37),(R u121 Z2931 121),Z4007⟩,⟨(R u42 Z479 42),(R u101 Z1932 101),Z3323,(R Z4140 u112 112)⟩,⟨(R u20 Z990 20),(R u76 Z2259 76),Z3713,(R u20 Z990 20)⟩,⟨(R u121 Z1268 121),(R (R Z2697 u84 84) u114 114),Z3883,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1762 u106 106) u114 114),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4044⟩,⟨(R u80 (R u76 Z598 76) 80),(R u101 Z1986 101),Z3509,Z4163⟩,⟨(R u85 Z1073 85),Z2388,Z3763,(R u85 Z1073 85)⟩,⟨(R u27 Z1358 27),Z2768,(R Z3914 u72 72),(R u27 Z1358 27)⟩⟩,⟨⟨(R u65 Z118 65),Z1808,(R u121 Z3132 121),Z4094⟩,⟨(R Z747 u16 16),Z2030,Z3569,(R Z747 u16 16)⟩,⟨(R u21 Z1131 21),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3820,(R u21 Z1131 21)⟩,⟨Z1506,Z2824,(R Z3958 u78 78),Z1506⟩⟩,⟨⟨Z305,Z1869,Z3231,Z4112⟩,⟨(R u50 (R u20 Z898 20) 50),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3652,(R u50 (R u20 Z898 20) 50)⟩,⟨Z1180,(R (R Z2615 u52 52) u59 59),Z3861,Z1180⟩,⟨Z1553,(R (R Z2885 u52 52) u64 64),(R Z3980 u79 79),Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 (R u65 Z1698 65) 101),(R u121 Z2939 121),Z4011⟩,⟨(R u27 Z524 27),(R u101 Z1936 101),Z3331,Z4151⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z2304 101),Z3719,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u37 (R u21 Z2716 21) 37),(R (R Z3896 u72 72) u78 78),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z69 65),Z1771,(R (R Z3099 u123 123) u128 128),Z4048⟩,⟨(R u80 (R u76 Z609 76) 80),(R u101 Z1998 101),Z3519,Z4167⟩,⟨(R u21 Z1080 21),Z2392,Z3778,(R u21 Z1080 21)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z2793,(R (R Z3940 u78 78) u79 79),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩,⟨⟨Z139,Z1813,Z3167,Z4098⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2059 u72 72) u112 112),Z3577,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1142 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3826,(R u21 Z1142 21)⟩,⟨Z1518,Z2838,(R Z3962 u79 79),Z1518⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u79 79),(R u101 Z1891 101),(R (R Z3236 u59 59) u64 64),Z4127⟩,⟨(R (R Z932 u84 84) u114 114),(R (R Z2194 u44 44) u59 59),Z3658,(R (R Z932 u84 84) u114 114)⟩,⟨(R u20 Z1194 20),Z2639,Z3866,(R u20 Z1194 20)⟩,⟨(R u27 Z1570 27),Z2892,Z3990,(R u27 Z1570 27)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u50 Z1724 50),(R u121 Z2943 121),Z4015⟩,⟨(R u27 Z532 27),(R u37 Z1959 37),Z3339,Z4155⟩,⟨(R u21 Z1049 21),(R (R (R Z2377 u78 78) u106 106) u112 112),Z3735,(R u21 Z1049 21)⟩,⟨Z1319,(R u101 (R u85 Z2742 85) 101),(R Z3901 u72 72),Z1319⟩⟩,⟨⟨(R u1 Z90 1),Z1785,(R (R Z3103 u123 123) u128 128),Z4083⟩,⟨Z621,Z2016,Z3525,Z621⟩,⟨Z1102,Z2401,Z3784,Z1102⟩,⟨(R u76 Z1436 76),(R Z2804 u114 114),(R Z3948 u78 78),(R u76 Z1436 76)⟩⟩,⟨⟨(R u20 Z160 20),(R (R Z1839 u44 44) u52 52),(R (R Z3183 u46 46) u58 58),Z4102⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 (R u42 Z2074 42) 57),Z3591,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1156 85),(R Z2537 u114 114),Z3830,(R u85 Z1156 85)⟩,⟨(R u96 Z1527 96),Z2850,(R Z3971 u79 79),(R u96 Z1527 96)⟩⟩,⟨⟨Z455,(R u101 Z1896 101),(R (R Z3259 u123 123) u128 128),Z4131⟩,⟨(R u27 (R u20 Z945 20) 27),Z2214,Z3665,(R u27 (R u20 Z945 20) 27)⟩,⟨(R u96 Z1217 96),(R Z2645 u123 123),Z3875,(R u96 Z1217 96)⟩,⟨(R u96 Z1583 96),(R Z2911 u128 128),Z3997,(R u96 Z1583 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u50 (R u42 Z1729 42) 50),(R u121 Z2976 121),Z4038⟩,⟨(R (R Z564 u79 79) u91 91),(R u37 Z1970 37),Z3427,Z4159⟩,⟨(R u85 Z1064 85),Z2383,Z3759,(R u85 Z1064 85)⟩,⟨Z1336,(R u50 Z2764 50),(R (R Z3909 u72 72) u112 112),Z1336⟩⟩,⟨⟨(R u1 Z103 1),Z1797,(R u57 Z3112 57),Z4089⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z2025,Z3563,(R (R (R Z668 u69 69) u78 78) u79 79)⟩,⟨(R u85 Z1109 85),Z2420,Z3791,(R u85 Z1109 85)⟩,⟨(R u21 Z1462 21),Z2813,(R Z3954 u78 78),(R u21 Z1462 21)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z1844 u44 44) u52 52),(R Z3207 u128 128),Z4108⟩,⟨Z883,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3620,Z883⟩,⟨(R u85 Z1168 85),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3854,(R u85 Z1168 85)⟩,⟨(R u96 Z1539 96),Z2863,(R Z3976 u79 79),(R u96 Z1539 96)⟩⟩,⟨⟨(R u42 Z469 42),Z1905,Z3317,(R Z4136 u112 112)⟩,⟨Z981,(R Z2221 u123 123),Z3707,Z981⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2681,Z3879,(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R u57 Z2926 57),Z4003,(R u96 (R u80 Z1640 80) 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
