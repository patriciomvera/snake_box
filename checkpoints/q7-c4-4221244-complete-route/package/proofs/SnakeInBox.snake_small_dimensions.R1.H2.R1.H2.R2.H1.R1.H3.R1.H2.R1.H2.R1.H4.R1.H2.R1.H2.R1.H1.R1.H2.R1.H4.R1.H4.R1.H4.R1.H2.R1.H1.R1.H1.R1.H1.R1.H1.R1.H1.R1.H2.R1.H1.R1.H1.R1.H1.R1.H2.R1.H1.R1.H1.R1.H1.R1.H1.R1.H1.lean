import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2075409 : Store4 := (node (node (node (node (node (lf 57349) (lf 62126769446929) (lf 123709890961617) (lf 3318163)) (node (lf 96216999387271) (lf 68723839311925) (lf 68726792429645) (lf 138553766936676)) (node (lf 155037179535378) (lf 127008023109831) (lf 2056371) (lf 155037179535378)) (node (lf 468400752277372964) (lf 132506252353681) (lf 3178765) (lf 468400752277372964))) (node (node (lf 11074117765) (lf 132503030800529) (lf 486445941139456068) (lf 3219847)) (node (lf 1543675923) (lf 139101174472877) (lf 1135037413527748780) (lf 1543675923)) (node (lf 104463940632718) (lf 1794255) (lf 2056411) (lf 104463940632718)) (node (lf 483375) (lf 52232641372183) (lf 3326241) (lf 483375))) (node (node (lf 13355901063) (lf 32988905898004) (lf 9076870068535266394310) (lf 105564391079976)) (node (lf 12147925139) (lf 1581121) (lf 508967238281003088) (lf 12147925139)) (node (lf 55528894308389) (lf 15906611405) (lf 9445872513900345000124) (lf 55528894308389)) (node (lf 15906349229) (lf 6376087635) (lf 3309867) (lf 15906349229))) (node (node (lf 84122371432581) (lf 1531963) (lf 7047258153) (lf 1966192)) (node (lf 14429642887) (lf 1613893) (lf 1007667) (lf 14429642887)) (node (lf 1368103) (lf 1712209) (lf 17248821441) (lf 1368103)) (node (lf 12819226791) (lf 15101305037) (lf 3326271) (lf 12819226791)))) (node (node (node (lf 1106053) (lf 132503030849705) (lf 123709823844560) (lf 3309923)) (node (lf 11745222791) (lf 11658900736126696767532) (lf 13429788191944442740780) (lf 11745222791)) (node (lf 14698373275) (lf 126457663250566) (lf 16980549861) (lf 14698373275)) (node (lf 128104447402149) (lf 745555) (lf 3277077) (lf 128104447402149))) (node (node (lf 7231862348606289805445) (lf 3959857203) (lf 9003074085041039229124) (lf 117657408552976)) (node (lf 3422740499) (lf 16980091061) (lf 62129856700463) (lf 3422740499)) (node (lf 12751913102) (lf 6241787981) (lf 68727731888189) (lf 12751913102)) (node (lf 1417261) (lf 51682885550102) (lf 3309861) (lf 1417261))) (node (node (lf 22541666164743) (lf 9002857885867424759956) (lf 1908841) (lf 1474612)) (node (lf 12147925125) (lf 35738221944865) (lf 508966138500743216) (lf 12147925125)) (node (lf 10773132750418941878276) (lf 6376005711) (lf 17248936127) (lf 10773132750418941878276)) (node (lf 3288719399) (lf 1126020867820241050) (lf 3227955) (lf 3288719399))) (node (node (lf 1155085) (lf 4228341811) (lf 860201) (lf 126456722931776)) (node (lf 18143619751945) (lf 6778626117) (lf 67076786634802) (lf 18143619751945)) (node (lf 1324114368224616454) (lf 6510223437) (lf 1157563658807279808) (lf 1324114368224616454)) (node (lf 16040452239) (lf 53332690034775) (lf 3244363) (lf 16040452239)))) (node (node (node (lf 4630618117) (lf 106114751766697) (lf 1859683) (lf 3244397)) (node (lf 2951695233922430500872) (lf 139101174472891) (lf 139104396091597) (lf 2951695233922430500872)) (node (lf 12684845197) (lf 57179302821896) (lf 2023639) (lf 12684845197)) (node (lf 97318121808009) (lf 14430134419) (lf 3277079) (lf 97318121808009))) (node (node (lf 2617434119) (lf 12148170899) (lf 9003074083391570215076) (lf 105563317338136)) (node (lf 1677893651) (lf 174826644299822) (lf 132507192058031) (lf 1677893651)) (node (lf 53330676293649) (lf 7315628109) (lf 68727664771132) (lf 53330676293649)) (node (lf 4094009381) (lf 1108004270018969750) (lf 3227943) (lf 4094009381))) (node (node (lf 1677795333) (lf 106115288703145) (lf 7584161895) (lf 126455917625396)) (node (lf 1252013892092182534) (lf 35738289045536) (lf 9445818464107210014928) (lf 1252013892092182534)) (node (lf 125905692598437) (lf 5302181903) (lf 140754267521214) (lf 125905692598437)) (node (lf 3154436111) (lf 6510321741) (lf 3244349) (lf 3154436111))) (node (node (lf 112709673787525) (lf 16845873339) (lf 132506789388457) (lf 131955757547606)) (node (lf 17593863929864) (lf 1630279) (lf 2007251) (lf 17593863929864)) (node (lf 127004935774343) (lf 7583965201) (lf 3227907) (lf 127004935774343)) (node (lf 62125695688745) (lf 1843297) (lf 3211601) (lf 62125695688745)))) (node (node (node (lf 9463472261) (lf 132504104607917) (lf 1876069) (lf 3285391)) (node (lf 936845489248256140) (lf 106115557138605) (lf 130307497500845) (lf 936845489248256140)) (node (lf 120958896783500) (lf 745549) (lf 8389615675) (lf 120958896783500)) (node (lf 8560118009301034123400) (lf 6174687252) (lf 3244315) (lf 8560118009301034123400))) (node (node (lf 10134560903) (lf 33538661720085) (lf 495453140528414758) (lf 131951596797976)) (node (lf 3556941829) (lf 12953575599) (lf 16040911023) (lf 3556941829)) (node (lf 1351717) (lf 14027432077) (lf 141304224653501) (lf 1351717)) (node (lf 12685025453) (lf 14564376728) (lf 3162411) (lf 12685025453))) (node (node (lf 79790579942186610048679940) (lf 105565532881064) (lf 7584161893) (lf 1753174)) (node (lf 10268893319) (lf 1153027620231151800) (lf 9445818464106941382832) (lf 10268893319)) (node (lf 99517413499013) (lf 16040730831) (lf 17249050849) (lf 99517413499013)) (node (lf 11879702695) (lf 139103322218715) (lf 3211583) (lf 11879702695))) (node (node (lf 13758472325) (lf 35738222026805) (lf 68727060930661) (lf 131956428636256)) (node (lf 972878684850667668) (lf 5839052807) (lf 2023635) (lf 972878684850667668)) (node (lf 26940786663461) (lf 123709085573265) (lf 3318163) (lf 26940786663461)) (node (lf 62126769446957) (lf 53332622934096) (lf 3277149) (lf 62126769446957))))) (node (node (node (node (lf 155653) (lf 91882494649641645491191824) (lf 141302345474265) (lf 3342687)) (node (lf 113809185431687) (lf 68723839311917) (lf 68726792429613) (lf 131956831289446)) (node (lf 1269907) (lf 118211393151111) (lf 1859795) (lf 1269907)) (node (lf 468396903785332744) (lf 1080987069898670284) (lf 3260685) (lf 468396903785332744))) (node (node (lf 13221601413) (lf 132504104607889) (lf 486445941139456036) (lf 3309947)) (node (lf 3422724115) (lf 16980123837) (lf 1957999) (lf 3422724115)) (node (lf 10335993998) (lf 14631420108) (lf 2056379) (lf 10335993998)) (node (lf 163831125229612) (lf 51682885648454) (lf 3178789) (lf 163831125229612))) (node (node (lf 13356032135) (lf 101716973625493) (lf 9076870068535266394278) (lf 123156577386536)) (node (lf 10268876933) (lf 35738356260913) (lf 508967238281003056) (lf 10268876933)) (node (lf 55528088969221) (lf 15906480269) (lf 9445872513899808129212) (lf 55528088969221)) (node (lf 15906218125) (lf 8255168603) (lf 3326251) (lf 15906218125))) (node (node (lf 92918464454789) (lf 4228358203) (lf 925801) (lf 2064508)) (node (lf 1253401) (lf 630853) (lf 811091) (lf 1253401)) (node (lf 25841275035655) (lf 6510223439) (lf 141304224686305) (lf 25841275035655)) (node (lf 11745419407) (lf 16980386013) (lf 3350935) (lf 11745419407)))) (node (node (node (lf 9798992004) (lf 106114751783057) (lf 140752589652184) (lf 3342691)) (node (lf 13892968591) (lf 11658900734477227950124) (lf 139104396091621) (lf 13892968591)) (node (lf 10403094669) (lf 5436399685) (lf 16980549813) (lf 10403094669)) (node (lf 101716705222823) (lf 679955) (lf 3293461) (lf 101716705222823))) (node (node (lf 1105927) (lf 3557187603) (lf 9003074085041039229092) (lf 125353990062096)) (node (lf 10403111059) (lf 16980091053) (lf 1648379043718479918) (lf 10403111059)) (node (lf 35736342700049) (lf 7315529805) (lf 68726792364093) (lf 35736342700049)) (node (lf 3288703013) (lf 1108004270019068102) (lf 3326245) (lf 3288703013))) (node (node (lf 1677795335) (lf 9002839869819446395028) (lf 7047274597) (lf 105565196386356)) (node (lf 1237015) (lf 292768064666468384) (lf 141303419363565) (lf 1237015)) (node (lf 10773348923201055662084) (lf 7449747535) (lf 140754267586798) (lf 10773348923201055662084)) (node (lf 4228259887) (lf 1810525) (lf 3277107) (lf 4228259887))) (node (node (lf 1207006484530044932) (lf 3959840795) (lf 132506789404901) (lf 131954281152576)) (node (lf 17593863946260) (lf 6778560517) (lf 2023669) (lf 17593863946260)) (node (lf 1324114368627269638) (lf 62128917192781) (lf 3162371) (lf 1324114368627269638)) (node (lf 1450033) (lf 53332690001999) (lf 3260747) (lf 1450033)))) (node (node (node (lf 2483200005) (lf 97318390276241) (lf 6913040483) (lf 3260781)) (node (lf 2951695242168969035784) (lf 12685107381) (lf 139104396091565) (lf 2951695242168969035784)) (node (lf 103364428988556) (lf 57179973926920) (lf 16577781975) (lf 103364428988556)) (node (lf 128105521160329) (lf 6241804309) (lf 3293463) (lf 128105521160329))) (node (node (lf 4764917767) (lf 1482805) (lf 9003074085041038983332) (lf 123155503644696)) (node (lf 3556941843) (lf 174826577149998) (lf 16175194319) (lf 3556941843)) (node (lf 1297089471455625232) (lf 14027432133) (lf 563017030879117372) (lf 1297089471455625232)) (node (lf 7315234853) (lf 1108003719927611542) (lf 3260711) (lf 7315234853))) (node (node (lf 22541666230281) (lf 106115288703129) (lf 62129454243881) (lf 131953475846196)) (node (lf 1252047976952643590) (lf 35738154827808) (lf 9445818464107210014896) (lf 1252047976952643590)) (node (lf 99517145063557) (lf 7449862223) (lf 140753999085758) (lf 99517145063557)) (node (lf 7449468967) (lf 8389402717) (lf 3277117) (lf 7449468967))) (node (node (lf 11611021453) (lf 12819325083) (lf 131957033582760) (lf 138552827412566)) (node (lf 119309428007049) (lf 5839118407) (lf 2007219) (lf 119309428007049)) (node (lf 95668787273862) (lf 62128917192721) (lf 3252619) (lf 95668787273862)) (node (lf 62126769446959) (lf 53332690051153) (lf 3293521) (lf 62126769446959)))) (node (node (node (lf 10000343173) (lf 132503030833297) (lf 59930162520101) (lf 3342703)) (node (lf 936845489248256136) (lf 12953559221) (lf 139104127393965) (lf 936845489248256136)) (node (lf 120958896734348) (lf 745551) (lf 1702428837122097210) (lf 120958896734348)) (node (lf 8560118009301034107016) (lf 5503483924) (lf 3211553) (lf 8560118009301034107016))) (node (node (lf 13355786375) (lf 32988906012708) (lf 468430992672604198) (lf 138548666662936)) (node (lf 10182836929063844724740) (lf 1581247) (lf 16040714415) (lf 10182836929063844724740)) (node (lf 29140078370853) (lf 14832738501) (lf 141304224522429) (lf 29140078370853)) (node (lf 15906250925) (lf 15034163352) (lf 3195179) (lf 15906250925))) (node (node (lf 84122371432583) (lf 105565532881048) (lf 7584161893) (lf 1835104)) (node (lf 14429659287) (lf 1153027620231151792) (lf 9445818463007429755056) (lf 14429659287)) (node (lf 125906229502117) (lf 16040714439) (lf 17249050817) (lf 125906229502117)) (node (lf 12819243183) (lf 15101305051) (lf 3244351) (lf 12819243183))) (node (node (lf 13758734477) (lf 68723839311931) (lf 62129722662989) (lf 138553498501216)) (node (lf 972878684850667656) (lf 6912794631) (lf 2023603) (lf 972878684850667656)) (node (lf 22542605918217) (lf 132506252353741) (lf 3326211) (lf 22542605918217)) (node (lf 35737416572945) (lf 53332622934048) (lf 3293533) (lf 35737416572945))))) (node (node (node (node (lf 155655) (lf 106114751783081) (lf 141302345441489) (lf 3162467)) (node (lf 11745239183) (lf 68723570810925) (lf 13429734148748914294828) (lf 138553901154406)) (node (lf 1532059) (lf 127008023044231) (lf 1859763) (lf 1532059)) (node (lf 468400752277372936) (lf 1728595) (lf 3178773) (lf 468400752277372936))) (node (node (lf 13221666949) (lf 8855234388183685070992) (lf 468429893160960036) (lf 98965710602256)) (node (lf 5570207763) (lf 12685058221) (lf 62129856897103) (lf 5570207763)) (node (lf 12751945878) (lf 1679437) (lf 2072701) (lf 12751945878)) (node (lf 1433773) (lf 51682885648406) (lf 3227941) (lf 1433773))) (node (node (lf 7305658333200028598407) (lf 6936804533563976614036) (lf 9076870068535266164902) (lf 126455112319016)) (node (lf 12147957909) (lf 35738356260897) (lf 4169459615997977296944) (lf 12147957909)) (node (lf 55528894341157) (lf 1695823) (lf 9335178535360133824700) (lf 55528894341157)) (node (lf 8707709976289488437388) (lf 4501428942933745877018) (lf 3260721) (lf 8707709976289488437388))) (node (node (lf 92919001325701) (lf 4094124083) (lf 7584161833) (lf 117660629778496)) (node (lf 18143619768341) (lf 827461) (lf 811059) (lf 18143619768341)) (node (lf 56628003282983) (lf 7583965263) (lf 141304224686273) (lf 56628003282983)) (node (lf 12819226767) (lf 16980353229) (lf 3162443) (lf 12819226767)))) (node (node (node (lf 1409359877) (lf 132504104607919) (lf 140752589652176) (lf 3178861)) (node (lf 927837190414786694) (lf 106115557187765) (lf 132507057823949) (lf 927837190414786694)) (node (lf 12684845205) (lf 4765294601) (lf 16443547829) (lf 12684845205)) (node (lf 97318121824393) (lf 5839151123) (lf 3326229) (lf 97318121824393))) (node (node (lf 1543577607) (lf 1378133375302656018) (lf 8707908163813707907236) (lf 92369177608216)) (node (lf 7748434236364146507923) (lf 1564735) (lf 1648378493358686254) (lf 7748434236364146507923)) (node (lf 53328528744465) (lf 6241755205) (lf 68727664902236) (lf 53328528744465)) (node (lf 4094042157) (lf 972895731106496662) (lf 3162407) (lf 4094042157))) (node (node (lf 2751537159) (lf 9002857884217955877012) (lf 7047274597) (lf 123157382692916)) (node (lf 47830433718291) (lf 35738289143856) (lf 132507192107217) (lf 47830433718291)) (node (lf 10773348927599370608644) (lf 6375989319) (lf 1153058960071049406) (lf 10773348927599370608644)) (node (lf 7449485359) (lf 6510321755) (lf 3309875) (lf 7449485359))) (node (node (lf 9731940485) (lf 4501284810151336230938) (lf 128108608659625) (lf 138551351017536)) (node (lf 13745371906056) (lf 125907840311429) (lf 2056437) (lf 13745371906056)) (node (lf 96218610196615) (lf 7584096337) (lf 3187075) (lf 96218610196615)) (node (lf 35737416622121) (lf 1576312652513886286) (lf 3293515) (lf 35737416622121)))) (node (node (node (lf 4630683653) (lf 132503030833321) (lf 194620404039779) (lf 3309933)) (node (lf 792713258540826760) (lf 139100906021045) (lf 139104127590605) (lf 792713258540826760)) (node (lf 120956615032972) (lf 57179973910536) (lf 2056315) (lf 120956615032972)) (node (lf 6789194545579406164104) (lf 6241689621) (lf 3162395) (lf 6789194545579406164104))) (node (node (lf 4765048839) (lf 33538661834789) (lf 1892455) (lf 125354526933016)) (node (lf 1677893637) (lf 12953575611) (lf 16175194287) (lf 1677893637)) (node (lf 1297089473536073752) (lf 14832771277) (lf 68726725247036) (lf 1297089473536073752)) (node (lf 7315365933) (lf 123709622509721) (lf 3309863) (lf 7315365933))) (node (node (lf 2751602697) (lf 101716973658265) (lf 860263) (lf 138550545711156)) (node (lf 10268893331) (lf 869299194305118384) (lf 8892402629997261095088) (lf 10268893331)) (node (lf 125906229469349) (lf 6375989263) (lf 137455464202430) (lf 125906229469349)) (node (lf 7449600047) (lf 8389369933) (lf 3309885) (lf 7449600047))) (node (node (lf 13758505101) (lf 9224227824150620029082) (lf 131957033566376) (lf 125359358771296)) (node (lf 828746454143238280) (lf 6912860231) (lf 2056439) (lf 828746454143238280)) (node (lf 126455515504774) (lf 101553901350691461298487312) (lf 3260675) (lf 126455515504774)) (node (lf 35737416605737) (lf 53332690051105) (lf 3342673) (lf 35737416605737)))) (node (node (node (lf 11074084997) (lf 106114751733905) (lf 55531981545509) (lf 3252619)) (node (lf 936845489248239752) (lf 139101174472885) (lf 1080994217999302828) (lf 936845489248239752)) (node (lf 10403111055) (lf 181425459019852) (lf 2072827) (lf 10403111055)) (node (lf 385069) (lf 6174572564) (lf 3244321) (lf 385069))) (node (node (lf 11208351879) (lf 32988906012692) (lf 495453140528185382) (lf 98967321215016)) (node (lf 10268876947) (lf 1564859) (lf 1080995317645164718) (lf 10268876947)) (node (lf 55528357437477) (lf 15906480325) (lf 9445872513900345131228) (lf 55528357437477)) (node (lf 15906218149) (lf 6376104027) (lf 3244331) (lf 15906218149))) (node (node (lf 92918464454791) (lf 101716906541208) (lf 860261) (lf 1867876)) (node (lf 118207768879239) (lf 1153027620231119024) (lf 1007715) (lf 118207768879239)) (node (lf 125905692565637) (lf 13893165199) (lf 17248952545) (lf 125905692565637)) (node (lf 11879702671) (lf 16980353243) (lf 3277119) (lf 11879702671))) (node (node (lf 918828891648401540) (lf 68723570860085) (lf 68727060930637) (lf 126459138850916)) (node (lf 972878684850651272) (lf 56630687948871) (lf 2056419) (lf 972878684850651272)) (node (lf 26940786663433) (lf 123709085556881) (lf 3350935) (lf 26940786663433)) (node (lf 62126769446953) (lf 53332622835744) (lf 3342685) (lf 62126769446953))))) (node (node (node (node (lf 141838207991812) (lf 97318524493969) (lf 1153045214430691536) (lf 3228003)) (node (lf 13892722831) (lf 11658630518499585720364) (lf 13429788193594314162220) (lf 13892722831)) (node (lf 1794203) (lf 126458200178887) (lf 1728691) (lf 1794203)) (node (lf 468400752277356552) (lf 712787) (lf 3227925) (lf 468400752277356552))) (node (node (lf 13221798021) (lf 1466419) (lf 486445941139210276) (lf 1179664)) (node (lf 1812127763) (lf 139100905971885) (lf 62129856897071) (lf 1812127763)) (node (lf 12751945870) (lf 5436448837) (lf 68727732019293) (lf 12751945870)) (node (lf 12483674284) (lf 47834259308566) (lf 3260709) (lf 12483674284))) (node (node (lf 1122313) (lf 9002857885867424759972) (lf 9076870067985174806694) (lf 138549740404776)) (node (lf 99516071190661) (lf 35738356162593) (lf 508967238012370992) (lf 99516071190661)) (node (lf 55528894275589) (lf 5436465223) (lf 9445872510601273245884) (lf 55528894275589)) (node (lf 1433647) (lf 14832853147) (lf 3162419) (lf 1433647))) (node (node (lf 92919001391241) (lf 8254890043) (lf 7584161833) (lf 125357211287616)) (node (lf 13745439023113) (lf 565253) (lf 679987) (lf 13745439023113)) (node (lf 56627600613383) (lf 62128917192783) (lf 141304224555201) (lf 56627600613383)) (node (lf 16040583343) (lf 1135030266232520908) (lf 3195211) (lf 16040583343)))) (node (node (node (lf 4630585349) (lf 132503030849681) (lf 140752589619408) (lf 3195245)) (node (lf 2951623176328392572936) (lf 12953559227) (lf 132507057823917) (lf 2951623176328392572936)) (node (lf 14832328853) (lf 57179973926980) (lf 2023655) (lf 14832328853)) (node (lf 128105521160359) (lf 14698602707) (lf 3211543) (lf 128105521160359))) (node (node (lf 4764803079) (lf 12550840499) (lf 9003056068993060733092) (lf 1245208)) (node (lf 1220629) (lf 174826644299834) (lf 16175194343) (lf 1220629)) (node (lf 53330676293657) (lf 7315497029) (lf 68727664902204) (lf 53330676293657)) (node (lf 7315267629) (lf 1108004270019068054) (lf 3211559) (lf 7315267629))) (node (node (lf 22541666164741) (lf 9002857885867424645268) (lf 7584161895) (lf 125356405981236)) (node (lf 47830433718279) (lf 35738289143840) (lf 132507192107185) (lf 47830433718279)) (node (lf 99517413531813) (lf 7449731143) (lf 140754267586750) (lf 99517413531813)) (node (lf 4228243495) (lf 8389369947) (lf 3178813) (lf 4228243495))) (node (node (lf 95117487743109) (lf 12819341499) (lf 132506789404841) (lf 125358687682646)) (node (lf 17593863946248) (lf 13691822212) (lf 2007267) (lf 17593863946248)) (node (lf 127005338443943) (lf 6510223377) (lf 3195139) (lf 127005338443943)) (node (lf 26941189333009) (lf 1576312102422495310) (lf 3342667) (lf 26941189333009)))) (node (node (node (lf 4630814725) (lf 106114751766673) (lf 15504023779) (lf 3342701)) (node (lf 936828446616682632) (lf 16980091067) (lf 139104127590573) (lf 936828446616682632)) (node (lf 120958896783508) (lf 647245) (lf 8389615707) (lf 120958896783508)) (node (lf 8560081976655523119240) (lf 6174687300) (lf 3195163) (lf 8560081976655523119240))) (node (node (lf 9597689991) (lf 29140480991253) (lf 495453140528414790) (lf 126454038577176)) (node (lf 3556974613) (lf 12953575611) (lf 16040911055) (lf 3556974613)) (node (lf 1297089473536073744) (lf 15906513101) (lf 141304224653533) (lf 1297089473536073744)) (node (lf 11879686309) (lf 15034163414) (lf 3326247) (lf 11879686309))) (node (node (lf 2751668233) (lf 106115288604825) (lf 7047274537) (lf 1572928)) (node (lf 118207768879251) (lf 9445602264933595545776) (lf 9445818464107209818288) (lf 118207768879251)) (node (lf 125905424130181) (lf 14027448519) (lf 17249050865) (lf 125905424130181)) (node (lf 4058562945784431820814) (lf 12839492374438441861196) (lf 3326269) (lf 4058562945784431820814))) (node (node (lf 11610988677) (lf 1548349) (lf 1941613) (lf 126458870415456)) (node (lf 972861642219094152) (lf 6912925767) (lf 2023651) (lf 972861642219094152)) (node (lf 1384489) (lf 132506252353743) (lf 3293443) (lf 1384489)) (node (lf 62125695672361) (lf 53332689952801) (lf 3178845) (lf 62125695672361)))) (node (node (node (lf 13221568645) (lf 132504104607913) (lf 59930162274341) (lf 3187075)) (node (lf 1204243) (lf 12953559213) (lf 1135039063399170220) (lf 1204243)) (node (lf 12819062927) (lf 1695949) (lf 16980599003) (lf 12819062927)) (node (lf 483373) (lf 1761367) (lf 3293473) (lf 483373))) (node (node (lf 13355835527) (lf 29140413874196) (lf 131407277777095) (lf 1376296)) (node (lf 99516071190675) (lf 1564847) (lf 1974385) (lf 99516071190675)) (node (lf 29139809902597) (lf 13758931085) (lf 9445872513900345131196) (lf 29139809902597)) (node (lf 12684992653) (lf 8255152219) (lf 3260715) (lf 12684992653))) (node (node (lf 92919001325703) (lf 105565532782744) (lf 7047258153) (lf 1884262)) (node (lf 14429642899) (lf 1153027620096901296) (lf 1007699) (lf 14429642899)) (node (lf 125906229436549) (lf 16040714383) (lf 17248952513) (lf 125906229436549)) (node (lf 16040468655) (lf 139103322218701) (lf 3309887) (lf 16040468655))) (node (node (lf 9731956871) (lf 35738221977645) (lf 68727060930605) (lf 131956697071716)) (node (lf 155035032051730) (lf 56630687883271) (lf 2056403) (lf 155035032051730)) (node (lf 26940786647049) (lf 132505178579089) (lf 3211529) (lf 26940786647049)) (node (lf 62125695639569) (lf 53332488618016) (lf 3211615) (lf 62125695639569))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1e32f844f0cc1 0x91612284f3049d 0x93e0648159054a 0x1a2606481530489) (w 0xe5a345c3870749 0x69a346c52d09be 0x150a15bc2b70572 0x8f215cc54709da)) (q (w 0x94c1244543816e 0x14441d545478536 0x10b427784328d1f 0x10ce0f4808c885b) (w 0x1a4627c84ff0a95 0xe62349c51d0a79 0x14441d74695870e 0x1a6606c800a8d2f))) (q (q (w 0xeb61d684f90761 0x19021d8c6190b65 0x10da2d9c25504a6 0x156c2a046418826) (w 0x18842f3469b8a3a 0x184e30c86128d3b 0x1a6a34fc51d0a81 0x142c34d46a1853a)) (q (w 0x158420546a3853a 0x113e22784c68d4b 0x1092353c2bb0a9d 0x95c31f46a989c6) (w 0x14fa356c6570d57 0x156434f46af8a3a 0x165e31085968d63 0x69a359c4fb0491)))) (q (q (q (w 0xd0c2a246b58422 0xf2c23b85448d6f 0x1aee24582b88d73 0x18f22bcc5790b25) (w 0x164e2d9864b04ae 0xc742e086010bd9 0x8c412445b38346 0x1afe10f82d68d7b)) (q (w 0x170a360c2bb05b9 0x4a22e1c1a30afa 0x139421246c38576 0xaa428585408d8b) (w 0x1b2612a863e8d8f 0x6dc0d346cb8c92 0x1b3e24882b88d9b 0x1b4631c84590c69))) (q (q (w 0xae2369c21f0335 0x147c1e446d588ee 0x1b661ef84068daf 0x68a36dc4e70735) (w 0xf8c36345c18b82 0x1b7e10082d28dbb 0x152a370c4e70479 0x18742b846e38a3a)) (q (w 0x1b9e00385bd0dcb 0xa5614a82a7034d 0xc7400386e50bd1 0x41c1ee83c88dcb) (w 0xa5c15581a68dd3 0xaae2be857a852f 0xe5c2bdc4e30841 0x1af606086bc8afb))))) (q (q (q (q (w 0x1092375c4e30735 0x199a376c14108c2 0x11e433046ef85ca 0xe1c1d146f18cba) (w 0x1bd61b683fe8de7 0x1bde26c81bb09a1 0x69a37cc4d10942 0x11fc29746fb8a46)) (q (w 0x1bfe17283968dfb 0x1a380c4770a59 0xe622b8c5730ae2 0xc42273c23f09ce) (w 0x414092457388c2 0x15ce02b85728e07 0x1972382c2810a61 0x2bc1ce470785ca))) (q (q (w 0xdb423383128e13 0x1b9e37381a28e17 0x2dc386c4e10479 0x1c32387c7050502) (w 0x68a382c7050502 0x137c29645bd8b7a 0x1374210470d8732 0x17a62f4831c8e23)) (q (w 0x69a389c28d034d 0x14c2149c2a50526 0x1c561cb82a589be 0x1c5e29081070791) (w 0x8fa24cc4990855 0x1b408d4719816e 0x89e113824c8e37 0xe5a38ec4970855)))) (q (q (q (w 0x15ac003471f87a2 0x40c092456b8ada 0x1c8628e854c8adb 0x14c2391c0730131) (w 0x1652392c23d09c2 0x86c04c45958c3e 0x1ca615e85548e4f 0xc4a395c061012d)) (q (w 0xa14297472d808e 0x1a742ff472f88fe 0x1ca21f7c3ef063a 0x78c046469d8a46) (w 0x78e14c8712811b 0x1c4e11f84e50845 0xcde26c833709a5 0x10c2269c0570309))) (q (q (w 0xdc418947298a0a 0x22e04581268e63 0x46a399c0850135 0x12e40d3473580e6) (w 0x1ce61c783aa8e6f 0x1cee16f81b70489 0x1cf6147829f034d 0x91239fc6ef0735)) (q (w 0x83416e47418272 0x1d0e1bb840e841b 0x3e23a2c4790a5d 0x91200dc0fb0036) (w 0xdc418a4747818a 0x9d23a5c0550e93 0x2bc3a0474d820a 0x1d46245853e8e9f)))))) (q (q (q (q (q (w 0x1b723a9c2f7074d 0x76c36647558ace 0x1d5e04481288d9b 0x91a3acc44708e5) (w 0x92a3adc4ef0a0a 0x15323aec4ef0a0a 0xaac003475f83be 0x1d8602a83148557)) (q (w 0x4a23b1c3710991 0x57c1254765810a 0x104c21c47678a1a 0x1d0613b87408ed3) (w 0x1bea3b5c4130875 0xa440d3476d83be 0x12d437d476f8542 0xb7a3b8c5530a9e))) (q (q (w 0x10c23b9c2990432 0x1dde29e877589fa 0x1bec0d382bd0a9d 0x154427a85528ef3) (w 0x154e17286808aa3 0x232219c35f0865 0x3142a3403d807a 0x151e284871c811b)) (q (w 0x1a38ec5090eed 0x15bc00345778aee 0x1e2ba80068adf 0x68a2bac5b90345) (w 0x16fc0d145b98b76 0x16ee2e4822c8347 0x8b22dfc5cb0459 0x171c11645c98b9a)))) (q (q (q (w 0x171e2f2831c845b 0xc722e5c5e70639 0x17b418e45cd8bd6 0xc762f7831c8bcb) (w 0x10522f3c6070829 0x182420a45eb8c16 0x105630284148bdb 0x16b228dc6230a35)) (q (w 0x187c2ba45ad8c3e 0x8b630f822c8aeb 0x10522e3c61f0b8d 0x188430744158c3e) (w 0x15be310856e8bdf 0x172a2dcc6210b71 0x18742c345cb8c42 0x169630e85a48b0f))) (q (q (w 0x16ea2d8c61d0b61 0x18742f345bb8c3a 0x169e30c85a68bcf 0x17122c1c6190b05) (w 0x186400345c58c32 0x68e30c81a2800f 0x162a2e6c6190b99 0x18042cf458b8c02)) (q (w 0x17ce30085f28b3f 0x15da2fdc6010bf5 0x18042f245778c02 0x17862f185e08bcb) (w 0x16da2d5c5e30b55 0x178c2c645b78bc6 0x175e2f185d68b1b 0x1d2a2d0c5e30b41))))) (q (q (q (q (w 0x50438945e388ce 0x14d423b84308c03 0x181e0a084268c0b 0x18260a086c50475) (w 0x182e11582290dcd 0x183e120823d027e 0xea41c682f90ae1 0x804168438d874a)) (q (w 0x197422c8660874b 0x186622e865c8753 0x1d8a30ec377080d 0x14c0c3461f88c6) (w 0x15440dc876c8c43 0xaec16e82d90a9e 0x4bc37a46238a22 0x76c0f280948d8b))) (q (q (w 0x108c26e852c8dcf 0xe2c1c486e48e27 0x1d8e1b683148e97 0x10922a9c55300ae) (w 0x2bc27182450272 0x12723b6c39d072e 0x8f20dec341037a 0x14742a747778db6)) (q (w 0x11dc25184c28ef7 0xa2a3bec6af0e42 0x69a3bfc5750b9e 0xc72105c2170416) (w 0x40210bc36706d6 0x164406940a7814e 0x1ae426440d3800e 0x8bc3a646b987fe)))) (q (q (q (w 0x1df6288877c8e9b 0xb4a3c0c2bb05b5 0xe3c374478383fa 0x37c056451f8a3e) (w 0x30408182310722 0x1e1610586268dd3 0x1e1e03686e90015 0x1e262f286150911)) (q (w 0xe5a080c10104d9 0x14443bd478b879a 0x1e3e1e586d48f1b 0xabe15781a10561) (w 0x196415d850b0ef9 0x131a158c4650ab6 0x195a3bec5550946 0xdb435c4791825e))) (q (q (w 0xac43c8850b0a3a 0xaec3c642b188ca 0xd042a046b98ab6 0x61c20f84c88f27) (w 0x1e5602b836d062a 0xc52158c2a90561 0x1dea3cbc05705ca 0x11dc26047998ab6)) (q (w 0x11941b687968f37 0x1e7e2ad87808f3b 0x7f43ce86b90ccd 0x1fc03980948f3b) (w 0x1e743cf86648f43 0xac615881fd03d6 0xac23cec3530981 0x15c07742b18552))))))) (q (q (q (q (q (q (w 0x1e8e23c84208f3f 0xa1a3d2c3d307fd 0x99c2ba87a78b9e 0xf4c3d4c5350a5a) (w 0x198c32e84790f57 0x170c10b47ad8466 0x14b41ff851704ce 0xf4c38947af8a6a)) (q (w 0x7dc3d647b188f2 0x1eb615881fd03e2 0x46c0ac83410389 0x1e1c0d383230192) (w 0x21408381050016 0x4a4092807f010e 0x171c3d347b38dd2 0xd9c1b5851704ce))) (q (q (w 0x4f426485350a5a 0xd9e1e987b108f2 0x93408e801d0129 0x2c3c380c90226) (w 0x13b428087b301c2 0x1ba434e85550416 0xdae15d85110536 0x128c34ec36d098d)) (q (w 0x154c1b3862b06d6 0xb042328233025a 0x154e1e986f486d7 0x1eb4158836b0cc6) (w 0x108c209816a86d7 0x4bc1b386668f0f 0xb440ea87ae8f67 0x11e41b3813d0986)))) (q (q (q (w 0x1ecc32e83d30f62 0x1eb41b582330cc6 0x14c21b3c4650562 0x14442aa436b8a32) (w 0x7c40fb87aa8f5b 0x19bc23c823303fa 0xd9c33786730f2a 0x1aba158c2b108ca)) (q (w 0xadc3c643678ab6 0x19ce2b283670926 0x60a3cac25f0489 0x1eae02480ef0062) (w 0x1db23d7c55f0f01 0x1ae437782a904be 0x198c09780e302ee 0x171c30684868f63))) (q (q (w 0x1ed60d7832b0f67 0x1ed43dbc3890dfd 0x1ed61ff83fb0692 0x1ed43dcc2e50af9) (w 0x109a3d8c2b10f62 0x6bc24347b5802a 0x1ef62ab86e28f77 0x197c28987bf895e)) (q (w 0x5407847c18cc2 0x142c33986608f87 0x4e41134673853a 0x155c3c6422789d2) (w 0x9a42dd85bc8f8b 0xa6c3d786608b77 0x7ac3e3c12f0cae 0x1f2e28883b28f93))))) (q (q (q (q (w 0xfba3e6c1ad0a69 0x1ede1ff83490f6e 0x1f3e24082e90af9 0x9ec1b547b78f6e) (w 0xac43e487b686d7 0x4e43ca47b18f62 0x1ec43e483fa8f6f 0x1f0433147b18562)) (q (w 0x10ee019843a8f83 0x1f260e681c90ed1 0x1f4602780b501e1 0x1d2a211c4130845) (w 0x1f4e1cc839d05d2 0x1f0a3eac353086d 0xc421d47c3809e 0x1f5e25784d88877))) (q (q (w 0x1ed23ecc4130841 0x19cc32b47b58286 0x159433046738cc6 0x1eca2b2c6630cae) (w 0xcc421347db8662 0x2c42b847dd865a 0x170c30b47df8bd2 0x1f8e19884208fc3)) (q (w 0x19ca3f2c4af0aa1 0x104c21d46738562 0x1fa62ab86608fcf 0x50c06987e70f81) (w 0x5fc07780f10142 0x1f0633982b1025e 0x185c2d787bb0f0d 0x3c405082ab0ade)))) (q (q (q (w 0x1f743d580570306 0x1e1e09781ed0f3e 0x1fae30685ad02d5 0x109c21287bb0826) (w 0x1e1c02787c30306 0xac43e087ab0fba 0x19cc0f6812f0f62 0x147423b853c8ce7)) (q (w 0x1eae02b83128f0f 0x1f06293841b09d1 0x109a388c7110a5d 0xf4c33947c38a56) (w 0x60a339c65d0f62 0x6bc3e647b18026 0x155425785688f9b 0x2bc3db47ed8a9e))) (q (q (w 0x5dc07180f1030e 0xc9c195857c8f6f 0x32c17883ac8fdf 0xb941dd80ef0622) (w 0x1fc61f880e300ae 0x1fce33082230c4d 0x1b8a3e3c12d0f8e 0x124c35747f58966)) (q (w 0x1fc23fbc50b054e 0xac43e347918f22 0x1a7a3c8c7910fe2 0x1eda34fc50b0aae) (w 0x4bc169827700ae 0x19ce3c886670ce6 0x1ede193832b0d19 0xaec3b8821905b5)))))) (q (q (q (q (q (w 0x144414d87c78abe 0xac43c886730cfe 0x1e461e983fa8ce7 0x14c2339c4690ce5) (w 0xcc06947f18a2e 0x2843e882e50622 0x117c02b80ef01e2 0x17023fcc6730cde)) (q (w 0x1fda3fdc1ed03ea 0x88c3d747fd8aae 0x1994314829b0447 0x19c43fc812f025a) (w 0xaca158c2b10ce6 0xe241cb46298bba 0x157c15b87708ce7 0x1b8c0f387788f5f))) (q (q (w 0xeca3fcc7f70f1a 0x58c0c247ff8722 0x200e15f87709003 0xada3c5c3890f15) (w 0x140412547f78fee 0x201e1e98662900b 0x20263b682770e29 0x15f61e984790af9)) (q (w 0x1b8c405c1e70979 0xe44005480d8f1a 0x1be625986f8901f 0x204625a82bf0a99) (w 0xd8c187834d07f9 0x1204174868c9027 0xd2c1a384368903 0x2056225865e8697)))) (q (q (q (w 0x205e17580b50739 0xc2240cc2810a5d 0x1644068435b86b6 0xdbc1fe481b800e) (w 0xadc14c873a903b 0x122c29e473b8ac2 0x20261728808903f 0xc42410c4790e21)) (q (w 0x11dc216482385ca 0xb5c2678366904b 0x133e39084b50ede 0xff2390c55b0e41) (w 0x184005482786da 0x129417a84369053 0x8960ef82249057 0x1dcc416c2b705b1))) (q (q (w 0x191622a8644905f 0x20c607c803901f9 0xb62419c75d085d 0x56c21548358ab6) (w 0x30c0054837891e 0x105c2154839817a 0x202622e88089077 0x20f61b1858d0639)) (q (w 0x20fe061806101e9 0x133a420c0c10015 0x7ac26144cf8fee 0xe62421c4a30fef) (w 0x6cc3d94845816e 0x33406782aa908f 0x17a418e838d1093 0x212e2d285e8871b))))) (q (q (q (q (w 0xb642a881df0e79 0xb52426c6c10576 0x15ec1cd484f8416 0x214e172839c90a3) (w 0xb4a420c0c91081 0xe6242ac2830f9a 0x1b321e0c3bd0782 0x215e16f82d904e6)) (q (w 0x21662a881e90251 0x14f2394c7290499 0xe04206485b8aae 0x9540aa824490bb) (w 0x143c257854a90bf 0x218e259855090c3 0xae2432c5610819 0x215c12248678546))) (q (q (w 0x554128824490af 0x1474150853e90d3 0x1ac224bc4970a12 0x21b6154886b87c6) (w 0x2042437c2a90d61 0x7ec16848718a3a 0xeac02083ae90e7 0x21d618183ac8083)) (q (w 0x153a43bc48b0855 0x207a405c54b1016 0x13fc020481f8a12 0xa6c43444f589ea) (w 0x21be285886e90f3 0x1a4e284848b0d25 0x2fc11883910159 0x76c26b40ad81ae)))) (q (q (q (w 0x21d606e887490f7 0x1d4243ec417085d 0x14841e447518a12 0x220628e854490ff) (w 0x102237ec2830df9 0x70424f488387c2 0x1061c78040893f 0x272442c1fd098d)) (q (w 0x1d42443c37f00ea 0x21c2444c51d0552 0x155c3fc48718aae 0x222e25984d88ff3) (w 0xeba446c3d3072d 0x4c41d2488f871e 0x224e1b0840c9123 0x142428e848b10b5))) (q (q (w 0x22560e984aa90b7 0x5aa44bc3910d2d 0x17cc2da48998b62 0xddc37c45f386ea) (w 0x1d3237cc55d063e 0x69c37d8293057a 0x83e10d820f0e9b 0xeb41d78305101d)) (q (w 0x81435a421b8a26 0x1ad61c383a6875f 0xc72407c50f0881 0x111244dc331077a) (w 0x20aa222c4af0a1e 0x1584311445188a2 0x2cc05c82aa8c47 0x22761e987149057)))))))) (q (q (q (q (q (q (q (w 0x1b5e1ec838f0dad 0x70444fc26f034d 0x652450c5410a7a 0x8f200cc0210032) (w 0x144439c40218c16 0x182e06c80f6832b 0xfe239cc3b701f1 0x5c40d48a38616)) (q (w 0xe5411e82410456 0x229e0d98534914b 0x7a60f4835f0979 0x12f614288a70475) (w 0x153a453c5e50a35 0x56c2a348a98a1e 0x11dc13b85448a8f 0xffc26482d30796))) (q (q (w 0x8041b981311157 0x22b619e82ee86e7 0x22be2aa84ff0765 0x14ba458c3d30d29) (w 0xdbc1ff48b3890a 0x78c15b820c86df 0x1b52106c82f0ee6 0x70c24e477384ee)) (q (w 0x12d43b7482f8686 0x1cce1038732916b 0xb4a45bc1bb0939 0x9dc3c748b9825e) (w 0x9e01382ee8f1f 0x22ee248837b09b5 0x125a45ec2a30ea1 0x157430e44978ab6)))) (q (q (q (w 0x1dae225876a8c3b 0x22223f3c44b0fcd 0x112c21148898aae 0x12061ea84808847) (w 0x20323cbc4610f2d 0x157c106480d8a22 0x1e8e22c87a2841b 0x133a3f6c50f0fd9)) (q (w 0xf543e744cf8abe 0x1fbe19487ee8f9f 0x1fe23dbc3d50f6d 0x142c26747f98a22) (w 0xf341e8831c899f 0x104c0a08424917f 0x191623486449183 0x182437f878f0c0d))) (q (q (w 0x46a3c7c45d0c0f 0x8fa417c2b9105e 0x156437148c3828e 0x231e2ae885c918b) (w 0x22fa464c33b004d 0x232e37f839b1056 0x22a2466c3b90815 0x219a454c51d0ab6)) (q (w 0x138c1cc48678ab6 0x2346272823e919f 0xe8c06682fd0dc9 0x17fc1f648d38d16) (w 0xeca46bc5cb11ab 0x2ea46cc511071e 0x1ce246dc56b0b0a 0xd2418948dd84aa))))) (q (q (q (q (w 0x532379c2f30de6 0x2fc07c48df8356 0xc1c02248e181ae 0x238e25c8554860f) (w 0x1cde2878737088d 0x23961bd83e10819 0x1e22473c0b70c01 0x6be26084c7035e)) (q (w 0x227a045c2bf0115 0x45408b81e5037e 0xeb208ac1250246 0x150a01cc0390076) (w 0xde419141bf8452 0xca41fd41e586fa 0x19c313454387fa 0x205640a865c913f))) (q (q (w 0x13a43e983bf114d 0x229e45a87208fa7 0x11dc23c84310c69 0x46a279c50509e6) (w 0x3da0e0c1c30382 0x17aa45ac0dd0072 0x23a617b82f91056 0x236a314c1a30c51)) (q (w 0xfa42f448eb8142 0xb8c37248ed87d6 0x23c623c842691df 0x1102479c46b0885) (w 0x152a47ac4430086 0x2dc07648f78a22 0x23ee287854c91f3 0x3d2390c50f0e41)))) (q (q (q (w 0x9fc2e148fd81b6 0xb9446048ff84f2 0x145c1e7852c9183 0x240e06d83ac9203) (w 0x186a482c057030d 0x4e411d49078b86 0x242e25385b29213 0x902486c3d30e1d)) (q (w 0x2dc3bb490f8272 0x36c00d821a9223 0xfe01f83088037 0x1dda489c3d31011) (w 0x19ca48ac0b705ca 0x245e1728673879e 0x61a069c22b01a5 0x3b248cc13d03ea))) (q (q (w 0x109248dc0cd0162 0x1daa48ec14305d6 0x170a48fc16705fe 0x15c18a492183a6) (w 0x24960fe82cc9247 0x249e28b83bd0a59 0x24a634580e50d29 0x1e8a495c2bb0aa9)) (q (w 0xb323d1c41305ca 0x24be141892d83f2 0x17362e685f907ad 0xfba498c3d107fd) (w 0x1322499c4c106a6 0x11e426049358652 0x1f9e3f386b4926f 0x2372205c3e30815)))))) (q (q (q (q (q (w 0x1541894939818a 0x24f61e986fe9277 0x24fe0e781d50871 0x1bb24a0c3d30a61) (w 0x1bb60a082e511a2 0x1aa24a1c2e50ed9 0x21ca354c6ff05ca 0xc1422348738262)) (q (w 0x138c11c8424888f 0x182a4a2c6ff10a6 0x2e42b8460b876e 0x12406780ec928f) (w 0x252e01a81849293 0x25361a98349098d 0x23aa4a7c12b0749 0xe1c34583a30066))) (q (q (w 0x340a1818692a3 0x25561a683a692a7 0x142c43549578d16 0x25662ac877a90d7) (w 0x73c13181b10b81 0xb4c0c281870aee 0x39407380cf05a2 0xaac17f83a692b7)) (q (w 0xb435a495d9092 0x257e0b382ff030a 0x172413482650599 0xe5c44d842092c3) (w 0xd341e185e905d2 0xe1c4ad868b074e 0x258427480b1016a 0xe1c4ae85770ae2)))) (q (q (q (w 0x104c4af80b1016a 0x9ae13583c492c3 0x1f8e17487e3072d 0x1da43b5834f0955) (w 0x186c3dd842302f2 0x5e64ae87c90c2e 0x17a416780e512ad 0x9ec27483cf04d2)) (q (w 0x15c42e0851906d6 0x2c405a83870aee 0x234c17e87d484d3 0x12ae17f87e68847) (w 0xe1c2b884230bd1 0xf042fe83d68847 0xcb41d383a31092 0x1da61c383990736))) (q (q (w 0x1f26257850f0dc5 0xe6a3eac31b07ad 0x255e1c387e785ca 0x5e24b1c55d1199) (w 0x7f40fa81ed04d2 0x104c48f87e312c2 0x2c405a8233070e 0x1244a5417992ae)) (q (w 0x252e42482ab074e 0x6840e7828b0595 0x39c48c818502d6 0xef4345828b81ca) (w 0xc742e885af079e 0xbe417985710ade 0xb9437f87ef0ae6 0x8cc1c3894b0f2e))))) (q (q (q (q (w 0x14ba48cc0b1016a 0x60c26e841b04f6 0x16bc0b582690b7a 0x39c06785710ade) (w 0x7b40fa80b1016a 0x16f41e7836a92c3 0xf3c3f849658bd2 0xaac2fa83748fe3)) (q (w 0x1fbc2b982f905e6 0x2c405a879705ca 0x15ce48c81fb097e 0x256c2fac1fd0cc1) (w 0x246605880b50d16 0x17442d785f50515 0xa2e06785710ade 0xbe43f783bd0fbd))) (q (q (w 0x2d41c387970dfe 0xa2c1d385d1869a 0x246405880b5070e 0x8cc4ab81790ae6) (w 0x2d44b0895a8517 0xc722fac7cf0162 0xe1c4a58797922e 0x1f7e3e780b1016a)) (q (w 0x3bc16487f111ad 0x7b44b285710092 0xe9c1a687df03ea 0xe1c14587cf0bea) (w 0x15cc48c80b1016a 0x17a20bcc95702f2 0x150c1fd8347079a 0xa2e1c383fd0746)))) (q (q (q (w 0x23b445f87ef07fd 0x21242b8828b07d6 0x4bc3cf812f019e 0x255c05880b502f2) (w 0xa2e285886c82f3 0x18fa2a1c2ab0f2d 0x21bc32d417982f2 0xf2c1e683cf0cc6)) (q (w 0x10922b9c3870732 0x2bc1ca83bf044e 0x138413585c8844f 0x21ac1fd865a84d7) (w 0xe1c28582a9044e 0x145c13584e8844f 0x3941138663079e 0x1f8c2bb84230ae6))) (q (q (w 0x8cc1c38413123a 0x89e34580cf019a 0x1a7c2a2879b0cd5 0x142c34d850b0a3a) (w 0x195a135c3cb0552 0x5aa2b9c50b0d42 0x17d60c181870392 0x22fc1a3834f04d5)) (q (w 0x196c37f83870746 0x9343ca85010eaa 0x5e4071850b0552 0x4e41c38849015e) (w 0x2d42b785af0bea 0x89c4ab80e7019a 0xc8a135c68b019e 0x1e561ed86a187c2))))))) (q (q (q (q (q (q (w 0x88c37884c10cc1 0x23c32b829b0c4e 0x1ac1a3834f06a2 0x9ac33187cf0a86) (w 0x16bc2c085f5027a 0x394073856f0ad6 0x33c1138957016a 0xe1c34583a3019a)) (q (w 0x4da113c1790832 0xd3418e85a107ea 0x246c1d380eb00a6 0xe641e08423019a) (w 0x247448f822702f2 0x14e1c384130fc6 0x195c32d851d0ea9 0xd463f8866c84d7))) (q (q (w 0x107c0f586210f09 0xa6c299856105b6 0xd4415d86630cb6 0x1724132826104d6) (w 0xef41e1839709d2 0x2c4211857707d2 0x247c48e87e300a6 0x5e411983870826)) (q (w 0xd342e34053844e 0xf041eb87690bee 0xe1c1cc839b065a 0x3ac42488be84c3) (w 0xe1c1cc83f507d6 0xaac02480ec86a3 0xfa413544239092 0xd601a818284d7)))) (q (q (q (w 0x150e0678049074e 0xe9c2d780e70be9 0xe1c2a185d10ade 0x1e9a2e8c0b1016a) (w 0x14cc2748265045a 0xf0c1cb841f083a 0x5e432b4621877a 0xaec2ad854e8eab)) (q (w 0xaa412684fb0a02 0x23c3c247698a16 0x1584035810505b6 0x196c14d8581024a) (w 0x33c07280e70ad6 0xd541d382bb0196 0x2d446b834d0692 0x1da433186210f9e))) (q (q (w 0x174409e80af0272 0xe1c11989570162 0x14b428c82868f2f 0x107c2eb879b8a6a) (w 0xf4c1f58397063a 0x198c3e786210f2e 0x4e409e87550ed2 0x255c05780b10ba2)) (q (w 0x8cc1c3822700a6 0x2332029c63f02f2 0x22a20bcc56707c6 0x17dc1eb42278576) (w 0x5340cf85c88acf 0x16a41df85f509d2 0x15c179838d0b5e 0x21242b785770bd6))))) (q (q (q (q (w 0xcb41d180cf019a 0x197444486608b93 0x1722310c1fd0ba3 0x22ca3aac2f705ce) (w 0x16cc30687698a32 0x14ba3cbc3cf0b8e 0x1d541cd479f8a32 0xe1c1d182330732)) (q (w 0x6740b547558d16 0x17d446f814d030a 0x6c415982ca8f4f 0x237c0a6819f033a) (w 0x16a417b87a68597 0x39c2b785770b5e 0x14c1198755016a 0xe8c34580cf019a))) (q (q (w 0xbdc2e44755870e 0x158432d45c98746 0x1f7e15d829b05b6 0x21243d583490639) (w 0x188432b47e38742 0x171c3cb85668c43 0x15d4053826c8acf 0x14bc242860d0b2a)) (q (w 0x10dc33184e509ba 0x7d4163856706a6 0x188432b82c903fa 0x60c0e483f50742) (w 0x1f440078017030e 0xe6c1e0832d0fc6 0x1d541c3839900a6 0x1e7c2e88662814f)))) (q (q (q (w 0x7f40fa84850b72 0x16bc2f786570592 0x7243e880a70bea 0x3c00b81870306) (w 0x25241cc832d0fc6 0xe6c02987550782 0xfd43ef40a7870e 0x1f44053818703d6)) (q (w 0xf043f1800f002e 0xe641cd832d0eaa 0x15c07640a7870e 0x9ec3b440a7814e) (w 0x39c1ca831084db 0xb1e05387550742 0x61c0fd81fd06e9 0xc6c3d586570596))) (q (q (w 0x15c41d087e311da 0x15dc2d485f10bb2 0xb2e11980cf0ade 0xffc067856f11a9) (w 0xb2c18b8319064e 0x14c1c382c7072e 0x39405880b50eaa 0x1fca163c0a701ce)) (q (w 0x24c0a681b3098a 0x46c0f58069030e 0xd241a9829b0fbe 0x8cc1e583bd063a) (w 0x6cc0d8853280d3 0x1f7c0f58187029a 0x1f8c1e1826b0cc6 0xb0411988ed00d2)))))) (q (q (q (q (q (w 0xc6418b83ec80d3 0xe5c19383fe8127 0x1a418b8093117e 0x15c42ff85a9058e) (w 0xe1c2b785770556 0x2d4057875500a6 0x39c07280cf0162 0x237c2a14069814e)) (q (w 0x24e2d5894b0556 0x1e9a072c51b09d1 0x15bc2bb85af0b52 0x15c17b82f904d7) (w 0xe1c05a80b1074e 0x8cc02980a700d2 0x1a6351866280a7 0x29e0c188df0309))) (q (q (w 0x13240f887cd0f51 0x14e029863e858f 0xb2e1d3830d01d9 0xfd418cc00f01e1) (w 0xe1c1cd839906a2 0x48608281208637 0xb2e1c382cb0735 0xd461d3834d11ad)) (q (w 0x1fec26981cf0599 0x8a411a85c10cae 0x17f41eb83bf09d2 0x4ec2bb85ed0846) (w 0x15bc2d782f70bea 0xe8c06780cd061a 0xe6c1cc85c9065a 0xe3211ac3870d16)))) (q (q (q (w 0x255c1798235079e 0xe641cd832d0746 0x68c2e94235870e 0x231c32944238512) (w 0xb24120864d0c4a 0x61c32b812b03fa 0x8d400780170fa2 0xe1c1cc839b0796)) (q (w 0x146e05b8648846b 0xa2211ac053046a 0x1c6412081b50452 0xb0432488e70282) (w 0x33c06685770baa 0x74404845338d16 0x8a42e081ef030a 0x1ac09b83bf09d2))) (q (q (w 0x17b42fa813b07ae 0xc3407882f70616 0x15dc16085330b92 0x16bc2cd88490bfa) (w 0x3342b585810ade 0xcb434580cf0746 0x7461c383990736 0x7441e782f30719)) (q (w 0xe8c1cc839b065a 0xb520e8c51b070e 0x90413b82bb04ba 0x5c0c381eb0c92) (w 0x74405a804f0736 0x38c0298387046a 0xf043f182ca83a3 0xe1c1cc839b065a))))) (q (q (q (q (w 0xa7c3b8423583a2 0x14c32442cb8f8e 0x8d611a80b7071b 0xd4c2d784370be9) (w 0x61c0e485b30b72 0x8a40d685338306 0xe3438c824109ca 0xcb400b83a1030e)) (q (w 0xe641cd83c101da 0x8d400080b5009e 0x1c7a027c38703a2 0xbcc18e41d185d2) (w 0x72421142359092 0x60c0c38229035a 0x8d400b87190482 0xf4c18680f1025e))) (q (q (w 0xe641cd83cd07a2 0x1a2c1d18649016e 0x1e6c32a4235870e 0x192c20f82bb0f32) (w 0x143c1fa812f072e 0x150c32881ab01de 0x21244ae894b0092 0x171c18e85710b9e)) (q (w 0xfa41f5838711da 0x8d418d80b1016a 0xffa024c38703a2 0x97416c41d1825e) (w 0xe3615d82a30ab6 0x9dc09682230c49 0xb1c29a83ff0ca6 0x744325838d0caa)))) (q (q (q (w 0x22fc1cb8327065e 0x2c40248093063a 0xfac1c3831b016a 0x14c071823507d2) (w 0x2dc18d4049809e 0x14c02782350092 0x9fc0a282408093 0x14e024863e809f)) (q (w 0x17a42d185b10f4d 0x158446640938b8e 0x168c2db87a6825b 0x19220a2c4150bd6) (w 0x24a111c6630516 0x2a40a284e9077e 0xbcc18682f704d6 0x24e019832d070e))) (q (q (w 0x24a11ac57901a1 0xe1c1d1868b05ce 0xe360a681808127 0xf3c2d9827b0acd) (w 0x17bc13685b88847 0xbf42fa85af04db 0x7240fa81fd0846 0x3c00b81870306)) (q (w 0xbcc3724543865a 0x24c1cd456785ce 0x24e4ab83870732 0x1922034c0690c91) (w 0x16ca2c0c6630ae6 0x16f217ec2fd02ca 0x155c36345959132 0x7f433186610a3a))))))))) (q (q (q (q (q (q (q (q (w 0x172613384e88b37 0x61a2e9c00d0f61 0x1b722ecc00d0026 0x17be28e865b0ab2) (w 0x1302310c2bf0ec9 0x902363c347069e 0x90236ec13b04fe 0x9aa372c13b035a)) (q (w 0x121a135c01505ca 0x5043008241036a 0xc3417b85f48eab 0x1da603f80448ecb) (w 0x16f417e85b10be9 0x1a4c33042fd8306 0x13123cbc7070d27 0x13160f8818503a6))) (q (q (w 0x1e6e019813f1035 0x1fea3cfc0331035 0x1e7c0078187046a 0xcc3cd823f0452) (w 0x15943cb8662846b 0x122411485bd098a 0x17b41df83cf09d2 0x185c17b85670616)) (q (w 0xaac2b88577061a 0xe1c09f81410276 0x1d92262c32d0796 0xcc1cd856f0b5e) (w 0x1e6e34583870746 0xbf42e783cf0511 0x61c37281c90aea 0x8a43cd800f0306)))) (q (q (q (w 0x8d4262823f0482 0xcc1cc839b065a 0x8d634583870746 0x13243cb85590cf1) (w 0x10c423b848b0616 0xb841e5865d0a12 0xe1c1df84e90822 0xa040a081390cc6)) (q (w 0xbcc2e344c583da 0x173e19683d70bee 0x13a42de82f70bcd 0xa042e783bf098a) (w 0x4ec0a0838704f2 0xbdc2f285ec877f 0x14a427484c585e6 0x1a6a2e7c32d0b9e))) (q (q (w 0x198c32b865d0a12 0xf2c1c385cf079e 0x1794072469b84ee 0x1a6a072c2f3098a) (w 0x8fc11e8141077e 0xe641cd82350456 0x14c04983870746 0xefe1518656846b)) (q (w 0x17a234dc3310911 0x1d42372c3d5079e 0xf8c33c479b852e 0xbdc186826a8f53) (w 0xc5e18b87d484d7 0x206a3d5c08f0405 0x8d405080530172 0x1a2c1c383a30066))))) (q (q (q (q (w 0x7f419485f28f63 0x176418a85f503f6 0xe5c4a8800d0026 0xe1c17982f704d6) (w 0x1f1e050881a8be7 0x1a2c1c383a30066 0x28402985f28f9b 0xe1c1d18033046a)) (q (w 0x80a2f9c7b10d16 0x5fc20d808f0982 0xc742db816a811f 0xf541e782f305ee) (w 0xe5c0e483cb0b02 0x5400985d90306 0x8d402987cd001a 0x1a2c1c383a30066))) (q (q (w 0x14d20b5c5f30f62 0x228c1cb4203865e 0x3942e4823c846b 0xe1c26285670456) (w 0xf4445f882b0736 0x3961798387079a 0x1a2c1d18033046a 0xf4c11a441b870e)) (q (w 0x5ac1c383a30836 0x195442d8652846b 0x7f42cd841b8c9e 0x25440068013030e) (w 0x5ac1e983cb00a6 0xb7a262c2350126 0x195c14d862f04a6 0x61c0f585650836)))) (q (q (q (w 0x1d8c4a8800d0026 0xe540298951001a 0xf2c26282350126 0x254220dc16b07a6) (w 0x13161c38397002a 0x106c11a809300a6 0x106e45e8652846b 0x1a2c1c3879f0745)) (q (w 0xe1c3f380b90166 0x1eea2cdc053046a 0x16de0e480330fd6 0x7f432b88670cc5) (w 0x60c20984770b6e 0x4c4a9891d0f6a 0xf2c1e88951001a 0x24c11a816b00a6))) (q (q (w 0xe1c1d1868b0b36 0x172612982448b6f 0x16dc1cb82eb12a1 0x166c049823500a6) (w 0xf4c2624235870e 0x24c0b58053046a 0x155c33c40938b36 0x8d6349816b8ab2)) (q (w 0x166e32e87e90d25 0xe1c1cc83cb0cc6 0x9dc487871c8b6f 0x166a2f9c48b0d76) (w 0xbe42b346538796 0x12d43cd465585c6 0xc4c0f5836109ae 0x206c018802d030a)))))) (q (q (q (q (q (w 0xe86245851d0742 0x13a42d782370ec9 0x23a417c83c30ade 0xe1c1d083a70caa) (w 0x1a4c3d480b30172 0xe9a349c16b0cba 0x155c1d0871d8caa 0xfa432e8661070e)) (q (w 0xe1c32983970d26 0x16dc33180b30172 0xc5a1d0c0530126 0x1ecc30a83eb0bf6) (w 0xf0436e87dd090e 0x5041c383990c02 0xd60178034890f 0xe1c0b582e50c0d))) (q (q (w 0x247c3e4865e82d7 0x181c17488ed0ae2 0x5ac33083870aae 0x60a0b5c0b30172) (w 0x5ac33145b7805a 0x121e049848702d7 0xd41d380310b6d 0xe8624383a0806b)) (q (w 0x142424583bf0d5d 0x19842b286630cba 0x1d542b88610890f 0x8fc3ee82eb0456) (w 0x5ac0a083990736 0xe842438141006a 0xfb20b5c3870126 0x172c26485ff07e6)))) (q (q (q (w 0xf0436e832d0f12 0x7f44a683990736 0x121e19784c88743 0x15962e683311269) (w 0x10341b087870991 0x196c1f181fd0a12 0x16dc2ac865a8b6f 0xef42b245b78cba)) (q (w 0x16dc3314565929a 0x85c243831c8b6f 0x13241978788842f 0x4ec11c82d307ee) (w 0x253410b882b006a 0xfa41c383a103fa 0xb4c11c8034842f 0xe5c45f83f51056))) (q (q (w 0xe840fe894d042e 0x5ac04985b7070e 0xe862ad8656842f 0xd9c16d84770fed) (w 0xaec2a884a3077e 0x14241d0c3a10cae 0x85c0b586630cba 0x85e0bc863282d7)) (q (w 0xbac44d822b0555 0xe641cd8601047e 0x206c1d344878282 0x8ac2fdc34d0b6f) (w 0xe6c11f848705d6 0xf5a243c141070e 0xe5c3ee83bd11da 0x20ac2b885fd05ca))))) (q (q (q (q (w 0xd424380b90166 0x14c1c3816b0282 0x12bc47d416b8126 0xc744a684848bff) (w 0x15ac15581ed0c1a 0x90409f86dd0c1e 0x2002303c23d0456 0x17942d9804d0ff6)) (q (w 0x18340f685748c1f 0xb40188485030a 0xd241a983a7110a 0x14bc303860f069a) (w 0x1b7411e84e10452 0x159c2db46078502 0xc4a2dbc3870456 0x183e2f5843d02f6))) (q (q (w 0xc4c0bf817b03ad 0x183c2f085c3055e 0x235c1a4835506a6 0x9f429485cf09d2) (w 0x16dc11f823d0276 0xe641ea860707a6 0x5ee1c3839b0782 0x6140f881ef06e9)) (q (w 0x1342f881630626 0x5fe2e585b305f2 0xe9c0f7c02d0625 0x16de1a683758692) (w 0xd409d822902fe 0x173c1ba817e8be3 0x4ec2f8823d04fa 0xf541e9817b006a)))) (q (q (q (w 0xe1c1cd83c10732 0x72417e853282f7 0x61c2728229050a 0x3c11f82410306) (w 0xf540bd8001027e 0xe1c1cc839b0782 0x206c3b283a6827f 0x8dc01a856f0b5e)) (q (w 0x5ee05980b9070e 0xd42b885fb0dc9 0x5fe05980b9070e 0xe1c11b817b072e) (w 0xf0c274417b827e 0x206c1d3865511d2 0x60e1c380b30172 0x143c20b84af11e5))) (q (q (w 0x4fc0bd8182846f 0xe1c2db88d682f7 0xd411c87f10406 0x4fc1c3839502f6) (w 0x60e029809302d6 0x13430a870b0909 0x14d419785e505f2 0x8e40c183eb07d2)) (q (w 0xe540bd80350276 0x14c049816b027e 0x3441d3417b870e 0xc742c88183869a) (w 0x2e41c3882b000e 0x13418840078166 0xacc167420385f2 0x68c2cf85dd0266))))))) (q (q (q (q (q (q (w 0x179c30842398b82 0xbf6274852f090a 0x1a080c2af0201 0xe5c1de83d50406) (w 0x24c029813f02f6 0x1bfa003c38702d6 0x50401a848702fe 0x24c0298387000e)) (q (w 0xd24187400782d6 0xc343d3413f869a 0x18ca0b5c3a70ea6 0xec42fa417b919a) (w 0x80e1f5865a82ff 0x8d2157c32d11ad 0xd4c331865d110a 0xf041e582af0692))) (q (q (w 0xe1c1cc839b0126 0x29c01883a6846b 0x16a417c80a7809a 0xabe00085b70bca) (w 0xe641e582350b01 0x22aa11ac007070e 0x14741d082f983fa 0xfd4324850b0b36)) (q (w 0xe1c1cc83cb07e6 0x1c04982350cc6 0x16a42da816a846b 0x9ac1d3416b8142) (w 0x9ae00a83871036 0x14f423b88930991 0x1922188c51d0cb6 0x9aa1bac6630bde)))) (q (q (q (w 0xb8c15785e502d6 0xdd20b5c387002a 0xfac0b54375800e 0xbe42cd43a187d2) (w 0xf2c1f983f50a3a 0x142c1c383a1072e 0xa7441a42f98c92 0x18bc32b82530576)) (q (w 0xdd4331864905f2 0x1c0498053046a 0x143c25c88c4846b 0xdd6235842885f3) (w 0xe86129873b05b1 0xdd21d8c1fd0991 0x89c3284375882e 0x143c3df42278c96))) (q (q (w 0x1c024816a890f 0x5dc04983e907d6 0x160610686608a67 0x8d22e7c1b30299) (w 0x5dc1c38533111a 0x13a413285be8be3 0x173c2d185a7082a 0x5ac1e189270fe2)) (q (w 0x1400a82350092 0x24c00385b7006a 0x51220ac38702ee 0x28c1d384e9061a) (w 0x1241c3826b0142 0xf0c00a8177000e 0x124003809302d6 0x2552051c41502ee))))) (q (q (q (q (w 0x24c20a80a30f8e 0xe1c0bb8049002a 0x5ae129862e8147 0x171c2d3834d014d) (w 0x405d85850b12 0x1f1c1a84005800a 0x172c2bc8182814f 0x4c2fa85af0b6a)) (q (w 0x140538003001a 0x28c1cb83bd07aa 0x1240038387046a 0x29e2f881770126) (w 0x78a0c1c0d50015 0x94c1d082dd03be 0x28405d41df8ac2 0x5418e858d0ea6))) (q (q (w 0x257c2d388de84d7 0x2ec46d8589006a 0x5dc0248007070e 0x195c0b58580861b) (w 0xc9c19782c70c92 0xe1c1e9888d04d6 0xfac05380070092 0x8d40bb809307d2)) (q (w 0x77c2a840a782ee 0x196c31785610e76 0x124324865702d6 0x29c0578177000e) (w 0x5ae39680f4814f 0xe9c06580c504a6 0xf0446b834d0692 0xe6445883d50126)))) (q (q (q (w 0x29c32b8177070e 0x9ae2b0884c83bf 0x77c319856102f5 0x195c0bb8049073e) (w 0xe1c1cc83cb1162 0x41c191417b814e 0x32c312812506fa 0x1bcc15d83a700aa)) (q (w 0xe1c46b8345069a 0x5dc003864d0126 0x5ec3268561081a 0xe641e083cb07aa) (w 0x24c00383871162 0x8d432b80a702ee 0x143404640a782ee 0xe1c299888c811b))) (q (q (w 0xc34050875282f7 0xe1c1cb80150146 0xe1c47583508147 0xef40bd8049000e) (w 0x77e1ea81770126 0x9b6068826d0b1d 0x7f4211834d074e 0xc2ec81ed03ea)) (q (w 0xef41ea800503be 0x1c04983870146 0x5ec05381770092 0x16f42f384e8800b) (w 0xb42051c27b0a52 0x1540e7817b8266 0x16ac2d0814d0302 0x51405185eb03da)))))) (q (q (q (q (q (w 0x28e29484e90506 0xc4c02a817d02f5 0x68c2cf85dd0566 0x28c21e81650b82) (w 0xd4c1d3881b0152 0xabc46b834d0692 0x8e2051c28304f6 0x4ca0a2c1ed03f6)) (q (w 0x5342d4859f00aa 0x16520a6c181030a 0xb34169814d039e 0x51617e8519028a) (w 0x1540be813305a5 0x121430b85a10626 0x10dc21e84dd0a5e 0x24ec0994145828a))) (q (q (w 0xb4c15985df0b3e 0x67c0ce81f5059a 0x221440d80a9028a 0xd341a48353074e) (w 0x1c05182af11ae 0x22c404983c10092 0xe1c002839907aa 0x9b2051c177014e)) (q (w 0xe9c0f681f503fa 0x5c0078543030e 0xe6c15788b10006 0x141e0839907aa) (w 0x1240498007014e 0x8d4051838702ee 0xb41d3400582ee 0x1d0429a40a3830a)))) (q (q (q (w 0x24f2053c4790e26 0x1bfa054c005070e 0x5360028145870e 0x1eaa0b2c3bd11ad) (w 0x8b403581350342 0x1f042c185c50b3a 0x6142c285890b0e 0xc401680bb006a)) (q (w 0xd541d380a10f8e 0x120c0b2834d0692 0x176c080416588f2 0x16bc2d885970b72) (w 0x139420981c90bea 0x4c4a9891d0ba6 0x5940018001001a 0xe1c38885270906))) (q (q (w 0xf4c1ea8093077a 0x5dc0248007000a 0xd42001c14d072a 0xef41c381018142) (w 0x5341e983d50126 0xb40c2416582ee 0xe9c0d0808f0062 0xd4c0358287026a)) (q (w 0x16741a6834906aa 0x171c2c185c50baa 0x16142c4858b0b0e 0x4f40b280bb11b6) (w 0x14ac3da8421084e 0x24c1de83870006 0x1c00283d307aa 0x5341ca81770092))))) (q (q (q (q (w 0x247420985f48007 0x2ec000800d0026 0x23e14d82d880d7 0x141c380030fcd) (w 0xd340b180a28007 0x162c2e385750ff6 0x28e05d88db0b0a 0x40209ac2e50009)) (q (w 0x16c40354101877a 0x5fc2c8406b8b0e 0xd446d80d1001a 0x4cc2dd82ce806b) (w 0x61438881fb0f82 0xc401681a104f6 0x4c09e88db0146 0xd4c1d38641006a))) (q (q (w 0x1ac2ce86e5069a 0xe1c09a839b0202 0x143e78049000e 0xc0a683bd0152) (w 0x1272001c1770126 0x1a7c2a283430382 0x142c28e82a90236 0x192431780c50063)) (q (w 0x124331814d0796 0xc0028419000e 0x14c316400382ee 0x257418e40058006) (w 0xe641cb80b105d2 0x23a003c387102e 0x195c12885610576 0xa341d740358cb6)))) (q (q (q (w 0xaec2b082dd05b2 0x15842af86788093 0x18bc28d839880a7 0xd243ce406b870e) (w 0x23e23c892711ae 0xb7416f8299056d 0x8440f1882c8127 0x19fa049c093040a)) (q (w 0xc4a051c0af10f2 0x2a605880e90caa 0x9dc12584f30a69 0x18d443481550a1a) (w 0x94437a83f70152 0xb8405783e9000a 0x20ca054c387111a 0x3460aa84710a1a))) (q (q (w 0x2a4051855f0125 0x1a02049c00504a2 0x14057809310f2 0x24e0a283870732) (w 0x94402488790ce9 0x24c0a28005015e 0x24e03583870732 0xb6416f8211056d)) (q (w 0x2a6001863e8147 0x1552080c0650015 0x9d406c84fb0866 0x1bec0828125024e) (w 0x81410e8211075e 0x4ce15d825705aa 0x3f441880d50201 0xfc405783b701f2)))))))) (q (q (q (q (q (q (q (w 0x24c0548257073e 0xe9c065816a81f3 0x40646b834d0692 0x14c429a83c3065e) (w 0x4cc13b8257072e 0x9ac33d4133870e 0x2bc07c82570266 0x10b2049c0930152)) (q (w 0x3e62388151091e 0x4ce3ae82770c09 0x912049c0930d29 0x195a099c50d0266) (w 0x55409940938126 0xaec1df82d88267 0x1c11341358ab6 0x14317813504a2))) (q (q (w 0x4d605b862e800f 0xfac1f48399000e 0x2132003c093070e 0x5e4326413d8ab6) (w 0x4f6128813c829b 0x536002839f029a 0xe7c0a680b7042d 0x24c1c380070732)) (q (w 0xb6c23b8842800f 0xa8c15d853f0aa2 0x4f432785090836 0x1474002862f016e) (w 0x1c1c383990ab6 0xa441d740078126 0x95c2ad86c10146 0xadc1d782dc827b)))) (q (q (q (w 0x1c09e80a8829b 0x1de2003c6570126 0x21c43bc40939022 0x13ec0a78341093a) (w 0x92412286af0a82 0x58e285851d10be 0x142446284cd105d 0x14742a082b909d6)) (q (w 0x13ac3594165881a 0x5e609a864882d7 0x5ee1b588550b81 0x11dc27089090859) (w 0x344383417d8a62 0x34617080af0c7e 0xa20bfc4830a69 0x67e0a9819d80da))) (q (q (w 0x12f42d2841f0295 0xcbc27088ed0476 0x18f414085350a62 0x72c16741a18c8e) (w 0xa040d1c17b05a6 0xfdc2f286490cc6 0xe5c1f483eb064e 0xedc07e41c1870e)) (q (w 0xe7c057862700ce 0x14d20efc13107e2 0x192433181e38502 0x8ec20f8484842f) (w 0xa0429884e1097a 0x18543658663042e 0x1b241f483eb0bca 0xc0038387072e))))) (q (q (q (q (w 0xaac01783a6843b 0x4bc058884901de 0xc7431780ef870e 0xe5c00a83e907d6) (w 0x4cc31a4227870e 0xba419381d10c76 0xe5c057822705c2 0x2a40038695070e)) (q (w 0x34437a8660845b 0x1a541c383970006 0x19c0cf800a81a3 0x237431380d501b2) (w 0xfc41cf80d10262 0xe5c1708695015e 0x8b40548007070e 0x198c099865c81a3))) (q (q (w 0x67e270823a8267 0x11e423f85310296 0x198c10b86610502 0x77c0d0422d8c92) (w 0x6861c38397002a 0x85a0efc0cb0e39 0x6841ff4235865e 0x1a54068806b0382)) (q (w 0x18ba068c003000e 0x89c19381a183a2 0xe1c1cb80030d92 0x8b20e0c0070d2a) (w 0x23b410e85a5097e 0xe1c1cb80150006 0x1c0e0806b0d2a 0x3441c3839705c6)))) (q (q (q (w 0x3bc193831c81a3 0xe1c1cb801503a2 0x106438341c18d2a 0xc31f813303a3) (w 0xe5c1708695015e 0x39c189421d870e 0x235c1a68349074e 0x1a5431780d1070e)) (q (w 0x554286872881cf 0x11dc13b81450cba 0x2bc07389270fe2 0xe1c1cb82e10d2a) (w 0x8cc00186cb000a 0xe1c1cb82e3043a 0x876236887c81cf 0x197a073c0e70cc5))) (q (q (w 0xd4c216843708da 0x107c46b865d069a 0x138426e823b0272 0xa0423b85310fe2) (w 0xc31f8649042e 0x39c1cb82e101a2 0xe5c11a8387000e 0x3461c3800701ce)) (q (w 0x39e13c827f0b81 0x1932068c0d10cc5 0x14c210bc633016e 0x89e20f819f833e) (w 0x7061f583e90381 0x1c0e085ef01a1 0x1a6446e41c18c5e 0x2ec154809f0d12)))))) (q (q (q (q (q (w 0x95405780e30466 0xe5c00a83f1073e 0x161c05483870d2a 0x70406882e911da) (w 0x217a04fc387072e 0x27c054865d0552 0x7040688695015e 0x8b62098424813f)) (q (w 0xa5427d82bf0ef5 0x554285885f0496 0x15440f48128846b 0x1de40d3850f057a) (w 0x9ae15f88588473 0x9b6001828b0c85 0x8d43ae85390861 0x954285815510be))) (q (q (w 0x143c3a9867c846b 0xafc135854f0196 0x19d42ac8163052a 0x9b412a851d046a) (w 0xe5c17080af070e 0xe1c04f81450732 0x233204fc1c101a2 0x58e2ac8145873e)) (q (w 0x1272035c09f00d5 0x46c2a2807300ea 0x143c15f88e28383 0x69c03b800a846b) (w 0x46c08b81050206 0x40c305800a80ef 0x9b608d811700da 0xe7c1db81df01ed)))) (q (q (q (w 0xaf40d341df870e 0xa2e2a88287857e 0xdcc313806703bd 0xe1c1cc8397015e) (w 0x18fc1f483f10a3a 0x77e32e85090006 0x3e421484f70125 0x19842ab848b08e2)) (q (w 0x74432e850903be 0xc31f86490166 0xe1c1cb82e10732 0x34404f806b0a3a) (w 0x1c5c191406b800e 0x13041bc84a30d22 0x80423b84950c4e 0x1e5c28483110a7a))) (q (q (w 0xf8c20683610e0e 0x1c1cb865b0ab2 0x1ac068851d070e 0x1ae1358238800f) (w 0x3ba049c29702c9 0x195c317809f816a 0xf4c1e586630d46 0x34600383eb117e)) (q (w 0xc6018885f0c7d 0x34433180af0552 0x1c1e983cb0006 0x3be18d862e81a3) (w 0x49c0ee803d0031 0x44403682bf0116 0x54c34480290526 0x35406c800b00ca))))) (q (q (q (q (w 0x191c12a80c511ba 0xaa406280308033 0xe6c17080ef0032 0xc1c3839f01a2) (w 0x1c1e983f10796 0xc601a80048033 0xf541de813f11ad 0xc8a01ac007072a)) (q (w 0x1d5a01ec00b00f2 0xc8c03d81a7057e 0x4140818107007a 0x253201ec1170236) (w 0x21433086270402 0xafc13581290aba 0x63c03f830680f3 0x10c43ad846d0326))) (q (q (w 0x14340aa842d0c4e 0x253432e84770402 0x258c330808f0982 0xf406080c90016) (w 0xd1432d80790526 0xe6c17083530692 0xc435a80cb006a 0xe1c1cf88d7069a)) (q (w 0xf5400283bd0796 0x642f78663000e 0x3141ea81008063 0xef41c385ef0cc6) (w 0xc400186cb000e 0x55410e40198032 0xa7c0a640318a1a 0xd62b080a3051e)))) (q (q (q (w 0x24a01ec2070129 0x6432440798ab2 0x1c1e9865a8033 0x8cc0bc80ee80f7) (w 0x80c2e6408b8032 0xe1c1cd832d077a 0x8cc003808b042e 0x197a045c07b0032)) (q (w 0x1984255855710c2 0x1da047c51d0b36 0x18843134077852e 0xe9c28480cb06e6) (w 0x197c25582ff0cba 0x195c0478077046a 0x198c31f851d027a 0x1de0158003070e))) (q (q (w 0x131c13181d50565 0x23e10083a505a6 0xf2c05780771055 0x22c1f588bf00f6) (w 0x1f4a049c0070032 0x8f420980a384f2 0x15c4430822b0cbe 0x166c33082eb0aae)) (q (w 0x346331851d0736 0x15c411580a30479 0x28e1cd82eb0826 0xb3c11e82290565) (w 0x6bc253826d04ee 0xf2c1c3839f0146 0x19c00383bd0bd2 0x69a051c0030c7e))))))) (q (q (q (q (q (w 0x45c03980ef820a 0x8d4080c2970236 0x189c28e80a30cbe 0xf2c04980d1011e) (w 0x18fc09e8657070e 0x178403d86630006 0xf442f483f307ea 0x6404583eb117e)) (q (w 0x252051c007077a 0x42c15f81a70426 0x1fc0918129020a 0x2f4061800b01b2) (w 0x23c31380670146 0xfcc1e5838701a2 0x195c04985e107ea 0x198c001863f027a))) (q (q (w 0x22fc1e885e900f6 0x1c1de808b07d6 0x20e403b408f8032 0x1ec1e5808f0056) (w 0xae32d80070116 0xcb4301882b0735 0x1de1de88d707da 0xf2c1cf812d0cad)) (q (w 0x52a03dc02b000e 0x15ac20f81b30b46 0x90427080170a5e 0x33c0668911047a) (w 0x18bc045c003016e 0xd3403d82810d6a 0xfc400c83bd11ae 0x1ee00383d50056)))) (q (q (q (w 0x8a404881ad0511 0x9042eb85a1026e 0x442fe80f1047e 0xd5418b800f002e) (w 0x403b839b0692 0x1c1c380b704c2 0x4601583f10032 0x16b42ba816903ad)) (q (w 0x10dc16482c504fe 0xd541a985f70452 0x8fc4688241069a 0x42e683d701e2) (w 0x984196800f002e 0x18bc05b839b0022 0xef4001838700f6 0xac1f88019000e))) (q (q (w 0x154428781e88003 0xaec2ac86c30f32 0x3e4b186630cae 0x4631f80350cad) (w 0x401ac0030d5a 0xe5409f40778056 0xe6c0f788a480f7 0xd341a483a700f6)) (q (w 0xfc41de838711ae 0xf54015800101c6 0x1dc00c8281000e 0x184c34d84c08003) (w 0x15942fc835303f2 0x1e5c17283d70b9a 0x198c1de83cb065a 0x1e417c865e8033))))) (q (q (q (q (w 0xe6c18780af05ee 0x156420683610032 0xf2c1c380010cc6 0x1c015807707e2) (w 0x14040aa81c08003 0x142c1548249048a 0x661288656800f 0x5401989291035)) (q (w 0x2841cb83a307f6 0xae1c3868b0d2a 0xf4c1e585730cc5 0x192203bc02b0c92) (w 0xc641cd40198032 0x1e61c3809f1092 0x1e41fe8347117d 0x1a2c1d1862f025e))) (q (q (w 0x41c3802b00ee 0xe1c422862e80ef 0xe8c067856680f3 0x1a2c1cd80cd070e) (w 0xf341c3862f016e 0x403b807907a2 0x1e605c87c680ef 0xe6203dc2e501c9)) (q (w 0x23e0718387098a 0x232a048c3dd0645 0xe1c07282f300f6 0xe7c49c407b87a6) (w 0x18fc065864907e2 0x27e32a839a8127 0x1160b680890089 0x1dc00080930d15)))) (w 0xcc015807b0006 0x41c3868b0746 0x57 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980100183),(1,6980034601),(2,92369178132567),(3,626470203544975451130223034513),(7,68010194884569216488276032),(8,123707406680104),(12,101716167491636),(13,1040450275608297625),(16,18135842856281024290144260),(19,13691822245),(21,6980116567),(24,1040457421158785193),(26,1013394035777921088),(28,118761685328007),(30,6457121613859492298888),(31,126457663250575),(32,1108005919353659527),(34,7305698876042572267655),(36,1013416031379955881),(39,454899300049461268),(41,141300197097568),(52,120959232081972),(53,140753595891862),(60,238703975933845510),(69,37782769177570649783345175),(70,1031430429688086681),(71,689102426208919604),(72,139103053660364),(79,3320805791520042156050),(83,455616643811156761033868877916),(84,11275141207),(86,968373436022988947),(105,3173078699497383575556),(115,1819489987679658030),(119,11678351515),(124,1085493417432424617),(128,1139531663681945745),(138,120956615049364),(144,104466155225230),(153,623981023954209838955053744220),(154,10200981525),(159,57180980633668),(162,1153045214430167127),(177,1139534415548055639),(181,1112492474403037332),(188,12080840725),(189,14905532212092636348448),(190,574473396463276071850569334837),(191,563005484933021741),(193,84122774061188),(202,120411020517574),(206,7231862348606625349765),(207,563000534983155748),(208,684600475848933441),(209,14905532212092636463136),(222,1080994217999442085),(223,32989308690457),(241,563009333223759925),(242,123709689569425),(244,131957436235919),(261,106115355779217),(262,132504104665269),(263,132503299301521),(269,1040450275608019076),(273,15100510260),(274,8855513613009849483408),(275,37782953708079374922121269),(278,468430992873914404),(282,16779108527),(283,132506655170726),(290,846777897163456660),(295,101167217877125),(308,20771175325705007202336297290307903494),(309,17181302934),(323,1564844),(325,17181819052),(329,12685058222),(330,139100905971886),(331,16980091054),(338,68725651431484),(344,8412530502476195242009),(347,12953575596),(348,1153060608667254972),(357,1153056760711880894),(380,139103724904623),(398,224306412503116),(411,9445818464106941358256),(421,468430992672694351),(429,131407076188294),(435,1139544861982597308),(437,68725651284027),(439,53332488224785),(441,626473226744648405331644784657),(442,9003096605238333579460),(454,5922721126019523290836145675747332),(464,77379554359467530802897044),(468,16107995241),(470,118761685827734),(471,106115355779241),(472,4169450606598088564777),(480,6376087572),(503,427891448395448396),(517,140754468741336),(534,1062977070777794724),(541,468430992672219143),(546,1085495069048881318),(547,74357719596934553157288071),(551,508967237945262128),(552,62129319985231),(576,8389435469),(579,16980517095),(587,139103590424749),(588,73753035317191154129543332),(591,1135039063399170237),(606,563000534513369133),(615,9335160519309470924981),(617,468400752277372953),(627,50581091942420),(634,138003206561927),(655,16980336855),(675,9335097462319832539309),(680,17181819070),(681,68727060832288),(691,27204041017110590866472966),(693,213856219611140),(694,12751913107),(695,216055242866692),(696,218254266122244),(698,213858904293420),(699,222652312633348),(701,486445941139333188),(702,4612194982366664204356),(713,833250047998459944),(725,3350821),(729,3320765255823988736044),(734,217707194990636),(737,224854020571180),(739,213861052039244),(740,7121289988698641997972),(744,139100368535652),(748,468400752277233669),(753,62126970707985),(754,222657145061452),(756,217709342736460),(758,222108194734179),(759,16980025440),(761,633901773564567414845756317716),(767,1153058959735447742),(768,3984965149811403989012),(772,3837377668281373466665),(780,1867881),(782,1085491220020134095),(783,62129655119889),(785,123709488111800),(788,34638508965932),(800,495453140528439366),(802,15436415081),(810,405371799984447506),(825,8389353540),(835,16108011625),(836,846777897163497605),(837,6308945942),(838,68726725247044),(839,118761685926086),(840,17181819091),(842,6174728212),(843,118761685926038),(846,508967238012510256),(848,123709890969806),(849,139102986444981),(850,123709823844545),(851,140754267586753),(852,57181383393316),(853,106115288473640),(855,1153060609204256956),(856,1139544861244620988),(859,76473782561661419192287373),(860,16980304065),(861,9445872508951536042172),(862,1098981675520925843),(863,77380144655278989490192553),(864,140750441873584),(866,508960090381361177),(867,508966138500735047),(869,101715093651496),(870,105015844151461),(871,9445872508950931939516),(872,1080989265095893016),(873,72846340790327503502999688),(874,1153060607593250925),(875,1139534415481462938),(876,9445872500154570506445),(877,4563820564),(879,508942496047562769),(880,45633759518740),(881,140754468913390),(883,860283745827127432),(884,14429888659),(885,6644334612),(886,55528894308372),(887,125357211033664),(888,131956697178221),(891,9445818464106941382829),(892,9298244508218461790415),(893,16845750444),(894,563017031214440493),(895,6778749010),(896,130300517498972),(897,12752216214),(898,563000535318700052),(899,1867845),(900,9999974468),(901,508960088904769544),(902,68726725246996),(903,563000535318700057),(904,4612172464368527114300),(906,68725651308604),(908,29140413874201),(909,990895282047819909),(911,53331817504836),(912,1139541563112169662),(913,936845491127328910),(914,563000534983155732),(915,8892267487367984693388),(917,7674534665130284777605),(919,563017031214342189),(920,508963937195270152),(921,936844941103079560),(922,990895283725566097),(923,8523413684433733386406),(924,8265105216507475050644),(925,8301904132913090699412),(926,12953559214),(927,1026926273660190740),(929,1153054010859258063),(930,563017031214735420),(931,846777897163456665),(932,508963937061052424),(933,373841655125557252),(934,12148129964),(935,846777897162416149),(936,9445872513900143747260),(940,609139043659283615057878253734),(941,1022420481855627428),(942,1022418282630906004),(943,9445859000898815402159),(944,468418346275381265),(945,508963939007627272),(947,8449437547608159715461),(948,7305658333200229924999),(949,56631627399206),(950,56826302738915410263638084),(951,139101174472878),(952,1153056760711856300),(953,1153060607592603709),(954,9261364533069014925476),(955,37387422310420),(956,140753998561452),(957,140754468913342),(958,75566940379744647105871920),(959,4575067281746565644332),(960,140750441906352),(961,508942496047636512),(962,106115355779088),(965,6510305348),(966,140754468659390),(967,77380586962746211119308841),(968,68725987065888),(969,77380587633871627382005948),(970,15101305038),(976,792728651904909447),(977,68727060881509),(978,68725986951200),(982,137454927143102),(983,135256105033900),(987,8389271629),(988,59380608049244),(990,139104731668718),(993,37782769240639187515318308),(994,139104395911358),(997,118211594469526),(999,68726456885325),(1000,22542136057861),(1003,9445818460808339390640),(1004,486445941273698372),(1005,37480832969669508069965868),(1008,200664764760108),(1010,140753663484094),(1011,6778667028),(1014,9298285040065083605182),(1016,8389353532),(1018,1153060609338515663),(1020,139104395911349),(1022,139104395632813),(1023,1108003719121911955),(1025,1153056760711733420),(1026,9261364504478491115668),(1027,16912228445),(1028,828761845627920476),(1029,9445859000902171279566),(1030,9445872508401847296206),(1031,1071984270166999238),(1032,1153058960071073967),(1033,468427692862636064),(1034,15436906601),(1035,55531511422981),(1036,563017030878896181),(1038,53332622442513),(1039,9445872513900143747292),(1040,4612194982366663966780),(1041,57181383213064),(1042,1044961020786016365),(1043,62128917299232),(1044,689131017068421254),(1045,224853684822022),(1046,1153027620096901292),(1047,77380587588826833874288788),(1051,73753367372096930460377261),(1053,9003074085041173471396),(1054,1247550429136035916),(1055,828746454143213701),(1056,12147925126),(1059,37480832969667857997201445),(1060,1842020078028251140),(1061,161084493905996),(1063,7121298999747664085137),(1064,486445941139210260),(1065,6778748948),(1066,563000535318634528),(1067,77378373745326616231501972),(1069,139104396026076),(1070,1153054010859290769),(1071,8449455562006065258644),(1072,140754267545831),(1073,140753663287486),(1074,123709823779009),(1076,8449478083853298245780),(1081,436884902143926289),(1082,972895730904801415),(1083,76473561187228334476247204),(1085,77380144857966262831538351),(1087,120960977617050),(1088,1139544861982818492),(1089,123709555343565),(1091,1085480221950484616),(1093,9445818460806795878576),(1095,1108005919353659542),(1096,508960088569397265),(1098,1648379043718479911),(1099,118761685434515),(1102,68725986852924),(1103,92919001325584),(1104,77380587633871626241040558),(1106,28110071226967416541208582),(1107,9335160519309470974141),(1110,15906414724),(1111,9076870059187202670742),(1112,68725987008532),(1114,972895727280881799),(1115,1080994217999302833),(1116,436884902009765913),(1117,77380587593332632860598448),(1119,224306882388046),(1120,468430992873791529),(1121,454892702778163205),(1122,139104731644129),(1123,132506252443793),(1124,14832672933),(1127,6644531220),(1129,2089320949107548749293182374690820),(1132,120410953269398),(1133,1918569481602930360324),(1136,7969961814929628668051),(1138,140753663434957),(1141,1918569482702643314692),(1143,3320765251973013356548),(1144,4612194982366663966756),(1146,9076870068535266394247),(1147,140754267521239),(1148,29138736037896),(1150,968375085223280776),(1151,1842007985816510510),(1152,8389492827),(1153,118761685827737),(1154,468400752277356569),(1155,201764276387884),(1157,279808000370424894123485380652),(1158,563003284097769497),(1160,37387422310425),(1161,828761845627920481),(1162,55529364168729),(1163,8389435483),(1168,1842033274382549031),(1169,468418346275381273),(1170,508942496182009897),(1172,423388948346445849),(1173,137455464202433),(1174,508942496182009901),(1175,563012080190865453),(1176,53331683287072),(1177,279807093712976195894901342284),(1179,4612194985665400447056),(1180,8265105214859281375382),(1183,468430992672546863),(1184,68727664812092),(1185,6936804533559010041948),(1186,3837377681476049936437),(1187,1787958190533656582),(1190,508963938873499696),(1191,508942496181723153),(1196,139104731537598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2075409,get4 s2075409 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2075409 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac00180110cb5 0x1922008c0050032 0x2a432d86570092 0x45200cc0030b26) (w 0x6400840498206 0x17bc33140118056 0x4cc05386608033 0x2bc002855d0a4a)) (q (w 0xe1c1cb82e10d2a 0x53c3bc40778cb6 0x71c13b816b048a 0x18bc494817b0346) (w 0xcc2bb80af000a 0xe1c1cb80150746 0x1dc34586950142 0x64000802b0022))) (q (q (w 0x7cc13440058056 0x130426385ed08fe 0xc741a3834f126e 0x2d4424857711a6) (w 0x3341c383a30066 0x33432a40158d16 0x33400a809e80ef 0xe8c345862f0cc2)) (q (w 0x1dc317407b870e 0x2262ae814480ef 0xf2c1ea83cf00f6 0x4002865b0032) (w 0x1632480110056 0x3fc32a85170789 0xdac05a85710b32 0xe8c0198399072e)))) (q (q (q (w 0x1a2c31780cd070e 0x542b3839a80f7 0xf541e780890cc2 0xe8c019807b0796) (w 0x1a2c31780cd070e 0x1412d865b0032 0x44160802b0002 0xe7c49c8642800b)) (q (w 0x11140c684d88023 0xd8407a846f095e 0xbc417b83150cbe 0xdc444f40158aba) (w 0x5418a866101ea 0xe54475800d0c7e 0x1b2c01980e3015e 0x110200ac0cb0006))) (q (q (w 0xa4c28784b908da 0x55442f865f0eba 0x18fc178870705ee 0x541cd80c50006) (w 0x4400183870d96 0xe1c1d180cb0006 0x14324808f0d16 0x22a001c0010056)) (q (w 0xac32d40058502 0x5607180788023 0x8f41cd822b0ca9 0x5400cc7f1070e) (w 0x1da00ac0330502 0x1a2c1cd8399079e 0xc09a83870002 0x32c1cf800e8057))))) (q (q (q (q (w 0xe1c1cc83cb0056 0x4409a80010d16 0x41c383a30006 0x1403c8018801f) (w 0x1e2002c0330502 0xe1c1d18033016e 0x6600180010d16 0x198a015c5090d61)) (q (w 0xf2c1d1800502c6 0x6434583870732 0x40018011001e 0x3e0088035000b) (w 0xaa01ac371098d 0xf2c452865d04ee 0xcc07182e50cc6 0x541c3839b0732))) (q (q (w 0x14000868b0746 0x3c1c380190022 0x129c26340018006 0x1f428086b68007) (w 0x46c1248007029e 0x16344850b048a 0x1e02f80d901e9 0x23ba007c0d50091)) (q (w 0xddc206401185ce 0x662588442802b 0x1c52015c13106dd 0x1743d0403385c2) (w 0x1de2b1881e8093 0x10aa03cc2a90e8d 0xa4c122407b915a 0x94456407d818a)))) (q (q (q (w 0x122012c42f0856 0x12ec2aa40498426 0x22e0f382968113 0x2312047c8030ef1) (w 0x92049c4b70a1e 0xc8a04fc8690eb6 0x2092050c3d907be 0x7a42aa40a385c2)) (q (w 0x5c3bb40a78252 0xf541e785b28153 0x33e20e839a819b 0x1c0a068c7e10909) (w 0x4ac36f40d5857a 0x2461f2809081cb 0x3fe2a78497056d 0x44612087730c01))) (q (q (w 0x45624b82b70ef5 0x45e321845f0ce9 0x452096c50910ed 0x12e439041338a1e) (w 0x4f622a8000826f 0x1dbc15082b7026d 0x1a1c09983a8826f 0x9440aa809e8267)) (q (w 0x51622e8000813f 0x14743578811052d 0x20ea0a6c48b0a12 0x126c15c416388d6) (w 0x1c2a0b2c297034e 0x12944854169809a 0x5ee09d823a82db 0x6120c6c0c30e35)))))) (q (q (q (q (q (w 0x15643fa404d809a 0x64e2b086a6831f 0x23020d1c5631175 0x15841d041ad88c2) (w 0x27e286809e835f 0x120e0c2bb0595 0xaa435e40058552 0xed400d41c78a16)) (q (w 0x3e05e800e8037 0x1e3a05ec55f0381 0x28442d41c185ca 0x22dc16f41d1831e) (w 0x1e4c35741d78a7e 0x77e48384ac83bb 0x222092c1070249 0x18407b4089857e))) (q (q (w 0x80e19982ee83df 0x121c0a284550cf9 0xf2c42d41458002 0x81e0a28387072e) (w 0x10a427b85570299 0x4224820705c2 0x5160a2848b0a12 0x19820a6c3a90001)) (q (w 0x40a2820788c6 0x4460a08110828b 0x13c12081470041 0x13e1bc84088043) (w 0x41c08e81e5012d 0x5060438128823b 0x4720a3c1db034d 0x39c010411d80da)))) (q (q (q (w 0x39e114823c8043 0x9fc12081ab05a5 0x85e23385d88357 0x1a04bc07f012d) (w 0x14240b1400784ae 0x4460578110843b 0x8ae15082b7114d 0x3d211cc05b0015)) (q (w 0x105c239423f80b6 0x11dc09c8431085a 0x1d84264818705c2 0x18da12ac1ff00aa) (w 0x28c491425b88aa 0x139449f40a38762 0x116c172857c84c3 0x9a61e383e684c7))) (q (q (w 0x2062136c6e10731 0x119c34e428988ee 0xa3e1978484851b 0x110c220804302e5) (w 0x5ce2ac880c8087 0x8f4016805101a5 0x64a016c0eb01e2 0xb943ec40d38a22)) (q (w 0xbc4251875881d7 0x64e28888c481e3 0x103a148c3570645 0xc044074297876a) (w 0x14444ac4299896e 0x5ee142817a853f 0xa8627d85070755 0x952155c1450cb1))))) (q (q (q (q (w 0x185c244425586e2 0xa2421642af8b86 0x90411e813909c2 0xa0416642898502) (w 0x876245821c8567 0xc3a163c37d1105 0x1d42165c34b05ea 0x22ba16cc51d0aae)) (q (w 0x4a4288835d06be 0xb76059894685b7 0xa5a173c3570611 0x2dc37642978ac2) (w 0xb8c23e868c85d3 0x1384294823c85e7 0x11e4172871085eb 0xbf636a842085ef))) (q (q (w 0xbca17fc3b51205 0x2d42bb42f387aa 0x15c47c40b18162 0xc361e983f8860f) (w 0x1bfa188c0730225 0x52a18bc52d09be 0x8a411d823d0172 0x7f4159422984f2)) (q (w 0xc6627087448477 0xbf218dc4691209 0x24441cd827709c6 0xc9e2ae87d685fb) (w 0xcb61e987b707fd 0x2a1a5c0c301ed 0x2a1a6c0dd01ae 0xd4610d80e101be)))) (q (q (q (w 0xddc1aac37b0645 0x119c0fb84c886bf 0xdbe234800083ef 0x1060ca80410611) (w 0x656028804b0ae1 0x1a3a184c32107cd 0xd5e1ac83570d22 0x3fa08ac5110229)) (q (w 0x45207fc55b0a22 0x21c19141158ab6 0x12cc28887bc86f3 0xe86171871e870f) (w 0xe5a04bc05b012d 0x1eba05ac0b50e96 0x6c421343a38a22 0x1140778122874b))) (q (q (w 0x116070807f0092 0x1f92077c5211015 0x79c37143a78abe 0x79e28e854f1142) (w 0xbba1dbc2570e71 0x2142011c023067e 0x51a19fc2e508f2 0x5ea0a3c26f0372)) (q (w 0x4820bdc6fd09c2 0xa2090c20b056a 0x143441b40f381e6 0x56c153824c8373) (w 0xcac2d9420b8a1a 0xb4c16785350396 0xb520e5c85506d6 0x232410e42a784a6))))))) (q (q (q (q (q (q (w 0x8fa10ec48b06ea 0x2254320423f81b2 0x76c37d42b58ed6 0x1f9a0edc32710c2) (w 0x16a42b580b10716 0x12e02580510b46 0xf8c284855903cd 0x2c605a839c80a3)) (q (w 0x208a05ac3e502c9 0x116417b416588ba 0x28e23380a285a7 0x95217ec0b705f9) (w 0x1154342425582ee 0xefe22a865e8657 0xb841ca817d03c5 0x764021417d8502))) (q (q (w 0x2182021c4d50886 0x110a1e1c55d0a42 0x143c27e86fb03b2 0xf0c1af86f683b3) (w 0xf162ae8449095e 0x2400f8175032d 0x54426d837b05de 0x205410a848f01f2)) (q (w 0x11240d283c50c8a 0x157414540098aba 0xa1a00fc0010012 0x21fa07cc0010012) (w 0x12d40d3810907b6 0x13e400f84b30646 0x400480f90ee2 0xdec20640098aba)))) (q (q (q (w 0x241f080090aba 0x1ea004c001040e 0x105c286803102aa 0x145c1de8530803f) (w 0x1ee1b489308063 0x10a07cc0090cc9 0x144c0af81550406 0x11ac1ba8163082e)) (q (w 0xabc26040438a1a 0x73c0ea843c8213 0x5d61ab840e82c7 0x75608383db0791) (w 0x153a101c6910f95 0x157c3eb428b8a42 0xda62768804855f 0xe641c4838b0021))) (q (q (w 0x35c44b4011873a 0x112c3ec40d7876a 0x1f9c198874a86eb 0x12821dec2e5073a) (w 0x186a0e1c1c30686 0x1bdc0ed43439242 0x12bc1e1855106be 0xd3410d41db8aba)) (q (w 0xd7e276854a8437 0x2402184c31f0611 0xc7e30b831d090a 0x15a21e2c0730e4d) (w 0x8c0e243c78a3a 0x7be06181ee8793 0xffa1ebc1311039 0x73421e41cb8396))))) (q (q (q (q (w 0x58c16883dd8392 0x7de23f81f682c7 0xd3400582f10ffd 0x964032834a869b) (w 0xd2e00d80db06a2 0xfa077c32101dd 0x94c106403f86ba 0x15440a384d6841b)) (q (w 0xf7c19184b306ee 0x1dc245875107b2 0x83432440778a3a 0x83614e8648828f) (w 0x6e2182c3050e6d 0xa2a0dcc41708d6 0x158c36c435d8a1e 0xf96288888e87b3))) (q (q (w 0x54c1db80070305 0x6f412240078b92 0x60e14e83670d46 0x139a0dec3410941) (w 0x9e40df429d816e 0xe0e1ac8382876f 0x2062176c2ed0645 0x1c1c1cd43e989c2)) (q (w 0x1974383857b02f2 0xce619c838282f3 0x199a1c1c3e90479 0xac432442e985d2) (w 0xe6e0e786288563 0xac2174c2e90c61 0x22c433143e9921a 0x9a408943eb828a)))) (q (q (q (w 0x3dc0f7823884d3 0x8e622d894283df 0x22721f6c0dd0015 0xfce1e9876d04ee) (w 0x49e04282bf024d 0x49c3a682930621 0x1d32060c0c10206 0x40e093811300e6)) (q (w 0xcfc47882770e9d 0x44e22d82e505ee 0x103217bc4b70dc5 0xe5429a431186fa) (w 0x5b21bec711047a 0xca626184c90652 0xdf21fac2e10511 0x189a18cc4790632))) (q (q (w 0x1922072c66101ca 0x1454380429b8536 0x15b21bec54b09ae 0x1c6206fc2bb01be) (w 0x2dc27284e3019e 0x25401d82e6819f 0xb9e01f80730e46 0x15321ecc37b07b1)) (q (w 0x19221fbc4b510f6 0xc8402040c5818a 0x8c611886488813 0x1922207c4ed0ee9) (w 0x11b404f425384a6 0xa5c2b08356813f 0x65c121819886af 0x5660ac8648832f)))))) (q (q (q (q (q (w 0x19220a7c14f0c91 0x92c3244199848e 0x91e12786488487 0x1922124c2490c91) (w 0x914324424b849a 0x3260648648848b 0x192205fc0bf0c91 0x142c32440c7818e)) (q (w 0x93e2868648849b 0x1922128c2510c91 0x8bc324415382a6 0x5560aa8648845f) (w 0x19220adc15b0c91 0x8cc12e415f82be 0x966119825884bb 0x1922154c2a90c91))) (q (q (w 0xa5432442938526 0x10563b38648852b 0x192220dc75d0c91 0x1ff4324441d8dd2) (w 0x108e3fc8648883f 0x1922212c6a30c91 0x133c32444278e76 0x10ce42086488863)) (q (w 0x192221bc8570c91 0x83c32440ad815a 0x10f64708648841f 0x1922220c8090c91) (w 0x174432444459226 0x6be0d7864888b3 0x1922046c08d0c91 0x14324445f8e9a)))) (q (q (q (w 0x5ae0b58648800b 0x192203ec07d0c91 0x151c324407980f2 0x71e0e3864888c3) (w 0x1922233c5c90c91 0x7c32442a7854e 0x82e1058648803f 0x1922021c0430c91)) (q (w 0x1c324436986d2 0xd2e119834a800f 0x19220dcc1b90c91 0x8cc0bc41838306) (w 0x8ce11c864882f3 0x192211cc3f30c91 0x40c32440c18182 0x44e08986488207))) (q (q (w 0x192204fc09f0c91 0x1b6c4614197832e 0xed420442eb85d6 0x11940ff818687e7) (w 0x2e40548240830f 0x584078842c8153 0x11dc263831309de 0x9540c282e10272)) (q (w 0x1d240c3861f06e2 0x118c25f81ff00aa 0x30c0ce405582ee 0x136c199842c81e3) (w 0xf1c2a84185891a 0x20820c3c50f0aaa 0x67631a86390da2 0x7fe149873508bd))))) (q (q (q (q (w 0xa4a1b8c41b085d 0x3b2081c103024e 0xf6c4634127815e 0x1444290854a878f) (w 0x5160a286628837 0x90a1a5c3b50695 0x1a92235c4eb09f6 0x1aa214bc297066a)) (q (w 0xeca23cc2e50f86 0xcc4242447d81b6 0xcc614085311032 0x1c14140817d1139) (w 0x314124417d87a6 0xaec1d3447f8552 0xe0f88002874f 0x7c62af82b70d7d))) (q (q (w 0x120e247815b0859 0x218a243c84b0295 0xfd448844898aba 0x7521fac281016e) (w 0x46a0eac521071e 0xc321c7c06d0192 0xd2418f430d86da 0x12561b284c0891b)) (q (w 0x125e02d80dd01e9 0x212a24dc15f0495 0x5c0a5838905c6 0x2dc14e8399073a) (w 0xfe40f9894c802f 0x171c30b8363090a 0x52c2d185ab0aea 0x67c1d081e30892)))) (q (q (q (w 0x137c28b851902fa 0x2e414084191282 0x138425e43a18e0a 0xe8614089410742) (w 0x9a6011833b04d1 0x92a19dc2dd0021 0x89c44e44858e12 0x89e1e9828103c6)) (q (w 0x15fc09f83d700b1 0x2cc16e856f0bd2 0x204c16484c680b3 0xc3c1de8777069e) (w 0x16209fc45b06da 0x116c3c5813f016e 0x22c15c405988f6 0xf8c2ac8193053e))) (q (q (w 0xc3c01780588117 0xbaa02cc45b06da 0x6d41d2413f8172 0xc541a38164836b) (w 0xb76295839c82cb 0x1b3a026c4690099 0x144c17b42eb87be 0x33e067842085ef)) (q (w 0xd1e12881530489 0x39a1a7c2810631 0xe5613d836b072a 0x3aa1d2c3cb06f9) (w 0xbc46d40eb889a 0x3618a830f001a 0x1b4a1dec6fb0ef9 0x9a408d425784ae)))))))) (q (q (q (q (q (q (q (w 0xf5e004865884d3 0x57c07943df8cb6 0x21401e40f3882a 0x1de2b18076807b) (w 0x60e12684310305 0x19e20cdc19b0c7d 0x19d412981470226 0xa6c063846702be)) (q (w 0x57c23344158cc6 0x144420a820d0306 0x60e32c80c704a6 0x11ac2b084270a9d) (w 0xed407e801d06d2 0x196412980c70306 0x94c21e800a8307 0x8341244415876a))) (q (q (w 0x44c0294421849a 0x10dc124824f0cea 0x8c42108663015a 0x60c20a800b017e) (w 0x14e14d82530cb2 0x834212834106cd 0x141412440ad849a 0x55431f418389de)) (q (w 0xed401c80fa8463 0x94c02980dd0cb6 0xd3438540398cb2 0x31414d846680a7) (w 0x14a00ec01d01f7 0x740a386610a22 0x197200ec63f008e 0x141c1d940538882)))) (q (q (q (w 0x94c062808d02d6 0xec40380530536 0x1494129801d01ba 0x23f200ec0390cb2) (w 0x196400e80c504a6 0xe637381a6803b 0x147405680ff03ad 0x83428884310ab6)) (q (w 0x94c00e8663049a 0x2ac1f6401d8cb2 0x8bc291827501ea 0xadc16a83af0322) (w 0xa6c07d8347029e 0x196400e8253018a 0x160628004803b 0x1e00e839f000d))) (q (q (w 0xee27685010491 0x92412781470299 0x7c2029c01d04a6 0x94c222408d829e) (w 0x2ac0a3867e8157 0x23408b40ab8cc6 0x94c05586790002 0x1d7c16b408d803a)) (q (w 0x232055c2b7034e 0x10c42af80ab02b6 0x94c01d816b097e 0x14c1178467035e) (w 0x2ae2328000811b 0x94c01d816b1255 0x213c0db82248077 0x94c00382bb054e))))) (q (q (q (q (w 0x14c1178467035e 0x1e14d803b011a 0x19f201dc13d0039 0x95c0cb815502e2) (w 0x17c01d8007043e 0x1a1c00f83a88077 0x11a4005863f0076 0x1c05f80c708ba)) (q (w 0x1e00e80010892 0x1bb41c989450c11 0x18fa00ec1c105ca 0x147447b401f8dda) (w 0x14e10c81c48077 0x46a02fc3b506ad 0xccc014408d8866 0x56439580610646))) (q (q (w 0x2b62b182ea8053 0x126a05fc51d03b9 0xbc415083510192 0x27c31f80570626) (w 0x155204fc24f0536 0x103c21683ab087e 0xe741c282e10576 0xa7423b81390732)) (q (w 0x197404f80b70e1a 0x19641b6851304c6 0x1b1432b84630002 0xc1a04fc525100e) (w 0x114400b80110876 0x9b442988cf0362 0x37623180b7053a 0x440ca843b01d9)))) (q (q (q (w 0x11441c582e30bd2 0x233c1cc839d0782 0x57c00540ed88c6 0xa841d6824b01c2) (w 0x2bc074831305e2 0x1c1c18a40f5849e 0xa6c07680e901ea 0xffc1fc80dd083a)) (q (w 0x118c000865906da 0x198a06ec6c50cae 0x37432f809f0d72 0x432c86c50cae) (w 0x11dc499409f88c6 0x195c440812f104e 0xdb4034824d0552 0x422034c4630002))) (q (q (w 0x204c1a981f305ca 0xb41f78279129a 0xdb409783fd0356 0xb623180b70002) (w 0xb406ec6b90cad 0xf441e980010cb2 0x201c0348463079a 0xf2c1e983d1079a)) (q (w 0xfc407183bb013e 0x18fc3658004805b 0x195c44084770762 0x12fc003824d0552) (w 0x20ac0108228800b 0x22fc2f285b30b56 0x1d8c187802f0d8e 0x13040e683cd07a2)))))) (q (q (q (q (q (w 0x861b684c903f2 0x4a404a8073056d 0x2c02d807f0242 0xbe00782a3031a) (w 0x19740dd85091101 0x1b9c00f8095034e 0x2bc085810d020a 0x1fc24b81230252)) (q (w 0x96441f800b00b6 0x7e06d802f001e 0xc8c0f083030ed1 0x21403a805b0252) (w 0xe3c080811b0016 0x3c00f82a9018a 0xe200fc0db0a3e 0x4a402481050216))) (q (q (w 0x364155801f0246 0xa42017c07f00b6 0x11401e873300ea 0x40402d851f003e) (w 0x402017c2ab005e 0x19c061806d007a 0xaac007801f0016 0x1574203400f805e)) (q (w 0xbe288847c803f 0x5201cc51101dd 0x144420440158aba 0x11603080f0807b) (w 0xa5a024c24d08fd 0x142410e405b876a 0x1a628883f280c3 0xa036c511011d)))) (q (q (q (w 0x93c1b8400388a6 0x27e22e87b8811f 0xad2061c2810705 0x11740b240d98896) (w 0x3b6108863e81d3 0x18fa077c2130c7d 0x53c31f40f1842a 0x3ee102863e81eb)) (q (w 0x18fa07fc21f0c7d 0x11b431f410188e2 0x426237863e820b 0x18fa085c2510c7d) (w 0x82431f410d8442 0x46e0c5863e822f 0x18fa033c0670c7d 0x18c31f406580ca))) (q (q (w 0x17602e863e80c7 0x18fa090c1530c7d 0x54431f413d82de 0x5360ab863e828f) (w 0x97a0a7c1890c7d 0x5dc23a415182ee 0x5560bb847282a7 0x9620abc17704b9)) (q (w 0x12fc12a415982ee 0x93c118842e82b7 0x2dc158814882bf 0x6d440b88530b56) (w 0x22741e9831d08f2 0x117420c86730f9e 0x5ae35586c082cb 0x29405d883d0019))))) (q (q (q (q (w 0x245c42986ff0286 0x12041e982e50d52 0x3ac16e8914801b 0x72a05dc0b705ca) (w 0xfec1ff83490062 0x3bc031809c8063 0x12e40c3406f80de 0x22422f4143857e)) (q (w 0x226064824706d2 0x3260788117034d 0x4a427f803f08f9 0x36c2888117814e) (w 0x5c61e981e282df 0x2620bbc4a50929 0x24b201bc09d006e 0x484122409984fe))) (q (q (w 0x9f4073409d818e 0x486288822a81cf 0x14f414a833507ed 0x93428e8491017e) (w 0xe1c048885a817f 0x8b416588468313 0x620c5c41301d6 0xbf200cc109027a)) (q (w 0x63632e862f0e0e 0x10a409681a3004d 0x207c13884fd0192 0x404284848b0d76) (w 0x9dc1708910804f 0x4b605b86bb0be6 0xe2416581b50fb5 0x104c48a80eb073a)))) (q (q (q (w 0x4b433386ef0e7e 0x115425f8525016e 0x7c30e8354825b 0x10b200fc3b500d2) (w 0xd7a0c8c1010462 0xd0c06c419589d6 0x76206cc76b0c82 0x65e25783270dee)) (q (w 0x68e01c805b0645 0x12e40d381470931 0x154427685230646 0x6ae20b854f06ba) (w 0x16c19182bb06b9 0x17c0d141af80be 0x197c05d865c8363 0x17c0348322836b))) (q (q (w 0x1ddc13b8052836f 0x123c21682e10046 0x4d40da8101028e 0x16e02d81b680a7) (w 0xabc19b83770645 0x12bc1e1810901fe 0x26c19c8094836f 0x128c0f4844f03d6)) (q (w 0x1cc07781c4812b 0xa1c29d8537028e 0xdcc313816f001e 0x1a1c32d86570cc2) (w 0x51e2b485090a3a 0xdd409f80590629 0x51c383836d0cba 0x1a1c32d86570cc2))))))) (q (q (q (q (q (q (w 0x196032800a828f 0x15a415581470cbd 0xf2c119865c828f 0xaa403c80050462) (w 0x1a1c32d866106da 0x162b481470d96 0x196c330802d0c5d 0x252002c005028f)) (q (w 0xab4448862700ce 0x197c1b6878d0076 0x196c00286570cc2 0xe8432e403b8556) (w 0x198c330880704c6 0x25632d803b0cae 0x8c403e80db04d5 0x1433082630cba))) (q (q (w 0x25401d86630d96 0x432c40058cb6 0x51c34380050077 0x1f6156816e800b) (w 0x152a04ac0ef050d 0x14544a041c1881e 0x71615682c50a9e 0x13fc27a835b0755)) (q (w 0x72e288854f0aa2 0x8c408680670335 0x19e32e86270202 0x1974383878b0315) (w 0x12fc32f809110b6 0xe1c03d810d8a4a 0x89c32e407b8556 0x62e40386630742)))) (q (q (q (w 0x198c14083d30061 0x108c155403180f6 0x66e365806680f7 0xac0cd82e50471) (w 0x1ec33183d30d96 0x19a018c0050062 0x2440074067888a 0x4c41c3807b8c4e)) (q (w 0x1b2c033419b8556 0x4c40cd818b0cc6 0xc61df80050062 0x19e16d81250645) (w 0x66e23b82e10321 0xc8c19283870219 0x141558387007a 0xc8a01ec0310776))) (q (q (w 0xf40c5410d817e 0x24040cd865c8317 0x41f789170ce6 0xffc1fd8349065a) (w 0x4bc317419b87a6 0x66e331819b039b 0x1b414384cb0f59 0x57c0c8848309fa)) (q (w 0x2bc134415f8202 0x8c44e839d04ee 0x66a011c3d305c2 0xc4002803d0316) (w 0x1632d8657077e 0x198c2ac817502e5 0xfc41ef8031876a 0xcc022403d800a))))) (q (q (q (q (w 0x13c00583cb029a 0xed4163832310ea 0x80403e82b28067 0xa0401986610c4e) (w 0x1972019c0d700d2 0xa0401986610632 0x14343803b0d0e 0x632019c657007a)) (q (w 0x198c2ac83e300a2 0xd64206403d8a22 0x15640b9819307c6 0xcc01e8004809f) (w 0x156420540af8d0e 0x1405783b90cc6 0x114419840af8066 0x168c2d585c70c2e))) (q (q (w 0xf540d984e50296 0x30c17a823d0482 0x2a431780b70e1e 0x6720b9c2810fe2) (w 0x5cc20c82e50176 0x12a426341738502 0x171c2ba836503e6 0x9040d9814b0b46)) (q (w 0xbcc05b83b70186 0x1fc4341863705a6 0xa0405481730502 0x2be3438033015e) (w 0x14423b80eb0cb9 0x14633485110116 0x13943978451090d 0x1fc411e824109c2)))) (q (q (q (w 0x233a045c2f30152 0x2a622881770a56 0xf7418586eb0871 0x5b419484c10392) (w 0x5c1e7852b019a 0x39c04582850152 0x14433687a305e6 0x19a43358631016e)) (q (w 0x1401980af01f2 0x88c00240338d0e 0x19407e40518066 0x1b2c1da80c5116a) (w 0x14019806581ae 0x1d40418322815f 0x20e0f280370136 0x4a427f803f0f95))) (q (q (w 0x69a061c511014e 0xdc04d80730102 0xc8401c8041080a 0xde288805d0106) (w 0x2c08180630239 0xda020c41d01c2 0x38406a80c3012a 0xeb202ec43301ca)) (q (w 0xb9c39181ff0802 0xa1c15f811f01de 0x39408180410186 0x384061405d80ba) (w 0x30a040c43300c7 0x17431740418082 0xf6c0f2806e80bb 0xe5a037c08d0016)))))) (q (q (q (q (q (w 0x130c271830b0a56 0x129c49f8163098e 0xa0c16282c30c52 0x204020408384f6) (w 0x1be039806e8083 0xaf403780ef006d 0x189c20e8041050e 0x1a1c32f8083129e)) (q (w 0x18bc02e866104ee 0x1440198005015e 0xce32b86870076 0xed403483d90645) (w 0x1444331803d031e 0x1060c780a0806f 0xde00280370065 0x20541958041004d))) (q (q (w 0x144400280330aba 0x140048659006e 0x124c05082b8804f 0x1b5a01bc55d070e) (w 0x12d419181a704e6 0x64c1c380ad006e 0x1d0c3504037853e 0x15741da8069003e)) (q (w 0x9dc01b8662803f 0xb8408082888083 0x18bc09a8911036a 0xa040198005003e) (w 0x141f883df004e 0x1462118662804f 0x1574244828b0645 0x9c028803280bb)))) (q (q (q (w 0x7e00f803280d3 0xde41e2406f800a 0x4ac3138381078e 0x239402e82ad059e) (w 0x206288855d00da 0x61419183771115 0x20e2ae81010462 0x3c424783c902bd)) (q (w 0xbec058409581ea 0x3ac165852b01b2 0x197438384810826 0xa0c13d806d012a) (w 0x197c317808104ee 0x9c019855d097e 0xefc037800500d2 0x1a6259837c804f))) (q (q (w 0xddc25983a50029 0x157447281d50646 0x1b603680f10a22 0x9e002802707ad) (w 0x3e2037c0a103cd 0x7e0138005003e 0xe1c21180a10259 0x19b2040c0f90aba)) (q (w 0x7c318808100da 0x157401380f90cd2 0x20b2002c0050066 0x5ac151801f81da) (w 0x45a013c55b0d56 0xce28882bb01b6 0x3ec1de406d800a 0x20616a81eb01da))))) (q (q (q (q (w 0x117a036c06d028d 0xaec16a80ed01f6 0x5aa04ac10b0536 0x1b404dc55f01fe) (w 0xaec0e540ad800a 0x1b42af80ad0776 0xa7c331406d800a 0xd8426040ad8576)) (q (w 0xf3c295886502da 0xa1405480170796 0x2ec33082f30116 0x18bc32f80b701ce) (w 0x15840d88687015a 0xa6c00f82de802f 0x5c00fc10b0ac2 0xda00bc00500da))) (q (q (w 0x14c33140378242 0x5c01b83a30c5e 0x5e002806d00b6 0x1b400b801f0009) (w 0xde343803a802f 0x115433b4053802e 0x26c12d80b707d6 0x1402986590002)) (q (w 0x25400b83d7002e 0x5f432e4005800a 0x5041914017844e 0x9843144053824a) (w 0xca202dc0e7047a 0x1212036c3cf0a56 0x10b421582e10a0a 0x8404f408b849e)))) (q (q (q (w 0x1c1c09f876300b2 0x195c330865b0cba 0x166281802e8043 0x26e22481050041) (w 0x1474284837300f5 0x105c14c80170cc6 0x196c31782070042 0x162010c6570cc2)) (q (w 0x8202cc2990602 0x51a010c0050136 0xea010c02101c6 0x86010809b840e) (w 0xf9427882ed085d 0x86c0a680db0d2e 0xa64010862f076a 0x2a60028417020a))) (q (q (w 0x75415e80b50645 0x156414f809305f2 0xd2c31a834f0c76 0x1405486610752) (w 0xfd401e40a98042 0x1984082846301c6 0x19741a7803c815b 0x198405683a901c6)) (q (w 0x195c01080050152 0x18442d40218136 0x1c1c403871480c3 0x198a04dc5250cb6) (w 0x14257850f0f7a 0x26c084817c8153 0x196c0548281000a 0x4240ed86570042))))))))) (q (q (q (q (q (q (q (w 0x198a010c0050042 0xb4010862f004e 0x1972013c65b0cc2 0xb61e986f1013e) (w 0xb5407686fb0aa9 0x110c09e873d0d56 0x1cf4040409b8a1e 0x41415d809b0972)) (q (w 0xdb4355802d082e 0x143c3308207028e 0x196c0138021000a 0x9e0108005074e) (w 0x1b52040c561035d 0x5e404981370142 0x33a04dc5610cc6 0x4cc15c870708ee))) (q (q (w 0x4dc05081150cba 0x6aa04fc5610126 0x105c08282990576 0x198c103833f0cba) (w 0x198409a862f013e 0x2042b081b70a1e 0x14010802707ae 0x53c182800a8043)) (q (w 0x2740c1822f01ea 0x31402481c700f2 0x8400286cb0552 0x69c25c88f4804f) (w 0x60c11780f50016 0x1240e38079013a 0x1b2c28782a9018a 0x840028663004e)))) (q (q (q (w 0x111432e4027828e 0x91203cc65b0093 0x10bc012833d093e 0x414118824f0856) (w 0x14943658079082e 0x9c0108005028e 0x11dc170868c804f 0x8c4127842b085e)) (q (w 0x106c1914079882e 0x2761c38557017e 0x940d3822f0485 0x6e4118824f0032) (w 0x12400cc109082e 0x27433186cb0cb6 0x84013850f095e 0xd8c0b24025800a))) (q (q (w 0x1e4383865d0342 0x195c32d862f100e 0x42404e8663004a 0x142878027095e) (w 0x1e2012c39f0042 0xaac3314027820a 0x186401d4049804a 0xf4c0028021004e)) (q (w 0x25432d8049004a 0x156403740258042 0x934049806e804f 0x117a024c50f0ab2) (w 0x1be1238369046a 0x8401280490cc5 0x7541764079800a 0x10bc14c833d05de))))) (q (q (q (q (w 0x414118824f0856 0x140108025082e 0x12c07485c6812b 0xcfc00981490b46) (w 0x18bc388828308f2 0x240418b83d500ca 0x195c38386f10cba 0x8404a83a90cc2)) (q (w 0x941eb8079004a 0x15740c7810c8027 0x20c08d80188097 0x661e1850f046e) (w 0x70c139826f0231 0x134406481bd0bfe 0xdec19b86f7032e 0x12c00c86f90646))) (q (q (w 0x12bc08483c30aba 0x84002850f0026 0x84012801f004a 0x4e0b3804c800b) (w 0x23fc2de88bf0675 0xdb40098003094a 0x197c13c81fd051a 0x155415689250132)) (q (w 0x7f414684a30a3a 0x1432d86610a22 0x5c3314013806e 0x196c009800502aa) (w 0x8ec0e287828027 0xbec0b440178502 0x4e00986568033 0xdc0098033028d)))) (q (q (q (w 0x8ea00fc0310027 0x1400f865700fa 0x17c2b081a2803f 0x4a00fc013003e) (w 0x7c0028457007a 0x8ec09a805a8043 0x8432b828102f6 0x8600f800508ae)) (q (w 0x7c01081570c45 0x197c3308013000a 0x43c11f4013806e 0xbc09183910016) (w 0x3c41f8301010e 0xab4448862700f6 0x36c14684a3030e 0x4c32b815903fa))) (q (q (w 0x20ba00fc65b000a 0x197417b80910222 0x7c09b81150ab6 0x7e00284650026) (w 0x196c2b480170cad 0x57402240178cc6 0x21403f81a70016 0x37c06d80d50252)) (q (w 0x8c02a86270576 0x143c32d8017005a 0x1400f86630026 0x6040e981de802f) (w 0x250200fc28d129a 0x51a010c27d0a32 0x3743314017802e 0x5e00b8660804b)))))) (q (q (q (q (q (w 0x4c04081590035 0x130a00dc005002e 0xb60fe89250ee6 0x1424016809b05d1) (w 0x28401384a3055a 0x15640498193053e 0x119400b80130a1e 0x4e331801b000a)) (q (w 0x18bc0df839b09a5 0x7f4140817b0476 0x195a013c00508ca 0x4c01381570c46) (w 0x4e00d8005002e 0x198200bc4690009 0x2ac32c80138026 0xdbc338401b800a))) (q (q (w 0x14009801b004f 0x1044230865c8027 0x99c05284e90dfe 0x85c3bf88db04ca) (w 0x641b680110006 0xd140aa800f0796 0xa1c49281a900f6 0x189c06d80a7055a)) (q (w 0x144432f865b06e6 0x198c126851d01c6 0x1423281fd0026 0x54c283820a8007) (w 0x3141808059005e 0x128c0c3807b050e 0x1c32d83730d3a 0x11940fe824d0a3a)))) (q (q (q (w 0x198c0018013000a 0x51c00980070cae 0xcd404b800a8007 0x47c18483e70052) (w 0x1cc08181ff02de 0x1ac31380c5083a 0xe409880db04d6 0x149416085690aa6)) (q (w 0x4bc31780130006 0x195a007c0030aa6 0x51c0078013000e 0x462a98002801f) (w 0x4e41f383410381 0x7c0ff865d0946 0xc341b681f70d3a 0x40c0a1810704c6))) (q (q (w 0xdac31380c50046 0x149428881fd0262 0x195c003843507a6 0x4c0038569000e) (w 0xc292800508ca 0x196c0a38011001e 0x178c02a87068007 0x189c0238730800f)) (q (w 0xbc406281ef01ee 0x1423282ff01b6 0x4c00183b501ae 0x12dc1808202801f) (w 0x23c04482ec8023 0x22a00cc4330016 0xa4c0dd827b00da 0xa1c391892f124a))))) (q (q (q (q (w 0x18c03f82ad057e 0x4e405183610032 0x75420e86270cba 0x54400387a30636) (w 0x18bc28880130cbe 0x3c0aa804f0cc6 0x7f4160800308ca 0x148c3c24019800a)) (q (w 0xa6c00380d30f02 0x6428886570ac2 0x1e0018013000a 0x21403f82930119) (w 0x66033812900ea 0x152412384470015 0x10742888019050e 0x49c037800a8033))) (q (q (w 0x6e20e80cb01c2 0x100c3ca83010759 0xc4419140198032 0x6c00c80110f2a) (w 0x105c127815b0c4e 0xc6c32e81610272 0x5440fe811309a6 0x12433184650cae)) (q (w 0xc0ea8013000e 0x3c317800500ae 0x128c01a8784800f 0x1e042a8852303d6) (w 0x158414d82bb01a6 0xc2328013000e 0x1964001c661000a 0xc01380050156)))) (q (q (q (w 0x41c0814003800a 0x19643e28662800f 0x514156800f8006 0x73c026856a8023) (w 0x4ec14786290c1a 0x67c113839502e2 0x2e405982a5072e 0x12fc14083d30e4a)) (q (w 0x196c00880050006 0x1c417680f28027 0xe440058323018e 0xbc48188d90a0e) (w 0x504094803f00fe 0x2e06d802b0c4e 0x24fc314828302fd 0x197c005865d0826))) (q (q (w 0x11dc021400b855a 0x1454006852d0cba 0x18bc00584af0fda 0xb0429282ad0006) (w 0x2e1e9800506d6 0xc7c0e785ab0719 0xa0c19683490c52 0x1f443d287910832)) (q (w 0xdac1f488b9025e 0xc25f800b07a6 0x44009839f000a 0xea005c00508d2) (w 0x2c008c00508d2 0x2f432b400b8cb6 0x2c009c0030a22 0xcbc068400b8022))))))) (q (q (q (q (q (w 0x227414785348033 0x12341ff401b87a6 0xc8a00fc32d07f6 0x14442a7852111ca) (w 0x2c011c4890aba 0x2432c82ad0006 0x1fc414400b8016 0x3040948053110e)) (q (w 0x73431380db041e 0x3c140865b10e6 0xc00282d1059a 0x3e00980010016) (w 0x155c16c801d0cb9 0x1416682770006 0xa1c331841f0016 0x195a013c00f0006))) (q (q (w 0x3c01380298576 0x47c19a83c4804f 0x40c0d281ff07ce 0x189c14380c5000e) (w 0xa0432d8873039a 0xc00282d1059a 0x2c01380290a4a 0x2743314007801e)) (q (w 0x40038658801f 0x40128658800f 0x9e0098658804b 0x2c00180410599) (w 0x1c1f883df000e 0xae288805c8053 0xdf40a886cd0331 0xf2c1da85010a46)))) (q (q (q (w 0x543a1854b032a 0x75419183770966 0xb3413b88e50056 0xb0400280030aba) (w 0x1c01482b30a22 0x1c1f883df0016 0x8c32c400b8cae 0x1e00180070002)) (q (w 0x11a400382bb0015 0x6444e4007800a 0x198c140802102e2 0x106425f865b0312) (w 0x1c0fa81ed0006 0x1164331400b800a 0x2c0018419097e 0x6c164801e8017))) (q (q (w 0xdac2ba85c30c1a 0x2c32d801587a6 0x12fc00281ed03ea 0x4c20c80070006) (w 0x197c0d6865c8017 0xc02880050033 0x89c006401b8016 0x7b400083e9002a)) (q (w 0x6c32d800d83ea 0x1c00184bf000a 0xefc01d80130016 0xc03086628017) (w 0x7431540138016 0xc8c24884d706fe 0x142ab83870836 0xc257800703d6))))) (q (q (q (w 0x1c0fd800b0cc6 0x143c0078013000a 0xec001800b095e 0x1064006400b804a) (w 0x9c0f681f5002a 0x12fc00280070016 0x11a432d80030002 0x74432e4001800a)) (q (w 0xc00085110cc6 0x19bc03b86628017 0x400480030016 0x106400c80508017) (w 0x2e00580050006 0x2c25781930cc5 0x5c01d80030002 0xf2c03483228017))) (q (w 0xe0442e83c707c2 0x7ec288855d0c4e 0x7ac000800b000a 0xe0088003000e) (w 0x40018009004d 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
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
  intro h14 h15 h27 h28 h33 h36 h44 h58 h59 h60 h64 h79 h80 h81 h91 h106 h111 h127 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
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
  have u78 := (R (R (R Z3945 u14 14) u27 27) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u42 := (R (R (R Z4054 u27 27) u91 91) u106 106)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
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
  have good : Claims4 f s2075409 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1202,Z2472,Z3756⟩,⟨Z332,Z1513,Z2770,Z4146⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1808,(R u121 Z2941 121),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2057,Z3372,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z67 65),Z1227,(R (R Z2562 u58 58) u178 178),Z3868⟩,⟨(R u1 Z408 1),Z1541,(R Z2804 u117 117),(R u1 Z408 1)⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1895 101),(R u127 (R u121 Z3143 121) 127),(R (R u79 Z771 79) u80 80)⟩,⟨(R u21 Z1050 21),Z2188,Z3475,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2641,Z4019⟩,⟨(R u78 Z491 78),Z1606,(R (R Z2880 u64 64) u184 184),(R u78 Z491 78)⟩,⟨Z898,(R u101 Z1939 101),Z3207,Z898⟩,⟨(R u85 Z1111 85),(R u37 Z2287 37),Z3524,(R u85 Z1111 85)⟩⟩,⟨⟨Z178,Z1447,(R u36 Z2663 36),(R (R Z4061 u27 27) u91 91)⟩,⟨(R u79 Z556 79),Z1712,(R u57 Z2925 57),(R u79 Z556 79)⟩,⟨Z936,Z2011,(R u127 Z3300 127),Z936⟩,⟨(R u85 Z1166 85),(R u78 Z2370 78),Z3612,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1215,(R (R Z2483 u80 80) u111 111),Z3773⟩,⟨(R u79 Z343 79),(R Z1524 u14 14),(R Z2778 u53 53),(R u79 Z343 79)⟩,⟨(R u79 Z660 79),(R (R Z1814 u97 97) u100 100),(R u121 Z2977 121),(R u79 Z660 79)⟩,⟨Z1019,(R u57 (R u42 Z2070 42) 57),Z3417,Z1019⟩⟩,⟨⟨Z87,(R u57 Z1242 57),Z2588,Z3908⟩,⟨(R u1 Z420 1),(R u78 Z1545 78),Z2816,(R u1 Z420 1)⟩,⟨(R (R (R u79 Z775 79) u80 80) u111 111),(R u37 Z1907 37),Z3168,(R (R (R u79 Z775 79) u80 80) u111 111)⟩,⟨Z1076,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3495,Z1076⟩⟩,⟨⟨Z149,Z1337,Z2647,(R (R Z4034 u27 27) u91 91)⟩,⟨(R u78 Z502 78),Z1620,(R (R Z2885 u64 64) u184 184),(R u78 Z502 78)⟩,⟨(R Z904 u17 17),(R u37 Z1960 37),(R u127 Z3246 127),(R Z904 u17 17)⟩,⟨(R u21 Z1130 21),(R Z2325 u111 111),Z3557,(R u21 Z1130 21)⟩⟩,⟨⟨Z247,(R u21 Z1458 21),(R u60 (R u36 Z2667 36) 60),Z4072⟩,⟨Z576,(R u42 Z1729 42),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z576⟩,⟨(R (R Z960 u17 17) u27 27),(R u36 Z2022 36),(R Z3316 u124 124),(R (R Z960 u17 17) u27 27)⟩,⟨(R u85 Z1171 85),Z2383,Z3665,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1219,Z2488,Z3813⟩,⟨(R Z376 u136 136),Z1530,Z2793,(R Z376 u136 136)⟩,⟨(R u78 Z705 78),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u127 (R u121 Z3037 121) 127),(R u78 Z705 78)⟩,⟨Z1027,(R u121 Z2106 121),Z3427,Z1027⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1271 121),Z2592,Z3925⟩,⟨(R u42 Z463 42),(R (R (R Z1578 u15 15) u27 27) u63 63),Z2839,(R u42 Z463 42)⟩,⟨Z797,(R u37 Z1913 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z797⟩,⟨(R u21 Z1081 21),(R Z2221 u111 111),Z3501,(R u21 Z1081 21)⟩⟩,⟨⟨(R u36 Z156 36),Z1431,(R u36 Z2653 36),Z4043⟩,⟨(R (R Z533 u15 15) u27 27),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2906,(R (R Z533 u15 15) u27 27)⟩,⟨Z922,(R u37 Z1971 37),(R u127 (R Z3261 u111 111) 127),Z922⟩,⟨(R u21 Z1141 21),(R u42 Z2340 42),Z3601,(R u21 Z1141 21)⟩⟩,⟨⟨Z286,(R u85 Z1482 85),Z2686,Z4129⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1765,(R u121 Z2933 121),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z972,(R u36 Z2030 36),Z3321,Z972⟩,⟨Z1189,Z2435,Z3690,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1223,Z2541,Z3823⟩,⟨(R Z403 u80 80),Z1537,Z2798,(R Z403 u80 80)⟩,⟨(R (R u78 Z721 78) u80 80),(R u37 Z1875 37),(R u57 Z3112 57),(R (R u78 Z721 78) u80 80)⟩,⟨Z1040,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3445,Z1040⟩⟩,⟨⟨(R u65 Z116 65),Z1305,(R (R Z2616 u59 59) u179 179),Z3936⟩,⟨(R u42 Z479 42),(R u127 Z1588 127),(R u127 Z2850 127),(R u42 Z479 42)⟩,⟨Z883,(R u101 Z1935 101),Z3199,Z883⟩,⟨(R u85 Z1104 85),(R (R (R Z2273 u100 100) u106 106) u124 124),Z3517,(R u85 Z1104 85)⟩⟩,⟨⟨Z162,(R (R Z1442 u91 91) u124 124),(R u60 Z2658 60),(R (R Z4055 u27 27) u91 91)⟩,⟨(R u79 Z543 79),(R Z1655 u80 80),Z2910,(R u79 Z543 79)⟩,⟨Z926,(R u101 Z1987 101),(R u127 Z3293 127),Z926⟩,⟨(R u85 Z1156 85),Z2358,Z3608,(R u85 Z1156 85)⟩⟩,⟨⟨(R u78 Z291 78),Z1501,Z2764,Z4137⟩,⟨(R Z614 u80 80),(R u36 Z1774 36),(R u121 Z2937 121),(R Z614 u80 80)⟩,⟨Z990,Z2046,Z3326,Z990⟩,⟨Z1197,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3746,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1206,Z2473,Z3757⟩,⟨Z333,Z1515,Z2771,Z4150⟩,⟨(R u79 (R u78 Z645 78) 79),Z1809,(R u121 Z2942 121),(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2058 u100 100),Z3376,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z68 65),Z1228,(R (R Z2563 u58 58) u178 178),Z3871⟩,⟨(R u1 Z414 1),(R u78 Z1542 78),Z2806,(R u1 Z414 1)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u127 (R u121 Z3144 121) 127),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3488,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z130 65),Z1328,Z2642,Z4025⟩,⟨(R u78 Z496 78),Z1608,(R (R Z2881 u64 64) u184 184),(R u78 Z496 78)⟩,⟨Z899,(R u101 Z1941 101),Z3208,Z899⟩,⟨(R u85 Z1112 85),(R u37 Z2290 37),Z3525,(R u85 Z1112 85)⟩⟩,⟨⟨Z179,(R u21 Z1449 21),(R u60 (R u36 Z2664 36) 60),(R (R Z4063 u27 27) u91 91)⟩,⟨Z565,(R u42 (R u36 Z1723 36) 42),(R u57 Z2926 57),Z565⟩,⟨Z942,(R u36 Z2016 36),Z3304,Z942⟩,⟨(R u85 Z1167 85),(R u78 Z2371 78),Z3613,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1216,(R (R Z2484 u80 80) u111 111),Z3774⟩,⟨(R u79 Z346 79),(R Z1525 u14 14),Z2790,(R u79 Z346 79)⟩,⟨(R u78 Z702 78),(R u36 Z1819 36),(R u121 Z2979 121),(R u78 Z702 78)⟩,⟨Z1020,(R u57 (R u42 Z2074 42) 57),Z3418,Z1020⟩⟩,⟨⟨Z88,(R u57 Z1245 57),Z2589,Z3910⟩,⟨(R u65 Z443 65),(R u78 Z1546 78),(R (R Z2830 u53 53) u63 63),(R u65 Z443 65)⟩,⟨Z794,(R u37 Z1908 37),Z3178,Z794⟩,⟨(R u21 Z1077 21),(R Z2217 u111 111),Z3496,(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 Z150 36),Z1338,(R u60 Z2649 60),Z4035⟩,⟨Z512,(R (R Z1627 u28 28) u160 160),Z2887,Z512⟩,⟨(R Z906 u17 17),(R u37 Z1961 37),(R u127 (R Z3258 u111 111) 127),(R Z906 u17 17)⟩,⟨(R u21 Z1131 21),Z2329,Z3559,(R u21 Z1131 21)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u21 Z1464 21),Z2674,Z4075⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u42 Z1732 42),(R u121 Z2930 121),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R Z962 u17 17) u27 27),Z2025,Z3317,(R (R Z962 u17 17) u27 27)⟩,⟨Z1182,Z2387,Z3666,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1220,(R u57 Z2490 57),Z3814⟩,⟨(R Z379 u136 136),(R u78 Z1532 78),Z2794,(R Z379 u136 136)⟩,⟨(R (R u78 Z718 78) u80 80),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 Z3039 121),(R (R u78 Z718 78) u80 80)⟩,⟨Z1035,(R u42 Z2124 42),Z3428,Z1035⟩⟩,⟨⟨(R u1 Z103 1),Z1288,Z2593,Z3931⟩,⟨(R u42 Z469 42),(R (R (R Z1579 u15 15) u27 27) u63 63),(R u127 Z2840 127),(R u42 Z469 42)⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1932 101),(R (R Z3183 u58 58) u190 190),(R (R Z799 u14 14) u15 15)⟩,⟨(R u21 Z1083 21),(R Z2222 u111 111),Z3503,(R u21 Z1083 21)⟩⟩,⟨⟨Z158,Z1432,Z2654,Z4046⟩,⟨(R (R Z538 u15 15) u27 27),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2907,(R (R Z538 u15 15) u27 27)⟩,⟨Z923,(R u37 Z1972 37),(R u127 (R Z3262 u111 111) 127),Z923⟩,⟨(R u21 Z1142 21),(R u42 Z2341 42),Z3602,(R u21 Z1142 21)⟩⟩,⟨⟨(R u78 Z287 78),(R u85 Z1487 85),(R (R Z2698 u100 100) u124 124),Z4131⟩,⟨Z611,(R u36 Z1770 36),(R u121 Z2934 121),Z611⟩,⟨(R (R Z983 u81 81) u91 91),Z2031,Z3322,(R (R Z983 u81 81) u91 91)⟩,⟨Z1191,Z2437,Z3694,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1224,Z2548,Z3825⟩,⟨(R Z404 u80 80),(R u78 Z1538 78),Z2799,(R Z404 u80 80)⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 Z1879 37),(R (R Z3129 u53 53) u63 63),(R (R u78 Z723 78) u80 80)⟩,⟨Z1041,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3470,Z1041⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2618 u59 59) u179 179),Z3938⟩,⟨(R Z480 u14 14),(R u127 (R u79 Z1589 79) 127),(R u127 Z2852 127),(R Z480 u14 14)⟩,⟨Z894,(R u101 Z1936 101),Z3200,Z894⟩,⟨(R u85 Z1106 85),(R (R (R Z2275 u100 100) u106 106) u124 124),Z3519,(R u85 Z1106 85)⟩⟩,⟨⟨Z172,(R (R Z1443 u91 91) u124 124),(R u36 Z2659 36),(R (R Z4056 u27 27) u91 91)⟩,⟨(R u79 Z545 79),(R Z1656 u80 80),Z2911,(R u79 Z545 79)⟩,⟨Z927,(R u101 Z1996 101),(R u127 Z3294 127),Z927⟩,⟨(R u85 Z1157 85),(R u78 Z2359 78),Z3609,(R u85 Z1157 85)⟩⟩,⟨⟨(R u78 Z293 78),Z1504,Z2765,Z4139⟩,⟨(R Z616 u80 80),(R u36 Z1775 36),(R u121 Z2938 121),(R Z616 u80 80)⟩,⟨Z992,Z2051,Z3327,Z992⟩,⟨Z1199,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3747,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1213,Z2478,Z3765⟩,⟨(R u79 Z334 79),Z1518,(R Z2776 u53 53),Z4152⟩,⟨(R u79 (R u78 Z647 78) 79),Z1811,(R u121 Z2943 121),(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2064,Z3412,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z70 65),Z1231,(R (R Z2565 u58 58) u178 178),Z3901⟩,⟨(R u1 Z415 1),(R u78 Z1543 78),Z2812,(R u1 Z415 1)⟩,⟨(R (R (R u79 Z773 79) u80 80) u111 111),Z1905,Z3158,(R (R (R u79 Z773 79) u80 80) u111 111)⟩,⟨(R u85 Z1060 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3491,(R u85 Z1060 85)⟩⟩,⟨⟨Z139,Z1335,Z2645,Z4027⟩,⟨(R u78 Z497 78),Z1609,(R Z2882 u184 184),(R u78 Z497 78)⟩,⟨Z901,Z1958,Z3209,Z901⟩,⟨Z1128,(R Z2299 u173 173),Z3548,Z1128⟩⟩,⟨⟨Z181,(R u21 Z1452 21),(R u60 Z2665 60),Z4069⟩,⟨Z566,(R u42 (R u36 Z1726 36) 42),(R u57 Z2927 57),Z566⟩,⟨Z943,(R u36 Z2017 36),Z3305,Z943⟩,⟨(R u85 Z1169 85),(R u78 Z2375 78),Z3661,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1217,(R (R Z2485 u80 80) u111 111),Z3810⟩,⟨(R Z349 u69 69),Z1527,Z2791,(R Z349 u69 69)⟩,⟨(R u78 Z703 78),(R u36 Z1822 36),(R u121 Z2981 121),(R u78 Z703 78)⟩,⟨Z1021,(R u57 Z2080 57),Z3420,Z1021⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1256 u17 17) u27 27),Z2590,Z3922⟩,⟨Z455,Z1553,(R (R Z2832 u53 53) u63 63),Z455⟩,⟨Z795,(R u37 Z1910 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z795⟩,⟨(R u21 Z1078 21),(R Z2218 u111 111),Z3498,(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 Z151 36),Z1339,(R u36 Z2650 36),Z4041⟩,⟨Z516,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2888,Z516⟩,⟨(R Z908 u17 17),(R u37 Z1969 37),(R u127 Z3259 127),(R Z908 u17 17)⟩,⟨(R u21 Z1133 21),(R u42 Z2330 42),Z3560,(R u21 Z1133 21)⟩⟩,⟨⟨(R u78 Z284 78),(R Z1470 u157 157),Z2677,Z4077⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1757,(R u121 Z2931 121),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z968,(R u36 Z2028 36),Z3318,Z968⟩,⟨Z1187,(R (R Z2406 u15 15) u63 63),Z3668,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1221,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3816⟩,⟨(R Z400 u80 80),Z1533,Z2796,(R Z400 u80 80)⟩,⟨(R (R u78 Z719 78) u80 80),(R (R (R u36 Z1844 36) u44 44) u164 164),Z3105,(R (R u78 Z719 78) u80 80)⟩,⟨Z1036,(R u42 Z2135 42),Z3441,Z1036⟩⟩,⟨⟨(R u1 Z104 1),Z1293,Z2594,Z3932⟩,⟨(R u42 Z474 42),(R u79 Z1582 79),(R u127 Z2841 127),(R u42 Z474 42)⟩,⟨(R (R Z800 u14 14) u15 15),(R u101 Z1933 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z800 u14 14) u15 15)⟩,⟨(R u21 Z1085 21),Z2256,Z3505,(R u21 Z1085 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1434,(R u60 (R u36 Z2655 36) 60),Z4048⟩,⟨(R u79 Z539 79),(R Z1653 u80 80),Z2908,(R u79 Z539 79)⟩,⟨Z924,(R u37 Z1973 37),(R u127 (R Z3263 u111 111) 127),Z924⟩,⟨(R u21 Z1144 21),(R u42 Z2346 42),Z3603,(R u21 Z1144 21)⟩⟩,⟨⟨(R u78 Z288 78),Z1496,(R (R Z2699 u100 100) u124 124),Z4133⟩,⟨(R Z612 u80 80),(R u36 Z1771 36),(R u121 Z2935 121),(R Z612 u80 80)⟩,⟨(R (R Z988 u81 81) u91 91),Z2035,Z3323,(R (R Z988 u81 81) u91 91)⟩,⟨Z1193,Z2439,Z3696,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1225,Z2551,Z3854⟩,⟨(R Z405 u80 80),Z1539,(R Z2802 u117 117),(R Z405 u80 80)⟩,⟨(R u79 Z761 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u127 (R u121 Z3132 121) 127),(R u79 Z761 79)⟩,⟨(R u21 Z1044 21),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3471,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2619 u59 59) u179 179),Z4017⟩,⟨(R u78 Z486 78),(R u127 (R u79 Z1595 79) 127),(R Z2855 u117 117),(R u78 Z486 78)⟩,⟨Z896,(R u101 Z1937 101),Z3205,Z896⟩,⟨(R u85 Z1109 85),(R u37 Z2278 37),Z3521,(R u85 Z1109 85)⟩⟩,⟨⟨Z173,(R (R Z1444 u91 91) u124 124),(R u60 (R u36 Z2661 36) 60),(R (R Z4057 u27 27) u91 91)⟩,⟨Z547,(R Z1657 u80 80),(R u57 Z2923 57),Z547⟩,⟨Z928,(R u101 Z1997 101),(R u127 Z3298 127),Z928⟩,⟨(R u85 Z1158 85),(R u78 Z2365 78),Z3610,(R u85 Z1158 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1507,Z2767,Z4141⟩,⟨(R Z617 u80 80),Z1782,(R u121 Z2939 121),(R Z617 u80 80)⟩,⟨Z995,Z2052,Z3328,Z995⟩,⟨Z1200,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3749,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1214,(R Z2482 u111 111),Z3769⟩,⟨(R u79 Z335 79),(R Z1521 u14 14),(R Z2777 u53 53),(R u79 Z335 79)⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z1812 u97 97) u100 100),(R u121 Z2944 121),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u57 (R u42 Z2067 42) 57),Z3415,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z71 65),Z1235,(R (R Z2567 u58 58) u178 178),(R (R Z3902 u27 27) u91 91)⟩,⟨(R u1 Z417 1),Z1544,Z2813,(R u1 Z417 1)⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R u37 Z1906 37),Z3166,(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3493,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z141,Z1336,Z2646,Z4032⟩,⟨Z499,Z1614,(R (R Z2884 u64 64) u184 184),Z499⟩,⟨Z903,(R u37 Z1959 37),Z3210,Z903⟩,⟨Z1129,(R u101 Z2311 101),Z3553,Z1129⟩⟩,⟨⟨Z184,(R u21 Z1456 21),(R u36 Z2666 36),Z4071⟩,⟨Z567,(R u42 (R u36 Z1727 36) 42),(R u57 Z2928 57),Z567⟩,⟨Z946,Z2019,Z3306,Z946⟩,⟨(R u85 Z1170 85),(R Z2376 u106 106),Z3663,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1218,(R (R Z2486 u80 80) u111 111),Z3811⟩,⟨(R Z375 u136 136),(R u78 Z1529 78),Z2792,(R Z375 u136 136)⟩,⟨(R u78 Z704 78),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u127 (R u121 Z3036 121) 127),(R u78 Z704 78)⟩,⟨Z1024,(R u121 Z2102 121),Z3424,Z1024⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1268 121),Z2591,(R (R Z3924 u27 27) u91 91)⟩,⟨Z459,(R (R (R Z1576 u15 15) u27 27) u63 63),(R u127 Z2837 127),Z459⟩,⟨Z796,(R u37 Z1911 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z796⟩,⟨(R u21 Z1080 21),(R Z2219 u111 111),Z3500,(R u21 Z1080 21)⟩⟩,⟨⟨Z155,Z1340,(R u60 Z2652 60),Z4042⟩,⟨Z521,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2889,Z521⟩,⟨Z920,(R u37 Z1970 37),(R u127 (R Z3260 u111 111) 127),Z920⟩,⟨(R u21 Z1140 21),(R u42 Z2335 42),Z3598,(R u21 Z1140 21)⟩⟩,⟨⟨Z285,(R u85 Z1475 85),Z2680,Z4125⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z1760 u97 97) u100 100) u106 106),(R u121 Z2932 121),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z969,(R u36 Z2029 36),Z3319,Z969⟩,⟨Z1188,(R (R Z2408 u15 15) u63 63),Z3670,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1222,(R u121 Z2516 121),Z3817⟩,⟨(R Z401 u80 80),(R u78 Z1536 78),Z2797,(R Z401 u80 80)⟩,⟨(R (R u78 Z720 78) u80 80),(R u37 Z1873 37),(R u57 Z3111 57),(R (R u78 Z720 78) u80 80)⟩,⟨Z1038,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3443,Z1038⟩⟩,⟨⟨(R u65 Z115 65),Z1296,(R (R Z2615 u59 59) u179 179),Z3933⟩,⟨(R u42 Z475 42),(R u127 Z1583 127),(R u127 Z2849 127),(R u42 Z475 42)⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 Z1934 101),Z3198,(R (R Z801 u14 14) u15 15)⟩,⟨(R u85 Z1103 85),(R (R (R Z2270 u100 100) u106 106) u124 124),Z3506,(R u85 Z1103 85)⟩⟩,⟨⟨(R u36 Z161 36),Z1437,(R u60 Z2656 60),(R (R Z4050 u27 27) u91 91)⟩,⟨Z542,Z1654,Z2909,Z542⟩,⟨Z925,(R u101 Z1985 101),(R u127 Z3292 127),Z925⟩,⟨(R Z1154 u151 151),(R Z2353 u14 14),Z3604,(R Z1154 u151 151)⟩⟩,⟨⟨(R u78 Z290 78),Z1500,Z2753,Z4134⟩,⟨(R Z613 u80 80),(R u36 Z1773 36),(R u121 Z2936 121),(R Z613 u80 80)⟩,⟨Z989,Z2045,Z3325,Z989⟩,⟨Z1195,Z2444,Z3742,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1226,Z2560,Z3866⟩,⟨Z406,(R u78 Z1540 78),(R Z2803 u117 117),Z406⟩,⟨(R u79 Z764 79),(R u101 Z1889 101),(R u121 Z3137 121),(R u79 Z764 79)⟩,⟨(R u21 Z1046 21),Z2170,Z3473,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2626,(R (R Z4018 u27 27) u91 91)⟩,⟨Z488,(R u127 (R u79 Z1599 79) 127),Z2859,Z488⟩,⟨Z897,(R u101 Z1938 101),Z3206,Z897⟩,⟨(R u85 Z1110 85),(R u37 Z2284 37),Z3522,(R u85 Z1110 85)⟩⟩,⟨⟨Z175,(R (R Z1445 u91 91) u124 124),(R u60 Z2662 60),(R (R Z4058 u27 27) u91 91)⟩,⟨(R u79 Z551 79),(R Z1658 u80 80),(R u57 Z2924 57),(R u79 Z551 79)⟩,⟨Z929,(R u101 Z2000 101),(R u127 Z3299 127),Z929⟩,⟨(R u85 Z1159 85),Z2369,Z3611,(R u85 Z1159 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1511,Z2768,Z4144⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1785,(R u121 Z2940 121),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨Z1001,Z2053,Z3352,Z1001⟩,⟨Z1201,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3752,Z1201⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
