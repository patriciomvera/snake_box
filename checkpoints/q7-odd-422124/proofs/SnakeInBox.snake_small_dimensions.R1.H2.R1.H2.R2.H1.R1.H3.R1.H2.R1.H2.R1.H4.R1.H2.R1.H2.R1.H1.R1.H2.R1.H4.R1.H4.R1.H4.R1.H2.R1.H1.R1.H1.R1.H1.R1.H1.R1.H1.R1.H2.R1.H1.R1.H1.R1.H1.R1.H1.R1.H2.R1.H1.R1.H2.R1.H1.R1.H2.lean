import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2080911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 57349) (lf 57349)) (lf 1026919682362613892) (lf 1459221259950268420) (lf 128108608430249)) (node (node (lf 110511187370119) (lf 105564391079976) (lf 110511187370119) (lf 110511187370119)) (lf 1532079) (lf 7315628109) (lf 1007667)) (node (node (lf 10182981044251920580612) (lf 15033262176) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 106114751766673) (lf 50583239802900) (lf 17249050849)) (node (lf 990895282853200012) (lf 35738221977645) (lf 53332555735073) (lf 3309867))) (node (node (node (lf 2483101701) (lf 3195259) (lf 2483101701) (lf 2483101701)) (lf 126455515512999) (lf 127007486189767) (lf 68726792429645)) (node (node (lf 13758505101) (lf 123157382692916) (lf 13758505101) (lf 13758505101)) (lf 15906250925) (lf 6375989319) (lf 2056371)) (node (lf 5838659603) (lf 12550824083) (lf 1108003719927611542) (lf 3318163)) (node (lf 1297071879269580816) (lf 139101174472885) (lf 13060772241828668530722) (lf 3244351))) (node (node (node (lf 13221798021) (lf 126453501706256) (lf 13221798021) (lf 13221798021)) (lf 97318121824421) (lf 119311039013061) (lf 1648378493627318318)) (node (node (lf 2951623176328392572936) (lf 1638595) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 4228243471) (lf 1513254010252525584) (lf 13946297033705294348346)) (node (lf 13745371906056) (lf 9002857885867424645268) (lf 4501428942933745877018) (lf 3277077)) (node (lf 12953329809) (lf 1564859) (lf 8707908163813707907236) (lf 3342663))) (node (node (node (lf 13356032135) (lf 15771828248) (lf 13356032135) (lf 13356032135)) (lf 8560118005452542083208) (lf 1695949) (lf 16040927409)) (node (node (lf 5570224147) (lf 16913072252) (lf 5570224147) (lf 5570224147)) (lf 26941189333009) (lf 8265082710607389065360) (lf 68726725247036)) (node (lf 155037179535378) (lf 105565532782744) (lf 15101305051) (lf 3293473)) (node (lf 55528894275589) (lf 141300197695665) (lf 9076870068535266394310) (lf 3277149)))) (node (node (node (node (lf 286727) (lf 3260781) (lf 286727) (lf 286727)) (lf 25841275035655) (lf 125907840311429) (lf 15638012073)) (node (node (lf 110510650499205) (lf 117659019165736) (lf 110510650499205) (lf 110510650499205)) (lf 1417261) (lf 14832771277) (lf 67076786634802)) (node (node (lf 99516071190675) (lf 15301697636) (lf 99516071190675) (lf 99516071190675)) (lf 12953460905) (lf 52232641470487) (lf 17248821441)) (node (lf 12819062927) (lf 11658630518499585720364) (lf 53332622835744) (lf 3244337))) (node (node (node (lf 2483200005) (lf 3342715) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 127008023109831) (lf 16980484325)) (node (node (lf 1215997189231337478) (lf 15772057652) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 12684992653) (lf 6375989263) (lf 9224480056518695862450)) (node (lf 118207768879251) (lf 32988906012708) (lf 123709622395033) (lf 3211529)) (node (lf 1319057) (lf 12685058221) (lf 59930162520133) (lf 3350935))) (node (node (node (lf 2617319431) (lf 10200834072) (lf 2617319431) (lf 2617319431)) (lf 128104984289447) (lf 7969930299079227113608) (lf 16040911023)) (node (node (lf 114910844559501) (lf 15302418532) (lf 114910844559501) (lf 114910844559501)) (lf 12819243183) (lf 123709085573265) (lf 2056411)) (node (lf 119307280507017) (lf 4228177943) (lf 1126020867820241050) (lf 3277079)) (node (lf 123708011454617) (lf 35738356260897) (lf 1892455) (lf 3260747))) (node (node (node (lf 22541666164743) (lf 12885426211) (lf 22541666164743) (lf 22541666164743)) (lf 368675) (lf 1794255) (lf 17248919729)) (node (node (lf 14161191059) (lf 15435874388) (lf 14161191059) (lf 14161191059)) (lf 35737416605713) (lf 5704933395) (lf 9445872513900345000124)) (node (lf 1794203) (lf 8254890043) (lf 16980386013) (lf 3260709)) (node (lf 99517413531813) (lf 9445602264933595545760) (lf 9076870067985174806694) (lf 3211615)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (lf 56627600613383) (lf 1630279) (lf 909419)) (node (node (lf 92919001391241) (lf 11275165736) (lf 92919001391241) (lf 92919001391241)) (lf 4094009381) (lf 13758931085) (lf 2007251)) (node (node (lf 99516071190661) (lf 15772467302) (lf 99516071190661) (lf 99516071190661)) (lf 1466419) (lf 47834259308566) (lf 17248821441)) (node (lf 104464343318678) (lf 106115557187765) (lf 1153045214430691536) (lf 3178813))) (node (node (node (lf 9463472261) (lf 98965710602256) (lf 9463472261) (lf 9463472261)) (lf 57727649128487) (lf 8486430125394151096454) (lf 16980484269)) (node (node (lf 11745239183) (lf 12885590080) (lf 11745239183) (lf 11745239183)) (lf 1433647) (lf 16040714439) (lf 138554908639412)) (node (lf 14429642899) (lf 99517816152213) (lf 123159866572952) (lf 3195149)) (node (lf 12953329817) (lf 9298023808194401697964) (lf 57731139018789) (lf 3260741))) (node (node (node (lf 4765048839) (lf 13087473688) (lf 4765048839) (lf 4765048839)) (lf 128104984289445) (lf 8560262142083443753096) (lf 16040911055)) (node (node (lf 7674638256168252850312) (lf 16913031292) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11745419407) (lf 114912724066449) (lf 68727732019293)) (node (lf 119309428007049) (lf 4161060886) (lf 68725718605909) (lf 3195163)) (node (lf 811043) (lf 35738289143840) (lf 495453140528414790) (lf 3211601))) (node (node (node (lf 22541666230281) (lf 14362001443) (lf 22541666230281) (lf 22541666230281)) (lf 483375) (lf 1053962173398220994) (lf 1153052362330144976)) (node (node (lf 29138736029715) (lf 123159664394326) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783081) (lf 14698602707) (lf 17249034479)) (node (lf 10403094669) (lf 12819341499) (lf 53332690001999) (lf 3211559)) (node (lf 125906229469349) (lf 1614019) (lf 7047274537) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (lf 96218610196615) (lf 1468220762757849094) (lf 1958123)) (node (node (lf 1207006484530069517) (lf 13087703092) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 7315365933) (lf 1695823) (lf 2023635)) (node (lf 47830433718291) (lf 483379) (lf 972895731106496662) (lf 3227907)) (node (lf 35736342700049) (lf 139100906021045) (lf 1153045214162190496) (lf 3309885))) (node (node (node (lf 11074117765) (lf 9664364560) (lf 11074117765) (lf 11074117765)) (lf 468400752277372964) (lf 114912455614601) (lf 130307497500845)) (node (node (lf 13892968591) (lf 126456722931776) (lf 13892968591) (lf 13892968591)) (lf 7449485359) (lf 1712209) (lf 2056315)) (node (lf 13745439023113) (lf 9002857885867424759972) (lf 6241869851) (lf 3244303)) (node (lf 15101075617) (lf 1432179870104240174) (lf 468429893160960036) (lf 3211591))) (node (node (node (lf 11208351879) (lf 123155503644696) (lf 11208351879) (lf 11208351879)) (lf 128105521225897) (lf 745551) (lf 17248936173)) (node (node (lf 3422724115) (lf 15302459492) (lf 3422724115) (lf 3422724115)) (lf 16040452239) (lf 15101206729) (lf 68727664902236)) (node (lf 7969822186296669536392) (lf 106115288604825) (lf 68725718556749) (lf 3326235)) (node (lf 29139809902597) (lf 106115691389105) (lf 495453140528185382) (lf 3342673))) (node (node (node (lf 84122371432583) (lf 876579) (lf 84122371432583) (lf 84122371432583)) (lf 10994736881380318609442) (lf 7315529805) (lf 1153052362061512880)) (node (node (lf 46730922074117) (lf 15772336214) (lf 46730922074117) (lf 46730922074117)) (lf 12953460911) (lf 51132995624981) (lf 140754267521214)) (node (lf 14832607373) (lf 1548349) (lf 1843297) (lf 3162411)) (node (lf 125905692565637) (lf 1613893) (lf 128108608659657) (lf 3228003))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (lf 1026919682631049348) (lf 125907840344261) (lf 15638241481)) (node (node (lf 110512261111943) (lf 13087604776) (lf 110512261111943) (lf 110512261111943)) (lf 1925295) (lf 6241755149) (lf 811091)) (node (node (lf 10182981059645284720658) (lf 15772418144) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12953460909) (lf 46734747664404) (lf 17249050817)) (node (lf 990895282853150860) (lf 68723839311925) (lf 53332622934096) (lf 3326251))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (lf 1035923583082487942) (lf 127008023060679) (lf 68726792429613)) (node (node (lf 11610988677) (lf 125356405981236) (lf 11610988677) (lf 11610988677)) (lf 12684992677) (lf 7449731143) (lf 1859795)) (node (lf 5838659591) (lf 1482805) (lf 123709622509769) (lf 3326211)) (node (lf 1297089471455625232) (lf 12953559213) (lf 15504023779) (lf 3277119))) (node (node (node (lf 7231862348606289805445) (lf 9664552976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716168335525) (lf 114912455598217) (lf 1648378493627121710)) (node (node (lf 2951695233922430500872) (lf 1597524) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 7449600047) (lf 123709085573321) (lf 2072827)) (node (lf 17593863946248) (lf 4228276263) (lf 14832853203) (lf 3293461)) (node (lf 15100813457) (lf 1564847) (lf 9003056068993060733092) (lf 3162443))) (node (node (node (lf 7305658333200028598407) (lf 138548666662936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118009301034123400) (lf 1679555) (lf 17248936145)) (node (node (lf 3025491222364862709779) (lf 14362001492) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35737416622097) (lf 1728595) (lf 141304224719069)) (node (lf 155037179789339) (lf 1531963) (lf 16980353243) (lf 3178789)) (node (lf 88253503491431971867082756) (lf 141300197695649) (lf 9076870068535266394278) (lf 3293533)))) (node (node (node (node (lf 286739) (lf 3309933) (lf 286739) (lf 286739)) (lf 56628003282983) (lf 918844288368394372) (lf 1049465172316979368)) (node (node (lf 92919001325701) (lf 123156577386536) (lf 92919001325701) (lf 92919001325701)) (lf 3288703013) (lf 15906513101) (lf 2023669)) (node (node (lf 12147925139) (lf 15772450916) (lf 12147925139) (lf 12147925139)) (lf 11879653521) (lf 52232641372183) (lf 17249050849)) (node (lf 12819030159) (lf 11658900736126696767532) (lf 53332488618016) (lf 3260721))) (node (node (node (lf 4630683653) (lf 83572547584016) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 118211393151111) (lf 15906676941)) (node (node (lf 1216014783430647814) (lf 138550545711156) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 15906349229) (lf 4058707078566841466894) (lf 16980549861)) (node (lf 10268893319) (lf 32988906012692) (lf 123159866687688) (lf 3227913)) (node (lf 1581217) (lf 139100905971885) (lf 59930162520101) (lf 3178821))) (node (node (node (lf 4764803079) (lf 92369177608216) (lf 4764803079) (lf 4764803079)) (lf 101716168335497) (lf 8560226109437932765320) (lf 1958095)) (node (node (lf 6493974569610265067656) (lf 15436636262) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702671) (lf 14027448465) (lf 2056379)) (node (lf 119309428007063) (lf 4161159206) (lf 1810525) (lf 3293463)) (node (lf 303139) (lf 35738356162593) (lf 57731273252903) (lf 3293515))) (node (node (node (lf 13745036271621) (lf 1597475) (lf 13745036271621) (lf 13745036271621)) (lf 483373) (lf 1925327) (lf 17248886993)) (node (node (lf 10403111059) (lf 876628) (lf 10403111059) (lf 10403111059)) (lf 35737416572945) (lf 6107619411) (lf 9445872513899808129212)) (node (lf 14698111123) (lf 4228341787) (lf 16980353229) (lf 3309861)) (node (lf 95119098552453) (lf 9445602264933595480224) (lf 1908841) (lf 3244383)))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 1597573) (lf 1597573)) (lf 6912598055) (lf 56630687948871) (lf 876643)) (node (node (lf 110511187435657) (lf 15771959336) (lf 110511187435657) (lf 110511187435657)) (lf 3020201997) (lf 15906611405) (lf 2007219)) (node (node (lf 12147925125) (lf 138553901154406) (lf 12147925125) (lf 12147925125)) (lf 434227) (lf 51682885550102) (lf 3162371)) (node (lf 104464343318670) (lf 12953559227) (lf 1013430876934635680) (lf 3195197))) (node (node (node (lf 10000343173) (lf 105562780467216) (lf 10000343173) (lf 10000343173)) (lf 26940786647049) (lf 8486466157489704943750) (lf 15906480301)) (node (node (lf 13892722831) (lf 117660629778496) (lf 13892722831) (lf 13892722831)) (lf 3288719399) (lf 13893165199) (lf 2023655)) (node (lf 14429642887) (lf 103916265447589) (lf 1794139) (lf 3244301)) (node (lf 15100813465) (lf 1564735) (lf 59930162274341) (lf 3293509))) (node (node (node (lf 10134560903) (lf 13423018008) (lf 10134560903) (lf 10134560903)) (lf 101716168319113) (lf 647245) (lf 16040911023)) (node (node (lf 7674638256168252833928) (lf 1638484) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 15101206733) (lf 68727732019261)) (node (lf 6789122479188201341064) (lf 106115288703145) (lf 53332555767885) (lf 3244315)) (node (lf 1351717) (lf 292768064666468384) (lf 495453140528414758) (lf 3244369))) (node (node (node (lf 9739988966106397196292) (lf 15033172003) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 876591) (lf 1679437) (lf 1153052362330144944)) (node (node (lf 46730922074131) (lf 125358687682646) (lf 46730922074131) (lf 46730922074131)) (lf 97318524493969) (lf 14430134419) (lf 140754267586798)) (node (lf 12684845205) (lf 12685107355) (lf 1576312652513886286) (lf 3227943)) (node (lf 125905424130181) (lf 1630403) (lf 7047258153) (lf 3342687)))) (node (node (node (node (lf 106662426886276) (lf 3342703) (lf 106662426886276) (lf 106662426886276)) (lf 127005338443943) (lf 1468229558850871302) (lf 1925347)) (node (node (lf 1207006484530044932) (lf 13423247412) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 11879686309) (lf 5436465223) (lf 2023603)) (node (lf 1677910023) (lf 417811) (lf 1108004270019068054) (lf 3252619)) (node (lf 53328528744465) (lf 16980091067) (lf 9445746396616225063072) (lf 3326269))) (node (node (node (lf 13221601413) (lf 117657408552976) (lf 13221601413) (lf 13221601413)) (lf 468396903785332744) (lf 128107668906183) (lf 9298226494919463764140)) (node (node (lf 927837190414786694) (lf 12885778496) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228243495) (lf 53331750412305) (lf 8389615707)) (node (lf 18143619768329) (lf 9002857885867424759956) (lf 6376087635) (lf 3178773)) (node (lf 10805780625) (lf 12953575611) (lf 486445941139210276) (lf 3227975))) (node (node (node (lf 13355835527) (lf 125354526933016) (lf 13355835527) (lf 13355835527)) (lf 6789194545579406164104) (lf 876623) (lf 16040960209)) (node (node (lf 5570207763) (lf 15436677222) (lf 5570207763) (lf 5570207763)) (lf 8781505959783715618958) (lf 123709085524113) (lf 68727664902204)) (node (lf 7969822190145161576584) (lf 105565532881064) (lf 12839492374438441861196) (lf 3178785)) (node (lf 55528894308389) (lf 106115691389089) (lf 495452590436827174) (lf 3162451))) (node (node (node (lf 92918464454791) (lf 1925155) (lf 92918464454791) (lf 92918464454791)) (lf 1433773) (lf 6241755205) (lf 1153051262549885104)) (node (node (lf 46732801155093) (lf 138552827412566) (lf 46732801155093) (lf 46732801155093)) (lf 11879702673) (lf 46734814781461) (lf 140753999085758)) (node (lf 846764701211852940) (lf 35738222026805) (lf 53332690051153) (lf 3195179)) (node (lf 125906229436549) (lf 55531042086981) (lf 128108608659625) (lf 3309923))))) (node (node (node (node (node (lf 286725) (lf 3195245) (lf 286725) (lf 286725)) (lf 1368103) (lf 112713432342661) (lf 15638241449)) (node (node (lf 84122371432581) (lf 13423149096) (lf 84122371432581) (lf 84122371432581)) (lf 1925307) (lf 7315496973) (lf 811059)) (node (node (lf 10182981059645083369476) (lf 138553498501216) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 11879686289) (lf 50583239688212) (lf 2105569)) (node (lf 12819112087) (lf 68723839311917) (lf 436900847076114464) (lf 3178801))) (node (node (node (lf 1409392645) (lf 3277179) (lf 1409392645) (lf 1409392645)) (lf 126455515504774) (lf 118210990497927) (lf 13429720636300764741676)) (node (node (lf 13758472325) (lf 126455917625396) (lf 13758472325) (lf 13758472325)) (lf 11611185293) (lf 5302181903) (lf 1859763)) (node (lf 10256777027746147745798) (lf 29140480991253) (lf 123709622509721) (lf 3350935)) (node (lf 1297089473536073752) (lf 139101174472877) (lf 1053968771944571074) (lf 3309887))) (node (node (node (lf 1105927) (lf 15771762704) (lf 1105927) (lf 1105927)) (lf 101716705222823) (lf 119310502109321) (lf 1958119)) (node (node (lf 2951695242168969052172) (lf 14362894422) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 4058562945784431820814) (lf 14027448521) (lf 16980599003)) (node (lf 17593863929864) (lf 4228276247) (lf 16846135515) (lf 3326229)) (node (lf 15101075617) (lf 1581121) (lf 9003074083391570215076) (lf 3195211))) (node (node (node (lf 1122313) (lf 11274616867) (lf 1122313) (lf 1122313)) (lf 8560118009301034107016) (lf 1925325) (lf 17248936113)) (node (node (lf 10134659219) (lf 15033172052) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 5839167571) (lf 9445872513900345131228)) (node (lf 1269907) (lf 4228358203) (lf 139103322218701) (lf 3195173)) (node (lf 88255274378863047984037892) (lf 7121298999747529801888) (lf 9076843046387410583718) (lf 3342685)))) (node (node (node (node (lf 1161947396767268868) (lf 3342701) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 2751782919) (lf 1026930679425286276) (lf 1925227)) (node (node (lf 110511187370117) (lf 125355600674856) (lf 110511187370117) (lf 110511187370117)) (lf 4094042157) (lf 14832738501) (lf 2056437)) (node (node (lf 10268876933) (lf 138553766936676) (lf 10268876933) (lf 10268876933)) (lf 12953460881) (lf 51682885648454) (lf 17249050817)) (node (lf 855771900466610318) (lf 11658900734477227950124) (lf 123709890961617) (lf 3309873))) (node (node (node (lf 4630814725) (lf 9663963152) (lf 4630814725) (lf 4630814725)) (lf 57727112241189) (lf 127008023044231) (lf 15906676909)) (node (node (lf 9731956871) (lf 13087801408) (lf 9731956871) (lf 9731956871)) (lf 15906218125) (lf 14027448519) (lf 16980549813)) (node (lf 14429659287) (lf 29140413874196) (lf 123159866687640) (lf 3326217)) (node (lf 1843361) (lf 16980091061) (lf 55531981545509) (lf 3195205))) (node (node (node (lf 2617434119) (lf 98966247473176) (lf 2617434119) (lf 2617434119)) (lf 101716705222821) (lf 8560262138234951729288) (lf 1958063)) (node (node (lf 7674566190327676371080) (lf 1597547) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040468655) (lf 123709085556937) (lf 16846119099)) (node (lf 119309428007061) (lf 4161159190) (lf 53332555817045) (lf 3326231)) (node (lf 319523) (lf 35738221944865) (lf 61029808365639) (lf 3342667))) (node (node (node (lf 22541129293829) (lf 1638435) (lf 22541129293829) (lf 22541129293829)) (lf 876589) (lf 1794243) (lf 17248886961)) (node (node (lf 7748434236364146507923) (lf 1925204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11215841098488869093392) (lf 5839151123) (lf 9335178535360133824700)) (node (lf 14698373275) (lf 8254906427) (lf 1135030266232520908) (lf 3326245)) (node (lf 125905692598437) (lf 9445602264933327044768) (lf 7047274597) (lf 3277151)))) (node (node (node (node (lf 1204359) (lf 3260783) (lf 1204359) (lf 1204359)) (lf 6912532487) (lf 56630151012359) (lf 1007723)) (node (node (lf 110512261177481) (lf 138549740404776) (lf 110512261177481) (lf 110512261177481)) (lf 7315234853) (lf 15906480269) (lf 2056439)) (node (node (lf 1237015) (lf 16912449643) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 119311441748167) (lf 3187075)) (node (lf 104464343285902) (lf 139101174472891) (lf 1153045214430691488) (lf 3244349))) (node (node (node (lf 11074084997) (lf 13087408144) (lf 11074084997) (lf 11074084997)) (lf 57727649128485) (lf 114912455614661) (lf 139104127590605)) (node (node (lf 11745222791) (lf 123158187999296) (lf 11745222791) (lf 11745222791)) (lf 4228259887) (lf 16040714383) (lf 2023639)) (node (lf 1253401) (lf 103915996881045) (lf 6376104027) (lf 3326221)) (node (lf 12953329809) (lf 4362592315) (lf 486445941139456068) (lf 3342661))) (node (node (node (lf 11208302727) (lf 10201235480) (lf 11208302727) (lf 11208302727)) (lf 128105521160357) (lf 745549) (lf 16040714415)) (node (node (lf 1543675923) (lf 14362935382) (lf 1543675923) (lf 1543675923)) (lf 12819226767) (lf 123709085556881) (lf 68727731888189)) (node (lf 7969714099905612644488) (lf 106115288703129) (lf 68725987057749) (lf 3277083)) (node (lf 29140078370853) (lf 35738289045536) (lf 4058752127208773959718) (lf 3260753))) (node (node (node (lf 9740061023700435124228) (lf 15301640227) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 483363) (lf 5436448837) (lf 1071986469257216176)) (node (node (lf 46732801122323) (lf 126458199326806) (lf 46732801122323) (lf 46732801122323)) (lf 11879702697) (lf 14698569875) (lf 1153058960071049406)) (node (lf 12684845197) (lf 12819325083) (lf 1576312652513853518) (lf 3309863)) (node (lf 99517413499013) (lf 1728707) (lf 1621353597059760168) (lf 3162467)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 1468229559387742214) (lf 2056427)) (node (node (lf 9731940485) (lf 12080283700) (lf 9731940485) (lf 9731940485)) (lf 12685025453) (lf 6376005711) (lf 2056419)) (node (lf 47830433718279) (lf 12550840499) (lf 9076770979996205891734) (lf 3260675)) (node (lf 53330676293657) (lf 106115557138605) (lf 1859683) (lf 3162431))) (node (node (node (lf 11074183301) (lf 123154966773776) (lf 11074183301) (lf 11074183301)) (lf 468400752277372936) (lf 119310502125705) (lf 1957999)) (node (node (lf 1187857) (lf 15772155968) (lf 1187857) (lf 1187857)) (lf 3154436111) (lf 53331750395921) (lf 8389615675)) (node (lf 18143619751945) (lf 9002839869819446395028) (lf 8255168603) (lf 3195157)) (node (lf 12953329817) (lf 12953575599) (lf 9003074085041039229124) (lf 3260743))) (node (node (node (lf 11208417415) (lf 126454038577176) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123428) (lf 876635) (lf 16040960177)) (node (node (lf 1812127763) (lf 1638507) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 14027399313) (lf 68727664771132)) (node (lf 7969822190145161560200) (lf 105565532881048) (lf 12839492372788973043788) (lf 3211553)) (node (lf 55528088969221) (lf 106115557105825) (lf 131407277777063) (lf 3178845))) (node (node (node (lf 110510650499207) (lf 16912449571) (lf 110510650499207) (lf 110510650499207)) (lf 1532077) (lf 7315497029) (lf 1007715)) (node (node (lf 46732801122309) (lf 125359358771296) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766697) (lf 51132995510293) (lf 137455464202430)) (node (lf 990879889287708812) (lf 68723839311931) (lf 53332690051105) (lf 3244331)) (node (lf 810742502202318980) (lf 55531042021381) (lf 15638257865) (lf 3342691))))) (node (node (node (node (node (lf 155655) (lf 3244397) (lf 155655) (lf 155655)) (lf 3154452519) (lf 125907571875973) (lf 128108474212521)) (node (node (lf 92918464454789) (lf 11274977320) (lf 92918464454789) (lf 92918464454789)) (lf 128655344124076) (lf 14027432133) (lf 679987)) (node (node (lf 10268876947) (lf 126459138850916) (lf 10268876947) (lf 10268876947)) (lf 106114751733905) (lf 1761367) (lf 2105537)) (node (lf 12819062935) (lf 68723570810925) (lf 53332622934048) (lf 3211569))) (node (node (node (lf 4630618117) (lf 3309947) (lf 4630618117) (lf 4630618117)) (lf 1384489) (lf 127007083520135) (lf 13429788191944845393964)) (node (node (lf 918828891648401540) (lf 12080472116) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218149) (lf 7449862223) (lf 1728691)) (node (lf 10268893331) (lf 33538661720085) (lf 119311441666201) (lf 3178761)) (node (lf 1319065) (lf 16980123837) (lf 1876069) (lf 3326271))) (node (node (node (lf 1543577607) (lf 138548129792016) (lf 1543577607) (lf 1543577607)) (lf 97318121824393) (lf 8560262142083443769540) (lf 16040911055)) (node (node (lf 97316511015049) (lf 15033983072) (lf 97316511015049) (lf 97316511015049)) (lf 11879702695) (lf 15101206735) (lf 16980598971)) (node (lf 101715094462601) (lf 3422871575) (lf 14832853147) (lf 3211543)) (node (lf 123705863905425) (lf 35738356260913) (lf 9003074085041038983332) (lf 3244363))) (node (node (node (lf 13745036271623) (lf 12080021539) (lf 13745036271623) (lf 13745036271623)) (lf 385069) (lf 1695939) (lf 17248919761)) (node (node (lf 10403094675) (lf 15301640276) (lf 10403094675) (lf 10403094675)) (lf 26941055115281) (lf 6107603027) (lf 9445872513900345131196)) (node (lf 1532059) (lf 4094124083) (lf 15101305037) (lf 3227941)) (node (lf 88255274414894044026257412) (lf 9445602264933595545776) (lf 9076870068535266164902) (lf 3162463)))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (lf 6912548903) (lf 1026932878448541828) (lf 893035)) (node (node (lf 110512261111941) (lf 126455112319016) (lf 110512261111941) (lf 110512261111941)) (lf 7315267629) (lf 15906480325) (lf 2007267)) (node (node (lf 12147957909) (lf 15435915366) (lf 12147957909) (lf 12147957909)) (lf 7084346957107568115856) (lf 51682885648406) (lf 141304224555201)) (node (lf 87971266216078) (lf 11658900736126696718380) (lf 141302345441441) (lf 3326257))) (node (node (node (lf 2508919334607006007301) (lf 92368640737296) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 26940786663433) (lf 7896134315035445444742) (lf 16980484301)) (node (node (lf 96216999387271) (lf 13423345728) (lf 96216999387271) (lf 96216999387271)) (lf 8707709976289488437388) (lf 16040730831) (lf 16443547829)) (node (lf 118207768879239) (lf 32988905898004) (lf 119311374549144) (lf 3178765)) (node (lf 10805780625) (lf 16980091053) (lf 59930430971973) (lf 3227973))) (node (node (node (lf 4764917767) (lf 105563317338136) (lf 4764917767) (lf 4764917767)) (lf 97318121808009) (lf 8560262142083443769480) (lf 16040714415)) (node (node (lf 7674638256168252850316) (lf 1925315) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 14027432137) (lf 2072701)) (node (lf 119307817394313) (lf 3355754518) (lf 68725987057755) (lf 3162395)) (node (lf 417827) (lf 35738289143856) (lf 56631493189671) (lf 3178833))) (node (node (node (lf 22541666164741) (lf 688163) (lf 22541666164741) (lf 22541666164741)) (lf 385059) (lf 1925339) (lf 17248690353)) (node (node (lf 1220629) (lf 16912449620) (lf 1220629) (lf 1220629)) (lf 11215908654132681342992) (lf 12470404365078758055954) (lf 9445872510601273245884)) (node (lf 14698373275) (lf 4501284810151336230938) (lf 53332690034775) (lf 3162407)) (node (lf 99517145063557) (lf 9445602263833815416992) (lf 57731273498665) (lf 3293535)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (lf 88859811084653856798556166) (lf 56630687883271) (lf 1941739)) (node (node (lf 110512261243017) (lf 105565196386356) (lf 110512261243017) (lf 110512261243017)) (lf 4094009357) (lf 8707854109071898083468) (lf 2023651)) (node (node (lf 1677910035) (lf 16913358972) (lf 1677910035) (lf 1677910035)) (lf 3557187603) (lf 1108004270019068102) (lf 3195139)) (node (lf 1318945) (lf 12685107381) (lf 1153045214430625952) (lf 3277117))) (node (node (node (lf 13221568645) (lf 13422952464) (lf 13221568645) (lf 13221568645)) (lf 216195324652584968) (lf 119310502125765) (lf 139104127590573)) (node (node (lf 13892706439) (lf 125357211287616) (lf 13892706439) (lf 13892706439)) (lf 3288719375) (lf 1071971074416623758) (lf 16577781975)) (node (lf 18143619768341) (lf 6936804533563976614036) (lf 8255152219) (lf 3211535)) (node (lf 15100813457) (lf 4362592303) (lf 486445941139456036) (lf 3162439))) (node (node (node (lf 13355786375) (lf 117657945423896) (lf 13355786375) (lf 13355786375)) (lf 101716705222793) (lf 876621) (lf 16040960233)) (node (node (lf 1812111379) (lf 15034024032) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 14027432081) (lf 68726792364093)) (node (lf 7969822190145161576596) (lf 101716973658265) (lf 68725987057741) (lf 3293467)) (node (lf 55528357437477) (lf 35738154827808) (lf 468430992672604198) (lf 3293521))) (node (node (node (lf 9740061028098481635332) (lf 15435874339) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 876603) (lf 6241787981) (lf 1153052362329948336)) (node (node (lf 29138736029701) (lf 14362173526) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783057) (lf 51132995625029) (lf 140754267586750)) (node (lf 14832607393) (lf 9224227824150620029082) (lf 1576312102422495310) (lf 3326247)) (node (lf 125906229502117) (lf 1859779) (lf 15638257893) (lf 3195235)))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (lf 95668787273862) (lf 118211393167559) (lf 1941613)) (node (node (lf 11611021453) (lf 117659824472116) (lf 11611021453) (lf 11611021453)) (lf 11879686285) (lf 7449747535) (lf 2056403)) (node (lf 5838675991) (lf 12148170899) (lf 1108004270018969750) (lf 3293443)) (node (lf 53330676293649) (lf 12953559221) (lf 6913040483) (lf 3211583))) (node (node (node (lf 13221666949) (lf 125353990062096) (lf 13221666949) (lf 13221666949)) (lf 468400752277356552) (lf 128106595147913) (lf 1648378493627318350)) (node (node (lf 1771031555610981269512) (lf 138551351017536) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 7449468967) (lf 1513262256791076940) (lf 8255135803)) (node (lf 17593863946260) (lf 9002857884217955877012) (lf 6376087579) (lf 3227925)) (node (lf 15100813465) (lf 1581247) (lf 9003074085041039229092) (lf 3293511))) (node (node (node (lf 13355901063) (lf 10201423896) (lf 13355901063) (lf 13355901063)) (lf 8560081976655523119240) (lf 1486246157188972620) (lf 17248936169)) (node (node (lf 3422740499) (lf 1925320) (lf 3422740499) (lf 3422740499)) (lf 35737416622121) (lf 15101206673) (lf 563017030879117372)) (node (lf 155035032051730) (lf 101716906541208) (lf 139103322218715) (lf 3244321)) (node (lf 55528894341157) (lf 141300197728433) (lf 135805189808295) (lf 3244381))) (node (node (node (lf 92919001325703) (lf 98967321215016) (lf 92919001325703) (lf 92919001325703)) (lf 1925293) (lf 5167947789) (lf 1007699)) (node (node (lf 10182836929063844724740) (lf 126458870415456) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 11879686313) (lf 50583239802948) (lf 2105597)) (node (lf 990895282853200020) (lf 68723570860085) (lf 53332689952801) (lf 3260715)) (node (lf 1026915284316102788) (lf 1459212463857246212) (lf 15638257833) (lf 3228009))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1432360c6150d81 0xd0248cc4130ae2 0x7bc19bc3370d26 0x1394287491b8226) (w 0x1b6433f84fe923b 0xeec1de8286923f 0x2486300844a8777 0x103a491c491014d)) (q (w 0x1a3437549258d5e 0x3ec19546eb8dde 0xcea493c3130ddf 0x145a494c39f06aa) (w 0x1a141a7492b8d6a 0x3ec09f492d8bae 0x170434785c6925f 0x171e16c80ba8b83))) (q (q (w 0x1bca498c11f027d 0x143a499c6990d3e 0xc4c1a649358d0e 0x24e636186e4926f) (w 0x146a49dc4e50a01 0x24fe096893d8d6a 0x94e19f82530675 0x25060b2810b02f5)) (q (w 0x250e093812b0035 0x146628c86990a3d 0xb3c1124945883e 0x22ac31488a2928f) (w 0x24140dc88be9293 0x25360d9815a9297 0x253e1ab83551101 0x1ba24a8c59f0ba1)))) (q (q (q (w 0xb6a4a9c6c30e06 0x208c3e249558c9a 0x1f8440b880892af 0x256636186e89013) (w 0x254a4adc3a112a5 0x16524aec3a10d5a 0x25860dc895f8e12 0x1c0436183ab0dd1)) (q (w 0x25961e1828692c7 0x259e46b852711e1 0x259c292852911a9 0x18e212806292cf) (w 0x22da4b4c3bf0ded 0x25ae44088af0c0e 0x16f24b6c60710b5 0x108c28e496f8c52))) (q (q (w 0x212c1a9884e92e3 0x14a445a4973929e 0x1b0c3734975915e 0x1ad4212851e92ef) (w 0x7c448582868a3f 0x864143497983d2 0x25f6380895892f7 0x1d424bfc5ed11f9)) (q (w 0x69c0c647519046 0x260634d833a831b 0xa1a4c1c7470249 0xaf41a5498585fa) (w 0xc241f742bd8582 0x26260d3818e930f 0xcb24c5c4d90b35 0x18a4375498d8626))))) (q (q (q (q (w 0x1c86390874a931f 0x253c44b835910fd 0x1e043f887ca8e97 0xa1a4c8c27908be) (w 0xc241f349938c9a 0x265e212801a932b 0x1ba24ccc64d0ce5 0xfb24cdc6ad0742)) (q (w 0x1e0a4cec1b1077e 0x6523c1c2790e4a 0xeec1f3499f877e 0x16e24d0c3a103d2) (w 0x1ab437449a38d0a 0x1b1c14349a5875a 0x26a61d983d4934f 0x113a4d5c1a702a9))) (q (q (w 0x1d324d6c44d090e 0xa6c143474d8e4a 0x26c631786ea935f 0x139428149b38ad6) (w 0x26de36189a4936b 0x26e645081c9112d 0x22c24cbc3f3132d 0x22d24ddc8e50392)) (q (w 0x19c24dec1bf037a 0x1b142a449bf8c52 0x270e0d881529383 0x9e24e2c6870a05) (w 0x6cc2cc47818f02 0x180410e8262938f 0x272e2b489a49393 0x5ae27a816b0a91)))) (q (q (q (w 0x5724cfc1b9133d 0x250a4e6c1bd021e 0x250a4e7c12d118a 0x108446a49439186) (w 0x24c0aa49d18852 0x12e4032845093a7 0x275e086815c93ab 0xcaa4ecc6cd0d51)) (q (w 0x255c40849db8d0e 0x74c11c49dd88be 0x278636186f293bf 0x1df44f1c81d0e31) (w 0xeac14349e5801a 0x278c3e349e78732 0xca24f1c45f001a 0x20743e349e98626))) (q (q (w 0x27b60cf858a93d7 0x27be0b485630a91 0x16f24f8c31d050d 0xde41e949f38c6a) (w 0x27de189834a93eb 0x27e61cd83af050d 0x1c8a4fdc1f10b7d 0x1a0c2da47238e4a)) (q (w 0xfe42de472589fe 0x76c11c49fd89fe 0x140406b815e93ff 0x57e1bc83ea81af) (w 0x11c2500c4e50a19 0x19e433984ad0c66 0xa843384a0387e6 0x19c431d8a058cf2)))))) (q (q (q (q (q (w 0x28263658286940f 0xeea505c38307ad 0x6ac1f783ed0746 0x283e25c858a941b) (w 0x32508c61f0db1 0x140238cc71b0e32 0x18ea38dc32d0d0e 0x284e33986790916)) (q (w 0x50a50ac1670321 0xe0c36e4a1780e2 0x286e3c1881a9433 0x141250ec47d0db1) (w 0x86c1434a1f81de 0x288e07d898c9443 0x9e2512c3fd11b1 0x1a0419549e593ca))) (q (q (w 0x28641c180fb144f 0x28ae440887f1453 0x289e50c8383144d 0x9e2516c19707c9) (w 0x1a141a5477d8efa 0x140433f86d8945f 0x28ce33e85b49463 0xa1a3e3c7c708bd)) (q (w 0xe5c1434a358722 0x19fc36e4a378752 0x152251dc4ff1473 0xcea51ec6c902d2) (w 0x3ec1964a3f8546 0x290e188833e9483 0x278a522c6370b7d 0x154c27f4a478a9a)))) (q (q (q (w 0x1c54389800c9493 0x1c560b281908e27 0x2822525c11f0a21 0x73c5204a098c3a) (w 0x1b2437e4a4d8396 0x2946038883a949f 0x50a529c3f909fd 0x1b0c37a4a558236)) (q (w 0x29661d9835094af 0xd3a52dc313069d 0x51252ec5110d0e 0x1a0436e4a5f81ee) (w 0x207c3a74a618656 0x298e078813e8e9f 0x652532c305019d 0xf0437e4a67822a))) (q (q (w 0x39e073818e94d3 0x1fa2535c0ef0a01 0x255e2bb845f12ae 0x29a21b9c3730761) (w 0xb4405d4a698d96 0x29b604b815c85a3 0x28d2537c2eb07ad 0x1a142db4a35873a)) (q (w 0x19ca539c32d14e3 0x174253ac6790916 0xeea53bc5110d06 0xe8437383e90c6e) (w 0xa6c19c46378d86 0x29e615086e70d42 0x34253dc0b90325 0x27c0c14a7d8162))))) (q (q (q (q (w 0x2a06329828694ff 0xcda541c4f10a2d 0x19ea542c3ef0536 0x28d22eec6770bba) (w 0xcea543c3a1122e 0xe8c1434a8981de 0x208c3d64a8b8726 0xce2546c7d10f5b)) (q (w 0x9f613e831d03fe 0xfb2547c6830bad 0x13342cd4a9185f2 0x131c2cc459b8aca) (w 0x2a5604689d69527 0x2a5e0ad803302ad 0xdda547ca8f0a21 0xd419b4a9982ce))) (q (q (w 0x1c241f440338066 0x2a762f888da9537 0x2a7e167805d043d 0x26ba550c6290dcd) (w 0x15c2f249af8592 0xd0418e89ae9547 0x6521a0c3ef0676 0x1a9419c4aa5816a)) (q (w 0x1acc2f24aa78d1e 0x1a3c352833c9553 0x180c26c86789557 0x1c8e391800c955b) (w 0x342557c6b30bc5 0x7ec19e4ab1815a 0x167c2e94ab38d5e 0x2ade213844e956b)))) (q (q (q (w 0x175a51fca3f0679 0x282437a4ab98b3e 0x13642fe844e9577 0x2afe1668a08957b) (w 0x2b061d28395050d 0x2af2561c5a30bc1 0x19345044ac5884e 0x11c2563c6fb0dee)) (q (w 0x1a7436485e91196 0x1bda564c6f30c3a 0x27ac3d74acb8766 0x2b1a4f5c40108be) (w 0x1acc3228a6912ca 0xe7418183ee92cb 0x2b3e34e85c4959b 0x282414383c10ded))) (q (q (w 0x1a8430b86e695a3 0xe841f4833b0682 0x1be434a86fa8683 0xe415281fe8df3) (w 0x171e25a85c6854b 0xb4237dc03b1245 0xfcc21942d180b2 0x10c61f984308867)) (q (w 0x10ba2d2c3f70b49 0xfc4207442f87e6 0x248e1f88924881f 0x1032205c3f10815) (w 0x148c4a2440d87e2 0x18ee30b863a924b 0x189a494c10f1251 0x183c31246278c1e))))))) (q (q (q (q (q (q (w 0x85e0e682168c4b 0x190a0f1c1cb03c5 0x184431f46438c22 0x190630886408c7f) (w 0x7922d0c6130b41 0x72c0f341e58396 0x2516356896283cf 0x27324b1c1330a3d)) (q (w 0x20c4e449cd86aa 0x29163558a449393 0x280a53cc3ab14f1 0x1aac31b4a0384fe) (w 0x1c7e38f800c8c6f 0x3238bc7170019 0x1de413c400d8e3a 0x1de63bd82788e3b))) (q (q (w 0x117a13cc77f04f1 0x1f1422f477b8f86 0x1f0e3e4845e8eff 0x117a3e2c7cb08bd) (w 0x1f6c277445f8f9a 0x1f263fc85a089df 0x16823e5c7fd0b41 0x1fec2d047cd8fee)) (q (w 0x16863fa85a08fb7 0x1b023fac8250d81 0x208436047f79052 0x1b0641386c08ff3) (w 0x1dba3cec81f0f39 0x207c3db476f903e 0x1f9e40f87e68f6f 0x1c723fdc81f101d)))) (q (q (q (w 0x207c3bd471d903e 0x13be40f84ee8ef7 0x1cc22d0c81f0b41 0x208c39e47319046) (w 0x1d9641187648e7b 0x20123c9c8230f25 0x208c38b47fd9046 0x1de641187788e2f)) (q (w 0x1f323bfc8230efd 0x208c3fc47cd9046 0x1cae40e872a8ff3 0x1d9a39fc81d0e7d) (w 0x20743b94767903a 0x1ebe40e87ae8ee7 0x1ffa3ddc81d0f75 0x20743e447ff903a))) (q (q (w 0x1da640b87688f93 0x1ec2402c8171029 0x205c3c547b1902e 0x1ef640b87bc8f17) (w 0x323eac8170fa9 0x205c13c400d902e 0x1f0e40b87c284f3 0x1d5a3a1c7f10e85)) (q (w 0x1fc43b047578fe2 0x1ece3f887b28ec3 0x1f5a3dfc7f10f7d 0x1fc43f147d78fe2) (w 0x1fbe3f887ee8fc7 0x1f1238fc7f10e3d 0x1ea43d347c58fe2 0x1db63d4876c8f4f))))) (q (q (q (q (w 0x1dda3acc7a90eb1 0x1ea439647778f52 0x1d163d487448e5b 0x1cd23cdc7a90f35) (w 0x1ea43c747358f52 0x1ea6467801a8f1f 0x6a233c4670035 0xfc400d43f587ea)) (q (w 0x1fc6435801a87e3 0x6a407c8cd0035 0xfdc00d43f387e6 0x118e231801a87ef) (w 0x6a236c46d0035 0x232400d48159106 0x2076460801a902f 0x6a40fc8c30035))) (q (q (w 0x234400d4821915a 0x2096462801a9047 0x6a413c8cb0035 0x231c00d482990a2) (w 0x21ae44c801a90a3 0x11c200dc8350035 0x4c23840198032 0x5e00b84708027)) (q (w 0x1f6a238c1d10f95 0x7442d047cb83a2 0x1f360e887cc8b43 0x29e23e4c1d10f91) (w 0xd4c4d047db8d5a 0x18de3818636906b 0x1712441c1db14e5 0x16ea44cc6e10c3e)))) (q (q (q (w 0x268c19448ad83b6 0x20456248c183b6 0x23162f988d89187 0x231e18b831513c9) (w 0xcf451f803503fd 0x136420384509193 0xc4c19548cb8c06 0x1364304844e919b)) (q (w 0xa3c23e8990919f 0x23462db85b90c1e 0x236a4d0c6450ce5 0x2afa4d1c8d9156a) (w 0xfa437b86f9053a 0x28fe35a83bf07da 0xce2539c1db0651 0x9f418e803d807a))) (q (q (w 0x1f6c164828704fb 0x1f6e1a083ef07d2 0xcdc53cc2a50305 0x16dc33e86d8957f) (w 0x13a427389e2958b 0x29c6538834c95a7 0x1a0c19b81d30b71 0x2b5628284ff01de)) (q (w 0x269a4e2c9c50655 0xa8637586e90542 0x269e105821113c9 0x1f6a56bc6c30ded) (w 0xe323edc3a10d5a 0xcea56cc71d0f22 0xa1a13ec31d04fa 0x34a17bc30105ee)))))) (q (q (q (q (q (w 0x74c152823f00ca 0x45c38c4301844e 0x2b762b5818095b7 0x50256fc20f0ba5) (w 0x207a570c23d0692 0x3740b04ae38216 0x504117835081bb 0x2b9e1078ab495cb)) (q (w 0x1b1c574c31d1531 0x8f2575c3eb05ee 0x278a576c1430692 0xc644f249e3822e) (w 0x2bc61df83ea95df 0x2bce0e681cb0471 0x77410680f313c9 0x8fc11e8ae103ae))) (q (q (w 0x1b1427889ee95c3 0x13cc09880ec93df 0x3b60858165063e 0x20fa57ac09d102e) (w 0x108c2f44af7836a 0x140409b834c95f3 0x2bf623e850495f7 0x3e4079811b0e45)) (q (w 0x4fa57fc1450286 0x1c8a580c11701e6 0x2c0457f806f00d2 0x2c1618d834c9607) (w 0x5841b74b07822e 0x2c2e2a684fe9613 0xecc586c6b515ad 0x2c461d986f8961f)))) (q (q (q (w 0x1a22589c6870699 0x2b40ca4b158b52 0x2c661df8b0c962f 0x7741ff4b1b8e06) (w 0x2b6258ec5b50b6e 0x83c2eb4b1f8532 0x2c8e24986e89643 0x4c00b80191041)) (q (w 0x2c9e04e80d2964b 0xd3c594c13b0475 0x2cae0e681cf0396 0x2bba596c20d069d) (w 0xd441a680f9041a 0x34a572cb0715ca 0x2b5a044c09d0112 0x1f45584b2f8e06))) (q (q (w 0x2cce2a585009663 0x1c0c5784b358dda 0x2ce604f80ca966f 0x1bc07c83fd005d) (w 0x16dc43a4b3b83ba 0x2b6a59ec1cb03a2 0x2cfe1a78adb8236 0xd1418d81050281)) (q (w 0x1cfc11d81dd167e 0x2d062aa858a967f 0x183c30a86db1229 0x2d163c883889687) (w 0x2d261b48b478e3a 0x83407c80f30e31 0x1af41a785010efa 0x2d1a5a5c6810cfe))))) (q (q (q (q (w 0x2b945a586dd06ca 0x7d424982ae95cb 0xa1c00981130306 0x5a40b3881715ea) (w 0x64405680b30162 0x2bd6076890b032a 0xd2a5a3c0ad1045 0x8cc114877d167e)) (q (w 0x1a0433e86bd0b6e 0xee413c87a29697 0x18545a44b4d86ca 0x1b625a4c6e10db2) (w 0x1aec4ab4b4f8c2a 0x1bc1ff4b518dba 0x1a225a9c23f0b76 0x1af436e4b558632))) (q (q (w 0x2d6635a86fc96af 0x187c5adc70312ed 0x20825aec3ad0d5a 0x137404480ed1662) (w 0xb745ae8b5f9066 0x2d760cd819d032e 0x8ec0e6804d0e25 0x3e407985b30286)) (q (w 0x130428084ff00e2 0x202c3bd87d709ce 0x11e424e86271006 0x2d86307858b0b0e) (w 0x13740448b311045 0x2d745b1c84701da 0xa3c5b081970336 0x19fc57d4b5d85ba)))) (q (q (q (w 0xeb459b4afb8d02 0x65c5af819716cb 0x2cda5afc19b033a 0x2c3259bc3ad0356) (w 0x2d9e5ad86310776 0x1f6259bc2dd166d 0x2c0c22f4b699606 0x2da426082eb1176)) (q (w 0x2db61b0833696d7 0x1a40a1804d0475 0x1e041a4836e96df 0xb840a1823b071e) (w 0x130403882eb05ce 0x1c8c38f87970fb2 0x16dc3428b6f001a 0x3bc0798b6d03a6))) (q (q (w 0x139c29f853d0a02 0xeb459b8b6b08ba 0x2cf41138323026a 0x2d7439283fd07f6) (w 0x2d7c2c58587093a 0x2da4260453f85ba 0x65c0cd8b62966f 0x1c1c0d58af096bf)) (q (w 0x2cda5b4c39f16c7 0x2da445f8b3785d6 0x2d7c2c58587093a 0x2cf439283fb0a7e) (w 0x1e1a29fc2dd16ba 0x2d7617786270ffa 0x23840ce8b1b115d 0x1dec401862696d7)))))))) (q (q (q (q (q (q (q (w 0x2d861478b6096e3 0xfec58d8b37115d 0x2cf42c58587093a 0x2dac4708b610e4a) (w 0x1bc11d453f8a7e 0xbbc1ff82b3166f 0x2034405878f0f66 0xa3c2d9847d0c4e)) (q (w 0x2d863078b708f1f 0x2dae31883bb07d5 0x2d925b8c19d1161 0x674458819705ba) (w 0x2dce1478b6096cb 0x1e12578c70715e1 0x16ea5bac2ef0e3a 0xe7c5784b778056))) (q (q (w 0x6745b288bf16f3 0x2d9629f82dd032e 0x2dee260877b0f9d 0x16ec34282290695) (w 0xa3c3134b7d8b6a 0xffc39187b496ff 0x4125c1c02b1703 0x27825c2c7130e76)) (q (w 0x2e263228b878dfe 0x2e2e0a1822f069d 0x16ec5c6c02b0289 0x46c38b81dd00de) (w 0x2c743428b8b022e 0x1eb43fe8b7f167a 0x15da5c7c4c10fa2 0x46c5c8c7170fd2)))) (q (q (q (w 0x1a140ee8b8b022e 0x11e42da85bb167a 0x12745c7845508ea 0x2e5617588b09727) (w 0x162c29f8b1b1726 0x290a5b2cb650b0e 0x184c2db4a4383a6 0x2e5e37f8b0c9727)) (q (w 0x2e6630c82d313cd 0x18f43228ae71171 0x2e6e37f86b513c2 0x14fe29f8b6511dd) (w 0x2d9615a82b306a1 0xacc1774ae595ca 0x16cc38b823b0f0e 0x45c08d850507fa))) (q (q (w 0xa3c572813b026e 0x2bec15a8b4895cb 0x2bee37086d9051a 0x2cac57d860f15c9) (w 0x2b960cd819d0646 0x4dc08d802f0e31 0x2642d485ab0276 0xd9c3988689069a)) (q (w 0x2dd458387870f12 0x2661478b4d05de 0x46c00681dd0475 0x2c1c1a887970276) (w 0x9c415a82b30712 0x2d4435d853b0132 0x2cac147862112ae 0x2bee15a834a8e63))))) (q (q (q (q (w 0xa343408b4b0452 0x2d2e37086d9158a 0x2645a68b0709dd 0x2dd43c286bd0dba) (w 0x266310828f05de 0x7741c487190f29 0x46c340823b0dba 0x2c1c1a8834b0276)) (q (w 0x13be13882b50566 0xa3c39884590132 0x2d3a398cb2b1696 0x2b943984b4b8c1e) (w 0x2d2c191819d0336 0x7340e5823a8e63 0x1b6431084c0969f 0x2dd43c686bd0fae))) (q (q (w 0x12745cecb4b05de 0x2e8614686e0973f 0x1f542604ba38c46 0x2e965a883890f2e) (w 0x2e9e2c5849d1696 0x2ea631083fb0e49 0x2e8c5cf8271174d 0x13025cfcba90b16)) (q (w 0xbbc3c68ba78fae 0x12745d18b9f04de 0x1e025cfcba90b16 0x2d441be8ba7974e) (w 0x2d5a5d5c49d1696 0x2eac2c54b5786fa 0x2eb62fe86749757 0x190c2ea88770c8a)))) (q (q (q (w 0x1f3c3db87fb0832 0x2cf430f84c110da 0x2eac0e6800903a2 0x2e8c16e8b9f05be) (w 0x2ea42c5849d0972 0x8ec1a386888bab 0x139c27f85b30b52 0x2d3c4ab8b490d76)) (q (w 0x1c417582e10286 0x2e8c5a58ba90baa 0x2e722eac58b093a 0x1fee2c5849d1746) (w 0x2e925cec7930711 0x162c24e8b4b0646 0x11d451986d8973f 0x9c45cf4ba58c42))) (q (q (w 0x162c5d28ba30ff6 0x1ecc3c647fb8e62 0x9bc2dc82ef07fe 0x1fec00281cb03a2) (w 0x1cc42c58ba51746 0x12745a58ba68ff7 0x2e7e5ab858b174a 0xffc546ca8d0981)) (q (w 0x140e581d10b72 0x2e8c3fd82df173e 0x1cc42c58ba5093a 0x2e7e1bc8b628ff7) (w 0x2d425d3c6bd0dba 0x2e9c38e87910712 0x2d3c5ca8b4b0646 0x1fec03882eb05c2)))))) (q (q (q (q (q (w 0x162c24e85d5174a 0x2e8c16e83230e62 0x74c5b647318a7e 0x130422c80988ff7) (w 0xbbc5a4878d0fae 0x13ba04ccba31696 0x66c0ce80991746 0x160c5728b2b174a)) (q (w 0xc8c29f87310b0e 0x13be02785d68133 0x14fe15c82b31569 0xc6438b811b1715) (w 0x1cc61778b750f0e 0x5123c6cb9b117d 0x16da572c06f01f2 0xfec5694b2b8b3e))) (q (q (w 0x2d9a5cac5010a0a 0x21f443486ad0742 0x129c2e84b6790f6 0x2dfc5be4b9b8942) (w 0x20345bf8b1c9747 0x2e9e0ee87230f6a 0x2e9c2db878f0b71 0xd441a5811b0d0a)) (q (w 0x1e3e15a82b3160e 0x1c8c5c1880d1745 0x2c1c11981dd028a 0x2e360378b8c9747) (w 0x5140a180d50e45 0x13ba5d3c23303ba 0xee453844ef809a 0xbbc135828f0516)))) (q (q (q (w 0x29c65b287a10f12 0x16da5b4cb691161 0x11d41ff4bab96fe 0x2ec61d9834a975f) (w 0x19e25d9c36d0771 0x167c2da4bb58c8a 0x2dde0ee8b76976f 0x20343898ba7166d)) (q (w 0x11542604b379006 0x12045b04ba788b2 0x2ee646885b704d6 0x2eee23d84810b75) (w 0x1f845dec0f30ab9 0x1f0e3e387c30e32 0x1c5a5aec28f16b9 0x2f0608d8bbf822e))) (q (q (w 0x184c5c689e31715 0x2cf42db85bb0d0a 0x278e5b78bbb16e6 0x2c7658e84fd0b69) (w 0x1baa5e1c6310775 0x1a843744b6b96d6 0x2f1635683a1067e 0x20325e3c48116e5)) (q (w 0x2f263078b7f0f06 0x3025e5c54d0209 0x203425487350136 0x12045bf8b7316ba) (w 0x257445d47358a6a 0x1ccc04d4bcd922a 0x46c39887190182 0x2f340a1814501aa))))) (q (q (q (q (w 0x8cc0ee828b0a96 0x152c5e689570952 0x2f3e2be85350af6 0x41439d87e70aed) (w 0x35429a84530aa6 0x50c0a28bcf020b 0xc8c0ee857d0466 0x13f434285b4979f)) (q (w 0x2cdc5bf8ba30696 0x51406a82290236 0x2f3c15a82330286 0x7740a18145020a) (w 0x4162be83230466 0x3025d1c53512ad 0x1cd639a8b5d004a 0x1cd25e7c4fd1705))) (q (q (w 0x12a45e785bb051e 0x50c0a280d51746 0x2efc3c347359776 0xee41a54bd185de) (w 0x9ac08b87190f42 0x16dc3428b8b17a2 0x1bc038822f16ba 0x15ec2a58bcd0e6a)) (q (w 0x4145dd857d16de 0x1a1459b8baa8e6b 0xad4159834b160e 0x4145b78bbb0e6a) (w 0x1bfc5b341058afa 0xdba082c10510fa 0x14e429b8319167e 0x1e4c3bf838f0a9a)))) (q (q (q (w 0x2dd417787870f12 0x66c2a58bcd0646 0x1cd611482330516 0x2c1c08d8a470f1d) (w 0x2f3439a82b516ca 0x1cd60ee819b0a96 0xc643c38bc1069d 0x12aa3c7cb7505de)) (q (w 0xae439a841d883a 0x1c8c3e0853f056e 0x2d9408d82b5160e 0x66c14582290f1e) (w 0x7742c0854b179a 0x11ec2408b7c8957 0x7743c782b50956 0x152c5e6828b0452))) (q (q (w 0x13f41ff44ab8336 0x8bc3d7814116ee 0xffa39ac34f14e2 0x1c8c3e387b50a9a) (w 0x2cec5b44a478e32 0x45c08d8a47004e 0x152c5e682dd0e6a 0x1a142dd8bbb0336)) (q (w 0x1c1c45f40278b6e 0x2f1c01347358dfe 0x9e16e8b690a9a 0x291e1a7822f0281) (w 0x1f0405486410839 0x1c6439187391026 0x1a1452381170236 0x16dc59583fd09fa))))))) (q (q (q (q (q (q (w 0x2a65dd8b5d0b76 0x2a41598b2916c9 0x16042558b69004e 0x26408282dd0336) (w 0x2a624085b4804f 0x2f2c22f85531709 0x46c391800d0e82 0x4160a18145022e)) (q (w 0x244c255c6450df1 0x1be431e8ae68c83 0x2f14523c3bf0c82 0x8cc0a280ef0f1a) (w 0x29c639a854b03a6 0xffc3d787df0ab9 0x2f3c2dc4b2989fa 0x2e2c09f86850636))) (q (q (w 0xe3a59dcbbb16de 0x2f24406836f0f36 0x14e429b828f16fe 0x2eec08289e316ee) (w 0xd1c1a482b3028a 0x16ea082cb3b0476 0x1c644038b7f179e 0x2cec08b8bbb16de)) (q (w 0x20242ae4539828a 0x14e45728b7716fe 0xc8c0a2810508b2 0x4165dd854b179a) (w 0xad41dc826b0e61 0x2dfc2db86850696 0x8bc0068b370f46 0x45c082806f00e2)))) (q (q (q (w 0x29c45b78bbb1676 0x2642a58bcd004e 0x21f44ae8868804f 0x9e04c854b004e) (w 0x4162fe84dd0ce9 0x17f429cc4230bc1 0x167c27747318c8a 0x1dfc3098b1c9013)) (q (w 0x1eb43fe8bcb16fe 0x1cf626087d10e7a 0x14d45d186131771 0x2dfc2dd49e39776) (w 0x1f443d687fd07fe 0x162439e84c101e6 0x1bc09f8bbb13c6 0x1f8c5de43ff8286))) (q (q (w 0x16ec5bf880b166e 0x8bc1ff84591652 0x2dbc0a1813f00de 0x137422543ff9776) (w 0x1ff65cb89148e7b 0xf441d983b50efa 0x3bc38c833706f2 0x50c0a281170236)) (q (w 0xb7c0e9823303ba 0x13f40a249e385ca 0xed41a5822f1702 0x16dc34286130f02) (w 0x1c7c4068b7f0b76 0x2eec17282df0e46 0x14d45c7858894e3 0x202c3f1855d08b2))))) (q (q (q (q (w 0x2b945c685bb16fe 0x2eec1ff811714e2 0x4d41b089e316de 0xf1404c82270646) (w 0x9c16f82eb033a 0x1b0c30f86e4804f 0x21f459e86ad0dfe 0x9e04c854b004e)) (q (w 0x2d0a1ffc60f1725 0x1e3c3c38277173a 0x107422f478f85de 0x2c1c08d87230f82) (w 0xae415b8b650a7e 0x15f43c78273056a 0x1b3c191819b0b02 0x1554437854f0aae))) (q (q (w 0xade0ee82290516 0x107636885ab0d11 0x2e122c0ca330db5 0x50c0a280d50236) (w 0x21bc19182b70b57 0xade0ee82330aaa 0x77415b819d0b55 0x155443783230466)) (q (w 0x16ae06a8b84856f 0xd2a3c7c04107e1 0x1e041178685076a 0x2e0438f81450b72) (w 0xb9416f83ff0b56 0x1b5c1e849e3822e 0x2e3411d85bb0692 0x2dbc59d89e300de)))) (q (q (q (w 0x21bc2ab8323033a 0x26401382b70aaa 0x155416e8b68856f 0x9e04c8027056e) (w 0x266013855511cd 0x1a2215bc0ef067d 0x5143e589e389f2 0xd2c1b4822f041e)) (q (w 0x1e041da831907a2 0x2952519c2e505be 0x1c7c5194a5580d2 0x28ce5728b0114aa) (w 0xeb45198953116d 0x152c43a890911ce 0x2baa519c90d0d5a 0xeb438686eb1786))) (q (q (w 0x6740cd88b7107e 0x2644868a33032e 0x266013890b0a96 0x1402519c0290475) (w 0x2dba538c0f301c2 0x1df438f876703ce 0x139c2bb4aeb8f02 0xda410784710d12)) (q (w 0xed418c83d10696 0x2c045818aeb0fe6 0x162c24e88e715ca 0x67416f82e50b0e) (w 0x2c7643a89090646 0x4c00c8017102d 0x2cee01388e6966f 0x12f435e86250db1)))))) (q (q (q (q (q (w 0x2e82575c2ef15d6 0x2bdc5784b3f851e 0xb7415882e1146a 0x2cfc5754b5d9216) (w 0x2bac58d890c95d7 0x22dc484832316ba 0x1e1c581880d0b16 0x295443a8b010e2e)) (q (w 0x65c5bc4aeb95ca 0x2c7445b8b3b15d6 0x9e16e80270132 0x8fa04cc6450df9) (w 0x1622575c1dd00de 0x162258ec535174e 0x157422984770aee 0x1f9c3ea87e3163a))) (q (q (w 0xe343c887970f32 0x45c115834e8abb 0x1eac38f8b530636 0x2bac579871d0f02) (w 0x155c36b838511d6 0x1f4458e8b288fc7 0x2d4c1a487ad027e 0xa6411c85bb1776)) (q (w 0x1f8c2ae8aeb03ae 0x295457683b700e2 0xf5c1ea83650646 0xd2427e813e8abb) (w 0x75c14c82390b76 0x29540068797071a 0x2bac2ae85551602 0xf5c1ea8af306ca)))) (q (q (q (w 0x16aa2aec0270646 0x8f40a18145009a 0x1ab447745ab95e6 0x1ad432285e68fc7) (w 0x112c248840e963b 0x17f421181830112 0x23a40e084dd061a 0xd3c10788d31072)) (q (w 0x4fc0778b850636 0x2ca61cf8a550646 0x1f1c40f8499002d 0x20e40b4809d0142) (w 0x5fc0c188ed11d6 0x2cee07681ab073e 0x207c26e830d1561 0x2cec08988d31072))) (q (q (w 0x45c38c81ab01da 0x1945798a551652 0x2bac2d588b100e2 0x155c2a7854b0646) (w 0x2ca64a988e09563 0x22c43f1895b11dd 0x15742a580271562 0x22fc39a89b692b7)) (q (w 0x8fc07787fa936f 0x152c4db47fb828a 0xa1c05788229563 0x2be48b831d063e) (w 0x2bc19f810b168d 0xc0406880d3013e 0x70426e830d0112 0x1c4032839f108e))))) (q (q (q (q (w 0x2be1cf8b2912a6 0x22406880ed168d 0x211c0e084dd061a 0x1c405786ad11c2) (w 0xdbc3be40af80ca 0x189c2da867d0c26 0x81c1a38161071e 0x8fc11e84fd03ae)) (q (w 0x2bc5768143028a 0x1c643aa8797100e 0x2c045798ab1001a 0x154c2a68a5515ca) (w 0xc8c2ae895b0aaa 0x2d8a057c54b004e 0x70641c8161861a 0x66c5b88301873e))) (q (q (w 0x29e45b6455d815e 0x103c336844a92b7 0x34416380a10542 0x109426e8063019a) (w 0x2084056813300fa 0x1ab41d6895b0226 0x20cc45f88af01da 0x6740cb8135117a)) (q (w 0xc345b540638336 0x238446f88370e1a 0x211c1868b5e8543 0xa844a9895b8336) (w 0x1ab40cb819b073e 0x18c1cf82a112b6 0x65c0cd855d0aaa 0x18e113854b015e)))) (q (q (q (w 0x2be11381350ff5 0x1f4a150c8bd1649 0x2e5426080f30e32 0x2d422aec06900e2) (w 0x2d2c2ae80af06f2 0x1f4e24e8ae51752 0x1fee23a84790e49 0x1f441eb87930719)) (q (w 0x130413b826d1176 0x22fa136c0710aba 0x2bc1bc83d7075a 0x1fec572832304da) (w 0x162c2c3849d0fa6 0x16cc36c426d95e6 0x2b4c3e384ff0a7a 0x8f4538804d0e32))) (q (q (w 0x2d2c2ae8143047e 0xd322aec49d15ca 0x1e541c487d386ca 0x1b6436e87190532) (w 0x1404343867f09d2 0xc8c034813d0276 0x29c6575886912b7 0x256e575819d12b5)) (q (w 0x4dc1a6836515c1 0x13fc2828a3b0d0e 0x2d2c1038b490b66 0x4de11f81d7047a) (w 0xedc3bc495b92b6 0xf5c1ea8b57070a 0x9c4588b4b15e6 0x12745d284c10fa2))))))))) (q (q (q (q (q (q (q (q (w 0x1c4031858b0b0e 0x2ac657683d494f3 0x29e60138a791162 0x2a365d784751519) (w 0xffc2dd82bb163d 0x2b861b28af30472 0x1f9c3ea8ba70aed 0x75c1c687910f2e)) (q (w 0x2a341b2849d15c2 0xf541bc80af00e2 0x1274575832307ae 0x9c458858b0b0e) (w 0x15da057ca7900c6 0x2c1a3eac6dd0d76 0x188c1c4871706ca 0x1e4c5758af3158a))) (q (q (w 0xd945df835094f3 0x29e40eb822b0712 0xf145758af30646 0x1f9c3ea879300d2) (w 0x1c426087d10f9e 0x162c5d28587093a 0x1e4c19185aa8f27 0x2c3432045ab95d6)) (q (w 0xd3434483b30b3e 0x14f409f873501b2 0x1c5c3bf8bbf0a76 0x1e4e24e84c10fa2) (w 0x8ac1a781171721 0x11e42da85bb0d0a 0x1a4579879308aa 0x2bac24e8071151a)))) (q (q (q (w 0x183c30985b48f27 0x1f3c1e287928f9f 0x2bac24e8071151a 0x1f461d088ee8f27) (w 0x1a841e2873512d1 0x3bc3f1833f0d36 0x1f4411f81d3028a 0x162c2c385ab0f26)) (q (w 0x2be0318027015e 0x25da2d5c64b13c1 0x1ab41d587938c62 0x2ac04d80be8757) (w 0x8fc11e81d7040e 0x130439b872f00e2 0x2c043ec87170e26 0x12745728b0314aa))) (q (q (w 0x2bcc2c585870ff6 0x2be0578063004e 0x4da05fcb19148d 0xc8c3c688b114e2) (w 0x18c013819d10d2 0x66c1804137815e 0x674031832312b6 0x9c5798137015e)) (q (w 0x18c39a80be80c7 0x18e09b80af033a 0x2be05984cb019d 0x2bd40448133102d) (w 0x1bf205fc1a901da 0xbec5048ac70cca 0x1c441f80bf060a 0x15542c584b91562))))) (q (q (q (q (w 0xf5c1ea83b306f2 0x256205fc6b5033a 0xc0635681378dfe 0xfca05fc0bf11cd) (w 0x2e5c48646658032 0xf541d988d9017e 0x18c45b8027033a 0x11d423c891e804f)) (q (w 0x2b1c18183ea80c7 0x2fe38383bf0356 0x1f4635a878d873e 0x1f563e2880b0c49) (w 0x13740448b31102d 0x9e3e880268fc7 0x1f4637e8a9f0a41 0x161a3f3c38513c9))) (q (q (w 0x1a8c3e847fb8aaa 0x2c7432285e10d3a 0x108c2f586b7044e 0x17cc46285f1120e) (w 0x6a43f14027804e 0x1f8e00b821e8fa3 0x25661f58bc30cf5 0xf524adc6bb0db9)) (q (w 0x204c32182df0586 0x2ae425184190f76 0x23d452a820f15ce 0x279a523c5f30d66) (w 0xc0437f89e10c9a 0xb7c172878094e3 0xc061d6830094f3 0x23ea546c55511f6)))) (q (q (q (w 0x9b42c385d514e2 0x23e41918a47151a 0x238c47985f31166 0x2b9c47a4a71804e) (w 0x278431e86451563 0xeaa570c6ff0be6 0x2b8447d4aed8dfe 0x238c13685d5148e)) (q (w 0x29c42a585870646 0x9c47985f31166 0x152c54688e284db 0xc8c2ea88e2948f) (w 0x23cc52385f30b0e 0x17542ae88e28bab 0x21c42c3858b174a 0x15764798a470be6))) (q (q (w 0x1be4359863d1561 0x20922eac5f315c2 0x23e400c8013002e 0xeac1dd85d4948f) (w 0x157447d88f90e0e 0x9b6013826d11e6 0x22cc41d839f02c1 0x9c136819d0336)) (q (w 0x9b65ab8990804f 0x191429086a30bc1 0x146a2aec5fd0846 0x1fcc2bb45d58a62) (w 0x2a3634e86fc94e3 0x2c742ae85e1153e 0x2ac621186b70c8a 0x2b1a570c4e709fd)))))) (q (q (q (q (q (w 0x1b7a57ac7070776 0xa2c14685b70cfa 0xeec55d4b03851e 0x2aee383830305f2) (w 0x2ac258cc3bf0df1 0x6d41f54ab18bfa 0x6d44ac4b1f861a 0x2566386830d09ba)) (q (w 0x17bc57384a30bad 0x29d2592c20f0b3e 0x2aec594c5fd0c8a 0x1062598c7070c8a) (w 0x1b1c3734b3b8f82 0x2d262d786d8968f 0x2b425a9c49d0b0d 0xeac58689e105ae))) (q (q (w 0x2d7e32485e696bb 0xa1c4f386310dcd 0x2da600b878e96cf 0x2dae379869d0bc1) (w 0x2c2a5b7c3c3158d 0x12c437e4b0b89ce 0x2de625e858a96e3 0x2df618182f9050d)) (q (w 0x2e0630c861d0de5 0xcf21d5c3ab0775 0x2df41f34b8b8d42 0x2e3e2088520971b) (w 0x10943324b91822a 0x10142284665883e 0x2e7635c86d89727 0xf5a5d0c6bb0db1)))) (q (q (q (w 0x103c2264ba3870a 0xb4c10f4ba7935a 0x16925d5c5e50bc2 0xdc22345a58c36) (w 0x103c2234baf889e 0x2ef61bc86e09773 0x8e201ec03d0675 0x10625dfc1d3041e)) (q (w 0x13cc1fa4bc18f76 0x2f1620784489787 0x282414383c10de9 0x281a5e5c30505f6) (w 0xf0c37a4bcf8c96 0x2f2c33c4bd18c9a 0x2f4e18f833e9797 0x221a13ec27d1719))) (q (q (w 0x14ec1364b8d8aaa 0xf54369853f0d12 0x1a8437e83b307a2 0x9b6311859f0622) (w 0x2e8a5eac49d12ad 0x91433a4b039606 0x2f5e2118645163a 0x103c155803f067d)) (q (w 0x112c33a848f0c76 0x4fc1bc82b697b3 0x1bf408a83b307a2 0x2f6e32286b50aba) (w 0xd3a5eecb6507a9 0x190a5efc1cd039e 0x14fc1ea4a1b9436 0x9b415b4be1876e))))) (q (q (q (q (w 0x2d4436c850106f2 0x234c4ab86bb0a76 0x127443688af11b6 0x2d2c2c58587174a) (w 0x197c2ff82550d6a 0x9b609a83610bd6 0x29a417f82f5050d 0x2f042e842b78cea)) (q (w 0x84c10a859f0efa 0x18f432289a311b6 0x1aec36c861f056e 0x22bc4ab8b0316ae) (w 0x2e9424e886d11be 0x2d2c2c585870972 0x9b409a83610d6a 0x1b6430f82b69347))) (q (q (w 0x234a5e0c8df0d76 0x12745e0895700c6 0x19142c585870972 0x268c46e85ed11b6) (w 0x4d41b086b504da 0x74c12f426d91b2 0x2e6e5cd85889347 0x9b45f1c55511a5)) (q (w 0x2f9632282b684db 0x112a5ebc60917ad 0x94c35484510a2a 0x3bc37886890622) (w 0x140415b83f90b52 0x169448888e915c2 0x1b641bc861f17ae 0x255c35d853b16a2)))) (q (q (q (w 0x12e45a586090d6a 0x14562c58ba50b0e 0x174455a80510831 0x1f0440d85a58c86) (w 0x14ec34481cf0f06 0x167c5f089570d76 0x1aa65818b571696 0x90c34e86a517b5)) (q (w 0x108c3228b1d0bc2 0x241a378c6090d6a 0x1aa228ac6f10a2a 0x1ecc40546a9974a) (w 0xac5edc6250802 0x1b64280838517cf 0x1aec29d8ae116a2 0x2fa6473806312ae))) (q (q (w 0x162c5a585150d52 0x2d2457045158b0e 0x23a403189570d76 0x2f9a5a4cb4b120e) (w 0x1b745f3c5010532 0x1aec29d8ae10db2 0x17b4473806312ae 0x14545a4cb4b1692)) (q (w 0x14562c585870de2 0xcfc22581ef132d 0x140418880ef04a6 0x14459d4beb8d12) (w 0x2f842e88ab50f06 0xde45f54bed8b3e 0x2fb45f08a1a97df 0x18841fd891e9437))))))) (q (q (q (q (q (q (w 0x19c035871897db 0x117c3e38b7b15fe 0x1a945ec40679602 0x178433482430496) (w 0x108c3228bd7163a 0x2fba125c6090d6a 0x14ec1fc8b5101da 0x22c40338ae10d76)) (q (w 0x162c25c88bb10d2 0x167c5d280678b0e 0x12e412588b90bda 0x182428a88b70b16) (w 0x92e09a836104da 0xd2a28acb530b15 0xd3a334c3b70426 0x1c7c56d8aff842a))) (q (q (w 0x92a580c7810efa 0x85420c424b8a2a 0x1ee42d24b538ba2 0x17b43e2877f1032) (w 0x126c2e845a58b3e 0x169424fcb9b093e 0x23a42f6859f17c2 0x239c47586f10b4b)) (q (w 0x15542ab854f1162 0x4d41b0826d0496 0x9b62ff8be48497 0x34c056809d1041) (w 0x21c41045d181a2 0x137445746f180f6 0x3b418586f10ba2 0x6740cd88811066)))) (q (q (q (w 0x92e013824b032e 0x1aa25cdc0271109 0x161c558888f1692 0x9c44685150b16) (w 0x2e360138b9b171a 0x17fc3228bc117a9 0x2e6e5d28b4b0972 0x2e6c4368a1b11b5)) (q (w 0x2d5c5a586b51606 0x234a50dc5870b16 0x19145e0895717da 0x286c2f585ed11b6) (w 0x2d2c2c585870972 0x286e46c86b50a2a 0x286a581c1d30679 0x191433a4a1b97c6))) (q (q (w 0x28dc5444b9b8bfe 0x86c352861b027e 0x157458e85e1022a 0x182435a84230c8a) (w 0x2f5617483d69783 0x13fc2d483f917d5 0x14ec1bc88e90db2 0x255c5a880ed0d76)) (q (w 0x12e45a58ba50d52 0x2d245f485870b16 0x2d2c2c585871782 0x2b8a354c6090a2a) (w 0x1a9451b833b1236 0x2c742f0821b043a 0x182435a84230c8a 0x239c47585a511da))))) (q (q (q (q (w 0x1aa42aa85570a9e 0xcec08583f68b4b 0x8743528a371236 0x191458e85e10436) (w 0x1aa630486b50846 0x92c5c685a51435 0x286e14a81e28b4b 0x19a58ec1ef04c9)) (q (w 0x167c2aa8ba90a2a 0x1aa445c88b10bda 0x220430488bd116e 0x92c2d288af004e) (w 0x7bc4bd846c80cf 0x99453482a103d2 0x198c26b84cb04c6 0xc2c37885d10cd6))) (q (q (w 0x220445e883301da 0x19c0cb819d0336 0x19e35a80270496 0x92e32285fd0bc1) (w 0x14122d2c6b50e61 0x174a2e8c3fd01f2 0x1ae433e86fd0c7a 0xe0c36d46638dba)) (q (w 0x1aa625884308cd7 0x1662378c10f0675 0xb5405d47318986 0x5724bdc191031e) (w 0x2a125a4c08d0222 0x2a1638483bb073a 0x25da1a0c6ad0681 0x18a43724b51854e)))) (q (q (q (w 0x1acc3228aba971b 0x1494096851a9783 0x2a8e02a8aa297af 0x16d25ecc62b0cf5) (w 0x295a5f1c59f0c3e 0x2140ae4be58e06 0x2fae04083f497d3 0x56a5f7c0851029)) (q (w 0x2fc603c81af0256 0x2fce56683bb07d1 0x170a5fac6af0675 0x12e42254bf79556) (w 0x1c4c3d5840097f3 0x2ff608a891c97f7 0x6525ffc09f01a5 0x7dc2df4c018176))) (q (q (w 0x168c2df4c038c5a 0x4340428152980b 0x30260858814980f 0x2a2a605c0fb0a01) (w 0xefc1f486f9059a 0x221a506ca0d0356 0x136433d4c0d923a 0x2ace0898ab2981f)) (q (w 0x161a604c1131811 0xf5a608c54f0ade 0x2bba609c385167e 0xd441a68b070426) (w 0x305626c859895df 0x14ec2804c178a46 0x73c1a5453b8a6a 0x22c4eb4c19839a)))))) (q (q (q (q (q (w 0xcec18f878e93af 0x67409f478f866e 0x307632686f89837 0x307e37c82d90329) (w 0x308626c85230b21 0x1b92611c2790fe9 0x7c419f4c258dfe 0x30a626f8596984f)) (q (w 0x30ae32884210bc1 0x19143794c2d8d66 0xda45aa4c2f8d66 0x30ce35b85389863) (w 0x1be2136c6b304d9 0x168c5d54c358c96 0x1baa61bc6b70846 0xc244ce4c39874e))) (q (q (w 0x30f604b81589877 0x2eaa4b8c6b712e1 0x2ebc5dc4c3f8bf2 0x310635c86889773) (w 0x25f2621c7050b2d 0x25f2622c3ad0ad2 0xc40aa4c47875a 0x2f42624c10d0306)) (q (w 0x6bc4e94c4b8d86 0x313e1e18194989b 0x31460d7809102a5 0x165a629c2eb07a9) (w 0x6dc2cc4c55838a 0x145c02f851a98af 0x10ae215851898b3 0x16fa62dc383124d)))) (q (q (q (w 0x17428e4c5d8c52 0x3186185867898bf 0x562631c6810699 0x1a221f1c15507c6) (w 0xeec1f24c658626 0x2e363558b8c98cf 0x313e0d9812b189d 0x31a634a869f18b1)) (q (w 0x31ae38781c90b29 0x14a428fc12f0a3d 0x31be08a819098db 0x24e2638c1f10679) (w 0x51249cc6ab0c52 0x18a45a34c7380e2 0x31d61648676968f 0x232a215c12f0855))) (q (q (w 0x168c2e148cb811a 0x2a863558aa098ef 0x1be263cc6c90a91 0x2342244c7b895e) (w 0x1adc21185e698fb 0x32062788c5898ff 0x25c2641c3830651 0x2840694c8589e6)) (q (w 0xeb45504c8789ae 0x152c1804c898d86 0x323626286789917 0x312a647c73f0f29) (w 0x324635a8c4b8dfe 0x162a5aec6ff16b9 0x17024eac14513aa 0x193c3394c9383a6))))) (q (q (q (q (w 0x3256113860a8c9f 0x13fa64bc64b0cf1 0x13c428d4c998aaa 0x327626c84509937) (w 0xf3a64fc08102b5 0x1c2c4c74ca18766 0x1b0c3148c249947 0xafc3214c258d56)) (q (w 0x329e04b8450994b 0x1bb2654c4f31279 0x42419e4cab8a96 0x56a656c6af03e2) (w 0xe0c1e84caf812e 0x32ce07d89309963 0x1c1423084c7179d 0x2f3e49a834e88c3))) (q (q (w 0x5c0098019103d 0xf045744cb591da 0xa1c5048a3715d3 0x2f0a65bc30505f6) (w 0x1adc28c851b085a 0xed406a89e49787 0x32e61a58669069e 0x32ee0f8831d0671)) (q (w 0x19ca4c2c2f11309 0x1bac4fc864905ea 0x86c17a8262997b 0x33062728510997f) (w 0x179a661c6b30bc1 0x331632285e78d66 0x9820fec04103f9 0x279c19a8265058e)))) (q (q (q (w 0x331e0dc8af0866b 0x332638481b9147d 0x332e07a80fd0e45 0x20a2666c5551475) (w 0x218400980170032 0x39e07280e6999f 0x27062af84f11381 0x1a7c34c87010ded)) (q (w 0x130c266801699a3 0x47c49a834c99a7 0x33561b88286926b 0x335e37486e50556) (w 0xc601c803104b5 0x2a0a01cc8c70655 0x4ac4d548c78d6a 0x55c049852a9357))) (q (q (w 0x126c5bd4cd982a6 0x14342c186bb08f2 0x13942aa86dd0dc2 0x337627e88cc99b7) (w 0x7922e2c6390b89 0x1c7c3b38123165a 0x1fda66fc7810efa 0x24746658ce18a7a)) (q (w 0x13942e786890656 0x339614a86e099c7 0x1c7c22f87810ab2 0xca407e80f51996) (w 0x14f42508ce30656 0x139466085cf0d12 0xe0c6114ce3923a 0x1a2429e8ce30702)))))))) (q (q (q (q (q (q (q (w 0x247466084e50b9e 0xe1c67283289847 0xd3c028851099c7 0x126c20d4ce78246) (w 0x72c0e78c8299d3 0x33b63e286c099d7 0x33be08481110fe1 0x13fa678c5a30b49)) (q (w 0x2eaa655c4e51956 0x30dc43a4cf38d6e 0x17c42f9886d10ee 0x56261bc5eb10ca) (w 0x2c3c60c4cf5825a 0x33e6353833c99ef 0x21b267dc1151299 0x1945a74cfd8c12))) (q (q (w 0x21945ef8cfb19ff 0x33f62f58cfd1a03 0x1fc0d98cef02ad 0x34045ef811519f6) (w 0x279c677878e99f7 0x25c65f88c308a2 0x17b4436887709b2 0x33ec67e86ad10f6)) (q (w 0x2a9c04b83349a03 0x18a42df886d1556 0x21d40f886ad10f6 0x2a9e67e8d01066b) (w 0x16f432489e70f1d 0x230c314867119de 0x21dc43a84d90b46 0x21942f885f310da)))) (q (q (q (w 0x21ec67e8cfb154e 0x16623c7c7010d5a 0x20b40e3c1c709be 0x230e3808af305d6) (w 0x7dc3248b47050d 0x18a42df86710666 0x21dc43a84d90b46 0x17ac2f885f310da)) (q (w 0x219443487011186 0x21ec3c7835706aa 0x14a443643338d5a 0x47c43843338666) (w 0x7343c7ccf7069e 0xccc4248701039e 0x230e0fb8a448667 0x73c0e6878f1091))) (q (q (w 0x19143598a568f1f 0x206c3968072948b 0x8ec579864305d6 0x17c42e985d70826) (w 0x21c4522887714af 0x21a460c83b3161a 0x4d41ab835510ca 0x2400281cd0f1e)) (q (w 0x1e3e13781d10396 0x2400281cd14ad 0x295e13781d10396 0x13742c4819f1059) (w 0x18a459e4aa78972 0x182455386710c3e 0x175c31e850b10da 0x2a9e0e881cd0ba6))))) (q (q (q (q (w 0x2a9c2f585ed0669 0x47c4248a5710ca 0xccc4398b0d10e2 0x7341a783b30f1e) (w 0xc2413e4333839e 0x21ec1d083e71542 0x21a213ec78f0d5a 0x1b0c1d9827d0666)) (q (w 0xecc60c427d9832 0x9f443b8a450667 0xcec0f489f084fb 0x9f219ac87b066e) (w 0x47c5ef427d8dfe 0x14e24f8c8490f1f 0x17c443b45398b46 0x33ee31e86f899ef))) (q (q (w 0x148267ec48f0815 0x340e37e8d018d3e 0x7440e784e50d11 0x341e2aa893a9a0b) (w 0x21ba684c0ef10de 0x310437e4d0b8aaa 0x14260e881cf0a12 0x21ba620c6250db5)) (q (w 0x342c2c34d0d9a0a 0x21da685c27d10fa 0x142431e86450bb6 0xd3c0e88d0b0a16) (w 0x30641d981cf039a 0x21dc32285089a17 0x21bc4328a5719b6 0x43c049815306ae)))) (q (q (q (w 0x65c0cf83c9105a 0x212443c886d1a16 0x73c1a781150f1e 0x9f443e8c190766) (w 0xd5c6284509839a 0x21dc3c78a569a17 0x54a284c5090d66 0x21b404b8d0f834e)) (q (w 0x7340e7834f022a 0x2124284886506ae 0x9f443e8d090f1e 0x22c03f87f08a13) (w 0x1bda684c35702a6 0x1c1443b8d118d66 0xecc68286b914ae 0x295e28488731832))) (q (q (w 0x295c43281651a11 0x4541d981b30322 0x73c0e6834f1832 0x43c09a850910e6) (w 0x174a284c9f110de 0x2e3c2ed49f18be2 0x1be437b863d0d3e 0x295e35a81d1039a)) (q (w 0x148c4364b8f8e0a 0x344e211886c9a13 0x21dc6898d090a31 0x2e3e2848871171e) (w 0x21c435a855d10d9 0x7341a781150a12 0x1a8c4fd4d09839e 0x148443288750d22)))))) (q (q (q (q (q (w 0x174c20885f10bda 0x18f432c865f0bb6 0x170a2edc1d1039a 0x219443681f1086e) (w 0x10442eb85eb0be2 0x1a7c033851b0a42 0x176c37e868d0d3a 0x9f443e81d114ae)) (q (w 0x142443886b5078a 0x30641d98b8f10e6 0x73c0e6834f022a 0x19c684887680cf) (w 0x147c11240679092 0x25c130826505ea 0x21d4293835703e2 0x17c42f6886d10ca))) (q (q (w 0x19c28488710bd6 0x1ad468145db90ee 0x4541d9863d0822 0xd3c60c85d30bae) (w 0x73c0e688770bb6 0x176e284887103a2 0x161c2c5849d0aed 0x1a2436e84e70792)) (q (w 0x1fcc2aa80990d72 0xecc092874d10de 0x734439834f1832 0x7440058009039e) (w 0x19c09a827d10fa 0x142443885db0d6e 0x30dc032823a8017 0x4441ab815510ca)))) (q (q (q (w 0x14645e1842d152e 0x72c0e681b3025a 0x142443885250bb6 0x2732005c00b00ce) (w 0x4bc09487f1011a 0x21a4436852712e2 0x1a9c49440678016 0x2c43480670d22)) (q (w 0x21a40d583e480cf 0x86c5af442d8016 0x176e08a85208a13 0xcd401e810b0fe1) (w 0x19142f0868f0d4a 0xc244e48509146a 0xd4c21186b710f6 0x21b4300800b10d2))) (q (q (w 0x197e2d2886c866b 0x21cc2918cff1579 0x168c43a80270be6 0x108c19a88650cbe) (w 0x141c033884910da 0x1e3c494884880cf 0x19c438800b10d2 0x54a19ac6a50d1e)) (q (w 0x21240d8809719de 0x27241a78115023e 0x19c43881cf039a 0x2c434830906a6) (w 0x1acc5d5465f90da 0x55c0a9843d0102 0x21240d88355021e 0x7341a78115023e))))) (q (q (q (q (w 0x21c40058869039e 0x21b42fe833500ce 0x6c463340678cbe 0x1abc1c88cba866b) (w 0xe7c216443d86a6 0xd4c199800b10d2 0x2c434843d130a 0x6d4416442d90f6)) (q (w 0x2d3c16e807107ca 0x17c4005886915e6 0x65221ec06710ee 0x1c441681b50162) (w 0x10f408a8a35169e 0x2c434887b17be 0x219403388770be2 0x43c4e141b5885a))) (q (q (w 0x19408a800b10d2 0x21942f88bdf169e 0x10f60338877085a 0x10f442483330369) (w 0x1f043d383b8836b 0x174c2eb84a30832 0x74400481cd1832 0x21243c7827504de)) (q (w 0x2c43481b506aa 0x21dc21688650be2 0xeec548400b80ce 0x6d65f98acd146a) (w 0x1dfc35d84e70d11 0x141c43784190f72 0x188443c8009039e 0x128c13e887d167a)))) (q (q (q (w 0x17b40e885d70ba6 0x19c43b800b10ea 0x27743214009839a 0x188443c826f0d76) (w 0x128c13e887d167a 0x17b40e885d70ba6 0x19c43b800b10ea 0x244388d0d039a)) (q (w 0x2467588668013 0x19e3258c8c8017 0xc245e08cf710c9 0x174c5e0887684fb) (w 0x1004229864316c6 0x1e7c3d187ad100a 0x1b4c1dc84ff0b6e 0xca443483790daa))) (q (q (w 0x73c0e68d050016 0x7440e5800510f6 0x24433827504de 0x2d8a002c86f09ca) (w 0xca4434837904fa 0x72c43d81cf0016 0x3064002800910ce 0x245268866800b)) (q (w 0x10b62a58a5284fb 0x21b421ec5291315 0x29b232fc70b037e 0x15a432f474d8a52) (w 0x9f4424800510fa 0x54c04b852a8cbf 0xd3c08a878f82ae 0x201628381cf039a))))))) (q (q (q (q (q (q (w 0xb741e383e510d1 0x4540a98065046e 0x73460c834f0766 0xca41bc81cb039e) (w 0x72c0e7880510ca 0x1bb2402c00910ce 0x124420786ab0c52 0x13fc2a581830076)) (q (w 0x1e741dc487987f2 0x30641e2838b0f22 0x9d4137826906b6 0x20140e58329000a) (w 0x212432f800910ce 0x2a9a134c1cf04fa 0x2a8443b88750bda 0xd3c1d986ff148a))) (q (q (w 0x9a41ac88691832 0x734402832906f2 0x1ae4002887d0396 0x21240e881cf0d12) (w 0x219c32f887304fa 0xcb2002c4e50012 0x2443381cb039e 0x69c00280ef03a3)) (q (w 0xf9a002c27d1092 0x6cc2ca426986f2 0x9d63268ac084df 0x21ba32fc09702a9) (w 0x6741eb4005800a 0x2016208844c8f3b 0x21ce203808d0899 0x14624b8c1291909)))) (q (q (q (w 0x21cc4b887f1025e 0x1fc600288710846 0x21ce002812d10e1 0x17cc43a87f110d9) (w 0x106020840a8fe3 0x7460e880fb10dd 0x21d6424800910ce 0x21c40e68b0f13ed)) (q (w 0x262e0048867000a 0x21224e1c3a71541 0x262c43e41d183a2 0x262e1d389b290fb) (w 0x21f24e4c6b90ded 0xccc1f5400b8016 0xcce00588690612 0x2f044328cf715e5))) (q (q (w 0xde41f5833305ba 0x73c60c83290766 0x2443381cb10f6 0x21a40de800b10d2) (w 0x2443381d10016 0x21b429381d08017 0x24433800510e2 0x7460d3865e800b)) (q (w 0x263443980ef10da 0x140e5827d1092 0x9f6437800910ce 0xcce0e184db0111) (w 0x17ac2f887f110ed 0x1fc613e8865000a 0x21a417581bb1059 0x1443983e302aa))))) (q (q (q (q (w 0x2d3c03281cd0472 0x2194005832d01de 0x2443381cf04fa 0x21d2002c8750396) (w 0x2912002c0050fe2 0x149c4b840098dfe 0x72e386898a8017 0x2ad20e6c5ed1571)) (q (w 0x17b440441cf8bda 0xf8e3558b4684fb 0x32223f8c5291195 0x17fc65f48098dfe) (w 0x21261ab8cac905b 0x1572284c5ff0a11 0x17b4595455d8d6a 0x219e2ac8bec90cb))) (q (q (w 0x118228fc5270a3d 0x1c0c41a446188d6 0x21a63598b30906b 0xeaa0dac7070369) (w 0x1ab45b343ab8e0e 0x266359809890db 0x2122437c5ff1979 0x17bc5734849863e)) (q (w 0x21a6232886890e3 0x2e92439c5591751 0x1564031487588ee 0x21de35a8b5c80c7) (w 0x21ee226803f174d 0x21f62f885f3120d 0x232e41f85ed1081 0x117a4b8c1db1319)))) (q (q (q (w 0x16e24c5c54d0aa6 0x2da24eec59f03b6 0x2a7444249fb8032 0x29362f689dc948b) (w 0x1a3434586510de5 0x35427789e494a7 0xcb419482b506ca 0xc4c4fb834f0472)) (q (w 0xca24f2c005041e 0xc4c4f28239051a 0x7c19649e5841e 0x18444f2c31313ca) (w 0x83c2f7823b10e2 0x204c3214a578b3e 0x29b60f0832c9027 0x2782548c00517f5))) (q (q (w 0x1c146144aa78e02 0x1b142b189a49573 0x2b363eb880a957b 0x102247c48f0dd5) (w 0x13642974ae7891a 0xd2a579c5950b2e 0x174a587c36506ce 0xae415a8a2f945e)) (q (w 0x2cf608f81409663 0x2d1e36187031a21 0x30e259bc90b166d 0xd5c3784b4f8e06) (w 0x50c06a8b828de3 0x15ca5aec005028a 0x2d9e3bf8b5f8fd2 0x2da635a84f10a41)))))) (q (q (q (q (q (w 0x13fa5c1c1a70329 0x2a445c7c45f0aa2 0xd3a5d2c0050e46 0x13fa5d3c1210636) (w 0x1f9a50ec559143a 0x140427f86dd0056 0x1cec07f47e7800a 0x1e3a5d4c0050e26)) (q (w 0xa2c0f34bdf86ae 0x2fce3b181e697db 0x55a5f4c11117d1 0x2f3a5fdc1290212) (w 0x194c37e4bcf823e 0x4ac09388509833 0x17a430c8a809853 0x6400d4a818d66))) (q (q (w 0x30de42280170026 0x47c09081231751 0x319e2b486ec9873 0x165a642c6b50a41) (w 0x1b72644c4d30ace 0x6645ea4c8d870a 0x29ee1e18a7a97ab 0x5fc16a82a919a9)) (q (w 0xaa60c8898902fa 0xd341a5804d0249 0x14c02b851885ab 0x1adc2118a8280af) (w 0x3c03e8bc49507 0x32b63e0841a978b 0x1bba599cb330b25 0x11dc2c346ef862a)))) (q (q (q (w 0x17b43924cbb8b12 0x269e00289a68e4b 0x1c4a468c00511a1 0x140064713800a) (w 0x1c5e0028716801b 0x1c8a569c00515a5 0x1438c4723800a 0x1c7e002871e8e33)) (q (w 0x1e0a3c0c0050f01 0x143be4783800a 0x1c76002871c8efb 0x9e23bcc0050ef1) (w 0x145ca4279800a 0x26460028990972b 0x2dd253cc00514f1 0x1456c4b75800a))) (q (q (w 0x1f0e00287c295b3 0x2f225c2c0051709 0x145a64bc9800a 0x2b6e0028ada969b) (w 0x2bba580c0051601 0x146114aef800a 0x32e60028cb89847 0x332a01cc0050071)) (q (w 0x1466f4cbd800a 0x1c7c3ba8216800b 0x14e62fc8538997f 0x2222665c71f0f01) (w 0x117a66ac8f303b6 0x11f43134cdf997a 0x33be389872699d7 0x1c7c3b54cf780ea))))) (q (q (q (w 0x14dc6764cff83ca 0x2142676c689172a 0x240c00c8013002e 0x3426391845e9a0b) (w 0xf441eb83b514f1 0x212c4b989949a1b 0x218457a4995878a 0x2e5442a4d1395da)) (q (w 0x3bc59285d7082e 0x21940e981dd067e 0x1a6c35a8857041e 0x21742f7859f1a26) (w 0x21841d58009132a 0x25742a5870310be 0xe843568b5b0c3e 0x1b0c3818aa110b6))) (q (w 0x1a142e943ab8742 0x21c442e4d13869e 0x123e246848e9a2b 0x2f9268bc1db0659) (w 0x27584ea 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614299400529598587940015374877212676),(4,16980435134),(5,1040449724912705683),(6,220453289377796),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(19,8412530502476195242009),(24,6789194545579405975685),(25,846777897163235461),(28,262461424171356899302904479748),(30,9002857885867424759941),(32,112163609419941),(43,118761685328007),(49,68725181653069),(51,1153049061848850608),(68,7674750854956036792453),(76,16779108542),(84,3837377684776262672452),(87,932341890627543180),(95,16510361788),(107,10404378035472652779547),(110,155037179535383),(115,87970930647182),(118,14429888659),(130,8781713155604889338001),(155,139104597278908),(175,9445602264932790042685),(176,12953550993),(181,137453719216275),(198,855768601864618126),(218,1053948428026290336),(224,106115489234960),(227,1153045214161739921),(229,16980222145),(230,56631627399206),(231,60480052568102),(232,7969898756286629200020),(241,10773132750418941878276),(242,10773348923201055662084),(243,10773348927599370608644),(254,887308094182588581),(267,10847144907794660253702),(293,1108012517094400198),(297,73751411787513494880026761),(308,9445602264933327044669),(310,1062978170423738537),(311,1153045214430691481),(314,9335160515461180276925),(316,1806001728584532012),(318,56631627014151),(336,981897982156210240),(338,125355601207437),(340,70730277735508851966525588),(347,74357719619456950481846441),(350,3355828239),(360,113260906021007),(362,10256777048638680662034),(379,1053948428160475281),(384,16980345013),(409,1013420428889301125),(410,70729281737446155435212953),(411,846777897163456660),(416,77380587377133459514589332),(441,9298023808193998979227),(469,1139516820744765464),(477,128655814025388),(497,1153060608197230779),(504,108311694327940),(505,109411205955716),(506,116008275722372),(507,124804368744580),(511,58830852235300),(517,112163609419908),(518,125357748953220),(519,125358017388676),(526,37782953708079925550268453),(533,972895730904801415),(534,121509256011858),(535,963883583378350214),(536,1035941177416278150),(537,1035945575865442438),(542,9445746396615218036889),(559,1837526928123871308),(560,1135034664748851407),(561,112709740839044),(563,113809252466820),(566,120406322233476),(568,224307217989731),(583,1153060606586691772),(591,3837386691975785865248),(597,17181761726),(631,468430992672219143),(644,1108012515215138985),(650,53332488609824),(652,118761685827734),(655,118210990121095),(668,9076870067985376272585),(669,52232909922324),(671,468430992873758767),(686,127008023060630),(704,4612172464368527114300),(717,77380587521266241387438240),(720,213861857525859),(722,127008761372873),(725,140754468913359),(736,1062977070777794724),(738,73752924623204367514050724),(739,131401304367238),(744,454914145603756037),(746,74357203016034098152145046),(749,1108003719927611415),(750,9445795942258902958247),(755,1071984270166769830),(786,1639370194458083372),(787,1639378441399271468),(795,76473192198282221259759776),(797,1135037413527748780),(799,201218077802574),(800,1153060055823646822),(801,201218077605934),(807,9445795942808591663279),(815,65289410611503914898604180),(817,609123927916993239555825434662),(818,70730204196258027646017668),(820,56629211316271),(821,563017030878896181),(852,1076486768202145926),(864,1819522427433730106),(885,1153060608667254972),(887,382838957635182617),(888,9002857884217955917977),(892,17181819070),(893,108313439240333),(905,213856219611140),(906,104464343285907),(907,216055242866692),(908,218254266122244),(909,414377898519330836),(910,1751958533056086060),(911,222652312633348),(912,3318039),(913,224851335888900),(914,3984960646214394224708),(917,3252489),(918,3350793),(920,9445746394416597770400),(922,17247993920),(926,8560194582591139094664),(927,3252501),(929,3318037),(930,3350805),(933,833250047998459944),(934,68009493773195773224362132),(935,3186971),(936,3219739),(939,3318043),(940,3350811),(944,3318049),(946,3219749),(947,3252517),(948,3285285),(950,3350821),(951,3186983),(953,3252519),(955,3350823),(956,1769972931565568044),(957,1751958535203831884),(958,1783483730447679532),(959,1769972933713313868),(960,1819512527466643500),(961,1842030525603495980),(965,3285297),(966,16510361781),(967,554661821920362761248994148500),(969,1153060609203863725),(973,3350845),(974,436884902009765913),(979,3350847),(980,129202415255684),(982,3219781),(983,3252549),(984,3285317),(985,3318085),(987,3187015),(989,3252551),(990,3285319),(991,3318087),(993,20605184100368234123130370946324545540),(994,1824016129241759820),(995,1783483732595425356),(996,218259904036963),(997,222108194734179),(998,216060880781411),(999,58830852235332),(1000,8412620617903479332964),(1001,33539064479766),(1002,32947139744651717431099436),(1003,3318097),(1005,5192923326925279062998908862267552),(1009,70730204155725629187489959),(1011,170161456337568176345753887287366488571910),(1015,3318111),(1016,1031448023216103557),(1018,1801508028924248122),(1019,1837536825943212090),(1020,1769982831532654650),(1021,563003286044188704),(1022,118210251685995),(1023,3252585),(1026,8560262138234817019975),(1028,16980418741),(1031,80273342496875),(1033,217710752022574),(1034,756685010740740136),(1035,1026900988382969956),(1038,109960961769604),(1039,80273342496852),(1040,864771401797632064),(1041,1134987379439861884),(1042,963850593599782998),(1043,1035908187637710950),(1044,684627416702812184),(1046,1040432680737775752),(1050,76473192036146037067686053),(1060,1031423831812808851),(1064,1008886589873487968),(1074,59380540940324),(1075,68726255427661),(1076,127007351972033),(1077,810728206269186100),(1078,77380587633866126401118382),(1079,77380587570815734638149801),(1080,60480052568105),(1081,563007134804648013),(1082,563007134804615245),(1083,139103926149301),(1084,626473225010992263164748013650),(1085,70126110225834137407889544),(1086,126459138875433),(1089,3984965149811403989012),(1100,604183958513249628683049336892),(1110,3984965149812410720297),(1120,3837377668281373466665),(1121,9335097462319832539309),(1122,125357748199465),(1123,120411020517574),(1124,604183654732200676539210301577),(1125,1035953268285317136),(1126,4026966036),(1127,8302007721203017785480),(1128,2109620692289712716710386317246500),(1164,463924093772251215),(1165,846777897163497605),(1166,51682885672982),(1167,563009333223923780),(1168,69823140833611887920095368),(1169,1103494072113733764),(1170,1013428127551529110),(1171,46733271146521),(1172,1098984424098644121),(1173,118761685926086),(1174,468430990793293846),(1175,382835107532316694),(1176,47830903496724),(1177,17181819091),(1178,51682885484569),(1179,4161183766),(1180,140754468774108),(1181,50583374045204),(1182,118761685926038),(1183,118761685926041),(1184,846776246486589580),(1185,84122774044756),(1186,1139534415548293293),(1187,126456656355462),(1188,1067452076055625780),(1189,1134995625105686592),(1190,8302007711854148894856),(1191,833265447134036008),(1192,495453140528439366),(1193,1139544860908855484),(1194,855780697969049742),(1195,3911137635074820390988),(1196,76473192211797418792419473),(1197,68725651497020),(1198,139102986444981),(1199,1013430876934512800),(1200,123709823844545),(1201,118761685852295),(1202,140753193722028),(1203,119307280056406),(1204,140754267586753),(1205,1049444273005002792),(1206,8597088054792686436376),(1207,9335151507164830122180),(1208,55528894308372),(1209,833265441161150488),(1210,977386682524106816),(1211,1153060609204256956),(1212,6863004042621361627236),(1213,7600779218981177393286),(1214,1139544861244620988),(1215,1026943867390058592),(1216,9113790554088039424148),(1217,14462634676551925514246),(1218,1053948428160475305),(1219,9445602263833815359648),(1220,84672664223886),(1221,15053020599040051159118),(1222,3557064724),(1223,1153060608197492924),(1224,32039854985043497118449708),(1225,131407344517292),(1226,633883637795520630861609631768),(1227,968384434159108228),(1228,1153051262549622959),(1229,9445872513898734166197),(1230,1153027619828400281),(1231,123708011364494),(1232,1153051262550073520),(1233,8560081976655522889765),(1234,1153060609606779061),(1235,262474420308376188456381071364),(1236,105007722922016),(1237,972861642084778119),(1238,8560262140434176327816),(1239,1053947328648847525),(1240,1153060607593390268),(1241,140754468577468),(1242,47834460618772),(1243,990897483285495872),(1244,6641553030194527731764),(1245,725163659089313856),(1246,88520954478656),(1247,9445872507302470000848),(1248,1139534415481462938),(1249,1153060609606852801),(1250,382843355748802580),(1251,1153045214162190489),(1252,140753998692475),(1253,1153060609606820021),(1254,972883634532065416),(1255,84122774044758),(1256,127007486173270),(1257,65289410570967669760229521),(1258,4706053878899912818846272430743572),(1259,7969822195093433688197),(1260,74357940935341590908985522),(1261,45633759518740),(1262,3837386693623106936873),(1263,743151116342337574),(1264,140754468913390),(1265,4501446957881608257557),(1266,262474724200281259724616531977),(1267,1139539361270243502),(1268,4026966052),(1269,32040223973969267557703684),(1270,436899746759057425),(1271,16980336855),(1272,495452590436589606),(1273,76473561146694288360972484),(1274,851216067862069280),(1275,4161183782),(1276,139103925936302),(1277,8634058124478226407589),(1278,604186074354943536038968729682),(1279,3837377660034230853670),(1280,51682885673030),(1281,77380034150470326601253037),(1282,1153052362061512877),(1283,633901471222454571343560704204),(1284,16845750444),(1285,562985691106377760),(1286,140753193410744),(1287,114905475416096),(1288,130300517498972),(1289,633901471222454571343560442028),(1290,104466155307158),(1291,184665178586136593),(1292,563017029805154357),(1293,10773389459995748507652),(1294,563017029335531597),(1295,81919790981188),(1296,8634116660276118233255),(1297,46732801245209),(1298,1026930671908069381),(1299,563000535318700052),(1300,4612100396326712680473),(1301,475423382946137693177195593753),(1302,7121298999747529801761),(1303,495453140528119846),(1304,563009333223923732),(1305,3837107435808439205893),(1306,1053948428361834670),(1307,128655545508014),(1308,68725651431484),(1309,563000536661000252),(1310,14765744338),(1311,1153039715060351136),(1312,382835108740366361),(1313,9002857884215941685285),(1314,126457260343401),(1315,981902380337037398),(1316,436895898602676292),(1317,47834259308569),(1318,463926291520200745),(1319,135255903920318),(1320,7895855029175781105673),(1321,140753931919567),(1322,22542136057863),(1323,463926290513469476),(1324,12818104342),(1325,3557081110),(1326,47833453740054),(1327,238708374114467845),(1328,563000534983155732),(1329,238708374114582547),(1330,7674624745369370738828),(1331,104464343220247),(1332,16510730427),(1333,81919790981202),(1334,454892702778163205),(1335,292766963879641105),(1336,1837520880809984078),(1337,454896551270432809),(1338,1153052362061488304),(1339,4058752127208035762198),(1340,14905446628855839596585),(1341,113811198836890),(1342,7674638264415596716168),(1343,8117414164280642797713),(1344,8523413684433733386406),(1345,1040451924943102153),(1346,579423947584214792691799818388),(1347,869298644079460476),(1348,9002857885867424759829),(1349,128655814009006),(1350,135255903985854),(1351,3837386685926659637270),(1352,3689691126247949647876),(1353,1153045214162182304),(1354,7969898764533436194949),(1355,7969822190145161576581),(1356,1126004373065261234),(1357,8301904132363603345568),(1358,126457259827241),(1359,105014636109975),(1360,1153060609606852796),(1361,9076843046387410083975),(1362,855780147206471815),(1363,139104731644129),(1364,1044962122311188646),(1365,1022418282630906004),(1366,9445804948359787126960),(1367,1071984270166999206),(1368,127008023060648),(1369,1031425481885761669),(1370,495453140528439334),(1371,70126220906302428157116551),(1372,123709823385745),(1373,1108016365921902769),(1374,140754468692149),(1375,564567155771016743521914978452),(1376,1139539361538744494),(1377,9076870068535266418886),(1378,4612172464368527310884),(1379,140753998692524),(1380,633899657833599033215055872102),(1381,140754267586623),(1382,2990417),(1383,9261364533069014925476),(1384,1153056760241963180),(1385,32039670540121858879045636),(1386,465521072037195040879723323460),(1387,140754468913342),(1388,37480611392548597437677612),(1389,218254736023556),(1390,9334975842585475760268),(1391,495453140528414761),(1392,50583642480708),(1393,815233455163998292),(1394,382828510462550021),(1395,121509458256037),(1396,137451571470517),(1397,3837377657284981891077),(1398,16980025517),(1399,262474420455950132248823513092),(1400,106115489988768),(1401,9445746396616090452120),(1402,135255635271852),(1403,1026926828717899792),(1404,74357719596934553157574822),(1405,27491079413798),(1406,490942942623146004),(1407,56628204453895),(1408,2150190451166439119284305637031940),(1409,9002839869819446263845),(1410,4160929811),(1411,4160954387),(1412,698235057715145910666859528210),(1413,53332421550148),(1414,140754468659390),(1415,4094124070),(1416,17181818943),(1417,5570543638),(1418,4501496501875354673202),(1419,855771900198133895),(1420,17181819073),(1421,16980304065),(1422,70124486754715918167769221),(1423,1153027620231151761),(1424,468430992672604201),(1425,77380587633871627382005948),(1426,56631627472937),(1427,7674638256168252801157),(1428,1153048511958818992),(1429,486445941273698340),(1430,27490542338055),(1431,139104731275454),(1432,468430989384081446),(1433,68010047283599422731730964),(1434,626473226745202394264494555156),(1435,1026940575633997924),(1436,6494033124651959435400),(1437,1837515932202229766),(1438,47830433693704),(1439,68725651152941),(1440,563003285440167968),(1441,16912310332),(1442,14314961665113761153068),(1443,139103724642494),(1444,65289410679069454651039877),(1445,8389484636),(1446,3910998008641286946860),(1447,139104060408001),(1448,9445872510598051635365),(1449,807170154911494033511581073447),(1450,67076786634811),(1451,68725651284027),(1452,137454927143102),(1453,1139544861982597308),(1454,25390246427772384673071110),(1455,1765463836863447118),(1456,4575283472122610548780),(1457,12953551024),(1458,3288719382),(1459,3911142141423495266380),(1460,120410953269398),(1461,9445840982105078423750),(1462,58035376132517817715196052),(1463,140753998569644),(1464,1126035160666005694),(1465,4575283472122610548785),(1466,32038895664264827462058000),(1467,3984965149810598518789),(1468,436899746557460497),(1469,3911115112128344326160),(1470,128655813984433),(1471,1639378441399271473),(1472,17181884651),(1473,104463873523854),(1474,3099287203109908037636),(1475,16980558062),(1476,16980558055),(1477,9261364504478491115668),(1478,1153060609606852828),(1479,1010196854899825856159358222404),(1480,1108003719926571031),(1481,70125667467949770584162437),(1482,262473817100029646078455365636),(1483,16980304062),(1484,1139542110049312935),(1485,1062976519612530857),(1486,137997098778716),(1487,12953452605),(1488,68726725247067),(1489,562985690770808864),(1490,20771337617170998147547140217255280644),(1491,5838782483),(1492,1918569481602930360324),(1493,74357498236005667501834374),(1494,8781713155605359304880),(1495,8560262142083443769477),(1496,12818202662),(1497,1432212305764409390),(1498,1153049063459520688),(1499,486445941273698372),(1500,70126110225837986101665990),(1501,468429892825489444),(1502,103912238317660),(1503,743151120033382441),(1504,128658364178609),(1505,1040450275608019076),(1506,564565947583156974830799167623),(1507,4575283473772683313201),(1508,37480722140567033904218156),(1509,77380329325405902026178705),(1510,990891432146198592),(1511,51682885287961),(1512,140754267586735),(1513,9002857884217016221843),(1514,292766964148019217),(1515,1108009217821393049),(1516,9445777926760882086064),(1517,4021840609817492029444),(1518,292768063793922070),(1519,554661821809682296806736838804),(1520,3837386693622905561120),(1521,1067410293204492356),(1522,1139545961628442814),(1523,269901155104287026273338302525),(1524,65288783476248604302254213),(1525,7785431306752970793092),(1526,10773348927599706152964),(1527,50780529785106249844572200),(1528,972878684850626695),(1529,14315123789751604518916),(1530,8449455563656138211476),(1531,604184865318294815096062640276),(1532,8560194582591139020881),(1533,65289927187903518518485139),(1534,83019436843093),(1535,7674638263316085088392),(1536,62266690256615718287179910),(1537,9003056068993060610221),(1538,9003074085041173471396),(1539,6789122479188201316485),(1540,815243901531111464),(1541,414377900465627161),(1542,756656420283547670),(1543,9445795942809799827632),(1544,563003285842878496),(1545,563000535318634528),(1546,1153045214162133152),(1547,1153045214095024288),(1548,1126035162276544687),(1549,436884899660742676),(1550,17181425839),(1551,1153025969956847766),(1552,1153045214430683337),(1553,1182079706314373073075346975667487291113390086),(1554,16980418780),(1555,73752924452054386326446228),(1556,1008890439305035872),(1557,9076843046387410657481),(1558,1044962122311262409),(1559,17181917415),(1560,53881573187643),(1561,8781695141208057897161),(1562,17181565118),(1563,981897982155816976),(1564,391841756427231236),(1565,1153027619828342937),(1566,65289410679062857111486612),(1567,609136323244116549874176295046),(1568,110016861820443817507520556),(1569,123709823778976),(1570,139104597319861),(1571,1139544861244620981),(1572,66498889919009148279898245),(1573,16980557999),(1574,7969898747490334834833),(1575,1013406133694611591),(1576,6789163011584847675537),(1577,292768063391268881),(1578,1153045214430625985),(1579,1153045214162190481),(1580,1108004270019068039),(1581,562996687028002841),(1582,9335151507164830122148),(1583,74356907868128918665224327),(1584,9445804950007913455761),(1585,8254898198),(1586,67076786634805),(1587,9335178535360133865660),(1588,138003206561927),(1589,9335065932173967630489),(1590,1013428127148482695),(1591,104464343318551),(1592,73752924434039987816964244),(1593,184665178586120209),(1594,9445804952206936891567),(1595,9003056070092773687460),(1596,120960977617050),(1597,140751515803838),(1598,65289669010057028514816133),(1599,8781695141207319584934),(1600,1108005919353659527),(1601,562985691106394148),(1602,118211594469526),(1603,923334691372802184),(1604,140752589529248),(1605,16980025437),(1606,563017029805154349),(1607,2597141),(1608,16980304047),(1609,1062977070777794597),(1610,1049465172316979241),(1611,1153049061916008624),(1612,563003285440184388),(1613,1108005919353659542),(1614,8560302678878136598664),(1615,65289410679057909309161607),(1616,105007723020336),(1617,1139536614907412668),(1618,201218077605927),(1619,70125667467947571225632921),(1620,118761685434515),(1621,626473226745202394264628797508),(1622,1837524728295251974),(1623,65289410679062857581273238),(1624,562985691710398496),(1625,391859900382445593),(1626,119860593524820),(1627,128655008604305),(1628,2150190453282059294599408634609668),(1629,53332622811168),(1630,1842018980395655174),(1631,30829305680793252013326340),(1632,47834460635158),(1633,1071984270166999238),(1634,127558852591782),(1635,123708011675824),(1636,123709488111800),(1637,32038674249289996760563716),(1638,563003285440069692),(1639,981897982155882520),(1640,139103322136766),(1641,8634089656273023344775),(1642,8412679160296561352741),(1643,633901773896676369865131942062),(1644,554661821920322225003855773841),(1645,309517049934656592896997163024),(1646,418881499220639797),(1647,262470492295739762521602695174),(1648,1837536825943253050),(1649,563000534513369133),(1650,563000534983090213),(1651,47834259144711),(1652,1468229559052197894),(1653,1639378441399214124),(1654,11327819766300380742320425358958494025756180529156),(1655,145686498689028),(1656,127008962699465),(1657,70126220951342272520454278),(1658,7969961814927749578888),(1659,1475820599486753849348),(1660,9002961468658854166676),(1661,17181425775),(1662,130305551278212),(1663,30224768984008543076139012),(1664,1130538760830238870),(1665,9076870059187202670742),(1666,1008926177124515936),(1667,563003285574426644),(1668,32039854985043494433767428),(1669,6678482547142590365841),(1670,14905446628855973748768),(1671,828746454143238280),(1672,140754267463870),(1673,495453140527923222),(1674,8486186881529671917592),(1675,454892702778335252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080911,get4 s2080911 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080911 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af435d86211321 0x60a68cc6dd0dc2 0x55268dc2ad0556 0x33fa02bc12f00ae) (w 0x3476194832b0052 0x274a68fc3551691 0x3545d449d38a4e 0x15c42b787c69a43)) (q (w 0x349608f834c9a47 0x76c38d4d278626 0x34ae18488929a53 0x13643384d2d8be6) (w 0x1b9a697c6170c32 0x34c630b861d0d56 0x11942de80410b7d 0x1402020c61b0c2e))) (q (q (w 0x1bac48b4d338aaa 0x34d630b854b0aaa 0x349269bc5f70bc5 0x1782692c3390622) (w 0x186c30c85e300c2 0x34ee08788609a73 0x34f63e387bb0835 0x185c30e86ad0dcd)) (q (w 0x3506107823c9a7f 0xc4c6a1c20f0695 0x56c072815c9a8b 0x34ae2f88d2a9a8f) (w 0x2cda6a4c6910a41 0x1bac698854b1a52 0x185c237846b08ca 0x352e0cd858a9a53)))) (q (q (q (w 0x27341cf8ccf1a6a 0x11042218d0511da 0x7f425c80411a5e 0x9fc2de85bf0ce2) (w 0x30dc30d86170c32 0x1194237846b061a 0x30de30188de939b 0x2efc2df49cd939a)) (q (w 0x185c16e89cd0cda 0x273669588930c36 0x1bd2695c0fb0281 0x1a2c38386190c3a) (w 0x1bf24e6c3bf139a 0x242a6a6c6190c3a 0x186437c49cd939a 0x43c19e4d4f877e))) (q (q (w 0x76c19c88a89aa3 0x1a6c107823903a6 0x2f3a6a9c5ef0d16 0x354c37e4d55841e) (w 0xefc44983df05ba 0xf844e6861d0c32 0x3ec69443df9a9e 0xf8669f88ed1152)) (q (w 0x1ea24e6c41117f1 0xc241ef4bf98256 0x34a62aa88ec87bf 0x162a6a9c37f1199) (w 0x1acc37a4d299a52 0x356601388a89aaf 0x355a6adc7231959 0x24441df86190c3a))))) (q (q (q (q (w 0x33044764d5d87be 0x35763368d5c9abf 0x292a6b0cd39043d 0x357a6b1c34f0d0e) (w 0x23e42f08411023e 0x1acc30c861b1866 0xf7c4888d5d11be 0x1194235846f199e)) (q (w 0x359661988de9abf 0x16f26b3c5fd11bd 0x9fc0fec5bf03fa 0x2aba6b4c61b0c2e) (w 0xf7c48886190c36 0x16fc3458d609ad7 0x8e40e981db1216 0xa0c16e8d6b040a))) (q (q (w 0x244418488930c2e 0x178a6b6c61b07be 0x35a43458d619ac2 0xc246b68d2d1216) (w 0xf7c48883230506 0x23b2696c6190c36 0x1acc5f24d6d89ca 0x35c627686889adf)) (q (w 0x34b26b9c0ef1199 0x4842874d2d9aba 0x139453385109abb 0x87c18382d111da) (w 0x178c2f08d390822 0x11ac30d81b10506 0xefc1ef89110c32 0x16c5c14a679abe)))) (q (q (q (w 0x49c0ab4d7580be 0x2d265a483f30212 0x177c2118a6711f1 0x177e1ef89111ad6) (w 0x4b410f83071801 0xa0c6b585df085e 0x357c0d883bf08d6 0x299e08781528bbf)) (q (w 0xa0c0ca80bb018e 0xd540d883bf08d6 0x31e6af812d1abe 0x31c217843b1691) (w 0x6c423583550bbe 0x34b445440c79abe 0xefc6ba40c7818e 0x22a2063c0c71abe))) (q (q (w 0x10ee6af8d2d021e 0x10ec0a983dd066d 0x17ac449823903a6 0x92410f805d00aa) (w 0x1acc2f485e1040a 0x186469688a906aa 0x357c16e861b0506 0x31e06383df1222)) (q (w 0x186426f87050ce1 0xf7e18783dd8c2e 0xa0c30d86191ac1 0x41c1f9443b8d66) (w 0x177e0dd8155021a 0x10ea5a4c3ad122d 0x26a437e443b9ace 0x186416e861d0d66)))))) (q (q (q (q (q (w 0x342a600c0c7117a 0xd444548115021e 0x178c1d9820513ee 0x186430e86b30dfa) (w 0x21144308d2d8c36 0x22f4600819f033a 0x240c6b3843b018e 0x242c4bc85be9803)) (q (w 0x186c30b82850506 0x44c08587a892f3 0xecc1e78379066e 0x186430e86b30dfa) (w 0x87406388bd05ba 0x10ee21d8241048a 0x2c4e08f8b131495 0x186c30c843b155d))) (q (q (w 0x178c3458c668877 0xde41c18205122e 0x186430e83cf13ee 0x22f416e861b0c2e) (w 0x1acc37e4aaf818e 0x357e30c861d0766 0x300421d8aaf1151 0x1bc221dcd671abe)) (q (w 0x93419f4aaf86f2 0x47c09f80ef0676 0xde41e48aaf10c2 0x2112600c0c7117a) (w 0x22f46b3c1990616 0x19bc2254d6b818e 0x9840e985b907f2 0x237c20880970df2)))) (q (q (q (w 0x167c2f686190a22 0xd5c6b6843b1222 0xb741eb8d6b10c2 0x25e41d9869b1802) (w 0x1ad447c80c7117a 0x25c5334d778d16 0x35dc08a88df14cf 0x65c6b5886106ae)) (q (w 0x1a6c16e8c0107ae 0x31c45e86b511f2 0x359c4304d778d16 0x35dc1ea83cf155e) (w 0x22f4345869b05ba 0x35ac1eb4d77818e 0x35ae06388bd05ba 0x1fd42b9857d1a31))) (q (q (w 0x143c34484130a7a 0x85438c84ed0a22 0x9e43be859f069e 0x1fd630687790fd2) (w 0x1fd409183491971 0xcac1da81df03c2 0x18341e783d70652 0x2444189866905ba)) (q (w 0x1fd606388bd0876 0x13fc01580f50e31 0x13942a58ce71276 0x1df448b88ed0dda) (w 0xde41c0838306f6 0x185c306861d0fea 0x10ec48883130cd2 0x23b26bcc0c7117a))))) (q (q (q (q (w 0xde41c189171956 0x16f40e983f90652 0xc4c6bc890b0b7e 0x1ad447c8d771152) (w 0x186c30b861d0d16 0x1bb2655c0c7117a 0x1aac27285bd085a 0xde41c1891711da)) (q (w 0x35de30d86170c3a 0x10ca6bdc1d313d1 0x14a4227815500be 0x27406480910816) (w 0x240c43081830df6 0x333407d80ef0a96 0x245c1d889b51476 0x170435583f911da))) (q (q (w 0xf5c0cb8d7b0b7e 0xa1413f85071aee 0x186c30b846b08ca 0x22f421d832305ba) (w 0x3242c94d7d818e 0x21840c185250df6 0x3ec2a580ef1206 0xec451d89c5199a)) (q (w 0x1aac1fc88ed122e 0x65c6bd85bf0b82 0x185c142827f07ae 0x31c45e82dd0c36) (w 0x4a43d443b18646 0x21842938159025e 0x152c28280ef01f6 0x93412781f307f2)))) (q (q (q (w 0x16fc2de86ed0082 0xe0c48b88ed0d56 0x35f447c83b106f2 0x22f430d86170c3a) (w 0x19bc2284041818e 0x3ec4308527012e 0xe0c48b86e711da 0x22f430e83790c2e)) (q (w 0x2752126c3f9018e 0x114404b8861033a 0x127c13e8ad28763 0x149c430819d027e) (w 0x934280866f0762 0xfe41fe83fb11be 0x24442cf85ed0c1a 0x152c37388ed0876))) (q (q (w 0x245c63389030dda 0x18741bc86170706 0x1412126c0c7117a 0x152c12685b9064e) (w 0x17b430b861d0dda 0x10ec488890b0b3e 0x23b41c1891706f2 0x1baa126c0c7117a)) (q (w 0x1baa1d8c5690e16 0x27b24eac6170dfe 0xc2c33888450972 0x31c45e86170c32) (w 0x27543718b809af7 0xe0c48b824d0dc7 0x31c45e8cab06f2 0xecc6a649d58082))))))) (q (q (q (q (q (q (w 0x27546bfc3cf1afb 0x31c45e8cab05ba 0x36061d986fc93ab 0xde41c183b1122d) (w 0xb7430b8d7d079e 0x29b21d8c0c7117a 0x1df4090871901fa 0xc4c334834d19ce)) (q (w 0xe041bd88ed09ca 0x244416e860d079e 0x35f406388bd0876 0x32ac020890b11f2) (w 0x7bc3d4404193aa 0x32ac6a649d5824e 0x31c45e82dd1942 0x242c35789789943))) (q (q (w 0x734285835092f3 0x15542a885729a9b 0xd1c28887e70826 0x22f430686890636) (w 0x244410a8213018e 0xff40f14d838876 0x1b4c36a87250b6e 0x1de43b387e91b06)) (q (w 0x18346a682130efa 0x10ec48885ed0b3e 0x31c45e837d070a 0x237c1ab8a668e4b) (w 0x143c49a811510c2 0xb741ea81970e4a 0x31c45e88a9044e 0x23b430c861d1b02)))) (q (q (q (w 0x22a43568d6d122e 0x21846b383d48e4b 0x22f416e8aaf1802 0xcc41304a67818e) (w 0x47c430835702a6 0xf541a68197022a 0xc4406388bd05ba 0x25e4650872514ce)) (q (w 0x32ac02088a911f2 0x1ea2198ccab1afa 0xcc412b80330106 0x1c941bc8a67063e) (w 0x32ac47c89791942 0xcc646f80411152 0x299e14882990b6d 0x43c557c12d02a5))) (q (q (w 0x1c144814c0186ae 0x3004430819d1943 0x22a406388bd1702 0xb746be83d5032e) (w 0x10465580c7117a 0x66442243318662 0x43c3d4886100f6 0xde401983370216)) (q (w 0x93c6be83cf07aa 0x104454833104ae 0x31c45e82dd1956 0x10635a8d7c8067) (w 0xf5203dc09711bd 0x31c45e82dd0082 0xcc63828d2e84af 0x1874655c6b50de5))))) (q (q (q (q (w 0xe043c14d2f8c32 0x24c2274d6786f6 0x106439187c0889f 0x3ec49188a89adb) (w 0x23b420789b50b7e 0xfe430d861708ca 0x36061c289909247 0x260a227c527089d)) (q (w 0x43c4e949838e2e 0x674454811510c2 0xf544fb8351032e 0x31c45e82dd0082) (w 0x33be67780729b07 0xf541a8819d0246 0x105c0918a8e9b0b 0x67414883d6951f))) (q (q (w 0x2a3c38c8cef0efa 0x2e9c6c283b5076e 0xb743068d8311f2 0x22f421d8911017a) (w 0x360e01088df018e 0x8f26c3c7fb11d9 0x17c416e82391b06 0x240c21d89111126)) (q (w 0x9fc019830f07ba 0x244410780c70506 0xce01988930876 0x8e21eec19d07a9) (w 0xc3c1078d411b06 0xb74141827f044e 0x17ac21d8911018e 0x35e44544d838066)))) (q (q (q (w 0x1a6c35a8d5111f2 0x6744308b810d16 0x96412882dd07aa 0x181c48580c7117a) (w 0xecc6c188930066 0xde46b58d3a9aa3 0x35e44548339067a 0x1a2c34d86b511f2)) (q (w 0x181c4858d510dea 0x96412886190c3a 0x237c0198d831126 0x35ae08387a89aa3) (w 0x351c5f889d70f51 0x41c0938c5093af 0x54c0b8898897e3 0x5c6056812b019a))) (q (q (w 0x2626019866d1aa1 0x78c628c7670ef9 0x1aec2a886d89a8f 0x19b633680329aa3) (w 0x43c19f83111a85 0x245c1c188a90d5e 0xb741e783791a62 0x10ec48880c7117a)) (q (w 0x350e30c8b109a63 0x35526bccc370065 0x24446aac20f1a9a 0x350c69788f90876) (w 0x218429481c69b07 0x224c187860b1b06 0x31c21d828304fe 0x1a2c39241c79216)))))) (q (q (q (q (q (w 0xcdc08788611a4a 0xf3c1bc83831152 0x31c45e8d4305ba 0xcc0e3825904a2) (w 0x240c3368d2f11f2 0xce6bc890b1312 0x34fc34583b11151 0x18741e783790dce)) (q (w 0x22f46a182dd0c2e 0x2624481866d018e 0x1462019c033122e 0x6744304251825a) (w 0xec629185271206 0x182e46f86031215 0x91e02a82470445 0x16fa336c06118bd))) (q (q (w 0x186c30b82490482 0x1c140e347258066 0xc3c5e28222838f 0x169c0e68411119e) (w 0x2444063846504fe 0x10ec0198247040a 0x1702187c4d90506 0x237a4c4c2490482)) (q (w 0x350c6984bc58a52 0x17c411c81d30e0a 0x2444019820505ba 0xe0c6bf4c5f8876) (w 0x22a434586ab122e 0x224c12489790e4a 0x31c45e82dd18be 0x237a62fc90b0066)))) (q (q (q (w 0x317c5e2830f861e 0x34963828d2e98bf 0x248a697cc5f0a5e 0x185c1208989080e) (w 0xa0c13f83df0066 0x23e462f8861018e 0x34bc3018d2f0a46 0xcc12481c687bf)) (q (w 0x240c69783df0662 0x71c1878902838f 0x240c19888de838f 0x71e0e3890b186e) (w 0x27aa187c1d30651 0x1aec54885d7082a 0xac07a847d0cfa 0x298466686dd0dc2))) (q (q (w 0xcc102860d0706 0x22f42d3843b1222 0x71c4768555018e 0x224c4ef85be87bf) (w 0x186c30b89790d5e 0x169c019820505ba 0x1aac3928d68882b 0x105445483df122e)) (q (w 0x33321efc8df0c06 0x1aac1fc89170706 0x25e439289891152 0x180c1ef85f11126) (w 0xcc30b85a711be 0x71c476843b1222 0x35ea1efc0c7117a 0x71c476866f1a6a))))) (q (q (q (q (w 0xde437144158896 0xf7c19186b10d16 0x149c3fa88f88cdf 0x674422886113ae) (w 0x1ac61eb8197033e 0xa0c12382dd0cde 0x10ec06388bd038e 0xcc12283df1216)) (q (w 0x91c16e86b08cdf 0x31c45e81c70506 0x9141ef890b0876 0x348c2c146b18066) (w 0x3d422587190972 0x14041fc83fd07f6 0x139420b854b09fe 0x93448b88f90dda))) (q (q (w 0x19bc35883790706 0x91c30b860d0c3a 0x73420888ed0506 0x242c06388bd038e) (w 0x81421d891107be 0x224c12488df0066 0xcc10282dd13fe 0x24441ef890b0bda)) (q (w 0x1743d4424d8876 0x2fc4087804317be 0xec442288610192 0x15e40cb819f033a) (w 0x237c225844d048a 0x71c0e684110482 0xf7c48580c7117a 0x91c12482051222)))) (q (q (q (w 0xfe4141843b0066 0x91c1fc84148cdf 0x242c0e684110506 0x81421d891107be) (w 0x95a20ac0330492 0x10544da88f90762 0x23b4141824710f6 0x31c45e81cd0822)) (q (w 0x10ec48883df1216 0xcdc0778249040a 0x914120824d1152 0x2d22123c8df0066) (w 0xde41eb866f199a 0x71c47682dd048e 0x93445480c7117a 0xcc21d82830442))) (q (q (w 0x31e0ce8d3a8067 0x2f0a0e3c5551451 0x8860d9812d152e 0x355a02dc05b0861) (w 0x1864383861d077e 0x19cc30488de848f 0xcc30b86190493 0x47c6ac424d8e0e)) (q (w 0x8ec0a181db04af 0x242c42280710336 0x237c2f5860309ba 0x186401986730cee) (w 0x934449820f0c2e 0x91e12389110e0e 0x91c48184d911bd 0x185c30c87070cee)))))))) (q (q (q (q (q (q (q (w 0x286c2da42478066 0xc641a5424d8b72 0x218412388bc8763 0xf7e13e871e848f) (w 0x200a20ac55115c1 0xb9411f443b8e3a 0x674694466f83ae 0x1b8e26c89030d63)) (q (w 0x186430486750972 0x1bb646f80330c2e 0x9f40e38b5d1499 0x50c12b819d0286) (w 0x356212bc90b033a 0x161c36e856f0706 0x1c45bd86bb0a9e 0x167c43a849f04ae))) (q (q (w 0x12e433a86031216 0x183430c85f10d62 0x67446f80330c2e 0x1acc2fe8d6084af) (w 0xa0c30c82571222 0x1bb444988df0c36 0x7741fe85b884af 0x84420b81cc8d63)) (q (w 0x218412b8ca08ddb 0x137c4224257848e 0x1c960ce81991206 0x19dc25c86e311bd) (w 0x95c01986170c32 0x245a12bc861048e 0x1fd612b86e38dfe 0xbac6a189f507c1)))) (q (q (q (w 0x95c48b84df108a 0x19dc12387251126 0xcc30b86190fea 0x1a2c5c043e190c2) (w 0x240c2c5854b0dca 0x19dc25c872507c2 0x185c30c861d0fea 0x245c43082470066)) (q (w 0x2b6c09f424784ae 0x1c9638b878687c3 0x95c12386e30491 0x91e01986170c32) (w 0x319a12bc2bf0f05 0x185c30e86ad075a 0x1df41068718857f 0x1e1e08f891c8dc7))) (q (q (w 0x24423fac7091a9d 0x14d436c4861841e 0x474391487b8d76 0x16cc19449238232) (w 0x26260ce8cb092f3 0x47c02580491ac5 0x277e3068b6693af 0x38c1b5c36b02c5)) (q (w 0x1d643918b070636 0x1de43b849f588be 0x12842538a769437 0x277e6af89df1222) (w 0x330250dca1b042d 0x139450e4a4d84fa 0x2a5e087824694ef 0x26aa5a4c0a70305))))) (q (q (q (q (w 0x137c2ee4b5d80f2 0x88c17588450e0a 0xa0c0328055047a 0x224c10280330c2e) (w 0x17760d982468447 0x178a5c0cbc5048d 0x35044888a81087e 0x9fc049884505d6)) (q (w 0x91c30d82850c32 0x3504488428580ca 0x211435982eb186f 0x88c46f8093050a) (w 0x224c45e824700ca 0x88c0d981548447 0x2182111ca97048e 0xecc54f83510bd2))) (q (q (w 0x186c30c861d0dfa 0x277a142c1151126 0x1a043f38a770aa2 0xd441a783b5076e) (w 0x24441078417174e 0x330420882850d66 0x224c30684e5123a 0x245c11188ed022a)) (q (w 0x240c5c088bd057e 0xd5c3a688de8447 0x91c54b85dd0446 0x1c244ce42239206) (w 0xcc111828586aa 0x240a111c903048e 0x19da15fc247178a 0xbac422870509be)))) (q (q (q (w 0x218601986170c32 0x1c040df85690b29 0x357c61b49df848e 0x21840ae83cf00ca) (w 0x22f4123889306b6 0x57645488cd01de 0x185c30c87050491 0xe0c2ee815d0066)) (q (w 0x22a445e89df122e 0x1fd44818223057e 0x349447c415d9206 0x240a0aec90302ba) (w 0x237c0ae85eb0662 0x16240cf884482bb 0x88e0ae84b909ba 0x43c5ef42498cea))) (q (q (w 0x18643048248857f 0x2e9a124c0330c2e 0x24440028331841e 0x1fd666d88ec8bbb) (w 0x1acc19f8bbf1221 0xeb469f48618d36 0x2182481c8a90dfe 0x88c5d648618d16)) (q (w 0x88e01986170c32 0x574306819f0fe9 0x332a4efc15d1b0e 0x8e43708021052a) (w 0x18341e5857d1a82 0x83c1db83b502ba 0x1b825c0cd5f1222 0x1f142ab858b08f2)))))) (q (q (q (q (q (w 0x2a3c5d38b811a1a 0x15bc6af8911041e 0x57430689df0ae2 0x8bc017871e93bf) (w 0x48466681030452 0x12143a1834b19ce 0x26443408c6308fa 0x28e436e86e114f2)) (q (w 0x15c42b7857d16ae 0x245c12381350c1a 0xf3c16f82e51206 0xbac3fa815d07a2) (w 0x245c30689df079e 0xbe0ae88931206 0x2a5c1e388611af9 0x88c46f410386f2))) (q (q (w 0x8e40108d848447 0x24441078d41174e 0x5740cf83cd0446 0x5746c388930206) (w 0x13740c480d08447 0x15b446f817f0126 0x15e4019846f08ca 0x11be12381a702ba)) (q (w 0xcc30b86190209 0x218423786fc820b 0x18740cf83cd108a 0xde40ae8a970c32) (w 0x182c33a446f9126 0x155c2c584b910ea 0x11bc1ea82df1322 0x40c11185710ade)))) (q (q (q (w 0x1864017837d070a 0x22a401986170c1a 0x224c481891702ba 0x2fc448d8bf8805f) (w 0x5740638d0b075a 0x13842c5824706ae 0x1b9430484b90a96 0x1ab437f86730cee)) (q (w 0x11ac23286190c3a 0x5742bc80330c2e 0x96c2ff8224818f 0x4ac3d481ef04ca) (w 0x40e0488d0b17e2 0xcc141819f108a 0x88e123835702ba 0xd5c01982830205))) (q (q (w 0x92446f4103848e 0x11be2ab8b7888cb 0xad417483b51321 0x121630683d707a2) (w 0x1e0c17183b707a9 0x117c242837d070a 0x11942b8856f08de 0x2a5c1118103108a)) (q (w 0x22f401780c7122e 0xbe454815d0c1a 0xefc0d8839f07c9 0xbc12383550066) (w 0x48c38c402f9152 0x40e1da877c818f 0xde419481db0c15 0x6c43838af10ce6))))) (q (q (q (q (w 0x91c01986170c32 0x88e01788930626 0xed41db8d5f0bb9 0x8a44fb44858c1a) (w 0x75424284e1879e 0xc4c19481d903b6 0x1bcc34586e6890b 0xde41c189170dfe)) (q (w 0x88c45e84850bbb 0x185c30c861d1126 0x11962328223805e 0x1c1c12380331339) (w 0x91c23288bd06b2 0x85454744658446 0x1d9c68c81e4890b 0x18344c8877d0aae))) (q (q (w 0x15f41eb460b82ba 0x245c305828b19c6 0xed41db86f90dfe 0x57418986190766) (w 0x48439282ec8c17 0xacc145819f0246 0xf3c1e889f7069a 0xcac19480290c16)) (q (w 0x88c113802f0626 0x22f4232856f0ae2 0x187445e85dd02ba 0xbe01786170c32) (w 0x88e15d82c30ba5 0x11961df87070df1 0xca2017c619005e 0xf3c2eec9f70452)))) (q (q (q (w 0x343a446e78626 0x354014800d85aa 0x24dc4fb8329009a 0x30044548313119a) (w 0x65c0cf88450122 0x574123813507a2 0x1c9601788f90082 0x1b723a4c5271879)) (q (w 0x1adc57c47f58aaa 0x1864102820f1222 0x138c59a48618c36 0x187630b861d0d22) (w 0x149c21286b50a39 0x18743d488df048e 0x91c077810d020e 0x245c1bc802f11f2))) (q (q (w 0x187645e88ed0706 0x746123852703a1 0x24da43ac08b02a5 0x1122481c1150082) (w 0x279411d49178972 0x32ba4efc1db0b3e 0x175c48849e58a4e 0xd2c20884230d0a)) (q (w 0x91c29388610a32 0x10446f802f11f2 0x2186449802f11f2 0x2a5e123810d1ad5) (w 0x237a57cc19f18a5 0x91c1ab810f0e92 0x218401788f9166b 0x2e06293865e96f3))))))) (q (q (q (q (q (q (w 0x1c9430e81a711be 0x23e41238b791152 0x187645e8861005e 0xecc392c20513ed) (w 0x6f44f288de96f3 0x18741ac802f11f2 0x91c0968861048e 0xf52017c02f11f2)) (q (w 0x21140cf82eb1abe 0x17c448888df020a 0x4160ae802f1126 0xcac2d88d771215) (w 0x140c4548313131a 0x17ac12380ef021e 0xca230ec4e5005e 0x97c0e982031aee))) (q (q (w 0x25ec0c88d2d128e 0x11ac13f87a902ca 0xc4c01785eb0066 0x91c0d381051152) (w 0xcc26e80888407 0x332a13fc247034e 0x48417482b306f6 0x24dc1a583d507a2)) (q (w 0x2ec0cf8b830766 0x80c00e827f108a 0x339c306846b0506 0x57445484e50626) (w 0x237c0828247012e 0x91c0d3861d17be 0x4140ae88f90af2 0x2b426e80d08407)))) (q (q (q (w 0x91c03f81a70066 0x1acc69c427f820a 0x182a174c02f0bd6 0xf44195832901fa) (w 0x24442f6890b1aee 0x9fc422819f05d2 0x14ac12485710ade 0xc4c101807f1356)) (q (w 0x69c30e8bdf1152 0xbc2f58579048e 0x57447c8105044e 0x263403f89a282bb) (w 0x91c01980ef152e 0x1c62101c02f0bd6 0x80c0e8424981fa 0x22a402089f7040a))) (q (q (w 0x237c082815d166a 0x186438386728083 0xbc2f580330c2e 0x7460e9898c82bb) (w 0x1040aec15d1179 0x17c46b289108083 0xbc2f5861b0c32 0x416082815c8407)) (q (w 0x98c132805d13a9 0x17ac123803306ae 0x5760828041005e 0xed41db8c231221) (w 0x24dc6618ce7069e 0x186466084110626 0xbc2f5861b0c1a 0x9fe2728041022a))))) (q (q (q (q (w 0x9fc454807b02b9 0x330a0aec105048e 0x17411285110822 0x186c141861904c6) (w 0x45401785eb0066 0x22f41ac84e50082 0x1ec082824702ba 0x2c7203dc247020a)) (q (w 0xbc2f5803306ae 0x4bc09487a90116 0x23e410188930082 0x23e2017c24700f6) (w 0x22a4020807b1206 0x502017c8ed005e 0x8f2019c069023a 0x106c025804180a2))) (q (q (w 0x4160278d2080f7 0x576272891d0a1a 0x3fc03d80d51981 0x117c3e387450f76) (w 0x7c0ee823e8407 0x91e016823e83bb 0x13fa13fc70115ad 0x105c28842839522)) (q (w 0x2b82174c9230e46 0x1ed422f84010a6a 0x8f40238cc088d7 0x13fa108c211082e) (w 0x2e3a054c3fb0152 0x174a305c7b50802 0x206c1a786850c86 0x183608f82e9041e)))) (q (q (q (w 0x10ca30bc4171499 0x112c06884b3015a 0x112c26c852c8867 0x1acc4f04619889a) (w 0x11642ad461b8c8a 0x117c39680748c3b 0x21163828af28f53 0x1c8c28880690081)) (q (w 0x15444ad40419246 0x126c2a687c690c3 0x16242868cbb0b0e 0x1c145e5489389ca) (w 0xbc26c85fd0c8a 0x22f63568c449153 0x13fa46fc6230db5 0x184468448ed87f6))) (q (q (w 0x23e61078871174e 0x1ee411583ff0efd 0x23e46ad841b174e 0x14ec23d83fd13ae) (w 0x12842808503167a 0x47c48e84e51496 0x1c641db88128eff 0x204e3768d5510e2)) (q (w 0x3e4481c4a11ab5 0xf2c11e490b81e6 0x2954106806906a2 0x3e407988131216) (w 0x139452584a10efe 0x1ea2409c11f123a 0x11ec1fe819913ae 0x140c4988b3d0a76)))))) (q (q (q (q (q (w 0x139452584a10a02 0x2bba3d4c11f123a 0x1f9c6468911876e 0x1a2445e8319112a) (w 0x348c29a853d1116 0xba4054871908be 0x292c250859f082e 0x3e408f891d09ca)) (q (w 0x204c44887a901e6 0x13944818a4a92b7 0x3cc07c811f123a 0x256c40988910f52) (w 0x20bc35988a88f53 0x50c0ce81991116 0x223c3d489d7110a 0x1ea608f881312b6))) (q (q (w 0x5a426d8cd30b8d 0x267c0c885970df2 0x22a601781b90e12 0x24141cf894b1535) (w 0x256e250877a9207 0x15c409f89231315 0x268e27285010afa 0x14444d5c0510475)) (q (w 0xe224eac11d00d2 0x279637086d90d7a 0xc64526c79f0771 0x21c41a787170586) (w 0x47c10786ed1aaa 0x2a5e3bf80f301f2 0xad4526c7791499 0xd4418c823d03ae)))) (q (q (q (w 0x834673806913aa 0x292c3bf8a971216 0x242e08f891d09ca 0xcfc35686d91229) (w 0x74c27e839f0622 0xffc3e788bb0d12 0x242c30786150c26 0x1ea4272877f01de)) (q (w 0xff44eb89f4952f 0x140c59e853b08f6 0x139452584a10a02 0xa1a4fac11f123a) (w 0x1e041448a091532 0xb3431e8ab50426 0xefc38483eb0df2 0x1a240e283110632))) (q (q (w 0x1c7c2b7853d1116 0xba420b80a908be 0x292c25088910b3e 0xbc08f891d09ca) (w 0x2c762b48af29537 0x2fa59ac3bf168d 0x3cc54d888f0d66 0xe7c44889f501f2)) (q (w 0x1ea63d48a971102 0x2a423eec7dd0ab5 0x1af46204a978232 0x15443bd89911006) (w 0x2d1e35e86da9537 0x1f763bd8a9b0fb9 0x210c26d86030895 0x27ac48488dd1202))))) (q (q (q (q (w 0x19403780710afa 0x50409f84110942 0xfe423d811f0a22 0x139428085030a76) (w 0x2d7a26dc7870f52 0x114c2b948438e2e 0x11d42c54a9b88aa 0x27525afc98b09fe)) (q (w 0x1db4020872317da 0x2e3e3f985729707 0x1ea407c80f31706 0x47c28884a10646) (w 0x136c3c3853509ca 0x2efe2508572975b 0x18346ad4bc58a22 0x15f44c58a5504e6))) (q (q (w 0x3e40798b83175a 0x128419187a909b6 0x1e1c272811f0a22 0x1836360868884e7) (w 0x15cc5d6c45508d5 0x15cc22e8bac9797 0x1fcc3c385110942 0x3e4079811f1706)) (q (w 0x139419187a909b6 0xa44146823e97f3 0x162a600c6bd0712 0x2fb403d4c37827a) (w 0x1c4c3b4841713aa 0x2e0c3e087910f2e 0x35045f6823a8f2f 0x1c7c6ad876b041e)))) (q (q (q (w 0x27541888b02987b 0x30dc1b08c3d19ce 0x22ec357845f08ea 0x144425080ef116e) (w 0x3e4079811f1706 0x13fc19187a909b6 0x1e1c2b784e504e6 0x1002581c13517f2)) (q (w 0x2c0c0ce858b08ea 0x3cc5c187b517f2 0xc8c3d484db01f2 0x9ce272827309fe) (w 0x290e6738a4313a9 0x144425085350ae5 0x3e40798b830fe6 0x15ca581c4e50646))) (q (q (w 0x12845fcc40108aa 0x2e0c3f987b50a22 0x2c0c27284ff0646 0x8f2581c0f901e6) (w 0x2f3261bc23b17da 0x30f62a5898b0aaa 0x2d6c1f5865d0df1 0x6ac1df86ad0e06)) (q (w 0xee25adc39f121a 0xc642e98c418586 0x83c1a8834f0d0a 0x290c38b8d5b0f3e) (w 0x14441cf8b5b0d5e 0x4f46004a43878a 0x290c2c586d90dc2 0x10043cb847508fa))))))))) (q (q (q (q (q (q (q (q (w 0x2e0c3da851101de 0x30f427f83c50646 0x2e0c13983c51606 0x3cc08f85110942) (w 0x13943c384db01f2 0x2a4209ec7a90646 0x8c4f542738046 0x136e28881410942)) (q (w 0x268c2be80230289 0x1e5e27285030a02 0x1e1c29d811f09b5 0x140c23d88910f52) (w 0x268e09e84e50a02 0x11ec48e853b09b5 0x290e27285010a06 0x1acc61f4b03823e))) (q (q (w 0x11420b888f0b46 0x22344428a9116b7 0x12844214c018822 0x11544428b5b1087) (w 0x104448e888d1802 0x3e43d484e50a22 0x4f408f89a301e6 0x12844488b6696b7)) (q (w 0x2252600c5350a22 0x152c6008559188e 0x1abc4458b5b09fe 0x47c48e87a9111a) (w 0x117a5adc13d09ca 0x12c3918b5f96be 0x2d6c0ce856f0286 0x3cc07c88911102)))) (q (q (q (w 0x139428884a11346 0x300609e811f123a 0x50c200857d09fd 0x348c3d787190096) (w 0x99c1dc47af89ca 0x1c7c3cf87990712 0x1af46318ce70e2e 0x225453b86e10d02)) (q (w 0x154c27f847d1012 0x30041e28b5b0f5e 0x3cc08f891d0a22 0x224444689a301f2) (w 0x139419187a9027a 0x1ea636b832e827b 0x183c30a866b1175 0x229c54b84da8f5f))) (q (q (w 0xc5c34444db8066 0x290c13986150c26 0xcc54b49a38282 0x14ec01984db1346) (w 0x1394280850308f6 0xce3c3813d0efe 0x2fe05f83a3158d 0x3ec45388131215)) (q (w 0x1fcc4538bca89b7 0x136c5c18a4b0942 0x1e1c27280f301f6 0x2eb2019c033027a) (w 0x1bc59e44db88b2 0x254a019c03301f2 0x204e355877f874e 0x22aa485c3fb1491))))) (q (q (q (q (w 0x16cc1df8b2f13ca 0x15f40ce84ff112e 0x229414581430d66 0xba4020806913aa) (w 0x117c38c87911246 0x15c42728d230ef6 0x1e5c07980f90ade 0x13944858787114e)) (q (w 0x1a60ce858a8083 0xe9c381835f07d1 0x20c2485c3bf0356 0x162c1bc819b02c2) (w 0x225c48588ab0dc2 0x13fc23a847d00d2 0x1045c1845f1316 0x229c3cb80f901e6))) (q (q (w 0x1e1c2b7857109ca 0x106019813d026a 0x3ec280857d1965 0x139401987870082) (w 0xe040ef832e8067 0x3ec44889f48083 0x2c0c019813d10fe 0xcc43f80fb1122)) (q (w 0x2f4c410413d827a 0x5540c18081054a 0x43c35683ad1892 0x22bc45f8975037e) (w 0xe1446f4161916a 0x216445e8862854b 0xe341e748df909a 0xc6453c823903ae)))) (q (q (q (w 0x167c1078689068a 0x48438f8d5b0f32 0x13c2a5811502c2 0x58646f85a70a1a) (w 0x14a4137c70104dd 0x228444d88ab071b 0x14dc2a888df02c2 0x247409e84e508b2)) (q (w 0x21120b0c3fd0a96 0x268e42c890b835a 0x14042a5813d0a0e 0x136422349d589ca) (w 0x9ba521c5fd13cb 0x6cc21e426f92ea 0xe3430d88da9493 0xb0c55a438d8e02))) (q (q (w 0x2d6e3828a48952f 0x1b241e187e31591 0x191437986f91912 0x2d6c46d81bf0d66) (w 0x104c3f1c02f0e0a 0x484391845f0932 0x13c208847b0a96 0xff448e84e50a1a)) (q (w 0x104c47c4ac982c2 0x5444644b83809e 0x3414267844b088e 0x1a3c35286a3147a) (w 0x1acc2fe86450bc2 0x2e0c69e88ff0932 0x2b2445088d7021e 0xfe42a5816113aa)))))) (q (q (q (q (q (w 0x13c208850108f6 0xff42d3891d0a1a 0x218a0b0c4e50a06 0x208a1d5c84d0756) (w 0xefc45448c98102 0x2b26429885913ab 0x2afe087839f157d 0x26f455f4b8386aa)) (q (w 0x257a55fc3c506aa 0x26e644d89b90a52 0xf145648abf1142 0x247408a813d02c2) (w 0x13942d385010a96 0x37c47c8d5a82c3 0x116c22e86130d12 0x11ec1fe81610c2a))) (q (q (w 0x143402785010a06 0x19ea0b0c91d09ca 0x2a425d6c6290c06 0x2f4e0278bcb8242) (w 0x20ac600c1c31571 0xb411f82eb187b 0x143448e8bd30046 0x1404281847b0a96)) (q (w 0x16525e9c85909ca 0xefc0dc88a90a5e 0x2f4c42788a98e12 0x247408a850710b2) (w 0x2f4e27285010a96 0x30fe027847b1795 0x24e2137c26f117d 0x22ac4518c458e02)))) (q (q (q (w 0x2d6c4704c479142 0x33121c6c38d16b7 0x235c47f8c498bf2 0xe3462fc8fd18a7) (w 0xb411d8205041e 0x152c48e8c3f0046 0xe36272850d0822 0x15444c8837d0fb9)) (q (w 0x2d1e1be8b468fbb 0x83c548802d0475 0x1f8c62f4c3f84e6 0xb424c823b040a) (w 0x9cc61f8a911a7a 0x152c1c685510242 0x1044280850308f6 0x2474272850d009e))) (q (q (w 0xe3609e816117a6 0x314a3f1c5a31551 0x14342088abf050a 0x275444d4aa989ca) (w 0x8ea4eacaa91142 0xde419f81d3068e 0x24e448a86db021e 0x14042a5891d0e0a)) (q (w 0x1a2418886af0c1e 0x9cc30a84e50c26 0x229c484868901be 0x1854309885f1202) (w 0x11ec09e8161071a 0x143402785010a06 0x218a0b0c91d09ca 0x82c4c8438d8602))))) (q (q (q (q (w 0x8a42db4aa98826 0xc641b7834b0cfa 0x2afe53c83cb079a 0x1e041e783690d11) (w 0x81c1a483470b5a 0x189c55f823d047e 0x67c677866f8cde 0x1d4c06e89b71126)) (q (w 0x1c8c38c871f101a 0x13c23d854b0242 0x153448e84e50a1a 0x19ba55fc3fd0aaa) (w 0x1ca406e819f00e6 0x1c7c40687531126 0x48439187190e2e 0x4f41fe8abf112e))) (q (q (w 0x1394286804f08f6 0x19be2aa854d123a 0x244a3a9c6ff1349 0x24344d2c8e11892) (w 0x8ec1028abf8602 0x30fc1398a91005a 0x104423d854b0242 0x16f25e9c555009e)) (q (w 0x22942d185f91292 0x22ac45186ab1232 0x34f40018c3e9893 0x2f4c44d8c4913d6) (w 0x13c23d83f90cde 0x153448e84e50a1a 0x6f45c1466f8aaa 0x2f9432e83ea9707)))) (q (q (q (w 0xe9c374868b077e 0x1b0c3818b4f037a 0x169c1d58b831156 0x19bc2aa854b027a) (w 0x65c39a83ee97a7 0x126c11f82dd0b12 0x9cc5488d3d005a 0xe7c1aa8121187e)) (q (w 0x1394286804f08f6 0xf142aa854d123a 0x22ac40988a29893 0x19bc5e983ab1892) (w 0x19be2aa854b027a 0x74c1ff82730475 0xc4406f833f068e 0x1a24356810f075a))) (q (q (w 0x184c42f88a7122a 0x5842aa866f0c2a 0x140c286847b009e 0x4f4272891d0a02) (w 0x19be5c183aa82c3 0x8fa519c01f1465 0x16525c1c01f0052 0x6cc38288b512ea)) (q (w 0x2f4e2a588b5109e 0x20da61ecc3d10b1 0x184c3444c499572 0x10f46244c538c2a) (w 0x3312624c1bf0e0a 0x23fc46b8c5f8bfa 0x8141078c3d1892 0xa45c1823b05d6))))))) (q (q (q (q (q (q (w 0x10442a5815d003e 0x1df261ec4e50a1a 0xe0419742e185c2 0x180c2234c6783aa) (w 0x189a650c52909b2 0x220c19786278532 0x3146774caf83b6 0xa5c659c23f1963)) (q (w 0x168c6614297851a 0x100266dc5f70c8a 0x11ec2ad87e10f62 0x1eac20985a08f63) (w 0x1b54344840113d6 0x3122d0c47b0f62 0x31611e8073097e 0x1f862ac85510f8d))) (q (q (w 0x23f2170c2e705c1 0x15a446b42e78ad2 0x18a430185c09a17 0x34962b488b49a33) (w 0xb841598cef0475 0x1872694c7190efa 0x304177461d88a6 0x8f2697c4bf1a5b)) (q (w 0x34a411c4cb19962 0x1b5c30e49a7934e 0x22b44ee88c11ab6 0x32f43f280fd09fa) (w 0x34c6103877c93bb 0x11ec5484d358472 0x32e269cc5010a06 0x18741414d3b841e)))) (q (q (q (w 0xda43fb428388a6 0x9bc42745378a6e 0x22d445f8569116a 0x34fe103823884df) (w 0x26326a1cd291a69 0x34e26a7c0fd03b2 0x35566a784e512e2 0xe041bd8a791a69)) (q (w 0xa0a69ac3130652 0x312141c7230fca 0x11dc65840c58136 0xaf4062c0c50906) (w 0x1c6439987230fb2 0x3126abc7170e52 0x1c8c3ec8d570156 0x1ca438c87390e66))) (q (q (w 0x3166ad820f0e2e 0x34b2697c09b1a5d 0x2ac697848308ee 0x1f640628b310466) (w 0x1e2439c87330e46 0x1d7c0d28d5b041e 0xb0405540c58e32 0x2cc41198d2c8583)) (q (w 0x2a4423a847f1962 0x34ec0d280c509fe 0x1d7c1898c5303aa 0x3514160820f0f12) (w 0x1ce427282831ab6 0x2c3c69440c58e32 0x8e4194828d851a 0xa0c6ad820f018a))))) (q (q (q (q (w 0x316272831318a6 0xb06659822f1a59 0xe2c23bc271161e 0xfec25282970136) (w 0x13fc6ad8ce9034a 0x277452b83291a6a 0xc4c62980c503b6 0x1c8c3e0871f09ca)) (q (w 0x1e543c4875f0e66 0xedc3be40c58e32 0xbac34483cf06da 0x343469d81a30f96) (w 0x314c69a838303aa 0x32c21c5c75f0626 0x1a2404d86bd1a62 0x33a43e58453094a))) (q (q (w 0x1f0438f8c531ab6 0x120e38c87330e46 0x2e9427f847d0dc1 0x1df2696c7190fc2) (w 0x1af44fb8d31856a 0x1f2c24186890452 0x7541938d2d0826 0x1c64272831318a6)) (q (w 0x269c2414d2d8e3e 0xca41bf83871a52 0x314c1c581a51a5a 0x1d7c38f84e50626) (w 0x34a465944838e32 0x26c1bf81a5094a 0x34d46718d5b19d2 0x277452b88670652)))) (q (q (q (w 0x3554062848303b6 0x1c7c3e087330ebe 0x314c6a787230e32 0x48409e84e50626) (w 0x259448340c58246 0x1acc4b44483805e 0xd1c162877c93bb 0x1a221a2c319068a)) (q (w 0x355e1a58d2d86da 0x27725e6cbcd114d 0x1a0436c4d598e12 0x5726b0c34b1abf) (w 0x14340628161027a 0x2b226b2c91d09ca 0x4f461e8bd313aa 0x8145c182dd022a))) (q (q (w 0xa400f823b041e 0x359401584ff0a96 0x247428680c502c2 0x24e445b40c589ca) (w 0x204c48a49d5917e 0x2452409c8bb1212 0x314a564c909184a 0x4846aa4bd38626)) (q (w 0x1394286891d009e 0xd241e74c3d89fa 0x33bc69a823d064e 0x1c7c38c8893033e) (w 0x143402780d501fa 0x13945e9891d09ca 0xdec1e585dc99df 0x1c6453c8893062a)))))) (q (q (q (q (q (w 0x13c06a80fd0e3e 0x33bc56484e50a1a 0x30f4281854b123a 0x317c483431589ca) (w 0x2e344d245dd91b2 0x27dc10287350bba 0x1a2435c87f706da 0x104448c87cb0626)) (q (w 0x13c06a871f0a96 0xc54409898b0a1a 0x30f428180fd197a 0x1434027854b0a9a) (w 0x22ba18ac91d09ca 0x28545be45dd9a32 0xbc45b83a707d6 0x2a4423a85829027))) (q (q (w 0x140427f80d501fa 0x1394286804f062a 0xc5609e80c5123a 0x32f424d84750c15) (w 0x13fc5a5858301fa 0x13c18a85550a02 0x314272891d0a1a 0x228c61288aa862b)) (q (w 0x182c1078abe8c17 0x8ec28682050822 0x13940ae801f0052 0x3142aa854b027a) (w 0x5724d2c31502c2 0x2afe27284ff0056 0x1cd4305899b13a9 0x58409e8abe9337)))) (q (q (q (w 0x32ba18ac9a5062a 0xff418b8723101a 0x140c19685530aaa 0x34d24d2c1db0a02) (w 0x1434027871f0e32 0x2302564c91d09ca 0x154c27e88ad0c4e 0x13c4d28cbd101a)) (q (w 0x189e272850d123a 0x33140408bd1043d 0x1b0c0a986b30bfa 0x22fc457835b1172) (w 0x29a456c735109e 0x6340bd80bb001e 0xc0c17c828702ce 0xbc1df8b630396))) (q (q (w 0x63659a88da814f 0x72e11c8b0f05c1 0x6340538c5f10b9 0x238462f8912814f) (w 0x22b40e58205014e 0x16140cb81a1017a 0x356c67483790932 0xc8c1898a570652)) (q (w 0x1f040778411022a 0x2b2438c875f197a 0x13c4d280fd01ea 0x76c1ff850d123a) (w 0x139409e80c50c4e 0xdfc43040a7862a 0x126c67489a708be 0x219c56285830c46))))) (q (q (q (q (w 0x3d43e080a70aaa 0x13c4d280fd197a 0x76c48e83ff0a1a 0xc54062813d09ca) (w 0xe3c1e68588814f 0x1e6c1a480dd06de 0x126c401880d0e9e 0xacc5b98b7f1792)) (q (w 0x8ec342867d051e 0xa40ee86b116ee 0x15342a9815d003e 0x58418a80c5027a) (w 0x1394286891d014e 0x72e6748582831b 0x63427f83fd02b9 0x29c0b08315027a))) (q (q (w 0x155455f415d89ca 0x584062813d02ba 0x10f447040a7814e 0xdc44c940c58e0a) (w 0xa8c34b8ac713c2 0x1aac3018d190b7a 0xbc3618aa10c52 0x5862948c1482bb)) (q (w 0x26aa0c6c5691491 0x11c11d43158096 0xc5618a8511009a 0xe3e38187011169) (w 0x38a21ec0650479 0x15c44f545858242 0x14ec23d87b10c4f 0x314c6a785010a06)))) (q (q (q (w 0x15ca3d8c4e50626 0x356a141c7f30506 0x136a456c34f041e 0x2306272831318a6) (w 0x11c4344836d0fed 0x264e18989f70bb2 0x3d465e84db0505 0x1ec4272831318a6)) (q (w 0xc4c6738d4f014e 0x8a41e7428389ca 0x18fc28889930692 0x7541938d3b0836) (w 0x206c3e0871f1a6a 0x314c65e85710ade 0x353c3d880f50e32 0x136e272831319ce))) (q (q (w 0x22da31fc50b1159 0xefc40945dd8bba 0x4542ee89c315ee 0x22fc4ee89128bbb) (w 0x8a406187350bba 0xca44fb81d30456 0x9c41b4836d0156 0x11c434486b90fee)) (q (w 0xb0c32145dd8626 0x17741078d450bb2 0x11fc26d863f0a22 0x262c27f83f908ea) (w 0xa0c2b8856f1a46 0x1c5c38c881b0e6e 0x29c3d880f5197a 0xc4c6738c531a9e)))))))) (q (q (q (q (q (w 0x8bc697428389ca 0x12fc14b809b1966 0x8be38987850e5e 0x1acc374856911fd) (w 0x12fe36186f70d16 0x76c10380ab045d 0x6941fd87170e6e 0x27fa117c7130eb6)) (q (w 0x8ba146c1db051a 0xc4c629828d0fb2 0x26c160422f89ca 0x8bc24e84a9052e) (w 0xfec0d2828d040e 0x76c272831318a6 0x1e143ad872f197a 0x156a117c0f50e26))) (q (q (w 0x13fa146cbbb0a6a 0x76c272828d045e 0x23b2117ccbd0fca 0x8bc2b88d231316) (w 0x32f438f87191a6a 0x76c4c6832901ea 0x353c6298ce70506 0x29c09e84e50626)) (q (w 0x1b8423e8624845f 0x20341c18ce30507 0xb0629e8688851b 0x22d445789bd02c1) (w 0x191469b44db909e 0x27aa2adc6b30b46 0x15545b345dd88fa 0x201a31fc5590a6a)))) (q (q (q (w 0x1a2439bc6250f92 0x1a2439b86da8f63 0x16845e585108e6f 0x14ec19585550ab2) (w 0x314c6a785010a06 0x204e272831319ce 0x32c2456c20f0bb1 0x1410389f7056a)) (q (w 0x1cbc18981d50136 0x1b54194472f8e26 0x11c434486bd0e5e 0x129c1c581a5115a) (w 0x1f84250849d0952 0x32f462985550ab2 0x1c4c3ad87190e3e 0xc4c673881301ea))) (q (q (w 0x23021c5cd4f09ca 0x339c4098cbd1a9e 0x1e02397c4e50626 0xc9c1bf82e11a7e) (w 0x162c67186e10342 0x117c2b9847508fa 0x1002460c7f30626 0xa3439788c108a6)) (q (w 0x1ed43ad838b09fe 0x32f4389871f0e32 0x29c09e881301ea 0x339c6298d4f045e) (w 0x27da146c4e50626 0x1e0410389ff056a 0x3d41bf83870e3e 0xa340ed898d0652))))) (q (q (q (q (w 0xc4c6a78c5319ce 0x2162117c4e5045e 0x2574450428d95e6 0x1daa1c5c905116a) (w 0x30dc200872f8f66 0x12842888047009a 0x44f587b38002 0x204e01589ea8003)) (q (w 0x1394280854b188d 0x23b6294889a9183 0x194c553499398d6 0x120a4d2c9e70d66) (w 0x1ba437282ab171a 0x120e37f86ad0d86 0x120a4d3c5f70b79 0x120e25084a7115a))) (q (q (w 0x2d9c4848c451201 0x48458244838906 0x25f44d288b89357 0x269601786ad12ba) (w 0x1c8c01680230475 0x120c46049c3974e 0x140c23d854b0a76 0x2412241c4e50a02)) (q (w 0x120c43188c196b6 0x120e27285010a96 0x2776451855b1149 0x2b26484855b121d) (w 0xfa257bc02b1ab5 0xbc1aa81c9150a 0x2c160258c36950b 0x2c142884b5b841a)))) (q (q (q (w 0x1d9438b8123041a 0x22842b48c46960b 0x83c20d4b73845e 0x2d6c4e187b71777) (w 0x11ac200876d0f56 0xac235c45508ba 0x1a145d886f88edb 0x83c45685d70c7a)) (q (w 0x14441178c388f6f 0x29c3b6802b09ca 0x2eec288476d845e 0x1ef40038121174e) (w 0x15cc3f487ed160a 0x8bc05384e50eda 0x354548476d8056 0x114c25087b30a22))) (w 0x1394015876d1777 0x4f4053822f0906 0xedb 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1182081069604039135981493385828325280849403911),(2,17614299400529598587940015374877212676),(4,16980435134),(5,1040449724912705683),(6,25994192743172843956649988),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(19,8412530502476195242009),(23,235),(24,6789194545579405975685),(25,6198574430962116272153),(28,262461424171356899302904479748),(30,9002857885867424759941),(32,454899300049461268),(43,7969961801733610045575),(45,1035941177416278159),(49,68725181653069),(51,1153049061848850608),(52,436899746759057433),(61,98531291680769657035685929),(68,7674750854956036792453),(76,16779108542),(83,6198574434810541547561),(84,3837377684775725842509),(87,932341890627543180),(95,140753998717118),(98,9298172444022790103164),(99,1787976882365546500),(107,10404378035472652779547),(110,155037179535383),(115,87970930647182),(118,14429888659),(129,14610298723676822290476),(130,2619671858843062804484),(155,139104597278908),(158,756661917842055193),(174,1153060608197337284),(175,9445602264932790042685),(176,1153045213155164313),(181,137453719216275),(184,62870931742439904950419591),(198,1153060607928901785),(218,1053948428026290336),(224,106115489234960),(227,4612122914324849532953),(229,98531217871284161563123718),(230,56631627399206),(231,60480052568102),(232,11073396756),(238,3837377657284981858309),(241,10773132750418941878276),(242,10773348923201055662084),(243,10773348927599370608644),(254,604186074354943536044875022504),(257,79328117759325935279950677376647362230653532892209156),(264,31435871731119442756968455),(267,10847144907794660253702),(272,8523409190731656921241),(273,468430992672546863),(279,6198574430962116370473),(291,3837233542096905895941),(292,14647097629632178044934),(293,1108012517094400198),(294,722988418740655753939327975428),(296,118761685827737),(297,73751411787513494880026761),(299,15089936610131060293671),(308,9445602264933327044669),(310,1062978170423738537),(311,864759304619032600),(313,3689691126247949672454),(314,9335160515461180276925),(316,1806001728584532012),(318,56631627014151),(319,139104731537598),(321,110016861721360227189096492),(322,1013416031178588313),(326,77379369986586990772748312),(331,1159747650817283381482278220590130634397106180),(336,981897982156210240),(338,563017030409134125),(340,70730277735508851966525588),(347,74357719619456950481846441),(350,3355828239),(351,67707741920127233496916118),(352,441404996392206386),(360,113260906021007),(362,10256777048638680662034),(368,14610298719827592028177),(371,1139536064882180192),(372,123616465476733266517180420),(379,1053948428160475281),(384,16980345013),(391,90713736257586),(394,3837314625581896466439),(408,56630687637523),(409,1013420428889301125),(410,70729281737446155435212953),(411,846777897163456660),(416,77380587377133459514589332),(418,980481760485000033621063688206),(437,155037179830299),(441,9298023808193998979227),(453,8265132205116064530484),(454,990891434025386008),(455,141304223498304),(469,869278299288141848),(472,4161232934),(477,128655814025388),(494,436884902143983641),(495,14942326625993236824068),(496,1787946645930016772),(497,1153060608197230779),(504,108311694327940),(505,109411205955716),(506,116008275722372),(507,124804368744580),(511,58830852235300),(517,112163609419908),(518,125357748953220),(519,125358017388676),(522,68725584339012),(526,37782953708079925550268453),(533,972895730904801415),(534,121509256011858),(535,963883583378350214),(536,1035941177416278150),(537,38552277361872608571644550915801882760),(541,1643872141999194156),(542,617050326775963686),(551,70125630574459423940616337),(559,1837526928123871308),(560,1135034664748851407),(561,112709740839044),(562,1949889),(563,113809252466820),(565,1159774879056789143392310380096823257576316932),(566,120406322233476),(567,563003284902903825),(568,224307217989731),(571,15266548998474361579289866596263076786330035264131427951755268),(577,168797335985209355352089722336273179541524),(578,57181517570055),(583,1153060606586691772),(591,3837386691975785865248),(597,17181761726),(607,9445872480911237103712),(621,1153027064166088728),(624,2398355985748044619813),(631,468430992672219143),(644,1108012515215138985),(650,53332488609824),(652,118761685827734),(655,118210990121095),(667,1837536825943236669),(668,9076870067985376272585),(669,52232909922324),(671,468430992873758767),(685,15504023718),(686,127008023060630),(704,4612172464368527114300),(706,3210102791484442050579),(717,77380587521266241387438240),(720,1182075624421513838254412732019336950382477316),(722,127008761372873),(725,140754468913359),(736,1062977070777794724),(738,73752924623204367514050724),(739,131401304367238),(744,454914145603756037),(746,74357203016034098152145046),(749,1108003719927611415),(750,32947139744651717431042052),(751,65289336752464527927345286),(755,1071984270166769830),(773,990890882390327348),(774,122106083015010073623085106),(779,463926292795531271),(780,70125593649444429728252040),(781,17181941991),(782,1567320846489067599),(786,1639370194458083372),(787,2150183035314890553393951082586116),(795,76473192198282221259759776),(797,1135037413527748780),(799,4612163452220933316686),(800,1153060055823646822),(801,201218077605934),(807,9445795942808591663279),(815,65289410611503914898604180),(817,609123927916993239555825434662),(818,70730204196258027646017668),(820,56629211316271),(821,563017030878896181),(822,9076770979996205637767),(823,564567155955470666310349127704),(852,1076486768202145926),(856,3837377684775725506565),(864,1819522427433730106),(881,262460819450183666109136388100),(883,292768064666509353),(885,1153060608667254972),(886,463926292795170823),(887,382838957635182617),(888,9002857884217955917977),(892,17181819070),(893,108313439240333),(905,213856219611140),(906,104464343285907),(907,216055242866692),(908,218254266122244),(909,414377898519330836),(910,1751958533056086060),(911,222652312633348),(912,3318039),(913,224851335888900),(914,11207688245),(917,3252489),(918,3350793),(919,2662693),(920,9445746394416597770400),(922,17247993920),(923,2535603288657342554105222575570988),(926,8560194582591139094664),(927,3252501),(929,3318037),(930,3350805),(932,64987179224159199817810068),(933,833250047998459944),(934,68009493773195773224362132),(935,3186971),(936,3219739),(937,139104999932085),(939,3318043),(940,3350811),(944,3318049),(946,3219749),(947,3252517),(948,3285285),(950,3407751853978984496719812339736617),(951,3186983),(953,3252519),(955,3350823),(956,1769972931565568044),(957,1751958535203831884),(958,1783483730447679532),(959,139104597278913),(960,1819512527466643500),(961,1842030525603495980),(963,51682885672985),(965,3285297),(966,16510361781),(967,554661821920362761248994148500),(969,1153060609203863725),(971,32040113316027771843190804),(973,3350845),(974,436884902009765913),(979,3350847),(980,4612176961917619044372),(982,3219781),(983,105561505751093),(984,302090316577803481804960055340),(985,141574081916102050948813710697742912004103),(987,1152978686124277801),(989,3252551),(990,3285319),(991,3318087),(993,20605184100368234123130370946324545540),(994,1824016129241759820),(995,1783483732595425356),(996,218259904036963),(997,222108194734179),(998,216060880781411),(999,58830852235332),(1000,8412620617903479332964),(1001,33539064479766),(1002,32947139744651717431099436),(1003,3318097),(1005,5192923326925279062998908862267552),(1006,170158797759892054830374718422154255646764),(1008,14610384314611744284750),(1009,1044962122512515238),(1011,170161456337568176345753887287366488571910),(1015,3318111),(1016,1031448023216103557),(1018,563017030140862524),(1019,1837536825943212090),(1020,1769982831532654650),(1021,563003286044188704),(1022,118210251685995),(1023,3252585),(1026,8560262138234817019975),(1028,16980418741),(1031,80273342496875),(1033,32040223973969267557703701),(1034,756685010740740136),(1035,1026900988382969956),(1038,109960961769604),(1039,80273342496852),(1040,864771401797632064),(1041,1134987379439861884),(1042,963850593599782998),(1043,1035908187637710950),(1044,684627416702812184),(1046,1040432680737775752),(1050,76473192036146037067686053),(1057,29017724957488105341894660),(1058,1013430876800024728),(1060,1031423831812808851),(1064,1008886589873487968),(1072,68725584339004),(1074,59380540940324),(1075,68726255427661),(1076,127007351972033),(1077,810728206269186100),(1078,77380587633866126401118382),(1079,77380587570815734638149801),(1080,60480052568105),(1081,563007134804648013),(1082,55616823422429918951276677),(1083,139103926149301),(1084,626473225010992263164748013650),(1085,68726725271643),(1086,126459138875433),(1089,3984965149811403989012),(1097,119687567288492761461465120),(1100,604183958513249628683049336892),(1108,8302025742748017164438),(1110,495453140528185385),(1118,16980385973),(1120,1135028062645092448),(1121,9335097462319832539309),(1122,125357748199465),(1123,120411020517574),(1124,76169742915970285777748092),(1125,1035953268285317136),(1126,4026966036),(1127,8302007721203017785480),(1128,2109620692289712716710386317246500),(1135,684615319524114456),(1142,1013429225250824244),(1148,2089338280268098726602633526689796),(1153,623980117481219574262028566592),(1157,123709823828120),(1160,2150190453281948614127819618828292),(1163,7969898772232433369169),(1164,463924093772251215),(1165,846777897163497605),(1166,51682885672982),(1167,563009333223923780),(1168,69823140833611887920095368),(1169,1842020078028251140),(1170,1013428127551529110),(1171,46733271146521),(1172,1098984424098644121),(1173,118761685926086),(1174,468430990793293846),(1175,382835107532316694),(1176,47830903496724),(1177,17181819091),(1178,51682885484569),(1179,4161183766),(1180,140754468774108),(1181,50583374045204),(1182,118761685926038),(1183,118761685926041),(1184,846776246486589580),(1185,84122774044756),(1186,1139534415548293293),(1187,126456656355462),(1188,1067452076055625780),(1189,1134995625105686592),(1190,8302007711854148894856),(1191,833265447134036008),(1192,495453140528439366),(1193,1139544860908855484),(1194,855780697969049742),(1195,3911137635074820390988),(1196,76473192211797418792419473),(1197,14352044323139375169607),(1198,139102986444981),(1199,1013430876934512800),(1200,123709823844545),(1201,118761685852295),(1202,140753193722028),(1203,119307280056406),(1204,140754267586753),(1205,1049444273005002792),(1206,8597088054792686436376),(1207,9335151507164830122180),(1208,55528894308372),(1209,833265441161150488),(1210,977386682524106816),(1211,1153060609204256956),(1212,4021845109568224796722),(1213,7600779218981177393286),(1214,1139544861244620988),(1215,1026943867390058592),(1216,9113790554088039424148),(1217,3172948079714691497988),(1218,1053948428160475305),(1219,9445602263833815359648),(1220,4612122903329531928601),(1221,15053020599040051159118),(1222,3557064724),(1223,1153060608197492924),(1224,32039854985043497118449708),(1225,76472860116356497572831284),(1226,633883637795520630861609631768),(1227,968384434159108228),(1228,1153051262549622959),(1229,76473782453522244529815604),(1230,1153027619828400281),(1231,123708011364494),(1232,1153051262550073520),(1233,990909575967014936),(1234,9335065932171618074688),(1235,9003074084491283415236),(1236,105007722922016),(1237,5838979091),(1238,8560262140434176327816),(1239,1053947328648847525),(1240,1153060607593390268),(1241,140754468577468),(1242,47834460618772),(1243,990897483285495872),(1244,557139515719753872813110853684),(1245,725163659089313856),(1246,88520954478656),(1247,9445872507302470000848),(1248,1139534415481462938),(1249,123616502370214268184608774),(1250,382843355748802580),(1251,1153045214162190489),(1252,140753998692475),(1253,1153060609606820021),(1254,8560194581487600410695),(1255,84122774044758),(1256,127007486173270),(1257,64987179116064012466552977),(1258,9445723863218750521408),(1259,47830433603591),(1260,74357940935341590908985522),(1261,45633759518740),(1262,810739199237718068),(1263,32040371606481295229919270),(1264,140754468913390),(1265,4501446957881608257557),(1266,8560302678878136615108),(1267,1139539361270243502),(1268,4026966052),(1269,32040223973969267557703684),(1270,436899746759057425),(1271,16980336855),(1272,495452590436589606),(1273,76473561146694288360972484),(1274,3911164655023249629204),(1275,4161183782),(1276,139103925936302),(1277,8634058124478226407589),(1278,604186074354943536038968729682),(1279,3837377660034230853670),(1280,51682885673030),(1281,77380034150470326601253037),(1282,1153052362061512877),(1283,633901471222454571343560704204),(1284,16845750444),(1285,562985691106377760),(1286,140753193410744),(1287,114905475416096),(1288,130300517498972),(1289,633901471222454571343560442028),(1290,104466155307158),(1291,184665178586136593),(1292,563017029805154357),(1293,262474118076930293647676858374),(1294,563017029335531597),(1295,81919790981188),(1296,8634116660276118233255),(1297,46732801245209),(1298,1026930671908069381),(1299,563000535318700052),(1300,4612100396326712680473),(1301,475423382946137693177195593753),(1302,7121298999747529801761),(1303,495453140528119846),(1304,563009333223923732),(1305,468396903785209861),(1306,1053948428361834670),(1307,128655545508014),(1308,68725651431484),(1309,563000536661000252),(1310,14765744338),(1311,1153039715060351136),(1312,382835108740366361),(1313,8523409190730717511876),(1314,126457260343401),(1315,981902380337037398),(1316,1153045214430568601),(1317,47834259308569),(1318,3910998008641085620268),(1319,135255903920318),(1320,7895855029175781105673),(1321,140753931919567),(1322,22542136057863),(1323,463926290513469476),(1324,12818104342),(1325,3557081110),(1326,47833453740054),(1327,238708374114467845),(1328,563000534983155732),(1329,238708374114582547),(1330,7674624745369370738828),(1331,468429893160902701),(1332,16510730427),(1333,81919790981202),(1334,454892702778163205),(1335,292766963879641105),(1336,1837520880809984078),(1337,454896551270432809),(1338,1153052362061488304),(1339,563017029469773901),(1340,14905446628855839596585),(1341,113811198836890),(1342,7674638264415596716168),(1343,8117414164280642797713),(1344,8523413684433733386406),(1345,1040451924943102153),(1346,77379554359467530802897044),(1347,869298644079460476),(1348,9002857885867424759829),(1349,128655814009006),(1350,135255903985854),(1351,468430991934144519),(1352,3689691126247949647876),(1353,1153045214162182304),(1354,7969898764533436194949),(1355,3837386693622771343398),(1356,1126004373065261234),(1357,192420978090061),(1358,126457259827241),(1359,105014636109975),(1360,1153060609606852796),(1361,9076843046387410083975),(1362,855780147206471815),(1363,139104731644129),(1364,17614360255194815450199064448174727207),(1365,1022418282630906004),(1366,9445804948359787126960),(1367,7932928701997742456968),(1368,127008023060648),(1369,1031425481885761669),(1370,495453140528439334),(1371,70126220906302428157116551),(1372,123709823385745),(1373,1108016365921902769),(1374,140754468692149),(1375,28413151353713248478363669),(1376,1139539361538744494),(1377,9076870068535266418886),(1378,4612172464368527310884),(1379,140753998692524),(1380,91266646589540),(1381,140754267586623),(1382,2990417),(1383,9261364533069014925476),(1384,1153056760241963180),(1385,32039670540121858879045636),(1386,465521072037195040879723323460),(1387,140754468913342),(1388,37480611392548597437677612),(1389,218254736023556),(1390,9334975842585475760268),(1391,495453140528414761),(1392,50583642480708),(1393,815233455163998292),(1394,382828510462550021),(1395,121509458256037),(1396,137451571470517),(1397,3837377657284981891077),(1398,16980025517),(1399,262474420455950132248823513092),(1400,106115489988768),(1401,9445746396616090452120),(1402,135255635271852),(1403,30830486412042050748956678),(1404,436884902143926289),(1405,27491079413798),(1406,490942942623146004),(1407,56628204453895),(1408,2150190451166439119284305637031940),(1409,3911160151423622258708),(1410,7971244495989633428866763101192196),(1411,4160954387),(1412,698235057715145910666859528210),(1413,53332421550148),(1414,140754468659390),(1415,4094124070),(1416,17181818943),(1417,47833453936665),(1418,4501496501875354673202),(1419,855771900198133895),(1420,17181819073),(1421,16980304065),(1422,9445872500154435895448),(1423,1153027620231151761),(1424,468430992672604201),(1425,77380587633871627382005948),(1426,56631627472937),(1427,7674638256168252801157),(1428,1153048511958818992),(1429,486445941273698340),(1430,27490542338055),(1431,139104731275454),(1432,468430989384081446),(1433,68010047283599422731730964),(1434,16980435137),(1435,1026940575633997924),(1436,6494033124651959435400),(1437,1837515932202229766),(1438,47830433693704),(1439,68725651152941),(1440,563003285440167968),(1441,16912310332),(1442,14314961665113761153068),(1443,68726725025851),(1444,544755279439118145865087320196),(1445,8389484636),(1446,3910998008641286946860),(1447,139104060408001),(1448,9445872510598051635365),(1449,807170154911494033511581073447),(1450,67076786634811),(1451,68725651284027),(1452,137454927143102),(1453,722988418703640659805138378756),(1454,972861642084851847),(1455,1010191112170163812991679184928),(1456,4575283472122610548780),(1457,12953551024),(1458,3288719382),(1459,3911142141423495266380),(1460,120410953269398),(1461,9445840982105078423750),(1462,58035376132517817715196052),(1463,140753998569644),(1464,1126035160666005694),(1465,42040486616411955518928214733840097321),(1466,32038895664264827462058000),(1467,3984965149810598518789),(1468,12819161141),(1469,3911115112128344326160),(1470,128655813984433),(1471,1639378441399271473),(1472,64987179156600257604927636),(1473,468400752277233669),(1474,3099287203109908037636),(1475,16980558062),(1476,16980558055),(1477,9261364504478491115668),(1478,1153060609606852828),(1479,1837521430901375054),(1480,1108003719926571031),(1481,70125667467949770584162437),(1482,262473817100029646078455365636),(1483,16980304062),(1484,1139542110049312935),(1485,1062976519612530857),(1486,137997098778716),(1487,12953452605),(1488,68726725247067),(1489,562985690770808864),(1490,20771337617170998147547140217255280644),(1491,5838782483),(1492,1918569481602930360324),(1493,74357498236005667501834374),(1494,9445872502353056833712),(1495,8560262142083443769477),(1496,12818202662),(1497,1432212305764409390),(1498,1153049063459520688),(1499,486445941273698372),(1500,70126110225837986101665990),(1501,141574081916102050948813679163198933213188),(1502,103912238317660),(1503,1576312652513886279),(1504,128658364178609),(1505,1040450275608019076),(1506,105784551419033653483290646),(1507,4575283473772683313201),(1510,990860094923604020),(1511,51682885287961),(1512,140754267586735),(1513,7181320245),(1514,292766964148019217),(1515,1108009217821393049),(1516,9445777926760882086064),(1517,4021840609817492029444),(1518,292768063793922070),(1519,554661821809682296806736838804),(1520,3837386693622905561120),(1521,1067410293204492356),(1522,1139545961628442814),(1523,269901155104287026273338302525),(1524,65288783476248604302254213),(1525,7785431306752970793092),(1526,10773348927599706152964),(1527,50780529785106249844572200),(1528,828755250437578897),(1529,14315123789751604518916),(1530,8449455563656138211476),(1531,604184865318294815096062640276),(1532,866655954180936189930713423876),(1533,65289927187903518518485139),(1534,83019436843093),(1535,7674638263316085088392),(1536,15101296785),(1537,9003056068993060610221),(1538,9003074085041173471396),(1539,6789122479188201316485),(1540,815243901531111464),(1541,414377900465627161),(1542,756656420283547670),(1543,9445795942809799827632),(1544,563003285842878496),(1545,563000535318634528),(1547,1153045214095024288),(1548,1126035162276544687),(1549,436884899660742676),(1550,17181425839),(1551,1153025969956847766),(1552,1153045214430683337),(1553,1182079706314373073075346975667487291113390086),(1554,16980418780),(1555,73752924452054386326446228),(1556,1008890439305035872),(1557,9076843046387410657481),(1558,1044962122311262409),(1559,17181917415),(1560,53881573187643),(1561,8781695141208057897161),(1562,17181565118),(1563,722988418703555085364703068164),(1564,391841756427231236),(1565,1153027619828342937),(1567,257522661700905300129759772678),(1568,1432205708694642746),(1569,123709823778976),(1572,123709823328272),(1573,16980557999),(1574,7969898747490334834833),(1575,1013406133694611591),(1576,1319612968828518444),(1577,7181320242),(1578,1153045214430625985),(1579,1153045214162190481),(1580,1108004270019068039),(1581,562996687028002841),(1582,9335151507164830122148),(1583,127007083511974),(1584,9445804950007913455761),(1585,8254898198),(1586,67076786634805),(1587,292763115857453076),(1588,138003206561927),(1589,9335065932173967630489),(1590,1013428127148482695),(1591,104464343318551),(1592,73752924434039987816964244),(1593,184665178586120209),(1594,9445804952206936891567),(1595,9003056070092773687460),(1596,120960977617050),(1597,140751515803838),(1598,65289669010057028514816133),(1599,8781695141207319584934),(1600,1108005919353659527),(1601,562985691106394148),(1602,118211594469526),(1603,923334691372802184),(1604,140752589529248),(1605,16980025437),(1606,563017029805154349),(1607,2597141),(1608,16980304047),(1609,1062977070777794597),(1610,1049465172316979241),(1611,1153049061916008624),(1612,563003285440184388),(1613,1108005919353659542),(1614,8560302678878136598664),(1615,65289410679057909309161607),(1616,8449622206189340754073),(1617,1139536614907412668),(1618,201218077605927),(1619,70125667467947571225632921),(1620,118761685434515),(1621,140754267521239),(1622,1837524728295251974),(1624,1159747648657206751264525863732923117592428548),(1626,119860593524820),(1627,128655008604305),(1628,2150190453282059294599408634609668),(1629,53332622811168),(1630,1842018980395655174),(1631,30829305680793252013326340),(1632,47834460635158),(1633,1071984270166999238),(1634,127558852591782),(1635,123708011675824),(1636,123709488111800),(1637,32038674249289996760563716),(1638,563003285440069692),(1639,981897982155882520),(1640,139103322136766),(1641,8634089656273023344775),(1642,8412679160296561352741),(1643,633901773896676369865131942062),(1644,554661821920322225003855773841),(1645,15504023750),(1646,418881499220639797),(1647,262470492295739762521602695174),(1648,1837536825943253050),(1649,563000534513369133),(1650,563000534983090213),(1651,47834259144711),(1653,1639378441399214124),(1654,11327819766300380742320425358958494025756180529156),(1656,127008962699465),(1657,70126220951342272520454278),(1658,7969961814927749578888),(1659,1475820599486753849348),(1660,9002961468658854166676),(1661,17181425775),(1662,130305551278212),(1663,30224768984008543076139012),(1664,1130538760830238870),(1665,9076870059187202670742),(1666,1008926177124515936),(1667,563003285574426644),(1668,32039854985043494433767428),(1669,139103053611104),(1670,14905446628855973748768),(1671,828746454143238280),(1672,140754267463870),(1673,495453140527923222),(1674,8486186881529671917592),(1675,454892702778335252),(1677,1067474069577007252),(1678,247606143699950350403966746630),(1679,65289410719601851297374341),(1680,1918569482702643314692),(1681,14610298741271156154444),(1682,1139532214645293120),(1683,47832916992025),(1684,144297004714924200850162245816481092780036),(1685,382835107062530056),(1686,441397847687389234),(1688,14610298722576975142956),(1689,563003285440184340),(1692,30226281806164425760096260),(1694,32040297760945562395926534),(1696,468430989316923400),(1697,539024883583224889385328992735619031547908),(1698,56629010014249),(1699,262460819671553603842240454660),(1700,1108020212937572502),(1701,436899746758729745),(1702,3800484194979173351462),(1703,46732801286149),(1704,68726725238869),(1705,68723436593172),(1707,441397847418880038),(1708,137454457462977),(1709,3763487110841554223108),(1710,51682885648403),(1711,68726725247027),(1712,563009333223735334),(1713,391851653038546966),(1715,15089914069593136472110),(1718,3173191300482848571396),(1719,1139541563112169662),(1720,549493036447842323),(1721,9999712309),(1722,109414158901383),(1728,2535563670948496279325650048204846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080911 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1db42728c8b09fd 0x11ac2b9476d96e6 0x2dce2728b050fd2 0x8142f285f911c1) (w 0x1acc2d18b73174e 0x210a5e4c411121a 0x83c20b8ba708d6 0x2f265e489131797)) (q (w 0x8e40e985f70b85 0x1a2418c834714f2 0x245448984710b46 0x3056455890d0d5e) (w 0x1c8c3f487b517f1 0x144406a8123160a 0xac3b684e51792 0x4f4053822f0906))) (q (q (w 0x305435c86f29793 0x1c7c35987050c8a 0x22b406a89130e46 0x128425387b30a22) (w 0xfe40158bc908a6 0x1db4482848309ca 0x1ece09e80a7045e 0x1ecc27f854b0189)) (q (w 0x1db443189050366 0x2292062c13d09ca 0x2b5c25f86b3075a 0xac5b989ab0766) (w 0x12fe0158bcb071e 0x12fc3b6cc390a21 0x13945dd802b09ca 0x168c4d344bf8056)))) (q (q (q (w 0xeee01783ba8f67 0x20d2143c02f050d 0xbc5094835805e 0x27e601789f8934f) (w 0x28d2509c02f146d 0xbc5454a35805e 0x18de0178636946f 0x2592503c02f140d)) (q (w 0xbc4d74965805e 0x2a2e0178ac0935f 0x2b424f3c02f13cd 0xbc0094ac1805e) (w 0x1f6e01787da8027 0x5a17bc02f05ed 0xbc00c4017805e 0x256601789588033))) (q (q (w 0x2aea43bc02f10ed 0xbc4364abb805e 0x2b460178af490db 0x2df2136c02f04d9) (w 0xbc0da4af5805e 0xade01782b6836b 0x19925b9c02f1781 0xbc5064665805e)) (q (w 0x2df60178cd6941b 0x21ba4c2c02f1309 0xbc65b486f805e 0x2f060178cd29777) (w 0xcd2154c02f0551 0xbc4fd4335805e 0x28860178a2093f7 0x2dd2017c02f04e9))))) (q (q (q (q (w 0x1d9c5b282e10516 0xc545ad807b0632 0x2c143dc8af719ce 0x266a13ac02b09ca) (w 0x12fc36184ff0a96 0x1b3c24180c509ca 0x89c01980a7045e 0x120e18c8d5685c3)) (q (w 0x8bc25fc02b1751 0x14424cdc2270066 0x13944cd812304ea 0x29c1708571045e) (w 0x6c431b4275844e 0x217c48488bb06aa 0x9d6113803304ea 0x18de44b8b351149))) (q (q (w 0x1e9c4cdcbb30d11 0x106c3dc87c10f9a 0x2e9c4d58511040e 0x9d4003812101b2) (w 0x15c411784e50c6e 0x9d611380a705c2 0xcc5d38a8f1751 0x89c015820f045e)) (q (w 0x28cc07f427584ea 0xc0431b4b35974e 0x1cec59a8b5b841e 0x152c2a98bcd0ef6) (w 0x8bc272827509fe 0x15bc2b886cf0066 0x9d611380a705c2 0x44c58b5b1385)))) (q (q (q (w 0x140c2a58553179a 0x8bc27282750a02 0xb842b785710d9e 0x1ea13ac227014e) (w 0xd4423a858b0796 0x48c10680010a22 0x139458287b9097e 0x15bc2b88033045e)) (q (w 0xb8413a8227014e 0x1a22582c02b09fa 0x106a3fcc7cd0ff2 0x14441da87f90f72) (w 0x1c09080d91356 0x15c436784e5160a 0x89c05382e10ade 0x1acc5c447f984ea))) (q (q (w 0x1a225adc90f160b 0x29e436083d50686 0x343459a8b899862 0x262c3e287450f96) (w 0x1fe427f857d0aa6 0x15c4019822f09ca 0xb8413a8b5b0ade 0x1fe611380a70d9e)) (q (w 0x1f2c6868b891385 0x154c4c587c50002 0x1fe428085030afa 0x1b3c11784e516b6) (w 0x89c053856f0ae2 0x2ea213ac2e104ea 0x154c61f47f99466 0x2a3c3fc85010a06)))))) (q (q (q (q (q (w 0xb8413a820f174e 0x89c019822f09ca 0x3644cd89aa84eb 0xac4e18723040e) (w 0x1f2400082e18f4e 0x15bc2b8845f1a46 0xd540d881b49337 0x2e264558863117e)) (q (w 0x30e41708cad0a21 0x29dc340867d19ce 0xcc11784e51712 0x89c053857104ea) (w 0x2d2c48a4b898056 0x13945c4899a9767 0x2ecc113822f014e 0x79a4cdc27509fa))) (q (q (w 0x1e325c4c7410ed2 0x22ac45f89130d66 0x8bc272899b1932 0x30da3c6c275044e) (w 0x1ec288804d008e 0x14424cdc31517da 0x12845b34bc98836 0x11ac2884bcb8a22)) (q (w 0x29c27281230002 0x1b72235c227045e 0x11c43d383b906ca 0x81c5b3853d0d12) (w 0x2ea406c8ba71356 0x30e428884a108d6 0xcc11780a709ca 0xac27e878d044e)))) (q (q (q (w 0x2a1a235c4fd1696 0xefc37c83e90ca6 0x252c1aa8a878e12 0x218c45f8913120a) (w 0x8bc2358bcd9156 0x1e3413a82270066 0x1ef44cd82e088d7 0x1fb43f987650f9a)) (q (w 0x1d9601585730fd2 0x1d923e6c1271045 0x1394235845308aa 0x1e34113822f014e) (w 0x1d962ad88fe88d7 0x15645e6499b91fa 0x29c019853516ce 0x1e3413a8227045e))) (q (q (w 0x2f36272846b09fe 0x164c0aa84390bc9 0x6cc2d186b30bf2 0x22d445c88af12ea) (w 0x266a21cc84f116e 0x156c42e4285850a 0x10e44ee828510b6 0x2e0c51982dd040a)) (q (w 0x3bc019822f1872 0x11ac27f854b0f1a 0x2f342508511022a 0xa162728227014e) (w 0x24a221cc6bd16a9 0x242445d83110d5e 0xa1442f88a718a6 0x89c117803309ca))))) (q (q (q (q (w 0x8443b48bec850b 0x3fc5d48741062a 0x89c019822f09ca 0x74c16e82388423) (w 0x6c40dc885888d7 0x8bc01987f88e83 0x83c5d38a8f044e 0x13345994285850a)) (q (w 0x5a415088af12ea 0x128428881150552 0x14ec45d8b670932 0x22d42ac854b014e) (w 0x26f41178897021e 0xa1427285010aaa 0xcc4278275117e 0xb741f24769844e))) (q (q (w 0xb41cf83bf047e 0x140c0a980651a72 0x48408781bd06aa 0x2d9c2508511022a) (w 0x14ec281822f0002 0x14046838559014e 0xa143b4822709ca 0x24043848a0c8f1b)) (q (w 0x1da41aa8d070f1a 0x714146478d850a 0x1e3442c87f98e12 0x1da411380330a0e) (w 0x1394280854b1a0e 0x4c435478d850a 0x25d647685949253 0x1e3445089b91099)))) (q (q (q (w 0x139468385010a96 0xa141138033045e 0x1cd41f442858ed2 0xd540d883bf073e) (w 0x8bc14288ab10c6 0x1da413a82270066 0x8461988210850b 0x26ac1a8820d097d)) (q (w 0x189e2b786268663 0x11f42c583c90dc1 0x30e4198862708ea 0x155464c8bb30056) (w 0xcc11780a709ca 0xcc6142822704ea 0x1c18a8b8901fd 0x1f2416085728c4f))) (q (q (w 0x81c13c877d0fda 0x189c5d480d9174e 0x9e661c85110942 0x2184370847d16cd) (w 0x2d5c1988279070a 0x30e428884a10422 0xcc11784ff0056 0x89c05384e5050a)) (q (w 0xb0661c8bca84f3 0x14d4198822f09ca 0x9e42ac8227014e 0x1df43e486888c4f) (w 0x29e23b4c37d0daa 0xf4435e81a30ec2 0xd1c1a487690e6e 0x1f7425085110e6f))))))) (q (q (q (q (q (q (w 0xb7c17282eb041e 0x15643138b831466 0xcc05384e504f2 0x9e61988285044e) (w 0x6fc6448ab91691 0xcfc38281f703f6 0xc44357854b06f2 0x24244808b4b1686)) (q (w 0x9e442f88a718a6 0x9d4117803309ca 0x9e619880ef044e 0x1002198c1a307ad) (w 0x1e02313c79f0f5a 0x469c4769876e 0x12842888121045e 0x341c29d850316ce))) (q (q (w 0x29c13c85010ab2 0x1cda3c6c4e5044e 0x8ec16f82e505d6 0x1e340168023047e) (w 0x12842538511115a 0x341c29d850316ce 0xa1427285010ab2 0x89c01980a704f2)) (q (w 0x203c05a8c4e8477 0xcfc0fb81fb050e 0x6fc0bf816702ca 0xc443578379021e) (w 0x314c48489011686 0x152c11d885f114e 0x139413c85011a0e 0x89c13a8033045e)))) (q (q (q (w 0x17e43228cc28477 0x244c20885a311c2 0xac61c82110a22 0x8bc272850109fe) (w 0x8ec13a8227121a 0x83c2ad89128423 0x1cde4868279840a 0x2cd428180011385)) (q (w 0x154c4c587450e6e 0x3142b8856f0422 0x9d4142823b122a 0xcc11780a709ca) (w 0x11c2884001844e 0x299c1c440c5847a 0x264429f82388423 0x14442508d3d1552))) (q (q (w 0x16cc31183151a42 0x218436e86e10d7a 0x89c019822f014e 0x139427f83fd10e6) (w 0x3645d4423b8002 0x16cc2d483150d12 0x2f2a13ac53d10f6 0x1b4458a428581aa)) (q (w 0x1f2638e8b448f1b 0x29a3eec39f07d1 0xffa3f6c22716ce 0x43c1cf833703a6) (w 0xb0c57c80729337 0x1c1058ab5047a 0xe1407f82030f06 0x8ec395873f14f2))))) (q (q (q (q (w 0x117c3e28b5707fa 0x155464c8d071a46 0x29c27285710ade 0x44398033045e) (w 0x8240624203844e 0x1dec38e8a790942 0x3fc5d4873b0e86 0xe1413a8285018b)) (q (w 0x13fc5ab823b07fa 0x29c01984e51276 0x89c0008873045e 0x1c1414642038406) (w 0x16a41b286de8413 0x14f43d382e10772 0x81c1078d3d195a 0x21cc0038ba71356))) (q (q (w 0x139400084ff0a02 0x82e11380a70942 0xd440eb8d310479 0x83418a804b0632) (w 0x3fc5d4873f19ce 0xff461c85110416 0x8bc272850109fe 0x82e00082270066)) (q (w 0x21cc27281211795 0x29c29a85550002 0x34a41a2423b844e 0x16a4311878d0872) (w 0x26c23b42758e32 0x1ccc36d82970712 0x19f438c87950f12 0x14440d282750b6e)))) (q (q (q (w 0x128424e84a9094e 0xc5438c875f0fc2 0x155443980a709ca 0x8ec1138033045e) (w 0x9d600083fd0416 0xad41a586810db5 0x12a410381a51962 0x1df404d8211093a)) (q (w 0x1ccc3af87950fc2 0x155443980a70e32 0x8ec1138033045e 0x16cc0eb83fd0416) (w 0x413a85ad0872 0x48c5e5409b89ca 0x21cc272809b04eb 0x82c29a85550002))) (q (q (w 0x1fb204dc227014e 0x302142c00110e6 0x2dd43b080c1834a 0x30417741a58f02) (w 0x1d543a7878b0eb6 0xd240d2836f01ba 0x128424e84a90a22 0x7745198207050a)) (q (w 0x1a145d4801f004a 0xc5436886230dae 0xcc11785bb0b72 0x89c05385350aaa) (w 0x26c281820b0476 0x1cea012c00109ca 0x30e407f851112b6 0x26c28180250052)))))) (q (q (q (q (q (w 0x139410585350476 0x89c019822f014e 0x350a012c00110e6 0x1c642d486230872) (w 0x30638c8d428137 0x229c45d83551335 0x8bc019802510be 0x80c012c001044e)) (q (w 0x16cc18a809a81bb 0xdf41c280c08137 0xc542db867d0db6 0x81c1db82c48183) (w 0x1df453c84a9094e 0x9d438c871f0fc2 0x3040eb85ad0872 0xcc27283fd0136))) (q (q (w 0x1554012800110e6 0x8ec11380a70a6a 0x2c243bc409b81ba 0xf440d1875d0ea2) (w 0xa1425085110692 0x77451982df05d6 0x16e418a86851752 0x15540128033045e)) (q (w 0x8ec11380a70a6a 0x1b44272809b0a06 0x37436b80010c46 0x107418c80c48183) (w 0xcc31180c10052 0x14d40128873045e 0x37411d8227014e 0x4272809b0a06)))) (q (q (q (w 0xdf41c280c48183 0x140c060858116ee 0x37429a823b0136 0x8bc053803309ca) (w 0x940008873044e 0x14a40df8b32804b 0x155446e890109b2 0x217c3e78b4b09fa)) (q (w 0x89c01984e5004a 0x23e45e440258002 0x1e0204dc0070242 0xd440eb807b056a) (w 0xc5437685110632 0x1c640918ce7041a 0x348c3e287bb0136 0x240a04dc5710ade))) (q (q (w 0xe7c1aa83e9071e 0x31631b88aa8183 0x9bc46f87410182 0x2e9c4d5820f0766) (w 0x120c6208d4c8183 0x3762cf8871041e 0x6964828a871225 0xd540d2838f0fb5)) (q (w 0x9bc06283ab0e82 0x169c11384e501ba 0x692101c7a1034b 0x1ec15a87790f3e) (w 0xc641a881d70942 0x83418a86ed0a22 0x1eec38c812319ce 0xff404d80c10406))))) (q (q (q (q (w 0x427284ff07f6 0xcc053822f004a 0x19bc4db407b844e 0x262c3d380dd018a) (w 0xcc11784e50ae2 0x1ec2a580250b4e 0x3060008227014e 0xcc00085a70cdd)) (q (w 0x8bc012807b0a96 0x264c45540c5844e 0xe2c01983ab018a 0x9403d854b0182) (w 0x23e2062c227045e 0x2c9437680a90d62 0x37600084e50b3e 0x31444b89a5117d))) (q (q (w 0x152c012822f0716 0x1ec29a80dd0182 0x26a03dc227014e 0x139427f83fd07f6) (w 0x3061138001014e 0x29c27283fd0135 0x3042a98001044e 0x7745bf8b76818b)) (q (w 0x202c06285030136 0x15bc06085530f8a 0x405384e50ae2 0x164204dc227004a) (w 0x2292060c70109b2 0x26c5b340c58c8a 0x427284ff07f6 0x69611380a70942)))) (q (q (q (w 0x4c0eec0191045 0x80e26684c31782 0x80c105c705138d 0x238429481a50a66) (w 0x2414113803310c6 0xff43b6809b004a 0x8bc272850109fe 0x23020d2c2270002)) (q (w 0xcc43181a50a96 0x69604d8227004a 0x1be4359863d1a29 0x2d445b6423b95ae) (w 0xf0c1e089e7050e 0x216435687010476 0x41178033109a 0x3bc0d2809b078a))) (q (q (w 0x89c03d84e50a02 0x1bfc576896480f7 0x69406e88ff04df 0x26c113822f1142) (w 0x1bb45d38ba884eb 0x19445c34285841e 0x341414288ff0d66 0x14cc45083010ad6)) (q (w 0x26c019822f04ea 0x13fc1fe8501034a 0x9d600084e5044e 0x226a142c6c31395) (w 0x8bc38088bd031a 0x9d403d8227034a 0x6400b882680f7 0x322c45042758026)))))))) (q (q (q (q (q (q (q (w 0x8ec1e18ac0851b 0x217438089450d66 0xf0c4f3423b909a 0x6cc2cb865b0df2) (w 0x1ab438086e512fa 0x26c146823b0d86 0x1ec2a5853501ba 0x8bc0538001034a)) (q (w 0x2a9a019c2270066 0xcc45286b30c8a 0x1ec29a80dd051a 0x89c053822f034a) (w 0x21c45ad40338136 0xcc48a86110002 0x4f44254001804a 0xba422f40258002))) (q (q (w 0x140427f80f307f6 0x1122019c4e50ba2 0x193451a407b812a 0xefc38386f9132a) (w 0x2d842db409b909e 0x84413386dd03c6 0x1a0434283190772 0xd443b387a70f36)) (q (w 0x1443e3845f19ce 0xcc52583fb1a7a 0x47c3cb80f909fe 0x13942b8856f0136) (w 0x1f7204dc3230002 0x29e1a98709077e 0xe444c240dd835a 0x1c2409ec3ed07d2)))) (q (q (q (w 0x213c42c8741077e 0x37448241a592e6 0x1e041a18a96845f 0x84436f862315de) (w 0x1c4c38f83190f22 0x47c2cf84170d12 0xecc383813c8477 0x1440a18351032e)) (q (w 0x8bc11d8d5b13ae 0x174408f832306a6 0x139428080f31496 0x118464482a0827b) (w 0x22bc3828609035a 0x14f42d3813d116a 0xfec2508b670a66 0x26c0d284ff1496))) (q (q (w 0x26e012800109ca 0xfec09ecce719bd 0x213464c8d070626 0x1b720d2c4e510c6) (w 0x1a0434283190422 0xcc69e879b19ce 0x22ac4398cc108be 0x6943cb811f01f6)) (q (w 0x26c2b7857109ca 0x192c2b08cce834b 0x84642c82091912 0x1d041df87090df2) (w 0x312117c50710b2 0x1c2429e86f90476 0x22ac4508b67077e 0x3ec07983fb0942))))) (q (q (q (q (w 0x174428084ff1496 0x69404d84e5045e 0x225c605884e818b 0x139404d80c5034b) (w 0x3163838c3a8137 0x2832117c31319cd 0x8bc65e423b8e0e 0xc4c439813c851b)) (q (w 0x8ec1ac874b112a 0x15c404d800109ca 0x238209ec93b0ade 0x58444242978e9a) (w 0x41ac888b0e12 0x4f411d81350e82 0xbd4509413d8136 0x20840f7833704ca))) (q (q (w 0x69c5ef81270256 0x3bc2bc8507129e 0x44408609012e 0x8ec14688968477) (w 0x341c1fd88af08be 0x13942b8856f1932 0x136a11dc8bf0136 0x8ec45a81350e0a)) (q (w 0xfa204dc09b027a 0xe8c1dd413d8776 0x25c3048c9c8477 0xb863578bf6858b) (w 0x28da177c1f10c0a 0x1be418acb630c9a 0xefc38383090687 0x24a21b7c025068b)))) (q (q (q (w 0x16f21c5c019002e 0x28dc578865d0cc2 0x1be434586970c9a 0xfe438383bf017e) (w 0x139444684ff037a 0xdbc04d83918002 0x11de1ac80c48893 0x4ac34d85c70df9)) (q (w 0x59c0c8819306ee 0xc1c17e89851412 0x6f41ac83e505e2 0xd644ce44cd877e) (w 0x11dc22444db8612 0x18b42e0444986de 0x226231bc60503da 0x1abc19b8aab06f2))) (q (q (w 0x187c5de833e8cc3 0x25ac2e185c10d4a 0x22fc07784ff07f2 0x1abc000888103e2) (w 0x112445b84e5034a 0x19be27285010136 0x19864a781f10cc1 0x59c1e08c6f16c9)) (q (w 0xaf40d082870186 0x1df42c580770562 0x1c9c1bf847508fe 0x1c4c68e845f0ebe) (w 0x8bc6718cbd0e32 0xac09a84e50626 0x198444b81a701ea 0x220445b80ef07f2)))))) (q (q (q (q (q (w 0x15bc64c83f90c6e 0x444084e50ae2 0x2a4236fc8b7117e 0x1fcc07a802b1536) (w 0x225c272822f197a 0x1b7c27f83f90cc2 0x444084e501de 0x112404d88b7117e)) (q (w 0x26e27285010cde 0x32f443f874b0681 0x25441fd841708be 0x1acc31e84ff111e) (w 0x6c41df8b2f0df2 0x15c4381800109ca 0x26121a0c0ef0ade 0xcdc19d8835063a))) (q (q (w 0x26121d0c6ad0742 0x6c44ce8987072a 0x19861ac87030893 0x140404d836f0682) (w 0x6440a434189ca 0x1b7e5e0866f8026 0x166c2cc855f0986 0x724442852918d6)) (q (w 0xfb22cdc0011116 0xe54376c3bb130a 0x1cae3818987074a 0xdbc1a086610b35) (w 0xe421a0c09b0e06 0xd0404d836f0cc2 0x2bdc019896a8683 0xfe403289d7089a)))) (q (q (q (w 0x13fc52588af0822 0x22e21b7c0f309ca 0x1134300896b0066 0x50c0cd8833012a) (w 0xfe420888af06de 0x24ec08f84ff1496 0x15e42b8856f0a5a 0x213c00088810a0e)) (q (w 0x272c45a403389ca 0x13940d28033071e 0xce04d83410d86 0x30720d2cbd11581) (w 0xcec4f3836f8786 0x1b0c57681a50d36 0xe4636787350d5a 0x208410281f304c1))) (q (q (w 0x454093812b069e 0x25ac457809702a6 0x13fc22f83fb116e 0x69c189822f197a) (w 0x13940778391112e 0x139428080011102 0x22bc39a815c8723 0xfe422f83fb116e)) (q (w 0x8bc28084ff197a 0x15c42b783910e96 0x26c367800109ca 0x2b021c8c0330682) (w 0xcdc34d81e91896 0x2a9a2cdc6ad0676 0x1ba4375868b0cb6 0x1b92399c5970d86))))) (q (q (q (q (w 0x28f434582a10916 0xf0c6688ad718f6 0x165c39989f90d86 0xcc45a8d25137a) (w 0xd041c8809b071e 0x26e34589808067 0x1c62146c4e50519 0x3cc56d814313ae)) (q (w 0x1c640918b648683 0xe3e1db89ab07aa 0x11421c8cc130f01 0x214c04a84dd0c12) (w 0x1a42c5819f1056 0xe423a8c4ff07f2 0xd04431439196ae 0x348c3e2838f0722))) (q (q (w 0x15bc2b884750afe 0x1d4427284ff0056 0x14b401284e51276 0x17021a0c5790a0e) (w 0x1b7430f8681061e 0x1d461c78390861f 0x48c25f4755912a 0x104425fc51101aa)) (q (w 0x238404b86090896 0x13943aa838f0722 0xc8c09a802b07f2 0x11d42bf8d230f8a) (w 0x15bc2b880010972 0xd0427284ff1276 0x14ac26e80d28eb7 0x20540428be9013a)))) (q (q (q (w 0x33645dd81270256 0x182439e4761905e 0x188c370477b8122 0x204c34486c10f13) (w 0xf2410b85cf0f02 0x26ac5d383b7076a 0x1dcc07f80070636 0x15c469187c50e7e)) (q (w 0x23623c5c02b0ade 0xfe41fd883f0ef6 0x1444208878b0ef7 0x1d841778bdf022a) (w 0x1d6c2c58197033e 0x3bc00085070646 0x24ec27284ff07f2 0xcc1a081350af2))) (q (q (w 0x1d9c2d981e48eb7 0x1a04691832919c6 0xe0c37086dd08fa 0x22aa3b0c89510fe) (w 0xac146838f0722 0xe4649d84e509fe 0x15fc691845f0f8a 0x13fc2b7857108ea)) (q (w 0x1e2c288478d89ca 0x1e6e14687919872 0xac2b7857108be 0x1e9e09a84e509fe) (w 0x318a3edc3830dc1 0x1f7653b86e10792 0x11f401588ab1872 0xfca3f6c4e509fe))))))) (q (q (q (q (q (q (w 0x2fc418581710112 0x181404b84dd0896 0x1f6c48688e1108e 0x1e9c1fd847d0fda) (w 0x13fc015876107f2 0x162c0cf819709ca 0x24ec000875b0f1a 0x1d520b8c0330682)) (q (w 0x15c469187c50f22 0x318a3aac02b0ade 0x162c37083c91872 0x1d5423a847d14ee) (w 0xac1918357112a 0x1d5609a84e509fe 0x117c3e2879b0721 0x4d42b785711a46))) (q (q (w 0x13fc49d802b0eaa 0xe46000803309ca 0x19142ad8a691441 0x137418584330d66) (w 0x211c3028637012e 0x1fb43ed890d11c2 0x11f42c58197033e 0x1d841c883fb08ea)) (q (w 0x141c1a081710eaa 0x13fc01583f90002 0x5c6019893b09ca 0x50c391804b0a21) (w 0x13940ce80f31246 0x13fc23e87dc8683 0x181c170439189ca 0xb8648688e103e2)))) (q (q (q (w 0x308a3aac6810651 0xd3c57b83b7076a 0x3d42728511126e 0x1914219475b8626) (w 0x286442647618cf2 0x11d422f478d90c6 0x13fc01580690682 0x1db2034c93b09ca)) (q (w 0xac16043418942 0x13940b8832309fe 0x84450342c19276 0x1c14644860909b2) (w 0x141c42c81ad10a6 0x24446ad4211804a 0x32345ab89d70fce 0x356a3c8c4e50a22))) (q (q (w 0xf241a8805115de 0x3cc3c8c7910286 0x7c461c85110422 0x1b746468379066e) (w 0x3bc19181710066 0x24ec27284ff0056 0xb0429e8459004a 0x1166304844a8423)) (q (w 0x50c03288e10406 0x292c208811f07f2 0x80c04a84588f37 0x292c20883f911c2) (w 0x24143cd8199108e 0x218c101c4e509fe 0x9416085330422 0x2212108c1710066))))) (q (q (q (q (w 0x1e6e0ab82c18a52 0x13fc01583230681 0xd423d3c93b09ca 0x1cec028871d076e) (w 0x11c23eec0ff1752 0xedc2d485cf0f06 0x3644d58ba70d12 0x30e428887dd0fcf)) (q (w 0x2d9c29e887b191a 0xcc5ab87a70fdb 0x13fc015832302e2 0x1e9e09a893b09ca) (w 0x225448281b3052d 0x5c400082110f4e 0x1d42108c93b01de 0x15cc1c887eb0fde))) (q (q (w 0x1154229802b1872 0xb8414bc4e509fe 0xfec1fc80ef0646 0x2252170c4e509fe) (w 0x84419182e1052e 0x24ec0b880330002 0x13fc01583408423 0x1f72170c93b09ca)) (q (w 0x30e428887e70f22 0x14f443d8861191a 0xc8c0b882e116ce 0x24ec27284ff0056) (w 0x1e421a0c03316ae 0x2d9c29e8861191a 0x4d417087ec8723 0xcfc35285c28ea3)))) (q (q (q (w 0xcc14b83408f23 0xd0649d832302e2 0xcc5b385330405 0x218c52584a102e2) (w 0x844000889506ae 0x210a101c4e50682 0x170c2d18913082e 0x23840f886af0c0e)) (q (w 0x80c22a83fb121a 0xd5c43180f31496 0xac1088341112a 0x139449d84ff07f2) (w 0x772101c1710002 0x34720eec013002e 0xe0c67183290b66 0x3d411783130fb6))) (q (q (w 0x84627284ff0a02 0x3cc525811f0721 0x13fc015884d05c2 0x1d4401984e50a02) (w 0xac0b880010422 0x2d5c272850109fe 0xa5a170c0330406 0x5c4170847d0fb6)) (q (w 0x139401984ff0a02 0xb86294865e852f 0xca468e828b079d 0x45417088e08683) (w 0x128432fc5110723 0x444a84e516ce 0x1d463f98a9b120a 0xd3c1db85cf042d)))))) (q (q (q (q (q (w 0x1e023d3c50b069a 0x197a3eec37b0702 0x1d4429e86890f4e 0x218c38f81bf0eea) (w 0x3d4146822f0626 0x2254455890501f6 0x3bc0b88001052e 0x80c28084ff0056)) (q (w 0x22820b8c4e50066 0x25e2101c85901f6 0x213434087db0706 0x1d5436e42978f1a) (w 0x233a3a8c5b30cbf 0x111a3c6c529012e 0x162c25c87e78c12 0xfe419184110f16))) (q (q (w 0x141c2bc852d097e 0x1b3c00088df0646 0x140401281710646 0xcc42984ff07f6) (w 0x15bc03444bf89ca 0xc4412940698ae2 0x356c3008ce7089a 0x1e2e46b841111fe)) (q (w 0xc4430482530c31 0xeb43c5859f0d12 0x1394283852d11ae 0x94e20880250d5a) (w 0x94c30cc7011395 0x292c2508b670a7a 0x3bc2e881710d86 0xfec1fc850101e6)))) (q (q (q (w 0x12fc03484e509fe 0x18a42e042538066 0x13fc1fc84bf8c0a 0x5c4272885b03e2) (w 0x1e423c5c253004a 0x235c0f883ad0c0e 0x3bc30c86ad11fa 0x139427f83f90a02)) (q (w 0xcc03481710d86 0x94e01282530f16 0x14443d383b50c19 0x30e400380d91356) (w 0x1b3c000860d81fe 0x24ec015832302e2 0x1cfc2b785710f8a 0x13fc1fd8d230ee6))) (q (q (w 0x94c09a84e50066 0x223440481708f17 0x1dea3c8c78b0002 0x11d42c5819f05de) (w 0xd5c1fc80ef13d6 0xc8c61c85110822 0x139449d84ff0056 0x15c42b7878b0f22)) (q (w 0x1b7a177c2530066 0x14a40d989c70e62 0x14a4060855f0aca 0x30644588850e02) (w 0xbbc12981710002 0xc7c09588508dbf 0x69c378891b17be 0x141c1ab86ad075a))))) (q (q (q (q (w 0x5c4361861901de 0x94e12986df05de 0x1402162c5290589 0x16e2129c4e504a6) (w 0xf0c60f42ef8b3e 0x57637f815c8c33 0x117c1fd885b10a6 0x15bc034884d051a)) (q (w 0x140427f83f90ae2 0x6b42cb406989ca 0x141c0d68af28dbf 0x1a410185690e02) (w 0x139401982530a02 0x2014288406982e2 0x30620a5c1150296 0xa1a101c6b30786))) (q (q (w 0x1cc61e186f18782 0x1a5c0d2477b8df2 0x18a430286370b7a 0x1dcc146860c834b) (w 0x348c3e2845f0e7e 0x1dce2b7857109ca 0xc2c37f86090ec1 0x67c04b883f09ba)) (q (w 0x22342c588d9034e 0x141c3b983fb08ea 0xac1fc86cf0002 0x4d4272850109fe) (w 0x1d86019817100d2 0x336411781150eb5 0x141c1ad887f105e 0x15e407783c509ca)))) (q (q (q (w 0x1cf23c5c19f032e 0x25c30385110822 0x1e4644d8c391062 0x18dc30c839b050d) (w 0x45436186ff1542 0x1e2c3c8822f0eb6 0x11d42c58197033e 0xfe436780010ee6)) (q (w 0x139428084ff0056 0x94c0348571026a 0x1d6e3b0803302e2 0x226c0c6c7010319) (w 0x186c47f47619142 0x25443c5c11505c2 0x1bfc25084a70a22 0x167c3c585108f23))) (q (q (w 0x2d9c29e86890f4e 0x85a3c5c6ff0f22 0x120c25084a712a2 0x14f43608b6704e2) (w 0x1cca138c7750d12 0x1bfc3c588d71a16 0x9c42d6832906f2 0x5c436780010182)) (q (w 0xa343f98a9b01de 0xac117871f0eea 0x139428080f509fe 0x1d6c0198313034e) (w 0x1fcc54d840100d2 0xac3b0828d0f6a 0x1394129850109fe 0xce3ad817100d2))))))))) (q (q (q (q (q (q (q (q (w 0x181c170814b0e99 0x1bfc0d24069812e 0x1cca060c6ab0d86 0x69c3c7417193f2) (w 0x50c4eb87c2834b 0x218c08f825381f2 0x155429a854b0602 0xcc2b885530afa)) (q (w 0xe7c30688be84e3 0x4ac411801d1236 0x69c1ab8bdf024e 0x4d40778507112a) (w 0x427282710602 0x1f142aa85790a96 0x1d143bb85530a6a 0x9c62b880331316))) (q (q (w 0x152c180879710c5 0xc2306c0330aaa 0x29ec0c982cb05a2 0x284c0ba809d0786) (w 0x22c0f7891b0086 0x2f7c093812b1046 0x22541ab810f034e 0x5d61da8cec8063)) (q (w 0xfe430683010061 0x139428382710a06 0x15542bc854b0002 0x139452540318066) (w 0x18360d6820884e3 0x13942838a4b1345 0x14d45b384a10a96 0x2a92360c0330ab2)))) (q (q (q (w 0x242a399c2870786 0x1b04482854b0a0e 0x152c3a946c18066 0xc436086c30066) (w 0x23841ab874c8d83 0x3bc1808895120a 0x2d9c2ac847b0a06 0x14d42a5800109ca)) (q (w 0x1b0401881a70066 0x1d865ef888a8eb7 0x5545e0808d1029 0x5a444285290b26) (w 0x43bbc2a902ca 0x128466081150a96 0x20740b2897a8f17 0x54c045809100fe))) (q (q (w 0x1d843c583570e9a 0x69c0008507021e 0x128466081150932 0x1b0401880330eb6) (w 0x25c29481588063 0x18fe31f80328d83 0x1e5a3adc2710942 0x14d42be855304a6)) (q (w 0x94e13884a1023e 0x1d6c12981ad1141 0x22844228033109a 0x141c426875b04a6) (w 0x94e01880330a96 0x261c1c983a30dd9 0x1d3444d43938e12 0x22840df800110fe))))) (q (q (q (q (w 0x21aa376c0330aaa 0x1d3608681070256 0x1fc3a688ed02b5 0x1bb4083810d10d6) (w 0x94c0df800110fe 0xc401985551142 0x139408a8bca8ddb 0xcc2aa85590a6a)) (q (w 0x21fc170889a8e9b 0x155445081bf0ec3 0x94c3a680010066 0x1c142ca474d8062) (w 0x1d343c8c14d0f17 0x155445081bf0dda 0x94c01880330a96 0xc6c0ba89aa8ddb))) (q (q (w 0x2ad42e7871902eb 0x1bfc61788a5082e 0xe3c28189eb0c86 0x1444435801d0ee6) (w 0x139408a81270256 0x1f1c2be86c3026a 0x154c2b887c51032 0x21fc33088970a6a)) (q (w 0x94c37688ab0002 0xe3e01980311142 0x229438c859f02e9 0x182c37f8c2f07fa) (w 0x139428188ab0d86 0x434435804502eb 0x1f1c2a580ef020e 0x225c2b885350aa6)))) (q (q (q (w 0x22ac000887f0cc2 0xcc01882530dda 0x30bc30b88a48b9f 0x22ac36181750dfe) (w 0x743b9850313d6 0x1f1c09a854b09ca 0x225c2b885350aa6 0x22ac000887f0cc2)) (q (w 0x228401982530dda 0xbbc45246178062 0x30bc27e87730052 0x4d430581750dfe) (w 0x154c2b887c70d86 0x21fc33088970a6a 0x11437688ab0002 0xaa40b2861710d6))) (q (q (w 0x94c0d3854b071e 0xc445080330b9e 0x5c6380817082eb 0x5d438081b312e9) (w 0x152c12986ed1156 0x2162018c0310066 0x5d601985550eb6 0x5cc05a887510a1)) (q (w 0x6440ca8a3702ca 0x14442668115077e 0x13941ac863f0942 0x5d40d380011116) (w 0xa1a0b9c0330aaa 0x2882129c2f505fe 0xed447f87810512 0x8144fb85d9076e)))))) (q (q (q (q (q (w 0x1824129825e871f 0x59c04b838f099b 0x74c154871f11ae 0x233419480ef01fa) (w 0x152c11783130242 0xe0c0d380011116 0x144408a8555094e 0x22d431f84e50942)) (q (w 0xcc2aa817502e6 0xdac2c241738062 0x140c01687191356 0x8bc189828d065a) (w 0x262c0bac75909ca 0x14d42b885531a46 0x2c0a1b5c0310066 0xdec676438f93ea))) (q (q (w 0x167c38c83170656 0x140a253c50307fa 0x15cc23d87f3197a 0x1f7a2b9c53516ce) (w 0x15cc30e87e502ea 0x5d6272822f0a6a 0xc4019817306d6 0xdae0d6839282e7)) (q (w 0x213a2b9c76303c9 0x15e42a585070ff2 0x1c2416085948b9f 0x6fc2a580011102) (w 0x5cc019875b0b9e 0x185e294878a8583 0xe4e45783590725 0x173c0df854b0c2e)))) (q (q (q (w 0xb040b980330eb6 0x152c283860c8583 0x5cc2bc80330eb6 0x107620e85808b9f) (w 0x3474149828b0185 0x1dc2e78c49083a 0x48407e87130e4e 0x1444466832919ba)) (q (w 0x128424e84a90706 0x15643ad8b670582 0xcc29a854b0002 0x139411781730af2) (w 0xcc0ba80310626 0xc601881730af2 0x25b2019c065122d 0x214c69e8447094e))) (q (q (w 0x262c65e89b507f2 0x162444984b90936 0x10442bc85070a5a 0x154c2a684e50a1a) (w 0x5d6304844c82e7 0x214a160c3f9012a 0x942c184b90fce 0x10442bc85070a5a)) (q (w 0xc241f544a787f2 0x139425384fe8953 0x26143498a98894f 0x1c0c1d383eb0dd2) (w 0x152c2aa88630d86 0xefc28681ab094e 0x1e1c01284e5109e 0x139455f8500894f))))) (q (q (q (q (w 0x152c2aa838c8b03 0xc43c3884d0b02 0x20ac03d8852871b 0x160c1fc819f0972) (w 0x14b427284ff0b0e 0x1ee20885790a0e 0x5a410189f902fd 0x180404a89ad199e)) (q (w 0x126448c885d10a6 0x1394077828d1316 0x10442bc85070a5a 0x155443186c30a96) (w 0x26d4160885282ff 0x65c0cf882b02fe 0xe3403d855502e6 0x2474091850d0822))) (q (q (w 0x942968787094e 0x15e401884e50a0e 0x5ce09a858080f7 0x1044457809708b1) (w 0x1bca0bfc4b907f2 0x65c3c742c18962 0x141c49d80ef0b0e 0x158c150438d8af2)) (q (w 0x23438a881488b3 0x6c41df81530102 0xfac50a8af4894f 0x1aec44a8735074e) (w 0x129c3a583130d12 0x10044428d5b0b3e 0x160c24d84750f8e 0x22040d883bf0a1a)))) (q (q (q (w 0x1c8c3da871901de 0x139428084ff0056 0x1a2c32e8be4894f 0xe9c5a783eb12a6) (w 0x152c2aa88950e06 0x48c1df81b1094e 0x220448e81150242 0x129e018807b0002)) (q (w 0xd6448e81150719 0x16b429b8688871b 0xb469c85cf8e46 0x185e4c688cd0a06) (w 0xc4c04b815301de 0x6c415f88ab11c2 0x45409081230cc2 0x15e42728507123a))) (q (q (w 0x129c1c6855506b2 0x160a1c6c03100f6 0x139427f850d02fe 0x158c0b482a882ff) (w 0x112c26284cf0542 0x1ea31fc0970c12 0xe34253803102fe 0x185e189861682ff)) (q (w 0x21e4359850913f1 0x262c48c863f1172 0x129c30b80ef051a 0x69c09081150d86) (w 0x14344578411123a 0xc0444b84e5045e 0xc42a58555117e 0x5fe1c6807b02fe))))))) (q (q (q (q (q (q (w 0xcb41958a6d0b9d 0x1f64260438d8a06 0x67c65e84750936 0x24ec2c184ff0b02) (w 0x1394286804f0b0e 0x69c15f44a7923a 0x141c44a88ab057f 0x1d4c43f4509822a)) (q (w 0x15e415f45cf8d86 0x187c43788a48c7f 0xa42dc85bb0b3e 0x16e62a584fd1752) (w 0x112c0cf84dd1061 0x1c6404b86091126 0x140c1fc83fd1136 0x104430586ff0b72))) (q (q (w 0x484272850d009e 0x15e428485cf0c7e 0x129c2a580010aaa 0xc448e8115026a) (w 0x1426283807b02fe 0x24842d180a1081d 0x13742f0808901a6 0x180435986450616)) (q (w 0x24640cf8913108e 0x69c38c898b1126 0x48430b80fd197a 0x444a88e1012e) (w 0x247402785550822 0x129c28484e50a1a 0x1ec09a803102fe 0x20bc0cf88928b73)))) (q (q (q (w 0x3bc07e8cd90e32 0x48430b835b034e 0xf142bc80010a0e 0x13c1918555022a) (w 0x1424272850d123a 0x4d4018817f094e 0xbcc4fc45bb80f6 0x134405080d30306)) (q (w 0x317c5bc800885e7 0x224207843289a3 0xc2c26e82f30113 0x24e430484d11082) (w 0x173e28380970dfe 0x14ac41b809102a9 0x24640cb819f0b9e 0x32f438c898b1126))) (q (q (w 0x48430b80ef01fa 0x104408a85790a0e 0x247402785550a96 0x129c28484e50a1a) (w 0x1ec09a803102fe 0x16da03dc5bb0b72 0x594154417f83a6 0xf4e29f83d2894f)) (q (w 0x141c2c0854b0c19 0xc403d878710b2 0x141c15f888a8a13 0x4087879a857f) (w 0x129c40e452b834e 0x54c03f808b0d82 0x14ac087854b022a 0x26a2295c1a7022a))))) (q (q (q (q (w 0x43c3bb453f85ba 0xafc0d3852b06ae 0x152c48e81150002 0x59443542bf82e6) (w 0x54c154808b00fe 0x226c294894c8553 0x41c086886b00fe 0x1d82154c1bf0552)) (q (w 0xaa43c881bf0002 0xafc43f88a1037e 0x247408a81730a96 0xc403d85090002) (w 0x1364304867882e7 0xafe208850c8553 0x2162284c02d1a71 0x14ae03d80310f0e))) (q (q (w 0x154434485ad0b41 0x140c286802d0daa 0x16064c6832b0a02 0x1cac3c7890501de) (w 0xd645fe83130362 0x222c2728507116a 0x16cc69c45a18002 0x1a0418b802d0db6)) (q (w 0x1394195832f0a06 0xa2c06183308b73 0x129468e80770526 0x33743f0841d0936) (w 0x1d7418982110652 0x3f438b87190e52 0x13941c185b901aa 0x84602781350002)))) (q (q (q (w 0x1404196838d0a11 0x1afc3c043318a06 0x167c334845f0d12 0x77c194441d8826) (w 0x134447f44a58702 0x13941fd84a5083a 0x1c7c65e83130822 0x30447e44d181fa)) (q (w 0x444583f909a2 0x2a420e40c1920a 0xc4c27284a50b3e 0x34741bd8780883b) (w 0x107461288fc89a3 0x13fc2a5861d1ab6 0x1c7c48284e50182 0x235c65e87e501fa))) (q (q (w 0x84418981210662 0x168448e850d009e 0x1ec01884e50a56 0x26141f540c182e6) (w 0x64430c8a3702ce 0x1c2408a8741077e 0xc43c3884f123a 0x9601280c100f6)) (q (w 0xa5c3ed847d0801 0x1b3c19184e509fe 0xde4651885a852f 0x14042a5832b071a) (w 0x152c104433190c6 0x6b403d8507052e 0x32f43da87870182 0x1394286804f01fa)))))) (q (q (q (q (q (w 0xc40b98025123a 0x15a430c81708413 0x82443181718e02 0x247406081ad022a) (w 0xcc2104c0310f0e 0x484104832b0706 0x143402787870626 0xc42728025123a)) (q (w 0x5a012c0c102e6 0xa7c05d81830ace 0x5a41f5828705ee 0x1be425a8a3702ce) (w 0xefc4cf86190322 0xe4a05dc8810e12 0x45405d82e1037e 0x3bc0188001123a))) (q (q (w 0x2ee0608025037e 0xc427283130b01 0x82605d817300f6 0xb4148838d19fd) (w 0x263419585010a06 0xc4c117891d0242 0x427280bb0412 0x225205dc1730062)) (q (w 0x5c41c8420982e2 0x45400082110412 0x139428681a701de 0xc405d891d0182) (w 0x306012807b02e6 0x33fa0b8c0170cdd 0xcac1c6802d0702 0x140c1898121131a)))) (q (q (q (w 0x13c10880c10a02 0x9405d891d0a1a 0x4272807b02e6 0xaec10b40258062) (w 0x1ee09384a68063 0x228c4a486050ce5 0x3cc07c87228177 0x2a62cf80a88183)) (q (w 0xca20b9c1f118ed 0x131c2cb4209852a 0xa5e0df82e08423 0x2fd214fc29103c9) (w 0x1f3c281890901de 0x217c08780688663 0x8c1fe8b3d1212 0xc6c22e8843035a))) (q (q (w 0x144430986150d12 0x23741fc890109ca 0x15541bc833109fa 0x224430786d90db6) (w 0x1a2418888a70002 0x9430984e50c2a 0x24240778c7080d3 0x2a42198c7cf0a06)) (q (w 0x3bc015833d02fe 0xe36645893a82ff 0x2454356833102fe 0x224422b860f00d2) (w 0xc6c18888a70002 0x9430986150d12 0x1abc484406989ca 0xa5a198c7cf0662))))) (q (q (q (q (w 0x1b642aa8901021e 0x140214bc6150c1e 0x24543568c8b02fe 0x45408f885f052e) (w 0xc6c22b860f00d2 0x1a24188833111ba 0x444886130c2a 0x1a601288a709ca)) (q (w 0x240459e878d10bd 0x183c36c855509fa 0x401288910c2a 0x14044f38a8882ff) (w 0x1b0c3568c8b0406 0x12c487817f122a 0x48c2888411082e 0xc4419888dd00d2))) (q (q (w 0x224430986150d12 0x9445384e50002 0x152c53583a080d3 0x24243578c2682ff) (w 0xe4607784fd0f9e 0x5044eb80231085 0xde42aa83910a06 0x117430786db0db2)) (q (w 0xd5c42f8271023e 0xc440008891114e 0x185403486890636 0x1a6012861309ca) (w 0x74c0f883ff1211 0x3bc1d6833e8723 0x1a448a838d0d5a 0x139430a86890622)))) (q (q (q (w 0x224445383910c26 0x5ca034c0250002 0xff448a89090d5a 0x23746ad8601052e) (w 0xcc42e983f9121e 0x1a2418883470a1a 0x247408a81210246 0x184422d861509ca)) (q (w 0x1e1c42f83570c26 0x9444888a700d2 0x139463240018002 0x401286130c2a) (w 0x9614c87c88003 0x178a034c0a302f5 0x282457441738c92 0x1c2c5c64297850e))) (q (q (w 0x22c03f88228663 0x49e0938816871b 0xe460878a13066d 0x33f21c9c0511ab5) (w 0xfe2e185bf007e 0xcdc18e81e9050d 0xffe50983a18676 0x10762b085670031)) (q (w 0x2b0222bc2d713f1 0xbd4556445d96de 0x100c2e044a78c9a 0xb3c37c45098c56) (w 0x279c129864d04c6 0x14ae1ab859b0732 0x269a2c0c3c104a5 0xe8e51b83a30c9a)))))))) (q (q (q (q (w 0x27e4129864d0175 0x113205dc6cf0736 0x4ac3e642bf857e 0x7cc20385c08b37) (w 0xb44e245a18c0e 0x1a2c34b85c28b73 0xd3c25083928b77 0xe4e2728511123a)) (q (w 0x72e69181cb1401 0x9842e7c2c70449 0x8141a7460b84ca 0x185e4c584fe8c1b) (w 0x18762ac85511321 0x2d322d6c5ad0a05 0x10ec312463f8576 0xf061e08a148877))) (q (q (w 0xfba32ec4cf0cf5 0x34220dec1bd146e 0x332a330c4170826 0xb4281466f842a) (w 0x1d8a35fc32d1a72 0x7942a681630e9e 0x484071838106f6 0xcac19685010006)) (q (w 0x38e27283130d7e 0xcac196838103c9 0x1bb662881e48d83 0x1da2179c56b05e5) (w 0x94c3274729876a 0x57a1cdc39b13f2 0x3ec60d464f8766 0x15ac22c472b823e)))) (q (q (q (w 0x1d060cd8a1688b3 0x31ca17bc2f707d5 0x103c225474b8336 0x1d3631883ba881f) (w 0xecc1f481971261 0xc4c1958d2706f2 0x1d344bb474f81f6 0x191c33c47538012)) (q (w 0xfac54c8af48eb3 0x1d8616385e68eb7 0x1914004874d0ce5 0x7ec2e1474d96e6) (w 0x1742f24769880e 0x17ac3a6885c8ee7 0x131433d47778002 0x1b1457a840313f6))) (q (q (w 0x31723c5c5bf0b7a 0x1a743c5478d8d56 0x18a43558aa107c6 0x1d362f5874c8f17) (w 0x1122329c6531add 0x2bd44cc444986b2 0x18a455083951516 0xe5636185eb10fa)) (w 0x1d341ca84db111d 0x21fa3bbc0010eee 0x223a3c7c8a30be6 0x395872a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(2,17614299400529598587940015374877212676),(4,16980435134),(5,1040449724912705683),(6,25994192743172843956649988),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,657604719426961424),(18,32947139582506186584784942),(19,8412530502476195242009),(23,1139545958608519357),(24,10847144917140509089798),(25,7969898772232432918537),(28,262461424171356899302904479748),(30,9002857885867424759941),(31,73753035317191153793925269),(32,454899300049461268),(43,7969961801733610045575),(45,1035941177416278159),(49,68725181653069),(51,1153049061848850608),(52,6936754982421592703109),(61,990879889220599955),(68,315820256432429001266422416430377523617928),(76,16779108542),(77,1112492474403037332),(83,1013416031178530976),(84,3837386693624248025165),(87,932341890627543180),(93,77380587359116861176053812),(95,140753998717118),(96,1842018978516606982),(98,106115221495961),(99,1787976882365546500),(107,10404378035472652779547),(110,123708011618473),(113,2028481147030061222041886254071814),(115,87970930647182),(118,14429888659),(129,14610298723676822290476),(130,2619671858843062804484),(147,8412404431376664789092),(155,139104597278908),(158,9445602263833815384224),(165,4706016739187171406784139084095570),(174,139103590490308),(175,9445602264932790042685),(176,1153045213155164313),(181,137453719216275),(184,981897982156013608),(185,9076843046387410395302),(186,7969898772232433639560),(191,626464460151208101661326876754),(198,139103322054809),(210,67707741933638031909240980),(218,106115221594272),(222,9445602261634255274137),(224,106115489234960),(227,4612122914324849532953),(229,65803398119358245669280176910197424134),(230,56631627399206),(231,60480052568102),(232,11073396756),(238,1135026966690889852),(241,10773132750418941878276),(242,10773348923201055662084),(243,10773348927599370608644),(254,604186074354943536044875022504),(257,16779108527),(260,490925348289396781),(261,123709555343513),(264,1153045214430617760),(267,10847144907794660253702),(272,8523409190731656921241),(273,468430992672546863),(279,47834259169287),(285,12953575613),(291,3837233542096905895941),(292,14647097629632178044934),(293,1108012517094400198),(294,722988418740655753939327975428),(296,118761685827737),(297,12483698857),(299,15089936610131060293671),(308,9445602264933327044669),(310,129757875929257),(311,16980435125),(312,47834460635161),(313,3689691126247949672454),(314,1035947774888738918),(316,1135033008500580391),(318,56631627014151),(319,139104731537598),(321,110016861721360227189096492),(322,140754468741301),(323,12483674284),(326,1842020082055028757),(331,103366241140908),(335,10773348932546904498180),(336,981897982156210240),(338,563017030409134125),(340,9445804946159153053865),(347,9076870070734356611241),(350,3355828239),(351,574469467639149535459931775058),(352,1153058960070795463),(354,1013420430231675033),(360,113260906021007),(362,10256777048638680662034),(368,68009493705636830541693076),(371,1139536064882180192),(372,123616465476733266517180420),(375,468430992873914404),(377,626459624743009982783289434248),(379,77378373754336014845083793),(384,16980345013),(391,574473396463276071850569334837),(394,16040599728),(408,1139548160047980764),(409,1013420428889301125),(410,7121289990348714901657),(411,846777897163456660),(416,2028401911310838193864330094723078),(417,140750441922736),(418,1581225),(437,123708011643049),(439,2097327),(441,9298023808193998979227),(453,981897982156111924),(454,9297920205609078169724),(455,477429394961539092),(456,828761848916770969),(457,30830818516475327010717700),(458,77380587543771592656756838),(461,77380587570814633515655337),(464,73751411801025943365296276),(465,77380550659309887624290480),(469,869278299288141848),(472,4161232934),(477,12953575596),(480,12550668438),(489,257522661737749244834262409248),(494,436884902143983641),(495,14942326625993236824068),(496,1787946645930016772),(497,1153060608197230779),(504,108311694327940),(505,109411205955716),(506,116008275722372),(507,124804368744580),(511,9002839869819178000532),(517,112163609419908),(518,125357748953220),(519,574473094674898860917516206212),(522,68725584339012),(526,123709890871443),(533,972895730904801415),(534,121509256011858),(535,963883583378350214),(536,1035941177416278150),(537,38552277361872608571644550915801882760),(540,68726054076475),(541,32947139744644019507281964),(542,617050326775963686),(548,1153060605781155993),(551,70125630574459423940616337),(555,139104261497021),(556,1139532215585603648),(558,17181884588),(559,1837526928123871308),(560,1135034664748851407),(561,112709740839044),(562,1949889),(563,113809252466820),(565,797227850733527078),(566,120406322233476),(567,563003284902903825),(568,224307217989731),(571,12953395353),(577,53881573171238),(578,57181517570055),(583,1153060606586691772),(591,3837386691975785865248),(594,454899300049502253),(595,9445764413762506711209),(596,9445602264933595422880),(597,17181761726),(607,1139536612960837796),(614,7416428880081804624008),(616,549913919243582615682515474374730478403590),(621,140750441750681),(624,2398355985748044619813),(631,468430992672219143),(644,1044961021390299300),(650,53332488609824),(652,118761685827734),(655,118210990121095),(661,633901773232309820696439193736),(667,1837536825943236669),(668,9076870067985376272585),(669,52232909922324),(671,105015239254048),(685,15504023718),(686,127008023060630),(697,14315123785353289572356),(704,12819243177),(706,3210102791484442050579),(717,1134991228871409788),(720,1062975419631083653),(722,127008761372873),(725,140754468913359),(726,3726688205987186515988),(732,3136216737647807332357),(733,1112516666678870180),(736,1062977070777794724),(738,73752924623204367514050724),(739,131401304367238),(743,126455716831366),(744,454914145603756037),(746,74357203016034098152145046),(749,1108003719927611415),(750,32947139744651717431042052),(751,65289336752464527927345286),(755,1071984270166769830),(773,70126183868677649702387846),(774,11207589910),(779,123314344747331700847657028),(780,140749233717398),(781,17181941991),(782,309517049787042102961060036652),(786,1639370194458083372),(787,1436703261813415940),(795,125907236135081),(797,1135037413527748780),(799,3910998008641286930471),(800,1153060055823646822),(801,201218077605934),(807,9445602257235134111805),(809,1139537712271311023),(814,9445795942808457650352),(815,563000534983155748),(816,262474421489161483201370275844),(817,609123927916993239555825434662),(818,8043748802220925706372),(820,56629211316271),(821,563017030878896181),(822,9076770979996205637767),(823,262474420308385197304903254020),(852,1076486768202145926),(856,3837377684775725506565),(863,247613700556247612207537471494),(864,722987208486467894123423760388),(879,140752589652176),(881,262460819450183666109136388100),(883,292768064666509353),(885,1153060608667254972),(886,262473513614020486333089488900),(887,382838957635182617),(888,12819218604),(892,17181819070),(893,108313439240333),(905,213856219611140),(906,104464343285907),(907,216055242866692),(908,218254266122244),(909,414377898519330836),(910,1751958533056086060),(911,222652312633348),(912,3318039),(913,224851335888900),(914,11207688245),(916,1819512527936544812),(917,3579060210200840937497),(918,3350793),(919,2662693),(920,1564844),(921,837764099429548167),(922,17247993920),(923,1134975282529509415),(926,8560194582591139094664),(927,3252501),(928,436871705521209361),(929,3318037),(930,3350805),(932,64987179224159199817810068),(933,436871705521192977),(934,1153060608331489385),(935,77378373727258884964786201),(936,37782953708079374922121269),(937,9445872510600937480380),(938,67623992074276),(939,3318043),(940,9445777927860393730224),(941,77380476696672316262072480),(944,8781695141206178537647),(946,1031447471111061600),(947,3252517),(948,73753035317191153861173381),(950,3210102802481303166980),(951,3186983),(953,74357498236005667501695111),(955,77380587377088373229002776),(956,1769972931565568044),(957,17181819052),(958,1783483730447679532),(959,139104597278913),(960,1819512527466643500),(961,1842030525603495980),(963,51682885672985),(964,563005484933021741),(965,77380587552798585336111292),(966,1139538264443338916),(967,1026919682362122292),(969,1153060609203863725),(974,436884902009765913),(980,4612176961917619044372),(982,3219781),(983,105561505751093),(984,302090316577803481804960055340),(985,1099008066954502340),(987,1152978686124277801),(989,3252551),(990,3285319),(991,3318087),(993,20605184100368234123130370946324545540),(994,1824016129241759820),(996,32038895677780574549164076),(997,222108194734179),(1000,8412620617903479332964),(1001,33539064479766),(1002,32947139744651717431099436),(1003,3318097),(1005,563009333223759925),(1006,14905446628856040955950),(1008,14610384314611744284750),(1009,1044962122512515238),(1015,3318111),(1016,1031448023216103557),(1018,563017030140862524),(1019,1837536825943212090),(1021,563003286044188704),(1022,118210251685995),(1023,3252585),(1028,16980418741),(1031,80273342496875),(1033,32040223973969267557703701),(1034,756685010740740136),(1035,1026900988382969956),(1038,109960961769604),(1039,80273342496852),(1040,864771401797632064),(1041,1134987379439861884),(1042,963850593599782998),(1043,1035908187637710950),(1044,684627416702812184),(1046,1040432680737775752),(1057,29017724957488105341894660),(1060,1031423831812808851),(1064,1008886589873487968),(1072,68725584339004),(1074,59380540940324),(1075,68726255427661),(1076,127007351972033),(1077,810728206269186100),(1078,9445872513896452366510),(1080,60480052568105),(1081,563007134804648013),(1083,16980304053),(1086,126459138875433),(1089,3984965149811403989012),(1108,8302025742748017164438),(1110,495453140528185385),(1121,9335097462319832539309),(1122,125357748199465),(1123,120411020517574),(1124,76169742915970285777748092),(1125,1035953268285317136),(1126,4026966036),(1128,2109620692289712716710386317246500),(1164,463924093772251215),(1166,51682885672982),(1167,563009333223923780),(1169,1842020078028251140),(1170,1013428127551529110),(1171,46733271146521),(1173,118761685926086),(1174,468430990793293846),(1175,382835107532316694),(1176,47830903496724),(1177,17181819091),(1178,51682885484569),(1179,4161183766),(1182,118761685926038),(1183,118761685926041),(1184,846776246486589580),(1185,84122774044756),(1187,126456656355462),(1189,1134995625105686592),(1192,495453140528439366),(1194,855780697969049742),(1195,3911137635074820390988),(1196,9335097446924455215249),(1198,139102986444981),(1199,1013430876934512800),(1200,123709823844545),(1201,118761685852295),(1202,17181761708),(1203,119307280056406),(1204,140754267586753),(1207,9335151507164830122180),(1208,55528894308372),(1209,833265441161150488),(1211,1153060609204256956),(1215,1026943867390058592),(1217,3172948079714691497988),(1220,4612122903329531928601),(1221,15053020599040051159118),(1222,3557064724),(1223,1153060608197492924),(1224,32039854985043497118449708),(1227,968384434159108228),(1230,1153027619828400281),(1231,123708011364494),(1232,1153051262550073520),(1237,5838979091),(1239,105015844151461),(1240,1153060607593390268),(1241,140754468577468),(1242,47834460618772),(1245,725163659089313856),(1247,9445872507302470000848),(1248,1139534415481462938),(1250,382843355748802580),(1251,1153045214162190489),(1252,140753998692475),(1253,1153060609606820021),(1254,8560194581487600410695),(1255,84122774044758),(1256,127007486173270),(1257,64987179116064012466552977),(1258,9445723863218750521408),(1259,47830433603591),(1260,74357940935341590908985522),(1261,45633759518740),(1262,810739199237718068),(1263,32040371606481295229919270),(1264,140754468913390),(1265,4501446957881608257557),(1266,8560302678878136615108),(1267,139100905971886),(1268,4026966052),(1269,32040223973969267557703684),(1270,436899746759057425),(1271,16980336855),(1272,495452590436589606),(1273,76473561146694288360972484),(1275,4161183782),(1276,16980091054),(1278,604186074354943536038968729682),(1279,3837377660034230853670),(1280,51682885673030),(1281,77380034150470326601253037),(1282,1153052362061512877),(1284,16845750444),(1285,562985691106377760),(1287,114905475416096),(1288,130300517498972),(1289,12685058222),(1293,262474118076930293647676858374),(1294,563017029335531597),(1295,81919790981188),(1296,1040433780048076967),(1297,46732801245209),(1298,1026930671908069381),(1299,563000535318700052),(1300,4612100396326712680473),(1301,475423382946137693177195593753),(1302,7121298999747529801761),(1303,495453140528119846),(1304,563009333223923732),(1305,468396903785209861),(1306,106115557138606),(1307,12953559214),(1308,68725651431484),(1309,563000536661000252),(1310,14765744338),(1311,1153039715060351136),(1312,382835108740366361),(1313,8523409190730717511876),(1314,126457260343401),(1315,981902380337037398),(1316,1153045214430568601),(1317,47834259308569),(1318,3910998008641085620268),(1319,135255903920318),(1320,7895855029175781105673),(1321,140753931919567),(1322,22542136057863),(1323,463926290513469476),(1324,12818104342),(1325,3557081110),(1326,47833453740054),(1327,238708374114467845),(1328,563000534983155732),(1329,238708374114582547),(1330,7674624745369370738828),(1331,468429893160902701),(1332,16510730427),(1333,81919790981202),(1334,454892702778163205),(1335,292766963879641105),(1336,1837520880809984078),(1337,454896551270432809),(1338,1153052362061488304),(1339,563017029469773901),(1340,14905446628855839596585),(1342,7674638264415596716168),(1343,8117414164280642797713),(1344,8523413684433733386406),(1345,1040451924943102153),(1346,77379554359467530802897044),(1349,139101174472878),(1350,135255903985854),(1352,3689691126247949647876),(1353,1153045214162182304),(1354,7969898764533436194949),(1356,1126004373065261234),(1357,192420978090061),(1358,126457259827241),(1359,105014636109975),(1360,1153060609606852796),(1361,9076843046387410083975),(1363,139104731644129),(1365,1022418282630906004),(1367,7932928701997742456968),(1368,127008023060648),(1369,1031425481885761669),(1370,495453140528439334),(1371,70126220906302428157116551),(1373,135255903707313),(1374,140754468692149),(1376,140753998561452),(1377,9076870068535266418886),(1378,4612172464368527310884),(1379,140753998692524),(1380,91266646589540),(1381,140754267586623),(1382,2990417),(1383,9261364533069014925476),(1384,16510361772),(1385,32039670540121858879045636),(1386,465521072037195040879723323460),(1387,140754468913342),(1388,37480611392548597437677612),(1389,218254736023556),(1390,9334975842585475760268),(1391,495453140528414761),(1392,50583642480708),(1393,815233455163998292),(1394,382828510462550021),(1395,121509458256037),(1397,3837377657284981891077),(1398,16980025517),(1400,106115489988768),(1402,12953534641),(1404,436884902143926289),(1405,27491079413798),(1406,490942942623146004),(1407,56628204453895),(1408,2150190451166439119284305637031940),(1410,2072807),(1411,4160954387),(1413,53332421550148),(1414,140754468659390),(1415,4094124070),(1416,17181818943),(1417,47833453936665),(1419,855771900198133895),(1420,17181819073),(1421,16980304065),(1422,9445872500154435895448),(1423,1153027620231151761),(1424,468430992672604201),(1425,77380587633871627382005948),(1426,56631627472937),(1427,7674638256168252801157),(1428,1153048511958818992),(1429,486445941273698340),(1430,27490542338055),(1432,468430989384081446),(1435,1026940575633997924),(1436,6494033124651959435400),(1437,1837515932202229766),(1438,47830433693704),(1439,68725651152941),(1440,563003285440167968),(1443,68726725025851),(1445,8389484636),(1446,3910998008641286946860),(1449,807170154911494033511581073447),(1451,68725651284027),(1452,137454927143102),(1454,972861642084851847),(1455,1010191112170163812991679184928),(1457,12953551024),(1460,120410953269398),(1461,9445840982105078423750),(1464,1126035160666005694),(1465,15503728817),(1469,3911115112128344326160),(1470,77380587633871626241040558),(1472,64987179156600257604927636),(1473,468400752277233669),(1474,3099287203109908037636),(1475,16980558062),(1477,9261364504478491115668),(1478,1153060609606852828),(1479,1837521430901375054),(1480,1108003719926571031),(1481,70125667467949770584162437),(1482,262473817100029646078455365636),(1483,16980304062),(1484,1139542110049312935),(1485,1062976519612530857),(1486,137997098778716),(1487,12953452605),(1488,68726725247067),(1489,562985690770808864),(1490,20771337617170998147547140217255280644),(1491,5838782483),(1493,74357498236005667501834374),(1494,9445872502353056833712),(1495,8560262142083443769477),(1496,12818202662),(1497,16912310364),(1498,1153049063459520688),(1499,486445941273698372),(1500,70126110225837986101665990),(1501,12148154513),(1503,1576312652513886279),(1505,1040450275608019076),(1506,105784551419033653483290646),(1507,4575283473772683313201),(1509,262472306053458115184344793110),(1511,51682885287961),(1513,7181320245),(1514,292766964148019217),(1515,1108009217821393049),(1516,9445777926760882086064),(1517,4021840609817492029444),(1518,292768063793922070),(1520,3837386693622905561120),(1521,1067410293204492356),(1523,269901155104287026273338302525),(1525,7785431306752970793092),(1527,50780529785106249844572200),(1529,14315123789751604518916),(1533,65289927187903518518485139),(1535,7674638263316085088392),(1536,15101296785),(1537,9003056068993060610221),(1538,9003074085041173471396),(1539,6789122479188201316485),(1540,815243901531111464),(1542,756656420283547670),(1543,9445795942809799827632),(1544,563003285842878496),(1545,563000535318634528),(1547,1153045214095024288),(1549,436884899660742676),(1552,1153045214430683337),(1554,16980418780),(1556,1008890439305035872),(1557,9076843046387410657481),(1558,1044962122311262409),(1559,17181917415),(1560,53881573187643),(1561,8781695141208057897161),(1562,17181565118),(1563,722988418703555085364703068164),(1564,391841756427231236),(1569,123709823778976),(1573,16980557999),(1574,7969898747490334834833),(1576,1319612968828518444),(1577,7181320242),(1578,1153045214430625985),(1579,1153045214162190481),(1580,1108004270019068039),(1581,562996687028002841),(1584,9445804950007913455761),(1585,8254898198),(1586,67076786634805),(1587,292763115857453076),(1588,138003206561927),(1590,1013428127148482695),(1594,9445804952206936891567),(1596,120960977617050),(1598,65289669010057028514816133),(1599,8781695141207319584934),(1600,1108005919353659527),(1601,562985691106394148),(1602,118211594469526),(1603,923334691372802184),(1604,140752589529248),(1605,16980025437),(1606,563017029805154349),(1607,2597141),(1608,16980304047),(1609,1062977070777794597),(1610,1049465172316979241),(1611,1153049061916008624),(1612,563003285440184388),(1613,1108005919353659542),(1615,65289410679057909309161607),(1616,8449622206189340754073),(1617,1139536614907412668),(1618,201218077605927),(1619,70125667467947571225632921),(1620,118761685434515),(1621,140754267521239),(1626,119860593524820),(1628,2150190453282059294599408634609668),(1629,53332622811168),(1630,1842018980395655174),(1631,30829305680793252013326340),(1632,47834460635158),(1633,1071984270166999238),(1634,127558852591782),(1635,123708011675824),(1636,123709488111800),(1637,32038674249289996760563716),(1638,563003285440069692),(1639,981897982155882520),(1642,8412679160296561352741),(1644,554661821920322225003855773841),(1645,15504023750),(1648,1837536825943253050),(1649,563000534513369133),(1650,563000534983090213),(1651,47834259144711),(1653,1639378441399214124),(1656,127008962699465),(1657,70126220951342272520454278),(1658,7969961814927749578888),(1659,1475820599486753849348),(1660,9002961468658854166676),(1661,17181425775),(1664,1130538760830238870),(1665,9076870059187202670742),(1666,1008926177124515936),(1667,563003285574426644),(1671,828746454143238280),(1672,140754267463870),(1673,495453140527923222),(1675,454892702778335252),(1677,1067474069577007252),(1678,247606143699950350403966746630),(1679,65289410719601851297374341),(1680,1918569482702643314692),(1681,14610298741271156154444),(1683,47832916992025),(1685,382835107062530056),(1686,441397847687389234),(1689,563003285440184340),(1696,468430989316923400),(1698,56629010014249),(1699,262460819671553603842240454660),(1700,1108020212937572502),(1701,436899746758729745),(1703,46732801286149),(1704,68726725238869),(1705,68723436593172),(1708,137454457462977),(1709,3763487110841554223108),(1710,51682885648403),(1711,68726725247027),(1712,563009333223735334),(1713,391851653038546966),(1715,15089914069593136472110),(1718,3173191300482848571396),(1720,549493036447842323),(1721,9999712309),(1722,109414158901383),(1728,2535563670948496279325650048204846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080911 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216a3bbc7030eed 0x22323c8c8530f16 0x11243cbc8850f16 0x1cd400085eb0f22) (w 0x1b3c00085f10bda 0x27f2224c3a70eee 0x263c550854b0d3a 0x194a3bbc6ab0c52)) (q (w 0x194e54583a50776 0x2eb23c5c6030f15 0x1d341ca479189b2 0x1e6e00085f1044e) (w 0x6400980171039 0x1d342f683948f4f 0x249a1cac5eb0f2e 0x26d214fca23053e))) (q (q (w 0x1d3a3a6c98d0b62 0x1e6c09a887f06be 0x2572224c3450892 0xe541a984e502fe) (w 0xe9c3cd84490002 0xf8c57a417f8e06 0x1b1432382a0872b 0xa6c2478aa10ce6)) (q (w 0x16fc0fe85bd0546 0x22e435586290b46 0x89c2f985f1116e 0x1d3400044498bd6) (w 0x2a841cd8458891f 0x17b445b89d50c52 0x17ac367861b1172 0x436184491102)))) (q (q (q (w 0x28840b9439b82fe 0x27ca224c6b3050e 0x13143ac461b8806 0x133c317867a8e9b) (w 0x1b1c129874d0542 0x22bc45c8c2f0d8a 0x17ac2f985ed1102 0x19c23a6c17f0002)) (q (w 0xa1c1508649098a 0x18a455083e30d8a 0x19cc21a87608543 0xa844f386490ce2) (w 0x168c46185bd0806 0x17ac2f888af1172 0x1332150c6290d5a 0x19cc33d8b990886))) (q (q (w 0x279c1cc82f5115e 0x12fc2df869d1542 0x18a4150888103e2 0x42f5874d116e) (w 0x5fe1cd86ad02fe 0x5fe0bf86cf0e69 0x29f2150c631050d 0x5b42a4439985f6)) (q (w 0x19ca0b6c6910d1a 0x17bc595439b858e 0xb4e169839a87c7 0x16fa039c19f00e5) (w 0x19d20fec1fd0536 0x17dc602439b858e 0x192609d88588887 0x1b9225dc4bb0b11))))) (q (q (q (q (w 0xca231ac6350ad6 0x148c541467383aa 0x14e635b85388d8b 0x142229bc6d50a6d) (w 0x1c042d545098c06 0x1d3638489688b57 0x1e423a7c6af0ed1 0x17f461547598e16)) (q (w 0x18d635586348ec3 0x16123b4c5f11a81 0x284c14b45858636 0x129e38284a6852f) (w 0x2a123c8c5f30471 0x84c59847978e12 0x2fe1df80be8f37 0x2ea179c09505e5))) (q (q (w 0x76c52b40bb8dfe 0xe8e38383a28f8f 0x2e920a3c1470295 0x12c139414b95a6) (w 0x1616276858484e7 0x1ea110c5250441 0x1c1c05f407b820e 0x2ee1d680ba817f)) (q (w 0x26a1d1c3a70745 0xa8204dc3ad021e 0x27e437486eb0d8e 0x19c2c086f88d8f) (w 0x180c4b745818c96 0x1f3605881928dd3 0x6423e7cb2312ed 0x6640a147d982d2)))) (q (q (q (w 0x194225407180e2 0x21c23f2c1430fbf 0xbcc04447e78c7a 0xbce26e81a9012a) (w 0x223a1d0c9e70741 0x1fae43e888d0bda 0x10d621a84870815 0x1fb60008b050fd5)) (q (w 0x42f581fd1341 0x1fb42d186290d56 0x1a540b941fd8dfe 0x279c2a582d3171a) (w 0x16f41fc877709fe 0x1bfc31486ab0b46 0x42f584e503fa 0xfe40ae41fd8fda))) (q (q (w 0x2914612854b09fe 0x1fb400084e503fa 0x94c501844883fb 0x228c2f688a485a7) (w 0x232c18582f28893 0xacc1ea819f05e7 0x1c7c39489f7197e 0x3bc07a80fd094a)) (q (w 0x23fc247822f0626 0x141c2f6890f11b6 0x7f411385eb09ca 0x1a560bf80010892) (w 0xa4c23a80c305e5 0xca403b8a910516 0x1f7439384ff0156 0x1c4c4c5873909a2)))))) (q (q (q (q (q (w 0x3f465e87190e3e 0x38c33480ef01ea 0x1cac117831311b2 0x241c48488fd1232) (w 0x17ac27285070d2a 0x2c1422481fd044e 0x23fa055c17f0002 0x63442e40e392fe)) (q (w 0x17b446d848f01f6 0xb9c36f418d8002 0x1bfc0c688d909b2 0x2c1422480ab0af2) (w 0x152c61240ab8002 0x2ac0c6c4e509fe 0xb9e1bc89e88527 0x12fc0e986ff12ee))) (q (q (w 0x1aac0fe829307f2 0x19ea149c0ab0c52 0xbce1eb82dd141e 0xa4c37f80bb12ed) (w 0x2ac31486ab0b4e 0x43c1ff40ab83fa 0x15c44eb8d5a8177 0x1e1c08f8a4b0286)) (q (w 0x139407980f9033a 0xe8635683a08527 0xa4c23a85ed1521 0x292c0a1858b0096) (w 0x4079819d023e 0x139428084ff0056 0x216c2f6885c8527 0x232c048852a87ff)))) (q (q (q (w 0x19e425c858b033e 0xd5c1d082f50c9a 0x1404077829307fe 0x2c1437f80e31916) (w 0x5fc00085eb09ca 0x6320bfc0ab03fa 0x2ac0f884bf07f2 0x236a0bfc1fd02fe)) (q (w 0x7f646c818d8bda 0x5fc38582850155 0xcbc0f080388157 0x17cc44140418082) (w 0xa16059819482ff 0xe862af85651969 0x1de2247c2c9050d 0x32fc3b884ed18a6))) (q (q (w 0x275c1488365042e 0x2cf446682bb0042 0xc4c4c68d27069e 0xa2c1eb44bf823e) (w 0x144a268c381065e 0x144e091834f00a2 0x356a295c19d07a1 0x75400246958096)) (q (w 0x1a52002c31303b6 0x1a5628785110ae2 0x402275c4eb0a1d 0x357239cc7130e76) (w 0x2b4066477789da 0x121c2578016819b 0x1fce0918b2c8fdb 0x29ca3fcc6ab0885))))) (q (q (q (q (w 0x194c3a948058626 0x1d4e2f689088ca7 0xd3a405c0b112a9 0x20d61898819841e) (w 0x47c3a04845823e 0xe941dd802e8e83 0x179630685e4805f 0x10f2306c3bf1869)) (q (w 0x134c65a443d85ba 0x21d608f814290df 0x12da43cc20f13bd 0x192c1d0487b816e) (w 0x224e0e481609107 0x1bc661a836f0de1 0x20444388b250c85 0xf8c11481ce9133))) (q (q (w 0xbee17d82868453 0x54a45ec7770e71 0x142c3f248c180f2 0x48406347e58822) (w 0x230e1da8778818f 0x142e208850b0bc9 0x1dd22c0c6090b01 0xde417945e58f7e)) (q (w 0x18a46128aa10a96 0x121c2de42f38d86 0x1a5c56b448b8916 0x22e42f688b68eeb) (w 0x237e0ce8852919f 0x4a476c1b91101 0x2b62262c4c5099e 0x35439c48f994ce)))) (q (q (q (w 0x242e38e87849207 0x7843bc837b0651 0x129410b8cbf0ee2 0x27dc4d5834d0246) (w 0x151c2b641e18626 0x5ec244858d042f 0x145a2c6c0d30306 0x18444f849118a46)) (q (w 0x191c56146138c26 0x245e3888c548c8f 0xfc248dc6910a2d 0x276c2804921975e) (w 0x24e601082389253 0x1bb2371c2070dc5 0x2b6c1a746ed8052 0xc4c07880f70dc6))) (q (q (w 0x5260a481909277 0x178c2f08061043d 0x252662c8430928b 0x1d324a6c68b0e99) (w 0xe94375474d8d6a 0x2ac44f43a58c62 0x12c433b494f913a 0xfc43328a428963)) (q (w 0x5c00c801304ea 0x17cc47949538a46 0x2ac65a49559112 0x1a8c2f4495b948e) (w 0x145a4b4c6b70a2e 0x1ad4553496b8d46 0xfcc1fa851692db 0x246e345891a92df))))))) (q (q (q (q (q (q (w 0x330a488c6b51221 0x4fa4bac6510852 0x1df24bbc143003e 0x9fa4bccc1316ae) (w 0x11c5ca427f8d6a 0x25ee2e8813f028a 0x18666d80610ab5 0x8e2339c3870ce5)) (q (w 0x8c56942918522 0x5142828501008e 0x12c2eb497d827e 0x9f613e81430092) (w 0x25fe51d8b571b01 0x50c18c80491995 0x2f741a6835112ee 0x1a9c28b4981960e))) (q (q (w 0x155440f49858d36 0x22c400088b2930f 0x264e05588e4931f 0x149c223866d1241) (w 0x19b621186b70016 0x1ee4241c4830ef1 0x8e23dcc41915a6 0xf8e0eb83e3051e)) (q (w 0x20441a783190ef1 0x43dc864309de 0x12c06f8d6c8f73 0x88c3b483510696) (w 0xf3a06fc20f0f36 0x18a43fc49218706 0x265629285988ff3 0x266636186ff1541)))) (q (q (q (w 0xc4c07a80fd0019 0x12cc25a8d02801b 0xd6a25ac1950d6a 0x9224cdc1571702) (w 0x13a4280424981ea 0x268e25684309343 0x26524d2ca390a01 0x2d4c2e949958e12)) (q (w 0x26a62a78ba0934f 0x9424d6c5551461 0x148c40e49b78a4a 0x26e61fa83f31256) (w 0x26f607980f90e3d 0x257a4e1c09f02f5 0xb4c661495f8392 0x17fc34e86c90d96))) (q (q (w 0xb4e3828c2f0c8a 0x20924eac72907a9 0x20924ebc1090222 0x20924edc08500f2) (w 0x1c5a4efc07f0116 0x88c1e949f181e2 0xa2c6a342238b3e 0xf441b688d10466)) (q (w 0x167c001822307ae 0x8ac3218ab48447 0x1c7440d876303c6 0x78e1b480030f06) (w 0x2b640f186d30b6d 0x88c1b48a6717c2 0x3643448c530a7a 0x167c0a1813f01e2))))) (q (q (q (q (w 0x78e0cf8a6e81b3 0x2eaa111c4290c8d 0x10a428b422b8ee6 0xd5c3a443698d6e) (w 0xa6414783d687a7 0x394075817a8a7b 0x191e1bf86e281d7 0x27a433980f101ee)) (q (w 0x1b4e189834f131a 0x1d2617683b51215 0x13023b9c3131905 0x23462c58587093a) (w 0x60a03dc1a700f5 0x290a1b9c17d06e6 0x1c145da490b8846 0x1554031858a93e7))) (q (q (w 0x1976319865c93eb 0x4a4fdc1290a39 0x552332c665083e 0x4a443549fd821a) (w 0x357c1a74a07825e 0x4cc098896e941b 0x134c1c5496f9786 0x10444a84a15898e)) (q (w 0x28662aa889c942f 0x64a510c3190dc5 0x135c1c54a4382d2 0xef436486f489af) (w 0x2ca4322821f0716 0x1acc5b98061185a 0x226c45285a313ba 0x17ac2f9878f0be2)))) (q (q (q (w 0x1ee24eec2270002 0x1ad405f4a5781be 0x2774533c89f017f 0x29ce2678bd894df) (w 0xe5617c8a8b0729 0x1eca111c6b70445 0x32042184a7b8c56 0x444e4a7d918e)) (q (w 0x12bc5c34a83913e 0xe2a542c94f0d6a 0x2a1654284890ac6 0x283e450854b141d) (w 0x66c41884dd1135 0x283e42688a1141e 0x1bca082c02b0209 0x21fc2d086670cb6))) (q (q (w 0x108c45284490be2 0x149c28d88c7140e 0x150c507889b0d6a 0x2a14244856d0a8a) (w 0x336c030842e8a8b 0x277426d887e8b43 0x20c44f688970e0e 0x227c44d84b909ba)) (q (w 0x152c4508a0f0a8a 0x15841c544db913a 0x226c26d84890986 0x13a4371834e89b7) (w 0x1c1c61745458d0e 0x4b4293893c93bb 0x94424486650a86 0x352c45045438a4e)))))) (q (q (q (q (q (w 0x213426e84d91062 0x150e2a584b90a86 0x226a4d1c9a3118d 0x24cc49545438a86) (w 0x136c2a18a829257 0x12bc256892a89b7 0x150e3048ca6895f 0xf52277c4ef15fd)) (q (w 0x4c44354a07833e 0xe563868394941f 0x2faa542c12d1899 0x2cc1c54a87811a) (w 0x2a2e35a8b869513 0x2a3e26e860918c1 0x1b1c375816d0541 0x27e44d9838b0ac6))) (q (q (w 0x253c5cb8a8b05ae 0x192c545416d8dfe 0xe2e0b6894f0543 0x332111c5f70445) (w 0x21c59340cd80f2 0x166426d8594810f 0x2a5e35a8ad08d8f 0x20c409983bf162d)) (q (w 0x283a552c1970336 0x1c1c2554a0f8266 0x2df416b89e08957 0x102a16bc6c30dee) (w 0x214a01dc03b0922 0x27c2248c89b021e 0xa7424749e181ee 0x844c6448f86e2)))) (q (q (q (w 0x10ba4f8ca5f01ee 0x13d44ec442f96e2 0x27663578c0289eb 0x171252fc1130085) (w 0x22222e2c6af03ee 0x1132553c8870156 0x2aa61f983f10bfa 0x1b8415a84791321)) (q (w 0x304c5ab83d707a2 0x1b741b28024955b 0x143c15d867f0db2 0x9608f8935179e) (w 0x24d6025804914b9 0x179620d85e50061 0x18a43d98ae70ff1 0x230609588c08ff3))) (q (q (w 0x29760e68ca512a1 0x27cc61782c91411 0xd34018834e956b 0x1476218851c8063) (w 0xe141e7828f0db5 0x2afe0b381929573 0x186a306c7070c19 0x1c44449461b8d56)) (q (w 0x1e4e37f87929127 0x29ca4cac1c91329 0x13cc4fd4a738c06 0x242e291890a93f7) (w 0x1e2a329c7030ca5 0x1adc4b747038e1a 0x14602885e48f17 0x2f721f1c5ef07c5))))) (q (q (q (q (w 0x17bc43c45e5876e 0x21e6293899a8bdf 0x9f24b7cb4b12f1 0x2d2c556427d8bda) (w 0x244c2f6890c92f3 0x2ab626c89f29337 0x33021b5c35906d5 0x140423d814104e6)) (q (w 0x218a139c9b509ca 0x22aa23dc0ab071e 0x12fa561c86301f6 0xc4c1a7898d045a) (w 0x12fe08f800101f6 0xfe427e830f0fb5 0x1bec1b9430f8706 0x2b5e2538a128df7))) (q (q (w 0x13fc2808b4b1025 0x29ee2018a7a9027 0x2b9e29481a70b25 0x21846a88be715c1) (w 0x2ba627284550aa2 0x4c577c3f319b5 0x17ac6168019002e 0x2512579c5a30002)) (q (w 0x2bde33a85e3058e 0x18ac53d868b0c8a 0x136400085eb15e6 0x30ba579c2d30b46) (w 0x1b7a57fc7050d92 0x2bfc57946df8ac2 0xe3c20b80c095e7 0x2c0e45d88b908be)))) (q (q (q (w 0xd3c584c6811439 0x445c85cb1606 0x47c66084a109ca 0x3e41394b038f0e) (w 0x172c20b8ba71086 0x47c66087870002 0x1c1426c86de84e7 0x245e2b089169087)) (q (w 0x1a9418e89d9050d 0x69c0b04b15867e 0xb14216859082c3 0x10b626c84e50a52) (w 0x2b5c35781f11629 0x220256bc0ef1586 0x10b258ac8b90be2 0x2b5c23d442d8e0a))) (q (q (w 0x17c444a84a7085a 0x17ac05589151226 0x213a216caf30002 0x1044138884d0ee6) (w 0x17ac184824f0896 0x7c40e984030002 0x9cc13a424f8a12 0x210c579857900ce)) (q (w 0x2ba400085eb14e6 0x333a23dc5a7085a 0x17ac539847b00ce 0x11ee38288430002) (w 0x1ffc2f287e112dd 0x243c42085f50332 0x1e1c52582730942 0x2ba42728001023e)))))))) (q (q (q (q (q (q (q (w 0x2ba457985791606 0x333a139c5a7085a 0xc2c12782730b02 0x210c26c847b0612) (w 0x1982127c705085a 0x3e4079834f1612 0x2ba4660838f0b96 0x9ce08f84e50002)) (q (w 0x19c32583d90df1 0x223c448827287b3 0x212c21685a715e6 0xf6413a424f849e) (w 0x9ce0e281b51912 0xd8c36c82070c39 0xa1c6318ab906a2 0x28141d982c90c3e))) (q (q (w 0x1f92164c6f90ce2 0x13642018c89032e 0x19c32582c887b3 0x9cc58a83d904ea) (w 0x1e1c66084a10e0a 0x89c42184d90bd6 0x243c21684bf114a 0x93c2f8885d023e)) (q (w 0x303a127caf30002 0x82a139c62d05fe 0x93c105c52909b2 0x17ac0558460849f) (w 0xfaa164c24f0002 0xeec38881c50746 0x1fac184867b0c66 0x42f58711049e)))) (q (q (q (w 0x245c13a43a389b2 0xb2626c82c90746 0xc4c493864f0699 0x71406e88a3023e) (w 0xc241ff82c90bda 0x43f587111126 0xfe43ef40dd849e 0x42f589b50282)) (q (w 0x232a164ccc10822 0x1f942258199012a 0xe8e20887eb0bd6 0xf6626c81971885) (w 0x3046ad875308bd 0x15641ec81430096 0xfe427f854b0aa2 0xb2407c80f30746))) (q (q (w 0x1394660891d0942 0x266c06e88cf09b2 0x37600080ab049e 0x354457485af15c1) (w 0x372164c0010aa2 0x152c57340dd823e 0xffc16283f909fe 0x1fac26c84e501ba)) (q (w 0x225206ec001049e 0x27ca127c90d0be6 0xb1c2f142c596e6 0xe8e359869d1412) (w 0x191438289f3185e 0x37426c80010bd6 0x10b60cc83d487b3 0xf6432287051409))))) (q (q (q (q (w 0x42f584d901ba 0x131c26987a681bb 0x17ac3228aff140a 0x89412f43d98e0a) (w 0x134c205800f006e 0x18b431b81ed0cf6 0xf6452281fd05fe 0xde38285eb04f6)) (q (w 0x37401b87050ef5 0xdc39843d98002 0x31e2205c00101ba 0x1934143816f0ac2) (w 0x1a641ec864b0f4e 0x37401b840b158e 0x14ba1ecc7050002 0x141c2cb85910366))) (q (q (w 0x3741ec870509a6 0x254a06ec3d90ace 0x242c11186c50806 0x14d436e43d98b92) (w 0x2ac473440b8d76 0xa8c021447b91e6 0x122424383730306 0x129e14585b68547)) (q (w 0x12fe45880dd1165 0x170a294cafb0471 0x1f4a29ac5f9080e 0x10d457b436786ce) (w 0x1adc2f081fb03e2 0x17dc3d984430b46 0x172c1c944358d5e 0x1bc07c81408727)))) (q (q (q (w 0x23d405588e88887 0x5ec24781928b03 0x1ca073c0e702ca 0xb0c2ec4073833a) (w 0x29ec0ee46378576 0x1f62327c68d0d92 0x146447d4661834e 0x208c4778d750002)) (q (w 0x6440b28155021a 0xa1c17f825a8d33 0x208c0e980b500b2 0x3bc086814d065a) (w 0x149c470414d871a 0x23ec00088ee8d8b 0x1b1634c86c50ea7 0x1b123a9c8790ea5))) (q (q (w 0x1b160c88165071a 0x266c68d82531735 0x101422087530ada 0x10c47082e1080e) (w 0x198414380a303d6 0xd5c1ac815502ce 0x6440b2838d02a6 0x10c12a86748147)) (q (w 0xa8c1b9848d0926 0xb2c05c81dd014a 0x654051827b05b2 0x54c1ab83590cc2) (w 0x28e0c88165071a 0x133c0f68b9b1335 0x238412984cd0c66 0x16400b82870d8a)))))) (q (q (q (q (q (w 0x28c41180b7016a 0xe340b38661032a 0x97a051c19102ca 0x2d62f5825303a2) (w 0xe3405a814d0d31 0x59c0ca805901de 0x59408688230626 0x28c08788ab0322)) (q (w 0x1654244859880b3 0x2d64a4891a8147 0x2ee205bc08d13f9 0x24b20a6c447091a) (w 0x2c1a0f5c5f1041e 0x1c4c18c80db1a5a 0xa5412687630e3a 0x167c1778bb70052))) (q (q (w 0x5a42b08548849b 0xa8e1b68ce084ab 0x9dc13583b51301 0xb2e2178a8084ef) (w 0xafa16cc5271509 0x154c38c88e11a46 0x46408e80650046 0xfe409f81450a02)) (q (w 0x17ac2728915136a 0x428381350a5a 0x1f0a08cc0dd120a 0x161c027849b0a9a) (w 0x143465d8589123a 0x37448284e5122a 0x1a540a1411d81f2 0x2d7c272892305d2)))) (q (q (q (w 0x3cc08e85710ade 0x139448a811901f2 0x28da08cc0dd120a 0x211c1df8b1f06de) (w 0x4640ce88bf0336 0x22fc38380dd120a 0x3744828119033a 0xc241ac83ec8233)) (q (w 0x22ac0e88264823b 0x3bc083810f071a 0x46443180010bd6 0x1b041c08c5083a3) (w 0x16c401683d7076e 0x26344da819f140e 0x94c45f884706c6 0x245418983090616))) (q (q (w 0x89c00080dd120a 0x43c45542bf85ba 0x46443181d1057e 0x348c3bb41d181de) (w 0x1d8c3b385530e26 0x16c401686c10a02 0x26344da8313045e 0xd641ab88bf1156)) (q (w 0x139448a80ef03a2 0x218c00080dd120a 0x1afa0e8c2270232 0x13944c689b50b62) (w 0x16215fc3130002 0x22fc11383410766 0x1660d388ab0626 0x266c39487251989))))) (q (q (q (q (w 0x17ac48a85a7094a 0xc9c02c42e18626 0x8143f140599156 0x1ca433489f71226) (w 0x1644f483810fba 0x3f438f82e1121a 0x1ddc2088115057e 0x17ac48a850d123a)) (q (w 0x22fc272822f0002 0xd5c455831306b2 0x1f2a15fc11910c6 0x13fc1fd8c650cd2) (w 0x262c22f87f70efa 0xdec1c087190e3e 0x27a407a80fd197a 0xb861898915131a))) (q (q (w 0x1641fc814711c1 0x1c8c4c5850109fe 0xb8400085eb122a 0x8bc15f85710ade) (w 0xd6445f83571156 0x374482811910c6 0xb44da405989ca 0x172c02842e981fa)) (q (w 0x4845d389ab1982 0x16c430b40518002 0xba402880590e46 0xafc2b8856f05c2) (w 0xd5c45f88ab045e 0x2414272891506b2 0x464431800101ba 0x8bc1704059844e)))) (q (q (q (w 0x9940e981e91156 0x15bc534828704a6 0x37448285eb09ca 0x266c41686450d66) (w 0x218c470809700b2 0x692090c0010232 0x141c48e8253822a 0x1640e8811910c6)) (q (w 0x141c12942bf81ba 0x1640e8811910c6 0x141c0d2425381ba 0x1640e8811910c6) (w 0x336c30541a581ba 0x166c095808b03e6 0x94c6608411034a 0x17ac15f85710242))) (q (q (w 0x16408c88630002 0x31406e8905117e 0x16608c886300b2 0x30b432782031289) (w 0x244c35986450b46 0x225412788e10be2 0x16600085eb00b2 0x1bda062c08d1191)) (q (w 0x11c49a41198d92 0x696211844e8243 0x74647d805911dd 0x23020f9c19707ad) (w 0x4b447d424f835e 0xf4a129c8ef00b2 0x23bc02c88fb025a 0x1a345c542bf821e))))))) (q (q (q (q (q (q (w 0xba63488cf885c3 0x327a15fc2bf11c1 0x208a1b9c12f0a4e 0xd5468f837317f6) (w 0x23bc02c88fb0a4e 0x2c3b4891286e7 0x211c03280c505d6 0x94c08789d302aa)) (q (w 0x23842938373117e 0x23bc44a805911f6 0x4a465440c5857e 0x69c06242538a4a) (w 0xafe2f68bb6818b 0x18ea1b9c2e51745 0x206a156c2ad092a 0x37444e425784ae))) (q (q (w 0x281455a438d913e 0x191457f86f9142a 0xe2c45543d38e0a 0x10be0ce8b40880b) (w 0xbea223ca191141 0x1a3437942fb860a 0x2d634880b4860b 0x177a227c19d0ff5)) (q (w 0x125628c84250126 0x199443584cf1725 0x326c2798a87084a 0x3542212c51b0a32) (w 0x1336406845f0c4a 0x29ba296c09f14c9 0xa840b645498e0e 0x1256293849482db)))) (q (q (q (w 0x17622c4c9790b15 0x18dc1ea82b30572 0x21fc2a4889c8573 0x104461c8cc08a93) (w 0x13fc452802b19b6 0x17c43c785550a02 0x253c541805909ca 0x165643f889d113e)) (q (w 0x1e3c4528cf11135 0x21322cdc87f0be2 0x225c0cb819d10f2 0x1eac15c871c8b63) (w 0x304c5488401009e 0x45406a85b113ea 0x22742aa8b57114e 0xae6077889b112e))) (q (q (w 0x1a0450e8c8d0f71 0xd3c1db84a30b9a 0xae4689835103d6 0x229c28084ff1466) (w 0x83c44e8555112e 0xd3c5c885d68573 0x16c634384e30d06 0x7342cf83e314ad)) (q (w 0x28cc1fd8871164a 0x16c428084ff0572 0x226c55888a5041e 0x1ad42aa8507114e) (w 0x16542cd889d10fe 0x166e1db871c8573 0x165415c816d1155 0xb5215cc8a10a92))))) (q (q (q (q (w 0x91a16ac68709d2 0x18ac33a42478046 0x132e26584d68a93 0x160a08ec7070239) (w 0x227450085550936 0x15c4283894f1156 0x48403a44d79142 0x47c0a189770e5a)) (q (w 0xd161a2889680eb 0x1d422f80631139 0x135c15c8227114e 0x22ac450884d1822) (w 0x227203ac507129e 0x1d425e845f0182 0x30440a1813f0242 0x213408f84d7114e))) (q (q (w 0x141c4a788ab1142 0x15fc0ce802480eb 0x228442688a700ea 0x96283894f1156) (w 0x942c5819d0689 0x2864450884d0572 0x2284283894f1156 0x3440508a88804b)) (q (w 0x69c185809101a6 0x111c45540758996 0x20c21a2c507129e 0x111e25c84dd13da) (w 0x111c22584110ed9 0x140427f83f90056 0xd14450889d09ca 0x226c3048025012e)))) (q (q (q (w 0x11dc44b43458572 0x9601282b9068a 0x2e021a2c71510d5 0x24fc09684e314d6) (w 0x149c15c8587032e 0x22841c588ab0aaa 0x226c012889f113a 0x9458d889e8717)) (q (w 0x21c5078344888f 0x12e441883bf060e 0x160c0cb819b154a 0x111c45585550ff6) (w 0x227c15c88a1113a 0x21e1c5884d004a 0x22740ce87fb0809 0xe2c4268087112e))) (q (q (w 0x1a1413e40879142 0x1e0c5808719099a 0x3e46098b5712de 0x52a183c97d01e6) (w 0x182415b863d039e 0x227c35a88a71136 0xae413688a5004a 0xc1c10985e50236)) (q (w 0x354430f826d114a 0x25f44ab80f901e6 0x27d421784b9093a 0x9415c88a70aaa) (w 0x2274426819d010e 0x227a0e7c8a1112e 0x10120b6c02502da 0x9453341cf839e)))))) (q (q (q (q (q (w 0x25fa0e7c1cf04db 0xfe408a8b0b0bca 0x149c3048543084a 0x27d435a82b9114e) (w 0x15542c5849d0972 0x73c44e816d1156 0x9b444b8025113e 0x21e44d80871142)) (q (w 0x28f439884db17fd 0x1d409684f10cc2 0x67c41880910616 0x21c0cb826d112e) (w 0xae4012889f039e 0x149436340259142 0x1c1444e80dd113e 0x1d601281b3004a))) (q (q (w 0x226a043c96b1865 0x5b601283d30bfa 0x2c8444f84111909 0xd443428115023e) (w 0x17c458889330696 0x1a7c56541b3841e 0x227c1a586b5190a 0x45408f84110d0a)) (q (w 0x18f468985d90ba6 0x17c4107884d0366 0x21fc382816d114a 0x2b020b6c075004a) (w 0x6ce35a80250e0a 0x97413280550449 0x73e17f860503da 0x1824291814d0b21)))) (q (q (q (w 0x254444d841109b2 0x6cc0e788a30892 0x1c140b6807506ba 0x2294012864d0c7a) (w 0x20c20d9c025071a 0xaa454782dd085a 0x5b403a884d1136 0x6cc01287051622)) (q (w 0x940b682d3112e 0x2854364874c80eb 0x5320b6c02500ea 0x9cc31e88a3142e) (w 0x1c4429182a90c12 0x9444e80dd113e 0x226c26d80750612 0x227c54b82d3114a))) (q (q (w 0x2274537887f01ba 0x53601280750e22 0x17ac01b82730891 0xb4c03a8a970e22) (w 0x9444e80dd113e 0x5340b68c54806f 0x29bc44f887f006e 0x1d4388889d01ba)) (q (w 0x22c4fe4025804a 0x884096878b06b6 0x16e259805a806f 0x14a203ac70b137d) (w 0xd540da414d840e 0x6ce1ca875882db 0x19da0e7cd5911e9 0x192c26386f9091e))))) (q (q (q (q (w 0x2a842af8565148e 0x88636183310c52 0x29ca0b6c16d0049 0x2512136c50908d6) (w 0x1acc32285a30bee 0xc34528876884e7 0x28d401242a985ba 0xecc6a288f4856f)) (q (w 0x6cc65183eb0ff2 0x6ce1d386ab072a 0x290446a8a4910ad 0x6cc66a856911c6) (w 0x23d20d9c3131112 0x17f416242b98012 0x45c58042c589b2 0x168c2fb89d885a7))) (q (q (w 0xdb43c182a2860f 0x108c29180868547 0x37447340878d6e 0x22c0b28466861b) (w 0x16c1ad8431031e 0x21e40aa815700ae 0x149401b8d73025a 0xf1418688f3136e)) (q (w 0x21e446c40378646 0x216c19183c5025a 0x23cc6738a9080af 0x13fc3ed847d00ae) (w 0x3f42aa87f50cfe 0x15e47e831301ea 0x4044d583b70205 0x7943b587670e86)))) (q (q (q (w 0x144c45e405b8052 0x233402b88e68207 0x4d40d380371ae6 0x4ac09340378706) (w 0xb6c06484b680af 0x5e454c40c98caa 0x205c366816b0642 0x2c40568b37050e)) (q (w 0x274050809f0166 0x17c02e80c8824f 0x5941438b37102e 0x64c55f819502d2) (w 0x28404f81a9024e 0x17e04f8731013a 0x3260e383bf116d 0x158c20e890d11fa))) (q (q (w 0x42c012810710b6 0x2cc59b8a3d11ce 0x111420640e981d2 0x34c14382ab092e) (w 0x6042c9848f06e2 0x92093c41d09aa 0x27e456e40c98192 0x49c47e80c9121a)) (q (w 0x42c473885b01d2 0x59402f81a9020e 0x216a064c0b10166 0x23f447381c7006e) (w 0x107401288b7121a 0x5f45098a3713f2 0x2cc05880c902f6 0x63c0b2805f0352))))))))) (q (q (q (q (q (q (q (q (w 0x107201bc1650352 0x6740a140c98992 0x32447e823b116e 0x5f406580cf00ca) (w 0x394075885b01ce 0xdc08a80570316 0xde0b2805f0352 0x1cac01287cd1425)) (q (w 0x64a064c1a911ce 0x32447e841d0166 0x4c442d817d11e6 0x17c0d4805701ca) (w 0x6a40c8803702ca 0x28da02bc03702ca 0x6a402b88b70f9a 0x64202bc03702ca))) (q (q (w 0x59401b805701d6 0x288201bc05f0352 0x1efc20c40578636 0x32607d8d0680bf) (w 0x32e349868d0eb5 0x1b4a067c9f115b5 0x11f45ed40e583b6 0x197c37085b301cf)) (q (w 0x19fc07e84ff19c6 0xc4c2aa87f514c2 0x3ae0228a9081d3 0x141401685b317b5) (w 0x19ba093c98d1462 0xc4c49b834f0576 0x5f635a8c9a82f3 0xce0a280330b15)))) (q (q (q (w 0x35c20c5c51512f5 0x124c31d418f862e 0xaae181865c8477 0x324a15dc0fb0e35) (w 0x303a16dc61f07f2 0x37465a430d8c06 0x3744744331948e 0x21b4012434591ea)) (q (w 0x1304566862486db 0x314431438b88f2 0xe5600088e4871b 0x1bba1e9c99311e1) (w 0x13d400c440586f6 0x1066340866a881b 0x1e0a20ec5690dd5 0x10641954425870a))) (q (q (w 0x9e0138024885b 0x9a218c04f1ab5 0x44c5714445838e 0x2ac6838058888f) (w 0x85e10b817a8893 0x782235c56f09d5 0xa438f41e18566 0xcac25287290246)) (q (w 0x27dc1a78ba70652 0x13400643298626 0x36189834d0696 0x15e1a6805706a1) (w 0x3d407e83870c8d 0x3360d780cc88ef 0x333223ccaa3156d 0x155456a848f86f2))))) (q (q (q (q (w 0x2c41e181928927 0xa5c50989c28163 0x42e08581650162 0x2c40bd809f052d) (w 0x109c551844c8327 0x22c405588b2892f 0x12f62ed81428967 0x295457280c107c1)) (q (w 0xc86190840c87c3 0x1b6a206c2051989 0x1df2104c3870412 0xc4c33988cd1276) (w 0x246c16080b4870f 0x139464c40b58d1a 0x13061da859a8583 0x2a9a264c39f0049))) (q (q (w 0x1ae450844cb9636 0x9226ac6f30cee 0xe7e1bc839f124e 0x135e05f8c0d1111) (w 0x126c0a585ed1ab5 0x28042c1802b00c6 0x155400082c10892 0x1ddc4488123110e)) (q (w 0x2224265889509ae 0x16bc409414b817e 0x135e2728a770db2 0x135c3408393069d) (w 0x11240288cc10056 0x1462aa80010582 0x15c42658895110e 0x2fc444814b0ade)))) (q (q (q (w 0x11cc30681708727 0x112401580c71a46 0x4543ec88870582 0x2254448814b0726) (w 0x22240d583bf0996 0xf4012414b817e 0xe4e57a8b62807b 0xd7a265c0dd110d)) (q (w 0x23b451f8cc7073a 0xc0c38483c5026a 0x221c06e8889152e 0x268a26bc14b1116) (w 0x134c0b88aff1902 0x14940e489951526 0x222435a84d71096 0x222c384888701ba))) (q (q (w 0x305c44441c98296 0x7240dc888701ba 0x52e0a5888b0e12 0x20520e4c41f04a1) (w 0x17f463f441f92c6 0x136e4b9802489af 0x2902275c5b30a09 0x3ec34286830b5a)) (q (w 0x221c000888889eb 0x145607d897c8a27 0x67c031891916f5 0x22440a582c91102) (w 0x14a6055889509ca 0x10c22a1c4cb1116 0x143c01580d50936 0x22541608d330a1a)))))) (q (q (q (q (q (w 0x221c553854309ca 0x10c628384cb1116 0x222224dc5fd1559 0x52c440454381ba) (w 0x193463a86f48b27 0x43e08780248b2b 0x92234c46914f9 0x153c2c3431f863e)) (q (w 0x166e3468ace8a9f 0x921d2c70d0749 0xa2c3aa435586aa 0xe0429e83d70cd6) (w 0x265438484ae8a7b 0xea61d48024895f 0x920fac1f50049 0xce401241e983d2))) (q (q (w 0xcf619e80248673 0x9219dc33b0049 0xcfc012439d873a 0xcde19b8024867f) (w 0x922d6c9410049 0x42401241138226 0x44608880248213 0x922e5c6ad0049)) (q (w 0xd4c01245cd8d5e 0xd5e1ab802486a7 0x920f7c1ef0049 0xe5c012431d863a) (w 0x7c60f88024872f 0x920fbc1f70049 0xc8c1af41fb83f6 0xd76191835c86bf)))) (q (q (q (w 0x8021adc32306b5 0xeb401242018646 0x175e1918a2a875b 0x922ecca130049) (w 0x2aac01245db93ce 0x3b607680248bbf 0x92305caed0049 0x2574012461790ee)) (q (w 0x18de4e580248c53 0x920dac1b50049 0x2acc012463b9812 0x193e40480248c8f) (w 0x9232ac8490049 0x2af4012465d9776 0x1a0e3cb80248cdf 0x9214bc2970049))) (q (q (w 0xc0401240a7814e 0xe461c880248603 0x9204dc09b0049 0x1d3c012426f84de) (w 0x1a5619188788d27 0x9234cc3231585 0x171401246ad94be 0xc8e19186fa8b8b)) (q (w 0x92357c9d90049 0x3140124435886a 0xb861708024818b 0x92174c2e90049) (w 0x275c012438d871a 0x2ee05d80248d7f 0x92223c4470049 0x124c0124307860e))))) (q (q (q (q (w 0x42e08580248927 0x21ba012c1930049 0x2654257889308d2 0x89c1af86b50a4a) (w 0x64c15b8cc68327 0x1ad4568830304f6 0x64e09a822706c2 0x23d215bc52508d1)) (q (w 0x168c29a427384e6 0x1b161dd83ea8a6b 0xe9c0d983a50612 0x15a431485690e1e) (w 0xefc25441b38372 0x6e449383790e12 0x29c1b5885711c6 0x2b6c0a040a78372))) (q (q (w 0xde41b1839286d7 0x23dc1e287c886c7 0x2224103829906c6 0x76456d43a5814e) (w 0x11dc280898d05aa 0x238c0d981d1074a 0x81c3c087210efa 0xa6447b80a71112)) (q (w 0x24dc3e443a586c6 0x23dc1e28207074a 0xa641b180a71112 0x26f43cc8388874b) (w 0x3bc34188570236 0xd2c1a886870a02 0xf1414c83a513ee 0xd8e1b1837911c6)))) (q (q (q (w 0x1ae41a5820f039d 0x7441b186d91abe 0x73e05388890366 0x1a0a1b1c1151151) (w 0xb5434443a5821e 0x1e0c3bc84710e8e 0x8241bf847702fe 0xd1c1b18135074a)) (q (w 0x1b542a5837911ee 0x6cc0e881cf0dae 0x2224103820f11c6 0x2dcc1f5417f814e) (w 0xd9c3e482890776 0x81c47a817f126e 0x6e447b83c5041e 0xde438480a71112))) (q (q (w 0xd441d2836282ff 0x73c2a5817f13ee 0xf041c9417f86f2 0x132408a81b9039f) (w 0x10e427c86dc85ab 0x1c8c37184710d7a 0x3d43398805041a 0x27dc6a288cd01fa)) (q (w 0xb142d043478626 0x188c22f88f30932 0x215c22180570e46 0x156447a84c9074a) (w 0xc6c106820f0aa2 0xd341a886dd0db6 0x5fc1a382d518c6 0x238c0d981d111ee))))))) (q (q (q (q (q (q (w 0x23d20bfc0a71112 0x2a6216ac20f16e6 0xd3c1888af50d96 0x13241f582d5068f) (w 0x1c2405388890372 0x278a1b1c17f0766 0x1af465e86dd08e2 0xd3c371820d041e)) (q (w 0x3f407a8673100a 0x23dc1b18313119a 0x222447181b303a2 0xb5444441b3814e) (w 0x6cc1bc83eb014e 0x1c240dc817f0766 0x6cc1bc83eb068e 0x5fc1d987090372))) (q (q (w 0x2dcc15488f48367 0xfac1aa8857041b 0x29c44481b907d2 0x13240bf83b30e12) (w 0xfb421e81528553 0x171c51b82f685ab 0x267c37c86190782 0xbde08a8709008a)) (q (w 0x4d41cf835f07d1 0x152c4b38960868f 0x15e407a80e10a02 0xaa40d9834710ae) (w 0x29c384817f0766 0x260a070c8e30372 0xbdc1a380e11a9e 0x5fc1d981b30552)))) (q (q (q (w 0x238c05388890e12 0x16e419740a78372 0x121c2e040e181fa 0xa5a0bfc62b0cf6) (w 0x118a0d9c5d914fe 0xe5c19f42a982ca 0x177c2e142f7863a 0xd561be8424868f)) (q (w 0x18044b48a9f0df9 0x1a7c28c8c2d0ca2 0x108c35b85170d46 0x9405885d886c7) (w 0x168c359822a804b 0x8ae2b08c008163 0x2c821b3c1ad1911 0x239a1c9c34b0d0a))) (q (q (w 0xa3c253439785de 0x1ad436486f2851f 0x1660558058873f 0xe96345869b0679) (w 0x49e5188afd024d 0x13a41a784ef1305 0x83c1c943a78d0e 0x2654244895e8727)) (q (w 0x10f60968520884b 0x100c31586030b79 0x149c09781548807 0x41c23144438102) (w 0x12043124107821a 0x4361c186dd0cd6 0x117e22a8bdb1aa1 0x11c638382f907cd))))) (q (q (q (q (w 0xde41c1841d11f5 0x121e2608572883b 0x3f607e800d13d2 0x289c1c1830f1999) (w 0xc4440c44a78aaa 0x9cc4aa44a99112 0x472139c8890be2 0x45416a44ef877e)) (q (w 0x233410780ef14b6 0x2dcc1bc827311ea 0x1c1c1f683e905f2 0x6d42778889077e) (w 0x20940408d0e84e7 0xcec0fd831f139e 0xde42e6810f066e 0xb560fd89ce8103))) (q (q (w 0x992040c08111a9 0x19544ef82dd0c0a 0xb3437e42f983e2 0xecc102825b0176) (w 0x20408a83cf069e 0xe94170865513be 0x1734087833d0622 0x54a05dc2f903e2)) (q (w 0x43c17c80bb03e6 0x2ee32a89df0102 0xb2a0f9c00f139d 0x23d418e83b30752) (w 0xc441a782050952 0x12a447a8535069a 0xb8419b8115104a 0xcf418885df074a)))) (q (q (q (w 0x173405d81f30d7e 0x7cc35f833d063e 0x1afa0f9c2d50b9a 0x24c0688153015a) (w 0x20ec46a81af09ba 0x2041eb82dd05d6 0x2b60f980bb1112 0x2352127c10f049d)) (q (w 0x7cc0cb81530126 0x96c12786be84b7 0x259c0ab424f815a 0x93c41d81e3021e) (w 0x222404080ad032e 0x22ca040c1f30176 0x22cc0d8808104e6 0xefc25540818102))) (q (q (w 0x260c02787b6815b 0xde44668a3301aa 0x83c52d81350e0e 0x5b405688f50be2) (w 0x6c41df811d1112 0x14243ec8a46809f 0xb7411c81d311aa 0x454479804f15e2)) (q (w 0x83c2f88a5b0f8e 0x222430680ad11ea 0x6c40b683bf023a 0x28dc1f5404f9166) (w 0xc2438383bf0356 0x1c1c58c864d1166 0x83444440bb9166 0x47418a8464823b)))))) (q (q (q (q (q (w 0x13c42b88b30176 0x29a405c8286809f 0x170205cc64b096e 0x2a3205dc62d03ee) (w 0xeec37a411d8d2e 0x2c62fc80b083e7 0x286a106c7051869 0x296c29e80f11602)) (q (w 0x93e2f282770626 0x2be32e809d015d 0x3360668bef01a5 0x27404f87331029) (w 0x1ec1e082fb019a 0x14a4444407b825a 0x67c425882f00f6 0x161c25c8197033a))) (q (q (w 0x309444a85550b06 0x1ee443814b1102 0x1aac38086b505ad 0x3084442409d954e) (w 0x150c03d888b0e0a 0x1ee443807b1116 0x33636484f104a9 0x143212ac44f110d)) (q (w 0xb04699891d020a 0x3744458255094e 0x221c444805909ca 0x545d541059102) (w 0x13145d7425b8d6e 0x125c3f6847884e7 0x168c12d8273102a 0x108c29c86b70bf2)))) (q (q (q (w 0x186c4ba817084b7 0x149c4258255112a 0x222c44085a304b6 0x17e40a5810507b2) (w 0x95603d888f110a 0x108c12a80b116d1 0x22142fc814b020a 0x133203dc07b111e)) (q (w 0x1ea415d40b1893a 0x3ec006410581f6 0x96e096849484ab 0x6740cf884b105e) (w 0x1144245866484e7 0x1a442e18035089a 0x180c20384f10d46 0x9dc4b183f484ef))) (q (q (w 0x10fc1a3427789e6 0x17340fd863b0086 0x2943324043880e 0x145c62c8a3d0086) (w 0x316c021c6b504ee 0x221c4258881112a 0x3164098881506c2 0x52c13b893d0d6a)) (q (w 0x67449780428597 0xd84165809d1116 0x221c08a88811096 0x52c49e8131102a) (w 0x24fc35a827718b2 0x309444a404384ee 0x221c13bc42f013b 0x222c425814b1102))))) (q (q (q (q (w 0xb2e02185270a46 0x304c4ab845f0829 0x22440ae889513ea 0x221c0a588810b4e) (w 0xb2c24e857b02bb 0x674283801d080e 0x222c425814b1102 0x1ec02185270a46)) (q (w 0x3e407588148597 0x25f40768ae101e6 0x221c448851512ae 0x18c04e40eb8a0e) (w 0x221c2d3857b01d6 0x212c0a58881033a 0x10c29385231116 0x154c4ab409d80f6))) (q (q (w 0x224404e858b0a9a 0x222c0ce850700f6 0x212c0a588810a46 0xb2c02188870a4e) (w 0x221c24e8276813b 0x222c425814b1102 0x1ec02185270a46 0x10ca021c885013a)) (q (w 0x20bc17d809309ba 0x65c0cf82811096 0x18c4fa8297085e 0x172452288130176) (w 0x129c2aa84e50b4e 0xb041fc85130bd6 0x221c02c80dd1116 0x142c660409d9112)))) (q (q (q (w 0x16f430f8c391abe 0x27444785a30d66 0x129c1fc802b0b9a 0x52c44082c10892) (w 0x222c2b8856f0aaa 0x1ec28980dd0bd6 0x221c021888900b2 0x1ee0fd833e8087)) (q (w 0x1364fb804d126d 0x289c1898ce301f9 0x123410b409d8706 0x11d44be41fb8076) (w 0x110c40a42178a0a 0x149c05b810f01da 0x205213bc12d034e 0x27ec4c2842b00f6))) (q (q (w 0x1ad4293866502e2 0x2a9c2b1856b075a 0x43c2e688850086 0x13942b7881280f7) (w 0x22544fa82771112 0x169c24e857f00f6 0x221c44280430a96 0x9dc21888888503)) (q (w 0x10c2a582810b0e 0x101c0ae4281910a 0x10c2a58587110a 0x11540608a7082bb) (w 0x57440a80eb008a 0x152c2c385a701da 0x221c07c88890086 0xa4c2c3849d042e)))))))) (q (q (q (q (q (q (q (w 0x2244140884b033a 0x3ae44380430a96 0x15bc2b684731025 0x22542a384e50ae2) (w 0x1ec08780251112 0x67c425882f04e6 0x162c2c18197033a 0x10c2a585a701d6)) (q (w 0x1ee4438579110a 0x144c02c85eb094d 0x3ae03d88871112 0x5f428c856b0cc9) (w 0x274293812d112a 0x152c2d388911096 0x1ec44388850086 0x85a0aec0eb0a0e))) (q (q (w 0x162c24e815d01f6 0x10c2a5889104e6 0x3ac03d8887110a 0x1ec139858680f7) (w 0x2214021854b01d6 0x3ae50f833e80f7 0x204a03dc07b0b25 0x57602c84e514ee)) (q (w 0x9ce03d84cb1115 0x5c2140c14b06c1 0x222c02185670ac2 0x4c420f42cb80f6) (w 0x222c13988890a46 0x2614323888500f6 0x15841658665124a 0x148c02182810ace)))) (q (q (q (w 0x1ec44582731112 0x52c2eb4281910a 0x152c4438569112a 0x212c03d888b0086) (w 0x101c63e42818502 0x130c4928129102a 0x159c2b082cb0cca 0x222429182810a3e)) (q (w 0x221403d888b04e6 0x94c40a40438086 0x6fc293812d016e 0xd6c180407b98da) (w 0x333205bc527152a 0x15541c187db0ea2 0x32040b5881484e7 0x16544fc416b8d6a))) (q (q (w 0xa06267862f1366 0xa8405b816b02e2 0x9cc44a86ff0d86 0x52c35a888104ee) (w 0x149c021888d110e 0x269a05bc07b1116 0x69c05b416b8c86 0x15ac1508170816f)) (q (w 0x3a205bc0b70ac6 0x2dc44a82770706 0x1ec445814b1102 0x25bc44a407b910e) (w 0x3ec07987190c2e 0x2f842e8818b04fa 0x2ac444787eb0b3e 0x674021888d1122))))) (q (q (q (q (w 0x2de443814b1102 0x1bfc4fc89b302e1 0x22544f78c910542 0x212c44380b70aaa) (w 0x192c495407b80f6 0x159c2b081710cca 0x148c26c87050b22 0x1baa03dc07b1116)) (q (w 0x1c044b6827f08ae 0x1ec44240b78ad2 0x11744fc879280f7 0x11720b8c6b51922) (w 0x150a13bc6b5075e 0x142165c88700f6 0x112461c891d0ae2 0x9cc1fe805180b2))) (q (q (w 0x52c164888109fe 0x1394165888b0aaa 0x223403d888900b2 0x26c2021c8870086) (w 0x25343bf407b8aca 0x10a0a5c6c30ad2 0xedc46142cb86b2 0x35401889370ee2)) (q (w 0x5e2166c313000e 0x349c0788581076a 0x2ac4758b05023e 0x21e2fe808685ab) (w 0x2d5c53086ed0cbd 0x152c26a42e18706 0x45c08d871285f3 0x34ac0248030862b)))) (q (q (q (w 0x1d8c3b7831514b6 0xedc1704031853e 0x1261898ce313ee 0xc20fdc1fb0305) (w 0x69c0c840318626 0x20e4055883a853f 0xd662f9847a85c3 0x2352110c70b0441)) (q (w 0x99402143a58416 0x1a3c352833a84cb 0x7c60f88042875b 0xcf20b6c1b102d9) (w 0x1472084c109063e 0x56401a808d05d2 0x8da01ac111001e 0xb0402c408d8052))) (q (q (w 0x19745ff82968363 0x17cc00042c18732 0xebe40b881f05d3 0xcee34686a10675) (w 0x21e0c20f1a25 0x1fc02143d98be2 0x986130804280ff 0x2e293800b1551)) (q (w 0x5d61f883f302e9 0x16845b984ad0cf1 0x17dc3838cdb0c8a 0x25d434e89dc87d3) (w 0x10441028d6287db 0xff608f85e10bc6 0x2c4c1a884110819 0x47c1fe811d0766)))))) (q (q (q (q (q (w 0x27da1fec6b30c8a 0x108c4b541e183c2 0x29d2206c6b30b4a 0x32aa20fc6f50a7e) (w 0xc0c157442b8d86 0x10c638386c4855f 0x240a219c525095d 0x24dc026843f8052)) (q (w 0x20ec06e88388887 0x20ac0ce883c889f 0x6640cf885888a3 0x1ee385807a8333) (w 0x5d222ac6c30f9d 0x33ca0bac0970a4e 0x2a43dc44578bfa 0x2c8459283a701be))) (q (q (w 0x207c1f186b110e2 0x17c41078507101e 0x205c2cf81350086 0xfdc1f9845704ea) (w 0x2a6231846d08ce 0x164206fc6ab0dd1 0x102c2a742758e0a 0x33341bc80ea88af)) (q (w 0x67401940eb8aaa 0x18244ac801a8067 0x76c0c580430336 0x37c40b880f0576) (w 0x207c07d83f707e2 0x2c6c41044659046 0x3ec1f983f10066 0x118c236895b103e)))) (q (q (q (w 0x15a4428882308ce 0x11b43d388290a96 0xce411846708c6 0x62c232819d1041) (w 0x205c407892906f2 0x3ec1fb83f101be 0x11964288823103e 0x1e9c41480330a46)) (q (w 0x119c231846d12b6 0x2a2019c54b1046 0x118c236895b02ea 0xfc441180df08ce) (w 0xde409b40a987ee 0x207c07d83130656 0x37e41180a91052 0x37a09bc6090085))) (q (q (w 0x119c3d380a90066 0x1192019c46d08c6 0x20a41f983f51222 0x11b44ad87a70152) (w 0x37e411846708c6 0xde4375863108b9 0x152c019868b124e 0x2a441480df0dfe)) (q (w 0x119c231846d0f4e 0x10f2019c81f1046 0x5b41d540a98d6a 0x5d629381c881bf) (w 0x301a0ccc19908a1 0x1c1410841bb8376 0x32606480588393 0xda108c6150545))))) (q (q (q (q (w 0x1ad423440118022 0xa8e2928424806f 0x1621d5c3bd08e1 0x29dc02c44258ff6) (w 0x114635587f8887b 0x117215bc6b5056d 0x183c21d445d8d6a 0xd1e2e683468877)) (q (w 0x162008c0110fa1 0x183c3ea42c98592 0x2d634580b488cb 0x522216c3830859) (w 0x17b452e4149829e 0x32e0d580ca829f 0x6ca012c1a90049 0x76400241a98352))) (q (q (w 0x6ce2cf827c800b 0x10a0ecc2fd0085 0x7a4021427d85fe 0xbc6178804283d3) (w 0x10a17ec3090085 0x17ec02142ff8c0a 0x11a630380428613 0x10a238c5ff0085)) (q (w 0xc2c021435386a6 0x90612080428617 0x10a17ac2f50085 0x914021425984b2) (w 0x2460488042848b 0x10a04ac0950085 0x22c0214097812e 0x20e04180428117)))) (q (q (q (w 0x10a0f7c1ef0085 0x86c02142198432 0x87610e80428437 0x10a0f6c1ed0085) (w 0x90c021408f811e 0xd5e1ab80428487 0x10a12ec25d0085 0x97c021426384c6)) (q (w 0x87e113821e8087 0x8020ffc22703fd 0x89c1b04201844e 0xd7e113835e84bf) (w 0x298a113c22706b5 0xcc30b435b822e 0x118c233846d12b6 0x2f1c28240339046))) (q (q (w 0x9362f6824d057e 0x27921b0c6031039 0x187c6af44758a46 0x17341a785bd08f3) (w 0x148408a8835041e 0x11d468285550d6a 0x2bbc413881d103e 0xfd41f983f107ee)) (q (w 0xd84233846d08c6 0x7c42e1448d8066 0xde421844958b9a 0x20a416583348863) (w 0x7b432f82bb06f2 0x7b617e803303a6 0x187c31684310dc1 0xbf40d581ed0b82))))))) (q (q (q (q (q (w 0x12542aa84a71042 0x207c01983f707e2 0xeec06541ed86c2 0x170c2e087110c5a) (w 0xde41c181d31042 0xc4c07d832b131a 0x21444db8829103e 0xfdc246849503da)) (q (w 0xd841f9803307e2 0x7b666d88268197 0xcd629380970899 0xcd441483f50979) (w 0xfc41f9881d026e 0x12e422580650d6a 0x11b423a8d050b16 0x207409b846308ce))) (q (q (w 0x1cf21b0c3f107e6 0xd82218c137012a 0x10c400d819b130e 0x11d468283351052) (w 0xcc1f8881d026e 0x119c236846307e6 0xde451688208037 0x3a43b989470b16)) (q (w 0x21440e980330aaa 0x328413282630972 0x207424a80970896 0xfc42f585ed102e) (w 0x207c2e483f307ee 0xd8620c8c82866b 0x2092125c6b30495 0x8042f6801b0002)))) (q (q (q (w 0xbf419a4201902e 0x17c425388210596 0x32c30188250002 0x80640f80330402) (w 0x32c0f883d91049 0x40548824866b 0xcd440b85ed07b3 0x209c1fa881f0402)) (q (w 0x8061fb83f30496 0xcd61f983f507b1 0x17b42f88495102d 0x209c1f883350bd6) (w 0xcd61fb83f30496 0x18b4333865b03e5 0x16ec22588210d1a 0x25c25385c30b82))) (q (q (w 0x17ac2f685f1102e 0x92c41383f10066 0xcd410083f707e6 0x6c2f7881683e7) (w 0x7cc00088250196 0x92c413880f066a 0x7ce40f83f707e6 0x1ce2100c2cb1339)) (q (w 0xb3c10f40db81b6 0x7ce0f9881c8497 0x214219ac2ff0929 0x6c19841f383e6) (w 0x119c236846303e6 0x20941f989b687b3 0x7cc1ec85a7075e 0x42f881ec83e7))))) (w 0x7cc40b80cb104a 0x7b640f83f307b2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(2,262469584605138265085242023954),(4,16980435134),(5,69823399088004176815374468),(6,3173222820734786797589),(8,1026931227771412580),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,968354193227153448),(18,84672328638516),(19,8412152194057900466201),(23,139104731275453),(24,30831298131822893934518276),(25,80273342496892),(26,40878426359450087310965444868456882228),(27,1035948325315731656),(28,262461424171356899302904479748),(29,13423386765),(30,9002857885867223064628),(31,73753035317191153793925269),(32,262473816103792862365304913926),(33,8560081975006121230376),(36,309517050045328038043224178726),(38,4161183751),(39,14362001472),(40,29319771931447925521317892),(43,3910988990995329368068),(44,8322211925),(45,17614299400537457159160823277521403925),(47,1824005133320118278),(48,15504023687),(49,68725181653069),(51,1153049061848850608),(52,6936754982421592703109),(56,292756517445353489),(57,79792683055667943508590596),(58,9335124485567065891024),(61,139103322087612),(63,84121834545192),(64,8449572657244570042420),(65,110510113611816),(67,1071983720008442057),(68,315820256432429001266422416430377523617928),(69,84121834528808),(70,1771072099552969424901),(71,110510113595432),(72,84122371432488),(74,110510650499112),(75,110511187370024),(76,16779108542),(77,1139546507760050228),(78,20771337617173113915336937560414158872),(81,1153045214162165920),(83,123709421002838),(84,118211594469529),(85,16979255381),(86,1892545),(87,932333093527789620),(88,8275532635339926874530317626605612),(90,9445836474106330669256),(91,139104060448983),(92,1107999871435587756),(93,1044961020786090036),(95,1761473),(96,1842018978516606982),(98,138548733771828),(99,218258896773124),(100,436896998315434009),(101,1031442521966821508),(102,15101288663),(103,1787958191271911447),(107,10404378035472652779547),(108,141574580498314734954767695205386313449491),(109,3099426816347825291268),(110,15100207189),(111,106111194005528),(112,46733271146501),(113,1035953273654026336),(114,37782843027593490308734998),(115,490947339595644932),(116,563003285440004149),(117,604168542421333484611220045876),(118,14429610036),(126,144296340668922915324862718987061113847829),(129,28412966872742469168177156),(130,4612176957519572533273),(131,112710210723974),(132,9002839860471919697972),(133,87970796412980),(134,110016861820443816769265708),(135,10268876852),(136,84122639835188),(137,10000310324),(140,140753998930110),(142,15973769406),(144,5838544903),(147,4612100396325907300372),(155,15638011944),(158,9445602263833815384224),(163,574464933982809009617204076626),(164,977385583080054921),(165,16980385985),(166,468401852191678500),(167,1648374095245066310),(174,36875927261441581319364686),(175,9445602264932790042685),(176,140752589496473),(181,906270640048583645478945144878),(182,12953264180),(184,140754468896983),(185,9076843046387410395302),(186,118211393167513),(188,262474420308416722501153996804),(190,120411020517526),(191,9445777926760680521892),(197,262473817284528615862038634516),(198,126457259827301),(199,549493036447866899),(201,69521536631049977191538713),(204,1008889889078911009),(210,70126220901798828529885329),(212,990887585466425396),(216,53332153114692),(217,463926289104052231),(218,106115221422132),(221,828746454143213701),(222,9445602261634255274137),(224,106115489234960),(227,4612122914324849532953),(228,123709823770784),(229,65803398119358245669280176910197424134),(230,56631627399206),(231,106115489857686),(232,16913186940),(236,106114751766568),(238,1135026966690889852),(240,2150187988283678254020764377686056),(241,436884902009708561),(242,10773348923201055662084),(243,10773348927599370608644),(244,95118829191208),(245,56629546786838),(246,84122438516868),(247,90718635196456),(248,125905154768936),(250,95118829854772),(251,125905692565556),(253,623989487025315019758186430604),(254,126459139653737),(255,1026915284114505769),(256,1153027619291340840),(257,16779108527),(260,563017027187785773),(261,15101141145),(262,15101190334),(264,4575346525265165926444),(267,262471096758663081733174534164),(268,96218475716648),(269,127005338427432),(270,127004801294376),(271,95668719894569),(272,1139536614907363414),(273,127008962699471),(275,105565531840553),(276,4058770141607484596265),(277,15101288593),(279,47834259169287),(285,1135037413527888044),(288,97317987590184),(289,101716034101288),(290,101716705206312),(291,468412297619251205),(292,1787975784867209222),(293,105014568730665),(294,92797499547837548458850943535650564398435981490069510),(295,170158797049901239838965007394239340920836),(296,118761685827737),(297,123709487784083),(298,387356301359226901),(299,13540410107939457957927),(300,128105521225768),(301,118210990121105),(302,8560118009300832780328),(303,105565532651561),(304,8560118003803140194344),(305,8560118009300832550952),(306,8560118009300698333224),(308,9445602264933327044669),(310,77379701987470457665036326),(311,16980434996),(312,47834460635161),(313,4612140935321771057205),(314,123709823844560),(315,140754468659389),(316,1135033008500580391),(318,11879686184),(319,139103322169534),(320,9445872513900479094985),(321,110016861721360227189096492),(322,932349587208978577),(323,12483674284),(326,1842020082055028757),(327,468429893160804397),(328,3837197513300155637798),(329,3579082729299831693337),(331,11678351412),(335,104463940657302),(336,16980304079),(337,1013428127417245849),(338,563017030409134125),(340,112710344818820),(341,9445777913566272692397),(342,138554371768461),(343,8707732500884695056524),(347,8486515704233505390745),(348,1139528366220427350),(349,414377898519330841),(350,3355828239),(351,59380540940356),(352,936836693155184692),(354,127008694149313),(356,6107619413),(357,106115288473640),(358,262474118335216235877002027027),(360,113260906021007),(361,2150190451166439119284305637072900),(362,5131979494357221652079049376440324),(363,1153060609338540252),(364,968384431072116881),(365,1044961014946766885),(368,139102583390224),(371,12684009508),(372,55531176370217),(375,468430992873914404),(376,106114751782952),(377,77380587552798578355740704),(378,11879702568),(379,1098981124422664244),(380,77380329325398753589723261),(381,12483698833),(382,12953460776),(383,15638241320),(384,16980344884),(386,140753999143150),(387,127008962355252),(388,128108608659496),(389,11879456808),(390,9445795941160532385968),(391,574473393843658247406673633301),(394,213856689512452),(398,12550823988),(399,12013690932),(400,74357940935334443680751763),(401,5111711973284187454607561032073269),(404,32040260853939468195242022),(408,1013429777288773836),(409,1013420428889301125),(410,1031448572635545640),(411,846777896022474804),(412,9002857885867223318580),(413,1130506872912248884),(414,9002839868169239298100),(415,9002857882567748780084),(416,2028401911310838193864330094723078),(417,140750441922736),(418,126458938441830),(419,70126147029240944149037108),(425,106115287646248),(426,15089999660526313381934),(427,101715093651496),(428,1139536064412459049),(429,29139205824531),(430,105565532651573),(431,101715026550825),(432,563009331411722276),(433,1040450275608486089),(435,17181712589),(436,1040450275608510671),(437,1787942797303676932),(438,9445872513896452309044),(439,2097327),(441,562985690569449504),(451,309517048569435383161589932057),(453,4021840612566875078672),(454,138546787024920),(455,477429394961539092),(456,828757999954894900),(457,468430990793490473),(458,123152282419287),(459,8412183728603288600612),(460,936844940499099784),(461,8781713156155114905767),(462,106115557072948),(463,140753462059223),(464,1139534415615606868),(465,9261337509272361509036),(466,123709420675158),(467,2109625644049722315817836785893380),(468,12684992564),(469,106115490054319),(470,1022420481855356980),(471,8412372896833289773097),(472,4161232934),(477,12953575596),(480,495453140527947798),(489,139103255052384),(494,436884902143983641),(495,14942326625993236824068),(496,15091224628078475214873),(497,463926289976598566),(500,1040457422366900417),(502,1044962121573064897),(504,108311694327940),(505,109411205955716),(507,124804368744580),(510,127558851682329),(511,1035953268822188056),(513,1099004218328064201),(514,382841706414252057),(517,68725852823612),(518,127008090284233),(519,574473094674898860917516206212),(522,68725584339012),(526,633896635039470614642577350709),(527,633900867054710683605290983456),(530,436900846740611104),(533,140754468847831),(534,563009331411722260),(535,4612122914325856264217),(537,1013428127551463577),(538,8781713155606768705588),(540,68726054076475),(541,4021840609816753848364),(542,67076048461901),(543,3099219650765100589062),(545,3099332256699643002901),(546,564538440425052069116923682841),(547,81922609545268),(548,53332153114644),(551,123709420601360),(552,1139537714687484104),(554,1153060609204003004),(555,563003285842657312),(556,1139532215585603648),(558,17181630636),(559,37782621621646203585658884),(560,1135034664748851407),(562,4021840617514677665836),(564,128108474212392),(565,53332421566486),(567,563003284902903825),(568,15638257704),(571,309517049491786097645614063637),(572,130300517253171),(573,139103523487844),(577,118780872928278789386240038),(578,57181517570055),(579,262473513872351464558688509956),(581,9003056068993060839629),(583,851249055560015940),(584,109961162424344),(585,455599717226260582550557196340),(586,8560320698773867495464),(589,127008694149296),(591,3837386691975785865248),(594,454899300049502253),(595,70126146709437536547643445),(597,15503728830),(600,9445795929614452318384),(601,139102583783488),(602,968387732090126486),(605,436900846203306001),(607,123709420994624),(608,1751958533525987372),(610,119860794826885),(612,12953559092),(614,1010196854899893411803036221484),(616,292763115857379348),(619,1071983719337238694),(621,833201118925619224),(624,2398355985748044619813),(629,4021845122214286106644),(634,454917993894682649),(644,125907840344228),(652,118761685827734),(655,118210990121095),(661,436884902144081945),(662,936843840987472014),(666,9003051565391755378821),(667,224308627218493),(669,52232909922324),(670,562985691106353184),(674,262468981064588178354757353476),(676,8781695140107338227888),(685,15504023718),(686,127008023060630),(704,139103657705574),(706,47830500802579),(708,309514329667076999896604573728),(710,5111704542923278298332844489015432),(714,9445859000901902663855),(717,1130533264211607716),(722,127008761372873),(725,139104731537615),(726,846764700742025268),(728,9076766415366501589030),(736,1062977070777794724),(738,8449626711987856973876),(739,131401304367238),(741,16980549684),(742,16443547700),(743,126455716831366),(744,454914145603756037),(746,74357203016034098152145046),(748,12685000756),(749,139100905914420),(750,32947139744651717431042052),(754,35737282281494),(755,1071984270166769830),(759,477438192128532521),(773,16979959860),(774,1695937),(777,58830784634918),(779,16980303924),(782,309517049787042102961060036652),(786,1639370194458083372),(787,1436703261813415940),(794,1153060609606852813),(795,1153060609606819892),(799,3910998008641286930471),(800,1153060055823646822),(801,201218077605934),(804,8264825944944012353545),(807,16980418612),(809,139104597369025),(814,11879456820),(816,120409275179158),(817,609123927916993239555825434662),(818,981902929958609095),(820,56629211316271),(822,574474001627545014367587459225),(823,140754468692020),(825,562979093835259945),(841,8560320698774203703348),(842,532374972499419537690206568501),(844,9297843628468399939605),(852,1076486768202145926),(854,7231862344207974834228),(855,1044961022799355956),(856,3837377684775725506565),(864,722987208486467894123423760388),(879,140752589643984),(881,32038674240281149647765508),(883,292768064666509353),(885,1153060608667254972),(888,17181565100),(892,17181819070),(897,1139536613296578748),(905,213856219611140),(907,216055242866692),(908,218254266122244),(910,1751958533056086060),(911,222652312633348),(912,3318039),(913,224851335888900),(916,1819512527936544812),(919,2662693),(920,1564844),(922,17247993920),(923,1134975282529509415),(924,3099161102320341663748),(927,3252501),(928,436896995362414609),(929,3318037),(930,3350805),(932,262462935697579810963568525328),(933,436871705521192977),(939,3318043),(944,1108012517094449353),(946,1031447471111061600),(947,3252517),(948,56628070391816),(953,68723839246372),(954,140754468757694),(955,6308945939),(956,1769972931565568044),(958,1783483730447679532),(960,1819512527466643500),(961,1842030525603495980),(963,51682885672985),(964,563005484933021741),(965,127008090284164),(966,1139538264443338916),(968,454889953395261476),(973,57181517258799),(974,436884902009765913),(982,3219781),(983,105561505751093),(984,302090316577803481804960055340),(985,1099008066954502340),(987,1152978686124277801),(988,10140349690053241555507311054065060578441033990148),(989,3252551),(990,3285319),(991,3318087),(994,1824016129241759820),(996,32038895677780574549164076),(1003,3318097),(1004,120409275236502),(1005,563009333223759925),(1006,14905446628856040955950),(1008,14610384314611744284750),(1011,131398552559657),(1015,3318111),(1016,1031448023216103557),(1017,47832111587335),(1018,563017030140862524),(1021,563003286044188704),(1022,118210251685995),(1026,55529364168745),(1029,855780697969049745),(1035,1026900988382969956),(1038,109960961769604),(1039,80273342496852),(1042,963850593599782998),(1043,1035908187637710950),(1044,684627416702812184),(1050,56628405936150),(1058,463918593932075033),(1064,1008886589873487968),(1072,68725584339004),(1074,59380540940324),(1075,68726255427661),(1076,127007351972033),(1080,60480052568105),(1081,563007134804648013),(1082,47830903496712),(1085,1071971074416623751),(1086,126459138875433),(1089,1139542112465559636),(1100,1765467685556437033),(1110,495453140528185385),(1118,28412966872728175315566596),(1122,125357748199465),(1123,120411020517574),(1126,4026966036),(1127,1035953271506542656),(1128,12396648917279309037584),(1135,900803494867902497),(1148,2515281265576933626857288125284398),(1160,1013428127752855750),(1164,463924093772251215),(1167,563009333223923780),(1168,562985691710398512),(1171,46733271146521),(1175,382835107532316694),(1176,47830903496724),(1177,17181819091),(1180,3837138962656239099909),(1182,118761685926038),(1183,118761685926041),(1185,84122774044756),(1189,1134995625105686592),(1192,495453140528439366),(1195,3911137635074820390988),(1201,118761685852295),(1202,17181761708),(1206,139104194666711),(1207,14610384306913283522592),(1208,55528894308372),(1210,1044962122311327951),(1211,17593863946245),(1214,262471096758649569834780794900),(1217,3172948079714691497988),(1220,4612122903329531928601),(1222,3557064724),(1223,117660629925952),(1224,32039854985043497118449708),(1227,968384434159108228),(1228,16980418748),(1229,1135033565236396137),(1230,1153027619828400281),(1232,50583239294995),(1234,563000536660934676),(1235,98531513050719486512644174),(1236,68726725288027),(1237,5838979091),(1238,563009333559468052),(1239,105015844151461),(1241,140754468577468),(1244,1013428123457339524),(1245,725163659089313856),(1246,1824004580007124998),(1248,1139534415481462938),(1250,382843355748802580),(1251,1153045214162190489),(1252,140753998692475),(1254,8560194581487600410695),(1255,84122774044758),(1256,127007486173270),(1258,14905446628855168466976),(1261,7895895594564756512854),(1264,1769943792292634630),(1268,4026966052),(1269,32040223973969267557703684),(1271,16980336855),(1272,29139205824517),(1273,1044962122244161712),(1274,563003285440143392),(1275,4161183782),(1276,16980091054),(1279,3837377660034230853670),(1281,77380034150470326601253037),(1282,1153052362061512877),(1284,16845750444),(1285,562985691106377760),(1286,563009333223538710),(1294,563017029335531597),(1297,46732801245209),(1298,1026930671908069381),(1300,4612100396326712680473),(1303,495453140528119846),(1305,468396903785209861),(1308,68725651431484),(1309,563000536661000252),(1313,120409275236494),(1318,3910998008641085620268),(1319,135255903920318),(1321,140753931919567),(1322,22542136057863),(1324,12818104342),(1325,3557081110),(1328,563000534983155732),(1332,16510730427),(1334,454892702778163205),(1338,1153052362061488304),(1340,14905446628855839596585),(1341,1099005318041018569),(1349,16980492503),(1352,3689691126247949647876),(1355,14429986988),(1357,192420978090061),(1358,126457259827241),(1360,1153060609606852796),(1367,7932928701997742456968),(1373,135255903707313),(1378,4612172464368527310884),(1379,140753998692524),(1380,91266646589540),(1385,32039670540121858879045636),(1388,37480611392548597437677612),(1389,218254736023556),(1391,495453140528414761),(1394,382828510462550021),(1397,3837377657284981891077),(1399,1040457417802956932),(1404,436884902143926289),(1407,15503991003),(1408,2150190451166439119284305637031940),(1410,2072807),(1411,4160954387),(1413,53332421550148),(1414,140754468659390),(1415,4094124070),(1416,17181818943),(1419,855771900198133895),(1421,16980304065),(1422,9445872500154435895448),(1423,1153027620231151761),(1424,468430992672604201),(1426,56631627472937),(1436,6494033124651959435400),(1437,1837515932202229766),(1439,68725651152941),(1443,68726725025851),(1445,8389484636),(1446,3910998008641286946860),(1451,68725651284027),(1452,137454927143102),(1454,972861642084851847),(1460,120410953269398),(1461,9445840982105078423750),(1465,15503728817),(1473,468400752277233669),(1474,3099287203109908037636),(1475,16980558062),(1479,1837521430901375054),(1483,16980304062),(1486,137997098778716),(1487,12953452605),(1491,5838782483),(1496,12818202662),(1497,16912310364),(1503,1576312652513886279),(1506,105784551419033653483290646),(1507,4575283473772683313201),(1509,262472306053458115184344793110),(1513,7181320245),(1514,292766964148019217),(1515,1108009217821393049),(1520,3837386693622905561120),(1521,1067410293204492356),(1529,14315123789751604518916),(1535,7674638263316085088392),(1543,9445795942809799827632),(1545,563000535318634528),(1547,1153045214095024288),(1549,436884899660742676),(1552,1153045214430683337),(1554,16980418780),(1556,1008890439305035872),(1558,1044962122311262409),(1559,17181917415),(1560,53881573187643),(1562,17181565118),(1563,722988418703555085364703068164),(1564,391841756427231236),(1573,16980557999),(1579,1153045214162190481),(1581,562996687028002841),(1586,67076786634805),(1587,292763115857453076),(1588,138003206561927),(1602,118211594469526),(1603,923334691372802184),(1604,140752589529248),(1606,563017029805154349),(1607,2597141),(1610,1049465172316979241),(1611,1153049061916008624),(1628,2150190453282059294599408634609668),(1633,1071984270166999238),(1634,127558852591782),(1635,123708011675824),(1636,123709488111800),(1638,563003285440069692),(1644,554661821920322225003855773841),(1645,15504023750),(1649,563000534513369133),(1650,563000534983090213),(1653,1639378441399214124),(1656,127008962699465),(1658,7969961814927749578888),(1659,1475820599486753849348),(1661,17181425775),(1664,1130538760830238870),(1665,9076870059187202670742),(1666,1008926177124515936),(1671,828746454143238280),(1672,140754267463870),(1675,454892702778335252),(1678,247606143699950350403966746630),(1680,1918569482702643314692),(1683,47832916992025),(1689,563003285440184340),(1698,56629010014249),(1700,1108020212937572502),(1703,46732801286149),(1704,68726725238869),(1705,68723436593172),(1711,68726725247027),(1712,563009333223735334),(1715,15089914069593136472110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2080911 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc0ed810510c9 0x205a019c1ed1052 0x2072019c0330196 0xcc41383f70b4a) (w 0x19141f985e08067 0xcc00d410587ee 0x41623881048067 0x412019c033103d)) (q (w 0x32442841058d66 0x20940f6882901ba 0x1622019c81f0066 0x3262c5849d0816) (w 0x141c01980cb004d 0x7b441489b910a2 0x7ce4d489568197 0x6cc5f0871912dd))) (q (q (w 0x32e065801a87b3 0x209a1f9c0c90b0d 0xfc419a85f115de 0x2094000803307ee) (w 0x41441343358196 0xcd440b83af0bda 0xcd606588250002 0x137c62b43af903e)) (q (w 0x14bc47288390e0a 0x504010832c87eb 0x87c23840f781ee 0x191434e85e10bd2) (w 0x1a3c2d24141985e 0x7d4382833f0a62 0x1ad414385d90282 0xea403441f58226)))) (q (q (q (w 0x44c0c28731030e 0x26f44d0871e80d3 0x148421b851a8227 0x61e1a983e6830b) (w 0xea613e82f5050d 0x4943b1800303c9 0xdec1c087210e3a 0x854195832d0fba)) (q (w 0xc4c1a58255069a 0x8562aa87da824b 0x25a196c3831199 0x5560ab8155044e) (w 0xd361f2858f07cd 0x23f220cc3b30131 0x2d62218c5f319b6 0x2c8431e86851762))) (q (q (w 0x179a21bc20f115a 0x4da10ec427043a 0x109e33d86770fce 0x258c28c813110a1) (w 0x4440f783368263 0x113627989968223 0x118e13285cf04c1 0x23f2233c27d04c9)) (q (w 0xcfc2e688e505d2 0xd5c103834b0622 0x1e4447e42e9866e 0x7a40fb82df040e) (w 0xedc174829703a6 0xac408785d90562 0x19a40f0834085d3 0x1b9c02683cf1356))))) (q (q (q (q (w 0x3412026c3b70626 0x19142848c2d149e 0x23f447f88d70b46 0x17ac2f985f103a6) (w 0x1320f0c23d046e 0x240445a82e90706 0x13628383d3120a 0x1c1c16582fd0379)) (q (w 0x23fc47280010be2 0x134056804d0562 0x23fc2f88394809b 0xba604b88d6837b) (w 0xd0628884a10a1d 0x26720dec0ad0379 0x11b6165870705fa 0xba413141bd837a))) (q (q (w 0xba402144758bd6 0x11d41ab877303a6 0x141c1e989050bd6 0x11d61ca81bd116a) (w 0x343a246c13711ad 0x1dcc08781ef1852 0xf4c482826503a6 0xba40de88b50a0e)) (q (w 0x12643158d0485d3 0xc8c3ec87e10b82 0x65c0d1843f017a 0xa2429e854b0eba) (w 0x34740248717018e 0xecc08a812311fa 0x296c19480ef0052 0xc4c3b9832d13ee)))) (q (q (q (w 0xba41ab82430706 0x11d41028ba7091a 0x6f445a81351202 0x12628383d3120a) (w 0x1cc452d8115053d 0x904102839102ce 0x30a40ab40bd848a 0x9840d3808b0292)) (q (w 0x74c077848d0e62 0xa5c0b38773065a 0xf4c48281bd116a 0xea417a80bd0a0e) (w 0x2f2a05ec04904fa 0x1ddc276840b1536 0x1fbc28383d3120a 0x6f445a89010e52))) (q (q (w 0x1c7c272822e8247 0xd243a181230202 0x24040ef83290e52 0x1dcc0148383026a) (w 0x22d428383d3120a 0x51c0c84123837a 0x28ec46b854b0646 0x65c12c84e5061e)) (q (w 0x23f407781670e62 0xc4c19583cf0246 0x22d416e8a0b0706 0x141c1e98905037a) (w 0xea418580bd06ae 0x126472804904fa 0x1dcc0ea83250f61 0x2d1c00240bd8da2)))))) (q (q (q (q (q (w 0x28ec2ac80bd06c2 0x17cc2f888fd061e 0x427280f50bd6 0x134480838311ca) (w 0x24140de88b50092 0x293a002c50707a6 0x87c3b08d05059e 0x156c2d180610806)) (q (w 0x235c2e686b30c8a 0x17cc2f888fd11fe 0x1405ec3950092 0x29e439483b0800b) (w 0x83c3b2412385ca 0x120421d4147840a 0x10b45308d5303b6 0x2f41c1832f18ce))) (q (q (w 0x22d40268049000a 0x141c1e98905037a 0x12633e86da800b 0x13645a80ad11fd) (w 0x12c205ec20514b5 0x1ad40174149895a 0x25dc52a8716805f 0x190c1f58811032e)) (q (w 0xb0c18d83b31576 0xd3c1a8863d0946 0x55e10781eb0782 0x59e482861707a5) (w 0x1b942ed84890b29 0x172c361862f08aa 0xecc6a288fe8347 0x1b0c1e98b0d185e)))) (q (q (q (w 0x235a0b3c90502ce 0x26cc4fc8595099e 0x1b0c4f78d050c5e 0x24141e986b50542) (w 0xa8422c8c24837b 0x23a2120c999005e 0x191421542598782 0xb0e0f483ba853f)) (q (w 0x2a5c029862d081d 0x3c4cb801716d2 0x3e32d8657002a 0x87200ac0270719) (w 0x992029c1370c8a 0x86402a828703d2 0x11c410d817280ab 0x8761078a2e82e7))) (q (q (w 0x4c00b80191371 0x22c2167c5650abe 0x9f433d414b8296 0x271a174c2ff0c5a) (w 0x7c42e0430f898e 0x147c1d7432385fe 0x1a2c18243258fe2 0x254412b814e860b)) (q (w 0x6fc644414f839a 0x1a64292830f03ba 0xe8a0eec1d111de 0x19144f98257940a) (w 0x7e4204859a8653 0x5c01941f98c72 0x3222019c0130032 0xadc0194361838a))))) (q (q (q (q (w 0xca1cac2a30866 0x1ad410686f70d92 0x4544998c848067 0x8741a884110c7a) (w 0x9721d1c20f0f6e 0x4c1d7405580aa 0x3212009c019002e 0x1acc0a085e900ba)) (q (w 0x30bc34e86451266 0x134c3198676802f 0x10a402ec0130033 0x10a400b4141802e) (w 0xce41ed85990a5e 0x19dc61782a70d42 0x5b432284c714a6 0x1741ce8303077a))) (q (q (w 0x8941ed825c80bb 0xaac153800f0066 0x19c60782c5152e 0x136417e86790c9a) (w 0x2c441a8400f826e 0x96612c80678c7a 0x952002c00511e1 0x155404e42ab8766)) (q (w 0xec6470809d84e6 0xb4a1edc1e90721 0x10144f8892f0702 0x214c3348927033a) (w 0x102646e831311b6 0x1a7c63486a90a2d 0x102e35a86f70df2 0xfce1c1855507e5)))) (q (q (q (w 0xbca207cc870025 0x26ca179c6ff05fe 0xa844f7801304ee 0x9de00088d50dfe) (w 0x10ae1858091081d 0x32a219c3f311c1 0x69c076815300fe 0x44446a8491139e)) (q (w 0x15542c380c906f2 0x9dc2198357018a 0x4a03fc001026a 0x30941d98563186a) (w 0x23dc37f88f3024a 0xa844f7842a818b 0x65c00088d5106e 0x4a065c07f033e))) (q (q (w 0x2452092c4b50fb2 0x4d41d882778f5e 0x123a065c0cb0002 0x7c41a3833707f2) (w 0x244557433785fe 0x187c1fc8322868f 0x12441a388368763 0x32c46a8357026a)) (q (w 0x403f8197033e 0x1e341d9877480ff 0x27a446681d3001a 0xde437f80ab0bd6) (w 0x202065c1fd1332 0x2ac06583570c2e 0x1412065c1fd026a 0xcdc07789ad0762))))))) (q (q (q (q (q (q (w 0x23842aa84a706ae 0x1fc2f581fd0196 0x4a065c40900ff 0xa8401b83378346) (w 0x23541a3c6ff0d6a 0x1fc00085310196 0x19a426882d28197 0x1a64202892f13e2)) (q (w 0xc4c1f988631226 0x67404e88628763 0x39a1f9c0010762 0x354407980f907b2) (w 0x255c4be80f3882a 0x161c24e88db10a6 0x44fa8c130b16 0x2d6207cc5551696))) (q (q (w 0x1a7422e87310cb2 0xbfc24a83230176 0xde407781fa8177 0xfe401d8ccd0a0a) (w 0x237c07c41fb8aaa 0x32e03f80cb11c2 0x1bfc15086350025 0x235401b81fd0d86)) (q (w 0x17ac25388e100b2 0xfc19f403783fa 0x45428d86a70d46 0x13341bc87830bca) (w 0x304c2c5849d0192 0x2d5c2e6858713ea 0x2ea07cc5551696 0x238407c819703f6)))) (q (q (q (w 0x6342f586b5068e 0x7f4298803703e2 0x3e605588d4806f 0xacc1a5838b1abd) (w 0x1e0c1db83d505c6 0x304c2c5849d099a 0x2d2c5ab858713ea 0x238446f81fb8aaa)) (q (w 0x32c0c6803701f2 0x22c1d7403780fe 0xbdc17a805504ca 0x42417f810f0722) (w 0x1560f883570b9a 0x141201bc03711a5 0x3ec15d89ad05b6 0xdc457407f8aaa))) (q (q (w 0x241437f81bc806f 0x32e1ef81788117 0xf441da8729090e 0x3e63b983830a7a) (w 0x235a084c3f90175 0xd5c0404037806e 0xb5c2d582ce8103 0xadc05a81dd02f3)) (q (w 0x2d635a87050a4a 0x2dc4f7862f0025 0x233405a88630b56 0x235435a8037124e) (w 0x1baa05ac03701ba 0x1c141508631059e 0xa1c1ba89c0816f 0x1ec05b864d0026))))) (q (q (q (q (w 0x1ee13f896d0542 0x2d41bc803711c2 0x2d601b80dd11aa 0xc3c0df80a30025) (w 0x214c3828525056e 0x2d41c18037124e 0x8ac09585c6816f 0x1be419886611486)) (q (w 0x8340df87051912 0x233442b82550766 0x2dc06e8383124e 0x4a05ac037016a) (w 0x1c1410680b78232 0x2d430b88e08233 0x4c2638c96816b 0x1c1417f81f102fe))) (q (q (w 0x192c17c81c88257 0xd9c0668013098e 0x33635a8705035a 0xdc382845d04fa) (w 0xdc06e88d5016a 0x1ad43828178806f 0xd5c1ed8296816b 0x22bc01b88d282f3)) (q (w 0x4f60ec813c806f 0xf940ec82f1052d 0xd4c26483bf0356 0x636236803682ff) (w 0x63429883bf0815 0xfba0c6c0370e0e 0x1c240e284c9027a 0xeec4e4413d86a6)))) (q (q (q (w 0x6ae1bc839d0dba 0x331a017c02f00f5 0x6fe49381bd86f2 0x214a09ec13d006d) (w 0xbf409e8395037e 0x2d6209ec037031a 0x1a7c28b418d8c7a 0x4f609e88d2837f)) (q (w 0x214c07d844911ad 0xdc1e2804f08da 0x234a0e2c8d3027a 0xdc0e280a701ba) (w 0x19443a41c5827a 0x7c40da8265032e 0x42f581fd10a6 0x4f41e282fd009e))) (q (q (w 0xdc0e2835302da 0xa04009403791a6 0x1b0c37f82a113de 0x41c332413d8d6a) (w 0x4b4128815502fa 0x41e0d3852712c6 0x49e1898ce3024d 0xfca083c107006d)) (q (w 0x243a0aac85f027a 0x1ca422d8611134e 0xb743e084f507aa 0x994391871f0d82) (w 0x19402381170ec6 0x4fc268831503a6 0x3ec4f88a23028a 0x141c09b8155033a)))))) (q (q (q (q (q (w 0x218a0aac35d0626 0x141c42f809d027a 0xf54487872882fb 0x99436082dd0bda) (w 0x45c03287630e3e 0x51418a81d30236 0x27c4511892f09a2 0x17ac0be819d01f6)) (q (w 0x5561ae831302aa 0x4f445f8555024d 0xdc0aa884f01f6 0x33e067813e82ab) (w 0x216462d813d1209 0xdc0838155116a 0x100439781e4820f 0x27142ac82950b66))) (q (q (w 0x28a421680e1065e 0xb3a0aac0fb0706 0x6b42cc417d8542 0x6d629184d90e0a) (w 0x1a52083c037020e 0x4b446680ef034e 0xe0c09e88ee838b 0x7160e281c99162)) (q (w 0x23bc07cc0f101f1 0x27c40e4813d0656 0x71442a819d0626 0xdc47288b111d6) (w 0xca09ec10711d2 0x1c141e883b30ace 0x65c0be88ef0706 0x13643828275182e)))) (q (q (q (w 0x41c458813d0a46 0x32c07e4033806e 0x341da80f50e52 0x23cc31a80c4801b) (w 0x74425286c30dfe 0x233404e8669001a 0x447b80e10626 0x206c0b540cb826a)) (q (w 0x1f746b387bf01fb 0x41e2cf8be1093e 0xb8426e830b0111 0x23cc0838197033e) (w 0x74437f89991366 0x25c06583790706 0x23dc47a8037026e 0x102044c00111e2))) (q (q (w 0xbcc479810717c2 0x24bc0a281d1008e 0x215c0ce80fb038e 0x23c447a88f70112) (w 0x155406440418002 0x32044c059084a 0x23344f4828b11ee 0x3607083d70112)) (q (w 0x8543d789190bb9 0x16427282c90362 0x74433480c48113 0x129c189830b190e) (w 0x67c04488f31076 0x36070800d032e 0x1640e8899911e5 0x32062c3790706))))) (q (q (q (q (w 0x2244938857012e 0x3606280e1026e 0x14482815510b1 0x17b4006408987a6) (w 0x9cc2538906801b 0x22400685811226 0xcc01b81370082 0x1b7c3788330801b)) (q (w 0xde420e89b30c62 0x215c0aa81d1124e 0xdc26c870502c2 0x36019800d01ba) (w 0x1dc4fb82b50185 0x1c9c0d08213057a 0x924389875f0efa 0x1a0435e8ce3045e))) (q (q (w 0x5744fa806308fe 0x246401589eb01ea 0x4d416481b10892 0x1062aa84e51176) (w 0x744020807f109d 0x22d42f588cf0bda 0x12fc4c784b31166 0x36019800d1172)) (q (w 0x6bc33082850025 0x13741cc89f88083 0xbcc0cb819f1072 0x25c47386ff1542) (w 0x1de47786c3006e 0x22f439c8211031d 0x23344f480290886 0x1614235816280ff)))) (q (q (q (w 0xc4c536871f018e 0x33ac43240c38eae 0x20340618327072e 0xdec3ee8d670efa) (w 0x167c2d388eb00fe 0xc4c25284850cd2 0x4d447288e900ee 0x14f42be8ce280ef)) (q (w 0x155c31087da80ff 0xd0403f899100b6 0x36c45e83b508d6 0x12140148443087e) (w 0xc4c3b9832d0cd2 0x23a4475813500ee 0x239401988b111c6 0x2f5467b4077801a))) (q (q (w 0x50c16a80f10702 0x47c242893113e2 0x30e0ce88e311d2 0xcb424289f1049d) (w 0x67406188ef023e 0x23ac472807710aa 0x3445888e311d2 0x82c01b40778066)) (q (w 0x13642cb40c380ee 0x32e3808569035a 0x34405080b30661 0x143a059c1b701a6) (w 0x82433f86bb178a 0x3c44f08b010fd2 0x19a424280f7076a 0x47c1898d27065a)))))))) (q (q (q (q (q (q (q (w 0x30c42a80cb11de 0x238c47488eb006e 0x15e4019800d1162 0x312c4fc407780ee) (w 0x27a40e9878d0d2e 0x40a061c99906f2 0xa4189805b00fe 0x3e202dc32d0ee6)) (q (w 0xcb4014805b033a 0x239406188ef0ee6 0x239c45888e311d6 0x3094441807480ff) (w 0x1bc436f801280eb 0x13643b981d30a12 0xba403a88ef0e0a 0x239c03f84d90e0a))) (q (q (w 0x23a403b85eb0bda 0xdc019800d1162 0x2f1c27b82be801b 0x118c0f783348067) (w 0x1d61ab812f0252 0x304c10b80f312ad 0x1de3fd849d00c6 0x113203fc1e908cd)) (q (w 0x4b4128893f006a 0xd629386b502ea 0x4cc0c240cb86ae 0xc7c24a8693066a) (w 0x34623486a50d4e 0x4c05cc6af0171 0x14845b484410d46 0x6c069c13312c6)))) (q (q (q (w 0x2ec0768407132e 0x243409b81f10a12 0x53a06dc6b50c2e 0x2f541da872900be) (w 0x13ec0c5405f8a56 0xf742738033049a 0x2f8447c83b51862 0x167c0ce849f0366)) (q (w 0x17c14787488067 0xcc02fc3d70a56 0x6745f081b3093e 0x244c48a838d0b3e) (w 0x36e00080db0c2e 0x26b424e853b08c9 0x27d42c3858b1826 0x56c0ac819701de))) (q (q (w 0x25c293835700ea 0x42420a40e18aaa 0x161c2c5849d12ae 0x15545d9800113ea) (w 0x25416040f18d9e 0x3ce0cc809589ba 0x216c07880f7832e 0x117a070c13701c2)) (q (w 0x255c10b84150056 0x1fec4fa8c13093a 0x3840ce80f1885e 0x1b3c2aa8bb30002) (w 0x1464226893c81c3 0x149c1ab80750222 0x1eec07e40f9812e 0x167c5f0896f0f06))))) (q (q (q (q (w 0x3241bc80f910ba 0x161c2c58c13093a 0x2d5c3678bb30002 0x56a064c1370aaa) (w 0x25c293835700ea 0x4dc064819701e6 0x29435640c981c2 0x112c4cb866503de)) (q (w 0x20c0478334814b 0xfe409b80ed014a 0x12744ab8533082a 0x67421787fb0972) (w 0x2ecc07088670192 0x406d86cf0aaa 0x1a8c05c8d04811f 0x4cc220852116d2))) (q (q (w 0x3b44cb801b0262 0x7c428480bb080e 0x2b6a00dc1370d6a 0x51409f82ed00d6) (w 0x1df438e89bd0f0a 0xf5c1da828f0f02 0x84177406b87a2 0x51409f8adb0046)) (q (w 0xdf43c0877d137a 0x2f840d9806b070a 0x32c42c80f70b3e 0x185c482801b11fa) (w 0xdc047890111fe 0x136c01a408f801a 0xfe40754035909e 0x7c42e680bb01a2)))) (q (q (q (w 0x10e41c440a58d6a 0x2b4c43086230f32 0x127c4ab81f30226 0x219c00087fb0366) (w 0x2e62aa85d10b3e 0x65c0cd80951065 0xd405288b70172 0x22e445a8617117e)) (q (w 0x3401b808f1176 0x5e404d8c4a806b 0x1374160408f86ae 0x65c0cf883b012b) (w 0xfe44e6814e8137 0x124c5ab858b1826 0x127c04781d10aaa 0x204479859f0136))) (q (q (w 0x23d4006809706ae 0x4dc4c788f111ee 0x20601b8001006a 0x167c0d98be100d5) (w 0x74417988f30066 0xce0ce800111ee 0xcc2aa8077085d 0x23c40408857033a)) (q (w 0xd44c788f511ee 0xda019c001001a 0x1b0c31b4035836a 0x4c3258a0480d7) (w 0xdbc1b386df052e 0xcc38284d9026e 0x562019c00d006e 0x149c1ab810f00ea)))))) (q (q (q (q (q (w 0x2941ff4075812e 0xcc2f5807510b2 0x3401b8617071a 0xcd44cb80d280eb) (w 0x142407680bb080e 0x1ad42f5899b03e2 0x6e052801a80ef 0x24240ce855501e1)) (q (w 0x6e283801b01c6 0x255c0f985af0829 0x15542c3842f093a 0x219c071890f033a) (w 0x1dc00d85a70bda 0xcc30b8507006e 0x34ca00dc075001a 0x233a03ac5551472))) (q (q (w 0x6c45a88bf014a 0xcc00680370c2e 0x864231401b806a 0x25c1ab839104c2) (w 0x23d42aa8292806b 0x17b4479407791fe 0x2ac2c0864f0103 0x216407b81fa811f)) (q (w 0x14202ac5a700aa 0xb240d884490056 0x26c04088f48137 0x6740fd408181c6) (w 0x104c0608b8e814b 0x9c41c782c9082e 0x29448088f10f0e 0x2042d3805500ee)))) (q (q (q (w 0x3401b808f03a2 0x22d202ac01b0066 0x3402a88b30136 0xdbc14b40558036) (w 0x1de26c870505d2 0x3741a285ed11e6 0xdc019801b00aa 0x43c67a401b801a)) (q (w 0xce04b852706ae 0x1104009864b10f5 0x265c4b1813316d2 0x2ec284840707e2) (w 0x2f8402f405583e2 0x6742cf849f0366 0xd5459d814e80bf 0x127c02f838506fa))) (q (q (w 0x239c2cf8be10366 0x141c47580ed00aa 0x22c40198855033a 0x3430b88ef11d2) (w 0x152019c01b006e 0x239c01b800d01da 0x6c47480330bda 0xdc0da801b11ca)) (q (w 0x13b406c87768067 0x47c4988977170a 0x250c0a940558366 0x43c01a81a703de) (w 0xdc09b8357012e 0x10a01ac01b001a 0x2e141d48ba7040a 0x194090801f05ee))))) (q (q (q (q (w 0x173409f814301de 0x67408f813703e2 0x127c02a40439162 0x10c47385ed0b3e) (w 0x2392021c8b1033a 0x1184198405580ee 0x1c1436f806b06ce 0x10c47284d900aa)) (q (w 0xd442a88e3026e 0x3400d88e90066 0x374053400d806e 0xce05f800c8037) (w 0x21641df826901d1 0xf140278059133a 0x21645cf80e8806b 0x13c02c80350596))) (q (q (w 0x1c1c17e83c50066 0x20c1124035801a 0x4dc1d5826504ba 0x2f4c1c7404385fa) (w 0x3ec019804f09ca 0xd600683c5006a 0xd400d800f182d 0x3e0068707006e)) (q (w 0x349c1d987070685 0xcc471820110aa 0x3c006870705fa 0x61c1618042801f) (w 0x13241a9870705fa 0x3601b800d001e 0x25d44e886a30151 0x138c632400f8a0e)))) (q (q (q (w 0x46c3918537127a 0x306c1ad818b022a 0x1e2a019c0fb033a 0x1442c4035803a) (w 0xde067877c800b 0xaa2021c4511849 0x2824009819103f2 0xecc04c8661034e)) (q (w 0x15652d89f7022a 0x343228a8b11c1 0x1ebc04e88d680bf 0x241202fc50700be) (w 0x13d454582770066 0x172449380350062 0x4d42988c5b0c8a 0xa7a018c00d00be))) (q (q (w 0x22ba019c8bf0e6a 0x4542ae40318062 0xc426b820514b6 0x1312018c00d0c8a) (w 0x149c336800b118e 0x135c0298471012e 0x169435184230c8a 0x1acc5c381d08017)) (q (w 0x22201ac00d0c8a 0xc401a838301d2 0x17d41fd81ca806b 0xa3412487c11002) (w 0x155411784ff024e 0x12cc45988bf09ca 0xd445d88b5131e 0xc600685c90062))))))) (q (q (q (q (q (q (w 0xca44ba84d30025 0x2bfc3828c2f0d3a 0xd406e88d4806b 0x281439886f480bf) (w 0x1acc02f84d90652 0x11c401887050c8a 0xfb40094031801a 0x17e3228707073e)) (q (w 0xc601880ad0019 0x170c30f83f9123d 0x168c0f885cd0b7e 0x68c1cf801280d7) (w 0xcf203bc2a10dfe 0x5cc01f8287063a 0x168c18381f10b9a 0xc24035403f88e2))) (q (q (w 0xe243b3879480d7 0x20e3598b6a8103 0x15741fb80690239 0x3b447080530b4a) (w 0x1a6359864500ee 0x1acc0b9869d0405 0x282420c408982f2 0xb7413e82f507ba)) (q (w 0x255c6a8861f0cea 0x161c4fa84b9093a 0x11c4322819d085e 0x214a047c5551766) (w 0x45452c40898112 0x1694102855d023a 0x23c044809d89ae 0x1acc32280770a0e)))) (q (q (q (w 0x7d41fb406980d2 0x1a94076840d14d2 0x108c2d2800b0436 0x1a4457805309ae) (w 0x3432280310d66 0x86c2ec83ac8017 0x11c43228cc51986 0xbd410d826280d3)) (q (w 0x2c46b408988e2 0x2e0068645013a 0x14661c846b00a1 0x2c018826f03a1) (w 0xc84082409d801a 0x14d40b98c2d050e 0xc1c0f885cd14f6 0x14c23886b30b46))) (q (q (w 0x11245128050814b 0x155403588d50362 0x19143598a6880a3 0x25c03f8089050e) (w 0x26c047885706ae 0x11c4005803100a2 0x14604e86cf001a 0xc4028809b1165)) (q (w 0xff400240518016 0x2c238805111e2 0x2e018817f001a 0x19142388a7500bd) (w 0xcda028c2fd0e0e 0xfa035c7050b56 0x156c09580a5048a 0x60201fcaff0d66))))) (q (q (q (q (w 0x1c1425f841f032e 0x3444156837506e2 0xca433883a90476 0x4c2698a75140a) (w 0xd4035803f08c2 0x19142388aff0e0a 0x2c018800d0d66 0xd4c664801a807f)) (q (w 0x2e018800b007e 0x130439d401b91a6 0xc601481010886 0xfe02d81df059a) (w 0x178c1688091190d 0x47409281950752 0xecc0d3800f14d2 0x1dcc09a812d0886))) (q (q (w 0x191454588ef065a 0x2c45886b308e2 0x2f2007c00d00a2 0xb743be825d15b6) (w 0x1e7429e83b7076a 0x21541ae819d1312 0xcb40e98029001e 0x2a2c47783830ee6)) (q (w 0x239447580511162 0x3423886450016 0x1dcc01f832c801f 0x342e48b0511de) (w 0x3c47188e511d6 0x11b445840298016 0xa600581350052 0xa401fc3fd10a9)))) (q (q (q (w 0x11c4005800f11c6 0xea4501400f801a 0x1acc53489650106 0x1c1457f84710c8a) (w 0xcfa007c00d001e 0x1a9403485d90486 0x1694223821b0d1e 0x6c02984d70846)) (q (w 0x2c006800f0c8a 0x25c04481788053 0x11c400d803f06ae 0x34007802911c6) (w 0x340437b400b8016 0x1edc1d981150822 0x3635a8d45106a 0x10da007cb1b1171))) (q (q (w 0x146c28c869f0822 0x3d44d0401b8d6a 0xfe08a801a8053 0x1fd201cc2490071) (w 0x14e1bf80518d7a 0xd441e083b30319 0x3484699405b841e 0x1ae6a4833e80d3)) (q (w 0x1a7c36483690025 0x104434f891080ff 0x6c08a81eb00b6 0x17c401f805a8107) (w 0xfc20881be807f 0x20a01fc6b50f6e 0x1a2202dc5f10a46 0x30da041c31b09d2)))))) (q (q (q (q (q (w 0x28cc18a81390ec6 0x23e0b480248113 0xd2406389390479 0x250c58b81ec8123) (w 0x345c2a98400812f 0x13a401483170a06 0x742001c00301ea 0x24470409b8572)) (q (w 0x243204ec00b153a 0x2c2f9887d0012 0x235c67888fc814b 0x29e2f885f311fe) (w 0xbec054c48b0a91 0x4c46288370d1a 0x157404c8a69023a 0x2c2f586b5149e))) (q (q (w 0xe143c440ab8c8a 0x2ee20180128173 0xa05ec0bf1171 0x75426089830f56) (w 0x83c02386130472 0xe6a78769106a 0xe6a060cb971225 0x1a3424580550c56)) (q (w 0x1842ad85f70026 0x26408e82790446 0x244868863149e 0x2c00180c10c8a) (w 0x2635a85070766 0x27fc25280f50dc5 0x1561898d4f12e2 0x3ec0ce8c67006d)))) (q (q (q (w 0xed400580550012 0x261d987fd076e 0x2740528cf10181 0x2b6201bc00b0be2) (w 0x9c3ce82790522 0xdc0048b97071a 0xed400583b30ffa 0x10ea004c507076e)) (q (w 0x854666867308fa 0xde1c1831304e6 0x339204ec4c117e5 0x8e4010809d070a) (w 0x3332052c769041e 0x162a064c5550506 0xf244fa85870162 0x13043c188030192))) (q (q (w 0x15545d983b7076a 0x321c02040b18d9e 0x2174420812d0cba 0x8fc03280990197) (w 0x1b840cb86b9052a 0xe146098c8d03c6 0x2ecc1d980a50162 0x2401b86cf0aaa)) (q (w 0x19600583b5076e 0x7341f186b10f71 0x83c4388b250b3e 0x8fc0038072814b) (w 0x1b845c185b301fe 0x15544d283d7199a 0x3fa003c73b0e4e 0x14ec2d482470106))))) (q (q (q (q (w 0x26440f98b0b0d76 0xf242c3858b093a 0xed4260873b000e 0x1b3c2aa8bb3076e) (w 0x19405c800790e6 0x2401b85550a0e 0x19600583b5076e 0x1e742d383850161)) (q (w 0xdc2838065004e 0x2c1da83b70012 0x236c12d884080cb 0x1e7404c807390ba) (w 0xe1464681e30d72 0x1942f885f30162 0x2c1d980090aaa 0xc0ea82d28013))) (q (q (w 0xedc1da8313106a 0x17c410782390042 0x226404e40038ed2 0x1961db83b50ef2) (w 0x1941f1864f11e5 0x83c11c80210006 0x74447b85f10ed2 0x2c1d980590136)) (q (w 0x9c00340038012 0xedc01b80b10b4e 0x202a003c001076a 0x197411c8297040a) (w 0x78c370883b052a 0x40038289070a 0xdc2aa80090766 0x2c1da83b70006)))) (q (q (q (w 0x23d42ad88f2800f 0x3541a78341040a 0x10043da874501fe 0x19fc015847d13d6) (w 0x333443086e10d02 0xe14646879d00ea 0x1c2f885f30162 0x1b3c2aa80371766)) (q (w 0xed41db80090006 0x2c3445f40038016 0x13c1d98735017e 0x26001800780b2) (w 0x11c4c180fb024d 0x49a041c0291a9e 0x20c11b80e9064e 0xa433986e314b6))) (q (q (w 0x2ecc6a7831300a6 0x39a041c6cf0aaa 0x269466686e11706 0x2040f340b18aaa) (w 0x2ecc31f82390103 0x2c41b286cf0aaa 0x91c5c185048163 0x16cc0a68a4c8173)) (q (w 0x333437086810d7a 0x15543678bb30dba 0x155427589ac819f 0xc6c06a834e81a3) (w 0xe2464780fe81a7 0x18fc11c80d101a6 0x169c01380cf06ca 0x20c3678bb30162))))))))) (q (q (q (q (q (q (q (q (w 0xee2058c5550172 0x3334370847d0c4e 0x9ac2aa80b9019f 0x15dc2c140d184ce) (w 0x1fbc200845300c6 0xee43cf87a50f5a 0x18e14c8d51123e 0x9ac2aa80b901a2)) (q (w 0x188c56240d184ce 0x155405880d103ae 0x1b8401580e68163 0x3462aa8075199a) (w 0x1412040c5f30101 0x3662aa89ad01ce 0x36e02381391305 0xd3c27f80e71abd))) (q (q (w 0x36406980db0a8a 0x2ecc31f8081046e 0xd9404186cf0aaa 0x20605885f301a2) (w 0x8e0168023046d 0x8c282801f0119 0xd9404087c9040e 0x1b3c2aa8bb301a2)) (q (w 0x7e05885f30106 0x2c2f98555019d 0x17cc283855500c6 0x8e133826b0016) (w 0xb603a802b1999 0xa644d6802b123d 0x2c400f8023005a 0x1554001800b0a0e)))) (q (q (q (w 0x73c45c401f8012 0x4544fa81970132 0x1ae43f9834f1522 0xde45d386d91abe) (w 0xecc068863f01ce 0x17c436785551766 0x6c401580010be6 0x1fca011c00b0892)) (q (w 0x144421e841b0d02 0x1ef406384010682 0x1e7c3d187a10f5a 0x8c13582670772) (w 0x6c42f885f30056 0x13c00084e50892 0x2c0018009003e 0x18f456f88fe8007))) (q (q (w 0x1ae433e86fd0132 0x1b6c2ac843a8013 0x8404e401f8dba 0x4340a381e10472) (w 0x200c00583b311fa 0x235a031c9010982 0x23fc322811d0b4a 0x240318b250103)) (q (w 0xc1d9808b0d6a 0x35c2a040838016 0x15d430e899109ce 0x1d5c1db83b50106) (w 0x21cc48087290fde 0x23c435a800900c6 0x2c1d980030116 0xc00588f1014e))))) (q (q (q (q (w 0x9c41648bbe80c7 0x18c28380050f0e 0xc48087290fde 0xa540a3823880c7) (w 0x2415286db11fa 0x2c00088f10d6a 0x12041c08b070a 0x33c420888f104e2)) (q (w 0x23fc46b88fd0862 0x1600585f10be6 0x2fc45a808300c5 0xc002800111e2) (w 0x17f412b40038766 0x1c143228d110936 0xd84427406389b2 0xee01d82ae8107))) (q (q (w 0x325433d8303115d 0x18cc269854b1842 0x244c02d88e0811b 0x1b241b38012814f) (w 0x83438286b50dee 0x27419681d08163 0x23cc0108cb90442 0x21c411c804b0d0a)) (q (w 0x1da410787b70ba6 0x1be431e8645068a 0x1c141d980b111ee 0x29c00540218016) (w 0x65c1f080828097 0x165c40688070a4a 0x1b6c2a586250b22 0x20e26984730dba)))) (q (q (q (w 0x149445b83250815 0x1be432282a304a6 0x1ad437b86c90026 0xce204ec20d0e0a) (w 0x97c00680b183ee 0xea063c8b9116e 0x18cc64a85c503ee 0x16c20189068077)) (q (w 0x19ec1f3835f0076 0xde404e80c70606 0x1a74346800b0106 0x1be432286b90d42) (w 0x1b24009863309a6 0x1ad4563820d0dee 0x20e38280dd009e 0x22e436e83030379))) (q (q (w 0x2c2d38871011a 0x191431e86b9158e 0x1bdc36480130df2 0x1c1406e804f0d6a) (w 0x12c041c083041a 0x13c13f86f90c8a 0xc38280dd0042 0x1b2405d40218766)) (q (w 0x21f454e868d0d3a 0x2c35a80350dee 0x12e2f5820d0e0a 0x12c1a2806311a9) (w 0x2b1a025c00b0be2 0xa5a031c7050d6a 0xd14107823903aa 0xa24031836f12ca)))))) (q (q (q (q (q (w 0x374382804b0042 0xe00583b30006 0x27dc12a8d170e6d 0x2c000838d0626) (w 0x22c1ee8b970043 0x16c4034408b8006 0x2e43b4820f008e 0x1e419a40478aaa)) (q (w 0x210406580ed010a 0x544643406990ba 0x124441b833b0cba 0x148429884290026) (w 0x157434f86c90a36 0x45402380690132 0x15545d980b900ae 0x65c35a83dd15f2))) (q (q (w 0xe0c367837907aa 0xc00583cf0116 0x104408a8d0280d3 0x8741c983510c7a) (w 0x204045c6b5041e 0x1a6001800b00d2 0x2065cb808b0c81 0x1b8a046c00b0e6a)) (q (w 0x2ecc4fb80530052 0x1aba014c6cf0aaa 0x9c00984030076 0x192c346869d0d92) (w 0x5b437c86f710ba 0x22e43838a970356 0x22ba01dc6b50016 0xa401d84ab0aba)))) (q (q (q (w 0x2ecc05c8057022a 0x4045804d0aaa 0x1a404686cf0016 0xa402640698006) (w 0x22d204ecd4f1a8a 0x122429640bb817e 0x1ca063c56d0312 0x2a2c617863d043a)) (q (w 0x2be437f86c30016 0x23c06340cb8016 0x43c0c1817b018f 0x21744208731013e) (w 0x156c030824a819f 0x9406381a881a7 0x1cc41e18491106e 0x1ad402380cf0aba))) (q (q (w 0x841c18af9032e 0xf3c1bc83dd0196 0x454001800b07aa 0x15545d980b900ae) (w 0x1a41ee80cb0042 0x2412010c0030016 0x1aa063c1670dfe 0x104408a831103a6)) (q (w 0xe4c1a8834b0472 0x43c324406b841e 0x1da4107806b06a2 0x4b42ae88d680d7) (w 0x31c1c1806b11fe 0x1ad41ea83cf06f2 0x32e010800b0006 0x1b8c02b813b0479))))) (q (q (q (q (w 0x32c42c8b0715d6 0x1ac47f80d311fa 0xde41ea80690d6a 0x31c1be83831202) (w 0x84001800b079e 0x351400789128043 0x2b4019400f8016 0x18f410e400f801e)) (q (w 0x37c1c688b91516 0x9041df88be8067 0xce0058033004e 0x191406980770029) (w 0x4005800f0066 0xefc45c400f8d6a 0x4e42d88d328067 0x11e3b4820f008e))) (q (q (w 0x1c1c0b689330ba9 0x19142ae88af0d6a 0x3c35a80470066 0x15c08a800b0006) (w 0x155404e8bb30172 0x1a4001800f0d9e 0x8405d80210016 0x11e1bd80548043)) (q (w 0x182c33786f10025 0x26644d988f3008e 0xf3c1bc88f70dfe 0x402780030016) (w 0x2842d689da808f 0xf0c0d44055990e 0x45402a856d0082 0x19740878057011e)))) (q (q (q (w 0x7442aa83830172 0xde442b883b008e 0xf3c1ee8af9032e 0x13c47888f707aa) (w 0x4001800b0042 0x11c37f845c8043 0xe0406383dd071a 0xc00583cf070a)) (q (w 0x232020c0210512 0x3e000804f001e 0x1b62023c3130ce5 0xea02ac6dd0532) (w 0x155401dc04f0132 0x1ae41a5820f0e62 0x155402380550d02 0x841448003001e))) (q (q (w 0x2ec00580010082 0x860008041009e 0x2382020c6b50231 0x1c141ea8197182e) (w 0xc1e7837900f6 0x322402040558042 0x305c46d40418e0a 0x28c03f40698e0a)) (q (w 0x5c0a4801280d7 0x7fc13d8019054e 0x97c01e8339135e 0x1a84365806b0a4a) (w 0x2bfc0698c2f060a 0x10403487050c8a 0x1c141d180551242 0xde41ea8197078a))))))) (q (q (q (q (q (q (w 0xc0058021079e 0x1c141d28b1c802f 0x8741a24019832e 0xf6005863d0c8a) (w 0x74c42b810f067d 0xd2c11c813b0622 0x1063b4820f06a2 0xcc434e876111a9)) (q (w 0xd143598aff185e 0x1c1464483050082 0x640e88921032e 0x41e783d506f2) (w 0x840058017007a 0x308445740178006 0x66382802f02fa 0x18c04082890105))) (q (q (w 0x1c140058001009e 0x191404388ae805f 0x2c1d1802f0066 0x400b804f0006) (w 0x50201ec0210e0a 0xf41dd8b73077a 0xbc019864515fe 0x1c1400b804f0746)) (q (w 0xc00580010042 0x33c402188e0802f 0x31404980948043 0x2a7442e80731082) (w 0xbe00585f30be2 0x8b428382551319 0xf3c2f989f7018a 0xf600580170006)))) (q (q (q (w 0x88c429812d0155 0x43c16c404199e2 0x17cc462885b107e 0x10c06980408087) (w 0x287421d40418016 0x1a0434380439abe 0x81410f834b0562 0x4202ac55b00c2)) (q (w 0x17cc462883f0cba 0xe1402a40118016 0x8140e88b0f0aaa 0x104008855b1332) (w 0x65c1bc802f007a 0xf741ea83cf15f2 0x5c00285f30006 0x1c0c48940118016))) (q (q (w 0x27a44c6837908ee 0x2a7443e89f7045a 0x2102017c5f1121e 0x132458f804f0e82) (w 0x5b442e83bf017e 0xc45c8707005e 0x2c00b80050be2 0x194c0e8402f8022)) (q (w 0x22dc211868f08ee 0x178c4f4898d118a 0x8b42ad8ac9198a 0x17ac00189f7040a) (w 0x2c00b85f30be2 0xbc32286b30022 0x22bc315805e807b 0x1063228cf1086a))))) (q (q (q (q (w 0x22dc013816d10b5 0x17cc2f585070082 0x11e41a540418016 0x156c2e682050f66) (w 0xefc30680b680ab 0x231445b88690e0e 0x6c42aa83f900aa 0xf4020804f00b2)) (q (w 0x14008802f0d66 0x2c00b85f30006 0x65c1ea80328023 0xc1a28a9d182e) (w 0x12c00587050be2 0xe008801701ba 0xd4017c0d311e5 0x4406e804b0006))) (q (q (w 0x2c00b85eb0be6 0xf344fa88d08007 0x1c743eb88030192 0x462aa8b570f02) (w 0x5e01386170719 0x6ec02281650669 0xec401c81af0322 0x4545cb877d108e)) (q (w 0xed41e583c70c26 0x351410788350766 0xc17282df05d6 0x2c1e282271a9e) (w 0x1bfc35581708067 0x176a019c0331226 0x1ad44cc80770c9a 0x26f408b8c1a8073)))) (q (q (q (w 0x2454091403d8e3e 0x2954572803d04f2 0xcc01c838d033a 0x25c2019c00b0006) (w 0x3448380c10556 0x243a01ec00b0002 0x183c30889090452 0x244c2f7890c808b)) (q (w 0xc022803d0dfe 0xcc00b803d8016 0x336200bc0010016 0x454077885702ee) (w 0x89c41a88cd124e 0x193c1bc83c50002 0xbac41d8999184a 0xce00080030016))) (q (q (w 0x1ac440883a70905 0x21c42cf80270c86 0xcc4798b250bde 0x23d447b81d1041e) (w 0xb7c17280c7002e 0x5e000800b0006 0x31c00b8007001d 0xdc52640078016)) (q (w 0x353c0298029056a 0x155459f86cf1766 0x29403988f4802f 0x442d38867088a) (w 0x2ecc00082eb05be 0xc2aa8b3f0d9e 0xc6402140298016 0x142019c6810d0e)))))) (q (q (q (q (q (w 0xcc1a58a4d169a 0x1b3c5d9820f0f36 0x29201bc555167e 0x1e6c01b804390ce) (w 0x2ecc014804f017a 0x400580030aaa 0x2400f40298d9e 0x1ad41d983b5078e)) (q (w 0xca004c8b505ca 0xd2c25183190c3a 0x2404004821d0726 0x22d4172879b041e) (w 0x23c405f879b0086 0x1c014890111fe 0x1e00580030002 0x23d44cc82e70071))) (q (q (w 0x4200fc0591226 0x155459f82eb05be 0x21f400f80bd0023 0x17c42f9890f046a) (w 0x3582014c00b0006 0x6c4011802b01ce 0xa4011c04f0892 0x7c2aa8b3f0022)) (q (w 0x8d443e8005121e 0x1c2f885f30462 0x2a2003c0030016 0x293c04c80130d1a) (w 0x17dc2d180d30446 0x1acc00182dd0016 0x2a2a014c0070c8a 0xf1c12a402b8c8a)))) (q (q (q (w 0x54019c80512e2 0xc014802b121a 0x560058001000e 0x34c23d803304dd) (w 0xc00a809b03a2 0x2c00080070b92 0x1cd4588800e802b 0x31c0038645002a)) (q (w 0x35402b400f8016 0xf3403a802d01fe 0x1f5c22288d10796 0x1e042d388670e7e) (w 0xb7c0088b570efa 0x1b3c5d9800105d6 0xea00ac555167e 0x34c21a861f173a))) (q (q (w 0x155400386450b92 0x3c00b8015009e 0xa6000800b0006 0x231c33684cf0025) (w 0x108c29386a306c6 0x22bc2fe84d70b4a 0x17a016c645109e 0x5b442988690bfa)) (q (w 0x13c0148027005a 0xc0058017002a 0x560078001000e 0xe0c019800909c1) (w 0xb7c00780bf0ee6 0x1c2e4804d0006 0x54005800111e2 0x4c36480988013))))) (q (q (q (q (w 0x88c06984350c56 0xdac3be40178c8a 0x16d45a3823309fa 0x1ac442c861f0b6e) (w 0x13742ce81a50cea 0xb7446b85fd0b4a 0xb9416f89010c8a 0x13400182eb107a)) (q (w 0x2400b88fd0b92 0x1c007800111e2 0x2832014c0150016 0x1ac442c861f15b6) (w 0x8142ce81a50cea 0x17f426b85a509ba 0xa45ab877d11ae 0x20f4004801711fa))) (q (q (w 0x13417582df05ca 0x3c00a890111e2 0xc16e800b0002 0x600386450b92) (w 0x26010802b1219 0x242e4802f0135 0x42f9800700b2 0xad45a640098016)) (q (w 0x104011400f93ee 0x2cfc00880d1001e 0x2436785551766 0x411885f3000e) (w 0x4002800b0006 0x309401e85ca8003 0x29c000817d016a 0x2382002c00b0002)))) (q (q (q (w 0x14322849b12da 0x16000800305ba 0x8d401a801f120d 0x142f585f10be6) (w 0x16001800b0002 0x29421383fb17c5 0x137c46a849b068a 0x113c110835908f6)) (q (w 0xb7c00288f703a2 0x37400182dd05d6 0x1600580010e0a 0xecc1ce894b07d5) (w 0xc16e83a3001a 0x22fc54b87050af2 0x374002804f0032 0x502003c00b0002))) (q (q (w 0x9ec382864515fe 0x244c2f880068013 0x6445f8a970012 0xb740058005009e) (w 0x1600080dd0006 0x1400182dd0199 0x18b418640078002 0x406e83a4801f)) (q (w 0x1f419a4011800e 0x8ac199810b0166 0x215c62d88d50386 0x37400282dd0022) (w 0xbac003844f09be 0x1e00580010006 0xe8c14483b30105 0x1c1445788db152e)))))))) (q (q (q (q (w 0x374003804f000a 0x22e2002c00b0002 0x1402d8c170372 0x1c027800b0e0a) (w 0x2a5a002c00101ba 0x126c45780118012 0x1c027800305ba 0x2a5a00ac00101ba)) (q (w 0x21f454e88b9001e 0x13c00a80050be2 0x406e8705000e 0x6005800305ba) (w 0x264421d8049093d 0x18f41d9821c8007 0x234a002ca8b172e 0x4096801b0a4e))) (q (q (w 0xe0c1c340078016 0x192007c3b7076a 0x83c3b4823900de 0xc2ab8662802b) (w 0x169c00a83c708ae 0xed41db800f004e 0x83c00088eb0766 0xe005819d06e6)) (q (w 0xde418885cd0161 0x14ac1a580270e62 0x97c00189890116 0x14477800710aa) (w 0x1ad428383c50002 0x23a4472800b041e 0x180c06140038002 0x23ac00585ef11ce)))) (q (q (q (w 0x5bc00940058002 0x1bc418e837708aa 0x172c1b685db0e62 0xdbc46980050c16) (w 0x447486c30dfe 0x11c018832c800b 0x1da2003c8450ee6 0x25c41c82eb00da)) (q (w 0x69c4a1819102ca 0x74519893110aa 0x48c4ea400f841e 0x24c26e8bfe802b) (w 0xf540d3883905ba 0x1cc442a88d315f2 0x28cc00789310766 0x23ac1b980150e3e))) (q (q (w 0x2c242820f174e 0x214207400f8002 0x1e459c4015815e 0x25c0f687310312) (w 0x43c012808f002a 0x20e442a865d0216 0x3c0cb819f033a 0x23ac00288ef000e)) (q (w 0x2394474820f174e 0x400188e30016 0x200c35c810c8007 0x13841d984c10132) (w 0x1dcc1c1804703b6 0x44758b0511de 0x2c00b0006 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,85),(1,126458870431809),(2,123152282165301),(4,1040455223410557101),(5,40),(6,9445701296840692375593),(8,1040455223410696368),(9,14631420108),(10,65892951143571298534334516),(11,1040457422432796713),(19,8412152194057900466201),(31,9445705861463282606121),(45,1013428127148073001),(46,348488692945709345188765511252210739421236),(48,15504023687),(51,140744937750550),(56,292756517445353489),(68,257521753235495515051299889173),(71,120406456541236),(72,119989724911367082595393559),(75,57429880078929489923440724),(86,1892545),(105,127008962502697),(114,37782843027593490308734998),(133,87970796412980),(135,10268876852),(165,139103321096256),(171,5192905983371763276234308016349206),(175,9445602264932790042685),(182,12953264180),(201,69521536631049977191538713),(224,106115489234960),(241,436884902009708561),(246,84122438516868),(261,15101141145),(262,15101190334),(271,95668719894569),(300,77379738426030717061611542),(303,105565532651561),(310,77379701987470457665036326),(311,16980434996),(354,127008694149313),(384,16980344884),(386,17181876462),(412,9002857885867223318580),(422,68010084109550075327742128),(441,562985690569449504),(462,106115557072948),(464,1139534415615606868),(465,9445701296840692449321),(477,12953575596),(480,495453140527947798),(500,1040457422366900417),(506,7896107267042489040912),(510,127558851682329),(518,127008090284233),(565,53332421566486),(567,563003284902903825),(605,436900846203306001),(676,8781695140107338227888),(685,15504023718),(710,5111704542923278298332844489015432),(748,12685000756),(759,477438192128532521),(773,16979959860),(774,1695937),(814,11879456820),(816,120409275179158),(883,292768064666509353),(888,17181565100),(892,17181819070),(916,1819512527936544812),(920,1564844),(933,436871705521192977),(958,1783483730447679532),(994,1824016129241759820),(1026,55529364168745),(1050,56628405936150),(1177,17181819091),(1202,17181761708),(1245,725163659089313856),(1319,135255903920318),(1355,14429986988),(1404,436884902143926289),(1407,15503991003),(1454,972861642084851847),(1465,15503728817),(1515,1108009217821393049),(1554,16980418780),(1559,17181917415),(1645,15504023750),(1661,17181425775),(1698,56629010014249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2080911 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x446985270819 0x238c00b802710aa 0x2c47280050006 0x15c425d40078002) (w 0x1df4048846b0f8a 0x11bc1be83b70e52 0xdcc17581e315f2 0x176404f858c801f)) (q (w 0xf0c3988b5d00f2 0x42c00a809703da 0x69c087808f0cba 0x3e0cf800e802b) (w 0x21541fe85fd11a5 0x3c41c826f002a 0x14003826f11de 0x4472800b11d6))) (q (q (w 0xe8461240038006 0x17bc1d988e7041a 0x4475800b1a8a 0xc0437883a0800b) (w 0x23bc38280050c16 0x30bc47440058002 0x447786c3000a 0x234a002c0030e0a)) (q (w 0x2c001800100b6 0x47c03383c0800f 0x238c469820b10aa 0x1c14000820f000e) (w 0x1b9a003c00b0006 0xa6c19c400f8706 0x2f5c004825f053a 0x191418289330d66)))) (q (q (q (w 0x263828c2f0d42 0xfd200ac20b11a5 0x47c1fe80710bfa 0x24471801510aa) (w 0x1be44b283b3001e 0x1400388e90c8a 0x15e400583c50002 0x2a001c0030e0a)) (q (w 0x1522002c705007e 0xb1c5278013099e 0x1acc2f580d3043e 0x1084030855b0c8a) (w 0x234c2f988e719b6 0x2c00185f111d2 0x340b640038002 0x22c400585f10e0e))) (q (q (w 0x702003c0010006 0x169c0ab80890e96 0x21540068027073a 0x141c35a8a97000e) (w 0xc45885f10e0e 0x1e005820f0002 0x9b430686610025 0x20d41d988e7022a)) (q (w 0x23ac0b68d450bde 0x400188b10e0e 0x26005820f0be2 0x47c1e083bf19f5) (w 0x238c469800910aa 0x1c1c47485f1000e 0x239400580031162 0x2b445840078002))))) (q (q (q (w 0x1e00380010006 0x26000800911a5 0xe741d983030699 0x341d18a970326) (w 0xc4588707000a 0x2c00088e90be2 0x238c08f8258800b 0x83c0048855000a)) (q (w 0x22c447485f10e0e 0x400180070016 0xefc0af8804800b 0x2645889bb02da) (w 0x39437c805d0775 0x23ac0048855023e 0x52c47785790e0e 0x239c4718aff0c8a))) (q (w 0xb145b9801107d2 0xc4588007000a 0xb0002 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h14 h15 h27 h28 h33 h36 h44 h58 h60 h64 h78 h79 h81 h91 h106 h111 h120 h127 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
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
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z933 u81 81),(R (R Z1735 u33 33) u36 36),Z2683⟩,⟨⟨Z176,Z4019,Z176,Z176⟩,(R u85 Z1066 85),(R u37 Z1913 37),(R u57 Z2925 57)⟩,⟨⟨(R Z481 u14 14),Z4135,(R Z481 u14 14),(R Z481 u14 14)⟩,Z1222,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u127 Z3293 127)⟩,⟨(R u78 Z721 78),Z1511,Z2450,Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3867,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z984 u81 81) u91 91),Z1797,Z2770⟩,⟨⟨(R u78 Z288 78),Z4041,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1106 85),(R u37 Z1969 37),(R u121 Z2941 121)⟩,⟨(R u27 Z528 27),(R u121 Z1280 121),(R Z2222 u111 111),Z3326⟩,⟨(R (R Z798 u14 14) u15 15),Z1539,(R Z2511 u33 33),Z3609⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3911,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1016,Z1855,(R (R Z2828 u56 56) u63 63)⟩,⟨⟨(R Z375 u136 136),(R Z4080 u36 36),(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1143 21),(R (R Z2034 u36 36) u56 56),(R Z3129 u63 63)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1340,(R Z2299 u173 173),Z3417⟩,⟨(R u78 Z817 78),(R u127 (R u79 Z1595 79) 127),Z2590,Z3651⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3935,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1039,(R u101 Z1889 101),(R u120 Z2892 120)⟩,⟨⟨(R u1 Z421 1),(R Z4112 u36 36),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1188,Z2059,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z1445 u91 91) u124 124),(R u78 Z2359 78),Z3473⟩,⟨Z903,Z1650,Z2641,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3814,(R u1 Z10 1),(R u1 Z10 1)⟩,Z942,Z1757,(R u120 Z2692 120)⟩,⟨⟨Z180,Z4024,Z180,Z180⟩,Z1076,(R u101 Z1933 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z488,Z4142,Z488,Z488⟩,(R u120 Z1226 120),Z2183,(R u127 Z3300 127)⟩,⟨(R u79 Z764 79),(R Z1521 u14 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3547⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3872,(R u1 Z43 1),(R u1 Z43 1)⟩,Z990,Z1808,(R u120 Z2790 120)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4045,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u85 Z1110 85),(R u37 Z1973 37),(R u121 Z2945 121)⟩,⟨Z542,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2267,Z3352⟩,⟨(R u79 (R u78 Z805 78) 79),(R u78 Z1543 78),Z2547,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3920,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1022,Z1866,(R u120 Z2839 120)⟩,⟨⟨Z395,Z4088,Z395,Z395⟩,(R u85 Z1157 85),Z2046,(R u127 (R u121 Z3143 121) 127)⟩,⟨Z600,(R u27 Z1358 27),(R Z2325 u111 111),Z3427⟩,⟨Z822,Z1609,Z2594,Z3666⟩⟩,⟨⟨⟨Z149,Z3987,Z149,Z149⟩,(R u21 Z1045 21),(R u101 Z1895 101),(R u120 Z2900 120)⟩,⟨⟨(R u65 Z441 65),(R Z4117 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1196,(R u57 Z2074 57),Z3207⟩,⟨(R u79 (R u78 Z648 78) 79),(R u21 Z1456 21),(R u78 Z2371 78),Z3493⟩,⟨Z920,Z1655,Z2646,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,Z946,Z1765,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z184,Z4028,Z184,Z184⟩,(R u21 Z1081 21),(R u101 Z1938 101),(R u121 Z2933 121)⟩,⟨⟨Z499,Z4149,Z499,Z499⟩,Z1235,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z3310 120)⟩,⟨(R (R u79 Z773 79) u111 111),Z1527,(R Z2482 u111 111),Z3598⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3901,(R u65 Z62 65),(R u65 Z62 65)⟩,Z996,Z1814,(R u120 Z2794 120)⟩,⟨⟨(R u79 Z334 79),(R Z4068 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1129,(R u101 Z1996 101),(R (R Z2998 u106 106) u124 124)⟩,⟨(R u79 Z551 79),Z1322,(R (R Z2275 u106 106) u124 124),Z3373⟩,⟨(R u79 Z809 79),Z1548,Z2557,Z3637⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3927,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1028,Z1870,(R u127 Z2849 127)⟩,⟨⟨Z404,Z4100,Z404,Z404⟩,(R u85 Z1167 85),Z2050,Z3166⟩,⟨Z611,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2335,Z3443⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3690⟩⟩,⟨⟨⟨Z158,Z3997,Z158,Z158⟩,(R u21 Z1050 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2906 120)⟩,⟨⟨Z462,Z4124,Z462,Z462⟩,Z1213,(R u121 Z2102 121),(R u127 Z3239 127)⟩,⟨(R u78 Z702 78),(R u85 Z1475 85),Z2387,Z3500⟩,⟨Z924,(R u101 (R u65 Z1692 65) 101),(R u60 Z2656 60),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,Z968,(R (R Z1787 u33 33) u36 36),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z4037,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R u21 Z1085 21),Z1958,(R u121 Z2937 121)⟩,⟨Z516,(R u57 (R u27 Z1248 27) 57),(R Z2218 u111 111),Z3321⟩,⟨Z794,Z1533,(R Z2486 u111 111),Z3603⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3907 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1011 u28 28) u148 148),Z1851,Z2798⟩,⟨⟨(R u79 Z346 79),Z4072,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1133 21),Z2011,Z3105⟩,⟨Z567,Z1336,(R u37 Z2285 37),Z3385⟩,⟨(R u79 Z813 79),(R (R Z1577 u15 15) u63 63),(R (R Z2565 u58 58) u178 178),Z3644⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3931,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1033,(R u37 Z1879 37),(R u120 Z2887 120)⟩,⟨⟨(R u1 Z414 1),(R Z4106 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1171 85),(R u120 Z2054 120),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z615,Z1437,Z2346,Z3449⟩,⟨Z897,Z1637,(R (R Z2619 u59 59) u179 179),Z3696⟩⟩,⟨⟨⟨Z172,Z4005,Z172,Z172⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),(R u120 Z2910 120)⟩,⟨⟨Z474,Z4128,Z474,Z474⟩,(R u120 Z1217 120),Z2124,(R u127 (R Z3261 u111 111) 127)⟩,⟨(R u78 Z717 78),Z1500,Z2435,Z3517⟩,⟨Z928,Z1712,Z2676,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z934 u81 81),Z1750,(R u120 Z2685 120)⟩,⟨⟨Z177,Z4021,Z177,Z177⟩,(R u85 Z1068 85),(R u37 Z1914 37),(R u57 Z2926 57)⟩,⟨⟨(R Z482 u14 14),Z4136,(R Z482 u14 14),(R Z482 u14 14)⟩,(R u120 Z1223 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u127 Z3294 127)⟩,⟨(R u78 Z723 78),Z1513,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3525⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z985 u81 81),Z1799,Z2771⟩,⟨⟨(R u78 Z290 78),Z4042,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1107 85),(R u37 Z1970 37),(R u121 Z2942 121)⟩,⟨(R u27 Z532 27),Z1288,Z2254,Z3327⟩,⟨(R (R Z799 u14 14) u15 15),(R u78 Z1540 78),(R u121 Z2516 121),Z3610⟩⟩,⟨⟨⟨Z87,Z3912,Z87,Z87⟩,Z1017,Z1857,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R Z376 u136 136),(R Z4082 u106 106),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1144 21),Z2042,(R u127 (R u121 Z3132 121) 127)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u27 Z1352 27),(R u101 Z2307 101),Z3418⟩,⟨(R u78 Z818 78),(R u127 (R u79 Z1599 79) 127),Z2591,Z3661⟩⟩,⟨⟨⟨Z139,Z3938,Z139,Z139⟩,Z1040,(R u101 Z1890 101),(R u120 Z2893 120)⟩,⟨⟨(R Z429 u137 137),(R Z4114 u106 106),(R Z429 u137 137),(R Z429 u137 137)⟩,Z1190,Z2064,Z3196⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1447,(R u78 Z2365 78),Z3488⟩,⟨Z904,Z1651,Z2642,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3816,(R u1 Z15 1),(R u1 Z15 1)⟩,Z943,(R Z1760 u106 106),(R Z2697 u124 124)⟩,⟨⟨Z181,Z4025,Z181,Z181⟩,(R u21 Z1077 21),(R u101 Z1934 101),(R u121 Z2930 121)⟩,⟨⟨(R u78 Z491 78),Z4143,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u120 Z1227 120),Z2188,(R u120 Z3304 120)⟩,⟨(R u79 Z767 79),(R Z1524 u14 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3548⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3895,(R u1 Z44 1),(R u1 Z44 1)⟩,Z992,Z1809,(R u120 Z2791 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4048,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1111 85),(R Z1983 u167 167),(R u121 Z2977 121)⟩,⟨(R u79 Z543 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2270 u106 106) u124 124),Z3353⟩,⟨(R u79 (R u78 Z806 78) 79),Z1544,Z2548,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3922,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1023,Z1867,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z400,Z4090,Z400,Z400⟩,(R u85 Z1158 85),(R u120 Z2047 120),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z601,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2329,Z3428⟩,⟨(R u21 (R u1 Z836 1) 21),Z1614,Z2604,Z3668⟩⟩,⟨⟨⟨Z152,Z3990,Z152,Z152⟩,(R u21 Z1046 21),(R u101 Z1896 101),(R u120 Z2902 120)⟩,⟨⟨(R u65 Z443 65),(R Z4118 u106 106),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1199,(R u57 Z2076 57),Z3208⟩,⟨(R u78 Z651 78),(R u21 Z1461 21),(R u78 Z2375 78),Z3495⟩,⟨Z921,Z1656,Z2647,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z954 27),Z1782,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z185,Z4029,Z185,Z185⟩,(R u21 Z1082 21),(R u101 Z1939 101),(R u121 Z2934 121)⟩,⟨⟨(R u78 Z502 78),Z4152,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u57 (R u27 Z1239 27) 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3317⟩,⟨(R (R u79 Z774 79) u111 111),(R u78 Z1529 78),(R Z2483 u111 111),Z3599⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3903,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1001,Z1817,(R u120 Z2795 120)⟩,⟨⟨(R u79 Z335 79),Z4069,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1130 21),(R u101 Z1997 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨(R u79 Z556 79),Z1325,Z2276,Z3375⟩,⟨(R u79 Z810 79),Z1553,Z2560,Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3928 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1029,(R u37 Z1873 37),(R u127 Z2850 127)⟩,⟨⟨Z405,(R (R Z4103 u36 36) u106 106),Z405,Z405⟩,(R u85 Z1168 85),(R u120 Z2051 120),Z3167⟩,⟨Z612,Z1431,Z2340,Z3445⟩,⟨Z883,(R (R Z1630 u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3691⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3999,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1052 21),Z1905,(R u120 Z2907 120)⟩,⟨⟨Z463,Z4125,Z463,Z463⟩,Z1214,(R u121 Z2106 121),(R u127 (R Z3258 u111 111) 127)⟩,⟨(R u78 Z703 78),(R u85 Z1481 85),(R (R Z2406 u15 15) u63 63),Z3501⟩,⟨Z925,(R u101 (R u65 Z1698 65) 101),(R u60 Z2662 60),Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3825,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z969,(R (R Z1788 u33 33) u36 36),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z4038 u36 36),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1103 85),(R u37 Z1959 37),(R u121 Z2938 121)⟩,⟨(R u27 Z520 27),(R u57 (R u27 Z1251 27) 57),(R Z2219 u111 111),Z3322⟩,⟨Z795,(R u78 Z1536 78),Z2487,Z3604⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3908,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1013 u28 28) u148 148),Z1852,Z2804⟩,⟨⟨(R Z349 u69 69),Z4073,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1140 21),Z2020,(R u57 Z3111 57)⟩,⟨Z570,Z1337,(R u37 Z2287 37),Z3412⟩,⟨(R u78 Z814 78),(R u127 Z1583 127),(R (R Z2567 u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3932,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1036,(R u37 Z1880 37),(R u120 Z2888 120)⟩,⟨⟨(R u1 Z415 1),(R Z4107 u36 36),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1180,Z2055,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z616,(R (R Z1442 u91 91) u124 124),(R Z2353 u14 14),Z3469⟩,⟨Z898,Z1638,(R (R Z2620 u59 59) u179 179),Z3697⟩⟩,⟨⟨⟨Z173,Z4006,Z173,Z173⟩,(R u85 Z1060 85),(R u37 Z1910 37),(R u120 Z2911 120)⟩,⟨⟨Z475,Z4131,Z475,Z475⟩,(R u120 Z1218 120),Z2126,(R u127 (R Z3262 u111 111) 127)⟩,⟨(R u78 Z718 78),Z1501,Z2437,Z3519⟩,⟨Z929,Z1729,Z2677,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3811,(R u1 Z6 1),(R u1 Z6 1)⟩,Z936,Z1751,(R u120 Z2686 120)⟩,⟨⟨Z178,(R Z4022 u36 36),Z178,Z178⟩,(R u85 Z1073 85),(R u37 Z1915 37),(R u57 Z2927 57)⟩,⟨⟨(R Z484 u14 14),Z4139,(R Z484 u14 14),(R Z484 u14 14)⟩,(R u120 Z1224 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u127 (R u120 Z3298 120) 127)⟩,⟨(R u79 Z756 79),Z1515,(R (R Z2457 u44 44) u176 176),Z3545⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3870,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z988 u81 81) u91 91),Z1800,(R Z2776 u56 56)⟩,⟨⟨(R u78 Z291 78),Z4043,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1108 85),(R u37 Z1971 37),(R u121 Z2943 121)⟩,⟨(R Z534 u15 15),Z1296,Z2256,Z3328⟩,⟨(R (R Z800 u14 14) u15 15),Z1541,(R Z2537 u81 81),Z3611⟩⟩,⟨⟨⟨Z88,Z3913,Z88,Z88⟩,Z1020,Z1859,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R Z377 u136 136),Z4084,(R Z377 u136 136),(R Z377 u136 136)⟩,(R Z1154 u151 151),(R u120 Z2043 120),(R u121 Z3137 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u27 Z1353 27),(R u101 Z2310 101),Z3420⟩,⟨(R u78 Z819 78),Z1606,Z2592,Z3663⟩⟩,⟨⟨⟨Z141,Z3981,Z141,Z141⟩,Z1041,(R u101 Z1892 101),(R u120 Z2894 120)⟩,⟨⟨(R u65 Z434 65),(R Z4115 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1193,(R u57 Z2067 57),Z3205⟩,⟨(R u79 (R u78 Z645 78) 79),(R u21 Z1449 21),Z2369,Z3489⟩,⟨Z906,Z1653,Z2644,Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3817,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u27 Z944 27),(R Z1762 u106 106),Z2700⟩,⟨⟨Z182,Z4026,Z182,Z182⟩,(R u21 Z1078 21),(R u101 Z1936 101),(R u121 Z2931 121)⟩,⟨⟨(R u78 Z496 78),Z4146,(R u78 Z496 78),(R u78 Z496 78)⟩,(R u120 Z1228 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z3305 120)⟩,⟨(R u79 Z771 79),(R Z1525 u14 14),Z2472,Z3550⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3898,(R u1 Z45 1),(R u1 Z45 1)⟩,Z993,Z1811,(R u120 Z2792 120)⟩,⟨⟨(R u79 Z331 79),Z4066,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1112 85),(R u101 Z1985 101),(R u121 Z2979 121)⟩,⟨(R u79 Z545 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2272 u106 106) u124 124),Z3359⟩,⟨(R u79 (R u78 Z807 78) 79),(R u78 Z1545 78),Z2551,Z3633⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3923,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1026,Z1868,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z401,Z4093,Z401,Z401⟩,(R u85 Z1159 85),Z2048,(R u121 Z3150 121)⟩,⟨Z607,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2330,Z3430⟩,⟨(R u21 (R u1 Z842 1) 21),Z1620,Z2606,Z3670⟩⟩,⟨⟨⟨Z153,(R Z3993 u36 36),Z153,Z153⟩,(R u21 Z1048 21),(R u101 Z1898 101),(R u120 Z2903 120)⟩,⟨⟨Z455,(R Z4119 u106 106),Z455,Z455⟩,(R Z1205 u56 56),(R u57 Z2080 57),Z3209⟩,⟨(R u78 Z654 78),(R u21 Z1462 21),(R Z2376 u106 106),Z3496⟩,⟨Z922,Z1657,(R u60 Z2649 60),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3822,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z956 27),Z1784,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z186,Z4032,Z186,Z186⟩,(R u21 Z1083 21),(R u101 Z1941 101),(R u121 Z2935 121)⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,(R u57 Z1242 57),Z2198,Z3318⟩,⟨(R (R u79 Z775 79) u111 111),Z1530,(R Z2484 u111 111),Z3601⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3905,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1002,Z1845,Z2796⟩,⟨⟨(R u79 Z343 79),Z4070,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1131 21),(R u101 Z2000 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨Z565,Z1331,(R u37 Z2278 37),Z3380⟩,⟨(R u79 Z811 79),(R u27 Z1554 27),(R (R Z2562 u58 58) u178 178),Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3929 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1030,(R u37 Z1875 37),(R u127 Z2852 127)⟩,⟨⟨(R u1 Z408 1),(R Z4104 u36 36),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1169 85),Z2052,Z3168⟩,⟨Z613,Z1432,Z2341,Z3446⟩,⟨Z894,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2617 u179 179),Z3692⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4001,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1053 21),(R u37 Z1906 37),(R u120 Z2908 120)⟩,⟨⟨Z469,Z4126,Z469,Z469⟩,(R u120 Z1215 120),(R u121 Z2109 121),(R u127 Z3259 127)⟩,⟨(R u78 Z705 78),(R u85 Z1487 85),(R (R Z2407 u15 15) u63 63),Z3505⟩,⟨Z926,(R u101 (R u65 Z1703 65) 101),(R (R Z2670 u36 36) u56 56),Z3765⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,Z972,(R (R Z1789 u33 33) u36 36),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u78 Z284 78),(R Z4039 u106 106),(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1104 85),(R u37 Z1960 37),(R u121 Z2939 121)⟩,⟨Z521,(R u121 Z1268 121),Z2220,Z3323⟩,⟨Z796,Z1537,Z2488,Z3606⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3909,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1014 u28 28) u148 148),Z1853,Z2806⟩,⟨⟨Z353,Z4074,Z353,Z353⟩,(R u21 Z1141 21),Z2026,(R u57 Z3112 57)⟩,⟨Z576,Z1338,(R u37 Z2290 37),Z3413⟩,⟨(R u78 Z815 78),(R u127 Z1588 127),Z2588,Z3647⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3933,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1037,(R u37 Z1885 37),(R u120 Z2889 120)⟩,⟨⟨(R u1 Z417 1),(R Z4108 u36 36),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,(R u120 Z2056 120),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z617,(R (R Z1443 u91 91) u124 124),(R Z2354 u14 14),Z3470⟩,⟨Z899,Z1646,Z2627,Z3742⟩⟩,⟨⟨⟨Z174,Z4013,Z174,Z174⟩,(R u85 Z1062 85),(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨⟨Z479,Z4133,Z479,Z479⟩,Z1219,Z2135,(R u127 (R Z3263 u111 111) 127)⟩,⟨(R u78 Z719 78),Z1504,Z2439,Z3521⟩,⟨(R Z930 u81 81),Z1732,(R u120 Z2679 120),Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u27 Z941 27),Z1754,Z2689⟩,⟨⟨Z179,(R Z4023 u106 106),Z179,Z179⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1932 101),(R u57 Z2928 57)⟩,⟨⟨(R u78 Z486 78),Z4141,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1225,Z2170,(R u127 (R u120 Z3299 120) 127)⟩,⟨(R u79 Z762 79),Z1518,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3871,(R u1 Z42 1),(R u1 Z42 1)⟩,Z989,Z1801,(R Z2777 u56 56)⟩,⟨⟨(R Z296 u69 69),Z4044,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1109 85),(R u37 Z1972 37),(R u121 Z2944 121)⟩,⟨(R u79 Z539 79),Z1305,Z2258,Z3351⟩,⟨(R u79 (R u78 Z804 78) 79),(R u78 Z1542 78),Z2541,Z3612⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3916,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1021,Z1865,(R u120 Z2838 120)⟩,⟨⟨Z385,Z4086,Z385,Z385⟩,(R u85 Z1156 85),(R u120 Z2045 120),(R u121 Z3138 121)⟩,⟨Z599,(R u27 Z1355 27),(R u101 Z2311 101),Z3424⟩,⟨Z821,Z1608,Z2593,Z3665⟩⟩,⟨⟨⟨Z146,Z3983,Z146,Z146⟩,(R u21 Z1044 21),(R u101 Z1894 101),(R u120 Z2899 120)⟩,⟨⟨(R u65 Z437 65),(R Z4116 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1194,(R u57 Z2070 57),Z3206⟩,⟨(R u79 (R u78 Z647 78) 79),(R u21 Z1452 21),(R u78 Z2370 78),Z3491⟩,⟨Z908,Z1654,Z2645,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z945 27),(R Z1763 u106 106),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z183,Z4027,Z183,Z183⟩,(R u21 Z1080 21),(R u101 Z1937 101),(R u121 Z2932 121)⟩,⟨⟨(R u78 Z497 78),Z4148,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1229,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3306⟩,⟨(R (R u79 Z772 79) u111 111),(R Z1526 u14 14),Z2480,Z3551⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3900,(R Z61 u130 130),(R Z61 u130 130)⟩,Z995,Z1813,(R u120 Z2793 120)⟩,⟨⟨Z332,(R Z4067 u36 36),Z332,Z332⟩,Z1128,(R u101 Z1987 101),(R u121 Z2981 121)⟩,⟨Z547,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2273 u106 106) u124 124),Z3372⟩,⟨(R u79 Z808 79),(R u78 Z1546 78),Z2553,Z3635⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3925,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,Z1869,(R u120 Z2842 120)⟩,⟨⟨Z403,Z4094,Z403,Z403⟩,(R u85 Z1166 85),(R u120 Z2049 120),Z3158⟩,⟨Z609,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2332,Z3441⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2610,Z3689⟩⟩,⟨⟨⟨Z155,(R Z3995 u106 106),Z155,Z155⟩,(R u21 Z1049 21),(R u101 Z1901 101),(R u120 Z2905 120)⟩,⟨⟨Z459,(R Z4122 u106 106),Z459,Z459⟩,(R Z1206 u56 56),(R Z2086 u33 33),Z3210⟩,⟨(R u79 Z660 79),(R Z1470 u157 157),Z2383,Z3498⟩,⟨Z923,Z1658,Z2651,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,Z959,Z1785,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z187,Z4035,Z187,Z187⟩,(R u21 Z1084 21),Z1957,(R u121 Z2936 121)⟩,⟨⟨(R u27 Z515 27),Z4159,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u57 Z1245 57),(R Z2217 u111 111),Z3319⟩,⟨Z777,(R u78 Z1532 78),(R Z2485 u111 111),Z3602⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3906 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1010 u28 28) u148 148),Z1846,Z2797⟩,⟨⟨(R u79 Z344 79),Z4071,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1132 21),(R Z2009 u111 111),(R u121 Z3039 121)⟩,⟨Z566,Z1335,(R u37 Z2284 37),Z3384⟩,⟨(R u79 Z812 79),(R u27 Z1558 27),(R (R Z2563 u58 58) u178 178),Z3642⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3930,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1032,(R u37 Z1876 37),(R u120 Z2886 120)⟩,⟨⟨(R u1 Z411 1),(R Z4105 u36 36),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1170 85),(R u120 Z2053 120),Z3178⟩,⟨Z614,Z1434,Z2343,Z3447⟩,⟨Z896,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3694⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4003,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u21 Z1057 21),(R u37 Z1907 37),(R u120 Z2909 120)⟩,⟨⟨Z473,Z4127,Z473,Z473⟩,Z1216,Z2122,(R u127 (R Z3260 u111 111) 127)⟩,⟨(R u78 Z713 78),Z1496,(R (R Z2408 u15 15) u63 63),Z3506⟩,⟨Z927,(R u101 (R u65 Z1704 65) 101),(R u120 Z2674 120),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z983 u81 81) u91 91),Z1796,Z2753⟩,⟨⟨(R u78 Z287 78),Z4040,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1105 85),(R u37 Z1961 37),(R u121 Z2940 121)⟩,⟨(R u27 Z522 27),(R u121 Z1271 121),(R Z2221 u111 111),Z3325⟩,⟨Z797,(R u78 Z1538 78),(R u57 Z2490 57),Z3608⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3910,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1015 u28 28) u148 148),Z1854,(R (R Z2827 u56 56) u63 63)⟩,⟨⟨(R Z374 u136 136),Z4077,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u21 Z1142 21),(R (R Z2032 u36 36) u56 56),(R u57 Z3124 57)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1339,(R u37 Z2291 37),Z3415⟩,⟨(R u78 Z816 78),(R u127 (R u79 Z1589 79) 127),Z2589,Z3649⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3934,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1038,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2890 120)⟩,⟨⟨(R u1 Z420 1),(R Z4109 u36 36),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1187,(R u120 Z2057 120),(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R Z1444 u91 91) u124 124),Z2358,Z3471⟩,⟨Z901,Z1647,Z2640,Z3745⟩⟩,⟨⟨⟨Z175,Z4017,Z175,Z175⟩,(R u85 Z1064 85),(R u37 Z1912 37),(R u57 Z2924 57)⟩,⟨⟨(R Z480 u14 14),Z4134,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u120 Z1221 120),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u127 (R u120 Z3292 120) 127)⟩,⟨(R u78 Z720 78),Z1507,Z2444,Z3522⟩,⟨(R Z932 u81 81),(R (R Z1734 u33 33) u36 36),(R u120 Z2680 120),Z3795⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
