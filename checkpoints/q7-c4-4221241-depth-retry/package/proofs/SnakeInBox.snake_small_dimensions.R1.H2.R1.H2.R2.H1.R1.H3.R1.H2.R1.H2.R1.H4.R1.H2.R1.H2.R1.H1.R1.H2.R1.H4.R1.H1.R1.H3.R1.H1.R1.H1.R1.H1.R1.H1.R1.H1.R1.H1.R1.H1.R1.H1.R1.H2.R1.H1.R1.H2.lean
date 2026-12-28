import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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

def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
private abbrev n4 := ReplayFast.Store4.node
private abbrev l := ReplayFast.lf
set_option maxRecDepth 524288 in
private def sShared : Store4 := (n4 (n4 (n4 (n4 (n4 (n4 (l 69823216705567) (l 0x7f03c00fc070) (l 1122313) (l 1122313)) (n4 (l 2617368583) (l 0x7c83c41d20e7) (l 1122313) (l 1122313)) (n4 (l 0x7c02700f001c) (l 303139) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3424613) (l 0x166037019c08c026) (l 1122313) (l 1122313)) (n4 (l 0xe00688338198090) (l 3424565) (l 1122313) (l 1122313)) (n4 (l 0x7883841a20cd) (l 3260675) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0x7f02600fc018) (l 0xd0058024411c088) (l 1122313) (l 1122313)) (n4 (l 3227975) (l 811091) (l 1122313) (l 1122313)) (n4 (l 3375433) (l 14362001443) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0x9b00c804c016) (l 0xd0058024411c08c) (l 1122313) (l 1122313)) (n4 (l 0x23002000c8058028008) (l 14832771277) (l 1122313) (l 1122313)) (n4 (l 68723570745373) (l 3293473) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 17046683755) (l 0x6782bc13e08f) (l 1122313) (l 1122313)) (n4 (l 0x7c03800f0060) (l 3211543) (l 1122313) (l 1122313)) (n4 (l 0xfc07003741b40cc) (l 0x16003081780a0020) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 98966247473176) (l 4765048839) (l 1122313) (l 1122313)) (n4 (l 3557187603) (l 3326251) (l 1122313) (l 1122313)) (n4 (l 14966989007) (l 1925327) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 6912532487) (l 3244363) (l 1122313) (l 1122313)) (n4 (l 0x7e03800f8060) (l 1122313) (l 1122313) (l 1122313)) (n4 (l 0x6682b413a08d) (l 3342667) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3457285) (l 0x6b827c12e093) (l 1122313) (l 1122313)) (n4 (l 0x166033818808c026) (l 3260715) (l 1122313) (l 1122313)) (n4 (l 909419) (l 3522833) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 1286173) (l 0x7882c415e091) (l 1122313) (l 1122313)) (n4 (l 3408255) (l 0x7883841a20cf) (l 1122313) (l 1122313)) (n4 (l 7583965201) (l 14362632278) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 15906218125) (l 3457381) (l 1122313) (l 1122313)) (n4 (l 10134560903) (l 0x7c02e4168098) (l 1122313) (l 1122313)) (n4 (l 5838725143) (l 2785362) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 12685058221) (l 0x4780bc03e010007c02c00e) (l 1122313) (l 1122313)) (n4 (l 3539321) (l 85771570872336) (l 1122313) (l 1122313)) (n4 (l 0xdc04e826812808c) (l 1335443) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 15771861020) (l 1007699) (l 1122313) (l 1122313)) (n4 (l 0x13401e00d4064024) (l 3557138469) (l 1122313) (l 1122313)) (n4 (l 319495) (l 3506559) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 0xbe01f40d803c) (l 3391835) (l 1122313) (l 1122313)) (n4 (l 10939924496) (l 0x5780fc05f02d015809c01e) (l 1122313) (l 1122313)) (n4 (l 15771877406) (l 8523833403) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0xd805c026412c088) (l 0x7c03980f0066) (l 1122313) (l 1122313)) (n4 (l 745555) (l 14027432077) (l 1122313) (l 1122313)) (n4 (l 86871082516496) (l 0x6b826412e087) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 15772418144) (l 1695949) (l 1122313) (l 1122313)) (n4 (l 3293463) (l 1974385) (l 1122313) (l 1122313)) (n4 (l 44533509529617) (l 3416479) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 1597573) (l 11074084997) (l 1122313) (l 1122313)) (n4 (l 0x7002600c0018) (l 15906513101) (l 1122313) (l 1122313)) (l 13087506460) (l 1122313)))) (n4 (n4 (n4 (n4 (l 1677860873) (l 3326257) (l 1122313) (l 1122313)) (n4 (l 73733) (l 83572078723204) (l 1122313) (l 1122313)) (n4 (l 0x21c04e017004001e006) (l 0x78834419a091) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 2089087) (l 548899) (l 1122313) (l 1122313)) (n4 (l 0x68824411e089) (l 0x7002d00c0034) (l 1122313) (l 1122313)) (n4 (l 434213) (l 33539064504349) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 12685107357) (l 33537319477269) (l 1122313) (l 1122313)) (n4 (l 0x9b00f804c016) (l 98966650126366) (l 1122313) (l 1122313)) (n4 (l 1335429) (l 0x6b02600ac018) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 16644333688) (l 52229017165847) (l 1122313) (l 1122313)) (n4 (l 0x1dc0be05802bc14c08e) (l 417811) (l 1122313) (l 1122313)) (n4 (l 13087473688) (l 10403111059) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 0x17003881b00a0030) (l 8389615707) (l 1122313) (l 1122313)) (n4 (l 99516071190675) (l 12752224432) (l 1122313) (l 1122313)) (n4 (l 3359079) (l 0x7083781b80d8) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3506485) (l 3187075) (l 1122313) (l 1122313)) (n4 (l 15906250925) (l 62128917192721) (l 1122313) (l 1122313)) (n4 (l 1007723) (l 3449251) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0x7e02400f8010) (l 8389615675) (l 1122313) (l 1122313)) (n4 (l 3441023) (l 0x5b80e006f035019809c02e) (l 1122313) (l 1122313)) (n4 (l 0x70834419e091) (l 0x27803d01d00d005801c) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3383707) (l 0xcc056027011a084) (l 1122313) (l 1122313)) (n4 (l 3162443) (l 3293443) (l 1122313) (l 1122313)) (n4 (l 98966515908636) (l 32437673631771) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 5839052807) (l 1958123) (l 1122313) (l 1122313)) (n4 (l 3482023) (l 0xd00580244118088) (l 1122313) (l 1122313)) (n4 (l 3285391) (l 8523833435) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 1941613) (l 87421443301511) (l 1122313) (l 1122313)) (n4 (l 4094042157) (l 7583703085) (l 1122313) (l 1122313)) (n4 (l 15772057652) (l 3490121) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0xb404e0254124084) (l 3375481) (l 1122313) (l 1122313)) (n4 (l 0x7303580cc056) (l 0x4400a00300100044018008) (l 1122313) (l 1122313)) (n4 (l 6107619411) (l 1597547) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 1220629) (l 3326211) (l 1122313) (l 1122313)) (n4 (l 0x13601f00c804c016) (l 95118293082253) (l 1122313) (l 1122313)) (n4 (l 1597587) (l 12819325083) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 3539285) (l 0x45006801c00c0054024004) (l 1122313) (l 1122313)) (n4 (l 7449731143) (l 3375385) (l 1122313) (l 1122313)) (n4 (l 53328528744465) (l 0x7e82f416a0ad) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 876643) (l 0x9400c004c024) (l 1122313) (l 1122313)) (n4 (l 12752191664) (l 3293455) (l 1122313) (l 1122313)) (n4 (l 44533509398541) (l 12819341499) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 1171471) (l 69825498701903) (l 1122313) (l 1122313)) (n4 (l 0x7c02d00f0034) (l 5436465223) (l 1122313) (l 1122313)) (n4 (l 68727060930605) (l 0x118010006402c008) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0x17c03e81e80d803c) (l 0x5b00f807003681a809802c) (l 1122313) (l 1122313)) (n4 (l 0x7f03800fc060) (l 99516339658901) (l 1122313) (l 1122313)) (l 22817685524) (l 1122313)))) (n4 (n4 (n4 (n4 (l 3288637449) (l 69825364418591) (l 1122313) (l 1122313)) (n4 (l 69825498701911) (l 1007667) (l 1122313) (l 1122313)) (n4 (l 0x7e02780f801e) (l 0x5780c005f02d015809c01e) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0xd805c026412c094) (l 3473789) (l 1122313) (l 1122313)) (n4 (l 3318163) (l 3539301) (l 1122313) (l 1122313)) (n4 (l 12416622745) (l 3375473) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 17047249022) (l 2617434119) (l 1122313) (l 1122313)) (n4 (l 0x17003881b80a0030) (l 3424537) (l 1122313) (l 1122313)) (n4 (l 0x6b02700ac01c) (l 16711622837) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 15771828248) (l 3375485) (l 1122313) (l 1122313)) (n4 (l 16174686353) (l 0x5f02f01700b0) (l 1122313) (l 1122313)) (n4 (l 0x15602f015c08c016) (l 0x7c02400f0010) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 12684992653) (l 0x70837c19e09f) (l 1122313) (l 1122313)) (n4 (l 3539273) (l 0x7c03801b20d6) (l 1122313) (l 1122313)) (n4 (l 0x4400a0030010004401c00c) (l 3391803) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0x6f835c19e09f) (l 0xde05f027c134096) (l 1122313) (l 1122313)) (n4 (l 0x7802780e001e) (l 16913031292) (l 1122313) (l 1122313)) (n4 (l 3473749) (l 1237015) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 1677893651) (l 0x7c83841b2099) (l 1122313) (l 1122313)) (n4 (l 417827) (l 0x15602f015c0a4046) (l 1122313) (l 1122313)) (n4 (l 6510223437) (l 3219847) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0x7c03580f0056) (l 15033720928) (l 1122313) (l 1122313)) (n4 (l 3424615) (l 99516071190661) (l 1122313) (l 1122313)) (n4 (l 1794253) (l 3473785) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 1532077) (l 745551) (l 1122313) (l 1122313)) (n4 (l 0x7002400c0010) (l 0x6f836c1ae09f) (l 1122313) (l 1122313)) (n4 (l 62128917192781) (l 84122371432583) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 7584194605) (l 0x4e80f403e01e00ec06401a) (l 1122313) (l 1122313)) (n4 (l 68723570810925) (l 0x6d827c136093) (l 1122313) (l 1122313)) (n4 (l 0xf107703a01a00b0) (l 12685107381) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3288703013) (l 0x67827c12208f) (l 1122313) (l 1122313)) (n4 (l 7449747535) (l 4094124083) (l 1122313) (l 1122313)) (n4 (l 11879686309) (l 3408153) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0x23802000e806802800c) (l 6912598055) (l 1122313) (l 1122313)) (n4 (l 12684992669) (l 3326241) (l 1122313) (l 1122313)) (n4 (l 3539297) (l 12819243183) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 62128917192783) (l 15906480269) (l 1122313) (l 1122313)) (n4 (l 0x16003081780a0020) (l 69826438291503) (l 1122313) (l 1122313)) (n4 (l 69826438225983) (l 0x7e03c00f8070) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0xda05d0270136092) (l 83572547584016) (l 1122313) (l 1122313)) (n4 (l 3309867) (l 34636831121435) (l 1122313) (l 1122313)) (n4 (l 0x6b827c132097) (l 3326231) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0x5180cc056027011c084006) (l 11074117765) (l 1122313) (l 1122313)) (n4 (l 0x27c07e01f80e805c01e) (l 1794243) (l 1122313) (l 1122313)) (n4 (l 0xb00488238118088) (l 0x7883841a2091) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 85772107743256) (l 0x9b00f8064026) (l 1122313) (l 1122313)) (n4 (l 0x4580ac01e00c005c024006) (l 16107462768) (l 1122313) (l 1122313)) (l 0x166037019c0c4026) (l 1122313)))) (n4 (n4 (n4 (n4 (l 15906611405) (l 0x7c83641ae099) (l 1122313) (l 1122313)) (n4 (l 18143619768329) (l 8254906427) (l 1122313) (l 1122313)) (n4 (l 3490145) (l 17114325179) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 53332689952801) (l 7315529805) (l 1122313) (l 1122313)) (n4 (l 0x7083641ae099) (l 1677910023) (l 1122313) (l 1122313)) (n4 (l 0x6d827c13a09b) (l 0x7302600cc018) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3408249) (l 11879702673) (l 1122313) (l 1122313)) (n4 (l 13087522846) (l 0xf007683a81980ac) (l 1122313) (l 1122313)) (n4 (l 16912769148) (l 3178801) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3490133) (l 0x66827412208d) (l 1122313) (l 1122313)) (n4 (l 5838675991) (l 3178773) (l 1122313) (l 1122313)) (n4 (l 2080563219) (l 1677893637) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 15772336214) (l 0x70834419a091) (l 1122313) (l 1122313)) (n4 (l 0x940098048008) (l 0x7c03641ac098) (l 1122313) (l 1122313)) (n4 (l 3359007) (l 12819226783) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 4228177943) (l 12080144436) (l 1122313) (l 1122313)) (n4 (l 2617319431) (l 3178813) (l 1122313) (l 1122313)) (n4 (l 13087408144) (l 7583965263) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 17046986878) (l 15771762704) (l 1122313) (l 1122313)) (n4 (l 1532079) (l 3408169) (l 1122313) (l 1122313)) (n4 (l 3288653861) (l 368677) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 1679555) (l 0xfe05f82e815c09e) (l 1122313) (l 1122313)) (n4 (l 1204359) (l 0x6b02780ac01e) (l 1122313) (l 1122313)) (n4 (l 1812111379) (l 0xb001840bc050) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 0x7e83841ba0cd) (l 0xea05d02b81580a2) (l 1122313) (l 1122313)) (n4 (l 0x7f837c1b609f) (l 56630687883271) (l 1122313) (l 1122313)) (n4 (l 0x9400c0048008) (l 23891640356) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 10000343173) (l 8523341883) (l 1122313) (l 1122313)) (n4 (l 0x5b80fc06f035019809c02e) (l 3424597) (l 1122313) (l 1122313)) (n4 (l 22817685524) (l 13087703092) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0x7f02780fc01e) (l 4228243495) (l 1122313) (l 1122313)) (n4 (l 10940022812) (l 0x7002700c001c) (l 1122313) (l 1122313)) (n4 (l 7583703087) (l 0x166037019c0c4046) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3490139) (l 0x6b827c12e087) (l 1122313) (l 1122313)) (n4 (l 1433773) (l 1335363) (l 1122313) (l 1122313)) (n4 (l 0x9b00f8064016) (l 3506553) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 69825498701915) (l 3080313) (l 1122313) (l 1122313)) (n4 (l 0xfc07003741b409c) (l 10939990040) (l 1122313) (l 1122313)) (n4 (l 2072701) (l 68723570860061) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 139273) (l 14832738445) (l 1122313) (l 1122313)) (n4 (l 15435874371) (l 385063) (l 1122313) (l 1122313)) (n4 (l 0x7f02700fc01c) (l 16644923512) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3178861) (l 0x7002780c001e) (l 1122313) (l 1122313)) (n4 (l 3514795) (l 3506487) (l 1122313) (l 1122313)) (n4 (l 6376005711) (l 4764917767) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0x7302700cc01c) (l 7315496973) (l 1122313) (l 1122313)) (n4 (l 0x7f02400fc010) (l 3195245) (l 1122313) (l 1122313)) (l 0x5d827c13a09b) (l 1122313))))) (l 1122313) (n4 (n4 (n4 (n4 (n4 (l 68723570860085) (l 0x17e03f81b80bc03e) (l 1122313) (l 1122313)) (n4 (l 15772467302) (l 3556974613) (l 1122313) (l 1122313)) (n4 (l 3424567) (l 0x7083781b00d0) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 16107724912) (l 16980091037) (l 1122313) (l 1122313)) (n4 (l 3473689) (l 16644907238) (l 1122313) (l 1122313)) (n4 (l 3288719399) (l 3080313) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3293515) (l 14362894422) (l 1122313) (l 1122313)) (n4 (l 0x70837c1b609f) (l 15906218149) (l 1122313) (l 1122313)) (n4 (l 0x6b02400ac010) (l 4228341787) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 17114325151) (l 204809) (l 1122313) (l 1122313)) (n4 (l 0x9400c004c008) (l 843815) (l 1122313) (l 1122313)) (n4 (l 3391829) (l 3457321) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 99516339626117) (l 6376087635) (l 1122313) (l 1122313)) (n4 (l 12617973936) (l 3178833) (l 1122313) (l 1122313)) (n4 (l 18144022470681) (l 3244315) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 1925325) (l 9463472261) (l 1122313) (l 1122313)) (n4 (l 0x17e03f81e80bc03e) (l 1253401) (l 1122313) (l 1122313)) (n4 (l 3277119) (l 0x1180100064028008) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 8389533805) (l 0xa4014008c008) (l 1122313) (l 1122313)) (n4 (l 3080313) (l 1679437) (l 1122313) (l 1122313)) (n4 (l 87420906365063) (l 7449600047) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0xe6067031c184086) (l 3424633) (l 1122313) (l 1122313)) (n4 (l 10200834072) (l 3375401) (l 1122313) (l 1122313)) (n4 (l 8523849851) (l 11879702695) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 0xbc04e826812808c) (l 1677910035) (l 1122313) (l 1122313)) (n4 (l 0xb001840bc020) (l 0x7083701b00d0) (l 1122313) (l 1122313)) (n4 (l 2080579607) (l 1351843) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 8254890043) (l 8389501005) (l 1122313) (l 1122313)) (n4 (l 0x70837c1b60d7) (l 86321931657349) (l 1122313) (l 1122313)) (n4 (l 3473717) (l 16040583343) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0xf005882b8158090) (l 3309935) (l 1122313) (l 1122313)) (n4 (l 0x6f82fc13e09b) (l 0x7303800cc060) (l 1122313) (l 1122313)) (n4 (l 16108052592) (l 0x7e03e00f8078) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3441009) (l 3359031) (l 1122313) (l 1122313)) (n4 (l 16040452239) (l 87421711769747) (l 1122313) (l 1122313)) (n4 (l 1677860873) (l 1925339) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 22012280840) (l 3211569) (l 1122313) (l 1122313)) (n4 (l 8523341871) (l 0x7f83841be0d7) (l 1122313) (l 1122313)) (n4 (l 1677795335) (l 12752224440) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0xfc070037419809c) (l 7584194637) (l 1122313) (l 1122313)) (n4 (l 23891558436) (l 10134610055) (l 1122313) (l 1122313)) (n4 (l 16040714383) (l 22817685524) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3359103) (l 17114325167) (l 1122313) (l 1122313)) (n4 (l 0x7f03980fc066) (l 13355901063) (l 1122313) (l 1122313)) (n4 (l 483379) (l 6510223377) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0xdc05e027412808c) (l 0xb201b00c4024) (l 1122313) (l 1122313)) (n4 (l 3557072901) (l 16174686381) (l 1122313) (l 1122313)) (l 5570224147) (l 1122313)))) (n4 (n4 (n4 (n4 (l 0x4400600200088038018008) (l 581699) (l 1122313) (l 1122313)) (n4 (l 3408215) (l 15436636262) (l 1122313) (l 1122313)) (n4 (l 3162371) (l 18143888220177) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 10604077086) (l 3195139) (l 1122313) (l 1122313)) (n4 (l 14027448519) (l 3195211) (l 1122313) (l 1122313)) (n4 (l 16644595832) (l 4228259887) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 16980091067) (l 3440993) (l 1122313) (l 1122313)) (n4 (l 98965710602256) (l 3375457) (l 1122313) (l 1122313)) (n4 (l 0x204042011004800c004) (l 0xf806402e007) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3391797) (l 18143619768341) (l 1122313) (l 1122313)) (n4 (l 2785300) (l 876611) (l 1122313) (l 1122313)) (n4 (l 1794255) (l 3522845) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 3375445) (l 2617548809) (l 1122313) (l 1122313)) (n4 (l 0x27807c01e80e805801c) (l 3080313) (l 1122313) (l 1122313)) (n4 (l 0x70837c1ae0cf) (l 0xf107703b01d00d0) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0x2fc07f03d01b80bc03e) (l 0x7f02d00fc034) (l 1122313) (l 1122313)) (n4 (l 1826911) (l 0xfc07683a81980ac) (l 1122313) (l 1122313)) (n4 (l 53332690001951) (l 1335431) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0x6c82e4132095) (l 1677795335) (l 1122313) (l 1122313)) (n4 (l 0x6b826412e093) (l 0x118010006402c014) (l 1122313) (l 1122313)) (n4 (l 0x23803c010007402800c) (l 2483200005) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 1482805) (l 0x25406a01d00b8058022) (l 1122313) (l 1122313)) (n4 (l 3309885) (l 0x17c03e81e80d803c) (l 1122313) (l 1122313)) (n4 (l 1941739) (l 69825364451415) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 1812127763) (l 0xd805c0264128088) (l 1122313) (l 1122313)) (n4 (l 6375989319) (l 6912925767) (l 1122313) (l 1122313)) (n4 (l 0x70837c1ae09f) (l 0x7083741b20d1) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 1695939) (l 0x2b407a02f016c0a401a) (l 1122313) (l 1122313)) (n4 (l 1677795333) (l 0x17003881b80d8030) (l 1122313) (l 1122313)) (n4 (l 1543675923) (l 3350935) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0x4400a00200088038018008) (l 3457353) (l 1122313) (l 1122313)) (n4 (l 22012362822) (l 303109) (l 1122313) (l 1122313)) (n4 (l 1269787) (l 53328528777241) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0xd804c8258128088) (l 3408225) (l 1122313) (l 1122313)) (n4 (l 0x23403a00f0070036012) (l 0x20802400a0030010005) (l 1122313) (l 1122313)) (n4 (l 3277083) (l 0x7e83841ba09d) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 0x7803800e0060) (l 3539303) (l 1122313) (l 1122313)) (n4 (l 1630403) (l 1946361877) (l 1122313) (l 1122313)) (n4 (l 0x7302780cc01e) (l 69826572574767) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0x7f03e00fc078) (l 0x6f827c13608f) (l 1122313) (l 1122313)) (n4 (l 62129856716849) (l 10403094675) (l 1122313) (l 1122313)) (n4 (l 6510223439) (l 0x7802d00e0034) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3473719) (l 0xea06d03381980c2) (l 1122313) (l 1122313)) (n4 (l 11611185293) (l 3506557) (l 1122313) (l 1122313)) (n4 (l 15033983072) (l 3359063) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 680003) (l 69825498701855) (l 1122313) (l 1122313)) (n4 (l 16980091061) (l 7315365933) (l 1122313) (l 1122313)) (l 7449485359) (l 1122313)))) (n4 (n4 (n4 (n4 (l 811075) (l 12819325087) (l 1122313) (l 1122313)) (n4 (l 0xb804c8258128088) (l 1450033) (l 1122313) (l 1122313)) (n4 (l 0x7083741b609d) (l 3342663) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3547567) (l 0x15602f015c0a4016) (l 1122313) (l 1122313)) (n4 (l 12819226767) (l 0x13401a80c8048014) (l 1122313) (l 1122313)) (n4 (l 3244331) (l 0x11800c8058028008) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 4094009381) (l 3473761) (l 1122313) (l 1122313)) (n4 (l 84122371432581) (l 0x17203d01880a4032) (l 1122313) (l 1122313)) (n4 (l 14832853147) (l 3522871) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 1761367) (l 3422871575) (l 1122313) (l 1122313)) (n4 (l 5838659603) (l 3506533) (l 1122313) (l 1122313)) (n4 (l 0x17e03f81e80dc03e) (l 7449862223) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 0xc2051024810c084) (l 10134659219) (l 1122313) (l 1122313)) (n4 (l 0x7083781b80d0) (l 3522869) (l 1122313) (l 1122313)) (n4 (l 53332690034775) (l 16980091053) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0x7f03580fc056) (l 3359035) (l 1122313) (l 1122313)) (n4 (l 73735) (l 18143619751945) (l 1122313) (l 1122313)) (n4 (l 53328528793625) (l 1007715) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0x7302d00cc034) (l 0xbe01f40f406c) (l 1122313) (l 1122313)) (n4 (l 0x7e02d00f8034) (l 0x7f82fc17609f) (l 1122313) (l 1122313)) (n4 (l 17047576702) (l 0xf806402e013) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3522857) (l 0x6b02d00ac034) (l 1122313) (l 1122313)) (n4 (l 3260747) (l 0xde04f826812c08e) (l 1122313) (l 1122313)) (n4 (l 0xdc05e0274134094) (l 1843297) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 3342701) (l 3457383) (l 1122313) (l 1122313)) (n4 (l 1155085) (l 0x7802700e001c) (l 1122313) (l 1122313)) (n4 (l 0x13401e00d4064014) (l 52228882882575) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 53328528793617) (l 3162411) (l 1122313) (l 1122313)) (n4 (l 11879686289) (l 16643981419) (l 1122313) (l 1122313)) (n4 (l 3457393) (l 0x23405a00f0070036012) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3440987) (l 0x5400e00600288138098010) (l 1122313) (l 1122313)) (n4 (l 3959857203) (l 8523341855) (l 1122313) (l 1122313)) (n4 (l 3441021) (l 811059) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 22012362760) (l 0x7f03f00fc07c) (l 1122313) (l 1122313)) (n4 (l 10940039198) (l 0x1f80bd05d02d015809c) (l 1122313) (l 1122313)) (n4 (l 0x7c03c00f0070) (l 3080313) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 8389500973) (l 3288653833) (l 1122313) (l 1122313)) (n4 (l 843875) (l 3211631) (l 1122313) (l 1122313)) (n4 (l 12080930868) (l 3391859) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0x7882c415a091) (l 679987) (l 1122313) (l 1122313)) (n4 (l 3211591) (l 3227907) (l 1122313) (l 1122313)) (n4 (l 0x7c02780f001e) (l 12080021539) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 24740957921293) (l 3375461) (l 1122313) (l 1122313)) (n4 (l 53328528777233) (l 0xce057024011e086) (l 1122313) (l 1122313)) (n4 (l 53332690034719) (l 3211615) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3408201) (l 16643981347) (l 1122313) (l 1122313)) (n4 (l 86321931657363) (l 1712209) (l 1122313) (l 1122313)) (l 3424599) (l 1122313)))) (n4 (n4 (n4 (n4 (l 1946329093) (l 0x7e03580f8056) (l 1122313) (l 1122313)) (n4 (l 1548349) (l 3375413) (l 1122313) (l 1122313)) (n4 (l 3556941829) (l 5838659591) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3522875) (l 3408241) (l 1122313) (l 1122313)) (n4 (l 1564735) (l 0xde05f027c13408e) (l 1122313) (l 1122313)) (n4 (l 3557007381) (l 0x17003881b80d8050) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 5839118407) (l 1351717) (l 1122313) (l 1122313)) (n4 (l 16643981379) (l 1335403) (l 1122313) (l 1122313)) (n4 (l 50029859676187) (l 1409359877) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 4228358203) (l 1597575) (l 1122313) (l 1122313)) (n4 (l 0xb001840a0020) (l 69826572574799) (l 1122313) (l 1122313)) (n4 (l 94569074278532) (l 0x2400600108078038010) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 69826572574823) (l 0x7e83841ba0db) (l 1122313) (l 1122313)) (n4 (l 679955) (l 53328528793629) (l 1122313) (l 1122313)) (n4 (l 11879702671) (l 16913358972) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 33537050976269) (l 0x7f837c19e09f) (l 1122313) (l 1122313)) (n4 (l 3244321) (l 0x7f83841be09f) (l 1122313) (l 1122313)) (n4 (l 96217938927759) (l 0x70837419a09d) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 0x7e02700f801c) (l 7583703057) (l 1122313) (l 1122313)) (n4 (l 712787) (l 0x29406a02d0138098042) (l 1122313) (l 1122313)) (n4 (l 3506473) (l 18144022470673) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 12819308721) (l 319523) (l 1122313) (l 1122313)) (n4 (l 0xf107603a01a00b0) (l 1597507) (l 1122313) (l 1122313)) (n4 (l 16711622809) (l 3473751) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 7315234853) (l 0x7c83841b20d7) (l 1122313) (l 1122313)) (n4 (l 893035) (l 16174686383) (l 1122313) (l 1122313)) (n4 (l 434227) (l 3342703) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3556941843) (l 3522841) (l 1122313) (l 1122313)) (n4 (l 483375) (l 0xbe01f40f403c) (l 1122313) (l 1122313)) (n4 (l 0x7e82f41760b5) (l 23891640418) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 7315267629) (l 29139004497941) (l 1122313) (l 1122313)) (n4 (l 0x17e03f81e80dc05e) (l 0x7c02600f0018) (l 1122313) (l 1122313)) (n4 (l 3252619) (l 68723570810909) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 2483101701) (l 87421443301523) (l 1122313) (l 1122313)) (n4 (l 0x15602b814808c016) (l 0x1e00ef075039819c0ae) (l 1122313) (l 1122313)) (n4 (l 69826438291535) (l 12685058205) (l 1122313) (l 1122313)) (l 1122313))) (n4 (n4 (n4 (l 0x26007001880b8058010) (l 0xde05f027c12c08e) (l 1122313) (l 1122313)) (n4 (l 1957999) (l 52228882915351) (l 1122313) (l 1122313)) (n4 (l 3424585) (l 0x7883bc1ce0cf) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3539287) (l 15436374118) (l 1122313) (l 1122313)) (n4 (l 79174032212100) (l 0xf107703b01a00b0) (l 1122313) (l 1122313)) (n4 (l 86871887822876) (l 0x5c826412e095) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3490135) (l 811043) (l 1122313) (l 1122313)) (n4 (l 7584096337) (l 69825364418639) (l 1122313) (l 1122313)) (n4 (l 0x27807c01e80d005801c) (l 3359091) (l 1122313) (l 1122313)) (l 1122313)) (n4 (n4 (l 3539313) (l 3391845) (l 1122313) (l 1122313)) (n4 (l 0x1f80e006e836819809c) (l 0x23803c0100074034014) (l 1122313) (l 1122313)) (l 3391869) (l 1122313))))) (l 1122313))
set_option maxRecDepth 524288 in
private def pShared : Prog := (q (q (q (ReplayFast.packedGroup 6 0x220e622859c90f716b455648738b5a2c62435c26d0349218e4248bdc90b7311442d40ab89ca02aa42dc97106da1672429c14117ca0892425c3d906722f52421cc35021a216241dcca9076120ce08982e8905704a449e8c709047293413a83a090371aec4d24813867a096a405c2750be1200e19e83c311291fee07c81d48fe716943dd47eb94ba0ba46628afc8fc734f45fe852d02ea196a1b1c3630a1903ee5aa80fa8fb72f8452247d3888207523e5c0db0256006a3e1ccc1087624d23ddc935021600a23d9c1c90bd11b6e260881105a61b6a0f9cdd103e5096e6ea825b0bd11eae2fc85b48f47048c00542d385a6006a3cdca4d1baa16443c9c05312911e2e2d287839baa2b74155c2ab13491dce3bd81410a261dcc0898919097a0e223bdcc65044a0b5408947738282144c089876b9b4a0ba23b1c0e101b202423adc24911811d4e40e89d5102210423a5c29d00151d0e0928bac8bd717ac214473b882a30a2399ccbd14891cae520842d18091bce2c086f28e472e141d0471b889a3012389ca4118091c2e12488548e0731941128be502251bee1118cdc8de701d469c81e90ce62792375cca901011b8e52e82e88db7204400946d384ea00f409286c38d8617c2365c03d0b4a2e144408429076206a46548c9106520c44566859506ba15e444c856911b209946d681b28d870ec456686bb99520712359cb0107411aae2ee8a7103651a8e29d806489d713ac56e469b88460e02349c10907a22162345c02d0bd11a0e1f68c3d0a2519ee2f58d6c8ce70aac040466b86860752331c19b0621196e6d4851d0365194e01e835c8c97319411282d50065190e53680da8c770ba463289190a2518ce4c283848a270504289462b94c204ce59e81331ae9188e0e48cb11642085230dc45d0795184e25583c88c172bb45da46039aba127426945fb898210422f9c9c50bd706a45d245e3979226022edc1a9138a06022e9c4890471172e22e81808b8732a458845bb953235a22d9c5c50a0916ae2f485731659168e20583dc8b370a142c9c2491b09162e6ee813c8b072d542b5457b91521034286457382d635422b5c4450611158e6b08585071910ce50284328ab709244a64553888a2d54041454b80862ce22a1c413069914ee02181f48a670e74014852b922a148e12484d48a3735842c285fd1982270456e451399a22162285c9211679140e65a8cdc89f717a44e0893489e724d4275c43b0bd1138e6aa89f089b712544d644d388961152265c2e30739130e5368ca486170c2c4d644bb812a28d2259ca05032512ae04a8d14894702540da449b930a0192249c5c51ad1122e2fc88b08907090c54a447b89122a52239c125126911ae502846388ba122454a845b81520de40cc838c88a7157457a850c88972a040548ca906f215540cc8add088727042f4443b83161552219ca6d0b5110ae11282e907a2044a211c09511b9106e29e841386f23322205c38b0301100e26882a918590fee191824487e70df41ce43eb843a28a21f1c8f519810f6e2448c5887a7359411d43cb8b4a27b45aa82f2878735b40d483bb805a33021d9c49d0bd10eae5808ce48747169449a439b891200aa1c9c5e90b720f321c5cb7907070de40be437b811627b46e081831b710dce6b0858513fa33041b5cb0119b90d8e66689c886b7050c152435389120b921a5c45d13e10d0e2c28d6103e90cee1088b30866732d44f2432b873a0c8e04d8adc863735842fe8adc86072cf4286830312410c4e26e8c6910b10c2e28684950607157457a42fb81f223c2179c2a513e20bae1948ca908090b8e48682db995211f2169c329195217d2165cb29167a04cc53a42c3831a358459c42bb88ba0f02159c12500c10aae654855485472214112410385363104482810317710a6e2788ce1065a0a4e1ea831900690a2e5f4884c83b72af40ed428384b637520cdc19b02c909ee17889ac84e73124152426b92ea098e0d4842884b705ac08c425399522692125c379033108ee11d838c848723d426c423b82e60e72119c2e504573394111c8c1049212c210dcce504272a54105c19906f202a2101c189091a00d20fdcd61031907ce2a8885883d7333467841e39aaa0b920edc18510f9074e0c981cb990a070e0c68d61023106ee4d68ccd154106ce4d68b3d05e20a4408241ab883232141bc8dd883470a441b0419b835232420c9c45d1529062e6548ad883070de420c417b827635b20b9c9cd02d735842c2416396020b920adc0731439054e42a82491b79052e0d48d7d1629050e0b2813b83522c32099cd31151904ae6b681a90059048e64281650352252208dc2751ab1044e40a8c3910b1042e049889c82072774464803481f7169440880f395ba0a94075c99101c706a40b240db867a17a2069c45d0bb1032e47a8894818717d40be8ca906f20ca45bc80bb854a28442ec40b3807a1652055c3c516e9028e2868af50aba12544d6826515f227c204dc9cd012735842fe408b93da004a041ca0508ba2cb42ec807b94d201ce0d489c480d729345c280638b2236f40be824906f221545bc83a11aaa060202dc50100a706a46b6404b88ba281422a40439ac227f201dc9c1054900ce60c896510b100ae0928c590102230465482490aaa12c4011c9351382330200dc33d1129004e5aa800b8b4a0a92001ca4d1661) (ReplayFast.packedGroup 6 0x130e1f985d1139a108c0498ce319b600442614a9399d635145648559024a27d40d68d4d19b6155416d8a929a0731e467dc92915b933ce254893499b7018449a84a919b5334e0ce837111c61292675c3251bb2104c5494b13962633ac56e819d19a533ae50889c1125206042f484db0b823664098845299c704945394cdb818a334e46d8ccb957234a2661c5a50e852c0e586890d01c60b6c5818c7296170fb418e8ad513ea28541be8c73046207d4280855b05b612ac0b5804301c624540e28b0b187603b258dc4450bb12c0e5818b1b11b206ea565ca99159532ee1928dd91967060c1f94cab81d23372651c3251bb2326e0c1839c992724b46868d6891a72d341668d9911a5320e00082a498b712d450a8c5b190600840468c8b830a28a2641c3250682318c08c816b16d6108c2558ac90ab228546358b1318f70a745144c6b931a0e325a1c5351426286c4e14b1398062c4c18485d91b3217045a14c5b864a25240718db10a4631ac62d4c73930a0752635c25d0952168464e809906b9316e192834118b6318e25184ab137a0cc46008181043208e262dc325129204640b58b6b1b62148c6ec818301c6010c1a084ab16172c2c1c64c53942227c2625c0b114a228aa621c445165a3544534816b00e62e6a61dc4b51452061427a4c3397e609cc571439397062de45c185f3072530ae0988d351659308e1ce8bc315c6306e1708cc0975736545308ab51755304e03c824491e722ec46588a319ca0eb413d85cd10a223d44e0857d19aa23ca40dcad516b6206c1924c0b93ea2d8c5e5c32517d7164c6d84393896a353404c8b53054a201422c8c6118da34e41c94be397c62fac53482850b8601cc4868bbb0b262fce6018bcb17e5300e4228bfb971217625f9c459070a2d3469c85c115f206ec1b18565108a17625f5cbc317a62b8c48a852300520c444728b9d12352f8e03c8273028609125edc325068204644a48dd91b62108c251816b01c6060c2918b6304e62d6c5b58bd397862eee571839c97872f0c5dd8bcb859a24b41b14bc3908a04c45964bbb994a35a46cc813115320d8a5d9ca7b19812e2e0718523192a09cc0148311108a2e745c548fb992a21144ca88bb11960eb413d85cd0afa318447d8cd517570b842f44ba384322ad45cdc2430bb12e4e64a884517172d34472830297070264152803b14222cce2f4892b931a1762575c09900e211445a98aeb070a366409885c115f229ec1b18b7315c6341450c892a957729b465285e9059a2aea5a5c37d169626145994b4b8ba207f45a54b7b94da17a2599c4a308462cca56dcdd9030636c42918b4b08a201c45ad834109462d8c4a480e3084623645aa826515b62dcc5368d99026224b453d8453184a142c1e68079189224aa5b9c459070a2bac69c8b4d0b8204c41854b6b83da33025b1c9bd180223a25adc25d0b422b325a9c2cd125a2ad45a9439391c606ec2e68ae305c231241c9892a95e72bac166892d16a62bcc1884b5380e2114453d85e896970c442388c20968715941854b3b96aa111405d4b339ad202e41c24b2b8aea0912591cb8510152c6e13982ed15c6165463081ba96070bb4571807916052c4e64a887506112c2e5648559131a2c2c2ec83091aaa14e41724b0b91b206ec13d8b0b1b7225a403c84711226239464e4b0b81320bb45718b0398920d7257dc04d19a92bce2388db895d70e1405c8c9495b7329459682cd125a21141b188bb15b609cc5718c21005225a4472891a95c701c4228891a84e701e41394adb84ca02e446c88e91a7209ea569c275007a2e142f84acb908a114a561c2d512322162559c01915652aee4968a7a95672c144394aab923a0b92265c4cb03a92a8e6528a9b8ae60e32549c98515170df40ea4a8394da0e3253dc23d05c20c0a539c0430126279465a893494d7216c0f24a639ba20a542b84a5b92ca0ba2529c4411baa206c0144a4b8186006a521cced007a04d251dc45d038728b40e18454946712ac2ec4a2b99f2284c50d8a0b0405078e0fd804303c5288e15083550615078e24481e30781280e1ac8a0293f709844fd49f388ea27ca4f5c9b113d5278e53c89e293b723f44ed49d39882274a4e5cbf11395270e09c89c2937714644dd499b97b2266a4c9cb1d1325286e4ce896c942707844b64a0b8b9225b2501c5e1006927ee25c803493e7336401a49eb8ada00d24f1c5890069276e506803493a7241401a49cb810a00d24e1c111006926ee558803493672dc401a49ab837200d24d1c26d0069266e5de80349327352401a498b819a00d24c1cccd101125ee6668bd092270a4448948bb852222ea4b9c2911b0125ae1488ae89217112448548e38892238a465c4491195258e2ae8300918734c4461495b9a622fe2481c8a91205236e45488da91f7025447d4953812a36824a5c0951b1924ae1bc892a91a70924469493b9ac224ea491cd61124523ce6b088f291d706a44754943835210e249dcc75162924ce0aa88cc92570764466492390c2233248dcd211679244e0828b3c92170ed459e490387522cf247dc09d11a123ce61888d091d722d446848e3974226b246dc8d51359234e0d08bcc9197320428648c3911a143245dcba90a1922ce60080a28d571684355428b89220a2a455c5a11651228e2d082d8913720340b8489384ba27a2445cc4503e5)) (q (ReplayFast.packedGroup 6 0xe9460084b3098a1d6c8e151f389422912371ccf5180232141a084bb07820874251904b053a1b8c51451eb83ca21c406088728dc728545b14fdb9fb6214c28980330dc5472e09291cb1459478e1a08878a3b712ac251904b16c60a7450a82e8a3a734041cc81809207240c1d251cb94e604626ddcdbb1949470e4be8c0105c9240e5e58902a37725f44de8a4d074146ce6ed8b2ca3570f1427288629447288c22a4f2b8a8a284c79551a399d221628cdcdc901e1182e41a860aa32706445098a1b1416278a8c5c0dd083a0d8a6d5c1251b55460e46c8265036545ee4118a4d105a01928b9c0cb030145ae2b98c94a2c72664524515b80b229128a9cb550f45452e07081cd092205228a1c45d08a944ee50885d9226741ec642512b82d63302891c06500b6414a88dc4130935444e5b582f921c7438c016510b8b7a24c4048510389762a4287dc4d900d212ec23d50f38a523012875ca3301f9438e13190daa19720c486550db802a203439150d385063302865c82110f9430e6b882349b5728b46d58cdca177046443c50b3a0e60c72855c9491909428e26084ad147a05ea84dc3c510f9424e24e908b8766082c22a5083926230a283dc073129141ce642811920d705ac5b55063844a31946e4888aa0b736ac6ea505387320f72825c9bd066227c2821c8250bd1048e2d281230b2940ee13a89e4a0671404492502b95862e42811c1530741406e5618224a0270174699435b86b609127d5c003007a0e0c7d546b38d66000a805c4ad200737547fdcf931b713fce63082a49fd70244160884c9fc7130400d4fdb90a600cc6324fd3862214ac1ce4fcb807a20127e1cc51119203827ddc31b048105ee122817b11293ece6b884811436284c17e4fab9b8220127d1c763012203840a483b905f93e6e4c08901114a26a27c9c1831bb13e2e07285b104f13e0e0d582449ef727043c14f739b320e327b5c25319093d8e5ca8f5b849633027a9c8c519b93d2e60a889a9e8711145dc4f3b908212f44c04f338b4a0d72795c5451416286c4e54f23844a1c0c78dc39112713c4e09283729e17087428d4f0385ea226a77dcd651c853bce5f28a5d10b11dce3bd87730c7633142894eeb870a3b8e2cd8d68968714d45058b429db7152c1724ed3895621b2765c5a507f5324e6498c2b1b46114a761c0c906e53aee20889ed13a9392e625899918122604524852511da392c5044eb38b060bac0454eab888a35a403d85829d470e445144e9b861211c4591496b96aa11146b48a69128601cc07189410b0617641008b8515f2284420480ad12d625144554e9384e22434745c2db18e53a0e5c282389ce7038c1524b33848a17444e68b0d0846128c04980e30b7635a449a835d0016211403a8d2511b22cca735c31d15aa27d44b480791cd6394c298891b178616946a88a69050a024c0398593126a2fcc03a88d904ca06ea735c9851ca63594298850b1236258c4c18e6b1ce6211454c8453169a019444d8e7b84ea2e14172854b047139ce6b48d5114d2398c0398d7300f939ae11881f50a0212ac73180e318a601f2731c09300860cce0ae81510665396e142855b03a917ae2f583849ca726142654b338172136c59984529c9700940224e43984238ee17181d49c6700e45058a131436274a715cc5d1155388e44c80229c3731842ca4cab84ba32aa181c9851c0630045a68879023205ac1b98b6b04ba0c0a709c96905490c0e4c2834102323764251816b08260e146608c7300ca0b8411e8e0b09da22841814e0b91320dca701cbcb08b11a0e1f685190d0537ee5a682cd08b137ae2f285e88b7724b42dd4333866637aa6f9c9851949140e2818bac9bd701d41648bac9bc726144924ddb9b760c926e9c4a90b420d726e5c27519b9370e43c8d691b77108c1a04d239222348a6d9c3ed0b1536ae3ad8db09b470b346cc8ca49a4735e41d048d398c609126c9c3251bb2060c1ce85790232024c679816b0682128c2118db116d6366c6c985c509d232946b48d7b11a604c460d8d229b270c941a084a31b26240e4c28d7a9b270c9408c8d9b02d62dac6ec8183073a15e40498d8319e60d042118abb1b262cac4818d19157201f416e8d290a35364e19281191b26366e46283729b270c9408c816b16d637640c1839d0af2024c6798d8b983618aa6c1c075059201826bdc9bd180208e26b5c3250232024c2d28935118a01e46ec8183073a15e4679894901c605ac1a084a308462dac48d8bc3137a300411c85c51ad533ce12e8cf2962732344f84b33969a08e26b5c0930b4a1e2c6b58d1b059207b44448b8d002a350c5a8893a98c735341928119012605ac1a08423095606b46318b3304ba31aa599c1190126018449a82c91666323466d4c6b96d605746358b131ae7323424283089ad716943c5807912d224d468d82c904ba23146b1c07d1306246a691cd230c55356e6aa83a09aa705744494d4b920628926a1c07d11b63462629cc8d090a314c68d4d3384ba34ca4adc95b06e60e74122857916d6306c69dc25d02ba2264699c90302f2224a4adc469064a04646958373023205ac1a084ab12b632342428c6b0611256e0ae889900fa224c4ad88649a570c946ec841318e5348e6868302966704640b58341095628444e08b329a3732342f685949a2726844ec82029a172244291837d0051) (q (ReplayFast.packedGroup 6 0x43ec1d981c9080222141518c65109a024450a829d164232c422c85f30bb15d8e26097629aa72c8402a8cc1252601a4258853109461d6c22c8d5307b55d8e4088b5521d5084e09a8b850732054a8b5c399130a45ac06d5443a886006a901c45d140a480a1d9c49d04260ecabadd2ab026945ee526833d15120cec13a820d1b7a010c2ad870b22f557ae03995eaaea703247b183daae9735943fd574381f21f4ab9dc33d2d155a0eb418db8aba723641068ab92ba55cce526960312ea490ab95c97100895c8e2e080490b455c6e875801b08160a7446c80fd0b8212ac25d8c652bb6482ab89ccb10912072422e833d042a2c84b8983c1043a089450a845922562ce2b89c33d2e173d6c054570388ba43eab7dcb59091222141518c65142a0a7466080690956128c2ec862308b15bce22e9203867a43eab1dc49d039258ec8858b2116b2480c1c2560380e6014c131960316615b4e60e96d2add70a741c285f32805102e2058894abb70f94aed56e3893a13e2971c33d07864b8ab6dc93118095b4e0908a590b455b2e41e8059145543ae875801aad87120452256bb966a122ab59cbc5040516ae60685aaacf722f4b3d5663997a598a72dce5b1ad15aae44285a8ad471bec660569b93ba27cab49ca110b29510ea2180fcad1733040b994caad0705cc66054dba9b62b72b3dc259145559ce4188a2aacd735c45225023a046414ab31c4151455596e4ee88c90405594e5ac8a6d07c1592e27c8a6d0201590e2008a6d16b9054e9718153104558ee0e48214ac6731b42ca49239052248ab15c43303e21274050562387c22814544561b849a15e41a656139bba3192b05c375073957ae2b295eaac072e14a018471110157ee5908384abe7284449a55eb93e228640a5550b800a542aaf1cc61033a0a92aedc45d178222ca7f9c8d91fe5574e0218c5903c62fb41164c8398c2320aaddc4912b75572e25480e90295570e68e8d2d08b156ee1f68224ab672b0463255ab925a3252ad1cb7d1662566e1348f32ab270df46dc558b90f20d0425d845d039211eaac1d54b099155ee4ac8d250be155ce5c286b2aad700f43298cb50be1558e6b88afcaab7504c67c555399f2552e22e8a2d2a870d0425d9492aa772e741885533987a16940498472aa57087444281c12a4725748a1551b969a0b92a89c1311929352e6a58954aa170d541e0550399f253ee10e878aa9e7211459654eb90f2376420981d49a5733e46958190a9c72e1493185d2a9b710ec66054d384c62b4aa65c37d042236e23a5c5ad1092151457e8a4d17ea378c28080e30e960ba2a61c93d0fe552ee2d28bac8d67014c13186b2a967261422c4d5b8956098c6ad89f08d67293435954ab89e20852a51c11517da2792a4dc5630231524e24483c0a917024c0b584faa90717141c2547b90f2446c6ec54738912117422c82c3078151ae8c98c3d1d362e1436993e29d372e141cc85c5070a2e9403982631d364acaa31ca1528a5516e2649453970a122493188e89e3714d450a8dd506822524251826315a6512c2a280f91e35512e5c28384a887108c64a543b90f20d04255856aa867281491940b38b4a02caa15c56b08c1508e8c988790682128c14e8a15030a14d45c28123070a00f42e293e28ad72e142b5540ba81633e2a0dcdc5194202942a283912646502c67c893110324dec01c80f91aca4a4aa09c33d21a5502e102829d10f20d042559403970a0d2a9fdc205053a11749fd80e1109a32c40e4848902b717640ad8a94a7f728545908b85069617cc1c253f381c220d44264beb90f22fac1c253eb8392204a8f1d1e319f14f8e49c83910a894f6e1c893231aca03e424481d5083611629e9c341023212ec0b58482a3c7478c2448a150946116407c893907224ccc2a253cb9b9a070424e93c3871a01a425884bb0eb62a546aa8352a7770cf466053b38d4633729d5c29914894e8e1c684b10eb6490a9cdc879170a0d044a493938956098c0c08d550be14e2e0e4838ca7071a4c112537b82c2282c5098a1b13d54dce1be8310a6d73594094536387ea2b14101535b86e604629a9c8390a52284a2a1cc850a8637629a5d13b0b29198e3318804a68717644f8891107e14cee4588bb50a8216d414a803123454cce24491caa657120465e8234a3e747cc61453239272286c5098a0b13f54c6e98d8a3d01aa2d0298dc4e106ea13f2989c81122a54c2e9858bb904220562985c9ed095a02d2981c32d0452024297dc57b173221a2979c39517120602975cb0111ca3372971ca4d07b94b6e83d85d884b72c0412d52d38bda3234271c4e30be14b2e0ce8b5113e14b0e50888f509d54aee54a910305c94ace039805322e54aae13a833d198200b425882630ab61d6c8bdd17b05c94a8e5c28180a5372c043e15293867a4a2e3358cc0a507107400e8d28a4f70cf4660802d0496014c0718b6d1662002c1ae8dd3126a2b7408e8a4d033a09945f681bb18ba0494455527395220b92935cd1d1529498e24482751db5496e47482c90781494e5c2845d0956128c25d834b030223a454a83c1191a06742668d230615492e895811885f7261417d524384ea0d4a91dc41d069a019429884ed056a2eca919c48903a53eae1088faaa45729047d952238722322a90dc21d0449484e6b88c04a41708741e05203942a0a8a8fdccf50b7a) (ReplayFast.packedGroup 6 0x1524e0d582b84fa558cc1585a8b837566c1655c138ad268eae05c09302d666ac484838cb3672214cd996aab80736e444c8934af872b14be15bfb8ce6372adf9c12526b5678e3d1844d33c56fae9ad8368a977024c0218075294652ea0f5c1eb26856f8ec4d81b0b7b726145515bd38b820e1411c818102a235cc2b0991b00f96f2e5aa8b1ab72732c4dc949338a9a0b844995bc38b8208e40a88384b76728b44a480e3023205acdd95bbb945a2524071811902d62d54dd9c03b19816eae65884f108226e8e5aa80bab7370c84d958cb109e210445aa9b9387c61762dc5c12926d60dd46515b83842a27844dd5b7b85326cac42689e136c56dce1908299012221e40e4949ab6d7207467083b91baa04646ec816b08260e340e4821536b65d2c0945b6399c20cb44dd5b5b862a31444dd5b5391f22602d95db2b01215a0e19e837d2d056d2e5d882291375292ea098d448ea720743a984110bf62d545255b43903a0cd424e87cb19623e8a845d08b06696cce5fa9b32b67714a4d99d9f302516cae14c941310396c8e1a885791e65566e126959ab6370b346cc8c94ac273444b094b13962623a2c39c41d30e54b0e6ae92c2b62737348615b0b8bf22a72d81c00b1a4a3ccad7dcdd51bb2104c08c8093074622641a65af3a87623f2c19c8b3028a10f4c19492385c2248a9add35b06496baed218368b497692c1b4598b867a662a301c81d0c061442961c603093a4b0ac15d82b06196b8e684895d0a216b6e021816b024a0dae1b58ce4b5a7045462c55638722558ad65cb0119816b0e4b484ed06ba09a41a65abb982a288444d83f1254534ce23c8b61117234ccd59c96909da36e2cd9d62b33656aae47a823d26856a8e4b48db89ce727b47394f9b923212f47cd4e7396aa1114642913b1ce56a6e456878b148602cc10e983b06216a4eb15838cb5172a246b8830d1bb2104c5fa87fab50769cc1405863a716618a5cdc1c9173569ee1d58b650a4a2ed2d39c58d084169ae0508d4d1945698e5448bf52005696e2d4962b061a02846588dd51a7a002434d8340b4a716a4b15830d014232c460691b2a00727b4801569b85120c5462889f32d362ed45688bc507f9692e14c9a43a82626d2cb1c9b50b4a658ad1dcac90051520e49e94828bb723d42dd8a990b82176ad19d023014168ae0b58a82b4470df41a68a8b34370ad444d5a139a720b92d05cce134070cb44f959c3824a0224ced54c3a98622b2cfdc33d066a1694cfd99c319d9200e15688ad157a29945848803136967ee500975a9007130440159f381f24a4acf5c1250b4a11cc2aa86eb25363372cf1cb551611676e3f98a15044a0ba44258ce91371674e95589b4b39733b42d299c3824a1f0acddd29313693b2e1088ecab3670da40508d4d1bb566ae7118ca2b34716042b48060b337119454c8dc29d07261474157b3970a2934bd9599382d6010c0b1c1631981662e6ae9092b3070c5462889d2b2f72704cb9ccb52d4565ae4dd9963824a0cf43e1595b9baa080aca9cb8513b5652e2d28472b28711ac4f9593b832a2d540815933945a04640b58d41195a142495d89f2b2574ccc28c5923b1c6080ac8dc1252be5644e101990b824a3daac81ca6d31570a0cc5558fb9a2216f44f998f388d6278ac75c85d188229349d958e3824a522e642948b0231636e6ea94d31291634e1be8f13005604940fa889d005200440ea52bb940a4aea70dc8d91c35632e1be9002b187504c10158bb8a325dae1be8f132ed562ce9558c40b1573dec2f44503a82631021d5c28d10d504ce0998c10a5770eac95d4f6b9ed6155482d8502af270b44bc948b380a20ce40a2587b858a61ea879c42d21e54f4e5a1829308ba12745aa887906824f4c25584bb07ca2f041a585d9228617042cc8c8911655b8e24080f9043a175449e9472af971fec9915893843a606a96dc2fd2295604e3959813115a0da467698430269604e22e981311c211b41b2887916aa4b6ac09c45d170a06040b680730b26252443c85d530263642309c87908ba0a6c5c2834116aa184ac51d8a3109a2c84c4997cb2dc6538c1b4984319d9628e0e49893b126626ea4d8878b1270da49d188e0b117052417e884cb10730346ed587b907a30a2c39c3e5043561ae36d8d4485570aac51652bb89124aec47a8232b0c729240f2804517023134c2dc515084139ce7398948b0a72d34474584b84122a2ac21c03d273560ee50a8c7aad570fb4b554f9b930200c47cd55fb942a57eac19c87d153a36240785023970a29341cc9022b05730342495023a04623d4bd9c5a303022c04bd9582387b201444dc581b88ba524ac09c93d01f20e12c05c549112924ce6248932b00701740a88028aff720c4bf9c95110f95fae4c28ddb9bb63292b4dc8c92d355f8e64c8a6d03f15f6eb398234afa7291461484812ce55f2e09a849d03f15b8eb7188acaf870c540e657bb94f229b41ac50238732408c6aa85a28bb7176c53457b39da60e82bd5c0691ab600b2b39c3052ce54b4e4e892d2af473074b91579b856a0e12bc9cbc107810baea0182eb1f955e2e2da81e509321484515578387322614552819514720cf48958d5103ea08346b48c7300362fd404c82ad180a0882bbdc1ad1581422e10e849d067a11748455773893a4e8abb5c9cd1b7117ce24481951b6a28c4a09833d08ba)))) (q (q (ReplayFast.packedGroup 5 0x1b6e1f486db12f1786ea0985d533d603b2ef5c80100da1694ef55e1386ea3b2af05c2ad1fe5298e2d28add0aaa0b6cba54efb923a724ae79c32d19c2080a1e9c40103920dd41e9485b90b652ac27a89ed39e6364406a80f91df573ce5319cf2bc0709040455dfb88022b744c880e33be6022c27a5df3a9560c546c883751aca0caaef5ca5505620d6c4005de394ba0892eedca4500321faaee9c78b07d1772edc9914aa4271e8c156921305f9770e554960abb770ae4ed9c8a100c976ae69c9992a9d753ac5ae840109ea03b4b219da3884a2d546215d9b85f653aaec9d19326460becc41ca6d3105762e5518b5cbb070324ea98cdd16021ecc8f55c43843a2214e2181f0baf70874e519142bae71204eb5c46b23256c4ed899d63858a28aaeadc85d193243cc17d94e2baa7728c1c65d4ba4863262ea1c44538b574ee0ea8b6900c96b4e5f69ad2b6a7246425e9b52ba670acc40e5d2b843a0d2451d8a2d170a07241a084ab094657ee2e58cb12bf5748e52488f504aa176453e81d0ba3712749194e03844a12242828a1501f2380ae89d4530691186e40e80b50c362ee2e85c81d0c3602d2b75c505021203e4b758c649f7702d45dc85a51f76022ae81c0b5177235941bd5cfb969202f41c65cf392322e42d71c5bd1a11330e00582410126330a22dc45b35c5088e0648dcb04462a0ad71c21d110a6b8c22a5ceb869213142c98e82b8b729b4e2d5ce3a08604cae6dc41d07ca074a6f5cc85023205ac06e8deaabf70ba4afd8214b897712c1a45cd397da0454539528391ea4a0c2f44dbb808236ec684473390620c147198481197a1ccc09685b4b99717e41c88505142a3194d8588b102d233f407c804504aa0032e61cc1b3975388e711912b13f223d42ec89f118aa26242188875029972ee2d28595001636540995cb3843a2214e219c7ab957321408c804307b536ee2828c0d1b75182e5da860b2335728e0d6962ab5476c8cd515c9b8722458a2d5c33d14da16aa7a1c3991e850d6e4f68b55147a0d6ae49d74b332607d2c05c4353015722e07a89510bc5058e054824b098a1d6c0b15c8390ba61ea491caf1124571eea098510b8e7504c05a4dbb8a2214146428a6d0b8a36ea155c2ab074521ee00c887ab8d73214d158118b8c7504c2ea55b3835a56cae2dc4252365072e0e5804ab8a7050416a8a28b89728541c885b32895710e24e914296272be425584a3162570ee1f68c64b8670a54531890115c226a2e15c3ad1a51708e6e68433313556ae54c95aab8372d546428341023212ac0b583e31635678ecf189b4b6072fd46b8830d001253aa3cdc8950b223ccc3cd9b03164a) (ReplayFast.packedGroup 4 0x306c6cd9cbaaa272114a895ee38a160af46248d9d127626546e1553b997254ead91d0230361566eacd9b230a857b6e4628dcabda715841c25ecba0460d92be9d7d3197a598cb398712b937726c6c857ab949a0cf4bd58cc095f706c419e8c7d2ea62bf2245c1bd09157a4e10e9e93068a28a2475cc252ec6169446c9493143a02a4475824b18362bea819cd91206623827e1ca311f855ace43e88b12f865acaab9c33d06fa03e494550339aca03e4526957320655ecebd981b0bd871174244816329255f6e4b08a412fb519ae335838cbd77724c6c85eb3873635127e1cfc326c57aae2358b5cbd471e0c5f68934bd371174bc95693945a2d541a089490956038cb498b1abd2708742da5d63885a758af45c98513c5492e43c8341095627c447a924abd074aac4ed42cb8b420b2ae4dcc09393579eef318202bce71414a098d90ac670994b1956b38a4a5acaf35c4c12565798e43c81193cb71224cc95c938912724abd9c45d2f65794e2ea97431b21792ea0982209d973b2cf255debbbd60e4417480f3853a03cc1f480fb12f103ce19e81952616792c2d280f2bc9713e48518158bb8713e41fc9dc30a36273298dd31b12f22d6469e8250bc87278417e5e3b81f217542209292bc67247450a82ad08b219ec00d5e2ba8260622f11d41301d9)) (q (ReplayFast.packedGroup 2 0x558cf7583bcbac735c411a81e51332758af99c445192a3544534816b00e6339447a9bcabe5726146399d3b1c164d6c8099992855723141555f2380ca07741725f1ba5c62d12f89d72b11057c2e5c28eaabe070f844c29d3ab4273554d095efbaca60e32f79c8e506e5404e60d9012bdd731f45425cbb82d6) (q (ReplayFast.packedGroup 1 0x34462c5f3b95ca6c2af69c5930ab6306c2e08c733da6352ab95d72b1a25722e2b09c8b1b213c0e5c28f02bdd7590c551578bafb65e2a43dd66310f6) (ReplayFast.packedGroup 0 0x2c6732d4b195f439a72)))))
set_option maxRecDepth 524288 in
private def commonOut : List (Nat × Nat) := [(2305,5838905369),(237,0xff070827c12c08e),(3237,0xbe01fc0fa071),(2501,2785429),(1781,66524010438675),(357,0x3801bc0cc05a027013008402e),(69,0x17e03f81f40c201f),(1637,0x30803d01d00d005801c),(2457,68727597834293),(217,0x6a02d013809804201d00b8058022),(53,56631157776406),(173,0x7c035019009002c014),(3809,0x7f027012007e03e81c40c203c),(3025,47834259144711),(3397,0x2f20f106882d00c0034),(2441,0x7f03e81e40ae01f),(729,0xd60480158032009),(341,69827377963085),(2125,0x1de0de05f02bc13e096),(1877,0xfe026010007c032008),(1421,0x13601f00c803e019),(2065,6912925721),(3045,0x2900da0670330120050),(2385,0x9b019c064016),(13,0xab01780ae016),(2933,0x1ac0bb05c027412006702b00d4060026),(2649,0x9400c0048019),(477,3375186),(709,0xfc05e82d40f801c),(17,0xbe05500fa06c),(1141,0x31807f03e815c07803b01a80c8038017),(3413,0x4d822c05602980f803c018),(1509,2433145),(1261,0xe60490218108066),(3961,27985322061),(1857,0x94019c048019),(2581,0x26c0eb04f019c07c019),(3229,0x1ae09904b82100fe03f),(1613,0xd681840a0020),(2085,20804255779),(3469,0x8c006402c005),(2221,0xfd07083601a00cd),(3077,0x156030816c0ae016),(721,0xae05202300c804c016),(1593,22012362777),(1493,0x2bc15403f01bc0be0560108078032009),(393,0x1fa0ea05e82d415c0a2),(2661,0x16003f81c40c2057),(1229,80273342496835),(3481,0xfc06882400f8057),(449,3514711),(1009,0x8e01a809c04c02100f005c02200f8074028011),(2033,0xab01780ae01f),(1821,23690084360),(2369,0x55027803d01d00cc058005),(3385,0xfc070037419e0cc),(1133,0x30a06a01d00b8058022),(3525,0x1f809003e01e40c201d),(1801,0x2fc07f03d018409e03e),(2377,5839126536),(253,3416373),(893,22885007458),(3641,0x7f03580fc079),(2057,0xaa01f00e006d0270130084025),(3701,0x26a0e606b0158048019),(2633,0x9a00f006a032),(333,0xd704c825c10801e),(3457,0x3c41c20d105a01e4068019),(2721,0xbc80f006a032),(921,0x3c41c20df06b02f017209f04e8268132056),(1689,0x5801fa0f105a01fc0da06102d013006802c),(2337,23891599413),(2225,0x1a00cd0580274122088),(1545,0x16003f81840b6020),(189,0xc205e02b8148040016),(1909,0x60026010006402c008),(1757,0x1ac09804801e40ac01d),(761,0x3f41f00b804c81840ae035),(433,0x332042011004800c004),(2989,0x7302d00ae034),(2193,0x570290118032008),(377,0xfe07a02f00f8064026),(3713,0x3f81ac09e03e81840ac011),(2613,0x3f01d60da067033016209803f819c0ae030),(1621,2916459),(3941,0xfe07301f80ae019),(1181,0x1a103d01880a4032),(2089,0x15602b814808c019),(821,5368872968),(2805,0x19d0310148076026),(973,0xbf055819a07f03e81e40e006a02f015c084016),(2189,28790276121),(3453,0x7f03e81e409a046),(2449,0xda0670330120010),(1685,0x7c03ac130050),(2561,0x9b019c07c035),(3357,0x17003881b00a002d),(153,0x6a030017c0b4056027013008401e),(3249,0x1ac0b403f81f40e2034),(1777,0xa4014008c019),(193,3514721),(565,434201),(1265,0x980490218108018),(349,0x9a00f006a024),(741,0x9b00d404c016),(2829,22012485711),(3785,0x36819c0cc04c02400f201d),(3529,0xaa04d812e03e),(3957,0x3e013809803c0080032008),(3029,56630687809574),(3121,0x15407e03641780b004e8244118088),(2161,22884966467),(561,434196),(3649,0xfd07c83841b60d7),(1761,0x79010006402c008),(2173,45083533918228),(2113,0xf907083781b8099),(381,10201726985),(3089,0x7f02fc15a09e),(3165,0xfc05181c40c205e),(985,22818234450),(2773,0x8c0064028007),(3745,66522534092825),(3449,0x1cc0a303c80f803e019),(2469,0x2fc07f03c81b807c016),(2513,6912647188),(3537,0x2fc13603f817803e016),(25,0xff07502fc1580a2),(2229,5838675988),(429,0x7f03d018403e01d),(2545,0x7582c40e0010),(3425,0x2fc14803f81e80c204f),(1589,0x17c0aa04d823007d03681a80680310110084038019),(1113,0x7802ec162090),(269,0x5201a80c8048014),(937,0x1fc0fc06b02780fe07c),(1217,3350833),(997,51682885156884),(1021,22012362769),(3493,0x1f80b504c825410c07c),(3401,0xaa02d0138098),(2533,0x1fa0eb070837406a024),(1269,0xe00490218108060),(3953,0x1a10c601fc0f206a03101800a404e026010804e01e00e0064020008),(2841,0x17e03f81c40c602f),(3585,0x5f02c007d03d01840bc04d),(1605,0x7f82f016009f),(3097,0xf006f036817c0b1056027c138090),(1285,0xea06d0338198093),(3541,0x17e09b03f01ae09904b81fc0f805e),(3153,0x1fc0f807803981b00b805a0270132016),(3337,23891173421),(2177,2924853),(2265,0x79010006402c014),(1645,0xbe01f40d803401700b004401c),(573,0x9a00d4064014),(949,0x5f02e015e0a7),(625,0x2cc136037019c07c026),(73,3416445),(697,2793753),(2465,0x9b04580ac03e0190078030012),(1049,0x1d40b805802b014409f),(361,0xbf81780ae016),(3789,83572548378704),(5,0x17e03f81f40bc03e),(3013,0x1f00f107083701780ad04f8274128078),(209,3318039),(1193,3547409),(441,3416172),(2969,0x7f033815c0a4035),(2713,0x1a107e03ac0fe071),(641,14362632313),(1501,0xcc05800e206a0308168084020),(661,3023201),(2041,0xbf01fc0bc03b),(21,8389533732),(1969,2924626),(2433,0x1b00d705c02d4132093),(3857,0x7f03e00fc057),(633,0x7d03d01b00a4014),(981,0x1b80bc05d827c13a094),(989,0xfa07a03881b00a0030),(125,0x7f03e815c07801f),(917,0xf107083601ae0cf),(2557,0x7583981b00bf05c02c4132035),(2857,0xe004e02600c0015),(1953,0x6b0278032017),(493,23891640373),(3441,0xf906b02e40ac018),(3465,0x1fa0f807883841ae0ce0660274122078),(1809,0xd085f02a813608801f40da05f02680f803e011),(1745,0x8c0080032005),(1005,0xed07083701b00cd),(3557,0x13603f80c803e019),(2885,0x7f03881840ae052),(617,0x7d01e00d4064014),(1785,0x8c0080032014),(3065,0x1bc0cf05f027c12c091),(3577,8389599345),(749,45631880241159),(1949,0x1e20d0057827c12208c),(945,0xd805c026412c085),(1097,0x2d807c03801b409802c),(2541,0x78836819c0cc058818406a030),(3829,0x1fc0e005c027813809103e81c00ae03c),(3041,0x1b009d04c8258122085),(2269,0xb3019c0ae023),(3345,0x52028c07103301840ac04e),(1437,0x2fc13603f817803e019),(1089,11544076420),(1933,0xfe07582c40f2067),(469,0x73034418e086),(1121,0x312042011004800c004),(1837,0x50010006402c008),(2425,0x9b015c04c013),(1701,0x7003501800b40510270130084010),(3873,90719374090374),(3749,0x164073026006a018),(2777,0xf805f02f0130035),(529,3547417),(2973,69826572460119),(2673,6912647176),(2345,0x6c42cc06a03381880840350160090044004),(1457,19864616995),(585,0x118010006402c011),(1881,0xfe07d030809803e019),(3117,0xfc070037419809b),(813,0xd404e026010805c02c011007c03a01b),(2709,0x2680fd07582f406a019),(653,27985420348),(3437,0xd081f40e2014),(1385,0xb301fc0e2067),(1489,0x2a813601f0084032009),(93,0x2fc13603f817807c016),(1201,3252551),(117,3137917),(2593,0xbc05700c8058028008),(1313,0x1e00e605a01fc0de034),(777,0xd704c825c10807f03c819c06a016),(3605,0x32803d01d00d005801c),(3349,27984633881),(689,3416084),(1117,0x32a042011004800c004),(3793,0x7f00f8074032014),(1321,0x7903881b0060011),(2489,0x17003881b80c2030),(521,3514697),(2801,0x17e03f817807a03b),(2141,3407993),(545,22818021396),(1633,0xfe07d038817807c03c),(2017,0x1f00e006b02e013e09d04c8254122078),(97,0x15703f817807c016),(3581,25569362023),(3205,68727597834300),(1529,0x19909b04a00d404201f00c0044019),(1357,2301972),(3917,0x9a01f406a02d),(49,0xce05e02b811804c016),(109,22817726484),(201,0x9a00d4048014),(2937,5838905364),(9,0x17e03f81f40bc01f),(1753,0x5e82d40f801c),(2129,0x6102b814803e01d),(2389,843863),(3317,8523849841),(3233,0xb40490218108019),(3281,0x17c03e81c405a01d),(2909,0x1fe0de05d827c13a096),(3821,0x3c41c20d806803341700af),(3245,0x17807c024810c084),(1221,0xcf051024810c084),(1549,2785371),(2217,0x7f03e81e40bc01f),(2913,0xf107083701b00cd),(3329,0x35c16809904b8218108034),(3373,0x5a027013009704801e406801f),(3105,0x7f03c81c40ce016),(2145,0xf107083781b8091),(473,0x5201a80c804801d),(769,0x1f80d604e015806a032),(909,0xe106c035c1a009f),(2793,0xc2055c0fe07c01f80d404801c),(1169,0x6840fa05e02d80fc04201f),(1233,0xc7051024810c084),(1329,0x7f03e8184078011),(1965,3514450),(977,0x7f03e81e40bc03e),(37,0x9a00f006a019),(1845,0x1f007f03e81e00e006102f8158040019),(649,0xea05e82d415c0a2),(2717,0x17003f81c409e030),(3213,0xbe01f40e2033),(2185,1884227),(1353,0x7e03e016a07103080c4042019),(1561,0x17e09b04a00fe07103501840a204201f00c0044019),(3937,491573),(2965,0x1f00d705e029413e09d04d025c128078),(1373,0x2a81180350138098042011008003a019),(665,0xe206c0308140060020),(2037,0xd805c0264128087),(3717,0x7f03f01ac06102b00d404c01f),(2241,0x7f035016809c04c02100fc058022),(2517,0xe106e035c1a0099),(2249,0xda0670330130018),(3429,2785379),(3613,0x7e82f81700b5),(3545,69827109306430),(1041,0xb3019c0ae026),(29,0x17e03f81780a603e),(2149,0x1c20cf05f02bc13e096),(2133,3375225),(3645,0x6b02700f201c),(1109,0x2dc070037819809c02e),(2809,0xbe01f40d8033),(1101,0x28c06602b013808e006),(2669,68727664689212),(1749,68727597834338),(1677,0x17e03f81e806202f),(105,0x9b00f806a016),(309,2941285),(1725,19864510472),(1477,0x1a90ce84600fe07103501840a004201f00c004a02200c8050010006),(3929,0xfc07c01e00e2035),(1469,0xaa014803a019),(3769,0x3c41c20da0688338130035),(3889,991285),(2577,0x3ac1b40ce06602fc16209f04c01f40f2067),(3177,8389533793),(1281,0x9c049021810801c),(1441,0xfe06d033819807e),(765,0xfc04f01f00ae017),(3653,0x3e01e20d006782b413e09d03c0144062021),(465,0xbe01fc0fa06c),(1553,0x2c015408c01c40d40610210088040019),(321,2793593),(1713,0xe006a02d013809804201880b8058010),(865,0x1c40dc06c0338188060026),(229,66524480446489),(3253,0x3f012408604201e80e2057),(2273,2916387),(45,2810185),(3021,0x9400c004c007),(1533,0x9b00f802c013),(953,0x1d40b805a828813e091),(3365,0x1f00e106c82d0132034),(1381,0x31a042011006402e004),(1585,0x2d40fa07903080c4042019),(501,12752126013),(369,2892105),(1901,19932135460),(3865,0x1be0b1052815c02c008),(2725,8120664117),(157,3367265),(1673,0x1f00d704f825c108078),(3377,0x3801a20b403f81e406801f),(601,0x9a00d4048019),(497,2785331),(1257,0xd60490218108056),(3133,0xfd070836c1b00d7),(3609,0x5f82c015e0ac04e0244110084),(2573,0x7583981b20bf05882640e0035),(2297,0x7083701b00cf),(2849,0xf804e02600f0015),(2329,8120606740),(2325,0x1e20ea07083681a2089),(2753,0x7582d00f203c),(2453,0xf1070837819a09d),(3665,85772107948053),(1377,0xea05d02c4144091),(1361,17593863929864),(1869,0xfe06702b80c0032011),(2645,0x1ae0b804f8264128088),(1165,0x33006a02d0138098042),(3321,5839126545),(2197,3416146),(2697,0x8c0064026008),(3201,0x7d03c80f003a019),(121,0x7f038017e09e04e01f40ae03c),(2605,0x7582d00ce030),(2437,0xfe06b02780c205f),(3813,0x15409b0360138099049022010803e),(1873,0x7882f8178091),(2333,0x1540a401a80c204602100d4044015),(1301,0xf806d0338198078),(1029,0xb301b80ce026),(537,98966515687445),(1241,0xdb051024810c084),(1001,0xa401c4022008),(2357,0x2680350190090012005),(1053,3449191),(3949,0xb201f40ce04d),(3705,0x1f00d704c825c108078),(861,3432817),(245,0xcc84d80ac03e0190078030012),(3497,0x1ba0d006682bc13e091),(453,2810167),(2693,0x13403e80ec06a024),(3565,2147688468),(3037,89620667891733),(837,27649523732),(2049,0x7f03c81840a001f),(2505,0x36219d037019c04c016),(3533,0x55026c0fc06b82e013209403f81f00f2060),(3757,0x7c83981c20d7067826006a018),(2781,0x7e82d4160099),(2789,0xce81ac0a4032),(3301,0x1e00b403f81f40a4034),(1665,0xbe01f407601d),(913,0xb3019c0c4046),(1397,0x35a15409404600e206a030814408403f0180088042019),(1669,0x17d03881b00c2030),(2749,0x166033818807e02f),(3185,68727597834260),(3293,0xd605a0140068008),(2005,0x1fc0e2067030815c0a403e),(2165,0x5e02b80f8064016),(2953,0x17009902b80d402e015),(3521,0xfc05c029413209604a024810c07c),(2405,0x9b00f4076026),(3473,0xf806b01e00ce019),(277,23958536212),(1033,8120885268),(3461,0x1bc0be05d827c13a08e),(3593,0x17003e81c40a002d),(3725,8120606749),(2477,991340),(2445,0xe004f0270120021),(785,0xb804c805c02a009),(1481,0x11803881b40d405a027010804a02200c8050010006),(773,0x6f036817e09f04e025812a08e),(1293,0xea06d0338198087),(3141,0xd805c02d0138099049024010c084),(2201,2547833),(265,0x1cc0b402b8148068019),(2213,0x36013809904b0248110084),(3277,66522601168903),(2281,0x26c0d60190098046019),(2977,22012633105),(2253,0xda05f8270136092),(3921,0x17c03e81e80f202d),(1025,0xe106f82d00fc034),(4001,23891681325),(1861,28253487129),(1177,0x1a404d81fc0bc05b),(1993,3088737),(3901,0xf80490218108035),(2769,0x5f82ac07f03e815c0a404f),(3753,0xaa0270130035),(2905,0x1f00de06c02f813e09d04c8258122078),(1465,0x4a023006a02100fc0740300170088032008),(249,0x1d40bf05d02c414a0a2),(3885,3416117),(725,0x5700e806402c011),(1929,27985420401),(809,0x2fc07f03d01c40ce05e),(1937,0x1e20bc05c028813e010),(1197,0x1a10b005500f80790380184062019),(101,0x15602f015c066016),(1565,0x7f83e01780b003c0184042019),(1813,0x330070037819809c02e),(1409,0x5840fe071035018408403101700b0044019),(345,0xbe01f40e203c),(1341,0x35014c09c04c021008800c004),(2729,0x7c03ac078035),(3017,0x13403e80d406402d),(2109,3088695),(1913,0xf107502e81620a2),(2053,0x79030815c0a001f),(753,0x1a00b0056827412208e),(3869,0xf807801e00ae011),(1537,0x9b00f8032013),(805,0x1fe0ea05e02e0144091),(2257,0x1d40bf05e82b81580a2),(1317,0x7e03e00f8057),(65,0x3e01a8080032016),(657,3481969),(2029,0x1fe0f107502e016a0a2),(177,2531364),(1825,0x6102f0140040008),(3169,0xf80490218108057),(829,2810153),(1497,0xaa01a809c04c021008800c004),(2285,29059645475),(3477,0x7e038417009904b02500f8079),(3353,0xb404c019c0ae034),(2929,0x7c03841a20cd05e81e006a011),(2941,0x1fa0e005c02640c005201a80c8038015),(2157,24025817155),(2341,8120680486),(1345,22817251353),(1513,0x2c011803881a80c205a0210088040019),(3569,0x7c03580ac014),(2637,3088404),(717,2433305),(849,23958437896),(549,0x9a81f4078014),(437,0xb205500d8014),(1157,0x32206a02d0138098042),(965,69827377963068),(1429,0x160030816c04001f),(637,0x17c0aa01f40d8014),(3965,0x1540700270130060),(3625,0x5f02d415a091),(1277,0x920480218108010),(313,0x17e03f81840b603e),(877,0x1fc0e004f01f40c0057),(2137,2031683),(2349,0x4d025003501900b404c024),(1793,0x3581780b804801e40ac035),(413,0x2ac07f030815c0a4046),(897,0x1e20ea05e02e014409f),(933,0x1d60b805801fc0fa07003381780ae019),(2757,10000212021),(3313,0xe106f82d00fe07d03c81780ac034),(1733,0x15403f01a80be056027013008401e),(685,3481929),(1773,0x790100064028008),(2365,0xfe07d03d01780ae022),(3893,0x19d02f015c04c01f),(1989,0x7e03801ba09c),(3761,0x1f00f107083701ae0bc04e8250122078),(3265,0x1ac0990490244112056),(2093,2924665),(489,0x1f009c04a81e00c2011),(2397,22817447961),(2153,991314),(2705,0x13401e00d403a019),(1505,0x3321180210088040019),(1061,0xfc05e82d015e09c),(149,2810197),(2381,68727664902243),(1017,0xfe07d03881b00a0030),(325,0xd805a8274132088),(577,0x15409a00d4048014),(2009,0x3c41d40e106d034419c089),(3833,0xf806b82e013e09904a02140fa07a03c018407801d),(1349,0xa401c40c2008),(2589,0x7903380f803e019),(2417,6912925718),(1085,0x3f01f00f107083741a00b00560274122078),(2473,0x1d40e106d0344122085),(801,0xaa015c03a019),(3817,0x1fc0e003e81e40c003c),(353,2531625),(869,0xfe07d03881a80ce0570230108060022),(2981,22012502033),(3693,8120606725),(1225,80273342496875),(605,3547445),(3421,0x66031013602b013808e03200f0060024006),(1681,0x166033818802e007),(681,0x7f01a808003e019),(481,2809938),(3389,0x3981bc0d1063827c134091),(3101,12616982577),(3677,0x34217e03f81f40d406002b010807c01e),(3241,0xe60490218108027),(2493,0xe006d0338198060),(705,0x13603f809803e019),(2925,0xf907083781a0099),(2901,0x7e82f406801c),(1189,3547421),(2121,0x5201e00d406401d),(1841,0xd081f406202d),(3673,0x2680fd06b02f40f2035),(533,0x1d40b8058028813e09d),(513,0xf107703a01a00ad),(3137,0x7900e8064022008),(445,0x7f03e81840a001f),(2873,0x1f00e106f833013e078),(2485,0xfc04801f00c2051),(3981,0xe607001800ae016),(85,0x77824011e086),(3661,0x3e01e20cd04e82200f0010),(2373,5503582216),(2797,0x13603f81a808403a01a8094024006),(1453,0xb801c40d6030),(2949,2531410),(3061,66522601168916),(2081,0xaa017c0b6014),(597,3547447),(3149,991252),(873,0xfe07d038819c060026),(3601,0x1fa0e106e82d00f2019),(1273,0xb40490218108034),(2917,0x1fa0f8070837419c078),(2233,0x2ac13602f015c04c016),(1769,0xbf01fc0d605e),(1333,0xdc05e029413a094),(2877,0x1fe0f806f833013e078),(3289,0x7e83e017a0b404c0184068008),(2261,0x7803bc1cc08f),(3797,3416109),(1145,0xd085b82a807e03e01bc0d406602100f806802e016008803c01c00a004800c004),(3325,0x3f01f20e905a01fc0ae034),(593,3547433),(2945,5503361044),(2077,0xb201b00ce024),(1037,0x7c01c40d6030),(2765,0x17e03f81f40f204f),(845,0x36202000c8058028008),(1897,2941239),(2045,0xbc81840bc050),(1985,66526963810336),(317,0x32806a01d00b8058022),(3261,1007724),(2525,2785367),(1829,0x7c03c41be0d705e02d416009f04e8260122078),(3145,20671078453),(581,0x3781760b9058827c13a096),(817,0x1fc0e206e02f014007c030),(925,0xe106f036c1b009d),(1425,24025874535),(701,0x30a042011004800c004),(3341,0x28c06602b013808e009),(2597,0x94019c060008),(305,3383655),(2833,0xe005a02600c0015),(1625,0xd681c40c2020),(3697,0x2a806a030017c0ac04e026010803c014),(185,2892117),(993,68727664902226),(713,3481897),(825,3121509),(3573,0x7c02d00d8034),(2565,0xf8075839817e035),(2301,0x7c82e4168023),(1237,0xcd051024810c084),(1705,0x19804481f00e006102b814806a024),(3853,0xfe07c03c00fa057),(1957,0x33006602b013808e006),(197,3449173),(1577,0x17e09b01fc06202f),(1617,66526963695648),(789,0x7e035017c0b4056027013008401e),(1417,0xd880c805e024),(221,0x33206a01d00b8058022),(1401,0x5c02c015409404600fe071035018408403f0180088032014),(3393,0x1f80e006e8344198090),(3129,45083533918213),(745,0x9400d404c008),(2097,0xea05e02e014a09b),(2585,8120606745),(3689,0xd081f407a02d),(2021,0x2fc07f038819c0bc03e),(2181,0xf9070826412c094),(1789,0x9400c0032005),(329,0x9e049021810801e),(3729,0x13608e0340160091044017c0a603e010007c03a014),(969,3088727),(757,0xb380c004c008),(3217,0x3e012408604201f40e2014),(1153,10201538595),(1365,23892107362),(2293,0x1e00ed06e02f013a094),(3945,0xd485500e006a03001380980420108064010007),(1905,0x129010006402c008),(3597,69827108790297),(1485,0x15409b025407c016),(1309,66524480446484),(1129,0xb002d40fa0790308178062019),(3589,0x6840fa079030813407a01d),(3093,0x2300f1076038416809c03780d0032016),(421,0x9b00f806a026),(1865,0x6102f0140040019),(2845,0x2500fd07c82e013209603000d404c015),(1693,0x3e01c00da05a0288138084031),(1737,0x1f80fa07903801840be05601a00c4040019),(1445,0x1fc0e206101f80c0040019),(1973,68727597793340),(2813,0x9b04a017c0b804c825006a026),(2897,7248560210),(3009,0x7c01e00ae019),(1921,0x310056027011c04e006),(1213,3350817),(3805,22012026887),(2889,0x7f03c81b803e019),(1977,22817218565),(737,3449113),(1369,0x7803b41ba0a5),(3905,0xe60490218108057),(3617,0x2680fd05e826006a018),(1209,3318049),(1661,0xbe01f407803b),(3285,0x5f02a807d03c818409a020),(3737,0x2f80fc06b01c40ac03c),(733,0x8c0080032007),(2601,6912647216),(621,0x31806a01d00b8058022),(3657,6509994001),(1,0x15603381780ae052),(1093,0xea05f82e81620a5),(2409,0x16609b019c06202f),(3845,0xbf037c0fe03b),(3989,0xd0855029007c03c81c0084019),(1981,68727597588540),(1581,0x2f00f207103080c4042019),(1185,3383583),(3681,0x5f82a807f03e81a80c0056026010807c01e),(2997,68727060832350),(3897,0x7c0358120010),(3561,0x2f813609804a00fa0510108058010007),(2677,0x3f81f009e04e02600a0008),(3005,0x7c02e4130035),(3333,0x1ae0b404c825c108034),(1961,0xb201f40c404d),(2413,0x6c0270132096049024010c084),(281,53881572982804),(385,66526963433497),(417,2793801),(841,0xea05e82b814409d),(137,0xea05f82b014409f),(3637,8120410137),(1941,0xf006d0338198070),(1137,0x32206a01d00b8058022),(1105,0x2dc07e037819809c02e),(3513,0x7e035c17009904b01f00f2060),(1557,0x118010007c032013),(2317,12349472829),(961,68727665008700),(629,0x7d03d0148078014),(3109,0xa401c40c2005),(289,22817431572),(425,23891558453),(3913,0x37c1b80b004f827412803d),(853,0x7f037819c0b404c02100e8058022),(2741,0x5f82cc07f038819c0bc026),(261,2793781),(797,0x1d40be05c02d4144091),(41,3383639),(2621,8120746009),(1717,0x7f03e81e40e006102f80c4040019),(1653,66528037576729),(61,2547993),(1013,0xf107603401700af),(2685,0x5e81fc0fa079),(833,0x5e82d415c07c),(1657,25502392427),(2957,0x2e00fe06a02f015c0a404201a80c802c012),(1393,0x6600e206a03081680a2042),(885,3449189),(337,0x7e82e016009d),(2825,0x7c82f816a09d),(3993,0x7f00f8064028008),(3193,0x980490218108035),(3225,98966986235929),(2529,3557064724),(929,0x17c03e81e80e203c),(3621,0x4a01e20e606b02c40ac019),(2393,0x19d02f015c04c016),(457,0x17e0aa01fc0e206a030814408403e0180088042019),(3417,0xb001fc0c204f),(1069,0x7c035c1780b8057829413209404401fc0f0061),(1525,66523675017224),(1597,12617908287),(2665,0xce81fc0e2067),(57,3383607),(3057,0xe604e02600cc015),(1413,0xfd07c02d40f007103080c4042019),(2309,0x13405e80d4064024),(3269,0x7d02b80d406401d),(3113,0x9400c004c005),(3505,0x1f80d704c825c10807c),(3509,0x7e02e013208703e01e40c2056),(1925,27985944701),(3125,0x1f80f803f81e00ae01f),(129,0x9904b82100ac01e),(2481,0x1f009d04c825410c078),(2869,0xf107083701b0091),(2569,991319),(169,0x6702b814804c016),(541,3121493),(401,0xb081f40f403c),(1057,0xfd07502f415c0a2),(365,3449161),(2821,0x160030814003a011),(3553,0x9400b4010007),(89,0x2fc07f03e81c40ce03e),(3405,0xbf05c01fc0f007302d00fa079038819c0a0034),(145,0x7f03e81e40dc03e),(3053,0x3e01e20e106e033c13e078),(3369,0x2d013809804b82400f2034),(3257,8255275090),(205,3137905),(3781,0x1f009803c0080028008),(2421,0xb201c40a604d),(241,27984887861),(2105,991299),(3909,0x980490218108009),(301,8120983572),(589,22012280857),(3445,0x7c0358168034),(273,0x76819c03a019),(2073,0x3e01cc09003c01840bc057),(2209,0x9a00f006a014),(1161,0x32a06a02d0138098042),(1649,0xd081f40e2024),(1449,0x2a807103501840a20420110084032009),(373,0xfe071033817807c035),(1849,0x7f03c818403e019),(1245,0xfc049021810807c),(389,0x6a02100e805c02c011004800c004),(113,3383679),(2737,0xf107703b01c2091),(3877,0x7c03800c0057),(1253,0xf00490218108070),(3305,0x6b02d00ce034),(81,0x4d80fe06a02100e806402c011004800c004),(3361,0x6b02d00f2034),(2245,0x33204201a808802a006),(3685,0x11007883781ac0be05e02ec16209f04e82640ac020),(2653,0x1a103f81f40c402d),(677,2924841),(409,0x17c0b201f406202d),(1917,11073757201),(33,3416421),(2961,0x5702900c802c007),(257,0xf80490218108078),(645,0x31806a02d0138098042),(1817,0xda06b0338198056),(3517,0xfc070835c1700a504c82500f8079),(2553,0xd805c0264126088),(1601,0x17e03f817807601f),(1521,0xfe071035018408403e0180088040019),(1073,0xf0077839819c0ae),(161,3137889),(1709,0x36219d033811807c026),(3549,69827109306399),(1997,0x3401980bd057827c138091),(1741,27985420365),(2681,0x1180100064028013),(1797,27985059917),(2641,0xb2018807a02d),(3985,0x1640a4018808c005),(3773,0x13405e8270130035),(1305,0xd880f8064016),(3669,8121057333),(405,0xfa07a0308140078020),(1077,0x73033818e086),(1721,0x9b00c405e016),(505,0xb001c40c2020),(889,0x7d03d018805a01d),(1889,3416301),(3049,0x3e01e20e106c027c13a078),(3825,0x7882f01700af),(1833,53331682918425),(2277,68727597834276),(2117,0x1f80bd05a01f00ae01d),(1541,16643391523),(1289,0xea06d0338198085),(1173,0x26c03e0190084032015),(1573,0x1f00df06b833013e078),(2001,0x3601700b404e026412c090),(2921,0x6702b8148064007),(3485,0x3f01c20d106781f00ae050),(2745,62128917241873),(881,0x13605a01e4064023),(2761,0xb001c40c205e),(525,2695465),(3381,0x2d0130079030814006801d),(609,0x1f40e206c03080d006202e0160088040019),(1641,0x3f01a807e03d01700b004401e),(1337,0xd081f40d8024),(3033,0x1f00d603c019c06a016),(2401,8389042205),(3273,3416100),(2353,19932176437),(2625,0x1280388098032011),(2689,0xf807582f40fe07d),(3837,0xf806b82e013809904a02140fe07d03d01e00c203c),(2853,0xfe04e02600fc015),(1893,0xfe04f02700fa06102b8148078020),(2101,3416131),(1805,0xbf01fc0dc03b),(3629,0x7900f8074032016),(3849,0x1fc0fa06102b80f003a011),(941,3481957),(2061,0x1d40bc05d02e0144091),(2461,0xea06f037014409f04e826812c094),(2429,0x4201a008803801800a804800c004),(509,0xfa07a0308178078020),(1433,0x1fc0fa07a03501840bc0420110080032008),(3997,0x37817c0bb04f827412e087),(669,2924873),(485,0xfe07d03080c804c01f),(693,0x13603380f803e019),(569,0xbe01f40f4071),(3209,0x3e012408604201f40e203c),(3081,0x3f81f00e607083601ae0cf05a0278120016),(3073,0x170038814005a025),(1517,0x3f81e40e206101f00c0040019),(1325,0x7f82e01600af),(3085,20670021685),(461,8389533749),(1569,0x3e010007c032014),(673,8120827974),(3777,0xb205501e00ed06e02f0130035),(3881,0x14807c03c0120078),(1629,66528037576736),(3221,0xfc05181e40e2035),(1249,0xfe049021810807e),(3069,0x1c20cf05f027c12c091),(3933,0xf804801e00c2035),(77,3121505),(3977,0x1780ac0528274134094),(3173,66528037576798),(3801,0xa4009c010007),(957,0x1d40bc05c028813e091),(1945,0x17e03f81f40dc05e),(3861,16644333655),(2361,28991832100),(1853,6912507912),(3973,0xfe067010007c032008),(2069,0x3a817c0bc05d02e0144091),(1473,0x17e0aa04d80fe06102880f8042019),(2985,15905472565),(2785,0x9400c002a005),(553,0x31a042011004800c004),(1609,0x634230042011008003e019),(1125,0x322042011004800c004),(3409,0x2fc16003f81f40c204f),(2817,0x6740fe06702b814808c035),(2013,0x3f81ac09e03e81840ac03c),(905,0xf107083781b00cf),(397,0xd081f40f403c),(2837,98966516727829),(213,2891897),(2629,68727597793300),(613,53331682918408),(2497,0x1d40b805802b814409d),(1461,2785347),(3309,0x3f81f80b805a027813807f03e81c40d8050),(793,0x9400c004c019),(3501,0x1f8099049024411207c),(557,0x7e835817a09802b00d4064014),(1729,0xbe01f406202d),(3001,6912647197),(3721,0xe606b015806a030),(3969,0x14807002600c004f),(2025,0xe206e0308140060020),(1205,0x7f038017809c02000f8064020008),(2993,69824827244575),(857,0x19d03381780ae026),(181,3416405),(3925,0x7c02600f0035),(2617,32988905996296),(3489,0x3f01b00d605c02d013809904801f00bc01d),(293,3514709),(141,0xb301b80ce046),(233,66524010545172),(3197,0xf905c824810c084),(1045,0xfc07802400f8031),(3733,0xe606b02f817a0b804c81e40ac035),(1765,23891640423),(2313,0x1e20e106c022410c08403f81f40f203e),(2893,0x7e03801bc0dd068833016809f04c8244112034),(1297,0x4d00d404201e00d405c02c011005000c004),(3181,69827109462119),(2169,0xe106c035c19e091),(225,0x7901e00d4064014),(2237,0x1c00b403f819c0ae034),(3633,0x7c03c00e0057),(297,3449209),(2657,0x7f02d00fa0710360140068011),(3741,22012354568),(1149,0xd8855023007f03e01a808403e01a00b8058027011007803801900a002000c004),(2521,59380205142024),(3157,68727597400084),(3297,0xfc05c02d013c09c03f81f40e2050),(285,53331682918420),(2865,0x1f00e106e833813a078),(3765,0xda0670330130035),(1081,0x7803b41980ac),(1405,0xf8078839c1ac0d006782c00f0035),(2549,10000212055),(3709,0x154088014007a0300100074022008),(165,0x19d03d01880a4032),(3433,23891255341),(3189,0x7c83841b20a3036019c0c4008),(2537,0xfe06d033819809e0490218108079035010806a01d),(2881,62128917299287),(1065,0x7882e016a0ad),(2861,0x1f009f04c825c108078),(3841,0x1a003f81f40c201f),(901,3481959),(1389,0x17903f81c40c204201f80c0040019),(781,0x7f03f01ac09e030815806a026),(1885,0x1fc0fc04f01f00c205f),(2701,23891558405),(517,0xbc05702900c804c016),(2733,16644923479),(2609,11879112757),(2205,67628085788694),(1697,0x3801a807403101700b0044010),(2289,0xf807582c40fa035),(2509,66527836299286),(3161,14362632295),(133,3121521),(2321,0xff07882f013e091)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem commonOk : (fits4 (runProg 6 (evenMask 217) (sShared,get4 sShared 0) pShared).1 commonOut) = true := by rfl
set_option maxRecDepth 524288 in
private def sNeg : Store4 := (n4 (n4 (n4 (n4 (n4 (n4 (l 5838905369) (l 0xff070827c12c08e) (l 0xbe01fc0fa071) (l 2785429)) (n4 (l 66524010438675) (l 0x3801bc0cc05a027013008402e) (l 0x17e03f81f40c201f) (l 0x30803d01d00d005801c)) (n4 (l 68727597834293) (l 0x6a02d013809804201d00b8058022) (l 56631157776406) (l 0x7c035019009002c014)) (n4 (l 0x7f027012007e03e81c40c203c) (l 47834259144711) (l 0x2f20f106882d00c0034) (l 0x7f03e81e40ae01f))) (n4 (n4 (l 0xd60480158032009) (l 69827377963085) (l 0x1de0de05f02bc13e096) (l 0xfe026010007c032008)) (n4 (l 0x13601f00c803e019) (l 6912925721) (l 0x2900da0670330120050) (l 0x9b019c064016)) (n4 (l 0xab01780ae016) (l 0x1ac0bb05c027412006702b00d4060026) (l 0x9400c0048019) (l 3375186)) (n4 (l 0xfc05e82d40f801c) (l 0xbe05500fa06c) (l 0x31807f03e815c07803b01a80c8038017) (l 0x4d822c05602980f803c018))) (n4 (n4 (l 2433145) (l 0xe60490218108066) (l 27985322061) (l 0x94019c048019)) (n4 (l 0x26c0eb04f019c07c019) (l 0x1ae09904b82100fe03f) (l 0xd681840a0020) (l 20804255779)) (n4 (l 0x8c006402c005) (l 0xfd07083601a00cd) (l 0x156030816c0ae016) (l 0xae05202300c804c016)) (n4 (l 22012362777) (l 0x2bc15403f01bc0be0560108078032009) (l 0x1fa0ea05e82d415c0a2) (l 0x16003f81c40c2057))) (n4 (n4 (l 80273342496835) (l 0xfc06882400f8057) (l 3514711) (l 0x8e01a809c04c02100f005c02200f8074028011)) (n4 (l 0xab01780ae01f) (l 23690084360) (l 0x55027803d01d00cc058005) (l 0xfc070037419e0cc)) (n4 (l 0x30a06a01d00b8058022) (l 0x1f809003e01e40c201d) (l 0x2fc07f03d018409e03e) (l 5839126536)) (n4 (l 3416373) (l 22885007458) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 0x7f03580fc079) (l 0xaa01f00e006d0270130084025) (l 0x26a0e606b0158048019) (l 0x9a00f006a032)) (n4 (l 0xd704c825c10801e) (l 0x3c41c20d105a01e4068019) (l 0xbc80f006a032) (l 0x3c41c20df06b02f017209f04e8268132056)) (n4 (l 0x5801fa0f105a01fc0da06102d013006802c) (l 23891599413) (l 0x1a00cd0580274122088) (l 0x16003f81840b6020)) (n4 (l 0xc205e02b8148040016) (l 0x60026010006402c008) (l 0x1ac09804801e40ac01d) (l 0x3f41f00b804c81840ae035))) (n4 (n4 (l 0x332042011004800c004) (l 0x7302d00ae034) (l 0x570290118032008) (l 0xfe07a02f00f8064026)) (n4 (l 0x3f81ac09e03e81840ac011) (l 0x3f01d60da067033016209803f819c0ae030) (l 2916459) (l 0xfe07301f80ae019)) (n4 (l 0x1a103d01880a4032) (l 0x15602b814808c019) (l 5368872968) (l 0x19d0310148076026)) (n4 (l 0xbf055819a07f03e81e40e006a02f015c084016) (l 28790276121) (l 0x7f03e81e409a046) (l 0xda0670330120010))) (n4 (n4 (l 0x7c03ac130050) (l 0x9b019c07c035) (l 0x17003881b00a002d) (l 0x6a030017c0b4056027013008401e)) (n4 (l 0x1ac0b403f81f40e2034) (l 0xa4014008c019) (l 3514721) (l 434201)) (n4 (l 0x980490218108018) (l 0x9a00f006a024) (l 0x9b00d404c016) (l 22012485711)) (n4 (l 0x36819c0cc04c02400f201d) (l 0xaa04d812e03e) (l 0x3e013809803c0080032008) (l 56630687809574))) (n4 (n4 (l 0x15407e03641780b004e8244118088) (l 22884966467) (l 434196) (l 0xfd07c83841b60d7)) (n4 (l 0x79010006402c008) (l 45083533918228) (l 0xf907083781b8099) (l 10201726985)) (n4 (l 0x7f02fc15a09e) (l 0xfc05181c40c205e) (l 22818234450) (l 0x8c0064028007)) (n4 (l 66522534092825) (l 0x1cc0a303c80f803e019) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 0x2fc07f03c81b807c016) (l 6912647188) (l 0x2fc13603f817803e016) (l 0xff07502fc1580a2)) (n4 (l 5838675988) (l 0x7f03d018403e01d) (l 0x7582c40e0010) (l 0x2fc14803f81e80c204f)) (n4 (l 0x17c0aa04d823007d03681a80680310110084038019) (l 0x7802ec162090) (l 0x5201a80c8048014) (l 0x1fc0fc06b02780fe07c)) (n4 (l 3350833) (l 51682885156884) (l 22012362769) (l 0x1f80b504c825410c07c))) (n4 (n4 (l 0xaa02d0138098) (l 0x1fa0eb070837406a024) (l 0xe00490218108060) (l 0x1a10c601fc0f206a03101800a404e026010804e01e00e0064020008)) (n4 (l 0x17e03f81c40c602f) (l 0x5f02c007d03d01840bc04d) (l 0x7f82f016009f) (l 0xf006f036817c0b1056027c138090)) (n4 (l 0xea06d0338198093) (l 0x17e09b03f01ae09904b81fc0f805e) (l 0x1fc0f807803981b00b805a0270132016) (l 23891173421)) (n4 (l 2924853) (l 0x79010006402c014) (l 0xbe01f40d803401700b004401c) (l 0x9a00d4064014))) (n4 (n4 (l 0x5f02e015e0a7) (l 0x2cc136037019c07c026) (l 3416445) (l 2793753)) (n4 (l 0x9b04580ac03e0190078030012) (l 0x1d40b805802b014409f) (l 83572548378704) (l 0x17e03f81f40bc03e)) (n4 (l 0x1f00f107083701780ad04f8274128078) (l 3318039) (l 3547409) (l 3416172)) (n4 (l 0x7f033815c0a4035) (l 0x1a107e03ac0fe071) (l 14362632313) (l 0xcc05800e206a0308168084020))) (n4 (n4 (l 3023201) (l 0xbf01fc0bc03b) (l 8389533732) (l 2924626)) (n4 (l 0x1b00d705c02d4132093) (l 0x7f03e00fc057) (l 0x7d03d01b00a4014) (l 0x1b80bc05d827c13a094)) (n4 (l 0xfa07a03881b00a0030) (l 0x7f03e815c07801f) (l 0xf107083601ae0cf) (l 0x7583981b00bf05c02c4132035)) (n4 (l 0xe004e02600c0015) (l 0x6b0278032017) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 23891640373) (l 0xf906b02e40ac018) (l 0x1fa0f807883841ae0ce0660274122078) (l 0xd085f02a813608801f40da05f02680f803e011)) (n4 (l 0x8c0080032005) (l 0xed07083701b00cd) (l 0x13603f80c803e019) (l 0x7f03881840ae052)) (n4 (l 0x7d01e00d4064014) (l 0x8c0080032014) (l 0x1bc0cf05f027c12c091) (l 8389599345)) (n4 (l 45631880241159) (l 0x1e20d0057827c12208c) (l 0xd805c026412c085) (l 0x2d807c03801b409802c))) (n4 (n4 (l 0x78836819c0cc058818406a030) (l 0x1fc0e005c027813809103e81c00ae03c) (l 0x1b009d04c8258122085) (l 0xb3019c0ae023)) (n4 (l 0x52028c07103301840ac04e) (l 0x2fc13603f817803e019) (l 11544076420) (l 0xfe07582c40f2067)) (n4 (l 0x73034418e086) (l 0x312042011004800c004) (l 0x50010006402c008) (l 0x9b015c04c013)) (n4 (l 0x7003501800b40510270130084010) (l 90719374090374) (l 0x164073026006a018) (l 0xf805f02f0130035))) (n4 (n4 (l 3547417) (l 69826572460119) (l 6912647176) (l 0x6c42cc06a03381880840350160090044004)) (n4 (l 19864616995) (l 0x118010006402c011) (l 0xfe07d030809803e019) (l 0xfc070037419809b)) (n4 (l 0x2680fd07582f406a019) (l 27985420348) (l 0xd081f40e2014) (l 0xb301fc0e2067)) (n4 (l 0x2a813601f0084032009) (l 0x2fc13603f817807c016) (l 3252551) (l 3137917))) (n4 (n4 (l 0xbc05700c8058028008) (l 0x1e00e605a01fc0de034) (l 0xd704c825c10807f03c819c06a016) (l 0x32803d01d00d005801c)) (n4 (l 27984633881) (l 3416084) (l 0x32a042011004800c004) (l 0x7f00f8074032014)) (n4 (l 0x7903881b0060011) (l 0x17003881b80c2030) (l 3514697) (l 0x17e03f817807a03b)) (n4 (l 3407993) (l 22818021396) (l 1105927) (l 1105927))))) (n4 (n4 (n4 (n4 (l 0xfe07d038817807c03c) (l 0x1f00e006b02e013e09d04c8254122078) (l 0x15703f817807c016) (l 25569362023)) (n4 (l 68727597834300) (l 0x19909b04a00d404201f00c0044019) (l 2301972) (l 0x9a01f406a02d)) (n4 (l 0xce05e02b811804c016) (l 22817726484) (l 0x9a00d4048014) (l 5838905364)) (n4 (l 0x17e03f81f40bc01f) (l 0x5e82d40f801c) (l 0x6102b814803e01d) (l 843863))) (n4 (n4 (l 8523849841) (l 0xb40490218108019) (l 0x17c03e81c405a01d) (l 0x1fe0de05d827c13a096)) (n4 (l 0x3c41c20d806803341700af) (l 0x17807c024810c084) (l 0xcf051024810c084) (l 2785371)) (n4 (l 0x7f03e81e40bc01f) (l 0xf107083701b00cd) (l 0x35c16809904b8218108034) (l 0x5a027013009704801e406801f)) (n4 (l 0x7f03c81c40ce016) (l 0xf107083781b8091) (l 0x5201a80c804801d) (l 0x1f80d604e015806a032))) (n4 (n4 (l 0xe106c035c1a009f) (l 0xc2055c0fe07c01f80d404801c) (l 0x6840fa05e02d80fc04201f) (l 0xc7051024810c084)) (n4 (l 0x7f03e8184078011) (l 3514450) (l 0x7f03e81e40bc03e) (l 0x9a00f006a019)) (n4 (l 0x1f007f03e81e00e006102f8158040019) (l 0xea05e82d415c0a2) (l 0x17003f81c409e030) (l 0xbe01f40e2033)) (n4 (l 1884227) (l 0x7e03e016a07103080c4042019) (l 0x17e09b04a00fe07103501840a204201f00c0044019) (l 491573))) (n4 (n4 (l 0x1f00d705e029413e09d04d025c128078) (l 0x2a81180350138098042011008003a019) (l 0xe206c0308140060020) (l 0xd805c0264128087)) (n4 (l 0x7f03f01ac06102b00d404c01f) (l 0x7f035016809c04c02100fc058022) (l 0xe106e035c1a0099) (l 0xda0670330130018)) (n4 (l 2785379) (l 0x7e82f81700b5) (l 69827109306430) (l 0xb3019c0ae026)) (n4 (l 0x17e03f81780a603e) (l 0x1c20cf05f02bc13e096) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 3375225) (l 0x6b02700f201c) (l 0x2dc070037819809c02e) (l 0xbe01f40d8033)) (n4 (l 0x28c06602b013808e006) (l 68727664689212) (l 68727597834338) (l 0x17e03f81e806202f)) (n4 (l 0x9b00f806a016) (l 2941285) (l 19864510472) (l 0x1a90ce84600fe07103501840a004201f00c004a02200c8050010006)) (n4 (l 0xfc07c01e00e2035) (l 0xaa014803a019) (l 0x3c41c20da0688338130035) (l 991285))) (n4 (n4 (l 0x3ac1b40ce06602fc16209f04c01f40f2067) (l 8389533793) (l 0x9c049021810801c) (l 0xfe06d033819807e)) (n4 (l 0xfc04f01f00ae017) (l 0x3e01e20d006782b413e09d03c0144062021) (l 0xbe01fc0fa06c) (l 0x2c015408c01c40d40610210088040019)) (n4 (l 2793593) (l 0xe006a02d013809804201880b8058010) (l 0x1c40dc06c0338188060026) (l 66524480446489)) (n4 (l 0x3f012408604201e80e2057) (l 2916387) (l 2810185) (l 0x9400c004c007))) (n4 (n4 (l 0x9b00f802c013) (l 0x1d40b805a828813e091) (l 0x1f00e106c82d0132034) (l 0x31a042011006402e004)) (n4 (l 0x2d40fa07903080c4042019) (l 12752126013) (l 2892105) (l 19932135460)) (n4 (l 0x1be0b1052815c02c008) (l 8120664117) (l 3367265) (l 0x1f00d704f825c108078)) (n4 (l 0x3801a20b403f81e406801f) (l 0x9a00d4048019) (l 2785331) (l 0xd60490218108056))) (n4 (n4 (l 0xfd070836c1b00d7) (l 0x5f82c015e0ac04e0244110084) (l 0x7583981b20bf05882640e0035) (l 0x7083701b00cf)) (n4 (l 0xf804e02600f0015) (l 8120606740) (l 0x1e20ea07083681a2089) (l 0x7582d00f203c)) (n4 (l 0xf1070837819a09d) (l 85772107948053) (l 0xea05d02c4144091) (l 17593863929864)) (n4 (l 0xfe06702b80c0032011) (l 0x1ae0b804f8264128088) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 0x33006a02d0138098042) (l 5839126545) (l 3416146) (l 0x8c0064026008)) (n4 (l 0x7d03c80f003a019) (l 0x7f038017e09e04e01f40ae03c) (l 0x7582d00ce030) (l 0xfe06b02780c205f)) (n4 (l 0x15409b0360138099049022010803e) (l 0x7882f8178091) (l 0x1540a401a80c204602100d4044015) (l 0xf806d0338198078)) (n4 (l 0xb301b80ce026) (l 98966515687445) (l 0xdb051024810c084) (l 0xa401c4022008))) (n4 (n4 (l 0x2680350190090012005) (l 3449191) (l 0xb201f40ce04d) (l 0x1f00d704c825c108078)) (n4 (l 3432817) (l 0xcc84d80ac03e0190078030012) (l 0x1ba0d006682bc13e091) (l 2810167)) (n4 (l 0x13403e80ec06a024) (l 2147688468) (l 89620667891733) (l 27649523732)) (n4 (l 0x7f03c81840a001f) (l 0x36219d037019c04c016) (l 0x55026c0fc06b82e013209403f81f00f2060) (l 0x7c83981c20d7067826006a018))) (n4 (n4 (l 0x7e82d4160099) (l 0xce81ac0a4032) (l 0x1e00b403f81f40a4034) (l 0xbe01f407601d)) (n4 (l 0xb3019c0c4046) (l 0x35a15409404600e206a030814408403f0180088042019) (l 0x17d03881b00c2030) (l 0x166033818807e02f)) (n4 (l 68727597834260) (l 0xd605a0140068008) (l 0x1fc0e2067030815c0a403e) (l 0x5e02b80f8064016)) (n4 (l 0x17009902b80d402e015) (l 0xfc05c029413209604a024810c07c) (l 0x9b00f4076026) (l 0xf806b01e00ce019))) (n4 (n4 (l 8120885268) (l 0x1bc0be05d827c13a08e) (l 0x17003e81c40a002d) (l 8120606749)) (n4 (l 991340) (l 0xe004f0270120021) (l 0xb804c805c02a009) (l 0x11803881b40d405a027010804a02200c8050010006)) (n4 (l 0x6f036817e09f04e025812a08e) (l 0xea06d0338198087) (l 0xd805c02d0138099049024010c084) (l 2547833)) (n4 (l 0x1cc0b402b8148068019) (l 0x36013809904b0248110084) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 66522601168903) (l 0x26c0d60190098046019) (l 22012633105) (l 0xda05f8270136092)) (n4 (l 0x17c03e81e80f202d) (l 0xe106f82d00fc034) (l 23891681325) (l 28253487129)) (n4 (l 0x1a404d81fc0bc05b) (l 3088737) (l 0xf80490218108035) (l 0x5f82ac07f03e815c0a404f)) (n4 (l 0xaa0270130035) (l 0x1f00de06c02f813e09d04c8258122078) (l 0x4a023006a02100fc0740300170088032008) (l 0x1d40bf05d02c414a0a2))) (n4 (n4 (l 3416117) (l 0x5700e806402c011) (l 27985420401) (l 0x2fc07f03d01c40ce05e)) (n4 (l 0x1e20bc05c028813e010) (l 0x1a10b005500f80790380184062019) (l 0x15602f015c066016) (l 0x7f83e01780b003c0184042019)) (n4 (l 0x330070037819809c02e) (l 0x5840fe071035018408403101700b0044019) (l 0xbe01f40e203c) (l 0x35014c09c04c021008800c004)) (n4 (l 0x7c03ac078035) (l 0x13403e80d406402d) (l 3088695) (l 0xf107502e81620a2))) (n4 (n4 (l 0x79030815c0a001f) (l 0x1a00b0056827412208e) (l 0xf807801e00ae011) (l 0x9b00f8032013)) (n4 (l 0x1fe0ea05e02e0144091) (l 0x1d40bf05e82b81580a2) (l 0x7e03e00f8057) (l 0x3e01a8080032016)) (n4 (l 3481969) (l 0x1fe0f107502e016a0a2) (l 2531364) (l 0x6102f0140040008)) (n4 (l 0xf80490218108057) (l 0xaa01a809c04c021008800c004) (l 29059645475) (l 0x7e038417009904b02500f8079))) (n4 (n4 (l 0xb404c019c0ae034) (l 0x7c03841a20cd05e81e006a011) (l 0x1fa0e005c02640c005201a80c8038015) (l 24025817155)) (n4 (l 8120680486) (l 22817251353) (l 0x2c011803881a80c205a0210088040019) (l 0x7c03580ac014)) (n4 (l 3088404) (l 2433305) (l 23958437896) (l 0x9a81f4078014)) (n4 (l 0xb205500d8014) (l 0x32206a02d0138098042) (l 1105927) (l 1105927))))) (n4 (n4 (n4 (n4 (l 69827377963068) (l 0x160030816c04001f) (l 0x17c0aa01f40d8014) (l 0x1540700270130060)) (n4 (l 0x5f02d415a091) (l 0x920480218108010) (l 0x17e03f81840b603e) (l 0x1fc0e004f01f40c0057)) (n4 (l 2031683) (l 0x4d025003501900b404c024) (l 0x3581780b804801e40ac035) (l 0x2ac07f030815c0a4046)) (n4 (l 0x1e20ea05e02e014409f) (l 0x1d60b805801fc0fa07003381780ae019) (l 10000212021) (l 0xe106f82d00fe07d03c81780ac034))) (n4 (n4 (l 0x15403f01a80be056027013008401e) (l 3481929) (l 0x790100064028008) (l 0xfe07d03d01780ae022)) (n4 (l 0x19d02f015c04c01f) (l 0x7e03801ba09c) (l 0x1f00f107083701ae0bc04e8250122078) (l 0x1ac0990490244112056)) (n4 (l 2924665) (l 0x1f009c04a81e00c2011) (l 22817447961) (l 991314)) (n4 (l 0x13401e00d403a019) (l 0x3321180210088040019) (l 0xfc05e82d015e09c) (l 2810197))) (n4 (n4 (l 68727664902243) (l 0xfe07d03881b00a0030) (l 0xd805a8274132088) (l 0x15409a00d4048014)) (n4 (l 0x3c41d40e106d034419c089) (l 0xf806b82e013e09904a02140fa07a03c018407801d) (l 0xa401c40c2008) (l 0x7903380f803e019)) (n4 (l 6912925718) (l 0x3f01f00f107083741a00b00560274122078) (l 0x1d40e106d0344122085) (l 0xaa015c03a019)) (n4 (l 0x1fc0e003e81e40c003c) (l 2531625) (l 0xfe07d03881a80ce0570230108060022) (l 22012502033))) (n4 (n4 (l 8120606725) (l 80273342496875) (l 3547445) (l 0x66031013602b013808e03200f0060024006)) (n4 (l 0x166033818802e007) (l 0x7f01a808003e019) (l 2809938) (l 0x3981bc0d1063827c134091)) (n4 (l 12616982577) (l 0x34217e03f81f40d406002b010807c01e) (l 0xe60490218108027) (l 0xe006d0338198060)) (n4 (l 0x13603f809803e019) (l 0xf907083781a0099) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 0x7e82f406801c) (l 3547421) (l 0x5201e00d406401d) (l 0xd081f406202d)) (n4 (l 0x2680fd06b02f40f2035) (l 0x1d40b8058028813e09d) (l 0xf107703a01a00ad) (l 0x7900e8064022008)) (n4 (l 0x7f03e81840a001f) (l 0x1f00e106f833013e078) (l 0xfc04801f00c2051) (l 0xe607001800ae016)) (n4 (l 0x77824011e086) (l 0x3e01e20cd04e82200f0010) (l 5503582216) (l 0x13603f81a808403a01a8094024006))) (n4 (n4 (l 0xb801c40d6030) (l 2531410) (l 66522601168916) (l 3547447)) (n4 (l 991252) (l 0xfe07d038819c060026) (l 0x1fa0e106e82d00f2019) (l 0xb40490218108034)) (n4 (l 0x1fa0f8070837419c078) (l 0xbf01fc0d605e) (l 0xdc05e029413a094) (l 0x1fe0f806f833013e078)) (n4 (l 0x7e83e017a0b404c0184068008) (l 0x7803bc1cc08f) (l 3416109) (l 0xd085b82a807e03e01bc0d406602100f806802e016008803c01c00a004800c004))) (n4 (n4 (l 0x3f01f20e905a01fc0ae034) (l 3547433) (l 5503361044) (l 0xb201b00ce024)) (n4 (l 0x7c01c40d6030) (l 0x17e03f81f40f204f) (l 0x36202000c8058028008) (l 2941239)) (n4 (l 0xbc81840bc050) (l 66526963810336) (l 0x32806a01d00b8058022) (l 1007724)) (n4 (l 2785367) (l 0x7c03c41be0d705e02d416009f04e8260122078) (l 20671078453) (l 0x3781760b9058827c13a096))) (n4 (n4 (l 0x1fc0e206e02f014007c030) (l 0xe106f036c1b009d) (l 24025874535) (l 0x30a042011004800c004)) (n4 (l 0x28c06602b013808e009) (l 0x94019c060008) (l 3383655) (l 0xe005a02600c0015)) (n4 (l 0xd681c40c2020) (l 0x2a806a030017c0ac04e026010803c014) (l 2892117) (l 68727664902226)) (n4 (l 3481897) (l 3121509) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 0x7c02d00d8034) (l 0xf8075839817e035) (l 0x7c82e4168023) (l 0xcd051024810c084)) (n4 (l 0x19804481f00e006102b814806a024) (l 0xfe07c03c00fa057) (l 0x33006602b013808e006) (l 3449173)) (n4 (l 0x17e09b01fc06202f) (l 66526963695648) (l 0x7e035017c0b4056027013008401e) (l 0xd880c805e024)) (n4 (l 0x33206a01d00b8058022) (l 0x5c02c015409404600fe071035018408403f0180088032014) (l 0x1f80e006e8344198090) (l 45083533918213))) (n4 (n4 (l 0x9400d404c008) (l 0xea05e02e014a09b) (l 8120606745) (l 0xd081f407a02d)) (n4 (l 0x2fc07f038819c0bc03e) (l 0xf9070826412c094) (l 0x9400c0032005) (l 0x9e049021810801e)) (n4 (l 0x13608e0340160091044017c0a603e010007c03a014) (l 3088727) (l 0xb380c004c008) (l 0x3e012408604201f40e2014)) (n4 (l 10201538595) (l 23892107362) (l 0x1e00ed06e02f013a094) (l 0xd485500e006a03001380980420108064010007))) (n4 (n4 (l 0x129010006402c008) (l 69827108790297) (l 0x15409b025407c016) (l 66524480446484)) (n4 (l 0xb002d40fa0790308178062019) (l 0x6840fa079030813407a01d) (l 0x2300f1076038416809c03780d0032016) (l 0x9b00f806a026)) (n4 (l 0x6102f0140040019) (l 0x2500fd07c82e013209603000d404c015) (l 0x3e01c00da05a0288138084031) (l 0x1f80fa07903801840be05601a00c4040019)) (n4 (l 0x1fc0e206101f80c0040019) (l 68727597793340) (l 0x9b04a017c0b804c825006a026) (l 7248560210))) (n4 (n4 (l 0x7c01e00ae019) (l 0x310056027011c04e006) (l 3350817) (l 22012026887)) (n4 (l 0x7f03c81b803e019) (l 22817218565) (l 3449113) (l 0x7803b41ba0a5)) (n4 (l 0xe60490218108057) (l 0x2680fd05e826006a018) (l 3318049) (l 0xbe01f407803b)) (n4 (l 0x5f02a807d03c818409a020) (l 0x2f80fc06b01c40ac03c) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 0x8c0080032007) (l 6912647216) (l 0x31806a01d00b8058022) (l 6509994001)) (n4 (l 0x15603381780ae052) (l 0xea05f82e81620a5) (l 0x16609b019c06202f) (l 0xbf037c0fe03b)) (n4 (l 0xd0855029007c03c81c0084019) (l 68727597588540) (l 0x2f00f207103080c4042019) (l 3383583)) (n4 (l 0x5f82a807f03e81a80c0056026010807c01e) (l 68727060832350) (l 0x7c0358120010) (l 0x2f813609804a00fa0510108058010007))) (n4 (n4 (l 0x3f81f009e04e02600a0008) (l 0x7c02e4130035) (l 0x1ae0b404c825c108034) (l 0xb201f40c404d)) (n4 (l 0x6c0270132096049024010c084) (l 53881572982804) (l 66526963433497) (l 2793801)) (n4 (l 0xea05e82b814409d) (l 0xea05f82b014409f) (l 8120410137) (l 0xf006d0338198070)) (n4 (l 0x32206a01d00b8058022) (l 0x2dc07e037819809c02e) (l 0x7e035c17009904b01f00f2060) (l 0x118010007c032013))) (n4 (n4 (l 12349472829) (l 68727665008700) (l 0x7d03d0148078014) (l 0xa401c40c2005)) (n4 (l 22817431572) (l 23891558453) (l 0x37c1b80b004f827412803d) (l 0x7f037819c0b404c02100e8058022)) (n4 (l 0x5f82cc07f038819c0bc026) (l 2793781) (l 0x1d40be05c02d4144091) (l 3383639)) (n4 (l 8120746009) (l 0x7f03e81e40e006102f80c4040019) (l 66528037576729) (l 2547993))) (n4 (n4 (l 0xf107603401700af) (l 0x5e81fc0fa079) (l 0x5e82d415c07c) (l 25502392427)) (n4 (l 0x2e00fe06a02f015c0a404201a80c802c012) (l 0x6600e206a03081680a2042) (l 3449189) (l 0x7e82e016009d)) (n4 (l 0x7c82f816a09d) (l 0x7f00f8064028008) (l 0x980490218108035) (l 98966986235929)) (n4 (l 3557064724) (l 0x17c03e81e80e203c) (l 1105927) (l 1105927))))) (n4 (n4 (n4 (n4 (l 0x4a01e20e606b02c40ac019) (l 0x17e0aa01fc0e206a030814408403e0180088042019) (l 0xb001fc0c204f) (l 0x7c035c1780b8057829413209404401fc0f0061)) (n4 (l 66523675017224) (l 12617908287) (l 0xce81fc0e2067) (l 3383607)) (n4 (l 0xe604e02600cc015) (l 0xfd07c02d40f007103080c4042019) (l 0x13405e80d4064024) (l 0x7d02b80d406401d)) (n4 (l 0x9400c004c005) (l 0x1f80d704c825c10807c) (l 0x7e02e013208703e01e40c2056) (l 27985944701))) (n4 (n4 (l 0x1f80f803f81e00ae01f) (l 0x9904b82100ac01e) (l 0x1f009d04c825410c078) (l 0xf107083701b0091)) (n4 (l 991319) (l 3121493) (l 0xb081f40f403c) (l 0xfd07502f415c0a2)) (n4 (l 3449161) (l 0x160030814003a011) (l 0x9400b4010007) (l 0x2fc07f03e81c40ce03e)) (n4 (l 0xbf05c01fc0f007302d00fa079038819c0a0034) (l 0x7f03e81e40dc03e) (l 0x3e01e20e106e033c13e078) (l 0x2d013809804b82400f2034))) (n4 (n4 (l 8255275090) (l 3137905) (l 0x1f009803c0080028008) (l 0xb201c40a604d)) (n4 (l 27984887861) (l 991299) (l 0x980490218108009) (l 8120983572)) (n4 (l 22012280857) (l 0x7c0358168034) (l 0x76819c03a019) (l 0x3e01cc09003c01840bc057)) (n4 (l 0x9a00f006a014) (l 0x32a06a02d0138098042) (l 0xd081f40e2024) (l 0x2a807103501840a20420110084032009))) (n4 (n4 (l 0xfe071033817807c035) (l 0x7f03c818403e019) (l 0xfc049021810807c) (l 0x6a02100e805c02c011004800c004)) (n4 (l 3383679) (l 0xf107703b01c2091) (l 0x7c03800c0057) (l 0xf00490218108070)) (n4 (l 0x6b02d00ce034) (l 0x4d80fe06a02100e806402c011004800c004) (l 0x6b02d00f2034) (l 0x33204201a808802a006)) (n4 (l 0x11007883781ac0be05e02ec16209f04e82640ac020) (l 0x1a103f81f40c402d) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 2924841) (l 0x17c0b201f406202d) (l 11073757201) (l 3416421)) (n4 (l 0x5702900c802c007) (l 0xf80490218108078) (l 0x31806a02d0138098042) (l 0xda06b0338198056)) (n4 (l 0xfc070835c1700a504c82500f8079) (l 0xd805c0264126088) (l 0x17e03f817807601f) (l 0xfe071035018408403e0180088040019)) (n4 (l 0xf0077839819c0ae) (l 3137889) (l 0x36219d033811807c026) (l 69827109306399))) (n4 (n4 (l 0x3401980bd057827c138091) (l 27985420365) (l 0x1180100064028013) (l 27985059917)) (n4 (l 0xb2018807a02d) (l 0x1640a4018808c005) (l 0x13405e8270130035) (l 0xd880f8064016)) (n4 (l 8121057333) (l 0xfa07a0308140078020) (l 0x73033818e086) (l 0x9b00c405e016)) (n4 (l 0xb001c40c2020) (l 0x7d03d018805a01d) (l 3416301) (l 0x3e01e20e106c027c13a078))) (n4 (n4 (l 0x7882f01700af) (l 53331682918425) (l 68727597834276) (l 0x1f80bd05a01f00ae01d)) (n4 (l 16643391523) (l 0xea06d0338198085) (l 0x26c03e0190084032015) (l 0x1f00df06b833013e078)) (n4 (l 0x3601700b404e026412c090) (l 0x6702b8148064007) (l 0x3f01c20d106781f00ae050) (l 62128917241873)) (n4 (l 0x13605a01e4064023) (l 0xb001c40c205e) (l 2695465) (l 0x2d0130079030814006801d))) (n4 (n4 (l 0x1f40e206c03080d006202e0160088040019) (l 0x3f01a807e03d01700b004401e) (l 0xd081f40d8024) (l 0x1f00d603c019c06a016)) (n4 (l 8389042205) (l 3416100) (l 19932176437) (l 0x1280388098032011)) (n4 (l 0xf807582f40fe07d) (l 0xf806b82e013809904a02140fe07d03d01e00c203c) (l 0xfe04e02600fc015) (l 0xfe04f02700fa06102b8148078020)) (n4 (l 3416131) (l 0xbf01fc0dc03b) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 0x7900f8074032016) (l 0x1fc0fa06102b80f003a011) (l 3481957) (l 0x1d40bc05d02e0144091)) (n4 (l 0xea06f037014409f04e826812c094) (l 0x4201a008803801800a804800c004) (l 0xfa07a0308178078020) (l 0x1fc0fa07a03501840bc0420110080032008)) (n4 (l 0x37817c0bb04f827412e087) (l 2924873) (l 0xfe07d03080c804c01f) (l 0x13603380f803e019)) (n4 (l 0xbe01f40f4071) (l 0x3e012408604201f40e203c) (l 0x3f81f00e607083601ae0cf05a0278120016) (l 0x170038814005a025))) (n4 (n4 (l 0x3f81e40e206101f00c0040019) (l 0x7f82e01600af) (l 20670021685) (l 8389533749)) (n4 (l 0x3e010007c032014) (l 8120827974) (l 0xb205501e00ed06e02f0130035) (l 0x14807c03c0120078)) (n4 (l 66528037576736) (l 0xfc05181e40e2035) (l 0xfe049021810807e) (l 0x1c20cf05f027c12c091)) (n4 (l 0xf804801e00c2035) (l 3121505) (l 0x1780ac0528274134094) (l 66528037576798))) (n4 (n4 (l 0xa4009c010007) (l 0x1d40bc05c028813e091) (l 0x17e03f81f40dc05e) (l 16644333655)) (n4 (l 28991832100) (l 6912507912) (l 0xfe067010007c032008) (l 0x3a817c0bc05d02e0144091)) (n4 (l 0x17e0aa04d80fe06102880f8042019) (l 15905472565) (l 0x9400c002a005) (l 0x31a042011004800c004)) (n4 (l 0x634230042011008003e019) (l 0x322042011004800c004) (l 0x2fc16003f81f40c204f) (l 0x6740fe06702b814808c035))) (n4 (n4 (l 0x3f81ac09e03e81840ac03c) (l 0xf107083781b00cf) (l 0xd081f40f403c) (l 98966516727829)) (n4 (l 2891897) (l 68727597793300) (l 53331682918408) (l 0x1d40b805802b814409d)) (n4 (l 2785347) (l 0x3f81f80b805a027813807f03e81c40d8050) (l 0x9400c004c019) (l 0x1f8099049024411207c)) (n4 (l 0x7e835817a09802b00d4064014) (l 0xbe01f406202d) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 6912647197) (l 0xe606b015806a030) (l 0x14807002600c004f) (l 0xe206e0308140060020)) (n4 (l 0x7f038017809c02000f8064020008) (l 69824827244575) (l 0x19d03381780ae026) (l 3416405)) (n4 (l 0x7c02600f0035) (l 32988905996296) (l 0x3f01b00d605c02d013809904801f00bc01d) (l 3514709)) (n4 (l 0xb301b80ce046) (l 66524010545172) (l 0xf905c824810c084) (l 1105927))) (n4 (n4 (l 0xfc07802400f8031) (l 0xe606b02f817a0b804c81e40ac035) (l 23891640423) (l 0x1e20e106c022410c08403f81f40f203e)) (n4 (l 0x7e03801bc0dd068833016809f04c8244112034) (l 0x4d00d404201e00d405c02c011005000c004) (l 69827109462119) (l 0xe106c035c19e091)) (n4 (l 0x7901e00d4064014) (l 0x1c00b403f819c0ae034) (l 0x7c03c00e0057) (l 3449209)) (n4 (l 0x7f02d00fa0710360140068011) (l 22012354568) (l 0xd8855023007f03e01a808403e01a00b8058027011007803801900a002000c004) (l 1105927))) (n4 (n4 (l 59380205142024) (l 68727597400084) (l 0xfc05c02d013c09c03f81f40e2050) (l 53331682918420)) (n4 (l 0x1f00e106e833813a078) (l 0xda0670330130035) (l 0x7803b41980ac) (l 0xf8078839c1ac0d006782c00f0035)) (n4 (l 10000212055) (l 0x154088014007a0300100074022008) (l 0x19d03d01880a4032) (l 23891255341)) (n4 (l 0x7c83841b20a3036019c0c4008) (l 0xfe06d033819809e0490218108079035010806a01d) (l 62128917299287) (l 1105927))) (n4 (n4 (l 0x7882e016a0ad) (l 0x1f009f04c825c108078) (l 0x1a003f81f40c201f) (l 3481959)) (n4 (l 0x17903f81c40c204201f80c0040019) (l 0x7f03f01ac09e030815806a026) (l 0x1fc0fc04f01f00c205f) (l 23891558405)) (n4 (l 0xbc05702900c804c016) (l 16644923479) (l 11879112757) (l 67628085788694)) (n4 (l 0x3801a807403101700b0044010) (l 0xf807582c40fa035) (l 66527836299286) (l 1105927)))))) (l 1105927) (n4 (n4 (n4 (n4 (n4 (l 14362632295) (l 3121521) (l 0xff07882f013e091) (l 0x7f03c00fc070)) (n4 (l 0x7c83c41d20e7) (l 0x7c02700f001c) (l 303139) (l 1859747)) (n4 (l 3424613) (l 0x7803980e0066) (l 0xe00688338198090) (l 3424627)) (n4 (l 14161240211) (l 3424565) (l 0x7c82e416a099) (l 0x7883841a20cd))) (n4 (n4 (l 13758931085) (l 1204243) (l 0xce057027811e086) (l 0x7f02600fc018)) (n4 (l 0xd0058024411c088) (l 811091) (l 3375433) (l 14362001443)) (n4 (l 0x7e82f417609d) (l 0x9b00c804c016) (l 0xd0058024411c08c) (l 0x23002000c8058028008)) (n4 (l 3490079) (l 3424553) (l 14832771277) (l 17046683755))) (n4 (n4 (l 0x7c03800f0060) (l 3211543) (l 0xfc07003741b40cc) (l 0x16003081780a0020)) (n4 (l 16980549813) (l 10201423896) (l 98966247473176) (l 0x6c835c18e097)) (n4 (l 0x7f82fc15e09f) (l 14966989007) (l 1925327) (l 6912532487)) (n4 (l 0x7e03800f8060) (l 1122313) (l 0x6b827c12e093) (l 0x166033818808c026))) (n4 (n4 (l 0x1fc0fc07d83a81b40ba) (l 909419) (l 1286173) (l 3408255)) (n4 (l 16040730831) (l 0x7f837c1ae09f) (l 0x7883841a20cf) (l 7583965201)) (n4 (l 0x7c83a01b00b8) (l 1466419) (l 14362632278) (l 15906218125)) (n4 (l 3457381) (l 10134560903) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 0x7c02e4168098) (l 5838725143) (l 2785362) (l 0x7c83a41b20b9)) (n4 (l 12685058221) (l 62129722499121) (l 0x4780bc03e010007c02c00e) (l 3539321)) (n4 (l 0xde06c035c1a4096) (l 85771570872336) (l 0xdc04e826812808c) (l 17114833147)) (n4 (l 0x5e82d415a09d) (l 1335443) (l 15771861020) (l 14027448463))) (n4 (n4 (l 1007699) (l 12080472116) (l 0x13401e00d4048014) (l 0x13401e00d4064024)) (n4 (l 3557138469) (l 1946329107) (l 319495) (l 3342687)) (n4 (l 52231030448159) (l 3506559) (l 0xbe01f40d803c) (l 0x6f83641ae0c7)) (n4 (l 0xfc07803b41d40cc) (l 0x7c83d41b20b9) (l 52232909938719) (l 0x7f83841be0cf))) (n4 (n4 (l 3408183) (l 1925293) (l 15435915366) (l 15771877406)) (n4 (l 10000375941) (l 8523833403) (l 0xd805c026412c088) (l 0x7c03980f0066)) (n4 (l 745555) (l 0x7e837419a09d) (l 3539325) (l 1925155)) (n4 (l 86871082516496) (l 0x6b826412e087) (l 15772418144) (l 1695949))) (n4 (n4 (l 0xba04f0270136092) (l 1974385) (l 44533509529617) (l 3416479)) (n4 (l 0x73835c19e0c7) (l 1925187) (l 11074084997) (l 0xf8074036013)) (n4 (l 0x7002600c0018) (l 15906513101) (l 0xe106f03701b00d0) (l 0x73835c18e087)) (n4 (l 12819226791) (l 1677860873) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 1925295) (l 97316511015053) (l 0x7f83841be0db) (l 12148170899)) (n4 (l 73733) (l 83572078723204) (l 0x78834419a091) (l 0x6e827413608d)) (n4 (l 2089087) (l 0x6e8274136095) (l 0x7002d00c0034) (l 434213)) (n4 (l 4228276247) (l 0xfd07a03b01b80bc) (l 12685107357) (l 98967120789636))) (n4 (n4 (l 33537319477269) (l 0xfd07d03d01d80dc) (l 0x9b00f804c016) (l 98966650126366)) (n4 (l 1335429) (l 0x6b02600ac018) (l 16040714439) (l 0x1fc0e006f836819c09e)) (n4 (l 16644333688) (l 52229017165847) (l 417811) (l 0x7e82f415a09d)) (n4 (l 0x7f83bc1ce0af) (l 10403111059) (l 14430134419) (l 1466531))) (n4 (n4 (l 0x17003881b00a0030) (l 8389615707) (l 99516071190675) (l 12752224432)) (n4 (l 0x7083781b80d8) (l 3506485) (l 15906250925) (l 62128917192721)) (n4 (l 1007723) (l 0x7883bc1ce0af) (l 3449251) (l 0x7e02400f8010)) (n4 (l 8389615675) (l 3441023) (l 2056315) (l 0x5b80e006f035019809c02e))) (n4 (n4 (l 16107044931) (l 0x70834419e091) (l 0x27803d01d00d005801c) (l 3383707)) (n4 (l 14832738501) (l 3288719375) (l 10603749406) (l 1728691)) (n4 (l 12013756563) (l 98966515908636) (l 32437673631771) (l 5839052807)) (n4 (l 16912449643) (l 1958123) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 11074183301) (l 3482023) (l 0xd00580244118088) (l 8523833435)) (n4 (l 1941613) (l 87421443301511) (l 0x5d8274136093) (l 4094042157)) (n4 (l 0xf00688338198090) (l 7583703085) (l 15772057652) (l 3490121)) (n4 (l 0x2e007103701b00a0030) (l 0xb404e0254124084) (l 3375481) (l 3522847))) (n4 (n4 (l 0x7303580cc056) (l 3244369) (l 0x7f83e81bc0be) (l 6107619411)) (n4 (l 1220629) (l 0x13601f00c804c016) (l 0xf107703b01d00b0) (l 95118293082253)) (n4 (l 12819325083) (l 3539285) (l 0x45006801c00c0054024004) (l 0x66824411a085)) (n4 (l 7449731143) (l 3375385) (l 53328528744465) (l 0x6b834c18e097))) (n4 (n4 (l 0x7e82f416a0ad) (l 876643) (l 0x9400c004c024) (l 12752191664)) (n4 (l 0x7883bc1da0d1) (l 12819341499) (l 0xf907a03a01b00b8) (l 0x6f83641ae0d3)) (n4 (l 69825498701903) (l 0x7c02d00f0034) (l 3244383) (l 5436465223)) (n4 (l 1677795333) (l 68727060930605) (l 0x118010006402c008) (l 0x17c03e81e80d803c))) (n4 (n4 (l 0x2ac05e02b814808c016) (l 62129722466349) (l 53332690001999) (l 0x7f03800fc060)) (n4 (l 3506535) (l 99516339658901) (l 22817685524) (l 3288637449)) (n4 (l 0x7f83e81dc0be) (l 69825364418591) (l 61029808365607) (l 69825498701911)) (n4 (l 15033262176) (l 1007667) (l 1105927) (l 1105927))))) (n4 (n4 (n4 (n4 (l 0x18c0a604b0238110087) (l 0x7e02780f801e) (l 0x5780c005f02d015809c01e) (l 17114816731)) (n4 (l 0x6b833c18e087) (l 0xd805c026412c094) (l 0x1dc0de068033c18c08e) (l 3473789)) (n4 (l 16040845519) (l 0x1d80dc068033418808c) (l 3539301) (l 12416622745)) (n4 (l 2617434119) (l 0x17003881b80a0030) (l 0x6c826412a089) (l 0x7783a41ce0c7))) (n4 (n4 (l 3424537) (l 0x6b02700ac01c) (l 1630279) (l 16711622837)) (n4 (l 15771828248) (l 3375485) (l 16174686353) (l 0x5f02f01700b0)) (n4 (l 14967087323) (l 0x15602f015c08c016) (l 0x7f83c41de0e7) (l 16980582645)) (n4 (l 0x78834419e091) (l 0x7c02400f0010) (l 0x77839c19e0af) (l 0x67827c11e087))) (n4 (n4 (l 0x70837c1b20d1) (l 12684992653) (l 0x70837c19e09f) (l 6912794631)) (n4 (l 0x7a82f41720b5) (l 3506547) (l 3539273) (l 0x7c03801b20d6)) (n4 (l 61029808136231) (l 0xde06b834818c096) (l 0x7302400cc010) (l 0xee074039c18c0a6)) (n4 (l 0x6f83641ae097) (l 0x6f835c19e09f) (l 0xde05f027c134096) (l 0x7802780e001e))) (n4 (n4 (l 3473749) (l 1237015) (l 86871619387416) (l 1677893651)) (n4 (l 0x7c83841b2099) (l 417827) (l 0x6f827c136097) (l 0x15602f015c0a4046)) (n4 (l 0xd00488238118088) (l 6510223437) (l 3219847) (l 0x7c03580f0056)) (n4 (l 0xda06b034c184092) (l 15033720928) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 0x9c04c0254124084) (l 3424615) (l 99516071190661) (l 1794253)) (n4 (l 87421577519247) (l 3473785) (l 0x7802400e0010) (l 1532077)) (n4 (l 17114816699) (l 0x7002400c0010) (l 0x6f836c1ae09f) (l 62128917192781)) (n4 (l 84122371432583) (l 7584194605) (l 68723570810925) (l 0xf107703a01a00b0))) (n4 (n4 (l 12685107381) (l 3288703013) (l 0x67827c12208f) (l 1204357)) (n4 (l 7449747535) (l 4094124083) (l 11879686309) (l 3408153)) (n4 (l 0x6c835c1a60c7) (l 0x5f827c136097) (l 0x7f837c1b60d7) (l 12684992669)) (n4 (l 0x1f40de06e036c1a409a) (l 0xa4014008c008) (l 3539297) (l 86321394720901))) (n4 (n4 (l 0x23803c00e806802800c) (l 3211583) (l 12819243183) (l 0xba05a02cc144092)) (n4 (l 385069) (l 62128917192783) (l 15906480269) (l 62129856897071)) (n4 (l 0x16003081780a0020) (l 69826438291503) (l 69826438225983) (l 0x7e03c00f8070)) (n4 (l 13221666949) (l 0x660314184084) (l 0xda05d0270136092) (l 83572547584016))) (n4 (n4 (l 0x6b827c132097) (l 16846119067) (l 0x7883b419a0ad) (l 0x27c07e01f80e805c01e)) (n4 (l 2080563207) (l 0xb00488238118088) (l 1368227) (l 0x7883841a2091)) (n4 (l 85772107743256) (l 0x9b00f8064026) (l 0x4580ac01e00c005c024006) (l 16107462768)) (n4 (l 0x166037019c0c4026) (l 15906611405) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 0x7c83641ae099) (l 0x7c03c01d20e6) (l 15033172035) (l 17114325179)) (n4 (l 53332689952801) (l 0xfd07d03b01b80bc) (l 0x7e83c41da0cd) (l 0x7083641ae099)) (n4 (l 1677910023) (l 0x6d827c13a09b) (l 0x7302600cc018) (l 3408249)) (n4 (l 2056403) (l 11879702673) (l 62129856946225) (l 0xf007683a81980ac))) (n4 (n4 (l 16912769148) (l 0x7a82f416a095) (l 3490133) (l 0x66827412208d)) (n4 (l 5838675991) (l 2080563219) (l 1677893637) (l 15772336214)) (n4 (l 0x70834419a091) (l 0x940098048008) (l 0x7c03641ac098) (l 1695823)) (n4 (l 1433647) (l 99517413499013) (l 12819226783) (l 4228177943))) (n4 (n4 (l 52231030431767) (l 12080144436) (l 14362173526) (l 99516339626131)) (n4 (l 0x6d8274136093) (l 0x5f827c12e08f) (l 2056437) (l 17046986878)) (n4 (l 16108036326) (l 15771762704) (l 1532079) (l 3326269)) (n4 (l 3473791) (l 3408169) (l 3288653861) (l 368677))) (n4 (n4 (l 1925347) (l 52232641372183) (l 0xfe05f82e815c09e) (l 0x7e82f416a09d)) (n4 (l 1204359) (l 1859779) (l 0x6b02780ac01e) (l 0xde06c035c1a40c6)) (n4 (l 1812111379) (l 0x5d827c136093) (l 0xb001840bc050) (l 0x7e83841ba0cd)) (n4 (l 0xea05d02b81580a2) (l 0x73838c18e0a7) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 0x9400c0048008) (l 23891640356) (l 11745419407) (l 10000343173)) (n4 (l 8523341883) (l 95668720124038) (l 3424597) (l 22817685524)) (n4 (l 0x7f02780fc01e) (l 4228243495) (l 10940022812) (l 0x7002700c001c)) (n4 (l 7583703087) (l 33538661834773) (l 647245) (l 0x166037019c0c4046))) (n4 (n4 (l 0x6b827c12e087) (l 1433773) (l 1335363) (l 0x9b00f8064016)) (n4 (l 0x6f835c18e097) (l 0x1fc0f007783a819c0ae) (l 0xd604f025c124086) (l 1531963)) (n4 (l 3539315) (l 0x7c03801b2098) (l 3506553) (l 69825498701915)) (n4 (l 0xf804401e007) (l 3080313) (l 10939990040) (l 11208302727))) (n4 (n4 (l 2072701) (l 16712114357) (l 16040452263) (l 745549)) (n4 (l 139273) (l 14832738445) (l 15435874371) (l 9664552976)) (n4 (l 3539327) (l 1794139) (l 385063) (l 1859763)) (n4 (l 0x7f02700fc01c) (l 3244399) (l 12685025453) (l 16644923512))) (n4 (n4 (l 16912449571) (l 0x7002780c001e) (l 0x5f827c13608f) (l 0x6682b412208d)) (n4 (l 1433763) (l 3514795) (l 10469531676) (l 3506487)) (n4 (l 1728707) (l 6376005711) (l 4764917767) (l 0x7302700cc01c)) (n4 (l 0x1fa0fa07a03b01b80bc) (l 3440925) (l 1105927) (l 1105927))))) (n4 (n4 (n4 (n4 (l 0x7f02400fc010) (l 0x7382bc14e087) (l 0x5d827c13a09b) (l 1925307)) (n4 (l 68723570860085) (l 0x17e03f81b80bc03e) (l 13222035588) (l 15772467302)) (n4 (l 3556974613) (l 0x7083781b00d0) (l 15033172003) (l 0xe006e836819809c)) (n4 (l 0x7e83c41da0ad) (l 0x6d82ec13a09b) (l 25840603766799) (l 0x1e80bc05c02d4164094))) (n4 (n4 (l 1859683) (l 16980091037) (l 0x1c00df06d035819c09e) (l 3473689)) (n4 (l 0x7f83bc1ce0cf) (l 16644907238) (l 9664225296) (l 3359067)) (n4 (l 16845856923) (l 0x1e80b805a82c8148094) (l 3288719399) (l 3080313)) (n4 (l 3178785) (l 0x70837c1b609f) (l 1335331) (l 15906218149))) (n4 (n4 (l 0x1a40b204d0258128093) (l 14698602707) (l 0x6b02400ac010) (l 0x7c83d01d00d8)) (n4 (l 13356032135) (l 17114325151) (l 0x1e80bc05a82c8148094) (l 0x7003641ac098)) (n4 (l 204809) (l 0x9400c004c008) (l 843815) (l 0x77839c18e0a7)) (n4 (l 3391829) (l 99516339626117) (l 12617973936) (l 3288719377))) (n4 (n4 (l 18144022470681) (l 1925325) (l 50031738740763) (l 9463472261)) (n4 (l 0xfd07d03d01b80bc) (l 0x1780b805a82c8148094) (l 0x17e03f81e80bc03e) (l 14161191059)) (n4 (l 1253401) (l 1728595) (l 62129856946257) (l 0x68824411e08d)) (n4 (l 1105927) (l 0x1180100064028008) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 8389533805) (l 0xa4014008c008) (l 3080313) (l 1679437)) (n4 (l 0x7f83bc19e0af) (l 16644964585) (l 87420906365063) (l 7449600047)) (n4 (l 0x70837c1ba0d1) (l 10200834072) (l 7583965261) (l 0xa4014008c008)) (n4 (l 3375401) (l 8523849851) (l 11879702695) (l 0xbc04e826812808c))) (n4 (n4 (l 0xff07d03b81bc0be) (l 1677910035) (l 0xb001840bc020) (l 0x7083701b00d0)) (n4 (l 2080579607) (l 1351843) (l 11208417415) (l 0x7f83bc1be0bf)) (n4 (l 8389501005) (l 10201096216) (l 0x70837c1b60d7) (l 12550824091)) (n4 (l 2039929) (l 86321931657349) (l 0x7883bc1d20d1) (l 0x7e03980f8066))) (n4 (n4 (l 2007251) (l 3473717) (l 16040583343) (l 0x7c83d01b00b8)) (n4 (l 0xf005882b8158090) (l 3309935) (l 0x7303800cc060) (l 0x1e80bc05c02d41640a4)) (n4 (l 16108052592) (l 0x7e03e00f8078) (l 3359031) (l 87421711769747)) (n4 (l 1677860873) (l 1925339) (l 22012280840) (l 3211569))) (n4 (n4 (l 8523341871) (l 0x7f83841be0d7) (l 1677795335) (l 1859795)) (n4 (l 12752224440) (l 7584194637) (l 23891558436) (l 0xda04f0270136092)) (n4 (l 10134610055) (l 0x74839c18e0a7) (l 16040714383) (l 22817685524)) (n4 (l 17114325167) (l 13221601413) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 0x7f03980fc066) (l 16846135515) (l 13355901063) (l 483379)) (n4 (l 6510223377) (l 0xdc05e027412808c) (l 0xb201b00c4024) (l 3557072901)) (n4 (l 16174686381) (l 581699) (l 0x5f02f01700b0) (l 3408215)) (n4 (l 18143888220177) (l 53332689936415) (l 14027448519) (l 3195211))) (n4 (n4 (l 97316511015049) (l 0x6c82e4132089) (l 4228259887) (l 16980091067)) (n4 (l 0x7f837c1ae0cf) (l 3440993) (l 98965710602256) (l 3375457)) (n4 (l 1925315) (l 0x16003081780a0020) (l 0xf806402e007) (l 3391797)) (n4 (l 18143619768341) (l 2785300) (l 1794255) (l 3375445))) (n4 (n4 (l 4228341791) (l 1368103) (l 2617548809) (l 0x27807c01e80e805801c)) (n4 (l 3080313) (l 18144022437905) (l 0x70837c1ae0cf) (l 0xf107703b01d00d0)) (n4 (l 0x5e82ec16a09d) (l 0x2fc07f03d01b80bc03e) (l 0x7f02d00fc034) (l 3244349)) (n4 (l 0xde06c035c18c096) (l 1826911) (l 3195179) (l 33538661720085))) (n4 (n4 (l 0x70837c1ba0d9) (l 0xfc07683a81980ac) (l 0xf0070034419c0cc) (l 29140480991253)) (n4 (l 53332690001951) (l 1335431) (l 0x6c82e4132095) (l 1677795335)) (n4 (l 0x6b826412e093) (l 0x118010006402c014) (l 0x23803c010007402800c) (l 2483200005)) (n4 (l 1482805) (l 0x25406a01d00b8058022) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 0x17c03e81e80d803c) (l 1941739) (l 69825364451415) (l 0xd805c0264128088)) (n4 (l 6375989319) (l 6912925767) (l 0x70837c1ae09f) (l 0x7083741b20d1)) (n4 (l 0x2b407a02f016c0a401a) (l 0x17003881b80d8030) (l 0xdc05e027413408c) (l 68727060930637)) (n4 (l 1543675923) (l 12550840499) (l 3350935) (l 22012362822))) (n4 (n4 (l 303109) (l 0x7883bc1da0b1) (l 1269787) (l 53328528777241)) (n4 (l 0xd804c8258128088) (l 3408225) (l 0x23403a00f0070036012) (l 1302559)) (n4 (l 16980598971) (l 3277083) (l 1532067) (l 0x7e83841ba09d)) (n4 (l 0x7803800e0060) (l 1187857) (l 0x7f83c41de0cf) (l 3539303))) (n4 (n4 (l 1630403) (l 1946361877) (l 0x7302780cc01e) (l 69826572574767)) (n4 (l 0x7f03e00fc078) (l 0x6f827c13608f) (l 3506545) (l 10403094675)) (n4 (l 9597689991) (l 6510223439) (l 0x7802d00e0034) (l 3473719)) (n4 (l 17046683715) (l 0xfc07803b41d40ac) (l 0xea06d03381980c2) (l 11611185293))) (n4 (n4 (l 0x7c03c01d20e6) (l 2056371) (l 3506557) (l 3359063)) (n4 (l 680003) (l 3020201989) (l 69825498701855) (l 16980091061)) (n4 (l 14362001475) (l 7315365933) (l 7449485359) (l 11879686285)) (n4 (l 811075) (l 12819325087) (l 1105927) (l 1105927))))) (n4 (n4 (n4 (n4 (l 0xb804c8258128088) (l 1450033) (l 1417261) (l 52232641437727)) (n4 (l 0x7083741b609d) (l 3408231) (l 3342663) (l 3547567)) (n4 (l 0x15602f015c0a4016) (l 12819226767) (l 0x13401a80c8048014) (l 0x11800c8058028008)) (n4 (l 0x7883b41d20b1) (l 4094009381) (l 3473761) (l 84122371432581))) (n4 (n4 (l 0x17203d01880a4032) (l 0x1880a404a0230110085) (l 14832853147) (l 1761367)) (n4 (l 5838659603) (l 69825364451359) (l 0x6c82e4132097) (l 3506533)) (n4 (l 0x7883b41d20d1) (l 0x17e03f81e80dc03e) (l 69827243663423) (l 7449862223)) (n4 (l 0xc2051024810c084) (l 0x7e83d41da0dd) (l 10134659219) (l 0x7083781b80d0))) (n4 (n4 (l 0x1d80bc05802b414808c) (l 0x7c83d41d20b9) (l 53332690034775) (l 14698569875)) (n4 (l 16980091053) (l 0x7f03580fc056) (l 73735) (l 18143619751945)) (n4 (l 53328528793625) (l 1007715) (l 0x7302d00cc034) (l 0xbe01f40f406c)) (n4 (l 14698569883) (l 2007219) (l 0x7e02d00f8034) (l 0x7f82fc17609f))) (n4 (n4 (l 17047576702) (l 14967070931) (l 0x6b02d00ac034) (l 0xde04f826812c08e)) (n4 (l 0xdc05e0274134094) (l 1843297) (l 0x7802600e0018) (l 0x7803580e0056)) (n4 (l 1155085) (l 0x7802700e001c) (l 0x13401e00d4064014) (l 14966972615)) (n4 (l 53328528793617) (l 11879686289) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 95117487743109) (l 4228243487) (l 0xbe04f826812c08e) (l 16643981419)) (n4 (l 0x5400e00600288138098010) (l 8523341855) (l 3441021) (l 811059)) (n4 (l 22012362760) (l 0x7f03f00fc07c) (l 10940039198) (l 0x7c03c00f0070)) (n4 (l 3080313) (l 16040468655) (l 8389500973) (l 12685090993))) (n4 (n4 (l 5436399625) (l 843875) (l 12080930868) (l 0x7882c415a091)) (n4 (l 679987) (l 1614019) (l 3211591) (l 1597603)) (n4 (l 0x7c02780f001e) (l 69825364353055) (l 12685107355) (l 3375461)) (n4 (l 53328528777233) (l 0xce057024011e086) (l 53332690034719) (l 3408201))) (n4 (n4 (l 16643981347) (l 0x26803c01a80c8048014) (l 86321931657363) (l 47830836387863)) (n4 (l 1712209) (l 3424599) (l 1946329093) (l 0x7e03580f8056)) (n4 (l 1548349) (l 0xee074039c1c40c6) (l 3375413) (l 3556941829)) (n4 (l 42333143965709) (l 5838659591) (l 3408241) (l 1564735))) (n4 (n4 (l 0xde05f027c13408e) (l 0xda05d0278136092) (l 1417379) (l 3557007381)) (n4 (l 0x17003881b80d8050) (l 5839118407) (l 1351717) (l 16643981379)) (n4 (l 0x7f83c41de0af) (l 7449468967) (l 1335403) (l 16107044899)) (n4 (l 1409359877) (l 4228358203) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 3277117) (l 62129856897103) (l 0x7f83e81dc0de) (l 0xb001840a0020)) (n4 (l 69826572574799) (l 94569074278532) (l 0x2400600108078038010) (l 4764803079)) (n4 (l 0xfc06e836819809c) (l 69826572574823) (l 0x7e83841ba0db) (l 679955)) (n4 (l 53328528793629) (l 16913358972) (l 7315677221) (l 0x7e83b419a0ad))) (n4 (n4 (l 3309873) (l 5570207763) (l 0x9e04c025c124086) (l 1892455)) (n4 (l 16980599003) (l 0x7f837c19e09f) (l 10469859356) (l 0x7f83841be09f)) (n4 (l 0x2400600108078038018) (l 96217938927759) (l 0x70837419a09d) (l 0x7e02700f801c)) (n4 (l 0x7f83b81bc0be) (l 7583703057) (l 712787) (l 0x29406a02d0138098042))) (n4 (n4 (l 3506473) (l 0x4780bc03e010007c034016) (l 18144022470673) (l 13893165199)) (n4 (l 12819308721) (l 319523) (l 0x1fc0e006f83681ac0ce) (l 0xf107603a01a00b0)) (n4 (l 16711622809) (l 3227925) (l 3473751) (l 7315234853)) (n4 (l 0x7c83841b20d7) (l 893035) (l 16174686383) (l 434227))) (n4 (n4 (l 0xfd07d03d01d80bc) (l 3342703) (l 16107044971) (l 3556941843)) (n4 (l 0x7e02600f8018) (l 0xbe01f40f403c) (l 0x7e82f41760b5) (l 23891640418)) (n4 (l 29139004497941) (l 0x1e80bc05c02d4148094) (l 0x17e03f81e80dc05e) (l 0x7c02600f0018)) (n4 (l 16845889723) (l 0x7883bc19e0af) (l 1105927) (l 1105927)))) (n4 (n4 (n4 (l 3244397) (l 3252619) (l 0x7883bc1d20b1) (l 68723570810909)) (n4 (l 0x15602b814808c016) (l 69826438291535) (l 12685058205) (l 0x26007001880b8058010)) (n4 (l 0xde05f027c12c08e) (l 2007267) (l 0x1f40be05e02ec16409a) (l 1089541)) (n4 (l 14832853203) (l 0xee073838818c0a6) (l 0xd806b834818c096) (l 1105927))) (n4 (n4 (l 1957999) (l 1925283) (l 2056419) (l 0x7c83d41d20d9)) (n4 (l 3424585) (l 0x7883bc1ce0cf) (l 0x23405a01d0078036012) (l 3539287)) (n4 (l 0x7883bc1da0e9) (l 15436374118) (l 79174032212100) (l 0xf107703b01a00b0)) (n4 (l 86871887822876) (l 0xee074039c1c40a6) (l 0x7003580c0056) (l 1105927))) (n4 (n4 (l 0xe8073838818c0a6) (l 15906349229) (l 0x5c826412e095) (l 3490135)) (n4 (l 811043) (l 34636831121431) (l 0x66827411a085) (l 7584096337)) (n4 (l 12819341497) (l 2056427) (l 1106053) (l 13355835527)) (n4 (l 14967070875) (l 1543577607) (l 0xfa07a03881a40b2) (l 1105927))) (n4 (n4 (l 3539313) (l 0x7e83741b609d) (l 16912449603) (l 3391845)) (n4 (l 3277079) (l 0x6f827c12e08f) (l 12819341489) (l 3288702993)) (n4 (l 13355786375) (l 15435874339) (l 0xd6067031c184086) (l 0x7c83d01d00b8)) (n4 (l 3391869) (l 1925227) (l 1105927) (l 1105927)))))) (l 1105927))
set_option maxRecDepth 524288 in
private def pNeg : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26347aa842486870af4642424b849674546da8315211a0d0c0e18183391a77f49d6988d14da41b43d28263233a0bec119888c85f71054c7a82fb172266949e69aad15ea375485a898d1eaa11f2131d6dd042667d4ce29ed5046639249f24183b91a77f44aa93ad0306098c58e4183adba0b340c1827d32fa2fb4df690c53e7a0bac18d4213adba704212dd3ad04b50baee1285e485f71054e2282fa8067147401941c385d6070a0f9d45927990aae6be82aa83870d0c1258955211a6cf4b6e81c30236060e1669f5d3a01070e12581c32e3a0d0cd9e9c45211a5b741668f2904fa75c4a9e41c386866cf412596dd062a255484682cd04fa67d4cbe99c517da3b94df68c851b0a62340e18dd505ca25d4f0a868083874eb4c7a9cdd24fa070a1a1c24b05d60d0c0c14273b88a046a0c1c18336fa4234139811b082a07ca139c273030647f40f687c512aa4234109988d2e3a14541999f5d250a7af4ce299a52a6a73546d68c8536123ca413688b5089a38741c542138306397413984451f9a36d418a8955275a42349b29ca514da1454199954d20da1e9494299c52a6a084c4068790830774b472e9d151b6a0c549d68a6d11da58d418543439b6a72341a184ad32290d0ee468db5068664521bddf712ec90e6e7f29394868736d47e6824b05d609cc1a18383062a4eb453696350f4a41b40229c8d074a74540ba9ca5360a0e6c1bd92e5067a4934bba82dd2efa0b7418a93ad14da0114aa6908d02ea62341b586ad0306392428a82e287376234aba839b0a3a0e4a1cdcb91072711f4f86438bb4aa36621c1dc8d3bf90d0ee46824b05d609cc6da8315275a4234c8a9dfd394a6c14c468a6d11da011483687a506860e0cc7a851d050611f444a86fc8707105428a838306650d0edbe851506660bf4aa28ad5068664149fa847d31890d0e28e834331890e0e1b98f9486d71714c964373b12a2242115c415283906ee0dd977c84e70e94e8a8db5062a42340ba8273187a7234115837306d6601419e837a845706749d698f504561db21bdd3ad04b678b2139c315275a09ca1b9db7d06d761749949e7486c718942aa87cc86b77b54546901086a76df4f3a41f383e63b521a5c2653a39070e0e18a6c86874eb4c7a847d2e1a371483690150f990cee28a8333b6fa20d2195cdad3161000e0018e84864719444ee42cb951a48f4ce295452a6a49b4b948dac86376234aaa427b8a7a2f72175c2eb049609ece8a8db512aa423418d9dfd12da555428a8e352e6a7af4e3299a517da1ff40ae9d1d0596207468a431b85d6092ce8a8db5211a255428a97353d7a7194cd28bed0e2a67f40ae90251a2a2a1440e9bdd311a0b2a189c2432aa90c2e9729e2d1b4a2752181daf12e690a0e3d2828285f7735438a991085e75b749f29e9138210baed90824a85c73b54d789c3485b777a45ee959d247a0af4aa2926d27c90b4ee8e8ed515310b2e132803525ca55d2161c81d04ca4b9215dd52505673e540b04033b27a00ca155c42d0f990a8edaa923113a90a6e36e85e5394a4d34c8a427bba2a0c549d6827b3a2a36d45ce829b0bca4d34c8a9ca5362909aeb6e9b8c850758d4ca24263b84a098a125c24b3a2a0c549d6826b05050a6e3d28293862a0a2e9d68a6c850736d4c8a9d1504960c549d6817514da1e9436e9d9d394a57f2139c273322a729413dc2530db909ce18a93ad04d74d34131c5e504a71e94536424bb10a092ce4683dd1c6a74546da831504a64eb4e8e8265006a4e74972825bac6a29b2129c24b12da4c1491e954524da10148128a8516e108ee76c985c849762141258db504762b14c8a9ca5360a745418a8955275a7d74536906d0f4a58d4129847d231a4fd451e8dad2a6a6714d6a9cbd04b64e74dbe990484b74b94132806084a7651423e853d231a28f432e8dad0b5a54d444a99c507ba2a3471a8bdc849736d4efe988d2609090e4b6988d3bf908eeb6e908d3bca6e349c8422b845608ce3d29635112a6512115c183040600ec1ca82dd09ea5dd4f2e87cc84470b74bbe421bb88a4592109c315037a11f47629b053dca4d940dd977d135a0612105d8450229060e692818284071214e6287cc83f731344fe86ac83e779d4d7841ebaa5254d2029c0532b99078e5469d1c83b7709482e41d388fa40f4ece877d26b9072e8b28f1083871e94b1a9a8c81d703ac91e41bba75a6234536954d325906ce3c4841c835764741a686ac834773d409d419b923232720c9d09d0689062ed6e8c14830727f4bba417b85ba1ab20b9d2750ea905ae9a287cc82c724f41b8415b9a4a054e926803a829704d41ca408b970a022a0a1c4f50f9904eece68305072904ce09a967c82572c54cb24123860a6fd41ca411b92da7234b8e4113b84a0772085d2750849040ee46993481f72e14079cb1521c903aeaa28e0481c76b741a240dbbd2276d2069dbf5060a030a065ce052a8a3fb2061dc25072902ee4b683051a6902ce2ee959c81570ef4e8e880481475b744128de52012107204dd6dd0127209413e408b835a1092041c825085101eeeb88ee480e7509452a806ba97a26f2031c64d20b9016e85a8053ba3a3b62025c2d53799010e93e9c0d3c2900ee722934d149900ce1ea802baeca3b94ce299f51919008eb9e983880372e5478e8ddc802710546ea90b500170234001d54515a9) (q (ReplayFast.packedGroup 6 0x69e4d12874b060a40d4e2698390ea628b42b494ed264269e4d12893102c262c4d54830530721d4cd3c98f50a3a19ec0a28e0d141238b4ae69aa50e763c0233ddf1900da4ef433d8ed48e974c8449881613e7a1d2cc2e9b450e851d4e3fa877537ba099408947439d222cb4e168bf1131242d47aa96bd0d961d0a3a5df3d060a63d428e96e50bb22d240a2826502261d0eda6819d0eda11b437d80148dc72e14365471b86620ce438d9035389a69e418285d90dc51c6e38d80d88dc728b42b494ed26426894498816131625994e2686e307f11cee50489dd32d269e4182816d0faa01b468a93bd01ea5454952956d0cf67ac2399c06d1a2a03d49528f688e576ef4c1e813d060a62c40b0851500da345439193bd254a7b540c6867b38511c8e0b098b10a3a63d4182816d0faa01b468a93bd3e9a03d4952956d0cf65be238dd035344a7134b328a2d316205844989a79073215a42ec9211016215640a28e0d04ba1d841b0830500da34549de92a5379219ee17286d50cf64c52389d94d3a6a6114b629705022907ee16e942d122a07ea371da790dc63942291c3bd0a463272385c9a501fa59344aa974d24aa025451a8efc8e0703f47aa905c8df76514ad484f50de739d425d46eb8c9a59f2371c2e5363a1b540368d15277a7d3407a92a52ada4c546c298ed04da1944a9893e10b9a237437181451c1a5974a4e84a08dc709345f898650bb51a2e73a868b3c291b6e01d839513ea6cd4f0a80653d2a4b82369dbf5060a1a4a365dc2521c91b0e16d8fe508c1050e01d8395268a050a35dc1451c1a099407e81dd21fa193473e95cd09963d5468646b3b4f260e4355ced5204a0b94542801b1da11a8e4ba9da88d3725d4cbc469389c65c541da83cb225a1f34345c4331cea1a0e0329b348677423419d467b9b0a63b2339dd8520c919ae07e8c9c8c87190c7f28035388a190cc528d1d126a416492a454b970a2c54cb283b521ca1b74bb6854a8cc77a949c295a48cb723149bc897d0729194e8229ea51b91192e2b69ab88c87711401a80752a4a48f48c893f10306629231dc27306da01b2319d83924a90ecee2283b2895761f425543cb860a0f2a311da050c450daef62836a8c2723f4309462b91fa6af4bba4623979a1a7230dc5ed0d39184e26a869c8c1759d4ea6460390fa35722e9d58d0ba5172eac685ca8bf72fb434245e3aa8a178a2edd9c50bb517ce586809c8bd713b404e45e3b80a02722edda9508e9174ef2a9edc8b975d547ea444b860a112a219d4f508650f2e0b283ca80872f94021436bb96a0daa2e1cab53c8916ee43a8f748b6721d435245ab9f8a2bb22d1cabd2429166e55e8f2c8b2717b43c6458b82ea57f22c1cd7d030915eef62992c89974eb426544e3b7ea0ed4f0a84e313ea21d40ee457385561f34f8e90e48ad73f94ba298ed3e7a43922b1c6dd21ca16f4155455bb43a79922a9c0fd1cf9152e71e82aa8a876e14f96442badba10aa29dc2ab0bc914cef968edd273914ae13297450fd9148e132974503b9146e086905c887714f421d4513b15a55f4976450b936a1092281c26539f913ee66e847c89e739f4275d0fd0bc9138eb8a9e151bba39d4f3444db8bfa05f2269c2e500350a6e45e8a7504fa4ed414d99f489971e9495a8a6c898761b49d2801a89774054a3e44b3adba18f4668841c895771140b199bd10ca40943c290cd16e22fb4d1e8b451279128e0ee83951f5a793424dd3452e29112e6ee9e15277a27d4225886c89270e544fa9e1489170b2417e4483840a161223dcd7134d9058e0c6893502c511ce4368fb13ec911ae8468e7c88c745744ae92252b8a6e9437696153331116ea5a89b088a75574dc643db87b620b2225c26503b9058ecde987d02c5110ef76932488774ef400d4433b45a39d452e9b34885725d471a917088476b74872441b936a4392209d715255a006a205c915296a6f32201d35537990fee4b683c287a706544ba83d33b690fcecb283b51c7a5db419a43ebb5ca29521f1c2053bf90f6eaa28f4487a76504e4243cba68a07744fa92ad36690f0e3ae9934877749f41b44333b79a46720cdc19b18e9094ef168da525c90e8e51e88250745078e01a81e2876750740c1da3d24a90c4ea9a829bb38a72f2125cdb53a2a08cc125829b12aa6214189908d03050a6ee8a8db5062a05d49d68a6d0f4a0a6a125c315275a092c12983b28497679418dc38d063508ce1198db53a2a092c1499635062a1e941d9831b02ea0134afe96553c5a1574efe896d06650ece0ba829b85361b74ece95fc83a7577448c8c7486670ccc0e995548667013484698dd06664674e2283b28667779417983332ae90ece8e09b9c875747d432c43a395ca6b2413e4333b6fa573457a9ad515aa6694ce295450e2a67d417e8c09191a0ccc9e442f3bbca0bca191c495396a5df2179ce352dba084c17999f5167a65f4ce2954517da2a34d6a8f45161a74745ee95cd2bba6d047ae8df52b2a085473682ad346a0274fa2837d0645074ec6c98048467092c6da8233009a0c6e2ae8584846708cce469b3d2dba0c6c9a68b9d3a2a6cf4fae8315211a4eb44aa8a6d20da1e942f29d01131a20940e9880c814728f40514393b37a0bca1c5de1d0b190c6e08d8233849636d417dc55d3bf9098e15996ac8307145428c973901a10dce1b997648387) (ReplayFast.packedGroup 6 0x238c2699a1491d7232c28a86a311d649f4112946d11561db2475c8cb311a25b434588ea91973f1446548eb92da623446988e3bdd25c5246dc8db056a5d943599aac91b745d4269cb59277a134ced448d3bd8a2ad4d9a48cb9afa41740ce48c3806a051245dcef118e91f6e3ba8b852789176e0da826d31021a8c71a93d93b5209546ba8d8d331a4b342ed8071355a3b94c4a9d4134321ec4b1e87db1a29176ee748f59014275648128cf5009221ecf6a92f50bb515ae902837d28526ca243dc56539da48e2449c5050ac51eae10287ab291a08cc82e90fd1a791eae102948d20ba43f477e48a3b79a415486e478b8f9a5c0430a81dc8f071e0c3c59d8d387a228cc7a851d2dca281425e8e8d251a49f42ca85151e624a3493e9f6d098a1eacd928b59277a224c69a994510f633c23d5d28d24fa21ac4498d3503f6056ce244893a4fa2e740b688933a523c54f569e3514aa427411691052d0a5212399d14134f222e4ea084410e6519ae1e69084867700ec1ca861521fa13d40be8d3d22da1f323f5c6b315e90dee1bd90c491471e0c3c59c3d3eda131428a88a30fd634d405d9bf50676154419e82551aea3a349468279097a6514678861503ba00ecdae9cfd05ba2a5457e9c491a4a1d0e3518a0486771e0c3c59c3d0fd634d4dfa80bb11466ef4fb6983d027a13142b29ced27ea12f419d8939067a09546c68e8d00924a34ca29f3d19e21d0c30a856d0cd50cee3c588a327ea12f47aa8783387a1fac69a9bf501767634fb684c5173a165440e8939067a6514678861503ba6d74e7e864d152a78346769bcc8fd7228c3c58515377a60f409e8e3534b2228c3c587830a11228e3c1878b387a7634fb684c506ea228c3f58d3501766fd4429984106751faee1e85150fd61eac2b59765056a12f45c28b150db915ae2629f6d0f5614ecc4a93d10f62224456a8d150a5a2554a8a833d364a73f42b594ad05aa71248d6984109e622ce84697348ad77db426288ab20ba46b487e980d38920e9473e453b88aa5d74c20853a8fd770f428a9bbd3eda60f409e84c5103a1fac25e8b85162a22ac11299448fd70ad4bb29aad1dca4f44e388ad50fd614b412a8d751b1a60c43fc9a7d02aa7cd44ae91950ba5228e3c1878b387a0dd4fb684c51eaa22ac45188531a69228e3c1878b387a1314fb683751eaa22ac22a851511461eac36e8b15097a0ad42b547ab81fa5234d929515236253422b5d765355a3b94c4a93d1228268643d88ad50ad63454c2e9d1d2a2a0cf413287ab364922aec20856291470dd440e8f55387a1454dde983d098a228c25e8b150dba43942b180fd2dea5234c069c49364a2a548d691b136ba0f9419e930091470ad4b5e8e552eca6ab477293d12282686456a8fd93972617412a8d8d19510dce21e82b506e5226e69289fd3891224e67684250eaa3654181d08d06064092445cced0849220e13691c490f76b9430a811c90e72c542b18455328921ae78690ad0d1a2bf41d2920c90c742b4346948490b703b491a8dc91e1a1a34cce9a452909214e18281650e35212e15a8c848f171e2c9784843802a4a34c02483b9f7a63b2419cc3d101a1eec079482ba9621f8a411cf552611206eaf094ec90273e546f4806c901745546424803bbaa33323fdc25508791e6e7ae879a8fe7523436e47eba1aa2f1491247db8ff269f4c2a9f350fb632123f1c30537ea4c544fa83948fb7113445a8ce08fa70c14dfa81128f9703d443647c3be7a36b23ddcc3d170a20323d9d48d3d691e8eafa94950c911e2e81a94ed26421e2c1a8878b0f061f5419487a33aa11eaea469cfc8f471e0c7b8479b92ca49523c9cc550a3119ae0ee866b39f91e2e81a94ed26427134d3c878315d11c6e30a81128cd75d1433547838f061c6cbb88d35006a76343c59b7d23111e2e01a87d50f164d22379d84d0de51e2e28e84bd31ea00d409e9d1d2e8a029471a8375162a2e1405a80fd18ea07f4b9e893134f25c649f29f4d363a5b04ab68d148f073194336871b2ee234d401a813d0faa06e438d8f088ef73c343aa47739eba1514e8e87c48df71fd48fe8763806a6f7238dc71b0ec61becec6470bad5a6b54c5883991ec11d4e2ad895c8df76fd418289a518321bec1ba80c302260cec7d693793e7a2c54c269d853d2a1d4a37dcc19377a60f409e8c650cda33a4dde983d027a31943369c210df64fa43289aad1dca2c94c2a826d307268649d883991b5a758464e870b36491dae28a97648ec71364dfa871b28e114ae29595dc8e376fd438d433bb84a044c19d875b9f5a0e523a1d8b11262282239dca3d27ea285233dc2b52ec91d2e5c28b150d951beee109f408e370c144d2871b3b1a1bec1ba9c2502260e547d69379345a7a54ec2934535d20cecf9e8b150ea712f416c830505ca25d498a8a05308a27f44de9e3486770bac365840d0d7752b4e244523a16a1cae57a9ad534f20e643c493e48df76ef4c1e813d0df670e437d87508e4707747d693788df76ef4fb6983d027a1314c7a851d2dca281425e8e8d0df67cf43918ce53daa62c449883990e565c22391c4c53eda5b9474698f5140a147425e86fb3e7a6ef4c1e813d060a1c8c2b688190ada07f4b56930d3e7a148c62e9b2506761aea391dbbd307a04f449885150e451c6e19c83310e360c1481a9c4d30721d4c516856929da))) (q (q (ReplayFast.packedGroup 6 0x34341d2870894b77d74abc4b4b96326ef45a58a5b0a7a2254dfa93ed129a7d745b9c3f52061296e2e29b75391a1fd41fa8c5514b65d14e12877507262534fae8b733a6a4f1451e8b9b0bea20946f281e5094271525cddf5d391a1fd41fa8b8b196a2e4c2508124971715744dd4b93beba0a025b9dc8d36ea17141c9894d1d8a4fb45b985f5172601345c54b93820615745c54b73b91a0e4c4a69c250eea2dcc8268ad117172d0c65a4393b11a78525b9dc8d18aa77945b99e15072625325b9c3f518aa1574c468cb5129a0b34c7a85dd16e607920b5d6053c292e0eb02894c94b772340ee8a5b170632d40b5988d14c7298c4a64b838aba05ae5d290ed076a5c54896816a94b713946e69265278a4fb452d8cb516f715741da4b63884a7674b3e4b4b96326ef4e468a8303022d2cb969cb5297a2d4c5b1894c96e701ec6ea4b6ba83a1b025b1df5d27da0fd4cde8ba096972c64dde8181391a2e9444a8b4b16a62d6e59d894c96877d741fa8415168673225a9d88d0d052d2e44a836b311a3c545954b438fea0fd4ba2957896770fd4812818d20b22c6a3a9c82507aa1d4a599d6f515ba1b72595c8d100352c2ef028b0a9647225401d4b1b8fea2dc2589d4bd24fa5cb2049c5f501264f12585d3851607130459c818081272acc0494afbadea2bcef5286dc95d73c14b9a475387ea31543a981e4955720941fa8c55155501ce9be80728ea71d4cd7e4ae3a91a4172049c3f518aa024a1a9cc5506a52b6e3dc9ebc95072a0c2084a6b8dba4202569c3f518aa3282541d09d0efa2a0c5698a6a95072a0c55d8cb5071a4134569ca830bea1df44d683f518aa1764f6a9d7104fa7044412877501e64f12565cac3031a1762561d9f911221fd462a9e7536fa0714102834926d92aee2ad85f495671ee4e2a4aab9bca40240f24aa3882a76d22adcc5507ea1e4e65087932ab9278e28e98f527da31349e24a9bb91a040c1ca988d0a7a6c244a64a9382c23752541ca730efa1c744d690f50fea0fd45418425379a26347628181152632d40d693c51536413408191fd13c61dd49008e350ab666143ce865d09424a549f69f5d3c3a44444a649e393c616122add20127ea15b42ad8a3d12b92a6e84e877d06892a4e38e909d0efa1094762898d0b2a437462693ed14d62a2e4ba98f524123752541c75d009a413465a851515064fb4351d8f50d452a0e0268cb50a2a1d748268c55189a4f1415a851d2eca6254448851894e729cc53dd88d129929ce2ae8a63196929ae1a2904c94c70fd420a9db5031a1e4e448879294b7065428a86a294a738d48fe4a4b99423344e4a4a439f0276d251dcfa53c9128ce5188b15076a1b7471e84f09447288c4ac4a2b917a1d8a511d6452b5228c250dceb53c3a0072509cd3d04663bf2505cb15076908ee11d94a48e0729d413887033cd9280ef0e98748aa7154c50a49fbbdda39f226ddeed09b5042ed2681ad021527ce212967d26aa27ae2fe94b893c7268c82e49dba91a14ea271c30509c5104ec2082250825066e01a8e350335074e62e8e3503a5274e62e8e350155272eb7282553209270e85a8c6893770134c9a49b39d8a26f24d5d0553b3a0bb42c549a3bc1a266e96294b88497111469e824b1df9264ea569bcc93173954c824983850a6654a42497b98aa79d24b9dd05190925aeba2827a8ff73e943fd4963a77a47023c1c783311a176c4b68b9d0b2a256ed8a993492a7633452a494b92da250ec46993492775b1430d49338ad24954324974d18e9228e45184248eb71d6c089456b8d96076c399d1350c711a0e3419e148007000c68a4923ab623b52165c17d1a7a45b414542238c466424f6282230c55244e6269e3487772514e8e4883828a070466a45db8f0625b42ed98f52dca6234441892b0776244cdbe87013d7a43a47049b7d0595244e29a892924590eeec7a851d2dca0eecc9286fd0da649f448943bb92460eea495d46d24fa234a491c54b002a06744944883adca1474c7a87d5134a220c491892b24fa382496e93ed0a2a15ac399492b91a60ba2491c6fd0e4a49f448dd28d2e29220e0fc89a50776220c93e876d2c4a51b45c288aa9107234cb8a854b10850eeec92943d08da1bf41dd872488e760e4dee47338a2a5b94c7a8e350e6611cc4819a791172220a489c5152dca1acc2b59ebd0e021e4cdbe824d23ba11cce9642cb8d667af438047eba4fa006a441cd613a8235d476a90252c7a4b3415e852539d20124952860b11066282485c6b33c3111ce71a9aad1e9a66149ca826d036a59a43fc9f4d2c7a6994239490397025732399c51531ea09342b2843d261a7af4c58816112621cca2edc783311a176c4818f550a2a242cdbe9d689217242c93e87eb2169240e2ed8783311a25b448182ca92171a8c6ce4903a4fa14543518d9d36fa24e247dcf9511e7002cc8242cb8a2a76a435982e5355a7af4f0a97652e6a6f14471c98d11d7423468645db8f0662344b689a53bfa08142ed88eb0f0625b4c469dfd040a145435188e324fa02b4112876d3bda5894a3687cd30822d642de9da90bca4ef417288db93ea3252471c68b11a6238c0ce8b8511b5134e429984091d71e0c4b6988d3bfa08144d288eb0bb7176c26942bb85762f722edd27d0a7a1454351856b1c1277b496e93ed1c6a54545ee85db0595134e34588d30a2a) (ReplayFast.packedGroup 6 0xfd44b68abb196a0e34b02904d086677f2551c3f515450bce2fa82f3209a0e342adc55b19690bce2fa98dd05e62e74ef29b1515860bea179cc5512da72344a691fd05e641341c680db1969064e45185f507ea064c3ba8a53038a0814c8a896d391a25348fe8b090be5294e529845316b5294ec9a9c8d14a62faa229c3f518aa581465a85152141064e45185f503263d5462a8ab304d52b0e1fa8c551586114a0c9c193209a228c2fa8b4b079a43d45d290ed1746008c54d9f3d278a26f40d28753135a278c3ce905d196a4a5436284f10aba0da254dcb1500471eac0e287f50d961b748fe80fd006a6df4dee80230779064e5a5819315062a6a0c9c3cd174a1df4d6e8653137a6ed4a6e9a2d2a9a52f424a84e50bca5234c5a84cd066a651254dcb4b079a2e8c54d819317460f345d2972d068a53746e49e8d10012a0e4518b4b079a2e945418ba3153632b41a28c150dba4274b4283851b912a6e0c989bc950726342fa8b4b079a0fd45d28c551eaa1df4d6e865303ca26f4dda94dd38aa52f4c1c98b53c0a36940e2803b0df5228e5a588a315064db4ed28a9b02fa4ad45b5967d026a645254dcc7d16d6645258dc0ed1a192a0e4d085d891472d2c4518a8326da3154cf49ef5143a0f94c58919134f260e4af08b1b0efa2a6c026851919692a6ea8a806b196a2fa49f681031536212cfae8a7a95372e949e28f0d1b92349454d988d16862532035c55d02052f0e1068754963772341e687f516d62c6c9da9bdd17b625349de82650c9a6f1448a8bc32e5a673498a8c450fd92f0ee4694bd03b92a0e5a58b6b15061c743be8bda95072dac5a59da5114672341e68a830eaa2f0c076806a96d701345b58a62978755f41e68bdb0eaa6f140768bc3137a68b49704b6bb13a1d74026904d0bb632d2541c3f5150649d48268433958606348124a83914672345a5957d079a4f144de9a2d396a52f49708bc3150632d4219894d3eba2dac1728bf2886758142194a8398aa145415a8a82978731544c68f25196a1454541d735261a7af40b09839383a2c6c17293151299228e5a588a3196a47f45418f5517864db410281c50df62b2ce5e904d073226d493a87750c124f125e1d1fd15062f0c565904c97871df47aa804d1e4a0f345d289b524ea4d543ba9bb51b922f0c1ed94dd264a071418898b495070134792957d079a2e945ed8755122a17f41068dc91596413499282f52c0a3994a6e834491476274451904d16772cec3c1894c91472d2c451877523fa38d45418093038a296c5f583c295071d745ed8135122a0f0c5418a5b03892a0e5d28c153c0a4e146e44bdbb79a415421248a38eba16545a583cd136a2f2c28580ed11452f2e5d1864d122a2f2c8724b4b96326ef45a58bdb150632d45a9896d07ea31543ed879332291f6e62a87db12f64db23edcc55040a071437d85152bd12d4e5418a6394c632d25b5cb1b388a2daa06dc3f50eba17d4569841501b517ce71a87f507ea7d742f945eb9eaa38d43fa83f53eba17cc2f5918131622fec2fa9275278a28f45c94bfb87ea315416681e494b747f471a87f507ea623452d418b840a64525cdc3f518aa1e4e3ae87930be9024e71a87f507ea3d54049936d040a2e6cc8a896d03152e6e1fa8c550eba17d4dc682cd35fa7154aae816134f22244eda9735363a1daa5e1d9e91c6a1fd41fa8a1d311a2f0a049cc5512f767a44d9c3e51d412a0e5ed8b4b16326ef454189b287b738d43fa8c5518ba0f6cc744beb8fea0fd44b68a5b8df6253452d9cbc87b70f6cf3649b3a3fa26cc3ba8beb071a25ec60a4beb871a2fac9c68ad10aba6dd4b30818097d72fac0499bb497d738d43fa83f5012606044de8eb5396a52f40b5818b929a7d74abc9c8081276dd47628ad0936726ccd6e89b5012526ce1c68ba31366062c4bdc33d07ea25ec81249b3871a26f44d99b7517d52e8e24a84e521c92c2e5d28b0a97b72c64dde904d17b631542ec9ed53ae2084c3ba826b1eaa063444893b106a62e8a5edcb4b16326ef45418b9b17b505ae4b6816a97b717d42ec8bdb17f66bd45a987da97f73d5482685d934f22bd40c69059278a6b145fd94bd092a13945f18cb51807147485a4be3809a15742f2858528aa41f45f14bfba78a1764d3c8af5137a26cc85a9b750a3a32d45f9c04d17d715745064bdb8bb22d4c5ed877497c71bec0e24bdba09a1764f6a93b117562e8e0e287ab17452eae2ec8bbb831a416437d4b53b8f247d4f6a91fd0fea0fd471a957917ba3614fae853d129a25b45a9818136ea0e4a5a9c96d16a52e6e2fa8b4b23fa2c64dde8a830fea0fd48768b9b026a6f14b62861b17762eac3ba4bbbad8a193416a90e509ca2f2e58a89bc92f70634448897a975738d42ec9ed538f255e48fa9f5d17ba25345a9c53d16a52f0e2509f5d12992e6e58c9bbd169647f48268b9b1d8a06042ec9ed538f20e648fa8bc3175626ac9628bcb17761dd25e5cec515062f2c04589bd17a7125427280b497973b144518cad0db92f0e5a591fd209a2c64dde8b9b0bb271e48fa9ed527623b140c087f518aa013438690dd195a2eec3ba86dd01fa0a54f36936c97771fd41fa8e352af22f746c29f5d0a7a25345d9c96d16a52eae0259bcd0eea4e3490093c497372e6c3ba85d93daa4ec41cc9201278a3c3468683a5174767a49b64b9b85aa)) (q (ReplayFast.packedGroup 6 0x34c7d688ab05d6376e246840d3711374e69289fd3711372e68d80489b87779450a4dbb8eba040a6d9d0291a463db26d5cd2b1a65368e19e9b5c9b37123484a4bf397e676626c9cbf315f1362e5f98b889b072fccc944d7b97e626e26b9cbf30eb135ae5f987f89ac72fcc6004d5b97e65b026a9cbf30de1172e5f985ca9a972fcc2c04d4397e641c269dcbf30ca134ce5f995309a572fcc9f04d2397e6756268dcbf30141344e5f99ce89a172fcc6704d0397e63d6267dcbf3336133ce5f99b7099d72fccb884ce397e66602231cbf308c5336e51e88252189334e7c285fd0ea90ecec1c83b288472c542114ccba92a36f47064cc3936a34320d9c8251bca28f40d94cbb8d8a7432501d02d140532ce5f98a58995724546864ca3879a55f47324c9b912a73d45a94c93859a7072645c8bd14ea79b211ddb7d006a08ea03dc2cd0a2a29d4e0e807b1941320e16e89fd027531ee68e811098e72fccc484c63917a545466691b1130a318a635d1b1130a711445e951527723334631c35918b710ccfae91910192314ea8a9f5d126246446088bf332c1312e9a682953d4a4172621c491184130ee5f99448979718145e5478b860a1e2a34dd8f50d351b6e18286da98676234271475bb84a1d6a615ca252aa10daee46811286470c8c1b58c4d0b065df20adc89502b51f6e8c89418954777345514bf397e61f6a611dbad0211306e7828ccc98272074b8a4bf39d525034bb48bf320a12a6e1028a9a98170814a469dfd18fa092a5f1c5bd353125eee7a83948f2714f4a2a47db827a00a45c69a19027a2fcc39c4b5380765b4254dd48d0495024e77e8b6ba58a162a349c98d1a192fce5f9813d0da22fcc09e869303da703452dc90b0fc12fce5f982428c6718cc7a64bf397e66a1452d9dbd040a37f4c709ef5316224c45b5809294b71a4c0f6837d240a2d7452d80931e0a333454d8f4c81272fccd428b8d16ba32141668c35131a623400e809305ca20741b08f4d34f2302252dc37d240a2a6c0924093b6027cf4cb24bf392da62345f983c328292fce4b6988d326a62740268bf287b702d4565c64d1a19298e4b6960513751a4e3499a2531626c04f9e893114c60d8440e9bf528a91a4e3498eed0279298ee068a628bb752341754a63971a2d74349813d186a298c1668a8294c76a1461a8a630bb650525f9c78318691a4ee929695311a1b4a531ca63027a1a4c61a8305240a2e345ae8515199a18d4d0c988d078621a2531c6930da12d0e9bc81dc96d73c14a144a839dda5ba464249e3b78a3252349c3053a4a5a54e069bf50d251d4e1c69934953760e401a925495674fd485a4bfb94ea102214dd6dd05352b4e041882514e76fb48c084808bc745043c0962d314a7574a524abb98fa43f444a81dc95b709543ce9904970758b45ee4993922a264a5f5d8ed316233925b9c395118a25f45b44b0bbae2686416692e931d905eea2e891502f5016e71a805a95575234e864b03a9ba6334a12493b8eaa1094ed2893a8be7673498a4a7b9eaa7a7237dc9b520b92d6e10283828ab7245421244338866104259dd4b937992d2ef569e348c07180ceaa4433886632d45a5904d167610cc2ad48a3a48a5082219cb4b209a0fd421988a33bfa58145ad48a392da2d6a5cdc98d31d92d2e58c9bbd16960e345cd8cb496972d2c45184cd252a78140e2833d16326ef462a836d1d5a7af4c1c86fb02061fd45b88a7a91472d2c45185f31a0a17d458190451d2a1dd49e28a3d1555228e45191fd16960d1419e83f518aa517458189c5252a0db475690493d79228e5a58b19377a228c5858b73269a04d44b686ad129a7d745f54b7396326ef45a58b0b02da228c5b990fd336a1ab45c18adb19692c2e0b6833d18aa2c0c58589c5038a4a541b68abb1d592dce5a5833d18aa2dcc5818b0b138a0e14b2a81c5252a3b741b68ead261a4a1449893b11a2a67a44aa8e7d26d92dce0b68b19377a2b6c65a8b8316324e84dde4b83843a4fb4c9a8b731705008e48a8bda95b7145462a8b4b067a2b6ce1a4b4b96962c64dde87f5004607142f1936d14e667a450e983916e225345d5c96d3269178e3fa83f5174a0814c8a896d391a25348fe82a33eba03f457e948d16061dd471a85e31e8a2facad28f551d2a355451e93c497d708745f5402396326ef40119c8d1755008e58c9bbd326a29ce58c8a7337792d2e58c9bbd169625344b68023196a0fd4c5a94dd27da25d4d369ed53ae22b4c2fa85ebb11a0f0a5a5cb19377a008c65a9f5d1a022d2cad291fd1eaa17ac3ba89b50bea2acc5fd4023b16a30547aa83f518aa7734a6e93ed16e625344b69605078617d45599b8c96e747f4fae8b72974728f4c764b4bbb9a53748fe8beba7da2dcec3e8b7288a734141c286dc8be752d49aa8b0282f752d40bd4bc39e4a2f0a529d12d39f9036ec58879096072e945814b0ba70a2e945854b039b922c0a561c5d5228a6114b628114961737245854bbba4fa0e72551ca6100750d4e3268bda832723d4ca2414b8c9a052a179c20d1a19228e20888a30e110e4e4b683928e67417439990e49147228c17981929577316437d42f38bea0fd462a82f30eea2aec4a68353196a3284e2a9a7915450bee2f290fd04950d4e1c6904d06a60bec63e9c8d049652342ec8bbb03890d4e3fa8205038a0d4c62c8b709577) (ReplayFast.packedGroup 6 0x1b47a687811e51292e0228e5d23e2292a5d9cf352a0a265440e8bb3033a378c5d59e3d2bf25194e068a4b15412eae40e8bab2491072e44a9c1497572eac0e59f6c9757378c5d9819d1e6a54144ca881d2a2a384c71a8ab10a6a4a34f508bab0f520a341c688233b21384e0228e5d23e239aa639ce3518e5378e0e59f6d1bc6384cafc94649c272654a828f35347225b453183c31c25378e40e988d2491072ed708bb39afa3f1474185e483373d946b1429b882a7072265cb552ec93a0e9fe8e833eda39ac72e84cb342a2654a828f3505366e241ae881d033614d49469ea1176625b4a329c45082a072a5d9c7353e7a2494a8a8d150c6a68646d689211b0a51945d98de29cd721d46be8e6a833700d44d284cb342a7cf440e819b033a0ecc265854c87672654a828f3505366e2458a99251d067db4f9e824328ca2e4c09284150f020eca0cdcc5d03353a0e74189631cb93a0e4ca95051e6a0a6cdc493fd1cf7292ca3290d092c7132cd0a89952a0a3cd414d9b893e7a3bb4d1298b10602132cd0a89952a0a3cd4054829b8996685414d946512c639ec34188509cf7258c14d9465099646a2739ccf319392bae575801c8d077cf479a9505132a0e340269d91359a5b74aa48e6283977d74a8a81cb283939aee4681dc92c70d7414d94650996770214dc4cb342a4ff41ae8f352a0a265440e829b12c639acfb6868334720f043098f25264a3c14a8a82189cd7258c1ae8baa9bc74b84d9a468386ba4ff42659a1505361a0a4b1d3fd06ba132cd0a829b124a258cd668de312da7db42bc92e10035378e2659a1512c66b349fe8a4b1cba7cf479a9505132a378c1c69d9114ea398cef2821323023294da04e639e6a54140ce88cb162a425272dce35104777946394de3beda4ff45258e5d12c66b342659a1506ba15e4f0a8d852dba7cf431e9a252cca62c4eb88de3033a208c4654de3873238d4abc8c9d2bca36b2411cb151eaa0e04c924e4383927db24b1d3fd149639740268962949721d46be830503b9258efb6835d14b50a6e79a9505132a60540228fc51afa130c816801d30ea263414d9a39035a1c3482e91cc853740b400d93bd0535132e0e69505008a3f1426589631c670a2c2c58e7c92c70d744b19f6d1c66519452598450996184c43a8d7d27fa3c740ee8e5d378a361479a9505132a0cacdc48e433e7a3bb4d1298b1050263b4c92898d162a208c2124e439c66519452589633eda2654a828f3537126114265861338fa21d46be93fd1e3a077472e8d8531ba7cf45d28eed344a7134b3294ed31624504eb895e1050236b4c76992512aa360c58a8f6d033a4c2474c9c9d1b7a40a428a8e428657130c0e680451f8a40b400e9875360a058a265ca4b10ea35f49fe8f1d03ba39747199465378a36144b19f6d06ba7cf4265819d11962c547aa99250656378cd66432bbeda07347e29da51cfa255481a832b3449132ef9e8f352a0a2654c0a8045088a4c248e68f55099668e458ddda51635132eabe86838d0615e400d4683924a4b82525c9631c6651941ae93fd14961a0c4b18e3328ca0d742654683839a35f43419e152efa6e5430944cbbeda0c1452d8e5c94975194fb69f3d039a3f1452584cb1cfa76942fe9055359a533400e857889977db4a32881d12aa3bb4d129c4d316224c4d3c8dad22ca0af49de95a10035292efb69f3d039a3cd4a8289951f8a20745258e7d12aa7bb4265932537123bb4d1298b1126243148b282cd277a68e40999b3494973cd4a828995211a76942fe9055359a4c94b6e8a4b3711394e0e68fc51dfa0c5469e4e4bb88a01b2411c823033938ce7198e5d12c63fe2721df3d039a3f1473e908d106a390c71a8e992b2a7472721d08d11963d54e52826b359938ce9fe8e331e6a2654a829d91103a03844b19f6d039a3f1440e9035344a24c451a8e3b8436255477e4163851639f2719dc4510ea00ec460496386ba07347e2881d12c6519471985850206081472e8535006a7114030940d20b224c40b1821b00da58944aa8f050a2a39f41469875264a3ad489e90550c2538ce4b1946527fa38ccb92875d1c466b32719c1cd10ea3f146be8a13040a63f429a81dd1c57636472e4e23adba3cd4a828995071a6e2420a8bebbb6a7cf467298b105a77d7416698ec92c74ff41ae9f3d10ea35f44b6824303ba64d41028e5d0a6a258cd9a801b05a63614172819d162a2fac70dcf352a0a2654c4e804d0eba384edc487833b212faec929acd2dba20945f59db485a70d749fe801b05ca25b412182050a6a21d46be81dd1cba38d401a82d29c17479488e92389c0719d46594dfbbc3a56a401e8bac8a6724eca5c87549bd73c9466982f4894776144be8a548a87150c9ce4be397c60baa6f9df5d3d81376e0ee803b05ba7052429d6ed051a0c14dfa80d302263eb41328853273a376cc208b15268a76146f980fd094677746f59b89052a0e14ada944d290a22f4a8a8533295137ae8c6939d28ba320c2d285ad0cba1362251dc2537ea0c14c4684a29be76fd41828113051a5bb46ed9841268a034c7d68df3158a37aceee988d2e2937ce0ed848d05aa6e226f5dbf5060a044c0698fad1bd61694a2e81db3d4a6e226f5cddb162a463441283d50965378e41284b29bb76fd4182811301a63eb41758ddb0d95214e429828d2dda134cdfa83050226)))) (q (q (q (ReplayFast.packedGroup 6 0x72c0ce8fc53e7a1b72215c3833eda5c940e5819d051a40d4b3286fb359a3f146be8b0b3e7a1792109cd43254a348a74dd321216939ee0088e5c83970e0cfb6828d039640d4d129191389a39ec7a047dba54a346a73dc3833eda05b452594651cf61582169cd831ba9078e6c6985c9cd7159453e95dc9c570e0c2dc481ba11a725440d88349c27360c6a14823867a1c020e5c58b10ea14d47e29cfd067a04841c1c3830aba072a539dd7d2971072e1c1988d28ca7d740e58a73051a111441198250b162e947fe9815008a23f47099a151c565c947358e5d0c8614f410a962d328a7cf48e681e336a263b4cb482d3254a55b44c69acd1a6649d46959c7d1275078e0e58e353432078a735c383311a5194e229f5d1cd6225429e9625314a2d14e3c8be89c270e0cc469465388a7d740e58e133ac23974f7a87db1cd538ae1c1988d28ca29cc7158383311a5194e229f5d14e60a3473588950a7a5894c5298f50b622d12539c28d104614d41029a150a2a0e0cc46946522c1072e7e28d7d070606742f29f3d11963d54c46855d162a51941469925056a072c37d9acd14e60b4a0e5cfc51afa0e0c0ce85e50aba0a3458a9925056a6234a3288cb1eaa5c9428e80129ca706b4b30893a99d729d46754383870639747299725039625b4a328e9b342a084c01a842b3e7a711418999308857162ccb242138b1621d47e2853539fa6eb4e228d4d1c470db45ac4e9b839625b4a3283831cba208c2c582051d3614d20e5ce532e4a0e0c72e9935071a0a341e19acd0b16072ccb297151c4614f4a32842b0425072e1c6828d0a2a5b742c58fc51afa06742f281cb1c466494b8a9465104a49f41e996249ca70e0c72e8e5312da51943819a15117a2e947fe8c21388a2104a069cbd3a7a4ec46294e63be7a3084189c31312411c0e411820531b214d2499c8bd151a48f4d0693b127e224ca729ce53342a0e0c72e858b10ea3f14381828d1cc6074c341853539fa0cf438087833d7a5194c1c8c208d0700d4dbe89d283a70e0c72e8e53342a64d4381828d1cc66b340e68fc51afa067446585e536ca2e14f9e977d324a361428e8281056a6da40928a8b28ca1acc109d27d2c49398e45e8b9d313a398c71a9de5042600d462e98e903a666147a29839119264c4ba687ac842777942c58e109cc73f146be819d1cc61792381c8bd1afa2e2cd668a752dba4094f6a9d7127621c0c109819c9ca70e0c72e8823040a14d42c599351ca61a0ca328e9b82e2190a341c28d173a1e0c361d89d3629394e41182050a6a00d45c59acd2dba409463dcc7b1f0111eeb6e847a870739acdfa9465391a35f443a88c5112a14f4b129935388a66f48528b4538f20e0c5f4828c87073cd44ca838d3829208e411828d0706394c2c5824328ca10540b886c28707394c1c18e5c9047394c2c288751f8a162c9728535039a3cd4a8289951046685434199649ca721d47e2858b25ca14d47298e9a83973f146be9add20b9394ec4694651ca6384cd0a409ba76246c2709c0351c25394e0e680451f8a394a709dc45326231ae6148c6a9d37397474d819d1cd614f443a8fc50b164b9429a81cd008a384c2ae889528ca0a34b1285dd388a4294a9e93b13ac2394cd0a4e9b9afa39ac7e2857d0bc90a2ed968d629c7734ec4ee4baba8ea0c941ce46fb9f8a35f437d4bb3970a02d21cdda252cca62c41cc839b1b59110e95a84428b17162c5d99a15175607340228fc51c765194e068e7d05164ad4f76801d05ca3a6c2f44e83a56a0a2a2c5cbb3342a162ced29acd211a3a0c74d96653ae209ac04d8f55039664922c5ce9b29da5784846858b2e4a386cf3a458b975638eca329c0d176668542c58f35132a23f4d2683c132120cacb309bf524fa26ac22e83448b17162cc928e83359a3a6cb329d71073206ca2c5c58b1c7651922c5d5050b162eace0688fd035a258ce529661078264224b1cbab381a3a0c79a9505302a0114b86847d1d7a035400e8be5228a5cb20e5d0553afa11f2749d145205a184a729ce531df906ce7e28d7d036617940ce4e3b9c763a6ce269a790e623a4a71dce9b344a24c471d81cb146938ee74d9a2512622eccd0a81cd1f8a207471d41cb932a541479a928d3d4220741b68e4a9d373a6c7498eed3ed93a4e5d99a15132a541479a9a3917563a0c0e68fc51afa20742f2855d10460814026819d0a6a040c72e8e93006a38d4ec88e1b0b813a6e5d58bb3342a3a0c0e68f352a0a26547e28d7d1dda7db42f28823040a067429a8e933b22386cef28e9b1cba39ac0e589629d3700d471a80529d2715741c68103076a64d472e853d12da190ca324e8b871a040a4b1c8751afa723446248238636284cec84e539ca60a2a5d5c9952a0a3cd4dc48bab3eda3bb4a7695e110460ece84685189c376df412a92409bc71e0ca324823932a541479a9b8917567db47e28bb3342a3bb4d128931039a207473e89552bb12eae5d99a15039a3f145d58efd1ca6096a5d5cd7d1f8a3a0c2f2819d176668540e69505103a081429a8515175660944118de31a2a01b44aa9c451cfa519470d9acd0b160f3482a9d7d076a38d47418f350a7a2c4c7f8903d151a6494eb883990365208e72e8e131cd6519429e8c789bc73d348a08e831c6a3fc429e83b49757145440e8bab326a25b46f14bab903a62346f1d465388a) (ReplayFast.packedGroup 6 0x35ee6368d7aa1b77af4f3a50d388fa3ac405a50cb81fa7432861c2e514853e2ea2e9dcd1f953f0e10e90931f85194ea6e821d2126194c7c540f39eaa0f5407950bb9d7672b42de830aa1674114f529c488ae70a540ed4893912615ca855c145055a31d2851cc4d3891426e6de8c9c81e703ccc6243ab806a4094fa89c791a3a0eaa849c21d29ba3c6a0cddc75033539ce6c58e72a11767049da436b8eb64de41b5444bb382112a841cda53d3941ee88690328de7258c15586f2a0e727142669c48a0d7351477e5063812a05f282dda3520a737d47c9504b8cba12f2821c6fd12ea4632049c09302f940ee7999944a0674e14f4e502b9d2a44347e55023b31a4b3468d4493860a6fd4249501b9df63c6c78990a8a0271b2c175840d2129402e962905ca007080c52a839d35ca40544b14ffb806a21b27f9ca6b0ae53fae07e86dc94d714145354fab9df63c4c7d54fe3954a346a7eddead11393f4e51998c492570c1449584e29f973c6c7e1cf131f153eee11281b2887700d431e9c4d228210ea7d9cefb1e363c4c4804fab9e3646627d1dbf5060a3e6e46986d29f27352cd00443ba37210eca524f8b9df66ac27c1c81d22c93dee06294a49ed71d147b54f73b81a26accb28e3d1d653daec2a957897c722b46b5438387062f8a6fdc3831bf53d8e1c19bd89eb70e0c12c4f53870654425b9c38316e53d2e1c1985894670e0c5194a238706288a595c38316553d0e1c19b5893b70e0c4ed44d38706134a79dc3831ad13cce1c19ee89e570e0c4944f2387064ea2209c383082522ae1c188aa90b70e0c42d478b87061e2a29dc3830a750cee1c1833a8ca70e0c3294f1b87061302789c3831b913c2e1c195a882870e0c0a14f0387060da2369c3830da53bee1c18b389de70e0cab84573870615ca775c3832e013b8e1c19a989db70e0c5a04ed387062562765c38314e13b0e1c1861085470e0c1514ebb870613c2759c3831a110d8e1c1836284070e0c101430b87060c2a755c38314613a8e1c18cf092c70e0c3e641b3870661024d5c383381a104c1da432b853a04a270dd48d0bc93a4e3f29cf525b9184ee06801a83a75474aba98c5162a176a715dc0d003910aedfe842a919731943368d4298a7619491c442bbe2a350a401c7bd1005214e98283dd10a66212719d8551a6527ee98285a5310a16b44fd83dc90e721cce5685628df765546a9805c9cf76fd436d458b925a66b24fddc25034509ee79e8d1a949774f4691438387067db452594651dda68948c8827b2c4a66f46f9427b949651941c19f6d04f627ec2c5819d0a7a225473d427b87067db413d8eed29da5784d12919131627d7437d8f551c6610ac2ca8ba53e7a6d449528c53048a4554a0e88cb33ba4fd45d9458b8b1665124fdc6fb1eaa3f146be80b498b7711445e8c5b19991bee525946507067db413d8eed29da5784e269a79344a62c45d281cd1ffa3f1437d9b51124225546299a1522aa39f473c908d18751bee37d89fa949710ac1c19f6d381a296c52549c3a06a19744e149fb93f60e0cfb6842b1c5638ccd668ba51ffa40d40e99a25389a263479285d531624504c769df9218a184cc2a94c52ada4a945259c7d1a5601d4b1e8d3283a738ccd6683833eda40d4a7695e10856703471581cd1f8a074c4aa951518a668547828e7d3b4a3a4c00e41d3b89a4504d1298b11b5a3f945ee8a4a98a707347e289552a2a685460dc8b31cf938aef9e83833eda6ea42159c0d1c666b3413d83833eda162c0228fc51afa40d4a769321351a47c493e8e2b2c4a067485a80b5170a1974c924bb38682340c1fe47039e7a348a721c36d10691beef9e858b165109eeb92827b033a38cc37d9acc84f70e0cfb6972504f651947218e5d1c6a0d54e2691411c666b345ee962d042a0e0cfb6827b28ca0d54d1298b13eba1c0c2159a4d23227114a0483833eda0d54d12893108560b94faa8bb305ea4a9460d4703885626340d698ed147a64925d9c3833eda0d54b328399344a24c4c58842b174a3ff41729f5533ba74f417a8d2b1e0a34cc228806c9c670e0c6fc49fba8ca0e0c3744e43885609eca3284450b1621d4c0a80451afa378cb1299bd1c866b344fd853d328a07748e6810b826a042a4fdc27b28ca7d741c184f93ed9390e1c18e429bc773d4591427b87067db4222842b0b1660540228a4b06aa59941cc9c0d04f66b34d2683c11bc627ec0d691cd32c927ee21593252cc2334c3094de39eaa49d4304992484f7292c1c19f6d06aa71348a09665073210ace0694ed2bc260e4d1298b11c6a162c5d28ffd04f64c2464e9c9d20ea378c4c698ed218a68f4c2a8dbd2e2a14f403a98f12c7a358a6f1cde30856703400e8f0513f6685453a973493f762744fd8e329bc70e0c2bc9f6c93f710ace0683833eda07347e28579003a17f44fd4e33839a54140228fc51c6509ee2159c0d1c6a162cf9e827b3519300e6c198ec862722f491444b39c6a63a20e5d9751a8510ae1c19f6d08560a3481a9a253162072c0ce8fc51afa12cc7aa8313180602d458a99251726378a601cf551f8a35f41ea9925162a02d2189c31309670e0cfb6842b051a40d4a769321039606742598b1518066492259c3833eda40d4a76932107067db47e28d7d216a1474c9284b317666b32259c4b30daa0722215c42b1eaa072c46543139eaa)) (q (ReplayFast.packedGroup 6 0x460e8d182993bba70346b2843302da5b744d29183226266f45028a7b020a452c1ba9c250bb62b8cf9e8b15164529ee44a84c539ea378c30e8615093a6514f4e9f3d1d462c8e7aa8ad30979452eb6e913105ca7114c4e8b9d3bca6c348a5898d1e7a0bd45f98250a3070a64eee9c0d1aca7d74b6e918318fa44c417299bd140a22540ad8b23020a73d46f1839d04ca0184e5e9d7114f6209425e907b214529ee8a1841d06ca29ea591c299381a3594b6e9131337a28141729f5d313a2e745919b0d131a0bd478284db06060b2a0c9d94509763cca591c15b112a5b748a1948d15fa0dd4e249de513fa75245919f3d0325460e14c9ddd381a359426284332dba44c4cde8a05112a056c8c1810539ea0e5419d82dd38927674819518385321314e068d652dba44c4cde8a05112a322c1ba815b05ca7114c4e8b9d3bca460cd86898d05ea3c14521908d067627f48459c49012a2bf469e4a43ae6a5aa41354c8b8bb6322c0895183b88a7d74b6e9de5090275242fc8e4135fa7154f9e826d036a4a94e9e99dd232260e4ca28d2b314a3ccc69982b909ea02540ee88f52285322e30a81b2a347468c64587e52306290c40588a494871f944ad8b0512ca3d74b6e988d14860b944ba8e930925460e4ad91829017256c58296dd082a25942a29f5d12921284772953d024a70744058f2892b70e340354c8ba346322c4ad9e85059a446c582495ba346256c452988d37ea25947ae96dd2186112a4adcc8b131a468c4ad9183859a2c124addde512ca3d74b6e855d148625944c2854505ca66f496e889537e20ed400e881d3e7a3c146aa856d330a24c425099d500d9322e5ce91a3391a6274645895b230622924add1a31916256cf428beb1609322e8d1895b3d0a446e88d88a537ea322a88dd1a3391a56f42ae911b25ba66f48b1511b912a6fc408983b5268a06ca4addde5090246046528cb0a347468c4ad911b187672348c98f9b384a51141d18e4904810e8ee4683a292b730ec16691a3223616544ad9193384a2e74e46989d230603cc7205193aaaa6d348c9495b9876256c44a9bf51c91256e5ce8c3b0b2a7234c4e895b1876446c8d181d3391a0b944bd988d2aaa03cc8c541d3973a1654e46989d31ba256c172897b391a0e540ee82cd173a5b74c4e988d2aaa03cc85e8e49083a27f4d7e9d7102c26b548b992d503a66bd428e90132eca14b41ae81b31e0a0cf433941d3a17a074cc6289a5162a1c8a4bdc9f5384a5554dfa839297d70b345f551a3800230ea88dcc3b223600042ca9c8d2dba62748d1897b23563e6c03d951ca3570b94b6e87c9311a6fd4225497b84820b94e46897b02066454c468205235525eee46897b07c625d4172892b2357326c724497b85ca7234c469825217a392444a897b39ea378c87e84f516a6128c4b1828320d5468ea229b15233762340815193b11a1b4a7cdd88d1f35462e5ce8595313a460ca8e82cd2801460ec46895aa2d73c2cca2511bbbca2e7461d8595391a6274d8a8103322a6234899911a8e4765147858e4d1f3a13d43918142a2670b348995173adca2d825b5cb6b059544ae14e8480987730ec0b6912b088a7094429855d19160c74dfa90bd1dc63a2e0d9849b8bca38f4cb24c8b8aba72340898c8b1816126c1b54f9bb7ea3e6a895cc3b22561574e469dfd1d1645cce469dfd391a3e6c8b5517b87963a8a8b9dbf522d7555488dd44519f22584a8e82052ae944ae982988d2dda1b4a8a9c49b26f130ee61d843322a644ace044c8b8aba3a2ce469dfd0226322cdf8861d0a99458eb6e91630a7a711488d5163b91a5b745754e0b95e268f45d04c8bb84a7234089875b01867054b6a848d20ba13f4399512bb37a5b748958c8b1c1672345754e0bb84a0c7444a9ded28da3b8c0d986c50bc92bae0898d58a25715747459c8d3bfa6774e9e82e533ca44ac5758054a2575b741029805204a7114dbe818d3b0244ac82c8f05263a21b400e8d23176a26347058480a2b741f429d515398766214e049c250faa7234c4e99d9112a044c061897b1ba66c54c8a915309fa0a542a65153b84a17940ed9f3d162a3d54569918ca2977114cee9d3d337a7d74b6e82393a92120467d890898775b743a09f5d2dba30ec5d051439dfa34f44aa908d3a0130ee61d855d289a5bb43ea9c8d05ca676444a91433762378ce7a897b0946295487e82dd09ea4cb44b19b89050666a4b4698251df9450eb6e989d173a6c54c8a820534c24e726f9d1911be530ee61d9f5d08665b748a19de5381267741f8989d391a2e744ad8748a2871f54e469c0905ca450cdd899d9289a2254e7a83e316a5450ecde9f5d2dba3a2c8f443a3912a25ea61ddf5d0faa10cce4696dd14ea30eca8a9d0107462634fac86353daa4f94cde8d512dda6ec48c685ad112a73d475583b5227744b40a14c3b94ea7d74b6e9c1135fa7154aae98b1232269e444895151242738469c826d3c6230eca0e4beb882a5b74e1291331eaa2fac8725133882a3902575ca752dba1444824898d3d7a2baa645ca752dba4124e2a8a1d04d6322c7aa80fd03b544aeb6e93908df73ef470e86faa2477cf4594511bbb6a35c45789a3d1279444e851970ca21703f404a8efca19742348654da384ca368a159c2b319c9440ea6e9b88a1f72d5474650f3a7ca56c4ae650ebadca6d14c2e50e3990a) (ReplayFast.packedGroup 6 0x2f541628e250e962a0cd688521056a2a2a469d2fb36fa68149d69de511a6033487480351c6a7af405589d33cea03f42358cfc91a72f5471282c53e522a0c2908bd5058a389438087833d7a6ac4d3c9490a5f72f541628e2525f67ca4f6c84c511a65bb4026806b1b41234e4699b7d082a248cae648d3bdb21314dbe90bd12da623497588d3019a14f4ae68af5228253a297dd1831b414a6e4da929aa5e73954ae652db98d642f4b769c0d25d64b6c2628a6300094bae85e9bf5060a234a96dcc6b25b54b8e85e8ab53d8a325446982e525c54b6e96d80cca5c74f9429e8c70a5b75bb485e9c0d14b642f2969d0e50dba1934b7a94b91a194b2eae684a518a131ae6358c20a5876894b328c5ba762316a95ddc5d27c9292ecee8a4aa56711f4cae95b507b54aae13a8d6297677d74cee9d3d17654a8e4da81da812768149d68bd501254a6ed268c14a5276cc4391528bb40a4eb473e4dbb9b76488a941c2d5295a3f2a93dd3ad340a05f2939c7ab187949aeca48bdd128a066a92dc38d0905032e18e8ea299c715746b251a3936a1b2a931d87d0d2147ae3aa967d133a6b1238dc6eb026623128d9d67d0aa749d486e4ee3931a1a227d1cfa3349a3b8c2a98c1523664d547c545539dc65174ee69a4d086a154c38d91eb275a18acb2a838503b648ec93151b3a8ba73d4ee68a83349a10cc60a810926aa26d425891b31e263c6c77d901b1ef1154ea2e9dcd349a271421a8f531e263c6c3158ba3b212186cde64ee3950669349c4834533523d54a5a89b524ea3b8c5d1989920e613347a99cf11e263c6cc54862b3212188cd688eed147a06641cd96651f6625541cc85529dc769341a294b533524e2485e8fcb099a1c6e5419a4d08661c6c9c4834533520cf47aa94b5136a49d45d188a52aaa35947e598c525aa60d45519e05147a0db47768ee32aea6894b3286cd1dba24c41cc85e1036201b4a1c939504ba75748d14ba3b49a0d14a5a99a927122a0c5d19c491d1a2a8c4f44a83b91a2e2a5d1c33d33523bb4d1294ed23225784b988aa325011c6ed269cf523d6157438d8ba3399a4d541d28573182a1d541c2898d035a48ec4aa8e83050610cc54195551aca631451e9dc921892a0e29e9f5d150660f45028e8d097a66f48ae959d0196338a541df5d15052e8e8f5855d28ba73d4ee69a4d09623e2c7898f1b1df653f4c84861b3eba3bb47e49bcd344a263411089b531622e8cc54471ba3d61574a2e9cf53b9a693438d9355136a3c4c78d8efb24b60bc238dd1eb28ba7734d268c1524a6498c36581db379a06cc3da857d070a04d438d8638a4c76934ee6945d182a494c3aa81ad131a1574b2c925b931a5174ee684b11f163becc548fb323c1494eb2a8f132971492e2ea8f25356242a403c8900a3d75174e7a9dcd349a36ec29c898d1e4a1754ae48efb2b824d5460a9655070a47ac91d81db2981490eb749b50a4776f34919d9b51cf947ae8f58e82a457460cd1c5223a3065612265c7350995338e29e8ee30d9a338a90dd1833b19484e8c1919ca417185418e803aa4072634e0e51fb97b652e28f9c2b51d8147ae3d28140a3c76b7451951db897a460c04c4edb83f23b0c76d91d3815a3cca149cefd052634f28e5c03518e9084eab68212a3675174ee691b2a38704d4de651bb809a040a8d9cf131df63c6c4c8427ba65a5212749dea51d2544aef029b888e070a7438143e387c644ac13d492b8c5a0072469c8d321790f8e62a83f5371901ee6de8d62a3575d747714c5b9262545462d465b85ca2d4a2b9dea50ae5030ee1280c30706196a579c2350f6a2bca599cb1516651c8ea8a9d888ce741145715013aa2a1b2c0ed9f3d01fa4314d9891b087070c740d98382a3176394024497b84aa54320e9df5d2a2a2a0a1d1cd0539f9322e8a58c8a9f371574c4251939a7613a261dc1b52ada6d420e5d239119650d40a28e0d13ca072a0d5c1ab1e35458e1ae89691d452fae32a92d4a187225489d444ba51a78b288dd12d12c544ee1da913b2e29124e44a82032eba6512131c51504c5050eca28e4d02853a4e8229cf0901743f463e8394a1173c6cd684a43ba6a78d27d1dc0d1f4520aece69cf5105541ee83d806c86070c149ee868aa34761946b14e3b9c763bc28a9d15303b9318e9d887b118c5080e1018395007613d48d14c938a2a324a85dc8952175394ed268e5298c771146314873962a21ca145c9850515066e7ae819a9ca749d47294dfb858a37ea1b5dc8d06d51bce1b186f29c0710cc7014cb3886632ca689c3f51a2532aea568caa89b772343ad45938c0a1c742c9428b90ba0a2a83dd7392621432e4aa90caa1470b744fe87eca34718544b151838532460c8d181d0a2973b8c18e81b32295460ef04918299c7575439e8ce296477114eba87b133f2318a8c1d18323460a64c1e514b8d8a0baa53dcbf32439450e07e92e48b87170c08e4aebbeba29e28c1d18323460a6426296dd15d604143698d6522620b94cde8a05112a6fc4e7a83b516a60e742728f3295d7460c8d18299098a7774f1086d31ac9460e8d18299364a460c51a82993bba70346b296dd15d6041489882e5337a326c502447b88f65072575c299387a70346b29c453eba5b74c4e8b9d2d12281444a9b0d22626df44b082e506ea2d4c57589fd1a4a31f4ec09c491e0a0a5417a898d2285))) (q (q (ReplayFast.packedGroup 6 0x26d4ec89b7d1eaa14c230dc9d329b236ecc2896492512186cc8480133b22030cdc4855d237601348cc8ba316873d547384013936a024a061cdbb13a653642ca861b3212030c9a6896d3562004c68690e5162a4372061c0c313ea2d0cdbe89d329b236ecc289649251215ec7aa8b8500265734d689ab12d5a147415a872b152515ee2ca89d329b236ec30d99091a1a152c86e4b4393a653640619c25233236ecc469ab100262d0c8749aac80273d545c29ad10a3a0ad400940c38b2a274ca6c8dbb2512186cc848623134a5df4061988d0af65534c2690e50bca2e1431c90dd05966094b3e40c39b766144b24928913a65364dbe8b9d0b2a186cc8480c3233239c434d8f552036343451990dc818736ecc28964913a653644d280c3382a22548a949d393a63d14e7c864b1511274e6dd864b1472274cc848623392a4b8c1688a15120203f473e895507354b8e3258a39392a6894c5889d31eaa4b8a325c9d3088a36ecc2896492512186cc84864b3b2206ec7aa93f51a1a0dacd68898d0a4217acd58822313ea160c29e9bf524fa466485498f50475160ec468dbb2c9261449449d91131a160c8828f2b0456284485496e521d63e944ba93312d5908ae75583b51d4632b4efa94748b0762344b689a522a5088e6dd9649311a25b430d86232efa088cd9a858309ea11ae1da87eb9d965c522c1cdbb2c92160c3ee83b484476fd405685828e570b944ba9e1524fa406a2f5c41508522f8409241bb9b765924c2892890c9676444e981bb009a14842f59ab1082a6df439595cc8bd736ecb2498512512192cec881bb009a17aa0ddcdbb13a6186cc84967d131a06ec2b6998531624504111810323324002111d88d31da7d74d5841bb9b76186cc84862305a22854da09395120203f48cc97451cfa72340dd81028c97274c6dd861b3212024c3ae8f5524ea59f44c690dd1506298c8cc9ab136827d7432549d39b76274cd58822312021fac290826d08d63b94a9e951504562d0c7aa84b29687186cc848d0d131a0a6e28a829a84577d740c08991190a113445a9e31045512ceeba98b133f215b42b8446b93a66ac4fae8dbb0446240430d9909343211ac686898d350111ae1cc8dbb30a211ac4e982231202186c31189a51eaa12cc8cc98e92e8a5df42bd9a2d31aa2d0a235c223120211ac7718a3888d736ecb249851251211acec887eb0c366424049875d236511ae11189011b766144944964908d67124e468683233111ae4e99ab10fd6148435a863d389a5994d3c8399082a3f845ce822312021fac6dd98e91eaa33b45d149d39b765924c28928913a676443f585eb9f0614824e9cdbb30a2592494489d30bd6090ce2445eb84463b8c48049d3844626944e985eb03e9274e4b6884c9f0762743c14223934a188c6dd99092512111411187eb0a42627430d98512c9228f4d688f833b22106e3c188889f0749d40498a34844705f469e916d0b553b8e51e9ad10fd614846dd98512c924a2430d99092ee2764493a8ee31a19068ecc692cd1a551fae6dd861b32122c0468687eb160236ec30d99092cf91fae7aa8dbb30a259249449a4d009a7644f6c8a3886d7627430d985125126424b248d0d17462264d2693f53b21234e4089f4082e769340d68172a5c736ec30d99090c4634344c68041218a03f462e89551cfa2402049c75d379936ee5ea8e25058a36ec51c80933be22f5471282c51b7628e49719f2901266ac44698f8d2dda3e8c66c409397aa38941628dbb14725d04049836b156a5bb4e068be50fd50dae5ea8e25058a36ec51c809311a63e341b580cd0be67254d128161060a73d45ea82c51c4a068c6f1864d0a2a70744c682b5287a49d4f4e8d0d1b4a5954111436b86d62f541628e250a7a36ec51c88d31f1a2ad4f629035344a7134c5891411f060b94e849315269a106c4e9943c88370a04f9e8a3d08366d327c1cbd51c4a0b146dd9cd086d72f5471282c51b763962049cbd51c4a0b146dd8a3901262ad431e9c4d34f20dacb7698010c250dae5ea8e25058a42a44ba836b17aa38941628dbb216228e21b5c2c51c4a2f548548195287a36ec51c836b019a18f4e26914113a7234c7c680350cb24aa4ba2842336994b8e5ea8e25058a36ec3b4409386d60334049830d119a2f5471282c51b7610ec51c409386d603341628e2517aa36ec51c87d501265bb4e0684a925c5024e1b580cd058a38945ea90a90a7a36ec51c824886d73894162830502da1f541f68ab53d8a47c41b5802d26292a2eb4283449b772f541628e252cf22f541628e2511a63e346dd80cd006a56f487689a5151633f404989d3326a25b4d589c4500c2503449891913eba3484a0e8ee90a7a0854e9e99dd2e2a084c7c149d39c4a2f5416288d31f1a36ec0668035071a1d74c7e85212b0a5b741668515156a7b148129d41031a6ab482c9c1d00c20b9464a90bc8127024c3ae85849517637496d88bd0a9a14542c2877898c754f46318934a5d71f549755223a17a4baec4692ea86d742f4e0692ea8be710542f98305217917ce2ca8ab53d8a0b9420a94c90be642f26e5dc751d014bee0da819a91a76df45ea82c51c4a234c51c903529da578421e9e7534ba4bece909c4d34f26a24c1c95bd21da409476a9c5d32321ef46e548d397aa0b1471291bd134a234cda688a9019a0dac44a90a92446) (ReplayFast.packedGroup 6 0x1954c628c2325a93b8e1159765260919ee115930506d6136c08498c5032a19ea051c0a306893f0eae085a91f860d121b9d80d09652fae5f5821d35f217aea6e8fca97d70d14c5a94b50965404eb8e9013288a08ac9829183233a1d7428a8beb0bd60d14c5a9275067a0dccc624beb83522fac1a298b524ea12ccc628b5525a92faee7a8f8b1b8a6be45f5481381ea4b3440945ebb9ea17aa26dd3853c0a3f2a7a9c1a92b823e2c7a95013a026555408d971d0d6a136c8ce8ee3230a2aeca8e88bd24b60b0c081803119c6056c9829515136642343d187013e220cf496a928d328a036c0ee90a339fa19343258fca81b742f4132861537ba3a8ca0680db31891e8ea8a89b3321a423428a8b593e9a26944a6930d3d7a4a14c588161126269e49d887911a2a3b54c6287a303461c6c06e898d22e669f24d9c8bd13667c1238dc1fb0eaa3c347e58d25249a1c6a161c4db233a0134982971d24b62aeca8e8ee3230a404caaa811b217a00c4161891b25aa5b9412a9f113d7a2244c1c961d21f209940ee84f51e6614b475593f531890b0e26d919d009a4c1428a925b157654744a698252a2a0b0cf7a8a1d07ca24c4d3c98392bc23454d4490f90e0235d461542c38a2a54548d880fd05861c04f88833d0897112c96a42c3a61a7af44989d410586345292dcabb2a3a136c8ce90132aaa55d4dbe925b009a4c1438092192509496e55d854d0236645255dcabb01fa496caba9b7d09b6467408d8b8b260a1454380930d3d7a578444898b134f24dd4b0e8de10d722ee4b188ed52e9a0d0a55dd71d0236136c8ce8ee324b655d45c593050a2a461401893113d7a7504132803b214634947e583a524b655d426d919d02365c745c593050a2a3b8c98888912c3a7af4d3c930d31626df4ea08265157639f44aa86b92c623b541a1c6d50685496e26d919d02365c745c593050a2a3b8c102925b1426025455d826502f275048469ebd104601aa92dd0bd15fa35141018d2524b501ae1029b55142678b4e868265012a20744aa9bdd00723452771c4db233a5c741598a8326090ace6e2859533b263d428a82b317d1026e49d80ed2e0a2e8a175c2eb1fba3f2cc6692451cc10baef1682530d1a3f2a26dd71d313a484a809d71d2426404c365928309b61b8cc6282eb01fa42f4541914b112a00c4982951d33b2065415a8dd501363b92809d71d2426709408d90bd03661ed418e8b7309b64a0c0ed9013288a1d747c583851829404e08d971d217a06cc18e921309b64a0ce1287b516e61d2cc628a833e7a4c1428e81db056a404c16c951d33b20a5492dc9fd1f951a8e28a86a288e700d41de80ab2e7a3474239422b8aba08ac92d951d0b323b8c035838d137604d42128bdb291108ae771806b071a08ac18d9c8d1f16484c5e199150a9a6ac4b62840286371574aba971d04563b8c7c8831b09660874399810b2aa91cce771957504563e4418d84b310aa27141c685850d6a1d4c399905d23667834341410b9dc65c747c8833d021645e218dc22b1dc655d47c89685067a00d496a86f90ea64d3482e838508c908ae9d08ee39dc608ac5348f55071a0c6ccd4810b316a631423195753c0a08147e5951d296a4a4c8ce422b845646741c6848d26aa3f2ca6e8f8b2e3a3d54534855d326a04d42c28e3524ea6314035924b071655d2925c38d040a492c4f9932484570c6c1158a68a52754549498cda845762749098130a36700d4b6e90bd204a74c4e3c91f53eca338c29e8f0287e70fcc2f2406b871a0c6c03591b32aea08acaaa86630bf641147a945fb8cc65694f0296b51f96603482e422b80d64e848d9957500d60e34115919d01474d54a5a8f52845746ccaba822b014663127a9cc891f9546ce035838d236655541a298b5208a26d419e8f53233a4b5442451b39dc60222499c9330cb101ae771855d02166314035957523663d5411d85fb25365554231ce3507171824fb086588bf70e342fd9660a36701ac18d854d1f220cf4771806b2aea00d4085855d071a598418d9935269a04d4289816d2afa100cde691b313464174aaa8dd880d715741c696612afa496c2fd89bb2b8201ac09a8b3a8bf7042c289406b891a08ec7aa8ee30aba01acaaa8e3524b6547445e810b318a0e34b30898d38fa55f4452894d26aa46cc7e59515147a37145b68fad218a3ae40f89bed210a17ec1c5846325a901ae92d951d00d626d42cc406ba4b6547418d957d071a1d4c9a6905d3c12268c341d1c3233946cec568eb51f8601cec1694dd00e53b8eb8e8a83242512ce26689c51f95042e2ae810b2aaa1d4c9a684228217042c8ce91832e3a5b748a4822b871a08ac084919d0aba496c450422b8aba6eb496a836d067a3524085c10b137508ee2468d050b075a147e542238baa59f22f5d9d93b510daea5a855aa1c7438cc7641bb842a084a1cdd09d13794b8eb4e8ec53c69100e1d284028c971034de6469ba0ca78945d6472baa2a5482549c15100d915ee1029e2ca37773c477d861a818774c4e8e42cb856a45ca009d4b517b5274e9aa8bdaa1b76df487490da8c3736ec94498512c92186c915919934725b7401a81191b765924c2892890c3668e491586a88c37186c51c8eed13a653646dd99090026186c9448623134a713487491990ad628d416540138c3628e47768dbb2c92614494489d329b2)) (q (ReplayFast.packedGroup 6 0x3e4a649cd650a36555472d901299c740048095173ad0a117228dc51b233a5b746b2901322e64c146718c93075655d2649cc0b114145ce28d919d22e637147249d1119ca058428d8c932339146e6b28583288a146c2ae930522e60aca28dcd6522e637142c194450a3655d423189bb260a6764c7a82630d71118edbe901308c62d0a28dcd650b0651148b98dc50a3654743519305009a26ec2c2934d2a2a040c96a825506da7c441719631261a179415e98b10f85040e85e812b248a5ad4941905ca2e745cc6b29013020642f42a598c5162a2e1487286dd328a5d1407e853d1d7629ac362898d2a3a54541618bdc8a97152c9828d650206160ca22851d06f655d487581612d5a1ae2875cd650206152c98282b50b06511428e876aa2e7152c9828d650206160ca22837b2aea42f48b9984d162a3c2cc6292d521d6002c1655173903a152c9828d652026040c2c1944506f655d485e917301fa220c96a8f0b085a43947aa8b85318a14748e58e9b26e9220e07e95752dca6d14c3c51739aca152c98281030b0651141bd9575217a179436e842d1eaa2e1478598c525aa0ad48b9454b8206359485e8ce313764d347b1854b0bca0ed471e8eba8a9742f46b28ce31ec62074809837b2aea040c4dd8035009a04d42c194450a966314f9e984d1e164b54da2879d0b8205144418fe503fa3d54c588b9b08490dee0818d65217a0dec9828ce3009a16148ad8f6391b23d8a1bdcd650206160ca2290bd1dc6631428e851b2a3a269445282b52a2a14543b5837b312a055441e87b11122640468a88ad0ff635aa28dc583288a42f4a4687ab13b6081412992829dc72e1443941039aca4674081855d260a3b8caba851b15265114809816d217a52343d589db040a0c2c2bd90bb25824b9411d8d05212a76143be94748a373b8caba8d6502061574982919d217a2a04a8e8a9b291a276c55d90fd0a3615ea771cd6502061574982919d1dc60bec549ca812a393b8e6b29013134a3b8ca228035020646742ae9305059a05b485e88a5129a7cf42be835d309a2c540d998c5203a2a4c96a9ae50a2a16cc1729c1d355a3b94c1c9a19218a0a04195974d030516ce52a9e35043a53744de85b3315a170a195c2cd05020cac1259a3d01ea18cc968424ba18a2bcc1404a93859a3b7439a8b5509962a4c1bd8ee501ea6864140832b15e7615410942fb9dc651146b281030aba4c148ce8445217a0bec75d86c515e6179436e90fd301a092c7e5982529ba0dccc5a92d5067a17aa17dcee3288a3594081919d0aba4c14166994505f63934362828325aa1b7427987351eaa6b7484698c516aa00aa17dcd6502063b8ca2289a505f6609422285bb18450bee17d85bbb28a20748098035134a157498280fd052a16ec7ce92d5370a28ec24586648b77404c0b690bd05560cd42dd90e5208a3f2c25994dd319a303452a872d0b450b0ea928ec915193b8e6b281030aba3b8a479cebb32893b8e982919d36fa3b8a8b9d6e522e66d144794103a33a359480990bd020677f4161853d1d761ed48f19445014663145118eab14664b548ad8f552aea0fccda297451fa74a64ae640a3a3c6511485e82c31d761ed4b22853d1aca77f480983d532ca3c2c8ad92d507e61e74ba29258a3c742f41618ebb0f6a59146b29dfd0456478c9829965318a145478580a285873594efe90bd0586511411591e3260a3c0cb8a98c50a2a028e96a915b327a028caba42c3a17a0b0c7aa83d51fa5040e8ce8d65217a4d34b6e81031d761e8c11594451e060ed407992d5162a63143ce88250c411e8e85e8d65233a040c75d934d202622944a69305059a1e8c7aa90e514667cf4c2698c51ec63d2cc0e96a5103a4b545aa84cb0e6a6ab4772837b102622e4d0c92a500920cac68d47a3a33a4c1416690bd02063aec2409afd02c21e8c8f18f03318a132c96a47a3a33a42f40818ebb05865112081d34d0f6a126a161d6dd076a42f458a81b3318a2094b0486211b8a1e74e568f0325a9496e96a851d14466312329c2053bfa31f45094b43a0264d345a1905c85c742f407e96b5236204ac1f292d52bc25902095d28d02565c54cb281b30f6a25f44869cfd290a4194b7a85752109118e07e847297b71cd45d843d386da2ec2499d51d1266467411581e89f871d747e149338eba24cc7e1957497d77cf458a9c593189160e3ae8583136a2fac09a83d323862f6c4cd4beb8eba160c4da99151f86153414a9e0d068a30544c984b301275a142324933aa3a26944f090131c6a00d449943d384564c1455d81350a2a0f4c8ce89b5012642345f5846333b20b8a1e9d6dd04564c1428a8c4b269a108cc62993d07a63714ec0833d08c6194cc5a40a3b70a028a55dc18b18fa2a6a611d5552aea0dcc96a8583370a308c8ce4583936a4174031980d012630541a296550b05308e11593051dc71454ec045eb859a1454d6e98c501472d54a70437384564c14aaa8373136a7a94822919d1f9612ccc5a94dd33b209021b9d05d06e6305233dd57517d637141159305202638d432c923d34a22fa2231c33d18292faeaba822b260a14545f592d5370a118c60a834529ba1194b2a9bcd1b2a58c2231d57520263d544da92752aaa118cc624fc384564c1428a8fc31b8a19ecd5683e09f8757047e180a3296a17aa33dc22b260a19ec4c68ee3032a) (ReplayFast.packedGroup 6 0x8ca5c43d38a361ad485e955507a64c145f589db291a14545ed88ab0dba23b458a8025318a0ad41d081951cd65c525edc933233a555428d83d3260a3d544da8b85288a631428e8d3097d7146c1e993052a3a3bb4d12893117d620749468bdb25a92fae28d951d0d6a0f4c9828eed344a62c4aaa802517d665921e9c933233a555428d86b51dda6894e26966529da24c4c1c9141276257841e9808b2506450c2818ae3288a164cc0684da8cd7423465545038d6a7c4496a9143291a2b8c0ed980d2e3a3f2c34685030185450ea8e8a952362450c87c408baaaa146c35a8eed344a24c41e994ed2bc224cc8ce90bd011619ac6499f1125aa04ac46a9065265a73f4dae948d1529324e9229f1125a9022ea229e050b2519ae28d8eed344a24c41e9866b29da5784e268933233a2694045951d291a10f419e96b939f9022e28d8eed29da5784b3293b1344a24c4c5888a52a2a2ec46669271115a022cf888d6a811761546d69f3d02aa63140458b850cf71934872466bbe4a24cc8ce90bd1e0a0db496a924520ca0a14c669ce533da4cb487888ab39fa3f245c285bd0cd50f4e85e881d13b64a34a8e83d325a9164e94d944492670a6428dc9cb288a359428d95551266164c102867b233a324c115901302da4c1428a96dd1eaa7604812833d19ca0634f4e816111225cd44e69c1d33b216a410e8ce30545164e6b2851b2aaa55d4809867b06410c8e2c983228cf7359428d9555139651143ae867b1aca272c7e1944499c72bf47e5425b9a7a3bf418a825a9927359428d955518e6404a4e5cd650a3655544e595752026324c72d919d009a4c14dbe8ce334d248f24e5c9cb1aca324c28d9555202642f472d919d009a4c1428a86a31b8a26ec9fa98c524b73aac761975d1d7526ee6e28d651926404c28d95551cb646740269305217a229448189bb04aa496a4e5cd652026324c28d95551c6a60944e59f3d06ba3f4cda09985194a45049909d1d1b4657327e9cd650aba4c147e992d52dca1fea7e9c94d114a146caaa8c931aca15749829013304a272cf9e835d1fa6016c85e93f5318a3a8c2be876b31ea3714d7288633c6a0b9476a818d11221c02431c35d217a3a8cd72886323da31348b192451f951dae9fa98c5260a1454452894d0ed63e541308d8305ca676443d9ae5306a218cf1a8c4d1f953f4e71a9aad1dca45041cc9d1d193a450e1329142939735942ae93050a2a404c28d95551926609471a89cb1eaa4fd4c628fd30ff64b5462482eb0a7a392415d47fb84aa617456a84990ff53f4ec7a8dc505d65b9496a42eba17a4a346248ebb05d6337462681bc80b73634126887b0ed609846c149cb8a3655546b2855d260a324cc1290131c6a272c8ac80fd00b63f4c19e82550895016e28d95551aca404c71a855d260a272c9ca8515114a14f462492d52dca095402d88fb1bea25d415949cb9aca404c28d95551c6a6614652914126422f744e5853d18924b52735cebb1b890c2e75d9cad1a8a0c2a649cc931aca404c28d95551c6a39aca8e86530ec6120caba9b7d01551d8e8098035090655d2329cd652026324c735951d0a36555407e86532aea1d8c4aa80531cfa66d47388f553bca0cca029d08d1aca324c735951d01fa194caba90db20251d8e6b28c931cd6547407e86532aea146caaa9b7d202600d471a876339da014a3b1d013006a6df4cba8763347a39cc6d690e9024939ce71a952d00a51d8e12e90131c6a1d8c82c9a0d0cb11d8e80998f1114a253478c8b350ec640a2735c51b2aaa324c6b29013114a2534a8a8e6b14fa34b445e8e73233a7794391927917f60f94e5e918137f263c413883e3231539ce45e90132a2a38d4452894d326a04d47399f05211a6434b3e898d1b56284c81282bd190a0494c1c88b908c76fe46894a13917a33940c698b120b24314c788a1321f136aed4485253daa0634ed8957939424164b1e94c537f236aa739ca1d1ce669e4d444e6baa2a146caaa8d65202638d4452894d0c922874cfc9a790e9a6a247358e729927359428d9555192646742318f5539da1594131951d2a2a404c452894d117a39cc8d89f052a5a4234de687551b2a26348629049024939ce71a9ef5143a67e4c5891410e9a74745ee963d096a5d247394a13ac7a362a131c51b2aaa35942ae9305192646742318f55202638d4452826318fa24748e18a13076603f4f5e92850d462ee46b083993e9a0acc64e42639aca157498290130a36555471a8c93233a118c7aa8263247a694424c83b3379a36548124263a02619640c5957488c7146caaa8d6508c6098caba44639aca157498285151206118c19e825525aa4a342bd89b32a3915ee6b2851b2aaa404c102857b36ba03f4132915907320d6a4d9cd650aba4c1428a901308c6324c8ce851b2aaa38d4a8a88bd26c226ccc62908d13063654d368ce53daa05841cc9579383a19149ca4983acfa6f340768bfd2e0a260cd584263a02638d401a9b7d00a5118e6b2855d260a4b34cc689752026146caaa88a5129a26ecd8e86d508c65494546923d23ea62c4498839934a24fc499091591382573407e833d04c67d34b1e99312a3a01b440e8c650af655d2131c2132e5232124ddce35216a016c92c9ad52c7a0e64159939488c738d4452894d3a3a2f74b1e82b3368215b4c5890c515e663b2159c26d036a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x710461e463b937620cc61e9c410c760e341e1813516c659f4ed29661233118ee1c68a0d05ca4514b8e863b078609cc3f8463b937620344198c3d15d66cf24ddc55d1376033431d8f2b202518ee1c6863b316a3e4474a910d1f5605cc2ae9b3d2dba5374e6e99bd1c1664d24ddc38d13761f546d149bb871a18ecc5a8f911d2a44347d594dd39ba3d540b994788c770e3431d8e95136273740b99b3d019a15744c08f2b1da664e231dc33d02e66cf431d8fab2a7118ee2ae838d3c0a1334e9680f93a8a0db4c9a863b2e727922705c11b04e6382a0b9c38d02e6156c4dd81092caa3eaa419c55d10660e3450682e5326a09cc6d189a3367a11eefae847a906720cc2ae838d326a4d3482e827313466cf4b6e8da31f220d141c296851f5626c4e6e99bd1c1520ce1c69ea5208a3eac2ae993510660cf4f0284cd01f27514b2097390c7520ce1c69ea5208a3eac7aa8da3131a268cd9e98b529ba7374cde8e4080471b1415551fba3f6470a4d1c75d136a268c1a296851829268e4da875d068a268cc068023088a0fec41987fb0b05268e4d1845c8ff71fec4d1c9b50eba0d1410e94dd1f56012c60a47fb882a26d43ae9cdd032a0d1460a968508ba60348729f3d05b1008e1ee875d136a0d147c8968500963eac2058023301a41743fd89a30b091fee2ae83dc9b47404c08d8fd3ac0a64d259dc64d3e4a0d4c59d49bba4ea2a2c0844c63b88a318c690528ba05a184a41dcaad107502cec3e80b2a3274c248ac95cd19e668d4aca82ad23254bae9758765236a346c81190b8a5d73e54bb2844d204519cec068672a4f70f7420a971c93970fd44e54bb388662eca19dd27b067527ae2ca89ea9fe7164c7f95193930a464a829cf5d20a54ace56e92b2a18773d4861422b845644a2025c2d50095088eb628222802724540094dfbb45a37ea619d2eb1865156ea16855a87f762341fd521bb91a486a4c9c9931da936ee0d98fc3ae822c54a1e87b53e7a3f0c7d08dbb3b5a5234945908d0ee13f0e6dd9dad17aa0b1471292db19fa5234945908d074a421477694ed2bc25cd4f3a8f0506da0cf4508928d050924ae532892aa0a73ef48294ce3ba5a3674dce9c188257460c5624c93b29a3c5494145939b7676b2941c61b373127aedd09c1c96c72d8c4f5967ca2372d94bb6911a8a0706b4992459b9f6a02142cd4073b15a3ad403945aba26a16aa0edcc1d2109262e6ba898a96e770948728b73226a076a7e5d4b526aa3f2a82dc63d29da4c8482d407ba0b673b46c58e9931da4314c2a807aa0b742d4c7a905a81174a348325123bb4a59f24c9d2cd1a26409240dcc1510360d1282dce350c7a4c240089c4d2cca3ef48a083993a3a416c8ac4debbcea0ec421e423b82da404c6b2863d389a69e42c4816d2026359431e9c4d34f26a24a7693212bc260e4d1298b1242662744a693b537ba7574210966d204a62e415e9c5d1daa573421e9e753baa4fd4d2e8d1b1a1666427c5d6f522870b540ed4e43804a3b0a2b5c9b50ad525ce1c889729037206c28d455b809a06b42ad404b870a5954025481bab32206cb428e43228669d47c551439036390cb428f8b10365c748a1951d1c8655d431e8a2d0ad259941cc968504760cf46f58fcb24a60e1434c804b80c6012a6f5c81b2e3a450ca8e8e432aea18f451685692cca0e649d89c4d228269e411d833d129a35b410e8dc51b966524844828b1c1a20746f589932aaa00448919c989bd742342709e6d1bd66764d8c4e438c7a390cb004deb994637aa721c81b2d0a2e74b288e43067a18f4a7693212b9a7134d3c808b173a206c548408ba51a5a143468fcb01164fd41e9408ba13a4c145ce881b0116450c11d90bd318a06b4dc8999d2e1a1d5460e9d951d760682721c33d10365c748a18c51173a18f4e26914134f26894c5886b52d0a08ec85e88a50b2a63d4b72851d1b8a4b54c62868d1f9642746769b910eaa264c4c6970501da5554b24801125527ab429e8df53c6a0acc8a844dba7ca029432c5143ab3208ec8a1881b2d0a136c88288551c86136c40d8a912d0a4414b6a94050d6a0cf411d971d2286511442a867d0a0633b484e90bd002218f429e94ed264257349fa98c5035a3434cce9da53b2a78d489e8eb52c91140e2ad9bcd211a140c98292830c79140e0d698c50862390e571955489b7450c11d833d34ea6eb426d92d50cfa0a648ce9bcd0c7a4234a7695e11c85450e40d96851f16450c4e292d52aea0db481a94ed2bc279228a1da752d0a08ec19e8fcb0cfa0a648ce9bcd211a2b624e5c2bd38ba084c6425283a9da57845904f8ba3aa6e0240dd685067a206c7e58f8b13fa51146e29f3910363e2ca2296851f9627f46e2867d242608ec19e8c510c7a1974a7698c52bc206b4686908d067a79d240dc81b2506631240dc23b070a206c0ed955490371ca49099655047669d4e7a89c510361d54e445283a426595411d9283288a69d4e7a89c502e61d54f4c5283a4262e7419e8c512506272caaa52838e96484a40dcfa32425272e35a89cb288a0cf440d98c50d91206eb2a823b035a34346ca9c909397511485e93052dca1474c7a92d5318a00c40128ed281175114782823b067a7874316808b356263144e58169233a43c4b62881b1a19272e4e5944481175a1411d82f89cd71d948da8d2297b739540244beb9326) (ReplayFast.packedGroup 6 0x69347a9423b841645cc6b28299233a26d4d26881a83c714740f1420b8416404e809957491c70af46ca8a85190a238cf82420ba2e63464a22820b2aaa08ecb8e8cb322e63594e4a9c4d228238d45ee9d1d1bea53b49909a79344a62c482d8df5228269e48b98d65114a1f4482498f5057a3b541599338a0b745cc6b288a520b615945e891731aca229482d9ced129a48e46c1807a99675c74a2291731aca082caaa9c95389a450471a8bdd3a3a37d4b32839924026274a76932134f26894c58894d114a4064659898b16a132ce8b98d65392a59941cc8e35389a45045ee9d1d1bea22941599581240253b4af09a79344a62c44a6898b204a3634b509c5d087a69741228cb31da9262e22990248477082caaa823b22e635941059555217a165428a8999004a631476186b083c720440f1898b3de2012491c8e6b1f2a5d94a6a9022841711141e9428bb2ea066a829ce352552414c5ee5063818660228fdc13523f5024e5aa8d728a3700d41dd8bf0a027404c28d9c60a027404c6b28eed389a750480989a52e3a28d46b292131dda7134c1c94ed2bc2024ca22931136fa2b648469063263a65c4d3c9a89145a15a4b32989d129a22945da8e2d17726f94b2e8de10dca48e4689976139420a2c170506392aa54548aa951d20c64ed2049d0131aca5c747769c4d34f2484c7d1809304ca378c0604093a02601428b9c6b50a35142eda2879d30b92f6e4088bda88a70af42929c5d0092362c56446db8db6114a1b5c58931e1466e811925088a76c848ce84530a2a17d476a8ce5031a69e40b0889120b27134e0e87010a327594af6919b373a00d443690f901ea08a495e88b51a15466eac28eed056a76349e6988d1db5118e54298f108c5114ed9e86db08a66c848ce919b37d11b6e4ba888d082a4674cc692cd05ca14548a685f50f065bf44159b3d1d9676347769a25389a53b4c588161126269e48a088b92bc26a2438085193aca48e40248d231b0619049759e709d9749f44b6988d1d95114e2ca9b21233a533428a9585311a114c4469da90caa065488a8f2b2799114e2ca9b15364246742299b3d39ea673436d44538b2a5334d90919d12da1454ac2927d0d165c547a58f33222a6e74ab09ebd3c9144ce69a927314c66cf2419d273367a20cc5318d34906749ccd9e883322666934229836b0a1604d4de289b5349a0d1494d804322e5114e9399b3d106644cc4da9a4d019a3c9470c9e41381a0d1494d8f3b1406104c2298092a2671c14066863d29da4c848999f3d041638ac56d9d45381a3bca715c63d29da4c84ae69273367a20cc22287bb22667cf440681ad08fa18f4a7695e1286248d4f209c911c5636544598d0c84171c148999f3d106618f4a7695e1389a69e49399b3d088a47f43e2820b101a06b4959866b08f60242715d273367a20340d68f051c5511ee31e94ed2bc27482335d273367a60d46c68fab0cd679d2105d133106618f4516856929da4c8406691fd0f8a20f40aa84a52d7a39540f18d63381a3cece969b7d1c5a4482899c63d389a69e4d1298b11e427034419863d29da5784e269a79019a3cec8999801003944cee968f05262120ce4199e41187a49ccd9e80cd23fa1f141aa9a252cca53b4e7c98b1126220c41cc9321381a44cc4e08cc13ed200743828f053c722034ac49f3d036a4064ae6833d28626df46c69dd93a5a2214b62820b0e263734e6e8f430a7a11a491c8fe91ac633d480e92fd12c639842ce812d267a348ca4c5133b81a30f41aa9c4d34f26894c5888333c8249ccd9e96c92266703406693f91e563602899dc0d106679049399b3d39ba382430984390e0a4fe40d687131e9120cee069273367a3c94b7892732c31278e09a89e291b74d3446d5273bc1249ca4a1c68b1e8549ce9399d2d26d2250c41987052dba0334c469b7d204a7604d3c836d15ea7514f808c3d1de63c0c3da91f0a4e74da4f5a8943010708141214943ae3a7114b8e89433a5a020cf5a927322660f74fae96dd26d211ec2fc898d1b460aa223dd71d3d6a49ccfae936908f649ec135848135fa62c48c898ed314a7cf429e8b7a84d72554fae9369019a0aa4f66826b2a7a18ecc52426ba4e64da410288330e0a75c41cc826b211a2aace868c3d01fa370a939d36910661c147aa9de524e5020e041971d3eba54544a19d2d26d22c8c642898d059a0aa41ee8da388f60b946d18d21126a1ec46668f050aba00726d1c0cd0c7714f4505c55d1d852c8e591971c81077114b8e4943ae3a5b744a188b101067114419870507aa2034fae93691e52608450583dc81074da4b6e913307ba7114041848105527d74a2082e5337a73744c68c3d019a282c2ae8f63003a20747828c78941730f429e855d1415020e61e9c4522660f74fae936935fa62c48c898a50a7a15741da9f3d162a020c406494390662584382483393764da208dcc4d043a1ab24ddc9bb07ba046c3ae9b3d10666c84809988d04820b944ba9cdd1c123b2e2f897150d163b2c00d411b93760f74d9090130236250a419db2102350a8e07e82a2937715744dd8833187a710431d838d137620344198c3d0786368c1398a3d3eba4c94c3a898d05ca700231dc38d0b0a26ec4068833187a3c1431d898d1f0a05cc1e185d51b4609cc8cc9e1d147a7d745ac98ed3d6a75d410287b101f201b20b9c9bb1066)) (q (ReplayFast.packedGroup 6 0x2a0c02684830b5644cce969013388a2ee48d09ebd05ca09ac98845ab8956157402684830b562c8c7e990133eba436c2c9855d388a55a4c528bb90a7a7af4f888f03245916ae71a84ab0aba16ac9008a3d0ada6614d3c9839228267c45ee853d18261aae35590128b5715740268483095616ac1d2847b035a1dea2d5c4ab0aba013424185930b56190c23d81ad2cc209cc7aa8df3009a15740d68a0d05ca140c782855b0b264684481901304aa25b45898943245937ce40e803536fa244223dc04d08f516ae25584450aba01342419f3d0b5637cc23dd0db3e1937ce2c981ad0a065984506827305ca3d546f9901307824a0ced2847b3dda48ca6f9db411be615b2321ce350956157402684830c86156c0d69a8d141a14f41728b1305b6404a589c1ad2cc2140c1e08b13250615d481e4643888a62745ce9f0d36fa190c80983c116f63b743928a0311326b44ed291ea8c871e4c3214e0badba7d742198e0b234109ce13985d51275062ec5281bb886658b40dd427384e624ea4add08d1d593f4e4b68fd295e710ccc768af3218912ae25589bb12b61694e46812b07f61d74809818b23420b9464d99d892b7256c541866a895712ac7cd8ffb071a2b14b6e8f6b07564e727b5c38d158a5b74b768b0502da10cc102824320267d748d09e511c020b94cee99d91a563dac04a8a9b16462bac8c6925b1d4a0c2c191839d043a5374d3a9b8915fa096a7fdc4ab1f363fec149894b9296404a149c16d3eba0a4c24199350b266e749ce91a119c60b94568998930ea392c28992ed3e1a53f47628aeb16062c8c7498c4b136273c2725cf05388a3aac40e8e4b17723d32149c16d0aba5bb4562939d0772081455d818b0b5a2c8c9a68c7d026a0c2c575918d0236064cb66829316d62bf47899e0513153fee7fd855d311a2c148954ffbb26a25b48098ffb160a370a7fdd93512da404cfae8ffaa257370c80944ab9f365bf4b6e85a509560eac37a44abadba15747c682050486302c8098b2309562bace36925b13d93e6e7cd804d0eba16927cdcf9b160a16941fd9013077216b422d8dc3273a5704895898a9b877114fae8433006a370c43699dd3a7a503449891911dd2132410980d104364c7452588ca9f373e6c2ae83c3026a100c1fd90133eba120c2c98e5307723fec8ee8d9d3e1a116ce7894dd00e64e849c489b5067a1334591922d147a0db4609930d1d5a4234111967d04e73c949414c13b88a7d7421998b123226d44c769ec11dd213245669d3d04253feee228ffb1b8650341728931232261d4c108f050a7a304c7254f9b8aba120c21987e50dea00d453190133eba71140308dc3281a0b94cee9d3d12624644c3a8ee909923c1410980d0838728f4092998515ca070c3044bb3beba63b46d6860d1765026e5c2809a9b877114f6086c11ff52c8e59198851b8667947cd90131f0609ca591cf9b2026298c1394dc39f36404c1fd82729f3709cc7cd8c3d1506370a7cddf5d04e67a142199c453642370c02695693d823ba426482e533ba74f41098f9b090661d4c028f051ff600e40684f6bb88a7d749da940d397a4644e288f6b1dd234ca139cb1d04e62c8c8099f5d2dba460c9399e850866382e7008a4b3eba71148129569099233947749c511a8505cedb09e3484e72c8c8099c0916392c8e0418b1d2dba460c93983ab3009440e4489059087a4c74231498b9316440cc5a44eb953652342754dc3b6426212555d4dd043a3bea31dc39b3c692dee01a891084d73c14c3a527ba306223263dc03518f62fa223dc0ed2245436e73890db08f60eaa83dc36d20f5368e26698b488f742347aa8d95379926ee4dd870484b7096cf16466ba3065bf2959d18301c92b6e766928a9c5720cc1ee4e6baeba3ccc75d9bc08f171e2c80951938c7a71348a092a91bea53b49909665073238d49fa93093bc242d456091932211262e60a848d31692f6e69d8bdb1a6101eedfa811301a66f4400d505b842a3f2e3a2897082373a5408d4b83856a074a075cee901d62e0a185de3d0615064e78e934d032540aee228f289c8749ccd9e4cb390e22074631c17118c52bcea628af28d770b5435d52139e163e7475189c892675b3475d4d9b9a46072a4e9c01313a63c4a1d1dbf52025322ee1285db191652344ed8ae3162a3a741d18d9aa487490c7764eb39d66404a40dd9bd30fa1c62115d013381a3cea291dea513b1446eac2911aa2e76fd4b8a9bf5060a45ca88ddc0d060a6fd40a491738d163cca8e9c3b523a665923a9dc0d2b0a3bcc4b69c0d0ea62f9444696fd205a45cc9e6865d2b0a4514d48911b3e7a0b94e068f03163a6924291511b9d66089488d89a89ea778d480a8f42a2e75614e068f2a87a736744ba939c94e76574539501387a6404a11dc1a333c1082e7d28b5507410f4e1e99305041608ecaaa91731aca3d4cb8e822b10363d5449943d3a2e635941e98595217a484cc628cb32e3a38d44b8853d1c8532ce8b98d651966082c9585213a2e635941e98950926724ccf084cb3a2e635941058a2122e635941e9820b134a25344528cb3233a484c77682cd2e3a5994f009d7107326314f4e8f5520561a82659d1731aca0f4c1058eed344a5994c588161073232cc7aa92751f96631451e82b505024c247f2971d1aaa49340ad935099677a74105422b8456082a7a9c20b2426) (ReplayFast.packedGroup 6 0x71348a082db1c8638d45ee92a91bea14f4d129541229a1ad4dce80933e7a28f40da826d076a65146a5928d0d2a300c1598a7b2c41300eac299451e664f341da8e43173a7d741dc88f13d12165480a84dd34425614ca28f330f31024ee4a9c4d22820b6c7218e3517ba6894c58914d01266d441298ba881270b6c7218e35392a59941cc8c9d36827274dce9c4d22822f7429e9a79344a62c42fa9585229a2e7404993cd1d8629ec562867134f265b4824900d1daa0af4ab292cd1805024e16d8e43392a71348a092a904ca6e7471a96650732327407e8b99222a6d04d3c9a252a8262c4c309c952cca0e6416d8e4336822a74e26914125520994dce8e35193a03f45cc9115393a68940b085f5229a48e40498ac50f5729ec52d513b931a3f04d6e8ff285b7561435a9c95344a464416d913b04620b6c01d82650d6a561425c913b8ef60e8c89d8a7b299a2a8c3d54b7bb9b242b4cce835d1d4661a4a429f751cf601ea16ddcf510525614a788ac505620b94cde8a7b09c51eaecd487ab0729328e6519988a46710a4da887191cf22b34d2a81baa02776348ed837483b72d340ed4bebb49a2faa25dc4bb2025020e041901288e711cc809490b9216404a7ddcfbb20253f4e7e990128fa71f4c8094adb95b6404a4a1cd8920252c4e10890128ea71d4c809511ba236404a8e9d1d3202545ce8b990129c5738ac809528ba516404a4f1c9e32025236e46d9012906720cc8094c939926404a1fdc3fb2025184e30990129db73b6c80943038606404a415c82b20251b4e36990128de71bcc8094f739ee6404a21dc43b202526ae4d5901299471f546514a5b94b6404a481c3c12025320e641901294c7298c8094c339866404a561cac32025048e091901296572cac8094bbb9776404a1c9c3932025134e26990129e773cec8094f2b9e56404a209c41320251e0e3c190128fc71f8c80940d381a6404a359c6b32025138e27190128d171a2c80947138e26404a2adc7d52d213bce77990129dd73bac80943cb8796404a261c4c32025140e0fc901286c70d8c809413b8276404a6f9d111202502ee05d901284e7155480946439cea404a3bdc305202511ee4b69012982740b480950dba28a404a135d94d202544ce78a90128037006c809407ba62a404a769c225202549ee0569012a0f7785480941f3992a404a881db352025010e021901289073b348094c0b8c4a404a5a9c04b253529eee0690129cf761148094bebadaa52b45f5423397ca404a449cb851125294e2de8a530bc946aecb291ab0769464e8c9801084170ad41054203b28a659493e802489473ccc96044eb8a7a49f4e549012a2f77254a769321344a05840f1434ba0ba73f4ba2834a98f706b450644bba4fa39d47fa84ba87a710b47854ecbb11a404a041d88d1e7547ee93e90129b4753746d1500b964615342c251c3936a4d348e1900b23f52d6e2669e9c83177d74c58919103163212591cb2336422d6a811c9fd1a4a46ea97dded5073271e47dc92fa85a710cc038826120460b4a97dce35086647d46529d1d25f63272121c24320251b0e30591c4929763b45798f6530512c8e5918b9d12962d6c2ca86c320262c8c3c18b5a9647404c5ad8b2307f61b6c809988d0106164c36989bb2dba2d6c2ca824105ca3b2c1d583d29647404c0418593311a2d6c2ca8b230f8271b428a8c7b13766fd4ed481951b125c548bd89ec98f72d6c80980830dea2c8c63d9c6c9647404c93e80830dea164cc46896d0d163d2c61690690d667af28a1c29522851eae16e922a957725d412051bb9e3646ea849d4dd212608748ddcf1323750cee2808af288e712acf1a9ae50de512ae66e8505037905ae0b5901296b72d6c2558473040a090c809833b157671148d08bb933b27af46e99f1115fa7cb4946868d3c592aee19d8b5b08e60814121901315762b1425589a52dda2c141ee87ab01d62c8a129d9dd3a7a06ea3d5c205173a52344ed87ab04a652b4882433b89562d6c23982050486404c4d296ed160a468417299d906760f740758b2309d652344ed81b309464b9219dc205391a225419d8203101608cc83540eba34274f4cee9c453eba38d4ab480eb1772436426481251e9a7af40dd8c3b3e2235ac10d447396b64e7455d84ab31ba11cc1ee8e7b14f6404c429988d16a66fd43594b53b6fa5bb4f5e8af52b9a4c449fa9ba11e56463253dc4330faa71148d08bb933b27af46e99311399a4c7453d82e09cf72d6c23983dd1cf6404c8d082e533b222545a94e7bb11a39ea239cb5b273a12ac582847295772d6c2558b9d313a460cd8a83dd1cb62c8c55d8f0327392d6e5ad8c0b09063c0eb6e83aa9f773eec7814c0b9816164c241855d0956477472d96dd164640940c688913e2248b47818e0b20263eee7dd8ef29817120c2ae84ab1816396c5914483890615742559585229a440c8099f5d388a370cab485ab23426e7486c888d33ba74f4605925b037607cc59151038956120c8a68083373a11cedbe80351ce20eac23980c3393a440cd064b5b890615742558e43391a460c5ad9b9d20f649ec2d5901337ea1acc7699ebd164641a403d875322293b4e2229b7d2b0a1accf5e8af520d2573488a8ed3349116aecde91a0a0f76e74ac29bf1112a207489d8d2522a627d427a80431e96404c88a9c4520f5120e2ae84ab0d6a))) (q (q (ReplayFast.packedGroup 6 0x14942e9890529e2362cf4041739522166c1e2817288172c8cb6a840a96771934de695a51676494a205c75d0816004ca5c4c8ba57a37aa5d9c415176506eedbe83bc9567197455947cba7ea50e2241cc0b090601ea68dda5d1a3542ce8598c14a0573acc81592c8986730cc621c6db158930cedce875318664f34222958504561facfae8c433e7a36ec1ae8355344a7134a7698b1232260e4af0892131da36b40728acd12aa5234e2290d93d821f2cac2914d03766cf490582db19151f2e3de87cb04ca4ed4e7e8095067a256c73e4c43beba561462180e513b665141aa853d244130ceac2822b0ea630cc62180e4986756144ed92c10a7a34a23f5cb1d0fd60ed43a98b1d2b0a30cc79d9b9d06aa71348a0853d07463f421f9c8db07e530ce3a98b1d0fd656146199b9d1e960d54d9e9a25316224c41da853d2296654407282e52a2a5d42619c7530fd65614cb283b513b623e27a5c4010ea51fae3a995851b761ed43f58eb3395a3d2a3f5cb15279a61343a99f3d2b0a1fac17282db2dfa30cc1198f3b21b62234dce865d0c7a31446989a25389a0cf4da298b1106269e488a93e535223c2c2684c338ea658443f54f4b911a1d4cce447eb8ea61facc2695851e9650423f5d84d0fd6184a3a9c75318666cf4ec6906300851d4e3a9881d3b1a2c8c43c4753bb1a2c8c07295150ea622346a58cb32dfa5614df88f631d562fe2021c753111a76346a58cb32dfa2c8c0729585373a496c9e695150086020cdf88f630711020ea8a9585103a4a347998c80808711ec02191fb0c863cccb8a4753bb1a2c8c07280790ea63b4cac28eb318666cf4ec68d4b19665bf459180e50bea020c8e98ef3373a445435e926a810714f4d9e95850f6a3a8c0ec4753bb1a352c3a983930c26250e321846aa0c72c8c83180e48ea776343a9911518666cf465996fd2b0a250c0418a0b0541250eec68cb32dfa1d4c88a86bd18666cf459180e50bea49acdce4c33bb1a352cac28c331286446c1d187532e2a0f2c8968c4112c549ae76e9b4530ba61e48c4836d2d5a2bd4d96885d2a8269e48a0926b1af11ceeae68e390e75418e01a9062996776346a58b2301ca32cc7e9c38d1fa546ae8d580cb1d85352e6a58860a53726d4545929a9f974a941d68c84a2d768b4e56863b8c762952275ca7b1f7529aeb328e1327627cf47f586789c2754547094973857a71746428dad12e6340a939d18324e544eec0694ad20b9384ed1296392cc9126e822821d1d110d8e1729c1c8957084cf548d2a88e711cc2558362a05702e475942738c8609cc03d508b9e263bec8454aa3954666a48dd521b9a96105459180e50d6a561490d90c3111a40ac58e9c25093540ae59180e50bea4534a8a902b2a7a24d4d0c87b11c26640224ddf5d0b2a1f640ee95189c2769541529b5104da384a6a5cecb388a352c7948eca9a973b2ce228b232041384efae8c851876384a049d01d15e53f6e75a8fda85b70b6c72185f5229a7254d129191012600846a59f3d0936191489d9e891dd229ac275916b1a0606428b5d13b09360802275c6b50b2a13acf704a6b931a56143ca83ad279a6b7440086dd14d662243188ebb22d5340e6818d2b07fa56b40aa883d1a6544ee6a59f3d01260084e4a9c4d22820b6c7219585227614f48fd882904922f74562974514f63bcc79d83f2a277352cf9e809300427254d1289312b0a0ed4ca28a7b158a44ecdce89db003144ee04980211a967cf41da8a7b158a651440e849b3d9a7254d128931134a44ec68a8b130101126e6a59f3d392a7134d3c9a2512620584c5885f5093614f47de83b5328a20747e58c85057a7d74a628a7b158a14047148d1522ca6f5470e8cfb34013f2e6a59f3d093614f41da8fbd392a7134d3c82db1c8645346368fcb14f62b14c688be91f253f2ee4a9c4d34f26894c58962d04a639e4d2a89cb27c9126ee4a9a25232262c416d8e430bea453424d9f5d0e3274f4cee8ee91f96321224dcd4b3e7a024c0109c95389a4504d3c9a2531620b6c72185f52b0a45345ee94a51fca5d140528745190a4f94952951518da0b9407285e51ee652345629b9d03463d946994d4b85b6390c2fa914d1a96126c0719df912e1126ee4a9a25232262c4fae9b510e3274f4cee8ee91f973f2c10940e39a96024c0109c95389a450416d8e432b0a038c8fd8eb310521ed41248bdd158a5d1453d849a81c7024c01082db1c86561407189ab05ca25e2071c98d0126008416d8e432b0a1ad45628fc104926b7458a847d10521b74c4480e32b6a128c84940e3958a3f04a6680e29a9714f40498021392a71348a09a2531620b6c7219585229a352ce8e8bd930525d14efc82e51b5a094c4d58ac508463f026a5cd4b0a7a024c0109c95389a69e4d1298b10bea56146fa8d5336a236b486282bd27ca0b944d58ac512ea113411d4d539bea352ce4a9c4d34f26894c58914d2ada354c02e8c0331da2bcc9c04c039a9637d48a6956d1a6635046a19c95389a69e4d12919131620b6c72185f51806094c91993e51cf27a04d2a8d82980755b46fa8d4b392a7134d3c85f5229a3e4c8128ed538ba4cf41094d4b8a7a024c0109c95389a69e4d1298b105b6390cac29aed042a20ec4c68ed505ca26ac5628fc135ba108c96084a31fe64d344fa92ad00f5024ee4a9c4d22820b6c7219001392a) (ReplayFast.packedGroup 6 0x110e53d8bd50f2a3e8cd2688331e4a4c946698f5524ea52d44da93551e26118c2fe85750c5a110c1fd8e8d097a0dd451e907b0272140c4b181330d1541eee1e8edd370a06c407e8c5d20f66c92231c3fb0a7a3acc23184bd06ea28f40049c3d1e460a22231ceed389a53b4d3c98392bc23c140088462822740cc5ea812b14c6041408989e30a7a0e8c769883303661c424f1c9e3025541ee7929da51cfa0034cda907b2c1a59f24f1ca63020a29ec4f1411394c6041453d879517aa044c99a8d2b351a18f4d128931103a29eca8a8bb122ca0db49de8c2d1e16190c52d91029a571f94219853d074647ec759883338da1b3400899e504561bd431e8979389a4cf455291411a5665248448d328227298c5ea9da502263acc40a8cba822729ec1da4a5b8ef6296a891cf251e0a5834891806d026a6f149de91029977041429e83a31d6620cc00899e5045628d465d507b98fa75b483d40d38ef60e8c0698fad022540ce09590331206406c0959033120629ec86090db1cf6138c4198f8d165614f400899e5045610ec37a4b2b94f604ac81989032182436c5958ac289c71dec1d1907a94b7296c419490394f6693448184e31be65362271da4d14f6240c941850307f628e42ca89b5045636ec3f992db120137ced268a7b12060fec51c8fa310664a0c31e9a25389a62c4d3c89f1076a7cf4c7c8df3089140ce0958a7b058a304c81984e3349a2834c3a883318f6263416293a511b6104c26191fb0a7a3c141fd87ab06ea12f45028e35147a11ec8ec812488f760f4e3e98ed15e668f475c47ab9dda53b4af09c4d307269e4d1298b1002211b4b948fcb08c77a148128ef908c5104e4da841321c940ce0959033009a0414745ce8b0f5620ca745ca7b0746278e77686b3389940ce60982c514f631ec4f69033274a130c46d853d07463b4c759883313c63a2ccf249e393c638d40088105164611ec99a81f32a2a2f746c29141038540ce6098a7b30e9406e531810482571d4c53d863d389a04acd9e83a30d651fae3f58b1c825729ec52d87528fd729ec22287ea82e705cc52a4d1b887a79d43de8d1aa477396c939509b836a68641cc909b36a1256e4ad918324761b6c095523ba476406c9aa90330fc6406c9aa813b1dda53b4af09a2502c2430c91d81230c9a256cf4e89c52caa150c34989ea8fc7406c861923b074600ec17287e33d2a4d54f92903326f1406e09d8eed2cca0e64e26983934f2430c91d812305ba5d141d180d312b6406c8dd86d305ca20acadc90831eaa49d49ca8a3d20851b4e09d90c3074648ec01d82651dda7134c1c9a790fd1406e1d1803b04ca048c16e920b249a3bec9709bdd0fc62a14ad0523b8276256ce7a9dcd28ba48ecdc494f1203548ee91d81d539ea04ec4ad90c307463bb4d129c4d316224c4d3c983925421b4c8d19945103a40948319c5d1daa56e4aac81b504da5ac4255c433095634ca369c13b12b63bb4e269a79344a62c491d81d539ea7cf4831d025057a3654c768dad131a545476a9063083104ee91d895b21860fec3bd83a3098a777428a813b0da6100c88c814339ea51740ea9a7509623b545028ce5032a058425e9c1d215a26345bd414387f613143bd83a301a6048c01d814305ba13d41ae90733d3a49d49aa91cd3892307413d413ba1860fec746895b07f6777428a83a3080644645aa8655097a281493a9cf5027620ac64190833d3a19348999c492caa74a4686440385ca20ac1d4523ba476100cee681a9211646ecd7c935539ea430c1fd895b009630522a1dba10a8610f2025dba1067a012c078523b880677340d4908b23766be49aa9cf512b6430c1fd8109067a0e14b2a8755374226349a09ddd140a70f474686551dba38844aa951524766c92845c4033b9a73d40d4895b21860fec84581092b826eb4258901b0e41422e2019dcd0352256c84595c10c5514ce54a9e2c8c573c4c77d8f1b0c564374299508b88067734e7a81a912b6430c1fd93550962406cdc487a12115100e0d490c312b60e8c091803b0c9a100c551924d13a63bec78d862b32122e8c2a986ea9547430c1d18aa2880719349aa840316752deee6c85c916f5430e4ad90c30256460c009921b3b19430e86190d11885420eee690830075310e7769c4d307269e4d12919118863d2c6e88de3237651746594de39dda68948c88dd1389a60e4d3c8c433b9a32ce01d92d8a187310cd909ddd0eba2c8ce46854d3229310e4ad8c432186004c6218eed389a60e4d3c8f4b19665bb4dc4945d296a05ec90586691bc62254f4e8e1504ca202c24e896321f20a0c835944c9967434462150c398863bb4d1291913b9a49340ad803b2571310e7a58c431f46430c3ae99a12c5234047a58b78a187310c2628f4b0962482c86183751f4632cc8d584bca18726d40d986ca9967310c7d19ddd1e962e440ca8b55140a3a340ad90609887460c6598c429f6771245918fb2a35723c48d54f4bb642256c7a5812b3bba2c8cf644f4b9dda7134c1c895b1e9662142b996e09e971ad44ad88f1389a69e4d1298b102564d54b6a8f4b085226348618921289a418e1d28d0ca1875bb409a8d95218636a4eda4f4badda7cf451e918d23560ed4cb298d5112a0c747859ac092b73e8c8c18cb30027460c16d4153bb9a054a645de61149601f22e9c5d3191512ee27a84baa4a7)) (q (ReplayFast.packedGroup 6 0x1fcc82952d3be7a49d4941922b25c6148431d98dd25a6414ea6c81b512ea414a541d18325c60e842905183a4564b8c2908a3923067ca43c183fb2181460e51c8b230ba148ae97195f08be768948c88d2090973bb4d1298b10416212cc2a8d6a8c77466431d85f3245614848cc91830f0548ae2f986129a0710cc681502ba3f640aa8cdcc55233538ee4c28e3aa537693494d4fdbbc3a3f6a429c61310a517ce2f9928930a24664b24922b3c52712454195f08be746644ad90c124e64b8c29085f3098a6c8491145f38be62ea43c152e38c26402ca34463b92b64302649ca551d12324a605da2d18166b94971863a96a769345a94c5b83666512705cb23020a3a0c14c96fc9d073e344ed8b23020a5234c4e913b1d0676447058b8513da316c6dd91ad1cc5316e7058b8513da3e344ed989d1646041462d812b0b4a145415a83a1032a080ce364e0b9f1a523489d8e833b222c8c08289db313a1fcc4558b15235a27b4731dcfd18b649140958c2d04161692741d48d05aa0e943f98ae300c61ed487e8d0d1d0639f262dcb23020a78a2805c6b51646184c80592730ea62a0cf5a87c51842503462d9cbca017402c7318613164626947058c6b224a03aa705c6b51c161d4c026861316460ee463593353bda102cae08fb319d75374f0293889cc7184c591900b1cc633ac02a8015388a388a675c6b51c161d4c026855d19d62e2c591900b0b0a184c2ca81132386456c7b183b938d9398e35a8e0b0ea601340b685951646044c2ae8613134a4a347318b8b2e2a65948c299bd026a156c5b28ca316c533ae35a8e0b0ea601340b685951646044c2ae861319d608cc8c299bd1946402c9468b8b2e2a659409a855b16ca2d8e5b18963121a318cb309e1d1bf6022cf1281da98c72104480500b8aba1ad47058753009a402a119cceb0d6a382c3a9804d0466398e77a855d1646184c73180551086318a731c6b51c161d4c026855d201615742ca8b230226184c9468f6332ca398cef64ceb8d6a382c3a9804d0b2a2c8c089855d0c2633ac53d950d245a00542c2915b1ec601e46124a7b8c2661c2675c6b51c161d4c0268233934a15748054b638baa2d8c61c4e0bbc122c8c8928e0b0c271654095861305ca08cc6758a7b1646044cef68c0934f22bd47e9933525660154275897b19325432959ca7b164633ac7e99335025662749598e5b10653f4e7e98a7b82560a6430984c505ca30240c6889114f608ac2759ad894f704ac14c8a7b0c2608cc50284c505ca6274219837520263b6ce1e92731c6a3024e3c91f53daa0e64eb896dd329271a49e08c7320ea0a2c97d4cebbc1204aa4a1cedd006a1782309c61323f6250c6758593179249ec1d1883323f614f409596dd135676e22c9c59324f6250c3098ed314f604ac2ca91d305322b6a8e9cb2302263a8c8e9980524761bd256dcadb020933ae53d812b0b2a33ac79592db19fa2c8ccac4ceb8256164c93d89430c260e8c41991fb0a7a29ec4704593a4f6250c30983a3106647ec29e812b14f626942c98ceb1e563bcc5244ceb8c2649ec1d1883323f614f40958ceb1cb61802675c613074620cc4a1927b134a164c769853d14f604ac21999e50fca37044f68ea332ca207414c8105164633ac99a527b8c263b4c2ca927b1646044c0d98a7b32ca3acc1218b232eba153293dc12b053204acc4e8943361a184c93d8ed314f6131475981b31ee65d74785998930ea0fcc7704f7394f665924a1c12b1fa629ec4a18f73053213147468edb22d13dce4a1812b313a3f4c3098a7b0532131425e90131d1a3acc41287b51ee608ac1f9836d32ca1b7429449439fa604ac53d89430256627414c84c509d6404a4a1cf2b32b1184e53d8613156a250c76d846b0c8640ca4d5c12b3421250e3098a7b128626ac0958a7b09c605ac4198a50a06726ac0b5812b1d17627414c90129357184c55a89aa95b713147698ea315b63a2c7464adb874634d48fd8a0506ea14f409588589d17131453d8ef2825704ac7458adb2066304c5319c3d14f61aac91e80bb006a030a05dca7b106602ec8a94c1394c6131411550339d1604ac56d8a63098a40cc1d1883318263d54738822b3879304e1d1883314c647ec50284c51da606cc759853d115670f4dbe8c1331924394ba28cb90cba1af425e84fb1d19304e5319c3d140a29ec609904b014a0eaa825db7d19722c448254adb8256298c7459033025629ec262837515b66324221801b0d662bd406984bd27ea334cae6883336fa45cce1e40d39d16110c26280d28d5769449f886aa80371314c1e8a7b086614f41d191fb1da63acc4198a050d9a38d45ee8cd31ac228a491e84bd3d7a6614542852527e23a8c66e9a411d7263c423e8d6334e1110e8198e8b06ea3a34221853d074620cc18444439d163a3481990391d1640cc53d84430036324256dce8b098a40cc0958a7b18262b6c229883307460c0c94584c312c66062229cc131d1640cc0958a7b08a6130c7d484bd19a7242c8fc44539c6a304c53d853d23f636e2069ca7b1e55454ee1280d322a5464ee4a966507326894c58843323265d642294adb9da62b6a221c23323f6184a089d2db19f940ce09590330226110c53d8bd50f2a3e8cd26883333123c949928cd31eaa49d4a5a89b526aa3c4c23183b52e2a7cf440e8f05261204045d8912300a9) (ReplayFast.packedGroup 6 0x1b7471e92e309061bca7f5da25126245d4a8a8beb0b22576241ddeb50a2a2ec2059d13b0fa615ac1aa9a2502c226d4f149af506260ad428080b323f646141aa9c4d30726894c5892a11076207463299453e7a2bca41dc355344a24c4c5895d9290255b41049f4d10763e4a059c0b33d6a7cf47f597f88627513418983dc95570d8c60540239b76008a5a9c9b5052a0e945a94c93bd5a55f44da8c933c6a2aac1cd829517a51f4ef1487d311a61f946558b8513da184c2d29035344a7134c58816122820ad42808059129620f401a91393e9a356a255d035344a058415a8501389a450449898b10a2a7074cc6894b02aa20f42558c6513960eaa255d481095600d401d4cab91a61f4c31e9c4d34f2450489d8cab0f82136a655c7d311a632ac89d8d733c5247ec4f68b730d6a33b404d8943226611cc6164d7391a632ac89d8d730b4a18f4a7695e1344a0584d7a8195056a2d54e368c2d3c5247ec2d28b730d6a33b428a83631696302c4598dbb0cf52d2e212893b17962d2a459c8b3379935ce469913b0b4a18f45168569344a0584c588cab31ba1f9482687d33c5211146b983d30f8242c21e9c9ed162a2dcc8fd894321ca65141e98c2c9ae709846b982b51eda3dec1968c651eca22ea7bdcaf302aa20f46a14cab91a64cd4461c63d344a5994c5893b1215754544719c9091a71f4cc4e9e2911a63d545c2861307b242d43c190ab2319234ec4e9e290f0678a4469913b0fa640d4e26914116e642ac8c688c3368a1524f9682e5195616b401a8f7a918778a43e988d3206a71348a099f1145a15a401a91390cb2230c5ec94a53e9a1d1433680c51f2542ae81a9c4d228267c4d3c85d90cba42ac01a91390cb2146ca529f4d0e8a1b0a855d035145a15a4a769321389a4504d1298b12b9a42ac96596bd1caa331466598ed30aa066cc1448d3b13a78a43c19e290fa644ecc4e844508662c14698863d18a237b4e269c2d2282234ca2880350775234e31e94ed264271348a09a2531622c1421988d30c16152401a913901ea1964a5298293e9a1d147e58fe3238942aeae692cb198a4312655d1fb08e711cc80a8f0b25811f4ec4e9e2922761f4c382878307b91f4ef1487d304ca0f22951d515206a6894c5890c52ff27cf495141aba37660348dd81ab195676949714d939496364a45dd0ab11751f0e4c687c2a577677495d47c3884a1d54326908d0f851caed1298b112421cac5359f3d131a423456590e48ae726d43bd85731915258e5be814d1a61186e30d85a480773874a524153a95a3c6a5b9ce25058a2f5497143838c9a6f32951c0fd01694b4e96983832545322e6458b72a5a738941628bd525a5046e4da85a902363c6c9c2834a8237603448a811a86975bd41a552a3a3464a8c7c58153007616f478d896309ca05ea01dcf8b0c2a322c01d417381da434e4da90d308fa19345398cc28ad726d42b592a339ea0e14f4e52f39aea4bca2cdda790b36358476a853d05ca05ca1a9d0e50dba19341a9899b3799078e8fe8e2b03c6203230dc61b2df9116eae0845b19d63c6a571cae3074a3c6cf028163a35a73f2571c9b515c643f4a46806302c639f495a8cc29e373c6c7898efb25c5132ea269175099654325f5da25316226d4a8a8a6b1f56431484680fd131a2d4e0318cc28a674e14b7a8532a4c77ad4a2692633bd94a6e94d8b5317d63bec78d8f1324550cee15a833a81677ad41ee9b111019322eee6945d1df63c4c78d92d29f5759949d89a25316254544a0513bbc52184a2f9c5f31dd9390e721948d22767d748fe87f305aa3eacc1a8eed344a7134c589839388a468443683193af23f2c6454a5387aa0a42775c7831c551d6e3bd9c25249a1d6c4628eeb2d0a294a955c7052556382c99a8f8d0166184c2d28eed1006263415a89ed170a2c548728a6b0c9a23aa401d5151dda6894c5897f9218a03f4f9e853b328902ce70593351dda6894c5880b30e563bb4d1291911006206ce364803b13a382c99a8f8d0fca3b8c4f68acd075a3bb4d129191126262c4fae951512423ba46819a55100639e2059ceed344a4644fae8e0b266a3e340599c6d03a60ad477189eca557382c99a87051f1a4aac2d28eed344a46448f9926338da72b44498b8313d947ce38292ab0b4a3e3476991fb112671b44f681950f8247ca955c6130b2a14f4c4e8e0b266a3e343f29f5d1dda6894c5891910e326294eea99bd33ba71b4e56889313da3ba439589211f96340a741c6f533ca3a0c99a4cf39c6a22f46798c9d0cf24564da492aa9c77472471d83bc8b1709f413a841c8b97172c2c5461ba0164e6231dcf0d28c11f0ea8a9a19276219e41a480fd347a1f0c05a42db85320b6a011c6dd0046439220ddebd1e9a4c740ac8ccca3072c8c805944c890727d49a691330905058e571948d21fa058a971d2e33e520a648c152e3a5c6148496990c1313a106a969d18325a618ec97185210c3626440c08eed29da5784e269a79344a24c428a8b9d11726a243808ef90dc2469468a92a513254b4e96992e326314b4e96989552306188c9418a8329b226d460d8901291a39f436e8fc33211306ea8a92d295074b4c4aa8a83230618ece4a8e9929da03f4af095910c46306a969ca8323060fa2541d2e30a427cf454182b535a249d44c691830c7648ac9418eed212271348a092d31202)))) (q (q (q (ReplayFast.packedGroup 6 0x207416d8299134a30cc81a8a6b349a0d4ce26914125a6046c5f582b5344a058426591fb10052fae4da91750b522facf9e8afa86a726d4a2688ab395a28645f54a6bb44a0584c5882db0532250c4d28c33136a29ac1a99f3d17250d2e744849b29ba0d2c78d52d385b60a6410d881d128626945b98c33136a4b4c45586730e567ad2339c8ed291a19cc571472b85b60d545b982991286269461989b51156086c40e8beb0e567cf4769994485b7250c16d98dd134a111414c8e0b1d065bf2705ce0b02da086c4a189a5392a6894e2694ed31624504af087731fb269e45dc90251ac27c44ba682bd2e9236b486a8d6a9c170b6c4a188531c150b6e4a1829905b605b4961816d05327254b3293b1389a4504c1c9a79344a62c4219821b1286269422287731fb2416c619917b2a2a22f43c19bf912e640928bdc43312862dcc309944d22f653c43f59174a0b77254e2691411fb205b43b99a79344a62c4219819120b64aec921821321aa54844b185ca85b77254d1298b112862dcc429933505b61c14f9e84d28dc70854ee8421b8436250c4d28b7305321b8c6198355344a2facc5881610d962e4ca4686731b76276c3da8ae2972744946dd8b15203a45d45c98fab0c262bcc280944c97272e4c94d944c8d97250c14c89a518660d544da85630d952bee4da8afb21ca603478d46e38532086c4a189a516e61114371901d186618f4d1298b11dd63a0c9558dbb12421d6a775c63d389a4504d12919131620a64371901d0436214cd0482691fca5d14efc8dad2a2a36ec4a189a518663bac5c28e1b03c53bae4a187f396e622aa371c29912862694619821b128626945b984450dc618f4d1298b10fe63a0c95584d39242134a3f9c63d29da4c84e269141344a62c4371821b12862dcc429816d0fe61dcc7758af311863d5416a94ad356a573478d8dbb0a760cf40b148c3931a250c35a88c31f565234309806311153eae58a81e290a70a64f148783088a214a371c21b12861b8c0b68fab0fe64aac5c28f5502da18f4a769321389a4504d1298b10436250c5b987731dd657345798e1312d6078e8ba8613056a5132709da2512622ec405e8e128fe706449214fab84361b8c31e8299128626942228fab1d063bac92187f30c261e0ca2652438c7a71348a0816d0ee669e4219924320b64aec10946e38c7a53b49909a2502c262c44a18b7305b61b2c5c286e30eb61f140f146e3a95a0b5478d8f551286269422289210dc6176c72187ba8dc77ad4371815b138677b2365c6cb1f561ecc36e4fabb44a62c4a8a8fab1c26431407e908d131a0f6a10ddf3d1286086c14c89a51866468c4da86dd291a20ec2b1c9430532269461989b521ca5d145b9856306aa71348a08bdd08aa2ca241dc9b506aa68944989eb50e5620ec715421bbe7a250c10d82db02da0a64961d2ab2df90b6e3f29c9512862dcc939870505b65bf4961875a8437250c4d2821b053230ca10dc21b088a6274e4a9c4d1a067d34b1e91b89a073bac6819c95389a45040b6877329da4c84d3c9a25316210cc45c87830be63ef47c98d7b1daa2f6c30180c51a6231446f680908c07471430194e497b7531433a8c849f273ef4219883d1f2619745ed45f3b92a3584e264eebb92a7134d3c9a251262556476a4d03b92a71348a0816d0ee669e4d129191126262c421981913eba416c95d8ee90426548468a9c95344a4644fae8ee9389a69e495d81911efa4344681421bbe7a250c4d28b7324e630cc10d875b1dd5086ee4a9c4d3072086c1529d790be5086e0c89c95389a60e4d129191126210cc86c9c451752086c7de879b25451d6e3658f8b0eb6054a951d9dd04251b8ef5a86e322e91fae7719dec92d7276c70d896b32890b6e38285db2669250e4a182db0532250cb7e9e29088a1fac3c18ac4928778a45b98943254626d4309939d0a2a212c602802304167c3458a842316263674d18922c841740747769a2502c262c4309939d23ba0ad41058501095648b2425ceed2cca4ec4e269a79344a24c4c588613273a14548ee951532022ec4471881d24e222b4714884b1b3a7c348fd92c0a547250cc4e9e290dea184c3c1939c94d7599453592a3211a0e0a951c7c32545250e4a18b733c521f4c2b5913b136a15cc0118355389a69e4d128161316226d428a90cb067625d47149c1d1b2a263447587708677407496e8c2516267cf458a833b0df915ce5b9857338c20f724a1cb733c521f4c2b58573227626d4011894313f512ae5799f3d1625250e21191fb06aa68940b085151286432c2558c9316a6263455544abb6da12ac39244238e26108c3268483250676940768cc2a1970d54516856929da5784d1289310d6a3b74dc295d91642383451a90ca928747ec1aa9c4d34f26894c588943181675124a1c35529da578451d49fba3f646141aa9c4d34f26894c588b9d088a27ec4a19f2d18172c4cf9e8b1519262d4c4c691511815324ec56913319252d4e4da8b5321262d6c0d5456b8ad61f4c1aa9a2502c244ec855831321a645d420c8515162a480a869c3552cca4ec4e269a79344a62c44da951517d6238cf9e8e290dba1bf407e90d3131a5fe2901d20321a542ae1aa966527626894c5889b506260ad402c90ab3bd90c4e4ad83128ad71f4c2b58355227626d4f148b73016647ec1898feb0e26108c58a92c102e6) (ReplayFast.packedGroup 6 0x256c69a4e8b9d16116c08285ab3b1a49ccfae9c19140a31ac525898d104a2ccc25e4a4b8b567634b6e9f5d1c027944939983d377a71148d099dd1496062c6729afd281a6a242c5836b24712cced6e8b151666444a745c5ab3b1a49ccfae845b020a70645028c6b08f20dd4745925b3d724a742d59d8d08f249ccfae845b020a7064502925b11aa4f5438196991cd63d6c71847038b5676349399f5d08b60414e0c8a0524b60de40ea9a751a861c0cd9295153e427cf47c48b728e0716acdbc4d439e667cc2735c45b020a16acec692733eba706450296991cd63d6c2d493713eba116c08285ab3b1a5b74f289bbd307a38049399c19140a16a47aa8d430e060db46c9842b18f1364efae845b020a16acec696dd3ca26ef4c1e8e0124e6706450285a91eaa350c38196809a8749ccb6e9f5d0bf21074ab69afd31624644c769a093e7a09b4ca28d430a7a364a7adcc311eb67122635dc3d08b604144ad86289eb731347ad445bbe1214f42d59d8d08b631acc3e8a05242621cc7d184bd104a1cecd9289db328a7cf45694fa3a58240144ed9d1890e73d541ea88730979484e9099c3d36fa16acec69f0918d6085422d8445377a3e8c71d84bc9f473e8c23c9f0918d661f4502845b0a7a2e742d58b150db23d0ce5898cd1ea62022909c4793e1214f422d8c6b30fa28147d18f550b5676341ea84bd0db23d0e58a9a8d1e86484cc4485b5108a42647a94fa3b87a6df42d59d8d3e1231ac10a845b088a6ef47d184bd07aa38ee41294011e726b54b0e9d71052215a4a808c8d2ada2ef40cd8e3a9f4770f42d59d8d2ef216acec68f5508b62c5423c9c3d3e1231acc3e8a05173a14f4d869d391d1a39a48be89f93d5a78d4960822d2425116e2d59d8d24760dd239dc5ab33710fae0d9857d07d5444e2d4911298d716ac9399d8c8b5716ac8058c6a81f703ec960842d1e1531ae2d59b21164631aca2645ab8b5611e439d845b387a11e439d983d1f46370c69a473b820a1cec49584bd1f1634d42d588f331ba60f4dde989d18760dd44ed9c4501d24684c3895691a423d34f5e8af508362fcc746853d04a64bcc90e8c5b01a237acd728f05067a022a61ddf5d28b2480471a998534f2450476a825317b93e2e2d589a511e66374c1e9bbd313a22540ad8f8b06ea7d7451e93f5388a03a48d0841b024a7af4cc282e514962fcc61d98ed243a26346299ccd1aea226ce249e75073a052c4554c539eda37ac8148d8d18a63552495c4790e7623cc2d5892b10d61d2c746486b835a21ac94690e1000624ec4519245319a18b4730948521323aec16d492b8e7616ac08288f308f21b640d6886b251a000c4519245319a583446a8e6112563aec5214003b6727124001891512663a8c58d9ae52132244a3a5d8710209000e0d680028e7770f439d874b097a452c69a810536fa60f4dde902302aa20f42f18af51e721294c2e45e3beba1e04d3c91410bc6372c6a189cb33ba292c8a18fca9397350cfae93e5283a1494d2a8d631436272c0f592f2a04734d4fae81050b5611e4c1e9bbd20461e04d3c91410bc6166c47586e31b962634c649c7d1fb66774109914321893f6ee3e9f5d307a6ef49f2941d38ba4ef41098fdb0a163a32811df5d36fa049457a8f3930ba3314c7648ebbeba69e48a085e30dc6372c4759d3d33ba084cda89143b6fa75d4df6889126423ce497996bd1a360122475d1410dc67d742f19a790f026df4a0e93e534aa3654e2e82131b5a75d4df6889126423ce47aa88eb3ce9452e2d588f32296450c811865b23411d2e39d9c3d0e9618a239ddc3d020a16ac8c283750e762ecc25e473bb6fa60f4dde8a3d0e764fd4218825d2b9a1c2c8799ad52c3a0eb41cc856914961f2c90881ca976704141ba9c3d1766022469a4bb3b5ea11e42d58bb33e7a61c48d08e8d05ca400a5d9d89d01d246840928bb294370eb45668d22925724ac50d8a389f173e2c44d920a80076ce4889450b86da3b74001850a8e774fd439d48f398d66c922d5c5ab14092dce5b988f29dc72dcc7714c5b96e6316a815cb7320553b6e5b98eda9f772dcc7dd4f2b96e63caa499cb731265064e5b98192a4272dcc9094e6b96e639aa7a9cb731ea5496e5b9925aa2e72dcc8b9503b96e640ea8a5cb73229521ce5b988729eb72dcc7ad493b96e624ea7a1cb731e85276e5b989da9e772dcc79d4f3396e63cca3c5cb730f153c2e5b98f0a9d772dcc75d42ab96e60aaa751cb731d4506ce5b981b2a1e77d7487995cd014a5ab4d6a909b23220e6437d878888b7693422d48ab8efa23aa539c915189a66745398d0ca4172dcc905815b0d7622aa31dd6cd3289124e5b9920b1d46124a37dd59d0df65072801c895035a400c31d9022a0072dcc0fd900319ba06b44a991bb1e1a11f20ddca2d0ad259941cc852b03750bce07682f2893762f424d85a90a663c6a16dcb753c694b4e96982db0532250c4d28c3304362074339cb73136a19cc45552d385b640d4d12919102c20a644a189a518664b4c0b68a6b349a046c1a985150e5610649319c1d1f56158a1a9c2db0532250c4d28c33206a29acd26966527627134d3c9a25316226d4a26951511c7238c812411b85b60a644a189a5186640d45359a4d389a4504d128161136a4b4c10d881d16e6046c1a98beb056a0a6c2659bad0695132e5b989430436)) (q (ReplayFast.packedGroup 6 0x34ea36dce8b0c267772745c2991a75024e8159f3d01263a8a69dcd3b373a380c74583fb387934ee69d86db1c060fec4dd816d1d1634ec2ca8e03173a1454155927523363c6c50283a90caa2fa4a508e8d19ca06348158e89316205844489f3d17c67074ed09735131a4234eb282291a1a5d8448a88e508ba60d411e4f1ba4ea466c76d8515307a10cc5ce8f1b06f273349c28bbb05ca4b3436a82733e7a3a8c80e8af3024a75d4d3c88b913267b42139d1fb328a064c7998d43202a09cc0c44bbbb99a47ec28a8ed5294233940c6816112622244e0e98493b425cd44c68d43328a3a8c5548d0b88664b4468a8d0b13a13c6e93a85a923f65a6478d8915189a2eec5d5826b3a522c6c539519b8a2a1654b90983d0546466c66442a38a2a5d94a709aad312a69e444897353aca40943308992a3370b942d491fb1db61454c1e816d131a11346a199451d4615041bc9ccd270a264cf5e8a1d2e6a466cc6e91b1152a0a8a4c9da791172264a155ce8b1a7626ec28a816d0b2a12f41558b551d1a37c417283a9251a380cdd6844523f631242d08d1123f64a42155c2b50a2a6204bb2935929c24a94d568ee5312a69e4d0c889124c25cd415e9d65055526ee7018b9d1d16256c4dd4e8b9a760d54e269a7917d23a2c1aa9c4d1a7660e495084331c062e746b14e8b86aa53b4af09c4d34f210cc2388d3b9c0634ec74586130b153a2e3098e031d1638d45828433173a0d54e26966534f245041cc888119e63644d448b3104d2362a679c6131c063a2c44083552cca0e64d128931316238d45828433147a122474c8cbd153a33cc51e8a0124720cb4ab69a290c3216aa679c35529da5784b32839927627134c1c9a25316228f49848a9d197a3a6445e90c91f3233cc91c98551b5a63b42868a1b1571380e701923b313a186c16686b3020a2c8ce1846b38532380a91dd23b1c07380c35989a524b72c8c2a682428d67380c3598ecb24b6184c3e09c6d0b4a145430985a537c276a44f686551e5630b292dc6b31c061bd476586130b4a1454591933523f6496c48d89ed185a2d549ac46b38f06380c35986131d964e742d6890b22e638aa485c6131c6a242c5209ebd231a7c447959f2c8d671e0c8fd86131d964e7448d9f2d3e221accf5e4e038c26380ceee87830209380e7018d3b0f065bf2701ce031dda7134d3c8613056660447769c4d34f2689449881610c2616943f2904d230a0e8c0ad8bd122021f6cd4482d28fb73bb4a7695e10c2641e2169c04924724744169925d0e6a6ee4c2487da82b73bb4e269839344a0584c5882b5147a0a042808af339810e8e1d18eed344a62c430985a5209a1bd40ad8c831e3636cc4f68713097640ecb668ea30f16193424182f325c536ce51e9c591b650ace7018eed389a69e430998111c0641343f286130b4a1c148c28d639dda713445c8d631c6a59941cc914134f2004413482b30ce1380e3c18eed29da4c84b328399389a6894c588613160a10cc70185ad1566464c8809a79204a75040528e2d18d6494a8c9ceed29da4c847019193074605b4e269a7908661dec1e48bb9203220823bdc77b306a5ae46ed4e03a3260e8c3bd87831dda53b4af0966527627134c1c9a790c262c142198e03231a7c44d449f2d1e164e74eb09b7d03f6174ce66856504ba374c0dd41fbb2324092785c4bb1e1607ec38983a30ef6056c249903b0c761e2c42d8ea309064b8a701ceed2cca0e64e26983934f26894c5893f5147a41049ca83ad1a3a6fe470151938f063bb4a769321389a4504d3c8613160a38ac71a88b904d2464c8124d63b92a6894c588791147a59941cc82b5008236f45708a9d197a0a04c2a9a3d389a22e47cc8d6284d709ac89942aba33676d20d9c1b30dba439436282aa9a47777496998848317062cec64b33966604122c5c3fb3bb9366e6cd81a30a2a0d545168569344a24c4e26858b2a125204aec92a52ada34ccf2c8bf5286a348c68998c08b1731943368d328347574492e90b100d2068a4ddc9bb1a69366e31e8a2d0ad259941cc9a2502c262c415a8a3d0f222b8414083d1153a1404cb492a5393a61546cd4e03a30a0294efc8e0327c92f8ea8a8515307a36b415e98551c523394f6a816112624ec463099011a2a19549388be2a0576eb4624902b1d1136cee4a9665073268940b098b1056a28f43c88ae10a020104cb492a52ada32f46d95133a2664b8a2d5ca1b15e5148e2918378890716ac2414b138b562c4a309c5ab0c2509ce2d58272a05716ac8154edb8b563b6a899c5ab226547ee2d591fa9e5716ac795490b8b56242a135c5ab04d545ce2d591729c5716ac71543fb8b560fea159c5ab0565380e2d58e02848716ac1214c838b56320a5ddc5ab17750e4e2d583929e7716ac79d47838b561e0a3c5c5ab0f151ace2d586b28e2716ac38943a38b560e8a321c5ab0c851dee2d5877a80f716ac03d4ecb8b563b2a25dc5ab097534ee2d5861315893eee2d58fba9c6710cc0248f191c66055441e8d3a9c674314c76956d1c651d4e3a987e483174b4c58e4b33a5a66792525dded24b645d268dd4ed2bc27134d3c9d213512648480694351a366a92745c95b07b91d4e4ad87c485e73c3417945abbc5216aa635c25d0aca57722d5c5ab18d61d4c7459183bc12460a635c0010b561b6a3a9c7531589402e805939c88b7) (ReplayFast.packedGroup 4 0x294e69d8b0b33ca294c3c18b2317812c2e69d86131616348c79dc24316463b2e7658f3b0a990fee69d8b0b163a1e0c1fd99e48a4734ec1ba8523316942ce9698da321652cce69d87831665294e69d99e514a60152585cd3b0c266212529ca810f0500cec4e8fc13e9212f4d92851d07aa00cca469765211a3b945298b0b12aa7cf427950e39a7600d47a892293af268f48714e03aac26ab269dcd3b011249cc70180891a75380e7018d3b134a460c92d845aa307460c7018b9d1a760d54b3283990ea653b4af09c4d307269e4d12816108662694715895b3d6a056c28a8701219649a477c9849286a53c40d189c11a3636c20d1ce03173a34ec0ad81a306aa68940b08515309259941cc8d9b1a660b02715ce0312b638aa8c1d2f91a7734ec8c186db16463014540900a8db7460ca7c8d3aa307460c69d86db0b2a2c8c540824115763b2c1728419149647ec53c8d850725460e36d91831a751b6e36d85951d1660f469d8e03059a476c76d8a050752744467288e91c8262c40b08e8d1eaa14040494edb8db634ec74596dd1c06476c4ad8d35059a60f476d9f3d1d4640741208515259a42845798bbd3b8a264c0924edba3f63b6cc4e819318926514b388f3308aa1cd4321901500f60b9413581e11eaa350c22c407badb201ea8edce8b23b6))) (q (q (ReplayFast.packedGroup 3 0x4ec4e3c88e29477294c4ad92d308b670f401a8a3516163b74dc28a3b261a7af4af0893130724dd4aec90f937ba19944aa910b36493b8e529895b136a4b4cc1e845b16163b8c3f984bd08aa0ad433982a3093643ea4adcd3b1616294c4ad8b9d08667a1461e83750a2a0d54d129c4d29da62c40b09a793072450445c95e135121c0477c804925d6342c41c91a50dc2558471986d521c538ce58582b51c65342e69d8375161614541aa94ed2bc23be4d128161309224c414c8771043267446854a5394a63cec59942439d96090a599ca5325a62c2c0828b330a2a1a8c93996dd1e062814b189c3d23f6095401990051d19) (ReplayFast.packedGroup 2 0x3a3425e8ce5162a05848158b13383a26347f951fb8c26294c4ad89b525a62c2c8fd8ee3387a28ec7468fbb01f612f415a8a2b364a06cc5898f9d35ca116c1f5916b06f262b41e68a450d35116e585895b25a61454529845b05ca380c1b14a2b92b64b4c7719c3d14a626d422d951514565034e5e9a9d3162)) (q (ReplayFast.packedGroup 1 0x184c5858a5312b64b4c28a91fb0316533412083a93b020cf429190b3147659c28fdc61312b64b4c585851514a626d48fd8a0507521d0c32a81951daa) (ReplayFast.packedGroup 0 0x184e3098b23048634ec3098b2316166a841fd46139a76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem okNeg : (runProg 6 (evenMask 217) (sNeg,get4 sNeg 0) pNeg).2 = 0 := by rfl
set_option maxRecDepth 524288 in
private def sPos : Store4 := (n4 (n4 (n4 (n4 (n4 (n4 (l 5838905369) (l 0xff070827c12c08e) (l 0xbe01fc0fa071) (l 1105927)) (n4 (l 66524010438675) (l 0x3801bc0cc05a027013008402e) (l 0x17e03f81f40c201f) (l 1105927)) (n4 (l 0x30803d01d00d005801c) (l 0x6a02d013809804201d00b8058022) (l 56631157776406) (l 1105927)) (n4 (l 0x7f027012007e03e81c40c203c) (l 47834259144711) (l 1105927) (l 1105927))) (n4 (n4 (l 0x2f20f106882d00c0034) (l 0x7f03e81e40ae01f) (l 0xd60480158032009) (l 1105927)) (n4 (l 69827377963085) (l 0x1de0de05f02bc13e096) (l 0xfe026010007c032008) (l 1105927)) (n4 (l 0x13601f00c803e019) (l 6912925721) (l 0x2900da0670330120050) (l 1105927)) (n4 (l 0xab01780ae016) (l 0x1ac0bb05c027412006702b00d4060026) (l 1105927) (l 1105927))) (n4 (n4 (l 0x9400c0048019) (l 0x31807f03e815c07803b01a80c8038017) (l 0x4d822c05602980f803c018) (l 1105927)) (n4 (l 2433145) (l 0xe60490218108066) (l 27985322061) (l 1105927)) (n4 (l 0x94019c048019) (l 0x26c0eb04f019c07c019) (l 0x1ae09904b82100fe03f) (l 1105927)) (n4 (l 0x8c006402c005) (l 0xfd07083601a00cd) (l 1105927) (l 1105927))) (n4 (n4 (l 0x156030816c0ae016) (l 0xae05202300c804c016) (l 22012362777) (l 1105927)) (n4 (l 0x2bc15403f01bc0be0560108078032009) (l 0x1fa0ea05e82d415c0a2) (l 80273342496835) (l 1105927)) (n4 (l 0xfc06882400f8057) (l 0x8e01a809c04c02100f005c02200f8074028011) (l 0xab01780ae01f) (l 1105927)) (l 0x55027803d01d00cc058005))) (n4 (n4 (n4 (l 0x30a06a01d00b8058022) (l 0x1f809003e01e40c201d) (l 0x2fc07f03d018409e03e) (l 1105927)) (n4 (l 5839126536) (l 0x7f03580fc079) (l 0x26a0e606b0158048019) (l 1105927)) (n4 (l 0x3c41c20d105a01e4068019) (l 0x3c41c20df06b02f017209f04e8268132056) (l 0x5801fa0f105a01fc0da06102d013006802c) (l 1105927)) (n4 (l 23891599413) (l 0x16003f81840b6020) (l 1105927) (l 1105927))) (n4 (n4 (l 0x60026010006402c008) (l 0x1ac09804801e40ac01d) (l 0x3f41f00b804c81840ae035) (l 1105927)) (n4 (l 0x332042011004800c004) (l 0x7302d00ae034) (l 0x570290118032008) (l 1105927)) (n4 (l 0x3f81ac09e03e81840ac011) (l 0x3f01d60da067033016209803f819c0ae030) (l 2916459) (l 1105927)) (n4 (l 0xfe07301f80ae019) (l 0x1a103d01880a4032) (l 1105927) (l 1105927))) (n4 (n4 (l 5368872968) (l 0x19d0310148076026) (l 0xbf055819a07f03e81e40e006a02f015c084016) (l 1105927)) (n4 (l 0x7f03e81e409a046) (l 0xda0670330120010) (l 0x7c03ac130050) (l 1105927)) (n4 (l 0x9b019c07c035) (l 0x6a030017c0b4056027013008401e) (l 0x1ac0b403f81f40e2034) (l 1105927)) (n4 (l 0xa4014008c019) (l 3514721) (l 1105927) (l 1105927))) (n4 (n4 (l 434201) (l 0x980490218108018) (l 0x9a00f006a024) (l 1105927)) (n4 (l 22012485711) (l 0x36819c0cc04c02400f201d) (l 0x3e013809803c0080032008) (l 1105927)) (n4 (l 56630687809574) (l 0x15407e03641780b004e8244118088) (l 434196) (l 1105927)) (l 0xfd07c83841b60d7))) (n4 (n4 (n4 (l 0xf907083781b8099) (l 10201726985) (l 0x7f02fc15a09e) (l 1105927)) (n4 (l 0xfc05181c40c205e) (l 22818234450) (l 0x8c0064028007) (l 1105927)) (n4 (l 66522534092825) (l 0x1cc0a303c80f803e019) (l 0x2fc07f03c81b807c016) (l 1105927)) (n4 (l 6912647188) (l 0xff07502fc1580a2) (l 1105927) (l 1105927))) (n4 (n4 (l 5838675988) (l 0x2fc14803f81e80c204f) (l 0x7802ec162090) (l 1105927)) (n4 (l 0x1fc0fc06b02780fe07c) (l 3350833) (l 51682885156884) (l 1105927)) (n4 (l 0x1f80b504c825410c07c) (l 0xaa02d0138098) (l 0x1fa0eb070837406a024) (l 1105927)) (n4 (l 0xe00490218108060) (l 0x1a10c601fc0f206a03101800a404e026010804e01e00e0064020008) (l 1105927) (l 1105927))) (n4 (n4 (l 0x17e03f81c40c602f) (l 0x5f02c007d03d01840bc04d) (l 0x7f82f016009f) (l 1105927)) (n4 (l 0xf006f036817c0b1056027c138090) (l 0xea06d0338198093) (l 0x17e09b03f01ae09904b81fc0f805e) (l 1105927)) (n4 (l 0x1fc0f807803981b00b805a0270132016) (l 23891173421) (l 3416445) (l 1105927)) (n4 (l 0x1d40b805802b014409f) (l 0xbf81780ae016) (l 1105927) (l 1105927))) (n4 (n4 (l 83572548378704) (l 0x17e03f81f40bc03e) (l 0x1f00f107083701780ad04f8274128078) (l 1105927)) (n4 (l 3318039) (l 3547409) (l 3416172) (l 1105927)) (n4 (l 0x7f033815c0a4035) (l 0x1a107e03ac0fe071) (l 14362632313) (l 1105927)) (l 0xbf01fc0bc03b))) (n4 (n4 (n4 (l 0x1b00d705c02d4132093) (l 0x7f03e00fc057) (l 0x7d03d01b00a4014) (l 1105927)) (n4 (l 0x1b80bc05d827c13a094) (l 0x7f03e815c07801f) (l 0xf107083601ae0cf) (l 1105927)) (n4 (l 0x7583981b00bf05c02c4132035) (l 0x6b0278032017) (l 0xf906b02e40ac018) (l 1105927)) (n4 (l 0x1fa0f807883841ae0ce0660274122078) (l 0xd085f02a813608801f40da05f02680f803e011) (l 1105927) (l 1105927))) (n4 (n4 (l 0x8c0080032005) (l 0xed07083701b00cd) (l 0x13603f80c803e019) (l 1105927)) (n4 (l 0x8c0080032014) (l 8389599345) (l 45631880241159) (l 1105927)) (n4 (l 0x1e20d0057827c12208c) (l 0x78836819c0cc058818406a030) (l 0x1fc0e005c027813809103e81c00ae03c) (l 1105927)) (n4 (l 0xb3019c0ae023) (l 0x52028c07103301840ac04e) (l 1105927) (l 1105927))) (n4 (n4 (l 0x2fc13603f817803e019) (l 11544076420) (l 0xfe07582c40f2067) (l 1105927)) (n4 (l 0x73034418e086) (l 0x312042011004800c004) (l 0x50010006402c008) (l 1105927)) (n4 (l 0x9b015c04c013) (l 0x7003501800b40510270130084010) (l 90719374090374) (l 1105927)) (n4 (l 0x164073026006a018) (l 0xf805f02f0130035) (l 1105927) (l 1105927))) (n4 (n4 (l 3547417) (l 69826572460119) (l 6912647176) (l 1105927)) (n4 (l 0x6c42cc06a03381880840350160090044004) (l 19864616995) (l 0xfe07d030809803e019) (l 1105927)) (n4 (l 0xd404e026010805c02c011007c03a01b) (l 0x2680fd07582f406a019) (l 27985420348) (l 1105927)) (l 1105927)))) (n4 (n4 (n4 (n4 (l 0xd081f40e2014) (l 0xb301fc0e2067) (l 0x2a813601f0084032009) (l 1105927)) (n4 (l 3252551) (l 3137917) (l 0xbc05700c8058028008) (l 1105927)) (n4 (l 0x1e00e605a01fc0de034) (l 0xd704c825c10807f03c819c06a016) (l 0x32803d01d00d005801c) (l 1105927)) (n4 (l 0x32a042011004800c004) (l 0x7903881b0060011) (l 1105927) (l 1105927))) (n4 (n4 (l 0x17003881b80c2030) (l 3514697) (l 0x17e03f817807a03b) (l 1105927)) (n4 (l 3407993) (l 0xfe07d038817807c03c) (l 0x1f00e006b02e013e09d04c8254122078) (l 1105927)) (n4 (l 25569362023) (l 0x19909b04a00d404201f00c0044019) (l 0x9a01f406a02d) (l 1105927)) (n4 (l 22817726484) (l 5838905364) (l 1105927) (l 1105927))) (n4 (n4 (l 0x5e82d40f801c) (l 843863) (l 8523849841) (l 1105927)) (n4 (l 0xb40490218108019) (l 0x17c03e81c405a01d) (l 0x1fe0de05d827c13a096) (l 1105927)) (n4 (l 0x3c41c20d806803341700af) (l 0x17807c024810c084) (l 0xcf051024810c084) (l 1105927)) (n4 (l 2785371) (l 0x7f03e81e40bc01f) (l 1105927) (l 1105927))) (n4 (n4 (l 0xf107083701b00cd) (l 0x5a027013009704801e406801f) (l 0xf107083781b8091) (l 1105927)) (n4 (l 0x1f80d604e015806a032) (l 0xe106c035c1a009f) (l 0xc2055c0fe07c01f80d404801c) (l 1105927)) (n4 (l 0x6840fa05e02d80fc04201f) (l 0xc7051024810c084) (l 0x7f03e8184078011) (l 1105927)) (l 0x7f03e81e40bc03e))) (n4 (n4 (n4 (l 0x9a00f006a019) (l 0x1f007f03e81e00e006102f8158040019) (l 0xea05e82d415c0a2) (l 1105927)) (n4 (l 0x17003f81c409e030) (l 1884227) (l 0x7e03e016a07103080c4042019) (l 1105927)) (n4 (l 0x17e09b04a00fe07103501840a204201f00c0044019) (l 491573) (l 0x1f00d705e029413e09d04d025c128078) (l 1105927)) (n4 (l 0x2a81180350138098042011008003a019) (l 0xe206c0308140060020) (l 1105927) (l 1105927))) (n4 (n4 (l 0xd805c0264128087) (l 0x7f03f01ac06102b00d404c01f) (l 0x7f035016809c04c02100fc058022) (l 1105927)) (n4 (l 0xe106e035c1a0099) (l 0xda0670330130018) (l 2785379) (l 1105927)) (n4 (l 0x7e82f81700b5) (l 69827109306430) (l 0xb3019c0ae026) (l 1105927)) (n4 (l 0x1c20cf05f02bc13e096) (l 3375225) (l 1105927) (l 1105927))) (n4 (n4 (l 0x6b02700f201c) (l 0x2dc070037819809c02e) (l 0xbe01f40d8033) (l 1105927)) (n4 (l 0x28c06602b013808e006) (l 68727664689212) (l 68727597834338) (l 1105927)) (n4 (l 0x17e03f81e806202f) (l 0x9b00f806a016) (l 2941285) (l 1105927)) (n4 (l 0x1a90ce84600fe07103501840a004201f00c004a02200c8050010006) (l 0xfc07c01e00e2035) (l 1105927) (l 1105927))) (n4 (n4 (l 0xaa014803a019) (l 0x3c41c20da0688338130035) (l 991285) (l 1105927)) (n4 (l 0x3ac1b40ce06602fc16209f04c01f40f2067) (l 8389533793) (l 0x9c049021810801c) (l 1105927)) (n4 (l 0xfe06d033819807e) (l 0x3e01e20d006782b413e09d03c0144062021) (l 0xbe01fc0fa06c) (l 1105927)) (l 0x2c015408c01c40d40610210088040019))) (n4 (n4 (n4 (l 66524480446489) (l 0x3f012408604201e80e2057) (l 2916387) (l 1105927)) (n4 (l 0x9400c004c007) (l 0x1d40b805a828813e091) (l 0x1f00e106c82d0132034) (l 1105927)) (n4 (l 0x31a042011006402e004) (l 0x2d40fa07903080c4042019) (l 12752126013) (l 1105927)) (n4 (l 0x1be0b1052815c02c008) (l 0x1f00d704f825c108078) (l 1105927) (l 1105927))) (n4 (n4 (l 0x3801a20b403f81e406801f) (l 0x9a00d4048019) (l 0xd60490218108056) (l 1105927)) (n4 (l 0xfd070836c1b00d7) (l 0x5f82c015e0ac04e0244110084) (l 0x7583981b20bf05882640e0035) (l 1105927)) (n4 (l 0x7083701b00cf) (l 0xf804e02600f0015) (l 8120606740) (l 1105927)) (n4 (l 0x1e20ea07083681a2089) (l 0x7582d00f203c) (l 1105927) (l 1105927))) (n4 (n4 (l 0xf1070837819a09d) (l 0xea05d02c4144091) (l 0xfe06702b80c0032011) (l 1105927)) (n4 (l 0x1ae0b804f8264128088) (l 0x33006a02d0138098042) (l 3416146) (l 1105927)) (n4 (l 0x8c0064026008) (l 0x7d03c80f003a019) (l 0x7f038017e09e04e01f40ae03c) (l 1105927)) (n4 (l 0x7582d00ce030) (l 0x15409b0360138099049022010803e) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7882f8178091) (l 0x1540a401a80c204602100d4044015) (l 0xf806d0338198078) (l 1105927)) (n4 (l 0xdb051024810c084) (l 0x2680350190090012005) (l 3449191) (l 1105927)) (n4 (l 0xb201f40ce04d) (l 0x1f00d704c825c108078) (l 0xcc84d80ac03e0190078030012) (l 1105927)) (l 0x1ba0d006682bc13e091))) (n4 (n4 (n4 (l 0x13403e80ec06a024) (l 2147688468) (l 89620667891733) (l 1105927)) (n4 (l 27649523732) (l 0x55026c0fc06b82e013209403f81f00f2060) (l 0x7c83981c20d7067826006a018) (l 1105927)) (n4 (l 0x7e82d4160099) (l 0xce81ac0a4032) (l 0x1e00b403f81f40a4034) (l 1105927)) (n4 (l 0xbe01f407601d) (l 0x35a15409404600e206a030814408403f0180088042019) (l 1105927) (l 1105927))) (n4 (n4 (l 0x17d03881b00c2030) (l 0x166033818807e02f) (l 0xd605a0140068008) (l 1105927)) (n4 (l 0x1fc0e2067030815c0a403e) (l 0x5e02b80f8064016) (l 0x17009902b80d402e015) (l 1105927)) (n4 (l 0xfc05c029413209604a024810c07c) (l 0x9b00f4076026) (l 0xf806b01e00ce019) (l 1105927)) (n4 (l 23958536212) (l 0x1bc0be05d827c13a08e) (l 1105927) (l 1105927))) (n4 (n4 (l 0x17003e81c40a002d) (l 8120606749) (l 0xe004f0270120021) (l 1105927)) (n4 (l 0x11803881b40d405a027010804a02200c8050010006) (l 0x6f036817e09f04e025812a08e) (l 0xea06d0338198087) (l 1105927)) (n4 (l 0xd805c02d0138099049024010c084) (l 0x1cc0b402b8148068019) (l 66522601168903) (l 1105927)) (n4 (l 0x26c0d60190098046019) (l 0x17c03e81e80f202d) (l 1105927) (l 1105927))) (n4 (n4 (l 0xe106f82d00fc034) (l 23891681325) (l 0x1a404d81fc0bc05b) (l 1105927)) (n4 (l 0xf80490218108035) (l 0x5f82ac07f03e815c0a404f) (l 0xaa0270130035) (l 1105927)) (n4 (l 0x1f00de06c02f813e09d04c8258122078) (l 0x5700e806402c011) (l 0x2fc07f03d01c40ce05e) (l 1105927)) (l 1105927)))) (n4 (n4 (n4 (n4 (l 0x1e20bc05c028813e010) (l 0x1a10b005500f80790380184062019) (l 0x330070037819809c02e) (l 1105927)) (n4 (l 0x5840fe071035018408403101700b0044019) (l 0x35014c09c04c021008800c004) (l 0x7c03ac078035) (l 1105927)) (n4 (l 0x13403e80d406402d) (l 0xf107502e81620a2) (l 0x79030815c0a001f) (l 1105927)) (n4 (l 0xf807801e00ae011) (l 0x9b00f8032013) (l 1105927) (l 1105927))) (n4 (n4 (l 0x1fe0ea05e02e0144091) (l 0x7e03e00f8057) (l 3481969) (l 1105927)) (n4 (l 0x1fe0f107502e016a0a2) (l 2531364) (l 0xf80490218108057) (l 1105927)) (n4 (l 2810153) (l 29059645475) (l 0x7e038417009904b02500f8079) (l 1105927)) (n4 (l 0xb404c019c0ae034) (l 0x7c03841a20cd05e81e006a011) (l 1105927) (l 1105927))) (n4 (n4 (l 0x1fa0e005c02640c005201a80c8038015) (l 8120680486) (l 22817251353) (l 1105927)) (n4 (l 0x2c011803881a80c205a0210088040019) (l 0x7c03580ac014) (l 0x32206a02d0138098042) (l 1105927)) (n4 (l 69827377963068) (l 0x1540700270130060) (l 0x5f02d415a091) (l 1105927)) (n4 (l 0x17e03f81840b603e) (l 0x1fc0e004f01f40c0057) (l 1105927) (l 1105927))) (n4 (n4 (l 2031683) (l 0x4d025003501900b404c024) (l 0x3581780b804801e40ac035) (l 1105927)) (n4 (l 0x2ac07f030815c0a4046) (l 0x1e20ea05e02e014409f) (l 0x1d60b805801fc0fa07003381780ae019) (l 1105927)) (n4 (l 10000212021) (l 0xe106f82d00fe07d03c81780ac034) (l 3481929) (l 1105927)) (l 0x790100064028008))) (n4 (n4 (n4 (l 0xfe07d03d01780ae022) (l 0x19d02f015c04c01f) (l 0x7e03801ba09c) (l 1105927)) (n4 (l 0x1f00f107083701ae0bc04e8250122078) (l 0x1ac0990490244112056) (l 0x1f009c04a81e00c2011) (l 1105927)) (n4 (l 0x3321180210088040019) (l 0xd805a8274132088) (l 0xa401c40c2008) (l 1105927)) (n4 (l 0x3f01f00f107083741a00b00560274122078) (l 0x1d40e106d0344122085) (l 1105927) (l 1105927))) (n4 (n4 (l 0xaa015c03a019) (l 0x1fc0e003e81e40c003c) (l 0xfe07d03881a80ce0570230108060022) (l 1105927)) (n4 (l 8120606725) (l 80273342496875) (l 3547445) (l 1105927)) (n4 (l 0x66031013602b013808e03200f0060024006) (l 0x7f01a808003e019) (l 0x3981bc0d1063827c134091) (l 1105927)) (n4 (l 0x34217e03f81f40d406002b010807c01e) (l 0xe60490218108027) (l 1105927) (l 1105927))) (n4 (n4 (l 0xe006d0338198060) (l 0x13603f809803e019) (l 0xf907083781a0099) (l 1105927)) (n4 (l 0x7e82f406801c) (l 3547421) (l 0x2680fd06b02f40f2035) (l 1105927)) (n4 (l 0x1d40b8058028813e09d) (l 0xf107703a01a00ad) (l 0x1f00e106f833013e078) (l 1105927)) (n4 (l 0xfc04801f00c2051) (l 0xe607001800ae016) (l 1105927) (l 1105927))) (n4 (n4 (l 0x77824011e086) (l 0x3e01e20cd04e82200f0010) (l 0x13603f81a808403a01a8094024006) (l 1105927)) (n4 (l 0xb801c40d6030) (l 66522601168916) (l 0xaa017c0b6014) (l 1105927)) (n4 (l 3547447) (l 991252) (l 0xfe07d038819c060026) (l 1105927)) (l 0x1fa0e106e82d00f2019))) (n4 (n4 (n4 (l 0xb40490218108034) (l 0x1fa0f8070837419c078) (l 0x2ac13602f015c04c016) (l 1105927)) (n4 (l 0xdc05e029413a094) (l 0x1fe0f806f833013e078) (l 0x7e83e017a0b404c0184068008) (l 1105927)) (n4 (l 0x7803bc1cc08f) (l 3416109) (l 0xd085b82a807e03e01bc0d406602100f806802e016008803c01c00a004800c004) (l 1105927)) (n4 (l 0x3f01f20e905a01fc0ae034) (l 3547433) (l 1105927) (l 1105927))) (n4 (n4 (l 5503361044) (l 0xb201b00ce024) (l 0x7c01c40d6030) (l 1105927)) (n4 (l 0x17e03f81f40f204f) (l 2941239) (l 66526963810336) (l 1105927)) (n4 (l 0x32806a01d00b8058022) (l 1007724) (l 2785367) (l 1105927)) (n4 (l 0x7c03c41be0d705e02d416009f04e8260122078) (l 20671078453) (l 1105927) (l 1105927))) (n4 (n4 (l 0x3781760b9058827c13a096) (l 0x1fc0e206e02f014007c030) (l 0xe106f036c1b009d) (l 1105927)) (n4 (l 24025874535) (l 0x30a042011004800c004) (l 0x94019c060008) (l 1105927)) (n4 (l 3383655) (l 0xe005a02600c0015) (l 0x2a806a030017c0ac04e026010803c014) (l 1105927)) (n4 (l 3481897) (l 3121509) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7c02d00d8034) (l 0xf8075839817e035) (l 0x7c82e4168023) (l 1105927)) (n4 (l 0xcd051024810c084) (l 0x19804481f00e006102b814806a024) (l 0xfe07c03c00fa057) (l 1105927)) (n4 (l 0x33006602b013808e006) (l 66526963695648) (l 0xd880c805e024) (l 1105927)) (l 0x33206a01d00b8058022))) (n4 (n4 (n4 (l 0x5c02c015409404600fe071035018408403f0180088032014) (l 0x1f80e006e8344198090) (l 45083533918213) (l 1105927)) (n4 (l 0xea05e02e014a09b) (l 8120606745) (l 0xd081f407a02d) (l 1105927)) (n4 (l 0xf9070826412c094) (l 0x9400c0032005) (l 0x9e049021810801e) (l 1105927)) (n4 (l 0x13608e0340160091044017c0a603e010007c03a014) (l 0xb380c004c008) (l 1105927) (l 1105927))) (n4 (n4 (l 0x3e012408604201f40e2014) (l 10201538595) (l 23892107362) (l 1105927)) (n4 (l 0x1e00ed06e02f013a094) (l 0xd485500e006a03001380980420108064010007) (l 69827108790297) (l 1105927)) (n4 (l 0x15409b025407c016) (l 0xb002d40fa0790308178062019) (l 0x6840fa079030813407a01d) (l 1105927)) (n4 (l 0x2300f1076038416809c03780d0032016) (l 0x9b00f806a026) (l 1105927) (l 1105927))) (n4 (n4 (l 0x6102f0140040019) (l 0x2500fd07c82e013209603000d404c015) (l 0x1f80fa07903801840be05601a00c4040019) (l 1105927)) (n4 (l 0x1fc0e206101f80c0040019) (l 68727597793340) (l 0x7c01e00ae019) (l 1105927)) (n4 (l 0x310056027011c04e006) (l 3350817) (l 22012026887) (l 1105927)) (n4 (l 0x7f03c81b803e019) (l 22817218565) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7803b41ba0a5) (l 0xe60490218108057) (l 0x2680fd05e826006a018) (l 1105927)) (n4 (l 3318049) (l 0x5f02a807d03c818409a020) (l 0x2f80fc06b01c40ac03c) (l 1105927)) (n4 (l 0x8c0080032007) (l 6912647216) (l 0x31806a01d00b8058022) (l 1105927)) (l 1105927)))) (n4 (n4 (n4 (n4 (l 0x15603381780ae052) (l 0xea05f82e81620a5) (l 0x16609b019c06202f) (l 1105927)) (n4 (l 0xbf037c0fe03b) (l 0xd0855029007c03c81c0084019) (l 0x2f00f207103080c4042019) (l 1105927)) (n4 (l 0x5f82a807f03e81a80c0056026010807c01e) (l 0x7c0358120010) (l 0x2f813609804a00fa0510108058010007) (l 1105927)) (n4 (l 0x3f81f009e04e02600a0008) (l 0x7c02e4130035) (l 1105927) (l 1105927))) (n4 (n4 (l 0x1ae0b404c825c108034) (l 0xb201f40c404d) (l 0x6c0270132096049024010c084) (l 1105927)) (n4 (l 66526963433497) (l 0xea05e82b814409d) (l 0xea05f82b014409f) (l 1105927)) (n4 (l 8120410137) (l 0xf006d0338198070) (l 0x32206a01d00b8058022) (l 1105927)) (n4 (l 0x2dc07e037819809c02e) (l 0x7e035c17009904b01f00f2060) (l 1105927) (l 1105927))) (n4 (n4 (l 12349472829) (l 68727665008700) (l 0xa401c40c2005) (l 1105927)) (n4 (l 0x37c1b80b004f827412803d) (l 0x7f037819c0b404c02100e8058022) (l 0x5f82cc07f038819c0bc026) (l 1105927)) (n4 (l 0x1d40be05c02d4144091) (l 3383639) (l 8120746009) (l 1105927)) (n4 (l 0x7f03e81e40e006102f80c4040019) (l 66528037576729) (l 1105927) (l 1105927))) (n4 (n4 (l 0x5e81fc0fa079) (l 0x5e82d415c07c) (l 0x2e00fe06a02f015c0a404201a80c802c012) (l 1105927)) (n4 (l 0x6600e206a03081680a2042) (l 3449189) (l 0x7e82e016009d) (l 1105927)) (n4 (l 0x7c82f816a09d) (l 0x7f00f8064028008) (l 0x980490218108035) (l 1105927)) (l 98966986235929))) (n4 (n4 (n4 (l 0x17c03e81e80e203c) (l 0x4a01e20e606b02c40ac019) (l 0x19d02f015c04c016) (l 1105927)) (n4 (l 0x17e0aa01fc0e206a030814408403e0180088042019) (l 0xb001fc0c204f) (l 0x7c035c1780b8057829413209404401fc0f0061) (l 1105927)) (n4 (l 66523675017224) (l 3383607) (l 0xe604e02600cc015) (l 1105927)) (n4 (l 0xfd07c02d40f007103080c4042019) (l 0x7d02b80d406401d) (l 1105927) (l 1105927))) (n4 (n4 (l 0x9400c004c005) (l 0x7e02e013208703e01e40c2056) (l 27985944701) (l 1105927)) (n4 (l 0x1f80f803f81e00ae01f) (l 0x1f009d04c825410c078) (l 0xf107083701b0091) (l 1105927)) (n4 (l 991319) (l 0x6702b814804c016) (l 3121493) (l 1105927)) (n4 (l 0xfd07502f415c0a2) (l 0x9400b4010007) (l 1105927) (l 1105927))) (n4 (n4 (l 0x2fc07f03e81c40ce03e) (l 0xbf05c01fc0f007302d00fa079038819c0a0034) (l 0x7f03e81e40dc03e) (l 1105927)) (n4 (l 0x3e01e20e106e033c13e078) (l 0x2d013809804b82400f2034) (l 8255275090) (l 1105927)) (n4 (l 3137905) (l 0x1f009803c0080028008) (l 0xb201c40a604d) (l 1105927)) (n4 (l 0x980490218108009) (l 8120983572) (l 1105927) (l 1105927))) (n4 (n4 (l 22012280857) (l 0x7c0358168034) (l 0x76819c03a019) (l 1105927)) (n4 (l 0x3e01cc09003c01840bc057) (l 0x9a00f006a014) (l 0x32a06a02d0138098042) (l 1105927)) (n4 (l 0x2a807103501840a20420110084032009) (l 0xfe071033817807c035) (l 0x7f03c818403e019) (l 1105927)) (l 0xfc049021810807c))) (n4 (n4 (n4 (l 3383679) (l 0xf107703b01c2091) (l 0x7c03800c0057) (l 1105927)) (n4 (l 0xf00490218108070) (l 0x6b02d00ce034) (l 0x6b02d00f2034) (l 1105927)) (n4 (l 0x33204201a808802a006) (l 0x11007883781ac0be05e02ec16209f04e82640ac020) (l 0x1a103f81f40c402d) (l 1105927)) (n4 (l 0x17c0b201f406202d) (l 11073757201) (l 1105927) (l 1105927))) (n4 (n4 (l 3416421) (l 0x5702900c802c007) (l 0xf80490218108078) (l 1105927)) (n4 (l 0x31806a02d0138098042) (l 0xda06b0338198056) (l 0xfc070835c1700a504c82500f8079) (l 1105927)) (n4 (l 0xd805c0264126088) (l 0x17e03f817807601f) (l 0xfe071035018408403e0180088040019) (l 1105927)) (n4 (l 69827109306399) (l 0x3401980bd057827c138091) (l 1105927) (l 1105927))) (n4 (n4 (l 27985420365) (l 0x1180100064028013) (l 27985059917) (l 1105927)) (n4 (l 0x1640a4018808c005) (l 0x13405e8270130035) (l 8121057333) (l 1105927)) (n4 (l 0x73033818e086) (l 0x7d03d018805a01d) (l 3416301) (l 1105927)) (n4 (l 0x3e01e20e106c027c13a078) (l 0x7882f01700af) (l 1105927) (l 1105927))) (n4 (n4 (l 53331682918425) (l 0x1f80bd05a01f00ae01d) (l 16643391523) (l 1105927)) (n4 (l 0xea06d0338198085) (l 0x26c03e0190084032015) (l 0x3601700b404e026412c090) (l 1105927)) (n4 (l 0x6702b8148064007) (l 0x3f01c20d106781f00ae050) (l 62128917241873) (l 1105927)) (l 0x13605a01e4064023))) (n4 (n4 (n4 (l 0xb001c40c205e) (l 0x2d0130079030814006801d) (l 0x1f40e206c03080d006202e0160088040019) (l 1105927)) (n4 (l 0x3f01a807e03d01700b004401e) (l 0xd081f40d8024) (l 0x1f00d603c019c06a016) (l 1105927)) (n4 (l 8389042205) (l 3416100) (l 19932176437) (l 1105927)) (n4 (l 0x1280388098032011) (l 0xf807582f40fe07d) (l 1105927) (l 1105927))) (n4 (n4 (l 0xf806b82e013809904a02140fe07d03d01e00c203c) (l 0xfe04e02600fc015) (l 0xfe04f02700fa06102b8148078020) (l 1105927)) (n4 (l 0xbf01fc0dc03b) (l 0x1fc0fa06102b80f003a011) (l 3481957) (l 1105927)) (n4 (l 0x1d40bc05d02e0144091) (l 0xea06f037014409f04e826812c094) (l 0x4201a008803801800a804800c004) (l 1105927)) (n4 (l 0x1fc0fa07a03501840bc0420110080032008) (l 0x37817c0bb04f827412e087) (l 1105927) (l 1105927))) (n4 (n4 (l 0x13603380f803e019) (l 0x3e012408604201f40e203c) (l 0x3f81f00e607083601ae0cf05a0278120016) (l 1105927)) (n4 (l 0x170038814005a025) (l 0x3f81e40e206101f00c0040019) (l 0x7f82e01600af) (l 1105927)) (n4 (l 8120827974) (l 0xb205501e00ed06e02f0130035) (l 0x14807c03c0120078) (l 1105927)) (n4 (l 66528037576736) (l 0xfc05181e40e2035) (l 1105927) (l 1105927))) (n4 (n4 (l 0xfe049021810807e) (l 0x1c20cf05f027c12c091) (l 0xf804801e00c2035) (l 1105927)) (n4 (l 0x1780ac0528274134094) (l 66528037576798) (l 0x1d40bc05c028813e091) (l 1105927)) (n4 (l 0x17e03f81f40dc05e) (l 16644333655) (l 28991832100) (l 1105927)) (l 1105927))))) (l 1105927) (n4 (n4 (n4 (n4 (n4 (l 6912507912) (l 0xfe067010007c032008) (l 0x3a817c0bc05d02e0144091) (l 1105927)) (n4 (l 0x17e0aa04d80fe06102880f8042019) (l 0x9400c002a005) (l 0x31a042011004800c004) (l 1105927)) (n4 (l 0x634230042011008003e019) (l 0x322042011004800c004) (l 0x2fc16003f81f40c204f) (l 1105927)) (n4 (l 0x6740fe06702b814808c035) (l 0x3f81ac09e03e81840ac03c) (l 1105927) (l 1105927))) (n4 (n4 (l 98966516727829) (l 53331682918408) (l 0x1d40b805802b814409d) (l 1105927)) (n4 (l 2785347) (l 0x9400c004c019) (l 0x1f8099049024411207c) (l 1105927)) (n4 (l 0x7e835817a09802b00d4064014) (l 6912647197) (l 0xe606b015806a030) (l 1105927)) (n4 (l 0x14807002600c004f) (l 0xe206e0308140060020) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7f038017809c02000f8064020008) (l 0x19d03381780ae026) (l 3416405) (l 1105927)) (n4 (l 0x7c02600f0035) (l 32988905996296) (l 0x3f01b00d605c02d013809904801f00bc01d) (l 1105927)) (n4 (l 3514709) (l 0xb301b80ce046) (l 66524010545172) (l 1105927)) (n4 (l 0xf905c824810c084) (l 0xfc07802400f8031) (l 1105927) (l 1105927))) (n4 (n4 (l 0xe606b02f817a0b804c81e40ac035) (l 23891640423) (l 0x1e20e106c022410c08403f81f40f203e) (l 1105927)) (n4 (l 0x7e03801bc0dd068833016809f04c8244112034) (l 0x4d00d404201e00d405c02c011005000c004) (l 69827109462119) (l 1105927)) (n4 (l 0xe106c035c19e091) (l 0x1c00b403f819c0ae034) (l 0x7c03c00e0057) (l 1105927)) (l 3449209))) (n4 (n4 (n4 (l 0x7f02d00fa0710360140068011) (l 22012354568) (l 0xd8855023007f03e01a808403e01a00b8058027011007803801900a002000c004) (l 1105927)) (n4 (l 68727597400084) (l 0xfc05c02d013c09c03f81f40e2050) (l 0x1f00e106e833813a078) (l 1105927)) (n4 (l 0xda0670330130035) (l 0xf8078839c1ac0d006782c00f0035) (l 10000212055) (l 1105927)) (n4 (l 0x154088014007a0300100074022008) (l 23891255341) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7c83841b20a3036019c0c4008) (l 0xfe06d033819809e0490218108079035010806a01d) (l 62128917299287) (l 1105927)) (n4 (l 0x7882e016a0ad) (l 0x1f009f04c825c108078) (l 0x1a003f81f40c201f) (l 1105927)) (n4 (l 0x17903f81c40c204201f80c0040019) (l 0x7f03f01ac09e030815806a026) (l 0x1fc0fc04f01f00c205f) (l 1105927)) (n4 (l 23891558405) (l 0xbc05702900c804c016) (l 1105927) (l 1105927))) (n4 (n4 (l 16644923479) (l 11879112757) (l 0x3801a807403101700b0044010) (l 1105927)) (n4 (l 0xf807582c40fa035) (l 14362632295) (l 3121521) (l 1105927)) (n4 (l 0xff07882f013e091) (l 0x7f03c00fc070) (l 0x7c83c41d20e7) (l 1105927)) (n4 (l 0x7c02700f001c) (l 303139) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7803980e0066) (l 0x166037019c08c026) (l 0x7c82e416a099) (l 1105927)) (n4 (l 0x7883841a20cd) (l 1204243) (l 0x7f02600fc018) (l 1105927)) (n4 (l 3506491) (l 811091) (l 3375433) (l 1105927)) (l 14362001443))) (n4 (n4 (n4 (l 0x9b00c804c016) (l 0xd0058024411c08c) (l 3424553) (l 1105927)) (n4 (l 14832771277) (l 17046683755) (l 0x7c03800f0060) (l 1105927)) (n4 (l 0xfc07003741b40cc) (l 10201423896) (l 98966247473176) (l 1105927)) (n4 (l 0x7f82fc15e09f) (l 14966989007) (l 1105927) (l 1105927))) (n4 (n4 (l 1925327) (l 6912532487) (l 0x7e03800f8060) (l 1105927)) (n4 (l 1122313) (l 0x6b827c12e093) (l 0x166033818808c026) (l 1105927)) (n4 (l 909419) (l 1286173) (l 3408255) (l 1105927)) (n4 (l 0x7883841a20cf) (l 7583965201) (l 1105927) (l 1105927))) (n4 (n4 (l 14362632278) (l 10134560903) (l 0x7c83a01b00b8) (l 1105927)) (n4 (l 0x7c02e4168098) (l 5838725143) (l 2785362) (l 1105927)) (n4 (l 12685058221) (l 3539321) (l 1335443) (l 1105927)) (n4 (l 15771861020) (l 14027448463) (l 1105927) (l 1105927))) (n4 (n4 (l 1007699) (l 12080472116) (l 0x13401e00d4048014) (l 1105927)) (n4 (l 0x5e02d4148094) (l 1946329107) (l 319495) (l 1105927)) (n4 (l 3342687) (l 3506559) (l 0xbe01f40d803c) (l 1105927)) (l 3408183))) (n4 (n4 (n4 (l 1925293) (l 15435915366) (l 0xd805c026412c088) (l 1105927)) (n4 (l 0x7c03980f0066) (l 745555) (l 0x7e837419a09d) (l 1105927)) (n4 (l 0x6f03701b609a) (l 3539325) (l 1925155) (l 1105927)) (n4 (l 0x6b826412e087) (l 15772418144) (l 1105927) (l 1105927))) (n4 (n4 (l 1695949) (l 1974385) (l 44533509529617) (l 1105927)) (n4 (l 3416479) (l 1925187) (l 11074084997) (l 1105927)) (n4 (l 0x7002600c0018) (l 0x73835c18e087) (l 0xee074039c18c0a6) (l 1105927)) (n4 (l 1925295) (l 97316511015053) (l 1105927) (l 1105927))) (n4 (n4 (l 73733) (l 2089087) (l 0x7002d00c0034) (l 1105927)) (n4 (l 434213) (l 4228276247) (l 0x9b00f804c016) (l 1105927)) (n4 (l 98966650126366) (l 1335429) (l 0x6b02600ac018) (l 1105927)) (n4 (l 16644333688) (l 417811) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7f83bc1ce0af) (l 0x17003881b00a0030) (l 8389615707) (l 1105927)) (n4 (l 99516071190675) (l 12752224432) (l 3359079) (l 1105927)) (n4 (l 0x7083781b80d8) (l 15906250925) (l 62128917192721) (l 1105927)) (l 1105927)))) (n4 (n4 (n4 (n4 (l 1007723) (l 3449251) (l 0x7e02400f8010) (l 1105927)) (n4 (l 3441023) (l 0x70834419e091) (l 3383707) (l 1105927)) (n4 (l 0x1fc0df06d035819c09e) (l 0xbc05c02d4148094) (l 98966515908636) (l 1105927)) (n4 (l 5839052807) (l 16912449643) (l 1105927) (l 1105927))) (n4 (n4 (l 1958123) (l 11074183301) (l 8523833435) (l 1105927)) (n4 (l 1941613) (l 87421443301511) (l 7583703085) (l 1105927)) (n4 (l 15772057652) (l 3375481) (l 0x7303580cc056) (l 1105927)) (n4 (l 1220629) (l 0xf107703b01d00b0) (l 1105927) (l 1105927))) (n4 (n4 (l 12819325083) (l 3539285) (l 7449731143) (l 1105927)) (n4 (l 3375385) (l 53328528744465) (l 0x7e82f416a0ad) (l 1105927)) (n4 (l 876643) (l 0x9400c004c024) (l 12752191664) (l 1105927)) (n4 (l 12819341499) (l 69825498701903) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7c02d00f0034) (l 3244383) (l 5436465223) (l 1105927)) (n4 (l 1677795333) (l 68727060930605) (l 0x118010006402c008) (l 1105927)) (n4 (l 0x17c03e81e80d803c) (l 62129722466349) (l 0x7f03800fc060) (l 1105927)) (l 3506535))) (n4 (n4 (n4 (l 99516339658901) (l 22817685524) (l 3288637449) (l 1105927)) (n4 (l 69825364418591) (l 69825498701911) (l 15033262176) (l 1105927)) (n4 (l 1007667) (l 0x7e02780f801e) (l 0x5780c005f02d015809c01e) (l 1105927)) (n4 (l 3318163) (l 3539301) (l 1105927) (l 1105927))) (n4 (n4 (l 12416622745) (l 0x17003881b80a0030) (l 0x6c826412a089) (l 1105927)) (n4 (l 0x6b02700ac01c) (l 1630279) (l 16711622837) (l 1105927)) (n4 (l 15771828248) (l 3375485) (l 16174686353) (l 1105927)) (n4 (l 0x5f02f01700b0) (l 14967087323) (l 1105927) (l 1105927))) (n4 (n4 (l 0x15602f015c08c016) (l 0x7f83c41de0e7) (l 0x78834419e091) (l 1105927)) (n4 (l 0x7c02400f0010) (l 0x70837c19e09f) (l 6912794631) (l 1105927)) (n4 (l 0x7c03801b20d6) (l 61029808136231) (l 0xde05f027c134096) (l 1105927)) (n4 (l 3473749) (l 1237015) (l 1105927) (l 1105927))) (n4 (n4 (l 86871619387416) (l 1677893651) (l 0x7c83841b2099) (l 1105927)) (n4 (l 417827) (l 6510223437) (l 0x7c03580f0056) (l 1105927)) (n4 (l 15033720928) (l 0x9c04c0254124084) (l 99516071190661) (l 1105927)) (l 87421577519247))) (n4 (n4 (n4 (l 3473785) (l 1532077) (l 62128917192781) (l 1105927)) (n4 (l 84122371432583) (l 7584194605) (l 0x4e80f403e01e00ec06401a) (l 1105927)) (n4 (l 68723570810925) (l 12685107381) (l 3288703013) (l 1105927)) (n4 (l 0x67827c12208f) (l 7449747535) (l 1105927) (l 1105927))) (n4 (n4 (l 16980345020) (l 16980476124) (l 3408153) (l 1105927)) (n4 (l 12684992669) (l 3539297) (l 86321394720901) (l 1105927)) (n4 (l 0x23803c00e806802800c) (l 12819243183) (l 385069) (l 1105927)) (n4 (l 62128917192783) (l 62129856897071) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7e03c00f8070) (l 0x6b827c132097) (l 0xde06c035c18c096) (l 1105927)) (n4 (l 2080563207) (l 0x7883841a2091) (l 85772107743256) (l 1105927)) (n4 (l 0x9b00f8064026) (l 0x4580ac01e00c005c024006) (l 16107462768) (l 1105927)) (n4 (l 0x166037019c0c4026) (l 0x7c83641ae099) (l 1105927) (l 1105927))) (n4 (n4 (l 15033172035) (l 17114325179) (l 12684992677) (l 1105927)) (n4 (l 0x7e83c41da0cd) (l 0x7083641ae099) (l 1677910023) (l 1105927)) (n4 (l 0x6d827c13a09b) (l 0x7302600cc018) (l 3408249) (l 1105927)) (l 16912769148))) (n4 (n4 (n4 (l 0x5e02e016a0a4) (l 0x66827412208d) (l 5838675991) (l 1105927)) (n4 (l 2080563219) (l 1677893637) (l 15772336214) (l 1105927)) (n4 (l 0x70834419a091) (l 0x940098048008) (l 1695823) (l 1105927)) (n4 (l 1433647) (l 99517413499013) (l 1105927) (l 1105927))) (n4 (n4 (l 12819226783) (l 4228177943) (l 12080144436) (l 1105927)) (n4 (l 14362173526) (l 99516339626131) (l 0x6d8274136093) (l 1105927)) (n4 (l 7583965263) (l 17046986878) (l 16108036326) (l 1105927)) (n4 (l 15771762704) (l 368677) (l 1105927) (l 1105927))) (n4 (n4 (l 52232641372183) (l 0x7e82f416a09d) (l 1204359) (l 1105927)) (n4 (l 0x6b02780ac01e) (l 0x5d827c136093) (l 0xb001840bc050) (l 1105927)) (n4 (l 0x7e83841ba0cd) (l 0xea05d02b81580a2) (l 0x9400c0048008) (l 1105927)) (n4 (l 23891640356) (l 10000343173) (l 1105927) (l 1105927))) (n4 (n4 (l 8523341883) (l 22817685524) (l 0x7f02780fc01e) (l 1105927)) (n4 (l 4228243495) (l 0x7002700c001c) (l 7583703087) (l 1105927)) (n4 (l 647245) (l 0x166037019c0c4046) (l 0x6b827c12e087) (l 1105927)) (l 1105927)))) (n4 (n4 (n4 (n4 (l 1335363) (l 0x9b00f8064016) (l 0x7c03801b2098) (l 1105927)) (n4 (l 3506553) (l 69825498701915) (l 3080313) (l 1105927)) (n4 (l 10939990040) (l 2072701) (l 745549) (l 1105927)) (n4 (l 139273) (l 3539327) (l 1105927) (l 1105927))) (n4 (n4 (l 1794139) (l 385063) (l 0x7f02700fc01c) (l 1105927)) (n4 (l 3244399) (l 12685025453) (l 16644923512) (l 1105927)) (n4 (l 16912449571) (l 3293535) (l 0x7002780c001e) (l 1105927)) (n4 (l 2040039) (l 1433763) (l 1105927) (l 1105927))) (n4 (n4 (l 3514795) (l 3490077) (l 4764917767) (l 1105927)) (n4 (l 0x7302700cc01c) (l 16712016089) (l 0x7f02400fc010) (l 1105927)) (n4 (l 0x7382bc14e087) (l 0x5d827c13a09b) (l 69827243532351) (l 1105927)) (n4 (l 68723570860085) (l 15772467302) (l 1105927) (l 1105927))) (n4 (n4 (l 3556974613) (l 0x7083781b00d0) (l 0xe006e836819809c) (l 1105927)) (n4 (l 0x7e83c41da0ad) (l 16980091037) (l 3473689) (l 1105927)) (n4 (l 16644907238) (l 3080313) (l 3178785) (l 1105927)) (l 0x70837c1b609f))) (n4 (n4 (n4 (l 1335331) (l 0x6b02400ac010) (l 17114325151) (l 1105927)) (n4 (l 0x7003641ac098) (l 204809) (l 0x9400c004c008) (l 1105927)) (n4 (l 843815) (l 3391829) (l 99516339626117) (l 1105927)) (n4 (l 12617973936) (l 3288719377) (l 1105927) (l 1105927))) (n4 (n4 (l 18144022470681) (l 1925325) (l 0x17e03f81e80bc03e) (l 1105927)) (n4 (l 1253401) (l 62129856946257) (l 0x68824411e08d) (l 1105927)) (n4 (l 1105927) (l 0x1180100064028008) (l 8389533805) (l 1105927)) (n4 (l 0xa4014008c008) (l 3080313) (l 1105927) (l 1105927))) (n4 (n4 (l 1679437) (l 16644964585) (l 7449600047) (l 1105927)) (n4 (l 0x70837c1ba0d1) (l 10200834072) (l 7583965261) (l 1105927)) (n4 (l 3375401) (l 8523849851) (l 2040023) (l 1105927)) (n4 (l 0xbc04e826812808c) (l 1677910035) (l 1105927) (l 1105927))) (n4 (n4 (l 0xb001840bc020) (l 0x7083701b00d0) (l 2080579607) (l 1105927)) (n4 (l 1351843) (l 8389501005) (l 6912860231) (l 1105927)) (n4 (l 0x70837c1b60d7) (l 2039929) (l 16712016057) (l 1105927)) (l 0x7e03980f8066))) (n4 (n4 (n4 (l 3473717) (l 0x7303800cc060) (l 16108052592) (l 1105927)) (n4 (l 2089175) (l 0x7e03e00f8078) (l 87421711769747) (l 1105927)) (n4 (l 1677860873) (l 1925339) (l 22012280840) (l 1105927)) (n4 (l 8523341871) (l 0x7f83841be0d7) (l 1105927) (l 1105927))) (n4 (n4 (l 1677795335) (l 12752224440) (l 7584194637) (l 1105927)) (n4 (l 23891558436) (l 10134610055) (l 22817685524) (l 1105927)) (n4 (l 17114325167) (l 0x5c02d4148094) (l 0x7f03980fc066) (l 1105927)) (n4 (l 483379) (l 6510223377) (l 1105927) (l 1105927))) (n4 (n4 (l 3557072901) (l 16174686381) (l 581699) (l 1105927)) (n4 (l 3408215) (l 2089191) (l 18143888220177) (l 1105927)) (n4 (l 14027448519) (l 0x6c82e4132089) (l 16980091067) (l 1105927)) (n4 (l 98965710602256) (l 3375457) (l 1105927) (l 1105927))) (n4 (n4 (l 18143619768341) (l 2785300) (l 1794255) (l 1105927)) (n4 (l 3375445) (l 4228341791) (l 1368103) (l 1105927)) (n4 (l 3080313) (l 18144022437905) (l 0x70837c1ae0cf) (l 1105927)) (l 0xf107703b01d00d0))) (n4 (n4 (n4 (l 0x5e82ec16a09d) (l 0x2fc07f03d01b80bc03e) (l 0x7f02d00fc034) (l 1105927)) (n4 (l 1826911) (l 0x70837c1ba0d9) (l 0xfc07683a81980ac) (l 1105927)) (n4 (l 0xf0070034419c0cc) (l 53332690001951) (l 1335431) (l 1105927)) (n4 (l 0x6c82e4132095) (l 1677795335) (l 1105927) (l 1105927))) (n4 (n4 (l 0x6b826412e093) (l 0x118010006402c014) (l 0x23803c010007402800c) (l 1105927)) (n4 (l 2483200005) (l 1482805) (l 0x17c03e81e80d803c) (l 1105927)) (n4 (l 1941739) (l 69825364451415) (l 0xd805c0264128088) (l 1105927)) (n4 (l 6375989319) (l 6912925767) (l 1105927) (l 1105927))) (n4 (n4 (l 0x70837c1ae09f) (l 0x7083741b20d1) (l 0x17003881b80d8030) (l 1105927)) (n4 (l 68727060930637) (l 22012362822) (l 303109) (l 1105927)) (n4 (l 53328528777241) (l 0xd804c8258128088) (l 3408225) (l 1105927)) (n4 (l 3277083) (l 1532067) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7e83841ba09d) (l 0x7803800e0060) (l 3539303) (l 1105927)) (n4 (l 1946361877) (l 0x7302780cc01e) (l 69826572574767) (l 1105927)) (n4 (l 0x7f03e00fc078) (l 6510223439) (l 0x7802d00e0034) (l 1105927)) (l 1105927)))) (n4 (n4 (n4 (n4 (l 3473719) (l 11611185293) (l 3506557) (l 1105927)) (n4 (l 680003) (l 3020201989) (l 69825498701855) (l 1105927)) (n4 (l 16980091061) (l 14362001475) (l 7315365933) (l 1105927)) (n4 (l 811075) (l 12819325087) (l 1105927) (l 1105927))) (n4 (n4 (l 0xb804c8258128088) (l 1450033) (l 0x7e83b01b80bc) (l 1105927)) (n4 (l 1417261) (l 1892567) (l 0x7083741b609d) (l 1105927)) (n4 (l 3408231) (l 0x15602f015c0a4016) (l 12819226767) (l 1105927)) (n4 (l 0x13401a80c8048014) (l 0x11800c8058028008) (l 1105927) (l 1105927))) (n4 (n4 (l 4094009381) (l 3473761) (l 84122371432581) (l 1105927)) (n4 (l 14832853147) (l 1761367) (l 5838659603) (l 1105927)) (n4 (l 69825364451359) (l 0x6c82e4132097) (l 0x17e03f81e80dc03e) (l 1105927)) (n4 (l 7449862223) (l 0x7083781b80d0) (l 1105927) (l 1105927))) (n4 (n4 (l 16980091053) (l 0x7f03580fc056) (l 73735) (l 1105927)) (n4 (l 18143619751945) (l 53328528793625) (l 1007715) (l 1105927)) (n4 (l 0x7302d00cc034) (l 0xbe01f40f406c) (l 0x7e02d00f8034) (l 1105927)) (l 0x7f82fc17609f))) (n4 (n4 (n4 (l 17047576702) (l 0x6b02d00ac034) (l 0xde04f826812c08e) (l 1105927)) (n4 (l 0xdc05e0274134094) (l 1843297) (l 0x7802600e0018) (l 1105927)) (n4 (l 0x7803580e0056) (l 1155085) (l 0x13401e00d4064014) (l 1105927)) (n4 (l 11879686289) (l 4228243487) (l 1105927) (l 1105927))) (n4 (n4 (l 16643981419) (l 8523341855) (l 3441021) (l 1105927)) (n4 (l 811059) (l 22012362760) (l 0x7f03f00fc07c) (l 1105927)) (n4 (l 0x5e02e016a094) (l 10940039198) (l 0x7c03c00f0070) (l 1105927)) (n4 (l 3080313) (l 16040468655) (l 1105927) (l 1105927))) (n4 (n4 (l 12685090993) (l 843875) (l 12080930868) (l 1105927)) (n4 (l 679987) (l 3211591) (l 0x7c02780f001e) (l 1105927)) (n4 (l 69825364353055) (l 3375461) (l 53328528777233) (l 1105927)) (n4 (l 53332690034719) (l 3408201) (l 1105927) (l 1105927))) (n4 (n4 (l 16643981347) (l 1712209) (l 1946329093) (l 1105927)) (n4 (l 0x7e03580f8056) (l 1548349) (l 3375413) (l 1105927)) (n4 (l 3556941829) (l 42333143965709) (l 5838659591) (l 1105927)) (l 1564735))) (n4 (n4 (n4 (l 16980476092) (l 0x7883a41a20b1) (l 84672462880915) (l 1105927)) (n4 (l 3557007381) (l 0x17003881b80d8050) (l 0x5f02f017609a) (l 1105927)) (n4 (l 5839118407) (l 1351717) (l 16643981379) (l 1105927)) (n4 (l 7449468967) (l 1335403) (l 1105927) (l 1105927))) (n4 (n4 (l 1409359877) (l 4228358203) (l 3277117) (l 1105927)) (n4 (l 0x7f83b81bc0be) (l 62129856897103) (l 0xb001840a0020) (l 1105927)) (n4 (l 69826572574799) (l 94569074278532) (l 0x2400600108078038010) (l 1105927)) (n4 (l 4764803079) (l 0xfc06e836819809c) (l 1105927) (l 1105927))) (n4 (n4 (l 69826572574823) (l 0x7e83841ba0db) (l 679955) (l 1105927)) (n4 (l 53328528793629) (l 16913358972) (l 7315677221) (l 1105927)) (n4 (l 0x9e04c025c124086) (l 1892455) (l 0x6e82f413a09b) (l 1105927)) (n4 (l 10469859356) (l 0x7f83841be09f) (l 1105927) (l 1105927))) (n4 (n4 (l 0x2400600108078038018) (l 96217938927759) (l 0x70837419a09d) (l 1105927)) (n4 (l 0x7e02700f801c) (l 7583703057) (l 712787) (l 1105927)) (n4 (l 18144022470673) (l 12819308721) (l 319523) (l 1105927)) (l 16711622809))) (n4 (n4 (n4 (l 3473751) (l 7315234853) (l 0x7c83841b20d7) (l 1105927)) (n4 (l 893035) (l 16174686383) (l 434227) (l 1105927)) (n4 (l 3342703) (l 3556941843) (l 0x7e02600f8018) (l 1105927)) (n4 (l 0xbe01f40f403c) (l 0x7e82f41760b5) (l 1105927) (l 1105927))) (n4 (n4 (l 23891640418) (l 7315267629) (l 29139004497941) (l 1105927)) (n4 (l 0x17e03f81e80dc05e) (l 0x7c02600f0018) (l 68723570810909) (l 1105927)) (n4 (l 0x15602b814808c016) (l 69826438291535) (l 12685058205) (l 1105927)) (n4 (l 0xde05f027c12c08e) (l 1957999) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7883bc1ce0cf) (l 0x23405a01d0078036012) (l 3539287) (l 1105927)) (n4 (l 15436374118) (l 0xf107703b01a00b0) (l 0x7003580c0056) (l 1105927)) (n4 (l 2089209) (l 0x5c826412e095) (l 7584096337) (l 1105927)) (n4 (l 1106053) (l 3539313) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7e83741b609d) (l 16912449603) (l 1105927) (l 1105927)) (n4 (l 3277079) (l 12819341489) (l 1105927) (l 1105927)) (n4 (l 3288702993) (l 13355786375) (l 1105927) (l 1105927)) (n4 (l 15435874339) (l 1925227) (l 1105927) (l 1105927)))))) (l 1105927))
set_option maxRecDepth 524288 in
private def pPos : Prog := (q (q (q (ReplayFast.packedGroup 6 0x57c2169c2230fa10b2e11184d08587088c30442bb84464812159c22305410aae1118a108547088c5b0429b84463012149c22316a10a2e1118b188507088c858427b84463602139c2230bc109ae4a28dfd2299098e0f294e484b741b490a90391919094e11194f8816702cca54424b844600c211dc93d086a31b41a884c50475090e1a884c506ca24f421a947918da08eeafc81db24fa4ac45e4843524fa3944958899104460f82119c2231391080e956810280772e5401d41e38ada078a111c223209238b4648820323a108ae0fa80cc844706f475483ad187206f410187d8841742741784203840606f44788203037a082c24a80ad0437064c14442139a6a28b417e4203a55a54d43d286950ffa1b848fa8c908417082c0de8203166a3c941d695dd146a31b429a8c392a6a1da2105c8f10407519401a80ad025507ee4b683c483e710740a141eb81ea0f9482e41e391c242720edc1910d2a28a20e9d27d1d41072e95684bc8367469425e41c3a55a048a0cdc271181906ee5ca909c82770b74540409b9a32154404d406b99aa01ac4b04143828604ea0d1cadd276a37b2065c0cb0b1a03f40e286e881974e746d280ca835701ac720404ba96a34d4025414b829606ac95681a303760ef420e813a8377052c95681ab0376066c01141bb828a49b40dd419b8356068c21e8d35296a0bb460e87a5033506ee5ce8b0d03760db20d1c14b255a06ac0d183bd083a050e02e8123028601b20d1c14b03564ab40d181c30365068e2ba8b9d161a0ab41b694fd0345070e9569525291a28d421a814524da15f44ce93e1110a0db476a81bb949220d20d9c14b255a45140d58a3d056a08d2091c123097906aea9a814a8347060c0084193826642e20cdcd9d18ca40740f08f211c420c420c1c3b500d9036e49e84351ce24b1203dc54d15a105ce6b68b8102d5052e0a58173275a52f403d8575173a2c34392933d065a52b4a7e82b5146a1b4454e8265086a001462e893d147a4054a7e83c50d1a50d44ea8e4907aa45342a880da80f7052c0b994bd252a1d9451a807b0306295420e819b02e23b546fa832d295a04140c9933c8337052c0b994bd0306295420e807b252a1d9490e933d03b23b5419694ad03272f940b59298830701ec0b98a3528ba02f40de8d350df201ec0b9814b105101ee0b985f504aa4eb20b9c173053105ee128817a82870e544b04153925a0b720bdc41d078905ce75a82151e4205cc678817302962bd4624917102961c620b9ceb5042a3c84ae69105029620420b5c39500b9052e0a5816b1e3229549d694b501d252d46ce8d3502e5052e94693ed02d63c6452a94b5037a2bd483c922902d705ac0a593ad02e618e4a2e80bd037a4a349f6821128ba02f40de8e2106220c342a888090315052e3bc841d243205ae20e816b275a052c0b9c2550be9052ea2e80bd037a052ca6c83710297517494a80bd037a1d942ba8b9d161a1c9499e832d02961ef40b9890d07aa16c4728805902f610a20b9c765252a2c3419685750e4a2e7499e814b0f7a517405e81bd02e6385411c8f7d02a603ee0ae818b953a09920b9d45d017a06f47288a3502e505ae8ec90d102d6062c4ce8eb5009a424402e828d22ea3bf44f295cd01b203ec10a8f21220a351472881e102861ef4734807b05b9062e75a95cd01b203ec0269091042a44146a2818b02873ad4ae680d901f6013484882151e4244146a28e5103c216c43d480d901f644142ba8b9d028627944568c89149a4db42e281830701050e2dc956d18ba058c4ea418b9e4239440f087bd03164b74af2814281f7187407d80fc828710c4366904d073218a40da873d04aa050a0c5c2851cd203ec4f2414399da00f484a91ed02964c520b5d0d123b205ac75a95cd220a0a140a1416b82d62de20a1c04d212208547908d451ca20784ae681430949060e644847d1c22441460a8af52ada48d462e9375086a4f1444a816328a105eea2e80bd037a078451a956d246a05cc62e93c507aa1cb40b1872882e707845ce8575182a2bd4ab6923518ba3bb49ba93c5112a058c812416b9d6a3514ae68c8d009a16c40f08e51220a016484882850e220ec410289e5115a13748048be12ada48d462e93c506d2058e34683c482b72bb492a8ac520b9050e882814300e1054e07d8a5c82972f94071894882871a341ce956d18ba0f12055c0ab097904ae20e812a82770174066806d03e104ce88280d913aa4d143468da5181a43c2095c1030c6a23540518ccd1ada02ae0558123911a01b208dccd500d64b944b041138c5a3252085c5a5249902ae7ba80aa81474c340514003805a000a081c41d097903ee146805c81772ef405d406b80d63352079cbbd0f7a2352075cf6d25ca3032071cd1524b9036e55692c481a754948a240b3816630d2065c9ed29721632061d5ad29ea4b9466a40139a6a057400940bb98ba3032059c2e5093902ae4268cdd00d9004e49e94b50e9a4bd400993e48147379402e409b89fa36946f6404b809645d2049ce511a19020e8d6808281170b1435a40838fba451203dc275036901ce1728c35105901ae8e684bc80c71f5493a8d3080b72034822405383ea00ca025d51d0a71010e0ba914c807749941e6909c806725b4066402b822a2452011c57d003754d44ce4013a41a32b2005c41d0199000ea7e80ad0979) (ReplayFast.packedGroup 6 0x15842ec81ed236208cc34e44d3955a134a185c04507da0c2a269cefd29c9132e4ae856d08c50d2e1ba834a89874c9401c40b381661a2225dd1350967507423544ab88562f92251c795165a118a24dc9ad14da0aca249c3f30826102c9d4448b891604ee322813a8917024c5aa879d05ba114437e447387e6102c23944638826102c23144838a8a0d6a05dd4b50d7a5734aa080ba88f70fcc209840b160111ce20987b888d70b8c20040bb94f202ecae2446387e6014222dc0ad0356543475e83b285f7513417d437b86f64212229c37b19f1112e1bd8e3088870dec27c419b86f6066a21dc37b200910ce1bd829088570dec608442386f6292220dc37b0d9105ce1bd817288270dec5a0440b86f64da2201c37b12910fee1bd809082570dec09543f386f60f621f5c37b0a310f8e1bd86b887b70dec3a043d386f64fe21e5c37b10310f0e1bd8b9080c70dec03143bb86f62a621d9c37b20510eae1bd853081170dec94c409386f635b21adc37b1c8106ae1bd80ad035623521b9c0ad18190e4e2fe839287374a349f682da872738d416d438b8daa0b2a091c5bd05750dee1bd848d02464a5490a8d450b620e2c1c98ef087170e6c1c5437b86f6048c94a80ad04360dca1c5c38b02464a5475a835b07265734aa08d450b621534216867d06e50e4e1c9926d086a024a1adc7bd02464a54764837b015a0e4c936835b0dca1ab44cc808b04aa00f21d1d5bd05750e6e3de835b28910e4e0918124871712340919210837707d40dd41c38626205204dd3f505b50dee0919295095a3ad46a285b106f600f404d825524da2d5483681c28137026c13a837b007a02343de82dc8137048c94a837b007a12b475a8d45191a16c412a809b24d9070e9b284351e29026e8368d1920a210d45aa8f1486a70b6c9e282ba86f7048c94a84ad06f63ad46a292b12b9a0d4c6e04213a78a0aca1a9cc1506e612341a98de080270c4c47a408b824639e21bdc35b09ea41540468b7d137a4c84091c1232b6a0dea141cef505050dae52690d505e50dee1bd8b5d0afa1a54a9a803d1e2a49b41b58e65011610d41ad81190025022e49e835b09ea023482a8b7d1dea26f45a684350dda4b1430a878d11121ad21b5c37b16ba15f401e8d352a6a49b434a8f15145a0dac0ae95e9041a4f241a8436b8afa00f4a9a926d145a1a5478a8123162a0dec5ae835b09ea023482a8b7d1dea26f41b58435280212b44828f2d2b4a022c832436b945a0d6c9c8437b86a61074246927d172a2ef434a8f150e8a0d6ca8687bd04ba50f49de8c390a41048e091914506f612b41b582131cca41f4936906d0246451483e926d09ea02341ad8e8d20aa1a542be8f15007a3bd40ae94b5127a026c69e80fc84270dec256836b09ea02341ad8e8d20aa1a5478a857d2a6a00f4936815d145a41b47a0821286d713d4046835b1d1a41545ae837306a6123434a8bbd1e2a15f4a9a803d24da3bd40ae906d01364ef4014437b8246451427a808d06b63a3482a86951e2a0deca86412389ea02341ad8e8d20aa048c956848d0d2a3c54a5a836511a2090ea94824282472d742be803d06a62ef427a808d06b63a3482a83730fba2e5424684ad0e8a43f41b291c5277a1544404812281b73b34179438385a611f212dca4109790d6e1ad95cd220a534412d8f15116a031462a838286b7096c78a92150d2a4a52049ca9d1e290e0e54e8ad882471a5478a425b98aa031445a889d04b600f40918383027a249424680ad06a632821c1c89d0e920e0c04992948707048c12d803d18aa031445a889d086a0dcc69a95b120aa52b45908383229212b48d6835b02610e0e44e812318aa031445a838315523bd451a80da86e71b945ae899906a50e0e12d803d0dca0e0c21a91450246315445a800306e623545de8999083a004c76e905510ba26d21b9c4f518aa031445a8131232a28b44668b5d049734d4125412381264a5445a80c518aa54d456c4093a2c2096e04683830afa4a5416e825504ea49b421a825b095a22740498c5d06ca1234056942519a90d2e5c682f287072ff41c1929506a62d741a58f15116a031462a81231552377444e837320aa52b459084550f7a019421a92350a6a30e4290848d03860daa1b9c34b1e2a1ef444e804b007a0e0c2be929480970574025438387060dcc5ae438397fa0d4a1b9c34b1e2a22d40628c5502462aa43de92151a8a16c4680834b1e2a22d40628c550752048e1a58f15024612341b9838306f627421c1c373024612341a592c886f71ef462a80c5116a46b47a6813124da4f74174857d00790dce6ee8123091a0d2c23041239bba2ff4091806506d7258403643639a6a0d6e516824a86a713d402e4093a42a024c6a2434b8696123434a929517fa377454e84bd24da50921a5c34b16ba1a54192434b97fa0d2c62a88b5018a04c444e8ce10d2a4a545fe84f5113a4154abe8eb5042a01347909091011227941a9805d16b90d4e1ba8b8d26da0d4c5aa803c86a71c745728ffd27ea144450a871505e50d2e1b284f5213a530202dcd3502ba10d4a8e8d0d00b608321a1ca9d0ab2453219dc2b316910cce2be869529a90cae49482bb0529088e11184588647088c5c2431b844642a2189c22308910c2e11182788607088c20242fb84464492179c22318010bae111949885c7088c01042db8446)) (q (ReplayFast.packedGroup 6 0x20520d1c71506a5044e64c83f30a5511ee1f295ad21910cee6ce8cd08a57146ca8483d1079214ac29187b915b24f74a5a93390a360f241e895090a562b6429188488a5714ac12a81f88a5714ac10687852a6a3422295d53521b214ac6ca8d450b6210b419d8a9d0a9a3ac2295c33b2a3a057454e8b0083c70f2c31a422382960c2219dd53521b21754646833b153a088c580433b917a2a74580815d2a6a436419d89a10caa07b458e938115623ad4ae68c8d009a44142a8909103c614ac23d8a5d115a23f4165811302864ec479c81a32859050e4d68a6d058511ee75a95cd220a2c749c08ab1266a13b43848d2083c754d454e95151e1a285486c8b011d6a01348488c8d00b205749c0957d06d50cee28d83d1079254246c493812a020cec8a68bcd1e9a2a7409890d916021af4abe815d191a085402680591e42424403c9515142a3c341b5433b84ea54d454e90d916023ad41118c8c80872f344a680428a3751d4aa28d650a36436419d879928ea55146b2851b21b2078c864833b00a211ec2d6841503e63de219dc33b08f616b40a180530f99050e0a18bbd076a058ca3a95451aca146c0784143a8ea55146b2851b12f10cee6b2954528ea146c86c833b0f9a1af4ae6954103c64324a5a95a904aa33b20f1d4752a8a359428d9290867755146b28c1515ea3a541da8999067636b41e244c3a96a057469a84c322e9146ea3a8d652a8a1c1423d85ad0a361f34a5a88e503c61a541be41e39aba14cc49e94ed146a4514052423ba77a08ec02a4183a27a4ab40c1433ba27a02b40c141fb856a0ed4346819520d207ec89e454b8caa0d2a23dd57d28ea3594aa2847b21b23ad410a8889157a2dd436e854b07425734882870901b2397400a934513aa4574a9c80dd067511ee5d4851b0f99112ea9a90c886d7547452e81ed0caa0daa2a5d4751aca55142a590c917f254d43b2454b89c60902299c243227a105405681830a661d94a9a8b24830744f420e81828a67090c3e68415227a02b410d913c8487090c310452b918a4cb44d2412398fa048a275c6f505e5146ea9a851a8a7719a433e91e50695034e8d680d28a87067404541f383e62f342a1853b132a13acaea84ca8a77150ca9a83350a7614ac12a8a9d0a6513ae4ae81f50ada54d45e681db132a2e24aea8e5510a213ac205841307e6124c452453b92ba15b45e68a0d066a102c1a18255153a14ea2a1cbcd0552179426482750b6a39540ba85430a964ae4236844b1932102c20985a928e222f46dc8a9d08f5150e5e685e50b6a1324154913d08c611b4a9a8bcd03b6150c15485e5099226f413a85b51caa05d42a589c520ea063423185650eaa04d40f183a5117a185490a83e32bea3514646866d17ba394402c8e0912a255b466c90b509ba21f40a1454b979a17942da84c9055254d42a591c9065a078c748454b937a132490a8d45042a4ac44448ed103c652022a1ca9d0a561f744ae81f50ada2f342a195d51caa102c20983f30a7642622a1c52b04aa14ce5e6856d12ba2654299914d129a3cb43ee91790a773cb44ae856d10a2132c1f985a908f63022299c55508161562295c95d03ea15b45e6953527b23cb433280f50ad20fcc9308a9d04aa1502291c4e315b1146e27181448a27138c41e450ba67a138c15c43db854a0f0c1ed8503989a10aa27dc22d2b010d4e44a835289d725742b6840b07e6104c55843a3a63a0e8a0c1c1832279088e21a822289e7197417940b394fa0f8a04dc2d320210e6e16c839b266a27944568d8d0135096e5ca80cc83a733340494233882651c20f9c0ad03e505ee4b681f502f5082e73e80aa82874234179438387061a6211dc5510ea20d9411d40db898a036a1b5c27d06d50d2e13e834a84a7076c12942ab843a0aaa06dcadd01b5134e9ea84d289c712e4271814326e1138e48484e284f743d46de827a8447154402c931889c7138c0a184b90eca4f74111924502560634068868d04ba1c945ca939903ea2354105823d021a10aa111c4e3028612e43b28afd214204ac0c644e3828612e457e80ad031a4f74271924501a20974115872489c7050c25c8afd015a06341328b550bea076c60a89e127ba03443468365163a28f4516852d09c63cb4ade8d7504462f420a1c143046648b4115875d03a6136c4e241d3a7ba49f412e8c6904d108ce34a88650afa291428684c5001a4f745168233220a074c4e2841d255a096a119c355093a531464e874d11da21d20a1c14304661a549ee84db1ad1050e000823289b74ab40f9433388062f92119c57d04660ccc34684db0d2a050c20e859d086a02ca0a1c6950fba050c550433386661a54279841d20ea167421a93dd1b0a13ac65c44f38d2a1f7425e8aa089d73cb423843338406511226dd445255a105409542338466136c74487dd27ba09742be833319da425477a8b95273249f421a805d1bca23544c0808b168a47b226dc2330afa4e92271c36518fa16f412e927d27ba2364574868105264e22119d3dd0b8208cc3ee84e2846708cc93e81db27ba136c5168e8918fa466427192e889b73a2426d84e38d2a373226dc25d24fa4f74088869504560c52119d27d15ea076c9ee8ef5046610d44c08f2d0c0a14d41ea882d04ba25c46a8934d04572e5411542339dea49f49ee839122fa0d5403e85b125624414ac884350a42) (q (ReplayFast.packedGroup 6 0xcf4532915d16920c6cae445bb879616ea0adc49b0ba116ee0d0883d0b7628d460e89d5121a1cb488281e12b224be4ae68e9d230206e48c6911502b610f4a5a876d130a4dd41948b3d1e6a0a8a0adc145242a46d49d6836d255a0f6a025cda51132012a2ddc3bd0796068441e84db16210f2e1fa82ad032a20f44d68a6d0d1a28d41768c1d02964df40bd83bd07964eb490a8d452b9a08542d881e11ca24414aa0815911121c248c081b9231a0b645a482bb06262b042b59418879753f495683ca8187170c1de80c32a6a2952061c5c3077a095406184c1257a170c1de87cd13fa38342ea8d45191a08543c285b11ca22cc402c8f21015a16ec3e093412922027486282c50db230b465487bd0caa28e49b689bd0e6255f45d69285029a2e9482e815b16da0f7421d8bbd23d20b6498882f30eea0a744be809309c230f426691bd05763ae22ddc0ad257a1754ae691051a8a16c406184c10b860ef453485bb015a1f34a528423104116ee05680c30982170c1de83dd02120dcc96c90c5294a25340ad84e8818702b42e183bd0cca3a6445c85c39212170c44844738fba0f0a2e5c5cd253a11921e5c5990c6a02ac1e58c0c87a7170c1e9947d190254d41de40639dfa018a1e9c3d30afa4af4a9a82c0808746b489889b51d5a010c20643d38fba0f4c3e685cb0846154a2e5d1ad0b9626d48988795165a11cca9a83bd27ba47741ee827504ba1a241ea8d190032170a1e9d1ad07a6030c2dd84d920ca2a343dc45bb87a61a543da9535077a172c89893dd04ea1f3416285bb07b63c121e9d1ad0b9626d48988795165a11cc8ee83dd04ea54d498245cba35a172c3ca915107ba54d41de87cd0fba160421183d313b1172e4de9535077a172c2398dd88b9754d41de93dd235a0e9423682451e0a40342f2861504ea16ec2e1c6950f6916ee21a8019092248d22d9c3a529d908ee1b2823b23410daead6837281371e242fc936d051644d455a8e4d013515ae2b5838d01aa0acc24d89588ad732d49c693cd0935010e0728edc89970874265427b8bba09ea245c51b0915026e262809a896709f4259416382c649222d1c5a313a9166e1ad95c1206a32f43de859b153a31022cdc533153a0df2259c8dd096516ae27195648a37146caa640538a5609620e9c70d152a074a231c5b52baa118a25dc6bd042a3c8425d44f38976285418d9139102a4d9436a84f2897706d42ba84ba8b4729b4155934481e7265407985e4897734d435e87890a22573464688dd2a8201646ce84bb0bf105ae60a8553031a1af4ae69105255230542a9818d0d7a57348828709042a3c8444480d91a8a16c42898b1d21da0b5407e887d284217b49a29159067a45744ea936d157a2dd417a921d0dba0acc15184b087c70d141e140f381a64964079959d07c616740b595f50d7a01348488c8d00b226f412a893882d71af404080f3048a28f4438816b137a1af410a8f2126da573488285a3147a03cc81845a3a95a091489684630b4648742c945a3863a511451e80f30b460f8c029913d0aca2534a58903d2a5a4534a4e92b5077636820b5c9bd01e656741f18dd1147a1af4ae69541220a35142d88db5048a014c89e89c5056a15d45868b9d281a1d542b2912d08c60c7480a94b1229a09547968ac52bda41d41e485112b524b345de941d0e6a160c27843e389722a7441e44cb867a45741a9804481e709144de80f308c6132c0fe9165281a21e407984cb22ca091423181fd281a0c742898053137a44f46e8835d2a7a15943aa894d207a54b44ee808b07c605ac23a40f381e616ac2b240f38a2603cc06485130aaa014c4ba81f5141a166c8a689888b57144c2aa80530b5645944ba81f5141a010c8a68b388b5726f435e8dd11a8a323410a804d0b62016479090910b564db483a8a150a262a742ce8053147a3d14a3691d51b6a09144de913d21da15ac4a6903d0dfa10d48ca955d0f7a022c2a6805d072a10b4afa840906d516ae12a85128b3707cc289456ba2ca44f4a228b0d173a15d43aa856506620d141e945a3a2ca091402989bd223a09342d180510aca15aca08883d0132166c8569031088a4bb482e456b8ad645922d1c24500a60e122cdd16d153a0d848a645938ae620f4079c25520e915ce25c80d38ad645940c680d30ae65494079883d0b26058c2a98c15288a28d49ee827504424d144de890d0e5a3c740f0959128aa05b474e808502924a742cd80628ae706342b990752bea154c07995208b3705f42314593831a15cc83a824b0aa5162e1d583c314fa0eea025c6a5055515ae0c6804b0ad5160e0f6865508d5012e0c6857320ea0d8c2a940f3aa6a06321bdd37906f515ee36a83528ac70eec5f245738afa0632069c59d2a6a20f40b186908ab70b2493084cb0ab5058e3ee816301a61674a9a8a5882c7058c3ee95f52b3a15cc2b191310af603cc94e857d20ea158cace9131137a012c512457b8ac657d489889bd296a1d542be80248ae701042b1c5630ad754d441e4563810607a458e85130ca1156e0c484628aa756740b1d5350a2503ce2368a0d08c5012e025857d20e9012ea9a883d09c656749ee9469235a012c5c4883d0fba034c550404b969a1d5430a89bd2a6a43a2261cd35296a130c44e86352a1a2ef43de92f5141204e2261c4c301e6012a029cead1c8a0914231430b8616) (ReplayFast.packedGroup 6 0x3bc42a69365067a20b434681ab2aca0fd49e685da85d750740e18d952b9a44146a285b105da225417590dd0d1620542bd87808d17070ca0e82ed112a0b2c1e082db1b2a57348828d45256216c433980f3183a1a2c24181a3105a5414880815506251a2e44a941d03863654ae69105183a0bb4235934513aa45748de835283870c0c5108d951a8a16c467482e3886a2d54a4643039b2a5734aa0867301e640046ca95cd2a8219cc0798d350cfa56a4a0e8bbd1a8a2f041768db5087a0c0c3de88bd0caa07b446a8be505c652b4aca81c30b06178c45041c3828a2f94215836d11aa03cc51e927d08f238641c482b51a2a0774610814517ca10ac62c43039b2a5734aa0867301e634d433e8d450b620bb41818ef109065322181c67301e634d46ca8c8d00b254744e0871d087a5734aa0867d177a44146a285b1183a05141768a3d06060db41e185e32aca10648829415269250b44ea833d131a29b40e143038ce603cc6ca95cd2a8256a4146843d1a6a323402c951d1dfa216441a89c1220a35145e085b11cc2365464680590ce603cc4e0851d2b9a5504ad4828d087a34d4a8e8efd10b220d438e8d4503c2307417682d906065594341c5e30435122e7968c611eba122a339cd951a8a4ac4339800b266219cc84e828d00164d6233dc9f90c9a37740458845103a184a339c1f502521264ab28db10d1a09742f18102834734a47788bb92a0a09b40aa81a289774eb428585f48b2712ec2c944a38946164a0c9c1930b250fee1fd859284a7094c2c9466b8952164a331d5110b25074e0e9859288f711ec2c9416b82d6164a281c5030b25016e02d85928a27144c2c9436b86d6164a061c0c30b2501ae035859286e70dcc2c943db87b6164a105c20b0b2505ee0bd859289b7136c2c9412b8256164a22dc45b0b2502ee05d8592835706ac2c9421b8436164a32dc0610b25080e101859283d707ac2c9419b8336164a0e5c1cb0b2510ce21985928847108c2c9414b8296164a005c00b0b25046e08d8592826704cc2c941038206164a055c0ab0b250fae1f585928147028c2c940eb81d6164a329c2a50b2500ce01985928c9730c42c9464380ea164a31dd5ad0b2518ce1f285928c572bb42c94623a86a164a30dcc0d0b25184e1e285928c1715142c94603989a164a2fdccd50b2517ce03685928007000c2c945eba34a164a2f1c0ad0b25036e01685928167543405988d48137026c28841bb88564502279cbbd29fa01242c944bba9fa38740714463a55a164a251d2ad0865126ea7e85928a970f5402c850505f2152a009c1db0be2038424d80128a9734d40ed901d1b8a36742a5951c8227104c2058112836706cc2c9448398fa16f40d143fb87f6120c1f543e3a7ba49f40ed83e32b41068e0ed844d034515ee0ed88150af64d92041d56501064df21f1ce01024649f41b29345152201a448684112ba20b6a1e9c3d32189094e736836a8a27030ca3e457394fa10ac1dd826082e705cc2c9409b8d7a5734aa095a9283a08547908c8d00b234d490e8789211206d44a0809b0b11172e3ca85ca81e7170c1de423b9be2227408c823a8af73d942bd4163880618f40458ee887370aec1cd455b883a164a1d9c3b30b25174e2c980ad086505ae0a2816a80b7107431a841d00b505ae056841d08d2016e055842a8a072354281950c83a702b40a283eb07ca28c4ad6802d015a05143de81d309b615f431a80c3133a2274a56869500da10f4a468c5d00b5074e1d9854503a62b222a9c7351a2a10ea2c9c5930aa5176e0a194088b27164ca2285db02d641d42e9818d0ab656740b180f304ea15ca2c9c5d3031a164c15a913d0a261594129959d1a6a24645de83e284a7174c0c682530bb61ec2289c5d3031a164c97845738ae63642129c5d3031a176c21085d3031a164c2ed88e521da2714129883d0a264854836959d191a220468c80590aca3c7413a84a32241094e2e9818d0b26176c90a8d45191a16c40f0805904a609d40ba84630aca22f48da84810f1210b4ace8875079a00ec37842539e3a176a0b1c1630bb5156e2ed8513179a156a0b5c5db0ba6063425c883d1caa2f3407945db8bb6154e2a995f48bb7174c4dc91650bb641d40b5959d04a6174c0c68d952b9a550469a867d1b3a507410a8f21220a35142d884bb283a550488285d3031a27145f893490aea0cf44ea858317b112ee2e9818d138a12ec7868f710ba606344e284bb142a43b416c831309e5094eace91650ba606342ed90751b2a5734aa08d350cfa3674a0e8c8d00b2480458e82151e4244146a285b121da271451c8253037653c2129c5d3031a365464680591a6a5734aa0867d1b3a50744e285832042480410a8889220a35142d890ed03764d145d6832122ba2af436e816504a627520ddc3cb268905ae2ed907502d6174c0c685db20ea44f415a8a352b720d142b283c324a1176e4b2859281a74fd41a544b39a6a56a4259867c86770cec24443039baa0c0a2a9c55301a62b822a9c553031a4854ae693c10aa656740c68513242a573410a88890bb64594a18957d0af206ec8ce9119220a1c240269091191a2c7487689c521aa293463c902d26ba022488682d90556082449080db1dc106ee21a8a9d0b39176e2a9818d2b3a4854ae691050a2607cc2ed828d037633022edc55303a1174e6da80d28797)))) (q (q (ReplayFast.packedGroup 6 0x18ec2f1800b80164b942fd400b8c76178ca7a45abaa6a491210dc1d30bc61af4ae6821b077a156c09941e383c6267210dc5e30436074a0f1c5e312ca078a159cabd16ea0374159403b86c6170a101c20309c600ec2dd85aa807700ec00581f50316080c01d855b242a3514ae685b11ca2441406c94a1025609545f2889d268a00cc8ae89d511f2281432a81ed18a2076c1a982ca8257062c10192152b9a44146a285b103ea1ef4019d345067a153421a89d5153a50e20c5c18b040600eca9a855b0eca2bf451a8033025605ec69c800b03ea257453a897510a22754392890d016a078499e8e9d0c9a3cb433d4033807654d419682032a6a2bf451a817b1a724d5439281f5006505ee346817b1991062e0c584330ada0b2411981130b0a57540fa95350406265442089bd04aa18620c5c4330ada0b2411981130b0a57540fa82032a6a2e244de8555229a210479681c115fa1c94a5e832d26aa2f740508435031508ce219856d03ea0b24101953504662e249308b4d10a2124c5d04233886615b416482030466498420584130aba0d0a119c4330ada07d416482032a6a575442884931552110411944338076002a33dc9f916d219ea01dc203007616ac271843304564eb201dc44314e24854ae680d9220a3514958803b067647c4059811312ba096a059d2151a8a4ac48f895cd01b2441401d856d04b742746bc44438342008ea9a8afc8077080c01d8023242a5734882833b08862aa44ae825b27d1110e53880228077008c90a8d45256215b41e6803b213a2d62011c33b004607cc221907d0f4226a4780833b0849110e011876504aa17d40f9844301664cf2221c02303e62bf419d8cb1016a3754392832d00761982011c4e30046110a059ce1901650cee0d08203067616ac57e869524d10cee90a95cd01b2080c19d93a516aa1d8219dcdb5040638646a285b10b5657548ea833b0a422a746e6433b882a1ef445e81ad01662354a869555172a06742018340840707cc27180230867138c33942b38dba0aca181c3b306061f22221c5bb2ac9078e4ce81e311aa074c4ce8145088610cc21e85d52b9a55045de855b27e1110e0e9899d03c623545aa818483c7074c0a2859b09aa078c1d982cd0885078e81a836d139a074c3de814503c61a34339937d0406036c2198633055a10f41ae86bd1ba24b446a295cd137a57942d88b31220a20d44168a31080619c2101c1d30b22078a221c2ad03a625a20f1c1d303c627340a284432321078e4e681e306e5074e0e98203077a4eb419d800283a7074c44e93ad0d2a52120e9d3ad0d2a523421a81d3055a118c011937d028a4e641bd83ab1949000e0e982ad275a118c011937d0d2a52340a2843d0b160db421a80030cd64e641bd88a88cd710d40a2889d295a10ac74041d3a75a1a54a468c8503a6182c0a283b304060ef49d6846300464df434a948d183a19ac28183eb087a20d4a9e853a8237046ca7a466b977a0ef40a284d5011638120e9d3ad03a6072a19dc695067652320e9d3ad03a620d410183bd00464df40a2866b094611cc250466ba75a008c9be81d3106a54f410183bd0d2a523460e853b0879080e9d68463028a080c335816b0ab6074c31a80a3199a4304049453b97ba579496e8e851c52185456695751d9a2b745e091052a8214ec312433ba96a0cea011d3ad00464eb42318695291a08ec4b282b5147a020c2318695291a24f423d91ad183a051417684db077a130c69a8003087a0ab41ed86530a0601ac1b689610f7a070c021868d03a617cc2d98835177a0ecc0658d5915b219b45da809500f633f4145827304f61b54015810a80f70d4403d849d067a01ca23dc47b25ca3db41628695291a47842f5447b8efa46b423194f50d1a11ec34a8641291917ae2f585fa816702cc2a183c288c7118ca3041c381ca475476e84c887f7178c1fd45c389c6170a065c9851ea2032a1a9c35304920b0a181ced90765190e321861280f710d403d83508467102c1f982328457065434a948d04560ab493e82b5090a01748dc446388c60d9418188c908c50c0e23183650d2a4882079c29d0af519ce33980f3183a0bb46ca8d4525620c0c51081c30f7a0b8c5b2848b0712104409d84f306660a6c158433389160b8c10044f39b6a0ad42798f6082773cb40a284b5069a0db47ae880105ba04ec98481b107760cca14dc29b05860ff46a68bd51c7a0b2a245c2e31e5a3654ae69541220a19cc079848b177a126c0948d490cfa55940e285e3105a1a3408d809c8917070c3de8303144236546a28e5111aa2f942f19565091610f45aa883889170c0c51081c30f7a23542f1956517ca227417188ed1b2a351472888e5091648d4331908085c7070c3de8d952b9a44146a28e5103c216c460e82e3177a237446a8be5113a120c022833d24fa3d942f195650e0206a491a8d0d1cea047414984008907070c3de82e3177a235446e8d952b9a441433980f305da0fb424185e32aca49c4888846a89073654ae691051a8a16c422684832a0a0554265882c85c70c0c5108d952b9a55046a285b10ce603cc33e842d05c601120e1c1c3060628846ca95cd2a8235142d8867301e619f421682ea83870c0c5108d952b9a55046a285b10ce603cc0e1912905d70b8c2a641c383862ef41818a211b2a57348828d450b6230740a2941d05d6) (ReplayFast.packedGroup 6 0x1c9451e8bbd0a5a576419685e91afa2a94966873522821eb40b143f384864eb401d85f48647090c93c44438486170c9d6424384860f8c2214243953a090a0f1cb550485102e1a6826d0575090e12182648ac7102c2b1430388160c0a1edc40b07b506ee20581ba82c7102c0b14573881615ca2a9c40b0aa5162e205858a8957102c25544538816114a21dc40b087510ae205842a82e7102c0b9408b8816022a339c2550ce612e412a937d235225940f1814b2ac9134e2ea804d212208544448d451ca236d45ee8ec5150a1c84456893509a5048e091832283f707ec272440baa8a3594a3a837283f707ec9be44138826102c1f98372851734d449e828b2a3a34142fc88e909d50e0e0b4838314b907ee1f190588ce712e4339444b8d2a0f8c6e6437386e6432425c844a86e70dcc4d081fb0d822c7411141fb889607ec08d8373134214ac5589381242a085444495cd220a35147288a35147a05643849181104a35848729235278a168a0fdc1fb06e61ce20fdc1fb153a3ac20fdc1fb089624420fdc3731342112c90a87912b9a55040fd83731342046c12a81f90caa0fd4259444ba1b2112c86c869513e107ee1b9959882371ee408d81fb0a4626843dc84e30295148e0fd821a8607126c181415ba2aa056a1c1c4c5070507ee0fd950907a21ee41e48523235254d48e441fb8f72080c36085c306e626840fd87650342060a0fdc1fb2992052a1b9c21b07c60fa208dc2030d810f8e6da83e30b86046a1f1cdb507c6046ea9a81d287c7242434a886507c6086e10d811b06e6036c25d8695062a1a3434483d51a320ad432d85e303b615f4a6a84fb17ea0f6c12581a48977086c25c83730eca1a34344872d2b2212ec2e983fb2af112ee10d84b90bc60dcc06d87250eca1a3458e81db0bea12ec1ed94bd0497170c69a86890a0a40741ea80591a324f743348be920c2092c67a80d30a95046e484821a86e70dcc24d811b0506146c8b486030ab6030c24d8bbd04364f7408190f88a37146c301811b06e6182c2f1821b056a140c25c818a8a071a5432d808b0a06349401d89f48317062c92242838bc6086c15a8283084614cc1be86951bf10a0e10d851b0c06046c1b9855b0186126c5de85e329c1146e301811b06e6156c061849b177a086c2f188e50a360a0c21183eb2a910a0e1b986030ab6030c24d8bbd04360a0c1b1860085070dcc2ad80c30236180c472851b0c162ef42f1821b03b656349168a61292a022ca86889d0972491434a828310a9180e2be821b0972086c58e811b0a5a0dcc301860b0bc61d941ad81ab080602a4a7a85fb2ac106ae2f1950c8237086c08d85e303560ecc25c8765065a0f6c30843b38356086c58e811b06e6178c25c8765267a12ec19683b3168a135422d85fb0c2a543416e86488357046c10d85e30356086c58e84b90eca0fec25d41ab884637e208dc5e3235a046a1b9c5e306e60ed40d583db0c75040e10d8f10835706ac10d85e3020606cc06193d08c7706ac0d9821b00672c7425c84ba83570dcc1da81aa83171d94305808b031600cc196418b8ab6295424d87250bea2ef410d8af880671d942f183ea8437086c12a821b2a6a00cc0c5821b0bc61d942fa863b1b9203ec30d81332aea0f2c99e921d03264db4061957d00b652f21e5c03301f61d941e5461b8eca02f42f181db177a156c24d860b0766030c392866d1a6a19f40c995e1165242f499e8f3d298a36945328b99011627744608d5911321bf4179821881f7062c01985f5065a03ec5de855b0186562207dc033065a062c72c80330316178c07d861b246118ee01987650316086c2f1863b04a607cc061855b04160dac0758093247107ce31d80330316086c2f181f301d60d2499e819383264a920f9cd350c76178c5de849b01f10f2e2f184228137365464680591a8a16c40ed809b280a0f2a129c60b04a503ee06d849b06e5196e299837c8317086c0c5865b01f6178ca3a84b503e62f34061866520ca09ac13a81750b6a3954aea840b0096235431a87bd113a0b143c4830126a22a74a6a40fb8bc651d425a81f3179a030c332906504d609d40ba85b51caa5754205804b049a54d4196933d0bea22f407d8f590ca602ac04940fba97a2f7476280fb12a1012ea9a8bbd0766012c99e85f5117a2a24a5e841b0a11012e90a95cd042a441406c8889058a1444025465b831651d410d9535248a196c0958bbd0ab6182c061835b116104ae10d9535248a178c095465baa6a49142f184b528ea196c42a82c30d5a1af46a28e51113a178c21a8d0d18ba17ca161d22d03b62ef42ad849b0766030c5f6866d0a2256342e989f50d7a0894ae691bd178a5504161866916120b2a32dd53528ea339432d83b30a2a098a32dc5e311a9098e9228bbd0ab60ecc06185112b1a174c49a82628317086c0c5865b0b56086c0c5865b0bc61b043198103018616b40f58bbd0a2256342e980bb13e907ae2f1821b0316196c3608633033607aa32dc5e3179a196c029864b03f1014e5e685e30cb6014c329953521b20ad472a85d30b36054c2998b008c972f342f1865b2a6a43640f980c300a61af46a295cd0b6244140cc88d50f7a46143258f488317086c2f1863b03162f34005404b948a4d14412804a8317086c0c58f4d248a00ce0198683018500ce2f1855b0257485409995cc8317)) (q (ReplayFast.packedGroup 6 0xf6c58e81c917ca3064215895508aa3454309868d0c56482413a82db1df1184e1fc86128a1703cc28582d283c703cc1218afc81e712e4169430386061ef4079808a85a70b4c21e81e32a6a52f2169c2d30b7654d41e981e305a60ad404d82ab02ea018c2e5872519924d54888832d121a0c0c2d887bd05f62a7431145cb82ea018c1ed8a35017a076c51e85cb244a51b436284130d1a29b40ea86430f7a022c14e857b0f8a007488281590b462bc2321c49b17ca10ac16d8d150c8650a2209d46d093628d44ea8121121a1cb40f08e512b223a742a4924128aa3cb416d8be5011636a4151c1db18e248d415185708b9705d40a483390b96104a031ca35056a4e8405e806302b621a2031ca35271a4d848669395220a5644a2a918d268a4b842d1415b8d1a052424d83db146a02f460a8f2d279a0b6c5f2808b23824894a3686c50b463cf424e945502b635741a8859500c5168e88281590b450aae0f182d307a628d460a82b5267a0aac6ea832d1b321a3466494ad01362d344b2849b03924104318849b04610aae8da8a3525024e344029361278a43341869395220a30e4ac890e128aa0cf48c682aa87a7026c51e81e304060f4a0f1c2d30baa5734882911103c61754ae682d301b252840ed809b147a0bca0f1c5d5042a2224ae6910503b62864169c2d303c6090c01141e38486026c0f18d35188a076c51e85d52b9a3234882954100b20a0414586b10e120b447b4831a8517090c04d81e30502175464680591a8a39442d88d35188a076c45e8f09227214f428e828b117a280416c94cd112a14a405c821a8517175410a8889191a01642a895cd01b235142d888bd0f12147429e9139127a1724a2c828b05b21b542a688151a5a102c1ac409b813600ec58e81fb20da160c92286951e61160e25c809a807700ec04dc09b1b6a160c0e9937d029655922c1d5350137090c04d8afd0296491204dc09b242a573488282430b06344490a95cd220a351472881e10486139491681cd198a156c1958f712602084c38480128427485410a888904861a12009cb4905b235c400994dd08aa19e42a4821286574854ae680d91a8a07842d891b5117a1204380857b1a81156e2ad92151a8a16c412184e5039a27d419594950b2612ac0768172865722f40bc832a8b07026c90a95cd220a090c688809b039a48b412184e5218a3314179d2152b9a05641798d35191a0164aa091050a223da42c184188137485404d855b2b9a556402e409b8296485410a8f212b9a55048828243188a144c69a81591ed2026c9a242f39b2a35142d88931117a323402c91b5288219740b0851d0a7a120436a82bd2b9a0564a2c82f28c5718ac1b942ab82b64b5215dcafd0ce64e922c5c58b2489188ea9a826487370e6c0a18a350baa01348488d451ca25734311822902022a149e2889505960de450e933505760aac7604623a51a4fb4165414387e253745d8956902850f4e1e98a5487371af40269091191a01646a281e10b6246d445e893102c212043b8851d0e0238449e2871d0daa0e6a17dc435146a02f42a6833d0daa06a448683d503c239442a882e10a0248d49aa901905f50c0e5a681c906064622195cd95191a01646a281e10b6246d445e893102c21c04a208e11278a225429e832a86e7188c1b9421b881615ea121c2430435190e12186428607090c18143db84860f6a311c2430c45126e121849a8c57090c31545138486144a2c1c2430b05072e12181ca8297090c0a54173848605ca2adc2430ab5184e12186128b27090c2c942d38486086cab2438b83b62d249dc838b17aa38f4169438ba6ca205444a838a806700cc916458b8ce65632159c2151112573488283a10e123484a169335056617120f1c20328f9110e10183bc8067080c7064243a352090c019844303c6112e484844a8067000412185ba8887074cab243e387c648f21f9c20314a9078e0f18243275a170c93e83f3248a38e43928443060a17d4019858b0eb2347412193ad060a170c93e83f3248a38e4392858b1aaa19d41d183390ae6114c4d843a384864eb42e1927d07e6491471c87250b16489453a897505b60e8c13284350b421ef435485628747090c61242db885605422b9c3f3248a090c9d685c324fa38e439283390ae6114c0a4831924fa0fcc9228243275a4f74838945d017a38042e18e390e4a052413a82db0746185409183931609048e93e83f3248a090c9d693dd20e2517405e8e010b8638e4392814904ea0b6c1d1890085b7170c9ee927d1d4a327444a917d0b624ac440a94890f7a07b45f282db177a048a229d53108a64722221d4bd07e649141018f2888a7173422943f398522ef412193ad07e6110c97e872502c606ec071933d168a0c8c275cb5504c9038e2928b55077106ee63a933d206a038c0dd416382c652f4abe8243275a30a4221871507e62594a2e84eb07064cf2275c4eb060a30a422192fd0e4a0fcc5de8a3d048640d48fc843b14a221b42a9928882c70c146148bbd07e6110c97e872509d609d412193ad18ea4cf48fc843ba06a1ab421d816326122b547728ab90aa513aea5e957d04864eb461484430e2a0fcc4b2945d09d64cf463a8383968a500403c8f55123a34644189091030204b444a845d06960e0a275d4bd04864eb48528243275a09d41f99035060a52f4614844325fa) (q (ReplayFast.packedGroup 4 0x26e16982430136080c51e81db148a4af42fa8a350baa3514ae682150b62078488280d92a8205644448709230220945a4856b054619648728d6100120e2c0ea830a8717090c8da838a85470b4c2fa8243146a175410a8889104a35140f085491ca212e4a8c84392ae20a8a04dc09b0afa026c33982430b86162a04dc2d30486563404d814b0d2a2182121c2d30486110c2be82ba80370b4c00d458b85a6052c2c5409b85a6563404d94d488870b4c12193a4813732040a545c3963a13aea7484ea86170b4ca5a8b712652389415e830a85a70b4c88485c301364424169409b8136110c225953507e5112e225809b147a0b4c2ea8c8d00b200cc10a88892b9a03648828d4503c2076c472851304061ed41958a352302134c4f488250a924cd424c81430f820accaa84143813628f4169832b028617546a281e1146a1524646805907360b2c0a045138136080c289444ba70a0b4e169844b03c61a540d28c8107c5078e225958505a5112e22582d303c60ad434a8c8101821a34a1c849b0395112e0f1844b05a5078e0f182b501e602f4169809b20da142c1ed8725199202c44868de9258216c40f0832d04ea1c0418143db83c60b4c07993dd0136142c1018a5520da02f41ed87bd01160a740608a3514da4a842bd845d0c1a168c3e243db8936) (ReplayFast.packedGroup 0 0x4dc09b0afa0b4c04d869504861a8400d409b8486026c33984eb04aa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem okPos : (runProg 6 (evenMask 217) (sPos,get4 sPos 0) pPos).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b

theorem readAllFits {f : Nat → Bool} {s : Store4} {a : List (Nat × Nat)}
    (valid : Good4 f s) (ok : fits4 s a = true) {d : Nat}
    (hd : Sat f (mkLits 64 d)) : ∀ i, Sat f (mkLits 64 ((a.getD i (0,d)).2)) := by
  induction a with
  | nil => intro i; exact hd
  | cons p tl ih =>
    rcases p with ⟨j,w⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    intro i
    cases i with
    | zero =>
      change Sat f (mkLits 64 w)
      rw [← ok.1]
      exact valid j
    | succ i => exact ih ok.2 i

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  intro h20 h27 h28 h32 h36 h42 h44 h46 h50 h52 h58 h59 h64 h80 h96 h106 h114 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u34 := (R u50 (R u42 (R u36 Z1726 36) 42) 50)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have sharedGood : Claims4 f sShared := ⟨⟨⟨⟨⟨⟨Z1569,Z4164,Z141,Z141⟩,⟨(R u1 Z100 1),Z2678,Z141,Z141⟩,⟨Z3958,(R u21 (R u1 Z836 1) 21),Z141,Z141⟩,Z141⟩,⟨⟨Z3778,(R (R Z2619 u52 52) u59 59),Z141,Z141⟩,⟨(R Z2059 u100 100),Z3566,Z141,Z141⟩,⟨Z2051,Z3323,Z141,Z141⟩,Z141⟩,⟨⟨Z3939,(R Z404 u80 80),Z141,Z141⟩,⟨Z3645,(R u57 Z2926 57),Z141,Z141⟩,⟨Z3652,Z3997,Z141,Z141⟩,Z141⟩,⟨⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z403 u80 80),Z141,Z141⟩,⟨(R Z587 u44 44),(R u101 Z1933 101),Z141,Z141⟩,⟨Z1520,Z3473,Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨Z4160,Z346,Z141,Z141⟩,⟨Z4138,Z3424,Z141,Z141⟩,⟨(R Z2376 u106 106),(R (R Z2460 u44 44) u64 64),Z141,Z141⟩,Z141⟩,⟨⟨Z3923,(R u1 Z104 1),Z141,Z141⟩,⟨(R u57 Z1245 57),Z3525,Z141,Z141⟩,⟨(R u101 Z1986 101),(R u101 Z1896 101),Z141,Z141⟩,Z141⟩,⟨⟨(R u27 Z956 27),Z3665,Z141,Z141⟩,⟨Z4139,Z141,Z141,Z141⟩,⟨Z293,Z3670,Z141,Z141⟩,Z141⟩,⟨⟨Z3334,Z551,Z141,Z141⟩,⟨(R (R Z2618 u52 52) u59 59),Z3522,Z141,Z141⟩,⟨(R u37 (R u21 Z2716 21) 37),Z3399,Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨Z671,Z1218,Z141,Z141⟩,⟨Z3882,Z2045,Z141,Z141⟩,⟨(R u36 Z2030 36),Z3998,Z141,Z141⟩,Z141⟩,⟨⟨(R u85 Z1112 85),Z3780,Z141,Z141⟩,⟨(R u65 Z116 65),(R (R Z1444 u84 84) u91 91),Z141,Z141⟩,⟨(R u27 Z531 27),(R (R (R (R u42 (R Z2138 u34 34) 42) u44 44) u46 46) u58 58),Z141,Z141⟩,Z141⟩,⟨⟨(R u96 Z1537 96),Z749,Z141,Z141⟩,⟨Z3864,Z3896,Z141,Z141⟩,⟨(R Z719 u80 80),(R u65 Z31 65),Z141,Z141⟩,Z141⟩,⟨⟨Z3956,(R u57 Z2924 57),Z141,Z141⟩,⟨(R (R Z1310 u28 28) u58 58),(R u20 Z894 20),Z141,Z141⟩,⟨(R u27 (R u20 Z944 20) 27),Z3885,Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨(R (R (R Z3184 u46 46) u58 58) u64 64),Z3735,Z141,Z141⟩,⟨Z3899,Z2408,Z141,Z141⟩,⟨Z3976,(R u57 Z3118 57),Z141,Z141⟩,Z141⟩,⟨⟨(R Z616 u80 80),Z4151,Z141,Z141⟩,⟨(R u57 (R u42 Z2070 42) 57),(R u101 Z1935 101),Z141,Z141⟩,⟨Z3897,Z547,Z141,Z141⟩,Z141⟩,⟨⟨Z4136,(R u101 Z1889 101),Z141,Z141⟩,⟨Z3428,Z2859,Z141,Z141⟩,⟨Z373,Z3331,Z141,Z141⟩,Z141⟩,⟨⟨(R u65 Z23 65),(R u65 Z64 65),Z141,Z141⟩,⟨Z3931,(R u101 Z1934 101),Z141,Z141⟩,Z3948,Z141⟩⟩⟩,⟨⟨⟨⟨(R u36 Z159 36),Z3551,Z141,Z141⟩,⟨(R u36 (R u20 Z157 20) 36),(R (R Z191 u84 84) u100 100),Z141,Z141⟩,⟨(R Z323 u5 5),Z2053,Z141,Z141⟩,Z141⟩,⟨⟨Z3211,Z3989,Z141,Z141⟩,⟨Z386,Z4041,Z141,Z141⟩,⟨(R u50 (R u20 Z898 20) 50),Z1506,Z141,Z141⟩,Z141⟩,⟨⟨(R u96 Z1529 96),Z683,Z141,Z141⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z3964,Z141,Z141⟩,⟨(R u65 Z22 65),Z3930,Z141,Z141⟩,Z141⟩,⟨⟨Z4012,Z731,Z141,Z141⟩,⟨Z1180,(R u57 (R u27 Z1251 27) 57),Z141,Z141⟩,⟨Z3927,(R u65 Z443 65),Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨(R (R Z2885 u52 52) u64 64),(R u57 Z3111 57),Z141,Z141⟩,⟨Z488,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z141,Z141⟩,⟨Z3784,(R (R Z2484 u80 80) u128 128),Z141,Z141⟩,Z141⟩,⟨⟨Z3569,Z3318,Z141,Z141⟩,⟨(R u85 Z1106 85),Z2031,Z141,Z141⟩,⟨(R u37 (R u21 Z2720 21) 37),Z3333,Z141,Z141⟩,Z141⟩,⟨⟨Z3916,(R u57 Z3112 57),Z141,Z141⟩,⟨Z3883,Z2829,Z141,Z141⟩,⟨Z2046,(R Z1521 u32 32),Z141,Z141⟩,Z141⟩,⟨⟨Z3341,(R Z298 u69 69),Z141,Z141⟩,⟨Z3661,Z3325,Z141,Z141⟩,⟨Z3944,Z621,Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨(R u36 Z1774 36),(R u101 (R u85 Z2742 85) 101),Z141,Z141⟩,⟨Z3335,(R Z405 u80 80),Z141,Z141⟩,⟨Z3823,(R u57 Z3117 57),Z141,Z141⟩,Z141⟩,⟨⟨Z2753,Z543,Z141,Z141⟩,⟨(R u21 Z1078 21),(R u20 Z1195 20),Z141,Z141⟩,⟨Z4045,Z3658,Z141,Z141⟩,Z141⟩,⟨⟨(R Z510 u106 106),Z3858,Z141,Z141⟩,⟨Z4126,Z379,Z141,Z141⟩,⟨(R u57 Z2076 57),Z4093,Z141,Z141⟩,Z141⟩,⟨⟨Z459,Z3327,Z141,Z141⟩,⟨(R (R u27 Z1367 27) u59 59),Z287,Z141,Z141⟩,⟨(R u65 Z32 65),(R u85 Z1487 85),Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨Z3715,Z480,Z141,Z141⟩,⟨(R u37 Z1970 37),Z3432,Z141,Z141⟩,⟨Z795,Z1544,Z141,Z141⟩,Z141⟩,⟨⟨(R u37 (R u21 Z2719 21) 37),(R (R (R u20 Z1011 20) u28 28) u52 52),Z141,Z141⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z3388,Z141,Z141⟩,⟨Z369,(R u85 Z1475 85),Z141,Z141⟩,Z141⟩,⟨⟨Z300,Z2390,Z141,Z141⟩,⟨Z4047,(R u37 Z1959 37),Z141,Z141⟩,⟨Z2768,(R (R Z590 u28 28) u44 44),Z141,Z141⟩,Z141⟩,⟨⟨(R (R Z3183 u46 46) u58 58),Z2777,Z141,Z141⟩,⟨Z4140,Z497,Z141,Z141⟩,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z141⟩⟩⟩,⟨⟨⟨⟨(R u20 Z1001 20),Z2401,Z141,Z141⟩,⟨Z2388,(R u57 Z2925 57),Z141,Z141⟩,⟨Z3979,Z2404,Z141,Z141⟩,Z141⟩,⟨⟨(R Z614 u80 80),Z3877,Z141,Z141⟩,⟨Z3326,Z3783,Z141,Z141⟩,⟨(R u96 Z1432 96),Z3826,Z141,Z141⟩,Z141⟩,⟨⟨Z4102,(R u1 Z102 1),Z141,Z141⟩,⟨(R (R Z2884 u52 52) u64 64),Z3434,Z141,Z141⟩,⟨Z3951,(R u96 Z1433 96),Z141,Z141⟩,Z141⟩,⟨⟨Z3935,Z3873,Z141,Z141⟩,⟨(R u96 Z1228 96),(R u96 (R Z1653 u80 80) 96),Z141,Z141⟩,⟨(R (R Z2195 u44 44) u59 59),Z3915,Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨(R u85 Z1110 85),Z2417,Z141,Z141⟩,⟨Z3660,(R (R Z2270 u100 100) u106 106),Z141,Z141⟩,⟨Z377,Z3591,Z141,Z141⟩,Z141⟩,⟨⟨Z2426,(R Z773 u80 80),Z141,Z141⟩,⟨Z3977,Z4100,Z141,Z141⟩,⟨Z3712,Z512,Z141,Z141⟩,Z141⟩,⟨⟨(R u42 Z463 42),Z2268,Z141,Z141⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2191 u44 44) u59 59),Z141,Z141⟩,⟨(R u36 Z2022 36),Z3868,Z141,Z141⟩,Z141⟩,⟨⟨Z4130,Z4000,Z141,Z141⟩,⟨Z3787,Z499,Z141,Z141⟩,⟨(R u101 Z1891 101),Z3862,Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨(R u85 Z1062 85),(R u37 Z1879 37),Z141,Z141⟩,⟨Z3909,Z2421,Z141,Z141⟩,⟨Z2025,Z172,Z141,Z141⟩,Z141⟩,⟨⟨(R u50 Z2766 50),Z1470,Z141,Z141⟩,⟨Z1518,Z657,Z141,Z141⟩,⟨(R Z2910 u128 128),(R u96 Z1527 96),Z141,Z141⟩,Z141⟩,⟨⟨(R u21 Z1077 21),Z335,Z141,Z141⟩,⟨(R u37 Z1961 37),(R u21 Z1452 21),Z141,Z141⟩,⟨(R u85 Z1103 85),Z3433,Z141,Z141⟩,Z141⟩,⟨⟨(R Z693 u46 46),(R u27 Z954 27),Z141,Z141⟩,⟨(R u96 Z1540 96),Z3475,Z141,Z141⟩,⟨Z3764,(R u85 Z1157 85),Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨Z2019,(R u101 Z1941 101),Z141,Z141⟩,⟨(R (R Z2457 u44 44) u46 46),Z2824,Z141,Z141⟩,⟨Z3231,Z4163,Z141,Z141⟩,Z141⟩,⟨⟨(R Z669 u69 69),Z3895,Z141,Z141⟩,⟨Z3524,Z727,Z141,Z141⟩,⟨Z545,Z3430,Z141,Z141⟩,Z141⟩,⟨⟨Z1791,(R u65 Z67 65),Z141,Z141⟩,⟨(R Z1577 u32 32),(R u101 Z1898 101),Z141,Z141⟩,⟨(R Z400 u80 80),Z2057,Z141,Z141⟩,Z141⟩,⟨⟨Z3918,(R (R (R u27 Z1363 27) u28 28) u59 59),Z141,Z141⟩,⟨Z534,Z4010,Z141,Z141⟩,(R (R Z2616 u52 52) u59 59),Z141⟩⟩⟩,⟨⟨⟨⟨(R u101 Z1939 101),Z2259,Z141,Z141⟩,⟨Z570,(R u21 Z1462 21),Z141,Z141⟩,⟨Z3762,(R u96 Z1583 96),Z141,Z141⟩,Z141⟩,⟨⟨Z2444,(R u37 Z1908 37),Z141,Z141⟩,⟨Z2256,(R u27 Z520 27),Z141,Z141⟩,⟨Z648,Z3933,Z141,Z141⟩,Z141⟩,⟨⟨Z3859,(R u96 Z1216 96),Z141,Z141⟩,⟨Z3968,(R Z2802 u114 114),Z141,Z141⟩,⟨Z4014,Z3545,Z141,Z141⟩,Z141⟩,⟨⟨Z3713,Z288,Z141,Z141⟩,⟨(R u27 Z522 27),Z3412,Z141,Z141⟩,⟨(R u27 Z524 27),(R u42 Z474 42),Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨Z4128,Z2052,Z141,Z141⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R (R Z2273 u100 100) u106 106),Z141,Z141⟩,⟨Z3460,(R u96 Z1587 96),Z141,Z141⟩,Z141⟩,⟨⟨(R u27 Z1358 27),Z4036,Z141,Z141⟩,⟨(R u1 Z91 1),Z3598,Z141,Z141⟩,⟨Z3905,(R u36 Z2017 36),Z141,Z141⟩,Z141⟩,⟨⟨Z4016,Z3913,Z141,Z141⟩,⟨(R u85 Z1066 85),Z3509,Z141,Z141⟩,⟨(R u20 Z990 20),(R u50 (R u20 Z896 20) 50),Z141,Z141⟩,Z141⟩,⟨⟨(R u101 Z1890 101),(R Z1605 u91 91),Z141,Z141⟩,⟨(R u65 Z25 65),Z3971,Z141,Z141⟩,⟨(R u1 Z411 1),(R (R (R Z2456 u44 44) u46 46) u64 64),Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨Z2369,(R u85 (R Z1075 u69 69) 85),Z141,Z141⟩,⟨Z2424,Z1785,Z141,Z141⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R (R (R u50 (R Z2567 u34 34) 50) u52 52) u58 58),Z141,Z141⟩,Z141⟩,⟨⟨(R u65 Z63 65),(R u27 Z1566 27),Z141,Z141⟩,⟨Z2832,Z3710,Z141,Z141⟩,⟨(R (R (R u42 (R Z2142 u34 34) 42) u46 46) u58 58),Z4037,Z141,Z141⟩,Z141⟩,⟨⟨Z3980,(R u21 Z1140 21),Z141,Z141⟩,⟨Z3942,Z3952,Z141,Z141⟩,⟨(R u20 Z1189 20),(R (R Z2615 u52 52) u59 59),Z141,Z141⟩,Z141⟩,⟨⟨Z3739,Z556,Z141,Z141⟩,⟨(R u85 Z1060 85),Z3991,Z141,Z141⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z3863,Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨Z2385,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z141,Z141⟩,⟨(R Z2378 u106 106),Z3921,Z141,Z141⟩,⟨Z3158,Z1510,Z141,Z141⟩,Z141⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u101 Z1940 101),Z141,Z141⟩,⟨Z4089,(R u27 (R u20 Z941 20) 27),Z141,Z141⟩,⟨Z3960,Z4157,Z141,Z141⟩,Z141⟩,⟨⟨Z3810,Z3972,Z141,Z141⟩,⟨Z3763,Z3578,Z141,Z141⟩,⟨(R u37 Z1960 37),(R u1 Z103 1),Z141,Z141⟩,Z141⟩,⟨⟨Z3954,(R u37 Z1915 37),Z141,Z141⟩,⟨Z3917,Z3811,Z141,Z141⟩,Z647,Z141⟩⟩⟩⟩,Z141,⟨⟨⟨⟨⟨Z1507,(R (R Z3236 u59 59) u64 64),Z141,Z141⟩,⟨Z4149,(R u42 Z475 42),Z141,Z141⟩,⟨Z3575,(R (R Z2486 u80 80) u128 128),Z141,Z141⟩,Z141⟩,⟨⟨Z4096,(R u96 Z1542 96),Z141,Z141⟩,⟨Z3436,(R (R (R Z2697 u84 84) u100 100) u114 114),Z141,Z141⟩,⟨(R u21 Z1130 21),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z141,Z141⟩,Z141⟩,⟨⟨Z3668,Z4084,Z141,Z141⟩,⟨Z2412,(R u85 Z1109 85),Z141,Z141⟩,⟨Z3908,(R u21 Z1461 21),Z141,Z141⟩,Z141⟩,⟨⟨(R u96 Z1589 96),(R u36 (R u20 Z161 20) 36),Z141,Z141⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u27 (R u20 Z945 20) 27),Z141,Z141⟩,⟨Z3708,Z3512,Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨Z502,(R u37 Z2287 37),Z141,Z141⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3689,Z141,Z141⟩,⟨Z778,Z3445,Z141,Z141⟩,Z141⟩,⟨⟨(R u101 Z1892 101),(R u65 Z62 65),Z141,Z141⟩,⟨(R (R Z3234 u59 59) u64 64),Z565,Z141,Z141⟩,⟨Z3610,(R (R Z591 u28 28) u44 44),Z141,Z141⟩,Z141⟩,⟨⟨(R u50 Z2764 50),(R (R (R u36 Z1843 36) u44 44) u52 52),Z141,Z141⟩,⟨(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z1905,Z141,Z141⟩,⟨Z331,(R u21 Z1144 21),Z141,Z141⟩,Z141⟩,⟨⟨(R Z1814 u100 100),Z3860,Z141,Z141⟩,⟨Z3920,Z3508,Z141,Z141⟩,⟨(R u57 Z3106 57),(R u85 Z1156 85),Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨(R Z718 u80 80),(R u27 Z515 27),Z141,Z141⟩,⟨(R (R (R Z2458 u44 44) u46 46) u64 64),(R (R Z2487 u80 80) u128 128),Z141,Z141⟩,⟨(R u27 Z518 27),(R u85 (R u65 Z862 65) 85),Z141,Z141⟩,Z141⟩,⟨⟨(R u21 Z1456 21),(R u50 Z2770 50),Z141,Z141⟩,⟨Z2409,Z496,Z141,Z141⟩,⟨Z3568,(R u85 Z1170 85),Z141,Z141⟩,Z141⟩,⟨⟨(R Z1231 u84 84),Z3824,Z141,Z141⟩,⟨Z766,Z4134,Z141,Z141⟩,⟨Z4155,Z4165,Z141,Z141⟩,Z141⟩,⟨⟨Z3828,Z3572,Z141,Z141⟩,⟨(R u85 Z1171 85),Z645,Z141,Z141⟩,⟨(R u20 Z158 20),(R u101 Z1901 101),Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),Z3546,Z141,Z141⟩,⟨(R u27 Z1571 27),Z2414,Z141,Z141⟩,⟨(R u36 Z150 36),(R (R u96 (R Z1655 u80 80) 96) u128 128),Z141,Z141⟩,Z141⟩,⟨⟨(R Z2381 u106 106),(R u50 Z2765 50),Z141,Z141⟩,⟨(R (R (R u50 (R Z2565 u34 34) 50) u52 52) u58 58),(R u65 Z125 65),Z141,Z141⟩,⟨(R u101 Z2000 101),(R (R (R u42 (R Z2141 u34 34) 42) u44 44) u58 58),Z141,Z141⟩,Z141⟩,⟨⟨Z3880,(R u96 Z1588 96),Z141,Z141⟩,⟨Z4153,(R u65 Z129 65),Z141,Z141⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u36 Z2029 36),Z141,Z141⟩,Z141⟩,⟨⟨(R Z723 u80 80),(R (R (R u50 Z2563 50) u52 52) u58 58),Z141,Z141⟩,⟨(R u20 Z897 20),(R u96 Z1223 96),Z141,Z141⟩,(R u1 Z421 1),Z141⟩⟩⟩,⟨⟨⟨⟨Z374,(R u37 (R u1 Z1672 1) 37),Z141,Z141⟩,⟨Z3718,Z4090,Z141,Z141⟩,⟨Z3317,Z788,Z141,Z141⟩,Z141⟩,⟨⟨Z3975,Z3319,Z141,Z141⟩,⟨(R u101 Z1985 101),Z3663,Z141,Z141⟩,⟨Z4098,(R u21 Z1131 21),Z141,Z141⟩,Z141⟩,⟨⟨(R u96 Z1530 96),Z3760,Z141,Z141⟩,⟨Z3901,Z3758,Z141,Z141⟩,⟨(R (R u1 Z18 1) u5 5),Z517,Z141,Z141⟩,Z141⟩,⟨⟨Z3564,Z566,Z141,Z141⟩,⟨(R (R (R (R u42 (R Z2143 u34 34) 42) u44 44) u46 46) u58 58),Z4091,Z141,Z141⟩,⟨(R u101 Z1895 101),Z3458,Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨Z3707,(R u20 Z992 20),Z141,Z141⟩,⟨(R Z1524 u32 32),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z141,Z141⟩,⟨Z2413,(R Z2906 u128 128),Z141,Z141⟩,Z141⟩,⟨⟨(R Z3237 u59 59),Z4049,Z141,Z141⟩,⟨Z2382,(R Z2804 u114 114),Z141,Z141⟩,⟨Z2389,(R u65 Z26 65),Z141,Z141⟩,Z141⟩,⟨⟨Z607,(R u20 Z149 20),Z141,Z141⟩,⟨Z542,(R (R Z588 u28 28) u44 44),Z141,Z141⟩,⟨(R Z697 u46 46),(R u1 Z43 1),Z141,Z141⟩,Z141⟩,⟨⟨Z1288,(R u21 (R Z1059 u5 5) 21),Z141,Z141⟩,⟨Z3603,(R (R Z3180 u58 58) u64 64),Z141,Z141⟩,⟨(R u101 (R u85 Z2736 85) 101),Z2394,Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨(R u1 Z417 1),(R Z617 u80 80),Z141,Z141⟩,⟨(R u37 Z1969 37),(R u36 Z1773 36),Z141,Z141⟩,⟨Z2415,Z2472,Z141,Z141⟩,Z141⟩,⟨⟨(R u101 Z1894 101),(R Z2299 u46 46),Z141,Z141⟩,⟨(R u20 Z155 20),(R (R Z2881 u52 52) u64 64),Z141,Z141⟩,⟨(R u1 Z408 1),Z3613,Z141,Z141⟩,Z141⟩,⟨⟨Z375,Z3656,Z141,Z141⟩,⟨(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),(R u50 (R u20 Z899 20) 50),Z141,Z141⟩,⟨Z618,Z790,Z141,Z141⟩,Z141⟩,⟨⟨(R Z613 u80 80),Z3759,Z141,Z141⟩,⟨(R Z639 u5 5),(R Z61 u34 34),Z141,Z141⟩,⟨Z3446,Z2371,Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨Z4137,Z3792,Z141,Z141⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u42 Z472 42),Z141,Z141⟩,⟨Z3974,Z2815,Z141,Z141⟩,Z141⟩,⟨⟨Z4166,Z765,Z141,Z141⟩,⟨Z2869,(R u65 Z437 65),Z141,Z141⟩,⟨(R u36 Z2016 36),Z4046,Z141,Z141⟩,Z141⟩,⟨⟨Z3577,(R u101 (R Z1904 u69 69) 101),Z141,Z141⟩,⟨(R u85 Z1108 85),Z3878,Z141,Z141⟩,⟨Z4086,Z3716,Z141,Z141⟩,Z141⟩,⟨⟨(R u37 (R u1 Z1677 1) 37),Z2392,Z141,Z141⟩,⟨(R u96 Z1539 96),(R u21 Z1085 21),Z141,Z141⟩,(R u21 Z1133 21),Z141⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z1678 1) 37),(R u96 Z1582 96),Z141,Z141⟩,⟨(R Z612 u80 80),Z1182,Z141,Z141⟩,⟨Z2359,Z3651,Z141,Z141⟩,Z141⟩,⟨⟨Z3339,(R (R Z2193 u44 44) u59 59),Z141,Z141⟩,⟨(R u85 Z1169 85),(R (R Z1312 u28 28) u58 58),Z141,Z141⟩,⟨Z3521,(R (R Z589 u28 28) u44 44),Z141,Z141⟩,Z141⟩,⟨⟨(R u21 Z1081 21),Z3761,Z141,Z141⟩,⟨Z178,(R (R (R u57 Z2929 57) u58 58) u59 59),Z141,Z141⟩,⟨(R u101 Z2311 101),Z3579,Z141,Z141⟩,Z141⟩,⟨⟨Z2170,(R u27 Z1355 27),Z141,Z141⟩,⟨(R u27 Z528 27),Z3782,Z141,Z141⟩,⟨(R (R Z3233 u59 59) u64 64),(R u37 Z1972 37),Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u65 Z434 65),Z141,Z141⟩,⟨(R (R Z2485 u80 80) u128 128),Z3570,Z141,Z141⟩,⟨Z2383,(R u96 Z1541 96),Z141,Z141⟩,Z141⟩,⟨⟨Z4132,Z3589,Z141,Z141⟩,⟨(R u36 (R u20 Z151 20) 36),Z576,Z141,Z141⟩,⟨Z784,(R u57 Z2923 57),Z141,Z141⟩,Z141⟩,⟨⟨Z4043,(R (R (R Z3179 u46 46) u58 58) u64 64),Z141,Z141⟩,⟨Z4048,Z1595,Z141,Z141⟩,⟨Z4161,Z513,Z141,Z141⟩,Z141⟩,⟨⟨Z3515,Z4040,Z141,Z141⟩,⟨Z3666,(R Z772 u80 80),Z141,Z141⟩,⟨(R Z720 u80 80),Z2435,Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨Z3817,Z3789,Z141,Z141⟩,⟨Z247,Z3957,Z141,Z141⟩,⟨(R (R Z1311 u28 28) u58 58),Z742,Z141,Z141⟩,Z141⟩,⟨⟨Z786,Z3517,Z141,Z141⟩,⟨(R u96 Z1222 96),Z4156,Z141,Z141⟩,⟨Z3829,(R Z640 u5 5),Z141,Z141⟩,Z141⟩,⟨⟨Z3737,Z2035,Z141,Z141⟩,⟨(R u57 Z1242 57),(R u27 Z1572 27),Z141,Z141⟩,⟨Z3876,(R u57 Z2927 57),Z141,Z141⟩,Z141⟩,⟨⟨(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),Z4167,Z141,Z141⟩,⟨Z3962,Z1551,Z141,Z141⟩,⟨Z4162,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨(R u50 Z2771 50),(R u20 Z995 20),Z141,Z141⟩,⟨(R u57 (R u50 Z2490 50) 57),Z3820,Z141,Z141⟩,⟨Z3984,Z3835,Z141,Z141⟩,Z141⟩,⟨⟨Z1224,(R u57 Z2928 57),Z141,Z141⟩,⟨Z3644,Z3321,Z141,Z141⟩,⟨Z3978,Z3983,Z141,Z141⟩,Z141⟩,⟨⟨Z261,Z3775,Z141,Z141⟩,⟨Z792,(R Z349 u69 69),Z141,Z141⟩,⟨Z2386,Z3752,Z141,Z141⟩,Z141⟩,⟨⟨Z3653,Z4011,Z141,Z141⟩,⟨Z486,Z2011,Z141,Z141⟩,Z3719,Z141⟩⟩⟩,⟨⟨⟨⟨(R u42 Z477 42),Z4131,Z141,Z141⟩,⟨Z1500,Z3563,Z141,Z141⟩,⟨(R u42 Z479 42),(R u27 Z532 27),Z141,Z141⟩,Z141⟩,⟨⟨Z3596,Z3827,Z141,Z141⟩,⟨Z1553,(R Z774 u80 80),Z141,Z141⟩,⟨(R u42 Z478 42),(R (R Z2880 u52 52) u64 64),Z141,Z141⟩,Z141⟩,⟨⟨(R u36 Z1770 36),Z883,Z141,Z141⟩,⟨Z4097,Z4007,Z141,Z141⟩,⟨Z622,(R u1 Z37 1),Z141,Z141⟩,Z141⟩,⟨⟨(R u21 Z1449 21),(R u65 Z27 65),Z141,Z141⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),Z2814,Z141,Z141⟩,⟨(R (R Z932 u84 84) u114 114),(R Z801 u32 32),Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨Z2811,Z2358,Z141,Z141⟩,⟨(R u57 (R u42 Z2074 42) 57),Z781,Z141,Z141⟩,⟨(R u85 Z1158 85),Z4159,Z141,Z141⟩,Z141⟩,⟨⟨Z688,Z2428,Z141,Z141⟩,⟨Z3471,Z2418,Z141,Z141⟩,⟨Z334,Z2370,Z141,Z141⟩,Z141⟩,⟨⟨Z3959,(R u20 Z1201 20),Z141,Z141⟩,⟨(R u57 (R u42 Z2067 42) 57),(R u37 (R Z1888 u5 5) 37),Z141,Z141⟩,⟨Z3514,Z779,Z141,Z141⟩,Z141⟩,⟨⟨(R u96 Z1637 96),(R u21 (R u1 Z842 1) 21),Z141,Z141⟩,⟨(R Z2911 u128 128),Z1659,Z141,Z141⟩,⟨(R u96 Z1439 96),Z3721,Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨(R u21 Z1083 21),Z2255,Z141,Z141⟩,⟨(R u37 (R u21 Z2710 21) 37),(R u96 Z1217 96),Z141,Z141⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3825,Z141,Z141⟩,Z141⟩,⟨⟨(R u42 Z469 42),Z3439,Z141,Z141⟩,⟨(R u21 Z1050 21),(R (R (R Z3181 u46 46) u58 58) u64 64),Z141,Z141⟩,⟨Z1533,(R (R (R u50 (R Z2562 u34 34) 50) u52 52) u58 58),Z141,Z141⟩,Z141⟩,⟨⟨(R u21 Z1080 21),Z471,Z141,Z141⟩,⟨(R (R Z3232 u59 59) u64 64),Z3937,Z141,Z141⟩,⟨Z3322,Z1519,Z141,Z141⟩,Z141⟩,⟨⟨(R u1 Z38 1),Z539,Z141,Z141⟩,⟨(R (R Z2194 u44 44) u59 59),Z2855,Z141,Z141⟩,⟨Z2823,(R u96 Z1538 96),Z141,Z141⟩,Z141⟩⟩,⟨⟨⟨(R Z1206 u32 32),(R Z775 u80 80),Z141,Z141⟩,⟨Z2806,Z737,Z141,Z141⟩,⟨Z3654,Z2838,Z141,Z141⟩,Z141⟩,⟨⟨Z3724,Z4004,Z141,Z141⟩,⟨(R (R Z190 u84 84) u100 100),(R Z2909 u128 128),Z141,Z141⟩,⟨Z3940,Z594,Z141,Z141⟩,Z141⟩,⟨⟨Z3722,(R u21 (R u1 Z849 1) 21),Z141,Z141⟩,⟨(R u36 Z2028 36),Z2399,Z141,Z141⟩,⟨(R Z1526 u32 32),Z3833,Z141,Z141⟩,Z141⟩,⟨⟨Z3832,Z3776,Z141,Z141⟩,⟨Z2379,(R Z694 u46 46),Z141,Z141⟩,Z3874,Z141⟩⟩⟩⟩,Z141⟩
  have sharedFinal := (runProg_sound (st := (sShared, get4 sShared 0)) 6 217 (init4 sharedGood) ((init4 sharedGood) 0) pShared).1
  have defaultValid : Sat f (mkLits 64 69823216705567) := Z1569
  have B := readAllFits sharedFinal commonOk defaultValid
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h123 : occ 123
  · have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
    have u122 := (R u123 (R u121 Z2930 121) 123)
    have u125 := (R u123 (R u121 Z2935 121) 123)
    have u113 := (R u123 (R u121 Z2936 121) 123)
    have u105 := (R u123 (R u121 Z2937 121) 123)
    have u89 := (R u123 (R u121 Z2938 121) 123)
    have good : Claims4 f sPos := ⟨⟨⟨⟨⟨⟨(B 0),(B 1),(B 2),Z88⟩,⟨(B 4),(B 5),(B 6),Z88⟩,⟨(B 7),(B 9),(B 10),Z88⟩,⟨(B 12),(B 13),Z88,Z88⟩⟩,⟨⟨(B 14),(B 15),(B 16),Z88⟩,⟨(B 17),(B 18),(B 19),Z88⟩,⟨(B 20),(B 21),(B 22),Z88⟩,⟨(B 24),(B 25),Z88,Z88⟩⟩,⟨⟨(B 26),(B 30),(B 31),Z88⟩,⟨(B 32),(B 33),(B 34),Z88⟩,⟨(B 35),(B 36),(B 37),Z88⟩,⟨(B 40),(B 41),Z88,Z88⟩⟩,⟨⟨(B 42),(B 43),(B 44),Z88⟩,⟨(B 45),(B 46),(B 48),Z88⟩,⟨(B 49),(B 51),(B 52),Z88⟩,(B 54)⟩⟩,⟨⟨⟨(B 56),(B 57),(B 58),Z88⟩,⟨(B 59),(B 62),(B 64),Z88⟩,⟨(B 67),(B 69),(B 70),Z88⟩,⟨(B 71),(B 73),Z88,Z88⟩⟩,⟨⟨(B 75),(B 76),(B 77),Z88⟩,⟨(B 78),(B 79),(B 80),Z88⟩,⟨(B 82),(B 83),(B 84),Z88⟩,⟨(B 85),(B 86),Z88,Z88⟩⟩,⟨⟨(B 88),(B 89),(B 90),Z88⟩,⟨(B 92),(B 93),(B 94),Z88⟩,⟨(B 95),(B 97),(B 98),Z88⟩,⟨(B 99),(B 100),Z88,Z88⟩⟩,⟨⟨(B 101),(B 102),(B 103),Z88⟩,⟨(B 105),(B 106),(B 108),Z88⟩,⟨(B 109),(B 110),(B 112),Z88⟩,(B 113)⟩⟩,⟨⟨⟨(B 116),(B 117),(B 118),Z88⟩,⟨(B 119),(B 120),(B 121),Z88⟩,⟨(B 122),(B 123),(B 124),Z88⟩,⟨(B 125),(B 127),Z88,Z88⟩⟩,⟨⟨(B 128),(B 131),(B 133),Z88⟩,⟨(B 135),(B 136),(B 137),Z88⟩,⟨(B 139),(B 140),(B 141),Z88⟩,⟨(B 142),(B 143),Z88,Z88⟩⟩,⟨⟨(B 144),(B 145),(B 146),Z88⟩,⟨(B 147),(B 148),(B 149),Z88⟩,⟨(B 150),(B 151),(B 158),Z88⟩,⟨(B 161),(B 162),Z88,Z88⟩⟩,⟨⟨(B 163),(B 164),(B 165),Z88⟩,⟨(B 166),(B 167),(B 168),Z88⟩,⟨(B 169),(B 170),(B 171),Z88⟩,(B 174)⟩⟩,⟨⟨⟨(B 177),(B 178),(B 179),Z88⟩,⟨(B 180),(B 182),(B 183),Z88⟩,⟨(B 184),(B 186),(B 188),Z88⟩,⟨(B 189),(B 190),Z88,Z88⟩⟩,⟨⟨(B 191),(B 192),(B 193),Z88⟩,⟨(B 196),(B 198),(B 199),Z88⟩,⟨(B 200),(B 203),(B 204),Z88⟩,⟨(B 206),(B 207),Z88,Z88⟩⟩,⟨⟨(B 208),(B 209),(B 210),Z88⟩,⟨(B 211),(B 212),(B 213),Z88⟩,⟨(B 214),(B 215),(B 216),Z88⟩,⟨(B 217),(B 218),Z88,Z88⟩⟩,⟨⟨(B 219),(B 220),(B 221),Z88⟩,⟨(B 222),(B 223),(B 225),Z88⟩,⟨(B 227),(B 228),(B 229),Z88⟩,Z88⟩⟩⟩,⟨⟨⟨⟨(B 230),(B 231),(B 232),Z88⟩,⟨(B 234),(B 235),(B 236),Z88⟩,⟨(B 237),(B 238),(B 239),Z88⟩,⟨(B 242),(B 244),Z88,Z88⟩⟩,⟨⟨(B 245),(B 246),(B 247),Z88⟩,⟨(B 248),(B 250),(B 251),Z88⟩,⟨(B 253),(B 255),(B 257),Z88⟩,⟨(B 259),(B 261),Z88,Z88⟩⟩,⟨⟨(B 263),(B 265),(B 266),Z88⟩,⟨(B 267),(B 268),(B 269),Z88⟩,⟨(B 270),(B 271),(B 272),Z88⟩,⟨(B 273),(B 274),Z88,Z88⟩⟩,⟨⟨(B 275),(B 277),(B 279),Z88⟩,⟨(B 281),(B 282),(B 283),Z88⟩,⟨(B 284),(B 285),(B 286),Z88⟩,(B 288)⟩⟩,⟨⟨⟨(B 289),(B 290),(B 291),Z88⟩,⟨(B 292),(B 294),(B 295),Z88⟩,⟨(B 296),(B 297),(B 298),Z88⟩,⟨(B 299),(B 300),Z88,Z88⟩⟩,⟨⟨(B 301),(B 302),(B 303),Z88⟩,⟨(B 304),(B 305),(B 306),Z88⟩,⟨(B 307),(B 308),(B 309),Z88⟩,⟨(B 311),(B 312),Z88,Z88⟩⟩,⟨⟨(B 313),(B 314),(B 315),Z88⟩,⟨(B 316),(B 317),(B 318),Z88⟩,⟨(B 319),(B 320),(B 321),Z88⟩,⟨(B 323),(B 324),Z88,Z88⟩⟩,⟨⟨(B 325),(B 326),(B 327),Z88⟩,⟨(B 328),(B 329),(B 330),Z88⟩,⟨(B 331),(B 333),(B 334),Z88⟩,(B 335)⟩⟩,⟨⟨⟨(B 339),(B 340),(B 341),Z88⟩,⟨(B 343),(B 345),(B 346),Z88⟩,⟨(B 347),(B 348),(B 349),Z88⟩,⟨(B 352),(B 355),Z88,Z88⟩⟩,⟨⟨(B 356),(B 357),(B 359),Z88⟩,⟨(B 360),(B 361),(B 362),Z88⟩,⟨(B 363),(B 364),(B 365),Z88⟩,⟨(B 366),(B 367),Z88,Z88⟩⟩,⟨⟨(B 368),(B 370),(B 372),Z88⟩,⟨(B 373),(B 374),(B 376),Z88⟩,⟨(B 377),(B 378),(B 379),Z88⟩,⟨(B 380),(B 382),Z88,Z88⟩⟩,⟨⟨(B 383),(B 384),(B 385),Z88⟩,⟨(B 388),(B 390),(B 391),Z88⟩,⟨(B 392),(B 393),(B 395),Z88⟩,(B 396)⟩⟩,⟨⟨⟨(B 398),(B 399),(B 400),Z88⟩,⟨(B 401),(B 404),(B 405),Z88⟩,⟨(B 406),(B 407),(B 408),Z88⟩,⟨(B 409),(B 411),Z88,Z88⟩⟩,⟨⟨(B 412),(B 413),(B 415),Z88⟩,⟨(B 416),(B 417),(B 418),Z88⟩,⟨(B 419),(B 420),(B 421),Z88⟩,⟨(B 422),(B 424),Z88,Z88⟩⟩,⟨⟨(B 425),(B 426),(B 428),Z88⟩,⟨(B 430),(B 431),(B 432),Z88⟩,⟨(B 433),(B 435),(B 437),Z88⟩,⟨(B 438),(B 441),Z88,Z88⟩⟩,⟨⟨(B 442),(B 443),(B 445),Z88⟩,⟨(B 447),(B 448),(B 449),Z88⟩,⟨(B 450),(B 454),(B 456),Z88⟩,Z88⟩⟩⟩,⟨⟨⟨⟨(B 457),(B 458),(B 461),Z88⟩,⟨(B 462),(B 464),(B 465),Z88⟩,⟨(B 466),(B 468),(B 469),Z88⟩,⟨(B 471),(B 472),Z88,Z88⟩⟩,⟨⟨(B 473),(B 475),(B 477),Z88⟩,⟨(B 478),(B 479),(B 481),Z88⟩,⟨(B 482),(B 484),(B 485),Z88⟩,⟨(B 486),(B 487),Z88,Z88⟩⟩,⟨⟨(B 488),(B 490),(B 491),Z88⟩,⟨(B 492),(B 493),(B 499),Z88⟩,⟨(B 500),(B 503),(B 504),Z88⟩,⟨(B 506),(B 507),Z88,Z88⟩⟩,⟨⟨(B 508),(B 509),(B 510),Z88⟩,⟨(B 511),(B 512),(B 513),Z88⟩,⟨(B 514),(B 515),(B 517),Z88⟩,(B 518)⟩⟩,⟨⟨⟨(B 519),(B 520),(B 521),Z88⟩,⟨(B 522),(B 523),(B 525),Z88⟩,⟨(B 529),(B 534),(B 538),Z88⟩,⟨(B 541),(B 542),Z88,Z88⟩⟩,⟨⟨(B 543),(B 544),(B 546),Z88⟩,⟨(B 548),(B 549),(B 550),Z88⟩,⟨(B 551),(B 553),(B 555),Z88⟩,⟨(B 557),(B 558),Z88,Z88⟩⟩,⟨⟨(B 559),(B 560),(B 561),Z88⟩,⟨(B 562),(B 563),(B 566),Z88⟩,⟨(B 567),(B 568),(B 571),Z88⟩,⟨(B 572),(B 573),Z88,Z88⟩⟩,⟨⟨(B 574),(B 575),(B 577),Z88⟩,⟨(B 578),(B 580),(B 581),Z88⟩,⟨(B 582),(B 583),(B 584),Z88⟩,(B 585)⟩⟩,⟨⟨⟨(B 586),(B 587),(B 588),Z88⟩,⟨(B 590),(B 591),(B 592),Z88⟩,⟨(B 593),(B 594),(B 595),Z88⟩,⟨(B 596),(B 597),Z88,Z88⟩⟩,⟨⟨(B 598),(B 599),(B 600),Z88⟩,⟨(B 601),(B 603),(B 605),Z88⟩,⟨(B 606),(B 607),(B 608),Z88⟩,⟨(B 609),(B 610),Z88,Z88⟩⟩,⟨⟨(B 611),(B 612),(B 613),Z88⟩,⟨(B 614),(B 615),(B 617),Z88⟩,⟨(B 618),(B 619),(B 621),Z88⟩,⟨(B 624),(B 625),Z88,Z88⟩⟩,⟨⟨(B 626),(B 627),(B 628),Z88⟩,⟨(B 629),(B 630),(B 631),Z88⟩,⟨(B 632),(B 635),(B 637),Z88⟩,(B 638)⟩⟩,⟨⟨⟨(B 639),(B 640),(B 641),Z88⟩,⟨(B 643),(B 644),(B 645),Z88⟩,⟨(B 647),(B 648),(B 649),Z88⟩,⟨(B 650),(B 652),Z88,Z88⟩⟩,⟨⟨(B 653),(B 654),(B 655),Z88⟩,⟨(B 656),(B 657),(B 659),Z88⟩,⟨(B 660),(B 662),(B 663),Z88⟩,⟨(B 664),(B 665),Z88,Z88⟩⟩,⟨⟨(B 666),(B 667),(B 669),Z88⟩,⟨(B 670),(B 671),(B 674),Z88⟩,⟨(B 675),(B 676),(B 677),Z88⟩,⟨(B 678),(B 679),Z88,Z88⟩⟩,⟨⟨(B 681),(B 682),(B 683),Z88⟩,⟨(B 684),(B 686),(B 687),Z88⟩,⟨(B 688),(B 689),(B 690),Z88⟩,Z88⟩⟩⟩,⟨⟨⟨⟨(B 692),(B 693),(B 694),Z88⟩,⟨(B 695),(B 696),(B 698),Z88⟩,⟨(B 700),(B 702),(B 703),Z88⟩,⟨(B 704),(B 705),Z88,Z88⟩⟩,⟨⟨(B 706),(B 707),(B 708),Z88⟩,⟨(B 710),(B 712),(B 713),Z88⟩,⟨(B 714),(B 715),(B 716),Z88⟩,⟨(B 717),(B 718),Z88,Z88⟩⟩,⟨⟨(B 720),(B 721),(B 723),Z88⟩,⟨(B 726),(B 727),(B 728),Z88⟩,⟨(B 730),(B 731),(B 732),Z88⟩,⟨(B 733),(B 734),Z88,Z88⟩⟩,⟨⟨(B 737),(B 738),(B 740),Z88⟩,⟨(B 741),(B 742),(B 743),Z88⟩,⟨(B 744),(B 745),(B 746),Z88⟩,(B 747)⟩⟩,⟨⟨⟨(B 749),(B 750),(B 751),Z88⟩,⟨(B 752),(B 753),(B 754),Z88⟩,⟨(B 755),(B 758),(B 759),Z88⟩,⟨(B 760),(B 762),Z88,Z88⟩⟩,⟨⟨(B 763),(B 765),(B 766),Z88⟩,⟨(B 767),(B 769),(B 770),Z88⟩,⟨(B 771),(B 772),(B 773),Z88⟩,⟨(B 775),(B 778),Z88,Z88⟩⟩,⟨⟨(B 779),(B 780),(B 781),Z88⟩,⟨(B 782),(B 783),(B 784),Z88⟩,⟨(B 785),(B 786),(B 787),Z88⟩,⟨(B 790),(B 791),Z88,Z88⟩⟩,⟨⟨(B 792),(B 793),(B 794),Z88⟩,⟨(B 795),(B 796),(B 797),Z88⟩,⟨(B 799),(B 800),(B 801),Z88⟩,(B 802)⟩⟩,⟨⟨⟨(B 804),(B 805),(B 806),Z88⟩,⟨(B 807),(B 808),(B 810),Z88⟩,⟨(B 811),(B 812),(B 813),Z88⟩,⟨(B 815),(B 816),Z88,Z88⟩⟩,⟨⟨(B 817),(B 818),(B 819),Z88⟩,⟨(B 820),(B 821),(B 822),Z88⟩,⟨(B 823),(B 824),(B 825),Z88⟩,⟨(B 829),(B 830),Z88,Z88⟩⟩,⟨⟨(B 831),(B 832),(B 833),Z88⟩,⟨(B 835),(B 836),(B 838),Z88⟩,⟨(B 840),(B 843),(B 844),Z88⟩,⟨(B 845),(B 846),Z88,Z88⟩⟩,⟨⟨(B 847),(B 849),(B 850),Z88⟩,⟨(B 851),(B 852),(B 854),Z88⟩,⟨(B 855),(B 856),(B 857),Z88⟩,(B 858)⟩⟩,⟨⟨⟨(B 859),(B 861),(B 862),Z88⟩,⟨(B 863),(B 864),(B 865),Z88⟩,⟨(B 866),(B 867),(B 868),Z88⟩,⟨(B 869),(B 870),Z88,Z88⟩⟩,⟨⟨(B 871),(B 872),(B 873),Z88⟩,⟨(B 875),(B 877),(B 878),Z88⟩,⟨(B 879),(B 880),(B 881),Z88⟩,⟨(B 883),(B 884),Z88,Z88⟩⟩,⟨⟨(B 887),(B 889),(B 890),Z88⟩,⟨(B 891),(B 892),(B 893),Z88⟩,⟨(B 897),(B 898),(B 899),Z88⟩,⟨(B 900),(B 901),Z88,Z88⟩⟩,⟨⟨(B 902),(B 903),(B 904),Z88⟩,⟨(B 906),(B 907),(B 909),Z88⟩,⟨(B 910),(B 911),(B 912),Z88⟩,Z88⟩⟩⟩⟩,Z88,⟨⟨⟨⟨⟨(B 913),(B 914),(B 915),Z88⟩,⟨(B 916),(B 918),(B 919),Z88⟩,⟨(B 920),(B 921),(B 922),Z88⟩,⟨(B 923),(B 924),Z88,Z88⟩⟩,⟨⟨(B 927),(B 930),(B 931),Z88⟩,⟨(B 932),(B 934),(B 935),Z88⟩,⟨(B 936),(B 938),(B 939),Z88⟩,⟨(B 940),(B 941),Z88,Z88⟩⟩,⟨⟨(B 942),(B 944),(B 945),Z88⟩,⟨(B 946),(B 947),(B 948),Z88⟩,⟨(B 949),(B 950),(B 951),Z88⟩,⟨(B 952),(B 953),Z88,Z88⟩⟩,⟨⟨(B 954),(B 955),(B 956),Z88⟩,⟨(B 957),(B 958),(B 959),Z88⟩,⟨(B 960),(B 962),(B 963),Z88⟩,(B 964)⟩⟩,⟨⟨⟨(B 965),(B 966),(B 967),Z88⟩,⟨(B 969),(B 970),(B 972),Z88⟩,⟨(B 973),(B 975),(B 976),Z88⟩,⟨(B 977),(B 979),Z88,Z88⟩⟩,⟨⟨(B 980),(B 981),(B 982),Z88⟩,⟨(B 983),(B 984),(B 985),Z88⟩,⟨(B 987),(B 988),(B 989),Z88⟩,⟨(B 990),(B 991),Z88,Z88⟩⟩,⟨⟨(B 992),(B 993),(B 995),Z88⟩,⟨(B 996),(B 998),(B 999),Z88⟩,⟨(B 1000),Z4164,Z2678,Z88⟩,⟨Z3958,(R u21 (R u1 Z836 1) 21),Z88,Z88⟩⟩,⟨⟨Z4150,(R (R Z2619 u52 52) u59 59),Z1436,Z88⟩,⟨Z2051,Z406,Z3939,Z88⟩,⟨Z3595,(R u57 Z2926 57),Z3652,Z88⟩,Z3997⟩⟩,⟨⟨⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z403 u80 80),Z3510,Z88⟩,⟨(R u101 Z1933 101),Z4160,Z4138,Z88⟩,⟨(R Z2376 u106 106),Z3934,Z3923,Z88⟩,⟨Z1599,(R u101 Z1986 101),Z88,Z88⟩⟩,⟨⟨(R u101 Z1896 101),(R u27 Z956 27),Z4139,Z88⟩,⟨Z141,Z551,(R (R Z2618 u52 52) u59 59),Z88⟩,⟨(R u37 (R u21 Z2716 21) 37),Z671,Z3882,Z88⟩,⟨Z2045,(R u36 Z2030 36),Z88,Z88⟩⟩,⟨⟨Z3998,(R u65 Z116 65),(R (R Z3104 u122 122) u128 128),Z88⟩,⟨(R (R Z1444 u84 84) u91 91),(R u27 Z531 27),(R (R (R (R u42 (R Z2138 u34 34) 42) u44 44) u46 46) u58 58),Z88⟩,⟨(R u96 Z1537 96),Z3864,(R u65 Z31 65),Z88⟩,⟨Z3956,(R u101 Z1988 101),Z88,Z88⟩⟩,⟨⟨(R u57 Z2924 57),Z4044,(R (R Z1314 u28 28) u58 58),Z88⟩,⟨(R (R Z1339 u89 89) u122 122),(R u42 Z466 42),(R u27 (R u20 Z944 20) 27),Z88⟩,⟨Z3757,Z3885,(R (R (R Z3184 u46 46) u58 58) u64 64),Z88⟩,Z3574⟩⟩,⟨⟨⟨(R u85 Z1064 85),Z4148,(R Z616 u80 80),Z88⟩,⟨Z4151,(R u57 (R u42 Z2070 42) 57),Z2375,Z88⟩,⟨(R (R Z2325 u105 105) u125 125),Z3879,Z4006,Z88⟩,⟨Z547,Z4136,Z88,Z88⟩⟩,⟨⟨(R u101 Z1889 101),Z2859,Z373,Z88⟩,⟨Z3875,Z4092,(R u65 Z64 65),Z88⟩,⟨Z3931,Z1811,(R Z2643 u113 113),Z88⟩,⟨(R u85 Z1068 85),Z382,Z88,Z88⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),Z3211,Z4041,Z88⟩,⟨(R u50 (R u20 Z898 20) 50),(R u27 Z1353 27),(R (R (R u27 Z1366 27) u28 28) u59 59),Z88⟩,⟨Z3964,(R u65 Z22 65),Z3930,Z88⟩,⟨Z4012,(R u57 (R u27 Z1251 27) 57),Z88,Z88⟩⟩,⟨⟨Z2850,(R (R Z2885 u52 52) u64 64),(R u57 Z3111 57),Z88⟩,⟨Z488,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z3784,Z88⟩,⟨(R (R Z2484 u80 80) u128 128),(R u85 Z1106 85),Z2031,Z88⟩,Z88⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u21 Z2720 21) 37),Z3861,Z3916,Z88⟩,⟨Z3883,Z2046,Z3341,Z88⟩,⟨Z2434,(R Z1335 u89 89),Z3944,Z88⟩,⟨(R u36 Z1774 36),Z4158,Z88,Z88⟩⟩,⟨⟨(R u101 (R u85 Z2742 85) 101),(R u65 Z69 65),(R u57 Z3117 57),Z88⟩,⟨Z2753,Z543,(R u20 Z1195 20),Z88⟩,⟨Z4045,Z3858,Z4126,Z88⟩,⟨Z459,(R Z2907 u128 128),Z88,Z88⟩⟩,⟨⟨(R u85 Z1487 85),Z3715,(R u37 Z1970 37),Z88⟩,⟨Z3432,Z795,Z1544,Z88⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R (R u20 Z1011 20) u28 28) u52 52),(R (R u96 (R Z1657 u80 80) 96) u128 128),Z88⟩,⟨(R u85 Z1475 85),Z2390,Z88,Z88⟩⟩,⟨⟨Z4047,Z3753,(R u37 Z1959 37),Z88⟩,⟨(R u36 Z156 36),Z2768,(R (R Z590 u28 28) u44 44),Z88⟩,⟨(R (R Z3183 u46 46) u58 58),Z2769,Z4140,Z88⟩,Z3791⟩⟩,⟨⟨⟨Z497,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),(R u20 Z1001 20),Z88⟩,⟨Z2401,Z2388,Z4135,Z88⟩,⟨(R u57 Z2925 57),Z3979,Z2404,Z88⟩,⟨Z3756,Z3783,Z88,Z88⟩⟩,⟨⟨(R u96 Z1432 96),(R (R Z2884 u52 52) u64 64),Z606,Z88⟩,⟨Z3951,Z1765,(R u96 Z1433 96),Z88⟩,⟨Z3935,Z3873,(R u96 Z1228 96),Z88⟩,⟨(R u96 (R Z1653 u80 80) 96),(R u101 Z2304 101),Z88,Z88⟩⟩,⟨⟨(R (R Z2195 u44 44) u59 59),Z2837,Z2047,Z88⟩,⟨Z3915,Z2417,(R u36 Z1775 36),Z88⟩,⟨(R (R Z2270 u100 100) u106 106),Z2613,(R Z773 u80 80),Z88⟩,⟨Z3712,Z512,Z88,Z88⟩⟩,⟨⟨Z3919,(R u42 Z463 42),Z2268,Z88⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z2022 36),Z4130,Z88⟩,⟨Z4000,(R Z507 u106 106),Z499,Z88⟩,Z761⟩⟩,⟨⟨⟨Z3862,(R u85 Z1062 85),Z2025,Z88⟩,⟨Z172,(R u50 Z2766 50),Z1470,Z88⟩,⟨Z1518,(R u96 Z1527 96),(R u21 Z1077 21),Z88⟩,⟨Z335,(R u37 Z1961 37),Z88,Z88⟩⟩,⟨⟨(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128),Z3433,Z88⟩,⟨(R u96 Z1540 96),Z3764,Z284,Z88⟩,⟨(R Z696 u46 46),(R u85 Z1157 85),(R u21 Z1044 21),Z88⟩,⟨Z2019,Z2813,Z88,Z88⟩⟩,⟨⟨Z4163,Z545,(R Z2218 u105 105),Z88⟩,⟨(R u27 Z529 27),Z2057,Z3918,Z88⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z534,Z4010,Z88⟩,⟨(R (R Z2616 u52 52) u59 59),Z2259,Z88,Z88⟩⟩,⟨⟨Z4085,(R u96 Z1583 96),(R u85 Z1107 85),Z88⟩,⟨Z2793,Z2256,(R u27 Z520 27),Z88⟩,⟨Z648,Z3933,Z3859,Z88⟩,Z4014⟩⟩,⟨⟨⟨(R (R Z1336 u89 89) u122 122),Z288,(R u27 Z522 27),Z88⟩,⟨(R u27 Z524 27),(R u42 Z474 42),Z4128,Z88⟩,⟨Z2052,(R (R (R u20 Z1013 20) u28 28) u52 52),Z1958,Z88⟩,⟨Z1129,Z926,Z88,Z88⟩⟩,⟨⟨(R u96 Z1587 96),(R u27 Z1358 27),Z4036,Z88⟩,⟨Z4127,Z491,Z651,Z88⟩,⟨(R u36 Z2017 36),Z4016,(R (R (R Z2696 u84 84) u100 100) u114 114),Z88⟩,⟨Z3913,(R u50 (R u20 Z896 20) 50),Z88,Z88⟩⟩,⟨⟨Z2188,Z1545,(R u65 Z25 65),Z88⟩,⟨Z3971,Z656,(R (R (R Z2456 u44 44) u46 46) u64 64),Z88⟩,⟨Z2369,(R u85 (R Z1075 u69 69) 85),(R (R (R u20 Z1015 20) u28 28) u52 52),Z88⟩,⟨(R (R (R u50 (R Z2567 u34 34) 50) u52 52) u58 58),(R u65 Z63 65),Z88,Z88⟩⟩,⟨⟨(R u27 Z1566 27),(R (R (R u42 (R Z2142 u34 34) 42) u46 46) u58 58),Z3980,Z88⟩,⟨(R u21 Z1140 21),Z3952,(R u20 Z1189 20),Z88⟩,⟨(R u37 Z1873 37),(R (R Z2615 u52 52) u59 59),Z556,Z88⟩,Z88⟩⟩⟩,⟨⟨⟨⟨Z3991,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R Z2275 u100 100) u106 106),Z88⟩,⟨Z3863,Z2385,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z88⟩,⟨Z3921,Z3158,(R u37 Z1875 37),Z88⟩,⟨(R u36 (R u20 Z160 20) 36),Z3886,Z88,Z88⟩⟩,⟨⟨Z2276,(R u27 (R u20 Z941 20) 27),Z3960,Z88⟩,⟨Z3821,(R u85 Z1104 85),Z4157,Z88⟩,⟨Z4013,Z3755,Z3972,Z88⟩,⟨(R u123 (R u121 Z3027 121) 123),(R u85 Z1065 85),Z88,Z88⟩⟩,⟨⟨Z3337,Z3456,(R u1 Z103 1),Z88⟩,⟨Z3954,(R u123 Z3086 123),Z3917,Z88⟩,⟨Z981,Z647,Z3227,Z88⟩,⟨Z1507,Z4149,Z88,Z88⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z2486 u80 80) u128 128),(R Z2377 u106 106),Z88⟩,⟨Z2794,(R u96 Z1542 96),Z3436,Z88⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3469,Z88⟩,Z2412⟩⟩,⟨⟨⟨Z830,Z3908,(R u96 Z1589 96),Z88⟩,⟨(R (R Z2271 u100 100) u106 106),(R u36 (R u20 Z161 20) 36),(R (R (R u20 Z1014 20) u28 28) u52 52),Z88⟩,⟨(R u27 (R u20 Z945 20) 27),Z3708,Z502,Z88⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u20 Z1188 20),Z88,Z88⟩⟩,⟨⟨Z778,(R u101 Z1892 101),(R (R Z3234 u59 59) u64 64),Z88⟩,⟨Z565,Z2862,Z383,Z88⟩,⟨Z88,(R (R Z591 u28 28) u44 44),(R u50 Z2764 50),Z88⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z88,Z88⟩⟩,⟨⟨Z1905,(R (R (R Z2699 u84 84) u100 100) u114 114),(R u21 Z1144 21),Z88⟩,⟨Z2463,Z3920,(R u36 Z2023 36),Z88⟩,⟨Z3508,(R u57 Z3106 57),(R u123 (R u121 Z3028 121) 123),Z88⟩,⟨(R Z718 u80 80),(R u27 Z515 27),Z88,Z88⟩⟩,⟨⟨(R (R (R Z2458 u44 44) u46 46) u64 64),(R (R Z2487 u80 80) u128 128),(R u27 Z518 27),Z88⟩,⟨(R u85 (R u65 Z862 65) 85),(R u50 Z2770 50),(R u36 Z1771 36),Z88⟩,⟨Z2409,Z3052,(R u123 Z3087 123),Z88⟩,Z4152⟩⟩,⟨⟨⟨Z3568,Z4134,Z4155,Z88⟩,⟨(R u123 (R u121 Z3037 121) 123),Z4165,Z645,Z88⟩,⟨(R u20 Z158 20),(R u101 Z1901 101),(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),Z88⟩,⟨(R u27 Z1571 27),Z2414,Z88,Z88⟩⟩,⟨⟨(R u36 Z150 36),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R u50 Z2765 50),Z88⟩,⟨(R (R (R u50 (R Z2565 u34 34) 50) u52 52) u58 58),(R u65 Z125 65),(R (R (R u42 (R Z2141 u34 34) 42) u44 44) u58 58),Z88⟩,⟨(R u96 Z1588 96),(R (R Z1338 u89 89) u122 122),Z4153,Z88⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u36 Z2029 36),Z88,Z88⟩⟩,⟨⟨(R u20 Z897 20),(R u96 Z1223 96),(R u37 (R u1 Z1672 1) 37),Z88⟩,⟨Z3718,(R u123 (R u121 Z3036 121) 123),Z788,Z88⟩,⟨(R u101 Z1985 101),Z611,(R u96 Z1530 96),Z88⟩,⟨Z3901,Z3758,Z88,Z88⟩⟩,⟨⟨Z566,(R (R (R (R u42 (R Z2143 u34 34) 42) u44 44) u46 46) u58 58),(R u101 Z1895 101),Z88⟩,⟨Z3707,(R u27 Z1565 27),Z936,Z88⟩,⟨(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z782,Z2413,Z88⟩,(R Z2906 u128 128)⟩⟩,⟨⟨⟨Z1532,(R Z3237 u59 59),Z4049,Z88⟩,⟨Z2382,Z2462,(R Z2804 u114 114),Z88⟩,⟨(R Z2058 u100 100),Z2389,(R u65 Z26 65),Z88⟩,⟨Z607,(R u20 Z149 20),Z88,Z88⟩⟩,⟨⟨Z542,(R (R Z588 u28 28) u44 44),(R Z697 u46 46),Z88⟩,⟨(R u1 Z43 1),Z1288,(R (R Z3180 u58 58) u64 64),Z88⟩,⟨(R u101 (R u85 Z2736 85) 101),Z2394,(R Z617 u80 80),Z88⟩,⟨(R u37 Z1969 37),(R u36 Z1773 36),Z88,Z88⟩⟩,⟨⟨Z2415,Z2472,(R (R Z2881 u52 52) u64 64),Z88⟩,⟨Z2767,(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),(R u50 (R u20 Z899 20) 50),Z88⟩,⟨Z790,(R Z613 u80 80),Z3759,Z88⟩,⟨Z3446,(R u85 Z1069 85),Z88,Z88⟩⟩,⟨⟨Z2371,Z4137,Z3792,Z88⟩,⟨(R u42 Z472 42),Z3974,Z2815,Z88⟩,⟨Z4166,(R u36 Z2016 36),Z4046,Z88⟩,Z88⟩⟩⟩,⟨⟨⟨⟨Z3577,(R u85 Z1108 85),Z3878,Z88⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u20 Z895 20),Z2392,Z88⟩,⟨(R u96 Z1539 96),Z4083,(R u21 Z1085 21),Z88⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u96 Z1582 96),Z88,Z88⟩⟩,⟨⟨(R Z612 u80 80),Z1182,(R (R Z3210 u122 122) u128 128),Z88⟩,⟨Z1076,(R u123 (R u121 Z3039 121) 123),Z2359,Z88⟩,⟨Z3786,(R (R Z2193 u44 44) u59 59),(R u85 Z1169 85),Z88⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z589 u28 28) u44 44),Z88,Z88⟩⟩,⟨⟨(R u21 Z1081 21),Z3761,Z178,Z88⟩,⟨(R u101 Z2311 101),Z2170,(R u27 Z528 27),Z88⟩,⟨Z2398,Z601,(R (R Z3233 u59 59) u64 64),Z88⟩,⟨(R u37 Z1972 37),(R (R Z2485 u80 80) u128 128),Z88,Z88⟩⟩,⟨⟨(R u96 Z1541 96),Z4132,(R u36 (R u20 Z151 20) 36),Z88⟩,⟨Z576,Z784,(R u57 Z2923 57),Z88⟩,⟨Z4043,(R (R (R Z3179 u46 46) u58 58) u64 64),Z4048,Z88⟩,Z1595⟩⟩,⟨⟨⟨Z4161,Z4040,(R Z772 u80 80),Z88⟩,⟨(R Z720 u80 80),Z2435,Z3936,Z88⟩,⟨Z4129,Z247,(R (R Z1311 u28 28) u58 58),Z88⟩,⟨(R u96 Z1222 96),(R u27 Z1570 27),Z88,Z88⟩⟩,⟨⟨Z4156,(R u27 Z1572 27),Z3876,Z88⟩,⟨(R u57 Z2927 57),(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),Z4167,Z88⟩,⟨(R (R Z1337 u89 89) u122 122),Z3962,Z4162,Z88⟩,⟨(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u85 Z1159 85),Z88,Z88⟩⟩,⟨⟨(R u96 Z1643 96),(R u57 (R u50 Z2490 50) 57),Z3984,Z88⟩,⟨(R u57 Z2928 57),Z3644,Z3978,Z88⟩,⟨Z2402,Z3775,Z792,Z88⟩,⟨Z2386,Z3653,Z88,Z88⟩⟩,⟨⟨Z4011,Z2011,(R u42 Z477 42),Z88⟩,⟨Z4131,Z1500,Z3563,Z88⟩,⟨(R u42 Z479 42),Z262,(R u27 Z532 27),Z88⟩,Z1553⟩⟩,⟨⟨⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z2904,(R (R Z455 u89 89) u105 105),Z88⟩,⟨(R u42 Z478 42),(R (R Z2880 u52 52) u64 64),(R (R Z1496 u89 89) u125 125),Z88⟩,⟨(R u36 Z1770 36),Z883,Z4097,Z88⟩,⟨(R u21 Z1142 21),Z4007,Z88,Z88⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1449 21),Z3602,Z88⟩,⟨(R (R Z3261 u125 125) u128 128),Z2812,(R (R (R Z2461 u44 44) u46 46) u64 64),Z88⟩,⟨Z2814,(R (R Z932 u84 84) u114 114),(R Z801 u32 32),Z88⟩,⟨(R u1 Z92 1),(R Z2380 u106 106),Z88,Z88⟩⟩,⟨⟨Z2811,Z2358,(R u57 (R u42 Z2074 42) 57),Z88⟩,⟨Z781,Z4159,(R u50 Z2548 50),Z88⟩,⟨(R Z559 u91 91),Z2594,Z707,Z88⟩,⟨Z3955,Z2418,Z88,Z88⟩⟩,⟨⟨(R Z800 u32 32),Z334,Z2370,Z88⟩,⟨Z3959,(R u20 Z1201 20),(R u57 (R u42 Z2067 42) 57),Z88⟩,⟨Z779,(R u96 Z1637 96),(R u21 (R u1 Z842 1) 21),Z88⟩,(R u96 Z1439 96)⟩⟩,⟨⟨⟨Z3721,(R u21 Z1083 21),Z2255,Z88⟩,⟨(R u37 (R u21 Z2710 21) 37),(R u96 Z1217 96),(R u57 (R u27 Z1239 27) 57),Z88⟩,⟨Z3825,(R u42 Z469 42),Z3938,Z88⟩,⟨(R (R (R Z3181 u46 46) u58 58) u64 64),Z1533,Z88,Z88⟩⟩,⟨⟨(R (R (R u50 (R Z2562 u34 34) 50) u52 52) u58 58),(R u21 Z1080 21),Z471,Z88⟩,⟨(R (R Z3232 u59 59) u64 64),Z3937,Z1519,Z88⟩,⟨(R (R Z2194 u44 44) u59 59),Z2823,(R u96 Z1538 96),Z88⟩,⟨(R Z775 u80 80),Z2806,Z88,Z88⟩⟩,⟨⟨Z2838,(R Z644 u5 5),Z3724,Z88⟩,⟨Z4004,(R Z2909 u128 128),Z4124,Z88⟩,⟨(R u123 (R u121 Z3026 121) 123),Z594,(R u36 Z2028 36),Z88⟩,⟨(R u65 Z19 65),Z3832,Z88,Z88⟩⟩,⟨⟨Z2365,Z4099,Z88,Z88⟩,⟨Z3427,(R u96 Z1634 96),Z88,Z88⟩,⟨(R u20 Z1194 20),(R u65 Z118 65),Z88,Z88⟩,⟨Z4003,Z2700,Z88,Z88⟩⟩⟩⟩⟩,Z88⟩
    exact refute (finish_target 6 217 (init4 good) pPos okPos)
  · have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
    have good : Claims4 f sNeg := ⟨⟨⟨⟨⟨⟨(B 0),(B 1),(B 2),(B 3)⟩,⟨(B 4),(B 5),(B 6),(B 7)⟩,⟨(B 8),(B 9),(B 10),(B 11)⟩,⟨(B 12),(B 13),(B 14),(B 15)⟩⟩,⟨⟨(B 16),(B 17),(B 18),(B 19)⟩,⟨(B 20),(B 21),(B 22),(B 23)⟩,⟨(B 24),(B 25),(B 26),(B 27)⟩,⟨(B 28),(B 29),(B 30),(B 31)⟩⟩,⟨⟨(B 32),(B 33),(B 34),(B 35)⟩,⟨(B 36),(B 37),(B 38),(B 39)⟩,⟨(B 40),(B 41),(B 42),(B 43)⟩,⟨(B 44),(B 45),(B 46),(B 47)⟩⟩,⟨⟨(B 48),(B 49),(B 50),(B 51)⟩,⟨(B 52),(B 53),(B 54),(B 55)⟩,⟨(B 56),(B 57),(B 58),(B 59)⟩,⟨(B 60),(B 61),Z88,Z88⟩⟩⟩,⟨⟨⟨(B 62),(B 63),(B 64),(B 65)⟩,⟨(B 66),(B 67),(B 68),(B 69)⟩,⟨(B 70),(B 71),(B 72),(B 73)⟩,⟨(B 74),(B 75),(B 76),(B 77)⟩⟩,⟨⟨(B 78),(B 79),(B 80),(B 81)⟩,⟨(B 82),(B 83),(B 84),(B 85)⟩,⟨(B 86),(B 87),(B 88),(B 89)⟩,⟨(B 90),(B 91),(B 92),(B 93)⟩⟩,⟨⟨(B 94),(B 95),(B 96),(B 97)⟩,⟨(B 98),(B 99),(B 100),(B 101)⟩,⟨(B 102),(B 103),(B 104),(B 105)⟩,⟨(B 106),(B 107),(B 108),(B 109)⟩⟩,⟨⟨(B 110),(B 111),(B 112),(B 113)⟩,⟨(B 114),(B 115),(B 116),(B 117)⟩,⟨(B 118),(B 119),(B 120),(B 121)⟩,⟨(B 122),(B 123),Z88,Z88⟩⟩⟩,⟨⟨⟨(B 124),(B 125),(B 126),(B 127)⟩,⟨(B 128),(B 129),(B 130),(B 131)⟩,⟨(B 132),(B 133),(B 134),(B 135)⟩,⟨(B 136),(B 137),(B 138),(B 139)⟩⟩,⟨⟨(B 140),(B 141),(B 142),(B 143)⟩,⟨(B 144),(B 145),(B 146),(B 147)⟩,⟨(B 148),(B 149),(B 150),(B 151)⟩,⟨(B 152),(B 153),(B 154),(B 155)⟩⟩,⟨⟨(B 156),(B 157),(B 158),(B 159)⟩,⟨(B 160),(B 161),(B 163),(B 164)⟩,⟨(B 165),(B 166),(B 167),(B 168)⟩,⟨(B 169),(B 170),(B 171),(B 172)⟩⟩,⟨⟨(B 173),(B 174),(B 175),(B 176)⟩,⟨(B 177),(B 178),(B 179),(B 180)⟩,⟨(B 181),(B 182),(B 183),(B 184)⟩,⟨(B 185),(B 186),Z88,Z88⟩⟩⟩,⟨⟨⟨(B 187),(B 188),(B 189),(B 190)⟩,⟨(B 191),(B 192),(B 193),(B 194)⟩,⟨(B 195),(B 196),(B 197),(B 198)⟩,⟨(B 199),(B 200),(B 201),(B 202)⟩⟩,⟨⟨(B 203),(B 204),(B 205),(B 206)⟩,⟨(B 207),(B 208),(B 209),(B 210)⟩,⟨(B 211),(B 212),(B 213),(B 214)⟩,⟨(B 215),(B 216),(B 217),(B 218)⟩⟩,⟨⟨(B 219),(B 220),(B 221),(B 222)⟩,⟨(B 223),(B 224),(B 225),(B 226)⟩,⟨(B 228),(B 229),(B 230),(B 231)⟩,⟨(B 232),(B 233),(B 234),(B 235)⟩⟩,⟨⟨(B 236),(B 237),(B 238),(B 239)⟩,⟨(B 240),(B 241),(B 242),(B 243)⟩,⟨(B 244),(B 245),(B 246),(B 247)⟩,⟨(B 248),(B 249),Z88,Z88⟩⟩⟩⟩,⟨⟨⟨⟨(B 250),(B 251),(B 252),(B 253)⟩,⟨(B 254),(B 255),(B 256),(B 257)⟩,⟨(B 258),(B 259),(B 260),(B 261)⟩,⟨(B 262),(B 263),(B 264),(B 265)⟩⟩,⟨⟨(B 266),(B 267),(B 268),(B 269)⟩,⟨(B 270),(B 271),(B 272),(B 273)⟩,⟨(B 274),(B 275),(B 276),(B 277)⟩,⟨(B 278),(B 279),(B 280),(B 281)⟩⟩,⟨⟨(B 282),(B 283),(B 284),(B 285)⟩,⟨(B 286),(B 287),(B 288),(B 289)⟩,⟨(B 290),(B 291),(B 292),(B 293)⟩,⟨(B 294),(B 295),(B 296),(B 297)⟩⟩,⟨⟨(B 298),(B 299),(B 300),(B 301)⟩,⟨(B 302),(B 303),(B 304),(B 305)⟩,⟨(B 306),(B 307),(B 308),(B 309)⟩,⟨(B 310),(B 311),Z88,Z88⟩⟩⟩,⟨⟨⟨(B 312),(B 313),(B 314),(B 315)⟩,⟨(B 316),(B 317),(B 318),(B 319)⟩,⟨(B 320),(B 321),(B 322),(B 323)⟩,⟨(B 324),(B 325),(B 326),(B 327)⟩⟩,⟨⟨(B 328),(B 329),(B 330),(B 331)⟩,⟨(B 332),(B 333),(B 334),(B 335)⟩,⟨(B 336),(B 337),(B 338),(B 339)⟩,⟨(B 340),(B 341),(B 342),(B 343)⟩⟩,⟨⟨(B 344),(B 345),(B 346),(B 347)⟩,⟨(B 348),(B 349),(B 350),(B 351)⟩,⟨(B 352),(B 353),(B 354),(B 355)⟩,⟨(B 356),(B 357),(B 358),(B 359)⟩⟩,⟨⟨(B 360),(B 361),(B 362),(B 363)⟩,⟨(B 364),(B 365),(B 366),(B 367)⟩,⟨(B 368),(B 369),(B 370),(B 371)⟩,⟨(B 372),(B 373),Z88,Z88⟩⟩⟩,⟨⟨⟨(B 374),(B 375),(B 376),(B 377)⟩,⟨(B 378),(B 379),(B 380),(B 381)⟩,⟨(B 382),(B 383),(B 384),(B 385)⟩,⟨(B 386),(B 387),(B 388),(B 389)⟩⟩,⟨⟨(B 390),(B 391),(B 392),(B 393)⟩,⟨(B 394),(B 395),(B 396),(B 397)⟩,⟨(B 398),(B 399),(B 400),(B 401)⟩,⟨(B 402),(B 403),(B 404),(B 405)⟩⟩,⟨⟨(B 406),(B 407),(B 408),(B 409)⟩,⟨(B 410),(B 411),(B 412),(B 413)⟩,⟨(B 414),(B 415),(B 416),(B 417)⟩,⟨(B 418),(B 419),(B 420),(B 421)⟩⟩,⟨⟨(B 423),(B 424),(B 425),(B 426)⟩,⟨(B 427),(B 428),(B 429),(B 430)⟩,⟨(B 431),(B 432),(B 433),(B 434)⟩,⟨(B 435),(B 436),Z88,Z88⟩⟩⟩,⟨⟨⟨(B 437),(B 438),(B 439),(B 440)⟩,⟨(B 441),(B 442),(B 443),(B 444)⟩,⟨(B 445),(B 446),(B 447),(B 448)⟩,⟨(B 449),(B 450),(B 451),(B 452)⟩⟩,⟨⟨(B 453),(B 454),(B 455),(B 456)⟩,⟨(B 457),(B 458),(B 459),(B 460)⟩,⟨(B 461),(B 462),(B 463),(B 464)⟩,⟨(B 465),(B 466),(B 467),(B 468)⟩⟩,⟨⟨(B 469),(B 470),(B 471),(B 472)⟩,⟨(B 473),(B 474),(B 475),(B 476)⟩,⟨(B 477),(B 478),(B 479),(B 480)⟩,⟨(B 481),(B 483),(B 484),(B 485)⟩⟩,⟨⟨(B 486),(B 487),(B 488),(B 489)⟩,⟨(B 490),(B 491),(B 492),(B 493)⟩,⟨(B 494),(B 495),(B 496),(B 497)⟩,⟨(B 498),(B 499),Z88,Z88⟩⟩⟩⟩,⟨⟨⟨⟨(B 500),(B 501),(B 502),(B 503)⟩,⟨(B 504),(B 505),(B 506),(B 507)⟩,⟨(B 508),(B 509),(B 510),(B 511)⟩,⟨(B 512),(B 513),(B 514),(B 515)⟩⟩,⟨⟨(B 516),(B 517),(B 518),(B 519)⟩,⟨(B 520),(B 521),(B 522),(B 523)⟩,⟨(B 524),(B 525),(B 526),(B 527)⟩,⟨(B 528),(B 529),(B 530),(B 531)⟩⟩,⟨⟨(B 532),(B 533),(B 534),(B 535)⟩,⟨(B 536),(B 537),(B 538),(B 539)⟩,⟨(B 540),(B 541),(B 542),(B 543)⟩,⟨(B 544),(B 545),(B 546),(B 547)⟩⟩,⟨⟨(B 548),(B 549),(B 550),(B 551)⟩,⟨(B 552),(B 553),(B 554),(B 555)⟩,⟨(B 556),(B 557),(B 558),(B 559)⟩,⟨(B 560),(B 561),Z88,Z88⟩⟩⟩,⟨⟨⟨(B 562),(B 563),(B 564),(B 565)⟩,⟨(B 566),(B 567),(B 568),(B 569)⟩,⟨(B 570),(B 571),(B 572),(B 573)⟩,⟨(B 574),(B 575),(B 576),(B 577)⟩⟩,⟨⟨(B 578),(B 579),(B 580),(B 582)⟩,⟨(B 583),(B 584),(B 585),(B 586)⟩,⟨(B 587),(B 589),(B 590),(B 591)⟩,⟨(B 592),(B 593),(B 594),(B 595)⟩⟩,⟨⟨(B 596),(B 597),(B 598),(B 599)⟩,⟨(B 600),(B 601),(B 602),(B 603)⟩,⟨(B 604),(B 605),(B 606),(B 607)⟩,⟨(B 608),(B 609),(B 610),(B 611)⟩⟩,⟨⟨(B 612),(B 613),(B 614),(B 615)⟩,⟨(B 616),(B 617),(B 618),(B 619)⟩,⟨(B 620),(B 621),(B 622),(B 623)⟩,⟨(B 624),(B 625),Z88,Z88⟩⟩⟩,⟨⟨⟨(B 626),(B 627),(B 628),(B 629)⟩,⟨(B 630),(B 631),(B 632),(B 633)⟩,⟨(B 634),(B 635),(B 636),(B 637)⟩,⟨(B 638),(B 639),(B 640),(B 641)⟩⟩,⟨⟨(B 642),(B 643),(B 644),(B 645)⟩,⟨(B 646),(B 647),(B 648),(B 649)⟩,⟨(B 650),(B 651),(B 652),(B 653)⟩,⟨(B 654),(B 655),(B 656),(B 657)⟩⟩,⟨⟨(B 658),(B 659),(B 660),(B 661)⟩,⟨(B 662),(B 663),(B 664),(B 665)⟩,⟨(B 666),(B 667),(B 668),(B 669)⟩,⟨(B 670),(B 671),(B 672),(B 673)⟩⟩,⟨⟨(B 674),(B 675),(B 676),(B 677)⟩,⟨(B 678),(B 679),(B 680),(B 681)⟩,⟨(B 682),(B 683),(B 684),(B 685)⟩,⟨(B 686),(B 687),Z88,Z88⟩⟩⟩,⟨⟨⟨(B 688),(B 689),(B 690),(B 691)⟩,⟨(B 692),(B 693),(B 694),(B 695)⟩,⟨(B 696),(B 697),(B 698),(B 699)⟩,⟨(B 700),(B 701),(B 702),(B 703)⟩⟩,⟨⟨(B 704),(B 705),(B 706),(B 707)⟩,⟨(B 708),(B 709),(B 710),(B 711)⟩,⟨(B 712),(B 713),(B 714),(B 715)⟩,⟨(B 716),(B 717),(B 718),(B 719)⟩⟩,⟨⟨(B 720),(B 721),(B 722),(B 723)⟩,⟨(B 724),(B 725),(B 726),(B 727)⟩,⟨(B 728),(B 729),(B 730),(B 731)⟩,⟨(B 732),(B 733),(B 734),(B 735)⟩⟩,⟨⟨(B 736),(B 737),(B 738),(B 739)⟩,⟨(B 740),(B 741),(B 742),(B 743)⟩,⟨(B 744),(B 745),(B 746),(B 747)⟩,⟨(B 748),(B 749),Z88,Z88⟩⟩⟩⟩,⟨⟨⟨⟨(B 750),(B 752),(B 753),(B 754)⟩,⟨(B 755),(B 756),(B 757),(B 758)⟩,⟨(B 759),(B 760),(B 761),(B 762)⟩,⟨(B 763),(B 764),(B 765),(B 766)⟩⟩,⟨⟨(B 767),(B 768),(B 769),(B 770)⟩,⟨(B 771),(B 773),(B 774),(B 775)⟩,⟨(B 776),(B 777),(B 778),(B 779)⟩,⟨(B 780),(B 781),(B 782),(B 783)⟩⟩,⟨⟨(B 784),(B 785),(B 786),(B 787)⟩,⟨(B 788),(B 789),(B 790),(B 791)⟩,⟨(B 792),(B 793),(B 794),(B 795)⟩,⟨(B 796),(B 797),(B 798),(B 799)⟩⟩,⟨⟨(B 800),(B 801),(B 802),(B 803)⟩,⟨(B 804),(B 805),(B 806),(B 807)⟩,⟨(B 808),(B 809),(B 810),(B 811)⟩,⟨(B 812),(B 813),Z88,Z88⟩⟩⟩,⟨⟨⟨(B 814),(B 815),(B 816),(B 817)⟩,⟨(B 818),(B 819),(B 820),(B 821)⟩,⟨(B 822),(B 823),(B 824),(B 825)⟩,⟨(B 826),(B 827),(B 828),(B 829)⟩⟩,⟨⟨(B 830),(B 831),(B 832),(B 833)⟩,⟨(B 834),(B 835),(B 836),(B 837)⟩,⟨(B 838),(B 839),(B 840),(B 841)⟩,⟨(B 842),(B 843),(B 844),(B 845)⟩⟩,⟨⟨(B 846),(B 847),(B 848),(B 849)⟩,⟨(B 850),(B 851),(B 852),(B 853)⟩,⟨(B 854),(B 855),(B 856),(B 857)⟩,⟨(B 858),(B 859),(B 860),(B 861)⟩⟩,⟨⟨(B 862),(B 863),(B 864),(B 865)⟩,⟨(B 866),(B 867),(B 868),(B 869)⟩,⟨(B 870),(B 871),(B 872),(B 873)⟩,⟨(B 874),(B 875),Z88,Z88⟩⟩⟩,⟨⟨⟨(B 876),(B 877),(B 878),(B 879)⟩,⟨(B 880),(B 881),(B 882),(B 883)⟩,⟨(B 884),(B 885),(B 886),(B 887)⟩,⟨(B 888),(B 889),(B 890),(B 891)⟩⟩,⟨⟨(B 892),(B 893),(B 894),(B 895)⟩,⟨(B 896),(B 897),(B 898),(B 899)⟩,⟨(B 900),(B 901),(B 902),(B 903)⟩,⟨(B 904),(B 905),(B 906),(B 907)⟩⟩,⟨⟨(B 908),(B 909),(B 910),(B 911)⟩,⟨(B 912),(B 913),(B 914),(B 915)⟩,⟨(B 916),(B 917),(B 918),(B 919)⟩,⟨(B 920),(B 921),(B 922),(B 923)⟩⟩,⟨⟨(B 924),(B 925),(B 926),(B 927)⟩,⟨(B 928),(B 929),(B 930),(B 931)⟩,⟨(B 932),(B 933),(B 934),(B 935)⟩,⟨(B 936),(B 937),Z88,Z88⟩⟩⟩,⟨⟨⟨(B 938),(B 939),(B 940),(B 941)⟩,⟨(B 942),(B 943),(B 944),(B 945)⟩,⟨(B 946),(B 947),(B 948),(B 949)⟩,⟨(B 950),(B 951),(B 952),Z88⟩⟩,⟨⟨(B 953),(B 954),(B 955),(B 956)⟩,⟨(B 957),(B 958),(B 959),(B 960)⟩,⟨(B 961),(B 962),(B 963),(B 964)⟩,⟨(B 965),(B 966),(B 967),Z88⟩⟩,⟨⟨(B 968),(B 969),(B 970),(B 971)⟩,⟨(B 972),(B 973),(B 974),(B 975)⟩,⟨(B 976),(B 977),(B 978),(B 979)⟩,⟨(B 980),(B 981),(B 982),Z88⟩⟩,⟨⟨(B 983),(B 984),(B 985),(B 986)⟩,⟨(B 987),(B 988),(B 989),(B 990)⟩,⟨(B 991),(B 992),(B 993),(B 994)⟩,⟨(B 995),(B 996),(B 997),Z88⟩⟩⟩⟩⟩,Z88,⟨⟨⟨⟨⟨(B 998),(B 999),(B 1000),Z4164⟩,⟨Z2678,Z3958,(R u21 (R u1 Z836 1) 21),(R u85 (R u65 Z875 65) 85)⟩,⟨Z3778,Z4150,(R Z2059 u100 100),Z3837⟩,⟨(R u65 Z450 65),Z3566,Z1436,Z2051⟩⟩,⟨⟨(R u101 Z1938 101),Z406,(R Z352 u69 69),Z3939⟩,⟨(R Z404 u80 80),(R u57 Z2926 57),Z3652,Z3997⟩,⟨Z1536,(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z403 u80 80),(R Z587 u44 44)⟩,⟨Z3465,Z3510,(R u101 Z1933 101),Z4160⟩⟩,⟨⟨Z4138,Z3424,(R Z2376 u106 106),(R (R Z2460 u44 44) u64 64)⟩,⟨(R u121 Z2979 121),Z3934,Z3923,Z2205⟩,⟨Z1599,(R u101 Z1986 101),(R u101 Z1896 101),(R u27 Z956 27)⟩,⟨Z4139,Z141,Z551,(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨Z3155,(R u37 (R u21 Z2716 21) 37),Z671,Z3882⟩,⟨(R u101 Z1987 101),Z2427,Z2045,(R u36 Z2030 36)⟩,⟨(R (R Z3103 u123 123) u128 128),Z1235,Z3998,(R u85 Z1112 85)⟩,⟨Z3780,(R u65 Z116 65),Z88,Z88⟩⟩⟩,⟨⟨⟨(R (R Z1444 u84 84) u91 91),(R u27 Z531 27),(R (R (R (R u42 (R Z2138 u34 34) 42) u44 44) u46 46) u58 58),Z3098⟩,⟨(R u96 Z1537 96),Z2875,Z749,Z3864⟩,⟨(R Z2219 u123 123),Z3896,(R Z719 u80 80),(R u121 Z3132 121)⟩,⟨Z1543,(R u65 Z31 65),Z3956,(R u101 Z1988 101)⟩⟩,⟨⟨(R u57 Z2924 57),Z4044,(R (R Z1314 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R u20 Z894 20),(R u42 Z466 42),(R u27 (R u20 Z944 20) 27),Z3757⟩,⟨Z734,Z3885,(R (R (R Z3184 u46 46) u58 58) u64 64),Z2201⟩,⟨(R Z2800 u114 114),Z3094,Z2395,Z2416⟩⟩,⟨⟨Z3574,(R u85 Z1064 85),Z4148,Z3976⟩,⟨(R u65 Z66 65),(R u57 Z3118 57),(R Z616 u80 80),Z4151⟩,⟨(R u57 (R u42 Z2070 42) 57),Z2375,Z3879,Z4006⟩,⟨Z3897,Z547,Z4136,(R u101 Z1889 101)⟩⟩,⟨⟨(R Z665 u69 69),Z2859,Z373,Z3331⟩,⟨Z1808,Z4092,(R u65 Z64 65),Z619⟩,⟨Z3931,(R u101 Z1934 101),(R Z2482 u128 128),Z1811⟩,⟨(R u85 Z1166 85),(R u36 Z159 36),Z88,Z88⟩⟩⟩,⟨⟨⟨(R u85 Z1068 85),Z382,Z2411,(R u121 Z1271 121)⟩,⟨(R u36 (R u20 Z157 20) 36),(R (R Z191 u84 84) u100 100),Z2053,Z706⟩,⟨Z3211,Z704,Z4041,(R u50 (R u20 Z898 20) 50)⟩,⟨(R u27 Z1353 27),(R Z3210 u128 128),(R u96 Z1529 96),(R (R Z933 u84 84) u114 114)⟩⟩,⟨⟨Z683,(R Z3205 u128 128),(R (R (R u27 Z1366 27) u28 28) u59 59),Z3964⟩,⟨(R u65 Z22 65),Z3930,(R u101 Z1996 101),Z2432⟩,⟨Z4012,Z731,(R u57 (R u27 Z1251 27) 57),Z1546⟩,⟨Z2850,(R u65 Z443 65),(R u121 Z2106 121),(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨(R (R Z2885 u52 52) u64 64),(R u57 Z3111 57),Z488,(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R (R Z2484 u80 80) u128 128),Z3569,(R u85 Z1106 85),Z2031⟩,⟨(R u37 (R u21 Z2720 21) 37),Z2839,Z3333,Z3916⟩,⟨(R u57 Z3112 57),Z3883,Z3105,Z2829⟩⟩,⟨⟨Z4095,Z2046,(R Z1521 u32 32),Z3341⟩,⟨(R u101 Z1936 101),(R u21 Z1132 21),Z3967,(R u121 Z2944 121)⟩,⟨(R u65 Z449 65),Z3944,Z621,(R u36 Z1774 36)⟩,⟨Z4158,(R u101 (R u85 Z2742 85) 101),Z88,Z88⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3335,(R Z405 u80 80),(R u57 Z3117 57)⟩,⟨Z2753,Z543,Z650,(R u21 Z1078 21)⟩,⟨(R Z2060 u100 100),(R u20 Z1195 20),Z4045,Z3658⟩,⟨(R Z2882 u52 52),(R Z510 u106 106),Z3858,Z3467⟩⟩,⟨⟨Z4126,Z3691,(R (R Z3260 u123 123) u128 128),(R u57 Z2076 57)⟩,⟨Z459,(R (R u27 Z1367 27) u59 59),(R Z2907 u128 128),Z287⟩,⟨(R u85 Z1487 85),Z3715,Z480,Z286⟩,⟨(R u37 Z1970 37),Z3432,Z795,Z2211⟩⟩,⟨⟨Z1544,(R u37 (R u21 Z2719 21) 37),(R (R (R u20 Z1011 20) u28 28) u52 52),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2888,(R u85 Z1475 85),(R Z3102 u123 123),Z2197⟩,⟨Z2390,Z4047,Z3753,(R u37 Z1959 37)⟩,⟨(R u36 Z156 36),Z2768,(R (R Z590 u28 28) u44 44),(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨(R Z2196 u59 59),Z2769,Z2387,Z4140⟩,⟨Z3791,Z497,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),(R u20 Z1001 20)⟩,⟨(R (R Z3259 u123 123) u128 128),Z2401,Z2607,Z2388⟩,⟨Z4135,(R u57 Z2925 57),Z88,Z88⟩⟩⟩⟩,⟨⟨⟨⟨Z139,Z3979,Z2404,(R u121 Z3143 121)⟩,⟨Z1809,(R Z614 u80 80),Z2009,Z3877⟩,⟨(R u101 Z1998 101),Z1957,Z3783,(R u96 Z1432 96)⟩,⟨(R u1 Z102 1),(R (R Z2884 u52 52) u64 64),Z606,Z2626⟩⟩,⟨⟨Z3434,Z3951,Z1765,(R u96 Z1433 96)⟩,⟨Z3935,Z3873,(R u96 Z1228 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u101 Z2304 101),(R (R Z2195 u44 44) u59 59),Z2837,(R u121 Z2973 121)⟩,⟨Z2047,Z3915,Z2851,Z344⟩⟩,⟨⟨Z2466,(R u85 Z1110 85),Z2417,(R u36 Z1775 36)⟩,⟨Z1327,Z3840,Z3660,(R (R Z2270 u100 100) u106 106)⟩,⟨Z2613,(R Z2222 u123 123),Z3911,(R Z2645 u123 123)⟩,⟨Z2203,Z2426,(R Z773 u80 80),Z3977⟩⟩,⟨⟨Z3712,Z512,Z3919,(R u42 Z463 42)⟩,⟨Z2268,(R u21 (R u1 Z847 1) 21),Z763,(R (R Z2191 u44 44) u59 59)⟩,⟨(R Z401 u80 80),(R u36 Z2022 36),Z3868,Z4130⟩,⟨(R Z2112 u106 106),Z4000,Z88,Z88⟩⟩⟩,⟨⟨⟨(R Z507 u106 106),Z3787,Z499,(R u101 Z1891 101)⟩,⟨Z761,Z3862,Z3914,(R u85 Z1062 85)⟩,⟨(R u121 Z3144 121),Z3909,Z2421,Z2025⟩,⟨Z172,(R u50 Z2766 50),Z1518,(R Z2910 u128 128)⟩⟩,⟨⟨(R u96 Z1527 96),(R u21 Z1077 21),Z335,(R u65 Z21 65)⟩,⟨(R u37 Z1961 37),(R u21 Z1452 21),(R u85 Z1103 85),Z3433⟩,⟨Z2198,Z762,Z2420,(R u96 Z1540 96)⟩,⟨Z2325,(R (R u36 (R Z1841 u34 34) 36) u52 52),Z3764,Z284⟩⟩,⟨⟨(R Z696 u46 46),Z3608,(R u85 Z1157 85),(R Z1282 u91 91)⟩,⟨(R u21 Z1044 21),Z2019,(R u101 Z1941 101),Z2813⟩,⟨(R (R Z2457 u44 44) u46 46),Z2824,Z3231,Z4163⟩,⟨(R u65 Z70 65),(R (R Z1760 u100 100) u106 106),(R Z669 u69 69),Z3895⟩⟩,⟨⟨Z545,(R u101 Z2322 101),Z2795,(R Z1577 u32 32)⟩,⟨(R u27 Z529 27),(R Z400 u80 80),(R u85 (R u65 Z868 65) 85),Z2057⟩,⟨Z3918,(R (R (R u27 Z1363 27) u28 28) u59 59),Z534,Z4010⟩,⟨(R (R Z2616 u52 52) u59 59),(R u101 Z1939 101),Z88,Z88⟩⟩⟩,⟨⟨⟨Z2259,(R (R Z2695 u84 84) u114 114),Z4085,(R u96 Z1583 96)⟩,⟨Z2444,(R Z3208 u128 128),Z2793,Z2256⟩,⟨(R u27 Z520 27),Z648,Z3933,Z3859⟩,⟨(R u121 Z2940 121),(R u96 Z1216 96),Z2863,(R Z2802 u114 114)⟩⟩,⟨⟨Z4014,Z1333,Z3713,Z288⟩,⟨(R u27 Z522 27),(R u27 Z524 27),(R u42 Z474 42),Z4128⟩,⟨Z2052,(R (R (R u20 Z1013 20) u28 28) u52 52),(R (R Z2273 u100 100) u106 106),Z1958⟩,⟨Z1129,Z926,(R u96 Z1587 96),(R u27 Z1358 27)⟩⟩,⟨⟨Z743,Z4036,Z4127,Z491⟩,⟨Z651,Z767,(R u121 Z2931 121),Z4016⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),Z3913,(R u85 Z1066 85),Z3604⟩,⟨Z3884,Z3509,(R u20 Z990 20),(R u50 (R u20 Z896 20) 50)⟩⟩,⟨⟨(R u101 (R u85 Z2745 85) 101),Z2188,(R Z1605 u91 91),Z1545⟩,⟨(R u65 Z25 65),(R u101 (R u65 Z1704 65) 101),Z3971,(R Z2217 u123 123)⟩,⟨(R u1 Z411 1),Z656,(R (R (R Z2456 u44 44) u46 46) u64 64),Z2369⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2636,Z88,Z88⟩⟩⟩,⟨⟨⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R (R (R u50 (R Z2567 u34 34) 50) u52 52) u58 58),(R u85 Z1167 85),(R u65 Z63 65)⟩,⟨(R u27 Z1566 27),(R (R Z983 u84 84) u91 91),Z3710,(R (R (R u42 (R Z2142 u34 34) 42) u46 46) u58 58)⟩,⟨Z3980,(R u21 Z1140 21),Z3942,Z3952⟩,⟨(R u20 Z1189 20),Z1294,(R u37 Z1873 37),(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨Z556,(R u85 Z1060 85),Z3991,(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z2214,Z2856,(R Z564 u91 91),Z1447⟩,⟨Z3841,(R (R Z2275 u100 100) u106 106),Z3863,Z2385⟩,⟨Z305,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3921,(R u65 Z117 65)⟩⟩,⟨⟨Z3158,(R u121 Z2976 121),(R u85 Z1168 85),(R u37 Z1875 37)⟩,⟨(R u36 (R u20 Z160 20) 36),(R u101 Z1940 101),Z4089,Z3912⟩,⟨Z3886,Z2276,(R u27 (R u20 Z941 20) 27),(R u121 Z2943 121)⟩,⟨Z3960,Z3821,(R u85 Z1104 85),Z4157⟩⟩,⟨⟨Z4013,Z3972,Z764,Z289⟩,⟨(R u85 Z1065 85),Z3763,Z3947,Z3578⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u37 Z1960 37),(R u1 Z103 1),Z3954⟩,⟨Z3209,Z3454,Z88,Z88⟩⟩⟩⟩,⟨⟨⟨⟨Z3917,Z981,Z647,(R u85 Z1073 85)⟩,⟨Z1507,(R (R Z3236 u59 59) u64 64),(R (R (R Z1762 u100 100) u106 106) u114 114),Z4149⟩,⟨(R u42 Z475 42),(R (R Z2486 u80 80) u128 128),Z3999,(R Z2377 u106 106)⟩,⟨Z2794,Z654,Z308,Z1337⟩⟩,⟨⟨Z2488,(R u96 Z1542 96),Z2430,Z3436⟩,⟨Z2849,(R (R (R Z2697 u84 84) u100 100) u114 114),Z3904,Z3733⟩,⟨(R u85 Z1493 85),Z1338,(R u21 Z1130 21),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨Z3469,Z2412,Z830,(R u85 Z1109 85)⟩⟩,⟨⟨Z455,(R u121 Z2102 121),Z3908,(R (R Z3099 u123 123) u128 128)⟩,⟨(R u65 Z130 65),(R u96 Z1589 96),Z1339,(R (R Z2271 u100 100) u106 106)⟩,⟨(R u36 (R u20 Z161 20) 36),(R (R (R u20 Z1014 20) u28 28) u52 52),(R u27 (R u20 Z945 20) 27),Z2639⟩,⟨Z3708,Z502,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u20 Z1188 20)⟩⟩,⟨⟨Z778,(R u101 Z1892 101),Z634,(R u65 Z62 65)⟩,⟨(R Z3207 u128 128),Z1335,(R (R Z3234 u59 59) u64 64),(R u65 Z441 65)⟩,⟨Z565,Z2064,Z2862,Z383⟩,⟨Z88,(R (R Z591 u28 28) u44 44),Z88,Z88⟩⟩⟩,⟨⟨⟨(R u50 Z2764 50),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z1905⟩,⟨Z2852,(R (R (R Z2699 u84 84) u100 100) u114 114),Z331,(R u21 Z1144 21)⟩,⟨Z2463,Z3920,(R u36 Z2023 36),(R (R u36 (R Z1840 u34 34) 36) u44 44)⟩,⟨Z3508,(R u57 Z3106 57),(R u85 Z1156 85),(R Z718 u80 80)⟩⟩,⟨⟨(R Z3263 u123 123),(R u27 Z515 27),(R (R (R Z2458 u44 44) u46 46) u64 64),(R (R Z2487 u80 80) u128 128)⟩,⟨(R u27 Z518 27),(R u85 (R u65 Z862 65) 85),(R u65 Z128 65),Z3257⟩,⟨(R u50 Z2770 50),Z3926,Z2409,(R u85 Z1490 85)⟩,⟨Z3052,Z496,Z2891,Z4152⟩⟩,⟨⟨(R u121 Z2933 121),Z3568,(R u85 Z1170 85),(R (R Z3101 u123 123) u128 128)⟩,⟨(R Z1231 u84 84),Z3824,Z4134,Z1336⟩,⟨Z4155,Z4165,Z3572,Z645⟩,⟨(R u20 Z158 20),(R u101 Z1901 101),(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),Z3546⟩⟩,⟨⟨(R u27 Z1571 27),Z2414,(R u36 Z150 36),(R u121 Z2942 121)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R u50 Z2765 50),(R (R (R u50 (R Z2565 u34 34) 50) u52 52) u58 58),(R Z666 u69 69)⟩,⟨(R u65 Z125 65),Z2630,(R u101 Z2000 101),(R (R (R u42 (R Z2141 u34 34) 42) u44 44) u58 58)⟩,⟨(R u96 Z1588 96),(R u65 Z68 65),Z88,Z88⟩⟩⟩,⟨⟨⟨Z4153,(R u101 Z2310 101),(R u65 Z129 65),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u36 Z2029 36),(R Z723 u80 80),(R (R (R u50 Z2563 50) u52 52) u58 58),(R u20 Z897 20)⟩,⟨(R u96 Z1223 96),(R u37 (R u1 Z1672 1) 37),(R (R u96 Z1654 96) u128 128),Z3718⟩,⟨Z788,Z2391,(R u101 Z1985 101),Z3663⟩⟩,⟨⟨Z385,Z611,(R u21 Z1131 21),(R u96 Z1530 96)⟩,⟨Z2425,Z3760,Z3901,Z3758⟩,⟨Z4094,(R (R Z2459 u46 46) u64 64),Z517,Z3564⟩,⟨Z566,(R (R (R (R u42 (R Z2143 u34 34) 42) u44 44) u46 46) u58 58),(R u101 Z1895 101),Z3707⟩⟩,⟨⟨(R u27 Z1565 27),Z936,(R u20 Z992 20),(R Z1524 u32 32)⟩,⟨(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z782,Z2413,(R Z2906 u128 128)⟩,⟨Z1532,(R Z3237 u59 59),Z4049,Z3601⟩,⟨(R Z2221 u123 123),Z2382,Z3519,Z1305⟩⟩,⟨⟨Z2462,(R Z2804 u114 114),(R Z2058 u100 100),Z1296⟩,⟨Z2389,(R u65 Z26 65),Z607,(R u20 Z149 20)⟩,⟨Z542,(R (R Z588 u28 28) u44 44),(R Z697 u46 46),(R u1 Z43 1)⟩,⟨Z1288,(R u21 (R Z1059 u5 5) 21),Z88,Z88⟩⟩⟩,⟨⟨⟨(R (R Z3180 u58 58) u64 64),(R u101 (R u85 Z2736 85) 101),Z2394,(R Z617 u80 80)⟩,⟨(R u37 Z1969 37),(R u36 Z1773 36),Z2415,Z2472⟩,⟨(R Z2299 u46 46),(R (R Z2881 u52 52) u64 64),(R Z721 u80 80),Z2767⟩,⟨(R u1 Z408 1),(R u121 Z1268 121),Z3613,(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52)⟩⟩,⟨⟨(R u50 (R u20 Z899 20) 50),Z2889,Z618,Z790⟩,⟨(R Z613 u80 80),Z3759,(R Z639 u5 5),Z724⟩,⟨(R u121 Z3138 121),Z3446,(R u85 Z1069 85),Z2371⟩,⟨Z4137,Z353,Z2840,Z3792⟩⟩,⟨⟨(R u101 (R u65 Z1698 65) 101),(R u42 Z472 42),Z3974,Z2815⟩,⟨Z4166,Z765,Z3831,(R u65 Z437 65)⟩,⟨(R u65 Z115 65),(R u36 Z2016 36),Z4046,Z3577⟩,⟨Z4101,(R Z2801 u114 114),(R u101 (R Z1904 u69 69) 101),(R u85 Z1108 85)⟩⟩,⟨⟨(R (R Z2698 u84 84) u100 100),(R u121 Z2941 121),Z3878,Z3716⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u20 Z895 20),Z2392,(R u96 Z1539 96)⟩,⟨Z4083,(R u21 Z1085 21),(R u21 Z1133 21),(R u85 Z1105 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u96 Z1582 96),Z88,Z88⟩⟩⟩⟩,⟨⟨⟨⟨(R Z612 u80 80),Z1182,Z1076,Z2400⟩,⟨Z2359,Z3786,Z3651,Z3339⟩,⟨(R (R Z2193 u44 44) u59 59),(R u85 Z1169 85),(R (R Z1312 u28 28) u58 58),(R (R Z589 u28 28) u44 44)⟩,⟨Z2898,(R u21 Z1081 21),Z3761,Z178⟩⟩,⟨⟨(R (R (R u57 Z2929 57) u58 58) u59 59),Z87,(R u101 Z2311 101),Z2170⟩,⟨(R u27 Z528 27),Z2398,Z601,Z3782⟩,⟨Z2897,(R (R Z3233 u59 59) u64 64),Z3226,(R u37 Z1972 37)⟩,⟨(R (R u65 Z34 65) u69 69),Z3201,(R u65 Z434 65),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z1128,Z3093,Z2383,(R u121 Z2109 121)⟩,⟨(R u96 Z1541 96),Z4132,(R u36 (R u20 Z151 20) 36),Z576⟩,⟨Z784,(R u57 Z2923 57),Z4043,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨(R u101 Z2320 101),(R u121 Z2934 121),Z4048,Z1595⟩⟩,⟨⟨Z4161,(R u101 Z2313 101),Z4040,(R Z772 u80 80)⟩,⟨(R Z720 u80 80),Z2435,Z3936,Z4129⟩,⟨Z247,Z3957,(R (R Z1311 u28 28) u58 58),(R u101 Z1995 101)⟩,⟨Z786,(R u96 Z1222 96),Z88,Z88⟩⟩⟩,⟨⟨⟨Z285,(R u27 Z1570 27),(R Z771 u80 80),Z4156⟩,⟨Z2035,(R u27 Z1572 27),Z3876,(R u57 Z2927 57)⟩,⟨(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),Z4167,Z3962,Z4162⟩,⟨(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u85 Z1159 85),(R u50 Z2771 50),(R u96 Z1643 96)⟩⟩,⟨⟨(R u36 Z1825 36),(R u57 (R u50 Z2490 50) 57),Z3984,Z1224⟩,⟨(R u57 Z2928 57),(R u101 (R u65 Z1692 65) 101),Z3644,Z3992⟩,⟨Z3978,Z2402,(R u85 Z1481 85),Z3775⟩,⟨Z792,(R Z349 u69 69),Z2386,Z3653⟩⟩,⟨⟨Z4011,(R Z1313 u58 58),Z486,Z519⟩,⟨Z2011,Z3719,(R u42 Z477 42),Z4131⟩,⟨Z1500,(R Z2641 u123 123),Z3563,(R u42 Z479 42)⟩,⟨Z262,(R u27 Z532 27),Z3827,Z1553⟩⟩,⟨⟨(R Z774 u80 80),(R Z670 u69 69),(R u85 Z1061 85),(R u42 Z478 42)⟩,⟨(R (R Z2880 u52 52) u64 64),(R u36 Z1770 36),Z883,Z4097⟩,⟨Z2841,(R u21 Z1142 21),Z4007,Z4009⟩,⟨(R u1 Z37 1),(R u21 Z1449 21),Z88,Z88⟩⟩⟩,⟨⟨⟨Z3602,Z2812,(R (R Z3258 u123 123) u128 128),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨Z2814,(R (R Z932 u84 84) u114 114),(R Z801 u32 32),(R u1 Z92 1)⟩,⟨(R Z2380 u106 106),Z2811,Z2358,(R u57 (R u42 Z2074 42) 57)⟩,⟨Z781,Z4159,(R u50 Z2548 50),Z2799⟩⟩,⟨⟨Z3550,(R u1 Z415 1),(R Z559 u91 91),Z2594⟩,⟨(R u121 Z3137 121),Z2428,Z3955,Z2418⟩,⟨(R Z800 u32 32),Z334,Z2370,Z3959⟩,⟨(R (R Z3262 u123 123) u128 128),(R u20 Z1201 20),(R u57 (R u42 Z2067 42) 57),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z3514,Z747,Z779,(R u101 Z1997 101)⟩,⟨(R u96 Z1637 96),(R u21 (R u1 Z842 1) 21),Z2429,(R Z2911 u128 128)⟩,⟨(R u96 Z1439 96),Z3415,Z3721,(R u21 Z1083 21)⟩,⟨Z2255,(R u37 (R u21 Z2710 21) 37),(R u96 Z1217 96),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R Z3206 u128 128),Z3825,Z4154,(R u42 Z469 42)⟩,⟨Z3938,(R (R (R Z3181 u46 46) u58 58) u64 64),Z1533,(R (R (R u50 (R Z2562 u34 34) 50) u52 52) u58 58)⟩,⟨Z471,Z1340,(R (R Z3232 u59 59) u64 64),Z3937⟩,⟨(R u85 Z1488 85),Z2842,Z88,Z88⟩⟩⟩,⟨⟨⟨Z3813,Z3322,Z2892,Z1519⟩,⟨(R (R Z2194 u44 44) u59 59),Z2823,(R u96 Z1538 96),(R Z1206 u32 32)⟩,⟨(R Z775 u80 80),(R u121 Z2932 121),Z1496,Z35⟩,⟨(R u101 Z2307 101),(R Z2646 u123 123),(R Z2220 u123 123),Z88⟩⟩,⟨⟨Z2806,Z4008,(R u121 Z2939 121),Z3092⟩,⟨Z3654,Z2838,(R Z644 u5 5),Z3724⟩,⟨Z2886,Z4004,(R (R Z190 u84 84) u100 100),(R Z2909 u128 128)⟩,⟨Z3940,(R Z2642 u123 123),Z4124,Z88⟩⟩,⟨⟨(R Z2644 u123 123),(R u85 Z1111 85),Z594,Z3722⟩,⟨(R u21 (R u1 Z849 1) 21),Z730,Z291,(R u36 Z2028 36)⟩,⟨(R u96 Z1633 96),(R u101 (R u85 Z2746 85) 101),(R u65 Z19 65),(R u65 Z127 65)⟩,⟨(R u101 Z2317 101),(R u1 Z90 1),(R (R u121 Z2945 121) u123 123),Z88⟩⟩,⟨⟨Z3832,Z2365,Z4099,Z3776⟩,⟨Z3427,Z768,(R u96 Z1634 96),(R u20 Z1194 20)⟩,⟨(R u65 Z118 65),Z4003,(R Z1813 u100 100),(R (R Z3100 u123 123) u128 128)⟩,⟨Z3874,Z2700,Z88,Z88⟩⟩⟩⟩⟩,Z88⟩
    exact refute (finish_target 6 217 (init4 good) pNeg okNeg)
