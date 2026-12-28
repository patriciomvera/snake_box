import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2754799 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 16711868569) (lf 3293443)) (node (node (lf 113809185431687) (lf 138554572243056) (lf 113809185431687) (lf 113809185431687)) (lf 136351858458776) (lf 1843297) (lf 3408183)) (node (lf 712711) (lf 12752191664) (lf 1135037413930401964) (lf 3408231)) (node (lf 10625756950164884652048) (lf 6375989319) (lf 17114800375) (lf 10201096216))) (node (node (node (lf 4630683653) (lf 1597547) (lf 4630683653) (lf 4630683653)) (lf 12819226767) (lf 14967087323) (lf 3244303)) (node (lf 936845489248256140) (lf 33538661785629) (lf 195720318304324) (lf 3547567)) (node (lf 87421711769747) (lf 56630687948871) (lf 140203907735759) (lf 3359091)) (node (lf 99517413499013) (lf 53331750412305) (lf 8523849851) (lf 13423050780))) (node (node (node (lf 9597689991) (lf 16913072252) (lf 9597689991) (lf 9597689991)) (lf 1080961229026328720) (lf 69825498701915) (lf 3375389)) (node (lf 3556941843) (lf 12684992669) (lf 9076843046387410583718) (lf 3391829)) (node (lf 121506572181645) (lf 15638077641) (lf 132507192107185) (lf 3391869)) (node (lf 162730942447624) (lf 132506252353741) (lf 1711436586065690684) (lf 126454441230366))) (node (node (node (lf 84122371432581) (lf 139653010145376) (lf 84122371432581) (lf 84122371432581)) (lf 11363464594523139899412) (lf 123710025195735) (lf 3260715)) (node (lf 99516339658901) (lf 12819325087) (lf 1925347) (lf 3318163)) (node (lf 122056462254222) (lf 5436448837) (lf 2007251) (lf 98965710602256)) (node (lf 3288703013) (lf 22817685524) (lf 1720444884026638398) (lf 15033172003)))) (node (node (node (node (lf 1204359) (lf 136351522422836) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 16711753881) (lf 3449251)) (node (node (lf 113810124955783) (lf 139654889193596) (lf 113810124955783) (lf 113810124955783)) (lf 8254906427) (lf 193520556818464) (lf 3391803)) (node (lf 1677893641) (lf 581699) (lf 62129856897071) (lf 3178861)) (node (lf 811043) (lf 6375989263) (lf 17114783959) (lf 123155503644696))) (node (node (node (lf 11074084997) (lf 16644595832) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 16846119067) (lf 3211543)) (node (lf 172051) (lf 11658617006051033448476) (lf 1892455) (lf 3342663)) (node (lf 981886983818403986) (lf 118211393167559) (lf 8855513644349823500462) (lf 3539315)) (node (lf 6912598055) (lf 62128917192721) (lf 8523833403) (lf 10469859356))) (node (node (node (lf 13355835527) (lf 14362173526) (lf 13355835527) (lf 13355835527)) (lf 483379) (lf 53332690001951) (lf 3178785)) (node (lf 29138736029701) (lf 139100905971885) (lf 132506789404873) (lf 3539285)) (node (lf 990895282651824268) (lf 745551) (lf 1085498367650955440) (lf 3506557)) (node (lf 385059) (lf 123709085524113) (lf 1139548161054703836) (lf 136350046027806))) (node (node (node (lf 1155085) (lf 136354877866086) (lf 1155085) (lf 1155085)) (lf 9002857885867424759956) (lf 140202833862863) (lf 3178801)) (node (lf 810731505810817156) (lf 17114325151) (lf 7584194637) (lf 3440993)) (node (lf 18144022470681) (lf 5167947789) (lf 2023635) (lf 123154966773776)) (node (lf 7315234853) (lf 1761367) (lf 1148555360443678942) (lf 1925283)))) (node (node (node (node (lf 1597587) (lf 1638595) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 136353804779672) (lf 3383707)) (node (lf 44531361882121) (lf 12819325083) (lf 15101305041) (lf 3244349)) (node (lf 10268876937) (lf 1630403) (lf 69826438291503) (lf 3309935)) (node (lf 1859747) (lf 14966972615) (lf 3080313) (lf 131951596797976))) (node (node (node (lf 13221666949) (lf 17047249022) (lf 13221666949) (lf 13221666949)) (lf 7583703085) (lf 139103053766813) (lf 3408153)) (node (lf 10403094675) (lf 12685107357) (lf 1612349146651181094) (lf 3293515)) (node (lf 33537319477275) (lf 127008023109831) (lf 62129856946225) (lf 3424633)) (node (lf 6912598055) (lf 123709085573321) (lf 16980598971) (lf 138548935098396))) (node (node (node (lf 1140924423) (lf 138552827412566) (lf 1140924423) (lf 1140924423)) (lf 12550824083) (lf 69825364451415) (lf 3375401)) (node (lf 1946329093) (lf 4228341791) (lf 136355549880520) (lf 3490135)) (node (lf 6375612447) (lf 1925325) (lf 1007667) (lf 3408255)) (node (lf 1532077) (lf 1728595) (lf 9335178535360133824700) (lf 12080930868))) (node (node (node (lf 95118293082253) (lf 16108052592) (lf 95118293082253) (lf 95118293082253)) (lf 4228276263) (lf 122610245099679) (lf 3326257)) (node (lf 253977) (lf 12819341497) (lf 8389501005) (lf 3539297)) (node (lf 53328528793625) (lf 14027432077) (lf 2056371) (lf 136349106503696)) (node (lf 12685025453) (lf 14967038163) (lf 1148553160883421374) (lf 16912449571)))) (node (node (node (node (lf 1409359877) (lf 15033983072) (lf 1409359877) (lf 1409359877)) (lf 16040468655) (lf 8255168603) (lf 3178765)) (node (lf 82209907429036952849072140) (lf 1548349) (lf 1053968771877191842) (lf 3211583)) (node (lf 32437673631771) (lf 630853) (lf 110621361574202983892762670) (lf 3441009)) (node (lf 3557072901) (lf 16040714383) (lf 16712130793) (lf 86871887822876))) (node (node (node (lf 4764803079) (lf 1638507) (lf 4764803079) (lf 4764803079)) (lf 16174686383) (lf 139103053652125) (lf 3522841)) (node (lf 1220629) (lf 139100906021021) (lf 135805189808295) (lf 3260753)) (node (lf 10477894764999764770828) (lf 8486430125394151096454) (lf 1657386792662171696) (lf 3539321)) (node (lf 3288653833) (lf 132505178595473) (lf 68727732019261) (lf 13087522846))) (node (node (node (lf 9739988966106397196292) (lf 15772418144) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 33538661720085) (lf 52232641437727) (lf 3522857)) (node (lf 86321931657363) (lf 8523341871) (lf 876643) (lf 3440987)) (node (lf 6375858207) (lf 1794243) (lf 1666398938913718322) (lf 83572547584016)) (node (lf 1532067) (lf 14698602707) (lf 69826438225983) (lf 1638435))) (node (node (node (lf 918828892453707908) (lf 16913358972) (lf 918828892453707908) (lf 918828892453707908)) (lf 170428463464486) (lf 140202699579551) (lf 3473717)) (node (lf 253971) (lf 104466222612656) (lf 139104396091565) (lf 3457381)) (node (lf 53328528777233) (lf 1695823) (lf 9224480056518695862450) (lf 86871619387416)) (node (lf 11611185293) (lf 16711950551) (lf 3195139) (lf 13087703092))))) (node (node (node (node (node (lf 1106053) (lf 12080472116) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 16711950537) (lf 3326211)) (node (node (lf 96217938927759) (lf 139654083887216) (lf 96217938927759) (lf 96217938927759)) (lf 4228358203) (lf 53332689952801) (lf 3424567)) (node (lf 10256777031044749737990) (lf 12617973936) (lf 1957999) (lf 3424615)) (node (lf 303139) (lf 7449731143) (lf 16712130791) (lf 13087473688))) (node (node (node (lf 4630814725) (lf 16107044931) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 14832853147) (lf 3522833)) (node (lf 936845489248256136) (lf 68723570810925) (lf 195720318304292) (lf 3211591)) (node (lf 102815008792731) (lf 56630687883271) (lf 140203907735727) (lf 3391859)) (node (lf 94569074278532) (lf 62127843434513) (lf 8389615707) (lf 117658213859356))) (node (node (node (lf 11208302727) (lf 17047289982) (lf 11208302727) (lf 11208302727)) (lf 1466419) (lf 53332690034719) (lf 3440925)) (node (lf 15944596496389) (lf 16980091053) (lf 9076870068535266164902) (lf 3424597)) (node (lf 846763051944411276) (lf 15638012041) (lf 1085498367919587536) (lf 3416479)) (node (lf 162730942431240) (lf 123709085556881) (lf 208915598770236) (lf 10604077086))) (node (node (node (lf 110510650499205) (lf 15435915366) (lf 110510650499205) (lf 110510650499205)) (lf 1387141674136010772) (lf 140202833862875) (lf 3309867)) (node (lf 99516071190661) (lf 17114325179) (lf 2056427) (lf 3342687)) (node (lf 122058542669978) (lf 7315529805) (lf 2007219) (lf 13087408144)) (node (lf 4094042157) (lf 186922480205844) (lf 14093884496544365527102) (lf 15033720928)))) (node (node (node (node (lf 1335431) (lf 138550545711156) (lf 1335431) (lf 1335431)) (lf 3154436111) (lf 136354475983048) (lf 3457285)) (node (lf 927837190414786694) (lf 8254873627) (lf 1585320401457250336) (lf 3440955)) (node (lf 2214797321) (lf 680003) (lf 69826572574799) (lf 3309933)) (node (lf 1351843) (lf 14027448519) (lf 16577781975) (lf 126454038577176))) (node (node (node (lf 10000375941) (lf 16912449603) (lf 10000375941) (lf 10000375941)) (lf 3288719377) (lf 9224371956933029675162) (lf 3277079)) (node (lf 221203) (lf 11658900734477227884572) (lf 61029808365639) (lf 3162443)) (node (lf 981886983952621714) (lf 127007486189767) (lf 9372026984762365821102) (lf 3252619)) (node (lf 319495) (lf 12396716473473078771788) (lf 8255135803) (lf 15771861020))) (node (node (node (lf 13356032135) (lf 15772336214) (lf 13356032135) (lf 13356032135)) (lf 417811) (lf 69825498701903) (lf 3211553)) (node (lf 1677893637) (lf 139100905971869) (lf 136904835915977) (lf 3359063)) (node (lf 1302559) (lf 876623) (lf 1085497268139327664) (lf 3539325)) (node (lf 483375) (lf 132505178546321) (lf 1139548161054703804) (lf 138549069316126))) (node (node (node (lf 9887797121270329483268) (lf 138553901154406) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 9002839869819446395028) (lf 123710025097375) (lf 3211569)) (node (lf 2080579603) (lf 140200551866527) (lf 7584194605) (lf 3473761)) (node (lf 18144022470673) (lf 7315496973) (lf 2023603) (lf 9664552976)) (node (lf 4094009357) (lf 5839151175) (lf 1148555360443678910) (lf 16107462768)))) (node (node (node (node (lf 873787397950718084) (lf 14362001475) (lf 873787397950718084) (lf 873787397950718084)) (lf 91277957943850287122137102) (lf 136354475868312) (lf 3178761)) (node (lf 44533509398541) (lf 12550824091) (lf 123709958095056) (lf 3277117)) (node (lf 12416393365) (lf 1728707) (lf 69826438094895) (lf 3342703)) (node (lf 1351717) (lf 13893165199) (lf 3080313) (lf 136349643374616))) (node (node (node (lf 13221798021) (lf 14362935382) (lf 13221798021) (lf 13221798021)) (lf 7583703057) (lf 139103322218701) (lf 3424537)) (node (lf 12013756563) (lf 16980091067) (lf 1612345298024710182) (lf 3342667)) (node (lf 33537051025429) (lf 118211393151111) (lf 62129856716849) (lf 3449251)) (node (lf 95668720124038) (lf 132505178595529) (lf 17114816731) (lf 139648446742556))) (node (node (node (lf 1677795335) (lf 139652339056726) (lf 1677795335) (lf 1677795335)) (lf 837768498751226002) (lf 52232909938719) (lf 3408169)) (node (lf 3557007381) (lf 8523341883) (lf 1925227) (lf 3539287)) (node (lf 52231030448159) (lf 1695939) (lf 811091) (lf 3441023)) (node (lf 1925293) (lf 712787) (lf 1139544861982818492) (lf 548899))) (node (node (node (lf 112710479126669) (lf 16643981419) (lf 112710479126669) (lf 112710479126669)) (lf 516147) (lf 140202699612319) (lf 3375413)) (node (lf 5838725145) (lf 12819341489) (lf 8389500973) (lf 3375461)) (node (lf 53328528793617) (lf 15906611405) (lf 1859795) (lf 138548129792016)) (node (lf 11879686285) (lf 14967038151) (lf 9408965512754617893054) (lf 16912769148)))) (node (node (node (node (lf 2483101701) (lf 15436636262) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 6376087579) (lf 3244301)) (node (lf 97316511015049) (lf 33539064504349) (lf 7315677253) (lf 3277119)) (node (lf 10404224882845128286226) (lf 565253) (lf 140203907735783) (lf 3457393)) (node (lf 434213) (lf 8781650092566125265038) (lf 136905775456441) (lf 10940022812))) (node (node (node (lf 319495) (lf 1925320) (lf 319495) (lf 319495)) (lf 11879686289) (lf 1008927827197264028) (lf 3244315)) (node (lf 1677893651) (lf 12685058221) (lf 9076870068535266394310) (lf 3293521)) (node (lf 10478020867438799962132) (lf 14027399367) (lf 1657386792661942320) (lf 3187075)) (node (lf 3288637449) (lf 123709085556937) (lf 208915598884972) (lf 13423067166))) (node (node (node (lf 84122371432583) (lf 131956428636256) (lf 84122371432583) (lf 84122371432583)) (lf 1387141674136125476) (lf 69825364418591) (lf 3162411)) (node (lf 99516071190675) (lf 8523341855) (lf 1007723) (lf 3490139)) (node (lf 105014032031887) (lf 1925339) (lf 2023669) (lf 85771570872336)) (node (lf 1925307) (lf 14430134419) (lf 1720444884832075870) (lf 1638563))) (node (node (node (lf 9961593105864873598982) (lf 17046683755) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12416622745) (lf 140202699514015) (lf 3506485)) (node (lf 712723) (lf 104466222612656) (lf 132507057627309) (lf 3506533)) (node (lf 53328528744465) (lf 5436465223) (lf 16980582645) (lf 10200834072)) (node (lf 15906218149) (lf 15101255833) (lf 3227907) (lf 13423247412))))) (node (node (node (node (node (lf 1335429) (lf 15772057652) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 15101141145) (lf 3350935)) (node (node (lf 113810124972175) (lf 138555109113976) (lf 113810124972175) (lf 113810124972175)) (lf 4094124083) (lf 193520556818512) (lf 3473719)) (node (lf 1253401) (lf 1597507) (lf 69826572574823) (lf 3457383)) (node (lf 319523) (lf 5302181903) (lf 16712130775) (lf 13423018008))) (node (node (node (lf 78582687194285503361908741) (lf 16107724912) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 16040452239) (lf 14967070875) (lf 3178773)) (node (lf 936845489248239752) (lf 68723570810909) (lf 195719646969892) (lf 3227975)) (node (lf 120407194837147) (lf 12027664488512300269574) (lf 140203773452495) (lf 3424627)) (node (lf 1368103) (lf 62128917192781) (lf 8389615675) (lf 123155772080156))) (node (node (node (lf 13355786375) (lf 123159664394326) (lf 13355786375) (lf 13355786375)) (lf 434227) (lf 53332690001999) (lf 3490077)) (node (lf 29139004497941) (lf 16980091037) (lf 9076870067985174806694) (lf 3473749)) (node (lf 990895282651873428) (lf 8560226109437932765320) (lf 1085498367919587504) (lf 3441021)) (node (lf 385069) (lf 132505178579089) (lf 139105067180253) (lf 15771877406))) (node (node (node (lf 110511187435657) (lf 15772467302) (lf 110511187435657) (lf 110511187435657)) (lf 6936804533563976614036) (lf 140202833862871) (lf 3326251)) (node (lf 99516339626117) (lf 12819226783) (lf 1941613) (lf 3375457)) (node (lf 999903581552459918) (lf 5436448781) (lf 2056439) (lf 13422952464)) (node (lf 7315267629) (lf 186922480205844) (lf 140204310388927) (lf 15436374118)))) (node (node (node (node (lf 1597575) (lf 139650057355316) (lf 1597575) (lf 1597575)) (lf 7449468967) (lf 123159665246360) (lf 3514795)) (node (lf 927837191354310790) (lf 94905178124558541550665754) (lf 193520556703776) (lf 3522875)) (node (lf 18143619751945) (lf 811075) (lf 69826572574767) (lf 3342701)) (node (lf 1368227) (lf 14966989007) (lf 2039929) (lf 10201423896))) (node (node (node (lf 11074117765) (lf 16913031292) (lf 11074117765) (lf 11074117765)) (lf 7583703087) (lf 139103322218715) (lf 3326231)) (node (lf 417811) (lf 11658900734476825231388) (lf 61029808365607) (lf 3195211)) (node (lf 1286173) (lf 127008023060679) (lf 1974385) (lf 3375481)) (node (lf 843815) (lf 12396644407632502292496) (lf 17114833147) (lf 131951865233436))) (node (node (node (lf 891803995215036551) (lf 131955757547606) (lf 891803995215036551) (lf 891803995215036551)) (lf 12550840499) (lf 53332689936415) (lf 3244321)) (node (lf 3556974613) (lf 139100905906333) (lf 136905372803273) (lf 3408215)) (node (lf 34636831121435) (lf 12175328519692063703106) (lf 1007715) (lf 3359103)) (node (lf 10994736881380318609442) (lf 132506252353681) (lf 1139548161054572732) (lf 139648580960286))) (node (node (node (lf 9887797121271134789636) (lf 139653412798566) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 9002857884217955877012) (lf 140202833862815) (lf 3244337)) (node (lf 204819) (lf 140200551768223) (lf 68727060930637) (lf 3490145)) (node (lf 53328528793629) (lf 14832771277) (lf 2056419) (lf 15771762704)) (node (lf 7315365933) (lf 6376054855) (lf 1148555360443547838) (lf 16643981347)))) (node (node (node (node (lf 1089541) (lf 14362894422) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 1794139) (lf 3211529)) (node (lf 82208726765350394861289480) (lf 16845856923) (lf 1859683) (lf 3309885)) (node (lf 101165338624136) (lf 1859779) (lf 110620845065368920025317422) (lf 3375473)) (node (lf 3557138469) (lf 16040845519) (lf 3080313) (lf 138548666662936))) (node (node (node (lf 1105927) (lf 15034024032) (lf 1105927) (lf 1105927)) (lf 11216124826914795126800) (lf 123709890863261) (lf 3473689)) (node (lf 14161240211) (lf 103916399665309) (lf 128108608413863) (lf 3178833)) (node (lf 33537319477269) (lf 127008023044231) (lf 62129722499121) (lf 3473785)) (node (lf 3288653861) (lf 114912858284177) (lf 17114816699) (lf 10940039198))) (node (node (node (lf 1677795333) (lf 126458870415456) (lf 1677795333) (lf 1677795333)) (lf 1482805) (lf 69825364451359) (lf 3424553)) (node (lf 3556941829) (lf 69823216705567) (lf 893035) (lf 3359067)) (node (lf 6375596059) (lf 1794255) (lf 811059) (lf 3506559)) (node (lf 1532079) (lf 745555) (lf 2089087) (lf 1335363))) (node (node (node (lf 112711552868493) (lf 16644923512) (lf 112711552868493) (lf 112711552868493)) (lf 417831) (lf 140202699579599) (lf 3391797)) (node (lf 204807) (lf 12819308721) (lf 110016824881924623630434348) (lf 3391845)) (node (lf 18143888220177) (lf 14832738445) (lf 1859763) (lf 139647641436176)) (node (lf 15906250925) (lf 1108007568553951430) (lf 3162371) (lf 17046986878)))) (node (node (node (node (lf 4630585349) (lf 876611) (lf 4630585349) (lf 4630585349)) (lf 11745419407) (lf 8255135771) (lf 3326221)) (node (lf 792713258540826760) (lf 68723570860085) (lf 6644342821) (lf 3309887)) (node (lf 10404368998033204142098) (lf 112163408068740) (lf 132507192058063) (lf 3482023)) (node (lf 303109) (lf 1712209) (lf 1121531563521933496) (lf 98966515908636))) (node (node (node (lf 581639) (lf 16107765872) (lf 581639) (lf 581639)) (lf 16174686381) (lf 1826911) (lf 3277083)) (node (lf 29139004465171) (lf 12685058205) (lf 9076870068535266394278) (lf 3342673)) (node (lf 10478020867438799912972) (lf 15638012103) (lf 1657386792527724592) (lf 3219847)) (node (lf 162730942447652) (lf 132505178579145) (lf 1711436586065690684) (lf 117658348077086))) (node (node (node (lf 110510650499207) (lf 136354475212896) (lf 110510650499207) (lf 110510650499207)) (lf 1387141674136125460) (lf 105784551419033653416149022) (lf 3195179)) (node (lf 99516339626131) (lf 69823216607263) (lf 1941739) (lf 3211615)) (node (lf 122606218076303) (lf 1053962173398220994) (lf 2056437) (lf 86871082516496)) (node (lf 1053944579064430754) (lf 5570600981) (lf 1720444884832075838) (lf 14362001443))) (node (node (node (lf 87420906365063) (lf 17047576702) (lf 87420906365063) (lf 87420906365063)) (lf 16711622837) (lf 9371954918371161194702) (lf 3522869)) (node (lf 253959) (lf 12752224440) (lf 139104127393965) (lf 3539301)) (node (lf 10625473221738958618640) (lf 6376005711) (lf 16712114357) (lf 10939990040)) (node (lf 15906349229) (lf 16711868617) (lf 3252619) (lf 117659824472116))))) (node (node (node (node (node (lf 1597573) (lf 131953475846196) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 16711950489) (lf 3416479)) (node (node (lf 96217938911367) (lf 139654620758136) (lf 96217938911367) (lf 96217938911367)) (lf 8254890043) (lf 1585320401457250336) (lf 3522871)) (node (lf 2214797333) (lf 565315) (lf 62129856897103) (lf 3539303)) (node (lf 417827) (lf 7449862223) (lf 17114783975) (lf 117657945423896))) (node (node (node (lf 10000343173) (lf 16643981379) (lf 10000343173) (lf 10000343173)) (lf 8781505959783715618958) (lf 14698569883) (lf 3227925)) (node (lf 1204243) (lf 68723570745373) (lf 195720318058532) (lf 3293511)) (node (lf 102815008776339) (lf 12027736546106338197510) (lf 140203773452463) (lf 3506547)) (node (lf 385063) (lf 53331750395921) (lf 8523833435) (lf 126454307012636))) (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 3959857203) (lf 69825498701911) (lf 3522845)) (node (lf 1946361877) (lf 103915996946589) (lf 136905372803303) (lf 3490133)) (node (lf 990895282651873420) (lf 745549) (lf 1085498367919390896) (lf 3473789)) (node (lf 483373) (lf 132506252353737) (lf 139104664527069) (lf 131951999451166))) (node (node (node (lf 900799099506311300) (lf 131956831289446) (lf 900799099506311300) (lf 900799099506311300)) (lf 9002857885867424759972) (lf 123710025162911) (lf 3457327)) (node (lf 702645114753925252) (lf 17114325167) (lf 8389533805) (lf 3408225)) (node (lf 122058542669966) (lf 7315497029) (lf 2023651) (lf 117657408552976)) (node (lf 4094009381) (lf 22817570836) (lf 140203773386943) (lf 1335403)))) (node (node (node (node (lf 1335443) (lf 1638467) (lf 1335443) (lf 1335443)) (lf 4228243471) (lf 136354475983000) (lf 3547567)) (node (lf 1187857) (lf 12819341499) (lf 15101321437) (lf 3178813)) (node (lf 1261025489527668744) (lf 1614019) (lf 69826438291535) (lf 3285391)) (node (lf 1466531) (lf 16040730831) (lf 3080313) (lf 15771828248))) (node (node (node (lf 11074183301) (lf 17046683715) (lf 11074183301) (lf 11074183301)) (lf 3288702993) (lf 123709890977949) (lf 3375385)) (node (lf 679955) (lf 12685107381) (lf 1612349146651181126) (lf 3244363)) (node (lf 18143888236565) (lf 118210990497927) (lf 62129856946257) (lf 3408249)) (node (lf 6912532487) (lf 12396716465226540220432) (lf 16980599003) (lf 136349911810076))) (node (node (node (lf 1122313) (lf 136353804124246) (lf 1122313) (lf 1122313)) (lf 12148170899) (lf 69825498701855) (lf 3326241)) (node (lf 29139004465157) (lf 1564735) (lf 131957033582792) (lf 3424599)) (node (lf 4228128799) (lf 1679555) (lf 1007699) (lf 3383707)) (node (lf 1433773) (lf 8855446076609906966728) (lf 1139548160517701820) (lf 12080021539))) (node (node (node (lf 86321394720901) (lf 16107044971) (lf 86321394720901) (lf 86321394720901)) (lf 9002857885867424645268) (lf 140202699612375) (lf 3309873)) (node (lf 2080579591) (lf 1144019321196232862) (lf 68727060930605) (lf 3514795)) (node (lf 18144022437905) (lf 15906513101) (lf 2056403) (lf 131951059927056)) (node (lf 11879686309) (lf 1540282755446358086) (lf 1148555359906676926) (lf 16644333688)))) (node (node (node (node (lf 872488965) (lf 15033172035) (lf 872488965) (lf 872488965)) (lf 12819243183) (lf 6376087635) (lf 3326217)) (node (lf 82209907356971112272592904) (lf 9224227824150620029082) (lf 843875) (lf 3326269)) (node (lf 1269787) (lf 1613893) (lf 110621361578709332567638062) (lf 3408241)) (node (lf 368677) (lf 14966972559) (lf 3080313) (lf 139648178307096))) (node (node (node (lf 73735) (lf 15436677222) (lf 73735) (lf 73735)) (lf 11879702673) (lf 139103322218653) (lf 3490073)) (node (lf 945853788618653843) (lf 139100906021045) (lf 131407143297191) (lf 3244369)) (node (lf 33537050976269) (lf 7896134315035445444742) (lf 1657386792662171728) (lf 3506553)) (node (lf 2617548809) (lf 123709085573265) (lf 2072701) (lf 98966650126366))) (node (node (node (lf 1677860873) (lf 15033262176) (lf 1677860873) (lf 1677860873)) (lf 33538661834773) (lf 69825364418639) (lf 3457321)) (node (lf 83417800140907063963435012) (lf 4228243487) (lf 909419) (lf 3391835)) (node (lf 6375596047) (lf 1925327) (lf 679987) (lf 3539327)) (node (lf 1925295) (lf 679955) (lf 69827243663423) (lf 1597603))) (node (node (node (lf 918828891648401540) (lf 16912449643) (lf 918828891648401540) (lf 918828891648401540)) (lf 516135) (lf 122609976598687) (lf 3424565)) (node (lf 712729) (lf 12685090993) (lf 139104396091597) (lf 3424613)) (node (lf 53328528777241) (lf 15906480269) (lf 1728691) (lf 85772107743256)) (node (lf 12684992677) (lf 15101255881) (lf 3187075) (lf 12080144436)))) (node (node (node (node (lf 2483200005) (lf 1925187) (lf 2483200005) (lf 2483200005)) (lf 16040452263) (lf 12765696389844703002650) (lf 3211535)) (node (lf 936828446616682632) (lf 68723570860061) (lf 7315431461) (lf 3350935)) (node (lf 10404369013426501148690) (lf 1630279) (lf 132507192058031) (lf 3539313)) (node (lf 3557072901) (lf 62128917192783) (lf 2056315) (lf 13087506460))) (node (node (node (lf 4765048839) (lf 16644636792) (lf 4765048839) (lf 4765048839)) (lf 16174686353) (lf 53332690034775) (lf 3326235)) (node (lf 1946329107) (lf 16980091061) (lf 8781695141208057757862) (lf 3375445)) (node (lf 121506572230797) (lf 13490512009) (lf 132507192107241) (lf 3375485)) (node (lf 162730271342600) (lf 114912724066449) (lf 208915598884924) (lf 123155906297886))) (node (node (node (lf 110511187370119) (lf 138553498501216) (lf 110511187370119) (lf 110511187370119)) (lf 1387137825643986964) (lf 105785658223678075989245982) (lf 3244331)) (node (lf 86321931657349) (lf 11732696719070832476190) (lf 1958123) (lf 3244383)) (node (lf 104464276209806) (lf 1679437) (lf 2007267) (lf 10939924496)) (node (lf 1417261) (lf 22817685572) (lf 1720444884831944766) (lf 14362632278))) (node (node (node (lf 96216999387271) (lf 136355548954736) (lf 96216999387271) (lf 96216999387271)) (lf 16711622809) (lf 8265145767599913156766) (lf 3359031)) (node (lf 712735) (lf 12752224432) (lf 1080994218401956012) (lf 3359079)) (node (lf 10625756950164884652056) (lf 7449747535) (lf 16980549813) (lf 98966247473176)) (node (lf 15906218125) (lf 14430052505) (lf 3260675) (lf 123157382692916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18cc445c7330dd1 0x9942b1826e911b 0x223e2d085de84cb 0x153c1ef489185b6) (w 0xb9c0ee48938b76 0x153c2ef489585c6 0x22663a186f4912f 0x173e2e9855d0b9d)) (q (w 0x174e12280cd04b9 0x226e15e827b04d1 0x19fa44ec74f0d95 0x1d0c3a0489f8e9e) (w 0x16ec451c6e71143 0x69c13c48a58912 0x17f432f81cd05b2 0x22a453c0010bf6))) (q (q (w 0x15d425e48a9844a 0x14142ee48ab8ad6 0x15a42b785e8915b 0x22c61e983e0915f) (w 0x1cfc459c74f0e99 0x22de2df85df116b 0x1c5a45cc5a108b6 0x31412e48bb9142)) (q (w 0x15f42bf8884917b 0xb8417281dc917f 0x230e24b84ae9183 0x231620484071069) (w 0x231e42e8405107d 0x100c3c448c9918a 0x232e46487930f0a 0x164c3a6874f0e59)))) (q (q (q (w 0x233e2d685cc919b 0x2346365874f0d7d 0x234e33b87330c85 0x233a46ac73d0d59) (w 0x1b9246bc2bf0afe 0x236e3a688d98e9e 0x1c8630887210ab1 0x211246ec7330ced)) (q (w 0x20ca46fc83507fe 0x237c1fd88e1880a 0x136197804c91bf 0x1b9c197c7430d81) (w 0x236646c86ca91c7 0x98609e88d304c1 0x1bb246cc8d907dd 0xa2c08f48e58dde))) (q (q (w 0x1ccc361428b883a 0x4f41f28643083b 0x210c202886091cf 0x1eec20287be91d3) (w 0x23b62d685ca91d7 0x2022477c74f0e7d 0x9e2478c7fb0812 0x9e2105c20f0416)) (q (w 0x91412f420f8cfe 0x16042c288528cff 0x1c563a7871491e7 0x1c5a322c60d0c89) (w 0x183439b48f58e86 0x1ac2376c6ed0b26 0x7341a686630dc2 0x15fc2bd880891ef))))) (q (q (q (q (w 0x20fc2be87fa91f3 0x15fc15f85cc91f7 0x23fe174830091fb 0x19960e686050cc9) (w 0x240633a87430e5d 0x241633f89038b26 0x1732483c2e902cd 0x772484c2cb0afe)) (q (w 0x1814316490b8b62 0x24360f781dc8c5b 0x4a487c7430ce9 0x173a414c7ef1052) (w 0x244e21c891189ee 0x245636386ef0cf5 0x24661f1891784be 0x246e1ff8409109d))) (q (q (w 0x246c41f84011065 0x2476471848c9237 0xf9a1f2c55707c9 0x1bbc363491d923a) (w 0x24862c0859c923f 0x1cba491c7330e61 0x1d3c37f4925865e 0x177a494c6f3124f)) (q (w 0x16bc215492b8b4e 0x24be218835c925b 0x1d32331c6630399 0x1d362ee87158e2a) (w 0x241a498c9250b1d 0x1ee4009490788da 0xb1418147b98f6a 0xcc419588329267)))) (q (q (q (w 0x24de46e8744926b 0x31415285bf04ba 0x24ee39987449273 0x16f249ec4e70b85) (w 0x91412d493f916a 0x19d43a186529283 0x109423e4943837a 0x59c0af8391128b)) (q (w 0x25262ab825c928f 0x1a0a4a5c5ad0bd1 0x9e4341c7530e66 0x1cac2fd494d8bbe) (w 0x2546000865f129f 0x19524a9c2c903b9 0xadc4a949558e66 0x44a786ae92a7))) (q (q (w 0x1cfc2dd494f869a 0x228c2df49578c22 0xfba4adc48d12b3 0x10c4215495d888e) (w 0x91413c442b824a 0xae416681dc92bf 0xb3621c892e8573 0x180a497c8db0bbd)) (q (w 0x154c25046038c0a 0x181c36086f507be 0x181c37384888c0b 0x25860cd81bc8deb) (w 0xf8a4b1c5a10b75 0x34c1f049658aa6 0xd7427e81dc92cf 0x173c2e685af0b62)))))) (q (q (q (q (q (w 0xbfa166c2cd0572 0x25a610d8215058a 0xb363c7818d059a 0x139427385430f21) (w 0xb343ca85a10b76 0xc44206832b0676 0xfa425b84b50902 0x1afc4b387770e7e)) (q (w 0x111c1f786cb0c22 0x1562166c3d3063e 0xf841ef82570936 0x1e542d085bf0b76) (w 0x1cfc35f82cd0af6 0x181c39186cb0c22 0xc7c22383ef0d9a 0x9f42ce42cd87a6))) (q (q (w 0xb343bf896b8afa 0x16fa166c4b50b06 0x66c253496d8b42 0x1e1c196878492df) (w 0x1232166c797059a 0x8540d948a39146 0x25ce10d81b292e3 0x25cc2f849758bd6)) (q (w 0xf4c3c383f312ef 0x255a4bcc04b031a 0xfbc3c886cb09ce 0xcdc3c3833b0a92) (w 0x10f41c883f30b3e 0x86c10a85f10bd6 0x63418f83110366 0x12dc16689790096)))) (q (q (q (w 0x6ca4abc4b50b06 0x25ee0258979831a 0x16b44ba497d8436 0x25fe025818d12eb) (w 0xb344bf89570f29 0x1222166c4b70b06 0x6344b948d991b2 0x19d40bd86f492af)) (q (w 0x155c1e9825f0ece 0x85417f46f5819a 0xa640c681b312ff 0x183433d824504ba) (w 0x260606683e10d8e 0x8540cd80a30de9 0x6344c081b3043a 0x260614c82fe8deb))) (q (q (w 0x1b2c308873f0b7e 0x9f43fe83d307de 0x26161e983ee9307 0x1bd40d982151305) (w 0xfcc206833f0676 0x17ac2ae859f0b3a 0x160c18f843d12fa 0x12d4025818d0902)) (q (w 0x160c4bb82cd096e 0xcee25b804b031a 0x17c219fc9590911 0x16d40ee46f587e6) (w 0x18e6307863892ef 0xc0c18082c11181 0x260e1d4848a92fb 0x1d124c3c0c70f39))))) (q (q (q (q (w 0x153c1f04989883a 0x18343a286c70b7e 0x19de33b867b0c12 0x17ee2fe85fb0001) (w 0xf82107c611041d 0x1d142ab86090d86 0x17f633b85bf04ba 0xf4c429832d1085)) (q (w 0x19ec30686c707c2 0x334122819b04be 0x16ea304c2cd0676 0x66c12f460d89ce) (w 0xf84468895c8d87 0x155c1f048d187a6 0x1b044c6c25f1317 0x86c4bf498f8cea))) (q (q (w 0x12c0c681b312ff 0x18242d085fd0532 0x1402304c2cd019a 0x26462a2854906de) (w 0x6fa4c9c12302c5 0x12242dd810d093e 0x1afc372873f07be 0x257436586110ca2)) (q (w 0x1ff41e9844711a2 0x23ec406832d0b42 0x69418f858d0afa 0x265614c85be91f7) (w 0x184439f81b312fe 0x1ff41e9895d0d96 0x63418f87fb065a 0x20f24cbc5a10096)))) (q (q (q (w 0x9f44cb499989ce 0xcec30488fb0b3a 0x265e25a8583059a 0x16744cb827d1019) (w 0xb3419d860911f6 0x1c4a19dc4b50b06 0xd9c2dd46098cca 0x1956445865491f7)) (q (w 0x1a1a32cc60f0cb1 0x48c0a346878c1e 0x265e066867e9117 0x732307c60f0cf9) (w 0x31c087495192a2 0x267627285ba9337 0x73233bc67704b9 0x155413c465f8cbe))) (q (q (w 0x26864c483e0933f 0x153c2dd49a38b76 0x1afc39f89a587c2 0x26a62a684a0934f) (w 0x772357c6af0699 0xad40ee49ab855e 0x153c2df42b5858e 0x181c360874107be)) (q (w 0x1c6e38e871a8d83 0x123429e89ad8dd6 0x19d43a18630935f 0x31c3d04675821e) (w 0x7de0fb82689363 0x261a4d9c0cd04bd 0x2cc1294987819a 0x94e1d487648167))))))) (q (q (q (q (q (q (w 0x86c07881670f75 0x6341f981b3043a 0x26d6166832d0096 0x177a4dbc5830b39) (w 0xcbc31849b98aa2 0x17dc2fa80009377 0x17de15e87b08beb 0x26d442880f70599)) (q (w 0x195e38e8656937b 0x138c4bb49bf8c6a 0x60c0c389b292ef 0x270e1d487669383) (w 0x1d9a4e2c43d0911 0xcec4de49c780ae 0x3340cd898e8677 0x18ce3998632931f))) (q (q (w 0x25c24dec5ad0bd5 0xf4c4ae4971831a 0x3dc4ba88529393 0x261c1f04975831a) (w 0x1b2c30886bf12d2 0x59a308c3d31392 0x1ef43738489087a 0x5dc4c780f10c0e)) (q (w 0x263c4b487a2931f 0x87410d86110ffa 0x16740c6827d0366 0x26d419d89750af6) (w 0x12d40258583063e 0x16ea166c2cd096e 0x43a19dc6070e82 0x1c405046078192)))) (q (q (q (w 0x25a62a885be8c23 0x16724bac2eb0be5 0xb3425a858304fe 0x1bbc37d84a6931f) (w 0x26d63a786508df7 0x1f2a4e5c1250289 0x86c2f580ff128e 0x12c0c681b3043a)) (q (w 0x120425b858310a2 0x10044c7857b0aba 0x34c33b421d859a 0x2c40b04947854a) (w 0x14540c486088163 0x95c1bf82110ab2 0x13540f6852f053a 0x16fc24285db111e))) (q (q (w 0x1b943a987270b76 0x1d3c39986ef0e7e 0x234436586cf0da2 0x18262d083d31392) (w 0x1822365c409066d 0xa8c2de4609888e 0x13c08a46cf89de 0xd3446a86dc8da3)) (q (w 0xf54393c45f0dbb 0x23562da897491a3 0x23c24bac2bb1355 0x1634254891b0c12) (w 0x263e2048843063e 0x1c562ed87150a71 0x1bd42f883910d95 0x15f44c746cb8622))))) (q (q (q (q (w 0x1b2c2c1827f0b3a 0xb344bd804b0436 0x8742c184b5096e 0xb362038860843b) (w 0x63416689730d95 0x3dc42242cd8096 0xcdc2018789096b 0x86c37a85f10722)) (q (w 0x12c188818d0366 0x6ce10e84b70b06 0xcb410dc0f710a5 0xb340d987971086) (w 0x6ce2c184b7043a 0x128a166c6590379 0x12de12f83918aaa 0x1a84399867d0dee))) (q (q (w 0x151233ec74b0e8a 0x1032365c54906de 0x14e237ac3310656 0x8dc4ba474d8e9a) (w 0x22524b9c30105fa 0x25ee17e83030476 0x172c2b881ef04cd 0x14142ed498f83ea)) (q (w 0x160c263859c9357 0x8640f88240939b 0x9924e7c30105fa 0x1d920f7c30303de) (w 0x21e44ba49d180ae 0xb040ee49d3857e 0x11b42f649d58562 0x23be47786fe93af)))) (q (q (q (w 0x125c27384b10b7a 0x26864d085be93b3 0x74412681a304cd 0x27760c9826493b7) (w 0x143e287851111ed 0x14e438cc7330e31 0x27624efc4b10e06 0x22424ecc5a10a0a)) (q (w 0x8e4180445b88b6 0x1bde39986f69123 0x278641d84cd10e1 0xbf4181823d1181) (w 0x1c1638e870493c7 0x1bfa4f2c1ad0965 0x139c2de46ff936a 0x279e2a983de936b))) (q (q (w 0x1be2363c6fb0d8d 0x38413246f98e3a 0x230410a83008df7 0x230210ac2bb12ea) (w 0x27a617e83030476 0x230411b8083044d 0x27a415d8975042a 0x89e0fa8302842b)) (q (w 0x16fc49dc93b0e61 0x27b62d089eb8b1e 0x223a4f7c123052d 0xa413249f1919a) (w 0x24941f04027804e 0x85c48649258b1e 0x27ce05c83e0921b 0x9a4137824d1219)))))) (q (q (q (q (q (w 0x22ec29e426f8606 0x26242dd49f58b76 0x22e616d88b89313 0xbf2301c6030001) (w 0x27e614c89f7859e 0x27ee44182330ee9 0x12c24fec07d0145 0xf4c49249ff892e)) (q (w 0x7de0fb826a924b 0x277238cc7190e61 0x23d429c47318532 0x125c25947418e82) (w 0x13942cf85ca91eb 0x1d64119879093bb 0x280e042839a9403 0x2202502c9770bd5))) (q (q (w 0x272503c7730466 0x1d92504c043008e 0xc02505c83d0466 0x1ccc3814a0d9182) (w 0x283e10c89768e07 0x284616182b303b9 0x284e18d8319129d 0x25da49fc93f111d)) (q (w 0x28562f885ed0a46 0x285e15d823d0605 0x25dc0ee82eb0bd9 0x15c426e85ca9433) (w 0xafc17e826904de 0x17bc2b285f084df 0xb40fc81a28bdf 0x22a61cc88a88be3)))) (q (q (q (w 0x14a22f8c18b0be1 0xc4419c452989be 0x126618a84988673 0xc7219bc311066d) (w 0x137c295430f861e 0x13fe26e84fe863b 0x68a280c4dd0a01 0xa4c05941a38316)) (q (w 0xa4e0c5890c8167 0x13d2295c0e11135 0xc2419244f589aa 0xc9e1848326864b) (w 0x146228bc4d70a2d 0x135c28a451989ae 0x226e164898e8a2b 0x143a486c1d913b5))) (q (q (w 0x60c453450f89ae 0x18063008000914f 0x22fcc5f90001 0x182c01240018bfe) (w 0x17fe32d81cc804b 0x732305c65d0399 0x199c10941cd8cc2 0x196e344828c8427)) (q (w 0xa3232ec68b0519 0x1aac1a6428d8d1a 0x199e356834c8cc3 0xd32344c6b10699) (w 0x1b5420f434d8d66 0x1a3636b841e8d17 0x107a355c6db083d 0x1c8c2ac441f8db2))))) (q (q (q (q (w 0x1ac639285588d5b 0x1a2a2acc7290ab1 0x1d0c32d468b8e9e 0x1a363a1868c8cb7) (w 0x92356c7430d59 0x1c7410940258e3a 0x1ac639986b08427 0x1aaa31bc6ef0c6d)) (q (w 0x1a8432346ab8dde 0x188e35086228c8f 0x17fa146c6a10519 0x1cec33045ff8e76) (w 0x17e639e85f88cc3 0x199a305c73d0c15 0x1cac31346678e7a 0x1a8639586a48c4f))) (q (q (w 0x2352c70f0d71 0x1c3c0e640018e1e 0x1a9e37086a6839b 0x1802359c6e10d75) (w 0x1b8434446018dc2 0x18fe34f863e8d13 0x1a5a30bc69f0c2d 0x1a7c30e46978d3e)) (q (w 0x193e34f864e8c3b 0x4a338c69f0ce1 0xc4c009435386a6 0x1a7e41080128627) (w 0x4a182c3050025 0xc5400943118622 0xd3e1a78012862b 0x4a1acc3590025)))) (q (q (q (w 0x20b400946b99022 0x1b5641880128d77 0x4a36bc8250025 0x206c00946d9902a) (w 0x1b863c180128db7 0x4a377c8190025 0x1d8c009470f8ff2 0x4e3cf80128e3b)) (q (w 0xd72008c01106b9 0x1c1ae47238fae 0x36006835c800f 0x12621aec7e90e45) (w 0x63c05944998322 0x1a7e3f3869e8167 0xc52182c7d50609 0x1f6c35c43158322))) (q (q (w 0x1aee3f986ba8d73 0x1b5a36ac7f50da9 0x1f7c36c46d78fd6 0x1b6e3f286da8db3) (w 0x1bba370c77d0dc1 0x1f4438746ef8fc6 0x1c763af871c8e1f 0x226a009c79b0025)) (q (w 0x66c25b47238afe 0x7dc01481a2896f 0x44414402984d6 0x7de43a8007001a) (w 0x183c37b839104b5 0x139c2de874b0e8a 0xcec3a843918336 0xcee27385a108b6)))))))) (q (q (q (q (q (q (q (w 0x9142c8890104b9 0x7941b388f688b7 0x1c9625184a509aa 0x1ca640385051001) (w 0x17b42f781f1141d 0x11e4174830105fa 0x1be4251472b8b12 0x96c2a686790e67)) (q (w 0x1cee273819b0722 0x1cea39ec3bf0149 0x17721c8c3910aa2 0xcb441f473b8a06) (w 0x85c110809c8e87 0x1d3e01782668443 0x7743b1c90d049a 0xc0c17e8723042e))) (q (q (w 0x17c40a4478384de 0x140c3a085ba8f3f 0x1d062f685ef0b3e 0x2284251854d0b75) (w 0xf544a747d59132 0x31c1f347d787ae 0x1fe6063891c8fd3 0x204608789bb07cd)) (q (w 0xe944d74815818e 0x64c252481989d2 0xf7c05c855304ca 0x7ec27f481b87ce) (w 0xcbc44c881a9043 0x209602987d69037 0x173413383731041 0x20862b2856b0b96)))) (q (q (q (w 0x15bc242843d07e9 0x20b629e84e50b96 0x173c2e681f51215 0x17f42a886769063) (w 0x6a40d789508bfb 0x6be2d685ec8353 0x19de15f857f0f05 0x9a401781fb0345)) (q (w 0x173c2e6857104ce 0x9343b18268805f 0x8ec11b81dc83f7 0x70c02780a48ec7) (w 0x17ea3c1c1930be2 0xb3c17c489b81da 0x242e19683f49203 0x125c28281ad0961))) (q (q (w 0x131419684d0921b 0x6f40cb8662923b 0x263e16c827705a6 0xd324ddc4411255) (w 0xd324edc39f074a 0x122c29e844b09d2 0x18044c789bb13b6 0x15402980ed0c06)) (q (w 0x9dc0e04a0f821e 0x28762ec84849437 0x176a50fc0ab0239 0x14cc4ed8a218b4e) (w 0x15c42e84a238906 0x1c4039826d09fe 0x28962bf81490be2 0x1a24513c4e90a6d))))) (q (q (q (q (w 0x121422584410bb2 0xb4c33286631446 0x120c29985e09447 0x276c2208a209453) (w 0x16a43324a218a66 0x26ec29989db0bba 0x28b60d689fe9457 0x27ba517c4430911)) (q (w 0x28ce2d88a31849a 0x12f251ac2ff0ec6 0x6d42518495123a 0x9244a8491d834a) (w 0x28de0df8279033a 0x14b428185311239 0x14dc4ee85dc923b 0x28e62c5891c93bb))) (q (q (w 0x28ee29d85d90915 0xe9451ec7d707c1 0x287429d4a3f873e 0x286c02a8053147e) (w 0x28fa520c32f020e 0x290e02a8053021a 0x291626a84d70a71 0x291e0c281830379)) (q (w 0x2926185830707bd 0x48412785af052d 0x20c41481f703ba 0x1cc038807d010a) (w 0x1fbc05280a300de 0xf642154a4b90ea 0x7da215c5af08e2 0x2da526c3b5077e)))) (q (q (q (w 0x374090824f07b6 0x18c02e8828949f 0x292e1ce8a4b107e 0x1fbc43a87630ee1) (w 0x11042d386aa94a3 0x17ec31d86af0236 0x32c05d80530fae 0xb6c5078a1b018e)) (q (w 0x1cb4459863905a6 0x291439c8659148e 0x1c6c51d83a5073e 0x46e39b88e50e6a) (w 0xf82507c6591435 0x293c5254a53818e 0x3b4300898e9497 0x263e507805500a6))) (q (q (w 0x1994275871f0a71 0x12241ea85d913b6 0x295636486f107c2 0x29544c7c659131d) (w 0xb3c52587af018e 0x21cc3f682d305b2 0x292e16d87c9104e 0x28ee378871f1475)) (q (w 0x21cc3f68a4b131e 0x283c51d498f904e 0x2092507c0570752 0x31c08783e100aa) (w 0x28ee5218a1a904b 0x225c525c10707c1 0x13a44a74a558906 0x6ac0768a57833a)))))) (q (q (q (q (q (w 0x42c52381c30382 0x295429e853b0a16 0x1c6c52489bb148a 0x1cd432c832f1166) (w 0x165c39c872f0e5a 0x296e1ea83e094b3 0xab42d4828d023a 0x434a86630c7a)) (q (w 0x41c07682750c02 0x65c0ce81ab034e 0x16dc12a81c30382 0x295a146c17102ee) (w 0x14f429d80ed0a16 0x1b14459871b1376 0x70414681ab0d7e 0x21cc3f6810b0386))) (q (q (w 0x1f5c1ef4a57904e 0x7040ce849f0356 0x43451e4a5d8386 0x28f652e805500a6) (w 0x32c05d80f50c05 0x14c3014a5f821e 0x3b452f8a6180aa 0x298e4ed848c94bf)) (q (w 0x29145248a6594be 0x239438d8a471376 0x18e432c832f1166 0x1cbc39687370e6a) (w 0x1222533c5970e72 0x29a622089bb11b6 0x14ec274850b0699 0x276c375871b0a7a)))) (q (q (q (w 0x180a375ca5f14ca 0x7040ce81ab01da 0x29860768a610386 0x18cc3748a630cae) (w 0x1bae53486eb0c6a 0x165c534c6570e69 0x29b63f68a4714d7 0x21cc52287190b2d)) (q (w 0xab408e865a8e33 0x18f41a485570a9e 0x14641f186950cc6 0x69c08386010002) (w 0x67424f81ad0356 0x16dc12a81c30382 0x298438980ed065e 0x1cbc520811a823b))) (q (q (w 0x1cdc47287390cb2 0x299a08dc7350e36 0x292408d4a4194b2 0x46e2cb872f065e) (w 0x290252cc4410911 0x46e38c8a6d0236 0x29062c48479035d 0x1ecc3e68a350ee9)) (q (w 0x23b4533c7f510fa 0x292451d853d09ca 0x15fc0bb817102f6 0x16240d74a6f859e) (w 0x10f42218a6714e3 0xe944ed88250912 0x23b2221ca5f073e 0xc3441784a109ca))))) (q (q (q (q (w 0xea4221482f860e 0x18e41678a6f091a 0xf9a533c8e50cb2 0x6ac0838a3f0046) (w 0x29be52181c30382 0xe1c22f810d14b5 0x13ac24286e3023a 0x29bc29e853b14c2)) (q (w 0x20bc197817702e2 0x1ab208ec57f1132 0x70c0e08275093a 0xf841ef84190212) (w 0x297c4ed83d50912 0x196431c811d091a 0x1cdc472832f0e72 0x226441787350e36))) (q (q (w 0x4762bf85970e5e 0x1cdc197873914ce 0x226441787350e36 0x117e2bf85970e5e) (w 0x28ec371c9c50bdd 0x1ce432c811d059e 0x20bc39b88e5065e 0x140c29e872f1132)) (q (w 0x15fc47684e50a72 0x214c2cb87350e36 0x29b438c811b08be 0x1964085828c8237) (w 0x47641388730fda 0x21a42c587431059 0x1bc416789dd0a0a 0x1d5c52a87570e3e)))) (q (q (q (w 0x28d4167857f023a 0x5dc3d781710f92 0x1fbc43a817b0ee2 0x29844dd89da823b) (w 0x1afc32c88b314ae 0x28d4167811d0d92 0x5ec3d787c90ee2 0x1fb43f7817702e2)) (q (w 0x476413887510e6 0x20c42e5837309fd 0x294411d82370b62 0x14b45078771131e) (w 0x47443a87ef0afe 0x21cc3f6811d0dd6 0x225c1f0411d904e 0x1b9c372832f1166))) (q (q (w 0x11bc0fb445f8912 0x16244de8a71072a 0x1c6607887c88dd7 0x17341b986eb05d2) (w 0x1bae44385ad11da 0x15fc08d884f023a 0x2e40c9826c8237 0x1d0e2d885cc823b)) (q (w 0x70a416ca5914c5 0x2554319810f023a 0x11e41748a70905f 0x263e21e85de92ab) (w 0x17824eec49713c9 0x1732507c2db089e 0x11c40fb4a5786e6 0xe7c2464a5b88ee))))))) (q (q (q (q (q (q (w 0x46a533c819104a 0x288c514411b857e 0x29d62a8827894e7 0x41c1f380f51425) (w 0x3b44dd84850896 0x8c41168a731446 0x1c6c39b88e51166 0x1cbc1978a490e6a)) (q (w 0x6fa509c5970e5a 0x19640c281830216 0x165c39c8a1314e7 0x14dc24185da94ef) (w 0x29e626a84db09ae 0x22cc39a871b14ee 0x1b5253bc5970e5a 0x29ee43e8007001a))) (q (q (w 0x29f603780630149 0x29fe11489fb0daa 0x28fa540c22905fd 0x3d408383e70636) (w 0x2a0e16782fe947f 0x1cbc1978a49147d 0x28fe2cb873914e6 0x27ec1da83bf14f5)) (q (w 0x27f602e89fc950b 0x8a44fd8a8514fe 0x10ac52782e913f7 0x23b4272853694ff) (w 0x1f343e08589123a 0x42c51b81ad14fe 0x2a0416780ed01ea 0x2924118822d0afe)))) (q (q (q (w 0xba417f491d8a5a 0x5dc3d9879914ff 0xba451a4a8182e2 0x282c3ed883b0f76) (w 0x14b451f891d1086 0x226419786590d0e 0x5c439a871b0e5e 0x2a042cb873914e6)) (q (w 0x29fc3e1491d8452 0x29dc48e8a3f90f6 0x29248ec1710452 0x1bc0318007076a) (w 0x18c21c8a2480c7 0xc6c3eb406381ca 0x3d41f083e70632 0x284c53f8852944b))) (q (q (w 0x24743ee88490f7a 0xafc0b8811b0452 0x284e1d2848c923b 0x9216ac2d50bbd) (w 0x67402a80cb0636 0x1cdc472848c804b 0x6242514a778b2e 0xf7435641898306)) (q (w 0x12840dd810f04e6 0x136c26c85dd0946 0x14cc29a818914ca 0x1ce431c8a5914ee) (w 0x1cb4459872f1132 0x2a162cb873711ca 0x110a4fdc9fb1085 0x293c4fd444385d2))))) (q (q (q (q (w 0x209420a84430f66 0x14b40a58a3f13b6 0xe941cf82330452 0x284006808c8887) (w 0x10e403887c10a4a 0x22541738a2d0bd2 0x10f42d68589119e 0x1d743e287b50f32)) (q (w 0x28bc24487cd05fe 0xcbc4ed8825082a 0x239439689270e5e 0xe941cf839d0e6e) (w 0x165c39c863914be 0x23407887c2811b 0x14d40c48a5f0886 0x8a42bf848d0a66))) (q (q (w 0x239444c87390c72 0xcbc5248a850e6e 0x46c11985970e5e 0x28bc3de408d923a) (w 0x123417f89db05d2 0x8a452f8a8510a6 0x1cdc47287390c72 0x212440987dd0b2e)) (q (w 0xafc48e811b011a 0x105607a889a811b 0x288451582d30cc9 0x1f452680a28887) (w 0x21d4031882900ba 0x10ac527883f0a67 0x5dc0b887af0f92 0x8cc3b882290a5a)))) (q (q (q (w 0x28e443447c3857e 0x9e448685dd1137 0x226444f89271166 0x18bc2d4824905a6) (w 0x20b453286650c62 0x1fb4118822d14b2 0x14ca48ec82710e6 0x197a299c42b149e)) (q (w 0x6e42fd827905a6 0x43c18d855701ea 0x3b406387f907c2 0x1fe429987ae8ff3) (w 0x110c41f80f10f92 0x1a1c31c832f1166 0x247437886e70dca 0x8c411682290a5a))) (q (q (w 0x1dc441388730fda 0x1bac3e182bf0466 0x23442782bf0afe 0x41c512408d8236) (w 0x46e51484850896 0xc3441584e70941 0xcbc08d8443860e 0x1cdc472872f1132)) (q (w 0x22cc39a871b14f2 0x165c39c8a730e5a 0x8a417f82cf0943 0x1cbc44c8443150a) (w 0x16f443b45338b2e 0x288a375c4d509b6 0x1bac54284a114e6 0x228439c85330532)))))) (q (q (q (q (q (w 0x1cdc472872d1166 0x226422187350e36 0x8c411685970e5e 0x14ce34782a88943) (w 0x1fe614387c38bfe 0x168c143866513b5 0x20ae2e185bb091a 0x1fc448ec4e70fa9)) (q (w 0x16ec43b47f18306 0x29f24fdc4d509b6 0x49435d8007077e 0x59c0b1807d010a) (w 0x1f2c23c82e9149e 0x210450387b11112 0x5dc114852d10f2 0x153c5254a2182e2))) (q (q (w 0xcbc27385bb1447 0x165c3978a211142 0x59c03e86ba9443 0x1f2c53e82e9149e) (w 0x276c4128a2f0f62 0x10f41ce839f074a 0x21dc1148489091a 0x2104444852d140e)) (q (w 0x239419787390c72 0x1fc444c84430e6e 0x276a503c5970e5e 0x14d42dd84db0b46) (w 0x288452f8a07091a 0x239445087390c72 0x1fc444c84430e6e 0x23425085970e5e)))) (q (q (q (w 0x291c51d8a548943 0x12141c38a3c8fe3 0x13a45228a470a76 0xe7c5218a5c940f) (w 0x291450384e9148e 0x291c537853c940f 0x1ce432c8a07148a 0x1c6c39b88e5065e)) (q (w 0x1cbc44c84430e6a 0x19842994a078b2e 0xe7c1d285a3050e 0x65c29e85c30b76) (w 0x2914450891d09ce 0xb7c0e6869a9443 0x924331469b8506 0x126c0de86ad034e))) (q (q (w 0x14c1ef8601093e 0x29741ea841900aa 0x1224246839f13b6 0x13ac40c8a47065e) (w 0x14ec1c3848a944b 0x28a652289db069a 0x15742b8878304d9 0x140c46a85f30ec6)) (q (w 0x14e405c82e90ee6 0x1f2c21e839d0752 0x12242468a2507c2 0x162451483d5145e) (w 0x3b452f882d1112 0x206453387b1057a 0xcbc31c87f310f2 0x2264221873711ca))))) (q (q (q (q (w 0x1ce432c8a470e5e 0x165c39a871b148a 0xe944128a208f07 0x281c3c1848d073e) (w 0x2394197863904aa 0x1cbc44c84430e6e 0x1ce432c8a47011a 0x1cd438d84a1148a)) (q (w 0x136c3fc44a18b2e 0x16ea3c1c5c30b76 0x206641587f989b6 0x27b42df85a30e4d) (w 0x206429a848c9057 0x23562d285be9033 0x5dc3c14a07853e 0x8b411888199032))) (q (q (w 0x289627387dd04aa 0x153c1f080c71441 0x21442738a250b76 0x239438d84430942) (w 0x1cd419788991142 0x9542cb872f0e6e 0x176408d4443811a 0x6fc24b889a8237)) (q (w 0x43413681930946 0xc6446844a18172 0x15c425083e707c2 0x221c2c482e90be6) (w 0x10f428183870236 0x209c43984850a6e 0xaf442781710f92 0x22cc3a586590f5e)))) (q (q (q (w 0x1d1437b841d0e7e 0x1d2447287470e36 0x8b43f681770f06 0x110c44284e70462) (w 0x20a2250c255011a 0x17ca37bca7d13fa 0x156c2ae888705d2 0x128452d85030236)) (q (w 0xe741df84850a6e 0x8a441388730dee 0x1f2452782330ee2 0x22cc42787af02e2) (w 0x1c6c3a2841d0e7e 0x1e0c3a488e50e8e 0x8c411687ed02ee 0x234221888509ce))) (q (q (w 0x46e221883f04aa 0x1f24250ca4f0ded 0x1ebc52f89db145e 0x18e420e883f104a) (w 0x1d141ce839f074a 0x95440c848d0e96 0x8a441388730fda 0x8cc3b88231045a)) (q (w 0x6ec4cd4819910a 0x18e4450891d0f06 0x46c40c86f10dce 0x139c42787ed04aa) (w 0x8b40468443110a 0x1bdc41f411b8462 0x69c0e041bb873a 0xf840cb810d0f06))))))))) (q (q (q (q (q (q (q (q (w 0x1c5c32c832f123a 0x17cc28185390e3e 0x221c2c482e908f2 0x16ec2cf854f0b42) (w 0x1f240bb84e70fda 0xb8c518410d82e2 0x16d644385b50e3f 0x14f40dd87f114a2)) (q (w 0x1964459841d0e36 0x1d2c39f87450e8e 0x1dc415e8a4f021a 0x5c40bd87af0f92) (w 0x209c439825502ee 0x18c452f410d89ce 0x168c4ed87ed123a 0x297a0ddc82710e6))) (q (q (w 0x31c1f086c90c72 0x9540dd81970552 0x170c143854f0fda 0x16ec2d189db0d2e) (w 0x213c08689af10e6 0x6ee442882709ce 0x297c528882d0b69 0x1fb43e48a4f0dee)) (q (w 0x1dc415e882710e6 0x28bc52f89da8b6b 0x299c3d785b50c72 0x1d2431c841d11ca) (w 0x20fc0dd874b0e8a 0x4344d7839d0752 0x213c41388730fda 0x234221888509ce)))) (q (q (q (w 0x81c2ee408d8236 0x41c1f3410d840a 0x19ac33383190237 0x1354197810d046a) (w 0x112c220817b03ca 0xcbc52484851446 0x81410385e08377 0x13d43868671046a)) (q (w 0x1cbc0dd83630906 0x1cdc472872d1166 0x6ee0bd81e50b2e 0x1f402680711411) (w 0x28d436a88c100ba 0x21f43ba83cb14fa 0x293c16588830fea 0x6ec47687cd0887))) (q (q (w 0x5c42bf84e50452 0x1cea0ddc2cb02f6 0x151c54082cf0b3e 0xafc1e582ff0b96) (w 0x5ec0dd87ad0eb6 0x1cb4459822902ee 0x6ee2bf84e50b2e 0x6fc0c2803b0be9)) (q (w 0x15c06580bb093e 0xf541d783e107be 0x1c2438586610d66 0x12241b1837d09ea) (w 0x16d626a8a49091a 0xf2c53e89fd0d75 0x1dcc440870b949e 0x5ec0dd87b10f96))))) (q (q (q (q (w 0x7942da817702e2 0xcbc39c86590452 0x165c39b88e50e5e 0x59c03888c08377) (w 0x17403e804d1412 0x1fac3b780630dae 0x10ac52782cb10e2 0xd741948a02809b)) (q (w 0x137427b84f91182 0x288a031c3cb0a8e 0x15121aec72f065e 0x230427c85470682) (w 0x140c031876d0ebe 0xbfc167835d0bba 0x1cb4459842b009a 0x155c13c404d8596))) (q (q (w 0x1f0408381ad07c2 0x177428185490992 0xf2c17f82cf06ba 0x1ce434387c70eba) (w 0x1cb4459872f065e 0x2a0c52a40638596 0x18c026843d090a 0x1cb4459872f065e)) (q (w 0x5ec0b8873711ca 0x29fc221404d8596 0x13e447640638596 0x1ed43e688950683) (w 0x18c3e382ff0f8a 0x5ec0b8857f009a 0x140c2a3404d8596 0xd7427c85dd0887)))) (q (q (q (w 0xbfc54082cf1182 0x1eac3cc82bf0796 0x1343d6879b0eb6 0x22cc0bb817102f6) (w 0x297c35e404d8e5a 0xd3239dc3af0b6b 0x135c2ee47f194be 0xb3c52f834d09b6)) (q (w 0x1fd652c82cb05fe 0x1ab413b849d037d 0x198c15682490cba 0x180420d84190d26) (w 0x28fc07a87270002 0x248c39782550296 0xb2c09687390cb2 0x2066077894e8cbb))) (q (q (w 0x23b427c889514e1 0x1f143da87cd105b 0x1fd432e80f10f8e 0x8ac08780bb07ba) (w 0x8a439d8057045e 0x1cb445987390c72 0xc642cb873711ca 0xdf421e857f0636)) (q (w 0x18e42da43dd8596 0xec0df45b58e72 0xf7232ec65900a6 0x22640c4832f1492) (w 0x122439781bb0c0a 0x234114804d091a 0xf762cb873711ca 0x1ea43faca590fe1)))))) (q (q (q (q (q (w 0x226e27c88948f53 0x1eac3d4882d0f65 0x43c06387ad0f36 0xafc2da83af00ae) (w 0x1cdc47287390c72 0xf741be843d0afe 0x8a4026848d0912 0xcbc524873711ca)) (q (w 0x181418c88990312 0x165c397808d0376 0x1f2c385877287bb 0x5dc0b8817b0f62) (w 0x1c2e43b87f48b6b 0x22240788a7f0f95 0x1ec41be82bd0e16 0x1234244837d104a))) (q (q (w 0xf7444088770b6a 0x6ec0c486050632 0x1ce431c8229011a 0x292439b88e51132) (w 0x6262cb872f065e 0x6ee24081050825 0xf76330870909e9 0xf720c4c1890375)) (q (w 0x230417f41bb89aa 0x29d408643dd89f2 0x19a2385c2050406 0x129a3d4c2350bfe) (w 0x198435a47f58042 0xb4c13c46b5875e 0x13d60f284f4905b 0x128a416c2491059)))) (q (q (q (w 0x155425948d189b2 0x206640c8726929f 0x13c411a86710699 0x16ec08681e309aa) (w 0x16844f684410896 0x19ac10182348ce3 0xc6c24f85f9037e 0x41c07680f507ce)) (q (w 0x19ae52481e50216 0x1cbc450835d0b75 0x1ce432c8a730cd6 0x5ec2cb872f065e) (w 0x1ea414286ac86bb 0xc2c3e9881d061a 0x27b4338810d03c6 0x9e2186c8a10b42))) (q (q (w 0x13543fc466b840a 0x6fc02b830c8fa7 0xd3452f81850306 0x1ce432c86391492) (w 0x1f4c39688b3065e 0x1cdc472848d06fa 0x16842dd84f10882 0xc362cb872f1142)) (q (w 0x1fe60c28183037d 0xeba186c08d0619 0x169435985bb09e2 0x1f4c11a87a90cde) (w 0x78c2e1481d86fa 0x1a941d7499b89e6 0x20ac41282a90d26 0x22843e987390c72))))) (q (q (q (q (w 0x1cdc472848d06fa 0x165c397832f1492 0x13c418c86048d4b 0x20740e586a4904b) (w 0x239424688a11336 0x165c39788250e6e 0x1a9451786b48d4b 0x12341be88a10fa6)) (q (w 0xcbc524873711ca 0x1a962cb872f104a 0x8d433786b3075d 0x22844cd86a50392) (w 0x1cdc472848d06fa 0x7262cb872f104a 0x126c0df82750e41 0x168c1ea83df093e))) (q (q (w 0x31c05d88190f06 0x8ac08787f9004a 0x20940e480570126 0x18e439a872d1492) (w 0x1f4c19787390cb2 0xdf439788a11336 0x165c39b88e5091a 0xd844d485ba804b)) (q (w 0xc34012409389e2 0x624046825506ba 0x7241ae84888393 0x165c39b88e50312) (w 0xf42594189811a 0x81c10189fe8393 0x210c03187b2861b 0x146c43540639112)))) (q (q (q (w 0x154065810e86bb 0x128c37c87348cdf 0x1f5a352c4970b2a 0x29241f083e70632) (w 0xe041c384ae8d67 0x17de15f85f68703 0x1ce20e4c03b0391 0x11e43e548198c72)) (q (w 0x20ae1b184f4903b 0x226a40ec81d1111 0xba426e87c70f6a 0x226e2bf8a7111da) (w 0x1fd24d4c51b0a91 0xd1c1d747f5833a 0x13e44604a098692 0xf761ee85ce9443))) (q (q (w 0xafc13685710b99 0x19943864a238afe 0x176a512c4d509ea 0x165a514c4db09ae) (w 0x146c2f74a2b9032 0x2224435881d1463 0x140c5164a399102 0x20741748a390bde)) (q (w 0x12ea51cc8890f96 0x146c2648a3b865a 0x234626a88d0947b 0x43a51fc4f90345) (w 0x18e4029865d023a 0x290e00f81be8cbb 0x2ec057c0af07c1 0x67402a81c29497))))))) (q (q (q (q (q (q (w 0x43c4df81c2949b 0xafc3f989d2937f 0x295653581c293a7 0xf723cfc79f1445) (w 0x20ec3b287bb047e 0xf76420883d0fb6 0x22043b9823f0b69 0x17ec35b45b582f6)) (q (w 0x15c35983af0176 0x1812511ca4900a6 0x16ea52ec36106c6 0x1abc1ef8419093e) (w 0x292c01d85fb0fae 0x1f4c51181c30382 0x288e1be8a490cde 0xdf452480570e75))) (q (q (w 0x2394246848914ba 0x18e4397832f0e6e 0x25239dc5970e72 0x69c03683af00f6) (w 0x186c31086b701e2 0x65c01d80c70bf6 0x70c0e0810f1496 0xdf439d8a490cde)) (q (w 0x2394246848914ba 0x18e432c8623065e 0x29b439c872f0e6e 0xafc44d40958b2e) (w 0x62404680948c43 0x1ade22585de812b 0x69c3c1849f0235 0x70439788a1065e)))) (q (q (q (w 0x1ce432c81c3032e 0x5dc12a810b0b2e 0x1dd411f88828e77 0x21c43f588309137) (w 0x292e2bf823f046e 0x292c3b58a1b0519 0x134467810b1136 0x17dc1ee85b50afe)) (q (w 0x19641978a490e76 0x165c53687390e5e 0x2540bd817102ee 0x1772146c189011a) (w 0x1c1439a43dd8b52 0xd0250dc5950ed7 0x1ee21a0c57f0592 0xdcc003800d0022))) (q (q (w 0x108423a847909ba 0xafc2bf862111da 0x291c39d80948c43 0x6242cb87390cb2) (w 0x1f3444d80629497 0x249c5258a390c42 0xa3404685970e5a 0x2540bd817102ee)) (q (w 0x58409f80a080c7 0x1f400684770772 0x2141dc80a0827f 0x4fc35c806f000e) (w 0x27b42fb413f9076 0x29cc39d45f78532 0x132310c5970e72 0x1f1c3dd875d047e))))) (q (q (q (q (w 0x1cee0bd81710f96 0x10e42188a4f027d 0x1e843b28841047e 0x2304519413f907a) (w 0x1d6c3b6875f03ba 0x1d7e11e823f0472 0x1eb43b182e11469 0x1d7c43887eb0ede)) (q (w 0x1cec09f85b5009a 0x17dc2cb817b0c42 0xcc41cd404d82ee 0x11dc04283b90a3a) (w 0x2540268062827f 0x1360c4808d051a 0x18e1b083631125 0xba450a823d05fd))) (q (q (w 0x6263898514812b 0xa3617f8a210a95 0x146c1cdca2d108d 0x922dac94b0a06) (w 0x239424485d504aa 0x24c51185970e6e 0x22844728489091a 0x18e432c832f1132)) (q (w 0x165c39c872f0e6e 0x140c1cd40258fba 0x24e2da85ef0b0e 0x44003800d0db1) (w 0x3c43de439b9096 0x10841cd847b0b6b 0x225450d80928bef 0x17dc42587df0682)))) (q (q (q (w 0xafc46b88ed06e6 0x213401288510afe 0x1f7452e87f0804b 0x18e439788491026) (w 0x1104246837d0e72 0x165c39b88e50912 0x134046802510a6 0x19c4530834c804b)) (q (w 0x1ce432c844b0882 0x16ec278872d1166 0x16842ca872f1142 0xb4c16c87c28127) (w 0x16ec2798093111e 0x1f7412a85a113da 0x29fc42988491026 0x1cbc45081710f7a))) (q (q (w 0xaf42ca872d1166 0x1d9c11f81770f46 0x110a049c84d02f6 0x167c1cd85dd0772) (w 0x173c2e584390862 0x28d416788c109f2 0x22cc04988510afe 0x29fc42985950e5a)) (q (w 0x1ef43b382bd047e 0x5dc0b8817b0f46 0x213442587df004a 0x12ea012c08d009a) (w 0xcb428d83f50ae6 0x13c41a6404d8992 0x1362c5804c8127 0xf7a099c1330d15)))))) (q (q (q (q (q (w 0x225450a43b987aa 0x8e444a8a048bef 0x1bfc0df4621847a 0x145638885148ce3) (w 0x110a345c025107d 0x1c62221ca2d09ca 0x17dc11e82bb14fe 0x1fbc43a843d0dff)) (q (w 0x213c443858910fe 0x1acc27889888e23 0x3b40848603069a 0x42641388730fda) (w 0x3b42dd86030125 0x422049c6e71142 0x42602980550b42 0x1d42e585af03ed))) (q (q (w 0x22fc17f88c109f2 0x8fc43a87ef110a 0x2144ba810900eb 0xf2c05280a30106) (w 0x13c02b8771047e 0x42643f88750fde 0x43c07a80c30125 0x2052049c6f10c72)) (q (w 0x24c24686b506c2 0x23c1e584a10f5e 0x21fc41388730fda 0x16ec27887f08127) (w 0x1bc437386391142 0x30e41388730fda 0x17ec18d80cb1021 0x209c3f680ed01ea)))) (q (q (q (w 0x128641388730d5e 0xe9c3b8823f0125 0x21fc061848d0942 0x19c425940938b42) (w 0x3d43018325033a 0x30e0d6849701da 0x1b1a049c093109d 0x9b41ef84e50326)) (q (w 0x15bc2bb83d10b96 0x10ac0fb832907ea 0x204440a80b90f5e 0x112c250835f0632) (w 0x113c3e482bf0882 0x1a840614329887a 0x28da061c6af069a 0x28b438581e10bb2))) (q (q (w 0x249c459882f037e 0x1b9437486870cb2 0x3b40d6848d0de2 0x8fc17f41e181ea) (w 0x7841d387710943 0x21a427c88c10186 0x15942b5858b0b96 0x221445f82bf0652)) (q (w 0x21cc3f687ef0126 0x1104225882710ea 0x113c3e4884f10fe 0xf2c14640938e22) (w 0x42404941e1847e 0x112c220844f0f92 0x1a2c04680250e22 0x28b41c184b28127))))) (q (q (q (q (w 0x1bfa084c1ad092e 0x21fc2c488750fde 0x132428d86ca851b 0x13c628d86210653) (w 0x221c14684790e31 0xa360468025109e 0x228449384430b75 0x168424486e70dca)) (q (w 0xb4c16c86628887 0x16ec2ef860109e6 0x1b1e28185da8ce3 0x1b9426488b30a92) (w 0x1684221848910d2 0xc4019826c8887 0x13dc0ee830f049a 0x152c1a2851f09f2))) (q (q (w 0xc6264832d0a92 0x42425986a90649 0x1b9431c892714be 0xce0d684970de2) (w 0xc9452e87010965 0x282435484970d6a 0x1d405246b58d7a 0x8fc1bc80f10f92)) (q (w 0x1aca03ac885057e 0x297c05d8631065e 0x121c03a86b50c06 0xc443481ad0066) (w 0x110c44288bf057e 0x21d443987ed0fde 0xa344278093104e 0x8fc0298055009e)))) (q (q (q (w 0x21fc02b87710796 0xc6345808d004a 0x3d4076866f0ce1 0x1b9431c88a11166) (w 0x168424486f10dce 0x14e41388730fda 0x130425d821f03b9 0x173427c856d0b62)) (q (w 0x14740fb40758b9e 0x15cc1ec84390976 0x43c06383f50f5e 0x230438c44438b16) (w 0x774211824d052e 0x171428e851f03ee 0x152c2a484f909ee 0x15ce15f88750fde))) (q (q (w 0x16c426185410b95 0x8e40e081dd034a 0x121a338c229047a 0x19c43748573073a) (w 0x110c31a86330cae 0x162c264832d00ea 0x110e15f88750fde 0x1224319c0f50065)) (q (w 0x22fc22188690c6b 0x209c3f68053110a 0x94018887f109e 0xa34049868b011a) (w 0xecc1de81f68063 0x13dc52d8718877b 0x8e40ee85b10b96 0x10841de8573047a)))))))) (q (q (q (q (q (q (q (w 0x221445f82bf00ea 0x162c264832d00a6 0xca221c8750fde 0x15c424486f10cba) (w 0x22fc15f84f70b96 0x1f2452d8053110a 0x1fb4221886901e2 0x1a2c0498031104e)) (q (w 0x94427808d10fe 0xf2c37b4031851a 0x1dc4527823f107e 0x5c40bd87af0f92) (w 0x213c43f803102ee 0x1222012c08d004a 0x1394302403186fa 0x254c27c85ca80a7))) (q (q (w 0x19bc2fd408d83ba 0xcfa049c0ef01d6 0x15b425e40eb8b42 0x3be263851b0bd2) (w 0x8742f4856d0975 0x3be26380ef0a36 0x1a22146c6870e0d 0x1aba19fc44b0882)) (q (w 0x1942221c44b0882 0x4453d420f841e 0x11e43dd457390fa 0x139c29e465d9086) (w 0x25cc11189748ce3 0x1eea10ac9e9042a 0x274410a868b81e2 0x1ad613e883b0fb6)))) (q (q (q (w 0xbec365c2e90d15 0x1f6c2fb82bb047a 0xe9c24646e99076 0x110407a80c30066) (w 0xce31984890896 0x3c43dd82150eca 0x20dc35a86e91086 0x20e43ed883b101e)) (q (w 0x9f42ce84c70fb2 0x30e01285850afa 0xe9e11e823903b9 0x1ad627185e910f9) (w 0x1ba60c7818b04cd 0x225235ac4df0d69 0x15c413546f78682 0x203c31a88368dff))) (q (q (w 0x10f401284c70fb2 0x16142be859d0186 0x17ba061c02504fa 0xaec4ba88950a4e) (w 0x8a44cc87408c6b 0x161453882fb1082 0x210c31a86cb107a 0x167435a84cf0fb6)) (q (w 0x18d62be827d0b0a 0x92365c31f07e9 0x299231ac0c30c6a 0x1d2431c88e514b2) (w 0x16844cc85bb0e96 0x1f6441c880f1082 0x1f6c41d8677107a 0x9431a871184fa))))) (q (q (q (q (w 0x167c2f546358186 0x1d06078865c8e77 0x9406186350e22 0x206c14c86c08187) (w 0x1eec10a87648c6b 0xc0a388c7db1076 0x9f4388475f847e 0x94061817102f6)) (q (w 0x4400686d68187 0x168c2dd47c390e2 0x126627084988fe3 0x204624488e307c1) (w 0x14a23a7c74f04d1 0x29c44a588158446 0x224e52b88ec905f 0x168448688ef0b75))) (q (q (w 0x236c2ed489b89ce 0x176a46dc489117f 0xff406148ef8b42 0x1cc0a440c3804a) (w 0x1204082840c9313 0x5ec019440d8186 0x1ef410a876700ae 0x160c479884701e2)) (q (w 0x1f7c425857d0b3a 0x30c42488130fba 0x1d9a019c02504fa 0x13344194a05842a) (w 0x282601280c30066 0x172c3a78a3f04cd 0x1ef250dc5650ad6 0x28160b8817b140a)))) (q (q (q (w 0x1ef424682151385 0x132c42380f10c66 0x1f743ef884b081a 0x2134012827d1026) (w 0xce01980c31412 0xcc3ef884b1409 0xce012827d0186 0x2652061c2e90b69)) (q (w 0xe04245440d8b3e 0xfe01f83248703 0x197a018c0310919 0xdec2574633882a) (w 0x122a1c0c38106fe 0x162451e448b889a 0xc6c06583e6932b 0x28162a789ea9387))) (q (q (w 0x12f2504c6ed0911 0x16042ea84bb0366 0x122447287368367 0x14142d087149443) (w 0xdd40a080788e2b 0x27c05181f30056 0x139c2d0874c8057 0x225415d81ee8283)) (q (w 0x9be2bf826e83df 0xdd62c3851b0c41 0x284417d854111d9 0x14f23a6c9bd0a46) (w 0x14142f04a238752 0x14ec4d6848c9467 0x285c44a82fc935b 0x208650d8820946b)))))) (q (q (q (q (q (w 0x177a451c8a30b85 0x87425e4a1b8b52 0x1bdc3a6421d8976 0xac43b1897c946f) (w 0x24be49784888563 0x176a51cc0cd07c1 0x1d8c1814a3d8a16 0xac615889e8947f)) (q (w 0x128a525c76305f1 0x23342ee4a57892e 0xf8252ec5a1119b 0x61c13c4a5f882e) (w 0xa441494185830a 0x2922530c30305fa 0x29962c9872f065e 0x972533c89f0e59))) (q (q (w 0x34c536c967122a 0x17bc112816694df 0x29d6396859294e7 0x12ea532ca65104d) (w 0x146c2f44a798656 0x162c51d4a7b8b0e 0x2a0649883de9477 0x992541c2c50b9d)) (q (w 0xb3437e4a6194c2 0x1d3e13e874e950b 0x1b24543c60f0d85 0x2a2e30786fc9513) (w 0x1d3a546c27d04d1 0xba4095474f8afa 0x2a460b88488951f 0xa5614a82910bd9)))) (q (q (q (w 0x15bc1ec8a8f0bd9 0x20542f64295852a 0x2a3240ac5810bd2 0x5ec4c14a8d8afa) (w 0xcce19983f49307 0x9722a0c54105fd 0x85c2a34a8f848a 0x1186230892c9527)) (q (w 0x24b62c5832d0985 0x204c07b84090f01 0x58a3c0c80f07fa 0xecc2a44a95859e) (w 0x189e3138690952f 0xa5a3c0c78114c9 0xb2c1364a65824e 0x2a6e10c831c9533))) (q (q (w 0xcda54ec5870975 0x2a7e25e84bf0b16 0x2a8628d85870985 0x2a8e16982d911ed) (w 0x280a452c5a11149 0x3543014a03876a 0x443704aa58182 0x2a9e3c78007001a)) (q (w 0x118621683d908c1 0x32554c2910251 0x772555c3b10776 0x17342e481fd051e) (w 0x21c400387c2955b 0x2abe55481608f87 0x102a558c2a30b7d 0x172a559c11500ca))))) (q (q (q (q (w 0x2ad62af856d058a 0x2ade33181010c01 0x14a255cc1e90b85 0x96a294c2250732) (w 0x228448782a31572 0x2aee1bd83269573 0x128a55ec44f0911 0x158405b4abf89ce)) (q (w 0x206640c810e816f 0x43a560c7d50e5d 0x15dc1354ac380ae 0x102407b877a8aef) (w 0x2b1e019877a958b 0x146c564c5871379 0x2b362b783f49597 0x10045634acf8be6))) (q (q (w 0xfe43f04ac787d2 0xf4c3564ac7958e 0x2b1c56287dc8d5b 0x111c2ed4ac58fb2) (w 0x16044b54ac78b42 0x2b4e2c385ec95a3 0x2b062738ac10b21 0x1f8256ac3ff0fb1)) (q (w 0x1dec3ec802507ee 0x9656283e915aa 0x13c08a80b91161 0x1cbc32c832f0ff2) (w 0x2b143f685950e72 0x1f7407b877b04f6 0x22544484025804a 0x1f8651a8a1712ea)))) (q (q (q (w 0x2a5a3fcc229148d 0x10243ec48918a42 0x291e28d81b2946b 0x13fa4e0c9031381) (w 0x173c0a4837703fe 0xb3c3fc82fe952f 0x96c14c8659030a 0x60c2c987390c1e)) (q (w 0x227c3f680250f9e 0x60e3f68a75030e 0x60a0c2c29905f5 0x3dc3bd8183946a) (w 0xbee21b85cc830f 0x6ca3fcc5231421 0x131c28d859d0abe 0x28d648a83e08367))) (q (q (w 0x1f62523c4c7148d 0x61e0c387dd07fa 0x1f3c0c389c10fd9 0x960c1877b004a) (w 0x60e307829904b5 0xc0a0c3c2c51225 0x15ec476477b8532 0x14d629a882a8f9f)) (q (w 0x3ba0d9c5870365 0x160c10e40ef8b0e 0x1f662c085ec843b 0x13c23eec5ad1125) (w 0x162441744f18b0e 0x20862ad88208fdb 0xa52017c57f005d 0x15fc04642958ad2))))))) (q (q (q (q (q (w 0x12fc2b384c2811b 0x130e1a884f0897f 0x28da14ac0b50529 0x66c48244f18afe) (w 0x20ae4e887848acf 0xa0c05481c912a1 0x6f412f825b040a 0x1a1c32c860f12be)) (q (w 0x20be01281ad048a 0x20bc0de81e304b5 0x6b412286590c1e 0x84410781bc905f) (w 0x83e51681ad061a 0x840e480a90c01 0x243c44c825f094a 0x125c3c082450ca6))) (q (q (w 0x97a449c0250336 0x914307882f0032 0xf5c2ac49138f02 0x14c427a86010b46) (w 0x128c392801d06ce 0xe448986fd094a 0x1c2444981bf037a 0x4243c086630bfe)) (q (w 0x83c24b81ad0966 0x28b426b819b048a 0x1f5c2ac420f804a 0x941b381bb0b4a) (w 0x16ac1ea85588377 0x14c40f2820f0376 0x244c37e84a50946 0x28b426b81090f02)))) (q (q (q (w 0x12cc0df8039037a 0x97a0ddc497035a 0x2454131419f833e 0x13d62e5829907c2) (w 0x16ae2d784311211 0x1c2612f8a8b0949 0x224e2a885571341 0xa16141828504f1)) (q (w 0x814484c99f0961 0x16b45694207840e 0x13e416485ce922b 0xb1421b8a968593) (w 0xcbc47d83de92a3 0x83428c499f9142 0x17d431280d68a33 0x11244294625804a))) (q (q (w 0x111c3e649a1889e 0x17ca4d0c9a10f7a 0x5e43cc49c18a4e 0x5cc3ad475d8eba) (w 0x20f23adc75d02da 0x4438e475d8752 0x1e663b6800d000e 0x3dc07d81010c49)) (q (w 0x162423283f493a3 0x28f62a78a3c946f 0x12da4ebc2e913ad 0x1cbc3078a759132) (w 0x2b02562c5950e72 0xec0814ad38336 0x13ac47b4ad584f2 0x9425284a306ce))))) (q (q (q (q (w 0x2b66354832695af 0x6a2287c0250a1d 0x9439241a9804a 0x17d601285f48e4b) (w 0x17e2000c0250001 0x943eb45f9804a 0x180e01286028faf 0x18022fdc0250bf5)) (q (w 0x943314601804a 0x199601286648cc7 0x17fa32fc0250cbd 0x9430545ff804a) (w 0x73601281cc8c17 0x1e0a359c0250d65 0x9447b4783804a 0x1ea601287a891ef))) (q (q (w 0x2892049c0250125 0x9434d4a25804a 0x105601284148d37 0x2a8a319c0250c65) (w 0x945524aa3804a 0x960128ab6954b 0x20a255bc42108fd 0x198a06cc0d901be)) (q (w 0x2a941a640df8c02 0x2b762fa861295b7 0x21b256fc5811295 0x1bba436c5810b06) (w 0x21640088007001a 0x2b8e301834c95c3 0x2b9621c8431154d 0x42425983230d65)))) (q (q (w 0x10841ca8aa695cf 0xdcc2fb89bd15d3 0xafc2bf88ed11ae 0xd043c7877d0dee) (w 0x249c05c8ae68683 0x1cbc396826d065e 0x1a942ca8193033a 0x16243c98787035a)) (w 0x125c1a0856b0b02 0x1e3c37b8acb0f16 0x23b4272877d0f1a 0x1a0c2bf0afe)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,1053962173398220933),(6,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(18,262469584900308688262932873220),(19,846777897163235461),(20,9002839869819446263945),(21,8154397711225463095432),(23,1139531664621764789),(24,193520556695584),(25,99512312578073),(31,1468220762757849127),(38,9408924972110560551113),(41,27986337860),(49,1711554783766782029),(58,344406634034364812308690808682165185249442),(70,626473226634512921529914081442),(73,14647975838707079176217),(74,77078097884006443591680159),(87,22817177619),(88,999886538451083406),(89,12081062043),(91,1103479775576621203),(97,1148535565542146073),(108,9150292209824074612856),(111,262463237744553761983627837444),(117,4686035998008270094368),(119,9408961006405741690977),(132,24025817167),(134,1720444884831576111),(141,186921540395033),(142,9002857884217954836501),(153,1022575348155620111764062183445),(159,8892371093253319286929),(160,4686036006805436874800),(193,1950162546057429028),(194,104465954111549),(195,139104395829405),(196,15053047628335000698926),(207,1387137825643855877),(209,11544076420),(212,262474420603587145679784525828),(215,1148557009710989502),(217,1148554810352263352),(221,108209781791900849223794692),(228,196819494387719),(230,1806001728584532012),(240,5132046387553528812584053972918417),(247,77077654936947802003226772),(251,1117012568181407864),(253,1098981675722277045),(259,13209264929288661360678),(261,170427658133519),(263,1612345295340216364),(265,128452426897000134244352014),(266,8633904988344181579921),(269,139652339056665),(270,9187550532977523703905),(272,860283745827127432),(275,130304745865389),(297,900799097895395409),(304,148568824826192081376132628492),(306,846777897163456660),(311,1139511872942522516),(322,170428396429350),(325,1270082716897075218),(326,2941239),(329,1053947328648847525),(330,1148539965200294043),(344,8633904977898619773073),(346,8633927506343123763357),(348,9335106447525364908189),(356,1139543211641315501),(358,238047488950308),(362,14093884496543291498527),(381,9335178535359395365021),(386,80273342496835),(390,196819493986351),(391,13691822212),(392,896305396087570564),(393,950348591616016516),(394,124804368744580),(398,1144046262788145326),(402,1468220762757849094),(403,1468229558850871302),(404,9408924972109419585712),(407,3416405),(409,9076798001593970188423),(411,963883583378350214),(412,1035941177416278150),(413,572025879736803359),(415,122408425186410819356295234),(416,9408979020800895156248),(422,15053020595190753755202),(423,923326993851793540),(425,932334193106534532),(428,986377388634980484),(430,9408974517205159870566),(442,9408924973760431661218),(448,108211847827261846859669536),(456,68727060529205),(461,981902380337037398),(467,1085496165540438178),(476,22817759300),(478,9150670547930928717944),(494,1720444884026376251),(498,186921540542484),(518,208924055150717),(522,218257487503364),(526,3449173),(527,15495814512753716641818),(533,1139531116677685405),(545,119688342092277903713206338),(557,66524480446484),(559,4685909895567288565780),(560,1139534415481462938),(581,12986944721041146249247),(588,1884387),(592,132503903371409),(602,123159664394265),(603,1603450799382765588),(607,1071984270166769830),(609,9408924972109419585698),(632,631425893670518145924359168162),(634,626473226745202335988230422548),(639,131957301805228),(640,138554371571884),(647,314470321470415540720478142508),(650,14905473675745324285998),(651,13503584177088541343790),(652,13503584176538181550119),(660,131957436235919),(661,1098977826827378841),(665,14314948152665208881180),(666,1639378441399312433),(672,1085498917742166204),(684,1945622115810689074),(691,8120606740),(697,1144034165945630846),(699,9002961468658854166676),(725,139102919237789),(730,117658348077081),(743,139104060407996),(745,169328817643545),(759,140203706269886),(760,1351821),(762,1751936540138848260),(763,77078097884013042943230114),(764,1769950938648330244),(765,1787965337157812228),(766,68723503702036),(767,1751958533056086060),(768,1823994134176776196),(769,1842008532686258180),(770,27985281092),(771,10330415389651463372805),(772,38388006918203397829607477),(773,1769972931565568044),(774,208915598884977),(775,3547445),(776,7674638263315883761806),(779,3350793),(782,3350797),(784,77078097884015242771832994),(785,3547409),(786,163423802254450952530827460612),(787,2597141),(790,3350807),(793,32038969451239472898449412),(794,1878102211830980676),(795,3514649),(796,3547417),(799,3350811),(802,3514653),(803,3547421),(807,3350817),(810,2892073),(811,3481897),(812,3547433),(813,126035017979635242799349786),(814,1004420927826411550),(815,1783483730447679532),(816,14352044320389790793794),(817,1819512527466643500),(818,1842030525603495980),(819,14499618272979467206722),(821,1396143375564267558),(823,153933775577093),(824,1657393389933035568),(826,1391629878721413128),(827,1139539360934699170),(830,1715930835213123604),(831,169328347742228),(833,3137847),(835,3547447),(836,14942340130748496445506),(837,13423067161),(838,15385134048311459332122),(843,3350845),(845,38085074311364760144543774),(847,80273342496875),(848,3252551),(850,66527702081572),(851,3318087),(853,15827855906080488570906),(854,1878068121400172594),(855,14610298737421724516418),(856,1896082519909613618),(857,12544263394565292081156),(858,135255702618238),(859,14093884496543492988990),(860,109960961769604),(861,1134987379439861884),(864,229256563556412),(865,169328347856916),(867,1720506457818873950),(869,1108007568553951303),(871,14020088513050473570349),(872,101165338624009),(874,1143994578694602878),(875,1080944183911415920),(876,963850593599782998),(877,1035908187637710950),(878,12950091770787864870978),(880,684627416702812184),(881,12987656376651138998304),(884,1098981675520925859),(885,208924121587772),(886,2891897),(887,1008886589873487968),(890,1040454673118060696),(891,77078356138430072796651682),(892,3481957),(893,6936804533563037032601),(895,9261364504478491115668),(897,3449191),(898,3481959),(900,3615868112362147184660),(901,1720545490481061935),(903,810728206269186100),(904,900821092690804752),(906,38388006967749042118574128),(908,136350046027801),(909,3481969),(910,657604719426961424),(911,77078245219249011094184093),(912,1860053722890649650),(913,1139511872942645421),(914,7220780482351403536133221339480100),(915,2555846082063747991168796903096350),(916,8855473082259450224692),(917,1148536114828820639),(920,828761847171096613),(921,233653469462564),(925,1148553160883159163),(926,7564070390512772808840),(928,1004420927826411545),(929,1139544860908814523),(934,5172640920948995363429478349340834),(935,1121499673456427141),(941,711654512695975969),(942,1080973868241920017),(943,132503769120913),(945,1053944579265675409),(949,3088743),(957,12349472829),(960,67),(961,114852565035825549130694684),(972,981897982155816976),(975,9335043396581295628436),(980,33853833920188962826453008),(988,711649014467035166),(993,1080983771162443888),(999,1148557009912430780),(1001,25502392427),(1002,229256563884068),(1003,32039596730626465721270276),(1004,1148555360644874430),(1006,1148557009576632508),(1008,9408924973757277577378),(1012,186921540362265),(1014,77078356133924276226678990),(1016,208915598770267),(1018,195720317673477),(1020,77078356138432824461467810),(1032,436900846404632596),(1034,77078245493997728710770894),(1036,1697874653382606856),(1037,1878104411056021572),(1038,9298163434072474353694),(1040,1139546508028739765),(1042,27985420365),(1044,1116972980930379896),(1045,109961364504585),(1046,170432825614374),(1047,8783169755489636316301895800225796),(1048,626471412987466033258678304930),(1078,136905774579814),(1093,8117414171977157157004),(1094,2892057),(1095,1720444885033271358),(1096,9408924972659309617328),(1097,68723503685652),(1098,1148546560659128482),(1099,1720444882952806462),(1100,3416421),(1101,69827377897575),(1102,3383639),(1103,3383607),(1104,3416445),(1105,4612172460518827065376),(1106,4686036004055785652256),(1107,421971238626495623837598853285389619216388),(1108,131401304367238),(1109,1071984270166614182),(1110,14093884496544566927422),(1111,140203706269907),(1112,22817726484),(1113,3383679),(1114,3137917),(1115,4686036011752165457980),(1116,572025877991751711),(1117,3121521),(1118,11363464594523139842073),(1119,1589840495638331486),(1120,1053947327709200543),(1121,196819964190790),(1122,16711360608),(1123,136349710483552),(1124,10268639328),(1125,8053850136),(1126,572024231006421054),(1127,1148557009576755388),(1128,23891632164),(1129,2531613),(1130,208915598377019),(1131,140204712886453),(1132,3579091736498885148704),(1133,4686022494356415168544),(1134,3449141),(1135,10268442710),(1136,123709420675158),(1137,2892117),(1138,3514721),(1139,24785488329527494355091468),(1140,139648245416032),(1141,86871687036958),(1142,1148557009576886460),(1143,1720444885033402462),(1144,98966315139124),(1145,136905774579798),(1146,196819494158374),(1147,262470492037476332793191841836),(1148,139104663568436),(1149,1711436586065436741),(1150,139104999932085),(1151,140200082014367),(1152,103366442483775),(1153,2531449),(1154,66524010545172),(1155,140202833338510),(1156,13209264933140576059430),(1157,9076838537839242789065),(1158,196821105123431),(1159,3416373),(1160,1139543211641512124),(1161,1072164276793168495641448710153),(1162,1148557008704356542),(1163,1535756613347213332),(1164,3025572302003441532948),(1165,10268639318),(1166,229256563925028),(1167,3514709),(1168,1148554810553598136),(1169,3449209),(1170,8120885268),(1171,3383655),(1172,2941285),(1173,1720444882952871998),(1174,8781695141207319584934),(1175,4686022487209387999264),(1176,2793593),(1177,139100570386589),(1178,127007486173270),(1179,3121461),(1180,4612235486722340921369),(1181,3121529),(1182,208915598811196),(1183,38388007008281438160666684),(1184,169328817643556),(1185,169877768028196),(1186,9371954918370892693659),(1187,68723033915421),(1188,1387154318989631508),(1189,1148557009711120606),(1190,4686022485557972975654),(1191,1612345296145506342),(1192,1139542662220849300),(1193,9335106447525834768546),(1194,140204712845471),(1195,12819161222),(1196,194072191909948),(1197,4612235510913610252320),(1198,12618144956902162448454),(1199,170428463489062),(1200,162731278073894),(1201,208915733127276),(1202,186923621056532),(1203,186922480082973),(1204,208915598377011),(1205,136905708339381),(1206,208915733127228),(1207,195720318058549),(1208,11879637126),(1209,8633932011592488337553),(1210,1053946228801650850),(1211,1148555905367113890),(1212,11678310534),(1213,9408893423271118389393),(1214,8633904985595402510493),(1215,12617900199),(1216,12752126013),(1217,12987016787982039588881),(1218,188022797295686),(1219,98966515687445),(1220,8117490733720443977873),(1221,22817431572),(1222,1531393201653710868),(1223,1720497661725851710),(1224,76171219038350535755694252),(1225,999903583431549085),(1226,9408924972110828986569),(1227,169328347742233),(1228,131954818130029),(1229,208915598286893),(1230,208923115102330),(1231,1878069772278186061),(1232,1144031963700273247),(1233,563017030879035412),(1234,1711554783767003156),(1235,226507784814612),(1236,9408924972660920287408),(1237,14093884496544566927454),(1238,4169459609949052469280),(1239,4169450602749797728288),(1240,109961631965205),(1241,1387137825643986969),(1242,1711436586065731644),(1243,1121530463204991160),(1244,1720444882952634419),(1245,1720444883154198590),(1246,1148557009711120574),(1247,1771049578256566222856),(1248,77078245480481981489201327),(1249,22817218565),(1250,193529012559904),(1251,963849490866053129),(1252,1540300898059345990),(1253,8117553784115361456276),(1254,1121530463808970936),(1255,1080995314960629904),(1256,3210030734990049976324),(1257,103915996954748),(1258,1053946228331790493),(1259,1148555360443572383),(1260,4686036006804967096358),(1261,123314603042287727034376258),(1262,24025817158),(1263,34156213174254881468710950),(1264,136904970150000),(1265,8892384589207250944159),(1266,196819494387782),(1267,22817824836),(1268,8633923004391958503569),(1269,68727665008700),(1270,69827377963068),(1271,75564874335441879278280861),(1272,572025880273731646),(1273,22818234450),(1274,4612235519711582486576),(1275,12617973823),(1276,12348547133),(1277,25503432811),(1278,7674750854955969683591),(1279,196819964190758),(1280,1080947483116707864),(1281,71939277553794800009076881),(1282,68727597588540),(1283,208915598368797),(1284,66526963810336),(1285,131954818285617),(1286,8633904985596073623711),(1287,1720444884026662943),(1288,1139539361270186146),(1289,1585329197751574560),(1290,77078097884006443725979810),(1291,132503500660909),(1292,631423777607526361175199858847),(1293,1720444882952634427),(1294,12987079846073605947455),(1295,1270064574955225115),(1296,207264452165664),(1297,13577312604388260708369),(1298,307042983687456031321362907180),(1299,1657386792661942349),(1300,210015244607582),(1301,2302073),(1302,24025874535),(1303,1585320401255530527),(1304,1148550411634589886),(1305,14093884491596093440062),(1306,20737310740),(1307,1148541614467727558),(1308,186922480082969),(1309,8781695141208057897161),(1310,14093884491595489370191),(1311,8633923005492946550929),(1312,1148557007630352543),(1313,1333086381831946245),(1314,202317723689008),(1315,1148554810352263394),(1316,2785347),(1317,70729171056982813226320017),(1318,162730942341125),(1319,968373436358566035),(1320,1116994974048518160),(1321,186922479886361),(1322,66523675000840),(1323,195720318345252),(1324,1585336894333083680),(1325,9150589481488032718968),(1326,572025880273862718),(1327,186923352809492),(1328,8633923004393233539220),(1329,1010265461698437987236273733664),(1330,75564874335441879278280851),(1331,3088695),(1332,3088681),(1333,2433145),(1334,3025536273206422511636),(1335,369328158350393373),(1336,1148557008100319422),(1337,1148539963522277535),(1338,1878170376652365844),(1339,66526963695648),(1340,74357719601440902302261449),(1341,1148555360108077278),(1342,7674750854955835465861),(1343,140200350449823),(1344,8120844356),(1345,139104060407965),(1346,196266047094820),(1347,238047824592916),(1348,187470289715220),(1349,2924853),(1350,1121499673456427156),(1351,169328817643540),(1352,1585320401456848921),(1353,8892402629995650343087),(1354,122056462254143),(1355,9335133486166498844820),(1356,76473560916982665657426068),(1357,1144046262788145329),(1358,9408911461862038323398),(1359,589329584920792348176835461254),(1360,9408924972660920205478),(1361,314468809833471633322033012780),(1362,1842008535035191302),(1363,981897982155882520),(1364,981889732597473426),(1365,8634089656273023344775),(1366,626473226745193404664540151970),(1367,67103426629303007033049230),(1368,1711436586065240109),(1369,74961665921323516306817169),(1370,139104060465309),(1371,8265145769249180598430),(1372,1878069767647412269),(1373,1468229559052197894),(1374,1585336894332600351),(1375,1603350194404737060),(1376,68727597834276),(1377,1261025489527668753),(1378,66527701671956),(1379,14093884498193632993367),(1380,1148557009174192318),(1381,1148557009375518910),(1382,1130538761300140230),(1383,77078097870495646521802942),(1384,140204444549301),(1385,68727597834293),(1386,767606847874518218509843103762),(1387,59152937987186879314823747241695887396),(1388,1837524728295251974),(1389,262470492037476332792856092678),(1390,1193490186344906756),(1391,1148557009912447198),(1392,1008926177124515936),(1393,262470492037476332790507159556),(1394,9335047910074916995096),(1396,8818548091459795615768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754799,get4 s2754799 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754799 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6bc2928421154d 0x235c1b98587137a 0x2b9e15f857f11da 0xdcc4de8ae9035d) (w 0xafc2bf88ed11ae 0x6f408e83e095d3 0x1ce43978659065e 0xbfc1148595035a)) (q (w 0x15ac15f857f07a6 0x16043c985890f0e 0x476573878b15d2 0xba4573c0ff0ef1) (w 0x11d45534ae9823a 0x2bae2c4894b0842 0xdcc5758ae90f0d 0xafc2bf88ed11ae))) (q (q (w 0x16543b58a2c95d7 0x1fb448587848ed7 0x277a3f6c35507b2 0x28424b81ad1402) (w 0x14941c783990f16 0x2ba43c387ed154e 0x2bac28185e50bce 0x47444a81f503fe)) (q (w 0xdcc27283410f22 0x15fc15f88d711da 0x10ea08ec77d0f1e 0xd062e585cf0b5e) (w 0x26f21c7c2450d85 0x109c09445e58ff2 0x7d417f40b5816a 0xdf429b442783fa)))) (q (q (q (w 0x1cb4459850b0bb6 0x18923f6c7350e36 0x10fc35747f98152 0x15d414b4445888a) (w 0x2b82574c56d0aeb 0x2bb65538aeb8066 0x20ea577c4cb1075 0x2bbc10e4af18806)) (q (w 0x2162579c4e109be 0x2bce5798af195e2 0x1cbc307832f1319 0x159c43a498d8e72) (w 0x137c1e3854295eb 0x69425e4af789ba 0x111c4474af992c2 0x3fc3e282e910fa))) (q (q (w 0xb3c2c7872d1166 0x1db411f887095f7 0x2bfe0d2896095fb 0x2be627084df15f1) (w 0x1e3c57d840510b1 0x156c2e5887901ee 0x165439c865915f2 0x137c2718a3b1096)) (q (w 0x1e3a57cc4e109ba 0x2bd406680b9022a 0x8a443a8af90686 0x20ec57982f305ea) (w 0x2bd60cd81c28687 0x137c25e804b0975 0x3dc553404b89c2 0x64c4f9826495f3))))) (q (q (q (q (w 0xcbc13c81bd0aae 0x1ce439786870cb2 0x201411481a50b2a 0x2e44924afb90ea) (w 0x212c20881151603 0x131419e8335008a 0x138426f804b15f6 0x20ea57dc875059e)) (q (w 0x12f42628b03867a 0x25e427084df160b 0xbd41798afb03ae 0xc9a57dcaf30686) (w 0x212a583c6af0d42 0x156c2c582691602 0x21d417982f515f6 0xd0e1a1880515e6))) (q (q (w 0x45257dc0ff1095 0x2c12584c02701c6 0x1ce43438279034a 0xb3c27084df0b2a) (w 0x2bcc43a82430ad6 0xcf419b43438686 0x16541668738960b 0x2c2e204883a859b)) (q (w 0x1374271857f0b95 0x2c3e1ff883a961b 0xba4588c0ff0f89 0x177425682789627) (w 0x12b645985a10e42 0x1a1c2568b1310f9 0xb3c2c787390e5a 0x2c04134824307a6)))) (q (q (q (w 0x212c1a1886505ea 0xbcc5868879161e 0xba423f44ad90ea 0xd6c1ab887d0d6a) (w 0x12b658584ac88ff 0x21d458081a304c9 0x2c3c42584ad0afa 0xbcc17a8b0903a6)) (q (w 0x68e0d18266895b 0x99e2ca8a690381 0x97a35ac57b0b95 0x250e12281ad1286) (w 0x1a1c534c1ad12bd 0x219416785950e72 0x2c2458588749613 0x12b62568343100a))) (q (q (w 0xfd2584c4051075 0x15c57e4b138ac2 0x6b452e81c10a0a 0xb3c11482e910fa) (w 0x2a9c2ca87390cb2 0xd441ab835b095a 0x1f1252ec34310ca 0x2a9c52e8afd81e2)) (q (w 0xd441ab835b095a 0x22b62d088ac94bb 0x201458ac0cd0acd 0x2a9c1798b17961a) (w 0xd441ab835b095a 0x2c6452e88789633 0x506282814094bb 0x2bf253ac90f14e9)))))) (q (q (q (q (q (w 0x12b45538b1985d2 0x21f41a8835706b6 0x219416782290282 0x138c35a4b1b8686) (w 0x1d3c0d146b589ba 0x9e45348243100a 0x6b40e08651113e 0x68e02b82cf03a6)) (q (w 0x20140cd80cd1285 0x8fc3cc81a30afa 0xbd41148b1b10e2 0xd5c1ad84ad154e) (w 0x21e41a1886506a2 0xbcc52e88750d6a 0xbce27788f68347 0x9aa1a1c5810bd5))) (q (q (w 0x66c402827b1602 0x12b611482cd0326 0x212c0d680f70f1e 0x17ac2ad856b0b12) (w 0x137c0d1834310ea 0x6b40e0474f89c6 0x66c526882e8f33 0x1cb44028659124e)) (q (w 0x2a9c2c880330e72 0x207c2698229161e 0xd5c1ad839b092e 0xfdc41d482f86a2) (w 0xe6c41788591287 0x20be1a8835706b6 0x96c16981ed041d 0x227c487824514d2)))) (q (q (q (w 0x22642518651124e 0x293624b819b0ca6 0x6f252ec74f10fa 0x8a40cd8a5d035a) (w 0x2a1654284a294bb 0xe6c20083f915d9 0x2bb61a8835706b6 0x21d45768a5d1009)) (q (w 0x274c35a482f905e 0x1e3a52ec1d710f2 0x2bb641780f71616 0x197c2d482490d59) (w 0x12cc28883230bf6 0x65c49380fb13fe 0xb34397872d033a 0x207c26981ad0b2a))) (q (q (w 0x1d3c43e8229092e 0x1ab65768875105e 0x66c0d68a4d0379 0x2c32417c2290e9f) (w 0x2bb60eb887913a6 0xd6c1a884030875 0x2c6e4878996961b 0x2c763568af310c9)) (q (w 0x25e258fc5870bd5 0x11c0b34b2183ae 0x3dc42540479642 0x138441d8a3b1643) (w 0x2c8e356886509be 0x2a9a592c58b1641 0xd441ab835b1646 0x2c9e02b81c09647))))) (q (q (q (q (w 0xd441ab835b15f1 0x2be44a1839a95f3 0x250e1a8835706b6 0x2be607b80331009) (w 0x2ca611481a512c2 0x131256cc60315b1 0x250c5708b29164a 0x165439c865909c2)) (q (w 0x21d426f86ad10ca 0xd5c1ad8aa7163a 0x2c0e5918b0306a2 0x2692591c32d1075) (w 0x13124d2c8a1065e 0x12c4bc433d867a 0x101c10e8ae08097 0x165443a8aef164b))) (q (q (w 0xd6c1ab835109be 0x2c0c356886509c2 0x2cae264883a9653 0x172c570860910f1) (w 0x6dc12d829915ee 0xd6c30784dd09c6 0x28ec425835106ae 0x137c27087391076)) (q (w 0x91418f86ad10ca 0x156c2c3887d095a 0x212c25e88ab097e 0x21d457a883b1476) (w 0xd6c2708b03164a 0x196426f835106ae 0x1ab44328b290e72 0x19641148aff0452)))) (q (q (q (w 0x21e2256cb290e72 0x96c14c85cb15a6 0x12f42ad82450336 0x21d4256887115fe) (w 0x137c2718229164a 0x13741ad835706a2 0x2c0c356886509c2 0x2ca439c860f0cb2)) (q (w 0x185406085f8895b 0x2cac43248ab80b2 0x66c12d4a3b8d5a 0x258257fc29915ef) (w 0x22aa592c7390cb2 0x207c0db867f0032 0x6ac047860f020a 0x75c0e98241164a))) (q (q (w 0x2ca425687391476 0x8a457a82291606 0x6de59487390cb2 0x161c025c04b0979) (w 0x74e27081d709be 0x137c27081d70095 0x59a120c6ad10ca 0x101419b44ad8092)) (q (w 0x11a19bc357095a 0x272457040478346 0x11c25f831f066e 0xd6c07f87c507d2) (w 0x21f426f835106ae 0x2ca4396889d03a6 0x68c35688651606 0x162c425840508fa))))))) (q (q (q (q (q (q (w 0x137c25e8a9f0b0e 0x2194270835b06ae 0x902023cb030d5a 0x1ab443280470972) (w 0x38406d8128808f 0x59c045809b022a 0xd5c0ed81d702c6 0x2c0c13d81a306b6)) (q (w 0xd5c0238b0507e6 0x11c0db8804808f 0x11c57d87c4808f 0x11e35688651646) (w 0x3fc21e84ad0f89 0x2ca4396889d130a 0xcd4425831f0346 0x11e3568865008e))) (q (q (w 0x26e14c896d13a5 0xf4c04d89f304d1 0x161c2c5887d1096 0x9ec0eb855b0ad6) (w 0x2c04587884a8137 0x4545818b1d10ea 0x26c26289790086 0x1cbc13d832f1142)) (q (w 0x137c0db8b29100a 0x219458184e103ae 0x2b8a023c0470d5a 0x26e413c409b86fa) (w 0x1ce439686871166 0x6de23c85f28347 0x128a0e9c3ed11e9 0x1aa20edc1e703da)))) (q (q (q (w 0x162120c3250c06 0x253c13c433795ba 0x23da1a8c687124e 0xbc42f543578a12) (w 0x138c35a84df0b02 0x12e2c1804a86b7 0x19cc493890d10ca 0x1eac062819b04c6)) (q (w 0x9fc16288050f1e 0x21c427081d714ba 0x137426f80470a8a 0xd6c43e86b50532) (w 0x24a4107435b90f2 0x12a1f6c19b14ae 0x12e27081d709be 0xe44151829d07d9))) (q (q (w 0x12c43281d789ce 0x16f2025c27d100a 0x12c1ad43ed8b42 0x137c023854510e2) (w 0x2c3441d404b89ba 0x15ec35a85c9058a 0xd6e26e84e310f2 0x17f21f9c5851641)) (q (w 0x25ac40280cd0ef6 0xd6c025804707e6 0x29a2025cb0b0f1e 0x34c12e8673113e) (w 0x1eac0238301059e 0xb1414c8af310ca 0x1ad415f8805048a 0xfce1e98a3486b7))))) (q (q (q (q (w 0x138c43e847f0685 0x2784025434389be 0x295c0da84b088fb 0x1d443a988990e06) (w 0x14144d5847f8e2a 0x1684223847d09ce 0x125c24083e90686 0x212c1fe883a8687)) (q (w 0x21941ad88790686 0x27621a1caf115e6 0x11f40d680470ef6 0x16042c1887d10ca) (w 0xd0e1ad88790686 0x23da1adc4470909 0x1e3a256c4eb09d2 0x17ac13f82e915fa))) (q (q (w 0x12c1a1859b10fa 0x219225cc4df09c6 0x60c35a44e195de 0x75c48688790e0e) (w 0x20140cd82450972 0x12c270834304fa 0x12419c404b88fa 0x125c0cd8abe8093)) (q (w 0x137c59585448307 0x6fc0cd8af88687 0x11f61e5876d00ae 0x21c225cc3c71075) (w 0xd0e02384dd0686 0x151c41d81ad08f9 0x163c39c865910ca 0x21c426e84df008e)))) (q (q (q (w 0x11f6025887510b2 0x137426f84b90a8d 0x21c41a1847d008e 0xa644f643438f1e) (w 0x96a23ec04b10ea 0xc6c25244b9848e 0x115c1a644a5833a 0x1eac0628a8e89bb)) (q (w 0x201458b8299058a 0x12c43a85b715da 0x14260d5860289c3 0x166e2d088a10c19) (w 0x183c39784e110f2 0x1e3c1a185970e72 0x295a1a1c04b10ea 0x17ea270c9ff036a))) (q (q (w 0x2162356c65f0356 0x41c49246b59286 0x212c2c481b6820f 0x12240b887c5020e) (w 0x12c43a84df09c6 0x21d42cb873711ca 0x2a443e241078096 0xd0c43e810705d2)) (q (w 0x1e3c2cb873711ca 0x41e02588750d6a 0x212c2c48b190be5 0x138c083843d01ee) (w 0x1e3c1a1887d09be 0x169414e85bc820f 0xd0e2d089aa836f 0x41a271c1e50a6d)))))) (q (q (q (q (q (w 0xa6413246b59612 0x1ce43078af68e0f 0x1db612285910e2b 0x21623c7c04b10ea) (w 0x23fc58846b58d6a 0x1eae083804704f6 0x24021e6c3cd0a8d 0x21d402389f108fa)) (q (w 0x2bb4083827b0096 0x11f635a887d088e 0x26ac42cc54d0961 0x26043c748798a0a) (w 0x11f44028047059e 0x21c40cd8ad68f1f 0x20ec40f84d30992 0x219418f8383097e))) (q (q (w 0x69c4ae854d0b52 0x26ec2ef8a69034a 0x1e3c4af88970bc2 0x1ce4343844709be) (w 0x22cc44e872f1132 0x1ad443e85970e5a 0x12c43a847d100a 0x134e40287ab08fb)) (q (w 0x29fa26fc1010bf5 0x183c122804715fe 0x165407f87c50e72 0x11f4025887509a6) (w 0x82410884b0808f 0x2b54000862a8097 0x20ec1ff810688fb 0x2882023c0471096)))) (q (q (q (w 0x1b0a083c59702da 0x1ce430782450172 0x7b429e44d38b2a 0x244c0df46b58462) (w 0x17ea3c7c19b092e 0xdf429d47ab81aa 0xf43fc47c5870e 0x1cb444e83d307de)) (q (w 0x180a402c7810b2a 0xc641ef481f8202 0xd141e3840e9077 0x212e2d189ea881f) (w 0x28b407d84d715c5 0xf2455588a890cb 0x58c24985ef024a 0xf26023846d120e))) (q (q (w 0xb7a438c0570385 0xafc01746998d32 0x21d61748914805f 0xaac0e6c1cd0d25) (w 0x2541608a148d27 0x21f614082fc812b 0x198a207c4c9081d 0x1c840cb85110492)) (q (w 0x249c24b86a5145a 0x2a9c27b87908a23 0x2aec1bc83830a6e 0x1804351851115b2) (w 0x16bc27280fb0bf2 0x23f43cb85cf0b3e 0x1dfc3ca811d057e 0x2102455c03d0f02))))) (q (q (q (q (w 0x240613d802f080a 0x9ec480802f10bd 0x240620287fa805f 0x22ac01789138ffe) (w 0xfbc39a871b01ee 0xf4c2ca872d113a 0xba41e4402f8636 0x245611983ac8793)) (q (w 0x1f2a494c2bf0605 0x9ec494888911fe 0x1e5408e87969287 0x64521494f8efe) (w 0x6400f81c292bb 0x136c26c8720803f 0x25b62648aa089b3 0x14424bcc27713e1))) (q (q (w 0x127c56c834d0b4e 0x180c1ef81bf0632 0x6b456c45118c02 0x2766108865e9373) (w 0x23bc4f88a07054e 0x1c6c45549e193da 0x1cb444e83ef0e6a 0x1cbc19783df0042)) (q (w 0x95449283d30b2a 0x22ae07b878d0b6e 0x92451dc22b0cbd 0x17ec288827900b2) (w 0x26e43c085f90c2a 0xbfc16788c103be 0x144602387810452 0x93c13c81291529)))) (q (q (q (w 0x64c1368243049a 0x11ac28889b9037a 0x10cc2168aa706f2 0x1df43c487791156) (w 0x1ce432c86870f1a 0xf7c01087f9025a 0xfbc01e872f065e 0x15fc054878107a6)) (q (w 0x249405c80ff057e 0x1cb444e80f704aa 0x9ec49441298b2a 0x8a436881c28a23) (w 0x9ec13281930a22 0x249405c82bf0252 0x4a62ca87390cb2 0x18563c689e10f29))) (q (q (w 0x27c4503899b13b1 0x278442f46d191de 0x228436888409157 0xf42fd872f1166) (w 0x1654396889d07de 0x258c43b46d187a6 0x25e40e049b989aa 0x101402786d11082)) (q (w 0x26e439c8659022a 0x22ac2ca872f1142 0x4a430a827b1372 0x8401e87f90bf6) (w 0x227445983df07de 0x1cb4054832f1142 0x1e041e985950e5e 0x95449280b901ee)))))))) (q (q (q (q (q (q (q (w 0xb562d482d48253 0x1dfa29ac5350385 0x185607b87ff1202 0x26419b41298252) (w 0x7ac455c1c30da3 0x178a0f5c78103c6 0x7ac15582d30b52 0x2aec56c8383070a)) (q (w 0x24063c085fb0d22 0x16dc0cd81bb04b6 0xb4c50d4979848a 0x9140ca88a69373) (w 0x3fc0bf897893b3 0x2a942fd86a90c9a 0x249406980d50182 0x183c32c80f70f02))) (q (q (w 0x22cc49387390c46 0x1cb444e83ef007a 0x25e609483d30b2a 0x278626b88ef10ed) (w 0x27c415182d90cbd 0x6f40d689009437 0x286c0bf82ab03c6 0x1a444dc89d904b6)) (q (w 0x2a942fd86a90c9a 0x3ec49280d301aa 0x4a44f080ff048a 0x22cc1f7803d12f2) (w 0x19643078623113a 0x165439c872d0d0e 0x4a607b878107a6 0xd8455d890d075d)))) (q (q (q (w 0xf7c242817906f6 0x180c24486a90d7a 0x1cbc19787810ff2 0xf439b88e5124e) (w 0x163c396889d07de 0xf7a1d7c0a907a6 0x24941d789018042 0xf4c397832f01ee)) (q (w 0x177a094c1290b1e 0x6f21d7c5a90506 0x25e613b82ab03c6 0x29a42f0838315b1) (w 0x276412d8a1b12f2 0x3542fd86911372 0x259c12280fb124a 0x196434387810252))) (q (q (w 0x1cbc19787390c1e 0xfbc01e88b31452 0xf4c2c7872d113a 0x8c4116865e8253) (w 0x8be1178a3a92f3 0x8bc1018337037d 0x80e3c085fb0cbe 0x170225cc29d0971)) (q (w 0x8d214fc5a5053e 0x27861d58235812e 0x24564f089150a6d 0x6f2368c6d10381) (w 0x6a63c081a90406 0x19fa368c7810da1 0x24524f0c0d50332 0xa14101491580da))))) (q (q (q (q (w 0x1e044554a1b83c6 0x22ac0dc82349157 0xa1c390849b0a6e 0xaac0e58285046b) (w 0xe0c1c281eb00da 0x2b6455d817f0632 0x66c0dd825b07be 0xf4c1228927065e)) (q (w 0x193430d86030d52 0x1e042fd86910cda 0x80c455428781a6 0x1b414e817f070a) (w 0x96c55c8ad91576 0xa1c0cd81bb104a 0x186c32688b101a6 0x278430185fb0d52))) (q (q (w 0x1e041e9824509b2 0x40407f80fb01ee 0x188c30786590d0e 0x249c397832f0e72) (w 0x165439a871b0e5a 0x1e344a18802850f 0x21042028794870b 0x45413d86148cdb)) (q (w 0x249405c80f7129e 0x1cb444e83ef050e 0x13c1e985950252 0xfbc143802e9287) (w 0xf4c2ca872d113a 0x2b6428b8a2c805f 0x1c8228bc6030e26 0x1274144c2790512)))) (q (q (q (w 0x1852514c249036a 0x10b42198aa70a22 0xfbc14380f70cda 0xf4c2ca872d113a) (w 0x1ffc288885e8c2b 0x1854017466d8f12 0xfbc143866d070a 0xf4c2ca872d113a)) (q (w 0xbe07b80ff0252 0x168c24f81330b81 0x2b640d68865059a 0xe1644e83ef124e) (w 0x127c0d3829f0cbd 0x18560e181c1032e 0x19b6489827b0229 0x1e143c5840f0f21))) (q (q (w 0xc8430a804f0cda 0xfa42c683850696 0xc7c45087390cb2 0x2e4396889d07de) (w 0x1e0408080fb0bf6 0x20141ef8317104a 0xf4c2ca872f065e 0x2b641868516862f)) (q (w 0x212c2d181328643 0x250c3cc413387a6 0x40439c865915b2 0x22741f7878101f6) (w 0xd2e1e985950e5a 0xafc4e982391101 0x23a4475826511fe 0x13c13d81c30326)))))) (q (q (q (q (q (w 0x14ec4a7866d1226 0x3fc1a5837b0706 0x1cd438d87390cb2 0x4a414389250172) (w 0xf4c396889d07de 0x1a921a5c0f70b2a 0x135c298865f1452 0xc84516830d0462)) (q (w 0xc362fd892715b2 0x1a1c1868379005d 0x22741f781290e72 0x4042ca83d30e5a) (w 0xd2c114878101f6 0x1cbc19783d307be 0x14ec18b402f8b2a 0xe0c1bd87350e36))) (q (q (w 0x180c45087d3069a 0x4cc07d87810202 0xfbc3978825100a 0xf4c2ca872d113a) (w 0xc5e2a885ba8267 0x81424f832184f2 0x8bc3d48203034e 0x281c099899b12f2)) (q (w 0x17ec01783df0fa6 0x3ec07b8781100a 0x1ce432c86870202 0x249439788a1065e) (w 0x1cb444e83ef050e 0x249448083d30b2a 0xf4c2ca872f065e 0x22c0018076805f)))) (q (q (q (w 0x774091815f0286 0x61c11e82390fca 0x1f043d382e914fe 0x1f0a03bc04712da) (w 0x1eb454b84310872 0x1eec1748aca8117 0xa141174133906e 0x1dc0994287859a)) (q (w 0x15cc21889ca80ef 0x1dc3d987cd030e 0x25b443540778116 0x1dc44488811082) (w 0x5f40478287034a 0x2aec14c8379090e 0x3fc0dd825b15b2 0x249c3438129048a))) (q (q (w 0xc7c4b3873711ca 0x193455286a90172 0x35406087810bf6 0x22741f7803d07c2) (w 0x1ce432c860f0e5a 0xbc0cd889911a2 0x1654397832f01ee 0x14d4352407787a6)) (q (w 0x12141d48abb066e 0x1cdc472819b00ee 0x1c3435480c101aa 0x1cbc19783e1154a) (w 0x1e0401787390cb2 0x22741f7803d01ee 0x1de1e985950e5a 0x6a41a6829d1095))))) (q (q (q (q (w 0x1214279837b1576 0x1aa403b88250faa 0xf8406a8aa50182 0x239446883ef007a) (w 0x19641978899113a 0x1ce4397872d0e6e 0x1e041e9819b0b2a 0x99203bc02f01ee)) (q (w 0xc343cc408b84f6 0x5e41bd8abb066e 0x180c3548489090a 0x1e041ef831b100a) (w 0x2a4017812901ee 0x19643438077124a 0x2394397832f0e72 0x22741f7803d0e6e))) (q (q (w 0xbe1e985950e5a 0xec03bc037037d 0xd341b3853c811f 0x13c0e0412993b6) (w 0x99628d8b1e8267 0x1b445581b91229 0x19a430c83ab03d6 0x14e2143c7810bea)) (q (w 0xa1c29b83ad0466 0x6ec0d3851900f6 0x187c49382450336 0x19240bf83190bf2) (w 0x258203dc7810bea 0x1ea143c19b1436 0xd3420c87210936 0xc6438986bd0f02)))) (q (q (q (w 0xf4c12284d9050e 0x1b411a82aa80f7 0xdf41c4838703d6 0x5fc14381a700f6) (w 0x91426c831901fe 0x2a94069819b07a6 0x1a3c33486490c32 0x1b63c080c10bea)) (q (w 0xc64036845109b9 0xf4c12284d907be 0x1112036c781154a 0x3042fd806d1076) (w 0x4040cd867f04b6 0xf4c12289e109b2 0x1cb401780f70f02 0x188c30786590d0e))) (q (q (w 0x1c6c397832f0e72 0x257a036c5950e6a 0x198c0d38961040a 0x30414e82a30c02) (w 0x4040cd867f04b6 0x1b412289e109b2 0x1cb434386590c1e 0x1e041e985950e72)) (q (w 0x9ec0f782fc80db 0x11c44a407b808e 0x77602381dc82ff 0x25f20f5c0471181) (w 0x11c4c841ef808e 0xae602382b8846b 0x25d215ac0470569 0x11c4ea430d808e))))))) (q (q (q (q (q (q (w 0xdee02389e28697 0x27a2149c0470525 0x11c5064385808e 0xeb60238a108757) (w 0x2862207c04712a5 0x11c4b94419808e 0x1e0238006888b 0x25ea26cc0470ced)) (q (w 0x11c41844dd808e 0x146602387628a2f 0x42006c0470019 0x11c0f04011808e) (w 0x1d6023807483c3 0x232298c0470c41 0x11c2fb408d808e 0x13c602384f08a6b))) (q (q (w 0x8522b9c0470e99 0x11c1d34215808e 0x17de02387e0874f 0xdd230ac0470ded) (w 0x11c5254375808e 0x18860238a608c3f 0x28fa158c0470561 0x11c556464d808e)) (q (w 0x11e02385e48cd3 0x8ba2f2c2490e41 0x17ec19b81b9105a 0x924144466d8f02) (w 0x203443a88008513 0x5e424646778f6e 0xbf429389d28d4b 0x179235ec2e90bde)))) (q (q (q (w 0x4d42e145e58b4a 0x1c36003870e8def 0x1c4e3ea87310b85 0x14ca398c0370381) (w 0xc6c4e845338bfe 0x1b41e983e107be 0x1654397832f0f02 0x197c0d382cc8e9b)) (q (w 0x13cc2f282038406 0x1ce432c872d0936 0x1d8e3c085fb0b2a 0x165439c86590405) (w 0x1702101c7810bf6 0x128c101854d054e 0x19640478763053e 0x1cbc45088990e72))) (q (q (w 0x1fc435742038b2a 0x17ec41288a1093e 0x2fc06882030f02 0x1cbc19783df07c2) (w 0xf4c07b874d0b2a 0x1b441028320853f 0xe242e18135026e 0x197c0d3829f06fa)) (q (w 0x1a1c01787810bf6 0x65c39c86230cb2 0x127c396849d0bca 0xf8405f80d10406) (w 0xf4c19783df01ee 0x165439788a10e9a 0x2e438341378202 0x9ec0c983e10b82))))) (q (q (q (q (w 0x136c3c6880311a2 0x3dc1e9813709aa 0x228444c832f00da 0x137a09bc5950e5e) (w 0x19dc405420381f6 0x249c0d681d2853f 0x222435e886a83a7 0x1ba426c43218f96)) (q (w 0xc8415f857f0713 0x74c14f894f04f6 0x74e2ca872d087a 0x74c22c84530d5d) (w 0x3ec26f83190f02 0xcbc1ef87810636 0x4dc2ca83d30e5e 0x74e07b802f00da))) (q (q (w 0x114422b84df0d5d 0xc6c18c80fb03a6 0x1654397832f07be 0xbe3c0802f07a6) (w 0x1e343f3827b09b1 0x21dc036880301ee 0x1c4a017c137005e 0x139c2c7872f1142)) (q (w 0x4de15d817e80db 0x74e008800d0e19 0x59a14fc2ed03b9 0x1eda044c089155e) (w 0x180a190c779019a 0x154412d4451817e 0x1e2406687fe88a7 0x114e22985be88af)))) (q (q (q (w 0x11660c7818b04d5 0xbac2f7852902cd 0x106620c81dd0b0e 0x1dfa26dc2ed14e5) (w 0x137e4c3877701a6 0x1744038807309fd 0xbb44e045c18292 0x140c2f745d18b0e)) (q (w 0x106626d84188cef 0x772253c4e7094d 0x5240a280710246 0xea424246bd8572) (w 0x1c1e1d4817c8da3 0x1c008800d0025 0x1a362d1868c8027 0x1772386c4e50945))) (q (q (w 0x143429c47138a1a 0x30406a80de8e9b 0x1d8e1d382fe81bf 0x1f863d280c70f11) (w 0x1f9e10881ed0a65 0x1c7a402c8bb1369 0x9a238fc1dd12ee 0x93c06e8121016e)) (q (w 0xdbe1b78492816f 0x1bea416c47303ed 0x4343a646fb8596 0xbce27682f2821b) (w 0x13b621784350021 0x2b5a3a6c2e90fb1 0x15ec49047d98a9a 0x2196162879c9063)))))) (q (q (q (q (q (w 0x252a43ac20d0bb9 0x20b2444c5250b0e 0x14a42f9482d88f6 0x82434d452982ce) (w 0x2b1c29789a28413 0x1b9c24283d30b42 0xf8435f832f1166 0x123244ac44707a6)) (q (w 0x264a455c17b0752 0x238c24248bb85d6 0xea429d48c187c2 0xaac16c81cc91c7) (w 0x79c34941cd83ce 0xbf2155c28303cf 0x1b1c10e48e983d6 0x23ae49381ba8d8f))) (q (q (w 0x97c38486730636 0x9140cd8497149a 0x244e0cc89d89203 0x6fc0dd828d0cd9) (w 0x9140cd874f149a 0x3540608101035a 0x85c28b428d9202 0x66c48b83e08cdb)) (q (w 0x24862c688ca922b 0x2452492c4090f41 0x26da48ac24507a6 0x250e3c2878b0996) (w 0x66c24286550385 0xdec1c287650eba 0x102402787db0f76 0x24cc11480ff022a)))) (q (q (q (w 0x2e40698925058a 0x24842238943122a 0x2a5a32ac57b051a 0x2b641bc8ae500ea) (w 0x1e2c3be8781063e 0x10a437a8aa69287 0x5142e6818700ea 0x516162877d152e)) (q (w 0x130424a870d1569 0x6940a28ae50656 0x183c44c825b050e 0x1b4c36686870cb2) (w 0x9140cd894307de 0x40416287850f16 0x111c20183d3028b 0x15ec3c284cb1196))) (q (q (w 0x2e42c6878b0b06 0x95426f80c101aa 0xa3432a827f122a 0x252c21e8144850f) (w 0xf4c3c585250996 0x30406a80b90b02 0xb1417d88cf15ca 0x16b42bd825509be)) (q (w 0x196447541458f0a 0x66c25186fd0de6 0x51417dc245092e 0xb1447684e501aa) (w 0x51612a84df0af6 0x1be452b84e509e9 0x10a61f0819b0d8a 0xa1c3cb81451229))))) (q (q (q (q (w 0x5fc0fa88ec828b 0x102417e87db1086 0x15ec49282c51266 0x10e427f44a384fe) (w 0x1956204884289eb 0xeb40bf85270bd5 0x1b4e06984a28d9b 0x15ec47684e5096d)) (q (w 0x12dc16186cc896f 0x16b420487db106e 0x17a429f8814896f 0x233c21d83550842) (w 0x16b42bd88ed0fba 0x5fc2b984ce8a7f 0x12dc254853f0586 0x1b24362860f0df2))) (q (q (w 0x10243ed884312ce 0x15ec1e9859d080e 0x128e251812d04fe 0x128c2b2842910d9) (w 0x514369857b07a6 0x227c1444145850e 0x17ac1ca81ae850f 0x89c27f43958b5a)) (q (w 0x163454688f0844f 0x9f43be84d88853 0x1f6c26c44a38efe 0x9fc2c6840911e2) (w 0x7aa0a2c1450946 0x128e49482fd0e46 0x12de069891712cd 0xbfa0a2c0f70289)))) (q (q (q (w 0x5ec561453f8a32 0xbf40fa817e8ae7 0x1676162893311da 0x1e32366c4091071) (w 0x5160a286cd01ee 0xd1225fc51d097d 0x97a021c043061e 0x13e40bf430f9226)) (q (w 0x15221a2cacb11da 0xef41d386cd8a3a 0x1fbc2d785b103ee 0x12ec09185748da7) (w 0xbfc195851d074e 0x13e421881eb03ee 0x1f2436985cb0b9a 0x1ebc162818701fe))) (q (q (w 0x9143f783d3096e 0xbc13d88090336 0x1b4e07f87c88aeb 0xbc3c98575107d) (w 0xef428e85428aeb 0x150e21885c703ee 0xbfc379c9ef074d 0x2a0c27c81eb0deb)) (q (w 0x61c07f87c90a86 0xf4c25b87af058a 0x9ec40482450fde 0x15d441f85630aba) (w 0x1e4c13d88090336 0x132441f4543805e 0x51401785430aeb 0xfce1f9825e8a87))))))))) (q (q (q (q (q (q (q (q (w 0x2e406989510f5d 0x5f437286d08e47 0x261446c864b113a 0x1e041e98ad90bf2) (w 0x28d40cf417d888e 0xba41ca464b81aa 0x3ec3e4817d110e 0x7dc1bc80ff0202)) (q (w 0x1ebc21884390c96 0x20240cd8245096e 0xbc1e9879304f6 0x44c54b46d1828a) (w 0x12dc3d782c50da2 0x20240cd824507a6 0xbc43f879304f6 0x1c8c1f94113828a))) (q (q (w 0x21a42a1811310ba 0x9ec404819b048a 0x44e0a2802f0f26 0xde408080fb02f9) (w 0x10c421c864b03ee 0x66c12284b70f5e 0x7720bec14507a6 0x1bcc2a44087810e)) (q (w 0x13e41de851d03d6 0x20fc0be887f0992 0x3fc3e488690fde 0x10e421881f7058a) (w 0x66c12284b70f5e 0x172c2e6814507a6 0xf4c25b87af058a 0x221c2b585650ab6)))) (q (q (q (w 0x91443481130b0e 0x1e4c13d88090336 0xbc4658145005e 0x7d40be85ce8227) (w 0x1f241bd81eb10fe 0xbf449987ef01fe 0x91425b87af058a 0x5f60a283d30336)) (q (w 0x5f444382e90da5 0x12dc3d782c505fa 0x51401783d3048a 0x20220bec1130336) (w 0xbc3f7817d09b2 0x232a089c113028a 0x1f62089c113005e 0x17842ef850d0a16))) (q (q (w 0x2acc3b8417d85aa 0xef62938ac883eb 0x1e4c13d828d1011 0x20bc499428d90e6) (w 0x1ebc069890087e7 0x20221f9c28d07e6 0xa341f988f90712 0x20b445d83a6851b)) (q (w 0x1fbc07f87c914fe 0x1c1425281ba87e7 0x1a0434288990cae 0x1366122819b092e) (w 0x12dc3d7818707e5 0x9ec404819b048a 0xa34443879307a6 0x13644fb8a6887e7))))) (q (q (q (q (w 0x202441084f0896f 0xa3444383f3096e 0xa24107428d8fde 0x2a1432884eb124e) (w 0xb3c17f822912c2 0x125c0cd84d914d2 0x6b413d880907a6 0xa26146887f0f26)) (q (w 0xa241c4428d896e 0x44c146880911f2 0x22cc43c4113828a 0xbc0894289924e) (w 0xf4c1228a6c8227 0xb143d7829901a6 0x51408982bf1012 0x9541404113805e))) (q (q (w 0x44e07b8112828b 0xeb4161817f0779 0x1c00686b8851b 0xcac25f43898022) (w 0xfce1d986cc877b 0x173225bc4f70a95 0x13e40ee44bf8862 0x15d626385748a87)) (q (w 0x29a2325c51d14f1 0xbac14f44d989b2 0xbae0ff8142853f 0x19462b6859f0d8d) (w 0x15ca047c653011d 0x141c1ab46c78c62 0x96e0ca825a86af 0xef2283c57b0fb9)))) (q (q (q (w 0x132432543bd8992 0x1b3618587d68c97 0x1892368c1e51449 0x1e0419b46258f02) (w 0x1b963c087f8866f 0x1c7a379c30915b1 0xc24583471f856a 0x22600480888e47)) (q (w 0x12b2179c4d505e5 0x135c1ab44ad89aa 0x6c60d8820686af 0x6ea04ac2e90129) (w 0xc1c09441bb8336 0x81e4688ad68253 0x4a2044c3550111 0x16c42a14129948a))) (q (q (w 0xae4183c5cd0b9e 0x249c32b81ba8573 0x89e11385ca86ab 0x150e28585050de5) (w 0xfca092c12502c5 0x1bce26483bd12e2 0x1e6a3ebc003000e 0x7ea3cdc77d018e)) (q (w 0x1e1215bc57f056e 0x34c3fd47d99362 0x10dc3cf47f98f42 0x1d0c0ee479f8596) (w 0x17323a1c57f081e 0x233a40ac56d0abe 0x8dc28b4821851a 0x28ac087451785fe)))))) (q (q (q (q (q (w 0x21b611c82fe905f 0x28215cc2c50572 0x2140b348798a32 0x28a467c46b1197) (w 0x23ae0428167071a 0x19b617e866d0605 0x198a10bc21703b9 0x92478c29b0542)) (q (w 0xb143364025832a 0x963c0802491f3 0x240616c81a712bd 0x62248ac07d013d) (w 0x33c30041898cca 0x2bda478c8f1017a 0x243c3614917848a 0x33e067819e924b))) (q (q (w 0x151a1a2c28d0689 0x18dc2b94929871a 0x57c4a281669267 0x11a475c08311d6) (w 0x1f3a023c2c302fe 0x1604023817f09f2 0x183c4ae86c29287 0xbec52b86fd0cb2)) (q (w 0xbee0d682450336 0x1f960c88a470fc9 0xc1a231c46314f5 0x8a40994307875a) (w 0x11a623488888267 0x1d0a444c0b9152d 0x6b43c742c98592 0x8e41d6478f8cb2)))) (q (q (q (w 0x66c468878e928b 0xae042802a92a3 0x1d621f9c4c907e5 0xfba4a9c77702f2) (w 0x2192184c3090616 0x6b4144430b857e 0x25b637487d090cb 0xc2618480fb103d)) (q (w 0x1c8a303c0550c0d 0x13121f7c3ef007a 0xc8c30047238ada 0x8cc438481f8cc6) (w 0x7640ea82c890e3 0x5f6495817c83b3 0xf82495c93b0b21 0x69c356493b9292))) (q (q (w 0x46608c865a8d5b 0x10524b8c4e70a71 0x15ac4f749738192 0xabc1d349758aca) (w 0x285c1bd83ab055f 0x25ee2c489d68757 0x173a4bec175105d 0x261e27c89858586)) (q (w 0x213a4c8c1130ff9 0x20ac41749938226 0x26d6089839a9363 0x252a4dbca6712bd) (w 0x142c2f049c18b12 0x741f349cb8896 0x1bc431c80cb021e 0x2a724e8c6e7065e))))) (q (q (q (q (w 0x6ba4e9c5250662 0x1aca4eac58908ca 0x27664e1810f006e 0x125c1a1850508fd) (w 0xb0c0f5434389ce 0x16c41598a6488ff 0x96e151825a93c3 0xf8401b801d0d99)) (q (w 0x289a4f1c10f07ce 0x168c17949e9874a 0x64426042f38b4a 0x11bc0e9418d831a) (w 0x39a0c8c04d08ea 0xa1c30540e7857a 0x72419286cd0d46 0x295c0f281bc864b))) (q (q (w 0x226439c8659032e 0xbc19249f78e5e 0x2b412043258e5a 0x12c3cc82790072) (w 0x196434381ad0362 0x1b7422e4039864a 0x2b623289c08097 0x91406080d508f9)) (q (w 0xe4c1cc8ace8483 0x1eaa23ec1670b12 0x249c3c746dd8182 0x1ae23c7c7390e5a) (w 0x2c002800f0812 0x12140a98a768f57 0x148419c83f482a7 0x16242f685ef0ade)))) (q (q (q (w 0xbc1ff86d88673 0x1df4007800b000a 0x3c00580050d72 0x281650283e0941b) (w 0x1f4415f857f12d9 0x28343d587ee92db 0x10243be47ab8efa 0x22644938950941b)) (q (w 0x165439c872f0e5a 0x286601788289423 0x1f421eec2d307b9 0x2e4066879b1532) (w 0x63e082818b031e 0xfe258803f095d 0x3340c7857f0fa1 0xcc2b3870e831f))) (q (q (w 0x140078113031e 0x9ec4b644af8016 0xffc3be44b18fa2 0x1f6c08986d9095e) (w 0x2c00780051052 0x22c569870e895f 0x12bc3f9818b0532 0x3c414877d0172)) (q (w 0x1b23cdc00b000a 0x1e6c1c887d104f6 0x3c00288290efa 0x2e425787f30016) (w 0x1e6c01780328f37 0x2c00780051052 0x1e6e3cd80cd0fa2 0x26962c989a50e5d))))))) (q (q (q (q (q (q (w 0x1fcc3cd8a1b89ce 0x3c0028829095e 0xff436c44af8016 0x143ed84af01ee) (w 0x1cca3cdc00f0016 0xd5433c47338a9a 0x28321aac2450ce6 0x12be3ed84af0f36)) (q (w 0x1ae425784030fc5 0x1e6e0058005001e 0x14142d088050a71 0x24c4502453989ce) (w 0x2862402c0c70fe7 0x2c00780050f36 0x28161fb87da8f37 0x1e6c36c84af0fc6))) (q (q (w 0x12be005800f000a 0xfd23cdc3f70d71 0x12bc506c3130622 0x28965178a629433) (w 0xfa513c3ff0d71 0x2a8c353836713ce 0x14dc29d81e50cc6 0x1a9e28282d905a6)) (q (w 0x4c0ee82bd12e9 0x33406381df0e1e 0xe9424189e311ee 0x1c740b380830d4e) (w 0xfa4182869f1156 0x12bc1a7835906a6 0x10f416d87b9059e 0x1cbc19787390c72)))) (q (q (q (w 0x1cdc472872d124e 0x1b6c2cb87350e36 0xb4c16c844b0882 0x20a451386e10b16) (w 0x32c30040138b0a 0x1e6c57040bb8176 0xd3c1ac83530026 0x219436d4013895e)) (q (w 0x164439680130b16 0xc72009c5851052 0x87e26084bb043e 0xc761fb83f909a1) (w 0x25e225dc3fd0d71 0x20a42b382cd12e6 0xcc387819b0976 0x1a7c169831d15c2))) (q (q (w 0xfa41a78359060a 0x4c10f8a270dc2 0x12bc18883530baa 0xc160d2852d062a) (w 0x183c140818515ed 0xb3c41485910e72 0x95418284c51536 0xc441a985d50026)) (q (w 0x9142968315095e 0x2baa0c2c4bb144e 0xca182c3e907f2 0x614387831d87d2) (w 0x1342260ca270dc2 0xc142608ae107ee 0x14b410f81850e1e 0xd641a98311062a))))) (q (q (q (q (w 0x1b842ea84af069e 0xfa0c2c013144e 0x283210fc6af0d42 0xa22009c4af0026) (w 0x1cb4009843d04ee 0x4e0c286db0b22 0xd4c00984bb03ed 0x4e257834f06b2)) (q (w 0xc0a0c2c5a10c19 0xa4e17e82898526 0x141436d858b1431 0x4c2ef85dd087a) (w 0x9e40d686da860b 0x4c21e8a190b16 0x164c39c86870aa2 0xc1625d8829060a))) (q (q (w 0x162c26281a50345 0x28cc2f086db0a06 0xc4418a8593060a 0x12bc25d88290026) (w 0x12ec2c788288027 0x4c3a989230347 0xd641ff83888027 0xc16257834f06a6)) (q (w 0x1b840b88a210345 0x11e457087b9060a 0xd641a9843d08ca 0x4c36a84af069e) (w 0x12bc189831107ea 0x4e00986d50b12 0xd4c009802f0735 0x68e2578359069e)))) (q (q (q (w 0xf844d187330d89 0xea4119853c860b 0xc4e2738ac48623 0xe2420480f70dc1) (w 0xd3c1a980130736 0x68c0fb84af06b2 0x12bc1a7835306b2 0x68e2cd872e8027)) (q (w 0xc56030805b0db1 0x12ee3e180070025 0x2bda260c05d1229 0x134648788a112d2) (w 0x114e48788a108a5 0x1c222cdc2a514dd 0x7ac17c45e1892e 0x4ae211812a8d4f))) (q (q (w 0x170a36ac29d0d59 0x1222387c2a709de 0x66c2f0471d82da 0x1cce0318a768bc3) (w 0x502075c44701d5 0x22b20a0c53913f2 0xa6416785bd116a 0x50411483030602)) (q (w 0x17aa0a0c5a109ce 0x88c0ee4539939e 0x1ee6078877e8b7b 0x199c22185a71355) (w 0x87a350c6a30d42 0x264210fca130702 0xe063fd880b07fa 0x1eda1e2c3c5096d)))))) (q (q (q (q (q (w 0x16f225bc2e901e2 0xa3c2a5854903fa 0x16f602b879883fb 0x1dfa351c3d31021) (w 0x256424247c381ee 0x245612486ac916b 0x252491ca2d1001 0xff43fd495988f2)) (q (w 0x10243e149699012 0x25a43fe88090ff6 0x25a61198b268f87 0x25ce16982d90a65) (w 0x8d201fc6a1007d 0x8d61a582c10a3e 0x7bc1bd82390695 0x1a8601787c283df))) (q (q (w 0x1f441ba83290321 0x1a841ff87fc8323 0x12dc18043298ff6 0xca43bf880d0502) (w 0x1d8225bc7c30b1a 0x12dc114823f0b7a 0x20042ca87390cb2 0x12de3e183290efe)) (q (w 0x203425b81910ff5 0x12120c8c6a10ffa 0x11341a644b78742 0x16f601787fc889b) (w 0x1a860bd83ff0efd 0x163c396892713b9 0x18324bcc801063e 0x74a4d5c3e10a9e)))) (q (q (q (w 0xf82238c47108ee 0x146453e49cf89be 0x51c2e0812301d2 0x17060398439077e) (w 0x48c0f585190c21 0xed4042816102ce 0xc2c3db85c103a6 0x5dc0b887610f3a)) (q (w 0xffc1f8877f0d42 0x15842b7852d0fa2 0xf664c883d907b6 0x273a1edc3ff1321) (w 0xe0440483d11262 0x105422143f18b6e 0x24c640187f70b83 0x23b414a82eb02fd))) (q (q (w 0x10f4498880d035e 0xf844e184890172 0x15a43e88a77074a 0xcbc162877f07a2) (w 0x165c39b88e50e5e 0x15841ec83db07e2 0x16dc1c088091322 0xbae1fb87fe835f)) (q (w 0x26420d7c991035e 0x112c24243d987ee 0x21921f8c39f07b7 0x1ca44f4803f0896) (w 0x200c3fb8955101a 0x125c4c8852d07d2 0x1c6c39688b3124e 0x1ffc40085970e6a))))) (q (q (q (q (w 0x16dc1c0880907b2 0x16244e2894a807f 0x87c2818729101a 0xfc3db8171145e) (w 0x1cb439b892711ca 0x1fdc40084970b2e 0x1ffc29683e91006 0x26441ff877f07b2)) (q (w 0xfe2db83811012 0x1ee210fc0930d5d 0x1ca64c8856987fe 0x51c0ae812310f1) (w 0x23944e247b980e6 0xf643ff85970e6e 0x20062db83811012 0x1e7418584390f71))) (q (q (w 0x1d841df880102ee 0x1f4421e84711306 0x1cdc47283ff0efe 0xf643ff89910b2e) (w 0xfd42db83811012 0x162c0d787290f6e 0xfc1968991007e 0xf5c56a403f9322)) (q (w 0xcb44bc41af8aae 0x16dc1c088091322 0xfc0c8880687b3 0xbae175899088e3) (w 0x1e74215818703a5 0x26440b881770f6e 0x1ee6175803f100e 0x26441ff877f0912)))) (q (q (q (w 0xbac2c7873711ca 0x20062db83811012 0x10ac432c4df13b1 0xcbc39c86391006) (w 0x1edc225858f0e5e 0xffc3bf87b9089e 0x264417584711002 0x21e62db83811012)) (q (w 0x21e40e9818710c9 0x112c1ff877f0f72 0x1cbc31c832f1002 0x200c238858f0e72) (w 0x16dc1c088091322 0x74e175803f100e 0x1e7426f817713b1 0xdea238c1051006))) (q (q (w 0xe043e8830b0502 0x41401f88070b6e 0x113c3db8471025a 0x1ce431c81d306f2) (w 0xbac2ca872f065e 0xc2e2db83811012 0x1dfa238c5211381 0x11c440683ff0616)) (q (w 0x264401f880703a6 0xe0450488088617 0x1d8435082eb0b6e 0x26440e983d91406) (w 0x147449142eb85d6 0x1cb449382eb0a06 0xfc40381d30b1e 0xc2c2db83811012)))))))) (q (q (q (q (q (q (q (w 0xfc39487b6807f 0x11dc2b487b6807f 0xfe0e98991007e 0x74e29084751381) (w 0x23ba01fc03f0ff5 0x228445985bb0fce 0x27b4397872d0506 0xbae2d0858f13e2)) (q (w 0xf32185c5890a69 0x5dc1754381847e 0x113c54842eb8912 0x1cdc47282ea879b) (w 0x105435742eb8b1e 0x14641a5888a87b3 0x88c4a54471846e 0x137e2d685ed0cd2))) (q (q (w 0x34c28ec94912cd 0x1b9c19786f10c1e 0x1e8407087848a43 0x7c410b45698ff6) (w 0xefc26041f1851e 0xf4c13a86b0842f 0x9d624b87530b42 0x95c18d81350c49)) (q (w 0x1ac41ef85bf0152 0xf4c244832307c2 0x1d44450832f0966 0x1d5447287530e06) (w 0x111c2d08275092e 0x155c2a9870884af 0x4c36b427587c6 0xf8e25787ea8647)))) (q (q (q (w 0x12be06e80e50645 0x224a312c1130f0d 0x1e8a334c94701a6 0x1ff4350c851128e) (w 0x16f62de88088d63 0x10a346c3d50d19 0x13243eb83bd0656 0xafc25140438de6)) (q (w 0xef627e89848657 0x1eaa251c27b05f1 0x5fc17487b501e2 0x223c10888ee89fb) (w 0x1bce09181648daf 0x264a381c7e507c5 0xb844f047298af6 0x1d4e21b88f88ea3))) (q (q (w 0x7f223ec47b08f9 0xa9433441f183e2 0x62626b818883fb 0x10620ddc2450375) (w 0x63403a441987c6 0x6363c0824080eb 0x5f2120c1051361 0x334405417d91a2)) (q (w 0x16cc23146698f2a 0x1e5c4488aa688c7 0x1d861ba89a88eab 0xa8c1f681e91281) (w 0x1cbc45087390c1e 0x1ed62d185be8f3b 0x622335c66b0379 0x143c108852f06fe))))) (q (q (q (q (w 0x14be4f888ef090a 0x1f409d81790ec9 0x1ede0b18167022e 0x22a3dcc2a51179) (w 0x1cc10b47d181c6 0xedc1e18388842f 0xd2c0388146876f 0x1c221e1c2e503d6)) (q (w 0x6fc1aa801d0032 0x9140d68a4d1282 0x1eea00cc19b092e 0xbc41f470981fe) (w 0xdfc1be88ee8faf 0x1e763ce85928fcb 0x25da092c4730249 0x3240dd45278a4e))) (q (q (w 0x195c340890f0d86 0x914064c6850e0a 0x1c1601788848d0b 0x19cc18d889d0611) (w 0x40455286c31232 0xc260cd824507a6 0xcda3f3c31b06a9 0x1fae0df81bd0466)) (q (w 0x3dc3ca84091081 0x11cc2f647058e0a 0x23c433f44738b66 0x157437f47fd9282) (w 0x15862b085768dff 0x21422bbc17914ed 0x2006420870507fe 0xd34551862d15a9)))) (q (q (q (w 0x21962ab83d507ae 0x1402226ca2f0899 0x1b5a0ffc1ff06ee 0x16343e14377888e) (w 0x1b5e01f880a8a03 0x19844b8837f0a79 0xaa4299868f045a 0x26940cb85a5018e)) (q (w 0x1fc43ea860d0b86 0x1cd445088250e36 0x1fdc40185970e5e 0x1dfc36b87c309ce) (w 0x1a3e1ff87fa8cc3 0x1652194c3290cc1 0x1fc44ed41a38346 0x5bc049466189ce))) (q (q (w 0x6462ea81908127 0x1b5e24283630b75 0x1f0e11f83cb13f9 0xf62347c68f0efd) (w 0x200c17584410fee 0x112c4e185011012 0x1404404880305d6 0x1ccc1b3811a85d7)) (q (w 0x228419785011012 0x16842dd832f05d6 0x20242c9872f1142 0xfc405868f0a02) (w 0x16f43ff8191101a 0x1b2c259403f8a02 0x295208dc3d10aa6 0x201a0c8c01d0046)))))) (q (q (q (q (q (w 0x16f201fc03f0652 0x1fec01f850107ee 0x2ec34a82a8807f 0x1261c980488177) (w 0xbae3de89a10e39 0x176c150837f1545 0x183c4598a8f112e 0x164c1b087390e5a)) (q (w 0x259c1f3854f07aa 0x2394242891f01a6 0x1f7c13d82148653 0xf3c1c680888727) (w 0x16c051809d06e2 0xdc403c407d80fa 0x73c11b82210146 0xbf4157830080f3))) (q (q (w 0x2760fd83a68113 0x9ec2bf82bf0a22 0xafc2bf809c83f7 0x8de15f8303013b) (w 0x19aa0fdc7df03f5 0xabe0d386870cb2 0x2a3a1b8c27b0bed 0xdc401f43cf81a6)) (q (w 0x34c1528a8e86e3 0x8fc4e387988967 0xc3401f45018452 0x14464db8594861b) (w 0x16f641984050f0d 0x165439c860f1366 0x16d2335c2450336 0x1e1c3ef82c905ca)))) (q (q (q (w 0x125c0e442c983f6 0xfcc06388470d66 0x270c4da87a306f2 0xb2421684370866) (w 0x20cc15f884905fe 0x26d2164c1fb0f0e 0x211c21684330086 0xb241d3850103b2)) (q (w 0x19641978927078e 0x1ce4397872d1066 0x7ec3c387df0b2a 0x24a455b4043807e) (w 0xdd453d82e90b8e 0x16b456583450a36 0xf1c264876083b3 0x10b4219839a8593))) (q (q (w 0xafe15f803e868b 0xf1e15d823b05fd 0x16a412482d30cb5 0x196e48185d28b8f) (w 0xf9c10688fb11ed 0x247c3a585dd0d6e 0x19cc33d860f1166 0x7ac379468f8b42)) (q (w 0x245235bc5190476 0xd2c3fc46f38496 0xdec18080890472 0x1eea38ec7db04fe) (w 0x166c3d080ff03de 0x44c38287db04fe 0x20f42c6891b07a6 0x1cce01f82450812))))) (q (q (q (q (w 0x19542238257111d 0x20dc04485f7059e 0x414399896b098e 0x1c143ed88c904fe) (w 0x20f42c6891b0226 0x1c741f042578812 0x1d141ce841d03e2 0xdec14c85bf116a)) (q (w 0x111c2d080ff0f76 0x95c2c085990caa 0x20f41e987db04fe 0x246c08987050812) (w 0x20ca12bc58d1192 0x1a2c3c2459981ee 0x9f450b808903d6 0x1cce07f87be8e3b))) (q (q (w 0x16844974761908a 0x1c14428477f82e2 0x1dfc07b87bc8fef 0x1d863b089a10fee) (w 0x214c3bfc0ff0f99 0x7ac16785f70ec2 0x9f411b8a170112 0x1d8457387868ec3)) (q (w 0x7ac38e840307fa 0x22613e8a170112 0x1437480e708b1 0x15f413e8089001e) (w 0x39e07b884c8113 0x116641e879107fa 0x22612b803f0112 0x91436187e70bc1)))) (q (q (q (w 0x178602b87a88afb 0x24fa22cc25708b1 0x3cc3e646e98b42 0x1ba408987f681e7) (w 0x151427285b501e6 0x7740f582231342 0xa6414782cf02fe 0x88e2d088b481e7)) (q (w 0x88c22382450d61 0x86a111c7f704aa 0x3dc2da421b85d2 0xb0c111821b051f) (w 0x7c41ce80f30582 0x133418083030532 0xb8414740f387fa 0x86e06685fc83e3))) (q (q (w 0xbf414c82b30fee 0xff407983a703e2 0x3cc07b87de81e7 0x66c4cb40f387fa) (w 0xf2c4ce854a83e3 0xf843b3854f047e 0x18dc48f874b0ae6 0x3dc0f8867b0c1e)) (q (w 0x1f3a111c0cd099a 0x250c02389bd0a82 0x1f7c42988f30587 0x1ef40f087668797) (w 0x19ec31b80f10ae6 0x1f7c066819b132e 0x23ac3b345418226 0x43c2b987bd009e))))))) (q (q (w 0x19ec0bb863701e2 0xeb4162825d0f46 0x150414c82f705e2 0x9143ef83cb0baa) (w 0x33411187f70226 0xb0a111c4cd0902 0x88c07942c38b02 0x1782079c08908b2)) (w 0x13540f28901050a 0x29340648019037e 0x9140cd82fb0e9e 0x19835a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(6,119860593524871),(8,119860593524883),(9,80273342496881),(12,572018732239855641),(15,162730942308357),(18,262469584605138265084973432836),(19,846777897163235461),(20,9002839869819446263945),(21,66800826311575469116498056),(23,991319),(24,193520556695584),(25,99512312578073),(28,2654564414374212137541843669405726498636534414435022061572),(31,1474612),(33,76473450434696395327455284),(35,9408979023553701060770),(36,126457260597391),(37,2150173131189928875084353894891550),(38,9408924972110560551113),(41,27986337860),(49,1711554783766782029),(54,6789217052029919109233),(58,5132058769976568396451934513971388),(59,162730271342599),(60,57732664949665607428669572),(61,9408686253838492180628),(62,4868332962466785702914012541493383),(67,6862963503626974257287),(68,16711024692),(69,846776246755074196),(70,76473782548131927001776290),(71,27917582343),(73,14647975838707012018193),(74,77078097884006441846825117),(77,2150170653798360943369593620054020),(78,9335137969974447317154),(86,1148557009174143191),(87,22817177619),(88,999886538451083406),(89,12081062043),(90,116010960257179),(91,6936804533562701488275),(93,1338790080057146108343623549624326),(97,1148535565542146073),(103,1387137825643929605),(108,9150292209824074612856),(111,262463237744585288282276012038),(115,131955757547545),(117,4686035998007800332320),(119,9408961006405741690977),(121,9187442429536049569817),(131,544988887534264349),(132,24025817167),(134,115465993148859566883962927),(137,2072663),(140,1032478867289171909012273487901),(141,108207937653510897924726822),(142,1148557005348339736),(146,1148538314254704797),(148,1010270297401675909507230244912),(149,995397782834733202),(153,162739600302118),(155,1148522921024987298),(159,8892371093253319286929),(160,828732158814068839),(162,136351858229301),(169,12987052816778119340063),(190,7748761920290473453003365840879647),(191,140200551743650),(193,1603350194404778037),(194,208915733127281),(195,139104395829405),(196,33854018585804027250196524),(198,767548818549692457379233439750),(199,139099159863317),(200,66525084385285),(207,1387137825643855877),(209,69827377963121),(212,49183586034493053515154169659635318788),(215,93702007797193945397837848),(216,1612459097813557295),(217,1148554810352263352),(219,1711436585125765173),(221,1612451401232195588),(228,196819494387719),(230,314474250589888147270739992604),(233,1148557009375387855),(235,68727060881461),(236,631425893486005663695915106466),(237,195719646912557),(238,102266259734690),(240,626470506219228777598032273553),(243,37480611392548597034950684),(245,105014904504479),(247,1085468676138983581),(248,20669964313),(250,614085967227482245585446043664),(251,1117012568181407864),(253,9335137986467121537110),(254,8389042205),(255,16913375373),(257,218258897125380),(259,7220817622970876512676089870794788),(260,38085074311364760010285086),(261,170427658133519),(263,1612345295340216364),(265,128452426897000134244352014),(266,828761848111423633),(267,7564070381167729320071),(269,68723503702041),(270,9187550532977523703905),(271,5679337159514505195038021806972953),(272,860283745827127432),(275,76473782561672414241456312),(279,1783483730447704081),(282,623994626140793125587750502557),(283,1139543209225396386),(288,7379346214352763166740),(297,900799097895395409),(299,16711360624),(301,1387177408264028205),(304,148568824826192081376132628492),(306,1148555360108077246),(307,66523675017224),(311,1139511872942522516),(314,1531261260258377748),(322,170428396429350),(323,1860040527677186086),(324,860290895404531877),(325,1270082716897075218),(326,1148557008704086178),(327,14362591257),(329,103366576767141),(330,1148539965200294043),(335,1148522919883980959),(341,37480611401557445557133340),(343,238047623241764),(344,828751402549616785),(346,851279847053607069),(347,139100771778741),(348,76473561187221734788710557),(351,16980090932),(353,1148557009912471714),(356,9408924972110761762978),(358,66523675017252),(362,1720444882952609823),(373,106394844035934000012509213),(377,37783470270965980770877486),(381,7248601141),(386,563009332552433684),(387,9335151512112028041378),(388,1842023930480050229),(389,9408924967162288111778),(390,103915527094324),(391,422001312835929896857198038918993977425926),(392,1657386792527863825),(393,563016481458528276),(394,7895895594564756512854),(395,208915598770227),(398,118209647484953),(400,810734804546076693),(401,131951194325124),(402,34440624327714216941725874216717203713662143217668),(403,1468229558850871302),(404,8701468193310462288450199470120989),(405,1139511872942522527),(407,3416405),(409,9076798001593970188423),(411,885524789128048197636),(412,631422266302677912840922710150),(413,572025879736803359),(414,74357719605944501929582758),(415,122408425186410819356295234),(416,76473561164705936614850716),(417,572025879736934494),(418,9335065932723589333078),(421,103915527094429),(422,15053020595190753755202),(423,923326993851793540),(424,15976740411108122673190),(425,932334193106534532),(426,169881459138564),(427,279808000370424893023302664236),(428,986377388634980484),(429,1585336894333050960),(430,9408974517205159870566),(439,1067476821644902605),(440,1148550407003512884),(442,1148550411634221218),(443,14093884498192760496175),(445,1085470876638658719),(448,1085498367919530129),(450,846777895888347281),(452,119860593524936),(455,20669964308),(456,68727060529205),(457,7896021702501685403734),(458,1148557009710866622),(461,981902380337037398),(467,132503634845858),(469,1085468677414076575),(470,139100905914530),(471,1720444882952626235),(475,1013429776953180305),(476,22817759300),(478,139102986543277),(481,66497967464711323003338897),(482,9335137996364336988305),(483,104465752760465),(484,9408852908467798925469),(486,1585336894332592153),(487,169328817643549),(492,32039854985043497655148548),(493,1585336894332993615),(494,210015244632123),(497,1966243),(498,186921540542484),(502,1711437685778645052),(503,6936846558568276579038940627583052),(504,1585336895406874703),(505,1085494517682479280),(518,208924055150717),(519,1139514621721690274),(522,218257487503364),(524,1148549861274386591),(526,3449173),(527,15495814512753716641818),(531,15906357421),(532,9187325323304106098740),(533,1139531116677685405),(545,119688342092277903713206338),(546,855785096418181265),(550,8276094660117651756705730762375199),(552,15089733905814147612676),(553,1878069768117198884),(555,1008905282778824725),(556,16712073328),(557,66524480446484),(559,4685909895567288565780),(560,1139534415481462938),(561,1148550411634614491),(564,1148557008704381135),(568,66497450955877259135819916),(569,1148553159608090783),(574,1148536116372553887),(575,1139515721770090655),(581,12986944721041146249247),(588,1884387),(592,132503903371409),(593,855787295441551513),(594,23891558405),(595,1603350194404491300),(598,34156176199688194714189870),(599,1080963426908545158),(600,139099160911924),(601,169333179719709),(602,123159664394265),(603,1585320401457242129),(604,1387177408666705956),(605,8855419053362740609158),(607,9335178535358992711837),(608,7674750845609181282439),(609,9408924972109419585698),(616,229256563490869),(617,10000212021),(620,6912720949),(621,140202632143007),(622,1148521271421845649),(623,77078356160953570572337314),(624,13209472098723770982449),(625,13577312605486631493677),(630,1013431426018943123),(632,77078356160951918754439330),(634,9335133495514562396317),(638,17114325164),(639,131957301805228),(640,89469402945993720881397785),(643,1148557009912176828),(644,1842008534095642628),(647,314470321470415540720478142508),(648,66524614664230),(650,14905473675745324285998),(651,76473561092629649805295761),(652,102266460979345),(654,12545173111796631052308),(656,194067829268509),(659,9408970012505484394658),(660,631424986976148929156377723039),(661,1098977826827378841),(663,34897276695314462599498226707761518870478205698092),(664,9408947495607328972962),(665,32038784983802034472189980),(666,9408947495606255190178),(668,77078245480486927143993488),(671,855787295776981137),(673,38387564236863727164506116),(684,1945622115810689074),(688,950360688592978068),(691,8120606740),(692,900801842580258840),(697,1261061223655571473),(698,132506789404792),(699,544988886594723857),(702,6912647188),(716,14362935321),(717,562995036955230237),(718,9408979022450364006557),(725,139102919237789),(730,117658348077081),(734,123709420126232),(736,314468810091802611547631722500),(739,1878070867628875802),(743,139104060407996),(744,9408965504507206557855),(745,169328817643545),(754,1860055372158091323),(759,140203706269886),(760,1351821),(762,1751936540138848260),(763,1148550408480137378),(764,1769950938648330244),(765,1787965337157812228),(767,1751958533056086060),(768,1823994134176776196),(769,1842008532686258180),(770,27985281092),(771,1261037034869563397),(772,38388006918203397829607477),(773,1769972931565568044),(774,208915598884977),(775,3547445),(776,7674638263315883761806),(778,9408979020801566482594),(779,3350793),(782,3350797),(783,7010609527006506008721),(784,846777897163382932),(785,3547409),(786,139102583455768),(787,2597141),(790,3350807),(793,32038969451239472898449412),(794,1878102211830980676),(795,3514649),(796,3547417),(799,3350811),(802,3514653),(803,3547421),(805,9076883578784056991945),(806,846778996876394641),(807,3350817),(808,945862059296734858826667008094),(810,139654688088190),(811,3481897),(812,3547433),(813,66524480446489),(814,1004420927826411550),(815,1783483730447679532),(816,1010273924621928677555189719106),(817,1819512527466643500),(818,1842030525603495980),(819,14499618272979467206722),(820,1135006072345427989),(821,1013427572023410741),(822,9335151500565008548002),(823,153933775577093),(824,1657393389933035568),(826,1391629878721413128),(827,140202632265839),(830,1715930835213123604),(831,169328347742228),(833,3137847),(834,170980970766361),(835,3547447),(836,14942340130748496445506),(837,13423067161),(838,1878069770399211546),(839,3445638017386714721851576346166246198651183124),(841,37480611392548597035008028),(843,3350845),(844,14462814841979846115358),(845,38085074311364760144543774),(847,80273342496875),(848,9298122869237550063666),(849,436900846740176916),(850,1585320400517308433),(851,6936804530814794875039),(853,15827855906080488570906),(854,32038969451238373051219972),(855,14610298737421724516418),(857,12544263394565292081156),(858,1657386790648520749),(859,67101913865684573723173006),(860,109960961769604),(861,1134987379439861884),(862,626464157218677831915835392145),(864,229256563556412),(865,169328347856916),(867,1873550772977958929),(869,1108007568553951303),(870,3911083585281550499844),(871,14020088513050473570349),(872,37480832969660160073408558),(873,136350046027863),(874,2535563663694314068745031096877060),(875,114860939934234693262360653),(876,963850593599782998),(877,1035908187637710950),(878,1787965339506745350),(880,684627416702812184),(881,12987656376651138998304),(882,1918587497650908610564),(885,208924121587772),(886,2891897),(887,1008886589873487968),(889,3911007009242331013124),(890,619042864433931441464321237149),(891,14020088505348523270165),(892,3481957),(893,9334881263145278742681),(895,1130504673687797908),(897,140204443983974),(898,16912449623),(899,713087618361816311629506379800),(900,13423067223),(901,1720545490481061935),(902,195728975347748),(903,1711436585461194781),(904,900821092690804752),(905,14093884496544566591535),(906,207261968801842),(908,136350046027801),(909,3481969),(911,77075699505508196780597405),(912,1860053722890649650),(913,9261373541367915528358),(914,7220780482351403536133221339480100),(915,2555846082063747991168796903096350),(916,139104664338552),(917,1148536114828820639),(920,162730942447623),(921,123155906297943),(925,1148553160883159163),(926,7564070390512772808840),(928,1004420927826411545),(929,9335043392732535292066),(934,1148555360644874399),(936,1139513522008613011),(937,9335151503313519001757),(938,4888635184552265334518496598409240),(941,711654512695975969),(942,1080973868241920017),(943,132503769120913),(945,1085471976418918562),(949,8121073767),(950,8120664117),(957,12349472829),(959,139648580960343),(960,67),(961,114852565035825549130694684),(967,207265056219189),(972,162734633517064),(973,1013428123457339524),(974,572025880273395757),(975,1139534412930850964),(980,33853833920188962826453008),(981,1335320),(986,208915598630972),(987,47192097040529969716175726494859108372),(988,11363757328498918924313),(993,1085478021786378375),(994,1657386791655301168),(1000,846776246755074181),(1001,25502392427),(1002,229256563884068),(1003,16644636759),(1004,109961633005589),(1006,1148557009576632508),(1008,1008892088639291413),(1010,1720444885033164879),(1012,186921540362265),(1013,732894656813463928398325792772),(1014,13909417055807471452239),(1016,208915598770267),(1017,68727597400084),(1018,195720317673477),(1019,16913186940),(1020,109963243651093),(1022,762603103169222970812085280774),(1024,16912687228),(1026,563016477901561881),(1032,436900846404632596),(1034,139103456428220),(1036,1697874653382606856),(1037,1878104411056021572),(1038,9298163434072474353694),(1039,17614360247762339142214889415664353284),(1040,9408979022453518598306),(1042,27985420365),(1044,1116972980930379896),(1045,109961364504585),(1046,9408956492908697215096),(1047,544953148775759880),(1048,1148557009912398008),(1053,22817685581),(1061,68727597654076),(1068,1612356293946564646),(1074,421971238626545148995989802887078400475160),(1078,132503903371439),(1080,1333127614524760081),(1082,14093884496541143916583),(1086,1116997173810462872),(1092,9335133486166498844693),(1094,2892057),(1095,1720444885033271358),(1098,4686036006804564664340),(1099,1720444882952806462),(1100,3416421),(1101,69827377897575),(1102,3383639),(1103,3383607),(1104,3416445),(1105,4612172460518827065376),(1106,4686036004055785652256),(1107,421971238626495623837598853285389619216388),(1108,131401304367238),(1109,1585329197751148561),(1110,14093884498193834369086),(1111,140203706269907),(1112,22817726484),(1113,3383679),(1115,4686036011752165457980),(1116,572025877991751711),(1117,1148539963320819869),(1119,1589840495638331486),(1120,436900846405025812),(1121,196819964190790),(1122,16711360608),(1123,136349710483552),(1125,999912929481711761),(1126,572024231006421054),(1127,1013423728363823249),(1128,23891632164),(1129,2531613),(1130,208915598377019),(1131,140204712886453),(1132,3579091736498885148704),(1133,4686022494356415168544),(1134,3449141),(1135,10268442710),(1136,123709420675158),(1137,13577312605487772336145),(1138,3514721),(1139,24785488329527494355091468),(1140,846777896559460511),(1142,1148557009576886460),(1143,1720444885033402462),(1145,136905774579798),(1146,196819494158374),(1147,262470492037476332793191841836),(1149,1711436586065436741),(1150,139104999932085),(1151,140200082014367),(1152,170432825565231),(1154,66524010545172),(1155,140202833338510),(1156,13209264933140576059430),(1157,9076838537839242789065),(1158,196821105123431),(1159,3416373),(1160,1139543211641512124),(1161,6287861445940965769256792995545094),(1163,20670021685),(1165,10268639318),(1166,229256563925028),(1167,3514709),(1168,16710893592),(1170,229251731570708),(1171,3383655),(1173,3121273),(1174,8781695141207319584934),(1175,4686022487209387999264),(1177,1932097568133775377),(1178,127007486173270),(1179,3121461),(1180,4612235486722340921369),(1181,1531393202123612180),(1182,208915598811196),(1184,169328817643556),(1186,1139543209560907938),(1189,1148557009711120606),(1190,4686022485557972975654),(1191,684616420914790424),(1192,1950255475124396085),(1193,5756068777312087449624),(1194,140204712845471),(1195,12819161222),(1196,77078097884002593556127901),(1197,4612235510913610252320),(1198,162730271219717),(1199,170428463489062),(1200,162731278073894),(1201,208915733127276),(1202,186923621056532),(1203,186922480082973),(1204,1333127614658977809),(1205,136905708339381),(1206,139100570279988),(1207,195720318058549),(1208,1657393389933281328),(1209,38387305766268417840873500),(1210,9113547359708362563741),(1213,1148555359034204319),(1214,4464242683972142899208),(1215,12617900199),(1216,12752126013),(1217,12987016787982039588881),(1219,139104395952301),(1220,8117490733720443977873),(1221,22817431572),(1222,207261498900500),(1223,1720497661725851710),(1225,139104865665144),(1226,9408924972110828986569),(1227,169328347742233),(1228,131954818130029),(1229,208915598286893),(1231,1878069772278186061),(1232,1144031963700273247),(1233,563017030879035412),(1234,68727597793300),(1235,226507784814612),(1237,1711554783767044116),(1238,4169459609949052469280),(1239,4169450602749797728288),(1242,1139530566855147724),(1244,210015244501051),(1245,1720444883154198590),(1246,1148557009711120574),(1247,1771049578256566222856),(1249,22817218565),(1251,963849490866053129),(1252,1540300898059345990),(1253,14093884491595690663998),(1254,1121530463808970936),(1256,194065949990917),(1257,9408884439714182652111),(1258,1148557008301646014),(1259,1148555360443572383),(1260,102769025321349200801374228),(1261,123314603042287727034376258),(1263,34156213174254881468710950),(1265,841883855432492677154583289876),(1266,196819494387782),(1268,1657386792662081613),(1269,68727665008700),(1270,69827377963068),(1271,75564874335441879278280861),(1272,572025880273731646),(1273,22818234450),(1274,4612235519711582486576),(1275,207264854417446),(1277,25503432811),(1279,196819964190758),(1280,1080947483116707864),(1282,15101255843),(1283,208915598368797),(1284,66526963810336),(1285,131954818285617),(1287,1720444884026662943),(1288,8121016373),(1289,1585329197751574560),(1290,77078097884006443725979810),(1293,68727597834260),(1294,12987079846073605947455),(1295,1270064574955225115),(1297,13577312604388260708369),(1298,1010265461698437987234662842399),(1299,968358042323173508),(1302,24025874535),(1303,1585320401255530527),(1304,1148550411634589886),(1307,1148541614467727558),(1308,186922480082969),(1310,14093884491595489370191),(1312,1148557007630352543),(1315,1148554810352263394),(1316,2785347),(1318,163286000394293),(1319,968373436358566035),(1320,1116994974048518160),(1321,186922479886361),(1322,66523675000840),(1324,1585336894333083680),(1325,9150589481488032718968),(1327,186923352809492),(1332,170431215026229),(1333,2433145),(1336,1148557008100319422),(1338,229255422582804),(1339,66526963695648),(1341,1148555360108077278),(1342,7674750854955835465861),(1343,140200350449823),(1344,8120844356),(1347,238047824592916),(1348,187470289715220),(1349,2924853),(1351,169328817643540),(1353,8892402629995650343087),(1355,9335133486166498844820),(1361,314468809833471633322033012780),(1362,1842008535035191302),(1363,981897982155882520),(1364,981889732597473426),(1368,1711436586065240109),(1373,1468229559052197894),(1374,1585336894332600351),(1376,68727597834276),(1379,14093884498193632993367),(1381,1148557009375518910),(1382,1130538761300140230),(1383,77078097870495646521802942),(1384,140204444549301),(1385,68727597834293),(1386,767606847874518218509843103762),(1389,262470492037476332792856092678),(1391,1148557009912447198),(1392,1008926177124515936),(1394,9335047910074916995096),(1396,1022421581635739802),(1403,169328817643570),(1417,1108020213407473862),(1418,8120606745),(1421,229251731456025),(1423,1148555359906750654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754799 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3262b1855d0de9 0x15f20f2c67d0b75 0xff40794223819a 0x2ac42258aa281e7) (w 0x177447783d50632 0x140c1f083e70b42 0x22cc48f874b1086 0x183c5238575043a)) (q (w 0x265c41b86730cf6 0x20e4407858d0afa 0x21041e5c19b019a 0x20da2a0c55f0af6) (w 0x3cc04485638032 0x257c58d86808bc3 0x48c57483ca8bfb 0x1f6c17f83cb874e))) (q (q (w 0x1eec12289390f42 0x66c2fe82cf01e2 0xbdc11a45fd8b42 0x16dc3ed85fd046b) (w 0x9142d089390f42 0xbde2c68575139a 0x19cc34788b31375 0x86c4cb82a3053a)) (q (w 0x17f641c880f019a 0xb6c17f83cb0f75 0x66c11a85fd059e 0x24e43d085b70fb6) (w 0x16342ba82450b42 0x15042f089cd05ee 0xbde079808908b2 0x1eec419865d0129)))) (q (q (q (w 0x210c3ed80f101ee 0xce204ac8430b02 0x197417487b701de 0x3c432288330f76) (w 0xa943dc867b01ee 0x210c04a87a1018a 0x3cc22c824505ee 0x17042f140958112)) (q (w 0xf8416783190a9e 0xeb417f89c307ce 0x121a062c5030a3e 0x1e840bb89d90896) (w 0xe242a4842b073a 0x1d941e280c5027e 0x239407885730f76 0x19ec4598637123e))) (q (q (w 0x6436188370ce6 0x91441c880f019a 0x20cc3ed82c31086 0x116404a884101ee) (w 0x158a062c0f30112 0x24cc33d413f898e 0x8fc06686c30eca 0xb0c421813f018a)) (q (w 0x1f6c12280951082 0x25622c808901e6 0x31612d89371561 0x3ec06a82d30351) (w 0x6b42be8a4d129a 0x1562079c2450336 0x2bdc34d85b9055e 0x13cc06a835501fe))))) (q (q (q (q (w 0x125c17d857d09b2 0x4fe12283d30336 0x108421281ff028d 0x3bc11a87550a8a) (w 0x146c26183750366 0x166c3bb813f0f16 0x13343c6877d048a 0xd6a077c79707a6)) (q (w 0xc9c55d8383117e 0x40435480f30c12 0x1e041228309018a 0x1fdc07784470b42) (w 0x1e141fe87870c4a 0x22412b80950f1a 0xff425a408988b2 0xfe42cc40958806))) (q (q (w 0x2244908095106a 0x25649286308113 0x28e2062c4470d45 0x249c3e384790236) (w 0x1cbc39680f1065e 0x21340d685890b2a 0x6444140ef81ee 0x66433887f01de)) (q (w 0xa74077c5a513d5 0x66044801881e7 0x3341fa83d107c1 0xcb407887c708f2) (w 0x1cbc19780f7109a 0x51e2c3883d0b26 0x21fa0d4c0f10f8d 0x51e00c8089028e)))) (q (q (q (w 0x21320d9c02f1099 0xf820ffc02f07ee 0x73444b423584b2 0xfd421e89b90652) (w 0x162c196823507a2 0x44c4cb85d3109a 0x1cdc411886f0b6e 0x1cbc19787390c1e)) (q (w 0x7362c9872d1166 0x86c4cb829d1225 0x208c43780ed01ea 0x164c39c860f0d0e) (w 0x95443e42359102 0x21fc0e682348587 0x51c44181ff10b6 0x22443f883d0032))) (q (q (w 0x114c24f85c28033 0x153c3978a811142 0x21fc44089eb0b26 0x1c8c2f941478112) (w 0x1ab403b8600839b 0xabc06080d50cc6 0x1964122819b0ace 0x208c43785930e72)) (q (w 0x22040a382a3053a 0xf9a03bc08910fe 0x24140a3c9a5093e 0x8d62c9872f065e) (w 0x1e4408983ff1099 0x6600c883d00ee 0x20f404481ff10fd 0x2240d9887e80ef)))))) (q (q (q (q (q (w 0xffc18e879083ff 0x20f400c803f03fe 0x26a00cc07710b6 0xf5400e836101ea) (w 0x1224246810f07ae 0x5dc06383e10fd2 0x1cbc19787390c72 0x1de2c9873711ca)) (q (w 0x2822018c03113b1 0x57a04dc665089a 0x258a0ffc163072e 0xbc3c342f79256) (w 0x31c02b88188613 0xc763d187670b26 0x1e8a193c02f10a5 0x5343464339805e))) (q (q (w 0xebc24486d70a5e 0x22cc2d0844f13e2 0x7b439b88e50e5a 0x163c39788a112c6) (w 0x6de0db88f6829b 0x98a046c08d007d 0x98e15183ed03d2 0x1f421adc8010f29)) (q (w 0x44c42343af8342 0xf2e0898844878b 0xc121f6c1130f45 0x1b0a0f2c1e50a9e) (w 0xf42a144258cea 0x50a01ec9c9158e 0xff441a412b8256 0x11660898832889b)))) (q (q (q (w 0x3dc3cb44b59082 0x210a263c65510a6 0x129a263c4c707fa 0x129e0cd86c31516) (w 0xf2266c54d0b7d 0x107407d83df0042 0x1cfc3a2889d1166 0x6de36781b6807b)) (q (w 0xf644a83d30079 0x91413c803b0319 0x96c25c80de8a5f 0x1bf430782af0202) (w 0x139c3c0896f094e 0x1faa06fc19b048a 0x23c18d80c10d5a 0xc14151829d0ca6))) (q (q (w 0x66c1c8891d01be 0x23e1e9878109ce 0x37e3c082a30da9 0x113c16d816d125d) (w 0x1fdc089891a860b 0x1112200c4010b1a 0x61209bc4dd026e 0xe1429c44a7807a)) (q (w 0x167c14c870905d2 0x14b43ed860d0b86 0x1c4415887f88973 0x8a429e8a2304a6) (w 0x22c407f87bb11fe 0x1d143a3841d0e36 0x266425384c70972 0x1f6c044891b0a5a))))) (q (q (q (q (w 0x24842c1858d0812 0x37a158c40104fe 0x1e1a200c0c101aa 0xac43c2811307fa) (w 0xff404787868973 0x1e342c1896b007e 0x12e43ca87850996 0x592158c2b10112)) (q (w 0x1c7a0b2c08305da 0xbb60b2814300e2 0x14942f589570989 0x12ee00684ba8973) (w 0x10be21a84ed085e 0x252a21ac0110975 0xac225dc52508ea 0x113442244c581ee))) (q (q (w 0x131441944ed898a 0x13b627683f90806 0xfc27680330561 0x15063ae876e89db) (w 0x150e3fb83fd1081 0xfa2acc6970551 0xff441c456395a2 0x19bc20a45759092)) (q (w 0x1314276457d8f02 0x1be438688ec898b 0x87433c82f1092a 0x66c26586c31062) (w 0x13142bd824508b2 0x1d0210ec583137a 0x33456f821d07fa 0x87615884c5098e)))) (q (q (q (w 0xac41fe89550d15 0x10843a685b485e3 0x20841468507086a 0x15ec10e852505e2) (w 0x12a438182b10226 0x22429684c70b5a 0x12d42018844843b 0x1132178c1130b6e)) (q (w 0x87610e82f107f2 0xf62210c52d0111 0x1adc17f82cf1376 0xc40bb87a1058a) (w 0x1f6c3c08379010a 0xef40f5851687b3 0x10ac16283890872 0x5dc018444d8fb6))) (q (q (w 0x1e841ec844c8063 0x1d9418d83190062 0x247c472887104ea 0x19ec45986570c6e) (w 0x66c34586730cf2 0x15d42bd82450d86 0x13141588113019a 0x20d410e8421107a)) (q (w 0x11321ecc3f907fa 0x15ec07887bb08ee 0x1e841ec83fd0562 0x15d44c180310eca) (w 0x13141588113019a 0xff441a8421107a 0xf661ec843d07f2 0x9141ec8a870de1))))))) (q (q (q (q (q (q (w 0xf6626282b1019a 0xac406682450129 0x2a241ec4095898a 0xac40668245012a) (w 0x24943404095898a 0xac426280cd048a 0xac40f884c487b3 0x172c0ef84f4889b)) (q (w 0x26e4328865f0b9a 0xc6c18c84150886 0x24041f68275058a 0x224296819b0062) (w 0x132c066857b0f02 0x19cc45985b7096a 0x19ec472891f0c6e 0x25417883d9089a))) (q (q (w 0x13140898575043a 0x10e421a40318562 0x66c0f240958862 0x183404441e589ce) (w 0x247c3a583e10a9e 0x3344cb867b0c1e 0x66c01885430562 0x22344554031898a)) (q (w 0xaf401f421d8ae6 0x9f613e803e84eb 0xaf412682e113dd 0xaf432d803e8563) (w 0xe9c53f42f18532 0x10c623d88ca87b3 0xbfc18082bd0501 0x5360a689ec8503)))) (q (q (q (w 0xbf215ec4c91259 0x1052226c301128a 0xcfc34a44599386 0x11ee4b982a9111e) (w 0x278a1edc7e507b5 0x2a4c2f54495819a 0x38401f44b58a46 0x93e127803e81c3)) (q (w 0xf0a13dc27b007d 0x7ac11d861102b6 0x82e105821282b7 0xfa109c2c7007d) (w 0x14ac01f41a18342 0x9ae135803e858f 0xfa134c269007d 0x9b401f42bb8576))) (q (q (w 0x3a612a80e884db 0xfa072c0e5007d 0x36c01f40dd81ba 0x38e071803e81b7) (w 0xfa1e1c57f007d 0xb2c01f424d849a 0xad615a803e8597 0xfa059c2550165)) (q (w 0x103c01f4027804e 0x1116222803e881f 0xfa262ca4f007d 0x206c01f426f84de) (w 0xa6014803e898f 0xfa265c8d7007d 0x13c401f40338066 0x85610a803e89db))))) (q (q (q (q (w 0xfa278c5f7007d 0x188401f44f58c2a 0x150e47e803e8a57 0xfa2bac5ab007d) (w 0x1ec01f411d823a 0x1b6036803e80f7 0xc8222bc25508ad 0x2dc01f432184aa)) (q (w 0x15fe37d803e816f 0xfa2c1c79f007d 0x1d0c01f42b7856e 0xeae1d5803e8b33) (w 0xfa045c08b007d 0x128c01f432b8656 0x95612a86688947 0xfa257c4af007d))) (q (q (w 0x158401f459b8dfe 0x16ae3e8803e8ac3 0xfa11bc237007d 0xe4c01f41fb83f6) (w 0xf1e1e3803e8727 0xfa1d7c3af007d 0x4dc01f409d813a 0x16e631a803e826f)) (q (w 0xfa176c2ed007d 0xac401f45c192d6 0xc6c1f2819e807f 0xf96369884e8563) (w 0x13c085802b0639 0x5840588aa88057 0x5d43b388cf010a 0x1ce431c802b021e)))) (q (q (q (w 0xae19c80c70b26 0x2840fc824f04d9 0x58417a81eb1552 0xc72058c8cf010a) (w 0x2c40b0c76702ea 0x1894147832b0056 0x12041e182bf11be 0x10dc19c842d0fbe)) (q (w 0x19ac248848f068a 0x140c19e84bc8057 0x25fc249843d0bb6 0x173c27f85990776) (w 0x167c2b282bf102a 0xec424940b18a86 0x109c17789b508d6 0x211c05881cf077a))) (q (q (w 0xc9c021884d121a 0x132c2e785af0b62 0x1f7c33582bf0a86 0x164c39688b3124e) (w 0x6da015c8330056 0x139c3f687f1021a 0x22cc39788a10b42 0x209439a871b0e5a)) (q (w 0xa3c23684188087 0x223c1c3804a8163 0x16f2025c5a10bba 0x204c42486af0126) (w 0x1d9c1c387390c72 0x16842ee85030702 0x22844b184e5109a 0x1fdc44784550e5e)))))) (q (q (q (q (q (w 0x164c39688b30056 0x2640dc80968127 0x155c13c815702a2 0x24c031899f06d6) (w 0xcbc39c86230d0e 0x140c1c08767111e 0x168439688b30bba 0x22844b184e5109a)) (q (w 0xac3fb85930e5e 0x1b7c065841480c7 0xd1c47d845d07ce 0x1792049c8a1065e) (w 0x105434882a90936 0x297c1dc8a530196 0x1e1c049804b07aa 0x18c3de837b04f6))) (q (q (w 0x204c3ef88490902 0x258c0f68299065e 0x213439788a10b7e 0x22cc2ee888f070e) (w 0x1fdc2d085930e5a 0x10042b340638056 0x1a1c424806312be 0x1fdc2d085bf0e72)) (q (w 0x164c39788a10056 0xbf4470814480c7 0x4b40b087868127 0x8fc049897304f6) (w 0x18c16782fd05fe 0xa64424858d109a 0x16842df896303da 0x1cbc450802b0fee)))) (q (q (q (w 0xac3fb81850b26 0x18e2c9872f1142 0x24e4828401037d 0x139c42682c91065) (w 0xc9c01587f70fbe 0x25e0d6884700c6 0x281c14e82850f06 0xac3fb81c70396)) (q (w 0x1cbc45087390d0e 0x3d405d40998b26 0x2e403d8787018e 0x257c13c855707c2) (w 0x204c3ef81ed012e 0x1cbc19787390d0e 0xa6403183270b26 0x275c14740978132))) (q (q (w 0x211c03d85870f0e 0x2e413c81ad0802 0x16ec4d283170b3e 0x1fdc3ef8849012e) (w 0x228439c86870056 0x18c19385930e5e 0xf2420840978532 0x10ba04cc787051e)) (q (w 0x22ec04c839907b2 0xba40b383390bde 0x1e1c147880508da 0xac3fb87df0b1a) (w 0x1fca04cc063064e 0x1f7c04c807b0172 0x18c193802b0fee 0x86458f88468133))))) (q (q (q (q (w 0x9ec13c8301035a 0x16fc3c385510b3e 0xc3419c82e7100a 0x1fdc3ef809904ea) (w 0x228439c86870056 0x18c19385930e5e 0x3bc3564099812e 0x2a3c06a80c104b6)) (q (w 0x183c343824512be 0x25c04c85930e72 0xac3fb88131092 0x7041e389c6812f) (w 0x1ce432c852d0162 0xbfc11482770b26 0xb3c17e827b0f0e 0x2660318327012e))) (q (q (w 0x21341ba8501108d 0xbfc13d87870132 0x1ce432c87df05fa 0xb3c03183270b26) (w 0x15ac0144099812e 0x2e429c81150ab6 0x9ec1f0844509e2 0x16fc3c3859f0a9e)) (q (w 0xa6413a8339100a 0xac3fb87df0132 0x164c39788a1065e 0x25c1678063064e) (w 0xc0409981148053 0xb4416b86628133 0x4300862b0206 0x22a41a5853e8163)))) (q (q (q (w 0x241c2f784db1176 0xd407e87bd08da 0xbc416140358fbe 0x2ba05dc58d020a) (w 0x1cbc19780cb8182 0x2412077c0290b26 0x2c4081c0d50332 0x96c01a80bb01de)) (q (w 0xb3c13980290d42 0x183c0318327012e 0x204c42485930e72 0x18ca014c02b0fee) (w 0x7c413e402b9202 0x8c402a802a806b 0x15e202ac1bd037e 0x57c05980b50932))) (q (q (w 0xb141d682b3044a 0x26f4239839b0a0e 0x3c406187bd072a 0x1ca4018827d0fbe) (w 0x214c2d688f30b1a 0x211c342827c812f 0x15404440b38062 0x244c01a86790cae)) (q (w 0x257c16980ed01ea 0x204c42480970166 0xc442381ad04fa 0x21440c18088806b) (w 0x9f433c86f9006a 0x9f201ac031108e 0x9f40cd8035132e 0x257c169802a806b)))))))) (q (q (q (q (q (q (q (w 0x20ca015c199032a 0x44c3de40558806 0xbb40b282b4812f 0x1ce41a8872c8167) (w 0x16cc23785e8816b 0x44c38240bb8b12 0x156c2b5826a81df 0x9e40e480b0821b)) (q (w 0x2d2099c55707ae 0x19dc46140b5835a 0x1cb405a8927059e 0x4de13d813682af) (w 0x744160812b0291 0x243c197893a8257 0xf9c1b388648293 0x9fc3c3415f87c2))) (q (q (w 0x11fc1bd4035806a 0x101c4274161889a 0xb2c070826882cb 0x6de12682928307) (w 0x211a0dcc089109d 0xa2404541c983ae 0x100433f41cb85c6 0x1a1c307845312be)) (q (w 0x73e42487390e5e 0x23520e8c5931235 0x257c07c86ad01be 0x73c34388a10332) (w 0x21240e887390e5e 0x77c16787bd1026 0x73e0e582e909fa 0x25400489350971)))) (q (q (q (w 0x136454b812b108e 0x156c2af83a703e6 0x21442ce85ad0606 0x13f416787df039e) (w 0x260e582e305d2 0x246c095c0d30acd 0x72c00481cf8f46 0x72e48d84d30013)) (q (w 0x29403481550271 0x191c3b383150a32 0x282439c839d0752 0x21340b6858f14ee) (w 0x38427880db0f46 0x2e401488450396 0xb8c48d87df0012 0x73a004c2e90f7a))) (q (q (w 0xb9c004830d0582 0x1442004c7df09fa 0x14ec0aac20d0422 0x2b4c48d41cb845a) (w 0x1ce432c8098839f 0x116c2c881ad0172 0xbf41ba8299108e 0x246c00487df0602)) (q (w 0x2e40d6809883a3 0xa64146845b108e 0x214439c865905fa 0x74442681cf0b22) (w 0x246c42980090fbe 0xafc49e88508133 0x164439788a10532 0x1f7c04c84f1109a))))) (q (q (q (q (w 0x2417e891b10a6 0xa643b6400990a6 0x2663ef837514fe 0x246c04c8a11108d) (w 0x1c5204cc7df06e2 0xdd417f85910532 0x9143ef8a11108e 0x15142648832839f)) (q (w 0x7620e8c7f509ca 0x37c42889870052 0x1b0c0e887df1092 0x211c07c851b122e) (w 0x183c44c8a6904f2 0x164439c872f0d0e 0x73c16784fd05ea 0x1f7c1b88009048a))) (q (q (w 0x246c04c87bd0baa 0x23943714099909a 0x1e8a0e7c5970e6e 0x30c0e781770502) (w 0xa3a0e7c7870b1a 0x21143c385ef08da 0x30e3c380c3039e 0xdd44238a6b0a01)) (q (w 0x30e3c380c30fbe 0x140c28d876b108d 0x6e404c884d0186 0x84c0d0826c8133) (w 0x68622782d48187 0x23da0e7c16d1579 0x16c08a41d19096 0x7ce066852e83b3)))) (q (q (q (w 0x7e61be84e30f89 0x6ba01dc03b12bd 0x199c31480771546 0x16c401f41af87aa) (w 0x84e06a82b0807f 0x5d612081750ec9 0x214a112c4331221 0x44c01442418226)) (q (w 0x596089816504d7 0x264a139c3f704d5 0x9ce1fb82730806 0x1e120b2c3fb02c9) (w 0x9cc41f427784e6 0xa06111883684ff 0x9fa142c14502c1 0xdbc2e7427f87f2))) (q (q (w 0x2c5413b42898866 0x154427427784fe 0x59413b811304d6 0x9ae063897c80ab) (w 0x1e143ec81750f41 0x270c07a86b282eb 0xcbc41c87850fb2 0x9cc0b285950e5e)) (q (w 0xe241bc843704fe 0x9de1398433085a 0x124c1fa838b0019 0x5bc3dd84670512) (w 0x39406e810f0d72 0x5d43b285830172 0x1ce431c87851056 0xb3c4c740dd8b2a)))))) (q (q (q (q (q (w 0x3741db85170926 0xf0c2ca872d1166 0x167c2b78565057e 0x210c3ed85430b5e) (w 0x9cc13f82770996 0x44c419816500aa 0x21d44af405584e6 0x37616c889f1166)) (q (w 0x1e443ac8a0111c5 0x5d61d486a482cb 0xcbc53a883b0da1 0x155c12382330456) (w 0x15cc21289bf0c62 0x15c019819b019a 0x6e20bdc5b702f6 0x89a0dcc52d0b1a))) (q (q (w 0x5ec3b3864d0b62 0x163448d87870872 0x1d4c42282c50372 0x19b401a87df0af6) (w 0xd42bd87df058a 0x18dc3038354806b 0xc442381f10cf6 0xcc2c6891b0f0e)) (q (w 0xd43d1884502ee 0x1542c6891b0f0e 0x34c14c845a806b 0x1d9a0bdc2c50f46) (w 0x14bc504861102e6 0xbd421e838d072e 0xe542f482cf09fa 0x6ec1e285870a4a)))) (q (q (q (w 0x14b442285ad012a 0x249c39c86590d0e 0x26402a85970e5a 0x34c3d1800901aa) (w 0x17542b380cd0c4a 0x2e406987a3152e 0x264296817b0ace 0x151c28188cc82f7)) (q (w 0x9ec2ea80088373 0x6ee22584b68013 0xb3452c870b0e49 0x1c8423d86f302f2) (w 0x1d9c0dd88650bca 0x7b424d849f0726 0x5344f689630f7a 0x212408287810b42))) (q (q (w 0x228444c87390d0e 0x1cdc472872d1166 0x1cbc2dc831b104a 0x6ee13d891b0b1e) (w 0x6ec004c00910a5 0x23942ea82ea8377 0x2448d858f0e6e 0x64c16d817c83e3)) (q (w 0x1ef40f887a30afe 0x22cc39788990f02 0x9ec004858f0e5a 0x21440fd884d1236) (w 0xe4c3b341f18376 0x1cdc47284850752 0x7ec426891b0b1e 0x7c60f881bb10a2))))) (q (q (q (q (w 0x17540f883931341 0xea42bb422b8012 0x7ec426822b0ece 0x8ae48d81bb10a2) (w 0x12b427582ad0b8d 0x1a543b382331446 0x45c18c833f0726 0x64c1578143098e)) (q (w 0xb1c2bf82430be2 0x268411587a301c2 0x21340f884410896 0x21441e182bf03f6) (w 0x1cbc39a871b0376 0x21243c0858f0e72 0x246c00485d504f6 0x6ec03188448377))) (q (q (w 0x210a031c91b0012 0xafc13441bb93da 0xdcc47641f18786 0x7ee1e182bf0996) (w 0x6ea115c3ff1069 0x91e13d80270532 0x210c114877b13d9 0x36c036426984f6)) (q (w 0x6402d80610026 0x9ec3ed83711416 0x1b603183ff04d2 0x7a4356801f0fe5) (w 0x1bac2df85c30b4a 0x29c06d808b0532 0x1ce432c85b70f02 0x64c2c8872f1142)))) (q (q (q (w 0xdf41b181d084d3 0x282453b85a503d2 0x1bac3ad85bf0b86 0x9c030829904ea) (w 0x22842db827b0f02 0x1ae2030c5910e5e 0xffc03081e984d2 0x1ce432c81c1034e)) (q (w 0x1860278a550b22 0x162c1fa81110ac1 0x1142448837087a 0x38413a808a84d3) (w 0x16c3ad826884e7 0x1cdc472827b00c2 0x1ce432c879907fe 0x29540c982730b22))) (q (q (w 0x17442944061809e 0x7ac123837108f2 0x4342cd82bb061a 0x9ec00280e3004e) (w 0xa6423c81ba848f 0x4342b0808b07ea 0x19c022811104f6 0x16c0f44045848e)) (q (w 0xffc0308247008a 0x1b452a81c10326 0x18c2c887390cb2 0xeba022c04f11be) (w 0xffc031404f8576 0x19743f2886480c3 0xf843c0856902da 0x7b4343832f1166))))))) (q (q (q (q (q (q (w 0x1cbc39684d506c6 0x12242c789a50e72 0x2e43f9843d090a 0x18403181050dda) (w 0xf6c432406791be 0x1ce43438781029a 0x1b62c9872d1166 0xc7c19a89e5106d)) (q (w 0xf44421858907ea 0x1b435c83e10aa6 0x13543768063020a 0xf9c1b3872d124e) (w 0xf842a785bf03da 0x164c39788a1065e 0x38c05c88df134a 0x186030806701b6))) (q (q (w 0x1502033c27b0229 0x184033410d84a6 0x2af44214045808a 0x165439b88e50f76) (w 0x1d92030c8df0eb6 0x58408687a10aee 0x2004258827b00c2 0x9ba030c8df008a)) (q (w 0x12c413d806101c2 0x220a030c0451002 0x19e3d687c7060a 0x9ec06d824f03e1) (w 0xbbc03f80788223 0xe001805b00fa 0xb402dc22103b9 0xc8c013804f0b56)))) (q (q (q (w 0xadc28c82f90006 0x44415f88df0902 0x20042588061046e 0xbe2001c27b008a) (w 0x9c027802d00b6 0x76412683230a32 0xc07081830afe 0xf0c13d8061046e)) (q (w 0x200408884b1057e 0xe03183ff008a 0x13b42d681fb044d 0xafc25880030b12) (w 0x9ec02288010786 0x9ec10a400380c6 0xe001891a804f 0x9a016c3ff107d))) (q (q (w 0x93414b40278fde 0x16e3f78370808b 0xe943a4870f06ad 0x249c2d185a510b2) (w 0x269c4d188c1123e 0x20a2030c3d31162 0x1a403584c1002a 0x120c30e8139107e)) (q (w 0x14f41ce83a513b6 0x29440228117024e 0x167c14c84a30452 0x209c43989a30b86) (w 0x1f24174843f07a6 0x1c6c36486470892 0x247c3a4870f0d8a 0xcbc37381750ee2))))) (q (q (q (q (w 0x5627380031162 0x230444a87af110e 0xc1e980b901c2 0x3140bc81f480c7) (w 0x622034c3e90902 0xa0c1c18211103e 0x236407584e703da 0xf4c452892f11b6)) (q (w 0x111203cc4470b42 0x3aa03ec7ef04f6 0x221c14c800302f2 0xafc44282750f5e) (w 0x1fc03e877080ff 0x1f63f782bb03d6 0x102a03fc1130005 0x9ec414811500be))) (q (q (w 0xa02fc00307d2 0x13c4744111805e 0x13e045818b04f6 0x5e403480d100f1) (w 0x17c05380b70f5e 0x1fc3b88801009e 0x21cc443885d004e 0x9ec00187810222)) (q (w 0x22c0c5807a804f 0x17e0778002809f 0x220c42d85a100cd 0xc419d87c080cf) (w 0x1b4c00184470686 0x1dfc00187330006 0x17c027800300ce 0x50a02fc003005e)))) (q (q (q (w 0x22c13d852b0be2 0xbc1f2405f80be 0x101c034c00307d2 0x10a4034405f80be) (w 0x9c20287d680d3 0x17c02780030852 0x9e045827b036e 0x16843e483050f5d)) (q (w 0x17e3998002809f 0x1a203cc02f110d 0x9c1d58293049a 0x9e13d808b0316) (w 0x101400184070fad 0xc1f4840b00d3 0xc411c84ce80f7 0x9ec180830d0ac6))) (q (q (w 0x41403d87ab02fe 0x236203fc0270576 0x26b44ad82f30706 0x5e42f7843d135e) (w 0x1dc411482190752 0x1ebc369821511fe 0x5fc100802f10ba 0x1e041f18019061a)) (q (w 0xaec13a829904f6 0x102415f880107a6 0x102402d408b8006 0xc03f802f0116) (w 0x1da202dc069004e 0x1d6c3df87a502d6 0xbc462885c80ff 0x29e03480030117)))))) (q (q (q (q (q (w 0xf62d0803d0b7d 0x22c401082030cbd 0xcbc36085a509de 0x5e4373895b1146) (w 0x1ecc3ba81750752 0x1e04053803d10f6 0x200413a82990006 0xc34100805b057e)) (q (w 0xf6013852d07c6 0x26843bf85a1116d 0x22e43df40a787d2 0x29e16780a710c2) (w 0xf8c01e8215088a 0xa64001827b0a5a 0x1a401382bf1002 0x29c180403d80b6))) (q (q (w 0xa6413d8067047e 0x9c15f880104ea 0xc01e805b00d2 0x19c3d5821480cf) (w 0x2172033c27b020a 0xc044802f00fa 0xf402d8069004e 0x17c075877e807b)) (q (w 0xafc40082990006 0x19c01e807f00b6 0x9e013827500d2 0x6b400a84e700c1) (w 0x1e04017885d0f5e 0x1a407080b90006 0xc07780270812 0xbc44a885c807b)))) (q (q (q (w 0xf403c805b81de 0xc01380b90812 0x5e4062403d80d2 0x1f0c1b88771110e) (w 0x1ebc41480ff0f92 0x38407180b910ba 0x4143d5802701b6 0xc034801904ae)) (q (w 0xf601e8003005e 0xcbc3b286e702e9 0x210c41a83e1026e 0x1eac01380b90ad2) (w 0xc01e83d3020a 0x3bc13d814100d2 0x1ea02fc2570006 0x1ea01ec05f007a))) (q (q (w 0x4c420f405f880a 0x1a8c1f785a30f6a 0x22743a483a5073e 0x247c20e8063002a) (w 0x17c42e88b10d7e 0x1ebc43983d30172 0xbc01e80ef01c2 0x6200ac003004e)) (q (w 0xbc3f7801506e2 0x1f0c3b840158006 0x2174062804f02f2 0x1ebc07780b9080a) (w 0x36c071882901c2 0x54443807b004e 0x16a027c003005e 0x221c027887f080a))))) (q (q (q (q (w 0xc017807b002a 0x1024001c0270172 0xf40018031106e 0x218c04782568007) (w 0x560188003020a 0x95c00a81d70005 0x246a00ac58d1236 0x562c6801501de)) (q (w 0x11d44e9856d14f5 0xcc445783f4804f 0xf62c3851b08ea 0xf457084c31069) (w 0xf63f1851b0176 0x217401e802f1089 0xb64389404f8062 0x17e018884680b7))) (q (q (w 0x1860898a270db1 0x1bba031cb150065 0x1b841f4806300aa 0x1eaa031c3fd1052) (w 0x159c0194067820a 0x2243f74069831e 0x3bc03386e100d2 0x1aec02a86ef0026)) (q (w 0x18603086ba80cf 0xd3c1ac80631369 0x18435d806706a6 0xd641a783530712) (w 0xc08e406180ce 0x19e001894e80c7 0x272034c2510ea1 0x161c25d407992da)))) (q (q (q (w 0x1f625380ee80f7 0x2c2012c1990049 0x3340c6407f8f02 0x53c0ac8488811f) (w 0x183c4a0409d94d2 0xdc03f40a78e72 0x7b404984010a22 0x30432c87d508a6)) (q (w 0x263439c872f01aa 0x1a7c0cd802f0b2e 0x186001810500c2 0x18603080151051) (w 0x2c603082230dc1 0x1b6c0188b151051 0x2c603086e10162 0x4e41480130111))) (q (q (w 0x1bbc1f480b10065 0x18603086e10f36 0x2c63f889630e4d 0x18436c802f0025) (w 0x157407280c280c3 0xd2435940b78ae2 0xdc000863d023e 0xe8403540018156)) (q (w 0x422181c7090e 0x1fa44b383690d9a 0x174c30c867b123e 0x43c01b85f50bf6) (w 0x33429081490c62 0x234c2e940018156 0x60668001027a 0x5c130855711cd))))))))) (q (q (q (q (q (q (q (q (w 0x147200bc01b003a 0x4ec321841d11ba 0x18c408780170002 0x2402000c0cd0292) (w 0x178a00bc641113e 0xda424a84430a26 0x1a1c19787570fd2 0x197c16c89010d02)) (q (w 0x178a00dc29b0542 0x1a1c459895f041a 0x106c24a86c90d7e 0x4e408f8349068e) (w 0x18ec06680170036 0xa6c150865f05b2 0x1ac0488486802f 0x123200dc61b0886))) (q (q (w 0x1b9c09c801b06ca 0xf84364832f0c8e 0x43c00b854f0516 0x5e31d82a1019a) (w 0x243c44f88a704bd 0x105400b86310c5e 0x33407680f5048a 0x12fa00bc2a10536)) (q (w 0x200dc5af058a 0x5e0788177002e 0x7601880150f15 0x59c2b7804907e9) (w 0x1ae2c484790a52 0x10605280410141 0x2462f785270bd9 0x2792050c02f0051)))) (q (q (q (w 0x183c493874b099a 0x11dc46540a58ce6 0x48c04380128157 0x4e0b181670242) (w 0x8601180210cfd 0x2152043c60b0d31 0xf642d8861007a 0x25543df80f100c5)) (q (w 0x15c13540638796 0x6fc02887a88187 0x2f43568961018b 0xabc150829b0ffa) (w 0x196448b819b0d86 0x2f6122860f019e 0x1efa023c589008d 0x1ee43d280f112b2))) (q (q (w 0x183c12285890fc6 0x2562067c5950e72 0x257448240d18b12 0x29a412d807f0332) (w 0x19643438245035a 0x3f42ca87390c1e 0x215c06887bf01f2 0xfa402788550fc6)) (q (w 0x35425987a481ab 0x33c2ca87390c1e 0x55c2b786ca819f 0x1efc23c82e90bda) (w 0xc3c4859501e2 0x16240278855019e 0xdb425a40cf90be 0x13dc3ee85c9081e))))) (q (q (q (q (w 0xd6a06ac3c30b5a 0x265442040db8066 0x146c070cb1f0ada 0x29c2ca40e38fee) (w 0xf0c15f85ca814f 0x1a1c0d6890881cb 0x3ae39689270e72 0x1c00680110f35)) (q (w 0x1f2a087c433085a 0x28da088c79501e2 0xc7c2818115915e 0x45e232815701d6) (w 0x44006800700c1 0x119428d8114800f 0x4627d8546801b 0x3419880070782))) (q (q (w 0x22e0458844801b 0x45616882d70d25 0x1a08ec15114ed 0x121208fc47d024a) (w 0x20421a411d823a 0x10602080a300e6 0x59c2b78049146d 0x1262c484650a52)) (q (w 0x74c27c810f0b9d 0x77414884608103 0x8940408523000e 0x2064ea80ad03a6) (w 0x1aa051c10f09bd 0x2814395406b85d2 0x28140238080815b 0x2061cf848a808f)))) (q (q (q (w 0x43e0928431000d 0x3c002800b00c1 0x21dc03b87b0800b 0x1a005c78110be) (w 0x11bc29a400f88de 0x61c5728007130e 0x22c3c441218b12 0x53c0ac8a08824b)) (q (w 0x2ec0138006824f 0x2ec00340278a36 0x28a05dc1d301aa 0x11942c383c308d2) (w 0xc7c56685ec8147 0x1a1c5348157059e 0x20da098c5890e72 0x3c409bc78b07fe))) (q (q (w 0x5ec4aa8a110f82 0x239404e41138226 0x165c39c86870e6e 0x1aa04ec0f1026e) (w 0x2c543c5406b87fe 0x27450887c100d6 0x1ac0e487f680d7 0x1ae00c8113005e)) (q (w 0x1ae0358a1110a9 0x165403584650261 0x2b407887c0813b 0x2741fd878b028a) (w 0x1ac050806b0b1a 0x159c04a888880d7 0x1e8403dc28d00f6 0x27603583ff000a)))))) (q (q (q (q (q (w 0x4ac04e83ff1081 0xec0478566813b 0x4743018660811f 0x1e0439b88e501fa) (w 0x32c45087d30206 0x44e2cb872f065e 0x1fc116803704cd 0x3cc3568511010e)) (q (w 0x96c3e980cb0226 0x183c1f485d5013a 0xcbc3c088a10e72 0x91408285970e5e) (w 0xb5c105409d8206 0x1cd40d38155045a 0x9142cb87390d0e 0x17ec079865e826f))) (q (q (w 0x4dc09cc7810196 0x40c397832f01fa 0x165c39c860f04b6 0x2741154137848a) (w 0x1e5403d8776813b 0x14078812b0226 0x159a035c09d00d6 0x1ac4aa809d0642)) (q (w 0xba445d861e80f7 0x196c2b982990ee6 0x95440e87cb0016 0x142ea807b0f2a) (w 0x5142cb87390c72 0x2e035858d013a 0xdc19b810b0929 0x7041cf83a50752)))) (q (q (q (w 0x1444043822d0396 0x96c3e980cb0d5a 0x1754035800b01e6 0x1ce430786590c72) (w 0x1e0439a871b1142 0x9142cb872f065e 0x115c2b3400b8206 0x2e00c809d0016)) (q (w 0x154005406b87f6 0x1ec078879480f7 0x3c43c6407b80d6 0x1ee035807b026e) (w 0x51405683f70f75 0x2c2c6806b00f6 0x51405681a880f7 0x2c03d806b0f22))) (q (q (w 0xbc0bd800b8b1a 0x1fc116873080d7 0x96c3568511010e 0x3cc12281130206) (w 0x41403587f70196 0x211442488130baa 0x183c32c802f0016 0x165c397832f0e72)) (q (w 0x1ac18987f680f7 0xbc03d8787019a 0x6cc00580a10016 0x1ae001800b8016) (w 0x284c0408a2f043d 0xfa4019806280f7 0x1ac00585d5129e 0x2062c4852880c7))))) (q (q (q (q (w 0xfa4031803310bd 0x2c03585d5129e 0x20d41e8890a80c7 0x48c28c8a7e813b) (w 0x1212056c2750166 0x114415440b382a2 0x170c0cb85a501fa 0x139c560819d0c1a)) (q (w 0x1e0451286971436 0x239439788a10f1a 0x1fc2085c58f0e6e 0x2284085872709ce) (w 0x29dc1be872f074a 0x1e043c68a090b1e 0x18c03583e90baa 0xfa400580330016))) (q (q (w 0x1cdc47280b28217 0x16942ac40b38b2e 0x183433085c3032e 0x5b405984e71582) (w 0x22843e9832f1492 0x14ca059c5970e5e 0x65c2d2822d026a 0x183433889a50b86)) (q (w 0x1cd438d84e71582 0x165c39788a10fa6 0x44e00580630216 0x2b43bb84e70ded) (w 0xea450d87590172 0x1405987790226 0x18c2cb872f1142 0xcc005810b00d6)))) (q (q (q (w 0x1de2085c3e90016 0x1bb424480330166 0x42c21e84790006 0x2ce03183e90016) (w 0xba4040859f0c19 0x1cbc45080f10f7e 0x2c00187890b1e 0x17b2040c0b300c6)) (q (w 0x1efc17485890ae2 0x47c10b87688217 0x12bc417883500ae 0x2c4c13641138172) (w 0x2b43b488710326 0x9d42c48005065a 0x1e2441a82e90226 0x2741f041138f7e))) (q (q (w 0x3c408581130fc2 0x196404085890016 0x163c397832f0e72 0x276059806b0f12) (w 0x27cc0a1807109f9 0x15bc1e882950bda 0xcb413a858907ea 0x5bc3d28769106a)) (q (w 0x1cbc197800b02d2 0x1ac04e87890b1e 0x73204ec0b30102 0x99c0d289710a06) (w 0xcb42c4823300ae 0x12bc10b811e80af 0x20d402b8769015a 0x1cd438d800b000a))))))) (q (q (q (q (q (q (w 0x1efc17487890b1e 0x2cc040806b013a 0x1f844d5405780c6 0xcbc450806b00ae) (w 0x2cc031858f0e5e 0xc078878880af 0x2cc02b84790f7e 0x13f404840578016)) (q (w 0x1ac078878480c7 0x1eec17480488103 0x15c1fb80570102 0xc8c19a8a368093) (w 0x13144bd856f016e 0x162403187850d16 0x15c024806b08ca 0x15c1fb80050016))) (q (q (w 0x1f644cc89a480c7 0x124051806b1082 0x18c002800b00ae 0x12600c805707ee) (w 0x175400480330f0d 0xbc02488450016 0x92c1eb87208013 0x12405080088017)) (q (w 0x91415787fc8013 0x1262c887390c1e 0x15e42f8acb10a9 0xdd4132840d05fd) (w 0x1ae06887a680c7 0x2064358a410f81 0x3a048c0c10d59 0x162453881d301aa)))) (q (q (q (w 0x27dc2528324801f 0x6b4084849711ea 0x1cb4493872f1132 0xa0c4688090813b) (w 0x245c0cd856712c2 0x1ce430786590f02 0x40c2c9872f1132 0x12240b983368123)) (q (w 0x6ac300869d05be 0x6f452a843d0182 0x65450a8997120a 0x2440ef81c7038a) (w 0x19643c080050206 0x1cdc47287390c1e 0x2642c485d50b26 0xb3c004852d01de))) (q (q (w 0x28600780da8123 0x1407780990122 0x24616780090a5a 0xdc03f80cd0469) (w 0x1cbc19780cb0206 0x1ce4307824504b6 0x96c35681c10b26 0x40c12280f30196)) (q (w 0x1ce430786590f02 0x22842db89fb065e 0xf9a03fc5930e5e 0x1ce432c8191003e) (w 0x7e2c9872f065e 0x54c30983a100b1 0x21c2ff81d10356 0x127c15781bd14aa))))) (q (q (q (q (w 0x1b042e185510b4a 0x1ce432c87810b7e 0x16dc4fd873711ca 0x1cbc412801f1142) (w 0x5b404d40a38b26 0xa0c3c082d70a66 0xaa431380d68137 0x1c9c24f83b8815b)) (q (w 0x282453b837d0162 0x51c05480ad026a 0xa0c04d8209037a 0x1e0441280330146) (w 0x239419787390cb2 0x22842db89fb0e6e 0x7c03f85930e5e 0x65c27987d48137))) (q (q (w 0xfa42c9872f0136 0x262048c0910baa 0x242968091005e 0x21143c7800e8123) (w 0x14077885f00ae 0x15e42b85930012 0xbc04dc0cf1089 0x2404880570b6e)) (q (w 0xfdc4204091859e 0x16fc11e89808147 0x28542c8872f1142 0x16242f6859f000a) (w 0xbc296809908ca 0x275405180ad8012 0x244017852d0132 0x2b3a048c2cf0012)))) (q (q (q (w 0x3ac05a8503063e 0xd742f740a38b12 0x1e9a058ca710146 0x204059c187020e) (w 0x2b2c07140d590d6 0x10f40048a6901aa 0x3562378475000e 0x35400788010221)) (q (w 0x1402b80b108f2 0x163c39c86870012 0x3cc06586ac81ab 0x27ec19787810a22) (w 0x163c39788a10b6e 0xc019878a81af 0xf400f80d71462 0x2429685d50146))) (q (q (w 0x24406a858f005e 0x38e08180d68147 0x2d41bf84ab0071 0x1e0401781ad01d6) (w 0xe639689270e72 0x1f0400180f10f15 0x121401c8063016b 0x2400289fb003e)) (q (w 0x239439788a10122 0x10f42db858f0e6e 0x11d4003835f08f2 0x28c07180cf08de) (w 0x24400480d50b6e 0x1e9c1ff8120803f 0x1f0405e80f1106e 0x21ac43181d312aa)))))) (q (q (q (q (q (w 0x242968781000a 0x163c39c868714d2 0x1344a588408073 0x242c480390a36) (w 0xcc2ea80668073 0x21aa01cc02f0072 0x2102031c7c10166 0x13ec2a3836d130e)) (q (w 0x18c15e84fd0a62 0x145348511034a 0x163c39c86870b12 0x2ec06d40638012) (w 0x11bc2f3800700c6 0xe421e847908ea 0x16240178009000a 0xc5c24f8a808073))) (q (q (w 0x6b413c81bd0236 0x228439c86590d0e 0x163c39689270e5e 0x19e17480b480c7) (w 0x19c02680030825 0x1624004858d00c6 0x42026c0910072 0x1c27e8531073a)) (q (w 0x11d423785e7090a 0xe4071804d087a 0x16240488009000a 0x163c39b88e5003e) (w 0x13653484f48023 0x1a1c008803d019e 0x175400f858f0e72 0x244004852d000a)))) (q (q (q (w 0xbc004852d0132 0x26401c80d48023 0x7e01780090a5a 0x16ea01cc24504b5) (w 0xc2a031c9eb03da 0x242968099000a 0x11e413280b480cf 0x24296809900ce)) (q (w 0x167c13c81ad09fa 0x7c01c80630aa2 0xbc00881df0122 0x228439c860f0d0e) (w 0x3a033c58f0e5e 0xf406784fd14d2 0x163c39c868700ce 0x175400881df0132))) (q (q (w 0x244004852d000a 0x2b4058400f805e 0x14b404c859108ca 0x1e2a008c009005e) (w 0xba43e080f107f6 0x13f41ba800c80cf 0x44033851b08c6 0x3c04c8591022e)) (q (w 0x242968005005e 0x1384431400f8122 0x452008c4d509ae 0x245c095808103c6) (w 0x1ce4307800f0f1e 0x4405082cf0b26 0x3c002801f059e 0x1cb4493872f1132))))) (q (q (q (q (w 0x2429680990b26 0xb3c0264011805e 0x4442a805710be 0x1ce43438009000a) (w 0x49c04340118b26 0x40c07980d7040a 0x22844cd85b713f6 0x1f02026c5930e5e)) (q (w 0x1e2c078807700d6 0x1e0400480050006 0x6c4412809c80af 0x27ec026809900ae) (w 0x3c004852d0baa 0x1cbc45087390d0e 0xbc2c9872d124e 0x442db809b0b6e))) (q (q (w 0x382008c009005e 0x7c04c82cf1596 0x24008851b0a5a 0x44004804f005e) (w 0x130c2648026803f 0x26401980030f0a 0x14b400285d5009a 0xbc008800f0012)) (q (w 0xf4422401f803e 0x14b42ea802f003e 0x4600480110952 0x4c416782bb05fd) (w 0xc2c0078229022e 0x24296809908ca 0x442c88005005e 0x146c231800c803f)))) (q (q (q (w 0x3400f886a801b 0x26423280470616 0x8a4004852d000a 0x7e008802f001e) (w 0x20dc08b82cf0159 0x242968099003e 0xfdc0088597005e 0xbc004852d0132)) (q (w 0x34185401f8022 0x3c114800508ca 0xbc004852d0132 0x50a004c01f0022) (w 0x79c22d400d82ba 0xec56d400f920a 0x53416d800f1376 0xf9c01085f88023))) (q (q (w 0xec56a81f30c52 0x7e06582450f02 0x20f4505810d0a75 0x9e227817c8043) (w 0x262421a847702cd 0x1421586bd0106 0xf40558094807b 0x6842858010807b)) (q (w 0x4608e83a5141e 0x37c1b3802b00d9 0xf840078263134a 0x183c22d890507ce) (w 0x240439b88e51142 0x1cbc19780cb0d0e 0xae2cb87390206 0x860868a1d0041)))))))) (q (q (q (q (q (w 0x210201ec2c50079 0x2e4010803d0346 0xfa416782d30056 0x443dd87350e36) (w 0x244218901107a 0x1cdc472812d1072 0x1ce4343872d1166 0x4a2010c7810b2e)) (q (w 0x180c48283e7036a 0x14440f989bb1396 0x20f400880210076 0x239439688b307d2) (w 0x4b439a871b0e6e 0xcbc06586871202 0x20e400488430e5e 0x1e042cb87390206))) (q (q (w 0x29a41bf85148023 0x283c16d811d0c02 0x239439688b301fa 0x1ce434389010e6e) (w 0x48c0ff40218b2e 0x10ac0c38763000e 0x4e201dc005058a 0x1fc2008259018a)) (q (w 0xec42089ed0f3a 0xfa416782d30056 0x1a1c480812d0cb2 0x843dd87391072) (w 0xcbc06580110a5a 0x2442185970e5e 0x8404787810206 0x210c06580110a5a)))) (q (q (q (w 0x1a1c3c0800907d2 0x165c397832f0e72 0x4ac3d040118206 0xaac12f40118022) (w 0xa7c009402184ba 0x4e002806f00e2 0x144c381eb0571 0x8630780208057)) (q (w 0x3a201dc2e505fd 0x1a423886bd00de 0xb1430f82f903aa 0x274400b403d800a) (w 0xd84366401782ee 0xf841f3848d0046 0x243c19786f1132e 0x3d406686310c72))) (q (q (w 0x122422584430afa 0x5e0bb80171426 0x5a000c1770001 0x1b0a00bc873104e) (w 0x8e487832f1316 0x8c31886e700f5 0x5c44389550f92 0x21cc0bb81fd110a)) (q (w 0x33442e887f104e 0x1adc30886a6802f 0x296c0a28085076a 0x1421582c503ee) (w 0x56c0a2803c808f 0x1dc40238439077e 0x155c010403d800a 0x117c40886f105ba))))) (q (q (q (q (w 0xf43e4844f079a 0x33410e8873107e 0x5c3d7885d10fe 0x20fa010c5b70f26) (w 0x840b887c9007a 0x217443f80cd043a 0x863c980170f5e 0x8401ec1e51109)) (q (w 0x1e4c43f80cd110e 0xb140a284dc8043 0x1ebc010803d000a 0x33410e8771002e) (w 0x5e43f885d0f26 0x8600281450709 0x91407a80ed061d 0xf63c9882710e6))) (q (q (w 0x843b880230d8d 0x255444380010532 0x33441388730296 0x1e4c42e81fd110a) (w 0xa12000c7930e32 0x247c22c4021800a 0xf4480867b0cbe 0x8c340882710e6)) (q (w 0xa741518793019a 0x221c01088850436 0x1ebc3c9801701a2 0x1e4c38c80050002) (w 0x5e00281dc8003 0x1462010c00503d5 0x140f04023800a 0x11e002808c807b)))) (q (q (q (w 0xe9a026c0050985 0x14278404f800a 0x19e002830680af 0x7ba034c0050ec5) (w 0x14064406b800a 0x1c6002821480df 0x20fa002c0050755 0x6016800107ee)) (q (w 0x401882810f09 0x2016c001002a 0x213a000c02d07fa 0x1e4a016c00101de) (w 0x1de000884f01ee 0x1ee016839110fd 0xba4026882d1461 0x1fe11d8418809b))) (q (q (w 0x3744a089b90049 0x1d2c39f860f1166 0x21cc22385a10b7e 0x245a012c001109e) (w 0xa1c1074081814a 0x19cc38084f307d6 0x134417d84970102 0x13443481ad122e)) (w 0x1f2407d8025110e 0x1ec000884f01fe 0x12c02d107e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429388853),(1,1253428),(2,132503500480564),(3,14631420108),(4,2089081),(5,227057339219987),(6,67404551135445953629249676),(7,307045703659788632252475473940),(8,968383879168401461),(9,77077212070959999075065976),(10,2039961),(11,12483674284),(12,1966192),(13,139104597270685),(14,16710942744),(15,841892929828660413753899335704),(16,12819202207),(17,12483698833),(18,1116958684795600949),(19,7748761920290473466514164722991135),(20,123709420413014),(21,9335151512112027918493),(22,136347764326453),(23,991319),(24,2040039),(25,53332085735449),(26,139104932773974),(28,169333179719725),(29,103365905604767),(30,76473450466214450390360209),(31,1139513520733528116),(32,594277112988789783760586473607),(33,1032555938708541834870754132021),(34,9224227824150619832372),(35,9335178533707510562868),(36,36573917050352873840549894),(37,519972560685190730473846523740230540312606),(38,77078171670987687104602232),(39,16174760113),(41,27986337860),(42,2072801),(43,140203907285044),(45,1720444884832100399),(47,136903559790678),(48,9798992004),(49,1711436586065797165),(51,1139544862318362798),(52,132503903371450),(53,132503500480669),(54,479138676654715256081992935714119160791064),(55,9039990068094098989213),(56,101165741252660),(58,5132058769976568396451934513971388),(59,136349643374645),(60,1139543209225363508),(62,69826572460119),(63,9408920463560110497937),(68,2039920),(69,123159664861280),(73,732898286653397560838865584136),(75,139102583504926),(83,66524480446500),(87,22817177619),(91,1130498624762978356),(97,66522399842321),(108,9150292209824074612856),(114,139105000063028),(115,131955757547545),(119,1015895),(129,8120606725),(132,24025817167),(135,9408758316380131139729),(140,1032478867289171909012273487901),(146,123159664394264),(149,8120606749),(153,3992255358286323781031142260859408628232421380),(156,6896328786825306281013021149020164),(159,4649142514809257517109),(160,828732158814068839),(162,136351858229301),(175,3791548654988893375957387316899254252175818772),(178,111230030526327580238028824),(186,1585329197751181329),(194,208915733127281),(195,139104395829405),(207,1387137825643855877),(208,1720444883153936415),(215,28318010485320630563050929932635490036392457912349),(220,596758433233548793647452856382),(228,8486466112953711771701),(231,1585336894332592157),(235,68727060881461),(237,195719646912557),(243,37480611392548597034950684),(249,11437368669356293341205),(252,13577312605487638372397),(257,218258897125380),(259,7220817622970876512676089870794788),(265,186937646686213),(267,7564070381167729320071),(279,1783483730447704081),(282,68727597342740),(288,139654957023358),(294,12550823988),(310,9002857882567748780084),(318,16711622708),(323,1860040527677186086),(343,238047623241764),(351,16980090932),(358,66523675017252),(379,69827377963116),(388,117657945710616),(392,1657386792527863825),(404,8701468193310462288450199470120989),(407,3416405),(409,9076798001593970188423),(411,885524789128048197636),(415,122408425186410819356295234),(416,76473561164705936614850716),(422,15053020595190753755202),(429,16912449560),(443,14093884498192760496175),(455,20669964308),(461,981902380337037398),(476,22817759300),(481,16980549684),(482,139103657705574),(487,169328817643549),(494,210015244632123),(502,139102583488540),(504,1585336895406874703),(505,1085494517682479280),(522,218257487503364),(528,2040049),(533,1139531116677685405),(592,132503903371409),(594,23891558405),(598,34156176199688194714189870),(610,968361341596360756),(644,1842008534095642628),(647,314470321470415540720478142508),(648,66524614664230),(689,140204444549172),(698,139102919041076),(702,218271848857625),(730,117658348077081),(736,136905708339252),(739,1878070867628875802),(754,1860055372158091323),(765,1787965337157812228),(767,1751958533056086060),(768,1823994134176776196),(770,27985281092),(774,208915598884977),(775,3547445),(779,3350793),(790,3350807),(793,32038969451239472898449412),(796,3547417),(799,3350811),(805,9076883578784056991945),(807,3350817),(812,3547433),(815,1783483730447679532),(817,1819512527466643500),(824,1657393389933035568),(833,3137847),(835,3547447),(836,14942340130748496445506),(841,37480611392548597035008028),(843,3350845),(853,15827855906080488570906),(854,32038969451238373051219972),(855,14610298737421724516418),(857,12544263394565292081156),(858,1657386790648520749),(873,136350046027863),(878,1787965339506745350),(882,1918587497650908610564),(889,3911007009242331013124),(899,713087618361816311629506379800),(901,1720545490481061935),(905,14093884496544566591535),(909,3481969),(912,1860053722890649650),(925,1148553160883159163),(926,7564070390512772808840),(943,132503769120913),(960,67),(980,33853833920188962826453008),(1008,1008892088639291413),(1019,16913186940),(1042,27985420365),(1046,9408956492908697215096),(1068,1612356293946564646),(1078,132503903371439),(1080,1333127614524760081),(1098,4686036006804564664340),(1100,3416421),(1101,69827377897575),(1104,3416445),(1110,14093884498193834369086),(1112,22817726484),(1113,3383679),(1123,136349710483552),(1138,3514721),(1152,170432825565231),(1161,6287861445940965769256792995545094),(1163,20670021685),(1165,10268639318),(1166,229256563925028),(1171,3383655),(1184,169328817643556),(1192,1950255475124396085),(1193,5756068777312087449624),(1202,186923621056532),(1203,186922480082973),(1204,1333127614658977809),(1209,38387305766268417840873500),(1210,9113547359708362563741),(1219,139104395952301),(1234,68727597793300),(1245,1720444883154198590),(1249,22817218565),(1261,123314603042287727034376258),(1263,34156213174254881468710950),(1268,1657386792662081613),(1270,69827377963068),(1272,572025880273731646),(1274,4612235519711582486576),(1275,207264854417446),(1279,196819964190758),(1280,1080947483116707864),(1283,208915598368797),(1284,66526963810336),(1295,1270064574955225115),(1302,24025874535),(1310,14093884491595489370191),(1321,186922479886361),(1322,66523675000840),(1324,1585336894333083680),(1342,7674750854955835465861),(1361,314468809833471633322033012780),(1362,1842008535035191302),(1363,981897982155882520),(1386,767606847874518218509843103762),(1396,1022421581635739802),(1418,8120606745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754799 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x21b203dc6b50d25 0x19e4c380670042 0x2061bb86831201 0x66c338891d0e2d) (w 0x4c03f873c8107 0x4e03282e9021e 0x197c44a81010db9 0x21cc41388870102)) (q (w 0xa74000884f10fe 0x1fe012802d0546 0xea411980830059 0x364006408390fe) (w 0x1cc1df8217013e 0x1dc40328013105a 0xa943d7807f0106 0x9414c8077005a))) (q (q (w 0x3fc427400d907e 0x3600687c90002 0x80c364860f033d 0x209c08086dd1162) (w 0x221c040865f048a 0x21cc1518001109e 0x4e012802d053a 0x21cc026813f10d1)) (q (w 0x1b4c2ea8001109e 0x20fc006802d0026 0x1dc4638001109e 0x4e00a8790801b) (w 0x3401880010391 0x960eb801c802b 0x1a016c03510a1 0x3bc0164035876a)))) (q (q (q (w 0x54016c00d0002 0xb4006802501ee 0x4c00080e7002b 0x34210800d002a) (w 0x142c22585da8003 0x460088000801b 0x21aa009c4770665 0x1544284015878a)) (q (w 0xb60048860804b 0xd2026cb150001 0x244294035877e 0x1ce077884880cb) (w 0x10202ac0551069 0x8c53e806100ba 0x10c3974023806a 0x17644f4833e806b))) (q (q (w 0x121438384888083 0x17fc33186490082 0x1063c082d305b2 0x1343c687810069) (w 0xfdc3c240438b22 0xc240268789009a 0x282202ec001009a 0x1de43ac844f02e6)) (q (w 0x250414c806b0ebe 0x183c0958777028a 0x16340cd85910e72 0x243cb879100ba) (w 0x1e5a035c001009a 0x1ac02680090086 0x6ac19b40438002 0xea4166807794aa))))) (q (q (q (q (w 0xb4c17c807b0452 0x1cd438d81f3059e 0x24042c681450086 0x245c14c819b0d0e) (w 0xe3c060805d0256 0x1cbc197860f0426 0x1e5c2c887390f1a 0x134000806b0012)) (q (w 0x10c16d80268087 0x226402e87810336 0x164439688b30e5e 0x403580090f2e) (w 0x9e000802f009a 0x244c2d4829b0231 0xb6c07e804901f2 0x1a1c3978781048a))) (q (q (w 0x10e00085910e72 0x44024c3ff004d 0x4402488348023 0x52008c02707f6) (w 0x226439c801112a2 0x5639689270e5e 0x244c35681db014d 0x14442ef80f90a9a)) (q (w 0xb6c0d0844f0206 0x1ce4343878101fa 0x1cb4459872f1132 0x1cc013808b0b22) (w 0x2400887f70482 0x2ba432540498002 0x48c4ba88330736 0x61c03780690036)))) (q (q (q (w 0xa640f983ed059e 0x5448b838f0256 0x1ce43078687109a 0x1fdc04b80010b22) (w 0x4024802f0022 0x24c12c8234802b 0x24044f68139006e 0x1a1c42488530206)) (q (w 0x24397832f0cb2 0x5439c860f0072 0xbc00080110b22 0x4400080290002) (w 0x29a00ac001005e 0x244c35689db0d6a 0x26ec00780a9154a 0xb6c02181a10a22))) (q (q (w 0x1cb4459878101fa 0x22c00a87350e36 0x24040818849004e 0x1ce4343800910a6) (w 0x3e00080110b22 0x78c1d480770379 0x4140f3869300f6 0x1c6c39c8659004e)) (q (w 0x5400085910e6a 0xd842ec85368037 0xf9c00f815f035e 0x34c4b3844b0542) (w 0x4143c08329079e 0x1ce430786870e6e 0x1cd438d872f065e 0x9c04580150b22)))))) (q (q (q (q (q (w 0x400488531092 0xb4c00d401f8022 0x245c1c780c103e6 0x22c307800f003e) (w 0x24040818849004e 0x1ce4343800910a6 0xd400080110b22 0x16443c0884910a6)) (q (w 0x400880150012 0x440148001005e 0x6000802f0002 0x154442c85d704f1) (w 0x40018786801f 0x56000803e8023 0x4262842b0046 0x7e000827c8037))) (q (q (w 0xaa2013c00104d9 0x415640358002 0xe600083c2806f 0xafa01fc0010499) (w 0x426240438002 0x11e00080468093 0x15a019c0010065 0x42ba404d8002)) (q (w 0x176000856280af 0x25ca035c0010dc9 0x403c406f8002 0x1de00085c080e7) (w 0x12038c00100e1 0x400140058002 0x11600080448007 0x2da03cc00101c9)))) (q (q (q (w 0x7c00240018002 0x153c03583e0800b 0x6c3b4406b825a 0x14b407889690f7e) (w 0x1fe02a884080f7 0x206118822d0cc5 0x217202fc05f109d 0x194427402d805a)) (q (w 0x1e4c004879680cb 0x2160c982068107 0x1ea411780510bf5 0x1ab416681bf0e16) (w 0x127c24d800b0bca 0x18c03683df0636 0x168441282f70c1a 0xc3c6878106b6))) (q (q (w 0xcbc39c86590d0e 0x1cb4459872f1142 0xcc2ca873711ca 0x1534252806a8017) (w 0x113c16d85df01fa 0x22cc3978899065e 0x6e2028c5950e5a 0xb3c2cf85c50766)) (q (w 0x1a401d8047154e 0xc0c3802b009e 0xae00a80430072 0x1a5c01b8a1f0b8d) (w 0x26ec256834d0c7e 0x142c27584e90082 0x1d640b283110a1a 0x1e0401587910046))))) (q (q (q (q (w 0x1cb4459872f0f1a 0x1cd438d873711ca 0x5409685b70b2a 0x1e1400180510ef2) (w 0x1443bc80490856 0x8e00580330006 0xd7c18c80530681 0xa1c287402b8072)) (q (w 0x28b44fb84970266 0x1ce43438781035a 0x11201bc72d124e 0x2a9c01080170846) (w 0x147c27b84f90b8a 0x12341ce85490a96 0xfcc03a803d12a6 0xc2c584c9065a))) (q (q (w 0x1aaa00bc0430072 0xdc52c8441025e 0x3c0d784a507c2 0x6b408489f7092e) (w 0x1ce434380330f02 0x249c3978899065e 0x1cdc47281cf0e5a 0x13dc21d400f8b2a)) (q (w 0x16c414b80790846 0x1cc02782f5007e 0x13241968075002e 0x1e142c580430072) (w 0x1e44015800f0f16 0x2c021872f0f1a 0x8c3bb81cf0ef2 0xcc2ca873711ca)))) (q (q (q (w 0x13a4302400f8006 0x340d740178632 0xf7c302854f09d6 0x212006c017065e) (w 0x155412480270e26 0x2fc56a82430aa2 0x2b52013c7810172 0x9c1f080af0aae)) (q (w 0x70c0d58058804f 0x2a8c0408197059a 0x185c316802705a6 0xcbc32c834d0d12) (w 0xc6c00b81751132 0x1cdc47281cf001a 0x1ce4343872d1166 0xcc3c085950e5e))) (q (q (w 0x1aac09783e0801b 0x169c52c83d50882 0x3c1f8800d11ca 0xe402180230eee) (w 0xcbc001878d0016 0x165439b88e50e5e 0x179401a400b8066 0xee420a849b0d22)) (q (w 0x1bc4f8804b082e 0x27b44e185bb00c6 0x1cb445988a1065e 0x1cbc41280f10b42) (w 0x217c096800d8b2a 0x205c42b80030f12 0xabc331400f8016 0x8e2ab8601093e))))))) (q (q (q (q (q (w 0xf9c15389c30b76 0x294c50380f5015e 0x3c3d287e113da 0x215c40b885f0b42) (w 0xcbc39c80030f12 0x2c2ca872f1142 0x40098060801f 0x8402385650ade)) (q (w 0x12400a806905ca 0x15c00380f10f7e 0xc3c4885b030e 0xe8c29d40018086) (w 0x25a40768508800f 0x1abc327857d0302 0x8cc0034013869a 0x1da400d8834800f))) (q (q (w 0x1cd438d850b000e 0x1c82003c52d0b2a 0x21c40cb849d0de6 0x15400d807b0ed2) (w 0x4c2d383d50772 0x1efc4e18017000e 0x4b4000852d01e2 0xc3c48857102e)) (q (w 0x1ce432c86390e5a 0x62ca872f065e 0x167c1a0836d0371 0xb84033804709f2) (w 0x128416782e50042 0x216c078823f0f7e 0x30c3b480430072 0x1e00187890f4a)))) (q (q (q (w 0x4e18d89650949 0x16c1ee81f90c65 0x1acc2a78a3d0a16 0x3d4003801307c2) (w 0x205c00780010fc2 0xcbc001878910ae 0x1cb4459872f1132 0x2c2ca87350e36)) (q (w 0x4401988448003 0x2172000c001000f 0xc00087930066 0x133a005c0890003) (w 0x1614018807707fa 0x4005852d001f 0x211401987868017 0x42c6800b1236))) (q (q (w 0xc01787928003 0x2e044800101ee 0x22b200ac00100fa 0x22cc39089ff04e2) (w 0x3bc2d083d3124e 0xc442a8505092e 0x54000802f10ba 0x1cfc0c240158016)) (q (w 0x2c00080ef002a 0x1e14005c3f70003 0x8a008c0110006 0x269405783e700c6) (w 0x294c50380f50026 0x120403f4013818e 0x3200ac00b0002 0x20e43c080010902))))) (q (q (q (q (w 0x4c00580150022 0x2c00a85a11072 0x1cbc19788991142 0x1e0400885910e72) (w 0x340148000801b 0x34005883e801b 0x42005c00107f2 0x213c002800b0b6a)) (q (w 0x21fa002c00b001a 0x2134000800d07f2 0xc3bc4005800a 0x4e01780048023) (w 0x4c00ac0030f25 0x4c07b80048027 0xfdc03f40058112 0x4e0008481004a))) (q (q (w 0x3402f889b0009 0xbc005c0130016 0x4e077800a801b 0x3400580f70029) (w 0x600084030017 0x7c0008141106d 0x14009800b0062 0x400187968003)) (q (w 0x4019802c800b 0x194006c3f70017 0x14b40448083005e 0x213a009c0030002) (w 0x2240098083001a 0x3dc00080030a5a 0x429680890106 0x3dc005400d8006)))) (q (q (q (w 0xfdc00180010106 0x2c07b80648017 0x2e00180010106 0x34201800f000d) (w 0x3dc00240078016 0x1cec4fa4005800e 0x1d644ef83a90a06 0x4417480711402)) (q (w 0x139c0d6849701fe 0x3400c801d024a 0x160400380ef07d2 0x2c00f80050806) (w 0xe00380f70006 0xc400f804d099d 0xc421400580ba 0xc41f40018002))) (w 0x400280010012 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h11 h20 h27 h28 h32 h36 h42 h44 h46 h50 h52 h58 h59 h64 h80 h96 h106 h108 h114 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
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
  have good : Claims4 f s2754799 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,(R u108 Z2259 108),Z3325⟩,⟨⟨Z333,Z4163,Z333,Z333⟩,(R (R Z1444 u84 84) u91 91),Z2435,Z3574⟩,⟨(R u27 (R u11 Z532 11) 27),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z2804 u114 114),Z3786⟩,⟨(R Z801 u32 32),(R u37 Z1969 37),(R u121 Z3026 121),Z3926⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4093,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1169 85),(R u101 Z2304 101),Z3385⟩,⟨(R Z403 u80 80),Z1517,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3620⟩,⟨Z645,Z1782,Z2840,Z3833⟩,⟨Z926,Z2020,(R u57 Z3106 57),(R Z3949 u36 36)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4112 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1231 u84 84),Z2385,Z3451⟩,⟨(R u42 Z469 42),(R u96 Z1540 96),Z2644,Z3708⟩,⟨Z715,(R u108 Z1861 108),Z2889,Z3874⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2051,(R (R Z3183 u46 46) u58 58),Z3974⟩⟩,⟨⟨⟨Z178,Z4140,Z178,Z178⟩,(R Z1313 u58 58),Z2409,Z3522⟩,⟨Z497,(R u96 Z1582 96),(R u101 (R u85 Z2745 85) 101),Z3756⟩,⟨(R (R Z772 u75 75) u80 80),(R u37 Z1906 37),(R u121 Z2933 121),Z3901⟩,⟨(R u21 Z1077 21),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),(R (R Z3236 u59 59) u64 64),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4047,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1140 21),(R u108 Z2269 108),Z3333⟩,⟨⟨Z344,Z4167,Z344,Z344⟩,(R u21 Z1462 21),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3591⟩,⟨(R u11 Z567 11),(R u37 (R u1 Z1672 1) 37),Z2813,Z3810⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1973 37),(R u121 Z3037 121),Z3931⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4098,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,(R u101 Z2322 101),Z3424⟩,⟨(R u11 (R u1 Z408 1) 11),(R Z1521 u32 32),Z2594,Z3651⟩,⟨(R Z669 u69 69),Z1796,Z2855,Z3841⟩,⟨(R u20 Z943 20),Z2031,(R u57 Z3118 57),Z3955⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4127,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2389,Z3469⟩,⟨Z473,Z1544,Z2679,Z3715⟩,⟨(R Z723 u80 80),(R u37 Z1879 37),(R Z2910 u128 128),Z3878⟩,⟨(R u21 Z1049 21),Z2055,(R Z3205 u128 128),Z3978⟩⟩,⟨⟨⟨Z247,Z4151,Z247,Z247⟩,Z1337,Z2416,Z3545⟩,⟨(R Z509 u106 106),(R u96 Z1589 96),(R u50 Z2765 50),Z3760⟩,⟨Z778,(R u37 Z1912 37),(R u121 Z2937 121),Z3909⟩,⟨(R u21 Z1083 21),Z2170,(R Z3258 u128 128),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4080 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1144 21),(R u108 (R Z2273 u106 106) 108),Z3341⟩,⟨Z366,(R u85 Z1487 85),(R u108 Z2472 108),Z3601⟩,⟨(R u108 Z606 108),(R u101 (R u65 Z1698 65) 101),Z2824,Z3824⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1995 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3936⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4102,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u20 Z1195 20),Z2365,Z3433⟩,⟨(R u65 Z437 65),(R u96 Z1529 96),(R (R Z2616 u52 52) u59 59),Z3668⟩,⟨Z674,Z1808,Z2863,Z3860⟩,⟨(R u27 Z954 27),Z2042,(R u121 Z3138 121),Z3959⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4131,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u121 Z1280 121),Z2394,Z3508⟩,⟨(R u42 Z477 42),(R u27 Z1565 27),(R (R Z2699 u84 84) u114 114),Z3722⟩,⟨(R u11 Z731 11),(R u101 Z1892 101),(R u57 Z2925 57),Z3882⟩,⟨(R u85 Z1062 85),Z2064,Z3209,Z3984⟩⟩,⟨⟨⟨Z287,Z4155,Z287,Z287⟩,(R u27 Z1352 27),Z2421,Z3551⟩,⟨(R u27 (R u11 Z518 11) 27),(R u96 Z1633 96),(R u50 Z2770 50),Z3764⟩,⟨Z784,(R u101 Z1935 101),(R u121 Z2941 121),Z3915⟩,⟨(R u85 Z1104 85),(R u108 Z2197 108),(R Z3262 u128 128),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4086,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1159 85),(R u37 Z2290 37),Z3372⟩,⟨Z377,Z1500,(R Z2537 u114 114),Z3608⟩,⟨Z621,(R u50 (R u42 Z1729 42) 50),Z2832,Z3828⟩,⟨(R u20 Z897 20),(R u101 Z2000 101),(R u108 Z3086 108),Z3940⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4108 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1217 96),Z2375,Z3439⟩,⟨Z459,Z1536,Z2640,Z3692⟩,⟨(R Z693 u46 46),Z1814,(R (R Z2881 u52 52) u64 64),Z3864⟩,⟨(R u20 Z995 20),Z2047,Z3167,Z3968⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4136,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1305,Z2400,Z3515⟩,⟨Z486,(R u27 Z1571 27),(R u37 (R u21 Z2719 21) 37),Z3737⟩,⟨(R u11 Z743 11),(R u101 Z1898 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3895⟩,⟨(R u85 Z1069 85),(R u121 Z2102 121),Z3231,(R Z3993 u36 36)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4159,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2427,Z3568⟩,⟨(R u27 (R u11 Z524 11) 27),(R u96 (R Z1653 u80 80) 96),Z2794,Z3780⟩,⟨Z792,Z1958,(R u121 Z2945 121),Z3919⟩,⟨(R u85 Z1108 85),(R u108 Z2255 108),Z3319,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),(R u108 Z2266 108),Z3327⟩,⟨⟨Z334,Z4164,Z334,Z334⟩,(R u21 Z1449 21),Z2444,Z3575⟩,⟨(R u11 Z534 11),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2806,Z3787⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1970 37),(R u121 Z3027 121),Z3927⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4095,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1170 85),(R u101 Z2311 101),Z3399⟩,⟨(R Z404 u80 80),Z1518,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3644⟩,⟨Z647,Z1785,Z2841,Z3835⟩,⟨(R (R Z932 u84 84) u114 114),Z2021,(R u57 Z3111 57),Z3951⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4113 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1235,Z2386,Z3454⟩,⟨Z470,(R u96 Z1541 96),Z2645,Z3710⟩,⟨(R Z718 u80 80),(R u108 Z1864 108),(R Z2906 u128 128),Z3875⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2052,(R (R (R Z3184 u46 46) u58 58) u64 64),Z3975⟩⟩,⟨⟨⟨Z180,Z4148,Z180,Z180⟩,(R (R Z1314 u28 28) u58 58),Z2411,Z3524⟩,⟨Z499,(R u96 Z1583 96),(R u101 (R u85 Z2746 85) 101),Z3757⟩,⟨(R (R Z773 u75 75) u80 80),(R u37 Z1908 37),(R u121 Z2934 121),Z3905⟩,⟨(R u21 Z1078 21),(R (R (R u42 Z2141 42) u44 44) u58 58),(R Z3237 u59 59),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1141 21),(R u108 (R Z2270 u106 106) 108),Z3334⟩,⟨(R Z349 u69 69),(R u21 Z1467 21),(R (R Z2460 u44 44) u64 64),Z3593⟩,⟨(R u11 Z570 11),(R u37 (R u1 Z1677 1) 37),Z2814,Z3816⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1985 101),(R u121 Z3039 121),Z3933⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4099,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u20 Z1188 20),Z2325,Z3427⟩,⟨(R u11 (R u1 Z417 1) 11),(R Z1524 u32 32),Z2606,Z3661⟩,⟨(R Z670 u69 69),Z1797,Z2856,Z3854⟩,⟨(R u27 (R u20 Z944 20) 27),(R Z2032 u36 36),(R u57 Z3124 57),Z3956⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2390,Z3470⟩,⟨(R u42 Z474 42),Z1545,Z2681,Z3716⟩,⟨Z724,(R u37 Z1880 37),(R Z2911 u128 128),Z3879⟩,⟨(R u21 Z1050 21),Z2056,(R Z3206 u128 128),Z3979⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4152,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1338,Z2417,Z3546⟩,⟨(R u11 Z513 11),Z1595,(R u50 Z2766 50),Z3761⟩,⟨Z779,(R u37 Z1915 37),(R u121 Z2938 121),Z3912⟩,⟨(R u21 Z1084 21),(R u11 Z2185 11),(R Z3259 u128 128),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4083,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1154,(R u108 (R Z2275 u106 106) 108),Z3351⟩,⟨Z369,(R u85 Z1490 85),(R (R Z2485 u80 80) u128 128),Z3602⟩,⟨(R u108 Z607 108),(R u101 (R u65 Z1703 65) 101),Z2826,Z3825⟩,⟨Z883,(R u101 Z1997 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3937⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4104 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u20 Z1201 20),Z2369,Z3434⟩,⟨(R u65 Z449 65),(R u96 Z1530 96),(R (R Z2618 u52 52) u59 59),Z3670⟩,⟨Z677,Z1809,Z2869,Z3861⟩,⟨(R (R Z983 u84 84) u91 91),Z2043,(R u121 Z3143 121),Z3960⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4132,(R u20 Z149 20),(R u20 Z149 20)⟩,(R Z1282 u91 91),Z2395,Z3509⟩,⟨(R u42 Z478 42),(R u27 Z1566 27),Z2700,Z3724⟩,⟨Z734,(R u101 Z1894 101),(R u57 Z2926 57),Z3883⟩,⟨(R u85 Z1064 85),(R u57 (R u42 Z2067 42) 57),(R Z3210 u128 128),Z3989⟩⟩,⟨⟨⟨Z288,Z4156,Z288,Z288⟩,(R u27 (R u11 Z1353 11) 27),Z2424,Z3563⟩,⟨(R u11 Z519 11),(R u96 Z1634 96),(R u50 Z2771 50),Z3775⟩,⟨Z786,(R u101 Z1939 101),(R u121 Z2942 121),Z3916⟩,⟨(R u85 Z1105 85),(R u108 Z2201 108),Z3263,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4090,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1166 85),(R u37 Z2291 37),Z3375⟩,⟨Z385,Z1506,(R u50 Z2547 50),Z3610⟩,⟨(R Z639 u5 5),(R u50 (R u42 Z1732 42) 50),Z2837,Z3829⟩,⟨(R u50 (R u20 Z898 20) 50),Z2009,Z3087,Z3942⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),(R Z4109 u36 36),(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u96 Z1222 96),(R Z2377 u106 106),Z3445⟩,⟨(R u42 Z463 42),(R u96 Z1537 96),Z2641,Z3694⟩,⟨(R Z694 u46 46),(R u108 Z1849 108),(R (R Z2884 u52 52) u64 64),Z3866⟩,⟨(R u20 Z1001 20),Z2048,(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z3969 u36 36)⟩⟩,⟨⟨⟨Z172,Z4137,Z172,Z172⟩,(R (R Z1310 u28 28) u58 58),Z2401,Z3517⟩,⟨Z488,(R u27 Z1572 27),(R u37 (R u21 Z2720 21) 37),Z3739⟩,⟨Z764,(R u101 Z1901 101),(R u121 Z2930 121),Z3896⟩,⟨(R u85 Z1073 85),(R u121 Z2106 121),(R (R Z3232 u59 59) u64 64),(R Z3994 u36 36)⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4160,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u96 Z1432 96),Z2428,Z3569⟩,⟨(R u27 (R u11 Z528 11) 27),(R (R u96 Z1654 96) u128 128),Z2795,Z3782⟩,⟨Z795,(R u37 Z1959 37),(R u121 Z2973 121),Z3920⟩,⟨(R u85 Z1109 85),(R u108 Z2256 108),Z3321,(R Z4038 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4045,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1131 21),(R u108 Z2267 108),Z3328⟩,⟨⟨Z335,Z4165,Z335,Z335⟩,(R u21 Z1452 21),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3577⟩,⟨Z565,Z1659,Z2811,Z3789⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1971 37),(R u121 Z3028 121),(R Z3928 u36 36)⟩⟩,⟨⟨⟨Z61,Z4096,Z61,Z61⟩,(R u85 Z1171 85),(R u101 Z2317 101),Z3412⟩,⟨(R Z405 u80 80),Z1519,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3645⟩,⟨Z648,(R Z1787 u36 36),Z2849,Z3837⟩,⟨Z936,Z2025,(R u57 Z3112 57),Z3952⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4124,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2387,Z3456⟩,⟨Z471,(R u96 Z1542 96),Z2646,Z3712⟩,⟨(R Z720 u80 80),Z1867,(R Z2907 u128 128),Z3876⟩,⟨(R u21 Z1044 21),Z2053,Z3192,Z3976⟩⟩,⟨⟨⟨Z185,Z4149,Z185,Z185⟩,Z1335,Z2414,Z3525⟩,⟨Z502,(R u96 Z1587 96),Z2753,Z3758⟩,⟨(R Z774 u80 80),(R u37 Z1909 37),(R u121 Z2935 121),(R Z3906 u36 36)⟩,⟨(R u21 Z1080 21),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3255,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4049,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1142 21),(R u108 (R Z2271 u106 106) 108),Z3337⟩,⟨(R Z352 u69 69),Z1470,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3596⟩,⟨Z576,(R u37 (R u1 Z1678 1) 37),Z2815,Z3817⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1986 101),Z3052,Z3934⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z1189 20),Z2358,Z3430⟩,⟨(R u11 (R u1 Z420 1) 11),(R Z1526 u32 32),Z2607,Z3663⟩,⟨Z671,Z1799,Z2859,Z3858⟩,⟨(R u27 (R u20 Z945 20) 27),(R Z2033 u36 36),(R u121 Z3132 121),Z3957⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4129,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u121 Z1268 121),Z2391,Z3471⟩,⟨(R u42 Z475 42),Z1546,Z2690,Z3718⟩,⟨Z727,(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z3880⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2057,(R Z3207 u128 128),Z3980⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4153,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1339,Z2418,Z3547⟩,⟨(R u27 (R u11 Z515 11) 27),Z1599,Z2767,Z3762⟩,⟨Z781,(R u101 Z1933 101),(R u121 Z2939 121),Z3913⟩,⟨(R u21 Z1085 21),(R u11 Z2188 11),(R Z3260 u128 128),Z4011⟩⟩⟩,⟨⟨⟨⟨Z35,Z4084,Z35,Z35⟩,(R u85 Z1156 85),Z2276,Z3352⟩,⟨Z374,(R u85 Z1493 85),Z2488,Z3603⟩,⟨(R (R Z612 u75 75) u80 80),(R u101 (R u65 Z1704 65) 101),Z2829,Z3826⟩,⟨(R u20 Z894 20),(R u101 Z1998 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3938⟩⟩,⟨⟨⟨Z88,(R Z4105 u36 36),Z88,Z88⟩,(R Z1206 u32 32),Z2370,Z3436⟩,⟨(R u65 Z450 65),Z1532,Z2630,Z3689⟩,⟨Z683,Z1811,Z2875,Z3862⟩,⟨(R u20 Z990 20),Z2044,(R u121 Z3144 121),Z3962⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4134,(R u20 Z155 20),(R u20 Z155 20)⟩,Z1288,Z2398,Z3510⟩,⟨(R u42 Z479 42),Z1569,(R u37 (R u21 Z2710 21) 37),Z3733⟩,⟨(R u11 Z737 11),(R u101 Z1895 101),(R u57 Z2927 57),Z3885⟩,⟨(R u85 Z1066 85),(R u57 (R u42 Z2070 42) 57),Z3211,Z3991⟩⟩,⟨⟨⟨Z289,Z4157,Z289,Z289⟩,(R u27 (R u11 Z1355 11) 27),Z2425,Z3564⟩,⟨(R u27 (R u11 Z520 11) 27),(R u96 Z1637 96),Z2777,Z3776⟩,⟨Z788,(R u101 Z1940 101),(R u121 Z2943 121),Z3917⟩,⟨(R u85 Z1106 85),(R Z2222 u75 75),Z3317,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4091,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1167 85),(R u37 Z2296 37),Z3380⟩,⟨(R Z400 u80 80),Z1507,(R u50 Z2551 50),Z3611⟩,⟨(R Z640 u5 5),(R (R Z1763 u106 106) u114 114),Z2838,Z3830⟩,⟨(R u50 (R u20 Z899 20) 50),Z2011,(R Z3100 u128 128),Z3944⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),(R Z4110 u36 36),(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u96 Z1223 96),Z2382,Z3446⟩,⟨Z465,(R u96 Z1538 96),Z2642,Z3696⟩,⟨(R Z697 u46 46),(R u108 Z1852 108),(R (R Z2885 u52 52) u64 64),Z3868⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),Z2049,(R (R Z3180 u58 58) u64 64),Z3971⟩⟩,⟨⟨⟨Z174,Z4138,Z174,Z174⟩,(R (R Z1311 u28 28) u58 58),Z2404,Z3519⟩,⟨Z491,Z1573,(R u101 (R u85 Z2736 85) 101),Z3752⟩,⟨Z765,(R u101 (R Z1904 u69 69) 101),(R u121 Z2931 121),Z3897⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u42 Z2126 42),(R (R Z3233 u59 59) u64 64),Z3997⟩⟩,⟨⟨⟨Z331,Z4161,Z331,Z331⟩,(R u96 Z1433 96),Z2429,Z3570⟩,⟨(R u27 (R u11 Z529 11) 27),(R (R u96 (R Z1655 u80 80) 96) u128 128),Z2799,Z3783⟩,⟨(R Z798 u32 32),(R u37 Z1960 37),(R u121 Z2976 121),Z3921⟩,⟨(R u85 Z1111 85),(R u108 Z2257 108),Z3322,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4046,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1133 21),(R u108 Z2268 108),Z3331⟩,⟨⟨Z343,Z4166,Z343,Z343⟩,(R u21 Z1456 21),(R (R Z2457 u44 44) u46 46),Z3579⟩,⟨(R u11 Z566 11),(R u37 (R u1 Z1666 1) 37),Z2812,Z3792⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1972 37),(R u121 Z3036 121),Z3930⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4097,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1180,(R u101 Z2320 101),Z3415⟩,⟨Z406,Z1520,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3649⟩,⟨Z656,(R Z1788 u36 36),Z2850,Z3840⟩,⟨(R u27 (R u20 Z941 20) 27),Z2026,(R u57 Z3117 57),Z3954⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1242 57),Z2388,Z3458⟩,⟨(R u42 Z472 42),Z1543,Z2678,Z3713⟩,⟨(R Z721 u80 80),(R u37 Z1875 37),(R Z2909 u128 128),Z3877⟩,⟨(R u21 Z1046 21),Z2054,Z3201,Z3977⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4150,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1336,Z2415,Z3540⟩,⟨(R Z507 u106 106),(R u96 Z1588 96),(R u50 Z2764 50),Z3759⟩,⟨(R (R Z775 u75 75) u80 80),(R u37 Z1911 37),(R u121 Z2936 121),Z3908⟩,⟨(R u21 Z1081 21),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3257,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4079 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1143 21),(R u108 (R Z2272 u106 106) 108),Z3339⟩,⟨Z353,(R u85 Z1475 85),(R u108 Z2462 108),Z3598⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),Z2823,Z3823⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1987 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3935⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4101,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z1194 20),Z2359,Z3432⟩,⟨(R u11 (R u1 Z421 1) 11),(R u96 Z1527 96),(R (R Z2615 u52 52) u59 59),Z3665⟩,⟨Z672,Z1800,Z2862,Z3859⟩,⟨(R u20 Z946 20),(R Z2034 u36 36),(R u121 Z3137 121),Z3958⟩⟩,⟨⟨⟨Z141,Z4130,Z141,Z141⟩,(R u121 Z1271 121),Z2392,Z3475⟩,⟨Z476,Z1553,(R (R Z2696 u84 84) u114 114),Z3719⟩,⟨(R u11 Z730 11),(R u101 Z1890 101),(R u57 Z2924 57),Z3881⟩,⟨(R u85 Z1060 85),Z2058,(R Z3208 u128 128),Z3983⟩⟩,⟨⟨⟨Z284,Z4154,Z284,Z284⟩,Z1340,Z2420,Z3550⟩,⟨(R u11 Z517 11),(R Z1605 u91 91),Z2768,Z3763⟩,⟨Z782,(R u101 Z1934 101),(R u121 Z2940 121),Z3914⟩,⟨(R u85 Z1103 85),(R (R Z2191 u44 44) u59 59),(R Z3261 u128 128),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4085,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1157 85),(R u37 Z2287 37),Z3359⟩,⟨Z375,Z1496,(R u57 (R u50 Z2490 50) 57),Z3604⟩,⟨Z618,Z1712,Z2830,Z3827⟩,⟨(R u50 (R u20 Z896 20) 50),(R u101 Z1999 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3939⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),(R Z4107 u36 36),(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u96 Z1216 96),Z2371,Z3437⟩,⟨(R Z455 u75 75),Z1533,Z2639,Z3691⟩,⟨Z688,Z1813,(R (R Z2880 u52 52) u64 64),Z3863⟩,⟨(R u20 Z992 20),Z2046,Z3158,Z3964⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4135,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1294,Z2399,Z3512⟩,⟨Z480,(R u27 Z1570 27),(R u37 (R u21 Z2716 21) 37),Z3735⟩,⟨(R u11 Z742 11),(R u101 Z1896 101),(R u57 Z2928 57),Z3886⟩,⟨(R u85 Z1068 85),(R u57 (R u42 Z2074 42) 57),Z3226,Z3992⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4158,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u27 (R u11 Z1358 11) 27),Z2426,Z3566⟩,⟨(R u27 (R u11 Z522 11) 27),(R u96 Z1643 96),Z2793,Z3778⟩,⟨Z790,(R u101 Z1941 101),(R u121 Z2944 121),Z3918⟩,⟨(R u85 Z1107 85),(R u108 Z2254 108),Z3318,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4092,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1168 85),(R Z2299 u46 46),Z3384⟩,⟨(R Z401 u80 80),Z1510,(R u50 Z2560 50),Z3613⟩,⟨(R Z644 u5 5),Z1765,Z2839,Z3832⟩,⟨(R u50 Z903 50),Z2019,Z3105,Z3948⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4111 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1228 96),Z2383,Z3449⟩,⟨(R u42 Z466 42),(R u96 Z1539 96),Z2643,Z3707⟩,⟨Z706,(R u108 Z1853 108),Z2886,Z3873⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),Z2050,(R (R (R Z3181 u46 46) u58 58) u64 64),Z3972⟩⟩,⟨⟨⟨Z176,Z4139,Z176,Z176⟩,(R (R Z1312 u28 28) u58 58),Z2408,Z3521⟩,⟨Z496,(R Z1577 u32 32),(R u101 (R u85 Z2742 85) 101),Z3753⟩,⟨(R (R Z771 u75 75) u80 80),Z1905,(R u121 Z2932 121),Z3899⟩,⟨Z1076,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),(R (R Z3234 u59 59) u64 64),Z3998⟩⟩,⟨⟨⟨Z332,Z4162,Z332,Z332⟩,(R u96 Z1439 96),Z2430,Z3572⟩,⟨(R u27 (R u11 Z531 11) 27),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z2802 u114 114),Z3784⟩,⟨(R Z800 u32 32),(R u37 Z1961 37),(R u121 Z2979 121),Z3923⟩,⟨(R u85 Z1112 85),(R u108 Z2258 108),Z3323,Z4041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
