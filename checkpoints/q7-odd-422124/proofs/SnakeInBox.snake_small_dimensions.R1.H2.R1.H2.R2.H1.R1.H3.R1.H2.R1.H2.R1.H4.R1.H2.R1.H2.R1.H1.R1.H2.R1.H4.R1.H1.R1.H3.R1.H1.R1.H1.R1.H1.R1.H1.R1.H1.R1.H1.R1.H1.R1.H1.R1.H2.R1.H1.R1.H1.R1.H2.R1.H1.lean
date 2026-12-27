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
private def s2754799 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 98966515908636) (lf 286727) (lf 286727)) (lf 3288703013) (lf 132505178579145) (lf 2056315)) (node (node (lf 112710479093893) (lf 138550545711156) (lf 112710479093893) (lf 112710479093893)) (lf 1387141674136125460) (lf 53332690034719) (lf 3244303)) (node (node (lf 5838725145) (lf 139654620758136) (lf 5838725145) (lf 5838725145)) (lf 69823216705567) (lf 131407143297191) (lf 3350935)) (node (lf 122058542669966) (lf 876623) (lf 62129722499121) (lf 3539313))) (node (node (node (lf 4630585349) (lf 10603749406) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 14430134419) (lf 208915598884924)) (node (node (lf 82208726765350394861289480) (lf 16643981379) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 170428463464486) (lf 123710025162959) (lf 3375389)) (node (lf 101165338624136) (lf 12819308721) (lf 909419) (lf 3375445)) (node (lf 417827) (lf 7315497029) (lf 1085498367650955440) (lf 3375485))) (node (node (node (lf 319495) (lf 1335363) (lf 319495) (lf 319495)) (lf 16040452263) (lf 135254830145734) (lf 1720444884831944766)) (node (node (lf 14161240211) (lf 126458199326806) (lf 14161240211) (lf 14161240211)) (lf 16845856923) (lf 1843297) (lf 3244331)) (node (lf 120407060603027) (lf 1859779) (lf 139104396091597) (lf 3375457)) (node (lf 1368103) (lf 7449731143) (lf 2023635) (lf 10939924496))) (node (node (node (lf 84122371432583) (lf 16643981347) (lf 84122371432583) (lf 84122371432583)) (lf 16174686353) (lf 9224371956933029675162) (lf 3260675)) (node (node (lf 3556941829) (lf 131956831289446) (lf 3556941829) (lf 3556941829)) (lf 103916399665309) (lf 843875) (lf 3359031)) (node (lf 990895282651873420) (lf 127008023109831) (lf 110621361578709332567638062) (lf 3457383)) (node (lf 385069) (lf 62128917192783) (lf 17114783959) (lf 10939990040)))) (node (node (node (node (lf 1335429) (lf 117658213859356) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 132505178579089) (lf 8523833435)) (node (node (lf 87420906365063) (lf 14362001475) (lf 87420906365063) (lf 87420906365063)) (lf 134702859493557) (lf 69825498701903) (lf 3211543)) (node (lf 712723) (lf 69823216607263) (lf 9076843046387410583718) (lf 3342663)) (node (lf 53328528793625) (lf 1794253) (lf 1657386792661942320) (lf 3506547))) (node (node (node (lf 78582687194285503361908741) (lf 123155906297886) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4228243495) (lf 22817685524) (lf 139104664527069)) (node (node (lf 792713258540826760) (lf 17046683715) (lf 792713258540826760) (lf 792713258540826760)) (lf 16711622809) (lf 123710025097375) (lf 3522847)) (node (lf 12349284488) (lf 12752224440) (lf 1958123) (lf 3490133)) (node (lf 1466531) (lf 15906513101) (lf 1007667) (lf 3473789))) (node (node (node (lf 11208302727) (lf 14362001443) (lf 11208302727) (lf 11208302727)) (lf 8781505959783715618958) (lf 8255168603) (lf 140203773386943)) (node (node (lf 29139004465171) (lf 136353804124246) (lf 29139004465171) (lf 29139004465171)) (lf 68723570860085) (lf 193520556818464) (lf 3457327)) (node (lf 1286173) (lf 112713432342661) (lf 1080994218401956012) (lf 3490145)) (node (lf 843815) (lf 14027448519) (lf 2056371) (lf 117657408552976))) (node (node (node (lf 110510650499205) (lf 17046683683) (lf 110510650499205) (lf 110510650499205)) (lf 3959857203) (lf 139103322218701) (lf 3416479)) (node (node (lf 99516339626131) (lf 16107044971) (lf 99516339626131) (lf 99516339626131)) (lf 12685058205) (lf 7315431461) (lf 3522871)) (node (lf 4228128799) (lf 8486466157489704943750) (lf 132507192058031) (lf 3309933)) (node (lf 10994736881380318609442) (lf 53331750395921) (lf 3080313) (lf 13423018008)))) (node (node (node (node (lf 1597575) (lf 15771861020) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 132506252353681) (lf 16980599003)) (node (node (lf 113810124972175) (lf 15435874371) (lf 113810124972175) (lf 113810124972175)) (lf 9002857885867424759956) (lf 52232909938719) (lf 3408153)) (node (lf 10256777031044749737990) (lf 12819226783) (lf 132506789404873) (lf 3293515)) (node (lf 53328528777233) (lf 1925327) (lf 132507192074417) (lf 3408249))) (node (node (node (lf 11074117765) (lf 131951999451166) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 1761367) (lf 1139548160517701820)) (node (node (lf 936845489248239752) (lf 15436677222) (lf 936845489248239752) (lf 936845489248239752)) (lf 8254890043) (lf 140202699612319) (lf 3326241)) (node (lf 50029859676187) (lf 1597507) (lf 8389533805) (lf 3424599)) (node (lf 368677) (lf 13758931085) (lf 1666398938913718322) (lf 3383707))) (node (node (node (lf 13356032135) (lf 15435874339) (lf 13356032135) (lf 13356032135)) (lf 3288702993) (lf 14967087323) (lf 1148555359906676926)) (node (node (lf 29139004497941) (lf 15033262176) (lf 29139004497941) (lf 29139004497941)) (lf 68723570810909) (lf 123710025212113) (lf 3309873)) (node (lf 33537050976269) (lf 56630687883271) (lf 62129856897103) (lf 3391845)) (node (lf 3288653861) (lf 14966972615) (lf 9224480056518695862450) (lf 15771762704))) (node (node (node (lf 1155085) (lf 13423247412) (lf 1155085) (lf 1155085)) (lf 12550840499) (lf 1135030266232520908) (lf 3547567)) (node (node (lf 99516339626117) (lf 16912449643) (lf 99516339626117) (lf 99516339626117)) (lf 16980091037) (lf 195720318058532) (lf 3178813)) (node (lf 6375858207) (lf 1044949476249747652) (lf 140203773452463) (lf 3309935)) (node (lf 1925293) (lf 12396716465226540220432) (lf 136905775456441) (lf 10201423896)))) (node (node (node (node (lf 1089541) (lf 139648446742556) (lf 1089541) (lf 1089541)) (lf 11611185293) (lf 712787) (lf 2072701)) (node (node (lf 927837191354310790) (lf 1597547) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228276263) (lf 105785658223678075989245982) (lf 3522841)) (node (lf 2214797321) (lf 140200551768223) (lf 131957033582792) (lf 3244369)) (node (lf 10625756950164884652048) (lf 1679437) (lf 132506789224625) (lf 3506553))) (node (node (node (lf 1105927) (lf 12080021539) (lf 1105927) (lf 1105927)) (lf 11879702671) (lf 1108007568553951430) (lf 69827243663423)) (node (node (lf 417811) (lf 16644636792) (lf 417811) (lf 417811)) (lf 12819341499) (lf 140202699514015) (lf 3457321)) (node (lf 87421711769747) (lf 811075) (lf 68727060930605) (lf 3490139)) (node (lf 3557138469) (lf 5436465223) (lf 2007251) (lf 3539327))) (node (node (node (lf 1677795335) (lf 1335403) (lf 1677795335) (lf 1677795335)) (lf 11879702673) (lf 14967070931) (lf 3187075)) (node (node (lf 3556974613) (lf 138553498501216) (lf 3556974613) (lf 3556974613)) (lf 11658900734476825231388) (lf 123709958095056) (lf 3424565)) (node (lf 121506572230797) (lf 127007486189767) (lf 69826438291535) (lf 3539301)) (node (lf 162730942447652) (lf 14966972559) (lf 17114800375) (lf 139647641436176))) (node (node (node (lf 95117487743109) (lf 12080472116) (lf 95117487743109) (lf 95117487743109)) (lf 1482805) (lf 1135030266232406172) (lf 3326217)) (node (node (lf 2080579603) (lf 136355548954736) (lf 2080579603) (lf 2080579603)) (lf 139100905906333) (lf 1612349146651181094) (lf 3326269)) (node (lf 104464276209806) (lf 1044949476249747592) (lf 1974385) (lf 3441009)) (node (lf 1532067) (lf 132506252353743) (lf 136905708437688) (lf 138548666662936))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469531676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 114912724066449) (lf 8523849851)) (node (node (lf 918828891648401540) (lf 139650057355316) (lf 918828891648401540) (lf 918828891648401540)) (lf 1387137825643986964) (lf 53332690001999) (lf 3522833)) (node (node (lf 204807) (lf 139654889193596) (lf 204807) (lf 204807)) (lf 4228243487) (lf 9076870068535266394310) (lf 3547567)) (node (lf 18144022470681) (lf 12175328519692063703106) (lf 1657386792662171728) (lf 3359091))) (node (node (node (lf 2483200005) (lf 13087522846) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 14698569875) (lf 1711436586065690684)) (node (node (lf 82209907356971112272592904) (lf 16644595832) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12416622745) (lf 140202833862871) (lf 3440925)) (node (lf 10268868744) (lf 12685090993) (lf 876643) (lf 3391829)) (node (lf 811043) (lf 5167947789) (lf 1085497268139327664) (lf 3391869))) (node (node (node (lf 581639) (lf 1597603) (lf 581639) (lf 581639)) (lf 12819226767) (lf 1108007568553951430) (lf 1720444884026638398)) (node (node (lf 945853788618653843) (lf 14362173526) (lf 945853788618653843) (lf 945853788618653843)) (lf 9224227824150620029082) (lf 53332689952801) (lf 3260715)) (node (lf 102815008776339) (lf 1613893) (lf 139104396091565) (lf 3408225)) (node (lf 385063) (lf 5302181903) (lf 2023603) (lf 98965710602256))) (node (node (node (lf 110510650499207) (lf 16644333688) (lf 110510650499207) (lf 110510650499207)) (lf 1080961229026328720) (lf 139103322218715) (lf 3293443)) (node (node (lf 83417800140907063963435012) (lf 136354877866086) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 139100906021045) (lf 1053968771877191842) (lf 3408183)) (node (lf 990895282651824268) (lf 118211393151111) (lf 110621361574202983892762670) (lf 3506535)) (node (lf 483373) (lf 53331750412305) (lf 16577781975) (lf 98966247473176)))) (node (node (node (node (lf 1597573) (lf 123155772080156) (lf 1597573) (lf 1597573)) (lf 4094009357) (lf 132506252353737) (lf 8523833403)) (node (node (lf 96216999387271) (lf 14362894422) (lf 96216999387271) (lf 96216999387271)) (lf 134702859460757) (lf 53332689936415) (lf 3277079)) (node (lf 253959) (lf 11732696719070832476190) (lf 9076870068535266164902) (lf 3162443)) (node (lf 53328528793617) (lf 1925325) (lf 1657386792527724592) (lf 3539315))) (node (node (node (lf 10000343173) (lf 126454441230366) (lf 10000343173) (lf 10000343173)) (lf 3154436111) (lf 186922480205844) (lf 1139548161054703836)) (node (node (lf 936828446616682632) (lf 17047249022) (lf 936828446616682632) (lf 936828446616682632)) (lf 136351858458776) (lf 140202833862815) (lf 3178785)) (node (lf 101165338624136) (lf 12752224432) (lf 1925347) (lf 3539285)) (node (lf 1859747) (lf 14027432077) (lf 811091) (lf 3506557))) (node (node (node (lf 13355786375) (lf 14362632278) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 6376087579) (lf 1148555360443678942)) (node (node (lf 1946329107) (lf 138552827412566) (lf 1946329107) (lf 1946329107)) (lf 68723570860061) (lf 1585320401457250336) (lf 3178801)) (node (lf 18143888236565) (lf 112163408068740) (lf 1135037413930401964) (lf 3514795)) (node (lf 6912532487) (lf 14966989007) (lf 1859795) (lf 123154966773776))) (node (node (node (lf 110511187370117) (lf 17046986878) (lf 110511187370117) (lf 110511187370117)) (lf 3557187603) (lf 123709890863261) (lf 3449251)) (node (node (lf 86321931657349) (lf 16108052592) (lf 86321931657349) (lf 86321931657349)) (lf 16980091061) (lf 195720318304324) (lf 3391803)) (node (lf 6375612447) (lf 128107132035271) (lf 140203907735759) (lf 3342701)) (node (lf 1433773) (lf 62128917192721) (lf 3080313) (lf 117657945423896)))) (node (node (node (node (lf 1335443) (lf 131951865233436) (lf 1335443) (lf 1335443)) (lf 11879686285) (lf 8855446076609906966728) (lf 16980598971)) (node (node (lf 96217938911367) (lf 15436636262) (lf 96217938911367) (lf 96217938911367)) (lf 9002839869819446395028) (lf 69825364418639) (lf 3424537)) (node (lf 1253401) (lf 17114325167) (lf 136904835915977) (lf 3342667)) (node (lf 53328528744465) (lf 1794243) (lf 132507057856721) (lf 3424633))) (node (node (node (lf 11074183301) (lf 136350046027806) (lf 11074183301) (lf 11074183301)) (lf 91277957943850287122137102) (lf 5839151175) (lf 9335178535360133824700)) (node (node (lf 1204243) (lf 1638507) (lf 1204243) (lf 1204243)) (lf 8254906427) (lf 140202699579599) (lf 3375401)) (node (lf 10404224882845128286226) (lf 565315) (lf 7584194637) (lf 3490135)) (node (lf 3557072901) (lf 15906611405) (lf 2023669) (lf 3408255))) (node (node (node (lf 891803995215036551) (lf 15436374118) (lf 891803995215036551) (lf 891803995215036551)) (lf 7583703085) (lf 14832853203) (lf 1148553160883421374)) (node (node (lf 1946361877) (lf 15772418144) (lf 1946361877) (lf 1946361877)) (lf 68723570745373) (lf 123709958095056) (lf 3326257)) (node (lf 10477894764999764770828) (lf 12027664488512300269574) (lf 62129856897071) (lf 3424613)) (node (lf 2617548809) (lf 16040714439) (lf 16980582645) (lf 131951059927056))) (node (node (node (lf 9887797121270329483268) (lf 117659824472116) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12148170899) (lf 1008927827197264028) (lf 3383707)) (node (node (lf 702645114753925252) (lf 16913358972) (lf 702645114753925252) (lf 702645114753925252)) (lf 103915996946589) (lf 1892455) (lf 3244349)) (node (lf 86441664369572614550798350) (lf 936859236700815496) (lf 8855513644349823500462) (lf 3342703)) (node (lf 1433763) (lf 123709085573321) (lf 136905641238713) (lf 15771828248)))) (node (node (node (node (lf 872488965) (lf 10603487262) (lf 872488965) (lf 872488965)) (lf 15906218149) (lf 745555) (lf 68727732019261)) (node (node (lf 1187857) (lf 1925315) (lf 1187857) (lf 1187857)) (lf 516147) (lf 123710025195735) (lf 3244315)) (node (lf 18143619751945) (lf 1144019321196232862) (lf 136355549880520) (lf 3260753)) (node (lf 1335331) (lf 5436448837) (lf 1085498367919587536) (lf 3539321))) (node (node (node (lf 73735) (lf 12080930868) (lf 73735) (lf 73735)) (lf 16040468655) (lf 122060220809414) (lf 69826438225983)) (node (node (lf 679955) (lf 16913072252) (lf 679955) (lf 679955)) (lf 12685107355) (lf 9371954918371161194702) (lf 3522857)) (node (lf 102815008792731) (lf 1614019) (lf 8389501005) (lf 3211615)) (node (lf 3557072901) (lf 6376005711) (lf 2007219) (lf 83572547584016))) (node (node (node (lf 1677795333) (lf 1925283) (lf 1677795333) (lf 1677795333)) (lf 16174686383) (lf 14967070875) (lf 3195139)) (node (node (lf 29139004465157) (lf 139653010145376) (lf 29139004465157) (lf 29139004465157)) (lf 12685107381) (lf 15101313232) (lf 3473717)) (node (lf 846763051944411276) (lf 127008023060679) (lf 69826438291503) (lf 3359079)) (node (lf 162730271342600) (lf 16040714383) (lf 16712130791) (lf 85772107743256))) (node (node (node (lf 95118293082253) (lf 15772057652) (lf 95118293082253) (lf 95118293082253)) (lf 33538661834773) (lf 1826911) (lf 3178765)) (node (node (lf 204819) (lf 138554572243056) (lf 204819) (lf 204819)) (lf 1564735) (lf 1612345298024710182) (lf 3211583)) (node (lf 122056462254222) (lf 1044949476249731208) (lf 62129856946257) (lf 3457393)) (node (lf 1925307) (lf 123709085573265) (lf 1121531563521933496) (lf 139648178307096))))) (node (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 132506252353741) (lf 8389615707)) (node (node (lf 918828892453707908) (lf 1638467) (lf 918828892453707908) (lf 918828892453707908)) (lf 11363464594523139899412) (lf 69825498701911) (lf 3178773)) (node (lf 712729) (lf 8523341871) (lf 9076870068535266394278) (lf 3211591)) (node (lf 53328528793629) (lf 1695949) (lf 1657386792662171696) (lf 3391859))) (node (node (node (lf 4630683653) (lf 13423067166) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 5570600981) (lf 208915598770236)) (node (node (lf 82209907429036952849072140) (lf 16912449603) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16711622837) (lf 123710025162911) (lf 3490077)) (node (lf 12349284500) (lf 104466222612656) (lf 1007723) (lf 3424597)) (node (lf 1351843) (lf 14027432133) (lf 1007715) (lf 3416479))) (node (node (node (lf 4765048839) (lf 1638435) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 1794139) (lf 14093884496544365527102)) (node (node (lf 1220629) (lf 15772336214) (lf 1220629) (lf 1220629)) (lf 1548349) (lf 193520556818512) (lf 3309867)) (node (lf 981886983818403986) (lf 630853) (lf 132507057627309) (lf 3440993)) (node (lf 6912598055) (lf 7449862223) (lf 2056419) (lf 13087408144))) (node (node (node (lf 110511187370119) (lf 16912449571) (lf 110511187370119) (lf 110511187370119)) (lf 1466419) (lf 123709890977949) (lf 3326211)) (node (node (lf 86321931657363) (lf 138553901154406) (lf 86321931657363) (lf 86321931657363)) (lf 139100906021021) (lf 7315677253) (lf 3424567)) (node (lf 1302559) (lf 127008023044231) (lf 140203907735783) (lf 3539303)) (node (lf 385059) (lf 62127843434513) (lf 2039929) (lf 10201096216)))) (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 123709085524113) (lf 8255135803)) (node (node (lf 113809185431687) (lf 15033172035) (lf 113809185431687) (lf 113809185431687)) (lf 6936804533563976614036) (lf 69825498701855) (lf 3326231)) (node (lf 712735) (lf 12819325087) (lf 9076870067985174806694) (lf 3195211)) (node (lf 18143888220177) (lf 1695939) (lf 132507192107217) (lf 3252619))) (node (node (node (lf 11074084997) (lf 10604077086) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 186922480205844) (lf 1139548161054703804)) (node (node (lf 936845489248256140) (lf 14362935382) (lf 936845489248256140) (lf 936845489248256140)) (lf 4228358203) (lf 140202699612375) (lf 3211553)) (node (lf 1269787) (lf 12752191664) (lf 2056427) (lf 3359063)) (node (lf 1351717) (lf 14832738501) (lf 811059) (lf 3539325))) (node (node (node (lf 11208351879) (lf 15033172003) (lf 11208351879) (lf 11208351879)) (lf 3288719377) (lf 8255135771) (lf 1148555360443678910)) (node (node (lf 3556941843) (lf 139652339056726) (lf 3556941843) (lf 3556941843)) (lf 33538661785629) (lf 1585320401457250336) (lf 3211569)) (node (lf 33537051025429) (lf 1630279) (lf 1957999) (lf 3539297)) (node (lf 6912598055) (lf 16040730831) (lf 1859763) (lf 126453501706256))) (node (node (node (lf 110511187435657) (lf 12080144436) (lf 110511187435657) (lf 110511187435657)) (lf 483379) (lf 139103322218653) (lf 3457285)) (node (node (lf 99516339658901) (lf 16643981419) (lf 99516339658901) (lf 99516339658901)) (lf 12684992669) (lf 195720318304292) (lf 3440955)) (node (lf 52231030448159) (lf 128106595147913) (lf 140203907735727) (lf 3211631)) (node (lf 1417379) (lf 12396716473473078771788) (lf 3080313) (lf 123155503644696)))) (node (node (node (node (lf 1597587) (lf 136349911810076) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 8855378520966094717072) (lf 17114816731)) (node (node (lf 113810124955783) (lf 876611) (lf 113810124955783) (lf 113810124955783)) (lf 9002857884217955877012) (lf 52232641437727) (lf 3473689)) (node (lf 2214797333) (lf 17114325151) (lf 136905372803273) (lf 3178833)) (node (lf 10625473221738958618640) (lf 1925339) (lf 132507057856689) (lf 3449251))) (node (node (node (lf 13221666949) (lf 138549069316126) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 6376054855) (lf 1139544861982818492)) (node (node (lf 172051) (lf 1925320) (lf 172051) (lf 172051)) (lf 8254873627) (lf 122609976598687) (lf 3408169)) (node (lf 10404368998033204142098) (lf 581699) (lf 7584194605) (lf 3359067)) (node (lf 434213) (lf 15906480269) (lf 2056437) (lf 3441023))) (node (node (node (lf 1122313) (lf 876579) (lf 1122313) (lf 1122313)) (lf 7583703057) (lf 16846135515) (lf 9408965512754617893054)) (node (node (lf 29138736029701) (lf 131956428636256) (lf 29138736029701) (lf 29138736029701)) (lf 11658617006051033448476) (lf 123709958095056) (lf 3375413)) (node (lf 10478020867438799962132) (lf 12027736546106338197510) (lf 69826572574799) (lf 3457381)) (node (lf 3288653833) (lf 13893165199) (lf 16712114357) (lf 136349106503696))) (node (node (node (lf 9887797121271134789636) (lf 123157382692916) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12550824083) (lf 1135030266232520860) (lf 3178761)) (node (node (lf 810731505810817156) (lf 17046683755) (lf 810731505810817156) (lf 810731505810817156)) (lf 139100905971885) (lf 61029808365639) (lf 3277117)) (node (lf 105014032031887) (lf 8560226109437932765320) (lf 9372026984762365821102) (lf 3375473)) (node (lf 1532079) (lf 132505178595529) (lf 136905708437736) (lf 131951596797976)))) (node (node (node (node (lf 1409359877) (lf 10940039198) (lf 1409359877) (lf 1409359877)) (lf 12684992653) (lf 679955) (lf 208915598884972)) (node (node (lf 44531361882121) (lf 16107044931) (lf 44531361882121) (lf 44531361882121)) (lf 417831) (lf 140202833862875) (lf 3277083)) (node (lf 1261025489527668744) (lf 12819341497) (lf 1925227) (lf 3293521)) (node (lf 303139) (lf 7315529805) (lf 1085498367919587504) (lf 3187075))) (node (node (node (lf 4764803079) (lf 548899) (lf 4764803079) (lf 4764803079)) (lf 12819226791) (lf 135254830145746) (lf 1720444884832075870)) (node (node (lf 10403094675) (lf 17047289982) (lf 10403094675) (lf 10403094675)) (lf 12819325083) (lf 8265145767599913156766) (lf 3162411)) (node (lf 120407194837147) (lf 1630403) (lf 8389500973) (lf 3318163)) (node (lf 99517413499013) (lf 7449747535) (lf 2056439) (lf 85771570872336))) (node (node (node (lf 1677860873) (lf 16107044899) (lf 1677860873) (lf 1677860873)) (lf 11879686289) (lf 14698569883) (lf 3227907)) (node (node (lf 1946329093) (lf 15435915366) (lf 1946329093) (lf 1946329093)) (lf 12685107357) (lf 15101296848) (lf 3506485)) (node (lf 990878240020267148) (lf 118210990497927) (lf 69826438094895) (lf 3408231)) (node (lf 162730942447624) (lf 8781650092566125265038) (lf 16712130775) (lf 86871619387416))) (node (node (node (lf 112710479126669) (lf 131953475846196) (lf 112710479126669) (lf 112710479126669)) (lf 33538661720085) (lf 53332690034775) (lf 3244301)) (node (node (lf 2080579591) (lf 139654083887216) (lf 2080579591) (lf 2080579591)) (lf 4228341791) (lf 131407277777095) (lf 3277119)) (node (lf 122058542669978) (lf 745549) (lf 62129856946225) (lf 3482023)) (node (lf 1053944579064430754) (lf 132505178595473) (lf 136905708339384) (lf 86871887822876))))) (node (node (node (node (node (lf 1204357) (lf 13423050780) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 123709085556881) (lf 8389615675)) (node (node (lf 9961593105864873598982) (lf 1638595) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1387141674136010772) (lf 53332690001951) (lf 3227925)) (node (lf 253971) (lf 8523341855) (lf 8781695141208057757862) (lf 3227975)) (node (lf 18144022437905) (lf 1679555) (lf 13577312605488510795824) (lf 3424627))) (node (node (node (lf 4630814725) (lf 117658348077086) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 22817685572) (lf 139105067180253)) (node (node (lf 97316511015049) (lf 16913031292) (lf 97316511015049) (lf 97316511015049)) (lf 136901614280857) (lf 140202833862863) (lf 3522845)) (node (lf 101165338624136) (lf 104466222612656) (lf 1941739) (lf 3473749)) (node (lf 1368227) (lf 14832771277) (lf 1007699) (lf 3441021))) (node (node (node (lf 9597689991) (lf 1638563) (lf 9597689991) (lf 9597689991)) (lf 16040452239) (lf 6376087635) (lf 140204310388927)) (node (node (lf 1677893651) (lf 131955757547606) (lf 1677893651) (lf 1677893651)) (lf 33539064504349) (lf 1585320401457250336) (lf 3326251)) (node (lf 981886983952621714) (lf 565253) (lf 139104127393965) (lf 3473761)) (node (lf 319495) (lf 6375989263) (lf 2056403) (lf 13422952464))) (node (node (node (lf 84122371432581) (lf 16912769148) (lf 84122371432581) (lf 84122371432581)) (lf 434227) (lf 139103053766813) (lf 3350935)) (node (node (lf 99516071190675) (lf 139653412798566) (lf 99516071190675) (lf 99516071190675)) (lf 12685058221) (lf 6644342821) (lf 3473719)) (node (lf 34636831121435) (lf 8486430125394151096454) (lf 132507192058063) (lf 3178861)) (node (lf 483375) (lf 62128917192781) (lf 3080313) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 10469859356) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 132505178546321) (lf 17114833147)) (node (node (lf 96217938927759) (lf 15033983072) (lf 96217938927759) (lf 96217938927759)) (lf 9002857885867424759972) (lf 69825364451415) (lf 3375385)) (node (lf 712711) (lf 17114325179) (lf 136905372803303) (lf 3244363)) (node (lf 53328528777241) (lf 1794255) (lf 132507192107185) (lf 3375481))) (node (node (node (lf 13221568645) (lf 15771877406) (lf 13221568645) (lf 13221568645)) (lf 4228243471) (lf 22817570836) (lf 1139548161054572732)) (node (node (lf 936845489248256136) (lf 15034024032) (lf 936845489248256136) (lf 936845489248256136)) (lf 4094124083) (lf 122610245099679) (lf 3244321)) (node (lf 32437673631771) (lf 12617973936) (lf 1941613) (lf 3408215)) (node (lf 3557138469) (lf 15906480325) (lf 679987) (lf 3359103))) (node (node (node (lf 13355835527) (lf 15033720928) (lf 13355835527) (lf 13355835527)) (lf 7583703087) (lf 12765696389844703002650) (lf 1148555360443547838)) (node (node (lf 15944596496389) (lf 126458870415456) (lf 15944596496389) (lf 15944596496389)) (lf 68723570810925) (lf 193520556703776) (lf 3244337)) (node (lf 33537319477269) (lf 56630687948871) (lf 69826572574823) (lf 3375461)) (node (lf 95668720124038) (lf 14027448463) (lf 1728691) (lf 9664552976))) (node (node (node (lf 900799099506311300) (lf 13087703092) (lf 900799099506311300) (lf 900799099506311300)) (lf 417811) (lf 139103053652125) (lf 3514795)) (node (node (lf 99516071190661) (lf 16644923512) (lf 99516071190661) (lf 99516071190661)) (lf 16980091053) (lf 195719646969892) (lf 3522875)) (node (lf 6375596059) (lf 128107132035209) (lf 140203773452495) (lf 3285391)) (node (lf 1532077) (lf 12396644407632502292496) (lf 3080313) (lf 126454038577176)))) (node (node (node (node (lf 873787397950718084) (lf 138548935098396) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 1728595) (lf 17114816699)) (node (node (lf 927837190414786694) (lf 1925187) (lf 927837190414786694) (lf 927837190414786694)) (lf 9002857885867424645268) (lf 105784551419033653416149022) (lf 3490073)) (node (lf 1677893641) (lf 140200551866527) (lf 136355549880550) (lf 3211601)) (node (lf 10625756950164884652056) (lf 1053962173398220994) (lf 132507057660081) (lf 3473785))) (node (node (node (lf 13221798021) (lf 139648580960286) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 1540282755446358086) (lf 2089087)) (node (node (lf 221203) (lf 16107765872) (lf 221203) (lf 221203)) (lf 94905178124558541550665754) (lf 140202699579551) (lf 3424553)) (node (lf 10404369013426501148690) (lf 680003) (lf 68727060930637) (lf 3391835)) (node (lf 303109) (lf 1695823) (lf 2007267) (lf 3473791))) (node (node (node (lf 1140924423) (lf 1925155) (lf 1140924423) (lf 1140924423)) (lf 11216124826914795126800) (lf 14832853147) (lf 3162371)) (node (node (lf 1677893637) (lf 136354475212896) (lf 1677893637) (lf 1677893637)) (lf 11658900734477227884572) (lf 15101313244) (lf 3391797)) (node (lf 10478020867438799912972) (lf 118211393167559) (lf 69826572574767) (lf 3506533)) (node (lf 3288637449) (lf 16040845519) (lf 16980549813) (lf 138548129792016))) (node (node (node (lf 86321394720901) (lf 126455917625396) (lf 86321394720901) (lf 86321394720901)) (lf 837768498751226002) (lf 1135028616763637916) (lf 3211529)) (node (node (lf 810733704834072708) (lf 17047576702) (lf 810733704834072708) (lf 810733704834072708)) (lf 139100905971869) (lf 1612349146651181126) (lf 3309885)) (node (lf 122606218076303) (lf 1044945627757707400) (lf 9372022478413690945710) (lf 3408241)) (node (lf 1925295) (lf 114912858284177) (lf 1121531563521933496) (lf 136349643374616)))) (node (node (node (node (lf 2483101701) (lf 98966650126366) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 14698602707) (lf 1711436586065690684)) (node (node (lf 44533509398541) (lf 16107724912) (lf 44533509398541) (lf 44533509398541)) (lf 516135) (lf 123710025195679) (lf 3326235)) (node (lf 101715094446217) (lf 12819341489) (lf 893035) (lf 3342673)) (node (lf 319523) (lf 5436448781) (lf 1085498367919390896) (lf 3219847))) (node (node (node (lf 122887) (lf 1597475) (lf 122887) (lf 122887)) (lf 11745419407) (lf 135254360342726) (lf 1720444884832075838)) (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (lf 12550824091) (lf 9371954918371161129118) (lf 3195179)) (node (lf 102814874558611) (lf 1728707) (lf 110016824881924623630434348) (lf 3342687)) (node (lf 94569074278532) (lf 6375989319) (lf 2023651) (lf 86871082516496))) (node (node (node (lf 9739988966106397196292) (lf 16107462768) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16174686381) (lf 16846119067) (lf 3252619)) (node (node (lf 3557007381) (lf 15772467302) (lf 3557007381) (lf 3557007381)) (lf 16980091067) (lf 1859683) (lf 3522869)) (node (lf 990895282651873428) (lf 127007083520135) (lf 110620845065368920025317422) (lf 3424615)) (node (lf 162730942431240) (lf 1712209) (lf 17114783975) (lf 10200834072))) (node (node (node (lf 112711552868493) (lf 136351522422836) (lf 112711552868493) (lf 112711552868493)) (lf 1387141674136125476) (lf 69825498701915) (lf 3211535)) (node (node (lf 253977) (lf 138555109113976) (lf 253977) (lf 253977)) (lf 8523341883) (lf 128108608413863) (lf 3309887)) (node (lf 999903581552459918) (lf 745551) (lf 62129856716849) (lf 3506545)) (node (lf 1417261) (lf 123709085556937) (lf 136905574121656) (lf 10940022812))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241634987950e89 0xa3614685bb052d 0xc1c483c6030c81 0x18742d384269213) (w 0xc3c18981fc9217 0x243e2d38640921b 0x18c2488c7a50ea1 0xa02318c6350b6a)) (q (w 0xa4231ac26701b2 0x10e2489c2e90546 0x1cb248ac5e10966 0x1ec437049178f62) (w 0x246e24689089233 0x1d0c48ec7a50f45 0x1324490c61d123f 0xc140e182a09247))) (q (q (w 0x197432f86c103d2 0x91c04b49258006 0x170c2e68504924f 0x24ae2a7863e9253) (w 0x24b62e085c70c95 0x5740b182bb028d 0x24c620c8428925f 0x1eba499c5e10879)) (q (w 0x24de3d089358f62 0x110249cc6210c82 0xd5c21dc43b0b82 0x24743bb44418942) (w 0x24f62c1861d1277 0x23fa49fc0d10501 0x18aa4a0c5d50bae 0xc440fe49438b7a)))) (q (q (q (w 0x138427b4945861a 0x1ebc3d8878e928f 0x183c31749498bd6 0x1cb43d887209297) (w 0x17643168902929b 0x1a8a4a7c5f90b7a 0x23f24a8c6d90f2a 0x17fc2ec88bd0a2a)) (q (w 0x16cc2fe49538bf2 0x1e7c38645fd8bfe 0xbac2eb894a8bff 0x255e3d8874092ab) (w 0x1e0c2d849598f5e 0x174c2fa47838ce6 0x257625584d692b7 0x176c4afc5130be9))) (q (q (w 0x258e3ca86d892c3 0x193a4b2c35d00a5 0x1e943914967862a 0x1cb24b5c74312d3) (w 0x2544142495792ae 0x255c21b496d82ae 0x25be3a5874892af 0xad622682b5026d)) (q (w 0x17e2226c35b087d 0x1e5439249718ba6 0x55c21686a312e7 0x25de252843c92eb) (w 0x10ea4bcc60f0c59 0x1ec43d0497b86ba 0x25fe28a85fc92fb 0xa824c0c5c30521))))) (q (q (q (q (w 0xa82115c22f0456 0x102c26e422f8dc2 0x261613382829307 0x261e2ec85dd1199) (w 0x1ec43ba49898bf2 0x17542e988808eeb 0x1a9633786a49317 0x1d242f5866f0f31)) (q (w 0x1b1439e87108e93 0x17e24c6c1e90706 0x22e4456898f8bba 0x175c2e9887e9323) (w 0x22e42ea88709327 0x265e1ae8016932b 0x26662eb82eb0c5d 0x1b1a4cdc3150659))) (q (q (w 0x10fa363c1e90cce 0x1e943c8499d8b72 0x26862f5899f8dae 0xc540c049a3930a) (w 0xbdc2eb862e934b 0x26a630981fc934f 0xde24d5c4b71265 0x1a321d2c377074a)) (q (w 0x83c0fe468d8cce 0x26be3d286d6935b 0x228e43188a3002d 0x18c24d8c5b90c5d) (w 0x26d623789b38a82 0x26de394874b0db9 0x25ac26749b98506 0x26f62d7842c9377)))) (q (q (q (w 0x1ca24ddc9bb085d 0xcf44cb49bf8e96 0x27063ca8792932f 0x7f24e1c9690f21) (w 0x129421d49c5842a 0x27263d8875a938f 0x182432049cb8e9e 0x273e3088460939b)) (q (w 0x17e2362c6c503d1 0x12ac26d49d18bb2 0x1dd63ba87ae93a7 0xeb41cb47af8c7e) (w 0x136c26e83d108a2 0x108c0a0846093ab 0x108e4e185e68283 0x5a4d2c4ab1349))) (q (q (w 0xcba411c81d1046 0xd6445649d785e2 0x258c3d349d986c2 0xb44310828113b7) (w 0x1e543d349dd81a2 0x27864ed862093bf 0x48a4f1c5310c49 0x1b409449e580da)) (q (w 0x27a6133827e93cf 0x27ae36b87a50d69 0x116c25d49ed83b2 0x27be2d782808977) (w 0x27c61c185ff0ed9 0x1b924f9c60f0c95 0xa84372c7b50f2a 0x1e3432e49f58c82)))))) (q (q (q (q (q (w 0x27e600186c113ef 0x1ada4fdc2f503f9 0xb8c4fd46b78f2a 0xc4fb870e93f7) (w 0x248426249f78706 0x19a43d186209243 0x247e48f862093fb 0x11824ffc485086d)) (q (w 0xa82500c13d08ce 0xbe40fe4a0384ce 0x6d427742e585ca 0x1996333866485f3) (w 0x1d4421385ab09d5 0x1cca333c6690e46 0x6d40ec47518e96 0x281e301861c940b))) (q (q (w 0x10a2504c5ab0855 0xbc41954a0b81be 0x17d2506c23d046a 0x16c2507c4ff0bb6) (w 0x10a4213827b09ca 0x1fe430186210c3a 0x1e843908a0f0ba6 0x19a43c2872d0ce6)) (q (w 0xd3424284370e5e 0xa942fb4a118832 0x28443f18a138baa 0x1882508c4ff0bb6) (w 0xc1c4fa4a158c06 0x13c250bc603091a 0xd6c3f44a19836a 0x28463fd8a110fd6)))) (q (q (q (w 0x73a50dc235039d 0x287e3268a1d847a 0x69c0e74a218b6a 0x176c5108a0e9447) (w 0x283e2808051034e 0x183c50f4a119422 0x255e4ab84c8943f 0xcaa50ec1a71439)) (q (w 0xb141954a21846a 0x289e20c8436944b 0x166a48fc91f0991 0x166c2a585a1042a) (w 0x28ae30b81fc9453 0x251234cc6710d31 0x28b6197832d05da 0x2002517c3eb0999))) (q (q (w 0x25cc3d34a3181a6 0x18842d384289467 0x19ac33787a70e52 0xa36cc6d90dba) (w 0x8ba32ec65f0cba 0x1c94214422f8ce6 0xa043d385af0cd6 0x22f232fc6d90c42)) (q (w 0x10a420c88cd06b6 0xa0c36e866f0e52 0x283c06c8267036a 0x14c430e466b9422) (w 0x1c960da82828cdf 0x1064214894d13fd 0x28d62d78428929b 0x1b5c3918a378506))))) (q (q (q (q (w 0x288611e8a209473 0xb1402881a7039e 0x36433586030cbe 0xea42a5466b9422) (w 0x5f22a5c59d0b42 0x13a40ed4a3b8276 0x109c264861d0236 0x1acc39087410f42)) (q (w 0x25344ff872d0ce6 0x180c4398419090a 0x17544ca888306b6 0x28f60e0834d0bca) (w 0x288451fc2c50c41 0x1cb433987a1039e 0xd6c439841913fe 0x1440d3834d10e2))) (q (q (w 0x14c445b4a218c06 0x17dc1528a209483 0x2844507866b147a 0x220a510c4ff0bb6) (w 0x28f42fb8a21054a 0x176c5088a0f0cd6 0x1b1c3b9466b89fe 0x28f61d0861c9443)) (q (w 0x1ba235dc6710d75 0x290e15086e98ce2 0x2612522c13b02c1 0x19c436f4a4781b2) (w 0x27e64fc81e88ce3 0x1872524c0d30239 0x1b641404a4b8a5e 0x1b0636081e88db3)))) (q (q (q (w 0x10a2526c5ad0541 0x294630e8a4f9466 0x294e21485a70c39 0x13aa52ac7210f42) (w 0x1c3c1c14a578b4a 0x296616d81fc8e1f 0xb8617982e103f9 0x1e8c21385a70c41)) (q (w 0x1dea52dc6690e46 0x29763a3877b8efa 0x1a4252fc4cf0b16 0x1b5e08e86d70f4a) (w 0x1ad2530c0d3100d 0x85c1484a639222 0x299606c8282842f 0x9da518c0d91461))) (q (q (w 0xfac3e34277817e 0x13fc2ed895a94cf 0x29ae2ed85f694d3 0x1a42536c5a90c81) (w 0x195c0014a6f92d2 0xd6c45d46578cb2 0x29c60da898a8cb3 0x19663358a690cb1)) (q (w 0x1c8e33487230851 0x2842534c2e9102d 0x29ce32c88cb020a 0x1a5435cc77d0d71) (w 0x28ae2968a2a94eb 0x29960ce81a114c9 0x1f2253bc47b0991 0x19ac5394a7980ba))))))) (q (q (q (q (q (q (w 0x3640da8a388cd7 0x1a4e3ca86929473 0x286a539c60f0c99 0x10644ff4a1b834e) (w 0x41450f88cc94f7 0x28c42144a1f834e 0x1cb43398721141a 0x602339c41914f6)) (q (w 0x209c3a184c908f6 0x63c51c80ff0cd2 0x28e450688089473 0x8fc11e867310e6) (w 0x17dc0d382a5039e 0x19643358a1f0ba6 0x13fc02885db069a 0x18720e7ca110a02))) (q (q (w 0x47211ec6690f46 0x4e40af450181aa 0x19a603d80ac8cb3 0xa04335c5a90c41) (w 0x1e8e18b86548ce7 0x28363a5875709e1 0x1aca508c0670155 0x28e63708a1f8f62)) (q (w 0x5e253ec13d02bd 0xaa42fe4a7f8272 0x73e0e784ff1503 0x2a0e16880df0db1) (w 0x16c42af81a31441 0xb2413d83bd0462 0x241c28f820d0af6 0x187431084c50c7a)))) (q (q (q (w 0x1e843a087b50f12 0x1ccc3d887950e96 0x29ec4a6872d0e62 0x9ee24286030832) (w 0x187a396c267142d 0x482398c539059e 0x17fc39d473380aa 0x1cee24c85ff8706)) (q (w 0x1dc50847898836 0x1e8e30b87a2929b 0x284615385d50bf5 0x1612510c2e714b1) (w 0x22fa52cc63d0eea 0x4144664a85820a 0x1fec45e835b150f 0x13fe27f8a81141e))) (q (q (w 0x762507c4a509a9 0x1ec43a74a898d76 0x16b427646e18dc2 0x1d4c546c2831517) (w 0x1e9c38187950dbe 0xea42ce46df8f5a 0x1ebc2c24a8f8b42 0xca412c8a208f5f)) (q (w 0x9744864a91865a 0xa3a549c329065e 0x85431685c9041e 0x2a5e2a7863c952b) (w 0x2a6609781311319 0x1dd631e87750b11 0x17da54dc7950f69 0x98a54ec5db0a1e))))) (q (q (q (q (w 0xcb4194823b0422 0x2a862ea898e953f 0x10e2551c9df0ea5 0x126c21c4aa58942) (w 0x83c1464aa7883e 0x1743e3420f865e 0xbac4798a209553 0x2ab639084289557)) (q (w 0x2abe16e82ed03f9 0x1d6a558c4ab0c9d 0x13e430f897d92fa 0x1882559c4e10a62) (w 0x6fc1474a4f949e 0xa3255ac1ef04e2 0x156c4c64ab7835a 0x144c2fd4ab98ab2))) (q (q (w 0x1de63ca87789577 0x2af627c875f0b0a 0x2ace301854f1565 0x13842a785311579) (w 0x4ac0168292957f 0x96c1964ac181de 0x11a41ff84dc9587 0x1d4e3ca8752958b)) (q (w 0x6c43118aa309d9 0x14544754ac78a7a 0x14bc3164ac9916a 0x2a6e54d875e9597) (w 0x25123bac6030ee9 0x2b36194832f04be 0x136a3b0c77d0ec1 0x72427d4acf894a)))) (q (q (q (w 0x2b1e1698ac695a3 0x2b4e1fc84a109b5 0x135a56ac46b09b9 0x1d6a56bc49b08ca) (w 0x14c430f475b943e 0x2b662a6864a943f 0x10b2394ca0d0e51 0x1df43aa4a0d936e)) (q (w 0x4a401581248eab 0x2b7628785fc95b7 0xcb256fc0ed0519 0xb9c5108945046a) (w 0xcbc12e8944846b 0x23c1244ae18652 0x288411a894504b2 0xa4211acae105ce))) (q (q (w 0xcba124c62f0b92 0x277c3c94ae3842a 0x2b962f3862113bf 0xd3427d4ae78c06) (w 0x2bae09d82c295d3 0x241a576c34306e5 0xb41464aef9292 0x270c214402b8056)) (q (w 0x2302578c5e71387 0x8dc4d64af38832 0x2bd60628428935b 0x26b257bc04b0a11) (w 0xcbc148829704e2 0x187449d858a852f 0x28ce519861c95f3 0x137257dc5e30a19)))))) (q (q (q (q (q (w 0x19940014afd8752 0x2bfe24d843a8ccb 0x142257cc60315f1 0xbec1944b018bc6) (w 0x1f62582c2c51607 0x2ba583c8fd04aa 0x15343264b098112 0x2c3627084f89617)) (q (w 0xa4a587c41915e1 0x1de43c94217842e 0x1e4e25189328ef3 0x18bc10d84690a91) (w 0x170c14785bd0c5a 0x2ada588c5d50bf2 0x138427d4ab7858a 0x14bc300862c9627))) (q (q (w 0x1eec12a87f4962b 0x2c6604883dc962f 0x23ea58dca2b0c99 0xde258ec7d704aa) (w 0x2a258fc40b0a22 0x1f1a026c049009a 0xcb2590c8b704aa 0x1e543af4b23928a)) (q (w 0x2c9611d8a2a8ebf 0x2c9e17782df03f9 0x2ca61a3834513ed 0x1aa2595c54d0a19) (w 0x13f432546a98e06 0x2cb61af8b1e89fb 0x194c327856d1455 0xb9c12f832e965f)))) (q (q (q (w 0x7f418b864e9663 0x149c3164b339456 0xca414882970b92 0x16f4329429785d6) (w 0x8640df46518ca2 0xf6c49342198062 0x8660d282188ca7 0xda22bbc5290aed)) (q (w 0x14a42b94369867a 0xd9e19e83668ae7 0xd2a271c34109c5 0x14a42ba434b8676) (w 0x152629385488aeb 0x9da0dfc1a5037d 0x6944d64277857e 0x244e0768912924f))) (q (q (w 0xd4a29fc51f0a7d 0xcd41aa4353866a 0x1586290856086ab 0x157a2b1c5210ac5) (w 0xbd454a455f8a42 0x275619d89d4935b 0x2ae254ac1f91569 0x6744924ab58a42)) (q (w 0x198e3318002924b 0xa32dc65b0005 0x19b401440038cc2 0x198635e81e88053) (w 0x7a2336c6bf03d1 0x1b2411941e98d86 0x1af637582b68467 0xada35fc6ed056d))))) (q (q (q (q (w 0x1c2c1c142b78dde 0x1b2638683828d87 0xe0a375c7110705 0x1cd422743838e26) (w 0x1bbe39b844e8ddb 0x16c2227c739089d 0x1e1c2d8470b8f0a 0x16c63c585b08e1b)) (q (w 0x1af2376c7b10dd9 0x1e9437746bd8f4a 0x1c2e3d2870a8ddf 0x8ca014c77d0051) (w 0x1e5438642338efa 0x1a5e3a586968e1b 0x1a9a227c74b089d 0x1c0c34146a78e06))) (q (q (w 0xade38182b68d07 0x1b0a330c79d0cc1 0x1e7c32d46c38f3a 0x19b63cf866c8cb7) (w 0x1a1a364c79f0d91 0x1e3438346878f1a 0x1c1e3b7871a8e07 0x7a2001c76f0005)) (q (w 0x1cf438e41e98ede 0x198e39e86628e23 0x1a7a375c73d0dd5 0x1c0433c469f8e02) (w 0x1be638086f88cf3 0x1b4a358c7010d61 0x226c00b46d38e02 0xe361c680168e03)))) (q (q (q (w 0x5a19fc33f002d 0x20fc00b433b8676 0x1c6e44c80168e27 0x5a198c331002d) (w 0xd0400b433d867a 0xe1e1c380168683 0x5a1c9c393002d 0x229c00b471d910e)) (q (w 0x1cde45580168e6b 0x5a39cc89f002d 0x224c00b473d9116 0x1dbe3f380168e97) (w 0x5a3bec88f002d 0x1f1400b478590de 0x5e40280168f0f 0xe5a00ac015072d))) (q (q (w 0x2c1cb478b9086 0x4600883968017 0x1c021cbc85b0f15 0x6ac271470190b6) (w 0x9de0d4827689c7 0x1c6a389c19b0e25 0x2104198471b90b2 0xd060d583408663)) (q (w 0x1cd238ec8470e39 0x21ac39b473590ce 0x1ce642f87388e6f 0x1d2a39ec84b0e79) (w 0x1f843b7474b90a6 0x1df6427877c8edf 0x1e1a3c2c83b0f09 0x1ffc00b47878f82)))))))) (q (q (q (q (q (q (q (w 0x1e2e2eb89ac802f 0x2cb23c6c1b51519 0x9a44fc479580ca 0xa1c14081b304d6) (w 0x85c01681be84d7 0x5445142178526 0x1e76477800b0022 0x19c43a98a8b04fd)) (q (w 0x14c430f87ad0f4e 0x129c008479f836a 0x87c31747a5893a 0x8f43d947b18a92) (w 0x17a44cf8280847b 0x26323f3c2670f8b 0x13bc28f82050742 0x153c43b480589da))) (q (q (w 0x1ec4315483f90fa 0x19441088b248f63 0xc5419683290c9e 0x13b2421c5e1096e) (w 0x169436d886f8eaa 0x14c40da879f04fe 0x222e189832c910f 0x221a447c4030161)) (q (w 0x18fa3cfc79f0b52 0xd6c45c48938a9a 0x8dc12180a89133 0x227e019828e9137) (w 0x7f4453ca9504e2 0xcbc194878b046e 0x169430e48ab852e 0x267e488891d09da)))) (q (q (q (w 0x26b620e841b13ed 0x26ea546c0d3085d 0x29bc21749bb81a6 0x2a560698a6f823a) (w 0x2ae629983e714bd 0x16ac14681ad09dd 0x2c962178427018a 0x2c92596c21b0a91)) (q (w 0x26b259ac9691222 0xecc5964b3780b2 0x18b4317828f165b 0x110a59cc5bd0b86) (w 0x18b42e384c508f6 0x26a259dc58b0a5e 0x26a6318862f042a 0x1b6632f85a90db1))) (q (q (w 0x7160e281cb13f1 0x22aa59ec60f0c9d 0x6fa59fc2eb0bae 0xa3c14880330436) (w 0xce318862f0b92 0x86e13888a70521 0x229e12e825903f9 0x8640ef80550161)) (q (w 0x3ec32e4b41835a 0x2d1617d83249687 0x13e25a3c35b0885 0x13842a78b498392) (w 0x14341ad851a9697 0x7640d886c4969b 0x2d3e182829f05fe 0xe0a5a8c47f1399))))) (q (q (q (q (w 0xe0a5a9c3e107ce 0x13342c584890a66 0x198c5a78b5116a6 0x16c02c80fb0cca) (w 0xa7c0ee4b55823a 0x2d6631d84c496af 0x18f25adc0b70269 0x15fc5a98b5d8c12)) (q (w 0x17243194b5f8986 0x1ec03e82950a92 0x2d862eb81630432 0x1bac5b1c5330b05) (w 0x1314244847f0c76 0xbfc36386c516be 0x2d962e3843e96bf 0x2d9e261857f0c85))) (q (q (w 0x15fc5a9847f16b9 0x18fc30586c696bb 0x2da65a8857f16a6 0x2c325b5c0cf0239) (w 0x12042644b6d8392 0x2dc61388aea96df 0xcac4538b738c26 0x137c5a6850496eb)) (q (w 0x2d360e081d109da 0xa840db826d13f1 0x15f45a64b7783b6 0x18fa5a6c5790a9a) (w 0x2d3258ac583162a 0x18ec2664b798bc6 0x26b42144b7b8b12 0x2dfe1f083e716fb)))) (q (q (q (w 0x1645bf8b590b11 0x25a408a8b5700b6 0x16408d8b7e9703 0x14842c24b8380b6) (w 0x6740ec4b858a3e 0xccc2134b87833e 0x18441614b89866e 0x1e740fe813904e6)) (q (w 0x224048808f1146 0x2bc03b807d00f6 0x2e2e47788630162 0x1844257841f1401) (w 0xfdc201879c9403 0x2e3e34c8780971b 0x2e4613984210185 0x228a5c9c0e90272))) (q (q (w 0x2e2c45c806900c6 0x229c3ea4b8b87be 0x113a5cac86311de 0x1c3c099847f0c12) (w 0x1644d6865d0d36 0x2d5c06980d7018e 0x1a6417f830716aa 0x1aec5c3878f126a)) (q (w 0xf9c1f08b850f36 0x25bc3cb877b16f6 0x1aec5ab41338f32 0x2e5e069842896ab) (w 0x2d3a5c5cb931715 0x16c02c80fb0cc6 0x1e042c24b4f96aa 0x18ec5a986c70a6a)))))) (q (q (q (q (q (w 0x1d3421484c90836 0x1aec5a74b998e56 0x20540698b99169f 0xbfc18282fb1716) (w 0x20cc45088ed10c2 0x1e045bd4b8b860e 0x2e2c5a78b7b8e9a 0x2d3e45088ed10c2)) (q (w 0x1741f58b5516f5 0x10a402d8b3696ab 0x2d5a59bc0d3023a 0xd6c2864b7b9706) (w 0x2e6608a84289717 0x27da5cdc4c3121e 0x3ec5cec1b70a66 0x2e1c0ef81dd038e))) (q (q (w 0x162c2c485550232 0x2e245a88b851736 0x1aec4b489350ef6 0x1e6c3c8878f0f2e) (w 0x106c2144b9f8bde 0x182c15b81351743 0x1bdc362869d05b2 0x3ec14e86630006)) (q (w 0x6dc0e381c3022a 0x9e40ef81dd0362 0xade0c4818f0c32 0x162407d85551739) (w 0x24d43bd8b510b16 0xadc0e387210e4e 0x218408c81df03ba 0x109a5cec8a111da)))) (q (q (q (w 0x6dc27481c7135a 0x2df25d1c1df03ba 0x2e8c02d80590236 0x31c081866496fb) (w 0x19925d2c11d01ae 0x2e945d3c05b00b2 0x2d4c2674ba581f6 0x2e245d5cba51753)) (q (w 0x1dec5c38b51170a 0x1aec4b4893512de 0x1e3c3cc87970d32 0x2eb62f7879b0f22) (w 0x11fc5a889590991 0x14cc2aa838292b3 0x1d1c3bd858b0b12 0x1d1e5d28bab16a6))) (q (q (w 0x6dc0e380fb0cc9 0x3ec5d381df03ba 0x1d145d486b9174f 0x25643a386950d26) (w 0x256635c87968e8f 0x21845c38baf8bde 0x1de63bc85ee9763 0x1af25d9c8ed170a)) (q (w 0x16bc2d382d9026a 0x1bdc362869d06fe 0x198c00185630856 0x7240e381c3022a) (w 0x77c0ee81b709d2 0x3ec4b4861904f2 0x4ca09acba70ee6 0x1e6c35d87911702))))) (q (q (q (q (w 0x1e5c3bd879912de 0x2e065cf8bac8267 0x1e444b48b890265 0x11fc26441338bde) (w 0x2ec40998b80973f 0x12dc59e41339766 0x2dd43ec4b818bc2 0x21ac47b8819106e)) (q (w 0x162c2978979175b 0x6240c98b8916f6 0x2ed617d85d7031e 0x2eb45dbc5e11679) (w 0x2cdc264847b0902 0x2e941f083e716a6 0x13ac29789788903 0x2eb619983391152))) (q (q (w 0x2ed426783eb0901 0x25bc35d869905f6 0x2dfc013842e976b 0x77c0ee81c7022a) (w 0x46c5d04bb99706 0x1cfc09a83c50932 0x16245d38535098a 0x63c0c48bb90b16)) (q (w 0x175c4888bad12d2 0xa74273870a826b 0x112408b81df03ba 0x106c2648429084e) (w 0x4d42678ba516a6 0x25a43cd86bb0d32 0x1e5c3bd879912de 0x17bc3c88911175a)))) (q (q (q (w 0x1e6c5da81358bae 0x1e5c3bd879912d2 0x17bc3c88911175a 0x29dc32844998bae) (w 0x4d417d8b7b0e7f 0x25bc4b4879b0d76 0x1e444888bad0f32 0x14bc2c2854d0b16)) (q (w 0x1e5c3bd85d712f2 0x4cc24c88cd0bde 0xada099cbb11766 0x23b443086bb0232) (w 0x226459d41359142 0x2c542a788e30bc6 0x1ee43c0874d05f6 0x175c09a87b91736))) (q (q (w 0x6244198b7505f6 0x64c3ea818f102a 0x2d4a09ac86311de 0x24d45ce8ba716a2) (w 0x4d439587210d76 0x20cc3ea8b7505f6 0x63c0c48193102a 0x23bc476886110c6)) (q (w 0xecc2a441359142 0x96430989a90c5a 0x1f545a78b9504ba 0x218c2eb857916aa) (w 0x4d43a3813511de 0x4d645088ed10c2 0x25a449a890f0851 0x126626487430e82))))))) (q (q (q (q (q (q (w 0x2edc1eb84ad0f39 0x20ca3a3c5e114e6 0x1d1c18a889981fe 0x183c4bc862f0766) (w 0x232409a87479202 0xa52099c5d70266 0x18ba09ac0c5035a 0x2e7c5d44a778c26)) (q (w 0x47409a81de962b 0x2eda59dc6b70d26 0x2b425a7c4b7062a 0x12343214b5589c2) (w 0xecc3174b9d860e 0x2eb61ab89149743 0x2ece25a84af0f39 0x2ae459b83e1099d))) (q (q (w 0x4ce1758132976b 0xa825ddcb5f16cd 0x40c5944bbd8b52 0x13142448115085e) (w 0x2eec5af80fb16a2 0x25bc49a8253049e 0x2e243cb877b0f32 0x17bc3c7879112d2)) (q (w 0x67408c81da9653 0x2ca45ddc6bb033e 0x18f25dfc5ef0f36 0x149429085830986) (w 0x1dec5df8bc18a3e 0x17bc3c789350f2e 0x2c0088736977f 0x1a40584bc391ee)))) (q (q (q (w 0x2c1c39b8bc580ee 0x92c1954bc78496 0x10bc1a38b7e9793 0xcaa5bfc103022a) (w 0x2e245bf4bcb85f6 0x1e6c5dd879112d2 0x100c5e14b7f8bde 0x2c225e6cb0707ee)) (q (w 0x2f345e38b0980c6 0xc54583c24b160e 0x160a5e3ca011726 0x17845a689790a5e) (w 0x7245e388371056 0x3ec081811916ee 0x93c2eb8bc905f6 0x2d362bc8b8904a6))) (q (q (w 0x1ff45e3c3150655 0x2f360c4818f1032 0x22d4412831516e9 0x2d3445e8b21108e) (w 0x1aec374857916fe 0x1dec3c8891112d2 0x1e6c5dd81890f2e 0x2d361258bcd0bde)) (q (w 0x2dfe47a8bc71059 0x6241258bbf169a 0x2efe2a784f6969b 0xfdc0584bcf89c2) (w 0x2f4603b80690016 0x3c45e8846f16c1 0xd141a389ac96c3 0x2f460818429085e))))) (q (q (q (q (w 0x209c5948bc71199 0x92c5a688491186 0x2ca617581890266 0x19025a6c3e7099d) (w 0xd1c01443018602 0xa60db805b01ae 0x17bc3cc896f099d 0x6740d184ec97a7)) (q (w 0xa6c212870a97ab 0x13b427581d7023a 0x2eac29285230c7e 0x2f4c2bf858117aa) (w 0x24443cd8699173e 0x25bc3c789350f22 0x22f25ebc5ef0f32 0xc542404b07960e))) (q (q (w 0x20645c98b068903 0x2d4c59b84450902 0x92c2bc816516fe 0x12061f383e104aa) (w 0x15bc05680110131 0x192c237807b1056 0x252c486831316da 0x1ff423d860f0bc2)) (q (w 0xcac3df882f103a 0x11145b784c9106e 0x1e444b48b53166e 0x1e644b7878f1392) (w 0x2e941f383e107be 0x2c1e2f7879b0d32 0x120458380ff1059 0x15fc2c08bd5174a)))) (q (q (q (w 0x1a6412585d7099e 0x1e644b789110f36 0x1e444b48b8917ae 0x2ca409982550bde) (w 0xc545b788268903 0x2334267832b16a6 0x1a641258ba517ae 0x17bc3cc896f0f36)) (q (w 0x120446188891092 0x12061758b290266 0x1b1a2bfc1031685 0x2c1e5ae8b6905fe) (w 0x18c0448b8d015d 0x2ca64778b611146 0x20cc5008b931172 0x15e40c78189102a))) (q (q (w 0xbac12a87d50496 0x2d765bc88e29687 0x24d41508b4b0c7e 0xbfc48889191392) (w 0x1a44347860b04da 0x2e7c58a8bab0d8e 0x23b44308253049e 0x2e4c5944b699142)) (q (w 0xbfc3604b299402 0x40c0ea865d0542 0x10a408e83470b5e 0x26ee07d80d31376) (w 0x20cc4dd8b291029 0x24d458388b901fe 0x1d04374869912d2 0x15e45b4874d0e86)))))) (q (q (q (q (q (w 0x2184129824f0496 0x9543ea88a111da 0x175c3a38b4305d6 0x4cc24088c905d6) (w 0x122408a8bd08267 0x13aa240cb67098a 0xccc19c88a50a62 0x24444b484810e8f)) (q (w 0x2f043cc896f0f22 0x1e3c49a87970ef6 0x26ee2f7879b1776 0x2f5c125832b05f6) (w 0x17bc3c889110e8e 0x149430f88f0960f 0x2eec5af4b298a3e 0xb145948bd71376))) (q (q (w 0x24d448e879b160e 0x1dec3cc896f0f1e 0x1e4448887470f2e 0x26ee129824f0bde) (w 0x1984583c6f105a9 0x2d4a5afc2b11687 0x133c30282b10d8e 0x267a5b3c6250c3a)) (q (w 0x6744328b698a62 0x149430e88f096f3 0x100c5e24b8d8a3e 0x24409e87350016) (w 0x2e4c0c0817d0112 0x240c41a84b7062a 0x23cc45d8b1d102e 0x6240c7824b0af2)))) (q (q (q (w 0x2e662d38b989783 0x24744b485310c3a 0x2f062f787911782 0x2e4c0c080890e69) (w 0x205c41a8bc5062a 0xf9c5a98b3716de 0x133c23d83df07c2 0x2c74478824b0992)) (q (w 0x1a6445d89030af2 0x1e644b789690f36 0x1e445bc89110e8e 0x18145a94b1d8bde) (w 0x133c2c0861d0a4a 0x1a645e08ba5163a 0x1e644b7891d0f36 0x1e445bc89110e8e))) (q (q (w 0x26ee09989bb0bde 0x2c765c38b7b1735 0x162426283c516f9 0x2dee2998b85170e) (w 0x2e1c1f08b831745 0x2dee5c28b7b0a66 0x2e145c38bb90b15 0x25a43cd86bb16f6)) (q (w 0x1e5c3bd879912de 0x17bc3c889110e8e 0xac43618b0696f7 0x18741f083e70c0a) (w 0x14c40d8858b0c4a 0x2df65c2891d16d2 0xab418581e90df9 0x70c13686c48dfb))))) (q (q (q (q (w 0x13a427281d90e16 0x16c02c84270cc6 0x2d4c5d1841b0892 0x25a426484cf07c2) (w 0x2e0e29a8ab9170e 0xe0c2c483c50999 0xa525d1cb8516a6 0x229c2da85c91682)) (q (w 0x1f5c2a687a30caa 0xfac2c280c5062a 0x10a441a847b07be 0x2dbc26484cf1706) (w 0x240c2f08ba30836 0xba407d8ba5162a 0x23cc55c8bb5102e 0x25bc4b4869910ce))) (q (q (w 0x1e4448887470f32 0x2e143cd86bb170e 0x1e8e2f787970ef6 0xf841f38b3716f9) (w 0x9e45bd87a3099e 0x1e644b789690d32 0x4cc3c889110e8e 0x2e143cd86bb170e)) (q (w 0x17bc3cb877b1376 0x18742928b5e8f47 0x149430e49bb8c4a 0x1cea5a0cb671573) (w 0x2d7e57386210c0a 0x2d065a08581099d 0x18825b3c4b50875 0x2e0e1658b7b8c0e)))) (q (q (q (w 0x26ea5d1c5e10ca9 0x94c5a0cb41031e 0x14c44248279049e 0x10a40698b7c9773) (w 0x14c45dc861d0b4e 0x1dec3a387a31196 0x25a4488891d12de 0x17bc3c887990f2e)) (q (w 0x12023d1c13304f2 0x13845ae44818c76 0xa540d684ed03b6 0x1e225aec0c50236) (w 0x2d742178429068a 0x178418a86550b92 0x15341e284811202 0x23b4262858308f6))) (q (q (w 0x23240c488331142 0x1eb435d881505d2 0x1d4c4b987a1126a 0x25bc3d4877b0f4e) (w 0x21840c789bb0f56 0x23fc2988253049e 0x1e2613c81330f46 0x2d765e28b091145)) (q (w 0x16d448083150ca9 0x2ecc2a684810b66 0x100c26285830f12 0x22844768b5d07be) (w 0x2e4c12a87d50496 0x232440a81891066 0x1e9c4b987a1126a 0x1eac4b787a90ef6))))))))) (q (q (q (q (q (q (q (q (w 0x93c430818f1376 0x1e8c47f853104a6 0x1e8c45c82790266 0x1e265c98b5c8903) (w 0x2e945a98b6f1066 0x25cc45c8b37102a 0xf7c1f083e70d32 0x2d0426787ad0f4e)) (q (w 0x2284476886104f2 0x1f54129824f0496 0x29225a0c8ff04aa 0x24745b489bb03ae) (w 0x2d043a687430d32 0x232443082790902 0x4cc3d188ff0a62 0x22e20ebc253049e))) (q (q (w 0x772240c3df16ba 0x6c408d89bb0386 0x1aec4b48b690852 0x15342c287810eee) (w 0x178418a84b70caa 0x18042d386031202 0x63c29888610c3a 0x2dc208dc1891066)) (q (w 0x240430b8781861e 0x120458e8b951493 0x24d44b9877b0b16 0x1e843d387a90d76) (w 0xba45c9811b0f5a 0x64c40a88330faa 0x23b413c818f0312 0x2e9208dc5311142)))) (q (q (q (w 0x2d4c4308b690d22 0x120645088ed0c0a 0x10a439586991749 0x12040d882d501a6) (w 0xac42d3886104f2 0x18145a986f90c4a 0x46c52f88ed0c3a 0x23fc45085311192)) (q (w 0x2e5458a8a488903 0x20cc5c98b5d174a 0xba445088ed10c2 0x2e945a94a498faa) (w 0x2054524869916de 0x1a644b9896f176a 0x12043d687a70f56 0x297c1ef83eb1172))) (q (q (w 0x228447688610236 0x1e8c47f85311192 0x18fa08dc1d70266 0x10ba099c225044e) (w 0x1b241a281d7822a 0x25a409982570d9a 0x11fc0c982050a3e 0x2e242628b990912)) (q (w 0x89c321448192d2 0x1dac3698257044a 0x12041ce84c30a7e 0x25bc3c789350f22) (w 0x64c10285ef0f32 0x259403d804c8903 0x1cdc4a280630112 0x1f642078bc516ea))))) (q (q (q (q (w 0xbdc47e886b11ee 0x25e441b84c39726 0x175c297824b0902 0x120617b81930312) (w 0x2f3417d86011125 0x103c195862d0b3e 0x120440987bd05d6 0x24d4125818f0326)) (q (w 0x175c29785ef0f1e 0x67c02086568903 0x35c06384e903b6 0xfc4214842700ba) (w 0x1da436187110836 0xe741dd853f0ece 0x147c5c484cf0992 0x2f1458487348ed3))) (q (q (w 0x23ec3d1cb93081e 0x120440b88350fae 0x1da40c781890326 0x1e6c35d824b040a) (w 0x1e644b7879112d2 0x1ec4a244818bde 0x2244b2804d0302 0x1f4c5b0873900c6)) (q (w 0x2e4c17b88eb10be 0xd5c58c404d9402 0x15042a18945072e 0x1da6207859f0a4e) (w 0x224e3c889691731 0x16f42e3836b0871 0x150c316859f0b3a 0x1da43e887c1128a)))) (q (q (q (w 0xbec449863f0a9a 0x24d4500804d0656 0x13617b85d70f1e 0x72421485af0541) (w 0x1684288882b022a 0xbec449863f0a9a 0x20c43df840f0656 0x1e444b4879b0dd2)) (q (w 0x1da617b878f126a 0x11ec2628bcb1735 0x1e444b48769009a 0x1e644b7878f126a) (w 0x13617b81930312 0x130e17b8bc70985 0x24343b4c54312f1 0xcac417881d106e))) (q (q (w 0x175c02684c31062 0x13617b81930312 0x18fc4b2c54d0b3d 0xbec4a288930a86) (w 0xbac207832b179a 0x1ffc3de88110ffa 0x6240c9804d1026 0x1363c78935031e)) (q (w 0xfc4524cba50e3d 0x2c565d2838294bf 0xe0c29285210c7d 0xbdc19582fb174a) (w 0x139c0ed4b1d973e 0x9b435f870b053e 0x112437a86c505b2 0x1cec00186630896)))))) (q (q (q (q (q (w 0x9e40b28b7f0206 0x1e6c35d89c10f22 0x27da35fc2f70292 0x24345db49c181fa) (w 0x20dc4fbc9790a86 0x3fc418882f103a 0x31c2128b1d0d7e 0x174128824d023a)) (q (w 0x1e6c34c824b14be 0x1e644b7878f126a 0x175c1a383450bde 0x109617b83bb08f6) (w 0x1afe3cd86991491 0x1aec02c804103b5 0x25a45c484249493 0x1096333891117aa))) (q (q (w 0x133c26487910902 0x25bc08d824b009a 0x2c5258ec5ef0f32 0x2d864078b41973e) (w 0x20625b8c5431219 0x1ffc4088b6113ee 0x17408e80d31026 0x1a6417586bf07e2)) (q (w 0x175c3cc896f0f36 0x2c7435fc3bb08f6 0x92c02684cf0992 0x25a45c4879912de) (w 0x199c1a2891117aa 0x17bc3c8811b0902 0x20d43d187d693ef 0x63c0c48193102e)))) (q (q (q (w 0x2c764788b408f47 0x240c07f8bc71069 0x205c1dd82e9163a 0x133c26483bb166e) (w 0x27dc47d88f10f46 0x12045ea8667068a 0x1e6c34c824b0236 0x2e243cc896f1222)) (q (w 0x12062f7879112d2 0x16f44fbc5c70879 0x25142a1862d163b 0x1f1c412847b16ea) (w 0x131445b8847116a 0x6242f7879912de 0x2d0617585d70326 0x20945ba82fb1735))) (q (q (w 0x25a442388b50f8e 0x17bc3c789350f22 0x2d8617581930312 0x2d8445e8b4f1049) (w 0x63c40381891682 0x1d9c29f4b419176 0x8141ce8b618d86 0x10943c84b7d8a3e)) (q (w 0x1e644b784c9099e 0x2e7c45e44258bde 0x2e242978b7d12f2 0x2df626784c90776) (w 0x199c21283450d7d 0x24441758b7d17aa 0x133c3c889691712 0x17bc3cc896f0992))))) (q (q (q (q (w 0x12045a088bb0bae 0x147c5b044258236 0x150c4a2832a8903 0x88c5de81328d7f) (w 0x19843654b41844a 0x942784b6184ae 0xfc4361871496fb 0x2dfe17f82a08e2b)) (q (w 0x14fa5cac5e3168d 0x9b45bf4b99840a 0x2e6e29184ec96ff 0x1cea5dac5ad09f5) (w 0x1b4c1c149c19382 0x80c28f853b04ae 0x11fc244861d0266 0x95a369c60315ce))) (q (q (w 0x196c0ed86cd0446 0x40c217834709d2 0x81408c811501f6 0x224c30e46cd9712) (w 0x2eec3668791123a 0x1e444b4879b0d76 0x1c2a366c1930bde 0x225419c8b61055e)) (q (w 0x4cc1018337107a 0x24743018ae70da6 0x225611282a09127 0x224a55cc51f1571) (w 0x67c0ce81db00ba 0x1a645c48383174a 0x24d44b4879b0d76 0x133c1dd8ab90f1e)))) (q (q (q (w 0x14ec23f879912de 0x1e4448e86030c3a 0x6740ed48938bde 0x46c4494bb9833e) (w 0x187429d83f09127 0x2d8436886070e22 0x2f061dd8ab904ae 0x2f2e29e82030c49)) (q (w 0xb5437a870707e1 0x1e6c34c8b5f166e 0x133c1dd891d1572 0x25a45c4879912de) (w 0x199a383c5ef0f22 0x1c1a59bc53b068a 0x24745e58bc103ce 0x2cdc3cc896f099e))) (q (q (w 0x1c52383c5ef0f22 0x247455c870716de 0x1e644b784cf0776 0x1e4459b89691712) (w 0x1c441f847078bde 0x1c1c0f282570da2 0x133c1dd891d1796 0x1e4459b879912de)) (q (w 0xa743c146d18bde 0x109c27484e503b6 0x27044dd86050836 0x2ee401480d3018e) (w 0x17404f824d023a 0x1e3c5c48b370da2 0x1e6c35d86990f2e 0x24745e58ab912d2))))))) (q (q (q (q (q (q (w 0x25bc26783bb0f22 0x1872014c5ef0f32 0x27e29d839b14ae 0x9e436688930051) (w 0x132214ec4250236 0x25bc212829d0d9a 0xa7608d85ef0f32 0x2c32212c04309f5)) (q (w 0x2062366c2270446 0x130e48188bd0986 0x472368c56511c9 0x1e5a383c05b01ae) (w 0x17b427687118eaa 0xd144d6489389c2 0x27065c48429085e 0x109252bc2eb14d1))) (q (q (w 0x1a643cd44258082 0x2d7e25b883494d3 0x240a5e0c39d1731 0xd6c5804b5f96be) (w 0x20745b84b018a22 0x25e418a85271062 0x16825b8c5d7176e 0x6dc5be4bcd8aca)) (q (w 0xdfc1be83f096fb 0x2f5e2a1894497a3 0x1daa35fc6bf0c61 0x2f6628f8b990d8e) (w 0x2f6e29285210c79 0x19425eeca690bdd 0x23945af8bdf8aca 0x2db25f0c8fb1206)))) (q (q (q (w 0xc545f086510a9a 0x2f86481883516be 0x14445f1c35b0a05 0x147c5cd4be58aca) (w 0x2f9e01b833a9737 0x4725f4c543037d 0x1a6402c8a49026a 0x2fae01181da9493)) (q (w 0x31c05dc0bb0851 0x6dc02d81de97db 0x47453a81de97df 0xbac4338aaa94eb) (w 0x2fc623d8aee9557 0x1afa5f9cbaf03bd 0x22d43e3882504c2 0x1afe45d88b7108e))) (q (q (w 0x23ec3eb82610f45 0x6945f347a38326 0x2fd623d843a97cf 0xfc4063865d0e31) (w 0x2e2402c805d1382 0xe6c1ce866697ef 0x2fee1a68bf497f3 0x109c22484e90c39)) (q (w 0x10432e89ad0e1e 0x2fdc0ef81dd17da 0xeec5c487071572 0x2e2402e8a5e97ef) (w 0x133c2648bf90776 0x1e444b4879912de 0x297e2f7879b0d32 0x1d41f880870141))))) (q (q (q (q (w 0x1a0438c80ff0386 0x104069865d0cfa 0x77408e8bed0362 0x297c5c4870703be) (w 0x133c2648bf90776 0x1aec341896912de 0x1e6c3c887990d32 0x2dc2050c5ef1762)) (q (w 0x46c050468185d6 0x122432040a1853a 0x26ec27481d68e33 0x1e4448e89690386) (w 0x1aec0ef81b103ba 0x9e408c85ef0f36 0x98447e4a5f831e 0x217c4d44b718fb2))) (q (q (w 0x175c130825911d6 0x1f3c5ab82b697db 0x252c08c8b7117da 0x1afc3d185d7009a) (w 0x25a45c48a5f14ae 0x2ec43cd87910d76 0x64c0c4818f0bde 0xade14e811b0142)) (q (w 0x1e5a35fc60b0c7d 0x2d5e2f687cf8ec2 0x2ec62eb82f50ed1 0x2c00880151045) (w 0x12cc25b85270766 0x175c340897908a2 0x297c050468185d6 0x17bc3cd86bb170e)))) (q (q (q (w 0x2dc42614bed853a 0x2fb45f08681106e 0x46c2f7878f1392 0x64c0c4818f056e) (w 0x56405644c38142 0x4425a83fd02f6 0xff405641598112 0x1c7403b800b0122)) (q (w 0x295a0acc8b502b2 0x297a340c2c515ce 0x297e2f7879b1776 0x20943df82610099) (w 0x64c0c488351062 0x119c5c9815896e3 0x1f1c45d826108de 0x2dca0acc8b7100e))) (q (q (w 0x1f443e081fd128a 0x97c130825b0f7a 0x229c1868b748f83 0x23ac42f87d31026) (w 0x5643d1804d0f82 0x17bc0c98a5f16e2 0xf72026c18f0d02 0x2441fe856706c2)) (q (w 0x1342614159896a 0xa7408d82b70142 0x28600a833c809b 0xa761cd839d1215) (w 0xc54597825f0655 0x130e3b9855e856f 0x1a061958bd70b45 0x15943d1cb6d1181)))))) (q (q (q (q (q (w 0xa23e0c9f30a9a 0x25bc264863704f2 0x27c5fb85ef0f32 0x24744b784c9099e) (w 0x1a6435d89691222 0x17bc3cd87910f32 0x15343d140299092 0x27e3e086510bbe)) (q (w 0x5400580110e79 0x3fc41347a3918a 0x11443d184b90f83 0x24345ab809e9217) (w 0x242c462884b1762 0xbac4aa89790766 0x231c01488cb0bae 0x21245fc8b148053))) (q (q (w 0x1a643c888c31112 0x11fc26783bb0f36 0x17bc3cc896f0992 0x13408d8029119a) (w 0x1b4c5d383828053 0x1e6c35d848908fe 0x187429d878f126a 0x180c2f68791123a)) (q (w 0xbfc1828b42813f 0x187429e809f120e 0x212413c860315ce 0x2f1c46688c31112) (w 0x1e4448e8189104e 0xba42f6878f126a 0x1f24130818f1012 0x259204fc8c70326)))) (q (q (q (w 0x18043d1863f07fa 0x18c4316846f08ce 0x2dd417d89450a86 0x24d404f88cb0bae) (w 0x2f1c46685ed0f1e 0x209c3e482e904c2 0x63c0c481931012 0x231c462884b0052)) (q (w 0x140a014c11b009a 0xd6c2b284430b96 0x14ec1c1404d8a22 0x1362f1804c813f) (w 0x109a0a6c14d0dd9 0x119c3ce43fd8836 0x243459746d388de 0x242e3ad81dc8ddb))) (q (q (w 0x97c12d890d1635 0x2c6e3ad81da94bf 0x22e23b8c7710abd 0x14bc4b24b438052) (w 0x2f1c44c496596da 0x2dc6376825f05ce 0x23e443188ef08f6 0x2dd6496843896e7)) (q (w 0x232448085e116e5 0x270429d8a3296e7 0x3ec08b86650706 0x28ce45088ed10c2) (w 0x3ec30e8665013d 0x28ca04fc743123a 0x28ce02c805b0c06 0x1fc31686110f39))))) (q (q (q (q (w 0x250419589450a86 0x984477886311fe 0x2445108a3300ff 0x103c05880af011e) (w 0x15402e87d504c2 0x28ce47c88ef10c6 0x47408180cf013d 0x2a5204fc74d0d32)) (q (w 0x27c26787150736 0x26c2078789102a 0x23e445088ed10c2 0x187429d8b14813f) (w 0x1d343a18699123a 0x1e2645088ed10c2 0x19741a380d714dd 0x228443080fb0206))) (q (q (w 0x2c5645088ed0e1e 0xfa43ea8261013d 0x23e43c484cf162a 0x2c6c27d409f8c06) (w 0x40c3328353036e 0x1e260e484e101f6 0x1ca204fc09f1191 0xa54213852f035a)) (q (w 0x171c2e784170c5a 0x28043ce83570886 0x29bc54a80c5102a 0x122458a8399068a) (w 0x123441982eb08fe 0x1c0c3c4472988f6 0x2dda3c4c70f0706 0x2db45a082010c76)))) (q (q (q (w 0x272449a8b3b03b6 0x1d043a286e90d76 0x3ec0e484cf0e9a 0x98419542018206) (w 0x8041f487d514df 0x238c2a189450f12 0x16f42e185e30c5a 0x23fc4a082eb0e52)) (q (w 0x23b44308863013e 0x11fc24488a111de 0x123441988c911f2 0x103c340409f96e6) (w 0x28cc04f420184c2 0x122423f848d1066 0x2d0c08d802916e6 0x2db41e084fa813f))) (q (q (w 0x2dc2340c1c909c2 0x23e42f088ef10c6 0x14442b28a8e8e53 0x2a562b28a5f1467) (w 0x240439484b71131 0x1ca608d80291192 0x24744e489650c39 0x180c26487430e82)) (q (w 0xbfc18286c492cb 0x187432086630a7a 0x16842a6863c962b 0x238c3a08511126a) (w 0x259630189650992 0x9c401a80370529 0x150c2a081fd0696 0x16842d183750ad2)))))))) (q (q (q (q (q (q (q (w 0xd4a01bc51106b6 0x2e9434084fb0e12 0x1d343a086991392 0x13ea58dc1c909c2) (w 0x1c541a98bf90eba 0x1c7c5e8870909c2 0x20cc03f80b08e2b 0xbac13083b701fe)) (q (w 0x25a44e0407f91fe 0x19945d280c70d22 0x2c6c263807f0e2a 0xbac01b88e30392) (w 0x218c4b288ff1282 0x228447788ed10c2 0x15439488c9013e 0x103c130805900b6))) (q (q (w 0xa447c805d0faa 0x2c5201bcb430236 0x24d408180fb0e0e 0x1d0c3a08699123a) (w 0x218430184c90e9a 0x7f203fc8a111da 0x184c28485030482 0x18c431785430b8a)) (q (w 0x140c2b3879c8e2b 0x20542e5841f08de 0x178c08e80d30886 0xb0c4a2889892cb) (w 0x1e740fe845704e2 0x150431385670ad2 0x218c2d185a10a86 0x18b258ac2eb11de)))) (q (q (q (w 0x704309850b0b1e 0x97c12d81dd03fa 0xf7c2634b3b8496 0x1ae459d8745162a) (w 0x1c544b286950d26 0x218c2f1851106b6 0x2c6a349c2eb11de 0x238c26486958206)) (q (w 0x1fc47f89410d26 0x23e446488a110c2 0x2d0c08d8029006e 0xde201bc729013e) (w 0x1e72349c51106b6 0x22623a2c3f50802 0x184c31685411766 0x2c5412f825b03fa))) (q (q (w 0xbac38a84510e8a 0xd6c03f88ff1282 0x23bc43185e30a22 0x1d345248b1a92cb) (w 0x150431685c90992 0x1fc47f894105d6 0x238c07f88331766 0xdc450886112ca)) (q (w 0x46c47c8b43013e 0xde39480291192 0x2d7203fc9c915d1 0x2e4c13088b9081e) (w 0x64c40a88330faa 0x23e401b818f0312 0xa608d80291192 0x199a01bc3bb0991))))) (q (q (q (q (w 0x150c316409f8a5e 0x197208dc1fd13f6 0x3e607e80f90e0e 0x159432585c50a09) (w 0x171428140fd8a1e 0x3f42b281cf0c96 0x1ba43b240fd8a1e 0x122423f86ea8e53)) (q (w 0x122423f870e92cb 0x159c4ec850a9493 0x8be11786b295d3 0x68c5dc8a6309dd) (w 0x545e14a63833a 0x12dc4124b1591ee 0x242c27d4b3b917a 0x162a485c4e10392))) (q (q (w 0x9145104b438a62 0x8d657082351522 0x133a5aec0ff1049 0x1e2458d83e987d2) (w 0x1324244847f0206 0x96c0fe46958d2a 0x694147478984be 0x2ec44864b1b8352)) (q (w 0x2dce2e4829296e3 0x2eaa5bbc34d0885 0x1eac34c896f173e 0x296a3d5c61d0f5a) (w 0x199a5d2cb35058a 0xba41464ba78a62 0x2eee130832e9757 0x2f0e3ff82e91635)))) (q (q (q (w 0x2861ab835d0141 0x23ac00a80110e71 0x162c52e84ca97a3 0x2f86302861c97af) (w 0x10e25f6c35b0875 0xdda5fbc357096a 0x288a5fcc3a50696 0x2ff628485030482)) (q (w 0x242a5ffc96b085d 0x14ac271490b84aa 0xde4017837089c7 0x30061a58370805f) (w 0x10a2601c2c50c49 0xa424b5c4c912d6 0x9142b9489f913e 0x301e5db89f3180b))) (q (q (w 0xdca5d0cba112f1 0x1a603483490806 0x180c5a5897d0c39 0xb14565497d8a62) (w 0x2c340e885849597 0xcfa604c77b09da 0xd2c1b94c0b8842 0x303e301863c981b)) (q (w 0x1754608c2a50bf1 0x30560148c138bba 0x17d260bc07d02c5 0x64c34a4c198bb2) (w 0x209c11a87c900ba 0x176c4c388c101fe 0x212c46285d50bee 0x305446188891092)))))) (q (q (q (q (q (w 0x1f222fbc029054a 0x14544564695846a 0x17de0148c150bee 0x18b444f8be9051d) (w 0x209a5f4c5bd0b86 0x1a560c481930d2a 0x230c44488490f55 0x17dc46386030a62)) (q (w 0x231434a47ab982a 0x1eac4c446959096 0xa9460a85d50d2a 0xc543e046958052) (w 0xbac59c85f88f57 0xa942fb86951196 0x17de01485d5182a 0xd4a34ac601147d))) (q (q (w 0x26fc2134989808a 0xdc2674a3f8eae 0x306e2bf86c0806f 0x30761de83b909ed) (w 0x10e2266c48b0999 0x14442814c1f895a 0x17845f24c218aca 0xd1c06b842e97cb)) (q (w 0x30962d38ae49847 0x1412613c7490991 0x176431b850309fe 0x11e41c4847489ff) (w 0x11e64b7879888eb 0xfcc26d4c298992 0x24f2616c4a91857 0x25a617c54f0c06)))) (q (q (q (w 0x30c60be817b0486 0x29662a7860314b1 0x1eba1b4c3d106d1 0x4aa3d7c5310c06) (w 0x30d60358c3381de 0x83e48682e7041d 0x1ba14bc5d7052d 0x49409480f7001a)) (q (w 0x26fc2164c3795b6 0x177c2b28a5e9873 0x30f602583669877 0x190a57bc04915ed) (w 0x163c4bc4b2b9656 0x29cc2b68b27064e 0x27f64fe87b2987f 0x162a620c0670255))) (q (q (w 0x19419f4c4387d6 0x311e1b6843e988b 0x10fc21e83d106cd 0x4a2624c5dd0842) (w 0x153c3214c4b80c2 0x162452e84ce989b 0x2cc4486832894bb 0x2ce65f48b38989f)) (q (w 0x19025f4c3df06e9 0x11e42624c518c16 0x140c0e7850488f3 0x30fe5b88c3e839f) (w 0xb7616e88a71459 0x18f2629c0d90851 0x229c1974c558aaa 0xb7616e8ae098af))))) (q (q (q (q (w 0x55262cc8a70649 0xb4449c4c5b825a 0x2a6c31f49398c06 0x317627084ec9537) (w 0x180c4a4c9490c7d 0x318620584da98bf 0x318e0cf81a10541 0x249a632c7110bcd)) (q (w 0x319e1978329057a 0x1e44634c9691711 0x24643c74c6b8bd6 0x116c22e843c98db) (w 0x135c4464c6f8bba 0x31ce152886c98e3 0x31d622b845b09ad 0x2222397cc690e5d))) (q (q (w 0x1c9c5c44c69820a 0x22a44b3882098ef 0x1c8448b89ff021a 0x117c19b83351712) (w 0x31c4637888908b6 0x208222fc45708b6 0x1cbc4ff4967821a 0x176445484d7111a)) (q (w 0xcd4637888908be 0x116e22b845b066e 0x117e50589b70501 0x91c0c04c6f81be) (w 0x62c5174c718ca2 0x31ee3c785ea98f3 0x116c63ecc6b1141 0x31fe20584d288b7)))) (q (q (q (w 0x32062f4871109d5 0x192a641c3590a05 0x2f8a642c5df0aca 0x2c1984be38bc6) (w 0x32261fc8c87802a 0x109a645c9671111 0xba40a24c8d8846 0x178c21f4c8f8576)) (q (w 0xce419982f89923 0x325617886309927 0x2b42226c5e30899 0x322264bc339066a) (w 0x319c1464c89880a 0x32664e48c9698cf 0x2242600c02f1801 0x1d546494c9b8a26))) (q (q (w 0xccc19b84270e4e 0x327e5448758993b 0xce419b86010f05 0xa940788c669943) (w 0x227a651c2f104ee 0x1c842154ca5854a 0xccc19b80d91942 0x32744364ca184ce)) (q (w 0x225c1788ca3194a 0x31ac45083310ba6 0x1cac3388724993b 0xccc19b80df085a) (w 0x1d62216c2671006 0x329e1418ca38ce2 0xaec652842d10d9 0xcc464e8145057e))))))) (q (q (q (q (q (q (w 0x31ac45085d308b6 0x10f41e8843e8577 0x1f941548328857f 0xaf40a1882101fe) (w 0x32761548124885b 0xca419782371389 0x271615488971082 0x41444485dd057d)) (q (w 0x5421689c50fca 0x225c317862d0766 0x3062216c0c10ba6 0x4143f249c58a2a) (w 0xa941484ca98552 0xaa465087e49957 0x32ac43685bd12e2 0x2fe2e980bd017e))) (q (q (w 0x10b2650c2a9131d 0x283414040bf817e 0x10b6199833701be 0xbac401886d04ce) (w 0xaec05f82c505e2 0x2fe63588a108b6 0x1c8215dc2670f05 0x116e5c488911932)) (q (w 0x21b2506c5d51949 0x51a64cc70b04ce 0x1d543a34ca5862a 0x32be5c48727195b) (w 0x21b2658c1890991 0xccc28a8a1105f2 0x3222508c5d90672 0xaf43274c89912e)))) (q (q (q (w 0x2b6c19842c18582 0xcc664e82a9017a 0x1d3a1b7c36f0251 0xaee3a3886d0576) (w 0x32ce19c83370baa 0xcc663583311141 0x1c2a65ac5151109 0xa9464c4cb784ce)) (q (w 0x180c19c83370eba 0x326665a85fd192e 0x99c3c1874f1925 0x143c2fa85d510da) (w 0xcdc64c88910bb6 0x17d264cc6030672 0x31a265cc5db0a1e 0x22943018cb3131e))) (q (q (w 0x32ce3a7874698d3 0xce419b82a50575 0x227463488a50c06 0x229419887e51932) (w 0xaee63588a1017e 0x222425280ff1041 0x272c64b4c69820a 0x180456c4c998e8e)) (q (w 0xcd44e4878309ee 0x17646598339066e 0x99c08288890946 0x329a56cc7e510da) (w 0x329e06c8c93036a 0xcc43f2886d04ce 0x32ce28988848663 0x24443a38cb51139))))) (q (q (q (q (w 0x32cc4488c970eba 0x17542ec8cb58bea 0x2fc15d88a90662 0x193a05fcc6b1142) (w 0xb042e3841f194a 0x145464c889c8577 0xcc665988908583 0x25c264cc3630875)) (q (w 0x32ce2ee8ca58552 0x10ec1e5841f0021 0x17741bc83a5087e 0x17742fa4cbb8092) (w 0xcd43978a26997b 0x26fc5c44cbf890a 0x2fe23abc2f90eae 0xd7c2fa85b715ee))) (q (q (w 0x2bde2ed80050a26 0x193a05fc0bf110a 0x1764660c64b180a 0x32ae2ea8caa9987) (w 0xa94175897f1621 0x2fe05f845a9623 0x1d540828a110fc9 0x31f2508cb890e4e)) (q (w 0xd8c22140bf817e 0x26c62e389b086c7 0x18c22c7c58f0655 0x12944bd4cc595fa) (w 0x33261338280998f 0x4a409182a301ed 0x332e1838aee81ef 0x3222666c3ff09a9)))) (q (q (q (w 0x39c5c84c898022 0x321e0088c869723 0xe9c1fc88971911 0x2b4c2548c8a87f3) (w 0x321e44b8c869913 0xfe46438c8909b5 0x322611b859e87f3 0x321a4e7c49b139d)) (q (w 0x1942645c49b0942 0x321a667c3cb079a 0x10b2668c4a9093e 0x334e401842d85a2) (w 0x3356234846b114a 0x142a66bc06b06e5 0x10b266cc5e306b6 0x10da216c8a504ce))) (q (q (w 0xa9c4c788890e5e 0x200c216886d0baa 0xcdc19a846908d6 0x10b626e84db08f6) (w 0x99c66a8c6909a5 0x31ac450842d0fca 0x2224152898e8e5f 0x175421687e5020a)) (q (w 0x135623584d4885b 0x2284397842d10d9 0x1d5c436442d98d6 0x228419c8333054a) (w 0x22842fc872f98d6 0x174c657475798d6 0x1d5e63588a10eae 0x176c4548bbf1121)))))) (q (q (w 0xce419a87570bb2 0x1d5e4e48c6b1142 0x1d1a401c46519a5 0x32a42fe47478ba6) (w 0x2efe2fa85dd1112 0x1d3c63588a10e8e 0x2ac44104c698eae 0x1f9456c80ff0c1e)) (q (w 0x1ba450182fb0552 0x17640e48c970eca 0x1d1c4e882a510da 0x31ac45087570e9e) (w 0xad99152 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(20,1116992219900461081),(21,846777897163235461),(23,1044949476249747589),(25,9335151500565008548021),(27,193520556695584),(38,9408924972110560551113),(52,923348437818286213),(63,1860096054423994406),(79,27986337860),(80,579421832775745762476176982148),(93,22817177619),(95,1269827),(123,702645664308330628),(124,119996218070689492190355481),(126,77078208586999332232478817),(141,5132068673496882688476591332638882),(153,1720444884831576111),(154,9002857884217954836501),(160,9224371956933029240979),(166,1022575348155620111764062183445),(172,8892371093253319286929),(223,11544076420),(226,2150190453584585897408795909439492),(231,75264709141079201391853665),(235,186921540395033),(244,14794766160564486242338),(256,5132046387553528812584053972918417),(263,77077654936947802003226772),(267,9002839869819446263945),(268,1351821),(269,1098981675722277045),(277,170427658133519),(279,163281637883942),(281,128452426897000134244352014),(282,8633904988344181579921),(286,210564866326636),(292,76473561092628550025388180),(309,51177427936563469212387987541343764486),(315,12081062043),(317,38388006918203397829607477),(326,846777897163456660),(331,1139511872942522516),(334,1711554783766782029),(346,1270082716897075218),(347,77078097884006443591680159),(349,77078097798434203924390034),(351,135254360342735),(352,9298280537563423629379),(366,8633904977898619773073),(368,8633927506343123763357),(370,9335106447525364908189),(380,195719646969909),(384,14093884496543291498527),(408,136904834859075),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(421,13691822212),(425,1468220762757849094),(426,1468229558850871302),(433,9076798001593970188423),(435,1035941177416278150),(436,1035950524204638342),(439,1049453625632817305),(449,15053020595190753755202),(451,923326993851793540),(454,932334193106534532),(457,986377388634980484),(459,119860593524899),(466,1044947826982305928),(500,1585320400316006417),(508,8892344074954828513347),(510,22817759300),(529,2793593),(530,196819494387719),(534,123709018447939),(541,14899929286),(544,123709488226505),(550,127008023134409),(551,15827855906080488570906),(557,1884227),(559,3025536273206422511636),(570,138553499295900),(572,207264452165712),(576,307042983687519092713074475052),(588,4685909895567288565780),(605,9371954918370892693659),(609,15053047628335000698926),(614,12986944721041146249247),(618,1013431975909367965),(625,1884387),(638,77078245480483081605071047),(639,9408961004756541432034),(640,10330415389651463372805),(671,13429788193594314162220),(676,131957301805228),(677,76171219038350535755694252),(687,13503521126143398363182),(688,13503584177088541343790),(689,13503584176538181550126),(697,1080995317645164718),(698,1144046262788145326),(699,1144045712428351662),(703,1787965338231709700),(711,1085498917742166204),(728,1945622115810689074),(763,99512312578073),(766,16712007864),(767,12950091770787864870978),(792,139104060407996),(794,169328817643545),(808,140203706269886),(809,131401304367238),(811,14351864145614343290884),(812,8117414156583860076691),(813,14499438098204019703812),(814,14647012050793696116740),(815,563017027657572372),(816,14352044302795457003554),(817,14942159955973048942596),(818,15089733908562725355524),(819,27985281092),(820,7674638263315883761806),(821,208915598377011),(822,14499618255385133416482),(823,208915598884977),(824,3547445),(825,14020912673427993042964),(828,3350793),(832,24025817167),(833,3547409),(835,3252501),(838,3350807),(841,8892371093253386739848),(842,208924055150717),(843,3514649),(844,3547417),(847,3350811),(850,3514653),(851,3547421),(852,3547423),(856,3350817),(859,3449129),(860,3481897),(861,3547433),(862,126035017979635242799349786),(863,1720444884026376251),(864,14610298719827390726178),(865,14352044320389790793794),(866,14905446625006743552034),(867,15089914065743839068194),(868,14499618272979467206722),(870,196819493986351),(872,9408974517205159870566),(873,9335169515514481582200),(875,1391629878721413128),(876,68723503702036),(879,1715930835213123604),(880,2924855),(882,3137847),(884,3547447),(885,14942340130748496445506),(886,77078097884013042943230114),(887,15385134048311459332122),(892,3350845),(894,311992928758700115104102629406),(896,129202415255684),(897,3252551),(899,153933775577093),(901,1878068121400131634),(902,1896082519909613618),(903,14610298737421724516418),(904,3088741),(905,80273342496803),(906,344406634034364812308690808682165185249442),(908,14093884496543492988990),(909,80273342496875),(910,109960961769604),(913,27985068052),(914,169328347856916),(916,2941239),(918,4686035998005518450719),(919,1515587),(920,14020088513050473570349),(921,101165338624009),(922,1134987379439861884),(923,1143994578694602878),(924,1080944183911415920),(925,2555846082063747991168796903096350),(926,963850593599782998),(927,12987656376651138998304),(930,9150670547930928717944),(931,1603418372984152131),(932,2891897),(933,1035908187637710950),(936,3514711),(937,3449189),(938,3481957),(939,27716886595),(941,2941225),(943,3449191),(944,3481959),(948,9408979022454189424813),(951,684627416702812184),(952,14905473675745324285998),(954,38388006967750141026107440),(956,3022969),(957,3481969),(958,1008886589873487968),(960,77078245219249011094184093),(961,1860053722890649650),(962,810728206269186100),(963,657604719426961424),(964,1085496165540438178),(965,1139511872942645421),(966,1603450799382765588),(969,140202833797330),(970,8892371098750474723463),(974,1117012568181407864),(975,68727060529205),(977,981902380337037398),(978,9408893443614701092999),(981,1148535565542146073),(983,4686036006805436874800),(984,9335178535360402260172),(992,117658348077081),(994,544968543817842708),(999,3088743),(1011,66524480446484),(1025,68010231800560513066639410),(1026,59152633711422697768003349213020979234),(1041,711649014467035166),(1055,8855473082259450224692),(1057,1148536114828820639),(1079,233653469462564),(1091,563012079855247410),(1093,140200082014383),(1095,7564070390512772808840),(1097,66527702081572),(1098,1396143375564267558),(1100,136350046027801),(1101,860283745827127432),(1103,9002857885867424759941),(1105,1116972980930379896),(1107,1053944579265675409),(1109,76473561155678944808575138),(1154,2892057),(1155,1720444885033271358),(1156,1720444885033271327),(1157,508963387439456264),(1158,1148546560659128482),(1159,1720444882952806462),(1160,3416421),(1161,1098977826827378841),(1162,1148536116574019782),(1163,3383639),(1164,3383607),(1165,1720444885033295903),(1166,3416445),(1167,4612235510914549776416),(1168,4612235516962065334352),(1169,4612235516962065334304),(1170,421971238626495623837598853285389619216388),(1171,1053947328648847525),(1172,1071984270166614182),(1173,14093884496544566927422),(1174,140203706269907),(1175,66498963570875804693971084),(1176,22817726484),(1177,140202632470738),(1178,3383679),(1179,3137917),(1180,4686035996356855111709),(1181,3121521),(1182,4612235519711716933712),(1183,11363464594523139842073),(1184,134702322122872),(1185,1139546511787262172),(1186,1053947327709200543),(1187,196819964190790),(1188,572024231006421054),(1189,1148557009576755388),(1190,7674552683927042113669),(1191,75264635345071514888159356),(1192,2531613),(1193,1121530459982905456),(1194,140204712886453),(1195,3579091736498885148704),(1196,3088681),(1197,139104933036264),(1198,140202833838239),(1199,1121531563521925321),(1200,136905574113481),(1201,3449141),(1202,122408425186410819356295234),(1203,10603913283),(1204,3416405),(1205,436900846404632596),(1206,148568824826192081376132628492),(1207,3514721),(1208,139104933036216),(1209,3449173),(1210,24785488329527494355091468),(1211,1108009217821393055),(1212,1148557009576886460),(1213,122060220735623),(1214,69827377897575),(1215,136905372541112),(1216,9113790554088039424148),(1217,132506252443849),(1218,169328347742228),(1219,136905774579798),(1220,1468220762757849127),(1221,136905640345652),(1222,2150158270771006118241827568320546),(1223,136905573982392),(1224,1098988272590192726),(1225,139104663568436),(1226,134703597158452),(1227,7933005284632488460420),(1228,139104999932085),(1229,140200082014367),(1230,135256373649606),(1231,229256563884068),(1232,2531449),(1233,66524010545172),(1234,140202833338510),(1235,1139548159443640477),(1236,626471412987466033258678304930),(1237,140202162667679),(1238,262468376417292007190525165572),(1239,3416373),(1240,139102986592444),(1241,1139543211641512124),(1242,1139543210634739869),(1243,2793781),(1244,1535756613347213332),(1245,940872212773482898478650900508),(1246,186921540542484),(1247,3514709),(1248,102762605728286570249764868),(1249,25300713492),(1250,1148554810553671881),(1251,123709488152735),(1252,3383655),(1253,2941285),(1254,1720444882952871998),(1255,76472860116370793573269658),(1256,140204444647608),(1257,140202833739935),(1258,1053966021823094981),(1259,139100570386589),(1260,127007486173270),(1261,3121461),(1262,4612235486722340921369),(1263,3121529),(1264,169882936098876),(1265,208915598811196),(1266,110511187460241),(1267,110513267875985),(1268,169328817643556),(1269,2531625),(1270,169877768028196),(1271,1387154318989631508),(1272,13540387581146570522690),(1273,1148557009711120606),(1274,4686022485557972975654),(1275,138005219885271),(1276,2150098843603384418178676142686212),(1277,9335106447525834768546),(1278,210564866326588),(1279,12618144956902162448454),(1280,1139531116677685405),(1281,170428463489062),(1282,162731278073894),(1283,208915733127276),(1284,186923621056532),(1285,186922480082973),(1286,1121499673456427141),(1287,1013430876867526815),(1288,9408961006403727319107),(1289,136905708339381),(1290,208915733127228),(1291,4686035998005317124127),(1292,195720318058549),(1293,11879637126),(1294,12819161222),(1295,1711436586065731644),(1296,1053946228801650850),(1297,11678310534),(1298,12752126013),(1299,188022797295686),(1300,76171219038350535755956428),(1301,1148555905367113890),(1302,8633904985595402510493),(1303,12987016787982039646225),(1304,98966515687445),(1305,9408924972109419585712),(1306,22817431572),(1307,1531393201653710868),(1308,2548009),(1309,999903583431549085),(1310,1711436586065436741),(1311,23958536260),(1312,131954818130029),(1313,238048428572710),(1314,8117414171977157157004),(1315,169328347742233),(1316,119688342092277903713206338),(1317,208923115102330),(1318,170430946590758),(1319,563017029134024724),(1320,563017030879035412),(1321,1711554783767003156),(1322,226507784814612),(1323,103915996545052),(1324,38388006967749042118574128),(1325,229256563556412),(1326,4169459609949052469280),(1327,77078097884015242771832994),(1328,109961631965205),(1329,4563689480),(1330,169328347734041),(1331,900799097895395409),(1332,3088665),(1333,1121530463204991160),(1334,1720444882952634419),(1335,132503903371409),(1336,136905640345637),(1337,1148557009711120574),(1338,1771049578256566222856),(1339,1139544860908814523),(1340,963849490866053129),(1341,1540300898059345990),(1342,8117553784115361456276),(1343,855771350912098446),(1344,16712007833),(1345,68723033915421),(1346,123159664394265),(1347,139652339056665),(1348,238047488950308),(1349,195720317919268),(1350,186921540362265),(1351,1085498367650930864),(1352,8633932011592488337553),(1353,9408893423271118389393),(1354,631423777865834852740958331042),(1355,14093884496544566927454),(1356,17613853160286055090968586459025743899),(1357,1616862093402554430),(1358,1121530463808970936),(1359,1080995314960629904),(1360,136903627571381),(1361,3121509),(1362,9076811512392852299974),(1363,1108009218089869510),(1364,109960826658825),(1365,103915996954748),(1366,27649523732),(1367,1053946228331790493),(1368,9408965512753745215647),(1369,4686036006804967096358),(1370,2576140873485644109582156943425570),(1371,828761847171096613),(1372,25502392427),(1373,9187586568371612229816),(1374,34156213174254881468710950),(1375,4686036006804966998054),(1376,9002839869819446304901),(1377,132503903338671),(1378,139103322087625),(1379,563017030207643677),(1380,136904970150000),(1381,1139548161053663293),(1382,8892384589207250944159),(1383,123709488234655),(1384,196819494387782),(1385,132506252402895),(1386,123709018448029),(1387,123709756727453),(1388,1013379192975056963),(1389,12349284485),(1390,136905372786872),(1391,6936804533563037032601),(1392,8633923004391958503569),(1393,130304745865389),(1394,68727665008700),(1395,69827377963068),(1396,74357830281905343284166742),(1397,75564874335441879278280861),(1398,936859236700323909),(1399,572025880273731646),(1400,8120844308),(1401,126458199326803),(1402,22818234450),(1403,136904701452423),(1404,4686036006805302804528),(1405,8781690634858913120422),(1406,130307229188301),(1407,123709756727494),(1408,8892371099301170454694),(1409,12617973823),(1410,12348547133),(1411,14314948152665208881180),(1412,7674750854955969683591),(1413,1148555360443285615),(1414,196819964190758),(1415,8120885268),(1416,9335174026262209962165),(1417,196819494158374),(1418,1144034165945630846),(1419,1080947483116707864),(1420,71939277558301698171330705),(1421,1098981675520925859),(1422,16846143703),(1423,8892371098750475092104),(1424,131954818285617),(1425,8633904985596073623711),(1426,13135613107720949243972),(1427,1139539361270186146),(1428,208924121587772),(1429,7748489604918071411913246125047870),(1430,131957301944485),(1431,77078097884006443725979810),(1432,132503500660909),(1433,631423777607526361175199858847),(1434,1878104411056021572),(1435,27985420365),(1436,9335165024558030192821),(1437,1004420927826411550),(1438,1148557009710989502),(1439,1139539360934699170),(1440,1720545490481061935),(1441,1657393389933035568),(1442,103366442483775),(1443,9076838537839242789065),(1444,196819964190818),(1445,196821105123431),(1446,1585329197751574560),(1447,140204712845471),(1448,1720444883154198590),(1449,123314603042287727034376258),(1450,24025817158),(1451,2941049),(1452,12987079846073605947455),(1453,1270064574955225115),(1454,13423067161),(1455,9298163434072474353694),(1456,277330607474187983474303189008),(1457,1657386792661942349),(1458,138005219827910),(1459,118211393142943),(1460,229256563925028),(1461,10330320812410021150725),(1462,24025874535),(1463,1585320401255530527),(1464,77078356138430072796651682),(1465,9261364504478491115668),(1466,9408947493956988100806),(1467,1108007568553951303),(1468,229265086750755),(1469,208915598377019),(1470,195720317673477),(1471,170432825614374),(1472,1148557007630352543),(1473,208915598368797),(1474,202317723689008),(1475,19864616995),(1476,2785347),(1477,74357719596934553157574822),(1478,25503432811),(1479,3023129),(1480,968373436022988947),(1481,968373436358566035),(1482,1040453574143393993),(1483,186922479886361),(1484,13429788193594314162225),(1485,23891632164),(1486,1720444884026662943),(1487,1585336894333083680),(1488,9408979025752925774012),(1489,9408965508355497582782),(1490,1878102211830980676),(1491,229256563925060),(1492,1010265461698437987236273733664),(1493,828761848245624980),(1494,1148536116574019785),(1495,2433145),(1496,1148557009375109293),(1497,9150589481488032718968),(1498,1612345296145506342),(1499,1148557008100319422),(1500,19864510472),(1501,132503769120913),(1502,170432557203494),(1503,136905574121539),(1504,13429788193594314203185),(1505,1098979476296196124),(1506,7674750854955835465861),(1507,140200350449823),(1508,12752224305),(1509,208915598286893),(1510,9408924972660920287408),(1511,1612358493171146822),(1512,8855419053362740494448),(1513,66526963695648),(1514,23891640355),(1515,34156139337734041719144480),(1516,2515296122367639808584604935618594),(1517,210015244607582),(1518,2302073),(1519,1148550411634589886),(1520,208915598770267),(1521,8781695141208057897161),(1522,9408924972110828986569),(1523,108312969494662),(1524,8560194582591139020881),(1525,1333086381831946245),(1526,127008492937417),(1527,162730942341125),(1528,1004372544281583678),(1529,66523675000840),(1530,14430027871),(1531,9076766473647598149791),(1532,1044945627757215876),(1533,14429184071),(1534,9076843046387410583686),(1535,23689986068),(1536,1044949476451098822),(1537,208919893876844),(1538,1080995317645164735),(1539,631425893670513640128258957518),(1540,1052357245388019490694873538658),(1541,968389929234120836),(1542,7674764379501364314244),(1543,1720444885033402462),(1544,136905708437685),(1545,16711868597),(1546,968373432197234713),(1547,8117490733720443977873),(1548,140204444647656),(1549,262463237744553761984701734916),(1550,1612345298024800335),(1551,9408947483511157833926),(1552,77078097884011393944461510),(1553,22817218565),(1554,68727597588540),(1555,66526963810336),(1556,207264452165664),(1557,123709957988553),(1558,123708951306399),(1559,4686036006805302992976),(1560,8191282197671789592710),(1561,828761847507255429),(1562,905324692319182981),(1563,7379526390781773553808),(1564,235850747641876),(1565,9408924973760431661218),(1566,1035941177416278153),(1567,5172640920948995363429477946663074),(1568,828746454008995973),(1569,13577312604388260708369),(1570,63778253305456582278062212),(1571,9076847541189871214729),(1572,9187514494832574881926),(1573,101165338599559),(1574,14093884491596093440062),(1575,77077913385021817138618530),(1576,1720444882952634427),(1577,186922480082969),(1578,14093884496544566853711),(1579,8633923005492946550929),(1580,70729171056982813226320017),(1581,10478448724796764299284),(1582,195720318345252),(1583,572025880273862718),(1584,132506252460233),(1585,20804255779),(1586,2924665),(1587,8633923004393233539220),(1588,15570182211),(1589,991299),(1590,3088695),(1591,369328158350393373),(1592,1148539963522277535),(1593,136901613346868),(1594,15101288603),(1595,3473475),(1596,12987016787982039638033),(1597,3375225),(1598,2031683),(1599,1085491220154384585),(1600,66527702040644),(1601,74357719601440902302261449),(1602,1148555360108077278),(1603,119860593524803),(1604,8892402629995650343087),(1605,1013432526134935619),(1606,8120844356),(1607,981888634763567250),(1608,127008023134406),(1609,23891304501),(1610,139104060407965),(1611,24025817155),(1612,122060220784775),(1613,1121524413809606723),(1614,16711360660),(1615,196266047094820),(1616,136905573982361),(1617,2924853),(1618,139104933036185),(1619,36837196709913),(1621,1121499673456427156),(1622,233663133261891),(1624,1585320401456848921),(1625,139104932782233),(1626,1135044011805802563),(1627,1878068121400131637),(1628,136905574195431),(1629,616564870284824467341808296071),(1630,136905574121687),(1631,69825498636355),(1632,77078245480486929828659406),(1633,77078245493997728710770894),(1634,1139534415548489916),(1635,1013428127148531847),(1636,169328817643540),(1637,572025880273731615),(1638,1013431976714674377),(1639,140201759989950),(1640,1013432525396369475),(1643,7674750867053080682629),(1644,8781695141207319584934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754799,get4 s2754799 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754799 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20840828acf1111 0x280c15483070fca 0x1ba463588a10392 0x2b642a784f70eca) (w 0x22846398339066a 0x334426d4ad998d6 0x263c444810d1042 0x31ac450874715b2)) (q (w 0xcc43ab874f085a 0xcc663588a118d2 0x127c32283071041 0x1ed440184d308f6) (w 0x321c45486030e1a 0x99c2a685670aca 0x174c43688a51452 0x176c28785f50baa))) (q (q (w 0x134e19c8337112e 0x136c26e849f07f1 0x263c444810d1042 0x244417c886d0baa) (w 0x22443978c970eba 0xccc198889d09a6 0x10b463588a10672 0xce620f843c8663)) (q (w 0x2282160c2c11935 0xfe630c8c6b196a 0x10b664383f31109 0x31ac45085db08b5) (w 0x21b4133880288b7 0x16d42dc85d508c2 0x2fc216845b07f2 0x2fe1988c6b1142)))) (q (q (q (w 0xcc426b84630859 0x259a05fc0bf114a 0xf2c4448c87093e 0x2fe19880bf1916) (w 0xcc405f83ff1109 0xcc608285f6817f 0x2fc44682a70fca 0x17e41758b3887f3)) (q (w 0x2444649886d07f2 0x224464b82c10eba 0xb065df88850a26 0x31dc16085d31959) (w 0xfe617d817c8583 0x1422216c4210899 0xd6c2ee8bfd1976 0x1454509445b8a26))) (q (q (w 0x134e2ee82c1113a 0x17f41548ca70fc9 0x99c160889d0a2a 0x2272269c4d310da) (w 0x134c44482c11422 0xb0465f88a88583 0x134c44480bf111a 0x1a1c37940bf910a)) (q (w 0x1941e583728583 0x2fc63e44d38876 0x1a1e5118504817f 0x4a2386c40b06f5) (w 0xe2425f472f80ca 0x1d5e10b81268e8f 0xb0a3f2c4a30c95 0xbdc14a48038286))))) (q (q (q (q (w 0xbc1d7834a9043 0xd94605489186e2 0x22962f1843b087a 0x140a454c0350695) (w 0x177c28549678bbe 0xc144c64a118aca 0x180c4914a2985fe 0x2c661fb8b1895b3)) (q (w 0x2efe06680e10cc9 0x2c00880150edd 0x107c4e74c0b8fe6 0xaf40a249cf88c6) (w 0xfcc1ff801098d3 0x31ce15c81fc98d7 0x31de317862b043e 0x2f46475800b17a1))) (q (q (w 0x307e2f0841f183d 0x1882634cc6902f5 0x321e3018c7d85a2 0x18b2645c2cf0c41) (w 0x324e2db85c505e2 0x325e362810f0cc5 0x15ca64dc2090c49 0x9fa653c24707b6)) (q (w 0x24744d782cf1936 0x32a61dc83549937 0x13b2656c48d0991 0x153c27c4caf8a62) (w 0x39c0778712996b 0x29a6534811c8e27 0xdea65dc99f0f21 0x17408e4cbf881e)))) (q (q (q (w 0xa8c17588aa99a3 0x22ae2eb88570336 0x2172669c5e317f9 0x13e42a788450a2a) (w 0x214266ac1a3033e 0x10ec1a6835b09f6 0x2724424881b094a 0x17b43c7810501fe)) (q (w 0x22ac3ef81a3033e 0x215c588481b908a 0x206e422881b10c2 0x17f2455c1050fbd) (w 0xa9459f4b11854a 0x213266dc8570336 0x21243ef881b182a 0x29ca40dc7df020a))) (q (q (w 0x33762b28c158bbe 0x218240dc2a31035 0x336e66d8cdf8bda 0x2e1c12582eb064d) (w 0x318c17d86bb1036 0x206e66d879b0dd2 0x263a66dc191145d 0x110a670c5d5054e)) (q (w 0x339632a8ce38b8e 0x2e1c17d824b0659 0x339e37486bb18c6 0x684674c4190e15) (w 0x27444344ceb8346 0x13b43a789c919aa 0x214442e82a50a62 0x68c0ce85130a2a)))))) (q (q (q (q (q (w 0x21142ea881b10ca 0x68c0cf8cb499db 0x2c466768b10996b 0x33b630184850c79) (w 0x193a677c5d91425 0x2c4466f4cf18bbe 0x33d6226884499e7 0x10ec1d283d70021)) (q (w 0x2884148871300ca 0x66c28185090482 0x16e415185e310ae 0x33d420f85cb0b9e) (w 0x32ec2f443a586b6 0x144442e87138a62 0x2c44430819d074a 0xe96422881b10ca))) (q (q (w 0x14c42f4871117a9 0x2c44430881b10ca 0x154531471190ba 0x102c1b88b1f0686) (w 0x1c442888029109a 0xe943ef884506b6 0x24c2014cb110862 0x2ee402a8121018a)) (q (w 0x1e6c3c886bb12d2 0xa8c58888610bda 0xa442481050fbe 0xe962988bd48053) (w 0x2cc4510890d1585 0x106c3854711989e 0xd4c38286c90c0a 0x20f400081a10862)))) (q (q (q (w 0x24445ea853b10aa 0xf0440d88650f22 0x1e3c4e484fb09f2 0xa442881a319e6) (w 0x27c42b04001833e 0x20f40f286030c0a 0x2f54298853b10aa 0x206c43287911222)) (q (w 0x272427d84f90782 0x21440d18cf30f1e 0x2124675819f0052 0x667987910002) (w 0x2142014c24b170d 0x17642ed8869196a 0x13fe2b284fe83cb 0xc9a40dc5151089))) (q (q (w 0xb1417d824b0552 0x1ad44438c63140a 0x18640d0819f16f2 0x206c42e80011072) (w 0x186c276483d9502 0x19c44888ceb04fe 0x6842f6879b0f22 0x441c81a3033a)) (q (w 0x2f5241ec83d10c2 0x6740d0827f0c36 0x24444d780011072 0x20f43718ceb0dc6) (w 0x2684532483d9156 0xed41108548909b 0x21563188163076b 0x318c17d80290655))))) (q (q (q (q (w 0x19c413f82c50d76 0x20e40ce85eb0f36 0x68448c88610002 0x2112014c86118f6) (w 0x1d7465a88510a26 0x1804307870b10d2 0x2c9a385c1a30342 0x15343168a730626)) (q (w 0x13e40f2852f10d2 0x1d643b28bd519aa 0x2114289885119ce 0x67c40d885d0e16) (w 0x10640d188570336 0x20f443280290ba6 0x1f7c15480290bfa 0x18ba014c029020a))) (q (q (w 0x19c43b2419b88da 0x1c2e2b68b2683cb 0x10a241ec3cb09b9 0x143c27f4869936e) (w 0x1541a6837689ff 0x13bc0ed84fb0686 0x16dc422845b10a2 0x272435c87550bea)) (q (w 0x1f7c52386d50db6 0x215c0cf85fd0552 0x21242ee81a3033a 0x215e00088390052) (w 0x221e0008a651071 0x219240dc81b10ad 0x206c42e85d3074a 0x212242bc6db0eaa)))) (q (q (q (w 0x215e42b8029197a 0x2f54428857d09f1 0x67c0ec88450a26 0x206c42e81a3033a) (w 0x1d5435c86d51392 0xcba0d1c8570db6 0x9fc0ec82c50496 0x21941d287590d76)) (q (w 0x6840cf82a9194a 0xa442485dd033a 0x441c881b10ba 0x221c3ef40298346) (w 0x2ee2014c1a30052 0x21840918055175e 0x68414180c50052 0x6760008839033a))) (q (q (w 0x26bc3c8802919bd 0x1540ed419d833a 0xa44268860833f 0x6743ef80011072) (w 0xa62348cc48003 0x67633882c504fd 0x166a0d0c2f11369 0xb1419741a38a5e)) (q (w 0x1f7e1d688a8874b 0x2f0240dc5d312f1 0x17644b845818b02 0x3f62ef80fc9073) (w 0x2aea0e7c5db039d 0x17744bb48458bb6 0x21362ec864e9093 0x2e82428c00d1891))))))) (q (q (q (q (q (q (w 0xa9414b48578c1e 0x21862ef8a9490bb 0x2ce2432c5e1180d 0x175c01948878b66) (w 0xaee2e082ba8067 0x142a08dc5d70235 0x2182283c5070b7e 0x30415d450b8716)) (q (w 0x16fe2eb8c3e8577 0xd61bb803517f1 0xbe2430c1b51345 0x2aa43f442f989c2) (w 0xbe663282f89153 0xab405a842513f1 0x764141827f044a 0x1ba435d86711406))) (q (q (w 0x22ae00081c904ce 0x22ac0ec820304fd 0x72413386bb0ce2 0x8c411781d89157) (w 0x8be5b681c90d9a 0x9421280b50cc5 0x26bc488828309de 0x138405f82670d6a)) (q (w 0xa0a4dac001036a 0x99c33888ab003a 0x10742d849f1817e 0x15f45cc86630c0a) (w 0x13b440280210742 0xf44f8875909de 0x1d9c4da81db03b2 0x1a0405f86c50cc2)))) (q (q (q (w 0x8bc27081c909f6 0x2db429081b504ce 0x26b42d849f98002 0x41d084810c0e) (w 0x183420d85b094c7 0x15f410289f914c6 0x27c43ac84ef09da 0x2db42908681017e)) (q (w 0x13ec0ed803d03b2 0xa0a306c4e10392 0x1640ed4a638376 0x26dc14340598396) (w 0x72e31682c50852 0x269e3088467134d 0x13ba532c3af0c61 0x293a54ac2831946))) (q (q (w 0xa82527c5a90b5e 0x13e2157c2ad055e 0x89c1128a4d949a 0x2aa63078cf0844f) (w 0xbd62a182f50c61 0x2aee178846d10a9 0x24744b48a3d084d 0x158e11685629587)) (q (w 0x432b868501c5 0x2c460778c408d0b 0x233258fc0e70249 0x20da243c48d090e) (w 0x121e2438827090a 0x1ff259cc5710ca9 0x1ef23dfc7bf0322 0x1efe3df81850316))))) (q (q (q (q (w 0x1e1a5bcc3eb116d 0x1f44008800b002a 0x20f641e84d6970f 0x414084810f0d09) (w 0x2e8625184429733 0x169c62a4bb98bc2 0x2ac618a8ab09783 0x135c562849d0f45)) (q (w 0x1e325eac8ad117e 0x1e443388c079222 0x1c4a61fc5ed0f36 0x8746394c41836a) (w 0x5ec0ae815f0486 0x104088415d82fa 0x14421d421d8542 0x313e025843a9893))) (q (q (w 0x4c00384a51149 0xe8429a898c800f 0x315600084ef09da 0x2a9e2f1835b154d) (w 0x318e304848f0c79 0x2a632c70906a9 0x256a203c40707f6 0x454c495b8bba)) (q (w 0x2ad60008ab49533 0x712135c00104d5 0x440241c58002 0x195e0008656900b) (w 0x196a001c0010005 0x44d6465b8002 0x19960008664935b 0x198a32ec0010cb9)))) (q (q (q (w 0x436246638002 0x1b1e00086c68d8b 0x1982360c0010d81 0x433646618002) (w 0x7a600081e88cdb 0x26ea4e0c0011381 0x44c649bb8002 0x2d860008b60931b)) (q (w 0x2f6207cc00101f1 0x437e4bd98002 0x15fe000857e8dfb 0x28a260dc0011835) (w 0x45df4a298002 0x60008c96977f 0x228a25ec4510979 0x5ca639c0e501d6))) (q (q (w 0x114425f403f807e 0x31ee33186c482e7 0x19d264bcbbf0705 0x176c4734cb58cae) (w 0x443be4cbb8bb2 0x331646980150016 0xcba66ac6650705 0xd444e04cdf955e)) (q (w 0x302a673c68109f6 0x29cc675c45107ae 0x25e44aa83b30dda 0x1f845b882eb0bae) (w 0x339a5d8cbb10fe6 0xa544b489c9018a 0x6b40db87910f1e 0x1fac0e488930bda)))))) (q (q (q (q (q (w 0x170c2ec85e10fee 0x33743f784e11762 0x1f843f887f316e2 0xbac2eb89790a5e) (w 0x15bc2288c0a9763 0xecc2ef8a73167a 0xbac2eb897912aa 0x29cc6758b3c99cf)) (q (w 0x175c4bc89550766 0x4d42144ceb85d6 0x1e4435d896903b2 0x92c2f681c90f36) (w 0xbac2eb84190656 0x1fdc2f087eb0b86 0x339c3f78ceb0bb2 0x339e08687dc826b))) (q (q (w 0x2bc2675c135062a 0x12cc6054af1818a 0x33c62f089f308a2 0xecc6788ceb0fd5) (w 0xbac2eb897912aa 0x17b43e78b6c99e3 0x21945a387e88f9f 0x2af2679c38f083e)) (q (w 0x2b427081c9162e 0x15bc1e683db0fde 0x33ac3f58cf31816 0x33c42a686470c92) (w 0x4d448682150442 0xecc2978bb10fea 0x175c175895512f2 0x299209ac7e10fe6)))) (q (q (q (w 0x18442394647875a 0x1c92532c62d0c62 0x1c2c5394bb184ce 0x30422e81448e17) (w 0x22941b3843a8183 0x229c03c80a888bb 0x8541954ceb80ce 0xa8c61a421f843e)) (q (w 0x18f41dd858299e3 0x1dec3c789350aaa 0x2d43424cf38f2e 0x120c23e870e8d0b) (w 0x26bc06f867288fb 0x17341614483923a 0x1ed2339c5c50b9b 0x72431f81d90d6e))) (q (q (w 0x22d235bc6030a9e 0xc842fe8cf58a26 0x19c44b48a3699ef 0x23ba51bc79b0f22) (w 0x288c2864cf990c2 0x36409287f299f7 0x33dc67c4cfd818a 0x166a67cc32119fa)) (q (w 0x33f629385290816 0x33fe3e8826111d5 0x23da680c1c11409 0x6d40ef4bf197e2) (w 0x141402885029a07 0x302a682c52b0a52 0x23140948d07820a 0xe441c583650096))))) (q (q (q (q (w 0x26741474d09872a 0x76408281ad0f46 0x302c2f6879b0d76 0x14340e080490252) (w 0xe2c294824b1a12 0x23bc29583950722 0x342e0628b0e9a13 0x1fca684cd0910f5)) (q (w 0x23140828d0d8252 0x33ec45a836d06b6 0x1a1c29581f70a52 0xc8429581f70a52) (w 0x33e4190831f1a12 0x342c462468799ee 0x1a1c2d985e30522 0x33dc477831f0642))) (q (q (w 0x6fa343ccf910f6 0x342c1464cfb83e2 0x110a67dc00519f6 0x11ec67d87a306ca) (w 0xe541c8838b15de 0x290c3cd4cfb85f6 0xd9428681c10bde 0x290e477852b0a52)) (q (w 0x20bc521810d1189 0xbec67d88f7062a 0x99467b88ef0642 0x23cc67c887b0b9e) (w 0x14b418f85bb0c5a 0x290e34385c30a4e 0x10f267dc02b1865 0x3fc417831517e2)))) (q (q (q (w 0xe2c67d8c0b05f6 0x173c2e183950722 0xc7c2dd862d11e6 0x290c38085270a5a) (w 0x33e443d868704e6 0x2fc61908cf711de 0x23140828c330fe5 0x290c380802b17e2)) (q (w 0x33e443d868704e6 0x1e6a343c31f0642 0x227a521c5ed1512 0x18b244fc5b30b86) (w 0x2a26293852d0bae 0x20ba5f8cb0f11dd 0x33de18a8c33821a 0x170c67cc1bf051d))) (q (q (w 0x33ec0f885d50bf2 0x77267dc321063e 0x7244acc5ed12b2 0x23bc09480551a13) (w 0x237c190824b19f6 0x28e40ee4cfb8d0e 0x92c02a81c91406 0x1a1c46f82fb0252)) (q (w 0x28e61908cfb10f6 0xa0a67dc5d30c59 0x27b613381c913da 0x18fa687c1c91405) (w 0x16e42214d11956a 0x153c02e8cfe9a27 0x23dc0e48c5f03ba 0x1aec17d824b062a)))))))) (q (q (q (q (q (q (q (w 0x28e460585ed0f36 0x237c1c58391072a 0x3fc4174cff8d0e 0x28e46058cff1a2b) (w 0x33fe1c58391072a 0x2182495c6031255 0x2a2443d8d1781b2 0x28e4605831f1a33)) (q (w 0x346e1c58391072a 0x33fe68d8cff11e5 0x301a3d7c54f0f5d 0xc5468a4c07935e) (w 0xe5451c8c0b1a37 0x1ebc47b838b0722 0x1a1c46f82fb0496 0x149c2968cfa9a3b))) (q (q (w 0x21ec5068cf899f7 0x24641508d0f04ca 0x7c40e481dd0d66 0x27b2506c05d05f6) (w 0x175443d81b501b2 0x23ac1308b87141a 0x302c190824b1a3a 0xe2c1c883951472)) (q (w 0x33ec479868711be 0xc7e18f8cff11de 0x1932343c5391319 0x342c14949ed8bb2) (w 0x6b40da887b0546 0x1fcc506c24b1486 0x178446281c9020a 0x23bc32685b30b86)))) (q (q (q (w 0x14b4294831f13da 0x33e60e481dc9473 0x1aec125812900aa 0x22aa67fc5e70f36) (w 0x1aec4e481b517de 0x17dc3cd878f10f6 0x92c67f8c0b0bd2 0xe5427088970a3a)) (q (w 0x2f3a455c38b0722 0x23ac28b8379069a 0x1f4445a8261081a 0x23dc279805500ba) (w 0x2fbe2f28b571472 0x234c68480551a1a 0x3422455c24b1156 0x2fa25f7c24b17de))) (q (q (w 0x153c5e78589069a 0x22d413088eb0a2e 0x77c02a805d0fa2 0x1aec4e4877b0686) (w 0x1e3c3cb81b505f2 0x17dc2f4887b0f36 0x13cc1258bef198a 0xe441ca8a3911ee)) (q (w 0x290a17cc5e50716 0xa8c43d81c9036a 0x92c45582f90fe6 0x83416486c485f3) (w 0x9fc27689b5045e 0x1acc4d789111392 0x23cc0da81d90d6a 0x33ec43d81c904ce))))) (q (q (q (q (w 0x14741258323054a 0x8344fc422f89c2 0x99c687827f05fe 0x1acc4e48919135e) (w 0x6d435a891109da 0x28e447b88ab89c2 0x26d40e481d8936b 0x13b24dac24b036a)) (q (w 0x2a843d14be9993e 0x2a861c58391072a 0x8bc55089b510f5 0x33ea117c2f911de) (w 0xbe60fb88f31556 0xbe455f8ac90bf9 0x92c0e48a3911ee 0x182c1368ce89543))) (q (q (w 0x156c1a8865d0d82 0x27240848b0d09f6 0x1e443c781b70362 0x14740e485ed1486) (w 0x23dc12584e1112e 0x2a84477822f1472 0x72445581d89543 0x2a8443d8abf836a)) (q (w 0x28e651c88f70496 0x341a550c24b157d 0x28e44da887b0546 0xe541c8838b045e) (w 0x23cc5558a88845f 0x286c28249b583ee 0x14ac2948af70a26 0x28e611788df0bb6)))) (q (q (q (w 0x9fa544c9af148d 0x6d413381df13d6 0x28e651c88b497df 0x231264fc5df0c99) (w 0x1740ee4ce9820a 0x4142fb887a99ff 0x92c0e08a051a0f 0x31963328c649a13)) (q (w 0x302c45a835b19d1 0x237c1c58391072a 0x129468a4d0d845e 0x14346248a229a3b) (w 0x4143d185e31a3a 0x237c29581f71a1a 0xe546058529045e 0x22d2624c38b0722))) (q (q (w 0x14a42f1850d06b6 0x33a411788df0a56 0x1aec6248cc51a12 0x28e447785ed0f36) (w 0xe2c1c883951816 0x24744b48a529893 0x34166828a2294a7 0x17b44778cf51501)) (q (w 0x3426624822f11be 0x23ca686c5111169 0x33f43168cc504f6 0x14b40e9827f058a) (w 0xe441ca86710a4e 0x22d45f188c50716 0x237c294852b0f36 0x2834133834d045e)))))) (q (q (q (q (q (w 0x141c2d985df11ee 0x2f8c46285051252 0x2a044778d03116a 0x1aec294852b1892) (w 0x8bc46f8d090f36 0x1aec1258d010496 0x23ca1c5cd090f36 0x9fc162862d1882)) (q (w 0x14142d98267036a 0x23bc1c588eb1a02 0x14a4296824b1502 0x8bc46f852b0a4e) (w 0x1e6c33886bb1892 0x33432d438b9a12 0x237a1cac05f0cee 0x9fa494c22f1a1a))) (q (q (w 0x33f61628a0d836a 0x34063cd86bb1409 0x74c4c2801d0729 0x26c3388113112e) (w 0x7c41318d01038e 0xe2c3cd892903ee 0x340c1258c491a12 0x34243cd86bb0496)) (q (w 0x7c6682850483a7 0xcf21c5c04f0301 0xa8c42d8adb163e 0x74c43d43959892) (w 0xe2c4174395872a 0x245c513810d08f6 0xd3418f8d090f1e 0x237c1ca8365118a)))) (q (q (q (w 0x2854555431f845e 0x2bd4148438b858a 0x23dc46284190716 0x16cc2e185df0bc6) (w 0x22d21cac2a303ee 0x10a44628417089a 0x25a451c88ef1a16 0x8bc46f8d090f22)) (q (w 0x288c0248121018a 0x25a448e83950a1a 0x342443d87910546 0x14ac0fb852903a6) (w 0xc7c11788df1892 0x3ac072833c83a7 0xeec66a422f8246 0x24d453682a0863f))) (q (q (w 0xe563cd878f0dd2 0x2c4a282c4b70ca9 0x8342764435886a 0x17843f2485b840e) (w 0xde23f2c5290a5a 0x1994384437980da 0x32d402f492986a6 0x27245da82a0942b)) (q (w 0x170c1474a398dd2 0x14421f4a6d8b66 0x2ed62a9898c80a3 0x1d6e502875b1619) (w 0x14a42ec831d0c99 0x7c2624c52d19f6 0x2d2c46f81f18bb6 0x6d414386d51392))))) (q (q (q (q (w 0x21ec3f9881101a2 0x7dc17c82a905e2 0x74c2ce88eb0a56 0x33ec16285270a52) (w 0xbe64798c4911ee 0x6d462e89cb13f1 0x7dc29481f09397 0xb244e541f18a56)) (q (w 0x272e298879f059e 0xa9443d81f111be 0x3126301861e83e3 0x167447581f105f1) (w 0x17f4293852903a6 0x343a17cccf503e3 0x37c14086d51232 0x20440e9832d05f6))) (q (q (w 0xbc416282f911be 0x33ec175887b04ce 0x340620c8868996b 0x2c7c5888c4b0e01) (w 0x340e12a8af89623 0x13e2564cac903e1 0x24443af8c5d03a2 0x296652c87b30f6a)) (q (w 0x1ea44e487531811 0x1ea627087a10f4e 0xcb2370c6e11a1d 0x1b8462e4c0983a6) (w 0x14c460482fb036a 0x21ec17c88df1592 0x32d447985f90baa 0x74c1d28ab285f3)))) (q (q (q (w 0x23dc46f8ac90392 0x23cc17c85d90bb6 0x14cc4c642f9996a 0x27245a546e18a6a) (w 0x32d656d88a49813 0xaa418a8d150fe5 0xbe42f888f70c9a 0x17c6294852d03e2)) (q (w 0x33ea67accf511bd 0x2d2c4798765033a 0x6d413385f11396 0x33d417c82a510f6) (w 0xd9a0cecac903e2 0x6d4657404f809e 0x34342ce41f189c2 0x6d468342f98a52))) (q (q (w 0x103c3e8805d03b6 0x2b2620588b48be3 0x74c29382f911d5 0x22d40e485f085f3) (w 0x1e6c35d88df0b3e 0x149c29481d30bce 0x67447788d311d6 0x14a4564859e8be3)) (q (w 0xbe42f881d30a4e 0x2b9a17cc7f311d6 0x17c60ce88ef058a 0x2b2608180fb1249) (w 0x18f2657c26904fd 0x1d9a67ac4890ab2 0xd1c27747678cc2 0x124c1c14cfb836e))))))) (q (q (q (q (q (q (w 0x20440688cc89a0b 0x21ec68c82c505e2 0x6744778619136a 0x34260e386649a0f) (w 0x3436301891d0cdd 0x19c43c88d0711e6 0x1fcc17c85ef0f36 0x317217cc19d11de)) (q (w 0x23ca683cb0d03a2 0x25bc2644d1595ce 0x1b040e3865c9a33 0x1fcc3f28ce89a3b) (w 0x33a646982f911ee 0x141268fc115161d 0x20bc68f88c50bc2 0x14a429684c90312))) (q (q (w 0x1e644b7819d11de 0x14160ce88ef0bde 0x141418a8cb1105d 0x1e644b782f911ee) (w 0x23bc67487f30bde 0x346c32a4505833a 0x11ec08288c50bc2 0x23dc294852d0a0a)) (q (w 0x187a17cc7f305f2 0x2a5a282c6070592 0x8142c147f38c06 0x67468588ee99d3) (w 0x346e15181249a17 0x342e6858d1f85f2 0x20ba690c2c50519 0x348e23d84a51212)))) (q (q (q (w 0x4a456d8c4f0e01 0x231458f8d2305f2 0x1e3c49a82a31a16 0x23bc17c89b50bd2) (w 0x11b464a4d23833a 0x2fc60ce8bf09a4b 0x99c0ce87c511dd 0x25da693cd2310f6)) (q (w 0xc6c2d989778b72 0x349c162832b0c5a 0x204406f8bf1118a 0x7ec0fb852d1a4a) (w 0x21ec31b81d30a4e 0x19c450641fb9a46 0x99c2f485278f36 0x34960ce88ef17e3))) (q (q (w 0x1543628b4103bd 0x33407081230cc6 0x225c28e80c504fa 0x1e6c35d86e905f2) (w 0x23bc2f4878f126a 0x71c0cf4d27833a 0x31413e8d270246 0x17a43cd86bb05f2)) (q (w 0x6d44c2819d11de 0x21ec2f4879b0ce2 0xb240ce88ef1a46 0x1e4448e8621059e) (w 0x7ec47986030bd2 0x23bc4698d2310f6 0x12ac61941fb833a 0x234c2948cf70ca2))))) (q (q (q (q (w 0x2312479c1fb11ee 0x7ec47b88f30fca 0x17c45a241fb91a6 0x67447781d315de) (w 0x12144da82f90546 0x13e22f8c1fb11ee 0x153c54b87e58b4a 0xbec5128d2491a7)) (q (w 0x23ce2f8887b03a6 0x144447581b518a9 0x141c45a88970a3a 0x182c46f834d0782) (w 0x7040e189ff0b4a 0x190c5a886411a1e 0x14a44798a03121e 0x24443cd86e9090a))) (q (q (w 0x1e3c49a89170f22 0x21ec0fd88f70bde 0x14760ce88ef0be2 0x19722f8cd0b10f5) (w 0x33f45e34897821e 0x1e6c338826703a6 0x17c42f6810d105e 0x147628e819d11de)) (q (w 0x13e22f8c5b30c59 0x1a2a475c2290462 0x2042479c21d0006 0x25c380882f14fe) (w 0x194035818b0322 0x7dc4f281230fa2 0xe460fd82f90722 0x3b440881910991)))) (q (q (q (w 0x7ec58887d11a3e 0x1e644b782f90546 0x1c060ce88ef0bde 0x72446f85e31715) (w 0x14ae29585290382 0x1f462f781851851 0x19c413380c50e49 0x23bc417c5ed0f36)) (q (w 0x26d6380887b033a 0x280c17d83910991 0x1ba428e88c50a56 0x1e644b789b50f36) (w 0x67447781fb0bda 0x162a0fdc70110f6 0x22d21c8c253041a 0x27c40ed41fb83f6))) (q (q (w 0x237a380c1b509c2 0xd341ad85ad09f6 0x2314295843b0542 0x14ae0fd847b0a3a) (w 0x2314294852d1745 0x7ee0fd847b0a3a 0x7ec47b838b0649 0xbe415181d303ee)) (q (w 0xbec29588b483ef 0x1e4448e81f705f3 0x1e6c374878f1392 0x7de0ce88ef0bde) (w 0xbe20e9c1d30655 0x1e3c4e4879b0dd2 0xbe60ce88ef0bda 0x23dc16282f11a29)))))) (q (q (q (q (q (w 0x23bc17c81fb03a6 0x37c5d841d3833a 0x1e6c33881d31022 0x23bc0fb887b0bda) (w 0x38432e419d833a 0x7de1e0858883a7 0xd5401e804503b9 0xf141dd8588808b)) (q (w 0x10dc021868483f7 0x17b43c789170832 0x32a40fb42f9817e 0x10c3328709008a) (w 0x1e6c35d8419086e 0x1e5c3bd878f122e 0x11605f81090bda 0x2b920fbc345084d))) (q (q (w 0x148466a43558c0a 0x77a28ecb6d0212 0x1bec185452980ba 0xce17580328a57) (w 0x1bd2296c3151551 0x1bd616b81e983d2 0x2cba37dc0150f09 0x1bea15bc2b705da)) (q (w 0xca2408c00b0022 0x14441bb487b8556 0x1bee00586fa86ef 0x22d6288840b06e1) (w 0x2f42462c51106e1 0x9b436248df87fe 0x2db43c181b10ab6 0x23be4e484e11126)))) (q (q (q (w 0x160c60585410fe9 0x319465483b70782 0x196c331870511de 0x1804308852f0212) (w 0xbac4cc87fb0c62 0x2fc3f187f9026a 0x19439a48f78086 0x27c609480e7136b)) (q (w 0x22ec53fccf1024a 0x112019c2a30066 0x1e5c3bd85890a9e 0x1bea022c3470bda) (w 0x11444187a5093a 0xf7c20687c304aa 0x2b1443e84dd107a 0x21c4440898309ae))) (q (q (w 0x41447b803310ea 0x245c21b87970ef6 0xd1c20c85ed0f1e 0x9541f74033833a) (w 0x1bee175832e808b 0x1bec481899b1069 0x4d43fd47a58546 0x2faa4cdc7e30ff2)) (q (w 0x8c0ef4aa9803a 0x148c3c14023803a 0x14445084b118a4a 0xe0c30488ee9423) (w 0x76c1a284e918ca 0x23be3318665084e 0x1b025a2c1c918c9 0x2bbc5c182d30462))))) (q (q (q (q (w 0x23da5c5cae7181e 0x245c21b87970ef6 0x25a421380250f1e 0x2c3c20c85ed0f22) (w 0x4143f8861904f2 0x2e8e12686c091ef 0x23bc150805f04da 0x2fc32d86770cba)) (q (w 0xbec4a281ff168a 0x67405f824b0656 0xa840a283f88cef 0xa54132827104e6) (w 0x19dc5a281d9035a 0x118c60583b70952 0x1fb43ee88f708d2 0x1aec37487f10fc2))) (q (q (w 0x9434281490f36 0x10c3c88969084e 0x2d405f8419086e 0x31408682eb0bae) (w 0x245c0828279161e 0x1bea0a2c5ed0f1e 0x1ccc0ef43f98546 0xa340d683f90496)) (q (w 0x31417581450546 0x17b43cd86bb161e 0x1fc45c587f8828b 0x1a1432e81451a36) (w 0x109c21b80250086 0x25a448e8917126a 0x17b43c8878f016a 0x31408280bf0832)))) (q (q (q (w 0xc020a2c279161e 0x16040ef43018c16 0x30b423188108b03 0x18644388033158a) (w 0x21d4086881f10f2 0x109c0a28677833a 0x17b43c889690832 0x2960528a148df7)) (q (w 0x80c105873383be 0x182c322420b817e 0xf0c10582d705fe 0x1bcc6548c650782) (w 0x9fc408c0bf0cba 0x99c30c81b50c1a 0x23de17f8c5091df 0x2d1613381af1249))) (q (q (w 0x1abc086819711dd 0x3345df865d0e12 0x2fc58780df01c2 0x1a0c33886bb020a) (w 0x10c49a89c90f36 0x17b43c78917086e 0x319237dc6fb0832 0xa6c3c184f51552)) (q (w 0x2bbc60783c1053e 0x2c3c44080b50c06 0x1e6c35d8145017e 0x245c21b8043126a) (w 0x1bec20c85ed0f1e 0x148460788f0828b 0xb3c18286c091df 0x7244084b8b95de))))))))) (q (q (q (q (q (q (q (q (w 0x65c16b820303b2 0x23dc5a2827f1716 0x197438486af0de6 0x2c3c06f80e1177e) (w 0x23bc08682670212 0x10dc02186fb028a 0x19c43418917126a 0x1e6c3c786e90d76)) (q (w 0x41405f84190bda 0x32a45a583f0828b 0x13140c883b90736 0x1324384871f084e) (w 0x25a405f86850cca 0x1e644b789c90f22 0x1e3c48b84370086 0x1bee05a84190bce))) (q (q (w 0x1bec408c025084d 0x1e444b48105161e 0x5160a285e70832 0x1bee30582ad0c81) (w 0xa7c16b820303b1 0x190c1e08c6491df 0x9fc5c588ef1a1e 0x197437988f7168a)) (q (w 0x99c0848b0f01c2 0x1ba405f81451416 0x25a43cd86710d76 0x10c49a8bdb0f22) (w 0x179c3c78917086e 0x93c36041458832 0x9445d148ef84a6 0x88c50a81da84a3)))) (q (q (q (w 0x2fc32e86c104a2 0x2e2e1648cae8447 0x2e8e30382cb0c45 0x21f443888b510ed) (w 0x95a5f5c34310ea 0x95e1f680a38146 0x11612b80450b05 0x762052c0a503b9)) (q (w 0x71605f81c50446 0x2612052c0bf0149 0x11212bc0e10366 0xabc111404580ea) (w 0x2fc3994c338406 0x1ccc0ea80a28e67 0xac43c184e50b06 0xb5c0f382af0147))) (q (q (w 0xf041e1820b00ea 0x31946548197068a 0x6d4306827f084e 0x106413389c912d2) (w 0x1abc33e86650e12 0x2fc32e86f30d9e 0x88c39946cf81be 0x1d416481970786)) (q (w 0x9fc64d8c651952 0x1b3c0da860d166e 0x19f4357893101be 0x95c332865d0e12) (w 0x2fc20c82671622 0x43c0868109020a 0x1a0c33886bb0dd2 0x27243c889690f36))))) (q (q (q (q (w 0x17b43cb877b0f1e 0x1fc43d288788787 0x1fe44f287d68d9f 0x19dc4404c519176) (w 0x4144cd81210546 0x10dc1e18b0f018a 0x109c0a2878f122e 0x10642f6879112d2)) (q (w 0xf0c0194c9b80aa 0x17b43c78917086e 0x15845b640338832 0x1586332877318ca) (w 0xace15082b30f05 0x32be13681d109ce 0x11a460583f90ced 0x3140828c5108c6))) (q (q (w 0x245c21b83c3161e 0x19de20c85ed0f1e 0x1fb443a83f911b1 0x1b3c33b803298a3) (w 0x245c21b83c318a2 0x51420c85ed0f1e 0x188a019c105021a 0x290c30284e9029a)) (q (w 0x272463281c90a3a 0x1b0228ec917086e 0x6c427481c31746 0x48233bc1df03ba) (w 0x1fd2367cbeb0546 0x1b3c3f487ef06ee 0xe041a7867700aa 0x24743cd86bb0a3a)))) (q (q (q (w 0x1e3c48b8437069a 0x43c084865d018a 0x109c1a18b37017e 0x17b43c8896905f2) (w 0x1b342b043778832 0x18140a6438198ca 0x33e20a6c41906aa 0x1e6c35d8c651936)) (q (w 0x10dc05f8109021e 0x10642f6878f122e 0x266c68d8bea8a3b 0xee41e0834f0b12) (w 0xd343cb877b0a3a 0x5141e18b0f018a 0x10643c78917086e 0x106421381050bda))) (q (q (w 0x14762f6879112d2 0x15f43608caf1125 0x2db436682530a42 0x19744e48c650702) (w 0x266c3d28bea8703 0xedc1a7803304aa 0x1e6c374810d0702 0x10dc0a283c3069a)) (q (w 0x17b420c878f122e 0x41405f8109021e 0x1064213851d0496 0xce2f6879112d2) (w 0x1e5c3bd858906ed 0x2ae41c183c10772 0x2fc0878665123a 0x2cdc17c814d0212)))))) (q (q (q (q (q (w 0x1e3c48b84370f22 0x18720a6c4190bda 0xf0615083778b52 0x88c0e1822509d2) (w 0x2f2c477825116c2 0x109c55c8b83029a 0x2fc17c865d0066 0x1ba40878109020a)) (q (w 0x24744b4879b0d76 0x10dc1e18b0f0f22 0x10642f6878f122e 0x1e444b48b0f1022) (w 0x20a019c4190bda 0x5e40ad8097000a 0x96c42981fd0276 0xc545e381a104be))) (q (q (w 0x674508882b101a 0x119c2378bd08107 0x33720a6c81310aa 0xf0e4588825062a) (w 0x147652182af04a1 0x29f2041c0830785 0x20dc0d08b1508ce 0x20e0a680831032)) (q (w 0x23ec45d8a1111c9 0x14740e080831206 0xedc26381950136 0x9fc6328ca9058a) (w 0x514133810d0c1a 0x1e644b789c90dd2 0x1c24062834d1416 0x2fc32e86af177e)))) (q (q (q (w 0x10c21480e1019a 0x19c43c78917086e 0x24445cd879b0d76 0x25a40828033036a) (w 0x20e20c85ed0f22 0x32a450a85811125 0x6d404184c507d6 0x334070879912de)) (q (w 0x10a45df876b0e12 0x1e6c35d879112d2 0x10c08280bf0066 0x17b43c78917086e) (w 0xb241aa40838832 0xee465481c50706 0x2cdc4cf84c50a7a 0x2efc06687090106))) (q (q (w 0x10dc021842901c2 0x244448b896f1736 0x1e3c3cc86bb12d2 0x6d42f6879b0f22) (w 0xcc08280bf0832 0x26e151828c8107 0x32a450a838119f1 0x132426281910772)) (q (w 0xd1c17c86650e12 0x51408280bf084e 0x20c58780b50066 0x25a43cd86bb0dd2) (w 0x10c3cc896f0f22 0x17b43c78917086e 0x11b44c140338832 0x51601d81da8107))))) (q (q (q (q (w 0xe842c5414d8082 0x77217ccb530706 0x159464f438180aa 0x1ccc0ea80448773) (w 0x19ec1f6820b00ea 0x11605f86570d96 0x160c1f782550b09 0x70c2b18087008a)) (q (w 0x272413381b50c1a 0x65c1a2865b0cfe 0x11605f86570d56 0x21e0da8c331409) (w 0x11243c184e50089 0x1dcc38f80bf0706 0x99c5888087068a 0x28c16b40458832))) (q (q (w 0xf1c1e2820b00ea 0x21c0e180450776 0x2c441a2810d032e 0x37c0da841904ce) (w 0x1b2c355867b177e 0x2fc06686570de2 0x1142478d04808b 0x99c5888427068a)) (q (w 0x11605f8bbf0832 0x197402281f708f9 0x6d44c2827f019a 0x99c12b8b11021e) (w 0xcc08280bf0832 0x19c435d86e90f1e 0x1e444b4879b0d06 0x1162f687970ef6)))) (q (q (q (w 0x70c50282251405 0xb2416786630d8a 0x6d44c2827f019a 0x99c12b8b11021e) (w 0x1ba435d8671008a 0x10642f6879b0f1e 0x83c1944045817e 0x243203ac19d0546)) (q (w 0x6740fe4087833a 0x65e0ce89d48147 0x28b20fec19d1289 0x6742a5420b833a) (w 0x95e0ce82e4841f 0x2882170c19d05c1 0x67455742e5833a 0xfb60ce8acc8787))) (q (q (w 0x2b821f7c19d124d 0x6745914437833a 0x11f60ce8b268893 0x2cca28ec19d13f5) (w 0x674548454b833a 0x2e0ce800a8ac3 0x2a4a2b1c19d167d 0x6744d4457d833a)) (q (w 0x19de0ce88a68b03 0x52008c19d0021 0x6741004015833a 0x19fe0ce87148403) (w 0x46a357c19d14bd 0x674376411b833a 0x16fe0ce85be8d97 0x1e2211ac19d0469))))))) (q (q (q (q (q (q (w 0x67438846cd833a 0x1bb60ce8b708d9f 0x282384c19d1875 0x67462c40a1833a) (w 0x1c560ce8c668e23 0x315a16ec19d05b9 0x67463b471f833a 0x116e0ce845a8e67)) (q (w 0x101a3b5c19d18d5 0x6740ae4407833a 0x1dce0ce8cde82bb 0x1c2a3c4c19d19d5) (w 0x9b43c1419d833a 0x7545bf82508e17 0x75605f865d142a 0x21da159c26d0565))) (q (q (w 0x14b640f88830a5a 0x2aaa3d2c191099d 0xc5432883290ae2 0x224e17483289023) (w 0x1892385c6070e15 0x2c3c248a7829e 0x267c55b8624921b 0x251601d81dc924f)) (q (w 0x2e624d4c661160d 0x10642148427068e 0x1e444b480bf008a 0x70c52149d58bda) (w 0x1c2c111c2230d82 0x1aec3c784e50a7a 0x2fc32e85ed0f36 0x1e6c35d822293f7)))) (q (q (q (w 0x88e05f865d0bda 0x88c2d282d30c45 0x5344fd8ba309da 0x2474488879b0d76) (w 0x1c3a111c5ed0f22 0x2cdc48e84e917c2 0x37411180bf0cba 0x25a421384290196)) (q (w 0x4144ea85ed0f22 0x8941e049fb8832 0x18940a78151014a 0x70c4fd83bb078e) (w 0xcc05f865d0d82 0x1e6c34186bb0dd2 0x1e3c273870b0362 0x32c06e822309d2))) (q (q (w 0x25a421381050852 0x1e4448e89d50832 0x3482052c10f0bda 0x6b42148623018a) (w 0x1fc443c8b9b0546 0x1064052851f0a4a 0x24444b48045020a 0x2962f68791123a)) (q (w 0x22020a8c109112d 0x72421a42238a5a 0x204447243c19392 0x158a1e3c8351206) (w 0xbac2eb84359636 0x266c15183c70a5b 0x1e3c23d83c10446 0x124438742238bda))))) (q (q (q (q (w 0xd1405f8223092a 0x2fc1a38109112e 0x10643c88969084e 0xcc02280a50bda) (w 0x225c3874223820a 0x424111848f0926 0x25a42138347068a 0xcc20c85ed0f22)) (q (w 0x5439a4033817e 0xfcc3b5800b0447 0x443a543c187fe 0x158a1e3c00b002a) (w 0x4143f888590546 0xcc478804510f2 0x24744934033814a 0x11629885e70f22))) (q (q (w 0x26a2052c2e7010d 0x44486448f8c0e 0xc640514491802a 0x25463481808927) (w 0x12562d98980812b 0x188e3ee80d9103d 0x9fa341c0cb0cc9 0x4411148118b52)) (q (w 0x36443a42238016 0x204431048978fda 0x6a40d282929023 0x19446538180921b) (w 0x152c05185df062e 0x249e18c8c708a97 0x28c43ed80df0fc5 0x177c18c8b389303)))) (q (q (q (w 0x27ee2a6865093ab 0x13c22a5c9270a95 0x4ec0514a218a62 0x95c0b1815f00f6) (w 0x28c61f584c4945b 0x65204bc239012d 0x4400b4a5f87d6 0x572548c00b002a)) (q (w 0x1814377415d8272 0x175c17582488ddf 0x2a4e2ab863e8493 0x7da0aec01302b9) (w 0x155c2c24aaf92d2 0x3340708c7a956f 0x2b86366832a959b 0x2c1e40c80d30ff5))) (q (q (w 0x2c3e40580d30fd9 0x2c8e118820d1351 0x287a593cca702fd 0x28ac3c04a1f9276) (w 0x12a43ce47818146 0x2ce6258879c9667 0x18aa56fc2f715bd 0x206a57ec7b115fa)) (q (w 0x13ba59fc8570a92 0x4cc55b4a3f947e 0x2ade5148d108267 0x52343c5370d0d) (w 0x21325b8c46508d6 0x169462a4b7f862a 0x2e8e17888009733 0x157a5f5c22d0c7d)))))) (q (q (q (q (q (w 0x177c4f9455f845a 0x12e459c4c338ade 0x30ee4e888fc9673 0x314623184690921) (w 0x315e0c08ca70ca9 0x2942114c2290df9 0x10643018ced0af6 0x25a449a8743098a)) (q (w 0x121420c84290e42 0x64c1f584ce98b3 0x31a618b8a3a98cf 0x168a593c5df164d) (w 0x2c9c5584c6b8802 0x333c3ce861518ea 0x194426b84db074e 0x302a593c3150956))) (q (q (w 0x6e44c64c7188d6 0xd441a78cd48373 0xd461f58588869f 0x81c16b830503d1) (w 0x118c234879c83d3 0x30b4231879c85af 0x31d645c8ac509ae 0x31de46b8ac51171)) (q (w 0x326e616849f0f39 0x235a654c46f10a9 0x31dc64d4c7598ea 0x31d646b88b918ea) (w 0xab463bc2070de9 0x32be4e4860c9937 0xa0c54a86d5068e 0x99c0da84e11156)))) (q (q (q (w 0x2d160d98b44999f 0x76c306872903a9 0x99c0da8abf1156 0x33408781d58392) (w 0x1602394cccf01c2 0xbc40cd4cd5846e 0x6d44dc84288337 0x1fba66fc2670832)) (q (w 0x3272675c7e9108a 0x33ac66f8cf7818a 0x2ec2675c5d30e52 0x257c3f44cfd8ce2) (w 0x1fbc682c5db0ba6 0x33ae3948ceb0552 0x174c2ec895f0fdd 0x1aec657495f8fd2))) (q (q (w 0x6d427687590e9e 0x257c657c26709c2 0xbc44bc852f01c2 0x257e13c89810ba6) (w 0x1d5462e852f0395 0x72e21481b50e4e 0x33ac3fd895f19bd 0x16462c886ae92bf)) (q (w 0x165410a846f0a91 0x275c4a785fd0c5e 0x16f42ec881905e2 0xaa42e98619194a) (w 0x72c65d459581be 0x174c20c8ca50b7a 0x72e675895f0b2a 0x2cf22cac9190565))))) (q (q (q (q (w 0x253e307864d07ae 0x284c31685151659 0xa3465584950b92 0x1fa415282eb0492) (w 0x1522124c5d30fc6 0x17f428a895f95c6 0x18bc31688710766 0x2b8e15485d31956)) (q (w 0xd3e4ff8c63069d 0x31440868c2d103d 0x1edc1a7887515fa 0x1d8c3b08aaf0ea2) (w 0x21f420c8b4b0eba 0x17f428a8883107e 0x21dc43880cb01ba 0x2b8c17882eb1002))) (q (q (w 0x32942de85c30bb6 0x174c06282490552 0x158a06ec1cb017e 0x9263f182a50fc2) (w 0x14543908c0910f9 0x21dc43885fd0852 0xaa420c85db110e 0xd3c4438882869f)) (q (w 0x1d721a7cca50552 0x138441f84f90e46 0x220c0e485fd0a2a 0xd3c175887710e2) (w 0x9241548ca50bb6 0x3760e5841901ba 0xcb2124c5d91949 0x266a1a7c64d0476)))) (q (q (q (w 0x186406e86370492 0x26e450540dd8396 0x41406e41cb81be 0x92633b832a81bb) (w 0x291a391c19319a1 0x36420c81b510d2 0x19c43aa878c8ea3 0x66a4dcc72b0e4e)) (q (w 0x26e4214419b8ba6 0xca410a808693ff 0x2b8e17889d712f2 0x37465281050fe1) (w 0x13e414f864495fb 0x12523d9c75d0f66 0x21e417582a515ea 0x12143d98969196e))) (q (q (w 0x148c29085250832 0x176c46e85d911ea 0x37c5888aac892b 0x10d2292c41904ce) (w 0x1ece17582a50ba6 0x66c407852510f2 0x2bf42de849511a2 0x159c28340dd81ba)) (q (w 0xdd61a583748337 0x2d1414144958092 0x2ab62a180868a4b 0x21f457ec97f10e1) (w 0x337455689789623 0x2cb62b385a0955b 0x184c3ce87450d9a 0x1732631c8630c22)))))))) (q (q (q (q (q (q (q (w 0x159c36685030276 0x7f43ce832b06b2 0x18b4317854308ce 0x684086883318c6) (w 0x10640e5881505e2 0x21fc0da826710c6 0x20ca2e6c0330546 0x32ee63a8c63821a)) (q (w 0xcc3fb85cd1171 0x1d142b3859a8b9b 0x334623386290f3a 0xcac675caeb0d99) (w 0x32542a181fd1a17 0x684086883319a2 0x10640e5881505e2 0xa8c43f826710c6))) (q (q (w 0x173445c85bb0b6a 0x1fdc151887f036a 0x144445c45cd8066 0x37401985cd19a3) (w 0x1403283748b9b 0xd642818bfd079a 0xdd6233846f0f3a 0x39401a835f1145)) (q (w 0x31ea01ac11f01d6 0x9fc0a682b10386 0x19c43c181091406 0x1d3c17d86e90d76) (w 0x13b40ff821f0eb2 0x28fc2978549068e 0x11bc1ba84df1926 0x99c20c803510aa)))) (q (q (q (w 0xcc151887f036a 0x72c40a88b905e2 0x21fc0da82670832 0x340414140358546) (w 0x1fdc05f80348563 0x2aec40a40358066 0x28c21bac0c501be 0x1ab448b81950e82)) (q (w 0x319432d8a2712ae 0x65624280bf0832 0x1ab6070886914c5 0x6544808315129d) (w 0x43408781091066 0x11bc356879d076e 0x99c0e5881508ce 0x1fdc151887f036a))) (q (q (w 0x1d3e06e80330832 0x704419817500a5 0x58417d8a03021a 0xea42a48221043e) (w 0x10ac48c834306e6 0x228c4dc86d506be 0x3ac072852f0506 0x215431880c5023e)) (q (w 0x72c40a82f10e9e 0x6d413388e30832 0x23e43fb82a310fe 0xac2029c0dd0066) (w 0x146c02988d706ea 0x99c47185cd006a 0x1fdc151887f036a 0x65201ac0dd0066))))) (q (q (q (q (w 0x1e741db810f0212 0x2054233846f0d5a 0x10640da82670396 0x24c051405381ba) (w 0x7f467585a08127 0x14442a187450ace 0x218c45c805311f2 0xbc4086883311c6)) (q (w 0x205423784670f3a 0x10640da82670396 0xbc4316862f01ba 0x16cc20c81cb102a) (w 0x177c48085c30b7a 0x6d413388e3006a 0xcc3fb82a310fe 0x4344198c7501ba))) (q (q (w 0x18c201ac0dd0066 0x7f447c821500a6 0x218c086883307da 0x2054178832913ae) (w 0x10640da82670396 0xc54631405381ba 0xbc419480531202 0x106413381cb102a)) (q (w 0xd40da80dd0066 0x14c2b1887e80a7 0xd406e803310c6 0xd40198cba806b) (w 0x15545cc403581ba 0xc0432186410aae 0x47e2b88c1480a7 0xd406e803311d9)))) (q (q (q (w 0xa8c394887e806b 0x275a0cac8ed0fee 0x37c66742159542 0x8560ca8215102a) (w 0x8544c9843510fd 0x31a43664195832a 0x4344198bc71672 0x33ec306421590c6)) (q (w 0x1b9c48886b90ec2 0x99c0da84e10dc6 0x20540d0821486bf 0x21fc0da82670396) (w 0x24043fb84190546 0x2c0c68741cb832a 0x221c2df421586be 0x24040e5821510fe))) (q (q (w 0x27e20cac863032a 0x1acc29a89c90566 0xcac1258a0517d2 0x6d41af8d0f05f6) (w 0xa8c43f841909c2 0x65447c87f70392 0x15ca0e5c215032b 0x65421a42158476)) (q (w 0xd40e5887f1326 0x24d4469403581ba 0xcc01a41959392 0x1064133845e806b) (w 0xbc440a82c501be 0x37401a82eb10fe 0x9e415540358066 0xd6082803481bb)))))) (q (q (q (q (q (w 0x11f41778087023d 0x2c008871c823f 0xd640cd41cb802a 0xace1fa8b2c8337) (w 0x18ba1bac5410b45 0x150c051443588ce 0x146e2878cd088bf 0x343a2b1c5671905)) (q (w 0xc5c24945cd86be 0x886110815a862f 0x1c8a0a6c6b50299 0x1b9462644938d22) (w 0xd345fe46ad9a1e 0x18ac1d487b08d67 0x1d3e2a88bb48e53 0x215a13fc1af04fd))) (q (q (w 0x17744b848698ba6 0x66e288819a910f 0x26b22b1c5110ac5 0x8145ec4337866e) (w 0x255e05f8a1491a7 0x3192342c0bf0d09 0xb843c04335866a 0x264e2e98b3e8f03)) (q (w 0x32d23c4c0090f11 0x3404a49ad894a 0x1a1e28f8686812b 0x1d3a370c51f0dc1) (w 0x734113474f8a42 0xade18a82b6844f 0xbe2306c1b50c19 0x2e6c62a42f98666)))) (q (q (q (w 0x120e16884828667 0x57204ac38f0129 0x2e1417c415d81ca 0x26e62e9896085f3) (w 0x28561a1834d06e1 0x18bc318861308bd 0x183212bc25708bf 0x272435c875519f6)) (q (w 0x289e36a86db04ce 0x28c64e486b90c19 0x2cca4afc95f0c59 0x153c19a4a3f893e) (w 0xfcc00543358aaa 0x4f40be4aa187fe 0x66c50d82b29577 0x1f7c1b94a1b8a22))) (q (q (w 0x129c615412b8256 0x1450d800a9607 0x1f8406987fe965b 0x175c171821a9667) (w 0x298653087e885c7 0x2cfe40380df10e1 0x14b25c2c0df1019 0x174c60c452d8546)) (q (w 0x118c24f84d69733 0x147453b80a2976b 0x544114a778bae 0x54005834097b3) (w 0x16dc3174be98022 0x12745e84c158b8a 0x1ec630887b0989b 0x16024a5c11f1295))))) (q (q (q (q (w 0x4722c0c32b04b2 0x96c1954bdd97ba 0x95e178825718ab 0x6023c6c78d10f9) (w 0xf2c0574c658122 0xcba63ac0910302 0x28a63dc32919aa 0xb343624c83846e)) (q (w 0x2b146054c93858e 0x60d78000996b 0x7f265dc2f118f5 0x2668c3210cd2) (w 0x50400a4001817e 0xc140e18a028283 0x33ae04480aa99ab 0x130a276c1b509d9))) (q (q (w 0x36c33144c38d8e 0x2832064cc930192 0xaa43fd4c9384ce 0x344606d8a629a03) (w 0x1d8439280db0c19 0x1b8c37389af0d72 0x47c55640db84ce 0x34561e5859e955b)) (q (w 0x60268dc6970e45 0x23c63a81790976 0x7ac0f7831a8977 0xbbc043819c98eb) (w 0x21c2a1881a833b 0x1c9268fc5d9033a 0x1d6435d86711552 0x99c0da8caf18ba)))) (q (q (q (w 0x2b2c5064caf8392 0x3212565c267195e 0x11f422f4d21893a 0xe06125838088bf) (w 0x2152619c4a71865 0xbd453b4d23818a 0x1aec0e4870085eb 0x29de12d847c8e03)) (q (w 0x34960da8b9b0e01 0x349e3f0818f0ffd 0x1522159c5110565 0x6443dd4d29843e) (w 0xbac5d14d2b8fb6 0x34b603683729747 0x20ea0cac1c90329 0x16c5b54d2f9636))) (q (q (w 0x34c602d850096d7 0x14325edcbdb11e9 0xe542f44d338b8a 0x2d5e5ab89469a6b) (w 0x14a2253c4a71899 0x7d417a452984aa 0x273402941f983f2 0x27364ef85e880a7)) (q (w 0x4400580150e35 0xcea4efc46308d2 0x27bc2144c4d805e 0x34e628985029a6f) (w 0x1af268ec1c31a39 0x14c42c2412f825e 0x16f42e18aea9a77 0xb6e16d86cc9a7b))))))) (q (q (q (w 0x112659883ed0892 0x2ac269fc46309ad 0x6345ee4d418bc2 0x351617786309a87) (w 0xd44394d478a86 0x352e01a88c89a93 0x51a6a6c3570871 0x353205ec161017a)) (q (w 0x28445a4d4d8942 0x2c5e883c70676 0x212a6a7c011002a 0xd43d14d51806a) (w 0x35562e5850c9aa7 0x280a6abc5e30872 0x172c21c4c6d98da 0x356e2f089f29ab3))) (q (q (w 0x10ec1e4801106cd 0x3576234846309b6 0x54005806f01ed 0x35742508d5f8022) (w 0x3576231846d08d2 0x118c23684691abd 0x12841b0843a9abf 0x35766ae8d5f1ac3)) (q (w 0x72a6afc2c51925 0x1e6c3388d5f0052 0x32cc45c883d0bda 0x357e43884d70936) (w 0xd5d9aba 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,262469584605138265084973432836),(1,1805979735667294212),(3,1040455223410417811),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(17,162730942308357),(20,139103322087612),(21,846777897163235461),(23,1044949476249747589),(25,991319),(26,2072663),(27,193520556695584),(31,86441664369572614550798343),(34,6789217052029919109233),(38,9408924972110560551113),(39,1035941177416278159),(40,1108003719927357575),(41,63477857651019558969851533727849807903),(44,1333122116966621191),(52,923348437818286213),(58,9408686253838492180628),(63,1860096054423994406),(65,1139543211977023645),(67,140200551743650),(73,6862963503626974257287),(74,999912927401312391),(75,927838839682228358),(77,846776246755074196),(79,27986337860),(80,65894390187793823386845316),(81,102266259734690),(82,1148522921024987298),(93,22817177619),(94,544759510679549846363074371724),(95,67),(96,116010960257179),(100,262463237855265752723526688774),(109,170980970766365),(110,136351858229301),(123,702645664308330628),(124,14647975838707079176217),(126,9408961006405741690977),(141,76473782548131927001776290),(143,1148557008704086178),(149,66800826284575314177892488),(151,1032478867289171909012273487901),(153,115465993148859566883962927),(154,1148557005348339736),(160,75566055071188231870718099),(162,162730271342599),(166,27917582343),(168,218258897125380),(172,8892371093253319286929),(174,8191345248066774179987),(185,9371954918371362455710),(202,1860056472676524126),(203,123709018398917),(205,1085494517682479270),(206,9408979023553701060770),(207,162736915136548),(208,139104395829405),(209,1085498367650955373),(220,2150158270771006118241828038098981),(223,11544076420),(226,49183586034493053515154169659635318788),(229,119860593524936),(231,9187550532977523703905),(233,14647012061239258005510),(234,314468810312974360657273077764),(235,186921540395033),(242,2941237),(244,314474250589888147270739992604),(248,1603350194404778037),(251,22817685581),(252,1139543211641364661),(253,1657386791655301168),(254,105014904504479),(256,626470506219228777598032273553),(261,828759099332354205),(263,9298244511517264707756),(266,1080995317645164721),(267,9002839869819446263945),(268,1351821),(269,1098981675722277045),(270,767606847874518218509843103762),(271,15906357421),(272,8744603462786566275220),(273,1135026966690889852),(275,1612459097813557295),(276,38085074311364760010285086),(277,170427658133519),(279,7342533810797967114374),(281,128452426897000134244352014),(282,828761848111423633),(286,210564866326636),(292,855787295776981137),(296,1783483730447704081),(299,76473561187221734788710557),(309,6247244621162532862840330510303238),(315,12081062043),(317,38388006918203397829607477),(319,1387141674136125485),(326,846777897163456660),(331,1139511872942522516),(334,1711554783766782029),(343,170428396429350),(344,391842307995107348),(345,1085494517682479280),(346,1270082716897075218),(347,77078097884006441846825117),(349,1148539965200294043),(351,135254360342735),(352,2597141),(363,9335169517714511872120),(365,1085471426193268898),(366,828751402549616785),(368,851279847053607069),(369,139100771778741),(370,103915996954786),(378,9335137989765656592546),(380,1010270297401675909507230244912),(384,1720444882952609823),(395,1148522919883980959),(399,2150170653798360943369593620054020),(408,12147499033),(409,7220817622970876512676089870794788),(410,38387564236863727164506116),(411,3911083585281550499844),(412,135254830178519),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(421,13691822212),(423,9408965512751396356271),(424,13577312605487772336145),(425,1468220762757849094),(426,68727597654076),(431,20871700533),(433,9076798001593970188423),(435,1035941177416278150),(436,1035950524204638342),(439,1049453625632817305),(442,9335137996364538552496),(443,208915598770227),(444,8560226109437932413073),(448,162739600302118),(449,15053020595190753755202),(451,923326993851793540),(453,1711471774397743231),(454,932334193106534532),(456,1657386790648520749),(457,986377388634980484),(458,1697926884815781926),(459,119860593524899),(466,12349472829),(474,16108069005),(476,1148555360108077246),(480,9298172442926567202940),(481,103915527094429),(483,1035947774888738918),(500,1585320400316006417),(502,1085470876638658719),(503,105015844151461),(508,139100369059993),(510,22817759300),(515,1013429776952729733),(529,2793593),(530,196819494387719),(534,127008023060627),(538,9335178535358992711837),(539,846777895888347281),(541,14899929286),(544,123709488226505),(548,1085468677414076575),(550,127008023134409),(551,15827855906080488570906),(557,1121523315976626377),(558,67103316016415099577221252),(559,9335151512112028041378),(570,138553499295900),(572,207264452165712),(574,139100905914530),(576,307042983687519092713074475052),(577,229256563433501),(579,1144031963700273247),(583,309522188201282710365987504156),(584,981897982156111924),(585,1873550772977958929),(586,574467049898213322731736326276),(588,4685909895567288565780),(595,9408920465212465315952),(605,5152286701149666042906179466829960),(606,8265145769249180598430),(609,277332120402588641210264829996),(614,12986944721041146249247),(617,64987400661665223802036359),(618,1013431975909367965),(625,1884387),(630,195720318304309),(638,77078245480483081605071047),(639,1148554810352263394),(640,10330415389651463372805),(642,1711436585125765173),(643,1071984270166769830),(645,9408924972109419585698),(653,132506789404792),(654,1139514621721690274),(658,422001312835929896857198038918993977425926),(659,207261968801842),(660,1333127614524760081),(661,14462814841979846115358),(662,16980025497),(671,13429788193594314162220),(676,131957301805228),(677,9408920463559774978207),(687,13503521126143398363175),(688,855785096418181265),(689,9076883578784056991945),(697,1080995317645164718),(698,1144046262788145326),(699,1144045712428351662),(702,1148521271421845649),(703,218257487503364),(704,76473561092629649805295761),(711,1085498917742166204),(712,9408947495606993428642),(714,1860040527677186086),(728,1945622115810689074),(735,77078356160951918754439330),(742,6912720949),(760,1139548161256030396),(763,99512312578073),(766,16712007864),(767,12950091770787864870978),(774,13209201878894146633732),(785,810734804546076693),(792,139104060407996),(794,169328817643545),(803,139101979844796),(808,140203706269886),(809,131401304367238),(811,1751936540138848260),(812,8117414156583860076691),(813,1769950938648330244),(814,1787965337157812228),(815,563017027657572372),(816,1751958533056086060),(817,1823994134176776196),(818,1842008532686258180),(819,27985281092),(820,7674638263315883761806),(821,208915598377011),(822,1769972931565568044),(823,208915598884977),(824,3547445),(825,1022421581635739802),(827,102266460979345),(828,3350793),(831,42041825443648048303734247538453610658),(832,24025817167),(833,15089733905814147612676),(834,1918587497650908610564),(835,309519165997544756919495245870),(838,3350807),(841,8892371093253386739848),(842,208924055150717),(843,3514649),(844,3547417),(847,3350811),(850,3514653),(851,3547421),(852,3547423),(854,4685981958111276548149),(855,9408947495607328972962),(856,3350817),(857,9076843046387410059335),(859,38388006967746290587664420),(860,3481897),(861,3547433),(862,126035017979635242799349786),(863,1720444884026376251),(864,1783483730447679532),(865,14352044320389790793794),(866,1819512527466643500),(867,1842030525603495980),(868,14499618272979467206722),(869,9408947495606255190178),(870,132503634845858),(871,1148550408480137378),(872,9408974517205159870566),(873,9335169515514481582200),(875,1391629878721413128),(876,68723503702036),(879,1715930835213123604),(880,34156176199688194714189870),(882,3137847),(884,3547447),(885,14942340130748496445506),(886,9408979020801566482594),(887,15385147559110341443610),(890,37480611392548597035008028),(892,3350845),(893,1720444882952626235),(894,38085074311364760144543774),(896,1950255458347180085),(897,3252551),(899,153933775577093),(900,1148550411634221218),(901,1860055372158091323),(902,8892375602350102446216),(903,14610298737421724516418),(904,7010609527006506008721),(905,68727597834276),(906,846777897163382932),(908,14093884496543492988990),(909,80273342496875),(910,109960961769604),(911,846778996876394641),(913,1261061223655571473),(914,169328347856916),(916,9335178535360402260177),(918,4686035998005518450719),(919,110513267875975),(920,14020088513050473570349),(921,76473782561661418252648610),(922,1134987379439861884),(923,1143994578694602878),(924,1080944183911415920),(925,2555846082063747991168796903096350),(926,963850593599782998),(927,12987656376651138998304),(930,9150670547930928717944),(931,9371954918370355814558),(932,2891897),(933,1035908187637710950),(935,279808000370424893023302664236),(936,5838905369),(937,3449189),(938,3481957),(939,9002839869819446304916),(941,495452587416748070),(943,3449191),(944,3481959),(947,1643872141999194156),(948,9408979022454189424813),(949,1013429776953188487),(951,684627416702812184),(952,14905473675745324285998),(953,828759100137685149),(954,38388006967750141026107440),(956,3022969),(957,3481969),(958,1008886589873487968),(960,77075699505508196780597405),(961,1860053722890649650),(962,810728206269186100),(963,657604719426961424),(964,6862968002277859770501),(965,1139511872942645421),(966,107605762221014275765141524),(969,140202833797330),(970,8892371098750474723463),(974,1117012568181407864),(975,68727060529205),(977,981902380337037398),(978,1585320400517308433),(980,1715933587817988199),(981,1148535565542146073),(983,4686036006804967112752),(984,9335151511562272596172),(985,16980582581),(991,711654512695975969),(992,117658348077081),(994,544968543817842708),(999,8121073767),(1000,544988887534264349),(1007,14832672917),(1010,1612356293946564646),(1011,66524480446484),(1017,14093884498193834369118),(1025,75564874335441879278280851),(1026,7220780482351403536133221339480100),(1032,14020912673427993042980),(1037,1148557009912430780),(1040,76473560916982665657426068),(1041,711649014467035166),(1047,10000212021),(1052,140204713124024),(1054,15101296847),(1055,8855473082259450224692),(1057,1148536114828820639),(1058,1121530463137636536),(1060,1121520016703504543),(1062,1148555360644874430),(1064,1121522765482492051),(1066,9335133486166498844820),(1067,1148557009576632508),(1069,195719646912557),(1070,1139547607070425236),(1072,8120606740),(1074,77078356133924276226678990),(1076,1148557009912176828),(1079,233653469462564),(1085,1116997173810462872),(1091,139104932782264),(1093,140200082014383),(1095,7564070390512772808840),(1096,1067480668995920070),(1097,104465954152605),(1098,1396143375564267558),(1099,1008905282778824725),(1100,136350046027801),(1101,860283745827127432),(1103,1112492474403037317),(1105,1116972980930379896),(1106,1040453574143000708),(1107,14020088505348523270165),(1108,109961364504585),(1109,163286000394293),(1114,8892371098750475092164),(1122,8892371089404626256068),(1129,37480832969660160073408558),(1135,72543851193610551338541168),(1141,1612345298024652847),(1143,1783487581959700529),(1145,51509329287318229499362734643490111492),(1147,210015244501051),(1154,2892057),(1155,1720444885033271358),(1156,1720444885033271327),(1157,508963387439456264),(1158,1098979476296196244),(1159,1720444882952806462),(1160,3416421),(1161,1098977826827378841),(1162,1148536116574019782),(1163,3383639),(1164,3383607),(1165,1720444885033295903),(1166,3416445),(1167,4612235510914549776416),(1168,4612235516962065334352),(1169,4612235516962065334304),(1170,421971238626495623837598853285389619216388),(1171,140202632143007),(1172,25994783133581884581265412),(1173,14093884498193834369086),(1174,140203706269907),(1175,66498963570875804693971084),(1176,22817726484),(1177,140202632470738),(1178,3383679),(1179,3137917),(1180,4686035996356855111709),(1181,3121521),(1182,4612235519711716933712),(1183,11363464594523139842073),(1184,134702322122872),(1185,1139546511787262172),(1186,162730942447623),(1187,196819964190790),(1188,572024231006421054),(1189,9408979022453518598306),(1190,7674552683927042113669),(1191,1148557009710866622),(1192,2531613),(1193,1121530459982905456),(1194,140204712886453),(1195,885524789128048197636),(1196,66523675017224),(1197,139104932921559),(1198,140202833838239),(1199,76473782561672414241456312),(1200,136905574113481),(1201,3449141),(1202,122408425186410819356295234),(1203,9408911461862038323398),(1204,3416405),(1205,436900846404632596),(1206,148568824826192081376132628492),(1207,3514721),(1208,139104933036216),(1209,3449173),(1210,24785488329527494355091468),(1211,1108020213608800415),(1212,1148557009576886460),(1213,122060220735623),(1214,69827377897575),(1215,136905372541112),(1216,98966516727829),(1217,132506252443849),(1218,169328347742228),(1219,136905774579798),(1220,1468220762757849127),(1221,136905640345652),(1222,262470492037476332793191841836),(1223,136905573982392),(1224,1098988272590192726),(1225,9408979025202901385388),(1226,134703597158452),(1227,7933005284632488460420),(1228,139104999932085),(1229,684616420914790424),(1230,135256373649606),(1231,229256563884068),(1232,2531449),(1233,66524010545172),(1234,140202833338510),(1235,139102919237789),(1236,32038784983802034472189980),(1237,140202162667679),(1238,69823768085953089964859545),(1239,3416373),(1240,139102986592444),(1241,1139543211641512124),(1242,76169742915970285777748092),(1243,2793781),(1244,139104932913353),(1245,114852565035825549130694684),(1246,186921540542484),(1247,3514709),(1248,12544263394565292081156),(1249,25300713492),(1250,1148554810553671881),(1251,123709488152735),(1252,3383655),(1253,68727060881461),(1254,3121273),(1255,1139534415481462938),(1256,140204444647608),(1257,140202833739935),(1258,9408965504507206557855),(1259,139100570386589),(1260,127007486173270),(1261,3121461),(1262,4612235486722340921369),(1263,1139534415615606891),(1264,169882936098876),(1265,208915598811196),(1266,110511187460241),(1267,110513267875985),(1268,169328817643556),(1269,2531625),(1270,1148555360645005502),(1271,1387154318989631508),(1272,623982535111484348445496475772),(1273,1148557009711120606),(1274,4686022485557972975654),(1275,138005219885271),(1276,1612345295340216364),(1277,140202632265839),(1278,210564866326588),(1279,59379131260948),(1280,1139531116677685405),(1281,170428463489062),(1282,162731278073894),(1283,208915733127276),(1284,186923621056532),(1285,186922480082973),(1286,169328817643570),(1287,1013430876867526815),(1288,9408924972109151125670),(1289,136905708339381),(1290,1044949476248707141),(1291,4686035998005317124127),(1292,195720318058549),(1293,1085494517682479238),(1294,12819161222),(1295,1661896990164656188),(1296,1603350194404491300),(1297,11678310534),(1298,12752126013),(1299,169881459507253),(1300,314468809833471633322033012780),(1301,1148555905367113890),(1302,626464157218677831915835392145),(1303,12987016787982039646225),(1304,15681592505927628898308),(1305,9408924972109419585712),(1306,22817431572),(1307,207261498900500),(1308,15976740411108122673190),(1309,999903583431549085),(1310,1711436586065436741),(1311,9150598493085333971064),(1312,131954818130029),(1313,66523675017252),(1314,8117414171977157157004),(1315,169328347742233),(1316,119688342092277903713206338),(1317,208923115102330),(1318,13209264933140576059430),(1319,68723503685652),(1320,563017030879035412),(1321,229256563884052),(1322,226507784814612),(1323,103915996545052),(1324,7768477352751669581534781240000606),(1325,229256563556412),(1326,4169459609949052469280),(1327,713087618361816311629506379800),(1328,109961633005589),(1329,1387137825643855877),(1330,76473561164705936614850716),(1331,900799097895395409),(1332,1697874653382606856),(1333,1121530463204991160),(1334,1112492474403037348),(1335,132503903371409),(1336,136905640345637),(1337,1148557009711120574),(1338,1771049578256566222856),(1339,1139543209560907938),(1340,963849490866053129),(1341,1540300898059345990),(1342,8117553784115361456276),(1343,9298064337841933197436),(1344,16712007833),(1345,68723033915421),(1346,123159664394265),(1347,139652339056665),(1348,229251731456025),(1349,195720317919268),(1350,186921540362265),(1351,1085498367650930864),(1352,981897982155915292),(1353,14093884496544566591535),(1354,3615868112362147184660),(1355,14093884496544566927454),(1356,2150128559605231334346751075393563),(1357,1616862093402554430),(1358,1121530463808970936),(1359,1080995314960629904),(1360,1013429776953188485),(1361,3121509),(1362,9076811512392852299974),(1363,1040455223679312073),(1364,162730271219717),(1365,103915996954748),(1366,9408979022454189777058),(1367,27985068109),(1368,1148555360443572383),(1369,4686036006804967096358),(1370,314470321470415540720478142508),(1371,519972560624343503778511660765192823193644),(1372,25502392427),(1373,999919526551478429),(1374,34156213174254881468710950),(1375,69825901010992),(1376,9002839869819446304901),(1377,1878069772278186061),(1378,139103322087625),(1379,563017030207643677),(1380,51510160965148391581738141270189219844),(1381,11364333897566137409589),(1382,262463237744585288282276012038),(1383,123709488234655),(1384,196819494387782),(1385,132506252402895),(1386,123709018448029),(1387,123709756727453),(1388,4686036004055785652256),(1389,12349284485),(1390,136905372786872),(1391,9334881263145278742681),(1392,1085471976418918562),(1393,9408979022450364006557),(1394,68727665008700),(1395,69827377963068),(1396,74357830281905343284166742),(1397,75564874335441879278280861),(1398,936859236700323909),(1399,572025880273731646),(1400,10000212050),(1401,126458199326803),(1402,22818234450),(1403,136904701452423),(1404,4686036006805302804528),(1405,8781690634858913120422),(1406,1121528810715906100),(1407,123709756727494),(1408,8892371099301170454694),(1409,140202833731785),(1410,12348547133),(1411,1144000077460652053),(1412,7674750854955969683591),(1413,1148555360443285615),(1414,196819964190758),(1415,1008892088639291413),(1416,1121497474365521972),(1417,196819494158374),(1418,1144034165945630846),(1419,1080947483116707864),(1420,71939277553794800009076881),(1421,1098981675520925859),(1422,16846143703),(1423,101167217713299),(1424,131954818285617),(1425,274855635860932423614562992156),(1426,13135613107720949243972),(1427,9408956502255955337336),(1428,208924121587772),(1429,7748489604918071411913246125047870),(1430,8892371094902385746053),(1431,77078097884006443725979810),(1432,132503500660909),(1433,89620667891733),(1434,1878104411056021572),(1435,27985420365),(1436,9408956492908697215096),(1437,1004420927826411550),(1438,1148557009710989502),(1439,109963243651093),(1440,1720545490481061935),(1441,1657393389933035568),(1442,6287861445940965769256792995545094),(1443,9076838537839242789065),(1444,196819964190818),(1445,196821105123431),(1446,1585329197751574560),(1447,140204712845471),(1448,1720444883154198590),(1449,123314603042287727034376258),(1450,24025817158),(1451,66527836299334),(1452,12987079846073605947455),(1453,1270064574955225115),(1454,13423067161),(1455,9298163434072474353694),(1456,33853833920188962826453008),(1457,1657386792661942349),(1458,138005219827910),(1459,118211393142943),(1460,229256563925028),(1461,1261025489796145157),(1462,24025874535),(1463,1585320401255530527),(1464,1013431426018943123),(1465,9261364504478491115668),(1466,9408947493956988100806),(1467,1108007568553951303),(1468,1080973868241920017),(1469,208915598377019),(1470,195720317673477),(1471,1148555360644874399),(1472,1148557007630352543),(1473,208915598368797),(1474,1035913683047718933),(1475,981897982155816976),(1476,2785347),(1477,1387177408666705956),(1478,25503432811),(1479,3023129),(1480,968373436022988947),(1481,968373436358566035),(1482,1040453574143393993),(1483,186922479886361),(1484,140204713124072),(1485,23891632164),(1486,1720444884026662943),(1487,1585336894333083680),(1488,9408947486809692717254),(1489,139100904914972),(1490,1878102211830980676),(1491,229256563925060),(1492,1010265461698437987236273733664),(1493,828761848245624980),(1494,1148536116574019785),(1495,2433145),(1496,20669964308),(1497,9150589481488032718968),(1498,139103322202271),(1499,1148557008100319422),(1500,1148541614467727558),(1501,132503769120913),(1502,170432557203494),(1503,1842008535035191302),(1504,14093884491595489370191),(1505,1098979476296196124),(1506,7674750854955835465861),(1507,140200350449823),(1508,12752224305),(1509,208915598286893),(1510,9408924972660920287408),(1511,1612358493171146822),(1512,1080983771162443888),(1513,66526963695648),(1514,77078356043843486511530070),(1515,34156139337734041719144480),(1516,65894058146376852752597022),(1517,210023767433310),(1518,544953148775759880),(1519,1148550411634589886),(1520,208915598770267),(1521,8781695141208057897161),(1522,9408924972110828986569),(1523,108312969494662),(1524,124809201172684),(1525,14093884496541143916583),(1526,127008492937417),(1527,32988905996296),(1528,8120664117),(1529,66523675000840),(1530,14430027871),(1531,9076766473647598149791),(1532,1044945627757215876),(1533,14429184071),(1534,9076843046387410583686),(1535,23689986068),(1536,1044949476451098822),(1537,208919893876844),(1538,1080995317645164735),(1539,229255422582804),(1540,227057674887271),(1541,981897982155882520),(1542,7674764379501364314244),(1543,1720444885033402462),(1544,136905708437685),(1545,16711868597),(1546,139103456428220),(1547,8117490733720443977873),(1548,140204444647656),(1549,32038969451239472898449412),(1550,1612345298024800335),(1551,140202431144134),(1552,77078097884011393944461510),(1553,22817218565),(1554,68727597588540),(1555,66526963810336),(1556,207264452165664),(1557,123709957988553),(1558,123708951306399),(1559,4686036006805302992976),(1560,8191282197671789592710),(1561,1148557008704381135),(1562,905324692319182981),(1563,7379526390781773553808),(1564,235850747641876),(1565,9187577558970179502192),(1566,1035941177416278153),(1567,66527701671956),(1568,68727597834293),(1569,13577312604388260708369),(1570,63778253305456582278062212),(1571,9076847541189871214729),(1572,1711437685778645052),(1573,101165338599559),(1574,574467049787519346940505636998),(1575,122060220211335),(1576,9335065932723052249140),(1577,186922480082969),(1578,132503903371439),(1579,631424986976148929156377723039),(1580,4686036006804564664340),(1581,10478448724796764299284),(1582,195720318345252),(1583,572025880273862718),(1584,132506252460233),(1585,136350046027863),(1586,999912929481711761),(1587,1585329197751148561),(1588,1148539963320819869),(1589,8892393620597171101872),(1590,207262103019558),(1591,369328158350393373),(1592,68010231796101449700802584),(1593,9150292209824074612856),(1594,139650795937950),(1595,37480611392548597034950684),(1596,12987016787982039638033),(1597,9335151500565008548002),(1598,1711436586065240093),(1599,1085491220154384585),(1600,66527702040644),(1601,860289795288826018),(1602,1148555360108077278),(1603,1711437685778194461),(1604,8892402629995650343087),(1605,1711436586065240109),(1606,8120844356),(1607,981888634763567250),(1608,127008023134406),(1609,20670021685),(1610,139104060407965),(1611,262470492037476332792856092678),(1612,122060220784775),(1613,37480611401557445557133340),(1614,16711360660),(1615,1148555359906750654),(1616,136905573982361),(1617,2924853),(1618,139104933036185),(1619,131957436235919),(1620,9335133477920161636500),(1621,1121499673456427156),(1622,1585336894332600351),(1623,7248601141),(1624,1585320401456848921),(1625,139104932782233),(1626,76472860107356446552948760),(1627,1878068121400131637),(1628,136905574195431),(1629,9335151500564739932317),(1630,136905574121687),(1631,8892375589155626950792),(1632,77078245480486929828659406),(1633,77078245493997728710770894),(1634,1008926177124515936),(1635,1013428127148531847),(1636,169328817643540),(1637,572025880273731615),(1638,1013431976714674377),(1639,69825901010964),(1640,515040789376629770735007703182),(1641,8560329705974398500998),(1642,170432825565231),(1643,7674750867053080682629),(1644,8781695141207319584934),(1645,12987016787982039621649),(1646,1148557009375518910),(1647,5838905364),(1648,136903627546777),(1649,1130538761300140230),(1650,77078097870495646521802942),(1651,86871619854360),(1652,13577312605486631493677),(1653,7674561686727914750087),(1654,14093884498193632993367),(1655,140204444549301),(1656,110513066549381),(1657,13909417055807471452239),(1658,14093884496543895789647),(1659,16711360533),(1660,162734633517064),(1661,23891558405),(1662,29058572308),(1663,1333091880531075089),(1664,1144051206965936152),(1665,4686036006805302804497),(1666,1139547610425786392),(1667,13209472098723770982449),(1668,1842008534095642628),(1669,619042864433931441464321237149),(1670,229256698241137),(1671,170431215026229),(1672,1387137825643929605),(1673,1108020213407473862),(1674,8892402629996657107120),(1675,8120606745),(1676,235851754487840),(1677,1932097568133775377),(1678,32038969451238373051219972),(1679,9408979025202968518818),(1680,9408965510005369086171),(1681,9335133486166498844693),(1682,1950255475124396085),(1683,734172511369699361),(1684,131957301805246),(1685,5756068777312087449624),(1686,7674750867053080682641),(1687,1098981675520778292),(1688,1261037034869563397),(1689,9261373541367915528358),(1690,572023679438274598),(1691,1531393202123612180),(1692,75264709141078651300290758),(1693,1657393389933281328),(1694,9113547359708362563741),(1695,139103322226907),(1696,1148555359034204319),(1697,4464242683972142899208),(1698,139104060407981),(1699,139104395952301),(1700,139102583685172),(1701,139104865665144),(1702,9076811512392852299977),(1703,4564081967666118052877509807964262),(1704,16980295843),(1705,1139530566855147724),(1706,9076870067984168173734),(1707,8781690632659889864870),(1708,1108010317802823878),(1709,1148557009174118615),(1710,76472860093842347726676112),(1711,76472860116368593543135385),(1712,127008694264015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754799 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4422ec39708b9 0x11a41fd84d1080e 0xb1c49243fb88c6 0x280c66481c7020e) (w 0x1ba433881b3035e 0xc1c2f6879b146e 0x2c54411826701be 0x4400a800b1522)) (q (w 0x128425182d713be 0x32cc05f84db159e 0x101e231846d08d2 0xfee6af83fb1ab9) (w 0x136c20384a118a1 0xfee2968d5f07f6 0x34fa203c5b31285 0x16cc68944d18936))) (q (q (w 0x277e1f783289287 0x178c3a58bf50329 0x2f442f4878f087e 0x2ee458a8cb30f3a) (w 0x541cb833f0142 0x1344562800b0022 0x280a6aec3fb0882 0x208c24880db060e)) (q (w 0x2a44252852d0392 0x15e40418c611a9e 0x2845dc8b151aba 0x2c00a8011067e) (w 0xfec5628441072e 0x3fc411408389a2 0x20c3b784a501b7 0xfee26880a10876)))) (q (q (q (w 0x442508c4f1819 0x134405083fb0ed6 0xfec220839687f7 0x16f45b243fb89a2) (w 0x101c4ce862a8a5b 0x2b141fd44078a5a 0x134400a800b07f7 0x116425f499d8882)) (q (w 0x190a22cc43b087e 0x10ba25fc4890aaa 0x1a6406b811d0042 0x2c563a189690e9a) (w 0x259e2b7836112cd 0x2d962f084a31679 0x308c08e803b1381 0x1fcc2a78a58981b))) (q (q (w 0x21fa3f9c53109c2 0x1b44384a598552 0xbbc0fe4d4f8f86 0x184c16f88029abb) (w 0x5e425a80969007 0x7d4131409782fa 0xb3c13f426383de 0xec010833684ff)) (q (w 0x357e08e842f0852 0x358e2e185cf0871 0x123e312848f0c39 0x2d8a6b2c4b502f9) (w 0x6ac2844b6387ce 0x178c1ad8d67834e 0x12b42484d699096 0x35b60268d6b8966))))) (q (q (q (q (w 0x10b41b880511899 0xe5a028c35b0bc6 0x221c6a84c4d88ca 0x354617480f2910f) (w 0xcdc38285950cd9 0x35be212835386a6 0x6c462e820503b1 0x1e44488879b0d76)) (q (w 0x1e3c0198d6e9ae3 0xf405c89289adf 0x89c4758cf90542 0x35bc35d86e90392) (w 0x21042f4879b007b 0x1a04270803310b2 0xd1405cc1c91626 0x69c57d4841868e))) (q (q (w 0x11ac62649298356 0x125e2ff849695f7 0x24a22ffc4a31ab5 0x11ac666492986b6) (w 0x33407088f2989b 0xefc4c648f384ce 0xf541ed8ce4999b 0x74a6b9c1810bc2)) (q (w 0x272438041d3819a 0x17b46bac79b0f1e 0xb1436c4d7790b2 0xaa409280c50652) (w 0x17744b888670fc2 0xbec6bb88630552 0x2400780130e7a 0xf540bd4d778fc2)))) (q (q (q (w 0x343a0bdc43b1862 0x1c721afc35f1aee 0x30c6009800f0012 0x30c428a89cb10bd) (w 0xd7c01a88670bfa 0xd7c01988630552 0x5b45e9435f8fc2 0xd9c221416d898a)) (q (w 0x193c32885c70ad6 0x115432543678bc2 0x212a22ac573072e 0x6d40cf4d778066) (w 0x724094819f9156 0x35ee154897e9af3 0x3141068841085d 0x24744e48125140e))) (q (q (w 0x2b9c3c8878f12d2 0x20ec3f082a30bce 0x10a41628c249083 0x309661284289afb) (w 0xa4c69780c51af9 0x35f641d81a50352 0x18941a3853d0171 0x272448e82c514b6)) (q (w 0x179c3c88b370f1e 0x10a408583368173 0xa3459280c5068e 0x26ac4118b370172) (w 0x25a44888d7d0b72 0x1cdc42c85e70f22 0xcc39e88671082 0x6941af883b0546)))))) (q (q (q (q (q (w 0x1f8400780130012 0xa361d384548173 0x20ec17585d71a5d 0xe2c60487a088ab) (w 0x35ec4e8885f10d6 0x218c2ea8d2f108e 0x20ec15184550172 0x2e63f081f306be)) (q (w 0x34bc60789370715 0x20ec22a85d510ce 0x15643f08d7903e6 0x2d221afc0b90912) (w 0x272449a863d0b4a 0x12242ac85e90f1e 0x4c1af88a30172 0x13121afc00f0012))) (q (q (w 0x208c270848b183a 0x25bc6be85b91356 0x1e3c3cc89691392 0xcc39e85e70f22) (w 0x1cdc05c845510ce 0x24007801306be 0x24444e48d248717 0x17b43cd87910f1e)) (q (w 0x1e121c5c38b1083 0x217c43385d51396 0x218c6bd883913a2 0x211c1af87370716) (w 0x1f8400780090026 0xb14559886a86bf 0x20ec2ea8d2f13a2 0x217c29881c9195e)))) (q (q (q (w 0x221c433884712fe 0xefc2d2863c8717 0x15640e4894709f2 0x17b43c789c9126a) (w 0x241c588a30172 0x136a1dfc00f0026 0x128c63084d7051a 0x1cdc019873d0bc2)) (q (w 0x13cc0f98847077e 0xd7c42780b9076e 0x4c004838b1146 0x2724340428d801e) (w 0x228c2f680b90f1e 0x4c3f0828d0552 0x136a05cc009001e 0xb443cf428d8946))) (q (q (w 0xe2e01988a286bf 0x1afa1dfcbff0989 0x144c2fe455985fe 0x2e415488530d7f) (w 0x30243c748598fc2 0x2c9643589ab8bce 0x36459988211075 0x44c0d281a9018a)) (q (w 0x13e44c484f69043 0x20842eb883a89ef 0x2d3c06d482181b2 0xd439e80b9164a) (w 0x36e00780130012 0x20842fb88610f09 0x3c0048013006a 0x20ec15184549313))))) (q (q (q (q (w 0x307c6548396964b 0xf5c21d4b338ade 0x1ffc59985751693 0x27a406280df058a) (w 0x19c459281b510c2 0x26243f085ed0f36 0x36c429835b1252 0x7cc2bc80350e7a)) (q (w 0x4c00488a3108e 0x31043c240db801e 0x219c0d282c50136 0x228c3f080c501b6) (w 0x262600780090026 0x1e7c41d82a30089 0x2445187e11312 0x36c433800f0026))) (q (q (w 0xcc2fb4989818a 0x4c00488a31312 0x262406c883b001e 0x17ac52987909313) (w 0x2624599c53114a7 0x2445180db10ce 0x32aa06dc00f0026 0x33c41d87ff05d2)) (q (w 0x33e0d480c501aa 0x6a42ea8c03051d 0x116c39e47ff834a 0xb244fc810510a6) (w 0x301c3cf875d059e 0x2442380db0356 0x2daa4c4c013001e 0x2f0c3d6818f0d32)))) (q (q (q (w 0x20ec15285d50ffe 0x33e06d80cf1312 0x298a3ffc5a510dd 0x6ec4d789111516) (w 0x116c5a5874a90df 0x264c43581050e7a 0x16c2808d2705e2 0x15e443786910eba)) (q (w 0x3c004801303da 0x44c06d88470356 0x7b606a80cf10ce 0x20ec437c2a508a9) (w 0x36c067886703da 0x7b613c886e819f 0x14c4433486f81b6 0x33e067886f1313))) (q (q (w 0x7240828d6910a5 0x298c36d86b903b6 0x16c0dd80d504ce 0x264e4f581da90df) (w 0x1d2c13381c914c6 0x6ec02d886f0a26 0x4c067878501aa 0x36c423800f0012)) (q (w 0x1b5451886da819f 0xd46b4486f84ce 0x21bc52349eb8a26 0x1e144f5874b036a) (w 0x3c004801303da 0x27fe20c89fe93d7 0x144c6b48a3181b2 0xcc43c28caf10a6))))))) (q (q (q (q (q (q (w 0x2400989eb1312 0x33c06d8847001e 0x33e42380db10b2 0x76a06dc1051ad1) (w 0x2e6402d886b1156 0x272c0e4886713d6 0x6d442c80db0e96 0x3c00482a50f0a)) (q (w 0x16c4c940db8026 0x72443389eb148e 0x36c289874b1396 0x21641528785036a) (w 0x36e009800f0012 0x1d2c44389cb10cd 0x4c06d85fd0a26 0x2aca198c00f0012))) (q (q (w 0x2744162886b0392 0xcc441d85d5051e 0x17f443385130e96 0x6a400980db110e) (w 0x1c740d2800f0012 0x36e00780090026 0x135a198c3070d59 0x287c2c246ad874e)) (q (w 0x1616298854f0c06 0x2aac59280f30529 0x9e40f981a50352 0x4c00485d70c32) (w 0x6a62118c2481e7 0x36c451885981a6 0x4c0078017058a 0x221e07988670012)))) (q (q (q (w 0x1f8415184231af9 0x36c4518279110e 0x219c0048013001e 0x2e842ba488781e6) (w 0x35340f9892906b6 0x228a0f9c5b90b66 0x4c00480db008a 0x221c144828b001e)) (q (w 0xe2a144c0f310ce 0x3c009800901b6 0x18046a0886a8517 0x213c298866f140e) (w 0xa2c39e886b819e 0x219c2f38791123a 0x207406d88a301e6 0x4c00780170306))) (q (q (w 0x103456740f38012 0x3fc4238787103a 0x33c4278bdd00ba 0x4c00480db1146) (w 0x5c06980f3001e 0x4c004828b0e7a 0x7cc38e40f3801e 0x2e415188531a5e)) (q (w 0x33c42780f30fc2 0x1cf4144857904f2 0x3c00980090516 0x3fc435881c81e7) (w 0x228c2f78791123a 0x3c004801301b6 0x4c1fd871c83e7 0x7cc433800f0012))))) (q (q (q (q (w 0x2eaa0f9c0cf109e 0x6943f082a301da 0x228c6bb80f303e6 0x3c009800901b6) (w 0x36c62088a281e7 0x4c00480f30f0a 0x332c41140db801e 0x69623d84a501e7)) (q (w 0x36c43383fb1861 0xa2c39e80cf109e 0x33e00780130012 0x2ea206dc5dd0871) (w 0x6543c741f396de 0x178c451874b0bde 0xcfc19e843f0bba 0xcf421d847b019e))) (q (q (w 0x35c3314289819e 0x9042ba40c7818e 0x17da06bc5090a06 0xcf421f42418862) (w 0x180c337428b867e 0x33c2ee828a87f7 0x140e1f7832e8517 0x179c45145098652)) (q (w 0x128c06d48678516 0x144c4e5874a90d7 0x72c6968786910f 0xcec1c983df07d6) (w 0x33c1c3838d067a 0xcec23d84788677 0xa2439b84a3198a 0x33c1c98387071a)))) (q (q (q (w 0xa2e14588a30bda 0x1dbc0c48c2910cd 0x12dc66288230516 0xe4c1c6847b0946) (w 0xa2439b80cf070e 0x33c19f833d0886 0xa2614487370bc2 0x2a02145c51317f9)) (q (w 0xcc3d1433b910e 0xe4c1c3838d0512 0xcec3ce4479819e 0xe1c1c6839308f2) (w 0x14c4518433b819e 0xa243d1833b0ede 0x33c1c98387071a 0x219e6a987348677))) (q (q (w 0xe1c1c682890676 0x1c9a19dc0cf0726 0x1c9e2148a510ffe 0x1ffe1f582550b15) (w 0x72a443c531187d 0xe1c1c683930676 0xd143a7433b819e 0x302c15389d09253)) (q (w 0x1e8c19d8785020a 0xe1c1c683930512 0xe4c23c879d019e 0x26260678387071a) (w 0x2d2c3a585db0515 0x180c33787a11392 0x1e7419e89890e6e 0xe341c981cb08f2)))))) (q (q (q (q (q (w 0x219c1a080cf070e 0xe1c1c683930512 0x17541c5428b819e 0xe3414487a30516) (w 0x1e140678393070e 0x128421e42898676 0x19bc49d85868517 0x34343c8433b8a62)) (q (w 0x19c030873c8717 0x2f44005828888f3 0xffc3b580150b0f 0x219e0318cea8ed7) (w 0x262628983591801 0x26bc48e866b1419 0x26bc48e88108cd7 0x264e1688c6e9023))) (q (q (w 0x2d224f5c4af0671 0xd8455243d387a6 0x138454a4a1f8bc6 0x2a2e0fe83249463) (w 0x34720a3c457028d 0x229c2474aa58592 0xb4c29c8624891f 0x2aae0c284c88a73)) (q (w 0xce2518c1b51461 0xd6c45a4ab38936 0x256e28a895a916b 0x31aa14ec29d17a5) (w 0x14544384b498a8a 0x2841ab800a96d7 0xe141e689888143 0x124206bcd3901ae)))) (q (q (q (w 0x11441e58989874e 0x161458287ae9743 0x187c49b892a8b0b 0xcbc19682c505f6) (w 0x180c29885850496 0x17744bb898e8b0b 0x15e41548b108c3f 0x144c3f988768f5f)) (q (w 0x274c23d888310e2 0x17f43d7887d09b6 0x187c43980351102 0x20fc12a833a92ef) (w 0xf7c20685130f86 0x1ebc438887d0c06 0x21cc01a88810bfa 0x2ac219dc9770c3e))) (q (q (w 0x220c2ec89d10b6a 0x352219dc2a90676 0x48a30fc8811966 0x2a6c5b647af81d6) (w 0x242449b866e92ef 0xaa456d4a9b8c06 0x2ea63d4866e960b 0x21ca54fca9f0c99)) (q (w 0x12ac251881f021a 0x144c4384bab9106 0x21dc3f98b109787 0x207c54d887d0a1e) (w 0x11ec1548a810676 0x135c19dc61f1756 0x301428984148c3f 0x16d4325884d079a))))) (q (q (q (q (w 0x2c462fe85d913a2 0x1f0c5888d031105 0x136c1d383df0a62 0x2c4630f833b10fa) (w 0x136c588840d10e1 0x2c4615488810676 0x14643c28421143d 0x17742208c990bea)) (q (w 0x2c442e98c511a92 0x2bf419d8b050c3e 0x3fc3f1433b8552 0x2d3c40f8cb30c3f) (w 0x2a5a50fc8811a92 0x1c0c3648a490c12 0x2ef44bb47038e0a 0x2db43b286e90392))) (q (q (w 0x23bc29a8abc8e0b 0x724270857f1836 0x33ec382830505fe 0x13845b6875d1222) (w 0x1f8c2898877107e 0x21e44368ca10bea 0x177450f88831316 0x22046a4895b10fa)) (q (w 0x10241ba470590e2 0x1ba43af8a4c86eb 0x135c1e489888813 0x24b430a80db09b6) (w 0x13fa06dc4a30c96 0x17d23afccb90b6e 0x144c1ad80d70b6e 0x35e2ee88710af2)))) (q (q (q (w 0x1c1430185311751 0x23be43b8579107e 0x2ac44bbc0ff103d 0x177419d87e30b6a) (w 0x287e18a89769313 0x2bc3e1805d1215 0xd341b6836b0476 0x171c6a6886b0ae6)) (q (w 0x329c43b8a1f109a 0x30644e2896110fa 0xcec3f188711312 0x36e2ee80db0946) (w 0x102c1b5cacf12ed 0x1f8c477887d10e2 0x41443945738676 0x15ce19d87e30ae6))) (q (q (w 0x15de2cd825b0aed 0x21da2cdc41912d5 0x21361a6835b179e 0x211443b883f0f51) (w 0x1e844e4884d1286 0x23be382887d0a62 0x1d3c32681ff010d 0x854193474f8a9a)) (q (w 0x43440f42158c9a 0x300c10a4327862a 0x193c2a683d70f52 0x16d429883270c9a) (w 0x21dc38285790bb2 0xc9e1938328842b 0x16d42ec8313069d 0xf5e08287e2869f)))))))) (q (q (q (q (q (q (q (w 0xf0c193490b90e6 0x21cc43f883b069e 0xc9c4e8887e864f 0xc9c154890a864f) (w 0xaa41eb432790fe 0x242e1368d1c869f 0x2db24c4c4b7056d 0x2a5e4e48a1f1616)) (q (w 0x1764193898912ed 0x35aa582c83b10fe 0x3f4384850f151e 0x36c43a883b0aca) (w 0x27164e288709617 0x16443b9c88b0ee5 0x2c143f18a590bfa 0x222e43f85d91076))) (q (q (w 0x62c5eb847b1265 0xc3c33b87c307d6 0x36c43a8843103e 0xc9c4c785310b72) (w 0x92c382888b10fa 0x20ec43f8a590ee6 0xca411d83c2960b 0x16d43b98b050c9a)) (q (w 0x176441d8a59131e 0x25da52cc32710fe 0x1f8c1938651096e 0xfac52e497794b2) (w 0x29762a6887d0326 0x62469d8d190efd 0x193c23d84b7103e 0x29743e186770c2e)))) (q (q (q (w 0x176441d89770a9a 0x36c43a888b10fa 0x1f8c43f8705064e 0x1f8c50f824b14b2) (w 0x296430f461794b2 0xcac49383c28c3f 0x187c40f8315096e 0xc9e30b83271076)) (q (w 0x260449185a712d5 0x26341f084ca8c2f 0x1d8c29c824f12de 0x1d3c5b687a9157a) (w 0x138429886050c0e 0xbec01f44cb8392 0x33ec3268a9906a6 0x15342a8855309f6))) (q (q (w 0x1ea435489c90ea6 0x2b1c3d687a10f4e 0x6140e484cb0cde 0x12dc6b5881f0732) (w 0x21dc66184e108f6 0x21f42898bad0a62 0x25fc2fe85b50b72 0x21e44368871131e)) (q (w 0x21d421885d91076 0x1c14193880101b6 0xf9c39d403f90fe 0x294449e841b07c2) (w 0x193c32886010a9a 0x11ec07f881f062a 0x21e443685310c2e 0x63c21885d90c6e))))) (q (q (q (q (w 0xc9c4c087051002 0x21d401f82a90fc6 0x21c21a9c87f01b6 0x1543e18343197e) (w 0x1c8408e8723151a 0x16d42f98a970d1e 0x20040c78981138a 0xfc15487e3064e)) (q (w 0x21dc2ec80db10ea 0x21fc1a9887d1616 0x21fc1a78afc807f 0x33fa06dc03f10e6) (w 0x2f0c10a432784aa 0x21f41a789d10bfa 0x21fc01f887301b6 0x36e1a7887e807f))) (q (q (w 0x85617f83051351 0x1d0429e89350c82 0x180c2648ad9123e 0xfc4418879022a) (w 0xaa43f180d30e0a 0x137c22d411590fe 0x21dc3a9887109d6 0x14c433787f30f4e)) (q (w 0xcda1a7c7050c06 0x272402c84290d02 0x13a41a386bb12d2 0x1d343a187410a76) (w 0x1662628921077e 0x29521a9c5770b45 0xd4c297889100fe 0x207c5fb805907be)))) (q (q (q (w 0x21dc0e484e101fe 0x17d42db85b908b6 0x180c43c88710a2a 0x220c15487e30e0a) (w 0x36c43985dd007e 0xdc202cc11510fe 0x2724438884d0a26 0x1e841a1887707be)) (q (w 0x19bc1a787f31242 0x180c02c887d0a62 0xfc441887f0e0a 0x21c202cc0db10e6) (w 0x116c438407f86b6 0x1fc21c85cb022b 0x21cc02c85dd08f6 0x10f203fc87f01b6))) (q (q (w 0xefe2ee834f8b72 0x14f429d82af156d 0x24743db861d0c42 0x1d943ae87610dd2) (w 0x2dac2fa44cb8c06 0x21b42658b4b10fa 0x7242ee870510f2 0x122403f8877077e)) (q (w 0x21cc02c847b08fe 0x21fc01f888301b6 0x1ee420487b480b3 0x23bc438407f8c7e) (w 0x1224343861d01b7 0xbfc436847b08fe 0x1c14301807f060a 0x72438287f310fa)))))) (q (q (q (q (q (w 0x12143f943bf90fa 0x1c1443e83bf10e6 0xfc441805910fe 0xefe02c887f15fa) (w 0x13cc1df8afd107d 0xfc441805910fe 0x73c2db85fa877f 0x21dc2a68bc30bb6)) (q (w 0x102643f8059077e 0x1c142988add10f9 0x220c301823c8997 0x1642658705007e) (w 0x36c337423d90fe 0x21cc23d8add10fa 0x102411e8ced181e 0x220c30183bf10ee))) (q (q (w 0x16443f8705007e 0x36e0c2880080b3 0x24d411ec70309ed 0x15a410743bf9392) (w 0xf0a107c3c305da 0x96e10583ed04b6 0x16443a833b07ad 0x16dc08a433b90fe)) (q (w 0x16443a85731972 0x45643f803f1106 0x15cc08a80d710f9 0xfc441805910ea) (w 0xcec439403f90fe 0x166019803f807e 0x20ec3848a331ad9 0x456146887481af)))) (q (q (q (w 0x33ec27d86810079 0x1e3c6b889111392 0x13842f6879b0f22 0x72443c886d0732) (w 0x21cc44180d710ee 0x2dd219dc03f00b2 0x2db4589854d069a 0xf5e4e481c90bc2)) (q (w 0x35c43b85ed0f1e 0x1644398d6b007e 0x35e43888830676 0x30a19dc3e30989) (w 0x122c1c1440984ea 0x132e01988728917 0xf246a48ba10875 0x21dc41f8b5689bf))) (q (q (w 0xd34438835b081e 0x1f0c5a788830876 0x2f4c0c28191103e 0x20046a48ba107be) (w 0x21d41d3849108ce 0x124226fc4df18a2 0x10e227bc3f3154e 0x13dc1ad847108a6)) (q (w 0x2e8401988730bc6 0x114e43884df074e 0x179c3c789c916a9 0x114c238c877069a) (w 0x19ba229cba10876 0x245226fc4290b4e 0x114c26544f7925a 0xf341e484f688a7))))) (q (q (q (q (w 0x14e62ee833889ef 0x34d2229c453007d 0x15743b3453b8392 0x2632240c4810a7e) (w 0x1b8427583450362 0x21b402985570aaa 0x169432188f710f2 0x244418386410c12)) (q (w 0x1c1443f85e70f22 0x157c1ca453f9212 0xef4364876d0a76 0x131443f887910da) (w 0xc1c32086090c86 0x21fc2f3879912de 0x21da1cac9090e0a 0x21d445a853b8a76))) (q (q (w 0x35241838871072a 0x2424382887f1102 0xe561a1853f10fa 0x13ac27782090901) (w 0x23dc43c886d072a 0x190430485a50c86 0x179c3c88911060e 0x14fc484870510fe)) (q (w 0x25a4183890f03ee 0x1c1443f85e70f22 0x12d424843959212 0x28421d4481895e) (w 0x13be032837289d7 0x1ca229fc9810851 0x1ac622455188a6 0x154c57881228aa7)))) (q (q (q (w 0x352421084171076 0x157e30c870510fe 0x100c0348867067d 0x213421d848100fa) (w 0x220c2f7878f1392 0x200440f87c3169e 0x1f8c0c781890326 0x3524210883b0abe)) (q (w 0x15ce30c870510fe 0x21fc20b84230a7d 0x2922211c6190e0a 0x21e4436853f8afe) (w 0xaec11080868aef 0x15dc4418b3d12f2 0x308c26480c508f6 0x20ec5e983e70852))) (q (q (w 0xbc43f184170b82 0x1e644b7879112d2 0x15cc2af84230bde 0x1c1443f8d490b72) (w 0x15441b542218c32 0x88443a80830fc6 0x15e46a485c70b72 0x1f8c1ff836a8443)) (q (w 0xdae4ce8d490106 0xf4c58c44239a92 0x28bc40f87c30902 0x1e6449a896f072a) (w 0x220c5fa85ef0f1e 0x2841108491175a 0x352421188751076 0xf4e30c870510fe))))))) (q (q (q (q (q (q (w 0x18b22a8c4810875 0x250c2de8cd11a52 0x12045fb83f70122 0x2e8c40f87c305ba) (w 0x63c0c481931002 0x108c43a82210af2 0x352441d80a10922 0xf6421c42dd87a6)) (q (w 0x145c1a585e3129a 0x20041fb837906e6 0x62c0c287c31a9e 0xb743f18551103e) (w 0x20ec24880a107a6 0x15e430c87051a92 0xb7621188750442 0x119c31785b308b1))) (q (q (w 0x21d40c288011746 0x307c308838f0846 0x220a1bcc81f1a92 0xd6c42683d390ca) (w 0x15e46a4847b17ea 0x21344414439871e 0x15466a48b4f0aa2 0x220c2f08d6b1981)) (q (w 0x157e2bc835b109a 0x15442af8379184d 0x17bc3c789c90872 0xb74308838f1a92) (w 0x1c1443f842310ea 0x36c26442dd8c32 0xbbc2a3863108de 0x219440f808708f6)))) (q (q (q (w 0x15342f08b4f14e6 0x25bc42689471106 0x17bc3c787991392 0x20ec1a6835b10ee) (w 0x21d46a483850af2 0x1864382887f0846 0x11ec24683d281b7 0x145c1b842ef9a92)) (q (w 0x11bc32386310752 0xbbc3e888011746 0xb7406d83850af2 0x1c1443f842310ea) (w 0x122426240db8c32 0x8f41bcc3e105df 0x207c5a78883107e 0x21b443b84e101b6))) (q (q (w 0xe642bc843110f2 0x25bc3c789351392 0x352416e85ef0f32 0x1c1443f842310ea) (w 0x3524110844d0c32 0x1e3c49a839481b7 0x3e438742218bde 0x8f61c2874681f3)) (q (w 0xb762d7841d0439 0x21fc6a4835b08e1 0x21f21cac6190e0a 0x21d21e9c0db01ae) (w 0x10ea1b5cd4906d6 0x8841e94423895e 0x88630c870510fe 0x10ec20385410901))))) (q (q (q (q (w 0xe5406d887d1a92 0x353c09183730fbe 0x13240c781910fc6 0x124420081a11002) (w 0x3524110881f0846 0x25bc06d887d072a 0x21fc1b585e70f32 0xe545fa86190e0a)) (q (w 0xe5421d42219a92 0x11ec29d436b9a92 0x207c2598883060e 0x3524110836b096a) (w 0xdae30c870510fe 0x178c288805115d1 0x3524218883b06d6 0x36c43e822107ea))) (q (q (w 0x35c401e8b1286d7 0x21e443681c919f6 0x2abc48884e10862 0x1e443c789c9082e) (w 0x158c43b85ed0f36 0x170406d887d0b96 0x1c1443f8d4906d6 0x36e11083b70c32)) (q (w 0x8862b584b31ab5 0x303a1b5c0db10e1 0x247449a861d1646 0x2b9c3c8878f055a) (w 0xe5630185e715de 0xf4e26d845309ad 0x3242203c5e10d95 0x128c1e9442386ca)))) (q (q (q (w 0x11c610384f08873 0x1206264818f0729 0x1202278c48d1961 0x12062f3879912de) (w 0x124229dc57f0e1d 0x2912248c49b0942 0x154612c86770786 0x27ca2afc6151981)) (q (w 0x183c3278733048a 0x15ce4f78a0a8ad7 0x25a43a6867101be 0x9142ba45778e86) (w 0x201c07687e8848b 0x844641457590e2 0x311c42842118572 0x30f215cc5dd0842))) (q (q (w 0xafe15f843f06da 0x140406a801f1345 0x1406201886686db 0x17ce3f580d11011) (w 0xa2439c45fb90e6 0x187e067885e8c2f 0x1a1e07480f10c2d 0x293a354c0350fd5)) (q (w 0x2022365ca8301be 0x21fa381c8cb1506 0x106c37744cb8996 0x66c1ac84948ddf) (w 0x125650d8511165a 0x211a2a3c5471a89 0x6ac05c885317ca 0x207407f80cf10be)))))) (q (q (q (q (q (w 0x33e0438d77062a 0x6ae4838231181d 0x2c2394c13b02fd 0x174c6a547338aa2) (w 0x1d1e2e98cb88e73 0x14e23a7c49d1a7d 0x7b442e4539895e 0x1d4e0f7878883db)) (q (w 0x10fa3b1c30d1005 0x12cc27b47678842 0x1db62368cba89ef 0x1b2a3bfc4b91ae5) (w 0x148426146cb85a2 0x1836133860c8987 0x1422a5c61f0a95 0x359c33f4051834e))) (q (q (w 0x19fe05f88f2834f 0x262029cb9b00a5 0x8e605880ab0472 0x1e263fc80d91101) (w 0x13623d4c6151a41 0x2f323dac465093e 0x4e42c347b78e12 0x8244f447c3827a)) (q (w 0x1e6c33882cf1892 0x22923efc791123a 0x2a9c56784a51542 0x200e44a81d88fe7) (w 0x8c42bd83bd0985 0x2bbc60784c5156a 0x5540c887c68af7 0x5f40c0812d0112)))) (q (q (q (w 0x20fe168893e903b 0x1402426c0ef0135 0x1ec0b0450180fa 0x58618881fd0786) (w 0x21bc010801d1529 0x72445589e903b6 0x760da84e104ce 0x2b741f688b1058a)) (q (w 0x1122428c8470552 0x211c4288871054e 0x2144086882490a3 0x274445e85e51322) (w 0x176c28c82a70baa 0x175415385f90bfa 0xa94449485190e2 0x217e01988b890bb))) (q (q (w 0x219e25286ad159d 0x303a445c5cd11c1 0x17aa448c3bd0776 0x12c455d47df8fbe) (w 0x225615385f89127 0x88a382c7051316 0x136c1d384f70672 0x23be25185d909ae)) (q (w 0x23ce26b83a709b5 0xac22b8c5711455 0x23bc46582b184ce 0x274453885d90e0a) (w 0x23be1548125018a 0x219c56783c90445 0x17f248ac9c70a72 0xdbe45d82a906de))))) (q (q (q (q (w 0x1afc48fcccf11c9 0x37c61b88ef1206 0x88c23588171102 0x137426d849f0952) (w 0x39c10b422386de 0x23be2f289410e6a 0x2b0447780651175 0x1c142f289410b86)) (q (w 0x88e094822304f2 0x1afc03683690255 0xaa41118c4b1176 0x24541b784db09ba) (w 0x43415c88ca8257 0x4a403580650e6a 0x17f409588350d7e 0x1b742d58c388257))) (q (q (w 0x22ea111c725152a 0x57a095c2a90256 0x1ac3d742b98f86 0xdc41d68c0086df) (w 0x1c9406a860c86e3 0x1d8435c86e3135e 0xeb613380d58dce 0x177455983c1159d)) (q (w 0x41407f88cb106a 0x4ae09587f91176 0x11821e0cc4d0141 0x1d6a09ec13d08ca) (w 0xcc47f44618392 0x1d6e1a3886e8e0b 0x255a3d7cc9d0e09 0x1f0e0ed81d904aa)))) (q (q (q (w 0xac406287af0f11 0xac644081b51102 0x49c139806b1369 0x3bc4f841278eae) (w 0x250445d8127054e 0x4143fc82a70bca 0x193a093c2b10e0a 0x2612153c6150962)) (q (w 0x2dca064c9e90192 0x6445e942b18b6a 0x22ec1518a7e8963 0x1d5e2708c808e0b) (w 0x1ebe06f82671461 0xe0c514868d0439 0x23be2d7841b083a 0x274a245cb6f0915))) (q (q (w 0x4c437749158816 0x14f42ad8ab51352 0x188460783010732 0xf4c23d8491140e) (w 0x247443688790c06 0x35c3c789350f22 0x36c4408acf103e 0x132c205851110ee)) (q (w 0x6aa098c03f0bca 0x62c26741ab890a 0x179401f43d387d6 0x24861b588808923) (w 0x162a247c48f14a5 0x93c3618d3b077a 0x34c16a89a90de2 0x189452981b10c0e))))))))) (q (q (q (q (q (q (q (q (w 0x1dec5f0899f0cde 0x1e443cb891d166e 0x14c443688790bde 0x1b0e3f18921007e) (w 0x1e443338d4f15d9 0xd6c08a85ed07d6 0x14c41fd88711106 0x21cc490803f10ee)) (q (w 0x27341ef86c300b2 0xd6c1b94115807e 0x2e9c4388d4f0686 0x162a378c3df07d6) (w 0xfc2988779022a 0xe2c2f641159242 0x248421c88830ef3 0x10e601f85e50996))) (q (q (w 0x2474378848f099d 0x21d42f787490f22 0x14c443c84cb0872 0x248401f85e510ee) (w 0x454129824f0d86 0x14c46838d3a822b 0x181430389288873 0x24743ab886d0cde)) (q (w 0x10e42988c5d0362 0x1e3c4e487970ef6 0xfc2f687911222 0x2d4a01fc921022a) (w 0x8ba08ac53117c2 0x8be21d835d00da 0x187221cc63701ad 0x2c22247c4c5073a)))) (q (q (q (w 0x1b32302c261081e 0xfb42cf83211476 0x317c320854d08f6 0x114c23a8149042a) (w 0x83429788791076 0x180c31082c50c3a 0x246c40f8791123a 0x17ac3c789351102)) (q (w 0x21fc43a84391106 0x5743c244758922 0x854320847b12f6 0x1b0e43c814906de) (w 0x2ad427d85ab1585 0xd341ad88770392 0x2d4462f864117ea 0x180c248887f10da))) (q (q (w 0xd6c5ab88768de3 0x21fc5fa863b069a 0x22441f847858922 0x123c26484c50322) (w 0xc1433687170f0a 0x1b0c4008b830de2 0x25bc4e4887910e2 0x188430e820d0f32)) (q (w 0x207c3c8891d0c06 0x17ac3c789351236 0x1f8c23a849110fe 0x21d421c88830af2) (w 0x21b429d43f19102 0x21fc43c848108fe 0x12042448c230922 0x11d6248887f10f2))))) (q (q (q (q (w 0x21fc14e83a103ad 0x11d448e89690922 0x2474301861d12d2 0x124443f85eb0f22) (w 0x220c1b5888107e2 0x124426588750872 0x16ac5bb84fa83af 0x9c5f9429d882e)) (q (w 0xfc43e436b8042 0x2f8a0ebc1d7007f 0x31fc0eb43f19ab2 0x207c25284ca8873) (w 0x24d421c847b1212 0x36c44085e90f1e 0x124443f81d710e2 0x68c503443981ae))) (q (q (w 0x4c462f891d0a9a 0x207c2f583070f22 0x220402c8873159e 0x124443f81d701b6) (w 0x21c421c845301ae 0x35e1c7855e80b3 0x31e06386f705a9 0x13a01fc059007d)) (q (w 0xe5c050404f87aa 0x204c06987f480b3 0x209c2438aaa81b7 0xb341de8a288263) (w 0x24d4664890f0c7a 0xe6c3cd878f0ce2 0x10bc2d3841b0bd6 0x13144df80df1416)))) (q (q (q (w 0xa8c11a41a392de 0xf2c04a41d79096 0x2bc05483ab0826 0x212044c08900c2) (w 0x21644d80af0756 0xb9417382110486 0x7ac12c8084812b 0x23040d686b6810b)) (q (w 0x9842ed8a6d118e 0x17e438288cd0496 0x2543d989d1065e 0x1754151884b05f6) (w 0x39c23c80ef01da 0x256151884b0ac2 0xcb2054c2eb0651 0x1b32108c32905b6))) (q (q (w 0xbac1fc821b8436 0x86a11ac2a30bae 0xcbc10dc2eb0bae 0x212c11a424385d6) (w 0x1ba435d8802846b 0x2ed43d142598386 0xa8c36742db958a 0x1d3c5818d5287ab)) (q (w 0xe142348bd487f3 0x3322209c8bf07f2 0xf5401f443981be 0x37c1688cc887ab) (w 0x98453c8cf888a7 0xb9401f44758496 0x120663685ec85cb 0x22b2248c0df1011)))))) (q (q (q (q (q (w 0x1c94248846d1306 0x99c2f6879b0ce2 0xbd418887c08923 0xbd611a87eb1096) (w 0x23044e084e10849 0x20241db82b301a6 0x11b42348c231aa6 0x230c19582f508c6)) (q (w 0x8d43f588ad05d6 0x11a424a8d5285eb 0x11d40fc88c108c6 0x272420582f50d9a) (w 0x1e3c45686bb12d2 0x212c2f6879b0f22 0x7e601f82350fd6 0xc543148d150979))) (q (q (w 0x2ab42b28709190a 0x1eda17ac60f19ba 0x1e8a24ac40b0a22 0xfa25ec46308d2) (w 0xa2c00844cb85d6 0x974195428b9566 0x185432744fb85ce 0xbfc35e455f8bbe)) (q (w 0xfc2314c60b04da 0x18d21f8c5e306b6 0x28f44c646b79342 0x18fc38c842f045a) (w 0x19c449a89bf0f5a 0x1af630186d50dba 0x19dc12e81fd0e51 0x1bc62988a188d87)))) (q (q (q (w 0x22f238bc26f1215 0x1c6615488fd12fe 0x2afc12583a50039 0x22c415488510e53) (w 0xa123a7c2a915ba 0x2cfc16887af0eb6 0x22ec13381b5100e 0x20e42ea89950ee6)) (q (w 0x1c644a985d90b22 0x2b742fe88b10e9e 0xaa42f288b7108e 0xbec4f38a9e850b) (w 0x1754289803f1116 0x17644e885fd0b6a 0x16461428d7b0552 0x17f4289872911c1))) (q (q (w 0x164438c8d7b0552 0xaa43974591850a 0x2c7c30b4719850a 0x164401f8c350e32) (w 0xa161428d7b0552 0x8440fe8b5d0fd1 0x232a2c8c2a51662 0x25fc2c84719824e)) (q (w 0x35444864591854a 0x164400980091636 0x231a2c8c5d5054a 0xfc609874f820a) (w 0xa1401f85910fea 0x129c6158bd08b23 0xd6c2db8bfc894f 0x1e162898af712c2))))) (q (q (q (q (w 0x126c46f47af8bba 0x126e22084d709ba 0x28c23f1c4ad01ad 0x1d6e13387250eb6) (w 0x20c425b89f716fd 0x2d82400c5dd01fe 0x76c66a880380ba 0x2afc06a82af041a)) (q (w 0x724657801d1156 0x23a440088fd04ce 0x1e144704801836a 0x231a3c2c5dd1002) (w 0x22dc3fa87850ea2 0x1f023a8c591050a 0x36436c4785820a 0x20060da8a468db3))) (q (q (w 0x9842078a4b0b45 0x10a43e4840f8b4e 0x1a5c4df87ad0e46 0x41440086dd0ce2) (w 0x206a40fc0d90a2a 0x347c0ce8a730b1e 0x212c46689870b1f 0x209c10087c89077)) (q (w 0x1b7434b80ff0e46 0x212c06c81b5148e 0x12ec3e4486d806a 0x474391882700aa) (w 0x1b740c7869701fe 0x11f417882811012 0x21b41628323063a 0x99c425883b0c6e)))) (q (q (q (w 0x36440f8719006a 0x163a18ec5150982 0xc744bf44bb8bb2 0x200a18ec5910ea2) (w 0x147c1028cd5055e 0x22ac06a801d03b6 0x99c0da8caf157e 0x16d468540d58392)) (q (w 0x1b7c30e42058b76 0x200e06c875a8b1f 0x1c8c214840f0f99 0x19c434b89bf0f5a) (w 0x36413387250dba 0x116c4ad880311ca 0x177428a85f50b6e 0x207e25b8b7e881f))) (q (q (w 0x1d442c8840f0639 0x322c2448a28863b 0x18fc607841b068a 0x1534214842f0c06) (w 0x24d44df87ad117a 0x19c427f851b039e 0x291c45886d50dba 0x22cc44285e50eb6)) (q (w 0x22ec0e7c1b501b2 0x22c2207c5b70ba6 0xc742c884ff81aa 0x280c54486e29077) (w 0x4ec33981ce90db 0x211c19581cf8d9a 0x209413389dd100e 0x6d443682fb01fe))))))) (q (q (q (q (q (q (w 0xc8c107486d8c06 0x1864423886d041f 0x99c30189dd100e 0x21b62f2851b153a) (w 0x1b5435e893516a1 0x1b6452382cf0592 0x1af6459888501b2 0xc1c19581cf1049)) (q (w 0x6d410786bd05f6 0x27744038619108e 0x179428d82670c06 0x103c41d8a9d10da) (w 0x73e18e85910ea2 0x20944568b3b056d 0x22f442380ff020a 0xd9a107c8bd0bb2))) (q (q (w 0x2cec18a881d01fa 0x3fc35288ad104a 0xb4441f86dd020a 0x22f4107880701a2) (w 0xc743a88267039e 0x14fc32240d18b22 0x10a417d83450b4e 0x11f41958c23085e)) (q (w 0x131a07ec54d0ad2 0x201c0c78c0d0912 0x72c2d08a0107be 0x1f1c1ba80fd02b2) (w 0x25bc07f8723104a 0x1b7449a8697137e 0x35439288b10daa 0x99c459888501b2)))) (q (q (q (w 0x22b442384bb117a 0x1d4406888bb020a 0x13fa07ec31d0b22 0x346c36e41598a1e) (w 0x98406c87250f8e 0x12ec45e815901fa 0x211c13380d11176 0x3463a88591063a)) (q (w 0x3f613f89db1915 0x32dc070875d0c19 0x13843ad88ab0c06 0x1fbc68084190e32) (w 0x176c2ec87eb0d52 0xbfc0e241cf8bba 0x22ac4fa810901c2 0x99c0da81c90eb6))) (q (q (w 0x9ec57b86b2838b 0x121408781c50fde 0x3f42db87e90fe2 0x17d42e987f90c06) (w 0xec0ea41c584ce 0x22ac06680e103b6 0x116c3f781c90eb6 0x1fa43f881c50fd6)) (q (w 0x7162fa85b7036a 0x15341628bc908c1 0xbec43789ed141a 0x1fbc3ad85cd01c2) (w 0x16d40e287fb0ebe 0x25fc13381cf0bea 0x16c20e2c7e90a2a 0x283437e861b04b2))))) (q (q (q (q (w 0x14f4070886f021a 0x1384657875b0b9a 0x73e1338419036a 0x164414280d10389) (w 0x92c5f740d18ea2 0x1543ed85a305a2 0x302c386846b0766 0x11441b883d1032e)) (q (w 0x1aa4095840b09ba 0xd4a0e2cc610a2a 0x11043d78c0b0766 0x114428a8637038a) (w 0x716630840b09ba 0x1fac3f781cf0255 0x1fec25187b71732 0x102c6308515038a))) (q (q (w 0x1f843f687f10fd2 0xda4025870c838b 0x2a1a0cbc40b032e 0xdc463081970ebe) (w 0x65e28a840b09ba 0xd6c251880311cd 0x318426e8371032e 0x233a0cbc5150816)) (q (w 0x236c3af80d90eb6 0x1d6c4584197832e 0x65c45e80d90ebe 0x16443a880d1038a) (w 0x316c1614197850a 0x16d42dd86a5031a 0x1b3465c86dd0f92 0x20fc19082610646)))) (q (q (q (w 0x17ec2d1835305a2 0x11ac1d9812b1012 0x145413c8385158a 0x212c20584dd12fe) (w 0x1e8c61687c083ab 0x99c31b810503aa 0x318420584dd08a2 0xd4c1d9805883ab)) (q (w 0x75422087af06e2 0x102c63084dd08a2 0x233a02cc5150c6e 0x17d42db80d508b6) (w 0x16454285150bba 0x16443a880d1038a 0x71202cc197050a 0x1d4414280d1020a))) (q (q (w 0x212441241d58b22 0x22b465e85b901fe 0x1d440e2815903aa 0x22bc0cb82850b22) (w 0x239202cc0d100b2 0x16dc22d40d19006 0x65e242859a82b3 0x25820e2c5f7117d)) (q (w 0xa7462941d58b6e 0x25a44e48831096e 0x17b43c8878f01fe 0x41446381c90bc2) (w 0x45e08b81da841f 0x23e410780d511f9 0x331c30b40d591c2 0x4f624f813c841f)))))) (q (q (q (q (q (w 0xb1c0c7836d1591 0x1e6c34c86e904ce 0x8ca13dc2070bd6 0x8ac2ad81cd1682) (w 0xa45e841cd860a 0x2b9215bc4d10882 0xc8e164831d8c0e 0x10a206ac05901a9)) (q (w 0x12dc06c8443082e 0x231c1ad80ff1062 0x17ac3c88969020a 0x20c21a9c5df116e) (w 0xd4c47c436781fe 0x231a1a9c0d500b2 0x1fcc1b343698066 0xdb630f8033118e))) (q (q (w 0x243a1bac27d0851 0x11ec47b81a303d2 0xd6c1ba84170886 0x291c31a88c70bc6) (w 0x22744748619006a 0x25a43cd86710f32 0x17ac3c789350f22 0x291c1648b4483d3)) (q (w 0x23a407d81030db2 0x1e6c33886e9113a 0x21ea1bac8fb0bd6 0x7a41ba43d184f2) (w 0x23f41b688d511f2 0x23e445b80d506a6 0x13a431240d580b2 0x1e44646891d1022)))) (q (q (q (w 0x23ec57285eb0b4e 0x19520f4c05911f2 0x51433143539a66 0x33407086c51a3a) (w 0x99c0da886104b2 0x23a42f5879b0d76 0x7a416782c9113a 0x51602c88f911f6)) (q (w 0x7a652984e9085d 0x25a4062836d9346 0xdb21bac5eb0f22 0xdb62f5879112d2) (w 0x10b41ad84ef0c2d 0x103c38088e0881f 0x58c1d883ab0102 0x37c40982f108de))) (q (q (w 0x1e321d5c8e9018a 0x116e2378c950a5e 0x118623d8aab1061 0x12ee50584170899) (w 0x178423d81a311f9 0x2274474843f0876 0x25a450584170f32 0x2632277c5eb0f22)) (q (w 0x1ba43cb81cd19ea 0x13fe3c789350f36 0x23f45a784611265 0x106c25d88e109fe) (w 0xb1c50585a7082e 0x3324103845b1026 0x23a41cc83ab1346 0x231c1338279113a))))) (q (q (q (q (w 0x1e6c33887f5006a 0x27243c8891112d2 0x17ac3cc896f0f1e 0x116e2f087e28757) (w 0x116c47e834509fd 0x12ec47084ef0142 0x169c20d8207058e 0x282c4d18cc9085e)) (q (w 0x2274474861f01be 0x19c401a88c704ce 0x17ac3c889690f36 0x31dc1568d0e88c3) (w 0x23a41338935039a 0x1bec66a8c768977 0x12ec47088a508f6 0x231c474861f06de))) (q (q (w 0x12ee40989350fea 0xdbc09180650c2d 0x4e46b28bd089df 0xbec18388311402) (w 0x13bc21688e11a1e 0x268c25d8cc889ff 0x231c30c84ff018a 0x1ba43cb878f006a)) (q (w 0x204c2f5879b0ce2 0x28225dc7f508c2 0x187c216876708b6 0x20bc27744ff8bc2) (w 0x23f401a88c709fe 0xeac23088130976 0x12b419c43ab8fea 0x512230c5e10673)))) (q (q (q (w 0x22dc02c88f90756 0x1f8c5e8414581aa 0x235414685e107fe 0x11ec18389388757) (w 0x11ac26d88311026 0x12ee24d83ff10ce 0x204c06f82d10fcd 0x126c25d8bd108ca)) (q (w 0x278224dc8fb06ae 0x180c25dc45305a2 0xeac24d88fc89ff 0x2354041835b06ae) (w 0x2bfc46343ab86d2 0x11ec665449b8066 0x20c447d88fd0876 0xffc253450f938e))) (q (q (w 0x231c041850f051a 0x1fd41d5849b0066 0x23e406a814511aa 0x185a06ac8b700b2) (w 0xa8c61a8b1f0e5e 0x23e21d5c03f028b 0x1fd224dc0590066 0xbac15b44a781fe)) (q (w 0x7346118c1a856f 0x25a449a84290b5e 0x1e5c10682cb0dd2 0x21643cd87910f1e) (w 0x36c47e85eb14a6 0x2e4c47087931026 0x10842538831000e 0x23ec3fa889d11d2)))))))) (q (q (q (q (q (q (w 0x73460d4007856e 0x16bc20b844d11c2 0x1ba44b489350852 0x1e3c3cb820d0596) (w 0x294c42c879b0f22 0x6444e88e90bd6 0x204c06d87f50c2e 0x1fcc3f1847681b7)) (q (w 0x23f42f0895d10ce 0x36e47d861f01b6 0xa545f3802d06e5 0x2f444a18d6307e6) (w 0x28630b861f0142 0x3134050846514f9 0x129406d82e90d0e 0x231c1b38007056e))) (q (q (w 0xeac3fa803f0936 0x16447c88b701aa 0x331c2538830800f 0x35400383690756) (w 0x1e02c88f9116e 0x28602c836911f1 0x2840a282410fe9 0x235445b80d5007e)) (q (w 0x40c18f40a1800e 0x107420d80210736 0x2a3426484cf023a 0x1a640c780d30852) (w 0x25bc3c889690f36 0x303206ac5eb0f32 0x122c6134037806e 0xf640bc40db8d8e)))) (q (q (q (w 0xd6c017414582fa 0x12841ee41cd8a22 0x2734503424186ae 0xb2e12f8b48856f) (w 0x29a2175c0330fd5 0x1f242f580d300ba 0x114426e431f9012 0xcc46643dd89b6)) (q (w 0x122e019880888a3 0x1bba24dc5111ad1 0x1324247857b02ce 0x180c2468aef0df6) (w 0x1e644b7878f126a 0x1e4448e8a07041a 0x14144c641678bce 0x46e08d803e891f))) (q (q (w 0xb3c6248209050d 0x141638287f8894f 0x2302287c1bd1099 0xd445f4515806a) (w 0x14fe09588d88a37 0x211224ec49d0abd 0xd4404415982b2 0x163c2d387268ab7)) (q (w 0x163e36b87248af7 0x29ec67680430669 0x51e0a3815a8087 0xcd623584650015) (w 0xf761ee8c7109b9 0x13762b383610a0d 0x29aa283c5131179 0x141e28382a50baa))))) (q (q (q (q (w 0x159e46681050ff5 0x141c01f8cdf1199 0x22f2283c56719ee 0x2882283c5070f5e) (w 0x159e0da87251946 0x10a2c8c5a50c41 0x25cc0848427004a 0x1e843d38917126a)) (q (w 0x123e398848e8087 0x10e62c84190085 0x99c15080410cfd 0xaa40ac88ae8b37) (w 0x41c0708d1c8b63 0x280c392827f1716 0x99c05f86e90ce2 0x13f443545bb836a))) (q (q (w 0x1eb227ec5db0946 0x20941fd83070b76 0x187c4d680071166 0x304c01f82a915ba) (w 0x16d42dc84fd0a0e 0x56454085b1131e 0x1ebc3f440078552 0x144c4574007800e)) (q (w 0x13f63f682a90bfa 0x43c13f8b8b1599 0x159c3ac867104b2 0x99c29880bf1432) (w 0x33dc4ff4567836a 0xfc35f8531115a 0x1fa42ed85f90baa 0x339a2d8c0070d7e)))) (q (q (q (w 0xf741ff8c0b027a 0x99c20c89930fb6 0x2ff41ac85b90b6a 0x16dc2ed851315ee) (w 0x1fac01f87e912c2 0x1c2d882a9054a 0x3412003c05909fa 0x176c003853f194a)) (q (w 0xd662ea8894800f 0xd1c0668d1d0f85 0xb3c16486b5029a 0x1e7c5b485670e4e) (w 0x106405f8531036a 0x2fc1678aa4829b 0x185c023817887bb 0x2b6c0948b1f191e))) (q (q (w 0xffc32f803e87ff 0xc9409282c5018a 0x2b740ac88250a72 0x1ee21ffc6030552) (w 0x355227ec90719fa 0x185c1b284230092 0x11ec27e803f163e 0x2b6c09288a5018a)) (q (w 0xbec122861f0252 0x18dc1548add0bb6 0xa240a181788093 0x299c6258677014e) (w 0x2b6c125853115f2 0xffc412812900b2 0x2b7430f81590092 0x2092024c0070552)))))) (q (q (q (w 0x564024836116ce 0x2a6c02c40498552 0x1260038049091a 0x15f41258a670b15) (w 0xb443bb88070ee6 0x6d43cf899f058a 0x1640ac861f1482 0x141c2ed8359007e)) (q (w 0x1c1548add0092 0xaa465981591176 0x176c65287188093 0x2942b040a78092) (w 0x10c1fd40a58afa 0x27440a689948087 0x1c2f280430a0e 0x12445688b300b2))) (q (w 0x29c15486bf0552 0x33407083dc800f 0x29e0038d048093 0xfc3d7814d0fd5) (w 0x144c3f885db1426 0x16405387f90fd2 0xc640bf4007800e 0xa7811e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,262469584605138265084973432836),(1,1805979735667294212),(3,16711999512),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,69825901068341),(17,162730942308357),(20,139103322087612),(21,846777897163235461),(23,1044949476249747589),(25,991319),(26,2072663),(27,871612556682229073175145291796),(30,2654564414374212137541843669405726498636534414435022061572),(31,1474612),(33,572025879736885335),(34,6789217052029919109233),(36,4612163433526550913045),(38,9408924972110560551113),(39,126457260597391),(40,70126220901799928511668391),(41,7748761920290473453003365840879647),(44,2039920),(52,923348437818286213),(58,9408686253838492180628),(63,4686022494356817559590),(65,139103322169497),(66,57732664949665607428669572),(67,140200551743650),(68,4868332962466785702914012541493383),(73,6862963503626974257287),(74,75263528292709869007544406),(75,64986773364258883325001862),(77,846776246755074196),(79,27986337860),(80,1966192),(81,102266259734690),(82,1148519072197263505),(83,9408839372927086575761),(84,139100973105333),(92,10939588632),(93,22817177619),(94,544759510679549846363074371724),(95,67),(96,116010960257179),(99,1338790080057146108343623549624326),(100,762603103169222970812085280774),(103,140200551743609),(104,1135033558256492569),(106,4464589500728956133401),(107,9408947495057036656859),(109,479137679348293204735733350187209536569375),(110,136351858229301),(121,391233183150918057565350731870),(123,702645664308330628),(124,5679337159514505195038021806972953),(126,563017027187785773),(138,1010273924621928677555189719106),(139,1333086382838718485),(141,76473782548131926531915828),(143,1148557008704086178),(147,16912449623),(149,138555177050236),(151,1032478867289171909012273487901),(152,106394844035934000012509213),(153,115465993148859566883962927),(154,1148557005348339736),(158,9224385467181551575197),(160,75566055071188231870718099),(162,113812205461658),(163,547226323740560419559297925260),(166,4612194983465235947544),(168,218258897125380),(174,8191345248066774179987),(176,66497967464711323003338897),(179,38388007003771789340287007),(182,12987052816778119340063),(185,9371954918371362455710),(189,8191322730068435927174),(202,1860056472676524126),(203,572010484828733460),(205,1085494517682479270),(206,9408979023553701060770),(207,617062974850768934),(208,139104395829405),(209,8701468193310462288450199470120989),(210,4564094347064296982101504237215865),(211,5132058769976568396451934513971388),(212,68727597400084),(213,14093884498192760496175),(220,2150158270771006118241828038098981),(223,11544076420),(226,1008923976422572057),(229,119860593524936),(230,8892371093253386739845),(231,4649142514809257517109),(233,1787965339506745350),(234,136904701665481),(235,7896021702501685403734),(242,2941237),(244,1531292600903180308),(246,139104932503700),(248,1603350194404778037),(249,1010265461698437987234662842399),(251,22817685581),(252,76473450434696395327455284),(253,1657386791655301168),(254,105014904504479),(256,626470506219228777598032273553),(258,74055598637826859120976029),(261,828759099332354205),(263,72543851180095351255351428),(264,1085471976150442146),(266,38387305766268417840873500),(267,9002839869819446263945),(268,1351821),(269,9335137969974447317154),(270,767606847874518218509843103762),(271,15906357421),(272,1148557009375387855),(273,306273915075067924),(275,1612459097813557295),(276,38085074311364760010285086),(277,170427658133519),(279,67103315993876210384052369),(281,128452426897000134244352014),(282,9335137986467121537110),(284,62871743390167550533894278),(286,1144037465621373086),(288,71939388270291888180371598),(289,1139543209225396386),(292,855787295776981137),(296,1783483730447704081),(299,76473561187221734788710557),(300,238047623241764),(301,1085468676138983581),(305,131953946140816),(309,6247244621162532862840330510303238),(315,12081062043),(317,21103948867120188549340474181928853529),(319,1387177408264028205),(322,16711360624),(324,80273342496881),(325,9076811512392852275335),(326,140202833797328),(331,1139511872942522516),(334,108207937653510897924726822),(339,1148553159608090783),(343,170428396429350),(344,1130504673687797908),(345,1085494517682479280),(346,1270082716897075218),(347,69827377963116),(348,4868323060760893297567923575095430),(349,1148539965200294043),(351,9076847549436544041097),(352,2597141),(357,1085495067304075437),(363,9335169517714511872120),(365,76472860089342048043524182),(366,93702007797193945397837848),(368,851279847053607069),(369,139100771778741),(370,103915527094324),(373,117657945710616),(375,1585336894332993615),(378,631425893486005663695915106466),(380,1010270297401675909507230244912),(384,1720444882952609823),(395,1148522919883980959),(398,68727597400123),(399,64683287382118530793340953),(401,68727597391925),(403,1333127614658977809),(408,4685981958111276474399),(409,7220817622970876512676089870794788),(410,1013431426018943109),(411,3911083585281550499844),(412,140204243116247),(413,1585320401457242129),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(421,13691822212),(423,135256373706967),(424,13577312605487772336145),(425,631423777755140872551546732710),(426,68727597654076),(428,136905707921561),(431,68727060471837),(433,9076798001593970188423),(435,131951999451161),(436,131955757621360),(437,66525084385285),(438,68727597342740),(439,110511455936645),(440,1044956623545114822),(442,81922005868597),(443,208915598770227),(444,1585336895406874703),(448,162739600302118),(449,15053020595190753755202),(451,923326993851793540),(453,207266465685617),(454,932334193106534532),(456,1657386790648520749),(457,986377388634980484),(458,38388007003776739021586460),(459,119860593524899),(466,12349472829),(469,131954885468212),(470,170980970766361),(474,16108069005),(476,1148555360108077246),(479,4605276765716546283459325390469800788362887234),(480,557140121105158536195325837469),(481,103915527094429),(483,1035947774888738918),(488,1116997173810233397),(489,1585329197751197713),(490,1148550407003512884),(491,1860126848736485479),(494,37782842847449505079640068),(500,1585320400316006417),(502,1085470876638658719),(503,105015844151461),(504,8781695141207789461705),(508,9408979012007017152713),(509,208915733127281),(510,22817759300),(515,9408924967162288111778),(516,945858736420978835),(519,594281042256102087718092349572),(521,9408979005958829899862),(529,127008023134343),(530,196819494387719),(534,127008023060627),(538,9335178535358992711837),(539,846777895888347281),(540,169328817643549),(541,14899929286),(544,123709488226505),(548,1085468677414076575),(550,127008023134409),(551,15827855906080488570906),(552,139652339056761),(553,169333179719709),(554,139100570279988),(556,76775866352537745550262430),(557,1148549861811642583),(558,549711271832905644727187062916),(559,9335151512112028041378),(560,17114554583),(568,1603340845535698989),(570,89469402945993720881397785),(572,7895895594564756512854),(574,139100905914530),(576,66524614664230),(577,229256563433501),(579,1144031963700273247),(581,117658214146076),(583,4237311749177297981555786200275051154778791982),(584,76473450434696395327455285),(585,1873550772977958929),(586,9408924972110761762978),(587,2150173131189928875084353894891550),(588,4685909895567288565780),(589,1085494517279514710),(590,1148544913673773246),(595,114859316629765052390809620),(600,544988886594723857),(605,68727664451613),(606,9335065932723589333078),(607,14093884491595690663998),(609,33854018585804027250196524),(613,16980090932),(614,12986944721041146249247),(616,139103322202327),(617,64987400661665223802036359),(618,1013431975909367965),(622,8892375605649576943782),(623,1711554783767044116),(625,1884387),(629,8191336271656999526562),(630,195720318304309),(631,8855342465227617894546),(632,1585336894332592153),(635,140202162659535),(637,104465752760465),(639,69827377405981),(640,7564070381167729320071),(641,860290895404531877),(642,138550612819992),(643,139654688727166),(644,103366576767141),(645,9408924972109419585698),(647,846776247359053957),(650,139103657705574),(653,139103255052384),(654,1139514621721690274),(658,422001312835929896857198038918993977425926),(659,207261968801842),(660,1333127614524760081),(661,14462814841979846115358),(662,16846086342),(669,32039854985043497655148548),(671,138555176222816),(675,139102986543277),(676,131957301805228),(677,1148549861274386591),(680,66497450955877259135819916),(681,7785431311701242953865),(684,210015244632123),(685,139102583488540),(687,1148544913472446654),(688,855785096418181265),(689,9076883578784056991945),(693,77078356160953570572337314),(696,9408970012505484394658),(697,12545173111796631052308),(698,900801842580258840),(699,194067829268509),(701,563009330606276628),(702,1148521271421845649),(703,218257487503364),(704,76473561092629649805295761),(706,828732158814068839),(707,8855419053362740609158),(711,1955580069388444925960),(712,208915598696508),(714,1860040527677186086),(717,93694924139366755051175957),(735,77078356160951918754439330),(742,6912720949),(760,1139548161256030396),(761,7895909108658213396501),(763,99512312578073),(767,1148557009174143191),(770,1085478021786378375),(774,1612451401232195588),(779,131951194325124),(783,1966243),(785,810734804546076693),(788,1878070867628875802),(792,139104060407996),(794,169328817643545),(803,139101979844796),(808,140203706269886),(809,131401304367238),(811,1751936540138848260),(812,8117414156583860076691),(813,1769950938648330244),(814,1787965337157812228),(816,1751958533056086060),(817,1823994134176776196),(818,1842008532686258180),(819,27985281092),(820,7674638263315883761806),(821,229256563490869),(822,1769972931565568044),(823,208915598884977),(824,3547445),(825,1022421581635739802),(827,102266460979345),(828,3350793),(831,767548818549692457379233439750),(832,24025817167),(833,15089733905814147612676),(834,1918587497650908610564),(835,1080963426908545158),(838,3350807),(841,8892371093253386739848),(842,208924055150717),(843,3514649),(844,3547417),(847,3350811),(851,3547421),(852,139102583455768),(854,123709958004941),(855,9408947495607328972962),(856,3350817),(859,66524480446489),(860,3481897),(861,3547433),(864,1783483730447679532),(865,67101913865684573723173006),(866,1819512527466643500),(867,1842030525603495980),(868,14499618272979467206722),(869,8389042205),(870,132503634845858),(871,1148550408480137378),(872,9408974517205159870566),(873,9335169515514481582200),(876,68723503702041),(879,1715930835213123604),(880,34156176199688194714189870),(882,3137847),(884,3547447),(885,14942340130748496445506),(886,9408979020801566482594),(888,1603350194404491317),(890,37480611392548597035008028),(892,3350845),(897,9298122869237550063666),(898,138550613057660),(899,153933775577093),(900,1148550411634221218),(901,1860055372158091323),(903,14610298737421724516418),(904,7010609527006506008721),(905,68727597834276),(906,846777897163382932),(907,3911007009242331013124),(908,16913186940),(909,80273342496875),(910,109960961769604),(911,846778996876394641),(913,1261061223655571473),(914,169328347856916),(916,101163593424949),(918,4686035998005518450719),(919,110513267875975),(921,544756487405648520216740724872),(922,1134987379439861884),(923,1143994578694602878),(924,139104664338552),(925,2555846082063747991168796903096350),(926,963850593599782998),(927,12987656376651138998304),(930,9150670547930928717944),(931,139104932995303),(932,2891897),(933,1035908187637710950),(935,131955757547545),(937,779206857906569349),(938,3481957),(939,66527702081604),(941,6912647188),(944,3481959),(945,1139513522008613011),(948,9408979022454189424813),(949,8855450585157538005193),(950,9335151503313519001757),(951,684627416702812184),(952,14905473675745324285998),(953,1148519071861719197),(954,38388006967750141026107440),(956,69827377963121),(957,3481969),(958,1008886589873487968),(959,1148536116372553887),(960,77075699505508196780597405),(961,1860053722890649650),(962,14362591257),(963,657604719426961424),(964,1135006072345427989),(965,1139511872942645421),(970,8892371098750474723463),(974,1117012568181407864),(975,68727060529205),(977,981902380337037398),(978,1585320400517308433),(980,1148550411634614491),(981,1148535565542146073),(984,9335151511562272596172),(985,16980582581),(986,1013430326641549469),(991,711654512695975969),(992,117658348077081),(994,544968543817842708),(999,8121073767),(1000,544988887534264349),(1007,572025880273395757),(1010,1612356293946564646),(1011,66524480446484),(1023,1657386792527863825),(1024,20669964313),(1025,6912647193),(1026,7220780482351403536133221339480100),(1032,1878069768117198884),(1037,1148557009912430780),(1039,1148555360644817055),(1040,139099159863317),(1041,711649014467035166),(1047,10000212021),(1052,140204713124024),(1054,15101296847),(1055,11363757328498918924313),(1056,8121016373),(1057,1148536114828820639),(1062,846776246755074181),(1064,136902620684340),(1066,9335133486166498844820),(1067,1148557009576632508),(1068,563016477901561881),(1069,195719646912557),(1070,136901949825181),(1071,16644636759),(1072,8120606740),(1074,77078356133924276226678990),(1075,123709488210079),(1076,1148557009912176828),(1079,169881459138564),(1091,563016481458528276),(1095,7564070390512772808840),(1096,1720444885033164879),(1097,1148538314254704797),(1099,1008905282778824725),(1100,136350046027801),(1101,860283745827127432),(1103,1112492474403037317),(1105,1116972980930379896),(1106,1040453574143000708),(1107,14020088505348523270165),(1108,109961364504585),(1109,163286000394293),(1114,8892371098751414640836),(1122,8892371089404626256068),(1129,37480832969660160073408558),(1141,1612345298024652847),(1143,421971238626545148995989802887078400475160),(1145,15101313229),(1147,210015244501051),(1154,2892057),(1155,1720444885033271358),(1156,1720444885033271327),(1159,1720444882952806462),(1160,3416421),(1161,1098977826827378841),(1162,1148550411231764639),(1164,3383607),(1165,1720444885033295903),(1166,3416445),(1167,9298194910891219525652),(1170,421971238626495623837598853285389619216388),(1171,140202632143007),(1173,14093884498193834369086),(1174,140203706269907),(1175,66498963570875804693971084),(1176,22817726484),(1178,3383679),(1179,3137917),(1181,3121521),(1182,4612235519711716933712),(1185,134705074331846),(1186,162730942447623),(1187,196819964190790),(1188,572024231006421054),(1189,9408979022453518598306),(1191,1148557009710866622),(1192,2531613),(1194,140204712886453),(1195,885524789128048197636),(1196,66523675017224),(1197,1139547611097391305),(1198,140202833838239),(1199,76473782561672414241456312),(1200,136905574113481),(1201,3449141),(1202,122408425186410819356295234),(1203,9408884439714182652111),(1204,3416405),(1205,436900846404632596),(1206,148568824826192081376132628492),(1207,3514721),(1208,139104933036216),(1209,3449173),(1210,24785488329527494355091468),(1212,1148557009576886460),(1214,69827377897575),(1216,98966516727829),(1218,169328347742228),(1219,136905774579798),(1220,77078097884002593556127901),(1222,262470492037476332793191841836),(1223,136905573982392),(1227,7933005284632488460420),(1228,139104999932085),(1229,684616420914790424),(1230,1139534415212937417),(1231,229256563884068),(1233,66524010545172),(1234,140202833338510),(1235,139102919237789),(1236,32038784983802034472189980),(1237,69827109462119),(1239,3416373),(1240,139102986592444),(1241,1139543211641512124),(1243,2793781),(1244,139104932913353),(1245,114852565035825549130694684),(1246,186921540542484),(1247,3514709),(1248,12544263394565292081156),(1249,25300713492),(1251,123709488152735),(1252,3383655),(1253,68727060881461),(1255,1139534415481462938),(1256,140204444647608),(1258,9408965504507206557855),(1259,139100570386589),(1260,127007486173270),(1263,846778996876517541),(1265,208915598811196),(1266,110511187460241),(1268,169328817643556),(1269,135254628819103),(1273,1148557009711120606),(1275,138005219885271),(1276,1612345295340216364),(1277,140202632265839),(1278,210564866326588),(1280,1139531116677685405),(1281,170428463489062),(1282,162731278073894),(1283,208915733127276),(1284,186923621056532),(1285,186922480082973),(1287,1013430876867526815),(1288,9408924972109151125670),(1290,1044949476248707141),(1291,4686035998005317124127),(1294,12819161222),(1296,1603350194404491300),(1297,11678310534),(1298,12752126013),(1299,169881459507253),(1300,314468809833471633322033012780),(1302,626464157218677831915835392145),(1306,22817431572),(1307,207261498900500),(1308,15976740411108122673190),(1311,9150598493085333971064),(1312,131954818130029),(1313,66523675017252),(1315,169328347742233),(1316,119688342092277903713206338),(1318,13209264933140576059430),(1320,563017030879035412),(1321,68727597793300),(1323,103915996545052),(1325,229256563556412),(1327,713087618361816311629506379800),(1328,109961633005589),(1329,1387137825643855877),(1330,76473561164705936614850716),(1331,900799097895395409),(1334,1112492474403037348),(1335,132503903371409),(1337,1148557009711120574),(1338,1771049578256566222856),(1339,1139543209560907938),(1340,963849490866053129),(1344,16712007833),(1349,6936804530814794875039),(1350,186921540362265),(1351,1085498367650930864),(1352,981897982155915292),(1353,14093884496544566591535),(1357,572025879736860703),(1359,77078245480486927143993488),(1360,1013429776953188485),(1361,3121509),(1363,1040455223679312073),(1364,162730271219717),(1368,1148555360443572383),(1369,135255031505111),(1370,314470321470415540720478142508),(1372,25502392427),(1375,69825901010992),(1378,139103322087625),(1381,11364333897566137409589),(1382,262463237744585288282276012038),(1383,123709488234655),(1384,196819494387782),(1385,132506252402895),(1386,123709018448029),(1387,123709756727453),(1391,9334881263145278742681),(1392,1085471976418918562),(1393,9408979022450364006557),(1394,68727665008700),(1395,69827377963068),(1397,75564874335441879278280861),(1399,572025880273731646),(1401,126458199326803),(1402,22818234450),(1403,136904701452423),(1405,1013431426018992285),(1407,123709756727494),(1408,8892371099301170454694),(1411,1144000077460652053),(1414,196819964190758),(1415,1008892088639291413),(1417,196819494158374),(1418,194065949990917),(1419,1080947483116707864),(1422,16846143703),(1423,101167217713299),(1424,131954818285617),(1426,139099160911924),(1427,9408956502255955337336),(1428,208924121587772),(1429,7748489604918071411913246125047870),(1431,77078097884006443725979810),(1432,132503500660909),(1433,68727597834260),(1434,1878104411056021572),(1435,27985420365),(1436,9408956492908697215096),(1437,1004420927826411550),(1440,1720545490481061935),(1441,1657393389933035568),(1442,6287861445940965769256792995545094),(1443,9076838537839242789065),(1446,1585329197751574560),(1447,140204712845471),(1448,1720444883154198590),(1449,123314603042287727034376258),(1450,24025817158),(1452,12987079846073605947455),(1453,1270064574955225115),(1454,13423067161),(1455,9298163434072474353694),(1456,33853833920188962826453008),(1457,1657386792662081613),(1458,1148557008301646014),(1459,118211393142943),(1460,229256563925028),(1462,24025874535),(1463,1585320401255530527),(1464,1013431426018943123),(1466,9408947493956988100806),(1467,1108007568553951303),(1468,1080973868241920017),(1469,208915598377019),(1470,195720317673477),(1472,1148557007630352543),(1473,208915598368797),(1474,1035913683047718933),(1475,981897982155816976),(1476,2785347),(1478,25503432811),(1479,3023129),(1480,968373436022988947),(1481,968373436358566035),(1482,1040453574143393993),(1483,186922479886361),(1485,23891632164),(1486,1720444884026662943),(1487,1585336894333083680),(1490,1878102211830980676),(1495,2433145),(1496,20669964308),(1497,9150589481488032718968),(1499,1148557008100319422),(1500,1148541614467727558),(1501,132503769120913),(1503,1842008535035191302),(1504,14093884491595489370191),(1506,7674750854955835465861),(1507,140200350449823),(1509,208915598286893),(1513,66526963695648),(1516,65894058146376852752597022),(1517,210023767433310),(1518,544953148775759880),(1519,1148550411634589886),(1520,208915598770267),(1521,8781695141208057897161),(1522,9408924972110828986569),(1524,124809201172684),(1525,14093884496541143916583),(1526,127008492937417),(1528,8120664117),(1529,66523675000840),(1530,14430027871),(1531,9076766473647598149791),(1532,1044945627757215876),(1533,14429184071),(1534,9076843046387410583686),(1536,1044949476451098822),(1539,229255422582804),(1541,981897982155882520),(1543,1720444885033402462),(1544,136905708437685),(1545,16711868597),(1546,139103456428220),(1547,8117490733720443977873),(1549,32038969451239472898449412),(1551,140202431144134),(1552,77078097884011393944461510),(1553,22817218565),(1555,66526963810336),(1558,123708951306399),(1559,4686036006805302992976),(1561,1148557008704381135),(1565,9187577558970179502192),(1568,68727597834293),(1569,13577312604388260708369),(1574,1013431975708008605),(1575,122060220211335),(1578,132503903371439),(1579,631424986976148929156377723039),(1580,4686036006804564664340),(1583,572025880273862718),(1584,132506252460233),(1585,136350046027863),(1586,999912929481711761),(1587,1585329197751148561),(1588,1148539963320819869),(1593,9150292209824074612856),(1594,139650795937950),(1595,37480611392548597034950684),(1596,12987016787982039638033),(1597,9335151500565008548002),(1598,1711436586065240093),(1602,1148555360108077278),(1603,1711437685778194461),(1604,8892402629995650343087),(1606,8120844356),(1609,20670021685),(1610,139104060407965),(1611,262470492037476332792856092678),(1613,37480611401557445557133340),(1615,1148555359906750654),(1621,1121499673456427156),(1622,1585336894332600351),(1623,7248601141),(1625,139104932782233),(1626,76472860107356446552948760),(1634,1008926177124515936),(1635,1013428127148531847),(1636,169328817643540),(1637,572025880273731615),(1638,2150170653798176453410861072367660),(1639,69825901010964),(1641,8560329705974398500998),(1642,170432825565231),(1643,7674750867053080682629),(1644,8781695141207319584934),(1645,12987016787982039621649),(1646,1148557009375518910),(1648,136903627546777),(1649,1130538761300140230),(1650,77078097870495646521802942),(1652,13577312605486631493677),(1655,140204444549301),(1656,110513066549381),(1657,13909417055807471452239),(1658,14093884496543895789647),(1660,162734633517064),(1661,23891558405),(1667,13209472098723770982449),(1668,1842008534095642628),(1671,170431215026229),(1672,1387137825643929605),(1673,1108020213407473862),(1675,8120606745),(1678,32038969451238373051219972),(1681,9335133486166498844693),(1682,1950255475124396085),(1685,5756068777312087449624),(1688,1261037034869563397),(1691,1531393202123612180),(1693,1657393389933281328),(1694,9113547359708362563741),(1696,1148555359034204319),(1697,4464242683972142899208),(1699,139104395952301),(1701,139104865665144),(1705,1139530566855147724),(1706,9076870067984168173734),(1707,8781690632659889864870),(1710,1139515721770090655),(1711,841883855432492677154583289876),(1712,127008694264015),(1713,122060220711091),(1719,34440624327714216941725874216717203713662143217668),(1720,207264854417446),(1722,207265056219189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754799 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c0ad807b0f01 0xcd45b8833c8287 0xbe550802e82b3 0x14320bfc0d314a1) (w 0x9162b7864d143a 0x119418cc0110b0d 0xc621ffc46b16e2 0x176c6084319802a)) (q (w 0x27ca232c03f0baa 0x1f4a27ec56f0966 0x1be416a450d96f2 0x159e677803e8a73) (w 0x161e05f87070afd 0x1622c5c8690631 0x2d4429d45b18af2 0xbc4361832b05f6))) (q (q (w 0x24401b818f100e 0x14ee42380bf076e 0x11bc2a381fd0b01 0x211c50082f10396) (w 0xde0c780368b77 0x1766233846f0631 0x22b20ddc1bb0445 0x17ee01a85d312c2)) (q (w 0x201c2dd84b50a75 0x25bc29480370f8e 0x24d435c8697137e 0x1b6c36e8347068a) (w 0x6d439282230daa 0x174c13388b3104a 0x119407f85fb01b2 0x141c4dc88b7000e)))) (q (q (q (w 0x47c2c540378e8e 0x17ec01b84fd0672 0xde3a3861f0bb6 0x88e2688d610631) (w 0x22bc111886716b9 0xdc3a380070bf6 0x2ff201bc5d312c2 0x88e28985db15ee)) (q (w 0x14c419cc1b50af5 0x144e06c80590a0f 0x1194111835b0e32 0xfea111c037000e) (w 0x754111453b8dbe 0xce201bc0371176 0x319a0eac53101b2 0x1192111c723120a))) (q (q (w 0x1e01b80070a26 0x24f43d083e7077d 0x13842a785310cde 0xde3018cf50c06) (w 0xfa1dfc5e101ad 0xa9401f446585d2 0xe261c487b0854b 0xba4138830d15d5)) (q (w 0xdc49b83fa8a27 0xba435b803e806f 0x1b345e3457b858a 0x12e625c8c648b17) (w 0xcac19682e90555 0x59e0b38ae68557 0x3362174c35716cd 0x29dc19445bb8a22))))) (q (q (q (q (w 0x308c2bf45db865a 0x241c4b286f68bf7 0xbba2fec21505aa 0xd5c26942ef9122) (w 0x186e06c8d5e89a7 0x19362b68c890c99 0xfa076c0ed007d 0xa8c01f427384e6)) (q (w 0x19a40ba81608547 0xa320b0c1fd04ba 0x8ac119417589ee 0x8ce179803e8457) (w 0xfa0dec1bd007d 0xa3c01f42f39226 0xa4e149803e851f 0xfa148c291007d))) (q (q (w 0xa5401f42e785ce 0x3d613c80f4852b 0xfa078c0f1007d 0x39c01f40e981d2) (w 0x3be077803e81cf 0xfa27bc5d5007d 0x9c401f45d58bae 0xbde17b803e84e3)) (q (w 0x9da170c2e1007d 0x2cc401f427784f2 0xae015803e8baf 0xfa32ac78b007d) (w 0x158401f451d8a3a 0x197e5c9803e8ac3 0xfa14bc297007d 0x85c01f46a5966a)))) (q (q (q (w 0x1ace4aa803e842f 0xfa35eca57007d 0x16fc01f45f78bee 0x1afe367803e8b7f) (w 0xfa367c6ed007d 0x1c5401f46d79956 0x1bb64cc803e8dbf 0xfa377cb91007d)) (q (w 0x338401f41ed83da 0x1bf64d3803e8df7 0xfa380cb1f007d 0x4d401f470799e2) (w 0x1c36536803e826b 0xfa38ac89f007d 0x11401f407580ea 0x1c9e13c8896808b))) (q (q (w 0x2602311c2790c45 0x2b7c01f473184f2 0x1d463d9803e8e8f 0xfa171c2e3007d) (w 0x26c01f44498892 0x1d66609803e8137 0xfa13cc2790f11 0x217401f46878d0e)) (q (w 0x1c16382803e8ebf 0xfa158c2b1007d 0x141401f4767909a 0x90e121803e8a0b) (w 0xfa108c211007d 0x25401f4235846a 0x75e0eb803e812b 0xfa27dc4fb007d)))))) (q (q (q (q (q (w 0x143c01f40a98152 0x86e10d803e8a1f 0xfa1acc359007d 0x2e9401f40a5814a) (w 0x50e0a1803e8f03 0xfa0e2c1c5007d 0x26f4531403f8a26 0x318c4644513868e)) (q (w 0x37c15182968f13 0x24d44878429018a 0x179c3c8878f12d2 0x11ec236848b1096) (w 0x209c18383f309b6 0xfe422884bd185a 0x1e1417543f988d2 0x22b425e8c2d07f2))) (q (q (w 0x1f240c6831e87f3 0x14c0fb81b8831b 0x243c3c8891112d2 0x24d432185570aaa) (w 0x23dc22283070f1e 0xb6c23d8d53104e 0x124446384d7158a 0x1e3c49a88891186)) (q (w 0x6e62f583f9107a 0x13040dc841308a1 0x18c456285488373 0xfcc26c42db8996) (w 0x87c18d8d530952 0x7e416d81eb0a8e 0x1acc31886110c26 0xfe40dc84cb0dda)))) (q (q (q (w 0x4cc24741b9915a 0x180c2988cf317c2 0x1e3c49a8791123a 0x4ce59b87970ef6) (w 0x7e63c284ab0a95 0x18fc48383c5092d 0x3184456421f8c06 0x241c463847b05b7)) (q (w 0x1e3c49a81b90e32 0x101456a431f8bd6 0x12a424f87a3078b 0x209c133870305b6) (w 0x5240c687ea85b7 0x98416d82150546 0xbec18383290656 0xb1446188c7063e))) (q (q (w 0x180c3108a07041a 0x1e4448e81b90e32 0x6e438c83fb0bd6 0x6362f58791123a) (w 0xb6e4d1804903b5 0x14c446384951159 0x11440dc87191096 0xc7e0e488c1031a)) (q (w 0x2e0c16482af1376 0x6e438c81e303ce 0x1e4448e879b0dd2 0x40c06341e78bd6) (w 0x31403a87eb01a6 0x280c15085af0852 0x2224425820d063e 0x1e444b4879b0dd2))))) (q (q (q (q (w 0xb140c684510bd6 0x2ac43c240c783ce 0x230403a85df0fd6 0x31415081c90092) (w 0x187452983770c02 0x1c6442588c3018e 0x24743cd86e90372 0x63422885eb0f22)) (q (w 0x25743c240c7858a 0x162c1ff41e78fd6 0x194463481e707b6 0x12ac18a81810916) (w 0x212c3f5878510b2 0x63422881b90e32 0x1d406281a883cf 0x6e438c884b03ce))) (q (q (w 0x230203ac18d08a2 0xcb40e4823b193e 0x16a430082a30542 0xc4c42c86210fd6) (w 0x1d423282e50916 0x1ba40dc87191096 0x17ac3c8891d0f36 0x1d6063818d08a2)) (q (w 0x33413f831d1a39 0x99c5018cc901c2 0x17ac3cd86710dd2 0x222446180c700ea) (w 0x29e203ac1b90e32 0x15e40fc81dd09f6 0xa7c2f5879b0d76 0xa8c3f5832b0496)))) (q (q (q (w 0x114403a82fb0652 0x11d446040c7831a 0x1fac06388c70e12 0x212c194832b0546) (w 0x11442f5879b0d76 0x31e03a82fb031a 0x4842d985c3042d 0x158435f80c5153e)) (q (w 0x18042d382a30852 0x122c42c86210fd6 0x212c06382c508ca 0x24744b481b90e32) (w 0x63422885eb0f22 0x482063c07505f6 0x1b120f3c32d0702 0x1a2c08882fd0606))) (q (q (w 0x922088c0030cc6 0x249c63486530786 0x209c25589a50ca2 0x7e642580390216) (w 0x1794089857b07a1 0x8ee06680ba842f 0x31c2f5879112d2 0x3840d989a28493)) (q (w 0x85c1248111053f 0x31c381827f03f2 0x114403a82fb0536 0x17ac3cd8671031a) (w 0x6e438c88891186 0x31e0d7828680eb 0x20fc404825b0f09 0x1e6c33884911196))))))) (q (q (q (q (q (q (w 0x179413385eb01ba 0x6e608988c71096 0x13e20fcccd51835 0xa9210bc4290b56) (w 0x16c0fc42499002 0x16e0ec81db04a6 0x9dc06084e30ba1 0x11f416f824702f2)) (q (w 0xa9c3d1886905e2 0x1eac413894f14e6 0x1c152884b01fe 0x183c4c385e50e72) (w 0xeb415240c1919a 0x1620bcc0071182 0x92436d86b900b6 0xbfc07d8103168a))) (q (q (w 0x230c06081791406 0x23040e482a51112 0x7c402c405b800e 0x1b6c3aa805b1196) (w 0x16e00388c1054a 0x6d402d8a470549 0xbfc0fc405b854a 0x3060d981af1406)) (q (w 0x16c00385851181 0x1d6a0bcc059130e 0x5e4465876d0be6 0x1c46081131096) (w 0x25c20bcc5b300b6 0x20f418c41f180b6 0x2c5ec40298052 0xd441341f98022)))) (q (q (q (w 0x9261f9876a848f 0xefa107c65f041d 0x136c6308249154e 0x335c20742778946) (w 0x47c318428786b6 0x10ea14dc86311fe 0x29c17042a7896e 0x2bfc00840a78286)) (q (w 0x317a0a1c35d0882 0x102c56742af860e 0x1e6c51c878e85bf 0x1854256864a85c3) (w 0xd4093431d8bc2 0x16cc2e18292824f 0xc7e0c883e88527 0x107415084250221))) (q (q (w 0x72417043818b5e 0xbec4fd894685c3 0xeb63c782e11392 0x58a052c2a30149) (w 0x51e0f782ed028e 0x7be4d789691a6d 0xefe25186ad0519 0x23ba1e1c0650245)) (q (w 0xf46214842f0742 0x16e02d82a90fd5 0xf6e2ed8d5d07d9 0x1d44465858500b1) (w 0x1ca402d80071182 0x232402d80071182 0xbf41818acc87d3 0x1734085875b0a7a))))) (q (q (q (q (w 0x232c5588827195e 0x274441c83590b6a 0x16c1f488cd130e 0x1c46088891186) (w 0x1d843f243e99192 0xa4203fc6e700fe 0x28a17bc2f701da 0xcbc32a823704c6)) (q (w 0x2a411a84cb012a 0x232402d884b03da 0xfbc38683588153 0xcbc194809504c6) (w 0x23242d888c900b6 0x22244618036812b 0xfa445f80071182 0x26c1388508806f))) (q (q (w 0x232402d80950dae 0x180c4fe891a812b 0xc4c0fe88cd104e 0x7b616288cb1096) (w 0x153c310893b0b11 0xfac4e888cd0c06 0x1584463824b0f92 0x23040f68211065a)) (q (w 0x16c1f488bf000e 0x2a446588c909ee 0xb9c42582e5058a 0x1fc6874095812a) (w 0x37c3ad407f8392 0x232400388c1012a 0x7b602c88c8812b 0x232c466872d104d)))) (q (q (q (w 0x212c4eb87730416 0x202402d83e9117e 0x1c46081c9012a 0x2afc460420b9192) (w 0x82c12588c9000e 0x8464e588c08417 0x8de46481ed000e 0x232a131c73915c5)) (q (w 0x82c4668263046e 0x2024464805b1096 0xdc0f6420b812a 0x82c05488cb1192) (w 0x23344ef8772806f 0x3b4138809b006e 0x82c27b82f308ca 0x232402d80951012))) (q (q (w 0x140c04d40379096 0x1244c24095861e 0x1ba433888111406 0x2a6461879b0f22) (w 0x2dea105c5eb006d 0x280c0838d1d07ba 0x2a4374891d0366 0x230c105879b0f22)) (q (w 0x7fc17d88271112 0x25401b8315019e 0x344ec82448153 0x21540a388c10bb2) (w 0x16dc36682130b9a 0x2b8c307832f0b66 0xbec42580a91196 0x2541878315019e)))))) (q (q (q (q (q (w 0x37c430400d806e 0x51e40480370153 0x20bc006c095001a 0x5bc0a94095806e) (w 0x11e433b80b100e2 0xf7c1f586a70f92 0x179c5e98c270f36 0x39c40488c7030a)) (q (w 0x22fc04a80ed0d7e 0x212c00680c500ea 0xc54413830f006e 0xb941768146801b) (w 0x212c0678313001a 0x8c4240400d806e 0x93c2c48071845a 0x51e6208036812b))) (q (q (w 0x3143cd86bb03cd 0x23043f385e90392 0xcb41948709058a 0x5be01b800d1096) (w 0x230406281c903cd 0xca4162811f0fce 0x17a4465879b0d76 0x212c0b788c7028e)) (q (w 0x51e01b88cd001a 0xb1426589e31195 0x231c2f48791123a 0x233442581470d7e) (w 0x23340068329006e 0x2f1c1628bf0801b 0x23020a3c84b0e12 0xf5401b81471082)))) (q (q (q (w 0xb1429341479096 0x2304384832b0bd2 0x5be133884b1082 0x14bc2ce85111159) (w 0x1d417a41e796fa 0x230c1ee88cb1a8e 0x324c39281e71096 0xa8446081070aca)) (q (w 0x1ba433889111a1e 0xc842f4879b0f22 0x99c0b782fb019e 0x18dc42583d5001a) (w 0x231c01b8147104e 0x1e644b7873e828f 0xaac404416f8bde 0x17943d5816f031e))) (q (q (w 0x12ac3c2416f8fd6 0x5bc45f87eb0ca2 0x11d20b7c7eb0f56 0x212c38488c1175e) (w 0x23020b7c7eb02de 0x5bc2a685650f9e 0x51e0f68147118e 0x17cc664827b1309)) (q (w 0x19c4413825b1012 0x17ac45f879b01fe 0x222442588c30372 0x232406e8113118e) (w 0x23220b7c11300b2 0x5bc02c81c500ea 0x6f414a416f919a 0x123418041b98466))))) (q (q (q (q (w 0x7160c28cac837b 0x10aa0f3cb530b05 0xd544c6420b882e 0x48603081208427) (w 0x7ea118c0d90b35 0x280a0fdc3bb19d2 0x28a416e40418082 0x106c364868901aa)) (q (w 0x2fa420080508467 0x28445f284b30b96 0x14441ad804d183e 0xfe309803e846f) (w 0x11c2122c0e10a25 0x11a44d94263841a 0xaae01a88cc84f7 0xfa416ec03500e9))) (q (q (w 0xbd635482ed806a 0xc0626884411969 0xc02187c7310eb5 0x267217ac2f50106) (w 0xc4e16e8301958a 0xd40bcc17903e1 0xc041898d4b05ea 0xc041898d4b0ea2)) (q (w 0xbb604182ec83e3 0xbb417ac1f10fd1 0xc4e0608a468603 0x22c2196c1f11171) (w 0x7c419680071006 0x28a402043558602 0x9c20d89c1068a 0xedc05f842f0852)))) (q (q (q (w 0x268c13387c5040e 0x1e444b4879b0dd2 0x20945a788bd0bda 0xc0406c88b301fe) (w 0x81e0f8835505ba 0x5ba180c0dd07b5 0xd41f487eb028e 0x3fc3fb416f8af2)) (q (w 0x20ca1aac16f0106 0x218c04183550602 0x5be2bc805902de 0x18c416287311991) (w 0x19c423485410342 0xd560b785ed0f36 0x72a1acc1f116b9 0x37419743e988c6))) (q (q (w 0xfa431884d90b2e 0x18d41628359094a 0x19c42f2820703e2 0x1fa40b785ed0f36) (w 0x5bc1aa82dd03e2 0x14642fa416f85da 0xcb400385d30bba 0xbd20b7c16f03e2)) (q (w 0x23220b7c16f1a2e 0x1aa401a82dd02f2 0x2c720b7c2ed02de 0x132c01441798942) (w 0xcf4296402982de 0xa2c0058015072e 0x171c0bc80290a82 0x132c37686310b7a)))))))) (q (q (q (q (q (q (q (w 0x7e2014c4d102de 0xbb42508c0b01fe 0x5e6014846909a2 0x2b4c008800b08b9) (w 0x11a426881f102f2 0x34c6a141798052 0x302c5c388a903f3 0x2b4c20882d71522)) (q (w 0x5bc3ac8179159e 0x11b426881f105da 0x10ea0b7c02908d2 0xc6425084db0792) (w 0xa423484d102de 0x5be3ac88b88053 0x7c401a80291159 0x24d45f58a0282f3))) (q (q (w 0xfc20f8c3051232 0x2c5c1a842078a22 0x1e92145c7f50f76 0x7dc46942d787d6) (w 0x9541268969180e 0x29d434885af04d2 0x6d406c87230b1e 0x18640c9805d0bee)) (q (w 0x7de43789e88327 0x7b62bc85e503d9 0x1f2438f861312bd 0xdc3f5846f0326) (w 0x22fc17881ed0bca 0x16c42585d30eda 0x174c42582f118f6 0x2e3c621405b80b6)))) (q (q (q (w 0x21ba0c9c2550e46 0x200436e86971a62 0xdc3f580071182 0x22fc0c785f70bca) (w 0xdc3f5805b1012 0x1f9a02dc1790bca 0xbc440480df058a 0x19a40c587c883db)) (q (w 0xf2c1ec859b184e 0xbec067832108f6 0x177c2b7894f0c96 0x183c2ec860d0a2a) (w 0x1aec3748579117e 0x17bc3c789c90f36 0x34070814702f2 0x36435480df1012))) (q (q (w 0x202442a863710c2 0x7b443080c501be 0x25220f6c1470af2 0x32126c59f0a9a) (w 0xcea006c2a30c6e 0x2d0440242dd8912 0x1c5c0c88a43173e 0x23bc38587830bfa)) (q (w 0x13a40eb87c905ba 0x281c413820d09ca 0x2fc301816715ce 0x1e6c37488c30226) (w 0x1e3c49a891d1222 0xd1c59b879912de 0xdc2f387910f02 0x3446642ed8546))))) (q (q (q (q (w 0x4c2176c2ed001b 0x179c3cc896f0c6e 0x14a098c00d006e 0x1d1c0d682f5860e) (w 0x2fc41381311012 0x1e3c49a87911222 0xdc151800d0bce 0xbb44658235118e)) (q (w 0xfac0eb87c88263 0x179c3cc896f098a 0x232c11a88c7006e 0x121a098c13105da) (w 0x3431b813103ae 0x1f241f584b0865b 0x232c11a88c7065a 0x18a2196c03705da))) (q (q (w 0x310c370853505b2 0x75c37b87c904aa 0x1a94096834512ca 0x8640d6825902b6) (w 0x3b4179874704ca 0x1224243832d1012 0x8d4463813108fe 0xbb446585d50996)) (q (w 0x1e6c3c887970ef6 0xa8c46180bf0bce 0x4b601b800d0c6e 0x34096818d117d) (w 0x1bec46b412d806e 0x63615181248263 0x2b9c45e41d781de 0x2f7c05c874a8433)))) (q (q (q (w 0x44c25183d5019e 0x185c2eb87591146 0x3ca11ac2a30e02 0x1c7463082df08f6) (w 0x185c45182350e6e 0x1d6404187010e0a 0x132c14840f38546 0x1b7c37742358baa)) (q (w 0x75c079877d01ce 0x2352148c2a3025a 0x2b9c46d83d5008a 0x1c144278291058a) (w 0x1df40738273046a 0x4b40eb80f30546 0x101c2af80d68523 0xa4409840d78bc2))) (q (q (w 0x3ce09681d701e6 0x25e2098c34b09a5 0x75e26586b30766 0xa461d783a906e5) (w 0xa3a0ebc5d503ad 0x77c2dc85cf035a 0x22ba147c0550846 0xbb607982a30e5e)) (q (w 0xbce3fe8ccb1031 0x22f430189fd1211 0x5ba196c2c5104a 0x239a0b7c2a30e5e) (w 0x2bbc5d78cf9051e 0xcbc17d824b00aa 0x1294251832d0652 0x1c140948c4f08f6)))))) (q (q (q (q (q (w 0x5bc15180830e5e 0x3ce09680f305da 0xa8c01582c50431 0x92c1d28ae682df) (w 0x11210cc2a3117a 0x184033828901ce 0x211c1ea8b210142 0x214a022c2190546)) (q (w 0xf5411b82198172 0x8de02281130756 0xa8c48d87010e6d 0xa3e2f4878f126a) (w 0xa8c14787011045 0xc7c16e8232851f 0x1e1c00b8bcb0852 0x31407687370e36))) (q (q (w 0xa3c0b281250e02 0x1ac032806d046e 0x4b415180bf008a 0x24744b4879b0dd2) (w 0x17a43cc896f0f22 0x2c043a5401781e6 0xa8c1d587010682 0x6a2022c06b00ca)) (q (w 0x181c1048d1d0046 0xb1459486210c4a 0x2fc05980e70136 0x24743cd86bb0c32) (w 0x1ae0d685e90f22 0x8241dd839d0425 0x18946138bd30c0e 0x119459487bf0c42)))) (q (q (q (w 0x2fc0158067058a 0x1e4448e86190546 0x1ac38e40b38bd2 0x70402280b300d7) (w 0x1aec0ee81c319f2 0x1545f985e90f36 0x132423d8c4e8167 0x3b4232809a8353)) (q (w 0x1843df81a88137 0x17a43cc896f0166 0x1545f981ad0136 0x12dc4ea8c568137) (w 0xb940fe816f07aa 0xac14982b105ce 0x2ce151800901de 0xe5453382d30985))) (q (q (w 0x303c47b8ae71122 0xa9c23d88bd098a 0x1bc0258b8d0876 0x24d43c8891d0c32) (w 0x17a43cc896f0f1e 0x184035404b8166 0x11404d80b30096 0x33e40d681c10386)) (q (w 0x1aec00b8bf303ba 0x3cc09685e90f36 0xb9c287401780aa 0x5c1518128808b) (w 0x59c17788ee802f 0x24d43cd86e9017e 0x1432025c5eb0f1e 0x32b445e406b94ce))))) (q (q (q (q (w 0x17b43cc896f104a 0x1f1a037c0f30f7e 0xf6c03588070962 0x1c1459282a300de) (w 0xa5a037c0f3002e 0x2c94151806f01da 0x8d2037c0170e0a 0x26e15180e704e6)) (q (w 0x22418d808b0109 0x28a030c00500c2 0x1d9c01880859136 0x18430b802b008a) (w 0x13041718677064a 0x90c04d84cb01e6 0x5c3828b2500de 0x21419240618546))) (q (q (w 0x19dc01580450062 0x1d1c09082710c2e 0x90c03080ed05ee 0x132c2ea82a300de) (w 0x5c382809b164a 0xa8c12183aa8057 0x5c382802b164a 0x183c0eb895e8057)) (q (w 0x2c9401585e10b7e 0x5c38285d50996 0x228a00bc12d0546 0x22e2015c72f0e02) (w 0x22e2018c0170e0e 0x5c01882a30056 0xae13882c2802f 0xc622c823d0261)))) (q (q (q (w 0x5e09686fb002d 0xcc3c440458066 0xcc46b40618862 0x27445938c6280df) (w 0x5c2bc80450546 0x13dc5588c62810b 0x11404285b30b6a 0x1cbc4284085802e)) (q (w 0x240407780e70512 0xa8c0c68045010a 0x11402c8900810b 0x13dc61d4089810a) (w 0x21404483d511f2 0x11408980b90546 0x23e42248060810b 0x2e400b82a300b2))) (q (q (w 0x22e2030c0450226 0x39c14482a30e5e 0x1840c6804501de 0x1d442c2812a808b) (w 0xa8c0428061008a 0x216151872e80c3 0x63407780e70512 0x24040c881968113)) (q (w 0x20cc30283d50faa 0x235c40a88a3021a 0x39c07680ef018a 0xa1408980b9031a) (w 0xcc00b80610142 0xb5a044c089002e 0x2944b487c70e86 0x15d445e88af0852))))))) (q (q (q (q (q (q (w 0x44c05c818d018a 0x18400b80890832 0x5c09382a30b0a 0x217c00b4061850a) (w 0x11603080448113 0x3bc45180850111 0x5c019818d01ce 0x39c042874a802f)) (q (w 0x63400b800701de 0x5c00388b1008a 0x5341424017808a 0x1c00b811311ba) (w 0x1144e58016808b 0xafc0944045850a 0x263c030ca810b72 0xdc2ee82a9000e))) (q (q (w 0x1732022c5e5008a 0xf3c04c408585f6 0x7ac12e87530162 0x1c48f406780ce) (w 0xaa400b8125018a 0x179409380371966 0x1844e84089808a 0xaa400380891206)) (q (w 0x49c01b8cb30bba 0x3212022c5e5008a 0x18625989670b8a 0x1594259836116e9) (w 0x142c45740898bbe 0x159418e8089198a 0xcc45f4089909e 0x22e00388d70112)))) (q (q (q (w 0x30ba04cc3051525 0x1c460409b8a6e 0x2ce2888cd2814b 0x10fc29682c50be1) (w 0x1d6c29780e103ee 0x72c05983c7195e 0xd439e83410c2e 0xe4c1c6833f067a)) (q (w 0x2ce00b81b5070e 0x1df205ccd170bed 0x1dbc21880b902f2 0x2e630b895b1146) (w 0x44c10c849b0e39 0x21842fb40e78c2e 0x16443140ef9042 0x49c073876f01de))) (q (q (w 0x1cd40bc877d0512 0x2ce39a80b301cf 0xe1c1c980b91aa5 0x2cc39a80e7071a) (w 0xe4c1c3838d0396 0x102c12440b381ce 0x39e00b81348173 0x1d8a077c0171335)) (q (w 0x115410d40f384ea 0x4961f982408243 0x562094c5df09f9 0x12cc5f6412b95f6) (w 0x10e0218126825b 0x19a098c61f1149 0x21c06b4067800a 0x60d98000810f))))) (q (q (q (q (w 0x19fa06bc0bf0221 0x694059411181b2 0x3b61ba80ec826b 0x343c0b481710991) (w 0x1e6c33889e8829b 0x5be2ef8c2082b3 0x4d609a84a30e6d 0x124240803b01ad)) (q (w 0x267c408820d05b6 0x1e4407080cd0d76 0xcc2f78a370f36 0x44c059871b036a) (w 0x11445140e1802e 0x200c3b740e181c2 0x345c451418d81c2 0x1dbc0c6874b000e))) (q (q (w 0xa2402c418d81c2 0x332c39b41919146 0xb7c13b847b1046 0x185c059871d18c2) (w 0x6342fb40b38322 0x1dbc059877d0862 0x281c39d40e181c2 0xcc0c8419797c2)) (q (w 0x6e2070c0e10e7a 0x6962e485b501e2 0x1a7409b837f1381 0xe05b803b0006) (w 0x78c26383e300e5 0xe8c19b80031492 0x1b744df8a8d1416 0x195c32e86350cf6)))) (q (q (q (w 0x7bc348811d0076 0xe05b80d90aee 0xc0ab89510c69 0x16bc4ba400381b2) (w 0x7c010801b12da 0x25cc4b185728037 0x6c00181550d46 0x3640f78691023a)) (q (w 0x1a8448c8cd48007 0x29242ae86448037 0x1ee454683a30c36 0x335437186e912d2) (w 0xb1c16686c1060a 0x280c1168644803f 0x1cac39086e9126a 0xdfc1be844b0c36))) (q (q (w 0x6c00f8153026e 0x1b04182869b01b2 0x131a00dc2c7059a 0x19f45248073013a) (w 0x7c1cf84ce803f 0x25a4353874302a6 0x169c15a84290e56 0xb3406c811d0036)) (q (w 0x2494141401b8d36 0x1a4434789af1232 0x40c133857f0036 0xb3416380d901f6) (w 0x184417884348037 0x34444db8c22803f 0x6c001402184ce 0x8400dc0ff031e)))))) (q (q (q (q (q (w 0x1c02287ee8043 0x218c27588b880e7 0x2b204ec38f070a 0x193a023c0b1008e) (w 0x1d2056c6510ae2 0xb140af40b18066 0x253c2ec8854816f 0x4de17d811d85e2)) (q (w 0x2b4209fc13f0811 0x19c44e487ad0b22 0x12d463241538daa 0x10ec027818082ab) (w 0x4ec049819082af 0x24e0be81810272 0x19a037c04500dd 0x944c2406780f2))) (q (q (w 0x19b42954025804e 0x303c4758ccc80f3 0x138455a863f128e 0x224467415f8c06) (w 0x146a044c8d511b6 0x16e4226417d983e 0xd6c0be8cc510ae 0x213c08f851b0252)) (q (w 0x20a407f80e682fb 0x7e2073c51b169e 0x15c5b0419180ba 0x17840ce41a983b6) (w 0x3fc4c488288373 0x1784427883f1016 0x17b43cd867104ce 0x75e2f089888397)))) (q (q (q (w 0x35c0d98aa91345 0x99c0e48d0f04fe 0x1e6c33886bb0dd2 0x20a4083810b0bda) (w 0x233c42788d103ae 0x202a0f5c4310116 0x1e6c33881eb08a6 0x2dda0e5c1cb0bda)) (q (w 0xc5432783ad0b8e 0x17b407f8829096e 0x233c0e580170fda 0x72e46c85e10116) (w 0x18ac28e83a70c99 0x1754307854110ae 0x7be2fb850483d7 0x327c2e28be51175))) (q (q (w 0x7e638c856503ef 0x18b20acc1590bd9 0x2932104c5d50996 0x27243cd86e90392) (w 0x5405942198f1e 0x11a4231800b0022 0x116c1df83188437 0x1fe407f8834845b)) (q (w 0x21c18a8066846b 0x4c418c8415093a 0x187c0ba828d077e 0x440c640678946) (w 0x1184043c00b002a 0x2ee20c6c3bf02ea 0xd342a68237925a 0x90625183ad0432))))) (q (q (q (q (w 0x54008800b01c1 0x128c2b282368017 0x562a2859e8023 0x441b0800b080a) (w 0x8de1838d0e8023 0x90e48188e5106a 0x2b4c56b83c50015 0x1be03788be8493)) (q (w 0x9ce17e83030de9 0x2a13ac16b17a5 0x1312142c77f1126 0x23418c427584ea) (w 0x11e02380af00fa 0x6042e3804f1771 0x13e2f084a318ae 0x8842a1821b0c61))) (q (q (w 0x28c15e89ce811b 0x9ec046856d0016 0x2365b285ff0442 0x4c004800f0165) (w 0x2ce10d856a815f 0x23210dc0af1085 0x1332046c0af0372 0x12e400540af87c2)) (q (w 0x3c07041b99126 0x205a004c0130012 0x2fc46c88f101aa 0x4e256800a801f) (w 0x5a60b48171184d 0x159418e80610015 0x7ac18e800a80c3 0x30cc05941718442)))) (q (q (q (w 0x2ce25185df0baa 0xbec1a68ce30c9d 0x1e6c3748d0f075a 0x145c1bd427b8bc2) (w 0xa26323806d0806 0xe141ab83cd1801 0x178443289f30a2e 0x1f341788288851b)) (q (w 0x1f4463c800b101a 0x22c4146847b0966 0x210441580ff0fde 0x1e644b78b4f08b6) (w 0xd40f685e50bde 0x6bc4d140358142 0x1e644b7814c8513 0x5362f7879b0dd2))) (q (q (w 0x22c43e680ed13c9 0x1fbc36583d3101a 0xd407f814d11ca 0x5362f7879912de) (w 0xc542f089f718ad 0x534420882b096e 0x5341088718829b 0xd605080350066)) (q (w 0xd601a8841119d 0x20aa0a6c1750459 0x53401a417581fe 0x348a01ac0350162) (w 0x47c09488610bb2 0x53600488070253 0x24ba116c03517da 0x3ac0408287074e))))))))) (q (q (q (q (q (q (q (q (w 0x4b4098800b0692 0x22ec1ad842d183e 0x594054822d102e 0x11bc4a54081806a) (w 0xa9c4a1800b0ffa 0x5341ad8c1f025a 0x8b605480350012 0x446020811110c1)) (q (w 0x2041168bed1175 0x199408a4081806a 0x1e644b7810b04ea 0x247455c829f017e) (w 0x17bc3c889690476 0x93c01d8958845b 0x3474240807901ae 0x2ae411d822d0646))) (q (q (w 0x10c431b808104fe 0x2fc48e879b0ce2 0x44c2f7879112d2 0x22ba040c29f04ce) (w 0xc0c115417d82fa 0x1e5c0e18071049e 0x99c2f7879b0dd2 0x197419186c080e3)) (q (w 0x1c40e1c0bf0476 0xa7c3c889690216 0x17bc3cd867104fe 0x2fb4457407184ce) (w 0x1ef2040c0350102 0x100c1d483a7192a 0x47c0a68647050e 0x314105414d8012)))) (q (q (q (w 0xdcc1e184230686 0x100c03e835b0472 0x205c3eb88bb00da 0xd40548c79029a) (w 0x1e644b7879112d2 0x2c25b847b0bde 0x53604084b3095a 0x31411881370ff9)) (q (w 0x5345af88610152 0x10c401a85df0c6e 0x12dc2f7879b0dd2 0x3b427741378102) (w 0x8b459d87fd085a 0xd431b81370d96 0x236209bc081096e 0x23440be882900e2))) (q (q (w 0xd404084b7026e 0x1fe409487da8103 0x2407f80a9045a 0x2182094c081006a) (w 0x4a45a780810c46 0xc546348710826f 0x1adc39182c50fae 0x9e45af8835001e)) (q (w 0x2431b81370ff2 0x3742f7879b0d32 0x3e09485e50102 0xec4ab81190c35) (w 0x7741f083e707d6 0x120403c824f012a 0x9fc55c823b1a3a 0x18dc094800f0646))))) (q (q (q (q (w 0x1e6c33886bb0d32 0x2fc3cb877b123a 0x99c2f7879112d2 0x1c9c430400f853e) (w 0x18ca007c081001e 0x3c05040818bb2 0x19e13b8066801f 0x3a01ac00f006a)) (q (w 0x3fc3fc409582f2 0x1fc204ac035012a 0xd404a807101fe 0x86c13b8824812b) (w 0x179401a809501ba 0x86c1b34095801e 0x25401a87f501ba 0x7b4007c5e5001e))) (q (q (w 0x93c4a240358066 0x3474240807901ae 0x99c116829f04fe 0xd438c823b0646) (w 0x230c44486370226 0x1aec019800f117e 0x1e444b4879b0ce2 0x221c38c40958bde)) (q (w 0x2543f580d9006a 0x3c058800f0066 0x5c007c00f06d2 0x2bc5b780f8806b) (w 0x17dc0734095969a 0x3c31b899b0862 0x178462b40af806a 0x2bc2fb88d881cf)))) (q (q (q (w 0xd431b899b0862 0x105c5a340af801e 0x19dc5e340f9915e 0x29e23280a70276) (w 0xb5208cc16b0989 0x6c4303810b0d06 0x1c4c0db866f0c4a 0x7cc37c8b330a62)) (q (w 0x1e4448e87f1017e 0x4a62f3879912de 0x4a439d853117c1 0xeec3c883e7123a) (w 0x1fc461385e717a6 0xd42188637017e 0x3c2fb800f015e 0x25bc08c41298862))) (q (q (w 0x14e208cc5ef0f32 0x45431281b10c0e 0x46429887130cde 0x2ae44b48b89030a) (w 0x4562f78791123a 0x181c127814f1351 0x2d0c52986250362 0x1dec29887130cde)) (q (w 0x1e4448e8ab90f2e 0x3c05781290bde 0x1f6c29888a68233 0x2ccc3dd80c5014e) (w 0x4543ee811907d6 0x17bc3c8891d0012 0x3c0948035015e 0x466218800f0bee)))))) (q (q (q (q (q (w 0x13242fb81150fb9 0x11ec25b80170e92 0x2bc218800f0232 0x39c300866e822b) (w 0x247407f8829062a 0x5c3f685e70f22 0x39e08a80af001e 0xc542f085c90c9d)) (q (w 0x14043e541199052 0x2f74457805d050a 0xa52094c0c50d0e 0x1f2c29481ad1a26) (w 0x1784004835b014e 0x22bc18a812908ca 0x10a2094c8290fda 0x4640948b0f01f2))) (q (q (w 0x39c2f0800f01fe 0x1e444b4879b0d76 0x45401a87ed0bce 0x56c03d80ce81f3) (w 0x105c15d864f15ea 0x11942f084430b8e 0x202c3e588af06b6 0x25a40078183030e)) (q (w 0x3e43f685e70f22 0x3e608a80e7006a 0x70469d854d06a5 0x178412a805d12b2) (w 0x1404142405d86b6 0x1743e580a70d0e 0x1dec0078009115e 0xc543f685e70f2e)))) (q (q (q (w 0x39c01a80f91052 0x137a02ec0af022a 0x247401a805d161e 0x2bc2f3879112d2) (w 0x3fc3f6405d822a 0x17425b8829002e 0xf5a02ec00f022a 0x29e2f4878f0946)) (q (w 0xc62056c0cf0159 0x2be6268aa7025a 0x39e01a80ff0fd1 0x39c4128315009d) (w 0x13e02e827700ba 0x69430b83651771 0x2d7432f8d410b8e 0x128c2f080ad0fd2))) (q (q (w 0x3c02e804f006a 0x17425180af0012 0x290452940ad809e 0x2cc01a88bb14c2) (w 0x24007805d009e 0x28402e8277015a 0x342fb87ea806b 0xd445f800f0c6e)) (q (w 0x10743c1400d8066 0x2c4006400f84de 0x964064400d806a 0x17a43cd867104ce) (w 0x6cc5548984806b 0x343c0e4810701ae 0x1ba408586710d76 0x1761a18286809f))))) (q (q (q (q (w 0x2b646c8cdd119d 0x1c241dc86950655 0x2c60eb880c815f 0x2ce4728b811055) (w 0x4a064c0cd1a39 0x17845db822103d6 0x35c467d8d6e8027 0x72434084e11626)) (q (w 0x1e3c4e487911222 0xab45cd80c881cf 0x324c0da8861140a 0x1e6c33886bb017e) (w 0xa7c2f587911222 0x13240c589568193 0x71c33186ff0616 0x7645f9847b019a))) (q (q (w 0x6bc5978a471346 0x3240ff81e303c2 0x1aec05f8009053e 0x1e644b7879b0ce2) (w 0x51c2f086370bd6 0xbec0068579024e 0x3e600981ee8193 0x2409381470192)) (q (w 0x32617d800d0af2 0xec06b80d906d9 0x1e444b4823b053e 0x1e6c338826704fe) (w 0x9fc68e81dd0bd6 0xa7c13383230476 0x1e6c33886bb017e 0x247430c8b8d12d2)))) (q (q (q (w 0x10ba06bc5eb0f22 0x1e6c35d836b0046 0x8e2f5879112d2 0x5b433a83e300bd) (w 0x1e43308213038e 0x13a412c81d917e6 0x296c31285a90c0e 0x1e6c35d80bf0c42)) (q (w 0x18645c6879912de 0x1e4459b8023123a 0x61406d41158bd6 0xab405f83031352) (w 0xb5416080e281b7 0x1cec27483fc81c7 0x309c5e983bb032e 0x7a405a80e3029e))) (q (q (w 0xab406d822903b2 0x2fc59b85f7022a 0x25bc4b4879b0d76 0x247430c8b8d0f32) (w 0x8c06b85eb0f22 0x6c429e899e81b7 0x10c42f5879101b6 0x51a064c0c90c6e)) (q (w 0x342bc80c90066 0x22fc6ba80128193 0x2409388d9015a 0x2b646885eb001a) (w 0xcc06dc1cb117d 0x3406480ad0c32 0x29c47240c985f6 0x188412f8a24814f))))))) (q (q (q (q (q (q (w 0x2cbc2f48791123a 0x178432786010012 0xcc2bc81470946 0x159405380e3801a) (w 0x51c5b284a30ca2 0x3406480330af2 0xd3467240a785f6 0x178410c82e10a9a)) (q (w 0x32436886508193 0x1f444064115976e 0x239405981198342 0x4a466e81f88253) (w 0x2c23d800d1a1e 0x8d2094c4ad0966 0x12dc09480130e0a 0x3400480ad022a))) (q (q (w 0x4a62f3879b0dd2 0x1204191823b1a39 0x18645c68969017e 0x4de2f38791123a) (w 0x2f7c00b85f70fdd 0x3240448023026e 0xcc00685790c6e 0x32605381290bce)) (q (w 0xf20a6c29f026d 0x86417083bd09ea 0x1e6c05f80330392 0x1fba01ec78f1392) (w 0x53e415801701fe 0x8c262803d015e 0x29c0068009171a 0x1e644b78791123a)))) (q (q (q (w 0x12dc23d86190bce 0x12b4259800b0732 0x1864064814d0396 0x8e053800d0252) (w 0x674203834f0ed1 0x342f0800911ca 0x179c3cd86e91a1e 0x1344f988ba807b)) (q (w 0x342f0803d0aca 0x17dc31b80ee807b 0x239201ec033007a 0x22ea026c82b0232) (w 0x15142cf83a71a8e 0x1342dd80cf0d5e 0x2468784810382 0x179c3cd86e90bc2))) (q (q (w 0x5c40f7404d801a 0x12b4324800b009a 0xf423d84b70966 0x1784019800d0012) (w 0xddc2748c8c807b 0x72415081d9053a 0x24743cd86bb0dd2 0x179c3c789c90f22)) (q (w 0x2be18a814e809b 0x15942f0892d0879 0x1784006804d015e 0x52026c0a7007a) (w 0x2c06786af07be 0x12cc2568649098a 0xf40a6804d08f6 0x1784053800d0012))))) (q (q (q (q (w 0x179c3cc896f0046 0x13668786ce802b 0x1ba400a80890396 0x18dc01185e70f36) (w 0x29c00685790012 0xcc0068579028e 0x51c01e8128802b 0x8e019800d0af2)) (q (w 0x187201ec26704fd 0x101a064cae5041a 0x342bc81470012 0x12dc1dc814e81df) (w 0x342bc814701de 0x180415081c9019e 0x8c01e80c90b52 0xcc00a81ff014e))) (q (q (w 0x24743cd86710dd2 0x4a077c5e70f22 0x2240e580cf1a1e 0x179c3cd86e901de) (w 0x18dc00a81ff028e 0x29c00685790012 0x38c08a40138066 0x15e40a385e90946)) (q (w 0x2ba00ac00d0066 0x1c2400840af831a 0x2bc2b287a9019e 0x51c2f48241002a) (w 0x15e400480330026 0x2372009c0a7001a 0x5628f85211a0e 0x2a4059820304e5)))) (q (q (q (w 0x19c40098d751926 0x3e417d85eb0f36 0x2401182fb002a 0x27243c889110026) (w 0x15e40a385eb0f1e 0x13200ac033001a 0x233c05688d905f6 0x1ba40068009002a)) (q (w 0x1e200ac5eb0f36 0xc8c09b822502d2 0x2f2c30c8b8d053e 0x1362f58791123a) (w 0x3fc06a80b11055 0x3400480170fde 0x2cdc0734079817e 0x1340a38079044e))) (q (q (w 0x342bc8637171a 0x24743cd86e90026 0x17ac3c789c90f22 0x186406d86190066) (w 0x560068033002a 0x51c17d8cdd03ed 0x542b285790046 0x340458033001a)) (q (w 0x14440304023802a 0x17dc00b87e90a16 0x2431b804d028e 0x54009800d0af2) (w 0x22fa011c0230066 0x18dc01980230112 0x3400a84f30af2 0xbec173832a802b)))))) (q (q (q (q (q (w 0x4c125824104f6 0x15e40a384a3080e 0x17a40048033001a 0x1ea40084023802a) (w 0x8c47240118aca 0x128c04684070022 0x342bc8009028e 0x5401980130496)) (q (w 0x90417d80e28047 0x15e40a380231162 0x542f78033001a 0x342bc814704ee) (w 0x101a011c0150066 0x92c00484a30022 0x342bc81470026 0x3601180150066))) (q (q (w 0x2312008c17702b5 0xf4027401386b6 0x268c63b87e6802b 0x2d440208c968047) (w 0x1360b383070046 0x1a2421780250cb5 0x2fc020821d0462 0x1622012c23b04ce)) (q (w 0x13e45b8b2100d6 0x14a030c0a91019 0x12d40c04079891a 0x28b40478c170632) (w 0x1762044c0091402 0x132044c08902aa 0xf9c5ce81bd0aaa 0x304025404d84ea)))) (q (q (q (w 0x129c52983dd0742 0x268c21784290046 0x25bc48e86710fce 0x8ec3748cd50f32) (w 0x1e6c14f879112d2 0x2d64027408b8bde 0xbc4044404f80d6 0x1ac3bc88ba80d7)) (q (w 0xbfc04580c5009e 0x1e5c3bd843105f6 0x335445b804d104a 0x524459800d117a) (w 0x1e3c49a879912de 0x2fc2f7879b0dd2 0x10bc0e882f8809f 0x2d4425f86651346))) (q (q (w 0x13c02084810462 0x24d421888b7009a 0x1dec3cc896f0f1e 0x1ba466a81490f2e) (w 0x22f43c889690476 0x1e6c14f88b3001a 0x1dc2026c0bf0bde 0x9d43318d0f077a)) (q (w 0x24d40858b9d060e 0x33543cc896f0f1e 0x13e2f7879b0dd2 0x2b84005813b0289) (w 0x241788a010342 0x9f40d481c280d7 0x2b9c3ef80d70092 0xbfc045806b1176))))) (q (q (q (q (w 0x52435d843105f6 0x1e6c45986e919aa 0x1342bc804f104a 0x17bc3c889690476) (w 0x2fc14f800d117a 0x1342bc804f0222 0x3421888bd0476 0x25a43cd86e9017e)) (q (w 0x13614f85ef0f22 0x13602680a9100d 0x13e1408c9b0505 0x1dc03d83170125) (w 0x1404639406b8012 0x2261a381ba80f7 0x107c55985bd0279 0x351c0fe82568117))) (q (q (w 0x333c3e6408d8012 0x2c2a381fd0b02 0x171c2978bf70326 0x1c178862f0c62) (w 0x242ee85d301b2 0x24e667880c811f 0x18c41da80bd10a9 0x17d428c8059011e)) (q (w 0x18bc30983890bba 0x36404982f10ba6 0x32bc3f7408f800e 0x19c40274093800e) (w 0x29e16780c6809f 0x3d2056c3110655 0x3cc2a88a2d00ee 0xbc4388832503ea)))) (q (q (q (w 0xd7c40a40778012 0xcc2057c8ff11f2 0xc409840b1891a 0xd6c2f180eb18e6) (w 0x63c58a801a8167 0x9c1cd83368037 0x291c214842f099e 0x1a644d789690e9a)) (q (w 0x161c08180d90d22 0x2d3426484891492 0xa00dc18f0036 0x228400d4003831e) (w 0x28d4392401b91da 0x252013c9af12d2 0x20cc01386910e86 0x23fc00d8901169e))) (q (q (w 0x2284476818f0d96 0x6e06c88d711f2 0xfdc36186691515 0x1e745d980dd0122) (w 0x2460048a0105e2 0x100c0b080dd00ed 0x243ea809108de 0xc242d7804e80ef)) (q (w 0x13c424c896b0e9a 0x22e403b8833091a 0x23e406c822311da 0x1fdc00d881511ae) (w 0x1dc45c404f8c32 0x88c02781891066 0x205446b88f901b2 0x23fa027c7f70036)))))))) (q (q (q (q (q (q (w 0x240402780778a0e 0x13e3fb88f901b2 0x2417880dd0af9 0x6c40a804f00ee) (w 0x1fdc06c82230faa 0x10da00dc8f911ae 0x1492027c00901ba 0x23b4133810301f6)) (q (w 0x124a03bc7f71142 0xb1402787d5004e 0x5945a789010006 0x23fc06c88a111da) (w 0x22643fb88d70d96 0x2418040038fee 0x1b044df85fa809f 0x23b403b8cd50dba))) (q (q (w 0x36401386e31142 0x1b6416482cf0fee 0x75c480804f11fe 0xc40a87f70036) (w 0xe3fb88990012 0x6e0da85310a75 0x1fdc06c850711f1 0x9e001817911fe)) (q (w 0x13e220808b0f39 0x1de2208ab30015 0x7f2048c0090145 0x2433b40958012) (w 0x2f600482008147 0x142a060c0090235 0x2436640c78012 0x35600486be819f)))) (q (q (q (w 0x47a06bc0091149 0x2422f40db8012 0x39e004873281c7 0x2b82075c0090aa5) (w 0x241e040ef8012 0x3d6004825a81e7 0x112207cc0090409 0x2411741118012)) (q (w 0x260048996822b 0x9c08cc2df1131 0xe3fb80031172 0x238a013c1e50e49) (w 0x46e40a80df0eb6 0x27ac07b80690f39 0x20ca07bc06d05d2 0x336c3ea80f705ea))) (q (q (w 0x1b7449a875512de 0x99c39286d50db6 0x2fd40da88151142 0x235c06f88f90006) (w 0x10b41ad85e3102a 0xa6a07bc8b90236 0x191c14383a9074e 0x4b406d8c1f0f3a)) (q (w 0x46c1ad80f71202 0x2bc00188b90c32 0x276259809c815f 0x23fa02ec3df00b9) (w 0xc47c808306be 0x1a4a057c0af102a 0x27ac226874501d6 0x116206dc42d0bc6))))) (q (q (q (q (w 0x246415081c109ba 0xc1c06f8bb10daa 0x178c288881504ce 0xd6c48080db1066) (w 0xc05788b90236 0x172c3a2805081ef 0x1460b78a11183e 0x46c288835b01ee)) (q (w 0x228a07bc8b9015e 0x46c2168795039a 0x2bc45c80f70816 0x21408e40af8006) (w 0x2bc2f088e311fe 0x3de062875a810b 0x5740044085810a 0x39a08dc47b17ea))) (q (q (w 0xfac3ea806d00fa 0x6543a084c507be 0x2804369879d0236 0x20cc174836f11fe) (w 0x39e00180af0162 0xfac3ba809b12c9 0x2eca04dc54f04aa 0x1f5408a89e500f6)) (q (w 0x180c07e86c50136 0x20cc17f830501ce 0x228413380b100fe 0x153c00180af11da) (w 0x1ee46b88f91202 0x23e2042c08511c5 0x22e403d80851396 0x314667407b91c6)))) (q (q (q (w 0x48a042c8e31202 0x7244808085033e 0x242042c8e30006 0x33c54782cb0ada) (w 0x228c210813f057e 0x1e7407b83c30246 0x238c04e846106de 0x2bc04285e10006)) (q (w 0x55a03dc07b1172 0xbec1838833094a 0x240447c854f00fe 0x2bc03d818d0492) (w 0x3134027408591c6 0xc1c03f404f894a 0x92448088f90a9e 0x13c41988e304ee))) (q (q (w 0x13e057807b010a 0x6c47f82f10101 0x16e407580c50522 0x14b4277879d1202) (w 0xba44f582a7089a 0x13c1ad842d0bc6 0xc45c80af11f2 0x10b405984ee80f7)) (q (w 0xc45c80af009e 0x108c639407b80f6 0x4b42ec88551362 0x22e402782f100f6) (w 0x1f52040c003015e 0x2814451825500d2 0xce406280490786 0x14c43cf8b690d6a)))))) (q (q (q (w 0x4b460f879d036a 0x23b404088ff00f6 0x22e41ad8003085a 0x2882024c8f9009e) (w 0x180c33781b51546 0x20c03388ff1202 0x2e4143834311f2 0xc0278049154e)) (q (w 0x16345f140499172 0x1d142338c95182a 0xd6c17881a11802 0x66c22c40678a22) (w 0xd6c2f18a170382 0xe141fa8c0080f7 0x19c47f40818a22 0x2bc480826700f6))) (q (q (w 0x13c02480db1066 0x19e46b80031172 0x146288835b00a1 0x2a9c3ca802f1145) (w 0x124288805100ce 0x13c45c842d06b6 0x72418940038006 0x85a017c6710dd2)) (q (w 0xbc0e4872b0eca 0x9e0138b6c805f 0x26fc2ec83b71381 0x1b74406808f0206) (w 0x239c39280210112 0x2fc133800711ba 0x10c0d90eb6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,32039744214494417124630546),(1,136353871233077),(3,2040039),(4,968384434159108228),(5,14631420108),(6,2089081),(7,227057339219987),(8,67404551135445953629249676),(9,8892371093253386739908),(10,8783045967228216124437329978056728),(11,1253428),(13,572025879736524820),(14,69825901068341),(15,139104597270685),(16,628950013702623335765990875161),(17,307045703659788632252475473940),(18,841892929828660413753899335704),(19,495452587416764436),(20,16980386007),(21,9224227824150619832372),(23,314470019349699642802166767636),(24,345767763096355802504555134988116707827844),(25,991319),(26,36573917050352873840549894),(27,117658012811350),(30,169333179719725),(31,1139513520733528116),(32,170428463489031),(33,69826572460119),(34,2039961),(35,594277112988789783760586473607),(37,479138676654715256081992935714119160791064),(38,968383879168401461),(41,7748761920290473453003365840879647),(44,2039920),(45,139104932773974),(46,72544072541024235366785093),(48,1035913684323188789),(52,923348437818286213),(53,77077212070959999075065976),(55,123159664861280),(56,4612231016111820677151),(57,16710942744),(58,123709420413014),(59,1108009217821343945),(60,7748761920290473466514164722991135),(63,572017632728301621),(64,1085494517682479302),(65,139103322169497),(67,119860593524789),(69,1013430327111311517),(70,9335151512112027918493),(72,12483674284),(73,1121479877347155992),(74,12819202207),(75,64986773364258883325001862),(76,1720444884832100399),(79,27986337860),(80,1966192),(81,12483698833),(82,136903559790678),(83,1387177408263987220),(84,8120606749),(86,103365905604767),(91,990878240020267069),(92,123709689569481),(93,22817177619),(94,76473450466214450390360209),(95,67),(96,9335178533707510562868),(99,1148550411634450633),(100,1711436586065797165),(103,16174760113),(104,1135033558256492569),(106,140203907285044),(107,127008492937348),(110,136351858229301),(112,9798992004),(113,1139544862318362798),(116,86321663205428),(117,950370032562618505),(118,707149264136937593),(119,132503903371450),(120,86321663090740),(121,68010268689594547875405981),(122,132503500480669),(124,9039990068094098989213),(136,132503500480564),(139,1333086382838718485),(140,74962293160178663983874073),(144,1139543209225363508),(146,8781663607213298098318),(147,1015895),(149,8302030241950000717958),(151,1032478867289171909012273487901),(153,1032555938708541834870754132021),(154,68010305569533958764396665),(158,9224385467181551575197),(159,945858736622305427),(160,75566055071188231870718099),(161,1013428127350202503),(167,126454441230388),(168,218258897125380),(169,1391681011247005756),(172,66524480446500),(175,520010942184180883871266988864324699111468),(185,9371954918371362455710),(186,126454441230361),(188,2072801),(189,8191322730068435927174),(191,4612235516961058168857),(200,66522399842321),(202,1860056472676524126),(208,139104395829405),(209,8701468193310462288450199470120989),(210,1130498624762978356),(211,5132058769976568396451934513971388),(213,14093884498192760496175),(220,9408758316380131139729),(222,1720444883153936415),(223,11544076420),(225,6896328786825306281013021149020164),(226,1585336894332592157),(230,8892371093253386739845),(231,4649142514809257517109),(233,1787965339506745350),(234,68727060471833),(243,8276134276315008747109334949511234),(248,1860056473280094255),(253,13577312605487638372397),(259,8892402627247810994377),(260,139105000063028),(263,594279228867341117484577095732),(264,8486466112953711771701),(266,38387305766268417840873500),(270,767606847874518218509843103762),(271,519972560685190730473846523740230540312606),(280,11437368669356293341205),(281,28318010485320630563050929932635490036392457912349),(283,1396185710385864735),(286,1144037465621373086),(289,93701123101156766030725173),(290,186937646686213),(291,139102583504926),(292,132506252402845),(294,596758433233548793647452856382),(296,1783483730447704081),(300,238047623241764),(305,195717633646637),(309,6247244621162532862840330510303238),(312,12550823988),(315,140202833797321),(323,72544072541028086879649945),(324,66524010618900),(325,111230030526327580238028824),(330,9002857882567748780084),(335,8120606725),(338,16711622708),(341,139654957023358),(343,572025880273862687),(345,1085494517682479280),(347,69827377963116),(348,4868323060760893297567923575095430),(351,9076847549436544041097),(363,1585329197751181329),(365,732898286653397560838865584136),(367,1085491219684466847),(368,207264854622270),(372,118211393167519),(373,117657945710616),(377,76772619419286514279628828),(391,85772108357685),(403,1333127614658977809),(409,7220817622970876512676089870794788),(410,1013431426018943109),(421,13691822212),(433,9076798001593970188423),(438,68727597342740),(439,110511455936645),(440,1044956623545114822),(444,1585336895406874703),(448,3992255358286323781031142260859408628232421380),(449,15053020595190753755202),(453,207266465685617),(456,1657386790648520749),(481,110511187460231),(488,3791548654988893375957387316899254252175818772),(509,208915733127281),(510,22817759300),(511,1080987620459790493),(534,127008023060627),(540,169328817643549),(541,14899929286),(544,123709488226505),(550,127008023134409),(551,15827855906080488570906),(556,76775866352537745550262430),(562,12684861492),(576,66524614664230),(577,229256563433501),(605,68727664451613),(613,16980090932),(617,7933032307332046069895),(618,1013431975909367965),(630,195720318304309),(631,8855342465227617894546),(635,16712114228),(639,69827377405981),(640,7564070381167729320071),(642,138546787024920),(643,68727060471828),(650,139103657705574),(660,1333127614524760081),(671,138555176222816),(677,1148549861274386591),(684,210015244632123),(685,139102583488540),(689,9076883578784056991945),(691,140204444549172),(703,218257487503364),(706,828732158814068839),(707,218271848857625),(714,1860040527677186086),(728,2040049),(746,16980549684),(748,1139542661952815261),(763,53332085735449),(788,1878070867628875802),(812,8117414156583860076691),(814,1787965337157812228),(815,968361341596360756),(816,1751958533056086060),(817,1823994134176776196),(819,27985281092),(821,229256563490869),(823,208915598884977),(824,3547445),(825,1022421581635739802),(828,3350793),(832,24025817167),(834,1918587497650908610564),(838,3350807),(844,3547417),(847,3350811),(856,3350817),(861,3547433),(862,103912170749980),(864,1783483730447679532),(866,1819512527466643500),(867,1842030525603495980),(880,34156176199688194714189870),(882,3137847),(884,3547447),(885,14942340130748496445506),(888,1603350194404491317),(890,37480611392548597035008028),(892,3350845),(894,139102919041076),(901,1860055372158091323),(902,1112492474402897972),(903,14610298737421724516418),(906,1112492474402644020),(907,3911007009242331013124),(908,16913186940),(920,85772107948053),(935,131955757547545),(939,66527702081604),(940,16711868468),(943,136901949628468),(956,69827377963121),(957,3481969),(961,1860053722890649650),(970,8892371098750474723463),(975,68727060529205),(977,981902380337037398),(986,1013430326641549469),(992,117658348077081),(1010,1612356293946564646),(1023,1657386792527863825),(1037,1148557009912430780),(1039,1148555360644817055),(1056,8121016373),(1069,195719646912557),(1095,7564070390512772808840),(1109,163286000394293),(1114,8892371098751414640836),(1145,15101313229),(1147,210015244501051),(1156,1720444885033271327),(1160,3416421),(1162,1148550411231764639),(1165,1720444885033295903),(1166,3416445),(1173,14093884498193834369086),(1176,22817726484),(1178,3383679),(1185,134705074331846),(1187,196819964190790),(1195,885524789128048197636),(1202,122408425186410819356295234),(1204,3416405),(1207,3514721),(1214,69827377897575),(1237,69827109462119),(1248,12544263394565292081156),(1249,25300713492),(1251,123709488152735),(1252,3383655),(1253,68727060881461),(1256,140204444647608),(1266,110511187460241),(1268,169328817643556),(1269,135254628819103),(1276,1612345295340216364),(1280,1139531116677685405),(1281,170428463489062),(1284,186923621056532),(1285,186922480082973),(1287,1013430876867526815),(1290,1044949476248707141),(1297,11678310534),(1298,12752126013),(1299,169881459507253),(1300,314468809833471633322033012780),(1311,9150598493085333971064),(1313,66523675017252),(1321,68727597793300),(1327,713087618361816311629506379800),(1329,1387137825643855877),(1330,76473561164705936614850716),(1335,132503903371409),(1351,1085498367650930864),(1353,14093884496544566591535),(1357,572025879736860703),(1363,1040455223679312073),(1370,314470321470415540720478142508),(1381,11364333897566137409589),(1384,196819494387782),(1386,123709018448029),(1395,69827377963068),(1399,572025880273731646),(1401,126458199326803),(1411,1144000077460652053),(1414,196819964190758),(1415,1008892088639291413),(1427,9408956502255955337336),(1429,7748489604918071411913246125047870),(1435,27985420365),(1436,9408956492908697215096),(1440,1720545490481061935),(1441,1657393389933035568),(1442,6287861445940965769256792995545094),(1448,1720444883154198590),(1449,123314603042287727034376258),(1450,24025817158),(1453,1270064574955225115),(1456,33853833920188962826453008),(1457,1657386792662081613),(1459,118211393142943),(1460,229256563925028),(1462,24025874535),(1473,208915598368797),(1474,1035913683047718933),(1482,1040453574143393993),(1483,186922479886361),(1486,1720444884026662943),(1487,1585336894333083680),(1496,20669964308),(1501,132503769120913),(1503,1842008535035191302),(1504,14093884491595489370191),(1506,7674750854955835465861),(1517,210023767433310),(1519,1148550411634589886),(1520,208915598770267),(1526,127008492937417),(1529,66523675000840),(1530,14430027871),(1532,1044945627757215876),(1533,14429184071),(1536,1044949476451098822),(1541,981897982155882520),(1543,1720444885033402462),(1549,32038969451239472898449412),(1553,22817218565),(1555,66526963810336),(1558,123708951306399),(1574,1013431975708008605),(1578,132503903371439),(1580,4686036006804564664340),(1583,572025880273862718),(1584,132506252460233),(1585,136350046027863),(1593,9150292209824074612856),(1594,139650795937950),(1595,37480611392548597034950684),(1598,1711436586065240093),(1603,1711437685778194461),(1609,20670021685),(1610,139104060407965),(1623,7248601141),(1635,1013428127148531847),(1637,572025880273731615),(1642,170432825565231),(1661,23891558405),(1668,1842008534095642628),(1675,8120606745),(1678,32038969451238373051219972),(1682,1950255475124396085),(1685,5756068777312087449624),(1694,9113547359708362563741),(1699,139104395952301),(1706,9076870067984168173734),(1707,8781690632659889864870),(1713,122060220711091),(1720,207264854417446),(1722,207265056219189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2754799 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xba013c267004d 0x2394478854f01b2 0x28400380211206 0x37c37a4021817e) (w 0x24c00e8535004e 0x153c03f82ff060a 0x843f887ef0ff6 0x760508003000e)) (q (w 0x6d44558117004d 0x233c46d81c90a9e 0x7429f80290fda 0x760508003000e) (w 0x8606c85070141 0x7401089cb0fdd 0x760508003000e 0x5d42708a271595))) (q (q (w 0x207c30785d3000e 0x75406840218c1e 0x8601080a1000e 0x1fe440d82f1061d) (w 0x1fbc65789cb0a5e 0x7401080a1000e 0x16c400180450006 0x49c46440038006)) (q (w 0x1fda010c003003b 0x9e00188c9020a 0xa6010879f11f1 0xc540638b3917bd) (w 0x12612e854a805f 0x7c44f488f70001 0x1eb43d08671126a 0x23b424286030c42)))) (q (q (q (w 0x324a000c0031192 0x16544fc404f82a6 0x1b543ae853d0866 0x19ac65784e1009e) (w 0xbc47181c91926 0x20cc08480011202 0xa400188c9021a 0x1bd2000c0211172)) (q (w 0x25462a40298722 0x3352027cd4701c6 0x1dda028c1ab0dca 0x19e0da8b4316d2) (w 0x6e40358049111d 0x74a024c06d062a 0x1443608c59021e 0x23e447688a11202))) (q (q (w 0xb3c16480031192 0x82035c0010042 0x23e41f5825500ce 0x2ac639801080cf) (w 0x2ce403e84030a02 0x19c3ea806d0092 0x84168881500d6 0x22e400082c5004e)) (q (w 0xc08688c88023 0x4600880499066 0x544395867114c5 0x228408781d31262) (w 0x240402886c104ce 0x23b416780031192 0x600080210592 0x23b401781cf11c5))))) (q (q (q (q (w 0x318c31b80031192 0x22e400880210002 0x72000c0031192 0x2054480800309fe) (w 0x760bc88fe8023 0x22e426b8c2d07fd 0x6a017c00111ae 0x4e4277401b818a)) (q (w 0x11ac00d879f016e 0x434419802f147e 0x232448088b90042 0x446b88f90006) (w 0x235a00dc011004e 0x8645c800118c2 0x102c0108ad5147d 0x22e400088d70022))) (q (q (w 0xc4648c630036 0x459388d68023 0x12200dc0490022 0x22e4008801b122a) (w 0x1fd2000c00111ae 0xc1084011808a 0x1ca00dc001000e 0x16c46540219396)) (q (w 0xbe1fb800a804f 0x40018127004d 0x6e082801b004f 0x82022c13d0171) (w 0x6e01380010036 0x6c00880030e9e 0x600085b10002 0xe2aa84890c79)))) (q (q (q (w 0xd8a008c04d0001 0x1454472401b896a 0x9e0bc88ca8043 0x240a024c1790ff1) (w 0x148c276404d801a 0x3441b40518a3e 0x19e00688da80b7 0xa02035c2890001)) (q (w 0x236a036c269058e 0x136026800d02f2 0xba03dcd170001 0x34466402f8806) (w 0x1fe09388c280fb 0x11a042c179115d 0x28c5e280e100c6 0x3440c402f805e))) (q (q (w 0x18e0998790808f 0x5ea044c08b01e5 0x2d8c4b2408b8272 0x297c264408f8c76) (w 0x1b14355808f098a 0x2fc17f83050cc2 0x24e05f8062811f 0x26e2f4807b0fe2)) (q (w 0xec40b1409d8002 0x1cc41628c0106e2 0xd6c28888b5018a 0x19c43f78bb11926) (w 0x1fc42f4879b1aea 0x1ec3f4840b0002 0x1ec04e80488147 0x6545fd8946813b)))))) (q (q (q (q (q (w 0x28c04e87f48157 0x1fb4000800d0ff6 0x403d82eb00f6 0x12340c58c26813b) (w 0x3d45dd87dd0f76 0x1f6c06e89e9058a 0x17a43cd86710152 0x1fd404e85e5036a)) (q (w 0x403d800d0ff6 0x3404d87fa8147 0x26e00080a300f6 0x2be5f981c712ad) (w 0xa412583eb1486 0x8c417d82ff064a 0x37404d87970ef6 0x6d43748cd50bca))) (q (q (w 0x2740548c93058a 0x19c41228bb1019a 0x1e6c3f8879112d2 0x28c00687fb0bd2) (w 0x1e204dc07b0002 0x2fc0da809b060e 0x24d43c88911013a 0x343fd85e90f1e)) (q (w 0xcc03d80010146 0x4ac0a040798002 0x182c163812e80f7 0x42c01a8107168a) (w 0x1e4405f8267060e 0x42f4879b0dd2 0x233c11b8828806b 0x9aa04dc00100ce)))) (q (q (q (w 0x2bbc05382fb144a 0x164c0b98c950486 0xd2c1b984d30b32 0x2fc1e180c517f2) (w 0x143cd86710dd2 0x2f6c11e80650072 0x1e41ae843b08f6 0x342f4878f126a)) (q (w 0x210400040398002 0x335401c880c813b 0x27441588e7006a 0x11ec5ed879b0dd2) (w 0x1e3c49a835d0876 0xe6000800d0bd2 0xd7401c851717f1 0x1e42f2800500ca))) (q (q (w 0x272405540398002 0x153c00085e90f1e 0x80c02a8bf280cb 0x27a407286f50246) (w 0x41c1b78b4501c2 0xc1c66a880d0082 0x23740de891b006a 0xe404e882b11ce)) (q (w 0x1ba403c80bf0136 0x1e3c49a879b0ce2 0xe6000800d0bd2 0x178c002803101ad) (w 0x20422c400586b6 0x4006835b0bc6 0x7046aa844c8063 0xc1c5ce8a030a9a))))) (q (q (q (q (w 0x98a020c35b0bc6 0xbfc37a802900ba 0x2ec41c580a90462 0x19c421880411926) (w 0x1e5c3bd878f126a 0x2843cd86e919aa 0x1e44488807900a2 0x14a020c0010bd2)) (q (w 0x6d41838bed08f6 0xc405080411052 0x24d43c88911017e 0xe400085e90f1e) (w 0x2a41b780468063 0x10b400280e10062 0x400680790072 0x11ec63e82f2800b))) (q (q (w 0x1e4448e824918c2 0x14000800d0bd2 0x242de807a8063 0xdbc22080770286) (w 0x203423d8c4d0876 0x20ac46e80351212 0x2843c7893500ca 0x1ba412186030062)) (q (w 0x400685e90f36 0x2603c80050106 0x23d402d801511cd 0x10c408982430012) (w 0x17a43cd86710dd2 0x140418001001a 0x73409a400980f2 0x10b40008c610f2a)))) (q (q (q (w 0x5655380b900f2 0x113423d85cb1655 0x178c50181c117da 0x1bc441a403186b6) (w 0xa1c1a18031060e 0x1e6c37480150142 0x1e3c49a87911222 0x1e404180010bd2)) (q (w 0x140048aa70172 0xa1c1a186f08063 0xc402680150142 0x13040048aa70172) (w 0x17a43c88911000a 0x2392002c0790002 0x1e44488879b1a4a 0x21a004c78f1392))) (q (q (w 0x141748a010342 0x5404e8060802b 0xdb400040158002 0xafc2a68a8e8063) (w 0x12bc2e18c0f010e 0x22c06180cf08f6 0x3842108139027e 0xf0c4f282e906de)) (q (w 0xe603c80050246 0x31401c809d1019 0x540048c870062 0x1e3c49a8791123a) (w 0x79a004c0010bd2 0x9436383d10c76 0x1ac036848908fe 0x2fc4068b850346))))))) (q (q (q (q (q (q (w 0x19c43cc80790226 0x1e5c3bd879112d2 0x17a43cd86e919aa 0x13ba00ac00111ba) (w 0x17645d880c50cb2 0x1e400282e905e2 0x4e404b832a8063 0x27941e184ef05f6)) (q (w 0x2b9c0768025058a 0x233c00a803111ca 0x594218811300ca 0x19c43748079000a) (w 0x17a43c889690f36 0x2600480a10002 0x1e6c0048d2511cd 0x1e3c4e487911222))) (q (q (w 0x26000800d0bd2 0x48c06284171385 0x1e4216844d01d6 0x2600085e90012) (w 0x203200ac4a50111 0x11a018c8e50906 0x1942d2804d0976 0x17a43c789c915a2)) (q (w 0x28400a80310002 0x271c16f834d06b6 0x1e4400484c10106 0x403c80050bd2) (w 0x22c2004c011000b 0x2d9a008c005013a 0x14042401586c2 0xc400288ba8063)))) (q (q (q (w 0x42c0e140318012 0x23444148cd5053e 0x1e444b486e911b6 0x17a43cd8671007a) (w 0x33540e140398002 0x23f447480418216 0x1e444b486e91062 0x17a43cd8671007a)) (q (w 0x1ff2028c001053e 0x924023880f0082 0x1ba4241829f00a2 0x19c401e879112d2) (w 0xc401c85e90f36 0xe6000800d0012 0xc400085e90126 0x1484157882c8083))) (q (q (w 0x10601880010082 0x10447a807100b5 0xc4000800d0072 0x27ac00a80868063) (w 0x1445740158bc6 0x23cc00a40058012 0xc40088005094a 0x146928020800b)) (q (w 0x27243c889110f36 0x216c0ac40098f1e 0x41c2d28b451a3a 0x123414f84810c82) (w 0x2fc0858307037a 0x1e44488879b0dd2 0x1bc2f4878f126a 0x1c64155807f00f2))))) (q (q (q (q (w 0x46000800d000a 0x22b43d186730ac5 0x3bc00f813b1a7a 0x156c17d81a101f2) (w 0x2ec405482c50462 0x1ba446380091926 0x42f4879b0ce2 0xcc0028719048e)) (q (w 0xdb2004c0010022 0x70c01d82db04fa 0x233414f8cd515ce 0x25a435d86e91186) (w 0x19c401e800d0f22 0x142f480090f36 0x1d400080330002 0x401980050002))) (q (q (w 0x2d4c1c881588013 0x2d45df8b451a3a 0x6f42408b510046 0x2fc0858307006a) (w 0x1e5c3bd878f126a 0x230c03c806f0012 0x344668cd5053e 0x142f4879b0dd2)) (q (w 0x2bc0ec40118002 0x1bd4014820307d6 0x1aec03c811318ee 0x17a43cb877b0f36) (w 0x160a00ac0090002 0xf44119839b0c76 0x1224166842f004a 0x68c21c80df1416)))) (q (q (q (w 0x1ba43cc8113017e 0x1e444b4879b0ce2 0x242f487970ef6 0x2334461807900de) (w 0x7e0028001001a 0x33411882ff0029 0x4400f8c931762 0x230c03c806f0ce2)) (q (w 0x344668cd5053e 0x142f4879b0dd2 0x230c46680630002 0x2400685e9017e) (w 0x40198001000a 0xcc000800500ea 0x18e415040018002 0x1faa002c5a90fca))) (q (q (w 0xfa004c001002e 0x280401780118002 0xa9200ac0010cbe 0x414a401f8002) (w 0x8e00082d48043 0x13da012c00105b1 0x42ea40298002 0xd600082708063)) (q (w 0x197a01cc0010995 0x4060403b8002 0xfe00086bc807b 0x352020c0010bed) (w 0x437e40478002 0x14e000856680a3 0x1c5202ac0010e19 0x4342405d8002)))))) (q (q (q (q (q (w 0x18e000821480c3 0x1d7a032c0010eb1 0x4282406b8002 0x1be000812080db) (w 0x1192038c00101d1 0x407840778002 0x1ee000811080f3 0x5a03fc001041d)) (q (w 0x401540178002 0x20600082088057 0x53a041c0010349 0x7c03d40018002) (w 0x1e603c80e080f7 0xb82043cc2d0015 0x1449a864117f6 0x27243cd86e90392))) (q (q (w 0x5e441a40898f1e 0x21e3da80868117 0x5242d380610851 0x20a400a87ca80c3) (w 0x24e2bc80ff064e 0x1b1204bc0851175 0x1fda04dc253049e 0x194471409d80ca)) (q (w 0x29605288c88147 0x2322033c06711ad 0x343fd407d80fa 0x2b5404340a78fee) (w 0x2a619387d4810f 0x1e2055c1ad0665 0x15c32e407180e2 0x76c5a08b6104a2)))) (q (q (q (w 0x3c3858d1d1486 0x109c1a384e909ca 0xadc33780c90096 0x2fc0368603166e) (w 0x1aec37480170fe2 0x1e4448e89690f36 0x1e644b7878f126a 0x182007c0410bda)) (q (w 0x190408585a519f6 0x24444b4848d060e 0x17b43c789350f22 0x189c1fa824c8097) (w 0xf460582fb0c02 0x23406780ef015a 0xe401880170342 0x2d6c31440578022))) (q (q (w 0xe0c34f86f9004a 0x14cc0478b510dc2 0x1ffc2ab85550a6a 0x1fd401787bb0516) (w 0x1e443f880bf00ae 0x1e644b7878f126a 0x18642f687970ef6 0x12c3ee80110292)) (q (w 0xec50087e9002e 0x10400b804b0fba 0x27c5324025801e 0xbe0188399068a) (w 0x13841c085951569 0x2fc0e48b6d1ae2 0x1e3c4e4879b0dd2 0x24422b802a8097))))) (q (q (q (q (w 0x150c3138c0b012a 0x16842d185690a82 0x2f469584cf07be 0x14441ad82b3034e) (w 0xe401880170bc6 0x11fc0a5844e8057 0x33ec214804b173e 0x35c427080050466)) (q (w 0x10405f81c90d02 0x24444b4879b0dd2 0x7143c789c90f22 0x162f6879912de) (w 0x20422b854108e5 0xc8401a86130586 0x69c015806f019e 0xe4018851106b6))) (q (q (w 0x143f787e90bc6 0x1e443f887f5005e 0x7143ee800f0072 0x1e644b780250fb6) (w 0x1600b80410bda 0xae1a285330ccd 0x169c29a80030465 0xac4b484270cce)) (q (w 0x8454980aa8007 0x9942d485ad04da 0x2fc06280cb043a 0x2ec2d7821c805f) (w 0x17a017c02f0852 0x6c452181df038e 0xbc17f8a290136 0xe0c37586790d1a)))) (q (q (q (w 0xb5c48889690d76 0x71400183470056 0x1e3c49a879912de 0x17b43c8879b0dd2) (w 0x10a2001c041017e 0x106c23f844f0296 0xc4b78609173e 0x943ed800506f2)) (q (w 0x1fc400780310072 0x25bc3c88969002e 0xe02085ed0f32 0x1394379870b0045) (w 0x87c22383fd0afe 0x1874064806315de 0x24744b48ae71846 0x3fc301878f126a))) (q (q (w 0x162f68791166e 0x5c3f688d90292 0x3e001888d11a2 0x198c27482590d89) (w 0x308c30e80238b5e 0x40c05d842f05a6 0x2c3c5738b971706 0x2364301800f1016)) (q (w 0x5c3f688d1111a 0x1e4448e89690f36 0x382007c0030bda 0x16f42e380830036) (w 0x3bc1888095007a 0x3fc414803b0022 0x23540d080510016 0x2e01c80170fda)))))))) (q (q (q (q (q (q (w 0x3422008c3e50b11 0x161c0cc832701f6 0x6e1c1870f0d62 0x22ba008c2550021) (w 0x155400887cb002a 0x15e42f687970ef6 0x139c38b87828023 0x24c3e585290362)) (q (w 0x106c1fe8085002a 0xac008801b0c12 0x15e407f88291846 0x234444681490016) (w 0x1a643c780170fda 0x1e444b4879b0d76 0xe9c126400b8bda 0xf42a1860114ca))) (q (q (w 0xc4404a830d009e 0x9844148a6f05f6 0xe401888d501fe 0x1fb440581910f96) (w 0x282467d4011802e 0x7ec60d4015868e 0x2f042aa80990ab2 0x5421489c10b4e)) (q (w 0x2c58781030022 0x1fb4468888d001e 0x1e444888969002e 0x1e5c3bd878f126a) (w 0x22fa001c0030bda 0xe00180090082 0xc3fb804111ad 0x2e0328003802e)))) (q (q (q (w 0xdc45f80410fd5 0xe00185e50016 0x41400b80330fed 0x10c005c0590006) (w 0xa64495400f8006 0x272449a8783161a 0x138409386030832 0x235c00388cf0a9e)) (q (w 0x2c00780030066 0x3c3d083fa801f 0xe0058003024e 0x1fa410380890fdd) (w 0x332c62f847b0a9a 0x1243fa85e9060e 0x2e00480170006 0x2c3ee82df0fd1))) (q (q (w 0x5c00187f50012 0x2c00b809c8017 0xb7c04540098012 0x2e001800901fe) (w 0xd0c0af80130001 0x2e5c5c1842f0836 0x130400280c901a6 0x24d44e4891d12d2)) (q (w 0x180c001840b0f1e 0x2fc2f48791166e 0x3e16f80028003 0x2ec21780c90045) (w 0x2e0c081801514a6 0x2008c0d3172e 0xb7c4164001801e 0xc00580ff0002))))) (q (q (q (q (w 0x130404b40018012 0x12005c0010006 0x22cc05f80030982 0x44000800b0012) (w 0x400586031166 0x1e444b48911123a 0x2fc00485e90f36 0x403a80028003)) (q (w 0x46400140018142 0x19400080091172 0x143e08008800b 0x1400088c900f6) (w 0x403288f8800b 0xcc000c005118e 0x2600b87f6800b 0x4140004005800a))) (q (q (w 0x26ac000c059000a 0xc0bc806c800b 0xdcc01680208017 0x3140698343007e) (w 0x358c20b8429084e 0x2e45ca894301ae 0x25c2528aa706b6 0x5e447280ff0116)) (q (w 0x1e444b480270016 0x1400184c10bd2 0x14032801c800b 0x1de4002c003004e) (w 0x25f4000400b8002 0x288c11f8124801f 0x283c6638d57066a 0x20cc2a684a501ae)))) (q (q (q (w 0x2e41ad8a9b181e 0x1e8449a8003154e 0x1945fa800107f6 0x1a4054401186b6) (w 0x283c6ab84770382 0x20cc2a684a501ae 0x2430c8a9b181e 0x1aec55380b906b6)) (q (w 0xfec3d089350f5a 0x445fa80010006 0x19400780a306b6 0x1400580651172) (w 0x2c00780a48023 0xcc002c0050022 0x3e09380048017 0x2c00281050011))) (q (q (w 0x3c4be80728013 0x152005c0090002 0x1dc63a805d037e 0x2400f863700d6) (w 0x1408087fc8023 0x4c20c817e8027 0x17e430180050022 0x2c00f85310052)) (q (w 0x4600780010012 0x5fc4068045010d 0x14c4008858515e6 0x10c42fc85bd0b82) (w 0x40078603000a 0x7c0058029000e 0x22c2001c0030012 0x1c00f80030b0a)))))) (q (q (q (q (w 0x6000800f0012 0xe0008b0714a5 0x1600080170ff5 0x1d5c5aa85171429) (w 0x1e3c4e4857909e6 0x10403340098bd2 0xcd415c400b8002 0xb7c07f805a801f)) (q (w 0x29c019807d0016 0x5c000857900b2 0x232413b800a8023 0x1640088901014e) (w 0x41400080170af2 0x42bc8059014e 0x10343ec4011802e 0x1aec0e48009064e))) (q (q (w 0x14c400585e90f36 0x29c0198041009a 0x400880a11202 0x3fc0534009802e) (w 0x6a009c0170002 0x1c400c800f076e 0x1294663807f09aa 0x2a9c05c801300b6)) (q (w 0x52403b800911ce 0x2cdc298800317c2 0x13434c86bb123a 0x1e4403e80410016) (w 0x24042f480330f36 0x4405080bf11ea 0xe00b8001014e 0x405381050015)))) (q (q (w 0xe0018277002e 0x29c001810500f9 0x2332001c0170002 0xa44e8800100ca) (w 0x12004c003003e 0xa44e88009020a 0x1462001c003003e 0x14c003801f008e)) (q (w 0x400188bc800b 0x3400188b88003 0xc00080050002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2754799 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3944,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1077 21),Z2049,Z3105⟩,⟨⟨Z291,Z4048,Z291,Z291⟩,(R (R Z1311 u28 28) u58 58),Z2386,Z3385⟩,⟨⟨(R u11 Z519 11),Z4166,(R u11 Z519 11),(R u11 Z519 11)⟩,Z1569,Z2639,Z3613⟩,⟨(R (R Z775 u75 75) u80 80),(R u37 Z1880 37),Z2875,Z3832⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3967,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),(R u121 Z2106 121),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z374,Z4097,Z374,Z374⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2413,Z3451⟩,⟨(R (R Z612 u75 75) u80 80),(R u96 Z1637 96),(R u37 (R u21 Z2716 21) 37),Z3707⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1911 37),(R Z2910 u128 128),Z3873⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3991,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u85 Z1168 85),(R (R Z2221 u75 75) u108 108),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4126,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1493 85),Z2435,Z3521⟩,⟨Z651,(R u101 (R u65 Z1704 65) 101),Z2793,Z3758⟩,⟨Z936,(R u37 Z1970 37),(R u121 Z2937 121),Z3899⟩⟩,⟨⟨⟨Z172,Z4011,Z172,Z172⟩,(R u96 Z1228 96),Z2325,Z3323⟩,⟨⟨(R u42 Z479 42),Z4150,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1532,(R u57 (R u50 Z2490 50) 57),Z3572⟩,⟨(R Z721 u80 80),Z1808,Z2830,Z3789⟩,⟨(R u21 Z1044 21),Z2019,(R u121 Z3037 121),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3951,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1083 21),Z2053,(R u57 Z3117 57)⟩,⟨⟨Z331,Z4083,Z331,Z331⟩,Z1327,Z2390,Z3424⟩,⟨(R u27 (R u11 Z528 11) 27),Z1573,Z2644,Z3651⟩,⟨Z784,(R u101 Z1891 101),(R (R Z2884 u52 52) u64 64),Z3840⟩⟩,⟨⟨⟨Z61,Z3972,Z61,Z61⟩,(R u21 Z1140 21),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3201⟩,⟨⟨(R Z400 u80 80),Z4101,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1439 96),Z2417,Z3467⟩,⟨(R (R (R Z616 u75 75) u80 80) u108 108),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R u101 (R u85 Z2742 85) 101),Z3713⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1934 101),(R u57 Z2925 57),Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3997,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1180,(R u37 Z2290 37),Z3257⟩,⟨⟨Z465,Z4130,Z465,Z465⟩,Z1507,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3540⟩,⟨Z671,Z1751,(R Z2802 u114 114),Z3762⟩,⟨(R u27 (R u20 Z945 20) 27),(R u101 Z1985 101),(R u121 Z2941 121),Z3908⟩⟩,⟨⟨⟨Z180,Z4015,Z180,Z180⟩,(R u57 Z1242 57),Z2369,Z3331⟩,⟨⟨Z491,Z4154,Z491,Z491⟩,(R u96 Z1538 96),(R u50 Z2560 50),Z3579⟩,⟨(R u11 Z730 11),Z1817,Z2839,Z3816⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2026,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3928 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3956,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1104 85),Z2057,(R u121 Z3137 121)⟩,⟨⟨Z335,Z4089,Z335,Z335⟩,Z1337,Z2395,Z3433⟩,⟨(R u11 Z534 11),(R u96 Z1587 96),Z2679,Z3668⟩,⟨Z792,(R u101 Z1896 101),Z2892,Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3977,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),Z2170,(R Z3208 u128 128)⟩,⟨⟨(R Z405 u80 80),(R Z4107 u36 36),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u21 Z1456 21),Z2424,Z3475⟩,⟨Z622,Z1659,(R u50 Z2764 50),Z3719⟩,⟨(R u50 (R u20 Z896 20) 50),(R u101 Z1938 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4003,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u20 Z1194 20),(R u101 Z2304 101),(R Z3261 u128 128)⟩,⟨⟨Z471,Z4135,Z471,Z471⟩,Z1519,Z2463,Z3550⟩,⟨Z688,Z1785,Z2812,Z3776⟩,⟨(R u20 Z990 20),(R u101 Z1995 101),(R u121 Z2945 121),Z3913⟩⟩,⟨⟨⟨Z247,(R Z4038 u36 36),Z247,Z247⟩,(R u121 Z1268 121),(R Z2376 u106 106),Z3339⟩,⟨⟨Z502,Z4158,Z502,Z502⟩,(R u96 Z1542 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3598⟩,⟨(R u11 Z743 11),(R Z1865 u108 108),Z2850,Z3824⟩,⟨(R u85 Z1064 85),(R Z2034 u36 36),Z3087,Z3934⟩⟩⟩,⟨⟨⟨⟨Z35,Z3960,Z35,Z35⟩,(R u85 Z1108 85),(R u57 (R u42 Z2067 42) 57),Z3158⟩,⟨⟨(R Z352 u69 69),Z4093,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u27 Z1352 27),Z2408,Z3439⟩,⟨(R u11 Z570 11),Z1599,(R (R Z2696 u84 84) u114 114),Z3691⟩,⟨(R Z801 u32 32),Z1905,Z2904,Z3863⟩⟩,⟨⟨⟨Z88,Z3983,Z88,Z88⟩,(R u85 Z1158 85),(R Z2217 u108 108),Z3226⟩,⟨⟨(R u11 (R u1 Z420 1) 11),(R Z4111 u36 36),(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,(R u85 Z1475 85),Z2428,Z3512⟩,⟨Z645,(R u37 (R u1 Z1678 1) 37),Z2768,Z3739⟩,⟨(R u50 Z901 50),(R u37 Z1959 37),(R u121 Z2933 121),Z3886⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4007,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u96 Z1216 96),(R u101 Z2313 101),Z3318⟩,⟨⟨(R u42 Z475 42),Z4139,(R u42 Z475 42),(R u42 Z475 42)⟩,(R Z1526 u32 32),(R (R Z2485 u80 80) u128 128),Z3566⟩,⟨Z706,Z1797,Z2823,Z3783⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z1999 101),(R u121 Z3026 121),Z3917⟩⟩,⟨⟨⟨Z285,Z4044,Z285,Z285⟩,Z1288,(R Z2381 u106 106),Z3359⟩,⟨⟨(R u11 Z513 11),Z4162,(R u11 Z513 11),(R u11 Z513 11)⟩,Z1546,(R (R Z2616 u52 52) u59 59),Z3604⟩,⟨(R (R Z771 u75 75) u80 80),(R Z1869 u108 108),Z2859,Z3828⟩,⟨(R u85 Z1069 85),Z2045,(R (R Z3101 u108 108) u128 128),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3947,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),Z2050,(R u57 Z3106 57)⟩,⟨⟨(R Z296 u69 69),Z4049,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1312 u28 28) u58 58),Z2387,Z3399⟩,⟨⟨(R u27 (R u11 Z520 11) 27),Z4167,(R u27 (R u11 Z520 11) 27),(R u27 (R u11 Z520 11) 27)⟩,(R u27 Z1570 27),Z2641,Z3620⟩,⟨Z778,(R u37 (R Z1888 u5 5) 37),(R (R Z2880 u52 52) u64 64),Z3833⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3968,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),(R u121 Z2109 121),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z375,Z4098,Z375,Z375⟩,(R u96 Z1432 96),Z2414,Z3454⟩,⟨(R (R (R Z613 u75 75) u80 80) u108 108),(R u96 Z1643 96),(R u37 (R u21 Z2719 21) 37),Z3708⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1912 37),(R Z2911 u128 128),Z3874⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3992,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u85 Z1169 85),(R Z2222 u75 75),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z455 u75 75),Z4127,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1496,Z2444,Z3522⟩,⟨Z656,Z1712,Z2794,Z3759⟩,⟨(R u27 (R u20 Z941 20) 27),(R u37 Z1971 37),(R u121 Z2938 121),Z3901⟩⟩,⟨⟨⟨Z174,Z4012,Z174,Z174⟩,(R Z1231 u84 84),Z2358,Z3325⟩,⟨⟨Z480,Z4151,Z480,Z480⟩,Z1533,(R Z2537 u114 114),Z3574⟩,⟨(R Z723 u80 80),Z1809,Z2832,Z3791⟩,⟨(R u21 Z1046 21),Z2020,(R u121 Z3039 121),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3952,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1084 21),Z2054,(R u57 Z3118 57)⟩,⟨⟨Z332,Z4084,Z332,Z332⟩,Z1333,Z2391,Z3427⟩,⟨(R u27 (R u11 Z529 11) 27),(R Z1577 u32 32),Z2645,Z3661⟩,⟨Z786,(R u101 Z1892 101),(R (R Z2885 u52 52) u64 64),Z3841⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3974,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1141 21),(R (R (R u42 Z2141 42) u44 44) u58 58),(R Z3205 u128 128)⟩,⟨⟨(R Z401 u80 80),Z4102,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1444 u84 84) u91 91),Z2418,Z3469⟩,⟨(R (R Z617 u80 80) u108 108),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R u101 (R u85 Z2745 85) 101),Z3715⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1935 101),(R u57 Z2926 57),Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3998,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,(R u37 Z2291 37),(R Z3258 u128 128)⟩,⟨⟨(R u42 Z466 42),Z4131,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1510,(R (R Z2459 u46 46) u64 64),Z3545⟩,⟨Z672,(R (R Z1763 u106 106) u114 114),(R Z2804 u114 114),Z3763⟩,⟨(R u20 Z946 20),(R u101 Z1986 101),(R u121 Z2942 121),Z3909⟩⟩,⟨⟨⟨Z182,Z4016,Z182,Z182⟩,(R u57 Z1245 57),Z2370,Z3333⟩,⟨⟨Z496,Z4155,Z496,Z496⟩,(R u96 Z1539 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3591⟩,⟨(R u11 Z731 11),Z1850,Z2840,Z3817⟩,⟨(R u85 Z1060 85),Z2031,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3957,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1105 85),Z2058,(R u121 Z3138 121)⟩,⟨⟨Z343,Z4090,Z343,Z343⟩,Z1338,Z2399,Z3434⟩,⟨Z565,(R u96 Z1588 96),Z2681,Z3670⟩,⟨Z795,(R u101 Z1898 101),Z2897,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3978,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1154,(R u11 Z2185 11),Z3209⟩,⟨⟨Z406,(R Z4108 u36 36),Z406,Z406⟩,(R u21 Z1462 21),Z2425,Z3508⟩,⟨(R Z639 u5 5),(R u37 (R u1 Z1666 1) 37),(R u50 Z2765 50),Z3722⟩,⟨(R u20 Z897 20),(R u101 Z1939 101),(R u121 Z2930 121),Z3882⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4004,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u20 Z1195 20),(R u101 Z2307 101),(R Z3262 u128 128)⟩,⟨⟨(R u42 Z472 42),Z4136,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1520,(R (R Z2482 u108 108) u128 128),Z3551⟩,⟨(R Z693 u46 46),(R Z1787 u36 36),Z2813,Z3778⟩,⟨(R u20 Z992 20),(R u101 Z1996 101),(R u121 Z2973 121),Z3914⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4040,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1271 121),(R Z2377 u106 106),Z3341⟩,⟨⟨(R Z507 u106 106),Z4159,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1543,Z2594,Z3601⟩,⟨Z748,(R Z1866 u108 108),Z2855,Z3825⟩,⟨(R u85 Z1065 85),Z2042,Z3093,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3961,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1109 85),(R u57 (R u42 Z2070 42) 57),Z3167⟩,⟨⟨Z353,Z4094,Z353,Z353⟩,(R u27 (R u11 Z1353 11) 27),Z2409,Z3445⟩,⟨Z576,(R Z1605 u91 91),(R (R Z2699 u84 84) u114 114),Z3692⟩,⟨Z830,(R u37 Z1906 37),(R Z2906 u128 128),Z3864⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3984,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u85 Z1159 85),(R (R Z2218 u75 75) u108 108),Z3231⟩,⟨⟨(R u11 (R u1 Z421 1) 11),(R Z4112 u36 36),(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,(R u85 Z1481 85),Z2429,Z3515⟩,⟨Z647,(R u101 (R u65 Z1692 65) 101),(R u50 Z2770 50),Z3752⟩,⟨(R u50 Z903 50),(R u37 Z1960 37),(R u121 Z2934 121),Z3895⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4008,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u96 Z1217 96),(R u101 Z2317 101),Z3319⟩,⟨⟨Z476,Z4140,Z476,Z476⟩,(R u96 Z1527 96),(R (R (R Z2486 u80 80) u108 108) u128 128),Z3568⟩,⟨(R Z718 u80 80),Z1799,Z2824,Z3784⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u101 Z2000 101),(R u121 Z3027 121),Z3918⟩⟩,⟨⟨⟨Z287,Z4045,Z287,Z287⟩,Z1294,Z2382,Z3372⟩,⟨⟨(R u27 (R u11 Z515 11) 27),Z4163,(R u27 (R u11 Z515 11) 27),(R u27 (R u11 Z515 11) 27)⟩,Z1553,(R (R Z2618 u52 52) u59 59),Z3608⟩,⟨(R (R Z772 u75 75) u80 80),(R Z1870 u108 108),Z2862,Z3829⟩,⟨(R u85 Z1073 85),Z2046,(R Z3102 u108 108),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3948,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),Z2051,(R u57 Z3111 57)⟩,⟨⟨(R Z298 u69 69),(R Z4079 u36 36),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1313 u58 58),Z2388,Z3412⟩,⟨(R u27 (R u11 Z522 11) 27),(R u27 Z1571 27),Z2642,Z3644⟩,⟨Z781,(R u101 Z1889 101),(R (R Z2881 u52 52) u64 64),Z3835⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3969 u36 36),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1131 21),(R u42 Z2126 42),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z377,Z4099,Z377,Z377⟩,(R u96 Z1433 96),Z2415,Z3456⟩,⟨(R (R (R Z614 u75 75) u80 80) u108 108),(R u96 (R Z1653 u80 80) 96),(R u37 (R u21 Z2720 21) 37),Z3710⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),(R u57 Z2923 57),Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3993 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),Z2276,(R Z3237 u59 59)⟩,⟨⟨Z459,Z4128,Z459,Z459⟩,Z1500,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3524⟩,⟨(R Z669 u69 69),(R u50 (R u42 Z1729 42) 50),Z2795,Z3760⟩,⟨(R u20 Z943 20),(R u37 Z1972 37),(R u121 Z2939 121),Z3905⟩⟩,⟨⟨⟨Z176,Z4013,Z176,Z176⟩,Z1235,Z2359,Z3327⟩,⟨⟨Z486,Z4152,Z486,Z486⟩,Z1536,(R u50 Z2547 50),Z3575⟩,⟨Z724,Z1811,Z2837,Z3792⟩,⟨(R u21 Z1049 21),Z2021,Z3052,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),Z2055,(R u57 Z3124 57)⟩,⟨⟨Z333,Z4085,Z333,Z333⟩,Z1335,Z2392,Z3430⟩,⟨(R u27 (R u11 Z531 11) 27),(R u96 Z1582 96),Z2646,Z3663⟩,⟨Z788,(R u101 Z1894 101),Z2888,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3975,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),(R (R (R u42 Z2142 42) u46 46) u58 58),(R Z3206 u128 128)⟩,⟨⟨(R Z403 u80 80),(R Z4104 u36 36),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u21 Z1449 21),Z2420,Z3470⟩,⟨Z618,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R u101 (R u85 Z2746 85) 101),Z3716⟩,⟨Z883,(R u101 Z1936 101),(R u57 Z2927 57),Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3999,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u20 Z1188 20),(R u37 Z2296 37),(R Z3259 u128 128)⟩,⟨⟨(R u42 Z469 42),Z4132,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1517,(R (R Z2460 u44 44) u64 64),Z3546⟩,⟨Z677,Z1765,Z2806,Z3764⟩,⟨(R u27 Z954 27),(R u101 Z1987 101),(R u121 Z2943 121),Z3911⟩⟩,⟨⟨⟨Z185,Z4036,Z185,Z185⟩,(R u57 (R u27 Z1248 27) 57),Z2371,Z3334⟩,⟨⟨Z497,Z4156,Z497,Z497⟩,(R u96 Z1540 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3593⟩,⟨Z734,Z1854,Z2841,Z3820⟩,⟨(R u85 Z1061 85),(R Z2032 u36 36),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3958,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1106 85),Z2060,(R u121 Z3143 121)⟩,⟨⟨Z344,Z4091,Z344,Z344⟩,Z1339,Z2400,Z3436⟩,⟨(R u11 Z566 11),(R u96 Z1589 96),Z2690,Z3689⟩,⟨(R Z798 u32 32),(R u101 Z1901 101),Z2898,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3979,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),(R u11 Z2188 11),(R Z3210 u128 128)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),(R Z4109 u36 36),(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R u21 Z1467 21),Z2426,Z3509⟩,⟨(R Z640 u5 5),(R u37 (R u1 Z1672 1) 37),(R u50 Z2766 50),Z3733⟩,⟨(R u50 (R u20 Z898 20) 50),(R u101 Z1941 101),(R u121 Z2931 121),Z3883⟩⟩,⟨⟨⟨Z141,Z4005,Z141,Z141⟩,(R u20 Z1201 20),(R u101 Z2310 101),Z3263⟩,⟨⟨Z473,Z4137,Z473,Z473⟩,(R Z1521 u32 32),(R (R Z2483 u80 80) u108 108),Z3563⟩,⟨(R Z694 u46 46),(R Z1788 u36 36),Z2814,Z3780⟩,⟨(R u20 Z995 20),(R u101 Z1997 101),(R u121 Z2976 121),Z3915⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4041,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u121 Z1280 121),(R Z2378 u106 106),Z3351⟩,⟨⟨(R Z509 u106 106),Z4160,(R Z509 u106 106),(R Z509 u106 106)⟩,Z1544,Z2606,Z3602⟩,⟨Z764,Z1867,Z2856,Z3826⟩,⟨(R u85 Z1066 85),Z2043,(R (R Z3099 u108 108) u128 128),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3962,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1110 85),(R u57 (R u42 Z2074 42) 57),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z366,Z4095,Z366,Z366⟩,(R u27 (R u11 Z1355 11) 27),Z2411,Z3446⟩,⟨(R (R Z591 u28 28) u44 44),(R u96 Z1633 96),Z2700,Z3694⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1908 37),(R Z2907 u128 128),Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3989,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1166 85),(R (R Z2219 u75 75) u108 108),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),(R Z4113 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1487 85),Z2430,Z3517⟩,⟨Z648,(R u101 (R u65 Z1698 65) 101),(R u50 Z2771 50),Z3756⟩,⟨Z926,(R u37 Z1961 37),(R u121 Z2935 121),Z3896⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4009,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u96 Z1222 96),(R u101 Z2320 101),Z3321⟩,⟨⟨(R u42 Z477 42),Z4148,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u96 Z1529 96),(R (R (R Z2487 u80 80) u108 108) u128 128),Z3569⟩,⟨(R Z719 u80 80),Z1800,Z2826,Z3786⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2009,(R u121 Z3028 121),Z3919⟩⟩,⟨⟨⟨Z288,Z4046,Z288,Z288⟩,Z1305,Z2383,Z3375⟩,⟨⟨(R u11 Z517 11),Z4164,(R u11 Z517 11),(R u11 Z517 11)⟩,(R u27 Z1565 27),Z2626,Z3610⟩,⟨(R (R Z773 u75 75) u80 80),(R u37 Z1875 37),Z2863,Z3830⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2047,(R (R Z3103 u108 108) u128 128),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3949 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),Z2052,(R u57 Z3112 57)⟩,⟨⟨(R Z326 u5 5),(R Z4080 u36 36),(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R Z1314 u28 28) u58 58),Z2389,Z3415⟩,⟨(R u27 (R u11 Z524 11) 27),(R u27 Z1572 27),Z2643,Z3645⟩,⟨Z782,(R u101 Z1890 101),(R Z2883 u64 64),Z3837⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3971,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3192⟩,⟨⟨Z385,Z4100,Z385,Z385⟩,Z1436,Z2416,Z3458⟩,⟨(R (R Z615 u75 75) u108 108),(R (R u96 Z1654 96) u128 128),(R u101 (R u85 Z2736 85) 101),Z3712⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1933 101),(R u57 Z2924 57),Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3994 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1171 85),(R u37 Z2287 37),Z3255⟩,⟨⟨(R u42 Z463 42),Z4129,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1506,(R (R Z2457 u44 44) u46 46),Z3525⟩,⟨(R Z670 u69 69),(R u50 (R u42 Z1732 42) 50),Z2799,Z3761⟩,⟨(R u27 (R u20 Z944 20) 27),(R u37 Z1973 37),(R u121 Z2940 121),(R Z3906 u36 36)⟩⟩,⟨⟨⟨Z178,Z4014,Z178,Z178⟩,(R u57 (R u27 Z1239 27) 57),Z2365,Z3328⟩,⟨⟨Z488,Z4153,Z488,Z488⟩,(R u96 Z1537 96),(R u50 Z2551 50),Z3577⟩,⟨Z727,Z1814,Z2838,Z3810⟩,⟨(R u21 Z1050 21),Z2025,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1103 85),Z2056,(R u121 Z3132 121)⟩,⟨⟨Z334,Z4086,Z334,Z334⟩,Z1336,Z2394,Z3432⟩,⟨(R u27 (R u11 Z532 11) 27),(R u96 Z1583 96),Z2678,Z3665⟩,⟨Z790,(R u101 Z1895 101),Z2889,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3976,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1143 21),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),(R Z3207 u128 128)⟩,⟨⟨(R Z404 u80 80),(R Z4105 u36 36),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u21 Z1452 21),Z2421,Z3471⟩,⟨Z621,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2753,Z3718⟩,⟨(R u20 Z894 20),(R u101 Z1937 101),(R u57 Z2928 57),Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4000,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u20 Z1189 20),(R Z2299 u46 46),(R Z3260 u128 128)⟩,⟨⟨Z470,Z4134,Z470,Z470⟩,Z1518,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3547⟩,⟨Z683,Z1782,Z2811,Z3775⟩,⟨(R (R Z983 u84 84) u91 91),(R u101 Z1988 101),(R u121 Z2944 121),Z3912⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4037,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u57 (R u27 Z1251 27) 57),Z2375,Z3337⟩,⟨⟨Z499,Z4157,Z499,Z499⟩,(R u96 Z1541 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3596⟩,⟨(R u11 Z737 11),Z1863,Z2849,Z3823⟩,⟨(R u85 Z1062 85),(R Z2033 u36 36),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3933⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3959,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1107 85),Z2064,(R u121 Z3144 121)⟩,⟨⟨(R Z349 u69 69),Z4092,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1340,Z2404,Z3437⟩,⟨(R u11 Z567 11),Z1595,(R (R Z2695 u84 84) u114 114),Z3690⟩,⟨(R Z800 u32 32),(R u101 (R Z1904 u69 69) 101),Z2901,Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3980,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),(R (R Z2191 u44 44) u59 59),Z3211⟩,⟨⟨(R u11 (R u1 Z417 1) 11),(R Z4110 u36 36),(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,Z1470,Z2427,Z3510⟩,⟨(R Z644 u5 5),(R u37 (R u1 Z1677 1) 37),Z2767,Z3735⟩,⟨(R u50 (R u20 Z899 20) 50),Z1958,(R u121 Z2932 121),Z3884⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4006,(R u20 Z147 20),(R u20 Z147 20)⟩,(R Z1206 u32 32),(R u101 Z2311 101),Z3317⟩,⟨⟨(R u42 Z474 42),Z4138,(R u42 Z474 42),(R u42 Z474 42)⟩,(R Z1524 u32 32),(R (R (R Z2484 u80 80) u108 108) u128 128),Z3564⟩,⟨(R Z697 u46 46),Z1796,Z2815,Z3782⟩,⟨(R u20 Z1001 20),(R u101 Z1998 101),(R u121 Z2979 121),Z3916⟩⟩,⟨⟨⟨Z284,Z4043,Z284,Z284⟩,(R Z1282 u91 91),(R Z2380 u106 106),Z3352⟩,⟨⟨(R Z510 u106 106),Z4161,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1545,(R (R Z2615 u52 52) u59 59),Z3603⟩,⟨Z765,(R Z1868 u108 108),Z2858,Z3827⟩,⟨(R u85 Z1068 85),Z2044,(R Z3100 u128 128),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3964,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R u121 Z2102 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z369,Z4096,Z369,Z369⟩,(R u27 (R u11 Z1358 11) 27),Z2412,Z3449⟩,⟨Z605,(R u96 Z1634 96),(R u37 (R u21 Z2710 21) 37),Z3696⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1909 37),(R Z2909 u128 128),Z3868⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3990,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,(R u85 Z1167 85),(R (R Z2220 u75 75) u108 108),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1490 85),Z2432,Z3519⟩,⟨Z650,(R u101 (R u65 Z1703 65) 101),Z2777,Z3757⟩,⟨(R (R Z932 u84 84) u114 114),(R u37 Z1969 37),(R u121 Z2936 121),Z3897⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4010,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u96 Z1223 96),(R u101 Z2322 101),Z3322⟩,⟨⟨(R u42 Z478 42),Z4149,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u96 Z1530 96),Z2488,Z3570⟩,⟨(R Z720 u80 80),Z1801,Z2829,Z3787⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2011,(R u121 Z3036 121),Z3920⟩⟩,⟨⟨⟨Z289,Z4047,Z289,Z289⟩,(R (R Z1310 u28 28) u58 58),Z2385,Z3384⟩,⟨⟨(R u27 (R u11 Z518 11) 27),Z4165,(R u27 (R u11 Z518 11) 27),(R u27 (R u11 Z518 11) 27)⟩,(R u27 Z1566 27),Z2630,Z3611⟩,⟨(R Z774 u80 80),(R u37 Z1879 37),Z2869,Z3831⟩,⟨Z1076,Z2048,(R (R Z3104 u108 108) u128 128),Z3942⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
