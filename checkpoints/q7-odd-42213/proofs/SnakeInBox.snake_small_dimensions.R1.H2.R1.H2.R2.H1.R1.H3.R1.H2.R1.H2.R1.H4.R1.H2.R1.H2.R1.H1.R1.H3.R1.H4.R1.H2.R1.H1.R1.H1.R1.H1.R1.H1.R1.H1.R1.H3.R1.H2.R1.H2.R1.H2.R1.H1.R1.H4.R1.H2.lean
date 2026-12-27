import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2676383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136354877866086) (lf 57349) (lf 57349)) (lf 1532079) (lf 14832853147) (lf 3326221)) (node (lf 11611021453) (lf 828761849185206420) (lf 9445746397716005126304) (lf 3244363)) (node (lf 963857191810515078) (lf 6912925767) (lf 13429720636300764741676) (lf 3424633)) (node (lf 55528088969221) (lf 14966972615) (lf 3080313) (lf 1335403))) (node (node (lf 2483101701) (lf 12684992677) (lf 15101305051) (lf 3309861)) (node (lf 44533509529617) (lf 136901614297269) (lf 130307766132901) (lf 3424599)) (node (lf 14698143899) (lf 5436383241) (lf 16040911023) (lf 3441023)) (node (lf 6641602578041397330052) (lf 14027432081) (lf 1007707) (lf 138549740404776))) (node (node (lf 2617319431) (lf 11879702697) (lf 123710025195735) (lf 3326251)) (node (lf 5570224147) (lf 1423205656064065580) (lf 131407143526567) (lf 3473761)) (node (lf 87421577519247) (lf 1925325) (lf 1153052362330144976) (lf 138548129792016)) (node (lf 127005875298439) (lf 186923151409220) (lf 1153060609606910172) (lf 1491051))) (node (node (lf 73735) (lf 1482805) (lf 1585320401457348640) (lf 3440961)) (node (lf 434197) (lf 1859779) (lf 15638241449) (lf 3539303)) (node (lf 15100813457) (lf 15906513101) (lf 2023603) (lf 11275624488)) (node (lf 97318121824393) (lf 9076798002144061571222) (lf 3227907) (lf 15772336214)))) (node (node (node (node (lf 1106053) (lf 16912449643) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 16846119067) (lf 3277079)) (node (lf 918828891648401540) (lf 101717107957911) (lf 6913040483) (lf 3178833)) (node (lf 2214780949) (lf 47834057990151) (lf 15906676909) (lf 3539321)) (node (lf 88255274378863047984037892) (lf 1712209) (lf 3080313) (lf 16912449571))) (node (node (lf 4630814725) (lf 15906218125) (lf 16980386013) (lf 3309863)) (node (lf 97316511015053) (lf 136351858475176) (lf 1062975421309026468) (lf 3391835)) (node (lf 14832378011) (lf 180325276237832) (lf 17248936173) (lf 10939924496)) (node (lf 56627600613383) (lf 712787) (lf 1135045110511911098) (lf 123157382692916))) (node (node (lf 4765048839) (lf 11879686289) (lf 123710025097375) (lf 3309875)) (node (lf 14161191059) (lf 139100905971885) (lf 9076870068535266394278) (lf 3342691)) (node (lf 999887088878043286) (lf 1794243) (lf 1153052362061512880) (lf 12080889908)) (node (lf 8486322024707295297670) (lf 1761367) (lf 1153060608667254972) (lf 14362894422))) (node (node (lf 2751602697) (lf 33538661720085) (lf 123710025212121) (lf 3211591)) (node (lf 98966046916740) (lf 827461) (lf 1925227) (lf 3342701)) (node (lf 417827) (lf 15906611405) (lf 1859795) (lf 1491107)) (node (lf 101716705222793) (lf 136904298930391) (lf 3318163) (lf 126458870415456)))) (node (node (node (lf 1204359) (lf 7315267629) (lf 68725987057755) (lf 3424537)) (node (lf 96217938927759) (lf 135801968320663) (lf 1876069) (lf 3375445)) (node (lf 1261025489326342152) (lf 118211393151111) (lf 139104127590605) (lf 3391869)) (node (lf 125905692598437) (lf 5436448785) (lf 1153058410315186392) (lf 13087604776))) (node (node (lf 13221568645) (lf 11745419407) (lf 53332690034775) (lf 3424553)) (node (lf 7674566190327676371080) (lf 12550824091) (lf 61029808365607) (lf 3293533)) (node (lf 14832607373) (lf 876621) (lf 17248936113) (lf 13087408144)) (node (lf 96218610196615) (lf 5839151123) (lf 1711436586065690716) (lf 15772057652))) (node (node (lf 11208351879) (lf 3557187603) (lf 1008928926708908190) (lf 3424565)) (node (lf 14161240211) (lf 499761) (lf 9076870067985174806694) (lf 3457381)) (node (lf 1318945) (lf 5436448837) (lf 1007667) (lf 15033679968)) (node (lf 10920688686960707141640) (lf 1540278906820018198) (lf 17249050873) (lf 1597547))) (node (node (lf 92918464454791) (lf 1387141674136010772) (lf 123709890961617) (lf 3375433)) (node (lf 1252047976952643590) (lf 5167947781) (lf 1007723) (lf 3342703)) (node (lf 1466531) (lf 6376005711) (lf 16712130791) (lf 14362632278)) (node (lf 8560118005452542083208) (lf 1794139) (lf 3449251) (lf 138553498501216)))) (node (node (node (lf 1597587) (lf 7315365933) (lf 68725987057741) (lf 3293467)) (node (lf 927837190414786694) (lf 9076626847213796245654) (lf 1603340847750594628) (lf 3490133)) (node (lf 153933775536136) (lf 1035945575395639430) (lf 1957999) (lf 3539325)) (node (lf 99517413499013) (lf 123709085573265) (lf 1153058409375531192) (lf 126455112319016))) (node (node (lf 13221666949) (lf 3288703017) (lf 6510338127) (lf 3162411)) (node (lf 1204243) (lf 4094074925) (lf 1612345298024710182) (lf 3318163)) (node (lf 990895282853200012) (lf 1486246157188972620) (lf 17248886993) (lf 126453501706256)) (node (lf 127004935774343) (lf 981902380672499858) (lf 14020088513050138345532) (lf 14362787926))) (node (node (lf 13356032135) (lf 12148170899) (lf 53332689952801) (lf 3178813)) (node (lf 172051) (lf 175925887369248) (lf 16712016103) (lf 3408231)) (node (lf 6509830161) (lf 7315497029) (lf 1666398938913718322) (lf 1925278)) (node (lf 1333091880732491784) (lf 119311441649815) (lf 141304157634784) (lf 123159664394326))) (node (node (lf 1207006484530044932) (lf 101716973625493) (lf 141302345441489) (lf 3490121)) (node (lf 100615985488007) (lf 125357547602052) (lf 2056427) (lf 3506547)) (node (lf 24741763391493) (lf 7449862223) (lf 16577781943) (lf 15302156388)) (node (lf 163834346438690) (lf 8255168603) (lf 3547567) (lf 136354743648356))))) (node (node (node (node (node (lf 155653) (lf 138553901154406) (lf 155653) (lf 155653)) (lf 1925295) (lf 14967070931) (lf 3244303)) (node (lf 13758505101) (lf 846776247694688404) (lf 9445746397715736690848) (lf 3260747)) (node (lf 963870386419851410) (lf 5839052807) (lf 13429788191944845393964) (lf 3449251)) (node (lf 55528894341157) (lf 16040714439) (lf 3080313) (lf 1925283))) (node (node (lf 4630585349) (lf 11611185293) (lf 16980353243) (lf 3326245)) (node (lf 82208726765350394861289480) (lf 136901614297257) (lf 1062977070778040516) (lf 3473751)) (node (lf 14698111123) (lf 180325276237892) (lf 16040714415) (lf 3506559)) (node (lf 8412526040113757855906) (lf 15101206673) (lf 16980599003) (lf 12215287860))) (node (node (lf 4764803079) (lf 11879702673) (lf 123710025195679) (lf 3211569)) (node (lf 10134659219) (lf 12685107381) (lf 127008828350631) (lf 3490145)) (node (lf 122606218076303) (lf 1695939) (lf 1153052362330144944) (lf 1294371)) (node (lf 6715398561535624495238) (lf 186923151409172) (lf 1153060609606910140) (lf 1925302))) (node (node (lf 2751537159) (lf 33538661834789) (lf 12986944728738600452128) (lf 3506497)) (node (lf 3556941829) (lf 1613893) (lf 136904835899561) (lf 3178861)) (node (lf 1335331) (lf 14832738501) (lf 2056419) (lf 12080021539)) (node (lf 128104984289447) (lf 9076770979996205891734) (lf 3252619) (lf 136353804124246)))) (node (node (node (node (lf 1204357) (lf 16913358972) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 9224371956933029675162) (lf 3293463)) (node (lf 1171471) (lf 101717107859607) (lf 13060772241828668530722) (lf 3211601)) (node (lf 1543675913) (lf 56630687883271) (lf 16980484301) (lf 3187075)) (node (lf 88255274414894044026257412) (lf 6510223439) (lf 141303956185273) (lf 16912769148))) (node (node (lf 78582687194285503361908741) (lf 8707709976289488437388) (lf 16980353229) (lf 3326247)) (node (lf 114908697059465) (lf 136351858458792) (lf 1062977070777794724) (lf 3178845)) (node (lf 10403094669) (lf 180325276221448) (lf 16040960209) (lf 92368640737296)) (node (lf 1324080283297005574) (lf 745555) (lf 2072701) (lf 125356405981236))) (node (node (lf 10134560903) (lf 11879653521) (lf 122610245099679) (lf 3326259)) (node (lf 10403111059) (lf 16980091061) (lf 8781695141208057757862) (lf 3375461)) (node (lf 999887088878043278) (lf 1925339) (lf 1153051262549885104) (lf 1491102)) (node (lf 1384489) (lf 52232641372183) (lf 1007727) (lf 15033983072))) (node (node (lf 139273) (lf 1387141674136125476) (lf 123710025179345) (lf 3227975)) (node (lf 1237015) (lf 565253) (lf 893035) (lf 3211631)) (node (lf 811043) (lf 8707854109071898083468) (lf 1859763) (lf 1597475)) (node (lf 128105521225897) (lf 15034163414) (lf 3326211) (lf 15033262176)))) (node (node (node (lf 1335431) (lf 4094009381) (lf 8389369947) (lf 3473689)) (node (lf 113810124972175) (lf 828762948696850582) (lf 59930162520101) (lf 3391829)) (node (lf 153933775552532) (lf 127008023044231) (lf 139104127590573) (lf 3416479)) (node (lf 99517145063557) (lf 6510223377) (lf 1153058410315186360) (lf 117659019165736))) (node (node (lf 11074117765) (lf 16040452263) (lf 6510338139) (lf 3457321)) (node (lf 7674638256168252850316) (lf 16845856923) (lf 61029808136231) (lf 3342685)) (node (lf 846764701211852940) (lf 745551) (lf 15906709713) (lf 117657408552976)) (node (lf 127005338443943) (lf 14698602707) (lf 1711436586065690684) (lf 136351522422836))) (node (node (lf 13355835527) (lf 1378130076700524562) (lf 1843297) (lf 3473717)) (node (lf 7748434236364146507923) (lf 499745) (lf 15638257893) (lf 3506533)) (node (lf 270353) (lf 6241787981) (lf 811091) (lf 15302115428)) (node (lf 1333091880732508196) (lf 1540282755446259734) (lf 141304224751841) (lf 1925315))) (node (node (lf 92918464454789) (lf 103916265447603) (lf 123709890961569) (lf 3408201)) (node (lf 100615985488019) (lf 6778560517) (lf 1941739) (lf 3482023)) (node (lf 1859747) (lf 7449747535) (lf 16712130775) (lf 15033172003)) (node (lf 8560118009301034123400) (lf 6376104027) (lf 3482023) (lf 126459138850916)))) (node (node (node (lf 873787397950718084) (lf 11879686309) (lf 8389369933) (lf 3178789)) (node (lf 1187857) (lf 1107986675685179542) (lf 1603340847750594596) (lf 3539285)) (node (lf 18924920850) (lf 5436399685) (lf 7449927759) (lf 3359103)) (node (lf 125906229502117) (lf 14027448465) (lf 2056315) (lf 11275165736))) (node (node (lf 13221798021) (lf 3288702993) (lf 6376087639) (lf 3195179)) (node (lf 1543675923) (lf 8389107765) (lf 1612349146650951718) (lf 3375457)) (node (lf 990895282450497676) (lf 1695949) (lf 17248886961) (lf 9664552976)) (node (lf 100617059360903) (lf 6241804357) (lf 1711436585126035516) (lf 15033876576))) (node (node (lf 7305658333200028598407) (lf 12550856883) (lf 53332555735073) (lf 3350935)) (node (lf 3556941843) (lf 1614019) (lf 15638257833) (lf 3424615)) (node (lf 10805829777) (lf 7315628109) (lf 2056439) (lf 16644292728)) (node (lf 97318121824421) (lf 122609976533143) (lf 3162371) (lf 125358687682646))) (node (node (lf 9731940485) (lf 103915996881045) (lf 9445746397716005191888) (lf 3539273)) (node (lf 118208171532423) (lf 1630279) (lf 1941613) (lf 3252619)) (node (lf 55528357437477) (lf 14027448519) (lf 16577650871) (lf 15435874339)) (node (lf 1433773) (lf 104576584825608357357961242) (lf 3383707) (lf 138553766936676))))) (node (node (node (node (node (lf 155655) (lf 16643981419) (lf 155655) (lf 155655)) (lf 1532067) (lf 16846151899) (lf 3522833)) (node (lf 13758472325) (lf 846777897163456660) (lf 9445746396616225063072) (lf 3293515)) (node (lf 963870385950048390) (lf 6912794631) (lf 16980484325) (lf 3473785)) (node (lf 55528894275589) (lf 13893165199) (lf 3080313) (lf 16643981347))) (node (node (lf 2483200005) (lf 15906218149) (lf 139103322218701) (lf 3211559)) (node (lf 82209907429036952849072136) (lf 136901614280873) (lf 1062977070778040484) (lf 3490135)) (node (lf 981886983952621714) (lf 1477224662940811272) (lf 131407143362735) (lf 3539327)) (node (lf 8412490009117514285188) (lf 1008921229322190992) (lf 16980598971) (lf 13087703092))) (node (node (lf 2617434119) (lf 97318390276241) (lf 123710025162959) (lf 3227955)) (node (lf 10403094675) (lf 16980091067) (lf 131407143297191) (lf 3514795)) (node (lf 720663361889681550) (lf 1794255) (lf 1071986469257216176) (lf 1335454)) (node (lf 8486322024707362447522) (lf 186922480205844) (lf 1153060609606779068) (lf 16644489336))) (node (node (lf 2751537157) (lf 33538661834773) (lf 1585320401457250336) (lf 3522881)) (node (lf 12147925139) (lf 630853) (lf 16712016041) (lf 3244397)) (node (lf 303139) (lf 15906480325) (lf 2056403) (lf 12080930868)) (node (lf 101716168335497) (lf 9076798002144061472918) (lf 3260675) (lf 138552827412566)))) (node (node (node (node (lf 1335429) (lf 138555109113976) (lf 1335429) (lf 1335429)) (lf 4094042157) (lf 1810525) (lf 3375385)) (node (lf 148439304364038) (lf 135802102669463) (lf 15504023779) (lf 3293521)) (node (lf 2214780937) (lf 12027736550504854511622) (lf 16980484269) (lf 3219847)) (node (lf 99517413531813) (lf 5436465169) (lf 141303956054201) (lf 98967321215016))) (node (node (lf 10000343173) (lf 11879702695) (lf 1135030266232520908) (lf 3375401)) (node (lf 114909770817679) (lf 12685107355) (lf 1892455) (lf 3195229)) (node (lf 12684845197) (lf 647245) (lf 16040960177) (lf 98965710602256)) (node (lf 1324114368157466630) (lf 679955) (lf 68727732019293) (lf 126455917625396))) (node (node (lf 11208302727) (lf 797232803100295312) (lf 122609976598687) (lf 3375413)) (node (lf 12013723795) (lf 16980091053) (lf 9076843046387410583718) (lf 3391845)) (node (lf 999887088878010510) (lf 1053962173398220994) (lf 1007715) (lf 1597598)) (node (lf 22542605918217) (lf 1540282755446358086) (lf 909407) (lf 15302418532))) (node (node (lf 2751602697) (lf 1387141674136125460) (lf 141302345490649) (lf 3293511)) (node (lf 5838659603) (lf 6778560517) (lf 909419) (lf 3285391)) (node (lf 1351843) (lf 1695823) (lf 1728691) (lf 1597603)) (node (lf 8560118009301034123428) (lf 16644776150) (lf 3350935) (lf 15772418144)))) (node (node (node (lf 1597575) (lf 3020201997) (lf 6510321741) (lf 3490073)) (node (lf 113810124955783) (lf 1107986675685277862) (lf 55531981545509) (lf 3424597)) (node (lf 153933104447496) (lf 963883583311200390) (lf 139104127393965) (lf 3441021)) (node (lf 125906229469349) (lf 12396644407632502292496) (lf 1153058410315055288) (lf 123156577386536))) (node (node (lf 13221601413) (lf 1071953480082833550) (lf 53332690001999) (lf 3506473)) (node (lf 7674638256168252850312) (lf 1126003273486450842) (lf 1612349146651181126) (lf 3211615)) (node (lf 990879889287708812) (lf 876623) (lf 15906709681) (lf 123154966773776)) (node (lf 100616656707719) (lf 14430134419) (lf 1711436586065559612) (lf 138550545711156))) (node (node (lf 11208417415) (lf 12282405043) (lf 53332690051153) (lf 3506485)) (node (lf 1220629) (lf 401441) (lf 136904835916005) (lf 3539301)) (node (lf 6509830161) (lf 7315529805) (lf 811059) (lf 15436333158)) (node (lf 1333088032240467976) (lf 119311441748167) (lf 17249050849) (lf 16644595832))) (node (node (lf 92368171745412) (lf 101716973740197) (lf 141302345474257) (lf 3424585)) (node (lf 118208171532435) (lf 125907840311429) (lf 1958123) (lf 3359091)) (node (lf 1351717) (lf 6375989319) (lf 16712130743) (lf 15033720928)) (node (lf 8560118009301034107016) (lf 8255152219) (lf 3514795) (lf 15301697636)))) (node (node (node (lf 1089541) (lf 12685025453) (lf 12839492374438441861196) (lf 3227941)) (node (lf 44532435656713) (lf 1107986125593821334) (lf 1603336999258325028) (lf 3359063)) (node (lf 10671579283) (lf 4765294601) (lf 1648378493627318350) (lf 3383707)) (node (lf 125905692565637) (lf 15101206733) (lf 1024123) (lf 15771959336))) (node (node (lf 1105927) (lf 3288670225) (lf 6376054863) (lf 3244331)) (node (lf 1812111379) (lf 8389107757) (lf 13208364209366475784230) (lf 3408225)) (node (lf 990895282853150860) (lf 1679555) (lf 15638077617) (lf 15771762704)) (node (lf 127005875364007) (lf 6241804309) (lf 141304224768189) (lf 15302312036))) (node (node (lf 1122313) (lf 12282388627) (lf 1585320401457348688) (lf 3375425)) (node (lf 3556941829) (lf 1630403) (lf 136904835915945) (lf 3457383)) (node (lf 15100813471) (lf 14027432133) (lf 2023651) (lf 16912728188)) (node (lf 101716168335525) (lf 9076798002144061571270) (lf 3187075) (lf 126458199326806))) (node (node (lf 95117487743109) (lf 846777897163571364) (lf 8302034753247350751392) (lf 3162443)) (node (lf 118209782210711) (lf 5839118407) (lf 68726792429645) (lf 3375481)) (node (lf 29139809902597) (lf 14966989007) (lf 2039929) (lf 15436374118)) (node (lf 1532077) (lf 14967087323) (lf 3195149) (lf 15435915366))))) (node (node (node (node (node (lf 1161947396767268868) (lf 16644923512) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1053944579064430754) (lf 14698569883) (lf 3227927)) (node (lf 13758734477) (lf 101717107957927) (lf 1859683) (lf 3342667)) (node (lf 963870386419851398) (lf 56630687948871) (lf 15906676941) (lf 3506553)) (node (lf 88253503491431971867082756) (lf 8781650092566125265038) (lf 3080313) (lf 16644333688))) (node (node (lf 4630683653) (lf 15906349229) (lf 15101305037) (lf 3227943)) (node (lf 82209907429036952849055752) (lf 101717040857256) (lf 1044961022799544484) (lf 3539287)) (node (lf 12684894363) (lf 180324605132808) (lf 1076488969238724782) (lf 10604380176)) (node (lf 1368103) (lf 1728595) (lf 16846119099) (lf 117659824472116))) (node (node (lf 4764917767) (lf 11879686313) (lf 123710025162911) (lf 3277107)) (node (lf 12013707411) (lf 12685058221) (lf 9076870068535266394310) (lf 3539297)) (node (lf 8191075032088930599054) (lf 1925327) (lf 1153052362329948336) (lf 11275583528)) (node (lf 8486285992611741450374) (lf 186923151294484) (lf 1139548160517701820) (lf 16912924796))) (node (node (lf 73733) (lf 29140480991253) (lf 1585320401323032608) (lf 3547567)) (node (lf 12147925125) (lf 6778626117) (lf 1117020816129425576) (lf 3309933)) (node (lf 319523) (lf 13758931085) (lf 2056371) (lf 1490979)) (node (lf 101716168319113) (lf 9076798001593970114710) (lf 3293443) (lf 125359358771296)))) (node (node (node (lf 1597573) (lf 3288702989) (lf 6510321755) (lf 3408153)) (node (lf 87420906365063) (lf 100617327796375) (lf 8634112179769926238370) (lf 3342673)) (node (lf 2214764553) (lf 127008023109831) (lf 15906480301) (lf 3375485)) (node (lf 95119098552453) (lf 6510223437) (lf 136904835801273) (lf 12215189544))) (node (node (lf 11074084997) (lf 16040468655) (lf 1826911) (lf 3408169)) (node (lf 6493974569610265067656) (lf 16845873339) (lf 61029808365639) (lf 3277149)) (node (lf 12684894349) (lf 745549) (lf 17248936145) (lf 12214992912)) (node (lf 100617059377319) (lf 6107619411) (lf 68726792364093) (lf 12080472116))) (node (node (lf 13355786375) (lf 1466419) (lf 1008928926708973774) (lf 3391797)) (node (lf 14161207443) (lf 1135011022429913260) (lf 9076870068535266164902) (lf 3424613)) (node (lf 999886538786652302) (lf 1679437) (lf 1007699) (lf 14362591318)) (node (lf 26940786647049) (lf 1540282755446358038) (lf 210014909087838) (lf 15436636262))) (node (node (lf 335881) (lf 1387137825643986964) (lf 141302345490641) (lf 3342663)) (node (lf 5838659591) (lf 6778626117) (lf 876643) (lf 3309935)) (node (lf 1368227) (lf 5436465223) (lf 1126035161941164210) (lf 14362001443)) (node (lf 8560081976655523119240) (lf 16644833497) (lf 3416479) (lf 136354475212896)))) (node (node (node (lf 1335443) (lf 7315234853) (lf 8389402717) (lf 3522841)) (node (lf 113811198828687) (lf 1107986675685277846) (lf 59930162274341) (lf 3473749)) (node (lf 153933775552520) (lf 1035941177349128326) (lf 9298226494919463764140) (lf 3506557)) (node (lf 125905424130181) (lf 15101206735) (lf 1121531562716496056) (lf 125355600674856))) (node (node (lf 11074183301) (lf 1450033) (lf 6510338135) (lf 3522857)) (node (lf 7674638256168252833928) (lf 1548349) (lf 1612349146651181094) (lf 3277151)) (node (lf 990895282853200020) (lf 876635) (lf 17248919729) (lf 125353990062096)) (node (lf 127005875314855) (lf 14698569875) (lf 14020088513050138345532) (lf 1597622))) (node (node (lf 13355901063) (lf 12550840499) (lf 53332690051105) (lf 3522869)) (node (lf 3556941843) (lf 4094042145) (lf 128108608659625) (lf 3359079)) (node (lf 794657) (lf 6241755205) (lf 679987) (lf 1294443)) (node (lf 1333091880732508168) (lf 122610110881991) (lf 17249018081) (lf 16913031292))) (node (node (lf 1207006484530069517) (lf 103916265447589) (lf 123709890896033) (lf 3457353)) (node (lf 118209782145171) (lf 112163408068740) (lf 1925347) (lf 3391859)) (node (lf 29140078370853) (lf 7449731143) (lf 16577781975) (lf 15301640227)) (node (lf 876589) (lf 6376087635) (lf 3522821) (lf 15772450916)))) (node (node (node (lf 1409359877) (lf 15906250925) (lf 139103322218715) (lf 3260709)) (node (lf 44533509398537) (lf 101717107974313) (lf 1603340847750348836) (lf 3408215)) (node (lf 12550660251) (lf 5436399625) (lf 16040911055) (lf 3408255)) (node (lf 125906229436549) (lf 123709085556881) (lf 8389615707) (lf 136350717116456))) (node (node (lf 1543577607) (lf 1369121227708629008) (lf 12913153249393756520526) (lf 3309867)) (node (lf 3422740499) (lf 68723570810925) (lf 128108608413863) (lf 3440993)) (node (lf 122606352326811) (lf 1794253) (lf 17248690353) (lf 136349106503696)) (node (lf 127005338427527) (lf 6241689621) (lf 139104127525053) (lf 15436529766))) (node (node (lf 2751537159) (lf 12550824083) (lf 12986944728738600452128) (lf 3408193)) (node (lf 172037) (lf 1728707) (lf 16712016101) (lf 3506535)) (node (lf 123705863954577) (lf 14832771277) (lf 2023635) (lf 11274616867)) (node (lf 101716705222823) (lf 8191327264458147414166) (lf 3195139) (lf 14362173526))) (node (node (lf 112709673787525) (lf 846777897163571348) (lf 9445746397716005191840) (lf 3195211)) (node (lf 118209782145159) (lf 6912860231) (lf 68726792429613) (lf 3408249)) (node (lf 55528894308389) (lf 14027448463) (lf 3080313) (lf 1925155)) (node (lf 1925293) (lf 14832853203) (lf 3244301) (lf 15772467302))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf32407c3010799 0xa6a408c307086a 0x1afa149c2930ac2 0x204e308829b8e06) (w 0x95414b481588c2 0x39c0c98284902f 0x206e1d483ce9033 0x20762d8854f0781)) (q (w 0xf4a40fc7130d99 0x45c30685fb0d3a 0x208e070826c9043 0x19c4412c71d0d39) (w 0x20a63898710904f 0x11842d8882b8d7a 0x20be27e8419105b 0x20c61b383630275))) (q (q (w 0xd32419c8250c19 0xf3a41ac4490886 0xea41e148378aae 0xf842bb83169073) (w 0x1c7438d483b87be 0x4740728132907b 0xf7c2af83e4907f 0x1ed428287aa87bf)) (q (w 0x21062ad85c087cb 0x1612421c4890969 0x1afc422c5f10e02 0x1a7438e8690908f) (w 0x212e389865e9093 0x1aea426c70d0cfd 0x214638d884f8e3a 0x21241e2485388ca)))) (q (q (q (w 0x17ec37a855890ab 0x215e38186508deb 0x216636e86f30d45 0x173a42dc5530939) (w 0x1a4a42ec5fb0e36 0x218635e885f8e26 0x1a72431c5050945 0x21961e6884f909e)) (q (w 0x198c361c6c50d85 0x21a62ce85ce90cf 0x9ba435c7030d29 0x21b634c85f50caa) (w 0x173a437c44707c1 0x17d439148718a9e 0x17bc35e846690e7 0x1c4c35e48758d26))) (q (q (w 0x21e637f858490ef 0x21f6349887b8bde 0x22061d4887f878a 0x6340ca87f7040d) (w 0x1c7432e488382da 0x221e4228660910b 0x2226330885704e1 0x9fa445c18d040d)) (q (w 0x21ec327488d8ac2 0x1722447c26f10f7 0x17a430548918a0a 0x18fc35c86848bd3) (w 0x1652305c1f90672 0x6d414c48938ae6 0x225e2ba8594912b 0x190244cc25904fd))))) (q (q (q (q (w 0x1bfa320c1f90bda 0x127244dc64f0e26 0xb2c2e2489d8aaa 0x181e37d8606913f) (w 0x6a450c7130c9d 0x17223eac7870faa 0x1952451c42b0a16 0xf12452c6990d8a)) (q (w 0x1bcc34b486d90da 0x12741e288a78da2 0x22ae165827e9153 0x22aa456c1af0525) (w 0x221438d48ab84aa 0x21d643a83c68e37 0x1a62442c567113d 0xa942c948af8d8a))) (q (q (w 0x22ce27d85c89163 0x1bfa45ac7030e01 0x1c7436b48b790be 0x150245cc6cb0daf) (w 0x15b414c48bb8a0a 0x168c20548bd8abe 0x230620685c4917f 0xd32461c24f0531)) (q (w 0x155c1e248c58846 0x18fe31f81f8918f 0x227a464c1b903e5 0x4840a348cb8852) (w 0xedc091840a919b 0x1d143a6801a8247 0x1d362bd8298876f 0x1c5242bc8570e29)))) (q (q (q (w 0x16742da48cf8e06 0x234e2ce85b291a3 0x1982425c84b0e21 0x15ba46ac6310e06) (w 0x10dc1e648d78b4e 0x236e2fd869d11b3 0x1baa46ec55704d9 0x237e28e8339109a)) (q (w 0x1c84350c7030d41 0x238e0ad814c91c3 0x1afc472c7030ce9 0x1194474c32911cf) (w 0x23b637d85e091d7 0x18c2477c0070c7a 0x23b434048f18e06 0xa5a476c339000e))) (q (q (w 0x1c442da48f384ba 0x20ac2da48f58bde 0xa0247bc4671057 0x153424d488b9116) (w 0x23ee12a828091f3 0x19ca46dc8db0d21 0xf0247ec6930e26 0x108c20548ff90c2)) (q (w 0xb3410349018242 0x10ac46242c5858a 0x240e0bf849c918b 0x34a2f5c5ed0bd5) (w 0xabc13e45ed84b2 0x91c10382570ade 0x154c24c490583ea 0x1a4c36683c1120f)))))) (q (q (q (q (q (w 0x39400d49098bde 0x243612d856e9217 0x1a92487c8250e1d 0x39444c49118d8a) (w 0x244e12d82069133 0x16d248ac0e71155 0x1aec387846105a6 0xea41e6869d0bf6)) (q (w 0x46a48bc4170b3a 0x16742d840bd817a 0x246e073813c9233 0x16941a68515040d) (w 0xb142e485c50b46 0xfac2c8491d918a 0x21de43b864e923f 0xd32432c86508c1))) (q (q (w 0x15242a1837b0a1e 0x20ac230492185ba 0x152410f85409057 0x24962a085171247) (w 0x249e11681df0385 0xaec16c884b0b65 0x24ae414860e9253 0x185a496c6c50cf1)) (q (w 0x1bc19446178bf2 0x24c60758116925f 0xf1a499c5710b25 0x13ec2a1493585d2) (w 0x24e617483c0926f 0x1e8a49dc38908cd 0x6dc3d1493d854a 0x25064358714927f)))) (q (q (q (w 0x13ec17185b1078e 0x24d24a1c4a5094e 0x251638a85f10d2a 0x1a642da854f0785) (w 0x19542f885f50e2a 0x25143de46518ca2 0x167415d89430b6a 0x105c261859303ba)) (q (w 0x22c449f80e1036e 0x1ef24a1c571097e 0x17840034945926a 0x1a541e145e18bc6) (w 0x9b438a85570be2 0xf0a2f1c6510b6a 0x46246dc3a911b6 0xaec2f14815902a))) (q (q (w 0x16740708417128f 0x252e1c485409293 0x3844a6c59d128d 0x16a420480d2929f) (w 0x9e40cf856f0036 0x9d6101820104ea 0x16ac0b781c3054e 0x23f419349518b26)) (q (w 0x15241b0851692a7 0xba419345178a86 0x255e0ab811892ab 0x70c0fd822d0a2d) (w 0x1eac3fb85178542 0x145c3c6495982de 0x145e2d5816f0f3a 0x154c11b89370931))))) (q (q (q (q (w 0x1b3431a83c103ae 0x19e42f785f50d26 0x145c03783270ce6 0x16ac0d3895905d2) (w 0x7f42d44517882e 0x15bc3d881a1067e 0xec14382a105ee 0x13ec25284a312a2)) (q (w 0x16ac0b7859d0b62 0x1522366c4170e22 0x129c17183250712 0xb740e18951045a) (w 0x24de02c816f05f6 0x56c4a8c11f0291 0x248c3968749040e 0x55c23383890726))) (q (q (w 0x24dc0de82a10f62 0x19cc20b816f00de 0xf6436685ef0d7a 0x16441f583d507ae) (w 0x252417d851708a6 0x12fc26284c31286 0x145e16e857100b2 0x145c3c682a10f1d)) (q (w 0x15c42c989431292 0x114c1f54517897e 0x24de03481168d9b 0x67c4a1c35d05ed) (w 0x16c427d84a50a8a 0x9d4307893092b3 0xd3438883b30bde 0x129c27d85070b62)))) (q (q (q (w 0x80c2ce85ab0946 0x10bc1d3883a84eb 0x45c23083c101d6 0x17c430786bd0d2a) (w 0x256e38887150bde 0x1bc13a82e312b2 0x5bc0e182a70f1e 0x9d60ab84170b3a)) (q (w 0x12942a2803b1285 0x235e1d988d69287 0x14242838207069a 0x250c251495989e6) (w 0x6f4143895912bb 0x68213ac16f04ea 0x128c150821b0076 0x8b429b81c3094a))) (q (q (w 0x16340b7857104ea 0x257e037832684eb 0x1c542da82bb0f1a 0x1a542f785f10ce6) (w 0x1eaa4b0c3c10d26 0x3844a3496385d2 0x10bc35f8460928f 0xe9c33a883b0be2)) (q (w 0xa2c0378961064e 0xb74153878d12c6 0x251c0ab805905f6 0x1afc49d4961882e) (w 0x19d427d85f10a8a 0x1bc4ad83270b62 0x24ee20b82fb05ba 0x1e3a4adc6410de1))))))) (q (q (q (q (q (q (w 0x25960ab859d1276 0x16c41c484fb0a89 0x17c435e871508ce 0x105c34986950bde) (w 0x25a617487bc92cf 0xa840e1822d12ca 0x5bc16e827512c2 0x130c26284bf00b2)) (q (w 0x145c2c6830f0b3a 0x9d40db893c84eb 0x9d620b859d128e 0x242a49ec3590b61) (w 0x244c14b490b806e 0x1e3a4b0c16f037a 0x1e8c0ca832103aa 0x18bc35e846712c2))) (q (q (w 0x5d42d887110bde 0x129c27984fb07b2 0x15c425185090b2e 0x105c26184bf034e) (w 0xf642cb496585c6 0x25944b18969102e 0x167425f8571128e 0x25824b2c157082e)) (q (w 0x1e8a4b5c4f30a12 0xf1c12b896d81c2 0x14244ac8967040e 0x25be3e184170a6e) (w 0x128c25281db1285 0x5bc2b881b312de 0x1cbc471874a9287 0x17bc33983250726)))) (q (q (q (w 0x257427d85b10e22 0x1e3c118822d00de 0xbec16e89430386 0x131425f805902de) (w 0x105c187859d0986 0x23cc00d48e382ae 0x25ac25184a50076 0xf5c1ec88e31287)) (q (w 0x5bc2b882dd0b2e 0x259426184bf00b2 0x257601d82f891c7 0x1afc2f886750645) (w 0x15141c4896b88ce 0x205c0d1496f882e 0x25c606a83c68347 0x9f20d1c21b0345))) (q (q (w 0xe4c396497384aa 0x17c438a85b50576 0x105c43a83c70d2a 0xa6e14d86308d2b) (w 0x1bc1c981d708ce 0x1a54070878d0e5a 0x105c124821d12e6 0x1ec2318c23702ae)) (q (w 0x13e42b7894704aa 0x25bc0d1863112c2 0x15c417d83d907aa 0x131425f81a702de) (w 0x6dc0ab84170986 0x18c62fc86368347 0xc9c11b867b03ae 0xbec3c6806f1276))))) (q (q (q (q (w 0x68c3d1463782ae 0x12fc02c81a70c6e 0x238c4b2830f098a 0x24fc2ce8417128e) (w 0x18de2ce8417128e 0x5bc0ed81e11209 0x206412c801a83c3 0x1c442da82b704fe)) (q (w 0x35423386bd0bde 0x259c2a283c70712 0x105c0b787c303c2 0x7860ab859d0366) (w 0x17c433a806f0649 0xe24233878f0d7e 0x7840e1822d0a8a 0x18dc2cb83d50346))) (q (q (w 0x5bc2b882fb05ba 0x130c26284bf00b2 0x25940ab84170b3a 0x6cc10341a391c6) (w 0x205c24c87bc83c3 0x12fc2b8859707b2 0x18dc24c87aa8c6f 0xf042f885530d9e)) (q (w 0x14dc2d889670e2a 0x238c4a381a309f6 0x12fc0ab827512ca 0x105c2ce8517098a) (w 0x9d62fc86568347 0xc8a28bc8ef03f1 0x13ec2d845378ce6 0x17e615088fa8be3)))) (q (q (q (w 0x129a31bc8e708cd 0x1944136465785c6 0x253c3c646518aa2 0x18f631e81f88ceb) (w 0x1a561e1854f0b61 0xce2471c54d0931 0xb0c10346818d02 0x212c2dd48ef858e)) (q (w 0x159c157888a920b 0x153c2da488b89f2 0x17bc34987110782 0x70c2d2890c9277) (w 0x248c11681df040e 0xa0a49fc16f0a92 0xb2c4a3c89f0ace 0x193c389860e92cb))) (q (q (w 0x25be40f867292cf 0xc8a4bac8c704dd 0x207c3174977925a 0x25ee01b827e92f3) (w 0x9fa4bec02f00e9 0x384137497f8442 0x1f0c2e8891c9303 0x6dc0d9816f05ba)) (q (w 0x1bcc33b491d861e 0x8aa4c2c6131307 0x23f41e249878102 0x262e15089729313) (w 0x2636037806b0e55 0x4644c7c81308cd 0x264e15088169323 0xf124cac5130949)))))) (q (q (q (q (q (w 0x8742e4499785c6 0x16449f835f1242 0x16941a682070a2a 0xa1c2b784f90b46) (w 0x8760b782dd0b1a 0x87428ac5d10b25 0x1642b882dd1076 0xc3c26184c5097e)) (q (w 0x17442c8421d837a 0x8721eac3d51077 0xf5441d83d707b2 0x145210ec4bf0ae2) (w 0x23142e243d78ae2 0x168c2b782a704e6 0x16342a1850b069a 0xc3c262857105ba))) (q (q (w 0x5bc0e1822d0406 0x247410e83d700b2 0x15c441d84bf0986 0x12fc2b883d5097e) (w 0x9ce42f860e843b 0x176c00343d5878a 0x1bc0ea43d78bba 0x177617d895e8bb7)) (q (w 0xba43fd89590945 0x17cc33b85dd05c6 0x1ed407081190c26 0x5bc16e82a1050e) (w 0x15c44a1428780de 0x17e43da45dd82de 0x75406a80e102ea 0x17d430986350232)))) (q (q (q (w 0x257c33b86790be6 0xf642ee87fb05d2 0x1e8403782870b2e 0x55c3e381b7037a) (w 0x69c2b882fb05ba 0xc3c26184bf00b2 0xf0a0d1c1a3043a 0x46430785ef0d26)) (q (w 0x262c485827e843b 0x6f412a82a111de 0x5bc02c880b050f 0x33c2b744c385ba) (w 0x130e26187c68bbb 0x184c2f9c6f30c65 0x18ce17d88d88beb 0x183433bc06f0231))) (q (q (w 0x55c319869d0bf6 0xea43e381b70f42 0x20cc1e845fb81c2 0x130c2fd87b48c67) (w 0x173a261c1a30fca 0x23622fdc6a510e6 0xfac2cb46798752 0x1a9621b89168d27)) (q (w 0x9d44c0487385f6 0xf0c1398112918b 0x5940b489809217 0x130c43987b8922f) (w 0x5bc16e82870346 0x25243d387e100b2 0xa1e0d184c310e6 0x1842261c1210699))))) (q (q (q (q (w 0x21ce33086118e06 0x10dc432491d8226 0xa1e2e882869243 0x247a493c16f124d) (w 0x114c2b881a3050e 0xb7418a41a3897e 0x173c4ad851c850f 0x250e1e486cc927f)) (q (w 0x45a4acc70b0c35 0x10dc230495b80de 0x266603488209303 0x7524cdc0dd0231) (w 0x204059499d82fe 0x9b42a885b4933f 0x17be2f7864f0e22 0x193e1e9884f08c9))) (q (q (w 0x2ca388c985022d 0x4a40a6484f8492 0x1bc4ce4129829e 0x268621b8792930b) (w 0x248620883af1241 0x16de27d859d0b6d 0x127a433c86708cd 0x18b24d1c6c50da6)) (q (w 0x17442a449a58e3a 0xc561c08314934f 0xac615982b10add 0xace16e83db0629) (w 0xc5619c884d0d69 0x262156c2ad059d 0x8f416c40998462 0xf6e06783b8859f)))) (q (q (q (w 0x130a426c2a10b25 0x20d40a68149070a 0xd9425244c385ba 0x18c40e949a9894e) (w 0x247648e82d89357 0x126a38ec71d0d95 0x150a4d6c26f0aaa 0x75a4d7c54906c2)) (q (w 0xf6c2b749b180de 0x13e41a584f70fa6 0x224e1f4889287b7 0x2d24d9c40d0901) (w 0x175c2c949b58122 0x26e62b884d9136f 0x1b3a4ddc8fd0655 0x25ec4c549bd919e))) (q (q (w 0x256431c497b84aa 0xf724acc1f90316 0xf8a4dfc3b30882 0x27062bd80f7076a) (w 0x270e24c854d0b61 0xf0a4d2c9a50d39 0x12a24e2c81b1092 0x21641e849c785c6)) (q (w 0x15c02c82989393 0x27364b783269397 0xc9a4e7c51b0c15 0x123426449d1904e) (w 0xb741f4831893a7 0x275e2b6829693ab 0xf424ecc1a7096d 0xea418088391092)))))))) (q (q (q (q (q (q (q (w 0x1b3e38186ce93b7 0x12624eec31b0781 0x20d43a448a7914e 0x1b7241ac7a50f62) (w 0x258c1e246dd8de6 0x111424149df8752 0x109c24249e1872e 0x1a664d1869893c7)) (q (w 0x16e624f89bd0b71 0x268e0d380eb0531 0x165a368c6f30da1 0x1662379c57109aa) (w 0x8d24f2c5d709b2 0x3ac14b49e78122 0x27ae2b3827e93d3 0xf1420680d50b8a))) (q (q (w 0x6f414a49ed8782 0x16d4467870093df 0x233e2ce87018afe 0xf4c4f8c8250df9) (w 0xdaa4f9c3010afe 0xf3a4fac4fb05c6 0x27de1d4857f13e2 0xad24fcc4290b89)) (q (w 0xbc14249fb823e 0x47c09b49fd805a 0x15fc45b83c293ff 0x170a500c3a9116f) (w 0x1c7434e4a038a0a 0xba41e8849d0d3b 0x15fa38ec4890602 0x15ac14049f193e2)))) (q (q (q (w 0x17ae2f58006940b 0x123426985770999 0x87e10f84a8940f 0x532504c1c10531) (w 0x23c05a4a0b8122 0x283e0cf8280941b 0x12da508c2330529 0x15e44f74a138912)) (q (w 0x28562bc881693df 0xc9a4bfc97f0501 0xabc2b74a179312 0x199633386649433) (w 0x286e14982310299 0x4f250ec3a3016d 0x122425c4a1f8066 0x171a511c3011443))) (q (q (w 0x23841e74a258b36 0x41c008810291c3 0x41e02a82948207 0x1b6a513c31d0789) (w 0x123426346db8e06 0x27161d489c48e07 0x12a234cc6990781 0x1fea514c5c10ac6)) (q (w 0x88c0d24a2b85d2 0x14404c4a2d8066 0x28b60b68a2c8133 0x16a20e2c16f0389) (w 0x13d429345a989f2 0xc5e16e83168a4f 0xee2247c2e1091d 0xb6c17b43b985be))))) (q (q (q (q (w 0xbe616d82f885ef 0x7220e1c16f0385 0x5bc0e341c982de 0xc6616e8318838f) (w 0x6820d2c16d0349 0x15d44c941a182da 0x257616d895c9327 0x140a426c5751099)) (q (w 0x13ac280450389d6 0x6ae0b381aa8a03 0x94a0d6c1670359 0x5940c3425382d2) (w 0x1476276851c830f 0x622245c4ef0915 0x5940c5418982ca 0x25ee150897a8317))) (q (q (w 0x130a4b0c57912c1 0x13b44e744c382ba 0x179e2f38006939f 0x1a2efc5df000d) (w 0x17dc01540078bca 0x179631c81f88057 0x94a0fcc63b03f1 0x191c12945f78c8a)) (q (w 0x18ee32482528c73 0xce2129c64b04a5 0x19fc19c46458cfa 0x192634183388c8f) (w 0xce2325c6850671 0x1aa41fd43398d0e 0x122e364848a87f7 0x156233ec6f70ab1)))) (q (q (q (w 0x1c4c1fd45598df2 0x19f6389867c87f7 0x181230ac6c50c29 0x199c01546058cce) (w 0x179638585e48057 0x17f2322c70b0c89 0x1c3435645fd8e1a 0x177e38685de8ccf)) (q (w 0x191a0fcc70d03f1 0x1bec30e46478e1a 0x189e37d86268c3b 0x17da335c6fb0cd5) (w 0x1bb430f45f78df6 0x1e37680068c3f 0x1862324c6ed0c91 0x1ae433646198d72))) (q (q (w 0x19fe35c868c8cdb 0x179a341c6b90d61 0x1ae432545e78d72 0x188e32d86228c97) (w 0x1802315c65b0c55 0x196c12946018cb6 0x196e3e9801a84a7 0x6a1a1c3430035)) (q (w 0xb6c00d42df85be 0x1a163b5801a85b7 0x6a343c7d10035 0xb8400d42dd85ba) (w 0xcf619e801a85c3 0x6a1a4c3490035 0x1f3400d468d8f22 0x1ab63eb801a8d53)))))) (q (q (q (q (q (w 0x6a358c7c90035 0x1f3c00d46b98f6e 0x1b263e5801a8d8b 0x6a376c7a50035) (w 0x641a6401b8e62 0x1bde3b6834c8033 0xd32007c00f0699 0x1e0c37b4015802a)) (q (w 0x196e3c1865a869b 0x1a12247c173091d 0x1e04343468582c6 0xb860b982e08d0f) (w 0x1a32245c16b0915 0x1de4354468d8ec2 0x1ab63c586ac8d53 0x1ae2358c7710d61))) (q (q (w 0x1df436246b98ed2 0x1b263ba86c88d8b 0x6a376c7650dd9 0x2584149401b8e52) (w 0x1be60bf89ac8def 0x1bee2dd84fb0951 0x9aa385c88705b1 0x1c4e0bf870d913a)) (q (w 0x5f4394c2510a2d 0x692398c27104da 0x1dae140897f005e 0x1c4e450881f0e25) (w 0x3c00a80190fa9 0x15e4266476d900e 0x15023c1c1b70efb 0x9b23c8c507073a)))) (q (q (q (w 0x1eb23d2c5811136 0xc0c2f047b78602 0x1f261e783d30762 0x13223e5c1930501) (w 0xadc16c47cd836e 0x1f4601b827c8f9f 0x23b23e9ca2d0279 0xf1a3ebc3ad0756)) (q (w 0x221e08c827384e6 0x127231bc6370655 0x3542a9828502ea 0x217c40f83c70782) (w 0x227621783e69137 0x228442f88c704d9 0x178e32885e292c3 0x205a328c1a90a2d))) (q (q (w 0x8940d2497f81fa 0x159c13e827f006e 0x74a4d6c5c90b8a 0x172c33e4a2f834e) (w 0x28c62b385c68b97 0xb02519c56507c5 0x74a51ac5e50cb2 0x240251bc16702ca)) (q (w 0x24062d1844b0766 0x9641da80f501a5 0x1822069c0e5023a 0x11412cc0f1000e) (w 0x45c0eb80df01b2 0x18c451b86170232 0x28e62f987048c13 0x103c1e045898b12))))) (q (q (q (q (w 0x103c21984609477 0x125624a867c947b 0x28fe06a81750505 0x532520c5a50b89) (w 0x28fc0ec4a43811e 0x291647886110232 0x2da523c06f03b1 0xba41954a4980f6)) (q (w 0x290a526c06f1497 0x1fc05b4a4381f6 0x5ac24d877680ff 0x105c2334a4f82ca) (w 0x13c42d9880894a3 0x13c42d84a5389d6 0x295e414891894ab 0xa1414182550551))) (q (q (w 0x296e02281d494b3 0x18c430b805f022e 0x297e174890894bb 0x298632286e30a05) (w 0x298e275821106aa 0x298c532c3ab1271 0x297c233846106e2 0x1bfc42f87070d86)) (q (w 0x298252fc1570b0e 0x298e1088a6189d6 0x127a533c17503a9 0x19143444a69804e) (w 0x29b6108850294d7 0x29522fbc5f70c79 0x122433e4a5589d6 0x59c0b281d494df)))) (q (q (q (w 0x29ce16888ce94e3 0x242253ac20d0b75 0x270a53bc4fd05de 0x297a4e1c4fd06a2) (w 0x5d452c4a5f94e6 0x29e60ab846094e7 0x46253dc0470971 0x1c1253ec06501be)) (q (w 0x161424d8a7f8da2 0xde425a4a818912 0x29ea541c37506f3 0x185c3844a7b808a) (w 0x2a1e2c28117150b 0x29a2544c4890931 0xd6c24f4a698302 0x3642f04a8b86ae))) (q (q (w 0xd6c5314a8d8d02 0x964023832894c7 0x60408b81190176 0x73e22a8157039e) (w 0x2a2c24d84ef0c15 0x73c2c386ff103e 0xfcc21c8a63149e 0x207c384861714be)) (q (w 0x161c383892d0dfe 0x190437441cf8472 0x173a527c4eb14da 0x182a531c4f109da) (w 0x5942078a6d8716 0x1b0c23283530472 0x20f453181570e0e 0x24fa547c5870dfa))))))) (q (q (q (q (q (q (w 0x293c24d8a810a9a 0x20f453186ff103e 0x126a548c5870dfa 0xdcc2e7854d149e) (w 0x20f437f881f1522 0x2a461a985870dfa 0x2a44549c06f14e1 0x297c0e78465151e)) (q (w 0x1c1c36187090c62 0x73e11c81570b0e 0x161a547c35b0931 0x122453d4a91950a) (w 0x2a5e27d85c0952b 0x10e423283730b9d 0x13fc10685b29533 0x238e47185b29537))) (q (q (w 0x127a54ec03b05b5 0xe4c1954a9f8b5e 0x13fc47c8a9a9543 0x297c20b81ce91f3) (w 0x297451f8118839f 0x19da51fc61700be 0x29f43bb825901b2 0x1c2430b8a3f12b6)) (q (w 0x9543fd82cb0b0e 0xef437a4a5f8f7a 0x105c0ab8a5e877b 0x3041e14a5f839e) (w 0x62c52e4a9b81b2 0x18fc31e85e70c3a 0x1ddc3fa82611536 0x256c0ab861714fa)))) (q (q (q (w 0x217c0ab86170472 0x2a6e2c387090dfe 0x3c00c80150d51 0x29d61088a749547) (w 0x2a6a552c3510781 0x7620e7c1cf14be 0x191a52fc18100ca 0x29740d686251532)) (q (w 0x74c540849b0a9a 0x207c51a817b0432 0x1b0c37e883d0dfe 0x1c243188a370e0e) (w 0x103c20a84170b0e 0x44c05f86f494bb 0xefc1dd8a3f07ae 0xb0424c82550cb2))) (q (q (w 0x13c40fb84ef0f82 0x1bf41308a5d09d6 0x28dc37f881f0c2e 0x1c243188a5f056e) (w 0x199416c84170b0e 0xeee0e785870e12 0x44a52ec6150225 0x16240eb4a819522)) (q (w 0x161c51c81d89523 0x4642fa81d89473 0x2a9e49687069537 0x29ca554c54d1531) (w 0x29ce08c81d901aa 0xeea555c38b08c9 0x1f4c52c43bb82ae 0x2a760b68a9c8fa7))))) (q (q (q (q (w 0x29ca556c0fd0539 0x29ce0e586170c62 0x233a557c175093d 0xd544844ab1856e) (w 0x2340514ab386a2 0x13ac02287d6811b 0x242408b81d70782 0xe2c30b863110be)) (q (w 0x18dc38486ff1566 0x59444380df0b0e 0x73c03782e91472 0x181c07840a38776) (w 0x11452a8a370c7a 0x46405d863103ae 0x12621ddc617022e 0x1c12303c4eb09de))) (q (q (w 0x28de2c287058dba 0x2ca051c1570145 0x256255ac0930736 0x1940d381d30426) (w 0x95407e8a73053a 0x18c43de87530af6 0x1c2c2c382b70e12 0x1fd40e7826102ae)) (q (w 0x2072051c0a30eee 0x14020e7c35106aa 0x86440ec64b0dce 0x2ade378851c92b3) (w 0x2ae6040850d0455 0x27ea28bc2bd0a2d 0x11c12c4abb8b4a 0x29f41748327157b)))) (q (q (q (w 0x46405d8707125a 0x1c2430b806f022e 0x28c3ed876f0b0e 0x2afe11c863e8147) (w 0x1322560c2bd0c15 0x1ac2561c521037a 0x1f8400c800f002a 0x28e0ab80a2958b)) (q (w 0x239e23288e70655 0x182a563c259022d 0x10cc21c863705ce 0x8e4305806f071e) (w 0x10cc21c88050f0a 0x1bc17486369593 0x2b3615b88d09597 0x197c3308829148a))) (q (q (w 0x2b3c56082d8959f 0x2b240378acb071e 0x20143c284390866 0xeea560c7c504aa) (w 0xaf441482d100de 0x118441586c70d7a 0x1fe420b859d1582 0x3543e943bb8146)) (q (w 0xb2c0ad885f078a 0x29341f08673074e 0x8f439f83ef05d2 0x10343fc81cb08a6) (w 0x19943e78a729583 0x1f3c33d8a4c8f9f 0x1bc3fc84551582 0x119a539c75b085e)))))) (q (q (q (q (q (w 0x6a425c48e991d2 0xbec4a983c09583 0xba41f083df074e 0x1d6c07e8a7307de) (w 0xeec4068453085e 0x1f142bd806f0ff2 0x2a324a9c0a30fc6 0x185c51f811914fa)) (q (w 0xba453688e694e7 0x1e1411c8415081e 0x29b603787f9100a 0xb040bd8219093d) (w 0x1964522866105b2 0x103c17486450596 0x1b5423283530716 0x98453687cf0d8e))) (q (q (w 0x1bc3fc880d100a 0xbb455e42c184aa 0x46405d863711d2 0x11843638617022e) (w 0xeac1e0465980de 0xe3c532860a948b 0x217c11c86590716 0x118436386bd0f9e)) (q (w 0x1e143e289530582 0x1bc3fc83bb100a 0x108c3b640a38146 0x16942e342c18856) (w 0x196617683268777 0x81a3e7c97903a9 0x169426684c70466 0x17242e2850d0ac6)))) (q (q (q (w 0x299603d80b292a7 0x28a536c8a30ed9 0x35444340a382ae 0x29340ba84550bf2) (w 0x184c2f9898303aa 0xa5407581a7022e 0xba41508255102e 0x103c3054abd8ae6)) (q (w 0x29c40eb84610472 0x207c2f986bf0c0e 0x45c30786130c22 0x205c14a80eb034e) (w 0xe3c1c582a104aa 0x692308c2e911ce 0x2b26150897312f6 0x1842565c521099d))) (q (q (w 0x18463a98573157a 0x184455ec0fd1325 0x2b3e17183268c23 0x5ec15e84ff0b71) (w 0xeac47f8a3c8b73 0xe2c1c785b90c16 0x23fe20b859d0c6e 0x1f043b385d10f8e)) (q (w 0x19ec20a8a7295a3 0xf02569ca4d0c6e 0x1a6c36a8ad590b6 0x182c11c817b0c12) (w 0x2212304c455071e 0x182431b8ad3081a 0x182616584390866 0x1b5427d817b093d))))) (q (q (q (q (w 0x103c53985c90c16 0x28fc5634885881a 0x36406f86c70c2e 0x2216442888708c2) (w 0x13ec23089090d79 0x159c44f85c3081a 0x239c1c5838f110a 0x23fc3e382cb0c12)) (q (w 0x1f043b380a315a2 0x1bc30889690f7a 0x167441546098146 0x10e4219864a8c23) (w 0x10e42198680910b 0x28fe42f83c491cf 0x127251dc3ab1475 0x5940b58a7112f2))) (q (q (w 0x1a5c4c1895e94e7 0x2b462068636958f 0x2b4e2e882cb1145 0x75c2fac5f5022d) (w 0x25fe150897e95af 0x9f256cc41708c1 0x119256dc17102da 0x1332409c1191026)) (q (w 0x1f1a56ec3e70ad2 0xadc49d4adf882e 0x55c3044ae19136 0x2b8e12180b28c13) (w 0xb62482c90505b1 0x8cc0e1484b9096 0xa0a572c4cd098e 0x13dc2474ae78596)))) (q (q (q (w 0xa6e14d81d6891f 0x2ba623088610785 0xb7a3e8c7d104fd 0x21442e74aeb876a) (w 0x244059485188c2 0xba447f4aed8486 0x1f7c3b7806f02ae 0x165247fc6090fb6)) (q (w 0x23fc3f285d107d6 0x114c3dc85750542 0x2a82051c6090146 0xdd4232460980d6) (w 0x188c0c348ff8646 0x23fe1c588fe9543 0x2bbe17384fd0931 0x2bc619180610619))) (q (q (w 0xc92579c30d0645 0x2bc4195432585f6 0x2a0e541846495e3 0x2bd636988af0781) (w 0x2bde1b9836f0969 0x1c45064a839506 0x2be611d82d8941b 0x61a57dc1af0529)) (q (w 0x114c2ec4afd842e 0xbcc06f83c695ff 0x2c0e2a787009603 0xaca582c2bb0b65) (w 0x1b0c38342b380ae 0x5541c98464960f 0x2c2e07582929613 0x1702586c5d30b29))))))))) (q (q (q (q (q (q (q (q (w 0x10bc1e64b0f8baa 0x2c4e28285c09623 0x2c561748ae110f1 0x12aa504c5791411) (w 0x3c3464b1789f6 0x2c6e18088ea9633 0x118435d8825079d 0x2c7e27d8498963b)) (q (w 0xc5a590c5d10b29 0xed41f183e10702 0x1af44c04b238ae6 0x2c624c0c3c310be) (w 0x129258cc019002a 0x164a592c5090336 0x1a62593c57109b2 0x68c264469985d2))) (q (q (w 0x212449c4b29898e 0x12342524b2b901e 0x1e6418086a4965b 0x2cc626f8592965f) (w 0x2cce26a848d0945 0x2cd6048822d015d 0x2cde07980f90d19 0x264a59cc0e50d19)) (q (w 0x41e12a8575020e 0x151a59dc5d11661 0x71a59ec4fb0712 0x12345944b3f80aa) (w 0x29825a0c57109aa 0x3bc2f54b43842e 0x1a0419c87c901da 0x14144208b3a8f93)))) (q (q (q (w 0x61c30e8680968b 0x122417488a8968f 0x2d2e11681c69693 0x283a5a6c8a70789) (w 0x122424d4b4f81ce 0x2ce60738b3896a3 0xaf453aca7505b1 0x106c17883c696a7)) (q (w 0xf0a178c6470bbe 0x15fa1fbc3f307ee 0x38443f4b5594fe 0x2d5e246856e90ff) (w 0x44a52eca5d0ca9 0x29fc24c427384e6 0xe8c2404a7f8b02 0x2a9c1934b598baa))) (q (q (w 0x167437a4b5b8b06 0x27c64f883d096bb 0x12d25afc2250341 0x174c4654a37946e) (w 0x2d8e13a86d496c3 0x2d961f0838107c5 0x2d9e37a864d04d9 0x1642437c3e910dd)) (q (w 0x1c644684b698ae2 0x1b7c496895e96d7 0x15c426c859096db 0x2dc626a8b6896df) (w 0xf825b9c06f1399 0x11fa5bac3dd00ae 0xc441ef4b77884e 0x175c2c84b7981f6))))) (q (q (q (q (w 0x12925bdc57307d2 0xbdc2534b7d8a0a 0x2e060ae847e96ff 0x2d825c1c2770949) (w 0x1ac08b4b858ab6 0x2e2618883e6970f 0x15025c5c1270b89 0x110445f4b8d845e)) (q (w 0x2e3e210840a917f 0x165a5c8c3b316e9 0xaec1354b9389ba 0x2e5e0ab8464972b) (w 0x2da5ccc437101d 0x22425cdc3a10106 0x1ec0994b9d8596 0x2e860ba84aa973f))) (q (q (w 0xf825d1c5230a85 0x2d7c2514ba58766 0x17544484b5f894e 0x2ea62bd829c974f) (w 0x2a5e24c840d152d 0xc5a5d5c2670cf9 0x6dc14c4bad80b2 0x1e0c2b58298975f)) (q (w 0x2ece217847c9763 0x171a5dac4d90a29 0x88c0d04bb7881a 0x2eee33f86289773) (w 0x23ea5dec29f04fd 0x2baa5dfc29f032a 0x15dc1ef83e10626 0x109c041813495d7)))) (q (q (q (w 0x2f0e2bc82949783 0xc9a4f8c3a913e1 0x2f165118301039a 0x2f1e1ad83f30671) (w 0x20b2486c5791219 0x682416c4170b3a 0x128c1108bc98076 0x158c5e6c4a51797)) (q (w 0x174428288910b82 0x2f460d584b8979f 0x21425e9c48d0f05 0xeea5eac4170b3a) (w 0x17aa1ddc207058a 0x24ea5ebc0db01c6 0xecc45f4bd9882e 0x1ca413648bf883e))) (q (q (w 0x2f6e15f85b48e53 0x2e525e9c4d717a5 0x1c725cac16502d2 0x3e43a1471d8752) (w 0x39c3424bdd8d0a 0x30c3a180f917bf 0x1bc1748a7297c3 0x137426a875f0eee)) (q (w 0xc044e484b894e7 0x1dbc1d48a730ef6 0x59c2eb884d1126 0x29c24e4c2a102d6) (w 0x1dcc0ab806f0bea 0xa522fac0eb1392 0x2726150857504aa 0x1a14445848f0bb9)))))) (q (q (q (q (q (w 0x272402a81af036e 0x17d43af8bbf0326 0x17e413f857502c6 0x177612a82a117c2) (w 0x17d63bf816311dd 0x12e22eec5dd1325 0x59e0b581670602 0x1d7a445c40d119d)) (q (w 0x1c243188a9309c2 0x29c6174849c9393 0x1bfc40f89c90eee 0x1e140b581650afe) (w 0x225607f88949393 0x2a4a4e4c5dd1391 0x59453845898b12 0x2f863bb8a7382d6))) (q (q (w 0x1c162c08705096d 0x2a162c18a850231 0xa640da80e517bd 0x7c25f1c29f04aa) (w 0x2f745f2c193005a 0xa5402a8bde97bb 0xa7c12a8be30186 0x30c1488bdc97bf)) (q (w 0xa465ef829f1392 0xa7c12a85f504f9 0x2726148829f115a 0xad40da80c50d09) (w 0x63445682070526 0xa444e4803704f6 0x1dfc0b18bdf0ab6 0x1a12062c29f04aa)))) (q (q (q (w 0x6bc14980f301f2 0x9fc14081930bea 0x1d0c062829f04aa 0x58e0de89d2818b) (w 0x1e1213dc871079d 0x3143af85dd0b12 0xa460348118818b 0x26522c4c19f05ed)) (q (w 0xd6419145dd8336 0x1a161b282f68beb 0x2a4a3a1c2fb1139 0x10dc2e7477f8be6) (w 0x3143b348718b3a 0x22761c98466818b 0xa1a0d9c1b31595 0x274e26489c98706))) (q (q (w 0x2a4e0628b950ec5 0x165a45cc8b914e5 0x245a539c5750546 0x2d7406287630c9a) (w 0x5ae1d4816b02d2 0x3143b1887b122d 0x5940b4888e90f7 0x1e120b2c0c50ec6)) (q (w 0x22e40b3416990f6 0x1374271877b0eee 0x59e2ba82a30b26 0x1d7c48b877f0ca5) (w 0x1d8c0b4876702ce 0x245c3b14167818a 0xfac5394777818a 0x5ac2e887888ef7))))) (q (q (q (q (w 0x12120b3c16902ce 0x168433e416986fa 0x1dfe21b8a7882d7 0x2a641b7854f11b1) (w 0x58e2bc816290f7 0x16d438c82751525 0x1e2415d84170b3a 0x1dcc06287630ba2)) (q (w 0x59c3b784e516f6 0x164c1518766911f 0x1dbc2b984e5111e 0x55c33b476782ce) (w 0x1dbc1f4877301c2 0x223e062876302ce 0x223c2c884df17c1 0x194c32a86d10c2a))) (q (q (w 0x1d7c0b3876f0ae6 0x3143b189170ece 0xaec20b8b6a82cf 0x1ddc3c4877304ea) (w 0x1d8c0b385d10bae 0x5943c24167818a 0xec17b416582ce 0x1294251842b02cf)) (q (w 0x1d7e50185630b92 0x1d9e285839d0a95 0x5923b7c4fb0a81 0x316062876301c2) (w 0x2ca2083c2a1020d 0x15cc43741658ae2 0x1dce2b88b568ec7 0x22523bbc5d11689)))) (q (q (q (w 0x5845e047858af6 0x21be2758bc68f13 0x29da0d9c4db0365 0x44591488f8836) (w 0x22e610588f8912b 0x132e265855d099d 0x2f3a267c3531565 0xd4c4e148f989be)) (q (w 0x73e20d81ce922f 0x270e20784150671 0x2e72481c4891205 0x2eac1e24a778852) (w 0x16144b086fe94f3 0x2ace0c2826e9527 0xba44ddc9bb0781 0x17c0ea4acb8752))) (q (q (w 0xa8c2c94b238352 0x9242a54b298aea 0x22941384b458a1a 0x103415b83c3114b) (w 0x4925abc5c10b86 0x4ec09e800b02ba 0x227a5aeca2d034a 0x14525b5c5a30846)) (q (w 0x14143af4b9589ca 0x123c2b7475f8ba2 0x2e765e2849c891f 0x1a5c36b89830da2) (w 0x12241d489390d22 0x225e15088969783 0x12945e3c36302cd 0x2f3e28287770946))))))) (q (q (q (q (q (q (w 0x24e41e28bd71385 0x3b41e84bdd818a 0x2f861808bdf8762 0xca424d82371679) (w 0x17cc4c186d103b2 0x2cf62728b288be7 0x2d8e1378b630939 0x206a5f1c3ed08fd)) (q (w 0x2fa60898be79066 0x12245f5c3010969 0x2a8e3fb8aa297db 0x2fbe28682c90b91) (w 0xf3a5f8c0410355 0x2c1c2334bf381da 0xc1c4764b078afe 0x31440d83cd01da))) (q (q (w 0x2fd618083d091db 0x217c20d893d0781 0x9c28b4bf79052 0x217c1e183c10b6a) (w 0x62a28bc0c51052 0x85c2814bf98416 0x140e2a9849d0932 0x171a0b4c16908fd)) (q (w 0x109c2404bfb8852 0x207c37c4bfd873a 0x2ef612a8bbc8df3 0x2be25ffc2bd0b69) (w 0x1641ef4af982a6 0x3d45754c0180aa 0x300e00b800b088e 0x30162d0843b0b9d)))) (q (q (q (w 0x31421d843d0c15 0x160c4bb8706980f 0xe7c1cc800e92ef 0x11941a984609813) (w 0x20ee2b9883a9817 0x24fa606c9090dfd 0x3144e7493f818a 0x1cc60628730939f)) (q (w 0xf5a328c0c50ca1 0x31400343d7818a 0x177e06285de800f 0x17aa3ebc0c50fad) (w 0x3142f045eb818a 0x179e06285e68bc3 0x190231fc0c50c7d 0x31431e4641818a))) (q (q (w 0x179606285e48c7b 0x9620fcc0c503f1 0x3143054259818a 0x17de06285f68c17) (w 0x28d255fc0c5157d 0x3145464a35818a 0x293e0628a4e951b 0x1f22178c0c505e1)) (q (w 0x31439447c9818a 0x3160628bd68e53 0x29ca5ebc38b0c15 0x15c43df4c0f89c6) (w 0x2cf2608ca730b2e 0x179c31f4c138ba2 0x6dc26b84c8982b 0x149c2a24c17891a))))) (q (q (q (q (w 0xcc092813a9833 0x6aa092c00b006e 0x2c320d5c63d0c4e 0x103c5744b0d87d2) (w 0x543644c1b8862 0x30763f68019001e 0xc8a60fc5eb0671 0xf82610c38b05fa)) (q (w 0x308e1da857b01ee 0x4fe09d813f0279 0x30960f9802f03d9 0x4f2613c5670b81) (w 0x782114c229044e 0x273424c41e182de 0x30a60ce84aa939b 0x30ae21e82fd0799))) (q (q (w 0x1332616c29f12e5 0x30be2bb81b90626 0x30c621a84310d01 0xa4c14b81af1225) (w 0x307a489c2a30aea 0x15e45d74c3385ca 0x2c862ba8b20975f 0xf1261ac2f70951)) (q (w 0x13e42e14c378fae 0x59c2524c3989e6 0x13dc27983410946 0x305e2bc8c169877) (w 0x1f3261ec4ab0fed 0x5fc0ec47cd8af2 0x132402c84c6987f 0x196a620c4f709ea)))) (q (q (q (w 0x1f4413f856f0192 0x1c22621c4f709f2 0x15843e849ab9356 0x30e661c880a988b) (w 0x7641958175138d 0x1c243838631125a 0x271e27b84f30b0a 0x452623c0fd0eb1)) (q (w 0x185c08a4c4981c2 0xa5459f82969897 0x31366238292967f 0xba45e04c4f8f86) (w 0x314e0378a9098a3 0x13240d381b70f3a 0x315627b84f50af2 0x26c262bc9b10f39))) (q (q (w 0x39c32d4c59834e 0x317601c82f698b7 0x317e27984f90b81 0x31862528bc90945) (w 0x318e27b84f303fe 0x1502632c5c71015 0x319e3f685d70746 0x13dc27984f502ca)) (q (w 0x13e41d3856e98d3 0x8dc62a4c6b89ee 0x7fc1268c69100e 0x13241018c410386) (w 0x1f0a620c4f509ee 0x532620cc410af2 0x30f262ac05700a6 0x30f627982e305d2)))))) (q (q (q (q (q (w 0x31a6241815f0eb1 0x202a636c2e912bd 0x24b46364c6f8596 0x1e7417d85870e0e) (w 0x136440384d30fee 0x69c6294c719882 0x13dc27a8c7109a2 0x1364403879d046e)) (q (w 0x30e2620c5791882 0x1f0a61cc2b70576 0x314e26d8c419882 0x1f0c27b84f50f99) (w 0x31066298c410f9b 0xf82629c3e9050d 0x92c39e4c71917a 0x8dc639c2d902a6))) (q (q (w 0x1fb4206877e98eb 0xaec4058bfb0b8e 0x2fee15b84f309f2 0x35463bc0eb1501) (w 0x1ec414f827f0526 0x31d415b82d317f6 0x1b0c3e1857b0fc2 0x158438487070cca)) (q (w 0x9a41e34c758b06 0x1ffc1698a8298f3 0x13a43054c7b9882 0x17943554c7d8756) (w 0xd6c63e8c7b083a 0x9a41e283c70756 0x217c274849d0932 0x1bf436b86ff103e)))) (q (q (q (w 0x12242c187070d86 0xaec15c8c410ffe 0x30ec3fb82e918f7 0xf9c047831698fb) (w 0x5340a9856d0e7a 0x1d6407e8447053a 0x5440ab87ed0f86 0x8dc1a38c7d05b2)) (q (w 0x160c384866518ea 0x2fec6394c7d9882 0x1b0c3848665046e 0x31f43f085830e0e) (w 0x31ce0c9865a97f7 0x31ac63ec0eb17e9 0x1ffc14f82550532 0x61a63fc7e11882))) (q (q (w 0x31fc3e14c81804a 0x15fc37e882518ea 0x126a63fcbfb0f62 0x7c2641c2130432) (w 0xa7c12a878518e6 0xa7c12a829901ee 0x2fec3d88c750f86 0x311c14c4c7398fe)) (q (w 0x31cc0f487c304aa 0x31d45fd87b118fe 0x9541ed829883d3 0x175c59443db8aea) (w 0x1f0c0f4880717f7 0xa8c62683ea988f 0x311c0f488070f86 0x313615c8640988f))))) (q (q (q (q (w 0x1f0a639cc5f1015 0x201c6238c7594e6 0x94432841e983d2 0x23c41358a5f03a6) (w 0x197c33084ff1142 0xaec0bf82d91252 0x202c3fb81570b3a 0x175c2e88c630fda)) (q (w 0x31043ff823709d2 0xa842c887b10f3a 0x15d42cb87c30aea 0x239a478c1e90f86) (w 0x29ec06b89298bc2 0x4644cd846505ce 0x1854361849d022e 0x18b431a881f0dae))) (q (q (w 0x12240bf81d90c5e 0x318c0ab806f0fee 0x8dc27482a10f62 0x1f0c3ce8c410ffe) (w 0x15041c483a30fda 0x93427984f50b1a 0x2c6a623c20303fe 0x1c4c3394b1b886e)) (q (w 0x293417487b10576 0x14543fb80a31016 0x2c6c3f085731876 0x1bc62087ff02ae) (w 0x105c4a787b098c7 0x30ec642c0a318ff 0x32261e483ea990f 0x15042e8880b190e)))) (q (q (q (w 0x13cc27a8c630712 0x23c43ce8453188e 0x13cc27a8c6703d2 0x80c0ff81e9049a) (w 0x191c2098bfe91e3 0x73c1ca868b03f2 0x30f4193832b05fe 0x13a403781d902ea)) (q (w 0x1c24318859d046e 0x24b437f882910be 0x31043ff85810e0e 0xe8c2a085d51016) (w 0x201c3f684f509e6 0x7fc126809b11e2 0x26e0f4879d0406 0x962623c2bd0c15))) (q (q (w 0x4640d480bb004a 0x1bc0eb81d9022e 0xba44814c6382ae 0x185c1e48c629207) (w 0x1e742c387090c62 0x201c0f48c410ffe 0x318e11b809b11e2 0x4640ec80250f91)) (q (w 0x146c0ab806f1816 0x203c2a783af0b9e 0x1b0c63187e1086e 0x185c3188825107a) (w 0x161c38486fd0e0e 0x13a447888070136 0x1e7462087ff046e 0x3ac14e409b83d2)))))))) (q (q (q (q (q (q (q (w 0x103420b8c7283d3 0x167c20985b091e3 0x319e34e890298c7 0xf6c1d487b1079a) (w 0x1f22639c7e10602 0xebc17682e70a36 0x1b5c1e6849d17da 0x18bc31686a3103e)) (q (w 0x1bc0bf81d90be6 0x13a427a82a10f62 0x122429d879d046e 0x26c18084df0fee) (w 0x31a22f9cc410ffe 0x163c3e185f3085e 0x7fc29e853b049a 0x2f02634c09b0406))) (q (q (w 0x1d64174815f1366 0x1f0c1e48c73085e 0x14ec126879d18d2 0x7fc26f87f70a7a) (w 0x31043ff809b0406 0x31a640f89029367 0x9543d88c670cf1 0x1ffc18087c30532)) (q (w 0x55c4ad4c679882 0x3ac1e986a70c2e 0x1ffc180843718ce 0x15d426f87f71882) (w 0x26c4d987ed0f86 0x10dc3e185f30f3a 0x18ba2f9c9b30fda 0x26ce0bf81d918d2)))) (q (q (q (w 0x1bc3d880e1110d 0x1fdc17481570146 0x1e74634c8f118cf 0x17cc04d84df0a76) (w 0x1ffc11b89b298e7 0x1bc26f87f71882 0x321e04d879d1367 0x1654645c2a10f85)) (q (w 0x1fb41f48c870f62 0x17cc3f0857318e6 0x313a2cac09b0a76 0x13942ca45f383d6) (w 0x22f41f345958136 0x158413e48bd81fa 0x321e12a82aa98e7 0x313c3ac80fd053a))) (q (q (w 0x17cc3e1857b0b2a 0x92c27345f38136 0xb640a9873d169e 0x199432d8c45056e) (w 0x1d6438480f901e6 0x26c62082370b0e 0x31161498595100e 0x161c37e882517e9)) (q (w 0xa4c0758c4518d6 0x16544038c410ffe 0xa72622c5f30fc2 0x31043ff8c6b18fa) (w 0x1f842c386fd104a 0x313e2ca88070be6 0x14f429d83ed0905 0x17cc3ac815f0136))))) (q (q (q (q (w 0x165410181ff049a 0x31ae217880e8a7b 0x209462087ff0a7a 0x17cc3f085870dfa) (w 0x1f841d48595100e 0x246c32d453d8be6 0x47404780a9056e 0x5240a6870b081a)) (q (w 0x1fb422781570efe 0x313c146853d02b6 0x161c3ac87070d86 0x7fc62281eb049a) (w 0x8dc1a583470406 0x1f842ca88070136 0xea463e40a98be6 0x1cf412582ab0526))) (q (q (w 0x8dc61c82d902a6 0x1bf441287090cca 0x31043ff87b10b02 0x165440385f30fc2) (w 0x1f0c054809b0a76 0x173405d89f28153 0x73403184bb0bc2 0x12a41718301064e)) (q (w 0x5fc0bb87f70c7a 0x9ac136817502fa 0x1f0c12a87b11872 0x1c1c13a86d7125a) (w 0x14ec2c387090dfa 0x13dc27984e90f3a 0x201c62087ff0136 0x93c2f987e10b2a)))) (q (q (q (w 0x54c38541cd8152 0x734125873d046e 0x1f0a0e6c595100e 0x73461c87b104aa) (w 0x26e04d80a90a76 0x202c21485d50b91 0x13cc38582b70576 0x31dc40b40a9846e)) (q (w 0xa143e18c7301aa 0x1c2c05482b70f62 0x54c0ed81df046e 0x2a604d824b0e7a) (w 0x8dc04d81a718ad 0x2a42c387090c62 0x5d461a40a98fda 0x1e740e381d30012))) (q (q (w 0x13cc1a0820303c6 0x26c0d3823709ee 0x31042c287090c62 0x31ec3fb41cd9876) (w 0x55c38541eb839a 0x2a411b82e903d6 0x30f20f5c1cd0fee 0xd0604d81e303b6)) (q (w 0x24d4206841718c9 0x13cc27c828501aa 0x1fdc2c386ff10be 0x7ac3d880a9039a) (w 0xd1e04d81db03be 0xadc1a08bd918dd 0x2a42c386ff068e 0x11820f5c1eb0f62)))))) (q (q (q (q (q (w 0x55c32089c30b9a 0x7ac3ce81d302f6 0x1c24318823709d2 0x284c1bb87070d86) (w 0x161c37e86d71442 0x1ffc0e687f70152 0x2a604d81a71882 0x17e42b780c918b5)) (q (w 0x13e40e4857504aa 0x76c62084f70406 0x32604d80a9100e 0x26c06481b50f85) (w 0x201c59487c28193 0x72604d81e30152 0x253c0e6cc131015 0x2a440380c90f62))) (q (q (w 0x76c20b81cc83b7 0x201c1f487ed0f86 0x55c4c041cd8152 0xea406487b101c2) (w 0x202a064c1cd0fc2 0x201c06484170ba2 0x1fb2064c1c90152 0x201c06481cd8bae)) (q (w 0x201a064c1c90152 0x26c0f180a918ea 0x26cc40340c98192 0x726064879d0152) (w 0x55c4788c3d10e9 0x15041c483a30fda 0x68412684f309ea 0x80c0e3800904c2)))) (q (q (q (w 0x7fc0648c410136 0x202a0e4c0e10392 0x17443f681db9292 0x2a440381c90bae) (w 0x1ec408381c48393 0x71c05488070392 0x310404d82030192 0x13cc27a85430137)) (q (w 0x18a2064c5d10153 0x310a0e2cbd10bce 0xadc3e18255020e 0x119c35e882911a2) (w 0x55c20b85450712 0x202c04d84f309ea 0x72605481cd0192 0x202c05489490399))) (q (q (w 0x7260e487b10192 0x322c0e485750f85 0x734064880b18fe 0x5d413840a98152) (w 0x203c2a98bea8193 0x21c439086a10db6 0x3844b041c9886e 0x2a4272879c839b)) (q (w 0x1afc472892e83c7 0xe2421b8b9703c6 0x26c27984f50a8e 0x13643ff87e10602) (w 0xf6c3d841eb8152 0x207c0eb8903034e 0xc8c33d86730c62 0x1b411e87c305d2))))) (q (q (q (q (w 0x7ac3f683a30e7a 0x1ffc0f187e10602 0x2a426f87f709b2 0x13cc27a85470712) (w 0xf2463441eb8136 0x2a426f81eb03c6 0x80c44987ec8407 0x2b243d841eb83d6)) (q (w 0x72c0ff82b70576 0x202c05484df03c6 0x12720ffc1eb0ba2 0x17840c082ed16e6) (w 0x3b441584110d02 0x55c410882f01de 0x1f0c0ff84e900de 0xc0421b81c90a36))) (q (q (w 0x13643ff848903c6 0x202c2ce85d70fda 0x137c3fb81eb0ba2 0x32140f141c98152) (w 0x174440585d70fda 0x72405484df03d6 0x69609281a48393 0x16c40f1c9411271)) (q (w 0x7fe36d8bea83d7 0x319a101c17f04d5 0x13cc27c85c1081a 0x76c0e480a90b16) (w 0x55c58d80a30f62 0x162c27a85470712 0x1bc04d84f30392 0x1e7426c87ff09be)))) (q (q (q (w 0x7620edc0a909ca 0x5fc1a0c2d911aa 0x1f0c15087b11872 0xe8c39e823d02a6) (w 0x1fdc03781db0fda 0x139426f85470f3a 0x162c04d84f309ea 0xc5a054c0a90392)) (q (w 0xba41e241c980a6 0xd1e1ef87e083b7 0x19f21a5c4171629 0x35c12881150182) (w 0xf6e19582ed0bc2 0x113e24e8afd0931 0x14ee21c851b0b9d 0x14f605485ab15fd))) (q (q (w 0xca417d8301068d 0xd1c3e687fe868f 0x1ac0a9811701d6 0x11bc23c83a30e7a) (w 0x13cc27a85450712 0x2a541ed43478136 0x190c11f806b022e 0x13a416c863d03f2)) (q (w 0x1b5c38486170cca 0x1224383892d0dfa 0x20a415d85b309fe 0x2a440385830dfe) (w 0xba44b0423f8b3a 0x1bfc15d83db81c2 0x2a4403846f8b06 0xbfc27f8b4688f3))))))) (q (q (q (q (q (q (w 0x104c1918499093a 0x1f0c14f82e915c2 0x24b42748a4b00ce 0x122457781cb0e0e) (w 0x201c2c186ff103e 0x307a2cac7b10152 0x18840c345f38876 0x12742f384ff0c87)) (q (w 0x2a5417480df0932 0x185c08b81190176 0x1b5c37f881f0e12 0x2a440385830dfa) (w 0x2f4232dc7f70912 0x18418f83951776 0x1bfc40f8aef00d6 0x1bf436b848915ee))) (q (q (w 0x196c05488070b06 0x104c522465b8fee 0xf323acc2e90db7 0x1dfe18083af0876) (w 0xe5434587590c8d 0x165457b865b02a6 0x1fdc2448aef08f2 0xd1c26d84e10ffe)) (q (w 0x1c2430b84e90396 0x1b5c37f881f10be 0x160c383892d0dfa 0xd1e05488070fda) (w 0x12401280bb1829 0x76408b8119057a 0x8f40a982d91362 0xe241d1892f0e7a)))) (q (q (q (w 0x18c430b866509d2 0x160c383892d0e12 0x11e603780a9100e 0x196e28085e50dc5) (w 0x16cc16c835b0422 0x20a42ce84e9119e 0x160c38486650dfe 0x7623e1c0a9100e)) (q (w 0x1ec452c817505a2 0x3543e182b70576 0x1c2431886170232 0x1bc05488070b06) (w 0x9623e1c4910f3a 0xb544e348d584a2 0x23c603780a9100e 0xe5434586db0c8d))) (q (q (w 0x240e274831b05fe 0x5d448dc2d503b1 0x240c19382e30952 0x18c427b84f3039e) (w 0x1bfc414885f0e12 0x201c2c18707125a 0x1f0c0a988f10152 0x1bc05484ad09ce)) (q (w 0x1fb43ce84790a8a 0x139e27984f50136 0x26c23e1c5e7157d 0x134433681a7157e) (w 0x13d41e48577061a 0xbec3ff84f709d2 0x5ec11c81d889ef 0x24fc1e587e08cdb))))) (q (q (q (q (w 0x13a4023836f09ee 0x167408b8a4d18da 0x24b437e883d0c2e 0x134c3fb866d0e0e) (w 0x26c23c85450ffe 0x18c403784f309ea 0x2a440385830e12 0x1c1c4968a4c89ef)) (q (w 0x1fdc05488070b06 0x26c2a287ff09a6 0x1fb423c84f309ea 0x23c653583948fc3) (w 0xba43ac895f06de 0x54c3f0891709d2 0x1ffc26987f709ee 0x1e7423c854509ce))) (q (q (w 0x207c414892d068e 0x160c37f870710be 0x13cc27a853d0fda 0xd1e05488070136) (w 0x122454a83cb17a1 0x604179849c89cf 0x6a41858a2089ef 0x1f8621e83388a7b)) (q (w 0x54c3f683a30e79 0x11e42a3490382ae 0x11e604d84f309ea 0x104420c83750d01) (w 0x11e43f6846708ca 0x11c05d80270bc2 0x1bc19581170232 0x185c49686c3125e)))) (q (q (q (w 0x13a42c387090e0e 0x240c1c480a9100e 0x26c27984f50a8e 0xe2411f859488f3) (w 0x1fdc26d87ff1206 0x151c23c879d09c2 0x13cc27a809b0a86 0xe3c494423f868e)) (q (w 0x5d458384611646 0xb2c2e38a59081a 0x13e453e80e10f62 0x1b0c31884f309d2) (w 0x46405d80d50e0e 0x161c3848617022e 0x1fb40ab879d00de 0x201c11f880b0baa))) (q (q (w 0xd5c23343478152 0x267223cc38f0656 0x29a43d885e1008a 0x10dc4738a610146) (w 0x1bc27484330872 0x182a27cc7f70176 0x11941c5893f0b42 0x134c3fb866d09f2)) (q (w 0x18c427483470ffe 0x1bf441e86ff103e 0x1c2430b8119022e 0x1c1c49686c308f2) (w 0x201c3ce806f0b0e 0x17543f681570152 0x24a21a3c23f1016 0xcac2328047004e)))))) (q (q (q (q (q (w 0xd1c2a28389125e 0x45c08c80bb08f2 0x1c1c30b892d0d86 0x55c03785870e12) (w 0x13a427a85d50fda 0x2a4403809b09e6 0xd1e3ce823f1016 0x76410982691469)) (q (w 0x185c31882d90232 0x13a42c387090cca 0x1bc11e80a9100e 0x1e7411f83a30e7a) (w 0x13d41a385471206 0x317a27cc09b09e6 0x1c1c3618467081a 0x240c27c87ed0b0e))) (q (q (w 0x13d41a385470712 0x2a4403809b09e6 0x12721a3c23f1016 0x2ec2f082ed004a) (w 0x122408b8119152a 0xba406c83c485db 0x1842f084e90fae 0x13a447382ed00ce)) (q (w 0xb9c547846689f3 0xc7c5e842e7871e 0x1a0431482ed00c2 0x13e42328a3d0c96) (w 0x13a42448a8305ce 0x217c384861702ae 0x1bf436b86ff103e 0x201c2c387070d86)))) (q (q (q (w 0x138461d42ed8152 0x136c3e644e98fee 0x72c27482ed0ffe 0x13a640585d50fda) (w 0xe8c39e806b1495 0xbb43f644f98712 0x1614383892d09f2 0x136c27087ff0fee)) (q (w 0x72c27485430a8e 0x13cc27a823f068e 0x26e05488070136 0xcaa054c0e11525) (w 0xbb61a9823f80de 0xd1e21984390c15 0x13a62cf83f30b61 0x13ce07680ef0bd5))) (q (q (w 0x178227ac2b70b91 0x15c143401f803e 0x1924357841c89f3 0x1652357c43d0b2b) (w 0xc5c1f3473d86ae 0x1ec620a84668f3b 0x1f361b883750645 0x1cc23f6c3a917ed)) (q (w 0x29823fbc27102ee 0xc417b47ff947a 0x24e4174885a900f 0x216e02981469017) (w 0x452481c0e30bc1 0x75a4c0c05f01de 0x169c15a499d8092 0x23bc1038019023a))))) (q (q (q (w 0x23c04880930d1a 0x26ce04d876104aa 0x7642f382130c7d 0x42408580ef0e16) (w 0x17ac18583d0938f 0xfc4f849f389e6 0x18c40d4830b03ae 0x1262510c5850e12)) (q (w 0x1a0417783c110de 0x206c1e8837507f2 0x1c2431883a9138e 0x209437f881f10be) (w 0x36406f85850dfa 0x178431d86f509e2 0x20941d489f30bce 0x36406f85850dfa))) (w 0x1fcc4891442 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(15,1787940598146211846),(21,130868728892618215167950853),(63,62871706577752443080212613),(70,5517483923390292974702977630666758),(76,113260906021007),(77,235),(81,1026920227353051177),(84,66525017374773),(94,18924920853),(98,224853684822022),(100,1387199398966370324),(105,118209647992979),(129,117659959279767),(131,136901480063111),(145,1126021967399051411),(146,66498963705999737574637701),(148,999920623982657678),(159,8228238752157246062732),(177,8781695141208258961583),(178,9187550532977523703905),(179,13691822245),(180,9445746396616225054880),(181,1878054926790836274),(195,10773132750418941878276),(196,10773348923201055662084),(197,10773348927599370608644),(208,810742502202318980),(209,1121523314164293729),(210,4624934149143260406514033687306398),(213,477405752441757702),(214,161635054706694),(217,1108012515215138985),(225,819750800968704134),(226,886396201584064465941450244100),(227,1035923583082487942),(228,126457663250575),(230,229252738285621),(231,1711554783766782029),(237,186923755388948),(240,8634116660276118233255),(241,209463743840338),(244,1107986125593821207),(245,4612235516962333753426),(252,26374651948),(255,1896075923175522391),(257,11363649245956354228265),(270,414376247842471944),(271,8449626707038779580580),(276,1067474069577007252),(287,180325276221481),(297,224853617958930),(300,387322213545590788),(313,414368551261093908),(314,3547445),(317,14094852763866106617878),(323,117661570228358),(328,1261030437799755793),(329,101167352037526),(333,1589797059492626440),(342,1135011022027194523),(344,1108009767241474203),(345,14966907031),(352,1139547059999326328),(354,1139539361270186146),(359,1441184868859117585),(365,887298196832829572),(366,896305396087570564),(367,950348591616016516),(368,124804368744580),(371,107607384908447333017559072),(374,1477231810236153897),(376,7971828811244663513265838053539846),(379,13691822212),(380,15302434948),(394,1580821749363753036),(395,126457663250566),(396,126458200121478),(402,1477290084553752584),(412,1837526928123871308),(414,923326993851793540),(416,2213825484169664528392),(417,932334193106534532),(419,477434893191184428),(420,986377388634980484),(421,6789217039385266790497),(422,119860593524899),(444,13208332681420103868486),(475,86871217586308),(476,119861130453138),(477,76473266007791356970631330),(478,15237560097920940130325),(490,154486887186452),(491,213856219611140),(493,229254952878133),(495,999917878962077846),(498,1067452076055625780),(507,186923352809492),(508,299612623073551247874271289365),(509,126035018123768025208995866),(551,881501563282706316697627066372),(567,68727597735989),(572,12987985061900783452168),(581,224307217989731),(583,9224480048822248685746),(586,126035018155287723565793317),(609,8634089648575770517654),(613,1071984270166769830),(615,229254953050189),(627,886453927976558147051287019543),(628,1711436585126060123),(633,224855966539780),(634,1153060608667254845),(635,1603336999258103813),(636,117661570228375),(640,1639370194458083372),(641,110025384225213620800815172),(650,1139547611433074872),(651,1032479776197353092556248989702),(654,201218077802574),(659,131407076245678),(667,228703787860036),(669,1720442134777831503),(670,13208332683068834127879),(684,1927607717301207090),(708,1031436478075805861),(714,37480611550193828399530060),(724,138555311210682),(731,1711498158918041660),(732,37783433323425291303231529),(741,1878062074086178866),(749,162730472685604),(750,9335097462319832539309),(751,216055242866692),(752,218254266122244),(753,563000534983155732),(754,26106216492),(755,222652312633348),(756,3318039),(757,224851335888900),(758,7748447747163028619411),(759,15385147558008749203476),(760,1711498158918287452),(761,262472003526801257100560351236),(762,1477240606530576454),(763,477410151226507282),(764,1121496924677243028),(765,188574432346206),(766,3219725),(768,3350797),(770,3547409),(771,195720251220036),(772,180326417072145),(773,477431043759636524),(776,4612122919274463854624),(778,3514649),(779,3547417),(780,3318043),(782,3252517),(783,3285285),(785,3350821),(787,3252519),(789,3350823),(792,3547433),(793,1265559329550417942),(795,3579082725450399875080),(796,219905815633938),(797,222104838889490),(798,26575978540),(799,27112849452),(800,27448393772),(801,14905203422929881440260),(802,1751958535203831884),(803,1769972933713313868),(804,1806001730732277836),(805,1824016129241759820),(807,29319919505397767626555414),(808,32040334447247783507410948),(811,1044961022799282245),(812,1477236207812411397),(813,490950640211165228),(818,3547457),(819,3219805),(821,3252551),(822,1333121018059104264),(826,810740300292784168),(827,153934379614228),(828,188022998622278),(830,1878068121400131634),(831,3318097),(832,1783483732595425356),(833,3318109),(834,15906414724),(835,80273342496875),(838,756685010740740136),(841,9187586561774072807608),(842,14021056788619290443796),(844,486444291267903524),(846,2924887),(848,3449175),(850,68725987008582),(852,1026900988382969956),(854,1134987379439861884),(855,307041169819196851098277830732),(856,963850593599782998),(860,100065357119620),(865,3514721),(866,1035908187637710950),(868,1008886589873487968),(870,14564376673),(871,3449189),(872,3481957),(875,3383655),(877,186925366075460),(878,3481959),(886,810728206269186100),(889,1121523316177961144),(890,1860053722890649650),(891,8634116659177344827542),(892,126041880375618785197236244),(893,940903649198873063455611125820),(896,563017031751532604),(897,9076870068535266418886),(898,544996034964373542),(901,66524480405536),(902,107605761594952351419375652),(904,180871810433032),(905,15385039458423552778281),(909,3137857),(910,463926292795129878),(916,762603102947862040826985103364),(920,762603102947862040828394504198),(926,37480611550193828399530053),(929,9076766473643772076103),(934,7932928714643804045462),(940,186925366157403),(943,1139547610493526204),(945,9187491976835109216406),(947,9445872504003465158832),(949,68915560935102388437680265),(950,1117012568181407864),(951,1153052362061512813),(953,9224493560170953719986),(955,1139547610292125880),(957,9187523506980571766953),(958,8560329705973257527462),(959,188023401308247),(961,8560329705973257527465),(962,7932928714643804070023),(964,1013422626436186257),(968,9445804950009323200717),(974,609136020754357694537386868870),(978,544968543817842708),(984,1585320400517701664),(987,1035926876180766772),(993,3910930442549362475012),(996,846783026873813153361980653572),(997,6789217068525546537093),(998,180326282944580),(999,1607807609510068232),(1000,846777897163571333),(1001,614087176374680818892150145172),(1002,1116972980930379896),(1003,3911083585281550499844),(1008,15053020597940338221132),(1014,1878069772278227021),(1019,93091199090315190329311238),(1023,871547268379142867151990652960),(1027,13691822217),(1029,1603468391099367460),(1031,1540287703718486098),(1032,12618036870511105556559),(1033,3579091732647238598664),(1034,3579091739244308365320),(1035,1107986675685302422),(1036,846777897163497605),(1037,188022797295638),(1038,32947139744651717431099436),(1039,3416421),(1040,3468379737510031573000),(1041,169328817643570),(1042,3383639),(1043,2810185),(1044,3416445),(1045,37783433305411993916112928),(1046,563009333559541792),(1047,37783433323428041827393568),(1048,923346238124015764),(1049,2810137),(1050,1013432525396541492),(1051,1540282755446104086),(1052,186923151450132),(1053,1139547610493419735),(1054,3383679),(1055,6936791011218947203212),(1056,1153060609405583580),(1057,1612349146651205702),(1058,3448953),(1059,2891897),(1060,2810197),(1061,209460992016416),(1062,1153058409375260853),(1063,7674624745369370738828),(1064,4501501003276764282912),(1065,1724931989905735712),(1066,188571747647508),(1067,3121461),(1068,2941271),(1069,67102725513416617487417479),(1070,227057339318366),(1071,3416405),(1072,2892117),(1073,1139538264443338948),(1074,29319919527919614859722784),(1075,1445708812874547232),(1076,210015110414430),(1077,3449173),(1078,3025572302003441532948),(1079,1837528577726980174),(1080,1720443784515035223),(1081,2629913),(1082,3579082725450399875092),(1083,2892085),(1084,3407993),(1085,945892588104166460805685567520),(1086,2793593),(1087,66525956964405),(1088,66526292508692),(1089,6863004042621361627236),(1090,1824016129711661132),(1091,414368551261077512),(1092,1445688469291827220),(1093,121504424468540),(1094,1112492474403037332),(1095,229256563826765),(1096,1153060608197492924),(1097,1153058408905760952),(1098,9187514495383337353363),(1099,1153058408301519029),(1100,103366442524819),(1101,126037453499358650271760452),(1102,1585320401322639377),(1103,1153060609606779061),(1104,3416373),(1105,140754468577468),(1106,1535760461839237140),(1107,1535786853340037188),(1108,3726683700737352171540),(1109,1139511873076895892),(1110,828762948495548566),(1111,3514709),(1112,9445854497302006636713),(1113,1153060607593250925),(1114,3449209),(1115,66526628167700),(1116,14021128846212858257453),(1117,9445872507302470000848),(1118,609133602644387472758243901599),(1119,1139534415481462938),(1120,1153060609606516829),(1121,9076626847212990808115),(1122,238047824592932),(1123,186921540542484),(1124,70126220762169645747732615),(1125,1153060609606820021),(1126,8191340745017036816526),(1127,68727597662268),(1128,208915598639164),(1129,208915598770236),(1130,3173078699497383575556),(1131,9076816018191838306482),(1132,1540284404713799750),(1133,436899747228860436),(1134,1387154318989631508),(1135,4095654622005155184716),(1136,1724930340168548374),(1137,114861087508179586625601596),(1138,3449161),(1139,1783483733065326668),(1140,3579082725450534092808),(1141,3579091732649788833800),(1142,56826647010267201814057762170823819268),(1143,1053946228801650850),(1144,32040076400018327283007504),(1145,1107986675685048467),(1146,1878069772278267964),(1147,37783433305410893599178784),(1148,9335174023513095176360),(1149,828762948898160788),(1150,2793801),(1151,12987985061900917964832),(1152,139102919516319),(1153,1787958190533656582),(1154,4612172457768705720352),(1155,1603340847750471748),(1156,1878060425020145732),(1157,414376247842488340),(1158,9224412492627606724791),(1159,3121495),(1160,3514711),(1161,75264266171490463347130518),(1162,1139511873076895877),(1163,14021128846212858519629),(1164,208915598770268),(1165,1333088032106225672),(1166,270242368068960276),(1167,9445854497302006989014),(1168,4612122917624860950560),(1169,1153052362061512877),(1170,633901471222454571343560704204),(1171,833265998501306502),(1172,32040113316021720032788484),(1173,3121433),(1174,3514697),(1175,180325276237865),(1176,153941761589256),(1177,1153058409375654072),(1178,186923755470868),(1179,1261030437799772177),(1180,186923755470930),(1181,1878069770264805436),(1182,14020088513049064480837),(1183,115456917256188713218195500),(1184,3121493),(1185,14563418199),(1186,1531349229846102036),(1187,77380587498732848476881044),(1188,8389402677),(1189,1153052362330144849),(1190,68725651185684),(1191,8389361717),(1192,999901932352168086),(1193,42540427923884261854723338315358503074),(1194,180326685523976),(1195,153938137612296),(1196,32947139744651717431099453),(1197,153934379614230),(1198,15302434981),(1199,180324605132841),(1200,1878038432035807252),(1201,125356405727284),(1202,9445872497403442266260),(1203,2531609),(1204,15302312005),(1205,3579082725450534387744),(1206,12215287829),(1207,2924873),(1208,186926976696388),(1209,846777897297813668),(1210,12545173116194677620756),(1211,66525822763076),(1212,2924841),(1213,1121499673590669445),(1214,92370050818182),(1215,9187586552425472237727),(1216,1261055727171174407),(1217,3481929),(1218,1333121018595975206),(1219,8707709976289488437393),(1220,180875166253076),(1221,1121499673590669476),(1222,11275468809),(1223,1265564827779727392),(1224,3579082725447983857672),(1225,136901480063126),(1226,9335097462319832473764),(1227,186930197839892),(1228,28412966809687127119544337),(1229,1261037034869424133),(1230,10920792273600628457479),(1231,7674638263316085088398),(1232,963862685744357416),(1233,9076626847213795205143),(1234,2810153),(1235,9335174028461703037104),(1236,1044961022799618212),(1237,1697883450549518372),(1238,633901773084911518939671339176),(1239,1153052362061488304),(1240,162730942472230),(1241,33899026021659107245107911783481376808),(1242,62870636662092569238446216),(1243,1121531562716569784),(1244,136904701649080),(1245,414376251064090632),(1246,3121509),(1247,9076811514592278274246),(1248,972895730301067411),(1249,1837526928593756238),(1250,423388948346355732),(1251,49183890278073513385711486617574850564),(1252,131406002446470),(1253,9076694401758298259591),(1254,3984951637364395507720),(1255,499956189527375916),(1256,188570942341128),(1257,609136625549358436973200851078),(1258,9187514500331274297478),(1259,1108001519159402646),(1260,1612380483202375778),(1261,463921344992690196),(1262,1531274456344436807),(1263,12544812889799420968980),(1264,9445746394417134690464),(1265,9445746394416664912032),(1266,1121523315909525688),(1267,8781442908838572581009),(1268,1107986675685277719),(1269,1130506872912519316),(1270,841876607301413202392781570116),(1271,1040432681274720431),(1272,66526292525078),(1273,123625283092460846325055492),(1274,8117504253864033755205),(1275,66526762426390),(1276,1153060609606820028),(1277,1126003273486450847),(1278,846777897163235461),(1279,8117414171977224282260),(1280,66526628208660),(1281,1153060609606852796),(1282,1022418282630906004),(1283,1040457422433992870),(1284,8523224525002509566087),(1285,8191142586633432514705),(1286,62870636635070971474223239),(1287,8449437547608159715461),(1288,9076874545743393079471),(1289,1612349146651205670),(1290,1040432681274744982),(1291,369333656914919432),(1292,9076816013242291151026),(1293,67102172214685994126139542),(1294,8301827554674377588872),(1295,8117414159882596286597),(1297,1612345298226176038),(1298,1139540462862303355),(1299,1531268958047600649),(1300,77380587570812985120686244),(1301,138553766936645),(1302,125355601207437),(1303,1333157302144147492),(1304,1139540462862303411),(1305,9261373529272213880982),(1306,558504632004280364),(1307,544996034964373574),(1308,544961945942654984),(1309,186923487027268),(1310,193520556793888),(1311,229253677875220),(1312,1153060607593251003),(1313,8191322730618527293575),(1314,186923151482948),(1315,162730942472228),(1316,7674638256168252801157),(1318,180326685605929),(1319,558506282278330412),(1320,1585335794821365792),(1321,208924121587772),(1322,208915598762076),(1323,229256563884124),(1324,9150431836806961201300),(1325,10920657159013529616391),(1326,169876694155284),(1327,1333121018260430853),(1328,4575283472122610548780),(1329,25636462686),(1330,7674638256168252850309),(1331,1333156202162733064),(1334,77380587624850132395589752),(1335,15385134053259932745778),(1336,195719848542244),(1337,1121523865061089449),(1338,114859759342597480693211168),(1339,1153060608197533877),(1340,1032544755960121344578873106469),(1341,1612345298024325127),(1342,153934379614213),(1343,544994935318528068),(1344,66522601144340),(1345,108211847827261846859669536),(1346,66522601127944),(1347,66522601144328),(1348,1603340847884836932),(1349,1603336998922854436),(1350,32039854985043494635094020),(1351,13134536697925876686916),(1352,544961945942671368),(1354,1612345298225651719),(1355,881490688558824548731148017732),(1356,14094897806459651350560),(1357,1771072098454196092936),(1358,108312969494662),(1359,107599010086635118155767844),(1360,15089670863666976956420),(1361,1026940575633997924),(1362,1531274456344436813),(1363,3088713),(1364,14094897793815267631136),(1365,1585320401457242144),(1366,9076766458802244731039),(1367,1603372184301772868),(1368,103912238424156),(1369,11363649242107861958661),(1370,7637744768021773295756),(1371,224307821985870),(1372,9334899274795613192337),(1373,1139514072368562335),(1374,1121514516997644447),(1375,222108462751785),(1376,13208332681418425835527),(1377,9076843046387410460847),(1378,981902380337037398),(1379,187471430713385),(1380,75264044833085625088704680),(1381,454914145738424328),(1382,208919893876828),(1383,180333127974920),(1384,8153897773728505528328),(1385,139104932700341),(1386,13135613059886018494500),(1387,1771072099553707737096),(1388,1585335794821480480),(1389,103366442524835),(1390,609136625549340423124380074134),(1391,138550679707741),(1393,7674633752568625479820),(1394,609136625549358428175966994566),(1395,1139510223473770644),(1396,3579091739247663906836),(1397,69823657410009289765077124),(1398,7674633752569565028492),(1399,1603350193599430733),(1400,99143944944950097314693188),(1401,812187196989031197201966596102),(1402,196269000245316),(1403,1612345298024800335),(1404,175925887344657),(1405,9076626847213796319401),(1408,186923755470853),(1409,563016480049487932),(1410,1711436586065690677),(1411,544988887400448032),(1412,193520556818449),(1413,101167352037399),(1414,9335174032859279843512),(1415,1139548160517742812),(1416,1540353673946349638),(1417,1153060609606852828),(1419,1044961020786016365),(1420,8634058124478226169896),(1422,29319919527919614859411478),(1423,1603411766250586180),(1424,1139547609419415735),(1425,1333122117302255623),(1426,1044961022799421613),(1427,140754200355000),(1428,1153058409375260841),(1429,3800484194429753286738),(1430,1062977070912282788),(1431,8486258947369778995240),(1432,1153058410315161784),(1433,1121526065091354820),(1434,52896666541324006669254792),(1435,6752265023136403062824),(1436,815243901531111464),(1437,1139547611433050296),(1438,140754199961769),(1439,74357424237336549335089320),(1440,1121527164602982497),(1441,4575283472122610548773),(1442,9445872504002324045969),(1444,463926292459585556),(1445,1035925232349929606),(1446,3984951637365200814100),(1447,1031425481885761669),(1448,1603340847884836900),(1449,14020966716625668907040),(1450,2924665),(1451,633901773896640257494020816916),(1452,9335065933273747423377),(1453,66525151657992),(1454,37887561966790434683153743409923268756),(1455,70126147164355531113824388),(1456,1139548161390158005),(1457,30528992813381748808515604),(1458,9076770979996205965462),(1459,36875853429412795251048468),(1460,1153058409375654104),(1461,140754468692149),(1462,197367035363369),(1463,140754200355032),(1464,1153058409308528856),(1466,9076798002144061571207),(1467,9445746397715736666272),(1468,8191327264457945768071),(1469,136904768757975),(1470,1139538264443338916),(1471,8560320698774405283972),(1472,9445746397716005191839),(1473,71335183677961894706487477),(1474,1139547611500126389),(1475,153933775552529),(1476,74357129229057803783684231),(1477,9445872513898733904027),(1478,9445795942808658780335),(1479,9224385468831423414426),(1480,9076798003793396162695),(1481,9187586561223779877033),(1482,1139547611432681641),(1484,1540287703919812690),(1485,923334691372802184),(1486,7261984150550986895125064903589929),(1487,6936696432327499325573),(1488,1062977070777794597),(1489,9445795942808591663279),(1490,9076798003793396162710),(1491,1139536614907412668),(1492,968374537145335958),(1493,126035018141776923609833493),(1494,126457663250599),(1495,8523224525002509721750),(1496,4990047236499311162899548924592278),(1497,8302025743848535490655),(1498,1139547611433066680),(1499,1139548160517439581),(1500,810740302977540228),(1502,846777347407683732),(1503,1031424932129874068),(1504,3800484193329905958953),(1505,1040432681274720422),(1506,886464203846024866999950450725),(1507,14832672933),(1508,887308094182588581),(1509,584377824689863841435209760933),(1510,71335183677961894706446504),(1511,9335174025162966974648),(1512,108209708004949294739423238),(1513,1040457421293019305),(1514,563010433071169568),(1515,3911146642273739571244),(1516,1878069770600349756),(1517,14020088513049064284205),(1518,6896281739058852427718085327626246),(1519,188022327394323),(1520,188023401275411),(1521,77380403053828803833544864),(1522,70124486754712069675851909),(1523,154487692648470),(1524,423386195876298772),(1525,1612349146651181143),(1526,1612349146651205719),(1527,1153060607593193645),(1528,161630893957129),(1529,1540282755446358035),(1530,1540287703248683030),(1531,1878069772278186061),(1532,10773348927599706152964),(1533,1121523865665069225),(1534,1153045214564819104),(1535,1711436586065559597),(1536,999917878961823879),(1537,8523409190731656716435),(1538,210014103625815),(1539,477433793142685740),(1540,8634089656273022886021),(1541,1585320401457225760),(1542,1697916439925325892),(1543,1121522215793647785),(1544,9187523502580511875174),(1545,139104932520105),(1546,477405750965092356),(1547,1071983720276615337),(1548,71335183682455599869984942),(1549,3579078225700002725908),(1550,1008926177124515936),(1551,32039854985043494433767428),(1552,1477234009930588228),(1553,999917878961954963),(1554,8560118009301034123397),(1555,1153060608667254963),(1556,8707908163811694452869),(1557,188022327492687),(1558,846777347407683748),(1559,8560329705974398263431),(1560,14610298741271156154444),(1561,32039854985039646143070212),(1563,841831266126312761059641966596),(1567,10920927384338698674184),(1571,4612163449471147540541),(1572,153935184838664),(1573,238045743972360),(1574,224857241919541),(1576,463926293131092009),(1577,9187491977934352736390),(1578,999908529421934727),(1580,162738928484393),(1582,13691822229),(1584,71335183677961894102401192),(1585,208915598770267),(1589,1540353675020132434),(1592,609133602681357522099328303254),(1593,1112492474403037348),(1596,12544200338675702603813),(1600,10773132750418941878293),(1601,1603336999258267693),(1603,1116994424695840936),(1604,15034163287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676383,get4 s2676383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf02510c5d51195 0x1bd2525c2ef151e 0x1f0a31cc4f10c72 0x1c31c80d901be) (w 0x122406c80df0752 0x161437e86d70a7a 0x10a44b2453d84c2 0x37c60a47c38baa)) (q (w 0xfd437a496581b2 0x23b4183837894d3 0x23b61bb886886f3 0x2c62535c43d079a) (w 0x2dac5f188a30892 0x26c0ae85d50596 0x18e41bc8680951f 0x20941d480070bc2))) (q (q (w 0xccc20e43798dae 0x2a4e1ba88ec8667 0x217c570c3a903b5 0x1f8257ec5850dfe) (w 0xfe457e47e189e6 0xfe657e853d04c2 0x17ac1e8805f1339 0x6b40eb453d89e6)) (q (w 0x18e257fc10b133b 0x167c380463989de 0x2c6655f89c6962b 0x3bc2f380070c72) (w 0x18c41d489f71637 0x37c2c286fd0e12 0x2afc57f4b4781b2 0x179c00386250c72)))) (q (q (q (w 0x2a3257fc0ef0bbe 0xc0c267860707e6 0xea452682e91272 0x24b437f881f10be) (w 0xf441ba80df0e0e 0x18c41d48aff16e7 0x161437e88250e12 0xfe45a380d901be)) (q (w 0x1a021fcc26115fa 0x302c230836f081e 0x2bfe1d48465079a 0x30c44e184cf160d) (w 0x1c31c8aff086a 0xea407784f30bc2 0xce25a3c157104a 0x10a43e94b978876))) (q (q (w 0x1d6419c47d38596 0xea41e688ed1777 0x20f441286ff10be 0x2e5a476c79b0dfa) (w 0x223c476843d0f36 0x1d1c0ae87d30f42 0x1bfc248857d09e6 0x2bf406f80d50b0a)) (q (w 0x5743a348ed87f2 0x1f4e2be87d3186b 0x16ca5ddc5eb1775 0xc0c5dd4c3989fe) (w 0xdd43e987a1111e 0x1e54476881b07a2 0x1bfc42f84910752 0x3542c286fd104a))))) (q (q (q (q (w 0x2bf43cd80d901be 0xbbc1e047d387f2 0x10c42f589c30672 0x206c1e88043086a) (w 0x1f4c0ab8b47022e 0x37c06c83f90f36 0x185c13083a915fa 0x209437f885f0e12)) (q (w 0x161438386c30dfa 0xfe642f81da85df 0xfd61fa863b0de9 0x1f4e31d85a10de9) (w 0x270a476c1ad03a9 0x10d45408b4789e6 0x217c1d483c308ae 0x4525ddc5850dfe))) (q (q (w 0x30ee27985eb00be 0x17c1e8804903a9 0x1aac20e4c3d81de 0xbf41fa87c89883) (w 0x3b427985e70916 0xd5c41283cd01de 0x171c2cd85ce9887 0x29de2ea8a76988b)) (q (w 0x3b400386391885 0x104c3054c4381de 0xc041758c42989f 0x217c13083c3078a) (w 0x20941d483cd0dfe 0x315e4fb85850dfa 0x209462dc3a9101d 0x2fe44ce4c5f8dfa)))) (q (q (q (w 0x179c3108c5f11da 0x1c2431885df0c4a 0x2c624cec2610b0a 0x2c6607680ef0bce) (w 0x315c06f810b1339 0x27dc07780ed05de 0xf341808c42933b 0xdc419c4c43904a)) (q (w 0x13cc0038639125e 0x310262bc3cb01da 0x310621e8645189e 0x8c31880291235) (w 0x26041ab8c5714fa 0x1c1c49683c507ee 0x1c2430b82610dfa 0x1bfc42f83a90786))) (q (q (w 0x45262bc99d0b0a 0x1c2430b8c5700de 0x98458d4c578b0a 0x1c2431886fd0752) (w 0x315c06c80df0b0a 0x17ac5fc8c3c9637 0x30f262fc6230a7a 0x18e430f80070316)) (q (w 0xce2003c82503ee 0x36462f800705da 0xbbc384863101be 0x2c6c1e8837504c2) (w 0xfcc1d486fd104a 0x24b462b83bf133a 0xce20fbc5850e0e 0xf441ba843b05ca)))))) (q (q (q (q (q (w 0x364003882518be 0x1bf4384863101be 0x2674003c3a90b0a 0x9841778c571636) (w 0x1bfc42f81f70782 0x1faa0fbc3a90b0a 0x2fe40eb461f88fa 0x122c534463983aa)) (q (w 0x1acc31d8301083a 0x3b41ab84f30bce 0x26cc0a6499d81de 0xa0c09e819b0106) (w 0xea4175899c9367 0x12bc28e499d84c2 0xce437582530dea 0x104c434837705e2))) (q (q (w 0xbbc130899d0b3a 0xf141ab883d0f36 0xf3437f885f0786 0x161437e88250752) (w 0x7dc4fb80ef01da 0xf3418e811902ae 0x1bf441287090c2e 0x1bfc42f83a9078a)) (q (w 0x1e6c3f042538b0a 0xea41e183c506ae 0x161437f885f07ee 0x26ca129c1f704a6) (w 0xbac12942f184aa 0x1bfc42f83a9078a 0xc7408a42538b0a 0x8c08c47e187a2)))) (q (q (q (w 0x185c5dd8457133b 0xea41e283c30e12 0x26ce2c286ff10be 0x1c2430b82530fc1) (w 0xea41e286fd104a 0x94e2c286ff10be 0xea4534c7e10789 0x122c3e983389637)) (q (w 0x98418082e505fa 0xea41e685e70f36 0x1f4e2c286fd104a 0x122c1a983f50671) (w 0xf0418082fd0656 0x9841d483cd0fa6 0x209437f885f0f36 0x1614383892d0dfa))) (q (q (w 0xbc404443f58bce 0xa0c09e819f0336 0x24643d084290596 0x57412a834f06b2) (w 0x22621787470f2a 0x2241948371172d 0x20a43cb879b077e 0x1614383892d0dfe)) (q (w 0xfd41e5832701aa 0x3ac2c28707125a 0x2a9423340898f1e 0x2bfc21a8c311386) (w 0x42c27985e10112 0x1e6c1d480ef0212 0x209437f885f05de 0x161438386c30dfa))))) (q (q (q (q (w 0x7dc12980d901be 0x1e6c18185f28113 0xf4440d82e506ea 0x36406f83a9104a) (w 0x161437e808904a6 0xc0c2f542ef83ee 0xf441ba879b0672 0x1d1a178c3f3104a)) (q (w 0xbc420d87a1151e 0x1e5417783c1081a 0x1bfc42f83c90afa 0x206c12980d901be) (w 0x161437e88250112 0x2c1a177c1f70752 0xce44e183c106a2 0x10c408b80430bd6))) (q (q (w 0x185c3cd82ef02ae 0x37c37f885f0e12 0xf441ba825301b2 0x2094044881b0752) (w 0x2260fb85850dfa 0x1acc20e83370c7d 0x5dc2f386171876 0x177c312830111da)) (q (w 0xf3407780ed063a 0xf0c6218357104a 0x18c437f885f078a 0x27dc2c286fd0e12) (w 0x13c458241f78752 0x7dc20987c909d6 0x20a457e8c4305fa 0x1bf441283cd13ee)))) (q (q (q (w 0xea41e183c506ae 0x7de2c286ff10be 0x8c014891b14f9 0x185c1d483c503ee) (w 0x1bfc42f87090c62 0x1ebc58c41f78b0a 0x18c40fb80e101be 0x2242c289f70e12)) (q (w 0x54430f833883ef 0xfb408c838906e2 0xf2c279806f125e 0x209458d842f0792) (w 0xf141ab840d07ee 0x1c1c49683a90786 0x1c2430b86ff10be 0x7dc2be85850dfa))) (q (q (w 0x179c336863e84a7 0x18c4177c0ef0216 0x3642c2870905e3 0x14f21fac0e10f5e) (w 0x1ebc19c864b157e 0xfd45b9453d8876 0x161437e88250752 0x17ce2f3863a87eb)) (q (w 0x271c11e8b590e59 0x10a43d7874902ba 0xf0230fc7a90f6a 0x1bfc42f800705da) (w 0x14f41fa8707125a 0x10bc30f83d106ea 0x1bf441280e101b2 0xea42c287090c62))))))) (q (q (q (q (q (q (w 0x16743f68338800f 0x1c176c43b087a 0xfd462f87af0dfe 0x1bf441280e103ee) (w 0x2242c287090c62 0x1e1d4825301b2 0xfdc3d782391881 0x7641e1835703ee)) (q (w 0xea406f83c50052 0x1c2431886ff10be 0x1c03280890b0a 0x7dc16b827083ef) (w 0x29f41e2802903b2 0xea400380df00ca 0x1c2413a86310c2e 0x1e2c286ff10be))) (q (q (w 0x27dc37e82e91885 0x217c1d483c3078a 0x29f20fbc5850dfe 0x1c2430b81f702ae) (w 0x42457f41f78b0a 0x7dc06f85e10f5e 0x1c1c36180ed01de 0x27dc2c286fd104a)) (q (w 0x94e18e895683ef 0xf340fb80e1078a 0x217c38486170752 0x161437e88250dfe) (w 0x1e0448007086e 0x7de15c818304e1 0xc0410486f70f31 0x3ac3cd85e70c7e)))) (q (q (q (w 0x26c3c780ef01da 0xa4169827087eb 0xaac18e811907ea 0xf1438482750c2e) (w 0x1bfc42f878d01c2 0x1bf441283a9079a 0x15f404489f70b0a 0x3840ed43f5800e)) (q (w 0x9c415d841c8a7b 0x191427986ab0052 0x185c58d843d0672 0x1bf4412870904ea) (w 0xf0c1e283570f36 0x3841fa83f70752 0x1bfc42f80070f1a 0x14f21fac0890b0a))) (q (q (w 0x94c1e6461f8752 0x3841e283f51366 0x2094003878d0f36 0x1bfc37e861710be) (w 0xea404485850e12 0x22615e8c38800f 0x94e17582fd183d 0x13321fac5eb1385)) (q (w 0x156c14b463b8382 0x251c27d8aae8fa7 0x23c4195491b8b92 0x13c427786f492af) (w 0x23b631288ec9367 0x271e0bb82b904e1 0x762547c5a10671 0x23c02d4aa58422))))) (q (q (q (q (w 0x2abe1b7846480b7 0x107435582fd0c89 0x104c34046ab86ae 0x10a43f34afd8836) (w 0xcce196833295ff 0x28a615b80c91451 0x2c662828ba70baa 0x28a62828a291121)) (q (w 0x94a5b9c4290fd5 0x2ee2129c2e50606 0x98c37a4b978066 0x5c40b7829484c7) (w 0xc0c03183269773 0x2fe62ea87a89777 0x1eea60fc5630945 0x134c2514c398baa))) (q (q (w 0x1eb41f28c3b891a 0x26c10343e58f56 0x1bde04d86f6840f 0x23ba162c09b0589) (w 0x26c26148ef8136 0x249604d89248987 0x52007c09b001d 0x26c00c40158136)) (q (w 0x254e04d89528033 0x30221ddc09b0775 0x26c4894c098136 0x26e04d81e09227) (w 0x1a0f0c3530645 0x8642804c3d8396 0x310e00786ec9883 0x181a62bc0f90525)))) (q (q (q (w 0x6435c460785d2 0x2d643974c5f801e 0x319e00c86ac98cb 0x3c00c80150d89) (w 0x22de07088b698d3 0x310a424c84917e9 0x31b600c8c43802a 0x13840c885090949)) (q (w 0x5c40b6828098df 0x31de28484aa98eb 0x1bea63dc4e10322 0x6434646fb856e) (w 0xd842e04c7d801e 0x3216070874898ff 0x622645ca7b17a1 0xaec2dd4497892e))) (q (q (w 0x323602183d08b77 0x36427981170bd6 0x9aa647c3a902ae 0xa7c0034c918aa2) (w 0x3c00a8c669927 0x325615c863e98cf 0x16d264bc0e10f51 0x122424e4c919922)) (q (w 0x326e07087aa9933 0x317a647c0df191d 0x1eda64ec6b9010a 0x30b264fc2fb17a6) (w 0x12245e84c2d832a 0x13cc4ce83c49943 0x17224cec3a9191e 0x2efc3f34c8f8442)))))) (q (q (q (q (q (w 0x167c1fd4ca38f52 0x1fa45e987e687f7 0x329e57e83c0994b 0x317a63ec01518f9) (w 0x26744e14ca9802a 0x2eba4cec15708c2 0xdbc19c4cab84aa 0x119451e8c0b09e6)) (q (w 0x42621b810901be 0xbb2656c1b71785 0xb2c5de4caf89e6 0x32c60da8c56977b) (w 0x1f2a619c2eb1865 0x3e43644cb384aa 0xc043f44cb581e6 0x1d446598cb51956))) (q (q (w 0x32de21b80071926 0x139c0758cab0fd1 0xbb465b862b07a2 0x324c6518bbd0fe2) (w 0x209437f8c3d0752 0x1c2bf86fd0dae 0x139e21b87bb086e 0x328e06c80df0bd5)) (q (w 0x1c2430b830314d2 0x20941e882ed10be 0x15fc37f83a90dfa 0xb2c2ea89ec94d3) (w 0xe6400a8c9c93db 0x474195806b0e5e 0x4f41a783530242 0xce41e0847d026e)))) (q (q (q (w 0x94c0ae84290596 0x217c1d480d91946 0x10bc383892d0dfe 0xc0c3a5843d0876) (w 0x2c6c2be83c907da 0x217c38486170f8e 0x1bf441283d10dfe 0x200a64ec3a90afe)) (q (w 0x32e66558cb79156 0x1d7265dc8ab0ff5 0x82c3854cbd9156 0xcac0c3810f0426) (w 0xce430d83531516 0x32ec65183d70782 0x36406f830304a6 0x207c42f8c3d0752))) (q (q (w 0x15fc383892d0dfe 0x324c5df843d0876 0x29a464e8b1b000e 0x1c2430b83a907a2) (w 0x1bf441286ff10be 0xf12534c4e70afe 0xbb46518c9d9866 0x15fc37f885f0752)) (q (w 0x3bc076843d0876 0x1f1c61c891a997f 0x1ef40ca87c29983 0xb2c61987c71982) (w 0x3bc65f87c70852 0x15fc37f881f01da 0x10f421d8437000e 0x32ba65fca6909ce))))) (q (q (q (q (w 0x29a42bf86ff01be 0xa1408f88829983 0x57450d88ef026e 0xbcc5df8c750ea6) (w 0x28041e2840d195e 0x1bfc42f83a91982 0x3ac273842f0afe 0x1c65f8c9314d2)) (q (w 0x32dc2e6884289cf 0x15fc37e86d71976 0x32ac2738c930796 0x3ac65f8c93177e) (w 0x1f82273c00714d2 0x1bf441287090c2e 0x1bfc42f83a9078a 0x3bc61947e18afe))) (q (q (w 0x10ec3f080ed1107 0xea406a83c5087a 0x139c2bf86ff10be 0xf4401f832689cf) (w 0x24b437e88250606 0x37c27947e18e0e 0x1fb4500c4130672 0xea41e283c10b3a)) (q (w 0x27dc2bf86ff10be 0x1eec4f687c694d3 0x27b61e280d51972 0xcac1c48c390909) (w 0x1d2c3e3810b02ba 0x24b44f68c930f76 0xf241f680eb0e0e 0xf0420683c50afa)))) (q (q (q (w 0x29a41d486ff10be 0x1c1c3618301133a 0x1c2430b86ff10be 0xea461583cd13ee) (w 0x26762bf86fd104a 0x13cc2f9848b02d5 0x3b417582e904a6 0x1c37f8301133a)) (q (w 0x20941d483cd008e 0x139c4fb857f0dfa 0x21a41bb8a6882d7 0x20941d483cd107a) (w 0x292a245c57f0dfa 0x139e40f885f0912 0x11fc1768bf90f69 0x1f840ae83ed1946))) (q (q (w 0x1ea4217857d0792 0xf140b58749086e 0x1bfc42f83c1081a 0xf423f0c3a90afe) (w 0x258c19c8c9f09e6 0x1f841d482eb05ca 0x1e343d1843b087a 0x15fc37e8825187a)) (q (w 0x121c26847e182d6 0x168460286f50a32 0xd4c2bc81b70f92 0xbec41e832b0f6e) (w 0x31b24cec825079a 0x26724f6c4430892 0x328c2f986b30666 0x2ec08480df0216)))))))) (q (q (q (q (q (q (q (w 0x217c1e283c10916 0x1c1c361892d0dfe 0x5ac3d18c3d0f1a 0x20941d483cd008e) (w 0x1f844fb857f0dfa 0x122c64f89628917 0xea43d187e1079a 0x1e342bf86fd104a)) (q (w 0x21fa0b5cc3d02d6 0x1202245c16b0752 0x6223f0c5d5072e 0xaec13885b3042e) (w 0x25464a8820690ff 0x1bfc13a882910fd 0x30f42ce857f0e12 0xba417583bf02d6))) (q (q (w 0xce431184370b2a 0x122c21e843b06ae 0x85c014849690ff 0x125e15d85b304e2) (w 0xea40b5887f116d 0x26762f08afc90ff 0xf141e080db01c6 0x2bf430e84969497)) (q (w 0x292c2ce8829077e 0x11c41e886906ee 0xea442f8825079a 0x36c0718c14892f) (w 0x125c1e18bdb1497 0x20a441283cd008e 0x1bfc37e827510be 0x16742bf89f70e12)))) (q (q (q (w 0x21fc0b58c3d0752 0xc044e883cc892f 0x13842828c1e94d3 0x2adc6024bdb9626) (w 0xc0417586ab09e6 0x20941e6883d1856 0x27dc1d4857f0dfa 0x122c24b845310fe)) (q (w 0x329420787c8892f 0xf3461582fb0602 0xd5c17582e90752 0x125c2bf86fd104a) (w 0x94a355c87f0916 0xf3424b87bb081e 0x1bf44fb882501da 0xea424586ab0b0a))) (q (q (w 0xea445b448b90fe 0x1e003816b0916 0x30ca0b5c2130311 0x12dc3fe448b887a) (w 0x13bc27681a7036e 0x1fd41748498892f 0x13ac5f587fd17a6 0x1c3cd84ef09da)) (q (w 0x7a41e844b7987a 0x12dc3fe82fb0af2 0x209440f84ed17d6 0x19f43e08497049e) (w 0x13bc1d484f10dfe 0x30f43cd86fd0dae 0x1e1a003c57f000e 0x12de0b687650bf2))))) (q (q (q (q (w 0x9fc355cafb11dd 0x1f5243fc2550aea 0x205a45bc0f901e6 0x22dc50d88ef111a) (w 0xa524fbccb310fe 0x21645114afb8aea 0x138c5fd4a2397ea 0x2fe451187aa97f3)) (q (w 0x69c0db8a238f5a 0x1ecc1d480eb15f6 0xbb43394afb800e 0x42c2798c33064e) (w 0xea41808a2301de 0x1c3d9843d0876 0x42e3d680df01b2 0x2bec5d78299034e))) (q (q (w 0x5744fb87b30aea 0x1c06a84b7085e 0x274e4e984cc97f3 0x195c1934bfb89ba) (w 0x1eac03084e3032e 0xbb44c184890bd6 0x2fd434f86a30cfa 0xf245fd87ad0f6e)) (q (w 0x1c3d9859d0752 0x15d407580f90dda 0xc9a0cbc0070f66 0x65c14942ed8ce6) (w 0x42a0cbc0df01b2 0x9740cb81a7036e 0x27dc5fc824f0ad6 0x35421784b702ba)))) (q (q (q (w 0x26e43aa410b800e 0x5d43a980eb0e3a 0x15d42fc8bbf102e 0x42c0cbc75b0e92) (w 0x1ea2085c00701aa 0x12dc08587ef10fe 0x42e21b800701aa 0x1ecc32bcc130f69)) (q (w 0x1c25b815d13ee 0x27de65e874890ff 0x21fc3d48bbd0fe1 0x35421b810b13ee) (w 0x22b4477410b885e 0x32cc45b8817111a 0x145a43fc4b7032e 0x2b6458e86bd0176))) (q (q (w 0xc2c20b859d0752 0x32ac40081570d4a 0x1d6c3f78cb3116e 0x354455880d10fe) (w 0x1aaa28bc0070216 0x9fc2ba8007096e 0x145c06a89f784aa 0x1eb42588a228a2f)) (q (w 0x15ac147867d17f6 0x3e457d8869049e 0x1a7c48881970e46 0xea41e480eb1036) (w 0x167400387b30aea 0x288c07785e6832f 0x8240d381b70c7e 0x36406f89130526)))))) (q (q (q (q (q (w 0x35425b83a9032e 0x1c28b87b30216 0x1c28b87b30cae 0x3ac0ab8b1c832f) (w 0x12de3db86a48963 0x12dc26e81b71761 0x105c35282fb0962 0xf32258c5750752)) (q (w 0x2444361881b0212 0x12c432b41098752 0x1ecc08581970f52 0x311a085c0070a2e) (w 0xc1c60d882b105e 0x1a940ab84171002 0x22dc3f78cab086e 0x16743ad887f1966))) (q (q (w 0x2efc45587f9101a 0x65e003810b0752 0x6d414988b70eb5 0x65c07280e70faa) (w 0x9543554197800e 0x12c62ba8bb90aea 0xa540db8b490d89 0x15d41d480f90d52)) (q (w 0x121c26644b782ea 0xba43aa88a909ba 0x1d4c0da89cb1692 0xea41e484b70202) (w 0x12de0ba857504aa 0x12da28bc5d307d5 0x39c258898b185a 0x65c08589f701ca)))) (q (q (q (w 0x2cf20cbc1971326 0x105c4e244b18bae 0x12de57d87a9086e 0x1edc35284b10f51) (w 0x2fec355c0070f66 0x15d41e4874901f2 0x195c2b580070f66 0x65c3d98575052a)) (q (w 0x3ac25b487f800e 0xa3c00387b30cae 0x42e0cb810b10fe 0xa4a147c5d313f1) (w 0x6dc355410b8216 0x304c3d944b7832e 0x42c25b87b5000e 0x1374499410b832e))) (q (q (w 0x12de0c88994832f 0x42c151829f0f65 0x1ac39f410b800e 0x1aae29084c88caf) (w 0x1db243fc4210ed9 0x22724e2c399073e 0xe8c242489d82b2 0x29b24fcc5d513ef)) (q (w 0x1db2511c5a30892 0x288c5f14a6d8892 0x20341658a210baa 0x11243f04a2382ba) (w 0xea4424893895f7 0x2c6e4888b1a9093 0x2ec628284e10949 0xbda5dec513040d))))) (q (q (q (q (w 0x1c3e24bbf86c6 0x16d25fcc10b17c7 0x175c2cc41e383c6 0x1a142524c1b89ca) (w 0x17846184c1f894e 0x2bd657a849c9857 0x22c261ec8611271 0x324e5fc85d709ca)) (q (w 0x2fb24dbc4e5136d 0x13942cb485990b2 0xf2464983eb193f 0x14644a54c9397f2) (w 0x1efc1808bed0646 0xadc2b888e309f6 0x1b4438b87c705d2 0x1a5c45786d71306))) (q (q (w 0xea417483c50d22 0x35463984e50bae 0x324c08585610502 0x2e64608494b97f2) (w 0xf1434888250f76 0xfac27283a905d2 0xa0406a87bd1296 0x42c1e48c930ac2)) (q (w 0x312c353494b97f2 0x2fb64db8bf89733 0x1b2c20d841306f1 0x2bd407780bb01be) (w 0x122438e8b49093a 0x5d417483a90f7e 0x42c1bcc7c70ae2 0x1ef45fc8bed1296)))) (q (q (q (w 0xde464f4bed8216 0xfac4a58bf90216 0x42c3de83c917da 0x252e5c28b9486f3) (w 0xfac27285d10b31 0x252e1e4894b170b 0x2fe25c9c5711725 0x27aa1bcc3791296)) (q (w 0x252e06a8b610596 0x6541408561136d 0x129401c868493d7 0x15744db4685894e) (w 0x65427189eb0d0a 0x1584342828093d7 0x27ac1f54b958aba 0x138c0ca8b950b2e))) (q (q (w 0xde65fc83c906f2 0x1eb43db89d117e9 0x1084213801893a3 0xde408587a293d7) (w 0x229e45383c086f3 0x216a54bca970781 0x132c090828700ae 0xe5c297839d0eda)) (q (w 0x10a4511485b82ba 0x267617e899c9447 0xde408582a50f89 0x10a45c04379800e) (w 0x42c1bc87a29703 0xde6213887e8217 0x21fe21089eb1885 0x1694103809b0d55))))))) (q (q (q (q (q (q (w 0x1094636409b8ac6 0x217c53c4bed883e 0xea45fa871d0d3e 0x127253cc48905d2) (w 0x207c33e83c504ce 0x216c23e4bf990be 0xf6c34f881b085e 0x136c3e281b707da)) (q (w 0x29e43ad880102ba 0xaec0f1840d0792 0x1ca20f1c3a90b3a 0x1ca613881f7030a) (w 0x216e1e2869b04ea 0xba40f180e101de 0x1c08582bb0752 0x1c40680070ff2))) (q (q (w 0x3bc030811483c7 0xf6c42d860f1823 0x42a621c3a905d2 0x6dc1494c4b81c2) (w 0x22a4131869098e7 0x2acc60a4263878a 0x78e2eb81e2982b 0x2c5a649c2a30f8d)) (q (w 0x20a40e68b0505c6 0x1a7c13a80c90576 0x32607082bb0d4e 0x30cc1c481cd0a6d) (w 0x3bc217843d08fa 0xc045fa8be1079a 0x2ecc1e645378752 0x2f4c60b82fb0a5e)))) (q (q (q (w 0x1d6c0ae85371002 0xea42ce84e10192 0x104c20682bb03c6 0x1c406810b129e) (w 0x1f520f1c3c907da 0x78c5f14537823a 0x2c5e0db8bfa83c7 0x13ec1e289411609)) (q (w 0x250625384a505c6 0xa5a0ffc1ff0e41 0x22bc64e4bb38ad6 0x78e2eb81e297c7) (w 0xaec62145d98bb2 0x98464b87e70216 0x42c4a4810b03c6 0x216642c880e993b))) (q (q (w 0x2fa2595c3a91655 0x42c07080eb086e 0x78c64e87f102ae 0xba442a880e993f) (w 0x31cc21b88030752 0x1fc408580e10ff6 0x176415181e3193a 0x327664e87c7193e)) (q (w 0x32742718c8914e5 0x9b22ecc1e30bb2 0x1b6413a8c8b0aaa 0x32761e289610d36) (w 0x78e2ec81e30f75 0x78e0f189490215 0x78e0f185d90f8d 0xbda2ecc41b189d))))) (q (q (q (q (w 0xe743b64c4f873a 0x121423f81690886 0x15744a0416987da 0x5a60ae8168993f) (w 0xf244a7875b081a 0x78c3f7810b000e 0x42c4a48007101a 0x2c5a652c007101a)) (q (w 0x78c59e4b178aea 0x10f45f14cab994a 0x9c41e680ef0caa 0x5d41808be117ea) (w 0x26dc0cb8c9f0f7e 0x310c20987bd0192 0x13941d482bb129e 0x32940f180e10b3a))) (q (q (w 0x189c64e49b78216 0x3bc21e8c3315fa 0xc045fa8be1079a 0x42c07081cb0752) (w 0xbec5884be38826 0xf245fd84cd18aa 0x25040ee857109ca 0x3245f187bf091a)) (q (w 0xaec4a78c430f7a 0x3842ce84e50752 0x32ac65289b70216 0x2506655874a8193) (w 0x3264a0815d0192 0x32940f18b3d0f8d 0x2ca2064c0c903c7 0xa8c0cb494189c6)))) (q (q (q (w 0x26de4a487ba832f 0x78c65580c90216 0x78e3138c308193 0x2f8e0b6816f03d9) (w 0x6225fdc57117f5 0x30c6136826f0572 0x216a62ac5d50191 0x98e2aa855104c6)) (q (w 0x183c34f8c8d0229 0x31543f7485b81de 0xbcc5a34c55800e 0x32361d483c50786) (w 0x1a7a64ec43718a9 0x3841d4881b07f2 0x7dc60a43f98216 0x38430f869b04ea))) (q (q (w 0x98a60ac0ef01da 0x3bc60a8c9f85d2 0x42c07083a907f2 0x2acc5a3846087f3) (w 0x1a6c42f82750d7a 0x2d1e0ab80e1191a 0x19e230fc61f0215 0x217c41286bd155e)) (q (w 0x2fa45a3861f0d22 0x38462a8157193a 0x2fa40778c9f0216 0x327462a81570752) (w 0x2fa230fc10b01c2 0x1192557c0e102ae 0x1af408c8679063e 0x1a4442f8617104a)))))) (q (q (q (q (q (w 0x6bc14e431f8d36 0x128c1dd855d0ad6 0xf0c171840d18f6 0x1384282831f078a) (w 0x3840ab87870752 0x2abc3e280eb0ff2 0x42c64e8c550c3e 0x2e0230fc0070192)) (q (w 0x187c1e4842f07da 0xfe400387ef0192 0x30821fcc0070eb6 0x98c34b8b471306) (w 0x3bc1d482e9078a 0x3840ab843717d2 0x96c355820684c7 0x2abe2bc829d0ad6))) (q (q (w 0xfe61fc82630215 0x10a430f83c902d1 0x1d6c00387ef0192 0xc7c4cb4169800e) (w 0x55c07083a917b6 0x1034574431f8ff2 0x3841d48437063e 0x1c1fc816902ae)) (q (w 0x5a6085861f0192 0x28fa18fc0c90ba2 0xe4c19443f98e7a 0x1cf61518c728c3f) (w 0x1efa4cbc2c512a5 0x319251fc4e51652 0x44c03581510852 0x103458c4b47822a)))) (q (q (q (w 0xf141e182e312d2 0x317a5edc8a110be 0x1d9c20f851f011e 0x92c5ac89a7016a) (w 0x174035872f02be 0x30cc19183270712 0x216c5a380ed0796 0x1d2c5ed860f0ce6)) (q (w 0x139451f8b290f76 0xc7c06481690752 0x10ec21e842f1896 0xfe434f49a78216) (w 0xfe61d48bf513b6 0x2f442aa84891861 0x19c2f386210c52 0x9d436b8983064e))) (q (q (w 0xf1434d86910d2e 0xfe407680ef1866 0x72c1d489a70602 0x32462585ab0216) (w 0x254a1fcc43b087a 0x10a44cb49538852 0x1a7c1e682fb0366 0x15c43dd876917b6)) (q (w 0xea42728a3f1652 0x304c5ed87ba932f 0x265c18083cd0d3e 0x32408583a907f2) (w 0xfe6625831f02d2 0x14145d8817516ad 0x98c2ad855d0f7a 0x304c27283eb0b22))))) (q (q (q (q (w 0xc7c08583a90792 0x114c06481691896 0x207c54b40c987f2 0x29e434f859b10be) (w 0x122417483a917ea 0x2fe42cd8a9684c7 0x322a18fc85f103e 0x3bc2f386d90c52)) (q (w 0x98c0c2831f01da 0xea45a482e90912 0xc7a1fcc30101c2 0x78a18fc48905d2) (w 0xc8c4078c8b071e 0xc7c339869f0db2 0x5fc174886c83c7 0xe041bd8480863f))) (q (q (w 0x24cc2ba87be90db 0x30f422e49338b26 0x136426f87f2932f 0x276e26f87bc934f) (w 0x207c4c186dd1739 0x2364244869f0d46 0x1e343d487ab12c6 0x2f0251fc3010752)) (q (w 0x2b9253cc7ab12c6 0x55449b49c99392 0xc7c2aa88a8926f 0xc7a54bc17f063f) (w 0x2fd218fc17f05d2 0x2d260378b479732 0x176a5abc51902c9 0xba45a645db8c62)))) (q (q (q (w 0x27ec1034b4d8fea 0x2f064b38114973b 0x15025e8c51f0a91 0x1542664bdb8a3e) (w 0x259e4b3827097f3 0x1c1a60ac50b0a95 0xd341034c3d8212 0x16940b285210a3e)) (q (w 0x142c28685630b46 0x312e2868206869b 0x158c2d28ac30b92 0x26d262fc5c518ab) (w 0x3e414349b58486 0x6f457d84cb155e 0x2ba2632c2c502ba 0x1522639c0e102ae))) (q (q (w 0x81c14e8233045a 0x1b1c06c82f08467 0x11845748b1d05e6 0x171427d840d114e) (w 0x55c21b83a90b86 0x3bc2f9867c85e3 0x2c7435e80d901be 0x12241d4846115d2)) (q (w 0x86c2a548a7886e 0x15745e68a02991b 0x137c2e885050ab6 0x318464684a49407) (w 0x318410d84a4979b 0x146442e8690991b 0x247e2ba891e90bb 0x2faa64ec9cf0b9d))))))))) (q (q (q (q (q (q (q (q (w 0x271c64e854d139e 0x103c13a86dd0e46 0x1a9c3518911082a 0x269c180880f11b6) (w 0x2fae21b83a9063e 0x2faa34cc17f0d31 0x1744229891f01c2 0x28fc3d64c9f8792)) (q (w 0xf2448f84d9193e 0x1a6251fc4530ba2 0x174427d834d1182 0x2eec3e08bdc869b) (w 0x1b4c33988af1842 0x5fc174849f0e26 0x155413548c18752 0x1a6c4e1827515ea))) (q (q (w 0x30845dd8bdd0bd6 0x230438984eb0ce6 0x38c1d4817f05d2 0x21740b2471381b6) (w 0x10342b1859b1272 0x17441a685c90b86 0x203c610893e869b 0x20f44d9892d0b36)) (q (w 0x1b2c36985c5104a 0xea434c849f081a 0x1a66174817f086e 0x17242068b2b0f7d) (w 0xd3434cc69909f6 0xc7c38982650572 0x1ef421b85d10752 0x99415c8698869b)))) (q (q (q (w 0x2fac4ed84370e26 0x9962e8834d09b2 0x1ef41d48713063d 0x28fc3d18265056e) (w 0xea4070831e84cb 0xd365618206863f 0x2d1a34cc5630b4a 0x1a643f9823301d6)) (q (w 0x8ce2d285670ef2 0x8d426c81bb13a9 0xe1c119853508f6 0xe5c2248523012e) (w 0x14342858aa3040e 0x17142e485a30b4a 0x326c037875315fe 0xea418f87790fce))) (q (q (w 0x1fda119c5750ba2 0x1a6c42f827510b6 0x319211ac7f5056e 0x14d616282cd0a42) (w 0x142c3b3839d1719 0x1acc20e83f11546 0x14d43f98b4709e6 0x1de416285ab0792)) (q (w 0x1c4e3f3815d15f6 0x309c242858f052d 0xfc4551850b073a 0x3ac27986b3083a) (w 0x2bec38989a7168e 0xf141ab82eb02ba 0x1d4c57f82350786 0xc7c3f38c9b00de))))) (q (q (q (q (w 0x16ac1d485750466 0xc7c3de42338ba2 0xa3a119c2650466 0x174426c842918aa) (w 0x273211ac5750eca 0x29e4244840d1166 0x174411a87ad0f6e 0x8d603787ab12c6)) (q (w 0x16fc2388bdb17d9 0xa3c29a8748851f 0x17441e484d916d2 0x328c437428f8eca) (w 0x285c4e680ef087a 0x274453c848914d2 0x8d414787ad0f6e 0x1ea44b183a900de))) (q (q (w 0x99411987a30f56 0x8d626f875e8467 0x137c1e48429123d 0x164c15388f90ba2) (w 0x1744132ca0309be 0x17441328232851f 0x98c24481e28467 0x247c26c87990602)) (q (w 0x17441d483c908a6 0x317a0f1c2e90f36 0x1d841e484290a6a 0xfe43cc84d90e8e) (w 0x17442ba81e30f2a 0x1e5a0f1c78d0f1e 0x78e11981e3051e 0x36c18182fd07e9)))) (q (q (q (w 0xf141e088d901c6 0x1c7c390885f0d42 0x10ac2a28519188a 0xb8c01d82f706ba) (w 0x128c2528c8d059a 0xea4269848d18c2 0x31ca119c4370a0a 0x98e21b83a9081a)) (q (w 0x271c20a840f0c15 0x146c070826591b6 0xc042828263188a 0x244439186a704ea) (w 0x1fe41198801101e 0x20143d9879f063e 0xea40f187ef086e 0x9b42a8853a84c7))) (q (q (w 0x98c15b80e104ca 0x1a9c48882750e46 0x8cc4008301101e 0x20141d487ef086e) (w 0x1ecc3cf831f0ff2 0x10a4448423383c6 0x98e2ea831f0ff2 0xf3441c83f70d5d)) (q (w 0x193432a8825115e 0xea417182e51632 0x1fda132c4530b56 0x285c34d806304ea) (w 0x3841d48265078a 0x318426988010602 0x10a41668b130ac6 0xc7c3fc8505100a)))))) (q (q (q (q (q (w 0x8cc13182b70baa 0x78e0f187b30f3e 0x2a6a119c4d31659 0x2ef2131c06902a6) (w 0x17c08b42658b4a 0x55c0378812851f 0x171413285c8863f 0x6f414e4265858a)) (q (w 0x144c647899487e3 0x996214826487eb 0xfc21fbc5670fa5 0x101c1dc43f18af2) (w 0x243415a80d181a2 0xb8c4b042b584b6 0x101e03181d687f3 0x1d9a29ac5731619))) (q (q (w 0x15e4561458f8baa 0x19361088a4e8b7f 0x22f2357c57715b9 0x15ec63846b38af6) (w 0xf962d583e48e27 0x24fa3afc4df179d 0xb2c44c476794c6 0x1fde2b88bb48fa7)) (q (w 0x1d7e59d855d0ebd 0x216e16584291359 0x12842e4485d8ba6 0x1286165842912e6) (w 0x269c4268b690f7d 0x217c41281db101e 0x55c08c860f0c1a 0x2c8245ec3a9086e)))) (q (q (q (w 0xfac45e87bb0542 0x216a45ec5d10792 0x23062e882a10ebe 0x285c17d82cb12a5) (w 0x236e3b4806f12d2 0x141411a82770465 0x15c43fb84d911b6 0x25a450b48db8ba2)) (q (w 0x236c3df830114ee 0x1bc1d488bd1182 0x1e3c15087f6917b 0x76c3cb48c1917a) (w 0x203c34f885f0ebe 0x216a46dc3a9086e 0x164c25085d30542 0x1e6446d87950ba6))) (q (q (w 0x1e3c15085751182 0x312a250c1e3117a 0xb142e285c90b4a 0x22f63d7810a90b7) (w 0x32427584ef1699 0x54c03581189183 0x2ca428b8a7291b7 0x145e1e480c90f82)) (q (w 0x145c1d484e31181 0x230621d8c328a2f 0xa72250c5170941 0x29b228bc55b0ace) (w 0x5a40f1491f8886 0x81a49fc4a1100a 0x17741658699056a 0x954246857907e2))))) (q (q (q (q (w 0x1fe44a9c80109a6 0x217c41281db101e 0x1bc08c860f0c1a 0x24fc3c383a90792) (w 0x12840ab84370f8a 0x10dc0ab8be901d6 0x1e7a4b9c4a10fde 0x1284402897302d2)) (q (w 0x1d6c2d58a2292e7 0x12844b9893f0792 0x203c07589528943 0x1e1c1d483c9079e) (w 0x254e5058950927f 0x9ba4b9c1210291 0xa84455417d82fa 0x166c178499581aa))) (q (q (w 0x1efc4e18489114e 0x13cc3e0878f0f7a 0x246a178c15701be 0x2c74369840d077e) (w 0x1f043de84370212 0xbc40ab80d50752 0x2dac654836d16de 0xb2c2e88ad3046a)) (q (w 0xf241f5899504c2 0x12840f189950f76 0x74655f81d085e3 0x4f449b815b0e7d) (w 0x2c74353840d0c2e 0x1fe451682ef079e 0x1e7c0ab880501aa 0x13cc1c589c285df)))) (q (q (q (w 0x1aec08b846508c2 0x24fc35388250c2e 0x1f143ad82ef00de 0x1ecc31a82cb14b2) (w 0x3840ab80d90212 0x128406a83a901be 0x1fbc21b879f100a 0x8945ae42ef85e2)) (q (w 0x2dac2e489470b4a 0x10a45b082cb05e3 0xbbc25080d50ba6 0x57424043cf83c6) (w 0x229e1cc84808b4b 0xf3c0f18a7705dd 0x10a4178889e879f 0x354178c5d50596))) (q (q (w 0x78c17784a11237 0x25c45b814c83c7 0xaa43ad815d123e 0x67c288827f0eda) (w 0x2dac4a385c90ace 0x9943d982cb113e 0x128406a80e10852 0x78c1e7878705de)) (q (w 0x2dba04bc2ef0baa 0x22f404b41e38ba2 0x2e12132c4a101c2 0x25c13282a50792) (w 0xa944a584a085df 0x99604b82ef04ca 0x9944028169012d 0x15745d94097800e))))))) (q (q (q (q (q (q (w 0x12345e5823282d3 0x46418e88d884cb 0x1c2437e8617104a 0xea40ab85831102) (w 0xb2c520820685df 0xf3e00c83b6863b 0x5400c800f05c1 0x15762b185c48943)) (q (w 0x9440768a5d04dd 0x24de54c87669103 0x2a1237cc8a10df1 0x5bc14c493f80de) (w 0x21ec232494782e2 0x50460480b090f7 0x252e09a81418242 0x265622480930299))) (q (q (w 0x1c9a4e8c3ed0909 0x1a608c874700d2 0x137458b80570f05 0x17ee2fd83cc93ab) (w 0x50603d815d0281 0x1464268856b1785 0x20f41e9827b05f6 0xb6213dc579104a)) (q (w 0x276e15c82710416 0x216a501c16116b1 0x2082505c16f037a 0x23b250bc0610606) (w 0x43c19548ed8bbe 0xa3e077828e821f 0x2e1a50bc0ef142d 0x2afc16c4a2382a6)))) (q (q (q (w 0xd401880b0945b 0x290604780b0947f 0x2ada24dc17f0935 0x20dc1364a4f8c82) (w 0x183c30688a1104a 0x134c13248378226 0xa5252ec50504cb 0xf32534c55f0ada)) (q (w 0x155c46c4a6d8aa6 0x259e4b3811894f3 0x1cba54dc06b0e5d 0x1c441944ab78726) (w 0x2afe1cd87348e23 0x224447c85631705 0x137c2828b130eee 0xc765f7831c8eef))) (q (q (w 0x257a561c243040d 0x2b6c3b24add8602 0x2bd603284f295b7 0x21ea032c0651335) (w 0x236243dc83d104a 0x2a641b787210d42 0x173a46cc43708ca 0x266c2f3451d8a3a)) (q (w 0x2c5e17d84ba961b 0x2c861b0835d0945 0x2bea2a1c5270a85 0x57c2404b2982ba) (w 0x2cb610b8a469657 0x19625a3c0f90539 0xec45f9465980ce 0xc045f081c48763))))) (q (q (q (q (w 0x2d366418a34838b 0x2d1a5acc1810055 0x80418e4b478382 0x1b5c0e24201840a) (w 0x24c440b41c5904a 0x24c60b08480840b 0x22a224dc49b0fe9 0x5fc1748b630aae)) (q (w 0x3c00c86869153 0x2c143d74b5d802a 0x13bc276870496c3 0x2da60ae87568e0b) (w 0x114c5b48b730fc1 0x2e0e07e875696e7 0x2ea2381c51f0e05 0x95407e879b18b2))) (q (q (w 0xb443d78757185a 0xadc30387f5160a 0x20a427584f10b66 0x1c2437f8631103e) (w 0x2e1e4048b858afe 0x26f630389bd14a5 0xe5c2eb8b690905 0x2dcc5c3880507d2)) (q (w 0x181a529c7c10fbe 0x1eba367c7150d9e 0x26f415b897b0576 0x1b3c5b049bd9012) (w 0x3fc60087130542 0x13c427589bd0d0e 0x1b3e40483e91846 0x30045ba856d1751)))) (q (q (q (w 0x308c2bd868701fe 0xd842c5847a937b 0x5d425484a706d2 0xa843d780e104e2) (w 0x1c4c3798bac86c3 0xd822c5c3e907be 0x2c1415d871904ea 0xbd42c582a10f5e)) (q (w 0x1d8c5d2856916ba 0x1fd44de875701fa 0x13c427583e90d9e 0x299a1b0c8090af6) (w 0x12fc3cd84a700de 0x69c25e87fd036e 0xf8417d856d053a 0x15ec27784ed07be))) (q (q (w 0x1f045c287de897b 0x1f7c1b088051012 0x2d721b0ca530f82 0xc722c5c41f084a) (w 0x1e0414e81bd0baa 0x2ea2367c2550af6 0x1b3c3fe8705034e 0x1b3e2c58b8304aa)) (q (w 0x17542828c27052d 0x72c37c87f50556 0x1be63d7857d09d6 0x464175803f04b1) (w 0x107416983c70226 0x93c33e826d075a 0x9d42d584ef0662 0x1ad433386ff10be)))))) (q (q (q (q (q (w 0x1c2430b84f1087e 0x20f45318335066e 0x1ebc07085830dfa 0x1f7c52983610d9e) (w 0xa72198c4530f82 0x1be43cd8331092e 0x160c37f86fd0dae 0x1b3c3d780e11706)) (q (w 0x162c3e087df0af6 0x2d72198ca5306c2 0x2e942b2833598fe 0xecc19a433787c2) (w 0x1bc38843358aca 0x3ac19a83dd05f6 0x1e6c1c48151066e 0x174c151847b08fe))) (q (q (w 0xcc4402853507d2 0x15ec52983610b16 0x1d5a198c7df0f82 0xcc63ef8331088e) (w 0x1d5c19ac0fd052d 0x2b3c25e43378af6 0x1e6c2b482fb00de 0x10bc14f83e107be)) (q (w 0x20f44968a63066e 0x1bf438386310dae 0x20141f785830e12 0x2e0c4c982550af6) (w 0x1e6c14f833686c3 0x1fac12a83610146 0x13b425a43378fbe 0xfbc1f0436189de)))) (q (q (q (w 0x15ec24b8ba90ada 0x3f421786d70afa 0x1bf441e8a630eae 0x38449f441d8b06) (w 0x24b44978459092f 0x1bf441e8a630e0e 0xfbc1ef44bd8b06 0x10743cd84bd05f6)) (q (w 0x298c217875701fa 0x15f42c186fd107a 0xcc419b87af0fd6 0xf0a20ec7c10fbe) (w 0x103415b84bd91ba 0x23e411a88a110be 0x22a408c87f50c1e 0x13bc609879b00de))) (q (q (w 0x252440487af01c2 0x162e40281570f5e 0x162a333c0e10225 0xcc43f58337083a) (w 0x13ec58243318f82 0x10762eb87f0866f 0x29b21acc3590a01 0x6233ecaf706e2)) (q (w 0x272c14346b58816 0x133414c851f07b2 0x1640e146cf8992 0x27ea0e1c4c9098e) (w 0x2c6a37cc55b0ac2 0x2a12382c615115e 0x1ccc3d3806b01c2 0x11fc5c588be8e27))))) (q (q (q (q (w 0x1c4a3b1c41f0b46 0x54444f8763012e 0x11ec1d185a308fe 0x157c2c84713883e) (w 0x11fc093840b0a66 0x1f8c2e285c108f6 0x25c20f85a30ec6 0x19c46a41278e26)) (q (w 0x2a0454287a5007e 0xa5c0d782aa8817 0x54c3934533853a 0x1d8e04b87a68e27) (w 0x31823c0c2e91511 0x1d6a111c4a50446 0x19440eb489f888e 0x235622383b6917f))) (q (q (w 0x49a46ec0971589 0x111c5c041278882 0x272e2ad8a32937b 0x37c08c8023078d) (w 0x1af442f86c70c2e 0xc661ec83189467 0x294e07f80f705b5 0x55c11c82bd0681)) (q (w 0x299e5a9863c8683 0x15c424684d5098d 0x1e0434e880e94db 0x136c04d469d8752) (w 0x2b3e20883388137 0xf0c01f80230fad 0xfe0898119078e 0x2c6e2b0856d07b9)))) (q (q (q (w 0x2d7616e82df07b9 0x238a5b4c5d716dd 0x2116422871516aa 0x129a471c0970f71) (w 0x2d5c4344b5589aa 0x2dce2728a7296af 0x21a25c0c153059d 0x205a5c1c519085e)) (q (w 0x24b432c4b8581d6 0x2e1e64586df8dbe 0x12aa5c5c3e91835 0x9b40ba8551066e) (w 0x306219bc2bb04e2 0x1e4a5c6c33b06ba 0x1e325d9c7a70146 0x76a5dac963047e))) (q (q (w 0x13325dec8a90aa6 0x2d7a5e1c16f02e6 0x8440e94b5f89be 0x1c24318817b16a2) (w 0x8ca5a8c6ff103e 0x4c4e94bcb8a0a 0x7824e9c17302de 0xc5421f41e186ae)) (q (w 0x1bfc41488d2862b 0xbfc1914bcf8afe 0x14442544af795ee 0x2f6e1ba860a8a23) (w 0xf0a481c0db1205 0xc5a06dc0db075a 0xadc581437b86f6 0xa0456d80d50786)))))))) (q (q (q (q (q (q (w 0x2b6e3b2816d02e2 0x26a60b9816d1351 0x5c35c8aad0e89 0x5bc009800d02e2) (w 0x2c0e0708bbc955b 0x1d925dec0070fa9 0x5c406a80e115ce 0x295c37f4bdd82da)) (q (w 0x20a434a4a578b0e 0x105c2c186ff10be 0xd9c1ae80b68d2b 0x21f456d435d85ee) (w 0xa460a9829090fb 0xa1a56dc0070ee1 0x22cc24c486d90da 0x2fae07e8ba89167))) (q (q (w 0x5bc0b887450d72 0x15ec35c4bed8d62 0x2fce07e895297df 0x179a600c4130b69) (w 0x3122604c0d901be 0x86c10f4c1980de 0x2dd62208b74843f 0xb3a4ccc1531331)) (q (w 0x20a464842cf82b2 0x12245414c1b9142 0x35c0bf88809843 0x159c2de827e9103) (w 0x217c40f8ad48acf 0x19c03081c48b7b 0x232603888c8838b 0x2b5621a82fd1041)))) (q (q (q (w 0x308e1c7841908cd 0x128a616c30f0e05 0x2e92624c4df0a0e 0x219c1674c4b8896) (w 0xe2c32742cf8726 0x11408b464f886a 0x2fe4572486780c2 0x30c065813295cb)) (q (w 0x4d4156813c97f3 0xadc2a988b2855b 0x217c40f81cd078a 0xe5c2eb847a9167) (w 0x2d562468b5498ab 0x836106820b04e1 0x317e20b81cf160d 0x1ebc2ce865b0b61))) (q (q (w 0x319620b815716a6 0xc9c1c580470fad 0x31941748939149a 0x185c472806f12b6) (w 0x1b1c35f8a330cca 0x217c20b81570f5e 0x10dc3084a339052 0xdf41af8c6c8c23)) (q (w 0x31443d6437d87fa 0xa9c2c94c6589b2 0x31ce2118c6c98e3 0x2bb263fc0970f69) (w 0x236a641c0830742 0x304c3d14c8d9946 0x30561d08c14991f 0x263e1c9898f11b5))))) (q (q (q (q (w 0x2d72648c0fd0e91 0x3d657580fb01ea 0x4625aecc8f0f69 0x25e40eb4c8f877e) (w 0x121c11b81a70932 0x5942a484cb09f6 0x31ca4bcc4d90a82 0x147c290885b0856)) (q (w 0x2b445054c738eca 0x17444bc84cb0712 0x68c5d4497989b2 0x1eac4b1897907b2) (w 0x1e34037857318e2 0x15ac0f1815716ba 0x13642e88c7302ca 0x2d043da8c7f0f4e))) (q (q (w 0x78e3da85d118e6 0x1ed24bcc0fd054d 0x2e8c6364a0b8a0a 0x10ac39684230486) (w 0xadc162840d059e 0x55c11a88f909be 0x1ed45ae878d0eca 0x90e3da85d11416)) (q (w 0x1e0461082e714c1 0x1b5c360866d1476 0x260c318885f103e 0x122433d86730ce2) (w 0x1b0628181da85cf 0x464307885f103e 0x192c19c86e71946 0x28f44308a3a91f3)))) (q (q (q (w 0xe2c1c7830511f2 0x55c1738bb512be 0x1eb43d7896300de 0x1eac5ae878d03c6) (w 0x2db425c41e38486 0xe7463642438912 0x174c4de42e7872e 0x1ea43da874907d2)) (q (w 0x78e3da876303c6 0x27845fe887f08fd 0x1d24223815d10c3 0x7261c281c890ff) (w 0xcaa47cc305064d 0xea457449bd80ce 0x3441584a0b882e 0x2d7626f859095a3))) (q (q (w 0x2e8e17d896312bd 0x21b2610c85f0eb1 0x123453684c900b2 0x249a536c57109aa) (w 0x31ce26384c900b2 0x30ea616c5771859 0x15ec1f34c7f8a0e 0x1842f04c9b81fa)) (q (w 0x55c5834c9f80ce 0x2e92583c40d0712 0x1c3d34ca587de 0x15c04781469957) (w 0x11c44304caf86f6 0x1ea423a847706fa 0xd142164475960e 0x11d623a8caa88ef)))))) (q (q (q (q (q (w 0x21863d4842105cd 0x326a583cb3d0f45 0x1d2417282a7064a 0x2ed40378a331662) (w 0x1afc4728b070f1a 0x10341c484670d7a 0x55c0f183ff06fa 0x11d43d9857310c2)) (q (w 0x206e21b881a9467 0x5240a780ad0749 0x1d24412881b01d6 0x1e9c21b84630d76) (w 0x10341c481571466 0x2184229835f06fa 0xd7c2168401068a 0x78c43084530b56))) (q (q (w 0x2182231c4750f66 0x16743f6481b9286 0x2046408860a9287 0x522094c37f0251) (w 0xe94200814f015a 0x3ac3a4812918da 0x114c1af837d12b6 0x103423386c70c2e)) (q (w 0x2b643081570712 0x1e3423a8b730f65 0x2b63d1881b015a 0x3d2094c35f08ed) (w 0x1d2406a815b173e 0x2e9418b80eb0226 0x1d942c68b9107ba 0x119c36386170ae6)))) (q (q (q (w 0xf7607e87a286ff 0x7cc5da44778e92 0x32bc0558b410346 0x14bc29f815b028e) (w 0xadc1bf86bf11ca 0xf9c20083a511a2 0x119c35e882908ee 0xe2420684630a72)) (q (w 0x114c0948c6d07fe 0xdf40f185ab10c2 0x11d43d9857306be 0x55c3a480ad0f4e) (w 0x14a42e240ab90c2 0x113463640ad8b8e 0x2141b541298896 0x1e042738b42810b))) (q (q (w 0x30b20f9c81f14e2 0xddc191437d89a6 0xdfe21c838b0b9e 0xe96023845b150d) (w 0x1172200c15b17e5 0x51222dc4390716 0x1c4376811d019a 0x33604889b514ca)) (q (w 0x1bb2231c0731491 0x81c12f8463141a 0x11fa066c765019a 0xf0223ac4830156) (w 0xa6223bc0df0fae 0xa662bd825d01ee 0x2ad2109c213093d 0x23c059447f8102))))) (q (q (q (q (w 0x14be45c860a89cf 0x12da29ccc9f0d01 0xbda25bc48d09ae 0x19f201ac03506ce) (w 0x10dc43d436786de 0x13745f285f889af 0x14fe0c981b7053e 0x47c14e80990289)) (q (w 0x154c64545c584b6 0x1b5c41283d3079a 0x155c2a98b6287a7 0xa2c2f6467d878a) (w 0x307a2f6c25504fe 0x123415a8a1504ee 0x33c1da85650016 0xad607b8286819f))) (q (q (w 0x1df4264829d0706 0x15e424682550022 0x218613c86849037 0x206c2f680c3142a) (w 0x33c2b782b1055e 0x33e12a848d0af2 0x129411380e50505 0x12340de82070336)) (q (w 0x17b6067801704aa 0x17b412a80c30539 0x89c14140c38af2 0xfc2113c19b094a) (w 0x30c1138207056a 0x17b43be84c90706 0x15e40088017019e 0x283a061c255091a)))) (q (w 0x2862067c19f0d0a 0xd1414182070772 0x129414386850a12 0x128a143c009033e) (w 0x141434c80ad177e 0x15e40e084c90596 0x56c48d0bba 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,991319),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,1787940598146211846),(21,130868728892618215167950853),(26,1613965),(31,841883855432555728651830951956),(45,59847953106111429574983815),(50,1261037035473600517),(52,10330933372885829681172),(63,62871706577752443080212613),(66,8707854109071898083461),(68,1711436586065633325),(70,5517483923390292974702977630666758),(75,2072663),(76,113260906021007),(77,76473819464162810965336226),(81,1026920227353051177),(84,66525017374773),(85,121510062096436),(86,5132024103726016549495050066780292),(94,18924920853),(97,8560329707621518319763),(98,224853684822022),(100,11342266455),(102,34563579167372203142845633834807074868),(103,70126147164348934111248517),(104,14363025563),(105,118209647992979),(109,186923151171603),(122,609136322985817104540134269060),(129,117659959279767),(131,136901480063111),(132,15827783850135919452181),(133,92915846799412),(135,1477224662806306837),(145,1126021967399051411),(146,66498963705999737574637701),(147,9445872500154771898583),(148,8228216242956611608628),(159,8228238752157246062732),(160,68007944116079295816859781),(177,8781695141208258961583),(178,9187550532977523703905),(179,13691822245),(180,124806919282838),(181,10773348932546904498180),(190,11363433067675876753413),(195,10773132750418941878276),(196,10773348923201055662084),(197,10773348927599370608644),(203,1153058409308151977),(208,810742502202318980),(209,1121523314164293729),(210,4624934149143260406514033687306398),(213,477405752441757702),(214,161635054706694),(217,1108012515215138985),(225,609138438975003871658447847592),(226,15237474529527617355785),(227,1035923583082487942),(228,15436669071),(230,229252738285621),(231,1711554783766782029),(232,122112428730973285739954184),(237,186923755388948),(240,180326148710470),(241,136901278269492),(244,1107986125593821207),(245,4612235516962333753426),(249,1032479473264899399398927777870),(251,1387164214124453908),(252,26374651948),(255,1724939137335443543),(256,1153060607593242805),(257,11363649245956354228265),(258,84633883999871256225906696),(259,102266259734690),(262,1387137825576951828),(265,13134568224770857869357),(270,414376247842471944),(271,1031448572636569773),(273,71335183677961894102368397),(275,70126147164347284642439316),(276,1067474069577007252),(281,129757876101284),(282,139104932896956),(287,180325276221481),(289,3800484181234002763814),(297,3911115115426409390098),(300,387322213545590788),(305,216195324518236177),(306,8707903660211597377704),(313,414368551261093908),(314,3547445),(317,1022608294705032921024213737494),(323,2743307479509505011115117050750410868632207493),(327,1261055727171272711),(328,153934379515921),(329,101167352037526),(332,968375087236694163),(333,1589797059492626440),(342,76170444013856571874508940),(344,1108009767241474203),(345,14966907031),(352,1139547059999326328),(354,139100905914530),(359,3579082714453471658001),(365,887298196832829572),(366,896305396087570564),(367,950348591616016516),(368,124804368744580),(371,1013429776953016372),(374,228703116754952),(375,66526963752980),(376,9335079445719279796372),(379,13691822212),(380,15302434948),(394,32040076422541273759072332),(395,126457663250566),(396,1035947224662728838),(398,9445872497403442348194),(399,436900846270488596),(402,1477290084553752584),(408,876630),(409,1567320846489067599),(410,9076766459352336187551),(411,940927525705320017646215143444),(412,1837526928123871308),(414,923326993851793540),(416,4612122892333006225416),(417,932334193106534532),(419,477434893191184428),(420,986377388634980484),(421,6789217039385266790497),(422,609136625549358421578964369570),(428,1639370194458026028),(430,7268809886546642665604),(432,196819762864198),(435,13209409044479287631951),(444,1117016417478754424),(445,126457864577158),(446,127008962699471),(447,14094789720068594458692),(466,36573585130572132519051271),(472,188022797295635),(475,86871217586308),(476,119861130453138),(477,9335115471767049961634),(478,15237560097920940130325),(487,8043708269821393158276),(489,124832438024648248009474088),(490,154486887186452),(491,213856219611140),(493,229254952878133),(494,968372886602702900),(495,999917878962077846),(498,9334935305786890158132),(504,1040432131183337622),(506,77380587552798587014054061),(507,138001058816150),(508,1878109350535798804),(509,126035128804232467466305562),(512,67103315912816914985115793),(515,1333091880732508167),(517,4464499408394571218964),(526,1157563659410440288),(551,881501563282706316697627066372),(557,193520556802127),(561,7674638261117061832837),(567,68727597735989),(570,77379554490087313092378676),(571,841831266642830606724032012294),(572,12987985061900783452168),(575,7637744775168666099857),(581,32040039506533477794332678),(583,9224480048822248685746),(586,126035018155287723565793317),(587,66524010586144),(589,107602810147447198309589033),(592,124809201172684),(600,136904298651817),(603,1139537714687090857),(606,12545173129389287055380),(609,1013422079700361366),(613,1071984270166769830),(615,229254953050189),(619,15238595925285077114912),(627,62870636594538024132509831),(628,1711436585126060123),(633,224855966539780),(634,1153060608667254845),(635,1603336999258103813),(636,117661570228375),(640,1639370194458083372),(641,110025384225213620800815172),(648,9335083949870273822884),(650,1139547611433074872),(651,138000991568022),(654,14094960856854770204750),(659,131407076245678),(663,7708197100478448979469517422428209),(665,74962477438448973733290134),(666,1139547610023649464),(667,9150301218121834332280),(668,3911115110478942191625),(669,1720442134777831503),(670,186923755388981),(671,9187518980838741319813),(673,77379960363500629302575278),(684,1927607717301207090),(686,1153060608063275196),(691,9482766002593493065876),(708,1031436478075805861),(709,824257695909240929),(711,1139538264174731440),(714,37480611550193828399530060),(722,9445746397716005126303),(724,138555311210682),(731,1711498158918041660),(732,37783433323425291303231529),(733,1711436585126035509),(734,1878056576125272100),(735,1044962122311065775),(738,609128765908023778923649351824),(741,1878062074086178866),(748,563008233779347500),(749,238047019188260),(751,216055242866692),(752,218254266122244),(753,563000534983155732),(754,26106216492),(755,222652312633348),(756,3318039),(757,224851335888900),(759,15385147558008749203476),(760,1711498158918287452),(761,234215219377782788),(762,1477240606530576454),(763,477410151226507282),(764,1121496924677243028),(765,4501501001627026997318),(766,3219725),(768,3350797),(770,3547409),(771,23891632229),(772,180326417072145),(773,477431043759636524),(776,4612122918174616682528),(778,3514649),(779,3547417),(780,3318043),(782,3252517),(783,1477234008789229576),(785,3350821),(787,3252519),(789,3350823),(792,3547433),(793,1265559329550417942),(795,3579082725450399875080),(796,732948758531360015135107252228),(797,74357498236005667501957255),(798,26575978540),(799,27112849452),(800,27448393772),(801,14905203422929881440260),(802,1751958535203831884),(803,1769972933713313868),(804,1806001730732277836),(805,1824016129241759820),(806,68177036410929),(807,3579060206902641426454),(808,32040334447247783507410948),(811,136349106503689),(812,180326685523973),(813,490950640211165228),(818,3547457),(819,153935184920598),(821,3252551),(822,1333121018059104264),(826,810740300292784168),(827,153934379614228),(828,188022998622278),(830,12544240871071811928084),(831,3318097),(832,1783483732595425356),(833,3318109),(834,1044961022799282325),(835,80273342496875),(838,756685010740740136),(841,9187586561774072807608),(842,563016481123344404),(846,486445391383609431),(848,3449175),(850,68725987008582),(852,1026900988382969956),(853,9076843046387410395302),(854,1134987379439861884),(855,70126220933327874010955926),(856,963850593599782998),(857,67103315980377507874783391),(858,619037123143192010986097950867),(860,100065357119620),(864,901327955542047014129838358548),(865,3514721),(866,1035908187637710950),(868,1008886589873487968),(870,14564376673),(871,4990047236500344329187015058145446),(872,3481957),(875,3383655),(877,186925366075460),(878,3481959),(879,197369115754501),(886,810728206269186100),(889,1121523316177961144),(890,1860053722890649650),(891,1040432681274671254),(892,135802304028831),(893,940903649198873077202123989084),(896,563017031751532604),(897,9076843046387611984070),(898,235851082809364),(901,66524480405536),(902,107605761594952351419375652),(904,360326455244275720),(905,10604380193),(909,3137857),(910,463926292795129878),(916,93091199274966624147505158),(920,762603102947862040828394504198),(926,1121523313090568342),(929,9076766473643772076103),(934,7932928714643804045462),(940,186925366157403),(943,139104932896952),(945,139102583685172),(947,14093861967550038523948),(949,68915560935102388437680265),(950,1117012568181407864),(951,1153052362061512813),(953,9224493560170953719986),(955,9445872513349582553256),(957,9187523506980571766953),(958,8560329705973257527462),(959,188023401308247),(960,195720318345317),(961,8560329705973257527465),(962,7932928714643804070023),(964,1013422626436186257),(968,9445804950009323200717),(974,609136020754357694537386868870),(978,544968543817842708),(984,1585320400517701664),(987,1035926876180766772),(993,1139534412930908308),(996,846783026873813153361980653572),(997,6789217068525546537093),(998,180326282944580),(999,1607807609510068232),(1000,846777897163571333),(1001,139100570427539),(1002,1116972980930379896),(1003,3911083585281550499844),(1008,9335065933273747808416),(1014,1878069772278227021),(1019,139104932913336),(1023,871547268379142867151990652960),(1027,13691822217),(1029,1603468391099367460),(1031,1540287703718486098),(1032,6936846558870618714407040178552876),(1033,3579091732647238598664),(1034,3579091739244308365320),(1035,1107986675685302422),(1036,846777897163497605),(1038,32947139744651717431099436),(1039,3416421),(1040,3468379737510031573000),(1041,169328817643570),(1042,3383639),(1043,2810185),(1044,3416445),(1045,37783433305411993916112928),(1046,563009333559541792),(1047,37783433323428041827393568),(1048,923346238124015764),(1049,2810137),(1050,1013432525396541492),(1051,28412966764657727915606036),(1052,186923151450132),(1053,1139547610493419735),(1054,3383679),(1055,6936791011218947203212),(1056,1153060609405583580),(1057,1612349146651205702),(1058,4612231013362706186300),(1059,2891897),(1060,463926293131091990),(1061,209460992016416),(1062,1153058409375260853),(1063,7674624745369370738828),(1064,4501501003276764282912),(1065,1724931989905735712),(1066,188571747647508),(1067,3121461),(1068,4058747622509366665298),(1069,1153060607593136290),(1070,76473745596118425104982184),(1071,3416405),(1072,8560320698773130354837),(1073,1139538264443338948),(1074,29319919527919614859722784),(1075,153934245396487),(1076,210015110414430),(1077,3449173),(1078,77379554481079015601078406),(1079,1837528577726980174),(1080,1720443784515035223),(1081,2629913),(1082,3579082725450399875092),(1083,2892085),(1084,3407993),(1086,6789135974591974047796),(1087,9445746394417134469172),(1088,3726634145196720521235),(1089,32039855025576994014421010),(1090,1824016129711661132),(1091,414368551261077512),(1092,1445688469291827220),(1093,121504424468540),(1094,1112492474403037332),(1095,229256563826765),(1096,1153060608197492924),(1097,1153058408905760952),(1098,9187514495383337353363),(1099,1153058408301519029),(1100,103366442524819),(1101,126037453499358650271760452),(1102,193520556802065),(1103,1117016417613045880),(1104,3416373),(1105,140754468577468),(1106,1535760461839237140),(1107,77379554490089513927573649),(1108,454917441991286804),(1109,1139511873076895892),(1110,828762948495548566),(1111,3514709),(1112,9445854497302006636713),(1113,1032519373351505834278006464532),(1114,3449209),(1115,9150409306713055330424),(1117,9445872507302470000848),(1118,98967388610612),(1119,6003855717100833886795367161331716),(1120,32040039493017731109896198),(1121,9076626847212990808115),(1122,238047824592932),(1123,186921540542484),(1124,70126220762169645747806343),(1125,1153060609606820021),(1126,8191340745017036816526),(1127,68727597662268),(1128,208915598639164),(1129,208915598770236),(1130,8302039254093500825732),(1131,9076816018191838306482),(1132,106389973568538350619058208),(1133,18790645777),(1134,1139530566855147724),(1135,4095654622005155184716),(1136,1724930340168548374),(1137,16980295862),(1138,3449161),(1139,1783483733065326668),(1140,3579082725450534092808),(1141,3579091732649788833800),(1142,732891332378140449311146688516),(1143,103915996954786),(1144,32040076400018327283007504),(1145,1107986675685048467),(1146,1878069772278267964),(1147,37783433305410893599178784),(1148,1477237307189821447),(1149,828762948898160788),(1150,2793801),(1151,12987985061900917964832),(1152,139102919516319),(1153,218256615055366),(1154,4612172457768705720352),(1155,1603340847750471748),(1156,1878060425020145732),(1157,414376247842488340),(1158,9224412492627606724791),(1159,3121495),(1160,3514711),(1161,9187302802008508219542),(1162,1139511873076895877),(1163,14021128846212858519629),(1164,208915598770268),(1165,9335079445719279796245),(1166,270242368068960276),(1167,9150598493085333971064),(1168,4612122917624860950560),(1169,1153052362061512877),(1170,77380550686333686760734924),(1171,833265998501306502),(1172,32040113316021720032788484),(1173,3121433),(1174,3514697),(1175,180325276237865),(1176,9445746397716005126289),(1177,1153058409375268966),(1178,186923755470868),(1179,945892579987621591870049976352),(1180,186923755470930),(1181,1878069770264805436),(1182,14020088513049064480837),(1183,66523205206036),(1184,1153058409173934249),(1185,229256563712077),(1186,1531349229846102036),(1187,1107986675685154966),(1188,8389402677),(1189,37388999907752435237147534172206727301),(1190,68725651185684),(1191,8389361717),(1192,67101803230257777208451222),(1193,67101729398244386517729425),(1194,180326685523976),(1195,6652892822303616835679901888675848),(1196,32947139744651717431099453),(1197,153934379614230),(1198,15302434981),(1199,180324605132841),(1200,1878038432035807252),(1201,125356405727284),(1202,58277069234182),(1203,2213847999418753777672),(1204,15302312005),(1205,3579082725450534387744),(1206,12215287829),(1207,2924873),(1208,186926976696388),(1209,999919524538212502),(1210,12545173116194677620756),(1211,66525822763076),(1212,7932933216593492828311),(1213,1121499673590669445),(1214,92370050818182),(1215,9187586552425472237727),(1216,1261055727171174407),(1217,3481929),(1218,1333121018595975206),(1219,8707709976289488437393),(1220,180875166253076),(1221,1121499673590669476),(1222,11275468809),(1223,436899743537463313),(1224,3579082725447983857672),(1225,136901480063126),(1226,8301967166263765680273),(1227,3726679203736405557328),(1228,3468379737510635552785),(1229,1261037034869424133),(1230,309517049787051106309339398148),(1231,7674638263316085088398),(1232,963862685744357416),(1233,9076626847213795205143),(1234,2810153),(1235,136904834859108),(1236,127558718431395),(1237,1697883450549518372),(1238,633901773084911518939671339176),(1239,1153052362061488304),(1240,162730942472230),(1241,227056332455986),(1242,7674633752569565028488),(1243,123157517148213),(1244,136904701649080),(1245,414376251064090632),(1246,180325276221445),(1247,9076811514592278274246),(1248,972895730301067411),(1249,1837526928593756238),(1250,9150598490336890331256),(1251,1387137825308483604),(1252,4990064567963310287404147288637574),(1253,1130522268155822230),(1254,3984951637364395507720),(1255,499956189527375916),(1256,77380403053827703919214752),(1257,1108013067185864867),(1258,75264155684703895750516887),(1259,1108001519159402646),(1260,1612380483202375778),(1261,11807303344999421444116),(1262,1531274456344436807),(1263,12544812889799420968980),(1264,9445746394417134690464),(1265,9445746394416664912032),(1266,1121523315909525688),(1267,8781442908838572581009),(1268,1107986675685277719),(1269,123709890871443),(1270,8302039248048468779060),(1271,1040432681274720431),(1272,66526292525078),(1273,123625283092460846325055492),(1274,8117504253864033755205),(1275,9445746396616224669841),(1276,9335065932173967360145),(1277,1126003273486450847),(1278,846777897163235461),(1279,8117414171977224282260),(1280,309517049787051110161522548757),(1281,1139534415682830481),(1282,1022418282630906004),(1283,1040457422433992870),(1284,8523224525002509566087),(1285,4612122919274128080916),(1287,8449437547608159715461),(1288,9076874545743393079471),(1289,1612349146651205670),(1290,1040432681274744982),(1291,51682885238791),(1293,67102172214685994126139542),(1294,8301827554674377588872),(1295,8117414159882596286597),(1296,139104999973045),(1297,18790662161),(1298,1139540462862303355),(1299,1531268958047600649),(1300,762648444787333532176175505428),(1301,138553766936645),(1302,14906410421716219404320),(1303,1333157302144147492),(1304,1139540462862303411),(1306,558504632004280364),(1307,544996034964373574),(1308,544961945942654984),(1309,186923487027268),(1310,193520556793888),(1311,7674732831760427630725),(1312,62870046294216368882516103),(1313,8191322730618527293575),(1314,186923151482948),(1315,162730942472228),(1317,477410700512370694),(1318,180326685605929),(1319,499957839600140332),(1320,1585335794821365792),(1321,7932987261437885997188),(1322,208915598762076),(1323,68727597793372),(1324,9150431836806961201300),(1325,10920657159013529616391),(1326,9335092958717722132648),(1327,1333121018260430853),(1328,4575283472122610548780),(1329,25636462686),(1330,7674638256168252850309),(1331,119697677108564914904727584),(1332,116010826260646),(1333,14094852772111974023247),(1334,5192913424614001442187910292619424),(1335,15385134053259932745778),(1336,195719848542244),(1337,1121523865061089449),(1338,114859759342597480693211168),(1339,139103590686901),(1340,1540284404713701427),(1341,1612345298024325127),(1342,153934379614213),(1343,544994935318528068),(1344,66522601144340),(1345,108211847827261846859669536),(1346,66522601127944),(1347,66522601144328),(1348,1603340847884836932),(1349,1603336998922854436),(1350,32039854985043494635094020),(1351,1837536275046449228),(1352,544961945942671368),(1353,210015110160455),(1354,1612345298225651719),(1355,3726611635445726257172),(1356,14094897806459651350560),(1357,12214992905),(1358,108312969494662),(1359,107599010086635118155767844),(1360,15089670863666976956420),(1361,1026940575633997924),(1362,10920963408737201324040),(1363,3088713),(1364,14094897793815267631136),(1365,1585320401457242144),(1366,16510541987),(1367,70126220757663846895992982),(1368,103912238424156),(1369,11363649242107861958661),(1370,7637744768021773295756),(1371,100065222598737),(1372,9334899274795613192337),(1373,1139514072368562335),(1374,1121514516997644447),(1375,1008921229388414992),(1376,13208332681418425835527),(1377,837766849014022289),(1378,981902380337037398),(1379,187471430713385),(1380,75264044833085625088704680),(1381,454914145738424328),(1382,208919893876828),(1383,123315045764145496264917068),(1384,1108009767509909659),(1385,139104932700341),(1386,3579060206900091207688),(1387,1771072099553707737096),(1388,1585335794821480480),(1389,14362632313),(1390,1477237308465381417),(1391,138550679707741),(1392,186923755429908),(1393,7674633752568625479820),(1394,609136625549358428175966994583),(1395,1139510223473770644),(1396,3579091739247663906836),(1397,69823657410009289765077124),(1398,7674633752569565028492),(1399,1603350193599430733),(1400,99143944944950097314693188),(1401,812187196989031197201966596102),(1402,1842020079101992969),(1403,13209345994085242626116),(1404,175925887344657),(1405,9335065932173363380383),(1406,1783494179029753934),(1407,1139536064882180192),(1408,186923755470853),(1409,186923755151401),(1410,1711436586065690677),(1412,193520556818449),(1413,101167352037399),(1414,122414069651370854932611078),(1415,1139548160517742812),(1416,1540353673946349638),(1417,1153060609606852828),(1418,563016480049553468),(1419,1612398075388420134),(1420,762647537207507091267726516244),(1421,999917878962077875),(1422,29319919527919614859411478),(1423,1603411766250586180),(1424,1044961022799651021),(1425,1333122117302255623),(1426,1044961022799421613),(1427,140754200355000),(1428,1139534415548506271),(1429,77379554490089513994674321),(1430,1333125416306974761),(1431,8486258947369778995240),(1432,1153058410315161784),(1433,1121526065091354820),(1434,52896666541324006669254792),(1435,6752265023136403062824),(1436,815243901531111464),(1437,1139547611433050296),(1439,74357424237336549335089320),(1441,4575283472122610548773),(1442,9445872504002324045969),(1443,9076838516396282601607),(1444,3800421137434477248532),(1445,1035925232349929606),(1446,107598973215669368933294132),(1447,1031425481885761669),(1448,13909308957866978517030),(1449,14020966716625668907040),(1450,1121523316177797284),(1451,945861454206631246657414242398),(1452,1072086601907026440054445768709),(1453,66525151657992),(1454,1153058410315161816),(1455,75264081897717705106325636),(1456,14020336212679850819691),(1458,9076770979996205965462),(1459,36875853429412795251048468),(1460,136904701649112),(1461,140754468692149),(1462,197367035363369),(1463,140754200355032),(1464,1153058409308528856),(1465,136903694672041),(1466,74357239927539943622721671),(1467,9445746397715736666272),(1468,8191327264457945768071),(1469,136904768757975),(1470,1139538264443338916),(1471,8560320698774405283972),(1472,175925887311889),(1473,210022761750653),(1474,1107986675685302295),(1475,727939876666342372480336977925),(1476,74357129229057803783684231),(1477,1121520016703291561),(1478,71335183682453949998563502),(1479,9224385468831423414426),(1481,1121523315305283753),(1482,9113736533432499347620),(1483,98967322140813),(1484,188567720722440),(1485,923334691372802184),(1486,75564800503422440938160287),(1488,1062977070777794597),(1489,12102091042481993318441),(1491,1139536614907412668),(1492,968374537145335958),(1493,126035018141776923609833493),(1494,126457663250599),(1495,8523224525002509721750),(1496,1139536614974103716),(1497,8412679160297299820596),(1498,12102091032035827777588),(1499,1139548160517439581),(1500,135252279746723),(1501,1477228511097069575),(1502,1116972980930379863),(1504,169876023050248),(1505,1108013067185733795),(1506,886464203846024866999950450725),(1507,14832672933),(1508,887308094182588581),(1509,139103724937380),(1510,633896635297792662644333117608),(1511,68727597793340),(1512,9445777927860393730224),(1513,1040457421293019305),(1514,563010433071169568),(1515,3911146642273739571244),(1516,1878069770600349756),(1517,3911137635074149244972),(1518,16979877909),(1519,188022327394323),(1520,188023401275411),(1521,1044936280432255139),(1523,154487692648470),(1524,423386195876298772),(1525,968374537145335967),(1526,734167012603887702),(1527,1112507315259490436),(1528,161630893957129),(1530,1540287703248683030),(1531,1878069772278186061),(1532,846764701010518156),(1533,75264155684703894810968198),(1534,1153045214564819104),(1535,1711436586065559597),(1536,1711436586065551420),(1537,8523409190731656716435),(1538,210014103625815),(1539,477433793142685740),(1540,27179261958),(1541,1585320401457225760),(1542,1697916439925325892),(1543,1121522215793647785),(1544,153937466523655),(1545,139104932520105),(1546,9445872504002122743953),(1547,1071983720276615337),(1548,153935184994326),(1549,15385147558008749203492),(1550,1008926177124515936),(1552,229256563826779),(1553,1585335794821341216),(1554,8560118009301034123397),(1555,1153060608667254963),(1556,8707908163811694452869),(1557,262472608284899501991146864644),(1559,8560329705974398263431),(1560,762659319474213650280250245124),(1561,3911115110478472429574),(1562,123706333732904),(1563,841831266126312761059641966596),(1564,141304224202848),(1565,129757876101316),(1566,13909322466470126084117),(1567,10920927384338698674184),(1568,1639370194458083389),(1569,3911164655021572136980),(1570,115461750888668854173417566),(1571,4612163449471147540541),(1572,1121522216464916676),(1573,9076784491345179041942),(1574,224857241919541),(1575,123709085491332),(1576,463926293131092009),(1577,9187491977934352736390),(1578,9187491980684071469263),(1579,828762947891486855),(1580,162738928484393),(1581,188023401332823),(1582,13691822229),(1583,114860497212376374477168672),(1584,71335183677961894102401192),(1585,208915598770267),(1586,616564566134394709730367275049),(1587,1135026966690889852),(1588,1035947774888738918),(1589,1540353675020132434),(1590,981897982156111924),(1591,125909249401001),(1592,77380440041898038435152040),(1593,609138438975003871658649239729),(1594,101167217795220),(1595,1044961020786090148),(1596,12544200338675702603813),(1597,125907236135081),(1598,981897982156013608),(1599,127008962617540),(1600,10773132750418941878293),(1601,923334141617102993),(1602,12080889877),(1603,1116994424695840936),(1604,15034163287),(1606,224868918501382),(1607,1261059027585204232),(1608,968374537279430708),(1609,1135044007711547516),(1610,222108462850101),(1611,123157382692885),(1612,1603338098971279396),(1613,8191322758108935544991),(1614,115456917242673516021121068),(1615,26642366473),(1616,108209708004950944006864902),(1617,27447697414),(1618,74962477623119650951454870),(1619,119696200490826643832160324),(1620,119860593524918),(1621,117659824758836),(1622,1040432681274720425),(1624,828762948092813447),(1626,8264965591174996852832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30c05680970d61 0x67c3428ae6815b 0x2b612a848d015a 0x2f5215ac16d1795) (w 0x1c3f7843702ae 0x20a462f860a8bbb 0x10e437f82bd10be 0x2f542c187010866)) (q (w 0x1f8c3ec8157082e 0x17762ce85dd0fbe 0xbba15ac2b50f15 0x10dc4048583187a) (w 0x2b440687e50fe2 0xb72056c5dd056a 0x58c0b781c1050e 0x12342bc84c9098e))) (q (q (w 0x89a0b1c0c304aa 0x954246819b0d0a 0x1df402b829c844f 0x95424685790382) (w 0x14a44268bbc8383 0x70435882db0946 0x7060b180c3091a 0x3c20183ff08f5)) (q (w 0x147c294852b0ade 0xa0c05683ed055e 0x129434282a105ea 0x7040cf80cf094e) (w 0x9542468579040e 0x2b611381630a32 0x14941f884f90ef9 0x95424680ad037a)))) (q (q (q (w 0x7a44f840ad82c6 0x14a417d884d0f0e 0x5bc3b88bc3094a 0x15e40b180ad02da) (w 0x1c22056c255091a 0x1a343ea85810bb6 0x58e0378b5a819f 0x7062bc83130c75)) (q (w 0xb6c17a851f001d 0x14a442680ce83d3 0x129c2518175033e 0x89c10388d703d2) (w 0x131c5e181a7037a 0x9542bc84cd17a6 0x123405681c10186 0x3c46b834c819f))) (q (q (w 0xb740cf84a705ea 0x30c12a8579044e 0x33c187848d0382 0x26a45bf40ad815a) (w 0x1234056800d02da 0x3c17a8510815b 0xb2414140c3833e 0x15e45a340cf8336)) (q (w 0x89e07f8a0883d3 0x2b2143c0fd0e8d 0x25c3c940ad89a6 0xd3665587b28593) (w 0x13e61748c0d0b0d 0xfee1d5841307f5 0x144614e8c870525 0x141461d8bc71795))))) (q (q (q (q (w 0x176e1d189308a4b 0xefc3b286fb0505 0x5b40b880d501c2 0x2f5a0b9c2e302e6) (w 0x302c23084650822 0x30241d681da8bbb 0x19c30d862107ae 0x11dc1e345ed80c2)) (q (w 0x24641aa85f488ef 0x24b437f882903c2 0xf122fac57f0e0e 0x47c0a5463b914a) (w 0xc6602b83188d33 0x280a37dc15f1329 0x134c381481b8852 0x21ee1d98b748e07))) (q (q (w 0x3d204dc55b0135 0x13b452740f58aee 0x22e60ad8952914b 0x193a1b2c3651719) (w 0xba42de464f85fa 0x98e11e82628b7b 0x1b3a0aac155131d 0x1bc0e246cf8af2)) (q (w 0xb3e0ac82ce838b 0x22ca498ca5514cd 0x298c62348b381c2 0x263e07087b492a7) (w 0x16ec60d84fb1741 0xaec41482e3077e 0xab4110813c8b77 0x5746424221972e)))) (q (q (q (w 0x27c62758b60932b 0x169621084430b49 0x2be2501c93b0dfd 0x26cc19c4a09857a) (w 0x3bc07684f30be6 0xce427584f1160a 0xe5c1c344f189e6 0xce421d851c8be7)) (q (w 0x1c02378ca8f0de2 0xfcc2da49b3882e 0xe5c5514a0d8b3e 0x175c4fb4a19873a) (w 0x1ec61c787b093ef 0x21e043850f06d5 0x15ec00880f70f39 0x1e7626f8b7a8a1f))) (q (q (w 0x1d52519c3a315c5 0x5743aa4a49888e 0x295604b87dc949f 0x10a41ce87e118d1) (w 0x183a533ca551202 0x299c3aa4a8f9166 0x29242ea84290902 0x21a2524ca55149e)) (q (w 0x81a1b9c37306e2 0x293e2b5825b18de 0x1a043eb8c9f11f1 0x23e61d583ad15ee) (w 0x21561d4885517e9 0x322533c0fd0eb9 0x1f943d08ae39012 0x1e8464987a11716)))))) (q (q (q (q (q (w 0x2be6619832695cf 0x3ac38e89ef1005 0x9fc0ba88ef102e 0x15d43c580d50bf2) (w 0x78c12a82a10fca 0x26e44014b078ff6 0x2b8434b898315ba 0x2b9c3fd8a2b160e)) (q (w 0x78c15083e90fca 0x279c3ae4b078f8e 0x8dc11e81a70e82 0x23bc0ec81d51422) (w 0x3542fc827f02ea 0x2094306862d022a 0x2b44018b8517ea 0x78c1508255160e))) (q (q (w 0x1bc3e385750f16 0xfa43f283a915ce 0x2fd44198c1893cf 0x262456e48338752) (w 0x271c31f49898752 0xea41e686a704ea 0x10ec2454a118602 0x3bc0768a110917)) (q (w 0x179c07089891066 0x3b4077898905d6 0x2b9c40488031066 0x284607083e90fca) (w 0x169463385071799 0x2b9c0e585d70746 0x284424684d504c2 0xa2c45c4b0793ce)))) (q (q (q (w 0x26e428f89230992 0xe6422485750bae 0x1d043ae8b070733 0x13543e3878b02a6) (w 0x2c1e4f38a11091a 0x5743b984090249 0x4ec11080d10562 0x68412782b7006e)) (q (w 0x2e5c112826f04e2 0x10345aa8b3302ea 0x217c1e2883905c6 0x2c1c08c860f1142) (w 0x15d40e58a11091a 0xea4573806f0f8e 0x38413083e90fca 0x28ac54b40d193ce))) (q (q (w 0x279c07080d10ff6 0x2b9c1f487e50752 0x1a6c2aa88c481a3 0x4960bf8b031152) (w 0x27bc47742b181c2 0x78c20e88968813 0x2b9c3e384530562 0x2d72462c7fb01a2)) (q (w 0x114c06888c5083a 0x1f2a068c7c70aea 0x2e3a20ec255053e 0x6dc36747cb8242) (w 0x185c36384d68d9f 0x10dc55548c58c1a 0x2094513867893cf 0x279c35e86bb10be))))) (q (q (q (q (w 0x1c40646798752 0x462513c0d11423 0x289c3f888c50cf2 0x289c21b87f08cf3) (w 0x146c20781f2952f 0x203c42c8c510d3e 0x137c40187fb0912 0x1e8450883a909b2)) (q (w 0x1a4c51387f1086e 0x78c15085750792 0x7ce5138a110f8e 0x263c0ab8a9717d1) (w 0x7cc1308a270fe2 0x19e42078c3290b3 0x183c42f83c51072 0x1bc08c80ed01de))) (q (q (w 0x20244c7885902ae 0x98451387f10752 0x165a0f9c7a103e6 0x17c56b46798542) (w 0x7ca41cc1a901de 0x326c57241f395c6 0xecc2bb844b07ce 0xeac1d68c3290b3)) (q (w 0x1d32508c3c70786 0x122453f474d84aa 0x76c1a988f8944f 0x24b44578a4d078e) (w 0x122436586d30dae 0xd6c3eb4a7f85d2 0x2a5e17483c703b6 0x178415b8afd11a1)))) (q (q (q (w 0x45412780bf04fa 0x22bc30b86f50e2e 0x2a5c3eb869b0d22 0x1bd62ce84890fbe) (w 0x146c17f8b6d1085 0x1e0457786f49557 0x1e9c03787df14fe 0xba455584890562)) (q (w 0x122464c84f702ea 0x1bd6174895f060a 0x98c107860100ed 0x106c19c863114be) (w 0x6041e387590056 0x1b543698a7f115e 0x29344af836f0dea 0x26e43ee806f05d2))) (q (q (w 0xae1f683eb0fbe 0x13dc1d68a7b04b1 0x207c36b811503b6 0x19cc338861710be) (w 0x1f74244802b0cf6 0xfb41f5806f1372 0xac42e87e48057 0xac43d383ed0922)) (q (w 0x1ee2015c1cb07d6 0xac43d3802b0542 0x106c478402b87da 0xf1c3ac836f0303) (w 0x22bc1488a4d12be 0x1b543698617125a 0x104c0c0420f85d2 0x177c03b8b588303))))))) (q (q (q (q (q (q (w 0x245c1ca868b0bfa 0x69c3e78c9880ef 0x23bc4f782950fba 0x15d42fc827f02ea) (w 0x98e3b882a104aa 0xa4408b80471945 0xdbc19c88f102a6 0x223c4968759149a)) (q (w 0x58c37f870710be 0x177e03782e90b0e 0xac43d380a30fbe 0x1ee22fec6170922) (w 0x17f4131c7e304c6 0x1e9c03782e901aa 0x112456245fd8562 0x175c21384210906))) (q (q (w 0x1d3c1d187e313ee 0xa440a887330bbe 0x1f7c2fe802b0232 0x1e9c05187d900de) (w 0x120e30b84910562 0x544399842913f1 0x1bc01581190522 0xac43d380a30fb2)) (q (w 0x120c3f286170922 0x17f60ae874e8bbf 0x120c3f2891b0bbd 0x1e9c05187d90396) (w 0x1f62241c4910562 0x3843d380a305e2 0x177e24881cb01aa 0xeac1b783910b29)))) (q (q (q (w 0x260c0ed8a4d12be 0x221c307861310be 0x114c03782e90232 0x1f942ef87df02a6) (w 0x1ccc0b089f88723 0x177c01584290722 0x124405187d90fca 0x2472015c2b10f4e)) (q (w 0x54c11e85af008e 0x60427b84990bd6 0xd4c2a983ad0672 0x76c1e3875906de) (w 0x1a6c36a8a4d12be 0xba43ef84830cf6 0x1e9c24880a30056 0x1614131402b8562))) (q (q (w 0x35415887a700de 0xba401584830e12 0x98e03788148057 0xd4e21884350c15) (w 0x1af41c8c43715b1 0x1af2218c15710be 0xf041a88a511286 0x7cc1d481570862)) (q (w 0x2592218c7a70ec6 0x199430b8b53051e 0xea41e181570f5e 0x120e3d3876303e6) (w 0x55c24186c70721 0xe463d3876303e6 0x1b0c1478c2b15b1 0xe4438c87170c2e))))) (q (q (q (q (w 0x1ebc1e180d901be 0x1d8c0f983a902ae 0x2b621c8c4310f4e 0x1af438b8b5306a6) (w 0x1a6c42f88af0cca 0x1d8c0f984310722 0xd4e3d381570f5e 0xe460898af50231)) (q (w 0x8e415e84ff1209 0x120e15e86408863 0x29421a9c41706a5 0x37c32845df82ae) (w 0x273427f824301b2 0x12443d789631312 0x1edc300c48900de 0x176423b4651895a))) (q (q (w 0x13fc33981a910be 0x27344af824309fa 0x21fa36ac48900de 0x19443d386f587d2) (w 0x1bd2328c7b30bae 0x1d6430546f58bae 0x1c7c318885f0cda 0x19b23b1c06f0e4a)) (q (w 0x328c30587050c6a 0x21a43788c050796 0x1bc26385190ec6 0x4521e5c30305f6) (w 0x1a6c27b861709e6 0x1ebc65189df041e 0x1c7a27bc06f0922 0x13dc37883391842)))) (q (q (q (w 0x1eb43d783cb090e 0x106c0f543038606 0x37c27841eb89fa 0x20943ac89df07a2) (w 0x19cc338885f1052 0x12444b1830312be 0xc0e2ce83a903d6 0x10f44af88270799)) (q (w 0x1e9c1d4830305fa 0x13642b889630dea 0x12443d986510f5a 0x12cc5a8430388a6) (w 0x10fc434851d139e 0x19242ce86ef0d6e 0x1d64526836f0c96 0x1ebc0038955111e))) (q (q (w 0x1bfc42f845300de 0x1c1c49686fd107a 0x130a181c3030b0a 0x92456143cb8676) (w 0x16941cc8c6c887f 0x1d2424687650a0e 0x2f341d184d90bae 0x136445e85d70746)) (q (w 0x2f446364399891a 0x2f342848507049a 0x4f2126c48d0b4a 0x30ec132822318ba) (w 0xe740558a6d0a56 0x16fc1cc815d049a 0x1d2418187ab091a 0x175c1e481e309b2)))))) (q (q (q (q (q (w 0x2332055c8bd0f1a 0x26543a488350116 0x1c4414880a501d6 0x54c11e86170c0a) (w 0xb9c497872d0cf6 0x1bc1c483a3073a 0x854046408b8f6e 0x18c430281d90316)) (q (w 0x2b74460880e811b 0x180c046867b0d4e 0x36460485e10c42 0xea403787af01be) (w 0x314410e836d1072 0x16942408c6d081a 0x1d241d4806f02ba 0x29f445f408d906a))) (q (q (w 0x199430b86311412 0x203c4cc86a701da 0x5740468bfd085e 0x1edc2eb87af0e92) (w 0x8f404583a90f5a 0x22f43c6806f02a6 0x92423f408d83c6 0x169445c8bfd18da)) (q (w 0x1eaa052c15f0eca 0x2bb430085270f22 0x78c4f684490106 0x1cb40af808b0bae) (w 0x1edc3d68749011a 0x12aa0ecc8bd0f1a 0x17cc058852d12fa 0x1eac03d8a65147e)))) (q (q (q (w 0x31b462886ed0126 0x103418c80f901e6 0x11d424080a517fa 0x1cb40af85a503b2) (w 0x175c0458749011a 0x2ac3d688bd0f1a 0x20946358480811b 0x2b744c48671132a)) (q (w 0x22c6328963081a 0x22f43c685d70752 0x137c3d580ab0f5a 0x278a045c7a3011a) (w 0x1bd43d3408d82ba 0x55c56c408b8116 0x1ea420b81e2814b 0x2dcc3d140ab8116))) (q (q (w 0x1eb4599896283b3 0xb8c08d83fb193a 0xe9c57483c101b2 0x3f409483e3069e) (w 0x20f431f86190e92 0x86435e86bb10be 0x20b4415846109f6 0x22c3d487af02ae)) (q (w 0x1e8c21780ab0ae6 0x2e8a08dc1e30b3a 0x4a41a785010922 0x23942f286e30e92) (w 0x20b435f882b0432 0x1ea43d7815715b2 0x7643c680ab0116 0x78c2ce811b085e))))) (q (q (q (q (w 0xfec05e8ae88237 0x18fc4e786190756 0x20ac5ea86bd057a 0x24e205ec59d08c2) (w 0xf7c1d382fb158e 0x258c3a483dd07c2 0x7643c680ab0ae6 0x137c10ac7ab0236)) (q (w 0x8841b4842c843b 0x15a41d984a70946 0x1ec45a983468443 0x199435e871715b2) (w 0x2ac34d885f115e 0x22c3d487af02ae 0xe4c474422383c6 0xb8c110815b0e5a))) (q (q (w 0x88c1e183c101aa 0xf841ef83a705f6 0x1d2410a859712f2 0x46c10e815700de) (w 0x15cc05581d90f1a 0x78c04587a90b56 0x22c3d481e306a6 0x46c0ec878c8237)) (q (w 0x22942fb8a6e8237 0x219407686bd06ee 0x21442188b1d08c2 0x76621b859d02ae) (w 0x20f40448a6b0c15 0x1af435d8829104a 0x212c04442158b3a 0x182a10ec2bd0472)))) (q (q (q (w 0x764208821511b2 0x87421b882f0f5e 0x22c3d481570b3a 0x1b0c26b41d983c6) (w 0xd02110c65d0cc6 0x6b40e8417982f2 0x18ac0ab8391004a 0x275439e41d18002)) (q (w 0x327c0e8878d0447 0xce432586810f92 0x1b0c1d884650716 0x106430b86310d42) (w 0x1c9439087230822 0x59428c887110a2 0x167421b87a309b2 0x55c0f187af0f4e))) (q (q (w 0x746256808b0f52 0x1aec26c883d16ad 0x22c3d4815715b2 0x1af43d8424d83c6) (w 0x91c61286ec84cb 0xa8c0db89130532 0xc0e26c876501fa 0x10c431b838f068d)) (q (w 0x704181878d00de 0x1ebc17484d90f46 0x9343a481e302ae 0xc6604587a90156) (w 0xaf420082cf0e59 0x1d94442863f0412 0x10bc0f180ab0f5e 0x1e3404587a90e92)))))))) (q (q (q (q (q (q (q (w 0x21644728324859f 0xb943d88c6d0d7e 0x22c3d4834f071e 0xb3e16787a2864b) (w 0x55c3c6806f064a 0x1ea426a824d0e92 0xc643d5837d0116 0x1e8c0e087490606)) (q (w 0x74418c87ab09aa 0x9361518cac83a3 0xc0e1c582fd11d5 0x20bc1d783198c16) (w 0x167421b81d9043a 0x1ea40ab81e30f5e 0x9343c6806f0116 0x7663d187a70f56))) (q (q (w 0x10bc1c4876f1059 0x130403783e70c6e 0x3f45f5878d0346 0x55c3d18749032e) (w 0x15a42b5808b0f52 0x68e0f180ab09b2 0x1e8c3a480fd02d1 0x258c08d81a30b1a)) (q (w 0x7442b5848d03b2 0x68e447826482d3 0xfac3a483350f45 0x1b520e8c08b0236) (w 0x1bc4438ca3060a 0x2f421c84330672 0x1e8a0ecc1570346 0x258c0ec878d0546)))) (q (q (q (w 0x78c3d781d10156 0x1eb43d5808b0f52 0xbfc4b541d182d2 0x217c23b41d98716) (w 0x177c31b86bd00c2 0x23e449c424d82ae 0x37c42f86d71306 0x9cc307860d0c26)) (q (w 0x1182132c48912b6 0x260c35e895f0e86 0x90a192c69710be 0xc9423b8305008a) (w 0x55c0ec826501d6 0xc9c4b7844e808b 0xce403083050c46 0x1ebc580875908ee))) (q (q (w 0x55c0ec81a30912 0x99604587a903c6 0x163428c89d903d9 0x13ec0ba854b0a8a) (w 0x1b5c3688a89093a 0x92c13286910d2e 0x1cb4022878d09ca 0x76412683890726)) (q (w 0x1ebc05589630346 0x22c3d481570236 0x1eb43d5848903c6 0xfac0e8856d02d2) (w 0x46a022c11b0116 0x7d208dc08b1912 0x31ec1238365100e 0x3f445689130322))))) (q (q (q (q (w 0x1d243d184e30546 0x1e9c02281690eca 0xb3c05e41d18236 0x1e3403788e9071e) (w 0x1ea40ab87af03a2 0x2ac0b487ad0116 0x46e0f1811b0f4e 0x1c5c2d88bff1039)) (q (w 0x2f423b8433115e 0xc140ab838f0636 0x284205ec59d05fe 0x1af415e885f12ca) (w 0x16740ab85df11ee 0x2f617f8305017a 0x1ba419c850118c5 0x124405580bc83a3))) (q (q (w 0x1ebc0f1808b0f52 0x5a43d680450236 0x1142ba87a2808b 0x22e040884e808b) (w 0x2ae02280070f65 0x2f622383ef07c5 0xbec26686af0ad2 0x76a08dc04512aa)) (q (w 0x113a0b4c55312ca 0x1842f6816912c6 0x2abc104811b00ce 0x207c496874901fa) (w 0x160c37f870710be 0x15e43d787650922 0x1ecc26d81b70396 0x293c5f5411b808a)))) (q (q (q (w 0x1eac24686ab0e92 0x1d940db84db0236 0x46e05587a70af2 0x15e40228c910a21) (w 0x31840ce823282d3 0x31b41da85070dda 0x7041be88591936 0x10bc3a4848d09a6)) (q (w 0x160c37e883d10d2 0x27020f1c0450f66 0x149454e8ba707de 0x1141f28bcb14ba) (w 0x123426981c1095a 0x78c3da42338f56 0x1eac0b484c50466 0x46c05587a70a32))) (q (q (w 0x188c1b981d082d3 0xbac5e5818b0f6a 0xc9c0ba820b05ca 0xbec0ea81d7125e) (w 0x134c26484c7034e 0x18c4414883d125a 0x1c2437f86fd0e0e 0x12340b4858500de)) (q (w 0x1ecc2bc87af0f56 0x5a6022811b0f1a 0x75c22c80a10729 0xc340238049150e) (w 0x1bbc33586890a3a 0xdbc32586810c8a 0x1bc526875912be 0x217c384863105d2)))))) (q (q (q (q (q (w 0x1c1c49686fd107a 0x161437f888f0b3a 0x1143d984ad0f5e 0xc341d289388093) (w 0x1a04373866b0a06 0x207c42f8a3b0c96 0x161437f84cf06de 0x16841f987668143)) (q (w 0x291453041e38b2a 0x28433681e309f2 0x1bc4af836f099e 0x24b40248963176a) (w 0x1c1c318885f107a 0x161438486ff0dfa 0x46c3c681690922 0x1ecc25687af0156))) (q (q (w 0xc46144049808a 0x17b42a9844e8143 0x2ae08c81db00ce 0x246208dcc6f0f55) (w 0x14ec62f8b53103a 0x19940ab8417147a 0x1bfc414885f0e12 0x1c1c36186fd107a)) (q (w 0x25420b4c59d0b06 0x9644ca8a950236 0x1d9451188db0176 0x1bf436b87090c2e) (w 0x1c02487ad0b06 0xd3422380fd0f66 0x31b208dc749008a 0x1cb437d815f00fe)))) (q (q (q (w 0x794376801d0236 0xb9c15581b503be 0xecc5d48533052e 0x15ec2b68569076a) (w 0x1d24022834d01fa 0x265446d872c803b 0xc5c029814d02be 0x185c00e83e70796)) (q (w 0x1ecc02485830e12 0xd3422380fd0af6 0x113a00ec749008a 0x743d440538bda) (w 0x223c29d852e803b 0x20a440f859d02d2 0x28f437e883d0dfe 0x160c38386c302ae))) (q (q (w 0xaac0ee8bb080ff 0x15b42b48ba9052e 0x31bc066411b8af6 0x1cb41c4856b02b6) (w 0x2c242328511053a 0xf8c5b2842f175a 0x1e043d5811b07c2 0x1fc3da864d07de)) (q (w 0x1bfc40f87af046e 0x1eb42c187070d86 0x3f42bd87b30092 0x114c3a48045069a) (w 0x2eda03fc01d02ae 0x2eb4230850b0a2e 0xf8c5b2842f0252 0x3f42bd804907c2))))) (q (q (q (q (w 0x1eac2448b4c819b 0x1ed41f780cd0236 0x1b0c37f881f0f5e 0x1243d685830e0e) (w 0x1141a680fd0f66 0x740ab84530e92 0xaf41a34049856e 0x1fc385804915b2)) (q (w 0x160c38386c30f5e 0x740ab80450f66 0x1b0c00e81570f62 0x1143d985830e0e) (w 0x11741aa85b0803b 0xa451c40458832 0x104446f40298046 0x1fe52e88908093))) (q (q (w 0x1e8a066c5ed030d 0x175445d401d803a 0x4a61ab893c8237 0x56c0a5812d15d9) (w 0x160c3fc41698122 0x110c2248aa283bf 0x11342258aa283c7 0x3ac4c981de8417)) (q (w 0x7435f88b5163a 0x1ef40ab894915b2 0x1fec20b83a9085e 0x1f9c10587db012e) (w 0x27ea0efc08303c6 0x169c091825f0262 0x23c55182070d52 0x2043bc80930122)))) (q (q (q (w 0x48e0ef807b0106 0x47435480f90f79 0x56c091814b029a 0x1fea091c1df00f6) (w 0x72098c7e71292 0x3cc3de414b9292 0x27ac4a487e683bf 0x1fec477801d0126)) (q (w 0x4740a28091058a 0x18ea119c77902b6 0x94c325863f02ee 0x209441e83cd14d6) (w 0x27d41e2424d8752 0x9343878691160a 0x15d414b82a30f2e 0x253c3fc84130f7a))) (q (q (w 0xe7c1d480070b3a 0x111c0f187db069e 0x35406389490fce 0x743fd8233026a) (w 0x10bc04888ef058a 0x1fd40ef8149028a 0x2e4091815b0ef2 0x4c205cc2b7023a)) (q (w 0x24c55189eb0856 0x5240a283fd003a 0x2e45fc8139107e 0x2e6091815b023a) (w 0xbe404380e90559 0x1f9c0f183a3084e 0x2e4091815b1292 0xdaa05cc5ab04c2))))))) (q (q (q (q (q (q (w 0xbe4063c3a10a16 0x25c3ed820b0856 0x2e609180b90ff6 0x282a098c1f30fc9) (w 0x110c3e541df886e 0x13402582928417 0x234c10b82708097 0x32d43a84233857e)) (q (w 0x97e04b874e84a7 0x1f6a132c0970fb1 0x445fd42cf800e 0x1a1401b81dd01d2) (w 0x70a0eec4d5091a 0x3a40fd80111392 0x12342b880370342 0x12340ee868509aa))) (q (q (w 0x12341e4886109aa 0x9e40a5401189aa 0x1ee41f486850f76 0x4626a848d0022) (w 0x776582885704e1 0x17442eb89b70f8d 0x1bcc5b882a5003a 0x55c28c8bd485cf)) (q (w 0x175c3dd843702ca 0x2dc426a848d0f72 0x5943dd43258f8e 0x135424685d70a52) (w 0x13545b884a5066b 0xcd46304341891a 0x12341a0819f033a 0x6761738b7109aa)))) (q (q (q (w 0x6fc35c8c030e95 0x5940e184c90f76 0xc9426a848d0ae2 0x3d20dfc19d05ce) (w 0x1d2c13c8277027e 0xbdc1b18769054e 0x14a425184a5006a 0x1234192819d037e)) (q (w 0xb9c3798b7109aa 0x2c4a09fcb710ba2 0x31c425b809b0a4a 0x17443b484d50ae2) (w 0x6fe2928776833b 0x15c40ce85d11162 0x23bc4ff419d89aa 0x5745368521040e))) (q (q (w 0x2c9400885d70ed2 0x1d2c26a89b9054e 0xfa40ce87c7091a 0x1522008c13f0f76) (w 0x108465441c398e6 0xd8c2c4427986d2 0x147c13c84a3094a 0xa9c00884710386)) (q (w 0x175c09f84d50ae2 0x4624687bb1372 0x420e1c03b189d 0x1eec1f487b90192) (w 0x52a008c13f0f82 0x1f1c26a85711162 0x52a09fc011033a 0x1f1c29484a5032a))))) (q (q (q (q (w 0x12340088165033a 0x9aa09fc13f09aa 0x1c8413a86a114f2 0xf1a13cc8710e4a) (w 0x52c3e342e791fa 0x20c2192c011033a 0x221c06a82c3023e 0x235c6548c7f05c6)) (q (w 0x1484592820704ae 0x1bc0ab874b0a3e 0x440b287690ae2 0x4fc3c784d5091a) (w 0x10dc428413f864a 0x440b2851902ae 0x4fc3dc84d5091a 0x105c0ce87c70b3a))) (q (q (w 0x46008819d0f8e 0xd1c305838b063d 0x1b1c4e387b1147a 0x46430786171142) (w 0x4fe037815701c2 0x4fa0cecc951459 0x1e84056801d1012 0xcd652786ce864b)) (q (w 0xad419282a3181e 0xad624684d50b7e 0x25042988be30669 0x123426a85bf0546) (w 0xad4056814a864b 0xcd620285a8856b 0x6fe2e88c13037d 0x1dca15ac011056a)))) (q (q (q (w 0x70454e825d076a 0x303a1a0c4d5091a 0x16740ee4325864a 0x174c1f4812683bb) (w 0xd1e2a88b04824f 0x1c5c252826d09f6 0x1a6c457817504ea 0x3841d483c50c76)) (q (w 0x3443f8434d8576 0xd5e1c18c5286a7 0x9c21b1c2e30699 0x2c1438c8275192e) (w 0xda600e82bb0b3a 0x7415d8c8503b9 0x3c1c2870283bb 0x11cc23484210d32))) (q (q (w 0xddc0ae82ac86ef 0xdc103836903ba 0x14240b68175172e 0x2d545af8c4909f6) (w 0x16fc05685711666 0x6fc1a9848d09aa 0x12940e18bcc806f 0x77605682ac8387)) (q (w 0x3844b0860f00d1 0x7415b815d02c2 0x6fc0ee813b02a2 0x141c62e803505c6) (w 0x70c284820715a2 0x274c2df80ad0bae 0x15c424683e909aa 0x169c1ff877280d3)))))) (q (q (q (q (q (w 0x243415781328277 0x1a4239813b0772 0xbdc12d800b15a2 0x1424283820718ba) (w 0x175c01a89d30386 0x16fc056857107d2 0x1f62034c48d09aa 0x1a424684d5069a)) (q (w 0x6fc1a9803705c6 0xab209dc0ad003a 0x70e25286850a12 0xec10d897d06b9) (w 0x1cd40a881c31792 0x197c3078b810232 0x325c01a896100de 0x253c206813b0382))) (q (q (w 0xb8c03487950576 0x2b400e84d5006e 0xde0df8353091a 0xd04529833515d5) (w 0x142425184a50076 0x1a624684d503fa 0x141c12d88d71839 0xdf40348c61040e)) (q (w 0x13542df80ad0ae2 0x2da43ba81bf091a 0x100c45c4069806e 0x53a09dc5a7121a) (w 0x30741c0838515a2 0x19945c087350276 0x132426387190516 0x13ec2838529160a)))) (q (q (q (w 0x12342df8c61040e 0x7415d87950eea 0xd8c251413b815a 0x1bcc2b8813b0a12) (w 0x1f643a8859d16e2 0x6fc1a9848d00d2 0x2da4056801d09aa 0xde15a8011006e)) (q (w 0x4401b8325182d 0x1e0c1ec82228023 0x15c414a82930ad6 0x137453981b70546) (w 0x25b44b483c4806f 0x4ee608872880d3 0x1ef44b4890700d1 0x53e1cf848480d3))) (q (q (w 0x1f6a0dfc34704d9 0x77616481c38562 0x184441784110631 0x202a0fec4370b3a) (w 0x22bc32986d1082e 0x25c0ee421b8caa 0xad615887fa8447 0x7218cc9490f41)) (q (w 0xcd615883258146 0x441a0c2b10fcd 0x3844448b80868f 0xd1c01b8794869b) (w 0x94c3dd43478f76 0x94c204897a84a7 0x7415082550eea 0x205a129c7bb068e))))) (q (q (q (q (w 0x7412982a10ae2 0x2492129c7bb068e 0xcee629833b072e 0x2ff421788e110d1) (w 0x158c2b4820b001e 0x132c3be85190a3e 0xd5c19d434782ba 0x23d434f433b8bae)) (q (w 0xbec43683d1081a 0x5740e183a9068e 0x2400580eb0202 0x26e415d828b0b3a) (w 0x13642eb884d003a 0xd3439343578022 0x13645bd8356869b 0x109c210800e86af))) (q (q (w 0x4165bd810486bb 0x4121b1c0090016 0x416004800b09b2 0x70c00e435786ae) (w 0x2dec08282a1012e 0x441ab80d10a2a 0xb221abc57109b2 0x14545bd81050546)) (q (w 0xd1a082c57109b2 0xcec3c981010752 0x3ac0088b6f16f6 0x175c14580090016) (w 0x41406882a309b2 0x13641b189b906ae 0x132c02a89268203 0x41623582b30a92)))) (q (q (q (w 0x26bc1cb84710d69 0x1ae449380cb0a92 0x15c19d405580aa 0x41402a84ca80af) (w 0x1f0406482a680ab 0x109c0438b9c8197 0x23bc1058ca9073a 0x15428f85210196)) (q (w 0x2c9c5b782f900ae 0x4042b1856b0ad2 0x1ee408180110ed2 0x94c26c85d711c6) (w 0x32c1528ae480ab 0x175c0088b6f00ae 0x2b92081c57109b2 0x40c4f280570192))) (q (q (w 0x15c426c80110f82 0x94c3dc88e300aa 0x15612984d916f6 0x1d1c07088a90ea5) (w 0x121c17081e90207 0x4042d580570efa 0xa24151884d003a 0x13642eb8b6f0516)) (q (w 0x88c00e41018022 0x3cc2438102820b 0x34402b81010efa 0xa2c5b78b7b020a) (w 0x213400e80110546 0x1544dc84d90bae 0x26e4129405584a6 0x1e6c621879680af))))))))) (q (q (q (q (q (q (q (q (w 0x40615d80e10f26 0x21a404383f90e3d 0x120428c842f03c6 0x25ca081c15d1246) (w 0x5741ce8a1903c6 0x1c3c128824c8447 0x13ec2438b0516ce 0xabc1dc836b121a)) (q (w 0x1e2409c800b0072 0x47c2e281230172 0x78c55781bd040e 0x1694081842f0892) (w 0x1d4c0ae82230902 0xea415d80e10fea 0x106c209840d0b3a 0x7408081c3129e))) (q (q (w 0x15c151810501a2 0x13642eb884d00aa 0xac412980110ae2 0x4408280d10202) (w 0x94c2eb884d003a 0x2e02b82a309b2 0x2a01cc2b10e8d 0x2e26c825316f6)) (q (w 0x2c3b082b10ef1 0x213400e80570546 0x94c26c85d70022 0x2dec06587b88017) (w 0x156005825309b2 0x743e082bb0275 0x2b8434d861704ea 0x1fdc5c580d10f72)))) (q (q (q (w 0x25b4158878f00aa 0x2c00887bd003a 0xbf403b405584a6 0x19b44af8a4d01da) (w 0x1c5c4c088db022a 0x22bc30b86311306 0x2b84107869b0d2e 0x245c1ca405780de)) (q (w 0xbf4651868f00ef 0x1c5c4af8a4d1776 0x1a5c45789830da2 0x23bc09e40b982a6) (w 0x1124654808315da 0x2e449c840d0902 0x54c39783a30b4a 0x2e606a83a90ed2))) (q (q (w 0x32e1d18b110901 0x1cbc11e838d014d 0x209433680790196 0x19ec33886310c0a) (w 0x106c57e82fd12be 0x1bc1d487c1081a 0x26c203cc5ff02ba 0xbf403b823d035a)) (q (w 0x260c368871712be 0x1a6c34b88af0c62 0x1a3c03c89391596 0x302465185e10c52) (w 0x1d2c0ae80b9051e 0x36403783a9095a 0x1f043de805701be 0x257c5dd899c80ef))))) (q (q (q (q (w 0x184c42f89831272 0x36406f80770c1e 0x238c1d480d100ae 0x22c45bd878f0f72) (w 0x1ef43e0896900aa 0x13642eb800b0022 0x1ef2005c57104a6 0x10dc4cb4055866a)) (q (w 0x19ac57940578752 0x10e447380631306 0xf044cb89bb0d2e 0x15c2ce82e903d6) (w 0x86c1354057882e 0x28c00e817f0576 0x18e3de85570752 0x7405184370ecd))) (q (q (w 0x20f438b85b50576 0x15c34888af0716 0x16742dc80630782 0x2c20b87c1095a) (w 0x15e00887bd05d2 0x1772031c21511b1 0x292c15d872910ee 0x1de0ab8437142e)) (q (w 0x135c230882f0091 0x20f42ce843710e2 0x12638b86c30e1e 0x92c0ad84630d71) (w 0x1cbc3a580d3007a 0x227422d83890fae 0x68c2ef89391602 0x1b0c02487b9082e)))) (q (q (q (w 0x1f0438a871710d6 0x1e64a4801d02ae 0x3544648ab710e9 0x15ac265827f0a62) (w 0x1ae40dc8c2f0626 0x16d415b88191132 0x16740ab841705d2 0x15c44a4801d1162)) (q (w 0x1ef402b878f00f2 0x12b426c800b0022 0x1e3c2298b9307d6 0x22203cc00b00ae) (w 0x1260ab80770092 0x1e3c03c82a50295 0x1f1a02bc00b00ae 0x1e602b8077812e))) (q (q (w 0x1e43dc89010e95 0x552051c0570f8e 0x26c39785c1081a 0x26e3b482470496) (w 0x1cbc1c4806b1025 0x142c04d8c150a96 0x11343a540a782ae 0x29e21780a71952)) (q (w 0x9cc05cc40d10b5 0x6cc2b483e701d6 0x1da428f830f02ca 0x28c053815705d2) (w 0x1543c782a512da 0x1e43dc80110f7a 0x1f1c2e885710a2a 0x29e26c800b00ae)))))) (q (q (q (q (q (w 0x26bc1af852110b5 0x32a4285809b0a96 0xa944b680a3014e 0x145403c80550f1e) (w 0x1da402b87c70ba2 0x2c26c80110ae2 0x1e8202bc19700ab 0x2e203cc7fb0562)) (q (w 0x10bc200409b8ec2 0xe2435e8b4508c2 0x55443a885f0e56 0x38401c809b126a) (w 0xac43b082e902ae 0x132c1ec83f08073 0x16fc29081bd0ad6 0x4fc3cb40398072))) (q (q (w 0x2c1e483310072 0x213400e805716de 0x1e400884d900aa 0x154426801d00ae) (w 0x2dba01cc01109b2 0xe600580390d9a 0x2a02bc86711d9 0x213400e80391292)) (q (w 0x24da01cc4d900aa 0x179a03cc6bd0e3e 0x18fc30580dd0612 0x2284414827113e2) (w 0x874417841100f2 0xaec0ab88811056 0x740bf84370b3a 0x22942ab80628137)))) (q (q (q (w 0x13b403c88a10406 0x26c13c821d105e 0x55c415841102fe 0x10dc00e859d0576) (w 0x67438d887080c7 0x67203cc64b11be 0x231418f80bb161a 0x1e41c58ad50442)) (q (w 0x285c3fa84190822 0xaec0ab80631056 0x1bc21b859d003a 0x1e6c024879680c7) (w 0x147c18784ca8093 0x114c26c877a80f3 0xb7204dc0550016 0x1e0c0e08531184a))) (q (q (w 0xe400584d902ca 0x28e02a82a30532 0x1f6c04d802b0f25 0x2524192409b8022) (w 0x1d1a053c00b0022 0x1540538675157a 0x1b3a053c00b082e 0x14fc539822705c2)) (q (w 0x6dc14c84d904aa 0x2c0a580550546 0x15204dc09b014e 0xcd43fd4037806e) (w 0x2c01c85d10022 0x15ac5338bae814f 0x1e8415181b70146 0x26c3c587e5014e))))) (q (q (q (q (w 0x26e01c85d100aa 0xf2401c85d10261 0x167402440398136 0x442568063006e) (w 0x2c04d82610072 0x165c366800a8023 0x13642b880550542 0x26c1e48011003a)) (q (w 0x20a43318a748017 0x4615e860f0c2a 0x105c44d82b717b1 0xe601587da806f) (w 0x72024c161029d 0xa9400e405591de 0x1d4c22387da80c7 0x258417183368137))) (q (q (w 0x29e2b989be8147 0x1a32024c4270091 0x2cba05ccb3711e6 0x10fc53240cb8016) (w 0x1cac4c6861e8203 0x4161d1872a8207 0x13ec2d785c90f41 0xf1c3c082b7081a)) (q (w 0x38442f881f07b6 0x4e615785a88247 0x7209dc9e118f9 0x364494413f8fa2) (w 0x53e00387928297 0x2dc1d08ca518f9 0x10040408249156a 0x3ac0ad878f0af6)))) (q (q (q (w 0x464089805d131a 0x15f421784530ec2 0x1d20b2c7471342 0xdea0cbc0b514ca) (w 0x2044cf80af009e 0xdec0cb404f8392 0x256452b40af8392 0x167420b85f51366)) (q (w 0x76a0d1c4390866 0xe2c1c787d7151a 0x255451d832300c2 0x14720d6c2e90cb2) (w 0xe2c22a86470dd6 0x34c061868c8367 0x23fc61b40c39202 0x19c0308c7f05c6))) (q (q (w 0x30c00e80e10232 0x1e84480848d18fa 0x6b420b87470f2e 0x55c3cd830f0626) (w 0x1bfc42f87090c2e 0x24b417d81e10d86 0x2c3cf85870e0e 0x30e005879f029e)) (q (w 0x39c57688ef14b1 0x1e5c07a807b033e 0x1c0d683ef0f26 0x114c3b0879b003a) (w 0x119c1c486ff10be 0x55c0618461085e 0x24b4081815b0d86 0x2c3cf85870e0e))))))) (q (q (q (q (q (q (w 0x38401f41c385f6 0x185c3cd81c303c3 0xe2c37f885f0e12 0x55c0618467071e) (w 0x1e7c2c387070d86 0x592061c7470016 0x161c0ab87090c2e 0x59406f814a82cb)) (q (w 0x1c1c0ab86c30f62 0x87a0a5c79b0b0e 0x12e420082e3090e 0x219c057878f064e) (w 0x1e5c0a5803d00c2 0x1d843cd815b035a 0x185c061879902ae 0x1b5c37f885f0e12))) (q (q (w 0x1c1c49681030dfa 0x1e4c3a382fb0b0e 0x1a62057c42f000e 0x10fc0418c7d0702) (w 0x56c48080b50162 0x30c0e4876100ba 0x1d1c17d892d0206 0xe2400387930f42)) (q (w 0x1b0c0ab80af08ca 0xc9a0a5c5870e0e 0x2bc230814b191e 0x1c2430b815705f6) (w 0x161c38386c3125a 0x1ba454a83588297 0x182c32085e109d2 0x2b6422a8b531262)))) (q (q (q (w 0x11e41c580270176 0xc9c1948119022e 0x20a438486170cca 0x24b437e86d70dfe) (w 0x55c2c387070d86 0x8dc4a9870a804f 0xe241c5815b016a 0x11842328c0b0822)) (q (w 0x52c013805d015e 0x24b436181030e8e 0x161c37e8707107a 0x1e640ab82fb0f36) (w 0xf4a013c0c30392 0x111462a40af8602 0x1d1c4bf878e8177 0x30e2b98319003a))) (q (q (w 0x2042081cbe10a71 0x9b44ed84110aae 0x22842f788250cc6 0xaec307860d0c2a) (w 0x32c3c9414b82ae 0x72065c7a10186 0x10642f741659326 0x31f20a5c60f0296)) (q (w 0x70e1fe81ad889a 0x720f1c9db0c15 0xb1c00e420f92f6 0x6660cc801c842b) (w 0x720c6c18d0039 0xa0400e421b84fa 0x88640b801c843f 0x72111c27f0039))))) (q (q (q (q (w 0xa0c00e42278542 0x94e142801c849b 0x3a2135c8190039 0x39c00e40e984c2) (w 0x396072801c81cf 0x720c9c1930039 0x95400e426d853e 0x95e12b801c84ab)) (q (w 0x72139c2c30039 0x66c00e4195832a 0x67e0cf801c8337 0xa9a13cc2610555) (w 0x9840d0427d84c2 0x9de13b801c8343 0x7213fc2cb0039 0x262c00e42819156))) (q (q (w 0xa1613086748507 0x72144c9150039 0x213400e429f8bf2 0xa964fe801c8543) (w 0x72153ca0f0039 0x34c00e42ab940a 0xace3b5801c81a7 0x72161ca590039)) (q (w 0x2b4c00e42c79592 0xbf6465801c8597 0x72083c1070039 0x2ce400e4309935a) (w 0xc665a7801c861f 0x7218fc8fb0039 0x2dac00e433594ee 0xcee1a5801c866f)))) (q (q (q (w 0x721a3ca210039 0x98464b434b8f86 0xd7e50a801c86af 0x721b1c8990039) (w 0x31d400e4369911a 0xe065ca801c86ef 0x72178c2f10039 0x98452e43838fa6)) (q (w 0x806100801c870b 0x7218ec31d0039 0x225c00e4205840a 0xe5e1308b5e871b) (w 0x25e21ccc2610b15 0x98415643a584c2 0xec62b3801c855b 0x721dcc261131d))) (q (q (w 0x33c00e43cb964a 0x2b6056801c819f 0x7203fc26100fd 0x107400e43d38e9a) (w 0xf7633c801c87b3 0x72034c26100d1 0x231c559401d806e 0x844ba403785e6)) (q (w 0x2a4c49740238046 0x2a4c194426186e6 0x5dc13843e186e6 0x3e407986b087cb) (w 0x37606e817c87e3 0x5f600a800f079d 0xf3e12b82730499 0x6fa155c2ab094d)))))) (q (q (q (q (q (w 0x2ff20dfc8a11052 0x25c0f943f982ba 0xfee056832483e7 0x954136827f027d) (w 0xffe2b0821e87fb 0x100e1f1846d07cd 0x12f2202c3a3032d 0x2a92204c8a110be)) (q (w 0x2a7c2de441d82ee 0x1402216c2e9103e 0xaec2da8b0506b6 0x115644285dc8863) (w 0x3262231c05f1471 0x16ec5ec44698da2 0x11ae20b894d0576 0x14f2236c2d703a5))) (q (q (w 0x16dc25544718fae 0xa3c06244759052 0x22e439543918722 0x11e63b082091412) (w 0x2bb223fc19b0499 0x104423044818106 0x112c0d644878866 0x161c5538608835b)) (q (w 0xf762ba83dc896f 0x6b225cc5d10eed 0xb3416288b91906 0x7cc3c987a10ec2) (w 0x1e740618794835b 0x30c62d87928187 0x1a842c1879f0972 0x4142a044bd916a)))) (q (q (q (w 0x2c142ec84fb1412 0x1e542eb82a1050a 0x137c06585190a36 0x1e7c2ce88690f1e) (w 0x1e4c164800703e6 0xe8c59541058f36 0x74402385f48983 0x236c31f86411812)) (q (w 0x13043958a091446 0x160c38486170f36 0x100a262c747088e 0xd3c5fb84c3074e) (w 0x16743cd864103a2 0x111c26284790f42 0x160c37f857b0f42 0x7463c7874701fa))) (q (q (w 0x146c0e880a50f29 0x1e8406188690f3e 0x1c8408286bf0922 0x29625e86610e2a) (w 0x2c24395815b032d 0xeec11682310376 0x14143b089cf0412 0x11941c48c0b147a)) (q (w 0x3f428886bf02ae 0x4143c7857b0e8e 0x12f433087150e42 0x9fa0cbc0a50972) (w 0x31142a882b71046 0x14140cb81d18b9e 0x1c2413a84bd0e42 0x29425c879f0b06))))) (q (q (q (q (w 0xdec5a58546832f 0x3f45d483e700b2 0x1d1c3c78519088e 0x21042b2859b0b9e) (w 0x1e542ea8b0f184e 0x4140528505032e 0x12f433087150e42 0x86432d4059895a)) (q (w 0x26cc20b8a57008a 0x176458a40a58b3a 0x3ec3a341058c16 0xdee07088da832f) (w 0x20a415d80e10145 0x1ec073813c8147 0x6cc1628a24874f 0x1cac230846515da))) (q (q (w 0x114458481571476 0x217c3b0879b0f2a 0x1b0c37e883d0dfe 0x2c3cf85830e0e) (w 0x8bc18e44038f32 0x17542c7811b00fe 0x1fe24684d31642 0x1cac07a815b0805)) (q (w 0x1e541f78b090e8e 0xd3c19f8b2100fe 0xec38382f70d86 0x30ec2c182e3006a) (w 0xb242828bcb06fa 0x2c3cf848d0ec2 0xd602c879909a6 0x28c03fc0ad0f1d)))) (q (q (q (w 0x160c38486ff04ea 0xd43d0800b0f3e 0xd602c879909a6 0x1e3c056846b10f1) (w 0x1663d0800b0f3e 0x129401d83ef01e9 0x123421787610946 0x2c22980350e8e)) (q (w 0x28a02cc0590a0a 0x160c38486ff04ea 0x2e9a07ac00b0f3e 0x5d44ba411b870a) (w 0x38425184a505c6 0x3d408d87a0845f 0x16603f80590f2a 0xa4a03fc37b0e55))) (q (q (w 0x275c1f340f5897e 0xd4217857701ea 0x2c13c828700b2 0x2bc202cc78f015a) (w 0x21ec18b40f58cd2 0x29e2b983e9014e 0x1caa061c4b90185 0x182c104823b0802)) (q (w 0x1d843cd82d50f62 0x5640d6872a8237 0xadc08d870b02a2 0x69c58b411b81fa) (w 0x171c2b285171936 0x1b5c3c780fd0236 0x15fc38386c30dfa 0x1d1c2d587990f3e)))))))) (q (q (q (q (q (w 0xb941c783228237 0x10bc2e6811a82b3 0x30c01a84390866 0x1fa08dc50500b2) (w 0x1e545d3827f1036 0x185c01a842f0236 0x30c3cf857f0e12 0xe3c08787b080ff)) (q (w 0x864508881d05ca 0x26cc0d18a57060a 0x217c2198439082e 0x1c1c361892d0dfe) (w 0x7a087c59d0afe 0x17d41d6832b060a 0x14041e383c1039e 0x20a442f8a5706b2))) (q (q (w 0x15fc383892d0dfe 0x12ec5f88328803f 0x17644e7837506e2 0x189400f841b07e6) (w 0x120c0fc863d0dd2 0x24b437e86d7057a 0x2faa00fc57f0e0e 0x12ec12a8747034e)) (q (w 0xefc11985cd0f1e 0x196c18a83750f9a 0x2f3c50688cf0836 0x1fc3d0810f003e) (w 0x9d441486d7125a 0x1c2437f86fd0e0e 0x1e6c061879f0afe 0x1e641e480350922)))) (q (q (q (w 0x56c0d6401f80b2 0x1fe00f814e80b3 0xdec30788a10145 0x175c2ed82a10e56) (w 0x7cc217878f09be 0x1fc3cf80cb0f2a 0xd400f87930592 0x2c1a280a6803f)) (q (w 0x3ec04a814c806b 0xb0a03fc473088a 0xc3c346819f1562 0x31f43a380d300fe) (w 0x1e8414284270842 0x1e4c00f840d0852 0x284203fc79f000e 0x1e6c06a830f007a))) (q (q (w 0x1a340698746812b 0xa1455882c3033e 0x28e3cf801f081a 0x28c188819707bd) (w 0x1bfc42f809500fe 0x1c3c984450afe 0x108463e836d0f3e 0x10a43d08285084e)) (q (w 0x1e3a03fc01f081a 0x10a43d08285020e 0x1d1a051c01f081a 0x95411383190172) (w 0x10a43d082850aea 0x1e3c051801f081a 0x317c32d407f80fe 0x1bfc42f882902ae))))) (q (q (q (q (w 0x233c52b85830432 0x7c20684910f36 0x1e542d580cb0f3e 0x240c50840a380fe) (w 0x10342e6845c814f 0x1e7c2c187070d86 0x2e600f807f0f2a 0xdb43cd845903c1)) (q (w 0x1bfc42f87090c2e 0x9c1c340c3871e 0x1cac3a3844d0126 0x146405c83890726) (w 0x10ac63e81f30f26 0x28c3d0801f0846 0x2e603f87950f3e 0x15342a789dd0969))) (q (q (w 0x1bfc42f80c30b9e 0x30e37e883d0dae 0x1e6c18280e11421 0x108c2158c7d06da) (w 0x160c20686ff10be 0x104053410f8f3e 0x56419484bb11ce 0x2e4061845d021e)) (q (w 0x217c36b892d0d86 0x160c37f86fd0e0e 0x1e54206879b0f3e 0xdf43cc836d00fe) (w 0x7c211842b18fa 0x28c0f987930f42 0x1cac1d280588083 0x8d407081550e8e)))) (w 0x7c20680410ebe 0x7cc3c9807f0f2a 0x20c0a30f42 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,991319),(5,2040039),(7,119860593524869),(8,1265580220942229536),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(14,126037305659649701846745140),(15,125908846706728),(17,12545173107946125598725),(19,896308692944429096),(20,544973491284549637),(21,117654522871849),(26,136904298946775),(27,12545173134336619347973),(28,125358687567913),(31,841883855432555728651830951956),(32,125905356103720),(34,114860939934234693262360653),(36,1153045214162165905),(37,101167351799943),(39,8486398587000874860689),(41,7221379648655701542893351243685892),(42,103915527094324),(43,49187115171283070708036377418519347204),(45,59847953106111429574983815),(49,136901614182452),(50,1261037035473600517),(52,13135613129711046983733),(59,12214829143),(60,1044962121573064870),(63,125909182251048),(66,8707854109071898083461),(67,990906280989720749),(68,1711436586065633325),(69,936843840987472014),(70,9445746394416664912031),(74,102764893444339173507366952),(75,2072663),(76,113260906021007),(77,1026944425064693846),(80,8707908163810150654085),(81,125905356693544),(82,940940819941246108553836240990),(84,66525017374773),(85,7221379702755242651112449069285396),(86,127008962437172),(87,15238334719805694337064),(93,9187491979584291397839),(94,614092616651671162300564496534),(98,224853684822022),(99,9335043405928150999180),(100,11342266455),(101,1135044006570106920),(102,841829754009663420360179130372),(103,9335083923479846879284),(104,138555177050236),(105,118208171499572),(109,186923151171603),(110,1387137825644027909),(114,10000425012),(115,10000310324),(116,81923415244853),(122,118486831845760458948198468),(128,62871005538427247334113413),(129,846783027205854546688752582665),(130,37783396452447445976580140),(131,136901479686196),(132,15827783850135919452181),(133,92915846799412),(145,1032519370215032420590980341800),(146,55528894308372),(147,1139547610023682263),(148,1711436586065436741),(152,16913186940),(156,138555311210685),(157,5192853997446933180477414829195304),(159,846777896961876020),(160,68007944116079295816859781),(165,5699666615676275420161756327485460),(172,180326417145926),(177,66525151658025),(178,136901479809076),(179,13691822245),(180,8191291221365128159377),(181,10773348932546904498180),(185,14020556909952513908757),(188,4612122892333005996037),(190,119860593524894),(192,37782843005097485089226768),(195,10773132750418941878276),(196,10773348923201055662084),(197,10773348927599370608644),(198,95119098552372),(201,92919806599220),(202,125905424130100),(204,95118829854772),(205,125905692565556),(206,14906410421715749642272),(207,125905155432500),(208,774711505958502453),(210,4624934149143260406514033687306398),(213,477405752441757702),(217,7748182558004821527213932441903180),(223,15385147566804842225684),(224,8560329705974398378119),(225,67405768872782237457965096),(226,1860043277530226697),(227,1035923583082487942),(228,15436669071),(230,229252738285621),(232,115463780107086954129899614),(236,3800466178930859606048),(237,186923755388948),(238,9335079439671092756533),(239,563003285573992468),(241,6491133676272589314955955054837780),(244,1040432131183206535),(245,563017030409273421),(249,1015895),(251,1387164214124453908),(254,2535563674273743309077527222550536),(255,1724939137335443543),(256,1153060607593242676),(257,11363649245956354228265),(258,84633883999871247568863240),(259,102266259734690),(261,1126023616599310495),(262,1387137825576951828),(263,1121499673590276148),(265,13134568224770857869357),(266,12684992564),(269,846777896962129972),(270,4612235513110284541984),(271,828760198978109492),(272,1107986675685048372),(273,846777896961998900),(275,136901614297140),(276,1067474069577007252),(279,102770058924569955711860789),(282,139104932896956),(287,180325276221481),(289,3800484181234002763814),(294,846774597487591476),(297,846777896022474804),(298,12282388532),(299,12550823988),(300,387322213545590788),(303,16980295838),(304,1720555385951739945),(305,3579091739244912443412),(306,139103255052384),(309,846777896357896244),(310,101717107875892),(313,12685107252),(314,3547445),(315,103916265316404),(316,136351858360373),(317,1022608294705032921024213737494),(318,101717040758837),(319,16980090932),(320,1139511873076625460),(321,1121499673590530100),(324,1139511873076502580),(327,1261055727171272711),(328,153934379515921),(329,101167352037526),(332,968375087236694163),(333,1589797059492626440),(335,1121496923536261172),(336,1153058409375260724),(338,846777894210412596),(339,8449437545956878884916),(341,70126147029240944149037108),(342,76170443977821176980406325),(344,6778429481),(345,68915560921586090655162420),(346,1135032458744864809),(352,1139547059999326328),(353,9150431829659867054132),(354,139100905914530),(355,75264044833085624484692020),(357,139104932700212),(359,125358687854692),(365,887298196832829572),(366,896305396087570564),(367,950348591616016516),(368,124804368744580),(371,180875837341716),(374,228703116754952),(375,66526963752980),(376,9335079445718407217204),(379,13691822212),(380,15302434948),(382,1153060609606819892),(385,3579091736498683510792),(388,633901773084911518939671232564),(394,32040076422541273759072332),(395,126457663250566),(396,1031425481684066356),(398,9445872497402972487732),(399,828762947757178932),(402,1026874047126208553),(408,876630),(409,1567320846489067599),(410,139103590686772),(411,140754468692020),(412,1837526928123871308),(413,6788964835605768577076),(414,923326993851793540),(416,1026943866785669161),(417,932334193106534532),(419,139104999972916),(420,986377388634980484),(421,1139534411789926452),(422,5829819678627465601060),(425,138555176222816),(427,123151745196053),(430,123709890871429),(431,1040432681274490932),(432,196819762864198),(433,103366442246196),(434,8560325190828690899118),(435,13209409044479287631951),(436,1112492474402766900),(441,210015110176847),(443,101166009712692),(444,1117016417478754424),(445,18790916113),(447,14094789720068594458692),(448,9113736533432499208244),(449,139100570148916),(454,1153058408301518900),(456,15090697708022389874720),(459,75264081897717704300724277),(460,824224709687910453),(467,8117414157132810461236),(472,9482766002593492795444),(475,86871217586308),(476,138546787033109),(477,9335115471767049961634),(478,15237560097920940130325),(485,1044961022799355956),(487,102815344263220),(489,7932928714642998607924),(490,154486887186452),(491,213856219611140),(492,824251650474549300),(493,229254952878133),(494,1121523865061089332),(496,1720555385951739912),(498,11363464594522804396052),(504,7896030709700805820502),(506,77380587552798587014054061),(507,138001058816150),(508,1153045214564819103),(509,8523219974117707382825),(510,1139511322381164596),(511,1112490274037334068),(512,67103315912816914985115793),(514,68008571363929544899805318),(515,1333091880732508167),(516,1878051626175340564),(517,4464499408394571218964),(526,10920963413135516311560),(534,1878069770868727844),(536,114861382656092462492590124),(543,102266460979345),(551,881501563282706316697627066372),(554,1002837821905447563354968522784),(557,193520556802127),(561,544961945942654983),(564,1914086473259843620),(566,10920747233755862958113),(567,68727597735989),(568,841831266974872000049797185540),(570,1032512118911036379212284657724),(571,102762605791361158047367174),(575,8449455560357066211380),(576,7674768868804790575249),(577,224858517356605),(579,1585335794821455904),(581,3911137633424411607046),(583,9224480048822248685746),(586,126035018155287723565793317),(587,66524010586144),(589,107602810147447198309589033),(592,124809201172684),(600,136904298651817),(603,66526963597329),(604,1139547610292125864),(608,9445746397716004724881),(615,229254953050189),(627,62870636594538024132509831),(633,224855966539780),(634,1153060608667254845),(636,66527702065244),(647,69521425950599287018021011),(650,1139547611433074872),(658,139103724937437),(659,131407076245678),(666,1139547610023649464),(667,9150301218121834332280),(669,1720442134777831503),(673,77379960363500629302575278),(684,1927607717301207090),(686,1153060608063275196),(711,1139538264174731440),(722,1153045214363517087),(734,229254953140260),(741,1878062074086178866),(748,563008233779347500),(749,1153045214564941969),(752,218254266122244),(753,563000534983155732),(755,222652312633348),(756,3318039),(757,224851335888900),(759,15385147558008749203476),(760,1711498158918287452),(763,477410151226507282),(765,4501501001627026997318),(766,123709420740694),(771,23891632229),(772,180326417072145),(773,477431043759636524),(776,4612122918174616682528),(778,3514649),(779,3547417),(782,3252517),(785,3350821),(787,3252519),(789,3350823),(792,3547433),(793,1265559329550417942),(796,732948758531360015135107252228),(798,26575978540),(799,27112849452),(800,27448393772),(801,14905203422929881440260),(802,1751958535203831884),(803,1769972933713313868),(805,1824016129241759820),(807,436896997912608790),(811,136349106503689),(813,490950640211165228),(818,3547457),(819,153935184920598),(821,3252551),(827,153934379614228),(830,12544240871071811928084),(831,3318097),(832,1783483732595425356),(833,3318109),(835,80273342496875),(838,756685010740740136),(841,9187586561774072807608),(842,563016481123344404),(844,999901932352168078),(846,486445391383609431),(850,68725987008582),(852,1026900988382969956),(854,1134987379439861884),(855,70126220933327874010955926),(856,963850593599782998),(857,67103315980377507874783391),(860,100065357119620),(864,901327955542047014129838358548),(865,3514721),(866,1035908187637710950),(868,1008886589873487968),(872,3481957),(875,3383655),(877,186925366075460),(878,3481959),(879,197369115754501),(891,1040432681274671254),(892,135802304028831),(893,1013423726283374737),(896,563017031751532604),(901,66524480405536),(902,107605761594952351419375652),(905,10604380193),(910,463926292795129878),(916,93091199274966624147505158),(920,762603102947862040828394504198),(940,186925366157403),(943,139104932896952),(950,1117012568181407864),(959,188023401308247),(960,195720318345317),(962,7932928714643804070023),(974,136904567431383),(978,544968543817842708),(984,193520556679200),(996,846783026873813153361980653572),(1002,1116972980930379896),(1008,9335065933273747808416),(1014,1878069772278227021),(1023,871547268379142867151990652960),(1027,13691822217),(1031,1540287703718486098),(1033,3579091732647238598664),(1037,139103322226833),(1038,32947139744651717431099436),(1039,3416421),(1040,3468379737510031573000),(1042,3383639),(1044,3416445),(1045,37783433305411993916112928),(1046,563009333559541792),(1049,463918593932075030),(1051,28412966764657727915606036),(1053,1139547610493419735),(1054,3383679),(1057,1612349146651205702),(1058,4612231013362706186300),(1059,2891897),(1060,463926293131091990),(1061,209460992016416),(1064,4501501003276764282912),(1065,1724931989905735712),(1066,463918594938552340),(1069,1153060607593136290),(1071,3416405),(1073,1139538264443338948),(1075,153934245396487),(1076,210015110414430),(1079,1837528577726980174),(1080,1720443784515035223),(1081,2629913),(1082,3579082725450399875092),(1086,6789135974591974047796),(1089,32039855025576994014421010),(1090,1824016129711661132),(1091,414368551261077512),(1093,121504424468540),(1095,229256563826765),(1096,1153060608197492924),(1097,1153058408905760952),(1098,9187514495383337353363),(1102,193520556802065),(1103,1117016417613045880),(1104,3416373),(1105,140754468577468),(1106,61029741084716),(1107,77379554490089513927573649),(1110,828762948495548566),(1111,3514709),(1113,126039962567322489535889461),(1115,9150409306713055330424),(1116,8191129076934062030993),(1121,9076626847212990808115),(1127,68727597662268),(1128,208915598639164),(1129,208915598770236),(1130,8302039254093500825732),(1133,18790645777),(1134,1139530566855147724),(1135,4095654622005155184716),(1137,16980295862),(1138,3449161),(1139,1783483733065326668),(1140,3579082725450534092808),(1144,32040076400018327283007504),(1145,1107986675685048467),(1148,7261914758813403911698705398923268),(1152,139102919516319),(1156,1878060425020145732),(1157,414376247842488340),(1159,3121495),(1160,3514711),(1164,208915598770268),(1167,9150598493085333971064),(1168,4612122917624860950560),(1172,32040113316021720032788484),(1173,3121433),(1174,3514697),(1175,180325276237865),(1177,1153058409375268966),(1178,186923755470868),(1180,186923755470930),(1181,1878069770264805436),(1183,66523205206036),(1186,1531349229846102036),(1187,1107986675685154966),(1188,8389402677),(1189,37388999907752435237147534172206727301),(1191,8389361717),(1192,67101803230257777208451222),(1194,180326685523976),(1195,6652892822303616835679901888675848),(1197,153934379614230),(1198,15302434981),(1200,1878038432035807252),(1203,2213847999418753777672),(1204,15302312005),(1208,186926976696388),(1211,66525822763076),(1216,1261055727171174407),(1217,3481929),(1218,1333121018595975206),(1219,8707709976289488437393),(1220,463918594938707988),(1224,3579082725447983857672),(1229,1261037034869424133),(1231,7674638263316085088398),(1233,9076626847213795205143),(1234,2810153),(1235,136904834859108),(1236,127558718431395),(1237,1697883450549518372),(1240,162730942472230),(1242,7674633752569565028488),(1243,123157517148213),(1246,180325276221445),(1249,1837526928593756238),(1250,9150598490336890331256),(1251,1387137825308483604),(1253,1130522268155822230),(1255,499956189527375916),(1256,77380403053827703919214752),(1261,11807303344999421444116),(1264,9445746394417134690464),(1267,1585320400987480096),(1268,1107986675685277719),(1269,123709890871443),(1273,123625283092460846325055492),(1280,309517049787051110161522548757),(1281,1697925785169985596),(1283,1040457422433992870),(1284,175930249420817),(1288,12544263402265765904390),(1289,1612349146651205670),(1291,51682885238791),(1293,67102172214685994126139542),(1294,8301827554674377588872),(1295,8117414159882596286597),(1297,18790662161),(1299,544994935452770372),(1300,762648444787333532176175505428),(1301,138553766936645),(1303,1333157302144147492),(1304,1139540462862303411),(1305,8301823051074750234764),(1306,558504632004280364),(1307,544996034964373574),(1309,186923487027268),(1310,193520556793888),(1312,62870046294216368882516103),(1313,8191322730618527293575),(1315,162730942472228),(1316,139103657795686),(1318,180326685605929),(1322,139103657705574),(1323,68727597793372),(1325,10920657159013529616391),(1328,4575283472122610548780),(1329,25636462686),(1332,116010826260646),(1333,14094852772111974023247),(1336,195719848542244),(1341,1612345298024325127),(1342,153934379614213),(1344,66522601144340),(1345,108211847827261846859669536),(1346,66522601127944),(1347,66522601144328),(1348,1603340847884836932),(1349,1603336998922854436),(1351,84936484700425097595879477),(1352,544961945942671368),(1353,210015110160455),(1354,1612345298225651719),(1355,841832173853807735647500288004),(1356,14094897806459651350560),(1357,12214992905),(1358,108312969494662),(1360,15089670863666976956420),(1364,14094897793815267631136),(1366,16510541987),(1367,70126220757663846895992982),(1370,7637744768021773295756),(1372,9334899274795613192337),(1373,1139514072368562335),(1375,1008921229388414992),(1376,13208332681418425835527),(1378,981902380337037398),(1382,208919893876828),(1383,123315045764145496264917068),(1388,1585335794821480480),(1389,14362632313),(1390,1477237308465381417),(1391,138550679707741),(1392,186923755429908),(1398,7674633752569565028492),(1400,99143944944950097314693188),(1403,13209345994085242626116),(1404,812120705626194500529724391430),(1405,9335065932173363380383),(1406,1783494179029753934),(1407,1139536064882180192),(1408,186923755470853),(1410,1711436586065690677),(1413,101167352037399),(1417,1153060609606852828),(1420,762647537207507091267726516244),(1421,999917878962077875),(1422,29319919527919614859411478),(1423,1603411766250586180),(1425,1333122117302255623),(1428,1139534415548506271),(1430,1333125416306974761),(1432,1153058410315161784),(1434,52896666541324006669254792),(1437,1139547611433050296),(1439,74357424237336549335089320),(1441,4575283472122610548773),(1444,3800421137434477248532),(1467,9445746397715736666272),(1468,8191327264457945768071),(1469,136904768757975),(1470,1139538264443338916),(1472,175925887311889),(1473,210022761750653),(1475,727939876666342372480336977925),(1476,74357129229057803783684231),(1484,188567720722440),(1485,923334691372802184),(1492,968374537145335958),(1493,126035018141776923609833493),(1496,1139536614974103716),(1497,8412679160297299820596),(1499,1139548160517439581),(1500,135252279746723),(1504,169876023050248),(1506,886464203846024866999950450725),(1509,139103724937380),(1511,68727597793340),(1514,563010433071169568),(1516,1878069770600349756),(1517,3911137635074149244972),(1518,16979877909),(1519,188022327394323),(1520,188023401275411),(1523,154487692648470),(1524,423386195876298772),(1525,968374537145335967),(1526,734167012603887702),(1527,1112507315259490436),(1530,1540287703248683030),(1535,1711436586065559597),(1536,1711436586065551420),(1539,477433793142685740),(1540,27179261958),(1545,139104932520105),(1546,9445872504002122743953),(1548,153935184994326),(1550,1008926177124515936),(1553,1585335794821341216),(1560,762659319474213650280250245124),(1562,123706333732904),(1563,841831266126312761059641966596),(1564,141304224202848),(1565,129757876101316),(1567,10920927384338698674184),(1568,1639370194458083389),(1573,9076784491345179041942),(1574,224857241919541),(1576,463926293131092009),(1578,9187491980684071469263),(1579,828762947891486855),(1580,162738928484393),(1595,1044961020786090148),(1596,12544200338675702603813),(1598,981897982156013608),(1600,10773132750418941878293),(1606,224868918501382),(1610,222108462850101),(1612,1603338098971279396),(1613,8191322758108935544991),(1614,115456917242673516021121068),(1615,26642366473),(1616,108209708004950944006864902),(1619,119696200490826643832160324),(1620,119860593524918),(1624,828762948092813447),(1626,8264965591174996852832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67c12680271635 0x34c0e18b790d1a 0x7cc3c983ef0e8e 0x217c020809504fe) (w 0x1c1c361845b0dfe 0x1fc3ca879f0b06 0x108c2158c7d081a 0x7e05187a1003e)) (q (w 0x7c013c27f0469 0x7e05187a10082 0xfe1e38351007d 0x932020c9710499) (w 0x384178405981aa 0x3d203fc01f01aa 0x38c01b40a38c8e 0x941348aa0806f))) (q (q (w 0x16f451d83c70672 0x13f427f86ff10be 0x295c467845b0b0e 0x32c20b879f108e) (w 0x1e5c174879b0f42 0x10c1eb40a7803e 0x133c0ac861b0656 0xeb453081870173)) (q (w 0x16f449c8219004a 0x217c51d890908b6 0x188c640849e8187 0x32e20a89c314c2) (w 0x166c2a68b1f0b8d 0x3d610c821281c7 0x191406586e30d81 0x103420a80e306fe)))) (q (q (q (w 0x3d415b8a3b0b56 0x32c06183c68197 0x30e40f885f0b56 0x32e42f8c790b79) (w 0x1274530854d06fd 0x298424c410f893e 0xf142a7855306fe 0x32c20a810f04d2)) (q (w 0x207c2d580f50186 0x2bc2061c85f1476 0x1264334854d0366 0x105453086470f02) (w 0xeb405c844e81eb 0x24e42498a61004a 0x207c484845b078e 0xdfa05cc85f1476))) (q (q (w 0x2e420680f501c6 0x217c51d881f0b56 0xdfc0d980a28173 0x13e42a684150147) (w 0x20f440f87810932 0x28ec383892d0dfa 0x38e2c386ff10be 0x28a05cc2170171)) (q (w 0x32642de8a8b0a9a 0x9fc07180b9093a 0x1b0c51d80c30152 0x217c40f883d125a) (w 0x161c37f86fd0e0e 0x1e5c17483c90f36 0x23e2051c0a7003e 0x2c0449c80b98f62))))) (q (q (q (q (w 0x9fc2e4840d02ae 0x29c2e882e90f36 0x1e7c00587990912 0x1b5c00f87970146) (w 0x1b4c36188af0d96 0x22bc070867c8187 0x1e64244849d0da6 0x38e00f87970016)) (q (w 0x30c28682c70f1d 0xba424e80e304fe 0x7c3cb8489014e 0x28c3cf800b0f32) (w 0x9fc141878e8187 0x5d4051879f014e 0x28f43d88a6081c7 0x55c35e86d91506))) (q (q (w 0x7c3cb84890246 0x2c3cc85d10b56 0x55c05c83c481eb 0x1b5c45786c301c2) (w 0x3d43c086cb0da6 0x30c07181850306 0x122405382e90f36 0x2c3cc801f0f2e)) (q (w 0x38a05cc0a30f3e 0x19cc40f8c990246 0x2c2e887990172 0xba405380a30f3e) (w 0x1e82051c01f0f2e 0x31542068429129e 0xd41f48c7d088a 0x732053c0a30f2a)))) (q (q (q (w 0x1e5c174835b0196 0x1e7c2c386ff003e 0x76a05cc34f014e 0x2bc42a9866f018a) (w 0xcac3c084990086 0x24b405c84cf0646 0x1bfc383885f103e 0xf24053879f0b0e)) (q (w 0xcb400f879705d2 0xa2c1544043869e 0x148422284d107ce 0xc2418e856518fa) (w 0x9fc17d855d066e 0x25dc2ea842905fa 0x1bfc44784cf0f42 0x2c2bb879f0b0e))) (q (q (w 0x7c3cb82e90ec2 0x29e1a780a30f2a 0x2542de81750695 0x13f41ad885f0f42) (w 0xba42c38a270dfe 0x28c3ca801f0f2e 0x30d44f04095865a 0x175c01a83e918fa)) (q (w 0x29c3cc80950f3e 0xd3c05187950086 0x5741fc813a8087 0xfa401a85d7088e) (w 0x2563a380a30f2a 0x29e06f8c090c85 0x2e651188db152a 0xf1408683ab12ad)))))) (q (q (q (q (q (w 0x326454a80a70156 0x23e2053c48915ee 0x2ae1e281150042 0x23e43d0861d194d) (w 0x2ac06f807f030e 0x1e543cd80b9014e 0x1c2430b80430146 0x1bf436b8af710be)) (q (w 0x85c383892d0912 0x161c37f881f1932 0x2543cf82e9144e 0xf1203fc01f0f2e) (w 0x1fc070803711f2 0x122402182e90f36 0x1c2413a801f0f2e 0x1bf436b86ff10be))) (q (q (w 0x1e7c2c38707125a 0xc344aa4037812a 0x19a422780010042 0xeac19c86470c46) (w 0x255203fc55314e2 0x33204ac32b06de 0x85c03f80950042 0x1e6c2a98a710932)) (q (w 0x7c3cb82e90792 0x1bfc40f885f0086 0x1e7c2c38707125a 0x1fe01b87990016) (w 0x94174881f00a5 0x217c00f879703b6 0x332029c5870dfe 0x20a4029854d0112)))) (q (q (q (w 0x5d41a587a1004a 0x76c06a80a30f2a 0x217c00f879700fe 0x2c3cf85870dfe) (w 0x222029c0370f32 0x188c22781870a9a 0x1b6c02980950672 0x5d4012834b0f42)) (q (w 0x28c3ca82e90f36 0x24b4414881f0086 0x1fc0ed80d50e0e 0x1bfc42f801f0f2e) (w 0x1e64005879f0b0e 0x11c5114025806e 0x2bf40c0866b061a 0x175413f85c880a7))) (q (q (w 0x27404f82d8812b 0x2740298954813b 0x19ac3458af1072a 0x185c3328afd0c8e) (w 0x1b6c383892d0e12 0x14e2c386ff10be 0x276549837312ed 0x2543d0842d00a6)) (q (w 0x1034012849f09f6 0xf243cd807f0782 0x1e5400f879705d2 0x207c42f80430146) (w 0x161c37e883d0dfe 0xdc3cc800b0f3e 0x16b413383bc804b 0x1c344b0893b0926))))) (q (q (q (q (w 0x1e5c17482bb108a 0x1c2413a86fd003e 0x1e7c2c386ff103e 0x9401b87990016) (w 0x175421488b28087 0x1bfc01280430f42 0x1e64005879f0b0e 0x7c3cb82e9006e)) (q (w 0xf1a012c0a30f2a 0x327c57e40378b5e 0xf041938af701b2 0x217c4c186dd15c2) (w 0xea40f9869f0d46 0x27ca021c3010912 0x7ac19c862b170e 0x2f7c2ce843b087a))) (q (q (w 0xc0402183cd17ea 0xea40f9879b05d2 0x1e7c00587990912 0x1e5c0128793000e) (w 0x1124453401f803e 0x10e30387f4804b 0x1a5a029c42f0981 0x1fe49a82e908d2)) (q (w 0x27e03285e70339 0x1541b1813f0fa9 0x32c412a8787115a 0x39c1ec40a384da) (w 0x1f52051c0a3116e 0x29e00f807300e2 0x2ae07f81bb1751 0x1ee205cc59f1801)))) (q (q (q (w 0x158c2e140c3800e 0x141426f85d1094a 0x12e2065cbb304fe 0x174415081dd0852) (w 0xe2066c7b91826 0x304c00f80cd09be 0x11c12c40cd8f72 0x137c0ee8324808f)) (q (w 0x38e0e580cd0fb2 0x16442cc857504f9 0x72c06685d107d6 0x32c3ec40e381c6) (w 0x32e07181cb019a 0x32c11a82770ebd 0x3343ec80e3064a 0x7c60987b88197))) (q (q (w 0x280c2c140cb8196 0x2b141ce89d0819b 0x2c4c2d1874f15f6 0x17f421480cb0baa) (w 0x3d60fa801e81c7 0x7a086c195003d 0x112c60e410f83e2 0x8e4320411b889a)) (q (w 0x14da091cc4d05b2 0x4ee0a68149011e 0x2ee414a81af00a9 0x1d420a4c26d04aa) (w 0x55607e814f82ae 0x56639980070e7d 0x97c07f857b0441 0x1d741c18289076e))))))) (q (q (q (q (q (q (w 0x61e07f8220830b 0x233a0cac2311465 0x7c206817508da 0x15413583a704a6) (w 0xedc073807b032a 0x88414a80f7034e 0x1d3c3848631030e 0x54412a80070b06)) (q (w 0x6160c287130e8a 0x6142bd80070e9d 0xcc4a58158830b 0x1c3588153005e) (w 0x15f40a880f901e6 0x160416a89aa8067 0x22b4149801f034e 0x61c4458032830f))) (q (q (w 0x4c415b805502ea 0xa041b483ff06ee 0xfc2019c57b030a 0x1c3584187800e) (w 0x4ac1cf8a40832b 0x13437d8145002a 0x23c2af855b0416 0x6540a981590526)) (q (w 0xcc07380e5030e 0x6142be81510af6 0xa940a081328067 0x2bb402a413380f6) (w 0x39c03d82210266 0x13452041418ee2 0x5041f88220832f 0x5440ac83a3000e)))) (q (q (q (w 0x54c01981850afa 0x67607e82208283 0xce0c280330282 0x6720a0c1570e69) (w 0x616019814f0af6 0x6140ab80070fb1 0x5943f740338066 0xa520c2c03302ae)) (q (w 0x1ec02a802f166a 0x15d40738223043e 0x55c3ba87ef196a 0x53c0a98141030a) (w 0x616019815104aa 0x68e048807b1465 0x3e40d7822d0809 0xacc05841ad8122))) (q (q (w 0x28c07382a700f6 0x15d410588b7138a 0x6b414a8a690ab6 0x4ca058c2550122) (w 0x12c459f413381ce 0x22dc0d6c00b0aea 0x4ce12a80550266 0x2c409981ad0f0d)) (q (w 0x2d2400f40b184aa 0x88c06a800b0eaa 0x1d3c1d480c904aa 0x83c1b183b701fe) (w 0x2c43ad875701d6 0x3260198151030a 0x52411682310809 0x32402a8107052a))))) (q (q (q (q (w 0x1d6c2ba874504aa 0xcc0a881850162 0x1cdc0ba871c8163 0x1ce407382a7053e) (w 0x3cc00587330036 0x1c4c39f80fd01f2 0x95407580b102a6 0x59439f40b18066)) (q (w 0x326058803302a6 0x2902083c0b102c9 0x22e4025891f0106 0xe8c3c3808f0116) (w 0x2bb4041876c8267 0x156c2af81c70416 0xd7c14986fb0146 0x1d6c09983a30442))) (q (q (w 0x61405880c9020e 0x252019c1510066 0x326a051c4290a1a 0x6400a82dd088e) (w 0x168c285800f11ba 0xd1c04a8afb0aca 0x206a04ac42902a2 0x25c00d8771088e)) (q (w 0x25400b800d0026 0xd741d3401b82a6 0x2dc55a808f00ea 0xe8c12482150116) (w 0x25622384010102 0xb54058cc5917d5 0x9542c187090c62 0x1cfc019826d003e)))) (q (q (q (w 0x5442bd8aad012a 0x54c019826d044e 0x22e410a83a6812b 0x65c3ea40c98276) (w 0x20c5768055074e 0x1bec1bc80c9123e 0x3261d18255053a 0x1be40418aed040d)) (q (w 0x23c064891f0116 0xe9c3ea88b70276 0x20c48f40c98746 0x1540b480911466) (w 0x1a6408041078746 0x247c37d8093116e 0x4061d1842706f2 0x47608e80e5026d))) (q (q (w 0x1cfc08381010192 0x61c04781448193 0x40608e83a7032a 0x41e0ca812b09cd) (w 0x65407c86fb0029 0x10fc083813d0106 0xe8c0808121023e 0x15ba07cc11d074e)) (q (w 0x51400c82df051a 0x20c00a84a10272 0x68c2248443025a 0x1540b480911466) (w 0x1c02080c3a304aa 0x1034098859d05a6 0x32400d810101f2 0x544019822702a6)))))) (q (q (q (q (q (w 0xcc1138159012a 0x1e1a00dc09502a6 0x89c04a801b15b6 0x2c43ec401b8066) (w 0x9b400f8255000e 0x1fbc2c087090c62 0x55c01982270036 0xdcc526401b85aa)) (q (w 0x20f43ab82d3020a 0x224383892d0dfa 0x1bfc447859d1052 0x2cb432d40958b02) (w 0xb544678bcf0836 0x9b400f809505a6 0x160438486310eae 0x6c01982270eb6))) (q (q (w 0x1114451817c8067 0x1d3c40d85d50882 0xcc3ae827f012e 0x6e00d814f0e26) (w 0xc943a785350ea1 0x304c59d801f012e 0x692019c575044e 0x28c19b834b0402)) (q (w 0x175413f8429066a 0x9644ad409581aa 0x5d459180df01b2 0x35400f827f0586) (w 0x161c38486310c2e 0xfec3aa875b012e 0x25c00d80950ea2 0x7c49f8033003e)))) (q (q (q (w 0x1d74019875b0036 0xedc07b82208067 0xcc136878507fa 0x1d7404b874f0af6) (w 0x108c654403384aa 0x138443140958856 0x2c64d482f68147 0x323419c40c985b6)) (q (w 0x3e623b86db0302 0x236c1e283ab11e1 0xc1407c878b17ba 0x24b411f832706de) (w 0x1bfc383861710be 0xbdc2c2834f0e12 0x134c00f86c500de 0x1e743ea80c909c2))) (q (q (w 0x114c16d82e30d0e 0x19cc56e40f985f2 0x1e1c26f80b08203 0xb6c07c86b1000e) (w 0x149c2a040b185f2 0x2a64243860a81f3 0x137c06482f8820f 0xadc02c40c985f2)) (q (w 0x105c42f8bd9078e 0x16407083c680b3 0x105c2bf86ff10be 0x55c49f405982e2) (w 0x2ec400f8bdd023b 0x1b2454e82e10f16 0x1f5416d82f90162 0x2a7417180590192))))) (q (q (q (q (w 0x3243ea80b10d92 0x7cc5f640b185b6 0x47e54b87808193 0x199a095cc130d71) (w 0x1c2430b80eb02ae 0x2fbc1f1412d8b0e 0x237416f82dd025a 0xd0c19e86ad0692)) (q (w 0x15f422983ef0192 0x4de17488b2825b 0x3842148a290d52 0x9d437f85d50162) (w 0x4b436485850e12 0x4ac00f412d8d5a 0xd24096876d0562 0x3241a1833d0d5a))) (q (q (w 0x28e05183968257 0x1db4051812b0d51 0xd2405882e1025a 0x3241a1833d0d5a) (w 0x4ae19286c88147 0xfc2064c0170191 0x111c08d412d81fa 0x4e60a981408237)) (q (w 0x225209dc6a503e5 0x77c0f9413d8016 0x960af80248283 0x143a0a2c7ed03e5) (w 0xb3455c4149876a 0x566275865a829f 0x20720afc4ed11bd 0x10d4181416989d6)))) (q (q (q (w 0x5f615d81be82e3 0x602084c4370211 0x37c0114181882e 0x1e042d68baa8047) (w 0x7c08584891092 0x1a8c36e8983178a 0x326442a84910086 0xea45fa869f103e)) (q (w 0x7a021c2e903e6 0x91400f410b89ca 0x61e123801e830b 0x7a0c7c18f003d) (w 0x138c00f418d831a 0x68e270801e832f 0x7a0d2c4db003d 0x92c00f41ad8546))) (q (q (w 0x6ee120801e8367 0x7a039c073003d 0x64c00f407180e2 0x6fe136801e8327) (w 0x7a0d7c1af003d 0x6e400f41b18362 0x6de0db801e8373 0x7a0c8c191003d)) (q (w 0x79c00f41c383ca 0x6d60da801e839f 0x7a031c063003d 0x7bc00f41db83da) (w 0x71e0e581c6803f 0xaa20d0c1cb0341 0x72c03a41dd8396 0x72e0e5827880eb)))))))) (q (q (q (q (q (q (q (w 0xeda0a5c2bb0295 0xd2446e82dd1936 0x32416f833d0686 0xfda0efc6b90d5a) (w 0x46c0968325037e 0x15bc04b81df076e 0xd0c1a488dd0af6 0xb8435c8255067a)) (q (w 0x1ab405180c905be 0x4b405e8c9a8147 0x1ae41db80bd8af6 0x28c28284a309be) (w 0xb7c16e80b105c2 0xd0c1a488dd012e 0x28e35680c9067a 0x326c21780a50235))) (q (q (w 0x1c1c41486c30d72 0xb7434385850dfe 0x28c248833d05be 0x2961db84df0faa) (w 0x77e15f841d11a5 0xb7c16e80bd0d71 0x2f62be83b70792 0x1ae20f0c10d094d)) (q (w 0xb74416842f1936 0x13ec051815705be 0x1f543ce84a3183a 0x2c417083b7017a) (w 0x2941a18349067a 0x129c11281a0814b 0x68c0f040bd8946 0x2f626f80bc83c3)))) (q (q (q (w 0x1ae42bd81cb1771 0xac435480a5017a 0x129a0f2c2e10162 0x68c05281e782da) (w 0x7b60f282e10162 0xba43c0803707b5 0xde40f885f01c2 0x7b4354846f0145)) (q (w 0x7be4a480a283db 0x42c0f78b7b0d91 0x7960f687d503ca 0xc0434881c505d9) (w 0x2b8424482e9006e 0x15d40d68b310d52 0x252436485d70d72 0x384051800b0d8a))) (q (q (w 0x6520e2c1e50d62 0xac4354419583ca 0x6543ea81c5017a 0x90a05ec2e10162) (w 0x1aa417480431346 0x9542ba82271662 0xc042eb80bd0d72 0x1ae20cac00b0d8a)) (q (w 0x175c0ca810b0542 0xf7435c4195817a 0xf241f580bd0216 0x137c1ee41c5832a) (w 0x71462886b90d52 0x2c36280bd07d6 0x65436484170792 0xb720cac7d50146))))) (q (q (q (q (w 0xedc07e8c9b128e 0x7435e8ad9085e 0xb840f086a905d2 0x55c05180630162) (w 0x42c5bd86c90ae6 0x65435887d5017a 0x7144a382de838b 0x18c1db86b901fa)) (q (w 0x6543588573017a 0x137c0f341c58faa 0x1f5417080b1014a 0x224a0f3c1950d62) (w 0x89c09581ed8bae 0x7140ca80bd0d62 0x4ae35c87d503ce 0xf9c16f816f1751))) (q (q (w 0x1ae412a857b11aa 0x161c095416f817a 0x6fc0b98162832b 0xb744aa89470d52) (w 0x45c075816f05f6 0x185c414892d0232 0x65438486ff0e0e 0x2f405186b90af6)) (q (w 0x6741db416f8256 0x1bc05e81bf0af6 0x1ae20b7c6b902de 0x5be0b780bd0036) (w 0x2c40f0833b0d51 0x1b2405180bd05c2 0x2920cac12b02de 0xf240ca832510fa)))) (q (q (q (w 0x1b2405180bd082e 0x1a520cac12b02de 0x12a441484fb02e6 0x16040b680590dfe) (w 0x6540df8325014a 0xf2405e82e10162 0x4ac0b786c90146 0x1c09540598d72)) (q (w 0x2872051c0590d62 0x1ec0d980a582c2 0x6dc0d2801e8163 0x73c14c8058803f) (w 0xbfc08f402f805e 0x61403980b680b3 0x2c3fe407d80fa 0x10e44e140bd900a))) (q (q (w 0x81a08fc46708ca 0x4aa0b0c1870376 0xd400c8015001e 0x175c2be8b7713c2) (w 0xfa405d412b87d2 0x5b604781c68177 0x9ea016c02d00e9 0xa4a0b9c1b71616)) (q (w 0x9ba0cac1b501fe 0x3d206bc0d704a2 0x3f40b2419d8366 0x97407b8296838b) (w 0x7860d78206839f 0x79e085818701e9 0x5620f7c10d063d 0x42c28a41f186b6)))))) (q (q (q (q (q (w 0x676039819c83eb 0x26020fccbc104e1 0x806077830b0c66 0x273c4218bdb10d1) (w 0x3400980c88417 0x326457b8b428193 0x3d2109c4890f02 0x6c40268207031a)) (q (w 0x5400c816e809b 0x5be212841f001e 0x128c5be858f02cd 0x2c4c157856302c2) (w 0x14142d580c91122 0xb8c05440c98346 0x3844488a29056e 0x13ec27a83da8153))) (q (q (w 0x207c05480690f7a 0x1c2437f827510be 0xec0d040698b0a 0x13602681da8077) (w 0x6400a800f0145 0x560e48146801f 0x1f2200cc09102d9 0x203c2ab83af01ba)) (q (w 0x2040c2822a8123 0x3fc1e940a98322 0x30c206ec1bf036a 0x187437240ff8aaa) (w 0x292440141678312 0x59e0b3843082db 0x5f20c4c093001d 0x144c054418d82b2)))) (q (q (q (w 0xb8c2b580408153 0x13ec020c4ab094a 0x1bfc17184748343 0x682066c583019a) (w 0x95c10d41a1856e 0x2040c280b68363 0x3ec02d40b782b6 0x16e18981b900e2)) (q (w 0x71a0c2c1a9080d 0x287c12641b98462 0x85423f41db81ce 0x66c2898986842b) (w 0x1440dc419b84fe 0x16cc20d815880a3 0x8642d841b98b6a 0xaf438542198e02))) (q (q (w 0x3ec5c4421b8472 0x3400980a2844b 0x13c64d400d802e 0x327c0b580d68027) (w 0x10e447384710c3a 0x30da00bc0610046 0x8e232838b0642 0x5a027c1890169)) (q (w 0x9d41e4840b0662 0x1b0c3d886ff10be 0x2a142c387090e0e 0x298c011401781c2) (w 0x2a140338061002e 0x1bfc42f80e10f62 0x1c1c36186fd107a 0x2e6c02740178b0e))))) (q (q (q (q (w 0xe6c007402382b6 0x8e0d98b9b0046 0x47200bc157002d 0x532027c01701c2) (w 0x56c07e8093089a 0x5ae09189c2816b 0xce20c4c43908ae 0x10cc1c784590246)) (q (w 0xbfc2a68a368247 0x782115c53b0a36 0xa5c149820904b6 0x8b600587be83c3) (w 0x3c4098c151535 0x8c61b684390716 0x8ce332827513b5 0x17411dc15b0045))) (q (q (w 0x236c08c872f0483 0x228433181e28487 0x8c4121860f0c2a 0x3840ab874b1202) (w 0x6b40dd83c90662 0x42c2e8851510b6 0x1cfa0ddc00d0ae6 0x78e46d81190482)) (q (w 0x182c320838b023d 0x228433186c713b6 0x78c30786150c2e 0x384402875b1202) (w 0x103420784150376 0x1c945548a82823f 0x47a0ddc6c70dc2 0x42c41d411f82ae)))) (q (q (q (w 0x47c20b880c83c7 0x65e0cb85928463 0x78600681e10c7d 0x204c0c7805d03cd) (w 0x6bc1c581e5040e 0x2214325825d04b6 0x7840ca82970526 0x340d681570ae6)) (q (w 0x81c12d8296831f 0x3f40c74195801a 0x1d7407088090f8e 0x8c420b840f082a) (w 0x1414117411f823e 0x217c0c7c48d09a6 0xac430787f91142 0x203407081570cee))) (q (q (w 0x78608f8801082e 0x271c4e7818903a1 0x228441e86630a0a 0x183c30686150ff2) (w 0x201420686770562 0x38420a840f02ae 0x47c20b880d03c2 0x2df401d84a28313)) (q (w 0xee2828b130ac6 0x38409287f3134e 0x200c2e8885b03f6 0x2c20b811f081a) (w 0x27a0e8c00d0312 0x6ec0b5409f90ce 0x55c30a86170cc6 0xea0b5c1570cee))))))) (q (q (q (q (q (q (w 0x5aa01dc5d109be 0x7ec01d80e10fea 0x3420685d110b6 0xee4404816a8377) (w 0x6240e882b10376 0xd0208fc11f082e 0x6b43dd403b8076 0x15cc01d81f502d7)) (q (w 0x342e8885b03f6 0x4440e6860e8313 0xc5c4e580eb01c2 0xdac17182f90012) (w 0x12140378151025e 0x228c1ce85c1056e 0x49c0f1800f0a16 0x6243ce83e90176))) (q (q (w 0x2a2004c00b0ba2 0x103400440a9859a 0x3a41564111823e 0xdac1b282f50492) (w 0x141c1d0808315da 0x3a605a815b001e 0xdec093c8731701 0x4f462580e8825f)) (q (w 0x137c2b9800b01fa 0x1eec09787350ea2 0xaec20682b10fce 0x49c148413d86a6) (w 0x141c57680f8824f 0x3e60ad83a10106 0x7ec12485090a85 0x2d407c811b0802)))) (q (q (q (w 0x15cc0e7411b801a 0x48400a8c9a82a3 0x54407483b30896 0x56c07e811b0b1a) (w 0x1cd43a884df0016 0xaec20681270f76 0xac43f3835706a6 0x23cc0744015827a)) (q (w 0x3a607e85730016 0xecc22580130801 0x652009c00d02b6 0x1cc57682f9010e) (w 0x8c07483a10106 0x56c05a8013001e 0x42c2b9800b0366 0x59a009c0fd035a))) (q (q (w 0x198c4ed80e985d6 0x20a401b89610237 0x259c30786151142 0x1cd409c806b06f6) (w 0x2c3f482bb0026 0x1eec1a9859d06ae 0x44400a840d0ea2 0x5fc1a64013823e)) (q (w 0x11ec04682bb0136 0xd4007839d0092 0xf243ce80bb0bae 0x4441a983e9081a) (w 0x1d2a00ac013023e 0x3c0d6839d011a 0x2ec2eb80350b32 0x4c00a83e90216))))) (q (q (q (q (w 0x158c1fa4013881a 0x14343f385c109be 0x562e8803b0562 0x5741fc87e1001d) (w 0x1d6c01bc5d5088e 0xac43fc8b130b46 0x227c40d403b8baa 0xba4547837b0e7e)) (q (w 0x175401d80c90ff2 0x47c3f7840d0077 0xc5c35940498026 0x286c09980b5038e) (w 0x2360ae844701fa 0x134c050c0a100e9 0x234284808f014a 0x100404582490102))) (q (q (w 0x1fe439f87c50746 0x111c0ae82b1025e 0x203415d811f0fde 0x3400981cb0092) (w 0x28a045c0130eb6 0x52405b807d00e2 0xe8c00680b50802 0x46a046c15d088e)) (q (w 0x228441481cd07b6 0xdec4b3860f0c2a 0x38439f865702a6 0x2343e241118576) (w 0x22c08f87ef0222 0x4c024880d0b3a 0x28c12e8bea811b 0x111c20081b700fa)))) (q (q (q (w 0x444046805b0746 0x167408f87ef02ba 0x22c0098049101a 0x1d6c00987c5001a) (w 0x6bc14940138026 0xf9203ec1950093 0x214c29d408b857e 0xbac4de408d8716)) (q (w 0x195c1c989908223 0xb8c063411b8e7e 0x1db402e8083110e 0x56c05a80230582) (w 0x20343ad80fd1896 0xfbc07089490236 0x15ec3f781570026 0xe2c09140238f8a))) (q (q (w 0x185c33186c708ce 0x46e13181190c2a 0x312c007411f80de 0x47a091c57b016a) (w 0x4c0ab80e1100a 0x442011c0230fde 0x2ea2088c2eb05ce 0x72464d856d00a2)) (q (w 0x47e006820680a3 0x15209cc00d0589 0x341dd4055801a 0x5260068950827b) (w 0x22e20b3c00d155d 0x342004189801a 0x5860068160832b 0x652006c00d0099)))))) (q (q (q (q (q (w 0x253c406404d888e 0x10a42ea80c88377 0x8c214803a8393 0x532011c0130376) (w 0x1ffc544403b80a2 0x76436886bd071e 0x60c34b885f10ea 0x14603f893505d2)) (q (w 0x24a201dc0fd0075 0x24bc22f83ad060a 0x217c4c186c70786 0xb9430786130c2e) (w 0x44403788870232 0x28442a98ac080ff 0xe2c42f86d70786 0x1fc18d860f0c1a))) (q (q (w 0x1fe03788870232 0x201a088c94f06a5 0x64407a84ab06ca 0x60e0fd81870a12) (w 0x1ef20c8c2b10fe5 0x7d440141bb8562 0x2c3df81ad1292 0x24043078242839f)) (q (w 0xadc070874b0812 0x15cc0fa8235035a 0x3f403e41d182ae 0x1f1c0d681830eba) (w 0x252426f85730016 0x7d4088407d83a2 0x15cc03e87bb035a 0x38408d407d8f3a)))) (q (q (q (w 0x1f408dc06f02ae 0x15020c1c3c90662 0x183c291837b157e 0x10ac2118409001e) (w 0x141400a82b70272 0x1e7426f85d1046a 0x1e740c183570222 0x384028401580fa)) (q (w 0x16ac0ab87bd039e 0x542b981f5035a 0x38402887fa80fb 0x1f40ab81cf1292) (w 0x5aa028c0150ae6 0x15cc0f181f507d2 0x146028811100a2 0x540dd83990235))) (q (q (w 0x1f6011801300a2 0x541588aff0011 0x8c03e811100a2 0x252440140098026) (w 0xa2c00c814c8027 0x240f987e2802b 0xce406288368033 0x28a011ca170c9e)) (q (w 0x52c4cd405180e6 0x8c27980c500ce 0x23450b84190672 0x55c2ce84370c22) (w 0x1fba011c9210576 0x190203ec0191292 0x16cc16c886f0422 0x1854414866311a2))))) (q (q (q (q (w 0x38408c40c58c1e 0x20142ce843d018a 0x6415d80090fc6 0x26d445b8148818b) (w 0x2c41d18111816e 0x1f14062805d0cae 0x46e03e815d085e 0x5f443782170c81)) (q (w 0x4540fc860f0bde 0xfb423e41398576 0x267c053809313d6 0x3ac0a5c189016e) (w 0x201421e80e10272 0x10bc00c80090fc6 0x6cc03e83a302ba 0x5ae08d81530e7e))) (q (q (w 0x1743e280b10221 0x54c39f83a302d6 0x10bc03e815d0236 0x2143b641118eb6) (w 0x8a409a80310242 0x2941bc802d00ea 0x9244cf80810126 0x3ac0c48133005b)) (q (w 0xe8c3e280e10272 0x57406281530e7e 0x243f18805087a 0x1bc217801900fa) (w 0x1d63ad81110396 0x198c4ed872903e1 0x185445085ef02fa 0x38415d81190c1e)))) (q (q (q (w 0x1d44028085942e 0x24e00487e30032 0x3cc45b80a70161 0x3160ae814a814f) (w 0xf6c138821701d1 0x2284414817d12c2 0x57c43440e98576 0x1c7c4078a6b01e7)) (q (w 0x35407441118d3e 0x253c1d484130222 0x20c0598143026a 0x112448f8379069e) (w 0xe8c0d980a7018a 0x1f1404981530e7e 0x6400487e30b3a 0x1d6c03e815d00ea))) (q (q (w 0xd6c0bf818c8127 0x17bc0be808b04e2 0x22e15d860f1142 0xb61d1815d0059) (w 0xa4c48f8481038d 0x4cc01681890dee 0x452016c3a302ba 0xb407580e10116)) (q (w 0x1f1404281530e7e 0x243f188050eb6 0x72c03a801900fa 0x110c0c440198126) (w 0x1f1411d80b7014e 0xe8c037805d0eb6 0x6603e80190cae 0x2142016c1b702cd))))))))) (q (q (q (q (q (q (q (q (w 0x6d41494075914a 0x21606587e480fb 0xe3c474408b83e6 0x25243ec40938832) (w 0x4e00987e8814f 0x1522046c4390119 0xe8c0d985db1706 0x183c38f837b0e66)) (q (w 0x16744a780e9081a 0x29c2eb810b01c2 0x2ce00c8009010a 0x9422180f9001d) (w 0x103439985db0e9e 0xaec005894f025e 0x137c04280a70bae 0x6400480b30072))) (q (q (w 0x2ce0d68592814f 0x31605389b703e5 0x1c7c08c8a6b0205 0xea4074860f0d3e) (w 0x104c20d859d01c2 0x1cba081c1f3129e 0x4440a9842f0982 0x1f043a580e90206)) (q (w 0x103420d84130f7e 0x64005859d129e 0x29c0f980e10752 0x27a408940c5818a) (w 0x42c05941038c1e 0x2ce00c80c50aea 0x8a062c22d0031 0x1f043dd80238602)))) (q (q (q (w 0x2cc2e885d70f8e 0x3160628019014e 0x175c06281570f75 0x1a4a062c0190166) (w 0x2cc2eb810b0012 0x6406281ad0aea 0x8e01181f28167 0x13b427781ff14c5)) (q (w 0x55c21b8023018b 0x5f420e87308047 0x1a9c34f863104ea 0x295400941118576) (w 0x6400580090046 0x3a004c453014e 0x941d180f90b4a 0x269c3aa87390bae))) (q (q (w 0x6400580130322 0x10340938125012e 0x7cc07082bb0bc6 0x203a009c0b3014e) (w 0xea40f9848b0222 0x1cec2eb80528047 0x8c3f58757018a 0x20cc4c4820101da)) (q (w 0x49c2f1840d0026 0x7cc1d480e10576 0x2cc053801900de 0xc1c2fd40098012) (w 0x22009c43d0a36 0x125c0044019809e 0x9652a88028047 0x3a2027c0070011))))) (q (q (q (q (w 0x1f72029c59d01c2 0x29e00487e9002e 0x2439a80170e65 0x1eec00b87b88167) (w 0x240401b40e98012 0x251207cc429006f 0x384034840d0a4a 0x114c3e387bf1872)) (q (w 0x161c37f885f01d2 0x61c01640698012 0x96406b8175003e 0x174030806701d6) (w 0x9d430b81191502 0x69400485870e12 0x45c0238326803f 0xe844ae8086808f))) (q (q (w 0x48c054814f0856 0x6cc0d280fd005a 0x1fc446d80b30ea2 0xfbc053801701c2) (w 0x161c38486170afa 0x7a00bc00900d2 0x1f6401280e102ae 0x1cda00bc069002e)) (q (w 0x1bfc09b809b1036 0x7e2ea80090b0e 0x161c384861711b6 0x3842ea80c90012) (w 0x6940db807902de 0x1fec1718c76804b 0xbc17d8955064e 0x16c05b86af00ba)))) (q (q (q (w 0x69422380fd032a 0x1d043ae83a3036e 0x1c2430b802506f6 0x242c38707125a) (w 0x96034801702da 0x17543ed8429026d 0x5c01287e501c6 0x7cc00485870dfe)) (q (w 0x35c0ab809e802f 0x1f72012c98502fe 0x5b43f4402d8032 0xbec503402d805a) (w 0xb8c0ea8163034e 0x14145e58c3b02ea 0x1614384863100de 0x13ac277849a805f))) (q (q (w 0x199401287bc80bb 0x1c2413a86310c2e 0x161437f881f00ba 0x9600b87bb0012) (w 0x185c037806500ad 0x5fc06b8631130a 0x242c2870904ea 0x80a02ec15700af)) (q (w 0x72c16b81551186 0x1f9c4c28c3f034e 0xbc01280190046 0x18c4037857d0aee) (w 0x5c2c2870904ea 0x63a011c02d0012 0x1bfc42f870904ea 0x1f6a012c0090b0a)))))) (q (q (q (q (q (w 0x8c132802500ba 0x7a011c02d002e 0x1c2430b8aff06f6 0xac422980090b0a) (w 0xe2012c009005e 0xb4011802501c6 0x643f84023802e 0x29200cc0230fca)) (q (w 0x92428480810142 0xdec0e587410dee 0x134c0e08c1901d6 0x1f1c30b857d091a) (w 0x242c287090fca 0x8c4018019056a 0x14c00bc1f3002e 0x6600485830dfe))) (q (q (w 0x242c180530dfd 0x30fc16a80568047 0x2c14467835b02b2 0x6403781df0576) (w 0x1c2431880170b3a 0x242c186ff1052 0x13b443887ea802f 0x12242e58a128033)) (q (w 0x18f40d5861d1862 0x1bfc12c82510182 0x185c089833104ea 0x19c03087090466) (w 0x1bf436b8157150a 0x29ea012c0090afe 0x3c40008a9501fe 0x9d430b8c9f022a)))) (q (q (q (w 0x15fc37e86d70e12 0x3282000c61d0012 0x141288c3100b2 0x187431380010006) (w 0x9d431f863d0bd2 0x1b5c37f881f10be 0x5c2bf87090dfa 0x8ea000c3310012)) (q (w 0x2fac48082970386 0x1eec3a8857b02aa 0x7a001c7f10e6a 0x1343e340059632) (w 0x103400287410eba 0xc0e683c305c6 0x236c37f885f04ea 0x93c2bf87090c2e))) (q (q (w 0xe00487a50aae 0x1f943ec80e3059d 0xae40fb89db0006 0x9d433280010412) (w 0x94004857f0e12 0x13c01180e1002e 0x5dc1068a468003 0x1608e80088007)) (q (w 0x24fc18282d30e61 0x18c419882750006 0x7e004857f0e12 0x1cc43d2855514f5) (w 0xccc06d40238012 0x61401485e1072a 0xb5c31e867f0d06 0x58c1a888db192a))))) (q (q (q (q (w 0x1bfc42f801f125e 0x1449f8707125a 0x18c400183310046 0x1b5c0378617022a) (w 0x15fc38482750dfa 0xcc401182bb0012 0x185c08a86fd0dae 0x18c413a800300de)) (q (w 0xe004857f0e12 0x5a002c4470075 0xe07080010006 0xce447881530721) (w 0x24430b877f086e 0x1c2413a8add06a2 0x1c1c496892f06ce 0x1b5c1808361104a))) (q (q (w 0xc004857f0dfa 0x2b3a000c0170002 0x13f454440038832 0x3dc05140098252) (w 0x1bf441e83e0802f 0x65a00fc707125a 0x47a011c00100c6 0xd540b44025879e)) (q (w 0xd54094823e8053 0x167448c821902d2 0x18ac057815e805b 0x279c00c80030822) (w 0x10dc438804508c2 0x20f437f882908a6 0x167438386c30dfa 0x43a017c58302ae)))) (q (q (q (w 0x40da81bf0096 0x13cc0bc863e8097 0x24c410864b0672 0x55c21b808d1242) (w 0x1362ce830100de 0x102027c437018a 0x158c13f8001176e 0x2462029c50516fa)) (q (w 0x15e00080cd0342 0x1b411e829b1139 0xf2c2b5821480b3 0x434029405d8002) (w 0x2b7c029c0010346 0x15c02987c680c3 0x1bfc42f882900c2 0x40d1810d0b06))) (q (q (w 0x160c084870680a7 0x24fa02bc7c105de 0x22442e383b101aa 0x103456f827f0a0a) (w 0xb43e340618002 0x28f449686ff1052 0x1b0c0ab84610872 0x252032c5830e0e)) (q (w 0x15b451880a3044a 0x94c1b48223033e 0x34c032850504fe 0x10bc21c803f01aa) (w 0x1b0c030846108ce 0x1bfc383861710be 0x1ee42c1874b0e12 0x124402981dd0f82))))))) (q (q (q (q (q (q (w 0xfe000805702ae 0x118423384330051 0x17c402040299532 0x106000885f1052) (w 0x16d2014c0290b61 0x1f12029c5b11882 0x9cc0d8403f807e 0xc415540578002)) (q (w 0x3407a80a301ce 0x434069805702c2 0x9c3e3400d8002 0x1562013c001007e) (w 0x42415e84af0bee 0x184409d8bd501b2 0x55c2ce84370282 0x1d2a018c0010752))) (q (q (w 0xe042cb83eb001a 0xfc26f810d00c6 0x18fa006c00108a6 0x964604895b0022) (w 0x1fc06c80df009e 0x67c012401182ae 0x1cbc0ad807b15da 0x28c47480590712)) (q (w 0x4401e83050352 0x1ee406a80d300ba 0x2b7c26f804f00fe 0x1efc03781570b56) (w 0x1f043a5803f0016 0x36013800d0002 0x87a012c0010331 0x411040278002)))) (q (q (q (w 0x13e0008222807f 0x94a02bc0010499 0x412a40598002 0x186000818a80bb) (w 0x9fa032c001033d 0x40b240678002 0x1b6000828880d3 0xa7a02ac00100a9)) (q (w 0x410740798002 0x20600082a080f7 0x34a043c001054d 0x4165408d8002) (w 0x24e0008a348123 0x4fa04ac0010649 0x418c409b8002 0x2860008334813f))) (q (q (w 0xcea052c001066d 0x431c40a78002 0x2be00083688153 0xe0a059c0010701) (w 0x410240b78002 0x316000838c8183 0x2b2064c001019d 0x407240ad8002)) (q (w 0x76000801c819b 0x39a067c001044d 0x41d340d38002 0x18e000806281af) (w 0xca06dc0010219 0x40c940338002 0x6e000801a81c3 0x7ba072c001037d))))) (q (q (q (q (w 0x40e240e78002 0x37600080dc81d3 0x76a078c0010335 0x2cc01140018002) (w 0x102011c5d700c6 0x2ce2ce8829159a 0x8a069c0d30145 0x102011c1a301b6)) (q (w 0x20a420980b9056e 0x104c18a80f28083 0x7c30540b98836 0x1c24332806b1412) (w 0x28c03980b080d7 0x234035872f1486 0x1f043a5844702ba 0x2cc20d859d0082))) (q (q (w 0x1e743e285830dfe 0x7243e381a301b6 0x1eea020c00d0f76 0xb2039c00d0142) (w 0x1bfc414832f0836 0xb62c18707125a 0x6044d884b3125d 0xc54035823910d2)) (q (w 0x1c2431884130bb2 0x1c1c49686fd107a 0x1ae2c1806f003e 0x2862d88bff02b1) (w 0x1bc00f802d00d6 0x1bfc41483c90922 0x1cc3e3859d0b06 0x1eec3ce87c50082)))) (q (q (q (w 0x282035c7c1001a 0x1bc00f802d0172 0x1cc3e3859d00d6 0x1bf4414883d0082) (w 0x1f0424885830dfe 0x1eec3ce87c50792 0x6a40544041801a 0x14a035c6230bd6)) (q (w 0x14e37483390826 0x1ae06f80d900d5 0x17ac2798b9917c1 0x14c487877e80e7) (w 0xbac17280730672 0x167400982011312 0x402039c06f0752 0x27ca050c1450252))) (q (q (w 0x37c1d4806b134a 0x28402940a981b2 0x1dfc4418adc8143 0x1c5441288e507a2) (w 0x36405480a10e1e 0x4c180806f00e6 0x1efc2ce83a90f82 0x1f1c3e280230016)) (q (w 0x10447187b90186 0x3600687bb0922 0x152011c3531019 0x28a020c295035e) (w 0x39c02e809f019a 0x68c025800d01ca 0xfa025c00d01b6 0x1ac19c40b181fa)))))) (q (q (q (q (q (w 0x1bc49f822b0f62 0x12443f88a3d00d7 0x18c41e483310036 0x1b0c37e883d0e12) (w 0x12c00685830e0e 0x30e0ba8b228173 0x28f4025849100d5 0x964061805680d7)) (q (w 0x2a1c06a80d900ce 0x17405c806f127e 0x185c53e86310792 0x6c02585830e12) (w 0x5d452d40b9801a 0x364033805704b2 0x1bc49f895b01aa 0x18c453e80b91006))) (q (q (w 0x1742c187090c2e 0x3400d804b015a 0x2aec08f40b98792 0x17404680a30156) (w 0x20c576813c8157 0x56c07883a10856 0x3407e85050246 0x12c11b823d0e7e)) (q (w 0x15c03280aa8187 0x185433b80d50192 0x2fac0d389b10c6a 0xfbc3ad80670186) (w 0x3400d804b00ba 0x12055c0b9101a 0x2b4019800582ba 0x2ae055804b001a)))) (q (q (q (w 0x24fa002c0050eb5 0x118a05cc04b1812 0x18431f80b905a2 0xf24198863d0c3a) (w 0x12440dc861714fa 0x1bfc414821b0b3a 0x3400d85830e12 0x52061c0ab0096)) (q (w 0x1cfc415842f02b6 0x167400d823d05a2 0x17414b8beb0096 0x105c3ad80fd0af6) (w 0x30c3f780ad0156 0x1b0c0144015801a 0x18b431a8829107a 0x182014c59d0c5e))) (q (q (w 0xa40e981d70042 0x12c248863d0c3a 0xaf44258bfe8043 0x2fac0d380150042) (w 0x1743f784170eb6 0x16741e483310036 0x14061800d0156 0x30c025800d015a)) (q (w 0x56074800c800b 0x35401e80870145 0x1d5420b807f0022 0x17400a80330ea2) (w 0xf24198801b015a 0x3400280cf02a2 0x16002879d0096 0x4606a82b7009d))))) (q (q (q (q (w 0x4c4071806b04c9 0x2b43ee83310036 0x1bf441e87090c62 0x342c187070d86) (w 0x2e200ac0050fc6 0x18fc30e80611646 0x29f400a821b0c7a 0x160c38486170c62)) (q (w 0xcc400d84910fc6 0x3400280ad0fba 0x1a400640158096 0x2cc06a81028043) (w 0x840968065010e 0x137c2eb87d9082e 0x15d406780851662 0x6c02e874f002a))) (q (q (w 0x20aa002c005001a 0x10dc0a084170022 0x7cc2ce800d00ba 0xa3c3bf8af88023) (w 0x1c5430b882511ca 0x2a405087190e1e 0x1bc180807301b2 0xea4009804b0922)) (q (w 0x200400d81f30b3a 0x1c402800d015a 0x27c65a4015800a 0x175c00887510042) (w 0x15d400d805d1662 0x140068015019e 0x51c090823a800b 0x56c07d808f00e2)))) (q (q (q (w 0x22422a863e801b 0x1bfc414859d1846 0x462c187070d86 0x8ea00ac0e1004d) (w 0x1efc480805b00a2 0x4439782130f8e 0x2344b484b70f62 0x55c51e87bd0e96)) (q (w 0x1b5c37f881f012a 0xcc438386c3125a 0x1eec00285830dfa 0x15ec05840118f8a) (w 0x29c3a9402181ca 0x39401080050066 0x9e0028011012a 0xa605b806d0145))) (q (q (w 0x2faa01ec0210ea1 0x17411c817b145e 0x31c00082f88097 0x56c007842b0106) (w 0x24c5c08735016a 0x1743f880671202 0x12541e24001800a 0x178454083ad017e)) (q (w 0x2a440e9805f1812 0x984082404f90be 0x2ea40d3804f05a2 0x18f4000859d111e) (w 0x1d4407e804b0c7e 0x18c437f87e700ba 0x1c1c49686fd107a 0x199400d861714fa)))))))) (q (q (q (q (q (w 0xcc400285830e12 0x60088027007a 0x1fbc04a80210eb5 0x600280110002) (w 0x1f2008c0a70261 0x3940368029025a 0x1ee404a80e50022 0x1f8c3ed87d90e9e)) (q (w 0xfa000c0050002 0x334069401181d6 0x28c070819c804f 0x7435e400d801a) (w 0x843a9402988c2 0x12e002803d8f7a 0x1e401f80e1002d 0x15cc03180dd004e))) (q (q (w 0x25a40ab8028802f 0x18c0258adf0f8e 0xa60028001002e 0x19cc304800d0e5d) (w 0x25a43a5808d003a 0xa4217804b0f8e 0x40858063002e 0x4b4034400d800a)) (q (w 0x15d43a7804100f6 0x18c00687b900ba 0x5c3dd400d8002 0x3600680010fb2) (w 0x32c031857303e9 0x3604a8001001a 0x3a43a84017800a 0x600b87bb0002)))) (q (q (q (w 0x14000800d0fb1 0x3607280488003 0x5e07281b518ad 0x200ec1f30001) (w 0x2002014c01d005e 0x2b6401886bb02e6 0x1f140ab80e5082e 0x10dc00e8029100a)) (q (w 0xf2404540298002 0x1060148001005f 0x1f043df8adf0061 0x4458e40318b56) (w 0x4621b83a9082e 0x2c0ab80310aea 0xa4020800100c6 0x20f410d81068053))) (q (q (w 0x1c1c36180450dfa 0x160c37f88290b3a 0x1bf441e8019086e 0x1d200cc0010b06) (w 0x7f40b884830006 0x1fe410e806f009a 0x10dc0ab8019100a 0xa400280010b3a)) (q (w 0x33c0084003803a 0x40ab80310aea 0xc000802f0016 0x4607580688007) (w 0x10a00cc0070001 0x43dd80118022 0x643f7800b0fd2 0x600280030fce))))) (q (q (q (q (w 0x142298aff006d 0x143ed80010ea6 0x7b2001c0050ff6 0x25c0014019819e) (w 0x1f6a001c0050ff6 0x14a00ec005007a 0x1bc320801f005a 0x1bfc414801d0436)) (q (w 0x16743fa801b0b06 0x7600280030f7a 0x1ef400e80190ff1 0x6600280010fb6) (w 0x24ac060401d800e 0x1bc05480130142 0x20408580730752 0x1ef42ba801b019e))) (q (q (w 0x42eb859d0fea 0x743fc800b0fe6 0xe00280030032 0x3a00cc02500ad) (w 0xd421480910176 0xfdc0db848e803b 0x28c1da80f70532 0x15ec07280dd0136)) (q (w 0x1d7200fc00500ba 0x7a012c7c70042 0x3e43a5401f80ce 0x4012801f0053) (w 0x24fc06c8046803f 0x6c5158a7d00de 0x24b438486170f8e 0x9600285810e0e)))) (q (q (q (w 0x9401480f90065 0x182a00fc001003e 0x217c1748759013a 0x223c2ce88290112) (w 0x160437e883d0dfe 0x7e198801f0006 0x228c0078b290e9d 0x17542148067014a)) (q (w 0x3e00f87e50002 0x3942bc81b70529 0x1d64105402580ba 0x1f7c01287dd0012) (w 0x20f436b881f10be 0x1bfc41480890dfa 0x3c015859d0b02 0x2600f87b90006))) (q (q (w 0x114c011801d0eb5 0x114c01180f90002 0x1f8a007c0090002 0x114c011800f0196) (w 0x1d6a007c0090002 0x574095401d8012 0x175c062874a803f 0x76000801d07d2)) (q (w 0xdb402a80d70131 0x7a430581bd0146 0x106c5f5814d0076 0x174223840d0826) (w 0x8740ae808d01fa 0x400d859d0042 0x47 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,224),(1,100),(2,229),(3,991319),(4,991318),(5,2040039),(6,100617059221544),(7,1015894),(8,1121496919442235479),(9,549495785227173967),(10,828760197904244776),(11,100615985356840),(12,846774598091571333),(13,1499169),(14,14429700182),(15,1121520017173307551),(16,118209782210600),(17,64986515028758363179360349),(19,1220742),(28,125358687567913),(29,69521425950584440523841577),(31,135252279746710),(33,56631627538454),(42,1548462),(44,103366442385556),(46,1499315),(49,16711622696),(59,12214829143),(64,140754200363191),(70,14429708435),(81,9798992004),(87,135802304004244),(94,8053940326),(104,138555177050236),(112,11074052136),(114,12416639016),(133,16712015912),(162,229256362385485),(164,8191138089630942093462),(244,1040432131183206535),(245,563017030409273421),(249,1015895),(270,4612235513110284541984),(327,1261055727171272711),(408,876630),(412,1837526928123871308),(490,154486887186452),(633,224855966539780),(748,563008233779347500),(755,222652312633348),(787,3252519),(799,27112849452),(832,1783483732595425356),(846,486445391383609431),(879,197369115754501),(940,186925366157403),(1071,3416405),(1091,414368551261077512),(1115,9150409306713055330424),(1137,16980295862),(1157,414376247842488340),(1160,3514711),(1177,1153058409375268966),(1204,15302312005),(1220,463918594938707988),(1280,309517049787051110161522548757),(1342,153934379614213),(1523,154487692648470),(1524,423386195876298772),(1525,968374537145335967),(1539,477433793142685740),(1540,27179261958),(1576,463926293131092009),(1614,115456917242673516021121068),(1616,108209708004950944006864902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2676383 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x28c02a80190291 0x2fac01d81e9037a 0xba4011888701aa 0x2340ae802100de) (w 0x3f402e84470662 0x7c3e2801b0002 0x24000801d088e 0x42a007c003001e)) (q (w 0x142eb80810072 0x243f180010f72 0x1e0038009801e 0x3e00380e50f89) (w 0x16401f80e1116d 0x6600b8027015e 0x1540068015116d 0x17400b8019004e))) (q (q (w 0x1c007875b0f8a 0x3e00387c4801b 0x29f200acbe7022d 0x30242f382f307aa) (w 0x5e1d480ef01da 0x545f4805f1811 0x183c1478c08802b 0x301c2ec81451216)) (q (w 0x18fc00b8015087a 0x7cc2ce821d0752 0x6c00ac0030012 0x340038805001e) (w 0x42c0408076800f 0x10c499400d8bae 0x1c8c3ac8c9c801f 0x13fc34f891110be)))) (q (q (q (w 0x1a741d481eb079a 0x2400189330602 0x1b7c65040178b3a 0xce4077862709e6) (w 0x1f0400783010d02 0x10ec1d481eb1266 0x2040318017087a 0x342ce85d70216)) (q (w 0xc0008009000e 0x3e47180d0801b 0x26240f580131401 0x25a41d4804318a2) (w 0x3c2ce87c10f7e 0x241e480030002 0x1400680070016 0xc00880088003))) (w 0xc05e80148007 0x1c006857d0036 0x2 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h28 h31 h32 h33 h36 h42 h44 h52 h58 h59 h63 h64 h78 h96 h100 h106 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4151,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1066 85),(R u101 Z2311 101),Z3380⟩,⟨(R u78 Z287 78),(R Z1338 u122 122),Z2485,Z3665⟩,⟨(R Z560 u76 76),(R u36 Z1773 36),(R Z2776 u56 56),Z3860⟩,⟨Z899,(R u101 Z1995 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4007⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1107 85),(R u78 Z2359 78),Z3495⟩,⟨Z373,Z1424,Z2580,Z3719⟩,⟨(R u78 Z648 78),(R u36 Z1831 36),(R u120 Z2839 120),Z3883⟩,⟨Z930,(R u120 Z2053 120),(R u63 (R u57 Z3117 57) 63),Z4032⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1215 120),Z2409,Z3525⟩,⟨(R u1 Z421 1),(R (R Z1525 u14 14) u29 29),Z2633,Z3761⟩,⟨Z761,(R u101 Z1892 101),(R u120 Z2906 120),Z3916⟩,⟨Z982,(R (R (R u42 Z2138 42) u44 44) u58 58),(R Z3205 u122 122),(R Z4059 u27 27)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1288,(R (R Z2458 u44 44) u64 64),Z3616⟩,⟨(R u42 (R u12 Z475 12) 42),(R u101 (R u65 Z1704 65) 101),(R u120 Z2686 120),Z3792⟩,⟨(R u78 Z818 78),(R u101 Z1934 101),(R u121 Z2938 121),Z3982⟩,⟨Z1021,Z2219,Z3321,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4158,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,(R u101 Z2322 101),Z3427⟩,⟨(R Z296 u69 69),Z1370,(R u57 Z2490 57),Z3689⟩,⟨(R u12 Z566 12),Z1783,(R u120 Z2792 120),Z3864⟩,⟨Z906,Z2011,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4013⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1112 85),(R u78 Z2371 78),Z3505⟩,⟨Z382,(R (R Z1445 u76 76) u96 96),(R Z2592 u122 122),Z3735⟩,⟨(R u78 Z701 78),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u120 Z2887 120),Z3899⟩,⟨Z946,(R u57 (R u42 Z2067 42) 57),(R Z3155 u127 127),Z4041⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1224 120),Z2417,Z3560⟩,⟨(R u65 Z441 65),Z1544,Z2642,Z3774⟩,⟨(R Z773 u95 95),(R u101 Z1898 101),(R u120 Z2910 120),(R Z3964 u15 15)⟩,⟨Z988,Z2170,(R Z3210 u122 122),Z4084⟩⟩,⟨⟨(R u12 Z158 12),Z1305,Z2462,Z3644⟩,⟨(R (R Z509 u76 76) u106 106),(R u42 (R u36 Z1726 36) 42),Z2700,Z3817⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1939 101),(R u121 Z2942 121),(R Z3986 u27 27)⟩,⟨Z1032,Z2255,Z3326,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1080 21),Z2332,Z3434⟩,⟨Z334,Z1387,Z2541,Z3707⟩,⟨(R (R u12 Z586 12) u28 28),Z1809,Z2796,Z3874⟩,⟨Z922,(R u36 Z2024 36),(R Z3099 u122 122),Z4021⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1167 85),Z2383,Z3510⟩,⟨Z401,(R u85 Z1490 85),Z2607,Z3747⟩,⟨(R u78 Z717 78),(R u37 Z1876 37),(R u120 Z2894 120),Z3905⟩,⟨Z968,(R u57 Z2080 57),(R (R Z3179 u58 58) u64 64),Z4045⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1245 57),(R Z2432 u127 127),Z3566⟩,⟨(R u65 Z450 65),(R u32 (R u31 Z1608 31) 32),Z2646,Z3780⟩,⟨Z777,(R u37 Z1906 37),(R u57 Z2925 57),(R Z3972 u15 15)⟩,⟨(R Z1010 u28 28),(R (R Z2194 u44 44) u59 59),(R u120 Z3301 120),Z4093⟩⟩,⟨⟨Z173,(R (R Z1314 u28 28) u58 58),Z2472,Z3652⟩,⟨(R (R Z538 u15 15) u27 27),(R u42 Z1730 42),(R u37 (R u21 Z2720 21) 37),Z3825⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1960 37),(R u121 Z3027 121),Z3998⟩,⟨Z1039,Z2276,Z3333,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1085 21),Z2343,Z3447⟩,⟨(R Z349 u69 69),Z1391,(R (R Z2562 u52 52) u58 58),Z3713⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R Z1815 u100 100),Z2806,Z3879⟩,⟨Z926,Z2046,(R Z3104 u122 122),Z4027⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1193 32),(R u63 Z2390 63),Z3517⟩,⟨Z406,(R u32 Z1511 32),(R (R Z2618 u52 52) u59 59),Z3756⟩,⟨(R u78 Z721 78),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2902 120),Z3911⟩,⟨Z972,(R Z2112 u106 106),(R Z3183 u58 58),(R Z4055 u27 27)⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1271 121),Z2444,Z3598⟩,⟨(R u42 (R u12 Z463 12) 42),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u120 Z2678 120),Z3786⟩,⟨(R u32 Z797 32),(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3976 u15 15)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2205,(R (R Z3313 u96 96) u127 127),Z4124⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1328,Z2478,Z3658⟩,⟨Z555,(R (R Z1762 u100 100) u106 106),(R u101 (R u85 Z2746 85) 101),Z3840⟩,⟨Z895,(R u37 Z1972 37),(R u121 Z3040 121),Z4002⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u23 23) u29 29),(R u37 Z2290 37),Z3339,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4152,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1068 85),(R u101 Z2313 101),Z3385⟩,⟨(R u78 Z288 78),(R Z1339 u122 122),Z2486,Z3666⟩,⟨(R Z561 u76 76),(R u36 Z1774 36),(R Z2777 u56 56),Z3861⟩,⟨Z901,(R u101 Z1996 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4008⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1108 85),(R u78 Z2365 78),Z3496⟩,⟨Z374,Z1429,(R Z2588 u122 122),Z3721⟩,⟨(R u78 Z651 78),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u120 Z2842 120),Z3885⟩,⟨Z931,(R u120 Z2057 120),(R u121 Z3137 121),(R Z4034 u27 27)⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1218 120),Z2412,Z3546⟩,⟨(R u65 Z434 65),(R u78 Z1532 78),Z2636,Z3762⟩,⟨Z765,(R u101 Z1894 101),(R u120 Z2907 120),(R Z3961 u15 15)⟩,⟨Z983,(R (R (R u42 Z2140 42) u44 44) u58 58),(R Z3206 u122 122),(R Z4060 u27 27)⟩⟩,⟨⟨(R u36 Z151 36),Z1293,(R Z2459 u64 64),Z3618⟩,⟨(R u42 Z479 42),Z1712,Z2688,Z3810⟩,⟨Z830,(R u101 Z1936 101),(R u121 Z2939 121),Z3983⟩,⟨Z1022,Z2220,Z3322,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4159,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),Z2325,Z3428⟩,⟨Z300,Z1375,(R Z2511 u33 33),Z3690⟩,⟨(R u12 Z567 12),Z1785,(R u120 Z2793 120),Z3866⟩,⟨Z908,(R u36 Z2016 36),Z3096,Z4014⟩⟩,⟨⟨Z61,Z1128,(R u78 Z2375 78),Z3506⟩,⟨Z386,(R (R Z1446 u76 76) u96 96),(R Z2593 u122 122),Z3742⟩,⟨(R u78 Z702 78),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u120 Z2888 120),Z3900⟩,⟨(R (R Z957 u23 23) u27 27),(R u57 (R u42 Z2070 42) 57),Z3158,Z4042⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1227 120),Z2421,Z3561⟩,⟨(R u65 Z443 65),(R u78 Z1545 78),Z2643,Z3775⟩,⟨(R Z774 u95 95),(R u101 Z1901 101),(R u120 Z2911 120),(R (R Z3965 u15 15) u27 27)⟩,⟨Z989,Z2188,(R u63 (R u31 Z3226 31) 63),Z4086⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z1310 u28 28) u58 58),Z2466,Z3645⟩,⟨Z512,(R u42 (R u36 Z1727 36) 42),(R u37 (R u21 Z2710 21) 37),Z3820⟩,⟨(R u21 (R u1 Z849 1) 21),Z1957,(R u121 Z2943 121),Z3990⟩,⟨Z1033,(R (R (R Z2271 u76 76) u100 100) u106 106),Z3327,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1081 21),(R u42 Z2335 42),Z3436⟩,⟨Z335,(R Z1388 u95 95),Z2548,Z3708⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z1811,Z2797,Z3875⟩,⟨Z923,(R u36 Z2029 36),(R Z3100 u122 122),Z4024⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1168 85),(R u63 Z2385 63),Z3512⟩,⟨Z403,(R u85 Z1493 85),Z2613,Z3749⟩,⟨(R u78 Z718 78),(R u37 Z1879 37),(R u120 Z2897 120),Z3908⟩,⟨Z969,(R u121 Z2102 121),(R (R Z3180 u58 58) u64 64),Z4047⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1256 u27 27) u29 29),Z2435,Z3568⟩,⟨Z455,(R u32 (R u31 Z1609 31) 32),(R u120 Z2674 120),Z3782⟩,⟨(R u32 (R u12 Z794 12) 32),(R u37 Z1907 37),(R u57 Z2926 57),(R Z3973 u15 15)⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R Z2195 u44 44) u59 59),Z3302,Z4094⟩⟩,⟨⟨Z179,Z1315,Z2474,Z3653⟩,⟨Z550,(R u42 Z1732 42),(R u101 (R u85 Z2736 85) 101),Z3830⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1961 37),(R u121 Z3028 121),Z3999⟩,⟨Z1040,(R u37 Z2278 37),Z3335,Z4141⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1103 85),(R u42 Z2346 42),Z3488⟩,⟨Z353,(R Z1392 u95 95),(R (R Z2563 u52 52) u58 58),Z3715⟩,⟨(R (R (R (R Z639 u5 5) u14 14) u15 15) u29 29),(R u36 Z1819 36),(R u63 Z2823 63),Z3880⟩,⟨Z927,(R u120 Z2047 120),Z3105,Z4028⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1196 32),(R u63 Z2394 63),Z3519⟩,⟨(R u1 Z408 1),(R u32 Z1513 32),(R (R Z2619 u52 52) u59 59),Z3758⟩,⟨(R u78 Z722 78),(R u101 Z1889 101),(R u120 Z2903 120),Z3912⟩,⟨Z979,(R u42 Z2122 42),(R (R Z3184 u58 58) u64 64),(R Z4056 u27 27)⟩⟩,⟨⟨Z139,(R u121 Z1274 121),Z2450,Z3613⟩,⟨(R u42 Z469 42),(R u101 (R u65 Z1692 65) 101),(R u120 Z2680 120),Z3787⟩,⟨(R u78 Z805 78),(R u37 Z1913 37),(R u121 Z2935 121),(R Z3978 u15 15)⟩,⟨Z1016,Z2214,Z3317,Z4125⟩⟩,⟨⟨(R u78 Z284 78),Z1331,Z2482,Z3660⟩,⟨Z556,Z1765,Z2753,Z3854⟩,⟨Z896,(R u101 Z1985 101),(R u121 Z3041 121),Z4003⟩,⟨(R u85 Z1060 85),Z2299,Z3341,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4156,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1069 85),(R u101 Z2316 101),Z3399⟩,⟨(R u78 Z291 78),(R Z1340 u122 122),Z2487,Z3668⟩,⟨(R Z562 u76 76),(R u36 Z1775 36),(R u120 Z2790 120),Z3862⟩,⟨Z903,(R u101 Z1997 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4011⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1109 85),Z2369,Z3500⟩,⟨Z378,Z1435,(R Z2589 u122 122),Z3722⟩,⟨(R Z670 u69 69),(R (R u36 Z1840 36) u44 44),Z2851,Z3886⟩,⟨Z932,(R Z2059 u100 100),(R u121 Z3138 121),Z4037⟩⟩,⟨⟨(R u1 Z102 1),Z1220,Z2413,Z3557⟩,⟨(R u65 Z437 65),(R u78 Z1536 78),Z2639,Z3763⟩,⟨(R Z771 u95 95),(R u101 Z1895 101),(R u120 Z2908 120),(R Z3962 u15 15)⟩,⟨Z984,(R (R (R u42 Z2141 42) u44 44) u58 58),(R Z3207 u122 122),(R Z4062 u27 27)⟩⟩,⟨⟨(R u12 Z155 12),Z1294,(R (R Z2460 u44 44) u64 64),Z3619⟩,⟨(R u78 Z491 78),(R u42 (R u36 Z1723 36) 42),(R u120 Z2691 120),Z3813⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1937 101),(R u121 Z2940 121),Z3984⟩,⟨Z1023,Z2221,Z3323,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4165,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1078 21),Z2329,Z3432⟩,⟨(R (R (R Z326 u5 5) u15 15) u23 23),Z1377,(R u121 Z2516 121),Z3694⟩,⟨(R u12 Z570 12),(R Z1791 u33 33),(R u120 Z2794 120),Z3868⟩,⟨Z920,(R u36 Z2018 36),Z3097,Z4017⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1156 85),(R Z2376 u106 106),Z3508⟩,⟨Z388,(R u85 Z1481 85),Z2594,Z3743⟩,⟨(R u78 Z705 78),(R u37 Z1873 37),(R u120 Z2889 120),Z3901⟩,⟨(R (R Z962 u23 23) u27 27),(R u57 (R u42 Z2074 42) 57),Z3166,Z4043⟩⟩,⟨⟨(R u65 Z117 65),(R Z1229 u96 96),Z2426,Z3563⟩,⟨(R u65 Z446 65),(R u78 Z1546 78),Z2644,Z3776⟩,⟨(R Z775 u95 95),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),(R Z3968 u15 15)⟩,⟨Z992,(R (R Z2191 u44 44) u59 59),(R u63 (R u31 Z3231 31) 63),Z4088⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1311 u28 28) u58 58),Z2467,Z3649⟩,⟨(R u12 Z516 12),(R u36 Z1728 36),(R u37 (R u21 Z2716 21) 37),Z3823⟩,⟨(R u85 (R u65 Z862 65) 85),Z1958,(R u121 Z2944 121),Z3992⟩,⟨Z1037,(R (R (R Z2273 u76 76) u100 100) u106 106),Z3328,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1082 21),(R u42 Z2340 42),Z3437⟩,⟨Z344,(R Z1389 u95 95),Z2551,Z3710⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z1813 u100 100),Z2799,Z3876⟩,⟨Z924,(R Z2035 u56 56),(R Z3101 u122 122),Z4025⟩⟩,⟨⟨(R u65 Z68 65),(R Z1180 u95 95),Z2387,Z3514⟩,⟨Z404,(R Z1496 u95 95),(R (R Z2615 u52 52) u59 59),Z3752⟩,⟨(R u78 Z719 78),(R u37 Z1880 37),(R u120 Z2898 120),Z3909⟩,⟨Z970,(R u121 Z2106 121),(R (R Z3181 u58 58) u64 64),Z4048⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1265 121),Z2437,Z3569⟩,⟨Z459,(R u32 (R u31 Z1614 31) 32),Z2675,Z3783⟩,⟨(R u12 Z795 12),(R u37 Z1908 37),(R u57 Z2927 57),(R Z3974 u15 15)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2198,(R u120 Z3304 120),Z4098⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1316,Z2475,Z3654⟩,⟨Z551,Z1757,(R u101 (R u85 Z2742 85) 101),Z3833⟩,⟨Z883,(R u37 Z1969 37),(R u121 Z3029 121),Z4000⟩,⟨Z1041,(R u37 Z2284 37),Z3337,Z4142⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1104 85),(R Z2353 u14 14),Z3491⟩,⟨Z371,(R Z1393 u95 95),(R (R Z2565 u52 52) u58 58),Z3716⟩,⟨(R u78 Z645 78),(R u36 Z1822 36),(R (R Z2829 u23 23) u56 56),Z3881⟩,⟨Z928,(R u120 Z2051 120),(R u63 (R u57 Z3106 57) 63),Z4029⟩⟩,⟨⟨Z88,(R u32 Z1199 32),(R u63 Z2399 63),Z3521⟩,⟨(R u1 Z411 1),(R u32 Z1515 32),(R Z2620 u59 59),Z3759⟩,⟨(R u78 Z723 78),(R u101 Z1890 101),(R u120 Z2904 120),Z3913⟩,⟨Z980,(R u42 Z2124 42),Z3188,(R Z4057 u27 27)⟩⟩,⟨⟨Z141,(R u121 Z1277 121),(R (R Z2456 u44 44) u64 64),Z3614⟩,⟨(R u12 Z473 12),(R u101 (R u65 Z1698 65) 101),Z2682,Z3789⟩,⟨(R u78 Z807 78),(R u101 Z1932 101),(R u121 Z2936 121),(R Z3979 u15 15)⟩,⟨Z1017,Z2217,Z3318,Z4126⟩⟩,⟨⟨Z285,(R Z1336 u122 122),Z2483,Z3661⟩,⟨Z557,(R u36 Z1770 36),Z2770,Z3858⟩,⟨Z897,(R u101 Z1986 101),Z3052,Z4004⟩,⟨(R u85 Z1062 85),(R u101 Z2304 101),Z3373,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4157,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z2320 101),Z3425⟩,⟨(R u78 Z293 78),Z1369,Z2488,Z3670⟩,⟨(R Z563 u76 76),Z1782,(R u120 Z2791 120),Z3863⟩,⟨Z904,Z2009,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4012⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1111 85),(R u78 Z2370 78),Z3501⟩,⟨Z379,(R (R Z1441 u76 76) u96 96),(R Z2591 u122 122),Z3724⟩,⟨(R u78 Z700 78),(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z2858 u127 127),(R Z3897 u15 15)⟩,⟨Z936,Z2064,(R u121 Z3150 121),Z4040⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1221 120),Z2415,Z3559⟩,⟨(R u65 Z440 65),(R u78 Z1543 78),Z2641,Z3764⟩,⟨Z772,(R u101 Z1896 101),(R u120 Z2909 120),(R Z3963 u15 15)⟩,⟨Z985,(R (R (R u42 Z2143 42) u44 44) u58 58),(R Z3209 u122 122),(R Z4063 u27 27)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1296,(R (R Z2461 u44 44) u64 64),Z3620⟩,⟨(R u78 Z502 78),(R u36 Z1724 36),(R Z2697 u100 100),Z3816⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1938 101),(R u121 Z2941 121),(R Z3985 u27 27)⟩,⟨Z1029,Z2222,Z3325,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1079 21),(R u42 Z2330 42),Z3433⟩,⟨Z331,Z1381,Z2537,Z3696⟩,⟨(R u12 Z576 12),Z1808,(R u120 Z2795 120),Z3873⟩,⟨Z921,(R u36 Z2022 36),Z3098,(R Z4018 u27 27)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1159 85),Z2382,Z3509⟩,⟨Z400,(R u85 Z1482 85),Z2606,Z3746⟩,⟨(R u78 Z711 78),(R u37 Z1875 37),(R u120 Z2893 120),(R Z3902 u27 27)⟩,⟨Z967,(R u57 Z2076 57),Z3178,Z4044⟩⟩,⟨⟨(R u65 Z118 65),Z1235,(R Z2429 u127 127),Z3564⟩,⟨(R u65 Z447 65),(R Z1548 u96 96),Z2645,Z3778⟩,⟨(R Z776 u95 95),Z1905,(R u57 Z2924 57),(R Z3971 u15 15)⟩,⟨Z1001,(R (R Z2193 u44 44) u59 59),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4090⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z1312 u28 28) u58 58),Z2469,Z3651⟩,⟨(R u12 Z521 12),(R u42 Z1729 42),(R u37 (R u21 Z2719 21) 37),Z3824⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1959 37),(R (R u121 Z2945 121) u122 122),Z3997⟩,⟨Z1038,(R (R (R Z2275 u76 76) u100 100) u106 106),Z3331,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1083 21),(R u42 Z2341 42),Z3439⟩,⟨Z346,(R Z1390 u95 95),Z2560,Z3712⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R Z1814 u100 100),Z2804,Z3878⟩,⟨Z925,(R u120 Z2045 120),(R Z3102 u122 122),Z4026⟩⟩,⟨⟨(R u65 Z69 65),Z1182,(R u63 Z2388 63),Z3515⟩,⟨Z405,Z1500,(R (R Z2616 u52 52) u59 59),Z3754⟩,⟨(R u78 Z720 78),(R u37 Z1885 37),(R u120 Z2900 120),Z3910⟩,⟨Z971,(R u121 Z2109 121),(R Z3182 u64 64),(R Z4052 u27 27)⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1268 121),Z2439,Z3570⟩,⟨(R u12 Z462 12),(R u32 Z1620 32),Z2677,Z3784⟩,⟨(R u32 (R u12 Z796 12) 32),(R u37 Z1910 37),(R u57 Z2928 57),(R Z3975 u15 15)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2201,(R u120 Z3307 120),Z4100⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z1325,Z2476,Z3656⟩,⟨Z554,(R (R Z1760 u100 100) u106 106),(R u101 (R u85 Z2745 85) 101),Z3835⟩,⟨Z894,(R u37 Z1970 37),(R u121 Z3039 121),Z4001⟩,⟨(R u21 Z1048 21),(R u37 Z2287 37),Z3338,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1106 85),Z2358,Z3493⟩,⟨Z372,Z1422,(R (R Z2567 u52 52) u58 58),Z3718⟩,⟨(R u78 Z647 78),(R u36 Z1825 36),(R u120 Z2838 120),Z3882⟩,⟨Z929,Z2052,(R u57 Z3111 57),Z4031⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1205 u23 23) u56 56),(R Z2404 u15 15),Z3524⟩,⟨(R u1 Z420 1),Z1518,Z2630,Z3760⟩,⟨Z754,(R u101 Z1891 101),(R u120 Z2905 120),Z3915⟩,⟨Z981,(R u42 Z2135 42),Z3204,(R Z4058 u27 27)⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z1280 121),(R Z2457 u44 44),Z3615⟩,⟨(R u42 (R u12 Z474 12) 42),(R u101 (R u65 Z1703 65) 101),(R u120 Z2684 120),Z3791⟩,⟨Z812,(R u101 Z1933 101),(R u121 Z2937 121),Z3981⟩,⟨Z1020,Z2218,Z3319,Z4127⟩⟩,⟨⟨Z286,(R Z1337 u122 122),Z2484,Z3663⟩,⟨Z558,(R u36 Z1771 36),Z2771,Z3859⟩,⟨Z898,(R u101 Z1988 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4006⟩,⟨(R u85 Z1064 85),(R u101 Z2307 101),Z3375,Z4149⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
