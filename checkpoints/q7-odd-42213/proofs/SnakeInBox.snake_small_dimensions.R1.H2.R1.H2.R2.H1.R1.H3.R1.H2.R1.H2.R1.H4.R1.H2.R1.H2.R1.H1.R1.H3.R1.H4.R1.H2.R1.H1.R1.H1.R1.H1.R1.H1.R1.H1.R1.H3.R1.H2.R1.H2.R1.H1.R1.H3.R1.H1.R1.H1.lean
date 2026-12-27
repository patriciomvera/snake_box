import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2695792 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033720928) (lf 155653) (lf 155653)) (lf 16040468655) (lf 1744981) (lf 16980599003)) (node (node (lf 1216014781417381894) (lf 876611) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 1396146124410372118) (lf 15101305045) (lf 3227925)) (node (lf 105014032031887) (lf 1630403) (lf 1062977070778040516) (lf 3490121)) (node (lf 127005875364007) (lf 14027432077) (lf 132507192058031) (lf 3539315))) (node (node (node (lf 1089541) (lf 100066832859176) (lf 1089541) (lf 1089541)) (lf 3288670225) (lf 1540282755446358038) (lf 141304224653501)) (node (node (lf 7674566190327676371080) (lf 16644735060) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819325107) (lf 6376054863) (lf 3309861)) (node (lf 123705863954577) (lf 1026937276964839618) (lf 128108608659625) (lf 3408215)) (node (lf 128104447402121) (lf 100949364644900102929432590) (lf 132507192107185) (lf 3473791))) (node (node (node (lf 4764803079) (lf 116560312827956) (lf 4764803079) (lf 4764803079)) (lf 3557187603) (lf 16711885013) (lf 141304224686305)) (node (node (lf 47832446984199) (lf 138553498501216) (lf 47832446984199) (lf 47832446984199)) (lf 139100906021045) (lf 1585320401457348688) (lf 3326251)) (node (lf 55528357437477) (lf 5436399625) (lf 1941739) (lf 3539297)) (node (lf 1925293) (lf 6510223437) (lf 811059) (lf 16644177936))) (node (node (node (lf 92918464454791) (lf 15436529718) (lf 92918464454791) (lf 92918464454791)) (lf 1387141674136125460) (lf 53332555817045) (lf 3416479)) (node (node (lf 14698111123) (lf 16912449643) (lf 14698111123) (lf 14698111123)) (lf 105015642808479) (lf 9445746396616225063072) (lf 3350935)) (node (lf 125905692565637) (lf 1925325) (lf 132507057823949) (lf 3162479)) (node (lf 11611185293) (lf 1080978823360118928) (lf 16712130743) (lf 2031774)))) (node (node (node (node (lf 548883) (lf 1884323) (lf 548883) (lf 548883)) (lf 12819226767) (lf 1531270608053633044) (lf 2072701)) (node (node (lf 96217938927759) (lf 16107724912) (lf 96217938927759) (lf 96217938927759)) (lf 104465887019174) (lf 139103053717709) (lf 3293463)) (node (lf 999887088878043278) (lf 5704884293) (lf 1062977070777794724) (lf 3244363)) (node (lf 8486285992611741450374) (lf 15906611405) (lf 1974385) (lf 3219847))) (node (node (node (lf 4630683653) (lf 117659019165736) (lf 4630683653) (lf 4630683653)) (lf 97318524493969) (lf 1108007568621101266) (lf 1153060609606779068)) (node (node (lf 7674638256168252833928) (lf 15436791894) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16845856923) (lf 123710025162959) (lf 3309863)) (node (lf 15100813457) (lf 1630279) (lf 136905372803301) (lf 3539287)) (node (lf 8560081976655523119240) (lf 14027448463) (lf 132507057856721) (lf 9663963152))) (node (node (node (lf 11208302727) (lf 15436513332) (lf 11208302727) (lf 11208302727)) (lf 12550840499) (lf 6376104027) (lf 141304157569248)) (node (node (lf 1310856) (lf 131956697071716) (lf 1310856) (lf 1310856)) (lf 16980091061) (lf 141302345490649) (lf 3424565)) (node (lf 55528894341157) (lf 1477224662940811272) (lf 1941613) (lf 3342691)) (node (lf 1053944579064430754) (lf 7584096337) (lf 2023651) (lf 11275583528))) (node (node (node (lf 11342520453) (lf 16644489270) (lf 11342520453) (lf 11342520453)) (lf 103915996995749) (lf 68725987057749) (lf 3522821)) (node (node (lf 14832378011) (lf 16913465468) (lf 14832378011) (lf 14832378011)) (lf 4228358177) (lf 1876069) (lf 3473729)) (node (lf 1368103) (lf 1794243) (lf 139104127590605) (lf 3342703)) (node (lf 15906218125) (lf 5839167571) (lf 141303956185305) (lf 12080021539)))) (node (node (node (node (lf 1335429) (lf 1925283) (lf 1335429) (lf 1335429)) (lf 1450033) (lf 990910679573217476) (lf 1711436586065559612)) (node (node (lf 113811198828687) (lf 16913031292) (lf 113811198828687) (lf 113811198828687)) (lf 135252682399910) (lf 9298167940976811344076) (lf 3326235)) (node (lf 1318945) (lf 5704818693) (lf 9076870068535266394310) (lf 3359055)) (node (lf 26940786663433) (lf 5436465223) (lf 1657386792662171728) (lf 3441021))) (node (node (node (lf 13221568645) (lf 11275165736) (lf 13221568645) (lf 13221568645)) (lf 132503030833321) (lf 123709622509781) (lf 7449862207)) (node (node (lf 12013756563) (lf 16644751446) (lf 12013756563) (lf 12013756563)) (lf 8389107771) (lf 122609976598687) (lf 3424553)) (node (lf 417827) (lf 127008023109831) (lf 1080992019110461608) (lf 3211615)) (node (lf 385069) (lf 16040845519) (lf 9445818464107210014896) (lf 9664225296))) (node (node (node (lf 13356032135) (lf 16644472884) (lf 13356032135) (lf 13356032135)) (lf 12550824083) (lf 14967087323) (lf 3195139)) (node (node (lf 14496825480) (lf 1925350) (lf 14496825480) (lf 14496825480)) (lf 4228341815) (lf 141302345474265) (lf 3359031)) (node (lf 99517413531813) (lf 647245) (lf 68727060930637) (lf 3457381)) (node (lf 4094009381) (lf 132506252353743) (lf 2056403) (lf 14228373588))) (node (node (node (lf 1207006484530044932) (lf 14362001475) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 103366241173668) (lf 123709890978005) (lf 3211529)) (node (lf 103364831690892) (lf 175926021586976) (lf 1603340847750594628) (lf 3211591)) (node (lf 10846892702916925472774) (lf 7315529805) (lf 9298240007368015970476) (lf 3457393)) (node (lf 4228259887) (lf 5839151123) (lf 136905708339416) (lf 548899)))) (node (node (node (node (lf 1597575) (lf 2031779) (lf 1597575) (lf 1597575)) (lf 7583703087) (lf 120960776315076) (lf 141304224768237)) (node (node (lf 82209907429036952849072140) (lf 15436775508) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 94905178124558541550665754) (lf 53332690001999) (lf 3277089)) (node (lf 10805829777) (lf 125908377247941) (lf 9076870068535266164902) (lf 3473749)) (node (lf 1333091880732508168) (lf 7449731143) (lf 1657386792527724592) (lf 3359103))) (node (node (node (lf 882795696314450053) (lf 138549740404776) (lf 882795696314450053) (lf 882795696314450053)) (lf 1080961229026328744) (lf 15101272279) (lf 210014103650366)) (node (node (lf 46732801122309) (lf 15033262176) (lf 46732801122309) (lf 46732801122309)) (lf 8389107757) (lf 1843297) (lf 3162411)) (node (lf 1466531) (lf 963883583311200390) (lf 893035) (lf 3440993)) (node (lf 10994736881380318609442) (lf 1712209) (lf 1007715) (lf 125353990062096))) (node (node (node (lf 2751537157) (lf 116560447045686) (lf 2751537157) (lf 2751537157)) (lf 33538661834773) (lf 14698569883) (lf 3293443)) (node (node (lf 10671579283) (lf 16107044971) (lf 10671579283) (lf 10671579283)) (lf 516143) (lf 8302034753247350751392) (lf 3506487)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 110016382146554406048989228) (lf 3195245)) (node (lf 12685025453) (lf 123709085556881) (lf 1728691) (lf 1884318))) (node (node (node (lf 11610988677) (lf 15301640259) (lf 11610988677) (lf 11610988677)) (lf 30239992635415) (lf 14832853205) (lf 3244303)) (node (lf 120958896783500) (lf 581699) (lf 130307766132933) (lf 3375433)) (node (lf 127005338443943) (lf 7315496973) (lf 7584210991) (lf 3359091)) (node (lf 7449600047) (lf 14698602707) (lf 8389615707) (lf 14228414548))))) (node (node (node (node (node (lf 286727) (lf 15301640227) (lf 286727) (lf 286727)) (lf 12819226791) (lf 51132995510293) (lf 16980598971)) (node (node (lf 1216014783430647814) (lf 1925187) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1396149973036613654) (lf 139103322218701) (lf 3211543)) (node (lf 122606218076303) (lf 1728707) (lf 1062977070778040484) (lf 3539273)) (node (lf 127005338427527) (lf 14832738501) (lf 131407143362735) (lf 3252619))) (node (node (node (lf 1409359877) (lf 11274838056) (lf 1409359877) (lf 1409359877)) (lf 7583703081) (lf 1540278906820018198) (lf 141304224522429)) (node (node (lf 7674638247921714299016) (lf 138552693194836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819325083) (lf 12913153249393756520526) (lf 3326245)) (node (lf 1319057) (lf 954875284410613892) (lf 136905372803303) (lf 3424599)) (node (lf 128104447385737) (lf 14027448519) (lf 141303419363561) (lf 3506559))) (node (node (node (lf 2617434119) (lf 117659824472116) (lf 2617434119) (lf 2617434119)) (lf 3959873587) (lf 16711950553) (lf 141303956250849)) (node (node (lf 1252030384766599174) (lf 15436906596) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 16980091067) (lf 1585320401457348640) (lf 3457327)) (node (lf 29139809902597) (lf 5436383241) (lf 1958123) (lf 3195235)) (node (lf 1433763) (lf 7583965261) (lf 679987) (lf 138548129792016))) (node (node (node (lf 11342520455) (lf 12214689846) (lf 11342520455) (lf 11342520455)) (lf 1387137825643986964) (lf 68725987057755) (lf 3449251)) (node (node (lf 120409073901723) (lf 16913358972) (lf 120409073901723) (lf 120409073901723)) (lf 105015844192430) (lf 1859683) (lf 3375425)) (node (lf 125906229436549) (lf 1695939) (lf 132507057823917) (lf 3211631)) (node (lf 15906218149) (lf 1080987069898670224) (lf 16577781975) (lf 16912728188)))) (node (node (node (node (lf 9518817198302440767492) (lf 876579) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 1531274456545656852) (lf 68726792364093)) (node (node (lf 113810124972175) (lf 2031683) (lf 113810124972175) (lf 113810124972175)) (lf 1107989974220161190) (lf 14832804045) (lf 3326231)) (node (lf 999903581619609754) (lf 6778626117) (lf 128108608413863) (lf 3260747)) (node (lf 1384489) (lf 15906480269) (lf 62129856946257) (lf 3375485))) (node (node (node (lf 78582687194285503361908741) (lf 123156577386536) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 132503030849705) (lf 1108004270019068102) (lf 1139548160517701820)) (node (node (lf 1204243) (lf 14362173526) (lf 1204243) (lf 1204243)) (lf 9224227824150620029082) (lf 123710025162911) (lf 3326247)) (node (lf 1335331) (lf 5839118407) (lf 132506789388457) (lf 3440987)) (node (lf 1044928033423917192) (lf 14966972615) (lf 141303419347153) (lf 92368640737296))) (node (node (node (lf 13355786375) (lf 12080472116) (lf 13355786375) (lf 13355786375)) (lf 12148170899) (lf 6376087635) (lf 141303889133792)) (node (node (lf 14496825480) (lf 16644866148) (lf 14496825480) (lf 14496825480)) (lf 16980091053) (lf 141302345490641) (lf 3473717)) (node (lf 55528357404677) (lf 180324605132808) (lf 68727060930661) (lf 3375461)) (node (lf 1417261) (lf 6510223377) (lf 2023635) (lf 12080889908))) (node (node (node (lf 11342585993) (lf 138550679928886) (lf 11342585993) (lf 11342585993)) (lf 103366241173668) (lf 68725987057741) (lf 3547567)) (node (lf 12684845197) (lf 4094042145) (lf 59930162520133) (lf 3506497)) (node (lf 30239724216359) (lf 1925339) (lf 139104127590573) (lf 3375473)) (node (lf 8707709976289488437388) (lf 6107603027) (lf 1153058410315186392) (lf 12080930868)))) (node (node (node (node (lf 1597573) (lf 16107044899) (lf 1597573) (lf 1597573)) (lf 3288719401) (lf 120960776315090) (lf 14020088513050138345532)) (node (node (lf 927837190414786694) (lf 117661971955796) (lf 927837190414786694) (lf 927837190414786694)) (lf 1107989974220161190) (lf 1826911) (lf 3178785)) (node (lf 6509830161) (lf 6778560517) (lf 9076870068535266394278) (lf 3375445)) (node (lf 10920688686960707141640) (lf 6376005711) (lf 1657386792662171696) (lf 3473789))) (node (node (node (lf 11074117765) (lf 15771959336) (lf 11074117765) (lf 11074117765)) (lf 132503030833297) (lf 136903762043093) (lf 210014909087838)) (node (node (lf 14161240211) (lf 138552827412566) (lf 14161240211) (lf 14161240211)) (lf 68723570860085) (lf 1008928926708973774) (lf 3457321)) (node (lf 811043) (lf 118211393151111) (lf 1117020816129425576) (lf 3318163)) (node (lf 368675) (lf 14966972559) (lf 8892402629997261095088) (lf 116557896908816))) (node (node (node (lf 891803995215036551) (lf 138550545711156) (lf 891803995215036551) (lf 891803995215036551)) (lf 6863008549520194945170) (lf 14832853147) (lf 3227907)) (node (node (lf 14496825480) (lf 16108011632) (lf 14496825480) (lf 14496825480)) (lf 516155) (lf 141302345474209) (lf 3408183)) (node (lf 95119098552453) (lf 876621) (lf 68727060930605) (lf 3506533)) (node (lf 7315234853) (lf 123709085573265) (lf 2056371) (lf 14362591318))) (node (node (node (lf 9731940485) (lf 14362894422) (lf 9731940485) (lf 9731940485)) (lf 12617949348) (lf 139103322218715) (lf 3326217)) (node (lf 120957017735308) (lf 175925887369248) (lf 1603340847750594596) (lf 3227975)) (node (lf 10846928735012479320070) (lf 6241755205) (lf 9298226494919463764140) (lf 3482023)) (node (lf 7449485359) (lf 14430150867) (lf 140754200363224) (lf 1335363)))) (node (node (node (node (lf 1335443) (lf 16912449571) (lf 1335443) (lf 1335443)) (lf 3288703017) (lf 1761367) (lf 141304224768221)) (node (node (lf 82209907429036952849055752) (lf 14227955796) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819341499) (lf 6510338135) (lf 3293473)) (node (lf 15100813471) (lf 117111747289221) (lf 9076870067985174806694) (lf 3490133)) (node (lf 1333091880732491784) (lf 5302181903) (lf 132507192107241) (lf 3383707))) (node (node (node (lf 1105927) (lf 100067638165556) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 16711885015) (lf 1720442135247568958)) (node (node (lf 1243022085866012676) (lf 15772418144) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 68723570810925) (lf 53332690051153) (lf 3195179)) (node (lf 1859747) (lf 1035941177349128326) (lf 909419) (lf 3473761)) (node (lf 1433773) (lf 6510223439) (lf 1007699) (lf 15436218384))) (node (node (node (lf 2751602697) (lf 117659958689846) (lf 2751602697) (lf 2751602697)) (lf 29140480991253) (lf 16846119067) (lf 3318163)) (node (node (lf 12550660251) (lf 16108052592) (lf 12550660251) (lf 12550660251)) (lf 4228341815) (lf 9445746397716005191840) (lf 3522871)) (node (lf 125905424130181) (lf 1695949) (lf 110016824881924623630434348) (lf 3244397)) (node (lf 11879686285) (lf 132505178579089) (lf 1126035161941164210) (lf 1294443))) (node (node (node (lf 13758472325) (lf 15302418532) (lf 13758472325) (lf 13758472325)) (lf 34638307581975) (lf 16980353243) (lf 3457297)) (node (lf 120958896832652) (lf 680003) (lf 130307766132901) (lf 3408201)) (node (lf 100616656707719) (lf 14027432133) (lf 7449731119) (lf 3391859)) (node (lf 91277957943850287122137102) (lf 14430134419) (lf 8389615675) (lf 14362001443))))) (node (node (node (node (node (lf 548871) (lf 15302156388) (lf 548871) (lf 548871)) (lf 11745419407) (lf 1531274456545771588) (lf 16846119099)) (node (node (lf 87420906365063) (lf 1597547) (lf 87420906365063) (lf 87420906365063)) (lf 11437260579116744491030) (lf 15101305037) (lf 3227927)) (node (lf 122608365592731) (lf 1859779) (lf 1044961022799544484) (lf 3162443)) (node (lf 127005875298439) (lf 15906480325) (lf 1080995317913600174) (lf 3449251))) (node (node (node (lf 2483101701) (lf 13087604776) (lf 2483101701) (lf 2483101701)) (lf 62125695639569) (lf 1540282755446259734) (lf 1153060609606910172)) (node (node (lf 7674638256168252850316) (lf 123159664394326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16845889723) (lf 123710025195735) (lf 3211559)) (node (lf 1843361) (lf 1026932878448541828) (lf 132506789404841) (lf 3473751)) (node (lf 792726454291169416) (lf 14966989007) (lf 141303419363505) (lf 3539327))) (node (node (node (lf 4764917767) (lf 123157382692916) (lf 4764917767) (lf 4764917767)) (lf 3691405331) (lf 1117015867454570708) (lf 141304157634800)) (node (node (lf 1252047976952643590) (lf 15301697636) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 12685058221) (lf 1585320401457250336) (lf 3375413)) (node (lf 55528894308389) (lf 180325276237892) (lf 1925347) (lf 3228003)) (node (lf 1532079) (lf 5436448785) (lf 1666398938913718322) (lf 1294371))) (node (node (node (lf 9731907717) (lf 15772074038) (lf 9731907717) (lf 9731907717)) (lf 11363464594523139899412) (lf 68725718605909) (lf 3482023)) (node (node (lf 981886983952621714) (lf 16644964464) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015844126878) (lf 13060772240729089523746) (lf 3408193)) (node (lf 6641602578041397330052) (lf 1794255) (lf 139104396091597) (lf 3244399)) (node (lf 12684992653) (lf 1080987069898653840) (lf 16577781943) (lf 11274616867)))) (node (node (node (node (lf 1106053) (lf 1925155) (lf 1106053) (lf 1106053)) (lf 16040452239) (lf 119311307530437) (lf 1711436586065690716)) (node (node (lf 96217938911367) (lf 2031811) (lf 96217938911367) (lf 96217938911367)) (lf 135252682399922) (lf 16980353237) (lf 3244315)) (node (lf 999903581619609742) (lf 5167947781) (lf 127008828350631) (lf 3293515)) (node (lf 26940786663461) (lf 8707854109071898083468) (lf 62129856946225) (lf 3391869))) (node (node (node (lf 9463472261) (lf 125355600674856) (lf 9463472261) (lf 9463472261)) (lf 132503030849681) (lf 1108007568621101254) (lf 1153060608667254972)) (node (node (lf 1543675923) (lf 15772336214) (lf 1543675923) (lf 1543675923)) (lf 1548349) (lf 123710025097375) (lf 3375401)) (node (lf 303139) (lf 5839052807) (lf 136904835899561) (lf 3277149)) (node (lf 1044931881915957384) (lf 16040714439) (lf 141303419347121) (lf 98965710602256))) (node (node (node (lf 11208351879) (lf 15772057652) (lf 11208351879) (lf 11208351879)) (lf 12550856883) (lf 6376087579) (lf 3162371)) (node (node (lf 1769632) (lf 138553766936676) (lf 1769632) (lf 1769632)) (lf 1135011022429913260) (lf 123710025113761) (lf 3506485)) (node (lf 55528894275589) (lf 180325276237832) (lf 62129722662989) (lf 3391845)) (node (lf 3288703013) (lf 7583965201) (lf 2023603) (lf 12215107638))) (node (node (node (lf 756683911430455428) (lf 14227767363) (lf 756683911430455428) (lf 756683911430455428)) (lf 12617949362) (lf 68725718556749) (lf 3383707)) (node (lf 14832607393) (lf 175926021685296) (lf 59930162520101) (lf 3522881)) (node (lf 30239321546759) (lf 1053962173398220994) (lf 130307497500845) (lf 3408241)) (node (lf 1433647) (lf 5704933395) (lf 140754200477928) (lf 12214255651)))) (node (node (node (node (lf 1204359) (lf 16107462768) (lf 1204359) (lf 1204359)) (lf 62125695688745) (lf 118761551708356) (lf 14020088513050138345532)) (node (node (lf 18143082831881) (lf 123159530176596) (lf 18143082831881) (lf 18143082831881)) (lf 4228358203) (lf 53332690034775) (lf 3211553)) (node (lf 158336117121040) (lf 55531042086981) (lf 8781695141208057757862) (lf 3391829)) (node (lf 1333091880732508196) (lf 7449747535) (lf 13577312605488510795824) (lf 3506557))) (node (node (node (lf 13221601413) (lf 131952670539816) (lf 13221601413) (lf 13221601413)) (lf 132503030800529) (lf 14564384981) (lf 210014909087806)) (node (node (lf 115460667555987) (lf 125359358771296) (lf 115460667555987) (lf 115460667555987)) (lf 4094074925) (lf 1008928926708908190) (lf 3506473)) (node (lf 1351843) (lf 127007486173319) (lf 1117024664621465768) (lf 3375457)) (node (lf 483373) (lf 16040714383) (lf 9445818464106941382832) (lf 117657408552976))) (node (node (node (lf 1122313) (lf 12214362166) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 14967070931) (lf 3252619)) (node (node (lf 155035032051730) (lf 2031846) (lf 155035032051730) (lf 155035032051730)) (lf 4228309039) (lf 141302345441489) (lf 3424567)) (node (lf 125905692598437) (lf 745551) (lf 68726792429645) (lf 3539301)) (node (lf 7315365933) (lf 132505178595473) (lf 1859795) (lf 15033679968))) (node (node (node (lf 11611021453) (lf 15033172035) (lf 11611021453) (lf 11611021453)) (lf 1499191) (lf 15101305051) (lf 3178765)) (node (lf 120958896832666) (lf 1597507) (lf 1603336999258325028) (lf 3293511)) (node (lf 100617059377319) (lf 7315497029) (lf 1957999) (lf 3506545)) (node (lf 4228243495) (lf 14698586323) (lf 2056315) (lf 1597603)))) (node (node (node (node (lf 1597587) (lf 16912769148) (lf 1597587) (lf 1597587)) (lf 62125695672361) (lf 52232641372183) (lf 139105067180253)) (node (node (lf 114908697043081) (lf 15772319828) (lf 114908697043081) (lf 114908697043081)) (lf 12685107355) (lf 6510338127) (lf 3326241)) (node (lf 10805829777) (lf 125907840311429) (lf 132506789404901) (lf 3539285)) (node (lf 92919941079177) (lf 7449862223) (lf 141303419363565) (lf 3408255))) (node (node (node (lf 1543577607) (lf 12080144436) (lf 1543577607) (lf 1543577607)) (lf 3691421747) (lf 136904298930389) (lf 141304224751857)) (node (node (lf 1243039678052057092) (lf 131956428636256) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 11658900734477227950124) (lf 53332690051105) (lf 3244331)) (node (lf 1351717) (lf 5436399685) (lf 876643) (lf 3490145)) (node (lf 1417379) (lf 7583965263) (lf 1007667) (lf 15771762704))) (node (node (node (lf 9740061023700435124228) (lf 123157516910646) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 33538661720085) (lf 9224371956933029675162) (lf 3326211)) (node (node (lf 14698143899) (lf 2031723) (lf 14698143899) (lf 14698143899)) (lf 4228309039) (lf 9445746397716005126304) (lf 3391803)) (node (lf 99517413499013) (lf 1679555) (lf 110016824868412175078228012) (lf 3309933)) (node (lf 15906250925) (lf 132506252353681) (lf 16712130791) (lf 1925278))) (node (node (node (lf 13758734477) (lf 1884227) (lf 13758734477) (lf 13758734477)) (lf 1396149973036711974) (lf 123709890928845) (lf 3522833)) (node (lf 122606352326811) (lf 811075) (lf 128108474179749) (lf 3424585)) (node (lf 127005875314855) (lf 14832771277) (lf 13503521126143666798638) (lf 3424627)) (node (lf 11879702695) (lf 14698569875) (lf 1007707) (lf 14362632278))))) (node (node (node (node (node (lf 286739) (lf 1884195) (lf 286739) (lf 286739)) (lf 16040452263) (lf 1531274456545771540) (lf 1135045110511911098)) (node (node (lf 96216999387271) (lf 16107044931) (lf 96216999387271) (lf 96216999387271)) (lf 105015642841255) (lf 16980386013) (lf 3277079)) (node (lf 855771900802187406) (lf 1613893) (lf 1062975421309026468) (lf 3195211)) (node (lf 6715398561535624495238) (lf 13758931085) (lf 1076488969238724782) (lf 3187075))) (node (node (node (lf 2483200005) (lf 116559507521576) (lf 2483200005) (lf 2483200005)) (lf 7583703057) (lf 999917878962176198) (lf 1153060609606910140)) (node (node (lf 7674638256168252850312) (lf 125358687682646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550824091) (lf 123710025195679) (lf 3227943)) (node (lf 15100813457) (lf 1026937276495052932) (lf 136904835915945) (lf 3490135)) (node (lf 1044931881915957412) (lf 16040730831) (lf 141303419347177) (lf 10604380176))) (node (node (node (lf 4765048839) (lf 125356405981236) (lf 4765048839) (lf 4765048839)) (lf 12282405043) (lf 1794139) (lf 141304157634784)) (node (node (lf 14563942537) (lf 15772450916) (lf 14563942537) (lf 14563942537)) (lf 139100905971885) (lf 1585320401323032608) (lf 3391797)) (node (lf 55528088969221) (lf 1477224662940811272) (lf 2056427) (lf 3309923)) (node (lf 1925295) (lf 62128917192781) (lf 2056439) (lf 1335454))) (node (node (node (lf 92918464454789) (lf 131953610063926) (lf 92918464454789) (lf 92918464454789)) (lf 1387141674136010772) (lf 53332555767885) (lf 3514795)) (node (node (lf 12684894363) (lf 138554572243056) (lf 12684894363) (lf 12684894363)) (lf 4228358193) (lf 15504023779) (lf 3440961)) (node (lf 8412490009117514285188) (lf 1925327) (lf 139104396091565) (lf 3285391)) (node (lf 15906349229) (lf 1728595) (lf 16577650871) (lf 11275624488)))) (node (node (node (node (lf 1204357) (lf 1335403) (lf 1204357) (lf 1204357)) (lf 8781505959783715618958) (lf 121510599237829) (lf 1711436586065690684)) (node (node (lf 113810124955783) (lf 16912449603) (lf 113810124955783) (lf 113810124955783)) (lf 135252212596902) (lf 16980353229) (lf 3293467)) (node (lf 999903581552459918) (lf 6778691653) (lf 131407143297191) (lf 3342667)) (node (lf 22542605918217) (lf 1695823) (lf 62129856716849) (lf 3416479))) (node (node (node (lf 11074084997) (lf 15436415016) (lf 11074084997) (lf 11074084997)) (lf 97318390276241) (lf 1108007568553951430) (lf 8255299679)) (node (node (lf 1812127763) (lf 131955757547606) (lf 1812127763) (lf 1812127763)) (lf 4094124085) (lf 122610245099679) (lf 3408169)) (node (lf 319523) (lf 12027664488512300269574) (lf 136905372803241) (lf 3342685)) (node (lf 1044931881915941000) (lf 13893165199) (lf 9445818464107210014928) (lf 100065222246416))) (node (node (node (lf 13355835527) (lf 131953475846196) (lf 13355835527) (lf 13355835527)) (lf 12282388627) (lf 104576584825608357357961242) (lf 3187075)) (node (node (lf 1769608) (lf 1884267) (lf 1769608) (lf 1769608)) (lf 1564735) (lf 123709890961617) (lf 3522869)) (node (lf 88255274378863047984037892) (lf 180325276221448) (lf 62129722662957) (lf 3424613)) (node (lf 7315267629) (lf 62128917192721) (lf 2056419) (lf 1294403))) (node (node (node (lf 1155085) (lf 14228676692) (lf 1155085) (lf 1155085)) (lf 12148162724) (lf 12839492374438441861196) (lf 3178761)) (node (lf 14832607373) (lf 175926021685280) (lf 59930162274341) (lf 3547567)) (node (lf 30239724199943) (lf 6241787981) (lf 8855504637150434525356) (lf 3441009)) (node (lf 3288719399) (lf 6107619411) (lf 140754200477912) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 2031651) (lf 1335431) (lf 1335431)) (lf 3288719377) (lf 120960574963908) (lf 1711436585126035516)) (node (node (lf 26940249612297) (lf 125358553464916) (lf 26940249612297) (lf 26940249612297)) (lf 8254890043) (lf 6510338139) (lf 3244321)) (node (lf 1319071) (lf 55531042021381) (lf 9076843046387410583718) (lf 3424597)) (node (lf 1333088032240467976) (lf 6375989319) (lf 1657386792661942320) (lf 3539325))) (node (node (node (lf 13221798021) (lf 16644374568) (lf 13221798021) (lf 13221798021)) (lf 797232803100295312) (lf 136904298930391) (lf 210014908956734)) (node (node (lf 46732801122323) (lf 15436873824) (lf 46732801122323) (lf 46732801122323)) (lf 8389107765) (lf 1004422578034032798) (lf 3522857)) (node (lf 1368227) (lf 127008023044231) (lf 1117024664621449384) (lf 3408225)) (node (lf 483363) (lf 8781650092566125265038) (lf 9445818463007429755056) (lf 123154966773776))) (node (node (node (lf 2751537159) (lf 13087719478) (lf 2751537159) (lf 2751537159)) (lf 33538661834789) (lf 14967070875) (lf 3260675)) (node (node (lf 155037179535378) (lf 16913318012) (lf 155037179535378) (lf 155037179535378)) (lf 516151) (lf 9445746397716005191888) (lf 3473719)) (node (lf 99517145063557) (lf 876635) (lf 68726792429613) (lf 3178861)) (node (lf 11879686309) (lf 132506252353741) (lf 1859763) (lf 15302115428))) (node (node (node (lf 13758505101) (lf 15033983072) (lf 13758505101) (lf 13758505101)) (lf 34638307680279) (lf 139103053766869) (lf 3211535)) (node (lf 990895282853200012) (lf 565315) (lf 1603340847750348836) (lf 3342663)) (node (lf 96218610196615) (lf 7315628109) (lf 7584211023) (lf 3539313)) (node (lf 7449468967) (lf 14295916691) (lf 1024123) (lf 14227767331)))) (node (node (node (node (lf 873787397950718084) (lf 98967321215016) (lf 873787397950718084) (lf 873787397950718084)) (lf 7583703085) (lf 1540282755446358086) (lf 141304224653533)) (node (node (lf 6493974569610265067656) (lf 131955623329876) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16845873339) (lf 6376087639) (lf 3178789)) (node (lf 15100813471) (lf 125908377182341) (lf 136904835916005) (lf 3359063)) (node (lf 128104447402149) (lf 7449731087) (lf 132507192107217) (lf 3441023))) (node (node (node (lf 2617319431) (lf 13087703092) (lf 2617319431) (lf 2617319431)) (lf 3959857203) (lf 15101272277) (lf 141304224751841)) (node (node (lf 47832446984211) (lf 16644833376) (lf 47832446984211) (lf 47832446984211)) (lf 12685107381) (lf 53332689952801) (lf 3309867)) (node (lf 29140078370853) (lf 4765294601) (lf 1007723) (lf 3514795)) (node (lf 1532077) (lf 62128917192783) (lf 811091) (lf 131951059927056))) (node (node (node (lf 9731907719) (lf 125356540198966) (lf 9731907719) (lf 9731907719)) (lf 1387141674136125476) (lf 1810525) (lf 3350935)) (node (node (lf 12550627475) (lf 2031851) (lf 12550627475) (lf 12550627475)) (lf 105015911309471) (lf 9445746397715736690848) (lf 3309885)) (node (lf 125906229502117) (lf 1794253) (lf 139104396091621) (lf 3342701)) (node (lf 12684992677) (lf 1080987069898670284) (lf 16712130775) (lf 16107421808))) (node (node (node (lf 918828891648401540) (lf 1884355) (lf 918828891648401540) (lf 918828891648401540)) (lf 1396149973036711958) (lf 139103322218709) (lf 3178773)) (node (lf 122608365609119) (lf 1614019) (lf 130307497435301) (lf 3457353)) (node (lf 100617059360903) (lf 15906513101) (lf 132507192058063) (lf 3506547)) (node (lf 12819243183) (lf 8043744303020015894674) (lf 1007675) (lf 15033172003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa42475c48d0c55 0x1ce2144c2890b9a 0xb1413942918f0a 0x91c14648ed82ba) (w 0x23c60ab827291df 0x1082479c5f70c6d 0x16ec20248f587d2 0x1e4438c88f78c1a)) (q (w 0x1d3c3a886630cca 0x19962a5830f09ee 0x1d3247cc5bb0c6d 0x1e6c38f48fb8f1e) (w 0x1b4247fc6f911fb 0x1e3c3c649018f36 0x1834482c7371207 0x11ac484c4c3120f))) (q (q (w 0x5ac13e490b8aaa 0x1af40a781b905ba 0x194c32786550d3e 0x144a34fc00b0c9a) (w 0x104a486c5cd0bae 0xa74072490f87ea 0x9fa488c0f301f6 0x1b64489c6370b7a)) (q (w 0x1c9c33186670f3e 0x88441b49158e46 0x245e02f80630f82 0x246625684a706d9) (w 0x104a48dc5c30841 0x247e312891d8ba2 0x2486128824f05c5 0x1e62491c3e9080d)))) (q (q (q (w 0x249e3c589258f36 0x10b2494c0d901e1 0x1db2213c4270b96 0x1644306842d9206) (w 0x214c2af88469257 0x171c312492d909e 0x24c63cd8712925f 0x1e3c37249338e3e)) (q (w 0x24de3c48706926b 0x1e6449cc79b0e69 0x171249ec4c51277 0x1f823bcc66d0ef2) (w 0x1e6431b493f823e 0x1b124a0c6e30cda 0x16fc27a49439202 0x19b43cc8632928b))) (q (q (w 0x25263c78714928f 0x24e438f494b8e6e 0x1cf24a6c41f1273 0x253e375873d8e7e) (w 0x24d43634951898a 0x1984363826292a7 0x255e2fb863292ab 0x98a4acc7850e2d)) (q (w 0x256e38d86670d9a 0x107c4aec5bb0c65 0x198439b84c692bf 0x17dc31a49618e2a) (w 0x25964a882f292c7 0x17dc4b3c2d70c6d 0x25ae3cd86e292d3 0x1e6433686e305e1))))) (q (q (q (q (w 0x3424b7c63512db 0x1a0c0614971822e 0x25d648086e292e7 0x41a4bbc2f104fa) (w 0x17341364979822e 0x25f608b810892f7 0x18b24bfc79b0ed5 0x196c34449818abe)) (q (w 0x1a262e986268cb7 0xd6435f87330e19 0x177c2f749838372 0x261e125826c930b) (w 0xe6e1cd839f12bd 0xe7e0dc865f0d81 0x107a360c3f30825 0x170427a495f91f2))) (q (q (w 0x262e16486289313 0x1f2a4c6c95105e1 0x1f224c7c0cb022e 0x45c3e64991822e) (w 0x1a163c186849327 0x1f824cac48d0825 0x91c1364997822e 0x1a2e32f868a9333)) (q (w 0x1b1a4cdc1d70391 0x223400f499d8f1e 0x1594316488d9032 0x1cfc366499f891e) (w 0x256c20449a18e36 0x1c624d1c23d12b7 0x10244d2c7510ee6 0xb2413649a789ea)))) (q (q (q (w 0x26ae0ba82889353 0x1e624d6c2471351 0x25b431c49af92d6 0x26c639f871a92db) (w 0x26ce09281170fa9 0x26d609a81370355 0x109a4dbc1250195 0x17f431b49b98956)) (q (w 0x172c2ec828e9377 0x26fe2de8636937b 0x10224e0c45f0c51 0x1afc0dc49c38b86) (w 0x25fe4bf87988d7f 0x271e31c89c58b2e 0x262a4e4c97f0c69 0xe0c1b649cb890e))) (q (q (w 0x38422e49cd88a2 0x16f413149cf87fa 0x19843cc86c70c6e 0x23e421049d18cda) (w 0x27562f3828e93a7 0x275e09b81390fde 0x1e424ecc97505dd 0xb5c17749db8f0a)) (q (w 0x1b1c33086e513bb 0x25da4efc23d04c2 0x18f445782d70446 0x27862fb861092ef) (w 0x1f4a4f1c05501a5 0x183a4f2c111021a 0x273420949e78bee 0x140c44b49cd882a)))))) (q (q (q (q (q (w 0x27ae493860e93d3 0x10a24f6c9010f15 0x9f24e6c3f3139a 0x17dc16b861113da) (w 0x259a4f7c2b713db 0xb5c13e49f18926 0x1b1433686d113e7 0x276413e49f584be)) (q (w 0x24d43c649d985ae 0x27be11e89ee926b 0x1b1e363878f0d5d 0x514111825f032a) (w 0x1ac43c286e693ef 0x27ee1c2857093f3 0xeac4fec4570965 0x107a4ffc10d020e))) (q (q (w 0x19b438f8a018936 0x28162e182609407 0x15f41ac89370ec5 0x1e7c393895e940f) (w 0x1b5436c86630cce 0x257e16b849b04fa 0x1e7c504c7850e45 0x170c4b3841f1417)) (q (w 0x257e24d895f0b7a 0x1ce4506c7850df9 0x2846262834d141f 0x1b563cf87850da9) (w 0x194a509c63704fa 0x2c35e8a158f06 0x14140f18570942f 0x78c0d74a198a02)))) (q (q (q (w 0x72250dc57103ba 0x1e1435842c7858e 0x16640ca876f143b 0x14042828549027a) (w 0xb1e16082c6943f 0x28543844a2184da 0x130250ac3590016 0x288e2358907920e)) (q (w 0x2896330878d0c21 0x131c513c9050c21 0x28ae11e825e9453 0x9ba516c5b909e5) (w 0x280c3894a2f848e 0x1c543c786fa9463 0x28d623d845c9467 0x28d251bc0dd08b9))) (q (q (w 0x15a42814a3581ba 0x28ee11e827c9473 0xb0e16182cb0391 0x51427a4a3d81f6) (w 0x290649d8636947f 0x43408482a305c5 0x197632f865c9487 0x27ea32fc24b0169)) (q (w 0x6bc28281dd0b5a 0x13c20eec1590a06 0x1c543a684050b7e 0x77c0e4474d8cc2) (w 0x23bc137826d05be 0x9342ed49fb848e 0x291e47e878a948b 0x1b64524c73f0e4d))))) (q (q (q (q (w 0x652526c41f1497 0x9340e44a4f828a 0x184417488f294a3 0x1cd43c5879f0986) (w 0x1c8c336866314a7 0x17dc1f4841f0e3e 0x17dc306466d88d2 0x295e16b8a3a94ab)) (q (w 0x13da52cc2d71425 0x24142634a5b828a 0x29764a782ee920b 0x219a4a6c94d0985) (w 0x107a52fc85f0a96 0x254c1774a6187d2 0x289c2614a6384c2 0x299e21985ea94cb))) (q (q (w 0x199c35a82230331 0x29a61e4834d0e02 0x219a525ca4b0501 0x154c3074a6b92be) (w 0x1c02537c2b714db 0x29c635a87018e7e 0x97c09e814513d1 0x29ce1e4859893d3)) (q (w 0x17b253ac3cf0989 0xc3c2024a778bba 0x1e4253dc5c314f3 0x16ec2034a7d92b2) (w 0x199c3c8871b0c22 0x199e36486cd0cc6 0x195632a86530015 0x1b263318717080d)))) (q (q (q (w 0x184413087910b86 0x28c42034a7f8cce 0xadc53f4a3187d2 0xdfc2b94a818bee) (w 0x181a541c5b10b6a 0x36c0854a85837e 0x2a2624d87d2950f 0x1da2545c30f108d)) (q (w 0x15242d94a8d873e 0x1e2c263860d0772 0x217a547c4690e6a 0xdd43064a91861e) (w 0x2a3c10882f09527 0x29441464a8f8dc6 0x1ac254ac1370302 0xa942ed42918522))) (q (q (w 0x4dc0e48a95049a 0x19ac35b4a978302 0x1b6e33586da8d6f 0x2a662638a0f068d) (w 0x9b4478824b003d 0x2a760bc81c89537 0x1b3a54fc3c90699 0x285c0dc46cf8cd6)) (q (w 0x2a8650784c6942f 0x98254cc3cb1531 0xd12551c5bd0cce 0x1af40dc4aa58792) (w 0x2a9e2dc84f08d7b 0x722554c70906b1 0x1842555c2c5057e 0x1c543c684050b76))))))) (q (q (q (q (q (q (w 0x1dcc3b84aad8cc2 0x1664557c73b0ee3 0xc3c1a24ab1898e 0x2ad62e982709567) (w 0x23ec37d4ab79316 0x2aee1118a4e9573 0x1dda55ec8fb0d5d 0x19ae37685990cd6)) (q (w 0x77c1364abf879e 0x2b0e3b986fe9583 0x1022058c0b104a5 0x15ac2814ac59466) (w 0x2b262338404958f 0x1936327864d0015 0x193e3308715080d 0x2332359c7730d65))) (q (q (w 0x1c5609e81450a0a 0x1cd2565c3e91401 0x292c2114acd9406 0x19b624d866c959f) (w 0x24045474ad18652 0x12e432482d713e6 0x19843c689e0951f 0x27764ee86618dca)) (q (w 0x2b4e28083070809 0x253256ac0dd06d9 0x2b5e22f894d8936 0x2a3256cc3010671) (w 0x18dc0fc857d05a6 0x25ac38f4adb8c66 0x2b764af885892d7 0x291256fc45f0825)))) (q (q (q (w 0x22ba522c1c90c32 0xb1c54d4ae18792 0x2882163c13702f2 0x288609b8187048e) (w 0x1c8c331879f12cd 0x2b8e4af88288cc7 0x58c2b985b30c91 0x9b4139824b003e)) (q (w 0x5140cb4ae58bda 0x2ba6249842895cf 0x3d2575c05115b1 0x1d40524aed81b2) (w 0x2bc62de861095df 0x1312570c33115c1 0x2bce21289399272 0x2a5a57ac2330149))) (q (q (w 0x2a162e88547150a 0x16cc30381bf0ae5 0xf243ef4af78a8e 0x2bee24d882895f3) (w 0x2d257eca7115cd 0x2c061278aff81b2 0x17dc3094b0387ee 0x2c1622085f08c27)) (q (w 0xf7a583c50b0bba 0x2c2604f80a700ee 0x287a585c94f098d 0x88c4238345060e) (w 0x5f437c881f1566 0x257c38f883b0f36 0xfa44278a010792 0x210442988430c7a))))) (q (q (q (q (w 0x2c1c286832902d2 0x142c2ee85f10876 0x29c08884c4961b 0x16c3cd87af0e6a) (w 0xf24534871f00aa 0x216443388211596 0x29a587c95f0936 0x16c3da8b118246)) (q (w 0x20a44578a6900aa 0x60431e843b161e 0x5a41638a2103fa 0xebc1d183670652) (w 0x17742f8843b0672 0xb1e18080510a16 0xca40b4895f10d5 0x72414d88ee9443))) (q (q (w 0x604517826d03be 0xb1c4598a21048e 0x10ec19c8367161a 0xc042ee81370be2) (w 0x17b4583850b00a2 0xffa163c50b0bba 0xf2449c4a218166 0x216443389399596)) (q (w 0x24e441a4b0d8936 0x24e6413882915f6 0x332587c6f91565 0x1d4c27b4b138246) (w 0x10ec2f84b158e7e 0x142c58cc5dd162f 0x1dcc3928aca9637 0xc3c37fc3450dfe)))) (q (q (q (w 0x3c1ff8a96963b 0x1404282856302ca 0x233437f83071432 0xc041948137163a) (w 0x177416382550a1a 0x1bfe0be88b30a16 0xc1c1a18715032d 0x29c03281648e2b)) (q (w 0x140428285ad0ac6 0x2c7603280a08b5b 0x23342d68323006a 0x194c005805715ce) (w 0x2e41ac87090f06 0x10142048461016e 0x1ab438981230e2a 0x239c565871f0f36))) (q (q (w 0xf2c1e083c90f86 0x22cc41c83e90dfe 0x4dc40d888f11c2 0xe8c1b2835b04aa) (w 0xc0419c838f075e 0x142c2868b1b00a2 0xb1c0b4832902fa 0x2b1c1ff8a448b5b)) (q (w 0xc8c01b800f0a06 0xffc2ed43218642 0x594126800f0ca7 0x141430c856b0392) (w 0x16c53446ff8a02 0x3e2384c8af0f6a 0x44408b80e515ae 0x75c051870907d2)))))) (q (q (q (q (q (w 0x31c007803903be 0x24e454b8079037e 0x17c41d783a30222 0x16b41ad83210c7a) (w 0x4dc0c081690652 0xce41b2800f07fe 0x142c286817d1636 0x31e02883010bba)) (q (w 0x392384c02d0191 0x176c126828713fe 0xb0c07880fb0c36 0xffc0638709026e) (w 0x16b41d784b9001e 0x2c6c028833906ca 0x1774180850d0302 0x36406f82e4818f))) (q (q (w 0x117c088894c81bf 0xb0c06f80f901e2 0x186e194813707d2 0x1c265598a711575) (w 0x20a44578ae1114e 0x29a43e447158652 0x48c06480550fbe 0x25f417281bf00fe)) (q (w 0xa3438a861b01be 0x1bfc063801f049e 0x4dc2d6863d0642 0xd941ad818104aa) (w 0xc0419c83af0756 0x5f42868b1b00a2 0x17740b48329058e 0x44406440c78a16)))) (q (q (q (w 0x1ac43c28739098a 0x126c44b8055149e 0x1bfc53483c90446 0x209c31e8321113e) (w 0xd9406388a31126 0x5a458d833906b6 0x1441808329026e 0xb1c0be818104aa)) (q (w 0x17b42ee850b0a1a 0x1f8a063c50b0bba 0x2c5c19c4321822e 0x177458280c706ce) (w 0x31e28580510602 0x1c222d6c23d14b1 0x1e6c356461b8792 0x1bfe55d86b18da2))) (q (q (w 0x22ba384cae31041 0x290c3e6471594d6 0x5a44af8b0d0222 0x290c3e949398652) (w 0x89c09187b4948b 0x1b8c522811105e2 0xb5c52b86d10f36 0xebc1d5893910b6)) (q (w 0x1c5402883010672 0x18f458281690652 0x142c2ee81790bda 0x1b4658d80c7058e) (w 0x15402d8b110f5d 0x25da49cc95f14d2 0x25de22085eb13ca 0x28c50f80350645))))) (q (q (q (q (w 0x16c30d87b5114e 0x8f44bb889300aa 0x24e442d8ae114d2 0xca42ee87150446) (w 0xe8c1d5835b0602 0x18f42da461b875e 0x1c240fe82030c36 0x4dc0b486d1030e)) (q (w 0x143c286850b0652 0xce41d180c7058e 0xb1e02883011636 0x22ca2dac0dd01e9) (w 0xca40b4895f162e 0xb1c28585dd10d6 0x45c06640c7818e 0x9963338264858f))) (q (q (w 0x1f4a30dc54b0c19 0xa1c32946678cda 0x45c4be89ff01b2 0x194e1d78a850602) (w 0x10ec3e9833906ca 0x14418085dd0be2 0x182425c850d0a16 0x176a368c0c70802)) (q (w 0xa8c05886071442 0xa8e18089ff0212 0xebc1518111151d 0x22b419c823d06ca) (w 0x4dc0b4843b10b6 0x182425c80510602 0x432384c40104aa 0x1c242f84715822e)))) (q (q (q (w 0x1c244f787cc8e13 0x5a4249849b0da2 0x143c286850b0bba 0x24e606384690bee) (w 0x1f4c38483ab0671 0x17dc0288301162e 0x15f40998a8c8e13 0x9641ca81f90b8a)) (q (w 0x14e40ea858b0566 0x1844260863311e6 0x1cd43cf877f0c1a 0x1e6c3c2873f0f16) (w 0x28c438f87230e4e 0x11a42fb83e91596 0xeac21d83388e3f 0x1c7c38486d10be2))) (q (q (w 0xc0419485dd1272 0x143c286850b00a2 0xeac32946d1818e 0x1f4421d833906ca) (w 0xc042ee8b050be2 0x12e4286850b00a2 0xa8a329c0c70c12 0xce41b283af022e)) (q (w 0x17c444e87d10876 0x1441808137160a 0x2162151c2550972 0x5a421d89cd0b5a) (w 0xeac02883010672 0x16b4582889c8b5b 0x142c2ee86530546 0x31c2fb86090a1a)))))))) (q (q (q (q (q (q (q (w 0xfcc21442a38da2 0x227445685ad8882 0x2c1c58b88928ca7 0x177436882a30936) (w 0xa9c2ed42a38a16 0x15406442a98552 0xd6449b87308da3 0x1c7e0398b1c8e13)) (q (w 0x24a391c29d0599 0x3640844093840a 0x1cc611082f28e4f 0x31a39fc7950c35) (w 0x142c582884115a2 0xa8c58d88430bba 0x5a40c08adc8547 0xd9c19481371556))) (q (q (w 0x224c02883010672 0x142c1518b051636 0x7f457249378bba 0x91c00f818702ba) (w 0x2a6c139826d0496 0x27b442d415d826e 0x1e1438b840507d2 0x185c2828791060e)) (q (w 0x19242d985490ae6 0xab4304823b04d2 0x45c57c84c684d3 0x1e3c39b80c90222) (w 0x17d457b86110f1a 0xffc2ed802f02c6 0x11a45828609003e 0x43c333471784de)))) (q (q (q (w 0x1c5c30385db0166 0x7f4101818104d2 0xca40b481bb038a 0xab41d783650a1a) (w 0xe8c0ae893708d2 0xce41b3835b0756 0x182415181371636 0x144285850f0972)) (q (w 0x2aac06385dd0602 0xd9c1ad83a302ba 0x4dc58d82a30672 0x142c02883010bba) (w 0x31c30484b90a1e 0x31c2858a76818f 0x18cc4bf8592818f 0x25a2087c579042a))) (q (q (w 0x11042f5415d8936 0xbc44ba828284d3 0x42c1d78ad48547 0xce61808919021a) (w 0x17c2286c3850a05 0x29c41a5450f8886 0x1c5e18384188ccf 0x10123c6c3a309b1)) (q (w 0x24de30b891994fa 0xfcc20a4939861e 0x25de3cd874a92bf 0x17c24e6c5c109e5) (w 0x27242c949e58866 0x261621b89849393 0x29a4f7c3cd0699 0x25dc3cc4a1f8112))))) (q (q (q (q (w 0x27164e2863292ef 0x17b2510c43d0bdd 0x28c62ee85230c86 0x177428f84e70a2d) (w 0x28ce519834e948b 0x183c4edc9db0e9d 0xfec2154a5989ee 0xa3a535c5e714d3)) (q (w 0xeb42c24a8580a2 0x2a3e0f080fa951b 0x1dba54bc8ff0695 0x1dac2cb4a9b8f0a) (w 0x2b5602480d095a3 0x2b5e069802f04dd 0x13c23a7c7850e9d 0x15243134add934a))) (q (q (w 0x1e66498879895c3 0x107a498c5f71389 0x2a2c20449c58e4a 0xf4426f4ae387d2) (w 0x129423a84da95cb 0x2be62a5860e95ef 0x15d4583c3290a35 0x152c52c4b0d82d2)) (q (w 0x2c5438d4a59861e 0x13dc4ed86148e37 0x10ac285828e8c2b 0x2c6e2dc8636962b) (w 0x17c23a8c7730ea1 0x2c7e2ee8b1d8a3e 0x166437eca9b0df9 0x2a6e02d83cd069e)))) (q (q (q (w 0x9b2590c089041d 0x101422f86290ba6 0x174c57084f69647 0x2b86139826d027a) (w 0x18a2592c1810515 0x36c1554b27890e 0x2ca601782728557 0x189a595c0db01e9)) (q (w 0xfa44544b2d8abe 0x7fc4cd4b2f9132 0x2cc602585169337 0x2cce2498721083d) (w 0x2cd6306842d0b31 0xd3a59bc5d704d5 0x175c1374b39879a 0x2cf61bf84e09677))) (q (q (w 0x2cd232ec65d0015 0x16c1a74b3f8bee 0x2d0e044810c9683 0x9ba172c29b05c9) (w 0x80c1474b4582c6 0x23ba5a3c24711de 0x2d1c1724b498bca 0x2b0413742e591de)) (q (w 0x2d2e562834a9583 0x2d3611182210f7d 0x432376c6ef0dd9 0x2d3e1708289040a) (w 0x2a25a8c3cd0b31 0xcc07d4b5387ba 0x2d5e0eb823896ab 0x9b45a389fb05c9)))))) (q (q (q (q (q (w 0x8944734b59848e 0x13404f4b5b8f86 0x11fc2094b5d8092 0x2d86273851096bf) (w 0x10525b1c5750a35 0x16c4f74b658062 0x27ae4f588f293df 0xbc238dc71b0809)) (q (w 0x173c2834b678dda 0x2dae18788cc96d3 0x2db601981e102cd 0x2db2049c04d0125) (w 0x4e41294b6d826a 0x181e2a3860684a7 0xcea2c3c5430b0d 0xc0c1ff433b8602))) (q (q (w 0xc8e17f832287ff 0xc9a192c2ff0649 0x4dc0c3432785fe 0x62609b8188830f) (w 0x15ba2c2c5430b09 0x15042b8456f8a82 0x15ce2a085728ae3 0x5920b3c13502cd)) (q (w 0x17844774165826a 0x299e2ef8a6696df 0x2792058c2a70161 0x10d44af49e58bbe) (w 0x266e09a899a96e3 0x1572546c5431519 0x14e42ad455d8a72 0x156629c85588ab7)))) (q (q (q (w 0x5c20b9c12f02e5 0xbe41974171825e 0x15f629d857c865f 0x53a272c53d09c9) (w 0x1784146414f825a 0x1c7e091871e96e7 0x286a54ac5e51529 0x46c19c4a1b8a82)) (q (w 0xe6e250839a8673 0x2a6a58ac5e31629 0x2d1c4fd4a9b844a 0x1a7e096869e93f7) (w 0x2a32cc6590015 0x195c00546518ca2 0xae334802a8017 0x6e232bc6b90371))) (q (q (w 0x1b0c0fd41b98d76 0xa6636e829883f7 0xd62334c70506b1 0x1c2c1ac46b98e0e) (w 0x1b0e38683588d77 0xe821acc70f06b1 0x1cac22743a18e22 0x1b763a284e4889f)) (q (w 0x1392382c74909c9 0x1d1c27247078e86 0x1c2e3bd85c489cb 0x1712386c77d0b89) (w 0x1dfc2e2470f8f02 0xe863cd83a08b8b 0x1c2a14cc78f0531 0x1dcc33d470b8f1e))))) (q (q (q (q (w 0x7ee3b981fa8cf7 0x19f2386c7850e19 0x1bbc015467d8dde 0x1bbe3c387608057) (w 0x19a232bc7870cad 0x1e243ac46698f0e 0x19463c486508e23 0x1ae20dcc7890371)) (q (w 0x1e2438346b98f12 0x1a063c186808e0f 0x1bca353c7830d4d 0x1e0c36e46f38f06) (w 0x2e3b3800a8dbb 0x1a3a35dc7670d75 0x1ccc34d468f8e66 0x1bd639986f48d37))) (q (q (w 0x1b0a32cc7330cb1 0x1b8435146c38e66 0x1a4637086908d47 0x19ca355c6e10d55) (w 0x1b8434e46738dc2 0xd8e1b1801e8d3b 0x7a181c303003d 0x221400f42ff85fe)) (q (w 0xbd617a801e8dc3 0x7a180c301003d 0xd7400f4305860a 0xda61b4801e86bb) (w 0x7a395c825003d 0x21bc00f473390f6 0x1d16448801e8e87 0x7a3a3c889003d)))) (q (q (q (w 0x215c00f474990e6 0x1d8643f801e8eb3 0x7a3b3c877003d 0x741b6401f907e) (w 0x1dce3fa836c803b 0xdb2009c01306d9 0x20443b940198032 0x2c609c80b086db)) (q (w 0xbd2370c80f0dc1 0x4ec18242f58fe6 0x1c160998704860b 0x1c1a272c13309c9) (w 0x4cc36e47078266 0x1cae3f3872a8dbb 0x1d0a399c8050e65 0x20743a247438ff2))) (q (q (w 0x1d1e40a87468e8b 0x1d623a4c7fd0e91 0x20243b047598fde 0x1d9e40087668ec3) (w 0xa2200fc7eb003d 0x14b40ee4773952a 0x5144c4825e83bb 0x90411f8a168ef7)) (q (w 0x99c13081430efb 0x2b0401781668eff 0x23ec3bd478184de 0x74446477b933a) (w 0x1e0e46f80130032 0x97a3c2c8fb09e5 0x1e44367874f139a 0x5142a5860f0f2e))))))) (q (q (q (q (q (q (w 0x1e262f285168f0f 0x1b6c13f478f82fa 0x18a23fac7a50f37 0x1744408c56f03ce) (w 0x247c2098419070a 0x152c5a8482588fe 0xcb432a483f844e 0x215e210842507e2)) (q (w 0xbfa408c8110c49 0x21be20c841307ee 0x13ca439c91511e9 0x97c2dc86cb0ea2) (w 0x16f42a581450f0e 0x15d431a47878f0e 0x21de2e785f50a36 0x21ee0ff8209013d))) (q (q (w 0xbcc374877114e5 0x3ea43fc2230a96 0x2852442c27316da 0xd3a444c3ed07d6) (w 0x2a841a748918792 0x273635b819a9313 0x16fc139813d09e9 0x28564a488fb080a)) (q (w 0x26744a489c304c1 0x285e5518a7e9387 0x2a253fc1690329 0x125c4dd4a9580aa) (w 0xefc1e383589377 0x2be05780d69543 0x15bc06bc5d30c55 0x2db403a807704e2)))) (q (q (q (w 0x163c31c4aa381f6 0x165c31884c48b1f 0x2dd611182f296a3 0x2dde29c853b0b25) (w 0x2de6097812d0329 0x180425783f91469 0x2dee1fd80b4946b 0x2dfe06c8b7d8496)) (q (w 0x2d425c0c46106b1 0x15725a8c7410eee 0x130a5c1c6c30eba 0x125c4dd8b859276) (w 0x91413f4b8788c2 0x2e2e23084049713 0x2e3623084970985 0xd3a5c7c3890add))) (q (q (w 0x12bc3c14b918dfa 0x16f413e4b938962 0x17fc2338982972b 0x18e431b84c10aee) (w 0x5b41404b979376 0x2e662a485908503 0x200a5aecb5d00a5 0x2e6e096813309e6)) (q (w 0x1cd436d89251225 0x152c27849138e82 0xbdc17e8879111e 0x14fc30788e0973b) (w 0x17dc57c4b9f8a72 0x2e8e03b83249743 0x105c1c380350649 0x14fc3064ba581f6))))) (q (q (q (q (w 0x2ea62588426974f 0x29525d5c5fb0c21 0x18c41784a558a96 0x2ebe2458782975b) (w 0x2ec60f881f30c69 0x2ece17d82f70809 0x2ed60f881f30c71 0x14e433487570ab5)) (q (w 0x7bc5ca8bb0976f 0xa427b4b9583e2 0x2c861708b209773 0x13ca5ddc68b06b1) (w 0x7c413e4bbd8a7a 0x2e9e29c8ba683e3 0x2efe097812d032d 0x2f062aa83150e99))) (q (q (w 0x2ee25d5c2b11755 0xddc27b4bb9828e 0x14ec319437386e6 0x17fc31b4bc38a7e) (w 0x18925e3c2d3178b 0xe543194bc98a92 0x2ef21cac49d098a 0xb4c1774bbd8a72)) (q (w 0x2f36553860e9797 0x65a5e7c03705fd 0x643994bd1804e 0x18da5e9c013003a) (w 0x4d45e74bd5859e 0xca42498426979f 0x2f663b2857c97af 0x2f6e29c853d09e1)))) (q (q (q (w 0x2925eec5ff0c69 0x15625efc08b07aa 0x15f25f0c6c30eba 0xac45e54be38ed2) (w 0x84c10d86be9797 0x16040c0851297cb 0x4c00c874897cf 0xd3a5f4c8ad003a)) (q (w 0x2fb62628beb941e 0x6625e5c6ed1795 0xbba4fcc2f113f2 0x2f1c4c14bef9282) (w 0x2fc61f58404978f 0x2fce247847b0f05 0xd2a5fac6030c55 0x2af40cb4bf78626))) (q (q (w 0x2fee300878297f3 0x1afa5fec9db09e1 0x81c0e44bff85ba 0x173c30185170a22) (w 0x300631686290ace 0x292601c2cf11f1 0xe0c1924c0580e6 0x3c603c413082a)) (q (w 0xf5408c80a09813 0x180c3134c0b8116 0x2e165c288f2981b 0x1852607c5810a31) (w 0x18560a082b90aae 0x2992608c9450809 0xb944cc4c138bee 0xe0c009832485cb)))))) (q (q (q (q (q (w 0x1b0a60ac413082a 0x2aa260bc49d092e 0x102260cc49d092e 0xfac5c54c1b9292) (w 0xfcc21984129717 0x307e1e58bec983b 0x308609c813504d5 0x2ab25f5cbeb0981)) (q (w 0x1d32611ca15055a 0x13c2612c4690a96 0x643a34c2791f6 0x9fa614c8db003a) (w 0xbca615c6e31202 0x81c0c34935926a 0x101a616c5170a22 0xc0a617c4c31296))) (q (q (w 0x24ec3194c3187f6 0x1dc07d4c338986 0x30de1708b24986b 0x23ca61ccaab04d9) (w 0x11a4332493b9276 0xc2c2aa84f09877 0x30fe5d9886c987b 0x310635e86a702e1)) (q (w 0xd12621c3850649 0x26c42024c45865e 0xbdc1a24c478ea6 0xdec3c14c4985f2) (w 0x313615b860e9897 0x17ba152c2a50c0d 0x1312627c5df0876 0x1c2c3ce4c518796)))) (q (q (q (w 0x315631f85ee98a7 0x27262a585f71391 0x315262bc6410c49 0x106262cc4430bc2) (w 0x157c3124c5b88fe 0x317e3b8859698bb 0x2e461e68b91107d 0x1b2630c06507c1)) (q (w 0xf741eb80190026 0x2cc60248b3098c7 0x18e2632c5610a11 0x23f42104c6796c6) (w 0x1240674c698e6a 0x31a42614c6b851e 0x17dc512879c98d3 0x31b603280d2944b))) (q (q (w 0x10aa637c63d0bdd 0xf3c5584c71937a 0xeac19d4c73844e 0x177c1fd842b0852) (w 0x165c55784c698eb 0x31e603280ce98ef 0x31ee01b84fd02cd 0x59a482c9050c2d)) (q (w 0x260a63ec26f1582 0x18dc1cc85790bfe 0x23f4492841f0c72 0x158c0af850298ff) (w 0x177429185ec9903 0x1c6e187871a9907 0x321628880c70a25 0x140a643c2e116e5))))) (q (q (q (q (w 0x14a42f64c8989ce 0x323603280c89917 0x147c647c4e70a01 0x27a649c5491923) (w 0x32560c3808903fa 0x322a64bc1851489 0x29042614c8b8c7a 0x147c2738c848987)) (q (w 0x147c2f64a418bba 0xe6c1d04c998bba 0x249447e85770656 0x157c4978c8a8737) (w 0x24be4bf85908743 0x1b0264dcac118f5 0x1be41a644318862 0x327e56e8408993b))) (q (q (w 0x3286097813104f9 0x982651c4e70bb5 0xb5c13f4ca5847a 0x32a606e87ce994f) (w 0xd2a3c3c2b70f0d 0x25242024cab9586 0x32be2348bb2995b 0x9cc136824b179d)) (q (w 0xb5c48a4cb1882e 0x148c43e4cb38936 0xf2465bc887196b 0x2b0c17b82f9068a) (w 0x32ee09284da9973 0x49426c8c6101a5 0x15d45204c618c86 0x2acc31c8879197b)))) (q (q (q (w 0x32fe56187a310fa 0x136a630cc6109b5 0x18fc2218cc1823e 0x33164d082609987) (w 0x2a92663c43f0825 0x1372664c2f705f2 0x28f2665c64107ba 0x220c3f980730112)) (q (w 0x3336048810c947b 0x1af2667c15904e5 0x1e32668c0c50d0a 0x1ec488478d8952) (w 0x244625587ce80f7 0x32a669c11f0f9d 0xbd266ac4190062 0xf4466bc01d0026))) (q (q (w 0x336e2fb877899b3 0x1f3a66eca030df1 0xf2c4c44cdf81b2 0x338e2f1842a99c3) (w 0x339617e82f7147d 0x3362673c1e302c9 0x92c17a4cd987ae 0x33a6139826d02c6)) (q (w 0x3332675c4ff082d 0x1e6c3944ced895a 0x33be36782608f37 0x32c678c1170f9d) (w 0x123420c803119e7 0x334267ac2f50882 0x9fc2ff82b5172a 0x24943bc82ef05e2))))))))) (q (q (q (q (q (q (q (q (w 0x1c7438986ed0db6 0xbec17c894d080a 0x2400288810fe2 0x8f416b82fd05ee) (w 0x1c4c47e8aca8013 0xbe421d840510e2 0x334606582f705f6 0x44408987b100ca)) (q (w 0x264d4883d0012 0x221a67bccb90e31 0x21e42948c490792 0x1c64561875119ca) (w 0x33e617b82fb080a 0xbf417d85f50ef1 0x3ec01680ca99f7 0xbd421d8cf119fb))) (q (q (w 0x163c2624cff9116 0x1bb439a87a305e2 0x126c39488fd1492 0x33fc438458f9596) (w 0x18f444382f90b1e 0x163e42a888b05ae 0x44c07d80730f61 0x313c4384cff8222)) (q (w 0x17d438587211596 0xbe467f858f0c52 0x222c11e82fd05f6 0xbca2c7c2f510aa) (w 0x25ac1774cff8dda 0x21c44b5c2d71596 0x340643682f9189e 0x28340658055153d)))) (q (q (q (w 0xbbc43886e70876 0x18f444382d712d6 0x25ae43682f91a02 0x2b2c438843b0195) (w 0xb5c17686e311fa 0x28f404f821105f2 0x25ac08987b100ca 0xa7407580e701ca)) (q (w 0x26a441e858f055a 0x21b417a800908be 0x2154654888b19ea 0x12b41bf80128013) (w 0x18fc2218cc309c2 0x15437c834881cf 0x18941dc80cb19f6 0x8f422180e709c2))) (q (q (w 0x46c24382c9107a 0x220c17c829d01ca 0x39a075c63f05ee 0x18a430180e50236) (w 0x18fc44184870c5a 0x2154004887501d6 0x2617a888b1952 0x3342073c63f1395)) (q (w 0x1234074886d1652 0x39c43a82c908be 0x23c444240e78ba6 0xb24073811719d2) (w 0x2405882a701ca 0x2617a888b1952 0x10aa058c6cf0ea9 0x982073c4290756))))) (q (q (q (q (w 0x16da075c7790d8a 0x122460e429d87b6 0x47403580c8854f 0x163e2ee85ea8913) (w 0x224b5c43d16bd 0xe0c20a400999be 0x2a643d849a98826 0xbdc17c805500ca)) (q (w 0x28f408987b0947b 0x110417a8cf300ca 0x117c66a4a3d9116 0x110417a8cf1147a) (w 0x1e5c4f04a3d9116 0x337c51e88749533 0x2ca6156826c947b 0x184411d823d107a))) (q (q (w 0xbf417d85f70ef2 0x26c43ca8713111e 0x223c43a8caf08d2 0x8841784ca990da) (w 0x28f465488549987 0x220c66c40098012 0x32a608f80cc947b 0x110c668c1250199)) (q (w 0x21f458f8b9c99ab 0x2466a888a99b3 0x337e11e870a8013 0x33a62ee85230bd5) (w 0x1362678c51f0b1d 0x183408883b908be 0x1db43c982f10b32 0x1d5447d87510dda)))) (q (q (q (w 0x223c43c854b173a 0x33d623e841899e7 0x21d267bccf7195d 0x109c0258cf7136e) (w 0x21d267dc86d0876 0x33ec4368cf71222 0x26a400c4911911e 0x10a421584570666)) (q (w 0x220c21d891107e6 0x62488c5df0012 0x115c2158333054e 0x177c21983f30852) (w 0xa9e44180091222 0x339441e82c91109 0x1bec53c88fb08be 0xf2465c8ab30e32))) (q (q (w 0x1f3c25580fd10ea 0x221c48882fb05f2 0x21e429388230a46 0x109c153886d0a3e) (w 0x21f421d8009066e 0xa9e2ef85ac81fb 0x14440c183b10b09 0x190c2f545ad8a2e)) (q (w 0x10aa488c5df086e 0x175419b85df0876 0x109c48885ac99cb 0x33de2ef8337086e) (w 0x223c657879912d1 0x124c2f5886d0c7a 0x177c215842707e6 0xc8c2824cfb8876)))))) (q (q (q (q (q (w 0x16b42134d019472 0x33dc43a8cfb0876 0x3f443e833719ca 0x262ef800910aa) (w 0xbec17c8cb91389 0x3f42ee85f081fb 0x27c467945ad8936 0x208c3a58223124a)) (q (w 0x17c458f852719b2 0x223c44385f705ae 0x16b443a863f0c86 0x17742f749c58bba) (w 0x244388855138a 0x27c62218874938b 0x177424d80fd0bd9 0x329a07ec9f110e2))) (q (q (w 0x2ae451f4cb9847a 0x221c41188791992 0xbdc29185270a3e 0x2a944434ab985fa) (w 0x18f44b4888e954b 0x292456187a3154a 0xbe424d8a010e4a 0x3f443882f705f6)) (q (w 0x27c44e288550012 0x13e42f54009938a 0x3f648f8c5b0b96 0x280248fc1250219) (w 0x5724e2c2fb05f2 0x18f44478a011416 0x21f24f8c2fb05f2 0xccc21740098012)))) (q (q (q (w 0xfcc21a89948667 0x339659e862c954b 0x28f2004c0091115 0x4942704a3d8032) (w 0x33ee1fb841299ef 0x303266bc01919ad 0x220c51e4c0d8abe 0x12b43e74a3d87a2)) (q (w 0x335e4418cd69a07 0x1f3a682c1e90ae1 0x139c2824d07894e 0x331666284089a13) (w 0xdfc20885d10c49 0x23ec66c4d0b86f6 0x121409284d899b3 0x12de08f84b69a1b))) (q (q (w 0xd7c1ad84e1130a 0x25a466c879c930b 0x190c4438493111e 0x18fc6868485130a) (w 0x26162428d0d130a 0x1fc410f82231881 0x29b2002c0051102 0x46c26c48818572)) (q (w 0x26144454a6d890a 0xf342cb498590aa 0x340c66b4c41844e 0x334c26f4cd99a0e) (w 0x15c2681c98519b2 0x88c6794d0d83ce 0x343e28f85271046 0x143a688c47508b9))))) (q (q (q (q (w 0x21f42ee8d0f9a1e 0x221c2fb82d719b2 0x340c31f8643111e 0x26164458855130a) (w 0x145a66cc3f90851 0x21402783e1196a 0x1f3c43e8109009a 0x2614445800919a6)) (q (w 0x343c43e4d0386ca 0x49426d8643110e 0x215422e85f505ae 0x117644586090012) (w 0xff41b48cd318c1 0x1fcc681847508ba 0x21f222ec3651116 0x1adc0cc81690a36))) (q (q (w 0x89402d83490e06 0xe9c1d188870f62 0x117466b8a3d07a6 0x26141dc82f705f2) (w 0x21f45228b9c88bb 0x1adc47d819902d2 0x16c1a487030df6 0xe8c44387b1044a)) (q (w 0xbe466b8a3d07a6 0x318630483b905ee 0x11742e785d51a21 0x222c4c28c610012) (w 0x171c2e58d1088bb 0x222c630845d0012 0x29e443c4009930a 0x6640b4887d148a)))) (q (q (q (w 0x1c0c37d86b71292 0x1ec4112805b0692 0x28f41e983a3110e 0x11fc239886d19ae) (w 0xbdc17d82f908be 0x173c408445d8772 0x5a443e8a450a36 0xd2438186b70332)) (q (w 0x221c3d8822500b6 0x28f41e983a70746 0xee417b82f919ae 0x4a41f043498c7e) (w 0xd9430086250b52 0x17ac22e84db0692 0x24447863f130a 0x177443e40099116))) (q (q (w 0x2644580090693 0x241d28d0719ad 0x149c2f84009930a 0x208c445887d07c3) (w 0x2644583490012 0x117644583490bdd 0x33ca51eca0d0dcd 0x17dc113887d1922)) (q (w 0x18fc265888f05ae 0xf6444387b108ba 0x241bd83d706fe 0x110c4458855130a) (w 0x337462440099116 0xbec17c845d8792 0x261611185968f63 0x21f22cac7710b29))))))) (q (q (q (q (q (q (w 0x16b600488750b5a 0x1c9452483c9197d 0xbe4220841f10da 0x16b4630c49b05f6) (w 0x2154004887505ae 0x32fe15b825e8b5b 0x334e2c486090c91 0x16f410c800513e5)) (q (w 0xb5c31a8bdd0b2e 0x1634278400590aa 0x2c5a679c2fd05ee 0x340e2ef8b178a4e) (w 0x341e17881110199 0x33cc37682d70876 0x142ba8a4110f2 0x1be449287010eea))) (q (q (w 0x1bec47d87030db6 0x21d41e4887d1892 0x16b443888550012 0x16b649e8638800b) (w 0x17c249ec005196d 0x32de49e8c498bbe 0x215465b89f110e1 0x14443800910ea)) (q (w 0x24f61a4893d0bd6 0x10ec43889f10bd9 0x2443a8005110e 0x221c65a8855127a) (w 0x2a2002c349000a 0x2602004c3db00ee 0x4f428443498592 0x24f6018832490ab)))) (q (q (q (w 0x222a360c4350d81 0x5a40cc4005800a 0x32d6127828e93e3 0x32de2828ce70a01) (w 0x33a673cb1f10f9 0x339c4454cf380aa 0x221c1678c609a1f 0x32140f1859d0ee6)) (q (w 0x141443a88710bda 0x110c21d851f1922 0x142f28d0f1106 0x11744384c6189ce) (w 0xbe421f843510ea 0x3184445445d85f6 0x11042f74c6190fa 0x13c422f8bc89a1f))) (q (q (w 0x17d412d870a9793 0x4f45178625107a 0x13d422f888f0a92 0x2ecc2048caf09e2) (w 0xbdc17d8d0f10da 0x96e00285e105fa 0xb3c385823b0519 0x18f444788f30bee)) (q (w 0x1c8452487a304b6 0x1c4c3a5849b1402 0x178417e82fb05f2 0xbec17c8a03000a) (w 0x280e31e85ec84b7 0x1ec4443825b1115 0x335a3d8cc6110f2 0xeac20c84510916))))) (q (q (q (q (w 0x179c1f984290856 0x1ec44388435000a 0x12d622884b49767 0x223c2a482c30c55) (w 0x30fc65784f108be 0x220c3f9894911f6 0x220e43682fd05ee 0x142c61fc0510675)) (q (w 0x17c4214842b0756 0xa2466bc28d0bb2 0x344e21d80050bce 0x33e46378469111d) (w 0x33e655c88230a62 0x17c467c81a1019d 0x222c21d80050bce 0x33e63d8887118c2))) (q (q (w 0x67e002819f145d 0xb9421380ff01a1 0x179c0c48a850092 0xb9610182870876) (w 0x174466488830df5 0xb942918b15110e 0x17c467c883d033e 0x142f382870406)) (q (w 0x222c4368d130876 0x1ec44388c6110f2 0x20f455c887c833f 0x67c14782470be2) (w 0x222c21d80050bce 0x67e5d987b110e2 0x21d42218ca90f9d 0x10420cfc19f05cb)))) (q (q (q (w 0x67c445441188fe 0x1ec60be828e833f 0x2d23e7c031019d 0xfdc066841301d2) (w 0xc7c00282f5049e 0xb3c5b340e9833e 0x208c14487030446 0x18c02481110696)) (q (w 0xbe406780cd00aa 0x1174074800505ee 0x11762f08b0481d3 0x26a2441c4411115) (w 0x61419282f507ee 0xbd60cf800510fa 0xbd4147823b19b5 0x222c2f08b9d0e96))) (q (q (w 0xbf417d88830f9e 0x3a4304819f000a 0x1bec679834a81d3 0xbe444584410ef6) (w 0x14bc582488385ee 0x208c542c88b0bc2 0x3a444380051106 0xdc54281669107)) (q (w 0x20f4123826f1582 0x221c0cf80051106 0x20f2441c4e901d2 0xab400282b71332) (w 0x14a458248839106 0x8ec1304a858bc2 0x222a5b3c28d1573 0x220c43c8005150a)))))) (q (q (q (q (q (w 0xbd2074c0e9110e 0x67c3e7844119ce 0x265217ac88b0882 0x222c22082f5137a) (w 0x3a6074888f000a 0xbd63e78ce7064d 0x280a193c9c505c9 0x96c43c48838a46)) (q (w 0x332444788871916 0x1784074886d195e 0x252456182e5000a 0x96e19387210e4a) (w 0x96c438843b05e9 0x9ba074c0e9033e 0x3a4445419f82b2 0x96e09280c881d3))) (q (q (w 0x1d0a172c6a702e5 0x227400c8013003a 0x10a419b8c3085eb 0x3ca193c5e3084e) (w 0x284a353c48500ee 0x17dc4ec89ed097a 0x8042c2486d85ae 0x564124826a938b)) (q (w 0x160411585b084d7 0x6b22d8c62d0586 0xa2a4f6c1790456 0xb744c1428b8bca) (w 0x17dc4844a8585b6 0xdc0b2490988d2 0x2ece28081df173b 0x139c3c74c318a06)))) (q (q (q (w 0x11a42fb8c3298c3 0x32be08987a69867 0x2fd60e482c317e9 0x332605b80b90cb9) (w 0x72266dc4691559 0x4c6144ce78536 0x1df41304c2991b6 0x33ce22280cc8efb)) (q (w 0x2de2630c52118c1 0x204c11189f30d62 0x344e28f880699f3 0x32fa68ac5dd100d) (w 0x23d268bc12d0262 0xfa424d85c51492 0x1f1268cc1330262 0x1c345294d1b858e))) (q (q (w 0x126c23483e90ef2 0x10ec22087fb0fee 0x4cc09885f71a36 0x30c2bb8bba94a7) (w 0x259c319846708c2 0x346439a879f0982 0xc09887790e1a 0x202c3f88133000e)) (q (w 0x1f92061c3e90936 0x200c19f8c61177e 0x1c361948a79080a 0x1c3423386b912e5) (w 0x2b2c47a87ed100e 0x252447e839b13e6 0x1cdc39a86db0d6e 0xc098812f0e82))))) (q (q (q (q (w 0x126c40587f1000e 0xf2406185fd07d2 0x2efc538834e8007 0x1ea402a84890fca) (w 0x100c08881130192 0xc26084c50f8a 0x1fec3fb83c90936 0x18f4409843b0882)) (q (w 0xe68d8a531036 0xe0018cd50ffd 0xb5c48086e305d9 0x1e098812f13e6) (w 0x2dca061c52f0c91 0x2af45cd470d859e 0x200c111854b16f2 0x1ea6293851f0fca))) (q (q (w 0x1fdc529c4410829 0x13d41f38307061e 0x4b409888fb0e16 0x4ac5ac4abd8266) (w 0x1832095c5e1101a 0x200c2a58b9b13b6 0x276e18784f4901b 0x2eee4018133025a)) (q (w 0x205a5dfc1230191 0x2574210412b8256 0x346631f8c4e92bb 0x27ca68dc22316f1) (w 0x9ba68ec131025e 0x32a43e24d1f8bb2 0x1f1422188168f8b 0x348668a85ec8f8b)))) (q (q (q (w 0x201a525ca4b0841 0x34966908d238a4e 0x201a693c111098d 0x34ae4098d298a46) (w 0x1b5c3598b790446 0x34746908d250fca 0x348640b812b0fda 0x3282696cd1b0fc9)) (q (w 0x1f92697c2d70dae 0xf242cb8223162e 0x1e9431c849b0ff6 0x34bc3b889f30db6) (w 0x1f143ff8131025e 0xb5c31e88130bba 0x2c5e09587ed1a42 0x26ec36186df0579))) (q (q (w 0x27cc00386db0f4a 0x6dc0d98131025e 0x182412a880b0fe2 0x1fb416b87c50ffe) (w 0x2e6c2c6854d0256 0x348431e88130aee 0x2c5c2ba8a411006 0x3282003c7c50ffe)) (q (w 0xb5c00387550db6 0x201c40b812b0fda 0x4bc31e8cf8800f 0x1ea440941b38262) (w 0xe1419141b78a46 0x14a455e8802857b 0x177c2f785f10c92 0x12e4003881b0bee)))))))) (q (q (q (q (q (q (q (w 0x1fb44f986d30876 0x1b7e09781310256 0x17c40dbc1b7100d 0x206c36f87ff086e) (w 0x143a36fc5df000e 0x206c0db88070bba 0xfa438541b7800e 0x1aba3d4c1330262)) (q (w 0x4b468d854b0f0a 0x34ac003881b0266 0x1f923c2cd131006 0x9ba3c2c7851a46) (w 0x1fc658287c58b9a 0x202e2fb849b0c65 0x1ea455ec79d12cd 0x4ac3f685f70936))) (q (q (w 0x6dc3ff86df0ff6 0x2c12003c0071036 0x1e1400387f71a2a 0xf2c2634007902e) (w 0x6de0bc8c0e8257 0x2e6a36fc5f70f51 0x2b623c2c8030a96 0x2c5e28987a9875a)) (q (w 0x345a607c0630191 0x33e600387e9133a 0x200c5cd854b1025 0x1fa2690c52d0a5e) (w 0x104a695c0071a2e 0x20343bc845f07ce 0x147c3c2874b0bee 0x4c468a8b05100e)))) (q (q (q (w 0x1fdc40b84410266 0x17742918b048f0b 0x345652b87ec901b 0x1e14409880d100d) (w 0x1b4a3c2c7f7102e 0x1b7e3c28d1d0dbe 0x1fa4096813104c9 0x110c2f94265800e)) (q (w 0x178468985ec9a5f 0x34c640b86df0fda 0x30ec4098d290bd9 0x110c3ff8d311006) (w 0x17843c2812d0bde 0x34c636f87ed102e 0x17dc3bc878b15f1 0x4cc09886431026))) (q (q (w 0x11a400182649a67 0xfa469982658ffe 0x205c00387e9056e 0x992699cd310f0a) (w 0x1c3f482b70886 0x99640b8d310f0a 0x200c1328d130be1 0x1fb440b85e11a66)) (q (w 0x17842f842658dbe 0xe2c0f4856e8dbf 0x201c63088028f0b 0x100420d8cf29a63) (w 0x34d624d84c09a67 0x1d2c403851f1775 0x4cc09885f50ef2 0xb9e173825e900f))))) (q (q (q (q (w 0x2cb468dcd1b1025 0x18a422f8a791006 0x2524359825f055a 0x347436986d7133a) (w 0x1c3f4812d0262 0x1c2c3698a569a3b 0x4cc098812f0bea 0xfa468e80070fd2)) (q (w 0x1f9268ec2651036 0x347640b8d1d1a4a 0x34962f08d230bd9 0x1fb469bc5e10bd9) (w 0x2e6a69cc8171a3a 0xab431385491a26 0x1abc4ce88fb04be 0x204c111880716f2))) (q (q (w 0x34943f28d391a52 0x4b40988d1d0fda 0x205c00387e907d2 0x98a403c2651036) (w 0x1fa409681310006 0x1acc5bc4b9b800e 0x204c1118b9b0d96 0xca41878d309a3b)) (q (w 0x295c56584090fda 0x1b3448088fd1362 0x4bc5cd80030d8a 0x1f9400387e907d2) (w 0x18fc31e87ff1a3a 0x99440d8817100e 0xab42468628900f 0x1b4c4ce825f1a3b)))) (q (q (q (w 0x171c2f087ed13e6 0x1fa40968131025e 0x206c40387f7000e 0x201c3fb826904ca) (w 0x27cc4aa86d29a4b 0x1fa40968131025e 0x11743f64d31800e 0x1fdc69280031a62)) (q (w 0x348e6918d25900e 0x88c5bc89550d5d 0x204c0018d230fca 0x4c42208c6f0bde) (w 0x1fdc00387e9025a 0x1784132881b100e 0x25566898d248007 0x1b3c65082e716f1))) (q (q (w 0x4b409886db0d6e 0xc3f680070fd2 0x27d2173cd230fca 0x4bc2e88627055a) (w 0x348c3f281b30262 0x99440d80030fda 0xb9c3aa84f30a92 0x1c3f4812d0266)) (q (w 0x1d5427a8307082a 0x4cc096844105ce 0x200a001c8070fee 0x1382001c00312aa) (w 0x17f4385412d874a 0xe00188168263 0x4ce1bb836f0b31 0x1fea0d9c24d0555)))))) (q (q (q (q (q (w 0x2a62132c003189e 0x1ffc36782b708d2 0x18f43218b9b1036 0xb9e00387e904ca) (w 0x27843f6c45f1839 0xadc68b86cf0f2e 0xb9c3fb863d1036 0x1c3f480030ff6)) (q (w 0x1ffc6948a668fff 0xc3fd82e70fee 0x1ffe5a882f085cf 0x10cc401c3f31329) (w 0x206a403c0030ff6 0x34b24aac8071a56 0x255436587511a42 0xb9c4098cf90d5e))) (q (q (w 0x177c58288071036 0x346a403c0030ff6 0xb9e36586b305ce 0x1fa409786df1a29) (w 0xadc4f34007800e 0x1b144808006825f 0x1fdc2968bba800f 0x10ec00347e9900e)) (q (w 0x1f943f480030ff6 0x2e6c365875105ce 0xdc191400384ca 0x140c280848f000f) (w 0x99659685cf0c5a 0x32a173c48319c9 0xc40b47e58246 0x139617e84e48007)))) (q (q (q (w 0x1c1236ec2fd0db9 0xbf4383470585fa 0x1c1e1c58d0485fb 0x30da3f4c5dd1909) (w 0xdf468547f78bca 0x201e2ee8ca28ff7 0x27b21d0c63d0741 0x49c35348138a4a)) (q (w 0x6de29281b68d4f 0x2f0223bc477121d 0x179c638481788da 0x243e00a8c749037) (w 0x318a4aac5391705 0x171c43b49e787a2 0xe6e250839a90ef 0xf8a2d8c5250b61))) (q (q (w 0x14621f1c3e506b6 0x67a1f2c5150b92 0xfdc604419f8496 0xe6e1de839a8a2b) (w 0x3de1c1838701ed 0x22246648b810809 0xd2c1e083bb00ae 0x146600180b9068a)) (q (w 0x27b6230846706b1 0x33aa1a4c4870691 0x18a43168ab70ba2 0x310a533c2c9091a) (w 0x18b42e88417006e 0x1234164898b156e 0x1e163c280fa9533 0x1b7435e4b518c5a))))) (q (q (q (q (w 0x18cc0ea81f9052a 0x1e8c5d3860d11e6 0x1c8452489030e16 0xfa412280bf11ea) (w 0xa5435e4b798006 0x23cc31981d503f2 0x240c3d18ba70c1a 0x30421187211492)) (q (w 0x19fc340864d065a 0x1a060018275000a 0x23cc0ea829517fd 0x240c3d18ba70c1a) (w 0x2e0600187211492 0x2f0c30681d50d79 0x1c2c3bc879d0f16 0xc13b829505ba))) (q (q (w 0x1c2c12c80ba9707 0x1c145c186370f3a 0x1406086550cba 0x1a06001868104ea) (w 0x15dc36180d5089d 0xb7432b87570ab2 0x23cc31981d5052a 0x1e8c3478ba70c1a)) (q (w 0x29245048b811206 0x2de434088f50e42 0xc3c1f48275000a 0x1a0600183090622) (w 0x9dc32e87050ef1 0x1084479832d017e 0x1447e8925083e 0x101a347c00304ea)))) (q (q (q (w 0x1e2c38986110d02 0xfa418783110d1e 0x1c142a5857c8d03 0x7542e2839f0ed2) (w 0xcac13b829505ba 0x18cc5e1860d0c22 0x1e5420f842111e6 0x1c4c4d888fd124a)) (q (w 0xc1f48681080a 0xa560a6826284ef 0xc3c2e2ca330809 0x2684133468187d2) (w 0x3c08d80e48d1f 0x2db40b380f901f6 0x3e62bf87e881cb 0x2686300847b1315))) (q (q (w 0x992519c52f1405 0x9ba132c63d0abe 0x172c2e684151936 0x1a5bcc4410bde) (w 0x33244f640078706 0x2e060018a790812 0x13d25c1c52f1a6d 0xc92058c2630162)) (q (w 0x2f4a27ec03709fa 0x1b0c2724b9b918e 0x11b4549840489cb 0x2ea549c9031292) (w 0x2ee001864d0cfe 0x156a5d3c19d0191 0x16fc27a84f103a6 0x8f415b886c83a7))))))) (q (q (q (q (q (q (w 0x4b609684da90db 0x2eee05f80c10175 0x13725e0c4870c55 0x165a5e9c3d7090a) (w 0x25525ffc1ef03ee 0x30262c88597039e 0xb5c11e8c2b05d9 0x30de3248d0e9857)) (q (w 0x3d410481e519cd 0x826085897d01e6 0x9fc13e80430189 0x31c6025842698c7) (w 0x13cc1ba854f1305 0x18ca63ac00309ea 0x260a642c5fd093e 0x326e001849f0942))) (q (q (w 0x32863cb86ed05d9 0x33962ef863d0bd5 0x2e5a56dc00315b5 0xc3bf4b978006) (w 0x1936001864c8eff 0x1942005c0030015 0xc44446518006 0x1976001865c9113)) (q (w 0x196232ac0030ca9 0xc35f46598006 0xe7e001839e8d7f 0x195a35ec0030d79) (w 0xc0dc46578006 0x215e00188568373 0x260a5e3c003178d 0xc5f249838006)))) (q (q (q (w 0x31fe0018c7e97cb 0x1df2542c0031509 0xc664477d8006 0x33262ef8c6e8007) (w 0x339e22084351161 0x33ae293852d1185 0x13c267cc5dd10c1 0x224a682c9830616)) (q (w 0x110444f4d0b8876 0x2e0e31e8b829a27 0x345632c86a902e1 0x1d9268bc6590d7d) (w 0xe64196857d0caa 0x339c68547659402 0x14bc29388d29a17 0x3486486828e9a37))) (q (q (w 0x139c0be85210a25 0x34961e587c29a47 0x16ca694c00306b1 0x5d40e445878b0e) (w 0x171c2e98603051e 0x53c32c86a09a57 0x34c603580d09a5b 0x18e269cc7c10246)) (q (w 0xf244e34d3b8942 0x34fe1e485969a7b 0x350624a8461185d 0x1d9a6a1c49b0c71) (w 0x22ec00e80130032 0x351e32e83589a8b 0xc5405680450722 0x107c47a84c10052))))) (q (q (q (q (w 0x282439e8407080a 0x1e743cf87a31292 0x2f926a4c49b07d2 0xcac1a24d4b85a2) (w 0x5141314d4d8776 0x35462aa89829a9f 0x3ea6a9c5d30c49 0x2a720f3c1e903ce)) (q (w 0x2a761f281e9826e 0x34b26aacc710195 0x34b612f8261004e 0x1c126abc25d09ed) (w 0x25ca6acc32d0006 0x2b405d49738ca2 0x126424a8aa89ab7 0x7ce0f9857c9abb))) (q (q (w 0xa24146817514a1 0xc246a34a518bc2 0x1ec62f287b09abf 0x141a6b0c1451875) (w 0x5a45834d638646 0x359e2e08a3e9acb 0x189a6b4c4870c59 0x146a6b5c5410a8e)) (q (w 0x17946914d6d82d2 0x35c624d88f29adf 0x66a6b9c04b15b1 0x35de35b8d75828a) (w 0x14426bcc6d10335 0x150c6bdc51300a2 0x2b6428d4d7d8a8a 0x17dc24d82769aff)))) (q (q (q (w 0x36062a9898284ef 0x8f40cd86c704bd 0x24f406946c7828a 0x11a444e84410832) (w 0x152c2fb890708be 0xd9c1b0836b1736 0x140c5ce850086d7 0x24f605f8420920f)) (q (w 0x16ba5cec04f0e29 0x1fa445d864307ba 0x237c2a285410a86 0x71c0e082370472) (w 0x37e06f80b4846f 0x237a0c7c18f13e5 0x70411c82370a46 0x149c46f41c1838e))) (q (q (w 0x150c3f488de838f 0xca455942378a8a 0x7040e382369b07 0x10dc56c41c79176) (w 0x149c6be85110be2 0xd9c2a188df0bba 0x7060e381c10a8a 0x23420e3c9bd0851)) (q (w 0x75427941c18382 0xab413941d183a2 0x41608280f483ab 0x8de15782b5073d) (w 0x18324a9c95305d9 0x25ca6bec5f908ca 0x9741794d85816e 0x36263f488d09b0f)))))) (q (q (q (q (q (w 0x2652569c94915a5 0x150c6c44d8b8b96 0x120420945438a8a 0x17c42ee88d08a8b) (w 0x150e2a188bb0886 0x34d26c4cc171425 0x149c4684d358792 0x2342419c5431066)) (q (w 0x236e46d85430a46 0x1ffa6c6c13d0335 0x1ffe35986b70dd2 0x2dbc0b48abb1099) (w 0xb3c16b88650512 0x109a426c8db1066 0x283421d86531b06 0x124c24d86e7115a))) (q (q (w 0x1774426898d05e2 0x16240c588c70a62 0x20cc11183c90ffe 0x234428f854311b6) (w 0x15344c146538a86 0x2a5434047ff8a9e 0x189444e845f01de 0x3342f484411ad6)) (q (w 0x7042a08547115a 0x16241b083df0a86 0x236c1e483670972 0x194c08987bd0222) (w 0xd8621d80cc8383 0x150632983678222 0x231c1b581c111c5 0x194c08888db0792)))) (q (q (q (w 0x7062a088ad0936 0x150c0e0851f11a1 0x245448d87f48383 0x29f453c436b92d2) (w 0x1f722a1c60d0a83 0x70445d84431952 0x151e0a2825e8383 0xbb2329cca115f1)) (q (w 0xc3c20447bd935e 0x1fd611f825e8fbb 0x20ce187846517e1 0x2f92426c6570ead) (w 0x86c0cd48658cb2 0xc5c27a489d8282 0xb4c5ee48ad828e 0xe4c2bb85969177))) (q (q (w 0x1af40b68654918f 0x236e1118a7291a3 0xbb2471c2230b31 0x2a8426249158446) (w 0x1aec396846e9237 0x263623384c68e5b 0x1a92539c48d0c49 0xe5c1a24a7d8372)) (q (w 0x29f40b843938726 0xb6416986be872f 0x2be61f48a92952b 0x35ae09284390199) (w 0x1dfe133813f0efd 0xa0a0e0c1c111bd 0x1a406448df82d2 0x363e06086549b07))))) (q (q (q (q (w 0xbb451d818d04bd 0x63637686db0d9e 0x2e631800b0d0d 0x2852343c16d0cb1) (w 0xc3c4a24d91861e 0x44c661494594f2 0x364e05c86549987 0x1b0c6cac1410d7d)) (q (w 0x366632c8a949b2f 0x9c24e5c6411395 0x13ee1648bc109f6 0x128420f839912ad) (w 0x36761aa846e9b37 0x183a6cfc3e90fb9 0x17f43bc4da18aae 0x66c0f781729b47))) (q (q (w 0x11c0cb4da5832e 0x18ac2fa86329b4f 0xd2632083489b53 0x23626d5c5fb0c1d) (w 0xb5c31a4dad8b22 0xd64196865c9b5f 0x14e429f8c4c9b63 0xd5e1ab846e9b67)) (q (w 0x2f0a6dac4e915c5 0x5241334db7924a 0xae46d04db9856a 0x36ee12186be9b43) (w 0x351a6dec2b11b55 0x1af26dfc3110656 0xa5c3bc42e585ca 0x370632e89ec852f)))) (q (q (q (w 0x171c2fa8bd50519 0x2f460118bd09b87 0x371601180270335 0x371e29f853d0ef1) (w 0x99a6e4c6a51b49 0x6626e5c13f056a 0x2e46c24dcd867e 0x17f41ac4d8581d2)) (q (w 0x18e431b83991b9f 0x374e07489729ba3 0xc246df8d591b45 0x368e05b83e9061e) (w 0x2f126eac0e91ab5 0x4fc34f4bc585b6 0x14a6ebc145047a 0xd4c1ab4dd9810a))) (q (q (w 0xd5e1bb855c86a7 0x376e23684651551 0x36723fac2b30fe9 0x1aac0b94d9d86a2) (w 0xbb26eec32b06b2 0x123c6144ddf84f6 0x22e26f0cb5108f6 0xcb46df4de3890e)) (q (w 0x1046d34dbf8612 0x10c01e81969b4f 0x4526d3cda70846 0x2a5417682ef0442) (w 0x16626f2c13f04ba 0x4cc3964de786ea 0xd62099c8c70892 0x369a463caa11bce)))))))))) (q (q (q (q (q (w 0x1b0c34e80031bca 0x95c3bc469d86b2 0xdcc224846e84af 0xcb402b834a86e7) (w 0x379632e870488df 0x2e226f3c51d0a01 0x15ac0b24b89817e 0x379e2738de69bd3)) (q (w 0x1dca0e4c1c10391 0x7044fd47738382 0x7760e081dc93f7 0xb0a541c1c11505) (w 0x70455542c38382 0x28660e08a189557 0x266a19cc1c10671 0x7045ac499b8382))) (q (q (w 0x4e0e0801296b3 0x7200cc1c10031 0x704600401d8382 0x30560e08c149803) (w 0x279a61cc1c11871 0x7042d849e78382 0x2fd60e08bf48b63 0x2942104c1c10411)) (q (w 0x70454e4a518382 0x7a60e081e8953b 0x2ea0e0c1c11a55 0x90c14b40bb81d2) (w 0x3a40568972852f 0x304196842292e7 0x37ae009801e9a57 0x7526f6c2d50d7d)))) (q (q (q (w 0x26b44c941d5827a 0x8b42c08b209327 0x743a24b218302 0x365632c8d949bdf) (w 0x4c00e80190ec1 0x7400c8dea9be3 0x5542b185029bd7 0x4d41374df38a56)) (q (w 0x743954df58272 0x1cc01c4df78026 0x185e15b86169bf3 0x16626fdc5bd04bd) (w 0x34226fec21f0a9e 0x646f74d098a42 0x7341764def8026 0x1afa0e6c25f1a5a))) (q (q (w 0x18426ffc2af056a 0x1dc2b74dfb9bf6 0x15be07d862b00ea 0x1e9a700c22700b9) (w 0x18b2701c1170246 0x45c6794e058586 0x38262a584f69c0f 0x27a705c1591a11)) (q (w 0x8c40e44e0d8112 0x36c0e44e0f8456 0xb0c07d80f500ea 0xb8416f81c89c23) (w 0x18ac1c5807e9c27 0x174c0a889cb0ade 0x9b466780fb04e6 0x207a2b7c2c911e2))))) (q (q (w 0x18aa478c821135a 0x1146c249cb83ce 0x3641044e15883e 0xad40a4825e9c2f) (w 0x386662081148293 0x351a6fbc0191bed 0x2cac0e44e1b862e 0x175c3c74b2b8586)) (q (w 0x384c4d54e1d8f62 0x387e0fb81709357 0x5c26afc3111abd 0x15e431a46ab8d56) (w 0x388e00d8e169c43 0x348a098c7050261 0x348e2f28c61151a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1491011),(3,121510263562405),(4,8892253978219376681096),(5,6287759922768338584462920419164164),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,810728206269186100),(21,130868728892618215167950853),(61,66498963782546637118914693),(73,113260906021007),(87,155037179535383),(88,30528992813381748808515604),(93,234198726703366148),(97,9482761497897642754217),(99,1121523314164293729),(107,1139540462862303411),(111,945860937055060115),(114,4624946529149222983783415943594149),(115,1108004270019068111),(116,67),(117,36875853429412795251048468),(123,923346238124064922),(124,75264524646616316440600673),(126,5192923331458787924176897320853715),(130,8228238753808459759775),(135,4501514520122959978537),(149,1585320401322639377),(150,9445746396616225054880),(151,208915598770229),(152,15386422081103422177330),(153,7464233777429623036575461338005552),(164,1387164214124494893),(167,10773348923201055662084),(174,1720443783642538039),(178,810742502202318980),(179,1026915284316102788),(184,1324083581899038726),(185,1324087980348203014),(195,819750800968704134),(196,1035923583082487942),(198,130868507639794965915516969),(199,11437229051169969840137),(207,125906229469331),(217,9224227824150620070047),(219,9076883578782177681577),(220,1769972931565568044),(224,9335183005420361162914),(227,9076798002144061350054),(228,102266259734690),(230,435612606965043339685143058709363996901382),(232,1603336999258267693),(233,901327947572999531092253442116),(234,12147204133),(238,636377351706831180215142916232),(243,130306893258912),(244,1040433780048076967),(248,11437229051170506792998),(249,1648379043718479921),(253,128452426897000134244352014),(260,8191345249716242997402),(283,1842030525804879918),(297,837769598330101906),(299,124826092322162294972129317),(301,1843336),(306,76473745654669071571648700),(308,1153058410315186389),(309,1031427681311695017),(315,4612122918174616887351),(320,11437229051169969717255),(324,12752183462),(325,1040435979809603750),(328,2892073),(330,11363649242107861958661),(331,15237452002731642806327),(332,126035017979635242799349786),(334,77380144848956864352092305),(337,2287643989510319243286),(338,138555311210687),(339,136904097587413),(340,1108009767241474203),(341,9224227824150620029087),(350,130306356584580),(353,139100905914530),(355,1769631),(370,32038674285319895036256262),(371,77380587521266241387331744),(378,981901280825409620),(382,26374602851),(383,887298196832829572),(384,896305396087570564),(385,950348591616016516),(386,124804368744580),(400,16912752764),(401,116561924366468),(402,125358017388676),(403,8523395679932774629508),(407,1468220762757849094),(409,9076798001593970188423),(412,1013422079700615327),(413,126457663250566),(420,1139543212245655733),(425,1567320847227289693),(427,13429788191944442880044),(428,15053020595190753755202),(430,923326993851793540),(432,16711868576),(433,932334193106534532),(435,16711868449),(436,986377388634980484),(437,4612109404625277739030),(438,119860593524899),(441,881518489092744675091643342884),(457,180326282944580),(458,14094897806459651350560),(459,32038674249289998237229062),(461,227056735150159),(463,1842030525603495980),(464,1139547611097506012),(496,1121531562649387177),(497,131956429430928),(498,1071984270166769830),(511,981902380739747986),(520,9335065929974743187652),(531,122060287959238),(534,3121521),(536,123709823836373),(551,126941712488478997090025498),(558,136904768659639),(567,1477228511097069575),(571,139102919524565),(580,11342700689),(602,1008928926910234782),(603,8302039255747332260001),(609,4501442454832206561312),(626,32040224014508261408079938),(637,76473782512126772435656882),(638,128106796458149),(646,8560320698774472663204),(647,136905708339425),(650,125358822826131),(652,462838519510479095907933468170666729873429),(672,1715926989540073554),(673,37783433354955438108090450),(674,123709555384530),(675,11363649245956354228265),(684,13429734148748914294828),(685,13429788193594314162220),(686,13429788191944442740780),(695,9335065932171618623648),(696,1135039063399170220),(697,1135037413527748780),(702,1648379043718479918),(706,131957436039342),(707,596758434119235748101247860910),(711,1153058409375654104),(714,15680241429891399680048),(726,4058720597062372016160),(728,633901773564598946092073427106),(730,990912327162527903),(738,3394583760616229994504),(771,138555311210682),(777,1711436585126035516),(778,37783433323425291303231529),(779,1711436585126035509),(781,14020088513050473963612),(806,1751936540138848260),(807,1878051627853299732),(808,1769950938648330244),(809,37783433377473434231472176),(810,1787965337157812228),(811,1751958533056086060),(812,1823994134176776196),(813,3318039),(814,1842008532686258180),(815,115460868882579),(816,176480005619772),(817,188574432215095),(818,4612194980716792684580),(819,163282174902280),(820,14352044320389790793794),(821,1445717610041311280),(822,563003285574426694),(825,3350793),(829,3481873),(830,3547409),(832,3726656681889508229128),(834,3252503),(835,122406174453919455710953476),(836,1153060608666992819),(837,3350807),(839,1535760461839237140),(840,3350811),(845,3318049),(846,2096693379371758614168947812032346381057256872556330557461),(847,3456759802112509794809503356636015011421011972),(849,3350821),(851,123708816703633),(853,1841997539046645766),(856,2548009),(857,3481897),(859,3547433),(860,14499618272979467206722),(861,14794766178158820032578),(862,1783483730447679532),(863,1819512527466643500),(864,14765711573),(865,14942340130748496445506),(867,30527590802285351592599560),(868,1896066026362781716),(871,3547445),(872,1310729),(874,3137847),(877,3547447),(878,26643038307),(879,136904768684215),(880,80273342496875),(886,3547457),(887,3187055),(889,3252551),(890,3318087),(894,3023177),(895,11474383776134128279590),(896,3514697),(898,27381235811),(899,138554573168781),(900,12950091770787864870978),(901,1878068121400131634),(902,136901480038463),(903,1945622115810689074),(904,3219821),(906,122058542669966),(907,120960776314949),(909,3984951634066867372068),(911,114358941237381),(913,1135011022027194523),(915,999887088877985934),(917,756685010740740136),(918,307041169819187842248950251586),(920,1441184868859117585),(921,1026900988382969956),(926,3514721),(927,15790975944126590918748),(929,954843394345042004),(930,1134987379439861884),(931,1080944183911415920),(932,963850593599782998),(934,15385071001765033975876),(935,3449189),(936,3481957),(940,819735405523927094),(944,126453636186244),(946,56826768724532770936308109986098200580),(947,1008886589873487968),(952,3481969),(953,127006345191596),(956,1860053722890649650),(957,15385039458423552778281),(958,51177427936563469212387987540404125700),(959,6247244621162532862840330308976646),(960,1026920232789541001),(961,136354073264332),(962,8855504633851362640032),(963,563012082606710825),(964,8560329705973257527462),(966,68010194893611054185111712),(967,8560329705973257527465),(972,3137877),(973,1544768760739938326),(980,131406002446470),(984,127005875388585),(990,210560637960240),(994,16577372324),(999,14497128581),(1006,1531279404348096532),(1010,14496702600),(1012,9187550532977523703905),(1014,136903627808861),(1016,1121523864859746468),(1018,1387177408666705956),(1019,1040432131183337631),(1021,9445872495206566863053),(1023,2292182188181463838263381710028846),(1025,139102718189781),(1027,9224493560170953719986),(1029,1720443784515035223),(1030,136905372786901),(1032,77380587633869427754893516),(1033,1085494515534733448),(1035,1878069770868924493),(1037,972895730301067430),(1042,77380587588826834210062549),(1049,1531292599561445461),(1055,1657393389933207569),(1062,1643872141999194156),(1066,1062977070777794597),(1067,119998505593084561080893444),(1074,262463237744567271133242507268),(1078,563003283426680870),(1079,8117540287060575830148),(1081,3468379745758382317590),(1083,14094443002827449352254),(1085,7047444454062500708488),(1087,37783101282034712773468192),(1088,1711436586065731629),(1089,1139547611433148647),(1090,8412706192895818137760),(1092,262468981064678267941168398340),(1094,136349240836228),(1096,1477242806694608904),(1102,1333121018059104264),(1110,13134536697925339521029),(1117,25636487227),(1123,67798091991571342324599619614803509296),(1128,17613609726801645310645872814238875652),(1133,1657386792527863849),(1135,1396207697866973206),(1137,1657386792527724585),(1141,1139548160517644476),(1142,12148121733),(1143,135252682399925),(1144,1139503068325773352),(1145,210015110283326),(1146,1540282755446382614),(1147,114860497212369227316109380),(1148,210013029818430),(1149,3416421),(1150,3383639),(1151,2810185),(1152,3383607),(1153,3416445),(1154,37782916796576829731733536),(1155,71335183677961894102401192),(1156,4612172460519766794272),(1157,37783433323428041827393568),(1158,1071984270166614182),(1159,1121522765549723795),(1160,1121528813937500375),(1161,1589822349669490710),(1162,1441214007326769193),(1163,136348636864561),(1164,1715922041267961924),(1165,8276094662233603991441755060322336),(1166,138003475005653),(1167,1013431974701031566),(1168,105015374364819),(1169,1531274456680013844),(1170,3383679),(1171,3137917),(1172,846764701547389068),(1173,37783433377478385121067088),(1174,8744567407048492089396),(1175,1724940787072729168),(1176,4612194985664729186352),(1177,2810197),(1178,209460992016416),(1179,37782916774054983438467132),(1180,37782916814591228576940092),(1181,194072191680574),(1182,12617996332616565317651),(1183,16644841633),(1184,176479804309566),(1185,2548021),(1186,13135613059886018633764),(1187,227057339318366),(1188,3416405),(1189,2892117),(1190,3579082729299630407712),(1191,2892097),(1192,1445708813008764960),(1193,169878707732528),(1194,307042076661112988414421516332),(1195,210015110414430),(1196,3449173),(1197,25692699239112873404039188),(1198,14094852763866106617878),(1199,118761685950660),(1200,1535780805421957152),(1201,210015110414398),(1202,3579091732649117876256),(1203,210014908956727),(1204,210015110283319),(1205,1139547610023633106),(1206,495447640218402848),(1207,549499631839871008),(1208,14496817288),(1209,243207025671061508),(1210,2629943),(1211,3137893),(1212,104464276209806),(1213,16577429685),(1214,122056462254222),(1215,3137905),(1216,9445872508951536042172),(1217,262470492037476332793191841836),(1218,1657386792661942313),(1219,12617949331),(1220,3579082725450399875080),(1221,1153060609606779061),(1222,12986944723789992796192),(1223,118759336509492),(1224,11275608104),(1225,139100368937014),(1226,139102718173394),(1227,2031777),(1228,12617965749),(1229,105015844151461),(1230,3416373),(1231,1153060609002676412),(1232,140754468692149),(1233,25692699239113973116993556),(1234,2924885),(1235,30528992889958886600376340),(1236,118761551708365),(1237,6752296555481828442271),(1238,16980041909),(1239,3137857),(1240,3514709),(1241,1319008),(1242,127554691555464),(1243,15101264008),(1244,1013428677844189343),(1245,210013231210558),(1246,14161469606),(1247,210013029646387),(1248,1153060609606516829),(1249,15384967400829514850324),(1250,131957436039345),(1251,4169459608299785142320),(1252,4612194985665198800944),(1253,9335178522162772680864),(1254,1950085029682249736),(1255,1126021967399051411),(1256,126045754128802428943106068),(1257,14094852755069543628822),(1258,118209782366374),(1259,14429741110),(1260,270246217567748128),(1261,1603336999258464292),(1262,563000534983172128),(1263,270246217769025556),(1264,208915598639164),(1265,14496825353),(1266,136904768676053),(1267,8892344073304956797065),(1268,51180065060858213260039120084116324393),(1269,4612235516961863745596),(1270,123314344747336099095494722),(1271,1477242804882448401),(1272,1333157302144147464),(1273,170427993702438),(1274,2213857015965065461796),(1275,34155880916661281571020838),(1276,2287612460464636952584),(1277,1107986125795115167),(1278,1008928926440472731),(1279,67707742001203571661725838),(1280,1540284404713799750),(1281,1139547611433148648),(1282,1387154318989631508),(1283,277332120402534598015944507438),(1284,3449175),(1285,3137879),(1286,3449161),(1287,2892105),(1288,3579091732649788833800),(1289,4501428926438655279142),(1290,126037453485803870320500804),(1291,4612100396326377136148),(1292,76171182117838041390874820),(1293,76171182140357687318487176),(1294,3449129),(1295,62870636662092569238446216),(1296,1153058410315129045),(1297,37783433354953239219011661),(1298,210564866080828),(1299,1589839396126556220),(1300,37783433305410893599178784),(1301,1387141674270367780),(1302,1603349094557589540),(1303,12282405028),(1304,136905372786913),(1305,1139547611433148585),(1306,139102919516319),(1307,9224371956933029675167),(1308,9335097462319832735908),(1309,1396149973036736550),(1310,2695489),(1311,13134536697924198768681),(1312,1121527164602982497),(1313,8191174119527472685198),(1314,1121523316177813670),(1315,3121495),(1316,3514711),(1317,28412966863738020437475350),(1318,1400671166997872710),(1319,10920927384338698674214),(1320,9187334333253415149730),(1321,136903493566660),(1322,1711436585461653596),(1323,170427993727014),(1324,37783433377473435774976036),(1325,13134568224770857803817),(1326,194067963543584),(1327,8855464076159572877366),(1328,1540282755446382662),(1329,2287666510258040471572),(1330,37783433305411993916112928),(1331,1153060608197435573),(1332,1108004270018969747),(1333,972895730301067411),(1334,8302034751047790600351),(1335,14020088513050473570349),(1336,2695465),(1337,1153060609606910165),(1338,12987016787982039646225),(1339,140754200363239),(1340,1531279404817883218),(1341,1531279404817883187),(1342,1328620168083259436),(1343,1333157302144147492),(1344,563000536660877332),(1345,633901471333153050184327233708),(1346,262470492037476332793527459884),(1347,999903583431557279),(1348,117658348167263),(1349,1026919676791791668),(1350,131957435981998),(1351,990895283725705376),(1352,1026920776303419446),(1353,15385147574503101579341),(1354,222108462866476),(1355,188570942341128),(1356,1153060608130326709),(1357,508966136084504593),(1358,71939646596761015184359593),(1359,1477242806694625288),(1360,123314603042287727034376258),(1361,5132043909859618731993148339519633),(1362,16980304085),(1363,1603349094557589572),(1364,14610298737421724516418),(1365,103915996954786),(1366,15385147558010427047996),(1367,3023201),(1368,34156139337732942207516704),(1369,1477236208819634246),(1370,138001327235236),(1371,9445872497403912167588),(1372,1387207095547764756),(1373,10920981453922841731110),(1374,228706606628919),(1375,11843318661459562856465),(1376,12148162733),(1377,3481929),(1378,1481731012152557588),(1379,9335097462319832473764),(1380,12544222866021097775172),(1381,1540284404713824326),(1382,1589824000614875206),(1383,26297162157928486757777430),(1384,1855545176266244144),(1385,1032513327947685111154065711186),(1386,118758464290951),(1387,972877037261029509),(1388,117661570228358),(1389,115456917283212510005674028),(1390,1535786853340037188),(1391,118761551708253),(1392,107603843818181807804555332),(1393,102767107193236858792738836),(1394,77380144799411771631329440),(1395,10920927384338228887560),(1396,1108004270019067999),(1397,117661570228391),(1398,990895282853240979),(1399,7674638263316085088398),(1400,1711436584052031539),(1401,29319919505397767626555414),(1402,72845455256526777146785932),(1403,9445746396066469306528),(1404,15385147574503235821645),(1405,963862685744357416),(1406,12138412493203059294216),(1407,115460667596947),(1408,115461003141267),(1409,117110270582931),(1410,136905708339413),(1411,9076870067985174544455),(1412,594278926303732231058777817224),(1413,1445708812874547232),(1414,9076838540031285583911),(1415,1855538577518755910),(1416,936845489248256136),(1417,1769617),(1418,70428452361209934345855154),(1419,609136625549358436973200851078),(1420,136904768807127),(1421,210013365452862),(1422,1121531562649493720),(1423,136904701681880),(1424,8892371075658985758865),(1425,841876607301413200737071677508),(1426,9076838520244908998831),(1427,1153060609606820028),(1428,12148162621),(1429,76472675441738631538278559),(1430,9445872513900143747260),(1431,126458200227923),(1432,9076843046387410083975),(1433,1873620046371766342),(1434,37783433377477284535599152),(1435,124807187701924),(1436,1477242804748034056),(1437,15235195044),(1438,77379997225458082443272352),(1439,4612194984565083340848),(1440,1477224662806372369),(1441,8191210148874247463057),(1442,125906229543045),(1443,135252212621487),(1444,127006345191605),(1445,3136315826187538694152),(1446,131951059410985),(1447,999899734335553695),(1448,77380587588826833874288800),(1449,72846082459336082153635976),(1450,990895283188793477),(1451,1080961229026295973),(1452,135252212621474),(1453,9298239956233342033961),(1454,490277454196684836151487430791),(1455,1139534415280120018),(1456,9076870068535266418886),(1457,9076838540037124833391),(1458,972894631594369157),(1459,93096364764195250093072404),(1460,1130533264211607716),(1461,1135032458745126981),(1462,125355601207437),(1463,136901949841589),(1464,14430150852),(1465,136901949841586),(1466,1441214007192395808),(1467,202317723689008),(1468,9445854490153905987752),(1469,118209446625427),(1470,118209647952019),(1471,118209647992979),(1472,462801633332184016474644802299873380966406),(1473,1139547611097129129),(1474,4612122919274463871008),(1475,436899197338763296),(1476,1396163717401862163),(1477,1531277205727518788),(1478,1585320401255964704),(1479,1080994217999442092),(1480,4612194980715181514760),(1481,1117015317564457119),(1482,1720545485649223727),(1483,4259921469269469317458582917785848017274126380),(1484,1657454962584436816),(1485,1026940575633997924),(1486,999908531435200647),(1487,208924121587772),(1488,1711436585461653564),(1489,1026929026667749508),(1490,8412706206641659805856),(1491,92919941079200),(1492,972895730905170079),(1493,208915598639163),(1494,1441212910029635616),(1495,1117014218254229710),(1496,210014908588079),(1497,584377824689863841435209760933),(1498,210013029539887),(1499,307042983687519092713074475052),(1500,13134568224769045602309),(1501,26296571794562482562048004),(1502,195720251220004),(1503,1187976),(1504,1139548160517742780),(1505,25636462686),(1506,210013029621815),(1507,7748142940296344128765738736795692),(1508,881490688558824548731148017732),(1509,238052656504864),(1510,114861087508179586625601596),(1511,108312969494662),(1512,1333088032240345093),(1513,9445818456959444689056),(1514,210019539697758),(1515,118761684983879),(1516,1783487032539594798),(1517,195720251220036),(1518,210014103388219),(1519,72845418376549429549342860),(1520,2271899778577775274351287710793772),(1521,1837530228068040750),(1522,1819512527466668073),(1523,74357830281905344559374511),(1524,981902380337037398),(1525,3579091739247529984008),(1526,3579091732649654616072),(1527,549490835746947104),(1528,1531274456948449348),(1529,139104865722574),(1530,9335115471767049961634),(1531,1477236207812411397),(1532,1607807609510068232),(1533,1139548711078707404),(1534,1715930838434857028),(1535,1657386790648406055),(1536,42540427923886377474907663916414238882),(1537,210019539468371),(1538,7674638256168252850309),(1539,1026939476592181380),(1540,61147003104704680988997221355635703874),(1541,8892262976071775912072),(1542,9445872508951535780027),(1543,11342708871),(1544,107606942186586264648056868),(1545,4612122919274463854624),(1546,8412697201091874013390),(1547,14942340134597927993410),(1548,14610298741271156064322),(1549,1878047779361161236),(1550,136903963369685),(1551,3579091726050168807432),(1552,12617949347),(1553,126037194979185259254030404),(1554,126035128889805808591347780),(1555,1878060425020194884),(1556,1080983771162443888),(1557,270246217769156630),(1558,609136625549358428175966994566),(1559,29319919527918515347783700),(1560,71335183677961894706446504),(1561,4612181467719021535264),(1562,990904630581133457),(1563,9298280544712867446997),(1564,99517749117090),(1565,4612194980717128228900),(1566,1603350193599430733),(1567,126457663250599),(1568,202317723713553),(1569,130307430326404),(1570,99143944872889204607582214),(1571,1607835650211070020),(1572,136904768684247),(1573,1117012568382750917),(1574,1711436586065690677),(1575,17181909207),(1576,1585320401456857105),(1577,1724945734069534770),(1578,1139547611433017560),(1579,9335178533710866424028),(1580,139104932864183),(1581,1139534415280120004),(1582,9445872513900143747292),(1583,1914091971422060592),(1584,1040457421293019305),(1585,93702007797182400056147986),(1586,8892375604549394137252),(1587,945860547475350514149565907006),(1588,29319919527919614859411478),(1589,1108004267871322247),(1590,118757994406021),(1591,1139547611433148632),(1592,999917878961578119),(1593,4169450602750602903569),(1594,484580867991042345405566264820243863289892),(1595,34156213124709237045723168),(1596,14496702597),(1597,1049447026616762533),(1598,1026920232789540996),(1599,562165247648998981496703378317034425663532),(1600,8892375604550803300525),(1601,140754200436967),(1602,210014103625815),(1603,1121496924476006559),(1604,1062977070912282788),(1605,1139547611433148645),(1606,10738606213),(1607,1062977070912282820),(1608,1121526065091354820),(1609,1121523316177797229),(1610,3691814546196360548097185681571974),(1611,9187519006128649724039),(1612,140754200355045),(1613,262472003526792244406432153644),(1614,226504764604424),(1615,32644723813297375276466196),(1616,209461126332464),(1617,9224480049372071608498),(1618,1387141674270367764),(1619,170427993702422),(1620,15101264031),(1621,233650919079944),(1622,1878051627853299780),(1623,86871083065377),(1624,8117526774614171492486),(1625,1544788004340949014),(1626,135252212498579),(1627,70126147164355531113824388),(1628,170427993726998),(1629,1153045214564942040),(1630,1121523316177100897),(1631,1387177408264028196),(1632,9445746397716005191839),(1633,1441205211233591313),(1634,25692699239116721896177684),(1635,123709823819986),(1636,1139547611097399511),(1637,76473450434700800018350225),(1638,8191286718315256610975),(1639,125906699329705),(1640,1843416),(1641,141302277578865),(1642,2040033),(1643,75264709041990660989051047),(1644,1108007568822436055),(1645,15385147560759206117436),(1646,1481737609557983302),(1647,15385134050509878386741),(1648,3579082718850914066440),(1649,1040450275608510662),(1650,9335174030110970544343),(1651,14564368470),(1652,1153058409979633880),(1653,136904835407972),(1654,8301967182757513920671),(1655,1950091627557437460),(1656,1153058409308528856),(1657,1117015867253227680),(1658,1013428677710028996),(1659,1153045214430691536),(1660,136905775038518),(1661,120960776315027),(1662,990910677895086213),(1663,238048294338592),(1664,76473118411324070242320516),(1665,136904701567145),(1666,484580037223544979833145699940831188074540),(1667,175936356466736),(1668,1040457421158686884),(1669,136903760986196),(1670,1135039063399170237),(1671,140754200477909),(1672,9224385468831423414426),(1673,1121528263174127700),(1674,19948973304261589440970756),(1675,262463237744553761983627837444),(1676,139104932864215),(1677,136904835407984),(1678,1153060609606721597),(1679,14161453220),(1680,9076870068535266042022),(1681,8855477612800871088297),(1682,1134986279256858705),(1683,1585355586030764112),(1684,2150158272886700134584118252052486),(1685,1540278906819895303),(1686,51177306242105847302383458256748167174),(1687,140754200363233),(1688,118758598508689),(1689,1117015863628324949),(1690,1585329197751697495),(1691,140754200363191),(1692,136353938743312),(1693,1720435536634175550),(1694,4169459609949992108080),(1695,1657386792662081584),(1696,29319808824936074953621524),(1697,1720435537305329726),(1698,1008926177124515936),(1699,262470492037476332790507159556),(1700,7768425352015874300990411751727170),(1701,14905446627756126642217),(1702,1477234009930588228),(1703,11363649242107862130708),(1704,20771398479259925572409333558976823340),(1705,1153060608667254963),(1706,999917878961766535),(1707,107598382897322867665838101),(1708,247617931981227830882779701269),(1709,2435204417556077133828),(1710,119687567288493311217205314),(1711,262470492295739758674184388614),(1712,37783101282034714451288105),(1713,71335072983978957992132740),(1714,9076870067985173766183),(1715,13134536681430517702697),(1716,1153060608667295932),(1717,1843415),(1718,9076870067985174806567),(1719,1071983720276615337),(1720,1720443783642538046),(1721,117661570228361),(1722,10920927384338698674184),(1723,15975335260535115816968),(1724,1333153453853450276),(1725,9076870068535266394247),(1726,1711436585126027349),(1727,609138438938087858917432672390),(1728,20771479616327491572077834781940203566),(1729,11342708869),(1730,3136189716049103593478),(1731,11806154924345126027285),(1732,67294642003055619153375597895260454950),(1733,139104798572757),(1734,1333156202632519688),(1735,119989097627488584571437060),(1736,15385431333716292763733),(1737,119989023840511190087385094),(1738,17614319630945720442027993338986151940),(1739,17614319690372888063741565640026431525),(1740,32038969473756369778688004),(1741,14094852772111974023247),(1742,1567320846489067599),(1743,1531279404482338836),(1744,1711436586065633325),(1745,562164084189114598562163914559529102254086),(1746,89471357580214822426968070),(1747,103374078441400680801665031),(1748,115461750888668854173417566),(1749,1711436585125773371),(1750,13577884562641187070032),(1751,210014909087799),(1752,2150158273491163044394182490865668),(1753,208915598762037),(1754,102765335950021412113514516),(1755,27716837470),(1756,1387164214124453908),(1757,14905446623357811671084),(1758,208915598770235),(1759,262470492369558261266127536146),(1760,2150175606465360032561454028734468),(1761,1720513058647195742),(1762,1333091880732368901),(1763,227056332455986),(1764,118485651037942217458122758),(1765,1387137825308483604),(1766,10920792285145970581542),(1767,15053097165180512075842),(1768,1010274528383776625181474701374),(1769,243207025469734916),(1770,234199826416320516),(1771,421967748591690496340153399992239440052228),(1772,7305658338148032249991),(1773,119688268305299409180672066),(1774,17614096576439003012277370320161398790),(1775,11806186453391546572823),(1776,633901773527669415401592455280),(1777,139103052849248),(1778,3689794707390111727620),(1779,1085497268072390852),(1780,76473302878739515617616004),(1781,981897982156111924),(1782,14905446627756328017964),(1783,1135026966690889852),(1784,126458468614348),(1785,1085493419445690537),(1786,1482915),(1787,981897982156013608),(1788,882795696649994373),(1789,114859316620739711664037924),(1790,1657386792057962541),(1791,1819512527668027438),(1792,79793273279424556467011588),(1793,1318928),(1794,9445872506202152616098),(1795,1117015867253227679),(1796,13134644792563807584292),(1797,1040457421158785193),(1798,53199193144132843315757192),(1799,1085469776657326242),(1800,76472675441733133845913745),(1801,860288145685758111),(1802,6936816843473529828917215964094485),(1803,8191345249716242997395),(1804,13578100737072702423073),(1805,17614319690375003757757909580850020358),(1806,1044962120432017577),(1807,1324119316026941446),(1808,1720442135448633391),(1809,999920074294026387)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695792,get4 s2695792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x389625384ad1bd5 0xbb2713c9b30191 0x29bc54a86350b1a 0x38a62fb82b70c1e) (w 0x38ae32083d109b9 0x2a1e7098a870391 0x164a5d8cbb105d9 0xb0c4e54e2d8af2)) (q (w 0x175c14982e11c26 0x19546ed49cb8b9e 0x102420280b70172 0x2dc05c8d169c5f) (w 0x4e43d888089c63 0x38d62928e1c9c67 0x38de51d8e1f0c71 0xc3c6af865d0261))) (q (q (w 0x387c31d41318622 0x28bc3f54e1f9476 0x384c4774e39826a 0x2aac139815112f6) (w 0x2c5c28b4e3b969e 0x2a342894b178a4e 0x1f2c2f08b589c7b 0x165a71fce390fc2)) (q (w 0x46c71d4e41955e 0x23bc55581049c77 0x26ac5554105968e 0x1214082897b1582) (w 0x38ec25684a70f06 0x91c71c8e3f0236 0x23345b584f4820b 0x38ee4cb8cf29357)))) (q (q (q (w 0x41620d8401020a 0x9b471c8b471555 0x41608285e1048e 0x2c9a71cc117181d) (w 0x35cc0d64b278c7e 0xeb40e482311c7f 0x24343c7820b151a 0x9342eb82890a4e)) (q (w 0x21243c7c5e1051e 0x41442887eb0836 0x390c0be88489c87 0x149c53b4105820a) (w 0x18cc65e88489c87 0x391e2a089e09c8b 0x2354724c5810a25 0x9bc55581a3033a))) (q (q (w 0x2d42e585d504da 0x2234472824b01b2 0x1f0402a80691722 0x206460784890192) (w 0x392e23a87829723 0x1f8408d830f1721 0x1f8420d84011c0e 0x4ae089812a9723)) (q (w 0x1e0a726c22b035d 0x12b47154e4f895a 0x121c08f856e9c57 0x25822b7c8bf11d2) (w 0x381a4b0ca790792 0x394625c841b0802 0x394e24d8cb311e9 0x15be3f08e510add))))) (q (q (q (q (w 0x15e414286ab13d9 0xa1631c89bf0aee 0x22322b7cb910add 0x1aae60780c900d2) (w 0x22fc3f0811f033e 0x12e471d4b919196 0x15bc20d84011722 0xe6c1958c9c8adf)) (q (w 0x327616482729723 0x140a71dc64118b9 0x722728c55f0a56 0x7fc0864e558ad6) (w 0x396656381c89caf 0x396272dc3830645 0x7f4164826b166e 0x1842135c1ab035e))) (q (q (w 0x190c2f945418a82 0x15ba72cc52f166f 0x155c6a84e5d99aa 0x24e40f685f90bf6) (w 0x9cc1568aab0a82 0x297c553861a8bf7 0x2b6a49cc4e910ce 0x13dc2dc85570936)) (q (w 0x142fd813d09ea 0x1bec6a6879d0fde 0x1e5449c85891846 0x29e438c87511362) (w 0x2174082846907d2 0x13a4082886b1522 0x14bc72645fb9cba 0x303c6c187669273)))) (q (q (q (w 0xfa42a084691366 0x9bc1258273055a 0x249e493896894bf 0x22da52fc5f714bd) (w 0x6742e585d51c92 0x261c064865f1556 0x1f54607876701b2 0x9da0cec1571366)) (q (w 0x67445e427788d2 0x32415681a314b2 0x26cc6078767130e 0x55c09e85f704ee) (w 0x37d42fd8e5d14be 0x1a40318744833b 0x17b429388d68347 0x92c0d189390c92))) (q (q (w 0x9cc1378aab0b9a 0x45c5d3465f903a 0x138c19487e30a2e 0x23ec50484f51402) (w 0x17744b3879d0f3e 0x14bc09e849b07d2 0x45c5d383e49273 0x18e43f183290aea)) (q (w 0x1d2c47e89251402 0x24e42dc89ab05ae 0x13a45b583e90a5e 0x29da49cc13d0936) (w 0x235c49c85270c92 0x9b232fc8c10cbe 0x24e655581c90492 0x39742fd819d0cbd)))))) (q (q (q (q (q (w 0x152449b419d8ade 0x14142818469060e 0x335459d82ad10ba 0x217c2968159199e) (w 0x7742f645fb87d2 0x9bc3b385cd00d2 0x5640cf8c0f1676 0x9dc45a89b30a5a)) (q (w 0x140c1c2857083bb 0x33540ee465f8a0a 0x6742b781050bf6 0xaf615e850283bb) (w 0x7f42fdcaab04e5 0x67c0d181af0356 0x2074466852d02b2 0x6762b7819d03ba))) (q (q (w 0x31520d1c6551ab9 0x12dc26b41dd8886 0xd6c1af837f09c2 0x1dda25bc8110c4a) (w 0x18c0d644d78dda 0x175c2898b170402 0xb2449c826d02f2 0x106c4308527126f)) (q (w 0x297e4b887d89357 0x269657089a51645 0x23ec63f854f09ed 0x2e1c39b873508ce) (w 0x1eec0898a7512c2 0x297c2f481ad0452 0x141f4849b05ae 0x26940bb8063061e)))) (q (q (q (w 0x24e4136824b0ec2 0xfa445b88d30592 0x55c0a8813d026a 0x6742b78105061e) (w 0x258662384f49273 0x26ac51981dd1271 0x67464e813502a2 0x24da49cc1050ade)) (q (w 0x24de2938151026a 0x29e24d5c2010359 0x1db46fe4a919296 0x2a9e3a588fb18fe) (w 0x29e44a5c94b1a69 0x106c49b893895c3 0x24e62b7819d193a 0x24e4591c2c912f5))) (q (q (w 0x24dc4614939833a 0x2b3469a49378836 0x24e45918936959b 0x24de0ce856f193a) (w 0x9cc59d86210a05 0x5644da826a9273 0x26d651c832284d7 0x1a403183051a01)) (q (w 0x14b40ac819f04d6 0x6742b78401126e 0x5e411481a6833b 0x9ae2ee83e0833f) (w 0x17fc1218c5317b9 0x9240a881c887c3 0x2aac2b7c26d04e6 0x2e9e54a8c7e926f))))) (q (q (q (q (w 0x21125eec5511b01 0x9dc4288c2399aa 0x311e0ce81051076 0x314e23a84850039) (w 0x311e0ce8c4710a5 0x1012680cb1f1091 0x16e439f4add95ba 0x152c2028add1362)) (q (w 0x135e26b82f08e7f 0x311c31f8e431091 0xa126a8c19d10a2 0xf2416b8ab3065a) (w 0x21242ee8a33109e 0x252456187a314f2 0x1c843928a490db6 0x62c1f488f50e52))) (q (q (w 0x311c082883b000a 0x211424d884710a2 0x1eb2142c19d1aa2 0x8c2448bed0226) (w 0x52c2dc8c749b03 0x31fc4b381b50362 0x36045718713124a 0x2fc54589ed0cba)) (q (w 0x2a9c14287cb0182 0xb5c24d83c908c2 0x20ec6a8884508ce 0x414002819d108e) (w 0x1be46a6414b87d2 0x52c57042858736 0x1774519884f050a 0x214462383e91092)))) (q (q (q (w 0x2a2c4238d51108a 0x56c72d414b833a 0x322c2e48e510a02 0x1824427892d0742) (w 0x3022496c52d09d2 0x119c2308a410aea 0x1dc439a8d351092 0x13a4428872511fa)) (q (w 0x1eb2553c2850792 0x290c69e811d044e 0x16141d883b505ae 0x29043e581790aea) (w 0x2b2c1948849148a 0x214449685891076 0x2e62604c49b0802 0x21245208c910aea))) (q (q (w 0x1c945538771060e 0xf2430480051812 0x52c2008851125a 0x35444228c47020a) (w 0x2f242024105833a 0x67606e87828297 0xfa453c89331a55 0x34ac1968a96925b)) (q (w 0x2a5e1918a189267 0x3302553c3090e59 0x110c72c4b99890e 0x5643e285ec9793) (w 0x26c453c4c098a5a 0x31d62428e4a988f 0x392256ec30f15b9 0x7a47244cc18406))))))) (q (q (q (q (q (q (w 0x120c6f541e98392 0x34ac7174d5188e6 0x1b6425089491492 0xb5c13f88730da6) (w 0x383c71f4d81847a 0x38d4126890d075a 0x268a6f5c17d0f62 0xd6432a8003029a)) (q (w 0x37f6232846d1bb6 0xcac4b48a0b14c1 0x3046fe8a0b8942 0xfa46c04dfd817e) (w 0xc3c1f48dfc9b03 0x2ec616c8bb09bfb 0x99c6dc814d0efa 0x1b943ce871d0d9e))) (q (q (w 0x38b23bec4091386 0x5f43c74db98432 0x269c12b87129c5b 0x163462642578812) (w 0x206470b86aa8b1b 0x49426884c90d57 0x1c2a268c7e11952 0xc24250849f09ca)) (q (w 0x9fc6c088730da6 0xb5c2fb823d07d2 0x1bb436781cc89cb 0x27842328d5e9b03) (w 0x360438e87971c5e 0x139406080bf1416 0x8f415b83e905ae 0x38d6274818b1c5f)))) (q (q (q (w 0x1784273817d162d 0x29467098a509c7f 0x2352725ccd509a1 0x392c3234e4d82fa) (w 0x278452388f49cb3 0x9dc723885e948f 0x396e23482b707d2 0x291e234849b148d)) (q (w 0x106c4008e2d116d 0x397e15b8a471cbb 0x1143c88d850d91 0xadc1f4866d13c2) (w 0x397c72e86c988d2 0x183a72fc10504ea 0x240c385825f09da 0x37f42a04e61933a))) (q (q (w 0x3984369827f1bfb 0x22d411e85f705ae 0x3a415b83e910ba 0x278449386c89cc7) (w 0x249e15b849b148e 0x397c7318469020a 0x397e72c8e4b020a 0x291a639c11318e5)) (q (w 0x9d4364c2b70d92 0x106c71688d69ccb 0x396472f8e67903a 0xcac0898a109cd3) (w 0x27b469287c300aa 0x41400184890192 0x37445654e6b911e 0x5343d188fd0cba))))) (q (q (q (q (w 0x10244d189b10e26 0x223c1f484671cd6 0x30405f82d70936 0xc3c08281171ca6) (w 0x7dc1e08bc69cdb 0x18e44dd8d4d0982 0x2b0c39b89f30292 0x252436d86cf124a)) (q (w 0x29e438e87130e32 0x223c1f4830f1cda 0xb5c24d8105047a 0x233472588c10fc6) (w 0x397e72f8e6910d6 0xcb4499803f159d 0x2e40d18e6a9cd3 0x68e233888f020a))) (q (q (w 0x39ae7258e5d1cb1 0x39aa736c1171b05 0x412732c1051cca 0x397c725885d1c6a) (w 0x1e9271ace65000a 0xb5c0ae80431b02 0x2dc11e886d1ca6 0x1b2423482b7142e)) (q (w 0x13a4002818b1cd7 0x397c7328e35020a 0x399672c8e671c6b 0x3240d180551265) (w 0x41408b80b70806 0xc1c60d41a387d2 0x167431c8c910f3a 0xfa4473849b05ae)))) (q (q (q (w 0x1e7260dca410aea 0x68c733c307195a 0xb5c60d8c910c72 0x19242c4859d0936) (w 0x397c1f48a410aea 0x399443587e31cb2 0x235c71a8e4b1182 0x15dc4c141a39c6a)) (q (w 0x11b423289829837 0x1cfe187873e9c6b 0x1f62426c84d0ab1 0xc1c6494e4b9c5a) (w 0xd140208b809927 0x235272cc2851122 0x18c446824f0f62 0x4946c1cd830192))) (q (q (w 0x39843694e5f917e 0xadc1f484e504fe 0x139616b823d0bee 0xadc1f48dfd1c5d) (w 0x397c43484e50bee 0x414474888b0316 0x37f61e8878289cb 0x206410484dd01ba)) (q (w 0x249a5e9c12517a6 0x41447484e508d2 0x249e2968d3689cb 0x3ca730ccd509c9) (w 0x1b2445b4e6581ba 0x68c13a8e43020a 0x412364ce6109ca 0x412731c4e91cc6)))))) (q (q (q (q (q (w 0x396e73184e91cb6 0x140c58e2f10b9 0x398e29685ec9c5f 0x140c58e6b1c5d) (w 0x1b247308e5b020a 0x68c72188d68d93 0x1cfa0d1c6c909ca 0x4dc0d344e588d2)) (q (w 0x177458b46c9826a 0x386670c82f0962f 0x193410c85790d26 0x295c5c48d2b1a2a) (w 0x1bb436d88fd0ee2 0x53438e87130e32 0xc3c1f489a30812 0x134445f4e2f85ae))) (q (q (w 0x1540898c1e9cb7 0x1f8408b80d11a72 0x2b144484c1f8936 0x11141878c1e958b) (w 0x106c2008e5b0972 0x348c10582889a73 0x348e46a817d1ade 0x2b0c34f80250695)) (q (w 0x1c6415a82af0db6 0x268c2048cc50e3a 0x1a9471b4e5b847a 0x194448089251cc3) (w 0x268c13183110d8a 0x323a735c2d7047a 0x2354183855f0a56 0x111445f8c1f0c96)))) (q (q (q (w 0x34e40d188cb09a2 0xbc2268c4010836 0xbb260fc113044e 0xf0c1ac466b8cd6) (w 0x15e470c4c8f8006 0x345437687710432 0x259c50987a50f42 0x34e632a869705ae)) (q (w 0x3866369879d1c6d 0xd5c1b7862f0b21 0xd6420282b50e16 0x36fc0e68d590ebe) (w 0x1b8c69584230006 0x1b6448087711492 0x62c1f4827f0dae 0xb5c11e81a30c12))) (q (q (w 0x25244ce849f0942 0x16420e6c105016e 0xdbc31783450dfa 0xd64202870b06ee) (w 0x10740018d5f0e0a 0x8f41f481cd0182 0x2dc4a4849f0942 0x2a9c20341cd820a)) (q (w 0x25240e6862f8812 0x12840d1860907d2 0x323c72d41cd893e 0x34ac20e8d5f068a) (w 0x1bec390827f1712 0x128424f81cd0da6 0xb5c082823d07d2 0x1e843b88bfe839b))))) (q (q (q (q (w 0xb5c52b8e371a2a 0x166237ec6510d4a 0x2b0c3b8834f1c02 0xddc1b786fd0dae) (w 0x8f40988359080a 0x193433780031292 0x293437e470b8172 0xfa438583bd0656)) (q (w 0x21cc05f80c10316 0x386408280b905ae 0x194469c86a50bfa 0x41411e818b0172) (w 0xb5c43980bf0182 0x24943288e608e17 0x1c74389814d0db6 0x1312526c4091346))) (q (q (w 0x1cd413f826105d2 0x1ca447e86db0d9e 0x53a553c23d11ea 0x53e1308263056a) (w 0x38da647c3151c35 0x355c1764d499a92 0x7bc37688fb0ab6 0x34543d2879d0362)) (q (w 0x295c6a484671c6e 0xb5c0d186090316 0x194435280030ebe 0x2dc05c8e530182) (w 0x119c6e84d49820a 0x29243d284051596 0x1b4c36c86db1292 0x1e645c54d5787d2)))) (q (q (q (w 0xb5c6ab8d491376 0x41472980c10006 0x1e6e3cd88f48f33 0xf3c0898951183d) (w 0xb5c1f48a4c92a3 0x293672980bf0182 0xba41cf8d411235 0x1df248dc3e9056a)) (q (w 0x323c2e085bd04ae 0x252431742418482 0x124c35587e084af 0x22fc0d18125090e) (w 0x11cc24187828d57 0xb4416a8d168efb 0x352624d86aa991f 0x1b6c65c8e5f10d1))) (q (q (w 0x352408288f50e52 0x15942d888d49ab3 0x38ac5e984a70f06 0x21a43f0870b11ca) (w 0x134440c888b1b06 0x4940d184871a92 0x175c63345b1917e 0x235416785e50f62)) (q (w 0x107c72683290512 0x102438988fd124a 0x387a5e9c3e9061e 0x1a942a48c9f0b72) (w 0x1b6c49286510c5a 0x1c74389814d055a 0x8f420489a3198a 0x222c243830f05ae)))))))) (q (q (q (q (q (q (q (w 0x21a406080bf117e 0x4140c583e917a6 0x35646a484d10346 0xc4f645b18b62) (w 0x1e66187879897a7 0x1bf2633c4b91a65 0x2a842bb8d3b0daa 0x4140c5846113da)) (q (w 0x2932699c65d05ae 0x265c6334d3b861e 0xb461688dec98cf 0x2fea2d8cc670b61) (w 0x2fee7158e3b07ae 0x352671d85cf1ca1 0x315c6a481550381 0x206469184870abe))) (q (q (w 0x1e6a0e0c8bf10d2 0x383a62bc23d05ae 0x2fec71d85b70c06 0x2fee40c852b0abe) (w 0x1aac0e0888b0e15 0x348e0d185b11196 0x33146a4c2ad01f5 0x14141918307006a)) (q (w 0x139c290813d1472 0xfa420088d51cd6 0x68c465888b0316 0x23946918105047a) (w 0x47c05f80c117f6 0x70445f8c570fc2 0x4142d888cb0d56 0x68c24381a309a2)))) (q (q (q (w 0x106c70341c1917e 0x16c620084d18fc2 0x7220e0cc670381 0xa4c2eb824d1c92) (w 0x1dda355c5e51c26 0x18fc72e4a3999fe 0xd3a5fdc1a30382 0x4cc1b7822700ba)) (q (w 0x1dc41ac866f14f2 0xc32689491586 0x32e473486d30dae 0x68c304818b07d2) (w 0x2dc11e849f0942 0x4140e6830f0172 0xf3422f85c486df 0x1d9c02a87b71c2e))) (q (q (w 0xc3c7368e270912 0xfa44d98c0f039a 0x18f445e88751002 0x2fec42e87d50926) (w 0x319e0e081a30c7e 0x26d267fc8750e15 0x4f445a8d0909ce 0x22dc7358e2f19d6)) (q (w 0x62c1f484011cda 0x30431e88bd10ea 0xb5c3ea8873017e 0x2fec42e8cff0c7e) (w 0x18fc08288bd18ce 0x26d60d181c10c7a 0x38b44694bfb8936 0x319e20d881510ce))))) (q (q (q (q (w 0x1eea53ac11314e9 0x33fe2448e331c5a 0x319a684c1c10836 0x348e0d181c10c7a) (w 0x1e9c6acc06b177d 0x23f439a8a751a12 0x26d45fd88f51a46 0x1f3424487ae8f4f)) (q (w 0x1cd453a87a71a13 0x2fec47a8d2311fa 0xcb41a247a7936a 0x33fc39a8a749a47) (w 0x3614022841f11fa 0x392a67fc3e90836 0x33fc3e3c41b0f8e 0x23f439a8a751a12))) (q (q (w 0xfa46c28045083e 0x70431e8c6719ff 0x4145fd89b50346 0x36fc5084d098f4e) (w 0x44c0558bed1a82 0x3243dd876100aa 0x26d41f484891c72 0x106c7198e2d17f6)) (q (w 0xf240e08e6d022e 0x1f1e0e087c7136a 0xf3c1138e4114e9 0x1f1e07487c69b07) (w 0x2ac6a080451abd 0x44c5c88bed1422 0x303c3d780550eb2 0x2fec1f484890192)))) (q (q (q (w 0x1f3408b83c91cda 0x18f463387c7136a 0x342407481a30382 0x2fec62b47598f4e) (w 0x36fa3d3c1050eb2 0xf2c5f68a11170e 0x3243df80550226 0x2fc0748bfb0912)) (q (w 0x1d643ef811705ae 0x70431e87a7136a 0x4c46ab47af8346 0xf245c886fd0da6) (w 0x174001823d07d2 0x3a405f864d0cde 0x2fec4a887a70182 0x62c3ac82d7136a))) (q (q (w 0x19be3d781050172 0xabc01286db0d3d 0x3314562871d056a 0x39ac11e8409149a) (w 0x2fec05f87af136a 0x1d643d380c10cde 0xfa40c5810501d2 0x34cc32786d28d3f)) (q (w 0x1a7c327c3110dfa 0x26d40c583e90792 0x2fc06080e917f6 0x1ebc08287590f4e) (w 0x27b4260466f8cde 0x2b0c39b865d1a9a 0x2b1438c8949004a 0x3041f484091346)))))) (q (q (q (q (q (w 0x961e48aa7017e 0x390c2f98443116d 0x126c3378d1b0d3f 0x316445b46fd8382) (w 0xf0c396475990c2 0x1be41a2872d880a 0x110c26f47a78e26 0x1f1e72187588f5f)) (q (w 0x268e33781a30382 0x1dd46dc49b58936 0x295c1a28d150e02 0xd6448083c30a9a) (w 0x107418780030f4e 0x26d41b781cd0182 0x68c304818b07d2 0x41407480b9016e))) (q (q (w 0x1bf424f84a10936 0x172c2e680b4839b 0x22f43ea80d91466 0x1a403184430ece) (w 0x7044d98e27019a 0x1c2c3e3436f8346 0x3a433781c10346 0x218237ec36f039a)) (q (w 0x1c2e7218d1b1a6e 0x172424783230a01 0x398c1d0855f1cda 0x230c67588d30fb2) (w 0x1004721870b0f32 0x3a433781a30382 0x2e023ccc6fd039a 0x1c944a48ac31a46)))) (q (q (q (w 0x1f1e18783e90e42 0xa143e38cff11e9 0x218449388c3061e 0x390c0e6810501d2) (w 0x1bf41e481c10cde 0x12243dd49b58f32 0x26d416b89510fb2 0x390c3cc86fd039a)) (q (w 0x221a0e6c1c10cde 0x379237ec0051706 0x33140758311061e 0x1e662498b9881d7) (w 0x1c2e0e0866f0e15 0x39424dac49b1a75 0x390c4618e630b92 0x28cc72188d29467))) (q (q (w 0x2fc4da8e6b027a 0xfa43858e530182 0x73433781050316 0x126c0d181c10dfa) (w 0x72c5d341a386de 0x119c2308a510d86 0x252439b8d350fb2 0xc3c20482850e26)) (q (w 0x202443089271186 0x19bc0e080e91c86 0x68c4d1849b039a 0x33ac34f436f87d2) (w 0x19bc0e0818b1c5e 0x41413a8005039a 0x193a337c36f0346 0x394c01280c1017e))))) (q (q (q (q (w 0xfa4337849b0792 0x4140d181cd0316 0x68e1b78275000a 0x7362c88aaf0989) (w 0x7721b7c1431bad 0x20bc415864f8bba 0x514187895a8cdf 0x22dc64c88b48d3f)) (q (w 0x23f46df8a008dfb 0x331407586c50bfa 0xdba385c3e904c2 0x1c7438986db052e) (w 0x357c3ce89ba852f 0xdbe4f684050262 0x98c0a18de5052d 0x8f438e86cf04c2))) (q (q (w 0xa46148819a8287 0x100c316854914b5 0xcb4567429788be 0x13c56c49a382da) (w 0xec41da8a42936b 0x27fc5224a338b06 0x1614103820b041a 0x29dc2f08860949b)) (q (w 0x2a442604a518bda 0x27b439b8d349523 0xcb45c080031292 0xf2414287c71402) (w 0x1a02553c30f07d2 0x1a063df83cb00b6 0x2d02557c05b1671 0x252c2034acf8796)))) (q (q (q (w 0x14a4461494b87d2 0x16c54f4b398a46 0x2b861f48ae09723 0x21244d2c30f1349) (w 0x29325ccc5231672 0x1ea46164a4d9466 0x2b1c5e785008f53 0x25f454380d90ad6)) (q (w 0x147c2c183b50762 0x81c52243b189ce 0xec61d8858515b2 0x325c14482e11519) (w 0x269a1d8c3b1030a 0xc3c34f8ba78b82 0xbdc6af469f828a 0x303e22f8ae097f7))) (q (q (w 0x327a55acb6d1569 0x319e4628c57861e 0x325e1a588ff14c1 0x3d43f08e2b0339) (w 0x3040b68a4a833b 0x327e2bc89829497 0x33ae2808de90a09 0x72267fc7370981)) (q (w 0x1fa42c0857f06da 0x159c2e786010c06 0x159c0e445658aca 0x173c3018be70c5a) (w 0x15943144d098c52 0x287a68dc45f0c5a 0x6043554a1f845a 0x179469046ab8586))))))) (q (q (q (q (q (q (w 0x37403e87829a43 0x722691c0f501f6 0x2c9c45b41b38366 0x17246188b2c964f) (w 0x14a431e855f0b8e 0x241c0eb8502965b 0x180423d862a9a67 0x15d44a387129a77)) (q (w 0xfa434f8b38928f 0x1c6e0a2871a9b73 0x34dc1f4845f1672 0x2dca6ebc5490c7a) (w 0x174c40487d91c26 0x148c2b38dd70c52 0x2f526ebc63d1a6e 0x29e4389828d124a))) (q (q (w 0x126c2f083e91186 0x189c22f85d30bea 0x34dc2918dd70c5a 0x5a45734bd58c7a) (w 0xa2435780551baf 0x45c170877b0192 0x20243ec830f0586 0x148c5ea82ad1186)) (q (w 0x148c424863d1a6e 0x1c6a5eac63d1a6e 0x18f42a485651382 0x2e0411e88629383) (w 0x26c46a6846f04be 0x1d543a986fb0d9e 0x51418784f70ef6 0x97a6f2c00507d2)))) (q (q (q (w 0x27b436789610b82 0x11bc5c0865d0e3a 0x1dec29c86fb1a9a 0xfa40a2830f1bca) (w 0x379605b80b9000a 0x17d453c89470fd1 0x18b4313845f0b9e 0x2b6a4a3c63d1382)) (q (w 0x371c38085f51a9a 0x1d2c3a98629124a 0xfa438d84f708be 0x270618781450936) (w 0x1c4c6e3c92512cd 0x117c2fa8a7910c2 0x27042a4862d0c4e 0x96415a89471383))) (q (q (w 0x16241f4869f1bca 0x248a4a3c49b0c7a 0x1d926f4c3e90286 0x24944f9863902d6) (w 0x1c7438986db11fa 0x37a405c800306de 0x117c23d8b9b071e 0x23142c485650c52)) (q (w 0x126c11e8a4b05ae 0x2fc31e899f07d2 0x3e45cd436f9ca6 0xdbc3138d3b0b9e) (w 0x251c42f899f1186 0x270207cc0050c7a 0xfa46f28259056a 0x148c6dc8b390936))))) (q (q (q (q (w 0x3e631e858901f2 0xdbe1f48de50d3d 0x1c944a48ac30a31 0x27b41958a010e42) (w 0x2fc38580030806 0x126c11e8a4b1ca6 0x2ce453b456587d2 0x3e4156836f1186)) (q (w 0x5a41f240f98c7a 0x18e419489f30aea 0x23f44928a01137e 0x126c38e87130db6) (w 0x346c53c436f85ae 0xfa4424852306de 0x52a385c8470c7a 0x173c271816917f2))) (q (q (w 0x160419487e907ca 0x8c0a382c3192e 0x394c1b78ae31776 0x1c2c42485230936) (w 0x1fac4238a8b1076 0xfa45ea800501f2 0x18f469b40f98c7a 0x52c29187588297)) (q (w 0xb2c355414b84ea 0x14441d185ae8d57 0x35142a484e30afe 0x117c23d871b12c2) (w 0x27fa385c30f028a 0x7241d78e490406 0x180430185671a8a 0x18a43168c010b9e)))) (q (q (q (w 0x200420d85dd0e16 0x148c31e83e9133e 0x1c2e3ea89b3116e 0x163c2f585c7164d) (w 0x251e385863d0886 0x121c31685a919ed 0x18f438589470886 0x28fc2718e488e17)) (q (w 0x22dc3a885dd0a46 0xb0c12f81690d96 0x200442e823d14ae 0xab43bd86d3028a) (w 0x66c09289e2928f 0x1b3c12f823f17ca 0x1c6c52d83530eaa 0x121c2e386250a92))) (q (q (w 0x51430484430bd6 0x2e405b86590d5e 0x1bec23780030e5e 0x1a7c002830f0ef6) (w 0x129c4f3435387d2 0x1f6427084db0196 0x148c2438443024a 0x1c2c156894706a6)) (q (w 0x3e40a5863d061e 0x2ce42c788c28297 0x18f40a588b50886 0x110c2c7414b81f2) (w 0x211442483538a46 0x3e631e80f90296 0x322a0a5c52904c9 0x3e607c8265965a)))))) (q (q (q (q (q (w 0x18f469b8523105d 0x18a43008df68b1f 0x29e45c0845f071e 0x267c729836f0182) (w 0xc3c41188310c7a 0x17ae2c7882107d2 0xc68a8d5713e5 0x2bec16b8e530182)) (q (w 0x33140f680b9016e 0x106c2f582ad0586 0xc3c41187e71062 0x163c41083e9047a) (w 0x20ba2c7c82f0a46 0x18f42c7882b06a6 0x9944164353903e 0x2e0207cc0f906a6))) (q (q (w 0x1c044d88d4d08de 0x3532132c30f07d2 0x2b6c2bd876511fe 0x16e40a4849b0c66) (w 0x1b343a98a3f0b82 0x23742c482650f46 0x2dc05c830f1116 0x1f821a9c3e90d3e)) (q (w 0x206468488190d56 0x163e2f284870c82 0x7241d581810a35 0x180430184dd0f06) (w 0x159c2d4859b0b9e 0x20644cf862d0c52 0x166e2f284870c82 0x18ec20f832b0af9)))) (q (q (q (w 0x332c54a85ff0926 0x293c3e0821b17ca 0x1aa46d2817300b6 0x11bc00186590ed2) (w 0x1abc37d87210f3a 0xab4161877b03da 0x206444588dd0b12 0x2dc05c830f028a)) (q (w 0xd4c45f8125090e 0x166c13a83e90d3e 0xd4c45f81250b1e 0x15f416b863a8b1f) (w 0x1da42dc83731b3a 0xc51f8a790e5e 0x1b3423787511362 0x7b437d879d0d96))) (q (q (w 0xab4161877b04be 0x51440c888b0c12 0x8f41f4869f061e 0xdcc4cf819c86e7) (w 0x19042c4858f10d2 0xd4c45f8125090e 0x14644e1419d91aa 0x1c9456187211292)) (q (w 0xcb41958dc086a7 0x101450080b9016e 0x1e7c4a48a090812 0x16cc2ba8da90f3a) (w 0xdc191837b091e 0x140c69982cb060e 0x147427389070a02 0x126c2af83e90802))))) (q (q (q (q (w 0x222c46e88bf11aa 0x214441b819d1196 0x121c4c0437381f2 0x1466320819d1196) (w 0x173c483851d11a9 0x157c24382cb18ba 0x1464320819d1196 0x3e4428883706e6)) (q (w 0x67628e8c8881f3 0x369a1b9c5e10bdd 0x146600186b711fa 0x20422c7c2d71b09) (w 0x1dca2cdc625167a 0x25dc5de45a99c26 0x1adc55d45eb9786 0x370c14787a502d2))) (q (q (w 0x2a544e346ab8ba6 0x2aec3588a3a8e17 0x23d216ac2d502d6 0x267447e86e51bbe) (w 0x37fc12f89f70d8a 0x88c1f48a4b0cb2 0x1ac616a823d028a 0x10842bb8c5f0e49)) (q (w 0xc6c289ed1542 0x118424d80e907d2 0x1abc3908da68e5f 0x1adc5048da68ecb) (w 0x306a408c7a50f3e 0x16e440886330af2 0x1dec27a82b5055e 0x1184397876511f6)))) (q (q (q (w 0x88c1f4840308ce 0x126c0a285eb0d62 0x1cbe05c80b701d2 0x1dec408c6e505d9) (w 0xd646ff831511ff 0x2dc05c80030cb2 0x1bfc65c494781d2 0xb544a380c102da)) (q (w 0x260a37fc22305ae 0x180c72a494783da 0x15ac70981b292ef 0x123c31241b38c56) (w 0x1dc447149818ad2 0x8f4525499f8a92 0xd5c2ca49c18eb2 0x30bc3ab8aa10e76))) (q (q (w 0x195c1cf891b1a82 0x18241f482d905d2 0xabc15a80e90936 0x16565268a4086af) (w 0xe7c2bb89ed185d 0xfa415a835705d2 0xb6416980e90936 0x164c1b8895486af)) (q (w 0x2541784657930a 0x7ec37181930102 0x295c36b89010d66 0x37fc33c857902d6) (w 0xb5c11186590caa 0x25600687a88103 0xf241f4830f1cb1 0x1ce450687371292))))))))) (q (q (q (q (q (q (q (q (w 0x494678859a8327 0x33da0fdc443090e 0x25dc316459b8886 0x2ae233cc2c30c52) (w 0x1ddc42f8b730d9e 0x19ac4718565059e 0x18943148549055a 0x2314074845f0792)) (q (w 0xfa434f894b0446 0x1e844cf862c9237 0x174c3fb8dc30586 0x2fc2bb8d5e92ef) (w 0x394c0128a4b138e 0x25dc42f823d05ae 0x117c23087d71236 0x23244a583c90446))) (q (q (w 0xfa434f88c5100a 0x246e64c80e90936 0x1b3c1cd8dcb1305 0x1ddc3b582d312ef) (w 0x152415688e30cd6 0x267e11186250c52 0x37fc05f83110cb1 0x159472980251496)) (q (w 0x174c6438861047a 0x19e40f687d9133e 0x119c23088cf1012 0x234c4a583c908be) (w 0x1a7c24d88c301d2 0x195a012c91b07d2 0x1c6436787711b96 0x18bc32bc2230e3a)))) (q (q (q (w 0x1bf248dc4a1093e 0x961f4869f004a 0x2fc17382ad01d5 0x18044398a4b1736) (w 0x124c11e82d70bea 0x136c096885f096e 0x316409280e919e2 0x1a7c20d84870886)) (q (w 0x2b62075c02507d2 0x16142898511030a 0xfa434f88c293cf 0x238c19e840893ef) (w 0x23f43b889b1083e 0x1dfc36286cb0d9a 0x2c9c31282ad0a92 0xcf6467887d07d2))) (q (q (w 0x195c376863105d9 0x1e7232bc2230e3a 0x17d420489670262 0x2fc19e85770286) (w 0xb5c43981ed138e 0x20243ac8679047a 0x234c11189c1119e 0x3a426d83b90926)) (q (w 0x27dc22181250b36 0x12e41f4869f090e 0x3782012c02501d6 0x5241568adb071e) (w 0x13d42e085b904be 0x9943d186cd0ea6 0x232408b8145061e 0x22f424d8c990fbe))))) (q (q (q (q (w 0x2b82075c0e911b2 0x8f46c2433d8e5e 0x23f420288f51b46 0x1cdc39a832d1292) (w 0x3a41f48d35159a 0x3374237472f8936 0xa141ac8003065a 0x1cbc201846708c2)) (q (w 0x3a41f4833d118a 0x35424f844e8eff 0x195415783590d1a 0x1b3c3b2825f0006) (w 0x15342e085b9071e 0x351438e894912b2 0x11ec53c871b12c2 0x2e41f4845f091e))) (q (q (w 0x51445c80e9016e 0x3563bf88b5061e 0x23f43b28d8511e9 0xfa43898949089f) (w 0x3a405c86b1028a 0xe6c5874655816e 0xa5a346c32b077a 0xa5e47d877b055a)) (q (w 0x2abc02a8bbf0f6d 0xa5c35786fb0336 0x88c1f4865514f2 0x22d418781451172) (w 0xb2c2d4471b8efe 0x26cc37f8b5110ba 0x1a3438d849f0faa 0x200445c88b501aa)))) (q (q (q (w 0x9464c80eb0efe 0xcb41a98a0081d7 0x1b0c0f680031bfe 0x118433c828506b2) (w 0x202422f840308ce 0x3a41f4877f0e5e 0x3ac46988b7119e 0x2ffc0b940eb804a)) (q (w 0x107c32c83410d52 0x1db43b28abb0336 0x29e414b86af0e42 0x2e41f486b10caa) (w 0x51411180e9016e 0x1bec5a04297861e 0xab41ec877b0f7e 0x4b45a883b91852))) (q (q (w 0x121c092830f0b36 0x33c40fd88c90c02 0x17ac14b41fb8886 0x1ef44b34297828a) (w 0xab414b885f05ae 0x136c5a885f50926 0x106c2438125096e 0x316467881fb0446)) (q (w 0x7ee07580250886 0x15243bc85f50c49 0x37fc176866b0dc6 0x8f416b870503da) (w 0x1d6400186590cf2 0x270414b88091186 0x166c26d83b90926 0x2e41f48487024a)))))) (q (q (q (q (q (w 0x110c25c80e9016e 0x7ec4698223119e 0x172012c02501d6 0x19cc12086cf052a) (w 0x27b447a803d0e3a 0x1f1c562840914ea 0xfa418781930d1a 0x252c23083c90936)) (q (w 0x64e64c882c81d7 0x208c418882b01d6 0x38bc41641fb906a 0x110c62c8cf11042) (w 0x20d441181fb0972 0x7ee012882f004a 0x20c44158aa70325 0x24ca0c9c8351046))) (q (q (w 0x34e4187879b007a 0x8f416b85f50926 0x208425b84db105a 0x3164243812519e2) (w 0x106c0c984b90886 0x2e441a882307d2 0x940fd882f016e 0x11bc6a68d28804b)) (q (w 0x64e201846708c2 0x357c6df8057153d 0x10142608499092a 0x2524506873d0326) (w 0xfa43b6876f0eea 0xec20fdc0b70792 0xa5e2ca8241822e 0x290440a841b022e)))) (q (q (q (w 0x12563ef8353917a 0xba46a68a0f0729 0x52412f863715b6 0x1d4c27a85c10b72) (w 0xc3c13287a30d9a 0x1f7c1a988c9028a 0x221c45e849b11a6 0x996012863f11b2)) (q (w 0x1dac16982d912ed 0x88c69f89c70eee 0x19aa1a9c3c90936 0x72c1cac955152a) (w 0x37fc2b2885f0b52 0xd4c2bc85770d86 0x182446288050fae 0x119c23083c90446))) (q (q (w 0xfa434f80e91296 0xd4c6db876a8b37 0xd4e24d82231a7e 0xd4c2ba8a410b35) (w 0x3a44a5846708c2 0xe5636183948b37 0x1b2c14486b314fd 0x72c09f8dcb1c26)) (q (w 0x20243ec8861072a 0x1b0c6ff85650b36 0xd4c29d85790aee 0xf244a5846708c2) (w 0x1a7c111860901d2 0x3214317435387d2 0x1dac4a489250736 0x1c721cac3e90eda))))) (q (q (q (q (w 0x2a42048055139a 0x48c03a8307027a 0x324428189071a66 0x31041dc85490f6e) (w 0xfa41ca89850b26 0x22e443a82230c12 0x260a2cdc4e70a3e 0xe6c6e58309190a)) (q (w 0xb6436789c3124a 0x1ddc3b6876b05a6 0x165e1118597138e 0x1a7c1a9859b1169) (w 0x584563459b87d2 0x80c1b18a43150e 0x26cc4be89ff01b2 0xebc1d580511002))) (q (q (w 0x144c0288ad90faa 0x166c2f5c5750a22 0x106c2ee851f09ce 0x1a7c31f8353116a) (w 0x9345b9459b87d2 0x22da32ace130392 0xd4e31f83530b36 0x1c0c37c813f0a31)) (q (w 0x64c2bb895506b2 0x26142cc846708c2 0x18241f481fb0e5e 0xcf41e480e90446) (w 0x2f0c4bf8b768327 0x64e111849b0326 0x7ee15686ab0c55 0x1b943b28d9905d9)))) (q (q (q (w 0x15242a781fb0ef6 0x7ee0a288b90446 0x296c3a588fb089d 0x22dc42e85dd03f6) (w 0x2dc05c83e90d62 0xc3c0a288b901d2 0x7ee0c984e901aa 0x1d403c8b3100d9)) (q (w 0x79c31580fb0b9e 0x2d3c2d485e90586 0x178445b8e27019a 0x1f544d986ff10ba) (w 0x3540fd8493093e 0x22e440084e90d1a 0x2b4206ac63f0326 0x7ee1de839b0aee))) (q (q (w 0x15244aa81cb120d 0x88c4c285930786 0x18e4196858e867b 0x23f4492841f11ea) (w 0x18241f4833d0ed6 0xe6e11181fb01d2 0x1e9c0cc80571abd 0x107c39488fd0d6e)) (q (w 0x1444289832902d2 0x18241f4839b0aea 0x7ec0c980e9016e 0x29121cdc4e70446) (w 0x2614194834113e2 0x1adc5048771083e 0x32143d2879f0f42 0x139c1cd85eb0446))))))) (q (q (q (q (q (q (w 0x106c45b85dd0a3e 0x64c45a88b907d2 0x3a41f4869c8737 0x23f43bb86b70dda) (w 0x90442e43bd8ed6 0xca420e85111972 0x17743ea88010836 0xd12120c4e70a3e)) (q (w 0xc24120844f8786 0x1dbc36d8a0d077a 0x147c273833d0eee 0x22d445c80e90c12) (w 0xe6c24f822303f6 0x9941a9819301aa 0x139c2f580250c7e 0x22d445b85dd0a3e))) (q (q (w 0x9941a9819301aa 0x356012863f0836 0x106c3e48991052d 0x9064158a410fce) (w 0x20ba132c2191bfd 0x3ac120c82d0482 0x18fc41588231062 0x3ae06a8835004a)) (q (w 0x20ac0758aa70481 0x3544188823106a 0x2e5a012c0250c7e 0x238c2bc854f152a) (w 0x24943b887371a7e 0x1c4c38c89490d86 0x2b846da846708c2 0x88c0fd883d1096)))) (q (q (q (w 0x20ea06ac3c90936 0x1f2c16b811d0762 0x15d46c18d3d0f5a 0x106c06a88471482) (w 0x212424d82230fd6 0x16a441d40d5909e 0x31fc37c40eb8fd6 0x72c02a8a951122)) (q (w 0x20f442580eb0192 0x29c444840eb8936 0x8c14bcdc50483 0x3ac7298bbb067b) (w 0x119c23086c3022e 0x212c1f4830f15c2 0x88c3e581fb107a 0x23d4196897281d7))) (q (q (w 0x1adc47e8dc51402 0x34f43bb876b05ae 0x211c52085751a7e 0x126c11180d501d6) (w 0x3561f4884f1092 0x136c26f83d31aa1 0xbb415682e71c4a 0x4a441d82d70f96)) (q (w 0x2abc3d6844318b2 0x1c7438c86ed1586 0x18fc111830f1b6a 0xb9e243867881d7) (w 0xd4e423844319e1 0x211431f884f01d6 0x3ae012881f01aa 0x1c0c6ad86b71b89))))) (q (q (q (q (w 0x38921cdc30f069e 0x18fc27087af0906 0xe6a1d8c11f0886 0xe6e06080cb00aa) (w 0xee41cd879910e5 0xb5c3e5811f0762 0x20f42218c591076 0x211431f884f0446)) (q (w 0x18fc075835301aa 0x9440f80d5108a 0x9607c80251092 0x2fd206ac13f04bd) (w 0x3ae2f28e13164a 0xd4e30483e91235 0x1ab447e8e1511e9 0xfa406580550336))) (q (q (w 0x327c69e439b84ea 0x252c1ab846708c2 0xabc15a81fb0936 0x15d41ca859286af) (w 0xb840c083390a36 0x2f040d985490ad2 0x179427384870c12 0x78403c8d62872b)) (q (w 0x186407d807d80fa 0x1fdc17383b18392 0x46c1ca85d30c06 0x121c15688190802) (w 0x23941118357117e 0x139c46e888b01f2 0x214441b869f1196 0xffa1dec02507d2)))) (q (q (q (w 0x1f82059c0b308b2 0x4521dec025077a 0xc241e182f11682 0x326c3768ac30d36) (w 0x18c438e87191bfe 0x127c1a9862f0af2 0xabc15a81fb0c12 0x88c1f4869f06ae)) (q (w 0x4c42fe8abc86a7 0x2fc0a184090c5e 0x8f416b8a4b10e6 0x7ec30483bd10d2) (w 0x88c1f4869f06ae 0x20dc07c88e506a6 0x9446e888b10a2 0x1fda0a1c02511aa))) (q (q (w 0x19e42bc899f0ba6 0x119c23087e110d2 0x1594325859708be 0x12e424d83c91296) (w 0x232c40c888b11ba 0xd4e47283e90d3e 0x18bc1948b631909 0x23f449289b1083e)) (q (w 0x8ec13086c50d9a 0xe5416181810fee 0x139c0fd860907d2 0x26fc13043578bca) (w 0x1b8c3728925133a 0xb0c1d8439585da 0x174c30187f705ce 0x100409287e106ae)))))) (q (q (q (q (q (w 0x88c40c888b11ba 0x1a7c46584e711ca 0xd4c45f848707d2 0x3e442888370286) (w 0x195c3174357804a 0x23743048357093e 0x7ec1f4869f1116 0x50c1a988e50446)) (q (w 0x3e40128851106e 0xb5c4a9826086a7 0xd4c46a4357847a 0x21440a1835710d2) (w 0x9447288370446 0xcd428b414381f2 0x279c03c888d030a 0x173c2e987f701d6))) (q (q (w 0x179424388191782 0x14dc3c287e101b2 0x3d407d841b01d7 0x22fc24382ad024a) (w 0xd4e41b88e50326 0x13241708ccd0f05 0x18ac31481b30ad2 0x1f20d9c4871032)) (q (w 0x1fdc17381c90c32 0x22321d8c4e70ba6 0x32c03f83bd80be 0x6cc2b5856919fa) (w 0x36406e83b10c56 0x49407a80fb1032 0xaa43f081b3890e 0x2cc2f2835309ce)))) (q (q (q (w 0x121c156812501ea 0x20dc4728193117e 0x268a1a9c4010836 0xfa404083b18182) (w 0x235222cc22303f6 0x97422c886906a6 0x20dc44588dd04b2 0x2dc05c80f911ca)) (q (w 0x96601288510286 0x121c07a80eb01f5 0x36c0d940eb824a 0x121c20080f501d6) (w 0x2ccc08640eb824a 0xc3c194820d0ef6 0x14dc46585170a26 0x1c2a0d9c83707d2))) (q (q (w 0xec3e08659079a 0xe1c18e82ff014a 0x141c2ba820d0402 0x35cc09e813f0a36) (w 0x132c26480cb0736 0x12b43c185691302 0x272c111841b094e 0x121c09285e50302)) (q (w 0x174c40c8193117e 0x2dc3f087f7049e 0x4fe46e888b0172 0x244046820d1afd) (w 0x434249813e8123 0x6044e581b30122 0x3ac16582c31c26 0x121c40c841b0bca))))) (q (q (q (q (w 0x1f840c988bf024a 0x3742075c83711ca 0xd2c1a781330786 0x28343b88055080a) (w 0xc09889251292 0x1b9437386e90192 0x30ac17680c10dc6 0x3ac434823d05ae)) (q (w 0x222c46e860907d2 0x88c0fd8259016e 0x23940c988bf024a 0x21440a1883701f2) (w 0x91c5a240eb804a 0x4fe2f28be68267 0x71a0d9c2fb1111 0x37d449b41c78bce))) (q (q (w 0xbee610856e84b3 0x2f721a9c2f91b7d 0x14e43ff439b8a72 0x246102809088b3) (w 0x822102cdf516b1 0xb6c1f04209822e 0x132e2928dea87c3 0x374226fc32d1bb9)) (q (w 0x2f0c56d451985f2 0x15be17b88c68acb 0x4c22c7c5c91395 0xb244c3413185ee) (w 0x32c40068c4285ef 0x18ac2ec841709fe 0x9cc246826d0ba6 0x172c20945938592)))) (q (q (q (w 0x18fc510847f087a 0x166e5338a988b2f 0x137a2f5c4391951 0x2f0c28c42f985f2) (w 0x14665bb856e89bf 0x220a2b7c13b0b1d 0x95c369458f8bba 0x163c4d6886084af)) (q (w 0x217c60788848c33 0x106c16489930b2a 0x1f34433885d10c2 0x186630c89ad0c5f) (w 0x1864318cb2303b9 0x2c8c5cc8a028c33 0x18f412a83e90592 0x27b402c865c8caf))) (q (q (w 0xc3c5708ac50ce7 0xdbc2f480cc8d37 0x1f7c3ee89a5022e 0xb241f488bd1192) (w 0x59c0f1862686df 0x3243f4802f0bd2 0x34f47018575019a 0x17a616b849b12a2)) (q (w 0x1f7438e86b71af1 0x88c2f488b51366 0x4f42e985d706de 0xfa41648c9d04da) (w 0x1a6a1b7c6190cae 0x1646a345e987d2 0x32f469e469b8786 0x2cc4064469d8936)))))))) (q (q (q (q (q (w 0x88c34e89b30ece 0x327417b8163092a 0x1256273851f0bba 0x186432b82d706de) (w 0x30405f85e886df 0x233c45b8e531186 0x17a6469822303f6 0x3240b1805f0ec1)) (q (w 0x1eec08e8c9d05ee 0xb5c24d89510fb2 0x17a445b869f91a6 0x1864074865706de) (w 0x269c0b58d9486df 0x16e42ff89f3115a 0x17040c745e98b7a 0xd641b88c5709ee))) (q (q (w 0x2d2c1a280590cba 0x2b0c38e86db061e 0x63e3ee87190ea2 0x32721b7c63106dd) (w 0x18dc2dc89a7027a 0xfa43ee8713124a 0xdbc12a88f086e3 0x20b418783708c33)) (q (w 0x25443d5811d0b2a 0x126c3e4858f106a 0x9d41b7841b1056 0x19ba1b8c61905ae) (w 0x20bc1b783710972 0x68a1b7c02506de 0x14f463343719172 0x68a30cc1a30a72)))) (q (q (q (w 0x1f7438c875117b6 0x1862337c3e9061e 0x38b230cc3e90a5a 0x23144678e3f002e) (w 0x14e429e886318ae 0x1aa61f4841b0346 0x337c24d879d1785 0x14fc29e884b1172)) (q (w 0xdbc35483e90346 0x14f431f8d2e8a7b 0x302229ec36f0c32 0x68a354c1591272) (w 0x1864354866f118a 0x393a1b7c36f0a7a 0x7040a1453d894e 0x26b40a1c36f11ba))) (q (q (w 0x19be0e088368c33 0x18661b7861910d1 0x1aa67098b43150d 0x24943a885e912cd) (w 0x1c7438987190db6 0x16c2355c30f0fba 0xb2413845b186de 0x8ec2e084f5027a)) (q (w 0xc3c3ee87190ea2 0x13dc1bc855a8d63 0x1640a3802b113a 0xae35b87110ca2) (w 0x15f40fb86b104f9 0x50c530863b0656 0x1d8c46e85e9124a 0x1c4c47e8d2b0056))))) (q (q (q (w 0x186416b86db1712 0x1f7438e87190ea2 0xdbc445830f07d2 0x1ac413f402b8c12) (w 0x128424f818f083a 0x50c44588dd0056 0xb5c38e86db1712 0x186438988fd1a56)) (q (w 0x19bc1b783e90fba 0x232a015c36f11ba 0x16c40a1802b0692 0xf92015c36f11ca) (w 0x15d4194841d11be 0x235424f8635031e 0x2e2469586ab0bd2 0x1b6c47e89250ea2))) (q (q (w 0x1c4c38c88370a6e 0x1a343ee81050e3a 0x23741f484e9061e 0x162416b82551116) (w 0x9e46e68a60820b 0x1e7c35b81311412 0x17f44b387a50f3a 0x30405f83e917f6)) (w 0x98c2d710e6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1491011),(3,121510263562405),(4,8892253978219376681096),(5,6287759922768338584462920419164164),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,810728206269186100),(18,9335173996571569872981),(21,1139472284215058452),(61,66498963782546637118914693),(62,8707894651364618641549),(64,1260136396401866434387356802673916730325123076),(72,74357461319992923332534415),(73,113260906021007),(74,4990064567963310287404147288637573),(87,155037179535383),(88,30528992813381748808515604),(89,117661972979867),(93,234198726703366148),(97,9482761497897642754217),(99,1121523314164293729),(106,11363464594523139973161),(107,1139540462862303411),(111,945860937055060115),(114,4624946529149222983783415943594149),(115,1108004270019068111),(116,67),(117,9335092931778277204053),(123,923346238124064922),(124,9335137967774550909013),(126,5192923331458787924176897320853715),(130,614072967548305250375304667156),(135,4501514520122959978537),(149,193520556802065),(150,9445746396616225054880),(151,208915598770229),(152,2150168177011735590859512622743593),(153,125906363785349),(159,8892375605650314944687),(161,1139509667610402836),(164,1387164214124494893),(165,9335174030110769184956),(167,762659319474213650280250245124),(174,1720443783642538039),(178,810742502202318980),(179,1026915284316102788),(184,1324083581899038726),(185,1324087980348203014),(195,819750800968704134),(196,1035923583082487942),(198,130868507639794965915516969),(201,626431815611866742573177839637),(206,1085497268072390820),(207,8560329677933764706449),(209,92915846799445),(217,32039670540121858879045636),(219,9076883578782177681577),(220,1769972931565568044),(224,1116985623434682453),(227,999917878961954982),(228,102266259734690),(230,34156213174251582665654304),(232,1603336999258267693),(233,901327947572999531092253442116),(234,12147204133),(238,139104933036257),(243,130306893258912),(244,4990069519723467428909853051265186),(248,11437229051170506792998),(249,1648379043718479921),(253,62128246087728),(258,16510279861),(260,999920074428244122),(283,1842030525804879918),(288,1337631218246123528),(297,837769598330101906),(299,51676253617401763235236222627622699028),(300,12148129961),(301,1843336),(306,14905478176593420918833),(308,1153058410315186389),(309,136904701575337),(315,563003285574426679),(320,11437229051169969717255),(322,508960090045931588),(324,12752183462),(325,1040435979809603750),(328,1589797059492610056),(330,11363649242107861958661),(331,279803767838594986232699224069),(332,126035017979635242799349786),(334,77380144848956864352092305),(337,2287643989510319243286),(338,138555311210687),(339,136904097587413),(340,1108009767241474203),(341,9224227824150620029087),(350,70126147164364328347664516),(353,139100905914530),(355,1769631),(360,1819512527802261548),(362,4169419054460850004009),(370,32038674285319895036256262),(371,9445872502354197463202),(378,981901280825409620),(379,16980025491),(380,262470492369517728868474404903),(381,103366241140905),(382,26374602851),(383,887298196832829572),(384,896305396087570564),(385,950348591616016516),(386,124804368744580),(400,16912752764),(401,116561924366468),(402,125358017388676),(403,8523395679932774629508),(407,1468220762757849094),(409,9076798001593970188423),(412,1013422079700615327),(413,126457663250566),(414,34155733378734739530358789),(425,32039855025580842439712786),(427,270246217769156628),(428,15053020595190753755202),(430,923326993851793540),(432,16711868576),(433,932334193106534532),(435,16711868449),(436,986377388634980484),(437,4612109404625277739030),(438,119860593524899),(439,1139547600761561108),(440,1008899231706701909),(441,140754200232119),(457,180326282944580),(458,3468267142023198670868),(459,32038674249289998237229062),(461,309519165997544756919495245870),(463,1842030525603495980),(464,1139547611097506012),(472,3210102794234831904775),(478,1116972981668618372),(496,495449840583925815),(497,131956429430928),(498,1071984270166769830),(511,981902380739747986),(520,9335065929974743187652),(531,122060287959238),(534,3121521),(536,123709823836373),(551,1477242805352448068),(556,279807395833728110513388732462),(558,136904768659639),(567,1477228511097069575),(571,139102919524565),(580,11342700689),(586,42041886280970316519201429520501948457),(602,1008928926910234782),(603,5192923331761425220963724154306774),(609,4501442454832206561312),(613,8892371092701952942242),(616,136354475966551),(619,202864056467488),(623,15054263590886797008958),(626,4612194980717128228946),(637,76473782512126772435656882),(638,128106796458149),(646,8560320698774472663204),(647,136905708339425),(650,125358822826131),(652,1010270297401675909507230244912),(670,1117016417612955807),(672,37783433323425292444385340),(673,37783433354955438108090450),(674,123709555384530),(675,11363649245956354228265),(684,13429734148748914294828),(685,13429788193594314162220),(686,13429788191944442740780),(690,14093861973047596662828),(695,76472933903327293913432223),(696,1135039063399170220),(697,1135037413527748780),(702,1648379043718479918),(706,131957436039342),(707,596758434119235748101247860910),(710,114852565098909483380678705),(711,139104932995303),(713,16980287669),(714,41377089719107900363156582023614947425),(715,139104932864213),(717,140754468642997),(724,1040432130780577951),(726,4058720597062372016160),(728,1139533856866213908),(730,990912327162527903),(738,3394583760616229994504),(757,15101255839),(765,99517480599714),(771,138555311210682),(777,1711436585126035516),(778,37783433323425291303231529),(779,1711436585126035509),(780,1139458540185239572),(781,14020088513050473963612),(791,42041886280968199164829499059946037302),(792,139104932864181),(806,1751936540138848260),(807,139104932913377),(808,1769950938648330244),(809,37783433377473434231472176),(810,9187302803108221173919),(811,9335174030107546935381),(812,1823994134176776196),(813,3318039),(814,1842008532686258180),(815,76171182117838041390612644),(816,176480005619772),(817,188574432215095),(818,4612194980716792684580),(819,163282174902280),(820,14352044320389790793794),(821,4169450593402741030960),(822,563003285574426694),(823,1116950987543322664),(825,17614238568164229386743444048581828614),(828,9445872502353861918882),(829,3481873),(830,3547409),(832,4868134865461364719678764706603049),(834,3252503),(835,122406174453919455710953476),(836,1153060608666992819),(837,3350807),(839,1535760461839237140),(840,3350811),(845,18777495598733614479036194473019252742),(846,616563963479319867583623577648),(847,626470203914112994582813401143),(849,3350821),(851,123708816703633),(852,67102135271651103980380305),(857,3481897),(859,3547433),(860,14499618272979467206722),(861,14794766178158820032578),(862,1783483730447679532),(863,1819512527466643500),(864,14765711573),(865,14942340130748496445506),(867,30527590802285351592599560),(868,127555161366691),(871,3547445),(872,1310729),(874,3137847),(877,3547447),(878,26643038307),(879,136904768684215),(880,80273342496875),(886,3547457),(887,3187055),(889,3252551),(890,3318087),(894,1153058408837709920),(896,3514697),(899,138554573168781),(900,12950091770787864870978),(902,136901480038463),(903,1945622115810689074),(906,122058542669966),(907,120960776314949),(911,114358941237381),(913,1135011022027194523),(915,999887088877985934),(917,756685010740740136),(918,3791295482581694333130565232036894920732606530),(920,1441184868859117585),(921,1026900988382969956),(926,3514721),(927,4612194980716792684626),(929,954843394345042004),(930,1134987379439861884),(931,1080944183911415920),(932,963850593599782998),(934,15385071001765033975876),(935,3449189),(936,3481957),(944,126453636186244),(946,15348082927576656674823),(947,1008886589873487968),(952,3481969),(953,127006345191596),(957,15385039458423552778281),(958,1139547060267884750),(960,1026920232789541001),(961,136354073264332),(962,8855504633851362640032),(963,563012082606710825),(964,8560329705973257527462),(966,68010194893611054185111712),(967,75264155630643656852291746),(980,4990064567963310287404147288637574),(984,127005875388585),(990,210560637960240),(994,16577372324),(999,14497128581),(1006,1531279404348096532),(1010,14496702600),(1012,9187550532977523703905),(1014,136903627808861),(1016,1121523864859746468),(1018,1387177408666705956),(1019,1040432131183337631),(1021,9445872495206566863053),(1025,139102718189781),(1027,9224493560170953719986),(1029,1720443784515035223),(1030,136905372786901),(1032,228702579818544),(1033,1085494515534733448),(1035,1878069770868924493),(1037,972895730301067430),(1042,77380587588826834210062549),(1049,1531292599561445461),(1055,1657393389933207569),(1062,277331515939669825596911108140),(1066,1062977070777794597),(1067,119998505593084561080893444),(1074,262463237744567271133242507268),(1078,563003283426680870),(1079,8117540287060575830148),(1081,3468379745758382317590),(1083,14094443002827449352254),(1085,7047444454062500708488),(1087,37783101282034712773468192),(1088,1711436586065731629),(1090,8412706192895818137760),(1094,136349240836228),(1096,1477242806694608904),(1102,1333121018059104264),(1117,25636487227),(1128,17613609726801645310645872814238875652),(1133,1657386792527863849),(1137,1657386792527724585),(1141,1139548160517644476),(1142,12148121733),(1143,135252682399925),(1145,210015110283326),(1146,1540282755446382614),(1147,114860497212369227316109380),(1148,210013029818430),(1149,3416421),(1150,3383639),(1151,30527885981719576963317801),(1152,3383607),(1153,3416445),(1154,37782916796576829731733536),(1155,71335183677961894102401192),(1156,4612172460519766794272),(1157,37783433323428041827393568),(1158,1071984270166614182),(1159,1121522765549723795),(1160,1121528813937500375),(1161,1589822349669490710),(1162,1441214007326769193),(1163,136348636864561),(1164,1715922041267961924),(1166,138003475005653),(1167,1013431974701031566),(1168,105015374364819),(1169,1531274456680013844),(1170,3383679),(1171,1153058409173934249),(1172,846764701547389068),(1173,37783433377478385121067088),(1174,3726656681889508024327),(1175,1724940787072729168),(1176,4612194985664729186352),(1178,209460992016416),(1181,194072191680574),(1182,12617996332616565317651),(1183,16644841633),(1184,176479804309566),(1185,2548021),(1186,13135613059886018633764),(1187,433311053604868139712348897324),(1188,3416405),(1190,3579082729299630407712),(1191,2892097),(1192,508960090515554321),(1193,169878707732528),(1194,307042076661112988414421516332),(1195,210015110414430),(1196,3449173),(1197,25692699239112873404039188),(1198,14094852763866106617878),(1199,118761685950660),(1200,30528992921485734199197732),(1201,210015110414398),(1202,3579091732649117876256),(1203,210014908956727),(1204,210015110283319),(1205,1139547610023633106),(1206,495447640218402848),(1207,549499631839871008),(1208,14496817288),(1209,243207025671061508),(1210,2629943),(1212,104464276209806),(1213,16577429685),(1214,122056462254222),(1215,3137905),(1217,262470492037476332793191841836),(1218,1657386792661942313),(1219,12617949331),(1220,3579082725450399875080),(1221,1153060609606779061),(1222,12986944723789992796192),(1223,118759336509492),(1224,11275608104),(1226,139102718173394),(1227,2031777),(1228,12617965749),(1229,105015844151461),(1230,3416373),(1232,140754468692149),(1235,30528992889958886600376340),(1236,118761551708365),(1237,8818588598565325815944),(1238,16980041909),(1239,3137857),(1240,3514709),(1241,1319008),(1242,117661570228367),(1243,15101264008),(1244,1013428677844189343),(1245,210013231210558),(1246,14161469606),(1247,210013029646387),(1249,15384967400829514850324),(1250,131957436039345),(1251,4169459608299785142320),(1252,4612194985665198800944),(1255,1126021967399051411),(1256,126045754128802428943106068),(1257,14094852755069543628822),(1258,118209782366374),(1259,14429741110),(1260,270246217567748128),(1261,1603336999258464292),(1262,563000534983172128),(1263,270246217769025556),(1264,208915598639164),(1265,14496825353),(1266,136904768676053),(1268,51180065060858213260039120084116324393),(1269,4612235516961863745596),(1270,123314344747336099095494722),(1271,1477242804882448401),(1273,170427993702438),(1274,2213857015965065461796),(1276,2287612460464636952584),(1277,1107986125795115167),(1278,1008928926440472731),(1279,67707742001203571661725838),(1280,1540284404713799750),(1281,1139547611433148648),(1282,1387154318989631508),(1283,277332120402534598015944507438),(1284,3449175),(1285,562997787882020919),(1286,3449161),(1288,3579091732649788833800),(1289,4501428926438655279142),(1290,126037453485803870320500804),(1291,4612100396326377136148),(1292,76171182117838041390874820),(1293,76171182140357687318487176),(1294,3449129),(1295,72845455265533977341075592),(1296,1153058410315129045),(1297,37783433354953239219011661),(1298,210564866080828),(1299,1589839396126556220),(1300,37783433305410893599178784),(1301,1387141674270367780),(1302,1603349094557589540),(1303,12282405028),(1304,136905372786913),(1305,8818584112558756855967),(1306,139102919516319),(1307,9224371956933029675167),(1308,202863922249760),(1309,1396149973036736550),(1310,2695489),(1311,13134536697924198768681),(1312,1121527164602982497),(1313,8191174119527472685198),(1314,1121523316177813670),(1315,4612122915425703395350),(1316,3514711),(1317,28412966863738020437499911),(1319,10920927384338698674214),(1320,140754200363062),(1321,136903493566660),(1322,1711436585461653596),(1323,170427993727014),(1324,37783433377473435774976036),(1325,13134568224770857803817),(1326,194067963543584),(1327,15436808328),(1328,1540282755446382662),(1329,2287666510258040471572),(1330,37783433305411993916112928),(1332,1108004270018969747),(1333,972895730301067411),(1334,8302034751047790600351),(1335,14020088513050473570349),(1337,1153060609606910165),(1338,1585329197751713809),(1340,1531279404817883218),(1341,1531279404817883187),(1342,1328620168083259436),(1344,563000536660877332),(1345,633901471333153050184327233708),(1346,262470492037476332793527459884),(1347,67102135280663800927486111),(1348,117658348167263),(1349,1026919676791791668),(1350,131957435981998),(1351,990895283725705376),(1352,30528956037008634526974032),(1353,15385147574503101579341),(1354,222108462866476),(1355,623994323909329235074583462020),(1357,508966136084504593),(1358,71939646596761015184359593),(1361,5132043909859618731993148339519633),(1362,16980304085),(1364,14610298737421724516418),(1365,103915996954786),(1366,15385147558010427047996),(1367,1477242804748230673),(1368,34156139337732942207516704),(1369,1477236208819634246),(1370,9261292449083476476045),(1371,9445872497403912167588),(1373,10920981453922841731110),(1375,11843318661459562856465),(1376,12148162733),(1377,3481929),(1379,9335097462319832473764),(1380,12544222866021097775172),(1381,1540284404713824326),(1383,1477234008655208465),(1385,1032513327947685111154065711186),(1386,118758464290951),(1387,972877037261029509),(1388,117661570228358),(1390,3984951637365872042066),(1391,118761551708253),(1392,4169419077553211760725),(1394,77380144799411771631329440),(1395,10920927384338228887560),(1396,1108004270019067999),(1397,117661570228391),(1398,990895282853240979),(1399,7674638263316085088398),(1400,1711436584052031539),(1401,29319919505397767626555414),(1402,72845455256526777146785932),(1403,9445746396066469306528),(1404,15385147574503235821645),(1405,963862685744357416),(1406,12138412493203059294216),(1407,115460667596947),(1408,115461003141267),(1409,117110270582931),(1410,136905708339413),(1411,9076870067985174544455),(1412,594278926303732231058777817224),(1413,1445708812874547232),(1414,9076838540031285583911),(1416,936845489248256136),(1417,1769617),(1418,70428452361209934345855154),(1419,75264155684703894810968198),(1420,136904768807127),(1421,210013365452862),(1422,1121531562649493720),(1423,136904701681880),(1424,8892371075658985758865),(1425,16980566197),(1428,12148162621),(1429,76472675441738631538278559),(1431,126458200227923),(1432,9076843046387410083975),(1434,37783433377477284535599152),(1435,1121528813937500376),(1436,136905372803172),(1437,15235195044),(1439,4612194984565083340848),(1440,1477224662806372369),(1442,125906229543045),(1443,135252212621487),(1444,127006345191605),(1445,3136315826187538694152),(1446,131951059410985),(1447,999899734335553695),(1448,77380587588826833874288800),(1449,72846082459336082153635976),(1450,990895283188793477),(1451,1080961229026295973),(1452,135252212621474),(1453,9298239956233342033961),(1454,490277454196684836151487430791),(1455,1139534415280120018),(1456,9076870068535266418886),(1458,972894631594369157),(1459,93096364764195250093072404),(1460,1130533264211607716),(1461,1135032458745126981),(1462,125355601207437),(1463,136901949841589),(1464,14430150852),(1465,136901949841586),(1466,1441214007192395808),(1468,9445854490153905987752),(1469,118209446625427),(1470,118209647952019),(1471,118209647992979),(1473,1139547611097129129),(1474,4612122919274463871008),(1475,436899197338763296),(1476,1396163717401862163),(1477,1531277205727518788),(1478,1585320401255964704),(1479,1080994217999442092),(1480,12101573072442370629649),(1481,1117015317564457119),(1482,1720545485649223727),(1485,1026940575633997924),(1486,999908531435200647),(1487,208924121587772),(1488,1711436585461653564),(1489,1026929026667749508),(1490,8412706206641659805856),(1491,30528513261094473547677716),(1492,972895730905170079),(1493,208915598639163),(1494,1441212910029635616),(1495,1117014218254229710),(1496,1720550987703746607),(1497,584377824689863841435209760933),(1498,210013029539887),(1499,307042983687519092713074475052),(1500,13134568224769045602309),(1501,26296571794562482562048004),(1502,195720251220004),(1503,1187976),(1504,1139548160517742780),(1505,25636462686),(1506,210013029621815),(1507,7748142940296344128765738736795692),(1508,136905372737705),(1509,238052656504864),(1510,114861087508179586625601596),(1511,108312969494662),(1512,1333088032240345093),(1513,2150175606465360032561456377667590),(1515,118761684983879),(1516,1783487032539594798),(1517,195720251220036),(1519,72845418376549429549342860),(1520,2271899778577775274351287710793772),(1521,1837530228068040750),(1522,1819512527466668073),(1524,981902380337037398),(1525,3579091739247529984008),(1526,3579091732649654616072),(1527,549490835746947104),(1528,1531274456948449348),(1529,139104865722574),(1530,9335115471767049961634),(1531,1477236207812411397),(1533,32039855016569794759639046),(1534,1715930838434857028),(1535,1657386790648406055),(1537,210019539468371),(1538,7674638256168252850309),(1539,1026939476592181380),(1541,8892262976071775912072),(1542,9445872508951535780027),(1544,107606942186586264648056868),(1545,4612122919274463854624),(1546,8412697201091874013390),(1547,14942340134597927993410),(1548,14610298741271156064322),(1550,136903963369685),(1551,1441214009675595793),(1553,136901278040116),(1554,126035128889805808591347780),(1555,1878060425020194884),(1556,1080983771162443888),(1558,609136625549358428175966994566),(1559,29319919527918515347783700),(1560,71335183677961894706446504),(1561,4612181467719021535264),(1562,990904630581133457),(1563,9298280544712867446997),(1564,99517749117090),(1565,4612194980717128228900),(1566,1603350193599430733),(1567,126457663250599),(1568,202317723713553),(1570,99143944872889204607582214),(1571,1932099771653857362),(1572,136904768684247),(1573,1117012568382750917),(1574,1711436586065690677),(1575,17181909207),(1576,1585320401456857105),(1577,123709890871443),(1578,1139547611433017560),(1580,139104932864183),(1581,1139534415280120004),(1582,9445872513900143747292),(1584,1040457421293019305),(1585,93702007797182400056147986),(1586,8892375604549394137252),(1588,29319919527919614859411478),(1589,1108004267871322247),(1590,118757994406021),(1591,1139547611433148632),(1592,999917878961578119),(1593,508966138031079441),(1594,136354543149262),(1595,34156213124709237045723168),(1596,14496702597),(1597,1049447026616762533),(1598,1026920232789540996),(1600,8892375604550803300525),(1601,140754200436967),(1603,1121496924476006559),(1606,10738606213),(1607,262463237929061735117369688068),(1608,1121526065091354820),(1609,1121523316177084485),(1610,3691814546196360548097185681571974),(1611,3468379745758919294984),(1612,140754200355045),(1613,262472003526792244406432153644),(1614,16980025508),(1616,209461126332464),(1617,9224480049372071608498),(1618,1387141674270367764),(1619,170427993702422),(1620,15101264031),(1621,233650919079944),(1622,1878051627853299780),(1623,86871083065377),(1625,1544788004340949014),(1626,135252212498579),(1627,70126147164355531113824388),(1628,170427993726998),(1629,1153045214564942040),(1631,1387177408264028196),(1632,74357830281905344559440047),(1633,1441205211233591313),(1635,123709823819986),(1636,1139547611097399511),(1639,125906699329705),(1640,1843416),(1641,141302277578865),(1642,2040033),(1643,75264709041990660989051047),(1644,1108007568822436055),(1645,15385147560759206117436),(1647,15385134050509878386741),(1648,3579082718850914066440),(1649,1040450275608510662),(1650,9335174030110970544343),(1651,14564368470),(1652,1153058409979633880),(1653,626467786025566774630070681732),(1654,8301967182757513920671),(1655,1950091627557437460),(1656,1153058409308528856),(1657,1117015867253227680),(1658,1013428677710028996),(1660,136905775038518),(1661,120960776315027),(1662,990910677895086213),(1663,1873550777609060432),(1664,1121522215793623092),(1665,136904701567145),(1666,484580037223544979833145699940831188074540),(1667,175936356466736),(1669,136903760986196),(1670,1135039063399170237),(1671,140754200477909),(1672,9224385468831423414426),(1673,1121528263174127700),(1674,19948973304261589440970756),(1675,262463237744553761983627837444),(1676,139104932864215),(1678,1153060609606721597),(1679,14161453220),(1680,1071984270166646950),(1681,74961518311344329976971423),(1682,1134986279256858705),(1683,1585355586030764112),(1685,1540278906819895303),(1686,51177306242105847302383458256748167174),(1687,140754200363233),(1688,118758598508689),(1689,71335183677961894102442152),(1693,139104060399804),(1694,4169459609949992108080),(1695,1657386792662081584),(1697,1720435537305329726),(1698,1008926177124515936),(1700,120957017620541),(1701,14905446627756126642217),(1702,1477234009930588228),(1703,11363649242107862130708),(1705,1153060608667254963),(1706,999917878961766535),(1708,1384593),(1710,119687567288493311217205314),(1712,37783101282034714451288105),(1714,9076870067985173766183),(1715,13134536681430517702697),(1716,1153060608667295932),(1717,1843415),(1718,9076870067985174806567),(1719,1071983720276615337),(1720,1720443783642538046),(1721,117661570228361),(1722,10920927384338698674184),(1723,15975335260535115816968),(1725,9076870068535266394247),(1726,1711436585126027349),(1728,71946493676245762537683182017566621702),(1730,3136189716049103593478),(1731,11806154924345126027285),(1732,67294642003055619153375597895260454950),(1733,139104798572757),(1734,1333156202632519688),(1735,119989097627488584571437060),(1736,15385431333716292763733),(1737,119989023840511190087385094),(1739,17614319690372888063741565640026431525),(1741,14094852772111974023247),(1743,1531279404482338836),(1744,1711436586065633325),(1749,1711436585125773371),(1750,13577884562641187070032),(1751,210014909087799),(1752,2150158273491163044394182490865668),(1753,208915598762037),(1757,14905446623357811671084),(1758,208915598770235),(1762,1333091880732368901),(1763,227057339187255),(1764,118485651037942217458122758),(1765,1387137825308483604),(1767,15053097165180512075842),(1769,243207025469734916),(1770,234199826416320516),(1771,10921224648302719737864),(1772,7305658338148032249991),(1773,119688268305299409180672066),(1777,139103052849248),(1779,1085497268072390852),(1783,1135026966690889852),(1784,126458468614348),(1785,1085493419445690537),(1786,1482915),(1788,882795696649994373),(1789,114859316620739711664037924),(1790,9150670551779823460556),(1791,1819512527668027438),(1793,1318928),(1794,9445872506202152616098),(1796,13134644792563807584292),(1797,1040457421158785193),(1798,53199193144132843315757192),(1800,76472675441733133845913745),(1801,860288145685758111),(1806,1044962120432017577),(1808,1720442135448633391),(1809,999920074294026387),(1812,1000371018179327175831755505717),(1814,9187518997881305768098),(1816,2150145887743171664255145149112326),(1817,12282306723),(1818,2535563671855448907461402672087084),(1822,609139043437913678974176051366),(1824,1589832798251384880),(1825,140754200354985),(1826,945861454095721041457677320244),(1827,4612140932572992127036),(1833,436896998315450390),(1835,8191151602079091646606),(1842,990912325283471500),(1843,1724986965352947794)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695792 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ea0c7c0590b89 0x5a428d83e50b9a 0xca42fa827d0aea 0x29844b389bf0c72) (w 0x1c4c36d88fd124a 0xfa409884090e3a 0x88c0fd82d711ba 0x41446588d509ce)) (q (w 0x50c30c85b10056 0x113c1ac413186de 0x16438c865d1586 0x10745fd8b4b0812) (w 0x9e61f480bf0182 0x13ea0c7c3c3031d 0xca42ba83e510ee 0x23f449284230c6a))) (q (q (w 0x5b45fd84090e26 0xa0c11d85bd02d2 0x9e412b8b8904fe 0x182446a8131093e) (w 0xb5c44588dd07d2 0x16c425c81051196 0x88c0fd81430c32 0xd2a015c36f0056)) (q (w 0x19ba082c3450d36 0xae1b788dd0056 0x1ab2098c0dd0215 0x920a1c6af13a2) (w 0x1dec3574257935a 0x2aec3438dfe84f3 0x17c5ae434985aa 0x1f7c3df8117011e)))) (q (q (q (w 0xf241e58c290e8e 0x34ec22f848f17d6 0x75c0f183290c56 0x1642e98167192e) (w 0x9b45b680210622 0xb2464e89871baa 0xb5c43980c104aa 0x75e32b862f0936)) (q (w 0x1eac188c2c91545 0x2b844c8895108be 0x20d4410882d05ae 0x75e32b849b03ae) (w 0x18bc16b84950d3d 0x165408e87aa86df 0xb5c3e4882f12a2 0x75c1b788351042))) (q (q (w 0x75e20d849b0cae 0x1abc5c48dc50175 0x117c4968a150da6 0x95416489b3110a) (w 0xdbe41588b5061e 0xdbc16b8495116d 0xb5c32b88bd0446 0x95c0eb882b10ba)) (q (w 0x23920ebc02b004a 0xac42880f90326 0x16e46e340f9906e 0xc3c53c89610e26) (w 0x2cc42d3862a8327 0x22342e685d30bae 0x2db406c8271156e 0x64c22f80fb01ea))))) (q (q (q (q (w 0x45c01081470196 0x111446a8dd50592 0xac1f484010836 0xb5c43980c104aa) (w 0x26b443487e10936 0x232c45f883701f2 0x32b4357419383ae 0xc4418b8dc508be)) (q (w 0x25443e0811d1baa 0x232c0c988e50446 0x30412a802b07d2 0x1f8424d82d710e6) (w 0x20dc07c89ad10d2 0x3ea0c9c1d7117e 0x1404191848f070e 0x157c46a851d09ce))) (q (q (w 0x1f8408b82c90802 0x30412a8dd50042 0x21a416b88730056 0xa5a12bc9ad0936) (w 0x8c12b88e50446 0x3040c98dd50052 0x26b443482d710e6 0x22fc24d80f904aa)) (q (w 0x3e601581d7106e 0x307a0c9c2410335 0x75e08983cf1616 0x2adc30181e301c9) (w 0x1372072c9a10c5a 0x18c407c41e387a6 0x3ac46a4025804a 0x2c6c27a40eb804a)))) (q (q (q (w 0x1abc35688fb124a 0x121c072898a8483 0x2ad45e040e58592 0xb24243878501f6) (w 0x3e449f80e50c82 0x290a072c0eb004a 0x14f457242579cae 0x14f214bc4830efa)) (q (w 0xa5c27084db07ae 0x1e040674297823e 0xc5e22c84f08623 0xdbe08d853d09b9) (w 0x1fc1b783d30f05 0x18b407d81630ad2 0xb244d081bb156e 0x3ac40c848705ce))) (q (q (w 0x39401280f9023e 0x1cb2173c0250fc2 0x1c0431b834f0bfa 0x1ab435a8949124a) (w 0xa40118dc50d5e 0x7ec1f488731776 0x1f62b5807c86df 0x238c1bcc7710dad)) (q (w 0x8ec1e6854904fe 0x2eec13887c10a0e 0x840b18073006a 0x37121e1c2551116) (w 0x10745fd80230cce 0x146a1e7c0ad1776 0x2b0c4f743d39646 0x108c05387250f82)))))) (q (q (q (q (q (w 0x13541e983290096 0xf4e32088e5024a 0x136404e838100fd 0x7fc1e783d30196) (w 0x2340c1891f0416 0x7241e1888d0076 0xfa420084e700fa 0x36407d80e51032)) (q (w 0xb2409280f501b6 0x127c24981fb090e 0x21a416b87e106de 0x88c0758255135a) (w 0x222c41b864111ca 0x182401584b911ba 0x235401280f905ce 0x18f46744025804a))) (q (q (w 0x390c46781a28057 0x24bc5e1407d804a 0x22e446c849b0792 0x940d185390a76) (w 0x12da03ec07d0c7a 0x14b42e381a31bc6 0x2f242218d2f18aa 0x106c03e84b90c7e)) (q (w 0x8641cf407d804a 0x704012407f843e 0xc8a012c07d11ba 0x175c146407d86f6) (w 0x2ecc0ce408d8b92 0x35cc54e40e589ce 0x3ae0e285811026 0x3e60da82af1a59)))) (q (q (q (w 0x5ca0e0c3f715fd 0x3904262403f807e 0xdbe1fb899485cf 0xa3a1c0c2af17c9) (w 0xbc209cc139026e 0x99654a82ef04ca 0x4e62f281390b51 0x12b41e1c08b0219)) (q (w 0x4341d280a6879f 0x38cc3c743d38116 0x7fc0e4442382fa 0x113e3fb82c2888b) (w 0xbbc179821f1529 0x13561bd8324892b 0x99424a81b11bfd 0x1aec34c811484cb))) (q (q (w 0x15d4583841e892b 0x291227dc63911f2 0x87c1ab45959c7a 0x160c28d45a7856a) (w 0x16c66b983e48b53 0xbfa2e4c2210335 0xc641b68019003a 0xc2c6d845e9863e)) (q (w 0x2f62185c34f069a 0x10944ae88570732 0x180e3288dc8884b 0x26e04d867d0e81) (w 0x257421081f911f1 0x33c44124425884a 0x66a30cc63f087a 0x1b544e9462f9b0e))))) (q (q (q (q (w 0x126c16b8cb91966 0x23f449284248c63 0x10f40158618884b 0x18ee2ba8c408c33) (w 0x18be37686b70c5d 0xfbe24f83ef0841 0x3a4326867f0179 0xfc61f8893c817b)) (q (w 0xcf2326c1191c21 0x2b405e433d8052 0x18c419e80c1017b 0x5ac51d46578446) (w 0x88c4b2466785ba 0x89c3d5466f8792 0x15c32c467d8446 0x1a1e04280a08cff))) (q (q (w 0xa02346c43f19a1 0x1a3445f42818182 0xc0c17f84108d33 0x64009801d06da) (w 0x1384096847707ae 0xf5e320843f08fe 0x2f8a208c7170ef5 0x11040664477873e)) (q (w 0x1a6634c89b30d37 0x151a34fc0251142 0x193c34f46ab92a6 0x193e0128699112a) (w 0x17ca358c23d0a8d 0x147407246b596f2 0x43235dc55f01cb 0x2241e9810713fa)))) (q (q (q (w 0x1b562f08cf887a7 0x317237fc40f0a01 0x15fc20785e90c02 0xac2af8a411922) (w 0x180622086b4881f 0xa5e21f82970fc1 0x13d60a3831309e9 0x25aa35ac5d116bd)) (q (w 0x3f621e847f01fa 0xc8a382c2350359 0x151a385cceb06b6 0x97a388c82f1a3a) (w 0x84c17847179bfe 0x2f1c2fe85648e37 0x172602d85c88e5b 0x72238dc2d90e35))) (q (q (w 0x152446d472f845a 0x1d660ec82388e97 0x3223b1c2030a25 0xc4c448477980be) (w 0x1e14475477d80b2 0x17944fd477f891a 0x1e3e10d82f28f0b 0x15f23bfc1230efd)) (q (w 0x14d22bec63303f2 0x4f4283850909ce 0x16640cd83070a92 0x896112805b1682) (w 0x36b229ac0bf1b1d 0x14023ccc5390a76 0x1e6e1ef837f06f6 0x144a07cc23f01f1))))))) (q (q (q (q (q (q (w 0x32a3d3c51115d6 0x188461847af9662 0x13fe27f82708f8f 0x23542208d8b04d1) (w 0x20602c80808fcf 0x2fc0fd83570336 0x195c11181430182 0x126c0a282d70c62)) (q (w 0x22dc46788c311a6 0x18f4417884901d2 0x50e01287e711aa 0x50c46a845d10c1) (w 0x1d4451689668287 0x195e36286cb124a 0x1c442e8861d0825 0x51411e85490cae))) (q (q (w 0x29cc2e889948c3b 0x22dc461849b0c3a 0x18f42208849105e 0x21840a185330a62) (w 0x14c431e844106e6 0x12da0a1c1430a66 0xdce21f847f0d6a 0x50e0a1859711a9)) (q (w 0x188c20944b78b36 0x11042f885cb12f6 0x235425b863d0a62 0xa4426241438286) (w 0xcb46e9429180b6 0x14ce590864c896f 0x44c11083cb0521 0xfc15a8a7c8523)))) (q (q (q (w 0x66c52782f305a6 0x1c6c35b814505e2 0x14cc3f0403f8dda 0x105c5d180f28c3b) (w 0x17c44683f701b2 0x47424680c900ca 0x51414887c10fc2 0x195e24d88371196)) (q (w 0xb5c43487850fc1 0x164c42846b59032 0x9a232bc8bf0cae 0x18f40a185230bba) (w 0xb3c14547118cae 0x44402a8bec8517 0xf2424d80cd019e 0x321c4334785860e))) (q (q (w 0xb0c47f87df05ae 0xa443df877f055a 0x2054464884f028a 0x17642e885930f0a) (w 0x123420c8307132a 0xd3a3c2c49b0882 0x219c1e08a570322 0x1e746438d4d0e5a)) (q (w 0x1dec3ef86d30df6 0x213c3bf82ad0586 0x2d3446c88151192 0x1e1411182130436) (w 0x17442c980e90936 0x106418389950bb2 0x34fa0c8c441091a 0x1db45278345161a))))) (q (q (q (q (w 0x1cb61e486af0df6 0x3323bfc11d0199 0x11040c887859322 0x64632b87110d32) (w 0x18660c886190285 0xdce0c8841b06e5 0xdcc0c88619052d 0xc4598886e852f)) (q (w 0x32c20985d50b96 0x50c62d87e1023e 0x190429b881908fe 0x64421f8619052e) (w 0x6e4157825e8287 0x5c468a86a5029a 0x2e2413f80c10292 0x8f436d86cf1476))) (q (q (w 0x5c61878c248293 0x133c0c8c4530921 0x2a407d80f106fa 0x23641e48798852f) (w 0x114e21d86de86e7 0xc3c05885c3134d 0x124c31c40b1828a 0x124614481c7059e)) (q (w 0x124c467850b084d 0x30fa267c53b0c72 0x10a421584b1018e 0xb3c14687db0bb2) (w 0x1dac4928491099e 0x332445c86df06e6 0x10ec2f3853b18b2 0x10ec2f38cd6899f)))) (q (q (q (w 0x2f6c187889a8caf 0x2c7c58a88c507e6 0x18e43ce88fb119e 0x10ec2f385f10a76) (w 0xa1e32b8287059e 0x109c36f850b119d 0xa1e21d82870926 0x12443ce89031b65)) (q (w 0xa1c14782471096 0x14ec21d84cf11c2 0xa1e43188dd0bce 0x101a248c57f16c1) (w 0x18f420744cf940a 0xa1e14388aa881f 0x18d232bc16b11a1 0x1b3c49287970b1a))) (q (q (w 0x8f413083570d8a 0xdd42ac42618bee 0x1444028818686eb 0x11cc65d40518a26) (w 0xb8e10582e28b1b 0x1a6642080251085 0xbd65f4802505e9 0x1c4624e85770c71)) (q (w 0x1e6615c82b11935 0x3523f3c64b0c59 0x17dc32947ff8576 0x9442c465385ae) (w 0xf34112481390b6 0xe7c3af855c844b 0x17843fc8b588abb 0x215e52088969047)))))) (q (q (q (q (q (w 0x2e42437c51f0a09 0x45c3e84873941a 0x24a43a14877819a 0x194165807510fb) (w 0x1f44064813900be 0x126c14887b31c06 0x22540a288771a16 0x225c3c388a318b2)) (q (w 0x210429388270a3e 0x220e291889f1046 0x22262f086490bd9 0x182425c85891106) (w 0x1dcc1058d20915b 0x21f23b9c1bb0302 0x4e403a805f00ca 0x44c06487d10f66))) (q (q (w 0xfc42b487d8222 0x131417387410aea 0x88c1e482c310fa 0x38b441388ad1146) (w 0x1fe444d841b0936 0x1dcc411884104ea 0x114c449403f9106 0x1f4201fc883007e)) (q (w 0xfc44a84431952 0x77c0ce8896807f 0x15443e854915ce 0x240c06482ef025e) (w 0x1e7408b86ed0d6e 0xb3c0b488f30f4a 0x342c24d828d051e 0x10ec3fc84cb104e)))) (q (q (q (w 0xadc3e8813910ee 0x28c444a858f1146 0x208c420803f113e 0x1b3c4f4412f8bc2) (w 0x15d42ce880b0f4a 0x4bc11d85d70fd2 0x220c2f082b70bda 0x208c420858f1146)) (q (w 0x209c6858a31112a 0x1fe401f889f0996 0xfe44c88770876 0x286a097c2b705d9) (w 0xdec2c342e78062 0x15cc2d944cb86b6 0x2c42df87dc8ae7 0x208e2948cb68b0f))) (q (q (w 0x197a1b6c47506d9 0x18243c388050a3e 0x205409d8135037a 0x197e21d8c48837b) (w 0x148c29381bd0e55 0x5c008801b1012 0x215c6fa87ea90af 0x4d464e48578cbe)) (q (w 0x6c58f876090ef 0x362243ec0170022 0x2dc2dc854d0cae 0x353c51f84f7067a) (w 0xc3c396899d11f6 0x37fc1578aa50ff2 0x51416a86ab056a 0x2024293872b0446))))) (q (q (q (q (w 0x200440a887d0e66 0x4ec68c8c6f0be2 0x10ec2ef880f0fe6 0x21dc00f823d05ae) (w 0x275c00d8011002e 0x2b6227bc857103a 0x148c28b85130afe 0x4ec09b88090bba)) (q (w 0x1fce00b881909ee 0x4ec09b8017162d 0x186428f85948ff3 0x6f440e80250e86) (w 0x20242ee87f90e56 0x1ff46fa801f0fe6 0x4ec09b881909ee 0x5c008801b0386))) (q (q (w 0x5e2af819c8023 0xc9200dc48506d9 0x1c2425141378bd2 0x6f602b81b28277) (w 0x141a0e1c9a90649 0x2e4005436d8ad2 0x318a005c23d016e 0x2dc6c944a387da)) (q (w 0x16561d1833a89ef 0x33fa26bc4d71a7d 0x18661e4846902e2 0x1c26184855111ed) (w 0x136a3f9c4810831 0x120421847f988e2 0x1ff621c89b88863 0xc04215843b1119)))) (q (q (q (w 0x1d82404c0110606 0x18b2404c8090bc6 0x1842227cd53089e 0x11b4384462d88ca) (w 0x144410385848e13 0x10cc20a42078a2e 0x205623484c0901f 0x81a42bc45f082d)) (q (w 0xc142c485dd0a4e 0x1d8400883630602 0xa96152828c90ef 0x4417f830314a5) (w 0x21f417a82a490fb 0xd8c1ae83691012 0xc0c2f082470bb6 0x2e6a152c3050022))) (q (q (w 0x220e2a4854b1922 0x22b62348cd51a89 0x147c39983e90a86 0xc0418285dd185a) (w 0x1d144418877054a 0x21f43a182ff05ea 0xd741b1880917d2 0x1012462c01106d2)) (q (w 0x13c43a989b1115a 0x1ccc18788c50b72 0x17744418c2d0a3e 0x21dc18082ff060a) (w 0xbd43a28be907d2 0xd8c1ae83691012 0xa9443e87430022 0x77c54742a58ec2)))))))) (q (q (q (q (q (q (q (w 0x1caa0efc1e70a0e 0x1d1437087870346 0xd8c4048be9004a 0x7c008836906ba) (w 0x147c50c46e1854a 0x16243b086e11736 0x2fa401282ff060a 0xda41ae83631012)) (q (w 0x149c58242ff8022 0x1e1c3a246e18bba 0x81c28f87330286 0xc142c487610bba) (w 0x1d0c152801f0602 0x2fa443b872b05fe 0xda41ae83631012 0x1fca00fc88d0022))) (q (q (w 0x12a421442ff887e 0x16ec2dc8adc860b 0x17c3a4435d8c1a 0x1a43a4436380ca) (w 0x13f420a436980c6 0x16ee13984fd9352 0x26744818af10a8d 0x1cae08987308c1b)) (q (w 0x1cc64ce89031bf5 0x3f621e80fd1049 0x1d0e4a488fb1821 0x70e22081c314a5) (w 0x12423a4c59d1921 0x88c69f47538662 0x202628f890e8fe7 0x27a412c0370831)))) (q (q (q (w 0x33621d4c0a90752 0x88c26b4877895e 0xf2c585872a90fb 0x4be111812e9107) (w 0x22b624c83bb15e5 0x17a2407c3f3101d 0xc9c21584510756 0x13021d5c5e307e6)) (q (w 0x4a462c34517ae 0x1e22463c48b08f2 0x45c711478989ce 0x3cc39180fa91a3) (w 0x190c29485f28e47 0x23c62528cd891bf 0x104a437c4e710dd 0x7f46ec48f788f2))) (q (q (w 0x23fe04289ff07a6 0x246e20984d30199 0x33463d84d30831 0x246c2ec8ac104de) (w 0x246e24d8c1289a7 0x25a248fc31919e9 0x1a5408a4929944a 0x121403d492d8372)) (q (w 0x16fc2a1407b86be 0x186c3c8874f09e2 0x24ce2918848925f 0x15dc15882b91c69) (w 0xb5c11189c90ca6 0x24e62bb8e34926f 0x262207ec63f01f9 0x16e4613493d80b6))))) (q (q (q (q (w 0x152c2c8892b0eda 0x1a6437088489257 0x2c1249fc8530836 0x21244a5c5dd0a3e) (w 0x106c34c893f0286 0x2a34690469990a6 0x340c424493f8ee6 0x22424a9c6991086)) (q (w 0x212c5458a79037a 0x21020dec8470efa 0x15340de877d954a 0x25245068a41108e) (w 0x1cdc39c85750aee 0x214c2638c771562 0x254c40f86991086 0x6f24aec84f0792))) (q (q (w 0x1cdc4a4874d0a9a 0x2a2c42383c9118a 0x13041f38ae8837b 0x2b0c4a4873b14f2) (w 0x290442381bd0df6 0x210c2ef85750aee 0xf244a9881f0d32 0x1f1c30f8cfc837b)) (q (w 0x3244273851f064e 0xc1c545849319e2 0x283439e88c50982 0x6f44c2876f0eea) (w 0x44421d8aa51082 0x210c42987eb12ba 0x213c11183c90d32 0xbc20dec953103e)))) (q (q (q (w 0x20ec16b8639097a 0x187e28f843b0dbe 0x22443d680550fc9 0x187c4208a8b155e) (w 0x2494506843b154a 0x1ddc3b5876f0dda 0x1a644218853130a 0x254c40f82230792)) (q (w 0x224402b832e8c3f 0x210a3a6c3c91566 0x13123b7c69906ce 0x2b0c376873b175a) (w 0x1bc43a647ad8e06 0x11842338a8b0d72 0x1df4423884b107a 0x15dc520876f0f5a))) (q (q (w 0x214c0de861f0aea 0x88c1e486991086 0x6f64a9881f109e 0x210c0de843b0055) (w 0x6f642488530d32 0x252447d81d30fb9 0x6f60de8c2283a7 0x140c282838505cd)) (q (w 0x2494722415b82b6 0x186426088470e6a 0xf240de85f708d2 0x11a41f48c2e85cf) (w 0x1a6651384c08c3f 0x2cc15446f188d2 0x1d3612186568167 0x21023b7c4f50365)))))) (q (q (q (q (q (w 0x8742cc42e785ce 0x1df62df8bfc843b 0xaa42ed845b0c0d 0x116e06d80f08553) (w 0x5722edc2510169 0xeac20a47ad924a 0x1d4a1d5c3f30826 0x15846f347538bc6)) (q (w 0xeae00783aa8f8f 0x33623f5ccd510a1 0x20ea462c5df0876 0x254e0de85e102ba) (w 0x1d4a4aec3091591 0x1bdc19747538a3a 0x15f62be863692c3 0xcba343c05f0d0d))) (q (q (w 0x25961a2834f0082 0x1302354c1190d51 0x10124b5c49d0776 0xcdc67149778366) (w 0x26062f38cb492f7 0x203c4d48451026d 0xa9c5b280e7183a 0x10d41f988510bbe)) (q (w 0x10a209bc435131e 0x11e451b49858bc6 0x262e23c8e649313 0x2f324c9c2d71985) (w 0x16124cac8fb1206 0x3c03d499f8416 0xe1c191400f824a 0x764222407b806a)))) (q (q (q (w 0x24c083429b8536 0xa4e12680db0526 0x3ac1ad83a30ae5 0x1c12075c22b036e) (w 0x2b413141b780d6 0x1b5c3658cb918c6 0x1d1a222c2d7047a 0xc741b64573803e)) (q (w 0x141a1b6c1630026 0x1f22283c163063a 0x179410247058446 0x209c01288288e8f) (w 0x20e43f988c09347 0x17a428049a591ce 0x228401288b0934f 0xe2c1c38c90935b))) (q (q (w 0x198e3318a608717 0x12ca4cdc24d1335 0x5a4dcc35b06be 0x1e2af8de7000e) (w 0x333c28981791555 0x149427381590f8a 0x27062e18d2a937f 0xae417681cf0c1d)) (q (w 0x23cc0fc8956839f 0x1a3e34784089397 0xf3a462c4af1189 0x147424843cf8242) (w 0x26de21f89b68923 0x6da4c4c3f51311 0x14e42ae41b78a5e 0x11de29d84768abb))))) (q (q (q (q (w 0x22b2265c3850995 0xc3c3a148ad8656 0x27362f2828e8e87 0x2a441c1131105) (w 0x62c112400b81d2 0x274671086be844b 0x185c398854910a9 0xadc48183070806)) (q (w 0x1c1c0f3872290ab 0x144c0fe80508e0f 0xf441db41fd8b66 0x275e009857293a7) (w 0x139c70581590579 0xd6424f857c857b 0x16840d7457d8ed2 0xaf44df85030062))) (q (q (w 0x16862738e0b02b2 0x225a2becdcf0af9 0x26323b4c8a7004a 0xb2407d498d8782) (w 0x7c40ca49bf890e 0x197c21d880883e3 0x56403e81fc9013 0x67427385e302c6)) (q (w 0x244203ec51d1bce 0x12ac3ec41fd8a52 0x37c425387d89223 0x10f4243812d09b6) (w 0x9444c88d50c7e 0xf4407e49e79152 0x279c266858d1be2 0x235421e863f0ff6)))) (q (q (q (w 0x3f645480251132 0x3f4270811b0fb1 0x235421e84870c7e 0x3f645480251132) (w 0xe8c3fe44cd9222 0x46c51a84d91be2 0x121e07e84870fb2 0x121c25484a51be1)) (q (w 0x35542ca448781fa 0x46c07e8a6d0ffa 0x121e24384cd0fb2 0x3f6243843901f9) (w 0x175c1268df30391 0x4c608b8130890f 0x1fe2266c45f1a91 0x23840d1458d894e))) (q (q (w 0x4a60948d308b2b 0x201a3fcc8fb13b5 0x178410246078c0e 0x12845fd47fb837a) (w 0x2e9c4ad44a1893e 0x279e06e8d109223 0x2dca4f4c6ed1325 0x335447449ef849e)) (q (w 0x2aac06d80f693e3 0x1bb419189931c06 0x32440ce87a5006e 0x32042ce86390392) (w 0x139c64185750b02 0x126c200881d1482 0x27c446087e305ae 0x82c4ff40f791d2))))))) (q (q (q (q (q (q (w 0x2a5a048ca8d0122 0x81c616835b001a 0x45c04849f789ce 0x147c52084e713ee) (w 0x177413a84010836 0x27c446087e311d2 0x2a4414289ec93ef 0x2dac1e4895b0006)) (q (w 0x126c1f4888f11c2 0x51446689f11182 0x235c2c489f7119a 0x27c4460849b1496) (w 0x214c11e883907d2 0x27de16a8dfe850b 0x344fdcad91859 0x2f4c2c349fd8646))) (q (q (w 0xad4168458794f2 0x352c0ca4a0591c2 0x281451586cb0d66 0x223c47080b90cb2) (w 0x23f424d83f0940b 0x230405b82630d8a 0x2302507c23d13e2 0x298250ac9f10936)) (q (w 0x26c4203846106a6 0x98c36286cd11fa 0x23041f488e112b6 0x283c50a823d13e2) (w 0xf942ba8d4286a7 0x23f44928a610652 0x23a429189f11182 0x1b1438b495b942a)))) (q (q (q (w 0x8f4470827b12b6 0x1b3c38b427b82d2 0x196413d88f50e52 0x5b40b583530172) (w 0x285411e888f11c2 0x9ee42988d7141e 0x1acc12f83810329 0x9f436986d7133a)) (q (w 0x238405c8a050cb2 0x9ec1a9823d111e 0x8f41f48a4b141e 0x214c14288e7142a) (w 0xe144fe427b9072 0x139c0ce886f0afe 0x4f40a288cd1482 0x235c2ee852304f6))) (q (q (w 0x106c429828511ce 0x23a44f888c10802 0x27ca13dc2751072 0x16f42ff86db0cae) (w 0x2fc56586630e52 0x249426f42859ca6 0x29e454887130782 0x1974142832b13da)) (q (w 0xb5c1f481470282 0xa1672980bf0182 0x2a443ce83c10af9 0xd4e1f489ed0e86) (w 0xe7c271857507c1 0x5a40b5851707ca 0x197402c8197113a 0xfa4194832b06a6))))) (q (q (q (q (w 0xa1472980bf0182 0x1c842dc87f886a7 0x9041a98acb0cc6 0xb5c4668b6b050a) (w 0x230444788e101ee 0x177413d883913e2 0x285447485230b12 0x19cc0cd40f791ae)) (q (w 0x2dac1428a910482 0xf2434e81fb119a 0x394c16b80c1017e 0x223c47082230936) (w 0x20e44f888c107d2 0x3dc47388d711d2 0x23a429188d681ef 0x3dc3fd886a8337))) (q (q (w 0xad43c7427b91d2 0x22b438d8b8d178e 0x23f439a87290dda 0x25244ae8a490f46) (w 0xfa424d88f50e42 0x2a5411d80d4850b 0x35647082ed0e1a 0x15d45278a411199)) (q (w 0x37fc6a181f711ae 0x23a447080d505d2 0x20e413d80f710d6 0x2f1a06ac9f11182) (w 0x1b0c06a8bb50436 0x126c41c888f11c2 0x208a06ac9f11182 0xc1c5b582cf011a)))) (q (q (q (w 0x235a174cb8b1376 0xc1c5b5882309ce 0x323417480d51a9a 0x45c14281130f86) (w 0x2b0c3d1895d0fc6 0x1bb435b86cf1292 0x1ca439087251492 0x223c470849b11ea)) (q (w 0x9544f888c107d2 0x3dc435883904f6 0x12404f40d591d2 0x624026823300ea) (w 0x2341478c871c26 0x2362f085d709ce 0x2a45e78b310995 0x34cc2818b4f11a2))) (q (q (w 0xe141c189b906f6 0x234411807b0646 0x11ba046cc8d0bc2 0x3614021803d15fa) (w 0x23345b581451222 0x44c3e187e3011a 0x100420d881d0222 0x23a44f888c107d2)) (q (w 0x9ec12a80f710d6 0x375a04fc0d51072 0x93c386828f0482 0x32402a805f0e8a) (w 0xa443e18123191a 0x17844668b6b028a 0xc1c43788d681ab 0x16c1488bed027a)))))) (q (q (q (q (q (w 0x27c446087c31a4a 0x1f8a120c83911d2 0x106c40e8123011a 0x35412082550802) (w 0x20e407b886b04f6 0x230424d809f11d2 0x1c0a04fc19b13e2 0x35623780571aee)) (q (w 0x1d4439684e313b5 0xc3c0a287191292 0x37fc0fb89a48337 0x1adc3bd8775149e) (w 0x353438186fb0e02 0x35432c819b0b0e 0x14c448880b9016e 0xfa444788e1061e))) (q (q (w 0x23a407b886b0bc2 0x239c11189f11182 0x20e44668145013e 0x35428f88d681ab) (w 0x23a206ac8e904f6 0x27c407b886b1112 0x1c8a06ac0d5013e 0x3244281807b02aa)) (q (w 0x35207bc4e70e0e 0x17c3a240d58b2a 0x176463e419b80ca 0x33ea0e1cb1f0386) (w 0x11c466342418902 0x3b4412427b87ea 0xba619080cc850b 0xc865b2802f1a3d)))) (q (q (q (w 0xba6174844111d1 0x1de21a9c6ed1985 0x30c6274381823a 0x22cc4748cd50cbe) (w 0x11c617488a301aa 0x101c1f583ed17f5 0x91c4ea44df8816 0x165601787448b0f)) (q (w 0x354459836111d1 0x347a331c2e91146 0x10a463883fb0b2a 0x347c5ad8d8c8b2b) (w 0xca429486b70856 0x13145088b6b0e82 0x11c441c8d2517da 0x197c66a88c10222))) (q (q (w 0x198c2ca849300aa 0x35445985df0876 0x31f22cac2e91146 0x66c032824b1012) (w 0x228c06a88b30b2a 0x11c6474847105d2 0x354459843b019d 0x23a423882e91146)) (q (w 0x11c63248c4e85d3 0x16562df8c3d0edd 0x229c1e5830f1279 0x126c4e546638226) (w 0xb4c6508daa8ce7 0xd0c44e469d8562 0x1d3c3b88e090b32 0x1e5c3c887930d6e))))) (q (q (q (q (w 0x17dc2a588810282 0xd0e0de88508283 0x126c08781fb1305 0x212c422846308d6) (w 0x4dc42185f7107a 0x1a740a088410fd6 0x43e1a1854b0446 0x1fac42283c9167d)) (q (w 0x88c1a1854b021e 0x1db40b88c22821f 0x4de1a1854b0b32 0x88c09b83c91845) (w 0x150a087c851021e 0x65a09bc55508da 0x13d40a384e31ada 0x5c618d84188283))) (q (q (w 0x17c218dc2330e5d 0x6f430485ef0186 0x1e92061ccd50bbe 0x147c424434393d2) (w 0x207c427810f108e 0x282061c9330186 0xd4c3a040a1870e 0x30e0618c48821f)) (q (w 0x2f1c4c18bcb0f49 0x86c49a8da086a7 0x26bc339446b8572 0x1544c745438e36) (w 0x35cc5988c2c8ce7 0x11a41f484048d8b 0xd0e1a1815c8e0f 0x1c362ee880d186d)))) (q (q (q (w 0x33540de86091092 0x24cc42747179082 0x2b0c4a985f11122 0x29e43898719124a) (w 0x1c5c23483e91516 0x30c4218673037a 0x34044238cd5108a 0x10840148dd48187)) (q (w 0x25245048923080a 0x72c2b2879d0f3e 0xcac42487cb0272 0x19b4173883b065a) (w 0x11a42fb849b04ee 0xfa466a8845037a 0x10ec42184411082 0x1cdc4c640c38186))) (q (q (w 0xeec1958a10837b 0x205c0de42e786a6 0xd642ac8d7c837b 0x1d457a432b8ebe) (w 0x108602c8bf686a7 0x108402c83290281 0x10860898c508283 0x872251c5c30945)) (q (w 0x7b4028421d8aa6 0x37cc0f4467388ee 0x21420f4c4e70c0a 0x1adc0f840c38186) (w 0x2fa20f8c16b0db6 0x1ed2239c4730906 0x44409182f1157e 0x11143b888da8907))))))))) (q (q (q (q (q (q (q (q (w 0x1aac6ff865b028a 0x22ac16b8223047a 0x2b46a7471785aa 0x1e9436d86cf04fe) (w 0x34fc2bb84591376 0x8f435582af0692 0x2b611182d505ae 0x371463189430529)) (q (w 0x1acc3b880ad0002 0x196c0a28871088a 0x88c11e86ab1bfe 0x1c5c16a88ab05ae) (w 0xa561b180c8815b 0x1c408b80990f6a 0x318c04180ab0002 0x22ec5e2858b1512))) (q (q (w 0x27cc0b6816b08b2 0x1ba433d89010a9e 0x19d435c86830cee 0x22ac43889bb0cd2) (w 0xbc437189250e22 0x1c62a682d70446 0x1c42de824313a1 0x22ac4dd87110d86)) (q (w 0x24942a7854d10e2 0xb5c11182f10dc6 0x196402b89f880e3 0x388435f84f50cae) (w 0x16f42e082450486 0x24942a788711156 0xbc437288fb0dc6 0xd12041c2d70446)))) (q (q (q (w 0xcbc225870f09d6 0x18d41ce858b1306 0x1bb42a688710c6e 0x1b9c50686e3124a) (w 0x153c45586bd0de6 0x11641c784728133 0x2642fa85fd0c4a 0x22c431f854910e2)) (q (w 0x4ea04cc54b1166 0x4ee2a688711156 0x113414c82ad1ad1 0x22ec5e285770276) (w 0x5ac31f80990bfe 0x12e404189f302da 0x1b942a588b30a92 0x22c437189251202))) (q (q (w 0x20e16b822305e2 0x1c604180711149 0x152c45982f70529 0x30c08987b50222) (w 0x1c64528071015a 0x20e47883050031 0x266273851d1901 0x17fc12182db0531)) (q (w 0xa564e082808277 0xbba14cc5cb0409 0x110446542db8226 0x23fc399430592e2) (w 0x25e406d80d90392 0xd2603a8119100a 0x2014709815d10bd 0x129c2568b9a86c7))))) (q (q (q (q (w 0x12c42578b9a888b 0x27604e83b68897 0x2721dbc05f0609 0xe8c053409d8096) (w 0x14e0ff809d00a6 0x1cca04ec4790b69 0x32c02f8c0707ee 0x46403988cb0882)) (q (w 0x1ccc024834883ff 0x19544f780890512 0x1d44028e131196 0x1cc03b844b088a) (w 0x36402f8732889b 0x111408c81070692 0xd2603980770896 0x72439984550bb5))) (q (q (w 0x22404281031736 0x1dc03a88050116 0xadc5dd445580e6 0x113442f861111ea) (w 0x240c2fb849310f2 0x1014014879f1412 0xd8c3ce8949080e 0x11a403a84550692)) (q (w 0x22d41f48025119a 0x229c0ff8897088a 0xaaa014c0770896 0x18144e7825101de) (w 0x2145cd81c90e66 0x1d4402808b0112 0x434014807300ee 0x14a077c0290232)))) (q (q (q (w 0x384c0e482e30406 0x7145214053900a 0x14e4028e1300a6 0x14c5cd80dd0211) (w 0x3bc01480770232 0x1c9c399405380ea 0xa4039811900a6 0xff415080b48053)) (q (w 0x4045cd81c90e66 0xa40458089010a 0x1d403b807301de 0x38845f04029900a) (w 0x23cc31a839d1306 0x24946b888a680a7 0x2784490878b16f6 0x314c46688b5059e))) (q (q (w 0x3cc15682c308be 0x2014045808901e2 0x3be06c80290232 0x2941be83a51735) (w 0x3c4079829b08a2 0x4640778109100a 0x24a2052c0d90052 0x27bc46540ef8926)) (q (w 0xab422f80ef10be 0x22416188cd0216 0x201408c80d9020e 0x364014811901e6) (w 0x46406c80f1014a 0x46434340a58052 0x40623e817081df 0x228a0ffc2450e99)))))) (q (q (q (q (q (w 0x27aa122c8b301aa 0x126c30f42518bee 0x7e40228d168543 0x2e426182bb0566) (w 0x246c6198c69016e 0x126c150894d0bee 0x279a0fcc46907d2 0xb7451d42a1894e)) (q (w 0xecc08342ab82de 0x12414442bb8216 0x5fc043820e85bb 0x5fe221885c810f) (w 0x216a1a4c4411025 0x1fa442e43639016 0x147c27386430b3a 0xece00383a086fb))) (q (q (w 0x2c7c4a5843b1025 0x140c0b1890687fb 0xd6c50c85710646 0x14440dd818315b2) (w 0x14627380510a26 0xd8a0bfc17f163d 0xadc66d8d030f3a 0x140c18381590186)) (q (w 0xff4435859d0a02 0x139c0bf87e90aea 0x3da1b1cc990a3e 0x336c1c187371a4e) (w 0xaf423483070646 0x44407b44458a3e 0x28642a48389120a 0x30c15b84451922)))) (q (q (q (w 0x21ac23482bd0792 0x139c1fe815b02fe 0x21641b188670a3e 0xaf628f82bc81ef) (w 0x328c061823b197d 0x103409e815903d2 0x140428189a70d9e 0x202c2bf859d0f4a)) (q (w 0x21ac3f785dd0c92 0x1fa42ba84b907fa 0x216c28f84e702fe 0x326458f80f70866) (w 0x7a621d885a81ef 0x14021b1c43b163d 0x15d41be880b1cce 0x147c273817f0fd2))) (q (q (w 0x32641f483fd10d6 0x1524569876c86fb 0x88c1e48b351a7e 0x1fa42ba837d10ce) (w 0x208428f84e702fe 0xfa41fe886b01ee 0x11041b1885b10b2 0xff443585f7163e)) (q (w 0x11a4220885881ef 0xff44358b1f01ee 0x103c1d940f782fe 0x117421d824482ff) (w 0x121c3d8437d8dbe 0xece28f837c8713 0x249c2d286c90711 0xe26273851f027e))))) (q (q (q (q (w 0x202a1fec441007d 0x147c3f48575144a 0x1d1c06182b709ce 0x2343e9440d88d2) (w 0x20a444187b51c06 0x1004234840d0876 0x12e41c4801107fa 0xadc273851f0fd2)) (q (w 0x1b7c3a380c30766 0x192464c408d8a3e 0x2341fec4b90767 0x10361d383de811b) (w 0x147c0be893f18c1 0x16140b0870a881f 0x1f4c09c8773158e 0x10ec01f840f004a))) (q (q (w 0x139c3f487470dbe 0x117407b808d0a3e 0x2340bf80f70a3e 0x1aec0a5408d81ee) (w 0x4a09cc7471706 0x147c2294161863a 0x147c36f417f81ee 0x111666a88c0863b)) (q (w 0x3dc18e84430765 0x112e01288a48767 0xecc221845d007e 0x23428f817f063a) (w 0x1bfc09c417f81ee 0x139c2af802b0742 0x147c22e41398a3e 0x110c32a87d4863b)))) (q (q (q (w 0x32444378563026a 0x4d6273851f027e 0x10ec20283e91149 0xadc4f0879112b2) (w 0x3ec2b180e48743 0x4fc3ea89b30caa 0x1ec1d0845f1002 0x11142218307112a)) (q (w 0x147c3a380c30272 0x1b7c09a831d09ce 0x23407b851f02fe 0x35bc1c4840e811b) (w 0xa22046c0f7011a 0x2a3470e40e582fa 0x348407285270416 0x216a072c52702fa))) (q (q (w 0x2c1421d88590346 0x149c2ee80f790c6 0xfa439f40e581ca 0x394135413588d2) (w 0x2b3c317870281cb 0x35209cc05b0226 0x23442f8025026a 0x5fc66a885c82ff)) (q (w 0xb1c3e6417f90ce 0x5fe0bf885b0876 0x17746878aa50c91 0x301a0d1c17f10b2) (w 0x1f3c407420b87e6 0x82e220808d0416 0xc7620a87cf180d 0x9bc136828515ad))))))) (q (q (q (q (q (q (w 0x17643c380c30386 0x216c0a1886b063a 0x23442f84410346 0x216443380e51042) (w 0x134c06141a382fe 0x28842f8886b0f0e 0x21640d1843d0b2e 0x217c433882102fe)) (q (w 0x5fe072808d0bba 0x26620d1c2b9073d 0x91c00887f71556 0xc762ee8204850b) (w 0xe260128143113d 0x23cc234860d0f39 0x1c34167849b113e 0x239c15b88bd16e6))) (q (q (w 0xc7406188351192 0x3941c4817f19aa 0x11043bf43a1811a 0x1b9439587bf0fbe) (w 0x20d415b825f133a 0x20d4464814511ce 0x15f21d9c23b0712 0x184415989cb073e)) (q (w 0x296c2dc85570aaa 0x35343a8879513b6 0x1bec3ce87191362 0x126c187874314f2) (w 0xfa40a288d9110e 0x311c36642b388d2 0xecc159889e881f 0x23241c488e70742)))) (q (q (q (w 0xc740618835117a 0x234072817f19aa 0x1d4423489448567 0xe8636689b10d96) (w 0x124c1488c790f7d 0x10ac21381850606 0x5140088a6b1036 0xa4409187be8767)) (q (w 0x142c0e38493019a 0x177421d84530766 0x20d445e88c9028a 0x5fc66a831d0186) (w 0xacc457808d01ca 0x1764063842a8567 0x10ec2ee8b730512 0x39421d87848767))) (q (q (w 0x1394187877c882b 0x11362a5846906ba 0xc3c0c9805b1c05 0x11563eb8223028a) (w 0x10ec0e380c7084d 0x31c07f83b2818f 0x82c01f80cd08aa 0xc7406184150876)) (q (w 0x31e046817f0566 0x342c06681170fa5 0x31c386803f0286 0xfc04680e519aa) (w 0x48c34d40ff82fe 0x3234052801e838f 0x1ee409187d70ef2 0x233415b84691106))))) (q (q (q (q (w 0x1ed200fc8a7004a 0x64c02a805b177e 0xc3c12280250446 0x100400f81451ac2) (w 0x23415980c701fe 0x2c42df8910803f 0x3fe3c98ba08163 0xece41481431345)) (q (w 0x19f40898a39107d 0x20e415b81c70f56 0x20b415980c70766 0x71e072808d003e) (w 0x20e40e38135104d 0x7c41688290766 0x31c15980e5011a 0x31e18e80c2803f))) (q (q (w 0x1f5200fc17f003e 0x1e1c41541c7850a 0xa160e380c3116a 0x10ec18ec9b30199) (w 0xa144608025114a 0x50c3c38444850b 0x30c415820b114a 0xa1444a88b5038e)) (q (w 0x234072817f0566 0x114a00fc01f19aa 0x117444a40e58a46 0x7c072885c82ff) (w 0x366c09b857c838f 0x1e7423780030bee 0x1a3c3bd86fb0e42 0x27c1f4830f056e)))) (q (q (q (w 0x22e443a8589004a 0x22940bf818b028a 0x217400f8523038e 0x38b204fc08d116a) (w 0x27c41588011a06 0x27e42e80c710ba 0x31e24284750025 0x27e04f8a31003d)) (q (w 0x1d946cd80030af9 0x1dec09b87210f3a 0x17dc0a2830f1222 0x1d3c51f417f87d2) (w 0x126c54841c78f22 0x1bcc622420b87d2 0x127460c80571586 0x101454885c50e32))) (q (q (w 0x82c2fb830f026e 0x15c2ca420b88d2 0xc3c5618751069e 0xace32f885a850b) (w 0x126c2b243b387d2 0x1c4c1dd89250566 0x18541d984050416 0x7c29185890bee)) (q (w 0x27c2348863000a 0x23442f8859061e 0xace406801e8417 0x242c173420b8416) (w 0xb9e235849b0a86 0x148c2ee80f70be1 0x3de1058821003e 0x7c015841b0691)))))) (q (q (q (q (q (w 0xac0f480f710d6 0x3de00f80f710d6 0x20a44538a7b0a8d 0x1b3c49289591016) (w 0x27843cb878b0f22 0x2c20f4c2b708d2 0x7a058c30f028a 0x71c308420b9906)) (q (w 0xd264638412838f 0xece2bf833107c9 0x39607b80e5003d 0x108c061857503d1) (w 0x2342eb82470fd2 0x27c07b801f0a46 0x108e10280c2882b 0x27c046857503d2))) (q (q (w 0x177407b80e502fa 0x30c15b81c683d3 0x7a43f484e31872 0x7c00884690a46) (w 0x20a40c0830f013e 0xa3c07280f702fa 0x105407b85f70bba 0x23407288a701ca)) (q (w 0x234406803e811b 0x22ca046c0f7003e 0x7c105863d01ca 0x148c1be408d811a) (w 0x7c105863d01ee 0x2e44b9842481cb 0x184450b832d0f16 0xacc01f84690cda)))) (q (q (q (w 0x3dc00f858901d2 0x27c2fb808d0936 0x3da00fc0e5056e 0x177400f80c3040a) (w 0x2360c880f0803f 0x1c743ff81f10d79 0x51453c83a10fea 0xd24603409f847a)) (q (w 0x4c463817081cb 0x139c0ad82bc81ef 0x2c1444f415b8a4e 0x118c2fc869882e3) (w 0xbb40f78148838f 0x89c09487b28293 0x18240b886490ca6 0x2c1458f8897003e))) (q (q (w 0x4a629385dd056e 0x17745828d031125 0xb6c3d941e98a4e 0x5a43d281b70dda) (w 0x190c44a886d02ba 0x4a20dbc2d7056e 0x7a40db86490886 0x17745828609003e)) (q (w 0x17b2094ce430a4e 0x149c2ee850f19a6 0x6ec2c080ea836f 0x18240db817104b2) (w 0x30c1358d0b0836 0x3ae29385dd0252 0x4407585a102b5 0x4a406185270c12))))) (q (q (q (q (w 0x3ae29385dd160a 0x13c419f83130615 0x2f1447c84591402 0x225c27183f11376) (w 0x23ec47e8925141a 0x1cd439c8a410fd2 0x15d42bc85770e6e 0x9d400285ad098a)) (q (w 0x7c16b83c91136 0x12243d941298936 0x342c09481130fa2 0x7741358171112a) (w 0x3ac37088a30b1e 0x7a075c5270bba 0x2292094c0eb04ee 0x5c60758cd506e2))) (q (q (w 0x44c4ee41298252 0x1ed20dbc2b7003e 0x30c0db81dd9ab2 0x67c2fd41b788d2) (w 0x30ec639813d0f6a 0x22bc0ad88a70a96 0x149c23486090802 0x67e24487d282b7)) (q (w 0xac424e894705f5 0x2e1c26182ad0572 0x44c1e58a29037a 0x17dc16b819f0f6a) (w 0x6dc0ad85a1114e 0x1423481291156 0x1004293801f04ea 0x4a60b8801101d6)))) (q (q (q (w 0x56e01282f706d1 0x9b40bc89ab1219 0x56e0ad82c904b2 0x98c005c0430015) (w 0x1b6c3678cb914ae 0x7720dbc23d05ae 0x7c16b88af03ae 0x9140b880250b1e)) (q (w 0x77607584010252 0x2dc0a7c7dd029d 0x1a1463184a30002 0x24044ce89490d42) (w 0x1b8c3728c171832 0x67c3da8c1f12a2 0x8f445788ab0316 0x14293815b0186))) (q (q (w 0x163c00f82d704ea 0x10040948245004a 0x5c407581dd08ce 0x4a60db87a481d7) (w 0x1e5c36d800b1971 0xadc16b886d13c2 0x9fc005827c82b7 0x340c075400b847a)) (q (w 0x5c6225889481d7 0x240c5568c930c25 0x281c0d88be0833f 0x366c6d7860f08ca) (w 0x2494481819f15f2 0x1437186e511fa 0xfa400f84e904ea 0x2ee405d419f8bee)))))))) (q (q (q (q (q (q (w 0x29e46cf8d2b0c16 0x252447d8a091712 0x1e943ce879f0db6 0x7fc14141dd87d2) (w 0x7a613a800504fe 0x17f42bc8577062d 0x259c31c8bc50b72 0x1b8c4928275000a)) (q (w 0x7a0f8c6e511f6 0x50c3e841ff85ae 0x9444a4205804a 0x89e452820b8286) (w 0x9662a5830f1329 0x19940ee8e21126d 0x1bf44528895027a 0x30c627860104e6))) (q (q (w 0x9d400282ad056e 0x3ac41588b903fe 0x162432485f7003e 0x15d402842638c12) (w 0x2494134843b0c6a 0x22d4371851f19e2 0x19241318653122a 0x9d42ee85890446)) (q (w 0x7c075882b03fe 0x7ca028c5f70c12 0x1bbc4fd83e1071e 0x1a4c3bc82fd0372) (w 0x22e413a81150d2a 0x1edc08888b509ce 0xbbc110821b0426 0x177445a819f05da)))) (q (q (q (w 0x3ac41588b903fe 0x7c02888bd0a46 0x225421d88a507d2 0x50405d419f8882) (w 0x28345c487dd1a56 0x1adc4a488fb1412 0x1e943ce879f0db6 0x16045058a071b5e)) (q (w 0x26cc4428aab03da 0x4dc22f84650186 0x67c274854102fe 0x1104452889507d2) (w 0x9d400285dd0876 0x20ac45c81ff0022 0x22f42fb801f01d6 0x8f40c6414180a2))) (q (q (w 0x84c355855882ff 0x1b0c503875d0362 0x18d42248377073a 0x17c20c6c60f12d2) (w 0x22f429185dd0282 0x15d4339414180a2 0x27cc0b5839e833f 0x1b6c4818af90656)) (q (w 0x36bc3d2879d03ba 0x282c11d85d7033e 0x1c34452826d112a 0xae415880c30cbe) (w 0x148c0a082ad056e 0x18242fb8051117a 0x7fc13a80050bba 0x7c075882b1172))))) (q (q (q (q (w 0x94582889480a3 0x197c45241418bba 0x88c683419f8282 0x147c11381b98876) (w 0x20ac3d286ed033e 0x50428f8142833f 0x38c20a0c025112a 0x293c16a8d4f02da)) (q (w 0x1411e82af056a 0x30a0eec22304ea 0x28740ee81f384da 0xbc437286e7133a) (w 0xa9c08885d9112a 0x22e42ee83610852 0x10ec1568223003e 0x34120eec51f116a))) (q (q (w 0x1bb40dc41d183a2 0x15dc22c81d10eaa 0x18e42dc85fd0af2 0x7742498bc50c6e) (w 0x9d4002851f116a 0x229458c801f1172 0x163c45e819f0282 0xd8c45241419056)) (q (w 0x2c140b8419f8c9e 0x188c2dd41718cbe 0x313c21d86c107e6 0x10a42ec83108373) (w 0x225418781f10926 0x82c452843b0372 0x22d435880c302e2 0xbb4372899d033e)))) (q (q (q (w 0x88c00f85dd0282 0x1114415858f117a 0x1460ff80eb00a2 0x1e944f08b9f0319) (w 0x142fb817f0f2e 0x50615b823d04ea 0x24ba028ccd500a1 0x5c62fb830f0a96)) (q (w 0x4c018802d0719 0xcc4065862107c6 0xc9c2138cfd18da 0xec427b809e831b) (w 0x8f413a80050162 0x1bea04fc46907d2 0x25c20cfcacf0e86 0x17743f4857f0d8a))) (q (q (w 0x144075801f04ea 0xa143c941b98a46 0x1394495835d073a 0x11a42a5830f0c32) (w 0x5b426f41d18792 0x7763d6876a82db 0x238a0f8c3f511ed 0x29020eec3c903ba)) (q (w 0x1774273820b8f52 0x144075801f04ea 0x9dc44b42278a46 0x14400f82270477) (w 0x2942b9422781de 0xe41c18190814b 0x1d645ab80fb01e2 0x19438f80a90112)))))) (q (q (q (q (w 0x12e4077811d014a 0x147c10540398c12 0x7c13a85dd09ce 0xe40c8c05101d6) (w 0x3bc02880eb044e 0x1c7c04580f68073 0x50207bc0a503e2 0x148c2f841f185ae)) (q (w 0x64422085dd01ee 0x326201cc0ef0072 0x8040ed82390b4a 0x1ea45988085014e) (w 0x1774273851f1482 0x144075801f04ea 0xa601c8029023a 0xc8c134859d0c91))) (q (q (w 0x12e42ee886f0a06 0x144520851f09ce 0xc8c3a48a968073 0x18242ee8c99160a) (w 0x144520851f09ce 0x201c14f826c81ef 0x16040e482490323 0x326458283ff0c92)) (q (w 0x12e407585dd02ca 0x144520851f0022 0xffc303420186be 0x15b40af8253134e) (w 0x7c13a8201037e 0xd6c00a851f09ce 0x1434437415f86be 0x17743d480f702be)))) (q (q (q (w 0x1824075801f04ea 0x144520851f09ce 0x147c520809502bf 0x7c13a85dd09ce) (w 0x75a04ac05101d6 0xd0c3dc41bf85ae 0x7c0148095105a 0x20b2014c05101d6)) (q (w 0x14400f80eb0686 0xc1403280a4812b 0x31b40e140a5876e 0x1624052420b8882) (w 0x323a052c0950f72 0x1436d817f0502 0x8ea113c23d04ea 0x296028801f014a))) (q (q (w 0x50444b820b0185 0x47405282d704ee 0x7c41680950f72 0x256304805101d6) (w 0x3244281803702bd 0x290428f84e70b3e 0x29041d3879b00a2 0xa404a84e70a3e)) (w 0x14c0510972 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1491011),(3,9335137995816192155860),(4,8892253978219376681096),(5,93694924242954495960981525),(7,123708816736389),(8,163),(9,119860593524869),(11,1139543212379906212),(12,119860593524871),(13,123709890871459),(14,119860593524883),(15,16711999542),(18,16979255381),(20,75264155630630459759427671),(21,1139547611097522392),(28,76171514154727767058710660),(31,136903426236500),(40,16711999584),(41,4259612494375747470105333765986047986839797804),(56,554661819300654854364505497641),(61,14228693133),(62,4888650045273899197649841059971253),(63,1842034377115516977),(64,1260136396401866434387356802673916730325147654),(65,74357239914028594649202823),(67,71938096854073946101915783),(70,623989487800145833646370324620),(72,40878629240496202076125575974898368671),(73,113260906021007),(76,1085494519158710445),(77,106690655276233193636855816),(78,986405429000274079),(79,2535563674273743309091271856267305),(80,62871706672328035255042184),(86,529872492695226070266886397993),(87,155037179535383),(88,454910295165706260),(89,9076816015442857910427),(93,234198726703366148),(94,378315014492176388),(97,1474612),(99,123709890871429),(106,138546787311701),(107,1139540462862303411),(111,945860937055060115),(114,1026939476592181454),(115,1108004270019068111),(116,67),(117,16711999657),(119,936836143399403655),(123,9187519006129051959421),(124,762601289780520574314646487046),(126,16980426977),(127,1909594969065955388),(128,1013428677710028933),(130,446469242895869996771437017549746372493318),(135,1589823998936817681),(148,14130593316762406002724),(149,193520556802065),(150,9445746396616225054880),(151,11806479219254102499369),(152,122060489080991),(153,125906363785349),(154,4612194980717128245333),(155,4612235513112969232461),(156,29318960121565953266982929),(157,1878034033922203674),(159,8892375605650314944687),(160,76166938826177312211771433),(161,1139536064345866327),(164,4828546914525858394317336659560465722033635367),(165,9335174030110769184956),(167,56498437525999524954736013585454104580),(173,309514329667058989345714642965),(174,1720443783642538039),(176,1031444175261311109),(178,810742502202318980),(179,1026915284316102788),(182,6896281736338326593700355950043156),(184,563012082607030357),(185,1324087980348203014),(191,15975159623998408925225),(195,819750800968704134),(196,1035923583082487942),(198,2865990163648034728242525556508450013064741024),(199,279802257308662908634049880069),(200,75264155698212495877906610),(201,34155733378734739530481672),(205,1134987380178100348),(206,1085497268072390820),(207,250093207781356223204140810257),(209,15089999660526044921902),(217,32039670540121858879045636),(219,15975267724133361164324),(220,75264524642109967363129503),(222,4612140935321771155488),(223,508960090381279249),(224,117109935038611),(225,75264155639667349586772100),(227,4612122919274396909628),(228,102266259734690),(230,34156213174251582665654304),(231,14020966716627682312237),(232,37783101304554912416964649),(233,8458666062552179257262442413588500),(234,12147204133),(235,508960090381336593),(238,37783101313559911977115689),(239,8449626720234194182304),(241,77379554490089513927573649),(243,130306893258912),(244,767554863178799545422083964932),(248,9297722024679377903657),(249,12617924660),(252,309517049934625066598818816032),(253,62128246087728),(254,1121528813736173783),(255,16711999551),(256,41875732759213676311553905828421582980),(258,1139536061325885527),(259,74357793388417197140459718),(260,999920074428244122),(261,75264155626138957646135441),(270,13577366650331427348521),(274,7464738912279247243005853398540305),(275,71946615422696261450314445896686911492),(283,1842030525804879918),(288,123709555384467),(290,138552828133500),(296,563009333357953084),(299,8191174121176740126862),(300,15385147569556373020732),(301,1843336),(304,37783101106373986005458964),(306,14906410425567597207584),(315,563003285574426679),(316,10957820880733260390441),(317,15101288661),(320,11437373169107428777991),(323,7181353014),(324,12752183462),(325,1040432131183263807),(328,436900843653201937),(329,609128766018722270408867045520),(330,12618969110134265290759),(331,5111704550177276009942579674185864),(332,14161469621),(333,105016045478050),(334,77380144848956864352092305),(336,1126023616599310495),(337,2287643989510319243286),(338,9187293780513253261425),(340,9298267022916855414939),(341,1396146124611772423),(349,932349587209052314),(353,139100905914530),(355,1769631),(360,1819512527802261548),(366,104465886683271),(369,131404458836150),(370,32038674285319895036256262),(371,170161456337590462893533729964971062984712),(372,16912916604),(378,9335034403677772824780),(379,16980025491),(380,262470492369517728868474404903),(383,15101239492),(384,896305396087570564),(385,950348591616016516),(397,1085469776657268881),(398,1769568),(400,972894629648212101),(401,116561924366468),(402,125358017388676),(403,8523395679932774629508),(407,1468220762757849094),(409,9076798001593970188423),(412,1013422079700615327),(413,126457663250566),(414,4169401036213244305413),(417,4612122915423689973777),(425,8892267487368991350926),(427,270246217769156628),(428,15053020595190753755202),(432,16711868576),(433,136904701681879),(435,16711868449),(437,4612109404625277739030),(438,76473007717344430653874309),(439,139102718173331),(441,202326246514785),(442,13429734148748914237484),(444,3023159),(448,10671497351),(452,9335133490563202809943),(453,1121523316177870989),(457,180326282944580),(458,3468267142023198670868),(459,32038674249289998237229062),(461,309519165997544756919495245870),(463,1842030525603495980),(464,11400650843037771669540),(468,7637744768020833730696),(469,69823915664426325121450131),(472,3210102794234831904775),(473,8892375605649576943782),(478,1116972981668618372),(481,8191286718314249969809),(487,1013423728363823249),(489,4543789646985258791548579065503880),(491,1139543211977121952),(498,1071984270166769830),(503,188022595969046),(504,1540282755446136851),(510,9298280541413728624737),(511,981902380739747986),(518,1080995317242536140),(519,1391667816369397842),(520,1032508491654038715962998825001),(528,193520556818449),(529,16510279732),(534,3121521),(536,15101255893),(546,138555176222816),(550,563012082607071317),(551,633901773380108981307044020383),(556,279807395833728110513388732462),(557,846779545021571212),(568,1135044011402985687),(571,4132570614954423861292),(577,529887000247832849231307587632),(584,9076883578784258318534),(586,262472305868936625203332784144),(592,32040039493021579400593414),(602,1008928926910234782),(603,3210053254087362887684),(609,4501442454832206561312),(613,72846340956972236466946222),(614,87970326224957),(615,102770058275970783923052564),(616,136354475966551),(618,125358352932996),(619,4169459609947844509728),(635,14647097636781151133702),(637,7748727293939270622022410609287230),(638,1049457474729033893),(639,8744788123567508594866),(643,8707894651364148945029),(647,136905708339425),(650,125358822826131),(652,1010270297401675909507230244912),(665,626470506182420855094754140305),(666,14647106643980540108804),(670,1117016417612955807),(672,37783433323425292444385340),(674,123709555384530),(685,13429788193594314162220),(686,37480722248663321169739820),(690,14093861973047596662828),(695,76472933903327293913432223),(697,131951194325124),(706,131957436039342),(707,118209782390950),(710,77379554476576516424859807),(711,139104932995303),(713,16980287669),(715,139104932864213),(717,140754468642997),(723,508936998019768340),(724,74357461319989076585472166),(726,4058720597062372016160),(728,71939646596769812619509897),(733,8597155632980245840053),(740,162730472669201),(756,1031444175731146949),(757,15101255839),(765,99517480599714),(769,6003756667088091475635693833732100),(777,1711436585126035516),(778,37783433323425291303231529),(779,1711436585126035509),(781,14020088513050473963612),(782,626472622171589622108276408465),(790,14020088513048997437500),(792,436896996302168086),(797,202326179454993),(806,9335043388883439181969),(808,1769950938648330244),(809,4612194980714644955184),(811,2150098843603716459575852614696964),(812,1823994134176776196),(814,1842008532686258180),(815,16712007895),(816,176480005619772),(817,564565339024565516764923109393),(819,1396146124611772457),(820,14352044320389790793794),(821,4169450593402741030960),(822,563003285574426694),(823,4169401061503286976544),(828,9445872502353861918882),(830,92368641335345),(831,14942159959821339664388),(832,4868134865461364719678764706603049),(836,1153060608666992819),(837,3350807),(838,1843413),(840,3350811),(845,16711852192),(846,68726724976688),(847,139104864698455),(849,3350821),(851,123708816703633),(852,8191178622027722645649),(853,30527664611779644701933609),(856,11363649245956488470569),(857,3481897),(858,136354945474623),(859,3547433),(864,14765711573),(865,14942340130748496445506),(866,4990047236500344315688310736748681),(867,30527590802285351592599560),(871,3547445),(872,1310729),(874,16712130614),(877,3547447),(878,26643038307),(879,136904768684215),(886,3547457),(888,37783433305411993446514748),(890,3318087),(896,3514697),(898,92369580859441),(899,12544348973408069525572),(900,14021056788619625930829),(904,1720437186572705854),(906,122058542669966),(909,175925014896672),(911,114358941237381),(913,9298149904035226058892),(917,1441205211099373585),(920,15385147558008749203492),(926,3514721),(929,1878056576125411364),(931,15503646901),(933,1657454962584330281),(936,3481957),(937,1085494519158989007),(944,126453636186244),(945,74357719601440902302130351),(947,1008886589873487968),(948,1139536064413335652),(952,3481969),(956,10738606215),(957,15385039458423552778281),(959,14496817297),(960,1026920232789541001),(961,136354073264332),(963,563012082606710825),(964,8560329707622524969126),(966,68010194893611054185111712),(972,309517049860838085356178350126),(973,72544109497576526230200526),(979,74357719601440902302318798),(980,4990064567963310287404147288637574),(983,74357498236005668709728391),(990,210560637960240),(994,16577372324),(995,1085494519158907076),(1006,1531279404348096532),(1010,14496702600),(1011,76473708756679523212951740),(1012,9187550532977523703905),(1014,136903627808861),(1016,1121523864859746468),(1017,1657386792662081577),(1019,1040432131183337631),(1022,123709488152735),(1023,11363757328498919055401),(1025,139102718189781),(1030,136905372786901),(1032,228702579818544),(1034,12987070831177568526416),(1049,1531292599561445461),(1055,1657393389933207569),(1062,277331515939669825596911108140),(1066,1032512118910716580204273639445),(1067,117112082825309),(1074,262463237744567271133242507268),(1078,563003283426680870),(1079,1121523316177797284),(1081,15532667470152347230225),(1083,1108005919353659551),(1085,7047444454062500708488),(1086,4169459609947844452384),(1087,37783101282034712773468192),(1088,1711436586065731629),(1089,436899745416683537),(1090,8412706192895818137760),(1094,136349240836228),(1096,1477242806694608904),(1122,136903896260767),(1128,122060555935891),(1135,1121528813736173784),(1137,1657386792527724585),(1141,1139548160517644476),(1142,12148121733),(1143,135252682399925),(1145,210015110283326),(1146,1540282755446382614),(1149,3416421),(1150,3383639),(1152,3383607),(1153,3416445),(1156,4612172460519766794272),(1159,1121522765549723795),(1161,1589822349669490710),(1162,1441214007326769193),(1163,136348636864561),(1164,1715922041267961924),(1165,4612122918174616682528),(1166,138003475005653),(1167,1031448024223228109),(1168,105015374364819),(1170,3383679),(1174,32040076255883895471611920),(1176,4612194985664729186352),(1180,20771479621279251839931340023090495532),(1181,194072191680574),(1184,176479804309566),(1188,3416405),(1191,2892097),(1192,508960090515554321),(1194,307042076661112988414421516332),(1195,210015110414430),(1196,3449173),(1199,118761685950660),(1200,1837515932202229766),(1201,210015110414398),(1202,12102532333116357984324),(1203,210014908956727),(1204,210015110283319),(1205,193520556802127),(1206,495447640218402848),(1207,549499631839871008),(1208,14496817288),(1210,2629943),(1211,6896281736338326593711902633803780),(1212,104464276209806),(1213,1040450275608510599),(1214,122056462254222),(1215,3137905),(1216,118209782268051),(1217,262470492037476332793191841836),(1218,1040453574210543826),(1219,12617949331),(1220,1126021967331893407),(1221,986405427121217676),(1224,11275608104),(1225,1441205210763829265),(1227,2031777),(1229,860288146155643045),(1230,3416373),(1231,131957436039359),(1232,140754468692149),(1233,1139528367697362984),(1236,118761551708365),(1238,139104865665236),(1239,3137857),(1240,3514709),(1242,117661570228367),(1243,15101239432),(1245,210013231210558),(1246,14161469606),(1247,1139534412930875532),(1249,15384967400829514850324),(1250,131957436039345),(1251,4169459608299785142320),(1252,4612194985665198800944),(1254,127005875388582),(1257,72846562295392469364818062),(1258,118209782366374),(1259,8855419053362740609158),(1260,270246217567748128),(1261,1603336999258464292),(1262,563000534983172128),(1263,270246217769025556),(1264,208915598639164),(1265,14496825353),(1266,136904768676053),(1270,123314344747336099095494722),(1271,136901949841555),(1273,170427993702438),(1274,2213857015965065461796),(1275,1000289707808156016120263254057),(1276,2287612460464636952584),(1277,4990047236500344315688310736748678),(1279,67707742001203571661725838),(1281,1139547611433148648),(1283,277332120402534598015944507438),(1284,3449175),(1285,562997787882020919),(1286,3449161),(1288,3579091732649788833800),(1289,4501428926438655279142),(1295,72845455265533977341075592),(1297,37783433354953239219011661),(1301,1387141674270367780),(1303,12282405028),(1305,8818584112558756855967),(1306,139102919516319),(1309,1396149973036736550),(1310,2695489),(1311,13134536697924198768681),(1312,1121527164602982497),(1313,8191174119527472685198),(1314,1121523316177813670),(1315,4612122915425703395350),(1319,10920927384338698674214),(1320,140754200363062),(1322,1711436585461653596),(1323,170427993727014),(1324,37783433377473435774976036),(1325,13134568224770857803817),(1326,194067963543584),(1327,15436808328),(1329,2287666510258040471572),(1330,37783433305411993916112928),(1332,1108004270018969747),(1335,14020088513050473570349),(1338,1585329197751713809),(1340,1531279404817883218),(1344,563000536660877332),(1345,633901471333153050184327233708),(1346,262470492037476332793527459884),(1347,67102135280663800927486111),(1353,15385147574503101579341),(1354,222108462866476),(1357,508966136084504593),(1362,16980304085),(1364,14610298737421724516418),(1365,103915996954786),(1368,34156139337732942207516704),(1373,10920981453922841731110),(1376,12148162733),(1377,3481929),(1383,1477234008655208465),(1386,118758464290951),(1391,118761551708253),(1395,10920927384338228887560),(1398,990895282853240979),(1399,7674638263316085088398),(1403,9445746396066469306528),(1404,15385147574503235821645),(1405,963862685744357416),(1407,115460667596947),(1408,115461003141267),(1409,117110270582931),(1410,136905708339413),(1412,594278926303732231058777817224),(1416,936845489248256136),(1417,1769617),(1422,1121531562649493720),(1428,12148162621),(1429,76472675441738631538278559),(1431,126458200227923),(1432,9076843046387410083975),(1435,1121528813937500376),(1436,136905372803172),(1437,15235195044),(1439,4612194984565083340848),(1442,125906229543045),(1443,135252212621487),(1444,127006345191605),(1446,131951059410985),(1448,77380587588826833874288800),(1449,72846082459336082153635976),(1450,990895283188793477),(1455,1139534415280120018),(1459,93096364764195250093072404),(1460,1130533264211607716),(1462,125355601207437),(1463,136901949841589),(1464,14430150852),(1466,1441214007192395808),(1470,118209647952019),(1471,118209647992979),(1474,4612122919274463871008),(1475,436899197338763296),(1476,1396163717401862163),(1477,1531277205727518788),(1479,1080994217999442092),(1481,1117015317564457119),(1482,1720545485649223727),(1486,999908531435200647),(1490,8412706206641659805856),(1492,972895730905170079),(1493,208915598639163),(1495,1117014218254229710),(1496,1720550987703746607),(1498,210013029539887),(1499,307042983687519092713074475052),(1502,195720251220004),(1503,1187976),(1506,210013029621815),(1511,108312969494662),(1512,1333088032240345093),(1519,72845418376549429549342860),(1522,1819512527466668073),(1527,549490835746947104),(1528,1531274456948449348),(1529,139104865722574),(1530,9335115471767049961634),(1533,32039855016569794759639046),(1535,1657386790648406055),(1537,210019539468371),(1538,7674638256168252850309),(1539,1026939476592181380),(1541,8892262976071775912072),(1542,9445872508951535780027),(1546,8412697201091874013390),(1547,14942340134597927993410),(1550,136903963369685),(1558,609136625549358428175966994566),(1562,990904630581133457),(1564,99517749117090),(1573,1117012568382750917),(1574,1711436586065690677),(1577,123709890871443),(1581,1139534415280120004),(1586,8892375604549394137252),(1589,1108004267871322247),(1590,118757994406021),(1594,136354543149262),(1595,34156213124709237045723168),(1596,14496702597),(1598,1026920232789540996),(1603,1121496924476006559),(1606,10738606213),(1608,1121526065091354820),(1610,3691814546196360548097185681571974),(1612,140754200355045),(1613,262472003526792244406432153644),(1614,16980025508),(1618,1387141674270367764),(1619,170427993702422),(1621,233650919079944),(1623,86871083065377),(1628,170427993726998),(1632,74357830281905344559440047),(1640,1843416),(1642,2040033),(1644,1108007568822436055),(1645,15385147560759206117436),(1647,15385134050509878386741),(1648,3579082718850914066440),(1650,9335174030110970544343),(1651,14564368470),(1654,8301967182757513920671),(1655,1950091627557437460),(1657,1117015867253227680),(1669,136903760986196),(1670,1135039063399170237),(1673,1121528263174127700),(1674,19948973304261589440970756),(1679,14161453220),(1681,74961518311344329976971423),(1685,1540278906819895303),(1694,4169459609949992108080),(1695,1657386792662081584),(1697,1720435537305329726),(1705,1153060608667254963),(1706,999917878961766535),(1710,119687567288493311217205314),(1714,9076870067985173766183),(1715,13134536681430517702697),(1717,1843415),(1722,10920927384338698674184),(1725,9076870068535266394247),(1728,71946493676245762537683182017566621702),(1730,3136189716049103593478),(1736,15385431333716292763733),(1739,17614319690372888063741565640026431525),(1743,1531279404482338836),(1751,210014909087799),(1753,208915598762037),(1757,14905446623357811671084),(1758,208915598770235),(1765,1387137825308483604),(1772,7305658338148032249991),(1773,119688268305299409180672066),(1779,1085497268072390852),(1783,1135026966690889852),(1784,126458468614348),(1788,882795696649994373),(1789,114859316620739711664037924),(1790,9150670551779823460556),(1791,1819512527668027438),(1793,1318928),(1794,9445872506202152616098),(1796,13134644792563807584292),(1798,53199193144132843315757192),(1801,860288145685758111),(1808,1720442135448633391),(1812,1000371018179327175831755505717),(1818,2535563671855448907461402672087084),(1827,4612140932572992127036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695792 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x256028860907f9 0x3dc1af83ff0321 0x1ea41248015001a 0x177404c8b050392) (w 0x147c00880eb04ea 0x1442738a410b02 0x5043e440a5803e 0x162416b80a50186)) (q (w 0x1824075801f012a 0xc8a014c0290fae 0x167464885030402 0x545828c990132) (w 0x290407587a9001a 0x9d4273851f00a2 0x326432485dd003e 0xa445386090972))) (q (q (w 0x1e6c050401580a2 0x28cc042886f0072 0x28ac08887b5027a 0x1bb43678b750e56) (w 0x34fc0068b310eee 0x12e413a85dd0f52 0x147c273801f0c12 0x1444538a410aea)) (q (w 0x88c00a80c3056e 0x3ac0148829115e 0x7c201cc0290fa6 0xe4304801f0b12) (w 0xa441480150186 0x18240a0401581d6 0x7c2c480eb1052 0x17743d487e88053)))) (q (q (q (w 0x144075801f04ea 0x22443d820e8073 0x32545558581045a 0x2cec3c0826d16da) (w 0x4741c080390bae 0x342c23486630f6a 0x7fc01480c30be2 0x4413a85dd0a46)) (q (w 0x20a400a84e900a2 0xa63e9801f01d6 0x342c0e1832112e1 0x1e1c06181d11126) (w 0x22ac3e98029115e 0x5402880eb1052 0x2562ec8ade8053 0x7c01481dd00a1))) (q (q (w 0x15ca050c0150a96 0xe046468c7d0496 0x11a40618681023a 0x28446c889f013e) (w 0x14407582c70882 0x7c014801509d2 0x209c4c8869a813f 0x3ac04f8835026a)) (q (w 0x27e014801500a2 0x2863ef87870f91 0x2ca455884410129 0x21fc0e883c90fa2) (w 0x30c3ed87c90446 0x3ac028809f0142 0x1f4204ac0150a96 0x1f6c3e4820b03a2))))) (q (q (q (q (w 0x2840618111195e 0x3ac0288015013e 0x1f7a04ac589012a 0x28604a809f813e) (w 0x226c17381170da1 0x11a423188270fa2 0x20342fb849b0986 0x1440758275000a)) (q (w 0x7fc00f8029002a 0x1bb40a440a18142 0x21b40a087a51062 0x182413a800502ba) (w 0x144075801f056e 0x7fc04a8029002a 0x1e042eb8038814b 0x1f443d980c90702))) (q (q (w 0x203413b80c301d6 0xa400f8523014a 0x44c088801509d2 0x25404f80510142) (w 0x14425c8470802b 0x7c2014c0150c12 0x197c00a40398c12 0x225a00ac0290a46)) (q (w 0x28cc3eb40298286 0x16f413e8169148a 0x44436d89250c6a 0x34fc43e87770ed6) (w 0x88c1d682d704ea 0x2562ba801f00a2 0x2bec04fc43b1751 0x44408e867d12da)))) (q (q (q (w 0x15d402882d71466 0x3ac1d6801f04ea 0x25607580950f92 0x2861088b111699) (w 0x25b424d809f115d 0x2843ef8a330222 0x147c5228c2d0092 0x25441a88c909ce)) (q (w 0x15fc1da83ad074e 0x3ac13a85dd0aea 0x256028801f05ae 0x27e21d84410ed1) (w 0x1f5a014c0250051 0xa445383311752 0x25452088cd013e 0x256028801501d6))) (q (q (w 0x117c2f781170319 0x1cf426284c70926 0x12e42ee82f10dd6 0xf243eb82d70022) (w 0x27c01588c90446 0x229c028801f105a 0x3ac00a88cd0052 0x3ac01488a706ce)) (q (w 0xd8c04fc015119a 0x3bc4c987b2814b 0x1e941bd87d10dda 0x268c2b48d431922) (w 0xb5c00a82451126 0x27ec0288a410aea 0x25407584e70a3e 0xe2c2ee801f04ea)))))) (q (q (q (q (q (w 0x2944fd8019160a 0x3ac00f82750bba 0x27c28f84e7012a 0x21f40518cae814b) (w 0x81c457820d173a 0x163c2c2899f138a 0x941c58c9106f6 0x91417a89a30ad2)) (q (w 0x177425989fb0d8a 0x5407584b904ea 0x139c04a801f05ae 0x27c52085750a3e) (w 0xd8c052840100a2 0x23143eb4095813e 0xa4453409f812a 0x5407588cd013e))) (q (q (w 0x27e2ee8b1d0053 0x1b9c45788730f69 0x28e4b682f10936 0x28c0888091195d) (w 0xca40278b110142 0x157c10389c5081a 0x9144d183231922 0x1b14006809f0882)) (q (w 0x12e413a85dd13f6 0x7c16b801501d6 0x139c04a835f06ca 0xa452085750a3e) (w 0x36014836300a2 0x15fc6f788c50fc5 0x6dc3aa4029802a 0x13e0a288a313b6)))) (q (q (q (w 0x13c07283310855 0xa43f485d509c6 0x7c29184e90bba 0x20e400682e90186) (w 0x106c00a805101d6 0x138c60a804e8053 0x18d2048c4e90baa 0x228c02785b90252)) (q (w 0xfcc072404f828a 0x2443f48575009e 0x7c0ff852309d2 0x1440758839001a) (w 0xd6c1af841b002a 0x5417480c30052 0x31b42ea8c068053 0x1f0c70187e30372))) (q (q (w 0x914459849b0522 0x51427480510052 0x20e400682e90186 0x66a014c01501d6) (w 0x31b40658c0707ee 0x45c24d82910f86 0x13a412288b30fc6 0x20e417480c3028a)) (q (w 0x1440758015001a 0xfcc07380e4809f 0x13c00684e90bba 0x1543f287c2809f) (w 0xc3c05881930272 0x239c111804f1146 0xba406181450052 0x5407580511072))))) (q (q (q (q (w 0x25ec0364029801a 0x9b4091802f0bb2 0xb2464e80cd019e 0x2e433f89f6809f) (w 0x2c43558193016e 0x9d4002823d028a 0x3ac027409185ae 0x24406140958052)) (q (w 0x1f243ed87d1012a 0x3400f80eb00a2 0x209a04ac0eb0e0a 0xc3c3e8409f861e) (w 0xac3ef800d012a 0x4e43df40958052 0x1c0c1a540a1969a 0x15cc5348329036e))) (q (q (w 0x2c4050806500be 0x20d444f8145061e 0x7c07580510bba 0x106c014802b001a) (w 0x26ec4c140a180aa 0x153416b87110cce 0x24943bb8bbd11c6 0xad415788fb1202)) (q (w 0x1b1c35786ad0d6e 0x1411181451aea 0x1441e4801f04ea 0xfb468a40a3801a) (w 0x5340218bff0fba 0x6dc65c8a570016 0x1b6c13a800505ae 0x1bec38089490eea)))) (q (q (q (w 0x209c04f834f0e06 0x3ac02883c90146 0x28420d800d003e 0x13c06580c300aa) (w 0xa40758095022e 0x2461878090809f 0x13e0148803009d 0x166427983c71b2d)) (q (w 0x259c5e284590b72 0x249447d87711376 0x1ba429d85790aee 0xbc44b686e30dca) (w 0xb5c1118275000a 0x13a41638204812b 0x27e0758029001a 0x1c40c9848313c5))) (q (q (w 0x30c64e813d05ae 0x144006801f0972 0x24401588af0446 0x22bc4498223061e) (w 0x1444d1809f1156 0xac006801f01d6 0x9b2048c04f0052 0xab42f885bb0bb2)) (q (w 0x2b4038866b0186 0x22bc1e4822305ae 0x13c04881431052 0x12e42ee80290056) (w 0x13a400f80eb00a2 0x117c6c84029801a 0xb243b68e03110a 0xf2406188e31536))))))) (q (q (q (q (q (q (w 0x13a425c80ad00e2 0x22ba015c30f1346 0x34685802b0b1e 0xa421d8441048a) (w 0x14400f80eb002a 0x942c78d128057 0x5421d8441048a 0x7ec04080a2809f)) (q (w 0x9d400286ab009e 0xb5c06080bf1136 0x7c0288631047a 0x3407589a3028a) (w 0x10ec2208245004a 0x88c0274071802a 0x110412289a300e2 0x13e07580150876))) (q (q (w 0xbdc3bc8c8d0549 0x254404a87b30222 0x13c061858f0712 0xb5c01580250936) (w 0x34274801f00a2 0x10ec22082451346 0x3607580150052 0x560638c530601)) (q (w 0x275a00fc5d909fd 0x314c23a80198032 0x7400c4029890a 0xae1848c9a8033) (w 0x186a027c5770b59 0x14623683151232 0x23ec12c81d51c11 0x2aac0614071861e)))) (q (q (q (w 0x2462bb839a8103 0x25623d848f0031 0x295a04fc2af14c5 0x38d452a40a1872e) (w 0x3441740a39206 0x2b608c8c8c814b 0x28ea063c4810259 0x126426040e58db6)) (q (w 0x2dbc06140eb877e 0x3de12580c281df 0x30a080c43f0201 0xb140614129937e) (w 0x5260a880c28283 0x30a0a6c26f0185 0x23bc061415191da 0x63613880c282bf))) (q (q (w 0x30a0c8c2730185 0x91c061415782ae 0x6e612480c28337 0x30a0e1c2bf0185) (w 0x56406141d18582 0x58e0b180c282b3 0xb320b2c25502c9 0xb2406141d584aa)) (q (w 0x7c656080c283bb 0x30a0ffcb7f0185 0x2df406142019872 0x81e5a280c2840b) (w 0x30a105c9a10185 0x166c061420d8fe2 0x8b65a380c2841f 0x30a099c1330185))))) (q (q (q (q (w 0x17ec0614239930e 0x91e3e280c28477 0x30a124cc9d0185 0xbdc061424b8b26) (w 0x96635a80c284a7 0x30a131cb290185 0x95439142699692 0x9ae2dd80c284ab)) (q (w 0x30a136c5070185 0x1d1c061426f86da 0x1f603e80c284e3 0x30a139c5870185) (w 0x347c061427d85d2 0xa4619080c2850b 0x30a14fca2f0185 0x26406142998532))) (q (q (w 0x7e00f80c28133 0x2a2038c0710185 0x3444c40c387b6 0xd32153c8a1054b) (w 0x622159c1991aca 0x3441478ad50342 0xa9c01288a88343 0x6e40e1818c857b)) (q (w 0x68e15881a28387 0x1d0a06ac02501a9 0x252426742bf828a 0xad41cb42c1933a) (w 0x3e636780f91b02 0x22a2162c2470bdd 0xb3645882c9801a 0x56e234815b1501)))) (q (q (q (w 0xb1616285cb09f9 0x2a0415b885519b5 0x7740f942d588d2 0x70607b81c085b7) (w 0x1352173c9550b31 0x7dc23b42e98bd2 0xbde020865c85eb 0x20da17dc5e70845)) (q (w 0xf2440a40a5814a 0xc06101851a85fb 0xc1618483c10689 0xc2e2f383fb085d) (w 0x23603d83830119 0x52a188c43b19c9 0x9dc06a414b83ba 0x336c27787308627))) (q (q (w 0x240c23482b70c2e 0xe4c210805c862b 0x13dc3288aa90ce2 0x119c1a28041016e) (w 0x1061e48b8b1122 0x37c202ec4ad03c5 0x26b20f1c783001a 0x12943c1431787ae)) (q (w 0xcae25c869e8643 0xcaa1a4c11f07ad 0xaf2195c2cd0b2e 0xcae19589ad001a) (w 0x12cc44683a50e3d 0x41c08680dd01b2 0x50e0358142820f 0xd763138b8f0c51)))))) (q (q (q (q (q (w 0x29403380611119 0x19e2fc862c80c3 0xd3c1a2802305ed 0xbde23482a68047) (w 0x3ea1afc00d11d2 0x584632408d811a 0x13b436e40138026 0x28ac62680671552)) (q (w 0x26744818af919be 0x5861f482b70bee 0x4541e28097068d 0x107434b8aa917f6) (w 0x34ac4b38535093e 0x1e7417782ed1972 0x1b9436986fb0e42 0xadc05c80b702c2))) (q (q (w 0x282c13b85f707d2 0x31340e78374812f 0x1e5c3ab87dd0812 0x1b3c33489b10dca) (w 0x119423686cd133a 0x25c5408ca504c2 0xfa415b85f71416 0x586023834a812f)) (q (w 0x4741e1426180ae 0x6be0d780a484ef 0x7ca0acc1590149 0x3dc0a643478bb2) (w 0x67e187819e86c7 0x33c02583470855 0xd1e1ea87828097 0x7ca1b2c70701a9)))) (q (q (q (w 0x18c05243678ba6 0x10ec006890e80c7 0x6ae0d580a486d3 0x32340ff87791119) (w 0xb4c10d839e86db 0x1c6c11b82ef05e6 0x9e01380bc8437 0x66c16e81f11c25)) (q (w 0x384c123815e817b 0x2f44468151005e 0x335412d82991602 0x33543f041518022) (w 0x8b411d415182a2 0x444064802f048e 0x2c043b342f38022 0x440648299017a))) (q (q (w 0xdd62f0842286e3 0x54408883710fa9 0x22408342f385e6 0x1f843e080bd05c2) (w 0x440cd84350402 0x334064811302a2 0x2f617983750222 0x1f843e0836d19e5)) (q (w 0xbcc0898375017a 0x18aa05ec1510222 0x19b406a410796d2 0xbce0918c8c82a3) (w 0x37e200ac01b0029 0x48402e401b80ca 0x486008832680bb 0x2132193c5e118d5))))) (q (q (q (q (w 0x3412c436d8a72 0x98e15b826284b3 0x3521b8c53b140d 0x15e404843759416) (w 0xa4e16f82928123 0x2ec20fcc1f901a9 0x248406f42df8bee 0x4e6110813881bf)) (q (w 0x2921bbc52f0149 0x8c4052422f845e 0x54e0a980a48463 0x2920a4c1490149) (w 0x14ac052437b8a5a 0xe0e29080a486fb 0x2921c4c5250149 0x8ac0524235846a))) (q (q (w 0x8a611480a48457 0x292035c06b0149 0x55c052406980d2 0x5d60ba80a482af) (w 0x2920bbc1770149 0x5f4052417982f2 0x5560aa80a482fb 0x2920bdc17b0149)) (q (w 0x69405241a7834e 0x6b60d680a4834b 0x61a052c1a90149 0x62c0c441878316) (w 0x59e0c581668313 0x14da0b2c18b02c9 0x62c29841a98316 0x1b60c5806c8717)))) (q (q (q (w 0x14a0c5c5890449 0x15c43240538a72 0xddc2218b36844b 0x22340068760871b) (w 0x49e0938b528727 0xe6e03489810725 0x233a061c2350185 0x27b21cec8dd001a)) (q (w 0xe7e26384c5093a 0xe9e118822b0391 0x1dea0c9c2230325 0x5141878743099a) (w 0xe440018960875b 0x65c1a7834b008e 0x51418786af0df6 0x7403b83ac876b))) (q (q (w 0x2edc07a838f01c2 0x117c23382ad056a 0x1dec18a8b8b14b6 0xed44a488fb0e86) (w 0x19402f81930726 0x10e445f80e900aa 0x48c0a2830f059a 0x7667388a10162)) (q (w 0x38640c861d11c9 0x22fc09c8bbf0f81 0xb9218ac0b1061e 0x2aec69f805703ee) (w 0x1abc0a282230326 0xb9615a82af0eda 0x293a1d6c8190c39 0x382112cae7044a)))))))) (q (q (q (q (q (q (q (w 0x1f04187845f05ca 0xadc47481450b92 0x89446a865710d2 0x2dc15782b50d5e) (w 0x38605880b911ba 0x23941c78bf30759 0x1f0418782e51552 0xadc47481450b92)) (q (w 0x89446a865710d2 0x2dc15782b50d5e 0xb9605880b911ba 0xf243a8855b14b5) (w 0xd545f889650e32 0x1bec18780e105ca 0x13dc3ad82b5056e 0x38605880030dee))) (q (q (w 0x3841a883c112c9 0x1bec18780030dee 0xabc11282610162 0x2e405b830f11ba) (w 0x38637d86af0162 0x1abc02b8161032d 0x103c12f41618df6 0xe4411f81b313da)) (q (w 0xd3c1a58be50782 0xc0a2830f1aea 0x2c405b80b90cb2 0xe643f9855a84c3) (w 0x1d4452d832f06a2 0x8fc12f86cb0742 0x6d60a2830f036a 0x6a42d185811c09)))) (q (q (q (w 0x138c2a4851b0a2e 0x23a451f8a5b17e6 0x206436583a10ea2 0x6a60a2830f09d2) (w 0x1ac40b981f505d9 0xe3c46a85e30352 0x194435286e5059a 0x5a432c8be50652)) (q (w 0xc37b81b5044a 0x5140b084f70eb6 0x1abc3b680e1061e 0x237405880b70172) (w 0x1bdc1a0896501d2 0x58413080b10006 0x1bec070830f028a 0x5ce07488dd0d5e))) (q (q (w 0x1b3c3a88d6704bd 0x27b4202871d0e32 0xd1418283bb0366 0x3840b0800302e6) (w 0xc3c46e80e90df6 0x38605880b9028a 0xc5400e81390f81 0x339c450830f0162)) (q (w 0x761668439117e 0x22fc472874b0fcd 0x6a615b8ca482e7 0x26c436787951bf5) (w 0x12a419041b38e3a 0xce0198164836b 0xa3c16785d709f5 0x23f42f2817d0512))))) (q (q (q (q (w 0x18c1c941f5924a 0x98602c8198844b 0x17641fb83270725 0xc1618f895e85cb) (w 0x27540d6824d074d 0xc7e18f8b708643 0xb162f782c50be5 0x642106c1590419)) (q (w 0xb9427e432782ae 0x257a172c6df053e 0x5f41cd40318062 0xd0609982e4865f) (w 0x6b2106c37b0419 0xd3e144828f1336 0x3521a8c231035d 0x22da04bc2d7012e))) (q (q (w 0xe4645f8355801a 0x3fa1cdc2b11259 0xddc50140ff8ea2 0x6ae1a781aa8743) (w 0x1240e48149035d 0x140a024c1a702ee 0xe4a0bbc56b02aa 0xd3e03181a780d2)) (q (w 0x5ec13943a7849e 0x1fe03f835882f7 0x8a020c4030081 0x232011c0b70806) (w 0xc1c03d8cdb055a 0x1240d381ae811b 0xdf411d81c30456 0x342024c15906c6)))) (q (q (q (w 0x3f446b41a780d6 0x9ce04581e281fb 0x184a1a8c14906a1 0x376c0338aa90aa2) (w 0x7ac1bf83de875b 0x2a603a80a90752 0x14141c28d0d0321 0x139c1c181590a06)) (q (w 0x8ac0bc81ac83d7 0x48c61a41ad8712 0x65409e81c286ff 0x6560b482030392) (w 0xbc21c1cb550319 0xdb2097c12f017a 0xdb6308860f08da 0x1ffa1c2c05717f5))) (q (q (w 0xadc40843a9847a 0xadc0bf43b585aa 0xede21a812082ff 0x22061c0770185) (w 0x10d44d443bf8246 0x26041a743c587e6 0xc861c4817d0642 0x4641df8273014d)) (q (w 0xf1e035823504e7 0x9cc1efc3d503c5 0x322139c2350012 0x179c146824f069e) (w 0x14ec6d78286849f 0x384c5b343e18a7e 0xf8e00881cb056a 0x1aa20bbc17717e9)))))) (q (q (q (q (q (w 0x15ac51a80190962 0x290a00cc0110ad2 0xb2c31343fd8406 0x4422743ff8ba2) (w 0x12f410d89ec8813 0x86c1ac440d893a 0x86e24b83c1097e 0x1ec0ef8033020d)) (q (w 0xce31580fb0b9e 0x1ee1a283850699 0xc0c0cb813d0035 0x2fec19f803b008e) (w 0xc2c1f38405060e 0x86c03d8329085e 0x442f38493092e 0x15e410a8d3e8037))) (q (q (w 0x11e11f809e8077 0x26744c183e30fb1 0x99426b86e50af2 0x73204fc6c300fe) (w 0x2a544c18c170aee 0x72431581cb0a92 0x174c12681750586 0xb4c167828d0512)) (q (w 0x13a083c01105b2 0x11c04f404f893a 0x9943738a0d0046 0x118402789ed0d86) (w 0x157204fc3c908ce 0x16444e1826709de 0x1dc4175821f0432 0x1e743d08d3d0d9e)))) (q (q (q (w 0xf2438885770f4a 0xe542bc8236832f 0x65c4f6807f1a7a 0x73625e846708c2) (w 0x343dd843b034d 0x27c0d3c1110226 0x106c13a82870bce 0x41a04fc00d01d2)) (q (w 0x118422f809f034e 0x9d414385e708ce 0x27e07483c90836 0xb84161867916a1) (w 0x1f843258117049e 0x4425c845f013e 0x45c1a780d0813f 0x1f7c068c43b06d2))) (q (q (w 0x27e04f810791ca 0x2834020c73d0081 0x1b9437386eb1292 0x15e426b41a78172) (w 0xf8203fc07f1306 0x1f320efc37312fe 0x10ec1b4834f12e2 0x11c2d3807e842b)) (q (w 0x13c3618265034e 0x1fe1e4846708c2 0x2f141578cef0f49 0x69e25e823d039a) (w 0x1b644a48ac30081 0x2c05c86d30dae 0x21a2020c07f034e 0x14020807f842a))))) (q (q (q (q (w 0xb5c03f40418836 0x182420d81df0082 0x9ca020c107013e 0x25d4005407f8232) (w 0xc4204fc2d705de 0x7bc072410786ee 0x15ec31c896d0f4a 0x282072c2d7093a)) (q (w 0x244c50886db007a 0x16b41cf83990e82 0x37fc4c18c170776 0xad416b8047046e) (w 0x25240a7404793be 0x85c17886e5133a 0xfb41a782730f82 0x45c06280ab0002))) (q (q (w 0x139c0bb4001847a 0x28600883890abe 0x1b5a000c0010fc1 0xaac01e80451956) (w 0x451a87e0807b 0xc3c16b841b007a 0x9fc0e986d28003 0x1624304830f0002)) (q (w 0x232a000c2d7047a 0x1d7446a80010142 0x27b436186a30d16 0x237402381ed01ca) (w 0x119c02081071116 0xe7a000c45f08c2 0x260c0db83bb0e82 0x11615782b5046e)))) (q (q (q (w 0x1e9401184bb1769 0x1b5c36d82a31586 0xc155816f007a 0x97402280e513da) (w 0x106c0008403013e 0x104083888b11ba 0x616b846108ce 0x1f840358a3504e5)) (q (w 0xe08881130f82 0x21a402081070002 0xc82000c041020e 0x446a80238022) (w 0x1f02000c041020e 0xf61dc83cb078e 0xa9a020c09f13bd 0x1b02000caa50002))) (q (q (w 0x23a423488a108be 0x1b0445040458002 0x1143f682f6808f 0x27c06887e2813f) (w 0xa32000c001008a 0x4470981c9049a 0x11c60e82a6808b 0x23a2023c45f08d2)) (q (w 0x27e02388a1154a 0x5140c980550629 0xbcc1c940a18972 0x3cc06c80ab8702) (w 0xc02062c12300ee 0x1e0c38a83310b06 0x193404480c51726 0x4427385e3146a))))))) (q (q (q (q (q (q (w 0x28446587e1018b 0x117c20181390f82 0x404f804711d2 0x1dc40b940a191ca) (w 0x19bc26282ad0e76 0x34647283c90972 0x26743b88dcb05cd 0x127411186e50dd2)) (q (w 0x118444588dd081a 0x1f02072c8e508ce 0x3940688113018a 0x28405888cb0fc2) (w 0x23a4000845f0792 0x2354472809f008e 0x106c00e80cc8143 0xb2c0b240cd822e))) (q (q (w 0x157c6f38033006e 0x45c06688cb002e 0xce20088e90fc2 0x27c023800108be) (w 0xd82000c8d50142 0x343ec8047822e 0x2162000c001013f 0x41aa403f807e)) (q (w 0x1e346aa833a8143 0x10dc00684ab0ffa 0x117c00687d9024a 0x17ac3f040a18142) (w 0x30e03580c2819b 0x28400080cd117d 0x2861148e0c8003 0x39646b84691131)))) (q (q (q (w 0x3ce3598ac30565 0x78a083c5791271 0x1e0a08cc48b08f2 0x440e4413997be) (w 0x5be00882c2829f 0x802040c0110101 0x445fa41738022 0x64e008820882ef)) (q (w 0x8ea0d3c0111c25 0x4454341b78022 0x7360088b2a8393 0x19320e9c0110d51) (w 0x4429941df8022 0x80600883aa83df 0xc6a104c0110535 0x4402442158022))) (q (q (w 0x4600881948093 0xea0cac2010725 0x3052100c66706f2 0x86620d8ce707e6) (w 0x339c4bd83050329 0xc8a0cac3f30836 0x6bc28480690996 0x21dc10c415582aa)) (q (w 0x5a421a81950766 0x1044ec87e11142 0x10611e85e30836 0x1cc1d18dd91119) (w 0x95c06c887b014e 0x22c13b81091486 0x1e0a084c1170962 0x1f82098cb930262))))) (q (q (q (q (w 0xbcc4464169858e 0x116c0a741af8702 0x2a210cc0a102de 0x8640b7822f02a6) (w 0x21a2054c0730142 0x1ac19787c1037e 0x54e46a800100c6 0x23940a989970191)) (q (w 0x10c1cb4153917e 0xbc465c89f3172a 0x1cd437686db124a 0xabc01e84c70e82) (w 0xc0208a35056a 0x106c16b815b11d2 0x8f41c488dd0002 0x228446a802310d2))) (q (q (w 0x1f840a988bf086a 0x5b451d400382d2 0x1cdc36d89490016 0xf2402784c70e82) (w 0xf649d82fc8047 0xc244c18c17032d 0x102c1578dff07d6 0x26746e582c1080e)) (q (w 0x28cc07940419292 0x32436b809500aa 0x178c20d800b018a 0x139c47288bf0792) (w 0x2e13a811711aa 0x25ac4dd851912c9 0x1cdc3b6879d0dea 0x1046ff82370df6)))) (q (q (q (w 0x8c3e0800b06ae 0x416b820103ae 0x22fc1e488dd1116 0x228446588e50446) (w 0x106c00e8609086a 0x10bc1ff81d28017 0x102404a83310962 0x3ca00cc5e30032)) (q (w 0x4ac63b873b0aea 0x88c1e4805b0226 0x21a432580188047 0x139c01187c10016) (w 0x239420d801d1196 0x446a85e3117e 0x6620d815a8017 0x1adc4ac8a0d0035))) (q (q (w 0x1e5c3c8849d0dda 0x21a42fb89e10de2 0xadc54080b70032 0x2374445800b11d2) (w 0x1f0421a88a10792 0x7446584e70046 0x178c45f88e50836 0xb1c3f0800111aa)) (q (w 0x2eba005c0030fc2 0x21dc1f986c101ce 0x1c01940198bc6 0x2c00188d51196) (w 0x6e55288a10c12 0x420d82bf01c1 0x6c00ec8bf0006 0x6200dcaa51142)))))) (q (q (q (q (q (w 0x162401c4019886a 0xca41dc807a8047 0xfe42b1842f0b6e 0x2e4c3c181d3088e) (w 0xa72019c21111ba 0xce10880330ac2 0x15d40e984930c65 0xf6c2db85af0466)) (q (w 0xed416781310ac2 0x17dc4b586470066 0x1bec3a980b70bc6 0x21a416a879d0e6e) (w 0xadc44187c10046 0x228400088bf1502 0x235428e88e90032 0x64450801d1196))) (q (q (w 0x2c00188d50036 0x2182000c0cd0fc2 0x27c0004003801a 0x2e00688d28003) (w 0x55200cc00d0fb1 0x6e0dd82310ac6 0x10ec2ef83770be1 0x8e01c88d6803b)) (q (w 0x2bba019c0db029d 0x21c019403983b2 0xd4c602888d0576 0xce2bf83d50116) (w 0x27430281e503a9 0x33b2020c9891316 0xebc4da404385c2 0x10b410e404f93fe)))) (q (q (q (w 0x1ac1e9407b94de 0x3161e981de810f 0x1cdc3ca80eb0759 0x11a41b28cdb1362) (w 0x37644688572819b 0x29c58483a3074a 0x1ac054822902f2 0x29e0ef8089023a)) (q (w 0x175c6a984f90ec5 0x50c20b89790b9a 0x15d41fb80d9016a 0x88c4e381af0192) (w 0x12340ef8089014e 0x23543f087c1023a 0xb5c24d83c912a2 0x445888e9135a))) (q (q (w 0x29e25c864b11ca 0x2a60898a5d0841 0x1c0a05ac23d13e9 0xca405a834501f2) (w 0x29409e88d507ca 0xc1c19284e906fa 0x1cc1dc83f5082e 0x287c03f82e30406)) (q (w 0x3140e281ed0142 0x8d40ef80c300d6 0x9d424d80a90f82 0x2fc05382d7047a) (w 0x26b424686310182 0x222c46e811711d2 0x445884b90fc2 0x295c10b83968143))))) (q (q (q (q (w 0x1d0437686db05e2 0x1fc3e081130842 0xabc576809d069e 0x126c05082ad056a) (w 0x18c406080a705ae 0x45c47489ad091a 0x445887e111ba 0x6ec0b2801680ff)) (q (w 0x12340ef82f30286 0x108204ec1170192 0x235404e87c1021e 0x22c424d87e100fe) (w 0x447489ad05ae 0x304013407f814e 0x1b3c31881a904be 0xadc0ae87a50626))) (q (q (w 0x4458823d00fe 0x380c03580c8804f 0x7d439a8a750f82 0x1fe45888d50936) (w 0x25e422b85a90965 0x60404481d30ade 0x69c0e687c1009e 0x102406881e70226)) (q (w 0x1794325849b091a 0x22c43f0811711aa 0x2504097409d8972 0x288a050c5f70446) (w 0x28416989830122 0x1ec49881c70af2 0x88c1e482b70bee 0x23a404e89ac80f7)))) (q (q (q (w 0x1fc11181fb00f6 0x126c46e888b11ca 0x4458802710d2 0xa3c1d381aa80f7) (w 0x23542f2838902fa 0x1fe03d802710d2 0x246210894f0e55 0x107a04ec1851bb1)) (q (w 0x23f4194804f1806 0x1941de40a1924a 0x29624681ee80cb 0xce00480330f05) (w 0x8cc12a8c0b0231 0x23a447982cf0066 0xe4c039898b014a 0x1ec5818065013a))) (q (q (w 0x21a405089250f82 0x1fc0488e03004e 0x22c425c849b0fc2 0x361454040338002) (w 0x291c0a8835f065a 0x9c45089ad01aa 0x4e2050c0011162 0x262c12a82330012)) (q (w 0x69c027809c8013 0x240398075111a 0x1e2c47489e108be 0x2c0c01980a500ca) (w 0x380c3e0807b0142 0x126c25c807f0122 0x21a43f080011162 0x26a004c8d5004e))))))))) (q (q (q (q (q (q (q (q (w 0xf2c08984210442 0x3ec3e0806f00b6 0x126c3f0811703de 0x1fc03d802710d2) (w 0x26b424688b1055a 0x400482b711d2 0x38c0a7400991aa 0x43408587830112)) (q (w 0x1962013c11d04ee 0x6a416883f1067a 0x5fc47e82810752 0x1ddc3b586db0d9e) (w 0x6ca019c23d0446 0x312a027ca79028a 0x1be2c684e1025a 0x136203dc0971141))) (q (q (w 0xd429e898b1bfa 0x1204092843f0202 0x9041a7403585fe 0x22fc03fc43f136e) (w 0x3740c940918012 0x222c048807a8137 0x21a400088b111ba 0x2412d88be80f7)) (q (w 0x26f40be88d48123 0x1ec048834f1602 0x1a34450407b8fc2 0x22c446e888b012e) (w 0x44348009117e 0x14f404d87828123 0x1bc34f8644812f 0x1204092843f1162)))) (q (q (q (w 0x400488bf05fe 0x1b0a037c8a10fc2 0x1e84714870900ce 0xadc37487930e32) (w 0x139c31d80f28137 0x16c1e688d50bca 0x95204ec7710446 0xdfc26e81030072)) (q (w 0x25c1ec86a700ee 0x26c04e87c100ba 0x88c3c381fb1196 0x24446e888b0c8a) (w 0x239406a8125004a 0x4458806f00f6 0xf3a01cc009117e 0x1bb43e08915059e))) (q (q (w 0x278404d8797013a 0x5c41c788cb056e 0x222c01c845f0052 0x1ec47280d511ba) (w 0x44588009117e 0xa6048806f0fc2 0xe66ba84110d5d 0x14f404b83d109b1)) (q (w 0xe43f088cb0632 0x120417f88e9056e 0x16c092843f07ae 0x22fc014807b0442) (w 0x8cc09340398012 0x23440e9806500ea 0x22c1a981d280bb 0x121463a87e10a7a))))) (q (q (q (q (w 0x1041e882e880df 0x10fc17f803509b2 0x22fc0148125062e 0x3ea020c0010012) (w 0x16cc19c81db0412 0x49428e84910ac6 0xf441ad80910bca 0xa42bf8009117e)) (q (w 0xc3c13c407591aa 0x1d40e440979aea 0xa428e84e7027e 0x2445f812511aa) (w 0x26bc4b140758122 0x24c3c4409b85da 0x26c167810d136a 0x139c03a87a70aea))) (q (q (w 0x228404b88cb0a3a 0x23542f282b70082 0x1f043f0822100b6 0x4092831711d2) (w 0x2445f807b0052 0x240c1b640418122 0x255c16c82d30f3a 0x53c2ba81cb0136)) (q (w 0x1474273813f0f4e 0xe445080971196 0x162424984ad0526 0x23542f285f7056e) (w 0x1f043f0822100b6 0x4092831711d2 0x2445f807b0052 0xb4c01540398122)))) (q (q (q (w 0xb7c1768565080a 0x1bb449289590396 0x1e2c3c883e90392 0x22841c780430f2e) (w 0x117c2408c7513c2 0x8843f080390082 0x1ec46e888b0f82 0x17dc45882b70b12)) (q (w 0x4092831711d2 0x24400488bf0052 0x95408183528057 0x17429e80770d4e) (w 0x49418b80910fc2 0x22fc01583dd0002 0xf7403780290012 0x22fc01481250056))) (q (q (w 0x235a004c0910012 0xd3c52f4029801a 0x3446b844106de 0x1f6408b869a8057) (w 0x1060048039801a 0x3402082bd1145 0x400482c901aa 0x36cc21683728087)) (q (w 0x17616387d880b7 0x2262005c00b0011 0x2942037c8b7026a 0x230c1bd83130c92) (w 0x24006889900de 0xe4402180410c12 0x89a037c001059a 0xbf40198741043a)))))) (q (q (q (q (q (w 0x13dc06683091aba 0xf2415b823d0762 0x26f2019c0b9016e 0x27bc58082e10312) (w 0x218405683810726 0x220c3ec87bb0066 0x39444c8b2f1502 0x3a415b80410c12)) (q (w 0x3402d8001059a 0xe4403780430012 0x110c02e400b8016 0x2e004800d0016) (w 0x2400680391131 0x2400680228067 0xb32011c00b0b12 0xe601980010626))) (q (q (w 0x1140d38235010d 0x44408987d90f76 0x1004074801b03f2 0x12e400082cd0066) (w 0x2184467800b06ee 0x2400680390daa 0x6c72388c28037 0x2423483e9001a)) (q (w 0xb3401980d5056e 0x12dc47a401b8002 0xb54390849b02a2 0x240068b391186) (w 0xadc02780390016 0x2a0405c80b707d2 0x416680d508d2 0xe4200dc0330036)))) (q (q (q (w 0x2c004801b071a 0xb3401280228073 0x8e00080330072 0x1abc06980550c05) (w 0x2e43bd8161024a 0x2c41878145016e 0x190c07485f31672 0x35415b80390016)) (q (w 0x110c01182cd0066 0x400d83910012 0x47c64381a08003 0x2e2f0800d0013) (w 0xe4a00dc0fd116d 0x12c41e140238106 0xce1998392804b 0xe621a83f31309))) (q (q (w 0xe4a020c3311751 0x2a9413e404380be 0x91c07340458002 0x41f9843502b2) (w 0xcc45348392809f 0x83a02dc5e312f6 0x23aa02ec4b90c96 0x7a02fc00103ba)) (q (w 0x7e000805f03ba 0x2f3a037c0010419 0x2bb42e385811af6 0x12340ee8177022e) (w 0x5c6f3800100be 0x1f8428e84e70132 0x5e000855f11aa 0x431e84410589))))) (q (q (q (q (w 0x17400bc01700eb 0x1dfc3dd405d8002 0xb5c46987d912a2 0x11041a040778936) (w 0x1dc430807b8002 0x5c02e800d0882 0x247400f4017859a 0x10fc23f8c5b16be)) (q (w 0x9f402280170722 0x410740178002 0x40e88c0c803f 0x78c2288cd8808b) (w 0x13c21a86c1048e 0xb341e2800102b2 0x1260008048809f 0x44c06480610f81))) (q (q (w 0x17dc16b8bef0222 0x6441b182ad0936 0x13c0008159002e 0x13c03f8390809f) (w 0x16c5c984b4809f 0xf1418f88d5076e 0x12e41f984350d82 0x10c445b405b859a)) (q (w 0x16e02d82cd032a 0xd1a02ec0010381 0x95c06e8a1f077e 0x18608e897d1486) (w 0x1f843e0805d035d 0x20e00b805d8686 0x120426c853d0fc1 0x78c1e8843f024a)))) (q (q (q (w 0xe4421f891f04f6 0x49406340878106 0x18240438645087e 0x247c13d81e3002e) (w 0x16c0418391087e 0x5ac6dd404f809e 0x1b0c542828304fe 0x7a41868275000a)) (q (w 0x417d405b87de 0x21a413888d48107 0x197a027c001009e 0x1922043c04f0a52) (w 0x17bc1b483c50046 0xc1400b8609010e 0xb3402785df07e6 0x8e02784011a16))) (q (q (w 0x1eea037c06f009d 0x21e1a1800d1626 0xe4200bc04f002e 0x8c027801719aa) (w 0x5e027844100de 0x5e00b8003009d 0x5e00b807b009d 0x40ac824904f9)) (q (w 0x18240f588d48047 0x8e00080490046 0x15840a78cc10261 0x178c273819d0386) (w 0x428e80990ea6 0x2e4c04687c6809f 0x1344b18a430f3a 0x35ec28b85750b02))))))) (q (q (q (q (q (q (w 0x13c0b18393066e 0x235427385e30a3a 0xb5c3f081ff022e 0x5c13e88a110d2) (w 0x287a026c0010972 0x4740ef837f07be 0x922027c00103ba 0x1c46a406f8002)) (q (w 0x5c0ee82db01ae 0x22c402680010abe 0x12c40b18032800f 0x2540c685c70ba2) (w 0x7fc3f386890c4e 0xea019c00103ba 0xac40d1805312fe 0xee2a885530bee))) (q (q (w 0xd6401d86611229 0x2cfc24e84970aa2 0xf241118469007a 0x42435b80108077) (w 0x2e4c0f18777004e 0x15242b5856911c6 0x7fc019820b00ca 0x239411189930f82)) (q (w 0x425c864b10d2 0x238c2a480328023 0x9f400886e90ee2 0xb5c32587e10076) (w 0x237425c800509d2 0xf2400b88a110d2 0x1c458800111ca 0xc4c43440078046)))) (q (q (q (w 0x1e00380171142 0x234c00080170295 0x4003827d001a 0x8e00b82a48023) (w 0x14a432f82cd0626 0x1c0068861000e 0xce23882cc804f 0x219c44f803b8626)) (q (w 0x5c0088609004e 0x1a008c0070972 0x27c16640238046 0x9e003802301aa) (w 0x18242c484b90075 0x1c0088023004e 0x1e003800d10c2 0x237a008c0d50591))) (q (q (w 0x225445080238886 0x9e0038017113e 0x53201dc0010281 0x40f9403d8002) (w 0x14e000818c809b 0x66a03dc00101ed 0x40dc408d8002 0x24e00081628123)) (q (w 0x3ba04ac00103b9 0x404040978002 0x27600081f08103 0x5ca04fc00103fd) (w 0x410240a18002 0x29e0008206814b 0x4ca054c0010175 0x421140ad8002))))) (q (q (q (q (w 0x2d600082388163 0x91a05bc001036d 0x412940b98002 0x30e00082588177) (w 0x92a062c00104d1 0x413540c78002 0x346000826c819b 0x9c206bc00104dd)) (q (w 0x403e40d98002 0x376000812880fb 0xa42070c0010509 0x414f40e38002) (w 0x3a6000827c81cb 0x262075c0010531 0x403840998002 0x3be00082da80e3))) (q (q (w 0xd9a079c00102b1 0x402540f78002 0x3e600081568097 0x52205ec0010179) (w 0x417240fd8002 0x40e00082c48203 0xc9a085c0010459 0x41a8410f8002)) (q (w 0x4a6000817a824f 0xe0a095c00103d5 0x40af412d8002 0x32c63c80428003) (w 0x4be05c850e8087 0x53a098c0070721 0x5c04c807d0b02 0xb3402281fd11aa)))) (q (q (q (w 0x3a406a855f0c82 0x4840498012808b 0x147421c84ab10ee 0xe4a03ec5e30ea6) (w 0x1362099c5e30f5e 0x4c0da8af70b56 0x10e4049800f033a 0x31d4092807d0a3a)) (q (w 0xaa2007c1fd0ea6 0x4cc03d80a507f6 0x14742f18125001e 0x7f421c88d509ce) (w 0x2bfc1c9400f8c12 0x432009c5cd0b96 0x35ec1d781870406 0x15fc25684910a26))) (q (q (w 0x23c19a89d280f7 0x16c203ec4ad0afe 0x20406485810306 0xe1c06880fb0026) (w 0x31d40f185610f8e 0x8c46a851d09ce 0x171c2e582a1024a 0x1f40538012811f)) (q (w 0x8c46a85cd011e 0x20405980f4811f 0x31d43d38581029e 0x147404c84e7002e) (w 0x4943f0808f00f6 0x2354024851d09ce 0x9c022800f0046 0x34472400f8262)))))) (q (q (q (q (q (w 0x3e007802391a6 0x6a013c0171131 0x2bc6534045800e 0x90c158813b0d22) (w 0x53a024c98306b2 0x1114474407b8122 0x48443b80d6811f 0x178c27384ab0082)) (q (w 0x38842de89f28123 0x249448082d702d6 0x10e404887e08127 0x4c4022800d01d2) (w 0x4c42f587d8808b 0x136c6aa80148123 0x12ac21c87fd0082 0x3432287e10236))) (q (q (w 0x182409885890122 0x235200ac00f008a 0x162400b89ad0256 0x4ba020c015001e) (w 0x4c4079804106f6 0x11600a88b08083 0x259c71a84a10809 0x17dc1f489250126)) (q (w 0xac405f80c106ea 0x98432840918572 0x4541cd869502d6 0x1be43b582f10316) (w 0x1c00286e30d5a 0x26615c800f0446 0x10742508ac30209 0x2444b38719093e)))) (q (q (q (w 0x23740028099124a 0x3c1ba82d70bee 0x544d682450082 0x2fc06080171142) (w 0x19c0244091808a 0x24044818a931102 0x26c37186e50af2 0x88c16b85f7122a)) (q (w 0x1c240c5849480cf 0x1be4389876b05e2 0x14371878b0d5a 0x2660078223000e) (w 0x16c71a818f0f31 0x240447e809303d2 0x2441b5849f0132 0xdd403382b10572))) (q (q (w 0x237412283e905ae 0x5c02289ad1142 0x3c0208015000a 0x1c221831c801f) (w 0x692003c00f0262 0x21a2007c06b0452 0x1e00380038006 0x5600380d9004d)) (q (w 0x1a00bc2cf012d 0xab402640278106 0x9e01382cc8083 0x126c234804114c9) (w 0x3542fb8007011a 0xb7400980b08083 0x47c04e80c9034e 0x23402083910fc2))))) (q (q (q (q (w 0x4e00380ad017a 0x2622180090a1d 0x4e01380130029 0x11600380d90fb1) (w 0x178406c808d0011 0x1041c88045000e 0x2f401380150026 0x178c0734007800e)) (q (w 0x10d41f981190fb2 0x3b406940098d82 0x1f4400487d28027 0x3e411280c88013) (w 0x56037809f022e 0xf145c9803911a9 0x2600482cd1142 0x1c04a848d1749))) (q (q (w 0xe60878392804f 0x3a201ec0f90079 0x287c521401f803e 0x1061ea84b10116) (w 0x116074835f1709 0x1f0402a846919c1 0x5405580c901d2 0x232c187809f022e)) (q (w 0x2aa00ac7e1000e 0x5408987c1013e 0x2fcc02740158fc2 0x13e04f8065146a) (w 0x16e4c98a3d159d 0x844a4805712ed 0x5ac1c986e513f2 0x2f940d1808505e2)))) (q (q (q (w 0x1b0c1ac82b100c2 0x6f44ee8493093a 0x13c074804506be 0x27c03288d50082) (w 0x2e1c46e80050802 0x16c3e0811d05ae 0x1f8443488cb061e 0x864728015000e)) (q (w 0x170c1f686571425 0x1d0c2028bab028e 0x25a43ce89491206 0x1162fb830f05ae) (w 0x3c414b80db0429 0x214040839300e6 0x11424980610112 0x3a42fb84690c2a))) (q (q (w 0x1940218041009e 0x8408887e1013e 0x100400a805b0f82 0xc3c46e8869000a) (w 0x5600388e51196 0x1bc07b80fd06b9 0x422010c007012a 0x12c4045802507fa)) (q (w 0x27c0328b5117e6 0x16c3f087c1022e 0x162443480950042 0x113432580e9000e) (w 0x2418780150b12 0x5600388bf1196 0x3ac06f80810071 0x4a42f380010216)))))))) (q (q (q (q (q (q (w 0x1de406f83928043 0x409182f301d6 0x67a000c5e70216 0x3a409e87c108d2) (w 0x23407780b70002 0x842f3810b1196 0x2400a88bf000e 0x2600e80019162)) (q (w 0x130a00ac2c90001 0x5200bc5f7002e 0x2600080330012 0xe42ef843b0095) (w 0x2416480950176 0x10cc60340098002 0x33200ac00707e6 0x5401889e50026))) (q (q (w 0x421983f30826 0x1eec187805a8027 0x2c4c00688c31132 0x11c3e680070876) (w 0x400485df0162 0x11c3ea40098026 0x416480010012 0x2600388ca8003)) (q (w 0x35407480c71141 0x1ec05040138002 0x561c481ad024e 0x5403584210f81) (w 0x23544b487a30e7a 0xa9a00ac0010936 0x54472401d8626 0x5f44e640138026)))) (q (q (q (w 0x21a400ac08d11aa 0x8601580138026 0x227c1d085cd01dd 0x4c0088021048a) (w 0x301a010c0010836 0x172c2e68007007a 0x9622083770be2 0x9468986490205)) (q (w 0x100401086090026 0x7600e8000804b 0x2f400b402b804a 0x11a4006849b10c2) (w 0x940008017807e 0x4e00980210056 0x14c096856702cd 0x9c2e885d900be))) (q (q (w 0x45c0038095091a 0x4c07488e50fc2 0x8600080d51142 0x246c01b80eb10ad) (w 0x39404e826302ce 0x174434808d017a 0x8400980070002 0x8426880008043)) (q (w 0x1dc36f88668043 0x3403a84410716 0x4c00080e9000e 0x110404340258042) (w 0x38c06740278002 0x3422088610202 0x940108013004e 0x4600882a48027))))) (q (q (q (q (w 0xc4c36a80b110c1 0x840068001054a 0x192c00f40138026 0x35445080130b12) (w 0xdfc192401f8002 0x176422f87c1082e 0x98c52a8a75021e 0x944481873d055a)) (q (w 0x25a416b879d0f46 0x1c24d80090a96 0x8600f80130002 0x1f5c05087f71185) (w 0x96003885f011a 0xab4128828b11a9 0x2340508175009a 0x84012854b10d2))) (q (q (w 0x7c00980010936 0x7c02e80008043 0x98c12840218042 0x21a446a808d0186) (w 0x8424d80090a96 0x8600f80130002 0x2422012c3131141 0x152c4508869017a)) (q (w 0x7c01080250012 0x2600980010936 0x7e00480c70051 0x192400484410205) (w 0x4c2c4801f0c12 0x106c00880088027 0x72008c0130002 0x4c00880170026)))) (q (q (q (w 0x61c880010012 0x1fc00040099ad6 0x1c00688c28023 0xb32006c0071196) (w 0x1a3400040098012 0x96c05a82248027 0x23441c94017821e 0x2a0c03480630992)) (q (w 0x8ac1c48581035a 0x150422f88d5000e 0x5c15680810076 0x26b4006800119a2) (w 0x3542fb83e90836 0x2400888a10fc2 0x258c12182f4803b 0x24044928ca70506))) (q (q (w 0x7840b3401f85ae 0x1c07d812d00a6 0x26b41a487e08043 0x1ef2012c41b0002) (w 0x8448b88f3055a 0x13642ec89b70926 0xbfc2a284d50726 0x145408f80350902)) (q (w 0x1f840038001087e 0x2400e802501d2 0x1f41c9402785ae 0x36c0a780791a46) (w 0x47c46880f501f6 0x16429a40298102 0x1c4c35b801f0332 0xa422f8a790e3a)))))) (q (q (q (q (w 0x7b40d8821302d6 0x124c24f8aa906e2 0xb5c00086371b5e 0x17dc09b83750fc2) (w 0x228446a800d07d2 0x3a446e8869004e 0x222c004801d004a 0x2a40b58bd0803f)) (q (w 0x367c41982950092 0x240c50481cf1712 0x1bb436d86b71292 0x7c3d2879d0f3e) (w 0x222c46e8375026e 0x94074800d0bee 0x9c45083e905ae 0x7e004801d10d2))) (q (q (w 0x127c50682f90695 0x25bc31b81f70dce 0x2e2013c9f905e2 0xb74146806d005e) (w 0x26bc0134029811a 0x88401482cf05e2 0x15405e82750f82 0x9c5808064804f)) (q (w 0x3ac064830f026e 0x22841f487e1023e 0x3a42fb801f0026 0x240068001004a) (w 0x8200ec8dd003a 0x3354000401f8bb2 0x76011801d0043 0x484065802d01b9)))) (q (q (q (w 0x12e408f84390036 0x419580010956 0x41a00dc7e101d2 0x258c4408a551b7a) (w 0x1b8c37289251206 0x8e00e854b0bee 0x312007c13d001d 0x3fc7044025859e)) (q (w 0xc1c026813d055a 0x151420c85d901c2 0x421e801d0902 0x2420d832a804f) (w 0x7c2a240298002 0x194c1568481024a 0x21a4014843f011e 0x88c000800d0972))) (w 0x8c01d0022 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,224),(1,1490998),(2,1491011),(3,229),(4,86),(5,75264229467177690473054367),(6,100),(7,788221203986055205),(8,16644743350),(9,213),(10,16644497448),(11,15101034536),(12,2039966),(13,2031740),(14,112),(16,249),(17,97020909187529510201344062),(18,15503646783),(19,136903492870245),(40,37783433377473435775156301),(56,1878069771674361941),(64,1548462),(70,1499315),(71,16912449632),(81,567611759503734255396903468784800263159852),(94,1499169),(106,8322211925),(188,127005338427432),(339,1736788),(405,16980386006),(462,107),(715,139104932864213),(809,4612194980714644955184),(846,68726724976688),(879,136904768684215),(1055,1657393389933207569),(1204,210015110283319),(1252,4612194985665198800944),(1324,37783433377473435774976036),(1613,262472003526792244406432153644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695792 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x442cb8027011d 0x4600680010972 0x425c832b011d 0x1f0200fc0090836) (w 0x20fc52c8179001e 0x23543b682ad0102 0x17dc0008071002e 0x7c00e88cb1142)) (q (w 0x3e01080070022 0x1e744b480511935 0xae42bc85770146 0xb5c32989c9073a) (w 0x17dc2a5869d0006 0x3415380d507d2 0x74008800f0446 0x54001c0050012))) (q (q (w 0x237401182f0800b 0x228400d88cb1116 0x88c00180bd0026 0x94003801d000a) (w 0x64002c00311aa 0x110c00586de800f 0x14001808d0002 0xe)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h28 h32 h36 h44 h51 h52 h58 h59 h63 h64 h74 h75 h76 h78 h92 h96 h100 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695792 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4000,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1159 85),Z2117,(R u121 Z3137 121)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4091,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R (R Z1365 u28 28) u59 59),(R u78 Z2368 78),Z3415⟩,⟨Z764,(R u101 (R u65 Z1698 65) 101),(R Z2588 u122 122),Z3658⟩,⟨Z980,(R u101 Z1935 101),Z2839,Z3841⟩⟩,⟨⟨⟨Z35,Z4018,Z35,Z35⟩,(R u32 Z1199 32),(R (R Z2193 u44 44) u59 59),Z3199⟩,⟨⟨Z401,(R Z4121 u60 60),Z401,Z401⟩,(R u85 Z1484 85),(R u63 Z2399 63),Z3495⟩,⟨Z812,(R Z1759 u100 100),Z2677,Z3718⟩,⟨Z1025,Z1983,Z2889,Z3884⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4039,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1245 57),(R u76 Z2265 76),Z3304⟩,⟨⟨Z532,Z4139,Z532,Z532⟩,Z1533,(R (R Z2456 u44 44) u64 64),Z3525⟩,⟨Z896,(R u36 Z1825 36),(R u101 (R u85 Z2736 85) 101),Z3764⟩,⟨(R u85 Z1064 85),(R u36 Z2022 36),(R u57 Z2927 57),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z173,(R Z4058 u51 51),Z173,Z173⟩,(R (R Z1311 u28 28) u58 58),Z2330,Z3331⟩,⟨⟨(R u78 Z651 78),Z4158,(R u78 Z651 78),(R u78 Z651 78)⟩,Z1596,Z2487,Z3613⟩,⟨Z928,(R u101 Z1892 101),Z2791,Z3818⟩,⟨(R u85 Z1108 85),(R Z2060 u100 100),(R u121 Z3029 121),(R (R Z3978 u15 15) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4004 u51 51),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1169 85),(R (R Z2141 u44 44) u58 58),Z3158⟩,⟨⟨Z334,Z4096,Z334,Z334⟩,(R (R Z1388 u75 75) u92 92),Z2372,Z3428⟩,⟨(R Z772 u75 75),(R u36 Z1723 36),(R Z2593 u122 122),Z3665⟩,⟨Z985,(R u101 Z1939 101),Z2859,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4024,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1214,(R Z2219 u75 75),(R Z3207 u122 122)⟩,⟨⟨Z405,(R Z4126 u51 51),Z405,Z405⟩,(R u85 Z1493 85),Z2413,Z3505⟩,⟨(R u76 Z821 76),Z1765,Z2684,Z3724⟩,⟨Z1038,(R u101 Z1988 101),Z2897,Z3898⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4043 u51 51),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1268 121),(R u37 Z2278 37),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R (R u76 (R (R Z612 u74 74) u75 75) 76) u92 92),Z4144,(R (R u76 (R (R Z612 u74 74) u75 75) 76) u92 92),(R (R u76 (R (R Z612 u74 74) u75 75) 76) u92 92)⟩,(R u78 Z1545 78),Z2467,Z3566⟩,⟨Z901,(R (R u36 Z1841 36) u52 52),Z2753,Z3774⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2028 36),(R u121 Z2936 121),(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4062 u60 60),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1319,Z2341,Z3338⟩,⟨⟨(R u78 Z701 78),(R Z4165 u60 60),(R u78 Z701 78),(R u78 Z701 78)⟩,(R u32 Z1609 32),Z2541,Z3617⟩,⟨Z936,(R u101 Z1898 101),Z2796,Z3825⟩,⟨(R u85 Z1112 85),(R u57 Z2067 57),Z3095,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1182,(R Z2164 u122 122),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z346,Z4100,Z346,Z346⟩,(R (R Z1392 u75 75) u92 92),Z2376,Z3449⟩,⟨Z777,(R u36 Z1727 36),Z2641,Z3680⟩,⟨Z995,(R u37 Z1959 37),(R (R Z2880 u52 52) u64 64),Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4028,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1221,Z2250,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z449 65),(R Z4130 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1504 32),Z2426,Z3510⟩,⟨(R u21 (R u1 Z847 1) 21),Z1808,(R Z2696 u100 100),Z3752⟩,⟨(R u21 Z1044 21),(R u101 Z1998 101),Z2907,Z3904⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4047 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1280 121),(R u101 Z2304 101),Z3319⟩,⟨⟨(R (R u76 (R Z616 u75 75) 76) u92 92),(R Z4149 u51 51),(R (R u76 (R Z616 u75 75) 76) u92 92),(R (R u76 (R Z616 u75 75) 76) u92 92)⟩,(R u32 Z1554 32),Z2473,Z3572⟩,⟨Z920,(R u37 Z1873 37),Z2767,Z3780⟩,⟨(R u21 Z1081 21),Z2045,(R u121 Z2940 121),(R Z3970 u15 15)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4083,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R (R Z1339 u74 74) u122 122),Z2356,Z3352⟩,⟨(R u78 (R Z718 u74 74) 78),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z2562 u52 52) u58 58),Z3644⟩,⟨(R Z959 u51 51),(R u37 Z1908 37),Z2803,Z3829⟩,⟨(R u21 Z1131 21),(R u57 Z2080 57),(R (R Z3102 u92 92) u122 122),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4012 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1191 32),(R (R Z2169 u74 74) u122 122),Z3186⟩,⟨⟨Z377,(R Z4117 u51 51),Z377,Z377⟩,Z1470,Z2387,Z3472⟩,⟨(R u78 Z805 78),Z1755,Z2645,Z3712⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1970 37),(R (R Z2885 u52 52) u64 64),Z3880⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4032,(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z1230 u96 96),(R u76 Z2256 76),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z479,Z4135,Z479,Z479⟩,(R u32 Z1515 32),Z2435,Z3517⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1813 u100 100),(R u37 (R u21 Z2710 21) 37),Z3760⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2011,(R u57 Z2923 57),Z3910⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4054,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1294,(R u101 Z2320 101),Z3325⟩,⟨⟨(R u78 Z645 78),Z4154,(R u78 Z645 78),(R u78 Z645 78)⟩,(R u63 (R u32 Z1562 32) 63),Z2483,Z3578⟩,⟨Z924,(R u37 (R Z1888 u5 5) 37),Z2776,Z3811⟩,⟨(R u85 Z1104 85),Z2052,(R u121 Z2944 121),(R (R Z3974 u15 15) u51 51)⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4087,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1355,(R u78 Z2362 78),Z3385⟩,⟨(R u78 (R Z722 u74 74) 78),(R u37 (R u1 Z1672 1) 37),Z2579,Z3652⟩,⟨Z969,(R u37 Z1915 37),(R u63 Z2815 63),Z3833⟩,⟨(R u21 Z1144 21),(R u121 Z2102 121),(R u57 Z3111 57),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4001,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1166 85),Z2135,(R u121 Z3138 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4092,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R Z1366 u28 28) u59 59),Z2369,Z3424⟩,⟨Z765,(R u101 (R u65 Z1703 65) 101),(R Z2589 u122 122),Z3660⟩,⟨Z981,(R u101 Z1936 101),Z2851,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4020,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1200 32),(R (R Z2194 u44 44) u59 59),Z3200⟩,⟨⟨Z402,Z4122,Z402,Z402⟩,(R u85 Z1487 85),(R Z2404 u15 15),Z3496⟩,⟨(R u78 (R u76 Z814 76) 78),(R Z1760 u100 100),Z2678,Z3719⟩,⟨Z1031,(R u101 Z1985 101),Z2890,Z3885⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4040,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1248 57),(R u76 Z2268 76),Z3307⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z4141 u51 51),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R u78 Z1536 78),(R (R Z2458 u44 44) u64 64),Z3540⟩,⟨Z897,(R u36 Z1831 36),(R u101 (R u85 Z2742 85) 101),Z3767⟩,⟨(R u85 Z1065 85),(R u36 Z2023 36),(R u57 Z2928 57),Z3916⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4059,(R u76 Z175 76),(R u76 Z175 76)⟩,(R (R Z1312 u28 28) u58 58),Z2332,Z3333⟩,⟨⟨Z660,Z4159,Z660,Z660⟩,(R (R Z1601 u96 96) u127 127),Z2488,Z3614⟩,⟨Z929,(R u101 Z1894 101),Z2792,Z3820⟩,⟨(R u85 Z1109 85),(R Z2062 u100 100),(R u121 Z3039 121),(R Z3979 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4005,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1170 85),(R (R Z2143 u44 44) u58 58),Z3178⟩,⟨⟨Z335,(R Z4097 u60 60),Z335,Z335⟩,(R Z1389 u92 92),(R u78 Z2373 78),Z3430⟩,⟨(R Z773 u75 75),(R u36 Z1724 36),Z2630,Z3666⟩,⟨Z989,(R u101 Z1941 101),Z2862,Z3873⟩⟩,⟨⟨⟨Z61,Z4025,Z61,Z61⟩,Z1215,(R Z2220 u75 75),(R Z3209 u122 122)⟩,⟨⟨Z406,Z4127,Z406,Z406⟩,Z1496,Z2415,Z3506⟩,⟨Z830,(R u36 Z1770 36),Z2686,Z3737⟩,⟨(R Z1039 u92 92),(R u101 Z1995 101),Z2899,Z3900⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4044,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1271 121),(R u37 Z2287 37),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u76 (R (R Z613 u74 74) u75 75) 76),(R Z4145 u60 60),(R u76 (R (R Z613 u74 74) u75 75) 76),(R u76 (R (R Z613 u74 74) u75 75) 76)⟩,(R u78 Z1546 78),Z2469,Z3568⟩,⟨Z902,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2764,Z3775⟩,⟨Z1076,(R u36 Z2029 36),(R u121 Z2937 121),(R Z3964 u15 15)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4063,(R u76 Z184 76),(R u76 Z184 76)⟩,(R (R Z1336 u92 92) u122 122),Z2343,Z3339⟩,⟨(R u78 Z705 78),(R u32 Z1620 32),Z2547,Z3618⟩,⟨Z941,(R u101 Z1901 101),Z2797,Z3826⟩,⟨Z1128,(R u57 Z2070 57),(R Z3099 u122 122),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4009,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1187 32),(R (R Z2166 u74 74) u122 122),(R Z3182 u64 64)⟩,⟨⟨(R Z349 u69 69),Z4114,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1393 u75 75),Z2382,Z3469⟩,⟨(R u32 Z797 32),(R u36 Z1728 36),Z2642,Z3707⟩,⟨(R Z1010 u28 28),(R u37 Z1960 37),(R (R Z2881 u52 52) u64 64),Z3877⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4029,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1224,Z2252,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4131,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1507,(R Z2429 u127 127),Z3512⟩,⟨(R u21 (R u1 Z849 1) 21),Z1809,(R Z2697 u100 100),Z3756⟩,⟨(R u21 Z1045 21),(R u101 Z1999 101),Z2908,Z3907⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4048,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1282,(R u101 Z2311 101),Z3321⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),(R Z4150 u51 51),(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,(R u63 (R u32 Z1557 32) 63),Z2477,Z3574⟩,⟨Z921,(R u37 Z1876 37),Z2768,Z3782⟩,⟨(R u21 Z1083 21),Z2046,(R u121 Z2941 121),(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4084,(R u78 Z284 78),(R u78 Z284 78)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2358,Z3359⟩,⟨(R u78 (R Z719 u74 74) 78),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z2563 u52 52) u58 58),Z3645⟩,⟨(R Z962 u51 51),(R u37 Z1910 37),Z2804,Z3830⟩,⟨(R u21 Z1133 21),(R u121 Z2093 121),(R (R Z3104 u92 92) u122 122),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1193 32),Z2170,Z3187⟩,⟨⟨Z379,Z4118,Z379,Z379⟩,(R u85 Z1475 85),(R u63 Z2388 63),Z3473⟩,⟨(R u78 Z807 78),Z1756,Z2646,Z3713⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1971 37),Z2886,Z3881⟩⟩,⟨⟨⟨Z88,Z4034,Z88,Z88⟩,Z1235,(R u76 Z2259 76),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4136,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,Z1518,Z2437,Z3519⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1814 u100 100),(R u37 (R u21 Z2716 21) 37),Z3761⟩,⟨(R u85 Z1060 85),(R u36 Z2016 36),(R u57 Z2924 57),(R Z3911 u51 51)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4055,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1296,(R u101 Z2322 101),Z3326⟩,⟨⟨(R u78 Z647 78),Z4155,(R u78 Z647 78),(R u78 Z647 78)⟩,(R u63 Z1566 63),Z2484,Z3579⟩,⟨Z925,(R u101 Z1889 101),Z2777,Z3813⟩,⟨(R u85 Z1105 85),Z2053,(R (R u121 Z2945 121) u122 122),(R Z3975 u15 15)⟩⟩,⟨⟨⟨(R u78 Z291 78),Z4088,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1358,(R u78 Z2365 78),Z3395⟩,⟨(R u78 (R Z723 u74 74) 78),(R u37 (R u1 Z1677 1) 37),Z2580,Z3653⟩,⟨Z970,(R u101 Z1932 101),(R u63 Z2826 63),Z3835⟩,⟨Z1154,(R u121 Z2106 121),(R u57 Z3112 57),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4002,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1167 85),(R (R Z2138 u44 44) u58 58),(R u121 Z3150 121)⟩,⟨⟨Z331,Z4093,Z331,Z331⟩,(R Z1367 u59 59),(R u78 Z2370 78),Z3425⟩,⟨Z766,(R u101 (R u65 Z1704 65) 101),(R Z2591 u122 122),Z3661⟩,⟨Z982,(R u101 Z1937 101),(R Z2856 u127 127),Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4021,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1201,(R (R Z2195 u44 44) u59 59),(R Z3205 u122 122)⟩,⟨⟨Z403,Z4124,Z403,Z403⟩,(R u85 Z1488 85),Z2409,Z3500⟩,⟨(R u78 (R u76 Z816 76) 78),(R Z1761 u100 100),Z2680,Z3721⟩,⟨(R Z1036 u92 92),(R u101 Z1986 101),Z2894,Z3886⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4041,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1251 57),(R Z2270 u100 100),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4142,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R u78 Z1543 78),(R (R Z2460 u44 44) u64 64),Z3563⟩,⟨Z898,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u101 (R u85 Z2745 85) 101),Z3769⟩,⟨(R u85 Z1066 85),(R u36 Z2024 36),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3961 u15 15)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4060,(R u76 Z178 76),(R u76 Z178 76)⟩,(R Z1313 u58 58),Z2335,Z3335⟩,⟨⟨(R Z670 u69 69),(R Z4162 u60 60),(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R Z1603 u96 96) u127 127),(R Z2511 u51 51),Z3615⟩,⟨Z930,(R u101 Z1895 101),Z2793,Z3821⟩,⟨(R u85 Z1110 85),(R Z2063 u100 100),(R u121 Z3040 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4006,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1171 85),Z2145,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z343,(R Z4098 u60 60),Z343,Z343⟩,(R (R Z1390 u75 75) u92 92),(R u78 Z2374 78),Z3445⟩,⟨(R Z775 u75 75),(R u36 Z1725 36),Z2636,Z3668⟩,⟨Z990,Z1957,Z2863,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4026,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1218,(R Z2221 u75 75),(R Z3210 u122 122)⟩,⟨⟨(R u1 Z408 1),Z4128,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1500,Z2417,Z3508⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1774 36),Z2688,Z3746⟩,⟨(R Z1040 u92 92),(R u101 Z1996 101),Z2900,Z3901⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4045,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1274 121),(R u37 Z2291 37),Z3317⟩,⟨⟨(R (R u76 (R (R Z614 u74 74) u75 75) 76) u92 92),Z4146,(R (R u76 (R (R Z614 u74 74) u75 75) 76) u92 92),(R (R u76 (R (R Z614 u74 74) u75 75) 76) u92 92)⟩,(R Z1548 u96 96),Z2470,Z3569⟩,⟨Z903,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2765,Z3776⟩,⟨(R u21 Z1077 21),(R u36 Z2030 36),(R u121 Z2938 121),(R Z3965 u15 15)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4081,(R Z190 u100 100),(R Z190 u100 100)⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2346,Z3341⟩,⟨(R u78 Z713 78),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2548,Z3619⟩,⟨Z944,(R u101 (R Z1904 u69 69) 101),Z2798,Z3827⟩,⟨Z1129,(R u57 Z2074 57),(R (R Z3100 u92 92) u122 122),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1189,(R (R Z2167 u74 74) u122 122),(R Z3183 u58 58)⟩,⟨⟨Z358,Z4115,Z358,Z358⟩,(R u21 Z1449 21),Z2383,Z3470⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1729,Z2643,Z3708⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1961 37),(R Z2883 u64 64),Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4030,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1227,(R u76 Z2253 76),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4133,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,(R u32 Z1511 32),(R Z2432 u127 127),Z3514⟩,⟨(R u85 (R u65 Z862 65) 85),Z1810,(R Z2698 u100 100),Z3758⟩,⟨(R u21 Z1046 21),(R u101 Z2000 101),Z2910,Z3908⟩⟩,⟨⟨⟨Z141,Z4051,Z141,Z141⟩,Z1288,(R u101 Z2313 101),Z3322⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R Z4151 u51 51) u60 60),(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,(R u32 Z1558 32),Z2478,Z3575⟩,⟨Z922,(R u37 Z1879 37),Z2770,Z3783⟩,⟨(R u21 Z1085 21),Z2047,(R u121 Z2942 121),(R Z3972 u15 15)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4085,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1341,(R u78 Z2359 78),Z3372⟩,⟨(R u78 (R Z720 u74 74) 78),Z1659,(R (R Z2565 u52 52) u58 58),Z3649⟩,⟨Z967,(R u37 Z1911 37),Z2806,Z3831⟩,⟨(R u21 Z1140 21),(R u121 Z2096 121),Z3105,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1195,Z2188,Z3192⟩,⟨⟨Z392,Z4119,Z392,Z392⟩,(R u85 Z1481 85),(R u63 Z2390 63),Z3475⟩,⟨(R u76 Z808 76),Z1757,Z2674,Z3715⟩,⟨Z1018,(R u37 Z1972 37),Z2887,Z3882⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4036,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1239 57),Z2261,Z3301⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4137,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,(R Z1525 u14 14),Z2439,Z3521⟩,⟨Z883,(R u36 Z1819 36),(R u37 (R u21 Z2719 21) 37),Z3762⟩,⟨(R u85 Z1061 85),(R u36 Z2017 36),(R u57 Z2925 57),Z3913⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4056,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1305,Z2325,Z3327⟩,⟨⟨(R u78 Z648 78),(R Z4156 u60 60),(R u78 Z648 78),(R u78 Z648 78)⟩,(R u63 Z1571 63),Z2485,Z3591⟩,⟨Z926,(R u101 Z1890 101),Z2778,Z3816⟩,⟨(R u85 Z1106 85),Z2057,(R u121 Z3027 121),(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R u78 Z293 78),(R Z4089 u51 51),(R u78 Z293 78),(R u78 Z293 78)⟩,(R (R Z1363 u28 28) u59 59),Z2366,Z3399⟩,⟨Z754,(R u37 (R u1 Z1678 1) 37),Z2583,Z3654⟩,⟨Z971,(R u101 Z1933 101),(R Z2829 u51 51),Z3837⟩,⟨(R u85 Z1156 85),(R u121 Z2109 121),(R u63 (R u57 Z3117 57) 63),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4003 u51 51),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1168 85),(R (R Z2140 u44 44) u58 58),(R Z3155 u127 127)⟩,⟨⟨Z332,Z4095,Z332,Z332⟩,Z1378,(R u78 Z2371 78),Z3427⟩,⟨(R Z771 u75 75),Z1712,(R Z2592 u122 122),Z3663⟩,⟨Z983,(R u101 Z1938 101),(R Z2858 u127 127),Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4023,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1202 32),(R Z2218 u75 75),(R Z3206 u122 122)⟩,⟨⟨Z404,Z4125,Z404,Z404⟩,(R u85 Z1490 85),Z2412,Z3501⟩,⟨(R u78 Z818 78),(R Z1762 u100 100),Z2682,Z3722⟩,⟨(R Z1037 u92 92),(R u101 Z1987 101),Z2896,(R Z3897 u15 15)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4042,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1265 121),Z2276,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R u76 Z609 76),Z4143,(R u76 Z609 76),(R u76 Z609 76)⟩,Z1544,(R (R Z2461 u44 44) u64 64),Z3564⟩,⟨Z899,(R (R u36 Z1840 36) u44 44),(R u101 (R u85 Z2746 85) 101),Z3773⟩,⟨(R u85 Z1068 85),Z2025,(R u121 Z2935 121),(R Z3962 u15 15)⟩⟩,⟨⟨⟨Z179,Z4061,Z179,Z179⟩,(R (R Z1314 u28 28) u58 58),Z2340,Z3337⟩,⟨⟨(R u78 Z700 78),Z4163,(R u78 Z700 78),(R u78 Z700 78)⟩,(R u32 Z1608 32),(R u121 Z2516 121),Z3616⟩,⟨Z932,(R u101 Z1896 101),Z2794,Z3823⟩,⟨(R u85 Z1111 85),Z2064,(R u121 Z3041 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4007,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1180,Z2154,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z344,Z4099,Z344,Z344⟩,(R (R Z1391 u75 75) u92 92),(R u78 Z2375 78),Z3447⟩,⟨(R Z776 u75 75),(R u36 Z1726 36),Z2639,Z3670⟩,⟨Z992,Z1958,Z2869,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4027 u51 51),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1220,(R Z2222 u75 75),(R u63 Z3225 63)⟩,⟨⟨(R u1 Z417 1),Z4129,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1501 32),Z2421,Z3509⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1791 u51 51),Z2691,Z3749⟩,⟨(R Z1041 u92 92),(R u101 Z1997 101),Z2906,Z3902⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4046,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1277 121),Z2299,Z3318⟩,⟨⟨(R (R u76 (R (R Z615 u74 74) u75 75) 76) u92 92),(R Z4148 u51 51),(R (R u76 (R (R Z615 u74 74) u75 75) 76) u92 92),(R (R u76 (R (R Z615 u74 74) u75 75) 76) u92 92)⟩,Z1553,Z2472,Z3570⟩,⟨Z906,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2766,Z3778⟩,⟨(R u21 Z1080 21),Z2031,(R u121 Z2939 121),(R Z3967 u15 15)⟩⟩,⟨⟨⟨Z247,Z4082,Z247,Z247⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R Z2353 u14 14),Z3351⟩,⟨(R u78 Z717 78),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2560,Z3620⟩,⟨Z953,(R u37 Z1907 37),Z2802,Z3828⟩,⟨(R u21 Z1130 21),(R u57 Z2076 57),(R (R Z3101 u92 92) u122 122),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4011 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1190 32),(R (R Z2168 u74 74) u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z370,Z4116,Z370,Z370⟩,(R u21 Z1456 21),(R u63 Z2385 63),Z3471⟩,⟨(R u78 (R u76 Z804 76) 78),Z1732,Z2644,Z3710⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1969 37),(R (R Z2884 u52 52) u64 64),Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4031 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1229 u96 96),Z2255,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z469,(R Z4134 u51 51),Z469,Z469⟩,(R u32 Z1513 32),(R Z2434 u127 127),Z3515⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,(R Z2699 u100 100),Z3759⟩,⟨(R u21 Z1053 21),Z2009,Z2911,Z3909⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4052,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1293,(R u101 Z2317 101),Z3323⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z4152 u51 51),(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,(R u63 (R u32 Z1560 32) 63),Z2482,Z3577⟩,⟨Z923,(R u37 Z1885 37),Z2771,Z3810⟩,⟨(R u85 Z1103 85),Z2051,(R u121 Z2943 121),(R Z3973 u15 15)⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4086,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1353,Z2361,Z3384⟩,⟨(R u78 Z721 78),(R u37 (R u1 Z1666 1) 37),(R (R Z2567 u52 52) u58 58),Z3651⟩,⟨Z968,(R u37 Z1913 37),(R u63 Z2814 63),Z3832⟩,⟨(R u21 Z1142 21),(R u121 Z2100 121),(R u63 (R u57 Z3106 57) 63),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4017,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1197 32),(R (R Z2191 u44 44) u59 59),Z3198⟩,⟨⟨Z400,Z4120,Z400,Z400⟩,(R u85 Z1482 85),(R u63 Z2394 63),Z3488⟩,⟨(R u76 Z810 76),Z1758,Z2675,Z3716⟩,⟨Z1019,(R u37 Z1974 37),Z2888,Z3883⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4037,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1242 57),(R u76 Z2262 76),Z3302⟩,⟨⟨Z528,(R Z4138 u60 60),Z528,Z528⟩,(R u78 Z1532 78),Z2444,Z3524⟩,⟨Z894,(R u36 Z1822 36),(R u37 (R u21 Z2720 21) 37),Z3763⟩,⟨(R u85 Z1062 85),Z2019,(R u57 Z2926 57),Z3914⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4057,(R u76 Z172 76),(R u76 Z172 76)⟩,(R (R Z1310 u28 28) u58 58),Z2329,Z3328⟩,⟨⟨(R u78 Z650 78),(R Z4157 u60 60),(R u78 Z650 78),(R u78 Z650 78)⟩,Z1591,Z2486,Z3603⟩,⟨Z927,(R u101 Z1891 101),Z2790,Z3817⟩,⟨(R u85 Z1107 85),(R Z2058 u100 100),(R u121 Z3028 121),(R Z3977 u15 15)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4090 u51 51),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1364 u28 28) u59 59),Z2367,Z3412⟩,⟨Z760,(R u101 (R u65 Z1692 65) 101),Z2586,Z3656⟩,⟨Z979,(R u101 Z1934 101),Z2838,Z3840⟩,⟨(R u85 Z1157 85),Z2112,(R u63 (R u57 Z3118 57) 63),Z3999⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
