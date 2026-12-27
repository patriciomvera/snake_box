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
private def s2695335 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001475) (lf 57349) (lf 57349)) (lf 132503030833297) (lf 6376087579) (lf 3326211)) (node (lf 87420906365063) (lf 16980091061) (lf 141302345490641) (lf 3408193)) (node (lf 6509830161) (lf 1477224662940811272) (lf 68727060930605) (lf 3342703)) (node (lf 15637749897) (lf 6510223377) (lf 1859763) (lf 12214255651))) (node (node (node (lf 1409359877) (lf 16913031292) (lf 1409359877) (lf 1409359877)) (lf 33538661834789) (lf 68725987057741) (lf 3211543)) (node (lf 7674638256168252850312) (lf 4228259873) (lf 59930162274341) (lf 3162443)) (node (lf 1351843) (lf 1679437) (lf 1957999) (lf 3375485)) (node (lf 7315234853) (lf 6107619411) (lf 8389615707) (lf 1925283))) (node (node (node (lf 4764803079) (lf 16644751446) (lf 4764803079) (lf 4764803079)) (lf 1396146124410372118) (lf 14832804045) (lf 3326245)) (node (lf 1252030384766599174) (lf 5704884293) (lf 9076870068535266394310) (lf 3473751)) (node (lf 125906229502117) (lf 8707854109071898083468) (lf 13577312605488510795824) (lf 92368640737296)) (node (lf 4228243495) (lf 120960776315090) (lf 141304224768237) (lf 11275165736))) (node (node (node (lf 92918464454791) (lf 1925350) (lf 92918464454791) (lf 92918464454791)) (lf 12819325083) (lf 123710025097375) (lf 3375413)) (node (lf 14832607387) (lf 1630279) (lf 1117020816129425576) (lf 3309923)) (node (lf 127005338427527) (lf 16040714439) (lf 9445818463007429755056) (lf 12215107638)) (node (lf 3288719401) (lf 1108007568621101254) (lf 141304224751857) (lf 16644472884)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301640259) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3691421747) (lf 14967070931) (lf 3514795)) (node (lf 96217938911367) (lf 4228341815) (lf 141302345375905) (lf 3522881)) (node (lf 15100813471) (lf 647245) (lf 110016824881924623630434348) (lf 3457393)) (node (lf 10994736881380318609442) (lf 123709085573265) (lf 16712130775) (lf 1597603))) (node (node (node (lf 4630683653) (lf 15436775508) (lf 4630683653) (lf 4630683653)) (lf 1387141674136125460) (lf 139103322218715) (lf 3326231)) (node (lf 1812111379) (lf 175926021586976) (lf 1603340847750348836) (lf 3293515)) (node (lf 1351717) (lf 7315497029) (lf 13503521126143666798638) (lf 3473789)) (node (lf 11879686285) (lf 14295916691) (lf 16980599003) (lf 2031779))) (node (node (node (lf 11208302727) (lf 15033262176) (lf 11208302727) (lf 11208302727)) (lf 1499305) (lf 1826911) (lf 3375401)) (node (lf 1777801) (lf 5704818693) (lf 9076870068535266164902) (lf 3490139)) (node (lf 8412526040113757855906) (lf 7449747535) (lf 141303419363565) (lf 13087408144)) (node (lf 11879702695) (lf 1761367) (lf 1153060609606910172) (lf 138549740404776))) (node (node (node (lf 11342585993) (lf 16107044971) (lf 11342585993) (lf 11342585993)) (lf 1548349) (lf 1008928926708908190) (lf 3506485)) (node (lf 120958896832666) (lf 127008023109831) (lf 909419) (lf 3424613)) (node (lf 1384489) (lf 16040714383) (lf 811091) (lf 14362591318)) (node (lf 3288703017) (lf 14564384981) (lf 141304157634800) (lf 116560447045686)))) (node (node (node (node (lf 1597573) (lf 876611) (lf 1597573) (lf 1597573)) (lf 3691405331) (lf 16846119067) (lf 3178761)) (node (lf 18143082831881) (lf 516143) (lf 9445746397716005126304) (lf 3293511)) (node (lf 1319057) (lf 12175328519692063703106) (lf 132507057823917) (lf 3359091)) (node (lf 1433763) (lf 132505178579089) (lf 16577650871) (lf 14362632278))) (node (node (node (lf 13221568645) (lf 16644735060) (lf 13221568645) (lf 13221568645)) (lf 103366241173668) (lf 16980353243) (lf 3178785)) (node (lf 115460667555987) (lf 581699) (lf 1062977070778040516) (lf 3391829)) (node (lf 55528894308389) (lf 14832771277) (lf 131407143362735) (lf 3383707)) (node (lf 12684992653) (lf 8043744303020015894674) (lf 2072701) (lf 100066832859176))) (node (node (node (lf 13356032135) (lf 138553498501216) (lf 13356032135) (lf 13356032135)) (lf 2039977) (lf 6510338135) (lf 3506473)) (node (lf 10671579283) (lf 97926681115943859833552900) (lf 128108608659625) (lf 3375457)) (node (lf 30239321546759) (lf 7449862223) (lf 141303419363537) (lf 125353990062096)) (node (lf 12819226791) (lf 1540278906820018198) (lf 1153060608667254972) (lf 116560312827956))) (node (node (node (lf 9731940485) (lf 16912449643) (lf 9731940485) (lf 9731940485)) (lf 4094074925) (lf 53332690051105) (lf 3424567)) (node (lf 122606352326811) (lf 963883583311200390) (lf 1958123) (lf 3178861)) (node (lf 10920688686960707141640) (lf 7583965263) (lf 2056439) (lf 1294443)) (node (lf 7583703081) (lf 136904298930389) (lf 3162371) (lf 15436529718)))) (node (node (node (node (lf 1335443) (lf 16107724912) (lf 1335443) (lf 1335443)) (lf 12282388627) (lf 68725987057755) (lf 3244303)) (node (lf 6493974569610265067656) (lf 105015642808479) (lf 13060772240729089523746) (lf 3424585)) (node (lf 303139) (lf 1695939) (lf 139104127590573) (lf 3252619)) (node (lf 1417261) (lf 1728595) (lf 17249018073) (lf 15302156388))) (node (node (node (lf 882795696314450053) (lf 15436791894) (lf 882795696314450053) (lf 882795696314450053)) (lf 30239992635415) (lf 139103322218701) (lf 3293473)) (node (lf 1243039678052057092) (lf 1630403) (lf 1062977070777794724) (lf 3539285)) (node (lf 88255274378863047984037892) (lf 15906480325) (lf 62129856946225) (lf 3506559)) (node (lf 1433647) (lf 1531274456545771540) (lf 1711436586065559612) (lf 117659019165736))) (node (node (node (lf 2751537157) (lf 131956697071716) (lf 2751537157) (lf 2751537157)) (lf 94905178124558541550665754) (lf 123710025195735) (lf 3244331)) (node (lf 120409073901723) (lf 125908377182341) (lf 136905372803301) (lf 3490145)) (node (lf 127005338443943) (lf 14966989007) (lf 9445818464107210014928) (lf 138548129792016)) (node (lf 16040583343) (lf 9076798002144061571270) (lf 210014909087806) (lf 15436513332))) (node (node (node (lf 13758472325) (lf 16913465468) (lf 13758472325) (lf 13758472325)) (lf 12685107381) (lf 1585320401457250336) (lf 3359035)) (node (lf 999887088878043278) (lf 5436399625) (lf 68727060930661) (lf 3342701)) (node (lf 1333091880732491784) (lf 5436448785) (lf 2056419) (lf 11274616867)) (node (lf 132503030849705) (lf 1117015867454570708) (lf 3252619) (lf 16644489270))))) (node (node (node (node (node (lf 155653) (lf 14362894422) (lf 155653) (lf 155653)) (lf 132503030800529) (lf 104576584825608357357961242) (lf 3350935)) (node (lf 96216999387271) (lf 16980091053) (lf 123710025113761) (lf 3440961)) (node (lf 158336117121040) (lf 180324605132808) (lf 68726792429645) (lf 3375473)) (node (lf 8560081976655523119240) (lf 7583965201) (lf 1728691) (lf 12215148598))) (node (node (node (lf 2483101701) (lf 117661971955796) (lf 2483101701) (lf 2483101701)) (lf 33538661834773) (lf 68725718556749) (lf 3227927)) (node (lf 7674638256168252833928) (lf 4094042145) (lf 1603340847750594628) (lf 3195211)) (node (lf 1368227) (lf 6241787981) (lf 7584211023) (lf 3391869)) (node (lf 7315365933) (lf 5839151123) (lf 8389615675) (lf 16107044899))) (node (node (node (lf 2617434119) (lf 138552827412566) (lf 2617434119) (lf 2617434119)) (lf 1396149973036613654) (lf 16980353237) (lf 3211559)) (node (lf 1252047976952643590) (lf 6778626117) (lf 9076870068535266394278) (lf 3490135)) (node (lf 125905692565637) (lf 1695823) (lf 1657386792661942320) (lf 98965710602256)) (node (lf 7449468967) (lf 118761551708356) (lf 139105067180253) (lf 15771959336))) (node (node (node (lf 11342520455) (lf 16108011632) (lf 11342520455) (lf 11342520455)) (lf 12550824091) (lf 122610245099679) (lf 3391797)) (node (lf 14832607373) (lf 5839118407) (lf 1117024664621465768) (lf 3342691)) (node (lf 127005875298439) (lf 13893165199) (lf 1007715) (lf 1294403)) (node (lf 62125695688745) (lf 1108007568553951430) (lf 141304224751841) (lf 138550545711156)))) (node (node (node (node (lf 1106053) (lf 15302418532) (lf 1106053) (lf 1106053)) (lf 3959857203) (lf 16846151899) (lf 3522821)) (node (lf 113810124955783) (lf 516155) (lf 9445746397716005191888) (lf 3547567)) (node (lf 10805829777) (lf 876621) (lf 110016824868412175078228012) (lf 3482023)) (node (lf 1433773) (lf 132505178595473) (lf 16712130743) (lf 14227767331))) (node (node (node (lf 78582687194285503361908741) (lf 14227955796) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1387137825643986964) (lf 15101305051) (lf 3162395)) (node (lf 1812127763) (lf 175925887369248) (lf 130307766132933) (lf 3342667)) (node (lf 29140078370853) (lf 7315628109) (lf 132507192058063) (lf 3506557)) (node (lf 12684992677) (lf 14698602707) (lf 16980598971) (lf 16912449571))) (node (node (node (lf 13355786375) (lf 15772418144) (lf 13355786375) (lf 13355786375)) (lf 2039991) (lf 53332690034775) (lf 3408169)) (node (lf 14496825480) (lf 6778560517) (lf 9076870067985174806694) (lf 3277149)) (node (lf 8412490009117514285188) (lf 6375989319) (lf 132507192107217) (lf 116557896908816)) (node (lf 12819243183) (lf 52232641372183) (lf 1153060609606910140) (lf 100067638165556))) (node (node (node (lf 756683911430455428) (lf 16108052592) (lf 756683911430455428) (lf 756683911430455428)) (lf 4094124085) (lf 1004422578034032798) (lf 3522869)) (node (lf 990895282853200012) (lf 118211393151111) (lf 876643) (lf 3457381)) (node (lf 26940786663461) (lf 8781650092566125265038) (lf 811059) (lf 15033679968)) (node (lf 62125695672361) (lf 136904298930391) (lf 141304157634784) (lf 117659958689846)))) (node (node (node (node (lf 1204359) (lf 1925187) (lf 1204359) (lf 1204359)) (lf 12550840499) (lf 9224371956933029675162) (lf 3211529)) (node (lf 26940249612297) (lf 4228341815) (lf 9445746397715736690848) (lf 3342663)) (node (lf 1843361) (lf 1695949) (lf 139104396091597) (lf 3391859)) (node (lf 1532079) (lf 132506252353681) (lf 16712130793) (lf 15033172003))) (node (node (node (lf 11074117765) (lf 138552693194836) (lf 11074117765) (lf 11074117765)) (lf 1499191) (lf 123709890928845) (lf 3211553)) (node (lf 46732801122323) (lf 680003) (lf 1062977070778040484) (lf 3424597)) (node (lf 55528088969221) (lf 15906513101) (lf 1080995317913600174) (lf 3408255)) (node (lf 15906349229) (lf 1744981) (lf 68726792364093) (lf 11274838056))) (node (node (node (lf 891803995215036551) (lf 15436906596) (lf 891803995215036551) (lf 891803995215036551)) (lf 136351657132200) (lf 6510338127) (lf 3522857)) (node (lf 12550660251) (lf 125908377247941) (lf 136905372803303) (lf 3408225)) (node (lf 30239724199943) (lf 7449731087) (lf 141303419347177) (lf 15436218384)) (node (lf 11745419407) (lf 1540282755446259734) (lf 8255299679) (lf 117659824472116))) (node (node (node (lf 11611021453) (lf 16913358972) (lf 11611021453) (lf 11611021453)) (lf 8389107765) (lf 53332689952801) (lf 3473719)) (node (lf 105014032031887) (lf 1035941177349128326) (lf 1925347) (lf 3195245)) (node (lf 1333091880732508196) (lf 62128917192783) (lf 2023651) (lf 16107421808)) (node (lf 62125695639569) (lf 15101272277) (lf 3187075) (lf 12214689846)))) (node (node (node (node (lf 1597587) (lf 2031683) (lf 1597587) (lf 1597587)) (lf 12550824083) (lf 68725718605909) (lf 3522833)) (node (lf 7674566190327676371080) (lf 105015844192430) (lf 15504023779) (lf 3457353)) (node (lf 319523) (lf 1794255) (lf 130307497500845) (lf 3449251)) (node (lf 3288703013) (lf 5839167571) (lf 1153058410315186392) (lf 1884195))) (node (node (node (lf 1105927) (lf 14362173526) (lf 1105927) (lf 1105927)) (lf 34638307581975) (lf 15101305037) (lf 3326241)) (node (lf 1243039680132456466) (lf 1728707) (lf 128108608413863) (lf 3359063)) (node (lf 95119098552453) (lf 13758931085) (lf 62129856716849) (lf 3539327)) (node (lf 3288719399) (lf 1531270608053633044) (lf 14020088513050138345532) (lf 123156577386536))) (node (node (node (lf 2751602697) (lf 16644866148) (lf 2751602697) (lf 2751602697)) (lf 12819341499) (lf 123710025195679) (lf 3309867)) (node (lf 981886983952621714) (lf 954875284410613892) (lf 132506789388457) (lf 3514795)) (node (lf 127004935774343) (lf 16040730831) (lf 9445818464107210014896) (lf 1335454)) (node (lf 16040452239) (lf 999917878962176198) (lf 210014908956734) (lf 12080472116))) (node (node (lf 13758734477) (lf 139100906021045) (lf 1585320401323032608) (lf 3391803)) (node (lf 999903581619609754) (lf 5436383241) (lf 62129722662989) (lf 3211631)) (node (lf 11879653543) (lf 62128917192781) (lf 2056403) (lf 11275624488)) (node (lf 132503030849681) (lf 1794139) (lf 3260675) (lf 138550679928886))))) (node (node (node (node (node (lf 548871) (lf 15033172035) (lf 548871) (lf 548871)) (lf 1080961229026328744) (lf 14967087323) (lf 3416479)) (node (lf 96217938927759) (lf 1135011022429913260) (lf 123709890961617) (lf 3473729)) (node (lf 1319071) (lf 180325276237832) (lf 68726792429613) (lf 3408241)) (node (lf 385069) (lf 62128917192721) (lf 1126035161941164210) (lf 548899))) (node (node (node (lf 4630585349) (lf 123159530176596) (lf 4630585349) (lf 4630585349)) (lf 33538661720085) (lf 12839492374438441861196) (lf 3277079)) (node (lf 1204243) (lf 175926021685296) (lf 1603340847750594596) (lf 3244363)) (node (lf 1466531) (lf 7315529805) (lf 7584210991) (lf 3416479)) (node (lf 11879686309) (lf 14430150867) (lf 1007707) (lf 16107462768))) (node (node (node (lf 4764917767) (lf 125359358771296) (lf 4764917767) (lf 4764917767)) (lf 1107989974220161190) (lf 16980353229) (lf 3227943)) (node (lf 1319049) (lf 5167947781) (lf 8781695141208057757862) (lf 3539287)) (node (lf 125906229436549) (lf 5436465223) (lf 1657386792527724592) (lf 100065222246416)) (node (lf 7449600047) (lf 120960574963908) (lf 141304224653533) (lf 131952670539816))) (node (node (node (lf 9731907717) (lf 2031846) (lf 9731907717) (lf 9731907717)) (lf 16845856923) (lf 122609976598687) (lf 3424565)) (node (lf 103364831690892) (lf 5839052807) (lf 1117024664621449384) (lf 3375461)) (node (lf 6715398561535624495238) (lf 16040845519) (lf 1007699) (lf 1597598)) (node (lf 3288719377) (lf 123709622509781) (lf 141304224686305) (lf 12214362166)))) (node (node (node (node (lf 1204357) (lf 1884227) (lf 1204357) (lf 1204357)) (lf 3557187603) (lf 14967070875) (lf 3547567)) (node (lf 113811198828687) (lf 4228309039) (lf 8302034753247350751392) (lf 3227973)) (node (lf 15100813471) (lf 745551) (lf 139104396091621) (lf 3506545)) (node (lf 1417379) (lf 132506252353741) (lf 16577781975) (lf 14228414548))) (node (node (node (lf 9463472261) (lf 15772319828) (lf 9463472261) (lf 9463472261)) (lf 1387141674136010772) (lf 139103053766869) (lf 3293467)) (node (lf 12013756563) (lf 1597507) (lf 130307766132901) (lf 3359055)) (node (lf 55528357437477) (lf 7315496973) (lf 132507192058031) (lf 3539325)) (node (lf 11611185293) (lf 14430134419) (lf 16846119099) (lf 16912769148))) (node (node (node (lf 11208351879) (lf 131956428636256) (lf 11208351879) (lf 11208351879)) (lf 1482921) (lf 6510338139) (lf 3424553)) (node (lf 155035032051730) (lf 55531042086981) (lf 132506789404901) (lf 3342685)) (node (lf 1368103) (lf 7449731143) (lf 132507192107185) (lf 117657408552976)) (node (lf 11879702671) (lf 1540282755446358086) (lf 1153060609606779068) (lf 12080144436))) (node (node (node (lf 1155085) (lf 2031723) (lf 1155085) (lf 1155085)) (lf 8389107771) (lf 1843297) (lf 3359031)) (node (lf 120958896783500) (lf 127007486173319) (lf 1007723) (lf 3506533)) (node (lf 22542605918217) (lf 1712209) (lf 679987) (lf 15302115428)) (node (lf 7583703085) (lf 15101272279) (lf 141304157569248) (lf 123157516910646)))) (node (node (node (node (lf 1335431) (lf 1597547) (lf 1335431) (lf 1335431)) (lf 12148170899) (lf 1810525) (lf 3326217)) (node (lf 82209907429036952849055752) (lf 4228309039) (lf 9445746396616225063072) (lf 3375433)) (node (lf 15100813457) (lf 1679555) (lf 139104396091565) (lf 3424627)) (node (lf 1925295) (lf 1080987069898670284) (lf 16712130777) (lf 15033720928))) (node (node (node (lf 13221601413) (lf 123159664394326) (lf 13221601413) (lf 13221601413)) (lf 34638307680295) (lf 139103322218709) (lf 3244321)) (node (lf 46732801122309) (lf 811075) (lf 1044961022799544484) (lf 3473749)) (node (lf 55528894341157) (lf 14027432077) (lf 1974385) (lf 3441023)) (node (lf 15906218125) (lf 51132995510293) (lf 1711436586065690716) (lf 13087604776))) (node (node (node (lf 1122313) (lf 15301697636) (lf 1122313) (lf 1122313)) (lf 4228358203) (lf 6376087639) (lf 3162411)) (node (lf 14698143899) (lf 117111747289221) (lf 132506789404841) (lf 3440993)) (node (lf 10846892702916925472774) (lf 100949364644900102929432590) (lf 132507057856721) (lf 131951059927056)) (node (lf 16040452263) (lf 122610110881991) (lf 7449862207) (lf 123157382692916))) (node (node (node (lf 13758505101) (lf 16644964464) (lf 13758505101) (lf 13758505101)) (lf 8389107757) (lf 1585320401457348688) (lf 3506487)) (node (lf 122606218076303) (lf 5436399685) (lf 2056427) (lf 3244397)) (node (lf 1333088032240467976) (lf 6510223437) (lf 2023635) (lf 2031774)) (node (lf 7583703057) (lf 16711885013) (lf 3195139) (lf 15772074038)))) (node (node (node (node (lf 873787397950718084) (lf 2031811) (lf 873787397950718084) (lf 873787397950718084)) (lf 6863008549520194945170) (lf 53332555767885) (lf 3178773)) (node (lf 7674638247921714299016) (lf 4228358193) (lf 1876069) (lf 3490121)) (node (lf 417827) (lf 1794243) (lf 8855504637150434525356) (lf 3187075)) (node (lf 7315267629) (lf 6107603027) (lf 2056315) (lf 1884323))) (node (node (node (lf 1543577607) (lf 15772336214) (lf 1543577607) (lf 1543577607)) (lf 1396149973036711974) (lf 16980386013) (lf 3178789)) (node (lf 47832446984211) (lf 1859779) (lf 127008828350631) (lf 3408215)) (node (lf 125905692598437) (lf 15906611405) (lf 1657386792662171728) (lf 10604380176)) (node (lf 4228259887) (lf 1531274456545656852) (lf 14020088513050138345532) (lf 125355600674856))) (node (node (node (lf 9740061023700435124228) (lf 138553766936676) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12685107355) (lf 123710025162959) (lf 3326251)) (node (lf 12684894363) (lf 1026932878448541828) (lf 136905372803241) (lf 3539297)) (node (lf 100617059360903) (lf 14027448463) (lf 8892402629997261095088) (lf 11275583528)) (node (lf 8781505959783715618958) (lf 1108007568621101266) (lf 210014103650366) (lf 15772057652))) (node (node (lf 918828891648401540) (lf 16980091067) (lf 141302345490653) (lf 3350935)) (node (lf 999903581619609742) (lf 180325276237892) (lf 62129722662957) (lf 3244399)) (node (lf 11342766217) (lf 62127843418129) (lf 2056371) (lf 12080021539)) (node (lf 97318390276241) (lf 6376104027) (lf 3293443) (lf 14227767363))))) (node (node (node (node (node (lf 548883) (lf 15033983072) (lf 548883) (lf 548883)) (lf 1466419) (lf 14832853147) (lf 3449251)) (node (lf 113810124972175) (lf 1564735) (lf 141302345441489) (lf 3506497)) (node (lf 10805829777) (lf 180325276221448) (lf 110016382146554406048989228) (lf 3441009)) (node (lf 483373) (lf 132506252353743) (lf 16712130791) (lf 1335363))) (node (node (node (lf 2483200005) (lf 125358553464916) (lf 2483200005) (lf 2483200005)) (lf 1387141674136125476) (lf 123709890978005) (lf 3293463)) (node (lf 1543675923) (lf 175926021685280) (lf 1603336999258325028) (lf 3260747)) (node (lf 1859747) (lf 6241755205) (lf 7449731119) (lf 3441021)) (node (lf 12685025453) (lf 14698586323) (lf 1007675) (lf 2031651))) (node (node (node (lf 4765048839) (lf 15436873824) (lf 4765048839) (lf 4765048839)) (lf 1499317) (lf 9298167940976811344076) (lf 3309863)) (node (lf 1777825) (lf 6778691653) (lf 9076843046387410583718) (lf 3440987)) (node (lf 6641602578041397330052) (lf 6376005711) (lf 132507192107241) (lf 9664225296)) (node (lf 91277957943850287122137102) (lf 120960776315076) (lf 141304224653501) (lf 16644374568))) (node (node (node (lf 11342520453) (lf 16913318012) (lf 11342520453) (lf 11342520453)) (lf 9224227824150620029082) (lf 1008928926708973774) (lf 3473717)) (node (lf 120957017735308) (lf 12027664488512300269574) (lf 893035) (lf 3391845)) (node (lf 8486285992611741450374) (lf 14966972559) (lf 1007667) (lf 14228373588)) (node (lf 7583703087) (lf 136903762043093) (lf 141303956250849) (lf 13087719478)))) (node (node (node (node (lf 1335429) (lf 1884355) (lf 1335429) (lf 1335429)) (lf 3959873587) (lf 14698569883) (lf 3383707)) (node (lf 927837190414786694) (lf 516151) (lf 9445746397716005191840) (lf 3211591)) (node (lf 123705863954577) (lf 876635) (lf 132507057823949) (lf 3539313)) (node (lf 1532077) (lf 123709085556881) (lf 16577781943) (lf 14362001443))) (node (node (node (lf 11074084997) (lf 131955623329876) (lf 11074084997) (lf 11074084997)) (lf 12685058213) (lf 14832853205) (lf 3326235)) (node (lf 14161240211) (lf 565315) (lf 130307497435301) (lf 3375445)) (node (lf 29139809902597) (lf 14027432133) (lf 132507191861423) (lf 3359103)) (node (lf 15906218149) (lf 14698569875) (lf 1135045110511911098) (lf 98967321215016))) (node (node (node (lf 13355835527) (lf 16644833376) (lf 13355835527) (lf 13355835527)) (lf 2039989) (lf 53332690001999) (lf 3457321)) (node (lf 155037179535378) (lf 55531042021381) (lf 136904835916005) (lf 3318163)) (node (lf 30239724216359) (lf 5302181903) (lf 141303419363561) (lf 123154966773776)) (node (lf 16040468655) (lf 1540282755446358038) (lf 1139548160517701820) (lf 13087703092))) (node (node (node (lf 1207006484530069517) (lf 2031851) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 68723570860085) (lf 53332690051153) (lf 3408183)) (node (lf 120958896832652) (lf 127008023044231) (lf 1941739) (lf 3539301)) (node (lf 26940786663433) (lf 6510223439) (lf 1666398938913718322) (lf 1884318)) (node (lf 3288670225) (lf 16711885015) (lf 141303889133792) (lf 125356540198966)))) (node (node (node (node (lf 1597575) (lf 16107044931) (lf 1597575) (lf 1597575)) (lf 12550856883) (lf 53332555817045) (lf 3293453)) (node (lf 114908697043081) (lf 105015911309471) (lf 1859683) (lf 3408201)) (node (lf 15100813457) (lf 1794253) (lf 139104127590605) (lf 3506547)) (node (lf 1053944579064430754) (lf 1080978823360118928) (lf 17249018089) (lf 15301640227))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 34638307680279) (lf 15101305045) (lf 3277089)) (node (lf 1243022085866012676) (lf 1614019) (lf 1062975421309026468) (lf 3490133)) (node (lf 55528894275589) (lf 14832738501) (lf 62129856946257) (lf 3473791)) (node (lf 8707709976289488437388) (lf 1531274456545771588) (lf 1711436586065690684) (lf 116559507521576))) (node (node (node (lf 2751537159) (lf 15772450916) (lf 2751537159) (lf 2751537159)) (lf 8254890043) (lf 6376054863) (lf 3195179)) (node (lf 14698111123) (lf 125907840311429) (lf 136904835915945) (lf 3473761)) (node (lf 10846928735012479320070) (lf 14027448519) (lf 141303419347153) (lf 16644177936)) (node (lf 12819226767) (lf 122609976631495) (lf 210014909087838) (lf 125356405981236))) (node (node (node (lf 11610988677) (lf 138554572243056) (lf 11610988677) (lf 11610988677)) (lf 68723570810925) (lf 1585320401457348640) (lf 3522871)) (node (lf 855771900802187406) (lf 4765294601) (lf 1941613) (lf 3309933)) (node (lf 1333091880732508168) (lf 7583965261) (lf 2023603) (lf 16912728188)) (node (lf 97318524493969) (lf 16711950553) (lf 3227907) (lf 131953610063926)))) (node (node (node (node (lf 1089541) (lf 16912449603) (lf 1089541) (lf 1089541)) (lf 1482805) (lf 68725987057749) (lf 3227925)) (node (lf 7674638256168252850316) (lf 4228358177) (lf 59930162520101) (lf 3539273)) (node (lf 811043) (lf 1053962173398220994) (lf 9298240007368015970476) (lf 3219847)) (node (lf 4094009381) (lf 5704933395) (lf 1024123) (lf 1335403))) (node (node (node (lf 2617319431) (lf 131955757547606) (lf 2617319431) (lf 2617319431)) (lf 1396149973036711958) (lf 139103053717709) (lf 3309861)) (node (lf 47832446984199) (lf 1613893) (lf 131407143297191) (lf 3424599)) (node (lf 125906229469349) (lf 15906480269) (lf 1657386792662171696) (lf 10939924496)) (node (lf 7449485359) (lf 990910679573217476) (lf 1711436585126035516) (lf 15436415016))) (node (node (node (lf 9731907719) (lf 1884267) (lf 9731907719) (lf 9731907719)) (lf 12819325107) (lf 123710025162911) (lf 3457327)) (node (lf 12684845197) (lf 1026937276495052932) (lf 1080992019110461608) (lf 3228003)) (node (lf 127005875364007) (lf 14966972615) (lf 9445818464106941382832) (lf 12080889908)) (node (lf 1450033) (lf 1108004270019068102) (lf 1720442135247568958) (lf 131953475846196))) (node (node (lf 1216014781417381894) (lf 12685058221) (lf 141302345490649) (lf 3375425)) (node (lf 1318945) (lf 1477224662940811272) (lf 68727060930637) (lf 3285391)) (node (lf 11342749833) (lf 7584096337) (lf 1859795) (lf 12080930868)) (node (lf 132503030833321) (lf 6241869851) (lf 3318163) (lf 14228676692))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7243dc4430b9d 0x1b5243ec05f00ca 0x167c2ed487f8e36 0x220e1cd83ce9103) (w 0x22162da8565076d 0x1b9a443c5650bb5 0x1cc435d48898e4a 0x19b2446c6951117)) (q (w 0x1c94391488f8e62 0x16d4449c6d31123 0xa540a7823c912b 0x18f432c81390312) (w 0x17c42fb85f30bf2 0xe9c1e0463d8012 0x3bc12e80da912f 0x159c11f489981ce))) (q (q (w 0x1cd433a889b8bb6 0x1afc36186070c12 0x1d5c0f787c6913b 0xc7a44fc05f00c6) (w 0xf3a450c46108b6 0x15ec1e048a38ada 0xa6a453c5c9114b 0xee2454c21b0432)) (q (w 0x1cc439748ab8736 0xf82457c721115b 0x1c121edc3db0aea 0x1cc435743e19122) (w 0x22ce39286809163 0x1b4245ac71f0d45 0x22e639788b78e62 0x1c442b748bb88f2)))) (q (q (q (w 0x93c3e347118c1e 0x4343ba48bd849a 0x183c39785da917f 0x223c33048c18cfe) (w 0x23162b484a69187 0x231e307872f0bad 0x1b4c464c7250d61 0xf3445b86ba9197)) (q (w 0x1b6636d86d8916f 0x233e23c88cd8d0e 0x175a468c8b30cc5 0x1c6c35948d38b3e) (w 0x1824334822a91ab 0x117c1ee48d78d6e 0xf342b285d691b3 0x23762cf85d891b7))) (q (q (w 0x237e3d782510fc1 0x233c15548bd917a 0x238e14785da91c3 0x1cc433f48e58b3e) (w 0x183c33f82a891cf 0x188406048e98e5e 0x1886447867e8183 0x3da475c2a9047a)) (q (w 0x41407c48ed820a 0x23c6336823c91df 0x1742479c7310e05 0x17fc31348f58a1a) (w 0x189e2be85ca8bff 0x1aa247bc6210551 0x624188865b0d9e 0xd3c1a988da91f3))))) (q (q (q (q (w 0xd4e13485cc869f 0x19760c486030cb9 0xf3246dc3a50781 0x15ac25348fb910e) (w 0x23fe14085cc91fb 0x240606581050ebd 0x32a481c1050eb9 0x1c643114905820a)) (q (w 0x241e22183c08c47 0x18a2484c1050ee9 0x1c9433146298c06 0x1ea440e801c9217) (w 0x92412887f8903b 0x111428985d0921b 0x1adc36d8668921f 0x235e46b83ba9223))) (q (q (w 0x1c2c35a49138412 0x129c1dd89158dd6 0x2466473872e922f 0x1ada474c8e90bb9) (w 0x4143b5491b8db6 0x13dc2e8491d8226 0x248608980ca923f 0x176a491c45f07b5)) (q (w 0x159c2ed49258b4a 0x24a620a85cc924f 0x622495c56d0775 0x23cc397465b8cb6) (w 0x1774496c54311e7 0x24c647985d8925f 0x24ce2028337063d 0x35e1d780d70825)))) (q (q (q (w 0x198c2ed85670455 0x24d630786050e5e 0x7249bc887079d 0xa9a3adc75b0eca) (w 0x1c6c39347658c42 0x24ee14782a69273 0x8a433186050d02 0x7c4475493d8412)) (q (w 0x23ae2f0883f051e 0x1da249fc59f0b71 0xf024a0c0ff01fa 0x16ba499c3c31266) (w 0x102e0ca81930816 0x21f2457c8af0b6d 0x223c390487d81a2 0xe9449983dc9287))) (q (q (w 0x16e44a1823c9267 0x9cc4a1c59f051e 0x251e12787d0928b 0x2526125824f0f95) (w 0x238a4a5c24b0fd1 0xa3c11e494d8892 0x2546307866d129f 0xa9a4a9c2270cc2)) (q (w 0x1d9411e49558cfe 0x22cc3914765851e 0x251610489449167 0x255e33187250c95) (w 0x4c40f8822702e6 0x193438d868292b3 0x2576206846692b7 0x257e07e80f706be)))))) (q (q (q (q (q (w 0x1aec4b0c4510799 0x22d437d49638c1e 0x23ea45ac5290622 0x181c30487350d86) (w 0x114411e86710cea 0x1c6c35f48fb851e 0xf344b3c73512cb 0x23ec2b3856d11c6)) (q (w 0x1c6c34c48fb88a2 0xc144b5c6d512d3 0x1c6c338496d88f2 0x176c11e86718e6a) (w 0x25c638c85f692df 0x147a4b9c0090cb2 0x25d625884b5035e 0x25de383871b0c99))) (q (q (w 0x13dc094854502e6 0x1a924bcc4b1096a 0x25c6188800912e2 0x2256210889508e9) (w 0x25ee30287230b71 0x89a4bec8930b71 0x158c252497f8412 0x260e4b186ae9303)) (q (w 0x261635887250d2d 0x23c24c3c4310825 0x104a478c6950c1e 0x3544c3498981aa) (w 0x262e28b84b2930f 0x65a4c6c2090479 0x3bc4c7c27d0506 0x264e09884a69323)))) (q (q (q (w 0x3f407c82610535 0x18063018600932b 0x1b9c1db85690945 0x1c82301c6050d62) (w 0x1b6c36146e79116 0xf344ccc675132f 0x267609881729337 0x11dc2dc829f1101)) (q (w 0x267e36887210e6a 0x1aec35f860f0c0e 0x107c2cf839b079a 0x26862cf85b48c1f) (w 0x25ba4d1c28f1319 0x16a42c249a5851e 0x26a609884a8934f 0xa9a4d5c7210b71))) (q (q (w 0x26be23b89ad919a 0xf3245bc8b708ed 0x234415349b18736 0xdfc23d49b38452) (w 0x26de1f3859a936b 0x5ee0e4817b02c9 0xaac4dcc8b30b6d 0x7c40bb49bb84e6)) (q (w 0xc1434e86090ca2 0x266412049bd86fe 0x26fe47d87f69333 0x9cc4e0c5010b6d) (w 0x1a7636d869c9387 0x14e42db49c58ca2 0x27261bf8544938f 0xef24e5c38508f1))))) (q (q (q (q (w 0xb1c1db49cd858e 0x274646a8726939f 0x1adc2dc85650771 0x19a430386090e4e) (w 0x17dc00446098cca 0x1acc1dc45f78bf2 0x8a4393856d0c0e 0xee22fcc6090b72)) (q (w 0x17e2303c39b1306 0x9cc2dc45f984e6 0x17e62cf85f88c13 0x51a332c0d301f5) (w 0xb1c3eb46b3806e 0x274e32e87009307 0x16d24eac2c70fdd 0x21fc32649d78652))) (q (q (w 0x194e30686528c9b 0x23c233bc60d0ced 0xdfc182487f851e 0x19ae306866a91e3) (w 0x12d24b9c9730311 0x6224ecc129057e 0x158c25146598cb2 0x1a96352831093b7)) (q (w 0x9fe13f8279032d 0x1c8c1db85650b71 0x1c224eec6050d62 0x277e36b87098e16) (w 0xbf24f0c47b0a8a 0x15f411849e3858e 0x5224f3c8ff13cb 0x26720a4c22f0356)))) (q (q (q (w 0x24ac11549e983e2 0x1ac630286630d62 0x1c3a4f5c8890c95 0x183634485450c1a) (w 0x87234dc70b0d35 0x82443f40ad815a 0xeea43fc37f13c6 0x1c407749ed930a)) (q (w 0x27c628c84b293df 0x224f9c2bf0775 0x193a2f8c5f30be2 0xe6c4b045f38e16) (w 0x27d64b186d08c9f 0x183a4fbc99907a1 0x1c8c49f460f88a2 0x24ec302c6810c0a))) (q (q (w 0x24ee06a831e8e47 0x5ea45bc451116d 0xae4178417b8246 0x14a414589d293f3) (w 0x27ee2eb85db038a 0x1aea4fec4430ba1 0xdfc41f48e791ce 0x280647d87b893ff)) (q (w 0x5d2501c2d90969 0x11241ee4a058262 0x282602889f8940f 0x27a505c0d101d1) (w 0x159c2dc4a0d80e6 0x18ae38e862a941f 0x27a4ffc2e913fd 0xb641e34a118402))))))) (q (q (q (q (q (q (w 0x285622887b89427 0x86450bc0d10161 0x167c2dd4a198752 0x286e17489328b77) (w 0x26405080750729 0x11ea50fc111143b 0x287c3a14a21919a 0xba44de805500b6)) (q (w 0x74c3ef88fb0fa6 0x5ec3f181650bc2 0x25241278251117a 0xb84091814d0496) (w 0x282511c46d00a2 0x23ec3e94a258222 0xfbc513c949049e 0x161c0a68a230b36))) (q (q (w 0x278a511c4bb05c2 0x1bb42544a298d2a 0x19404d4a2b8db6 0x278c4e289e8945b) (w 0x1c943258a04945f 0x173c13482270cc6 0x15418b84050a3a 0x2b407b80cb08d2)) (q (w 0x48c0a68585040e 0x198e098849d043e 0x28ba4d2c2091349 0x26943fb8a2f86fe) (w 0x11b40a686630b3a 0x1acc25846638892 0x12d2359c5171316 0x874006814705b6)))) (q (q (q (w 0x1acc18f85a90b0a 0x28ce02a80ca9463 0x198c5188859137a 0xae4170814d07ae) (w 0x6540c9818b043e 0x48c0b281d103a6 0x28743a8466380a2 0x21644de805500b6)) (q (w 0xeac18f4a3588da 0x1dca359c6b31462 0x198c07e8a31945e 0x24cc3598a3503a2) (w 0x87c0c58193032a 0x48c0b281d30572 0x534170805102f6 0xfbc128859b0bc2))) (q (q (w 0x28c60828a308cc7 0xa3c4d181f111ed 0x3fc51887ef10b2 0x1784170814d0cc6) (w 0x6542cd89330d66 0x1440b2818b0326 0xae410f83ef04a2 0x1cc432446638246)) (q (w 0x28c64f488f78cda 0x209c4a5882f1346 0x1acc2f0814d0cc6 0x64c0ca859b1266) (w 0x94402881650316 0x48c15c821f07de 0x1f1443f87bc8cc7 0x1acc33187b70f62))))) (q (q (q (q (w 0x62c0c981951266 0x166c12885e102ca 0x48c0a683ef05d2 0x14415c82e10b0e) (w 0x288c10f84bd0976 0x28043d846638496 0x21fe4df883e8d67 0x15402d8a250e89)) (q (w 0x23aa4dfc8fb137a 0x23ae1fa859b1282 0x2744bc803505b5 0x16c517874d106e) (w 0x824475882300aa 0x26fc3f589ff137a 0xb842c3887f03e2 0xd5c1af83130572))) (q (q (w 0x17842af487f86c6 0x7240e8887f11d7 0x53412881650d66 0x12f425d82e10246) (w 0xd5c1258a23097e 0x14415c866305e2 0x198e06a80e88977 0x32a359c10512bd)) (q (w 0x1ddc3ac80f710fa 0x21f243fc10110fb 0x48c43f82a903de 0x1cc433f828f0572) (w 0x21f60a689a30cda 0x44415481ef0eb1 0x74c0e8887d01fe 0x19fc12881650f92)))) (q (q (q (w 0x210c33683ef0e62 0x53447d828f1346 0x1fec02882e10246 0x12ee12584bb1446) (w 0x3f2336c4f90b69 0x74c0e8887d820a 0x48c128816510ff 0x25143b048fb80a2)) (q (w 0x534224824b11f6 0x1d824a0c4bb083e 0x2b44764945934a 0x23ec1eb840b0b0a) (w 0x64c0e981d1128a 0x48c0a6825102ca 0x167c10f85b100a2 0x23ec1af82f092f3))) (q (q (w 0x14415c89790ed2 0x14a408f89d291f7 0x88c1a481c50ade 0x139c0d1853704de) (w 0x16e423a85d71102 0x1b4439a87170b6a 0x1cc438d86db0e42 0x181c35d86bf0d86)) (q (w 0x107c2cf839b0c9e 0x9bc12588fa84df 0x12f417085871282 0x21fc4a2426f8976) (w 0x48c0a6825102ca 0x26943f4453780a2 0xbc40a683ef1266 0xbc61af80510572)))))) (q (q (q (q (q (w 0xbc40ca825102c9 0x161c091824b0a6e 0x9bc25d859f00a2 0xfd41d283dc85e3) (w 0x181e416883d0a6f 0x1da235dc2b91435 0x74c0e886bb0d66 0xfd4125825102ca)) (q (w 0x11b402885870246 0x3f407f87648d67 0x8240e981d104e6 0x92c128894b02ca) (w 0x114430386b30ece 0x53413782f10892 0x12ec02885870246 0x994131858484df))) (q (q (w 0xf5c205858484cb 0x64c07b80fd015a 0xf5e0388a2c85e3 0x23a205c25d0509) (w 0x34407c460783a6 0x1aee0f782aa8d67 0x7443af810505e1 0x92c128816503a6)) (q (w 0x93c2d880510246 0x9bc25d84bd0b0e 0xb840a68a2685e3 0x19b2137c2f104de) (w 0x23cc29f42f18e56 0x12ee29281e30bae 0x166a25ec45111c9 0x188412146bf87ea)))) (q (q (q (w 0xd8c49d46c38552 0xae445080fd01f6 0x23ee19c84b290ff 0xf1a499c9c50605) (w 0xd5c246493b857e 0x251621b835f1283 0x5ca4bcc9d1076d 0xe941e149a58ca6)) (q (w 0x274e39886e4937f 0x8ac4ffc56b0949 0x24c6498853e9403 0x28250dc3830609) (w 0x274c3974a23810a 0x24b649685d693a7 0x161c267849b098d 0x26164c28306944f))) (q (q (w 0xf6249cc9390dd1 0xeb41ef43d988ba 0x28d61b08532945f 0xc0a51bc1ad01dd) (w 0x1c6c3834a39911a 0x28f638185429477 0x128a374c71b0dd1 0x22c43974915922a)) (q (w 0x22c62cf892c8e5f 0x1f3c3ee88a10ebd 0xe6c4c183ba9143 0x28fe1c38492925b) (w 0x123a520c45f0925 0x16da521c4590856 0xb842654a4589f2 0x29260a68521148f))))) (q (q (q (q (w 0x16f235bca2b0d6d 0x1baa2dec4a91272 0x28ec34c46eb8e16 0xe0c18385450d33) (w 0x2140ee4a2b80b6 0x292e21e85cc9477 0x129a133c0d304cd 0x34c0744a4d857e)) (q (w 0x294628685ca949f 0xf32529c04b098d 0x151252ac4490d7a 0xc1a52bc5b507c2) (w 0xccc24a4a598706 0x1806300800894b7 0xe0c52bc59f14ad 0x297e02d830694bb))) (q (q (w 0xc0a530c08501f9 0x7bc3aa4a6393da 0x1a2c3444a6583e2 0x299e1c185448d13) (w 0x3ba534c3930145 0x6941024a6b8066 0x29be21a83c094db 0x132a538c49b0981)) (q (w 0xc41e14a738a42 0x29de02d8a1a94eb 0xeda457c8af1101 0xb1c42e46b78d6e) (w 0xcc0d6814a94f3 0x181e026860694f7 0x87253dc12114f5 0x13d42d7421d824a)))) (q (q (q (w 0xbce15c82f28b5f 0xb6a1d8c2bb0761 0xadc16e42db856e 0xb7e15b82de85bb) (w 0x59a0b2c12302c9 0x13c429941678246 0x1476277851c8a67 0x52a28fc4ef0a3d)) (q (w 0x4840a3414b8242 0x5260908148828f 0x2b24dbc589136d 0xfa44df40ad84c6) (w 0x28d62788a3484c7 0x1422285c4e70a15 0x139c283450989ce 0x55e08d81568a0f))) (q (q (w 0xb420aac11b02a9 0xac417342d1855e 0x14a6274852885cf 0x4e224cc4eb0931) (w 0x4441eb41398232 0x21fe084887e87af 0x28aa1a7c457069d 0x46431e4a2b83e6)) (q (w 0x17f62fe80088c7b 0x222fac5f50011 0x182c01540098bf6 0x17ee32a81888057) (w 0x71a0c4c6570311 0x19e412c41c78cbe 0x96633d82588c17 0xc4232ac6a10621)))))))) (q (q (q (q (q (q (q (w 0x1a9c18846578d46 0x19e635483108cbf 0xd52188c6ab0621 0x1b2420143558d5a) (w 0x100e36384028cf7 0x1262350c6df0931 0x1b8424c46a38dc6 0x1a9e389856e8933)) (q (w 0x15ba354c7150add 0x1cc4305456f8e2e 0xd5639883548c17 0x1a9a12cc72504b1) (w 0x1c2c0e346a78e4a 0x1aa638d86a8838f 0x186a33dc6db0cf5 0x1a2c015461b8d16))) (q (q (w 0x17ee38e85fa8057 0x1bca32ac71d0ca9 0x1c7c2fa468b8e3e 0x62638f81888beb) (w 0x187a32bc71f0cad 0x1c64322461f8e32 0x1a3638c868c8c8b 0x22350c7190d41)) (q (w 0x1bfc32f40098dfe 0x185e36786168cbf 0x18e2316c6cf0c59 0x1b3c34846398d9e) (w 0x17f636785fc8d23 0x190233cc6cf0cf1 0x19f431746418cfa 0x185633e86148c5f)))) (q (q (q (w 0x7231dc67d0c75 0xaec00e43198632 0xade15b801c8577 0x7233ec8150039) (w 0xae400e42ad855a 0xaf615e801c8573 0x7218ac3150039 0x1ed400e431d863a)) (q (w 0x1ab6405801c8d57 0x72363c7ff0039 0x206400e46c99042 0x1b6e401801c8d9f) (w 0x7236fc7e70039 0x201c00e46e1901e 0x1bce3e7801c8dc7 0xc7a00ec7490039))) (q (q (w 0x1e2418f401b8036 0x46008831e8dff 0x1bfa00bc017063d 0x494056431f8f42) (w 0x19f63cf867c815b 0xaf2156c7870559 0x47c35142bd824e 0x126608f84988d47)) (q (w 0x1aaa350c11f0d41 0x1e6435646ab8ef6 0x1b1e3c686c68d5b 0x1b3a364c7ad0d91) (w 0x1e4436d46cf8f4a 0x1b7e3c186de8db7 0x1b8a370c79d0dc1 0x1dfc37946e38f2a))))) (q (q (q (q (w 0x7639f801c8de7 0x89a37fc1311401 0x25ca385c13111fa 0x4bc389c20d0416) (w 0x1c2a38ac22d0452 0x2072385c90b1112 0x21bc00880170036 0x1c664ff82268e2f)) (q (w 0x1cb4393866b0dd2 0x1c6e09884f90b6e 0x8fa38ec58f098d 0x1c9639d871f8cee) (w 0x1cc628e81b30b99 0xf041e383390af6 0x1d2621a873f914e 0x1e260fa84f914cd))) (q (q (w 0xada398c7310b91 0x1e861e383c10752 0x12923dac89d1105 0x89c2b186670dd6) (w 0x1f3e27c81310e36 0x1f3a3f3c2bf0789 0x176238dc71b0ace 0x167426587cf8a42)) (q (w 0x75c04c47ff8af2 0xe744b848038396 0xdfc1834807873e 0x203e32981789017) (w 0x8a240ac1af0a39 0x206648588c91256 0xc42410c44d1249 0x33a1bdc37306f6)))) (q (q (q (w 0x15f42e740ab8156 0x1cc03a82310a3a 0xf7a067c0ef14f6 0x14ec2ee48fd8af6) (w 0x24960f882aa8a77 0x24ae27384e90a7d 0x25c608d811902e5 0x16a423183ab130d)) (q (w 0x261e1d680b092e7 0x280606889ff842a 0x142a533c4170621 0x11da53ec6790dee) (w 0x11344108a7f9172 0x84411f4a81882e 0x2a1620b83b69507 0x2a1e23284630e2d))) (q (q (w 0x23e2544c5670479 0x11d429185a7083a 0x2a2e41085dd0bb6 0x226a120c1510481) (w 0x1b4433b889b915a 0x13e42514a8d8dba 0xabc15a8809103e 0x13b42db8870951f)) (q (w 0x167c5224a9189ce 0xcec01a82dc9527 0x16d254ac0ef078a 0x11941ed4a9789da) (w 0x2a6e2d185b89533 0x29ec11885831529 0x13e44d04a9d81de 0x2a7e2ea82a89343)))))) (q (q (q (q (q (w 0x1762550c4410e2d 0xeda551c1bd037e 0x1772552c2b3055e 0x2a8a553c1bd037e) (w 0x2a260de81bb1512 0x129251dc2991475 0x139c54b4aa989d6 0x140c1668602952f)) (q (w 0x2a6e1368a9a9557 0xc9e193832b0951 0x2ab627684e90bad 0xa2c557c5a70bb5) (w 0x2ace19584a29563 0x172255ac4970949 0xd242eb4ab789ee 0x2aa21a4c45308f2))) (q (q (w 0x276c2db4aa989ce 0x2ae61b7830493b7 0x91255dc037056d 0x9c0ba4abd82be) (w 0x6c00b86ac957f 0xa1c2ed4ac18022 0x2aee0908aba9587 0x2b16170844907b5)) (q (w 0x1762563c4530bb5 0xe2c04f4ac98b4e 0x1bdc2834acb810e 0x1c042944acd8cf2) (w 0x7840f4865a959f 0x14b40af84c295a3 0x4400b86da95a7 0xc1a36dc83d0036)))) (q (q (q (w 0x5da41ec47912d6 0x23e24adc2a912b6 0xe741db4ab19562 0x1114218871695ab) (w 0x2b66083877495af 0x226a56dc5ab0b9d 0x27ac0ba489b911e 0x2b762d4871693d7)) (q (w 0x196a49cc9390945 0x7540cb4adf852a 0x15e42d584c70982 0x2b862e885cd0a2a) (w 0x27a571c287110d 0xcdc16e4ae580e2 0x34573c3c10786 0xe2c083809a95d3))) (q (q (w 0x16ac2e54aeb810e 0x29fe53f888095db 0x4b413a85050b79 0x2bbe46283b68b7b) (w 0xcdc578c01105b9 0xa9a579c3c10786 0x113433c49b99372 0x83c4b74af588a6)) (q (w 0xe745424af78b4e 0x25464a88648950b 0x2be61d283e70781 0x131a57dc3811079) (w 0x180a57ec3e30afe 0x1b3a57fc41f09f2 0x2c06435801b002e 0x2c0e33f888f047d))))) (q (q (q (q (w 0xae409289a7063d 0x7540b24125857a 0xee2582c4c70982 0xaea583c4771196) (w 0x1d40774b09875a 0x7ec042809e9617 0x22e645c8880961b 0x552587caa50ff9)) (q (w 0xb72588c6590c8a 0xb8417f4b138672 0x1bb448d83b6962b 0x2c6617082fc962f) (w 0x2c6e15882af05f9 0x16da58ec32f0e2d 0xe0423c4b1f84e6 0x3e40eb808e9643))) (q (q (w 0x1a9c399408f81f6 0x13e42cf89309647 0x2c9621a83c69263 0x150a593c50d0b91) (w 0x12c1794b298e12 0x2cb61f688d89657 0xe3400b801100d5 0x1245294b2f8726)) (q (w 0x2cc628784b894a7 0x25ee2cf897b0e65 0x1440ea84bf02cd 0x7d41c289e082cf) (w 0xf741af82f2897f 0x16241d683df1667 0x150c4ef847a966b 0x2ce628c85ce966f)))) (q (q (q (w 0x2cee28881410965 0x130a35bc2c70d6d 0x12ca137c4c104de 0x126c2584b3d8936) (w 0xe941ef4b3f899e 0x133c24d826e9683 0xd3c1aa4b438b0e 0x22b4445852305c6)) (q (w 0xd561f288da869f 0x16fa5a2c9150775 0x108427f89b51126 0x46c08e823c9127) (w 0x2d1e24d8584936b 0x8fa5a4c2090451 0x3543b14b4b851e 0x1c6e139871a969b))) (q (q (w 0xeda5a7c69b0605 0x107c5524b519192 0x1144147889c954b 0x2d56269880c96a7) (w 0xbf41bf8b57902e 0x2d6634d82af0562 0x17625adc113091d 0x1ccc39082a5138e)) (q (w 0x9cc35387110d02 0x167c15a82b30412 0x93c3e649c7851e 0x205c40f89c716bb) (w 0x2d0a5afc5e70bc6 0x17744048b618a42 0x2d965af848e96c7 0xfdc5b3c10d091d))))))) (q (q (q (q (q (q (w 0x24441144b698bc6 0x2dae1f983c09223 0x2db62f283930921 0x167c147871112a9) (w 0xad4159848d01fe 0x26424aac2730412 0x204c3c38071010a 0x2dbe04680fc9323)) (q (w 0x28c04383910021 0x1d1c03280710132 0x204c0f881ef102e 0x19625b8c10503be) (w 0x262311c0c30c46 0x1c444d54b7383f6 0xad4159820904e6 0x250622e89409357))) (q (q (w 0x1d8a44cc0791131 0x4343b14b7588be 0x2de601880ca96ef 0xdb417e4b7b878e) (w 0x441564b7d8922 0x2e061c38b7f8036 0x1d8a5c1c9630d29 0x16341ef4b8581a2)) (q (w 0xad41578992970f 0x2e2e0d781469713 0xf125c0c38d1701 0x11845b74b8d895e) (w 0x1c7e38f86c4971f 0x1d8a5c8c66b0451 0xc40658b93820a 0xab41fa8443078e)))) (q (q (q (w 0x9c45448622972b 0xa9c154823f0b4e 0x1a2433b88ad0e22 0x22dc1db86b90d5e) (w 0x20443c282b30562 0xad41578007000a 0x193a003c209051e 0xedc40086af1116)) (q (w 0xabc15982b107de 0x4043a380650196 0x93c3e6800701fe 0x188e5ac86b4800f) (w 0x1c4245bc9a50ddd 0x269615a82b30b3a 0x2e5e077802d0195 0x206c15683ef1726))) (q (q (w 0xaa429d84789733 0x265c34486d10e72 0x193c22886c51116 0x14ec5cc88008a77) (w 0xa3c2f088170562 0x1d1a29dc7e51036 0x3fc08080ef00e2 0x2e6e12887b29733)) (q (w 0x19fc14782a916e2 0x17342d589a501b6 0x8245a68b990a76 0x14ee15687e51036) (w 0xc0c34f86890555 0x32c3d9805516e2 0xabc15883ef04a2 0x193c47382a696e3))))) (q (q (q (q (w 0xac45b88801051e 0xfbc06548e78ffa 0x19fc445864f1002 0x77c158828f054a) (w 0x1d1c03289910132 0x37406d88e70202 0x14ec134825d01be 0x1c20a824f0f9a)) (q (w 0x206c5ca87fd055a 0x42003c7e5169a 0x2da424a84610666 0xc0206ec5e307ee) (w 0x32c4d280550d2a 0x37424a85c906da 0xa043e6820907ee 0x97406d8109087a))) (q (q (w 0x178c15788130562 0x36c08480dc8a77 0x10f42e885cd0b56 0x201429d85e31026) (w 0x206c5a687e5000e 0xe242494007855a 0x14ee33586ee81bb 0x239e1ee835f07bd)) (q (w 0x8a24c8c0ff01dd 0x15825b4c7110cc2 0xfac46c4b718722 0x10fe21f8af891b3) (w 0x29ba5cac5870b35 0x2e140034b9987e2 0xf0419b83c2800f 0x2e7e2cf89aa973b)))) (q (q (q (w 0x1c40f824f0f9a 0x2dea5d0c7e51036 0xab45c98ba1082a 0x24fa156c81b07ea) (w 0x2e141564b7b8e5a 0x2e1658182a6855b 0x167c388820916b9 0x1abc40f82b50566)) (q (w 0x1ff440f8805154a 0x2e4e0f782a896bb 0xab440d8b5d0fc9 0x204c5c042ad800e) (w 0x265c39c88e496bb 0x1d8c22f8801079a 0x2e0615982b10892 0x205c20a8b5d12a9))) (q (q (w 0x93c3e689c71356 0x207c5c0859f07ee 0x167c59188e492ab 0x2d344aa87e49357) (w 0x1e15680071036 0x1eca156c2090d4d 0x134c2cd49559712 0x2e525a6c5871647)) (q (w 0x10542464b81899e 0x15142da80ff06da 0x1a2438287290552 0x2a3c37788890dd6) (w 0x2e8640f880909f2 0x2a925d1c433078d 0x10ec24746238c46 0x188c40281130b2e)))))) (q (q (q (q (q (w 0xf6c1d582eb002e 0xfbc2c4881307ba 0x2dd44024ba58ffa 0x207c5d287fd0c46) (w 0xbac5ce80168c47 0xe941ee83df081a 0x1c40983ef0c46 0x10fc00b46238b12)) (q (w 0xf7420683df05d6 0x188c2c483e7074a 0x279a5bac813000e 0x1f3409482810b2e) (w 0x222420a8b89094e 0x278c35a8697139e 0x117c402837f16b2 0xabc15982b10ec6))) (q (q (w 0x134c40b8623056a 0x133c40484d70f66 0xbbc1ed8b750ffa 0xf6a311c3ef000e) (w 0x188c4064b5985d6 0x14de2c485368c47 0x13040b083650a65 0x179c2cd4b75898e)) (q (w 0xf7a5c4c58907d6 0x15fc177858907de 0xf6c5c48b74974b 0x2e9e2c482ef07d6) (w 0x207c552872f11c9 0x11242cd87fd0bc2 0x16241ef83db074a 0x2ea628684b2954b)))) (q (q (q (w 0xf6a552c3ef1549 0x201455283ef16ea 0x20341778ba5174e 0x162400387e50c46) (w 0x188e28d8146800f 0x25543e64aa5896a 0x2d0c12782511012 0xa3c2ee89558a42)) (q (w 0x1af44cb88890e72 0xacc158896108a2 0x2dd45af880496eb 0x1b942678a8e96eb) (w 0x207c2cf87110b36 0x8242c382b50566 0x10542218b0e974b 0x246c11382690b9a))) (q (q (w 0x1b94376866b134a 0x202409889930dde 0x166c26b84cf0f66 0x8242c382b5055e) (w 0x2e9612787cd174a 0x2dd45d28b23102d 0x161c00388010fca 0x2dd61fb88049647)) (q (w 0x1ecc147899316c5 0x1ce412782510f9a 0x193c35e89971112 0xad415782b108a2) (w 0x2d8e5ba87fd1002 0x2d8a5bac2091695 0x11bc1db4b6387ea 0x1a7448d89b105fa))))) (q (q (q (q (w 0x264c37286ed1116 0xad415782b30562 0x1f940038b62974b 0x12ac2cd40079646) (w 0x12ae4538b250aea 0x12f2591c11301f9 0x178440f896112ce 0x20325b1c2b30562)) (q (w 0xbac1f14007800e 0xe941f4890685d7 0x2eb652d85d09757 0x206a5d7c38d0919) (w 0x19841134007800e 0x12cc2e48129134a 0x82447a850d04d2 0x2d7600b8b5c9763))) (q (q (w 0xf025d9c1130929 0x5c5bf4bb58752 0x2bb62868aec96ff 0x2d761c3881316b9) (w 0x2dfa5dbc4610ec5 0x6d428f48139026 0x1d8e22d876296ff 0x1722488c9110775)) (q (w 0xcbc19983bf0af6 0x2eee086846a9773 0x179c40f89c7102d 0x93c3e68bb30bc6) (w 0x7c458849c78876 0x14408878503da 0x1e1613a89c0800b 0x204621d81090919)))) (q (q (q (w 0x27063f289c71035 0x271e0fa83830a85 0x2c463b18bb71025 0x27045888b770925) (w 0x104e21584129383 0x206c3f28b5f1381 0x2c461d583dc9383 0x206c3f2811316c9)) (q (w 0x132c4064b5f8856 0x1a7c3298177029a 0x1d1c0f9805b0602 0xe241ad8357102e) (w 0xac45af881316ba 0x2d7e4e0836d055e 0x5344068a27151d 0x1a5c329888902ee))) (q (q (w 0x7cc02d83010d3e 0xe241ab88170e8e 0xabc158881316ba 0x104a5b2c5b106da) (w 0x1c5af85790afe 0x2d7e40d89c116ca 0x1c2b885750825 0x270440d8b6516be)) (q (w 0x289c4e78808800f 0x23240bb814d101a 0xc0434f86970ca6 0x205c3a381f300b6) (w 0x204c5ae838906ae 0x105421a84290ffa 0xdb415782b30562 0x132c2bc873096bf))))))))) (q (q (q (q (q (q (q (q (w 0x5dc0a6880d144e 0x16c180869f0ca6 0xd5c40b874703e6 0x204c5ae838906b6) (w 0x178c1b682af0562 0x155408b839696bb 0x2d7418d85a90b92 0x27042cd8b5f091e)) (q (w 0x206c003881f0bc6 0x2d762c3880c800f 0x204a003c81b000e 0x270400383590ec6) (w 0x1d8e128881a800f 0x226a003c0070f66 0x17244d282350472 0x2cfc54783330662))) (q (q (w 0x194c4448177101a 0xc0434f86970d2a 0x1d8c3d9805b03e6 0x1f9415782b10892) (w 0xccc197836d1036 0xe3c3a3838d102e 0x1a0a11ac9c1000e 0xaac180876392d2)) (q (w 0x9443d981f100b6 0xabc15885d104d2 0x2032409c48f01fe 0x1a5c4448a8f167e) (w 0xabc158805b0602 0x8d440982510f66 0xcbc198836d1036 0x1d1c1c688170666)))) (q (q (q (w 0x8d64e08007071e 0x7d44068b3f1741 0x120440f828f0b3e 0x205c3a382350bc6) (w 0xcbc1c68333071e 0x206c3f289c1000e 0x150a003c81b07ee 0x1c242a0423583e2)) (q (w 0x204e13982268e8f 0x159c0f38005129d 0xa3c2ec8ac90a86 0x1a7438689550fca) (w 0x1a7c33b8695115a 0x203458d86971112 0x16003880506fe 0x26aa44dc8bb0bb9))) (q (q (w 0x201415a82b308a2 0x20043f28209000e 0x25560028b569177 0x105420f8af90ff9) (w 0x1f9412787cd173e 0x178440f8007100a 0x20024d2c005102e 0x20143f289a516c6)) (q (w 0x166c0028817000e 0x22ea4aacb5d12aa 0x93c3e6895507de 0xacc15889629177) (w 0x1c40283ef1002 0x15e45d849a592aa 0x1abc58784150b92 0x22ec40f850d134a))))) (q (q (q (q (w 0x93c3e68ba51012 0x20045b183f50ffa 0x2014002881707de 0x2d543f28955000e) (w 0x165cd8005102e 0x1e1c880750145 0x156a3f2c28111e9 0x12e23fec56106b6)) (q (w 0x14bc2ad48bb8252 0x236e1f488da92ab 0x5da002c0051035 0x2e2c25849a5829a) (w 0x206a4d5c57f096a 0x164412249c18496 0x128c20a8ab6951f 0x2c3e20284689593))) (q (q (w 0x55a1dfc435077d 0x6b40a346458c8a 0x27064e080049637 0x5c008801b0d8d) (w 0xbbc584482d905a 0x2c262c683db07ba 0x10ec5aac07501cd 0x250c238896e96af)) (q (w 0x2d76147859f0eca 0x156a5afc1cf0a65 0x17444c7852d03f2 0xcac1fe831096c7) (w 0xa4c14a88f896cb 0x2e2e1f8859a96ef 0x6ac5cdc037028d 0x2e862598b9f8962)))) (q (q (q (w 0x143447a85c90af2 0x40439e4ba58bc2 0x65c4c78ada9763 0x2cc05a8600976f) (w 0x2efe20f89dc977b 0x2c025e0c25b032d 0x2d92580c86b0022 0x8a42db80270c02)) (q (w 0x8a25b2c2270b72 0x6842df47138e26 0x22444858277044e 0x62c0c982849787) (w 0x253c47b8970978b 0x1e6a5e3c7a303e2 0x4744094bc9899e 0xe6435348138232))) (q (q (w 0x11443c7858907ba 0xa3c337896f0892 0x46c1258781129e 0x2f2e2cf811f023a) (w 0xe6c38886a9133d 0x1e3c3c58451083e 0x167c5e583ef07ea 0x32a354c11f023a)) (q (w 0x267e154805501fe 0x223c2f9867f02e2 0x7c44a7828f0ce6 0x94412587790f02) (w 0x2f2e08c811d0236 0x1eac2f087a30b32 0x2f2c3d146a98d52 0x1aa43c983f70bce)))))) (q (q (q (q (q (w 0x1e4e16384a68d53 0x1e5c5e5c11f0232 0x293652683c4979b 0x2825e7c4f70949) (w 0x25c25e8c393022e 0x46c4a74bd383e2 0x4744a74bd5823a 0x26664cc83ce97af)) (q (w 0x1e6a5ecc4d70f35 0x93c3d3479b89a6 0x46c2f08bc697b7 0x11442eb4bc7823a) (w 0x1ccc4714bdd8b3e 0x2f861c0847a97bf 0x130c5f1c36113f1 0x1df4485881297cb))) (q (q (w 0x2f5c3c04be797b6 0x2f5e08d8be70cde 0x2f5e5eb824b0f4d 0x147248fc269123d) (w 0x32a28ec33f036a 0xecc1e48be787f2 0x2fae228847497d3 0x1e8a5f6c29d044d)) (q (w 0x273c3cb8a5117a6 0x89c13485cd082a 0x19cc48588c90be6 0x46408e8bd50cde) (w 0x268a5eacbdb0efa 0x46c2ce86a70cde 0x2f6c3be811f023a 0x2f5c3d5839b17aa)))) (q (q (q (w 0x192444789a297ab 0x2f543bc4bd397a6 0x1e025eac7a704a2 0x1aa43d38bd50496) (w 0x110c2e64bd58f4e 0x242c1138bef84d2 0x162c3c0894f0cde 0x46408e811b0ae2)) (q (w 0x2f543c58bdb0efa 0x1e2c35f8bd70f56 0x2f642c5c6a917aa 0x162e5e4858a97b3) (w 0x19ac4da8bed12e1 0x46408e86770ca6 0x92c3c08bdb0efa 0x254a4dacbd90ef2))) (q (q (w 0x46c2bd85cb04d2 0x2f643bc8bc7023a 0x2f5c3d5824b0f02 0x26d437784a509ee) (w 0x2f6c3be8119023e 0x1bbc25382bf0786 0x47c08c83f5136a 0x1e5a08fcbd50f16)) (q (w 0x125208fc11f0b16 0x1694353458b86b2 0x47e08f87a6936b 0x1e3a5e3c21704cd) (w 0x2f325e4c11f07de 0x1bac5e4859b09b2 0x47c3c785890cce 0x263414e89709793))))) (q (q (q (q (w 0x2f2c37786770ca6 0x92c26c87810f2e 0x2f2411383ef0b36 0x162408c811d0236) (w 0x9443bc811f0f1e 0x4663548bdb0efa 0x24fc08ec41515f1 0x9cc409866b0e5a)) (q (w 0x4643c585e10f56 0x2f6c3be811f0f1e 0xa743cd89b6853b 0x47c3c781190f16) (w 0x47e1d289068233 0x9443c08bd30ef1 0x2f6c3be811b0496 0xb6a08cc1190f46))) (q (q (w 0x12c4222811b806e 0x29442bc85d10966 0x1aa621c8bac853b 0x16123bcc33b05b9) (w 0x99405680d50b5e 0x1e0608880ca8efb 0x126208cc1190f4d 0xad43504499856a)) (q (w 0xad615a86a28d43 0x9ba351c33f16fd 0xcc45dc426f8b0e 0x1e3e2c488d88f17) (w 0x2d5a3cbc587168d 0x10b444b479b822a 0x1e8e2118aaa885b 0x29f23d3c0131669)))) (q (q (q (w 0xe1c59747ab89ce 0x1ffe2b887fe9027 0x2d8a1a7c457069d 0x15cc264489789aa) (w 0xea457444c5898a 0x236626c8ba48993 0xeda1a7c371069d 0x15c4038bbd14ce)) (q (w 0xbf4181837506de 0xc424b8c119016a 0x1f924dbc417083a 0x15ec5c647e5887a) (w 0x110c2e685d113ce 0xdc5894a678502 0x279c2e8857b078a 0x29f6221828111fe))) (q (q (w 0x174428ec51d01dd 0x95435086589557 0x22042eb81a3038a 0x1a9c39c8a970b6a) (w 0x220c35e89971122 0x4641cd8211017a 0x71412a865895d3 0x16d444085d70346)) (q (w 0x265c4488739152e 0xb9405f83d10d7a 0x1430e861f0be2 0x2b7a0e2c1190466) (w 0x16d444081a304aa 0x265c4488739152e 0x196256fc1190d7a 0x1c8455685b50346))))))) (q (q (q (q (q (q (w 0xa5435387110e66 0x2cbe08c823704aa 0x1ccc3538223016d 0x180415a8b2f0bb6) (w 0x8cc00280bf0bee 0x100a0e2c119038a 0x141c2918679019a 0x95414a85fb0de2)) (q (w 0x16d444085d70346 0x224439c862d152e 0x1af44cb896515be 0x1457481c51106) (w 0xb24163839b0466 0x1c420e2c1190582 0x2f411b8601056a 0xf341e7888105ca))) (q (q (w 0x8cc002888b115a 0x7141dc44038232 0x100c39086af0b72 0x7161cd82c70592) (w 0x1c0415a84f90a51 0xa540d1856f0cba 0x16e4171823704aa 0x22042eb8aad0b6a)) (q (w 0x22b439583cd079e 0xedc357891b1116 0x71608c839b038a 0xeda11bc1370455) (w 0xe6c1638255930a 0x145410085608807 0x3408480da8adf 0x29ec0a580ed01de)))) (q (q (q (w 0x18b6295826e81b7 0x26162d4843111fd 0xa762f0850d0539 0x12cc54bc3370235) (w 0xeec5de89b695bf 0x129a574c119139e 0x2b0229dc22b0a76 0x19e424c4ac190ae)) (q (w 0x108c4eb83b6965f 0x2da4ebc8911192 0x2de08c85f10c3a 0x142259ac9811489) (w 0x15a425384a30342 0x8241398b5c8343 0x162e2c5848e968f 0x2d5e05e80bf016d))) (q (q (w 0x12425aec43d0b9d 0x150a5b1c38d0876 0xefa5bfc1bb0386 0x9d42dc43e587ca) (w 0x2c0e58182a4971b 0x2f025d2c28f0412 0x39c07481d70362 0x30a0ebc0fb11de)) (q (w 0x2eb611f823d0086 0x2c225dcc04b07b5 0x2f0600c800d08be 0x2f262d284550bad) (w 0x46422a845711f1 0x2f3634482a49797 0xe240084bd38e5a 0x17842cd4bd5871e))))) (q (q (q (q (w 0x4644fd4bd78b12 0x2a2e08c8a8a93f7 0x17c238ac1190e29 0x46400445f18232) (w 0x17d608c85f48013 0x1802403c119100d 0x4642fb46018232 0x17f608c85fc8bef)) (q (w 0x197232dc1190cb5 0x46432c465d8232 0x17ee08c85fa8cb3 0x2ac20c4c1190311) (w 0x46447c4ab18232 0x2b4608c8ad091f3 0x1c4a5bbc11916ed 0x4645b247138232))) (q (q (w 0x46608c8bbc96cb 0x2ef61fa83e91081 0xb0e47c82c30945 0x20ba5ecc3ef1045) (w 0x20ba5edc8330bc2 0x191c0aa4bed87ea 0x17f432d4bf18bfa 0x14a42fb86fc97e7)) (q (w 0x1bf64b0834d05ca 0xc425eccbbd17b1 0x17f431f4bf58232 0xdfc497463f8272) (w 0x2fe61bf854297ef 0x2fee2258417160d 0x1b8a5fec4510bb9 0x212c00d8011002e)))) (q (q (q (w 0x2ffe30083109097 0xb340538045068a 0xf3444184750052 0x259436c83b9076e) (w 0x1ccc39a87391192 0x2b42600c4510736 0xa9c1558c038512 0xdbc17182fc980b)) (q (w 0x30262c883dc980f 0x3b607680f101dd 0x1722078c1310455 0x6cc0774c0b8afa) (w 0x2ee406541b3836a 0x8a4013863e836b 0x894254463f844e 0xb9408c82b49773))) (q (q (w 0x3062fa80c0981b 0x1a92607c0a7016d 0x14a2608c44f0896 0xccc24641bf837e) (w 0xb045ff4c13867a 0x305e16d84b6982b 0x5e2523c14d148d 0x15ac4c9497792ee)) (q (w 0x306e21e85d09833 0x13be27784f50b95 0x27e227ac4511101 0x4c40bc4c1d8096) (w 0x130c02884c0983f 0x308e27984f11843 0x712612c9f90995 0x21ca0e2c59f08a2)))))) (q (q (q (q (q (w 0x105449f44ef89de 0x309e28088f890e7 0x89a45bc8b70949 0x4c4104817912ae) (w 0x30a62c7824492af 0x2e6e2598b9b0961 0x13ba615c0bd079d 0x253a277c26904e6)) (q (w 0xe941f24c2d82da 0x67c0d184a487cb 0x9ac138865c833f 0x129646882a48347) (w 0x215e113813110ad 0x32a468c4350929 0x302595c3df1656 0x8941554c2f8166))) (q (q (w 0x130c61181649863 0x13cc0ca84f10b0e 0x656125825110c2 0xf02278c575120d) (w 0x2bd44b744f3886e 0x30ce1bf8bea9847 0x30d60ca84d310c1 0x30de27e84fb11f1)) (q (w 0x239444e88a30e49 0x22764e889ce8e4b 0xddc2a249d18b6a 0x30ee13482a49873) (w 0x215a61ec131044d 0x1a044858861099e 0x21865e98a4490af 0xbca522c9190549)))) (q (q (q (w 0x215c1524c3f809e 0x82461a886b03e2 0x1f0c3ee828f09de 0x92c128824f0fea) (w 0xeea0cac1950b2e 0x106c56a44ef858e 0x17ec37847c3858e 0x1fd62fe8ad08fbb)) (q (w 0x215e09681e902f1 0x21ae09982cf094d 0x30d632c81510bed 0x15124e4c1f11391) (w 0x7c41524c4183e2 0x31161bd84789887 0x1b2e32f86cb0849 0x1722623c41d08f5))) (q (q (w 0x6243214c498886 0xd1c1a582fc9897 0xd2e6258154868f 0x3136148828b0cb5) (w 0x1e02627c39b13ad 0x4ac38a4c5180ca 0x17c0654c53845a 0x315e01883c698ab)) (q (w 0x6fe2ec81bf0549 0x90a0cac19510dd 0xd4077486f829a 0x316e05f85f698b3) (w 0xa944c6816b044d 0x317634486770cd6 0x265d680090c49 0x2312312c1510bf9))))) (q (q (q (q (w 0xf8a462c9cf058e 0x2e4a547ca8f0b06 0x2d42fb4b938202 0x3186096865a98bf) (w 0x8c2631c5fd1899 0x12b61408b5d095a 0x2ace1668ab3076d 0x115c1e6834d11a5)) (q (w 0x319e186842498cb 0x1c42634c39b09dd 0x6ec0ab4c6b8b4a 0x5d2636c17502f2) (w 0x16742eb4c6f808e 0x17943f24c718b9e 0x168e2d185b68fcb 0x1762639c53d10d1))) (q (q (w 0x13b458f4c75851e 0xc3c2124c7789ce 0x31e624e892c861f 0x8b263dc8ad1559) (w 0x196a63ec271026a 0x9b42d14c7f841e 0xb241718bfe9903 0x191632286589907)) (q (w 0x26da12bc2570e21 0x8455f4c858c02 0x840138178957f 0x13b42758710990f) (w 0x4ac138822c89d7 0x322e17b81769913 0x30be4e080b5185d 0x176c1a685a50621)))) (q (q (q (w 0x30346354c8d8bba 0xe6c16382c11906 0x27046074c6b8166 0x324629285dc991f) (w 0x18f2557c293155d 0x324e09882090256 0xc3a64ac08100a5 0xcac285430b8616)) (q (w 0x108c20d86a4861f 0x319e1848c66992f 0x2c0264cc23b0549 0x326e5558431088a) (w 0x320e16082e51905 0x5d2637c04118dd 0x31bc1e88043007a 0xa9c0f7810298df))) (q (q (w 0x4ac1128c4d054a 0x2c6e0198b1a993b 0x18ec08c8c9d18dd 0x1c4231dc3110cf2) (w 0xff421242218442 0x15c1814425864e 0x180415a4c9d85ca 0x328626684b0993f)) (q (w 0x51a541c0bd1505 0x126c6504ca38a32 0x65e0ca81969943 0x9fa4c7c195131d) (w 0x6544ba427f832a 0x21fe0ca887e92eb 0x5a008c1950021 0x65400d4017832a)))))))) (q (q (q (q (q (q (q (w 0x2b860ca8ae08037 0x2bc2579c19515e5 0x6544094af1832a 0x225e0ca88969027) (w 0x2f525dbc195176d 0x6540eb4bd5832a 0x2de4e080b6832b 0x3020ebc20f04ad)) (q (w 0xf42060c9c1014e 0x1bca12bc0bf05ca 0xa3432d4ca58022 0x4400d86de994f) (w 0x7ec2968a3a9953 0x6c3644cab82be 0x31862fe8c60995b 0x4400d80170dc1))) (q (q (w 0x329600b8ca4995f 0x6c3554cb18036 0x1c401c4cb38022 0x16fe13985be996b) (w 0x32b265bc567044d 0xa92656c011002e 0x66e113863f0336 0x32e613582710cb5)) (q (w 0x17265bccb70b71 0x44439e4cbb83ea 0x263c2e8473d820a 0x32fe27c84a8997b) (w 0x65a660c0850131 0x65a0fcc1f903fe 0x3bc074807301a6 0xa5c0cb41ff931e)))) (q (q (q (w 0x6cc2e74cc38532 0xf340228c2e998b 0x33260688194998f 0x4d61388135044d) (w 0x32ca665c9c70205 0x5c6544cb3802e 0x33361678bfe9953 0x293e4c78a4f032d)) (q (w 0x3322667c1c302a9 0x3052668c10d087a 0x14942ec4c158592 0x332600c8cc899a7) (w 0x32c24dac2b51369 0xa9266ac45b08c2 0x270c62685d90a72 0x335e2cf82730b6e))) (q (q (w 0x33662f283870921 0x19966618665032d 0x3312551caa30549 0x91414c8cc3131e) (w 0x3ba662c5790b02 0x17dc64b4cdb931e 0xeec1db80b3016a 0x2cc05a8bf299bb)) (q (w 0x337e14f822c97e7 0x33864c68ccf0bb9 0xb1c60a86011369 0x333c2ef49b58592) (w 0x2f942634ccf931a 0x130a671c4d717cb 0x277c2a14ce5946a 0x292e2f18a4a93bf))))) (q (q (q (q (w 0x2d862eb8b610fb1 0x1c5a673c52d0985 0x4045f04ce98856 0x33ae1c9849497c3) (w 0x1b2a676c4610e2d 0x118466c4cef859a 0x11445a9888299b3 0x33ce2f28b2699e3)) (q (w 0x33d628684db0965 0x3f267bc519032d 0x22742dc4cf98396 0x71620f81c4913b) (w 0x12d425983390a3d 0x12545dd848a99f7 0x172418983170666 0x1a243874bbb8e62))) (q (q (w 0x2c5e58b84a699fb 0x273a67fc5210985 0x232c6194d019196 0x30ca681c9cf1197) (w 0x19bc11f49f593ea 0x341e0dc81969a0b 0x6a613c4ff184d 0xeda684c42b0876)) (q (w 0x158c1784915922a 0x13e41db89151236 0x33f667e82a885e3 0x342e1a78695180d) (w 0x22f2564cac9076d 0x2dfc5f84d0d82d2 0x344606a87169a1f 0x28e262ccc5905b5)))) (q (q (q (w 0x25d251cc25705ca 0xb043654d1385b6 0x2d9e21e8b669a2b 0x273a58cc36d1631) (w 0x10ec6744d179236 0x2456163891499d3 0x329268cc1d119cd 0x32c2652c42b1a12)) (q (w 0x337268dc4290872 0x115c464899704ae 0x8fc3da866f0cea 0x244a68ec209051e) (w 0xc442fb8119026e 0x325e20d8423192e 0xb8c47289671361 0x2fc64b896788ae))) (q (q (w 0xe6c68e4c97817a 0xb1c40d890d1a3b 0xb1c1cd8c969a3f 0x2a8e1488aa2992f) (w 0x8b463e81370e26 0x1a0439986b90cd6 0x347c64b890c8e27 0x9cc40d839b113a)) (q (w 0x2064389489d8b3e 0x227468647138776 0x131244ec87910b6 0x8843574c7d8a42) (w 0x2272110c3bb122e 0x14e458f489d84a2 0x115459786a68a73 0x1ed433782c108ae)))))) (q (q (q (q (q (w 0x8241cd823f1a3a 0x66a597c28f0b3e 0x305264bc6890cd6 0x1cb466e893f0836) (w 0x2f44b38c970d72 0xe6c1478b2f017e 0x12740b4820904e6 0x92468687f91036)) (q (w 0x2276128889d10f2 0x114449f86e71105 0x40425f46e7883e 0x2cbe64b873a897f) (w 0x23e266ec52311f1 0xbc268ec4230836 0x1f7428342f1858e 0xbf40208ae88fbb))) (q (q (w 0x1c5a68fcd0b1016 0x124406a8d21870e 0x44c5b187a9032a 0x348e14c824496c7) (w 0xbc2692c0d501cd 0x161c6714d27883e 0x34a61708c7c99c7 0x18c4665cccb0551)) (q (w 0x2fc42f881e70a4a 0x1c244d18a8304ae 0x1ad434486771116 0xeec09b86b90d5e) (w 0xa3c163839b1226 0x2bee0808afa8c63 0xc0a4f6c9ed1015 0x19dc34d863d0046)))) (q (q (q (w 0x1ae435a827104d6 0x82448983bb1222 0x34ae3218ce08c7b 0x19842fa888f115a) (w 0x824489822b0592 0xfc1824d2d851e 0x4040fa82a89a5f 0x183630682a49a63)) (q (w 0x7d43ab80870141 0x35438b860d03be 0x32c0ca8225090e 0xc841958323064e) (w 0x22244e783bb0d96 0x4343d4881b1192 0xc42699c2c7109e 0x278c69ac11906ee))) (q (q (w 0x8fc12b83cb0c62 0x34cc33786970d7a 0xe6c224845708aa 0x3434104881b0b62) (w 0x21d44868775051e 0x227421e81690bca 0x14946654d37909e 0x2fc4344870903ce)) (q (w 0x238c4b7873b0e6e 0x332e2fb8635051e 0x23246998c67139d 0x19bc3998ce09a67) (w 0x332c2d28d331a73 0x17d4366847f0c86 0x18c405a81190196 0x34dc3da80bf017a))))) (q (q (q (q (w 0x82440d85b10736 0x1dd4086828f1a1a 0x5a42f28875121a 0x34ce427889d087a) (w 0x24bc60e8c7d10c9 0x7d41c1844908c2 0x5f440e875719a2 0x604033806300d2)) (q (w 0x21d43d483c91a66 0x213c3ba828f0bca 0x14f20bec90d113a 0x1a9c18783230ba6) (w 0x1be418883b704e2 0x464641819b181a 0x265c33f825707a2 0x19cc33a888f0e12))) (q (q (w 0x16c40b4839b047e 0x115c1478209113a 0x2cc464890b08aa 0x1a6429e419b9a1a) (w 0xcac19185d305fa 0xad418883b70d4e 0x2fc1e58119182a 0x115c104839b0336)) (q (w 0x343405988c908aa 0xeec68a83b88337 0xe6c464819b0d33 0x115422b889d0b62) (w 0xbf469a863c8337 0x2a0c12b83cb182a 0x19bc34b86bd047e 0xe6c22b84550336)))) (q (q (q (w 0x66e1478d0d0412 0x2fc439b870916fd 0x190c14789a319c2 0x32ec2a246a78bea) (w 0x19cc34d8709060e 0xedc19583230d4e 0x232410489b50622 0x2d42f886110232)) (q (w 0xb8c4cd86a68647 0x5a41cd832306e2 0xa3c3da80bd017e 0x169469c8d0d016a) (w 0x2d42fa8ccb0c86 0x2fc686820902d2 0xc8e14787b5017a 0x262c25a85c718b1))) (q (q (w 0xc8c69681290966 0x2f4432849b09a2 0x10f40cd87b5017e 0x206c686839b0766) (w 0x5a414785e510ea 0x213c4868775021a 0x5f644e817d10b6 0x1540348afb0ead)) (q (w 0x22b42fa8d2a8d4f 0x1ae435781370cee 0x32a4cdc3bb1226 0x1dd408282c70d4e) (w 0x5fc06546a788a2 0x216c432849b19ea 0xfe444e85ef0d4e 0x1dd408283b308da))))))) (q (q (q (q (q (q (w 0x34ba0bec17d0792 0xb9436089f70d36 0xa7c23c417f84ae 0x19ac368823f0452) (w 0x220c362888b0cee 0x9c409c46a78412 0xee209cc2290456 0x2bee46483bb19de)) (q (w 0x3382606c2cd1999 0x2ee41524c019802 0x6ec34488890a12 0x2fc439d8733030a) (w 0x268c600841d19c2 0xa3c44e85b102d2 0x17d432181190df2 0x2cc05a8cf1017e))) (q (q (w 0x10746464bb99a1a 0x265c39d83b70c9e 0x19bc33a86771192 0x1cbc542464f8736) (w 0xa3c3278bb91042 0x343467880bf0232 0x1c7e38f88828e5f 0xe1408088cf1a61)) (q (w 0xa3c1cd899a919f 0x265e67880bd017e 0xa7c32e8bfb1889 0x1c4a4cdc39b04e2) (w 0x30342b585670442 0x232434c420d841a 0x6fc0fa8ba48443 0xc1c2b1822500ba)))) (q (q (q (w 0x1cec4e78ab3084a 0x2324444869b0cfe 0x19bc339888f0cee 0x11541478311047e) (w 0x1b34380861108ae 0x8240bf81190be2 0xdb416382490ff2 0x2d421e81130922)) (q (w 0x34340b4839b0166 0x5f440d889d0b62 0x34120bfc84f0892 0x115c22a828f15f6) (w 0x9243fc82090736 0x22742d88d0d02fe 0x10e438b417f9036 0x343c4d141bf8852))) (q (q (w 0x2d8c33b870d10ea 0xbf43ba869f0d3a 0x12443fc836d017e 0x10f40898249058e) (w 0x206c0b480b3016a 0x2df2308c3cb0892 0xeec35a869b087a 0x184408982c7109e)) (q (w 0xe6c427817f0796 0x11240be889d1a1a 0x2dd4486417f88a2 0x343444186c50cee) (w 0x225c432461182fe 0x2d8c22d87170a26 0x1dd4191887519b2 0x1ea440d82490ff2))))) (q (q (q (q (w 0x227421e817f02fa 0x333a389c84f0226 0x190c27b8b450ac6 0x19dc45685f50ba2) (w 0x1ae4357813704d2 0x8241dd89131222 0x206c21e82c7051e 0x1fe405f80bd109e)) (q (w 0x34340b4839b0492 0x18440bf817d113a 0x4644db46118e26 0x1cbe163872e8e27) (w 0x233c3ab806917cd 0x2424486828f0e5e 0x11b440d83c90766 0x243416389968e5f))) (q (q (w 0x1cbc40d8d0d02d2 0x225e1448ca68e5f 0x5fe0bf872f0c21 0x3364679838d15b9) (w 0x2d8c0cd88748c23 0x1dd4224881b087a 0x5f40bf884f121a 0xa3c38f419b913a)) (q (w 0x16ac0fc472f8412 0x14343088cf30ac2 0xc8a308c7a909b6 0xc8e0cd890d1036) (w 0x24444cbc26901dd 0x12d416d82bf006a 0x126c26881291316 0xe6c1d988651a5a)))) (q (q (q (w 0x227442d881b02d2 0x21d41918d0d0412 0x43405e80bf0c22 0x2434427872f0eea) (w 0x34340bf885b0336 0x227421e889d02fa 0xc8e228819b909e 0x16741348b2f11c5)) (q (w 0xa3c1048b2711ea 0x4142368be889a3 0x1d5c03487750c23 0x2f42688875119e) (w 0x5fc42d8cf1017e 0x5a444e881b02fa 0xa3c686819b0646 0x7e44aa44d1921a))) (q (q (w 0x1ff213ec27d131e 0x143413e8aed03f2 0x1a430841f989b6 0x7e443a88cf0eae) (w 0x1ea40be817f10b6 0x10c438b828f0646 0x1dd444e84d1088a 0x65a0bec19b121a)) (q (w 0x9142c0821719ce 0x5f20bfc58f1986 0x4044e5419b84a2 0x9f617282fc83f3) (w 0x11d2191ca351685 0x1b4c3008c07136e 0x1ad446480230d36 0xe6c1dd891313da)))))) (q (q (q (q (q (w 0xdfc35380bd017e 0x13461fb88468047 0x1b2a308c24b0fe1 0xbf4353c3b706ee) (w 0x124a365c6af0d2a 0x9f457447fd87ee 0x1af436088c90d36 0x327a13ec2c70736)) (q (w 0x24445b482c9058e 0x24362248b66913b 0x235a489c12f1925 0x25824aac131058e) (w 0x19842d2888b1906 0xe6c1148911113a 0x19dc0eb89129317 0x20820ebc6b90d5e))) (q (q (w 0xedc4da8c150e66 0x327c0eb4913936e 0x19ac114822b025e 0x5e20ebc2090d72) (w 0x13dc4d4464d8c9a 0x272e20a83b50ba2 0x2ace0a882e513ed 0x13040a682e113ed)) (q (w 0x13c4fc4add8986 0xd941b4899495f7 0x257c5134b2f8a62 0x14cc0ea81d903b6) (w 0x2d9e680847496c7 0x23244db86d31865 0x25841728ae90232 0xe6c1bf8d0b04fa)))) (q (q (q (w 0x16c52c4b69858e 0x2df61c08a5e94b3 0x232e1cd88cb0771 0x2ee626984d910a5) (w 0x340a5f3c05b11e1 0x2cbc5b14be98736 0x2f8e5f18b0496c7 0x2554600c56b122d)) (q (w 0x30524aac131058e 0x247c37f4c0d855e 0x29ec4f246ff845a 0x27961638b44923f) (w 0x26c25a2c5a90b99 0x3442622c303111a 0x3166074877519b2 0x266605f81511331))) (q (q (w 0x12d263ec52511f1 0x11d2649c4b11946 0x33942634c9f8da6 0x14ac18f81969947) (w 0x16a42d5826f0a5a 0x329e28985150af2 0x174465dc515032d 0x17342bc85ab15a6)) (q (w 0x174465385cc999b 0x7ec5114ccf882a 0x263c0af817e9447 0x258e170896282ff) (w 0x3bc06a807b0e2d 0x2f1c0cb4cd181d2 0x33665258846978f 0x2cfa670c919124d))))) (q (q (q (q (w 0x2b7e26c849b15be 0x15c42b98ba114a1 0x294626c85e10a1a 0x6965cd81a50965) (w 0x33be2d484310b9d 0x231e29088c70d5d 0x33ce1cd89551771 0x24a435bc1310d6d)) (q (w 0x24a62f084f7194e 0x89c57482090fe5 0x19ac48d8c07193a 0x1c2c37786ed0d2e) (w 0xe6c09882c70952 0x15ac1134cf5800a 0x1ae44db866b162e 0x301c64e8ae90c02))) (q (q (w 0x33d438584e70d2e 0x141cd8131058e 0x9ba67ac0b3016a 0x15e42ce89cf118e) (w 0x24a42e885cb082a 0x301c4fd48c78bc2 0x22b4275869d0b3a 0x105437286ed0b9a)) (q (w 0x11441cd86b70952 0x238a275c2c70262 0x1fc435786e5915a 0x172c20a859d139e) (w 0x13ae27584f70ba2 0x33d41118271118e 0x178429a839b12aa 0x75c45548c788a2)))) (q (q (q (w 0x53c37e48ab8736 0x222c456894f0bba 0x244c35c86af0cee 0xd0c45580b50232) (w 0x173420a84311582 0xa3c42a8535194e 0xe6c22882091332 0x33c405e85e1121e)) (q (w 0x15e43168ac09157 0x214c45585cb19de 0x178446387ef121e 0x9c4275462d800a) (w 0x11441cd8cf50446 0x18b42698cf31772 0x2552275c5e10a6a 0x14a316c39b19ea))) (q (q (w 0x1ab40e886d112c6 0xdb405888ed08ea 0x26447580df00e2 0x4043a8808503f6) (w 0x263c1348451135e 0x25c2455c1050f32 0x1af436088c90d36 0xed44db82e312c2)) (q (w 0x33c405e898b0232 0xe6c22882091332 0x16042bf88aa918f 0x2ee45ca826f0192) (w 0x263c429852d118e 0x1e643f7876d051e 0x13ac134862d10aa 0x13ae00285e10736)))))))))) (q (q (q (q (w 0x253c290814d0989 0x258449385dd05c2 0x1abc33b888b115a 0x18b614784510d72) (w 0x134c3168ccf139d 0x1f5c2f0839b0fb2 0x5344f58ac89157 0x9bc2628579092e)) (q (w 0x263c622852d05c2 0x24b45ab80210266 0x134c2288cf10c5a 0x260c3e588ab0fb2) (w 0x14275877f0fae 0x13ae2f0839b0496 0x15620bfc28302fd 0x125c29584c106ae))) (q (q (w 0x1adc58b884b09ee 0xb1c09884150862 0x244e0e8895e9157 0x212c0cb836319ce) (w 0x15e42d485ab0a2a 0x22ac2e685d115c2 0x243c3ca83c90b0e 0x211c26985e10736)) (q (w 0x3362455c76b123a 0xfdc5ca859b0ae2 0x2eca494c8ab0bc2 0xfdc21e85d10aaa) (w 0x22ae2f088ab1252 0x134c4c9849719cd 0x199c42386eb0b0e 0x268c4c78227029a)))) (w 0x4c43ca87ed0412 0x24a6134870b0cde 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,8892253978219376681096),(4,6287759922768338584462920419164164),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(17,153825244086834826199631810009049766207508),(21,130868728892618215167950853),(71,67102983767833649421090950),(85,155037179535383),(86,100067639189659),(91,234198726703366148),(96,243207025671061508),(103,5132043909859618731993148339519633),(107,1126021967399051411),(109,4624946529149222983783415943594149),(110,77379554490087314904318097),(118,1004423675800445068),(120,11363649242107862130708),(140,15089819494550180372486),(141,116561924366501),(142,136903627808861),(143,139102718189781),(146,5132058759699407531524040141357188),(154,1387164214124494893),(156,762659319474213650280250245124),(163,810742502202318980),(164,125357010518181),(165,1026915284316102788),(170,1324083581899038726),(171,1324087980348203014),(178,819750800968704134),(179,131404995559591),(189,100067437764742),(190,1116985623434682453),(191,626470506219363886138018513055),(196,1769972931565568044),(202,8191345249716242997402),(203,102266259734690),(205,92915846799445),(207,1603336999258267693),(208,901327947572999531092253442116),(209,1842030525804879918),(210,71335183677961894102442152),(217,130306893258912),(218,999917878961766535),(223,1139547060267884750),(226,563003285574426679),(227,128452426897000134244352014),(235,464162762779548216780274188943100154626054),(252,1585329197751713809),(255,76472675441733133845913745),(262,144296506903552031992552388359303886700550),(270,837769598330101906),(272,69288524561551898551211666176337264660),(282,1657386792661942313),(283,11363649242107861958661),(288,11437229051169969717255),(298,3394583760616229994504),(299,1540278906819895303),(300,126035017979635242799349786),(305,14430150852),(306,1108009767241474203),(307,9224227824150620029087),(311,9187550532977523703905),(318,56992800504789462724704455184754425909),(319,103915996954786),(334,76473745654669071571648700),(342,15385134050509878386741),(346,27381235811),(347,887298196832829572),(348,896305396087570564),(349,950348591616016516),(350,124804368744580),(353,484580037223544979833145699940831188074540),(360,11953940565911115702276),(365,116561924366468),(366,125358017388676),(367,125358554259588),(371,1468220762757849094),(373,9076798001593970188423),(376,4612194980716792684626),(377,126457663250566),(389,1567320847227289693),(391,13429788191944442880044),(392,15053020595190753755202),(394,923326993851793540),(396,932334193106534532),(398,986377388634980484),(399,119860593524899),(401,75264487748623468070289505),(403,1603336998922854436),(419,180326282944580),(420,14094897806459651350560),(421,32038674249289998237229062),(423,227056735150159),(425,1153060609606778941),(426,123709823836373),(445,123314603042287727034376258),(472,981902380739747986),(479,9335065929974743187652),(491,114358941237381),(492,74357239914028594649227462),(493,122060287959238),(496,3121521),(498,1139534415213011140),(513,3726656681889508229128),(517,1135011022027194523),(521,9224385468831423414426),(530,881518489092744675091643342884),(534,139102919524565),(543,1139547609352544461),(588,27112800355),(594,169878707732528),(597,5192923331458787924176897320853715),(598,76473782512126772435656882),(605,4501514520122959978537),(606,1720443783642538039),(607,508966138031079441),(610,1071984270166769830),(612,125358822826131),(616,136904634474592),(629,5132066196709629894415838750613545),(631,1531279404348096532),(632,139104798572757),(633,123709555384530),(634,1720443783642538046),(643,13429734148748914294828),(644,13429788193594314162220),(645,13429788191944442740780),(654,8855504633851362640032),(655,1135039063399170220),(660,1648379043718479918),(665,131957436039342),(667,136904097587413),(668,114852565098909483380678705),(669,30528992813381748808515604),(695,77380587593332631719485585),(709,9445746396616225054880),(721,1711436585125773371),(727,138555311210682),(733,1711436585126035516),(734,37783433323425291303231529),(735,1711436585126035509),(760,1751936540138848260),(761,3481897),(762,1769950938648330244),(763,1787965337157812228),(764,563000536660877332),(765,1751958533056086060),(766,1823994134176776196),(767,3318039),(768,1842008532686258180),(769,15385071001765033975876),(770,176480005619772),(771,113260906021007),(772,1711436586065559605),(773,124826092160020613624643610),(774,4169450593402741030960),(775,563003285574426694),(776,16711991350),(778,3350793),(779,3318029),(781,3547409),(783,3252501),(784,2629943),(785,71637304344289428509073540),(786,122406174453919455710953476),(787,1153060608666992819),(788,3350807),(789,3186971),(790,103069486451782184451326007),(791,3350811),(792,18777394201542690339092484710178553876),(796,3318049),(797,2096693379371758614168947812032346381057256872556330557461),(798,1182075622593602188021168678975681586599706630),(799,51177306242105847302383458256748167174),(800,3350821),(802,32038674285319895036256262),(806,1589797059492610056),(807,67796935876890053435602026464333545534),(809,3547433),(810,14352044320389790793794),(811,14499618272979467206722),(812,1783483730447679532),(813,1819512527466643500),(814,1842030525603495980),(815,14794766178158820032578),(817,990912327162527903),(818,67102135280663800927486111),(821,3547445),(822,14020088513050473963612),(824,3137847),(827,3547447),(828,14942340130748496445506),(829,129661795582611912733114394),(830,80273342496875),(836,3547457),(837,3219821),(838,3252549),(840,3318087),(844,56494705102122083274512523221138948116),(845,3481929),(846,3514697),(848,26643038307),(849,138554573168781),(850,14610298737421724516418),(851,3791295482581694333130565232036894920732606530),(852,77380587521266241387331744),(853,756685010740740136),(854,1026900988382969956),(856,15384967400829044949012),(857,999887088877985934),(859,32644723786275777512120361),(861,1441184868859117585),(863,1153058410315186389),(865,2287643989510319243286),(867,954843394345042004),(868,1134987379439861884),(869,4594122309728796766225851089852234285143588930),(871,1080944183911415920),(876,3514721),(877,981902380337037398),(879,819735405523927094),(880,126453636186244),(881,1008886589873487968),(882,227057339187255),(883,4612122915425703395350),(884,3449189),(885,3481957),(889,810728206269186100),(894,56826768724532770936308109986098200580),(895,59156893428488453847937601113900220436),(900,3481969),(901,15385039458423552778281),(904,1860053722890649650),(905,2150175606465360032561456377667590),(906,51177427936563469212387987541813526534),(907,136354073264332),(908,107605761626495690752827428),(909,563012082606710825),(910,8560329705973257527462),(911,28412966877252667945926678),(913,563000534983172128),(914,4612109404625277739030),(919,3468379745757912539158),(920,77380587633869427754893516),(926,1318928),(927,77380587588826833874518229),(931,15680241429891399680048),(932,77380587588826834210062549),(941,86871217586308),(945,2695489),(946,270246217567748128),(956,125357547167876),(958,623996137076612135549507199131),(960,14496702600),(962,1711436586065731629),(964,1657393389933207569),(965,9445872495206566863053),(967,1121520016703504543),(969,1603336999258464292),(971,9224493560170953719986),(973,123708816703633),(976,8117540287060575830148),(977,1878069770868924493),(979,1121522765549723795),(981,307042076661112988414421516332),(986,3468379745758382317590),(993,1531292599561445461),(999,210022760923198),(1006,277331515939669825596911108140),(1010,1139543212245655733),(1011,120960574963781),(1018,262463237744567271133242507268),(1022,9445854485756463677600),(1023,14094443002827449352254),(1025,7047444454062500708488),(1027,262468981064678267941168398340),(1029,1477242806694608904),(1031,1950085029682249736),(1032,8302034751047790600351),(1033,8892344073304956797065),(1034,1080994217999302821),(1036,15384967400829514850324),(1038,136349240836228),(1040,210013231210558),(1046,981901280825409620),(1054,3579091732649654616072),(1061,1008926177124515936),(1067,1333121018059104264),(1072,37783433377473434231472176),(1077,13134536697925339521029),(1079,1396207697866973206),(1081,208922041360444),(1085,1139548160517644476),(1086,122058542669966),(1087,1013422079700615327),(1088,210015110283326),(1089,1540282755446382614),(1090,114860497212369227316109380),(1091,210013029818430),(1092,3416421),(1093,3383639),(1094,2810185),(1095,3383607),(1096,3416445),(1097,4612194978516762591264),(1098,37783433354953239219011661),(1099,1819512527802261548),(1100,66498963782546637118914693),(1101,4058720597062372016160),(1102,20272451143578393386443106765003440134),(1103,136348636864561),(1104,1013432525396541492),(1105,1540282755446104086),(1106,138003475005653),(1107,9445872506202152960213),(1108,105015374364819),(1109,42041886283433195922268337507542671401),(1110,3383679),(1111,4612235516961863745596),(1112,4612194985664729186352),(1113,3121473),(1114,277332120402534598015944507438),(1115,32644723813277031559643172),(1116,194072191680574),(1117,1062977070777794597),(1118,426024),(1119,16644841633),(1120,176479804309566),(1121,2548021),(1122,13135613059886018633764),(1123,17614238568164834107907678842946756649),(1124,3416405),(1125,4169401060405587648532),(1126,2892097),(1127,508960090515554321),(1128,77380587521266241924366496),(1129,210015110414430),(1130,3449173),(1131,25692699239112873404039188),(1132,76473745654667421699965096),(1133,14765711573),(1134,210015110414398),(1135,12080021544),(1136,3579091732649117876256),(1137,210014908956727),(1138,210015110283319),(1139,1108004270019068111),(1140,495447640218402848),(1141,76473745654672370307825840),(1142,104464276209806),(1143,122056462254222),(1144,1477242806694625288),(1145,3137905),(1146,9445872508951536042172),(1147,2548009),(1148,262470492037476332793191841836),(1149,8560320698774472663204),(1150,1130538760897487046),(1151,1153060609606779061),(1152,118759336509492),(1153,11275608104),(1154,14496817288),(1155,139102718173394),(1156,2031777),(1157,3416373),(1158,9445872500154570104927),(1159,1153060609002676412),(1160,25692699239116721896177684),(1161,554661822473792108906805452942),(1162,3984951637365872042066),(1163,30528992889958886600376340),(1164,3137857),(1165,3514709),(1166,1319008),(1167,9261292449083476476045),(1168,15101264008),(1169,1013428677844189343),(1170,1441214007192395808),(1171,210013029646387),(1172,344407132433973899277591702800545291345961),(1173,202317723689008),(1175,4169459608299785142320),(1176,4612194985665198800944),(1177,163282174902280),(1178,126045754128802428943106068),(1179,14094852755069543628822),(1180,1715930838434857028),(1181,120960776314949),(1182,270246217769025556),(1183,208915598639164),(1184,68010194893611054185111712),(1185,4612100382582146220070),(1186,8302007727800691777696),(1187,136903425425460),(1188,16710549556),(1189,136903425425462),(1190,210021687181367),(1191,170427993702438),(1192,163281168121894),(1193,2213857015965065461796),(1194,3726625153941189763092),(1195,30527590802285351592599560),(1196,34155880916661281571020838),(1197,2287612460464636952584),(1198,1008928926440472731),(1199,67707742001203571661725838),(1200,1540284404713799750),(1202,3449175),(1203,562997787882020919),(1204,3449161),(1205,2892105),(1206,3579091732649788833800),(1207,4501428926438655279142),(1208,462838519510479095907933468170666729873429),(1209,139102919516319),(1210,76171182117838041390874820),(1211,1661854653530537992),(1212,1715922041267961924),(1213,210564866080828),(1214,1589839396126556220),(1215,1387141674270367780),(1216,1603349094557589540),(1217,1026919676791791668),(1218,140754468692149),(1219,118209446625427),(1220,9224371956933029675167),(1222,1396149973036736550),(1223,139100905914530),(1224,120958896668705),(1225,13134536697924198768681),(1226,8191174119527472685198),(1227,120957017620541),(1228,28412966863738020437499911),(1229,263407994123709837732882790018842788530753029989056532),(1230,10920927384338698674214),(1231,1441270632175501321),(1232,1711436585461653596),(1233,170427993727014),(1234,1333157302144147464),(1235,9335160511064878760114),(1236,13134568224770857803817),(1237,70126147096801536703266948),(1238,194067963543584),(1239,3579091739246321958944),(1240,1540282755446382662),(1241,2287666510258040471572),(1242,69288159426181319487995488216899796998),(1243,123314344747336099095494722),(1244,4612235516959716245536),(1245,4612235516959112167456),(1246,4169401048307872350216),(1247,118761685950660),(1248,67),(1249,14020088513050473570349),(1250,2695465),(1251,202317723713553),(1252,1657386792527863849),(1253,59155838735741774290433435736448770069),(1254,1531279404817883156),(1255,1531279404817883218),(1256,37783433354955438108090450),(1257,3137893),(1258,1026920776303419446),(1259,15385147574503101579341),(1260,1044961022798503973),(1261,114861087508179586625601596),(1262,15385147558010427047996),(1263,1589832798251384880),(1264,34156139337732942207516704),(1265,1477236208819634246),(1266,3984951637365402255380),(1267,9445872497403912167588),(1268,10920981453922841731110),(1270,34155733455314626705260552),(1271,990895282853126277),(1272,9335097462319832473764),(1273,1531332180906229780),(1274,4169401060405587624006),(1275,26297162157928486757777430),(1276,117661570228358),(1277,115456917283212510005674028),(1278,1153060608667197628),(1279,118209647952019),(1280,118209647992979),(1281,8560320698775009263749),(1282,10920927384338228887560),(1283,1108004270019067999),(1284,117661570228391),(1285,990895282853240979),(1286,7674638263316085088398),(1287,1711436584052031539),(1288,72845455256526777146785932),(1289,1031445275444158597),(1290,963862685744357416),(1291,115460667596947),(1292,117110270582931),(1293,1477242804882251784),(1294,594278926303732231058777817224),(1295,72543814246061062355009672),(1296,1445708812874547232),(1297,72845455265533977341075592),(1298,936845489248256136),(1299,1121523316177813670),(1300,1855538577518755910),(1301,508966136084504593),(1302,7674566190327676371077),(1303,1108004270018969747),(1304,11474383776134128279590),(1305,14496825353),(1306,131957435981998),(1307,990895283725705376),(1308,3210102801381992759303),(1309,71937838568131166416920721),(1310,1855545176266244144),(1311,77380144799411771631329440),(1312,77379554463065167451390111),(1313,9445746396066469306528),(1314,210560637960240),(1315,9076870067985173766183),(1316,9076838540031285583911),(1317,1139548161390158012),(1318,107602515472476604881190948),(1319,76472675441738631538278559),(1320,76473745681695617137934504),(1321,9076843046387410083975),(1322,1873620046371766342),(1323,4612194984565083340848),(1324,1477242804748230673),(1325,77379997225458082443272352),(1326,4612194984565083078673),(1327,1477224662806372369),(1328,8191210148874247463057),(1329,3136315826187538694152),(1330,131951059410985),(1331,1153060608197435573),(1332,72846082459336082153635976),(1333,990895283188793477),(1334,1080961229026295973),(1335,1139534415280120018),(1336,9076870068535266418886),(1337,9076838540037124833391),(1338,972894631594369157),(1339,1477242804882448401),(1340,1135032458745126981),(1341,125355601207437),(1342,1153060608130326709),(1343,4612122919274463871008),(1344,436899197338763296),(1345,1396163717401862163),(1346,1531277205727518788),(1347,1117015317564457119),(1348,1720545485649223727),(1349,4259921469269469317458582917785848017274126380),(1350,1589822349669490710),(1351,74357129229051205573337254),(1352,208924121587772),(1353,1711436585461653564),(1354,8412706206641659805856),(1355,121510263562405),(1356,972895730905170079),(1357,208915598639163),(1358,68916889244796382031970464),(1359,1441212910029635616),(1360,1117014218254229710),(1361,1720550987703746607),(1362,4807505549463016331527576549130372),(1363,210013029539887),(1364,195720251220004),(1365,77380587588826833874288800),(1366,25636462686),(1367,210013029621815),(1368,7748142940296344128765738736795692),(1369,26297162090371742964039687),(1370,1603406269162233892),(1371,1153060609606778989),(1372,1477234009393643528),(1373,108312969494662),(1374,9076838520244908998831),(1375,1333088032240345093),(1376,1026940575633997924),(1377,210019539697758),(1378,118761684983879),(1379,1720442134375030846),(1381,72845418376549429549342860),(1382,2271899778577775274351287710793772),(1383,1837530228068040750),(1384,1819512527466668073),(1385,74357830281905344559374511),(1386,1531274456948449348),(1387,139104865722574),(1388,16644317329),(1389,1139540462862303419),(1390,40878588658345834222172338505426288662),(1391,75264524664630715151524052),(1393,210019539468371),(1394,7674638256168252850309),(1395,1026939476592181380),(1396,462801633332184016474644802299873380966406),(1397,8892262976071775912072),(1398,9445872508951535780027),(1399,107606942186586264648056868),(1400,1026940575633998021),(1401,8412697201091874013390),(1402,14942340134597927993410),(1403,423372453793161254),(1404,136903963369685),(1405,117661570228367),(1406,74357498236003469619675302),(1407,126035128889805808591347780),(1408,1080983771162443888),(1409,2287666511357552230422),(1410,609136625549358428175966994566),(1411,29319919527918515347783700),(1412,8523395679932774629508),(1413,990904630581133457),(1414,72845455265533977341075596),(1415,1008928926910234782),(1416,1108007568822436055),(1417,130307430326404),(1418,1477290084553752584),(1419,30528992921485734199197732),(1420,180333934338116),(1421,98967322140813),(1422,1117012568382750917),(1423,1711436586065690677),(1424,1585320401456857105),(1425,1013431974701031566),(1426,1139534415280120004),(1427,9445872513900143747292),(1428,1914091971422060592),(1429,74357424381469331744735392),(1430,1108009217821393055),(1431,8818584112558756855967),(1432,8892375604549394137252),(1433,74357424381469331744678022),(1434,940942028867029695485570416676),(1435,34156213124709237045723168),(1436,9335178527112722612397),(1437,8892375604550803300525),(1438,1062977070912282788),(1439,1121526065091354820),(1440,1108004270019092678),(1441,1121527164602982497),(1442,1153060607593504956),(1443,563003283426680870),(1444,1387141674270367764),(1445,170427993702422),(1446,1153058409979633880),(1447,233650919079944),(1448,1878051627853299780),(1449,1544788004340949014),(1450,990904628702036113),(1451,26296571794562482562048004),(1452,999917878962151559),(1453,1153045214564942040),(1454,1139548160517742780),(1455,131957436039345),(1456,945861454095721041457677320244),(1457,41377089738915545639144968063619956895),(1458,34714098371530974360876913147404806476809793323014),(1459,30528956037008634526974032),(1460,2292174759029923264003905579032597),(1461,123709823819986),(1462,76473450434700800018350225),(1463,8191286718315256610975),(1464,77380144848956864352092305),(1465,72844237712862870622011528),(1466,170427993726998),(1467,262470492037476332793527459884),(1468,118760477556869),(1469,237502900961340),(1470,1477234008655208465),(1471,1657386790648406055),(1472,1153058409308528856),(1473,1481737609557983302),(1474,2287666511357552099350),(1475,1040450275608510662),(1476,1121528813937500375),(1477,9445854497302006997205),(1478,1711436586065559597),(1479,8301967182757513920671),(1480,1950091627557437460),(1481,1441205211233591313),(1482,1153058409375654104),(1483,990910677895086213),(1484,1139547610023633106),(1485,71335183677961894102401192),(1486,118761551708365),(1487,584377824689863841435209760933),(1488,71335183677961894706446504),(1489,1013428677710028996),(1490,270246217769156630),(1491,75264192600716641195188359),(1492,9335137996365948010660),(1493,16980304085),(1494,93702007797182400056147986),(1495,72846082666534655126773920),(1496,86871083065377),(1497,1153045214430691536),(1498,120960776315027),(1499,9335115471767049961634),(1500,136905372803172),(1501,5192923331761425220963724154306774),(1502,14564368470),(1503,15385147560759206117436),(1504,8523409190731656716435),(1505,15385147558008279416877),(1506,138551150149807),(1507,619027450555921858451016532127),(1508,210014103625815),(1509,262472003526792244406432153644),(1510,238048428654640),(1511,1603411766250586148),(1512,8892344050210917433480),(1513,209461126332464),(1514,1013429776952729733),(1515,9335174030110970544343),(1516,136903760986196),(1517,9482747966750479745108),(1518,1720443784515035223),(1519,228706606628919),(1520,193520556802065),(1521,4990064567963310287404147288637574),(1522,74357498236005668575559814),(1523,12101573072442370629649),(1524,4169419077553211760725),(1525,1585320401323090000),(1526,1121528263174127700),(1527,1153060609606721597),(1528,19948973304261589440970756),(1529,2150145887743171664255145149112326),(1530,2150158272886700134584118252052486),(1531,4169459609949992108080),(1532,1657386792662081584),(1533,29319808824936074953621524),(1534,1720435537305329726),(1535,262470492037476332790507159556),(1536,30528513261094473547677716),(1537,14905446627756126642217),(1538,122113314174699270299787296),(1539,1477234009930588228),(1540,999917878962176183),(1541,1153060608667254963),(1542,32039855016569794759639046),(1543,2435204417556077133828),(1544,119687567288493311217205314),(1545,8744770122914773704864),(1546,262470492295739758674184388614),(1547,71335072983978957992132740),(1548,13134536681430517702697),(1549,1153060608667295932),(1550,117661570228361),(1551,10920927384338698674184),(1552,9076870068535266394247),(1553,67294642003055619153375597895260454950),(1554,609138438938087858917432672390),(1555,2535581007852476998544656895000622),(1556,1040435979809603750),(1557,12617996332616565317651),(1558,11437229051169969840137),(1559,3136189716049103593478),(1560,11806154924345126027285),(1561,1585329197751697495),(1562,17613609726801645310645872814238875652),(1563,2292182188181463838263381710028846),(1564,1657386792527700016),(1565,175934544527408),(1566,11363649245956354228265),(1567,126457663250575),(1568,1657386792527724585),(1569,1441214007326769193),(1571,12986944723789992796192),(1572,1153060609606910165),(1573,1328620168083259436),(1574,222108462866476),(1575,15385147574503235821645),(1576,14496702597),(1577,6247244621162532862840330308976646),(1578,118757994406023),(1579,990910679572619397),(1580,626472622171562600511921684640),(1581,119989097627488584571437060),(1582,130868507639794965915516969),(1583,119989023840511190087385094),(1584,17614319630945720442027993338986151940),(1585,32038969473756369778688004),(1586,14094852772111974023247),(1587,1567320846489067599),(1588,1531279404482338836),(1589,562164084189114598562163914559529102254086),(1590,89471357580214822426968070),(1591,103374078441400680801665031),(1592,115461750888668854173417566),(1593,13577884562641187070032),(1594,210014909087799),(1595,208915598762037),(1596,102765335950021412113514516),(1597,27716837470),(1598,2292187139941215097370564656316460),(1599,14905446623357811671084),(1600,208915598770235),(1601,262470492369558261266127536146),(1602,2150175606465360032561454028734468),(1603,1333091880732368901),(1604,1387137825308483604),(1605,10920792285145970581542),(1606,1010274528383776625181474701374),(1607,234199826416320516),(1608,1720437186371239983),(1609,626467786025566774630070681732),(1610,7305658338148032249991),(1611,71946493676245762537683182017566621702),(1612,11806186453391546572823),(1613,633901773527669415401592455280),(1614,1477228511097069575),(1615,1873550777609060432),(1616,1085497268072390852),(1617,74357793388417197140197542),(1618,8302030241950336450612),(1620,981897982156128310),(1621,8892371075658985758865),(1622,1135026966690889852),(1623,126458468614348),(1624,981897982156111924),(1625,981897982156013608),(1626,882795696649994373),(1627,114859316620739711664037924),(1628,1819512527668027438),(1629,9335137999111840972962),(1630,9445872506202152616098),(1631,13134644792563807584292),(1632,53199193144132843315757192),(1633,860288145685758111),(1634,5132058764837858679126544958619807),(1635,6936816843473529828917215964094485),(1636,999920074294026387),(1637,166076572350202506734082977583508748288004),(1638,42540427923886377474907663915743109282),(1640,74961518311344329976971423),(1641,1720442135448633391),(1642,8302039248048468779060),(1643,1000371018179327175831755505717),(1644,9335178538108509978720),(1645,9335043388883439190156),(1646,2292187139941215088357867306467372),(1647,11363478105321082462228),(1648,176477924999219),(1649,75264155684703894810968198),(1650,609139043437913678974176051366),(1652,136354543149262),(1653,77380144799410672119316625),(1654,9150598493086273863839),(1656,436896998315450390),(1659,9335119980315284979874),(1660,8191151602079091646606),(1661,76171182117838041390612644),(1662,202864056467488),(1663,9076843046387410321519),(1667,102266125434927),(1668,123709890871443),(1669,508960090045931588),(1670,1384500),(1673,623994323909329235074583462020),(1675,1932099771653857362),(1676,74357830281905344559440047),(1677,9335065932723052249140),(1678,2535563671855448907461402672087084),(1679,31060567269319490201995406807491995543555950526517),(1680,9150670551779823460556),(1681,9076622340865188479135),(1682,990912325283471500),(1683,4612194980717128228946),(1684,1044962118283944007),(1688,1441214009675595793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695335,get4 s2695335 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695335 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b440bc81131465 0x1bbc33582270416 0x13dc35b89a90616 0x166c21e85710b92) (w 0x192c09885b107ee 0x1b3405a80b30bfa 0x1c2c34b8c9d0232 0xe6c4aa8005058e)) (q (w 0x32c22d88128617 0x44c3b78495091e 0xc2c269843d07ee 0xb1c45582691252) (w 0xc2e275824b0bc2 0xfdc5dc8b9510a5 0x13ac2f0830b108a 0x134c1fb8b948617))) (q (q (w 0x1f54409c7d90d6f 0xc2e2f084eb0616 0x2dca14ec4d90539 0x26bc0808753010a) (w 0x263c0718451051e 0x10543ce87f10ede 0x92c06480c704d2 0xa742f084d90b36)) (q (w 0x236456f84d10766 0x294426c859b0a1a 0x3f2268c3b30bc2 0x134418544eb9986) (w 0x17342d48cb28617 0x273c57484150686 0x243c678862d017e 0xb1c3d987c10bc2)))) (q (q (q (w 0x134612587b10736 0x4645f8864f129d 0x28541478cf1017e 0x24440dc80b50166) (w 0xf242688269131e 0xb1c3d9877b0f82 0x92c3d8839b0412 0x1efa268c7bf09a6)) (q (w 0x178426887bb0d6e 0xd6407c44d18f5e 0x32cc297808d0ab2 0x3842228431131e) (w 0xa742cd80c70eba 0x143426c88d914a2 0xc2c3bd84d10f7a 0x2ba2070c3b30bc2))) (q (q (w 0x1a7448d8c07193a 0x301a14ec2c70736 0x27ec29386fd111a 0x158c09a84510bae) (w 0x19a437689930ad6 0x21b429a829d0e72 0x2cc05a82c71036 0x1dd2185c39b12aa)) (q (w 0x1ea466687a902fe 0x5fe2c7843d0bca 0x65c1af815f0995 0x16a42d584910e2e) (w 0x14542aa85470af2 0x1ea448785d10b9a 0x13462c7843d0bca 0x177c1e682e30a51))))) (q (q (q (q (w 0x2db462685a70892 0x26743ab81e915a2 0x191c636815700b6 0x327408c85fd0e02) (w 0x192c34b86bd0e66 0x9a44c7870b0372 0x1ea440d886d0a6a 0x2cc05a82c70262)) (q (w 0xc2c4278113087a 0x1344119839b12aa 0xc2c427811302fe 0x14a414785de82ff) (w 0x1c042b1842518ce 0x4644c989cf0d9a 0x19a464e86eb1236 0x6e434b87330cce))) (q (q (w 0x9a44c7870b044e 0x4c43d4881b0b62 0x8241cd8955058e 0x10944878c58884b) (w 0x179429a817f0ff2 0xc2c4278113087a 0x25c440c417f90ca 0x1b0434d86bd1192)) (q (w 0xb941718c848617 0xedc4b080b50166 0x1cd446489650776 0x15742908c710e66) (w 0xdc16d832f088a 0x12cc0d28283057e 0x133424d8b9b0962 0x1144286839b0766)))) (q (q (q (w 0x206c436884f10ca 0x1f843e3817f10b6 0x10f447a442581c2 0x13462f2817f10b6) (w 0x15e45cd84cd10c9 0x143421e8283164e 0x13442f2817f10b6 0x3843f087c7084a)) (q (w 0x5fe2668b3c81c3 0x464329888b18dd 0x13461478c2e884b 0x14be2e48a5b0e61) (w 0x28c04d81cd0409 0x2ab44e98aa8839b 0x1556626892e8a8f 0x53c4f488f71319))) (q (q (w 0x3264441464f851a 0x1984485888b0d02 0x17f465c822712b2 0x4c40f8839b1332) (w 0x1b0235bc64f0412 0xdec1e785231652 0xe6c08c8c2f136e 0x1b3620b84511382)) (q (w 0x1bf632586bd18dd 0x1cd4329896518dd 0x149466e47018e76 0x158c38085d7111b) (w 0x1c2c253827104d6 0x105c36686fd1112 0x7c41cd83b5083a 0x114409885470d6e)))))) (q (q (q (q (q (w 0x1b3605a80b31382 0x1c2c380c6810549 0xc4465c82cd1157 0x2cc05a81190bfa) (w 0x28c45ba48f59382 0x193c47a80bf02a2 0x33da47ac1f1051e 0x330c5e348f78b56)) (q (w 0x1722488c5cf0a32 0x1c52494c517088a 0x8244cc492d8522 0xc3c3a349598c22) (w 0x2c1c378837b0dae 0x17ec32e899b17f6 0x16c41cd8291053e 0x9ac13889c108a2))) (q (q (w 0xdee5b18b42861f 0x197429189b7160d 0xe6c138830f053e 0xa4414589c108a2) (w 0x14fc19287aa861f 0xbc25a45fb846a 0x2d0c3f847478062 0x24415449638a42)) (q (w 0x71c33f817100fe 0x268c339888f0be6 0x32e430c8525029e 0xa3c0f885fd0bee) (w 0x161c1708b0480ff 0x54442389f70936 0x1fb43dd803b017e 0x5c60058be28123)))) (q (q (q (w 0xdfc1cd82c71a3d 0x1b544b486d31192 0x17de1998730838f 0x10f40898b810a5d) (w 0xfdc5d9452f87ee 0x173447b85d08c33 0x17dc2e448f7931e 0x231c12587ee8bef)) (q (w 0x2f42918c1492e3 0x33c40118999125e 0x92c3f78209051e 0x232c1bf81f1082e) (w 0xe6c4aa885510b2 0x1d824c5c9c108a2 0xdfc0f8892f051e 0x1484063837b0ee6))) (q (q (w 0xf245c08b430496 0x262e4c5899b88a2 0x23e21a9c59d06a5 0x26be335834f1912) (w 0x183438787030516 0x173427b82691882 0x17f24e9c1f10b92 0x266465c80bd0592)) (q (w 0x8244638cf10046 0x23dc0dc824b0fe2 0x232c20a885f0f3a 0x114442989c110c6) (w 0x8e4c5839b12aa 0x18f433783431369 0x14405e89a313f2 0x130456e814d05c2))))) (q (q (q (q (w 0x2443b58b630986 0x92c06387ed0412 0x161c5c084cf0936 0x2124402839b0792) (w 0x32242fd4091908a 0x1ae435a866b0e12 0x115434c85fb83e2 0x244423463d88ae)) (q (w 0x8e1cd89550046 0x324a048c15f1a45 0x9a444e498b85b6 0x266456080bd0d52) (w 0xa3c2ce85a90f6a 0x1fbc5dd84490412 0x27045c0848f0b16 0x10f41fb824b0226))) (q (q (w 0x8c1cd89550792 0x13040b189f8913b 0x262a4f5c5330986 0x255442949f7801a) (w 0xbd41dd4a318736 0x1c2448d83cd1882 0x198433386691116 0x172413484f718a6)) (q (w 0x217c406839b19b2 0x1a242ea82a485eb 0x17ee0f886b90bf6 0xeec47189b50e65) (w 0xbd429181d70b3a 0x1ed40dc892f017a 0x184447b8209051e 0x7c44ac885f0f3a)))) (q (q (q (w 0x123c1b6844910c6 0xfdc08986191382 0xe6c4aa843d1462 0x8e011889d08da) (w 0x9a44fd83431935 0x15ac2b18227026a 0x1ce433486ed094e 0x41409882c7053a)) (q (w 0x11444cd877310b2 0xbd64e08869109a 0x30ba366c6cd17d1 0xedc4418c6b0412) (w 0x1b4417288c91116 0xe6c61989f50da6 0x327244ec4511382 0xc4408c82e51706))) (q (q (w 0xed420e84171a16 0xe6c3668855113a 0x30bc44149f59382 0x1abc464888b0dfa) (w 0x2d435b81310736 0x28a2518c0b31382 0x28a61718371069e 0x222438582691395)) (q (w 0x294612587ec9397 0x270405980b50d6e 0x27d44228a5b9092 0x115447a8a509593) (w 0x21145148ac911eb 0xbd617a89f51092 0x27e40b283631225 0x2d8c26184c100a2))))))) (q (q (q (q (q (q (w 0x266c12580c70ed6 0xf245c084cf0936 0xbd601182f50b0e 0x32e4172830b12c1) (w 0xc4433c81b90232 0x107420b88f71a16 0x22743ce8415076a 0x217c4e0839b13ea)) (q (w 0x8c17a8863108e 0x191c5bf815685eb 0x5e41e685fd05f2 0x1af438286fd13d2) (w 0x28c44e789cb0c96 0x2cc05a839b0d6e 0xb1c09881f11382 0x1d5434b8a5e8617))) (q (q (w 0x2c04134838f0e16 0x18642c58aab06da 0x16a421e8113058e 0xfdc5c0852f10b2) (w 0x4c42a3830a8a5f 0xa3c52288e28617 0x1124134830b0fde 0x2eec2478aab0b3a)) (q (w 0x7c41e4843d0226 0xfdc1258b810a5e 0x1722297c2f50046 0x13dc38885478b3a) (w 0x32e4152860d0cfe 0x82414782b50372 0x184408c85fd11ee 0x2564185879d10a6)))) (q (q (q (w 0x1864247836d0892 0x2d41cd843d0226 0x217c1fb89c10166 0xbd4297886303e2) (w 0x8dc02e40238046 0x1ae430a820d0cd6 0x7e44db8883007a 0x28a413e89ed0776)) (q (w 0x11441cd82c7038e 0x71e465841706fe 0x92c063837b0eb9 0x71c0fcc7bd1702) (w 0x1ecc3e083c90f76 0x18c43de420d8f8a 0xfdc1258b810f62 0x1f143d9820d08da))) (q (q (w 0x83601187bf0046 0xf243dd8b6903f1 0x7e63e287b30f82 0xb1c38f803d1471) (w 0xa3c2ce84491996 0x2eec24787bd0412 0x10f40898b810f62 0x7e423683f70496)) (q (w 0x1f143d9839b0792 0x8343df80b3016a 0x301c5fa40238046 0xed420e8417193a) (w 0x320c02b88f083f3 0x11d4227844b182a 0x25a436c81f9076e 0x1c14383870d1192))))) (q (q (q (q (w 0x836059837f0736 0x41413ec24b06f5 0xd2215ac84d0792 0x27ec14f8c0712d6) (w 0x158c09a82270bb6 0x19a437684a70ad6 0x4c4163829d0e72 0x218c3b982b510b2)) (q (w 0x21a440b884d08a2 0x26ba14ec0230bc6 0x1c3c381828b0522 0x11440f88bf9125e) (w 0x32e44b842b586fe 0xad429285230cf2 0x232c20e841710aa 0xbd61cd89551382))) (q (q (w 0x2fe415a8c7b0e05 0xbd215ac45103e2 0x105c15a85211686 0x18444e088cb083a) (w 0x148c33c8cb9118e 0x105c15a84e90a4a 0xad64e088cb083a 0x22b41a78bc90d31)) (q (w 0xe6c38287031192 0x15440786b885eb 0xafc09480a30776 0x2e6c0d2811100e6) (w 0x13dc3a78b3f0966 0x8d429f89c706da 0x7c42d8839b05ea 0x126c2678849100a)))) (q (q (q (w 0xb045e488f88617 0x2064456834f1912 0x1c0c14582910cd6 0x150c497870f0e0a) (w 0xc2c422434983e2 0xc2e1cd8955056a 0x2654332814313e1 0x257c06881d10632)) (q (w 0x1443ca891d11de 0x27e43b5836306be 0x148426084c300a2 0x133c24d830b06f7) (w 0xad442283c90b0e 0x211c1cd89550bc6 0x109215ac5e3056a 0xc4434f86950256))) (q (q (w 0x105c0fc85230f56 0x227411a8545083a 0x7c42d8839b041a 0x7e6366837f1382) (w 0x7e455688f31255 0x296c0fcc1f108a2 0x7e44248a2911ea 0x148c51e420d8bc6)) (q (w 0x2e6a185c371069e 0xddc27b87ab0332 0xd3e0f882350a7e 0x220c2ee82e509a1) (w 0x1c0c44588ad079a 0x27042d8839b069e 0x30521b8c1f10616 0x194c365817700ae)))))) (q (q (q (q (q (w 0x5341e686c51116 0x148426084c305c2 0x2cc2d8839b06e2 0x7c418581f91382) (w 0x269451343718936 0xf3411a82e105f2 0x1cdc32989650e12 0x7c45e4873b0e6a)) (q (w 0x133c24d837106f6 0xe6c1e488470b0e 0xdc60fc88451092 0x1a244e0839b0c75) (w 0x1c0c445870f0ca6 0xf2c5ba8a50884b 0x14be1bb82fc89a3 0x25a421282c109a2))) (q (q (w 0xd3c38787070cee 0x27042d884cf0936 0x7c418588451092 0x7e4106837108aa) (w 0x8c2f1829d056a 0x161c267849b06f6 0x7e41068845108e 0x178c1e4829d056a)) (q (w 0x240c13e420d8046 0x9f63dd83c90eba 0x1efa14ec1e71971 0x71c13ec7bd04fa) (w 0x178c3dd87b30f82 0x71e10687c50046 0x1eec0e38b6904f9 0x8343e087b30f8a)))) (q (q (q (w 0x2a2a011c0230bc6 0x310429284fd189a 0x22b438486d317f2 0x1abc35a88c90cf2) (w 0x2fa463c841d082e 0x7c418587cd0fb6 0x25220e3c37f08a2 0x2d0c2908bf7051e)) (q (w 0x11440f881c70fae 0x202a0e3c7df0fb2 0x9f6643820d938a 0x33c45ab82b58042) (w 0x7c43e682c71292 0x220c17280c0869f 0x194c4458c8712c2 0x2fdc3878703051e))) (q (q (w 0x1f5c5a1852117f2 0x11440f881c7069e 0x71e1cd87df0fb2 0x123c24983891a35) (w 0xa9413486a919aa 0x45c3e5828f0ebe 0x29643a183f70496 0x1ae435a86890d36)) (q (w 0x178c0f882c718f2 0xdc621e88f6869f 0xdee3eb83f71701 0x1f542f187df069e) (w 0xd3e01187af038e 0x1a7c6078653190d 0x3352212c2c7060e 0x178c24a87fd0872))))) (q (q (q (q (w 0x1092249c10d07ee 0x109605f80cb00aa 0xdb4212890d0f69 0xa3c3af810d0926) (w 0x1f341fb824b0f96 0x1f542f187df03e2 0x178c1a7837b038e 0x8c3d781c70faa)) (q (w 0x8e07080230fb2 0x2eda0e3c12b044d 0xd3e2c78cc3157a 0x26ca1bdc4a50459) (w 0xe6c31e442599c2 0x331c44144d18b62 0x1540bc86491116 0x150e119839b0196))) (q (q (w 0x107420b8c7d17ed 0xc2c22888cb061e 0x14fa187c26b04e2 0x21fc265852105ea) (w 0x13dc28b829902be 0x10f42d88b5d1222 0x24217ac58f0936 0x1dc60b40918b1e)) (q (w 0x3bc03dc07b035a 0xdc4306c1970b82 0xbd42be85ab0122 0x9a43d483b30212) (w 0x7c4187884f087a 0x21b440d80e110ea 0x1f1c4aa885b0936 0x1856011839b0fc2)))) (q (q (q (w 0x2be057840f0761 0x103e01186150ee9 0xddc1548a5f0205 0x1a2434d86390582) (w 0x1ae435a8cb91796 0x134434c85250baa 0x9c418585b108aa 0xe6c4aa830f04d6)) (q (w 0x16945ef44d183e2 0x75c1dd8699136a 0xa3c4cc87b5017a 0x16c420787f90412) (w 0xe6c4aa830f0616 0x38443a84d103e2 0x21b440d87e10f8e 0x75e01188650046))) (q (q (w 0x14944e9857d0121 0x105c3ba87f911ee 0x17bc1a48415083a 0x11441bf88cb118e) (w 0x1ea440d886d08da 0x21d41cd895510b6 0xb845398bc8861f 0x22b448d83cd0d32)) (q (w 0x8a433086691116 0x263c0af8091040e 0xc2c2d8839b05ea 0x8a217ac58f0936) (w 0x1a04456890b124e 0x18321a4c2a50cfe 0x16ac0488371131e 0x44c3ba82f50afa)))))))) (q (q (q (q (q (q (q (w 0x1ea440d886d0766 0x216c24d887503e2 0x213c21e839b12aa 0x1f843e381d7061e) (w 0x1a6217ac02301c2 0x16c417a84550bf6 0xe6c4aa881b10da 0xc3c43a81f10616)) (q (w 0x8c3f087c703ae 0x129411442f581c2 0x2192187c209051e 0x75c18787f905ea) (w 0x21d43e381f10fc2 0x131a0ebc0e10046 0x1dc40e816305da 0x15f4048834f13d6))) (q (q (w 0x10f43d48b5d0af2 0x14743ba80d10b1e 0x3bc1e482f589ca 0x10f4134811301d2) (w 0x1f1c43a81f9109e 0xa645b78716869f 0x1734488851708fe 0x103e21e87a90b9e)) (q (w 0xdc40cb85c100f5 0x134624d857d0122 0x1f42e0c05f1039 0x146428b8b970196) (w 0x35426885cf081e 0x3a407787a901a2 0x1dd4207c43d0226 0x163c1a7849b04ca)))) (q (q (q (w 0x9a408980e9015e 0x21d40fc884f087a 0xd3e1d983c90f8e 0x1fc268c0bf1565) (w 0x17560f8830b0736 0x17543fc834f10c9 0x206c4368223044a 0x2d407088750f8e)) (q (w 0x8c3f081d70166 0x3a417a80ee8447 0x103a17ac113087a 0xecc07482f501a6) (w 0x3f217ac113087a 0xb840ed870b14aa 0x216c26384c3058e 0xd3e3e3839b09ca))) (q (q (w 0x1d5c2fe83830aa9 0xb5c15b809f0076 0x14840ed81cf0676 0x4a409584cb096e) (w 0x11fc0658543183a 0x1c5c28b89290902 0x7c41e4845b08c2 0x44c2c7815f198a)) (q (w 0x1ea40fc884f087a 0x1dd404882190afa 0x21b440d80b50166 0x2240ed8c248257) (w 0x11240954219811a 0x33141a7821901fa 0xa0c4c78cc302be 0x1ea41e4858f05ea))))) (q (q (q (q (w 0x7e44278113087a 0x94c3e388750eea 0x1f840eb80e10446 0x163c569412b8046) (w 0xace15988068447 0x320a17ac58d15f9 0x139c613434f8562 0x11fe2738c36881f)) (q (w 0x65210cc1d30431 0xac46464195820a 0x150e55689fa8563 0x26d22aac5731989) (w 0x299c53e42af855e 0xac655682b08ae7 0x19ba2aac1270aa9 0x87c4a442218442))) (q (q (w 0xddc02c8bfe8bab 0x245c0a78c608bf7 0x158c2d3894f10d6 0x15ac616460d8ace) (w 0xc4419289e50952 0x298c17e80590c02 0x1a6c35c8677058e 0x185627786b50dd6)) (q (w 0x32ea011c24f0045 0x263c2e685d10b56 0x18e612880228c63 0x268c0a68b630985) (w 0x2eea31dc49b0b0e 0x33b231ec5a90852 0x5f40eb464788b6 0x91c0ebc63910da)))) (q (q (q (w 0x1ade0be87c68d33 0x1a6631c86990ff1 0x1b2e6618a610cc9 0x22b4375860d11c5) (w 0x27cc25846cd8cee 0x18b61cd849b0c5a 0x1ae435786cd0d69 0x18b2366c2c709de)) (q (w 0x1b3442d850d099a 0xe6c12687c710ca 0x11440eb881b10da 0x213c67880bf017a) (w 0x1702126c6990c72 0x3a45cb80cb01a2 0x75c46584150502 0x42c1d983c907f2))) (q (q (w 0x93443a88cf0eae 0x1a643ba8451051e 0x8c2126c639109e 0x15ac25381290502) (w 0x13bc35a86eb040e 0xcb428444a7858e 0x4cc01588570952 0x194c34585f500b2)) (q (w 0x70c253823c865b 0x26c42ef82e30a52 0x21b430688ad03ae 0x222c12b832d0df6) (w 0xa3c33b8a830d5e 0x1ae435a86eb0d32 0x206c163839b09de 0x8fa196c5b10c72)))))) (q (q (q (q (q (w 0x115430a83cb094e 0x206c436832d08ae 0x1ae433b8a8303ae 0x1abc4458257051e) (w 0x18e41cd84ef0d32 0xcb631c886d0d6e 0x75c19687e510b5 0xcb631c8875049a)) (q (w 0xb841e5886f0989 0x11542ec86150a42 0x95c366860d10ca 0x222c45686eb1506) (w 0x1ad43e384e50cee 0x13bc68686b90d5e 0xe6c24e82c71452 0xa3c10f881b10da))) (q (q (w 0x322c4d844a78a6a 0x194c15789650472 0x238c39d87330e6a 0x2f41cd8c0d0b4a) (w 0x8e614787b5017e 0x12b212ac05904a9 0x53426584c50aee 0xb842ce823d0a42)) (q (w 0x26c447189270bba 0x1abc33b888b115a 0xe6c11c83bb0d72 0x7c4185828f10da) (w 0x129c42d88650936 0x75c34c824d065a 0x14bc18842398c72 0x16435a86010d36)))) (q (q (q (w 0xf2c6068a630776 0xabe1cd80bd017e 0x12b212ac37704a9 0xb8429084c50ffe) (w 0x222c45683d10bb2 0x54460683bb0d5e 0x90c1038567029a 0xabc1108a83047e)) (q (w 0x16c4432823908aa 0xa3c40d886d0736 0x93423684a710b6 0x7c418581d70d32) (w 0xc0a0ebc639065a 0x1ada110c2fd0bf6 0x75e31c886d03ae 0x192211cc0d501f5))) (q (q (w 0x4c4126c64b126a 0xcb621282a6855f 0x32e2212c70b0c95 0x129e32789e90c4a) (w 0x21d2067c281019d 0x75c3f080e103f2 0x158c37240e18f8e 0xb1c4e78b170d5e)) (q (w 0x294c2a985ce83f3 0x20742bb857d0b02 0x29ec068823113ce 0x7e420a80ef01d2) (w 0x41400f81330196 0xfe44328c8f0502 0x75c1cd83b30792 0xa3c3da80bf043e))))) (q (q (q (q (w 0x91c3fc877508a2 0x216c42787c701c2 0x2d4432541f98046 0x33c1678c87082a) (w 0x233c3ab810b191e 0x216c0fc887503e2 0x2fc10f81d70736 0x1dd4228828f0f6a)) (q (w 0x1f1c07082470ff2 0x3ba067c023109e 0xb6c22281f98676 0x2194266849b0962) (w 0x41414083b30a1a 0x87c647801f0eea 0xa3c3da81d7017e 0xb3e12384510ff2))) (q (q (w 0xb3c43a81f104f9 0x33c64780290042 0x1fe414787b5017e 0x1144070821f048e) (w 0x75c01187c7109e 0x3861068178819f 0x4041c28a211a61 0x9f603280ca841b)) (q (w 0x279c2d581af01b5 0x124206dc9850ba2 0x4ac43241af8712 0x36c47f412b8046) (w 0x2d7206dc281087a 0x10f428e80ef123e 0x22fc06d85e50502 0x36e0958023019e)))) (q (q (q (w 0x28fa167ccf91329 0x6fe21c81bf0c8e 0x1254247838d0c8d 0x6fe08681bf070b) (w 0x12421fcc47f0945 0x1c5a256c1090c8e 0x145c03e84ad0712 0x279c2e880ef028a)) (q (w 0xdc414089850316 0x43409587a9087a 0x1dd406d8023019e 0x169435343718046) (w 0x22b434e85db060e 0x192c32486511192 0x2d5c0148021190e 0x12b6185839b0f6a))) (q (q (w 0x19ca03dc51900f5 0x13dc11f8c410e12 0x1d5c25b82070706 0x1c401a8b570462) (w 0x87c40d801f028a 0x844998c868a53 0x29c5ab83cb181a 0x154e06480528a5f)) (q (w 0x1b043ab869b14ed 0xb8402583d10142 0x21d408984870aa6 0xcd403e43d18bca) (w 0xf44065848d012e 0x58459181cb0a5e 0x14a440e803b0112 0xecc24d807b032e))))))) (q (q (q (q (q (q (w 0x3bc06d87a90736 0x44c07480d301a2 0x1124185843d0502 0xa3c3ba84ad08aa) (w 0x4ac10f82470ff2 0x1f1c2f2887503e2 0x75c236886d1036 0x8c06783710b62)) (q (w 0x2d32011c02310ca 0x79c32e407b8bc2 0x5f4011408983da 0xb6a011c63910da) (w 0x116c24740cf865e 0x2e7c0bf40db8852 0x9ac31f412b8936 0x32ac318417d830e))) (q (q (w 0x222437f41d78886 0x285a19ac1311216 0x242c66f43718752 0xf460bc864b055e) (w 0x2b02243c5e31715 0xfc0ab44ad8d52 0x149432289e8807f 0x9c414f8bf7055e)) (q (w 0x312a14fc1f104d6 0x27a4620803f09fa 0xa2c14885f30e12 0xa7c116837b0cce) (w 0xdfc0f8813100ae 0x7c4098845107a2 0xa7e2d48730807f 0x241a157c9df08f1)))) (q (q (q (w 0xcd442d437b8752 0xf461358ad0866b 0x3134153829d0551 0x13f604380fc853b) (w 0xd64050452988c2 0x154e04380fd0a5f 0x263a2b5c1cb032d 0x1dc68345df8122)) (q (w 0x3a40778cb901a6 0x31322fdc01f0bfa 0x183615382ab03da 0x32e230ac32f05b9) (w 0xa7614e860d030a 0x183632f86370205 0x32c2312cce5144d 0xc3a316c58b0f16))) (q (q (w 0x132a31bc27103da 0x110c39f46398a62 0x2b0c2be8c288c7f 0x1d722bec59d115a) (w 0x1c62328c2ab14ca 0x7bc0bc465f8262 0x5c00d82b68d17 0x1a6616c82d3063e)) (q (w 0x2bc400d82bb0789 0x1a9e18f80170022 0x1ade091815f0c61 0x25604a861b0db9) (w 0x178c1f88b810e91 0x1b0661881788c37 0x2dd45a98671126d 0x186a338c451051e))))) (q (q (q (q (w 0x271a30dc3f100f6 0x194c36046cd8a42 0xe841e746c18d12 0x187405c43a188aa) (w 0x30aa05cc9c10be2 0x41c0ff45f18746 0xf4c02189bc83ff 0xf3a30ec2e500ae)) (q (w 0x1b9605c80c10746 0x1b9215ac0290569 0xad4228888b0c3a 0x34a44b046ed83e2) (w 0x253c44385dd029a 0x1144447888b115a 0x29c05c46fb851e 0x19c415a80bf0dfb))) (q (q (w 0x53c4c646ff83e2 0x7c44704711852a 0x24b41a4471986fe 0xd9c246471f9912) (w 0xb645ea86a7145a 0xe9c1e382d5006a 0x123239fc3f30782 0x132c1b6869906ca)) (q (w 0x294c025830709ca 0x163c0b180cb00aa 0x1ece1f983c7057e 0xe0c290870d0469) (w 0x1ecc3ab84cb0d3a 0x32c0b1805f0096 0x15fc2c7881d0f8e 0xe9c0898b790492)))) (q (q (q (w 0xfcc1e383c10752 0x1d023d9c875086a 0x17f23dac1f103ea 0x1ecc42747e580ae) (w 0x1ffe040809a8f67 0x434065818117c9 0xf2415d81230eb6 0x24820c0c57f0aea)) (q (w 0x32a3adc3f300ce 0x1d6c0c08063123a 0x94c1f98a6f0752 0x2fc12041818f66) (w 0x6060c0884e8483 0xc7c15d82b7077d 0xe3400b80110036 0x10d424a858b085a))) (q (q (w 0x44c1dfc5e507e6 0x1c2a0c0c181085b 0x24ec385475b8fce 0x1f9e32e8ace8f67) (w 0x1f20c0c181109d 0x21ec37181b318aa 0xf1c2bd80350676 0x110c077890706f6)) (q (w 0x18ea371c3f504d2 0x242c61e8845099e 0x19fc340876b111e 0x1fb4104828f054a) (w 0x7c41e486e30496 0x1ec42682510f76 0x186c3ea891d07ea 0x28cc0bc41818302)))))) (q (q (q (q (q (w 0x604418463b8262 0x162c41648058046 0x201e13486a9087a 0x201a252c4a51879) (w 0x18f40f884a50226 0x20bc104828f104e 0x1ec4a58b810f6e 0x20141fb85e304a2)) (q (w 0xf240c087d1104a 0x82461e41818046 0x4ae266812a8c7b 0x20161cc85691499) (w 0x154c07b895d01f9 0x16541e04553810a 0x16a458045958aea 0xfcc0df8774901f))) (q (q (w 0x1cc64078730837f 0x14c40b082ed0995 0x205e2bd8a6e901f 0x2e62435c4350bee) (w 0x12ae1f884350956 0x30f2437c8891569 0x89a443c7bf17de 0x784154489d9972)) (q (w 0x2ac42d28542917f 0x19402f86f2918f 0x1a2e02d868a9197 0x65a45fc291117d) (w 0x13dc4e448e183f6 0x2e62f880b891e3 0x2ada47ac1a70409 0x22243ad865f0af6)))) (q (q (q (w 0x164165880a8cbf 0x110c28e887a8eb7 0x138a47bc1110a3b 0x4a425b84b90936) (w 0x15140bc82bf09ee 0x12e60f9805b14be 0x31ca271c0bd18b5 0xb4247fc4e709d2)) (q (w 0x9618282fd004a 0xe54199832f0961 0x1bee10486fa85a3 0x228c1d1813518c5) (w 0x82c0be43a3879e 0x130450484c282fb 0x228e52980ca879f 0x20562e788150461))) (q (q (w 0x2e82015c1330055 0x12bc11845c78b8e 0xfd427886be895f 0x16403f44f190ca) (w 0xc2c187817900ff 0x7c412680bf017a 0x4c414786710dfe 0x217c429886308a2)) (q (w 0x1efc3ec89c1108e 0x8c27888650bc2 0x9343088864849b 0x1bac4c088e2849b) (w 0x13c63308667115a 0x221c2bd85c30781 0x4c410484f709e2 0x31242bd89068b87))))) (q (q (q (q (w 0x211c42984510b86 0x17841fa87d90f7e 0x1fc412684e109be 0x93612684e10496) (w 0xfcc21a88171775 0x121c21684de89c3 0x93421a88650b2a 0x9341278864849b)) (q (w 0x16c3268478849b 0x1a9c407881c885b 0x18c44878a0b0bf6 0x15e42d48443020a) (w 0x206c1348bef0ae2 0x151a243c7a910da 0x22b427b88e30886 0x121c113866109e2))) (q (q (w 0x19c43ba80bf017a 0x121e228885b0412 0x1b4c278c66b0cbd 0x13c435e45478dba) (w 0x15f45f744f18d8a 0x1dd22a3c6d10a8e 0xe043ab81fb1476 0x18c4296854708f2)) (q (w 0x11443d484430d6e 0x1f8409884870ff2 0x75c3ba41fb90b6 0x1fe40fd81010eae) (w 0x4c412687a9090e 0x75e3e3885b0fc2 0x22b4153835311c5 0xa3c36e86d10d12)))) (q (q (q (w 0x75e2b981d683f7 0x1b440fd86ed0669 0xdfc01184790da6 0x15cc3f0844308a2) (w 0xfe376803e83f7 0x3041d143358df6 0xa9438f875b051e 0xcd433f86610d2a)) (q (w 0x2aac13484f10c3a 0x15cc3f081fb01fe 0x206c01184510886 0x21d40f8885b10da) (w 0x9340eb84e50f8e 0x7fa060c5ef109e 0xe0421641d79956 0x75a0fdc10103de))) (q (q (w 0xcd63d487750886 0x1d5a1a9c1d70ee9 0x114409881fb066a 0x93410f825310b6) (w 0x31c1e343358f8e 0xe0402d883d057e 0x2a7407f8ad90eae 0x11443e384430502)) (q (w 0x213c06083350fc2 0x134c2c386be8183 0x31e06085e1049a 0x30406383f50c7d) (w 0x129448e86e2866b 0x1f543f68209051e 0x7c4422824f0496 0x3043dd80c7109a))))))))) (q (q (q (q (q (q (q (q (w 0x21ec19c88148747 0x241c1e3857b0b06 0x10b622182810b32 0x1c0c4a487f3007d) (w 0x24bc11a82af051e 0x165c125826f0a42 0x24ba01fc37f08a2 0x9bc3f78521051e)) (q (w 0xdfc01f85970496 0x1fda01fc4510afe 0x9a4455828f0496 0x4c40fd875511ee) (w 0x8c01f88590fbe 0xafc483857b085a 0x11441fa8443078e 0x268c0b78306807f))) (q (q (w 0x301c46387f706ea 0x19bc34b87330496 0x1f7c47b82690e16 0x7a4532886910b2) (w 0x114401f81f103c2 0x241c2bd842d1382 0xfd422183c7057e 0xbf45248bf8807f)) (q (w 0x192c34b8705133a 0x119c43e442d86fe 0x1d740ec81db0a62 0x14744c7859704de) (w 0x15ec2bf83a71206 0xf2401f877b120e 0x31c1d183f5049a 0x93201fc0c1066a)))) (q (q (q (w 0x1382060c03f0c36 0x6fa063c03f0792 0x31e063803f0182 0x15d40188a530f41) (w 0x43406583c10afe 0x10d41268b250eea 0x31c2f284e50f52 0xfe01f83f30182)) (q (w 0x4dc0c4826b044d 0x4d40aa8bf10c86 0x2634541823f017e 0x31e10486770cd6) (w 0x111a0aac2c715fd 0xcc424281bf880e 0x93605180ef01ca 0xcd6434837f11fd))) (q (q (w 0xb1c29d856d122d 0x92c43643a38262 0x14ac53844078fe6 0x12160a78c34888f) (w 0x121e42885e710ed 0x22b439685390bb1 0x8a418786610cd6 0x141a187c59f0412)) (q (w 0x8040cb43298652 0x21c07c8bd104c2 0x45c1c38a230a52 0x1304028816484c3) (w 0x15dc13344e18986 0xb2446b44f18ae2 0x10a45ad42c9825e 0xa6e0ec829a8a3b))))) (q (q (q (q (w 0x14e63e880230fa5 0x14ee25981ad1735 0x151e36d80231059 0x6c18f82b707c9) (w 0xe3c5ea882d002e 0x37622e80dc87cb 0x23f22bec4590a39 0x148c2ee45958ae2)) (q (w 0x34a41e6459988a6 0x9b45e545c391a6 0x225c58145fb84ea 0x18762f785d08c37) (w 0x1b920e3c277038d 0x179c5a640b98172 0xf7a31fc3eb04ef 0x162c354857b024a))) (q (q (w 0x9a421e81131496 0x1b242f183eb0b12 0x1ab412886ab0e36 0xb1c45541258d9e) (w 0x2342326c28f03e2 0x37432686c707ca 0x255c02d801d022e 0x1b242f1857d024a)) (q (w 0x1b7c355871b03e2 0x1b3c1f5824b04a2 0x167c430401d8d5a 0x8c3f44125851e) (w 0xe0c25c43e58fd6 0x197437c850a8973 0x193626784b48a17 0xa9232fc96917cd)))) (q (q (q (w 0x15a427746a784e6 0x133c16e46b78746 0x3bc379833b14a6 0x10dc5cb83c70196) (w 0xea42bf857504d2 0xc7e215831e8dc7 0x1c6c3cc84cf19f5 0x49c090818d0b62)) (q (w 0x9c5f841218f4a 0x6ec0c6c043014e 0x2dd44bf822902d6 0x1a2433b866b054a) (w 0x8245a387cf0e76 0x9cc2cf8787051e 0x6412586de82d7 0x1e52114c015001e))) (q (q (w 0x130c51a863f02d6 0x49c091879d098e 0x1bcc11485890322 0x540078019049e) (w 0x135c09086aa82d7 0x3c00c879d09a6 0x93c3bf463f802a 0x308a0b5c16b0c7e)) (q (w 0x2cc2b184fb090a 0x3c44c984a9056a 0xb1c216890b1112 0x9ac3ca8bab0f1a) (w 0x743ce82711972 0x1274098864f094a 0x16243cf8787024e 0x93c3798209051e)))))) (q (q (q (q (q (w 0x1aac3d281f10452 0x6400a800f04a2 0x48c1918a26803b 0x3c00c86e10322) (w 0x2e043704229802a 0x1e6411487950bc6 0x5400783ef003a 0x1ec370401d8032)) (q (w 0xfbc0b587ad003a 0x7600a800f0032 0x131c261852b13f1 0x48c3ce858709a6) (w 0x543d4801d024e 0x48c00a8ce282d7 0x133c3124229824e 0x8c36380c10647))) (q (q (w 0x8a435581210f5a 0x1bcc0b5879d0b0e 0x1ea400e8791049e 0x640c881270246) (w 0x5fa007c015001e 0x10ec18f40158a1a 0x7634c82dc8033 0x16ea060c0570565)) (q (w 0xafc25083c7082a 0x48e28b84b68243 0x82405980b50011 0x49e1cf8bac8013) (w 0x3e20b5c0b318bd 0x23e1ed808f06c6 0xbca0c8c4150cd9 0x33f45fc422986ae)))) (q (q (q (w 0x107c0aa8c9e863f 0x13fc44244a986fe 0x10dc1e346258582 0xc8e2c383228c7f) (w 0x306a372c331091d 0x109c24746ed89ee 0xd5621b83548df7 0x207237fc3ed1245)) (q (w 0xaec15c83df07de 0x1634370471f801e 0x177c2e8471f8e3e 0x106c2dc45d19816) (w 0x189621186248bbf 0x131c26081d50a65 0x1dee1f383c283ab 0x23e23c3c41f08e9))) (q (q (w 0x1e362108419089e 0x14d42c384d703a9 0x3c18c82b9057a 0x6ac51b47918dc2) (w 0x12de0d984b70f2b 0x19f438d819b0d55 0x1c7c36d80230d92 0x3c18e83150632)) (q (w 0x25d233ec24f0de6 0x1b8433e8ac1099e 0x8c15b82bd0a6a 0xc5418c871f0db6) (w 0x1b2215bc00f063a 0x133c356803f0e36 0x14d4370858703aa 0x93c37982b9057a))))) (q (q (q (q (w 0x1e4435582b70d8e 0xc5418c871f0db6 0xade40e800f063a 0x196a15ec3f30c7d) (w 0x245218ccc4d1922 0xc762da85650ac6 0x242c4488a0f1879 0x18fe08086ba8acb)) (q (w 0x19f64858891196d 0x11e40de82890f19 0x6f615582a708f6 0x12ae1f884ab0e91) (w 0x1aae464888915dd 0x2fe235dc2e9088d 0xd7404c46c783e2 0x414077435d8146))) (q (q (w 0x1d262318b108db7 0x2cbc5828699183a 0x1e3624d80c514a6 0x18fa3c8c1f1063d) (w 0x1a9a3cec3811442 0xe943bd479f83e2 0xe9401b877a8f43 0x1e960c585328ef7)) (q (w 0xf7c202835f0d31 0x1eb62c683a51612 0xd961b0836507b5 0x1f3e17e8ac508e9) (w 0x1fce220842f0021 0xf662c682e907b1 0x332238ec49b0e39 0x102c077480f820a)))) (q (q (q (w 0x1164588440b81ce 0x193624d864c902b 0x32d240bc42f0781 0x72464a483d85b2) (w 0x2186040895f0aa6 0x21a645f8af50cb5 0xaf4077873f0ef1 0x1e2413487430226)) (q (w 0x1cdc44887090b6e 0x1cfe3eb84f90e66 0x238c3bcc24b0f95 0x22440c847898b3e) (w 0x167c3c487330e7e 0x2e8a0c8c4490fae 0x36c316473f85a6 0xfd42f184350926))) (q (q (w 0xe3445040db821a 0x3292249c48f092a 0x434249838d070e 0x25ec472462d87ee) (w 0x1ff421d88a08f13 0x4341fb84930c5a 0x1cfc66a848e8927 0x18b608683f7086e)) (q (w 0x295c1b684370c31 0x1f8c31687d709f2 0x124c3ef81f101b6 0x28ac3a140db917a) (w 0x32c43fe83891306 0x43421d842b19aa 0x1f4445e84930fbe 0xdb452b40db81b6))))))) (q (q (q (q (q (q (w 0x1f5c27c80db0c32 0x124c3ef88bd03e2 0xe3c1c48cb081b7 0x122c1ab83da8713) (w 0x2e043ec449388ba 0x18cc081462d87ee 0x30ec07741898312 0x1ac39d80750d12)) (q (w 0x2c2422480cb11ca 0x12dc2054887851e 0x10ec443807905ae 0x1f8c3bf88151962) (w 0x44c3d781f10936 0xc5c21d8898896f 0x2c1417484b6910f 0x161c2f387df174e))) (q (q (w 0x133c125849b04a2 0x178c1fb87d91292 0x251416d44b78c5a 0x32c5298b0513f2) (w 0x9442c385e712ea 0x44c267824b0936 0x18b42f183f70fb2 0x62c1914899896e)) (q (w 0xce44fc8b9b00a2 0x2286189849b099e 0x7544508aa5167d 0x18b42f388990626) (w 0x126c26782510b0e 0x32a25bc4b70fb2 0x126c08984b70e8e 0x12de1fb87d9099e)))) (q (q (q (w 0x19420a8a5d0e85 0x13e413480cb172e 0x7c43f18113024a 0x1f2c3ef87af0bc6) (w 0x92c13b8251172a 0x18b625b87d707ee 0x1d1e3ef85e71025 0x14e2316c62d0fb1)) (q (w 0xe244cc7d3007e 0xcfc1998495018a 0x17342e481490672 0x15ec596875e818b) (w 0x32c4062862d0b26 0x94444c84930afa 0x1f8c1fb84b70bc6 0x1d7a062c7e3087a))) (q (q (w 0x18b42cb80db81b6 0x52620a80c5096e 0x27bc0778079072d 0x49424a858b04d2) (w 0xfdc4a4859703e2 0x31431684b70fae 0x1e608985350292 0x1ba4251856913a1)) (q (w 0x1f62062c66d0e4e 0x18b403c87af09ae 0x32c41c6861880f3 0x1e603c87468293) (w 0x36a1cbc4d30fb1 0x36e23e8415096e 0x36c3f184350a71 0x10ec65840db8792))))) (q (q (q (q (w 0x101406d87d308ba 0x1f4c20187d081b7 0x1d0c22c82bd00b6 0xe341c98cb105ba) (w 0x1ebc24a858b06da 0x1f5c1fb82510bce 0x44c06d8079096e 0x1c84456894c8807)) (q (w 0x167c20187df0cda 0x100e4a484b70fae 0x34720c8c4b70321 0x494291826d04ea) (w 0x124e14781f11262 0x1f4427c859f0976 0x112420189490322 0x1f343ed84b70fae))) (q (q (w 0x100e22f875e8323 0x6463a3819111bd 0x14e42be845d0291 0x36c0c887e30bc6) (w 0x2c4c1e3414987ee 0x12dc1fb8149114e 0x1f8c2f180db00f2 0x178c25540db8322)) (q (w 0x36c0c887e30293 0x36c201853881b7 0x2d6a06dc1910fc6 0x295a0c8c0db07ee) (w 0x1f7c3eb84f903ea 0x1ff425b874306da 0x64406d84150226 0x7d4215838883eb)))) (q (q (q (w 0x64406d81130ffa 0xeb41ec41f58fc6 0x2d642cd84df0de6 0x346c29c858904a2) (w 0x12dc1fb819103ea 0x2d6a0c8c0db00f2 0xfdc0c880db086e 0x2c243ec41919026)) (q (w 0x1b8c1e041f58efe 0xdb452b84930fa2 0x13e43ed87cd091a 0x149409281130fb2) (w 0x36c4a4828f1262 0x1f5c2f187e307ee 0x1f7c45e81f1096e 0x27421c4c1910bce))) (q (q (w 0x105421b87d10736 0x1f4c2cf84f90712 0x179c3ef87e303ea 0x12dc3eb807901b6) (w 0x1e60c885e307ee 0x2fda06dc3f51701 0x252414787df03e2 0x2d0c06d85210bc2)) (q (w 0x11443d7803f0fb2 0x34343f183c90a72 0x6461c88b0c81b7 0x260c4e780c11015) (w 0x3063eb875b0fb6 0x3040facbab0fa1 0x25a45a187d709f6 0x1b5429085231192)))))) (q (q (q (q (q (w 0x11ec59b89e10da6 0x1ebc06d87d30fc6 0xe263ef837f04a2 0x232430184fb0181) (w 0x1f5c1bf87cf0da6 0xe6450340c19306 0x232436b89cf08ea 0x1f5c06086970d36)) (q (w 0x162429085231686 0x9443d780db0fa6 0x17145cb40c186fe 0x126c2678b090b8e) (w 0x260c2248b81167e 0x1b643e78475057e 0x8d4383870d12d2 0xfbc5d587d10182))) (q (q (w 0x1f8c3bf838901fe 0x7c41bf80db0fa6 0x30612887af0fbe 0xa3c2ee84710551) (w 0x1a24456824b0f96 0xdfc11a870f0e06 0x8d612887af03e2 0x278c405805705cd)) (q (w 0x238c4a4438986fe 0x1c34620847f0b4e 0xe2434a869d115a 0x10744c186570d1e) (w 0x11c45d587d1082e 0x1f4c3f187db0f9a 0xdfc12887af01b6 0x2a7c23c43d98fae)))) (q (q (q (w 0x1a7c34d86890dae 0x195c34783888807 0x1f3420b841d1306 0x100c0fa87d70fb6) (w 0x14942918b4307b2 0x1f8c06082350a42 0x7c41bf80db0fa6 0x30612887af0fbe)) (q (w 0x1f4c06083ef00f5 0x3063ec87e301b6 0x232444481a109dd 0x68603c87d481b7) (w 0xd8c61f40c18182 0x1b444568b6083eb 0x107c25484750fae 0x8d61bf80c10b3e))) (q (q (w 0x107c1c4c97d08e9 0x100e057826487b3 0x1f42249c20f0909 0x7ac2a24235846a) (w 0x128e2b4893883d7 0x1304261805102f5 0x2be057877c80a3 0x9942c284110b5d)) (q (w 0x99606980e482f7 0x12f2208c21b0161 0x1eb41e144a9915a 0x1aea255c3a50782) (w 0x143c65044b78b1a 0x137e00684aa89af 0x2c4229cc0790fc1 0x1d7a2c2c58907de))))) (q (q (q (q (w 0x1194658459388c6 0x133425b459b88c6 0x172602f87fe896f 0xbf4183804105cd) (w 0x18b608386ca8c07 0x195e229836f08e9 0x2e1a347c2b3076d 0x101400e46bb85de)) (q (w 0x239c57c87a1173a 0x1f842c4853714ea 0xfa448083e9074a 0x14de2c683dc803b) (w 0x1ffa365c1070ebd 0x10bc4c446e38096 0x1d6e2178d248e8f 0x276a3bec28f1725))) (q (q (w 0x221a3bfc8891122 0xb6a006c113001a 0x1f223d6c0350676 0x69c2b547cf84a2) (w 0x53467f425b84b6 0x3da2b5c1770a7e 0x85c06982450c0e 0x2eb4053822a842f)) (q (w 0x824339866716ea 0xadc3674245851e 0x1b3e1d589a6856f 0x51400882d70245) (w 0x1ff60f8875c8247 0x1ffe3db80230f71 0x2102409c6990961 0x1932443c8310046)))) (q (q (q (w 0x126c34c88130c46 0xcec59f4623899e 0x2a5c00a433f867e 0x2e0244cc50d1942) (w 0x15b412b48a18bce 0xa940ce85b69157 0x118c2c2419d84ea 0x14a60878528918f)) (q (w 0x2482223c4cd088d 0xe9c3a348d187e6 0x142e273850a8e8f 0xc8a3f3c4e90fcd) (w 0xb1c35543238936 0x98623082608d57 0xb2246fc8e71655 0x4043ce42c9816a))) (q (q (w 0x264e080088f3b 0x22ea25cc1690971 0xed42df867d09ee 0x22ee1398891057e) (w 0x2c6c20581ab01dd 0x1a8c0d9840a8357 0x130c0e484e091ef 0xe1c1b548fd8aba)) (q (w 0x240e00882b691ff 0x209a486c0d501a2 0x33aa488c8370046 0xdd462349138bce) (w 0x10f414080ee922b 0x4fc06788fc922f 0x5fc24d858d028a 0x2e22067c4cd1942)))))))) (q (q (q (q (q (q (w 0x1b94520413f89b2 0x117c3b746e588be 0x32bc22d876e91fb 0xfc421e858b091e) (w 0x8c41488650bc6 0xe1c0a4491f9072 0x247c241851d195e 0x21941f885e30f16)) (q (w 0x52641c80231052 0x52424a81090edd 0x21941f8843d0bc6 0x52641c80231052) (w 0xd5c37f448391fa 0x4244b9848d195e 0x14760a4843d0ede 0x147422e8459195d))) (q (q (w 0x6d4114451d8292 0x52440886ff0453 0x1474241876f0212 0x120c1f681488907) (w 0x8e608282388293 0x302241c415132d 0x116c37d451d849e 0x66e438819a8df7)) (q (w 0x21723c5c6ff0eed 0x5341708a2712ae 0x1c444d183cd1972 0x16c438888f1116) (w 0xb8450d48fd83de 0x126c45081d5090e 0x307c42e84cf1702 0x7bc47e86490d2a)))) (q (q (q (w 0x11243e7846d00b6 0xe6c3bb846107ee 0x21da450c5870a3a 0x40c21d829d1226) (w 0x1d6423688710cfe 0x22b415883cc91fb 0x219c45088fd1116 0xc8408683f7051e)) (q (w 0x1ddc22d8461195a 0x266405e86010bfa 0x207c27186350892 0xe6c28e82090592) (w 0x112428e872f0f9e 0x9a40fc82bc8563 0x7c425241f98866 0x1f3c433827710ee))) (q (q (w 0xaf2397c209051e 0x7e4397885d05a6 0xac4419824f0fc6 0x43422d8461195a) (w 0x219a0fcc3f70eee 0x32b41ab835b0982 0x15d42bf83a70b2e 0xf04246848f065e)) (q (w 0x7e40898437057a 0x294c48242b19066 0xd8c4fc48a1960a 0x2bc52988ef160a) (w 0x219c2c3849b099e 0x8cc1e481690196 0x217408687cf0766 0x7e6127877703f2))))) (q (q (q (q (w 0x26a425383270a11 0x1c2c35585f3026a 0x19bc339890b1112 0x4c4104881f10e2) (w 0x32e43974327858e 0x17f437c83270e22 0xb1c46b80b30232 0x134416481f90262)) (q (w 0xe6c12787e30412 0xac43e7881f10e2 0x130c2908c7483f3 0x7e61fb81f88563) (w 0x1b9452083571959 0x4341fb86ff118e 0x92c0fc87fa8593 0x134612587fa864f))) (q (q (w 0xb24193c3271085 0xd5c3c542c98eee 0x307c4e283008dcb 0x12c402d885d14f2) (w 0xe3c19785970eb2 0xb84656857f1826 0xfdc37f88c70f1e 0x1f3c236848703e2)) (q (w 0xb24244848106da 0x147419386e50eee 0x7e60fc8842864f 0xb7c240c5af0f2d) (w 0x3bc1a0825d015a 0x23dc03580750f36 0xf74656847d10ce 0x5a436483ad11ce)))) (q (q (q (w 0xc9c1d987cf0bce 0xb240898233043e 0x2b61fb8589102a 0x32a12ec2e910cd) (w 0x243223ec11307ee 0x194047881104ba 0x1bfc22f804b015a 0x179c1fb847d0eee)) (q (w 0x7e41648113064e 0x7e2056c51d09a2 0x92c3fd843715f2 0x3032056c0ad1066) (w 0x235a0fcc45508ae 0x354209425d9802 0xc9e344877c8593 0x21e2209c0ad10f1))) (q (q (w 0x7644af4457849e 0x344a0ecca350432 0x75458283130016 0x4140ec42198936) (w 0x133c5a1849b0432 0x161c11983b30792 0x104c428877710f2 0x2d9c68589b688fb)) (q (w 0x29e41bf88d70232 0x11441cd881f10e2 0x4c442e841310a2 0x219c29a847d10ba) (w 0x104c42884511332 0x1f8c10487c90736 0x121e3278cb888fb 0x2c244c9f91609)))))) (q (w 0x1c4c35b45af85b6 0x9c444b46e5939e 0x300c0b946f990e2 0x1be44bf86670be6) (w 0x207c43880b50bfa 0x222c22885f08df3 0x2144059822b0cc2 0x389c2090826)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(3,8892253978219376681096),(4,767548819398283230912360652806),(6,123708816736389),(7,163),(8,119860593524869),(10,1139543212379906212),(11,119860593524871),(12,123709890871459),(13,119860593524883),(14,118211795648564),(17,16979255381),(18,99143871148965503710101574),(21,1072086601907026440054445768709),(31,1139536064345866327),(40,74357719601440902302056625),(60,136904298627124),(61,1139547611097522392),(63,1260136396401866434387356802673916730325147654),(68,1842034377115516977),(71,549710667369788647087642116230),(72,1040432131183337631),(74,106690655276233193636855816),(85,155037179535383),(86,138555177050236),(87,5111776354931754323483242393755803),(91,234198726703366148),(92,103366625956796000312016900),(96,136901278269492),(98,309521886228293919864236187716),(99,71946615457366743205456400407167615016),(103,4888650045273899197649841059971253),(107,1126021967399051411),(109,8458666062552179257262442413588500),(110,77379554463065167384281233),(112,34155733378734739530481672),(118,1004423675800445068),(120,11363649242107862130708),(140,15089819494550180372486),(141,116561924366501),(142,136903627808861),(143,139102718189781),(144,940899719710024179782427050021),(145,76473007717344430653874309),(146,4612194980714644955184),(147,767606847874621819445362221106),(149,72846488535441619373424808),(154,1387164214124494893),(156,762659319474213650280250245124),(159,1121528813736173783),(163,810742502202318980),(164,16980426977),(165,1026915284316102788),(170,15385147569556373119061),(171,1324087980348203014),(178,819750800968704134),(179,131404995559591),(181,14647097636781151133702),(184,4990064567963310287404147288637573),(189,9298267022916855414939),(190,762601289780520574314646487046),(191,1085497268072390820),(192,1139537711398125655),(196,32040076255883895471611920),(198,19948973304261590716178453),(200,72845344585069535083765900),(202,999920074428244122),(203,102266259734690),(205,1135000023152123989),(206,14020966716627682312237),(207,1603336999258267693),(208,136901278040116),(209,1842030525804879918),(210,71335183677961894102442152),(213,9298149904034957664416),(215,77379554490089513927573649),(217,130306893258912),(218,999917878961766535),(222,3925366737142386083887481836387261886834769952),(223,9298167940976408625307),(226,563003285574426679),(227,11363757328498919055401),(230,594274089346039146732810502280),(234,74357793388417197140459718),(235,626470506182420855094754140305),(236,40878629240496202076125575974898368671),(245,13577312604387119833129),(250,15436669071),(252,32040039493021579400593414),(253,436900843653201937),(255,9335043388883439181969),(262,508960090381336593),(267,609128766018722270408867045520),(268,41875671934268693385341596796362080424),(270,837769598330101906),(272,446469242895869996771437017549746372493318),(273,8892375605650314944687),(276,69521425955105635625918624),(282,75263454501207980819333172),(283,11363649242107861958661),(284,122060489080991),(288,11437373169107428777991),(290,15644091022484800184356),(294,5111704550177276009942579674185864),(298,279802257308662908634049880069),(299,1540278906819895303),(300,126035017979635242799349786),(301,105016045478050),(302,30528513261094473681895444),(304,72846082598948771053314184),(305,14430150852),(306,846779545021571212),(307,9224227824150620029087),(311,9187550532977523703905),(315,1121528813870391512),(318,118757994406021),(319,103915996954786),(333,131404458836150),(334,14906410425567597207584),(335,77380587588826833874542796),(342,15385134050509878386741),(343,34156213124710336557350944),(344,945860547512266535688284880951),(345,32039670540121858879045636),(346,4169401036213244305413),(347,131951194325124),(348,896305396087570564),(349,950348591616016516),(350,15101239492),(353,484580037223544979833145699940831188074540),(356,9224385468831423414431),(359,8191174121176740126862),(360,72544109497576526230200526),(365,116561924366468),(366,125358017388676),(367,125358554259588),(371,1468220762757849094),(373,9076798001593970188423),(376,4612194980716792684626),(377,126457663250566),(378,8560329703775375245478),(389,62128246087728),(391,37783101106373986005458964),(392,15053020595190753755202),(394,923326993851793540),(396,122115601602514899060604972),(398,14020088505353087189077),(399,4169459609947844509728),(401,9187559539626887987366),(403,1950111968656695313),(404,13429734148748914237484),(406,3468267142023198539796),(410,202326246514785),(415,1121523316177870989),(419,180326282944580),(420,3468267142023198670868),(421,32038674249289998237229062),(423,32039855025580842439712786),(425,626472622171589622108276408465),(426,15101255893),(430,7637744768020833730696),(434,131406136795343),(440,117109935038611),(445,139102718173331),(450,633900262407274882162121506975),(452,37783433305411993916276796),(459,1121528814004240436),(464,188022595969046),(465,3726683702385613021204),(472,981902380739747986),(479,1139543211977121952),(487,74357719601440902302318798),(488,14905446626656480796713),(491,114358941237381),(492,37783433305411993446514748),(493,122060287959238),(496,3121521),(498,1139528367697477686),(508,59152937974807478921969945592753242158),(513,9076816015442857910427),(515,876598),(517,9298149904035226058892),(519,309519165997544756919495245870),(520,115461271535763),(521,16913277052),(530,10957820880733260390441),(534,566270737003108190863321081952349697998889),(543,1139547609352544461),(547,9076883578784258318534),(555,16912916604),(574,623976187660378834110469808183),(575,279807395833728110513388732462),(576,623997043955529875444626571442),(577,87970326224957),(578,2150098843603716459575852614696964),(579,1000289707808156016120263254057),(580,4990047236500344315688310736748678),(585,2150098842696874520912291057254404),(588,27112800355),(593,1715930838434734148),(594,30527664611779644701933609),(595,402913099930017104501879787373371544715268),(596,1860055372091023415),(597,69823915664426325121450116),(598,42540427879315699840779119747816226916),(599,8744788123567508594866),(603,1085494519158989007),(604,7464738912279247243005853398540305),(605,4501514520122959978537),(606,1720443783642538039),(607,508966138031079441),(610,1071984270166769830),(612,125358822826131),(616,138555176222774),(619,1085494519158907076),(623,69823915664426325121450131),(624,609138438975003871658447847592),(625,14647106643980540108804),(629,67102135271651103980380302),(631,1531279404348096532),(632,1112493574183149727),(633,123709555384530),(634,1720443783642538046),(638,8191286718314249969809),(643,13429734148748914294828),(644,13429788193594314162220),(645,37480722248663321169739820),(654,16711122996),(655,1135039063399170220),(660,1013423728363823249),(663,67405252188283597323616392),(665,131957436039342),(667,1040453574210543826),(668,15100969012),(669,71335183677961894102368397),(673,14093861973047596662828),(675,9335034403677772824780),(681,4543789646985258791548579065503880),(682,76472933903327293913432223),(690,126035128835757662777286697),(693,500944830533512696605728723771656488951816),(695,77380587593332631719485585),(697,140754468642997),(702,9445872500154771898583),(706,136904097620183),(709,9445746396616225054880),(713,1004423127856742452),(714,138003206561990),(716,1720437186572705854),(717,8228216242956611608628),(721,1711436585125773371),(727,334876401347877442634921380657277844242600),(733,1711436585126035516),(734,37783433323425291303231529),(735,1711436585126035509),(736,1116972981668618372),(737,7748727289708029983132690867216466),(739,636377653311096785366848798888),(740,7674566198024459092103),(744,633901773380108981307044020383),(746,16711589942),(751,14020088513048997437500),(760,1540282755446136851),(761,3481897),(762,1769950938648330244),(763,77380587633869427754893521),(764,563000536660877332),(765,309517049860838085356178350126),(766,1823994134176776196),(767,3318039),(768,1842008532686258180),(769,12102532333116357984324),(770,176480005619772),(771,113260906021007),(772,1711436586065559605),(773,124826092160020613624643610),(774,262472305868936625203332784144),(775,563003285574426694),(776,16711991350),(778,125358352932996),(779,3318029),(780,1153058408905801936),(781,1000287590490664064107285938198),(782,76473708756679523212951740),(783,3252501),(784,2629943),(785,41376907172466382389112919395623305348),(786,14021056788619625930829),(787,1153060608666992819),(788,3350807),(789,3186971),(790,8191178622027722645649),(791,3350811),(792,9445872508950931685538),(795,508936998019768340),(796,74357461319989076585472166),(797,89468480365553870728200233),(798,11363649245956488470569),(799,1441205211099373585),(800,3350821),(802,32038674285319895036256262),(803,1117016417612955807),(806,1121523316177797284),(807,4169419054460850004009),(808,96722920763017323042275360),(809,3547433),(810,14352044320389790793794),(811,193520556802127),(812,1783483730447679532),(813,1819512527466643500),(814,1842030525603495980),(815,15532667470152347230225),(817,990912327162527903),(818,67102135280663800927486111),(821,3547445),(822,14020088513050473963612),(824,436896996302168086),(827,3547447),(828,14942340130748496445506),(829,129661795582611912733114394),(830,15385147558008749203492),(836,3547457),(837,162730472669201),(838,3252549),(839,6896281736338326593711902633803780),(840,3318087),(844,1031444175731146949),(845,3481929),(846,3514697),(848,26643038307),(849,138554573168781),(850,14610298737421724516418),(851,1441220604396478512),(852,77380587521266241387331744),(853,1878056576125411364),(854,1026900988382969956),(856,15384967400829044949012),(857,999887088877985934),(859,12544240880417660805140),(861,1040450275608510599),(863,1153058410315186389),(864,130868175544350745624223752),(865,2287643989510319243286),(867,1657386792662081577),(868,1134987379439861884),(869,98966852214836),(870,202326179454993),(871,9335160511064878801074),(876,3514721),(877,120958896824460),(879,819735405523927094),(880,126453636186244),(881,62871485144765414771884167),(882,462801633332184016474644802298772996825094),(883,4612122915425703395350),(884,3449189),(885,3481957),(886,1153060607928795245),(889,810728206269186100),(892,2810062689193176684520563642304533097206661126),(893,77379554476576516424859807),(894,378315014492176388),(895,123709488152735),(896,228702579818544),(900,3481969),(901,15385039458423552778281),(904,1396146124611772457),(905,623959259710356017087489802259),(906,51177427936563469212387987541813526534),(907,136354073264332),(908,4169401061503286976544),(909,563012082606710825),(910,8560329707622524969126),(911,118207298977924),(913,563000534983172128),(914,4612109404625277739030),(920,633901773527669423099382169712),(926,1318928),(927,1031448024223228109),(931,1126021967331893407),(932,1108005919353659551),(941,986405427121217676),(945,2695489),(946,270246217567748128),(956,136901277696052),(957,1121514519010779269),(958,1441205210763829265),(959,15385147566807593812028),(960,14496702600),(962,1711436586065731629),(963,12987070831177568526416),(964,563001636642324535),(966,2743317007914340745002796029902430271750529161),(968,4169459609947844452384),(969,1603336999258464292),(970,120957890240672),(971,9224493560170953719986),(973,123708816703633),(974,436899745416683537),(975,11806479219254102499369),(976,136903627808964),(977,1878069770868924493),(978,131957436039341),(979,1121522765549723795),(981,307042076661112988414421516332),(982,14228693133),(985,1032508491654038715962998825001),(986,92368641335345),(993,1531292599561445461),(999,138555176222760),(1006,277331515939669825596911108140),(1010,14942159959821339664388),(1011,4132570614954423861292),(1017,121510330744965),(1018,262463237744567271133242507268),(1022,92369580859441),(1023,1139528367697362984),(1025,7047444454062500708488),(1026,13135072689503989293092),(1027,5192923324204827137582702210482237),(1029,1477242806694608904),(1031,122060555935891),(1033,71335183677961896652873934),(1034,1108009218089877719),(1035,120411020501202),(1036,15384967400829514850324),(1038,136349240836228),(1040,210013231210558),(1046,981901280825409620),(1054,8449568142649289932933),(1061,1008926177124515936),(1067,1333121018059104264),(1072,4543789646985221830505886540431495),(1076,53171270007003704406999210261228101664),(1077,633901773527669425848832401617),(1079,1878125846431834148),(1081,208922041360444),(1085,1139548160517644476),(1086,122058542669966),(1087,1013422079700615327),(1088,210015110283326),(1089,1540282755446382614),(1090,114860497212369227316109380),(1091,139104865665236),(1092,3416421),(1093,3383639),(1094,279808000481105357465559973932),(1095,3383607),(1096,3416445),(1097,4612194978516762591264),(1098,37783433354953239219011661),(1099,1819512527802261548),(1100,9335137995816192155860),(1101,4058720597062372016160),(1102,122112871452837652644347940),(1103,136348636864561),(1104,4990047236500344324691111944978591),(1105,74357498236005668709728391),(1106,138003475005653),(1107,9445872506202152960213),(1108,105015374364819),(1109,1540278905007923207),(1110,3383679),(1111,4612235516961863745596),(1112,4612194985664729186352),(1113,3121473),(1114,277332120402534598015944507438),(1115,32644723813277031559643172),(1116,194072191680574),(1117,1032512118910716580204273639445),(1118,426024),(1119,175925014896672),(1120,176479804309566),(1121,2548021),(1122,13135613059886018633764),(1123,136903896260767),(1124,3416405),(1125,810728207007424564),(1126,2892097),(1127,508960090515554321),(1128,15101239432),(1129,210015110414430),(1130,3449173),(1131,25692699239112873404039188),(1132,76473745654667421699965096),(1133,14765711573),(1134,210015110414398),(1135,9076834030941080535200),(1136,8892168410377017901201),(1137,210014908956727),(1138,210015110283319),(1139,1108004270019068111),(1140,495447640218402848),(1141,76473745654672370307825840),(1142,104464276209806),(1143,122056462254222),(1144,1657454962584330281),(1145,3137905),(1146,1080967826297438376),(1147,9298240007367076249760),(1148,262470492037476332793191841836),(1149,8560320698774472663204),(1151,72846562295392469364818062),(1152,118759336509492),(1153,8855419053362740609158),(1154,14496817288),(1155,139102718173394),(1156,2031777),(1157,3416373),(1159,1153060609002676412),(1160,1139536064413335652),(1162,1585320400853245984),(1163,1139534412930875532),(1164,3137857),(1165,3514709),(1166,1319008),(1170,1441214007192395808),(1175,4169459608299785142320),(1176,4612194985665198800944),(1182,270246217769025556),(1183,208915598639164),(1184,68010194893611054185111712),(1185,4612100382582146220070),(1187,136903425425460),(1188,16710549556),(1189,136903425425462),(1191,170427993702438),(1192,163281168121894),(1193,2213857015965065461796),(1195,30527590802285351592599560),(1197,2287612460464636952584),(1199,67707742001203571661725838),(1201,9187509973085032554550),(1202,3449175),(1203,562997787882020919),(1204,3449161),(1206,3579091732649788833800),(1207,4501428926438655279142),(1209,139102919516319),(1210,76171182117838041390874820),(1211,1661854653530537992),(1212,1715922041267961924),(1215,1387141674270367780),(1217,1026919676791791668),(1218,140754468692149),(1219,118209446625427),(1221,5132024103121443089840328007811204),(1222,1396149973036736550),(1223,139100905914530),(1224,120958896668705),(1225,13134536697924198768681),(1226,8191174119527472685198),(1228,28412966863738020437499911),(1230,10920927384338698674214),(1231,1441270632175501321),(1232,1711436585461653596),(1233,170427993727014),(1236,13134568224770857803817),(1237,70126147096801536703266948),(1238,194067963543584),(1240,1540282755446382662),(1241,2287666510258040471572),(1243,123314344747336099095494722),(1244,4612235516959716245536),(1245,4612235516959112167456),(1247,118761685950660),(1248,67),(1249,14020088513050473570349),(1252,1657386792527863849),(1254,1531279404817883156),(1255,1531279404817883218),(1256,37783433354955438108090450),(1258,1026920776303419446),(1259,15385147574503101579341),(1260,1044961022798503973),(1262,15385147558010427047996),(1268,10920981453922841731110),(1275,5132024103121443089840328007811219),(1276,117661570228358),(1278,1153060608667197628),(1279,118209647952019),(1280,118209647992979),(1281,8560320698775009263749),(1282,10920927384338228887560),(1285,990895282853240979),(1286,7674638263316085088398),(1288,72845455256526777146785932),(1289,1031445275444158597),(1290,963862685744357416),(1291,115460667596947),(1292,117110270582931),(1294,594278926303732231058777817224),(1295,72543814246061062355009672),(1297,72845455265533977341075592),(1298,936845489248256136),(1299,1121523316177813670),(1303,1108004270018969747),(1305,14496825353),(1306,131957435981998),(1313,9445746396066469306528),(1314,210560637960240),(1315,9076870067985173766183),(1319,76472675441738631538278559),(1320,136904230830134),(1321,9076843046387410083975),(1323,4612194984565083340848),(1330,131951059410985),(1332,72846082459336082153635976),(1333,990895283188793477),(1334,1080961229026295973),(1335,1139534415280120018),(1343,4612122919274463871008),(1344,436899197338763296),(1345,1396163717401862163),(1346,1531277205727518788),(1347,1117015317564457119),(1348,1720545485649223727),(1350,1589822349669490710),(1351,74357129229051205573337254),(1352,208924121587772),(1353,1711436585461653564),(1354,8412706206641659805856),(1356,972895730905170079),(1357,208915598639163),(1360,1117014218254229710),(1361,1720550987703746607),(1363,210013029539887),(1364,195720251220004),(1365,77380587588826833874288800),(1367,210013029621815),(1372,1477234009393643528),(1373,108312969494662),(1375,1333088032240345093),(1376,1026940575633997924),(1379,1720442134375030846),(1381,72845418376549429549342860),(1382,2271899778577775274351287710793772),(1384,1819512527466668073),(1386,1531274456948449348),(1387,139104865722574),(1389,1139540462862303419),(1393,210019539468371),(1394,7674638256168252850309),(1395,1026939476592181380),(1397,8892262976071775912072),(1398,9445872508951535780027),(1401,8412697201091874013390),(1402,14942340134597927993410),(1403,423372453793161254),(1404,136903963369685),(1405,117661570228367),(1408,1080983771162443888),(1410,609136625549358428175966994566),(1412,8523395679932774629508),(1413,990904630581133457),(1415,1008928926910234782),(1416,1108007568822436055),(1417,130307430326404),(1418,1477290084553752584),(1420,180333934338116),(1421,98967322140813),(1422,1117012568382750917),(1423,1711436586065690677),(1424,1585320401456857105),(1426,1139534415280120004),(1427,9445872513900143747292),(1428,1914091971422060592),(1431,8818584112558756855967),(1432,8892375604549394137252),(1433,74357424381469331744678022),(1434,940942028867029695485570416676),(1435,34156213124709237045723168),(1436,9335178527112722612397),(1437,8892375604550803300525),(1439,1121526065091354820),(1440,1108004270019092678),(1441,1121527164602982497),(1442,1153060607593504956),(1443,563003283426680870),(1444,1387141674270367764),(1445,170427993702422),(1447,233650919079944),(1450,990904628702036113),(1451,26296571794562482562048004),(1455,131957436039345),(1458,34714098371530974360876913147404806476809793323014),(1461,123709823819986),(1464,77380144848956864352092305),(1466,170427993726998),(1467,262470492037476332793527459884),(1469,237502900961340),(1470,1477234008655208465),(1471,1657386790648406055),(1472,1153058409308528856),(1474,2287666511357552099350),(1478,1711436586065559597),(1479,8301967182757513920671),(1480,1950091627557437460),(1482,1153058409375654104),(1483,990910677895086213),(1485,71335183677961894102401192),(1486,118761551708365),(1490,270246217769156630),(1492,9335137996365948010660),(1493,16980304085),(1494,93702007797182400056147986),(1495,72846082666534655126773920),(1496,86871083065377),(1498,120960776315027),(1499,9335115471767049961634),(1500,136905372803172),(1502,14564368470),(1503,15385147560759206117436),(1504,8523409190731656716435),(1505,15385147558008279416877),(1506,138551150149807),(1509,262472003526792244406432153644),(1510,238048428654640),(1511,1603411766250586148),(1513,209461126332464),(1515,9335174030110970544343),(1516,136903760986196),(1517,9482747966750479745108),(1518,1720443784515035223),(1520,193520556802065),(1521,4990064567963310287404147288637574),(1525,1585320401323090000),(1526,1121528263174127700),(1528,19948973304261589440970756),(1529,2150145887743171664255145149112326),(1531,4169459609949992108080),(1532,1657386792662081584),(1534,1720435537305329726),(1538,122113314174699270299787296),(1540,999917878962176183),(1541,1153060608667254963),(1542,32039855016569794759639046),(1544,119687567288493311217205314),(1545,8744770122914773704864),(1548,13134536681430517702697),(1550,117661570228361),(1551,10920927384338698674184),(1552,9076870068535266394247),(1559,3136189716049103593478),(1561,1585329197751697495),(1564,1657386792527700016),(1566,11363649245956354228265),(1568,1657386792527724585),(1569,1441214007326769193),(1575,15385147574503235821645),(1576,14496702597),(1579,990910679572619397),(1582,130868507639794965915516969),(1586,14094852772111974023247),(1588,1531279404482338836),(1591,103374078441400680801665031),(1594,210014909087799),(1595,208915598762037),(1598,2292187139941215097370564656316460),(1599,14905446623357811671084),(1600,208915598770235),(1603,1333091880732368901),(1604,1387137825308483604),(1610,7305658338148032249991),(1611,71946493676245762537683182017566621702),(1616,1085497268072390852),(1617,74357793388417197140197542),(1620,981897982156128310),(1622,1135026966690889852),(1623,126458468614348),(1624,981897982156111924),(1625,981897982156013608),(1626,882795696649994373),(1628,1819512527668027438),(1630,9445872506202152616098),(1631,13134644792563807584292),(1632,53199193144132843315757192),(1633,860288145685758111),(1640,74961518311344329976971423),(1641,1720442135448633391),(1643,1000371018179327175831755505717),(1645,9335043388883439190156),(1652,136354543149262),(1663,9076843046387410321519),(1668,123709890871443),(1670,1384500),(1675,1932099771653857362),(1676,74357830281905344559440047),(1678,2535563671855448907461402672087084),(1680,9150670551779823460556),(1683,4612194980717128228946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695335 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cbe209845110a1 0xee420b834f1361 0x1984334888b1236 0xe6c43888d70456) (w 0x1cbc104841310a2 0x14845fe434f8e26 0x22b44d882e1098a 0x134c20988511116)) (q (w 0x22723c5c72f10f2 0x21c411d878b0cc2 0x227211dc14d0412 0x8ec44186c50cd6) (w 0x53c1a780b50bfa 0x82440f887102a2 0x1f8c43387130e5e 0x89c1e881728477))) (q (q (w 0x19bc339890b0be6 0x2d437c85fd047a 0xd3c104881f10e2 0xe6c4cc87130476) (w 0x11f443b872f0412 0x16ba11dc7c90fc6 0x5fc326852b0672 0x4c442e8b430936)) (q (w 0x161c269823b0252 0x1f8c23e887710ce 0x104c42883b30792 0x115c11987c910f2) (w 0xd3e28e88788477 0x8ee43c823b09a1 0x1bac21684970f25 0xb1c09886b51192)))) (q (q (q (w 0x66e0cd823a87a3 0x8ee032805f0d91 0x2daa209c4371769 0xaa213c3a7084e) (w 0x18a45d6402b80de 0xe741cf831116ee 0x743e8406f8ada 0xa2c5e985a2873b)) (q (w 0xbec42b442d84da 0x1ba43848cbf0a8a 0x1cb439387290ca6 0x167c27c8785025a) (w 0xbee06087e0825b 0x114425d830b11f1 0x1f6c3ea84190842 0x743e9859f0f9a))) (q (q (w 0x10b409687d10a72 0x4b617d84f903e2 0x14e43ea837f14ad 0x7c417d84f9025a) (w 0x1c140aa81a0825b 0x55617d84f90a8a 0x7c40aa837f0341 0xe72096c7e1025a)) (q (w 0x108c4e84155883e 0xb8c55c41a18a06 0xb5616a83c685c7 0x161217dc20111c1) (w 0x554060439d8b26 0x32a0aac0790faa 0x1d0c3658a2f1196 0x239439d86890efa))))) (q (q (q (q (w 0x162406080790faa 0x1de42248d0d0f5e 0xe7c02b80b688fb 0x273c4e681330606) (w 0x1b5446486ab12d2 0x1f544c184770da6 0x1ebc24e815500f2 0x11f417084491a1a)) (q (w 0x39223bc01d0fa2 0x1a5c06889dd04d2 0x15403283030de6 0x1b8c17080c10f02) (w 0x1d0c1c880751306 0xe740808cb108d2 0x4b43ef847701fe 0x55403c87d5093a))) (q (q (w 0x11f41af8d0d0f5e 0x3321cec01d0fa2 0xee437880a90c56 0x2b3403785070cf6) (w 0x2e342da86570642 0x224436c859b1536 0x1ce43af86771192 0x1f2c472873b0e66)) (q (w 0x1f343ed82350496 0x5541e480790faa 0x743e8859f0892 0x1cea037c39d0182) (w 0x133c3ec40a9864e 0x1ebc3ef812d0fae 0x21a2066c3971a1a 0x23941ba850508e6)))) (q (q (q (w 0x1cac17e8a9b063a 0x246c34488ad0d36 0x273c35c86af0d6a 0x1f343ed87d71306) (w 0x1f5468687af02aa 0x26a11ac0c100f2 0x1e043a1409b8676 0x1ebc1818b7d00aa)) (q (w 0xedc35a869b05c2 0x1e43ea8d0d02aa 0x16241ee839907b6 0x55600e87d100de) (w 0x12d44d5802f1201 0x252411a8155057e 0xf6c1cc857f05c2 0x1bc686858907ba))) (q (q (w 0x7600e87d1019a 0x2c12037c0551201 0x202a066cc1d14a6 0x194c4b4817913b2) (w 0x14845fc870f0e0e 0x1f64267849b1686 0x7c403780790faa 0x1be45e812d0fae)) (q (w 0x12f2096c5ed1701 0x1cf406540a98152 0x30403c87d50152 0x252445e801d0fa6) (w 0xf0c3c68b4282ab 0x17c37983a915ce 0x1d0c2c384d300ca 0x2a43e887d90ebe)))))) (q (q (q (q (q (w 0x30403c87d5038a 0x22f4128801d0fa6 0x1f7c0aa89490496 0x7144a4401d80de) (w 0x1f4403c87d50182 0x741f787d307ea 0x1e8c3698914803b 0x1e60398a1080df)) (q (w 0x16d2060c1011641 0x5562108475064a 0x7aa093c56d024d 0xa3420741eb8a02) (w 0x94c03380ca846b 0x743f043259612 0x91438489c8803b 0x129465c85ff0262))) (q (q (w 0x20ec14781f10412 0x29c07843278c9e 0x1cec33b866b047e 0x2fe4291847f1042) (w 0x824252826b094e 0xe5e0f8864f051e 0x321c5d688c3046d 0x17cc38483970006)) (q (w 0x17fc0988801048a 0x7c410484a51972 0xc9c327883b051e 0x126c2668b3a846f) (w 0x83c1498258848b 0x22ac12042938b4e 0x32c0348252864f 0x24141fa885a872f)))) (q (q (q (w 0x65c43086ac873b 0x1e6447680d301a2 0x1fba1e1c073020e 0x10863cc8cc3097a) (w 0x11a622d84611581 0x118e23284631581 0xe7204bc09706d5 0x12c04b447780be)) (q (w 0x14c1ab80a08097 0x198a025c1cb0096 0xea43564097885e 0xfd4065805f15ce) (w 0x72e083807110b6 0x1ab223ec24b10b5 0x3dc1e180d100be 0x1d42318469020e))) (q (q (w 0x102420843c380e2 0x3d456081970d5a 0x1e6404380850102 0x1026038807500e6) (w 0x16e4441827316ad 0x1124404847d0fde 0x1cd44b288910b3e 0x23241dc83b70052)) (q (w 0x10241e184210e66 0x8c42e841f00e6 0x209c23488450736 0x1d423188370396) (w 0x86c07182668053 0x65c35685ad01ae 0x21c04280811582 0x1c403a80730f32))))) (q (q (q (q (w 0xa408380fd0052 0xa6c0e8804a81af 0x12e3cc8cc3032e 0x330c02581931329) (w 0x35407c404b8f32 0x1d4083804b1582 0x12e03980d70052 0x41c02586b30d59)) (q (w 0x2c2014c02900e2 0x65c35683af04be 0x21404080f31582 0x1c406b8029010e) (w 0xa63cc807300ea 0xd4447c8cd31599 0x20da025c8810bb2 0x1c844c388ad09ea))) (q (q (w 0x2114143893f1152 0x263c20a8d0910ba 0x21407280e704d2 0xa40838799010e) (w 0xd6456040b181a2 0x96c202809f0662 0x3e43cc80e501ce 0x34401481070162)) (q (w 0x35e22487888163 0x105406b847d0fdd 0x263c42e80fb04d2 0x41c06880f7010a) (w 0xa408380e70f32 0x34407280b101a2 0xf62058c029020e 0x167c224837f04e6)))) (q (q (q (w 0x21141c785c881af 0x1ab4014810701ae 0xd641ca40d78162 0x14d406b84690b92) (w 0x2c43568029020e 0x20dc21080f681c7 0xbec100846301a6 0x17c2e480990722)) (q (w 0x20401481070f32 0x172204cc0b10d5a 0x26442280f38726 0xa408380e310b2) (w 0x3ca04cc0b10d5a 0x2c43568029020e 0x211420f860881c7 0x30ca071c59f01c6))) (q (q (w 0x118c4228837083e 0x38c42c80d708d2 0x1ccc39c88910db2 0x72465e40998132) (w 0xf541f780530bde 0x7244c785ce81af 0x214a029c0530b2a 0x287c06b805305de)) (q (w 0x1194040879900be 0x1ab42318535088a 0x118c199845f0162 0x26442e8023106e) (w 0x1ab408380290b92 0x144c1a040538162 0xb7c02988590722 0x8c41b8463088a))))))) (q (q (q (q (q (q (w 0xecc014809910ba 0x26608385c880a7 0x124a06bc43305a9 0x66c41940e38422) (w 0x167c45740f39086 0x72e2a681a48393 0x2632108c45b0591 0x3da10dc153052a)) (q (w 0x77212fc0fb06ce 0x1fb2041c15d0106 0xfd41f2415d87ee 0x1cf43ad881283bb) (w 0x1a2420f863f1296 0x1d8439d87330cfa 0x14ec2598bdd0252 0x9cc09685490a56))) (q (q (w 0x126c3f6826f0a42 0x9443d88b81099e 0x4b63fd801d0fd6 0x10dc47b81ab0965) (w 0x28d410c42678226 0x133c24d858709c2 0x3aa14acb810bce 0xcf4609846b015e)) (q (w 0x1a8c28f8313062e 0xa540c58bc51736 0x4b42f3811304ce 0x2e04267849b0b0e) (w 0x12aa057c5d504a2 0x1dec50140eb8f06 0x3ae267849b01d6 0x179c2a4826f0fd9)))) (q (q (q (w 0x1382096c4cf0936 0x4b428f818b0a66 0x2e0432684b30672 0x133c0058b0505d2) (w 0x2bc12885870936 0x2e6c096832284cf 0x2e0413381450286 0x133c0058b0502ce)) (q (w 0x59e12885870936 0x7cc02d89770a7d 0x73c0ed809d0e8a 0xbc094852102ce) (w 0x1ec43fb84f70066 0x2e04096851f0666 0x133c12881431736 0x27613381450936))) (q (q (w 0x2f140f889911375 0xcf404e84e10b3e 0x13dc09687f70a3e 0x50c019801d1736) (w 0x126c2c38267028a 0x9443d88b81099e 0x22cc58f40338ff6 0x2f043b0409d8d4e)) (q (w 0x130c3f681610dbe 0x126c2c3826f09c2 0xcc12880af099e 0x44c68488f6825b) (w 0x28d436f818b1736 0x8642f682e905de 0x2e04267849b0b0e 0x2bc075812d0066))))) (q (q (q (q (w 0x50e29a824f04a2 0x4ac3b080ed1611 0xb6c19b8949043e 0x1fdc2a484b10f5a) (w 0x3ac019812d0286 0x1e0c267849b015e 0x1b6a019c2511702 0xd94654833f088a)) (q (w 0x252410f88c70b8e 0x126c13783b307ca 0x178c3f682510ec2 0x2be26780331702) (w 0xabc07f81d91141 0x126c137858706fe 0x9443d881f10ec2 0x11442f087f712c6))) (q (q (w 0x2bc3f480eb0fd6 0xcc5c085e30fda 0x2be1fa8033899e 0x3ae299818b1735) (w 0xcc05783ef07c9 0x146028855e815f 0xb6c25981451735 0x27e418989750a3e)) (q (w 0x130c260818b02c2 0xca076c49b09c2 0x41c0d5412b82ba 0x1d8425984150e8a) (w 0x9cc2a485b90c7e 0x9443d8846d0bda 0x224439d86890b3e 0x9bc2908bdd0e66)))) (q (q (q (w 0x1fec00e84cf0936 0x1fa2096c12b015e 0x9cc35f85b9083e 0x2f743998891025a) (w 0x126c13785210b0e 0x167c095801d099e 0x1faa057c0af0ff6 0xcc057812b87de)) (q (w 0xd6c1ca4033849e 0xce1258032815f 0x4b62f183eb0af9 0x21420a1c2d70021) (w 0xe6c178415d815a 0x2bd414e4167883e 0x1c6c01f87fa83b7 0x1fbc12887b10fee))) (q (q (w 0x2eac3fd41f38066 0xcc3f787b10e36 0x1fdc4a481f30fd6 0xe3c24a41f384a2) (w 0x45c06e8ca90872 0x26a413486ec81bb 0x5e432588890e16 0x4b406e874500b6)) (q (w 0x1a7a06ec13107de 0x16c0808b7d0d82 0x32c02a80e0822f 0x45c3a282198222) (w 0x3743f683d10d6e 0x1fa42c3859713aa 0x7c409883ef03e6 0x1ec43fb871b0ff6)))))) (q (q (q (q (q (w 0xcc3f7894904a2 0x1fa44ea821881bb 0x1ec40f887ef0262 0xfbc5ca85e30fda) (w 0x25243d8871b0ff6 0x38210cc0330fde 0x8643a289d500b6 0x3745ca85e30fda)) (q (w 0x4c438d81f10ff6 0x9443d883ef1292 0x1fa401987ef0fee 0x252206ec7eb03e6) (w 0x374011819b0e36 0xcc3f781f30fd2 0x37612887b10fee 0x15920f9c2750cb9))) (q (q (w 0x19a210cc7b3082a 0x107c46242679a2e 0x19a448d86670dd6 0xba423283e2852b) (w 0x349c16384a2855f 0xb2627c841f063a 0x82c135828b0949 0xe8c2b4825c85bf)) (q (w 0x22244488b3484bb 0x92c06e42f189f2 0x10ec215801081bb 0x3741fb8276863b) (w 0xa54113432394a2 0x93c00e813104e6 0x72198c7ef0ada 0xd961398341849e)))) (q (q (q (w 0xedc48d872b0b72 0xc8c20f859f0662 0xcc3f787e9058e 0x5340f4899c8663) (w 0x1ccc63285c30a86 0x9cc10c864b0d7a 0x14d42cf845107ea 0x1fbc19180dd09a6)) (q (w 0x2bca10cc3310066 0xe943b088c711ce 0x161c10c87eb07ce 0x8664a483310066) (w 0x1bac39688731009 0x9cc61e86670cd6 0x8642b689490262 0xce01987ef0662))) (q (q (w 0xce01982510f61 0x37403d83c903b9 0x1ec09580330ff6 0xce06e80330ff6) (w 0x376163813104b9 0x20b2019c24b0065 0xf02095c431088a 0xba426241dd8fe6)) (q (w 0x31bc05c42198a56 0x30f411682cb0ada 0x194c335870b12ca 0x4c439d87330e6a) (w 0x9760df80e48173 0xc8e2bf8a530575 0x32c13e805f0575 0xe8e44b8b848663))))) (q (q (q (q (w 0xb520eec1dd15cd 0xf4a16ac0110fe6 0xe221d7c0bf05ca 0x31a1c4c4190b42) (w 0xac21dcc2a50376 0x250c390814d115a 0x1054158c59f127e 0x2602180088787)) (q (w 0x19ac5ba89a30456 0xf46104828f0cee 0x223209cc4ef0271 0xf4439d43d384e2) (w 0x19dc0048b7487ab 0xa3c5a3893f0e5a 0x2411e43e584e6 0xbd2004c209047e))) (q (q (w 0x177217ac9a3029a 0xf9e584844907aa 0x1411f80e30485 0x148c1fc40e38466) (w 0x2abc2b185a50a4a 0x8cc00288e30bba 0x1a04444867f115a 0x1016147803287f3)) (q (w 0x1026011803f0ecd 0x20d401f80231049 0x176429080ec8823 0x2e0445686bf07de) (w 0x310c422867f099e 0x7c42f68365024a 0x101411985870a6a 0x16c401982510f76)))) (q (q (q (w 0x82462e40ed8b3e 0x78425285068833 0x19e445a86f7030a 0x17641fe832b06a2) (w 0x24fc195c5b711ca 0x82420c872d0e76 0x8cc002824f003a 0x9443dd8849080a)) (q (w 0xd94076859f0066 0x93c0c0883481db 0x32a1b2c07b07de 0x282c483801f0646) (w 0x268c242876b0886 0x93c00e826b04e2 0x8c541882507ea 0x212411980050b0e))) (q (q (w 0x15aa191c2690066 0x5b424d84b309ee 0x3c411588450252 0x19645d5882502d6) (w 0x2dd44d187110086 0x74104826b04e2 0x161c1918835049e 0x19dc4248233000a)) (q (w 0x1cdc384866b0ca6 0x1a240f882a901fe 0xd020b6c0330e76 0xaa407f83ef0c76) (w 0x2114208822b83e2 0x1a24329816d099e 0xfa0b6c7bb0e76 0x247419143fd899e)))))))) (q (q (q (q (q (q (q (w 0xd4198807c8647 0xaa407f80ef0366 0xce4191888f0cfe 0x241c1e3857b10f6) (w 0xfd41fe8443176a 0x9a43dd8023104a 0x307c59f884480fb 0x32c2e2805b0062)) (q (w 0xc8e13e8b970e9e 0xb0401d82e70601 0x21343a7837d00d6 0x2c54517406b80aa) (w 0x17c38f82c106ee 0x21342c3805500d6 0x23e4065883507de 0x169429285230d22))) (q (q (w 0x11242ed85dd0632 0x2eac41283231612 0x2e5400e826b04e2 0x21241198005049e) (w 0x20d41f7816d04d2 0x19cc34d85f300fa 0x223c33f82a901fe 0x1eec1b2884d03e2)) (q (w 0x11fc61c406b8066 0x1494291819f11f2 0x176c2ee85630b4a 0xc061198005155e) (w 0x212c2e6833d0b95 0xf74174857b0b2e 0xfbc2c38b1107b6 0x211418084490633)))) (q (q (q (w 0x2224384806b099e 0xcc424866f0ce6 0x1f441a816d04d2 0x1eec1b2884d03e2) (w 0x3c40a88bf280d7 0x9ac138899d0c9e 0x7c411980050412 0xc6613483188603)) (q (w 0x8aa0cfc19f0585 0x67c37786890ca6 0x1694292852308fe 0x2abc2ed85dd0ac6) (w 0x133c42283190892 0xcc4248233000a 0x1a044cf8178833f 0x3c4333890b0be6))) (q (q (w 0xd9442681f10262 0xfbc127801d0412 0x4458440f18066 0x2e6c22485171622) (w 0xba4290818b0bba 0x126c51384c31946 0x20940b580f1108a 0x19640a681511756)) (q (w 0x9ac13889a30e22 0x1ac0cf824f003a 0x5b403e883507de 0x212411980050b0e) (w 0xd9442681f10066 0x145c59f406b8f76 0x2c4458481431096 0x93c00e82f505d2))))) (q (q (q (q (w 0x133c019858707de 0x53467f85dc80fb 0x5b6127818081e3 0x7422480f11345) (w 0x5b441a824f00fa 0x223c2c3849b099e 0x7c4152867f115a 0x1eec0358365109a)) (q (w 0x18f41a0407d8066 0x1a04485807d108a 0x7c4019806b054a 0x5743dd8365109a) (w 0x1014007825101da 0x10e42fb848a80d7 0xf74174857b0022 0x1aa203ecb0907b6))) (q (q (w 0x2992076c2690226 0x3b424a84a5071e 0x162c39840ed8872 0x20fc22e807c81e3) (w 0x10d4580882f0046 0x82407680f10852 0x1f63e2811310b2 0x3b621a886b0929)) (q (w 0xfe413487b50549 0x32cc22486a9071e 0x10f430c858b091e 0x1edc3ff82c7025a) (w 0x3c62f183f70f7a 0x106413483010959 0x238c39d86530cd6 0x24bc2ce85a909d2)))) (q (q (q (w 0x1254224836d0bee 0x10f40f8858b091e 0x1aa421e829e825b 0x209c2528269100e) (w 0x3b407881f1025a 0x2e0403d807d0226 0x161c2f1851d0412 0x1f601983f70b62)) (q (w 0x1cec49f8a910655 0x142cf84190e5a 0x3b613982090466 0x1f9c45a84010c15) (w 0x3b401940f186a2 0x1014035807d02ba 0x1f12096c251001e 0x1ac1fb812d04ee))) (q (q (w 0x2d92096c34104a2 0x31d44d1852302a2 0x139c447890b11ca 0x1a04396873b014e) (w 0x10645d2809d0cfe 0x8cc00281f10f3e 0x9cc18782090b3e 0x12cc08981aa813b)) (q (w 0x10543de849b099e 0x2c7c2dc8a9309ee 0x93c00e82730b3e 0x334c0c640a782ba) (w 0x22b45ba89a3044e 0x1cb439086770cd6 0x9cc187809d014e 0x167c127801d0412)))))) (q (q (q (q (q (w 0x4b40198233000a 0x1014035807d02ba 0x312035c251001e 0x1f62cf82c709f2) (w 0x734051851b0349 0x14ac0668904814f 0xcc119858704de 0x316269806b04a2)) (q (w 0x205a096c0111315 0x4841784151874e 0x48644884f90efe 0x126c0b6cbe31685) (w 0x94401982330b0e 0x209a0bcc4d300d6 0xcc0bc818d838a 0xada0bcc09900d6))) (q (q (w 0xcdc0df40b18162 0x29b407780e50072 0xf5c051808511ea 0x26408580b100ca) (w 0x5b201cc5b108da 0x8cc2c3849b099e 0x5b603582510066 0x1ac12881790072)) (q (w 0x21c16a40398132 0x5e6058815107ae 0x740cfc28f01d9 0x5e429a81a5849e) (w 0x16c412880330f7a 0x26401c816d07ea 0x81412781ca8073 0x20405081cf0352)))) (q (q (q (w 0x133c5a18be314a6 0xcc11985870936 0xa4085806b04a2 0x15242f640298072) (w 0x193425982db0d7e 0x133c24d846d0b0e 0x198201cc06b1686 0x82413982270952)) (q (w 0x1ac0198141003a 0x93c0a3416d8252 0x94401c816d02f3 0x9440bc416d8b62) (w 0x204c1d8848082f3 0x63c28d8141043a 0x126c019823302f2 0xc5c1898013099e))) (q (q (w 0x50447d864c8283 0x8cc2c38be302da 0x126c2d882510066 0x5060358b43099e) (w 0x126c2678b4302e2 0x94401982330b0e 0xa3c106417180d6 0x1ef4054875082f3)) (q (w 0x944019802902e2 0x2a43de402980d6 0x5c6035803304a2 0x11dc1ce80650161) (w 0x6340b887510a6a 0x1ef40d2806b0066 0x2c62d882510066 0x2cfc25980370281))))) (q (q (q (q (w 0x2d0c267849b0a96 0x2d0c1ad82d100d6 0xa4058849b099e 0x1942014c06b08da) (w 0x4a44bf40b18d12 0x13dc34084b31216 0x1ed41bf85410556 0x2ec4058870f0ee6)) (q (w 0x2c408880a68163 0x944019801d04e6 0xb4419f8b430a42 0x133c035846d0626) (w 0x294c0b6824f0936 0x8cc2c38be30016 0x133c24d82510066 0x1d72053c06b1686))) (q (q (w 0xa3c127801d01da 0x94401980a70a6a 0xa6014876d0b62 0x193401c82d10135) (w 0x1d340948b2f0102 0x249431f897f01fe 0x294c38786890cd6 0x161c5f18bf90016)) (q (w 0xcc2d8846d0466 0x2d0c29084cf0936 0x74139806b106e 0x1ee441f81f1049e) (w 0xa43b482510052 0xcc29a819e8137 0x93c00e809b0b62 0xa612880290f72)))) (q (q (q (w 0x9443dc85b101d9 0x10141a080330a6a 0x20fc38d83408137 0xa412887b90136) (w 0x26c0b3806a8137 0x32041a540a78052 0x8fc11e872d017e 0x79c0de82a1018e)) (q (w 0x1b4c382854503da 0xdfc09086810cde 0x1f0405387b707ea 0x8cc00284f90e36) (w 0x26c014806b04a2 0x7413980330412 0x1a241dc40a7849e 0x2d1c076873b0f82))) (q (q (w 0x16c41198005097a 0x1ac128803304e6 0x1014053809b0052 0x13e43de40298682) (w 0x7245c0809d0137 0x2c2422485ed051e 0x944007806b08da 0xfbc13985b10066)) (q (w 0x3fc13e40a78052 0x1932058c02907de 0x1d440658031005e 0x29c05887410e36) (w 0x3fc014825107de 0x93c00e806b0202 0xbc0d287c4805f 0xbe2d882510066))))))) (q (q (q (q (q (q (w 0x74018c5b1033d 0x29e12887c50066 0x2e0404e809b1371 0x9cc2f6828f0b3e) (w 0x11b4127801d014e 0x1ac2d8803304a2 0xbe017802907de 0x261c07385810785)) (q (w 0x26404f831501ea 0x9f41c880751612 0x8641f788c71966 0x3b40a6875d0e82) (w 0x16c40078587168e 0x82426985350052 0x77c153810101fe 0x74139806b054a))) (q (q (w 0x9440178405049e 0x70c078409b8066 0x22042ec81350642 0x231c456890b1966) (w 0x1d7433f86810432 0x3b404d814d0f82 0x824139859f168e 0x8cc002824f003a)) (q (w 0x1ac2d8803304a2 0x101426985350052 0x204c3db409b805e 0x231c1588549083e) (w 0x86424d8b431702 0x3b40a687bd0eba 0x741048273168e 0x9442c383ef049e)))) (q (q (q (w 0xa403585b10066 0xbc20284d30a6a 0xfc41340298136 0x289c597876c805f) (w 0x17642b3823d029a 0x1c0c07f8677115a 0x8cc5fc87910e1e 0x1ac0f88361051e)) (q (w 0x2a6204dc5210066 0x23a450a809d87de 0x2cbc07f810b0f6a 0x8cc290806b051e) (w 0x1d7412883610066 0x299204dc2510136 0x20fa04fc1df144a 0x3fc4748451013a))) (q (q (w 0x12404f8773165e 0x126c2678a27160a 0xd6c04d87c510b2 0x1484295836906c2) (w 0xa3c12882330b0e 0x2442024c06b0066 0xba04dc3ef07ea 0x2a643b6402f8046)) (q (w 0x26c017883705d2 0x9440248b4310ba 0x1472024c06b0052 0x11e409385d3055a) (w 0x223c36c86290932 0x1a0434383110cf2 0xaa454085230cfe 0xa3c11980050f22))))) (q (q (q (q (w 0x124560832110aa 0x1ec42c81f106fe 0x1ac01987bd0136 0x944014885d005e) (w 0x740298b08813b 0x4043a8824f04fa 0x3c3b6809d01fe 0x26c128802f106e)) (q (w 0x14e035802910ba 0x20dc029843f104d 0x94442e8ac1005e 0x1e82029c0490052) (w 0x1ec075409b8d32 0x20b44198517013b 0x9441f7824f0136 0x133c24d80490052))) (q (q (w 0x26e03580531686 0x1a2404c877d0e95 0x2cfc39d832f0ece 0x208c3ff851717fa) (w 0x1484147802901e6 0x133c244806b1686 0x8cc02482510936 0x29e19f85870066)) (q (w 0x5c053824f0c45 0x161c04d84890016 0x12412880330466 0x26e02984cf0936) (w 0x133c24d824f0139 0x2e6c46c87a4813b 0x145c59f8337049e 0xa412880f30a8e)))) (q (q (q (w 0x2d0c267849b0092 0x26c1d9806b00a6 0x2c628b809c814f 0xb5c259812907cd) (w 0x2c42f684d70a92 0xa3c007846d04a2 0x2d0c290849b0066 0xfbc5c083c900d6)) (q (w 0x2c6267824f003a 0x93c058812d1959 0x133c04d83b3014e 0x94402480530936) (w 0x231c3b640498052 0xbc41b40538092 0xa4128885d00a6 0x64c10e8796805f))) (q (q (w 0x16a44c58533074e 0xc6c019823300f6 0x14e267849b062e 0x1ddc3be80990eb1) (w 0x154458d873b0d12 0x1f242f6803917fa 0x2e0412780531086 0xc5c147802908da)) (q (w 0x4c0358b430a42 0x126c26784890016 0x944024831b005e 0x4e2c380330466) (w 0x1a0c41f865f0e99 0xe647482a908a2 0xe407f81d91761 0xb840278a25013e)))))) (q (q (q (q (q (w 0x14340ea8b5f015e 0x3cc3ff82db167e 0x334005801307ea 0x11b411985870912) (w 0xcc147802904a2 0x126c02483170636 0xbc5a18521099e 0x27dc10e400b80d6)) (q (w 0x14cc2e2819315f2 0x161c03d809d0d9e 0x126c02483170636 0xcc119806b1686) (w 0x2e04267824f04a2 0x4e017800b07de 0x2cfc01b84ab05b5 0x4c2f685490966))) (q (q (w 0x2d0c00583ef1702 0xc5c017849b099e 0x3c035846d0092 0x32b446387768017) (w 0x1bba009c0290a56 0x4c4419879307a2 0x77417483de805f 0x9bc2bf8497005e)) (q (w 0x134c24e85870026 0x2c22b801d0066 0xa403582510f92 0x2bcc01740138792) (w 0xe624e857f092e 0xbc2b183d50bb1 0x772017c1311066 0x9bc290802f074a)))) (q (q (q (w 0x1014269849d0072 0x9443e4800b0066 0xc5c1e4802900d6 0x115c00e80130626) (w 0x15fc57340138052 0x1cf43bb80c504fa 0x210c22881fb0eb2 0x1274035801301e6)) (q (w 0x2c22b801d0262 0x4e01482510f92 0x32c57383a90475 0x11440fd875904fa) (w 0x3cc4218777020a 0x115c00e8131093a 0x944014800b0f92 0x239c0ee402f80d6))) (q (q (w 0x2c24e8587074a 0x1e043ac402f805e 0x374070811700aa 0x7c40178833058e) (w 0x74098801310ee 0x94403587c908ae 0x121a009c00b0052 0x38405980b50fca)) (q (w 0x82409880dd094a 0xbe1478233000a 0x1dc43b3824f003a 0xcc128806b0eba) (w 0xe612887fd0016 0x1d9a024c2c70f6d 0x1dcc0058039058e 0x1d5201cc01300f6))))) (q (q (q (q (w 0xc0a027ca65022e 0x28bc17083d10d3e 0x13c032805f056e 0x20bc09882c701ba) (w 0x94403585870f8a 0x4c03d800b0066 0x23e2027c0550792 0xa3c2cc87111042)) (q (w 0x1c3c5548c4109f6 0x9ac444888f115a 0x192c324865304e2 0x7c40988c1f12ae) (w 0xdfc0198233000a 0x2fc2029c00b00d6 0x10c5bf84ef073e 0x2dd44d18009026e))) (q (q (w 0x8cc002828f07a2 0x1a74464870d0cee 0x124183869f0d2e 0x1ac1bf80530f6e) (w 0xf24005803304a2 0x32c00e8055009e 0xe601c8105049e 0xe2017c2c7005d)) (q (w 0x208a01cc013023e 0x28cc029404981ba 0x41403d8023105e 0x12740118409128e) (w 0x4c01c87ff0016 0xbc1a0404f84a2 0x20ec41f882303e2 0x94403587ff009e)))) (q (q (q (w 0x4c03d800b0066 0x8dc1a0402f8072 0xfc3dc883f009f 0x4c03d8039005e) (w 0x1274019825100d6 0x13c3ff40138016 0x15a456386e4805f 0xc1c3c980570ac6)) (q (w 0x1a7c35c86ef0e76 0xa3c119800507a2 0x26a201cc131058e 0x15841e884f70dde) (w 0x2672027c13103be 0x1294138848512a2 0xe41b6804f05be 0x82402480b3016a))) (q (q (w 0x134c2f0824f003a 0x20ec163802f107e 0x2c119800517b2 0xfbc1fa80f30ffe) (w 0xa3c12880290026 0x22da017c06b0066 0x125c0ef84c5029a 0x14447584f706be)) (q (w 0x14ac04385cb01f2 0x65c09585ab01a6 0x324511898f0c62 0x2fb45ed84d30ade) (w 0x8cc2c3836d06fe 0x1ffc019800f00d6 0xa41f783f501e6 0x21ba01cc00b04a2))))))))) (q (q (q (q (q (q (q (q (w 0x172c369805109ee 0x4ac2d58beb0a56 0x288c3188197082a 0x20b2024c0230ade) (w 0x1241c5812b168a 0x2f6c269890f0192 0xcc119858717da 0x8c035800b001e)) (q (w 0xa41f783f501e6 0xc2c03f80528093 0x1425282690092 0x2fc05e882b0466) (w 0x7ec082874b0072 0x19c4104828f08a2 0x1ffc098803300d6 0x3cc011800b04a2))) (q (q (w 0x13e01483ef07ea 0x238c2ad8563179d 0x106405c852d0dde 0x1242698269131e) (w 0x77c0f88bed17b6 0x4143a58039009e 0xa3c007813103f6 0x1ac22880330046)) (q (w 0xfbc1fa80f30ffe 0x251c00582510052 0x127401780230812 0xfbc1fa80f30016) (w 0x2e12880290026 0x4e18e8d090571 0x240a014c583095d 0x3424215802f802e)))) (q (q (q (w 0x6c01740338876 0xbe1608bca8037 0x19b201cc5231135 0x12621182cd12f2) (w 0x103a027c27f0039 0x111400d40538a46 0x9ac4d940558862 0x1ee1a589a280d7)) (q (w 0x1fe4488d1d1341 0x162a04cc00b0f7d 0x19dc4c6409b886e 0x27e19888de813b) (w 0x35a053c2150039 0x245c00e40af87e6 0x2e6118801c8163 0x72062c2470039))) (q (q (w 0x9e400e40c78426 0x35e13d801c819b 0x94a073c1450039 0x87c0a340eb843e) (w 0x3c610f828481db 0x7208fc22f0039 0x280400e41218502 0x4ae4ff801c824f)) (q (w 0x72096c9850039 0x87c0c041358ae6 0x50610f840a826f 0x23da091c1230039) (w 0x33c00e4145843e 0x51e10f8324819f 0x720b3c21f072d 0xa400e416d848a))))) (q (q (q (q (w 0xa61c880a2803b 0x20c40b8c00b1051 0x5dc52383048303 0x10bc220801a831b) (w 0x6040118838831f 0x31c06680b8833f 0x33613681f2818f 0x51a0cdc0230335)) (q (w 0x51e1f6800b08be 0xd2a0d2c1310d55 0x19ac0be8c9704e2 0x6ae005883882fb) (w 0xf942fc41bd9082 0x22ec5df41bf883e 0x72620f85f904e6 0x15120e5c0a706e1))) (q (q (w 0x1a6430a41cd8f56 0x7560e187e6839f 0x2c2a0ecc0410c01 0x2643e341dd8882) (w 0x7ce1bf87868133 0x263c04885ef1815 0x132a0fdc00b0c3a 0xdd417e420583a2)) (q (w 0xeb41f142138582 0xcdc12e42158b22 0xfbc5eb421d8f5a 0x8ae0e2819a843f) (w 0x16fc5df84a10cf9 0x8be448841f04e6 0x184c1a380c100b9 0x2cc0b585f50d4a)))) (q (q (q (w 0x202c20e82fd0082 0x6ba020c37f150a 0x2c657405d88c2 0xefc44341af8e2e) (w 0x8de22c87168463 0x11b409bc13710c9 0x8f608683be8477 0x34340de82510475)) (q (w 0x8c01f81808477 0x177a01fc23b037a 0x840ec423b8b42 0x602010c30705fa) (w 0x2c43c81d9883e 0x87610e80ee848b 0x91e46488911109 0x4600881431661))) (q (q (w 0x8ec352849f0d41 0x313c156897f163e 0x9cc2cf890b1122 0x24c17f41438736) (w 0x1a94606810306f2 0x138c22a83cb0c6a 0xa945ba825711c6 0x1a5c35e8733054e)) (q (w 0x2cc0a186810cde 0x167c1cd8273016a 0xca2049c967038a 0x13bc1dd8b1f033a) (w 0x246c340872d0de2 0x19a4485866b0caa 0x2d24187841b0846 0x167c4b380930bf2)))))) (q (q (q (q (q (w 0x172a049c39b04e6 0x11c18141438af2 0x13f2127c057038b 0xe2c38b42538216) (w 0x18e031809884af 0x9761f7800b0f4d 0xaac14581e90cb9 0x7a645f81a3054e)) (q (w 0x66a013c0270df9 0x64009426f8c1e 0x660328cb48027 0x2c2202ec10f00b9) (w 0x139c3ee410f801e 0x9e627488b484ef 0x14a13dc9670335 0xa5c10b40538a4a))) (q (q (w 0x9f62cf8aa2842f 0x186a13fc1110661 0x7bc08b42818412 0x9461288098822f) (w 0x262142c4dd0131 0x4ec04c41fd83fa 0xa5e26d80988277 0x26214fc4d50131)) (q (w 0x7dc04c42038406 0x1a6034809883ef 0x262033c0670131 0x92404c406180c2) (w 0x5660ac80988493 0x2620adc15b0131 0x60c04c413d827a 0x5960b481648133)))) (q (q (q (w 0x3b20a5c1690295 0x5a427240ed82d2 0x3ae0b480ea8307 0x12a0b4c5350971) (w 0x15c3fa404b89ce 0x207400586e08543 0x45608a8a688557 0x217a014c2030051)) (q (w 0x26da156c86d0016 0xac623d847908a6 0x1c2a070c1f101c1 0x4c416386ab0906) (w 0x1ea41a988748573 0x1872161c8790583 0x1d5c07582c30a6a 0x21e443284f7022e))) (q (q (w 0x8bc4d4841504d2 0x213c44486ab0e16 0x8be06e8131058e 0x2fe402b81c30c89) (w 0x4c40f880e113d2 0x9c413587050c96 0x70e3d4835281c3 0xa8650282a11339)) (q (w 0xb1c20a80e10581 0x21e4098868b0eae 0x219424287f904e6 0x9ac138864b0542) (w 0x37405a886d0166 0xd0c56b81c28583 0xb1c07086a510ea 0x21e4098868b0eae))))) (q (q (q (q (w 0x219424287f904e6 0x9ac138864b0542 0x37405a886d0166 0x1bac28489a881c3) (w 0x2b5430186b506fe 0xb1c16080e1061a 0x1bd413882730d2e 0x37408c869302d6)) (q (w 0xc241ba860281c3 0xb1c08c869301c2 0xa8412780dd0d2e 0x2cc163886d04d6) (w 0x1a5c32580dd016a 0x15c0e2817481c3 0x89a0e1c6970c96 0x82c15989b704ce))) (q (q (w 0xc0c5688375068a 0x4c41638c1f060e 0x2cc05a85fd0232 0x1b1c28441c581ba) (w 0x26a41738309069a 0x89c33382950dd6 0x4c416381870416 0x153c2968cbc830f)) (q (w 0x13dc26584c70306 0x264c4d48ad7092e 0x199c14a86eb10f2 0x4c4163849d0f52) (w 0x55c0e082a48307 0x21942c681830c7a 0x190c34081bd0686 0x17f456882e10bea)))) (q (q (q (w 0x1a4c0c382a1029a 0x70c0b586f50232 0x1c1407082c70262 0x37405980b50c96) (w 0xbe430189c110da 0x71406e81190d26 0x38416381310386 0x2704436864b0d2e)) (q (w 0x1bac60c822682af 0xedc35c86b50cd6 0x84c1b782b3136e 0x70c08c815705fa) (w 0x21b44e0869701c2 0x37405a8131058e 0x2ef441880e1845e 0x4c60de83ed109e))) (q (q (w 0x213c43a88f10c39 0x5ae1398b4882af 0x5da0c1c45d046d 0x138c140418780b2) (w 0x168427f86a50cf2 0x70613985b90b76 0x70e22082d3078d 0x26fa0e2cb331681)) (q (w 0xb64131421385b2 0x7161d281c4845f 0x24e14780930335 0x14211bc00b108d) (w 0x14624d84cd0716 0x622127c237109d 0xdc076418984da 0x143406280ce84c7))))))) (q (q (q (q (q (q (w 0x146409e84b284cf 0x18c03382aa827b 0x226044831080cf 0x82020c3b50081) (w 0x872010c0b3076a 0xafc3d68bbf04d2 0xa560a48866843b 0xe52150c087035d)) (q (w 0x28c1ae81b70666 0xafc12340a380e6 0x18464a41b789ee 0x2c2a030c2ef02b6) (w 0x4a4063415b8222 0x5340e8819702e6 0xace53580b8848f 0x60008c870e29))) (q (q (w 0x9da160c79f0189 0x9de2dc85b70846 0x71a161c0571819 0x9cc38041c78412) (w 0x9cc20c42cd8392 0xb561f4810e85a3 0x1a014c0750051 0xfa45ce42d78222)) (q (w 0xa8405042d9874a 0x80c150c10705ae 0xe2c0d742db80d2 0x80c00382a105bf) (w 0x13a463a84068543 0x4f45db42e789da 0x6c232862c827b 0x3c28b851912e6)))) (q (q (q (w 0xbc60e889948037 0xbd62bd82830b95 0x6ba17cc00f0ba1 0x3dc23280df0322) (w 0xa0c14c80850c5a 0x3c4b98107131e 0x1e423284ea81bf 0x3c083838b010e)) (q (w 0x11c40f489b681ef 0x7a4188419188a6 0x7a6226837508e6 0x3f40e981f5151d) (w 0xc120e9c5910532 0x56a0fac2fd0586 0x37c4b981af088a 0x1eb466d40df81ee))) (q (q (w 0x126c2668ca10446 0x328207bc00f0a26 0x5428680f70236 0x5d4094801881ef) (w 0xbdc01d80470576 0xe641db82bf181a 0x7d417083e3042a 0x1644224844d03d2)) (q (w 0x226407b4019801e 0xec06f876c8077 0x14940f18bf8808f 0x1ae105806a81ef) (w 0x142a01cc4530071 0x14f440c822d0942 0x1c2415181ed03ce 0x1ccc39b8bf70cd6))))) (q (q (q (q (w 0xdfc2cc85230e76 0xd2429281a28237 0x46c4db808917ee 0x46e238841d082e) (w 0x226c47483730111 0x224594868482eb 0x76e229846f03b6 0x1ac19683d302e9)) (q (w 0x10636c804082eb 0x1a0c34388c912d2 0xc7a0f1c0b50d02 0x22604488f90a4a) (w 0x79e19a88f305cd 0x78c03586370111 0x105c01c8679053a 0x1cea01cc37f083a))) (q (q (w 0x46c557826b1722 0x102044c4710412 0x19cc33a88c90d36 0x22400480b50cde) (w 0x9443fc40398072 0xf2400280390083 0xe414780408073 0xe612485b103ce)) (q (w 0xe601c825110e9 0x105c03581db02e9 0x114c63e4041883a 0x18dc03581750082) (w 0x106147841d082e 0x2205ac1070541 0x41e14782a70c42 0x27208dc285043d)))) (q (q (q (w 0x1774474873b0376 0x27614784530a4e 0x25b433b803d00f5 0xac41a686dd151a) (w 0x23e457a836f1136 0xa3c03581a31972 0x4e2035c93d04e2 0xaa4340890b1192)) (q (w 0x19c150875703ca 0x30c0528003073e 0x4f2001c209020a 0x3c14f850d0936) (w 0xe001877480f7 0xf40228b4f0ce5 0x25cc3ba403d8436 0xa3c1e4803d0006))) (q (q (w 0x36c3374003858e 0x16c41638003047e 0xe14782090a6a 0x2194001807b10b5) (w 0x19e432086290dee 0x1ac0dc809d136e 0xe408d881b10da 0xe20a8417083a)) (q (w 0xf441b786dd0561 0x9ac13881a311f2 0x842378aa6808b 0x19dc361869b0e76) (w 0x86c0a9803d0ce6 0x11404e89b70232 0xc1da8107044a 0x46c40d886d0792)))))) (q (q (q (q (q (w 0xa3c20b841d0072 0x1a44b982a08007 0x3fc08087570eea 0xe408d80030043) (w 0x92401c811b0ff2 0xe0416d87568007 0x41c49e403986da 0x2eac0018180807b)) (q (w 0x20c420a88da8007 0x1160018879083e 0x762035c8db1061 0x1143e78045023a) (w 0x2be40c040038006 0x11620a841f00d6 0x1144188bab10f1 0x11b41e480e080d7))) (q (q (w 0x145c0fd80ea80f7 0x14c4102409d801e 0x2a1c38b887d05d2 0x25cc0ff8085013a) (w 0x276007849b0b1a 0x1d5c03d885b0eea 0x11b420a83b5022e 0xc035804510f2)) (q (w 0x1b5c3848156814b 0x11b438c847904d2 0x732061c87506fe 0x1a1448587091912) (w 0x64422981f10d02 0x107420b881b10da 0x2743ab40db90ea 0x1dd406d80c30202)))) (q (q (q (w 0xdfc05280dd10b6 0x21e4001846d082a 0x219443a806b008a 0x1d5c06f80ea813b) (w 0x29643c8775022e 0x1ac0228003076a 0x44402387f881b7 0x3042ce875711c6)) (q (w 0x1ccc1418b390322 0x1ac407686810da6 0x328409482bf006e 0x37442d80150a1a) (w 0x206c4368003082a 0x1ac1d9804510f2 0xde432809d01b6 0x9743a98111013d))) (q (q (w 0x16241da811707de 0x222023c00f0016 0x92c3f88041051e 0x105457c8181008e) (w 0x2034022885f0006 0x10601b800b10c6 0x15e45d482630961 0x2ee4035c50d164e)) (q (w 0x62c02380dd10a6 0x178457c81810c62 0xc20a88670082 0x3c01b800b008a) (w 0x178426c806a8007 0x1060a48846806f 0xbca022c003046d 0x117c37f8941036a))))) (q (q (q (q (w 0x1dbc08983eb0016 0x11602284150016 0xeac40a85710421 0x263c04881d2808f) (w 0x15ec2c185e90b9e 0x8a2035c00f1812 0xe34609806b028e 0x12344a08047035e)) (q (w 0xfb422f86ff091e 0x1dd4035c00f0226 0xa603480288113 0x10540018089109d) (w 0x7dc6604003808a 0x2261b3852e808b 0x2462f9869b0319 0x276220842f035d))) (q (q (w 0x65a04fcacb0e2d 0x3c4c740db801e 0x13e007804e81bf 0x652070c00f176d) (w 0x3c6614107801e 0x45e00786648223 0x18b208cc00f149d 0x3c0ff411b801e)) (q (w 0x4e600781d6823b 0x137a09ec00f04c1 0x3c12d4147801e 0x54e00782fa8293) (w 0x91a0abc00f04fd 0x51c155400f801e 0x2ef41d28af2828f 0x84c0a341758792)))) (q (q (q (w 0xe941e48bbd0d76 0x8643a48174828f 0x20c40a683e9028e 0xf2401e87650eea) (w 0x207201ec2090b1a 0x2840388357192a 0x265416780d11006 0x1194043825301f2)) (q (w 0x8e438b40f9820a 0xeb40ab414d950e 0x344047417591be 0x59c0338063150e) (w 0x236c12480cb0882 0x36a031c775020a 0x23e02280df04ca 0x37c0fe813b0145))) (q (q (w 0x23e0388045011e 0xabc02a8b550e2d 0x23c40e83ad01a2 0xa3c106875700c2) (w 0x213c2c682490ff2 0x1fe2030c97310ea 0x1a4124875702f2 0x1843ba40a38006)) (q (w 0x28c001890910ca 0x1fe2030c84f10ea 0x21e40df80d18492 0xf241f4883100c2) (w 0x28c0654061909e 0x213c43a80611212 0x2a24021834a80c3 0x22b41548b75129e)))))))) (q (q (q (q (q (w 0x1b7436886890cee 0x9c4135803908f6 0x8401e89730073 0xf2414781bf10f2) (w 0x82414f886d0006 0x20c443282490ff2 0x1dd4030884f07d2 0x8401c803c8087)) (q (w 0x6fc3ba88790e92 0xf2414780631062 0xa7c2c6886d0006 0x219412487f90412) (w 0x86030884f0086 0x69406e866f0011 0xe645c81f28013 0x163446d88e7031d))) (q (q (w 0x8cc075403d874a 0xf8c17a811a8087 0xbe402a82e908ca 0x242030c58d0036) (w 0x2f8459b86d70a42 0x7c41bf805b0202 0x1fe42f7806080c7 0x126c03187570086)) (q (w 0x21d41e4813110b6 0xc432858d109e 0x1861e481be8087 0x194c46a89690031) (w 0x1cb439384530d12 0x1fe42cf893f07b2 0x9cc2fc80b300c2 0x21b440d804310f2)))) (q (q (q (w 0x1d5c1f4883106fe 0x4c442d849b00c6 0x163442788750792 0x663ba800310ca) (w 0xbe415c801b10b5 0x11d422280750da6 0x31440878449150e 0x41443a837f0006)) (q (w 0x6e432803d1062 0x18c13484f70285 0x6c3ab879d097e 0x219443a80eb0b1a) (w 0x3144087401b8006 0x1e741ec87570892 0x6c43c82730b3e 0xc01e88310bde))) (q (q (w 0x213c43a837f10ca 0x6601087750032 0xe9446d88e71541 0xef200dc58d0e92) (w 0xf4415f86b9014a 0x14343fc81291942 0xf2442d803b002a 0x6401088650006)) (q (w 0x2eac41885b1020a 0x1ec010403b909e 0x20c401d803d909e 0xfa400d403b9756) (w 0x10e29a80308037 0x1584170836d03e9 0xfec1d5851107c6 0x21b454387170236))))) (q (q (q (q (w 0x143c5b8406183be 0x175a030c1df00c2 0x804290811b0892 0x143c1c885610ab2) (w 0x1841668287029a 0x16342cf86570bd6 0x1b4c34b84b70166 0x10c3fc81c90e66)) (q (w 0x17e4139879d0eae 0x6c4188003109e 0x216c43284cd10f2 0xec00d8831007a) (w 0x1dd400c802110ca 0x1bfc1748ce88033 0x643ba886500d6 0x1d4a00dc2510033))) (q (q (w 0xa3c106873d02ea 0x861f785890016 0x8401dc00b0c21 0x2dea010c00b108e) (w 0xa54147827305a2 0xc00c801b0016 0xc00c80210076 0x8600588628037)) (q (w 0x1dba00dc0190036 0x2e7400b403d8016 0x2c1d281c511ce 0x5e46383ef0b12) (w 0xa3c42980091051 0x136400587f10792 0x219a004c01704a2 0xc63f880178062)))) (q (q (w 0x14d4005800917ae 0xf4125825107de 0xe00180190036 0x2832004c0d301b5) (w 0x20c0044019834e 0x1e4572881d04be 0x26295838b010e 0x25c2d681b101e1)) (w 0xdc7470eb6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,419277059632539073082280557641188797390853),(1,1761333),(2,1491011),(3,8892253978219376681096),(4,337600155664693159396867585872997809012881),(5,2040039),(6,123708816736389),(7,89467558082429664595673129),(8,72846340952475784269037701),(9,1013431426019287174),(10,1139543212379906212),(11,9298194902640251805737),(12,7674696810111240904846),(13,76170517976495792168624181),(14,8744788131264694026292),(16,16712073328),(17,16979255381),(18,99143871148965503710101574),(19,378322711207911430),(20,1085480220876742696),(21,589413590693635770808459619814562303377413),(23,2150170652891814121086016708526124),(24,9298194941126983983145),(25,131956496638158),(27,626472924403035518565576253481),(28,4612194978517903646782),(29,2039862),(30,2039966),(31,139103523578070),(32,16980426848),(34,52896408282395678191190056),(35,1013430327178879135),(36,37783433377473435775156301),(37,519972228317351984283084773371408185507884),(39,12685000756),(40,5192905997880718358043662117945489),(41,37783101327077308130410554),(42,139104328851662),(46,9445746396615620681873),(51,9799016488),(52,9731907624),(55,4612140935321771155488),(60,8892267487368991350926),(62,563012082607030357),(63,567611759503734255396903468784800263159852),(68,8228180198765087563912),(71,5132043908648479172465491467870248),(72,8620633219990898017962821345943560),(73,3911101603527679991861),(74,106690655276233193636855816),(75,986405429000274079),(76,8560081975006121230376),(77,9445746394417000472736),(78,14832804046),(79,5030634334698534051732289234280588),(83,12013690932),(84,4612122915423689973777),(85,155037179535383),(86,138555177050236),(87,123709353992325),(88,1139534411521425460),(90,8892312515667676954664),(91,234198726703366148),(92,103366039732276),(96,193520556818449),(97,626472622134646526739017441312),(98,1499188),(99,12550701108),(102,1842040974185308206),(103,4888650045273899197649841059971124),(104,16643440680),(107,139100906020916),(109,12483674284),(112,1139540462862188716),(113,767554863178799545422083964932),(115,125905155432500),(117,136351656091689),(118,774709854475821097),(121,138552828133500),(123,1657386791789256745),(124,614083246886124695586178474120),(131,122060555935898),(135,1040453574210543748),(136,105015642783903),(138,8892344050210917417096),(139,8191178623127905370271),(140,9335043388884110278815),(141,999899734134218897),(142,1139531663682035857),(143,12684927028),(144,16980090932),(145,76473007717344430653481012),(146,4612194980714644955184),(147,118208171499572),(149,118207835955252),(150,140754468692020),(154,140754468642868),(155,1139547051609743413),(156,76473450461721295787909265),(158,8892344067254287212680),(159,1121528813736173783),(160,9298149899636374077493),(162,9298240007367076085813),(163,127008962699477),(164,12819341489),(165,1026915284114505769),(166,9150553447743211683999),(168,14698610901),(169,132503634845841),(170,114860939934234693262360653),(171,118761416966289),(172,127005338427432),(173,120960037912721),(174,138555176222816),(178,819750800901324841),(180,911223011752837792163388792849),(181,1387177408398270484),(182,1085494519158644788),(184,16711843924),(189,9298267022916855414939),(190,4828255631822143127916865881786132978576015366),(191,1085497268072390820),(192,1736788),(193,1117016417613045964),(195,1333091880732508165),(196,309517049897614463419134779408),(205,8322211925),(206,14020966716627682312237),(207,139103657705684),(208,4612235513112969232461),(213,16711860310),(215,14631420108),(217,130306893258912),(218,999917878961766535),(219,15385652018895737552981),(222,1753174),(224,34712057837009096456689305059443095843228386426884),(225,125908578640077),(227,11363757329598632009769),(229,117108659871796),(231,8043739797770785562756),(234,4132570614954423844903),(238,959379433189539985),(245,13577366650331427348521),(251,97318524297256),(252,32040039493021579400593414),(257,132503030603816),(264,1126023616599310495),(267,74356538807131808950640784),(270,8458388794210214603648135489921109),(272,446469242895869996771437017549746372493318),(273,8892375605650314944687),(277,53332153114679),(279,125908511531141),(280,9335169526510873395360),(282,2535581007851886648684505389809719),(285,1711436583985127484),(286,1139543211977121951),(288,11437373169107428777991),(290,1135034113918247005),(292,1499176),(294,5111704550177276009942579674185864),(295,1835104),(296,2039848),(297,999912929481711761),(298,279802257308662908634049880069),(299,9150670547930928742545),(300,126035017979635242799349786),(307,626470506440724837014913581108),(311,53332153114694),(315,63140865403075183620047479161483542572),(316,33854018531760832929873966),(317,47834460708919),(318,1720550987905073199),(320,1000287590490664065756553379862),(329,1878034033922203674),(330,15436882044),(331,132506789388328),(333,131404458836150),(341,9798992004),(342,107),(345,8117414167029421744180),(346,4169401036213244305413),(347,131951194325124),(350,15101239492),(352,11806740434632982380585),(356,563012082607071317),(359,8191174121176740126862),(360,15975443351874444894249),(362,1040453574143418500),(363,1085480221950484616),(364,14430150861),(366,125358017388676),(367,1085487370991141009),(369,1477234009930588168),(373,9076798001593970188423),(376,67102430464595028385980558),(380,77380587570814084632207519),(389,62128246087728),(392,15053020595190753755202),(403,12618969110134265290759),(410,202326246514785),(416,2039860),(421,32038674249289998237229062),(423,16912449588),(426,15101255893),(445,139102718173331),(450,633900262407274882162121506975),(452,4612122919274396909628),(464,188022595969046),(465,1000287590490664064107017404438),(471,1540282755446136839),(479,1139543211977121952),(487,74357719601440902302318798),(491,114358941237381),(496,3121521),(513,9076816015442857910427),(521,123709555384467),(530,10957820880733260390441),(531,15101288661),(534,68726724976688),(547,9076883578784258318534),(578,2150098843603716459575852614696964),(603,1085494519158989007),(606,1720443783642538039),(610,1071984270166769830),(612,125358822826131),(619,1085494519158907076),(625,14647106643980540108804),(632,1112493574183149727),(633,123709555384530),(638,8191286718314249969809),(660,1013423728363823249),(667,1040453574210543826),(673,14093861973047596662828),(681,4543789646985258791548579065503880),(682,76472933903327293913432223),(709,9445746396616225054880),(734,37783433323425291303231529),(736,1116972981668618372),(760,1540282755446136851),(762,1769950938648330244),(764,563000536660877332),(765,309517049860838085356178350126),(766,1823994134176776196),(770,176480005619772),(771,113260906021007),(774,262472305868936625203332784144),(776,16711991350),(778,125358352932996),(779,3318029),(782,76473708756679523212951740),(783,3252501),(786,14021056788619625930829),(787,1153060608666992819),(791,3350811),(796,74357461319989076585472166),(799,1441205211099373585),(803,1117016417612955807),(809,3547433),(812,1783483730447679532),(813,1819512527466643500),(821,3547445),(824,436896996302168086),(827,3547447),(828,14942340130748496445506),(830,15385147558008749203492),(836,3547457),(838,3252549),(839,6896281736338326593711902633803780),(844,1031444175731146949),(845,3481929),(850,14610298737421724516418),(853,1878056576125411364),(861,1040450275608510599),(870,202326179454993),(876,3514721),(883,4612122915425703395350),(893,77379554476576516424859807),(895,123709488152735),(900,3481969),(907,136354073264332),(909,563012082606710825),(910,8560329707622524969126),(913,563000534983172128),(914,4612109404625277739030),(926,1318928),(927,1031448024223228109),(932,1108005919353659551),(941,986405427121217676),(945,2695489),(958,1441205210763829265),(962,1711436586065731629),(970,120957890240672),(973,123708816703633),(975,11806479219254102499369),(985,1032508491654038715962998825001),(993,1531292599561445461),(1031,122060555935891),(1038,136349240836228),(1054,8449568142649289932933),(1085,1139548160517644476),(1087,1013422079700615327),(1088,210015110283326),(1091,139104865665236),(1093,3383639),(1095,3383607),(1096,3416445),(1097,4612194978516762591264),(1098,37783433354953239219011661),(1099,1819512527802261548),(1100,9335137995816192155860),(1103,136348636864561),(1105,74357498236005668709728391),(1106,138003475005653),(1107,9445872506202152960213),(1110,3383679),(1112,4612194985664729186352),(1118,426024),(1120,176479804309566),(1124,3416405),(1126,2892097),(1127,508960090515554321),(1128,15101239432),(1129,210015110414430),(1130,3449173),(1133,14765711573),(1134,210015110414398),(1137,210014908956727),(1138,210015110283319),(1139,1108004270019068111),(1142,104464276209806),(1143,122056462254222),(1145,3137905),(1148,262470492037476332793191841836),(1151,72846562295392469364818062),(1155,139102718173394),(1157,3416373),(1164,3137857),(1176,4612194985665198800944),(1183,208915598639164),(1191,170427993702438),(1193,2213857015965065461796),(1197,2287612460464636952584),(1199,67707742001203571661725838),(1202,3449175),(1204,3449161),(1207,4501428926438655279142),(1209,139102919516319),(1215,1387141674270367780),(1226,8191174119527472685198),(1233,170427993727014),(1238,194067963543584),(1248,67),(1249,14020088513050473570349),(1255,1531279404817883218),(1259,15385147574503101579341),(1278,1153060608667197628),(1285,990895282853240979),(1289,1031445275444158597),(1291,115460667596947),(1292,117110270582931),(1294,594278926303732231058777817224),(1297,72845455265533977341075592),(1303,1108004270018969747),(1313,9445746396066469306528),(1314,210560637960240),(1323,4612194984565083340848),(1335,1139534415280120018),(1343,4612122919274463871008),(1344,436899197338763296),(1345,1396163717401862163),(1347,1117015317564457119),(1354,8412706206641659805856),(1356,972895730905170079),(1357,208915598639163),(1365,77380587588826833874288800),(1373,108312969494662),(1375,1333088032240345093),(1384,1819512527466668073),(1387,139104865722574),(1389,1139540462862303419),(1393,210019539468371),(1397,8892262976071775912072),(1398,9445872508951535780027),(1403,423372453793161254),(1405,117661570228367),(1415,1008928926910234782),(1417,130307430326404),(1420,180333934338116),(1422,1117012568382750917),(1426,1139534415280120004),(1431,8818584112558756855967),(1445,170427993702422),(1467,262470492037476332793527459884),(1470,1477234008655208465),(1479,8301967182757513920671),(1495,72846082666534655126773920),(1505,15385147558008279416877),(1509,262472003526792244406432153644),(1510,238048428654640),(1538,122113314174699270299787296),(1544,119687567288493311217205314),(1551,10920927384338698674184),(1552,9076870068535266394247),(1559,3136189716049103593478),(1561,1585329197751697495),(1568,1657386792527724585),(1569,1441214007326769193),(1576,14496702597),(1579,990910679572619397),(1588,1531279404482338836),(1594,210014909087799),(1595,208915598762037),(1599,14905446623357811671084),(1610,7305658338148032249991),(1616,1085497268072390852),(1640,74961518311344329976971423),(1641,1720442135448633391),(1643,1000371018179327175831755505717),(1652,136354543149262),(1676,74357830281905344559440047),(1678,2535563671855448907461402672087084),(1680,9150670551779823460556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695335 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2bea021c299171d 0x7aa030c95f06c6 0x472031c9c307c2 0x19f434b406b8aa6) (w 0x1a342718025025e 0xada012c3cb1822 0xd5c1ac8c95101e 0x7dc0ac80a1143a)) (q (w 0x2140858069011e 0x1d5c22180eb023a 0x114446788650eea 0x21e4443828f0466) (w 0x11b443a80031082 0x4044d680c080f7 0x23e10489528107 0x23c17e817d0d3d))) (q (q (w 0x4a443284c505c2 0xb7424e82970132 0xdb41d383c5057e 0x2d414d81d100e2) (w 0x64c0dc80451446 0x474014806900d6 0x114404187570406 0x1ec14782090466)) (q (w 0x110c33880bf017a 0x21b40828879110e 0x210423687751036 0x7941a540298006) (w 0x1a2433b82a91346 0x1d5c08080c10dba 0x282c04b8067016a 0xa4134827104d6)))) (q (q (q (w 0x2fc03d828f08a2 0x21e444384430ce2 0x21043ba886d020a 0xa611980eb0006) (w 0x5ac11380bf004d 0x1cec115866b0ce2 0x8240148273097a 0x119a014c0031082)) (q (w 0x1554476840d0c72 0x1840af80850236 0x40408881190eae 0x110c17c80c30366) (w 0x21942c785ef08a2 0x11b44208775020a 0x167c46082c0808b 0x23e4029889480d3))) (q (q (w 0xe2429280690516 0x9cc2cf80631162 0x221a029c1f106fe 0xc2c0298879008a) (w 0x206c43a824903e2 0xa43fc845110da 0x342022c0031082 0x233431f40538052)) (q (w 0x58c64a40638182 0x18457183cc80d3 0x1ae456888b05c2 0x4e2032c0650b81) (w 0x2438b407b8886 0x2bac04e4009800e 0xa1c00482010282 0x1d6c03d88791102))))) (q (q (q (q (w 0x19403482ab00e2 0x22b43ab80451432 0x1cf401487f900d6 0x11443ba805300c6) (w 0x26001884108da 0x9141728c2f0bf1 0x221c0cd86e704de 0xc42080291062)) (q (w 0x804003809e80d7 0x1a2003c75b0282 0x1cc40e811100c2 0x24fc20a800700e2) (w 0x1ec032872110f2 0x1140358a190012 0x14c031873d0eae 0xc420845108da))) (q (q (w 0x219401487f90eea 0x3040f78094800f 0x1b402d83810202 0x41409c80ef0eae) (w 0xa43fc84510eea 0x21041348053008a 0x9cc43c88870886 0x1e4328003000e)) (q (w 0x1c5c04280d901b5 0x42c12980fd01f6 0xa3400081c08013 0x19ac16888911786) (w 0x7c438787050ca6 0xa02000c20904e6 0x7ac27f8679004a 0x113c23880011882)))) (q (q (q (w 0x9cc0f8837f0896 0xad42fe40018e36 0x71c0b588970be2 0x19ac168888b0482) (w 0x7c438787030cee 0x9c4bf40258412 0x223c485823f02d6 0x1b1433f8681075e)) (q (w 0x82413982d10f3e 0x25fc01383a28053 0x242c12081c702d6 0x301433f8681111e) (w 0x2c72013c2730412 0x11637d84950b16 0x1232029c0931061 0xd4323875b1a42))) (q (q (w 0x10dc08983f3015e 0x104c0334035857a 0x213c030c3f311a2 0x3540834063800e) (w 0x206c031805280cf 0x1fe4001884110da 0x18e07580538492 0x19e32380670e2d)) (q (w 0x210402281370bd1 0xaf421b811307e6 0x1dd40018007109e 0x8ec33c40459062) (w 0x1ad439b8cd70c4a 0x1a613986850e52 0x163c24d86cd0121 0x7c402d838310ca)))))) (q (q (q (q (q (w 0x640a0406b8e12 0x1d40ad849101ea 0x174033838f0f36 0x216c034806b0eae) (w 0x17a40f8871b0616 0x8c031886d1036 0x14c43a819b0226 0x213c0018841008a)) (q (w 0xa1c2944019800e 0x1ac34487571886 0x9cc49f80690e5a 0xcc03e834310b6) (w 0x21b440d8019082a 0x213c02988750336 0x1dd40018841000e 0x192a00cc063008a))) (q (q (w 0x1232019cc1f0f66 0xb4c3238067070e 0x9cc019877510b6 0xefc21b82bd10f2) (w 0x7bc02d811307e6 0x1c427801900a6 0x1cc10081148067 0x116407811b00ca)) (q (w 0x191c04380790235 0x17621d8ce90eea 0x123400d8387039d 0x8c41f982bd006a) (w 0x1c42780190226 0x524077401b8006 0x14442ae887f0352 0x163c08984cd088e)))) (q (q (q (w 0x213c1c3831300c6 0x219400c852b000e 0x307c163842480cf 0x88c033811680d3) (w 0x219400c84cd0936 0x18c003884f0226 0xa9448c88dc80cf 0x2bec303871c80d7)) (q (w 0x1484035828701fa 0x133424d8067079e 0x6c418806910b6 0x16c432858f04e6) (w 0x21e43ab877503de 0x6400181130462 0x18c003884f00a6 0x1ccc44882768037))) (q (q (w 0x1ac46982910516 0xf3c06d85210332 0x216c266849b0446 0x85c019883100d2) (w 0x9cc29a844908c2 0x16c432858f0b3e 0x21e43ab877503de 0x6400181130462)) (q (w 0x18c003884f00a6 0xedc145802e8067 0x66413e82a50a86 0x45c34488ad11aa) (w 0x1cb439087270736 0x24fc41883430086 0x6c20a843719d2 0x1d5c0f787750066))))) (q (q (q (q (w 0x14d4029886d1036 0x21e42cf884104e6 0x6400181130462 0x6e0318007109e) (w 0x1e6c0a080f500f1 0x1dd4022864700ea 0xc089823100c6 0x1c427801b0726)) (q (w 0x6c1c9805d0032 0x1c42780190226 0x2c433400780c6 0x1fc414788ce8033) (w 0x11440ab824b0ea6 0x2c1fa890706f6 0x1c0d5824f000e 0x6600380190006))) (q (q (w 0x2c00c819f1065 0xc00381ab0336 0x66003800b10c6 0x6423680410159) (w 0xcd200cc0070016 0x1a00dcc7707c2 0x944003402f87ea 0x224c33c80268067)) (q (w 0x112c12587f10002 0x600582731382 0xa462082890469 0xe2412587f1004a) (w 0x70c0d783430002 0x2c429815106fe 0x1c6c13989c10766 0x640de802f0036)))) (q (q (q (w 0xc1278033000e 0x3b2000c0070042 0x162c2cb84b30f2a 0x15fc0a88a130d32) (w 0x214c1f884370782 0x16c408982bd028a 0xcc005871b086e 0x600080070032)) (q (w 0x60008021000d 0x217c41480930c21 0x2704003800b0002 0xda000c003037a) (w 0x178422189fd0506 0x66000850d000e 0x2c4a00dc03d000d 0x32c45383c718ae))) (q (q (w 0x178400c8443020a 0x1c1fa80330002 0x6412580308033 0xcc00085350016) (w 0x1c0b8801b000e 0x1c00580168033 0x6f401180010a6a 0xec00180190066)) (q (w 0xa544234001800e 0x1e23284fc8007 0x14da00bc2eb0555 0x2a6200cc3e9074a) (w 0x7740d7401b85d2 0x17c1554021812e 0xba451782aa8047 0x4d2012c58d0d76))))))) (q (q (q (q (q (q (w 0x21ea013c46d0bde 0x72014c0010242 0x7600080290242 0x2aea017c0010681) (w 0x282c2b8852d1842 0x110c09080e1020a 0x5465080010052 0x1dd4266849b02da)) (q (w 0xbc000850d10ca 0x41a08001004e 0x29bc452801c804f 0x93c1f98435164a) (w 0x76000834f004e 0x2bb2013c0010269 0x22f2018c00101ae 0x2a1c58740338002))) (q (q (w 0x8bc43282d5004a 0xe941f488db05b2 0x211a012c1bd08da 0x940de814706aa) (w 0xde00081ca804b 0x35451182d704ad 0x42c4778995059e 0x131400784f08077)) (q (w 0x22417681df02a6 0x5b40108b2f00a2 0x1312010c001099a 0x58451182bf1632) (w 0x47c02784b50a5a 0x42c040803b0042 0x133401b80650936 0x39c41e40218002)))) (q (q (q (w 0x8cc010403d8002 0x742d8846d0bd6 0xdc032803d0556 0x310c2d98c408043) (w 0x8443a837f1866 0x25a438486d910ca 0x1dd43ab86890ca6 0x1cec39a87370e72)) (q (w 0x7414784bd0152 0x123432387748043 0xe1c1f98113086e 0xfcc39f8427035e) (w 0x26a01bc021049e 0xdc2f483f30226 0x109c0d7801d0b62 0x8412783f30e7e))) (q (q (w 0x31fa00ec033004a 0x2ddc121823f029e 0xb1411980050cf2 0x312010c3a101c6) (w 0x3143fc40258002 0x760178001003a 0x143c06d8d190299 0x163424d817f018e)) (q (w 0x4266816d096e 0x2a1c10e84d6806f 0x13446e89950e66 0x308426385210a5a) (w 0xdc07382ab05de 0x219424d858d099a 0xa3c3ba8127020a 0x741a788310ff2))))) (q (q (q (q (w 0x288a01bc00108da 0x42c08e815b05be 0x36a01ec0010242 0x5b4296811f15b6) (w 0x7444c8267002a 0xdc43280010a1a 0x39c00b40159082 0x2e42b8857b08ca)) (q (w 0x187431385cb00aa 0x5e0008121024e 0x33402588f301ed 0x13fc280859f04da) (w 0xdc3028c42806f 0x114c22684ff0622 0x7c420f803914ae 0x194c007403786fe))) (q (q (w 0x6bc387800901f2 0x146428b8c41150e 0x5c096806509ee 0x7c43be8757024e) (w 0x11b42f787f910ea 0x13dc00b40098002 0x2434287091882 0x17bc3ba8037069e)) (q (w 0x11b4002849d051e 0x7441887f910da 0x2104000887506fe 0x1fe2004c033002a) (w 0x2400e88310456 0x12d40db84b28013 0x5600e8170801f 0x2600083410011)))) (q (q (q (w 0x5600e80151061 0x29a00bc0010171 0x405d40378002 0x10600080e68073) (w 0x482021c001023d 0x402740458002 0x13e00081268097 0x2da028c0010255)) (q (w 0x409140538002 0x17600080ce80ab 0xd3a02fc0010161 0x40b640638002) (w 0x600082b280cf 0x8e0658c510045 0x36a034c009049d 0x74033805d0a5a))) (q (q (w 0x6f4018813f10ca 0x18c0cd850d0bca 0x43c02080108063 0x13341f6845f0e92) (w 0x5a02ec58d096e 0x228c155406d8252 0x155c24640738b1a 0x5fc00881831486)) (q (w 0x13341f68041001a 0x12dc674811300ba 0xeb40bd400d827e 0x34039803700a2) (w 0x126c266858d0226 0x16c409f83ed10ca 0x3bc021817e801b 0x33a428784d70676)))))) (q (q (q (q (q (w 0x44c0178865035e 0x15d450b82aa8023 0x16c18140378aee 0x3c3ab82bf0d2e) (w 0xdc02083d7096a 0x126c170836305da 0x1340468164801f 0x105400784c506d6)) (q (w 0xe1c2958461091a 0x15c42ba82110022 0x44c0178865099a 0x116c2a8848c801f) (w 0x33a400883cf070a 0xbc43284cd0936 0x74407e40438226 0x130c610836302ca))) (q (q (w 0x1362958461088e 0x133424d800d0086 0x10e089802f10ca 0x14ac04582ed11fd) (w 0x3c021405188c2 0x3e01780330eea 0x15c42ba82110021 0x1cb40f78bcc8023)) (q (w 0x9a409e85b70eae 0x5fc00b80c909ee 0x4402880370082 0xbc432859f0aee) (w 0x12c20180e88023 0x33a41e7852d01b6 0x1334033849b003a 0x1dd40078011009a)))) (q (q (q (w 0x1334147849b0226 0x3401788650066 0x3603480150062 0x3e431800b10e9) (w 0xbc3fc400d801a 0xa006c00d0023 0x2ac5a540158012 0x83c13682930c5e)) (q (w 0x21e2018c8f90622 0x1d2402a403782ba 0x126c22f801b021e 0x159c4a740418b1a) (w 0x223c147814f19a6 0x1043ba4043915a 0x54005806307da 0xbc432401580d2))) (q (q (w 0x123c0da80128083 0x117c1f686ff0036 0x17a4009c7750212 0x1a429a80410016) (w 0x5600680150b62 0x7e41db40419082 0x22b402188e31a3a 0x2fc13d859f0736)) (q (w 0x13613a826d017a 0x18cc0a781870be9 0xaa40b481030312 0x19fc32486950e06) (w 0x340f88009000a 0x1a6c110405584ea 0x1ad422a83cb03f2 0x154456804d11c6))))) (q (q (q (q (w 0xa3c2cf886d000a 0x3cc019800d04f6 0x744188015110e 0x13602080bd017e) (w 0x275c3c2823b0061 0x1a04292888f1122 0x167c621806b0cfe 0x183202ac1f1051e)) (q (w 0x1c0c154862502d2 0x1c8432486950d5e 0x7c400480050cfe 0x9542fd4009801a) (w 0x10c07180211a3a 0x1154004888f1116 0x9b413a804d0e4a 0xe6c147827b00aa))) (q (q (w 0x221c418886d01e6 0x54002801d0082 0x44017800d0066 0x16344734009804a) (w 0xfa41d2809d0ede 0x363b3876911b6 0xb64543801910c9 0x3600681bd1062)) (q (w 0x2402284431529 0x660138062802b 0x11940438a231329 0x91453f401d8716) (w 0x2b5c01e402180c6 0x9e027806512e6 0xf63be876316f9 0x7c46480570d1d)))) (q (q (q (w 0x53c155868112b6 0x2b4406680810552 0x19e4188826d0076 0x1bc391844908a6) (w 0x9c0318021048a 0x13c0328865003a 0x2a0443680050766 0xf43ab810b051e)) (q (w 0x1dd43fc885b058e 0x7e43a80330012 0x15b41cf848512dd 0x1aac1db8a9b0266) (w 0x239439988c91122 0x862cf82c7051e 0x39412680d302a5 0x20402582ab00e2))) (q (q (w 0x84224803b010a 0x18c2cf841f0b7a 0x194011801d004e 0x7c07f8775009e) (w 0xecc019803d0eae 0xb1c43687f9000a 0x76004887510b6 0x21c00382f101f1)) (q (w 0x1945558ad708ca 0x1dd43ab8105009e 0x1fe40228033007a 0x17bc03180090a6a) (w 0xb1c00e85350592 0x24427885b001a 0x1e0178841004a 0x5c00085150295)))))))) (q (q (q (q (q (w 0x542bd85830052 0x41400480450886 0xcc03188750eea 0x36003819b1062) (w 0xe402c82cb0055 0x196c30f84e30c2e 0x5605e89c10cb2 0xffc0b782e30061)) (q (w 0x83c12c8a9b054a 0x270400a826d15ee 0x1cd44b486770152 0x224439d8689033a) (w 0x167c22888e50e66 0x81c0364015851e 0x53c025896f02e6 0x55400a81b903c2))) (q (q (w 0x1c9432988910db2 0xa3c39d87330e72 0x216c1d9886d11ca 0x56004859f08a2) (w 0x5400ec0250ff1 0x360068033000e 0x7e418822b0039 0x36017800d000e)) (q (w 0x3429a85ef0031 0x36003819b1062 0xcc0068015000d 0xbc003801f003a) (w 0x360308007849e 0x216c004800b10a5 0x2ebc0d7400b8012 0x11c432801b19d2)))) (q (q (q (w 0x43422f802f07da 0x3c003802f0eea 0x83c0ea4015837a 0x22b45a5824311ba) (w 0x52a00cc28f111e 0x3bc0008017035a 0x8f43ba40018012 0x5e1e48007110e)) (q (w 0x227c44082691489 0x160c46884490002 0x13cc30a82ab091a 0x43401a8437057a) (w 0x2400383f30992 0xcc00b80630eea 0xaaa00dc28f002a 0x36c03b8cd100a2))) (q (q (w 0x203c07480ef01a6 0x138a00ec04b021a 0x194c00c817700b2 0x10544e786b90d5e) (w 0x6140f0814f003a 0x115435282790372 0x1c2ed8c750892 0x68413d8775051e)) (q (w 0x2194005839b0b3e 0x21b43fc801b1062 0x54019801700c6 0x53c55f40199036) (w 0x1f0c193803100a6 0x25940ce8a8318d2 0x19dc32988c91122 0x1cec39987350d12))))) (q (q (q (w 0x21b413d81a10032 0x18c005859f1036 0x20c41cd828f002e 0x5401987f90036) (w 0x160c0004015804a 0x3c01780148003 0x56004803e801f 0x43c065802d00bd)) (q (w 0x11b408683ed0006 0x1c00a800708be 0x2192001c77500c6 0x16c42f480070026) (w 0xc0de800f0a6a 0xf2401f4003805e 0x2600480070006 0x10dc089800109e5))) (q (q (w 0xfcc01b812504d2 0x2c23687f90012 0x3c00681f1000e 0x1245e54001805e) (w 0x148c03f873311ca 0x24c415682750a4a 0x10b4008828f024a 0x66c1cd859f09f2)) (q (w 0xcc0f8800b0302 0x14001800f0002 0x4a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have good : Claims4 f s2695335 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4083,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1224,(R u37 Z2291 37),Z3327⟩,⟨Z331,(R u78 Z1545 78),Z2469,Z3615⟩,⟨(R u32 Z797 32),(R (R u36 Z1841 36) u52 52),Z2768,Z3825⟩,⟨(R u92 Z1035 92),(R u36 Z2029 36),(R u121 Z2943 121),Z3985⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1293,Z2343,Z3424⟩,⟨Z404,(R u32 Z1614 32),Z2560,Z3661⟩,⟨(R u85 (R u65 Z862 65) 85),Z1905,Z2806,Z3873⟩,⟨(R u21 Z1083 21),(R u57 Z2076 57),(R u57 Z3111 57),Z4008⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4130 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1365 u28 28) u59 59),(R u78 Z2373 78),Z3496⟩,⟨(R (R Z533 u12 12) u15 15),(R u36 Z1723 36),Z2641,Z3721⟩,⟨Z927,Z1957,(R Z2883 u64 64),Z3900⟩,⟨(R u21 Z1140 21),(R (R Z2166 u74 74) u122 122),Z3186,Z4028⟩⟩,⟨⟨⟨Z173,(R Z4149 u51 51),Z173,Z173⟩,(R u85 Z1487 85),Z2417,Z3563⟩,⟨(R u78 Z707 78),Z1765,(R Z2697 u100 100),Z3773⟩,⟨Z981,(R u101 Z1996 101),Z2911,(R Z3965 u15 15)⟩,⟨(R u32 Z1187 32),(R Z2221 u75 75),Z3301,(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4087,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1239 57),(R u101 Z2313 101),Z3337⟩,⟨Z343,(R u32 Z1554 32),Z2481,Z3619⟩,⟨(R u78 Z807 78),(R u37 Z1873 37),Z2777,Z3829⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2046,(R u121 Z3028 121),Z3992⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4117 u51 51),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1311 u28 28) u58 58),Z2358,Z3430⟩,⟨(R u1 Z411 1),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z2567 u52 52) u58 58),Z3668⟩,⟨Z883,(R u37 Z1911 37),(R Z2829 u51 51),Z3877⟩,⟨(R u85 Z1105 85),(R u121 Z2100 121),(R u121 Z3137 121),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4135,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 (R u76 Z1428 76) 92),Z2382,Z3508⟩,⟨(R u92 (R u76 Z611 76) 92),(R u36 Z1727 36),Z2645,Z3739⟩,⟨Z931,(R u37 Z1961 37),Z2887,Z3905⟩,⟨(R u85 Z1156 85),Z2170,(R Z3205 u122 122),Z4032⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4154,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1500,(R Z2432 u127 127),Z3569⟩,⟨(R u78 (R Z720 u74 74) 78),Z1808,(R u37 (R u21 Z2716 21) 37),Z3778⟩,⟨Z989,(R u101 Z2000 101),(R u57 Z2926 57),(R Z3971 u15 15)⟩,⟨(R u32 Z1193 32),(R u76 Z2253 76),(R (R Z3312 u96 96) u127 127),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4091,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1251 57),(R u101 Z2322 101),Z3351⟩,⟨Z358,(R u63 (R u32 Z1562 32) 63),Z2485,Z3649⟩,⟨(R u78 (R u76 Z814 76) 78),(R u37 (R Z1888 u5 5) 37),Z2792,Z3833⟩,⟨(R u85 Z1065 85),Z2053,(R u121 Z3041 121),Z3998⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4121 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1339 u74 74) u122 122),(R u78 Z2365 78),Z3469⟩,⟨(R (R Z455 u74 74) u75 75),(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3708⟩,⟨Z898,(R u101 Z1933 101),Z2851,Z3881⟩,⟨(R u85 Z1110 85),Z2112,Z3158,Z4018⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4139,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 (R u76 Z1440 76) 92),(R u63 Z2388 63),Z3514⟩,⟨(R u78 Z645 78),Z1737,Z2677,Z3758⟩,⟨Z944,(R u37 Z1972 37),Z2893,Z3910⟩,⟨(R u85 Z1166 85),(R (R Z2194 u44 44) u59 59),(R Z3210 u122 122),Z4039⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4158,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u32 Z1511 32),Z2439,Z3575⟩,⟨Z754,(R Z1813 u100 100),(R u101 (R u85 Z2742 85) 101),Z3810⟩,⟨(R Z1010 u28 28),(R u36 Z2017 36),(R u121 Z2935 121),(R Z3975 u15 15)⟩,⟨(R u32 Z1200 32),Z2261,Z3317,(R Z4058 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4096,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1277 121),Z2332,Z3385⟩,⟨Z400,Z1596,(R Z2511 u51 51),Z3654⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),Z2797,Z3854⟩,⟨Z1076,Z2064,(R u92 Z3097 92),Z4002⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4126 u51 51),(R Z87 u74 74),(R Z87 u74 74)⟩,Z1355,Z2369,Z3473⟩,⟨(R (R Z481 u12 12) u14 14),(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122),Z3715⟩,⟨Z906,(R u101 Z1937 101),Z2863,Z3885⟩,⟨Z1129,(R (R Z2140 u44 44) u58 58),(R (R Z3181 u58 58) u64 64),Z4024⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4144,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1470,Z2409,Z3521⟩,⟨Z660,Z1758,Z2684,Z3762⟩,⟨Z969,(R u101 Z1986 101),Z2906,Z3916⟩,⟨(R u85 Z1170 85),Z2217,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z4043 u51 51)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z4165 u60 60),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u78 Z1532 78),(R (R Z2460 u44 44) u64 64),Z3589⟩,⟨(R Z772 u75 75),(R u36 Z1825 36),Z2764,Z3817⟩,⟨(R (R Z1015 u28 28) u52 52),(R u36 Z2024 36),(R u121 Z2939 121),Z3981⟩,⟨Z1215,(R Z2270 u100 100),Z3322,(R Z4062 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4084,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1227,Z2299,Z3328⟩,⟨Z332,(R u78 Z1546 78),Z2470,Z3616⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2770,Z3826⟩,⟨Z1038,(R u36 Z2030 36),(R u121 Z2944 121),Z3986⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4114,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1294,Z2346,Z3425⟩,⟨Z405,(R u32 Z1620 32),(R (R Z2562 u52 52) u58 58),Z3663⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1907 37),(R u63 Z2814 63),Z3874⟩,⟨(R u21 Z1085 21),(R u57 Z2080 57),(R u57 Z3112 57),Z4009⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4131,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1366 u28 28) u59 59),(R u78 Z2374 78),Z3500⟩,⟨(R (R Z534 u12 12) u15 15),(R u36 Z1724 36),Z2642,Z3722⟩,⟨Z928,Z1958,(R (R Z2884 u52 52) u64 64),Z3901⟩,⟨(R u21 Z1142 21),(R (R Z2167 u74 74) u122 122),Z3192,Z4029⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4150 u51 51),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1490 85),Z2421,Z3564⟩,⟨(R u78 Z717 78),(R u36 Z1770 36),(R Z2698 u100 100),Z3774⟩,⟨Z982,(R u101 Z1997 101),(R u57 Z2923 57),(R Z3967 u15 15)⟩,⟨Z1189,(R Z2222 u75 75),Z3302,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4088,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1242 57),(R u101 Z2316 101),Z3338⟩,⟨Z344,(R u63 (R u32 Z1557 32) 63),Z2482,Z3620⟩,⟨(R u76 Z808 76),(R u37 Z1876 37),Z2778,Z3830⟩,⟨(R u85 Z1060 85),Z2047,(R u121 Z3029 121),Z3995⟩⟩,⟨⟨⟨Z61,Z4118,Z61,Z61⟩,(R (R Z1312 u28 28) u58 58),(R u78 Z2359 78),Z3441⟩,⟨(R u1 Z417 1),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2579,Z3670⟩,⟨Z894,(R u37 Z1913 37),Z2838,Z3878⟩,⟨(R u85 Z1107 85),(R u121 Z2102 121),(R u121 Z3138 121),Z4013⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4136,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 (R u76 Z1430 76) 92),Z2383,Z3509⟩,⟨(R u76 (R (R Z613 u74 74) u75 75) 76),(R u36 Z1728 36),Z2646,Z3746⟩,⟨Z932,(R u37 Z1969 37),Z2888,Z3907⟩,⟨(R u85 Z1157 85),Z2188,(R Z3206 u122 122),Z4034⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4155,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u32 Z1501 32),(R Z2434 u127 127),Z3570⟩,⟨(R u78 Z721 78),Z1809,(R u37 (R u21 Z2719 21) 37),Z3780⟩,⟨Z990,Z2009,(R u57 Z2927 57),(R Z3972 u15 15)⟩,⟨Z1195,Z2255,(R (R Z3313 u96 96) u127 127),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4092,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1268 121),Z2325,Z3352⟩,⟨Z370,(R u63 Z1566 63),Z2486,Z3651⟩,⟨(R u78 (R u76 Z816 76) 78),(R u101 Z1889 101),Z2793,Z3835⟩,⟨(R u85 Z1066 85),Z2057,(R u92 Z3087 92),Z3999⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4122,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1341,Z2366,Z3470⟩,⟨Z469,(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3710⟩,⟨Z899,(R u101 Z1934 101),(R Z2856 u127 127),Z3882⟩,⟨(R u85 Z1111 85),Z2117,Z3178,Z4020⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4141 u51 51),(R Z139 u75 75),(R Z139 u75 75)⟩,(R (R u92 Z1442 92) u96 96),(R u63 Z2390 63),Z3515⟩,⟨(R u78 Z647 78),Z1755,Z2678,Z3759⟩,⟨Z953,(R u37 Z1974 37),Z2896,(R Z3911 u51 51)⟩,⟨(R u85 Z1167 85),(R (R Z2195 u44 44) u59 59),(R u63 Z3225 63),Z4040⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4159,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u32 Z1513 32),Z2444,Z3577⟩,⟨Z764,(R Z1814 u100 100),(R u101 (R u85 Z2745 85) 101),Z3811⟩,⟨(R (R Z1011 u28 28) u52 52),Z2019,(R u121 Z2936 121),(R Z3977 u15 15)⟩,⟨Z1201,(R u76 Z2262 76),Z3318,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4097 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1280 121),Z2335,Z3399⟩,⟨Z401,(R (R Z1601 u96 96) u127 127),(R u121 Z2516 121),Z3656⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),Z2798,Z3861⟩,⟨(R u21 Z1077 21),(R u57 Z2067 57),(R Z3099 u122 122),(R Z4003 u51 51)⟩⟩,⟨⟨⟨Z88,Z4127,Z88,Z88⟩,Z1358,(R u78 Z2370 78),Z3475⟩,⟨(R (R Z482 u12 12) u14 14),(R u101 (R u65 Z1703 65) 101),Z2630,Z3716⟩,⟨Z921,(R u101 Z1938 101),Z2869,Z3886⟩,⟨(R u21 Z1130 21),(R (R Z2141 u44 44) u58 58),(R Z3182 u64 64),Z4025⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4145 u60 60),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1475 85),Z2412,Z3524⟩,⟨(R Z670 u69 69),(R Z1760 u100 100),Z2686,Z3763⟩,⟨Z972,(R u101 Z1987 101),Z2907,(R Z3962 u15 15)⟩,⟨(R u85 Z1171 85),(R Z2218 u75 75),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4044⟩⟩,⟨⟨(R u78 Z293 78),Z1533,(R (R Z2461 u44 44) u64 64),Z3591⟩,⟨(R Z773 u75 75),(R u36 Z1831 36),Z2765,Z3820⟩,⟨(R u92 Z1020 92),Z2025,(R u121 Z2940 121),Z3982⟩,⟨Z1218,Z2276,Z3323,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4085,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1230 u96 96),(R u101 Z2304 101),Z3331⟩,⟨Z334,(R Z1548 u96 96),Z2472,Z3617⟩,⟨(R u78 (R u76 Z804 76) 78),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2771,Z3827⟩,⟨(R u21 Z1044 21),Z2031,(R (R u121 Z2945 121) u122 122),Z3989⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4115,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1305,(R Z2353 u14 14),Z3427⟩,⟨Z406,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2563 u52 52) u58 58),Z3665⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1908 37),(R u63 Z2815 63),Z3875⟩,⟨(R u85 Z1103 85),(R u121 Z2093 121),(R u63 (R u57 Z3117 57) 63),Z4010⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4133,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1393 u75 75),(R u78 Z2375 78),Z3501⟩,⟨(R u92 (R u76 Z608 76) 92),(R u36 Z1725 36),Z2643,Z3724⟩,⟨Z929,(R u37 Z1959 37),(R (R Z2885 u52 52) u64 64),Z3902⟩,⟨(R u21 Z1144 21),(R (R Z2168 u74 74) u122 122),Z3198,Z4030⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4151 u51 51) u60 60),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1493 85),Z2426,Z3566⟩,⟨(R u78 (R Z718 u74 74) 78),(R u36 Z1774 36),(R Z2699 u100 100),Z3775⟩,⟨Z983,(R u101 Z1998 101),(R u57 Z2924 57),(R Z3968 u15 15)⟩,⟨(R u32 Z1190 32),Z2250,Z3304,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4089 u51 51),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1245 57),(R u101 Z2317 101),Z3339⟩,⟨Z346,(R u32 Z1558 32),Z2483,Z3635⟩,⟨(R u76 Z810 76),(R u37 Z1879 37),Z2790,Z3831⟩,⟨(R u85 Z1061 85),Z2051,(R u121 Z3039 121),Z3996⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4119,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1314 u28 28) u58 58),Z2361,Z3447⟩,⟨(R u65 Z449 65),Z1659,Z2580,Z3680⟩,⟨Z896,(R u37 Z1915 37),Z2839,Z3879⟩,⟨(R u85 Z1108 85),(R u121 Z2106 121),(R u121 Z3150 121),Z4014⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4137,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u92 (R u76 Z1434 76) 92),(R u63 Z2385 63),Z3510⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1729,Z2674,Z3749⟩,⟨Z936,(R u37 Z1970 37),Z2889,Z3908⟩,⟨(R u85 Z1158 85),(R (R Z2191 u44 44) u59 59),(R Z3207 u122 122),Z4036⟩⟩,⟨⟨⟨Z247,(R Z4156 u60 60),Z247,Z247⟩,(R u32 Z1504 32),Z2435,Z3572⟩,⟨(R u78 (R Z722 u74 74) 78),Z1810,(R u37 (R u21 Z2720 21) 37),Z3782⟩,⟨Z992,Z2011,(R u57 Z2928 57),(R Z3973 u15 15)⟩,⟨(R u32 Z1197 32),(R u76 Z2256 76),(R (R Z3314 u96 96) u127 127),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4093,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1271 121),Z2329,Z3359⟩,⟨Z379,(R u63 Z1571 63),Z2487,Z3652⟩,⟨(R u78 Z818 78),(R u101 Z1890 101),Z2794,Z3837⟩,⟨(R u85 Z1068 85),(R Z2058 u100 100),(R u92 Z3088 92),Z4000⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4124,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1352,Z2367,Z3471⟩,⟨Z479,(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122),Z3712⟩,⟨Z901,(R u101 Z1935 101),Z2859,Z3883⟩,⟨(R u85 Z1112 85),Z2135,(R (R Z3179 u58 58) u64 64),Z4021⟩⟩,⟨⟨⟨Z141,Z4142,Z141,Z141⟩,(R u21 Z1449 21),(R u63 Z2394 63),Z3517⟩,⟨(R u78 Z648 78),Z1756,Z2680,Z3760⟩,⟨(R Z959 u51 51),Z1983,Z2897,Z3914⟩,⟨(R u85 Z1168 85),Z2201,(R u63 Z3231 63),Z4041⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z4162 u60 60),(R u78 Z288 78),(R u78 Z288 78)⟩,(R u32 Z1515 32),(R (R Z2456 u44 44) u64 64),Z3578⟩,⟨Z765,(R u36 Z1819 36),(R u101 (R u85 Z2746 85) 101),Z3813⟩,⟨(R (R Z1013 u28 28) u52 52),(R u36 Z2022 36),(R u121 Z2937 121),(R (R Z3978 u15 15) u60 60)⟩,⟨(R u32 Z1202 32),(R u76 Z2265 76),Z3319,Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4098 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1282,Z2340,Z3412⟩,⟨Z402,(R u32 Z1608 32),Z2541,Z3658⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),Z2802,Z3866⟩,⟨(R u21 Z1080 21),(R u57 Z2070 57),Z3105,(R Z4004 u51 51)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4128,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1363 u28 28) u59 59),(R u78 Z2371 78),Z3488⟩,⟨Z528,(R u101 (R u65 Z1704 65) 101),Z2636,Z3718⟩,⟨Z922,(R u101 Z1939 101),(R (R Z2880 u52 52) u64 64),(R Z3897 u15 15)⟩,⟨(R u21 Z1131 21),(R (R Z2143 u44 44) u58 58),(R Z3183 u58 58),Z4026⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4146,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1481 85),Z2413,Z3525⟩,⟨(R u78 Z700 78),(R Z1761 u100 100),Z2691,Z3764⟩,⟨Z979,(R u101 Z1988 101),Z2908,(R Z3963 u15 15)⟩,⟨Z1180,(R Z2219 u75 75),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4045⟩⟩,⟨⟨(R Z296 u69 69),(R u78 Z1536 78),Z2464,Z3613⟩,⟨(R Z775 u75 75),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2766,Z3821⟩,⟨(R u92 Z1023 92),Z2027,(R u121 Z2941 121),Z3983⟩,⟨Z1220,(R u37 Z2278 37),Z3325,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4086,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1235,(R u101 Z2311 101),Z3333⟩,⟨Z335,Z1553,Z2478,Z3618⟩,⟨(R u78 Z805 78),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2776,Z3828⟩,⟨(R u21 Z1046 21),Z2045,(R u121 Z3027 121),Z3991⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4116,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1310 u28 28) u58 58),Z2356,Z3428⟩,⟨(R u1 Z408 1),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R Z2565 u52 52) u58 58),Z3666⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1910 37),(R u63 Z2826 63),Z3876⟩,⟨(R u85 Z1104 85),(R u121 Z2096 121),(R u63 (R u57 Z3118 57) 63),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4134 u51 51),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 (R u76 Z1423 76) 92),Z2376,Z3505⟩,⟨(R u92 (R u76 Z610 76) 92),(R u36 Z1726 36),Z2644,Z3737⟩,⟨Z930,(R u37 Z1960 37),Z2886,Z3904⟩,⟨Z1154,(R (R Z2169 u74 74) u122 122),Z3199,(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4152 u51 51),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1496,(R Z2429 u127 127),Z3568⟩,⟨(R u78 (R Z719 u74 74) 78),(R Z1791 u51 51),(R u37 (R u21 Z2710 21) 37),Z3776⟩,⟨Z985,(R u101 Z1999 101),(R u57 Z2925 57),(R Z3970 u15 15)⟩,⟨(R u32 Z1191 32),Z2252,Z3307,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4090 u51 51),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1248 57),(R u101 Z2320 101),Z3341⟩,⟨(R Z349 u69 69),(R u63 (R u32 Z1560 32) 63),Z2484,Z3644⟩,⟨Z812,(R u37 Z1885 37),Z2791,Z3832⟩,⟨(R u85 Z1062 85),Z2052,(R u121 Z3040 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4120,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1325 92),(R u78 Z2362 78),Z3449⟩,⟨(R u65 Z450 65),(R u37 (R u1 Z1666 1) 37),Z2586,Z3707⟩,⟨Z897,(R u101 Z1932 101),Z2842,Z3880⟩,⟨(R u85 Z1109 85),(R u121 Z2109 121),(R Z3155 u127 127),Z4017⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4138 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 (R u76 Z1436 76) 92),Z2387,Z3512⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1732,Z2675,Z3756⟩,⟨Z941,(R u37 Z1971 37),Z2890,Z3909⟩,⟨(R u85 Z1159 85),(R (R Z2193 u44 44) u59 59),(R Z3209 u122 122),Z4037⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),(R Z4157 u60 60),(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1507,Z2437,Z3574⟩,⟨(R u78 (R Z723 u74 74) 78),Z1811,(R u101 (R u85 Z2736 85) 101),Z3783⟩,⟨Z995,(R u36 Z2016 36),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z3974 u15 15) u51 51)⟩,⟨(R u32 Z1199 32),(R u76 Z2259 76),(R (R Z3315 u96 96) u127 127),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4095,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1274 121),Z2330,Z3378⟩,⟨Z392,Z1591,Z2488,Z3653⟩,⟨(R u76 Z821 76),(R u101 Z1891 101),Z2796,Z3840⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2060 u100 100),(R u92 Z3096 92),Z4001⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4125,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1353,(R u78 Z2368 78),Z3472⟩,⟨(R (R Z480 u12 12) u14 14),(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122),Z3713⟩,⟨Z903,(R u101 Z1936 101),Z2862,Z3884⟩,⟨Z1128,(R (R Z2138 u44 44) u58 58),(R (R Z3180 u58 58) u64 64),Z4023⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4143,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1456 21),(R u63 Z2399 63),Z3519⟩,⟨(R u78 Z651 78),Z1757,Z2682,Z3761⟩,⟨(R Z962 u51 51),(R u101 Z1985 101),Z2899,(R Z3915 u60 60)⟩,⟨(R u85 Z1169 85),Z2207,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4042⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4163,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1518,(R (R Z2458 u44 44) u64 64),Z3579⟩,⟨(R Z771 u75 75),(R u36 Z1822 36),Z2753,Z3816⟩,⟨(R (R Z1014 u28 28) u52 52),(R u36 Z2023 36),(R u121 Z2938 121),(R Z3979 u15 15)⟩,⟨Z1214,(R u76 Z2268 76),Z3321,Z4061⟩⟩⟩,⟨⟨⟨⟨Z35,Z4099,Z35,Z35⟩,Z1288,Z2341,Z3415⟩,⟨Z403,(R u32 Z1609 32),Z2548,Z3660⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R Z1904 u69 69) 101),Z2803,Z3868⟩,⟨(R u21 Z1081 21),(R u57 Z2074 57),(R u63 (R u57 Z3106 57) 63),Z4007⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4129,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1364 u28 28) u59 59),Z2372,Z3495⟩,⟨Z532,Z1712,Z2639,Z3719⟩,⟨Z924,(R u101 Z1941 101),(R (R Z2881 u52 52) u64 64),Z3899⟩,⟨(R u21 Z1133 21),(R Z2164 u122 122),(R (R Z3184 u58 58) u64 64),(R Z4027 u51 51)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4148 u51 51),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1484 85),Z2415,Z3540⟩,⟨(R u78 Z705 78),(R Z1762 u100 100),(R Z2696 u100 100),Z3769⟩,⟨Z980,(R u101 Z1995 101),Z2910,(R Z3964 u15 15)⟩,⟨Z1182,(R Z2220 u75 75),(R u63 (R Z3237 u59 59) 63),Z4046⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R u78 Z1543 78),Z2467,Z3614⟩,⟨Z777,(R (R u36 Z1840 36) u44 44),Z2767,Z3823⟩,⟨(R u92 Z1029 92),(R u36 Z2028 36),(R u121 Z2942 121),Z3984⟩,⟨Z1221,(R u37 Z2285 37),Z3326,Z4082⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
