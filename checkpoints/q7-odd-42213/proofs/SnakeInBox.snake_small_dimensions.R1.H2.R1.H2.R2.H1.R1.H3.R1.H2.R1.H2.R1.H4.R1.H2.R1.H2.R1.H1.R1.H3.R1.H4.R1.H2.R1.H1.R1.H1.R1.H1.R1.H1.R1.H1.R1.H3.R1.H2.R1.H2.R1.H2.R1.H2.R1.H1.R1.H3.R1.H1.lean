import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2696055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138552827412566) (lf 57349) (lf 57349)) (lf 1417379) (lf 62128917192781) (lf 3260675)) (node (lf 9731940485) (lf 132503030800529) (lf 794703) (lf 3440961)) (node (lf 118209782210711) (lf 12819341499) (lf 893035) (lf 3408241)) (node (lf 125905692598437) (lf 5839052807) (lf 9445818464107210014896) (lf 15033720928))) (node (node (node (lf 4630585349) (lf 131956831289446) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 1728595) (lf 3277079)) (node (lf 113811198828687) (lf 6863008549520194945170) (lf 6913040483) (lf 3490121)) (node (lf 981886983952621714) (lf 68723570810925) (lf 110016382146554406048989228) (lf 3506557)) (node (lf 30239724199943) (lf 1477224662940811272) (lf 1859763) (lf 100066832859176))) (node (node (lf 1543577607) (lf 7449468967) (lf 14094467220) (lf 3408169)) (node (lf 1812127763) (lf 846777897163571348) (lf 1062975421309026468) (lf 3539287)) (node (lf 7010483411371519295630) (lf 4228341815) (lf 7584211047) (lf 123154966773776)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 1007675) (lf 126455917625396))) (node (node (lf 1122313) (lf 7583703087) (lf 136354476007638) (lf 3473717)) (node (lf 1482901) (lf 855785096552530086) (lf 1071984270166769830) (lf 3506533)) (node (lf 1368227) (lf 1728707) (lf 62129856946225) (lf 1294443)) (node (lf 101716705222823) (lf 5436465167) (lf 140754468831420) (lf 14362894422)))) (node (node (node (node (lf 1106053) (lf 15772418144) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 7583965201) (lf 3350935)) (node (lf 11610988677) (lf 1466419) (lf 6510321745) (lf 3547567)) (node (lf 963870386419851410) (lf 12819325083) (lf 1941739) (lf 3506545)) (node (lf 125906229502117) (lf 127008023109831) (lf 9445818463007429755056) (lf 15436374118))) (node (node (node (lf 78582687194285503361908741) (lf 16108052592) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12684992677) (lf 1761491) (lf 3408153)) (node (lf 10035389090457605750792) (lf 1387141674136125460) (lf 59930162274341) (lf 3244363)) (node (lf 12684845197) (lf 16980091067) (lf 132507057823949) (lf 3408255)) (node (lf 88859811084653856798556166) (lf 745549) (lf 141303956185273) (lf 125355600674856))) (node (node (lf 4764917767) (lf 12819243183) (lf 5839052823) (lf 3522857)) (node (lf 10403111059) (lf 1499191) (lf 1612349146651181126) (lf 3318163)) (node (lf 855771900802154638) (lf 105015844192430) (lf 7584210991) (lf 131951059927056)) (node (lf 1384489) (lf 7315497029) (lf 1135045110511911098) (lf 16644472884))) (node (node (lf 2751537157) (lf 7583703085) (lf 137453652033690) (lf 3408183)) (node (lf 5838659603) (lf 855784546461073558) (lf 128108608659625) (lf 3424615)) (node (lf 29140078370853) (lf 5167947781) (lf 1657386792661942320) (lf 16912728188)) (node (lf 128105521225897) (lf 16040730831) (lf 141304224751841) (lf 1597547)))) (node (node (node (node (lf 1204359) (lf 126459138850916) (lf 1204359) (lf 1204359)) (lf 1053944579064430754) (lf 132505178595473) (lf 3514795)) (node (lf 1216014783430647814) (lf 3959873587) (lf 141302345441441) (lf 3342661)) (node (lf 153933104447496) (lf 9224227824150620029082) (lf 1941613) (lf 3449251)) (node (lf 8412526037914533249156) (lf 1035945575865442498) (lf 811091) (lf 1925283))) (node (node (node (lf 13221568645) (lf 16913358972) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 14430134419) (lf 3522841)) (node (lf 97317584773257) (lf 103916265447603) (lf 1603340847750348836) (lf 3490125)) (node (lf 103364831690900) (lf 16980091053) (lf 139104127590605) (lf 3539327)) (node (lf 127005338443943) (lf 1794253) (lf 140754200363192) (lf 131952670539816))) (node (node (lf 11208302727) (lf 11745419407) (lf 118761685926038) (lf 3260715)) (node (lf 3556941843) (lf 1396149973036711958) (lf 131407277777095) (lf 3473761)) (node (lf 123705863954577) (lf 4228358193) (lf 132507192058063) (lf 1335454)) (node (lf 10920688686960707141640) (lf 15906513101) (lf 1711436586065559612) (lf 123157516910646))) (node (node (lf 2751602697) (lf 7583703057) (lf 1567305453124927564) (lf 3522871)) (node (lf 47832446984211) (lf 136901614280873) (lf 136905372803301) (lf 3178861)) (node (lf 55528088969221) (lf 13758931077) (lf 132507192107185) (lf 12080930868)) (node (lf 8560118005452542083208) (lf 16040714383) (lf 141304157634784) (lf 16913031292)))) (node (node (node (node (lf 1597587) (lf 16644866148) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 132506252353681) (lf 3440913)) (node (lf 113811198713999) (lf 12148170899) (lf 140752589553824) (lf 3375433)) (node (lf 10671579283) (lf 68723570860085) (lf 68727060930637) (lf 3391869)) (node (lf 56628003282983) (lf 5436399685) (lf 2056419) (lf 2031779))) (node (node (lf 13221666949) (lf 3288719399) (lf 14564237461) (lf 3211559)) (node (lf 7674638256168252850316) (lf 103916265447589) (lf 130307497435301) (lf 3408215)) (node (lf 105014166282395) (lf 516155) (lf 8855504637150434525356) (lf 98965710602256)) (node (lf 100617059360903) (lf 1794243) (lf 2056315) (lf 13087703092))) (node (node (lf 11208417415) (lf 8781505959783715618958) (lf 15101272279) (lf 3211569)) (node (lf 1220755) (lf 101717107957927) (lf 131407143297191) (lf 3375461)) (node (lf 319523) (lf 21475344432) (lf 1080995317913600174) (lf 14362591318)) (node (lf 1333091880732491784) (lf 1062963875027648652) (lf 140754468946156) (lf 15772074038))) (node (node (lf 92368171745412) (lf 132503030849681) (lf 6510305367) (lf 3309885)) (node (lf 118208171532435) (lf 136351858458792) (lf 1080992019110461608) (lf 3285391)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 132507057660081) (lf 1597603)) (node (lf 368675) (lf 7583965263) (lf 3187075) (lf 14362173526))))) (node (node (node (node (node (lf 155653) (lf 125359358771296) (lf 155653) (lf 155653)) (lf 1532077) (lf 53331750395921) (lf 3293443)) (node (lf 112709673787525) (lf 797232803100295312) (lf 745559) (lf 3473729)) (node (lf 118209782145159) (lf 12685107379) (lf 909419) (lf 3441009)) (node (lf 99517145063557) (lf 6912794631) (lf 8892402629997261095088) (lf 15301640227))) (node (node (node (lf 2483200005) (lf 16644882534) (lf 2483200005) (lf 2483200005)) (lf 12685025453) (lf 6107619411) (lf 3293463)) (node (lf 927837190414786694) (lf 1482805) (lf 15504023779) (lf 3539273)) (node (lf 10805797013) (lf 11658900734477227950124) (lf 110016824881924623630434348) (lf 3539325)) (node (lf 56628540203047) (lf 180324605132808) (lf 1728691) (lf 13087604776))) (node (node (lf 2617319431) (lf 4228243471) (lf 14497120404) (lf 3424553)) (node (lf 10134659219) (lf 828761849185206420) (lf 1062977070777794724) (lf 3178845)) (node (lf 720663361889681550) (lf 4228309039) (lf 62129856897103) (lf 125353990062096)) (node (lf 8486322024707362447522) (lf 7315529805) (lf 16980599003) (lf 12080472116))) (node (node (lf 2751537159) (lf 3288703017) (lf 1794139) (lf 3506485)) (node (lf 12147925125) (lf 855785096552530070) (lf 1071983720075411622) (lf 3539301)) (node (lf 1466531) (lf 1859779) (lf 1657386792662171728) (lf 1925278)) (node (lf 97318121824393) (lf 647239) (lf 909375) (lf 15033983072)))) (node (node (node (node (lf 1204357) (lf 131956428636256) (lf 1204357) (lf 1204357)) (lf 1925295) (lf 101553901350691461298487312) (lf 3416479)) (node (lf 13758472325) (lf 3691421747) (lf 193520556802128) (lf 3178821)) (node (lf 1543675913) (lf 16845889723) (lf 1958123) (lf 3539313)) (node (lf 125906229436549) (lf 118211393151111) (lf 1007715) (lf 876579))) (node (node (node (lf 9463472261) (lf 2031723) (lf 9463472261) (lf 9463472261)) (lf 11611185293) (lf 1794259) (lf 3424537)) (node (lf 10035389090457605734408) (lf 1387137825643986964) (lf 1603340847750594628) (lf 3260747)) (node (lf 12684894357) (lf 12685058221) (lf 132507057823917) (lf 3441023)) (node (lf 88859811120685952352403462) (lf 1486246157188972620) (lf 141303956054201) (lf 126455112319016))) (node (node (lf 4765048839) (lf 11879702671) (lf 1540278906820018198) (lf 3162411)) (node (lf 14161207443) (lf 34638307680295) (lf 1612349146651181094) (lf 3375457)) (node (lf 855771350710796430) (lf 105015844192414) (lf 7449927759) (lf 16644177936)) (node (lf 26940786663461) (lf 7315628109) (lf 2072701) (lf 138550545711156))) (node (node (lf 73733) (lf 3288670225) (lf 68725987057755) (lf 3424567)) (node (lf 3691175943) (lf 101717107974313) (lf 136905372803303) (lf 3457383)) (node (lf 55528357437477) (lf 6778560517) (lf 1657386792527724592) (lf 11274616867)) (node (lf 6789194545579406164104) (lf 14027448463) (lf 141304224686305) (lf 1925315)))) (node (node (node (node (lf 1335431) (lf 15301697636) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 132506252353741) (lf 3547567)) (node (lf 87420906365063) (lf 3691405331) (lf 140752589619408) (lf 3227975)) (node (lf 18790662152) (lf 1548349) (lf 68727060930661) (lf 3187075)) (node (lf 8412526040113556504708) (lf 963883583311200390) (lf 811059) (lf 16107044899))) (node (node (node (lf 11074117765) (lf 16644964464) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 14698569875) (lf 3326235)) (node (lf 6493974569610265067656) (lf 101716973740197) (lf 130307766132933) (lf 3178833)) (node (lf 103364831690892) (lf 1135011022429913260) (lf 139104127590573) (lf 10604380176)) (node (lf 100616656707719) (lf 1695939) (lf 140754200232120) (lf 16644374568))) (node (node (lf 13355786375) (lf 16040452263) (lf 972895731106496662) (lf 3309867)) (node (lf 3556941829) (lf 1396146124410372118) (lf 131407277777063) (lf 3490145)) (node (lf 15100813457) (lf 175926021685296) (lf 132507192058031) (lf 11275583528)) (node (lf 1333091880732508196) (lf 15906480325) (lf 14020088513050138345532) (lf 125356540198966))) (node (node (lf 335881) (lf 91882494582086001678942224) (lf 1567320846489067610) (lf 3359035)) (node (lf 47832446984199) (lf 101717040857256) (lf 132506789388457) (lf 3309933)) (node (lf 55528894341157) (lf 125907840311429) (lf 141303419363505) (lf 12214255651)) (node (lf 8560118009301034123400) (lf 1071971074416623758) (lf 141304157569248) (lf 123159664394326)))) (node (node (node (node (lf 873787397950718084) (lf 138553766936676) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094009381) (lf 1080987069898670284) (lf 3457297)) (node (lf 96217938911367) (lf 12550856883) (lf 1153045214162190496) (lf 3408201)) (node (lf 12550660251) (lf 4094074925) (lf 68727060930605) (lf 3416479)) (node (lf 30239321546759) (lf 4765294601) (lf 2056403) (lf 16912449571))) (node (node (lf 13221798021) (lf 4228259887) (lf 14497235140) (lf 3227943)) (node (lf 7674638256168252850312) (lf 103916265447573) (lf 1062977070778040516) (lf 3424599)) (node (lf 105014166282391) (lf 4228309039) (lf 9298240007368015970476) (lf 100065222246416)) (node (lf 127005875364007) (lf 1053962173398220994) (lf 1024123) (lf 117659824472116))) (node (node (lf 13355901063) (lf 1450033) (lf 16711885015) (lf 3375413)) (node (lf 12147925139) (lf 101717107957911) (lf 1071984270166999238) (lf 3391845)) (node (lf 417827) (lf 21475328048) (lf 1076488969238724782) (lf 15033679968)) (node (lf 97318121824421) (lf 1695823) (lf 1153060609606910140) (lf 131953610063926))) (node (node (lf 92368641532038) (lf 97318390276241) (lf 794715) (lf 3350935)) (node (lf 118209782145171) (lf 4228358203) (lf 1117024664621465768) (lf 3309935)) (node (lf 88255274414894044026257412) (lf 5839118407) (lf 141303419314353) (lf 14362001443)) (node (lf 483363) (lf 62128917192783) (lf 3195139) (lf 15772336214))))) (node (node (node (node (node (lf 155655) (lf 126458870415456) (lf 155655) (lf 155655)) (lf 1925293) (lf 7584096337) (lf 3318163)) (node (lf 11611021453) (lf 1080961229026328744) (lf 712783) (lf 3506497)) (node (lf 819742003734659206) (lf 12685107355) (lf 876643) (lf 3457393)) (node (lf 125906229469349) (lf 56630687883271) (lf 9445818464107209818288) (lf 15302156388))) (node (node (node (lf 4630683653) (lf 138553901154406) (lf 4630683653) (lf 4630683653)) (lf 11879686285) (lf 5839151123) (lf 3326231)) (node (lf 927837191354310790) (lf 33538661720085) (lf 8634112179769926238370) (lf 3162443)) (node (lf 12684894363) (lf 12685107381) (lf 110016824868412175078228012) (lf 3359103)) (node (lf 56628540137479) (lf 180325276237832) (lf 137454121795762) (lf 117659019165736))) (node (node (lf 4764803079) (lf 7449600047) (lf 1761367) (lf 3457321)) (node (lf 12013707411) (lf 846776247694688404) (lf 1892455) (lf 3277149)) (node (lf 855771900802187414) (lf 105015911309471) (lf 62129856897071) (lf 126453501706256)) (node (lf 8486285992611741450374) (lf 5436448781) (lf 16980598971) (lf 15772057652))) (node (node (lf 73735) (lf 62125695672361) (lf 761947) (lf 3522869)) (node (lf 1237015) (lf 828762948696850582) (lf 132506789404901) (lf 3359079)) (node (lf 1859747) (lf 1613893) (lf 1657386792662171696) (lf 16107421808)) (node (lf 128104984289447) (lf 909391) (lf 210014909087806) (lf 15302418532)))) (node (node (node (node (lf 1335429) (lf 16644833376) (lf 1335429) (lf 1335429)) (lf 1532067) (lf 132506252353743) (lf 3449251)) (node (lf 13758734477) (lf 3959857203) (lf 141302345441489) (lf 3227973)) (node (lf 153933104447496) (lf 12550824091) (lf 1925347) (lf 3359091)) (node (lf 6641602578041397330052) (lf 127007486173319) (lf 1007699) (lf 1925155))) (node (node (node (lf 10000343173) (lf 2031851) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 1728659) (lf 3473689)) (node (lf 97316510998665) (lf 11363464594523139899412) (lf 1603340847750594596) (lf 3293515)) (node (lf 846764701211852940) (lf 139100905971885) (lf 139104396091597) (lf 3473791)) (node (lf 100617059377319) (lf 1695949) (lf 136904835801273) (lf 11275165736))) (node (node (lf 9597689991) (lf 16040468655) (lf 119311441649815) (lf 3195179)) (node (lf 7748434236364146507923) (lf 34638307581975) (lf 1612345298024710182) (lf 3408225)) (node (lf 10805829777) (lf 105015844126878) (lf 7449927727) (lf 138548129792016)) (node (lf 26940786663433) (lf 100344827939109294114897932) (lf 1711436586065690716) (lf 13087719478))) (node (node (lf 2751602697) (lf 7583703081) (lf 68725987057741) (lf 3473719)) (node (lf 5838659591) (lf 136901614297269) (lf 132506789404841) (lf 3506535)) (node (lf 29139809902597) (lf 1459221259950268420) (lf 141303419363565) (lf 11275624488)) (node (lf 8560118009301034123428) (lf 16040714439) (lf 141303956250849) (lf 16107724912)))) (node (node (node (node (lf 1597575) (lf 15772450916) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 123709085556881) (lf 3383707)) (node (lf 96217938927759) (lf 12282405043) (lf 123709555343520) (lf 3293511)) (node (lf 18790645768) (lf 4094124085) (lf 62129722662989) (lf 3219847)) (node (lf 1368103) (lf 1035941177349128326) (lf 679987) (lf 16107462768))) (node (node (node (lf 13221601413) (lf 138554572243056) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488437388) (lf 14564352197) (lf 3178789)) (node (lf 7674566190327676371080) (lf 101716973740181) (lf 130307766132901) (lf 3277139)) (node (lf 103364428988556) (lf 1564735) (lf 130307497500845) (lf 10939924496)) (node (lf 127005875314855) (lf 1794255) (lf 136904768684216) (lf 138549740404776))) (node (node (lf 11208351879) (lf 16040583343) (lf 118761685827734) (lf 3326251)) (node (lf 1243022085866012676) (lf 1396149973036613654) (lf 128108608413863) (lf 3514795)) (node (lf 1335331) (lf 21475344444) (lf 132507191861423) (lf 12080889908)) (node (lf 1333088032240467976) (lf 13758931085) (lf 1711436585126035516) (lf 126456051843126))) (node (node (lf 92918464454791) (lf 97318524493969) (lf 1567320846287716428) (lf 3391803)) (node (lf 10256777044238822162438) (lf 136351858475188) (lf 136904835899561) (lf 3342701)) (node (lf 55528894275589) (lf 15369543813) (lf 132507057856721) (lf 12215148598)) (node (lf 8560118009301034107016) (lf 1712209) (lf 141303889133792) (lf 125358687682646)))) (node (node (node (node (lf 1089541) (lf 15435915366) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 1008921229322190992) (lf 3522833)) (node (lf 113810124955783) (lf 12282388627) (lf 1153045214162190496) (lf 3424585)) (node (lf 14698143899) (lf 8389107765) (lf 68726792429645) (lf 3441021)) (node (lf 56628540153895) (lf 5436383241) (lf 2056371) (lf 16912769148))) (node (node (lf 7231862348606289805445) (lf 7449485359) (lf 14497235092) (lf 3309863)) (node (lf 7674638256168252833928) (lf 101716973625493) (lf 1062977070778040484) (lf 3473751)) (node (lf 87421577519247) (lf 516151) (lf 9298226494919463764140) (lf 13087408144)) (node (lf 127005338427527) (lf 1679437) (lf 8389615707) (lf 123157382692916))) (node (node (lf 13356032135) (lf 3288719401) (lf 136904298930391) (lf 3391797)) (node (lf 12147925125) (lf 105015777091735) (lf 1071984270166999206) (lf 3424613)) (node (lf 811043) (lf 1614019) (lf 1974385) (lf 15302115428)) (node (lf 101716168335525) (lf 5436465223) (lf 140754468946108) (lf 16644489270))) (node (node (lf 92368641532036) (lf 132503030833321) (lf 6510272591) (lf 3375425)) (node (lf 100615985488007) (lf 4094124083) (lf 1117024664621449384) (lf 3342703)) (node (lf 99517413531813) (lf 6912860231) (lf 132506789224625) (lf 14362632278)) (node (lf 10994736881380318609442) (lf 6510223437) (lf 3227907) (lf 131955757547606))))) (node (node (node (node (node (lf 1161947396767268868) (lf 15033262176) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1433763) (lf 6510223377) (lf 3326211)) (node (lf 13758505101) (lf 1080961229026328720) (lf 1843297) (lf 3522881)) (node (lf 963857191810515078) (lf 16845873339) (lf 1007723) (lf 3482023)) (node (lf 125905424130181) (lf 12027736550504854511622) (lf 9445818464106941382832) (lf 15435874339))) (node (node (node (lf 4630814725) (lf 16107044971) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 1522266157846519826) (lf 3375385)) (node (lf 10035244958226898321416) (lf 1387141674136125476) (lf 1876069) (lf 3195211)) (node (lf 12684845205) (lf 139100906021045) (lf 139104396091621) (lf 3383707)) (node (lf 88858040197222780681601030) (lf 180325276221448) (lf 141303956185305) (lf 123156577386536))) (node (node (lf 2617434119) (lf 11879702695) (lf 5839151175) (lf 3506473)) (node (lf 14161191059) (lf 846777897163456660) (lf 61029808136231) (lf 3293533)) (node (lf 855771900802187406) (lf 105015642808479) (lf 7584211023) (lf 15771762704)) (node (lf 8486322024707295297670) (lf 6241755205) (lf 16846119099) (lf 131953475846196))) (node (node (lf 2751537159) (lf 3288702993) (lf 16846119067) (lf 3359031)) (node (lf 3691175955) (lf 855785096552431766) (lf 136904835916005) (lf 3408231)) (node (lf 1351717) (lf 6778626117) (lf 13577312605488510795824) (lf 2031774)) (node (lf 101716168335497) (lf 14027448519) (lf 141304224751857) (lf 15436636262)))) (node (node (node (node (lf 1597573) (lf 138553498501216) (lf 1597573) (lf 1597573)) (lf 1925307) (lf 123709085573265) (lf 3457285)) (node (lf 1171471) (lf 3557187603) (lf 123709622460577) (lf 3293509)) (node (lf 18790662164) (lf 16845856923) (lf 2056427) (lf 3252619)) (node (lf 8412490009117514285188) (lf 127008023044231) (lf 1007667) (lf 1335403))) (node (node (node (lf 11074084997) (lf 16912449643) (lf 11074084997) (lf 11074084997)) (lf 12684992653) (lf 14698602707) (lf 3490073)) (node (lf 97317584773261) (lf 1387141674136010772) (lf 1603336999258325028) (lf 3342667)) (node (lf 87971266199692) (lf 16980091061) (lf 139104396091565) (lf 3506559)) (node (lf 96218610196615) (lf 1679555) (lf 140754200363224) (lf 15771959336))) (node (node (lf 10134560903) (lf 12819226791) (lf 118761685926086) (lf 3244331)) (node (lf 1220629) (lf 1396149973036711974) (lf 1612349146650951718) (lf 3440993)) (node (lf 15100813471) (lf 105015575691422) (lf 110620845065368920025317422) (lf 1294371)) (node (lf 26940786647049) (lf 14027432133) (lf 1711436586065690684) (lf 117659958689846))) (node (node (lf 139273) (lf 62125695639569) (lf 12839492374438441861196) (lf 3506487)) (node (lf 5838921751) (lf 136901614297257) (lf 136904835915945) (lf 3539303)) (node (lf 55528894308389) (lf 15369609413) (lf 132507192107217) (lf 12080021539)) (node (lf 8560081976655523119240) (lf 13893165199) (lf 141304157634800) (lf 2031811)))) (node (node (node (node (lf 1335443) (lf 131956697071716) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 132505178579089) (lf 3293455)) (node (lf 113810124972175) (lf 12550840499) (lf 140752589619360) (lf 3342663)) (node (lf 155037179535378) (lf 8389107771) (lf 62129722662957) (lf 3375485)) (node (lf 30239724216359) (lf 1035945575395639430) (lf 1666398938913718322) (lf 2031651))) (node (node (node (lf 11074183301) (lf 16913465468) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 14161584277) (lf 3309861)) (node (lf 7674638247921714299016) (lf 103915996995749) (lf 128108474179749) (lf 3359063)) (node (lf 103364831641740) (lf 4228341815) (lf 139104127393965) (lf 92368640737296)) (node (lf 127004935774343) (lf 1925327) (lf 1153058409375531192) (lf 100067638165556))) (node (node (lf 13355835527) (lf 16040452239) (lf 118211594469526) (lf 3178801)) (node (lf 12147925139) (lf 105015777091763) (lf 127008828350631) (lf 3539297)) (node (lf 303139) (lf 175926021685296) (lf 131407143362735) (lf 12215107638)) (node (lf 1333091880732508168) (lf 15906480269) (lf 141304224768237) (lf 12214689846))) (node (node (lf 92918464454789) (lf 132503030849705) (lf 1567320846489067596) (lf 3178813)) (node (lf 100615985488019) (lf 136351858475176) (lf 136905372803241) (lf 3211631)) (node (lf 88253503491431971867082756) (lf 1026932878448541828) (lf 141303419347121) (lf 1597475)) (node (lf 385069) (lf 6510223439) (lf 3162371) (lf 126458199326806)))) (node (node (node (node (lf 1409359877) (lf 15772467302) (lf 1409359877) (lf 1409359877)) (lf 7315365933) (lf 1080978823360118928) (lf 3277077)) (node (lf 113811198697607) (lf 12550824083) (lf 1859683) (lf 3457353)) (node (lf 14698373275) (lf 8389107757) (lf 68726792429613) (lf 3473789)) (node (lf 56627600613383) (lf 180325276237892) (lf 1859795) (lf 98967321215016))) (node (node (lf 1105927) (lf 4228243495) (lf 118761350267028) (lf 3375401)) (node (lf 1543675923) (lf 846777897163571364) (lf 1044961022799544484) (lf 3490135)) (node (lf 105014032031895) (lf 516143) (lf 1957999) (lf 117657408552976)) (node (lf 127005875298439) (lf 5436448837) (lf 8389615675) (lf 125356405981236))) (node (node (lf 7305658333200028598407) (lf 3288719377) (lf 16711950553) (lf 3424565)) (node (lf 1220741) (lf 101717107859607) (lf 1044962122311188646) (lf 3457381)) (node (lf 1351843) (lf 1630403) (lf 62129856946257) (lf 15436333158)) (node (lf 128104447402149) (lf 663631) (lf 139105000063164) (lf 138550679928886))) (node (node (lf 1155085) (lf 132503030833297) (lf 794711) (lf 3408193)) (node (lf 118208171532423) (lf 94905178124558541550665754) (lf 1925227) (lf 3375473)) (node (lf 95119098552453) (lf 6912925767) (lf 9445818464107210014928) (lf 15033172003)) (node (lf 1433773) (lf 7583965261) (lf 3252619) (lf 16644751446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b3a41cc3130bbd 0xb8a41dc62b0e22 0x60c163483d852a 0x16c1f9483f81ba) (w 0x92412681210292 0x1c6c36d48418412 0x1ada421c7010db7 0x211e34c88458e4e)) (q (w 0x189c424c7270ccd 0xa2c08782d11097 0x213e38d8718909b 0xf5409a48518d9a) (w 0x18c034800690a7 0xd0c0cb82ce90ab 0x18d4327817903fa 0x17dc2fe85f90bfe))) (q (q (w 0x168426e4857800e 0x216e2a085e490b3 0x10f4293803906ed 0x10ac2e185d90876) (w 0x217e2c782d090bb 0x10f401c80d90035 0x166c21e48618876 0x1c9c39248638bb2)) (q (w 0x1c02433c71710cb 0x158c2e68869909e 0x21b625084c890d7 0x1a9a437c71b0cfd) (w 0x1c342cb46a78e2a 0x1c4432f45978c2a 0x1bac38386bc8cbf 0x1b4e36a86d28e1b)))) (q (q (q (w 0x21bc32e48718d0a 0x182c32e82aa90e7 0x21de00f82aa90eb 0xd6a43cc5bb0bc9) (w 0x2054108487b8cfe 0x21f60af817d030a 0xd6243fc7270cf9 0x220639286150cfa)) (q (w 0x19f2441c7270e2d 0xd6416788859092 0x22260be8210910f 0x1bfa445c33d06b1) (w 0x223e372888d8e4e 0x188a448c5270bc1 0x1b2435646058c0a 0x188e0fe83ab0ca6))) (q (q (w 0x224e06d82990581 0x195244ac0db0035 0x10f232ac1fd0c12 0x164c25748978852) (w 0x226e19785dc9133 0x842312c6090c49 0x1c6c32e489d8442 0x1e643f7801a913f)) (q (w 0x228629685e08fdf 0x6a451c6d50cc5 0x6d427048a58232 0x22a619782c0914f) (w 0x22a2455c1ad05cd 0x21fc39248a9852a 0x22b617885b090ff 0x1b92457c5110bc1))))) (q (q (q (q (w 0x22ce36c88b18e4e 0x7f245ac5a305c9 0x223439246538ca6 0x1322446c5e50e4b) (w 0x12842a086150dca 0x22e6440885a916f 0x5840b182e50ee9 0x22f644283549177)) (q (w 0x1c7232fc65f0e39 0x38c44a48bf8e22 0x230e19e83549183 0xaa432e860b0cfe) (w 0x16ec2e848c58516 0x23264248716918f 0xb3a465c42910c1 0x185433388cd867a))) (q (q (w 0x234633e8354919f 0x234e19e88bd059d 0xd54437c86f0e31 0x197438d864091ab) (w 0x190c388868091af 0x19f246dc35b11b3 0x1692467c88b119e 0x184c39148dd8b8e)) (q (w 0xeac35386f691bf 0x59c0e946a78a9e 0xd7c46583928def 0x1aea470c05d02c2) (w 0x1c4434e46bb8e22 0xe94472c6cf11c7 0x19c446f85ce91cf 0x19ae388866a91bf)))) (q (q (q (w 0x1a741d248e98e56 0x1c3c2fe48eb8c1a 0x23be003864f11db 0x12ec25f822d0a75) (w 0x23ce196821091e3 0x23ca47ac7110c85 0x23b435448f3864e 0x1742476c3ab000e)) (q (w 0xb0a47bc48b10a2 0xdd447848899112 0x23ee14582a691f3 0x1aa247ec7190b9d) (w 0xa5416148ff8e1e 0x11a608e84689203 0xb3a481c593059d 0xcc410849058516))) (q (q (w 0x5bc25749078652 0x50c18483489213 0x1824303490b8292 0x182614c80cc8c0f) (w 0x842486c4870be5 0xb0c16083450452 0x1692487c295107a 0x1b5435f49118536)) (q (w 0x74a489c66f0d7f 0xa6c108491582de 0x246606e88a8922f 0x241248dc5bb0b99) (w 0x170c2d2491d867a 0x24860b784b0923f 0xd52491c8510915 0x21cc1aa492590e2)))))) (q (q (q (q (q (w 0x122a494c2a9124f 0x89c2bf492b880a 0x116c2d7492d8b0e 0x24c60a680ba925f) (w 0xd6c499c86f0b9d 0xbb43dd8935863a 0x96c0f085110382 0x24de0b085870afe)) (q (w 0x24e6145831d11a5 0x1f3c0e082f10f76 0x75a49dc19502c2 0x1cc136831d11b6) (w 0x6d417687a50f76 0x65449b87fd1276 0x9b40eb48db8b76 0xe9435086110c8e))) (q (q (w 0x1ff449bc073080a 0x24f62c3893b8f4a 0xf9c46d82470362 0x6541bc835f0726) (w 0x236e26a84d900ba 0x173a49fc91305a5 0x250e18e89418a36 0x236a47ec60b11f9)) (q (w 0x1b5435048db88fe 0x18c24a3c647128b 0x24bc46d46318c26 0x144c49a48db89aa) (w 0x1cc1d2494984da 0x253607281129297 0x236e46d84d50b61 0x253e2ff85fd000d)))) (q (q (q (w 0x4524a8c4670199 0x80c2e449538c52 0x255e08d814492ab 0x23724acc47f0eb1) (w 0x1cc1d1495b885e 0x257e072810e92bb 0x22524b0c3c90b99 0x245c1714895806e)) (q (w 0xafa4b1c1610376 0xc2c2d24965852a 0x58410889630536 0x184c32449678376) (w 0x19c630986708c93 0xb0441f82990035 0x25a60d88210907f 0x1cc4b5c4050749))) (q (q (w 0x1996309866492db 0x2402477c8ef03f9 0x2394245496f85da 0x193e32781fc91cb) (w 0x842354c6a90755 0x20fc4b8c32b064a 0xc1c444497385e2 0x1ec2444c50f0b3a)) (q (w 0x1c124bac40500e6 0x25de36887058e0e 0x8440e085c51221 0x161c496824703c2) (w 0x1674162491182c2 0x1c6c314492d9136 0x1b6c34d49798cba 0x25f6136891492f7))))) (q (q (q (q (w 0x1c2a4bfc6db0c81 0x184e343856b0c26 0x1e24c0c0370581 0x8a41604983805e) (w 0x1a7e383869e930b 0x96c44349878c5a 0x261c08a4887867a 0x262e17689649313)) (q (w 0x1cda4c6c68106b1 0x25aa4c7c07300de 0x122a4c8c0731312 0x20f24c9c1151076) (w 0x14cc25e499585da 0x215e0b68856932f 0x266616a884b0225 0x17de2fc85f7000d))) (q (q (w 0xb022fcc16f10ad 0xbb44b8898b112a 0x169242bc1bb052a 0x1c1c32240cb8196) (w 0x45244ac62d0c8b 0x24fc225499b80e6 0x215e0b08856927f 0x25ce0b089730381)) (q (w 0x19fc3058719118d 0x3ac08948c39186 0x17f442a8007133b 0x4741dd45fd8bfe) (w 0x2156388862a8bff 0x2686087899f8d02 0xe4a4d1c0611299 0xe2449e49a586be)))) (q (q (q (w 0x269249ec37907ce 0x65449e89a7925e 0x11fc26a84d900ba 0x17724d4c2470362) (w 0x25e415549ab920e 0x1ac08a49ad822a 0x166c4d549af81a6 0xf9c1c949119222)) (q (w 0x1d624d5c35f0b0e 0x233c138873f1262 0x1eec1f783e70516 0x65422d89a50f9e) (w 0x6d42d7847f00ba 0x16c40f381e105e2 0x26ac3fe493189aa 0x1740f08931125e))) (q (q (w 0x11fc26a85b109b2 0x24dc48887fc9263 0x1e944d287fb07ce 0x26a423f893108b6) (w 0x1740ca816106f2 0x16c42d784d709b2 0x9942fc491189aa 0x75407380eb0682)) (q (w 0x191c16982cf03ae 0x1a8430a86110cce 0xa2c039896b0d32 0x1fe43d287cf0f76) (w 0x268c05d42658ef6 0x1cfc313814d1216 0x199c12d82710c2a 0x99448288cf0362))))))) (q (q (q (q (q (q (w 0xfbc1f3833d0516 0x1eec3e787fd0eb2 0x6541bc835f0726 0x10f2132c47f00ba) (w 0x116c46545f9819e 0x1740b0835f0c23 0x9962f382650d43 0x24c60ca83791275)) (q (w 0x24c449bc42908a1 0x6d426a85b505be 0x24c422d893a9263 0xde423f8265036a) (w 0x1fea132c5e7032a 0x994488493188fe 0xbc4479883e84cb 0x225a41fc1610362))) (q (q (w 0xd7c1c989a388b6 0x26ae23f893a9353 0x6541bc89a90712 0xd7c0b0805d1182) (w 0x26c622d89309353 0xbc441f89b38b6a 0x179c13288c11352 0x1740b0835f1222)) (q (w 0xedc4b9426589aa 0xbc42da845b0726 0x230426a81b50362 0x20fe1af816100ba) (w 0x1722488c47f0f49 0xd7c1c983b504ca 0xdd425f497380ba 0x14f42c189aa9353)))) (q (q (q (w 0x1694216801b1352 0xde415882b912e6 0x135c26c84d5032a 0x7fc132883f02c2) (w 0xf9c1d682470412 0x174105835f0726 0x14f42c185f28563 0xa6400d89a912e7)) (q (w 0xeb446084870586 0x16c41af839307ce 0x6c0c589729357 0xf9c1d685a5085a) (w 0xadc2d8835f0726 0x82c12382b11356 0x135c132848703fe 0x58402e84d509b2))) (q (q (w 0xade2ca844a8563 0x82413285c90561 0x82c1af8393076a 0x4940a542b180ba) (w 0xd7c30882b0824b 0x24f2158c05d02c2 0x13540ca85ab08fe 0x1741af839309b2)) (q (w 0x24f601d801a8c23 0x110c2d1842d058a 0x11024b9c8c1087a 0xb1c2d18299127a) (w 0x23044b986110582 0x20fc1af816100ba 0xac635082b1048e 0xd6c308c99f0225))))) (q (q (q (q (w 0x24f603981129183 0x116c1c983b710ad 0xac40e082ed0b6a 0x1740b0835f107e) (w 0x34c08a42b189aa 0x20fe0b781d48727 0x215e30a866705a5 0x26924b9c47f1001)) (q (w 0x46409849ab80ba 0x1a8449c8972936b 0x1f3a4dbc19504ca 0x1a844db89b988fe) (w 0x26ee04280b8936f 0x1c64154858f0ba1 0x23824dec60b0cba 0xaa2470c9ab08b6))) (q (q (w 0x2292451c62f1146 0x10e409b81310102 0x26fe4c38112914b 0x110a4e0c27f0171) (w 0x9944b949c386ea 0xe2447046a18d42 0x5841af8860938b 0x25544b3486180ba)) (q (w 0x24ea4aac59b0a1e 0x144412d844b0b06 0xaa42e7835b0b2a 0x1adc32e87190d02) (w 0x18ac30a860b0c1a 0x39408786270c52 0xde443085ab12aa 0x166c18e84d7032a)))) (q (q (q (w 0x26ac1f383b50b72 0x26dc0da86a1138a 0x183626a84d904ca 0xa0c09a80af0261) (w 0x1724101830f060e 0x173c288890d0b06 0x1d4a057c5b90a1e 0x80c29e461580e6)) (q (w 0x18ae28785830b92 0xdd43158975073d 0x3dc00d844106ca 0x44c1ad825b0c2a) (w 0x182c314867f0d36 0xd7c07280af0e32 0x2be2cd831d06f2 0x2bc4aa85ab0879))) (q (q (w 0xed41f3860d019e 0x5842cd89ab075a 0x135c26c84d500ba 0x26dc0dd81b504ca) (w 0x522057c9c50d42 0x1cc0a6811301ca 0x33c220460b8e7e 0x256230ac2a90c1b)) (q (w 0xe241f7826b0c16 0x173c38c871b0c52 0x135412d85830a22 0xf9c24382650be6) (w 0x1a842dd831d09b2 0xd6c19a847f0f4a 0x1a841c4831d06aa 0x18ae039883e8c17)))))) (q (q (q (q (q (w 0x12ec488847f0fea 0x1c6432185cf0a22 0x19fc340871b0e22 0x13540ca85bb0c16) (w 0x1a8418e838909ae 0x10b414e85a48c17 0x25744a3883e8c87 0x11fc3fa465d80e6)) (q (w 0x6c1ba89110cba 0x182c1b280af0c86 0xde40b08195136e 0xe2426b805d06be) (w 0x135e08c80cc815f 0x10b414e860b81b2 0x1a8623f87ba8cbb 0x2be1c482b1015e))) (q (q (w 0x2bc0da89b70d41 0x25ca057c3890562 0x9941c480af11b6 0x16ec2e940af91c2) (w 0xac6393863e84cb 0x179c2c345d38cce 0x1a8608e81308ccf 0x169235bc927054d)) (q (w 0xcca186c30f061a 0x9440514305860a 0xc3e135835a8147 0x1c661ac888505a9) (w 0x17fa430c2ed0b61 0xd7c0a4814507de 0x12fc1e984bc8bff 0x75c4a383a2910b)))) (q (q (q (w 0x23861b2844291b7 0x10fa486c9a106b5 0x164c256493b8852 0x16d24b3c2ab12ab) (w 0x225408a497588b6 0x75a4d0c07303ae 0x22342b249b780e6 0x5c0098106911b)) (q (w 0x112c2c884c8938b 0x272622f85b2938f 0xe924e5c45d0b65 0x25405d49cd8812) (w 0x2746388872a939f 0x274e27585ed0b61 0x27560ff82030699 0x275e27384a309bd))) (q (q (w 0x27660058009020d 0xb0414c82950211 0x27140c8818f0452 0x22fc36e410993b2) (w 0xa544c0898a8323 0x2606217844e917f 0x1b924e2c0fb0fdd 0x144c26585cf1106)) (q (w 0x17417248838942 0xfb42ac49db80b6 0x277e4bd83a293bb 0x223e2b2888f0991) (w 0x1c0a4f0c4a309b9 0x1ba42b289e38e22 0x279e37f856893cb 0x279628989e50995))))) (q (q (q (q (w 0x220e2dd85411105 0x2796250854113c9 0x13224f4c8430ac9 0x15042b249eb8a82) (w 0x27be2c584c893db 0x1b8236ec7110db9 0x274437449f18daa 0x1bae38386ea93a3)) (q (w 0x173a158c2b10dc9 0xde427146e58a26 0x27d60ca853f13e7 0x16d236fc7070dbd) (w 0x13ac2db49f789ce 0x278c34e49f98bda 0x10241d3856b0d3b 0x25412c49e380e2))) (q (q (w 0x27f60dd82e093f7 0x24da4ffc11b0621 0xd94257493788b2 0x280e08d81309403) (w 0x1ff2502c5270bb5 0x92444e4a0786fe 0x282602984de913b 0x282e2e688690ad5)) (q (w 0xe9a506c5a1057d 0x16841614a0f86ca 0x284e1e8849c9423 0x282a303c607000d) (w 0x1c41d34a0b8b76 0x285e0df82e4942b 0x52250cc37f099d 0xc041a64a1b812a)))) (q (q (q (w 0x287e0c582c2943b 0xb92510c25305c1 0x288e14a883d049e 0x1a741d24a258422) (w 0x289e20485410ad2 0x2872514c4a10995 0xb0a50ec83d1446 0x9ac3a44985930a)) (q (w 0x144c4994a2b84da 0x1a1e3448686945b 0x28be398835786ae 0xd1c17382510291) (w 0x28c620c80bc84a3 0x1332519c033026d 0x177a51ac37f0942 0x243c50e4a378b72))) (q (q (w 0x28e614a82c11446 0x16924f8c9f10c5d 0x1641704a3b818e 0x1ba638886e8947b) (w 0x1a32388c4a309b5 0x63a47fc3ab11fe 0x28a51fc0330456 0x57c51f405580aa)) (q (w 0x70e0b081c28147 0x1722150c1630541 0x142c2ad45c98a1e 0xe461af83908ab7) (w 0x12921cac35f0729 0xd741bb44a586c6 0x7060b081c086ef 0x7120e3c161038d)))))))) (q (q (q (q (q (q (q (w 0xd7c1cb41c582c2 0x15662858558872f 0x14ea29cc5090a71 0x142429e453b8a12) (w 0x63e0af818e8a7b 0x64a0c6c15f0319 0x57c44e419382be 0x277628589dc913b)) (q (w 0x148a292c5010a49 0x140429045238a02 0x69e0ac81a68a43 0x6a20d5c1590355) (w 0x55c0bb41a982b2 0x153e281854e82ef 0x5ea0bcc15702f1 0xbb445f417b82ae))) (q (q (w 0x28fe2f489c8917f 0x21722ffc14f0bfd 0xee4465485d8772 0x278e13789e29197) (w 0x243a125c24b1081 0xd7445248419446 0x180e3018006914b 0x1a2fdc5fb000d)) (q (w 0x183c01440078c02 0x180632581fc8053 0x7f2307c64d03f9 0x19cc17f41fd8ca2) (w 0xbfe33a82fe8c97 0xeaa326c6a50755 0x1ab41d546518d56 0xeae35783aa8ce7)))) (q (q (q (w 0x109a1e6c6b10799 0x1c9c32544278d6a 0xbfe38d82fe8c97 0xa230dc7070c35) (w 0x1b5431740298e0e 0xf3636a83cc8c5f 0x180230ec6890c39 0x1c4c32646018e26)) (q (w 0x17ee38a85fa8c9b 0x18ea307c7150c1d 0x1c3c346463b8e1e 0x1a2638786928ceb) (w 0x7f2003c6f9000d 0x1be432841fd8df2 0x185e36486168ca3 0x1a52346c6c90d1d))) (q (q (w 0x1b24363468f8d92 0x180e36486028d27 0x18ca339c6c90ce5 0x1fac00d46338cf6) (w 0xece1d9801a8cf7 0x6a1b0c3610035 0x1ddc00d435d86ba 0x1a963f4801a8d2b)) (q (w 0x6a1afc35f0035 0xebc00d436386c6 0xee61dc801a875f 0x6a355c7a30035) (w 0x1fc400d46ad8fca 0x1ac63f6801a8d5f 0x6a35ac7e10035 0x1f9c00d46c78f9a))))) (q (q (q (q (w 0x1b563f1801a8d93 0x6a37cc7b90035 0x641dd401b8e7a 0x1c1e3bc83ba8033) (w 0xeea007c00f0775 0x1e443834015802a 0x19ee3c8867a8777 0x1a52252c1650949)) (q (w 0x1e3c352469582aa 0xd8e0b283628d4b 0x1ab2355c76d0d55 0x1e7435746ad8f0a) (w 0x1ac63ca86b08d5f 0x1b1a35ac77d0d69 0x1e2436446c78eea 0x1b563c086d48d93))) (q (q (w 0x6a37cc7710df1 0x258c173401b8e6a 0x1c3e1d8885c8e0f 0x2292125c0110495) (w 0x5bc4b34713829a 0x5bc44c82a68e2b 0xa3c14688ee8e37 0x227c36d871a8e4f)) (q (w 0x5400c87ee8e37 0x12b239ac82d001e 0xd6c2c5867f0db6 0x1cf60b785131292) (w 0x199436e8955054d 0x144c2e787230e3a 0x6d426f477782de 0x14e411885dc8ef3)))) (q (q (q (w 0x110c1e9859b0f23 0xa1a3d1c863087a 0xf2431142878492 0x12b425785010432) (w 0x1f361bf87c08f73 0x1f863e385410f81 0x13723c8c7910bb1 0x1b7c25647e3836a)) (q (w 0xa9c2c587e58cc2 0x1f9e289816f0eee 0x1cf6136831d0e79 0x1dde3bb858f0fcd) (w 0x4da3f3c31306b5 0x1fae16387e98146 0xe9a3f6c405074d 0x8b429c47f191ca))) (q (q (w 0x229622d85b290bb 0x23960cc819f11dd 0xeaa487c0e7129d 0x45a1fdc3fb0802) (w 0x166c22940c18182 0x25260ce8a288803 0xb3608982cd03ad 0x23ba476c0e711d9)) (q (w 0x75416781710522 0x259e2f1856892c7 0x19de30086770645 0x74a520c26d06b5) (w 0x11a2521c15902ae 0x332522c5c3085e 0x46414c843101f2 0x18c41664a4781ae)))))) (q (q (q (q (q (w 0x1c2c4b342cd8c92 0x3d4003862092cf 0x19cc37985248c43 0x1a403186069493) (w 0xa4407382d09497 0x66c0cb86550c0e 0x7640eb817102d6 0x293e14982d0949b)) (q (w 0x292c5264a5181ce 0x16541684a4b94a2 0x33c0b382c4949b 0x2956049814894a7) (w 0x215408a8a5303b1 0x1c30f4a5791ea 0x8c06a80eb14b3 0x45408981d914a2))) (q (q (w 0x19243188671059a 0x1934361847494b7 0x133252fc46514bb 0x1cc0ec4a61833a) (w 0x19c43248a4a94c7 0x299e070843c94cb 0x27aa534c0e30879 0x12a42b549eb8942)) (q (w 0x10141d384a983b2 0x163c1674a6b80e6 0x24c04280b294db 0x574256878294df) (w 0x3ac4874a7182ae 0x29ce1b2860c921f 0x12aa53ac5410ac5 0x173c4174a778a26)))) (q (q (q (w 0x1b9253cc5010a0e 0xd41bb4a7b8b76 0x38409b844107aa 0x141e28385cc94fb) (w 0x29f253fc5bf0ba1 0x4dc05182c50b46 0x246e289891a9503 0x2a0e07c80ff0fdd)) (q (w 0x17924e2c1031389 0x452542c23b047a 0xa5417b4a87819e 0x752544c2c7058a) (w 0x18c40318113008e 0x1bc42914a8b8c92 0x1bc610c85010c9a 0x8ec11c8a6d1509))) (q (q (w 0x2a3e01284b0951b 0x148a359c64d0d65 0xd1c4fd45238432 0x44c0e682d293f7) (w 0x4520e6c6310ce2 0x18941d54a91804a 0x2a4e28284ac8c4b 0x2a5611d823905a9)) (q (w 0x752283c5010a0d 0x175254bc15902ae 0xc5c53f4a99842e 0x296652c80d494ff) (w 0x133254dc1671511 0xf942644a9d8092 0x1a454843e587c6 0x44c05f86069523))))) (q (q (q (q (w 0x73e0e78171022a 0x12aa54ec0471539 0x5c45474a9f8942 0xf1c1e584b0951f) (w 0x2a4447681cc9543 0x12b425885930a0a 0x2a2c55086f114e2 0x195437a41cd8c62)) (q (w 0x2a5a282c5010a46 0xf2c255452380e6 0x23b62508a9c8de3 0x3d2551c4290881) (w 0x12840d5863d0c0a 0x14045494605895e 0x2a9619c83549527 0x2962553c3f70749))) (q (q (w 0xec1ae4aa9817e 0x2a4430281d49557 0xe9a001c00300d2 0x6ec1744605880e) (w 0xcbc0a68a7c9523 0x294c08a4aad8852 0x294e31880631516 0x24f24cec0631339)) (q (w 0x8c0ea4a8b81ca 0x2a6610c8a98955f 0x762558c3651545 0x2aa2559c17100d2) (w 0x75c0898115008e 0x18bc0874ab59486 0x45444a81d8956f 0x7640678a9a9573)))) (q (q (q (w 0x3842204a9b822a 0x1fa45444abb8852 0x2aae0af8aaa8fd3 0x2af631886491569) (w 0x192455acab31569 0x4041744abf8c62 0x18c43248a9a9583 0xde422a4a9b8392)) (q (w 0x2b162e085e49587 0x2b1e04b84110171 0x10442a8838907e5 0x1bcc2904ac9812e) (w 0x1bf42a746f38ce6 0x2a9618b8aa48dfb 0x2b2e12e82630ca5 0xd6418f833f0c45))) (q (q (w 0x154c0dd84dc959b 0x3c00a86b4959f 0x2a02568c7fb0032 0x59c0014a8181c2) (w 0x294c544825d14b2 0x19240e482a31536 0x45405f869b0db6 0xe35186310226)) (q (w 0x4403c80a5016d 0xec43a5814d0242 0x7fc1018221075a 0x63c1bb83f5080e) (w 0x28c01d83a7026a 0x7243f48a890006 0x1f7414a88190f2e 0x3840398abb06ca))))))) (q (q (q (q (q (q (w 0x23d455a40038ffe 0x28e1ad868110aa 0x1a8c052c6871549 0x122424083a70c46) (w 0x28c131846b08da 0xc1898971046e 0xa8c55d836500e6 0x20b441587970f32)) (q (w 0x188a001c7ff1032 0x1b5c1b38687154a 0x11ec240848b0fe2 0x29fc4378aa48147) (w 0x1cc1fe80a28243 0x1e5c12e82630c46 0x11ec24081211056 0xd6446c81d68147))) (q (q (w 0x1b5c1b58abc90df 0x294e039848b0fe2 0x213c52b8313118d 0xd6a52bc67f0d02) (w 0x294c1fe8a57159a 0x120423d80a300e6 0xa5441587970546 0x206400181210fba)) (q (w 0x65c19d886e8007 0x44c07381168147 0x19f4340864b10aa 0x16fc19b829106aa) (w 0x2b2c5324117862e 0xe9c31986a3022e 0x120424486730756 0x1cc235846d067a)))) (q (q (q (w 0x3845518365022f 0xa2325c82b0f2e 0xf140b88069151e 0x2674245894f077e) (w 0x18c436e86d314a2 0x1c7438f87210ce2 0x188c28e85cd0e46 0xa612e82630c9e)) (q (w 0x1734525851d0755 0x1a04424884f11ea 0xa41ac867d0cfe 0xcf42dd848108f6) (w 0xc32580298242 0x1ffc40c882b0f2e 0x486556874a8007 0x1f9c54d43c584d6))) (q (q (w 0x10a422b464b8d0e 0x192c35183a506f2 0x1d9c0398489078a 0x239e473848a8fcf) (w 0xf1452984070241 0xa8c3b381010fce 0x1f7440c8003106e 0x1a041aa41218ffe)) (q (w 0xf1c52e47e790aa 0xf1432586a3074e 0x1cc41b882b0912 0x192e3b3847b0902) (w 0x18c43548a510bf9 0x1b5c1b583670ce2 0x17f6039848b0fe2 0x1a0442488f51495))))) (q (q (q (q (w 0xeac1e283590cfa 0x1d9c32585fd07fa 0x20ac3cb848108f6 0x48419e8819106e) (w 0x452001c0030ffe 0x17142ef4121933e 0x18b434f83a6878b 0x292e1b583a28c97)) (q (w 0x674257897f03a9 0xe8c1c38a538942 0x1a244ce838694af 0x1aa431888b11292) (w 0xd9c36b86cb0bc6 0x239c3f8848b0bfa 0x17f623d848100e6 0x842547c1910955))) (q (q (w 0x171426f84db04a6 0x17842ee852f0b32 0x2ab604080b89537 0xd7c2e48307117d) (w 0x169408180fb1196 0x116c2f38451089e 0xbb414a88a50852 0x2ad606d843c9197)) (q (w 0x294246ac8d5118d 0x1294465484b9096 0x2af6176897509d6 0x81c106834d05c1) (w 0x1434465434d82c2 0xa541a688cb957a 0x27c408a434d85da 0x259445f818e93e3)))) (q (q (q (w 0x154c2704abd85da 0x2b4e0728610959b 0x232a56ac89503a9 0xbb41a681011176) (w 0x113c02d8104869b 0x10a422d8ab508a2 0xc1a68756820b 0x232e1b283a29177)) (q (w 0x18b4071869f087e 0x3fc1bc811306be 0x2ad4228844f01ca 0x22ec56bc42908b6) (w 0xc039834d0eea 0x28744ea8abc869b 0x5455548bb932a 0x2b660078376943b))) (q (q (w 0x65c0e584810f71 0xd640ad85930522 0xcf416882d508f6 0x189c42486290db6) (w 0x39408988550d02 0x1ee6214845b08a2 0x4143dc878515ad 0x19c437741058592)) (q (w 0x24ce49983548f73 0x2b6e240847b0ce5 0x752014c1170051 0x1924532899d039e) (w 0x97405141178c62 0x120423d86a88147 0xdac1b3890f039f 0x258a56ec33d1332)))))) (q (q (q (q (q (w 0x296c338864904c6 0x28c1fe83a70d46 0xcf44cc80eb01ce 0x1a8c52b496395ba) (w 0x1a24487811702e2 0x11ec4b181cf0756 0xcf44cc80eb0902 0x212c089411795ba)) (q (w 0xd9c0e7890f129e 0x2b2a425c33d06d6 0x1a645328865158a 0x153c1c3895d0d46) (w 0x73c1d586fb0d12 0x11ec240833d15b6 0x1b6c0e581cc8a9f 0xe9c351869b14b6))) (q (q (w 0x11ec2a783fd0bfa 0x212c0ce80a30902 0xa0e6c1170336 0x4161a68073020a) (w 0x1d921a6c8650bc9 0x1a7c4b6879515ae 0xde407281130c5a 0x10a422d844f08a2)) (q (w 0x17f644a81128a9f 0xc08280730a9d 0x238c3828a6a820b 0x153e340868311ea) (w 0xb3634382cd06b1 0xafa201c4030915 0xb42344c16302be 0xd7a37dc67d1092)))) (q (q (q (w 0x247c1dd489581b6 0x258e1b1835f02c6 0x137c26d82530381 0x263642a898c94af) (w 0x21ba252c50d0949 0x1bda52dc33d033a 0x6744f246f791ea 0x22e62dd88b894cb)) (q (w 0x12b451481cb0ac9 0x10c41b041cb8e0a 0x2b5e043813694d7 0x2b7e13c80950171) (w 0x22ec070810912dd 0xd1c4fe410985da 0x3844b882c09177 0x44c0ca8ad493fb))) (q (q (w 0xd1c072816705c2 0x3844fe8a3912de 0xa5417681098212 0x1df43fd80030392) (w 0x212a56ac10500e6 0x1f3c0148add0336 0x1cc3fc877b15aa 0x732014c1050fea)) (q (w 0x1cc2ae87f90ef6 0x179c43087cf0fea 0xc15180291002 0x7240844029820a) (w 0xa54039877d0ff6 0xc08287cf05da 0x4240ce81168213 0xa8c01484eb0fee))))) (q (q (q (q (w 0x1cc3fc877b0006 0x259a001c1050fea 0x9b42a78359157e 0x1cc00187fd080a) (w 0xe08287f50546 0x2992014c0930165 0xfa42ac410584da 0x45e03786048213)) (q (w 0x12aa0e6c0e10589 0xdda28ec3670a3a 0x1941c3454f87a6 0xb3a1c3c3a7073e) (w 0xb4a302c33b0346 0x193c301890f034a 0x99c1ad484b8ca6 0x299618e85ce84cf))) (q (q (w 0x134626883ed0729 0xb9a55fc30b0b91 0x16ec4354ad581ca 0x17a42d9486b8a82) (w 0xd2c104834e95bb 0x144c2dd888c8697 0x22362f585d8869f 0x1e42570c5270bb1)) (q (w 0x1c142b14ae38966 0x2b9e1f389a495cb 0x2822574c37f144d 0x179c2d94a0980a2) (w 0x150c1be84c895d7 0x15a44bb848a95db 0x248e49185d492ef 0x2bbe1618985031d)))) (q (q (q (w 0x12f2578c42b0881 0x1372579c52b0312 0x12f257ac4db015e 0x13c42d84af78946) (w 0x139c25184ba95f3 0x288612a8a2095f7 0x2bf607b80fd0d55 0x275a57fc42908a5)) (q (w 0x28f44ca4b01837e 0x179c57c4a3d852a 0x139c2518af495f3 0x2c1627385b09607) (w 0x29da572c51115c9 0x1c342664a778942 0x1c9639285628e1b 0x225a583c06f15d1))) (q (q (w 0x22c44e34b0988b2 0x8b451249c7908a 0x25942ee85e10b8a 0x2c2e34c83a4944b) (w 0x287a4e8c9d10bc9 0x40c57f4a1f81ba 0x2c3625084ac95ff 0x146449588510ba9)) (q (w 0x2a641ad4b0f88da 0x56c1674a99863e 0x3bc2254b1182b2 0x2c5625185a49627) (w 0xb4258bc28b0551 0x2adc3314b19867a 0x10ec01c843c956f 0x19b437584cc8073))))))))) (q (q (q (q (q (q (q (q (w 0xb0414c8aaa9637 0x52258ec441058e 0x54c24a4b1f84ae 0x2c8e05081489643) (w 0x632592c3eb0291 0x12e42204b27845a 0x2cae343835a9653 0x1142596c6650dc5)) (q (w 0x196c1544b2f88b6 0x19040ec4b318b2e 0x2cd637d83549667 0x1b8a59bc4eb0b5d) (w 0x139c2d74b398d0e 0x113c02d84509677 0x2cfe214845b167b 0x16ba5a0c0ff08ad))) (q (q (w 0x2d1622e8b438bda 0x137c02c845d08a9 0x149c25e4b47871e 0x12ac42185629693) (w 0xe8c4238b129087 0x53c24b484780e6 0x2d361458b189697 0xb4a5a7c2b90979)) (q (w 0x12cc2d74b5181de 0xdda5a9c8630886 0x44a5aac5270a5a 0x19c44664b5780de) (w 0x23c0a44b598dde 0xe2c22b408f866a 0x2d6e28885de8717 0x10f2509ca130bc1)))) (q (q (q (w 0x8cc29d4b5d885a 0x2d8625184be96bf 0x17625b1cb3d06bd 0xf4421d8b658b36) (w 0xc7c4a04b67879e 0x2da60a784949283 0x15a25b5c0ef1699 0x14ea5b6c2710812)) (q (w 0x13bc2da4b6f8462 0x2dce471868096e3 0x159a5bac26d0ad1 0xc7415345678e0a) (w 0x2de62e585f296ef 0x2f25bdc4390585 0x22425bec417010e 0x15542c04b7f865e))) (q (q (w 0x2e0e1ca844e9703 0x12ea5c2c42f08a1 0x7c2593c4bf164e 0x17ac4484b87836a) (w 0x2e2e2f385b09713 0x2e2a5c6c1b505c9 0x18ec0d54b8f89d6 0x2e4e115818c9723)) (q (w 0x24025cac2eb0581 0x12fa5cbc2eb030a 0xc741aa4b998872 0x11441c78a6a9737) (w 0x9342ac4a6b88aa 0x154c13b8580973b 0x7ca5cfc5e1120e 0xeaa5d0c1b104ee))))) (q (q (q (q (w 0x16ba5d1c3cb08ca 0xec0c64ba588be 0x2ea625d8229174f 0x22442ec8599097a) (w 0x1de25d5c5e70a4e 0x3841614bad8946 0x2ec614a82ed175f 0xf1610889070789)) (q (w 0x2ece21680db0c11 0x2ed606282b50541 0x7ba393c7270551 0x2ede03b817f04f6) (w 0x2eb25dcc5350981 0xac45214bad89d2 0x1e4c1bf826d099a 0x56427384f10f0e))) (q (q (w 0x56c5bb4bbb82ba 0x55451c4b7782ae 0x249c5bb4bbd8f1a 0xd4a493c76f063a) (w 0x233419e88490cfa 0x1e4a5dfc15b02b2 0x3945de4bc19106 0xbb408a8113019e)) (q (w 0x2f0e3228a96977b 0x11fc0014bc58c5a 0x2f261a3874e978f 0x30c34a80fd0e9d) (w 0x22fc17682950582 0x5543c68bc911e6 0x12941858a3a9797 0x6cc0da82110d2a)))) (q (q (q (w 0xa543c6815502fa 0x1dfc2f48a249477 0xb9451d876b178e 0xafc16088bf1796) (w 0x5543c68bc911e6 0x1e1a512c2ed052a 0xd143a74bcb8a82 0xafc0c48bcd8422)) (q (w 0x5543c68bc911e6 0x23ce1768a25052a 0x28f406189190d29 0x22a417688f3132a) (w 0x2f1c3bf48a985da 0x3f406e869491e7 0x43a3a7c0c30e9e 0x17b45e047e78fce))) (q (q (w 0xac4265491982b2 0x2e5c3b5826d136e 0x56448c85410f06 0xc4c454879b02ba) (w 0x1e4c17682950582 0x117c4fb49198bda 0xbb448c8787144b 0x1b940c88a709233)) (q (w 0x16ec48c87830a26 0x22a43cd85ed0f26 0xbb414a82c10626 0x1dea0c8c2ed1392) (w 0x6443bf88a508fe 0x17ca48cc74f05da 0x17f454b4bc189ee 0x2f043b58a9780e6)))))) (q (q (q (q (q (w 0x2a5e0728a969783 0x7cc42a80611779 0xc041aa889d0d02 0xa543c682e1066a) (w 0x32a44ec31305da 0x6d434a8889094a 0x60c44e8059035a 0x55454b876b172e)) (q (w 0xb040c889191782 0x22a4072874f12de 0x239a065c29505da 0x2f1408a4191880a) (w 0x5544b8469580e6 0x32c1768a230f1a 0x1dac06786948e9f 0x61451d41df83be))) (q (q (w 0x288c0aa8bcc8d2b 0x32c4ca878d05da 0xa543a782bf0312 0x2ce4538415585da) (w 0x1e0c136851306b2 0x1e4c2f688f28f1b 0x77c2d881550f1a 0x1dac19a88a90f36)) (q (w 0x22fc15f82e50d2a 0x288c14a874f0582 0x32e065899505da 0x5740ac837f0999) (w 0x290c4bf8a7082ab 0x1dac3c1826d0a26 0x1e5a0efc4ef09ce 0x280422040cb8196)))) (q (q (q (w 0x1d3e0dd89e08d2b 0x1e1a3c6c5110959 0x1b408a488982aa 0x22a61368a42913b) (w 0x23ce0ad81591199 0x233248cc5a30585 0x75431f884902b6 0x25fe0ab815900e6)) (q (w 0x28fa4f0c0cb0ee6 0x1e5c4f0876b05e2 0x28ee23f877e9403 0x22943bd4a439402) (w 0x1daa521c2f11486 0x32c3b98a4312fe 0x1cc5e1866c92ff 0x2a5e0c489969487))) (q (q (w 0x1daa4bfc97f0f2d 0x22a43b54b398a46 0x1e5c2f382f10f26 0x23344bf866d0c8a) (w 0x5640ad80cb0ee6 0x1e5c2f387929153 0x19b437584cb0a82 0x5740ad8159119a)) (q (w 0xcf43368b10977b 0x1dac27789749783 0x1dec202856904da 0x1dfc5e0870508fe) (w 0x25fc2f387931402 0xc8a5e0c0cb0ee6 0x2efc23d86730cf2 0xa8c3c581fb03f2))))) (q (q (q (q (w 0x1dcc500877f0b96 0x29c42b085150196 0x25fc2f387930a8e 0x2f0429f8b030f06) (w 0x2c420fcca010efe 0xcf40fc86e30ce2 0x1e1c3cb80cb0ee6 0x32c3b988a9177a)) (q (w 0x77c3c941f992fe 0x27843b541df89d6 0x23a42f241fb85e2 0x16ec4668323867a) (w 0x32c3b9815b02b2 0x1daa33cc1f90f36 0x17cc27b84f10006 0x7ec22285b30b6a))) (q (q (w 0x1e2e22d848703f2 0x17b40ef8bcb0f25 0x1dfc22e89cb0b6a 0x7e43cd86790f16) (w 0x23cc3b941fb83f6 0x77c44446798196 0x77c22f85b483bf 0x1e6c33c866d0dd6)) (q (w 0x77e0fd877b03f2 0xb4a0fcc6450a45 0xbc43b580ef1486 0x1dcc0ad815903be) (w 0x28ec0fd877b0196 0x32e3cb81fb0ef6 0x2b320efc4070915 0xfb44d241fb8362)))) (q (q (q (w 0x2dda3c5c4dd0cf3 0x2226065876f113e 0x148a454c78b0ef1 0x1dac474c8890c82) (w 0x1dca479c79705de 0x56c0ac88f316a2 0x28ea479c8890cd2 0x1b9c0aa878713a6)) (q (w 0x25fe3cb88f31112 0x16d422f8b790b61 0x23ce4bf879711e6 0x5543c384ef1671) (w 0x2224373864111e6 0xbbc2da41558f2e 0x22be18988ae9113 0x23ce1eb82330a71))) (q (q (w 0x2e920fcc1f90cc1 0x5543cd897f8bd2 0x166c22049cb9476 0xc4c06785df13a7) (w 0x23824f0c3650a22 0x21d433448e1819e 0x55c0ad8159119a 0x1902500c0cb0ede)) (q (w 0x2eec4e5487590ea 0x25f406788749477 0x56c0ac87930f46 0x32c3b7878302ae) (w 0x148c1588a3490eb 0x117c43a84eb0f0e 0x1e0c23f877f0bd2 0x5543cd81591476))))))) (q (q (q (q (q (q (w 0x278425745239396 0x1b6c15582a714e2 0x28d437786e70cca 0x13d427787830f0e) (w 0x5740ab815b02b2 0x5543cd80cb0ede 0x148c3b541559396 0x9d44e7415582aa)) (q (w 0x11d61e084748a47 0x27fa0aac1550f2d 0x32c493477f8536 0x179c474879a90eb) (w 0x12bc1cd84cc91d3 0x22c432286df03aa 0x55c0ac865b0cc2 0x17e4155492782ba))) (q (q (w 0x13ac3c18787124e 0x56c474892f09e2 0x10a4065876f02ae 0x23a60aa877b08b6) (w 0x179c19e88750f35 0x13dc444892f0ee6 0x1dec22d88e90ed6 0x10a42fc479b82aa)) (q (w 0x5543bd887588b6 0x1dbc0ab815b0556 0x259c1ac40cb8196 0x32e0fc80ca82b7) (w 0x1dcc4d180cf1401 0x5543bd845b1112 0x10ea0fcc0cb0ed6 0x1b6c257876f86ca)))) (q (q (q (w 0x1e1c2a084cb0dce 0x7e427a84ef0f06 0x55c0ac80cb0ed6 0x10a43cd879302ba) (w 0x32e0aa877b08b6 0x16042c483e90ab5 0x14b4209858882ab 0x32e065879682af)) (q (w 0x28f20acc3d716bd 0x10a4597415d85da 0x1dae2768ba083f3 0x7ea3b9c5011745) (w 0xed412541fb89da 0x1dee2808a488497 0x1f23c1c4ed173d 0x2ad203dc07b0012))) (q (q (w 0x13c45d5407d885a 0x1e4e1ea81328f0f 0x2ca23cbc4a11211 0x17742f0892d0b36) (w 0x28723cdc0e1065e 0xec2a748e98032 0x24b42f0859b0882 0x226e070832f1136)) (q (w 0x1784479c8f3026d 0x2fc54e88ee924f 0xaac153823b05f6 0x199448282d303a6) (w 0x67414586710c92 0x85c15348ef8196 0x192433288ef03a6 0x199443b819d0516))))) (q (q (q (q (w 0xe6c25748778516 0x252428188770dc6 0x12840ce84cd03aa 0x21de0ba82aa8737) (w 0x23be0cf806303a9 0x2e2a496c2ef0b61 0xf4c2f0497d89ee 0x278617685b29397)) (q (w 0x280621280e90895 0x13dc4964a1d86fe 0xaac59684ae9477 0x240e48184ca947b) (w 0x248e20285131245 0x1284521c37f0991 0x29c607781109493 0x225255ac37f0895))) (q (q (w 0x28b41ad489581c6 0x3c414982d2945b 0x2c4610a817a959b 0x1262594c47f0ffd) (w 0x9042b44b2d8826 0x116421d4b2f8472 0x2d4636d87149673 0xd4a5afc2951729)) (q (w 0x1bee19e828b0df6 0x188a5bbc1510285 0x2de60658483090a 0x3a1abc3570e45) (w 0x11025cac415081e 0x179c2d74b9f8b3e 0x239606588e49743 0x1a2fbc0cb0bed)))) (q (q (q (w 0x32c2fd40078196 0x181e06586068bf7 0x180a4a7c0cb129d 0x32c32946038196) (w 0x195606586548ca7 0x1802327c0cb0c9d 0x32c30746018196 0x7f606581fc8c1f)) (q (w 0x188a310c0cb0c41 0x32c56546238196 0x19de06586769597 0x2aa252cc0cb14b1) (w 0x32c2824aa98196 0x243e065890e8a0b 0x1c9a425c0cb1095 0xc7446340cb8196))) (q (q (w 0x2e8e27a88888e4f 0x2eae31183670955 0x6a251dc5e71475 0x1b125ddc6030c7a) (w 0x11d623a86c58ca2 0x22225dec6030ca5 0x21641724bbf89de 0x6d427484dc9783)) (q (w 0x5bc3d24bc38946 0x180c31b4bc58fea 0x18ec0d3417982f2 0x117456e41a78c9e) (w 0x2f2620285688c6f 0x6400780150da9 0x181c1d54bcb9012 0x10c407d8450979b)))))) (q (q (q (q (q (w 0x7cc01781ec979f 0x2f462ce85d8805f 0x2f4e1198231026d 0x13844b4c16112d1) (w 0x277e4ef84aa97ab 0x11c632686c308e1 0xa9c154802302f1 0x1b0e1ef856282f3)) (q (w 0x137a4b2c2eb12c9 0x1aa25ebc1b7071e 0x245a5ecc47d08f2 0xbbc17382e3035a) (w 0x2f6e0718440922f 0x74c5eec8f50e55 0x16ec2a0819d0bca 0x27ce0ca89f297bf))) (q (q (w 0x2f8614580ef05a1 0x2f8e284850f0bb5 0x142c4a589f3136d 0x14c4d24be58a1a) (w 0x2fa60b781d897cf 0x2fae26e805d09b5 0x2d025f6c50d0a16 0x2f8c4184b41871e)) (q (w 0x2fbe0ce890497c7 0xd3a5f8c5bb10b5 0x4043b14bf38a82 0x2cfc2148b8297eb) (w 0x2fde28d86229707 0x133c5fcc2b1136d 0x164c5214bfb8a82 0x1f645fa82e697fb)))) (q (q (q (w 0x2ffe1bf839e97eb 0x1c0c32488e317c9 0x283a5f2c56b0e16 0x37433d4a0f80e6) (w 0x30062ef88308cf7 0x2c4a601c5130ac9 0x1762602c2d30b2a 0x12ea603c5090a1e)) (q (w 0x814604c4bd174e 0x15fa605c50d0a12 0x303640485ed0832 0x1434284850b15ea) (w 0x8141418285105a 0x302c40a4c0f8416 0x126c0a887629823 0xc4c18e8be29827))) (q (q (w 0x303c275882c97c7 0x303e1058205050a 0x305660784ef1059 0x142c60a8af51059) (w 0x12f260ac8090a1a 0x83c105881510fa 0x1f8a43ec50d0a12 0x2c4a3f1c50d0a16)) (q (w 0xc746004c17949a 0x300618985090a1e 0x16d460cc45d1349 0x13745f684db03c2) (w 0xedc285882d09de 0x303e60a8c0f0a1a 0xe259cc4291671 0x1a1c1ac4c158852))))) (q (q (q (q (w 0x30762c58a429837 0x188a60fc33f10b5 0x30041ad4c218676 0x5de01181769847) (w 0x309610d821f0959 0x1952613c45f1059 0x2022614c3150636 0x309e4168c271362)) (q (w 0x20c2439c87306a5 0x30ae2f4882917e6 0x39407781f90ff5 0x96c3e28c010df6) (w 0x17b46154c2d8fb2 0x25d43fd847f1012 0x30b4178887d0b6e 0x96c44487d9067a))) (q (q (w 0x20b46138c0f103e 0x17b45e3880890fb 0x81414282f30b5e 0x16d43d782c90416) (w 0x11fc21487fa984f 0x16bc2d285ed1012 0x12f460585b50566 0x1434284850f184e)) (q (w 0xace1058205050a 0x309e146828f11c9 0x23d41538ab303a6 0x19fc340851f113e) (w 0xc740b7835b126a 0x302c41888150b76 0x207c12d84ff0bce 0x81414287af181e)))) (q (q (q (w 0xbb42d787c50416 0x21f42da82b30fb2 0xcf4039886e83a7 0x74a159c7d9033a) (w 0x14242858c0d1362 0x81443e82850506 0x188a0e9c82d0416 0x304a43ec317063e)) (q (w 0x15f42bd82830b5a 0x74c1058205050a 0x814142857b1392 0x2022141c1d30416) (w 0xa0e141857d88fe 0x76432286831845 0xbb43e2807302de 0x15ec3d788a504b6))) (q (q (w 0x81414284f1102a 0xa0c3fd81d30416 0x303c40f825b0566 0x306c38542838f5e) (w 0x18dc40482b39792 0x7a412d8bf31062 0x20a42a084f5102a 0x207c0e9828309ee)) (q (w 0xcf45fa457b981e 0x7a42bd89b1866a 0x301a0f4c1d30506 0x202428988310bd2) (w 0x22c437f8bc90aca 0x2054250825b1486 0x13dc414854109ea 0x303c40f81d30506)))))))) (q (q (q (q (q (q (q (w 0xa0c0f487fa8507 0x211455a41e9905a 0x15ee19a8ad48507 0x78e02881e30389) (w 0x7140e1805d15fd 0x7940ed84bc8387 0x2b560f4850d0a12 0x19ea5fac5eb0bc1)) (q (w 0xa544b785a5018e 0x1434105850f038e 0x7a441681db181e 0x1fec077890c818f) (w 0x794416825b12ea 0x31c0d987d903c2 0x71e18980cf03d2 0x6cc3ec8195110d))) (q (q (w 0xafc063c289018e 0x7a40f081db038e 0x71c06382c2838f 0x31e0f481db03c2) (w 0x71e51a8b2b0ddd 0x25d20edc2a506b5 0x20b40f481e503c2 0x96c60081c683c3)) (q (w 0x7a40ca8c0f103e 0x2b5440a80c70f8a 0x2022063c1e10ff6 0x116c0e141c79366) (w 0x1fec5fc8a3483c3 0x74c278881503c2 0x1ebc0ca881f04b6 0x82c0638205050a)))) (q (q (q (w 0x31e4168c0f03d2 0x74e28685090979 0x205448a82b11451 0x1504004818d03a6) (w 0x82c102881f038a 0x7960ca87af0f8a 0x136c4048c190b5d 0xedc0f28af5037e)) (q (w 0x1ebc13688610a1a 0x31c2c0882905de 0x15a20f2c5090a16 0x1c2c3cb89eb0732) (w 0x18fc32486db1162 0x20a42a0826d0c82 0x142428580c70b02 0x1604414826d14c6))) (q (q (w 0x5bc284850b018e 0xbbc3d788610f8a 0x14340f284dd103e 0x21841778c110a16) (w 0x13745f681c083cb 0xa16603883083d3 0x1434105850b03d1 0x19ee45e8be083d3)) (q (w 0xcf433d892f0ff5 0xbc43e2831d0fb2 0x74a443c1e5050a 0x27945ef881502ce) (w 0x7a4136881f033a 0xa1419e88870f5e 0x142c06385811052 0x16c40f287d90a12))))) (q (q (q (q (w 0x7942f4857c83cb 0xa144ba87fa850b 0xa145c187fa910f 0x202457a88870b56) (w 0x143428581e50bd2 0x67449c4285876e 0xb4405f8178910f 0x6941458bef0552)) (q (w 0xc7448e89410dca 0x1cc433286710b76 0xcf45f88729109e 0x1f640ca891c817f) (w 0x143428587e309ba 0x16d422f81c68fc7 0x83c5da843c838f 0x22f608081f8841f))) (q (q (w 0x1fec21485a5041e 0x16ac287876308fe 0x83e0f2850d038e 0xcf440f826d17e5) (w 0xbc43ec81e90f5e 0x71c142883105da 0x83c40485ed1052 0x2fc40f476383ca)) (q (w 0x19c43ec87e3122b 0x1b943d7872305de 0x1d8c3e2831d0eee 0xa1441885bb038e) (w 0x83c40485ed1052 0x9b45ef476383ca 0x7a43d7833d103e 0x20c417682f10fb2)))) (q (q (q (w 0x17b441481c7050a 0x59c0f2820f1012 0x7a63b1881503a6 0x7743ec84dd1229) (w 0x7a43e28c0b05de 0x20a43b1881503a6 0x71c10788090bda 0x142c0f282851062)) (q (w 0x1b740e541c78a1a 0x1c5c38e871f1162 0xdfc4f541cb8942 0x79645287fa83a7) (w 0x1b942b2835110b5 0x1bac42786ff0e5a 0x150428986e71162 0x29240f241e98b76))) (q (q (w 0x301c418854103d2 0x13d440a84f71052 0x7960e384ef103e 0x11fc3fd83b71705) (w 0x17a440485a7041f 0x71c3d784ef03ca 0x12ac1cc856283cb 0x1ca439686db0e0a)) (q (w 0x1fec0ca89b117e2 0x7a44f58a491452 0x15040f288310a26 0x207c40a88290942) (w 0x1ebc27784f509ee 0x272440441e5838e 0x15f2142c8a51262 0xd4641482850bda)))))) (q (q (q (q (q (w 0x16944d882890d6d 0xc740b7842903c2 0x82c28780030f8a 0x13ac0f281c90a1a) (w 0x179c41885ed1012 0x20a42788815050a 0x7861a887fb038e 0x129c27c851317c9)) (q (w 0x56a142c55d0392 0x1914324815b8d06 0x5bc5e387c486a3 0x10141a881d9094e) (w 0x2f221dbc26d00e6 0xd942a083a70d3a 0x205427384c1103e 0xd440ec8167076e))) (q (q (w 0x71c286850900e6 0x78420281e504da 0x145c28a862286a3 0x71c2d38c06876f) (w 0x2de405187d88a1b 0xc4c18b831f157a 0x16ec3e283ff145a 0x1cc051c73d050a)) (q (w 0x13fc1028add1062 0x20240f0826d038e 0x20540f281c906a2 0x2acc4ce8602850b) (w 0x23d442a865314a2 0x19f434085491092 0x1f6419e8359069e 0xc4c18b831f157a)))) (q (q (q (w 0x1cf42dd87c5145a 0xa143fd86371062 0x78413684ff040a 0x7940e483511012) (w 0x28c4184285902a 0x11743fd80730a1a 0x71c27f8205050a 0xd4440481e104da)) (q (w 0x28e40a81e50392 0x39408989c70c4d 0x20c445c833505ce 0x6540ce87d915ba) (w 0x2024136837f17f6 0x15040f2807306a2 0x28c273881f03c2 0x70c4d84205838e))) (q (q (w 0x1fec31b88311172 0x784136820b040a 0x7940e483511012 0x71c05184e7103e) (w 0x70e090835a8147 0xd44404845f0145 0x7861fa84948147 0xa9a0f2c1e913d5)) (q (w 0x16a4603420582de 0x83a105c0a3038e 0x20a427580a30b5a 0x23640ec420f838e) (w 0x1f145f1816f06b6 0x9ac52d87d905da 0x83c40484190e8e 0x1ebc40f881500e6))))) (q (q (q (q (w 0x13dc27584f10b0a 0x31c284850b1052 0x31e0e380a30b52 0x207c3ec80bf0f89) (w 0x71c27782ef05e2 0x82c41880c70146 0xa161ab86e4841f 0x23d45288ab3129d)) (q (w 0x19f4340819b1092 0xc7c327835910de 0xd3c2a48285062e 0x1f1417687d9067a) (w 0x139c40a873d00e6 0x16ec0e380a309fe 0x1ebc136820b1062 0x26da1a8c0c7041e))) (q (q (w 0xcf40ce8bf117ba 0x1a1c4b3450984da 0x142e202835b1172 0x1dca286ca2f17e1) (w 0x1c14463856907f2 0x19fc3418655109e 0x13fc49a835b0a36 0xcfc19c85410b76)) (q (w 0xbb43e28be30a1a 0x71c2d485090fb2 0x1ebc1368351103e 0x31c1058831041e) (w 0x15c1ca40a38146 0x71e0688bcc818f 0xb3a105c28d054d 0x94554420f8522)))) (q (q (q (w 0xd4622c8494859f 0x13fe0b5826303b1 0x182a205c6b30815 0x143e216829d01ee) (w 0xff41d383c70915 0xd9c378848a8afb 0x17ec32c45a787fa 0x182e139806b00ca)) (q (w 0x15a232cc3391589 0xe9a2a3c3df0a8e 0x66c4a746b380e6 0x9b42b546f18c9e) (w 0x16f423285cc8e8f 0x3a407686068ec7 0x16fc18c85ce8eef 0x1f1608089368f5f))) (q (q (w 0x1f6618f826906a5 0x1f8e2b482190ac5 0x3bc02280431809 0x183e3078638808b) (w 0x6a23fdc459092d 0xce4329460f8c1e 0x28c4164809867e 0x20564f7885a8147)) (q (w 0x37c4e1481f8a82 0xb9c0ca84ce9053 0x20c62c584ca905b 0x253a201c46d0805) (w 0x914265486f81e6 0x64c0f74245847e 0x18c0768110922b 0x26c630188089263))))))) (q (q (q (q (q (q (w 0x173a3f4c32f0fd1 0x8e40d549b38a3e 0x7624e1c1d503b2 0x12c0ea49ef80da) (w 0x28b607680630896 0x173a517c5eb16fd 0x7dc0d54abd8b7e 0x2b762b1882695ab)) (q (w 0x75a595c33d0bc9 0x15aa588c1d51622 0xe043034b7f84e2 0x5cc1574bb58756) (w 0xc7c4d94bc78636 0x2e465c8864e9367 0x2aba5eec1bf09bd 0x8c0ec4aaf803e))) (q (q (w 0x18e44e14bdf803e 0x2f9610c81d897c7 0x242105c3190415 0xcc5c943198486) (w 0x58c0b082e08067 0xe0403383a29727 0x2fb62cc84ba80cf 0x293a5f7c4e50975)) (q (w 0x14cc0c64a4f81e2 0x2fbe2518bee97f3 0x23e2108c0a30421 0x28c38348f98146) (w 0x210605188408e0f 0x25c2483c0a3120d 0x28c47849718146 0x17fe05185fe91e3)))) (q (q (q (w 0x3a51cc0a31471 0x28c00a400f8146 0x660518018802b 0x2b6254dc0a31535) (w 0x28c4fe4ad98146 0x1e0e051878293fb 0x2e521e2c0a30789 0x28c4744b958146)) (q (w 0x245e051891691d3 0x25a25eac0a317a9 0xf041cf40a38146 0x3cc1c0844a92d3) (w 0x2fee00786f881e7 0x1b1a600c33b0ca5 0x1aba602c00f0032 0x545fd4c078032))) (q (q (w 0x14ac25e4bfb8032 0xb0a605c4f30302 0x158a606c16302be 0x20401e4c0f8792) (w 0x304618e85d4807b 0x301a5b0c4e916c1 0xd4a603c00f002a 0x5e61538179042a)) (q (w 0x304e18a831b0ca5 0x2d82258c5130961 0x9d40594b61830a 0x4bc09b813d120e) (w 0x9f41084c198102 0x46c1084c1b84ee 0x241c09b8131010a 0x25960c289649847))))) (q (q (q (q (w 0x30ae1a383450421 0x17825e9cbd30bbd 0x5cc1534c2d8452 0x546024c2f8636) (w 0x241c5018210980b 0x293c11f81a89407 0x14444ef423f959a 0x3dc07e86d493bf)) (q (w 0x30c61bf8804959b 0x22aa619c5490bc9 0x27745e148ab868e 0x15bc2704c35975a) (w 0x17ac2068498986f 0x30ac4ab82109873 0x20b619a882c92af 0x1592542ca8506a5))) (q (q (w 0x241c5e94c3b8a92 0x168417483471856 0xd1c58f4bd38b32 0x30f63bc84dd13ba) (w 0x30fe0b18b8d0f11 0x13cc5f6c52717d9 0x3dc3f74c4195c2 0x1e2c26f4c4381fa)) (q (w 0x1372622c4ef0f17 0x310c3b34c4793ba 0x312e2f485dc9893 0x9f4626cbe703e5) (w 0x9544ee83ed0422 0xb9c27788590ef2 0x313e172829b0b42 0x265a628c4ef0b61)))) (q (q (q (w 0x21a43724c538302 0x315e037874a98ab 0x1cd262cc55309b9 0x2c4a62dc40f082a) (w 0x1d4537470d8e1a 0x31762f58ae094df 0x317e29384f30979 0x16da630c5330421)) (q (w 0x1c2a631c4f70bda 0x1ee45144c658d0e 0x31a611b821098cf 0xb1c14b817d0421) (w 0x31b64b88c6b8582 0x31be36a803f0c05 0x2fda537c27b14dd 0x35c36a4bf78a32))) (q (q (w 0x31ce004819298e3 0x2eea63aca091889 0x47439a4c77965e 0x31ee19282c498f3) (w 0x44a63ec14f0ecd 0x1bc138898d931a 0x192e325811298ff 0x3162640c69f0749)) (q (w 0xb42641c2110146 0x1af433886eb17fa 0x2a1235ecab50d82 0x98461d4a85867e) (w 0x30ee032811097fb 0x14fc2704c8581da 0x32260da8c4e990f 0x5e2645c56114c9)))))) (q (q (q (q (q (w 0x31120bcc6870cca 0x30ac48b4c8d836a 0x21c6438835a922f 0xd7a647c9d11451) (w 0x11242664c9193b6 0x5e60bc87309927 0x325607b80fd0d5d 0x15041bf89c71615)) (q (w 0x325e27a85b49617 0x70a64cc40d0e69 0xba20e1c06f04e2 0x4841aa4c9b868e) (w 0x327627a892c8243 0x314264fc11d025d 0x7a40e94ca185de 0x329631d8bd89947))) (q (q (w 0x329e0af816103d9 0x314a643c379190d 0x14c439a4ca98b32 0x1a742b14cab8bbe) (w 0x32b6382856a8d3b 0x842600c3371801 0xba42d0829b18b2 0xbbc6444caf9856)) (q (w 0x7ec4838a9a9913 0x32c61388ae89537 0x1e52659c2ef0b65 0x200a62fc15f18be) (w 0x285265ac805160a 0x13c44084a15880e 0x19e452b4cb789d6 0x32e64ee8b008cf3)))) (q (q (q (w 0x275a5e4c7051791 0xaba65dc379032a 0x22bc38a4cbd8626 0x27fc10848af855e) (w 0x32fe04d821093ff 0x2fe625d8bf9097d 0x137a660c05909bd 0x25c05a4cc3988e)) (q (w 0xba40dd89fe998b 0x216458f821093ff 0x177a58fc29b05b2 0x25e41574cc78a72) (w 0x332e072814a9993 0x27fa666c52d0b11 0x14bc10849ff9856 0x171456785e10a5f))) (q (q (w 0x273a667c5dd0b32 0x3f44d249cf84f2 0x6ec61c84e1195e 0x1602668c907029e) (w 0x1dfc1084cd3848e 0x334e1298cd28eff 0x63266ac2210b11 0x335425e4cd78012)) (q (w 0x88425e4cd59812 0x6546434cd99812 0x17145678210990f 0x154c6684cdb8b32) (w 0x522668c9070662 0x33446674cdd9856 0x2bde2728af699a3 0x1592548cc2b1521))))) (q (q (q (q (w 0x1f941534cdf8e02 0x2c323f2c3130a22 0x21466249e993d2 0x53408482110ab2) (w 0x33866158706998b 0x2c7e6708c2b163d 0x338e0cb86031825 0x339632086b91459)) (q (w 0x3182673c2370c45 0x30ac3bf4c618b8a 0x1dea3bfc5df0a66 0x18c089477b8786) (w 0x33ae146862299d3 0x1782676c3d10f21 0x318648385dd18c2 0x326a676cced0bb1))) (q (q (w 0x30b44cb4c9b8376 0x2e545564c2d8a66 0x2fe61b28bf899df 0x1fb2678c2611825) (w 0x7c5ef8cf3928e 0x33de04383d899eb 0x30b46308b1f1521 0x21cc1544a918946)) (q (w 0x78a439c28b067a 0x116460a41e3848e 0x55e2f58156848f 0x317a1a8c14f06a1) (w 0x8642824b1f82ca 0x2e0e22d8b828a0b 0x31aa60acc0d18d9 0x30344204c5f8d12)))) (q (q (q (w 0x2fde2808bf69083 0x28e21dbc501076d 0x1411f4a39981a 0xe6e0b7839a847f) (w 0x2a6a606c00d1831 0xcbc4494a9b89da 0x2c74004854e9833 0x177c2d184410972)) (q (w 0x38416382c10b3a 0xe41bb4b1d865e 0x1e6e3cd889a98d7 0x1dfa44dc14d14dd) (w 0x5945e9477f920e 0x2f4e0a68c0c94df 0x29c2606c9db1601 0xf9c26d4a7180e6))) (q (q (w 0x1dee3bd856898db 0x17742f085c50a5d 0x314c108452f920e 0x33e63bf85990b8a) (w 0x312a67dc06f0229 0x19141cd4c4b8626 0x6d461e439b9162 0x33f62ce82e8987b)) (q (w 0x5240a280a118f1 0xd1c67e85df0a62 0xc4c0a78cf9035a 0x266c3d94c798f32) (w 0x33e640483589337 0x286e6158a1b12ad 0x86c5ba83ff16f1 0xd6c19c833f0bc6)))))))))) (q (q (q (q (q (w 0x2ae4382868506b2 0x9b4039862d0c5e 0x86e41587b31336 0x24fa42bc8570c4d) (w 0x1c36077870d0b26 0x193a036c06d1319 0x7624c6c94f09fe 0x103c24c4cf399e6)) (q (w 0x34060a7849899ff 0x44a681c83110b5 0x21244228855008a 0x341e33e86811a0b) (w 0x1952684c5e7166d 0x34361348d0b84c2 0x2bda687c5571349 0x1e0a57bc4a31752))) (q (q (w 0x17ac2ae8b1f0a4e 0x1dac5f38bd49753 0x17723b5c2090aa6 0x95461a4bd58b32) (w 0x344e0728b4c9a23 0x20fc516828d1721 0x227c42286450556 0x189c316825d04c6)) (q (w 0x5bc08a8ab90c52 0x1e9c401880700e6 0x5bc44f8cbc945b 0x1ecc40c8629199e) (w 0x28b44cdcba51336 0x2e943de4a2d898a 0x26b2516ca2d0f92 0x1ef44d6c07302de)))) (q (q (q (w 0x1f2265ec7a71006 0x165465e8ba51336 0x17ac406499b945a 0x11fc4cd85e7145b) (w 0x15f414685049337 0x1a7c36b82ab0e2a 0x18c412e889f0db6 0x45455c86290c5a)) (q (w 0x22ba282c16f00e6 0x1c560b7889f0db6 0x39467081ff0a5d 0x1c5431481110ece) (w 0x1cc282880d0bd6 0xbe43e487b31032 0x15742e5899b09d6 0x2e942828780915f))) (q (q (w 0x1e143b884eb0bce 0x172c45787990eda 0xbcc5c745058aba 0xaaa282c5050fba) (w 0xaae14780e9156e 0x1aac06c842d09ad 0x135e57e82e9037e 0x2f1c15781750195)) (q (w 0x22be44f8b508197 0x24424cdc80906a9 0x22bc66f4911888a 0x2ade2c78c32915f) (w 0x2bf6419897f1015 0x5bc5a8c0731571 0x25fc4014cbd84da 0x32f457e4cdf9032))))) (q (q (q (w 0x25fc3d34d1599be 0x25fc3de4d178f66 0x11fc68b8d150f92 0x1c544a94d158a0a) (w 0x205c40580730bd2 0x34641368b509a33 0x19045314b5182de 0x17a45a5875c9a33)) (q (w 0x13f45a8880308be 0x284c1bb4b5188fe 0x166c0a980df0876 0x17a422f83131896) (w 0xaa44048ab69427 0x227c3018bc70196 0x19f433f80e910ca 0x1cdc509835b121a))) (q (q (w 0x1eb4037806b00ca 0x37c26b490d8f52 0xcd462587530b3a 0x18bc342835906b6) (w 0x26c226bc90d022a 0x19fc087835501d2 0x32c331889f0c5e 0xada486c06b00ca)) (q (w 0x32c154838101da 0x18a4313889f108a 0x1cdc509890d022a 0x135c134826104e2) (w 0x17a43d187a90f5a 0x1ecc3d387b108be 0x15bc47f16a2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(3,220453289377796),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(20,53198639737299335484866695),(23,8560118009301034123397),(25,98967322140813),(28,14497235077),(30,7231862348606625349765),(34,12618969110134265028615),(42,113260906021007),(51,1477228511097069575),(54,279249567927681041),(61,11275468937),(62,14496997523),(71,720663361620533263),(81,1040433780048076967),(82,29059162171),(87,1121523314164293729),(95,563012082740944949),(96,155037179535383),(99,126457663250575),(101,762603104460526585018107199494),(121,1540278906819895303),(130,4612194981816908046377),(132,131957436063918),(139,180326417072145),(144,34088887156744),(146,7010614016860560212110),(170,77380144848956866029813934),(171,9335137996365679403184),(172,138554573168781),(173,1945788143073099824),(174,1121500773102297223),(187,10773132750418941878293),(188,7768410484947010900460645147361286),(189,10773348927599370608644),(198,810742502202318980),(199,1026915284316102788),(200,508960090381402120),(201,1026919682631049348),(211,262460819745340580137078677510),(212,10847144907794660253702),(213,10847144912193109417990),(224,819750800968704134),(225,62126433665041),(226,1035923583082487942),(227,262470492037476325643882905604),(229,115154353777909426801123369),(230,103366241173668),(231,217710416633932),(233,1612350795918647383),(237,1441181021038223381),(239,193520556802065),(240,123709554950225),(241,126455716831369),(242,563012082741321798),(244,1616860993286889573),(252,16711868566),(253,1085494517078286505),(254,1806001728584532012),(258,11363649245956354228265),(261,1387177408666705956),(263,1396149973305188390),(264,102266259734690),(269,1116985074148630548),(287,93702598165064096694992915),(290,1612345298024652847),(291,15101255813),(293,62871780369240584889786503),(296,6789226074074929946774),(306,1711436585126035516),(307,175925887344657),(321,1860043276791988246),(322,37783433377473434231472176),(323,1080968925809049744),(336,837769598330101906),(341,391842307055452179),(344,2941225),(345,508967237542461488),(347,42041703721952723067094147267685687316),(358,1950088878442749960),(359,310776963134562310),(383,126035017979635242799349786),(386,1135011022027194523),(390,124258908332187),(391,175925887311889),(396,1216014784571498502),(401,170982246301751),(421,12819284126),(422,227057339318334),(423,4612194985665198800944),(424,123709488234655),(427,209461126332464),(430,887298196832829572),(431,896305396087570564),(432,950348591616016516),(433,124804368744580),(443,125358017388676),(451,99143944944950097314693188),(453,968389382498336903),(456,126458200178887),(457,153935184723973),(458,126457663250566),(459,126458200121478),(461,128463605808585524549951529),(469,1837526928123871308),(471,923326993851793540),(473,932334193106534532),(475,34156176249234388490338350),(476,986377388634980484),(477,119860593524899),(482,1139540459775164578),(486,129661279064764051601522700),(498,196819494387791),(509,15053052129185513554001),(512,1130522268155822230),(513,1585335794821341201),(517,277330608876325199904686833680),(531,1801489334743490578),(564,137453652033695),(568,3911142140323983638604),(570,37480611536681379645997132),(594,15436906723),(596,7464659628802952667877398832029704),(600,13134644792563807584292),(616,131407277514886),(639,1333121018059104264),(642,5132046386646686779333900090392596),(643,208915598762076),(644,563012082740944937),(645,4612194981816639651888),(646,4612194981814290841648),(647,12282224787),(654,1603350193599430733),(656,13429734148748914294828),(657,62870599741582824055120008),(658,13429788191944442740780),(663,1153060609002422434),(668,1080994217999302828),(669,1135039063399170220),(670,1135037413527748780),(675,202317723459632),(679,130307430326404),(684,131957436039342),(685,131407076245678),(691,15680241429891399680048),(701,828762947890700311),(702,1585447395251560456),(715,1860053722890649650),(723,13135667103081949831245),(740,138555311210682),(745,2548009),(763,213856219611140),(764,14497234965),(765,216055242866692),(766,19931512840),(767,8301953676907440758934),(768,1751958533056086060),(769,222652312633348),(770,1396172513025081391),(771,224851335888900),(772,7748447747163028619411),(773,277313379838514095941117673481),(774,14094467093),(775,262474118076930293647676858374),(776,21542125576),(777,1445717610041311280),(778,11364140213082998087730),(779,3318031),(781,3481873),(782,3547409),(784,3173083187703512612868),(785,32039854985043497118449708),(786,1256562576193077324),(789,1333121018595975206),(791,3514649),(792,3547417),(793,3350811),(795,1139547610023649464),(797,3252519),(801,137454121574547),(802,3481897),(804,3547433),(805,43985028694024),(806,1751958535203831884),(807,1783483730447679532),(808,1806001730732277836),(809,1819512527466643500),(810,1842030525603495980),(812,25636487227),(814,100615985479827),(815,3121461),(818,3547445),(819,76473745654672370307825840),(821,3449143),(824,3547447),(825,1824016129241759820),(826,3252549),(827,37480611392548597437677612),(828,591805464999363113123472277638),(829,391847256468676661),(835,3547457),(836,103366442524835),(838,3318085),(839,3318087),(841,3318109),(842,13135027617773587808292),(846,1481746407194722384),(847,3481929),(848,986391683225870484),(850,80273342496875),(851,277332120402588647808677019694),(852,1783483732595425356),(853,756685010740740136),(854,1026900988382969956),(855,1134987379439861884),(856,1080944183911415920),(857,180325276221481),(858,963850593599782998),(859,279256165802983460),(861,3449175),(862,33249260460539738191224854),(863,3514711),(865,1657386792662171727),(866,1571814550109012044),(867,819735405523927094),(868,1035908187637710950),(873,3514721),(874,1008886589873487968),(877,3416421),(878,3449189),(879,3481957),(882,14020088513050473963580),(884,3449191),(885,3481959),(888,2150079035656061487387155575750660),(889,277331515939669833294834925612),(891,1896106156053831718),(892,810728206269186100),(893,270246217769156630),(894,15053047628335000698926),(898,3481969),(899,8523251547150365327510),(902,3800421137436423675942),(903,1153060609002791128),(904,1071984270167023814),(905,65591494578024475350147206),(906,126039962567257065372590100),(908,279253416688271382),(909,15385039458423552778281),(914,1724940787072729168),(915,208915598639157),(922,136354073264332),(926,563012082606710825),(931,1657386792527724585),(935,8781695141208258961583),(945,208915598770267),(949,4888635188481643205669913334481065),(951,14497235013),(953,224307687694414),(955,224855966539780),(956,8560329705973257527465),(957,61147003104704681321083656176239247404),(959,76473782494087081736028319),(961,77380587593334832286212258),(963,9335174030110768922792),(965,8560329705974331129990),(966,1603411766250586148),(968,9445872513900076630220),(969,923346238124064922),(971,13134545706772720951337),(973,17181941941),(977,9445872508401713086612),(983,1711436585125765173),(988,2941239),(994,123709488029855),(998,1035926876180766772),(1004,1441220607819104301),(1008,1080990366486618164),(1009,1657386792661942317),(1010,71635828136344082803212324),(1011,34088887173140),(1012,76473708702606087356154004),(1013,68915708522567426263744660),(1014,1477242806694608904),(1015,136349240836228),(1016,436899746759081992),(1021,140752589611168),(1028,222108462866476),(1034,115465624150921100168577086),(1039,14094924823110015828030),(1044,15369699461),(1046,886420685468218481171663208511),(1048,1612356293946564646),(1052,139105000063037),(1053,2892057),(1054,855785096552554646),(1055,10920927384338228887560),(1056,6789226077373397647508),(1057,34156213174253781957345348),(1058,3383639),(1059,3210102802482377187369),(1060,3383607),(1061,51509735027116656698627264127892078596),(1062,279253417023684628),(1063,3416445),(1064,3121505),(1065,923346238124015764),(1066,3449113),(1067,1265541735216627734),(1068,1071984270166614182),(1069,1720442135448969278),(1070,1080994217999302821),(1071,1396183508611162134),(1072,1153058409375260853),(1073,1153060608667222164),(1074,3383679),(1075,3137917),(1076,3121521),(1077,4612194984565821636688),(1078,1612349146651205702),(1079,14647106637931078631428),(1080,23689920560),(1081,270246217769156628),(1082,16711868437),(1083,11363649242107861958661),(1084,210015110414398),(1085,27917778992),(1086,37782842978067640652111918),(1087,3137857),(1088,25703202864),(1089,4612194981816908087334),(1090,1044961022799618212),(1091,563006581961564201),(1092,1121523865061089449),(1093,21475287088),(1094,1139548160853377249),(1095,34156213174254881468891184),(1096,1153060609002873020),(1097,103366442524819),(1098,896315842521899142),(1099,14497276052),(1100,1603336997244919844),(1101,779215654939140231),(1102,153934379515921),(1103,3416373),(1104,1153060609002676412),(1105,1265544484197122068),(1106,140754200223928),(1107,8781695141206178586793),(1108,574474002033391384641664237702),(1109,6789226074075533926550),(1110,1153058409375244457),(1111,279807698323486957053413761044),(1112,3383655),(1113,2941285),(1114,950360688727212182),(1115,1860048775424024646),(1116,563012082741002288),(1117,8523224525002509770911),(1118,136903627563167),(1119,1121499673590669445),(1120,32988570238984),(1121,68725651243063),(1122,32989040254996),(1123,208915598639164),(1124,3121463),(1125,180333127974920),(1126,170427993702438),(1127,30239925600294),(1128,27649359932),(1129,32989040230438),(1130,68725651259452),(1131,2531625),(1132,2629929),(1133,2582850441485029261320),(1134,1017933926403367090),(1135,1400688211777126460),(1136,14496079893),(1137,3449161),(1138,262474420308376188456381071364),(1139,436899746759098376),(1140,981897982156251301),(1141,231452566929416),(1142,1612345298225651719),(1143,1333122117302255623),(1144,76171182117838041390874820),(1145,8855504633849214926996),(1146,3449129),(1147,4612235510914415722556),(1148,76171182117838041390874757),(1149,1387141674270367780),(1150,1878069772278399036),(1151,1463728159052120140),(1152,828762948898160788),(1153,108210298332287599078989862),(1154,1396149973036736550),(1155,139100905914530),(1156,13134536697924198768681),(1157,6715398557137041014926),(1159,218256749289476),(1160,92365487005736),(1161,2810167),(1162,4706083583113257583045430704406660),(1163,75262384554053699334561942),(1164,950360688592978068),(1165,1711436585461653596),(1166,170427993727014),(1167,1139534965237235890),(1168,13134568224770857803817),(1169,4612194980717128286268),(1170,23689936956),(1171,77380587588826831726575764),(1172,279256165802983444),(1173,193521630584924),(1174,1153058409375260841),(1175,140754200363223),(1176,1261055727171174407),(1177,563017030878871612),(1178,563017030878797872),(1179,15101255830),(1180,68723168157734),(1181,118761685811348),(1182,18790817814),(1183,26297162157928486757777430),(1184,1711436586065731629),(1185,14020088513050473570349),(1186,3514697),(1187,2695465),(1188,13208364209366676987945),(1189,180325276237865),(1190,18791718920),(1191,218254266122244),(1192,75868175800576053846638739),(1193,27917451272),(1194,1603340847750209572),(1195,55314776489015142755066006),(1196,14362591329),(1197,1017933926738911410),(1198,180324605132841),(1199,18791718932),(1200,14020088513049064480837),(1201,626461136084909589234153734276),(1202,1031427681043259561),(1203,1945617166800248880),(1204,1477231810236170308),(1205,1477242806694625288),(1206,1477242806694625321),(1207,1121496924677243028),(1208,103915996954786),(1209,138552827412577),(1210,136904768676024),(1211,4169459609949858037808),(1212,2531609),(1213,2924873),(1214,1139547611097137321),(1215,139104932921569),(1216,120411020517574),(1217,92370050818182),(1218,828761849185280148),(1219,2695449),(1220,22078980104),(1221,1121499673590669476),(1222,49183586029541293431822139553807908868),(1223,11275468809),(1224,508960088904769556),(1225,436899746758688776),(1226,1121500773102297238),(1227,9335097462319832473764),(1228,279253416017051656),(1229,1819630178432155692),(1230,153935319212039),(1231,2629913),(1232,26391030841364),(1233,16711868564),(1234,117661570228358),(1235,9445854489603680559238),(1236,1044961022799282309),(1237,117661570228391),(1238,454892702778335252),(1239,18790916101),(1241,1711436586065633325),(1242,846764701547397267),(1243,162730942472230),(1244,117659958779958),(1245,7674638263316085088398),(1246,15385147558008749203476),(1247,22078996488),(1248,72845455256526777146785932),(1249,732949363068065805943653335046),(1250,1117010917370028164),(1251,15237506057473788264470),(1252,140754200305848),(1253,1153060606586691772),(1254,1477242804882251784),(1255,72845455265533977341075592),(1256,197370525368382),(1257,16845930644),(1258,12819210398),(1259,1121523316177813670),(1260,117658348609669),(1261,896317493198864519),(1262,131957435981998),(1263,8744211608381459824648),(1264,1153058408301519029),(1265,508966136084504593),(1266,4612194981816907989030),(1267,1855545176266244144),(1268,34156213174254881670037540),(1269,1612350795918647366),(1270,1657386792527913008),(1271,1333091880732491793),(1272,23958028296),(1273,1071983720074371111),(1274,1040455766186188839),(1275,1121523316177961144),(1276,9187564043226247266488),(1277,71937838568131166416920721),(1278,828761849185288354),(1279,5071174386037333283627667668852886),(1280,188022327394323),(1281,76470978332271153312424084),(1282,9445872513900143747260),(1283,1080981565830127687),(1284,1044962122310688903),(1285,4612194984565083340848),(1286,1022420481855627428),(1287,180333128056873),(1288,1022418282630906004),(1290,1477234008655208465),(1291,8523224525002509566087),(1292,1612349146651090982),(1293,55314702657001752064344209),(1294,188023401275411),(1295,1031425481885761669),(1296,1076461478293684399),(1297,828762948898250902),(1298,1121523316178034872),(1299,4169428069906106163208),(1300,1612349146651205670),(1301,131951059410985),(1302,1157564209100103776),(1303,1139543212245655733),(1304,72846082459336082153635976),(1305,846767450393575557),(1306,1612345298226176038),(1307,139104060145787),(1308,828762948898046100),(1309,1139547611097129129),(1310,30528992813381748808515604),(1311,139104932864184),(1312,175929444237353),(1313,1612349146651181143),(1314,139102919516319),(1315,118209647992979),(1316,1612349146651205719),(1317,1477236207812411397),(1318,1396161518378606614),(1319,1396163717401862163),(1320,170428463505427),(1321,31133566403654604560826376),(1322,7010483411371250819207),(1323,70126220951332925597876358),(1324,234198726703366148),(1325,463901001410486280),(1326,4575269962973801201740),(1327,558504634151977036),(1328,13208332681418425950249),(1329,162730942472228),(1330,1711436586065690677),(1331,14497235125),(1332,118761350144133),(1333,8523368657781697724548),(1334,1396183508611162150),(1335,626466273170921565792062587028),(1336,1261055728110870548),(1337,14093426709),(1338,1657386792527913040),(1339,13134644792563942072388),(1340,208924121587772),(1341,1711436585461653564),(1342,1026936176379338912),(1343,208915598639163),(1344,1026924081281564832),(1345,1117010915759415428),(1346,1720550987703746607),(1347,18791702536),(1348,9150431836806961201300),(1349,18791718953),(1350,1720545485649223727),(1351,1715930838434857028),(1352,42540427889221033949471310533543321750),(1353,195720251220004),(1354,1396146124343336982),(1355,9335097462319832539309),(1356,1711543788650594349),(1357,77380587593332081292550306),(1358,1612345298024325127),(1359,1603340847884836932),(1360,1603336998922854436),(1361,14430011540),(1362,21475860539),(1363,1477234009393643528),(1364,234199826416320516),(1365,108312969494662),(1366,7674638256168252850309),(1367,1333088032240345093),(1368,14429618245),(1369,1333121018260430853),(1370,1540287703248683030),(1372,216195324518236168),(1373,14430011573),(1374,1711436585125773371),(1375,138555311210687),(1376,7932955736241568268447),(1377,118761685434439),(1378,210014103388219),(1379,72845418376549429549342860),(1380,8892371093253319286929),(1381,1819512527466668073),(1382,8264965591174996852832),(1383,8892375605650314944687),(1384,981902380337037398),(1385,21543182344),(1386,10847144912193042309126),(1387,923341288442593425),(1388,1026940575633998021),(1389,222658218958924),(1390,13577884562641187070032),(1391,72845455265533977341075596),(1392,1153060609606951141),(1393,633901773896658357116762423493),(1394,1914160141344555088),(1395,117661771554950),(1396,4169428079251954999304),(1397,1139547611097399480),(1398,1612350795918622799),(1399,68915560935102388437680260),(1400,14698446996),(1401,8892375604550803300525),(1402,9187550532977523703905),(1403,596758434119240263244606505128),(1404,1139547611097505976),(1405,1121526065091354820),(1406,1139542662690242656),(1407,972895730301067399),(1408,9187519006128649724039),(1409,1121527164602982497),(1410,1153058409308528824),(1411,508963388580560913),(1412,15101255828),(1413,4169428079254102523912),(1414,1603340847884836900),(1415,563012082338471996),(1416,732948758531360015135107252228),(1417,1540278906820018231),(1418,1126026915805282482),(1419,1387141674270367764),(1420,170427993702422),(1421,1400676115538296870),(1422,16980050101),(1423,1139536611148849264),(1424,123709555343505),(1425,7637807826662960914582),(1426,7711671372397801627798),(1427,70126147164355531113824388),(1428,16644751457),(1429,210014909087799),(1430,1153054010859167904),(1431,1657386790648406055),(1432,36875853429412795251048468),(1433,1873523836016951304),(1434,279256165937201174),(1435,1153058409979633880),(1436,15101255876),(1437,1153058409308528856),(1438,118761685926023),(1439,16711868551),(1440,1040449725516734599),(1441,1121528813937500376),(1442,1121528813937500375),(1443,75264192600716641195188359),(1444,9335137996365948010660),(1445,140752589619359),(1446,170427993726998),(1447,71335183677961894706487477),(1449,9445872513349582520468),(1450,1139543212782297220),(1451,18790662161),(1452,197366028582950),(1453,139104999669869),(1454,14496727187),(1455,846777347407683732),(1456,1040457421158785193),(1457,65289927305007004568928388),(1458,140754468831443),(1459,1153060607324987597),(1460,123709555343519),(1461,170430141227061),(1462,202317723713553),(1463,1135039063399170237),(1464,1121523315305283753),(1465,2695489),(1466,1657386792661942313),(1467,8301750990182512992398),(1468,3911101598579340722220),(1469,8006774238283755307172),(1470,8892253978219376681096),(1471,1657386792527724561),(1472,77380144848956864486310063),(1473,136904634458318),(1474,120411020517526),(1475,70126220762173494038659208),(1476,1139543212245655740),(1477,1139547611097530552),(1478,8523224525002509721750),(1479,1139547611097522360),(1480,262474118076966323544475885574),(1481,104465954168995),(1482,1013429776952729733),(1483,1031424932129874068),(1484,8560320698775277699221),(1485,175930249560117),(1486,131957436039345),(1487,15235317908),(1488,1139547611097530584),(1489,1121522215793647785),(1490,140754200363233),(1491,887308094182588581),(1492,9335137995816192188585),(1493,59152836575139768046038293449271525420),(1494,1040457421293019305),(1495,101167217918116),(1496,136901480063140),(1497,99516138307731),(1498,262470492369526738817648836612),(1499,8560068465856640852101),(1500,8449626711987856973988),(1501,30829305680793252013326340),(1502,32038674249289996760563716),(1503,1121523315305275561),(1504,71939646596753318401589398),(1505,1071983720276615337),(1506,8412679160296561352741),(1507,1387164214124453908),(1508,1914091971422199856),(1509,1008926177124515936),(1510,32039854985043494433767428),(1511,118761685704851),(1512,140754468831411),(1513,626448742861025877538550907013),(1514,140754468757692),(1515,8560329705974398263431),(1516,1783483733065261132),(1517,115461875736709),(1518,8560329705973257527431),(1519,1333091880732368901),(1520,1396163717401862197),(1521,970634455073768626038872539142),(1522,10920963408737201324040),(1523,117661570228361),(1524,10920927384338698674184),(1525,1071984270166999175),(1526,9335183037310225391812),(1527,1085497268072390852),(1528,1720443784716410942),(1529,4612194981816908103728),(1530,1139543212715417788),(1531,37783101318059662709833774),(1532,626467786025566765833172058181),(1533,981897982156111924),(1534,202317723697199),(1535,1477237308465479748),(1536,1819512527802261548),(1537,13577366650333441073200),(1538,981897982156128310),(1539,1135026966690889852),(1540,71335183677961894102401192),(1541,1085493419445690537),(1542,75264155698198201958285447),(1543,13577312605486631723077),(1544,1711436585126035509),(1545,1819512527668027438),(1546,828761848916811924),(1547,103374594950228149008785430),(1548,139100570427539),(1549,1085469776657326242),(1550,1612356293946564695),(1551,1720442135448969263),(1552,262470492037476331143924473900),(1553,76470978287234057459892369),(1554,1603336999258267693),(1555,262474420123940274566078980100),(1556,1842030525804879918),(1557,860288145685758111),(1558,9445872504003733766317),(1559,1387164214124494893),(1560,1035951066040688711),(1561,1720442135448633391),(1562,8855477612800871088297),(1563,72846525433434467273851046),(1564,1139543211977072800),(1565,153933104447495),(1566,4868352778878434153512696338964630),(1567,6789226070776596316262),(1568,9445872508951535845545),(1569,1116993323573371012),(1570,75264155684703894810968198),(1571,72544109506583723806933158),(1572,136351724003460),(1574,574468863360720706075104714918),(1575,5050891984291736356703306610131094),(1576,1153058409308160169),(1577,9335097462319832473769),(1578,13614260143428863828028),(1579,16644177929),(1580,8892375605650314879142),(1581,1117016417277452433),(1582,1139548160853319905),(1583,6936804533563708219540),(1584,1153060608197116066),(1585,9187564039927108141225),(1586,3023169),(1587,1400679964164792358),(1588,102266125434927),(1589,1026939476390805701),(1590,8781695141208057848015),(1591,122412004034924345624248324),(1592,8264956578477043122272),(1593,1026919682631049351),(1594,616564265785070718620582330505),(1595,7464206539423253271344979938164740),(1596,42041865978753067628296507093641510973),(1597,842272648067317908),(1598,16644841633),(1599,62126567899153),(1600,233651590184968),(1601,596757225156504618829234905250),(1602,153937466523655),(1603,1044962114592628775),(1604,75264155630643656852258966),(1605,114852565098909483380678705),(1606,75264155684703895750516870),(1607,4501501006575768682534),(1608,60150848751903525773131908),(1609,13208332681419566661655),(1610,9297983259302731743356),(1611,1121522215793655977),(1612,9150670551779823460556),(1613,8523220018653901873302),(1614,1153058409173934249),(1615,986376289995882636),(1616,1153058409308151977),(1617,563012082741321815),(1618,1328620170700841036),(1619,1044936280432255139),(1620,9335183032362221281449),(1621,76473782579680766376657084),(1622,1914091971287842864),(1623,4888635188480499354405059534512278),(1624,508963388580306952),(1625,1153058408301519017),(1626,77380439942792452984569952),(1627,1121528814003601508),(1628,616566683931880379303698219143),(1629,1121523316176773159),(1630,508962286787174420),(1631,6862963503626974257287),(1632,8560329705973257265287),(1633,8855482117502895767718),(1634,594283459037677016870997336200),(1635,76473782543651418662207660),(1636,1265544484197007380),(1637,855771350710730775),(1638,77380587593332631719747760),(1639,633901773564580931691416576162),(1640,42540427911504256962039215207054852255),(1641,9445818463007429484711),(1642,5192893616968946859784893688610984),(1643,810742502202318983),(1644,71335183677961894102442152),(1645,626473528865958842727098843298),(1646,55314702657001752064344206),(1647,1139538264375197792),(1648,69822255308817260636004502),(1649,2150086463296555440573937101094916),(1650,15348082927576656674823),(1651,52894415723250505335914540),(1652,153934379532295),(1653,262470492037476325645896499244),(1654,9445872513900076630225),(1655,68010120926460533521105029),(1656,14905478176593420918833),(1657,34155733378734739530481672),(1658,34155733378734739530358789),(1659,1062963875027648657),(1660,1819630178432057388),(1661,18790645777),(1662,1130507972356915350),(1663,1153045213557817489),(1664,140752589553823),(1665,115465624150921100168511526),(1666,15534018544541993451527),(1667,1445703312832905223),(1668,1139547611097522392),(1669,15089945617330315075628),(1670,1842034377115516977),(1671,8818584116408188526726),(1672,72544367761002404471300265),(1673,170434436194357),(1674,5132024103725979642488951906156564),(1675,1139538260348633128),(1676,228701640138788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696055,get4 s2696055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe407e80f70df1 0x1d542ee859b19fa 0xd641ad83350626 0x4540ca862f0d0a) (w 0x17a4039826d1342 0x1f1c3cf87bd08be 0x345423f82b70f92 0x11fc3e842b78a0a)) (q (w 0x1f741798a3f09af 0xde446542b7856e 0x1a7c4eb84bf0a0b 0x2ae4316819502ce) (w 0x139c25181151342 0x1e1c57e826d00e6 0x232e15b84e708fe 0x13942938af71711))) (q (q (w 0x280c2d188ba921b 0x310c1ba80df0882 0x12524d8c79919c2 0x86c4194a13881e) (w 0x232c23f880d121a 0x244468b421b856e 0xadc10d87b309ce 0xade06c8b5c8437)) (q (w 0x110a41dc83b021d 0xdd44d488cb806e 0x58c0b082e4956f 0x2e260dd821096a3) (w 0xd62625c15119fd 0x2024670c35519e2 0x20406f813699e3 0x4f45ca80b499ff)))) (q (q (q (w 0x52209ec12f023a 0xdbc2604d15812e 0x30fc6274d1b8a62 0x30fe0da84c505de) (w 0x13bc646805b0ef1 0xbc1168192991b 0x9241084d1d83da 0x2b345db8c2a8493)) (q (w 0x31fc3a0875b0f02 0x3942d082e1066a 0xbbc57e8c4f191a 0x20343c084ef1476) (w 0x86c0da844508fe 0x347e23f87bc989f 0x3282627cc4f09ad 0x326c4ee4d218bd2))) (q (q (w 0x2f542ce84dd0ef2 0x1e42691c1b50bba 0x12642cc84a3082a 0x70c3a58151187a) (w 0x138a692cd230626 0x1cd4680810907ce 0x33f464d8c2b0a6e 0x2f542f0859d0b86)) (q (w 0x3342084c7990bba 0x14de6908799088a 0x34966908d251065 0x1102454c1b51151) (w 0x1e44693c37101be 0x22a42cc859f0946 0x14dc69280fd1886 0x249a29bcd21088a))))) (q (q (q (q (w 0x424621814f01be 0xffc2b141098ece 0x5443cc8a1a9a4b 0x20403b80b29a53) (w 0x9d404a8d291886 0x1d2c0a889070662 0x20cc08483130386 0x1d9c29b84ed09d2)) (q (w 0x4266908799036a 0x2406f8a6f1151 0x32b43164537836a 0x1d2c67d82710812) (w 0x20e44ff85111136 0x27fe3cc85990b42 0x27745ce81ff1229 0x13743bc8a09071a))) (q (q (w 0x197429b87ef13fe 0x20cc0da8c79029e 0x226c50d49159a42 0x14dc537c7ef13ff) (w 0x14de0a887990cba 0x166425188f31071 0x310c0a788a901be 0x2456690891501fa)) (q (w 0x70c3a584450a6d 0x14de69085eb1066 0x148c2ac89a509c1 0xe429c848d075a) (w 0x16642cf84a30bbe 0x310c4548bb700ee 0x1d2c0a8853701fa 0x6d422289150386)))) (q (q (q (w 0x245669085eb1066 0x14de48a83130a6d 0xe42468523120d 0x310c45480770b3e) (w 0x1d2c0a8853701fa 0x111448a83130386 0x34842f588330f32 0x46c0448c68891b)) (q (w 0x180c09881371826 0x18b229bc01d01be 0x33ec03784091902 0x24544ff874a922b) (w 0x14dc3f787990892 0x1e6441580e901da 0x19740a785eb1066 0x30ac67e45379a42))) (q (q (w 0x23cc09b85df0112 0xef45bc49ff81be 0x20e4288853917fa 0x1e644158c2b19fa) (w 0x14e618a831b1066 0x31fc20483190151 0x226c3a5827100de 0x1a1467886170a72)) (q (w 0x18bc242861b0e0a 0x20cc415810f0c5a 0x27fc3f7803f0636 0x6d40a7865d0a6e) (w 0x348427485eb0f32 0x19744ff8a6e8633 0x17ac6908799036a 0x70c3a5815109d2)))))) (q (q (q (q (q (w 0x34842f588330632 0x177c01a89d28633 0x53c06f88f3026e 0x17ac18c8c43006b) (w 0x34a218ccd2109d2 0xc4c0e1874b0662 0x34842f588330632 0x1dc06f8bd28a6f)) (q (w 0x70c3a585371886 0x1f2424683190626 0x1d9c69085eb1066 0x25fa084cd210212) (w 0x313c08487dd09de 0x9a440441098436 0xc6603b8bd28437 0x123625181871351))) (q (q (w 0x14de1b1835f0ef1 0xb74615817f170d 0xb7607e80f70a6e 0x110229ccd111785) (w 0x17fc0a083d3024e 0x21645e8877904ae 0x30ac64d85a10b46 0x6d40a78331120e)) (q (w 0xd5410d835a824f 0xd9c1ff83cc8283 0x1454692421b8a2a 0x22621e6c4830756) (w 0xf3c1bb461b86d6 0x20e606c86c68cbb 0x33c40a081f71825 0x1be244dc6031133)))) (q (q (q (w 0x3644da49ff81b2 0x424077810e936b 0x189c4248b4c94df 0x29be08480ef14de) (w 0xd6a5dbcc4713ad 0x85618d82af042a 0x1f24277897f1a3d 0x245fc4bd394de)) (q (w 0xde41f689a50746 0x128c27389d709ba 0x28fc68f4bf99006 0x29bc3e482c905e6) (w 0x21ca084c10917a6 0x8fa537c31b04d2 0x2f4e32786030c76 0xdda623c4ef05e5))) (q (q (w 0xf3c1f3841f172a 0x31a663e8498989f 0x1e462ec879107a2 0x31e60b081b10a5d) (w 0x15bc0f78be709c1 0x13b424c8c390af2 0x4c60d81568adf 0x11042a889a515b2)) (q (w 0x17142e184dd09be 0x55e27685990b36 0x28c56c83e909c5 0x126419883cf189e) (w 0x129c63e8579924e 0x166c2e285c30882 0x129c3c880cf0b32 0x15bc63989a48f23))))) (q (q (q (q (w 0x13b424c8c371872 0x17742ec823118fa 0x11143c88c7902ae 0x11020abc4a7019e) (w 0x16642cd85c30af2 0x12644938ced0652 0x2692194c75d029e 0x310c093456f802a)) (q (w 0x1d9c3cc84e9091a 0x16c61e41278fba 0x13a42518bad1152 0x49e09385dc8af3) (w 0x137c26e83ed0add 0x170c22080a306de 0x13a4251859b0b8a 0x128c2748c2d024e))) (q (q (w 0x33443ae41278652 0x13b45d487d30f0a 0x4240678445024e 0x1e8a093c10902ae) (w 0x2b9a0abc44508c2 0x154c657858701fa 0x2a6c297833104ee 0xca60da84ed199e)) (q (w 0x95c69181251521 0x2f0c61a8539159a 0xca40ab84e9091a 0x49c3e887810eb6) (w 0x49608480cf088a 0x241c676859d1175 0x1d9c0a789270932 0x26c2093c7dd0f32)))) (q (q (q (w 0x1d9c630814f03fe 0x33c09387dd0f32 0x2f442ba8858824f 0x6ec2a988bb0932) (w 0x1e643b3852f029e 0xbe408481270fba 0x5400c835c824f 0x55e1ba836f0776)) (q (w 0x2b6400c83610881 0xca61dd8015001e 0x226a29cc1bb0a5d 0x18e06880d300c6) (w 0x49609281271019 0x492093c2771a39 0x534493412588fe 0x14e60b085388adf))) (q (q (w 0x34406980ed1135 0xe941b38bb48b0f 0xddc4e9459d874e 0x23cc09b808d0bbe) (w 0x53c4838a03006a 0x1e4602d82e6806b 0x51c621811d19dd 0x1e6404a82751436)) (q (w 0x9d61a381ff029e 0x1a1c31885870225 0x1024037859d0d46 0x206401a82750e96) (w 0x12143b3814f0af2 0x34406984450906 0x33c3cc88331056 0x4942fa81090fba))))))) (q (q (q (q (q (q (w 0x3f468784de84eb 0x22ec12885a110b2 0x3f402f45798376 0x1ec1c6809d037e) (w 0x224042815706ba 0x170c09b89b50882 0x1dfc4838a030b36 0x1dfe1ba835c8113)) (q (w 0x168c14e80fd0882 0x22604488bb04a2 0x22427e85790069 0x33c2228767029e) (w 0x9d417c87dd0f32 0x28b408481250bea 0x2f8a01ac47f024a 0x3b467440898bf6))) (q (q (w 0xd601a87c8824b 0x170c13ac42b08d1 0x148c03081128af3 0x308c317857918b6) (w 0x31fc3a5880d029e 0x19bc3b3833d1066 0x11fc3cc80ef169a 0x7440cd8ce28a47)) (q (w 0x191433e82a500c6 0x9b433688490df6 0x20ac41987b3169a 0x34c07780cf0a46) (w 0x6c4093406381a2 0x17ac5d4852f0f06 0x3264680412789da 0x22843b385c303a3)))) (q (q (q (w 0x5bc15383130bba 0x49c3d9890d1032 0x227c23f880d0bd6 0x18c3cc8b4d0cd2) (w 0x2962031c0ef0516 0x1f22093cbdf0336 0xb2408482f500c6 0xc416e4035806a)) (q (w 0x31142d08b9f05c2 0x6d43ad8acd01fa 0x1f443c08c3f05de 0x11fc277897f088a) (w 0x18e01a8109019e 0xf9c1bb8009134d 0x14b42938667173e 0x1e8a0cdc27718b2))) (q (q (w 0xbd62f4845f1676 0x762291c5fd03b1 0x191434281db83b6 0x1cc089862d0c5e) (w 0xbd4405866784da 0x5bc5fc48a9819e 0x1e9c4db81d9032a 0x161c34088e311ea)) (q (w 0xd408484450216 0x22a43d3826d100e 0x33c17a880b0f4e 0x161e03180350212) (w 0x17641bc836513bd 0x336c270849f173e 0x14e40ff8553159e 0x1e1c039852f19be))))) (q (q (q (q (w 0x117c1798d170f02 0x34245c785e709d6 0x42401a80cf0b0e 0x31ba031c47f00c6) (w 0xc4c6098cff136a 0x8dc33d814d100e 0x31fc3a0814d1846 0x1e0406880d3019e)) (q (w 0x18c077833d0eb6 0xd417a880b0212 0x161e23f8109019e 0x1e0c54d81b10335) (w 0x179c297855309d6 0x117c5c7878105e6 0x33c2c3847f1a12 0x18c1648109006a))) (q (q (w 0x117c68482f480c7 0x4240678d1f0337 0x2b2a01ac063006a 0x18e1ad83550672) (w 0x76a084c2a503b1 0x25b20edc6870c92 0x199c0ed86a30892 0x1102152c07304da)) (q (w 0x53461142f596ca 0x199e0128cf48b0f 0x19ee13682710e6d 0x1e0e33d8a2b0f61) (w 0x2d2143c9d5050d 0xfa400a40b58126 0x29cc38d48a9879e 0x2384157490d8e2a)))) (q (q (q (w 0x195437e48e18e36 0x249e1bb843a8dfb 0x10f246bc8d7055d 0x10ac21d49b18856) (w 0x43c4bc8b1693bf 0x29ce2728af6945b 0x1a52548c5a305c1 0xa8234ac4210b22)) (q (w 0x2a6e2d28441018a 0xa245e887e50bb9 0x20fa3f2c2e919fa 0x452573ca350562) (w 0x26fc1d24af79992 0x31042e18156937f 0x170c5704b1795c2 0x2c0c57d855102ae))) (q (q (w 0x164458d4b658a4e 0x1c342ca893f05a6 0x11041b289208e1b 0x17742f0859b0a22) (w 0x1e34446493f8626 0x2434102859b0b26 0x33c49f816f0db6 0x10ea3c6c6db0e2a)) (q (w 0x227c3c6490d8b36 0x5c41b584ae8f1b 0x306c5c0821082e3 0x149c2cc85c518a6) (w 0x14b419444af89e6 0xfca49fc70f10c6 0xe44934397872e 0x2c6e2578b16924f)))))) (q (q (q (q (q (w 0x1c325c0c2911779 0x2ea60ce870d81de 0x2ed60ce837f0e19 0x11140ce8a070e19) (w 0x6f41c684e28e1b 0x16645a74bbd8aae 0x2b8457c88910f0e 0x249a448c4f10a4e)) (q (w 0x153c4864af98b36 0x38c5a7c5e10bba 0x10342494bd18576 0x124a49fc93f17bf) (w 0x4ac2f045758aea 0x15d624b893f0aea 0x16ba49fc45f127d 0x298a2bac45f0aea))) (q (q (w 0xfd42494a2b9456 0x454316869f1296 0xdfc039893f019e 0x1ea422f85af196e) (w 0x33b45b38af897c7 0x2fe6278897e96cf 0x24325a9c45f16a5 0x12ce2f085dd0966)) (q (w 0x25fa60dc3bb06c1 0x305a259c45f0966 0x1384424884506f2 0x266408981950c4e) (w 0x24443d34c2381de 0xcfc12e83589223 0x30d613c821084bb 0xaba61bc37f12b9)))) (q (q (q (w 0x24342ee4c39819e 0x1a263448770921b 0xd6c1aa82691801 0x23ce47985de987b) (w 0x1fa2034c0690725 0x17dc34547e981c2 0x78e0f182e88d17 0x21ba620c01506c1)) (q (w 0x10c4a740f181e2 0x14042818adc90df 0xe7c010836c95bb 0x304c61e4021874a) (w 0x3443034c4f8ce6 0x111c2644c6181a6 0xf3c25d44478b22 0x384221459187a2))) (q (q (w 0x1262639c36518df 0x3f41744c7982a2 0x292e0358a4a9903 0x180a64cc0250745) (w 0xe144e34cad81a6 0x2c6c62e438581da 0x179258dc55d163e 0x15044588865183a)) (q (w 0x2c6e2f58b1a983b 0x7dc130877b17f9 0x27be13789ee83ef 0x26ae26d89ab09b9) (w 0x21762ef885d0589 0x2f405c804d1305 0x21741e985de9307 0x31760df8c8090bb))))) (q (q (q (q (w 0x1302640c4b90589 0x7ba65bc18b06ea 0x2ed43d34cc9849a 0x2642667c47f100a) (w 0x1a5455a42a5854a 0x18a431386db108a 0x39456680df0226 0x1e0429783470fca)) (q (w 0x2b9c0ca816f0942 0xac40ec469580e6 0x2bf413687e583a6 0x1d6c34a8afd89f2) (w 0x1e9c3e8816f00e6 0x333c23f88051006 0x1cc2f38afc8d2b 0x200c3d3880d02de))) (q (q (w 0x347c34a847f100a 0x9ac0388b328d2b 0x20643a5816f0f1a 0x15d43d94afd8bd6) (w 0x33c4a94b338bd6 0x17ac5f1893f0f1a 0x14fc4fd493f80e6 0x2924297876704b6)) (q (w 0x1904373819503b2 0x5bc3c68ae715fa 0x24fc3cc88190fba 0x17ac5998073176a) (w 0x121c68b478d8d2a 0x76445b863e927f 0x2064419816f04da 0x24fc5d2807306fe)))) (q (q (q (w 0x5bc03987e4916f 0x20643d9883304da 0x1e3427c88b70bd2 0x15d427c478d8d2a) (w 0x1e3441185e912fe 0x104c24945758d2a 0x13e43878bdf17f6 0x1f242f4845f12fe)) (q (w 0xb422bac6950aea 0x111e2ca84470f72 0x203234ac79b0ae9 0x1a542f3878d88fe) (w 0x1f942fa86948fcb 0x1f441768b1c8fcb 0x1f944888ba908fe 0x20122bac57506fe))) (q (q (w 0x15d62ba87e588fe 0xd4c2f28313146d 0x144428b86731012 0x159424183ff07f2) (w 0x1a1c37f872d16ea 0x74c37788b10dd6 0x208c419826d0a82 0x17ac41588190f66)) (q (w 0x15d62ba86950bd2 0x1ada34ac79b006a 0x98c5658809051a 0x24fe1518034916f) (w 0x254e3c685e70d29 0x101413684a90fd9 0x12a6382869f0c8a 0x21724fdc33d0f41)))))))) (q (q (q (q (q (q (q (w 0x299c221859b0b46 0x38458e832f0b56 0x28de2ba803510bb 0x28da43dc71b10f5) (w 0x1a563c6869512a6 0x28fc0cd8bd10069 0x1a542ba85e908be 0x66c63e87e88337)) (q (w 0x15d62ba80350d2a 0x1a56413840515b9 0x1e3631881db0229 0x1fa62148459089d) (w 0x1c424a9c87f0bc9 0x22f43b047118aa2 0x28de2f38b648ec3 0x2a4a3b0c7611055))) (q (q (w 0x140c0b7886d1166 0x223e136888e9167 0x1d863eb87610ff1 0x2a4e1488bf70b9d) (w 0x20d2378c1970de1 0x179256ec80f0bda 0x199443287231916 0xa2c15488730cb6)) (q (w 0x2c9424a48738b76 0x11344ed89a495fb 0x137426f82e50aa2 0xd0c0d18c8e93b7) (w 0xed4387841e964b 0x184c1ad470f8762 0x17742ec83130a22 0x2cce16f84dc8c27)))) (q (q (q (w 0x125c24981530e1d 0x2d963be89068e1f 0xd22020c0410229 0x5942d2434984aa) (w 0x1741744ba982c6 0x20fc11c81d897bf 0x2d8a5f1c16f00e6 0x116412387e9179e)) (q (w 0x1b6c54f4b638852 0x31f61f68584979f 0x322e25e822b1811 0x128c27181611711) (w 0xf9c00a83949713 0x40c07d835c991f 0x44c00f810e999f 0xa5462182e8803f))) (q (q (w 0xc7c18b8b7899a3 0x294400f860696f3 0x19f4340884910aa 0x7c437811299bf) (w 0x19c43188a5105aa 0x11f41d584030dae 0xc5c12f864f0caa 0x11e41aa8359063e)) (q (w 0x10c5e6486f81de 0x11f400f81130806 0x21543698a5105aa 0x19f434086851092) (w 0x10e077847910de 0x100e25184e709b5 0x26a2437c1570875 0xeaa5e6c18b1422))))) (q (q (q (q (w 0x3845844ce388d6 0xd7c1b0844e99d3 0x33be2f68b3699db 0x33c619e85bb0509) (w 0x149632a86f50a49 0x2f0267ac4e7097d 0x7fc0dd870704aa 0x343e136850c8e0f)) (q (w 0x2102688c4f71111 0x44c08a80e5019e 0xbbc2778b869a2f 0xbc13e8c2a970f) (w 0x348624287729a3b 0x292a691c4850799 0x318a692c6ed128a 0x14f42c14d2988ba))) (q (q (w 0x34b600187a49a57 0x34be0b0816509bd 0x1aaa593c4f1164d 0x139c5db4d3184da) (w 0x34ce20a8b68976f 0x5940b080130f15 0x25a61e389688f17 0x33c269ac3cb08e1)) (q (w 0x57c25e4d3784da 0x14c42604d3982ca 0xeee21783ba9a77 0x5940af85270981) (w 0x34fe1fe86229a7b 0x2e0a6a0c3e70729 0x15ec4e34d43876a 0x15ee432854117e2)))) (q (q (q (w 0x3516189831d0d11 0x351e0b2815f1109 0x9b45ba82cd0e15 0x26bc42542cd80e6) (w 0x2fc4134858f0cee 0xd54528885b158a 0x19b4316872d06b2 0x19de19e878f0d06)) (q (w 0x1e1425e84f50f31 0x57c23d8ac5076e 0x26be288854102ca 0x313c3b882f10d11) (w 0xc4c3cc83cb08ca 0x1a1c36983551256 0x158c4d787310e5e 0xcf43c786770e0a))) (q (q (w 0x10142a082cd0eda 0x150415982610902 0x351c29d42cd867a 0x2dcc1ac4677897a) (w 0x258a344c26d12da 0x5c27183890776 0x5940b08013001a 0x258e69882b28777)) (q (w 0x1b1c0808b5105de 0x4c0068017059a 0x1ad436485410ea2 0x5c006879908fe) (w 0x1a2435542cd8026 0x137427184ef06f2 0x584009800d002e 0x13bc4b1468982ca)))))) (q (q (q (q (q (w 0x258e009800d002e 0x14fc4b189dd1a5d 0x81c2ae82cd0d12 0x58c5d742cd8f32) (w 0x2b043a8468982be 0x58c00b833d0d8e 0xcd40b08013001a 0x3423f86b512c7)) (q (w 0xb361668013002e 0x5940af82010ced 0x19de0e687708403 0x2e0c5d483b50b91) (w 0x2b12106c429041a 0x255443b496d8682 0x25560ba889f0db6 0x19824d7c26d1571))) (q (q (w 0x16ba1cdc65b0736 0x15746614ac18be6 0x2d46103816502c2 0x57c0b183130399) (w 0x1dc44b185bb050a 0x1272142c26d0e7a 0x2d9c4e589638256 0x17a41dd89a31672)) (q (w 0x1aac26882850f3a 0x2edc3568b5109de 0x81c166878108ba 0x5c2ae816102ca) (w 0x1d42142c013001a 0xa143f443bb829e 0x300a142c2cd0f02 0x351413686e510d2)))) (q (q (q (w 0x34bc27785a90d56 0x17a44ee879d0b76 0xb343c082070aba 0x14fc009800d002e) (w 0x13441dd849689a3 0xb343c08bb70d5a 0x15740b08165040e 0x117c009800d002e)) (q (w 0x1e02268c2cd0f02 0x1dc23f4c2cd08be 0xeec24d46898d12 0x1cf43f486890b52) (w 0x1ab40cd86ab0f3a 0x139c27789a507ce 0x1df426884dd09c6 0x1e040b28161050a))) (q (q (w 0x4c0068017059a 0x1aac08286c68337 0x1b2434482f105da 0x4c00680170336) (w 0x1592082c2a30f3a 0x144c2a085bb18aa 0x219419a8ac4850b 0x1c5c1778b93034e)) (q (w 0x1b1c11c82690096 0x220c142886d0dca 0x7a42a085bb017e 0xc740cd86c90f1e) (w 0x3400b873d0eda 0x1e7408286f90026 0x416009800d002e 0x58c189831d0ced))))) (q (q (q (q (w 0x16a424b416382be 0x6c3a88b9302a2 0x142458383350d8e 0x58c106877d0a1a) (w 0x13d4355826d08be 0x1e7408287850402 0x1b2416687810aba 0x4c00680170336)) (q (w 0x41609584968037 0x17a45a9819b8966 0x1e0400d820188be 0x4ac5a743bb859a) (w 0x126e3d18b67093a 0x17a4006855d0776 0xb343c0845f0036 0xb364278a7a8037))) (q (q (w 0x1fba1ddc27106b5 0x4c00b800d0036 0x126e22c849a8037 0x113a268c1011435) (w 0xc7c600450d88ba 0xc7459a4677987a 0x14642e646f98516 0xb440328b808b9b)) (q (w 0x19ac089801f14a2 0x116c676466b90aa 0x39422b47858036 0x1e163c287ee8f1f) (w 0x188a3f4c10108ad 0x94c2ac486995da 0x10fa562c4df09b6 0x117c21d443f88b6)))) (q (q (q (w 0xd7423f8bcb15db 0xecc3c28ad106c2 0x2d3e00d83b9075e 0x1fba521c5411485) (w 0x6d427e4b4f969e 0x112a5a8c4e309b6 0x119c00c444b8b1a 0x163625183890b4a)) (q (w 0xb3e08982cf0229 0x2a2425f84e516dd 0x2e5c1ba818b196e 0x10ac6554a898946) (w 0xaf415c84410b36 0x10b41864b81806a 0x55c5c04b839766 0x170c1088b890aae))) (q (q (w 0x177a5c0c7990b8a 0x1fbc0df84df096a 0x62c2518b810c86 0x61417b82b90312) (w 0x1e646158cd0896b 0x18f456a817a9703 0x3a42fb86030c6a 0x44c023802301de)) (q (w 0x1cc4db81d9022a 0x3442fd402384da 0x293c5f08a5882f7 0x8fe652823e8bf7) (w 0x18f622f8b530f45 0x166c1e98ae30b5d 0x1e8e21e844310c6 0xff4431c46d0915))))))) (q (q (q (q (q (q (w 0x2b561c4871094b3 0x7fc110822d02a9 0x232e01d88ca82ab 0xfae05e83eb0165) (w 0x13c4571c5290975 0x2e5e18e86b69727 0x44a5d4c26d0565 0x69603281a510ae)) (q (w 0x1c7c153858f0dc9 0x2c3437186df0cca 0x10a421f48578a26 0xec01b843e975f) (w 0xfb422a443f8852 0x194023811288ab 0x30f66608a56808f 0x313e03985fd107d))) (q (q (w 0x4b262ac389089d 0x4da652c0c30192 0xdb2182c12f060a 0x258c2f0436d877e) (w 0xf3c123854f087a 0x258e2148b39124e 0x32ae20685ed0925 0x22d2660c4a319e9)) (q (w 0x2b6c3294cd1832a 0x34be1b7844299eb 0x2fee20a840f17f5 0x1b824e8c9d11291) (w 0x29b44e84d318da6 0x25243778671033a 0x27462f388909293 0x1d5407c803906bd)))) (q (q (q (w 0x1dc459e81f9089e 0x11fc3dd842908b6 0x3516563855a94db 0x2f02666c4171999) (w 0x1c1e226870713ba 0x29ac07f80f919d9 0x3941bc89be81f3 0xcf43db4ced889e)) (q (w 0x19c437489029a8f 0x117c4b187ba9207 0x1ef42f481c90aea 0x258e25387cb14da) (w 0x126e2f482470935 0x13dc6a4cb670925 0x1e7c6a5c45f12fe 0x1f2c2f484a712c6))) (q (q (w 0x2c1a4b1ca6d0f7a 0x2fec39c8d4d84e2 0x2fe43e3870f0926 0x1f2c2f487bb08be) (w 0x258c3df8a6d0f7a 0x13d45b182f28e1f 0x1c3c22e86370b5e 0x1ef42f489630f7e)) (q (w 0x18de3b887cb14da 0x11746848b3b0935 0x18dc3e080350f76 0x1f2c53687bd0bd2) (w 0x1c3e0a984968c6f 0x15ee26781950af5 0x2bfa063c3ef018d 0x13c42d743ef871e))))) (q (q (q (q (w 0x1cc4481872a8ee3 0x30c22849038bca 0x2fba4b1c429087a 0x122a536c1570a52) (w 0x2a1c220483b9076 0x1ac032894e950f 0x116c214844e96c7 0x49416786b297df)) (q (w 0x202460e42cf80e6 0xe7c24286990ce6 0x350c4ef87bb06ca 0x118c1fa87c308be) (w 0xed420d4463898a 0x118a5fcc55d0762 0x1c2453a851b0a32 0x1eec3e6839f128a))) (q (q (w 0xd9426283f51a86 0x1f245fc845f13be 0x22c4432881488c7 0x18dc3e4451b8a82) (w 0x2caa231c4630e13 0x139456a481590be 0x29d619f865490bf 0x2f5a268c14d09a1)) (q (w 0x114a56ac4a309d2 0x3ec1724bf9871e 0x2f3c3804d43853a 0x29de36d8a76979f) (w 0x225c4ffc0df13fd 0x30c1af4897967e 0x268c5f78b3f03f2 0x225c3e44b3f8072)))) (q (q (q (w 0x353e48786a8912f 0x225e44b845b0f91 0x2cfa6a8c3751545 0x156259fc42908b6) (w 0x2f3c2b24d5384aa 0x13a46294bcf8a82 0xf2c3394d558946 0x173c2e884851012)) (q (w 0x219439184830bca 0x196e2dd865b0cca 0x9220bdc0d302f5 0x34aa111c3010446) (w 0x7ec3b583ad07ce 0x2bd42d089fd04ee 0x92617884f712ea 0x20e1b8808307b1))) (q (q (w 0xea623b83a908e5 0x1822219c43311b9 0x11ce14a82c105be 0x1d3c23bc25505d1) (w 0x3ec4d246098376 0x137417483ed0e9f 0x1694185801109be 0x23762518295085a)) (q (w 0xc1c46e80db08e5 0x128c21685a5061a 0x35c1624473852a 0x62425e823111bb) (w 0xa5425181bb0422 0x354a695c473002e 0x84415e84bd0a56 0x30c30482e905ca)))))) (q (q (q (q (q (w 0xfb42398017052a 0x128c69584dd09be 0x12f411882c49aaf 0x1d3c3044d598312) (w 0xfb46ab8d590422 0x11cc69584df09ba 0xa542518011002e 0x55c571801488e7)) (q (w 0xba418585a50856 0xa5426c89a500b6 0x128c5678af30422 0x1fba26cc5510f16) (w 0xd723a7c1bf0316 0x1d3a571c4bf1352 0x6fc571856d10c2 0x128c23984d909be))) (q (q (w 0x2b8c55584bb0f16 0x128c26c84df037e 0x2b8a26cc78b08e6 0x136c0df835f0316) (w 0x1e2c23984a309ba 0x34ae5a786b08e9f 0x27726abcae30316 0x6fc26f805b0c12)) (q (w 0x11cc14a84a31aae 0x1d3c26c874f0f16 0x15b443087ee89b3 0x2aac1af84bb09b6) (w 0x11cc5718d570316 0x21843cc44738946 0x1e5469c84dd0ada 0x128c23981610036)))) (q (q (q (w 0x11ce1c78bdc82c3 0x58625184d902c2 0x247a26cc01b0f29 0xdcc69d474f885e) (w 0x298a3cac18b001e 0x2dbc26048d991b2 0x18463088a40923f 0x247e15c832f123d)) (q (w 0x2dda571c4e70ecd 0x3dc1af4b77823a 0x62461582e900b6 0x1d9a5eec2950316) (w 0x2b8c0b04d3b868e 0xd7c1ba891e9ab7 0x26941d68d5b01ee 0x34ec17082e900b6))) (q (q (w 0x135427382950946 0x25c40b084e509b2 0x247e0b084e509b2 0x136426a8bdd15c5) (w 0x247c0e6816109ca 0xdbc22044d5852a 0xd7c07d8bb30b1a 0xe3c21488951aa2)) (q (w 0x139426c829509aa 0x3ec22b44d582c2 0x1ac22c6c42909aa 0x40c22b46b18f0a) (w 0x22560718d508f0b 0x1e1444a858d0d61 0x13540b084e50852 0x62419682c48b1b))))) (q (q (q (q (w 0x2e240dd8476865b 0x139426c82950422 0x1d2223bc4d502c2 0x1722358c7b1061e) (w 0x2e0c2338477065a 0x190c06d82951766 0x28845c440db8946 0x1d9a3c2c3070422)) (q (w 0x58427380db01ee 0x17241da855881b7 0x62419582c4912b 0x155c39a491f852a) (w 0x12d45c482111a36 0x128c2e185c5065a 0x135427284d9052a 0x584273858d0ffe))) (q (q (w 0x1d9c5448b80865b 0x2e2426985c90762 0x134e0b084e709aa 0x2b8c3f781bf1701) (w 0x134c18382c50316 0x584273832d123e 0x128c14a85a501b6 0x26143c282c0865b)) (q (w 0xa5425185a5065a 0x13540b084e509b2 0x110c6348460865b 0x11862f78b6f07a2) (w 0x11843ca8d1b1881 0x55c26c82b90982 0x3f457142b98856 0xae4162818b06c2)))) (q (q (q (w 0x11dc1088a210aae 0x139c14a84a31712 0x13540b084e509b2 0xae619680db0b1a) (w 0x31741b0818b18f5 0x136419680db052a 0x1562196c16109ca 0x6245dc44618412)) (q (w 0x356c615832c89a7 0x58427284d90572 0xcb6251836f09a6 0x118423b80fd0ecd) (w 0x38c1d781bf09c6 0x139426c84e7065a 0xeb406d84d502c2 0xcb6251836f09a6))) (q (q (w 0x2c7425a832f0399 0x16343ff84d5052a 0x17920e6c16109ce 0x73441b85bb1102) (w 0xcd43d9883304da 0x138c29f84e509d2 0x139c26a84a3037e 0x31746ad41cd82c2)) (q (w 0xae20e6c295039a 0x2a241628533064e 0x34ac071818b196e 0xa54251832d039a) (w 0x36c0b084e709ca 0x586080875281b7 0x73604b840f016d 0x10ea15cc1570975))))))))) (q (q (q (q (q (q (q (q (w 0x227c102432d8b46 0x8ec1e1862288ef 0x29fc1ad83550baa 0x165407943c39532) (w 0x3c430180f385a2 0x296431144b5949e 0xd4c10c85ce89a7 0x6c58f44d5863e)) (q (w 0x138e69e84d88037 0x27fa246c4e90919 0x54468a458d81c2 0x17562f48b528b2b) (w 0x2f32259c5e90965 0x1394388478581c6 0x10be2178b3c8e23 0x12ba31ec5e90c79))) (q (q (w 0x1404292401b8036 0x149628186fc895f 0x2eda37ec14d1435 0x136466247958946) (w 0x1b6135806c9103 0xaaa3b5c1ff0ed5 0xf0423a42ab81a2 0x69607581a488eb)) (q (w 0x4da1e1c5070785 0x8a601983050452 0x34aa133c31f04cd 0x47408c8507801e) (w 0x16f423285d0923f 0xbf417d82d093ff 0x286e5da880485fb 0x2e4c00a838d0e21)))) (q (q (q (w 0xe6c47d47118946 0x23ee2788b448737 0x1bc2510c2f116e1 0xa442c782cb09aa) (w 0x117c24b42938526 0x17361e385cc8597 0xcf4168829305a9 0xdd45cf84be8527)) (q (w 0x84253fc1870de3 0x2a262d0829b1816 0xdb61d2836d0745 0xb4454cc5931485) (w 0x117c4444ae381de 0x20043da80ef0fbe 0x292c3bb8d22963f 0x1bb445889450dfe))) (q (q (w 0x206c41781d30a82 0x13dc412883506fe 0x1ed458f84ef09ea 0x111c35e4b1f9002) (w 0x29d42f24447867a 0x1cb422583cd0cb2 0x292437686eb0d7e 0x222410984f51036)) (q (w 0x121422387df122e 0xdfc4e386ff0ed2 0x1504400879d105e 0x205253acb71104a) (w 0x1bbc37586710e5a 0x29d441a4815867a 0x2c7c3da845f18c6 0x2c7e2a0844694eb))))) (q (q (q (q (w 0x318c65988350fbe 0x1ed4628882508be 0x2d1653a80e51002 0x1dc04080df0279) (w 0x3dc3a686af02a2 0x1bfc3ef8b6d01fa 0xdfc4e38769088e 0x117c5b888250a82)) (q (w 0x2b7453a80e50f6a 0x4f64008b45090e 0x3941bc881510d9 0x150422e84510a1a) (w 0x111e2148d29106a 0x111c3ef87c50ed1 0x13d440d8b71104a 0x1ed409e845d0b6a))) (q (q (w 0x111e3ce8b3e827b 0x43a286c2711115 0x103c603842b0bf2 0x54c22f8495082a) (w 0x1f7c223880101de 0x1d343da813d05de 0x18bc424867d0a1a 0xbc43e58b6b0cde)) (q (w 0xbbc3ef84471002 0x1da209ec7b5027a 0x121c56e845f1696 0xc4c3f5413d827a) (w 0x1a8c34380e106a6 0x143603981c9074e 0x1d343f5c15103c1 0x1da4077833d18fe)))) (q (q (q (w 0x2054639850c902b 0x1d340a8826d13ee 0x33bc41a833d18fe 0x1da40778bb5104a) (w 0x31bc179450d827a 0xd94164813d0392 0xb540938a7094eb 0x19c43188649149e)) (q (w 0x1cc07783a70d46 0x20d4136881514ea 0x2ed4151882519de 0xb2409e81c905e6) (w 0x9b45f44127867a 0x27e4322881b106a 0x2f84412866d13ee 0x14343e58bb500e6))) (q (q (w 0x117c19e813d024e 0x143607281f8824f 0x1e740938b3f1001 0x20562a08948824f) (w 0x174e4db85d305a9 0x25bc4a4c8cb15dd 0x1f7c0e482ed052a 0x27e609e845f024e)) (q (w 0x181c2af83dd0799 0x19c49083a712ba 0x268c221880106ca 0x192436d89450e16) (w 0x34c5f486410c8e 0x9b44fc87cb01a2 0x206c22f8073105e 0x30da1d3c0cf027a)))))) (q (q (q (q (q (w 0x20041b2890912f6 0x1f2c25089a30886 0x2b7467789e1104a 0x1f7c09e8487106a) (w 0x33c40d845f024e 0x5bc55c43a7874e 0x206c03989e10f96 0x49c3ef845f027a)) (q (w 0x32f409e43dd874e 0x285c07e87688abf 0x16d407184f90d5e 0xbb414a807d13f2) (w 0x7242ae855f0c6e 0x1f7c22f881b027a 0x12721d3c3a7024e 0x1d342afc1530832))) (q (q (w 0x20d456e83dd04d6 0x121c22f813d074e 0x307431f89b6874f 0xf761728335032a) (w 0x20043b48c95107a 0x36c50f8825088e 0xe9c13682ed052a 0x20be09e81270fbe)) (q (w 0xf7613683dd05c5 0x7dc18a83c9095d 0x1bfc1a98c370aca 0xcd460e867d0d32) (w 0x84404982130292 0xf7414e829b0d5e 0x1d34241815104a2 0x209457484850a82)))) (q (q (q (w 0x129c039879d13ee 0x4f422f83a704da 0x1f7c64a882f0f96 0x54452a41f7824e) (w 0xf261bf8a270e9a 0x30240c688850a75 0x2094273879503fe 0xb5c16c86af0792)) (q (w 0x1cc0e485a1053a 0x20bc09e826d0aba 0x1f7c1d381f7192a 0x6fc3ca41f7824e) (w 0x279a16bc4e70c12 0xcd424a8c1d07ea 0xb5c41285410792 0x7dc287814f0d5e))) (q (q (w 0xe9c136855d00e6 0x1f7c64a813d08be 0x117c1d38829024e 0x4f6345836c824f) (w 0x2002093c1270ed1 0x28e2093c127088e 0x269456241f785da 0x20d456e877085af)) (q (w 0x121c22f83a7024e 0x167c2738a56824f 0xf260da89da874f 0xf764d2805b0291) (w 0x181a223c9a514ad 0xbb42da416d82da 0x182614a82e4895f 0x11e41d583fb10c5))))) (q (q (q (q (w 0xf5c29e43fb88fa 0xe544c042338466 0xce41ab8abc87af 0xe7427f4357862e) (w 0x1b7438284b10ad6 0x1c8c38e871f0c92 0x16ec289894102d6 0x117c0f0874682d7)) (q (w 0x144c3e48755029e 0xe040d541e18e12 0x178c5bc84b512d2 0x238c55989b714f6) (w 0x19c4324884f108a 0x1c2c38086ff0e06 0x194c327863b03c2 0xd5c0b587c30a92))) (q (q (w 0x1eec384851304da 0x4940d541e1912e 0x192432789b70c76 0x1c2c19f833d0c62) (w 0x1f0c0f08c03069e 0x144c136835702d6 0x6ae44b87bb0e12 0x78644b8d1f0f75)) (q (w 0x2da43aa41ab8356 0x144c22f8a0b07ea 0xd3e3e4826d0e12 0xd3c3de84051415) (w 0x9b438485130356 0x15140cc84ca8357 0xf8c2e686728333 0x2fcc0e588090ec6)))) (q (q (q (w 0x16ec0b589eb0fc2 0x1314289855d0f86 0x7a413687090356 0x6ac3848513179e) (w 0xdec553416b84da 0x5ac51287be8357 0x1f040e482f30f8e 0x1edc23f87bd176a)) (q (w 0xd5e2f68ba4869f 0x1ef41a7837b89d6 0x1edc5da87c108fe 0xc5c1488b34869f) (w 0x1b4c66f83fa8703 0x1c6434281a1073b 0x686077826106b2 0xe76077839d0d09))) (q (q (w 0x19541fd866b0d9d 0x68407783810fb2 0x12d63e186370f6e 0x19f43408d050739) (w 0x3bc31b87c3096a 0x3bc68344b58f6e 0x3bc06a810e8a8b 0x3ca000c001000a)) (q (w 0x43138849108a 0xd6413081fd0c3e 0x3bc1c085450fb2 0x18ec42d81a88003) (w 0xd642c782610c9e 0x1a1416a82d10fb2 0x189c317884910ca 0x1631b83810f86))))))) (q (q (q (q (q (q (w 0x193c31d837f0351 0x21242fd40f384c2 0xe0407983590cfa 0x4002801f021e) (w 0x1edc077834f0f86 0x305a079c637063e 0x293a0fec849108a 0x253c0d48a1d1226)) (q (w 0xd64130864f0c76 0xe0407981fd0cfa 0x1f0c0008005003e 0xc7c3db80ef069e) (w 0x10ac5fd40f38c6e 0x54c22f843d092a 0x3cc38c82710e72 0x4002810f019e))) (q (q (w 0xd3c25a87bd0f86 0x163db80ef0c6e 0x14641f189ff0755 0x337c49981fd109e) (w 0xd542c7867d0cfe 0x1f0c0008005166a 0x63db80ef0c6e 0x1643e089d706ed)) (q (w 0x2ddc23189df00b6 0x117c24a841517f6 0x2fea002c0930012 0x1424a858d1362) (w 0xdc4221400588be 0x1f340f287be80b3 0x22245df84f50f82 0x215401140f38c6e)))) (q (q (q (w 0xd6445c868111ea 0x3cc3cf816b04da 0x622f80010c6e 0x59c4eb85051981) (w 0x23d40eb8a63032a 0x351a011c07311c6 0x792079c4f51112 0x3cc3df86370f9a)) (q (w 0x3ce3e0800108be 0x3cc0008bbf1a8d 0x54c4c140f388be 0xfd425e8cd91916) (w 0x2db42b485110e72 0x5ac3df826d0aca 0x54400241a98f3e 0x1e7c1368b070e72))) (q (q (w 0x163e0875501e6 0xb7c4d283ad0bfd 0x14fc20184dd037e 0x9b401187030352) (w 0x5ac3df84e70946 0xd3c19a84450f3e 0x1efc002875513ee 0x117c079879f02d6)) (q (w 0x2d2c3aa40018002 0x3ce13f8c34800b 0x1f1c2f6845f0009 0x225c3dd40018002) (w 0xb3a000c1e10002 0x11b4339400591c6 0x1a0436786771256 0x6a62f98b3a82d7))))) (q (q (q (q (w 0x14fc5ba80230e05 0x8e13684051606 0x177a0f0c0851381 0x2ad411f42cf9952) (w 0x3c60788607084a 0x128c2e38c0b1905 0xd3e0758c3a847f 0x193a000c0010f91)) (q (w 0x29445b1810b05fa 0xc462e3831085fb 0x2bca1f1c3c712c1 0xbfa212c4a309ca) (w 0xbfe2e082910682 0xd065068b99058d 0x5340a3812915bd 0x92c05d4129812a))) (q (q (w 0x24944954147881e 0x10a422c89268497 0x12d65fc8d2a88c7 0x141606f80d91a55) (w 0x33622b4c0d111c9 0x243c0e745718ae2 0x173649787a48b1b 0x34aa2fdc6711499)) (q (w 0xb9a2ffc10301f6 0xd8231bc051009e 0x18ee21e807d1196 0x2692335cacd0eb5) (w 0x1cec0e68ac5167e 0x79c39186870776 0x1e545328757036e 0x2cec3ba85f30b76)))) (q (q (q (w 0x302c0ac87db03fe 0x60425e82270a22 0x128c62987df063a 0x27dc178800109ce) (w 0x12f41b7853a83cf 0x19de27384a31982 0x2cfc4a0865b0f9d 0x33c15786650e46)) (q (w 0x1f5c3ba842b087a 0x137429f81670fb6 0xc740ee84a309ce 0x16ec4fb82f10002) (w 0x197c157468b8fbe 0x34bc28880cf14ca 0x16ec3458c050572 0xbc400087df063a))) (q (q (w 0x13744eb83ed02ce 0x128c27389f703ba 0x2f5c15b8b4e8cbf 0x128c32f80350f9e) (w 0x1f6c4fb82f109ce 0x3142d2465f891a 0x2f5c21489a3169e 0x19dc2eb80350f9e)) (q (w 0x128c246865f097a 0x27dc1788b3b09ce 0x26e2062c7db03ce 0x169414f86c7071e) (w 0x77411f842b13ae 0x154425e82b9091a 0x320c3e88af50ada 0x128c0f380c50bda)))))) (q (q (q (q (q (w 0x27dc59d877509ce 0x79e0c68676818b 0x8fe06282f313ed 0x2ef404e8c3d1215) (w 0x1b1c2158c05071a 0x34bc41482b7087a 0x1f443ab814f01c2 0x1e8427384a30046)) (q (w 0x27611f87db018a 0x1f3c04e85ed09ad 0x30f45fc409d9676 0x258c363423f871e) (w 0x139c0628429047e 0x10fc4d440c58946 0x27427384a3018a 0x27422f87d0813b))) (q (q (w 0x27422d87cf08fe 0x31606981c6813b 0x1f3a0e3c14d0451 0x304c031423f88b6) (w 0x116c4b9406384ba 0x2002345cb3b0cbf 0xadc555847f08e6 0x15b425d84bd0cbe)) (q (w 0x139c2518af50d16 0x329c54483c88cbf 0x2b3c1778c9d0ae6 0x2c021e4c4a309ce) (w 0xcd42b9c1bf0f22 0xa2414e8b971556 0xa260b380db0002 0x32606180c90269)))) (q (q (q (w 0xb8c19a89531735 0xa24606835d0192 0x29cc645803b0b76 0x15b42d584bb097a) (w 0x128c57a83c90a7e 0xa2606d800109ce 0x10e421a89510c85 0x2aac1e780c911d2)) (q (w 0x12f42c48a731916 0x36c1e485710aa2 0x32627384a315ea 0x1dfc219c4330031) (w 0x32429585290422 0x128c57a8551159e 0x322c09a40c989ce 0x119c499851114e6))) (q (q (w 0x10d40ab8b150b72 0x16c17483350872 0x154406481bf1602 0x128c57a83c9063a) (w 0xa2406d800109ce 0x171c21585a48193 0x2e4c295800f0422 0x2b3c0648afb164e)) (q (w 0x128c57a83c90aa2 0x1d62064c0db09ce 0x15c23f80b3029a 0xf3c20e84731412) (w 0x12f42c48c8b1556 0x8444eb852b0976 0x32414e829b05b2 0x2b3c2438289160a))))) (q (q (q (q (w 0x2bd41e485710aa2 0x32606d84e70946 0x139c064845b0f15 0x33c57b40c98cbe) (w 0xae42158073087a 0xa2625e81670f4a 0x333c555843108a1 0xec23f828908e6)) (q (w 0x15b425d84bd02be 0xc740648ba31676 0x36c00085510cbe 0x32627384a315ea) (w 0x2ada144c0230f49 0x190c69584e70946 0x121c0d444678946 0x323461f41a98192))) (q (q (w 0x128c44a86428ae3 0x36c0f3820303fe 0x162465c8d2a8b13 0x36c2b881e703fe) (w 0x32427384a315ea 0x162629d8c0883cf 0x79e0d4845b03cd 0x6a232fc5bb1269)) (q (w 0x128c1d682d708b6 0x79c00480c909ce 0x32427384a311f2 0x1c1c2b840c983ce) (w 0xbbc0da8ba3175a 0xa240d4c4e70946 0x190c55b8d2a83cf 0x15640ff8c090bae)))) (q (q (q (w 0x24bc239842918aa 0x139c06d81a908b6 0x79c3fe46438946 0x190c06d80c9006a) (w 0x32427384a315ea 0x2740648a37013a 0xa742188b148193 0x139c25184731556)) (q (w 0xf261e48ba283cf 0x6341d6800905ad 0x2bec66088f1045a 0x63216bc4e70946) (w 0x2bec660822d087e 0x7fc2c4443181b6 0xe24007874f13ba 0x27dc16d82df13ae))) (q (q (w 0x17fc06d84e70946 0x11ce22e875a85b7 0x11cc4fb82db1665 0x128c2ff810106e6) (w 0x55a16dc43109ce 0xe2416d8431170a 0xdce25184e709b6 0x202c136807311b5)) (q (w 0xde41b9845d0f4e 0x128c26e84db032a 0xdce218836509ce 0x79c0ff89dd0801) (w 0x139c25184bd1812 0x2e145e541e781b6 0x2b140ff89dc8803 0xf4c20085e90b12)))))))) (q (q (q (q (q (q (w 0x116c59d845503ce 0x128c21882db06e6 0x27406480db09ce 0x2254580846683cf) (w 0xb6e0ff820313ba 0x139c25185e90b12 0x17ca1b9cb3b01b6 0xdca200c7f3006a)) (q (w 0xb6c604437387a6 0x128c20085e906e6 0xb6e06d84e71676 0x1fca1b9c0db05ad) (w 0x119a218c0350bd2 0xed42c482030b92 0x136c0df89a5075a 0x10c41b982db09ba))) (q (q (w 0x36c27384a31676 0x2c5410185c885b7 0xeb41da84350b12 0x139c25189a705ae) (w 0x117c2f98cb505b2 0x36c16d84a7098a 0x139c26e81bf09b6 0x49c40743738946)) (q (w 0x16241e982d6876b 0x128c4ee81ff1812 0x10d42d242d789ce 0x23c42c48203112a) (w 0x2b140dd82d9075a 0x17cc65a82d709be 0x129c262837308be 0x36c16d84e70946)))) (q (q (q (w 0x6ee04e80c903ce 0xd4101c45f0fe5 0x79c16d81bb05af 0x6ee04e80c901b6) (w 0x33542a881c70839 0x128c66c8581097a 0x6fc066835c838f 0x844657829b061a)) (q (w 0x4e42b940cd959e 0x143c11481350daa 0x29cc64581c70b56 0x2b34066852b097a) (w 0xdbc21c843506ea 0x2744251875b0f02 0x33622f80db09ce 0xc3c3a0814d0609))) (q (q (w 0xdc53287230d0e 0x2c9c288852b0066 0x1d6c0668afb1982 0x117c3d3831d0b76) (w 0xed425180db0002 0x53c182403393a2 0xec6678a6a819b 0x139c29584bb097a)) (q (w 0x256c5e541358946 0x302410885290536 0x2b3c06d885f026a 0x33bc3c084a309ce) (w 0x1bf43a041358066 0x1c8c16f8687061e 0x14442b68a6509ba 0x1e9c3c084a31812))))) (q (q (q (q (w 0x4e606d8001063a 0x14fc21e865b1871 0xe3400a84dd0856 0xadc36a81bf1602) (w 0x12f40b3803b06de 0x4e4109852b0976 0x16ec4038b3b13ee 0x128c09a87f30eb6)) (q (w 0x139c4e883b5063a 0xcc67780db0002 0xce064809d0376 0xcc5e183c90351) (w 0x11342b84033813a 0xb8417385a10ef2 0x13bc44481b505de 0x13bc22d8888813b))) (q (q (w 0xd415987fc8193 0x331a09ac5f30802 0x17cc09a82bf0442 0x1364111845f04b6) (w 0x1de42cc85a10192 0x9546a983ad13ba 0x222404e83350a7e 0x13bc019892d05de)) (q (w 0x64c1808c5e8193 0x3dc06189d50422 0x7b40f9804f0a6e 0x6d426c80c9005e) (w 0x27743bc85a1171a 0x13bc019809d04aa 0x2b4652404f85de 0x2d7c0c98b870162)))) (q (q (q (w 0x41c14389d50186 0x27426c822313b2 0xb4015812c815b 0x4fc09d82dd1922) (w 0x136411180ad01ee 0x222404e805b089a 0x17ca015c4ef05de 0x64c1778c1908be)) (q (w 0x7b41af80f713aa 0xbbc26c802b005e 0x222404e892d036a 0x2f0442c805b09de) (w 0xbbc0da804f114e 0x22b2015c4ef0066 0x2d3a016c4ef0be6 0x248a027ccff136a))) (q (q (w 0x1a6c3f640ad863a 0x1ac1b580d312aa 0x19541fd87ce8163 0x2a9419f826908b6) (w 0x1a1c3eb8b9b126a 0x299439086d30e46 0x17cc45685bb0002 0x1f7c28987d109de)) (q (w 0xcc01587d30fb6 0xd442e88ac8187 0x2262064c03309de 0x32411f412d95b6) (w 0x30e22f802b0186 0x1f3a09ac4ef1582 0x136409a80c9167e 0x178c1e640c98056)))))) (q (q (q (q (q (w 0x10a43e74135890a 0x9841348655026a 0x1f5c49a8933154a 0x1c8c343871f0e0a) (w 0x144c2dd831d14ca 0x32a09ac0010fa6 0x4d43ef40cb990a 0x2dc42d782f10bd2)) (q (w 0x30c3ed803309de 0xaa209ac0c90056 0x1dbc25541398bf2 0x199436e81390b26) (w 0xc7453287230e3a 0x17a43ef85bb0a26 0x2dc417880010b5e 0x1f6c06180c9026a))) (q (q (w 0xcc277802b0fa6 0xd945478a7a8057 0x38454084430626 0x1f4c2898757029e) (w 0x18b400287028187 0xc20284a90e8e 0x1615180730a26 0x143e8845f0185)) (q (w 0x3263d087d305e6 0x26dc4ae89f50ac9 0x1c7c32488e30e0a 0xc4c37287230e3a) (w 0x278c39d81531502 0x1e84070844306ca 0x117c09ac7d30a26 0x1f4c13680050fa2)))) (q (q (q (w 0x127c17987a10066 0x1f6c01580c90b16 0xaec4e540c98066 0x17a431e84631672) (w 0xbcc3e780030fa2 0xcc01587a10aea 0x1a8a064c0c90fbe 0x4e60388a1503b6)) (q (w 0x1f4c39e80050001 0x3fc5fc40058f42 0x4fe26c8b3e8277 0x12a431685f90229) (w 0x1f4c23f87cf0852 0x1e8403987db0066 0x1f7a0c9c7d10056 0x116c3e78575000a))) (q (q (w 0x1f6c01587d10326 0x127c09a40058066 0x9b422f85bb0186 0x1e843ed873d0002) (w 0x1451f87df0056 0x1601987d30192 0x1d4a061c31f0ca9 0x2ff406540c98f8a)) (q (w 0x1cf43d68513063a 0x199438280c90f4a 0x1cf4391871f0c62 0x2b62064c31d14f6) (w 0x1cdc24a840f082a 0x29ec39186870776 0x1d4c0a7873d063a 0x33c21e84430856))))) (q (q (w 0x32639e845f0192 0xf3c3ae845f16d1 0x117c576803906ee 0x282444084dc826b) (w 0x22d464d83450b52 0x168c0df80fd18ba 0x2e5424a41938b3e 0xadc24b81930d5a)) (w 0xc9c14f08be 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,1026920227353051177),(2,1121528264114225206),(3,220453289377796),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,77380587638373577205080233),(15,18790662149),(16,12102523333613684621382),(17,9187519006122944765993),(20,53198639737299335484866695),(21,1121528264114118710),(22,76171514195261264558989481),(23,8560118009301034123397),(25,136904701681718),(26,139103724535895),(28,14497235077),(30,7231862348606625349765),(32,153933171556359),(33,37782843009597784906457105),(34,12618969110134265028615),(35,18790801415),(39,6936696435076076978289),(42,113260906021007),(44,118761014329477),(49,1819630178432098345),(51,1477228511097069575),(52,153935184994309),(54,34087612104721),(61,11275468937),(62,14496997523),(65,1062963875027230853),(68,6003845798770920023015486570676228),(71,720663361620533263),(78,1121523313560445097),(81,1040433780048076967),(82,29059162171),(86,4612194980717128286261),(87,1121523314164293729),(88,4169450604949961875461),(90,62870046294216368882516103),(95,563012082740944949),(96,155037179535383),(97,15089999660526044921902),(98,32039854985043496782700550),(99,15436669071),(100,5050884559976009687295552803086389),(101,6247675436386975157466415852011540),(102,76170628481297308902916236),(109,127008962437301),(120,4561042818328967511978927799804412723273449476),(121,1085469776657268881),(124,8523368657781697798276),(130,1153045214162034837),(132,89462761392976722774892552),(139,180326417072145),(144,34088887156744),(146,153937466695687),(147,138555177050236),(148,72845455333103915744092305),(150,11806425172212632354869),(154,1121521666642034788),(156,29318960121565953266982929),(157,8523368657784919023751),(158,99135606872476204293734404),(159,16712073431),(160,1819630178902294588),(163,4564054720894298257203219592708231),(170,9445818460808271995045),(171,125908712800453),(172,138554573168781),(173,1945788143073099824),(174,1121500773102297223),(176,968374536474124328),(177,10939768893),(181,8518921552699588473882118044770359),(182,15089675365617135403014),(184,1603336999258103813),(187,10773132750418941878293),(188,7768410484947010900460645147361286),(189,216057591799814),(198,810742502202318980),(199,1026915284316102788),(200,508960090381402120),(201,338961118978929444197279308650184399003748),(204,13208377720165357707305),(205,77380587629359780612210837),(208,309519165886895822622163394607),(210,56628540227591),(211,262460819745340580137078677510),(213,1477234009930588168),(224,819750800968704134),(225,62126433665041),(226,1035923583082487942),(229,115154353777909426801123369),(230,68009715098090362155139208),(231,217710416633932),(232,77380403125888047004614815),(233,1612350795918647383),(237,15975119085003753037832),(239,193520556802065),(240,8892267487368991350926),(241,69520245214845787398389897),(242,563012082741321798),(244,1616860993286889573),(251,1121496924677128340),(252,16711868566),(253,1085494517078286505),(254,15237402456538739040278),(256,139104932896993),(257,1121515618588950614),(258,11363649245956354228265),(261,1387177408666705956),(262,1135044010731823267),(263,1396149973305188390),(264,102266259734690),(266,1441321209106374676),(269,15827815377532200001548),(273,105016045478050),(281,138554371768461),(290,1612345298024652847),(291,15101255813),(292,343046002966324820440256761756661417525345),(293,508960090381336636),(296,6789226074074929946774),(302,21475221545),(306,1711436585126035516),(307,175930249420817),(314,16779010207),(321,1860043276791988246),(322,4612194981816908087344),(324,616563963479774770180395901014),(329,7708108024709140588039879178502148),(336,837769598330101906),(338,4169401057655667466281),(341,47832312872979),(344,2941225),(345,508967237542461488),(347,1769619),(348,8707908163813708087502),(357,140754200305824),(358,1878069771674361916),(359,76473265998789106457747625),(363,76473745609624827953840224),(378,1153060608667058324),(382,6287809439160947286568942512021513),(383,1878034033922203674),(386,9297969755651279323276),(390,124258908332187),(391,175925887311889),(392,8080529691580627828890),(396,76470793806277572941717637),(401,170982246301751),(404,1026940575633997972),(406,14497120435),(416,70126147123818736689520804),(420,131404458836150),(421,12819284126),(422,227057339318334),(423,153935319040007),(424,123709488234655),(427,136905372795105),(430,887298196832829572),(431,896305396087570564),(432,950348591616016516),(433,124804368744580),(438,12102523333613012975620),(443,125358017388676),(445,136905372786913),(448,562984042241646614),(450,1860047126156468231),(451,99143944944950097314693188),(453,968389382498336903),(456,126458200178887),(457,153935184723973),(458,126457663250566),(459,71939572733229025648033926),(461,31133566367625808347209764),(462,6510963001938073101909689826205702),(467,616563963479761275878819299462),(468,191323345518685),(469,1837526928123871308),(471,923326993851793540),(473,932334193106534532),(474,138555176222816),(475,34156176249234388490338350),(476,986377388634980484),(477,175929444237329),(481,940931148534558578333876600892),(482,1139540459775164578),(486,1010270297401734465100022734926),(491,8486488680986473775238),(494,64685132304261819372134542),(497,1711436586065436741),(498,196819494387791),(501,7637744768020833730696),(503,1040450275608289415),(509,123323420671532150286983255),(513,1121527164602982598),(517,277330608876325199904686833680),(530,1085494519158710445),(531,1801489334743490578),(535,120411020517511),(536,77682819084264536679022688),(537,8338856175002692501651),(543,136903627415685),(547,574474002033391397286920388742),(549,1540298698364862486),(560,131957436039355),(564,137453652033695),(568,3911142140323983638604),(570,4575269962973801226318),(571,15385039454025036480553),(582,127008962322565),(589,9335174029560946368727),(594,15436906723),(596,15680241424942858838024),(599,1121523865061089461),(600,13134644792563807584292),(601,1139547610292166844),(602,594281042293027106007618306180),(616,7932924204995788923025),(617,7139717697535322627802981325979692),(618,14020966716627682312237),(619,123157516836918),(620,1966243),(625,139103590449315),(639,1333121018059104264),(642,16107348102),(643,8855419053362740609158),(644,563012082740944937),(645,4612194981816639651888),(646,16711868439),(647,12282224787),(653,1860048775423770686),(654,1603350193599430733),(656,13429734148748914294828),(657,216195324518252552),(658,33854018585804027250196524),(663,1153060609002422434),(667,574474000446768720772995268740),(668,9445872508951669956775),(669,1135039063399170220),(670,1135037413527748780),(674,176477455179783),(675,202317723459632),(679,130307430326404),(684,131957436039342),(685,131407076245678),(687,1153054010859258001),(691,15680241429891399680048),(692,2150190451166549790739900311707652),(695,633901773527669405504041549969),(698,139103523110999),(700,16980336799),(701,68628656840651636662133108715886927942),(702,1585447395251560456),(707,9334836216703308955793),(710,3911146634575412912132),(712,1044961022799651021),(714,8301967182756440096913),(715,1860053722890649650),(718,54500498012690629842802972243997556740),(723,13135667103081949831245),(740,138555311210682),(742,9445854489601129496616),(745,2287643989510520619030),(746,1139547610292166804),(763,213856219611140),(764,14497234965),(765,1950104272545177622),(766,19931512840),(767,1080982120351064196),(768,1751958533056086060),(769,222652312633348),(770,1396172513025081391),(771,224851335888900),(772,828762948898177174),(773,277313379838514095941117673481),(774,14094467093),(775,262474118076930293647676858374),(776,508939745993342984),(777,9445872513891552591920),(778,11364140213082998087730),(779,3318031),(781,1603336996103946245),(782,3547409),(784,3173083187703512612868),(785,32039854985043497118449708),(786,1256562576193077324),(789,1333121018595975206),(791,3514649),(792,3547417),(793,3350811),(795,855785096552194183),(797,7969808682095662497926),(798,1139547611030364308),(802,3481897),(804,3547433),(805,43985028694024),(806,1751958535203831884),(807,1783483730447679532),(808,1806001730732277836),(809,1819512527466643500),(810,1842030525603495980),(812,25636487227),(813,93394131746702770099945516),(814,125358352932996),(815,68726724927536),(818,3547445),(819,4169401036213244305413),(821,1008906931979452512),(824,3547447),(825,1824016129241759820),(826,3252549),(827,76171514195261264894460068),(828,591805464999363113123472277638),(829,92368641335345),(835,3547457),(836,12349366324),(838,3318085),(839,3318087),(841,3318109),(842,202326246514785),(846,1481746407194722384),(847,3481929),(848,986391683225870484),(850,80273342496875),(851,277332120402588647808677019694),(852,1783483732595425356),(853,756685010740740136),(854,1026900988382969956),(855,1134987379439861884),(856,11806997163453323280444),(857,180325276221481),(858,963850593599782998),(859,279256165802983460),(861,3449175),(862,33249260460539738191224854),(863,3514711),(865,1657386792662171727),(866,1571814550109012044),(867,819735405523927094),(868,1035908187637710950),(873,3514721),(874,1008886589873487968),(877,3416421),(879,3481957),(884,3449191),(885,3481959),(888,1044961018638401669),(889,277331515939669833294834925612),(891,1896106156053831718),(892,562984041973194774),(893,270246217769156630),(894,6752283039184717004945),(898,3481969),(902,8854941615169538023465),(903,140752589619345),(904,75264524642111616764641415),(905,65591494578024475350147206),(906,126039962567257065372590100),(908,279253416688271382),(909,15385039458423552778281),(914,1724940787072729168),(915,208915598639157),(922,136354073264332),(926,563012082606710825),(931,1657386792527724585),(944,7181353014),(949,596757225156450586629628092585),(952,1153058409979617496),(953,224307687694414),(955,224855966539780),(957,61147003104704681321083656176239247404),(961,131952670801969),(962,1044961019980849285),(963,9335174030110768922792),(965,127558852722851),(966,1950087778931122184),(967,118211594469399),(969,923346238124064922),(970,9187559539626887987366),(971,13134545706772720951337),(973,17181941941),(977,9445872513350320717972),(983,1711436585125765173),(988,2941239),(994,123709488029855),(1004,1441220607819104301),(1009,1657386792661942317),(1010,126458870415447),(1011,34088887173140),(1012,968389381894627487),(1013,1013428674085658705),(1014,1477242806694608904),(1015,136349240836228),(1016,436899746759081992),(1021,140752589611168),(1028,222108462866476),(1034,4169428086949476229161),(1039,14094924823110015828030),(1044,15369699461),(1046,886420685468218481171663208511),(1048,1612356293946564646),(1052,819737054791368758),(1053,436899746758705172),(1054,855785096552554646),(1055,10920927384338228887560),(1056,6789226077373397647508),(1057,34156213174253781957345348),(1058,3383639),(1059,3210102802482377187369),(1060,3383607),(1061,51509735027116656698627264127892078596),(1062,279253417023684628),(1063,3416445),(1064,3121505),(1065,923346238124015764),(1066,3449113),(1067,37783101291044111051563044),(1070,9482766001497739919541),(1071,1085494519158989007),(1072,1153058409375260853),(1074,3383679),(1075,3137917),(1076,59485244986134619735526171165673766956),(1077,4612194984565821636688),(1078,1612349146651205702),(1079,1031444175932506318),(1080,23689920560),(1081,37783101106373986005458964),(1082,16711868437),(1083,11363649242107861958661),(1084,210015110414398),(1085,3726548580652896616489),(1086,37782842978067640652111918),(1087,3137857),(1089,4612194981816908087334),(1091,563006581961564201),(1093,21475287088),(1094,1139548160853377249),(1095,34156213174254881468891177),(1096,9445872513350387933352),(1097,103366442524819),(1100,1819630178902294581),(1101,96718235010741691102576644),(1102,153934379515921),(1103,3416373),(1104,1153060609002676412),(1105,1265544484197122068),(1106,140754200223928),(1108,1076480171736342663),(1109,6789226074075533926550),(1110,1153058409375244457),(1111,279807698323486957053413761044),(1112,3383655),(1113,3948067158065498464297),(1115,122105418761066291059302436),(1116,563012082741002288),(1117,8523224525002509770911),(1118,136903627563167),(1119,1121499673590669445),(1120,32988570238984),(1121,68725651243063),(1122,32989040254996),(1123,208915598639164),(1124,3121463),(1125,14496866437),(1126,170427993702438),(1127,30239925600294),(1128,27649359932),(1129,32989040230438),(1130,68725651259452),(1131,1337602078234935316),(1132,176474837819428),(1134,846776247694688403),(1135,1400688211777126460),(1136,1032535088021565812106118635556),(1137,3449161),(1138,262474420308376188456381071364),(1139,436899746759098376),(1141,231452566929416),(1142,1612345298225651719),(1143,1333122117302255623),(1145,76473782543651417588236436),(1146,3449129),(1147,4612235510914415722556),(1149,1121528813736173783),(1150,1878069772278399036),(1151,1463728159052120140),(1152,828762948898160788),(1153,4501501006573151379494),(1154,1396149973036736550),(1155,139100905914530),(1158,1153060607324881084),(1159,218256749289476),(1160,123156577312808),(1162,62127104753681),(1163,75262384554053699334561942),(1164,950360688592978068),(1165,1711436585461653596),(1166,170427993727014),(1167,8855365009064680710278),(1172,279256165802983444),(1173,193521630584924),(1175,140754200363223),(1176,1261055727171174407),(1177,563017030878871612),(1179,15101255830),(1180,68723168157734),(1181,118761685811348),(1182,18790817814),(1183,139103723774005),(1185,14020088513050473570349),(1186,3514697),(1187,2695465),(1188,564565946697609663854914347156),(1189,180325276237865),(1190,18791718920),(1191,218254266122244),(1195,55314776489015142755066006),(1196,14362591329),(1197,1017933926738911410),(1198,180324605132841),(1199,18791718932),(1201,14497276051),(1202,1031427681043259561),(1203,1945617166800248880),(1204,180326148710470),(1205,1477242806694625288),(1206,210014103363639),(1207,1121496924677243028),(1208,103915996954786),(1209,138552827412577),(1210,136904768676024),(1211,4169459609949858037808),(1212,2531609),(1214,1139547611097137321),(1215,139104932921569),(1218,828761849185280148),(1219,2695449),(1220,22078980104),(1221,1121499673590669476),(1222,49183586029541293431822139553807908868),(1223,11275468809),(1224,508960088904769556),(1225,436899746758688776),(1226,1121500773102297238),(1227,9335097462319832473764),(1228,279253416017051656),(1229,1819630178432155692),(1230,153935319212039),(1231,2629913),(1232,26391030841364),(1233,16711868564),(1234,117661570228358),(1236,1044961022799282309),(1237,8781695141208057888974),(1238,454892702778335252),(1239,508929300297318408),(1240,14698610836),(1241,1711436586065633325),(1242,103364831731859),(1243,162730942472230),(1245,7674638263316085088398),(1246,15385147558008749203476),(1247,43985162911752),(1249,732949363068065805943653335046),(1250,1117010917370028164),(1251,15237506057473788264470),(1252,140754200305848),(1253,1153060606586691772),(1254,1477242804882251784),(1255,72845455265533977341075592),(1256,1139547611097505960),(1257,16845930644),(1259,1121523316177813670),(1262,131957435981998),(1263,14698610884),(1264,1153058408301519029),(1265,508966136084504593),(1266,4612194981816907989030),(1268,34156213174254881670037540),(1270,1657386792527913008),(1271,1333127614860394513),(1272,23958028296),(1273,1071983720074371111),(1275,1121523316177961144),(1277,100066832932904),(1278,828761849185288354),(1279,208915598630972),(1280,188022327394323),(1281,76470978332271153312424084),(1282,9445872513900143747260),(1283,1080981565830127687),(1284,1044962122310688903),(1285,4612194984565083340848),(1287,180333128056873),(1288,1022418282630906004),(1289,1013428677307007121),(1291,8523224525002509566087),(1292,1612349146651090982),(1293,8486511133005321789481),(1294,188023401275411),(1295,1031425481885761669),(1296,1121523315305259177),(1297,828762948898250902),(1300,1612349146651205670),(1301,1333197440761012260),(1302,270246217768943636),(1303,1139543212245655733),(1304,72846082459336082153635976),(1305,846767450393575557),(1306,1612345298226176038),(1307,9335174030110903541857),(1308,828762948898046100),(1309,1139547611097129129),(1310,30528992813381748808515604),(1311,139104932864184),(1312,175929444237353),(1313,1612350795918622807),(1314,139102919516319),(1315,118209647992979),(1316,1612349146651205719),(1317,180326685523973),(1320,170428463505427),(1321,31133566403654604560826376),(1323,70126220951332925597876358),(1324,193522435891277),(1325,463901001410486280),(1326,4575269962973801201740),(1327,558504634151977036),(1328,13208332681418425950249),(1329,162730942472228),(1330,1711436586065690677),(1331,14497235125),(1332,118761350144133),(1334,8892371100950639263949),(1335,508936998019768340),(1339,15385147569556507369540),(1340,208924121587772),(1341,1711436585461653564),(1342,1026936176379338912),(1343,1044961018973945989),(1345,1117010915759415428),(1346,1720550987703746607),(1347,153945722355720),(1349,18791718953),(1350,1720545485649223727),(1352,950363987329343654),(1353,63140865403075485482535976146993307694),(1354,1396146124343336982),(1355,9335097462319832539309),(1356,1612350795918532659),(1357,75566202600099326507532468),(1358,1612345298024325127),(1359,1603340847884836932),(1360,1603336998922854436),(1361,14430011540),(1362,21475860539),(1364,234199826416320516),(1365,108312969494662),(1366,7674638256168252850309),(1367,1333088032240345093),(1368,14429618245),(1369,1333121018260430853),(1370,1540287703248683030),(1372,216195324518236168),(1373,14430011573),(1375,138555311210687),(1377,118761685434439),(1378,8855482117502896029894),(1379,72845418376549429549342860),(1380,8892371093253319286929),(1381,1819512527466668073),(1382,8264965591174996852832),(1383,8892375605650314944687),(1384,981902380337037398),(1385,21543182344),(1386,1040457422433755271),(1387,923341288442593425),(1389,222658218958924),(1391,72845455265533977341075596),(1392,1153060609606951141),(1393,108210298345798399638880311),(1394,1914160141344555088),(1395,31133566489221897969254408),(1396,4169428079251954999304),(1397,1139547611097399480),(1398,136904298873028),(1399,68915560935102388437680260),(1400,14698446996),(1402,9187550532977523703905),(1403,270245117116448776),(1404,138004011876556),(1406,68010047279112320812572822),(1407,972895730301067399),(1409,1121527164602982497),(1410,1153058409308528824),(1411,508963388580560913),(1412,15101255828),(1413,4169428079254102523912),(1414,1603340847884836900),(1415,563012082338471996),(1416,732948758531360015135107252228),(1417,1540278906820018231),(1418,1126026915805282482),(1419,9445872508951535927465),(1420,170427993702422),(1421,1139543212245655721),(1422,16980050101),(1423,508963388580618262),(1424,123709555343505),(1425,7637807826662960914582),(1426,4501501006575768625199),(1428,16644751457),(1429,210014909087799),(1430,1153054010859167904),(1431,1657386790648406055),(1432,36875853429412795251048468),(1434,279256165937201174),(1435,1153058409979633880),(1436,15101255876),(1437,1153058409308528856),(1438,118761685926023),(1439,16711868578),(1440,1040449725516734599),(1441,1121528813937500376),(1443,75264192600716641195188359),(1444,9335137996365948010660),(1446,170427993726998),(1447,80273342496881),(1448,614090803816416130059610931383),(1450,1139543212782297220),(1451,18790662161),(1452,197366028582950),(1453,139104999669869),(1454,14496727187),(1456,1040457421158785193),(1457,26642366473),(1458,1139528366153908310),(1459,9445872508401713086673),(1460,123709555343519),(1461,170430141227061),(1462,202317723713553),(1463,1135039063399170237),(1465,2695489),(1466,1657386792661942313),(1467,8302021208908934291598),(1468,4612163447821745758254),(1469,8006774238283755307172),(1470,8892253978219376681096),(1471,1657386792527724561),(1477,1139547611097530552),(1479,1139547611097522360),(1480,262474118076966323544475885574),(1481,9187564042126802657476),(1485,175930249560117),(1486,131957436039345),(1487,15235317908),(1488,1139547611097530584),(1490,140754200363233),(1491,887308094182588581),(1492,508967237542461481),(1493,59152836575139768046038293449271525420),(1495,136903627669652),(1496,136901480063140),(1498,56630687752233),(1501,30829305680793252013326340),(1506,8412679160296561352741),(1507,1387164214124453908),(1508,1914091971422199856),(1509,1008926177124515936),(1511,4169450606049742061616),(1512,77380587534777038927208597),(1513,4516322870451773115204483610472812604219768836),(1514,140754468757692),(1516,1783483733065261132),(1517,115461875736709),(1519,7342659925882862485639),(1521,1333121018596024361),(1522,10920963408737201324040),(1523,117661570228361),(1524,10920927384338698674184),(1525,1071984270166999175),(1526,9335183037310225391812),(1527,16711868614),(1528,1720443784716410942),(1529,4612194981816908103728),(1530,1139543212715417788),(1531,37783101318059662709833774),(1532,8523368657784918950023),(1535,1477237308465479748),(1536,1819512527802261548),(1543,13577312605486631723077),(1544,1711436585126035509),(1545,1819512527668027438),(1546,828761848916811924),(1548,139100570427539),(1549,65894242622850078675615876),(1550,1860048775423909950),(1551,1720442135448969263),(1552,262470492037476331143924473900),(1553,71939646596699983966560264),(1554,1603336999258267693),(1555,262474420123940274566078980100),(1556,1842030525804879918),(1557,860288145685758111),(1558,9445872504003733766317),(1559,1387164214124494893),(1560,1035951066040688711),(1561,1720442135448633391),(1563,1477237308465381417),(1566,70126220951332925597876375),(1569,1116993323573371012),(1570,75264155684703894810968198),(1571,9187528014426543669428),(1572,136351724003460),(1573,1153045213557809297),(1574,574468863360720706075104714918),(1575,454892702174330902),(1579,16644177929),(1580,8892375605650314879142),(1581,1117016417277452433),(1582,8523251546600273862791),(1583,6936804533563708219540),(1584,224853684822022),(1586,3023169),(1587,1400679964164792358),(1589,1026939476390805701),(1590,8781695141208057848015),(1591,14497120437),(1592,8264956578477043122272),(1594,616564265785070718620582330505),(1595,7464206539423253271344979938164740),(1596,1153045213624918161),(1598,77380144848943670346965168),(1599,62126567899153),(1600,71637304308265030409142420),(1601,596757225156504618829234905250),(1603,1044962114592628775),(1604,75264155630643656852258966),(1607,1035947775090065607),(1608,60150848751903525773131908),(1609,13208332681419566661655),(1611,1121522215793655977),(1612,1477219162093846533),(1613,8523220018653901873302),(1615,986376289995882636),(1616,1153058409308151977),(1617,563012082741321815),(1621,1121528813467664591),(1622,1823986987552620550),(1623,4888635188480499354405059534512278),(1624,508963388580306952),(1626,77380439942792452984569952),(1629,1121523316176773159),(1631,6862963503626974257287),(1632,1121523316177797284),(1633,8855482117502895767718),(1636,72241877799447149084442760),(1637,855771350710730775),(1638,77380587593332631518183569),(1640,950360688727080999),(1641,9445818463007429484711),(1643,810742502202318983),(1645,626473528865958842727098843298),(1646,55314702657001752064344206),(1648,14906410425567597281333),(1649,123315045764145496264917068),(1650,15348082927576656674823),(1651,52894415723250505335914540),(1652,15101255861),(1653,262470492037476325645896499244),(1654,7969961829221265965064),(1655,1121528813870391512),(1656,4612194980714644955184),(1657,34155733378734739530481672),(1658,3911146634575614427180),(1659,1062963875027648657),(1660,1819630178432057388),(1661,18790645777),(1662,1130507972356915350),(1664,140752589553823),(1665,115465624150921100168511526),(1668,1139547611097522392),(1669,15089945617330315075628),(1670,1842034377115516977),(1671,4612194981814290841641),(1672,1121528812863414441),(1673,170434436194357),(1675,10331005444226247024648),(1676,228701640138788),(1678,40047699364997350205752611991805223045),(1680,224307687694423),(1682,197369115754501),(1683,14094540933),(1685,131951194325124),(1686,8412679167448890220630),(1687,125908578574484),(1688,2924897),(1689,1013428677172781201),(1690,4021867642411983519822),(1691,4612194980714644955177),(1692,129757943210147),(1695,262472608100405040758483435564),(1696,126457864577158),(1697,968375087236694163),(1698,4888652519338559649412119413268620),(1700,9445872508401713160408),(1701,9445872513349515485353),(1702,62129319895057),(1703,32039854985043496916934660),(1704,125908510998661),(1705,131957436039359),(1706,1139537714687090857),(1707,594281345004146879235148103814),(1708,70126147164347284642439316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33c4718a0f0885 0xeec0e184090d02 0x10ac0c987428353 0x117c09a875d0352) (w 0xcc06487a9063a 0x2522064c0050056 0xbb422f8bb101c2 0xcc0648001052a)) (q (w 0x32a064c02b000a 0x9b468c413584c2 0x1e943fa8bc50e2a 0x278406780010936) (w 0x17a422f863d0aea 0x1401980c9024e 0x126c3fe40c98056 0x2a842384193806a))) (q (q (w 0x1c8c24288c708ca 0x6ee33086650dbe 0x19046728be31319 0x34422183650e36) (w 0x82c15780cf01a6 0xc740b788270376 0x1cc21487fd0842 0x5bc44f88e08377)) (q (w 0x117c24381ba8387 0x2f404980788377 0x5441e783d50172 0x10ec01c876506ee) (w 0x298c12d8a2b08be 0x1ec440b816f0c82 0x1ec40c981270376 0xc740e188170002)))) (q (q (q (w 0x40c9812708be 0x285a0c9c7b1102e 0x22fc4498d2b01fa 0x1d940ddc8bb12e2) (w 0x64c176829509b2 0xbb426c81ba8327 0x3240c941bb852a 0x326002802b0066)) (q (w 0xadc01c85ff0969 0xe20c9c45b0852 0x1ff20e3c42908b6 0x202c0c981e788fe) (w 0x1842114c0c9000a 0x1cc11fc2a50892 0xa1e39e831d0fea 0x1cc15284490a45))) (q (q (w 0x9b440d880102de 0x166c5ad4287850e 0x2904220856b0626 0x33c34183650e16) (w 0x26bc2548cf303b6 0x2f143fa840500e6 0x41368287006a 0xbb4114802b050f)) (q (w 0x1672152c033000a 0xb3434d41ab8356 0x228c08642bf863a 0x6ac074828f01a2) (w 0x2c418e8405057e 0x436056846b0a26 0x1ebc2b58d0b07f5 0x18c442787050dae))))) (q (q (q (q (w 0x1aa20d5c6290c5a 0xafe0688b6308fa 0x1a1c332813506b5 0x43c3bb83fb0dae) (w 0x2c628980b1063a 0x18a40d5889f178d 0x11ac08682bf0162 0xc7428980ad161e)) (q (w 0x101401a87b5015b 0xa943d687a90f4a 0x4114802b0066 0x115a058c00505da) (w 0x12a40ad410d8712 0x9b4202807303b6 0x140c980b0826b 0x1cc67684508163))) (q (q (w 0x5840fc415b880a 0x20b0c0050056 0x10a40ad41ab8006 0x56e22d81610452) (w 0xac11482a3050e 0x1cf440041618066 0xa9638f8a7a83f3 0x2b215fc5750f49)) (q (w 0x1ed43d287ad080a 0x1ea4114815b057e 0x2b6015803302c2 0x58614a80e115dd) (w 0x38c51c81bb020d 0x40b0800b0012 0xcc058815b015a 0x1d6a056c0050056)))) (q (q (q (w 0x1cf43d340b18376 0xac00280b10002 0xcc05688030452 0x64c3f9402b8192) (w 0x2c4015880f006a 0x1606480ad000a 0xae3e888bd0eb5 0xc3a056c0e90111)) (q (w 0x7242ba83b5063a 0x1c40ec86450d06 0x1c6401816f04d6 0xa3424f817b1479) (w 0x270c5c884df0c72 0x13144ae806706f2 0x1cc0ea819517c6 0x24c4056406782de))) (q (q (w 0x2e7c26f40ad8222 0x1b540408ac7134a 0x33c0688089007e 0x19c1b2836b015a) (w 0x96c0ca814d0a1e 0x298c0ea84ff0eb6 0x131431486410d36 0x1fcc0b788070fa2)) (q (w 0x25c4dd406780e6 0x20c1828bcb04fe 0x2ea041c14d0102 0x282405a8caf044a) (w 0x1b5456681bf0126 0x14443ad814d0106 0x1104532842d0856 0xd942c780cf173e)))))) (q (q (q (q (q (w 0x213c38d8205055e 0xa8c3c08067113e 0x13ac038874102de 0x200c2ba83b5063a) (w 0xac3f980050fa2 0x2bc2041c1c90066 0xabc1b28bcb019e 0x227c38d8411082e)) (q (w 0xed418e80670106 0x1fcc03887410aea 0x72400284eb0056 0xae019880302de) (w 0x19e17784eb12e9 0x2743ad8d1d1599 0x1e0427580671912 0xac3d382ef036a))) (q (q (w 0x1f42015c0050fa2 0x22ec3ad40678cd6 0x1e0403388bf12e2 0xac00082ed052a) (w 0x37463840678fa2 0xa541768a39142e 0x1f44015800100ce 0xac1bd80048057)) (q (w 0x922033c47f0057 0x20e421e40718aa6 0x1d5c01c84290276 0x19c3e7845b0852) (w 0xd5410a880880cf 0x19a041c6730cca 0x15f456d40ad9942 0x32603980630163)))) (q (q (q (w 0x19144a286d30d06 0x116c59b41078c8e 0x18c4545415b800a 0x12b43ac86e3195e) (w 0x336c24f85d90a22 0x14e429781ff159e 0xd43d287f5178a 0x13ac43080010066)) (q (w 0x25cc0338005015a 0x140ad84eb0f16 0x1b5c064415b8056 0x18bc318869f0d0a) (w 0x11c04440c98c5a 0x3240838073107e 0x22657b80d101a6 0x1fd45e2831d00e6))) (q (q (w 0xac01984c50f4a 0x2184000815b015a 0x1d8400284eb00ce 0x11fc0028b3708b6) (w 0x5bc04440ad8056 0x1d72044c31d00e6 0xc0008089117a 0x1d840338033098a)) (q (w 0x37c1af41078056 0x404229843d0a1e 0x116c21483ef0ea6 0x41e03381070eda) (w 0x1fd43d280890355 0xac01984c5020e 0x347429b40338ec2 0x1d6407b80fd013a))))) (q (q (q (q (w 0x14275877d1912 0x25d403381b505de 0x19c00284eb05de 0x36435740338066) (w 0x10a41f78039087a 0x179c400806708b6 0x11fc0198005015a 0x17a42d740058056)) (q (w 0xce0d88c588057 0x8c429e406797aa 0x27614c88dc8113 0x10ea056c56d0979) (w 0x56e214810788b6 0xfec32a833b0341 0xe74369833702c3 0xe020bdc6850a8a))) (q (q (w 0xbf41aa4193866e 0x18c4089817b0342 0x64c0b086d70ce2 0x2f4c600417b81de) (w 0x7c022817b0676 0x19c431888450226 0x64c0b086d70d96 0x6141a0404581de)) (q (w 0xadc06f8b4e82f7 0xa7c58a41bb9346 0x332426e41d58b8a 0xbca102c0a30422) (w 0x18f451f8b3b17a2 0x33bc00282c90bd2 0xcf4002422588be 0x8c66128baa8453)))) (q (q (q (w 0xd4a146cb670939 0x15b42f9429f8cf6 0xb3652f848a857f 0x2a4a0cbc19716f1) (w 0x219442782d11866 0xd4c33e867f1092 0x1d6216cc33d0b76 0x1e0c38c42db81de)) (q (w 0x3c60d42dd867a 0x10ac45484da85bf 0xbf621e84430b3e 0x11142b68d390005) (w 0x13ac59b878b09ba 0xd8c695835f015e 0xe51086d50d56 0x2be3d388470fe5))) (q (q (w 0x2bc182c47f1a59 0x10a4221836506ea 0xc53480e30842 0x1f4510800506f2) (w 0x202c69b83b48007 0x1e8c18287a71006 0x295c18984eb0b52 0x10a41d382c51232)) (q (w 0x38c46585a30b3e 0x288400282c914d2 0x13ac52b43378006 0xc19b83631a56) (w 0x1f451080050592 0x241bb8c6e8007 0x33c219bc4e70006 0x9b41da85d3032e))))))) (q (q (q (q (q (q (w 0x202c19e857501de 0x201c3d387f31006 0xc1427384eb000a 0x28842148337077a) (w 0xcde533819789ce 0x1e943d880450f69 0x168c57740458f5a 0x2d219dc0e1087a)) (q (w 0x167c1bb83d51412 0x53421e844305fa 0x1b43a0800901c2 0x1fcc077833d0eb6) (w 0xc51080050f4e 0x308402142fd866e 0x1cdc0c9847d08f2 0x10e07787ad0f6a))) (q (q (w 0x2fbc510830505f9 0x12f42eb82be85fb 0x10f415a82bd162a 0xad625185b50b5e) (w 0xafe2a881570e21 0xd4e2d184371901 0xd7e22182bd1981 0x17cc19383530bbd)) (q (w 0xd7c21b8d590422 0x166c2d1842b057e 0x100c4eb81bd056a 0x16d42d782fd0946) (w 0x6f60018013066e 0xad64fb815706bd 0x2dc08980730085 0xb140c782210426)))) (q (q (q (w 0x31642f9404381de 0x4c2d7804312e2 0x167c02e805300ae 0x541ea83cf077a) (w 0x15d400485a3086e 0x34b458986c10c62 0x10ac15a8365015e 0xde4001838f071a)) (q (w 0x145108421037a 0xe5338c6f032e 0x7fc21e82bd0ced 0x1740ab87950856) (w 0x1f42518d57071a 0x27dc1af8cef09b2 0xb72015c4e70056 0x12540a7815305b6))) (q (q (w 0x100c4eb83e9032a 0x355c5a3802b158a 0x1f400284a309ce 0xc67784d91442) (w 0x1a1c14f86b08057 0xc4c595833d0e62 0x7fc05b818f058a 0x1374661853f173a)) (q (w 0x2824562805700ba 0x124c00480050b52 0xddc1d683cf07aa 0x10f422185a30b3e) (w 0x16ec0158cef01c2 0x121c5108225076a 0x308a021c0090006 0x1763d487f500e6))))) (q (q (q (q (w 0x1a9a021c0430001 0x27fc59583cb17ee 0x21944278a791266 0x230c0c9867d0cfe) (w 0x8dc19e85bb06aa 0x3bc1ed831312e2 0x33bc26c8005098a 0x1ff2057c487076a)) (q (w 0x2bc3d287f51a6e 0xed46778a21000a 0xb1416f8313090e 0x168c215842900b2) (w 0x34ac53480e31196 0xac677807d0086 0x40018a21044a 0x38c46589188007))) (q (q (w 0x9b416c404394d2 0xc021833a80fb 0xe0008a210056 0x1fca015c0150a0d) (w 0x214448d40af9a5a 0xae00c802a81c7 0x1ff20cbc4151641 0x107a0dec0af0046)) (q (w 0x2448f812f0102 0xb5465d8b12825f 0x1cc439586710d76 0x14077833d1656) (w 0x8842fd87308443 0x14077833d1656 0x164c0b842218b76 0x1b6c42782d10526)))) (q (q (q (w 0x1cc439486870ce2 0x201c1108b2b1006 0x1419e85bb01de 0x5c429f8c2282e3) (w 0x1fcc3d38073067a 0x202c275800508b6 0x2dea110c00308be 0x2d840c28c830606)) (q (w 0x5ee251842502f6 0x1e04112c9710001 0x317a149c00308be 0xbc4019829301c2) (w 0x160a14fc00109d6 0x1dac1d683e70112 0xa4c0fd82770aa6 0xa7c2d080e10582))) (q (q (w 0x172c11082f102f6 0x13ac22d87810002 0x226001845f1016 0x179c17888910ae9) (w 0x202c04483b5171e 0x117c22d87f30002 0x16ac3cd40898006 0x2c74001800102f7)) (q (w 0xb400041fb8002 0x2242ae800308be 0x33c465a402d83f6 0x157400284c50be6) (w 0x1e9c13681fb076a 0x224001845f005a 0xb1c0b385228443 0x9b407082210626)))))) (q (q (q (q (q (w 0x401687a700e6 0x117c22d87f301de 0xb604480050006 0x1cc00280ef0a45) (w 0x14fc0b8422184da 0x17f44db819509ba 0x8840b382c50b42 0x9b403985ad0626)) (q (w 0xb417887a701c2 0x116c3f980ef0112 0x117c0fd83b5000a 0x1cc30880010006) (w 0x22401682f10f4e 0x117c22d87f301de 0xb60018001000a 0x3c45ec408988fe))) (q (q (w 0x212424583fb08da 0x5ac3ec40f1908a 0x18bc342885502c2 0x1c1434a86310dae) (w 0x21c407841618c5a 0x1eb4032831f04d2 0x24f4089801f008a 0x11142028161021e)) (q (w 0x3bc0c9847908fa 0x1160bd8b1c803f 0x10ac14b830d0621 0x154c15f89710422) (w 0x128c2128b030cf2 0xb2422d877d1a5a 0xb40018001000a 0x6f2078c08909d6)))) (q (q (q (w 0x121c001800108b6 0x116c3d24161805a 0x22400180f102c2 0x7fc10380708113) (w 0x22400082f112fa 0x38460a4071805a 0x4178807101e3 0x2b458140718112)) (q (w 0x22b401684a3030a 0x1c4056c4ef0002 0xcbc2f940718112 0xe3c60c8d2a82d7) (w 0x137c0f98be70be6 0x6c41268557005e 0xb02017c0e1182a 0x1684070816b82d6))) (q (q (w 0x22b41788487005e 0x1c404484ef0002 0x384000402f805a 0x2bd42d0816b01c3) (w 0xb4243802f02d7 0x13bc00088ad05e2 0x922017c0710112 0x3842d08165130a)) (q (w 0x25f4277802d15ea 0x1c6056800105e2 0xbc4038855301e1 0x95407840718002) (w 0xbc4456807102d6 0xb4243800109de 0x1b641184071805e 0x144c23c819306aa))))) (q (q (q (q (w 0x1ed41ce81a1003e 0x1cc03287ad0f62 0x131402e8c2308fa 0x116c0228d2d01de) (w 0x45818af5093e 0xbc19a802d0006 0xc1200fc00500e2 0xb4001805d88b6)) (q (w 0x1732044c00100e2 0x3bc0fd81610be6 0x50c0a6898f1332 0xc241f88c3d032a) (w 0xd246a989dd1986 0x95404484a30696 0xcd40168487003e 0x141648071005e))) (q (q (w 0x7c273805c803f 0x1c401680030002 0x1764298b92803f 0x10cc044c01505bd) (w 0x5344c78114815b 0x2e4c02e8793019e 0x128c58a842b015a 0x7c00282c90696)) (q (w 0xc04000829700e2 0x17601783090616 0x174056c45b015d 0xd2459587310c62) (w 0xc000853f0aa2 0x7c00282c9090e 0x16ec016802f00e2 0x7c58180ac803f)))) (q (q (q (w 0x1c424380030002 0x116c400401f805a 0x4022801f0006 0xe016847f0006) (w 0xb4c3ac83351995 0x1200fc28b120a 0x2bda016c003169a 0x1ac06981750626)) (q (w 0x8dc0198bbb17aa 0x179c17981c90a5e 0xb2426284eb171e 0xbe00280030546) (w 0x5d40b7870518ed 0xce1aa86b70d06 0x11611c82410565 0x11430781c9050d))) (q (q (w 0x1014019831b062a 0xcf4466802f0ffa 0x131401680e701d6 0x1fd43fc877d0516) (w 0xc1518035000a 0xc15180350406 0xc15182d6805b 0x14bc03382f2805f)) (q (w 0xb242758b8f0bce 0xce00182a3000a 0x297402ec3c7070d 0x226449584810d1e) (w 0xc4c01987fd080a 0x131419e835508f6 0xd43fc877d0b96 0xbc00280030546)))))))) (q (q (q (q (q (q (q (w 0x212434f86d30cfa 0xb6016866d0cde 0x275c0ee8cd70381 0x1416483ed0aae) (w 0x111a017c0030546 0xce2518009091a 0x19e21585c31629 0x19c15c853115a1)) (q (w 0x156410480678542 0x6340ee8c450022 0x2c14616802f0066 0xa8c01a80050592) (w 0xbe27384a30006 0x2e7456282531899 0x10b40ea40338ab2 0x8440db83b300e3))) (q (q (w 0xcc1f6855713ae 0x8c3d28d55030e 0x128c3be802f0b56 0x28dc3fe8b0309ce) (w 0xd4016845f0fe6 0x1e92011c0030546 0x19b40db869f0d66 0xc340ea801f06ba)) (q (w 0x155c4eb8211032a 0x1df400283ed07e2 0x28dc3fe84051606 0xa8c01a845f0fe6) (w 0x139c4cb89a90006 0x330421a83650946 0xa2200fc02d0046 0xbe00182a3006a)))) (q (q (q (w 0x11840518c750409 0x8c4cb801f005e 0x1fcc5818a370ffa 0xb425184e708be) (w 0xc15180350efa 0x1a5c02e401f88b6 0x1954495812d0902 0x98434f86d30cfa)) (q (w 0x19bc42483150636 0x247446988cf0cda 0x183a011c4050516 0x25e443b402d862a) (w 0xbe069806b0726 0x253c019c3670d51 0x7c684813e80bb 0x1fe401187fc8147))) (q (q (w 0xd400284c50146 0x7c68480030546 0x16bc62385b28047 0xc15180050592) (w 0x11401640a3803e 0x29bc19e89ad1252 0x33c016c7f90ffa 0xa2c262844302b6)) (q (w 0x34241518035000a 0x2fba022c003003e 0x10f4067802d071e 0x1142a785df0b36) (w 0xa2c2628d2b007e 0x34241518035000a 0x8c00f82b70006 0x4d44d6402d894e))))) (q (q (q (q (w 0x10a462287fd0f4a 0xa2c00480390b3e 0xc1518035000a 0x2eea022c01f1a12) (w 0x1adc07380d302de 0xa2c19e8b351252 0xc4c4838237015b 0x114695802d007e)) (q (w 0x13640018005098a 0x65400f82b71a12 0x4ec3ad40238046 0x10c440584290376) (w 0xa8c01180a30bd2 0x8e00f8d090006 0x2b5424689630da9 0x10c440189f705e6))) (q (q (w 0x1416480a30bd2 0xb600f80030546 0x33c5fc80e51099 0x342440b89a30376) (w 0xd43fa8429003e 0x1419e80030546 0x8240088066808b 0x128c5628559134a)) (q (w 0x6dc03886b480cf 0x19c2ab8cc30422 0xa8c01a80050592 0x7c68484d90006) (w 0x12346aa84e70946 0x2b544b18d2a806b 0x2c0c179848d006a 0xb24016804513ee)))) (q (q (q (w 0x342400182a3000a 0x2d3200fc023003e 0x1da2011c5bb0646 0x10f406c86af0276) (w 0x71c214845b003e 0x8a443a8928805b 0xb4002828b063a 0xcf4499402d8006)) (q (w 0xc7400285130b76 0x117c67787fd0006 0xd6016801f1002 0x21cc2f280d102f1) (w 0x7242dd833d0a7e 0x1ad4179803f17d6 0x128c273882913ee 0x33bc3fe80350fea))) (q (q (w 0xb2418e845f056e 0x2004002828b0546 0xd6001801f005a 0xcf4595887f1735) (w 0x2c0c29f80458b76 0xb440080350fe6 0xd60028003003e 0x2cd412080eb0159)) (q (w 0xc740228939067a 0x1400184c50516 0xd43fa801f1002 0x1c94619402d805a) (w 0x2fa201ac3430a92 0x158446f404584b6 0xc7437d8b6b0046 0x1400185bb01de)))))) (q (q (q (q (q (w 0x11fc0164067805a 0x7c03383b500e3 0x28e23f83b480cf 0x201a00fc02d003e) (w 0x2b6033882706f6 0x1a9c53283cb118d 0x120c242823d109e 0x1bec5b580230cd2)) (q (w 0x13142dd80ef063a 0x2b403380050006 0xe016801f00e2 0x29ea002c2f10001) (w 0xcf437c401f90ce 0x145c0b989e88047 0x319c48e402d84d2 0x1c60798aac80cf))) (q (q (w 0x2b639886ef103d 0x1722057c5c10c9d 0x146401040d9860e 0x34c08840f18a26) (w 0x14c6a040f380d6 0x31c04289bb0166 0xdc464f83288223 0x5340408aa31aa2)) (q (w 0x4fe4ff83c2826b 0x3820a1cce90001 0xc3d54161863a 0x5963d885ef0a82) (w 0x39407781f70f41 0x5c64ca800082d7 0x48e0a581230291 0x2bba0bac2990001)))) (q (q (q (w 0x10c48c85b5096e 0x5e621e85a30886 0x8ec10a8ceb0551 0x230a0bdc35506b6) (w 0x22fc0004193863a 0x34cc049891e8343 0x6ee2ca81450292 0x20dec32b0001)) (q (w 0xa8c150417d82fa 0x7561618000838f 0x20f9c83d0001 0xbb400041f78582) (w 0x80e162800083f7 0x2102c2c70001 0x35c00040dd81ba 0x88615d800081af))) (q (q (w 0x20c1c1830001 0xa54000422985d6 0x8ee14b80008463 0x2124c3250001) (w 0x6240004185830a 0x62e0c580008313 0xbca126c2a305f1 0xa8c0c642538546)) (q (w 0x9561518332831b 0x2143c32f0001 0x262c0004289915a 0xa5642080008527) (w 0x214bc96f0001 0x288c00042999472 0xa865088000853f 0x215aca670001))))) (q (q (q (q (w 0x2aec00042bb948e 0xafe53e8000857b 0x2160c9fd0001 0x287c000415d82ba) (w 0xb1615187868587 0x2163c9010001 0x28bc00042d19762 0xb5e3cd800085a7)) (q (w 0x216cc2a3174d 0x259400042db97b6 0xb7e58e800085bb 0x2a6a175ca970001) (w 0x345c00042ed8546 0xbce3c2800085e3 0x217cc9e10001 0x36c00042fd90ba))) (q (q (w 0xc066ab800081b7 0x2181c6090001 0x12bc00043059232 0xc261a08000860f) (w 0x204ec09d0001 0xa8c066430b8c76 0xa8e2128000819b 0x2021c0430001)) (q (w 0x5e4000416b82d6 0x75c4f983a48003 0x3f407b86b482f3 0x1fb2186c75903af) (w 0x2fb450243119312 0x984467432389e2 0x1a1c09643258346 0x210c3858367064f)))) (q (q (q (w 0x92a194c4050ac6 0x14541db8a5d062a 0xcf4240847b0652 0x1fcc22f8d488497) (w 0x128403381a30496 0x15042ae87f9094e 0x2312033c0bf1002 0x175425980cf0626)) (q (w 0x1fd43ff80bf1002 0x1ffc2f487f300ce 0x68e05f88010fe6 0x34c03583690621) (w 0x29444b6884b0c46 0x1204145884910ca 0x1dca125c54108f6 0xd5449585631852))) (q (q (w 0x92c33e86cb0dfe 0xc9415982690902 0xa2c202833d0a82 0x8ec12482028497) (w 0xc4615084be8493 0xd62061c3170185 0x215a047c0a9011e 0x2cb2054c32102e6)) (q (w 0x11ac3794321829e 0x17442e7848108da 0x2d5459c43258b76 0x2f92195cbf5048e) (w 0x166c15f432f82d2 0xcce14380e111e6 0xdb219bc33d1029 0x180c1c188ef128e))))))) (q (q (q (q (q (q (w 0x236219dc0730d1a 0x34419d8063116e 0xcee0398af701a6 0xc9633f884f0649) (w 0x174453283cb0a41 0x1b4c0584341863a 0xd0438e872111c6 0x18c55286550dea)) (q (w 0xcec0b4832504ba 0x2c618e85bb00e6 0x188447682b111dd 0x2bdc49e839301a2) (w 0x2c4039816f0192 0x1fe40fc8887063a 0x120431140c98b96 0x7e00f8bf082d3))) (q (q (w 0x7e62c78b591061 0xc960ce833d1205 0xb6a19dc2710565 0x10ac044434186ea) (w 0x3bc5164089885a 0x16e02d8bde8687 0xd2629581890985 0x10f21a5c7eb0e6d)) (q (w 0xd4e22183cf0112 0x183a1afc1890405 0x1db459f43699096 0x1c8c4a143718f66) (w 0xdce2dd86650cb6 0x1cac33886e915c5 0x1e844fd8b2b0e62 0x15042dd83710f4a)))) (q (q (q (w 0xdee3d980030f56 0x1ecc0fd80e10001 0x158a1c0c7b308be 0x1a1c38283bb0696) (w 0x2fdc2e787230e3e 0x17942418485067e 0x117c1b887a50cb2 0xc3d585410b76)) (q (w 0xd4c24a434b8f66 0xaa40a88a13019e 0x290c5b685930e6e 0x1cac39686e90e0a) (w 0xdec1c083730696 0xc3d587ad0a82 0x1ecc22f83710f4a 0xe844c38cfa8553))) (q (q (w 0x10ec21e8365019e 0x1cdc4c7808906fe 0x124c0a883f50826 0xc3d58cab092e) (w 0x17b422f83710f4a 0xaa43d8834b8f66 0x1e844fd86bc8553 0x10840fd816502d6)) (q (w 0xad41a58001092e 0xaa40b0831d029e 0xdc43d280030f56 0x62e587b308be) (w 0x54433d8b070e6d 0x17a41a584970f62 0xc3d58001024e 0x1ecc22f83710f4a))))) (q (q (q (q (w 0xdc43d289110ea6 0x58622f87708003 0x9a4153821d0ac9 0x12c0d341658636) (w 0x8440c482928097 0x5ae0fd829f050e 0x21a20c4c41918f1 0xc7409f421d848a)) (q (w 0xfa4636413f87be 0x1d2c0a88332848b 0x3bc19e8c7f0ece 0x17ac2f487ff1066) (w 0x17a46a5426985ae 0x2dac33880ac853f 0x1d2a056c833067a 0x1d9c3138b570312))) (q (q (w 0x2b42f5833d03fa 0x24fc41180ef06fe 0x19c3fe40ad853e 0x117c3fb85af09ee) (w 0x1fd43ff80030bd2 0x2be2033c269015a 0x2b648685dd1396 0x17a451f825305ad)) (q (w 0x19c16485750ffe 0x94e0778b1e8313 0x18a134c0cf1189 0x1fba14fc0690c06) (w 0xa9e000807700ea 0x340a09ac0df0269 0xaa62a088b110ca 0x132c26482610095)))) (q (q (q (w 0xb7616e800084c3 0xcce07380eb0bed 0x179c25e85990bb5 0x222a1a5c52709e2) (w 0x1ff413682a90cfa 0xaa619e80030fee 0xd4e0e489d10311 0xd4c0008b1b00cd)) (q (w 0xd4e2af873e80cf 0x70c3208be904d6 0x117c0fd80ad0626 0x13c43fa8073147e) (w 0x1f3c51d800112fe 0x2a72033c5e700ce 0xb2431088ef0562 0x1fd400187f70942))) (q (q (w 0x1cc57b80d101a6 0x13c40d581c9178a 0x1882158c0670fe6 0xac43e743718092) (w 0x6ac0e48bc50736 0x13c43fa80670fe6 0x11da158c0030fee 0x24f41318629184e)) (q (w 0x34c1588c4f0a46 0xc3fb87f915ee 0x13c40d58bc50fea 0x19c3f980730392) (w 0xdce2b4883e8563 0x18c4324811500d2 0x178428884ad0dc6 0xac418983150636)))))) (q (q (q (q (q (w 0x6ac2508bc500e6 0x1fdc3fc84f10fea 0x19c3f985e70006 0xdcc08a42b18392) (w 0x12b437186310c92 0x1fe403985e10a22 0xc3fb84a10bce 0xc4c18a831b02de)) (q (w 0xc8c0aa82d886e7 0x5562f380030696 0x34c03487150c51 0xc4c0aa87f506e6) (w 0x5562f381c90562 0x18c432488ef053d 0x144417a42b18d0e 0x1b8c3cb8b0d06ca))) (q (q (w 0xb143fa8bc50562 0x1fdc3fc80cf01a2 0xb162f381c90006 0xb140aa807315ed) (w 0x5544e88bc482ab 0x27440d541558392 0x19c3f981c902aa 0xb162f382d682ab)) (q (w 0x6e570801b162d 0xa2627b85e70511 0x19f40b980af0b2d 0x2cd41aa86b7121e) (w 0x155412c8335015f 0xd8404481af013e 0x9dc1768421085a 0x1df43fc8209046e)))) (q (q (q (w 0xc3fb84a1094a 0x1f3c14587f5005e 0x153c29682891476 0x179c2ec81550002) (w 0x179c5b285dc813f 0x108419e80ae82e7 0x27c00581c70b4a 0x1fe40b98209046e)) (q (w 0xc3fb84a1094a 0x1f3c14587f5005e 0x55400082891476 0x165c23d84268017) (w 0xd54073867d000e 0x2c2dc833d166a 0x6943fa84a1005e 0x19c3f980030fee))) (q (q (w 0x28ec3e782890516 0x2132003c1550002 0x193c301890f01a2 0x14bc19e82371826) (w 0x1c01783150636 0xa2c0d2801b0fea 0x179c3be87f90512 0x28ec3e780030fee)) (q (w 0xbc2003c1550002 0x192452081150212 0x2ea44b386870c62 0x2e136840500e6) (w 0x6e5ba83270e15 0x1fdc2a0800b0eb1 0x1c3fe80010006 0x9b420289768017))))) (q (q (q (q (w 0x1c3fe85410002 0x1aca017c0030fee 0x6c38183c711c6 0x1fe4017848916ea) (w 0x1c3fe85410002 0x18b200dc0030fee 0x268408a84c71792 0xbe13680731322)) (q (w 0x2e005801b03f5 0xc4c4f68c651481 0x9b400187f70966 0x1fcc00080070ffa) (w 0x1504457401b8016 0xc3fb801b0fea 0x33c00087fd04da 0x2c3f980070c7a))) (q (q (w 0x144408285e08037 0x1c31e845f0036 0x6e00587f30bd2 0x2c3f981fb147d) (w 0x674154400b8036 0x1fdc000800b0f9e 0xb7a005c0070006 0x179200dc00b000a)) (q (w 0x1fe412540678e4a 0x1c3fe80030fee 0x1bc325409f8036 0x110418c83650e7e) (w 0x3940eb840501be 0x6b41a388ab1522 0x241c04f87cf05de 0x1c3fe877d0eb2)))) (q (q (q (w 0xbbc51f409f8016 0x1fcc0d187cf015f 0x1c3fe800b013e 0x27e00d80030fee) (w 0x130a082c533059d 0xdd40c3862d15ca 0x245c07281d7021e 0x29fa084c4f50efa)) (q (w 0x245c08481d7019e 0x92c3e784050efa 0x15043ac801b0ff2 0x1c3fe80030fee) (w 0x13d4082800b09ea 0xd32082c00b013e 0x2b6c2dc867d1012 0x144428a85df025a))) (q (q (w 0x150401684a10652 0x1ff43fc81050fea 0x27c00187f7000e 0x2bc3f9409f8036) (w 0x27c0d187cf0016 0x1ff400187f70036 0x10245bf4007800e 0x6e0fa80008017)) (q (w 0x298204fc1850001 0x163c47e40af8f72 0x4161aa8b350cfe 0x2ba2084cc970001) (w 0x202c402874104de 0x5562fc82ac825b 0x5ce0b788d717d1 0x19520c2c1f10001))))))))) (q (q (q (q (q (q (q (q (w 0xd541ad833904c6 0x2fc20d1c25d1852 0x21943d78943043a 0x1c0437f884f1162) (w 0x21ac2b1846d08d6 0x10142dd85130942 0xc3fb41a58a82 0x7c61c4802a838f)) (q (w 0x27220fac2df0ed1 0x38409b421d8bda 0x7d40fd8766846f 0x9662f588a083eb) (w 0x2ed43c480030fdd 0x97635a835d0002 0x9be69588fb0fdd 0x19741ae83510ea1))) (q (q (w 0x28ec3ba426f84de 0xa262ba81890f32 0x156c12e84f70afd 0x81c69580030bda) (w 0x1b1c3f7826f06ba 0x9761e983cf075a 0x30dc0b181c30d35 0x344436482f90002)) (q (w 0x1e6400185ed08be 0x1abc356836504ba 0x9bc35a836f0512 0x9761bb8d2b06ba) (w 0x34ac0b0c5ed02c1 0x9761ae879904ba 0x1418e82690879 0x344427b86c712ea)))) (q (q (q (w 0x9a6214845b1a56 0xabc1478cad1595 0x82c0b1815510f6 0x1b8c324866511de) (w 0x40d5879702de 0x1b541b286a504d2 0x1b2422d86ad04ba 0x1ad43cc84290006)) (q (w 0x1904022415586ba 0x156c38d80730b0a 0xeb418982210002 0x153c21e89cb09ee) (w 0x2bac5d083770cba 0x34ac0aa879d0bce 0x10a4356820706ca 0xd743cc845b0006))) (q (q (w 0x11fc36a40458d6a 0x1140b1c25d02ab 0x81e001820c808b 0x2d2410381630d69) (w 0x11427883631556 0x1163f78d2b06ba 0x56e022815b0fdd 0x11427185750d69)) (q (w 0x24ba0b1c6af02b6 0x34ac3cc85e709ee 0x1b52103c1630d5e 0x28ec363847f0312) (w 0x58c10386b50f32 0x1abc02284e31a56 0x169c1f282cc82c7 0x552103c4a1080e))))) (q (q (q (q (w 0x11439a843b08be 0xebc1dc83b306c2 0x41c3f7420d82c6 0x58c1b0820d0d6a) (w 0x117c4ef4107808a 0x75e08081d682c7 0x284a106c3ad14d9 0xbf416b425d82a2)) (q (w 0x57e0af830a84d3 0x2c92038c00d00e1 0xc5a8426f8a9a 0xab626c83008513) (w 0x13a166c5010de5 0x2640a3404f829a 0x51e2dd8a848133 0x209cc26b0271))) (q (q (w 0x9ec00042cf89ee 0x9f613e800084f7 0x20bfc17f0001 0x13d4000417d82fa) (w 0xbb6279800085b3 0x217ac4e90001 0xbbc00042fd89da 0xa06140800085df)) (q (w 0x213bc2770001 0x1d4000407780ee 0x60e0c1800080eb 0x2114c2290001) (w 0x6bc00041ad835a 0x6c60d88000835f 0x20dbc1b70001 0x60400041b5836a)))) (q (q (q (w 0x61e0c380008303 0x20eec1dd0001 0x1400041b38366 0x7b60f68000800b) (w 0x20f5c1eb0001 0x7240e0400183de 0x7160e481c48383 0x6320c7c1c9031d)) (q (w 0x72403d418d8392 0x7be0e482f680f7 0x13ea17bc1c909f9 0x72427c43018392) (w 0x1e60e480788617 0x12fa0e4c1c90499 0x8b40c6424d813e 0x137a116c4bb097e))) (q (q (w 0x7742d84319836a 0xc8e3f78d2b059e 0x1ad419185ed02a9 0x1fbc16781dd12ea) (w 0x183415741559a56 0x173c2c7861483bb 0x7740b384c10a22 0xbb412641dd909e)) (q (w 0x23942df8b308647 0x1ae45008a4b184e 0xdfc57384a10d36 0x1cc0e1817304c6) (w 0x16bc27882cf0d5a 0x17b457686c90842 0x1ad469586a50006 0x33c083831d02b6)))))) (q (q (q (q (q (w 0x5ce3f780450886 0x1fba193c2671335 0x1ad20b9c17308be 0x5cc36a815b08fe) (w 0xb3c00285b682b7 0x1b5422f85ed176a 0x1b240ad8d2b08fe 0x7140aa41738006)) (q (w 0x36417082090526 0xee42d28abf0b92 0x8c40fd868906c2 0x172c1b181730d8e) (w 0x56c3f78003020e 0x1140708bae81b3 0x56c3f780d90d6a 0x3660708204808b))) (q (q (w 0x28c2083c42d0881 0x2040aac28102a6 0x6d417e800082b7 0x34ac06f812e82e7) (w 0x73405e8093082a 0xbb42c140b38166 0x8162a5886c839b 0xca613e82770421)) (q (w 0x1d2a1a5c4291a4d 0x18bc67d834d810e 0x33c18e82af0cc6 0x1d2c62b89cc855f) (w 0xd8607289c686bb 0x130c324816713dd 0x15741ae83010d46 0xdbc67b43018e96)))) (q (q (q (w 0x9c09e4363882a 0x28744db81d9033e 0x1cc1bf86bb11ea 0x27b44114027986e) (w 0x238c013413d9066 0x9c381813c804f 0x1444294883304da 0x1ffc41184a706c6)) (q (w 0x4f622f836f1672 0xdfc18085110015 0x7663a587ff1046 0x41c022803f0121) (w 0x194c070808b0c2e 0x96441b8267063a 0xd6418982fb0486 0xf84135882b061e))) (q (q (w 0xf6403f80a70156 0x76441984130a52 0x9c34086190e06 0x1cc09e874b04d6) (w 0x2ce43ff8823094e 0x20da045c45f06de 0x59c04f888d055e 0xae42618599173e)) (q (w 0x104c29482ed07b2 0x117c1b783b1075a 0x2dcc1dd40918116 0x1d9a053c74b06ba) (w 0x394343861d011e 0xd7413889bf0d46 0x123c62d874b18ae 0x32c41a6408f87ea))))) (q (q (q (q (w 0x120c35480e916c6 0x2ae1de882b090a 0x271c34c808706b9 0x23c1ec85410156) (w 0x208c1bf80911066 0x117c1b78b390ffe 0x150c361408f8762 0xc4c23282648157)) (q (w 0x38422085a30406 0x41e2de8a65013e 0x1d9c3ee80e50df9 0x238c5898ab506ba) (w 0x41c38b871d108a 0x1ffc1bf87990846 0xdb2083c45f1672 0x19d45b181151932))) (q (q (w 0x1c1450e80ab0d52 0x1c7c318884511c6 0xdfc39187170e3a 0x1a441fc8020827b) (w 0x1945b186070d52 0xc4c11b402180d6 0x11c40ecc2651822 0x54c01083a507f2)) (q (w 0x86415848706ba 0x1d2c238815303b1 0x20ac243800b0156 0x238c50e80208017) (w 0x2c37f8703108a 0x20ac2538107027a 0x20dc59c87ff06fe 0x14c40ac853508be)))) (q (q (q (w 0x208c1de808f0a22 0x117c04888330116 0x3124173400b86de 0x9c432f40218366) (w 0x14c02b80b70e96 0x128c1d68319134a 0x33202bc2f51066 0xc741a18767019e)) (q (w 0x2e744d5408b906e 0x20dc04587dd00ae 0x144429881590a6a 0xbd415c8591049a) (w 0x2ce425187ff075a 0x117c00583b1041a 0x33444db405786de 0x227c47a87dd03ba))) (q (q (w 0x19fc34080e501de 0x20dc18e8a410c22 0x1cc25181c9127e 0xc4c06c408b84da) (w 0x3bc29188c102ce 0x22c06d87dd03de 0x1ffc02b807304da 0x834419836f1672)) (q (w 0x2e22f83b10016 0x13605e804d0171 0x26a202bc3050881 0x22e17a84a3030e) (w 0x146a047c3751275 0x2bfc02240919586 0x10fc14b40ab9922 0x93c0e240b781ba))))))) (q (q (q (q (q (q (w 0xa7407d8d4305c6 0x3660d682108173 0x41e00180bf1009 0x46408d8cbf0089) (w 0x27b209ec1450292 0x146a0acc5410ef6 0x7162a088b1105a 0xeaa0ecc09f058d)) (q (w 0x2fdc28c820b02da 0x2b2c600820e82db 0x1b7c15241dd84c6 0x2b3461581f28417) (w 0x7ce3c0818302fa 0x7ce0f982870525 0x1d6a107c2cf1715 0x112c60f41f383e6))) (q (q (w 0xf3432c87770caa 0x1bac35f86ff0e5a 0x74c01686ed1162 0xb6242854106fe) (w 0x200c0c382d90de1 0x201c00e80df005a 0x83c4058003100a 0x9442c341f383e6)) (q (w 0x1bfc5b68741029a 0x15043ad8acd038a 0xa20e2c37f0f02 0x9ec042802980ea) (w 0x53428786fd008a 0x1d6c48a8acd0e82 0xdfc0f981c5019e 0x20143c0820f1016)))) (q (q (q (w 0x153443c41c58006 0xbbc0e241f3867e 0x83e1f38c7c838b 0x144108817d0035) (w 0x55c551401b835e 0xbf40d88c58846f 0xee01d818c8363 0x11200dc01b03d9)) (q (w 0x3e00c8015001e 0x8d200ac42f07ad 0x660c0808504f6 0x63629981810979) (w 0x7ae0d9807503d5 0xc0a121c60319c1 0x93e11481b30206 0xeaa128cd0d0755))) (q (q (w 0x294412142599852 0x54c0a787328487 0x99604b800e84c7 0x106a00cc5330031) (w 0x2f41f5823507a2 0x9ec05e4235810a 0x2dba05ec14d010a 0x28cc101429d87a6)) (q (w 0x6f41af42a581ba 0xabe11d895a837b 0xccc08586351621 0x3fc1c5410b955e) (w 0xae6037860a81ff 0xb1e03a80771a55 0x3c02280870051 0xbb40004135826a))))) (q (q (q (q (w 0x53409a42fb813e 0x340098044826b 0x4443f4400d802e 0x2ea009c4d1029a) (w 0x5e0a68b7d04ca 0x2df400b8411001d 0x78466e40bb8502 0x5340808411012e)) (q (w 0x68c1d54097801a 0x362088c47b07fa 0xb8c17382130536 0x1a1c332821481b3) (w 0x2ee0a680ba8347 0x1a140bd41e180c2 0x5ee314862f113e 0x33ec08a81e10e95))) (q (q (w 0x3d442a804083c3 0xd543f3828f0d02 0x16640c640419252 0x206429385df078a) (w 0x10207ac00d120e 0x1063b084810c4a 0x294461782b90af9 0x251436983590c0a)) (q (w 0x1b8434386710cca 0x6361458a9f0dc6 0x85662b878f0c95 0x15540e68411191e) (w 0x9dc3b38a450e6a 0x2064176852701ea 0xef41e383cb031a 0x120423d8a5d08ea)))) (q (q (q (w 0x10a441585cb1046 0x297207ac33d0aba 0xe2410a418d8902 0x73652287351592) (w 0xf1c1fe82158ece 0x3d423d818d077a 0x3d6214882b0b96 0x4d2132c82b0319)) (q (w 0x25e2878281012e 0x1b446a882071031 0x1a7c06f86db1162 0x45c022869b0d32) (w 0x25c39a874b01fe 0x20ac2e58a450a1e 0x149207fc7670852 0x8544114135847a))) (q (q (w 0xef41e383fd01fe 0x3d43ee847b04ca 0x1d9a07ac4290b96 0xcec12d874b0026) (w 0x3441185410566 0xde447189688027 0xf2c2b187e90e06 0x15043ee8767031a)) (q (w 0x10a441588230496 0xc4c2b740ff880a 0x31fc59a808b0e96 0xe2422b80e51506) (w 0x29145a0802b0a0a 0xcf40c683bd0ece 0x10a441585cb0516 0x3d441984870bea)))))) (q (q (q (q (q (w 0x7c60f887e88057 0x20ac2e583bd0319 0x1f743b38a4503e2 0x10a42e580ff0056) (w 0xae23d80f51066 0xaa07ac00d167d 0x353a015c00d167e 0x2314011848101a6)) (q (w 0x11c266418d863a 0x22c442a894f0942 0x19f434086a9059a 0x24cc10980d301a2) (w 0x30ac0208b9b0902 0x6342dd831d066a 0xfc1ca41f1801a 0x1aa4288894f041e))) (q (q (w 0x120449980d301a2 0x6342dd831d0082 0x1a1c1338168840f 0x2a8c1b283a10d46) (w 0x101c1038339067e 0x534194874b18ae 0x52c0a481230236 0x115c1bc80c703e2)) (q (w 0x208c0c687dd0202 0x1574214882b088a 0x1632063c00d0ece 0xc74462802301a6) (w 0x52e47586808247 0x5fc0b980311545 0x9f45a0804501be 0x6d42878101195e)))) (q (q (q (w 0x31c17e81230fba 0x343b384291056 0x11b424385f10063 0x31e015883708d6) (w 0xe24022834b0e69 0x33f43f48b4104ea 0x6d4080850f0852 0x5a617a84bc8203)) (q (w 0x144c40c84a30302 0xcd461589330a22 0x942080c00d0202 0x4c28583390902) (w 0x48c3ee81011046 0xc7441587670b76 0x11ac06388330852 0x4e015883708da))) (q (q (w 0xbbc015c2d90b61 0x4e07a8012818f 0x3419a80d91011 0x2cbc068816c81b3) (w 0x4542b585470092 0x2154382896b136e 0x1a0c44f88e311ea 0x1844520867f0d02)) (q (w 0x1cc18e826d080a 0x217c10687348203 0x18ac6a8881882db 0x188401f8047008a) (w 0x24f408a80cf01a2 0x111447a885500d2 0x2b6c031404780e6 0x1f7428780470d02))))) (q (q (q (q (w 0x3d441581230ece 0x1a8a034c01308da 0x2a8c1b286b30f1a 0x20cc282826d080a) (w 0xf1c0e6417380e6 0x12242408a5d077a 0x1d9c5a0817308f6 0x10a441580131046)) (q (w 0x1e20b9c069106e 0x155400b83f300a6 0x354413c80a10822 0x345228587046e) (w 0x5bc52987dc802f 0xd940ff881909a2 0x345518587002e 0x45406781390e96))) (q (q (w 0xf1c35986a30c62 0x120407f8a5d1066 0x1cc3b3847b0912 0x1a441b882b0026) (w 0x4e07a8173098a 0x16645a4803b0975 0x179c278852715c2 0x21246898090802f)) (q (w 0xcc400c403b867a 0x11401b82348033 0x4cc0148119058e 0xcc40ff814d0b0e) (w 0xa6006808504f6 0xde44e899f061d 0x4600180110171 0x1a62078415001d)))) (q (q (q (w 0xcac2f5812b0ff5 0x4ec3b340919612 0x10a412382b7008a 0x4c07a880d08b2) (w 0x2e63e287668143 0xec19e867d19c1 0x28441180b90fba 0x2441d488330d26)) (q (w 0x203422c882b0b96 0x1cd201dc0f50026 0xd44209840d002a 0x203422c84c50ece) (w 0x3e200ac0f50026 0x5441187670072 0x4c40684590852 0x11200ac00d01ea))) (q (q (w 0x206441482b7167a 0x1d2c138865f0a26 0x5441985ef0e1e 0x4c40684590852) (w 0x4e07a803b106e 0x27c200ac54100cd 0x31201cc79700e6 0x5e201dc37d0706)) (q (w 0x264a033c6450d3e 0x2863a58c57080e 0x1ac3018c0119c1 0x68c08a834f01ce) (w 0x18c434384051076 0x90a05cc92b0dae 0x34c19e8b4d01d6 0x24ac36b86870ce2)))))))) (q (q (q (q (q (q (w 0x20ac40688330172 0xa426840b98026 0x1c9c41b4029801a 0x1b3442787670052) (w 0x4c40688331256 0xa6009880d0142 0x19408980490321 0xa406980d11136)) (q (w 0x1b5c34386310fba 0x20ac40688331256 0x962014c0b90026 0x122c240823907fa) (w 0x247423d83551116 0x18c442486850dae 0x12619e86270c5e 0x73c36983fd0915))) (q (q (w 0x2cd41aa890f0d0a 0x339c2c34065867a 0x12043a5847b07fa 0x3441581df0916) (w 0x2a3407583688173 0x21944458b4d123a 0x1b5c36586870ce2 0x19418d83150172)) (q (w 0x78406780d301a2 0x1240c98837148a 0xa2c41580130ece 0x1b5c09f848a818b) (w 0x18bc318884f0d0a 0x31440640e78c52 0x25e5228096818b 0x68c23d84811a7d)))) (q (q (q (w 0x1c8c47b833f0672 0xc7446385bb11aa 0x2843b38097106e 0xe82050c82b0026) (w 0x18c44718b5706e2 0x77c20386d70d9e 0x111404b874b18ae 0xc204bcab10fba)) (q (w 0x16ec47b847b07fa 0x25c41b85f1063a 0x33c06980d10ece 0x1f7440680130142) (w 0x442014c029018a 0x1b5c018c48b07ee 0x45431786310d0a 0x2034415801300e6))) (q (q (w 0x1b4c05c40978052 0xa7c18d83150d0a 0xa2c0248065133a 0x1b3c01840499056) (w 0x1f7428780470d02 0xc641580130092 0x1c8c1fb86870221 0xc742dd88c711ee)) (q (w 0x20ac0098031106e 0x33c06980d10ece 0xa6014880d012e 0x892018c00d0421) (w 0x343894047801a 0x19600682c08093 0x255a04bc00d1855 0x3429740a1801a))))) (q (q (q (q (w 0x3160068a028173 0x88a07cc00d0df9 0x340b540ff801a 0x466006813c8223) (w 0x6a055c00d0155 0x2cf4282400d801a 0xa421484591612 0x24604880288037)) (q (w 0x1d9c3e281930fb9 0x24441b80290026 0x14fc03340138036 0xa616c85ae8037) (w 0x23a009c0f50025 0xbbc084406781be 0x309c322862a811f 0x26b41b582170c5a))) (q (q (w 0xe457b8ab9022a 0xf7201cc07302de 0x2b146a9855904ae 0x15ea048c2451356) (w 0x4ce1bf85411162 0xf2c1e0869d12d1 0xf1c1e088428273 0x1214362846e8277)) (q (w 0x11fc1bf813908ca 0x4f62a087ff1056 0x208a09dc3cb0275 0x1ffc41b893f027a) (w 0x1194238413d8026 0x150423f837f0272 0x4c3ff882b1046 0x14fc1bc82888273)))) (q (q (q (w 0x24417a8563073e 0x316c04484690b32 0x1acc3a587dd1896 0x238c38283bb16d6) (w 0x53c68086870ce2 0x2994391871d0e3e 0xef41e583c70782 0x119423f880d08e2)) (q (w 0x17bc2dd88331056 0x1ffc18e87670b96 0x20cc09e81390026 0x4e600987ff090a) (w 0x14141ba81870079 0x143c16380fd1886 0x4f400c80f8827b 0x944583874b0033))) (q (q (w 0x94c3ee85410cb2 0x208c41984850ece 0x4c3ff8837127e 0x641ae413d9056) (w 0xdfc09e872b11c6 0x20cc3b382530fba 0x1ffc41b893f1046 0xd8431f413d8026)) (q (w 0x27b4109832f01f2 0x9c3a5870302b2 0x1504039826d1962 0x94c3ee848506fe) (w 0x20dc49f88230ece 0x20cc09e80130ffe 0x303c5ff413d9032 0x1bb445889450dfe)))))) (q (q (q (w 0x643ee413f87fe 0x35343a5876704a6 0x1ffc419893f1046 0x9c38140198026) (w 0x640b5c26d16ea 0x150440c813d07fe 0x20cc41b893f1046 0xb200cc0130ffe)) (q (w 0xdfc00c8a491a4a 0x24fc41185411056 0x20cc00987ff106e 0x6600987ff0906) (w 0x121441586730281 0x20cc46387230d0e 0xb600987ff063a 0x96c10d807f0165))) (q (q (w 0x24417a8a0b1032 0xb1c03482750b32 0x172c2f7850f0932 0x5443388b6b0fba) (w 0x1c84369892b101a 0x1c8c34383bb0e96 0x1ffc18e8767118e 0x20cc1ff85190026)) (w 0xb428c83ff0e8e 0x231c38f87051066 0x4c3ff8483063a 0x5b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8560081975006121230376),(1,2040039),(2,136901613223976),(3,139104932773974),(5,125909182652621),(6,574460400068223070638363279400),(7,14631420108),(8,9187446923794593243177),(9,1761333),(10,4501514520123564228670),(11,76473745654667418477699113),(12,136355548987445),(13,1052318857197084243358136999944),(15,4612194981816908103740),(16,74960411407617964272287784),(17,68723168157718),(19,15532622435806481874985),(20,1153058409174204456),(21,1153058409173942312),(22,9150666051472488890421),(23,508963389251592212),(24,12483674284),(25,14610298743469843791941),(26,4501514520122020519983),(27,32988100460561),(28,3911173669916938412052),(29,32040334654432609967710229),(30,7231862348606625349765),(32,1967616586755992705642262195249172),(33,118759604920372),(34,9798992004),(35,12685000756),(36,8006774240481301897350),(37,262464748901864310168371920935),(38,7674638256168252833927),(39,846764150851944561),(42,113260906021007),(43,882806693041438772),(44,118761014329477),(45,896320791733747847),(46,262473817026211139638289022980),(49,1819630178432098345),(50,101167016558644),(51,125908578656389),(52,123709689569425),(54,34087612104721),(56,72845455315073572302602373),(58,79723788034088),(59,79723788017704),(60,75325540171817),(61,9664798761),(62,309519165296514429026660851734),(65,8783075672046170921988592499073044),(68,14161658060),(69,127008962027560),(71,1121522215793647656),(75,105015642783903),(76,557135586046667267725002342535),(78,103365100068916),(79,125905154768936),(80,6752292051881597067414),(81,138555176222807),(82,29059162171),(83,1116971880008958012),(84,4612194981816908029997),(85,65289927187904619238015108),(86,1153060608130351292),(87,11474338738489728098345),(88,309518863655467947711808315433),(90,62870046294216368882516103),(91,1121514516997251124),(92,140754468872366),(93,8892312515667676954664),(94,7674624744819614875688),(95,563012082740944949),(96,155037179535383),(97,1842040974185308206),(98,9334836222200934293652),(99,1153058409173934120),(100,529876119546489910897152532521),(101,6247675436386975157466415852011540),(102,76170628445261364320108597),(107,10000425012),(108,122108297007137874055258152),(109,127008962437172),(110,10000310324),(112,1220660),(113,1589839395522650204),(115,1265580221278158901),(120,99143871261571439259156550),(121,153935184838661),(122,2040023),(124,824253300480327825),(127,12819341489),(128,37783101304552712923684905),(130,4612172441276031361046),(131,75263896975367770275766325),(132,1121522215793655848),(133,732890728431811546300861833237),(134,1040449725517127830),(136,76473745600600584188248116),(139,180326417072145),(140,7010537455117139099780),(144,34088887156744),(145,4612163453319303847989),(146,153937466695687),(147,138555177050236),(148,72845455333103915744092305),(150,594280740356400289279742648328),(151,594274392832034776989878616197),(153,124828380101257046273089623),(154,33854018585804027250221100),(156,136355548733493),(157,4169459612149284053069),(159,13245271212161403379789),(161,15101255732),(163,1720550987905073199),(165,176476985540616),(170,8892344033168151609384),(171,125908712800453),(172,7464233777429512374122667804327980),(173,8892344033167883149352),(174,1121500773101920308),(175,972868239154528308),(176,136905372770529),(177,136904298946756),(178,111232539107862523746336813),(180,8707903660214080274472),(181,34156213151735233326481449),(182,9150670555079096615127),(184,1121500773102043188),(186,12013690932),(187,10773132750418941878293),(189,695754341933368757990560538644),(190,95118829191208),(193,90718635196456),(194,8560118003803140194344),(196,1139536065151549495),(197,125905155432500),(199,1026915284114505769),(201,68725651202101),(203,123709555318929),(204,13208377720165357707305),(205,77380587629359780612210837),(208,1121499673590276148),(210,37783101304556012197126197),(211,262460819745340580137078677510),(212,972839645945864209),(213,1026874047126208553),(214,100617059360808),(215,96218475716648),(216,1085494518957334568),(217,100616522227752),(219,127004801294376),(221,594279228904185066585985302673),(222,1031422182813761588),(224,819750800901324841),(225,15385557390522642243625),(226,76473745578080930944966696),(227,136903559790678),(228,136351857418281),(229,115154353777909426801123369),(231,217710416633932),(232,77380403125888047004614815),(233,1612350795918647383),(234,828760198978109492),(235,824246153117728854),(236,8449437548705657290792),(237,15975119085003753037832),(238,122112945239815046927032358),(241,69520245214845787398389897),(242,563012082741321798),(243,131955757547617),(244,1616860993286889573),(245,55617340003327623834951720),(246,8560118009300832780328),(247,136351858475049),(249,210015110357039),(250,100615918157876),(251,846777896961998900),(252,554003234218762278),(253,136901614297140),(254,15237402456538739040278),(256,139104932896993),(257,846774597487591476),(258,1612345298226110534),(261,1607853794032132156),(270,136905372737720),(272,103916265185332),(276,101717106917416),(278,70126147164355527891656745),(280,12282388532),(281,138554371768461),(285,12550823988),(287,34155733464309730325635080),(292,102815344263220),(294,8560320698773867495464),(295,968374534258720808),(296,34156065519223753127968817),(297,62129319895095),(298,1135011022429847605),(302,1013428677306998929),(304,487303127007551872439725129523111605403688),(305,15100813328),(307,175930249420817),(308,1139547611030388788),(311,549495786166476847),(314,16779010207),(315,132503030849576),(320,132503030603816),(321,1860043276791988246),(322,4612194981816908087344),(323,16980090932),(326,77380587588826834210062496),(329,1121499673590530100),(330,6789226065278165745716),(331,1121496923536261172),(332,828762946817654836),(334,1135039063399112893),(335,96724396223262311636418566),(336,1022418281489924148),(337,1085494519158644788),(338,846774597219033140),(339,1116972981668618280),(340,75264487671983649658839078),(341,47832312872979),(342,72544109497576520995094580),(343,1017933926738911284),(344,130870131146927136015941650),(346,14497234996),(347,1769619),(349,118208171499572),(350,14430011444),(351,1026936176379166772),(353,1031425481684066356),(354,139104932995124),(355,1080944184649654312),(357,140754200305824),(359,136905372803112),(360,136901479923764),(361,1139543212245655604),(363,17181941812),(364,136904835899432),(365,115461875343412),(366,1031427681042202664),(367,16980049972),(373,9335097462319832473652),(374,132506789388328),(375,136901614297128),(376,10331005444224769753096),(377,1044961019980455988),(378,128108608659496),(379,1117024664621449257),(380,1153058408301518900),(381,72846230033291969760231464),(382,132506789404712),(383,1878034033922203674),(386,950360687451996212),(387,1121523865061089332),(388,70126147123818736689381428),(389,1080992019110461481),(390,963870935705747542),(391,175925887311889),(392,70126147029240944149037108),(400,1153054010859167903),(401,8892362092100639424552),(402,549499634591391785),(403,14906410432164667031569),(406,14497120435),(411,508963389520142377),(416,125908175331380),(420,8892375604548789968948),(425,77380144799408472961237008),(427,136905372795105),(438,12102523333613012975620),(443,125358017388676),(450,1860047126156468231),(456,126458200178887),(457,153935184723973),(459,71939572733229025648033926),(469,1837526928123871308),(474,138555176222816),(477,175929444237329),(497,1711436586065436741),(517,277330608876325199904686833680),(568,3911142140323983638604),(600,13134644792563807584292),(617,7139717697535322627802981325979692),(618,14020966716627682312237),(619,123157516836918),(644,563012082740944937),(646,16711868439),(647,12282224787),(654,1603350193599430733),(657,216195324518252552),(669,1135039063399170220),(679,130307430326404),(691,15680241429891399680048),(700,16980336799),(718,54500498012690629842802972243997556740),(768,1751958533056086060),(769,222652312633348),(777,9445872513891552591920),(781,1603336996103946245),(785,32039854985043497118449708),(791,3514649),(792,3547417),(793,3350811),(795,855785096552194183),(798,1139547611030364308),(805,43985028694024),(806,1751958535203831884),(808,1806001730732277836),(809,1819512527466643500),(810,1842030525603495980),(812,25636487227),(814,125358352932996),(818,3547445),(819,4169401036213244305413),(821,1008906931979452512),(824,3547447),(825,1824016129241759820),(826,3252549),(835,3547457),(847,3481929),(848,986391683225870484),(852,1783483732595425356),(858,963850593599782998),(873,3514721),(877,3416421),(884,3449191),(891,1896106156053831718),(898,3481969),(902,8854941615169538023465),(922,136354073264332),(926,563012082606710825),(953,224307687694414),(955,224855966539780),(1009,1657386792661942317),(1010,126458870415447),(1012,968389381894627487),(1015,136349240836228),(1016,436899746759081992),(1028,222108462866476),(1044,15369699461),(1060,3383607),(1063,3416445),(1066,3449113),(1071,1085494519158989007),(1074,3383679),(1079,1031444175932506318),(1084,210015110414398),(1086,37782842978067640652111918),(1089,4612194981816908087334),(1093,21475287088),(1095,34156213174254881468891177),(1106,140754200223928),(1112,3383655),(1113,3948067158065498464297),(1116,563012082741002288),(1123,208915598639164),(1124,3121463),(1126,170427993702438),(1128,27649359932),(1130,68725651259452),(1137,3449161),(1139,436899746759098376),(1145,76473782543651417588236436),(1146,3449129),(1147,4612235510914415722556),(1151,1463728159052120140),(1165,1711436585461653596),(1177,563017030878871612),(1179,15101255830),(1189,180325276237865),(1190,18791718920),(1191,218254266122244),(1196,14362591329),(1199,18791718932),(1210,136904768676024),(1215,139104932921569),(1228,279253416017051656),(1236,1044961022799282309),(1237,8781695141208057888974),(1240,14698610836),(1241,1711436586065633325),(1242,103364831731859),(1246,15385147558008749203476),(1247,43985162911752),(1250,1117010917370028164),(1251,15237506057473788264470),(1252,140754200305848),(1255,72845455265533977341075592),(1257,16845930644),(1265,508966136084504593),(1266,4612194981816907989030),(1279,208915598630972),(1283,1080981565830127687),(1292,1612349146651090982),(1293,8486511133005321789481),(1294,188023401275411),(1300,1612349146651205670),(1306,1612345298226176038),(1311,139104932864184),(1312,175929444237353),(1313,1612350795918622807),(1314,139102919516319),(1317,180326685523973),(1320,170428463505427),(1324,193522435891277),(1325,463901001410486280),(1326,4575269962973801201740),(1339,15385147569556507369540),(1341,1711436585461653564),(1347,153945722355720),(1354,1396146124343336982),(1356,1612350795918532659),(1362,21475860539),(1364,234199826416320516),(1369,1333121018260430853),(1382,8264965591174996852832),(1385,21543182344),(1387,923341288442593425),(1389,222658218958924),(1391,72845455265533977341075596),(1392,1153060609606951141),(1395,31133566489221897969254408),(1400,14698446996),(1406,68010047279112320812572822),(1413,4169428079254102523912),(1420,170427993702422),(1424,123709555343505),(1425,7637807826662960914582),(1428,16644751457),(1429,210014909087799),(1440,1040449725516734599),(1441,1121528813937500376),(1444,9335137996365948010660),(1451,18790662161),(1454,14496727187),(1457,26642366473),(1460,123709555343519),(1461,170430141227061),(1463,1135039063399170237),(1467,8302021208908934291598),(1468,4612163447821745758254),(1470,8892253978219376681096),(1490,140754200363233),(1492,508967237542461481),(1498,56630687752233),(1511,4169450606049742061616),(1524,10920927384338698674184),(1525,1071984270166999175),(1528,1720443784716410942),(1529,4612194981816908103728),(1535,1477237308465479748),(1550,1860048775423909950),(1560,1035951066040688711),(1563,1477237308465381417),(1569,1116993323573371012),(1573,1153045213557809297),(1579,16644177929),(1580,8892375605650314879142),(1581,1117016417277452433),(1582,8523251546600273862791),(1584,224853684822022),(1589,1026939476390805701),(1599,62126567899153),(1603,1044962114592628775),(1609,13208332681419566661655),(1613,8523220018653901873302),(1615,986376289995882636),(1617,563012082741321815),(1633,8855482117502895767718),(1638,77380587593332631518183569),(1641,9445818463007429484711),(1649,123315045764145496264917068),(1656,4612194980714644955184),(1658,3911146634575614427180),(1660,1819630178432057388),(1661,18790645777),(1664,140752589553823),(1671,4612194981814290841641),(1680,224307687694423),(1687,125908578574484),(1688,2924897),(1690,4021867642411983519822),(1698,4888652519338559649412119413268620),(1702,62129319895057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x164c0e48165034d 0x4cc32c83851432 0xb441185411486 0x22c433288331056) (w 0x21940a3871f0e0a 0x2dac3ee86870e2e 0x4e446387230ce2 0x4c3ff8019063a)) (q (w 0x2e0058d2e8033 0xb6046853507b1 0x148a03fc4a302d1 0x2ec62b408d81ca) (w 0x2ca4406409180c2 0xc840e840b38026 0x6405985eb0af2 0x8a09cc8370ece))) (q (q (w 0x1ffc3ee802381de 0x195209ec1390026 0x5061ad87730432 0x231c2e781f3154a) (w 0x18bc42788650d0a 0x5962dd86290c4e 0x1a842e3822f04a9 0x2c8a0b4c275193e)) (q (w 0x1dcc4994173868e 0x284109880911aa 0xef40b4873502e6 0x3b43bb86030756) (w 0xe4c06780d101ca 0x172c41581150226 0x4f4059814f063a 0x121424181390b76)))) (q (q (q (w 0x5020bcc0130ffe 0x231c2e78aa5028e 0x18bc42788650d0a 0x12140bc86290c4e) (w 0x4c3ff882b0b76 0x28209cc139063a 0x106405e89cf1886 0x4e40308c5702b6)) (q (w 0x2cc0a78019027a 0x34d42e740198ece 0x4e2050c5bb118e 0x663b3801900e6) (w 0x1f42059c31d02f5 0x120c050413984a6 0x4f6013871d090a 0x1f92003c0071001))) (q (q (w 0x71409c41418006 0x64003814108fe 0x6400380a30026 0x11fc00341398026) (w 0x5e600c801302b7 0x3cc5f4867506d9 0x189c31f86990d52 0x2c2c4e3848307fe)) (q (w 0x1cc1bf8541090a 0x9b40018805100e 0x3ce00c8013000e 0x18fc37f8be902b1) (w 0x24c0a48335183a 0x3e41098331009e 0x12140968483029a 0xc039880504da))))) (q (q (q (q (w 0x3bc3e8875b076a 0x1c0bc80f301ca 0x3ce09c80190026 0x4c003847f1015) (w 0xa32079c01901e6 0x17a401480ad0256 0x66a014c63d08be 0x25fc185845f0bd2)) (q (w 0x49c014863d0006 0x23fa014c01901e6 0x2ffc2b180f107c6 0x120c1bf85410b76) (w 0x1bfc34c8717090a 0x1f3c06387f481e3 0x172c05f81a50be6 0xc3fb87f90052))) (q (q (w 0x112063c0130032 0x11fc06340f381fa 0x4cc38b80a0818f 0x1f441778483090a) (w 0x201c014831d020e 0x31c40280130fe6 0x79a063c0190006 0x31c07cc80b0026)) (q (w 0x76c39189fe818f 0xc74136802f0202 0x1fdc3fc802900e6 0x40600980190006) (w 0xa4039831d047d 0x4f2080c0c70202 0x201c18e826d0e7a 0x4c3f98003100a)))) (q (q (q (w 0x6401480c70202 0x2fc3fb40c781f2 0xa400c80030026 0x2dac46480a081f3) (w 0xc40e8483090a 0x3e405f831d090e 0x2fe0148019018e 0x220c19f83390095)) (q (w 0x1fd405481e5003e 0x1fe43fb87cf011e 0xc7400c80030026 0xf5405e80cc803f) (w 0x26c42218069001e 0x32c12e82c7019e 0x21941dd81470e8a 0x1c5c34386310cca))) (q (q (w 0x204453d875f0e46 0xc40e87d5011e 0xc7422f82b70b96 0x19643f181a68097) (w 0xe1438284cf03e6 0x3c438f88b110ca 0x120c2a0837f0142 0x23c3eb40a9890a)) (q (w 0x12541fa80a91026 0x121c6a681e504c6 0xc7400f804b06fe 0x64063845f017e) (w 0xcb4174401f8052 0x6ec08e805502ae 0x75c57e81450292 0x343c3ac8335029e)))))) (q (q (q (q (q (w 0x1cf43fa8829063a 0x117c00987f70f9e 0x2fc00c8003018e 0x18da025c01f0052) (w 0x8b405a80970b52 0x167c24e8087005a 0x21bc034800f02ae 0x1d1412e809316ee)) (q (w 0x1d7c0a780fd0352 0x1f544088829008a 0xc063845f056e 0x1cf418e80bf0032) (w 0x5aa02ac01f0052 0x2a62a0849507ea 0xc7422f81a904c6 0xa402580550e7a))) (q (q (w 0x7e00c801f018e 0x1672025c84f0141 0x3441fa871d11c6 0x45424a80a10726) (w 0x121c241848502ca 0x58a02ac06f063a 0x65c034808918d6 0x1d2412e845f092a)) (q (w 0x205c3b2814f00aa 0x117c01187db011e 0x1ff40018821104e 0x64063801f0026) (w 0x9c34040558052 0x78a047c26b061e 0xb402680b5012e 0x1a40ab8087065a)))) (q (q (q (w 0x9740498b77001e 0x53c07e808f0e92 0x2ed43ed831d0eca 0x112016c8171042) (w 0xb640b802d1052 0x2874241820500b9 0x1b9c0cf8c371496 0x70c573869b0d72)) (q (w 0x117c15b8073005a 0xc740018821104e 0x31c0148a0700aa 0x1ff400c80031042) (w 0x64a00fc013003e 0x362014c12308da 0x19cc02080b312be 0xa418e846d08d6))) (q (q (w 0xff4041402d8902 0x23dc391867f08f6 0xc7401688c7137a 0xc9a016c5bb0902) (w 0x2ea020c4070296 0x53403b8081193e 0xfc35a80410e7e 0xeac3548c6116c6)) (q (w 0x11b4235803b0ce6 0x1d64287831d003e 0xb406880cf0902 0x1c01487cf05de) (w 0x1fe400c80030fee 0x253406c403b8026 0xff4354867316c6 0x235447b80e708f6))))) (q (q (q (q (w 0x120401680d10076 0x1f3c17785bb063a 0x4c3fc80070052 0xd5c3f940298032) (w 0x6400f82cf0052 0x157405840298026 0xc3fb87f9003e 0x4c00c80070052)) (q (w 0xa400187f70192 0xb60098019000e 0x70c33f830f06a5 0x117c5d284f10fea) (w 0x17b40148007063a 0x7c00c802d0fe6 0xbbc2d840298026 0x15542088396805b))) (q (q (w 0x2ec007809500ea 0xa0466685790172 0x8c3ad8741076a 0x7c167801316ae) (w 0x11fc001862f01de 0x640148b6b0cde 0x2b842cc8b488027 0x4c26b80288077)) (q (w 0xfe23f80288027 0x7c020c2cf1749 0xb3c01680130032 0x135a009c019003e) (w 0x179c2f680a30046 0x64014801f0026 0x4c2f380a28047 0xb600c8029003e)))) (q (q (q (w 0x136087848502c9 0x1840a681690175 0x5945ab81130e82 0x134067875b090a) (w 0x2352026c31d100e 0x1aa406c89330796 0x4540358b630c06 0x16ec241848502ca)) (q (w 0x348446a4055863a 0x318430180d91266 0x3a4076805501a6 0xfc403804d01ca) (w 0x4c2f685e70282 0x8c1778029003e 0xb42dd831d0032 0x8e0a782ca8027))) (q (q (w 0xfc40285ed0ebe 0xb600c801f0006 0x179c2f08331002d 0x4c00f85270032) (w 0x18c1df8672802f 0x18bc34f8685186e 0x1cc4df81130c5a 0xfe242848306fe)) (q (w 0x5c40180230eb9 0x642f3802908fe 0x8140194017803e 0x1bbc4a78c370906) (w 0xac40cf80d30d46 0x5bc57380390556 0xdfc0098073002e 0x19fa00bc02d0052))))))) (q (q (q (q (q (q (w 0x3a4076829f0096 0x120c242803f02ca 0x1602019c31d08fe 0x9fc29580851a8a) (w 0xcc1da403983fe 0xb423f8019002e 0x204a00bc0290026 0x5c40388b302c2)) (q (w 0x4c00f837f08fe 0x4e01680290032 0x8a00bc1510595 0x2d7402240198bda) (w 0x8e5a08044803f 0x338a014c0df0089 0x131c595402d88da 0x1a8456b800e8067))) (q (q (w 0x121c2fa82d6807f 0x4c14385de8097 0x15600982ae809b 0x6c419181570062) (w 0x4c25182a310be 0x2d242cc804c80bb 0xbea026c52705da 0x4c13b81af00ea)) (q (w 0xb0c06b804480c7 0x8c4114824f03b2 0x168c101406b8026 0x4c0708287056a) (w 0x20614382dc80eb 0x8a041c1ef05bd 0x112011c42906ea 0xdd43f4805b0576)))) (q (q (q (w 0x4c11880970852 0x23e164808280b7 0x24e00980050211 0x674039850d1331) (w 0xc412845b0126 0x2aa051c33d106e 0x7ec05b80b18022 0x24c05187df0462)) (q (w 0x28e009883708b6 0x4c04f804d1065 0x2ce22d8092809b 0x4c16b404d809a) (w 0x1342ae804a816b 0x12e00980a30166 0x2cc02581431019 0x23c051404b8026))) (q (q (w 0x1d9a025c0130096 0x13615e81bd00b6 0x12c3ee823101c2 0x6c341404b8026) (w 0x6e19e888b1752 0x10a4025845b0569 0x2043ee404b8026 0x17ac176803a80b7)) (q (w 0x16a01dc013013e 0xec419882304a6 0xb1c04c405b8026 0x124098803f018a) (w 0x5441438075136a 0x1d9c3a580e10026 0xbac077833d18fe 0x36c17a87dd049a))))) (q (q (q (q (w 0xec419805b0946 0x12c3ff847f101a 0xee009809f106e 0x2032024c04b1651) (w 0x4c41b804905a6 0x56410f8a408093 0x120c34087030aca 0x36c41180270a82)) (q (w 0x4c242826d094e 0x20dc02587ff0106 0x4c01d80491066 0xee21c8348804f) (w 0x9c1da804b02b5 0x9c00282de8093 0xb1202dc0130092 0xd1408840758026))) (q (q (w 0x7ec1618acd02e2 0x2ed43e8875b0462 0xc02d847f100a 0x9c100804b000e) (w 0xaa013c0130092 0xc92015c013000a 0xa7425f40498a82 0x9c2e582f500fe)) (q (w 0x2c82025c013013e 0x62c4d4405b80d2 0x1dc01e40818026 0xc4031804506ea) (w 0xaec124814d0072 0x4c176809f01c2 0x5d406b81d48073 0x13540f98652807b)))) (q (q (q (w 0x213c4328673154a 0x1a6c34c846d0d0e 0x45c3f8847b0d46 0x101c67d8aa9004a) (w 0x1d9c01c874b18ae 0x120419e882b01d6 0x9c02e88230b76 0xe43b340258026)) (q (w 0x174012811318ae 0x2a9426a84d2804b 0x1a1436b81f308f6 0x18bc318884f10ca) (w 0x20ac01286290c4e 0x208c2dd8481067a 0x21f2012c02700ba 0x7cc23d835514b2))) (q (q (w 0x18c443286850dae 0xe624086270c5e 0x9c2e585f10049 0x942012c833101a) (w 0x146423d8731014a 0x208c00a88b917e2 0x101424085bb1056 0xbd4011824c80bb)) (q (w 0x1d9c15d805d0946 0x20340128027067a 0x4c3ff81430026 0x96406847f0047) (w 0x24201ec0130079 0xd5408983130d42 0x7f40a7867d0c4e 0x384077833d0ece)))))) (q (q (q (q (q (w 0x7f4468405d8026 0x8c1bf805c80c7 0x6dc26f4077804a 0xde4189809d0fde) (w 0x4c077805d020a 0x128c03f808b0a22 0xbb419e80771046 0x94011809f004e)) (q (w 0x94c01140258026 0x17641180251066 0x1024138853f0acd 0x44c3a584e10c5a) (w 0x403082c700a6 0x27411382ad036e 0x93428883d30a76 0x128c17a807f0096))) (q (q (w 0x27c01385cb00ba 0x94419802301de 0x296456d40018026 0x191c42486d303ba) (w 0x266408a810b0c7e 0x1cc0ce8a5b0072 0xf2011c013067a 0x2fac66987ef0972)) (q (w 0x2bc4018855318b2 0x13940b682f300aa 0x8c41184a30546 0x9c2e584a70be2) (w 0x50c40680e11056 0x4c00082c903de 0x1014039801a804b 0x142441184a304da)))) (q (q (q (w 0x9441980270002 0x1ffc0098143101a 0x1441c684e08037 0x11fc00d402580f2) (w 0x13744e781c08073 0x964d58beb004a 0x154c2a88047007d 0x53c3a58419004a)) (q (w 0xb2419e876700da 0x139404080e101de 0xe440684450946 0x400d8bb51046) (w 0xc4c35040258026 0x34043a5807d18b6 0x12142f7806d0906 0x38407785cb067a))) (q (q (w 0x4c4198767029e 0x9c0128039101a 0x18da000c0010036 0x8a40f6818501fe) (w 0x76200dc0130366 0x96009822901c2 0x19c07d81030089 0x17a01cc459126e)) (q (w 0x26c1c8803f00f6 0x46c01881730372 0x3f40a780e10262 0x3fc0f5404b8026) (w 0xbb441980a70042 0xc4c3f7837f0036 0xb7401e82c30ffe 0x8c404f822900d6))))) (q (q (q (q (w 0x43ee80db1046 0x8c4026401b8026 0x4c07080010fba 0x13623f80218ffe) (w 0x8c402582a50fdd 0x12e009814f0a1e 0x2c8c08c80890681 0x4c070800b029e)) (q (w 0x189c21082828017 0x310c089837505b6 0x12c023800b01ca 0x8c407081bd012e) (w 0x6c03980db1046 0x43ee8021088a 0x1d9c009804d101a 0x8c28183248003))) (q (q (w 0x3d4000400b8b76 0x8604980008037 0x13c40058b430fe5 0xc3fb8027094e) (w 0x840ce82a90002 0xc00d87f70f9e 0x15dc00640238002 0x75401584bd0476)) (q (w 0x2d8c09080cf0542 0x1b4c5288a59039e 0xd5433e86851092 0x11401387f9067a) (w 0x1401e82d905e6 0x36009809f0002 0xa841b78b6f0979 0x4c01385cb0622)))) (q (q (q (w 0xc24189800d01c2 0x1f3c04f800505b2 0x4011845f0fe6 0x1fcc00580130036) (w 0x1f3c3fb802308be 0xc01384a70036 0x30c4031400b8002 0xc077833d08fe)) (q (w 0xc2422f83130016 0x1416c8021013e 0x117c26b80130002 0x36000800b0042) (w 0x16a00dc0130569 0x1b43a280e11362 0x40018bb5100a 0x4c19e847f01de))) (q (q (w 0x8422f8a1a8043 0x2c000800308fe 0x643e84021801a 0x84005875708fe) (w 0x1ddc01640238002 0x11f44738667137e 0x1cc1bf802f080a 0x34005802704da)) (q (w 0x400187d50fae 0xae01080230fb6 0x117c3ab814f0151 0x8c3ed802b0fa2) (w 0x129c00680210faa 0x2e00580010006 0x4c070830d0531 0xb0c278897508fe)))))))) (q (q (q (q (q (q (q (w 0x400581fb0462 0x17cc17c400d8026 0x3424380270b96 0x86009800b0002) (w 0x8e14c81670119 0x9b401780cf052e 0x8422d87f70ffa 0x7ec00680730006)) (q (w 0x4c00580250002 0xb440708022801b 0x32010c01303f6 0xec04b400d88fe) (w 0x1d6c56681710532 0xb0c278821d060e 0x2c00081fb0462 0x1ff2011c013001a))) (q (q (w 0x34005880b0072 0xc340b8402b8046 0xc3fb88b9066a 0x116c058402f8026) (w 0xe600981fb0462 0x9c015826d005d 0x8c416180250072 0x4c000800b03f6)) (q (w 0x102c13386228057 0xe8c55283df077e 0x1a1424181f31296 0x18b431788650d3e) (w 0x1cc3b282f10c4e 0x7ec4108827140e 0x8201dc0130006 0xac01d826d00e6)))) (q (q (q (w 0x7ec11882c30072 0x9c000800d0046 0x6009800b004a 0x1504024819d03f1) (w 0x3600981d48017 0x80a010c01303ed 0x4c07040238026 0x9e00980d6804b)) (q (w 0x372015c0130441 0x4c06a40398026 0x1260098230807b 0xa4a025c013050d) (w 0x4c0b8404d8026 0x14e009829480a3 0xa5a023c013008d 0x4c0d040558026))) (q (q (w 0x17600982be80b7 0x6aa02fc0131551 0x4c03240618026 0x196009815c80c7) (w 0xbc2033c0130531 0x4c0a1406b8026 0x1e6009826880ef 0xc1203dc0130579)) (q (w 0x4c0af407d8026 0x20600982de80ff 0x10a041c01303f5 0x4c00240438026) (w 0x22e00981f4800b 0x8a2046c0130305 0x4c0be408f8026 0x15e00980568127))))) (q (q (q (q (w 0x93a04cc01302ed 0x4c05b409b8026 0x4e00982a4813b 0xbfc31980c11631) (w 0x188c1d58291062e 0x28e1da8836813f 0x4d2052c1c70ffd 0xd9c3f840a78902)) (q (w 0x9cc56d840700de 0x1804329802d0cae 0x16ec240826f0caa 0x29e053887880df) (w 0xfa054ca5919e9 0x3943a5810d029a 0x1b4c0548a9504be 0x29c398872f0ce2))) (q (q (w 0x85c189806f1046 0x10a44458355154a 0xcf440c80251056 0x186c01e403f8002) (w 0x90408a88cd0132 0x27c30f863516c6 0x2964328864d0d52 0x11ec43c84811366)) (q (w 0x213c42a86d314a2 0x1a1442488650db6 0xfc33e867f0d02 0x16ec19e88191056) (w 0x7402f403d8002 0x18c41de811506ee 0x192c3518a5d01d6 0x45c23d84810fe2)))) (q (q (q (w 0xd940a6874b080e 0x291403d805d0122 0x441b882b0852 0x20cc01e88370096) (w 0x43b380610fba 0x12c02e401d8ffe 0x74406403d8002 0xa60138028803b)) (q (w 0x3601c808d0019 0x2714022802700cd 0x184047809b001a 0x1ffc000801d0092) (w 0x9c07d8066803b 0x23c04d800d008a 0x7440640278092 0xb407180a8803b))) (q (q (w 0xd40618317063e 0x20dc2dd85131266 0xcf42028481016a 0x17d43ee882b1032) (w 0x2034000801d0aba 0x9c030880c803b 0x763ff8001003a 0x9e28e8d3114b1)) (q (w 0x27a016c0010eb9 0x19f433f851f1092 0xeac06183551266 0x25d2013c02704de) (w 0x7401ac2cf000a 0x11ec24080268073 0x128400385bb0ff2 0x419e87f5014a)))))) (q (q (q (q (q (w 0x25c0284027803a 0x13402d809303ae 0x6b41a382e0807f 0x1243ac803f008e) (w 0x1401c80270f9e 0x6cc0144027803a 0x75c029803985ca 0x229201fc049001a)) (q (w 0x101400a404d800a 0x29428985bb067a 0x14e00087f5000e 0x14c3e7803f12b1) (w 0x17cc002804d0ffa 0x1fca013c01d004e 0x229201ac01d006a 0x9c3f980350be6))) (q (q (w 0x14040801d000a 0xd60308027803a 0x274055403f8002 0xde405782d4809b) (w 0x674228844f01ca 0x440264053867a 0x14c3e880490106 0x200c250842908b6)) (q (w 0x74001803f100a 0x1fca008c001004e 0x460008011006a 0xd1c173401d88fe) (w 0x202013c08f035a 0x157403c4035811e 0x203c03a880c807f 0xfc00e880b003a)))) (q (q (q (w 0x400e880d101e 0x7f401982d4807f 0x44077884910ca 0x9bc5bc4033867a) (w 0x128440380a10a3a 0x4424184851006 0x201401986d90e2e 0xfc2dd801d0006)) (q (w 0x2b3417240338002 0x22c451a875b032a 0x12400e88030022 0xe4033404d8002) (w 0x3433580398092 0x14e0418049003a 0x39417281951925 0x18645880830092))) (q (q (w 0x44c02d831302c9 0x201c0308485009a 0x4404188030942 0x400e8003100a) (w 0x189c035875a8023 0x20c02980730022 0xfc40680330fa2 0x7603b8011803a)) (q (w 0x400880770fe9 0x143c07980268067 0x9e024800d00c6 0x2ed400282cf0b6d) (w 0x204400885ed08be 0xcc40c80010006 0x2722019c001102e 0x17b401987d30106))))) (q (q (q (q (w 0x440b88190022 0xfe04780268067 0x4c2026c01d0ff9 0x11c018800f023e) (w 0x2142c185530aa2 0xbf40aa8b7d0466 0x40a982810832 0x6400e8758801f)) (q (w 0x134008801d0ffe 0x1362f580b48063 0x1b64050851d16f1 0xdfc24181fd0e2e) (w 0x121c250826f090a 0xc4077882b0022 0x14e01985bb067a 0x1d2c4da82a7001d))) (q (q (w 0x189c0508b570626 0x20dc41584870e2e 0x3e0088025029e 0x7f416a8c8710f1) (w 0x120c007884910ca 0x14c41182fd090a 0x20dc3b3833d01de 0x3e0088031009a)) (q (w 0x82026c08f0fba 0x1d9a029c313004a 0x3c3ee8027804e 0x168c02e400f809a) (w 0x8c115818e809b 0x401281370026 0x11c02680628027 0x63c02b404d8002)))) (q (q (q (w 0x2b7c038808706ee 0x1340ff8209012a 0x94036874b0832 0x7bc3b38001029e) (w 0x3bc0078011067a 0x4a026c0310fba 0x49402f40578b46 0x23d442a8ab316ae)) (q (w 0x9ac18780370d02 0x1d2c20c8128806f 0xc4c0238347006e 0xcc024814f0026) (w 0x443b3800f0062 0x17b4020400f809a 0x1d7a019c011001e 0x2ed40368745002e))) (q (q (w 0x17b400180ef067a 0x643ab40178022 0x440078031002e 0x20c10e40178066) (w 0x3e00b800f0022 0xac05640179066 0x17a451f863d0033 0x3c008801708be)) (q (w 0x1c34410402b8002 0xc400780170006 0x10c32e8b688067 0x143b280250886) (w 0x5c008845f0066 0x1d92019c001001e 0xe415b804501fa 0x124008845f001a))))))) (q (q (q (q (q (q (w 0x3c01987db0106 0x121c01d400d802e 0xac0938031088a 0xcc3ed80170022) (w 0x2c006c00d001e 0x3e00081888017 0x43e9800b1021 0x1ca41cc8a768017)) (q (w 0x560f28bf1002a 0x74008800f1001 0x5e00e87fe801f 0x5c00180150fed) (w 0x3400785bb0a26 0x419e801d0fea 0x1ffa007c01d0f9e 0x982003c01d000e))) (q (q (w 0x24cc5f98317063e 0x28a40ca82e1066a 0x2942a084a103d2 0x23c00385bb0a26) (w 0x743fc87f5001a 0x400780490592 0xa14189805a802b 0x1c3ff80a5005e)) (q (w 0x1fd4007801504da 0x1e000800d003a 0x440c80030015 0x3bc54c8b188017) (w 0x1cc439586710dd2 0x1451f812717e2 0xc19e88110016 0x3400888190fa6)))) (q (q (q (w 0x1f72005c001000e 0x1c22280050312 0x3e04080010022 0x560038ca30019) (w 0x1054578812f06ed 0x1d2c625849900d2 0x943b3814f18fe 0xcf4006855d0022)) (q (w 0x17bc000800701de 0x157400280178fba 0x5a002c00d001e 0x5e006800f0aba) (w 0x59c189820b0961 0x168c03e83650042 0x34012801b0886 0x5c00ec01108be))) (q (q (w 0x121c00780a3000a 0x62002c00b0022 0x7bc22f863d0bd2 0x4008800d0aba) (w 0x15a007c0050102 0x1d7c00d8313029e 0x34136833719e2 0x117c00184870146)) (q (w 0xf8c5bc40178022 0x2f3c14281cb0332 0x1f542a084a103d2 0x16ec00180170fae) (w 0x3c051800b0a26 0x1c006826d090e 0x17200bc011000a 0xc4c02985a3029e))))) (q (q (q (q (w 0x1f740f7876719e2 0x9b400780a3002e 0x44243800b000a 0xd4002c001001a) (w 0x2e00884870146 0x19cc343851719f1 0x120c377813f111e 0x150425081d306fe)) (q (w 0x9b424288191056 0x4003800d0016 0x21542a78a86801f 0x16642cf86810bbe) (w 0xcd40258cc306b2 0x3f40df8c5d1936 0x124006855d0012 0x1d2a004c001000a))) (q (q (w 0x224189825d0352 0x1fc21e80590046 0x240148049003e 0x3c41180050116) (w 0x9b42ae82f700e6 0x121c051800b001a 0xf200bc0010022 0x4424380a3086a)) (q (w 0x12c4794019802e 0xa400c89d30002 0x208c002808b0012 0x157417b8073001e) (w 0x121c051800d04da 0x6600080110016 0x278c288804b0bc1 0x274c309401b801a)))) (q (q (q (w 0x64248801b06ca 0x24014874b0812 0x3c41180050116 0x9b42ae82f700e6) (w 0x121c051800b001a 0x5e00080170022 0x665208ad31935 0x2400b804b009d)) (q (w 0x1cc00788230116 0x28c005826d05ee 0x342ae8011090e 0x9a004c001000a) (w 0x11c2005c005011e 0x72c241891b0276 0x121c2a084850942 0x144c41580070022))) (q (q (w 0x3400588190012 0x6402340078002 0x53c00980730626 0x3400388230ece) (w 0x4400580050092 0x121c51f80a2800f 0x1400380830022 0xb43af80150013)) (q (w 0x12005c0070006 0x152005c00b007e 0x290401486810dee 0x3dc022805b0626) (w 0xb840ca89e50eba 0x22e419a805100ca 0x9b400380830092 0x14004800b001a)))))) (q (w 0x20c00e400b8002 0xc0058811000a 0x8009000e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h12 h14 h15 h16 h28 h32 h33 h36 h44 h47 h52 h58 h59 h63 h64 h78 h96 h100 h106 h110 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4131,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1061 85),Z2025,Z3323⟩,⟨(R u78 Z284 78),Z1227,(R u63 (R u47 Z2390 47) 63),Z3616⟩,⟨Z557,(R u85 Z1475 85),(R u37 (R u21 Z2710 21) 37),Z3827⟩,⟨Z922,(R u36 Z1774 36),Z2907,Z4000⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4150,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),Z2064,Z3427⟩,⟨Z346,Z1282,(R u57 Z2490 57),Z3658⟩,⟨(R Z670 u69 69),Z1518,Z2776,Z3878⟩,⟨Z953,(R (R u36 Z1840 36) u44 44),(R u121 Z2943 121),Z4018⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1142 21),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3509⟩,⟨(R u1 Z417 1),(R Z1337 u122 122),(R Z2592 u122 122),Z3724⟩,⟨Z771,(R u63 Z1566 63),(R u63 Z2811 63),Z3909⟩,⟨Z983,(R u37 Z1907 37),(R u63 (R u57 Z3118 57) 63),Z4043⟩⟩,⟨⟨Z141,(R u32 Z1191 32),(R (R Z2274 u76 76) u100 100),Z3568⟩,⟨(R u106 (R u78 Z504 78) 106),(R Z1389 u123 123),(R Z2645 u123 123),Z3782⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1703 65) 101),Z2863,(R Z3975 u15 15)⟩,⟨Z1020,(R u37 Z1962 37),(R (R Z3210 u110 110) u122 122),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4136,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),(R u36 Z2030 36),Z3328⟩,⟨(R u78 Z290 78),Z1235,(R u47 Z2437 47),Z3620⟩,⟨(R Z561 u76 76),(R u85 Z1487 85),(R u101 (R u85 Z2736 85) 101),Z3831⟩,⟨Z927,Z1808,Z2911,Z4004⟩⟩,⟨⟨⟨Z61,Z4155,Z61,Z61⟩,(R u85 Z1107 85),(R u121 (R u106 Z2093 106) 121),Z3433⟩,⟨(R Z378 u16 16),(R (R Z1311 u28 28) u58 58),Z2560,Z3665⟩,⟨(R u78 Z705 78),(R u78 Z1536 78),Z2791,Z3882⟩,⟨Z959,(R u37 Z1875 37),Z3096,Z4026⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1157 85),(R u47 Z2188 47),Z3515⟩,⟨(R u65 Z443 65),Z1341,(R (R Z2615 u52 52) u59 59),Z3756⟩,⟨(R Z775 u111 111),(R (R Z1601 u96 96) u127 127),(R u63 Z2815 63),Z3914⟩,⟨Z989,(R u37 Z1911 37),(R Z3155 u127 127),(R Z4047 u60 60)⟩⟩,⟨⟨(R u12 Z155 12),(R u32 Z1197 32),(R (R Z2325 u110 110) u111 111),Z3574⟩,⟨(R u12 Z516 12),(R Z1393 u123 123),Z2677,Z3787⟩,⟨Z894,(R u36 Z1725 36),(R (R Z2884 u52 52) u64 64),(R Z3979 u15 15)⟩,⟨Z1033,(R u101 Z1987 101),Z3302,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4141,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2047,Z3337⟩,⟨(R (R Z326 u5 5) u15 15),(R u57 Z1248 57),Z2480,Z3641⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1496,Z2753,Z3861⟩,⟨Z933,(R Z1812 u100 100),(R u57 Z2926 57),Z4008⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4159,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),(R u121 Z2106 121),Z3439⟩,⟨Z396,Z1315,(R (R Z2567 u52 52) u58 58),Z3677⟩,⟨(R (R u78 Z720 78) u110 110),(R u78 Z1546 78),Z2796,Z3886⟩,⟨Z969,(R u101 Z1891 101),(R (R Z3100 u122 122) u123 123),Z4030⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1167 85),(R (R Z2219 u111 111) u123 123),Z3522⟩,⟨(R u12 Z462 12),(R (R Z1364 u28 28) u59 59),Z2626,Z3761⟩,⟨Z812,(R u32 Z1608 32),Z2838,(R Z3962 u15 15)⟩,⟨(R Z1010 u28 28),(R u101 Z1934 101),(R (R Z3181 u58 58) u64 64),Z4056⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1202 32),(R (R Z2351 u14 14) u42 42),Z3579⟩,⟨Z528,Z1435,Z2684,Z3810⟩,⟨Z899,(R u106 Z1756 106),Z2889,Z3984⟩,⟨Z1039,(R u101 Z2000 101),(R (R Z3313 u96 96) u127 127),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4145 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1080 21),Z2057,Z3394⟩,⟨Z336,(R u121 Z1271 121),(R (R Z2485 u110 110) u111 111),Z3652⟩,⟨(R u78 Z645 78),Z1507,Z2767,Z3874⟩,⟨Z943,(R u36 Z1819 36),(R u121 Z2939 121),(R Z4012 u60 60)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1130 21),(R u106 Z2158 106),Z3500⟩,⟨Z403,Z1325,Z2586,Z3718⟩,⟨Z753,(R u63 (R u32 Z1557 32) 63),Z2802,Z3901⟩,⟨Z979,(R u101 Z1898 101),Z3105,Z4037⟩⟩,⟨⟨(R u65 Z128 65),Z1180,(R u106 Z2250 106),Z3546⟩,⟨(R u106 (R u78 Z492 78) 106),Z1369,Z2639,Z3775⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2856 u127 127),(R Z3971 u15 15)⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z1957 u110 110),(R (R Z3205 u110 110) u122 122),Z4060⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1218,(R u47 Z2383 47),Z3603⟩,⟨Z551,(R (R Z1446 u76 76) u96 96),(R Z2696 u100 100),Z3823⟩,⟨Z906,Z1765,Z2901,Z3992⟩,⟨(R u21 Z1045 21),(R u36 Z2017 36),Z3318,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4133,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1062 85),Z2026,Z3325⟩,⟨Z286,(R Z1229 u96 96),(R u63 (R u47 Z2394 47) 63),Z3617⟩,⟨Z558,(R u85 Z1478 85),(R u37 (R u21 Z2716 21) 37),Z3828⟩,⟨Z923,(R u36 Z1775 36),Z2908,Z4001⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4151 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1104 85),(R u57 Z2076 57),Z3428⟩,⟨(R Z349 u69 69),Z1288,(R u121 Z2516 121),Z3660⟩,⟨(R u78 Z698 78),(R Z1525 u14 14),Z2777,Z3879⟩,⟨Z954,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2944 121),Z4021⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1143 21),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3510⟩,⟨(R u65 Z434 65),(R Z1338 u122 122),(R Z2593 u122 122),Z3742⟩,⟨(R Z772 u111 111),(R u63 Z1571 63),Z2812,Z3910⟩,⟨Z984,(R u37 Z1908 37),(R u121 Z3137 121),Z4044⟩⟩,⟨⟨(R u12 Z149 12),(R u32 Z1193 32),Z2276,Z3569⟩,⟨(R u106 Z505 106),(R Z1390 u123 123),(R Z2646 u123 123),Z3783⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1704 65) 101),(R (R Z2880 u52 52) u64 64),(R Z3976 u15 15)⟩,⟨Z1021,(R u47 (R u37 Z1969 37) 47),(R u63 (R u47 Z3231 47) 63),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4137,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1068 85),Z2035,Z3331⟩,⟨(R u78 Z291 78),(R u57 Z1239 57),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3632⟩,⟨(R u12 Z567 12),(R u85 Z1488 85),(R u101 (R u85 Z2742 85) 101),Z3832⟩,⟨Z929,Z1809,(R u57 Z2923 57),Z4005⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4156 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1108 85),(R u121 (R u106 Z2096 106) 121),Z3434⟩,⟨(R Z379 u16 16),(R (R Z1312 u28 28) u58 58),(R (R Z2562 u52 52) u58 58),Z3666⟩,⟨(R u78 Z709 78),(R u78 Z1543 78),Z2792,Z3883⟩,⟨Z962,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3097,Z4027⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1158 85),(R (R Z2194 u44 44) u59 59),Z3517⟩,⟨(R u65 Z447 65),Z1352,(R (R Z2616 u52 52) u59 59),Z3758⟩,⟨(R Z776 u111 111),(R (R Z1602 u96 96) u127 127),(R u63 Z2823 63),(R Z3915 u60 60)⟩,⟨Z990,(R u37 Z1913 37),Z3158,Z4048⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u32 Z1199 32),Z2332,Z3575⟩,⟨(R u12 Z520 12),Z1422,Z2678,Z3789⟩,⟨Z896,(R u36 Z1728 36),(R (R Z2885 u52 52) u64 64),Z3981⟩,⟨Z1036,(R u101 Z1988 101),Z3304,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4142,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,Z2051,Z3339⟩,⟨Z331,(R u57 Z1251 57),(R (R Z2482 u110 110) u111 111),Z3645⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1500,Z2764,Z3866⟩,⟨Z934,(R Z1813 u100 100),(R u57 Z2927 57),Z4009⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4162 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1112 85),(R u121 Z2109 121),Z3449⟩,⟨Z400,Z1316,Z2579,Z3689⟩,⟨(R (R u78 Z721 78) u110 110),(R Z1548 u96 96),Z2797,(R Z3897 u15 15)⟩,⟨Z970,(R u101 Z1894 101),(R (R Z3101 u122 122) u123 123),(R Z4031 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1168 85),(R Z2220 u123 123),Z3524⟩,⟨(R u12 Z473 12),(R (R Z1365 u28 28) u59 59),Z2627,Z3762⟩,⟨(R u78 Z818 78),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2839,(R Z3963 u15 15)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1937 101),(R Z3182 u64 64),Z4057⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1205,(R (R Z2352 u14 14) u42 42),Z3589⟩,⟨Z532,(R (R Z1441 u76 76) u96 96),Z2686,Z3816⟩,⟨Z901,Z1757,Z2894,Z3985⟩,⟨Z1040,(R Z2009 u111 111),(R (R Z3314 u96 96) u127 127),Z4124⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4146,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1081 21),(R Z2058 u100 100),Z3395⟩,⟨Z343,(R u121 Z1274 121),(R Z2486 u111 111),Z3653⟩,⟨(R u78 Z647 78),(R u32 Z1511 32),Z2768,Z3875⟩,⟨Z944,(R u36 Z1822 36),(R u121 Z2940 121),Z4013⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1131 21),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3501⟩,⟨Z404,Z1326,(R Z2588 u122 122),Z3719⟩,⟨Z756,(R u32 Z1558 32),Z2803,Z3902⟩,⟨Z980,(R u101 (R Z1904 u69 69) 101),(R u63 (R u57 Z3106 57) 63),Z4040⟩⟩,⟨⟨(R u65 Z129 65),Z1182,(R u106 Z2252 106),Z3563⟩,⟨(R u106 Z495 106),Z1370,(R Z2641 u123 123),Z3776⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2858 u127 127),(R Z3972 u15 15)⟩,⟨Z1016,Z1958,(R Z3206 u122 122),Z4061⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1220,(R u63 (R u47 Z2385 47) 63),Z3613⟩,⟨Z554,(R u21 Z1449 21),(R Z2698 u100 100),Z3824⟩,⟨Z908,(R u36 Z1770 36),Z2903,Z3997⟩,⟨(R u21 Z1053 21),Z2019,Z3319,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4134,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1064 85),(R u36 Z2028 36),Z3326⟩,⟨(R u78 Z287 78),(R Z1230 u96 96),(R u63 (R u47 Z2399 47) 63),Z3618⟩,⟨(R Z559 u76 76),(R u85 Z1481 85),(R u37 (R u21 Z2719 21) 37),Z3829⟩,⟨Z924,Z1785,Z2909,Z4002⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4152,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1105 85),(R u57 Z2080 57),Z3430⟩,⟨(R Z352 u69 69),Z1305,Z2537,Z3661⟩,⟨(R u78 Z700 78),(R u78 Z1532 78),Z2778,Z3880⟩,⟨Z956,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4024⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1144 21),Z2170,Z3512⟩,⟨(R u65 Z440 65),(R Z1339 u122 122),Z2594,Z3746⟩,⟨(R Z773 u111 111),Z1591,Z2813,Z3911⟩,⟨Z985,(R u37 Z1909 37),(R u121 Z3138 121),Z4045⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1195,(R u47 (R u37 Z2278 37) 47),Z3570⟩,⟨Z512,(R Z1391 u123 123),Z2674,Z3784⟩,⟨(R u85 (R u65 Z875 65) 85),Z1712,(R (R Z2881 u52 52) u64 64),(R Z3977 u15 15)⟩,⟨Z1022,(R u47 (R u37 Z1972 37) 47),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4138 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1069 85),Z2045,Z3333⟩,⟨(R u78 Z293 78),(R u57 Z1242 57),Z2478,Z3635⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R u85 Z1490 85),(R u101 (R u85 Z2745 85) 101),Z3833⟩,⟨Z930,Z1810,(R u57 Z2924 57),Z4006⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4157 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),(R u121 (R u106 Z2100 106) 121),Z3436⟩,⟨Z391,(R Z1313 u58 58),(R (R Z2563 u52 52) u58 58),Z3668⟩,⟨(R u78 Z718 78),Z1544,Z2793,Z3884⟩,⟨Z967,(R u101 Z1889 101),Z3098,Z4028⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1159 85),Z2205,Z3519⟩,⟨Z455,Z1358,(R (R Z2618 u52 52) u59 59),Z3759⟩,⟨(R u78 Z805 78),(R (R Z1603 u96 96) u127 127),(R u63 Z2824 63),Z3916⟩,⟨Z995,Z1931,(R (R Z3179 u58 58) u64 64),Z4052⟩⟩,⟨⟨(R u12 Z158 12),(R u32 Z1200 32),Z2343,Z3577⟩,⟨(R u12 Z521 12),Z1424,Z2680,Z3791⟩,⟨Z897,(R (R Z1737 u33 33) u42 42),Z2887,Z3982⟩,⟨Z1037,(R u101 Z1996 101),Z3307,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4143,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1077 21),Z2052,Z3341⟩,⟨Z334,(R u121 Z1265 121),(R (R Z2483 u110 110) u111 111),Z3649⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u32 Z1501 32),Z2765,Z3868⟩,⟨Z936,(R Z1814 u100 100),(R u57 Z2928 57),Z4010⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4163,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,(R u106 Z2145 106),Z3488⟩,⟨Z401,Z1317,Z2580,Z3703⟩,⟨(R (R u78 Z722 78) u110 110),Z1553,Z2798,Z3899⟩,⟨Z971,(R u101 Z1895 101),(R (R Z3102 u122 122) u123 123),Z4032⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1170 85),(R (R Z2221 u111 111) u123 123),Z3525⟩,⟨(R (R Z484 u14 14) u42 42),(R (R Z1366 u28 28) u59 59),Z2630,Z3763⟩,⟨Z830,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2842,(R Z3964 u15 15)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1938 101),(R (R Z3184 u58 58) u64 64),Z4058⟩⟩,⟨⟨Z173,Z1214,(R (R Z2354 u14 14) u42 42),Z3591⟩,⟨(R Z538 u15 15),(R (R Z1443 u76 76) u96 96),Z2688,Z3817⟩,⟨Z903,(R u106 Z1758 106),Z2897,Z3986⟩,⟨Z1041,Z2011,(R (R Z3315 u96 96) u127 127),Z4125⟩⟩⟩,⟨⟨⟨⟨Z35,Z4148,Z35,Z35⟩,(R u21 Z1083 21),(R Z2059 u100 100),Z3399⟩,⟨Z344,(R u121 Z1277 121),(R Z2487 u110 110),Z3654⟩,⟨(R u78 Z648 78),(R u32 Z1513 32),Z2770,Z3876⟩,⟨Z945,(R u36 Z1831 36),(R u121 Z2941 121),Z4014⟩⟩,⟨⟨Z87,(R u21 Z1133 21),(R (R (R u106 Z2166 106) u110 110) u122 122),Z3505⟩,⟨Z405,Z1328,(R Z2589 u122 122),Z3721⟩,⟨Z761,(R u63 (R u32 Z1560 32) 63),Z2804,Z3905⟩,⟨Z981,Z1905,(R u57 Z3111 57),Z4041⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1187 32),Z2255,Z3564⟩,⟨(R u78 Z502 78),Z1373,(R Z2642 u123 123),Z3778⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1692 65) 101),Z2859,(R Z3973 u15 15)⟩,⟨Z1017,(R u37 Z1959 37),(R (R Z3207 u110 110) u122 122),(R Z4062 u60 60)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1221,(R u47 Z2387 47),Z3614⟩,⟨Z555,(R u21 Z1452 21),(R Z2699 u100 100),Z3825⟩,⟨Z920,(R u36 Z1771 36),Z2904,Z3998⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2022 36),Z3321,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4135,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1065 85),(R u36 Z2029 36),Z3327⟩,⟨(R u78 Z288 78),(R Z1232 u96 96),Z2435,Z3619⟩,⟨(R Z560 u76 76),(R u85 Z1482 85),(R u37 (R u21 Z2720 21) 37),Z3830⟩,⟨Z925,(R Z1791 u33 33),Z2910,Z4003⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4154,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),(R (R Z2086 u33 33) u42 42),Z3432⟩,⟨(R Z374 u16 16),(R (R Z1310 u28 28) u58 58),Z2541,Z3663⟩,⟨(R u78 Z703 78),Z1533,Z2790,Z3881⟩,⟨Z957,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3095,Z4025⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1156 85),(R u47 Z2181 47),Z3514⟩,⟨(R u65 Z441 65),(R Z1340 u122 122),Z2613,Z3747⟩,⟨(R Z774 u111 111),Z1596,(R u63 Z2814 63),Z3913⟩,⟨Z988,(R u37 Z1910 37),(R u121 Z3150 121),Z4046⟩⟩,⟨⟨(R u36 Z151 36),(R u32 Z1196 32),(R u101 Z2322 101),Z3572⟩,⟨(R u12 Z515 12),(R Z1392 u123 123),Z2675,Z3786⟩,⟨Z883,(R u36 Z1724 36),(R Z2883 u64 64),(R (R Z3978 u15 15) u60 60)⟩,⟨Z1023,(R u101 Z1985 101),Z3301,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4139,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1073 85),Z2046,Z3334⟩,⟨Z300,(R u57 Z1245 57),Z2479,Z3639⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u85 Z1493 85),(R u101 (R u85 Z2746 85) 101),Z3854⟩,⟨Z932,Z1811,(R u57 Z2925 57),Z4007⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4158,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1110 85),(R u121 Z2102 121),Z3437⟩,⟨Z393,(R (R Z1314 u28 28) u58 58),(R (R Z2565 u52 52) u58 58),Z3670⟩,⟨(R (R u78 Z719 78) u110 110),(R u78 Z1545 78),Z2794,Z3885⟩,⟨Z968,(R u101 Z1890 101),(R (R Z3099 u122 122) u123 123),Z4029⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1166 85),(R (R Z2217 u111 111) u123 123),Z3521⟩,⟨Z459,(R (R Z1363 u28 28) u59 59),(R (R Z2619 u52 52) u59 59),Z3760⟩,⟨(R u78 Z807 78),(R (R Z1604 u96 96) u127 127),Z2829,(R Z3961 u15 15)⟩,⟨Z1001,(R u101 Z1932 101),(R (R Z3180 u58 58) u64 64),Z4055⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1201,(R Z2350 u42 42),Z3578⟩,⟨(R u12 Z522 12),Z1429,Z2682,Z3792⟩,⟨Z898,(R u106 Z1755 106),Z2888,Z3983⟩,⟨Z1038,(R u101 Z1997 101),(R (R Z3312 u96 96) u127 127),(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4144,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1078 21),Z2053,Z3388⟩,⟨Z335,(R u121 Z1268 121),(R (R Z2484 u110 110) u111 111),Z3651⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u32 Z1504 32),Z2766,Z3873⟩,⟨Z941,(R Z1815 u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4165 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,(R u106 Z2152 106),Z3495⟩,⟨Z402,Z1319,Z2583,Z3716⟩,⟨(R (R u78 Z723 78) u110 110),(R u32 Z1554 32),Z2799,Z3900⟩,⟨Z972,(R u101 Z1896 101),(R Z3104 u122 122),Z4034⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1171 85),(R (R Z2222 u111 111) u123 123),Z3545⟩,⟨(R u78 Z491 78),Z1368,Z2636,Z3764⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2851,(R Z3965 u15 15)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1941 101),Z3186,Z4059⟩⟩,⟨⟨Z179,Z1215,(R (R Z2355 u14 14) u42 42),Z3598⟩,⟨Z550,(R (R Z1445 u76 76) u96 96),Z2691,Z3820⟩,⟨Z904,(R Z1761 u100 100),Z2900,Z3990⟩,⟨(R u21 Z1044 21),(R u36 Z2016 36),Z3317,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4149,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1085 21),(R Z2060 u100 100),Z3417⟩,⟨Z345,(R u121 Z1280 121),Z2488,Z3656⟩,⟨(R u78 Z654 78),(R u32 Z1515 32),Z2771,Z3877⟩,⟨Z946,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2942 121),Z4017⟩⟩,⟨⟨Z88,(R u21 Z1140 21),(R (R u106 Z2167 106) u122 122),Z3508⟩,⟨(R u1 Z408 1),(R Z1336 u122 122),(R Z2591 u122 122),Z3722⟩,⟨Z762,(R u63 (R u32 Z1562 32) 63),Z2806,Z3908⟩,⟨Z982,(R u37 Z1906 37),(R u57 Z3112 57),Z4042⟩⟩,⟨⟨Z139,(R u32 Z1190 32),(R u106 Z2261 106),Z3566⟩,⟨(R u106 (R u78 Z503 78) 106),Z1375,(R Z2644 u123 123),Z3780⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1698 65) 101),Z2862,(R Z3974 u15 15)⟩,⟨Z1019,(R u47 (R u37 Z1960 37) 47),(R (R Z3209 u110 110) u122 122),Z4063⟩⟩,⟨⟨Z247,Z1224,(R u63 (R u47 Z2388 47) 63),Z3615⟩,⟨Z556,Z1470,Z2700,Z3826⟩,⟨Z921,(R u36 Z1773 36),Z2906,Z3999⟩,⟨(R u85 Z1060 85),(R u36 Z2023 36),Z3322,(R Z4130 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
