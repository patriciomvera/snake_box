import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2692205 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226791) (lf 53332555735073) (lf 1966192)) (node (lf 9731956871) (lf 1107986125593821334) (lf 13503521126143398363182) (lf 9731956871)) (node (lf 118209782145171) (lf 1695949) (lf 17249018097) (lf 118209782145171)) (node (lf 1368103) (lf 14430134419) (lf 3244363) (lf 1368103))) (node (node (lf 11074183301) (lf 11879702673) (lf 9003074085041039229124) (lf 11074183301)) (node (lf 936845489248239752) (lf 4228341815) (lf 811091) (lf 936845489248239752)) (node (lf 118757524684936) (lf 13758931085) (lf 3244303) (lf 118757524684936)) (node (lf 127005875298439) (lf 119311441748167) (lf 3195245) (lf 127005875298439))) (node (node (lf 11208351879) (lf 3691405331) (lf 9076870068535266394310) (lf 11208351879)) (node (lf 3556974613) (lf 827461) (lf 16712114405) (lf 3556974613)) (node (lf 122056126677134) (lf 14966972615) (lf 3326245) (lf 122056126677134)) (node (lf 1044931881915957384) (lf 6376104027) (lf 125353990062096) (lf 1044931881915957384))) (node (node (lf 79790579942186610048679940) (lf 134152566751396) (lf 1117024664621449384) (lf 79790579942186610048679940)) (node (lf 47832446984211) (lf 12027736550504854511622) (lf 1121531563521933528) (lf 47832446984211)) (node (lf 55528894275589) (lf 62128917192721) (lf 3309875) (lf 55528894275589)) (node (lf 11879686309) (lf 53332690001999) (lf 125356540198966) (lf 11879686309)))) (node (node (node (lf 9798992004) (lf 16040583343) (lf 53332488618016) (lf 9798992004)) (node (lf 113811198713999) (lf 4228358203) (lf 131957436039342) (lf 113811198713999)) (node (lf 118209782145159) (lf 1679437) (lf 3162371) (lf 118209782145159)) (node (lf 56628540153895) (lf 5570600981) (lf 3178845) (lf 56628540153895))) (node (node (lf 1543577607) (lf 97318390276241) (lf 9003074083391570215076) (lf 1543577607)) (node (lf 3025491222364862709779) (lf 1564859) (lf 2023669) (lf 3025491222364862709779)) (node (lf 1269907) (lf 6376005711) (lf 3277079) (lf 1269907)) (node (lf 1384489) (lf 8191327264458147414166) (lf 3162479) (lf 1384489))) (node (node (lf 13356032135) (lf 12148170899) (lf 9076870068535266164902) (lf 13356032135)) (node (lf 99516071190675) (lf 6778560517) (lf 16712130775) (lf 99516071190675)) (node (lf 53328528744465) (lf 16040714383) (lf 3309863) (lf 53328528744465)) (node (lf 483375) (lf 14698569883) (lf 123155503644696) (lf 483375))) (node (node (lf 84122371432581) (lf 134152566636692) (lf 1639370194458083372) (lf 84122371432581)) (node (lf 10256777044238889312262) (lf 117661570228358) (lf 1007707) (lf 10256777044238889312262)) (node (lf 99517413531813) (lf 132506252353741) (lf 3326269) (lf 99517413531813)) (node (lf 1062946280693858444) (lf 6376054863) (lf 123159664394326) (lf 1062946280693858444)))) (node (node (node (lf 2483200005) (lf 62125695688745) (lf 6913040483) (lf 2483200005)) (node (lf 2951695233922430500872) (lf 4228341787) (lf 62129789599792) (lf 2951695233922430500872)) (node (lf 18143619768329) (lf 6241755205) (lf 3252619) (lf 18143619768329)) (node (lf 10846928735012546469894) (lf 5503483924) (lf 3293535) (lf 10846928735012546469894))) (node (node (lf 2617434119) (lf 11879653521) (lf 56631493189671) (lf 2617434119)) (node (lf 14161240211) (lf 12819292335) (lf 2023651) (lf 14161240211)) (node (lf 12550627475) (lf 5302181903) (lf 3211553) (lf 12550627475)) (node (lf 26940786647049) (lf 9076798001593970114710) (lf 3309935) (lf 26940786647049))) (node (node (lf 1677795335) (lf 837769598330101906) (lf 128108608659625) (lf 1677795335)) (node (lf 99516071190661) (lf 5839118407) (lf 16577650871) (lf 99516071190661)) (node (lf 1351717) (lf 7583965263) (lf 3244331) (lf 1351717)) (node (lf 1532079) (lf 6510321741) (lf 136349643374616) (lf 1532079))) (node (node (lf 684626317392527492) (lf 34088551858214) (lf 1957999) (lf 684626317392527492)) (node (lf 118207768879251) (lf 5436399625) (lf 8255299679) (lf 118207768879251)) (node (lf 125905424130181) (lf 1080987069898670224) (lf 3326271) (lf 125905424130181)) (node (lf 4228243495) (lf 15101321431) (lf 126458870415456) (lf 4228243495)))) (node (node (node (lf 11074084997) (lf 11215841098488869093392) (lf 59380406698052) (lf 11074084997)) (node (lf 792713258540826760) (lf 1126004372998078618) (lf 9445818463007429755056) (lf 792713258540826760)) (node (lf 17593863929864) (lf 14027432133) (lf 3350935) (lf 17593863929864)) (node (lf 100616656707719) (lf 51682885648454) (lf 3228003) (lf 100616656707719))) (node (node (lf 9597689991) (lf 3691421747) (lf 60480052314150) (lf 9597689991)) (node (lf 1677893651) (lf 17181425840) (lf 1859795) (lf 1677893651)) (node (lf 14765211788) (lf 14027448519) (lf 3326241) (lf 14765211788)) (node (lf 26391030824968) (lf 136904298930329) (lf 3219847) (lf 26391030824968))) (node (node (lf 22541666230281) (lf 32988906012692) (lf 132506789388457) (lf 22541666230281)) (node (lf 47830433718291) (lf 5839052807) (lf 141303956185305) (lf 47830433718291)) (node (lf 29139809902597) (lf 62128917192781) (lf 3260721) (lf 29139809902597)) (node (lf 7315267629) (lf 123160135155916) (lf 1376296) (lf 7315267629))) (node (node (lf 11611021453) (lf 100617327796375) (lf 7584211023) (lf 11611021453)) (node (lf 118207768879239) (lf 5369282568) (lf 8188182590) (lf 118207768879239)) (node (lf 125906229436549) (lf 745555) (lf 3293511) (lf 125906229436549)) (node (lf 7449600047) (lf 1843297) (lf 131956697071716) (lf 7449600047))))) (node (node (node (node (lf 141838207991812) (lf 11745419407) (lf 53332622934096) (lf 2031736)) (node (lf 113809185431687) (lf 1107989974220062870) (lf 132507192058063) (lf 113809185431687)) (node (lf 12282159239) (lf 1794253) (lf 17249018081) (lf 12282159239)) (node (lf 30239724216359) (lf 119861130453138) (lf 3260747) (lf 30239724216359))) (node (node (lf 13221666949) (lf 16174686383) (lf 9003074085041039229092) (lf 13221666949)) (node (lf 1204243) (lf 4228309039) (lf 811059) (lf 1204243)) (node (lf 118757524668552) (lf 14832738445) (lf 3178773) (lf 118757524668552)) (node (lf 819750800968704134) (lf 122610110881991) (lf 3244397) (lf 819750800968704134))) (node (node (lf 13355835527) (lf 11289668611578937106450) (lf 9076870068535266394278) (lf 13355835527)) (node (lf 3556941829) (lf 565253) (lf 16712114357) (lf 3556941829)) (node (lf 122058542629014) (lf 16040714439) (lf 3162407) (lf 122058542629014)) (node (lf 1044931881915941000) (lf 8255152219) (lf 126453501706256) (lf 1044931881915941000))) (node (node (lf 84122371432583) (lf 134152566751380) (lf 1941613) (lf 84122371432583)) (node (lf 47832446984199) (lf 127008023109831) (lf 1153058410315186392) (lf 47832446984199)) (node (lf 10773132750418941878276) (lf 132506252353743) (lf 3178813) (lf 10773132750418941878276)) (node (lf 15906250925) (lf 6510338135) (lf 126456051843126) (lf 15906250925)))) (node (node (node (lf 1409359877) (lf 16040452239) (lf 1153045214564942040) (lf 1409359877)) (node (lf 13892706439) (lf 4094124083) (lf 1974385) (lf 13892706439)) (node (lf 1253401) (lf 5436448837) (lf 3187075) (lf 1253401)) (node (lf 56627600613383) (lf 6241689621) (lf 3277149) (lf 56627600613383))) (node (node (lf 2617319431) (lf 132503030833321) (lf 9003074085041038983332) (lf 2617319431)) (node (lf 10134659219) (lf 12819292335) (lf 2007267) (lf 10134659219)) (node (lf 1532059) (lf 7449747535) (lf 3326231) (lf 1532059)) (node (lf 26940786663461) (lf 9076798002144061571222) (lf 3211631) (lf 26940786663461))) (node (node (lf 7305658333200028598407) (lf 12550856883) (lf 9076870067985174806694) (lf 7305658333200028598407)) (node (lf 12147925139) (lf 125907840311429) (lf 16712130743) (lf 12147925139)) (node (lf 158331889188880) (lf 8781650092566125265038) (lf 3326247) (lf 158331889188880)) (node (lf 163831125229612) (lf 9224371956933029675162) (lf 125354526933016) (lf 163831125229612))) (node (node (lf 92918464454789) (lf 1499191) (lf 132507057823949) (lf 92918464454789)) (node (lf 10256777044238822162438) (lf 126457663250566) (lf 1007675) (lf 10256777044238822162438)) (node (lf 125905692598437) (lf 123709085556881) (lf 3162431) (lf 125905692598437)) (node (lf 3288719399) (lf 12913153249393756520526) (lf 125358687682646) (lf 3288719399)))) (node (node (node (lf 4630683653) (lf 26941055115281) (lf 194620404039779) (lf 4630683653)) (node (lf 2951695242168969052172) (lf 4501284810151336230938) (lf 62129655382064) (lf 2951695242168969052172)) (node (lf 17593863946260) (lf 7315497029) (lf 3260675) (lf 17593863946260)) (node (lf 10847144907794660253702) (lf 6174572564) (lf 3318163) (lf 10847144907794660253702))) (node (node (lf 4764917767) (lf 16174686377) (lf 60480052543558) (lf 4764917767)) (node (lf 7748434236364146507923) (lf 17248542897) (lf 2023635) (lf 7748434236364146507923)) (node (lf 10403094669) (lf 7449862223) (lf 3244321) (lf 10403094669)) (node (lf 26391030841380) (lf 136904298930391) (lf 3342703) (lf 26391030841380))) (node (node (lf 2751537159) (lf 1482805) (lf 136905372803303) (lf 2751537159)) (node (lf 12147925125) (lf 6912860231) (lf 2039929) (lf 12147925125)) (node (lf 29140078370853) (lf 53331750412305) (lf 3309867) (lf 29140078370853)) (node (lf 12483674284) (lf 1567305453124927564) (lf 1245208) (lf 12483674284))) (node (node (lf 756688309476966532) (lf 34088551858198) (lf 7584211047) (lf 756688309476966532)) (node (lf 12282175639) (lf 5436383241) (lf 8255168575) (lf 12282175639)) (node (lf 99517413499013) (lf 1080987069898653840) (lf 3350935) (lf 99517413499013)) (node (lf 3154436111) (lf 15101321423) (lf 131956428636256) (lf 3154436111)))) (node (node (node (lf 13221568645) (lf 11216124826914795126800) (lf 59380406698020) (lf 13221568645)) (node (lf 936828446616682632) (lf 173726931304492) (lf 1007715) (lf 936828446616682632)) (node (lf 119307280507017) (lf 14832771277) (lf 3178761) (lf 119307280507017)) (node (lf 127005875314855) (lf 51682885648406) (lf 3309923) (lf 127005875314855))) (node (node (lf 10134560903) (lf 3959857203) (lf 128108608413863) (lf 10134560903)) (node (lf 3556941843) (lf 2097328) (lf 1859763) (lf 3556941843)) (node (lf 14765162636) (lf 14966989007) (lf 3178789) (lf 14765162636)) (node (lf 792726454291169416) (lf 136354476007638) (lf 83572547584016) (lf 792726454291169416))) (node (node (lf 1677860873) (lf 29140413874196) (lf 136904835899561) (lf 1677860873)) (node (lf 30238247673863) (lf 6912794631) (lf 9445854497302812360920) (lf 30238247673863)) (node (lf 55528894308389) (lf 7584096337) (lf 3309873) (lf 55528894308389)) (node (lf 4094009381) (lf 1826911) (lf 131953475846196) (lf 4094009381))) (node (node (lf 13758505101) (lf 855784546461073558) (lf 7584210991) (lf 13758505101)) (node (lf 118209782161559) (lf 5369266184) (lf 8188051518) (lf 118209782161559)) (node (lf 810742502202318980) (lf 679955) (lf 3342663) (lf 810742502202318980)) (node (lf 4058562945784431820814) (lf 53332690051153) (lf 1867876) (lf 4058562945784431820814))))) (node (node (node (node (lf 1106053) (lf 16040452263) (lf 53332622934048) (lf 1106053)) (node (lf 11745239183) (lf 9076653868811560468630) (lf 132507192058031) (lf 11745239183)) (node (lf 14429642887) (lf 1794255) (lf 17248952545) (lf 14429642887)) (node (lf 56628003282983) (lf 6241804357) (lf 3293515) (lf 56628003282983))) (node (node (lf 13221798021) (lf 132503030849681) (lf 8707908163813707907236) (lf 13221798021)) (node (lf 1543675923) (lf 1432179320012849198) (lf 679987) (lf 1543675923)) (node (lf 1269787) (lf 1695823) (lf 3211543) (lf 1269787)) (node (lf 1035923583082487942) (lf 119311441649815) (lf 3309933) (lf 1035923583082487942))) (node (node (lf 11208417415) (lf 12282405043) (lf 8781695141208057757862) (lf 11208417415)) (node (lf 10182836929063844724740) (lf 6778626117) (lf 16443547829) (lf 10182836929063844724740)) (node (lf 122058542629006) (lf 13893165199) (lf 3211559) (lf 122058542629006)) (node (lf 385069) (lf 6376087635) (lf 131951059927056) (lf 385069))) (node (node (lf 92918464454791) (lf 1098977826827436180) (lf 62129722662957) (lf 92918464454791)) (node (lf 10256632912558071889926) (lf 118211393151111) (lf 1153058410180968664) (lf 10256632912558071889926)) (node (lf 10773348923201055662084) (lf 123709085573265) (lf 3244349) (lf 10773348923201055662084)) (node (lf 11611185293) (lf 6510338127) (lf 131953610063926) (lf 11611185293)))) (node (node (node (lf 2483101701) (lf 1450033) (lf 1153045214564909264) (lf 2483101701)) (node (lf 927837190414786694) (lf 4094124059) (lf 62129789829200) (lf 927837190414786694)) (node (lf 18143619768341) (lf 6241787981) (lf 3195139) (lf 18143619768341)) (node (lf 56628540203047) (lf 6174687300) (lf 3342685) (lf 56628540203047))) (node (node (lf 4764803079) (lf 11879686289) (lf 1892455) (lf 4764803079)) (node (lf 14161191059) (lf 1564855) (lf 2007251) (lf 14161191059)) (node (lf 1794203) (lf 6375989319) (lf 3326235) (lf 1794203)) (node (lf 22542605918217) (lf 9076770979996205891734) (lf 3244399) (lf 22542605918217))) (node (node (lf 1122313) (lf 12282388627) (lf 132506789404901) (lf 1122313)) (node (lf 10268876933) (lf 13691822212) (lf 16577781975) (lf 10268876933)) (node (lf 158336117121048) (lf 1712209) (lf 3162411) (lf 158336117121048)) (node (lf 1433773) (lf 1810525) (lf 126454038577176) (lf 1433773))) (node (node (lf 92919001325701) (lf 30239992635415) (lf 132507057823917) (lf 92919001325701)) (node (lf 10268893331) (lf 5436399685) (lf 16846119099) (lf 10268893331)) (node (lf 99517145063557) (lf 132505178579089) (lf 3211583) (lf 99517145063557)) (node (lf 4228259887) (lf 123710025195735) (lf 1753174) (lf 4228259887)))) (node (node (node (lf 4630814725) (lf 62125695672361) (lf 15504023779) (lf 4630814725)) (node (lf 79724190736521) (lf 12550824091) (lf 132507192107185) (lf 79724190736521)) (node (lf 13745371906056) (lf 7315628109) (lf 3293443) (lf 13745371906056)) (node (lf 10847144912193109417990) (lf 1761367) (lf 3342687) (lf 10847144912193109417990))) (node (node (lf 4765048839) (lf 16174686353) (lf 60480052543526) (lf 4765048839)) (node (lf 1220629) (lf 1556656) (lf 2023603) (lf 1220629)) (node (lf 10335977612) (lf 7449731087) (lf 3277089) (lf 10335977612)) (node (lf 22542538801160) (lf 123709622509721) (lf 3252619) (lf 22542538801160))) (node (node (lf 22541666164741) (lf 33538661720085) (lf 136904835915945) (lf 22541666164741)) (node (lf 1237015) (lf 5302181895) (lf 141303956283625) (lf 1237015)) (node (lf 24741763391493) (lf 6510223437) (lf 3178801) (lf 24741763391493)) (node (lf 3288703013) (lf 15101305051) (lf 123156577386536) (lf 3288703013))) (node (node (lf 1207006484530044932) (lf 30239925518358) (lf 62129856897103) (lf 1207006484530044932)) (node (lf 14429659287) (lf 5369282628) (lf 7449862207) (lf 14429659287)) (node (lf 125906229502117) (lf 1728595) (lf 3211591) (lf 125906229502117)) (node (lf 7449468967) (lf 14967070935) (lf 1835104) (lf 7449468967)))) (node (node (node (lf 11074117765) (lf 11879702697) (lf 55531914428452) (lf 11074117765)) (node (lf 936845489248256140) (lf 173726931255340) (lf 1007699) (lf 936845489248256140)) (node (lf 84122707067016) (lf 15906513101) (lf 3178765) (lf 84122707067016)) (node (lf 127004935774343) (lf 47834259308566) (lf 3342691) (lf 127004935774343))) (node (node (lf 11208302727) (lf 3557187603) (lf 127008828350631) (lf 11208302727)) (node (lf 29138736029701) (lf 1613893) (lf 1728691) (lf 29138736029701)) (node (lf 12819062927) (lf 16040730831) (lf 3227941) (lf 12819062927)) (node (lf 1044931881915957412) (lf 123159866687640) (lf 92368640737296) (lf 1044931881915957412))) (node (node (lf 2751602697) (lf 32988905898004) (lf 136905372803241) (lf 2751602697)) (node (lf 47830433718279) (lf 56630687948871) (lf 1153058410315284712) (lf 47830433718279)) (node (lf 55528088969221) (lf 6510223377) (lf 3326257) (lf 55528088969221)) (node (lf 7315234853) (lf 53332690034775) (lf 1474612) (lf 7315234853))) (node (node (lf 918828891648401540) (lf 1107989974220161190) (lf 7449927759) (lf 918828891648401540)) (node (lf 12282159251) (lf 647245) (lf 7382745150) (lf 12282159251)) (node (lf 1026915284316102788) (lf 5839151123) (lf 3162443) (lf 1026915284316102788)) (node (lf 12819243183) (lf 53332690051105) (lf 131956831289446) (lf 12819243183))))) (node (node (node (node (lf 1204359) (lf 12819226767) (lf 53332622835744) (lf 1204359)) (node (lf 13892722831) (lf 1531963) (lf 131957436235950) (lf 13892722831)) (node (lf 14429905047) (lf 14631420108) (lf 141303889133792) (lf 14429905047)) (node (lf 30239321546759) (lf 6241804309) (lf 3342667) (lf 30239321546759))) (node (node (lf 1105927) (lf 11879686313) (lf 9003056068993060733092) (lf 1105927)) (node (lf 3422740499) (lf 12819325111) (lf 67076786634802) (lf 3422740499)) (node (lf 155037179789339) (lf 5436465223) (lf 3227927) (lf 155037179789339)) (node (lf 1035927981531652230) (lf 9076798002144061571270) (lf 3342701) (lf 1035927981531652230))) (node (node (lf 13355901063) (lf 12550840499) (lf 9076843046387410583718) (lf 13355901063)) (node (lf 10268876947) (lf 5167947781) (lf 16712130791) (lf 10268876947)) (node (lf 122058542596238) (lf 16040845519) (lf 3227943) (lf 122058542596238)) (node (lf 483373) (lf 8255168603) (lf 1179664) (lf 483373))) (node (node (lf 92919001325703) (lf 1098977826827436180) (lf 1639371844329504812) (lf 92919001325703)) (node (lf 10256777027746147745798) (lf 127008023044231) (lf 2056315) (lf 10256777027746147745798)) (node (lf 10773348927599370608644) (lf 132505178595473) (lf 3309885) (lf 10773348927599370608644)) (node (lf 15906218149) (lf 6376087639) (lf 1490998) (lf 15906218149)))) (node (node (node (lf 4630585349) (lf 26941189333009) (lf 1153045214430691536) (lf 4630585349)) (node (lf 2951623176328392572936) (lf 4228341811) (lf 62129789829168) (lf 2951623176328392572936)) (node (lf 13745439023113) (lf 7315529805) (lf 3227907) (lf 13745439023113)) (node (lf 56628540137479) (lf 6174687252) (lf 3211615) (lf 56628540137479))) (node (node (lf 1543626759) (lf 16174686381) (lf 61029808365607) (lf 1543626759)) (node (lf 12013756563) (lf 1564847) (lf 2007219) (lf 12013756563)) (node (lf 12550627475) (lf 7449731143) (lf 3178785) (lf 12550627475)) (node (lf 26940786663433) (lf 9076798002144061472918) (lf 3285391) (lf 26940786663433))) (node (node (lf 22541666164743) (lf 12550824083) (lf 136904835916005) (lf 22541666164743)) (node (lf 12147957909) (lf 1630279) (lf 16577781943) (lf 12147957909)) (node (lf 158336117121040) (lf 6510223439) (lf 3195179) (lf 158336117121040)) (node (lf 1532077) (lf 6510321755) (lf 131951596797976) (lf 1532077))) (node (node (lf 92919001391241) (lf 34638307581975) (lf 131957301805228) (lf 92919001391241)) (node (lf 100615582834835) (lf 4765294601) (lf 16846110906) (lf 100615582834835)) (node (lf 125906229469349) (lf 1080987069898670284) (lf 3277119) (lf 125906229469349)) (node (lf 7449485359) (lf 15101321435) (lf 125359358771296) (lf 7449485359)))) (node (node (node (lf 10000343173) (lf 62125695639569) (lf 1876069) (lf 10000343173)) (node (lf 97316511015053) (lf 16845856923) (lf 141303419347121) (lf 97316511015053)) (node (lf 17593863946248) (lf 6241755149) (lf 3326211) (lf 17593863946248)) (node (lf 127005338443943) (lf 52232641372183) (lf 3162467) (lf 127005338443943))) (node (node (lf 2582715319200744800263) (lf 1466419) (lf 56631426072614) (lf 2582715319200744800263)) (node (lf 29138736029715) (lf 2097342) (lf 2056419) (lf 29138736029715)) (node (lf 14765211796) (lf 4058707078566841466894) (lf 3293473) (lf 14765211796)) (node (lf 26391030841352) (lf 136903762043033) (lf 3187075) (lf 26391030841352))) (node (node (lf 1677795333) (lf 32988906012708) (lf 136905372803301) (lf 1677795333)) (node (lf 30238247673875) (lf 6912925767) (lf 136905641238745) (lf 30238247673875)) (node (lf 55528357437477) (lf 7583965261) (lf 3211569) (lf 55528357437477)) (node (lf 4094042157) (lf 15101305037) (lf 131952670539816) (lf 4094042157))) (node (node (lf 9731940485) (lf 34088551759894) (lf 62129856897071) (lf 9731940485)) (node (lf 100615582834823) (lf 4698177544) (lf 8188182622) (lf 100615582834823)) (node (lf 125905692565637) (lf 712787) (lf 3227975) (lf 125905692565637)) (node (lf 4228243471) (lf 14967038159) (lf 126459138850916) (lf 4228243471)))) (node (node (node (lf 13221601413) (lf 97318524493969) (lf 59380406452260) (lf 13221601413)) (node (lf 936845489248256136) (lf 1564735) (lf 1007667) (lf 936845489248256136)) (node (lf 118757524684948) (lf 15906480325) (lf 3211535) (lf 118757524684948)) (node (lf 127005875364007) (lf 51682885550102) (lf 3178861) (lf 127005875364007))) (node (node (lf 13355786375) (lf 3959873587) (lf 131407143297191) (lf 13355786375)) (node (lf 1677893637) (lf 630853) (lf 9224480056518695862450) (lf 1677893637)) (node (lf 104463940632718) (lf 14027448463) (lf 3309861) (lf 104463940632718)) (node (lf 1044928033423917192) (lf 136354476007576) (lf 123154966773776) (lf 1044928033423917192))) (node (node (lf 2751668233) (lf 99517749035156) (lf 1117024664621465768) (lf 2751668233)) (node (lf 47832447000599) (lf 56630687883271) (lf 1153058410315284696) (lf 47832447000599)) (node (lf 55528894341157) (lf 7583965201) (lf 3227955) (lf 55528894341157)) (node (lf 7315365933) (lf 6510338139) (lf 123157516910646) (lf 7315365933))) (node (node (lf 1216014783430647814) (lf 1107989974220161174) (lf 7449927727) (lf 1216014783430647814)) (node (lf 14429642899) (lf 181425459019852) (lf 141303956250849) (lf 14429642899)) (node (lf 1026919682631049348) (lf 14698602707) (lf 3195211) (lf 1026919682631049348)) (node (lf 16040468655) (lf 53332689952801) (lf 1884262) (lf 16040468655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0a302c2d70731 0x44a13dc27b096a 0x12bc13442838182 0x34c0b9825f84be) (w 0x9a6122827e82e7 0x181e069816d04bd 0x13ea304c3770735 0x30412c460b893a)) (q (w 0x10aa307c2390c1b 0x9c2212c4250956 0x5940e582a30306 0x142c288853b0aa2) (w 0x10ae00185090a1e 0x184625a84bb0885 0x9ca309c47309f1 0x8e41394615893e))) (q (q (w 0x18661bb838e8c2f 0xea61d484b3075d 0x17d21d7c4c30c05 0xabc0e9461b8a06) (w 0x12a427142af8552 0x16e42bf44e389ca 0x1876250841c89cb 0xeaa30fc4d104fd)) (q (w 0x127427b462187e2 0xddc1c846238732 0x189e29280e48c4b 0x39a314c4b504c5) (w 0x33c08e45258a4a 0x18b611381d28c57 0x2c317c23904b5 0x7cc1384631801a)))) (q (q (q (w 0x8cc15d463383ee 0x18de26185dc8c6b 0xbfc2a985930b09 0x132426f46398396) (w 0x18f626584de8c77 0x188a31fc24904c5 0x9ea198c331066a 0x1072311c2ad0332)) (q (w 0x16d429346418946 0x190e23984fc8a4f 0x74a295c5190a55 0x133c224464583c2) (w 0xfc41d446478336 0x192e27484fa8c93 0x193625984bd0501 0xe42327c49f09f5))) (q (q (w 0x154c0e54651894a 0x194e26882808aa7 0x48a32ac04d0245 0x4cc04c4657819a) (w 0x196618f846e8267 0xe62276c4ed097d 0x129412c465b87c6 0x197e2da850e8cbb)) (q (w 0x11ba330c0030aa2 0x198e210842703ce 0x11bc0f181e70385 0xc32f85808ccb) (w 0xb041c6465f85fe 0x19a61bb865a8ccf 0x9c2335c4a304e1 0x56c20e466d8472))))) (q (q (q (q (w 0x145e28c85168cdf 0xbfc28e85b70af9 0x125c32c451980ea 0x108c0e1842703c6) (w 0x128420c449782de 0xb0417a4659871a 0x19ce12282628ce3 0x19d60a383a509c1)) (q (w 0x74a31fc0cb0c7d 0xd6c20146778496 0x19ee26184dc8cf3 0x137233ec15b083d) (w 0xa9c15b467f898e 0xddc1cc468183a6 0x1a161ad84088d07 0xbe2343c0df073d))) (q (q (w 0xd84203468980be 0x1a3616083928d17 0x143e288850f0005 0x138a288c4c10841) (w 0x12941c7468f877a 0x6040da469184b6 0x130426e469380be 0x1a5e16082f68d2b)) (q (w 0x45a34cc12b0285 0xdfc276469b80b2 0x1a7602f82f689db 0x9fa34fc2c10bc1) (w 0x98233bc19f0cee 0x65c0e946a1848a 0x1a961ad82f88d47 0x4ac09c46a780be)))) (q (q (q (w 0x1aae060862e8d53 0x1a82330c6610395 0xd6c17a46ad82ea 0x15462a881ca8d5f) (w 0x19922c0c58105fd 0xc7c16686658036 0x1ac62608423084e 0x96a359c02104c5)) (q (w 0x2bc12846b58182 0x94603b813a815f 0xa35bc3d10719 0x6d2284c50b0a12) (w 0x30408c450b80be 0xaea35cc05f0c6e 0x5242e386bb846a 0x18d42ec46bd8a02))) (q (q (w 0x18d628086bd0d72 0x68c10182010ce9 0x131c31a84dc8ceb 0x18d630085010876) (w 0xd6c35cc6710bf5 0xabc09881428d7b 0x5c40b5800903a6 0x12416786bd0d62)) (q (w 0x18d4245843d0876 0x13841d283a3032e 0xe8c33a843b098e 0x10ec02484c709c2) (w 0x4c426086b88263 0x4c631a835b059e 0x130431b815b0bf5 0x10f615682b4832f)))))) (q (q (q (q (q (w 0x4c40cd86a70bb1 0x4c62e982cf0c6a 0x46231ac0b504c5 0x83415a467580be) (w 0x1ae606f839c8d63 0xb3c334c6690bd9 0x45a098c1310d7b 0x15b415246bf81b6)) (q (w 0x1b0611c82748adb 0x9d2361c35b080d 0x1b1606f839d094a 0xeaa363c0bd0231) (w 0x1e404e46c987b6 0x1b3628086008d97 0x19a204dc0690135 0x131c16784e1076e))) (q (q (w 0x138a334c1310876 0x4c421d86bd076e 0x19c41ad86cc8263 0x4c426085fb059e) (w 0xa5425f41318cd2 0x13942c74297852e 0x1dc04d443b85fe 0x96c251841a8137)) (q (w 0x19a602f81b689cb 0x18ea35ec2e30779 0x5d4157463b8766 0x1b3e23984f68d9b) (w 0x131c2278415088d 0x130c281863a8da3 0x91435986a08da7 0x1b5620884348d67)))) (q (q (q (w 0x73c123817d04c1 0x11c02482808daf 0x1b6e0a8825e8db3 0x10da36ec3430911) (w 0x62421c46df8942 0x1b8e23986d48dc3 0x1a02372c4730865 0x88e15d822f0446)) (q (w 0xaba340c473091d 0x1b9e15b82bb045e 0x102a374c3f10819 0x5c08f46eb87aa) (w 0x130427046ed8242 0x1bc6263844f0ddf 0xbea379c0cf04bd 0x1bde02e86f586be))) (q (q (w 0xadc15d822d055d 0x1b7e36f839c8df3 0xa6237dc2a703a5 0x6412f42998256) (w 0x2d436d46fd802e 0x1bfe16b839c8db7 0x1912380c0b504bd 0x112c22f41fd83fa)) (q (w 0x12ac25d82608c8b 0x145e28b80028e07 0x105422684cd088d 0x1c1e0f184288e0b) (w 0xa02384c05d05f5 0x5e4132470b8342 0x81413e470d898a 0x1c4626782688e1f))))) (q (q (q (q (w 0x1c4e0c0829f04f5 0xac413d8203028d 0x1c5620884368563 0x1c5e26185030c79) (w 0x1c662e382170c01 0x1c6e01e80410131 0x1102022c04504f9 0xab413d471d882a)) (q (w 0x1c8616085fa8e3f 0x1c8e00e81e502f9 0x2ba392c4cb04d1 0x33c13140af852a) (w 0x188e0818622852b 0xcc233bc4cf0ced 0x130c24b433187d2 0x145628a8002892f))) (q (q (w 0xa286c50d0005 0x15340e540038a26 0x72e2a781ca8a27 0x90a2a6c55f0485) (w 0x15f417f42438ac2 0x157e2bf82fe8a9f 0xbfa2b0c58305fd 0x161c17f457d8b0a)) (q (w 0x15fe2cc841285ff 0x104a2c1c59d0825 0x165c20945858b36 0x15ae2db856a8827) (w 0x16a22a1c5b70a85 0x16dc28945878b6e 0x153e2db854e8a27 0x1682209c5b70825)))) (q (q (q (w 0x16e428645978b72 0x72e2dc81ca8a1b 0x14f22afc5b90abd 0x16d42a3453d8b6a) (w 0x15de2da85768a8f 0x15fa2a6c5b50a99 0x16bc2ac457f8b6a 0xe2d780028ab3)) (q (w 0x14da2b0c5af0ac1 0x164c2bc45378b26 0x16462c985908af3 0x15f228ac5930a29) (w 0x15cc2b8457d8b26 0x15062b985408ae3 0x152a296c5730a59 0x15cc2b4454b8ae6))) (q (q (w 0x14e62b985388ad3 0x1aca2aec5730ab9 0x19dc13d45738986 0x125e22d84968b27) (w 0x95a272c15b09c9 0x19822ccc15b0c82 0x222cdc23d0476 0x6e2077c0f701de)) (q (w 0x111a0cbc19700ba 0x9622cec19b099e 0xc4c31c45a18472 0xc4e20d841d03b2) (w 0xe7c1be82d90a1d 0xd7c249437d8736 0x88411686fa8737 0x9ca1cfc2bb056e))))))) (q (q (q (q (q (q (w 0x8413045a9846e 0x16be36b82470043 0x16d612f87230275 0x16de1bd83790cbd) (w 0x17c2dcc35b05f5 0x54420e46418e42 0xe3405a84a104be 0x194412c46778726)) (q (w 0x91c2d782628ca3 0x8b411081d28b5f 0x1ace06b850e8443 0x104423981890869) (w 0x1bee1ef864a8daf 0x1c8e08a81af04ed 0x197a393c2470531 0x8fc330472981ae))) (q (q (w 0xe0407f80b28cc3 0x1cae06581290492 0x3ac396c0030a51 0x4342d482668e5f) (w 0x16942344267816a 0x36c28b45a58afa 0x46408b80bf0172 0x1cc612082728b53)) (q (w 0xab413f473381ae 0x91439bc1070e6b 0xf3c1c6473989a2 0xf3c1ef84048e77) (w 0x1cfe02f81b88e7b 0x9c2372c4110dc9 0xb0417d4741893e 0x61c330474380be)))) (q (q (q (w 0x1c8c13b8273017e 0xd6420446618e66 0x1ace06d86b28e47 0x72a3a2c0b90a1d) (w 0x86c33085570542 0x7bc27c466183b2 0x7bc27e474783da 0xc40da474983da)) (q (w 0x155a3a5c04f022e 0x165e10d84670b2e 0x19623a6c1d9061e 0x1d243a6874f8582) (w 0x1d463a183ff0292 0x167e2a7859f08cd 0x199a3a9c1d9061e 0x1014194875306f2))) (q (q (w 0x19043a8874f0812 0x1d460ec859e8e9f 0x7b40f587410e8d 0x1d4e28985548e83) (w 0xa8413847558436 0x6bc13a4757847e 0x4c08c4759822e 0x3ac29582fe8eb7)) (q (w 0x15342a840eb8e96 0x7ac13b454d851e 0xcc21b475d83da 0x15405f8118886f) (w 0x1d86208841a8ebf 0x1d6a3b1c3330865 0xc421b475b80aa 0x128c3a6841a886f))))) (q (q (q (q (w 0x45c3ac875d0362 0x1d9620884188ebb 0x4623b3c1950a15 0x5440d887018e02) (w 0x71c18a859e8ed3 0x107a189c3130836 0x16023b5c311062a 0xa9427c47458e8a)) (q (w 0x1d1c10d8481038e 0x126c2b7855d0b62 0x106c2b082ff0afa 0x1da43b587510ec2) (w 0x15761f283c107fa 0xbc04783170a31 0xbe052815d0e5e 0x294017876b01d5))) (q (q (w 0x16410981170232 0xfec1e083e50aba 0x2e4284402f87fa 0x120419a832f006e) (w 0x4541c384a70822 0x35413440378b0e 0x13dc14f828f006e 0x1d542aa84eb09f6)) (q (w 0x6c40d5815d0436 0xde3a484d103aa 0x9f2075c1d90b2d 0xa7c349824509a2) (w 0x3ac20d849b09f6 0x19040a480370ed6 0x104424040378e92 0x13dc2a6832b094e)))) (q (q (q (w 0x2942c3838709f6 0x45c08c855509d6 0x7540d8821b0eaa 0x1d9a109c74904a6) (w 0xcac24085b30a96 0x1d8420d849b09ee 0x1d243a682130e96 0x1643804213880e)) (q (w 0x13ec24d8312866b 0x604142829f0df6 0x35419a8151036a 0x84c02c8353022e) (w 0xbc3a48037080e 0x1d3c2f384d1048a 0x35c286402f8c82 0x45c2ab803781b6))) (q (q (w 0x7540d8815d0436 0x1d6c39487588427 0x1d4420d841f0946 0x1d2142c74b0ed6) (w 0x147403f808f062e 0x35c28685090a3e 0x574109811701b6 0xf9414281d50362)) (q (w 0x23e1fe83fb0782 0x128c1c586610831 0x6ac0d8811504ea 0x57410d8557006e) (w 0xb8417c403783aa 0x6c624085b10af2 0x61c0d8832f05f1 0x6d20d7c275035e)))))) (q (q (q (q (q (w 0x13dc0d7811104de 0x106c251849b09f6 0xdc3b580eb0ec2 0xde3a081490802) (w 0x13dc2d6832b0901 0x35c24d875b0a1e 0x1d8420d841f0e96 0x1d043a682130eba)) (q (w 0x23c01b840706ba 0x1d3c320802f0e82 0xde27584fa805f 0xbfa047c3150831) (w 0x13da075c3cf07a2 0x6be1f284070656 0x17ea0d8c04f0d7d 0x440da402f805e))) (q (q (w 0xa161aa82fe8427 0xc4e0ae80550371 0x2d412f81510371 0xcae017805f0232) (w 0x1d0a19ac29f09f5 0x1962195c32b0802 0x197a187c30b061e 0xdec187834f006a)) (q (w 0xe343a182f706f2 0xe1e160805f036e 0xe1a20dc4eb09f1 0x17ec017832b0626) (w 0x12140cf8442805f 0xbe01785ec8627 0xe32195c3750719 0x104420e438786f2)))) (q (q (q (w 0x146630e838c890b 0x147e1f283df0af9 0x15361f283df0b01 0xbda2aac3790e75) (w 0xb0433b4557859e 0x15be37c85c08abb 0x111c22082050345 0x8601082628af3)) (q (w 0x2722c3c3810011 0x1222112c225010a 0xcb4203433d867a 0x138a2cbc34f05ea) (w 0x81c04645ad8a02 0x1c2a046c1430282 0x3d43104207899e 0x10fc0d245b1876a))) (q (q (w 0xbaa30ec049040a 0xe041d683ab0682 0xb4c21946418992 0x5d4211447588ea) (w 0x4c4221465988da 0x105421146618882 0x1a4e1bb86048cef 0x1c0622784150a21)) (q (w 0x22385c2090e1d 0x22081c0fd0206 0x684368470f8196 0x132c02287248da3) (w 0x10543304045848a 0x1372392c4c7089e 0x145a394c4c7089e 0xdf439dc0d901ba))))) (q (q (q (q (w 0xcda1bec58105fe 0xcc623c82d10662 0x160219bc2210575 0xb0420e47418a7a) (w 0xad23a6c4110e97 0x16c37a474f8442 0x1c36069870c80b7 0xe3a387c0d30e1d)) (q (w 0x12fa1e2c3c1078a 0x195a3a8c4c1082a 0x5bc12f465780da 0x1d6e02682f68eb3) (w 0x18823aec4cd0759 0x1bc08e46218766 0x1da626384da8ecf 0x1da23b6c239094d))) (q (q (w 0xfc0904769889e 0x41417283a88edf 0x1dce08283b08ee3 0x13241d984ff09b5) (w 0x1a2e0a4868a8eeb 0x109a3bbc2af0569 0x11542704779882a 0x1df6067811e8ef7)) (q (w 0xdb43bfc07b0141 0x1e0e280867a8f03 0x6da3c2c0cf026d 0xdfc1d547878302) (w 0xd043b782ea8f13 0x4721a0c3ad0756 0xcd413d476f816a 0x16b622985ac866b)))) (q (q (q (w 0x161a3c5c19b0501 0x13341d483ab05ce 0x7fe0ff84888b0f 0x9f2316c21d0c59) (w 0xf0417f478d899e 0xa8c31c478f862a 0x940bd47918542 0x1e5620a859c8f27)) (q (w 0x1e5e05d80c30a2d 0x1e522cdc59b04b1 0xd41ce479588a2 0x18223ccc0e304ea) (w 0xddc37f479b87c6 0x1e7e02c81188f3b 0xba23d0c31f0599 0x4723d1c4430686))) (q (q (w 0x9f23d2c0f700ce 0x132c27047a78496 0x1c8e1e887228f53 0x103a343c2d70d0d) (w 0x13a4253433b8676 0xc5418684928f57 0x4b427784be8f5b 0x1982057c297015e)) (q (w 0x13243104297898e 0x198626387508c43 0xcc2320c0070c81 0xc041b8433187d2) (w 0x12c4224437186e6 0xc341874373888a 0x11161f18604861f 0x18ba198c3510661)))))))) (q (q (q (q (q (q (q (w 0x1044337444982b6 0x1ebe2c184a68ea3 0x199a0b0c16104b5 0x132c26e47b186ee) (w 0x1ed60c482748f67 0x4523dbc0df0c11 0x1eee06f87b980be 0x1ef6144828b04e1)) (q (w 0x7bc0f6866b0869 0x1efe06f81148cd7 0x11cc1ce80310871 0x15f428b858505b2) (w 0xcc6250833105fe 0xe6406c82dd0cbd 0x90413a47c18c12 0x148c06247c381c2))) (q (q (w 0x7540b340c58a12 0xd6c1ae85c48a47 0xcee19d840a8f8b 0x1f1e0f581f50921) (w 0x123424881d90b49 0x9c401880e68f93 0xfc1d447cb84e6 0xf9c27b47cd8076)) (q (w 0x185427c47cf89d2 0xb1e16383908c2b 0x1012306c23b0c19 0x1ea23e8c407061a) (w 0x1bc2e147d388b6 0x33400445c38b9a 0x15240c947d5818e 0x184414045498a2a)))) (q (q (q (w 0x66c22884428faf 0xd742e347d9882a 0x59428a853e8fb7 0x1f7e1ad84908fbb) (w 0x1bf43f0c2490011 0x128c21a47e384c2 0x640de47e584ea 0x3ec13f47e78382)) (q (w 0x107a259c4bd0966 0x956160839104aa 0x1fa61f482d10731 0xb5c16c87970b05) (w 0x189e28686268fd7 0x111a3f6c15f04ad 0x1fbe266819d05ce 0x1602052c0a50189))) (q (q (w 0x197a062c3e107ba 0x133c3c543dd857e 0x1fc601f82e88f17 0x1fce22180490881) (w 0xa023b9c2e70ee5 0x62413847f581f6 0x2ac09147f78472 0x11cc3ef47f98242)) (q (w 0x1ff60c481b68ff7 0x138a3ffc0c10229 0x8c16648018766 0x201628182b69007) (w 0x108621187930841 0xe723c9c4f3094d 0x35437f48078c4e 0x58e00881629013))))) (q (q (q (q (w 0x9f2405c0f50239 0x145c2bd480d895e 0x203e16087508af7 0x1b7a292c50d0a49) (w 0x98236fc2df01c6 0x189a408c4a9096a 0xb041c848138176 0x189240bc0c1102b)) (q (w 0xe541de46258582 0x3d437685869033 0x206e03181208b0f 0x44a021c04305d5) (w 0x60436a481d81ae 0x1d563ab8754903f 0x1d5e1f2847d09ed 0x208606082c10ca1))) (q (q (w 0x452411c23d0e5d 0x209e06c88258172 0x5760ae82c90839 0xb7e0c582df0e29) (w 0x53a38ac3e905fd 0x129a29cc2ff0a72 0x62428548298482 0x20ae23c84908a17)) (q (w 0x17c17d482d8652 0x20c60f881b6905f 0x15862b0858b07a5 0xc442b0458b87d2) (w 0x20d61e884089067 0xbd2148c291024d 0x95a41bc329065a 0x126c21a483983aa)))) (q (q (q (w 0x20f623986cf1077 0x20fe28985630535 0x124a396c72d0f95 0x30c287484183be) (w 0x21160a8862e9087 0x292423c035036d 0x18241cc80a58066 0xf041c3484986ee)) (q (w 0xb14047838c870f 0x1f0416e8762811f 0xb761bb850f0b02 0x145c1ce804f108d) (w 0xf043a247638e76 0x1d0c33382d9061e 0xc3e19680bf06ee 0xe32333c3e705fd))) (q (q (w 0x8343c347c1858a 0x179c21e82ad04f6 0x90c147864e8f0f 0x94c1c783c3094e) (w 0xddc208860901b2 0xa3c0878786851f 0x574047851505ba 0x36406a83770822)) (q (w 0x20c2147c60901ba 0xab413448318e92 0x211e2ff85e7099e 0x6d40dc81eb0329) (w 0x35414788469097 0xff429c428f8c12 0xe740898059065a 0xf1416e80d9104e)))))) (q (q (q (q (q (w 0x57416f828f071e 0x1661bb8411011e 0x16405c83e705b9 0x104416f815d011e) (w 0x45202cc28f06ee 0xd40da408f809e 0x374027839d006b 0x1514087884a809f)) (q (w 0x13c187850d073a 0x1b6c05c80bf06ee 0x16614780590c4a 0xddc35c830f0c49) (w 0x176402c80df0c12 0x59c0e3824280b3 0x14fc1e1884b094e 0x17c168837d0a8a))) (q (q (w 0x1cec28685150b06 0xe6406e80d901be 0xb5c161815d8622 0xe64129838f0722) (w 0x652121c60906ee 0x148c0b381b7038a 0x14fc34981679096 0x94c28685450a2a)) (q (w 0x16412180bf021e 0x182406e80d901be 0xe6416b815c832b 0x71638f85e682bb) (w 0x1cec344832905fd 0x6040e24243872e 0x90c0078015036a 0x6541e280d501be)))) (q (q (q (w 0xddc1c783910622 0x3543c341c58f72 0xa3e0e2810f01be 0x1d8c28b8523009d) (w 0x14fc0b3404f8a82 0xb7628685150a8a 0x6d216fc2bf05fd 0xc3e0c487fd0a46)) (q (w 0x20bc186858d07a5 0x2e4027838b0782 0x14e61bb8253017e 0x14e41c682bf0ccd) (w 0x2e4027839d065a 0x13e1bb8253017e 0x148e0da8523036d 0x71414783e3009d))) (q (q (w 0x452027c059032a 0x4fa02cc39d05de 0x1641c841958256 0x13c2ec405986ee) (w 0x6dc0f98090809f 0x129c11d8553041e 0xf4c03a814f0786 0xbb42c2884b02a6)) (q (w 0x574177811905ae 0x163428a80df0c4a 0x14342a285310e76 0xe6406c85090a3a) (w 0xe44188860901ba 0x177203ac377071e 0x1d603a80918182 0x97411d81d7107d))))) (q (q (q (q (w 0x6e40f585dd0d6a 0x1541c88015036a 0x13c1bb8075017e 0xf14121805880eb) (w 0xddc1c783910622 0xf9c38a415d80ea 0x13c048815c838b 0x7ce02785dc82bb)) (q (w 0xccc2a284331095 0x6e40f586390396 0x128c11d81d7036a 0x6e40f986b504ba) (w 0x4541888015072e 0xe3c1c883c50f7e 0x57400080bf00aa 0xbfa02ac37700ea))) (q (q (w 0x20fa03ac73b05a2 0x6e411d81d703d6 0x5435a825d036a 0xf3c1e882ef00ea) (w 0x1774060838f0722 0xf8c1bb86090732 0x1764027c04f00aa 0x1d611f855280ab)) (q (w 0x59a0aec0cf0b69 0x153c2c0853b0a8e 0x129c136852283e7 0x14ec2a58166841f) (w 0x7ca0b3c4130b06 0x29c0b384a70786 0xf0c10740a785ba 0x197a0b3c5830a7e)))) (q (q (q (w 0x12320f9c2c305a2 0x29a107c21508d2 0xc441bb82c305a2 0xe6434982ef0066) (w 0x59a053c60906ee 0xb0c0f985170a2a 0x38416b82ef06ee 0xe6405383110066)) (q (w 0xe3c1c8860906ee 0x190a053c62506ee 0x111a0b3c83d0e26 0xaac0e942438342) (w 0xaae13f828f854e 0x83e197820f0921 0x6e2109c00b0425 0x19ca008c00b0022))) (q (q (w 0x1b3415a42dd898a 0x8342e9825f02ba 0x2d402a88490022 0x4612980a7079a) (w 0xe341cc80130149 0x29c02a83770c12 0x6da008c01104a6 0x204a052c18105de)) (q (w 0x13a417f40a78186 0xcce27e84fb065e 0x10ac0f982a10c95 0x384317815b02a6) (w 0x18241cc80330472 0xddc1c783910622 0x7cc3f587aa8787 0x2ec1bb82c1057e))))))) (q (q (q (q (q (q (w 0x18bc0ac83c28827 0xde15080368787 0x56c11c81530855 0x4600885dc8857) (w 0xad413d820d0149 0x182406a85e7055a 0x29c1bb83910732 0x18241bb83990066)) (q (w 0x12e040804a814b 0x4ec09480770012 0xe342e383cd026e 0x1340c082ef00ba) (w 0xa6c0eb81b90366 0x159401b842b04ae 0xf0c05a80c30a1e 0x44052823901c2))) (q (q (w 0x3541cc82cf0066 0x4602a83770c12 0x296275828909f5 0xf4c2c482d10a9d) (w 0x15f42c241b38622 0xbbe2c284a684af 0xf0e06181590c5d 0x7ca03fc1f700fd)) (q (w 0xd20fbc2bf05b2 0xa40da4035805a 0xd601a839d0062 0x11a617f876b0f81) (w 0x17d4251c5050445 0x14761f185e70c02 0x1e5c1f383e908d1 0x147628e801088d3)))) (q (q (q (w 0x20b41e087ad0ac1 0x10a40f182b48a73 0x6da0f1c391057a 0x47402680690e32) (w 0x240bb81e3016a 0x164c13f84af049a 0x80c0d28415099e 0x9ec0a381810082)) (q (w 0x17ec2f380f3055a 0xf6c02a83770ba6 0x5de28e848b0022 0xb243c7823d0a2d) (w 0xe3c1c884e504b6 0xcb440341a582b6 0x96c0d282c9047a 0x11a40ad83770722))) (q (q (w 0xddc0bb815b006a 0x142201ac01100aa 0x6cc2c4839d01c2 0x2a202ac31107a6) (w 0xf8c02a41a581c2 0xf0c1c78391078a 0x1561bb82390f32 0x1e5c1f383e905bd)) (q (w 0x62427987ae83c7 0xbd2101c27504e6 0xf4c1868203072e 0x16340f1838d0782) (w 0x1e6400880550f2e 0xf8c01a83770472 0xf041e940558022 0xb140e241e38ed6))))) (q (q (q (q (w 0x56c1bb81e3071a 0x1f020e2c7970b1a 0x7141f080c501d6 0x18bc05d87970a1e) (w 0xf0c3cc805502b6 0x441bb80350472 0xca401482f8806b 0x3941ce4055873a)) (q (w 0xc17f8529065a 0x2ec06183770f2e 0x3961f18010818b 0x716278847305dd) (w 0xe7202ac32d00a9 0xb6402985230062 0x402a857d0a7e 0x15607087308003))) (q (q (w 0x162a0f1c2410f26 0xe3c1c883c50622 0xc3417a420386ee 0x3960d480e48483) (w 0xe72162c1a902ed 0x78a071c0e305b2 0xbfc2c085170afe 0xddc1f383e90002)) (q (w 0xb140d48011006a 0x1582000c2bf0026 0x441bb838d0782 0x8843bb41e38352) (w 0x4ac00e81e500fa 0x17743c2813b04be 0x13c2e981e30612 0x39405a81a9006a)))) (q (q (q (w 0xddc000838d079a 0x60d4801107d2 0x47200ec5050dcd 0x14ec291804d1012) (w 0x1f0c10986df0a12 0x40bb85d30312 0x13c01a8377016a 0xf8c10140018352)) (q (w 0x60d480110002 0x5742e940118f62 0x400883cd082e 0xd42ee81a9009e) (w 0x3041c740018352 0xd611c87988023 0x11b4211404f8f2e 0x1092072c45902d6))) (q (q (w 0x57622c816b08da 0x5ae157862d0569 0x13a0bbc4a90c51 0x11443bc404f86ee) (w 0x80e218819283c7 0xb162e780c10bb5 0x78a164c0c10b95 0x6920f1c4c502de)) (q (w 0x5428780550522 0x8e4027825b0722 0x1562968377006a 0x129a0d2c0df00b1) (w 0x5bc35042038406 0x5a41554291898a 0xe42155c25f02ee 0xcc05342df8622)))))) (q (q (q (q (q (w 0x4da177c399014f 0x1e542f743298252 0xdac18343d38be2 0x10c623b849087c3) (w 0x1762234c1f10325 0xc9c17f44e58002 0x101c39e87d10e76 0x174c1f1810d017e)) (q (w 0xddc32d83e30c12 0xb0c1be85d2821b 0xe4418883e30fd2 0xddc086838f079e) (w 0x14160cd878c821b 0x4dc0b5c12b02d5 0xc8c118807c8a3b 0xabc28e8135056a))) (q (q (w 0x97c0b4816d02d6 0x14e20b5c0b500fb 0x180421e8619041a 0x5ac2fa85e70946) (w 0x174c0d284e5021a 0x5ae2ee84e502d6 0x9d427982a30405 0x1edc2e9416d84e6)) (q (w 0x3540b38846834b 0x179c25186010c12 0x6940b5810d0bea 0x1f2086c5dd02d6) (w 0x434272807d819e 0xaec11382ae819f 0x33c2ee410d856e 0x59e0fa8192819f)))) (q (q (q (w 0xb0c1c8800b05ed 0x69616183dc82d7 0x80e05c80bf0a2d 0xc8e2e687950b95) (w 0xbda1eec47b09f1 0xb6616c839d0052 0x1eaa0c8c1910da9 0x1b743ec42f78b06)) (q (w 0x47228ec4cf0f2a 0xc3417d804d01e6 0xb641c880b5018a 0x42c1f380cf06ee) (w 0xb6606085d2818b 0x14e606783770722 0xe3429c80c50bcd 0x1a640e940c586ee))) (q (q (w 0xf8c4194539851e 0x153e06283e907ce 0x574094828f0285 0x3cc15e87210012) (w 0x57603686010f4a 0x10dc2e0851d0b85 0x574245833106be 0x7dc026839d05f2)) (q (w 0x2ec3b787970ece 0x33c1bb8619016a 0xb0c07982b10216 0xafc17f82c1057e) (w 0xfa4062854f07b6 0x174a062c5e707ce 0x33c2a7815d8022 0x42ec80c506ee))))) (q (q (q (q (w 0x7de0cd85fe818b 0xe441cc80c1014d 0x31406783770c12 0x7dc2748334814f) (w 0x35416b83f90366 0x31430483770732 0x5fc0de41b3814e 0x19c00441f78fce)) (q (w 0x28c37681210663 0xeec06a810b0c4e 0x29c26983950586 0xddc1cc80330366) (w 0xc8a051c0c50c12 0xb5c1e983cf06fa 0xddc1cc87e9059e 0x28c18882c30582))) (q (q (w 0x179c06280a70366 0x31417786088147 0x28c1bb838f0022 0x4600085d9019e) (w 0x1ac2051c1db02c9 0x1fb2053c491053e 0x1e3c253858304aa 0x7c427982a10396)) (q (w 0x9d413985450a96 0xddc1cb82d702da 0xbfa062c3e90472 0x38428b81a50482) (w 0x4062839d02d6 0x33c0088377006a 0x107a062c3e907ce 0x15442c1846502be)))) (q (q (q (w 0xa8c15084a70902 0x158419984e90f9e 0x13f20afc5b30472 0x20e20b3c66d02ce) (w 0x1fc2a8809303ae 0x1840b382a30542 0x57c186831705f6 0x14cc28d8545029a)) (q (w 0x143c284850d0a42 0x41c880c3009e 0x1a0c16b87e90472 0x18240708377006a) (w 0xbda000c011019e 0xb0c16081a50a2e 0x8e43f482d70002 0x3843418377006a))) (q (q (w 0x600880cf0c12 0xf441e780550b01 0xddc3f4800101d6 0x31400880cf0f6e) (w 0xf9c1f481a48003 0xe3c05d8035071a 0x33c00883770002 0x13c2098682809f)) (q (w 0x8e4000838d071e 0x440678377006a 0x11543d184468003 0xd610486dc8023) (w 0xaaa027c6070205 0x5a41474055848a 0x664140827b1022 0x13c02a80cb0012))))))))) (q (q (q (q (q (q (q (q (w 0x702027c2450c0e 0xd0c0e9822b0fe2 0x18442ce82090dba 0x92c25d827b08aa) (w 0x177202ac4cb0502 0x115433f404f809e 0x1fe000860280c3 0x24e139823704c1)) (q (w 0xcc2062c16f0de5 0x18b40e080cf80da 0xa5412382490d46 0x5a43a685ff08aa) (w 0x1fc26186f302a2 0x5363d084228207 0x31608180c50bf5 0x1ae2081c465083d))) (q (q (w 0x57e2e485f105ae 0xf8c2e986870bfd 0x11542f3837702be 0x186c33f415f89c2) (w 0x37c3ce85ff08aa 0x130c02785e70ba6 0x59e1fc80c500fe 0xddc1c880b502ed)) (q (w 0x130c027815f0582 0xe540b383bd00fe 0x1dea027c5fb018a 0x8c3d0415f898e) (w 0x19ea0b3c4270846 0x1d640b384b10a06 0x5ae0b7845b0986 0x12c425a816704c9)))) (q (q (q (w 0x13840b583bc82db 0x13c22d816f02da 0x31403f84c3072a 0x91c0b481d2809f) (w 0x10d2062c26304be 0xada0b5c477031a 0xf5c183416d855e 0x17720d9c3d502ef)) (q (w 0xb34331404f809e 0x90602881148457 0xdca12ac7210721 0x66c02a426588e2) (w 0x460cd801080ab 0x1bba14ac0150ca1 0x186c30142ab88b6 0x3543cd42b78002))) (q (q (w 0x11142ff42ef856e 0xe4217bc39500aa 0xf3c07581f30f2e 0x100c168837707a2) (w 0x18241cc80e301c2 0x179c1f1837706b6 0xddc30082ef05ee 0x1fc28082b7009e)) (q (w 0x5241b08408809f 0x18b415987a680ff 0x13e027810c81c3 0x138a008c4cb0021) (w 0x116c34a40e388aa 0x7ce3ad8120821b 0x1b3a132c2cf04c9 0xe3a159c3e709d2))))) (q (q (q (q (w 0x20fa15bc3911066 0xbbe14482d183b6 0x103217bc3570ac1 0x564215430d8772) (w 0xc46157814282b3 0x137433f84cb0bc5 0xc8e1ae8708862f 0x1e7a19ac1490d35)) (q (w 0x3043dd43438292 0xdce06087b886c3 0x7021bec24b0f19 0xaa4393438d8c5a) (w 0x1aac051860e872f 0xe7626787d68733 0xeee21081e10845 0x19da132c18104c9))) (q (q (w 0xa3c2c943d3889a 0xd4e1a9840687ab 0x9421ebc0530d49 0xf241c14251819a) (w 0x14c0db40b18162 0xf8e26087688793 0x161a189c4cf0625 0x63433543e787e2)) (q (w 0x1036150841a87d3 0xca21f3c3b507cd 0x77c2474329818e 0x49e14681268827) (w 0x96a146c12d0285 0x21c0a3442b847a 0x124a222c3f3086f 0x167223bc1dd03aa)))) (q (q (q (w 0x4622a8011008e 0x19b2247c04704f5 0x1ed2258c2a30306 0x5a413044dd8472) (w 0x62416b86c484c3 0x14760c4883c8a37 0x148623981890fc9 0x120627b81f90901)) (q (w 0x10a4212841508bd 0x6e415e846302a2 0x85c02e87090926 0xe34153837c8853) (w 0xdf616b869c854f 0x51a1c6c15b0e95 0x120c38e445f868a 0x15861ba83b08a9f))) (q (q (w 0xe3a2b2c24b0e9d 0x2f428745838cba 0x17d427f86008b0f 0xe9436c82e88b13) (w 0x110c22382810906 0x110402481a28907 0x8e441140498886 0x46412c802900ae)) (q (w 0x12a440641a38226 0x1f9c03881c08b17 0x16ce16087648b1b 0x16d6273829f0c25) (w 0x170e16784710c89 0xc1a2edc747036d 0x11e427e46098672 0x187a30cc3e50c27)))))) (q (q (q (q (q (w 0x3c2db461f855a 0x4641c9838f0052 0xd7c21440298226 0x10a622784268227) (w 0x67c2c982090739 0x128440a419f839a 0x115c34a438d871a 0x10ee21d83ea8b27)) (q (w 0x8e405d80c30e59 0x18a605d88428c4f 0x63e0c782db0871 0x191605d837b071d) (w 0x1d5a325c3b50ef9 0x11f416984330936 0x8663a9821888fb 0x102a328c0c10719))) (q (q (w 0x3d4324465b8636 0x2fc28a4649876a 0x81424440b98172 0x18f2102c4470882) (w 0x78438345158772 0x3de07b800883c3 0x2622a7c2e30a9d 0x164a04cc0a1067e)) (q (w 0x1976265833f8a02 0xe9a32fc3f50f11 0xe9e2668441068e 0x1afa2c3c0b70b0d) (w 0xd4417b466780a2 0x19ae1f6878885ef 0x10a626084150851 0x19ce0eb81d504b9)))) (q (q (q (w 0x57a33bc0f10759 0x1b741ce467f876e 0x10a341c3a5033e 0x7543b04043868a) (w 0x1992343c4650d02 0x5c42118427063e 0x140422b84da82e3 0xa5c25584e0863f)) (q (w 0x132c39b4423898e 0x7de0e681f6884f 0x136e280845d09c5 0x2ca270c4c10e51) (w 0x13342a7424f849e 0x199630483a88a9f 0x1a4e02b80510a1d 0x1e2234ac30507b1))) (q (q (w 0x1a6626483b701ea 0x1a6e25e82790761 0x153a34ec2bf0d6d 0x120427d454f889a) (w 0x13dc19782f48903 0xb8227dc3e5069e 0x1a8e17a82fb005a 0x1ade1f2834f0805)) (q (w 0x1ae620a84510fdd 0x1d7235fc40d0c71 0x40414046c585ce 0x28236cc4d1049a) (w 0x76c20f46db846a 0x66c22f82ea8dbf 0xbae38f82ad0c46 0x122222fc6a90441))))) (q (q (q (q (w 0xc8416646238412 0x3d4090401f803e 0x2f4006862e8643 0xaa40ca40bd8d8e) (w 0x131432c41958442 0x133c17382428553 0x13bc18284888487 0x1314356828e8cb3)) (q (w 0x133c0d0827d0d5b 0x1ab438846ef848a 0x2ac01080088de7 0x91416e86ef0de6) (w 0x4241034021898a 0x1b740e884ee840f 0x1bbe12581fc85bb 0x13140bc87e104c5))) (q (q (w 0x11a413a426384be 0x4ac0a2446984e6 0x117e22f80a08de7 0x1cd234cc3f50d31) (w 0x41c30f47078996 0xc7e260831e8c3f 0xe9a33bc3810ced 0xb0428c43a785c6)) (q (w 0x120e26784828a33 0x174a089c1a90225 0xa3c28240918122 0x95e12b84a68a0b) (w 0x13140f1816f0299 0xd5441a414d882a 0x145c101881c8e13 0x16a62d4805700a2)))) (q (q (q (w 0x22388c28f04f9 0x9ca389c0f101f2 0x4e2145c28b0512 0x1c56157813980f2) (w 0x1ba238ec4570ee9 0x10ea32dc3f10cb6 0x8242434727878a 0x41417281470696)) (q (w 0x92c07281d285cb 0x7e421c40e58976 0xfb41f0434b83e2 0x17b4205833b081e) (w 0x20541c98377079a 0x135c060805b0b8e 0x1354390845d0c02 0xfb631b84c10bf6))) (q (q (w 0x7ca21cc4ad0c41 0x1c8426b85ed05ae 0x174c22a85ff0982 0x12b4254834107da) (w 0xfb42e9845509ae 0x3e432b800883e7 0xfb42e984d701e2 0x1e742f6434183e6)) (q (w 0x17fc0f980d50682 0x3b406741f388aa 0x2d404883b90246 0x2462ec84d3075e) (w 0x17b41d9861b09c5 0x17640f983f90f3a 0xecc30d80e2819f 0x18942f640ed87f2))))))) (q (q (q (q (q (q (w 0x17fc26085fb01da 0x10e42ec8091019e 0x33e02785ec8123 0x1882048c5d90122) (w 0x24425680cf01aa 0x13c2ec40918bb2 0x186c31d40cf8bda 0x24604883f9019e)) (q (w 0x1ba2067c3ef0dd5 0x192434c865b0c12 0x65c26f40ed8772 0xf6c30285ff098e) (w 0xc6c38c85c70816 0xee4048836906d6 0x65e07685ed06ee 0x14542ff87fd0bcd))) (q (q (w 0x1ec42fd84c107c6 0x1c642e383cd00ba 0xc1c1b183650676 0x17b41dc8091032e) (w 0x33e1dc80cf01da 0xc341f783f302ed 0x186c1dc80cf081e 0x19442fd40cf87f2)) (q (w 0x5de260863701db 0xfc4374865b0cc9 0x8e413a80d50cd6 0x13241d986d30bba) (w 0x33c2e9851b0bda 0x2440c483f90c36 0x3b431b84de832f 0x131c1fc861b07c6)))) (q (q (q (w 0x174c04881970bfe 0x7f412f41f3819e 0xc3640282bb0b5e 0x177427087bb016a) (w 0xecc2f6817706c2 0x186c0cb85ff03e6 0x174c04881a907f2 0x18dc31a4177819e)) (q (w 0x17ec31285dd048a 0x5dc2f383b30bda 0x3543568268832f 0x65c01085ff0dfe) (w 0x5dc2f384cb0bba 0x65e1d985ed06ee 0x7ce30085890b25 0x7cc1a882b30349))) (q (q (w 0x179c26583f90d12 0x174c1be82d702ee 0x36406e8091019e 0xecc2f685ff0f3a) (w 0xc5a06cc0cf0ba6 0x364216844f0c36 0x9540bb83f90982 0x17b41bb81970182)) (q (w 0x36606785d30766 0x179c32887170bb9 0x33c2e9809102ee 0x18f2048c5fb01b2) (w 0xba410240cf8c36 0x24426080ce81bb 0xfe40bb85e701b2 0x33e0a485c68123))))) (q (q (q (q (w 0x2206cc19b0905 0x8aa064c0d10192 0x8142bc8301000a 0xf6409b40d1882a) (w 0x1b9a0bbc301060a 0x13c27241978a02 0x1a40318008809f 0x7ce3ef860080d3)) (q (w 0x692159c0f10011 0xe4c1c7837906f6 0xc5e366825e85af 0x100c39083db028e) (w 0xe42e387db0646 0xb5c05a811d00d2 0x1c03e85d90d6e 0x13c2f680f9004e))) (q (q (w 0x4841f887cc8637 0x3e418d85f5076a 0x7ca18dc04f0bda 0xcbc2ff87050e32) (w 0x91432941f385a6 0x15dc18782e08677 0x7cc07585810a82 0xbe439082c10586)) (q (w 0xf3c1e887db0646 0x7ce2e3804f0bda 0x179c0f9864b0be9 0x1a401f803d0676) (w 0x94c18d862b009a 0x9c003807d0bb2 0x1e02785ed01f2 0x2201fc35f0b8d)))) (q (q (q (w 0x3d4395811d0032 0x32402785ed04be 0xc542db4007800e 0x1f61608393102a) (w 0x32626185030619 0x1c720f9c19b054d 0x13043e942a78982 0xc36180869485c3)) (q (w 0x1cfa072c4af01c9 0x1ac4248430f841a 0x20541678560862b 0x36c120431b8ce2) (w 0x12440ec82188483 0x16dc1c841d9891a 0x105422682a88433 0x8fc15082928553))) (q (q (w 0xabc379429389d6 0x221a0c221045a 0x13c2f643618d8a 0xda624a83ba86c7) (w 0x6d20d3c201034d 0x36c0ac862f021e 0x19b426e82a101ae 0xfa40fd41598312)) (q (w 0xa8c319847f031a 0x2f605e86b2831b 0x9cc14581f105a1 0x40400441fb84ea) (w 0x30434841018212 0xf401d827a8403 0xf5411782b484eb 0xbaa079c2ad01e6)))))) (q (q (q (q (q (w 0x1c2e9428b820e 0x72e0e5856c85d7 0x1b2a1b5c5010911 0x73419e84890692) (w 0xdac24c848886ef 0x73416683010632 0x14441dd8421004a 0x39406c40258982)) (q (w 0x36620a844f0626 0x3960d0848f0da1 0x1082008c01100a9 0x1a0c008405588de) (w 0x10540cd82e10f2a 0x187434142cd889e 0x36606c82e08627 0xba2170c65d0bcd))) (q (q (w 0x2b40bb40e581ca 0x12fc21383830162 0xc1402a81cf0cb2 0x131c385836b0602) (w 0xa5c16683f90042 0x130422784e1082a 0xc0400280dc815b 0x10a433181e702f6)) (q (w 0x105426084c70e02 0x9e408e4005889e 0x1540e686dd088e 0x131c16580230036) (w 0x105414b80210982 0x1222011c2cd089e 0x8ac0778301033e 0x841de80050046)))) (q (q (q (w 0xa5c16686f107f2 0x2b4260844f082a 0x8141a3869a8047 0x2b40118313088e) (w 0xa5c17086f1059a 0x179c2278415098e 0x200c1ec813a8047 0x15600f8301060a)) (q (w 0x15431180e50409 0x19742278415098e 0x4ea056c4e10a06 0x6843ea82e9061a) (w 0x7c05684430882 0x131c2e483b7000a 0x1974010844f082a 0x1627085030de2))) (q (q (w 0x1408583bd0de1 0x155a00fc4e10a06 0x1541024021857a 0x197420a84c70042) (w 0x1422785d500be 0x812002c4e10a06 0x79c18083d5074a 0x1438084290cc6)) (q (w 0x131c32e86f1003e 0x1622784150982 0x179a00fc0910be9 0xb32002c023000a) (w 0x162f3800501b2 0x162c2ce80350885 0x66c22a84c70956 0x16741d280108043))))) (q (q (q (q (w 0x131c13e827b0976 0x4622a87a90336 0x1ecc0cd84c701c1 0x272011c4550042) (w 0x3140bf403583ca 0x1c400480ab006a 0x1f9c0de81c10076 0xd2419e819b0046)) (q (w 0x167425d878b0c46 0x8400882090dba 0x7ca01dc455000a 0x1e2c01d80558236) (w 0x82436e859d0976 0x8400884550f52 0x163401a85048023 0x66c02a8023037a))) (q (q (w 0xe9417483450672 0x11c22a80210f52 0x44323839d0c22 0x462f384550336) (w 0xd82010c15b0a31 0xfdc1d840238202 0x4c41d6403585c6 0x176201dc27b097a)) (q (w 0x4c436c40118022 0x1932023c4c70cee 0x1bb401180090342 0x179c1db80fb008e) (w 0x109c156803a8047 0x174a01dc107098e 0x1a2c2b740238046 0xfdc10284d90ca2)))) (q (q (q (w 0x9ec098869b07b6 0x109c15685dd0976 0x8c30084c70e72 0xec2f38011000a) (w 0xbc2ee40058bce 0x179c08380048023 0x19442f7400586c6 0x24400285f48047)) (q (w 0xee3c185dc800b 0x140400282230bcd 0x114c3c14005800a 0x130c0af4047898e) (w 0x78c00d849680ab 0x1054263867b029a 0xc43134071889e 0x24611c827304e2))) (q (q (w 0x1b740ff843f03ed 0x1c4c08f40ab840a 0x12ac3f787d50cae 0xd8c2e983b70cfe) (w 0x1a438c40ad88aa 0x195407881b90246 0x16b41c680b5023e 0xedc37885fb02b6)) (q (w 0x2b42ec80070bba 0x1772056c5d306c6 0xbc2ec40b18aba 0x74402440c5872a) (w 0xc0c33082dd09de 0x1054004822b0492 0x1413584c301a2 0x184c2c04049898e)))))))) (q (q (q (q (q (q (q (w 0x13a421d40d98a9a 0x2b4062801e81bb 0x17741b186f100aa 0x2b4085881880ab) (w 0x186c33d40c580aa 0x16fa070c5dd098e 0x17542d783370dee 0x105c261845509b2)) (q (w 0x11c2f980550582 0x97a070c0e10bba 0xb9c024817902ce 0x1c4024c0d10742) (w 0x3842f78415089e 0x9ac26380c50bd2 0x11c02a84c3000a 0x7f404940718bba))) (q (q (w 0x201415d85af053e 0x2b400285eb01be 0x138426180610da6 0x2d406440938a06) (w 0x18405680050f76 0x1c428184e10986 0x16c2de40c58bba 0x3142eb85af066e)) (q (w 0x130c03080930582 0x1c428184e1008e 0x1b4c2f680ad0bba 0xef2038c5dd00e2) (w 0x1413584c70092 0x15426180ad0216 0x1054023807107f2 0x6a401785dd089e)))) (q (q (q (w 0x17642ee8071015a 0xad414c862c805f 0x12dc25d8261055e 0x18fc30380090fde) (w 0x154056810b077a 0x130c22a807107f2 0x42c40c802f0bba 0x1c41fc8055015a)) (q (w 0xa0c05e80d8805f 0x30434683cf07a2 0x12602b86c6808f 0x154423c84650919) (w 0x1acc14140558b02 0xa84151804900aa 0x1a341e883cf008e 0x2082023c35b0182))) (q (q (w 0x12615082a305a2 0x124139811105f5 0x30412d804706b6 0x5242b740478472) (w 0x156105813e8093 0x12ac25683a70155 0x131c0af80e30a02 0x19442ec845504a6)) (q (w 0x108c056802f0bf6 0x17ec32885d908aa 0x1c601780ad0de2 0x1c840cb80470c01) (w 0xbc05680050bf6 0xdac3118054808f 0x8ac09480ff0602 0x43435c81710012))))) (q (q (q (q (w 0x113c20a84c1098e 0x188c057814280ab 0x1af41d083a50746 0x131c02a841501a2) (w 0x2b4085800504d6 0x113c260802f04a6 0x1c9403883f90916 0x941e94055808e)) (q (w 0xda415c82af08da 0x154300850100c2 0x1054260802f04a6 0x7c0238725089e) (w 0x30402c40258bda 0x94002802f01be 0x3d408f4005815a 0xbe11a877e804b))) (q (q (w 0x11e23d87490921 0xfec2af85ab0901 0x15cc2ee4055869e 0x11ec3a3849080b3) (w 0x1c60ee868080c3 0x8b4365813d0e29 0x5a42ee4093855e 0x2b60b985dc8157)) (q (w 0x1772057c2690bb9 0x34c2ee40bd84be 0x32606585dc818b 0x1772065c4c50bb9) (w 0x91c2ee40d1848a 0x3660b785dc81a7 0x177206fc1750bb9 0x1bf42ee40e18d42)))) (q (q (q (w 0x39638185dc81c7 0x1772077c72b0bb9 0x1ce42ee40ff84ce 0x11602285dc821b) (w 0x177208dc70d0bb9 0x20442ee411f8fc6 0x4c612982c48247 0x177209ec2910bb9)) (q (w 0x1c3c2ee414d8d5a 0x5a613185dc82bf 0x17720b7c33b0bb9 0xbac2ee4007800e) (w 0x5ce18b85dc82e3 0x17720bac2a90bb9 0x129435a4177872e 0x3e007800d0722))) (q (q (w 0x23a0bcc2170371 0x14a4073408f81b6 0x30c14a825c82f7 0x9fc25781e082ff) (w 0x105426783d5056a 0x6042e18424833f 0x118c24882f90956 0x44c0db82bd02a2)) (q (w 0x1bd40bc839b06be 0x122c269821700ba 0xa2c34d41138352 0x41c268871f0c3e) (w 0x19a42e9417987e2 0x6e61b185b10343 0x17640dc84b30341 0x17d42f384d102f2)))))) (q (q (q (q (q (w 0xa8c0f681f106c6 0x7e43364179853e 0x84424881a183ea 0x7362db88168373) (w 0x174a0e7c2110861 0xb428b40cf819e 0x1dc062813a83a3 0x18c07c811c83bb)) (q (w 0x3e6060809080c7 0x20ea0f0c37b1051 0x18623980610f8e 0x78e15f835505e9) (w 0x79e3a381eb1075 0x5941bc82bf0e81 0x8041c78393002a 0xc430b41eb8182))) (q (q (w 0x30c2bd41ed8cda 0x16e4351837b005a 0xafc34e81e30726 0x18a416b41f186b6) (w 0xe4c185802883e7 0x7d61ad82f68053 0x13ea0fbc1df0dbd 0x107c20e859f0936)) (q (w 0x126c02a86a283f3 0x157c2d984190aea 0x168a02ac3d10b3e 0x106416a84670c52) (w 0x13ec1a7849b05ea 0x1a5a02ac3d100aa 0xfaa0fec2fb064e 0x4f42ec41ff878e)))) (q (q (q (w 0xbd400581d0827b 0x36c284400b85f6 0xac23441d181ae 0x150c0e886c10ffe) (w 0xae11c83990a76 0x17620e1c1c30bb1 0xd6c2f240d981b2 0xcc2102c11d01f6)) (q (w 0xb0419142098dda 0x88e15585d88417 0x22033c0670bb1 0x1432086ed1036) (w 0x1904104422b876e 0xedc00280f50642 0x176438c84908413 0x122c1ad82090456))) (q (q (w 0x142ff8473003e 0x82602785ed01ea 0x1c842ec87510bf5 0x82430084db063e) (w 0x17b41db84c90bfe 0x8260028007009e 0x106a0dfc1bf0bb1 0x8bc0f4422b8512)) (q (w 0x8be0bc83dc845b 0xb5a122c2030509 0x1dc2048c09103da 0xdb4017424787ee) (w 0x9260688710805f 0x79a129c0c302c1 0x22c17241e783de 0x3e05f800e83df))))) (q (q (q (q (w 0x176205fc45d0bb1 0x8a42ec4227844e 0x2ae05585d88453 0x176210ec21d0bb1) (w 0x8cc2ec42318462 0x97e22d85d88467 0x1762130c4590bb1 0x87c2ec426388a2)) (q (w 0x1be03785d8843f 0x1762036c06d0bb1 0x1942ec406b80d6 0x6760ce85d880cb) (w 0x17620cdc19b0bb1 0x6f42ec41998332 0x6ee0dd85d8837b 0x5f20e0c1c10bb1))) (q (q (w 0x6a4230417d8352 0x1ce0d4807284cf 0x2002057c14d015d 0x140415d41a989fe) (w 0x1b6400442698466 0x13443fa426b80da 0x9e60e881fa84e3 0x74c125861f06c5)) (q (w 0xab415a8227043a 0x5160428144843b 0x102420383e501d5 0x1410485cc8497) (w 0xa1611880a084fb 0xe605080390139 0xc4200bc01700e5 0x3dc090409d87e2)))) (q (q (q (w 0x9d400440f78ff2 0x42413d40f781ee 0x2dc21541098332 0xb40198114816f) (w 0xce097824e805b 0x10e1d48043028d 0x702090c19b04d5 0x4be13d82810dde)) (q (w 0x4e00a80130c5d 0x1f7200ac12f037d 0x21140dd412f8586 0x3b607685d28333) (w 0x1b6033806d0011 0x6fe05d838b0015 0xbea0e0c1d71081 0xe44006837903ea))) (q (q (w 0x30c009862f0726 0xe6413c853a801b 0x1ec041830683eb 0xc1a041c039013e) (w 0x8e40fa424f810e 0x16e20fac6ab0c1e 0xad2009c0130c62 0xc741b7426b8462)) (q (w 0x1e4050809903d2 0x3ec09080148133 0x98c20a82430336 0x32c0b380bc802b) (w 0x48620a826301b2 0x7a603c82290141 0x67403281050095 0x62c1e4404b85ce))))))) (q (q (q (q (q (q (w 0x90e16d83d6833b 0x137412180130a49 0x9d6314859a8487 0x6d213dc15f0269) (w 0x3940b3428180a6 0x57e0af816881cb 0x992069c0d309d9 0x19a4344849104ce)) (q (w 0x134c10b835f0226 0x43c29d852282cf 0x3da087c21303a2 0x14c0d240f78dda) (w 0x84e00385ca82d3 0x1ae032806b0011 0xa342ff85b50795 0xf6c1e680f5025a))) (q (q (w 0xdfc1ad86c30812 0x24c04642178c02 0x3d40968773051a 0x1b0c20483db079a) (w 0x13341bf830506b6 0xdbc2e982170c02 0x502049c3f9060a 0x22c1b881950266)) (q (w 0x202c066800903de 0xfe407a832900da 0x22e20483cd07b6 0x112a099c6c306b6) (w 0x193425d83b1068e 0x133407d819b04e2 0x98c2f0414185c6 0x11c4278876d0882)))) (q (q (q (w 0x1f242bf83750972 0x153407a831b0762 0xd6c12583d1037e 0xf041ed84cd085a) (w 0xb8c0a086c30812 0x174c1ad83250266 0x10dc0f482ae8267 0x22c1a687c500de)) (q (w 0x22045c3db01ea 0x7bc043c0870136 0xca04dc3f70652 0xce1c080f1018e) (w 0xf341a6809b0f89 0x22e0458405080e 0x168440a82c30145 0x10240df86a30c5e))) (q (q (w 0x1f1402580868137 0xdd41c0809b069a 0xe541ed80f50762 0x15dc2be853f05fe) (w 0xc9439e87090b02 0x179417184cd085a 0xcc0e940878282 0x94404480790012)) (q (w 0x8c4041809f0142 0xf341a687c500de 0x22c0438405080e 0x24c18381330b9e) (w 0x7340b280b68067 0x3c02881c10d26 0x4640d1854d0a82 0xd6c06087230496))))) (q (q (q (q (w 0x20e1ca86c307ca 0x28c05b40878066 0x15340e6853d0d26 0x226028800f07ca) (w 0x101c1a782f30431 0x3c02880890117 0x1c24007c1190346 0x42c1ca80870262)) (q (w 0x6443e440338066 0x422043c47300c2 0x21c2f18093855a 0x592051c02706b6) (w 0x18bc2db81c1102a 0x9c05180130b42 0xd6c184880b0faa 0x1f52009c32900da))) (q (q (w 0x8f408e8517004e 0xb0c1c287c9038a 0x10b426686a30636 0x3d4194806d0026) (w 0x147c1e683db072a 0x15342bb85470a7a 0xbfc1ad8409037e 0x1b0c1f2830907be)) (q (w 0x782009c0330ba6 0x13ac3de80a3885e 0x76c14d822b01ce 0x8e431785a103f6) (w 0x1f5401380930bca 0x159c2e783951016 0x17e400a85e48127 0x13341c282c10136)))) (q (q (q (w 0x1b404985fd0d46 0x10241e681bf0652 0xbfc28f85cf072a 0x14f4293873d07ca) (w 0x56184854d0aee 0x1f14037807b0509 0x562e78015069a 0x87c11486a903a5)) (q (w 0xf34037807b0142 0x101c202834d0f8a 0xcc00985cf002a 0x3a00ac0830027) (w 0x4c08580150262 0x3e0198309072a 0x1f2c0f680a30325 0x72427587bd081a))) (q (q (w 0x16840ed829b0f22 0x179a009c2390c5e 0x4c00ac233087a 0x151c2b381bf0027) (w 0x153428f82ff0a4e 0xf94384873d072a 0x3ec08e40338812 0xf941ca80128107)) (q (w 0x159c2a685470a4e 0xc3404640138a3e 0x1b407a83290252 0x4c05a880b00de) (w 0xfe42a681f3004e 0xf941ed87090e7a 0x3c2e9803307f6 0x18bc16885a08027)))))) (q (q (q (q (q (w 0xa3c0cc85e68067 0x31c004826b0082 0x1e4389811d016a 0x1bc36d809f00ee) (w 0xd34020c2330b8e 0x101c1ae85d3080e 0x27a007c00f0026 0x2240d14013849e)) (q (w 0x30408c8709072a 0x46402b80510116 0x4a028c0c10e12 0x14400740138f02) (w 0x240668082801f 0x42413f824d00da 0x9c004405189a2 0x2d406380cd05ae))) (q (q (w 0x98c23887f280af 0xb0434f87c9082a 0x21c2f186a3099a 0x1b2041c395004e) (w 0x202c09b80878252 0x152c2bb80828113 0xf441e780eb0b02 0x186423c80a68107)) (q (w 0x179404487d50106 0xab40284083879a 0x3c20080f50106 0x18bc0ed829a80a3) (w 0x20e2b481bf0b42 0x22e15181a109f9 0x22405a808d8066 0xff41e68051006e)))) (q (q (q (w 0x1b02028c015001e 0xb542a4800302f6 0x30c1c582f505a6 0x3ac04580330176) (w 0xff402880370106 0xe00783950802 0xb3c05984b50761 0x1b417c83810252)) (q (w 0xffc40580f5009a 0x1bc102404d87b6 0xd341ae80410f8a 0x1adc02b804d0806) (w 0x202c0438142809b 0xf6c048829f01ea 0x14635b8057072a 0x47403180770565))) (q (q (w 0x1f1403782310142 0x1340288403069a 0x95a02bc6b700ae 0x63c15f82c10712) (w 0x18e11c87970016 0x100c1a6835d0081 0xc026805700a2 0xc52001c5d3001e)) (q (w 0x10f2020c29f09ea 0x294306404d8462 0x704327825880a3 0x3ac2b88639054a) (w 0x1441e883cf0182 0x11c0ec8479008e 0x76c0f5404780a2 0x1342f340578d1a))))) (q (q (q (q (w 0xff402380150b8a 0x3c00181490802 0x80402b8582802b 0xc06080150d6e) (w 0xb0c16081f4802b 0x10040fd811105f6 0x11e355860f0472 0x19141c9868d025d)) (q (w 0x1aac12081db008e 0x30400780150c1e 0xdc04640038006 0xe7c2e3400f87fa) (w 0x141c30084d10226 0x134c00183f90bce 0x11e115883e802b 0x6fc24d84fb01d5))) (q (q (w 0x56c1c6866f0a32 0x16ec32885c080af 0x17ec390805680db 0x15e00a800306b6) (w 0x15542cc81df03f1 0xb0428c876b083e 0xc02b85f902b6 0x5a417c4015802a)) (q (w 0x694195405785ea 0x1de0a9829a80df 0x21e029818b0369 0x8f4054812704b1) (w 0xe1416d851701d2 0x17419182f90586 0x6fc295852d079e 0x67413a405d86ba)))) (q (q (w 0x724052821b02fe 0x8d421e4089838e 0xe54075805d0b8e 0x11f42f3810b002a) (w 0x1bc1d8405d8006 0x86a037c2cf05b6 0x67404381d503ce 0x15341ae855b03e6)) (w 0x1bc0f180570a3e 0x191423e83db07be 0xaf 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,991319),(1,118204009979944),(2,2040039),(3,1253428),(5,1842016232623218706),(6,62126098391045),(7,3579087215305125273620),(8,8412152194057900466201),(9,8892312542607792283784),(10,8855405495827432914997),(11,684629066171596841),(14,1974497),(15,2039904),(16,55531511652393),(17,8412724156708201766937),(18,118761685459092),(20,3394565744015475679252),(21,30831297996714905113403396),(22,39034340671495),(23,132504909652104),(25,261239018514399252),(26,9076838533990616522902),(27,6308716599),(28,936845489248239751),(29,1121531563320606772),(31,9664602193),(32,62128782966847),(33,8486502191785355755670),(34,1121500773101920308),(35,60477233545260),(36,9445759841436422119449),(37,1040449721154461736),(38,12282109992),(39,87),(40,51681006362649),(42,18611240704547269506837211197672357909),(43,40878121959866813709962688430275469353),(44,136901479669812),(45,62126970576913),(46,532360462769889767704442093621),(48,62129319837743),(49,67959256010849481931554209960317591570),(50,79723788034088),(51,84121834545192),(52,84122438606985),(53,80274080735272),(54,8412399923923310157840),(56,508963385963290661),(57,684622468900487209),(58,1819484489450373164),(59,11658617006051100532773),(62,4021845114513342382084),(63,508960090381033489),(65,15089855531044116553781),(68,8052869314047322071373802610434064),(71,247720521171632135),(76,72543814110951425541546120),(78,1013428125202333846),(85,95118829191208),(86,11610923060),(87,1108011414696673332),(88,6778748980),(91,29139474259987),(92,222652782518278),(94,11007066164),(95,136905372803112),(98,10000310324),(100,10000425012),(101,16443547700),(103,83572548182049),(104,12282388532),(105,74357940935341591244529716),(108,125905154768936),(110,4538331439929351585868),(111,125905692565556),(112,134152700854324),(113,9195003956),(114,9003056068988899598388),(117,224306882388046),(118,125354526548009),(119,14429610036),(121,132506654793881),(123,7969849224387309518994),(124,387343656505745429),(127,604164307417513765655942471701),(128,118209782145156),(129,508962287793840164),(134,14429904948),(135,247604632505741808273891450901),(137,9076829475107804356625),(141,125906027847732),(143,1098968478226890804),(144,127008961364008),(145,16577232948),(156,120957890150545),(158,125906362728488),(162,999903582626201745),(166,125906900672564),(172,463901001746030617),(174,83569058398261),(175,15369027636),(176,454892702778163205),(177,10773132750418941878293),(179,609139043400524732734734802961),(181,508963389318815791),(182,2097324),(183,968374536339898420),(184,426008),(185,125906900385844),(186,1085494519158644788),(187,16778747956),(188,6442967087),(190,1026915284114505769),(198,56628540227631),(199,60480052191239),(202,97316846575758),(203,2040049),(205,127005875298344),(207,8523427194133372395670),(211,1035932929870848134),(212,1121528813937500375),(215,67076719501344),(216,247720521641435143),(217,15101305038),(220,4169324478868675223593),(221,792724804889280552),(222,1044931881714614312),(224,62127776178221),(225,1044931881580167208),(229,283758665985802284),(231,508963388110790697),(232,1751930493294796804),(238,120956010930228),(243,6912614447),(246,34088551882759),(248,279805280065978843920763297845),(249,1787979634835890182),(251,55529901105197),(253,274749817195110422),(254,55530639360008),(255,12913274847133786882126),(256,50581091942425),(257,224851805773830),(259,1040449723704950919),(260,2039961),(261,55531847098385),(263,901254504443870099548657999913),(265,125351036878872),(270,1499176),(272,12483698833),(273,1121531562515169320),(274,1085481871150817420),(275,11879686184),(278,1085497264179544204),(279,67077793382447),(280,11879456808),(281,16174686248),(288,30238247649287),(289,2292167330180355759605223459586066),(290,29319771904422477654302726),(291,118761685901447),(292,1107986125191168052),(297,55528894382085),(298,15301492756),(299,302088200883787143912926838834),(303,136904835899432),(304,132506789388328),(308,16712081448),(309,12751872040),(316,117570286708025149584777220),(317,84671791677492),(318,16710942744),(320,22542538801159),(321,29139205824534),(326,122060489080982),(329,32989308706842),(339,1121528813736173783),(343,1564844),(344,122058073038998),(347,432395047754383380),(355,45085144285189),(356,1026904284635504661),(360,33538997338149),(363,50582769532934),(364,10200981525),(367,51132794249236),(375,34638710292517),(383,224306412503116),(391,97309530816537),(400,118761685459080),(401,53330877685777),(409,1837520330114523198),(410,436871705521209361),(415,136905708413157),(416,122057670140046),(417,436871705521192977),(421,56629546967087),(425,436900846203306001),(433,214),(441,29139809804310),(443,1080995314021015697),(451,6376087620),(454,55528894308372),(481,30240126869509),(482,6376087572),(496,1013429776953229457),(499,127008694263961),(518,7382458423),(521,508967235126427693),(531,136903627563186),(541,3542202753600629358668),(542,1499312),(546,1013423728363749521),(548,454893802491289620),(559,990906276962730120),(570,62129319985231),(571,62127776047141),(574,6913007695),(578,56631627382820),(593,16175079607),(600,30240126918697),(637,67076719501380),(645,463901000940683289),(646,216055242866692),(647,218254266122244),(649,213858904293420),(651,224851335888900),(654,508963389050380329),(656,508963386433019926),(667,3318049),(668,999899734268543126),(678,217709812637772),(679,1085494519158989007),(680,217707194990636),(681,222105241501740),(684,3285297),(687,216060075294796),(690,104465887027345),(692,3350845),(693,3187007),(704,217709342736460),(705,50581561843732),(706,222108194734179),(707,1787958190802116614),(712,3318111),(715,53331616104480),(716,454900949786730537),(720,32989040254996),(722,4021840617514677665836),(724,224853819129881),(731,373841655125557252),(749,549464995814227976),(773,6308913214),(775,32989040255001),(778,60477300727830),(780,62128917176382),(783,14429905074),(788,218256615055366),(791,30240126828564),(796,3320765255823988736044),(801,62129319952446),(802,6174449683),(808,55528894308377),(814,136905372770487),(815,1108005919353659542),(819,30238717452295),(820,26391030841369),(823,454917442998018089),(825,29140346839060),(826,22542136057876),(828,62128917299292),(830,486444289657053225),(834,62128917282848),(835,62129320009773),(836,43985163067417),(839,9445854489604888641688),(850,62128917102600),(851,508960088904769561),(853,30240126828569),(855,62128917102660),(856,1556529),(857,1787959290313760772),(859,6510313551),(861,17181843601),(863,33248780804658126091829292),(868,9076770979996205498463),(871,67077793439838),(874,60480052568102),(875,508963389520142377),(880,495452588557656105),(881,62129320009766),(882,62129320009798),(892,2097297),(893,6510305342),(899,136901480038550),(909,792725353370058887),(912,1867845),(915,3542202751401069215764),(919,3173083187703512612868),(921,34088551653395),(926,6510305312),(927,26391030824985),(929,55530706247705),(930,27203708975691972105781252),(938,33851952311759398404145168),(943,22542136057861),(955,1441964),(968,3320765255824324354092),(990,33539064520742),(996,34156213138218936416452684),(1002,10268876934),(1007,62129789739056),(1019,463904850171043881),(1021,62129319977008),(1022,463901001410486280),(1024,1153058409375604951),(1031,56631627259945),(1039,91816603738213),(1042,13745371897864),(1045,62127776325680),(1047,43985028849689),(1048,423373002743554056),(1051,6375989316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692205,get4 s2692205 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692205 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x22416d834b0549 0x15ac2ac81f30df6 0x14bc29a85330abe 0xd741aa814b0a62) (w 0x17402b8403080a 0x54245800308fa 0x179c07d810b09a2 0x17607985fe80af)) (q (w 0x1be12c807704b5 0xe3402a81f70b31 0x5202ac3cf0582 0x5602b85e700ba) (w 0x15a416888310665 0x8f405b806f04b2 0x14401682c30e5e 0x10041fe8689105e))) (q (q (w 0x30402f83730cea 0x572016c3d10ba6 0xf6c08383ab06ea 0x176c168405789a2) (w 0x160c16b8031093a 0xdcc1008051071e 0x15c2e980c100be 0x541df802d0d6e)) (q (w 0xc1fc84d30bce 0xcbc2d24015872a 0x6ac35287df0926 0xcc0e087bd035a) (w 0xd6c0dc85a10c5e 0x7b42db8256805b 0x13ac15081af0fee 0xf0c11c8033001e)))) (q (q (q (w 0x3e25883d1079e 0x20c2d3820f01d5 0x18041e8835b0d5e 0x3c07c838b0542) (w 0x13ec3c84031872a 0x19f407c849b08ca 0xb0422480550cde 0x5400183950062)) (q (w 0xa02018c3d1079e 0x3ac0a98517030e 0x1461e883cf0f22 0x52c02986290a65) (w 0x1441a7859705f6 0x2ec07c838b0646 0xf0c02a800f0182 0xc1ca80310916))) (q (q (w 0xafc016400f802a 0x100c0108393078a 0x90c0f8402d86b6 0x30407c84f50f92) (w 0x1adc0108645005a 0x861ad840307be 0xcc16b81870f79 0x18c17f402d8b42)) (q (w 0x100c1ef84f509e6 0x8430040318d6e 0xafc0184021872a 0x4a018c32306ba) (w 0x146096812900d2 0xfd409a80950025 0x3d4028813f0286 0xf6c1464013846a))))) (q (q (q (q (w 0xd9c1b68403060e 0x171c07a8013069a 0x3e414f803105b2 0x19141ca802d016a) (w 0x3c01084b10d6e 0x1f7a007c0150006 0x96a009c47b0422 0x1aca00ac25905de)) (q (w 0x30411c828302c2 0xb61b283e08043 0x17c17c82d30f91 0x11cc1e783d106b6) (w 0xc600285ff082e 0x41c383823704b5 0xc42fd80c102b6 0xc40ac85e68063))) (q (q (w 0x101a018c0050bfe 0xd6c21e8231019e 0x13602680ce80a3 0x14e2028c0510c01) (w 0x41c21e82b1044e 0x69a028c05107b6 0x9ac0de81c300ca 0x14e11886ab02a2)) (q (w 0x97c1ad8407019e 0xb6c03e4055800a 0xb04357841905a6 0x104411c82530182) (w 0x142ff80550bf6 0x15630085d30bce 0x17ea02bc4170f91 0xf442a680570042)))) (q (q (q (w 0xf7c00285ff08e6 0x1541f283fd07f6 0x174c01880510bce 0x180c0cb801f0c02) (w 0x6e00d819e8043 0xc8401280670fa9 0x841048602804b 0x4ac11681d28043)) (q (w 0x5c03981350032 0x1ec2358039044a 0x5e11a802f06da 0x6615d822702d9) (w 0x142ff402f8a0e 0x1be426c80528063 0x1402685c70bce 0x18042e986850292))) (q (q (w 0xecc2fa86030042 0x543fb40398c06 0x159421340158472 0x171c00a85e7055a) (w 0x3041a18031039e 0x6da00ac5d306b6 0x1802018c18503ce 0xecc2fa8015802a)) (q (w 0xe4a01cc6030072 0x88c01080c10e42 0x174c30184c90072 0xe604782d68043) (w 0x7c30180150041 0xa7c02140158c06 0x82400a402187e2 0x180c13480158c06)))))) (q (q (q (q (q (w 0x9f432885f68087 0x12433a404d800a 0x1b2024c5cb0592 0xcfc024820b0d76) (w 0x5428080430992 0x56402640498c06 0x194425185e080a3 0x14622b80510046)) (q (w 0x134028880f0b95 0x5642ef404d88ae 0x14153865d0be2 0x1440d4802280a3) (w 0x8c40085c88047 0x180c2808049009a 0x180c1048043002a 0x8e0a281d2802b))) (q (q (w 0x1ef200ac01506c5 0xa6c2a281c90326 0x74406b85630a1a 0x96c0b081db03f6) (w 0xca021c2390482 0x11cc2068239031a 0x8e40c685510b0e 0xce239840d031e)) (q (w 0x13da024c1d70825 0x52026c47907ca 0x1461b1800f801e 0xf0c30782790d55) (w 0x1442fa40538472 0xac021860e80a3 0x179a006c00d0182 0x53a006c00d043a)))) (q (q (q (w 0x30433a80530a5e 0xb400d845e8057 0x4a409680790012 0x21404081b30a72) (w 0xab42228143028e 0x3541f8802b0bce 0x171c1fc80ed06e6 0x17fc2f684cd02ce)) (q (w 0x3600a8051001a 0xd441ab80dd0c85 0x6e0308179045e 0xae339807104b9) (w 0x127c11d81cb09f1 0x11cc019804704b2 0x6e06083f90036 0x6c02480c10055))) (q (q (w 0x4006805108e6 0x1652006c601002a 0x10ec1f583570016 0x174a005c837070e) (w 0x3c2fa400d801a 0x32015c5ed0037 0x36027802b003a 0xd8c00683b50049)) (q (w 0xc1b140258bea 0x843fb4003804a 0xc00785ff0bea 0x6a001c00d01ea) (w 0xc00dc00d076a 0xf9c2fa40038bce 0xe006800f0006 0x187c126801b01ed))))) (q (q (q (q (w 0x3400180fb055a 0xe00a80010bda 0xc0694007800e 0x3e2668034801b) (w 0x9dc139818300e9 0xc40ea8754802b 0x17c0c4850b0ffa 0x6f401e811e8037)) (q (w 0x36406582330386 0x5c2010c00304c2 0xfec3e440258006 0xae239851d07ca) (w 0x1acc3a2854d06a5 0xb60d883350686 0x19d4075838b0b2d 0x133432f40318b52))) (q (q (w 0x91c00d83070bfe 0x241df8017020a 0xc40a480cf03ba 0x42c1fc836301de) (w 0x9400183cd0916 0x91401440318042 0x101420481b107ca 0x3401140298e7a)) (q (w 0xc1c15783f5025a 0x1054266854f02ea 0x33c00b801b0bfe 0x32c1b180290292) (w 0x84018848b0216 0x362f38003004a 0x5e00683f9005d 0x171c067875f0059)))) (q (q (q (w 0x6e1e883cf0216 0xddc03c871b0895 0xb9c0ca82b9055e 0x7740048081020a) (w 0x17fc20a84cd0036 0x18041b180ef0056 0x105c1e683cf07a2 0x3fc01c401b8006)) (q (w 0xae414f82af01be 0x6c30086850196 0x25c13d40218006 0x8841a0812b0102) (w 0xd6420183db0042 0x180403f85c705fa 0x1862011c0030036 0x180415c8021053e))) (q (q (w 0xf7c23b86388043 0xd6c33c80130e7e 0xa1c0bb84e7009a 0x8c010820d0442) (w 0x6c300807f0b8e 0x3400b83f90a0e 0x362f38003004a 0x1a3a009c0e50179)) (q (w 0xc01d85010992 0x42c00683f908ae 0x4a00bc601004a 0x36412f80030196) (w 0x1afa009c00d0006 0xb4c10a83cf07a2 0xd6c35381cf0ff6 0x2d40b9401b88e6))))))) (q (q (q (q (q (q (w 0xb4c10682d7056a 0x9c00d86a70ff6 0x142ff800302be 0x9400b800d0026) (w 0xc056400d8bce 0x5e00180bc8027 0x32a00dc0030539 0xc06840218006)) (q (w 0x9e00180588047 0x3ba014c00301c5 0xc070402b8006 0x460018010805b) (w 0x46a017c0030089 0xc09140318006 0xd6001814c8067 0x5ba01cc0030491))) (q (q (w 0xc01d403d8006 0x10e00180c88077 0x432022c0030161 0xc06240478006) (w 0x13600181dc8093 0x2ba028c00301b1 0xc05540538006 0x15e001813c80ab)) (q (w 0x48202cc00302c5 0xc109405d8006 0xe001810e80c3 0x17d2031c2df071d) (w 0x1240044065801a 0x180400e80648093 0x1284031843a80cf 0x1b8421a83c5065a)))) (q (q (q (w 0x148400184730a3a 0x1b2430540038312 0x1c2e8406386ea 0x143410182c680d3) (w 0x10ec1f5858f0b2a 0x12742748433065a 0x1ccc32180db0936 0x1b6239861509f2)) (q (w 0x11d415b80b5002d 0x1be24d849d09d2 0xa7c135803f0081 0x34036806f0d9e) (w 0xe54012806700a2 0x17fa01fc05d0bfe 0x3420b80250006 0xe01f839500ce))) (q (q (w 0x20aa020c01f0c05 0x199c05c405186a2 0x17629b814f0cea 0x1b610a82110aa5) (w 0x53c253826d022d 0x16dc2c0853309d2 0x11dc0aa83570a1e 0x19a40c381830aa6)) (q (w 0x17c03680510e7e 0x4e404e405180ba 0xdd4092800f0366 0x6c25380d50526) (w 0x71c11f84eb002a 0x1742b3873300a2 0x35c412400f8b8e 0x144150800e802b))))) (q (q (q (q (w 0x10b420b805d0b0a 0x17c00a84cd0226 0x340338003004a 0x340208065007e) (w 0x600080688007 0xe2f3800306c5 0xc4004400d80ae 0x11c2f6400f81fa)) (q (w 0xc3a000c0030002 0x8401682b502a2 0xc00680350002 0x132c00780528003) (w 0x40118035005e 0x1540dd40018006 0x18c12a4003844e 0xcc00480b5020a))) (q (q (w 0x154009829f002e 0x141c1198777056a 0x1c1df802b0032 0x10c02440098002) (w 0x40088024801b 0x261b180090bea 0x262007c0bf0075 0xac3bb806b00aa)) (q (w 0x3c30040198462 0x42fd401b8992 0x6402d85c68043 0x3c01280210582) (w 0x17b4004801b0992 0xb0419185ba801f 0x173c2e585010d76 0x40088001000e)))) (q (q (q (w 0x17ca003c009001e 0x1e0038009032e 0x4403086d704f9 0x11c2f040118002) (w 0x1c004800f0022 0x207c01e40198002 0x179c23980270202 0x3c00380110032)) (q (w 0x11c2f140198012 0x2400280110032 0x2400f8007001e 0x5a002c04f0bda) (w 0x1e006877700aa 0x26300801d0009 0x40a007c1e502f9 0xcb40ff401182ae))) (q (q (w 0x141fc864309f2 0x45200cc00908e6 0xbb4178848500b2 0xa7c13786b10922) (w 0x144c2c8853b0032 0x940b5840d0aa6 0x1b5437286870822 0x179c00484730042)) (q (w 0x8c402580068033 0x17fc390805b0b8e 0x2400c85ed004a 0xa400140078002) (w 0x134401e81010072 0x6637180088007 0xc0c0819b0bfe 0xe2f68021000e)))))) (q (q (q (w 0x2400186d70bcd 0x126c11740078042 0x17c00a80510aa6 0x141fc800900ba) (w 0xdc00587268037 0x7f400a83570036 0x17c3a181670022 0x942ff84cd0e42)) (q (w 0x2400185ed0916 0x1c00283f90042 0xfe402085e70002 0x4c0804007800a) (w 0x640c0803d0072 0x842f6800709a2 0x5c007813a8017 0xf34000800d009a))) (q (w 0x81c0b380450b8e 0xc245800b0bfe 0x134401180210012 0x1042f68007004a) (w 0x27800507f2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h36 h42 h44 h52 h58 h59 h62 h63 h64 h78 h80 h92 h94 h96 h100 h106 h126 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3979 u15 15) u62 62) u126 126)
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2692205 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1166 85),Z2450,(R (R Z4163 u62 62) u126 126)⟩,⟨(R u79 Z331 79),(R Z1391 u92 92),(R Z2829 u53 53),(R u79 Z331 79)⟩,⟨Z554,(R u101 Z1889 101),(R u96 Z3308 96),Z554⟩,⟨Z936,(R u121 Z2106 121),Z3665,Z936⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1216 96),Z2588,(R u65 Z69 65)⟩,⟨(R Z405 u80 80),(R u63 Z1566 63),(R u57 Z2926 57),(R Z405 u80 80)⟩,⟨(R (R Z616 u80 80) u92 92),(R u101 Z1938 101),Z3385,(R (R Z616 u80 80) u92 92)⟩,⟨Z982,Z2198,Z3811,Z982⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1251 57),Z2641,(R u65 Z126 65)⟩,⟨(R u42 Z475 42),(R u42 (R u36 Z1726 36) 42),(R u121 Z2974 121),(R u42 Z475 42)⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1995 101),Z3496,(R (R u79 Z772 79) u80 80)⟩,⟨(R Z1040 u92 92),(R u37 Z2278 37),Z3910,(R Z1040 u92 92)⟩⟩,⟨⟨Z162,(R (R Z1336 u92 92) u94 94),(R Z2699 u100 100),Z162⟩,⟨Z528,(R Z1791 u33 33),(R Z3102 u92 92),Z528⟩,⟨Z903,Z2031,Z3560,Z903⟩,⟨(R u85 Z1103 85),Z2387,Z4057,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1170 85),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z336,(R u21 Z1449 21),(R (R Z2856 u117 117) u127 127),Z336⟩,⟨Z558,Z1905,Z3317,Z558⟩,⟨Z945,(R u42 Z2126 42),Z3742,Z945⟩⟩,⟨⟨(R u1 Z90 1),Z1220,Z2592,(R u1 Z90 1)⟩,⟨(R Z429 u137 137),(R u96 (R u79 Z1582 79) 96),(R u121 Z2930 121),(R Z429 u137 137)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1960 37),Z3427,(R u79 (R u78 Z645 78) 79)⟩,⟨Z989,Z2218,Z3818,Z989⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1271 121),Z2645,(R u65 Z130 65)⟩,⟨Z488,(R u42 Z1732 42),(R u121 Z3028 121),Z488⟩,⟨Z795,(R u101 Z2000 101),Z3505,Z795⟩,⟨(R u21 Z1050 21),(R u101 Z2320 101),Z3931,(R u21 Z1050 21)⟩⟩,⟨⟨Z178,(R (R Z1340 u92 92) u94 94),(R (R Z2778 u53 53) u62 62),Z178⟩,⟨(R Z537 u15 15),(R (R Z1813 u97 97) u100 100),(R u63 (R u57 Z3117 57) 63),(R Z537 u15 15)⟩,⟨Z920,Z2051,Z3604,Z920⟩,⟨(R Z1128 u94 94),(R u63 Z2399 63),Z4124,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1189,(R u57 Z2490 57),(R u1 Z43 1)⟩,⟨(R Z376 u136 136),(R u21 Z1461 21),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z376 u136 136)⟩,⟨Z570,(R u37 Z1910 37),Z3322,Z570⟩,⟨(R Z957 u17 17),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3755,(R Z957 u17 17)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1225 96),Z2610,(R u1 Z102 1)⟩,⟨(R u65 Z450 65),(R u79 Z1596 79),(R u121 Z2936 121),(R u65 Z450 65)⟩,⟨(R u79 Z656 79),(R u37 Z1971 37),Z3470,(R u79 Z656 79)⟩,⟨Z1001,Z2222,Z3824,Z1001⟩⟩,⟨⟨(R u36 Z150 36),(R Z1282 u81 81),Z2677,(R u36 Z150 36)⟩,⟨Z499,(R u36 Z1770 36),(R u121 Z3041 121),Z499⟩,⟨Z883,(R u36 Z2017 36),Z3521,Z883⟩,⟨(R u85 Z1066 85),(R u42 Z2340 42),Z3937,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z189 u100 100),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2806,(R Z189 u100 100)⟩,⟨Z542,(R u36 Z1825 36),(R u63 Z3225 63),Z542⟩,⟨Z925,(R Z2062 u100 100),Z3612,Z925⟩,⟨(R u21 Z1140 21),(R u79 Z2415 79),Z4134,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1203 u32 32),(R (R (R Z2562 u52 52) u58 58) u178 178),(R u65 Z64 65)⟩,⟨(R Z400 u80 80),(R Z1496 u94 94),Z2911,(R Z400 u80 80)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1932 101),Z3328,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z970,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3769,Z970⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1239 57),(R (R (R Z2619 u52 52) u59 59) u179 179),(R u65 Z115 65)⟩,⟨(R u42 Z463 42),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u121 Z2942 121),(R u42 Z463 42)⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u101 Z1985 101),Z3475,(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2268,Z3868,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z158,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2686,Z158⟩,⟨Z516,(R u36 Z1774 36),Z3095,Z516⟩,⟨Z897,Z2025,Z3548,Z897⟩,⟨(R u21 Z1080 21),(R (R Z2376 u106 106) u126 126),(R (R Z4032 u62 62) u126 126),(R u21 Z1080 21)⟩⟩,⟨⟨(R u78 Z287 78),Z1381,(R u63 Z2814 63),(R u78 Z287 78)⟩,⟨Z547,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z547⟩,⟨Z929,(R u57 (R u42 Z2070 42) 57),Z3649,Z929⟩,⟨(R u21 Z1144 21),Z2435,Z4144,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1167 85),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z4165 u62 62) u126 126)⟩,⟨Z333,(R Z1392 u92 92),Z2838,Z333⟩,⟨(R u79 Z555 79),(R u101 Z1891 101),(R u96 Z3309 96),(R u79 Z555 79)⟩,⟨Z941,(R (R Z2112 u97 97) u106 106),Z3666,Z941⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1217 96),Z2589,(R u65 Z70 65)⟩,⟨Z406,(R u63 Z1571 63),(R u57 Z2927 57),Z406⟩,⟨(R (R Z617 u80 80) u92 92),(R u101 Z1940 101),Z3412,(R (R Z617 u80 80) u92 92)⟩,⟨(R Z983 u81 81),Z2201,Z3813,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1256 u17 17),Z2642,(R u65 Z127 65)⟩,⟨(R u42 Z479 42),(R u42 (R u36 Z1727 36) 42),(R u121 Z2976 121),(R u42 Z479 42)⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1996 101),Z3498,(R (R u79 Z773 79) u80 80)⟩,⟨(R Z1041 u92 92),(R u37 Z2284 37),Z3911,(R Z1041 u92 92)⟩⟩,⟨⟨Z172,(R (R Z1337 u92 92) u94 94),Z2753,Z172⟩,⟨Z532,Z1808,(R Z3103 u92 92),Z532⟩,⟨(R Z904 u17 17),Z2045,Z3598,(R Z904 u17 17)⟩,⟨(R u85 Z1106 85),(R u63 Z2388 63),Z4058,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1171 85),(R Z2484 u80 80),(R u1 Z37 1)⟩,⟨(R u79 Z344 79),(R u21 Z1452 21),Z2859,(R u79 Z344 79)⟩,⟨Z565,(R u37 Z1906 37),Z3318,Z565⟩,⟨Z946,(R u42 Z2135 42),Z3746,Z946⟩⟩,⟨⟨(R u1 Z91 1),Z1221,Z2593,(R u1 Z91 1)⟩,⟨(R u65 Z434 65),(R u96 Z1584 96),(R u121 Z2932 121),(R u65 Z434 65)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1961 37),Z3430,(R u79 (R u78 Z647 78) 79)⟩,⟨Z990,Z2219,Z3820,Z990⟩⟩,⟨⟨Z139,(R u121 Z1274 121),Z2646,Z139⟩,⟨(R u78 Z491 78),Z1757,(R u121 Z3029 121),(R u78 Z491 78)⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z2009,Z3506,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2325,Z3932,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z179,Z1341,Z2791,Z179⟩,⟨(R Z538 u15 15),(R (R Z1814 u97 97) u100 100),(R u63 (R u57 Z3118 57) 63),(R Z538 u15 15)⟩,⟨Z922,Z2052,Z3606,Z922⟩,⟨(R u21 Z1130 21),(R Z2404 u15 15),Z4125,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1194,(R (R (R Z2511 u17 17) u33 33) u53 53),(R u1 Z44 1)⟩,⟨(R Z377 u136 136),(R Z1470 u157 157),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z377 u136 136)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z1911 37),Z3323,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R Z959 u17 17),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3756,(R Z959 u17 17)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1226 96),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u1 Z103 1)⟩,⟨Z455,(R u96 Z1641 96),(R u121 Z2937 121),Z455⟩,⟨(R u78 Z702 78),(R u37 Z1972 37),Z3471,(R u78 Z702 78)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2255,Z3825,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z151 36),Z1288,Z2678,(R u36 Z151 36)⟩,⟨(R u78 Z502 78),(R u36 Z1771 36),Z3052,(R u78 Z502 78)⟩,⟨Z894,Z2020,Z3524,Z894⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2353 u14 14) u62 62),(R (R Z3938 u62 62) u126 126),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z191 u100 100),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u63 Z2811 63),(R Z191 u100 100)⟩,⟨(R u79 Z544 79),(R u36 Z1831 36),(R u63 Z3227 63),(R u79 Z544 79)⟩,⟨Z926,(R Z2063 u100 100),Z3613,Z926⟩,⟨(R u21 Z1141 21),(R u79 Z2417 79),Z4137,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1206 u32 32),(R (R (R Z2563 u52 52) u58 58) u178 178),(R u65 Z65 65)⟩,⟨(R Z401 u80 80),(R (R (R Z1524 u14 14) u32 32) u62 62),(R u57 Z2923 57),(R Z401 u80 80)⟩,⟨Z600,(R u101 Z1933 101),Z3351,Z600⟩,⟨Z971,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3773,Z971⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1242 57),Z2630,(R u65 Z116 65)⟩,⟨(R u42 Z469 42),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u121 Z2943 121),(R u42 Z469 42)⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u101 Z1986 101),Z3488,(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R Z1036 u92 92),(R (R Z2270 u100 100) u106 106),Z3895,(R Z1036 u92 92)⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2688,(R u36 Z159 36)⟩,⟨Z520,(R u36 Z1775 36),Z3099,Z520⟩,⟨Z898,(R u36 Z2028 36),Z3550,Z898⟩,⟨(R u21 Z1081 21),Z2382,Z4046,(R u21 Z1081 21)⟩⟩,⟨⟨(R u78 Z288 78),(R Z1388 u92 92),(R u63 Z2815 63),(R u78 Z288 78)⟩,⟨Z548,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z548⟩,⟨(R Z930 u81 81),(R u57 (R u42 Z2074 42) 57),Z3651,(R Z930 u81 81)⟩,⟨(R Z1154 u151 151),Z2437,(R (R Z4146 u62 62) u126 126),(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1168 85),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u65 Z19 65)⟩,⟨(R u79 Z334 79),Z1393,Z2839,(R u79 Z334 79)⟩,⟨(R u79 Z556 79),(R u101 Z1895 101),(R u96 Z3310 96),(R u79 Z556 79)⟩,⟨Z943,(R u42 Z2122 42),Z3668,Z943⟩⟩,⟨⟨(R u65 Z71 65),Z1218,Z2590,(R u65 Z71 65)⟩,⟨(R u1 Z408 1),(R (R Z1574 u15 15) u32 32),(R u57 Z2928 57),(R u1 Z408 1)⟩,⟨Z618,Z1958,Z3424,Z618⟩,⟨(R Z985 u81 81),Z2205,Z3816,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1265 121),Z2643,(R u65 Z128 65)⟩,⟨(R Z480 u14 14),(R u42 Z1729 42),(R u121 Z2981 121),(R Z480 u14 14)⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1997 101),Z3500,(R (R u79 Z774 79) u80 80)⟩,⟨(R u21 Z1044 21),(R u37 Z2287 37),Z3914,(R u21 Z1044 21)⟩⟩,⟨⟨Z173,(R Z1338 u92 92),Z2766,Z173⟩,⟨(R Z533 u15 15),Z1809,(R Z3104 u92 92),(R Z533 u15 15)⟩,⟨(R Z906 u17 17),Z2046,Z3601,(R Z906 u17 17)⟩,⟨(R u85 Z1108 85),(R u63 Z2390 63),Z4061,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1182,(R Z2486 u80 80),(R u1 Z38 1)⟩,⟨(R Z349 u69 69),(R u21 Z1455 21),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z349 u69 69)⟩,⟨Z566,(R u37 Z1907 37),Z3319,Z566⟩,⟨Z954,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3749,Z954⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1222 96),Z2594,(R u1 Z92 1)⟩,⟨(R u65 Z441 65),(R u96 (R u79 Z1585 79) 96),(R u121 Z2933 121),(R u65 Z441 65)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1969 37),Z3449,(R u79 (R u78 Z648 78) 79)⟩,⟨Z992,Z2220,Z3821,Z992⟩⟩,⟨⟨Z141,(R u121 Z1277 121),Z2674,Z141⟩,⟨(R u78 Z496 78),(R (R (R Z1760 u97 97) u100 100) u106 106),(R u121 Z3039 121),(R u78 Z496 78)⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),Z2011,Z3517,(R (R (R Z800 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1060 85),Z2329,Z3933,(R u85 Z1060 85)⟩⟩,⟨⟨Z181,Z1355,Z2792,Z181⟩,⟨(R u79 Z539 79),(R u36 Z1819 36),(R u121 Z3150 121),(R u79 Z539 79)⟩,⟨Z923,Z2053,Z3608,Z923⟩,⟨(R u21 Z1131 21),Z2409,(R (R Z4131 u62 62) u126 126),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1195,(R u121 Z2516 121),(R u1 Z45 1)⟩,⟨Z380,(R u85 Z1490 85),Z2889,Z380⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z1913 37),Z3325,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R Z962 u17 17),Z2170,Z3757,(R Z962 u17 17)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1228 96),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u1 Z104 1)⟩,⟨Z459,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u121 Z2938 121),Z459⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u37 Z1974 37),Z3472,(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2256,Z3854,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z155,Z1305,Z2682,Z155⟩,⟨Z512,(R u36 Z1772 36),Z3089,Z512⟩,⟨Z895,(R u36 Z2022 36),Z3545,Z895⟩,⟨(R u21 Z1077 21),(R u78 Z2359 78),Z4025,(R u21 Z1077 21)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2812,(R (R Z272 u5 5) u14 14)⟩,⟨(R u79 Z545 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u63 Z3231 63),(R u79 Z545 79)⟩,⟨Z927,Z2064,Z3644,Z927⟩,⟨(R u21 Z1142 21),(R u79 Z2421 79),(R (R Z4139 u62 62) u126 126),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u96 Z1213 96),(R (R (R Z2565 u52 52) u58 58) u178 178),(R u65 Z67 65)⟩,⟨(R Z403 u80 80),(R (R (R Z1526 u14 14) u32 32) u62 62),(R u57 Z2924 57),(R Z403 u80 80)⟩,⟨(R (R Z612 u80 80) u92 92),(R u101 Z1934 101),Z3372,(R (R Z612 u80 80) u92 92)⟩,⟨Z972,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3774,Z972⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1245 57),Z2636,(R u65 Z117 65)⟩,⟨Z473,Z1712,(R u121 Z2944 121),Z473⟩,⟨(R u79 Z764 79),(R u101 Z1987 101),Z3491,(R u79 Z764 79)⟩,⟨(R Z1037 u92 92),(R (R Z2271 u100 100) u106 106),Z3900,(R Z1037 u92 92)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2691,(R u36 Z160 36)⟩,⟨Z521,Z1782,(R Z3100 u92 92),Z521⟩,⟨Z899,(R u36 Z2029 36),Z3551,Z899⟩,⟨(R u21 Z1083 21),Z2383,(R (R Z4048 u62 62) u126 126),(R u21 Z1083 21)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1389 u92 92),(R u63 Z2823 63),(R Z296 u69 69)⟩,⟨(R u79 Z550 79),(R u37 Z1873 37),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u79 Z550 79)⟩,⟨(R Z932 u81 81),(R u57 Z2080 57),Z3661,(R Z932 u81 81)⟩,⟨(R u85 Z1157 85),Z2439,Z4150,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1169 85),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u65 Z25 65)⟩,⟨(R u79 Z335 79),Z1447,(R (R Z2854 u117 117) u127 127),(R u79 Z335 79)⟩,⟨(R u79 Z557 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3311 u126 126) u127 127),(R u79 Z557 79)⟩,⟨Z944,(R u42 Z2124 42),Z3670,Z944⟩⟩,⟨⟨Z88,(R u96 Z1219 96),Z2591,Z88⟩,⟨(R u1 Z420 1),(R u96 Z1580 96),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z420 1)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1959 37),Z3425,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R Z988 u81 81),Z2217,Z3817,(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1268 121),Z2644,(R u65 Z129 65)⟩,⟨(R u78 Z486 78),(R u42 Z1730 42),(R u121 Z3027 121),(R u78 Z486 78)⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1998 101),Z3501,(R (R u79 Z775 79) u80 80)⟩,⟨(R u21 Z1046 21),(R u37 Z2290 37),(R (R Z3916 u62 62) u126 126),(R u21 Z1046 21)⟩⟩,⟨⟨Z175,(R Z1339 u94 94),(R (R Z2777 u53 53) u62 62),Z175⟩,⟨(R Z534 u15 15),Z1811,Z3105,(R Z534 u15 15)⟩,⟨(R Z908 u17 17),Z2047,Z3603,(R Z908 u17 17)⟩,⟨(R u85 Z1109 85),(R u63 Z2394 63),(R (R Z4063 u62 62) u126 126),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1188,(R Z2487 u80 80),(R u1 Z39 1)⟩,⟨(R Z375 u136 136),(R u21 Z1458 21),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z375 u136 136)⟩,⟨Z567,(R u37 Z1908 37),Z3321,Z567⟩,⟨Z956,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3752,Z956⟩⟩,⟨⟨(R u1 Z99 1),(R u96 Z1223 96),Z2607,(R u1 Z99 1)⟩,⟨(R u65 Z449 65),(R u96 (R u79 Z1587 79) 96),(R u121 Z2934 121),(R u65 Z449 65)⟩,⟨(R u78 Z650 78),(R u37 Z1970 37),Z3469,(R u78 Z650 78)⟩,⟨Z995,Z2221,Z3823,Z995⟩⟩,⟨⟨Z149,(R u121 Z1280 121),Z2675,Z149⟩,⟨(R u78 Z497 78),Z1765,(R u121 Z3040 121),(R u78 Z497 78)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u36 Z2016 36),Z3519,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1062 85),(R u42 Z2330 42),Z3936,(R u85 Z1062 85)⟩⟩,⟨⟨Z184,Z1358,(R (R Z2803 u117 117) u126 126),Z184⟩,⟨Z541,(R u36 Z1822 36),(R (R (R Z3155 u117 117) u126 126) u127 127),Z541⟩,⟨Z924,(R Z2058 u100 100),Z3610,Z924⟩,⟨(R u21 Z1133 21),(R u79 Z2412 79),Z4133,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1201,Z2541,(R u65 Z63 65)⟩,⟨Z382,(R u85 Z1493 85),Z2900,Z382⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1914 37),Z3327,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z969,Z2188,Z3765,Z969⟩⟩,⟨⟨(R Z113 u131 131),Z1235,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z113 u131 131)⟩,⟨Z462,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u121 Z2939 121),Z462⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R Z1983 u167 167),Z3473,(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2259,Z3866,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z156 36),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2684,(R u36 Z156 36)⟩,⟨Z515,(R u36 Z1773 36),Z3092,Z515⟩,⟨Z896,(R u36 Z2023 36),Z3546,Z896⟩,⟨(R u21 Z1078 21),(R u78 Z2370 78),Z4030,(R u21 Z1078 21)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2813,(R u78 Z284 78)⟩,⟨Z546,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z546⟩,⟨Z928,(R u57 (R u42 Z2067 42) 57),Z3645,Z928⟩,⟨(R u21 Z1143 21),(R u79 Z2426 79),Z4141,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1214,(R (R (R Z2567 u52 52) u58 58) u178 178),(R u65 Z68 65)⟩,⟨(R Z404 u80 80),Z1553,(R u57 Z2925 57),(R Z404 u80 80)⟩,⟨(R (R Z614 u80 80) u92 92),(R u101 Z1937 101),Z3384,(R (R Z614 u80 80) u92 92)⟩,⟨Z980,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3810,Z980⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1248 57),Z2639,(R u65 Z118 65)⟩,⟨(R u42 Z474 42),(R u42 (R u36 Z1723 36) 42),(R u121 Z2945 121),(R u42 Z474 42)⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1988 101),Z3495,(R (R u79 Z771 79) u80 80)⟩,⟨(R Z1039 u92 92),(R (R Z2275 u100 100) u106 106),Z3909,(R Z1039 u92 92)⟩⟩,⟨⟨(R u36 Z161 36),(R (R Z1335 u92 92) u94 94),(R Z2698 u100 100),(R u36 Z161 36)⟩,⟨Z522,Z1785,(R Z3101 u92 92),Z522⟩,⟨Z901,(R u36 Z2030 36),Z3557,Z901⟩,⟨(R u21 Z1085 21),(R u63 Z2385 63),Z4056,(R u21 Z1085 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z1390 u92 92),(R u63 Z2824 63),(R (R Z326 u5 5) u15 15)⟩,⟨(R u79 Z551 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3307,(R u79 Z551 79)⟩,⟨(R Z934 u81 81),(R u121 Z2102 121),Z3663,(R Z934 u81 81)⟩,⟨(R u85 Z1159 85),Z2444,(R (R Z4152 u62 62) u126 126),(R u85 Z1159 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
