import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2754726 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10940022812) (lf 155655) (lf 155655)) (lf 10994736881380318609442) (lf 123709085573321) (lf 3080313)) (node (node (lf 9887797121270329483268) (lf 16107044931) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3959857203) (lf 14832853203) (lf 3178765)) (node (lf 99516339658901) (lf 103915996946589) (lf 123710025212121) (lf 3350935)) (node (lf 52231030448159) (lf 128107668971721) (lf 69826572574767) (lf 3408241))) (node (node (node (lf 4630683653) (lf 13423067166) (lf 4630683653) (lf 4630683653)) (lf 4094009357) (lf 8855378520966094717072) (lf 208915598884972)) (node (node (lf 96217938927759) (lf 17047289982) (lf 96217938927759) (lf 96217938927759)) (lf 6936804533563976614036) (lf 1135028616763637916) (lf 3293467)) (node (lf 18143619751945) (lf 17114325167) (lf 195720318304292) (lf 3342673)) (node (lf 53328528793625) (lf 1794255) (lf 9372026984762365821102) (lf 3539321))) (node (node (node (lf 9666409167489381498887) (lf 14362632278) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 3154436111) (lf 1761367) (lf 1720444884832075870)) (node (node (lf 936845489248239752) (lf 15435915366) (lf 936845489248239752) (lf 936845489248239752)) (lf 4228341787) (lf 52232641437727) (lf 3244331)) (node (lf 972878684850651272) (lf 565315) (lf 16108036326) (lf 3211615)) (node (lf 1859747) (lf 15906611405) (lf 1085498367919390896) (lf 83572547584016))) (node (node (node (lf 1677795333) (lf 126455917625396) (lf 1677795333) (lf 1677795333)) (lf 1450033) (lf 9076798002144061472918) (lf 3227907)) (node (node (lf 3556941843) (lf 139654083887216) (lf 3556941843) (lf 3556941843)) (lf 68723570745373) (lf 122610245099679) (lf 3408183)) (node (lf 18143888236565) (lf 56630151012359) (lf 68727060930605) (lf 3359079)) (node (lf 6912598055) (lf 14966972615) (lf 2023651) (lf 85772107743256)))) (node (node (node (node (lf 1335429) (lf 117658213859356) (lf 1335429) (lf 1335429)) (lf 1433763) (lf 123709085573265) (lf 8523849851)) (node (node (lf 95118293082253) (lf 16912449603) (lf 95118293082253) (lf 95118293082253)) (lf 12550840499) (lf 14967070875) (lf 3358995)) (node (lf 810731505810817156) (lf 1564735) (lf 1013431976714764496) (lf 3293511)) (node (lf 122606218076311) (lf 8560226109437932765320) (lf 110620845065368920025317422) (lf 3539313))) (node (node (node (lf 11074084997) (lf 10604077086) (lf 11074084997) (lf 11074084997)) (lf 11879686285) (lf 745555) (lf 208915598770236)) (node (node (lf 113810124955783) (lf 15772336214) (lf 113810124955783) (lf 113810124955783)) (lf 9002857884217955877012) (lf 69825498701915) (lf 3440927)) (node (lf 153933305774088) (lf 1144019321196232862) (lf 61029808365639) (lf 3473749)) (node (lf 53328528777233) (lf 1053962173398220994) (lf 62129856716849) (lf 3391869))) (node (node (node (lf 13355786375) (lf 1925283) (lf 13355786375) (lf 13355786375)) (lf 91277957943850287122137102) (lf 188022797295686) (lf 14093884496544365527102)) (node (node (lf 5570207763) (lf 138553901154406) (lf 5570207763) (lf 5570207763)) (lf 12685107355) (lf 105785658228184424664121374) (lf 3457327)) (node (lf 50029859676187) (lf 1614019) (lf 909419) (lf 3408225)) (node (lf 3557072901) (lf 1695823) (lf 1007699) (lf 98965710602256))) (node (node (node (lf 110510650499207) (lf 12080578612) (lf 110510650499207) (lf 110510650499207)) (lf 7583703085) (lf 119311441666201) (lf 3326211)) (node (lf 29138736029701) (lf 12685107381) (lf 140202699579551) (lf 3522871)) (node (lf 10478020867438799962132) (lf 118211393167559) (lf 139104396091597) (lf 3506535)) (node (lf 3288653861) (lf 16040714383) (lf 2056403) (lf 13087473688)))) (node (node (node (node (lf 1597575) (lf 15771861020) (lf 1597575) (lf 1597575)) (lf 1925307) (lf 114912724066449) (lf 8523833403)) (node (node (lf 918828892453707908) (lf 14362935382) (lf 918828892453707908) (lf 918828892453707908)) (lf 33538661834773) (lf 139103053766813) (lf 3375385)) (node (lf 87421443301511) (lf 4228243487) (lf 123709823844560) (lf 3244363)) (node (lf 999886538786652302) (lf 745549) (lf 132507192058063) (lf 3539315))) (node (node (node (lf 13221601413) (lf 138549069316126) (lf 13221601413) (lf 13221601413)) (lf 12684992653) (lf 6107586579) (lf 1139548161054572732)) (node (node (lf 82209907356971112272592904) (lf 139652339056726) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 20804157478) (lf 53332690001951) (lf 3326241)) (node (lf 101715094446217) (lf 12685090993) (lf 1612345298024710182) (lf 3408215)) (node (lf 10625756950164884652048) (lf 7315497029) (lf 13577312605488510795824) (lf 3506557))) (node (node (node (lf 11208417415) (lf 16912449571) (lf 11208417415) (lf 11208417415)) (lf 16040468655) (lf 119311441748119) (lf 1148555360443678910)) (node (node (lf 14161240211) (lf 983147) (lf 14161240211) (lf 14161240211)) (lf 9224227824150620029082) (lf 123710025195679) (lf 3326257)) (node (lf 87421711769747) (lf 1613893) (lf 1958123) (lf 3514795)) (node (lf 3557072901) (lf 6375989319) (lf 679987) (lf 123154966773776))) (node (node (node (lf 110511187370117) (lf 14362001475) (lf 110511187370117) (lf 110511187370117)) (lf 16174686383) (lf 119311374549144) (lf 3514795)) (node (lf 1946329093) (lf 139100906021045) (lf 9371950412022486253726) (lf 3277117)) (node (lf 846763051944411276) (lf 127007083520135) (lf 1135039063399415980) (lf 3309933)) (node (lf 162730942447652) (lf 53331750412305) (lf 1728691) (lf 126454038577176)))) (node (node (node (node (lf 1089541) (lf 139648446742556) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 123709085524113) (lf 16980598971)) (node (node (lf 9961593105864873598982) (lf 1925320) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1387137825643986964) (lf 139103053652125) (lf 3490073)) (node (lf 118208171532423) (lf 11732696719070832476190) (lf 7315677221) (lf 3211601)) (node (lf 18144022470681) (lf 1679555) (lf 140203773452495) (lf 3424633))) (node (node (node (lf 1105927) (lf 1597603) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 22817685524) (lf 2089087)) (node (node (lf 792713258540826760) (lf 131956428636256) (lf 792713258540826760) (lf 792713258540826760)) (lf 12416614552) (lf 69825364451415) (lf 3457321)) (node (lf 972861642219094152) (lf 12752224432) (lf 9076843046387410583718) (lf 3539287)) (node (lf 811043) (lf 14027432077) (lf 132507192107185) (lf 3408255))) (node (node (node (lf 1122313) (lf 13087703092) (lf 1122313) (lf 1122313)) (lf 12819226767) (lf 9076798002144061571270) (lf 9408965512754617893054)) (node (node (lf 29138736029715) (lf 17046683755) (lf 29138736029715) (lf 29138736029715)) (lf 68723570860061) (lf 140202833862863) (lf 3473717)) (node (lf 102815008776339) (lf 112713432342661) (lf 8389533805) (lf 3424613)) (node (lf 385063) (lf 14027448519) (lf 2007267) (lf 131951059927056))) (node (node (node (lf 1155085) (lf 15436636262) (lf 1155085) (lf 1155085)) (lf 16174686353) (lf 8255168603) (lf 3490055)) (node (lf 86321931657363) (lf 16980091061) (lf 1585320401457250336) (lf 3244351)) (node (lf 990895282651824268) (lf 8486430125394151096454) (lf 69826572574823) (lf 3285391)) (node (lf 385069) (lf 62128917192721) (lf 17114783959) (lf 10201530392))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98966515908636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433773) (lf 132505178595529) (lf 3080313)) (node (node (lf 9887797121271134789636) (lf 16107724912) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3557187603) (lf 16846135515) (lf 3326221)) (node (lf 99516071190661) (lf 139100905971885) (lf 123710025212113) (lf 3547567)) (node (lf 10551960982613844549658) (lf 128107668906121) (lf 69826438291535) (lf 3441009))) (node (node (node (lf 4630814725) (lf 117658348077086) (lf 4630814725) (lf 4630814725)) (lf 7315365933) (lf 8855446076609906966672) (lf 1711436586065690684)) (node (node (lf 113810124972175) (lf 123159664394326) (lf 113810124972175) (lf 113810124972175)) (lf 9002857885867424759972) (lf 1135030266232406172) (lf 3440925)) (node (lf 1261025489527668744) (lf 17114325151) (lf 195719646969892) (lf 3375445)) (node (lf 53328528793617) (lf 1925327) (lf 1974385) (lf 3187075))) (node (node (node (lf 9597689991) (lf 15033720928) (lf 9597689991) (lf 9597689991)) (lf 7449468967) (lf 1540282755446358086) (lf 1720444884832075838)) (node (node (lf 1204243) (lf 15772467302) (lf 1204243) (lf 1204243)) (lf 8254906427) (lf 69825364418591) (lf 3260715)) (node (lf 1269787) (lf 581699) (lf 16108036296) (lf 3318163)) (node (lf 1351717) (lf 14832738445) (lf 1085498367650955440) (lf 85771570872336))) (node (node (node (lf 1677860873) (lf 12080472116) (lf 1677860873) (lf 1677860873)) (lf 3288719377) (lf 9076798001593970114710) (lf 3252619)) (node (node (lf 15944596496389) (lf 16912449656) (lf 15944596496389) (lf 15944596496389)) (lf 11658617006051033448476) (lf 140202699612319) (lf 3424567)) (node (lf 33537319477269) (lf 56630687883271) (lf 8389501005) (lf 3408231)) (node (lf 6912532487) (lf 13893165199) (lf 2023635) (lf 86871619387416)))) (node (node (node (node (lf 1597573) (lf 123155772080156) (lf 1597573) (lf 1597573)) (lf 1532079) (lf 132505178595473) (lf 8389615707)) (node (node (lf 112710479126669) (lf 16913031292) (lf 112710479126669) (lf 112710479126669)) (lf 12148170899) (lf 9224371956933029675162) (lf 3490067)) (node (lf 810733704834072708) (lf 4228341791) (lf 123709958095064) (lf 3342663)) (node (lf 105014032031887) (lf 8560262138234951729288) (lf 110621361578709332567638062) (lf 3359091))) (node (node (node (lf 13221568645) (lf 15771877406) (lf 13221568645) (lf 13221568645)) (lf 15906250925) (lf 679955) (lf 139105067180253)) (node (node (lf 927837190414786694) (lf 131955757547606) (lf 927837190414786694) (lf 927837190414786694)) (lf 9002857885867424645268) (lf 53332690034719) (lf 3178785)) (node (lf 153933775577096) (lf 12819341497) (lf 61029808136231) (lf 3490133)) (node (lf 53328528744465) (lf 1679437) (lf 62129722499121) (lf 3416479))) (node (node (node (lf 10134610055) (lf 16107462768) (lf 10134610055) (lf 10134610055)) (lf 11879702695) (lf 1540282755446358086) (lf 140204310388927)) (node (node (lf 10109185075051814354963) (lf 139653412798566) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 12819325083) (lf 105785658223678075989245982) (lf 3178801)) (node (lf 50029859659795) (lf 1630403) (lf 876643) (lf 3440993)) (node (lf 434213) (lf 5436465223) (lf 1007667) (lf 13087408144))) (node (node (node (lf 110511187370119) (lf 138550545711156) (lf 110511187370119) (lf 110511187370119)) (lf 7583703057) (lf 123709622395033) (lf 3350935)) (node (lf 1677893637) (lf 12685107357) (lf 140202699514015) (lf 3391803)) (node (lf 10478020867438799912972) (lf 127007486189767) (lf 139104396091565) (lf 3539303)) (node (lf 2617548809) (lf 8781650092566125265038) (lf 2056371) (lf 13423018008)))) (node (node (node (node (lf 1335443) (lf 131951865233436) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 132506252353741) (lf 8255135803)) (node (node (lf 25840603766799) (lf 15034024032) (lf 25840603766799) (lf 25840603766799)) (lf 33538661720085) (lf 139103322218701) (lf 3408153)) (node (lf 118208171548823) (lf 8523341871) (lf 1859683) (lf 3293515)) (node (lf 999903581552459926) (lf 745551) (lf 132507192058031) (lf 3252619))) (node (node (node (lf 11074183301) (lf 139648580960286) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 14698602707) (lf 1139548160517701820)) (node (node (lf 82209907429036952849072140) (lf 126458870415456) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 20804255782) (lf 69825498701903) (lf 3375401)) (node (lf 119307280490633) (lf 104466222612656) (lf 9076870068535266394310) (lf 3424599)) (node (lf 303139) (lf 14027432133) (lf 1657386792661942320) (lf 3539325))) (node (node (node (lf 13355901063) (lf 16912769148) (lf 13355901063) (lf 13355901063)) (lf 12819226791) (lf 122609976631447) (lf 1148555360443547838)) (node (node (lf 7748434236364146507923) (lf 1925240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1548349) (lf 123710025162959) (lf 3375413)) (node (lf 102815008792731) (lf 630853) (lf 1925347) (lf 3539297)) (node (lf 99517413499013) (lf 7449731143) (lf 1666398938913718322) (lf 126453501706256))) (node (node (node (lf 110511187435657) (lf 14362894422) (lf 110511187435657) (lf 110511187435657)) (lf 11879686289) (lf 1008925627905540248) (lf 3547567)) (node (lf 3557007381) (lf 139100906021021) (lf 1843297) (lf 3309885)) (node (lf 990878240020267148) (lf 127008023109831) (lf 1080994218401956012) (lf 3342701)) (node (lf 162730271342600) (lf 62127843434513) (lf 9224480056518695862450) (lf 10201423896)))) (node (node (node (node (lf 1409359877) (lf 10940039198) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 132505178546321) (lf 17114816731)) (node (node (lf 87420906365063) (lf 16107765872) (lf 87420906365063) (lf 87420906365063)) (lf 1387141674136010772) (lf 1135030266232520908) (lf 3522841)) (node (lf 711652314142883974) (lf 12819325087) (lf 6644342821) (lf 3244369)) (node (lf 18144022470673) (lf 1794253) (lf 140203773452463) (lf 3449251))) (node (node (node (lf 2617319431) (lf 1638435) (lf 2617319431) (lf 2617319431)) (lf 4228259887) (lf 186922480205844) (lf 69827243663423)) (node (node (lf 936828446616682632) (lf 15033368672) (lf 936828446616682632) (lf 936828446616682632)) (lf 4228358203) (lf 52232909938719) (lf 3522857)) (node (lf 972878684850667668) (lf 12752191664) (lf 9076870068535266164902) (lf 3359067)) (node (lf 1351843) (lf 14832738501) (lf 132506789224625) (lf 3441023))) (node (node (node (lf 13745036271623) (lf 13423247412) (lf 13745036271623) (lf 13745036271623)) (lf 16040583343) (lf 8191327264458147414166) (lf 3162371)) (node (node (lf 1677893651) (lf 17047576702) (lf 1677893651) (lf 1677893651)) (lf 33538661785629) (lf 123710025097375) (lf 3506485)) (node (lf 981886983818403986) (lf 112163408068740) (lf 7584194637) (lf 3457381)) (node (lf 319495) (lf 14966989007) (lf 2007251) (lf 9664659472))) (node (node (node (lf 15944059559941) (lf 1925187) (lf 15944059559941) (lf 15944059559941)) (lf 1080961229026328720) (lf 6376087579) (lf 3178761)) (node (lf 99516071190675) (lf 12684992669) (lf 193520556818464) (lf 3277119)) (node (lf 1302559) (lf 128107132035271) (lf 62129856897103) (lf 3309935)) (node (lf 483373) (lf 12396716473473078771788) (lf 16577781975) (lf 138548666662936))))) (node (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 114912858284177) (lf 3080313)) (node (node (lf 86321394720901) (lf 983107) (lf 86321394720901) (lf 86321394720901)) (lf 483379) (lf 14832853147) (lf 3211535)) (node (lf 99516339626117) (lf 139100905971869) (lf 123709890961617) (lf 3211591)) (node (lf 10551960982613844549646) (lf 8560262142083443769540) (lf 69826438291503) (lf 3457393))) (node (node (node (lf 9463472261) (lf 123155906297886) (lf 9463472261) (lf 9463472261)) (lf 11879686309) (lf 1728595) (lf 208915598884924)) (node (node (lf 113811198713999) (lf 126458199326806) (lf 113811198713999) (lf 113811198713999)) (lf 9002857885867424759956) (lf 1826911) (lf 3490077)) (node (lf 1261025489527668744) (lf 140200551866527) (lf 195720318058532) (lf 3391829)) (node (lf 18143888220177) (lf 1794243) (lf 62129856946257) (lf 3219847))) (node (node (node (lf 10134560903) (lf 15436374118) (lf 10134560903) (lf 10134560903)) (lf 4228243471) (lf 188022797295698) (lf 1720444884831944766)) (node (node (lf 1812111379) (lf 131956831289446) (lf 1812111379) (lf 1812111379)) (lf 94905178124558541550665754) (lf 69825364353055) (lf 3309867)) (node (lf 17044376608787) (lf 680003) (lf 1925227) (lf 3342687)) (node (lf 3557138469) (lf 15906480269) (lf 1085497268139327664) (lf 86871082516496))) (node (node (node (lf 9739988966106397196292) (lf 15772057652) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7583703087) (lf 123709622509769) (lf 3260675)) (node (node (lf 29139004497941) (lf 17046683768) (lf 29139004497941) (lf 29139004497941)) (lf 11658900734477227884572) (lf 140202699579599) (lf 3473719)) (node (lf 33537050976269) (lf 12027664488512300269574) (lf 8389500973) (lf 3424615)) (node (lf 95668720124038) (lf 16040845519) (lf 2023603) (lf 10939990040)))) (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (lf 1925295) (lf 123709085556937) (lf 8389615675)) (node (node (lf 112711552868493) (lf 17046683715) (lf 112711552868493) (lf 112711552868493)) (lf 12550824083) (lf 139103322218715) (lf 3178773)) (node (lf 87421443301523) (lf 8523341883) (lf 123709958095056) (lf 3162443)) (node (lf 122606218076303) (lf 8560262142083443769480) (lf 110621361574202983892762670) (lf 3391859))) (node (node (node (lf 10000375941) (lf 131951999451166) (lf 10000375941) (lf 10000375941)) (lf 11611185293) (lf 6107619411) (lf 1139548161054703836)) (node (node (lf 927837191354310790) (lf 14362280022) (lf 927837191354310790) (lf 927837191354310790)) (lf 170428463464486) (lf 53332690001999) (lf 3211553)) (node (lf 1261025489527668744) (lf 12819341489) (lf 1612349146651181126) (lf 3539285)) (node (lf 10625473221738958618640) (lf 5436448837) (lf 1657386792662171728) (lf 3441021))) (node (node (node (lf 11208351879) (lf 983075) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 122610110882003) (lf 140203773386943)) (node (node (lf 10134659219) (lf 16107044971) (lf 10134659219) (lf 10134659219)) (lf 12550824091) (lf 123710025195735) (lf 3211569)) (node (lf 10404224882845128286226) (lf 1728707) (lf 1007723) (lf 3473761)) (node (lf 303109) (lf 6376005711) (lf 811091) (lf 13422952464))) (node (node (node (lf 84122371432581) (lf 139650057355316) (lf 84122371432581) (lf 84122371432581)) (lf 11216124826914795126800) (lf 123159866687688) (lf 3416479)) (node (lf 3556974613) (lf 16980091067) (lf 8265145767599913156766) (lf 3178813)) (node (lf 121506572230797) (lf 127008023060679) (lf 132507057627309) (lf 3178861)) (node (lf 3288653833) (lf 1712209) (lf 1859795) (lf 117657945423896)))) (node (node (node (node (lf 1597587) (lf 10469965852) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 123709085556881) (lf 17114833147)) (node (node (lf 43432789811215) (lf 15436677222) (lf 43432789811215) (lf 43432789811215)) (lf 1387141674136125476) (lf 123709890863261) (lf 3424537)) (node (lf 118207768879239) (lf 8523341855) (lf 843875) (lf 3342667)) (node (lf 999903581552459918) (lf 12175328519692063703106) (lf 140203907735759) (lf 3375481))) (node (node (node (lf 13221666949) (lf 12080930868) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 14430134419) (lf 9335178535360133824700)) (node (node (lf 97316511015053) (lf 15033262176) (lf 97316511015053) (lf 97316511015053)) (lf 170428463464486) (lf 53332689936415) (lf 3408169)) (node (lf 119309428007061) (lf 104466222612656) (lf 9076870068535266394278) (lf 3473751)) (node (lf 319523) (lf 14832771277) (lf 1657386792527724592) (lf 3359103))) (node (node (node (lf 13356032135) (lf 17046986878) (lf 13356032135) (lf 13356032135)) (lf 11745419407) (lf 118211661586583) (lf 1148555359906676926)) (node (node (lf 1220629) (lf 16912449643) (lf 1220629) (lf 1220629)) (lf 33539064504349) (lf 140202833862871) (lf 3391797)) (node (lf 120407194837147) (lf 5167947781) (lf 2056427) (lf 3375461)) (node (lf 94569074278532) (lf 7449862223) (lf 2023669) (lf 9664552976))) (node (node (node (lf 684626317392527492) (lf 15033172035) (lf 684626317392527492) (lf 684626317392527492)) (lf 16174686381) (lf 1794139) (lf 3358983)) (node (lf 3556941829) (lf 12685058221) (lf 53332689952801) (lf 3326269)) (node (lf 990895282651873428) (lf 118211393151111) (lf 1135037413930401964) (lf 3211631)) (node (lf 162730942447624) (lf 62128917192781) (lf 16980549813) (lf 15771828248)))) (node (node (node (node (lf 4630585349) (lf 98966650126366) (lf 4630585349) (lf 4630585349)) (lf 4094009381) (lf 132506252353681) (lf 17114816699)) (node (node (lf 96216999387271) (lf 1638520) (lf 96216999387271) (lf 96216999387271)) (lf 134702859493557) (lf 1008927827197264028) (lf 3244315)) (node (lf 963857191810515078) (lf 17114325179) (lf 7315431461) (lf 3260753)) (node (lf 53328528793629) (lf 1925325) (lf 140203773255855) (lf 3473785))) (node (node (node (lf 4764803079) (lf 1638563) (lf 4764803079) (lf 4764803079)) (lf 7449485359) (lf 186922480205844) (lf 69827243532351)) (node (node (lf 936845489248256140) (lf 138553498501216) (lf 936845489248256140) (lf 936845489248256140)) (lf 4094124083) (lf 69825364451359) (lf 3162411)) (node (lf 7969822186296669536392) (lf 12617973936) (lf 9076870067985174806694) (lf 3391835)) (node (lf 1368227) (lf 15906480325) (lf 1085498367919587536) (lf 3506559))) (node (node (node (lf 1140924423) (lf 117659824472116) (lf 1140924423) (lf 1140924423)) (lf 16040452239) (lf 9076798002144061571222) (lf 3187075)) (node (node (lf 29139004465171) (lf 16107110512) (lf 29139004465171) (lf 29139004465171)) (lf 68723570810925) (lf 140202833862815) (lf 3522869)) (node (lf 981886983952621714) (lf 1630279) (lf 7584194605) (lf 3506533)) (node (lf 843815) (lf 16040730831) (lf 2007219) (lf 138548129792016))) (node (node (node (lf 24740957921293) (lf 1597547) (lf 24740957921293) (lf 24740957921293)) (lf 1466419) (lf 12765696389844703002650) (lf 3211529)) (node (lf 99516339626131) (lf 16980091053) (lf 1585320401457250336) (lf 3309887)) (node (lf 34636831121435) (lf 128107668906183) (lf 62129856897071) (lf 3342703)) (node (lf 385059) (lf 12396644407632502292496) (lf 3080313) (lf 139648178307096))))) (node (node (node (node (node (lf 1204357) (lf 13423050780) (lf 1204357) (lf 1204357)) (lf 1925293) (lf 132506252353743) (lf 2056315)) (node (node (lf 95117487743109) (lf 1597560) (lf 95117487743109) (lf 95117487743109)) (lf 417811) (lf 14967070931) (lf 3522833)) (node (lf 702645114753925252) (lf 139100905906333) (lf 1013431976714764496) (lf 3227975)) (node (lf 87421577519247) (lf 7969930299079227113608) (lf 69826438094895) (lf 3482023))) (node (node (node (lf 10000343173) (lf 126454441230366) (lf 10000343173) (lf 10000343173)) (lf 12685025453) (lf 712787) (lf 1711436586065690684)) (node (node (lf 96217938911367) (lf 14362173526) (lf 96217938911367) (lf 96217938911367)) (lf 9002839869819446395028) (lf 53332690034775) (lf 3522845)) (node (lf 153933775577108) (lf 140200551768223) (lf 1892455) (lf 3424597)) (node (lf 53328528777241) (lf 1925339) (lf 62129856946225) (lf 3375485))) (node (node (node (lf 11208302727) (lf 1335403) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 188022327492678) (lf 1720444884026638398)) (node (node (lf 3422724115) (lf 15436021862) (lf 3422724115) (lf 3422724115)) (lf 12819341499) (lf 105784551419033653416149022) (lf 3326251)) (node (lf 32437673631771) (lf 811075) (lf 893035) (lf 3375457)) (node (lf 368677) (lf 8707854109071898083468) (lf 1007715) (lf 10939924496))) (node (node (node (lf 84122371432583) (lf 131953475846196) (lf 84122371432583) (lf 84122371432583)) (lf 3288702993) (lf 123709622509721) (lf 3293443)) (node (node (lf 1946361877) (lf 139654889193596) (lf 1946361877) (lf 1946361877)) (lf 11658900734476825231388) (lf 122609976598687) (lf 3506487)) (node (lf 10477894764999764770828) (lf 12027736546106338197510) (lf 110016824881924623630434348) (lf 3457383)) (node (lf 126455045701766) (lf 14966972559) (lf 2056419) (lf 98966247473176)))) (node (node (node (node (lf 1335431) (lf 10469859356) (lf 1335431) (lf 1335431)) (lf 1532067) (lf 132505178579145) (lf 8523833435)) (node (node (lf 112710479093893) (lf 17047249022) (lf 112710479093893) (lf 112710479093893)) (lf 1482805) (lf 123709890977949) (lf 3227925)) (node (lf 118207768879251) (lf 69823216705567) (lf 123709958062288) (lf 3195211)) (node (lf 855771350710796430) (lf 8560262142083443753096) (lf 140203907735783) (lf 3506547))) (node (node (node (lf 11074117765) (lf 10604183582) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 5839151123) (lf 1139548161054703804)) (node (node (lf 1187857) (lf 138552827412566) (lf 1187857) (lf 1187857)) (lf 20804255794) (lf 69825498701911) (lf 3277089)) (node (lf 101715094462613) (lf 12819308721) (lf 1612349146651181094) (lf 3359063)) (node (lf 10625756950164884652056) (lf 7315529805) (lf 1657386792662171696) (lf 3473789))) (node (node (node (lf 13355835527) (lf 1335416) (lf 13355835527) (lf 13355835527)) (lf 11879702671) (lf 119311441748167) (lf 1148555360443678942)) (node (node (lf 10403111059) (lf 16108052592) (lf 10403111059) (lf 10403111059)) (lf 16845856923) (lf 140202833862875) (lf 3309873)) (node (lf 10404368998033204142098) (lf 1859779) (lf 1941739) (lf 3490145)) (node (lf 3557138469) (lf 7449747535) (lf 811059) (lf 117657408552976))) (node (node (node (lf 110510650499205) (lf 1638595) (lf 110510650499205) (lf 110510650499205)) (lf 11879702673) (lf 123159866687640) (lf 3449251)) (node (lf 29139004465157) (lf 103916399665309) (lf 9371954918371161129118) (lf 3244349)) (node (lf 121506572181645) (lf 118210990497927) (lf 139104127393965) (lf 3195245)) (node (lf 3288637449) (lf 62128917192783) (lf 1859763) (lf 123155503644696)))) (node (node (node (node (lf 873787397950718084) (lf 138548935098396) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 132506252353737) (lf 16980599003)) (node (node (lf 43432789794823) (lf 1638507) (lf 43432789794823) (lf 43432789794823)) (lf 1387141674136125460) (lf 139103322218653) (lf 3473689)) (node (lf 118208171532435) (lf 69823216607263) (lf 7315677253) (lf 3178833)) (node (lf 999903581552427150) (lf 1695949) (lf 140203907735727) (lf 3408249))) (node (node (node (lf 13221798021) (lf 1335363) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 22817685572) (lf 1139544861982818492)) (node (node (lf 114910844559503) (lf 15772418144) (lf 114910844559503) (lf 114910844559503)) (lf 12416622745) (lf 69825498701855) (lf 3424553)) (node (lf 828746454143238280) (lf 12752224440) (lf 8781695141208057757862) (lf 3490135)) (node (lf 417827) (lf 15906513101) (lf 132507192107217) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 12080144436) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452263) (lf 122609976533143) (lf 1148553160883421374)) (node (node (lf 15944596496403) (lf 16913358972) (lf 15944596496403) (lf 15944596496403)) (lf 68723570860085) (lf 123710025162911) (lf 3424565)) (node (lf 102814874558611) (lf 565253) (lf 1941613) (lf 3391845)) (node (lf 1368103) (lf 6375989263) (lf 2056437) (lf 15771762704))) (node (node (node (lf 900799099506311300) (lf 15033983072) (lf 900799099506311300) (lf 900799099506311300)) (lf 132503030833297) (lf 6376087635) (lf 3383707)) (node (lf 83417800140907063963435012) (lf 12685058205) (lf 193520556818512) (lf 3211583)) (node (lf 990895282651873420) (lf 127008023044231) (lf 1957999) (lf 3244399)) (node (lf 162730942431240) (lf 53331750395921) (lf 17114783975) (lf 131951596797976)))) (node (node (node (node (lf 2483200005) (lf 13087522846) (lf 2483200005) (lf 2483200005)) (lf 7315234853) (lf 8855446076609906966728) (lf 2072701)) (node (node (lf 113809185431687) (lf 16913072252) (lf 113809185431687) (lf 113809185431687)) (lf 134702859460757) (lf 1135030266232520860) (lf 3277083)) (node (lf 1253401) (lf 12819226783) (lf 195720318304324) (lf 3293521)) (node (lf 18144022437905) (lf 1695939) (lf 8855513644349823500462) (lf 3506553))) (node (node (node (lf 4765048839) (lf 14362001443) (lf 4765048839) (lf 4765048839)) (lf 4228243495) (lf 22817570836) (lf 69826438225983)) (node (node (lf 936845489248256136) (lf 139653010145376) (lf 936845489248256136) (lf 936845489248256136)) (lf 8254890043) (lf 69825364418639) (lf 3195179)) (node (lf 972878684850667656) (lf 1597507) (lf 132506789404873) (lf 3490139)) (node (lf 1466531) (lf 13758931085) (lf 1085498367919587504) (lf 3539327))) (node (node (node (lf 1677795335) (lf 123157382692916) (lf 1677795335) (lf 1677795335)) (lf 8781505959783715618958) (lf 9076770979996205891734) (lf 3195139)) (node (node (lf 1946329107) (lf 138554572243056) (lf 1946329107) (lf 1946329107)) (lf 68723570810909) (lf 140202699612375) (lf 3359031)) (node (lf 1286173) (lf 56630687948871) (lf 68727060930637) (lf 3539301)) (node (lf 6912532487) (lf 14027448463) (lf 2056439) (lf 139647641436176))) (node (node (node (lf 42333143965709) (lf 1925315) (lf 42333143965709) (lf 42333143965709)) (lf 434227) (lf 14967087323) (lf 3326217)) (node (lf 86321931657349) (lf 16980091037) (lf 193520556703776) (lf 3326271)) (node (lf 34636831121423) (lf 128106595147913) (lf 69826572574799) (lf 3375473)) (node (lf 483375) (lf 12396716465226540220432) (lf 3080313) (lf 86871887822876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23a634a879b0e95 0xa8615085dd0555 0xc54475c6090c89 0x23be213844491db) (w 0x23c631085c9086d 0x23ce18e83210425 0x1d5a47ac5c90c89 0x175c31948f78f56)) (q (w 0x12c422446338c6e 0x9fc07682968c6f 0xbdc15b82a491f3 0x17e4272845891f7) (w 0x23fe3db872e91fb 0x1a44480c7b70dbd 0x241625b88ec9207 0x1d24483c7ab0f51))) (q (q (w 0x242e27d86211213 0x17bc29a490d8ac6 0x15e4321490f8bca 0x178c2f4864e9223) (w 0x5e4164815c9227 0x23fc34842c982e6 0x245e2e582ae922b 0x1eec37389198c8a)) (q (w 0x1ccc39b866f0ce2 0x24762e884449237 0x10e248fc27f055d 0x17e422e4921884e) (w 0x24963db87b49247 0x189432289278f4e 0x24ae30484c31253 0x24b60a880fd02e1)))) (q (q (q (w 0x24be0868111002d 0x109c261891b0889 0x116c2f184609263 0x1186269836908b7) (w 0x16b431089070f01 0x24d62fa88e29267 0x84a49bc5df0c59 0x14b249cc31b063e)) (q (w 0x11ac44e493b8a2a 0x24fe3fc893d9176 0x18043da87b70f29 0x250e30a86309283) (w 0x251639787b70e45 0x251e36b879b0d45 0x1c3a4a4c59704bd 0x17d44a1494b8f4a))) (q (q (w 0x1edc3a3494d85f2 0x174a4a8c7b5129f 0x142a3c5c6770f16 0x1e6c36b495389ba) (w 0x224c23488a292ab 0x119c235889092af 0xdbc02b495792ae 0x1d9c3c3873480af)) (q (w 0x256e48086d292b3 0x1d244aec7ab0e49 0x253e4a7872e92bf 0x1d443a749618886) (w 0x25961b6845e92c7 0x11724b3c79b0e4d 0x1724320496989ae 0x25b630a862e92d7))))) (q (q (q (q (w 0x1e9a4b7c36f08b5 0x90415649718f6e 0x1b7c1564241848a 0x25ce20b8510848b) (w 0x1dfa4bac27f0531 0x19c435249778f6e 0x1804338879e8d4b 0x1d0c389474f8e9e)) (q (w 0x25e610083950d8a 0x5a4bdc5f510d1 0xbe4318497d86de 0xc8c19d497f8bea) (w 0x80433586c69303 0x260e2ed845e8d8f 0x261636a87ab0f2d 0x26264ba89878c02))) (q (q (w 0x262e18285f50c61 0xe324c6c6190425 0x84a1d9c38b0766 0x1eac36a498f844a) (w 0x213c44380169323 0x264e2ed8630910f 0x12644cac5690c65 0x1cac3a886da932f)) (q (w 0x22b24cdc2991333 0x1ca24cec89d08d2 0x267e21d875b0f0e 0x10f24d0c36f08bd) (w 0x1d4439549a38ba2 0x25f61a5897c934b 0x1e624d3c5570c65 0x25743cb49a98f36)))) (q (q (q (w 0x26b626b845a9357 0x1d544d7c7b70ec1 0x26ce30786449363 0x141a4dac6170915) (w 0x1b1410049b78926 0x26e626e850e8d8b 0x1ed632189770f69 0x17f24bbc4971315)) (q (w 0x4040a049bb9356 0x206c40f8016937b 0x44c08a810f103f 0x21cc4978822937f) (w 0xcf2497c9bf1082 0x25543d649c185fe 0x270e3cd87ac92ab 0x18a24e2c9550c49))) (q (q (w 0x1cc09c49c78ab2 0x272e039813e9393 0x1ad24e6c27f0529 0x273e0f886d50f56) (w 0x16241ca894b0ee9 0x1eec3cd873293a3 0x275630a864e93a7 0x1b8e3dd879b0dc5)) (q (w 0x1b044ebc7930cc1 0xc0c10949d98006 0x1e0c3cd86b693b7 0x276e17889da8d6f) (w 0xe5400189d70e21 0x19b43d4862493af 0x277e484862493bb 0x171c29049e189fe)))))) (q (q (q (q (q (w 0x2796257844293c7 0x279e0aa84910915 0x84a4f4c27f0559 0x148a179c2f3060e) (w 0x254432243078396 0x19a6335866893d7 0x1d5c21b85cd0a3d 0x13da335c66d0e4a)) (q (w 0x241425b87bd12c6 0x27b647f87a68eaf 0x1b9c4f7c7510e6d 0x27ce0e581f093e3) (w 0x27d621c80c50299 0x10ea4fbc6090c41 0x3cc21c49f98b9a 0x27f6304862493f7))) (q (q (w 0x13fa4ffc1cb0a49 0x92c0f249099212 0x280e0de81e49403 0xce24b0c96109f5) (w 0xb4c19c4a058496 0x110e2138442940f 0x16f24efc9df09f5 0x13ea504c5c30456)) (q (w 0x28242ba4a0b929e 0x187410945758b7a 0x27c64f882b09413 0x24e234dc6730d35) (w 0x283619e833b05f6 0x200a507c3f909f9 0x259c3d64a1181ce 0x18942e484389427)))) (q (q (q (w 0x19bc33887ad0e56 0xa338c6d70db6 0x912330c6630cc2 0x1c9c21c42458cee) (w 0xa5c3d685d10cde 0x1882331c6710c4a 0x19bc3d686d78ab2 0xa62337c4390e4e)) (q (w 0x25144f247278396 0x10e2395c4270872 0x285e14c8a158ba2 0x64a502c2531409) (w 0xb4c3124a1982a6 0x28762ac889a9437 0x1df250fc0630255 0xec43104a218d8e))) (q (q (w 0x1aee33986ba9447 0xab4374c6730dd1 0x289e0a98176944b 0x1b72514c0ed12e9) (w 0x276410046738ce6 0x28ae073812c93b3 0x802338c671052d 0x173c15646c18d82)) (q (w 0x28be5098438945b 0x17243104a318c42 0x1c8c3d38a338872 0x28de2e3851e946b) (w 0x84a388c7110729 0xbbc1094a3985d2 0x172431242ef8602 0x19b439287a9086e))))) (q (q (q (q (w 0x1e163c387849477 0x13fc2da8a3d8e9a 0x1b543d58692947f 0x290607388068dab) (w 0x2842521c0ed0531 0xfe43e64a1181da 0x291e0428178948b 0x1912524c27d0551)) (q (w 0x240c0954a4b8b96 0x29364ae86929207 0x196e32e865b0005 0x10e232ec3150565) (w 0x205a392c66d0e4a 0x1e1c35c4a4f85ee 0x13ea528c6970d73 0x27c42234a53834e))) (q (q (w 0x28262aa8a0894ab 0x295e21c8a4d024d 0x13ea52cca4d0871 0x18c3e74a5b894a) (w 0x1a563cd869494bb 0x280252fc6150ca1 0x109c4f24a01837a 0x298e13f82b094c3)) (q (w 0x1882532c3151059 0xac2336c66d0f52 0x5d233bc6770dbe 0x22405e47a982a2) (w 0x29a62e5862494cf 0xc9432c4a6b852e 0x29be03680ba94db 0x1b7e36f87b70d65)))) (q (q (q (w 0x5d2498c3151261 0x5440c74a7182aa 0xd740eb8a5494e7 0xb7c079867094eb) (w 0x16240dc8a2094ef 0xa441e782470ba6 0x151c11185a505ae 0x189427b864111d6)) (q (w 0x1d1c3dd878f0c42 0x1edc3cd87510f4e 0x1cac39787330e6e 0xa46304842714c2) (w 0xb3616782cd0be5 0x188a148c4af0521 0x1d022f9c56105ba 0x132c395c3951296))) (q (q (w 0x29ba399c4290e5f 0x18745364737810a 0x29b62eb86589297 0xa5a51cc2f51471) (w 0x135c2844a6f92b6 0x284e509843694f3 0x148253dc6bb03e1 0x29fe14c8a7d8b9e)) (q (w 0x1c0c3cd86dd0eb2 0x16fa36ec7b30f5a 0x16ba540c5c3076e 0x9bc51c47b58f6a) (w 0x2482541c33b066e 0x9cc4794a8581ce 0xa8a543c337067a 0x8ac31785eb044a))))))) (q (q (q (q (q (q (w 0x2a2e2bc86409513 0x51e0a3814912f1 0x9ea546c59b0425 0xcec19b8251044e) (w 0x2a464e18758951f 0x1162549c4d308b1 0xa8254ac433099a 0x194a54bc33d044a)) (q (w 0x18c3e64a9989aa 0xbe446b8a389537 0xbac17d8212953b 0x2a8626e8652953f) (w 0x1d82092ca590249 0x28bc312476192e2 0x25664ac844692e3 0x81414481d50545))) (q (q (w 0x2a8e0738814945f 0x25e2552c1c30541 0x1e0a2c1c5830b0a 0x1d942d787838f36) (w 0x11c09f47658a5e 0x2aa626188ec954f 0xcea555c5cb0569 0x10342884aad84e2)) (q (w 0x1e6c3ac4aaf8926 0xcf413a89388eb3 0x1e1c3b3479b866e 0x2ac6203850e8ecf) (w 0x14c2559c4d70a1d 0x134c2874ab583ba 0x12542884ab7880e 0x1334247850a9573)))) (q (q (q (w 0x2af62ac86229577 0x1d6a55fc5cd086d 0x9c09d475b8f0e 0x4041504ac1827e) (w 0x92e125833a9587 0x2b1617a8a391272 0xcdc19e82731271 0x9bc050825e958f)) (q (w 0xbd451c8ac51272 0x8ac19e425f958e 0x270e4e18798958b 0x1824564c5fd0c4a) (w 0x2b3647f87949597 0x11121e3c351078d 0x109c567c5fd159a 0x2b4e0a982d095a3))) (q (q (w 0x23ba56ac351070d 0x250447549d393a6 0x9c01482a095af 0x26ae4d58438804f) (w 0x1440f24ad98bfa 0x9344c741e584a6 0x130c4e98aa8931f 0x2b6e06a843893a7)) (q (w 0xa941558289131d 0x251447742ab867a 0x17bc15349459242 0x17ec29e4add8bb2) (w 0x2b861db851095bf 0xa495c3151255 0x1f40a346698cd2 0x2b8e0cd816902d6))))) (q (q (q (q (w 0x2b8a572c4cd08b5 0x254049814705c2 0x1a8c35481850306 0x17ec29c40938336) (w 0x51e1848336812b 0x9ac3ef418385a6 0x26c05f418591c2 0x1aa628a852e8d47)) (q (w 0x1e62573c42715b1 0x135449147838f06 0x248e1698aa48f33 0x14c2552c02f02f1) (w 0x181c3174ae98a2a 0x9ac3fb4aeb8aae 0x28c1f54aed8f82 0x2bc6504865095df))) (q (q (w 0x2bce3ee826b11bd 0x2bd620b853f0719 0x2bde023804d0171 0x2be644d826b0f99) (w 0x282257dc9390675 0x12942854afd84a2 0xbf4176821295ff 0x2c0e30486429603)) (q (w 0x282257ac37115e9 0x2c1632b86530b2e 0x186c29e88790751 0x2c1e32785550bce) (w 0x2c2617a82750679 0x282410983250ca5 0x17ac2a7862e9617 0xbe419b82a50556)))) (q (q (q (w 0x19542ef86568557 0xbc11681d48cab 0x7960de81e4845b 0x79a116c1bb0459) (w 0x15442cf41e7837a 0xde61a583788b3f 0x11821adc34906b5 0x15442d0446188ca)) (q (w 0x15ce2a785728b43 0x7522b8c54f0ae1 0x6ec4c741d58376 0x23ee08088fa8caf) (w 0xd922b3c5470acd 0xd0c1b343658686 0x162e2a4858a86cf 0x16222c6c5490b19))) (q (q (w 0xadc4de45898a92 0x26f61818a88931f 0x160a517c20f145d 0x199c00145838a92) (w 0x197e32f80028ccf 0x102001c6650005 0x19e402046658cea 0x19d634480ca8083)) (q (w 0x802065c68b0195 0x1afc10046798d7a 0x80636182008d13 0xb12124c6c90491) (w 0x1c341ca42c58dd6 0x1af638783948d17 0xe5235fc7130729 0x1cec23e43958e2a)))))) (q (q (q (q (q (w 0x1b2639e847c8d87 0x174a23ec73f08f9 0x1e442e946eb8f1a 0x174e3c785d28e1b) (w 0x19d2332c7b70cc9 0x1edc36146758f6e 0xb163d582c48d87 0x1baa364c7ab0d91)) (q (w 0x1e1c12446eb8f56 0x1a663a886988493 0x32a020c7510081 0x1d4423e40cb8ea2) (w 0x1a9e38186a688fb 0x19e2343c7030d0d 0x1e8c34546798f46 0x1c0e3d2876e8d17))) (q (q (w 0x1a2232fc7a50cbd 0x1e9435e46898f4a 0x1a3e3c9868e8d7b 0x1c72383c7930e0d) (w 0x1de4001470f8ef2 0x8063bc82008007 0x1c22350c7430d41 0x1d0c38f47098e86)) (q (w 0x199e3a186668e27 0x1bfa35fc7430d7d 0x1c0433f46ff8e02 0x1bd638086f48cff) (w 0x1ac2341c7010d05 0x1c0436846b18e02 0x1c0643f80168da3 0x5a1cfc39f002d)))) (q (q (q (w 0xd2400b434d869a 0x1c5643e80168693 0x5a19fc33f002d 0xd3c00b434b8696) (w 0xe661cc8016869f 0x5a1d2c3a5002d 0x222c00b471d90de 0x1cee44780168e3f)) (q (w 0x5a39ec883002d 0x21e400b473f90e6 0x1d463f480168e87 0x5a3b7c877002d) (w 0x1f2c00b477990b2 0x5e40280168f0f 0xea200ac0150751 0x2c1d4478d9072))) (q (q (w 0x4600883a88017 0x1c021d4c8490f19 0x211c38a47019092 0xcfe41b833e8e2b) (w 0x1c721a7c1c1069d 0x214c38f471d907a 0x1cee42a873a8e3f 0x1cfa39ec84b0e79)) (q (w 0x21143a1473f9082 0x1d463f287508e87 0x1de23b7c8430edd 0x1f1c3c34779906a) (w 0x5e40080168f0f 0x29fa3c6c5f51379 0x1ac57a478f8396 0x4400a88868f23))))) (q (q (q (q (w 0xa523c9c8d30016 0x1eb4339875914fa 0x72c2ac86230f66 0x1e9637482ae8f47) (w 0x136400847ab8f7e 0x19b43dc47b7899e 0x19b62ac86091552 0x1f2e2ff8985052d)) (q (w 0xec44bc47e984fe 0x148429185470436 0x219c2bc8860900b 0xa0c0a286749073) (w 0x9fc537891e8507 0x216648d88ee8ceb 0x2bf235bc6b70b69 0xcdc3298655044e))) (q (q (w 0x17e427483230676 0x21be3ad8520844f 0x1e8c14a85c70db2 0xcea439c5590396) (w 0x104406048778642 0x1e8c2e5887290f3 0x21ce2bb86428f47 0xaba43ec2350181)) (q (w 0xdb444e487f84fa 0x93412c80b89107 0xce01982a29117 0x84c447ca2f0512) (w 0xcf419b878d049a 0x8b40bc478d8556 0x14842e38620930b 0x275a4dec8f7120e)))) (q (q (q (w 0x10fa517c42b0852 0x2936073812d149a 0x29be2ad83f5147d 0x173415081c30a45) (w 0x29f621f843701aa 0x29f253fc22f0ae5 0x28ba544c95d11ee 0xf0453f4af580be)) (q (w 0x179431786310546 0x12942314a7f8bbe 0x17a429e84f703ca 0x155c2bb862f0bce) (w 0x263257ec5b50b66 0x263631986310456 0x198e33185cb0ce1 0x1e32338c6150ca5))) (q (q (w 0xa923c6c2f90bea 0x84a447c289111e 0x302586c27304de 0x70c11681f700b2) (w 0x2c461848332961f 0x2c4e2e782851009 0x14542bc81dd0a5d 0x14f41b68542962b)) (q (w 0x2c6625489b2962f 0x2c6e1f783f50729 0x13d458d860f0d85 0x146431d86ea963b) (w 0x32458e85b50b66 0x1b1c3628667018a 0xaa413e82af061a 0x71c0e681db03b2)))))))) (q (q (q (q (q (q (q (w 0x4840fb81f50386 0x18fc27b40c581aa 0x2c6c30786408193 0x18d228cc4f50b52) (w 0x22c15485730bd6 0x17d40bc822d0112 0x2c7e2ad85ac963b 0x12cc254863f0d7e)) (q (w 0x1b1c362851909ee 0x12cc4024519861a 0x173c14281e90c8a 0x2c6415782b30b96) (w 0x2c8613482650a32 0xaca591c5e908bd 0x2c9e0948b2583da 0x13ea594c1dd0d51))) (q (q (w 0xa245694b2b8956 0x2c34597c619165b 0xc5448c4b318672 0x144c58b85349667) (w 0x2c5e0eb81e90a42 0x2c5a59ac28513b1 0x2c5e2d185770b4e 0x2bae2d68aeb0c85)) (q (w 0x13f258bc5fb162d 0x10e259bc5b30c7e 0xfbc1fa8b39945e 0x2cec06485b29677) (w 0x314094806100be 0x27d423e40c592ba 0x1a7c58d84290c1e 0x2cea4fac2010d8e)))) (q (q (q (w 0x2cf6030805f0242 0x2cfe2a385490b5d 0x2d060da81b303e1 0x2d0e1a28341086d) (w 0x7340ed80db13b1 0x7dc0fa8129038e 0xa2c30b82d0968b 0x221c3c9821302a2)) (q (w 0x22404d80a30142 0x30405f80850116 0x279a5a3c8d3109e 0x279e30b84e10866) (w 0x2d2620284110f25 0x2d2e02c8b47113a 0x34a5a6c69b0f11 0xa2c5a7c435022e))) (q (q (w 0x221a5a8c0fd02a2 0x2d1c44e806f00d2 0x2c343ed4b4787da 0x11f25a9c84f11a6) (w 0x1c440a684a90c1e 0x17c51786610d3a 0x2d1407380eb01b6 0xc3418a8313024e)) (q (w 0x1e8435d8b410d36 0x2cdc1fa83ef167e 0x1e7c4b1879d0f0a 0x2d5634d812a8d3b) (w 0x2d1a5abc0e70871 0x1a6c0934b4796a2 0x15743c485ae96b3 0x10a431f8b1b0d8e))))) (q (q (q (q (w 0x1cb43a9843909f6 0x2d1c40a80e716b2 0x213418683130612 0xc54417888511a2) (w 0x1d4c3c48b36968f 0x2d2e4f38b4a966f 0x2d545a58aa316b1 0x20bc1848b47166e)) (q (w 0x2d5459b4aa3862a 0x2bd259bc06307f2 0x39c096843900c2 0xb04161847c95eb) (w 0x28bc3348b451636 0x3ac06d81db03b2 0xfd459e812903ea 0x14f2160c4f507de))) (q (q (w 0x13d448c4b4786da 0x35443f82a89233 0x7dc0e1812910ff 0x28541574b5b8bea) (w 0x25745ad812116bb 0x1e5c374869b0d76 0x10e25afc6050f42 0x1ba45ad4b618852)) (q (w 0x8544ec4b5b8d36 0x24e4142828703b2 0x17c5a582af0566 0x2344426884f00c2) (w 0x2d2e5ad888511a6 0x14740ed8a2f086d 0x2d8e0fb81f5039a 0x18402f81211671)))) (q (q (q (w 0x36c0934b3996c6 0x18402f866896cb 0x2da65b2812b16cf 0x2da45b5cb1b09fd) (w 0x2c6459f8b4316db 0x24944b187851682 0x1e7434d86bb12ba 0x1e843cb87950f3e)) (q (w 0x254427d4b6f8c0a 0xe525b8c4a91632 0x16d42d9855b0afe 0x2db458d874d0f0a) (w 0xa14157474d96d2 0x71c0ec86c716e7 0xaba5bac1f703ea 0x2d9c5ba4b77850e))) (q (q (w 0x2dac35c8b6796ee 0x1a5c34a89010e96 0x1d365b8874d0d22 0x18442c081c713e9) (w 0x2cf4322864703ee 0x27d60d081a709ea 0x18145b8c6b90f39 0x2de64268b4116eb)) (q (w 0x2cfc3c1c7830c09 0x53c1624b7b91a2 0xe4c2e885c905ce 0x10ec37986c50d3e) (w 0x21fc33380030b1a 0x14740ee81db03b2 0x7dc0fa81c3039a 0x25742fa861f051e)))))) (q (q (q (q (q (w 0xe5b3877d16ee 0x1e543cb80c50d39 0x1e8435d869b0dd2 0x1e743c2879f12c6) (w 0x53e5af8b6e818b 0x25742fa8b430189 0x13ea062c6050f2e 0x3140a7469d8952)) (q (w 0x19c2062cb7b16f2 0x1f7a0a7c5f909d2 0x236c40c88331662 0x155c4b6869f90aa) (w 0x6ac5a182c10b6a 0xc242fa81a70342 0x2dbe2fc867096bf 0x13ec25284ab0d3e))) (q (q (w 0xfbc1fa8b1b15ea 0x155c4b6469f96d2 0xd1c446851f16fb 0xfe434f488d8682) (w 0x1a6c1848b5f09fe 0x10fa5afc9630d76 0x76c43f8b3b0046 0x2cf40fb81f50386)) (q (w 0x132c0908b609677 0x13dc3a2800307aa 0x16d42d98b670aba 0x25740d381a11676) (w 0xe2fa88f7111a 0x7ac290855d0d89 0xacc2e7828503b2 0x4ac02f8667055e)))) (q (q (q (w 0x2c6c214843901d6 0x2ddc00184ff16d2 0x1e8435d869b0dd2 0x1e143cf896312ba) (w 0x1e5c47b888d0f3a 0x2d7c001c5f50c0a 0x1e143cf895d0f42 0x1e5c47b888d0f3a)) (q (w 0x1952265c5f50c0a 0xc24160874594b6 0x1e8435d869b0006 0x22343cf896312ba) (w 0x15dc2da879711ee 0x17d44b685570b5e 0x22c4302879d0f0a 0x2de45bd80c50996))) (q (q (w 0x1ba435d8b4a8007 0x68441781a7102a 0x27d2062c1ab0fb6 0x2bf2265c9190dbe) (w 0x15e446385fb1106 0x1e243a9830915d6 0x132c37346df8f7e 0x3143df86df1232)) (q (w 0x2214468884d0bea 0x2cc4184893904e6 0x69c40a81a1105e 0x213c46981ab0fb6) (w 0x132c062872c8997 0x2cc449c82730612 0x6ac40a882f0fb6 0x234c42781a70342))))) (q (q (q (q (w 0x18bc1e08572818b 0x9bc30c898d0997 0x1f6c5518b5304e6 0x213c2fa85a3166e) (w 0x3143a680c511a6 0x31644288d1109a 0x257449288f50871 0x1b7e27d87490e8e)) (q (w 0x1d3619c8323105d 0x137c3c948838342 0x17e452f8b6f07ca 0x12440ae8170911b) (w 0x39c15488150516 0xaba4fac5f501aa 0x24045ae4aa38ba2 0x49c349869112ba))) (q (q (w 0xc8c4fac9f515d7 0x8ac441888d0612 0x15cc102822f046a 0x18544b686310782) (w 0xc45680c511ca 0xaa2001c5f50b46 0x18c2062c0d50386 0x1a745b548838c32)) (q (w 0x13a41918b6e95fb 0x89611281d4966f 0x49a5a5c4a50c89 0x145455a40d781ae) (w 0xc5425b864696bf 0x1ba435d8b6696c3 0xf043184b7b872a 0x18544b6888d16ff)))) (q (q (q (w 0x2e061b488fc911b 0x2e0e27384e10f25 0x29bc57a83ef09fd 0xe17c8002970b) (w 0x2c82589c1e91625 0x249447b87a10dd2 0x1e743c2879f12c6 0x1e543cb895d1686)) (q (w 0x6dc1584b218c0a 0x2c845c3c6e9036a 0x1902590c6050f42 0x15342a485ad09ea) (w 0x1e145908b898a8e 0x18143ca89250f3a 0x2e2e0ed82b09643 0xabc07581db1669))) (q (q (w 0x2c9e5bb8b270566 0x236c00580110e75 0x21403780c0966b 0x9840c2873b171b) (w 0x2e461308338971f 0x2c9c5c9c3090671 0x1ba4134826504c2 0x1e5c4ae8b430d36)) (q (w 0x2e5630287a1170e 0x61420284111669 0x1a8e03486a2972f 0x9840c28b97171e) (w 0x2e3e1918338830b 0x6840d388190ffe 0x23645c78828972f 0x9845908b951733))))))) (q (q (q (q (q (q (w 0x15e42964b218342 0x10140604b958a2a 0x2e6e042806f0016 0x4145cd84991639) (w 0xbe45908002963b 0x2e761fa84fe9643 0x4aa187c30f0c89 0x258c27f4b9f80be)) (q (w 0x14825d0c6050f3e 0x4aa0dcc1b30372 0x2e8e2a5852103de 0x2e842d581b916da) (w 0x23dc3d0869b0d3a 0x18143cf89630f2e 0x6160c288a0974b 0x61234fc3230d3d))) (q (q (w 0x11d434f881916a2 0x5ec5cc8b1b15ea 0xfbc13582610b46 0x44056418587ea) (w 0x2244138599017a 0xc84594864f0932 0x18542fc894311e6 0x20ac40d87ff094a)) (q (w 0x13ec41983390f8a 0x2c6c57a84751656 0x1e544d7879712ba 0xfbc1f6879f12c6) (w 0x1e8434d8b6907ea 0x2da40c28ba30c0a 0x13fc2d485ab0372 0x1e8434d82610bea)))) (q (q (q (w 0x2e943cf896311ee 0x18143cb895d1686 0x616590800304d6 0x2c6c1918b2b1045) (w 0x2e9445884ff0672 0x1e8434d826116d2 0x20fc302879f12c6 0xc0c288a710e2)) (q (w 0x4aa0c2c2f91642 0x2d2405f45a9964a 0x2c7444380690136 0x2d4444e869f91a6) (w 0x68440a882f13ce 0x1f6c13085a3034e 0x231a590c2f904d6 0x2c543218b17962e))) (q (q (w 0x24044d78925055a 0x1844142830d11ee 0x2db436386930d22 0x9a4132869d15fa) (w 0x2c9644288d1109a 0x1a7e4f38b510d3d 0x49a5a4c315164d 0x1a7c40a4b6d81ce)) (q (w 0x22745a4882f16da 0x2c943a986e90d36 0x9a413282610b46 0x1f6c44288d1109a) (w 0x1a7e59082f904d6 0xc7411a822f13e9 0xf042b983090646 0x23944a1896d111a))))) (q (q (q (q (w 0x17d42d18b210d3e 0x4644b7469f85f2 0x61434f88ac911b 0x99459340038006) (w 0x156428f418584d2 0xd041a388890d3f 0x1a6c374818512df 0x1e145c4879711ee)) (q (w 0x2e1c3ca89250f3a 0xc244fac6050f42 0x25bc5d282610672 0x2c86302879711ee) (w 0x151c2a6862311a9 0x27d45c38518964b 0x2c841698b25174a 0x1e5449289070f42))) (q (q (w 0x1e743c2879f12c6 0x18143cb88f712de 0xb8a28cc26904ca 0x2c8633c89f58dda) (w 0x1b1c58d4b49857e 0x188427f860b057e 0x15644de4b898c52 0x6ce0d988511733)) (q (w 0x1534428c62111a9 0x61c0b84ba38a8e 0x1bc08280850172 0x2e965a881190e3e) (w 0x1c7c00584111719 0x64c04d80a302aa 0xc8c5a88ba5032e 0x205c473883109d2)))) (q (q (q (w 0x168c46b889f15e6 0x2e9e0d081a704c2 0x7a431085cb0561 0x2ea64838b990ab2) (w 0x76c07580db0cc1 0x183415884390d82 0x2c825d5c5cb0b92 0x2c9c5d586250576)) (q (w 0x1ba45d48ba69757 0x2e9e30287970f42 0x2d440cb809b0e3d 0x20c45d28b8d0646) (w 0x2c6c57a8b2b102e 0x12941f683ef07ea 0x235413084fb09fe 0x227c47385a315e6))) (q (q (w 0x258c4ae87a10d36 0x6cc47b896f0f3e 0x2c6a579c6050f2e 0x16ac310854d0c16) (w 0x2e9c5b48af309fe 0x258c48387a10d36 0x6cc47b896f0f3e 0x205a579c6050f2e)) (q (w 0x1ba43cb81a71752 0x2c6a5d2c6050f42 0x5a427d84ff08f6 0x271c40b416981ce) (w 0x2c945d28b6902d2 0x6cc57982d305ee 0x241c3d086a70d36 0x23dc4b7879f12c6)))))) (q (q (q (q (q (w 0xc28c86050f2e 0x18fc2548b7a82d3 0x2d042d984f70afe 0x24620d9cb3f0d76) (w 0x6ca23dcb410582 0x1ba423d85b50ab6 0x24943cb895d0d36 0x1aec3cf89630f2a)) (q (w 0x1e743c28b3f0f42 0x13dc1ea8b388367 0x156c59f8b410b66 0xfbc59e8b628a33) (w 0x2cfc28c855b1682 0x15dc5368b3a8a33 0x2d042da85af0582 0x13a41918519167e))) (q (q (w 0xbdc0d988e70bf2 0x1a6c37488171062 0x258c4ae87a10d76 0x25bc3ce87850f3e) (w 0x69c302879711ee 0x1a2c4fa41b38342 0xfbc1fa860b057e 0x71c2da86290c42)) (q (w 0x2cfc4838b990ab2 0xc6410086fa8583 0xb040d945198576 0x23dc4b7828f034e) (w 0x18143ce87850f2e 0x76414286c48367 0x147428b81f10dd6 0x18402f84370cce)))) (q (q (q (w 0x2c6c5b1842908f2 0x257427d84ff07de 0x1bee2ae8a6f1682 0xe542d983d509f9) (w 0xaa2536cb3f1636 0x2c342eb85eb161e 0x1f742bb894b0cb2 0xfe42d780d50646)) (q (w 0x10e441884a507da 0x2cac27d84ff0df6 0x239c2fc8a6d0852 0xbdc5b28b6915fa) (w 0x235c5378b85102e 0x258c4ae869b10a6 0x1e5c47b896f0f3e 0x2cfc3d086bb1682))) (q (q (w 0x1bee302879d0f0a 0xfbc1fa8af50581 0xa3c0d986fb09fe 0x1e7c4b1895d0d36) (w 0xc3cb88f712de 0x2cfc3d086bb1682 0x18143ce878502d2 0x18842a68b4882d3)) (q (w 0x153431041b38c52 0x1cba4a5cb890df7 0x29b656586250c16 0x16ae4a585ab09fd) (w 0x116a4a5c1191341 0x183431249a189ce 0x17e432c4a6f85b2 0x16ac0d381b295e7))))) (q (q (q (q (w 0xa3c13282690b57 0xb02587c559107e 0x18842e4843901ce 0x5a44578559161e) (w 0x241c4b1878512de 0x1e7c3ce895d11ee 0xc14786050f2e 0x61631f818482d3)) (q (w 0x14840f98515162d 0x35409082a90386 0x10e41a987328583 0x19642f582c1087e) (w 0x61447285f90646 0x16b4252857707aa 0x20bc44288d109ee 0x205417b88ad0342))) (q (q (w 0x1ecc35d869b0dd2 0x1e143d6875912ce 0x6cc3d889630f5e 0x9a4132884d034e) (w 0xc0b488e30ab2 0x1a8c44342c1851e 0xc8c32c4733971a 0x6142ea85d711ca)) (q (w 0x16b41608b830aee 0x1ccc1f6841109ee 0x1f6c130888511a2 0x6844178b5104d6) (w 0x1a6c37488ad102a 0x258c3d787850f66 0x21340d381b30f62 0x238c2ac826904ca)))) (q (q (q (w 0x2274147800302d2 0x2d44399418582d2 0x2c6c595882f0583 0x227457a881516d2) (w 0xfbc1fa869b12ce 0x13fc3d987ad07da 0x2344426828f0b56 0x9a41328261110a)) (q (w 0x16ae471826b0fb6 0x2e640d981ef1455 0x1d4c3a4869b120e 0x213414781850b56) (w 0x5a44718559115a 0x61613482650006 0x16ae1f687331139 0x4840d981d903e9))) (q (q (w 0x25745cc8439038e 0x16bc3c487810d76 0xc8c27486590aee 0x172430488e50bf2) (w 0x156442686210c0e 0x25be0d0882f034e 0x1874515c31d1659 0x11ec5a98b0f91ca)) (q (w 0x259c3c285b50b56 0x1ba434d86bb124a 0x1e9c3d687af0f62 0xbdc5a8896f0f66) (w 0x6ac40a882f0fb6 0x234414781a70342 0x2da223dc559110a 0x2c6c4268b990d26))))))))) (q (q (q (q (q (q (q (q (w 0x16ae44288d10c16 0x10e4396869b16d1 0x16ac0e382e301ce 0xafc2e4884d051e) (w 0x182c58d86f50c52 0x11ec51f88d10c42 0x238c4428559115a 0x2d4c57e8b0e8b57)) (q (w 0x20bc5a8873316d2 0xbdc44288d1109a 0x2da458d47af8fb6 0x20543d7869b1656) (w 0x1a6c4b38963170a 0x16ac3d987ad0f62 0x28fc1f683f9113a 0x2214468884d08f6))) (q (q (w 0x5a44718559115a 0x1a22001c1850006 0x9b459386cd061a 0x86c2a3869b0dd2) (w 0x8ec11e864282d3 0x5a60d58169030b 0x13dc2e5863d055d 0x25745a186e902d2)) (q (w 0x8f43234169970e 0x1dcc368826d0476 0x5a41d784f50ace 0x1e5449287970f42) (w 0x86c302879f12c6 0x22457b41698356 0x1a404d811900ae 0x2e34598873b1272)))) (q (q (q (w 0x215446d87df0836 0x11ee5a8830511c2 0x9840b4896d1066 0x6ac0d085f50aae) (w 0x181c4394169860a 0x18bc2e08b970612 0x1f0c17c841b0672 0x69c0d581691026)) (q (w 0x18143ca892504c2 0xffa0b4c5f50aae 0x159c3b88713143e 0x13fc27d83af079a) (w 0x2e34351871e8b57 0x237c31ecb510836 0x5a440b88310fba 0x16ac0d381a10356))) (q (q (w 0x1e8434d82610436 0x5a6302879f12c6 0x2bdc0cb80891271 0x1a404d811900ae) (w 0x212c3ec8b1d0e7a 0x279c5a88305119e 0xea41b48aee8b57 0x153c2b4856b1272)) (q (w 0x245a3b8c41b0b82 0x11623b9c7a10dd2 0x177c2f4837b0702 0x15ac31785c10b7e) (w 0x1dc43eb87c71272 0xc243b986430aee 0x24944f385ab0672 0xdee18285f50f2a))))) (q (q (q (q (w 0x77421c85d10559 0x14fc0ea882710fe 0x15dc2e085c30ad6 0xce418487730c86) (w 0x20b43e2841b171a 0x1e5c4ae87a10dd2 0xc142fa8795124a 0x13dc5c989188703)) (q (w 0x1ba41c0837b094a 0x258c3ca89250f42 0xc140d581a10f3e 0xc145c7847a86f7) (w 0x11ee2b5896c8703 0x20ac40d883311e6 0xdec1c0882d0672 0xc140d581a10bea))) (q (q (w 0x16ae2bb85c086f7 0x24e43b9856b0c86 0x106c19c8b970612 0x1f0c40887ff05f2) (w 0x6ac1bd88131002 0x1e5449281a70342 0xffc5b4872086f7 0x1ebe5b483948ee3)) (q (w 0x1a6c439ca1f0ee1 0xf341a986050f42 0x245e34d8b9e90ff 0x6e44ae8b4310fd) (w 0x5a443fc66b11ee 0xdec27f84fb0f2e 0x1e7c4b1800304c2 0x15ac47949198c0a)))) (q (q (q (w 0x20c431e87dc92df 0x69c0d081ab102e 0x13ec1e688728c7b 0x246446f863d09fe) (w 0x5a40dc866b06a6 0x1e8434d82610006 0x2d0c3cf896311ee 0x5a6302879712ba)) (q (w 0x228410a8185164d 0xc2419189390ee6 0x22643e688211662 0x1ba441d8897107a) (w 0x1e5449287a10d36 0x18143cb895d1686 0x6e617c81ab0342 0x9b42b387030d99))) (q (q (w 0x201a366c21b075e 0x6e644f81a70372 0x1c0e345876d0acd 0x20ee2a3821b075e) (w 0x13ec27f887f0f2d 0x21ce302879f12c6 0x20ec4b6869d1141 0x13ec1e68b430aae)) (q (w 0x257417c887309fe 0x18143cf89630f2e 0x5a40dc889f0bea 0x151c38141698006) (w 0x15ac49c83388373 0x8e455581848e07 0x19e4365483b8476 0x1a2c38b487384da)))))) (q (q (q (q (q (w 0xab243fc3ff0e2f 0xdb422c4919861a 0x86c2b34aab8bf6 0x2466142891895ef) (w 0x4ac57ec1ed0561 0x2922587c69b0dd2 0x152c2904a498386 0x9b43688394962f)) (q (w 0x61410c85470ac6 0x2b2c25484b30c42 0x8e415946d18c12 0x86c5d58b1d8476) (w 0x8ec0d94b279686 0x18a431082190ee6 0x2c9a3b9c797120e 0xa3c5c387730a8e))) (q (q (w 0x25743d0869b0dd2 0x69c3028797120e 0x2c9e11d82ac8ee7 0xffa37dc5470df5) (w 0x183438986210ac6 0x1bec13688730d9e 0x8643144b2d879a 0x1c3c1ff4b398aca)) (q (w 0x29b457a82e30de2 0x241c37d87a10d36 0x1e7c4b184ff079a 0x18143cb895d1686) (w 0x158c1a9866a8e1f 0x2cb40ff870e94db 0x258c27f89071672 0x18143cb8a6d0f3e)))) (q (q (q (w 0x7fc595887e83ff 0x13fc1e689070df6 0x25745a1879f12c6 0x7fe302879714da) (w 0x9b4367871307fd 0x241c59c81ff03fa 0x1e7c4b184ff079a 0x287c302879714da)) (q (w 0x7f630287a10d36 0x158c1d68a370c41 0xa3c3b981fc83ff 0x13ea0fec1690006) (w 0x258c0b481fd0ee6 0x1aa20b4c6050f3e 0x20620fec23d0472 0xe0647388a10702))) (q (q (w 0x4b2367c58f1191 0x1e72387c06101d6 0x180c29087138eb6 0xd4c51747738a2a) (w 0x28de5a18439087e 0x14b24ebc0db13ad 0x293a57ac3d107aa 0x1a6c3d04a4f85f2)) (q (w 0x2cee301812b165b 0x7bc2e786cd0a41 0x1ba40958b0f163a 0xe0441941ef8d36) (w 0x239c27488308d9b 0x14fc1b68094961f 0x20b440d896e812b 0x2dbc4b683230a9e))))) (q (q (q (q (w 0xb0c18c496f8bea 0x2d262c785c2967b 0xe461c9839107fd 0x24e20f7c06303dd) (w 0x1c0c31943938ad6 0xaa42f586308e07 0x269a5b1c5f505f2 0x18124d3c51f05f2)) (q (w 0x163c32a4b7b965a 0x239c4648b0f170b 0x15dc5944b8991be 0x2c3c1918b890caa) (w 0x14ca5c4c8e71062 0x163c29f8b9786da 0xdb420d8388974b 0x228446587df0a7e))) (q (q (w 0x151c58b4ba791c2 0x159410c8622962f 0x2eae01b83489753 0x7524f1c9e31751) (w 0x3140964ba98ad6 0x2ebe00f81f2975b 0x2ec60e6806103ed 0x7da5d9c1eb0561)) (q (w 0x214c54e4bb594a2 0x163c29d4a9d85f2 0xefc1ad4bb78bf2 0xd1c4d388889773) (w 0x2dd40fb43418682 0x22264c28b62868f 0x9e413887c70425 0x208413c8702930b)))) (q (q (q (w 0x226c41e88990f9a 0x9e431e4703913e 0x18f60d588df0fba 0x1b3419c83090c89) (w 0x18644c286cd949e 0x262c2a7856b0c0e 0x27624c2ca4f0c66 0x71c14282870626)) (q (w 0x75c0f882b10566 0x20b408c809b00ae 0x23343ec88e10e7a 0x2d0402c805f130a) (w 0x3f408287031762 0x3540948a4f1112 0x1aec34d86e91112 0xd043ca89250f42))) (q (q (w 0x293c302879711ee 0x18c430386cc80af 0x15c40987c304f2 0x18143ca89251286) (w 0x69c52787030c7a 0x2eaa02bc1a10356 0x198438d43418376 0x18c51b83ff01b6)) (q (w 0x19aa366cb4300be 0x4aa38dc3ad075e 0xf3438786fb0d9a 0x2d0c03187708d9b) (w 0x13fc27d871b079a 0x1e5c4ae879f12c6 0x4ac30287a10d36 0x18145bc87a10d36))))))) (q (q (q (q (q (q (w 0x25be17c896e8ee3 0x1dc60b480030ee1 0xb8c4c2c2bb055d 0x189433082230dde) (w 0x17442e4842b0c42 0xa3c02f81210872 0x269e5a18bb1034e 0x174415782bb1689)) (q (w 0x6cc28e84371476 0x2d0c34d86e903b2 0x1e5c48386fb12ba 0x1aec0fb81c703ea) (w 0xa3c4d386050f42 0x1aec37489a7834e 0x1e5c483895d0f42 0x12cc51b4b638c0a))) (q (q (w 0x7ac0ee8b17174e 0x10fc2e883510562 0x16402f81210872 0x1c0c31e85f51286) (w 0x6ac0d081a7149e 0x1f7c13c88e0974f 0x233c425898c9757 0x2eee2fa827904de)) (q (w 0x1f545ad830d1689 0x7d40ec8bab1776 0xdec4a18057174e 0x293c381863d0bea) (w 0x23dc5d88b4316c6 0x1ba434d86bb12ba 0x18145bc87a10f2e 0x1dc40d581a1034e)))) (q (q (q (w 0x190a02bc1690006 0x292415847038c22 0x144c29147d583e2 0x180c3b3879c9493) (w 0x17d4181847a968b 0x4400a881e96b7 0x13a42a783c10016 0x25bc4b6847f09ca)) (q (w 0x1dc24b7c2f90bea 0x241c4ae86e9134e 0x1e8435d8b410f2e 0xe024d3c1690c0a) (w 0x2e244b788331756 0x18143ca89af134e 0x6840d380570006 0x2f21c0c7710356))) (q (q (w 0x139c205819102da 0x5b608c809b0022 0x2c051840b0179 0x22640b6871d010a) (w 0xb4c5658a4e82db 0x1e845c38b6292df 0x9e41bd49a78c0a 0x20c441688210f8a)) (q (w 0x5b25a0c1ab0342 0x9e424c849116a2 0x226c40387cd113e 0x84c49c8b2e82db) (w 0x9c43e187d70f8e 0x2cc23e3c27504f2 0x1f644098b0d0636 0xdec3e388cf1096))))) (q (q (q (q (w 0x269c5a0816d0c7a 0x69c4b786050356 0xc02b87710702 0x541a5405782d2) (w 0xeb41d788f082d3 0x2c1413a833882db 0x1df42c4437b8646 0xce41c985c48703)) (q (w 0x18f659488a48727 0x1dc64ea85770b1e 0x13ec27f81ff0d99 0x257447b890712c6) (w 0x1e843cb879f0d36 0x18f2366c83f0c0a 0x1dc432a85f70aee 0x2c008873e8c7b))) (q (q (w 0x4aa3b8c8a9002a 0x18f425284f903de 0x1a6c47b89af12c6 0x1e843cb87950f3e) (w 0x22ac5ad88f30c06 0x7be45788a91082 0x2d6c4798b450c79 0x1f5231ec8a91082)) (q (w 0x1a6c35d812701aa 0x22943d081dd0dd2 0x165432885f70c06 0x7bc31e847f0ee2) (w 0x2d6c4b688f30782 0x17d417c894d0c2a 0x22a445586cd115e 0x1c6c3d741ef9082)))) (q (q (q (w 0x1e5c4538871107e 0x13fc1e687a10d36 0x1e7c4b184fb0952 0xc0f788b10c0a) (w 0xc3417141ef80ae 0x1afc1ca86f316ce 0x1ba425984a90da2 0x1e5449287a10d76)) (q (w 0x18842b285631596 0x18243018797120e 0xc341898b208c7b 0x18842b2863d11d6) (w 0x20fc14786091596 0x2e3c45888a710e2 0x1e5c48381a11046 0xbdc3018795124a))) (q (q (w 0x1f3c13c81a71012 0x16aa31ec8ab0356 0x181c3b886430816 0x18cc31784990922) (w 0x2cc418489390ad6 0x249431e88af0bea 0x2e3c45886030f2a 0x208c3e782f704f2)) (q (w 0x69c0d081ab1012 0x22ac454884103de 0x14ca02bc00300ae 0xdb42c784630bda) (w 0x158c1ca41ef8a7e 0x7942f386588817 0x163c5db81ef0a66 0x10da0f7c36d0bf6)))))) (q (q (q (q (q (w 0x23cc582463d8852 0x86c10b89e28d9b 0x2bc2368c90711ee 0x1f5613a827111e6) (w 0x159418683130d8d 0x240435c862116ce 0x1a4c3488697120e 0x2c74589483f8c12)) (q (w 0x249432248f1855e 0x269e3bd858892df 0x7ba4f1c0571139 0x155c2d541ef8a7e) (w 0xeac3c945ab9652 0x194c4bc85950c36 0xc2418583110caa 0x2bc644288d1109a))) (q (q (w 0x2ca42bb887d0b81 0xacc43ec6e50ece 0x20bc25584b515e2 0x18c3ed841b171e) (w 0x9d417a821500b2 0x213c46984a50d9a 0x7ca589c1dd11ba 0x1dac34d86bb175a)) (q (w 0x15dc2eb85eb1652 0xbd419186550ca6 0x213c46985f90d9a 0x23940f788c703ba) (w 0xaca590c8ad094a 0x12d457889039206 0x2c4c590882f0956 0x234c2fc86cd042a)))) (q (q (q (w 0x7bc46381dd109e 0x22b446e84a511ca 0x1884334840a95e3 0x1d2434d890701ae) (w 0x173c5d940d78ea6 0x1ba43ac851f0a4a 0xeb431087b30f5a 0x35c27f887f075e)) (q (w 0x2214468884d0c12 0x102e031805f00c2 0x23431786170f25 0x24d419c89390ad6) (w 0x9e4469884f11c6 0x28c51c840b011b 0x30405f88150142 0x1f6c13c841b0582))) (q (q (w 0x234c427805900c6 0x38c06b440b91ba 0x1d4c34d812d173e 0x21fc1d68a4c81af) (w 0xb0440a80d709fe 0x234442680af0836 0x1eba06bc8dd110a 0x1a6c48386210ac6)) (q (w 0x234442687530e92 0xc345b940e3910a 0x24043688b1d0d8a 0x4ac3498691107e) (w 0x234442683950d7e 0x9e406b4563910a 0x13fc2b183f70fb6 0x22b430488dd01c6))))) (q (q (q (q (w 0x38e5aa875281af 0x1ae415988f116cd 0x1a4434b88f71202 0x21341ca8b690d26) (w 0x10da2b1c88511a2 0x1a444ae89011546 0x158c1a9812b0d26 0x99c0e38bb48ac7)) (q (w 0x21fc1ca897916d2 0x1f1c16088148da3 0xd4c1fb8a4d0fb6 0xc4c27f83ed0da2) (w 0x21340718563061a 0x12a4259888511a2 0x237425b882f05f2 0xb0613c833881c7))) (q (q (w 0x12cc06b80e311c5 0x12dc41788ad0952 0x106c1c940d795e2 0x102c06b40e384f2) (w 0x12cc25484b7105e 0xc02b88ad15e2 0xf4c29840d793c6 0xe4e0ee85151652)) (q (w 0xa14143831113b1 0x21f4205c2b10566 0x17c03187db0836 0x2344426805900c2) (w 0x77413a8215110a 0x237442788d30d9a 0x194c2eb82a88ac7 0x9f418480d50386)))) (q (q (q (w 0xac4159812303e6 0x1b46374869b0d76 0x15dc32a83091205 0x158c368876b1652) (w 0x234c2fc86cd05ea 0x7bc46381dd109e 0xbd413a874d11ba 0x17e4469884f0d9a)) (q (w 0x163c540456391ba 0x86c29046d18a7e 0x23dc20581c703e2 0x1dac3b186e90d76) (w 0x52c23e85d28817 0x238c14384310c16 0x1c142b4865f0d7a 0xe4c2bb83650b82))) (q (q (w 0x21342058b290a62 0x14541d5888511a2 0x1b44463814b83ba 0x17c03187db04f2) (w 0x1b42218c40f00c2 0x1022e9c58f0faa 0x7340a5809706c2 0x1aec0fa81f304c2)) (q (w 0x7741c9876b0ed2 0x162c0e38a208083 0x2ca40f982850622 0x26bc35c82b10566) (w 0x77434886971202 0x174c463812b0082 0x20bc3c9840f0862 0x158c26f84e909ca)))))))) (q (q (q (q (q (q (q (w 0x213442788e50bf2 0x237445688d311a2 0x35c4f1800300ae 0x26bc2d586208083) (w 0x13ec3a48747120e 0xc4c36240978c12 0x19143338565061a 0x15dc320414b8c42)) (q (w 0x1d1c29f89250b86 0x182404b84fb118e 0xd401b82a8812f 0x15a4109835b0512) (w 0x17141c485930ad6 0xd8629f836d0b86 0xe4c298870b06c9 0x1d1c34d89af16d2))) (q (q (w 0x10c60ee85150ea6 0xd9438d87630a61 0xe44385851510fe 0x23406043918e42) (w 0xf241c9840b105e 0x9e444288d1109a 0x77428a88e305f2 0x1a4c4ae8a36811b)) (q (w 0xe443348b6901b6 0x77421884f9011a 0x24d417c8361118e 0x2134427809711c6) (w 0x35c44288d311a2 0x18402c8041115a 0x1f6c20d827900be 0xc02b88dd00c6)))) (q (q (q (w 0x1c3c0a5408d93c6 0x241c4928b9f16ca 0x1d4c3a487470d36 0x2344426860909f6) (w 0x95c1094097910a 0x179c30c85390a66 0x52e31986310ad6 0xb44073830915d5)) (q (w 0x12442428289102a 0x16442c987930426 0x170c2b585690c56 0xbe4469884f0b8a) (w 0x14ec2dc862e86c3 0x7d410981d70c32 0xe46130827504e2 0xd84205c3ed09f1))) (q (q (w 0x1a5435c83910e96 0xdb40a5812b0d2e 0x234c42785fb0a7e 0x245c218436185f2) (w 0xd8446384fb0ea6 0x213404b88e3126a 0x23446e88ad110a 0x35c4f1800300ae)) (q (w 0xdb41c640418082 0x1e4a04bc53f011b 0x1cca06bc403081e 0x2d4413c889d0836) (w 0x6ac40a882f0fb6 0x237402081a70342 0xe0018057115a 0x18ba020c5570cd5))))) (q (q (q (q (w 0x15e10989db0ad6 0x2e7c5b2870f0cc1 0xe4630489de86c3 0x10c632785e70a65) (w 0x2c1227cc6e90ed5 0x12a435f4563864e 0x12a438845ab8966 0x914359471b8966)) (q (w 0x236c00a8b34848b 0x228427488208e97 0x1d66528812a8e9b 0x61c05d476983ea) (w 0x1dae2c685ae830f 0x2baa3d7c5590b69 0x96c51c47c781ce 0x97e563825f1506))) (q (q (w 0x84a1fbc3f709fd 0x236a41fc27504e2 0xa8a43ec5550c9e 0x21f2478c1bf0376) (w 0x19dc348487d8aa2 0x24d65ad88f2922f 0x28ea4ecc5eb054d 0x19aa4f1ca8905a6)) (q (w 0x9e419e4a218ab2 0xda41b78168949b 0x54008873c82d3 0x182c3104a51919e) (w 0x2bc61b6845a95d7 0x2c4e1b484e708b1 0xece1d9835b0715 0x14e429982571405)))) (q (q (q (w 0xe340158384963b 0x2cbe1ad83849643 0x2cd627d895f0871 0x167a019c0330549) (w 0x2dbc4ea8b4184b6 0x2d8e5bf896c96ab 0x1bc1ac8411070d 0x2c543b0862096cf)) (q (w 0xd323b0c5590c12 0x25443204b69886a 0xd6c1c3495189f6 0x2de6304864096e7) (w 0x5e25bfc5950ae9 0x2ea41514b878116 0x177c2f2862f0066 0x2e2605187928067))) (q (q (w 0xd9257acaf509f9 0x269421b4ba7807e 0xdbc1a6475d8eba 0x2ea60f182b086df) (w 0x14b25d5c6c50cce 0x2bd657a83cf0796 0x11625d6c4b509f9 0x14fc2994bb389be)) (q (w 0x17e45d24bb58b1e 0xd5c075843e974b 0x2eee2e48ac8976f 0x5725dec74f09f5) (w 0xe6c24f4bbf819e 0x258c3cf449f8946 0x2425e0c4fb0947 0x9605e80bf004a)))))) (q (q (q (q (q (w 0x136c5e1c4010a1d 0x15e43048932978b 0x64412c80aa9267 0x12c0564bc78326) (w 0xf0c0b780909793 0x2ec05f8229005a 0x156430487b4805b 0x1c4081814082df)) (q (w 0x23cc17a8a968453 0xaae2fa82aa8f6b 0x4fc085800d00ed 0x1f5254bcac10276) (w 0xde25e5c5f70b1e 0x44c4b44bcd8092 0x253c222496988ce 0x16e44b6494f89f6))) (q (q (w 0x297c2cb8b01066a 0x1ee64ee87b8979f 0xd324eec3f90b69 0x44409f4bd180d6) (w 0x16cc51e84fe97a7 0x2c244798336947b 0xce0198a7e97ab 0x29fe09d80450281)) (q (w 0x277e4ef85c9129d 0x18a25ebc3ed0711 0x184432249099212 0x128e25184f697b3) (w 0x2f3a5edc0f31289 0x2c345064bcf926a 0x27ac27d42eb85d6 0x2f762bf864093d7)))) (q (q (q (w 0x2b1a34fc5150d3d 0x2c3419942eb85d6 0x182416f8928958f 0x2f8628a852097bf) (w 0x2f8e253842d129d 0x18244a0c9410c85 0x2f9e20b850e97cb 0x11dc21c4be988ca)) (q (w 0x111c566860088ef 0x2fae38985fc959b 0xcf419b82cb0cad 0x1e5c4ae8b4297db) (w 0x24043ca4bef8c02 0x1214244850a97e3 0x27ec4cc829697e7 0x65a5fbc0f317eb))) (q (q (w 0x283a5fcc65504ba 0x6744a74bfb8346 0x2fbc4424bfd8962 0x105c232850697df) (w 0x17fc389851e97ff 0x300620e850c8e27 0x193a601c36b0a65 0x2e5a602c5f70b1e)) (q (w 0x136432a4b978bf6 0x30264dd8436980f 0x18ca605c5fb08bd 0x17ec4b24c0d85fe) (w 0x2fb65f682a092cb 0x2cba607c4dd0ca9 0x1e9439c4b2f9642 0x304653d875e8f4b))))) (q (q (q (q (w 0x1d7a609c4090a1d 0xf8422f4c158ce6 0x1bac3704c1788ba 0x306e191815c9833) (w 0x194a60ec1a109f5 0x1baa167c2cf0596 0xc5448f4c1f84fe 0x10cc60d86529843)) (q (w 0x1172167c2cf0bd2 0x117a60dc45900a6 0x257421b4c2380a2 0x193c5a08652984b) (w 0x309e0d58a0e9683 0xabc614cbf10c01 0x118a616c5cb1857 0x17a44c9437586ea))) (q (q (w 0x30be2dc83389327 0x2232570cae10c65 0x9fc14b4c3189ae 0x4e415b810a9867) (w 0xc5456b4c35827e 0x30e62068508986f 0x34a61dc4dd0a19 0x43c07d828b086a)) (q (w 0x93612685c0987b 0x19524dac4cd1369 0xaba61fc3db07ba 0x1c41c34c41862a) (w 0x142624a85089887 0x9fc622c1dd0561 0x2592624c6e9188f 0x100c2e14c4b886a)))) (q (q (q (w 0x1bbe34786ee989b 0x116c03583db070d 0x1ac09c4c4f822a 0x314e0f582b298a3) (w 0x4fa62ac43308b9 0xe6c2774c5780d6 0x316e26a864e98b3 0xaa262ec15905a1)) (q (w 0xef41ad4c5f860a 0x49a630c3851642 0x101c5bf4c6381da 0x24741584407872e) (w 0x11741bb8b6896ff 0x16825b4c5fb08b6 0x109c5664c6584a2 0x319e01a835a959b))) (q (q (w 0x14ea634c5f70a65 0x25e2635c58f0bee 0x242a636c30d0626 0x1014577490b8c12) (w 0x38407a866895df 0x4400a875098df 0x26d2638c7f50016 0x56a4dac48d0866)) (q (w 0x1034008415b8596 0x24741574c738802 0x84a63ac8ff1202 0x18b411982c7858e) (w 0x2c5284c778c62 0x10cc5d94a51919e 0x56c0c84bb38bf2 0x182416f862482b7))))))) (q (q (q (q (q (q (w 0x31ee16e862498f3 0x18ba63ec1a309f9 0x31fe2ec85e705fe 0x32063628b8b0ccd) (w 0x97612e83e90b3d 0x23fc158803f088d 0x320e3d087950dd2 0x1122642cb7b024d)) (q (w 0x25642984c8786ba 0x322625b84fa92b3 0x4b2645c5db01a5 0x26f43cb4b2d965a) (w 0x25ae4b58444991b 0x2c72647c0630259 0x17c41534c918bf6 0x180c5f882b09927))) (q (q (w 0x6d60db81b5192b 0x23ba0dbc5730c5d 0x17dc52f4c9793e2 0x213264dc58f1933) (w 0x6a450741b5836a 0x19642f48462909b 0x11762f4845c993b 0x2482375c4270dd5)) (q (w 0x12bc3204c9f92ba 0x17dc3294ca18c12 0x156464685fe9947 0x28e44798aac991b) (w 0x3132556cbd51612 0x11ac4b94bd58b2a 0xf1411a857292e7 0x32963198c4d82f2)))) (q (q (q (w 0x18c219ac2d30669 0x165c5804ca7892e 0x32ae1ed85109953 0x312a4ccc9990871) (w 0x1640f94c4b821e 0x32be2348964995b 0x143a570c49315c1 0xbfc4cb4cb1883a)) (q (w 0x32ce2ab85bc932f 0x319a65ac2d30679 0x11946184c678776 0x312e2348c4a9863) (w 0x2e3a3c8c46b0f21 0x3741414cb784f2 0x2d8e30a8b628507 0x174a203c3a3080d))) (q (q (w 0x17e45aa45d38bee 0xce2ea803296ab 0x15a167c5e3059d 0x178429d40578bea) (w 0xe742e945378a6e 0x34606882ce8a77 0x2cc2167c5f5179d 0xd41d945d385fe)) (q (w 0x72c4c443b38716 0xc1e28a83068bc3 0xc1a54dca9b0fd5 0x9140f8430797d6) (w 0x2ca40ee81fd048e 0x9fc33b86b283fb 0x10ac386424583ba 0x169c57b86670c16))))) (q (q (q (q (w 0x1484402801d0762 0xf4624875f0a46 0x1db412281f303e2 0xe4c5f786c50cf2) (w 0x7f428a81dd0a62 0x2ca42a481cb04fe 0x28bc38641fd836a 0x6d41d881b90c1a)) (q (w 0x184c214870c848b 0x169c10d81fd048a 0x31243af85230a42 0x2ca42a4839317de) (w 0x14c40f9803d03e2 0xa62122c51503ba 0x12444c541d183a2 0xef431945a78c2e))) (q (q (w 0x240447f8b7e8c27 0x1c3621784468cef 0x262e14c8c150a45 0x142c286841708e1) (w 0x245648a88ee95ef 0x17444b84b31824e 0xaf415649718b96 0x28b42974bcf8576)) (q (w 0x328a11ec23d0476 0xc0c3194a2d8c2a 0x125c65243038ad6 0x2fc41574beb85fe) (w 0x34002810a982b 0x1af43a084c89947 0x1d062bc85ae8993 0x10da65cc2870561)))) (q (q (q (w 0x288e483895d1446 0x3da65dc2430b19 0x1a360da865b0d1a 0x32f608780fb0275) (w 0x32fe30186770f29 0x330625b84b11161 0x330441184af1065 0x330e2cd86589983)) (q (w 0x1f163e281a90ffd 0x1f140ce81a30f85 0x14f42a88a8c8f8b 0xfe444d4a8d8bee) (w 0x2c00a8786998b 0x142a663c7d70022 0x13542314cab9956 0x12542864cc98bf2))) (q (q (w 0x90c2d94ccb8826 0x17245ee4ccd8472 0x100426c850c97bb 0x2a861918aa0999f) (w 0x142c55784cf0ee1 0x334644888a312ae 0xb1a669c1cb1919 0x5cc0ba82590462)) (q (w 0x116a12cc1930322 0x116a163c05100aa 0x2da266ac0450092 0x4c00384d7022e) (w 0xec42ae897899af 0x33660da85230a42 0x2a562fd836d1529 0x336e002806916e5)))))) (q (q (q (q (w 0x190a66ec4bb0889 0x1c2c1b34cdf985a 0x3ac670c6690e17 0x2d940958127007a) (w 0xd5421d4ce3836a 0x1c1435e865f01d6 0xacc5bb803f06ce 0x23fc2238ce30302)) (q (w 0x12ec374869b12ba 0x2b443d087970f2a 0xd560da84270c06 0x1abc13482650401) (w 0x320c0d881f5050a 0x1a6c01f8b9f00be 0x23fc22387a10d76 0x39c67081b50f2a))) (q (q (w 0x23fc22380eb01b6 0x1abe0da84270f2a 0x6d425c84bf12f1 0x1054204800a99c3) (w 0x24e0da809299c7 0x160a571c1b515c5 0x6d44024583836a 0x196e0da865a900b)) (q (w 0x28ba32fc1b50cbd 0x6d43344a2f836a 0x19860da86608cd3 0x1b12333c1b50ccd) (w 0x6d436346c5836a 0x1b060da86c08d8f 0x1a2233cc1b50cf1 0x6d41004689836a)))) (q (q (q (w 0x28de0da8a368403 0x25e20d9c1b50365 0x6d44394979836a 0xd860da836090e7) (w 0x14624ebc1b513ad 0x6d45d54519836a 0x31b60da8c6c9757 0x3202637c1b518dd)) (q (w 0x11fc27641b5836a 0x3e407f888689db 0x339633386c49903 0x339e2c486610eed) (w 0x1dba674c65b0cf5 0x22dc00a800b0022 0x33b6334839499d7 0x28da677ca9f0679))) (q (q (w 0x33c61c9853106c6 0x33ce23f83e518e1 0x25341e086cd14be 0x24d417c85f512da) (w 0x2d6e5ad87f50fca 0x25744d780d519e1 0x7343cb87950552 0x7743b986030386)) (q (w 0x17942fc87f90fda 0x326c3f8851516b6 0x1f943f987f5126a 0xbe42fa896d0aae) (w 0xee7 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,99512312578073),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(18,62871669684270893469147278),(19,846777897163235461),(22,8154397711225463095432),(25,1139546508028739765),(32,27986337860),(43,626473226634512921529914081442),(70,70126220906306276918108296),(73,571695147764778931615472001036682401054737),(74,8892371099301170454694),(75,72846304000439192561197192),(98,9002857884217954836501),(100,12987079846073605947455),(101,15827675737901775355923),(104,1148539965200294043),(107,1085487370991116408),(113,5132046387553528812584053972918417),(146,369312763308310536),(163,12617973823),(165,344406634034364812308690808682165185249442),(167,1148557007630352543),(173,549711270947250233615007760526),(180,579421832775745762476176982148),(182,1711554783766782029),(183,4686036006805436874800),(193,12348547133),(194,1720444884831576111),(195,62870009382717121824391304),(217,114852565035825549130694684),(218,6287809440369762403201131292540932),(219,76473782561672414241456300),(220,307042983687519092713074475052),(232,1387137825643855877),(234,11544076420),(242,12819161239),(243,15436406918),(247,9408924972110560551113),(254,1612345295340216364),(255,1711563579859804237),(256,1806001728584532012),(274,11879620740),(275,1148536114828820639),(276,7969898764534845481093),(278,1351821),(286,13209264929288661360678),(288,170427658133519),(290,108209781791900849223794692),(292,128452426897000134244352014),(293,104465954103463),(294,8892402629995650343087),(300,4746633559128831128088861266329748),(302,131957436235919),(303,8633904988344181579921),(321,15237379929192672763923),(328,38388006918203397829607477),(336,846777897163456660),(341,1139511872942522516),(352,132503903371409),(354,126035017979635242799349786),(355,999917878961823879),(356,66498963570875804693971084),(358,9076897086833086128283),(359,631425893670518145924359168162),(373,8633904977898619773073),(375,8633927506343123763357),(377,9335106447525364908189),(385,1139543211641315501),(387,66527366250549),(391,14093884496543291498527),(410,104465954111549),(415,80273342496835),(416,108312969494662),(419,66523675000840),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(423,124804368744580),(426,299613529804809461288430460953),(429,13691822212),(432,1788082988123422745),(434,1468220762757849094),(435,1468229558850871302),(439,64987548235618360952504452),(442,74357129229057803783684231),(444,1035941177416278150),(445,77078097884006443591680159),(448,15053047628335000698926),(456,4686035998008270094368),(457,24025817167),(458,15053020595190753755202),(460,923326993851793540),(463,932334193106534532),(466,986377388634980484),(468,119860593524899),(473,8560262138234951344264),(483,8707854109071897624645),(507,1585320400316006417),(515,9408974517204690936015),(517,1585381974309847072),(536,77078097870501145153880262),(545,188022797295686),(557,999917878962077846),(558,9261373532570816012438),(560,1013428127551529110),(571,186923352809492),(573,9408979022454189424813),(574,15827855906080488570906),(591,138553499295900),(593,207264452165712),(612,2555846082366163931527589801771038),(613,76473782561672415382306988),(630,8265145769249180598430),(636,2941239),(644,8302034751047790600349),(652,38085074311364760144543774),(667,1071984270166769830),(669,9408924972109419585698),(689,631423777865780778756889395359),(691,13429788193594314162220),(696,138554573168812),(697,131957301805228),(698,76171219038350535755956428),(705,314470321470415540720478142508),(708,13503521126143398363182),(709,13503584177088541343790),(710,13503584176538181550126),(719,1080995317645164718),(720,1144046262788145326),(723,139102919237789),(724,11438242367683734798361),(725,122408425186410819356295234),(745,626468389049427863518974288017),(752,8120606740),(761,14020088513050473570349),(777,1139531665762721980),(793,139104060407996),(795,1540284404713701407),(798,22817759300),(810,140203706269886),(811,1053947328648847525),(813,1751936540138848260),(814,170432825442335),(815,1769950938648330244),(816,1787965337157812228),(817,68723503702036),(818,15237325877749666086919),(819,1823994134176776196),(820,1842008532686258180),(821,27985281092),(822,572025879736803359),(823,563017031214579732),(824,1148557009710989502),(825,3547445),(826,34088887427092),(827,227055460081702),(828,1751958533056086060),(831,3350793),(833,3350797),(835,3547409),(836,1769972931565568044),(837,14352044320389790793794),(838,163423802254450952530827460612),(839,3252501),(842,3449113),(844,3514649),(845,3547417),(846,1585336894333083680),(847,1603350194404778052),(848,3318043),(849,7674750854955969683591),(850,3514653),(851,3547421),(852,196819964190758),(855,4203844295167210714005460683434422005085151248),(856,3350817),(859,1337631218984419376),(860,3481897),(861,3547433),(862,14499618272979467206722),(863,14942340130748496445506),(864,1783483730447679532),(865,15237560095721782919194),(866,1819512527466643500),(867,1842030525603495980),(868,15385134048311459332122),(870,77078097884013042943230114),(871,9408974517205159870566),(872,9408924972109419585712),(874,2531609),(875,208915598884977),(878,1715930835213123604),(879,4685909895567288565780),(881,3137847),(884,3547447),(885,1878068121400172594),(887,2597141),(890,3350845),(893,25502392427),(895,3350847),(896,129202415255684),(897,1720444884026376251),(899,3252551),(900,3318087),(901,1837524728295251974),(902,188022327394323),(903,153933775577093),(904,14610298737421724516418),(905,66527702040644),(906,80273342496875),(907,12433582936723997425730),(909,119688342092277903713206338),(910,109960961769604),(911,1134987379439861884),(914,27985068052),(915,169328347856916),(917,12950091770787864870978),(919,2555846082063747991168796903096350),(921,515043811359123902082040602744),(923,7674552683927042113669),(925,1143994578694602878),(926,1080944183911415920),(927,963850593599782998),(928,13577375657532561612848),(929,1035908187637710950),(930,12987656376651138998304),(933,1144034165945630846),(934,1004420927826411550),(935,2891897),(936,684627416702812184),(939,572025878663004191),(940,163279624413192),(941,3481957),(942,23958536260),(944,69827377897575),(946,34156213174254881468710950),(947,3481959),(948,216193674982400008),(949,7464832944337904382840132078010414),(951,1008886589873487968),(952,981902380337037398),(953,9408979020800895156248),(956,810728206269186100),(961,3022969),(962,3481969),(963,657604719426961424),(965,1860053722890649650),(966,1139539360934699170),(967,1603450799382765588),(968,8892371098750474723463),(969,119860593524856),(972,9408852906269715611798),(973,8892384589207250944159),(977,68727060529205),(978,23018848306),(980,8117414156583860076691),(981,25703202866),(983,1657393389933035568),(986,77077654936947802003226772),(987,9408893443614701092999),(988,210564866326588),(994,711654512695975969),(995,34087008182297),(997,544968543817842708),(1002,77078097884015242771832994),(1012,66524480446484),(1026,7220780482351403536133221339480100),(1039,711649014467035166),(1052,8855473082259450224692),(1053,1720545490481061935),(1055,1085496165540438178),(1062,12987016787982039621649),(1064,1711506405054054507),(1068,69825297309758),(1079,233653469462564),(1081,33853833920188962826453008),(1083,140200082014383),(1084,7564070390512772808840),(1086,135255702618238),(1087,277330608654923736974124138512),(1089,1139544860908814523),(1091,80273342496888),(1092,9335043396581295628436),(1093,860283745827127432),(1094,8191327264457543114887),(1095,1098981675722277045),(1140,2892057),(1141,1720444885033271358),(1142,1720444885033271327),(1143,22952001623),(1144,1098981675520925859),(1145,1148546560659128482),(1146,1720444882952806462),(1147,3416421),(1148,169328817643545),(1149,1098977826827378841),(1150,9408812373322977894598),(1151,3383639),(1152,3383607),(1153,279244069765586952),(1154,1720444885033295903),(1155,3416445),(1156,4612172460518827065376),(1157,4686036004055785652256),(1158,4612235510914549915680),(1159,1071984270166614182),(1160,14093884496544566927422),(1161,140203706269907),(1162,18858360919),(1163,18858000422),(1164,170432825614374),(1165,188574767759422),(1166,188022797295667),(1167,20804255797),(1168,22817726484),(1169,828761847171096613),(1170,3383679),(1171,3137917),(1172,4686036011752165457980),(1173,572025877991751711),(1174,6936791010669057171596),(1175,689133764974657566),(1176,8523538463),(1177,4686036006805302992976),(1178,77078356138430072796651682),(1179,1139546511787262172),(1180,1053947327709200543),(1181,196819964190790),(1182,119307280253024),(1183,119305065463832),(1184,572024231006421054),(1185,1148557009576755388),(1186,6308945940),(1187,2531613),(1188,77077913186856835860447374),(1189,74356907868128918866485383),(1190,140204712886453),(1191,436900846740586528),(1192,4686022494356415168544),(1193,1148541614803320991),(1194,3121461),(1195,119307280056406),(1196,3800470679781909250086),(1197,2548021),(1198,3416405),(1199,2892117),(1200,3579091736498885148704),(1201,3514721),(1202,8523368657784919367830),(1203,3449173),(1204,9076811512392851906713),(1205,14094852773213029253207),(1206,1148557009576886460),(1207,1860056473280430142),(1208,68723503685652),(1209,1085491220020011161),(1210,169328347742228),(1211,1139548159779184797),(1212,262470492037476332793191841836),(1213,139104663568436),(1214,7933005284632488460420),(1215,139104999932085),(1216,140200082014367),(1217,9076901584935490994326),(1218,170428396429362),(1219,2531449),(1220,66524010545172),(1221,3615868112362147184660),(1222,626471412987466033258678304930),(1223,972877035851686024),(1224,3416373),(1225,139102986592444),(1226,1139543211641512124),(1227,139104395829405),(1228,20737310740),(1229,1535756613347213332),(1230,119307280253014),(1231,196268329041940),(1232,7969961827575153287318),(1233,186921540542484),(1234,3514709),(1235,14905473675745324285998),(1236,3449209),(1237,25300713492),(1238,8302007728899599098006),(1239,3383655),(1240,2941285),(1241,1720444882952871998),(1242,1139534415481462938),(1243,9335065933273479381197),(1244,1148541614534819999),(1245,2793593),(1246,229256563884068),(1247,968358042658701342),(1248,139100570386589),(1249,3121529),(1250,169882936098876),(1251,208915598811196),(1252,7969898747490334834833),(1253,7969898764532966408337),(1254,169328817643556),(1255,169877768028196),(1256,2271904730338006202848682145497134),(1257,69827377684511),(1258,1148557009711120606),(1259,2150158270771006118223683948429316),(1260,9261364504478491115668),(1261,9335106447525834768546),(1262,13577312604388260708369),(1263,4612122919274128310304),(1264,4612235510913610252320),(1265,1878102211830980676),(1266,12618144956902162448454),(1267,1139531116677685405),(1268,170428463489062),(1269,4686022487209387999264),(1270,3121495),(1271,3514711),(1272,23018749990),(1273,162731278073894),(1274,14314948152665208881180),(1275,208915733127276),(1276,186923621056532),(1277,186922480082973),(1278,208915733127228),(1279,195720318058549),(1280,11879637126),(1281,11678310534),(1282,12617900199),(1283,12752126013),(1284,1148555905367113890),(1285,188572754493472),(1286,8633904985595402510493),(1287,12987016787982039646225),(1288,98966515687445),(1289,25569148996),(1290,22817431572),(1291,1531393201653710868),(1292,8191210155471250104470),(1293,208919893876858),(1294,131954818130029),(1295,153933775577105),(1296,229256563925060),(1297,1878069772278186061),(1298,238048428572710),(1299,8117414171977157157004),(1300,169328347742233),(1301,77078245219249011094184093),(1302,1148557008704356542),(1303,32039596730626465721270276),(1304,563017030879035412),(1305,1711554783767003156),(1306,226507784814612),(1307,12544263394565292081156),(1308,1053946228801650850),(1309,229256563556412),(1310,4169459609949052469280),(1311,4169450602749797728288),(1312,109961631965205),(1313,1387137825643986969),(1314,900799097895395409),(1315,8117414155483744444549),(1316,195728304013348),(1317,1720444882952634419),(1318,132503769120913),(1319,103915996545052),(1320,1080983771162443888),(1321,1585320401456832537),(1322,391858252256002086),(1323,45082124427284),(1324,18858262548),(1325,193529012559904),(1326,963849490866053129),(1327,1148557009711120574),(1328,1540300898059345990),(1329,20804182054),(1330,1080950780511256639),(1331,7674638263315883761806),(1332,208915598377011),(1333,14020912673427993042964),(1334,27985420365),(1335,208915598368797),(1336,8117553784115361456276),(1337,7010478906672111837326),(1338,896308140906790962),(1339,68723033915421),(1340,8302025743849005645983),(1341,238047488950308),(1342,13135613107720949243972),(1343,972878684850651271),(1344,1085498367650930864),(1345,8633932011592488337553),(1346,186922815430681),(1347,9408893423271118389393),(1348,1878104411056021572),(1349,14093884496544566927454),(1350,631419243840446821342454792354),(1351,1080995314960629904),(1352,3121509),(1353,74357239914028594649227462),(1354,8523409192380991725769),(1355,534850550051477563045374509200),(1356,9408965512753745420478),(1357,109961364504585),(1358,103915996954748),(1359,1053946228331790493),(1360,1148555360443572383),(1361,20804427838),(1362,8117414159882394960005),(1363,7969822193993452273799),(1364,1720444885033213983),(1365,8523395679932775022793),(1366,9408924973757277577378),(1367,1139534415280054473),(1368,1085491220154351823),(1369,1013428677844271263),(1370,196819494387782),(1371,1085491219751690447),(1372,1013428677374484637),(1373,1013430327178879133),(1374,1711436586065731644),(1375,22817824836),(1376,972878684850667653),(1377,6936804533563037032601),(1378,130304745865389),(1379,70729171056982813226320017),(1380,68727665008700),(1381,69827377963068),(1382,8120885318),(1383,66526762426450),(1384,8120942679),(1385,75564874335441879278280861),(1386,7969930299079226622021),(1387,572025880273731646),(1388,8120844308),(1389,22818234450),(1390,1022418282630906004),(1391,8781690634858913120422),(1392,1139534415280054460),(1393,386578382675346380550001040468561434411025),(1394,8302021240249378193558),(1395,8120885268),(1396,196819494158374),(1397,208915598770267),(1398,1080947483116707864),(1399,71939277553794800009076881),(1400,8523395679932774949014),(1401,9408965508355497582782),(1402,108211847827261846859669536),(1403,8892344075504718626968),(1404,131954818285617),(1405,8633904985596073623711),(1406,170427658149897),(1407,123709823844447),(1408,1139539361270186146),(1409,1720444885033402430),(1410,77078097884006443725979810),(1411,5172623587369781914494649096257638),(1412,132503500660909),(1413,631423777607526361175199858847),(1414,1053944579265675409),(1415,9298163434072474353694),(1416,103366442483775),(1417,74356907868128919269482655),(1418,196821105123431),(1419,23891632164),(1420,1720444883154198590),(1421,123314603042287727034376258),(1422,9076843046387410583686),(1423,1657386792661942349),(1424,8560262142083443769477),(1425,9261373529272213880982),(1426,208924121587772),(1427,1396143375564267558),(1428,24025874535),(1429,1585320401255530527),(1430,1697874653382606856),(1431,8560262142083645120710),(1432,423386195876323348),(1433,1720545490481430559),(1434,436900846404632596),(1435,140204712845471),(1436,208915598286893),(1437,66522601168904),(1438,11732696752056516853790),(1439,202317723689008),(1440,77078245480486929828659406),(1441,2785347),(1442,2941049),(1443,74357719596934553157574822),(1444,9408924972660920287408),(1445,1720497661725851710),(1446,3023129),(1447,7932901679850289528979),(1448,968373436358566035),(1449,102266460635152),(1450,77078356133924276226678990),(1451,186922479886361),(1452,238046415101972),(1454,186937780977684),(1455,24025817158),(1456,1720444884026662943),(1457,1148557009576632508),(1458,153933775577107),(1459,7969916788280344584325),(1460,69823657410009289765077124),(1461,1010265461698437987236273733664),(1462,153933775609881),(1463,1148557008100319422),(1464,3088681),(1465,65289669023569476798447748),(1466,2433145),(1467,20804255763),(1468,1720444885033402462),(1469,2302073),(1470,1148557009576493165),(1471,1540401503171960870),(1472,9408812373322977894601),(1473,1004420928095117432),(1474,1148550411634589886),(1475,8117490733720443977873),(1476,8043699237882254450808),(1477,20804157447),(1478,7674750854955835465861),(1479,140200350449823),(1480,12752224305),(1481,12617908287),(1482,1612358493171146822),(1483,8781695141208057897161),(1484,229256563925028),(1485,579421832369903868308970676357),(1486,1585329197751574560),(1487,153933775577095),(1488,66526963695648),(1489,25503432811),(1490,9408924972110828986569),(1491,1468220762757849127),(1492,170431214927879),(1493,51509735027119074660946957828498800644),(1494,12986944721041146249247),(1495,1333086381831946245),(1496,162730942341125),(1497,1148538315999994054),(1498,77078097884011393944461510),(1499,22817218565),(1500,13221601412),(1501,68727597588540),(1502,66526963810336),(1503,981886983952621719),(1504,207264452165664),(1505,1013431976446255305),(1506,1013428677307343007),(1507,67102983763327300746215558),(1508,927837191354376335),(1509,9408924973760431661218),(1510,1035941177416278153),(1511,170428396429350),(1512,63778253305456582278062212),(1513,7969822189595405648007),(1514,9408924972659309617328),(1515,8560194582591139020881),(1516,1720444882952634427),(1517,51682885410845),(1518,14093884491595489370191),(1519,4686035996356855111709),(1520,195720318345252),(1521,53332421566496),(1522,572025880273862718),(1523,1085491220154351817),(1524,1085491220154343625),(1525,1139542662220849300),(1526,8633923004393233539220),(1527,67),(1528,3088695),(1529,123709756735643),(1530,3025536273206422511636),(1531,369328158350393373),(1532,9408839381174497566870),(1533,12987016787982039638033),(1534,436896998113927197),(1535,8892344075504718635209),(1536,1085491220154384529),(1537,74357719601440902302261449),(1538,1148555360108077278),(1539,1148548761964372158),(1540,8120844356),(1541,8523368657784919343254),(1542,139104060407965),(1543,1148548761964232863),(1544,196266047094820),(1545,1013431976446255249),(1546,25300549682),(1547,9076770979996205965462),(1548,1400686560898859058),(1549,9076798002144061571207),(1550,1585320401456848921),(1551,1878068121400131637),(1552,170432825565215),(1553,74356907868128918665224327),(1554,27985068100),(1555,12987016787982039588881),(1556,2547833),(1557,8120680498),(1558,8255381566),(1559,1085498917742166204),(1560,1013428127148531847),(1561,169328817643540),(1562,65287750332474188973015172),(1563,572025880273731615),(1564,8302034753247350726857),(1565,1148541614803255455),(1566,968373436022988947),(1567,140201759989950),(1568,170432825540639),(1569,65289669010057028514816133),(1570,20804591666),(1571,20804591669),(1572,29058981941),(1573,1040449724912705683),(1574,8855504629451168391316),(1575,534855084371945943980223701127),(1576,7969898747490334834823),(1577,170428463357961),(1578,9076798003793396162710),(1579,7969898764532966408327),(1580,9371954918370355814558),(1581,9408965512754617917655),(1582,75564874335441879278280851),(1583,76473560916982665657426068),(1584,8744801644813093511366),(1585,153935184920601),(1586,1144046262788145329),(1587,14832672917),(1588,9408911461862038323398),(1589,9408924972660920205478),(1590,314468809833471633322033012780),(1591,1842008535035191302),(1592,981897982155882520),(1593,8634089656273023344775),(1594,227055460081726),(1595,626473226745193404664540151970),(1596,1711437685778194461),(1597,1711436586065240109),(1598,12986944728737794744337),(1599,139104060465309),(1600,707149264137011320),(1601,1697904893777821703),(1602,66522601168916),(1603,188029843783767),(1604,1585336894332600351),(1605,9039706321523815121043),(1606,68727597834276),(1607,1261025489527668753),(1608,8560329705974398500998),(1609,9002961468658854166676),(1610,8120582182),(1611,51682885386278),(1612,1148557009174192318),(1613,1148557009375518910),(1614,631423777755100336306609701014),(1615,27985109012),(1616,14093884498193632993367),(1617,98966516703367),(1618,9335133486166498844820),(1619,9335178535359395365021),(1620,77078356138432824461467810),(1621,123709823844559),(1622,162736915136548),(1623,8523364151435908554902),(1624,1085491220154351761),(1625,1085498367650955373),(1626,12349472829),(1627,1148550408748392593),(1628,20804059155),(1629,13503584176538181550119),(1630,7969961814929628668051),(1631,66526762426406),(1632,1144031963700273247),(1633,77078245480481981489201327),(1634,1080973868241920017),(1635,981897982155816976),(1636,9408852905719624155286),(1637,1085491220154261661),(1638,1657386790648406055),(1639,1148541614803247305),(1640,631425892711165841506279620694),(1641,68727597834293),(1642,999917878961578119),(1643,8523409190731656716435),(1644,59152937987186879314823747241695887396),(1645,65289669023569476798521479),(1646,1540281106178916383),(1647,1720444884764966974),(1648,2576128491667288936085707345477676),(1649,8634089656273022886021),(1650,262463237744553761983627837444),(1651,2271904729128194831414527776571396),(1652,1193490186344906756),(1653,1008926177124515936),(1654,262470492037476332790507159556),(1655,8633904985596207841437),(1657,8818548091459795615768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754726,get4 s2754726 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754726 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c42cc847f18e1 0x25341e085f714be 0x2d6e17c85f512da 0xf0452f8cf30ce1) (w 0xbe42fa896d129a 0x2e465c885ae99e3 0x26bc15885cf0a5d 0x1e5467ac6e919e7)) (q (w 0x33de30181dd0f42 0x25740f880c50871 0x7743d087970d76 0x109c19c82610c06) (w 0x1fb42f282f90bea 0x1fc467887f90bf2 0x12c456840c596b6 0x2d6e06283230fc6))) (q (q (w 0xaa4678c0d515b1 0x33e621385f50bca 0x12344ea84d918e1 0xf045ad87ef19f2) (w 0x17d44b6822f129a 0x1f9406288f305f2 0x13946384cf98fea 0x33ee2fc89d508fe)) (q (w 0x33ec3f68cf90ff1 0x17d44b6894d0782 0x33dc3fc4cf985f2 0xf0463885990fe2) (w 0xbe42fa896d129a 0x1fe267dccf90aee 0x33ec24687ef16b6 0x2f242314b5b929a)))) (q (q (q (w 0x1fac3e0836d017a 0x6745d083ed07f2 0x169c5aa87ef0fc2 0x1fdc1d0848d0866) (w 0x2bb43b24bc98fc6 0x1fc405e851503ba 0x31c42cc83dd07d2 0x2d6c3f687f91792)) (q (w 0x33e42bb864b0c9a 0xc8c190822b046a 0x1dcc3fb80c511e6 0x25344b683c10aae) (w 0x1f943fa85f505f2 0x184e1dd8612818b 0x18bc31986170939 0x193613f87268c97))) (q (q (w 0x14423b9cca914bd 0xde422d4b5b88ce 0x21c05c4bc996d2 0xce2654c06d161a) (w 0x8a2119c2330456 0xf342d64cf9856e 0x1e54492857f0c82 0x272267dc79d0f0a)) (q (w 0x129c3884cfd88d2 0x3cc5354cff895a 0x21f2535c9071322 0x21f6005874b0bf2) (w 0x17be2f385ef05a1 0x1e5c339895d142d 0x280c29e4a178f42 0x154420b85bc9a03))))) (q (q (q (q (w 0x1ba448f45bd8a9e 0x34162fe8d038f42 0x75c4f94d078612 0x342e68388d29a13) (w 0x22a2686c1cb03ed 0xd741bb8d0f959a 0x1e8437482b29a23 0x14f40eb8d138c06)) (q (w 0xc242a985511a22 0x3545734d1191a6 0x345e1be88989a2b 0x234c44c836d1a1d) (w 0x15446808d1986ba 0x34466888553041a 0x346e388870706cd 0x17ec1528d151151))) (q (q (w 0xcb41978d110baa 0xcb6685886511a6 0x30aa685cad11151 0xcb413e8c2b8612) (w 0x29ec3d0432d91a6 0x17d43174a7b8c06 0x2262688c54f0aaa 0x2b9c4694d1d88d2)) (q (w 0x348625288ee9a3f 0x2dc63018b7103e9 0x3340a04d2383ba 0x256c14c4d25827e) (w 0xa62693c1cb055e 0x72c13f81dd139e 0x34a60ee89e8939f 0xaca695c46b1131)))) (q (q (q (w 0x1e843748d2d83ba 0xc24698c6031a5f 0x2442196c32d1186 0x3b42f049118c12) (w 0x34d668888651a67 0x4aa196c32d11a5 0x4543804d37833e 0xff2692cd25027e)) (q (w 0x1a6c09447178e2e 0x34ee2b089789a73 0x219415b8d15054d 0x98453d81c30396) (w 0x22a40ee8cbe9a7b 0x194432a85f9094a 0x15542a8832d11a6 0x35060ee865c9a7f))) (q (q (w 0x7d26a1c1131056 0x4fc02c8d4583ba 0x1ba46a186bb04c2 0x34fc46d85fd0f42) (w 0x31244324d1d9a3a 0x31c42ff80030f42 0xe8c1d387711a3a 0xd745ca4d1d873a)) (q (w 0x10644678541071a 0x18c3eb889904f2 0x34fc46d852700b2 0x350e44c8465168a) (w 0x35408189cf10c9 0x1fd423381411a4a 0x348c13080591a86 0x1dc41308d1d116e)))))) (q (q (q (q (q (w 0x273e1ce83a3074e 0x34761308d431a45 0x2e542d9835d17ad 0x9e446785410af2) (w 0x16403187d71132 0x26bc3c2835103ee 0x1e740e583070d76 0x17fc43287a10f2a)) (q (w 0x98468e8ceb0006 0x1dc469f88db0a4e 0xc1e1ce83a3074e 0x21940ee81cb14f5) (w 0x273c18387f5056e 0x88c0fe430784c2 0x9fc6948295061a 0x1acc4d789011322))) (q (q (w 0x72c35a88f70a42 0x304429049cf8a2a 0xc1e18388d297af 0x1b0430882850dd5) (w 0x14c42c283630cc2 0x1ba44d78cb90d52 0x1e5c3ca81cd038e 0x7743018a7b0f42)) (q (w 0x98428a887b0a8a 0x234c1838d3f11b6 0x7744e781f0860f 0x304613086eb8396) (w 0x83446b8a9d1a21 0x34762fb86509a23 0x65a691c20d1405 0x348c692c04d00a2)))) (q (q (q (w 0x343a691c4a51056 0x154c1ae8899172e 0x234c18388c30aa2 0x19dc32e8d229a1f) (w 0x180c3d087950dd2 0x14cc0eb85fb1152 0x236c2a98d0f0a6e 0xcb418388c31a3a)) (q (w 0x343e46985550aa2 0x280c41584a51a49 0x8340eb865d0cee 0x18c0fa4d23865a) (w 0x1843578a369a4b 0x1e5c4ae887b0a8a 0xcc415346af89e6 0x34fe2f285d50552))) (q (q (w 0x71406c830d0369 0x34fc432827f123e 0x4a40e180d5003e 0x76c0ec86af03ee) (w 0x9840578279119e 0x1a6c374887b0a8a 0x236c30187a10d76 0xcb418388c31a3a)) (q (w 0x6d646985550aa2 0x6d269fcad111a5 0x31c469f84c3097e 0x236c1ce83a3074e) (w 0xcb418388c31a3a 0x9ea0dac5550aa2 0x81c2388d438a7e 0x17c3574d47841a))))) (q (q (q (q (w 0x9e40da88cf03ea 0x12fc2618d47015e 0x1104691853d1a7e 0x1ba43ca855304c2) (w 0x236c30187a10d76 0xcb418388c31a3a 0x234c68785550aa2 0xe741d183a718e2)) (q (w 0x1dc42328898836b 0xe741d183a7036a 0x1abe0018864836b 0x65c25289f3197e) (w 0x280c4158051009a 0x83413081d70cba 0x1c2a026c8d3065a 0x348e5d88cbf8cd2))) (q (q (w 0xfc467842f17ba 0x2b3429f8677159e 0x17ec4548473095e 0x6d4675804d0a7a) (w 0x1ba443d855304c2 0x1e5449287a10d76 0x230c68e88db0c06 0x15542a8832d060e)) (q (w 0xe9c63888d31a1e 0x343c68b839d0746 0xc1c68c88c2836b 0x20ac0eb865c88e7) (w 0x15442fd84d70a7a 0x12946858acd8aa6 0x81c6a184190a1e 0x180c3d086e9041a)))) (q (q (q (w 0xc1c4618d1d11b6 0x234c2aa8551065a 0x1e5447f8d209a17 0x150a68bc50f0c06) (w 0x342c4698d170b76 0x14f41638a028b77 0x16ec3b885fb159a 0x1ba42a9820d08e6)) (q (w 0x347446d86030f42 0x154419683071186 0xe9c4698d0f0aaa 0x6d60da839d0746) (w 0x17ec29e836d1131 0xc1c46185530aa2 0xfc1e98d22858f 0x112433b896b085e))) (q (q (w 0xb1c45484af159e 0x24940da8ceb009a 0x1e5437486bb11fe 0x21ec13086030f42) (w 0xc1c4618d1d11b6 0x234c2aa8551065a 0xe741d183a718e2 0x241c4ae8a32809b)) (q (w 0xb1e1be853c836b 0x2262196c60311a5 0xa4446b437d8a7e 0xb4c2de862f19d6) (w 0x153c2aa81eb052a 0xe741d183a70ce6 0x1e8444c8b971152 0xc1c46185510aa6))))))) (q (q (q (q (q (q (w 0x236c69e827f06ba 0x243c29b85d50bee 0x22645cb88a90a6a 0x154c02688d31a1a) (w 0xcb43d086bb0aa2 0x342413083071186 0xcb43d086bb04c2 0x18bc66988d68523)) (q (w 0x9fc0e5829505a6 0x233c68485350baa 0x155413088d30522 0x230c2a9854f0aa2) (w 0x1e8433986bb060e 0x38432f4291865a 0x230a2ddc0650cfa 0xa521bec30706fa))) (q (q (w 0x19f616985bd8396 0x243e3d086bb13e5 0x7ac4ba801b0b75 0x2bc339811f10f6) (w 0x81c13d890f03b6 0xa443d0837d041a 0x3434130804d065a 0xcb43d086bb04c2)) (q (w 0x7ae0288a02815f 0x9ee16989fd1539 0x109c13d8adb0549 0x17dc2fd88db1152) (w 0xadc10685d50bca 0x109465788988523 0x14468a84391152 0x14f4469820d1406)))) (q (q (q (w 0x1e5c4ae89070522 0x154418388c3065a 0x219406a84730aa6 0x11c09b804d015e) (w 0xa4429e8a0300a2 0x1e5c15b895d120e 0x1544057832d10ca 0x230c0268553041a)) (q (w 0x2a9a026c473060e 0x292c15640af80a2 0x1e843ca86e9124a 0xc1e27486588523) (w 0xcb610e82230a41 0x15442aa85f918b5 0x11ce123897886fb 0x16ee23480730719))) (q (q (w 0x116a487cce900c9 0x21405d49fd8226 0x15602a8c229467 0x7f2553c57d12f1) (w 0xb5c0e58be11362 0x26c62ac87a305ba 0x2662566c6090c45 0x156c4bc4acf884e)) (q (w 0x24743d54c238aba 0x13c1bc491b9236 0x18c0d5812a923b 0x33a620d87d718b7) (w 0x247a684c4171131 0x33a444c4d0b8612 0x17f43d0869b0b82 0x233c2a78551009a))))) (q (q (q (q (w 0x1702674c8d3116e 0x153c2a88d099a12 0x1fd44678ce9009a 0x34361698aca99d3) (w 0x19e43b64d0f91a6 0x345e06d81288edb 0x34660e683570a45 0x77e0ef836315d1)) (q (w 0x29e2690c4bf0729 0x3946194a7988ca 0x34d416982ff1022 0x234c30f8d1110ca) (w 0x34d60ed86689a47 0x34f630489070dad 0x19cc3cb8d2311ae 0x1fd467486050f42))) (q (q (w 0x7a45f04d2391a6 0x2b2c46b46a98d52 0x1b040ed86609a7f 0x77468e88c29a87) (w 0x155463a8b7f0612 0x230a5bfc8ff0aa2 0x22a26a3c2b303ba 0x1e54374837d16fe)) (q (w 0x348c46d86050f42 0x19525bfc8d3116e 0x236c2a88d498612 0x352e5bf84a51a46) (w 0x193c6a3c5f71a8d 0x236c2a885551a96 0x1ba45bf84a51a46 0x2dfe46986050f42)))) (q (q (q (w 0x2b4445485f9060d 0x155427d81a11056 0x2192183c8d30aa2 0x1e843748d11123e) (w 0xc1a6a5c8d30c0a 0x234c302879f12c6 0xc8c60e882a860f 0x258c69188db060e)) (q (w 0x2dfc3fa86050f3e 0x87c362430791a6 0x2c6c29785b5048e 0x199c33485cf050a) (w 0x17c0f88cb90562 0x129c6a281dd00c2 0x17e42fb88a91186 0x15442aa83090cb2))) (q (q (w 0x348c46d887b0a8a 0x26bc3d086bb0dd2 0x18143ce87850f2a 0x33a44698b7f0fea) (w 0x19626a6c307094a 0x12c441583231a8e 0x351e25285510aaa 0x35346a3891f0d5d)) (q (w 0x1ba469188db060e 0x2dfc3fa86050f42 0xb5c31146af91a6 0x35246a546238c1a) (w 0x129469188db0aa2 0x29a41584d49860e 0x19642fb88c303ba 0x12c46a385190612)))))) (q (q (q (q (q (w 0x236c2a285510aaa 0x6842d44a69894a 0x196418483231056 0x352453488a90bf2) (w 0x9941348307094a 0x1ba434d89070d5e 0x2dfc30287a10f2e 0x15442aa8d2311b6)) (q (w 0xc1e67487f511a6 0x19822d4c21b0b59 0x106423846af807a 0xcca238c50d0a16) (w 0x182402683091436 0x234a3fac307056e 0xb4c1504a1b9a2a 0x33644918abc94d3))) (q (q (w 0x233a55ec87b0a8a 0xa141218abd1a12 0x286c15782b30b9e 0x2b5c32183d50972) (w 0x1342a785510fea 0x23dc3d086e90c12 0x1e544928307056e 0x234c2ff8797120e)) (q (w 0x23b441547f59a22 0x1c0250dc4a509ae 0xc1c09f8ac119aa 0x44c194833a957b) (w 0x119c65e8a1b157a 0x249415b87f51152 0x83468885ff0f2a 0x18e4183804d0422)))) (q (q (q (w 0x125c60647f591a6 0x9fc3e588d29437 0x25a255ec7f510ca 0x18bc19485d50bb6) (w 0x22a455e82d30672 0x286c40880f31a3e 0x153c108820d0aaa 0x1fd44328639009a)) (q (w 0x19cc2de454f860e 0x9fc2ff8abd8f42 0x1fd44328ac191a6 0x33a6695830696ff) (w 0x164362883b03ed 0x38407a81390cce 0x21ec2a280d50526 0x1e8435d86e9060e))) (q (q (w 0x234c2ff8795124a 0xabc11f82b09a13 0x38407a86670d8a 0x15142138c831a3e) (w 0x17fc3d086e910f6 0xb5c16e827f11a6 0x21942a788d716fe 0xc544154b7f8fea)) (q (w 0x34561838113055e 0x342409c81db1959 0x1aec18380d50526 0x25d446985ff0f42) (w 0xc1c23386730396 0x1e84374827f1a2a 0x234c3fa88650bfe 0x22a431282dd05ae))))) (q (q (q (q (w 0x17fc3cb890716fe 0x21942a788d70c12 0x153e46988b70fea 0xe7456884a115fd) (w 0xbdc30f88d3074e 0xc1c02682b7067a 0x1fd645b8d1119d2 0x230a46bc41d0b81)) (q (w 0x15546858d1d188a 0x234c614827f0aa2 0x153c46d87f510ca 0x1fd41be88a88feb) (w 0xdf645b854f11b6 0x13456b8d0f1621 0x344418382b711a6 0x153e1be88db095e))) (q (q (w 0x2a2c3fac5c70a5d 0x281c56048b78af2 0x153c432804d0612 0x233c0e58cd89583) (w 0x226443d85450a7e 0x230c1ae83d30a6e 0x7644f285c70c22 0x2c643228d2903ae)) (q (w 0x2b044f488f50c8e 0x1e8437484af0aa2 0x249447f879711ee 0xdf446d86050f2a) (w 0x1516469854f10ca 0x81c0eb8c871519 0x230c2a982111092 0xdf4258867703ba)))) (q (q (q (w 0x20aa103c79511fe 0xadc02682071302 0x21942a285fd060e 0x19f45c7421191a6) (w 0x1e84339827f009a 0x84430182071056 0x14ba103c54511a6 0x20aa108c23f048e)) (q (w 0x17e432c84e9033a 0x343c40888db09f6 0x258c1998a9d05ee 0x15442aa86050f3e) (w 0xdf4469804d041a 0xc1c15b82071152 0x20ac53988108a8b 0x68c0d480ab0e02))) (q (q (w 0x4e43eb806b00e2 0xe8c106846919fa 0x14f22a7c37d060e 0x17e432c88c308ae) (w 0x345415888db03ba 0x8342a8855503d6 0x17ec5a344578aa6 0x15440eb81dd1186)) (q (w 0x6745e045538aa6 0x154c159467d8c0a 0x18143d086e91132 0x22a446985450612) (w 0x3543934545840e 0x180c3d0867304fe 0x1f5e2a2886511a6 0x27a4184854f09f5)))))))) (q (q (q (q (q (q (q (w 0x1ba410388a90aa6 0x1e7c4b187d70f42 0x2194469837d0c06 0x88c2da454f8a8a) (w 0x153c44c47d784d2 0xabc18484568a9f 0x22a42a7827f1852 0x234c2a28865040e)) (q (w 0x173c29888c288af 0x116c156835d06da 0x22a418384690aa6 0x151622b84a5040e) (w 0x22a42a8855515e5 0x153e22b84a5040e 0x153c46d827b0665 0xc1c15b804d041a))) (q (q (w 0xc242a28898841b 0x1e5c483820d04f7 0x1e843748795135e 0xce2106c8d30c0a) (w 0x1ba413d404d809a 0x180c3ca89af0f42 0xbfc69f427b91a6 0x153c02688db05a6)) (q (w 0x1932026c8d304f6 0x19cc026881101e6 0x83443286030f42 0x12dc43e404d91a6) (w 0x12941be81131056 0x454087870108ae 0x81c4548307009a 0x1361d3839d0746)))) (q (q (q (w 0x4a2103c0f50cc1 0xfc0fa420d80be 0x16ca13dc367007a 0x111a183c3d5079a) (w 0x10da1bec66906c6 0x182c564439d86a6 0x32e42a48cec8747 0x32fa1d3c1dd1652)) (q (w 0x115e06d80eb07a2 0x7da2a2c61512ed 0xfc0f9454f80c6 0x154602f8447007f) (w 0xa1437b8cdd0631 0x197c123863f072a 0x2ca41be839d0562 0x1ba40ee81df1a5e))) (q (q (w 0x26bc3cb895d0f42 0x23bc213844707a2 0x3ac301879511fe 0xc621becae701b6) (w 0x1a2467085538dee 0x71c1aa823b073a 0x1544159828503ea 0x115c0ed8c8300be)) (q (w 0x1e8435d86e906fa 0xf44573879712ba 0x23fc4778427088e 0x21421aac6030f2a) (w 0xbdc13e82a90bea 0x2c5c407878b0386 0xd542a3854d0a96 0x2fbc57380d501ce))))) (q (q (q (q (w 0x1e5c3ca88f7120e 0x32921bec4270c06 0x28b222bc49715ee 0x91c18c45518646) (w 0xb9410086f08aab 0x115e17f84568403 0xdee1bd82fb1609 0x3b4431885706a9)) (q (w 0xcda1aac37d15ce 0x15143fd437d8572 0x1f9c3f787fd0fc2 0x14fc20b83848de3) (w 0x20462068a508e03 0xff2415c2850d89 0xbe419e484984d6 0x1fec06287fc90a3))) (q (q (w 0x6c5d740c58fce 0x6c00f81f690cb 0x15342a5878a8037 0x21ee29f8c6a803f) (w 0xf2e1e583d30b59 0x1b0243ec1dd197d 0xadc428426384c6 0xc3e308830e90a3)) (q (w 0x7dc059c0b3121d 0x2fbc10c82211133 0x22a61868bd88443 0x230e30882bb0c89) (w 0x7ca131c26704c5 0x1b041318239121e 0x189a11ccbef0cc2 0x9b2467c60d05b2)))) (q (q (q (w 0x9b61fd80b18162 0x9b613688490b59 0x2ce5f780b303e9 0x212607a81c912e9) (w 0x8e2136c08304d9 0x2262469c219179e 0x7b4058489997de 0x1e2c28b85ad1132)) (q (w 0x8ec36040b1857e 0x27962c58b2891b7 0xb0e15682c30f15 0xab4516c5cb0c41) (w 0x2a3615b82a094e7 0x25ca560c46b17cd 0xf401f4ae7892e 0x21f4158403f888e))) (q (q (w 0x9fc21384c1088e 0x163c68e487d81c2 0x22640f6826c95ef 0x1a041fd82210106) (w 0x9b65f7865b0d96 0x16b41fe826b0b5d 0x76465d809904da 0x26bc13f81cb048a)) (q (w 0x6bc1a9865f0d0a 0x2665f7865b0d56 0x9b60e588d313e5 0x11e43c585170131) (w 0x1df43908bef072a 0x9fc00f826d06a6 0x2c41724099884e 0xf5c1ea82210106)))))) (q (q (q (q (q (w 0x9b40ec8099079a 0x23fc1a9887d035e 0x72c213827f003e 0x1aac3408c6f01e6) (w 0x38432d86ed0d96 0x12e4690408397de 0x7c21b83530106 0x2fbc637842704fe)) (q (w 0x20c1ce8cfe8107 0x25d414a80e10cc2 0x212400f8c830396 0xd545f7842704fe) (w 0x1aec374879515a2 0x25743d086870ce6 0x180c3ce87850f2e 0x27cc11d89e88107))) (q (q (w 0xb7433386c503b2 0x25d414a80e105ae 0x212400f8c830396 0x1aec339808304fe) (w 0x180c3d087950dd2 0x7ca041cbef084e 0x32e43348023003a 0xadc3da83368133)) (q (w 0x7741b340b1809a 0x88602688f2835f 0x24e2109c04d0425 0x134506426d809a) (w 0xbce02682f285cb 0x28e2177c04d05dd 0x13454f43fb809a 0x15d6026857487fb)))) (q (q (q (w 0x195a340c04d0f35 0x13457d4657809a 0x1b2e0268b008d0b 0x2c2a390c04d13b5) (w 0x134541477d809a 0x2e026800a8f37 0x2a1a3c6c04d0f19 0x1342e94849809a)) (q (w 0x21f6026898c8ba7 0x4244cc04d1619 0x13400a4011809a 0x1ede02687b6802b) (w 0x52a071c04d01c5 0x1343ea414b809a 0x15e02680568fab 0x1b32469c04d1735))) (q (q (w 0x1343da46cd809a 0xb3e02682ce8f6b 0x20fa12fc04d04bd 0x134556483f809a) (w 0x24d6026893491e7 0x5a249cc04d1795 0x1345634169809a 0x276e0268bec931b)) (q (w 0x31da175c04d05d5 0x1346394a0d809a 0x2a0e0268ce29473 0x33ba12cc04d04b1) (w 0x1346544a87809a 0x1360268772953f 0x98a3b9c2850f15 0x198448781ed1232))))) (q (q (q (q (w 0xa1416141ed97de 0x21b42a888608587 0x2cf43c54551903a 0x2ab60d484fe9233) (w 0x764063891916ed 0x1bfc01080990cd2 0x2661b384468043 0x2a72063c3231709)) (q (w 0xc8c32a83370b36 0xcec12883fa86cf 0x1dca48cc2b70162 0x58c31447738c1a) (w 0x2bee0058778958f 0x26f4491c9230c51 0x2c0633c89f495ff 0xc6428b82bb0c4d))) (q (q (w 0x11e425c86ff0042 0x77468d870b0976 0x465c8b7703b2 0x1aec374879517de) (w 0x10e453689070f42 0x180c3cb895d086e 0x8656883d1084e 0xacc0e388db03e9)) (q (w 0x76c01f803d050a 0x3dc346868f1906 0x10dc1ab84470042 0x2fbc04184270872) (w 0x1e8435d86e906aa 0x1e5447f879712ba 0xc2c26440218c06 0x29ea23ccc6d12f2)))) (q (q (q (w 0x8e611c86c103b2 0x1e5428b85650ee6 0x198430187a10d76 0x1aec11c44c997de) (w 0x2fbc33086030f42 0x171c17086268473 0x132446785210472 0x23dc3d086bb007e)) (q (w 0x1e5447f8797120e 0x2bac38842398c06 0x198453689070a3a 0x37c078823917de) (w 0x1e5c4ae84370872 0x109c1aa80210c06 0x2cc11d8a728993 0xf5c314816302ca))) (q (q (w 0x1b040ec84c9079a 0x1ba45688bef0cc2 0x71c3d086870d76 0x14743ca851b0ee6) (w 0x10e406f80f10472 0x109c4ae843706aa 0x180c3cb89070042 0x2cc5168c828167)) (q (w 0x37c07882390a3a 0x109c0108439086e 0x1e5c483895d06aa 0x35453440218c06) (w 0xadc0e184390c4e 0x15343f98863162e 0xd5421380210a8e 0x241c47b895d0106))))))) (q (q (q (q (q (q (w 0x262010c6030f2e 0x1b1204cc001074e 0xacc0e3827b0476 0xfc0ef8447050a) (w 0x2643308c8303b6 0x129c67f86bf0e0e 0x1e8435d86e9095a 0x180c3ca89af11fe)) (q (w 0x293c15b83368133 0x5962a8886a8167 0x12ec25c86f10166 0x77418483d11a36) (w 0x32e45bb80df088e 0x12945f784270002 0xb0c2aa82b28167 0x26bc28a8b2903ba))) (q (q (w 0x239c1b388c88473 0x23c43c643679062 0xf5e17c85f5074f 0x59406282b706ce) (w 0x1e5425284270472 0x59630187a10dd2 0x59426084bb0e21 0x8e61a98bef0df2)) (q (w 0x1a2425d86f702c9 0xf4413d823b08f2 0x111c14282b3038e 0x320c0ed803f03be) (w 0x1aec11c87070cc2 0xd5c04c80b3135e 0x10e421b835317de 0x23fc213879712ba)))) (q (q (q (w 0x180c3d086e90f2a 0xd5456880830042 0x71c1898ce082cb 0x76c01f82850566) (w 0x12fc38886611906 0x26405981650972 0x10e421b835706a6 0x1ba435d895d11fe)) (q (w 0x180c3d087970f2a 0x2fbc0418ad1084e 0x1d0a04cc02106aa 0x2ce00580150022) (w 0x1fcc42382b70f19 0x2354041886306aa 0x193a010c0210132 0x241c57f40838bce))) (q (q (w 0x2662ac85fd0f2e 0x2c020b2c2f50441 0x4457d41df8c1a 0xc9c1094239802a) (w 0x2a40ad81968477 0x3b440e40a98222 0xf4223415b8fc6 0x37e06f866884f7)) (q (w 0x217a1aac5cb0529 0x18921b3c7ef01da 0x9740cb435586aa 0x84c2fb83250caa) (w 0xc9c5fc44c98efa 0x1fdc07688668a9b 0x1f8407987e68aa3 0x22c2b945559422))))) (q (q (q (q (w 0x189e0bc86350112 0x1a1e2fb83271985 0x1322346c5770ca9 0x156429244c98a9a) (w 0x2240a982128a9b 0x1a3e179817902ea 0x2b4a378c3f909ed 0x93c05546f78bba)) (q (w 0x1be61fc81ac8157 0x2c00a8011002d 0x9660a882588dff 0x962364c60b0d91) (w 0x11ac6284259821a 0x36c07586688e17 0x236e2c08642919f 0xe7212cc01304b1))) (q (q (w 0x16042d74a6992ba 0x2b4641f833894e7 0x2bee40a80e70ff1 0x2bfe40c80e70ff9) (w 0x2c2e40580e70fdd 0x91c586c2231601 0x2d1e12e8194967b 0x4460868111110d)) (q (w 0x28aa5bfc48f0f25 0x1e4a515c2131412 0x2e6e26c84cf092a 0xa925d7c4b111dd) (w 0xa2c07e81511916 0x2f3e20e85109797 0x1e4a5ecc4db0f25 0x327c3704be789c6)))) (q (q (q (w 0x2b0e1828ac297db 0x29ca3aec75d0a45 0x34e439c4185830a 0x2fe62e5864294e7) (w 0x14ba628c1a1129d 0x34ea635c57d03c2 0x125400a455f8abe 0x12c46284c6f891e)) (q (w 0x31ce2e38cd898a3 0x162263bc2ff1005 0xf3c2d745898486 0xfe43ed4c838b6a) (w 0x322e29b88c6990f 0x27522b1c5630ef9 0x2dfa3bec5990bee 0x13643c94b7f892a))) (q (q (w 0x13ac5f34c9f899e 0x32a60d28a5697cf 0x32b624684930471 0x32ee0cb825d0cb1) (w 0x23ba661c40d0f25 0x1b540934ce193da 0x33a61f1838699c7 0x28c228cc23f0a31)) (q (w 0x109c3048ca10b4a 0x2574492874909ee 0x12bc21384390e46 0x6ac1fc84fe99df) (w 0x34261928a1899ff 0x13da687c5f7168d 0x295a4afc43912be 0xb4c47c4d118332)))))) (q (q (q (q (q (w 0x2fcc6878aa09a2b 0xed461f87930c36 0x137432a850b0a1e 0x133c3c94bf38646) (w 0x1b5636a88f8987f 0x25e2687c2dd0a31 0xd7c67641cf839e 0x78c6724ced86c6)) (q (w 0x34861fc85b29a3f 0x4a23d2c7a511dd 0x9ee349873104f6 0x348e24684930f25) (w 0x142c5e2848d0f25 0x34ae44e893f155e 0x34e60f1836314a9 0x22ec44e893f155d))) (q (q (w 0x2f1426887929a77 0x351e24c8ca49a7f 0x34fa695cd2b1175 0x227449f8d2b1a76) (w 0x8741004d2b9176 0x295a6a4c2bb1a7f 0xb4c4a14d4b834e 0x353e13683369a9b)) (q (w 0x9126a8c4af1289 0x262c3698357135e 0x72c28a89cf0532 0x27c42224d5384fe) (w 0x91427c81ec93e3 0x72c37589cf03e6 0x14ca0f6c1dd04fe 0x5c2375c53514ea)))) (q (q (q (w 0x12943d24a75805e 0x19426aac9d50612 0x200436582210b36 0x185417e82ff101a) (w 0x356648082c29aaf 0x185432883e50ce1 0x2b1656285729ab7 0x88432882510675)) (q (w 0x3cc4cd89fa9abb 0x1864265887c9337 0xce444c826f04e6 0x323e0d58c8e8997) (w 0x2cc2539ca7311dd 0x1e926afc4c30332 0x1e3a6b0c4c3062a 0x1cb439486730eb6))) (q (q (w 0x9fc5f682b09ac7 0x17c1f789d697db 0x4ac27e8b9d0d3a 0x1d1c39c869b01d6) (w 0x359625788ef11fe 0x14da5f6c0ed17d9 0xd6c1c445378b22 0x882023c0471acf)) (q (w 0x16e43754d698ad6 0xcb430c85130c5e 0x199c14a883f0d8a 0x38433988f70672) (w 0xc3418981db01ea 0x251439c87310612 0x12bc47787a513e2 0x16e60e5827f084e))))) (q (q (q (q (w 0x35ae64d8d6912d9 0x20fc6b6c5910b85 0x185c30c879301ae 0x16e44724d6f909e) (w 0x266c40a82ff1ad6 0x72c13f884f084e 0x16e601082b710d2 0x143c40a84a517b5)) (q (w 0x22ec49f8ae7082e 0x21a45f7889d0b72 0x16e601087f9056e 0x1e946068309185d) (w 0x23943c984af0922 0x109c375858f0b22 0x20fa375c99705fe 0x30be19c8bdb95a6))) (q (q (w 0x109c4cd86eb1029 0x176415b886904fe 0x1e4c1f08b1c8dd7 0x124c24687911582) (w 0x176437588bb12e6 0x21a40e585b9113a 0xf8601087f9056e 0xf842dcc53f1139)) (q (w 0x1ac6b343e18042 0x14cc58e83dd000a 0x124424c879306d6 0xecc1b888868dd7) (w 0x4c407f813501f2 0xafc0ec8ce48767 0x2ddc4f48295007e 0x1aec33988ff0f16)))) (q (q (q (w 0x1d7c3aa83090dd2 0xd5c29082150466 0x31fc3ae85570ae6 0x329424c86eb0a26) (w 0x72c13f84270766 0xbfc01082b710d2 0x109c4cd8815113a 0xadc43481cb04fe)) (q (w 0xafe5678298807f 0x843fc8bef007d 0x3cc5f58814807f 0x321c27b43b381aa) (w 0x23fc18487470996 0x109c25784450f4a 0x356a289c8dd109e 0x1bae47285991aaa))) (q (q (w 0x1d1c37845138a26 0x258435688ff035a 0x109c65f865f0886 0x7420d6c4af17de) (w 0x6b2221c0f51332 0x24c40d6c0e103b6 0x110c257894513e2 0x124424c87930792)) (q (w 0x72c13f899b102a 0x231c3758021084e 0x205424884990f26 0x109c0e5827f1336) (w 0xadc434865f8042 0x8ca356c0210ff2 0xe1c1db85731a16 0xdc421d890106a2))))))))) (q (q (q (q (q (q (q (q (w 0xa644438d630da6 0x3fc09a80f90aae 0x329431980d50262 0x266c40a82ff0d5a) (w 0x72c13f88c7084e 0x23743fc82b710d2 0xecc15f41318042 0xfc2a181311176)) (q (w 0x72c13f88c707c2 0x843fc82b710d2 0x27c40d68944807f 0x1e4c1e4827f084e) (w 0x205424884990886 0x109c0e5827f1336 0x29e05382128263 0x16441368bdb0b85))) (q (q (w 0x237429f856b01ae 0x231c427889d0262 0xbfc2578d61105e 0x205424c84910f26) (w 0x109c0e5827f1336 0x205417f862f0c62 0x177c2ea84271336 0xfc2fb88e50bca)) (q (w 0x21a40e5827f118e 0x34ac01087f9056e 0x17dc4728d61105e 0x21a413f88c7007e) (w 0xfe01087f9056e 0x18ca0d6c1db13e1 0x9b446e822b0262 0x3584257882f0d02)))) (q (q (q (w 0xbfc19b89c1109e 0x72c13f899b102a 0x197c6064131884e 0x17dc11088dd0456) (w 0xcdc09888e51272 0x266c40a82ff1382 0x231c427842704fe 0x4c601f81cb0042)) (q (w 0x213c098878d10d1 0x3292098c03f0042 0x355c40a849715ce 0x239406a80f30bee) (w 0x231c13f8d61057e 0x22ec44e8d2b105e 0x21a40e580210ff2 0x8442781310f1a))) (q (q (w 0x9fc6b0403f807e 0x16042bf8c728263 0x8ae18786470c8a 0x163c64d8d690b7d) (w 0x166c64c42bf9272 0xfc01088d08767 0x219407081ec807f 0x9fc0ee8d531a72)) (q (w 0x109c15b8869139e 0x27020f6c8d10ff2 0x3cc6a943e19822 0xf860f683e1102a) (w 0x21a2221c7470815 0x7b41f0897b074e 0x1d9c68c824483db 0x1b8437288f70d72))))) (q (q (q (q (w 0xf8613f81cb0a2a 0x197e13f81dd0562 0x1ab63fc82b710d2 0x51e1f081471a51) (w 0x51c4348033059d 0x213c0f688e50d5a 0x26bc16181fc8067 0x27cc5eb86b30aba)) (q (w 0x34a4184833904c2 0x109c28a81cb07c2 0x1fe40ee82b710d2 0x51c019c03311ba) (w 0x25ec01983a6828f 0xce01f814710d2 0xfe4d78925116d 0x2fd2019c0210065))) (q (q (w 0xb4c079842704fe 0xbe443482ff102a 0x2b8a019c033028f 0xca03fc16b00fe) (w 0xa3c15c40338042 0x7f6019811f03db 0xcda15fc53f057d 0x109c39286e11a16)) (q (w 0x7f601981fd01da 0x25dc1b5846f18c1 0x35c6b787930c5e 0xb0e2d3853f132e) (w 0x1f6c45d81ab1ac9 0x234465284cb092e 0x2bec06a884f110a 0x21621f0c8dd023e)))) (q (q (q (w 0xc2445d86ad895e 0xb0c65283e1092e 0x47c22080d515f6 0x38c65487da87c3) (w 0xb0c40a8d5f105e 0x47c21384410a7e 0xb0e01983e1109e 0x7d41a981db1a35)) (q (w 0x23fc35c843b088e 0x1a4c348869712ba 0x29cc09484bf0972 0x132c13087db00c6) (w 0x221446884270672 0x314c29044cb909e 0x1ce43aa85cf0dd2 0x23bc5398c750f4a))) (q (q (w 0x221c51c850d094a 0x155c652810501fa 0x1a5e2d38a1b092e 0x12342498b89017d) (w 0x18c3ed84710832 0x4a2375c11f00b2 0x251425286eb14b2 0x1a5c40a8d5f105e)) (q (w 0xc2419786ad1176 0x11041f082c30996 0x25ec463889d084e 0xb0e01981fd10d2) (w 0xf863ed85d31029 0x21a44bd82c3074d 0x144c45d42c383fa 0x169c2a2827d0f26)))))) (q (q (q (q (q (w 0x17dc06a8afb0552 0x25341e08573045e 0x2ddc65f422f92da 0x111c184806107a2) (w 0x23fc13d82330252 0x1c8c4ae86e90d36 0x109c21c89450e5a 0x25b41e08573045e)) (q (w 0xb0c472894d057e 0x213c4428033023e 0x21a44bd88c7113a 0xbe415c41fd83fa) (w 0x1b54096422f823e 0x2d4c03181a504f7 0x20bc136822f0676 0xbb417e82d31abe))) (q (q (w 0xbfc40a8a11109e 0xcc0fe82f910d2 0xbf411083b2845f 0x8bc47242bf8d96) (w 0x231c42781fd057e 0x8be0ee8bec83fb 0x7c2161c03310d2 0x70c36287db04ce)) (q (w 0x2bec15486670ba6 0x234408f80d501d6 0x25142fa884f110a 0xd8c41783090626) (w 0x1d9c298865d0566 0x173c14282870dd2 0x1ce439a86b304fa 0x109c477867713e2)))) (q (q (q (w 0x2bea133c1dd0066 0x14ba1d3c0d508ae 0x1ba44d782b30c7e 0x145421c872d0e46) (w 0x22ec1d381dd084e 0x110413384a5095e 0x99e1618033023e 0x10140f98059070d)) (q (w 0x1f6c1a881c306ba 0x316c21b82a90a62 0x1c8c13e85cf0ece 0x27c439a86910d66) (w 0x11bc0ee88ef0cee 0x169c2a287931176 0x109c22080d515f6 0x17d44b683c1023e))) (q (q (w 0x28aa1d9c945129a 0xce4119857304e2 0x22ec258882f0646 0x213c2208afb074e) (w 0x25342fa896d0782 0x6ac1f043a7894a 0x20bc1918a571a96 0xf8642784270962)) (q (w 0x10e43968cf50e45 0x66434c812688af 0xc8c159882f0dce 0x115c2bb86550612) (w 0xf8445d8545102a 0x109c1d984a5074e 0x99c47281dd023e 0x22740fe80330586))))) (q (q (q (q (w 0x4438e4033828e 0xca0a3c0150016 0xdac29b40338042 0x99e2018d6c83fb) (w 0x84a161c4910c61 0x164460143a78ad6 0x8ee192823a8767 0x5c2192c4971285)) (q (w 0x101405d43e1846a 0x132e2bd8aa688af 0xa52289cc3f0a15 0x8d40bb4537838a) (w 0x151607f8a46846b 0x7f22e9c4651529 0x14fc1d941fd8a7e 0x1a5e1a28a2e8767))) (q (q (w 0x243a356c42d19b9 0xd0c65f46d597de 0x1bc61778a2a8dd7 0x2a2392c009153d) (w 0x151c2af40a9801a 0x1d1e2a38c228abf 0x132a1a1c34319d9 0x78411e44cb8a92)) (q (w 0xdee191837a847b 0x3362122c1cb0489 0xb7c5354755962e 0x2a61d080a88ebb) (w 0xe1207cc0f904b1 0xe9a12cc35106ba 0xe9e31886330c32 0x1ae412242f385e6)))) (q (q (q (w 0x2b14317475f935e 0x1e962688bd88f1b 0x2a42cc2230b5d 0x14c2432c40d0802) (w 0x166457744f989f2 0x5540c948b789d6 0x7f45008266921f 0x319c1c349778a7e)) (q (w 0x32ac289497b8282 0x266626c8bc28a27 0x227469d85131a46 0x25dc00545139176) (w 0x173c52a499b800a 0x39c40049c192b2 0xbc444749cf8fca 0x28c22b42f18bea))) (q (q (w 0x280652087ea88af 0x284640380f310b5 0x222250dc0f31019 0xf5a444c305092e) (w 0x13442854a2b856e 0x220c1094a2f891a 0xd3a441c5f50e42 0x290600880150016)) (q (w 0x17662f385d90c61 0x250a523c4cf14a1 0x9bc43e4943857e 0x2dec0964a598672) (w 0x29ae1388338825b 0x219a179c2ff05e6 0x226405e478f8f1e 0x11ce1e98472952b))))))) (q (q (q (q (q (q (w 0x1b1254fc0a3032d 0x31c2553c2d505b6 0x6943e44ac5955e 0xcbc533826c959f) (w 0xc401580ba95c7 0x10b621684448057 0x7644f44b898972 0x26c05d4bd98626)) (q (w 0x2fae0e5852097b7 0x199a1c0c6c70701 0x37655380dd01de 0x19da553c27f0b79) (w 0x3bc1224bed83ba 0x264435c87670e4e 0x3be13f86e10dca 0x32524a4c0a11291))) (q (q (w 0x1325fac27f03ba 0x1c9a026c2fd0442 0x173427c4c0399c6 0x27042e88a550562) (w 0x27062678c0489f3 0x301a1d3c6cb074d 0x77427c4a558642 0x16762ce8a549823)) (q (w 0x1df252ac4010a0d 0x354652477d89b2 0xc0e18188829847 0x25e261fc2710d95) (w 0x14fc1334c538486 0x2f4118802484cf 0x8c60d38126804b 0x1f02630c2330ae5)))) (q (q (q (w 0x31da639c7e10352 0x1cc1c34c7785f2 0x2e4e1308b9298ff 0x20d201fc1dd007d) (w 0x15e467b48f191e2 0x326620888d2990f 0x147a65fc5e70a79 0xa442ff4cd98046)) (q (w 0x338e5a2893a99bb 0x33b636283630ccd 0x346e201840f0015 0x153a523c4d9148d) (w 0x25bc3ca454f84d6 0x83c105830292df 0x8ae4d9822a9a57 0xed428284850935))) (q (q (w 0x1416060817902e2 0x26ce26a846508b1 0x11624e1c9c30bfd 0x6040934d398bb6) (w 0x352e59083489a77 0x16ba6a1c1d91a85 0x350c15845af8ab2 0x9fc06c80e91aab)) (q (w 0x3a62eb86f681b3 0x1bde2ef85e515a5 0x1a0434282e9107d 0x274c47142e99612) (w 0x92a342c82f0066 0x1234285424b84a6 0x355e2fc8aa084a7 0x18ca6afc1a50259))))) (q (q (q (q (w 0x358e2b58d6185fa 0x22b26b2c03310b9 0xda422c4d678066 0x29562698a549ad3) (w 0x35a626984651ad1 0xb4c365823700fd 0x11942698bc29ad7 0x34de0318d369adb)) (q (w 0x2cc1a481690e01 0x4400a800b14a2 0xcc3b84d6f88ca 0x42c03b81409ae3) (w 0x35ce12581ea8217 0x17ec22c85ed0a79 0x21a46a988c69aeb 0x109456c8d5391ca))) (q (q (w 0x174414b885a95b3 0x1e5c339895d0872 0x354c16986030f42 0x11642ea85df0f1a) (w 0x2fc44f44ad995b2 0x354e2f6845897e3 0x2b626bbc5f913a9 0x35cc6ba8d771422)) (q (w 0x134c28783d907ba 0x43c085800b156e 0x124c2338a97022a 0xde2085c48d092e) (w 0x28921bcc3d90022 0x26fc0ee87a1062a 0x1d2c059860304fe 0x124c6918cad0016)))) (q (q (q (w 0x180c44e4a11891a 0x77415889010f2a 0xc5460a4a2584fe 0x209c4658a978c06) (w 0x289613f8a25118e 0x21a44338c8710c1 0x284455b8a2510da 0x143c1bc845b0226)) (q (w 0x28962338493091a 0xf742ed847b0b3d 0x116411083210656 0x28942fc8b6f1aee) (w 0x124c233850f06f2 0x30d2085c10b091a 0x540058a1100ee 0x42c26984d50022))) (q (q (w 0x123424b849308ce 0x1ba4620874a8217 0x11643d089bf09aa 0xd3413f8603186a) (w 0x5400580770696 0x119c6918cad0022 0x17ec24684970926 0x9fc64a43798216)) (q (w 0xa5c4a38d6a88f7 0x1f6c41780f30336 0x9fc23d88d1102a 0xc54689447b85a6) (w 0x21b4434881d0b3f 0x7ac5028bef08f6 0xf740898d7503ae 0xdcc3be850f08b6)))))) (q (q (q (q (q (w 0x42c1bc83c909a6 0x2a9a085c467092e 0x2b840a3437985a6 0x180c3d0867306f2) (w 0x142c266889d1956 0x42c1bcc85b08ce 0x17e42fd8a108217 0xd2c1a68bc908b2)) (q (w 0x2a0c00880150752 0x124c23384090a06 0x9fc54b447b891a 0x2c3a5881f128f) (w 0x13546918011002a 0x119c2878ab309a6 0x2892508c48d0926 0xf641ee8d771aea))) (q (q (w 0x11ec08581bd0752 0x123424984670a06 0x134c656410b86f2 0xde4085850f1422) (w 0x134c609410b88ce 0x42e515810a86f3 0x94a23dc5d5126d 0x175469c4503899a)) (q (w 0x28462bb8d74926f 0x292c2d980b3094a 0xacc157826b03ba 0xfb420c8315198e) (w 0x119c09f8387137e 0x2c008834902d2 0x8e2512c3a9002a 0x9ac0fb83d70396)))) (q (q (q (w 0x289402c8073198e 0x1ba435d89250f0a 0x17fc3d087950f3a 0x140c55787930496) (w 0x92e0858d6d08ce 0x1646a28adf0165 0x1aec4928785144a 0x1e843ca879d0dd2)) (q (w 0xd3c0b48a030bfe 0x1e4c0058011002a 0xea4365833d04c2 0x140c0858d6d155e) (w 0x1d2c52885a108ce 0x35b42338503155e 0x29443a5824b0216 0x42c5578d6d0a06))) (q (q (w 0x17e44d9424b88ce 0x25a4620881e87af 0x17ec622874292d3 0x17fc3d086e912d2) (w 0x92c15b823904fe 0x5a41eb874b0f26 0x4400a83a9069a 0x119c2818aaf0016)) (q (w 0x27a2125c10b1ada 0x207c11c80ef062a 0x1bfc26b8a2b03ba 0x168c5738ac11ade) (w 0x5a41eb874b0496 0x2c00a8011069a 0x42c5578d6d0752 0x46a077c4670a06))))) (q (q (q (q (w 0x17ec4b2845909ae 0x350440f410b88ca 0x2fa4528424b89ae 0x1194281824b190e) (w 0x30a4077810b0e86 0x5a439d839f0f26 0x2dca125c4650a06 0x28e400884d319aa)) (q (w 0x140c0b4824b0dff 0x35b41d4424b88ca 0x92c37f834c92d3 0x1194281896902d2) (w 0x1bfe2ef8b228497 0x1bfc23d89830c59 0x1194557824a88f7 0x25a600a800b0497))) (q (q (w 0x13ba4c1c0050235 0x121e22d845f090e 0x28962cc837318d1 0x13e60f1836309f1) (w 0x9de20d82770181 0x28ae2fc84d50ce1 0x292e3e4807310b5 0x3172541c2fd04d9)) (q (w 0x2aa176c61905da 0x2ae0c9818f09ce 0x116229bc2dd0a6d 0x116256cc5e50be2) (w 0x1882591c34b069a 0x64a0efc62903be 0xfd458f4b7389ce 0x1834305855e963f)))) (q (q (q (w 0x304e2138a569793 0x30560de81c10a71 0x310642085fb06da 0x311627284df0471) (w 0x1546a54c5d83de 0x17ec6258469070a 0x3564344405586da 0xd961b286970e0a)) (q (w 0xaa40af82b7020d 0x2a740a685f50546 0x1a8431086c310a6 0x18fc636851d0d8a) (w 0x172c2e88285062a 0xf415882b303e6 0x241c41a83650002 0x1e5437486bb1892))) (q (q (w 0x6fc2ff87a10f2e 0x211c41b82090376 0x24010835706a6 0x161457483930026) (w 0x628a81dd0a5e 0x71c5f0821b03e1 0x1e5c47b87a10d76 0xf44d78000807b)) (q (w 0x60ee85ff0f2a 0x1dd415882850d11 0x5363d086e90b16 0x1ba40ee82110565) (w 0x297c36b885286cb 0xac415985cb0612 0x1ba44838365029a 0x211c2ff87a10f2e)))))))) (q (q (q (q (q (q (w 0x1cec010873f0bf2 0x1454004800f0026 0x2ca42bb81dd0726 0x2b7a000c0010b17) (w 0x143a350c1c1037a 0x1cac26346c388ce 0x1cae26a8d76898f 0x30e2350c36d0d41)) (q (w 0xfa464e4adf892a 0xfa60cb85f907c6 0x10e2103c0e1040d 0x8444bc4ae98856) (w 0x211c41b85cd0852 0x20de62487a08423 0x116c5e383e30321 0x3c004871c978f))) (q (q (w 0x6045d04c398026 0x844204c6989ee 0xca46868336992b 0x18e4104820f0226) (w 0x1f9415b80210e7e 0x83e009800f0012 0x3541118001087d 0x241c4d7813b13ee)) (q (w 0x2b2c3cb879512ba 0x1cfc10784690bfa 0x3c00482b70042 0x1c7441a87e50026) (w 0x6009800f0012 0x83e21c82d31775 0x83a64ecbbb0871 0x6fc15388f101aa)))) (q (q (q (w 0x162a107c8350376 0x241c16986290aca 0x17f43cb8795135e 0xb8410882b48b17) (w 0x17445dd8a6f03c6 0xd5c21c80170d2e 0xa8453e80d50202 0x241c4d78a6d0b16)) (q (w 0x1e54374895d11ee 0x211c2fe87a10f2e 0x20d415b88530002 0x4c00481bb0cbe) (w 0x23c2000c7e5001e 0x84641a82f90bea 0xadc1088001109d 0x63f2865f106a))) (q (q (w 0xe4a150c92f08b5 0x180c0008795135e 0x240078013110e 0xad626a86c28003) (w 0x221a2c5c2df0f45 0x241c4e346c38042 0x1c0e1868702908f 0x215253ecb371035)) (q (w 0x317c41a4bbb990e 0x6fc06a80ed139e 0x29f24e7c11f0376 0x2e9c2964a7d8342) (w 0x17d441a452d8a5e 0x3214297c0ed139e 0x1cfc0008bbb14fa 0x3c00980090066))))) (q (q (q (q (w 0xc2f08778939f 0x2400980330a5e 0xadc1084a7d801e 0x351c1d44ba7906a) (w 0xa825ddc5991766 0x21542d08b6107ca 0x3cc16988011776 0x72c2f089cd01aa)) (q (w 0x1e543398925174e 0x1f9423486030f42 0xdb4350857714fa 0xcc39f89cf108a) (w 0x221c41e82090b46 0xa8600780130012 0xb4c5468cd30ef1 0x35415088530376))) (q (q (w 0x2400988870fca 0xadc04c43e5801e 0x1f941f287a3106a 0x3c0098009110e) (w 0xf9606a82a110a6 0x221c1f280210005 0x20d400780130012 0x1e5a1f2c3e501da)) (q (w 0x15640dac601036a 0xa8442983e51003 0x3c0098009110e 0xf962e3886e8543) (w 0x9fc369875f0db1 0x21be1da850a8ebf 0x2a745d381070551 0xa3c10481bb037e)))) (q (q (q (w 0x4c00485f50c3e 0x273e4dd8c9c820f 0xb4c4438a7d81ce 0x24009800f002e) (w 0x83a54ec10710a6 0x2a743f282b71376 0x4c0078887051e 0x83e08388530012)) (q (w 0x1a841b689b30b41 0x176c2ea8d690412 0x2404c88868413 0xa7414f800f0026) (w 0x83e0838853041e 0x3c00980090d85 0x181c6ab8854853b 0x210c2ac86d713ee))) (q (q (w 0xa7439f829f8542 0x214c2fe8797120e 0x66440d8887020e 0x24009800f002e) (w 0x246428886820f 0x39c083800f0026 0x3c0098009002e 0x23c4104871c820f)) (q (w 0x1f9400082b7108a 0xa3c1508843020e 0xa7439f820f0b46 0x41e00780130012) (w 0x1e5a104c36d0215 0x244438605108e 0x28b2107c00f0026 0x200444346a18ab2)))))) (q (q (q (q (q (w 0x1f9600780130012 0xc2418a8a9910a9 0xa7c40d4847855e 0xaa42ea85d7108e) (w 0x241c3f280d50d42 0x18143d087970dd2 0xa8442181bb037e 0x2400982d3110e)) (q (w 0x1c720dfc20f001e 0x3c00480130496 0x214c18285f5064a 0x41c1508843037e) (w 0x4c0048887192a 0x334c4434107801e 0x4c00481070ef2 0x83e42981bf801e))) (q (q (w 0x1cfc1078d071455 0x221c0838779053a 0x2400782a11086 0x30dc40f41078026) (w 0xa7e25284d7041f 0x6fc429824b1871 0x1cfc08382a11086 0x3c0098009053a)) (q (w 0x75c29e8742820f 0x337c15985770af2 0x6fe083834b069e 0xa8623381131359) (w 0x11641c384a50815 0x102e5958b6a864b 0x1c72350c57919bd 0xc5449747e588d2)))) (q (q (q (w 0xfc3ca481b8882 0x17ec44387430c0a 0x41c1a6834b08be 0x211e25287e51036) (w 0x206c42387e508b5 0x14b240dc1070696 0x31b438483b1157e 0x16b42d9821b0d8a)) (q (w 0x86e2bc8313061a 0x1c2606d80eb0ccd 0x17ec3a18c87110d 0x14cc12b85a0908f) (w 0x42c2a142578a72 0x9a437480d88217 0x180c2f08a7b0f42 0xc3bc81cb110e))) (q (q (w 0x1c54186810b19d6 0xd341cc83a5067e 0x95c40d87510882 0xd2c1cf8639108e) (w 0x75c2d1834f020e 0xae419a85bc81b3 0x221c2ff87a10ce6 0x36429e8c650612)) (q (w 0xe7c31c8847051e 0x168c1a781070696 0xa06cc81b04fe 0x3643bc810b8882) (w 0x150a06cc81b0ea2 0x95c06c8ceb0412 0xd341a5834f0b46 0x41c1cc83a5073e))))) (q (q (q (q (w 0x366423881b0c72 0x14b212bc4a918d9 0x1d0a19ac7110e0e 0xe7c3c980d9190e) (w 0x3660838399074a 0xcf219fc6090dad 0x30a40df45338cae 0x190c2bc87430bf6)) (q (w 0x1d0a2a1c88701b2 0x6fc2fd82ad03ba 0x1e8437485cb01b2 0x36644385430c02) (w 0x26a40dfc5fd110d 0x318a06cc0d90f76 0x11a463f45438342 0xfb41fc81470f0e))) (q (q (w 0xe7c1a58349074a 0x128a2bcc1070732 0x13546758579094a 0xe641cf80d90e76) (w 0x221c3018107074a 0x4ac02c83248947 0x1e843cf869b12c6 0x6845e081be864b)) (q (w 0x33ac40f84a30ea2 0xe7c25284d509d2 0x1cec0838399074a 0x2cdc08d41bf81b2) (w 0xd2c1eb871c8947 0x36439d8107069a 0xa4c00187788af3 0x15645cc81b50c52)))) (q (w 0x15e467584a30e3e 0xe941cf84410ea2 0xd2c0df84630732 0x1cec2fc8107069a) (w 0x221c3cb890701b2 0xd2c0df84590fca 0x1cec2fc8107069a 0x366443860301b2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10939588632),(1,99512312578073),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,162730942308357),(15,227056332455986),(16,991319),(18,62871669742819887648219278),(19,846777897163235461),(21,936857034120347781),(22,8154397711225463095432),(25,2072663),(30,207264854417446),(31,1860056472676524126),(32,27986337860),(35,574467049898213322731736326276),(38,9408979023553701060770),(42,4706091021332848757699276466045081),(43,76473782548131927001776290),(63,386578382675321619935310031556661039235089),(65,1148553160883462366),(70,70126220906306276918108296),(73,571695147764778931615472001036682401054737),(74,8892371099301170454694),(75,72846304000439192561197192),(76,6789217052029919109233),(83,6862963503626974257287),(84,8191286701271551254663),(85,532371647400008772198817988742),(87,972878685790216327),(88,9408686253838492180628),(89,1035947774888738918),(98,684616420914790424),(99,1148550411634589855),(100,12987079846073605947455),(101,15827675737901775355923),(104,1148539965200294043),(107,1085487370991116408),(108,968354193227153521),(110,262463237855265752723526688774),(111,15089733905814147612676),(113,626470506219228777598032273553),(116,9039760383413524357277),(119,139103322169497),(124,8191345248066774179987),(131,1335409),(133,118209647484953),(136,716156463525953656),(146,369312763308310536),(150,544953148775759880),(152,69824827269151),(163,119860593524936),(165,42041825443648048303734247538453610658),(166,7646780415320598269475813268488230),(167,1148557007630352543),(173,810734804546076693),(178,1148522921024987298),(180,65894390187793823386845316),(182,1711554783766782029),(183,4686036006805436874800),(193,12348547133),(194,115465993148859566883962927),(195,62870009382717121824391304),(214,423386199231971335),(215,1468216364241313798),(217,114852565035825549130694684),(218,68727597793300),(219,76473782561672414241456300),(220,307042983687519092713074475052),(231,2150158270771006118241828038098981),(232,1387137825643855877),(234,11544076420),(239,940872212773726096157198090268),(242,12819161239),(243,15436406918),(245,11678310551),(246,12416385077),(247,9408924972110560551113),(254,1085494517682479270),(255,1711563579859804237),(256,37480611392548597035008028),(259,1787965339506745350),(260,571996308160244828022447947910),(262,153933305774087),(263,391233183150918057565350731870),(264,139100570279988),(265,102266259734690),(269,33618529954806426899311241529845042440923368669247),(272,140200551743650),(274,11879620740),(275,1148536114828820639),(276,7969898764534845481093),(277,63477857651019558969851533727849807903),(278,1351821),(279,56630687735833),(280,1261061223924047892),(281,15906357421),(282,8744747586222053105818),(284,981897982156111924),(285,1148522919883980959),(286,1612459097813557295),(288,170427658133519),(290,13209201878894146633732),(292,128452426897000134244352014),(293,76776124611458376775385220),(294,8892402629995650343087),(297,1139534415682822360),(299,2576128492272047002810898635546668),(300,8560262142083442729029),(302,131957436235919),(303,828761848111423633),(305,1783483730447704081),(307,1085494517682479280),(310,105014904504479),(315,8892235962170593083528),(317,2213847997219260760072),(321,15237379929192672763923),(328,1697926884815781926),(334,1335383),(335,4564094347064296982101504237215865),(336,1013428126947205273),(341,1139511872942522516),(346,1148541614467711129),(351,1148557008704086178),(352,132503903371409),(353,9335178535358992711837),(354,126035017979635242799349786),(355,609138439011897359808215982246),(356,66498963570875804693971084),(358,9076897086833086128283),(359,77078356160951918754439330),(370,828759099332354205),(372,1085468677414076575),(373,828751402549616785),(374,9334908288042517389459),(375,851279847053607069),(376,139100771778741),(377,76473561187221734788710557),(385,9335137989765656592546),(387,1657386791655301168),(391,1720444882952609823),(402,513186687459178441147536237871170765193241),(406,195719646912557),(410,59485184138905808780514904822820470850),(415,208915733127281),(416,108312969494662),(417,262474421489161483201370275844),(419,66523675000840),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(423,124804368744580),(426,14020912673427993042980),(429,13691822212),(432,1788082988123422745),(434,1950255458145812527),(435,1008905282778824725),(439,64987548235618360952504452),(442,74357129229057803783684231),(444,1013428677844263057),(445,77078097884006441846825117),(446,104466222579864),(448,277332120402588641210264829996),(456,4686035998008270094368),(457,24025817167),(458,15053020595190753755202),(460,923326993851793540),(462,22817685581),(463,932334193106534532),(465,68727597654076),(466,986377388634980484),(467,9335151512112028041378),(468,119860593524899),(473,9076883578784056991945),(483,8707854109071897624645),(485,1657386792527716423),(491,9408852905719624179910),(496,8744603462786566275220),(498,233654476177444),(500,77077212323189069018554518),(507,1585320400316006417),(509,103915996954786),(510,103915527094429),(515,9408974517204690936015),(517,1010265461698437987234662842399),(534,188022797328471),(536,77078097870501145153880262),(545,1855597951952076832),(555,7637857357461762179208),(557,999917878962077846),(558,9261373532570816012438),(560,1013428127551529110),(568,8302034753247216074897),(569,2251609936497299083896645445173292),(571,186923352809492),(572,17614218290707897049534109230584676396),(573,76473265944738765915865238),(574,15827855906080488570906),(579,5152341173534668555024111376777366),(591,138553499295900),(611,2150173131189928875084353894891550),(612,77077876437481676621471894),(613,279808000370424893023302664236),(630,8265145769249180598430),(636,6912925703),(641,1139534415481471191),(642,5111704542923278284822045606903944),(644,8302034751047790600349),(649,9408979007052905709592),(652,38085074311364760010285086),(662,108210888628097960200814670),(663,139099159863317),(665,860290895404531877),(667,1387177408264028205),(669,9408924972109419585698),(673,1261061225534709785),(674,8117414155484079988869),(678,1603350194404491300),(679,1333127614524760081),(680,1080962876816883733),(681,14462814841979846115358),(682,98966516727829),(687,309519165997544756919495245870),(689,77078097884006442517938335),(691,13429788193594314162220),(696,138554573168812),(697,131957301805228),(698,9298244511517264969932),(705,314470321470415540720478142508),(708,13503521126143398363175),(709,68727060471837),(710,13503584176538181550126),(718,140202833731759),(719,69827108847647),(723,139102919237789),(724,13577312605486631493677),(725,122408425186410819356295234),(727,1657393389933281328),(732,132506789404792),(733,70125630574459423940616337),(734,169328817643570),(745,1040455223679312073),(748,139103456428220),(752,8120606740),(759,1022421581635739802),(761,14020088513050473570349),(777,139101979844796),(785,1711436585125765173),(787,5132068673496845731939147031150737),(793,139104060407996),(795,1540284404713701407),(798,22817759300),(805,76473561164705936614850716),(806,20669964308),(810,140203706269886),(813,1751936540138848260),(814,170432825442335),(815,843829),(816,1787965337157812228),(817,68723503702036),(818,15237325877749666086919),(819,1823994134176776196),(820,1842008532686258180),(821,27985281092),(822,572025879736803359),(823,563017031214579732),(824,1148557009710989502),(825,3547445),(826,34088887427092),(827,227055460081702),(828,1751958533056086060),(830,544988887534264349),(831,3350793),(832,1085470876638658719),(833,3350797),(834,86869942403159),(835,9408965504507206557855),(836,1769972931565568044),(837,14352044320389790793794),(838,140202632265839),(839,626464157218677831915835392145),(842,3449113),(843,3911083585281550499844),(844,3514649),(845,3547417),(846,1585336894333083680),(847,1603350194404778052),(848,14093884495994811113534),(849,7674750854955969683591),(850,3514653),(851,3547421),(852,13209472098723770982449),(854,188022595969055),(855,14647034586384019038212),(856,3350817),(859,1337631218984419376),(860,3481897),(861,3547433),(862,14499618272979467206722),(863,14942340130748496445506),(864,1783483730447679532),(865,80273342496855),(866,1819512527466643500),(867,1842030525603495980),(868,15385147559110341443610),(869,139100905914530),(870,9408947495606255190178),(871,9408974517205159870566),(872,9408924972109419585712),(874,885524789128048197636),(875,208915598884977),(878,1715930835213123604),(879,4685909895567288565780),(881,3137847),(884,3547447),(885,3763487110841554223108),(887,2597141),(888,77075699505508196780597405),(890,3350845),(891,9113547359708362563741),(892,713087618361816311629506379800),(893,25502392427),(895,1130522268155822230),(896,72846304040972138493558980),(897,210015244632123),(899,3252551),(900,1823994134646661126),(901,8301940140817106763911),(902,188022327394323),(903,153933775577093),(904,14610298737421724516418),(905,66527702040644),(906,80273342496875),(907,262472305868950137102397882384),(909,119688342092277903713206338),(910,109960961769604),(911,1134987379439861884),(912,1139514621721690274),(914,6862968002277859770501),(915,169328347856916),(917,1148557009174143191),(919,2555846082063747991168796903096350),(921,515043811359123902082040602744),(923,7674552683927042113669),(925,1143994578694602878),(926,1080944183911415920),(927,963850593599782998),(928,13577375657532561612848),(929,1035908187637710950),(930,12987656376651138998304),(931,34156176199688194714189870),(933,1144034165945630846),(934,1004420927826411550),(935,2891897),(936,684627416702812184),(938,7220817622970876512676089870794788),(939,572025878663004191),(940,163279624413192),(941,3481957),(942,229256563433501),(943,169881459138564),(944,69827377897575),(946,34156213174254881468710950),(947,3481959),(948,216193674982400008),(949,7464832944337904382840132078010414),(950,1643872141999194156),(951,1008886589873487968),(952,981902380337037398),(953,1860055372158091323),(956,810728206269186100),(958,1148557008704381135),(961,3022969),(962,3481969),(963,657604719426961424),(965,1860053722890649650),(966,76473782561672414241456312),(967,107605762221014275765141524),(968,8892371098750474723463),(969,119860593524856),(972,9408852906269715611798),(973,855785096418181265),(977,68727060529205),(978,1013432525396369528),(980,8117414156583860076691),(981,25703202866),(983,1657393389933035568),(986,9408699766287916875924),(987,1148541615004549255),(988,210564866326588),(994,711654512695975969),(995,34087008182297),(997,544968543817842708),(1002,9408947495607328972962),(1003,1657386790648520749),(1012,66524480446484),(1018,1612356293946564646),(1024,68727597834260),(1026,7220780482351403536133221339480100),(1032,72543851193610551338541168),(1039,711649014467035166),(1045,1819512526996881452),(1051,25300885557),(1052,8855473082259450224692),(1053,1720545490481061935),(1055,132503634845858),(1060,1148521271421845649),(1062,12987016787982039621649),(1064,139100369059993),(1068,13577312605485356417069),(1074,1013429776953188485),(1079,1013431976446271693),(1081,33853833920188962826453008),(1083,140200082014383),(1084,7564070390512772808840),(1085,9408924972109151125670),(1086,76473561092628549555568802),(1087,277330608654923736974124138512),(1089,9335043392732535292066),(1091,80273342496888),(1092,1139534412930850964),(1093,860283745827127432),(1094,8191327264457543114887),(1095,1098981675722277045),(1100,102266460979345),(1108,210015244501051),(1115,77077544328550300773507217),(1121,1720444882952626235),(1127,1842008533156143110),(1129,65893984345899656180539525),(1131,8892402629996791070865),(1133,14093884496544566591535),(1140,2892057),(1141,1720444885033271358),(1142,1720444885033271327),(1143,22952001623),(1145,1148550408480137378),(1146,1720444882952806462),(1147,3416421),(1148,169328817643545),(1149,1098977826827378841),(1150,9408812373322977894598),(1151,3383639),(1152,3383607),(1153,279244069765586952),(1154,1720444885033295903),(1155,3416445),(1156,4612172460518827065376),(1157,4686036004055785652256),(1158,4612235510914549915680),(1159,8191340761509711290518),(1160,14093884498193834369086),(1161,140203706269907),(1162,18858360919),(1163,18858000422),(1164,77077839399883288928788628),(1165,1724948482580209726),(1166,1035941177416278159),(1167,20804255797),(1168,22817726484),(1169,114854742080441801516089381),(1170,3383679),(1171,3137917),(1172,4686036011752165457980),(1173,572025877991751711),(1174,6936791010669057171596),(1176,8523538463),(1177,4686036006805302992976),(1178,9408979020801566482594),(1179,1103503968993730758),(1180,1148550411634221218),(1181,196819964190790),(1182,119307280253024),(1183,119305065463832),(1184,572024231006421054),(1185,9408979022453518598306),(1186,6308945940),(1187,69827108970527),(1188,631422264826731199368785027217),(1189,74356907868128918866485383),(1190,140204712886453),(1191,436900846740586528),(1192,4686022494356415168544),(1193,1148541614803320991),(1194,3121461),(1195,119307280056406),(1196,3800470679781909250086),(1197,2548021),(1198,3416405),(1199,436900846405025812),(1200,3579091736498885148704),(1201,3514721),(1202,8523368657784919367830),(1203,3449173),(1204,628950012817080541043446350025),(1205,14094852773213029253207),(1206,1148557009576886460),(1207,1697926886695092286),(1208,68723503685652),(1209,1085491220020011161),(1210,169328347742228),(1211,1085494517682479238),(1212,262470492037476332793191841836),(1213,547234787033148138533122416776),(1214,7933005284632488460420),(1215,139104999932085),(1216,140200082014367),(1217,711652314142883973),(1218,170428396429362),(1219,2531449),(1220,66524010545172),(1221,3615868112362147184660),(1222,7010609527006506008721),(1223,972877035851686024),(1224,3416373),(1225,139102986592444),(1226,1139543211641512124),(1227,139104395829405),(1228,1148541614534811849),(1229,8892371094902385746053),(1230,119307280253014),(1231,196268329041940),(1232,7969961827575153287318),(1233,186921540542484),(1234,3514709),(1235,14905473675745324285998),(1237,25300713492),(1239,3383655),(1240,68727060881461),(1242,1139534415481462938),(1243,9335065933273479381197),(1244,1148541614534819999),(1245,2793593),(1246,229256563884068),(1247,968358042658701342),(1248,9408965510005369086171),(1249,3121273),(1250,169882936098876),(1251,208915598811196),(1252,7969898747490334834833),(1253,7969898764532966408337),(1254,169328817643556),(1255,68727597400084),(1256,2271904730338006202848682145497134),(1257,69827377684511),(1258,1148557009711120606),(1259,2150158270771006118223683948429316),(1260,9261364504478491115668),(1261,846777897163382932),(1262,13577312604388260708369),(1263,4612122919274128310304),(1264,4612235510913610252320),(1265,1878102211830980676),(1266,110629920931010478137262126),(1267,1139531116677685405),(1268,170428463489062),(1269,4686022487209387999264),(1270,3121495),(1271,3514711),(1272,423386199231971366),(1273,162731278073894),(1274,14314948152665208881180),(1275,208915733127276),(1276,186923621056532),(1277,186922480082973),(1278,8191327264457341788313),(1279,195720318058549),(1280,109961633005589),(1281,11678310534),(1282,12617900199),(1283,12752126013),(1284,1148555905367113890),(1285,188572754493472),(1286,76473782561661418252648610),(1287,12987016787982039646225),(1288,69823657410009292181127279),(1289,25569148996),(1290,22817431572),(1291,207261498900500),(1292,8191210155471250104470),(1293,1035913683047718933),(1294,131954818130029),(1295,153933775577105),(1296,229256563925060),(1297,1878069772278186061),(1298,9408884439714182652111),(1299,8117414171977157157004),(1300,169328347742233),(1301,1148557008301646014),(1302,208915598770227),(1303,1139534415481471135),(1304,563017030879035412),(1305,7674552679528794226821),(1306,226507784814612),(1307,12544263394565292081156),(1308,1013429776953188487),(1309,229256563556412),(1310,4169459609949052469280),(1311,4169450602749797728288),(1312,124809201172684),(1313,1387137825643986969),(1314,900799097895395409),(1315,9408920465212465315952),(1316,195728304013348),(1317,810732054760554512),(1318,132503769120913),(1319,103915996545052),(1320,1080983771162443888),(1321,1585320401456832537),(1322,8302025743849005637833),(1323,45082124427284),(1324,76473561092629649805295761),(1325,193529012559904),(1326,963849490866053129),(1327,1148557009711120574),(1328,1540300898059345990),(1329,20804182054),(1330,1080950780511256639),(1331,7674638263315883761806),(1332,27985068109),(1333,132503903371439),(1334,27985420365),(1335,208915598368797),(1336,8117553784115361456276),(1337,423386195406520328),(1338,6936718951975306297477),(1339,68723033915421),(1340,8302025743298780012703),(1341,66523675017252),(1342,563016477901561881),(1343,972878684850651271),(1344,1085498367650930864),(1345,1139515721770090655),(1346,186922815430681),(1347,828759100137685149),(1348,1878104411056021572),(1349,14093884496544566927454),(1350,846776246755074196),(1351,1080995314960629904),(1352,3121509),(1353,74357239914028594649227462),(1354,7674683293264038183052),(1355,69827108945951),(1357,109961364504585),(1359,8191286718314182787217),(1360,1148555360443572383),(1361,20804427838),(1362,8117414159882394960005),(1363,20670021685),(1364,1720444885033213983),(1365,8523395679932775022793),(1366,1585320400517308433),(1367,1139534415280054473),(1368,1085491220154351823),(1369,1013428677844271263),(1370,196819494387782),(1371,1085491219751690447),(1372,1013428677374484637),(1373,1013430327178879133),(1374,207261968801842),(1376,1085491220154228889),(1377,9334881263145278742681),(1378,626465669999509048910098399256),(1379,14020088505348523270165),(1380,68727665008700),(1381,69827377963068),(1382,1711437685778645052),(1383,6641476413471297085465),(1384,1085471976418918562),(1385,75564874335441879278280861),(1386,7969930299079226622021),(1387,572025880273731646),(1388,999917878962077875),(1389,22818234450),(1390,1022418282630906004),(1391,8302034751047589240989),(1392,1139534415280054460),(1393,515040789376629770735007703182),(1394,8302021240249378193558),(1395,9335137992515777699993),(1396,22817177619),(1397,208915598770267),(1398,1080947483116707864),(1399,71939277553794800009076881),(1400,8523395679932774949014),(1401,9408965508355497582782),(1402,108211847827261846859669536),(1403,1148555360108077246),(1404,131954818285617),(1405,85772108496917),(1406,170427658149897),(1407,1144000077460652053),(1408,32038784983802034472189980),(1409,1720444885033402430),(1410,77078097884006443725979810),(1411,5172623587369781914494649096257638),(1412,132503500660909),(1413,1008892088639291413),(1414,32947139568993738032529436),(1415,9298163434072474353694),(1416,103366442483775),(1417,74356907868128919269482655),(1418,196821105123431),(1419,23891632164),(1420,1720444883154198590),(1421,123314603042287727034376258),(1422,9076843046387410583686),(1423,1657386792662081613),(1424,8560262142083443769477),(1425,609133602681357510002217107588),(1426,208924121587772),(1427,1396143375564267558),(1428,24025874535),(1429,1585320401255530527),(1430,1697874653382606856),(1431,8560262142083645120710),(1432,423386195876323348),(1433,1720545490481430559),(1434,436900846404632596),(1435,140204712845471),(1436,208915598286893),(1437,66522601168904),(1438,274855635860932423614562992156),(1439,202317723689008),(1440,77078245480486929828659406),(1441,2785347),(1442,2941049),(1443,72544367756494956485927066),(1444,9408924972660920287408),(1445,1720497661725851710),(1446,3023129),(1447,7932901679850289528979),(1448,968373436358566035),(1449,102266460635152),(1450,77078356133924276226678990),(1451,186922479886361),(1452,238046415101972),(1453,1013430876867526809),(1454,186937780977684),(1455,24025817158),(1456,1720444884026662943),(1457,1148557009576632508),(1458,153933775577107),(1459,7969916788280344584325),(1460,69823657410009289765077124),(1462,153933775609881),(1463,1148557008100319422),(1464,66523675017224),(1465,7933032301282249097366),(1466,2433145),(1467,20804255763),(1468,1720444885033402462),(1469,2302073),(1470,1148557009576493165),(1471,1013431426018943096),(1472,9408812373322977894601),(1473,1004420928095117432),(1474,1148550411634589886),(1475,8117490733720443977873),(1476,188025011920983),(1477,20804157447),(1478,7674750854955835465861),(1479,140200350449823),(1480,13577659425541107597420),(1481,12616982577),(1482,1612358493171146822),(1483,8781695141208057897161),(1484,229256563925028),(1485,9408852910118408527992),(1486,1585329197751574560),(1487,153933775577095),(1488,66526963695648),(1489,25503432811),(1490,9408924972110828986569),(1491,139099160911924),(1492,170431214927879),(1493,51509735027119074660946957828498800644),(1494,12986944721041146249247),(1495,188022998622239),(1496,162730942341125),(1497,1148538315999994054),(1498,77078097884011393944461510),(1499,22817218565),(1500,13221601412),(1502,66526963810336),(1503,981886983952621719),(1505,1013431976446255305),(1506,1013428677307343007),(1507,549710667369784140738967240838),(1508,37783470270965980770877486),(1509,56826302738945650591973523),(1510,1035941177416278153),(1511,1085491220020134033),(1512,63778253305456582278062212),(1513,7969822189595405648007),(1514,9408924972659309617328),(1515,486442639047311396),(1516,170432825565231),(1517,7674561686727914750087),(1518,14093884491595489370191),(1519,4686035996356855111709),(1520,195720318345252),(1521,53332421566496),(1522,572025880273862718),(1523,1148540514217484408),(1524,1085491220154343625),(1525,195720318304309),(1526,227056064118871),(1527,67),(1528,207262103019558),(1529,9408920465211995185272),(1530,8121016373),(1531,369328158350393373),(1532,1720444884026376243),(1533,12987016787982039638033),(1534,436896998113927197),(1535,8892344075504718635209),(1536,1085491220154384529),(1537,238718270189019156),(1538,1148555360108077278),(1539,1148548761964372158),(1540,8120844356),(1541,8523368657784919343254),(1542,139104060407965),(1543,1148548761964232863),(1544,6912925766),(1545,47830903496724),(1546,1108013067185733795),(1547,9076770979996205965462),(1548,1400686560898859058),(1549,9076798002144061571207),(1550,1585320401456848921),(1551,1878068121400131637),(1552,170432825565215),(1553,9335133486166498844693),(1554,27985068100),(1555,12987016787982039588881),(1556,2547833),(1557,12818784306),(1558,8255381566),(1559,619042864433931441464321237149),(1560,1013428127148531847),(1561,169328817643540),(1562,65287750332474188973015172),(1563,572025880273731615),(1565,1148541614803255455),(1566,968373436022988947),(1567,1139543209560907938),(1568,1044962120633180246),(1569,65289669010057028514816133),(1570,9408843898519966613556),(1571,20804591669),(1572,29058981941),(1573,1040449724912705683),(1574,8855504629451168391316),(1575,534855084371945943980223701127),(1576,436896998113927193),(1577,2251609936497372893390938084573223),(1578,9076798003793396162710),(1579,7969898764532966408327),(1580,9371954918370355814558),(1581,153938137653265),(1582,631422266339539869743703294004),(1584,131957301805246),(1587,14832672917),(1588,12987052816778119340063),(1589,1612350795918622767),(1590,314468809833471633322033012780),(1591,1013431426018943123),(1592,981897982155882520),(1593,5756068777312087449624),(1594,227055460081726),(1595,139100904914972),(1596,1711437685778194461),(1597,1711436586065240109),(1598,12986944728737794744337),(1599,65289669010057028514816145),(1600,707149264137011320),(1601,1657386792527716400),(1602,66522601168916),(1603,69827109462119),(1604,1585336894332600351),(1605,8781695123062088728678),(1606,68727597834276),(1607,1261061223655571473),(1608,8560329705974398500998),(1609,9002961468658854166676),(1610,14362632313),(1611,51682885386278),(1612,65894168813340393276055685),(1613,1148557009375518910),(1615,1148541615004549240),(1616,14093884498193632993367),(1617,98966516703367),(1618,9335133486166498844820),(1619,9335178535359395365021),(1620,369311114040868881),(1621,123709823844559),(1622,9335065932723052249140),(1623,8523364151435908554902),(1624,1085491220154351761),(1625,1085498367650955373),(1626,12349472829),(1627,1148550408748392593),(1628,20804059155),(1629,5172633493308612027649046307135638),(1630,7969961814929628668051),(1631,9261373541367915528358),(1632,1144031963700273247),(1633,8302016732800856170616),(1634,1080973868241920017),(1636,9408852905719624155286),(1637,1085491220154261661),(1638,1657386790648406055),(1639,1148541614803247305),(1640,631425892711165841506279620694),(1641,68727597834293),(1642,999917878961578119),(1643,8523409190731656716435),(1644,1603340847548768261),(1645,65289669023569476798521479),(1646,572023679438274598),(1647,1720444884764966974),(1648,25569247319),(1649,66527836299334),(1650,262463237744553761983627837444),(1651,2271904729128194831414527776571396),(1652,65289669037080275546398856),(1653,1008926177124515936),(1654,17614360247762339142214889415664353284),(1655,4686036006804564664340),(1656,10000212050),(1657,1860157077789138982),(1658,1950285695185379366),(1659,8121073767),(1660,972888032578576517),(1661,13909417055807471452239),(1662,7933005259342915731601),(1663,1585329197751148561),(1664,74357719596934552016502918),(1665,25300549685),(1666,8120680501),(1668,9408839379524156366998),(1669,20805312565),(1671,311998672742772290377899892766),(1672,369312213820973076),(1674,169337474687001),(1675,153933305765896),(1676,23891558405),(1677,1085487370991116421),(1678,1148555359906750654),(1679,2150190453584585906418744278794244),(1680,13577312605487772336145),(1682,1333091880531075089),(1683,34088417640468),(1684,170431215026229),(1685,1139543211641364661),(1686,20804591678),(1687,25300885566),(1688,8121016382),(1689,8120606745),(1690,1842008534095642628),(1691,153933708468241),(1693,10330604557878645956628),(1694,229256698241137),(1695,37480611392548597034950684),(1697,32038969451238373051219972),(1698,162734633517064),(1700,37480611401557445557133340),(1702,1148557009576755261),(1703,846777896559460511),(1704,69825498636308),(1705,9076820523440800456902),(1706,767554863326387012109378666500),(1707,1148555359034204319),(1708,1860040527677186086),(1709,1148557009710866622),(1710,77078245480456139811684514),(1711,4464242683972142899208),(1712,139104060407981),(1713,139104395952301),(1714,139102583685172),(1715,16980295800),(1718,123709488226505),(1720,1139530566855147724),(1722,71939609662750368669941926),(1723,1148557009174118615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754726 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7c06c80210ee1 0x36608383a50732 0x10e451883e50e51 0xfe413585b4837f) (w 0xf961a984ca8527 0xe7c1d280d90f25 0x1e5a06cc1070732 0x2c06c44a39a7a)) (q (w 0x28e400a857994a2 0x1a45ed45a1881a 0x264448383548caf 0x1eee16f8bf686ab) (w 0x2f5a3acc75903ed 0x31523f2c1dd0a2a 0xdcc549481b89c2 0x14544c548478bf6))) (q (q (w 0x2156136833290a7 0x33e06680cf02e1 0x350a0aec48502b9 0x2b1c0ef48f185ae) (w 0xb842b0862883bf 0x262e0ce84fa925f 0x3152429c1cb10a5 0xdb438049a9899a)) (q (w 0x5b60b68ba08e03 0x2a1c8c4af0721 0x8e20b4c16906d2 0x26b623f83db076a) (w 0x8e24d9c41710b5 0x4e251cc4150812 0x249c36b4a9381fe 0x1942493c60911da)))) (q (q (q (w 0x43c3bc4a8f951e 0x20c29e4a99822a 0x101467487368107 0x10bc60c4a9d80e2) (w 0x207255fc2871972 0x183c5454b6b8226 0x1c1438386bd0e36 0x2e7457a83349517)) (q (w 0x2bd60e38754866b 0x2da408c81171645 0x12642b4847a9777 0x279c22d84e70472) (w 0x200c1bc8ace9783 0x1f22567c497195a 0x135c51c881d033e 0x140c567850b0a22))) (q (q (w 0x2b3e0cc812a9473 0x15743a0821717c1 0x1d062138b34842f 0xd741b68b9510c1) (w 0x2f5e2138c50972b 0x2f6e3d98cf50f4d 0x21825fbc2851a85 0x13a41bd4c199652)) (q (w 0x21de43b8a869873 0x245a543c8e918b5 0x31462e88b9f03b6 0x2c0262ac26b1a49) (w 0x200a62fc30d0626 0x2a2c2964c63833a 0x246e48d88ea9517 0x1f22632c1550329))))) (q (q (q (q (w 0x9c41fe4c9d8356 0x3382138c2e50d02 0x331e31082e5895e 0x21a2670c4af1235) (w 0x1b4462e4ce98042 0x217a368c8351272 0xd940a64c5d856a 0xf44d78b290726)) (q (w 0x145430187a10f2a 0x21840ee85a310c6 0x33a442e886d0da2 0x13da1b2c85b10d2) (w 0xa3406946d187e2 0x341e25a839499eb 0x119c686c02110b9 0x207423489fc9a27))) (q (q (w 0x348e0d581a30fce 0x217c692c7c91742 0x26b41f68401080a 0x34e642d83d91aca) (w 0x175420f856b0c95 0x34f622d846308d2 0x106c430883919c5 0x34f41ae885b06da)) (q (w 0x21b4050826d0d96 0x44c59b81910326 0x6740d4881d0f92 0x26b41f688351742) (w 0x200c24084851aca 0x217c1da82390922 0x2e8269ecd39195a 0x200c69e87e7034e)))) (q (q (q (w 0x8e4656849110be 0x32b61da83ed1a72 0x8e269cc3ed1741 0xcca69ec4010ba6) (w 0x6541fe80b70572 0x2de41a83230d0e 0x241c05b833f10d9 0x120c43586050f2e)) (q (w 0x120422c8469090a 0x127c2fd89ad06da 0x32b424d83a10846 0x219c010885d1a7a) (w 0x2e840d0881d076a 0x120422c84690fce 0x34f41b6885f0936 0xfb4010885d0bf6))) (q (q (w 0x2de65683b5135a 0x3552211c3a10935 0x216a240c5d10856 0x126e4d980b7816e) (w 0x216c20d836d1a49 0x217c05b89ad07da 0x24ca05bcd0d0936 0x21845d9886d0ab2)) (q (w 0x26bc5af449b90ce 0x2e82499c5fd0f2a 0x105c3e4885f0346 0x24ca4d9c3ed0836) (w 0x34f64308d2586ba 0x126c11c4d41816e 0x26cc1da83ed0802 0x350422d8113103a)))))) (q (q (q (q (q (w 0x21ac05b89ad08d2 0x101411c449b995a 0x68c43687c91766 0x126c42f8ba10eae) (w 0x350422d8113103a 0xed44d683ed08d2 0x86a24dccad10d6 0x196210dc9110966)) (q (w 0x1d5e2fc8323168e 0x12143ab821b10d9 0x101411c84750906 0x33fc0d087c9103a) (w 0x218c42b8ba109ee 0x11041da89ad07da 0x1e5c4ae849b0fce 0x258c3ca8925135e))) (q (q (w 0x17f43ce87850f3e 0x2184656886b10ce 0x172436b40b7816e 0x123c2aa821b8872) (w 0x2dc42f84010472 0x17f43cb895d120e 0x32b443583b510ce 0x6ac5d040b78936)) (q (w 0x106c20b87c910be 0xfb424d87e7016e 0x244c47e40b790b6 0x2de05b8d0c8907) (w 0xf661ee83d90905 0x116a241c0b710d1 0x126e25284b716d6 0x25ba3abc1dd19b9)))) (q (q (q (w 0x23f618a8601185a 0x6e42b385870ed9 0xd4c0e389788373 0x16042bf87470a3e) (w 0x22a443188570456 0x191430785c70c8e 0x17f43cb88f7062a 0x1624148456790d2)) (q (w 0xf3c35e87750eae 0x13dc434886310ae 0xc54322860f0c8e 0x21a42fe879f12c6) (w 0x1c043ab88608523 0x216c148885f08ca 0x21a44358d65062a 0xd442b3886711da))) (q (q (w 0x148c10f81b88523 0x218c42b82910a3e 0x183c2e386471152 0x1e5c47b83150c8a) (w 0x159c47688690bfa 0x257418a88f5073a 0x6e643485fd0f2e 0x68c69184e11039)) (q (w 0x138427382388523 0x148e08b87788a3f 0x9613780a10049 0xe2a2b3c06b070d) (w 0x13545aa45878682 0x1d5e2aa84388b13 0x4e23b6c07117a1 0x20d43b6877599e2))))) (q (q (q (q (w 0x21a46b28435084a 0x2d9c32b834c9223 0x116c28f808b0822 0x18143ca89af172a) (w 0x20743e48b3710da 0x69c0d081ab1006 0x10d441a89110fce 0x2e321a6c8691aca)) (q (w 0x189c0a981091132 0x22c24c841102ee 0x9b444c8a669223 0x28c0c8819702a6) (w 0x20744888239080a 0x6843e4880318ee 0x11343f38d23034e 0x20d41a68469089e))) (q (q (w 0x10d42ed85e90b46 0x115a0c8cd650866 0x36411c806f010a 0x31dc40e81191222) (w 0x1f9c0d381a11006 0x176c2f485a3106a 0x348c3e48433086a 0x35940c8845508a6)) (q (w 0x1e5c1a88c24869b 0x8e43028803153a 0x2a6440e8b67033a 0x348c3e4834d0226) (w 0x644228845508a6 0x21a46b28433084a 0x234c13981b68323 0xbfc202838706b6)))) (q (q (q (w 0xfe45d08868836f 0x8e40b481b70f92 0x10cc2ed85e90b46 0x10d43b684690322) (w 0xe1a0dbc8351aca 0xef41db80ff06de 0x6dc24c8635189a 0x176c2f485a305fe)) (q (w 0x359421a876d08d2 0x2a6461a41b7906a 0xcc443e434d886a 0x8e424e8141014a) (w 0xc401a802b0182 0xfe41c387c906b2 0x1dd422a8ba107da 0x10cc21285db069a))) (q (q (w 0x1db4234819109e6 0x35940db8835086a 0x26ec3ab402b90d2 0x362018c869084a) (w 0x4ac01c80591466 0x1c6c40e86610146 0xd64318857096e 0x25b406883e10441)) (q (w 0x8e401a886d0ce2 0x36c25286270932 0x10e45db84fb01aa 0xfb41fc83f50f92) (w 0x178c2d188351742 0x10cc21a84250bd2 0x1e8434d82ff0fce 0x1e7c4b1879712ba))))))) (q (q (q (q (q (q (w 0x64401580310c0a 0xae4348d650bb6 0x39c2aa8c77194d 0x3bc3f38a39190a) (w 0x176c015885f08ca 0xae4348d650bd2 0x125c52a8aaf0471 0xc66b284650a06)) (q (w 0x119451c85551909 0x21a46b280ef0fce 0x12dc47e40318062 0x2ef458f8256806b) (w 0x218441c86a1042e 0xd440e8b130bf6 0x1e7447b89250f0a 0x215c30187970f2a))) (q (q (w 0xc442f85a310c6 0x8e45c0886d0792 0x296434802b1aca 0x646089851f08b5) (w 0x177c5718c610c5d 0x2c4c20280a3126e 0x20743e482eb0a3e 0x6840d5880318ee)) (q (w 0x217c01585a3034e 0x20d40b482390062 0x11620dbc0a51aca 0xd6c2fd873707ce) (w 0x10142dd83870a82 0x6743e48a4b1006 0x1f9c0c8881d0346 0x8e40b480a5036e)))) (q (q (q (w 0xac2d18d65106a 0x121a052c03110be 0x15143188a990baa 0x1f244018c770922) (w 0xc442f8291033a 0x35945d986170742 0x126c43641b7903a 0x2d5443642179766)) (q (w 0x85c1b68b9504af 0x217c2d18d65094a 0x21b210bc3a10062 0x359459b8191172a) (w 0x17e46228b408323 0x168c1b68b9510da 0xa440db8bbc8523 0x1e544d782170322))) (q (q (w 0x185c1d08d650c0a 0x21a4018885f014a 0x6de01a886c8323 0x217c0528d651766) (w 0x321210bc8690062 0x279c4018555034e 0x21a46b28217103a 0x1f9c052803110be)) (q (w 0x2d1414841918322 0x2941d086170322 0x13ea052c8691aca 0x15bc319849918c6) (w 0x207411084a505fa 0x17e459b8a5f16aa 0x2e5449d886d0aee 0x1e543cf89af12c6))))) (q (q (q (q (w 0xd741b688610c0a 0x35941cb85a3106a 0x646434803110be 0x359425284b704ad) (w 0xedc2a08384842f 0x31dc24c86130c66 0x168c10b867d1006 0x217c0528191072e)) (q (w 0x13da10bc8690062 0xa461f782578966 0x2cdc43688391516 0x218428a8217103a) (w 0x168c220886310ae 0x1e5449289af0756 0x294302879f12c6 0x21a4018885f1aca))) (q (q (w 0x2d9c64e8324842f 0x45c3f380d906b2 0x18140c8894b0226 0x17ec018885f014a) (w 0x3594015821712ca 0x15dc5c842eb90d2 0x155c2b7822114be 0xafc40184990c66)) (q (w 0xbac40e84ef0cfa 0x85c2fd8459094a 0x20d4302879d0f0a 0x35941cd83970056) (w 0x644434803110be 0x24940dc40a5814a 0xfa0c8c6050f2a 0x20e458f8a8b0966)))) (q (q (q (w 0x218c42b8b3710da 0x14546b285a30882 0x1e143ca8925135e 0x217c43086050f3a) (w 0x275201fc8690062 0x20e443685f914b6 0x68459583350aee 0x26bc4b1803f103a)) (q (w 0x145430287950f3e 0x1104431885710c2 0x1f9c018885f0b46 0x21a46b280a508d2) (w 0x6e61b08710807f 0x218c42b84fd07de 0x2cac5ce87a10d36 0x684302879f12c6))) (q (q (w 0xc442f84690fce 0x85e4348d65014a 0x3214159803b119d 0x19c41ca83091676) (w 0x2cac10b84a5096a 0x1e7c3748963173a 0x218c42b86050f42 0x1f9c0d0803f0bf6)) (q (w 0x21a46b280a508d2 0xee436803110be 0xea10bc39718b1 0x21a4018885f006a) (w 0x6340a98a948077 0x296a0c6c08b02ee 0xbae302879f12c6 0xbf6434803110be)))))) (q (q (q (q (q (w 0x200c63b84990319 0x1f2420882fd034e 0x20d4252851f184e 0x1e7c4b184690fce) (w 0xc442f8d650c0a 0x8e20c6c0a510d2 0x3a40ca89110146 0x2264136861902a6)) (q (w 0x45c2d1883504e6 0xfc2fd818d08c6 0x6ac3e48c770056 0x217c0d3880313ce) (w 0x29423487e70062 0xbf601d881d1aca 0x279c17e8c991719 0x69c0d588030f92))) (q (q (w 0x11a43f3803110be 0x46408b80d9014a 0xfc2fd818d08c6 0x359401d881d0056) (w 0x5c405b818685fb 0x275a05bc08502f2 0x1f24507805b0966 0x39c2aa8c77016e)) (q (w 0x2cec642805901aa 0x6417e8b9d0d3a 0x118c08c811701b2 0x18143cf8963031a) (w 0xec40e8b3710da 0x217c015886310ae 0x29423487e70062 0x21a46b2803f0bf6)))) (q (q (q (w 0xae6b2803f06da 0x21a46b2836d1a79 0xac1b288668077 0xc6018885e807f) (w 0x148a052c4690935 0x2de270845b111a 0x61e4348191007d 0x116c23d85690a3d)) (q (w 0xec01588671aca 0x200c2aa8230831b 0xac43389970323 0xc42fe87a10d36) (w 0x200a118c7e710d2 0x8c411c89e714a6 0x1e7c4b18d650fce 0x207443480310bfa))) (q (q (w 0x20746b28113030e 0x6a43e44231830e 0x147c4018b6709f6 0x3594118845b1782) (w 0x258c01588670076 0x21a401885fd0f3e 0x632118c187103a 0x44c09c838718ce)) (q (w 0x69c0d487e71496 0x103c4cb880309f6 0x207411880b70472 0x219c01d8d65030e) (w 0x17f43cf89630056 0x8e205bc8690062 0x207440189e7132e 0x219c6b281a1034e))))) (q (q (q (q (w 0x13ec0c3c0310056 0x359405b84690fce 0xc42fe879f12c6 0x155409340b790d2) (w 0x1e8434d89e7031b 0x61c25b881d0bfa 0xfc05b80a50fce 0x21a46b2803b0062)) (q (w 0x8e44cb818c8463 0x2943f381870462 0x17f43d0869b016e 0x219c4348d65007e) (w 0xfe018803b0056 0x1a0205bc11f0321 0x219c41a8c770572 0x2dc0af811f0056))) (q (q (w 0x1e8434d84b7103a 0x2de43480310c06 0x1f9a0c3c5951aed 0xc401d80a5016e) (w 0x219c01f818710da 0x21a205bcd650056 0x1f246918031177a 0x359401f803b15de)) (q (w 0x164460c403b8062 0x1e544d7803b0aee 0xac433803f0bfa 0x6da01dc0b710d2) (w 0xac433803f030e 0x207401888691aca 0xd440e402b8076 0xac27284e710da)))) (q (q (q (w 0xfc01888691aca 0x16542728d768057 0xee015885a8063 0x24943108b3d16f1) (w 0x1e5c3ca82bb120e 0x18242fe8ad71596 0x143c241850a807f 0x61e2fc86cc816f)) (q (w 0x235a0c6c3771815 0x135405b419184f2 0x8c610e8524836f 0xbf627d81a7007d) (w 0xabc159828518a5 0xbf42548c6d17ca 0xcc625b8c1c864b 0x17f43cf896305f9))) (q (q (w 0x1334269823885fb 0x22641fe8a268473 0x186c5a0433584de 0x283412d89d4869b) (w 0x1faa12dc6150ca6 0xdbe42d88070202 0x11a4625836d0b0d 0xf86089813e8737)) (q (w 0x2f32226c4350235 0xdfe60b845f06fe 0x4a2227c4110cad 0x36439e44519536) (w 0x1156083884a88a7 0x115e07e810508a5 0x25c222fc0330fd9 0x202223dca7701e6)))))))) (q (q (q (q (q (q (q (w 0x1eea24dc8af14ee 0x344c43444ef884e 0x148e68688688a3f 0xe2a292c4290d91) (w 0xd2c1a484530a7e 0x161e15d8b0c8a8b 0x266c0fe836b008d 0x3582023c9770a7e)) (q (w 0xadc199456f8ade 0x2e9469888448b2b 0x2400983090e3a 0x41c42581c1001e) (w 0x2de2083c221192a 0x6520e0c8eb048e 0x133c12945bb82a6 0x178e102872484a7))) (q (q (w 0xbb2313c46b1789 0x119438042ed8636 0xf6627283d88c63 0x2eea1f4c4eb07d1) (w 0xb7c23d46a18bf6 0x161e2a3858688f7 0x9121c0c5490701 0x1154264424584fe)) (q (w 0x144e49f85128993 0x114202ac1bd00a9 0x30540a541bd823e 0x11460738c128297) (w 0x120203fc19b00fd 0x2c5c1154345868a 0x2ec12780ac8457 0x3b4435424f8182)))) (q (q (q (w 0x186c4e044818ff6 0x2b0423f89728d93 0x1c0649c8b488d9b 0x1c6e0aa81510af1) (w 0x2acc26b88650d41 0x7c2392c5d308ca 0xf3c1c04737964e 0x13dc2c182470b4a)) (q (w 0x26122d2cad716f2 0x40c54642bd857a 0x113e045844e8e7b 0x1d5e2048415028d) (w 0x9b41fe808902ed 0x135460d4177863e 0x3ac09447758bf2 0x8444e406180c2))) (q (q (w 0xd8435687108f77 0x1b9c536869913de 0x21bc55946ad8dc2 0xf345bc47c989ae) (w 0x138c4874839879e 0xabc0c182969097 0xf64287487d84fe 0x142c1da850e91a7)) (q (w 0x23f62cd8a0891af 0x2a4a38dc71b02e9 0xeec597490f80e2 0x2b7c0b44911870a) (w 0x554247848a9277 0x252e2348af08917 0x238a13bc08904ed 0x23fc477496f8042))))) (q (q (q (q (w 0x1d7e1ab875e92e3 0x25624c2c1c70fc9 0xf0c05e436386c6 0x273406e897492b3) (w 0x25d62eb89d881bb 0x315a4cdc5db1925 0x2e824d6c11508d2 0x32f438f49b38352)) (q (w 0x11a415b8cf9135a 0x26ee44f896f115e 0xaba389c5150e25 0x27062e8842918da) (w 0x26e24ebcb2b1a0d 0x52429249b9882e 0x15942c285831602 0x18945bc830f0756))) (q (q (w 0x2dc252823913ee 0x241c42b88630c12 0xd943ca89250f2e 0x21ac2328ab3103a) (w 0x105c29f88610056 0xcb456640b78a46 0x52648388f70aca 0x13fa0e0c4af0381)) (q (w 0x21aa11cc3f90346 0x77c0da49d98076 0x16bc1e785b483bf 0x2c0437682650d16) (w 0x71c30680e705c6 0x26f436b8629036a 0x241c536878515d6 0x218c30287970f3a)))) (q (q (q (w 0x2764434855910ae 0x292c56a468b8fce 0x180c1fc87970cd6 0x21b41b6846918ba) (w 0x21842ac833f10b6 0x33a442e89d910d2 0x21a44e183ed0d16 0xdb423483868ddb)) (q (w 0x288442d8a4b06a2 0x16d2506c3ed07f2 0x21a42ac87830dda 0x128c30146ed93b2) (w 0x147c0db886d0f07 0x21a4291868b13b2 0x28340ef84fe836f 0x18143a78797120e))) (q (q (w 0x218c29181b710be 0x276443488610ab2 0x1bb413482650d16 0x156435485ae836f) (w 0x182c30683e483bf 0x241c38988570dae 0x77c2ac8be1038e 0x1e544d7879d0f0a)) (q (w 0x21a4301879711ee 0x2c6a0dbc9d9036e 0xd820efc55915d6 0xe5c21143e5833e) (w 0x16e02d86608847 0x188228fc63906c9 0x1a8a345c4f7075e 0x20fa376c2790836)))))) (q (q (q (q (q (w 0x1a042e0832f1432 0x2f943228577094a 0x120c24f815f18be 0x88c2ab8863106a) (w 0x182431282d30c42 0x1f9c0898797120e 0x24944358905103a 0x147c43686010f2a)) (q (w 0x1de224fc86910be 0x1914252888d01f2 0x218c0af890f18be 0x288a07cc4690226) (w 0x7742c185310b9a 0x2941ae836d10c2 0x215c58c8be50c8a 0x2182298c60910d2))) (q (q (w 0x18fc1ae836d19c6 0xffa052c869014a 0x13ec27b81a91072 0x1a2438c80a50d16) (w 0x200c53785310626 0x26bc431885b01f2 0x1884111879f12c6 0x1e5c48386090c4a)) (q (w 0x1e544928905103a 0x1f9c24f88690c02 0x217c28f886d0b46 0x215c19240a590d6) (w 0xbf4259886910c6 0xaba07cc86910c6 0x288c0d385d118be 0x2574434886302da)))) (q (q (q (w 0x3e41118609120e 0x1e7c4b187a10dd2 0x182431286210446 0x21a43008797120e) (w 0x21b401d886b014a 0xee291885f0a3e 0xd1a052c5d10561 0x219a00ec01d0046)) (q (w 0xee01d80f9836e 0x2e5a0b9c15102e5 0x2ffc29141b79aa6 0x135c29142fd8076) (w 0xbf425288ed103a 0x21ac2ff8795124a 0x21a401d885b0056 0x32cc4fb42fd86ca))) (q (q (w 0x2dc5f289070aee 0x207430083150f2e 0x33a442e84651566 0x21a401d802b10d6) (w 0x216c17e848306ca 0xee1d0834c8057 0x3e205bc4651275 0xf8c48e402b8056)) (q (w 0x204c07387f681f3 0x208c660898a85fb 0xb6c1e78c6c864b 0x249461988f50c82) (w 0xeb43d087950ce6 0x10fc2e484290c02 0x13dc4d280f313f6 0xadc12f434d92c6))))) (q (q (q (q (w 0x54c4c643659082 0xf6c05443e382e2 0x2fc05c83b9083e 0x242054c09b00ce) (w 0x9bc44580bf0772 0x223c41f40918406 0x17d417c88510173 0x17d405c43db856e)) (q (w 0xbe419e80b985f2 0xf6e42083da87ff 0x76437486bb0e6d 0x2abc5178770883f) (w 0x127e26c8ab08907 0x35c228fc2b711e5 0x1af2291c2531332 0x14b42d88705075a))) (q (q (w 0x195419c857704c2 0xaba296c871114e 0x17545be45318612 0x10a42988d5b0a5a) (w 0x10fc21c85d10b9a 0x1ba44ae89af0f0a 0x1e843cb87950f3a 0x229440480e70c06)) (q (w 0x16743be84970d96 0x21041e48ccf09b2 0x1f2c2ea8d4c8a5b 0x123426785270076) (w 0x208c0cf8c848c8b 0x191445285f71542 0x1f3c015827f01da 0x133c2468471129a)))) (q (q (q (w 0x11ac3f6852d0ee2 0x11c630a88ab0a46 0x253442082bf06f9 0x19165fa88a48a5b) (w 0x2534110802b0a5a 0xe5c249856f19a2 0x11c6451884108e2 0xaa296c0f31865)) (q (w 0xb7c619451f8a3e 0x34b445246bd81e6 0x9e452e8d448d97 0xfec015470584c2) (w 0x1c665f8860287f7 0x1fb239bc0f31011 0x125c521889112e6 0x1e8433987270e6e))) (q (q (w 0x1cde13f81cb0c06 0x28146b881fd0d95 0x18cc18186170ad2 0xc2417c884112fe) (w 0x10e42e88ba88607 0x99c07388a5146e 0x2edc6b888090792 0xc0c24684970926)) (q (w 0x224417c88a70672 0x35c2181c3db0fda 0x22942468493008e 0xc0c41f87051a56) (w 0x1ba435d895d082e 0x180c3d087971122 0xac1ed87ed1082 0x105c29f8700808f))))))) (q (q (q (q (q (q (w 0x123424987708607 0x1c0617c802a8d97 0x136626784d90ee1 0x1de617a82730671) (w 0x1f9e2fb861b0ca5 0x1844142830d0589 0xdb423281b6858b 0x261c47c41b78bf6)) (q (w 0x9cc13685ba8c23 0x15644ff48039132 0x20d608a818c903b 0x2f4a428c28717ed) (w 0x434229485780d6 0x18244f5410d90ae 0x21764b788ae90b7 0x2942295c52b14c1))) (q (q (w 0x204242fca471786 0x35b42858511099a 0x204626f803a899b 0x9fc393875f10a5) (w 0x198e07686628ebf 0x111400f8d3b0a31 0x247c16e8d510562 0x1ba4213827f1866)) (q (w 0x23fc39686730d36 0x7e07689210e46 0x17762ee85d7185d 0x31ea429c6dd0c41) (w 0x48a430c53712aa 0x3b46014863833e 0x174452b486784fe 0x1d06257874090d3)))) (q (q (q (w 0x114a435c0031145 0x1344245486d9862 0x78441d82488917 0x78618982410b0a) (w 0x140c6b68ae114a1 0x1834564458588ca 0x2942447c2d7111b 0x66464248f989be)) (q (w 0x24ee01088aa923b 0x8fc69f495588ca 0xabc15e89fb130f 0x9fc22c84250562) (w 0xabc15e89869333 0xa3c1be49878562 0x9fc1578309023e 0x237430087a10dd2))) (q (q (w 0x18043d086731a2a 0x1474314437d91ba 0x1e5c604890706aa 0x237c56486010b92) (w 0x32fc32c435591ba 0x38407a8d5493b3 0x1e84374827f0bc2 0xb5c44088cd0c02)) (q (w 0x237446f835505ba 0x6d428e843e86ab 0x354506c98913ff 0x283e300879712ba) (w 0x18043cb895d1419 0xdb42b38452941b 0x23122b3c4691896 0xee404785671892))))) (q (q (q (q (w 0xbfc24c8179077e 0xee606a80f31026 0x126460685570f1d 0x12944c5882c8f1f) (w 0xdb44b289990226 0x109423488cd0bf6 0x8fc68f498b93f6 0x231413f891f0562)) (q (w 0x10ac4c5c0231316 0x204c16a89fb087e 0x2624619821d0f1e 0xa3c44088cd0772) (w 0x1fdc01988ab0c3e 0x25743d086730dd2 0x1e7c4b1879711ee 0x17e440843b98c02))) (q (q (w 0x87416a898a8f1f 0x2624619843f0856 0x220446680f313f6 0x1ba401988ab0c3e) (w 0x1e5c4ae87a10ce6 0x262e300879f12c6 0x266613f88cd130d 0x243c09c806b08a5)) (q (w 0x44c532891e944f 0x5445b98a50945f 0xc2418a882d13ce 0x289c62588c51a52) (w 0x26646194a3388d2 0x28bc51980d51312 0x1ba401988ab0c3e 0x204c30087a10ce6)))) (q (q (q (w 0x23e24c5c7f71316 0x247c18486711ab6 0xee44c588e10bf2 0x22ac30087a10dd2) (w 0x226c46e83550066 0x2044528435586fa 0x22e415a85f9081a 0x129418a8bde8773)) (q (w 0x1254287882d1026 0x23e6266840d0f92 0x204c07982df0fd1 0x133447c8a51091e) (w 0x23e646f836908d6 0x182435e82df1389 0xee447c88e09317 0x22e4077836d06d2))) (q (q (w 0x2a5c47043b99276 0x22ac1508bb3105a 0x1fdc235827f0042 0x26666148a2e91f3) (w 0x266422d84a5186d 0x20b446f846b11c2 0x103442f49998542 0x22ac0778999056a)) (q (w 0xee447c846b0042 0xdf41aa88b90fee 0x114a1aac89b11ba 0x8a61148cbd135a) (w 0xac15b846b1276 0xee601088dc86fb 0xbf45a7891d1059 0x1fdc24784851026)))))) (q (q (q (q (q (w 0x7742cf485f8516 0x23844628117105a 0x29441eb884708c2 0x10d422a885f02d2) (w 0xc543e344cd899a 0x204c2cfc8e10332 0x1444287849509aa 0x1612423c40d0fee)) (q (w 0x1e642cf42f985f2 0x133422b80cd1026 0x3363fb8435108e 0x17440f08bb71755) (w 0x1ba44ae89250872 0x1e543ce822305b2 0x6d453e87a10f2e 0x204c17e88e10c02))) (q (q (w 0x45c5a888c50f32 0x10d4066882d19ae 0x1fdc44088cd0186 0x2eaa066c2f911be) (w 0x10ac10488c503c2 0x249421c85d1084a 0x88c16c86e912ba 0x1e843cb87950f3a)) (q (w 0x233430081b514fa 0x1fdc22980191102 0x12820f0c81305fa 0x254c3e487251022) (w 0x11540f088e10bf2 0x35b452841e191be 0xa41c342099576 0x1004154834105b3)))) (q (q (q (w 0x5a4528893715b2 0x29c20b4c45308aa 0x115c56f8169091e 0xbe426b81e105ee) (w 0x34944624169819a 0x118400585d315ca 0x5a4416811b108e 0xee445580cd08a6)) (q (w 0x226c1aa837d0056 0x211c10440cd91ba 0x10943ba88e08237 0xbf43e38a57062a) (w 0x46c3fb88130332 0x24ec1be8c31105a 0x237444d8355019a 0x33644d88dd12aa))) (q (q (w 0x8a208dc93b11b9 0x1fda0b4c2b708d2 0xac08d81690216 0x33445c889b06aa) (w 0x1a6c0d38b6c819b 0x116a085c6010f42 0x275c5de411b85d6 0xf9c0c741e18d8e)) (q (w 0xdb4590418f8326 0x134c1f542098a7e 0x270c4fb422986d2 0xbe601087ec85d7) (w 0x180407380631659 0x144217ec8090f9e 0x22c21a0c50f08fe 0x8440443558042))))) (q (q (q (q (w 0xee629f8c4086fb 0x1a2c2d2817d0a49 0x12dc56b88c309f6 0x258c3ca89250c12) (w 0x241c4fb82230f3e 0x25e21f3c5fd0f2e 0x15c01543eb8c46 0x2b3410f829a80af)) (q (w 0x26ec3fd429b85ba 0x13360e9873c88ff 0x228a269c0331149 0x133c3f345858066) (w 0x169650584488b3f 0x188e13586b70a9d 0x202235bc4150a21 0x17240df47258066))) (q (q (w 0x5740b841bf90a6 0x1254247800a82bb 0xcc00f896e8eeb 0xac46878296803f) (w 0x9fc37386db123e 0xfae2f983ea8f33 0xaca2f9c11508a5 0x1f1e5f782af10a2)) (q (w 0x2da23e4c599180d 0xb7447845f38be6 0xa5614a881197de 0x17ce2f9810f16d1) (w 0x27aa423c1131341 0x214e25b8315033a 0x59642481650f35 0x204242fc2e5067d)))) (q (q (q (w 0x22da408c0e101ea 0x248c5cc488186d6 0x65245bc559120e 0x1bc2193c0a1064e) (w 0x1bc619381710112 0x28c2432c8651641 0x442bc48c381ce 0x1254637848f0af3)) (q (w 0x15e600a8578891f 0x23161a98a130dad 0x237e2cc84e513a9 0x28b23ecccc50fb1) (w 0x23c615787c70ac2 0x49a47cc6f505c5 0x248e5f78b9f119e 0x15e249dcc211045))) (q (q (w 0x6fa4a9c4910932 0x25562ac81bf8396 0xac236ec6dd067d 0x9fc3748673052a) (w 0x323c4748cfe852b 0x1354469858891d3 0x1ade24a86b68b13 0xaa469c5f90075)) (q (w 0x39c654499985ee 0x187444c49a1884e 0xa2418d8ad28c3b 0x44c09d49c385ee) (w 0x21fc02d8710938b 0x13fc5958b65096a 0x5b438781a109f6 0x1e8434d81a10256))))))))) (q (q (q (q (q (q (q (q (w 0x258c3cb890712ba 0x247a02dc6010f3e 0x20fc5c7416d98d2 0x13ae2758a9e90ff) (w 0xce419d82f70571 0xbde1f38aca8573 0x25e21f3c369108d 0xc5c0be88390a4a)) (q (w 0x13ec27b868b0446 0x18244fb88eb1592 0x1e7c4b18797120e 0x18043ca8925061e) (w 0x30fc19b417d896e 0x16ac379430f8676 0x149662f82e311d6 0x313a12bc83904ad))) (q (q (w 0x174c43249d786d2 0x165c12686509417 0x158e2748562849b 0xaa080c1010055) (w 0xadc015428b8516 0x299c0c58176856f 0xad20bbc26d04e6 0x904124418b87b2)) (q (w 0x926180802a8483 0xaa0e9c1d30055 0xa8c015430191f6 0xa9e153802a8547) (w 0xaa152c2a50055 0xaa401542f585ea 0xf66496802a8553 0xaa084c28f0211)))) (q (q (q (w 0x3f40154105820a 0x3ee07d802a81fb 0xaa081c1030055 0xa2401545f58bea) (w 0xc16182802a8513 0xaa328c98f0055 0x2c2401542ef85de 0x9e013802a91f7)) (q (w 0xaa390c7210055 0x2b74015479b8f36 0x263e5a8802a925b 0xaa155c2ab0055) (w 0x25340154a139512 0x28be527802a929b 0xaa001c0030055 0xb3c01547b58f6a))) (q (q (w 0x97e12f802a859f 0xaa479c8f30055 0x276c0154935926a 0x25fe4bf802a93b7) (w 0xaa519cc3d0055 0x32f401545a78b4e 0x291e1478ca29473 0xaa525ccf90055)) (q (w 0x26401540b18162 0xd9e14783668133 0x56a48cc9190055 0xa3c2aa415b851e) (w 0x154614785508aab 0xaa527cbcb0055 0x22240154a519586 0xbc6178802a9113))))) (q (q (q (q (w 0xaa441c8830055 0x2a3401542e985d2 0x16562ca802a94a7 0xaa147c28f0901) (w 0x26ec015445788ae 0x25d64ba802a8903 0xaa4cdc99b0055 0x5a4015473d8e7a)) (q (w 0x11fe23f802a82d3 0xaa1ffc3ff0055 0xd9401543db87b6 0x1de63bc802a86cb) (w 0xaa266c4cd0055 0x59401540b98172 0x22de45b802a82cb 0xaa4ddc9e30055))) (q (q (w 0x21ac01546f18de2 0xae4e1802a90d7 0x7461ab89a303a1 0x23924d1cc851159) (w 0x268a4e1c8ad0d0a 0x268e411819901ce 0x35407982b70555 0x257449288f50872)) (q (w 0x21042fe87970f2a 0x143c252849706fa 0x2f1441183150802 0x124c29183550d96) (w 0x148c4d182f88a47 0x125c1be86cb178a 0x69417e45239122 0x18451b42fd8f9e)))) (q (q (q (w 0x117c07389a3841a 0x1a6c45384f312ae 0x18043cb895d0f42 0x1b2c1e4849706fa) (w 0x136c49d445f8a46 0x333c20083550a1a 0x8ac1ce81ce8a47 0x23d43cb88f712ba)) (q (w 0x249432385810afe 0x22a423a83150f2a 0x120c2528d711046 0x1fb4235850b155e) (w 0x229c39b88ab1a66 0x148c3ca892510e2 0x18043d086e908be 0xd5439b8470839f))) (q (q (w 0x14d20e7c4f3039e 0x12943208577058e 0x2abc2068a050a1a 0x176431985731106) (w 0x25fc30385df0e02 0x136c200850c858f 0x15bc11983291ae2 0x2c5445282c70406)) (q (w 0x18641aa80471156 0x25fc4a686330c2e 0x26bc42081cf0e02 0x117c3008795124a) (w 0x6141f540479122 0x18242ac8cfb15d6 0x1e544928797120e 0x616536879d0f0a)))))) (q (q (q (q (q (w 0x190c47583d5098d 0x2b0444841cf8c12 0x1c441f287ed0467 0x1e8434d8871114e) (w 0x6443e783d5094a 0x22ac30486430aee 0x1e5c48389f70aae 0x11c42e88eb097a)) (q (w 0xb1e3008795124a 0xb1c1cecaa31445 0x1e5c30487a10dd2 0xb1e023885d0c02) (w 0x73c23b80eb0f8d 0x1a0415b87ed073a 0x229c27982c71046 0x1e8437488711082))) (q (q (w 0x27dc11182d312ba 0x22ac3cb89070c4a 0x18043ca892511d6 0x73e023885d0c12) (w 0x73c4f488110bc1 0x18943d086e9114e 0x241c023885d0c12 0x5d20e7c6010f2e)) (q (w 0x104c24a8ab9026a 0x8cc26d84d10ee2 0x9fc0f6849b02a6 0xce441f8823066e) (w 0xbf43f641359082 0x4d462f82b702be 0xc5419b833904f2 0x229c45581cf0612)))) (q (q (q (w 0x18944fb822305a6 0x241c023885d0c12 0x199a09ac6010f2e 0x2d5c106842b00c2) (w 0xcfc09a41cf81ce 0x1e5c483804710ba 0xc0c44841358c02 0x217442085591156)) (q (w 0x229409a8355008e 0x1e8437482b303ba 0x30b431042338c02 0x241c023885d0466) (w 0x350a119c6010f2e 0x158436242c7911a 0x163c3f688ab0e12 0x3544528d1d1232))) (q (q (w 0x10e40ed81dd047e 0x181c2e4860d0562 0x229c31286290b96 0x11c42e88711082) (w 0x241c4ae87a10dd2 0x4d41aa86010f2e 0xac217ec2330612 0x3d40708537058e)) (q (w 0x229c17e827f1866 0x1ba4023885d10e2 0xb1e30087a10ce6 0x26240e483450871) (w 0x1e8437482dd1022 0xbf6300879712ba 0xd56111821d1379 0xd5458081cf0d89))))) (q (q (q (q (w 0x8fc17e82b70fda 0x11c42e8871114e 0x1e5c4ae87a10d36 0xb4c19b82bb0c02) (w 0x11e1198309058e 0x17c10e865b13e9 0x1845ab81f503e2 0x9fc14382b70fda)) (q (w 0x98402382b10ba2 0xb4c15d83370672 0x1a6c3748871058e 0x1e5c4ae87a10d76) (w 0x11e11983090c02 0x72607a81c91311 0x1f1a0e7c0e71239 0xcc411421d842a))) (q (q (w 0x8fe23285888467 0x2882163c4010b41 0x241c575897906a6 0x119404642fd8ab2) (w 0xd564c7886c811b 0xe7607982df0ce9 0x2fa416385d311a5 0x14421eac4d50a1e)) (q (w 0x11945bf8abb1986 0x941fd43e59ada 0xdb46218566804b 0x238c15f863287d7) (w 0x13a44fe445f909e 0x35d40f2865888e3 0x11642f4845b0b32 0xbba0f2c36d0bf6)))) (q (q (q (w 0x34b2177c6f1064e 0xc545f243279202 0x119420b8ab288b3 0x186c26f864e88eb) (w 0xcc4b744778bf2 0x17542f282a68907 0xfde0d483f6854f 0x5921bec37d1029)) (q (w 0x5740bc449b856e 0x32e0a280ca82bb 0xe5c1d084a11955 0x135443782b4828b) (w 0x118c0898bbe8743 0x45409c42cd859a 0x2702263c06b08d2 0x134621c843f0762))) (q (q (w 0xc3e1878a830d01 0xc1618281010549 0x294a291c9b11149 0x22b218ec31d0a66) (w 0xc741848d030c02 0x14ce07985e0863b 0x2d7229ac809115a 0x1e843cb86e912ba)) (q (w 0xc2418e80d50bfa 0xbec29a431d915a 0x41c190831d07f6 0x1c6217dc8ad1082) (w 0x22b218ec243048e 0x24e4322453599a6 0x22b417d88410676 0xafc62388a48acf))))))) (q (q (q (q (q (q (w 0x22bc3d086e9066e 0x159c45585350bfe 0x22b445882fb1082 0x25d41538a8e8a6b) (w 0x1c044e388ae8acf 0x17fc3cb890705a6 0x210429a88f31156 0xbec19b88ad1162)) (q (w 0xb4c55e42fb9162 0x229449c83390bfe 0x30ac13f884117ea 0x22b4420851f04fe) (w 0x258c3a245359156 0xa2b7c6050f3e 0x20222b9c53104fe 0x15cc2b781a70572))) (q (q (w 0x1fb430287a10dd2 0x1640cc8b3a8adf 0x1f3c15c80c11012 0x136441183c51a6e) (w 0x1a6c2e0865509ba 0x228c3f686050f42 0x336429042b98ade 0x14c410a85cf0f8e)) (q (w 0x23dc15c8309020e 0x18143d087970dd2 0xae62e08557114e 0x1f3c0d58a8709f9) (w 0x224425283ed0836 0x228c20984d8878b 0x21aa1e2c655078a 0x1f3c374841d123e)))) (q (q (q (w 0x2dec3028d370f42 0xf1418483231046 0x2dd438243c58fda 0x13664208939114a) (w 0x1fb426c83c50571 0x163c67b88a48573 0x14d445582b90aee 0x77464542b9915a)) (q (w 0x2844ac43c583ae 0x961fd802504de 0x25aa137cc9f0a1d 0x136649288ff095e) (w 0xaa2216c42d13a1 0x32220e9c24903a6 0xb1c28344fd833a 0x143e58d85ac8a0f))) (q (q (w 0x25e2290c4250875 0x45409b43a38746 0x16a4183453180ce 0x103c02a4535879a) (w 0x2e9427285ed1482 0x11a40f78bb310f6 0xaa0f7c53f06da 0x3d40e8402b8c32)) (q (w 0x8c6111823083a3 0x119426a82530a0d 0x103e249899484a7 0x8fc24985990af1) (w 0x261a11fc2530e56 0x1f2c3d081990dd2 0x9fc3018989190a 0x35b4557874a84a7))))) (q (q (q (q (w 0x2c8a283c4650a06 0x541d480110016 0x17e426a8031136e 0x119428184170a0e) (w 0xea411f85068753 0x22c211fc4650a06 0xcc02343a98066 0x8fc2b7cd670a0f)) (q (w 0x140c6b68ac4847f 0x15ce2b780ef08ca 0x25a22c4c465155d 0xe1a281c4650a06) (w 0x92c1ad800d00ea 0x140c200836906f2 0x1c4c1400d88ca 0x10042308ab3001a))) (q (q (w 0x8fc31c85890a06 0x1e2328573023e 0x1e0038d670a0e 0x1faa006c0ef0add) (w 0x1c44e4075800e 0x92e0f6830e847f 0x3411f8d3300e9 0xde60738d5e80eb)) (q (w 0x1e8434d8a010251 0x118654d86030fd6 0x225c3f58a011345 0x1e843cb869b12ba) (w 0x8fc003800d0c06 0x12340a383c9092e 0x6f224bc0070926 0x1fac230888901aa)))) (q (q (q (w 0x6f630187a10d36 0x296428683091695 0x1e5449281bd0eae 0x181c38085f50c06) (w 0x228441e897f0c2e 0x1c11f8497129a 0x6da003c00d00ea 0x2bb4690400d8a7e)) (q (w 0x242203ac7f70f82 0xfe455641b78352 0x3cc16987e8837b 0x356a11fc2ff1012) (w 0x91426985f71a16 0x1aec37485a312a6 0x18143ca89af0f42 0x3cc40480f50572))) (q (q (w 0x3cc4048ca50bc2 0x168c11f85e101aa 0x15dc4a0423f8572 0x18e417d42458b82) (w 0x12cc36842fb856e 0x1a7441d880488c3 0x149442881a914f6 0x11844e087730f16)) (q (w 0x145c28e83650f9e 0x2b2c4fb88230446 0x229c5f7860905ee 0x241c47b87a10dd2) (w 0x1e7c4b18795124a 0x1e5c4dd835714da 0xbde15b88ad0bfa 0xbdc17dc2fb1161)))))) (q (q (q (q (q (w 0x258c31c832485ef 0xbec45685fd0f3e 0x125e18a822a864b 0xc944048a510386) (w 0x1e5c47b8bef1046 0xbec2fe8795124a 0xf6c45588ad056e 0x1f3a192c2f7115e)) (q (w 0x258c27b83f906ca 0x22ac45685fd0f3e 0xc9417b88af07b6 0xc941b28cc0864b) (w 0x26ca281c2fb0c72 0x22ac28187cf07f2 0x22b417b88af07b6 0x157417382c48a07))) (q (q (w 0x1f3c13589dd0e8e 0xd4c2d583650de6 0x107c0b88a130286 0x294413e822d0386) (w 0x140c40481010602 0xc9425484b31982 0x17d438083db1156 0x1e743c282f7115e)) (q (w 0x2fbc2fe87a10f2e 0xbec31c82b7114e 0x4d4451422d915a 0x4d645682fb045a) (w 0x8b608182b70281 0x22fa162cacb1175 0xfec24082c51aba 0xa9c169870105ea)))) (q (q (q (w 0x8b4014802712ea 0x255c0818009056e 0x13543da8652845b 0xb9e56588a0858b) (w 0xb1401382d3113a 0x240148975054e 0x119c52581410902 0x24081822d0556)) (q (w 0x1d0a116c135056e 0x147c0838b850002 0x23ec443811f09aa 0x119c15b8a3908a6) (w 0x11d4252820e858b 0xb1439d871d1582 0x28e42408453110e 0x83e15b80ef08ce))) (q (q (w 0xa962fa87010549 0x1dbc07d89db1465 0xadc09a822d041e 0x147c04c88b8858b) (w 0xb141698acb117e 0xa2c15284811086 0x83c15b876f01f6 0xea162c135045a)) (q (w 0xee2fc81870fce 0x8b410782c51175 0xd6c4eb420f826a 0x25341e0896c845b) (w 0xedc1c342c58e02 0x17d416242f7877a 0x17c40e182a2858b 0x4cc0c681f70bb6))))) (q (q (q (q (w 0x224a0c6c11500b2 0x4d410782b7135a 0x18243dc88ec8547 0xc0616988211142) (w 0xc9615b89ad1139 0x2dd46a2818d1195 0xc24130805915ae 0x13541808337067a)) (q (w 0x4fc66a84a509ae 0x26b42408a7f022a 0xc9415b80ef08ce 0x4fe09a820f0546) (w 0xadc01382d305cd 0x98465a8aca831b 0x262107c2b71142 0x19c03680d901f6))) (q (q (w 0x20f428f8af9019a 0x211204cc20f056e 0x147c0f7820f8002 0x7be04c811f02d2) (w 0xadc4828a390e75 0xa8e2ff8795124a 0xadc1518a39103d 0x11844e042a388d2)) (q (w 0x5c59c843907ee 0x40439d87150f0e 0xa8c4e28a3901aa 0x11a4035807303de) (w 0xadc5f7809900e2 0x25743d086e9026a 0x1e7c4b18797120e 0x1d0a04cc13f0bfe)))) (q (q (q (w 0x5a451c834f012a 0x1c40358469056e 0x350c00d89ce812b 0x1894314860d043e) (w 0x3ec52982d3164a 0x1aec30f8bef0186 0x17fc3cb89070f42 0xebc1d141ef8386)) (q (w 0x2e84306821f079a 0x1f143128629177a 0x1b41698999164a 0x187c15b8bef004e) (w 0x87e2ff8797120e 0x87c0f7c1ef0e39 0x7646a281d7012a 0x17fc3d086bb03ea))) (q (q (w 0x266a10fc059068e 0x17ec66a84630266 0x45427d8895094a 0x266452942a38092) (w 0x1f1415143018202 0x258c15b821f00ce 0x7d40eb80950f3e 0x17fc3d086bb1a8a)) (q (w 0x1641a381c30602 0x13a43438cba843f 0xfec136818d0a3e 0x9c153897505ea) (w 0x44c15b80090206 0xb4c27482e6831b 0xa9c4cd8a5308c6 0xe02151c113056e)))))))) (q (q (q (q (q (q (w 0x20e401f8a4505c2 0x13dc5bc88a91596 0x116c23884a51142 0x1245d182a30266) (w 0x1e5c483861f00ee 0x1e7c4b18795124a 0xfe0c681130bfe 0x63401f806703dd)) (q (w 0x75c0ec8095043e 0xd1c0fa8d450386 0x17fc3d086bb0132 0xfe02c813f026a) (w 0x332024c2f50999 0x1de2ff8797116e 0x25609a84691495 0xd240ce8d39070d))) (q (q (w 0x2544df80170696 0x11a4328811f041e 0x454087813f007e 0xee42294017826a) (w 0xe6c49640958a8a 0x2661b685fb163a 0x40c04c853f00ed 0x43c08a8017012a)) (q (w 0x4d401f8469056e 0x11a41b6811a802f 0x83c4be811a812b 0x1f1408180fb012a) (w 0xf8400b89cb027a 0xadc08f84690ca2 0x5e01f813f026a 0x6743a688391381)))) (q (q (q (w 0x249421c8bef06de 0xebc11186e912ba 0x1e843cb87950a8e 0x13dc27d85fd036a) (w 0x1d3c06a89cf094a 0x4fc00b8135023e 0x2fbc12b89c0812b 0x1e5449287a10dd2)) (q (w 0x2ad444a40998c02 0x17e4231835d06ee 0x173421281151142 0x4d404c871d0872) (w 0x1e544d785470e9e 0x1894111843f0762 0x241c4ae84390b92 0x4fc0da86010f2e))) (q (q (w 0x25407d810301aa 0x147c03b4095802e 0x20f4410817d1142 0xadc5f781370226) (w 0x18043cb89071746 0x29143ec40778c3e 0x5c04a80768237 0x5e09f8135007e)) (q (w 0x258c4108c891141 0x4fc3e286030f3e 0x201c4d987cc807f 0xadc01f830f0236) (w 0x4fc00b8481174e 0xfc08082aa807f 0x5c2408ba7056e 0x20b442988e0807f))))) (q (q (q (q (w 0xa2c15240779026 0x24204ac2b701f6 0x19c0548329013a 0x222c1094067800a) (w 0x12439e802f0123 0xccc0338453004e 0x4fc27982f11132 0xfc1ff80950e02)) (q (w 0xadc00b8481174e 0xbc048833280cf 0x114c44c80270092 0xc1452885310512) (w 0xfc1ff80670202 0x1c042fa8135056e 0x5c2408095174e 0xadc1ff8168805f))) (q (q (w 0x5c240802f174e 0xb143c6402f826a 0xbc2fc82cf0c2a 0x12042fa8701174e) (w 0x5e09a82b7002e 0x221a017c2b704bd 0xfe23489ad1472 0x5c44e899d1495)) (q (w 0xadc01f889c80cf 0x5e00b813500ce 0xb42017c84f005d 0x85c116403f8512) (w 0x213c28f4067890e 0x1ec449784ca8123 0x182c30687f507ea 0x28c44af89a5135e)))) (q (q (q (w 0x2562138921146a 0x20432b8019110d 0x1a0c0b3889d00f2 0xfb41fa8b1b09ea) (w 0xfc0a181590b6a 0xb4c2ca826116a6 0x234451886290c0e 0xc8c2538427110a)) (q (w 0x1cb435384b1105e 0x1ec449787290f0a 0x1d240de87db134a 0x156400b892112ba) (w 0x91c676838080f3 0x156411182bb07a6 0x27ac4a889610722 0x12bc30484271216))) (q (q (w 0x213c15b879a8103 0x5c0d48390813b 0x266440a88e505a6 0x1f6a054c70111c6) (w 0xbd413680a9013a 0xcc00b409d909e 0x4ec035846c8153 0xadc0888887026e)) (q (w 0x5a099c0170882 0x1246a741358042 0x12652981bb056e 0x6a46a880f10101) (w 0x4440618a4f102a 0x1f6c24080490266 0x239445d802f0152 0x5c5f7813511a2)))))) (q (q (q (q (q (w 0x6ec058402f856e 0x2ff4417404994a6 0x20621388bb102a 0x238445c860900ed) (w 0x110401089c280ef 0x2c602480170153 0x294c15b82250679 0x50423587ba81e3)) (q (w 0xadc01780f1004e 0x9e0588049002e 0x2052017c9d31049 0x126304882f10a6) (w 0xbe00b802f117d 0x13c2058c02111c9 0x474009851f028a 0x266438080170882))) (q (q (w 0x3c63668ac108d6 0x3c41748c950221 0x292c00b8441056e 0x8942b340f188d6) (w 0x24ac47283210676 0xb4c00b8021105e 0x50403987010902 0x3c422a83fb021a)) (q (w 0x29fc52580270276 0x5a078c46b056e 0x3c6078810d8f76 0x27845e483d312c1) (w 0x19542528a3f147a 0x98412883f90352 0x20412f89810fb6 0x8dc01088bb102a)))) (q (q (q (w 0x115406683fb0442 0x266416982b717de 0x1c04240842705ea 0x5c0108091002e) (w 0x1f42040c0f1004e 0x1f14412880b0336 0x47601088ba8123 0x1892099c0f1002e)) (q (w 0x253a09bc60905ca 0x27844848bc9095a 0x20643ef83f90352 0x2fbc2138133026e) (w 0x12044cc82d3002e 0xfec11b80810e02 0x4ce01385a308aa 0x4ee40c8bfd1065))) (q (q (w 0x330409d86091251 0x209209ec4270882 0xc2409e88bf1256 0x4cc12f879b027b) (w 0x5c15b85a308aa 0x1c04240899905a6 0x4ce04080f1004e 0x1dc13c813d0675)) (q (w 0x12044cc82d3056e 0x20407880270e02 0x97a03bc0170266 0xadc00b8077053a) (w 0x8404e88ba80ef 0x2040788027002e 0xbc1c8813a813b 0x26641698017084e))))) (q (q (q (w 0x24404087010902 0x26640788077013a 0x60c03f4027804e 0x1a9c2be857b0566) (w 0xbe3d98bdb0dd2 0x7c4635802319c9 0x1ae43b380cb087a 0x1b8437286e712ba)) (q (w 0x1b5c2e585c70562 0x7744688a6f125e 0xbc2d18bf3105e 0x2fcc0ee826b105e) (w 0x2fbc1be88d10fb6 0x4d406a8441056e 0xe42d18483084e 0x126c08180fb01b2))) (w 0x9c080811f0002 0x13cc08f893f002e 0xbe09a88e5026a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,10939588632),(1,53332085735449),(3,2072801),(5,119860593524869),(6,72846562322415717403254985),(8,119860593524871),(10,119860593524883),(11,10268360756),(13,162730942308357),(14,66525084385285),(15,53332152852505),(16,991319),(18,547232368480356972645986738228),(19,10268868660),(21,1139513520733528116),(22,8154397711225463095432),(23,8301723953189102608436),(24,1148557009375387855),(25,2072663),(26,69827109330975),(29,77077212341207865574654114),(30,207264854417446),(31,9224227824150619832372),(32,27986337860),(35,123709420413014),(36,5829873758661466062945),(38,9408979023553701060770),(42,574474001627545014367587459225),(43,76473782548131926531915828),(45,309521583959936518659500138521),(48,18790686725),(51,23204081789217560466206122767340953598154540900484),(58,111230030526327580238028824),(60,42372245883834833919718283628410806292),(65,77078097870500594793889958),(70,70126220946838673564442760),(73,571695147764778931615472001036682401054737),(74,170159960996664975830784769503611821727764),(75,72846304000439192561197192),(76,7139722655038762928277148637167660),(82,20804427814),(83,6862963503626974257287),(84,17046945879),(85,532371647400008772198817988742),(87,972878685790216327),(88,17046683735),(89,1035947774888738918),(91,557140121105158536195325837469),(92,9335137969974178758708),(98,684616420914790424),(99,1148550411634589855),(100,12987079846073605947455),(102,1966192),(103,846763051743076492),(104,1148539965200294043),(107,1085487370991116408),(108,80273342496881),(110,762603103169222970812085280774),(111,15089733905814147612676),(113,626470506219228777598032273553),(116,9039760383413524357277),(119,139103322169497),(124,126457260597391),(125,84122639949876),(126,86321663205428),(128,86321931657268),(129,84122639835188),(130,86321663090740),(131,140200551743609),(132,684629066775560245),(133,66526963277849),(134,13423026228),(136,716156463525953656),(141,1080973871396167761),(142,15033172055),(146,369312763308310536),(150,544953148775759880),(152,69824827269151),(154,10268647476),(155,572025878663061564),(162,1135030815652700316),(163,119860593524936),(164,1878070871991271469),(165,5132058769976568396451934513971388),(166,7646780415320598269475813268488230),(167,1148557007630352543),(173,711652307565264917),(174,56826376422338053885018252),(178,1148519070922055732),(182,106396909652401953891065887),(183,4686036006805436874800),(185,8117283551094550716556),(187,66498594784615867723522193),(194,1032555938708541834870754132021),(195,9408924967162288111778),(197,9408852906269715587225),(199,932349587141902486),(200,1085498367919530129),(214,423386199231971335),(215,1468216364241313798),(217,114852565035825549130694684),(218,68727597793300),(219,37782916796570231319535633),(220,693278461854797997441164771353),(222,1585329197751181329),(223,68726724927508),(224,14093884498192760496175),(228,8120606725),(231,66522534092825),(232,186937646686213),(233,73751042816591677388529716),(234,11544076420),(239,1010273924621928677555189719106),(240,479137679348293204735733350187209536569375),(242,77077544396112542662516937),(243,15436406918),(245,11678310551),(246,12416385077),(254,1085494517682479270),(255,1711563579859804237),(256,37480611392548597035008028),(259,1787965339506745350),(260,72846304000439192561197189),(262,153933305774087),(263,15436374040),(264,139100570279988),(265,102266259734690),(269,1711554783767044116),(270,1396210999354703876),(272,140200551743650),(275,1148536114828820639),(276,71939388270291888180371598),(277,7748761920290473453003365840879647),(279,56630687735833),(280,195717633646637),(281,139102583504926),(282,8744747586222053105818),(284,1585329197751197713),(285,1148522919883980959),(286,1612459097813557295),(287,9408979005953461108789),(288,1052342729202156314309305950246),(290,596758433233548793647452856382),(292,103915459944500),(293,9335137957878342811701),(294,77078245480487479987011759),(295,62871743390167550533894278),(297,37481164997530041767370772),(300,8560262142083442729029),(301,77078356160953570572337314),(302,131957436235919),(305,1783483730447704081),(307,1085494517682479280),(310,105014904504479),(311,9408852906269245800568),(312,1085468676138983581),(315,8892235962171398430856),(317,2213847997219260760072),(321,15237379929192672763923),(324,12550823988),(327,1134990677303009301),(328,1585336895406874703),(329,1657386792527863825),(330,130870832136712735525322756),(333,114859316629765052390809620),(335,4564094347064296982101504237215865),(336,1013428126947205273),(340,9002857882567748780084),(346,1148541614467711129),(347,12416393268),(348,140202094755926),(350,20804247611),(351,1148557008704086178),(352,132503903371409),(353,9335178535358992711837),(354,140204712763444),(355,1080987620258488521),(356,66498963570875804693971084),(358,40878710337945455283104811925793628313),(364,65289669010057028514914437),(372,1085468676138983476),(373,69827377963116),(374,1139513522008613011),(375,5172564143275981133106339327909940),(377,76473561187221734788710557),(378,12684992564),(379,8744729581171271843976),(380,117657945710616),(381,963854441353232436),(382,8458074323888633377028687889023020),(385,9408924972110761762978),(387,1657386791655301168),(398,66527902998575),(403,27716804670),(406,195719646912557),(408,1585336894332592153),(410,66497450955877259135819916),(415,208915733127281),(416,123709756735696),(417,262474421489161483201370275844),(418,11437458752894048501764),(419,66523675000840),(421,896305396087570564),(422,8701468193310462288450199470120989),(423,124804368744580),(426,594279228867341117484577095732),(432,1788082988123422745),(433,3800470679781908987911),(435,1008889885857587221),(442,74357129229057803783684231),(444,544951499508293640),(445,77078097884006441846825117),(446,14362574876),(447,609136927743874817037295599753),(448,33854018585804027250196524),(457,24025817167),(458,15053020595190753755202),(460,923326993851793540),(462,68723637919773),(463,932334193106534532),(464,9408852906269715570841),(465,20771641868168217552428756250306920492),(466,986377388634980484),(467,9335151512112028041378),(468,139654957023358),(473,9076883578784056991945),(476,1085494517279514710),(482,1071984267951538215),(483,8707854109071897624645),(485,1657386792527716423),(490,1148541614534877385),(491,9408852905719624179910),(492,6936691930377072246836),(497,3854123345765153847044826094248076),(498,1013428127148515448),(499,7969961827575354613913),(500,9408807865323961442454),(501,594281042293027104911529640089),(509,103915527094324),(510,103915527094429),(515,9408974517204690936015),(517,1010265461698437987234662842399),(519,1139543211977056444),(527,238047623241764),(529,138553499295951),(534,465524889391394746964857813856881331421230),(536,77078097870501145153880262),(545,1855597951952076832),(550,7933050298088102748294),(551,7564070381167729320071),(552,47830903529497),(553,131951194325124),(554,1966243),(555,1080950232232017972),(556,572025880273862687),(557,999917878962077846),(558,9261373532570816012438),(559,9408902454112288735352),(568,9408812373322172194969),(569,2251609936497299083896645445173292),(570,1085491219684466847),(571,140203706245335),(572,17614218290707897049534109230584676396),(573,8389042205),(574,15827855906080488570906),(575,138546787024920),(576,138548733771828),(577,1015895),(581,9224385467181551575197),(583,1080987620459790493),(587,945893789097958185181074718751),(589,1148506975690170420),(591,1148550411231887567),(593,207266465685617),(611,968384431072116871),(612,9408920463559774953622),(616,6896786826453341520309493757739028),(617,139103657705574),(620,1860056472475148375),(629,9408771827179013193873),(630,8265145769249180598430),(631,562997785734299677),(636,6912925703),(638,1585336894332592157),(642,5111704542923278284822045606903944),(644,8302034751047790600349),(647,8276134276315008747109334949511234),(649,1148557001254240280),(652,38085074311364760010285086),(655,1148550407003512884),(656,186931137249300),(657,8486466112953711771701),(661,103367843550001706660716583),(662,169328817643549),(663,139099159863317),(665,8120606749),(666,13577312605487638372397),(667,1387177408264028205),(669,9408924972109419585698),(673,1261061225534709785),(678,1603350194404491300),(679,1333127614524760081),(680,1080947480969256981),(681,14462814841979846115358),(682,85772107948053),(687,309519165997544756919495245870),(689,77078097884002594227241119),(696,138554573168812),(698,9298244511517264969932),(700,131956026753228),(705,314470321470415540720478142508),(706,139103255052384),(707,4021673968383801278492),(709,68727060471837),(710,13503584176538181550126),(718,140202833731759),(719,1148544913673773246),(722,436900846740488224),(723,139102919041076),(725,122408425186410819356295234),(727,1657393389933281328),(732,132506789404792),(733,8191210155471250104462),(734,169328817643570),(745,1040455223679312073),(748,139103456428220),(750,74055598637826859120976029),(752,8120606740),(753,779206857906569349),(759,1022421581635739802),(761,594281042514392541241344729220),(762,16980549684),(776,66524480446489),(777,139101979844796),(782,1148555905568358545),(785,4169450593400995913745),(787,1013423729102020761),(792,8892371098751414640836),(793,139104060407996),(795,1540284404713701407),(798,22817759300),(805,76473561164705936614850716),(806,20669964308),(810,140203706269886),(814,170432825442335),(815,843829),(816,1787965337157812228),(817,68723503702041),(818,15237325877749666086919),(819,1823994134176776196),(820,1842008532686258180),(821,27985281092),(822,572025879736803359),(823,563017031214579732),(824,1148557009710989502),(825,3547445),(827,227055460081702),(828,1751958533056086060),(830,544988887534264349),(831,3350793),(834,86869942403159),(836,1769972931565568044),(837,114860939934234693262360653),(838,140202632265839),(839,626464157218677831915835392145),(842,3449113),(843,3911083585281550499844),(844,3514649),(845,3547417),(846,1585336894333083680),(847,1603350194404778052),(848,69823657410009289765150852),(849,7674750854955969683591),(850,3514653),(852,13209472098723770982449),(854,6308138903785235151489875489054745),(855,14647034586384019038212),(856,3350817),(859,1013428677172764817),(860,3481897),(861,3547433),(862,169333179719709),(863,14942340130748496445506),(864,1783483730447679532),(865,80273342496855),(866,1819512527466643500),(867,1842030525603495980),(868,1148550411634614491),(870,1085491219952902297),(871,9408974517205159870566),(874,885524789128048197636),(875,208915598884977),(878,38388006967749038762655764),(879,4685909895567288565780),(881,3137847),(884,3547447),(885,3763487110841554223108),(886,1085478021786378375),(887,2597141),(890,3350845),(891,9113547359708362563741),(892,713087618361816311629506379800),(893,25502392427),(895,1130522268155822230),(896,16980090932),(897,210015244632123),(899,3252551),(900,1823994134646661126),(901,8301940140817106763911),(902,188022327394323),(903,153933775577093),(904,14610298737421724516418),(905,66527702081604),(906,80273342496875),(907,262472305868950137102397882384),(909,4868323060760893297567923575095430),(910,109960961769604),(911,1134987379439861884),(912,1139514621251829812),(914,139102583488540),(915,169328347856916),(917,1148557009174143191),(919,2555846082063747991168796903096350),(921,515043811359123902082040602744),(925,1143994578694602878),(927,963850593599782998),(928,572010484828733460),(935,2891897),(936,684627416702812184),(938,7220817622970876512676089870794788),(940,216192575470772232),(941,3481957),(942,229256563433501),(943,6912647188),(944,69827377897575),(946,34156213174254881468710950),(947,3481959),(948,216193674982400008),(949,7464832944337904382840132078010414),(950,7785431311701242953865),(951,1008886589873487968),(952,981902380337037398),(953,1860055372158091323),(954,1013431426018943109),(956,104465215660084),(958,1148557008704381135),(961,69827377963121),(962,3481969),(965,1860053722890649650),(967,1148549861811642583),(968,8892371098750474723463),(969,119860593524856),(972,129359711841280127595167764),(977,68727060529205),(978,1013432525396369528),(980,8117414156583860076691),(981,25703202866),(983,1657393389933035568),(987,1148541615004549255),(995,1396174162762235908),(996,1148544913673674942),(1002,9408947495607328972962),(1003,1657386790648520749),(1010,59380540506148),(1011,1148544913472446654),(1012,66524480446484),(1018,1612356293946564646),(1024,68727597834260),(1025,67101913865684573723173006),(1032,4612163433526550913045),(1037,9076784491345179041942),(1038,1603350194404491317),(1039,711649014467035166),(1045,1819512526996881452),(1050,8523368657784918974599),(1051,25300885557),(1053,1720545490481061935),(1055,132503634845858),(1059,7969961827575153287321),(1060,1148521271421845649),(1061,9408825870374541697174),(1062,12987016787982039621649),(1064,3911007009242331013124),(1066,6936804530814794875039),(1067,7969898764533369086087),(1068,13577312605485356417069),(1069,4686035998008270110752),(1070,16913186940),(1071,572025879736885335),(1072,563017027187785773),(1073,10330316306611035054088),(1074,70125999554385140944257157),(1075,3557031961),(1076,28039694196756),(1081,33853833920188962826453008),(1083,1148519071861719197),(1084,7564070390512772808840),(1085,9408924972109151125670),(1086,1396285221623996436),(1087,9408924948468644200607),(1088,9408879922918737567889),(1091,80273342496888),(1095,68727597391925),(1100,102266460979345),(1121,4612235516961058168857),(1122,563017031214579789),(1127,1842008533156143110),(1131,123709958062285),(1133,14093884496544566591535),(1135,9408979023553030185167),(1140,508960085884698641),(1143,22952001623),(1144,114859390407727554461417476),(1147,3416421),(1148,15089711403761010049052),(1150,9408970012505484394658),(1151,3383639),(1152,3383607),(1153,279244069765586952),(1154,1720444885033295903),(1155,3416445),(1158,4612235510914549915680),(1159,7969898749689559433349),(1160,8560284664480096919750),(1161,140203706269907),(1162,18858360919),(1163,18858000422),(1165,572025878461734974),(1167,20804255797),(1168,22817726484),(1169,224868918624281),(1170,3383679),(1171,572025879736860703),(1176,8523538463),(1177,8121016390),(1178,9408979020801566326836),(1179,1103503968993730758),(1180,1148550411634221218),(1182,119307280253024),(1185,9408979022453518598306),(1186,6308945940),(1187,69827108970527),(1188,631422264826731199368785027217),(1189,8523395679382079217814),(1192,4686022494356415168544),(1193,1139542661952815261),(1194,68727060471828),(1195,119307280056406),(1197,2548021),(1198,3416405),(1201,3514721),(1202,8523368657784919367830),(1203,3449173),(1208,27716730967),(1209,1085491220020011161),(1211,1085494517682479238),(1212,262470492037476332793191841836),(1213,547234787033148138533122416776),(1218,59380540506157),(1219,93696326290079139970195484),(1220,66524010545172),(1221,69827377405981),(1222,7010609527006506008721),(1223,968361341596360756),(1224,3416373),(1225,139102986592444),(1227,139104395829405),(1228,12684861492),(1230,119307280253014),(1231,196268329041940),(1232,47830702170129),(1234,3514709),(1235,14905473675745324285998),(1236,9076811514592278274198),(1237,25300713492),(1239,3383655),(1242,1139534415481462938),(1244,9408924968811622899871),(1246,229256563884068),(1248,767561211662792120195304931372),(1249,139652339318904),(1252,7969898747490334834833),(1254,169328817643556),(1258,1148557009711120606),(1260,631423777755140872551546732710),(1263,4612122919274128310304),(1266,110629920931010478137262126),(1267,1139531116677685405),(1270,3121495),(1271,3514711),(1272,423386199231971366),(1273,162731278073894),(1275,208915733127276),(1276,186923621056532),(1277,186922480082973),(1279,1531292600903180308),(1280,109961633005589),(1281,11678310534),(1283,12752126013),(1284,1148555905367113890),(1285,574474001996506921287833665669),(1286,68727597342740),(1287,81922005868597),(1288,69823657410009292181127279),(1290,22817431572),(1291,207261498900500),(1292,8191210155471250104470),(1293,1035913683047718933),(1294,131954818130029),(1295,153933775577105),(1298,9408884439714182652111),(1299,594276508267539988822457745554),(1300,169328347742233),(1301,1148557008301646014),(1302,208915598770227),(1303,103912170749980),(1304,563017030879035412),(1306,226507784814612),(1307,12544263394565292081156),(1309,229256563556412),(1313,1387137825643986969),(1315,85771907293237),(1316,195728304013348),(1318,132503769120913),(1328,1540300898059345990),(1329,20804182054),(1331,7674638263315883761806),(1332,27985068109),(1333,132503903371439),(1334,27985420365),(1335,208915598368797),(1337,423386195406520328),(1338,6936718951975306297477),(1340,8302025743298780012703),(1341,66523675017252),(1344,1085498367650930864),(1346,186922815430681),(1352,3121509),(1359,8191286718314182787217),(1362,8117414159882394960005),(1363,20670021685),(1364,1720444885033213983),(1365,8523395679932775022793),(1371,1085491219751690447),(1372,1013428677374484637),(1373,1013430327178879133),(1375,549493036447744019),(1376,1085491220154228889),(1379,14020088505348523270165),(1380,68727665008700),(1381,69827377963068),(1383,1261024940040331272),(1384,1085471976418918562),(1388,999917878962077875),(1389,22818234450),(1391,8302034751047589240989),(1395,9335137992515777699993),(1396,22817177619),(1397,208915598770267),(1401,9408965508355497582782),(1402,7220817622970876512676089870794797),(1403,1148555360108077246),(1404,131954818285617),(1405,85772108496917),(1406,170427658149897),(1407,1144000077460652053),(1408,32038784983802034472189980),(1409,1720444885033402430),(1410,77078097884006443725979810),(1411,5172623587369781914494649096257638),(1413,1008892088639291413),(1415,9298163434072474353694),(1416,103366442483775),(1419,23891632164),(1420,1720444883154198590),(1421,123314603042287727034376258),(1423,1657386792662081613),(1424,8560262142083443769477),(1428,24025874535),(1429,1585320401255530527),(1431,8560262142083645120710),(1432,423386195876323348),(1433,1720545490481430559),(1434,436900846404632596),(1435,140204712845471),(1436,208915598286893),(1439,202317723689008),(1441,2785347),(1444,9408924972660920287408),(1446,3023129),(1449,102266460635152),(1450,77078356133924276226678990),(1451,186922479886361),(1452,238046415101972),(1453,1013430876867526809),(1454,186937780977684),(1455,24025817158),(1456,1720444884026662943),(1457,1148557009576632508),(1459,7969916788280344584325),(1460,69823657410009289765077124),(1463,1148557008100319422),(1464,66523675017224),(1467,20804255763),(1468,1720444885033402462),(1471,1013431426018943096),(1473,1004420928095117432),(1474,1148550411634589886),(1475,8117490733720443977873),(1476,188025011920983),(1477,20804157447),(1478,7674750854955835465861),(1479,140200350449823),(1481,12616982577),(1483,8781695141208057897161),(1484,229256563925028),(1485,9408852910118408527992),(1486,1585329197751574560),(1488,66526963695648),(1489,25503432811),(1490,9408924972110828986569),(1494,12986944721041146249247),(1495,188022998622239),(1496,162730942341125),(1497,1148538315999994054),(1498,77078097884011393944461510),(1499,22817218565),(1500,13221601412),(1502,66526963810336),(1505,1013431976446255305),(1507,549710667369784140738967240838),(1511,1085491220020134033),(1514,9408924972659309617328),(1515,53332152672281),(1516,170432825565231),(1518,14093884491595489370191),(1521,53332421566496),(1522,572025880273862718),(1523,1148540514217484408),(1524,1085491220154343625),(1525,195720318304309),(1526,227056064118871),(1527,67),(1529,9408920465211995185272),(1530,8121016373),(1532,1720444884026376243),(1533,12987016787982039638033),(1536,1085491220154384529),(1538,1148555360108077278),(1542,139104060407965),(1543,1148548761964232863),(1544,6912925766),(1551,1878068121400131637),(1552,170432825565215),(1553,9335133486166498844693),(1558,8255381566),(1560,1013428127148531847),(1562,65287750332474188973015172),(1563,572025880273731615),(1564,77078097884002593556127901),(1565,1148541614803255455),(1571,20804591669),(1572,29058981941),(1573,1040449724912705683),(1576,45631880241159),(1578,1333127614658977809),(1581,153938137653265),(1583,38387305766268417840873500),(1586,8191340761509711290510),(1588,12987052816778119340063),(1589,1612350795918622767),(1590,314468809833471633322033012780),(1591,1013431426018943123),(1592,981897982155882520),(1593,5756068777312087449624),(1594,227055460081726),(1596,1711437685778194461),(1598,12986944728737794744337),(1599,65289669010057028514816145),(1600,707149264137011320),(1601,1657386792527716400),(1602,66522601168916),(1603,69827109462119),(1606,68727597834276),(1608,8560329705974398500998),(1611,51682885386278),(1613,1148557009375518910),(1615,1148541615004549240),(1616,14093884498193632993367),(1618,9335133486166498844820),(1623,8523364151435908554902),(1624,1085491220154351761),(1627,1148550408748392593),(1628,20804059155),(1629,5172633493308612027649046307135638),(1635,4686036011753105268823),(1636,9408852905719624155286),(1637,1085491220154261661),(1638,1657386790648406055),(1642,999917878961578119),(1645,65289669023569476798521479),(1647,1720444884764966974),(1648,572025878663061566),(1651,2271904729128194831414527776571396),(1653,1008926177124515936),(1655,4686036006804564664340),(1657,1860157077789138982),(1658,7748474768760792842387),(1659,8121073767),(1662,7933005259342915731601),(1664,74357719596934552016502918),(1666,8120680501),(1668,9408839379524156366998),(1672,369312213820973076),(1675,153933305765896),(1676,23891558405),(1677,1085487370991116421),(1678,1148555359906750654),(1683,34088417640468),(1684,170431215026229),(1686,20804591678),(1687,25300885566),(1689,8120606745),(1690,1842008534095642628),(1691,153933708468241),(1693,10330604557878645956628),(1695,37480611392548597034950684),(1697,32038969451238373051219972),(1700,37480611401557445557133340),(1704,69825498636308),(1707,1148555359034204319),(1708,1860040527677186086),(1709,1148557009710866622),(1713,139104395952301),(1715,16980295800),(1718,123709488226505),(1720,1139530566855147724),(1722,71939609662750368669941926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754726 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x237201cc13511c9 0x401780390a3e 0x2a2017c135023e 0x5c15b88dd05d2) (w 0x18e409a811f0002 0x19b44174039805e 0x120401c802f00ef 0x4d400b84411ace)) (q (w 0x24f442b889c805f 0x36427982b7005e 0x9c09a810301f6 0x156404a402f8072) (w 0x22ec40a81dd00f2 0x35400b8bef0042 0x120c013802f0202 0x33bc45d4039802e))) (q (q (w 0x2c403fc4830042 0x5c01380d50072 0x6a43a04039805e 0x1bb428f87db11ca) (w 0x1c8c47f8baf105e 0x22ec40a88871242 0x3ec080810301aa 0x33408f8001004e)) (q (w 0x5c0108017005e 0x1442000c10d0072 0x10f2017c46b12f6 0x1ba44ae87c706ae) (w 0x16c410a87890f02 0x1f9c2bb83090442 0x103416387b7160e 0x9ac2ac802f07da)))) (q (q (q (w 0x2bc0a2849b0fb6 0x109c01980d508d6 0x120c08088d1109e 0x4341b8806b056e) (w 0x9c07d8103110e 0x5c01088c70bee 0x1112017c5a30002 0x2484391807911fe)) (q (w 0x109c06a802f1176 0x842418101102a 0x332017c017004e 0x84427802f0a3e) (w 0x1bb43ed402f802e 0x22ec3a080490352 0x205424180d50f22 0x221c00088c70202))) (q (q (w 0x43401380fb0206 0x5c010802f11ca 0x11ac42b80768003 0x239400088dd00fe) (w 0x84443810d005e 0x35415b80170906 0x601380fb0206 0x178c06083df0159)) (q (w 0x5e036820304e6 0x9e24a841316b5 0x139451285e71809 0x118c0f5853c805f) (w 0x301448983210bce 0x163c2728373170a 0x14ec44940398bee 0x163c23b803919d6))))) (q (q (q (q (w 0x8445140399086 0xce2024c8bb0072 0x119c0c5406b8442 0x1de18988da80db) (w 0x92404480cf02b9 0x843ed4079840a 0x3f40ba407f8f9e 0x14fc648408182a2)) (q (w 0x24432f80b28123 0x1cfc1a78453028e 0xe941cf834b0066 0x106c63f40918732) (w 0x2460488000812b 0x1dba04ecd330005 0x1d44220809d000e 0xee438e409d910e))) (q (q (w 0x2a6229811f041e 0x213c29785e10005 0x1dbc24180a90ea2 0x244054c71f000e) (w 0x2746b840918e3e 0x2a41cf8399074a 0xb1a048c0910e3e 0x4062409d882e)) (q (w 0x2be14682ec8153 0x26e2058c46907cd 0x84405c40b388d6 0x32e20082288173) (w 0x792067c5f711bd 0x11941ea40d989ca 0x3ee23383a081e3 0x17ca081c85f0905)))) (q (q (q (w 0x17e42b1410d88aa 0x4d623483ea8267 0xd8a00bc005002d 0xe74241413b83c6) (w 0x964cc8024827b 0x24201dc2210075 0x283c080413f853e 0x5062fb8bb48203)) (q (w 0x1cea0a1c2df036d 0xa5209fc13f09aa 0x285c3d080f501c2 0x24438a81cb0c0a) (w 0x221a07ac8870002 0x51e07a87511a66 0x129440f8c370e75 0x1c745f4847501e2))) (q (q (w 0x24644384530122 0x1dbc22081470005 0x3d607a87510122 0x56657589f70e5d) (w 0x3d607a86c30e7d 0x298434583d30859 0x182425781c11942 0x23620b808c82bb)) (q (w 0x30142c785e71a01 0x175c08281d282cf 0xbfc16141698bd6 0x267422d417d8c2e) (w 0x3e416641838226 0x64c2eb85e70bd2 0x13a44258cbb032e 0x2f207cc1130bf2)))))) (q (q (q (q (q (w 0x194a021c0c10086 0x11a05ec65511fa 0xb4c0ba40c18042 0x356c4a98ca482eb) (w 0x636184818b85fe 0x224a0abc15719e9 0x2fe415741a986da 0x1e843ca86e9124a)) (q (w 0x2a7a0dbc5ff062a 0x29c44341bb89ce 0x64c0cb815102a6 0x5e0438016814f) (w 0x1112043c6890aa5 0x22ca0c9c44707a2 0xe645c88bf0072 0x169c2e88b0b0871))) (q (q (w 0x1ba44ae891f055e 0xc2430187a10f2e 0x137c5d98b6f12ae 0x202a0e9c5850066) (w 0x1c9c06e80d50316 0xc241888b8b0396 0x17e445a8875055e 0x9fc2c28b37104a)) (q (w 0x180c3d086e90ce6 0xdb40e98ceb058a 0x33da06ec585019e 0x33ac27289d50aee) (w 0x62e2c285f9058a 0x1320f1c06306f1 0x2fd4459404d8bf2 0x7ae000804903cb)))) (q (q (q (w 0x6640f7cb0b1909 0x2664099880b104a 0x7ac3f7884305ea 0x4ce02488b317ea) (w 0xce20f5c5f91871 0xacc2bb83090faa 0x180c3d086e919ee 0x124459884303ba)) (q (w 0x932099c1330bf2 0x2d8c3168721076a 0x8162fa86150ad2 0x19da107c00308fd) (w 0x2e9444f42118962 0x18ba10bcd1d0bce 0x24210fc5f50e02 0x12340058011002a))) (q (q (w 0x3ec2bc42258926 0xc8c00b42298f1e 0x15e4210859f0076 0x119c15a80fb021a) (w 0x5e26a845500da 0xee3e4859f0af1 0x2c00a8011028d 0x4400580f481f7)) (q (w 0x144664400b802a 0x244c2fb81670a7a 0x135460285e70b1e 0x104c2b685c08023) (w 0x4600883730016 0x2a00ac3151a51 0x9e55b8abb004e 0xd0428883c10015))))) (q (q (q (q (w 0x228a0b3c4651ada 0xc44100411d823a 0x1ba40b6422d8616 0x180c3cf89630f42) (w 0xfa4425800a82db 0x22c04f8578846f 0x15e2123c043017e 0x92612384150812)) (q (w 0xc42b582250c65 0x84c16589b4849b 0x103c12685970016 0x936515872b0062) (w 0x242128c4950015 0x2460098009001e 0x3e2112c22504b5 0x24411340f98646))) (q (q (w 0x244026824c844f 0x2462bb8af2809b 0x2a126c3ef1759 0x3d212bc84b09d6) (w 0x260098009001e 0x2a007c4df0015 0x4e2c78477005e 0x892017c5f70861)) (q (w 0x13542fb85f50efa 0x10442a0838e844b 0x2cba12dc61300e6 0x15041cb836907ba) (w 0x97e2fc8b5513aa 0x20343e982ff04b5 0x139433e8bfb0016 0x2254234825f094a)))) (q (q (q (w 0x2fd441385430fe2 0x1a6c4b18b370f1e 0x8fc30287a10f3e 0x262212dc0cd0066) (w 0x108c164425f838a 0x51c042824f0f1e 0x1cc67e84c7021e 0x22541f687d30202)) (q (w 0x11ec0b68239101a 0x150c5fa88c90fe2 0x1e8434d825b02f6 0x43e302879f12c6) (w 0x3e465d846908b9 0x13a419185f90226 0x3e469987f081f3 0x2324413847b101a))) (q (q (w 0x3e612d810f17ea 0x2172087c0e115d1 0x96c01080f90a46 0x8a207cc1e5019a) (w 0x7b443e406d80da 0x1b43f880ed028f 0x18143d086e90ce6 0x3e406080f917ea)) (q (w 0x3e6641876a80db 0x33c2f089531845 0x2440381e5857e 0x247c18486708453) (w 0x1e84374806d0bee 0xed416442398c0a 0xd6407f808f026a 0x2ecc06c810d0016))))))) (q (q (q (q (q (q (w 0x227c1b684691896 0x5ec2998239102e 0x12644a1408f80da 0x11c449b800b0ffe) (w 0xdb42348bb301b2 0x14cc03680090452 0x44c4a5889e81ff 0x1b404780ff1062)) (q (w 0x5b433481de811f 0x2fbc3d086e91716 0x241c37d81c904fe 0x18143cb895d021e) (w 0x4366a18a6281ff 0x1bec11cc10f111e 0x1ba4047825b8a6e 0x2fbc48387a10ce6))) (q (q (w 0x9fc302879712ba 0x374449408f8392 0x994188824081bb 0x1ba43ce81d9063a) (w 0x90613f86050f42 0x43c330888f0d81 0x2e2c120828b97de 0x7243cb895d0dd2)) (q (w 0x18143d086730a6e 0x30343e1428d84fe 0x4d420883b7076a 0x2415f82290c26) (w 0xd4406a85208453 0x93c1c384c7106a 0x1044045836d08d2 0x205c3ee889f00e6)))) (q (q (q (w 0x1b42998bfb0452 0x1e7c4b1879712ba 0x2c27484a50c0a 0x8a604784e509be) (w 0x35448f818d0ffd 0x8a458785e10a66 0x1ba403685f70c72 0x23c27486050f42)) (q (w 0x1e8433986e904b6 0x1e5c4ae8bef120e 0x6360e4827f0c0a 0x374412828d1179) (w 0x23c274818d116a 0x7943f0408f80da 0x150c29980ff0ff6 0x1e8434d806d0012))) (q (q (w 0x178206ec08f0c0a 0x37459b808f02b6 0x1844085898681bb 0x1fec14788d51312) (w 0x18143d086e901ba 0x1ba412d808f04fe 0x2fbc48387a10ce6 0x9fc302879712ba)) (q (w 0xd9c2f040dd8392 0x18d2047c08f01ba 0x23c06640dd92a6 0x5e0788016811f) (w 0x23a036c08f00da 0x235412940ff800e 0x1b407f87fb051e 0xac40f48a4281ff))))) (q (q (q (q (w 0xa3413f87f3167e 0x1e7437486730f0a 0x1b407f86030f42 0x89c078882081ff) (w 0x23c03680ff03da 0x1ba43398146811f 0x1b42a886050f42 0x8411f806d811e)) (q (w 0x72429b810c811f 0x3fe087888f04fe 0x229c438808f10ba 0x19cc374802100da) (w 0x18143cb895d0f42 0x33dc184809080db 0x18143d086e90566 0x1b4000408f83ba))) (q (q (w 0x93459581b88123 0x1e3c0c5410d973a 0x31422080031166 0x51e048806d0c72) (w 0x11040a380031179 0x1b40488639018a 0x18e400180c4828f 0x316048844100da)) (q (w 0x33c00581a903a5 0x51c03680c5058a 0x22f400187fa818b 0x11040368091018a) (w 0x54c44c8b8e818b 0xaca067c99905de 0x37c171414798d2 0x28b40e3860d1716)))) (q (q (q (w 0x32340e686d70c52 0x102c37a88010ab2 0x1e8437487f317de 0x1e7c4b18797120e) (w 0x156457540df8bfa 0xfd448380df0e5e 0x17f45d083cd0f2e 0x18e45f787f3177a)) (q (w 0x1b406280910882 0x37e220806d0006 0xabc142855f1459 0x31a425584b5199a) (w 0x1e8437484f7028e 0x1e7c4b18797120e 0x51e302879d0f0a 0x18a40e3860d11f1))) (q (q (w 0x156464686d703be 0x25745a1819d028e 0x18143cb89070df6 0x9940b18b00828f) (w 0x6d431481c70c1a 0x156464686d70f5e 0x241c37d879d0f0a 0x31406f86050f2e)) (q (w 0x1564563415b80da 0x1f0406a80cf0fc2 0x1f8c0ad83f91002 0x1e5c4838009028e) (w 0x37c04880c50c0a 0x1104036800300da 0xc0a387e281bf 0x13a4000874f09f6)))))) (q (q (q (q (q (w 0x110403680df094a 0x2a9415440df818a 0x181c36b4147820a 0x17f43cb8907011e) (w 0x56e06f80c51166 0x1f1c18583110d81 0x9a42b080f88317 0xd843bb818b03f2)) (q (w 0x113c3e840f98e1e 0x4644498063046e 0x4b606a8457025a 0x240678a1f0fa1) (w 0x20943f78323025a 0x1b431c80f903de 0x149c45a8875018a 0x1e8434d86e902b6))) (q (q (w 0x1fbc2fe879d0f0a 0x2fa07cc0df0122 0x16bc2d6826107da 0x22408340bf8ab2) (w 0x3443298adb02e2 0x17e423185e9084a 0x20a068c36d1332 0x14402280bf0aee)) (q (w 0xdb42fc84570096 0x194c30e8338808b 0x3440228079020e 0x202c3e889991126) (w 0x240bd8199033e 0x1e5c4ae85f900da 0x1fbc2fe879d0f0a 0x37c0ad809101f2)))) (q (q (q (w 0x15dc4ec4045818a 0x18c5b881d70b5e 0x1461b685f904d6 0x115c08c844f046d) (w 0x224c02887d1019e 0x1e743c2806d0012 0x209419187ef0bfa 0x37c0ad8091008a)) (q (w 0x2c2c10d4045818a 0x25744838091008a 0x37c06285fd0f2e 0x32340e381b2808b) (w 0x73c47883110ab2 0x1ba434d890700c2 0x1fbc30287a10f2e 0x11427488250002))) (q (q (w 0x1b406280df116a 0xd742f483d6808b 0x14626a8933011e 0x15e203cc1070179) (w 0x119456f85d301b2 0xc243468cf68107 0x22542ff84d51a5e 0x23e02280f1008a)) (q (w 0x114c1bb81191991 0x263c6ab85e902d2 0x1f1c1848778817b 0x208469b80610f9a) (w 0x8543f580bd112e 0x24426a85f900f2 0x17fc3d0869b0dd2 0x240368045011e))))) (q (q (q (q (w 0x23c02284d50106 0x280450e81b480f3 0x23c1128091113e 0x1e4004806d008a) (w 0x116066804501e2 0x18e417d80030fd9 0x8402288a300da 0xa1c215878a80db)) (q (w 0x114060806c80f3 0x1b61a88134808b 0x20e271815505dd 0x23e45e8c9b1165) (w 0x209a048c1eb1019 0x350a05ec8c9029e 0x81400740bf81c2 0x3e2fc8b6f0062))) (q (q (w 0x2ca41c9803d0299 0xc63ca89af03ba 0x27cc15d8b17017d 0x2fbc55381cb0bc2) (w 0x23dc3d086730d76 0x2fe0e486010f2e 0xc6427d81a30da9 0x3840ed86670dfa)) (q (w 0x26240f88347094a 0x7e40e28b051452 0x72405f821503f6 0x19cc35d8bef0012) (w 0x18043cf89630f42 0x120c15c85f90c72 0x2fe18480450b46 0x2fc060c00f041d)))) (q (q (q (w 0x168c00484830572 0x3fa05fc309008a 0x1e8433986e917de 0x241c30f8ba312ba) (w 0x10fa062c6010f2e 0x1e8435d801d0036 0x6e300879712ba 0x31a433d83f100c9)) (q (w 0x21c33c83a303b6 0x147420f81f1068e 0x28ec31485cb0c1a 0x1e8435d8bef0c4a) (w 0x187c5d1879f12c6 0x1e5c536801b120e 0x6740f0401d8c02 0xaec5f783111602))) (q (q (w 0xb8c37780f6810f 0x1cbc28e863c819f 0x2ef45d083cd02b2 0x27fc65c80cf02c6) (w 0xaec043851903e2 0x2fbc5368003003a 0x25743d086bb0dd2 0x187c5d1879f12c6)) (q (w 0x3143008797120e 0x15944de401d8036 0x18043cb801d038e 0x7605f86390882) (w 0x168c00e80210571 0x20dc007401d808a 0x120c45e808f1146 0x3e30080450012)))))))) (q (q (q (q (q (q (q (w 0x84043c1331145 0x227a00ec045003a 0x281a028c8c900a2 0x1e5c483862504ea) (w 0x181c0048b050bfe 0xae426a85f90ca6 0x23e02280210b46 0x135432a858f00a2)) (q (w 0x842d182b91456 0x761848045003a 0x2dbc69786cf0ca9 0x2e8c00d87c680a3) (w 0xc31c80a88037 0x6a054c0211a0a 0x1ba400e80a90c3e 0x17f43cb89070f42))) (q (q (w 0x2fe69489348037 0xae4022801b0265 0x6e01080450b46 0x1882067c27f0a6d) (w 0x30b4068cac90446 0x241c00d801d0152 0xae409985fd0f2e 0x6e01080450b46)) (q (w 0x17fc26a808f00a1 0x11401085a30572 0x1f1c03087f080a3 0x41c10a891f0002) (w 0xc8400840df9182 0x163c36481071272 0x1ba434d805101be 0xae42ff87a11a5e)))) (q (q (q (w 0x168c00480210036 0x230200dc01d008a 0x762a385490d52 0x14cc05e82190459) (w 0x19cc00d8837154e 0x30418486010f42 0x240548309003a 0x26bc3cb88f70036)) (q (w 0x168c15c86010f2a 0x2fa00ec021008a 0x22cc00788bd0612 0x1ba40228009003a) (w 0x8e2007c6010f42 0x1ba45f7801d8392 0x187c5d1895d0f42 0x18043cb89071672))) (q (q (w 0x42c048882680a3 0x2400087f100b6 0x16e5f780450b46 0xae402d823d0061) (w 0x168c31c8ba300a2 0x1e84374801b008a 0x1e544d78797120e 0x21c30f80210c02)) (q (w 0x3e0228021001e 0xae41848c9b042d 0x3c2c785a30152 0x1140248021008a) (w 0x14fc0094031801e 0xc00087eb0a76 0x168c00480510572 0x84007801b008a))))) (q (q (q (q (w 0xe445140138062 0x168c31c80210026 0x3e022800f0a4e 0x20dc18482f50671) (w 0x61c00d82611a5e 0x1142d182b909aa 0x3c2ff80090042 0x163c36480108027)) (q (w 0x4c46440118406 0x135402681870022 0x1142d180090572 0x3c010801b04c2) (w 0x34bc184808e8027 0x3c3028013112a 0x1142d182b901e2 0x61a009c00f0042))) (q (q (w 0x98400484d50022 0x1142d182b90036 0x3e009800f0042 0xdd2008c0890a09) (w 0x34fc3f440138232 0x46c2d9401b9312 0x2032018c89b15f2 0x139c0cb40398a66)) (q (w 0x2840898b870af2 0x11600489e70d1e 0x44c02281bb12a5 0x6d41d88098808b) (w 0x10fc21c801b0536 0x1e7c4b189070ce6 0x1e5c4ae86e917b2 0xc200dc6050f42)))) (q (q (q (w 0x112018c11b0192 0x1e0c44f404585fe 0x3b43f58031008a 0xc24186801b01aa) (w 0x3084410879d0f0a 0x225c00788a11136 0x1ba43cf896302be 0x1ba448f86050f42)) (q (w 0x269a018c6050f42 0x5b43338d29079e 0x24945c58b61062a 0x1ba45ec827f0f2a) (w 0x63a022c6050f42 0x265c568800b02a6 0x12600482ff13ce 0x44c02480c5113d))) (q (q (w 0xc3400d80ed0fd6 0x208444b815f0612 0x43c01885a3008a 0x2284302879712ba) (w 0x247c5f781c9001e 0x6e30287a10dd2 0x6e00d8533100d 0xc614b8d490531)) (q (w 0x214044823b014d 0x177c24540458012 0xbca024c4331352 0x1360048d6304da) (w 0xce2018c6730061 0x2140844051863e 0x82c05783350d1e 0x2417f898d0666)))))) (q (q (q (q (q (w 0x21e349854280b7 0x238c46e858b1029 0x9e2338026811f 0x3940d38b590ea5) (w 0x8c1d686968123 0x28a421c843f09fe 0x1a6c4c8895d0ea6 0x10e2011c0ed0d26)) (q (w 0x1a4c011895d18a2 0x13fc2598b1b1246 0x3b4048869d09f6 0x8e4688885034e) (w 0x26444ae8a150e4d 0x1a4c3a4810c8123 0x239459b882f0122 0x69c23d88e30046))) (q (q (w 0x22ec46e888511a2 0x299c42a402381da 0x7b405184051006 0x279c17f87931706) (w 0x7b402d40a18012 0x28424c841102ee 0xc202dc0090fb6 0x2cd43a983170ba2)) (q (w 0x20bc25b83310dbe 0x23a4468889d00b6 0x205445d88dd01da 0xc630f87f90046) (w 0x684417805b1139 0x237407688e90062 0x1fe401188151176 0x16e4aa88e28063)))) (q (q (q (w 0x237407688e50062 0x7b442440318ff2 0xc402d800905fe 0x23a43ed8023102a) (w 0x237445d87f901da 0x9fc58882ae8047 0x244043403183da 0x21e004824a80b7)) (q (w 0x3b404886e10061 0x6ac3ed82790ff2 0x238c33182d310ce 0x1fe445d8023010e) (w 0x20bc076805a8047 0x8e3fc88bb0046 0xc616f80e504f5 0x16e0e585590db9))) (q (q (w 0x1fe4076895511b9 0x21e011800711c6 0x84a048c0090441 0x2413640a18012) (w 0x2a60048a08814f 0xff2057c00907f5 0x2444c40bd8012 0x30600480e2817f)) (q (w 0x14ea02bc00900ad 0x2441f40c58012 0x37e00489388193 0x2da2071c0091319) (w 0x241bd40e58012 0x3e600482be81ef 0x21da07fc009074d 0x2435041078012))))) (q (q (q (q (w 0x42e004876c8213 0x2da086c00915a1 0x2413840b78012 0x46e00483e2821f) (w 0xc0a096c0091005 0x242ee41338012 0x53e0048164829b 0xba20aac00910fd)) (q (w 0x2401241598012 0x1ae004806a804b 0x218a004c0090105 0x256c623408380c6) (w 0x25c463415b8d7a 0x664018815b00b2 0x119400388e3102a 0x21c23a882f082e))) (q (q (w 0xf943fc8023113a 0x282a011c023113a 0x1d7c463403186da 0x20ba043c81501e6) (w 0x110425284b70306 0x30d45b3879282b7 0x11a408980b11036 0x125c417416380e6)) (q (w 0x258c42687db02c6 0x1b6436d89250eb6 0x221413f87270da6 0x8c0ad81cb102a) (w 0x205445d80f311ba 0x21c625836d0bf6 0x117a0b1c023113a 0x184c09a83b7076a)))) (q (q (q (w 0x36407c8bb30f26 0x21c1b6816311ca 0x8c44e84690c3e 0xfb4036408f811e) (w 0x3bc2c588e280db 0x23c40a802311ba 0x1f403d8d42811f 0x35c085809680f7)) (q (w 0x11a4089881b12ca 0x349a03ecc4b0bf6 0x205413f831501e6 0x21c472807d105e) (w 0x3e6011808f113a 0x2ecc2f680d700a9 0x3e402ac14110f6 0x23c043853f06da))) (q (q (w 0x21e011889d08d2 0x372047c65f118d 0xbdc02d88e305fe 0x23942ed810b01aa) (w 0x259437f8a270f26 0x44c058881b08e2 0xdb462584690bf6 0x227404388dd011e)) (q (w 0x1efc11540dd8046 0xabc37086e911ee 0x23940ad83150396 0x2374047836d110a) (w 0x8c44e827f1176 0x320206ec0dd105e 0x254c6528993106a 0x23c17f80dd01b2))))))) (q (q (q (q (q (q (w 0x8c043889d08d2 0x9ac5b387da81f3 0x204426389f3110e 0x2e6435a81bf01aa) (w 0x1e4c0e585590f46 0x238c06e80d91766 0x312c23488d101f2 0x23c44e836d0046)) (q (w 0x2a442a640d991ba 0x239430486d70396 0x2374077801711c6 0x174c04e813506a2) (w 0x2274011808f01b2 0x17642db8b96802f 0x2cbc06b8491181a 0xdb423482ff132e))) (q (q (w 0x1eac48240d78a7e 0x35c47140d9862a 0x21c472827f01b2 0x23c00b807d105e) (w 0x1f645d8023113a 0x14fc1b6846900a9 0x1e44432888680ab 0x14fc02a807d0ba6)) (q (w 0x11a4625836d002e 0x5e011808f113a 0x5c011c4831159 0x1f60d2812280ab) (w 0x1fe407684270cdd 0x182446e8017115a 0x247a043c8e500aa 0x1ba434d87991a76)))) (q (q (q (w 0x10e44a2872d134a 0x234402a80ed084e 0x22b404386390ff2 0x7c3fc4087802e) (w 0x43a00fc017115a 0x238c277881503da 0x5c456827f0066 0x8bc456408f810e)) (q (w 0x35e46387f9002e 0x35c099813111c9 0x22b4047882f113a 0x7c45d8087002e) (w 0x21e3d188dc803f 0x22b4047c13711c9 0x21c02a40d7802e 0x12bc06388e4810f))) (q (q (w 0x1b4c2de40c7894a 0xf4c430838081b3 0x36447f84d90892 0x182448d8313061a) (w 0x264455340d984fe 0x3764638c470dc2 0x22b4258882f018e 0x2f9c5c240c7802e)) (q (w 0x2394076c323018a 0x22b406e852701b2 0x31c44e85a3002e 0x122411a881481b3) (w 0x50c048832b09da 0x186c3ed8af7180a 0x1e4c1f6841b0aae 0x3145a48bd50b7e))))) (q (q (q (q (w 0x24c4472858f01be 0x5c45680dd0b72 0x364417889d09e6 0x22b40ee8c96818b) (w 0x1f6a06cc27f002e 0x106c2ab88150286 0x2d242df810707da 0x3762dc858f01be)) (q (w 0x35c06e80d9118d 0x21c063889d018a 0x9cc264408780aa 0x31e3eb8200818b) (w 0x358c07f80a714d5 0x7043718bd881af 0x2d4640811a81b3 0x38c0968d090096))) (q (q (w 0x3da05ac3230666 0x20bc19181550dee 0x1e0206ec4a50962 0xfe40e587af1732) (w 0x21e2071c7db04d6 0xc8c12b8045018a 0x54c05f404580e6 0x4440428b8f02e2)) (q (w 0x38c05a8045025e 0x20bc01182df102a 0x129425784b111ca 0xb4c00f8017115a) (w 0x11646e889d010e 0x9fc55483150f55 0x251440889f0810b 0x234405ac27f084e)))) (q (q (q (w 0x1140438017115a 0x81c6a8404580aa 0x12bc4428427035a 0x239406c86c104fe) (w 0x234416e8017115a 0x316043805505ae 0x205406280dd0169 0xb4c022805505be)) (q (w 0x5c45688d1010e 0x2441978010808b 0x462ce87c9017a 0x21e064832f1431) (w 0x22453380430159 0x5c4c580228087 0x238a011c81511ca 0x11ac28540ad800e))) (q (q (w 0x2d4313848e816b 0x7c02288bb113a 0x16e06a805a816b 0x5d40a88189144d) (w 0x1e9424a805b0f46 0x154042882f016a 0x22b4472889d08d6 0x11445d88dd002e)) (q (w 0x22ea02ac023003e 0x7c44e80451582 0x16c55c87a480b7 0x22ec011841708d6) (w 0x7c02a889d008a 0x231c3c8897680b7 0x1efc22586490a52 0x1b9c3748c1f13de)))))) (q (q (q (q (q (w 0xc5448f84270dc2 0x130c56086cd09e2 0x238c304805b105e 0x7c02a802315ce) (w 0x239444e80451176 0x2fca011c017115a 0x22ec00f889d08d6 0x5aa02ac023008a)) (q (w 0xa0c35282b100f6 0x1b4c36d830b1202 0x109c07986bd027a 0x9fc00388e305be) (w 0x5c45688d1110a 0x20bc0cd80451176 0x20543ed8055002f 0x2ec027838680b7))) (q (q (w 0x5141e183bb049e 0x1064235851104de 0x16c289805500e6 0x11445d801f023e) (w 0x123a027c023113a 0x156235850b1786 0x15464f840d1571 0x27c016405588d6)) (q (w 0x227402a804e805b 0x8c02288bb003e 0x13c0598016809f 0x22ec00f889d0046) (w 0x1c2a00bc815008a 0x93c04a8a4700a6 0x51464f83c30776 0x1cc4b98cb10a26)))) (q (q (q (w 0x11ac08f80170fb6 0x7c44e80b3082e 0x11445d8023009e 0x25cc5cd8ac0802f) (w 0x2274011804f002e 0x5e00f80451176 0x19da00fc4050015 0x12bc47f84d90a56)) (q (w 0x11610c88588047 0x13e2bf84b30c81 0x4a00dc01b002d 0x134c464401389ce) (w 0x15600388d480a7 0x303a02dc007115d 0x1c3fd40738646 0x21600788e680f7))) (q (q (w 0x2562a3854b17d5 0x27e2a48ca11169 0x22fa059c00f1065 0x97c00b40b5801e) (w 0xa0416a82968177 0x3c00388be817b 0x34cc00b4085810a 0x7e208801e818b)) (q (w 0x224a06cc00f1161 0x15445a40dd800e 0x3d4034824680ab 0x7c05f80e3971a) (w 0x3de0078818817f 0x2da07cc1850f2d 0x7c07140498092 0x54408b8bc6816f))))) (q (q (q (q (w 0x18fc58f85aa81c7 0x13dc37c84fa81ff 0x19e436286ab01fe 0x3fe5f7830d0626) (w 0x1fcc083cbef01f1 0x5c088c5ff018a 0x24441df8178822f 0x3542aa82d3165e)) (q (w 0x2a9c1b6853f0c62 0x20dc33987f10c9a 0x5c23285ff0f42 0x46e06287eb082e) (w 0x1fdc062811700f5 0x5c00787fd0236 0x31417c80c50fde 0x68c5de4117802e))) (q (q (w 0x29343f187c1096e 0x7b44e682d3021e 0x1e8433985330fc2 0x1fdc08b81cb0bfe) (w 0x5c062800f0ffa 0x3c08887fc821f 0x44600b810f018a 0x46e1a381db0da9)) (q (w 0x31c13083f914f6 0x247c184830d0666 0x7b4088879d0f0a 0xb4c0e586e917b2) (w 0x38408b8533154e 0x257433981d10c9a 0x17fc3d087f30f2e 0x5c087800f0ffa)))) (q (q (q (w 0x251c00b40c5818a 0x1c462580f4821f 0x2cc63e87de80e3 0x544124111801e) (w 0x5600b80b51166 0x197c413810f1195 0x2cca087c017001e 0x197c41388cb096e)) (q (w 0x24943d086e9002a 0x5c00785ff0f2a 0x45403380e4802b 0xdb42fd8469000a) (w 0x14e40e58a48800b 0xe2c1a88a6303ae 0x23dc3d086e90a7e 0x1c41b685fb0f2e))) (q (q (w 0x5c0078469000a 0x1b41184067818a 0x247c1868201018e 0x19cc55384a30a66) (w 0x1ba45ec879d0f0a 0x31404a80cd0f42 0x5c2ff879711ee 0x5400b85ff00ce)) (q (w 0x10cc2528aaa80cf 0xfb420d8d1b0222 0xf3c2c6406d812e 0xaf40c580c7008a) (w 0x2a9c32682070eee 0x3341208533051a 0x2cc13f8b8b00da 0x6403388d9117e))))))))) (q (q (q (q (q (q (q (q (w 0x312c002807101ea 0x11a45f780150a4e 0x1e8433986e9018a 0x1e743c2879f12c6) (w 0x1600b800f0bfe 0x4fa00acc491195 0x5c56087910412 0x2740628c4b08d2)) (q (w 0x207441840458ba6 0x4d41a8891f062a 0x1e843748045019a 0x5c2ff879711ee) (w 0x174c04e80c501de 0x2072033c005021e 0x114066813506a2 0x174c04e8067010a))) (q (q (w 0x23dc00284f3021e 0x31400b85ff0f2e 0x1e8462488c8800b 0x279c4cb80fa808b) (w 0x19e06280050162 0x5c033865f0071 0x19e50680168073 0x3ec1bf85771501)) (q (w 0x129427085e516f2 0x55c07180d30192 0x243c07a843502a2 0x4e426389c90162) (w 0x314002811308d2 0x1b432f880c80db 0x11463c806701aa 0x24943cb89070072)))) (q (q (q (w 0xe600b85ff0f2a 0x1b1c268863f0a1d 0x2f425984a9123e 0x203450d834d0176) (w 0x2574339879f17de 0x2f643ce87850f2e 0x23042ff87a10dd2 0x1ea45134045802e)) (q (w 0xbfc4a9864d01aa 0x14058811308d2 0x2ac19c4067818a 0x131c513830902a2) (w 0x40448f82d31392 0x11403388c91596 0x44c234865f1166 0x19cc37480c5000a))) (q (q (w 0x33400b85ff0f42 0x17fc3d080150072 0x26aa00ac017001e 0x42c09c80d5084a) (w 0x11a46258113195e 0x17fc00a80c5000a 0x135c0244015802e 0x23243ae880c8073)) (q (w 0xa841b680390cbe 0x17fc3cb801501de 0x314002811308d2 0x5600d8005802e) (w 0x6e002865f1129 0x37201cc373108d 0x1444f4045800a 0xa2a022c015008a))))) (q (q (q (q (w 0x22d45ec81c91716 0x1e5c4ae86e9117e 0x1e8433980cf04fe 0xa2a024c0170bfe) (w 0x2334033cb8b17b2 0x1e5c4ae86e911c2 0x1e8433980cf04fe 0x1b600b81c90bfe)) (q (w 0x9c07b880f00cd 0x1ba43ae81c900da 0x33c13f879712ba 0x1242ff87a10ce6) (w 0x5c0078015008a 0x17fc0838027818a 0x20a2024c045002e 0x5c024854908b2))) (q (q (w 0xa340594049808a 0x3c013804911b2 0x3ea013c045002e 0x44c2fd881b0072) (w 0x144494039818a 0x235c01c4005802a 0x6c002846709ae 0x14a002c0c5004e)) (q (w 0x563d080051892 0x1442e89470751 0xeca00dc017001e 0x1bdc44887710bde) (w 0x534086817d02a6 0x247c3928309132e 0x54553853305a6 0x1e8433986e91156)))) (q (q (q (w 0x217411980170bfe 0x5c00d8021000a 0x2fbc453801c802b 0x33c3cb895d0dd2) (w 0x17fc00a87a10ce6 0x5c0108017000a 0xfe408d81f0802b 0x34fc10080c70432)) (q (w 0x1e8435d80c5023e 0x5c2ff879d0f0a 0x18fc2d6401b802a 0x247c26889c1075a) (w 0x27ec25982db087e 0x2fbc1a6852d01e6 0x1e8433986e90f3e 0x1e743c2879712ba))) (q (q (w 0x229c08e80150bfe 0x1400b800f1162 0x247c186801a803b 0x74553864d01c2) (w 0x724453811d0ce6 0x1ba400788b117b2 0x5c00285ff0f42 0x2fbc45388b101f2)) (q (w 0x1400a800f0bfe 0x11c00b8021002e 0x5c0108017000a 0xabc0ec882a800b) (w 0xc4436340158566 0xe5435f80150616 0x8c0ae401797de 0x23fc3cb890717de)))))) (q (q (q (q (q (w 0x1e7c4b18795124a 0x64c0d7401b8c02 0x19842178cb90e1a 0x6a00ecbef0e0e) (w 0x1e5449284f3013e 0x11e400a401b8c02 0x53a011cbef0d7e 0x24046794027800a)) (q (w 0xab2022c5770073 0x1262e587f50c76 0x14e00280010fd9 0x2fc015c0050055) (w 0x19e002898f13ce 0x23c1898587198d 0x14304863919c2 0x49c434891680db))) (q (q (w 0x1a403780f480e3 0x23e00282a880df 0x17d204ac00507b1 0x141444097800a) (w 0x2ae0028700813f 0x263a057c005015d 0x1402b40b1800a 0x2ee0028a2e80af)) (q (w 0x169a001c0050005 0x140d940bd800a 0x31e0028c5e818b 0x2e2067c00508fd) (w 0x1407e40b9800a 0x386002899881a7 0x562071c0050209 0x1401240ef800a)))) (q (q (q (w 0x3ce0028354804b 0xfa000c0050001 0x14040403f800a 0x3e6002821e8103) (w 0x5a207dc0050ef1 0x140a340fd800a 0x1600280088203 0x3d2004c49f16fd)) (q (w 0x1c41840e381c6 0x7642628ce6820b 0x18466f8b7703b6 0x1ba418a865d1666) (w 0x1e5449287a10d36 0x9460041078c02 0x1f42012c41d0582 0x197462a882500ce))) (q (q (w 0x37444f410b8b46 0x9a413286c4821f 0x44e04080f48223 0x22b205ac0b51175) (w 0x3c3fe40d981b2 0x166c05441158ff2 0x24604886550ca6 0x3442054c19f0ed1)) (q (w 0x109c08f837d15f6 0x9ac0544117915a 0x46e62a87da8153 0x1d5208ec1cf01ed) (w 0x34c07141278386 0x29b40a4897881a7 0xabc14285cf0f2e 0x90c59984bd098a))))) (q (q (q (q (w 0xc543ca892519be 0x18043d086e90cba 0x98c02e866081c7 0x29ec0f9883b10e6) (w 0x145c03c87731a86 0x26421b83570a3a 0x29b417586d701a2 0x1fcc5f780cf0c12)) (q (w 0x1e8435d86e90002 0x24943cb890712ba 0x180c3cf89630f2a 0x100c122405d8006) (w 0x31c418486070c56 0x324086805100ae 0x25c0008997009a 0x52026c02b0156))) (q (q (w 0x156c07f8b190d7e 0x1d4149857f0aba 0x1343fb80bf0f82 0x1e8437487f317de) (w 0x1e7c4b18795124a 0x57c301879d0f0a 0x401a87e30056 0x1f8c05889e70fd6)) (q (w 0x1740018001006a 0xd4c020864a802b 0x160a01ac0970756 0xf428a80a51ab2) (w 0x1ba45f781dd1652 0x1063ca89af0f42 0x29c0508485007d 0x15a42b5862b18e2)))) (q (q (q (w 0xfb42e185c50b26 0x52c0608c7309fe 0x17ec29f836d04ce 0xfe05580970002) (w 0x1a74254816108f9 0x1244e084390082 0x2fbc0ee8393007a 0x1e5c4ae87a10dd2)) (q (w 0x1e7c4b18795135e 0x15a424e403d8c06 0x186416880f9090a 0x2e4064832f013e) (w 0x14fc1b6814b007e 0x1fac2fd80ab012e 0x1fdc01a803d0fe2 0x17405587970fe6))) (q (q (w 0x543f084fd0fc6 0xc301879f12c6 0x156c33540358002 0x13c4e0403d86a6) (w 0x10dc33585c90aba 0x49a01fc03d12ba 0x173c142808f11b6 0x354157827d0b96)) (q (w 0x192020cb5d17de 0x71c53d81f703b6 0x1041868c6d0222 0x1aec1ca86bf0cfe) (w 0xf40de88f712ba 0x1e7c4b1803f06ae 0x1e843748795124a 0xc5f786030f2e))))))) (q (q (q (q (q (q (w 0x11f40b08438807f 0x183c34e84290952 0xd4148803f12c6 0x25c05580150fc2) (w 0x257400087f300ba 0x180c3cf89630f2e 0x31c3e340158006 0x1ba45658bb701a2)) (q (w 0x1824483895d0f42 0x57c01ac6030f2e 0x22d400087ef117a 0x107c362403f802a) (w 0x1062e886670a3a 0x10fc1708bb70c42 0x2d5c537820d15d2 0xfc4058b0b1596))) (q (q (w 0x22d443a88bd0c12 0x1e8434d80010fde 0x180c3cb890712ba 0x34b4083403f802a) (w 0x4c07a4049862a 0x15c2ef85e901fa 0xac086831f014e 0x2c02488250162)) (q (w 0x21d445c8997017a 0x1e8437480010fde 0x2bd2009c0ab0c06 0x15fc25e85cf050a) (w 0x1843e38c2d11b6 0xc540db8b33055e 0x23dc3d0869b0dd2 0x180c3ca89250f2e)))) (q (q (q (w 0x1361f985b28057 0x18c62a8d171a69 0xe5435889230362 0x136135804c809f) (w 0x1343e880671125 0x180c3ce87850afe 0x21443c5404d8b46 0x1f442a781c70a36)) (q (w 0x18f406e80670216 0x134027860f0852 0xac4128bb7007a 0x21d40af80130b46) (w 0x1e5400087ef116a 0x1e8435d869b0dd2 0x4e301879712ba 0x181c32583b50489))) (q (q (w 0xc6c06b80570ad6 0xb04184831f014e 0x22e40248279104a 0x180c3d086e910ea) (w 0x78c3e880ab012e 0xf600087ef1016 0x1361ab89f91a31 0x199c1438afd1a2d)) (q (w 0x1c0c29a83070d8a 0x17245ee857f00ee 0xf40268439146e 0xfc0098b0b041a) (w 0x43f788b510ea 0x25743d0869b0dd2 0x1e54492879711ee 0x54301879d0f0a))))) (q (q (q (q (w 0x14c00188a28027 0xc45d40138026 0x4e00080130ff2 0x2b6408c80d3011d) (w 0xb84239401588b6 0x216c4a885a50576 0x69c5f189df121a 0x4a01ec609095e)) (q (w 0x843fc403f8906 0xf403640518002 0x14400d8bef11a2 0x75200dc013007e) (w 0x40c00d403d94ea 0x84009401b8026 0x1fc2009c01b1176 0x1fac009800d1a5e))) (q (q (w 0x30dc5f284a50aee 0x1ec3fb85ff062a 0x3602980010026 0x343f184750fd5) (w 0x400987f700a6 0x6e00087f8801b 0x2fbc024400d801a 0xfe2ff87a10dd2)) (q (w 0x3401f84750209 0x1524071403f8026 0xd12024cbef036e 0x2edc0688b5714de) (w 0x25743d086e9006a 0x17fc3cb8609120e 0x10fc068804080a3 0x83402681b515d2)))) (q (q (q (w 0x1060738b5714de 0x12402884751051 0xfe0068013007e 0xfc00984f3021d) (w 0x3444b80348093 0x225c020803f0092 0x241c01f80490c12 0x1e5c34d895d11ee)) (q (w 0x2fbc00685ff0f42 0x144455d8250806b 0x4a01fc4651ada 0xd60668035008e) (w 0x1132020c013015a 0x11e55580e519aa 0x15dc3ed81670321 0x1d9c34c8b290106))) (q (q (w 0x105c69686e50dce 0x20bc08f83e515f6 0x1a54049404988ea 0x2f3c09184a50fb6) (w 0x244402c80470756 0xc41b6808d165e 0xc5402488c70b72 0x205457d882f0332)) (q (w 0x119420b83e508ea 0x23445f7811f0026 0x10401a800d113a 0xc601b82d8801b) (w 0x3600680351159 0x36006803511b9 0x94184821d014d 0x1c4425f8970806b)))))) (q (q (q (q (q (w 0x3201bc8ff1712 0x11e00d80418042 0x12602086850019 0x2dfc08083710225) (w 0x14fc0fe814d078a 0x8542bb88c7014e 0x192413e81d703ba 0x1ef415782b30f8e)) (q (w 0x1ce44f780610dd2 0x234463a88ef0d22 0x4c00388e30c12 0x2edc1a1404d81c2) (w 0xacc370895d14d2 0x145460881dd157e 0x16442ba4051884e 0x2dfc02888c70a7e))) (q (q (w 0x129425c850d1996 0x11c468800d009a 0x12400388e30c12 0x13600984170082) (w 0x16ea01ec03d011d 0x29cc25280870096 0x54c01e80d501a6 0x32413a8063013e)) (q (w 0x534160833900fe 0x12e07080ef0882 0x12c184804d1139 0x11c00680410092) (w 0x12940308034809b 0x2514374869b0fb6 0x2bec542872d1342 0x4c024804d102a)))) (q (q (q (w 0x47c02088d1001a 0x2454095400d808e 0x2cc402f8708806b 0x340664041806a) (w 0x33a023cc87001b 0x23a024c013000e 0xd4405d83870052 0x10e421b80d501ce)) (q (w 0x24dc0848ad9084a 0x174c1b6809d1556 0x41408784d708ca 0x12400388c90056) (w 0x1e5c4ae8bef00b6 0x13cc00685ff00aa 0x4c05680470026 0xae00687830053))) (q (q (w 0x32a023c7610019 0x35d43ba8a0304aa 0x135c0848a791862 0x249c5bc882f0aee) (w 0x174c04e836d08ca 0xcfc3d389250026 0x75c5084049801a 0x13618a865d1606)) (q (w 0x20bc08480310029 0x1242528937009a 0x2741b6846501c2 0x1ecc37480130ba6) (w 0x3419f87a7124a 0x75c5b3811a802b 0x42453c8d750942 0x2de4417857709ae))))) (q (q (q (q (w 0x119400d861f124e 0x1aec2e9809d06da 0xcfc3d389250f66 0x1f6a018c00d0026) (w 0xe1c5b3805900fa 0x42453c83510942 0x134212882f087a 0x2bec01884a51556)) (q (w 0x24944b38015102a 0x1e9c3d686e90d36 0xdb404e833f0f66 0x187c00684650ba6) (w 0x6c02388c70002 0xa4015889d0026 0x5401588ac802b 0xa662a807e802b))) (q (q (w 0x52015c0210029 0x106435140318906 0x28c05381948093 0x254637808909b6) (w 0x1064399808102a2 0x34130826b00fe 0x4c01580150882 0x2ec4027404d81c2)) (q (w 0x1b9437386b90d32 0x16042bf84b90046 0x29c0b7891b042a 0x4c5f784f30612) (w 0x11044e188c511a2 0x6c46189310c72 0x15643048015084e 0x8e00680310056)))) (q (q (q (w 0xdc37488ff0039 0x16d40e687890efe 0x23144688bef0c46 0x109c461837d009a) (w 0x6c4e185590c12 0x3401880150882 0x28c201bc02b0c72 0x14600a84270c12)) (q (w 0xe5422389ed15d5 0x3ac06d88cf0dd6 0x11c01b83f300a2 0x109c4628bef11a2) (w 0xc400a85590c12 0xde015801b001a 0x1e24159863f0b5d 0x1acc35d89010cee))) (q (q (w 0x13401b81db18aa 0x182421388c306fa 0x110400d89c30ab2 0x18e40068031002a) (w 0x1e9409640378056 0x4c04d844f0092 0x3a401e40138056 0x3ec5a9809f02a6)) (q (w 0x34c070802b0672 0x8c01b807f0026 0xdf431c89c3009a 0x1824213801b1186) (w 0x110400680310ab2 0xac44e802b002a 0x4e1ae887a801b 0x560068aff0369)))))))) (q (q (q (q (q (w 0x1ec4062832d0c51 0x1ca44d28c6b0eb6 0x145451a8921135e 0x4c463401b8ab2) (w 0x8445f6863703ae 0x962009c8ff0962 0x149c3898b5f0a82 0x17fc3ca89af0b46)) (q (w 0x3400180b48047 0x16d40ff87168057 0xa4a018c5591906 0x24201bcc5b169a) (w 0xf0c040403d81f6 0x1abc5af4047812a 0x1ad43b18cb903ea 0x73417e86c10dc2))) (q (q (w 0x15f42bd87e5038e 0x156428a81dd0eca 0x1363b987a68093 0x9ba028c7750e35) (w 0x101a029c00f0d6e 0xd7c35640558706 0x279202bcc111a5a 0x10418887670ef6)) (q (w 0x12c40d080570e6a 0x34608835f175e 0x98c075801c8083 0x49448088ff0ee6) (w 0x18c0d586910ed2 0x5ca00ec42718b6 0xe14488806f1772 0x1aca02dcb21071a)))) (q (q (q (w 0x145402481f50ee6 0x312024c1dd084e 0x9a41328111009a 0x113c66d40498092) (w 0x2cc01f811c809b 0x3640158475082e 0x400681150042 0x22b4078802a80bb)) (q (w 0x402e88e5022a 0x25240574065801a 0xc8c65b827903ce 0x7441787db0dda) (w 0x7742938bef0082 0x120c02e88d111ca 0x19428a84270276 0x400685a3022a))) (q (q (w 0x239400485108083 0x1540214009801a 0xb04035832104ee 0x10e070841704f2) (w 0x67c3b48b931205 0x20bc021807f00c6 0xcc22088e503ba 0x24070811500ca)) (q (w 0x17402088bb082e 0x12a004c001001a 0x19447280090646 0x4006805d022a) (w 0xc8c012807e8013 0x45c41789a109ba 0x10445d800906fa 0x17447280650882))))) (q (q (q (q (w 0x26000800d022a 0x2cc01f8acf01ed 0x1a6c23a841700b2 0x1e8406c802b011a) (w 0x232c2ff80210a7e 0x34004811511ca 0x4c22140258002 0xac2e184b10342)) (q (w 0x163c29f882f1176 0x231c076813301be 0x4540048025001e 0x1f7a004c00d0002) (w 0x7740118c550832 0x11942ff87a10d76 0x2142ac802b01b2 0x239408a80210006))) (q (q (w 0x40068009019a 0x350c02f86648027 0xd84185817f0cc2 0x62c3e380c30796) (w 0x98413480b7002e 0x34dc03087df0062 0x1ba43ca88d917de 0x29b447b87a10d36)) (q (w 0x241c575879d0f0a 0x156400a85ff0f2e 0x232c2e98003010a 0x36408a802b0026) (w 0x2406688e50042 0x13a011c001001a 0x34c00c80510792 0x135c61880f30a12)))) (q (q (w 0x174c04e80230166 0x57c07080131196 0x11942ac801515d6 0x1a6c35d890714da) (w 0x364001802b010a 0x17fc01087a10f2e 0x3345f788d911ca 0x400681150012)) (w 0x7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,153),(1,2080969),(2,9408825853331977175185),(3,2072801),(4,1974473),(5,14631420108),(6,127),(7,2089081),(8,347129889627018214635716357950723201310856),(11,93695662135244239982133279),(13,4612194981815968301076),(14,2535563673367048944354459438424070),(15,119860794826897),(19,17114267793),(20,10921436341128732655641),(21,15033090073),(22,66800826311569971289849991),(23,9408911461862038290630),(26,423386195876323336),(27,508966138030530577),(28,227056533954598),(29,9408920468511134417086),(30,9408947490108697198737),(34,227065190998054),(35,923341288375558291),(36,4504920690064182546995499647860137616835051528),(38,534852968530387157252677181575),(41,9408852906269245415569),(43,2535563674877837189428874150404121),(45,4706053881015717925513014975561873),(56,20892868616212),(57,140203706294431),(63,14362476560),(84,4169135314488306835464),(86,15100510328),(95,72543592862619678067015825),(102,1966192),(105,10537312390),(108,14362329174),(112,1548445),(120,140202833797321),(136,1819516378978664497),(138,10201579544),(139,963856090217570329),(150,8191151593282797183118),(292,594279228977908990835833241735),(302,131957436235919),(403,27716804670),(446,14362574876),(483,8707854109071897624645),(552,47830903529497),(577,1015895),(583,1080987620459790493),(636,6912925703),(696,138554573168812),(847,1603350194404778052),(866,1819512527466643500),(900,1823994134646661126),(940,216192575470772232),(1088,9408879922918737567889),(1143,22952001623),(1152,3383607),(1198,3416405),(1218,59380540506157),(1231,196268329041940),(1232,47830702170129),(1334,27985420365),(1337,423386195406520328),(1346,186922815430681),(1471,1013431426018943096),(1479,140200350449823),(1515,53332152672281),(1523,1148540514217484408),(1527,67),(1544,6912925766),(1565,1148541614803255455),(1586,8191340761509711290510),(1615,1148541615004549240),(1691,153933708468241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2754726 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x35402d8005003d 0x149c2a0815f0036 0x30441ae844108de 0x743ed8bd7105e) (w 0x24066851509f2 0x120c46888bb03ba 0xc00781150056 0x1142009c001001a)) (q (w 0x4c00ac815034e 0x3c08a88bb0056 0x4e000800d0006 0x2a200cc00301e2) (w 0x4444c2401b80c6 0xc2c18887090d8a 0x7745f7805700e2 0xc9a00ec4f90ab2))) (q (q (w 0x4a453986910302 0x14545f780488043 0x8438484270ab2 0x1a7a010c4f917de) (w 0x4841c48351133e 0x106400e802100b2 0x774468801b00fe 0x4c05685270a82)) (q (w 0xd742138003001e 0x45400c80d91822 0x340af8009019a 0x1acc014401b8002) (w 0x15dc12e8039025a 0x20bc26e8073171e 0x2406680e10036 0x4c0ee8527001e)))) (q (q (q (w 0x3408a80190006 0x114039401b8002 0x45c542882f0e46 0x6406c801b06fa) (w 0x3c08a81dd0026 0x4e000800d0006 0x14632809b01a5 0x3c208801f17ce)) (q (w 0x54c05f40198646 0x2c045804702e2 0x132002c0e1000a 0x6400280d306e2) (w 0xdc3ed80151102 0x2f5c2378559105e 0x22ec01584410906 0x231c08a8009019a))) (q (q (w 0x4001800f0026 0x240400b4005801a 0x130425d81c714da 0xd43ac86930d22) (w 0x18c135819f1a6e 0x5e40458c9e8017 0x56070800f0a1a 0x16641b58383005d)) (q (w 0x542808b7f0022 0x14c013800f000e 0xf1c21d40118832 0x1cc4139895d0ae2) (w 0x133c477808b0492 0x1c28684a5193e 0x2dfa003c427001e 0x34c0348007005a))))) (q (q (q (w 0x3c20c801101aa 0x123c2068c3a800f 0x1cc19185990076 0x1c03f800b105e) (w 0x36405688d1019a 0x4c463800501e2 0x4540048003001e 0x1fa003c001001a)) (q (w 0x268426e8323007a 0x1c1be8117105e 0x17dc00280f101b2 0xc0078013118e) (w 0x6000800d022a 0x2272001c00d1142 0x1800f0002 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  intro h11 h20 h27 h28 h32 h36 h42 h44 h46 h50 h52 h58 h59 h64 h80 h96 h106 h114 h124 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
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
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s2754726 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3942,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2042,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z270 u5 5),Z4095,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1242 57),(R u101 Z2307 101),Z3372⟩,⟨Z497,Z1543,Z2462,Z3613⟩,⟨Z734,Z1861,Z2815,Z3827⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3969 u36 36),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1084 21),Z2060,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z334,(R Z4113 u36 36),Z334,Z334⟩,Z1335,(R Z2380 u106 106),Z3447⟩,⟨Z576,(R u96 Z1588 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3696⟩,⟨Z784,(R u101 Z1895 101),Z2856,Z3864⟩⟩,⟨⟨⟨(R Z113 u11 11),Z3998,(R Z113 u11 11),(R Z113 u11 11)⟩,(R u21 Z1141 21),Z2170,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z405 u80 80),Z4148,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u21 Z1461 21),Z2400,Z3521⟩,⟨(R Z617 u80 80),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2695 u84 84) u114 114) u124 124),Z3752⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1939 101),(R Z2909 u128 128),Z3895⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4043,(R u20 Z155 20),(R u20 Z155 20)⟩,Z1182,Z2221,Z3321⟩,⟨⟨(R u42 Z469 42),Z4164,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1520,Z2421,Z3574⟩,⟨Z672,Z1784,Z2768,Z3784⟩,⟨(R u27 Z954 27),(R u101 Z1995 101),(R u121 Z2936 121),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3951,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1065 85),Z2046,(R u57 Z3106 57)⟩,⟨⟨Z287,Z4099,Z287,Z287⟩,(R u121 Z1268 121),(R u101 Z2317 101),Z3401⟩,⟨(R Z509 u106 106),Z1553,(R Z2483 u80 80),Z3649⟩,⟨Z763,Z1867,Z2829,Z3832⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3975,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1105 85),(R u57 (R u42 Z2070 42) 57),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z344,Z4128,Z344,Z344⟩,Z1339,Z2385,Z3463⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),(R Z1605 u91 91),Z2606,Z3712⟩,⟨Z792,(R u101 (R Z1904 u69 69) 101),Z2869,Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4008,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1154,(R (R (R Z2195 u11 11) u44 44) u59 59),(R Z3237 u59 59)⟩,⟨⟨(R u1 Z415 1),Z4152,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1481 85),Z2406,Z3540⟩,⟨Z622,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z3759⟩,⟨(R u20 Z897 20),Z1958,(R u57 Z2924 57),Z3901⟩⟩,⟨⟨⟨Z174,(R Z4047 u124 124),Z174,Z174⟩,(R u20 Z1195 20),Z2258,Z3327⟩,⟨Z473,(R u96 Z1527 96),Z2427,Z3579⟩,⟨(R Z694 u46 46),Z1796,Z2793,Z3791⟩,⟨(R u20 Z990 20),(R u101 Z2000 101),(R u121 Z2940 121),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3956,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1073 85),Z2050,(R u57 Z3118 57)⟩,⟨⟨(R Z298 u69 69),(R Z4104 u36 36),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1294,Z2365,Z3432⟩,⟨Z543,(R u27 Z1570 27),(R (R Z2487 u80 80) u128 128),Z3665⟩,⟨(R Z772 u80 80),(R u37 Z1875 37),Z2838,Z3841⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3979,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1110 85),(R u57 Z2083 57),(R Z3207 u128 128)⟩,⟨⟨Z375,Z4132,Z375,Z375⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2389,Z3475⟩,⟨Z605,(R u96 Z1643 96),(R (R Z2618 u52 52) u59 59),Z3718⟩,⟨(R Z801 u32 32),(R u37 Z1911 37),(R Z2882 u52 52),Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4013,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1159 85),Z2200,(R Z3259 u128 128)⟩,⟨⟨(R u65 Z450 65),(R Z4156 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1496,Z2412,Z3551⟩,⟨Z645,Z1712,(R u101 (R u85 Z2742 85) 101),Z3763⟩,⟨(R u50 Z903 50),(R u37 Z1969 37),(R u57 Z2928 57),Z3909⟩⟩,⟨⟨⟨Z182,Z4083,Z182,Z182⟩,(R u96 Z1217 96),(R (R Z2273 u106 106) u124 124),Z3337⟩,⟨(R u42 Z477 42),Z1533,Z2434,Z3602⟩,⟨(R Z718 u80 80),Z1801,(R Z2801 u114 114),Z3816⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),Z2020,(R u121 Z2944 121),Z3933⟩⟩⟩,⟨⟨⟨⟨Z35,Z3960,Z35,Z35⟩,(R u21 Z1078 21),Z2055,(R u121 Z3138 121)⟩,⟨⟨(R Z326 u5 5),(R Z4109 u36 36),(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R Z1312 u28 28) u58 58),Z2375,Z3437⟩,⟨Z556,(R Z1577 u32 32),(R u50 Z2548 50),Z3690⟩,⟨Z778,(R u101 Z1890 101),Z2849,Z3860⟩⟩,⟨⟨⟨Z88,Z3992,Z88,Z88⟩,(R u21 Z1130 21),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3211⟩,⟨⟨(R Z400 u80 80),Z4137,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R (R Z1444 u84 84) u91 91) u124 124),Z2394,Z3512⟩,⟨(R Z613 u80 80),(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2644,Z3724⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1935 101),Z2889,Z3882⟩⟩,⟨⟨⟨Z141,Z4037,Z141,Z141⟩,(R u85 Z1169 85),Z2217,Z3263⟩,⟨⟨Z462,Z4160,Z462,Z462⟩,Z1510,Z2416,Z3568⟩,⟨Z656,Z1751,(R u50 Z2764 50),Z3778⟩,⟨(R u27 (R u20 Z941 20) 27),(R u101 Z1985 101),(R u121 Z2932 121),Z3914⟩⟩,⟨⟨⟨Z247,Z4090,Z247,Z247⟩,(R u96 Z1228 96),(R u37 Z2290 37),Z3347⟩,⟨Z486,(R u96 Z1539 96),(R (R Z2457 u44 44) u46 46),Z3609⟩,⟨(R Z723 u80 80),Z1814,Z2811,Z3823⟩,⟨(R u21 Z1044 21),Z2031,(R u121 Z3037 121),(R Z3937 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3944,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1060 85),Z2043,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z272 u5 5),Z4096,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u57 Z1245 57),(R u101 Z2310 101),Z3380⟩,⟨Z499,Z1544,Z2463,Z3620⟩,⟨(R Z747 u11 11),Z1864,Z2823,Z3828⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3971,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1085 21),Z2061,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z335,Z4124,Z335,Z335⟩,Z1336,(R Z2381 u106 106),Z3454⟩,⟨(R (R Z586 u11 11) u28 28),(R u96 Z1589 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3707⟩,⟨Z786,(R u101 Z1896 101),Z2859,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4000,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1142 21),(R (R Z2191 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z406,Z4149,Z406,Z406⟩,(R u21 Z1462 21),Z2401,Z3522⟩,⟨Z618,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2699 u84 84) u114 114) u124 124),Z3756⟩,⟨Z883,(R u101 Z1940 101),(R Z2910 u128 128),Z3896⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4044,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u20 Z1188 20),Z2222,Z3322⟩,⟨⟨Z470,(R Z4165 u124 124),Z470,Z470⟩,(R Z1521 u32 32),Z2424,Z3575⟩,⟨Z683,Z1785,(R u50 Z2770 50),Z3786⟩,⟨(R u27 Z956 27),(R u101 Z1997 101),(R u121 Z2937 121),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3952,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1066 85),Z2047,(R u57 Z3111 57)⟩,⟨⟨Z288,Z4100,Z288,Z288⟩,(R u121 Z1271 121),Z2325,Z3408⟩,⟨(R Z510 u106 106),(R u27 Z1565 27),(R (R Z2484 u80 80) u128 128),Z3651⟩,⟨Z764,Z1868,Z2830,Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3976,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1106 85),(R u57 (R u42 Z2074 42) 57),Z3192⟩,⟨⟨(R Z349 u69 69),Z4129,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1340,Z2386,Z3469⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),(R u96 Z1633 96),Z2613,Z3713⟩,⟨Z795,Z1905,Z2875,Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4010,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1156 85),(R (R Z2196 u11 11) u59 59),Z3255⟩,⟨⟨(R Z429 u11 11),Z4153,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u85 Z1487 85),Z2408,Z3545⟩,⟨Z631,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z3760⟩,⟨(R u50 (R u20 Z898 20) 50),(R u37 Z1959 37),(R u57 Z2925 57),Z3905⟩⟩,⟨⟨⟨Z176,Z4048,Z176,Z176⟩,(R u20 Z1201 20),Z2267,Z3328⟩,⟨(R u42 Z474 42),(R u96 Z1529 96),Z2428,Z3591⟩,⟨(R Z697 u46 46),Z1797,Z2794,Z3792⟩,⟨(R u20 Z992 20),Z2009,(R u121 Z2941 121),(R Z3928 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3957,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2051,(R u57 Z3124 57)⟩,⟨⟨Z308,(R Z4105 u36 36),Z308,Z308⟩,Z1305,Z2369,Z3433⟩,⟨Z545,(R u27 Z1571 27),Z2488,Z3668⟩,⟨(R Z773 u80 80),(R u37 Z1879 37),Z2839,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3980,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),(R u121 Z2102 121),(R Z3208 u128 128)⟩,⟨⟨Z377,Z4134,Z377,Z377⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2390,Z3508⟩,⟨Z606,(R u96 (R Z1653 u80 80) 96),Z2641,Z3719⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),(R (R Z2884 u52 52) u64 64),Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4014,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1166 85),Z2209,(R Z3260 u128 128)⟩,⟨⟨Z455,(R Z4157 u124 124),Z455,Z455⟩,Z1500,Z2413,Z3563⟩,⟨Z647,(R u50 (R u42 Z1729 42) 50),(R u101 (R u85 Z2745 85) 101),Z3764⟩,⟨Z926,(R u37 Z1970 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3911⟩⟩,⟨⟨⟨Z185,Z4084,Z185,Z185⟩,(R u96 Z1222 96),(R Z2274 u124 124),Z3339⟩,⟨(R u42 Z478 42),Z1536,Z2435,Z3603⟩,⟨(R Z719 u80 80),Z1808,(R Z2802 u114 114),Z3817⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),Z2021,(R u121 Z2945 121),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3962,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),Z2056,(R u121 Z3143 121)⟩,⟨⟨Z331,(R Z4110 u36 36),Z331,Z331⟩,(R (R Z1314 u28 28) u58 58),(R Z2376 u106 106),Z3439⟩,⟨(R Z559 u91 91),(R u96 Z1582 96),(R u50 Z2551 50),Z3691⟩,⟨Z779,(R u101 Z1891 101),Z2850,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3993 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1131 21),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3226⟩,⟨⟨(R Z401 u80 80),(R Z4138 u124 124),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u21 Z1449 21),Z2395,Z3515⟩,⟨(R Z614 u80 80),(R (R u96 (R Z1657 u80 80) 96) u128 128),Z2645,Z3733⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1936 101),Z2904,Z3883⟩⟩,⟨⟨⟨Z146,(R Z4038 u36 36),Z146,Z146⟩,(R u85 Z1170 85),Z2218,Z3317⟩,⟨⟨(R u42 Z463 42),Z4161,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1517,Z2417,Z3569⟩,⟨(R Z669 u69 69),(R (R Z1763 u106 106) u114 114),(R u50 Z2765 50),Z3780⟩,⟨(R u27 (R u20 Z944 20) 27),(R u101 Z1986 101),(R u121 Z2933 121),(R Z3915 u124 124)⟩⟩,⟨⟨⟨Z258,Z4092,Z258,Z258⟩,(R Z1231 u84 84),(R u37 Z2291 37),Z3351⟩,⟨Z488,(R u96 Z1540 96),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3610⟩,⟨Z724,Z1850,Z2812,Z3824⟩,⟨(R u21 Z1046 21),(R Z2032 u36 36),(R u121 Z3039 121),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3948,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),Z2044,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z284,(R Z4097 u124 124),Z284,Z284⟩,(R u57 (R u27 Z1248 27) 57),(R u101 Z2311 101),Z3384⟩,⟨Z502,Z1545,Z2472,Z3644⟩,⟨(R Z749 u11 11),Z1865,Z2824,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3972,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1103 85),Z2064,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z336,Z4126,Z336,Z336⟩,Z1337,Z2382,Z3456⟩,⟨(R (R Z587 u11 11) u44 44),Z1595,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3708⟩,⟨Z788,(R u101 Z1898 101),Z2862,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4004,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1143 21),(R (R (R Z2193 u11 11) u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4150,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1470,Z2402,Z3524⟩,⟨Z619,(R u37 (R u1 Z1677 1) 37),Z2700,Z3757⟩,⟨(R u20 Z894 20),(R u101 Z1941 101),(R Z2911 u128 128),Z3897⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4045,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u20 Z1189 20),Z2254,Z3323⟩,⟨⟨Z471,(R Z4166 u124 124),Z471,Z471⟩,(R Z1524 u32 32),Z2425,Z3577⟩,⟨Z688,(R Z1787 u36 36),(R u50 Z2771 50),Z3787⟩,⟨(R (R Z983 u84 84) u91 91),(R u101 Z1998 101),(R u121 Z2938 121),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1068 85),Z2048,(R u57 Z3112 57)⟩,⟨⟨Z289,Z4101,Z289,Z289⟩,(R u121 Z1280 121),Z2358,Z3412⟩,⟨Z539,(R u27 Z1566 27),(R (R Z2485 u80 80) u128 128),Z3661⟩,⟨Z765,Z1869,Z2832,Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3977,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1108 85),(R u57 Z2076 57),(R Z3205 u128 128)⟩,⟨⟨(R Z352 u69 69),(R Z4130 u124 124),(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2387,Z3470⟩,⟨(R (R Z591 u28 28) u44 44),(R u96 Z1634 96),(R (R Z2615 u52 52) u59 59),Z3715⟩,⟨(R Z798 u32 32),(R u37 Z1906 37),(R (R Z2880 u52 52) u64 64),Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4011 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),Z2197,Z3257⟩,⟨⟨(R u65 Z434 65),Z4154,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1490 85),Z2409,Z3546⟩,⟨(R Z639 u5 5),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2720 21) 37),Z3761⟩,⟨(R u50 (R u20 Z899 20) 50),(R u37 Z1960 37),(R u57 Z2926 57),(R Z3906 u36 36)⟩⟩,⟨⟨⟨Z178,Z4049,Z178,Z178⟩,(R Z1206 u32 32),(R (R Z2270 u106 106) u124 124),Z3331⟩,⟨(R u42 Z475 42),(R u96 Z1530 96),Z2430,Z3598⟩,⟨Z706,Z1799,Z2795,Z3810⟩,⟨(R u20 Z995 20),Z2011,(R u121 Z2942 121),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3958 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,Z2052,(R u121 Z3132 121)⟩,⟨⟨Z309,(R Z4107 u36 36),Z309,Z309⟩,(R (R Z1310 u28 28) u58 58),Z2370,Z3434⟩,⟨Z547,(R u27 Z1572 27),(R u57 (R u50 Z2490 50) 57),Z3670⟩,⟨(R Z774 u80 80),(R u37 (R Z1888 u5 5) 37),Z2840,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3984,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),(R u121 Z2106 121),Z3209⟩,⟨⟨Z382,Z4135,Z382,Z382⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2391,Z3509⟩,⟨Z607,(R (R u96 Z1654 96) u128 128),Z2642,Z3721⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1933 101),(R (R Z2885 u52 52) u64 64),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4016,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1167 85),Z2211,(R Z3261 u128 128)⟩,⟨⟨Z459,Z4158,Z459,Z459⟩,Z1506,Z2414,Z3564⟩,⟨Z648,(R u42 Z1730 42),(R u101 (R u85 Z2746 85) 101),Z3775⟩,⟨(R (R Z932 u84 84) u114 114),(R u37 Z1972 37),(R u121 Z2930 121),Z3912⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4085,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u96 Z1223 96),Z2276,Z3340⟩,⟨(R u42 Z479 42),(R u96 Z1537 96),Z2444,Z3604⟩,⟨(R Z720 u80 80),Z1809,(R Z2804 u114 114),Z3820⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2025,(R u121 Z2979 121),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3964,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1081 21),Z2057,(R u121 Z3144 121)⟩,⟨⟨Z332,(R (R Z4111 u36 36) u124 124),Z332,Z332⟩,Z1327,(R Z2377 u106 106),Z3445⟩,⟨(R Z564 u91 91),(R u96 Z1583 96),(R u50 Z2560 50),Z3692⟩,⟨Z781,(R u101 Z1892 101),Z2852,Z3862⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3994 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1133 21),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3227⟩,⟨⟨(R Z403 u80 80),Z4139,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u21 Z1452 21),Z2398,Z3517⟩,⟨Z615,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2646,Z3735⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1937 101),(R Z2906 u128 128),Z3885⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4040,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u85 Z1171 85),Z2219,Z3318⟩,⟨⟨Z465,(R Z4162 u124 124),Z465,Z465⟩,Z1518,Z2418,Z3570⟩,⟨(R Z670 u69 69),Z1765,(R u50 Z2766 50),Z3782⟩,⟨(R u27 (R u20 Z945 20) 27),(R u101 Z1987 101),(R u121 Z2934 121),Z3916⟩⟩,⟨⟨⟨Z261,Z4093,Z261,Z261⟩,Z1235,(R Z2299 u46 46),Z3352⟩,⟨Z491,(R u96 Z1541 96),(R (R Z2460 u44 44) u64 64),Z3611⟩,⟨Z727,Z1852,Z2813,Z3825⟩,⟨(R u21 Z1049 21),(R Z2033 u36 36),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3949 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1064 85),Z2045,Z3105⟩,⟨⟨Z285,(R Z4098 u124 124),Z285,Z285⟩,(R u57 (R u27 Z1251 27) 57),(R u101 Z2313 101),Z3399⟩,⟨(R Z507 u106 106),Z1546,(R Z2482 u128 128),Z3645⟩,⟨Z761,Z1866,Z2826,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3974,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1104 85),(R u57 (R u42 Z2067 42) 57),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z343,Z4127,Z343,Z343⟩,Z1338,Z2383,Z3458⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z1599,Z2594,Z3710⟩,⟨Z790,(R u101 Z1901 101),Z2863,Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4007,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),(R (R (R Z2194 u11 11) u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z414 1),(R Z4151 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1475 85),Z2404,Z3525⟩,⟨Z621,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37),Z3758⟩,⟨(R u50 (R u20 Z896 20) 50),Z1957,(R u57 Z2923 57),Z3899⟩⟩,⟨⟨⟨Z172,Z4046,Z172,Z172⟩,(R u20 Z1194 20),Z2256,Z3325⟩,⟨⟨(R u42 Z472 42),Z4167,(R u42 Z472 42),(R u42 Z472 42)⟩,(R Z1526 u32 32),Z2426,Z3578⟩,⟨(R Z693 u46 46),(R Z1788 u36 36),Z2777,Z3789⟩,⟨(R (R Z986 u84 84) u91 91),(R u101 Z1999 101),(R u121 Z2939 121),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1069 85),Z2049,(R u57 Z3117 57)⟩,⟨⟨Z291,Z4102,Z291,Z291⟩,Z1288,Z2359,Z3415⟩,⟨Z542,Z1569,(R (R Z2486 u80 80) u128 128),Z3663⟩,⟨(R Z771 u80 80),Z1870,Z2837,Z3840⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3978 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),(R u57 Z2080 57),(R Z3206 u128 128)⟩,⟨⟨Z353,Z4131,Z353,Z353⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2388,Z3472⟩,⟨Z594,(R u96 Z1637 96),(R (R Z2616 u52 52) u59 59),Z3716⟩,⟨(R Z800 u32 32),(R u37 Z1908 37),(R (R Z2881 u52 52) u64 64),Z3877⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4012 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1158 85),Z2198,(R Z3258 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4155,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1493 85),Z2411,Z3550⟩,⟨(R Z640 u5 5),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z3762⟩,⟨(R u50 Z901 50),(R u37 Z1961 37),(R u57 Z2927 57),Z3908⟩⟩,⟨⟨⟨Z180,(R Z4080 u36 36),Z180,Z180⟩,(R u96 Z1216 96),(R (R Z2272 u106 106) u124 124),Z3333⟩,⟨Z476,Z1532,Z2432,Z3601⟩,⟨Z715,Z1800,Z2799,Z3811⟩,⟨(R u20 Z1001 20),Z2019,(R u121 Z2943 121),Z3931⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3959,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1077 21),Z2054,(R u121 Z3137 121)⟩,⟨⟨Z318,(R Z4108 u36 36),Z318,Z318⟩,(R (R Z1311 u28 28) u58 58),Z2371,Z3436⟩,⟨Z551,Z1573,(R u50 Z2547 50),Z3689⟩,⟨(R Z775 u80 80),(R u101 Z1889 101),Z2841,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),(R Z3210 u128 128)⟩,⟨⟨Z389,Z4136,Z389,Z389⟩,(R u96 Z1432 96),Z2392,Z3510⟩,⟨(R Z612 u80 80),(R (R u96 (R Z1655 u80 80) 96) u128 128),Z2643,Z3722⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1934 101),Z2888,Z3881⟩⟩,⟨⟨⟨Z139,Z4036,Z139,Z139⟩,(R u85 Z1168 85),Z2214,(R Z3262 u128 128)⟩,⟨⟨Z460,Z4159,Z460,Z460⟩,Z1507,Z2415,Z3566⟩,⟨Z650,(R u50 (R u42 Z1732 42) 50),Z2753,Z3776⟩,⟨Z936,(R u37 Z1973 37),(R u121 Z2931 121),Z3913⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4086,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1224,(R u37 Z2287 37),Z3341⟩,⟨Z480,(R u96 Z1538 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3608⟩,⟨(R Z721 u80 80),Z1811,Z2806,Z3821⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2026,(R u121 Z3036 121),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3968,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1083 21),Z2058,Z3158⟩,⟨⟨Z333,(R Z4112 u36 36),Z333,Z333⟩,Z1333,(R Z2378 u106 106),Z3446⟩,⟨Z565,(R u96 Z1587 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3694⟩,⟨Z782,(R u101 Z1894 101),Z2855,Z3863⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3997,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1140 21),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3231⟩,⟨⟨(R Z404 u80 80),Z4140,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u21 Z1456 21),Z2399,Z3519⟩,⟨(R Z616 u80 80),Z1659,Z2679,Z3739⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1938 101),(R Z2907 u128 128),Z3886⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4041,(R u20 Z149 20),(R u20 Z149 20)⟩,Z1180,Z2220,Z3319⟩,⟨⟨(R u42 Z466 42),Z4163,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1519,Z2420,Z3572⟩,⟨Z671,Z1782,Z2767,Z3783⟩,⟨(R u20 Z946 20),(R u101 Z1988 101),(R u121 Z2935 121),Z3917⟩⟩,⟨⟨⟨Z262,Z4094,Z262,Z262⟩,(R u57 (R u27 Z1239 27) 57),(R u101 Z2304 101),Z3359⟩,⟨Z496,(R u96 Z1542 96),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3612⟩,⟨Z732,Z1854,Z2814,Z3826⟩,⟨(R u21 Z1050 21),(R Z2034 u36 36),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3940⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
