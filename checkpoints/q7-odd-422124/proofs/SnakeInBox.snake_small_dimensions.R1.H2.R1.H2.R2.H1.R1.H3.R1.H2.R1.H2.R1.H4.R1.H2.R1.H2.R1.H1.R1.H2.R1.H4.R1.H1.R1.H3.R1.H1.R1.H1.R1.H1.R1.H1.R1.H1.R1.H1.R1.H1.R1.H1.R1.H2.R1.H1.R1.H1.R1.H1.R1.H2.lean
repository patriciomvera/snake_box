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
private def s2754799 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 9002857885867424759956) (lf 1013431976714764496) (lf 3490145)) (node (lf 1204243) (lf 12752224432) (lf 140203907735783) (lf 139647641436176)) (node (lf 990895282651873420) (lf 15906480269) (lf 135256306680024) (lf 13087703092)) (node (lf 1925295) (lf 123709622509721) (lf 3490077) (lf 1925295))) (node (node (lf 13221568645) (lf 8254906427) (lf 1612345298024710182) (lf 3244397)) (node (lf 3556974613) (lf 1630279) (lf 13577312605488510795824) (lf 139648178307096)) (node (lf 53328528793617) (lf 62128917192783) (lf 17114816731) (lf 15435874371)) (node (lf 3288719399) (lf 123709890977949) (lf 3309867) (lf 3288719399))) (node (node (lf 1677860873) (lf 12685107357) (lf 893035) (lf 3252619)) (node (lf 118207768879239) (lf 119311039013063) (lf 811059) (lf 10603749406)) (node (lf 1351717) (lf 8855378520966094717072) (lf 1720444884832075870) (lf 16913072252)) (node (lf 8781505959783715618958) (lf 53332689936415) (lf 3277117) (lf 8781505959783715618958))) (node (node (lf 918828892453707908) (lf 8523341871) (lf 110016824881924623630434348) (lf 3506559)) (node (lf 50029859676187) (lf 1695939) (lf 1859763) (lf 14362001443)) (node (lf 6912598055) (lf 188022797295698) (lf 3293443) (lf 15772467302)) (node (lf 434227) (lf 140202833862815) (lf 3490133) (lf 434227)))) (node (node (node (lf 1597573) (lf 170428463464486) (lf 123709823844560) (lf 3391845)) (node (lf 12013756563) (lf 565315) (lf 140203907735727) (lf 10939990040)) (node (lf 10551960982613844549658) (lf 6375989319) (lf 135255501242552) (lf 126455917625396)) (node (lf 7315267629) (lf 15101272265) (lf 3490079) (lf 7315267629))) (node (node (lf 4765048839) (lf 12550824091) (lf 131407143297191) (lf 3375473)) (node (lf 86321931657363) (lf 12027736546106338197510) (lf 132507192107185) (lf 10469531676)) (node (lf 53328528744465) (lf 132505178595529) (lf 208915598884972) (lf 16107044931)) (node (lf 7449468967) (lf 139103322218653) (lf 3391797) (lf 7449468967))) (node (node (lf 110511187370119) (lf 12685058205) (lf 1941739) (lf 3375485)) (node (lf 1253401) (lf 128107132035209) (lf 2056437) (lf 123155906297886)) (node (lf 434213) (lf 679955) (lf 14093884496544365527102) (lf 14362173526)) (node (lf 3288702993) (lf 69825364418639) (lf 3211591) (lf 3288702993))) (node (node (lf 87420906365063) (lf 17114325179) (lf 139104127393965) (lf 86871082516496)) (node (lf 120407194837147) (lf 1925339) (lf 2007221) (lf 15435874339)) (node (lf 2617548809) (lf 122610110881991) (lf 3449251) (lf 16107044971)) (node (lf 12550840499) (lf 122609976598687) (lf 3424599) (lf 12550840499)))) (node (node (node (lf 1335443) (lf 170428463464486) (lf 7315431461) (lf 3539301)) (node (lf 1677893651) (lf 1614019) (lf 9372026984762365821102) (lf 13423018008)) (node (lf 855771350710796430) (lf 16040730831) (lf 8389615707) (lf 138550545711156)) (node (lf 12685025453) (lf 12765696389844703002650) (lf 3375401) (lf 12685025453))) (node (node (lf 13355786375) (lf 68723570860085) (lf 9076843046387410583718) (lf 3482023)) (node (lf 99516339658901) (lf 118210990497927) (lf 1085498367919587536) (lf 126454307012636)) (node (lf 303139) (lf 123709085556937) (lf 208915598770236) (lf 17046683715)) (node (lf 11879702671) (lf 1826911) (lf 3522869) (lf 11879702671))) (node (node (lf 110511187435657) (lf 16980091037) (lf 1941613) (lf 3473789)) (node (lf 153933305774088) (lf 8560262138234951729288) (lf 2056439) (lf 138549069316126)) (node (lf 94569074278532) (lf 14430134419) (lf 1148555359906676926) (lf 139652339056726)) (node (lf 11879702673) (lf 123710025195735) (lf 3195211) (lf 11879702673))) (node (node (lf 1187857) (lf 1144019321196232862) (lf 1957999) (lf 13087408144)) (node (lf 981886983818403986) (lf 14027432133) (lf 2023639) (lf 1925283)) (node (lf 162730942447624) (lf 9076798002144061571270) (lf 3178761) (lf 17046683755)) (node (lf 33538661834773) (lf 1843297) (lf 3440987) (lf 33538661834773)))) (node (node (node (lf 4630585349) (lf 1515673) (lf 195720318058532) (lf 3457383)) (node (lf 29139004497941) (lf 1613893) (lf 62129856946225) (lf 10201423896)) (node (lf 18144022470673) (lf 14966972559) (lf 8255135803) (lf 14362001475)) (node (lf 15906349229) (lf 14698569883) (lf 3522857) (lf 15906349229))) (node (node (lf 13356032135) (lf 68723570745373) (lf 132506789404873) (lf 3391859)) (node (lf 87421443301523) (lf 127008023044231) (lf 1007715) (lf 138548935098396)) (node (lf 1351843) (lf 132506252353737) (lf 1139548160517701820) (lf 15436677222)) (node (lf 16040452263) (lf 53332690001999) (lf 3473719) (lf 16040452263))) (node (node (lf 42333143965709) (lf 1564735) (lf 68727060930637) (lf 3383707)) (node (lf 972878684850667656) (lf 1695949) (lf 2056419) (lf 1335363)) (node (lf 6912598055) (lf 186922480205844) (lf 3187075) (lf 131956428636256)) (node (lf 132503030833297) (lf 140202833862871) (lf 3375445) (lf 132503030833297))) (node (node (lf 936828446616682632) (lf 12685090993) (lf 69826572574799) (lf 126453501706256)) (node (lf 10478020867438799962132) (lf 14832738501) (lf 16577798361) (lf 16912769148)) (node (lf 1532077) (lf 9076798002144061472918) (lf 3473689) (lf 139654889193596)) (node (lf 11363464594523139899412) (lf 1585320401457250336) (lf 3375457) (lf 11363464594523139899412))))) (node (node (node (node (lf 1106053) (lf 9002839869819446395028) (lf 123709958095064) (lf 3514795)) (node (lf 10134659219) (lf 12752191664) (lf 132507192058063) (lf 85772107743256)) (node (lf 990895282651824268) (lf 1695823) (lf 135256306679992) (lf 13423247412)) (node (lf 1532067) (lf 14564384969) (lf 3522845) (lf 1532067))) (node (node (lf 11074183301) (lf 12819341499) (lf 1612349146650951718) (lf 3342701)) (node (lf 1946329093) (lf 56630687948871) (lf 1657386792661942320) (lf 86871887822876)) (node (lf 18143888220177) (lf 62128917192781) (lf 17114816699) (lf 15436636262)) (node (lf 4228259887) (lf 139103053766813) (lf 3326251) (lf 4228259887))) (node (node (lf 9739988966106397196292) (lf 16980091067) (lf 909419) (lf 3449251)) (node (lf 118208171532423) (lf 128107132035271) (lf 679987) (lf 13087522846)) (node (lf 3557138469) (lf 1728595) (lf 1720444884832075838) (lf 17047289982)) (node (lf 1450033) (lf 69825498701855) (lf 3211583) (lf 1450033))) (node (node (lf 1171471) (lf 8523341855) (lf 139104396091597) (lf 3539327)) (node (lf 10404224882845128286226) (lf 1794255) (lf 1728691) (lf 14362632278)) (node (lf 6912532487) (lf 188022327492678) (lf 3326211) (lf 131956831289446)) (node (lf 3959857203) (lf 140202699612375) (lf 3539285) (lf 3959857203)))) (node (node (node (lf 1204359) (lf 20804255794) (lf 1859683) (lf 3424613)) (node (lf 14161240211) (lf 581699) (lf 140203773452495) (lf 98966247473176)) (node (lf 10551960982613844549646) (lf 7449731143) (lf 134155989614776) (lf 12080472116)) (node (lf 4094009381) (lf 15101272217) (lf 3522847) (lf 4094009381))) (node (node (lf 9597689991) (lf 16845856923) (lf 9076870068535266394310) (lf 3408241)) (node (lf 99516071190675) (lf 118211393167559) (lf 132507192074449) (lf 13423050780)) (node (lf 10625473221738958618640) (lf 132506252353743) (lf 1711436586065690684) (lf 16107724912)) (node (lf 7449600047) (lf 139103053652125) (lf 3424565) (lf 7449600047))) (node (node (lf 84122371432581) (lf 16980091061) (lf 1958123) (lf 3391869)) (node (lf 18143619751945) (lf 8560262142083443769540) (lf 2007267) (lf 126454441230366)) (node (lf 303109) (lf 6107619411) (lf 1148555360443678942) (lf 15772336214)) (node (lf 7583703085) (lf 52232641437727) (lf 3227975) (lf 7583703085))) (node (node (lf 96217938927759) (lf 12819226783) (lf 1135039063399416012) (lf 10939924496)) (node (lf 102814874558611) (lf 1053962173398220994) (lf 16980549813) (lf 15436374118)) (node (lf 3288653833) (lf 122610110881943) (lf 3514795) (lf 16108052592)) (node (lf 12148170899) (lf 140202699579551) (lf 3473751) (lf 12148170899)))) (node (node (node (lf 1597587) (lf 12416622745) (lf 195720318304324) (lf 3359079)) (node (lf 1946329107) (lf 1630403) (lf 9372022478413690945710) (lf 117657945423896)) (node (lf 999903581552459918) (lf 14966972615) (lf 8389615675) (lf 139650057355316)) (node (lf 15906250925) (lf 14967087323) (lf 3408169) (lf 15906250925))) (node (node (lf 13355835527) (lf 33538661785629) (lf 9076870068535266164902) (lf 3506545)) (node (lf 99516071190661) (lf 127007083520135) (lf 1085498367919587504) (lf 10469859356)) (node (lf 319523) (lf 132505178579145) (lf 1139548161054703836) (lf 17047249022)) (node (lf 16040468655) (lf 53332690034775) (lf 3359031) (lf 16040468655))) (node (node (lf 684626317392527492) (lf 103915996946589) (lf 8389533805) (lf 3506557)) (node (lf 153933775577096) (lf 8560262142083443769480) (lf 2023651) (lf 139648580960286)) (node (lf 98967120789636) (lf 22817685572) (lf 1148553160883421374) (lf 126458870415456)) (node (lf 16174686383) (lf 140202833862875) (lf 3244363) (lf 16174686383))) (node (node (lf 97316511015049) (lf 12819341497) (lf 69826572574823) (lf 13422952464)) (node (lf 981886983952621714) (lf 14832771277) (lf 17114783975) (lf 16107044899)) (node (lf 162730942431240) (lf 8191327264458147414166) (lf 3375385) (lf 17047576702)) (node (lf 1387141674136125476) (lf 193520556818512) (lf 3490139) (lf 1387141674136125476)))) (node (node (node (lf 2483200005) (lf 4228358203) (lf 1892455) (lf 3506535)) (node (lf 1946361877) (lf 630853) (lf 1657386792662171728) (lf 15771828248)) (node (lf 53328528793629) (lf 16040714383) (lf 17114833147) (lf 14362894422)) (node (lf 15906218125) (lf 16846119067) (lf 3162411) (lf 15906218125))) (node (node (lf 1122313) (lf 11658617006051033448476) (lf 15638257865) (lf 3424627)) (node (lf 118207768879251) (lf 7896134315035445444742) (lf 1007699) (lf 139648446742556)) (node (lf 1368227) (lf 123709085524113) (lf 1139544861982818492) (lf 1638507)) (node (lf 12819226767) (lf 69825498701911) (lf 3506487) (lf 12819226767))) (node (node (lf 86321394720901) (lf 4228341791) (lf 68727060930605) (lf 3408255)) (node (lf 972878684850651272) (lf 1679555) (lf 2056403) (lf 1597603)) (node (lf 319495) (lf 22817570836) (lf 3195139) (lf 138553498501216)) (node (lf 16174686353) (lf 123710025162911) (lf 3391829) (lf 16174686353))) (node (node (lf 936845489248256140) (lf 104466222612656) (lf 69826438291535) (lf 15771762704)) (node (lf 10478020867438799912972) (lf 15906480325) (lf 16577798329) (lf 17046683683)) (node (lf 1925293) (lf 9076798001593970114710) (lf 3490073) (lf 1925293)) (node (lf 1387141674136010772) (lf 1585320401457250336) (lf 3408225) (lf 1387141674136010772))))) (node (node (node (node (lf 1204357) (lf 9002857885867424645268) (lf 123709958095056) (lf 3539297)) (node (lf 10403094675) (lf 12617973936) (lf 132507192058031) (lf 86871619387416)) (node (lf 1302559) (lf 5436465223) (lf 135256306548920) (lf 117659824472116)) (node (lf 1053944579064430754) (lf 119311441666201) (lf 3408159) (lf 1053944579064430754))) (node (node (lf 13221666949) (lf 12685107355) (lf 131407277777095) (lf 3285391)) (node (lf 3557007381) (lf 56630687883271) (lf 1657386792527724592) (lf 10940022812)) (node (lf 53328528777241) (lf 62128917192721) (lf 2072701) (lf 1925187)) (node (lf 7449485359) (lf 139103322218701) (lf 3178801) (lf 7449485359))) (node (node (lf 84122371432583) (lf 139100906021021) (lf 876643) (lf 3187075)) (node (lf 711652314142883974) (lf 119310502125705) (lf 1666398938913718322) (lf 13423067166)) (node (lf 368677) (lf 712787) (lf 1720444884831944766) (lf 123159664394326)) (node (lf 3288719377) (lf 69825364451415) (lf 3277119) (lf 3288719377))) (node (node (lf 25840603766799) (lf 11732696719070832476190) (lf 139104396091565) (lf 83572547584016)) (node (lf 87421711769747) (lf 1925327) (lf 9224480056518695862450) (lf 15033172003)) (node (lf 95668720124038) (lf 188022797295686) (lf 3350935) (lf 138553901154406)) (node (lf 483379) (lf 122610245099679) (lf 3359063) (lf 483379)))) (node (node (node (lf 1335431) (lf 20804157478) (lf 843875) (lf 3457381)) (node (lf 1220629) (lf 680003) (lf 140203773452463) (lf 10201096216)) (node (lf 105014032031895) (lf 14027448519) (lf 2056315) (lf 15772057652)) (node (lf 7315365933) (lf 14564270233) (lf 3211553) (lf 7315365933))) (node (node (lf 10134560903) (lf 9224227824150620029082) (lf 9076870068535266394278) (lf 3441009)) (node (lf 99516339626131) (lf 127007486189767) (lf 132507192074417) (lf 117658213859356)) (node (lf 10625756950164884652048) (lf 123709085573265) (lf 208915598884924) (lf 16912449603)) (node (lf 11879702695) (lf 1008927827197264028) (lf 3473717) (lf 11879702695))) (node (node (lf 110510650499205) (lf 12684992669) (lf 1925347) (lf 3416479)) (node (lf 1261025489527668744) (lf 7969930299079227113608) (lf 2007251) (lf 15771877406)) (node (lf 3557072901) (lf 5839151123) (lf 1148555360443678910) (lf 131955757547606)) (node (lf 7583703057) (lf 69825364418591) (lf 3342663) (lf 7583703057))) (node (node (lf 113810124972175) (lf 17114325167) (lf 1080994218401956012) (lf 98965710602256)) (node (lf 102815008776339) (lf 1679437) (lf 2089207) (lf 1925155)) (node (lf 162730942447652) (lf 119311441649815) (lf 3547567) (lf 16912449643)) (node (lf 837768498751226002) (lf 8265145767599913156766) (lf 3490135) (lf 837768498751226002)))) (node (node (node (lf 873787397950718084) (lf 1515701) (lf 195720318304292) (lf 3408231)) (node (lf 3556941843) (lf 1728707) (lf 1974385) (lf 123155503644696)) (node (lf 999903581552427150) (lf 16040714439) (lf 8523833435) (lf 1638467)) (node (lf 12684992677) (lf 14832853147) (lf 3424553) (lf 12684992677))) (node (node (lf 11208417415) (lf 68723570810925) (lf 9076870067985174806694) (lf 3539313)) (node (lf 99516339626117) (lf 127008023109831) (lf 1085498367650955440) (lf 15771861020)) (node (lf 417827) (lf 132506252353741) (lf 1139548161054703804) (lf 14362935382)) (node (lf 12819226791) (lf 69825498701915) (lf 3408183) (lf 12819226791))) (node (node (lf 900799099506311300) (lf 139100905971885) (lf 7584194637) (lf 3539325)) (node (lf 1261025489527668744) (lf 8560262142083443753096) (lf 2023635) (lf 12080021539)) (node (lf 1368103) (lf 22817685524) (lf 9408965512754617893054) (lf 15033262176)) (node (lf 11879686289) (lf 123710025195679) (lf 3293515) (lf 11879686289))) (node (node (lf 114910844559497) (lf 12819341489) (lf 62129856897103) (lf 117657408552976)) (node (lf 1286173) (lf 15906513101) (lf 17114783959) (lf 16107462768)) (node (lf 10994736881380318609442) (lf 9076798002144061571222) (lf 3408153) (lf 138554572243056)) (node (lf 1387141674136125460) (lf 1585320401457250336) (lf 3211615) (lf 1387141674136125460)))) (node (node (node (lf 10000343173) (lf 4094124083) (lf 1612349146651181126) (lf 3539303)) (node (lf 29138736029701) (lf 565253) (lf 1657386792662171696) (lf 131951596797976)) (node (lf 18144022437905) (lf 8781650092566125265038) (lf 16980599003) (lf 15033172035)) (node (lf 8707709976289488437388) (lf 9224371956933029675162) (lf 3244331) (lf 8707709976289488437388))) (node (node (lf 1677795335) (lf 11658900734477227884572) (lf 16175145161) (lf 3506547)) (node (lf 87421443301511) (lf 8486430125394151096454) (lf 1007667) (lf 10940039198)) (node (lf 1466531) (lf 132505178546321) (lf 2089087) (lf 1925320)) (node (lf 16040583343) (lf 53332690001951) (lf 3522871) (lf 16040583343))) (node (node (lf 95118293082253) (lf 8523341883) (lf 8389501005) (lf 3441023)) (node (lf 1269787) (lf 1794253) (lf 2056371) (lf 1638435)) (node (lf 843815) (lf 1761367) (lf 3227907) (lf 139653010145376)) (node (lf 1080961229026328720) (lf 140202833862863) (lf 3424597) (lf 1080961229026328720))) (node (node (lf 936845489248256136) (lf 104466222612656) (lf 69826438291503) (lf 131951059927056)) (node (lf 846763051944411276) (lf 15906611405) (lf 16443580601) (lf 17046986878)) (node (lf 1433763) (lf 123709622509769) (lf 3522841) (lf 1433763)) (node (lf 6936804533563976614036) (lf 193520556703776) (lf 3440993) (lf 6936804533563976614036))))) (node (node (node (node (lf 1335429) (lf 4228276263) (lf 123709958062288) (lf 3375461)) (node (lf 10403111059) (lf 1597507) (lf 140203907735759) (lf 10200834072)) (node (lf 52231030448159) (lf 7449747535) (lf 1108019664322756792) (lf 123157382692916)) (node (lf 1417261) (lf 14564384921) (lf 3440927) (lf 1417261))) (node (node (lf 4764803079) (lf 12819325083) (lf 128108608413863) (lf 3342703)) (node (lf 3556941829) (lf 12027664488512300269574) (lf 132507192107241) (lf 98966515908636)) (node (lf 53328528777233) (lf 123709085573321) (lf 68727732019261) (lf 1597547)) (node (lf 4228243495) (lf 123709890863261) (lf 3375413) (lf 4228243495))) (node (node (lf 110510650499207) (lf 12685058221) (lf 1007723) (lf 3219847)) (node (lf 963857191810515078) (lf 128106595147913) (lf 2023669) (lf 117658348077086)) (node (lf 3557072901) (lf 745555) (lf 1720444884026638398) (lf 126458199326806)) (node (lf 7583703087) (lf 52232909938719) (lf 3547567) (lf 7583703087))) (node (node (lf 43432789811215) (lf 12819325087) (lf 132507057627309) (lf 85771570872336)) (node (lf 102815008792731) (lf 1794243) (lf 2072821) (lf 15033720928)) (node (lf 3288653861) (lf 1540282755446358086) (lf 3416479) (lf 139653412798566)) (node (lf 417811) (lf 140202699579599) (lf 3408215) (lf 417811)))) (node (node (node (lf 1597575) (lf 20804255782) (lf 7315677253) (lf 3506533)) (node (lf 29138736029715) (lf 811075) (lf 8855513644349823500462) (lf 13087473688)) (node (lf 122606218076311) (lf 14966989007) (lf 8523849851) (lf 131953475846196)) (node (lf 11879686309) (lf 1008925627905540248) (lf 3244321) (lf 11879686309))) (node (node (lf 11208302727) (lf 1548349) (lf 8781695141208057757862) (lf 3457393)) (node (lf 86321931657349) (lf 127008023060679) (lf 132507057856689) (lf 123155772080156)) (node (lf 1335331) (lf 132505178595473) (lf 1711436586065690684) (lf 16913031292)) (node (lf 12819243183) (lf 1135028616763637916) (lf 3506485) (lf 12819243183))) (node (node (lf 110511187370117) (lf 16980091053) (lf 2056427) (lf 3441021)) (node (lf 153933775577108) (lf 8560226109437932765320) (lf 2007219) (lf 131951999451166)) (node (lf 99517413499013) (lf 14698602707) (lf 1148555360443547838) (lf 138552827412566)) (node (lf 11216124826914795126800) (lf 105785658223678075989245982) (lf 3162443) (lf 11216124826914795126800))) (node (node (lf 927837191354310790) (lf 17114325151) (lf 1135037413930401964) (lf 9664225296)) (node (lf 981871590655615122) (lf 7315497029) (lf 2023655) (lf 1335403)) (node (lf 162730271342600) (lf 122609976533143) (lf 3383707) (lf 16913358972)) (node (lf 1482805) (lf 9371954918371161129118) (lf 3539287) (lf 1482805)))) (node (node (node (lf 1409359877) (lf 12416622745) (lf 195719646969892) (lf 3424615)) (node (lf 15944596496389) (lf 1859779) (lf 62129856946257) (lf 126454038577176)) (node (lf 18144022470681) (lf 16040845519) (lf 8523833403) (lf 1638595)) (node (lf 15906218149) (lf 14967070875) (lf 3457321) (lf 15906218149))) (node (node (lf 13355901063) (lf 68723570810909) (lf 16175145191) (lf 3359091)) (node (lf 702645114753925252) (lf 118211393151111) (lf 1085497268139327664) (lf 131951865233436)) (node (lf 811043) (lf 132505178579089) (lf 1139548161054572732) (lf 15034024032)) (node (lf 11745419407) (lf 53332690034719) (lf 3424567) (lf 11745419407))) (node (node (lf 24740957921293) (lf 139100905906333) (lf 7584194605) (lf 3359103)) (node (lf 972878684850667668) (lf 12175328519692063703106) (lf 2023603) (lf 12080930868)) (node (lf 385063) (lf 186922480205844) (lf 3162371) (lf 15772418144)) (node (lf 16174686381) (lf 123710025162959) (lf 3342667) (lf 16174686381))) (node (node (lf 792713258540826760) (lf 12819308721) (lf 62129856897071) (lf 123154966773776)) (node (lf 33537051025429) (lf 14027432077) (lf 16577781975) (lf 16912449571)) (node (lf 1433773) (lf 9076770979996205891734) (lf 3424537) (lf 139654083887216)) (node (lf 1387137825643986964) (lf 193520556818464) (lf 3318163) (lf 1387137825643986964)))) (node (node (node (lf 11074084997) (lf 8254890043) (lf 1612349146651181094) (lf 3178861)) (node (lf 1677893637) (lf 112163408068740) (lf 13577312605488510795824) (lf 138548666662936)) (node (lf 53328528793625) (lf 1712209) (lf 16980598971) (lf 15033983072)) (node (lf 1433647) (lf 139103322218715) (lf 3260715) (lf 1433647))) (node (node (lf 1677795333) (lf 12685107381) (lf 131957033582792) (lf 3539315)) (node (lf 118208171548823) (lf 8486466157489704943750) (lf 811091) (lf 98966650126366)) (node (lf 1859747) (lf 132506252353681) (lf 69826438225983) (lf 16107765872)) (node (lf 16040452239) (lf 69825498701903) (lf 3178813) (lf 16040452239))) (node (node (lf 112710479126669) (lf 4228243487) (lf 8389500973) (lf 3473791)) (node (lf 32437673631771) (lf 1925325) (lf 1859795) (lf 1638563)) (node (lf 6912532487) (lf 1540282755446358086) (lf 3252619) (lf 15435915366)) (node (lf 1466419) (lf 123710025097375) (lf 3473749) (lf 1466419))) (node (node (lf 936845489248239752) (lf 12752224440) (lf 110620845065368920025317422) (lf 138548129792016)) (node (lf 990895282651873428) (lf 14832738445) (lf 15638143161) (lf 12080144436)) (node (lf 1532079) (lf 15101272279) (lf 3293467) (lf 1532079)) (node (lf 9002857885867424759972) (lf 1013431976714764496) (lf 3473761) (lf 9002857885867424759972))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15de2bb86430bf9 0x28406785fd87ee 0x7f426782048ef7 0x2d40a7825303fb) (w 0x94e2878544829f 0xd141b0477d84c6 0x9a413681848eff 0x1e0e25d85448f03)) (q (w 0x14e23c2c64d0c11 0x7d229cc53b0992 0x80229dc1e10142 0x1e2612487878426) (w 0x1e2e27a83e706e1 0x16ca3c6c6590bc9 0x1e462b9878f8cb2 0x2840f080cf0416))) (q (q (w 0x1e561e1877c8f27 0x17ec3cbc64d0c95 0xfdc3cdc5290f33 0x9840ab82088f3b) (w 0x15742af859d02ea 0x1384216479f8002 0x11cc2a147a189ae 0x135426d854a8f47)) (q (w 0x1e9e3c685728f4b 0x16ec2a284bd0415 0x17b42b4856b0cba 0xf5417547a98bd2) (w 0x130c1b047ab87be 0x1ebe0f0820a8f5b 0xdd23d8c34506a9 0x1ed605f87b389ea)))) (q (q (q (w 0x19243dbc6590cad 0x1eee29685450f73 0x523dec50f079a 0xd8a3dfc0b9017a) (w 0x1ea41b047c1868a 0xde23e1c345079a 0xaac1b9c37309aa 0x1e5c315437987ae)) (q (w 0x1f1e24d85290f8b 0x6123e4c09903e9 0x1cda133c26704d6 0x1a523e5c38d0716) (w 0x1f363e586910712 0x17623e7c51b0a6d 0x1de23e8c5e50cb2 0x141426884ed0a6a))) (q (q (w 0x1d0c21e87768fa7 0x1f56282850b09da 0x142e28584c70a11 0x1f3a3ebc6470ba1) (w 0x17e23ecc24b09d6 0x1f7632b87db8cb2 0x18de2b786370989 0x14023efc4e70a01)) (q (w 0x1cdc3f0c4ef0876 0x190c2d547e38ea6 0x1f9e137854e8fcb 0x1fa630c86310bd5) (w 0x176a3f5c78f0b4d 0x1fbe2fd87ed8c9a 0x18023edc7db0bc9 0x139c28246018c06))))) (q (q (q (q (w 0x1fce32185dc8fe3 0x15023fac3db06e9 0x146c29a47f78976 0x1fee32c86488ff3) (w 0x8023fec43d0a15 0xe3438147ff89ae 0x200e2d982089003 0x1d42402c1e103ed)) (q (w 0x1414403c4ed09e2 0x202e32c86289013 0x203627484e70e21 0x18aa2c0c56b0b01) (w 0x17dc2ea480f8c9a 0x20460ba82d70b42 0x1cd4409c4f10a09 0x205e2748702902b))) (q (q (w 0xa0a40cc1eb0401 0x15942d1481b84de 0x147c0c245a382ea 0x1ed61f587b4903b) (w 0xbc616882f105a5 0x16a240fc18f0309 0x118c29c48218c9a 0x180c2d748238756)) (q (w 0x7dc413c5e1104b 0x1cd2415c3571053 0x177a416c38d070e 0x105c1ab860d0c62) (w 0x20c630185e0905f 0x14e2419c4ed0a05 0x64c0c2483588a2 0x20e61ed8372906f)))) (q (q (q (w 0x181c41dc6590c25 0x20fe28a8544907b 0x5d2420c3a305d5 0x13b428245a18b42) (w 0x21161f084069087 0x150c32bc80b0cad 0xe4c17c82ea9017 0x211e20384090626)) (q (w 0x52424c0b101b5 0x2ec35ec6bd0d86 0x1b1a361c0bf0182 0x1b0c371871b0f7e) (w 0x1efe12882848d87 0x8540b2817f03d9 0x1f94327484b8276 0x8dc29681f5109b))) (q (q (w 0x190c327484f8132 0x214e0f081f290a3 0x21560da81ad04f5 0x215e2d4864d0b25) (w 0x2bc06d485982da 0x217632185e890b7 0x146c2a5485f8cba 0x16de32185b690c3)) (q (w 0x151410488638cba 0x219e320855c90cb 0x1652434c0010b3a 0x219c2e945958c86) (w 0x14a2433c2d70002 0x21b62b7886b8c92 0x14b23cdc79b07e5 0x14b2437c5670c96)))))) (q (q (q (q (q (w 0x21ce1fe88718f32 0xe7243ac3bb06bd 0x82243bc0e90746 0x95c0c2487983c2) (w 0xeac4204245848a 0x21060a4841684af 0x158a43dc7dd0a89 0x12fc20945638aca)) (q (w 0x159c2ed860906a6 0x198430083f28acb 0x159c2fd83f68c13 0x21fe3c6864890fb) (w 0x16ec440c6030bd9 0x2b605688189107 0xd5240cc14902d9 0x11a40c24885814a))) (q (q (w 0x14dc28e851f05d6 0x91612b82450a72 0x6d40d682510501 0x1a6c09d824504af) (w 0x114c258869c848b 0x1a7c287852908a2 0xe3c15682c1048a 0xfc427782930a02)) (q (w 0x19241ae8429084e 0x15bc2ec88850d06 0xa841dd835f0bca 0x103c2624245868a) (w 0x14a41aa835303e2 0x139c34f850f0a5a 0x15bc32485d9048a 0x179c2b386390bca)))) (q (q (q (w 0xd1415083bb06be 0x103e10a8502848b 0x914345888789d2 0x14b2122c42709de) (w 0x98c43248898a1e 0x1062445c50f0786 0xabc348488d8292 0x91635082450d26)) (q (w 0x5923ccc79907f9 0x6d40b2488f835a 0x1324449c54d1123 0x225e01c813b112b) (w 0xda4448c8910aa5 0xd1434988970a02 0x21b244bc0390276 0xd7c34e85e508a6))) (q (q (w 0xaec34982c1096a 0xec418983690a1a 0x6d40d685530a9a 0x4ec150829302ca) (w 0x10a412288970072 0x21b621384ef0a02 0xe444bc13b02c9 0x21b244dc1b51133)) (q (w 0xe409d84ef112a 0x224a436c2450852 0xe409d88938a36 0x2254436869e912b) (w 0x91621484ef048a 0x19d42d4812910f9 0x284261834503ee 0x21f60d6828090db))))) (q (q (q (q (w 0x7d4117813b02ca 0x17842b585af03c2 0x21b244ac0a106aa 0x6dc0d6814900fa) (w 0x21b609d889502ca 0x14b444ac22f0501 0xd7c2f2856f0c92 0x227610a8705068a)) (q (w 0x227244fc34506bd 0xb044368165035a 0x140c1b4838f058a 0x1534264850d0a02) (w 0x13bc15083b11136 0x109c01c813b07e2 0x13bc44882450852 0xb0621480390276))) (q (q (w 0x12c2162c87107ed 0x152a436c4b50326 0x142c264889186d2 0x1324280489b8a06) (w 0x22762a9854d06d2 0x21b6258886d08dd 0x832450c5230309 0x7841b288a39106)) (q (w 0x229e3cb8574914b 0x99a2bec56d0af9 0x22a61428283049a 0x1a9a455c32507f5) (w 0x1fcc32748ad8136 0x14b425d8354915f 0x15a42b5864f0bc2 0x22d5c5ab0b5e)))) (q (q (q (w 0x200a2aec55f0aba 0x17741aa455f8ade 0x7d432784c30ad2 0x1d0a2b4c5ab0a5a) (w 0xd541a28751055e 0x7dc2d7856b0bc2 0xb0405081e10292 0x114c29445dd848a)) (q (w 0x200e0a481f68bc3 0xd141aa87d110e9 0x22ce26183549163 0x22d62d485db03ee) (w 0x59443ec1b510f9 0x15a411780390276 0x91405085dd0a1e 0x12d417a846e8bbb))) (q (q (w 0x10440b748b78966 0xd4c1fb85290196 0x16442ec85f90c92 0x22c443a85e50ade) (w 0x143c38283450776 0x13a440b8713055e 0x14b245cc1550542 0x19240b2887d045e)) (q (w 0xd1443a85e50ade 0xa8438182af0e0a 0x21f628780390276 0x21f245dc4530e7d) (w 0x177445c8503042a 0x109c27782450582 0x22f610a871290fb 0x177445c850310fa))))))) (q (q (q (q (q (q (w 0x109c27782450582 0x17762d186268583 0x1662313c2ef0a51 0x15b42de45998ada) (w 0x2016050880490fb 0x5922b6c56d0b61 0x21a40ba48b990aa 0x22fe228852890d3)) (q (w 0x5d22d5c5ab03e9 0x1304104459d8b3a 0x22be45783549183 0x12ec29448c38a52) (w 0x23162ec864906aa 0x231e25e84c31185 0x6122e9c5d305ad 0x18c431748c9847e))) (q (q (w 0x12942ffc5ff0c5f 0x224428048cb87fa 0x1d0c3a084e70a36 0xabc214842709de) (w 0x139642584e49123 0x16a62d4864d0ae9 0x26c355484b81aa 0x6560ca8200919b)) (q (w 0x1e4a467c0a103ed 0x28445648d184c6 0x7b604481ec915b 0xd6a469c3250ce5) (w 0x1b1246ac5670bb6 0x236608f88d7822a 0x235a46dc57707f9 0x6dc0da88d911a2)))) (q (q (q (w 0xdb410a870302ca 0x4ec280850306d2 0x109c27784e70072 0x9141608891055e) (w 0xda62778502836f 0x15d21b6c79101a5 0x155c00047918fda 0x98c10745578ab2)) (q (w 0x224615787408ab3 0x224246bc1491019 0xd520dbc2c1036e 0x22e22edc5670bb6) (w 0x4ec09286b90492 0x80412486b89123 0x2244067808d0136 0x16ec10681df042a))) (q (q (w 0x17b42b7856b0ae6 0x55415083630bca 0x1d3c12283450072 0x1e342d34891836e) (w 0xd1440288b986c6 0x165e318859691b3 0xa8446c45798af2 0x33c3d3836291b3)) (q (w 0x52446c48dd868a 0x224438881b70e9e 0x4941fb4891848a 0x2386451836291bf) (w 0x224440688e383c2 0x554150874f068a 0x113c4504891836e 0x23963c880ce9143))))) (q (q (q (q (w 0x1e441aa48e786aa 0x4c409a88ce91d3 0x23ae1928674919f 0x22d2160c2c11121) (w 0x1532448c0a10292 0x4ec44748b58a36 0x23b61a28874911f 0x22f2477c259041d)) (q (w 0x16ec1078259116a 0x238c1b185ed0ad6 0x224c3a8456b868a 0x140c0aa813b0ad6) (w 0x22b41aa456b89ce 0x17942b785d904ae 0x33a449c34511da 0x49444885670aea))) (q (q (w 0x95c35648918142 0x59444987051122 0x139c281813b042a 0xa840db82c10ad6) (w 0x10a4213803909de 0x78410641b7848a 0x159c3258528848b 0xb0604e80d484af)) (q (w 0x159e2b785b30419 0x15ae2bd882503e9 0x109c27782190a05 0x2096406856f836e) (w 0x22c2448c04b00f1 0x19642c84893814a 0x1f0a478c5b3117b 0x55447047c384c6)))) (q (q (q (w 0x20943a781e10542 0x15bc273874f068a 0x209610c850a8adf 0x6dc213856f070e) (w 0x11fc09b85dc8adf 0x7c418381ab098a 0x11040c684970462 0x14b41f9854104a6)) (q (w 0x17e432e863d0a52 0x196432186030c92 0x22c42f285e90bda 0x7c6287834511da) (w 0x7c223fc38d0575 0xe3428341f18776 0x17a60f0888a8bbb 0xf3c16b87d70be9))) (q (q (w 0x17b602d8890879f 0x23222fac5e706c5 0x7c440047d7848e 0x1d0c150841b105a) (w 0x195c24e488b871a 0x11fc28048918a82 0x15342a984c90626 0x222a23fc293113a)) (q (w 0x13bc10c850309d2 0xe40da847f104a 0x109c21481b71132 0x20920dbc56f09de) (w 0x854383447f8716 0xaec1c48745114a 0x13241d883130a02 0x6d444e854d0aa6)))))) (q (q (q (q (q (w 0xa8409d815502ca 0x109c27780390526 0x1c1a0b2c1b70852 0xaec1c48745114a) (w 0x13a42a583b10626 0x140c284889b0992 0xa84277815502ca 0x10a421380390526)) (q (w 0x238c3894165836e 0x1d4428084e9068a 0xa8427782af0712 0x5940aa875d0e86) (w 0x5b20b2c427036e 0x196430341b58b32 0x130420a44278b66 0x182c284c1f70853))) (q (q (w 0x193c2e386430b62 0x114c435456f8caa 0x12d417a84b28b63 0xad4156838e8b67) (w 0x202e405849c90d7 0xa0c13f81d10fad 0xa140ea87809117 0xdfc409489b84fe)) (q (w 0x13740c781fe9027 0x150244ec1930a6a 0x38440848a588e6 0x195c25140df81be) (w 0x190c32e40e18a82 0x13bc21b85028caf 0x232624681849163 0x9fc0d9819103b9)))) (q (q (q (w 0x214430548e38506 0x23ce1eb837090a3 0x23d61a783d106e1 0x1f5a47bc0410ce5) (w 0xd5247cc24b0ede 0x179432c88fb8bb2 0x17961a2877f115a 0x1966120824d0309)) (q (w 0x184a47ec3e10a9d 0x107c29587fb8ff6 0x14b247fc40d08a6 0x1fa41b148af915e) (w 0x7fa211c4230fd3 0x24060bc81e902a2 0x1242481c14103f9 0x11f44084905862a))) (q (q (w 0x10ec283490788f6 0x1274321862c9213 0x23fa316c41f0c2e 0x18b247fc50f08e6) (w 0x242e206847308a6 0x2cc06d801f0405 0x243e1e6877c921b 0x17ac10884c306cd)) (q (w 0x12f410849118b72 0x19742dc85491227 0x185c30c86430c62 0x245e0e98282922b) (w 0x244613183cd1221 0x171c26085bd0421 0x243c48a8663083e 0x1022108c263079a))))) (q (q (q (q (w 0x107a2dec3a50662 0x190c3054915922a 0x14bc42884148c17 0x1daa297c45f028a) (w 0x14d2428c73d087a 0x195c30b491988a2 0x38628780e08caf 0x1c0438687ab0d7d)) (q (w 0xa140eb82668f57 0x18c430c491b84fe 0x24761ed84068c33 0x14ba48fc15d0841) (w 0xf5c203452f8472 0xe9c20449218656 0xf441d084029247 0x184e45e8612924b))) (q (q (w 0x37a42dc04f10b5 0x12f42a4406580ca 0x249e229852a917b 0x1832494c82706b1) (w 0x7406b460d8c62 0x10dc285463181b2 0x99c0d682829257 0x99a0d6c2470fae)) (q (w 0x24b613f828503aa 0x99c0e8806b0381 0x24b412387d7035a 0x14dc26e820080d7) (w 0x7060c98284835b 0x24be0aa82a10861 0x1dfa498c2a10841 0x7c0fe485f90be)))) (q (q (q (w 0xd143a3401d803a 0x207e0d7881e9267 0x24d61e6885f121d 0x10c249bc08d06a9) (w 0x63c10249398062 0x207a49dc247050a 0xa14100820503d2 0x14a43e284a4840b)) (q (w 0x1ec43e8877e927b 0x24fe26c854c8fa3 0x250626584e103fd 0x1ef217ac2f50811) (w 0x158c000494384c6 0x3ec02b80de8ac7 0x24f202bc11901f2 0x96413f49458a1e))) (q (q (w 0x11cc1084947845e 0x1a6034807c8423 0xd4a4a4c4710a99 0x103420f494b8bb2) (w 0x6560ca8202929b 0x253e0028003018d 0x1272481c22f1205 0x1a72325c64b101e)) (q (w 0x1532407c665039a 0x7343ba49519142 0x73433949538cfe 0x99c14149558e7e) (w 0x185e321861692af 0x90e12782430309 0x152a2c5c5c70b15 0xe243fe4959884a)))))))) (q (q (q (q (q (q (q (w 0x153c24488a092b7 0x75c142495d8aa6 0x112429a495f848e 0x9fc100820509ba) (w 0x13442a942058496 0x9b42a745518aa2 0x124a2a9c4c9098e 0xa4c15f44938896)) (q (w 0x123e225848e857f 0xaea15ec2930579 0xa4414f42bb8526 0xde61be8378853f) (w 0x11aa248c44b0921 0x1124236446b8892 0x11be224846e88db 0x54a0a8c13902a1))) (q (q (w 0x8a40f641538272 0x207e09c881e83db 0x1e22482c44b1209 0x110423047898162) (w 0xa9e14582a688c3 0x2122154c28b0551 0x95444e48498426 0xa461488846913b)) (q (w 0x241a0c1c1831201 0x13a42f248478886 0x1e7e098879e8bcb 0x22b0c5610001) (w 0x166c0ba40018ab6 0x5d62cf81748ab7 0xb5a2cdc5cf05ad 0x175416b459f8ba2)))) (q (q (q (w 0xb5e2eb82d68b9f 0xe422e8c5f30721 0x18e426243918be2 0x175e31d84c48bab) (w 0x13122f8c63f0989 0x19342ea44c58c7a 0x175e32185d68bab 0x16222bdc6030af5)) (q (w 0x180c2e845898c06 0x160e2e385828ba3 0x166a2adc6450ab5 0x191c000459b8c8a) (w 0x167e323859e8003 0x5d22e3c6410b95 0x17dc2bf41758c4a 0x15862fb85608aff))) (q (q (w 0x522e5c5f70b9d 0xa5400a42e185c2 0x173e3938014852b 0x52143c2870029) (w 0xa5c00a42938526 0xb6e16d8014852f 0x52173c2e70029 0x1cbc00a45f38e2e)) (q (w 0x180e39980148bef 0x52312c72b0029 0x1c8c00a46398e36 0x18f634780148c77) (w 0x5231fc71f0029 0x19c400a46418e02 0x4e00982ea802b 0xbaa321c6db05d5))))) (q (q (q (q (w 0x3c17540098012 0xbae3788642801f 0x173a0f6c13d03d9 0x1b6414345cf8dde) (w 0xa5e09f8296850f 0x17da2f9c6df0be5 0x1bf430145f78df2 0x189637a86248c07)) (q (w 0x18ea31cc6e30c71 0x1a2431e463b8dd6 0x18fe373863e8c7b 0x52320c6d70c81) (w 0x13ac44e40158cd6 0x14260a485088c87 0x80c0ca801f02a1 0x19163c28414803f))) (q (q (w 0x15b4305842903e5 0x114c29586550c9e 0x21f410546478292 0x3a335c6630c9b) (w 0x14da338c3d307ba 0x196a347c46d0332 0x143c487825784ae 0xbbc40846db88a6)) (q (w 0x105420b84410312 0x1c3c23987088de3 0x1a3e34785328e03 0x19c08480650215) (w 0x1ea43bf40658216 0x1c5e306841480cf 0x191c0f984b90b5a 0xa0a38dc4530292)))) (q (q (q (w 0x12f438d471f84da 0x66c03f46478c8e 0x6bc0dd80768e47 0x8e01181fe8e4f) (w 0x6140c1c18303d2 0xa1413f8643035e 0x192c294472b840a 0x153c2a8850d08e2)) (q (w 0x105425c85288c97 0x219a397c7850f2e 0xd6a399c349068e 0x1e441ad489d8136) (w 0x115419188ca9203 0xbf40cb846c920f 0x14d429b81ff121f 0x20724b0c4d109ae))) (q (q (w 0x207629c85370326 0x16ae2b484bd0b55 0x5660ac815f10d1 0x1caa4b1c51b0a9d) (w 0x802395c24b09d6 0x6120c1c1e90306 0x107a4b2c1d503a2 0x259e206847302ba)) (q (w 0xb5a41fc3b5107d 0x126a4b4c3210646 0x25c06a445588aa 0x25ae0ae894c8937) (w 0x5b21dbc3b707ed 0xd4a4b6c1330262 0x21da4b7c28d0512 0x21de28e83e5069e)))))) (q (q (q (q (q (w 0x33a4b8c57d0c69 0x22cc10549738afa 0x25de04880ce92eb 0x34c01f803d0ac5) (w 0x25a41fe497992ee 0x79c105496992f2 0x25f61da83f692f7 0x25fe27a83eb12c5)) (q (w 0x11b24c0c4f512c5 0xd524c1c53505fa 0x17e43f687b70f06 0x25d23c1c3f70bf6) (w 0x15d42b987ed0f1e 0x9bc4c04975819e 0x63c0a8498587d6 0x2626206891e930f))) (q (q (w 0x1e2a4c5c2fd0a6d 0x25c424f498d8556 0x4cc09a820c893f 0x26460ad820c931f) (w 0x13602d804d00fd 0xa0202dc1c30501 0x11c034499384b2 0x2656137828080d3)) (q (w 0x10344cbc4730839 0x266e19183fc9333 0xff24cec03d01a5 0x4dc20a499f8c02) (w 0x114c20949a18262 0x268e144828f0e5a 0x156c11dc5bf0475 0x114c397421f843e)))) (q (q (q (w 0x269609886f70b7f 0x86c13281750b89 0x14a4223821e8b8b 0xfa41b9421f8a62) (w 0x26a623287f8934f 0x11824d5c57d1339 0x166e220859b0c3e 0x73e0e7855b0b49)) (q (w 0x11822d2c25d0411 0x7942d244618312 0x26b622284148b4b 0x15920d1c1a30411) (w 0x25324d7c45d0536 0x3520d2c1a50342 0x1cca4d8c03f013e 0x25bc1aa835b0536))) (q (q (w 0x219e04888669367 0x26d63bc83eb0da1 0x99a4dbc4810969 0x168c31149b988ca) (w 0x15024ddc44108c2 0x33a4dec4470886 0xc1c2a0486790ce 0x26b24dfc3bf07f6)) (q (w 0x11940a849ad8882 0x6e00d816e9383 0x270e0a5803f02e5 0x5ca4e2c1690419) (w 0x23e24e3c0d50af2 0x1f9a47cc24b0df2 0x1f9e3bc86d1136a 0x26a24dac3bf0a89))))) (q (q (q (q (w 0xc7212ac4eb04aa 0x1b41978483056a 0x4c149431d87d2 0x25740eb8280865f) (w 0x267443349a984de 0x12da433c9b1076e 0x18e24dcc2811372 0x1d2c0098009001e)) (q (w 0x272e3c0895c9393 0x25424e6c61302e1 0x25460eb81d30f02 0x25aa1b6c36d041d) (w 0x20ec29fc20f0a7e 0x57406985730f1e 0x76c19e89b8939f 0x25ac18584209373))) (q (q (w 0x21a24e8c15d081a 0x83c0f281e704be 0x9641b64869841a 0x10e424085b293a7) (w 0x5b40c484148873 0x16643c28869028a 0x21a630e861510fa 0x10e624089510871)) (q (w 0x274421085cd054d 0x17e42be883b12f2 0x27560ae840d0c0a 0x10c421581b90309) (w 0x14dc23284d90a3e 0x9644ba49d78a72 0x18144d589d493b3 0x1e524eac3f71357)))) (q (q (q (w 0x24c24edc55910c6 0xdc06249319076 0x26c42ae49dd86e2 0xb124bbc99d12ee) (w 0x1364216499d8a1e 0x26c621b84810a96 0x6dc2a584d90855 0x26c621b89b10902)) (q (w 0x174a4efc87d0c39 0x16424f0c3bf076a 0xfac360455f8abe 0x165c0b749e38e62) (w 0x5744e6842093cb 0x15e406949e7881a 0x272a4f5c17113d3 0x27b639e86df12be))) (q (q (w 0x1ac44581bd0fad 0x25e42e6406b925a 0x10842dd82a70af6 0x1b14434855913a2) (w 0x5744f6874300d6 0x1b7401f803d11ee 0x1c5439e86df0e76 0x140c21b8739081a)) (q (w 0x27b627884e9042a 0x91c0eb89d304f9 0x274e39e86df1396 0x273e4d589cf07ed) (w 0x27b40ae89d30e86 0x10dc36e87150e72 0x13c427482150a06 0x75c0e9818493a7))))))) (q (q (q (q (q (q (w 0x113c2a5877283af 0x4f409c81fe93db 0x27b622589ec93df 0x25e40f385670ae5) (w 0xa9c2e485cd0002 0xf443489d10842 0x21a60ae840d007e 0x1ce212ac2550f01)) (q (w 0x10dc36e871513aa 0x13a428189d30762 0x15424bcc21509e2 0x91c3eb8781091a) (w 0x275644d88f693a7 0x1d040e188bb0c95 0x1cfc278898104fa 0x25d4046893a8c97))) (q (q (w 0x274c32582590f02 0x27b421f86df0e86 0x13a410a84f10a06 0x25f44b4464b92f2) (w 0x194c49dc57d0c02 0x22ec4b4c5290caa 0x1cec38a87410a1e 0xfea4bec73f0dba)) (q (w 0x1cac4be43fb8aee 0x25f610a86df0e7a 0x34a325c9790c96 0x1cf436f89d50bfa) (w 0x14342a645fd8e86 0x1e0424682c513a7 0x92c12387d70e82 0x1cf43a185fd045e)))) (q (q (q (w 0x140c21f83b10dbe 0x25f410a84f109d2 0x15922fec9790c96 0x1ac339456588a6) (w 0x192e36f873d0d8a 0x25e6352824913dd 0x25f63b5806b0cf9 0x47c09482150c95)) (q (w 0xac419745fd8bfa 0x3c31242b18556 0x219a197c76b0026 0x16fc19085750bf6) (w 0x72c0a289071196 0x1444294486788a6 0xaac1f483709197 0xbc414f82d0920f))) (q (q (w 0x10ac0dc889693ab 0x1fbc1ad49f18862 0x279e0e689e693e7 0x8616980210595) (w 0x14c24fac29f0595 0x1fbc1aa49f7845e 0x8c10047ef87ee 0x27e60de848e8047)) (q (w 0x1fe24c0c98110c2 0x27743d9498b9316 0x259c3fd85288f67 0x24623fdc4530a1e) (w 0x277c1074919845e 0x25340b3849c93bb 0xa524fdc62f082a 0x1f742a049fd86a2))))) (q (q (q (q (w 0x27fe14f82cc8fbb 0x168a500c50f0a81 0xdb416b825b04be 0x5744338869076e) (w 0x26ac1fe83230642 0x187449d861a90cf 0x24ee10a850490d3 0x17f41c184f109d2)) (q (w 0x280e27685008bfb 0xe3a502c2a105a5 0x17f4503c3f10192 0x10409489ce9413) (w 0x276c363806b0cea 0x13bc403874702ba 0x1b8c3a584e90a06 0x8542fe87190dc2))) (q (q (w 0x282e0358674939f 0x17f44e7843d0e69 0x283e21e838e941b 0x14d401189c103fd) (w 0x14124e0c4d109ae 0x27042818a0f941e 0x324506874f0496 0x8542fe84e907e2)) (q (w 0x4a450586c6941b 0x1b844b44a0b823e 0x143c22987490e32 0x25a62fe8a0d0e9a) (w 0x23aa508c3110921 0x26ac36383fd00d6 0x282421d874710ce 0x1c6437086e30e96)))) (q (q (q (w 0x28343a682150e92 0x282a433c9cf0bfa 0x2022475c6e30e96 0x13a4475896910ce) (w 0x25d2404c2150bfa 0x9f40fe8259011a 0x262c2368643032e 0x13a4125851b0ff2)) (q (w 0x21a44b34197842a 0x1d44503843b0e8e 0x23ac2818505032e 0x20243a7824b12c2) (w 0x1d2410a8a0d0e9a 0x13a42fe86e10e32 0xa9e01482a6832f 0x10b22fec3e306e1))) (q (q (w 0x13b429e842b02ca 0x109418a82bc82cb 0xc4c1b782ba9013 0x21c07942bb806e) (w 0x13c41c3850490cf 0x23ae193840690d3 0x143c448496987be 0xc4c15f489188e6)) (q (w 0x114c287880a9357 0x13c05980da9017 0x8162758204809f 0x25424e7c83106b1) (w 0x152a503c4f30902 0xc415e4a099012 0xe0405f87f49417 0x24e601789388feb)))))) (q (q (q (q (q (w 0x1f6e1fb87db06c1 0x90c13e84a90ff1 0x196a506c8b50912 0x1094247486f90de) (w 0xdc42a9854b062a 0x12922a9c4cd0992 0xc4c15e4a13864a 0x13c41a8837706ea)) (q (w 0x285605e80d8857b 0x11cc2a34a17808a 0x128c2ff83fc9433 0x257c3c0827e8bff) (w 0x27064e089609437 0x287606b802d01b5 0x5423ccc7990a61 0x15120cac203032a))) (q (q (w 0x2943e845178a2e 0x2886137827e943f 0x6de21581b70859 0x22a212ac2551419) (w 0xfda511c24112ca 0x2594142487b90f6 0x288e511892c944b 0x9fc2a881b30cb1)) (q (w 0x258a513c8a904de 0xe0c4844a2989da 0x3e606e80f89213 0x105232bc6570a85) (w 0xce42034a2b881a 0x822517c37d145b 0x207a518c133026a 0x28ce142827f044e)))) (q (q (q (w 0x1c5251ac7ed12dd 0x21c1ba8a378706 0x28e627883970732 0x49451dc4030e39) (w 0xd5c2f1857d019e 0x1aa404c8289051a 0x28dc1ba80c501d2 0xe6410c868d1472)) (q (w 0x28e62788395072e 0x28e451ec2150dfd 0x240648080ce9473 0x28ec51fc09b024a) (w 0x32406280e90d52 0xe5c1ba80870512 0x28ee1cc839509e2 0xe561ca83970805))) (q (q (w 0x198c2c582630211 0x2022520c7950786 0x142c2a58553087a 0x1bfa2a9c4f11086) (w 0x1aa40f0804b1092 0x48408d85d50cde 0x1e542878a410cb6 0x1fc439685530e62)) (q (w 0x2fc36083950e3a 0x21c1438a3b0d1a 0xa3451b837506e2 0xe641cd80dd051e) (w 0xe5651c84f1072e 0xd9a1ccc0a106ad 0x179a2a9c3cd0f52 0x28d61b18849946a))))) (q (q (q (q (w 0x1c6451cc28d0516 0x290e2ef896e9477 0xd8a1cac3951475 0x100a522c28d0516) (w 0x209c0fa4a478716 0x1f6a524c0a5110a 0x154a525c3bd0236 0xa1a2a9c28d0516)) (q (w 0xcac526c0130012 0x294639282f3149f 0x294e112824901e1 0x210252ac4f706ed) (w 0x247a52bc28f0512 0x293a48fc28f0516 0x28cc0fe4a4f866a 0x296641d891e9467))) (q (q (w 0x17ba4fac02113e9 0x10ec3904a5b8c9a 0x177c3068a5694bb 0x297e144828d06a6) (w 0x18da0dac1b50c21 0x2986147828d0a1a 0x7b410a80b51465 0x85401140b584a2)) (q (w 0x29842ec835683db 0x784144828d0142 0x7b452f86fe9467 0x139c3928251016a) (w 0xcb420340b5850e 0x297e2b68802865b 0xa3405283590bc6 0x29860f086a90512)))) (q (q (q (w 0x7dc531c56d0c21 0x299e3d380ce94cb 0x8940f68a610dfd 0xa1c05a80f10452) (w 0xdda05ac4e7072a 0x2402530c3750626 0x29a604d81170512 0x29a4346821904fd)) (q (w 0x3b407586c10d52 0xe2c06b40eb844e 0x6bc41b4a698432 0x1c9436c827f050a) (w 0x179a535c219106f 0xa2404c8a4511aa 0x47c05088dc91ab 0x3941d486c10e3a))) (q (q (w 0x235614588d50d52 0x1c642788a3714c1 0x20dc10a86ff11aa 0x4c0758a6b0d1a) (w 0x1c9429b853505fa 0x22e043808b09ce 0xd9a075c43d1405 0x1bfc092809914ce)) (q (w 0xa2c10c82150d1a 0x224c37f4837851a 0xa2c1dd88370402 0x854100483789ce) (w 0x224e519868c8403 0x1cc441b871d14d2 0x139c10086ff0a36 0x1fc410c8892906f))))))))) (q (q (q (q (q (q (q (q (w 0xe1c44948d589a2 0x1aa441b871911aa 0x22410086ff010e 0x21a241bc4e7010a) (w 0x17542da48938432 0xa3c14687af11ab 0x394360826303c2 0x1cc410086ff106e)) (q (w 0x139c045850d0a36 0x1402044c089010a 0x24a40fa408b89de 0x20de144828d014a) (w 0x92c35486ff03c2 0x2d4044822f04a2 0x78431b4089872a 0x24a652c85d8816b))) (q (q (w 0xad4519c96f0e42 0x296627883e706f6 0xad4533c91f0e41 0x1e5436083e906f6) (w 0x25bc2ec883b0f6e 0x296652c873109e2 0x29042f681210cdd 0x3143988319061e)) (q (w 0x26341b886c101de 0x3741c182ab120e 0x13c4044872d072a 0x1b0206ec087050e) (w 0xdc4398810f0f2a 0x13a40f643198f16 0x78411786ff0bdb 0x143c31b852d03be)))) (q (q (q (w 0x1c82337c28f051a 0x1544238848b083a 0x314086866f0e62 0xa3c145838706d6) (w 0x176441d8087050e 0x29644b788310ca6 0xdae044872d0e3a 0x13c43d9810d0aa1)) (q (w 0x89c2aa410d810e 0x4343da80f30456 0x43604384f1072a 0xc54086866f0e61) (w 0x194c1b583190576 0x25bc2ec88310f6e 0x2964043828701ba 0x13c4044872d0e3a))) (q (q (w 0x17540f086fe81bb 0x7b611781ec821b 0x194c0f0852d0dfe 0x25bc2ec88310c6e) (w 0x9bc07942bb8a1e 0x13c41f3854f044e 0x1cc218ac35109b6 0xd4414a83150576)) (q (w 0x1b6406e84cd09c6 0x1cb41ca828f051a 0x7b206ec7190112 0x21410041ed89d2) (w 0x1bfc27481ed050e 0x14b40ef81e1045e 0xa3c146850f0c6e 0x20c432985d90e5a))))) (q (q (q (q (w 0xaee30689a283db 0x299a18ac96f0bbe 0x13c418a87291362 0x1c744b785d91076) (w 0xdae4d187288633 0x1c640f683190e61 0x86406b431992de 0x47c346838709c7)) (q (w 0x3cc43383f7010a 0x1b044b787ed0bf6 0x9f4256836a8aab 0x13c410c854d0a16) (w 0x47c1fb436b870e 0x8ac113836b0d1a 0x1b041f78555044a 0x1fb42fd85df0c1a))) (q (q (w 0xdae1d8871d12de 0xdac08281ed13c5 0x7b638c896f0632 0x7b218cc4e90f0d) (w 0x376044839501ba 0x3720f6c38d0e29 0x1c9452740dd9472 0x8ac113854e86d7)) (q (w 0x219c04284e2844f 0x1c52115c38b01e6 0x394143800912d2 0x39617983af0e4a) (w 0x89c11588450806 0xf6451d42278716 0x21c5344227844e 0x18dc4a5422b810a)))) (q (q (q (w 0x89418c86ff03c2 0xa1c07980af0452 0xa3c144828d0456 0x8ac07742258a1e) (w 0x18c414340ef844a 0x43c5348219010a 0x101a087c38b01de 0x3bc1c5840301ca)) (q (w 0x1cb41138731021e 0x186c4408a4481cb 0x1ca4077c473083a 0xa2c523840714a2) (w 0x1c84087838b051e 0x13c427787310e32 0x39639680e509da 0x268c37f80b50c0d))) (q (q (w 0xa3c14684e9016b 0x2241ca80e4821f 0x10f438a40e581ba 0x89e0f085d4844b) (w 0xa3430a82150219 0x43648f850f051e 0xd7c2f58619123d 0x434285837f0e32)) (q (w 0xec4146828b044a 0x8a61c48714821b 0x78431b860714ad 0x8a428084e90dfe) (w 0x43439084ef086e 0x436287828f051a 0x8ae1bf8a350e31 0xfbe27784370a01)))))) (q (q (q (q (q (w 0xdac0868229080d 0x179c3c289a2821b 0xa2c1bf871906c6 0x3bc39044e3851a) (w 0x141440984ef0e32 0x143c087828f0516 0x2d2077c4e30e5a 0x143c147828d042a)) (q (w 0x43439480ef0e5a 0x224396839501ba 0xa341458366816b 0x43613187ae81df) (w 0x3bc38c83db0d82 0x13142f8888110fa 0x143c147828d03c2 0x20f448f40ef8762))) (q (q (w 0x524532410f9346 0x7841cac0a114ae 0x396072868d0dfe 0x1ca2262c43b0e29) (w 0x18543c289a3044a 0x8962628721123e 0xa2c112822b0a01 0x39427484ed051a)) (q (w 0x22406e80b50e62 0xdc401b83748113 0x10f40878728816b 0x396262872081bb) (w 0x1fc2087c2b706e5 0x78451e422b8432 0x57427887f1041a 0x247c30e887d146e)))) (q (q (q (w 0x89611284c50e42 0x3a15bc92912dd 0xddc1b9830f069e 0x13c41c182d305e2) (w 0x1402178c02f006a 0x132c262c4f1146e 0xddc266850089c7 0x138c2188035146e)) (q (w 0x89415b87210572 0x227a01ac4f10112 0x25ba112c28b1092 0xade420860f1062) (w 0x1404265893913a9 0x13bc001843b0566 0x226044871509c7 0xe66144828d0731))) (q (q (w 0x10ec2074555947a 0x13a427783f1071e 0x103e114871d0192 0x103e20781ed0d19) (w 0xd8c2f387ed0731 0x103c37f81ed0d1a 0x22438c828d0516 0x27e42a74035806a)) (q (w 0x7b627680898a96 0x28ca100c4e90401 0x4a44554035806a 0x103e25482808733) (w 0x1002254c1e103e9 0x3c1b544018662 0x183e0078a4c86d7 0xbcc195872506d5))))) (q (q (q (q (w 0x24841b387188657 0xd9e1d8828d0516 0x101a1b5c7250c1d 0xcae195836b06ce) (w 0xdaa087c0c1021d 0x15421b3c3d107ae 0xdaa307c30f0622 0x20da337c3df07aa)) (q (w 0x1e1e35486d9846e 0x1ece1d283a70e5a 0x1b6639681e10db1 0x204c38c884906bd) (w 0x1b6437f84e9042e 0xa2c1d283a70d52 0x102420383b1051a 0x1b661d2840886bf))) (q (q (w 0x1cc41ec82250e31 0xffc39683b101de 0x3be0f086d90f66 0x1c64112c2151025) (w 0xd642ec878d148a 0x10241d386a90136 0xd7c3468289051a 0x3be07786ff09d2)) (q (w 0xa2410a82b70dfd 0xd6628282b7851e 0xc561ac84e70629 0x13bc39889970e41) (w 0xa2c18a835989da 0xd6218ac83b051e 0x1e1a1acc28f0516 0x139c4d1435f8742)))) (q (q (q (w 0x1b6627785010d53 0x181c35483590a01 0x5741064787862a 0x1ed630e887d0f67) (w 0x1b6439081e10f0e 0x142c51e83150c0e 0x1e1e43e820c8db3 0x7840ae891f0c3a)) (q (w 0x1aa442182150dfe 0x20de39883150c0e 0x21f4424c1e10f65 0x11cc20e861d10cf) (w 0x28f4147828b106e 0x1b043378406913f 0x1c64145815d1222 0x107430c889f1026))) (q (q (w 0xa2c354883708e6 0xc5430380ef051e 0x1b02072c6d901ca 0xec41ea854904c6) (w 0x175c32e835f07fe 0x12041b587310a1e 0x21b40f084710906 0x13a427386ff0e5a)) (q (w 0x1c9427784370a02 0xcaa18ac28f051a 0x1b04203840907aa 0x210c38c87311222) (w 0x210437f84e91026 0x186c30c87851102 0xadc48f815d0c2a 0x39439483150e42))))))) (q (q (q (q (q (q (w 0x3bc14782890516 0x2d61a780b481cb 0x1c5428080dd14b9 0xc9c38a40dd8a4a) (w 0x13bc51940ef86d6 0x1bfc0f0835e8513 0x132426684e9073a 0xd4077828901ba)) (q (w 0xe7c077403581ca 0xd439680e50806 0x1b041318552806b 0xdac1e983d50e62) (w 0xd41b3830f0e32 0xcc438a403581ca 0xd611480e5006a 0x186438a843b14cd))) (q (q (w 0x1a34522819681bb 0xd601a871d042e 0x39627883830a09 0x3be282824b1381) (w 0xd40728a450e31 0x18543c28a570dfe 0x17ac21d8721123e 0x209201ac71501ba)) (q (w 0xd6428140dd871a 0x17ac3f686190aaa 0x3743468a450bce 0x1c6206ec715006a) (w 0xd601a80dd098a 0x290c01a84e70575 0x27c41788430806b 0x37621d82af09e2)))) (q (q (q (w 0x10f427482150a0d 0xe0c27880350e52 0x8641ca868c8453 0xd4394843d0a16) (w 0x8a437f81e10706 0x12d201ac7151476 0xd3c1ba42298652 0xa3e19c82d48513)) (q (w 0x152a15bc04901b1 0xbec14f42bb87b2 0x33a010c2cb0042 0x1eb410642f18142) (w 0xdd415c89fc85f7 0x141a18ac4f706e6 0xcae277838d09ce 0x2042012c025053d))) (q (q (w 0x1e721acc25d04c2 0x13a4072435f8a1e 0x254053856286cf 0x3c009863c86d7) (w 0x3a1bac69b0012 0x6121cac3270662 0x14dc29981990446 0x1dac004832e87ff)) (q (w 0x13d41a785fc865f 0x143c11b852c869f 0x131611a852c8907 0x6fe0df831b091d) (w 0x1dfa182c3050551 0x15262dd831b9102 0x10822a9c3891085 0xe2c42145558fd2))))) (q (q (q (q (w 0x17f6239841e8baf 0xd82337c33d05a9 0x10406a468d8fee 0x1b0630c841e8d53) (w 0x11cc36e843d0de5 0x1b6609b8133083e 0x1b841dd88a30efd 0x140c27684f10df6)) (q (w 0x1c7610a81350266 0x1bb409782150e55 0x1c960cb86868e43 0x1204394c4f31169) (w 0x13a410b88688e63 0x1fde43185428fd3 0x14141ae83870e49 0x1c9627884e9042a))) (q (q (w 0x85439288130dc9 0xd1431b472589d2 0x105241bc137026a 0x4c422988370c0e) (w 0xe2436e4837826e 0x20dc28786fb1086 0x1b8427487210dee 0x70c14147258e4a)) (q (w 0x1664518896d04b2 0x256c36e483790fa 0x1752392c7250de6 0x210609b8135068a) (w 0x1842392c2150e49 0x1bcc22984150f0e 0x4c409a8133087a 0x1c8639086f7026e)))) (q (q (q (w 0x1b723c3c7ed0f61 0x19142c947218e42 0x4dc09985fc8c8b 0x1b94274871c8bfb) (w 0x1502372c7210e4a 0x221a38ec50f0776 0x114c4d0472189da 0x1f5c3c089168e4b)) (q (w 0x8a2436ca1b12be 0x17f43744229890e 0x121e27684ef0df6 0x227e285838d0db9) (w 0x12040b248ab8432 0x245e21e86dc9223 0x9640e1821904f9 0x1c6c5188819045e))) (q (q (w 0x4d409989a50b26 0x1bcc37286d50a4a 0x268238dc8ab122e 0x4c409a81f30a4e) (w 0x1e1441086e50daa 0x1c6c2da88410b6a 0x1c6e3f5898e8a4f 0x1b9436a8131100a)) (q (w 0x149e29386871083 0x20d2455c3890a01 0x66c2364835845e 0x14e4081891f8602) (w 0x1ba421d86dc9253 0x175437d86150bfa 0x4dc09a850d0a36 0x22d413682428bfb)))))) (q (q (q (q (q (w 0x114437d84710a6a 0x268436c841f090e 0x1ba441b86110c3a 0x1bcc2fe86dd0876) (w 0x1bb40978133122e 0x1bdc2738345026e 0x2104343889f0a4e 0x4be42086870432)) (q (w 0x90a243c3a90a6d 0xc3c20445278912 0x140c26581648bfb 0xd520b2c4370902) (w 0x10dc48846d9904e 0x20de1c186dc8df7 0x210609786e10a16 0x20de09788370dc1))) (q (q (w 0xa6401d82a105a1 0x1ba420b816f0842 0x140426586dd01ba 0x20ec2cb860d106e) (w 0x1a1c40285a70b5a 0x1bb409988410432 0x1b8427881370262 0x4de37286d5025e)) (q (w 0xb4637288cf0da9 0xa1209bc917026d 0x7cc0b6822f0386 0x1bdc39286110b32) (w 0x4cc1c382190456 0x1b842788131026a 0x1b5409b86f3025e 0x1a1a097c71b0dca)))) (q (q (q (w 0x4be38d812f05a2 0x4c62b6822f03e5 0xa12099c2511045 0xbe40124135845e) (w 0x4de27387f8804b 0x592168c4ed0fe1 0x13cc4d8416589e6 0x6de27781b68d0f)) (q (w 0x153a36ac4ef1211 0x10ec19546dd89da 0xaf600582bc8657 0x812370c51b1315) (w 0x131c4b046e5842a 0x10e627984388dd3 0x2702376c4f51301 0x1bd44be46f3898e))) (q (q (w 0x1c6e12482848def 0x10be21784d30865 0x952219c2df0871 0x23dc348425589d6) (w 0x122c1ee854a8873 0x5b2269c4c9098e 0x5740d281ab0abe 0x159c2c841a592d6)) (q (w 0x159e0ae81e10abf 0x158428883490be1 0x64177849908c2 0x184420b84150de2) (w 0x5bc0b6802710ce 0x16842ad861f0ace 0x57421089d1006a 0x5240f081a5081a))))) (q (q (q (q (w 0x696097896b0886 0x166c28987330be1 0x17c21a4c12f05de 0x6941a48519068e) (w 0x105c20a84990312 0x274401a88670c22 0x9c0b6896b0886 0x10340ae842102de)) (q (w 0x12660a681f68693 0x57e0af803d02dd 0x8bc1aa882703f5 0x1e3417d45198a6a) (w 0x298c20b459b8f1e 0x1e9c3bf45f183ee 0x22ba378c0cf0c3f 0x822392c4bd0986))) (q (q (w 0x107a10ec21b043a 0x79c10647a79182 0x2ec05580d69047 0xf0c1de8750904f) (w 0x1b1c1dd86d2906f 0x112c4644837906e 0x1cfa420c4f3086a 0x4c00a489f864a)) (q (w 0x5633d800f0012 0x10122fec5fd0805 0x23f2457c335074e 0x1e1428448c184de) (w 0xb401883729193 0xbbc22b8810805b 0xbbe0978417082a 0xdce27b82af11e9)))) (q (q (q (w 0x233e28a83c50a81 0x1f7a47bc5cd0551 0x4bc06f47df89e2 0x15e097805681bf) (w 0x562423c12f108d 0x4bc2ab4159825e 0x609780008aaf 0x158a399c12f0e65)) (q (w 0x4bc2ae4563825e 0x158609785608abb 0x1922d0c12f0b41 0x4bc2d14065825e) (w 0x1676097859c8b47 0x5d22adc12f0ab5 0x4bc4d94175825e 0x87e097821e91fb))) (q (q (w 0x73a408c12f1021 0x4bc4bb41cf825e 0x244609789ba9213 0xd622e2c12f0b89) (w 0x4bc1b54359825e 0xdae2b085a0825f 0x21822abc5570ae1 0xdfc3f8457189da)) (q (w 0x13b42778766922f 0x24007863e9297 0xb5a4b0c7570026 0xe8c1ba496d8ac6) (w 0x1964142496f8756 0xe4c18b837492ef 0x1f6417e88b512c6 0x1f6612584eb0ff2)))))))) (q (q (q (q (q (q (q (w 0x20ec10684c1083d 0x13b43ec497d90fa 0x64c10a82848fb3 0x1a6c34487d90f02) (w 0x1f6612584eb0ff2 0x11f413087f710f1 0x78440147f782c2 0x149e29388b49303)) (q (w 0x262e0cc81930501 0x174a4c7c213009d 0x8b24cbc3b90766 0x19724d0c4d909c2) (w 0x5742a1816d0b2a 0x25822cac50f08e6 0xdfc4d1c375032e 0xb9416f835d070e))) (q (q (w 0x10ec39e49a585d2 0x26ce1c4873c9363 0x113422589b1036d 0x27064d987569377) (w 0x26c428549bb9376 0x1eba4ddc2771376 0x76c3b549d590fa 0xe4215467b8cf6)) (q (w 0xe6226844b085a 0x278e2e985c70551 0x8a4fec38d0e79 0x36a011c4c709ae) (w 0x7600e80b313fa 0x112422784eb0a69 0x27b413783ec9437 0x28c617482e50ee6)))) (q (q (q (w 0x135c519c15103fd 0x740bd84e90a0a 0x764fe827704ea 0x20e06c808301b5) (w 0x57443c88f102e1 0x7da478c1c30076 0x2340a4820b0fd6 0x9640f088f101b6)) (q (w 0x7438689bb0ec2 0x139c29a401d84ee 0x57442c81f691e3 0x57443c485983c2) (w 0x764fe801c946b 0x83a423c8470a85 0x143c3d14a3782ba 0x202e239880a8f47))) (q (q (w 0x284464c8211191 0x1c3451cc7af0b6a 0x741ba82590e42 0x28ee16f82e505d2) (w 0x741ba82591471 0x28e616f82e505d2 0x10fc4d283891461 0x13a4282877309da)) (q (w 0x26ec13b8a390e1a 0x202c3b98a3b09da 0x26ec3b082590386 0x23c24d2c453092a) (w 0x28ca478c449089e 0x28d40ef870d0bda 0x5c42c8878f0412 0x10412c817b02ba))))) (q (q (q (q (w 0x524050885882f7 0x540bd84e90e1a 0x70c4d2876b03b6 0xba400e837504ee) (w 0x26ec3b082df05ca 0x7613a88f10ede 0x20420bdc11d01a5 0x13b42a641df88b6)) (q (w 0x113c225801d04eb 0x216605d80d6803b 0x5740a4856702d9 0x159e0e182150e1a) (w 0x7cc12e818d0349 0x1e3c41081e1146a 0x1e1420a85911076 0x269620681490b26))) (q (q (w 0x5b24ddc01d0ee6 0x70c0a489bb02ba 0x6d60da84149377 0x13a43f488131345) (w 0xb7c17282e91392 0x268c4dd870c9347 0x23e447845678ace 0x142a4d1c1810ede)) (q (w 0x1dcc4d1890b10a2 0x28ce0e1815d003a 0x1e3c41d853f0b35 0x57402081710b22) (w 0x14fc4fe869a8a7f 0x1dac0ed80151466 0x70c0ae89a31216 0x1dcc17482e505be)))) (q (q (q (w 0x5b200ac567003a 0x28ce0a4815d134a 0x1dcc0e180150e1a 0x242c33d4015803a) (w 0xdd43b7853f02ba 0x26ec38682131436 0x1dcc2b3801504f2 0xb9416f81c3003a)) (q (w 0xe241d6401585d2 0x10b200ec2e905be 0x112c271843b111e 0x543b084ef089a) (w 0xb96410880485bf 0x7840b9885703e5 0xe2416f42e98292 0x1cf421d81b70eae))) (q (q (w 0x543b0844d0896 0xb7e2b188f6802b 0x1fc201cc039112d 0x5240f9453f8716) (w 0xe601c842c8acf 0x23e233dc78d0f81 0xafa3e0c22f1112 0x63420a4037806e)) (q (w 0x13d415d418b8316 0x10a15dc44b089e 0x135c0ff40438aae 0x11dc4084557898e) (w 0x2064309894c9113 0x13b4139854c8c27 0x206622788f10896 0x1d8401cc4ef0071)))))) (q (q (q (q (q (w 0x7ec2d3883b12ce 0x1a6c35a80990292 0x268c10c82510e1a 0x12cc3b5844d0302) (w 0x8bc224844b002a 0x1dbc40c877311e2 0x28ac41e81a49033 0x112c01c41a58292)) (q (w 0x69201cc44d0302 0x114c32382350462 0x69641d896a8303 0x1c3401c81810ec1) (w 0x12cc3b58819042a 0xe6224844b002a 0x206601c89fd0a15 0x14cc128801d0e79))) (q (q (w 0x113c3b784e711e2 0x7601c850b0892 0x11cc1dd885f0e39 0x13c43b9874b107b) (w 0x4d42d5488f89da 0x223c443870d0142 0x1dac22681b70ec2 0x112422580150966)) (q (w 0x206434d801d0072 0x7601c850b1382 0x1e3c51a40399362 0x96405281f50b4e) (w 0x1d8435a80150506 0x784128822f0072 0x1126478824b0e1a 0xe3a226c3450db1)))) (q (q (q (w 0x251235ac19706ba 0x28c413a476b839a 0x2066225844f0ee6 0x107a428c8510039) (w 0x1e1430b8a2b02ce 0x223e448865b0cba 0x21442298473114a 0xd7440c850f0776)) (q (w 0x1cf240cc40d07e2 0x1dbc40c874b01ca 0x1cf601c87610892 0x194441d860b13f5) (w 0x206620686490c9e 0x2142213c4271469 0x1c3401c87610302 0x11243b7873d09d2))) (q (q (w 0x1d5c4d985048e7b 0x54141473d8e7a 0x5242138a2a9123 0x2144229889104b2) (w 0x13a438680390ec2 0xe6224876f0e7a 0x57400a813511fd 0x13bc3b9876110a2)) (q (w 0x11243b7803909da 0xe61dd83f2802b 0x19aa213c83b12cd 0xc52224c7a90f5a) (w 0x362335c0bf0c62 0x47c3bd473d808a 0x27b41d887570ef7 0x9bc36682150e1a))))) (q (q (q (q (w 0x1dcc2a682190d36 0x113c00e801509f6 0x15243d7469b8896 0x1c3434d82bb0e96) (w 0x9644f683b1042a 0x5427d87730a9a 0xaee225844f003a 0x23c2225c9b10ec1)) (q (w 0x259c3b7861d0262 0x5240f082bb0302 0x112c00a82150e1a 0x34a00ac851003a) (w 0x1eba00ec0410252 0x78c0f9413184b2 0xefc23d85408577 0x52c14e84168897))) (q (q (w 0x113e30083f6882f 0x11ee2ce815b0ab9 0x157227dc50f1149 0x13343fa4541804e) (w 0x1b3625c841e8d37 0x2042386c473114a 0x6ac20f474b8766 0xf40684757834e)) (q (w 0x1d8614d8352807b 0x110c4b6476f85ae 0x1dce0ae896b1046 0x5ba3d4c04102e5) (w 0x170c13247ad8052 0x8f40ba85c084cb 0x26a4126895c82eb 0x1706198832e847b)))) (q (q (q (w 0xa122e1c1e50b41 0x1f6435047f58496 0x6a3ecc68b0d3e 0x111431b401b802e) (w 0x7142ce4851888e 0x1fd610987f49123 0x1e7a28bc25d0a2d 0x22423cfc1e10286)) (q (w 0x10c0b748918392 0x15742ce88910342 0x8c415d41a1806a 0x5640d0816c8577) (w 0x88431b4159806a 0x9bc39841a18412 0x826384870f0d7e 0x1eb2110c21303f9))) (q (q (w 0x1882398c363004e 0x543c046218aba 0x61600a81848f03 0x99a148c0150521) (w 0x544544267802a 0x225e00a88b68f5b 0x19623ebc0150fad 0x5448d4659802a)) (q (w 0x207e00a881e9153 0x255a45bc0151259 0x5412148f1802a 0x222e00a888a8487) (w 0x1caa004c0150011 0x5444d472b802a 0x207600a881c9137 0x3a47bc01512c9))))))) (q (q (q (q (q (q (w 0x54009400f802a 0x19c600a86708027 0x275a47cc0151371 0x544a8490b802a) (w 0x24b600a89ca9237 0x283212ac01504a9 0x540354951802a 0x75e00a81d680d7)) (q (w 0x281a436c01510d9 0x541584957802a 0x257600a8a228563 0x28924b2c015144d) (w 0x541ff49a3802a 0x37600a80dc87ff 0x25da1cac0150729 0x542934977802a))) (q (q (w 0x149e0f28636802b 0x10c0b585a51121 0x6820b5c0350aba 0x49c1fe41a183ca) (w 0x2246124827e8b4b 0x1902293c5130a4d 0x240c29849a98012 0x8ee2ad823a9207)) (q (w 0x13ac2adc9ef0e55 0x26ce00985f69363 0xcc419383950012 0x26ee23884b49373) (w 0x26a24e0c2470f01 0x275e00989cb801e 0x1ffa4f6c9650d7d 0x3c4d947ff898e)))) (q (q (q (w 0x28438349b38012 0x4e410149fb8d2a 0x29434549fd827a 0x1062503c8ad0d06) (w 0xc5c1f6441988a6 0x35a506c963116a 0x17c14f4a1b8152 0x288e228841480bf)) (q (w 0x6b6275824b0359 0x2896048809f0ac5 0x275a513c7ed0ec1 0xdaa518c3d507be) (w 0x10b21b5c095014e 0x26c3504905920a 0x63411d4a398d76 0x1864330870c9477))) (q (q (w 0x28f63bf85eb1102 0xd5a493c7c5124d 0x1dfa472c34511ca 0x1e1c2da4a41877a) (w 0x265e2ae89968f0f 0xbd634782f50a65 0x14ce370846d026d 0x211a014c02905bd)) (q (w 0x47c3ed42df86b2 0x11dc0b0841e908f 0x77e22c81de82c3 0x11661d083a70025) (w 0x1afc521c26f0db9 0x211e1de8846948b 0x1a9a419c4e71065 0x48c4734a4d84a2))))) (q (q (q (q (w 0x9342448896949f 0xef45224a518cb2 0x19c44d44a458762 0x19c61d383a108b2) (w 0x26a61d084591395 0x272e1cf83a513ad 0xd8c1e4802713c5 0x15d42f380d10efe)) (q (w 0x11c42174027868a 0x83418480288793 0xa61a283630efe 0x33a217c87f0efd) (w 0x69c2e245a98b52 0x1c7424b88c2834f 0x17ec1f983450a1e 0xd542ec87ed0f6e))) (q (q (w 0xff224bc3bb068a 0x10222e2c129064a 0xccc25b487f866a 0x29661d3837494af) (w 0x25b2516c3891459 0xf224b6c2a50546 0x296c3bf43c98542 0x58c15288e094b7)) (q (w 0x299609288e694bb 0x101a533c5db0b69 0xeec3e84a6b8716 0x29be05087d094db) (w 0x153c12c8a670f5d 0x146c2768a6f0762 0xd22533c0a1068a 0x169c14e8a719076)))) (q (q (q (w 0x10344d281f70be2 0x1e7a539c1e10292 0x228c1b04147828e 0xd244ef816a8f3f) (w 0x52451989a502de 0x25452e815d03c2 0x7841a28a73014e 0x228e0d7881c82d7)) (q (w 0x1ac453ac251090d 0x139c29f84d109de 0x524414835494ef 0x1d4c53b80a51053) (w 0x1f3428284ef0d2e 0x1ac253bc1e109ce 0x20a2195c6ab0656 0xda2414c1e1068a))) (q (q (w 0x29e634886970876 0x94413f825914b5 0x29e441480a50656 0xd140b58a770776) (w 0x260253bc1e109ce 0x21ac1ba49818ada 0x14dc099890b0736 0x944344892901fe)) (q (w 0x25bc156843081ff 0x63420a80ff0816 0x15740a3859d03e6 0x56c43e856d0f0a) (w 0x9842f785e702aa 0x296c3bf879f04ba 0x2340538095140e 0x1f341c483bb1052)))))) (q (q (q (q (q (w 0xd14348843b0a02 0x7840f7803509ce 0x29dc10c869709de 0xec452d40ff82d6) (w 0x122c2a6886104b2 0x1f3c4b784ed0d2e 0x139c0f78a0704a2 0x29c2099c1e10a36)) (q (w 0x105430886070b32 0x51e0f0840d0292 0x1fe422880a70266 0x7bc50384e704a2) (w 0x28ac22885188267 0xd540a485df0c1a 0x1a84099882882d7 0x64c3fc413381fe))) (q (q (w 0x9fc36f87430f02 0x8ac12887bf071a 0x864273894b0656 0xcae256891a831b) (w 0x1d0c355843f0f7e 0x8ac281838d0dbe 0x63420d821909ce 0xe6e1d5846c831b)) (q (w 0x142c29b84af0326 0xe3412887bf0fa6 0x134427687430d76 0x8642738525031a) (w 0x1e04246854c831b 0x2940c644ad8486 0x1fe422885088a33 0x93c25647d389ce)))) (q (q (q (w 0xe3436f87390fa6 0x7b2256c51b0456 0xb8c1c9854b094e 0x1fe437087cf075a) (w 0x10fa1d6c51b09ce 0xeb4127878112a2 0x15b430684ad0836 0x1d0c44285e30bbe)) (q (w 0x140c29f838d0dbe 0x86427383450456 0x252a0c6c18d01ea 0xd140c684d102d6) (w 0x12bc21f416b89ce 0x140c3fc83ad0f7e 0x63610c853f09ce 0x3fc099851902d5))) (q (q (w 0x4ce3c781a081ff 0x221c29a843d121d 0x7f410087ff09ba 0x1a4410a824b035a) (w 0x8120b5c4e70d16 0x8ac1c688010dbe 0x70423641a18432 0x142c102c43d035b)) (q (w 0x14d4381880105fa 0x86427382010a6e 0x21d4467896c894f 0x15644b486be895b) (w 0x12b438382f51396 0x21f451388810cbe 0x187430a861b0c32 0x1c3c1a2815d12ce))))) (q (q (q (q (w 0x142c21e87130e02 0x1c0c40080930146 0x94412586a70e12 0x134426b84ef094e) (w 0x2340b582190342 0x24e07f803509ce 0x1a2c10a86890e55 0x200436f872a8147)) (q (w 0x5ae10c822b071a 0x10f42ec84270e1d 0x1c0c400850b06aa 0xd1427786f30e12) (w 0x1bcc38941a18432 0x6860b582190342 0x1c0420f85db0c29 0x574285843d081a))) (q (q (w 0x1c2438187131002 0x5ac27781a10496 0xd1404980a30432 0x92c2ad409381fe) (w 0x5940e085328147 0xe3427387f9031a 0x5ae10c84ed0456 0x6362a681b30505)) (q (w 0x92c36b82430f02 0x1f6410c816b049e 0x24c29e851b09da 0x82a049c0ff0a4a) (w 0x90c1408259117a 0xcf425a8471090a 0x198400e866d03b6 0x17bc440887d0afa)))) (q (q (q (w 0x10ec1dd86d70efe 0x5ae1dd8a6e81ff 0x1c3a07fc09301fe 0x3fe04980ff02d6) (w 0x20720b5c16b0125 0x7440ea851f1306 0x1a9a0d0c28111ee 0x68412888ad14ca)) (q (w 0x15f400e866d0dae 0x1dfc03385ef04b2 0xd1407f849502d6 0x10ec44384e70776) (w 0x5a440240ff8126 0x17bc2be856d01a2 0x1c0a0e0c77f0f3e 0xe3c3f8821514de))) (q (q (w 0x24c064835d01fe 0x1aa207fc3bb07e2 0x283c44342f58252 0xcf44dd44a7842a) (w 0x10f4336841f03b6 0x15cc2608703003a 0x18640ae859b0f3e 0x1c24256c77f0bd6)) (q (w 0x3241a2835d094e 0x1b042f544af87e2 0x5743cf877f0982 0x14661a287090e02) (w 0x1464051c2150145 0x5ac27383bb095e 0xd5a07fc09301fe 0x208441880270536)))))))))) (q (q (w 0x1eba013c8050b5e 0x9a29fc0a10f0e 0x9e05083450292 0x9a2adc43b1155) (w 0x28453783c514e6 0x221c3834027806a 0x1caa2edc43b0ab6 0x1c1c37386a9842a)) (q (w 0x208c20b896c8d83 0x185443e8785144e 0x108c1e2840d0c3a 0x1c0428c815d12d6) (w 0x140410a843d0e12 0x176c36083890fe2 0xd401384e7068a 0x847))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,77078356160951919157158050),(13,162730271219717),(14,153938137653265),(15,9002839869819446263945),(16,8744801644813093511366),(17,1112492474403037317),(18,14832672917),(19,572015432631230489),(20,846844682385747882283609767940),(22,999917878961578119),(26,67),(27,1035945575865442455),(28,1585336894333050960),(30,153933305774087),(33,19948161548430509430849540),(38,7674750854955835465861),(39,7969898764534845481093),(43,386578382675346380550001040468561434411025),(45,12752224305),(47,887295447986708612),(50,389300641935232441916208542080817074249745),(51,69825297309758),(52,7674750854955969683591),(53,828761848111423633),(65,972878684850643080),(68,77078245480486929828659406),(69,134155989737688),(73,139095335165976),(81,16980541621),(86,9002857885867424587923),(90,9076798003793396162695),(110,127008761372873),(111,2150128559605231334346751075393563),(112,38388006967750141026107440),(114,134154848641208),(117,1148552061573071049),(119,1139544860640346293),(124,10478448724796764299284),(127,9335160456631468957783),(134,170432825565215),(135,8191327264457945718919),(151,1842008535035191302),(152,20805312565),(153,1860040527677186086),(154,12349472829),(155,140204713017532),(163,59380540547076),(167,828761848849604741),(168,11544076420),(169,12080947332),(172,49183586034493053515154169659635318788),(175,1333122116966621191),(176,1612350795918622767),(178,140203907670200),(181,9334624516730335715381),(186,37480611392548597035008028),(189,1261024939771830280),(192,68727060881461),(193,1098981675722277045),(194,102266259734690),(197,195719646912557),(198,9408965512751396356271),(202,9002839869819446263940),(203,99512312578073),(208,76473561182701642352705681),(209,1396143375564267558),(210,27716862055),(211,38085074311364760010285086),(214,1080994216388559032),(218,486442639047311396),(219,1071984270166999137),(223,131957436235919),(224,28412966863736920925741076),(231,33853833920188962826453008),(235,132503634845858),(239,2535581007852476998544656895000622),(246,9408965509455546138830),(248,38388006918203397829607477),(254,846777897163456660),(256,103366241173652),(258,8744806141815181246648),(260,77078355863643419344011294),(264,38388006967746292265304095),(270,170428396429350),(271,114852565035825549130694684),(272,846776246755074196),(274,134155519844533),(275,1878068121400131637),(276,9408924972659309617328),(277,139104731463833),(285,32038784983802034472189980),(286,631423777865780787002555490461),(289,139100905914530),(290,20804182054),(297,1720444885033271358),(298,77078356160951918754439330),(299,210564866326636),(306,14462814841979846115358),(307,105014904504479),(314,140204511707326),(323,80273342496835),(324,9076798003793396162710),(327,72846340934460285912645768),(328,1013428677374435525),(329,896305396087570564),(330,950348591616016516),(331,124804368744580),(335,13691822212),(339,1468220762757849127),(340,1468229558850871302),(344,65894390187793823386845316),(347,7969898764532966408327),(349,1387177408666705956),(350,8486475169636828758163),(351,1035945575865442438),(352,10330415389651463372805),(354,4612235510914549776416),(360,140204712853688),(363,15053020595190753755202),(365,923326993851793540),(367,519972560624343503778511660765192823193644),(368,932334193106534532),(370,229251731456025),(371,986377388634980484),(372,32988905996296),(373,119860593524899),(375,59152937987186879314823747241695887396),(376,153935184920601),(378,1261061223655571473),(381,1540401503171960870),(386,1468229559052197894),(394,69823657410009289765077124),(396,846776247694598292),(397,28790472791),(398,8892371093253319286929),(405,9408947495606993428642),(406,1013431976446255249),(407,1080983771162443888),(420,108209781791900849223794692),(423,1148538315999994054),(428,314468809833471633322033012780),(431,4686036004055785652256),(435,118210990375093),(436,134155989737656),(437,262463237744585288282276012038),(438,279244069765586952),(441,8523409192380991725769),(442,981897982155882520),(444,1013428127551529110),(456,15495814512753716641818),(458,1013429776953188487),(460,12987016787982039588881),(461,9335133495514562396317),(470,631425893670482114931001360540),(475,1585320401255530527),(484,1044962118283944007),(487,2555846082063747991168796903096350),(503,134156593717464),(509,1265564827913945120),(511,76473782561661418252648610),(512,8302034753247350726857),(519,1085498917742166204),(523,23891558405),(524,1603350194404491300),(529,626472016232471851857676525593),(531,227057674887271),(532,195720317919268),(535,25569247319),(537,9408924972109419585698),(540,109961364504585),(548,1724948482580209726),(549,14093884496543895789647),(550,20737351700),(551,235851754487840),(554,1657386792661942349),(556,1013431426018943123),(560,13429788193594314162225),(565,138554573168844),(566,131957301805228),(567,138554371571884),(573,262463237744553761985037221892),(575,15571099801),(577,1711437685778194461),(579,9335178535359395365021),(583,1080995317645164718),(584,1144046262788145326),(585,1144045712428351662),(587,4686036006804564664340),(588,1387137825643855877),(589,10330320812410021150725),(591,10367579136663048814640),(595,74357941002898334366998680),(596,169328817643540),(598,4888506404027614255883451378335769),(599,4990076950083748760821335499112473),(610,1711436586065240109),(617,1148552610657870031),(625,127008090169479),(626,5071211541165059883753397346779270),(637,14093884498193834369118),(644,1603450799382765588),(645,15571026104),(651,210015244501051),(652,72544035489869415100112948),(659,1860055372158091323),(663,563017030207643677),(665,9408979022454122315948),(668,139104060407996),(669,169328817643545),(671,47832916992025),(672,14647034586384019038212),(676,20871626839),(680,140203706269886),(681,1148552060499206328),(682,3800470679781909250086),(683,1112492474403037348),(684,170432825442335),(685,1108019664255721673),(686,1787965337157812228),(687,19931742246),(688,1823994134176776196),(689,1842008532686258180),(690,229256563925060),(691,169328817643570),(692,563017027657572372),(693,1265544484197122068),(694,3547445),(695,1715930835213123604),(696,140204713033950),(699,2892057),(700,2433305),(701,3514649),(702,3547417),(703,3318043),(704,3514653),(705,3547421),(708,3514655),(709,3547423),(714,38388006967746290587664420),(715,3481897),(716,3547433),(717,227055460081702),(718,1783483730447679532),(719,14499618272979467206722),(720,1819512527466643500),(721,1842030525603495980),(722,1585320400517308433),(724,169876694179860),(725,68723503702036),(728,226507784929393),(729,1085498367650930864),(731,3449143),(734,1139534415280054473),(735,229256563925028),(736,72543851193610551338541168),(737,1819512526996881452),(738,1585329197751148561),(739,3252551),(741,14942340130748496445506),(743,80273342496875),(744,15827855906080488570906),(745,14610298737421724516418),(746,1878068121400131634),(747,1148552060499067033),(749,9076897089581260472372),(750,9076897090131017007257),(752,208915598884977),(754,1103467676921683993),(756,4686035998005518450719),(758,103366241173637),(760,3615868112362147184660),(761,109960961769604),(762,228704257720390),(763,1134987379439861884),(766,123709823844559),(767,4169459609949052469280),(768,3514721),(769,1143994578694602878),(772,210562987049040),(773,3449189),(774,3481957),(775,140201759989950),(777,495452587416748070),(779,3449191),(780,3481959),(783,18858360919),(784,1643850149081956356),(786,1080944183911415920),(787,1711436586065436741),(790,34156213174254881468710950),(791,3481969),(792,972878684850667653),(795,1860053722890649650),(796,963850593599782998),(797,1035908187637710950),(798,684627416702812184),(799,1008886589873487968),(800,810728206269186100),(801,1139511872942645421),(802,163284725284900),(803,68727060529205),(805,900821092690804752),(806,29058646066),(811,1616862093402554430),(812,103915527094429),(821,571995401502796113850945233049),(823,72846340893919642593140872),(824,631417430341140528743518019636),(829,27716673606),(835,1148550411634589793),(838,14094852773213029253207),(839,9335178535360402260172),(845,9076901589883292999833),(852,16980025506),(858,67707852686166665206702105),(862,711649014467035166),(865,689133764974657566),(870,1612356293946564646),(874,1099005317101461688),(876,20737310740),(877,572025879736803359),(878,140204511576254),(880,1148557009576632508),(882,139100368945300),(884,9335165022359006937269),(886,77078356133924276226678990),(888,423386195876323348),(889,1139546508028739765),(891,8855265917228494487568),(893,140203907670242),(896,8855473082259450224692),(902,115465624213973144219402278),(907,233653469462564),(909,101167217901725),(910,14093884498193632993367),(911,140200082014383),(912,17114661045),(913,8744693536429454794888),(914,68723503685652),(915,860283745827127432),(916,1148557009174192318),(919,229256563884068),(920,12618906059741294002183),(921,32039596730626465721270276),(926,7969822186296669511815),(933,17614238573116594006839822205619388460),(939,1612345298024652847),(944,22817685581),(949,4686036006805302804497),(951,123322977864093342343217218),(953,7261870192064815567876079191375876),(957,436900844458467353),(958,1720444885033271327),(959,22952001623),(960,140200551743650),(961,4685909895567288565780),(962,3416421),(963,20871569428),(964,1098977826827378841),(965,9408812373322977894598),(966,3383639),(967,3383607),(968,2793753),(969,34088417493017),(970,1720444885033295903),(971,3416445),(972,4612172460518827065376),(973,4612235516962065334352),(974,4612235516962065334304),(975,423386199231971366),(976,1071984270166614182),(977,14093884498193834369086),(978,140203706269907),(979,13209264933140576059430),(980,1333091880396857361),(981,8302039248048467902494),(982,828759099332354205),(983,20804255797),(984,22817726484),(985,20804591666),(986,24092926002),(987,3383679),(988,3137917),(989,4686036011752165457980),(990,4686035992508564471839),(991,139100570386589),(992,1711471774397743231),(993,8523538463),(994,3121521),(995,4612235519711716933712),(996,11363464594523139842073),(997,14563876960),(998,14563409944),(999,1148557009576755388),(1000,6308945940),(1002,1098997068683264112),(1003,103915996954786),(1005,436900846740586528),(1006,1589840495638331486),(1007,139103791939799),(1008,134155922505929),(1009,1099001468877062240),(1010,3449141),(1011,76171551115762207072157726),(1012,14429888665),(1013,2548021),(1014,3416405),(1015,436900846404632596),(1016,139104731463864),(1017,3449173),(1018,139100369059993),(1019,572024229797994543),(1020,1148557009576886460),(1021,69827377897575),(1022,132505648308408),(1023,1112492474403037332),(1024,119309092462644),(1025,169328347856916),(1026,169328347742233),(1027,16576921686),(1028,1076488417469587590),(1029,4686036006804967112752),(1030,16442687540),(1031,1080947483116707864),(1032,262470492037476332793191841836),(1033,134155519844536),(1034,1098997069757481046),(1035,16443310132),(1036,1715933587817988199),(1037,140200082014367),(1038,76473561092628549555568802),(1039,105015844151461),(1040,3416373),(1041,20804059155),(1042,15571026073),(1043,7969961814929628668051),(1045,3025572302003441532948),(1046,14563876950),(1047,441397848022745108),(1048,3514709),(1049,140204712984760),(1050,139102985756733),(1051,1144031963700273247),(1052,8302007728899599098006),(1053,3383655),(1054,4686036006804967399511),(1055,1720444883154198590),(1056,631419243840446821342454792354),(1057,140204108873912),(1058,1148541614534819999),(1059,436896998113927193),(1060,20804591669),(1061,1391629878721413128),(1062,3121461),(1063,4612235486722340921369),(1064,227056332455986),(1065,169328817643556),(1066,103366442475687),(1067,2531625),(1068,7969961814927749578899),(1069,7969898764533234868357),(1070,3449175),(1071,25703465047),(1072,1148557009711120606),(1073,3137847),(1074,4686022485557972975654),(1075,29058981941),(1076,134154848501913),(1078,1148550408480137378),(1079,210564866326588),(1080,194072191909948),(1081,4612235510913610252320),(1083,1139531116677685405),(1084,170428463489062),(1085,4686022487209387999264),(1086,3547447),(1087,1085491220020134093),(1088,3514711),(1089,2810167),(1090,186922480082973),(1091,16510681269),(1092,18777597050402363529304283675741339692),(1093,855785096418181265),(1094,195720318058549),(1095,7768477352751669581534781240000606),(1096,104465954152605),(1097,16376324249),(1098,12752126013),(1099,9298244511517264707756),(1100,13356089511),(1101,1148521271421845649),(1102,186921540362265),(1103,1080973868241920017),(1104,1148555905367113890),(1105,76473561092630199561232546),(1106,14093884496544566927454),(1107,3121433),(1108,1085470876638658719),(1110,98966515687445),(1111,1085491220154261661),(1112,134156593717432),(1113,22817431572),(1114,1148557009711120574),(1115,846777895888347281),(1116,169880385634374),(1117,131954818130029),(1119,208923115102330),(1120,1148555360443572383),(1121,563017030879035412),(1122,226507784814612),(1123,68726724911124),(1124,229255422582804),(1125,208915598770267),(1126,109961631965205),(1128,571986291881926681),(1129,900799097895395409),(1130,1400686560898859058),(1131,16442687525),(1132,896264158159601689),(1133,154487893917728),(1134,391851652635893780),(1135,1585320401456832537),(1136,391858252256002086),(1137,1080995314960629904),(1138,391850553124266004),(1139,45082124427284),(1140,18858262548),(1141,1013431976446255305),(1142,1540300898059345990),(1143,20805312550),(1144,828759100003467423),(1145,74357239914028594649227462),(1146,9076811514592278274246),(1147,102266460979345),(1148,626470506219228777598032273553),(1149,27649523732),(1150,12544263394565292081156),(1151,4686036006804967096358),(1152,37385543032852),(1153,114854742080441801516089381),(1154,5152341178370962201361576002699430),(1155,74356907868128919269482655),(1156,1788082988123422745),(1158,73752444818694071368491141),(1160,307042983687456031321362907180),(1161,170432557203494),(1162,38387453520385336395939878),(1163,1139545960756207800),(1164,1139548161053663293),(1165,9408947495607328972962),(1166,1013428677844271263),(1167,16108069005),(1168,1085491219751690447),(1169,1013428677374484637),(1170,1013430327178879133),(1171,1661896990164656188),(1172,9335133486166498844820),(1173,132506655064248),(1174,9408947495606255190178),(1175,9076843046387409543207),(1176,1860096054423994406),(1177,126458199326803),(1178,69827377684511),(1179,22818234450),(1180,9076843046387410083975),(1181,135256306548917),(1182,4612235519711582486576),(1183,1148553160883462334),(1184,1022420481855627428),(1185,572025877991751711),(1186,4686036006805302804528),(1187,12348547133),(1188,1148555360443285615),(1189,16576921702),(1190,196819964190758),(1191,117658348609669),(1193,1135039057157390385),(1194,131954818285617),(1195,1148550411634221218),(1196,77078245480483081605071047),(1197,132506252288184),(1198,828751402549616785),(1199,132503500660909),(1200,1008926177124515936),(1201,1148557009710989502),(1202,9408839377875090268317),(1203,196821105123431),(1204,1013428677307343007),(1205,24025874535),(1208,3023129),(1209,238046415101972),(1210,34087008149524),(1211,828759100137685149),(1212,1098979476296196124),(1213,20804255763),(1214,1950285695185379366),(1215,1148557007630352543),(1216,29058572308),(1218,140204712845471),(1219,11879620740),(1220,24025817158),(1221,15906357421),(1222,9408812373322977894601),(1223,972888032578576517),(1224,20804157447),(1225,12617908287),(1226,140200350449823),(1227,2150175607069896720337864199553028),(1228,1612358493171146822),(1229,1585329197751574560),(1230,4686035998008270094368),(1231,235851754373152),(1232,1022421581635739802),(1233,846778996876394641),(1234,163286000394293),(1235,7969961827575153287318),(1236,68010231742057156204273716),(1237,1035950524204638342),(1238,23891632164),(1239,27985420365),(1240,139100838887605),(1241,1135026966690889852),(1242,14093884496543492988990),(1243,9408924972660920287408),(1244,9298172442926567202940),(1246,210015244607582),(1247,115465402853049207104331808),(1248,1148522921024987298),(1249,162730942341125),(1250,170427658051593),(1251,1771049578256566222856),(1252,981902380337037398),(1253,9335065932723052249140),(1254,197365558722568),(1255,235850747641876),(1256,24025817167),(1257,1148553160883159163),(1258,29058646069),(1259,981897982156111924),(1260,105005508141076),(1261,572025878662660127),(1262,24092590118),(1263,2941239),(1264,119688342092277903713206338),(1265,262474119257666047147430658054),(1266,233648771334152),(1267,508963387439456264),(1268,163279624413192),(1269,216193674982400008),(1270,631416522207745108246769598494),(1271,1098981675520925859),(1272,9076843046387410583686),(1273,23689986068),(1274,8560262142083645120710),(1275,208919893876844),(1276,1080995317645164735),(1277,1008905282778824725),(1278,1098979476296196244),(1279,65289669023569476798447748),(1280,1720444885033402462),(1281,140204109005016),(1282,8560262142083443261511),(1283,98966516727829),(1284,631424986976117399559463297158),(1285,1035941177416278153),(1286,631425893670441575936614187166),(1288,1144046262788169902),(1289,13577312604388260708369),(1290,7969822189595405648007),(1291,7969822189595405721735),(1292,14093884491596093440062),(1293,7969822188495894134931),(1294,972878684850651271),(1295,51682885410845),(1296,140200350515359),(1297,195728975347748),(1298,1842008533156143110),(1299,27985068109),(1300,140204712902846),(1301,195720318345252),(1302,132506252460233),(1303,1085491220154343625),(1304,8302039248048468779060),(1305,69825901010992),(1306,170431215026229),(1307,20804591678),(1308,1144000077460652053),(1309,32947139568993738032529436),(1310,4685981958111276752934),(1311,53330877587481),(1312,188022998622239),(1313,140204511576223),(1314,77078245183170730280017972),(1315,123709958095001),(1316,369328158350393373),(1317,436896998113927197),(1318,1139514621653581852),(1319,369311114040868881),(1320,631425591254555244393774989469),(1321,981888634763567250),(1322,8523368657784919343254),(1323,8892393620597171101872),(1324,68010231796101449700802584),(1325,51682885484594),(1326,463918595878305799),(1327,238047824592916),(1328,9076770979996205965462),(1329,2924853),(1330,436894245778038804),(1331,1148556999039295513),(1332,123705327009940),(1333,123709957996697),(1334,69825498636308),(1335,51682885410841),(1337,69825901010964),(1338,1139548161054613661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754799,get4 s2754799 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754799 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139c360c0a30e05 0x139c21186c08e57 0x3fe04980ff004e 0xd1438484ad0a31) (w 0x92c37944238776 0x13bc21184ad842a 0x5ae0b580ff0126 0x108e1e681170de1)) (q (w 0x101a013c0270125 0x22b43e883270762 0x139c29b84871396 0x272c20144878712) (w 0xe242de8a3112d2 0x1a9c21185198d7e 0x1c0c2438251115a 0x121e26884ad0e0e))) (q (q (w 0x1b061e6826314b5 0x5ac07f84870125 0x1b644024027804e 0x3fe05083450292) (w 0x177c2b6860d0a11 0x3fc049416b8bc6 0x1c4c1258200890f 0x68236cc4dd0a36)) (q (w 0x82435f849504de 0xc7c39141a18dae 0xfd413b87810076 0x41408f8a0d01a6) (w 0x17e400e866d0342 0xe8c2f7878d0afa 0x291436b88ad06c2 0xd141ae82150e26)))) (q (q (q (w 0x139c29b853507e2 0xe3a0d0c08d0db2 0x141428182098876 0x139c1ae841b0342) (w 0x23ba1fac3f10192 0x14cc2f7898b10fa 0x29140ae84af06c2 0xd1410a81a10e26)) (q (w 0x139c04686d90a6a 0x24c013848707ea 0x140c102838e8343 0x14d417e81a10a0a) (w 0x324273835d0a6e 0x23436c83f10126 0x22b20d0c027090e 0x24c0d082510496))) (q (q (w 0x1c4c37e86a88343 0xfd652287d0840b 0x64c21d871b0759 0x141429983ad871e) (w 0xfd410a8887094e 0xfc4273835d0ff2 0x92c1fa44a78a36 0x684102851b094e)) (q (w 0x24c24380270192 0x14141d6846c8343 0x1c4a1d6c6e10ff2 0x13b407f83f5895a) (w 0x68601380930342 0x156c3c787b30ecd 0x52440287430b4e 0x29bc1d889630eba))))) (q (q (q (q (w 0x14fc12c81e109ce 0x11b604981a1004e 0x1dca243c4e714e9 0x1c243c7883b054a) (w 0xc241e3829b053a 0x1bc447285db0ae6 0x45c39580cf11ba 0x1afc24386a7115a)) (q (w 0xd427387071182 0x139c10280a30a36 0x11b40d080270126 0x7843c3820c8147) (w 0x1aec04d83f5040b 0x252c3ae815d090e 0x24c05184d109da 0xd52013c1a1004e))) (q (q (w 0x20d4284409382d6 0x28410240a383f6 0x220433089bc82d7 0x1e020d0c3bb0efe) (w 0x1efc3fc827f0326 0xe3439d419384a2 0x1a620fdc0270456 0x7ec0d0877114ce)) (q (w 0x9541d643f5804e 0x1c2c10a824b110e 0x7ec0d0877107ea 0x9c37784e706ba) (w 0xe2c11541a187e2 0x3444e2880483f7 0x17542b985a70b6a 0x111422381e110a2)))) (q (q (q (w 0x7ec34c83450142 0x1fc41c4873a84ab 0x1c2a1d6c755042a 0x6843aa83ad04aa) (w 0x179c1b041a1804e 0x85449b87fe84ab 0x1fb4113870b0496 0x111c1a283bb04aa)) (q (w 0x9562768771088a 0x784052885111f5 0x8544d843ad868a 0xeb438583f58496) (w 0x9543aa84870d66 0x9e01381a109a2 0x1c0a0d0c29f059d 0x1c1c387825592b6))) (q (q (w 0x7de22681f6859f 0x1b021d6c15b0f3d 0x54c0ce444583c2 0x676246872882a7) (w 0x165c30c84170691 0x10342da85b90f0a 0x834223c1e10292 0x11b60f0844d82ba)) (q (w 0x123a243c3451495 0x16402b44a78366 0x2414218405781f6 0x3ee098827e80b3) (w 0x90c12787810339 0x5ae0ae816a8263 0x17ca0cec15d1479 0x90e0098009001e)))))) (q (q (q (q (q (w 0x28d2231c463096d 0x5541e444ad888e 0x12be277855a8793 0x14262c985e70e61) (w 0x14ce51a88631431 0xd8229fc2a113e1 0x11d4444455b9106 0x50e0a181f28bb7)) (q (w 0xdca354c4e70dc1 0x13c448b437386fa 0xa3614687328d67 0x10a36cc1891221) (w 0xf6c3354043806a 0xa2e14589e28cd7 0x176a0efc44103bd 0x9bc11e44438886))) (q (q (w 0xd260a48348847b 0xbba032c11900c9 0xd401442ef935a 0x176e1c0866a8053) (w 0x2942211c09b0845 0x139c257466b84a2 0x1bbe1c6850a8dc3 0x165c30684170691)) (q (w 0x169c2d681e11076 0x20ec2cb83488de3 0x6b60d685348de7 0x108238dc03b1409) (w 0x94166472393be 0x1304470402581b6 0x27744b347298aaa 0x2334348472b82ba)))) (q (q (q (w 0xf342ad85588e63 0x1aac05287028ab7 0x1dce2738a028e67 0x1e1e26c84cb0a6d) (w 0x28a3d9c3d3065d 0x28e0a488210f0a 0x1f3a28ec51d0d1d 0x74440e468f8262)) (q (w 0x228c14247cf8502 0x6bc0c247d384fe 0xd2c28a83908fb3 0xf24346434b878a) (w 0x1e343db88ed0b36 0x16f41ba43918776 0xf2612887d2878b 0x1a36130815710f1))) (q (q (w 0x1a823ffc8211005 0x15ec17a481d8432 0x5dc0bc82709053 0x73424f801c84e3) (w 0x1e0400a449f864a 0x119409b4015849e 0x119627680150f02 0x16642b6801b1005)) (q (w 0x5240a38a2b0c22 0x200a00dc15d03c2 0x26409281478b52 0x6c48c85668b53) (w 0x12fc391483583c2 0x1baa391c8e1041a 0x1c8a431c13f0df6 0x25aa391c7290986))))) (q (q (q (q (w 0x11c4107886b93be 0x574514857104b2 0x3be10a80ee90eb 0x3c2440c15d0e45) (w 0x21e08a8113010e 0x1caa078c59b0ae5 0x494067411584c6 0x220e1258a4c8e57)) (q (w 0x126a444c9ef0dad 0xfc160449b807e 0x4ac2ae858e8583 0x15761ee87b28257) (w 0x280a2c7c1cd0f51 0xe1c16847a986fe 0x228e26683708f67 0x10aa083c107019d))) (q (q (w 0x55c23d48ab8876 0x22b6229849c88f7 0x226621688990855 0x23c411fc23f03ad) (w 0x259245ec95f1152 0x116c11d48cd87c2 0x14b41aa852901ee 0x3de28783450696)) (q (w 0x14e21a5c39f0805 0x9c382439f849e 0x23761558370919f 0x216080808501e5) (w 0x23761eb837d11b9 0x23861be83d711d5 0x1b8a0bdc04102f5 0x9c4e448e5804e)))) (q (q (q (w 0x23c626f843491db 0xcb2449c4e71125 0xf441a5432d87ae 0x228e26388a28697) (w 0x312482c81f04fd 0x13c41b8837707b6 0xdf41a582b11126 0xf5c01689fe9217)) (q (w 0x242c487c395001e 0x242e1be834b0562 0xa52488c8e105d5 0x2444158890b121e) (w 0x16d2485c37d0696 0x242a051c10d0146 0x24485c37d0b7a 0xc062490f8026))) (q (q (w 0x58c15287228007 0xcf40ec807e82c7 0x13ec239888e83b3 0x1c0a27dc453081a) (w 0x772391c66d00a2 0x50a0bfc17902fe 0xa541b84143846a 0xc8c22a488f8526)) (q (w 0x144c28881de88ab 0x245e0c7827c9223 0x1de248cc34511cd 0x4fc21849378d0e) (w 0x1b8c27b82af0276 0xf9c1f189d68277 0x1ace35988e49297 0x2da377c43d0ddd))))))) (q (q (q (q (q (q (w 0xe9c20040b78492 0x239610c86ee8803 0x1b5c12584eb1111 0x1f04213864892a3) (w 0x239442186f50dfa 0x13a444486df071a 0x5f423686d70426 0x8dc323417d8d12)) (q (w 0x1f064f983f2884f 0x1bac444c43b0a15 0x258e344817d0432 0xa9e20f82a70839) (w 0x1a9420ec2490401 0x23404e80970dae 0x27dc0ff4097827a 0x1a9609c813d09d2))) (q (q (w 0x25b6464857501a1 0x1954092857d0935 0x85427486a512f2 0xfc04b896d0dae) (w 0x126e25c8716812f 0x20843c284290931 0xfc0684717829a 0x1c5e04e87170aea)) (q (w 0x1b5c4a8c21512a1 0x25e04b86f90e2e 0x1be238bc1ef12a1 0x25c38b895188a6) (w 0x16bc2bd80d0812f 0xfc04e81e10932 0x215e42b816e8933 0x4404b84990c81)))) (q (q (q (w 0x16b204bc00d000e 0x12660f085a70de6 0x1bce21d80270275 0x18ec0a484991009) (w 0x4438b86410de6 0x24a379c00d000e 0x4ec0508093868a 0x25b600d86eb0876)) (q (w 0x1a9404688a70e55 0x13a410a820312f2 0x1902101c139027a 0x1be44a8820312da) (w 0x3400380110de6 0x258a04bc0970dbe 0x25c101c689071a 0x23644f840978dbe))) (q (q (w 0x3409f84ef0276 0x1bf44d2816e8277 0x1be43798773007e 0x4ec31d818102ba) (w 0x19040a483890406 0x1c04b86e7042a 0x215a09dc011001a 0x1be43798805007e)) (q (w 0x10ec31d818102ba 0x85432081490276 0x4400680070406 0x1acc0c086f88277) (w 0x4ec285843b0c76 0x4404b86e70712 0x23fa09fc00d000e 0x154c11786fd02ba))))) (q (q (q (q (w 0x4fc36b84e903fe 0x142c37c843b0c76 0x441c4813b0d66 0x4e40068007027a) (w 0x442f980970dce 0x14ca04bc00d000e 0xbcc201413984c6 0x143c493849c8277)) (q (w 0xdc209ec45308e6 0x20e209fc4f106fe 0x17ca101c381017e 0x98c3614381870a) (w 0x13c41bb449d86ba 0x127404b82950526 0x27c2b043818702 0x77c294449d8122))) (q (q (w 0x10ac0dc84908a67 0x3742f941b98862 0xd740cb442b852e 0x89627482248d4b) (w 0x25841c086a50c79 0xb9c16d82e1044a 0x198c3864381812e 0x18f62dc887d0c32)) (q (w 0x223c352c3830be5 0x1acc1d8863c8d67 0x18ec278815d048a 0x25c1c086410856) (w 0x139c27287f08703 0x11c42fb850d086a 0x151c12985450c76 0xa5414982971432)))) (q (q (q (w 0x784320442b812e 0x178221ac2150416 0x1fc42fb84e58a1e 0x196c43e8797086a) (w 0x13c41c0842b0cc6 0x207c14243818d4a 0xec4359442b84fe 0xe0604b84f10702)) (q (w 0x17ca21ac11f05e1 0x1dec35e454781ca 0x1acc32dc3b107d6 0x25c27a82150c82) (w 0x151e2a383810c06 0xdec36e826f0189 0x132427486410cb6 0x13d414a82930a8e))) (q (q (w 0x25c1c086030192 0xdee1ec813e818b 0x90c21d81810c75 0x1fa42fb850b0c82) (w 0xdd410c87b3070e 0xa4c1bd8961018a 0xb6c17382e1052a 0x3161c08603012e)) (q (w 0x17da14ac43b13e1 0x126c2ef438191da 0x129224dc3551186 0x10c22a3c325039a) (w 0x5540ae863b0876 0xa6c2214431852e 0x1864209814512d6 0x16d42dc87850e5e)))))) (q (q (q (q (q (w 0x83232dc453050e 0xb9c12184ed0862 0x25c14982db05c2 0x12e428885130cb6) (w 0x13b414a863b097a 0xb6c17082e70486 0x12e614b80970526 0x83232dc38d1085)) (q (w 0x208c2b085a103ca 0x105415281450296 0x20ec30584770842 0x1924327881910fa) (w 0x12e420685e10caa 0x13b421882950c76 0x114c14982870b9e 0x3144e482970486))) (q (q (w 0x25c17382db05c2 0xa562778294850f 0x192441d89670c76 0xa1c301850f0bc2) (w 0xb8417382430526 0xe0414b809705b6 0xb6c17082e7018a 0x1f1425040c5812e)) (q (w 0x18e2143c4530bc2 0x312022c04b008a 0x4c025c32f0012 0xf4c149c331072a) (w 0xe2420185fd0812 0x10ec15689f4852f 0xb9e11b8a4885c3 0x5ca1c0c4370969)))) (q (q (q (w 0x10340da439593d2 0xad447941b582ba 0x10342f8443189ee 0x8e422d85308943) (w 0x12e61de81a68473 0x1f7a250c1490941 0x295a27bc383087a 0x10f4381446788ce)) (q (w 0x17f61dd899c8b9f 0xac615882ab0011 0x6e416c831105c1 0xbcc4eb42e19156) (w 0x18e61c9830f0c07 0x1e342cd892f06c9 0x4f44a3880a86cb 0x14ac3dc87a2827b))) (q (q (w 0xa14141822f04b2 0x143c229813d0386 0x13c434d8868827b 0x102419a87aa8a57) (w 0x86416743358806 0x1c2234dc3f1092a 0x1c4c381843b09f6 0x1c3c53588450762)) (q (w 0x1c441c5850b0d36 0x1a962958705004e 0x19b438081cd050d 0x143c18f833b0876) (w 0x142c34d87030e1e 0x1c1401387110716 0x2302143c6a50a56 0x1c4c27685d70992))))) (q (q (q (q (w 0x233a143c219050e 0x25aa295c7111126 0xa1c4a746578cae 0x1df43dc85e08d37) (w 0x132404446a58a1e 0xf64278886911c2 0x2fc35f81150e26 0x10f4387838b0c62)) (q (w 0x1a6c23f843b0e12 0x864381838b0c62 0x1ace40c85e08d37 0xf5c1e8887f13ad) (w 0x1af61c5887e87af 0x1c4c35e82970e05 0x16ec2c480648d7b 0x5740da820f028a))) (q (q (w 0x1bfc381843b0e12 0x238c2a640658e16 0x162412c80648b13 0x73410c88430992) (w 0x13b41c5870f08a6 0xbb42e786a700e2 0x1e401982be80cb 0x1c0c391843b059a)) (q (w 0x11fc1c580650cda 0xe9c17c82ff0e22 0x275c35e89cb0c72 0xf4c1ec83dd0d7e) (w 0xce1d8871307c2 0xb3a032c43b0e05 0x10dc38483f109f6 0xa1c35f86a50e1e)))) (q (q (q (w 0xcc1d8821908fe 0x1c652380338a56 0xc444fc843b0681 0x175c264854b0dba) (w 0x1e61c5850b09da 0x19b403c876b0e25 0x29ac179831f08a6 0x1e603880330e1e)) (q (w 0x1e4143c33b0e05 0x864388803314d6 0x19041a8843080f3 0x23840878501087e) (w 0x139c4e588cf09e2 0x1a6c1c5807100f2 0xce10c82550066 0x79c411834d11a9))) (q (q (w 0x1e60de818480e3 0x281c24583a313ad 0x15c443a89750e12 0x224c12c868b023e) (w 0x9b41ff89850d7e 0x233c354894b0a36 0x1c4436b8781049e 0xc44203410f901a)) (q (w 0x43c383837f1396 0xffc354894b0ae2 0x1b5c3c0826d049e 0x1c44467851b101a) (w 0x33c0d28572821f 0x1a2c3848a07022e 0x224c09882511106 0x13b445a84710dae)))))))) (q (q (q (q (q (q (q (w 0x252c354897f0d7e 0x1c44467810f1452 0x10ec08a8708821f 0x43c389880d0a02) (w 0x13dc387838309e2 0x145445241a58e22 0x17242e3859f13c2 0x5744898656849f)) (q (w 0xafe4b5861d10fa 0xbba167c7b512d5 0x22941da8811028a 0x97416784bd0896) (w 0x197c22a82bf04c2 0x20ec30c87850c52 0x1c04206896b0c2a 0x1bfc280843b0e12))) (q (q (w 0x43c389880d0e16 0x13dc387838309e2 0x43e3818711119e 0x1c1c38881a50a31) (w 0x1c0c38888cf021e 0x69619b8462821f 0xafe43e86170f4d 0xb3e0a5809f138d)) (q (w 0x100a177c3a713ad 0xbfe49088af1352 0xbba19bc3d70805 0x248417f833707a2) (w 0x100c186860285df 0x1e94290813f080e 0x1bea09fc3d90a96 0x102217fc3ef0996)))) (q (q (q (w 0xabc04443378ce2 0x1ea445184c90556 0xd06278837d07b2 0xabc17084cb0a01) (w 0x1c0c1c484950876 0x114c359434d89e2 0x1254380810f0a1e 0x21ac51b43d78e12)) (q (w 0x153c06e82590e12 0x11c41ec84c90996 0x1c0c1bf84f1027e 0xffe12c8a3687c3) (w 0x1f4336804113cd 0xa8416382c30366 0x136c46e837b091e 0x187443e83ff0dba))) (q (q (w 0x1c3c0df870912d6 0xf8450180eb095e 0xf64019868b0e06 0xdfc278813f08e2) (w 0xf5c2e7870e827f 0xdfc2788501037f 0x9541eb870e87c3 0x33212ac3e109fa)) (q (w 0x18642bd84210e36 0x45c2ac85b90b76 0x1c0c19c891d0d7e 0x1c3c17786a7140e) (w 0x103412a83d702ba 0xcc345870906fe 0x27d417c833484ab 0x22042ad82a10596))))) (q (q (q (q (w 0xd141c4833902ba 0x1fec38787050e06 0x1c240878255037e 0x12d40cc8078837f) (w 0x124a03cc223096e 0x1c220ccc4b103a6 0x95615082af1332 0x1b5438487011031)) (q (w 0x192441d82551146 0x43c38784530706 0x15340c3878085df 0x9f219ac4710886) (w 0x19b213ec54d094e 0x1a9c090824d1136 0x1e0435f8a4b0fb6 0x9f21ebc6d704de))) (q (q (w 0x11c418b881913ee 0xd141eb854d0a9e 0x13b42648a4508a6 0x9f6384810f092a) (w 0xf5e1a283d704fd 0x1324276826d0319 0x19641eb8706831b 0xf8638286d7031a)) (q (w 0x226c35f817b0cd9 0x17bc2be83e1119a 0x1b5c0c686590efe 0x158a1f0c7050d16) (w 0x1e3c0ad82d712f6 0x15cc1b682cf135e 0x4740bd80410aea 0xf2c1e381c30cda)))) (q (q (q (w 0x9a435f89771346 0xec42a7896504b2 0x1c2c37f868b07c2 0x196426484ed021e) (w 0xb3e36b8705031a 0x9bc35f81210fb5 0x226c13f8a450cda 0x196416780330e0e)) (q (w 0x1b5c2648345031a 0xef44f6418d8e0a 0xb3e36b83d70762 0x1c1c1ebc5530e05) (w 0xd1442342cf859e 0x48428682c487c3 0x23dc195866d0b12 0x140c08783bd0506))) (q (q (w 0x9b4120822f09da 0x1c1c36b82cf0cb2 0x21c41f9424187ae 0x1624192850d0887) (w 0x19b419583b10e1e 0x1afc4ae87ad12ca 0x9b41eb87070482 0x140c167822f0cb2)) (q (w 0x13b408786d7031a 0xc941fd418d8e0a 0x1dfa120c129003a 0x23dc3c68523148a) (w 0x127c456866d0c52 0x70c08784530dae 0x13b449f81b6859f 0xfee32c828087af)))))) (q (q (q (q (q (w 0xf5c238848d059e 0x1afc13786d70876 0x1c141a2868b108e 0xf5e0c682190e06) (w 0x206422ac9f70501 0x1afc1378453059e 0xb3e1a2810f108e 0x118e32a897d0c91)) (q (w 0x67c29889110a59 0xb3a247c22f0cb2 0x1a2c1eb870908e2 0xb3e382818d0432) (w 0x14341d8859b0b61 0x574167854d0aa2 0x9bc27683d70e12 0x43c34588470d7e))) (q (q (w 0x63410c8705068a 0xf5e0f2847a859f 0x52c3c7820b12f6 0x5ec1ca836d0ae6) (w 0x124e0e68041023a 0x127e10783d70415 0x13040a586451385 0x129e105897b093e)) (q (w 0xa1e01d828700fd 0x3cc235800502a5 0x40c07e83a1074e 0x129c0b3842881e7) (w 0x1e143c7820f0416 0x23406885750ae6 0x19b402e828701e6 0x1e0435f81870926)))) (q (q (q (w 0x9cc13b826904de 0x1b5c38586ff04b2 0x63410c868b0a4a 0x1254167870708a6) (w 0x183c20340f3821e 0xe841d389d707ba 0x3cc3818389052e 0x3ce24a82cf0e0e)) (q (w 0x28b419c83dd066d 0x3cc38787030712 0x66c1cb810081fb 0x12cc31c830f07da) (w 0x225c1c0866b132a 0x12043438957086e 0x1c1c08785250dae 0x7452280f08207))) (q (q (w 0xccc4eb866d0a42 0xfea078c329067a 0x19b42a681db0912 0x15cc43e801d07fe) (w 0x29143bf859b0bde 0x57438384ed0dae 0x1c3c07e81030e12 0x864345870501e6)) (q (w 0x119c4504153831a 0x8a425a89d70912 0x1b5c291852103ae 0x1c0c21e80f102a6) (w 0x1c1c081870902ba 0x1a2c079870f01fa 0x3c6382818d0432 0x25aa079c3eb0479))))) (q (q (q (q (w 0x1e3c41d83ff1292 0x1fc02f82d481fb 0xec0ed833d009a 0x15cc00e80d30cda) (w 0xe0c17f870901fa 0x1c1c08f8703087a 0x3c407986bf027e 0x252a02fc6d709da)) (q (w 0x1a1c4ab84370b66 0x4fc38386d70902 0x1c0c1c180ea81e7 0x3c402f84c90207) (w 0x54e38f897680bf 0x8641c3850b0656 0x13b436b805f0d16 0x193431a405f81e2))) (q (q (w 0xc9449e84a5097a 0x96413488f70cda 0x3c4229813f0e0e 0x70c087805f0e1e) (w 0x59e36b821902a6 0x153413f81b30cb1 0x21a4264815302ce 0x3c427686d70432)) (q (w 0x23dc120866c82cf 0x15342a885230762 0x17c38784ed0dae 0x1a2c078813f0e0e) (w 0xc942ff418d82ce 0xa1e238870f0252 0x47c456844f0c65 0x153c1d883eb0d7e)))) (q (q (q (w 0xa1c33688f70a46 0x13b436b818d08e2 0x4fc383805f0e1e 0x59c345810f01e2) (w 0x15dc00e418d8386 0x23dc33682878b8a 0x1c3c36b818d04d2 0x3c409f870700be)) (q (w 0x1c3a0c6c1670d16 0x4fc383805f050e 0x9a60b3868b01e2 0x1c2451b899f0b75) (w 0xa1e08f87030876 0x3742fc80fd0e11 0x140426484cb07fa 0x1c0c1c184ed050e))) (q (q (w 0x1a2c09f8707023e 0x2632143c0f102ce 0x11c320806f06a2 0xc7c03f807b009a) (w 0x6343818383050e 0x9b412c80f1020a 0x1e04134866d00ba 0x47c46d40478dae)) (q (w 0x4fc38381670d16 0x116c22a406f81e2 0x24242fd859d0f2e 0xa1c12d825f07fa) (w 0x1c3c38586ff00de 0x47c0c6810f00be 0x1a2c078813f0e0e 0xeda037c04702ce))))))) (q (q (q (q (q (q (w 0x123c2e986530c02 0x123a03dc11f1212 0xc8c140807b114e 0x1bfc023806f0642) (w 0x17c38786d70e16 0x43c078813f0e0e 0x11e0c681670d16 0x1c240ae84630a59)) (q (w 0x11c41178659091a 0x153c2a882810a1a 0x11c35f826f07d6 0x43c07884ed0dae) (w 0x12ec3f74047831a 0xfe202fca070f3a 0x71c30088110642 0x2064316861b0472))) (q (q (w 0x1444289833512d6 0x1be0ae840d08a6 0x153406f82590211 0x162c238847508ee) (w 0x178429786551032 0x1afc176811b00de 0x10341d883eb1296 0x2634229870903da)) (q (w 0x1324266870f0876 0xe0c07287fd0a16 0x1b5c38586ff0e06 0x1a9c09f870709da) (w 0xa32037c10f008e 0x239c0ad829d0536 0x4941e0820d147e 0xc8419183ce80f7)))) (q (q (q (w 0x11c446187c7068e 0x9bc2a785510a1a 0xec43c7807b0d7e 0x114c02f88c5118e) (w 0x13b429e870b0dfe 0x43c353812506ba 0x8643458047140e 0x17e09f870700de)) (q (w 0x19b414c866f0e05 0x35417a889d0076 0x13f407e85730bb2 0x49450381030992) (w 0x86434580470d4e 0x13b409f870700de 0x17c38780f30e12 0x17c1c1870280bf))) (q (q (w 0x281c092891880bf 0xe241c687070d16 0x1c1402386a70e06 0x173c285406f80be) (w 0x132452285e480f7 0x864345870301d6 0x1c14037804700f6 0x3f42ec407f80be)) (q (w 0x13241a28a0706aa 0x1c1c01985cf1406 0x13b417f870900fe 0x1bc02f8705008e) (w 0xd1450388e680ff 0x45c06ac68b0e0a 0x11c35388c10d7e 0xcc345805f09da))))) (q (q (q (q (w 0x101c17983ae81bf 0x281c3e883b1052e 0x149438180df0a42 0x1fc0378047021e) (w 0x1c1c019805f0e0a 0x142c032827c81bf 0x49406a40e59086 0x37c07282190d16)) (q (w 0x1c14037807f0e1e 0x11e02386a700be 0x197443e885d05f5 0x12d4238871d0cc6) (w 0x7433681db067a 0x166c3878573087a 0x1f84384815d033a 0x11c38983bb021e))) (q (q (w 0x17e38182190d16 0x14a4296845f0475 0xc6c12e82610ca6 0x17c2f280f500ce) (w 0x43c287870b0776 0x11c38982190d16 0x974130823a80bf 0x198c43e849e80df)) (q (w 0x14b422f806f04a6 0x143c38586ff0a52 0x1edc037854480ff 0xd7c16285f908be) (w 0xd6206ac50f07ee 0x38c1a985d10536 0x1684106857f0986 0x1c3a06fc26108f6)))) (q (q (q (w 0x5cc0e181cb0702 0x51422f8a2b0e12 0x11c418f830701be 0x28042a2851707e6) (w 0x1edc3f9860b0c02 0x193c329887d0b32 0x32c03f86550c92 0x1c2c37f80d5023e)) (q (w 0x43c02387130a1e 0x1a2c04f80910136 0x102c06e407f8432 0x1c2430587030826) (w 0x114c2f084fb0c9e 0xa3206ac10f0a1e 0x20ec0af835513a2 0x104414e85990fda))) (q (q (w 0x18142fd85f908ba 0x37e1f9879b0f82 0x2312071c199096d 0x38c22880211262) (w 0x1afc48380df063e 0x1c240ae840d13b6 0x140426584cd01ba 0x143c3858703087a)) (q (w 0x1c4c10c868b021e 0x17c38284f1008e 0x10ec165402180fe 0xc7c41d870304aa) (w 0x1e6c32482990e12 0x114c2f080d509f6 0x43c28780210e1e 0x17c38280470e26)))))) (q (q (q (q (q (w 0x1fe15787028043 0x137c06ac0dd0e05 0x13c41d8807f06e2 0x1fe02f87050042) (w 0x83c294845f06b1 0x185443e8797135e 0xa8420684210c3a 0x143c38586ff1146)) (q (w 0xb7a06fc15d021e 0x14b422f845d043a 0x21f43cb865f0a52 0x143c30e86150c32) (w 0x1c3c2e7850081cb 0x1c2c37f80e512ce 0x37c0ae84f1021e 0xed41df807f0e12))) (q (q (w 0x17c38280210762 0x1972010c0470e26 0x17e2a18663057e 0x14a403fc2ef0e05) (w 0xec41da83bf03be 0x17c130825d0dfe 0x13ec387810f0a1e 0x37e387815d021e)) (q (w 0x1c3c06f883d0e09 0x11c3898021021e 0x1c0206fc02100f6 0x8420d80df00f6) (w 0x141a03dc0470e26 0x19427781b70996 0x8403d870908e2 0x114c495870e80cb)))) (q (q (q (w 0x143c12b40df821e 0x37c08780470e26 0x1fc2f040df8042 0x1c141d8892b0e1e) (w 0x19406f871d1402 0x1c4c287807b0e12 0x86010810f008e 0x20ec3db824f054d)) (q (w 0x1ee11785fc80cb 0x19641268485112d 0x37e224825280ff 0x19b429681db1129) (w 0x22a40e9865881cb 0x194c07240eb8f5a 0x1f6c18d82590252 0x1c141dd834500ce))) (q (q (w 0x1c0c40083830d16 0x43c02387130a1e 0xeec21740e58042 0xe0c382852901e3) (w 0x143c37f81df0e06 0x3943878021021e 0x11c389826104ba 0x194c3f680f681e7)) (q (w 0x1dfc18d85e710ba 0xed438183830e0a 0x98412e810f0e16 0xefc3048a0081ef) (w 0x3f608784790642 0x1c3c07e80f701e5 0x11c389802101ca 0x3ce1dd80de81cb))))) (q (q (q (q (w 0x39438183830e0a 0x8408780470e26 0x26c22f806e8043 0x1f4403385290a5a) (w 0x10ec26583650c92 0x13bc287870b095e 0x43c0238713037e 0x8438380330d16)) (q (w 0x61c1eb40338e06 0x964133820b041e 0xfbc26580d480cf 0x8438381bf06fe) (w 0x1c3a037c0470e26 0x1c1c0df806f069a 0x1be02387130042 0x19b206ac3891111))) (q (q (w 0xc7c19d84530ed6 0x1c3c3818389080e 0x1c1401983b1021e 0x1c1c023871300de) (w 0x28b438140478042 0x1bc38280330762 0x860108707008e 0x1e2a019c7910f61)) (q (w 0x11e188830d0f4a 0x13c41c380bf0511 0x3961ec86ec80df 0x22207bc2b914a9) (w 0x6f424840898a42 0x1aac058869081fb 0x2fc06c41038e06 0x88c0c887d8820b)))) (q (q (q (w 0xddc1638a0a8213 0x10e4068415b94c2 0x1a4c04c86ac82bf 0x17c20b9c70502cf) (w 0x6361ab84c3097e 0x1bd20ccc0c50c49 0x148c4204097812e 0x6f60138692833b)) (q (w 0x1adc3a6834505cd 0x86c51d41bf8eea 0x7740d8808683bf 0x11a41cf408782fe) (w 0x94c0d58a008363 0x44e07381128357 0xfba0eec863012d 0xf9403741ed89ce))) (q (q (w 0x86e38b86e480df 0x3ba023c3e7008d 0xea41e440ef89ce 0x1e608480788447) (w 0x77a0cec4d90339 0x7841a441df8882 0x57e064815e8473 0x15a11dc09b1231)) (q (w 0x13bc17040578232 0x1a7c05087108233 0xe841ea8404849b 0x1a841148374849f) (w 0x9564ab89b68453 0x1f220d1c1a302d9 0x5c2f84257846e 0x214c0b784990032))))))))) (q (q (q (q (q (q (q (q (w 0x10340f0815d134a 0x1ce411780178292 0x1b7c10c892b1152 0x85c45e40198716) (w 0x6636f80190e06 0x1e242d0852f0d55 0x79421082a50ac2 0x1e142ea8619082e)) (q (w 0x24542da85b908fa 0x1b1413183cd0ab2 0x1d04287801900e2 0x135c2068027068a) (w 0x1cec282881502ba 0x175c3a1838b0e2a 0x1ce421f821709d2 0x85c282850b09de))) (q (q (w 0x6638184e90716 0x23f2019c0a10065 0xc2440285af1062 0x8341b1836102d2) (w 0x7841a2878f0f1a 0xcc068803f007a 0x28447d80a10e76 0x8544484169868a)) (q (w 0x1f5c48b81fe84d3 0x109424684dd033a 0x1cc20cec5510a9e 0xec43e881ff84d2) (w 0x143c0ff88c284fb 0x22ec13e819d0e86 0x1b7c10a85031162 0x3240138741068a)))) (q (q (q (w 0x13bc105815504b2 0x1c0c106815d0e72 0x3420cec169102e 0x57a0ffc03f013e) (w 0x1b7c44582690e62 0x96413ec2150192 0x6740f087030afa 0x25ec033419d90fa)) (q (w 0x15f40ce81ff04fa 0x1c5439d86df10fa 0x1cfa0cec1690e06 0x22f40ce86550bc2) (w 0x5a438182150dbe 0x67601387410a1e 0x6760ce87c30d89 0x5a438186df10d9))) (q (q (w 0x1d0c0b48703042a 0xf6c09d891c84fb 0xa1e10b85048277 0x1a7a144c10f101a) (w 0xb0c404428d8432 0x14842a5828d0a16 0x11c4d988f5016a 0x13b42018a6b05e6)) (q (w 0xa3634f837f07b2 0xebc29089d90a9d 0x45c201840705e6 0xf641bf84f10d72) (w 0x11c20342998142 0xe841d389b3008f 0xa9e1ec837f0806 0xa9c1d742998532))))) (q (q (q (q (w 0x1f9c14c813e854f 0xa3429e84f1044a 0xdfc20182a70a42 0xbcc203413f87b2) (w 0xdfc1ec813f0806 0xe9c50f86b8827f 0xa2409f874f0812 0xf4c4d983b109da)) (q (w 0x1d0209fc38b07ba 0x4fe1e9813f1372 0x27e4146c43b0e81 0x142c53583110956) (w 0x210c264854f0a96 0x4fc10c84ed0716 0x7de0f081f6827f 0x4ec48e830d1365))) (q (q (w 0x80e1c5820300de 0x2f4087804f0bed 0x1d9404180d91466 0x142c06a89530592) (w 0x1d0410c83390676 0xa6609f87790716 0x1c42153ca730ec9 0xec4101874f143e)) (q (w 0xf7c4d983a70d72 0xa642048a6b07aa 0x2ac00f42038716 0x1d0214cc4e90bee) (w 0x135c48682990092 0x80c0f7828909d2 0x2f42fb42998716 0x243414c808301b2)))) (q (q (q (w 0x7bc274828909ae 0x2f610c838b0406 0x941b78313006d 0x144535840901b2) (w 0x9606a838b0676 0x1dd405e81150da1 0x3543b2813f0ef2 0x12fc4e7403792b6)) (q (w 0x14640185f10b5e 0xde10c80370e81 0x2f616582f913e9 0x2084401809d0471) (w 0x16e430c85970b6a 0x43c406893a81b3 0x4fe06c820c822b 0xdc34f811503c2))) (q (q (w 0x80e3a0838902ba 0x254c02089cd12cd 0x222c45e867f0eea 0x1b440f0810f042a) (w 0x83c2ac820d04b2 0x57401b869f0df2 0x43e10184ed0ef2 0x1d044ad89670ee9)) (q (w 0x186410184ed0ef2 0x362101c10f0b72 0x80c10a871103c2 0x43e01b869f021e) (w 0xa843a7867b0b4d 0x235c14a80dd100a 0x12bc27181150996 0x13bc01b869f0712)))))) (q (q (q (q (q (w 0x7f201bc10f0eca 0x9a41428183103e 0xde01b8740821f 0x3a607483a10739) (w 0x76208ac15d0c25 0x57410241d980ba 0x80e3c6877e83fb 0xeb409788030b4e)) (q (w 0x80a102c1e1068a 0xc9409542038776 0xe41fb80a7012a 0x17642fc8803110a) (w 0x1cb406482030b4e 0x1d6c1dd83ad088a 0x4ae0f08345006e 0x4ac34f824d0381))) (q (q (w 0xdc3ad83450776 0x3ea095c71103c2 0x15b40f9822f0432 0x78407dc5ef10fa) (w 0x7060a48a6f0d3e 0x1de411782191441 0x7060e0877e83e7 0x20142b381f30d3d)) (q (w 0x1d6c1de86d103c2 0x7ce0e08149006e 0x20ac14d828b06c5 0x1dbc0f08345025e) (w 0x20843c688310a12 0x5240f985a70b5e 0x4ac0e083b90766 0x1d6c1a2872d0eda)))) (q (q (q (w 0x1262095c711006e 0x734021412f853a 0x157c021c16f02da 0x7dc05080a7012a) (w 0x7840958a5d02ba 0x1c440a483450e22 0x70622387108257 0x8320f9c2191151)) (q (w 0x1c440f0815d0382 0xec41dd89368383 0x1dfa101c0370eb6 0x7840fb824d01f6) (w 0x70438887650406 0x1c440a4812b0eea 0x4ae21b888681f7 0x13bc07d828d110d))) (q (q (w 0x10ec2ee41c18eca 0x7243a541f789de 0x20ec2cd81330eae 0x15cc1b689eb144e) (w 0x7409480410aea 0x5741a287290546 0x208c2b141c9881a 0x289c3c7841705ae)) (q (w 0xd142ba85730f0a 0x992101c40d02ba 0x208c10780010eae 0x5743c7883b0266) (w 0x28941aa4133881a 0x4cc2ec876105ae 0xeec1d9820303fe 0x1ca41518163077a))))) (q (q (q (q (w 0x1182099c15d068a 0x51420a816d08ae 0x15843ab86230b42 0x18640ff820f0ac6) (w 0x1644303887d144e 0x17ac0f381e50ae6 0x1e7c2cd85ef0bce 0x58c20681330efe)) (q (w 0x1d6c1a2872d0eda 0x4ce0e0815d006e 0x10540b6804308c1 0x83c3ab85a1028a) (w 0x79443e86190ac2 0x1e7c2f785eb03ce 0x574396876d0efe 0x17643b085910266))) (q (q (w 0x10343038417068a 0x79c310416d8382 0xd14396879f02da 0x1034303841702ba) (w 0xa942aa416d8382 0x7942cd816c83cb 0xd140e0815d081a 0x14840c8808682db)) (q (w 0x206c4b2886d04fe 0x1de413786dd00d6 0xec41de83bb0da2 0x4cc34f821702da) (w 0xdc3ad86f901f6 0x3041c282b6810f 0x3ec41385f681f7 0x1d3c1c28213131e)))) (q (q (q (w 0x652099c741010e 0x784250416d83d6 0x8540874191814a 0x11ba087c24909d2) (w 0x6aa0cdc19b0602 0xcf403441ab8776 0xb8c044406983b6 0x70617582b08113)) (q (w 0x79635b809b0d39 0x7ae371821300d5 0x1c9c03e82f700c1 0x1f5c12381090376) (w 0x1d4441b878280c3 0x96404682131136 0x1b8c055804500c2 0x2cc0f586c70236))) (q (q (w 0x1f605886ad0e8a 0x1d343a381410b29 0x70c0ed84ef0aae 0xa1428281330ea2) (w 0x1f41fa838b0bae 0x84c371825900c2 0x11405980b109d2 0x84c371888b0156)) (q (w 0x186125827e808b 0x1f613f823f0505 0x1fd4084c18303ad 0x46e10984eb0496) (w 0xa1412584eb0211 0x1b8c08d41098496 0x21f42cc81a28237 0x29425441a382ae))))))) (q (q (q (q (q (q (w 0x7ae3eb80208377 0x153a101c24b0041 0x204210bc4f30a42 0x26d41ad81a90c4e) (w 0x1edc41886550a86 0x143c2d385af0ada 0x75413381128353 0x79c1eb411391ee)) (q (w 0x1ddc377874283ab 0x1bbc36241e78432 0x1cca11fc2190d9e 0xa0c03e81d30cb2) (w 0x93636f82191152 0x70c48d84710229 0x1b7c0b281530e72 0x3ac36242658432))) (q (q (w 0x1aac13281e70d82 0x21c36f821905ce 0x1cfc4168345004e 0x3ae01081e1071a) (w 0x21b412c80f303cd 0x1f2c10c80eb00fa 0x20b401380870dbe 0xd52075c38d0e7e)) (q (w 0xc7c3f98079049a 0x8bc29684430c9e 0x143c49a86c51152 0x13b427c81e70776) (w 0xd1436f821901d6 0x9c043838d0e7e 0x5a03cc7cb105a 0x3ae51981c3026a)))) (q (q (q (w 0x7ca09ac2190032 0x1b14325812700f6 0x1cdc36f8219126a 0x135c3c486ab102a) (w 0x205c07785050e82 0x1ce409a80eb0042 0x7e203dc2191256 0x1ccc11b8191025e)) (q (w 0x1d040f081490d56 0xb44274881702a6 0x79c3ea84ed0656 0x24ac285873900f6) (w 0x1e410c873f0dbe 0x84236876280f7 0x210c28584e90876 0x1ec47280790432))) (q (q (w 0x10ec0758762826b 0x79c47282190a16 0x64603d8079026a 0x662024c0491429) (w 0x5b205cc0490172 0x5b627482190156 0x66407d87bd0e99 0x8402788e502da)) (q (w 0x155a0b6c2630432 0xa1413f8183103e 0x8640f9c4e90a0a 0x7e4117816c83f3) (w 0x92c374416d8042 0x5b411f41f98fe2 0x4d40f3804902db 0x64401081f90eea))))) (q (q (q (q (w 0x1ec472821900f2 0x35c05c816c847f 0x13c11f81990156 0x7e43ba813503ce) (w 0x86403c81910042 0x1cda027c07b11ca 0x1cd203cc6910d6a 0x1e4112807b833a)) (q (w 0x85443687430d22 0xf342a48a3680f3 0x1b1403c88150173 0x13a445887390e86) (w 0x1f4133825910da 0x1b2203cc21512be 0x2e63a287530172 0x4d608f850f10f5))) (q (q (w 0x1b1a0b6c0870e9d 0x5b409a825310be 0x28e205cc0b9106e 0xef43e8808d083a) (w 0x2e43a8875d0da6 0x96443684e91162 0x135c4af807d04ce 0x2e610a8109110e)) (q (w 0x1a8434989350d09 0x10f4084816d0172 0x1e43fe83890706 0x257c03e886d04ce) (w 0x2dc4fe4079842a 0x1e4008800713de 0x299203cc4e9042a 0xd1434e86b703ca)))) (q (q (q (w 0x19f40e48762816f 0x854390889b0876 0x77a05cc769012e 0x37c294852d0356) (w 0xeec18d86530cc2 0x92405c87770a1e 0x9c04380b701ea 0xe241c187590e9a)) (q (w 0x7ca05bc69d0042 0x48c37b40b9842a 0xd1421188e70d9e 0x37e10a82250e9a) (w 0x49429689730ca9 0x1adc0f280df0eb2 0x143c05c822f0492 0x210c0fc87770eea))) (q (q (w 0x842748215016e 0xd403c873f0d3a 0x6fa03cc04f0042 0x2de1ae81e1004e) (w 0xe8419740b980f2 0x25a4201840101bf 0x1b0453786cf0762 0x1a7403c80b903c2)) (q (w 0x2e639f8389009e 0xe842ae88eb065d 0x1ddc14b80b7074e 0x1cfc1c480790172) (w 0xcc4044832e816f 0xf641a084070876 0x2e627888e10712 0x26405c8a730eed)))))) (q (q (q (q (q (w 0xabc26589f08173 0x10ec27184af01eb 0x1702084c4f10712 0x2384201840907a2) (w 0x1adc1d380de826b 0x4243b181350172 0xe2405b874d11c2 0x13c34e873f00f2)) (q (w 0x2e61f18088816f 0x784401812f0941 0x7840ae813e81bf 0x4d602081ce825f) (w 0x10ec27180f50fc1 0x3d6278812f0ec6 0x1a7407a80ff0e99 0x29b425c820c81eb))) (q (q (w 0x29bc3d7853b0286 0x178c43e856d03c2 0x9c043834506aa 0x3d41c1874d0142) (w 0x1cfc3ac869d0ed2 0x1e405bc04f016e 0x3fe05085aa81eb 0xd844288107034d)) (q (w 0x1ebc11a8a6d041a 0x21f41a281e10952 0x1e342f1856d0afa 0x41e05087b10bb2) (w 0x12da09fc1491009 0x12ec0ed833d117e 0xbd41aa86750323 0x15b42bd88310caa)))) (q (q (q (w 0x10f4083813f0b5e 0x103c09b41a78142 0x562328015116a 0x6ae3718751100e) (w 0xbd436388f90ce9 0x16bc3c7857b021a 0x2840a488050b4e 0xbc20dfc0270dc6)) (q (w 0x1ab42d781250af6 0x6fc117825103ea 0x5b401381e10356 0x69e21e80a1034e) (w 0x3d200ac4ed0029 0x4d20d3c079034e 0x11040c4868d043a 0x269406c801702de))) (q (q (w 0x7840a4801b1466 0x15bc294413582ba 0x78406c8a3482df 0xd540c886788313) (w 0x15ec418865505ea 0x78440185af0ada 0x13dc09787650142 0xe0c28084cb01ba)) (q (w 0x290a0c8c4f1087a 0x6440d341ab87d6 0xd620c8c0f500f2 0xd1c14d84c5077e) (w 0xd6c28785431402 0x19543a1847106aa 0x10dc0db87b71062 0x169c2d7856d0df6))))) (q (q (q (q (w 0x1c5406f88050e72 0x69e0a480a10e76 0x6fe26584e70e82 0x1e40e4c1350e71) (w 0xb942da41cf8322 0x26840d341e590f2 0xa04073c1d701ce 0x78442786ab0dbe)) (q (w 0x79412c89db0d8a 0x1fa0d3c50f0292 0x1b7c0d3807f84f2 0x143c42786ab0a4a) (w 0x69e21b88b103c2 0x169c0d487b7107d 0x3fc40282350462 0x6a639d87150142))) (q (q (w 0x98c14080e70d89 0x52403f81a904b2 0x213c35585250dbe 0x69c21b81e10a1e) (w 0x3d40df81cf1162 0x622073c19100f2 0x122439c86591326 0x42a0d3c6df0902)) (q (w 0x1dc34380630762 0x1b1402e8739023e 0x96413787810312 0x1ce202ec1db0dbe) (w 0x8bc37d85670932 0x17413a828109b2 0x69c0f0803b007e 0x5744f2403f83b6)))) (q (q (q (w 0x1bec2b387390b5a 0x9d414084d9045e 0x34a02ec14903c2 0x17413786c5023e) (w 0xfe0ed81a7007e 0x27423d88ef0501 0x50c15d822f011e 0x20842db85671006)) (q (w 0x76c01f85850b0e 0x1cec38a801d0ce6 0xfe0a4874303c2 0x52401f82e50ae9) (w 0xfc2d486aa807f 0x64407a81e101ce 0x1cac355403f80f2 0x69418e824310ee))) (q (q (w 0x43417a86c50ce6 0x169c2d7878f0af6 0x28409a88030e72 0x1b7c00a874303c2) (w 0xfc3a081690e6a 0x1760c8807901ea 0x16ba031c4370391 0x28440186731052)) (q (w 0x1d0c031805d03b6 0x78401f8741002a 0x3d403c81910dbe 0x50c42684c4807f) (w 0x29c30a823880bb 0x37c4d2850f044e 0x20741a2816d081a 0x13b434981bd0d2e)))))))) (q (q (q (q (q (q (w 0x562031c4f109de 0x219403880a704ba 0x57420680df134a 0x14fa038c1e10292) (w 0x1c434b81f109c6 0x1a641a283bb075a 0x143c02e84cb0d22 0x78428084e70d3e)) (q (w 0x374226869680ef 0x78434880770d26 0x45203bc5010996 0x159c238822f00b6) (w 0x29c12c849904ea 0xbfc34b80df095a 0x140426480770d42 0x10f43fe81e100c6))) (q (q (w 0x66c080405b8d22 0x8a42598393072e 0x255c0b2868700fe 0x11b434b84810866) (w 0x1a240f082e70d06 0x18e3508345087a 0xc1418587dd0071 0x173403881f10552)) (q (w 0x784102805d075a 0xeec2878345006a 0x1a4c0de816d00c6 0x1a64348805b0706) (w 0x3d403c804f007e 0x8dc0e182e88073 0xbf401d8683096e 0xa441ba828f074e)))) (q (q (q (w 0x10241c980bd0626 0x10f40de80370672 0xbf4071403f945a 0xfc470810906ea) (w 0x10241c9843d0a7a 0x1a5a01fca2d0672 0xfc350825508da 0x1a443e68339087a)) (q (w 0xa3a01fc6890d2a 0xce414889ab0062 0xbfc53787508063 0x2f451683b10062) (w 0xc621e83390812 0xabc1ec812f0ecd 0x28b420480bd0062 0x1d4a018c43d0672))) (q (q (w 0xbfc02dc0a101be 0x19da018c0310eba 0x1b2408e803b03b2 0x8f449682f101a2) (w 0xb9c1d880330d5e 0x2841a28a6f0eb6 0x1d743a284ed002a 0xc41c483830dce)) (q (w 0x9f439a401583c2 0x37c39c403186fe 0x1d0c050803105fe 0xe401f80150e6e) (w 0x56027807901ea 0xc651683b114dd 0x160409180f90459 0x16bc33a84c9099e))))) (q (q (q (q (w 0x76c13c81d707de 0x38c11b825704ee 0xdc3568173096e 0xb642de83a705fa) (w 0x10244ad843d03de 0x17637183890672 0x19d42bd811d0199 0x4340ed803b0b76)) (q (w 0x1b1c25a82d30142 0x27244b483170626 0x10f429e803100ba 0xce4204839303c2) (w 0x702018ca2d0712 0x42405e80e305fa 0x10241c9803111c2 0x14f41c48339145a))) (q (q (w 0x3743a94031887a 0x13c428084cb026a 0x22e4401403b887a 0x27c405083450542) (w 0x13bc1f784e30996 0xec3a2816b0ea6 0x201dc1e1087a 0x1342c6863f0102)) (q (w 0x4b40ed833d00d2 0xf406880410cee 0xcc35781ff05e2 0xd14364875b05ce) (w 0x1d1422280a1004e 0x784018803b0706 0x3d401c803f006a 0x600a804f00f2)))) (q (q (q (w 0x52018c37f00f5 0xe401f8001033a 0xee03c80f5009e 0x249406681230d55) (w 0xcfc12186730872 0x434362891d0276 0x169c2d7878f0af6 0x1cd405089211006)) (q (w 0xfc0f080310076 0x54027807901ea 0x601c80010e6e 0x51a00ac7ff0ae9) (w 0x1d92018c1e10142 0x132c06e4039825e 0xfe26587e08077 0x3a2026c38301ba))) (q (q (w 0xe4c204405d87aa 0x9c3a34063880e 0x1c6013874480d3 0x1b5203bc0370eb5) (w 0x30c07b403b8076 0x1ee01386ac80f3 0x1fe0b784bb0935 0x1b12040c84b1005)) (q (w 0x1f8a018c031023e 0x1d6c27387370706 0x2760138734811f 0x18e0318a590811) (w 0x21a053c09d0e81 0x1a8405ec027020e 0x33621d87428187 0xda206ec4ef0255)))))) (q (q (w 0x336066821509d2 0x104340833b080d 0x1d0c019838901a2 0x30c537875d0762) (w 0x843a886a10142 0xa842fa4033819a 0x24ac00081190b7e 0x3241a28087103a)) (w 0x1d0c0a4838d0876 0x843a880270066 0xc3819a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,112),(1,711652314142883973),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,154484940881940),(11,69825901068341),(12,123708481151028),(13,7248601141),(14,153938137653265),(15,9002839869819446263945),(16,1474612),(17,1112492474403037317),(18,1013420429426237585),(19,2072663),(20,103374595017791488462569476),(22,999917878961578119),(24,900806793402687513),(25,1144041313307656318),(26,67),(27,16913277052),(28,1135033558256492569),(29,127008023060664),(30,153933305774087),(31,127008828489929),(33,732894656813463928398325792772),(34,7896021699202882084950),(35,9408852909568317645007),(36,7969898764533369086087),(37,8855419053362740609158),(38,15503909065),(39,1253488),(40,306273915075067924),(43,47189743978921096183509524786616369169),(44,628947897750361596845895303334),(45,1035951066040410137),(46,9224385467181551575197),(47,4686022494356817559590),(48,139100973105333),(49,68010047283624716331581464),(50,4605276765716546283459325390469800788362887234),(51,767580556542283579481741475844),(52,139103657705574),(53,828761848111423633),(55,120410952949913),(56,139103255052384),(59,16912449632),(60,8523368657784919023751),(61,139102583488540),(62,1085471976150442146),(63,563009330606276628),(64,1955580069388444925960),(65,972878684850643080),(66,544759510679549846363074371724),(67,16912449623),(68,9408947495057036656859),(69,134155989737688),(71,1008924522353311840),(73,59379466805268),(75,1966243),(78,16980295880),(81,9335043363037600014356),(83,14362935420),(86,9002857885867424587923),(90,9076798003793396162695),(91,16107044917),(92,9408947495057036632279),(94,53332152852505),(97,1144041314113470590),(98,80273342496881),(106,127008694149304),(108,1400676112518234137),(110,16175128757),(111,6912647188),(112,38388006967750141026107440),(114,77078356133924276428005582),(117,101163593424949),(119,16980312245),(120,209465488711767),(121,572025878663061566),(125,968384433152532615),(126,1144046262788145343),(127,68723503702041),(129,900801842580258840),(130,7969961814928152273032),(132,127008694264009),(134,170432825565215),(135,12147990676),(137,67101913865684573723173006),(141,9335137986467121537110),(151,6912647193),(152,1148557008704086178),(153,138550613057660),(155,140204713017532),(156,4685981958111276474399),(157,1013428677844246687),(158,828732158814068839),(159,20669964313),(161,1387177408264028205),(167,828761848849604741),(168,11544076420),(169,1148519071861719197),(173,609136927743874817037295599753),(175,1261117856490397716),(176,1612350795918622767),(177,6912925703),(179,7895909108658213396501),(182,16913186940),(186,37480611392548597035008028),(189,153933708468241),(190,10939588632),(191,131953946140816),(192,68727060881461),(193,1098981675722277045),(194,102266259734690),(197,195719646912557),(198,1531261260258377748),(201,9408979022450364006557),(202,9002839869819446263940),(203,99512312578073),(204,131951194325124),(206,109959686316057),(208,70125372302027993497272452),(209,238047623241764),(213,140204511518879),(214,76473782561672414241456312),(216,139102986543277),(218,59380540506148),(219,1071984270166999137),(220,628947897750361596845895565510),(221,169328817643549),(222,139102583455768),(234,3911007009242331013124),(238,17114095718),(239,4021673968383801278492),(245,103915527094324),(246,139104396042456),(251,1099005316161798297),(252,1139542661617090741),(253,139104731537561),(254,56630687735828),(255,18790686725),(256,103366241173652),(257,16980090932),(260,8597223193022440325272),(264,38388006967746292265304095),(267,1148544913472446654),(269,16980025492),(271,114852565035825549130694684),(272,846776246755074196),(273,9335151503313519001757),(274,15101255861),(277,139104731463833),(285,47830903529497),(288,508960090515251217),(289,119860593524936),(290,20804182054),(295,1013430326641549469),(297,1720444885033271358),(299,11363757328498918924313),(307,105014904504479),(308,12752167069),(312,139650795937950),(323,1108019663248728217),(329,8855450585157538005193),(331,1148549861476106441),(335,13691822212),(339,9298194910891219525652),(349,1387177408666705956),(350,8486475169636828758163),(352,1261037034869563397),(360,140204712853688),(363,15053020595190753755202),(365,923326993851793540),(371,562995036955230237),(376,153935184920601),(378,1261061223655571473),(394,69823657410009289765077124),(396,846776247694598292),(406,1013428677844263057),(421,1139534415481471191),(423,1148538315999994054),(428,314468809833471633322033012780),(435,118210990375093),(437,262463237744585288282276012038),(441,1040455223679312073),(442,981897982155882520),(444,1013428127551529110),(445,1148541614467727558),(456,15238055566999756218455),(458,216192575470772232),(460,12987016787982039588881),(461,9335133495514562396317),(482,626465669999509048910098399256),(496,53332152672281),(506,2072757),(524,1603350194404491300),(531,68727060471837),(533,103366576767141),(536,8523409190731657134287),(538,1261061225534709785),(547,20871700533),(549,14093884496543895789647),(556,1013431426018943123),(561,209464347910182),(573,32038969451238373051219972),(575,15571099801),(577,1711437685778194461),(579,53332152672285),(587,4686036006804564664340),(588,169881459138564),(589,563009332552433684),(590,1823994134646661126),(598,6912720949),(599,134155922579657),(617,1148552610657870031),(625,127008090169479),(626,208915733127281),(644,1873545279245156359),(645,15571026104),(654,9335151511562272596172),(659,1860055372158091323),(665,7707625171273862973942380303433774),(668,139104060407996),(672,14647034586384019038212),(675,1657386792527863825),(681,1148552060499206328),(683,1112492474403037348),(690,229256563925060),(692,563017027657572372),(693,1265544484197122068),(694,3547445),(696,140204713033950),(699,2892057),(700,2433305),(701,3514649),(702,3547417),(705,3547421),(708,77078245480486927143993488),(711,1333127614524760081),(715,3481897),(718,1783483730447679532),(720,1819512527466643500),(721,1842030525603495980),(722,1585320400517308433),(734,1139534415280054473),(735,229256563925028),(737,1819512526996881452),(738,1585329197751148561),(741,14942340130748496445506),(747,1148552060499067033),(749,69823768085953089964859545),(752,208915598884977),(756,4686035998005518450719),(758,103366241173637),(761,109960961769604),(774,3481957),(780,3481959),(783,18858360919),(790,34156213174254881468710950),(791,3481969),(792,972878684850667653),(795,1860053722890649650),(797,1035908187637710950),(798,11474446833129337110566),(801,1139511872942645421),(803,68727060529205),(805,900821092690804752),(813,1148552058888454297),(839,9408979022453518598306),(850,572025879736860703),(852,140204712763580),(870,1612356293946564646),(876,37480832969660160073408558),(877,572025879736803359),(880,139103724904649),(888,169881459507253),(912,17114661045),(914,68723503685652),(917,1261061223924047892),(919,229256563884068),(921,109963243651093),(926,7969822186296669511815),(944,22817685581),(953,140204712984792),(960,140200551743650),(963,139103456428220),(964,1098977826827378841),(966,3383639),(967,3383607),(969,34088417493017),(970,1720444885033295903),(971,3416445),(972,4612172460518827065376),(976,1071984270166614182),(977,14093884498193834369086),(982,828759099332354205),(983,20804255797),(984,22817726484),(987,3383679),(988,3137917),(989,4686036011752165457980),(991,139100570386589),(993,8523538463),(994,3121521),(995,4612235519711716933712),(997,14563876960),(998,14563409944),(999,76473561092629649805295761),(1000,6308945940),(1001,9335151500565008548002),(1003,103915996954786),(1005,436900846740586528),(1008,134155922505929),(1010,3449141),(1012,14429888665),(1013,2548021),(1014,3416405),(1016,139104731463864),(1017,3449173),(1019,572024229797994543),(1020,1148557009576886460),(1021,69827377897575),(1023,229251731570708),(1025,169328347856916),(1026,169328347742233),(1027,16576921686),(1031,1080947483116707864),(1032,262470492037476332793191841836),(1033,134155519844536),(1035,16443310132),(1037,140200082014367),(1038,139650392899608),(1039,105015844151461),(1040,3416373),(1041,20804059155),(1042,15571026073),(1043,7969961814929628668051),(1046,14563876950),(1047,441397848022745108),(1048,3514709),(1049,140204712984760),(1050,11364333897566137409589),(1051,1144031963700273247),(1053,3383655),(1057,140204108873912),(1060,20804591669),(1066,103366442475687),(1068,7969961814927749578899),(1069,7969898764533234868357),(1072,1148557009711120606),(1075,29058981941),(1078,1148550408480137378),(1079,210564866326588),(1081,4612235510913610252320),(1083,1139531116677685405),(1086,3547447),(1091,16510681269),(1092,127008090169528),(1093,855785096418181265),(1094,195720318058549),(1097,16980304025),(1100,9076870068535266394286),(1101,1148521271421845649),(1103,1080973868241920017),(1113,22817431572),(1114,1148557009711120574),(1115,846777895888347281),(1117,131954818130029),(1120,1148555360443572383),(1121,563017030879035412),(1122,226507784814612),(1124,229255422582804),(1125,208915598770267),(1126,9408852888673972379805),(1128,571986291881926681),(1129,900799097895395409),(1135,1585320401456832537),(1136,123709488226505),(1139,45082124427284),(1140,18858262548),(1144,9076870067984168173734),(1147,102266460979345),(1148,626470506219228777598032273553),(1150,12544263394565292081156),(1152,37385543032852),(1153,114854742080441801516089381),(1154,846778996876517541),(1155,74356907868128919269482655),(1157,9335065929424181543044),(1159,76472860107361394691244233),(1160,37783470270965980770877486),(1166,1013428677844271263),(1167,16108069005),(1169,1013428677374484637),(1172,9335133486166498844820),(1173,132506655064248),(1177,126458199326803),(1178,69827377684511),(1180,9076843046387410083975),(1181,135256306548917),(1182,4612235519711582486576),(1184,1022420481855627428),(1185,572025877991751711),(1186,4686036006805302804528),(1187,12348547133),(1190,196819964190758),(1191,117658348609669),(1194,131954818285617),(1196,77078245480483081605071047),(1198,828751402549616785),(1204,1013428677307343007),(1208,3023129),(1210,34087008149524),(1213,20804255763),(1216,29058572308),(1218,140204712845471),(1219,11879620740),(1220,24025817158),(1222,9408812373322977894601),(1224,20804157447),(1225,12617908287),(1227,2150175607069896720337864199553028),(1229,1585329197751574560),(1233,846778996876394641),(1235,7969961827575153287318),(1239,27985420365),(1247,115465402853049207104331808),(1248,1148522921024987298),(1249,162730942341125),(1251,1771049578256566222856),(1257,1148553160883159163),(1258,29058646069),(1272,9076843046387410583686),(1275,208919893876844),(1277,1008905282778824725),(1283,98966516727829),(1284,631424986976117399559463297158),(1288,1144046262788169902),(1289,13577312604388260708369),(1291,7969822189595405721735),(1293,7969822188495894134931),(1294,972878684850651271),(1296,140200350515359),(1297,195728975347748),(1303,1085491220154343625),(1305,69825901010992),(1306,170431215026229),(1308,1144000077460652053),(1312,188022998622239),(1317,436896998113927197),(1319,369311114040868881),(1321,981888634763567250),(1327,238047824592916),(1329,2924853),(1332,123705327009940),(1335,51682885410841),(1337,69825901010964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754799 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x324265881d03ed 0xce06180330e86 0xce019804d0e85 0x5244018a630831) (w 0x21f43c680288187 0x14d2014c6550c92 0x147c0bc87870736 0x86401d8736819b)) (q (w 0x306060819881a3 0x13bc1ec895906f5 0x98c4ea865481c7 0x176c00086c509ca) (w 0x8410c892b012e 0x13340718033044a 0x209406888130992 0x1a42068c2190076))) (q (q (w 0x34606886950212 0x3441c3837f0d29 0x142c21d873681a3 0x38e34a82190f9a) (w 0x26440a182bb06d5 0x184443e856d0346 0x114c01a888d0186 0x1022061c14903c2)) (q (w 0x31c02a845900ea 0x23342698153129e 0x36c01484e50066 0x2543998a69143a) (w 0x125404b841b011a 0x1cd439d80c3053a 0x1414274802103c2 0x1cd404980d509de)))) (q (q (q (w 0x13a401080d508a6 0x35434884ef0a0a 0xca014c0e301a2 0xe843428297126a) (w 0x18c198837500ba 0xd1424a82e70d06 0xab426684c903c2 0x13bc21d84e313e2)) (q (w 0x8434884af0996 0xa410c82150d26 0x1f3400080e301a2 0x7ec44980708053) (w 0x1a54370869080ab 0x13bc014807700aa 0x82c0ea820e8053 0x13a41434055806a))) (q (q (w 0x1d6060831480c7 0xa7404a847b0085 0x8d411885930a12 0x191c2df80c30936) (w 0xd1401a84530292 0x1d405d83148087 0x664015811080eb 0x18c4082882714a6)) (q (w 0x15a4010402b817e 0x35c117808d0056 0x1b1403780bf04f6 0x8641c3892b0076) (w 0x2604331402b8a1e 0xbc478406f84a6 0x209c0cc82b900f2 0x2341d8806f0042))))) (q (q (q (q (w 0x41431880d700ea 0x3f43628097017e 0x24ac01d84ef04b2 0xbe29e8219070e) (w 0x1cc06280ed0221 0x25144698a1711ee 0x431881c308a6 0xac36280bf020a)) (q (w 0x24ac04b803b005e 0xae0148219070e 0xad436280bf134d 0x8641c3803b0056) (w 0xf0c35280008057 0x1292015c0290056 0x54c44d81c311a6 0x8bc11b862b0d56))) (q (q (w 0x22ec0a486470e5e 0x84000803b012e 0xac01984ef00c6 0xa410c83871256) (w 0x864449803b0e82 0x8ac013882c8057 0xbe01584ef02da 0xee44d89c11115)) (q (w 0x1622037c0f109c9 0x19ca039c26f116e 0xef43ed81211136 0x143411780730d8a) (w 0x125436f85e10a62 0x192c4ae873280e7 0x70c2528a1311a6 0x1ec452086c51036)))) (q (q (q (w 0x19443c687f30c5e 0xcc03986490c9e 0xd1424a88bb00de 0xe3436f8001105a) (w 0xbc10c802909de 0x210c021881680e7 0x4014806f0066 0x86401587350e76)) (q (w 0xbc03982191112 0x22c1c186928053 0x1a4421d84e7004e 0x10c349402b8052) (w 0x13bc4438021009a 0x1a7c348843b0d32 0xa601480010056 0x16fa015c3190041))) (q (q (w 0xbe22987971206 0xd3c1f180b51411 0x1ce04d88c2809b 0x270a025c00f0095) (w 0x12a03ac1ff0af2 0x13bc49d404b8026 0x218203cc02109d2 0x2262045c48b07ce)) (q (w 0x542049c42d10aa 0x10b43d089410bda 0x92413d88550366 0x85422980730d5e) (w 0x143c1a280dd0eb2 0x24d4364826b02ee 0x1c404387210066 0xa4064838f0876)))))) (q (q (q (q (q (w 0x84277835d00f2 0x284416c81a0812b 0xacc04989390372 0x96443e80548127) (w 0x105413d829d0c22 0x5040c7808d105e 0x13842058941032a 0x61c0a781990126)) (q (w 0x2b43aa8183030a 0x1cc35780970fae 0xcc287809508a6 0x21c1a2843b0e42) (w 0x13bc1ae838f00e2 0x1e427480290192 0x8406e8759042a 0x1d141c1873680e3))) (q (q (w 0x152038c07900e2 0x1d42b981870f1e 0x25540af82590f02 0x43c01d8269011a) (w 0x1cec0ce86ab0066 0xe2410a80dd012e 0xa4010807100f2 0x48c08b864a80ab)) (q (w 0x1541a2809b11ce 0x8410a83890052 0xe2439a807900e2 0x1e40108071044a) (w 0x1540cb802880ab 0x227c33e40718042 0x5b41c1874080eb 0x25639080208127)))) (q (q (q (w 0x1e406482090066 0xa41ae805507e2 0x13fc120864a815b 0x15403c80210876) (w 0x14a205ac0290002 0x17e446f852d03be 0x98405a83910c92 0xeec28787c301e6)) (q (w 0x1560148055015a 0x2b63a483830e75 0x1c202ac05500e1 0x1e402a8093004e) (w 0x183451187f880ab 0x6dc2d682730816 0x52421d88031066 0x15427381e1013a))) (q (q (w 0xc2038c4ef116a 0x15c4038838307d6 0xa402a80330142 0x1e64c2803080e3) (w 0x1e204ec6a90095 0x1e601480550706 0x1ec12c812512e9 0x12c1d18393042e)) (q (w 0x1e434781310d52 0x28427380710916 0x106c0ee80550052 0x1c600084950066) (w 0x149405383890e89 0xdfc0474079804e 0x149420d807100f2 0x23e24a800080e3))))) (q (q (q (q (w 0x94408980670501 0x1b406781250d56 0x1f3a033c6df006a 0x90c1d581b104ce) (w 0x2d636f887704a2 0x19c089899312f5 0x94405a806780da 0x19cc14e872b0d56)) (q (w 0x15ec418858f031a 0x16b42d7878f0b2e 0x200c0a480310b4e 0x28405684e703c2) (w 0x1b7c02a8029004e 0xe0c39b808f0e7e 0xfa405a403186fe 0x169c3c7810d0d8a))) (q (q (w 0x28427381e11006 0xe0c03880550052 0x1cac33986ab0062 0x15401480a10732) (w 0xe0c39b808f0e7e 0xc601883b106fe 0x7840188a5f0c09 0xc602a80290142)) (q (w 0xa405081e10029 0x16d200ac03100aa 0x15405081e10ffe 0x4fc02a40318052) (w 0x33402c406d8052 0x23e414081d111ee 0x55403d867504a2 0x834092812904b2)))) (q (q (q (w 0x16bc2bd82f10f5e 0xc408686c700da 0x29c37180790876 0x13bc038853d002a) (w 0x9c273852503c2 0x234200ac02900aa 0xeac0254031823e 0x53402840598746)) (q (w 0x139c3f0873480db 0x19a038c015004e 0x1aac05a825107d2 0x15ec2c7872b0ce6) (w 0x16bc14e878f0b2e 0x200c02885a70b5a 0x78439d86c50292 0x540f6809709ce))) (q (q (w 0x15401880710142 0x139c3f040318052 0xc439f4051802a 0x540f6803300a2) (w 0x134098809c8063 0x1dcc28d808b0876 0x25c27780710062 0x272018c01503da)) (q (w 0x1cd4098808b009a 0x9c27787730a36 0x13600a81ed012e 0xcb41a188e902bd) (w 0xd2c050804b0862 0x28405186c480a3 0x1cdc028813b074a 0x7b4014805500e2))))))) (q (q (q (q (q (q (w 0x1340198031002a 0x5627380150fc2 0x10ec27784e313e1 0xce0a4807e8063) (w 0x136050800108a6 0x15401882af02da 0xc601f80150052 0xd5425d85e10001)) (q (w 0x16bc2b688310caa 0x24c01480a1100a 0x1540a480150062 0xca00ac0150e82) (w 0x1712018c4530142 0x152019c2f50aee 0x5600a8029009a 0xa61ec804701c9))) (q (q (w 0x1f1c324832300c9 0x103423984530bc2 0xfe287844b0a1e 0x11e00a843f0a15) (w 0x82028c4f50111 0x85401040558492 0xd1404d8a4e80cb 0x1c616e851c80cf)) (q (w 0xfe01f87b909c9 0x8203cc0bf01ad 0x84c010407b8162 0x2263c4802080ff) (w 0x82045c2470041 0x2cc01040938156 0x28e2748020813b 0x82053c1e90041)))) (q (q (q (w 0x222c01040ab8c86 0x7e00f8020815b 0x82058c1970041 0x21b4010406b80d6) (w 0x2d610080208167 0x82060c21b0041 0xd9c01040c38fd2 0x3362ab8020818f)) (q (w 0x27ea011c0230041 0x7bc50340d183de 0x35e1fa802081ab 0x8206ec0ef0041) (w 0x89401040e38442 0x39e134802081cb 0x82074c1330041 0x46c010407d80fa))) (q (q (w 0x116022802081db 0x82030c0610041 0x18c01040ef83f2 0xee01d802080c7) (w 0x82017c02f0041 0x12fc20f4021910e 0x91403240f386aa 0x36400a874702ba)) (q (w 0x543a3806503c2 0x5409e874681b3 0x3d6000880701b2 0x1d3c111816701bd) (w 0x1d1c06486e301ea 0x3d626380d9002a 0x3643f883890e69 0xa61be802881ef))))) (q (q (q (q (w 0x159207cc3270525 0x1e5c46588110536 0xdcc02840fd88a6 0xf642038a2f01f2) (w 0x21e013808680a3 0x33a080c07f0075 0x2a416d40cf8ad6 0x86434940a9815e)) (q (w 0x4f400040af81b2 0x543a380d70e9e 0x543a380eb015e 0x97c1b540d9815e) (w 0x264406f845f04b6 0x1b1c00d8447095a 0x13243a781e11182 0x201c42182d100c6))) (q (q (w 0x1d2405780d90ea2 0xe2c00a87470e32 0x17c30c86cc81b3 0x5fc0c2405f8b72) (w 0x11414280ab035e 0x30403080ed0406 0x18a030c0af0dc6 0x5fc416881f019a)) (q (w 0x2bc142827f008a 0x1d2401f4045811e 0x1d1400a87470e32 0x29c215403f81b2) (w 0x11405a80e30157 0x21bc3ca4045815e 0x99c3a886c70a1e 0x8bc3a786e304da)))) (q (q (q (w 0x28c00f80da816b 0x128a00fc06309ae 0x143c239852d0f8a 0xc9441688430ea2) (w 0x2b43a681c30cea 0x1d1c05a807d0506 0x2bc06c8745002a 0x8bc030874f0146)) (q (w 0x11404586e303d6 0x57402f8a34808b 0x11405280de80bf 0x1b1a022c0150e8e) (w 0x1eb43a787510bd2 0x1d1437187bf02a6 0x11435680af01b2 0x18e00a874702ba))) (q (q (w 0x70c00a8a330e8d 0x6043a3406380c6 0x2d6000801500fb 0x1d3a060c4e70325) (w 0x18c3a880c1016a 0x11435680af0dc6 0x1d3c01f800080c7 0x54a01fc06300c2)) (q (w 0x38c01f8751120a 0x22402a807b014e 0x11435680630146 0x36201fc6e3015e) (w 0xf12022c1bd004e 0x1861be834b11c2 0x182031c0d501bd 0x16f2022c0451126)))))) (q (q (q (q (q (w 0xd2c487406186fa 0x14c166408986fa 0xcb4485829f0016 0xdf404483270556) (w 0x2c00280028017 0x2241938379123a 0xdf402280c900c2 0x9c07a80f68007)) (q (w 0xe2406e8003008a 0x1609787388007 0x139c278843f0a01 0x23c001837f002a) (w 0xc01387350017 0x9e19285a48007 0x1fb446487610db1 0x130c0f181cd038a))) (q (q (w 0xbd404089c70aea 0x10405881490142 0x6b2022c5250252 0x11433a89a30a3e) (w 0x23c01f86930756 0x139c111874504a2 0x9443e980af0dc6 0x11605784e70dc6)) (q (w 0x73417a89711425 0x15ec160849880a7 0x543a3813f0b5e 0x494058803f0d26) (w 0x1a4c02286ad0e8a 0x33a022c003007e 0x5f437540618142 0x1d646980748103)))) (q (q (q (w 0x1b2a044c0c3007d 0x57410840a78db6 0x1b4c24386ba816b 0x2ac01540c18eba) (w 0x7a015c0e300fe 0x10fa055c07f0716 0x7ac04a801503a6 0x2043c0807f0506)) (q (w 0xac04580c9002a 0x1fc051865a8117 0x7a045c08b0187 0x14b200fc07f0f96) (w 0x1f6a067c50f01e2 0x21cc3cc89110772 0x1aec3408325024e 0xd41a2801f019e))) (q (q (w 0x3a402a822f0112 0x7ac0cf808b0406 0x7e0158495012e 0x33e35d8a4b0da5) (w 0x20dc067850f0f75 0x1b22067c34506ba 0x964067875d1286 0x25c00f806b015a)) (q (w 0x8bc044807f092a 0xac10180e900aa 0x7e000808b0156 0x11d4107894700ad) (w 0x118c43e858308ee 0x1fc2eb402b8caa 0xac4fb40578146 0x6d43698141019a))))) (q (q (q (q (w 0x73400c804908a6 0x24c062808d006a 0xe2c0518505013a 0x574043807b0d76) (w 0x7c02b87710112 0x943a1401980fe 0x1fc02b80190d02 0x4f401b40198002)) (q (w 0x1fc00c800101ae 0x2d424b86c88033 0x3a402480c1011a 0x224061838d01de) (w 0x125400c807b00fe 0x7c04e8093018a 0x17ec01340258002 0xd5408087ed0ce6))) (q (q (w 0x23408187430e6e 0xd14064817d003e 0x4f400c8089004a 0x13c044808700fe) (w 0x1d9c02480a68033 0x1fc061838d0002 0x3a404e80930c76 0x54044835d00d2)) (q (w 0x5439c8019003e 0x10c02740198032 0x5400c80c90ebe 0x7c0c08018803f) (w 0x4f435d401f809e 0x6043b340258d62 0x6640548858804f 0x20410c885b01f6)))) (q (q (q (w 0xae1c380c9002a 0xde0c084270d61 0x13344c6804b0056 0x6401388430172) (w 0x13c41c38219002a 0x11c24a801f007e 0x7c01f83870432 0x382015c04f092a)) (q (w 0xb403a89550762 0xaf431885f30e7a 0x17a436280bf020a 0x1cdc39c847302ba) (w 0xe1c10c80150032 0x286a016c04f092a 0x216c07d81990176 0x64015802d006e))) (q (q (w 0xfc1c38219002a 0xae0278495003e 0xb605d815b0105 0x1f943278483004d) (w 0x216c01282370376 0x14407d802d018a 0x204c23f84cd008e 0x6410c80150056)) (q (w 0x7c01f84f1070e 0xa9a00fc04f092a 0x1b4403c808d002a 0x224c1c382190032) (w 0x9600f8087007e 0x543b281390031 0x224c03b80250786 0x9600f8087007e)))))))) (q (q (q (q (q (q (w 0x543b280df0031 0x7c043803f1126 0xe1c24a8046804f 0x86400f8087007e) (w 0x216c05286b88057 0xac07d8199004e 0x210c28584cd005a 0x6424a80250ef2)) (q (w 0x13c41c38219002a 0x7c043803f1126 0x543a3401f809e 0x9e19c80f8804b) (w 0x21a015c37d00a1 0x314000402d80de 0x1edc30289be806f 0x15f411983590976))) (q (q (w 0x1e4c473829b0ae6 0x78448082f100c2 0x1a5a021c1250136 0x192023c015003e) (w 0x12600a8753025e 0x4c0078009006d 0x1c00680368013 0x7c34a40078022)) (q (w 0x3e14e806c801b 0x99c3e78a730cf1 0x241c02980090362 0x14dc29c84db08a2) (w 0x139c050801504a2 0x1ac2008c00709e2 0x214494401394e6 0x40088539123e)))) (q (q (q (w 0x1c42788501087e 0x94427385370a3e 0x4600a80a10026 0x4e00a801b0d2d) (w 0x239a01bc5750869 0x2640928043068e 0x1fb445988028087 0x28401b804b9042)) (q (w 0x13e00380b2806f 0x1aa028c0071135 0x1c01d4053800e 0xee3f58848800f) (w 0x1600a80050d21 0x5742f1861d01e5 0x7c002405790ce 0x16418188fc800b))) (q (q (w 0x1ac4008803d1062 0x10c00785750b5e 0x1d7c3b3804b1006 0x37c01a81e1002a) (w 0x15a007c3830142 0x1de43b284730142 0x3e0008015001e 0x115c02b80a502e9)) (q (w 0x9741308013002e 0x1a5c350847300be 0x400a800f0d32 0x16c34a400f800a) (w 0x5400780770016 0xefc1da85328017 0xd4122863d08c6 0x11cc02f825d02ba))))) (q (q (q (q (w 0x1a5a007c50f0fee 0x54005804d0302 0xdc365400b8002 0x103437888348023) (w 0x146c27380150022 0xe2008c51b0356 0x4400080150062 0x4dc12880628023)) (q (w 0x6c0c084510d3e 0x4e00080150d2e 0x5416880290091 0xac3a940178706) (w 0x5c03b84530036 0x440098001002a 0x7c002800b0026 0x7c34e400b811e))) (q (q (w 0x4e00f86828023 0x8dc01f80ff0d25 0x5e00580450e9e 0x1c94173401b810e) (w 0x8dc00b8345014a 0x4a00dc01b002f 0x6c00586ad017a 0x21c01d82568027)) (q (w 0x1abc00a875303c2 0x2c009800d0e8a 0xfc400180768027 0x2c03e40138026) (w 0x604023401b802a 0x4e00b80128053 0x1ab400f80d503f9 0x4c00a86b10016)))) (q (q (q (w 0x21c022874e8027 0x3c3a840178016 0x3fc33a822f00a2 0x1d1c05080af0066) (w 0x5c00a800b0e8a 0x7f2015c0bd001f 0x3c015875301a2 0x5a007c0150192)) (q (w 0x42007c00f0052 0x1d64005874d017a 0x6c00b400b801e 0x101c1d08026801f) (w 0xe2453783b10806 0x3c00580050026 0x2e02e8026800b 0x2dc00b80050051))) (q (q (w 0xc3a74005811e 0x82c0ab85c28007 0x97c2d1400f841e 0xb5c2e5800f04b6) (w 0x14003400f806a 0x1400c8692800f 0x4e00280648023 0x2c200bc0050145)) (q (w 0x140274019800a 0x9e00280c68037 0x332014c0050129 0x14011402b800a) (w 0xc6002821e8047 0x39a019c00501c9 0x140174037800a 0x860028020805f)))))) (q (q (q (q (q (w 0x15201cc00500a5 0x25a40044005800a 0x71c2d04009849e 0x248c004403b8396) (w 0x4400c87448013 0x84013843e8023 0x4c010c4f1002a 0x440008027892a)) (q (w 0xf40168000807b 0x253410387a2805b 0xd1441d87b70c6e 0x11cc20680870a1e) (w 0xb401e80150ea6 0x1924272402d8002 0x401e8087005a 0xf600f8684805b))) (q (q (w 0xa01fc61f01a5 0xe0168001004e 0xb2013c7fb0001 0x9c01240438066) (w 0x21c001c0030086 0x943fd8046804b 0x54401540278002 0xdc00282710046)) (q (w 0x1a8a01bc0130a7a 0xc00086b1016a 0x10c1a280728087 0x14142878003006e) (w 0x9c0098453002e 0xde0128001002a 0x1cc358800b0011 0x114c01b813d1266)))) (q (q (q (w 0xe2428284d109aa 0x94287800306ba 0x9c00b80150002 0x1ce2001c02d0026) (w 0x540098003027a 0x17ea001c001004a 0x14c2004c99b135e 0x183432980310316)) (q (w 0x20ec2ef883102c2 0x114c20688c50f62 0xc00f86a08017 0x744b88546804b) (w 0x9e046802e803b 0x208c0b885411311 0x16742da85930c2a 0x6d40a2814b01fa))) (q (q (w 0x574316847708ea 0x1922016c453081a 0x9c3e8402f8a4e 0x9e52083bd0bce) (w 0xb40b885270b21 0xb60ae8345081a 0x71c01d802f0061 0x8ea016c02d0396)) (q (w 0xd4016402f824a 0x12741a28453081a 0x24404f8996805b 0xd1447380090fb6) (w 0x1e3c0074009810e 0xf2c1e38145135e 0xfc1ca85750ae6 0x1040e6811d02f6))))) (q (q (q (q (w 0x64019875c801f 0x6600180250ea2 0x642a980210021 0x460098017011e) (w 0x49400580cb0059 0x1dc404380350012 0x400a876702c6 0x260018011004a)) (q (w 0xa140158023130d 0xe4369400b800a 0x19c4738681022e 0x14140058a390d76) (w 0x94004875d0712 0x441a28013002e 0x24f2004c01f0006 0x18b4192847113a6))) (q (q (w 0x9bc01c880f0cca 0x5742068027007a 0x4023800d08a6 0x13b40088087011e) (w 0x4c00b80090aa6 0x3c33b400b803e 0x21c00083e10eaa 0x5c00485530022)) (q (w 0x2006c00b0026 0x1b22007c00b003a 0x19a200cc0051442 0x114c00c800f1442) (w 0x40028007001a 0x242a98011010e 0x8ea002c013002e 0x1e1f086af022e)))) (q (q (w 0xbc35180390ccd 0x142298007001e 0x5c00485530016 0x400880870026) (w 0xe403386768003 0x1c00086c90d5e 0x242a9800b000a 0x600b80130022)) (q (w 0x54009801b087d 0x43a140058052 0x80050006 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have good : Claims4 f s2754799 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1337,(R Z2483 u80 80),Z3762⟩,⟨Z406,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2837,Z3917⟩,⟨(R Z721 u80 80),(R u101 Z1941 101),(R (R u124 Z3099 124) u128 128),Z4037⟩,⟨(R u85 Z1068 85),Z2256,Z3456,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1462 21),(R (R Z2618 u52 52) u59 59),Z3813⟩,⟨(R u42 Z475 42),Z1765,(R Z2883 u64 64),Z3939⟩,⟨Z786,Z2019,(R u121 Z3143 121),Z4089⟩,⟨(R u21 Z1130 21),Z2359,Z3524,(R u21 Z1130 21)⟩⟩,⟨⟨(R u20 Z158 20),(R u96 Z1529 96),(R u37 (R u21 Z2710 21) 37),Z3854⟩,⟨Z547,Z1849,(R u57 Z2927 57),Z3967⟩,⟨Z883,Z2060,(R (R Z3232 u59 59) u64 64),(R Z4112 u36 36)⟩,⟨Z1180,Z2391,Z3602,Z1180⟩⟩,⟨⟨(R Z298 u69 69),(R u27 Z1571 27),Z2777,Z3885⟩,⟨Z622,(R u101 Z1894 101),(R u121 Z2943 121),Z3997⟩,⟨(R u27 Z954 27),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3325,Z4149⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2418,Z3713,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z2487 u80 80) u128 128),Z3776⟩,⟨(R u65 Z449 65),(R u37 (R u1 Z1666 1) 37),Z2841,Z3921⟩,⟨(R Z747 u11 11),(R u37 Z1969 37),(R (R u124 Z3103 124) u128 128),Z4043⟩,⟨(R u21 Z1080 21),(R u124 Z2266 124),Z3465,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1490 85),Z2639,Z3826⟩,⟨Z486,(R Z1788 u36 36),Z2889,Z3947⟩,⟨Z795,Z2043,(R (R (R Z3179 u46 46) u58 58) u64 64),Z4095⟩,⟨(R u21 Z1142 21),Z2371,Z3564,(R u21 Z1142 21)⟩⟩,⟨⟨Z176,(R u96 Z1538 96),(R u101 (R u85 Z2736 85) 101),Z3873⟩,⟨Z565,Z1863,(R u121 Z2931 121),Z3972⟩,⟨(R u50 (R u20 Z898 20) 50),(R u57 (R u42 Z2074 42) 57),(R Z3237 u59 59),Z4127⟩,⟨(R u20 Z1194 20),Z2399,Z3644,(R u20 Z1194 20)⟩⟩,⟨⟨Z331,(R u96 Z1583 96),Z2799,Z3897⟩,⟨Z648,(R u101 Z1901 101),(R u124 (R u121 Z2976 121) 124),Z4003⟩,⟨(R u20 Z992 20),Z2201,Z3333,Z4154⟩,⟨(R u121 Z1268 121),Z2426,Z3719,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u27 (R Z1367 u11 11) 27) u59 59),(R u50 Z2560 50),Z3783⟩,⟨(R u42 Z463 42),(R u101 (R u65 Z1692 65) 101),Z2856,(R Z3928 u36 36)⟩,⟨(R Z771 u80 80),(R u101 Z1987 101),(R u57 Z3111 57),Z4048⟩,⟨(R u85 Z1104 85),(R Z2299 u46 46),Z3508,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1507,Z2644,Z3830⟩,⟨Z497,Z1800,(R Z2906 u128 128),Z3954⟩,⟨(R u21 (R u1 Z836 1) 21),Z2048,(R (R (R Z3184 u46 46) u58 58) u64 64),Z4101⟩,⟨(R u85 Z1158 85),Z2382,Z3570,(R u85 Z1158 85)⟩⟩,⟨⟨Z185,(R u96 Z1542 96),Z2753,Z3877⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1868,(R u121 Z2935 121),Z3979⟩,⟨(R (R Z932 u84 84) u114 114),(R u121 Z2106 121),(R Z3261 u128 128),Z4132⟩,⟨(R u96 Z1216 96),Z2409,Z3663,(R u96 Z1216 96)⟩⟩,⟨⟨Z353,(R Z1605 u91 91),Z2806,Z3905⟩,⟨(R Z669 u69 69),(R u101 Z1932 101),(R u124 (R u121 Z3028 121) 124),Z4008⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2217,Z3351,Z4160⟩,⟨Z1294,Z2435,Z3737,Z1294⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 (R u96 Z1439 96) 124),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3789⟩,⟨Z471,Z1712,Z2863,Z3934⟩,⟨Z779,(R u101 Z1999 101),(R u57 Z3124 57),Z4083⟩,⟨(R u85 Z1111 85),(R u101 Z2320 101),Z3515,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1520,Z2679,Z3835⟩,⟨Z539,Z1811,(R u57 Z2923 57),Z3959⟩,⟨(R u85 (R u65 Z862 65) 85),Z2054,(R Z3208 u128 128),(R Z4107 u36 36)⟩,⟨(R u85 Z1168 85),Z2387,Z3577,(R u85 Z1168 85)⟩⟩,⟨⟨Z262,Z1553,Z2767,Z3881⟩,⟨(R Z616 u80 80),(R u101 Z1889 101),(R u121 Z2939 121),Z3991⟩,⟨(R u20 Z943 20),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3318,Z4137⟩,⟨Z1224,Z2414,Z3707,Z1224⟩⟩,⟨⟨(R Z401 u80 80),(R u96 Z1643 96),Z2814,Z3911⟩,⟨(R Z694 u46 46),(R u101 Z1936 101),(R u124 Z3086 124),Z4014⟩,⟨(R u85 Z1062 85),Z2221,Z3436,Z4167⟩,⟨(R Z1313 u58 58),(R (R Z2459 u46 46) u64 64),Z3758,(R Z1313 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1338,(R (R Z2484 u80 80) u128 128),Z3763⟩,⟨(R u65 Z434 65),(R (R u96 (R Z1657 u80 80) 96) u128 128),Z2838,Z3918⟩,⟨(R Z723 u80 80),Z1958,(R (R u124 Z3100 124) u128 128),(R Z4038 u36 36)⟩,⟨(R u85 Z1069 85),(R u124 Z2257 124),Z3458,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1475 85),(R (R Z2619 u52 52) u59 59),Z3817⟩,⟨(R u42 Z477 42),Z1782,(R (R Z2884 u52 52) u64 64),Z3940⟩,⟨Z788,Z2025,(R u121 Z3144 121),Z4090⟩,⟨(R u21 Z1131 21),Z2365,Z3525,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z163 u36 36),(R u96 Z1530 96),(R u37 (R u21 Z2716 21) 37),Z3861⟩,⟨Z556,Z1850,(R u57 Z2928 57),Z3968⟩,⟨(R u20 Z894 20),Z2064,(R (R Z3233 u59 59) u64 64),(R Z4113 u36 36)⟩,⟨Z1182,Z2392,Z3608,Z1182⟩⟩,⟨⟨Z300,(R u27 Z1572 27),Z2793,Z3886⟩,⟨(R Z639 u5 5),(R u101 Z1895 101),(R u121 Z2944 121),Z3998⟩,⟨(R u27 Z956 27),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3327,Z4150⟩,⟨(R u57 Z1242 57),Z2420,Z3715,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2488,Z3778⟩,⟨(R u65 Z450 65),(R u37 (R u1 Z1672 1) 37),Z2849,Z3923⟩,⟨(R Z749 u11 11),(R u37 Z1970 37),(R (R u124 Z3104 124) u128 128),Z4044⟩,⟨(R u21 Z1081 21),(R u124 Z2268 124),Z3467,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1493 85),Z2641,Z3827⟩,⟨Z488,Z1796,Z2891,(R Z3949 u36 36)⟩,⟨(R Z798 u32 32),Z2045,(R (R Z3180 u58 58) u64 64),Z4096⟩,⟨(R u21 Z1144 21),Z2375,Z3566,(R u21 Z1144 21)⟩⟩,⟨⟨Z178,(R u96 Z1539 96),(R u101 (R u85 Z2742 85) 101),Z3874⟩,⟨Z576,Z1865,(R u121 Z2932 121),Z3974⟩,⟨(R u50 (R u20 Z899 20) 50),(R u57 Z2076 57),(R Z3258 u128 128),Z4128⟩,⟨(R u20 Z1195 20),Z2400,Z3645,(R u20 Z1195 20)⟩⟩,⟨⟨Z334,(R u96 Z1587 96),(R Z2800 u114 114),Z3899⟩,⟨Z650,(R u101 (R Z1904 u69 69) 101),(R u121 Z2979 121),Z4004⟩,⟨(R u20 Z995 20),Z2203,Z3337,Z4155⟩,⟨(R u121 Z1271 121),Z2427,Z3721,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1432 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3784⟩,⟨(R u42 Z466 42),(R u101 (R u65 Z1698 65) 101),Z2858,Z3930⟩,⟨(R Z774 u80 80),(R u101 Z1995 101),(R u57 Z3112 57),Z4049⟩,⟨(R u85 Z1106 85),(R u101 Z2304 101),Z3509,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1517,Z2645,Z3831⟩,⟨Z499,Z1801,(R Z2907 u128 128),Z3955⟩,⟨(R u21 (R u1 Z842 1) 21),Z2049,(R Z3205 u128 128),Z4102⟩,⟨(R u85 Z1159 85),Z2383,Z3572,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z188 u84 84),Z1543,(R u50 Z2764 50),Z3878⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z1869,(R u121 Z2936 121),Z3980⟩,⟨(R (R Z933 u84 84) u114 114),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),(R Z3262 u128 128),Z4134⟩,⟨(R u96 Z1217 96),Z2411,Z3665,(R u96 Z1217 96)⟩⟩,⟨⟨Z385,(R u96 Z1633 96),Z2811,(R Z3906 u36 36)⟩,⟨(R Z670 u69 69),(R u101 Z1933 101),(R u121 Z3036 121),Z4009⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2218,Z3432,Z4161⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3739,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1449 21),Z2594,Z3791⟩,⟨(R u42 Z472 42),(R u50 (R u42 Z1729 42) 50),(R (R Z2880 u52 52) u64 64),Z3935⟩,⟨Z781,(R u101 Z2000 101),(R u121 Z3132 121),Z4084⟩,⟨(R u85 Z1112 85),(R u101 Z2322 101),Z3517,(R u85 Z1112 85)⟩⟩,⟨⟨Z141,(R Z1521 u32 32),(R u124 Z2681 124),Z3837⟩,⟨Z542,Z1813,(R u57 Z2924 57),Z3960⟩,⟨(R u85 (R u65 Z868 65) 85),Z2055,(R Z3210 u128 128),(R Z4108 u36 36)⟩,⟨(R u85 Z1169 85),Z2388,Z3578,(R u85 Z1169 85)⟩⟩,⟨⟨Z284,(R u27 Z1565 27),Z2768,Z3882⟩,⟨(R Z617 u80 80),(R u101 Z1890 101),(R u121 Z2940 121),Z3992⟩,⟨(R u27 (R u20 Z944 20) 27),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3319,Z4139⟩,⟨(R u96 Z1228 96),Z2415,Z3708,(R u96 Z1228 96)⟩⟩,⟨⟨(R Z403 u80 80),(R u96 (R Z1653 u80 80) 96),Z2823,Z3913⟩,⟨(R Z697 u46 46),(R u101 Z1937 101),(R u124 Z3087 124),Z4015⟩,⟨(R u85 Z1064 85),Z2222,Z3437,(R u85 Z1064 85)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z2460 u44 44) u64 64),Z3759,(R (R Z1314 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1340,(R (R Z2485 u80 80) u128 128),Z3764⟩,⟨(R u65 Z437 65),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2839,Z3919⟩,⟨Z724,(R u37 Z1959 37),(R (R u124 Z3101 124) u128 128),Z4040⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2258,Z3462,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1481 85),Z2626,Z3823⟩,⟨(R u42 Z478 42),Z1785,(R (R Z2885 u52 52) u64 64),Z3942⟩,⟨Z790,Z2031,Z3158,Z4092⟩,⟨(R u21 Z1133 21),Z2369,Z3545,(R u21 Z1133 21)⟩⟩,⟨⟨Z172,Z1536,(R u37 (R u21 Z2719 21) 37),Z3866⟩,⟨(R Z559 u91 91),Z1853,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3969 u36 36)⟩,⟨(R u50 (R u20 Z896 20) 50),(R u57 (R u42 Z2067 42) 57),(R (R Z3234 u59 59) u64 64),Z4124⟩,⟨(R u20 Z1188 20),Z2394,Z3610,(R u20 Z1188 20)⟩⟩,⟨⟨Z308,(R Z1577 u32 32),Z2794,Z3895⟩,⟨Z645,(R u101 Z1896 101),(R u121 Z2945 121),Z3999⟩,⟨(R (R Z983 u84 84) u91 91),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3328,Z4152⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2421,Z3716,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R u57 (R u50 Z2490 50) 57),Z3780⟩,⟨Z459,(R u37 (R u1 Z1677 1) 37),Z2850,Z3926⟩,⟨Z762,(R u101 Z1985 101),Z3105,Z4045⟩,⟨(R u21 Z1085 21),(R u124 Z2269 124),Z3470,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1496,Z2642,Z3828⟩,⟨Z491,Z1797,Z2892,Z3951⟩,⟨(R Z801 u32 32),Z2046,(R (R (R Z3181 u46 46) u58 58) u64 64),Z4099⟩,⟨(R u85 Z1156 85),(R Z2377 u106 106),Z3568,(R u85 Z1156 85)⟩⟩,⟨⟨Z180,(R u96 Z1540 96),(R u101 (R u85 Z2745 85) 101),Z3875⟩,⟨(R (R Z586 u11 11) u28 28),Z1866,(R u121 Z2933 121),Z3976⟩,⟨(R u50 Z903 50),(R u57 Z2080 57),(R Z3259 u128 128),Z4129⟩,⟨(R u20 Z1201 20),Z2401,Z3651,(R u20 Z1201 20)⟩⟩,⟨⟨Z335,(R u96 Z1588 96),(R Z2802 u114 114),Z3901⟩,⟨Z656,Z1905,(R u124 (R u121 Z3026 121) 124),Z4006⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),Z2205,Z3339,Z4158⟩,⟨(R Z1282 u91 91),Z2430,Z3722,(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u124 (R u96 Z1433 96) 124),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3786⟩,⟨(R u42 Z469 42),(R u101 (R u65 Z1703 65) 101),Z2859,Z3931⟩,⟨(R Z775 u80 80),(R u101 Z1996 101),(R u57 Z3117 57),(R Z4079 u36 36)⟩,⟨(R u85 Z1107 85),(R u101 Z2311 101),Z3510,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1518,Z2646,Z3832⟩,⟨Z502,Z1808,(R Z2910 u128 128),Z3956⟩,⟨(R u21 (R u1 Z847 1) 21),Z2051,(R Z3206 u128 128),(R Z4104 u36 36)⟩,⟨(R u85 Z1166 85),Z2385,Z3574,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z190 u84 84),Z1544,(R u50 Z2765 50),Z3879⟩,⟨(R (R Z591 u28 28) u44 44),Z1870,(R u121 Z2937 121),Z3983⟩,⟨Z936,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3263,Z4135⟩,⟨(R u96 Z1222 96),Z2412,Z3668,(R u96 Z1222 96)⟩⟩,⟨⟨Z398,(R u96 Z1634 96),Z2812,Z3908⟩,⟨Z671,(R u101 Z1934 101),(R u121 Z3037 121),Z4010⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2219,Z3433,Z4163⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R Z2457 u44 44) u46 46),Z3752,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1452 21),(R (R Z2615 u52 52) u59 59),Z3792⟩,⟨Z473,(R u50 (R u42 Z1732 42) 50),(R (R Z2881 u52 52) u64 64),Z3936⟩,⟨Z782,Z2009,(R u121 Z3137 121),Z4085⟩,⟨Z1128,Z2325,Z3521,Z1128⟩⟩,⟨⟨(R u20 Z149 20),(R Z1524 u32 32),(R u124 Z2690 124),Z3840⟩,⟨Z543,Z1814,(R u57 Z2925 57),Z3962⟩,⟨(R u85 (R u65 Z873 65) 85),Z2056,Z3211,(R Z4109 u36 36)⟩,⟨(R u85 Z1170 85),Z2389,Z3579,(R u85 Z1170 85)⟩⟩,⟨⟨Z287,(R u27 Z1566 27),(R u50 Z2770 50),Z3883⟩,⟨Z618,(R u101 Z1891 101),(R u121 Z2941 121),(R Z3993 u36 36)⟩,⟨(R u27 (R u20 Z945 20) 27),Z2170,Z3321,Z4140⟩,⟨(R Z1231 u84 84),Z2416,Z3710,(R Z1231 u84 84)⟩⟩,⟨⟨(R Z404 u80 80),(R (R u96 Z1654 96) u128 128),Z2824,Z3914⟩,⟨(R Z718 u80 80),(R u101 Z1939 101),(R u124 Z3093 124),Z4016⟩,⟨(R u85 Z1065 85),Z2254,Z3439,(R u85 Z1065 85)⟩,⟨Z1335,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3760,Z1335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u27 Z1352 27),(R (R Z2486 u80 80) u128 128),Z3775⟩,⟨(R u65 Z443 65),Z1659,Z2840,Z3920⟩,⟨Z734,(R u37 Z1961 37),(R u124 Z3102 124),Z4041⟩,⟨Z1076,(R u124 Z2259 124),Z3463,Z1076⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1487 85),Z2630,Z3825⟩,⟨(R u42 Z479 42),(R Z1787 u36 36),Z2886,Z3944⟩,⟨Z792,Z2042,Z3167,Z4093⟩,⟨(R u21 Z1140 21),Z2370,Z3563,(R u21 Z1140 21)⟩⟩,⟨⟨Z174,(R u96 Z1537 96),(R u37 (R u21 Z2720 21) 37),Z3868⟩,⟨(R Z564 u91 91),Z1854,(R u121 Z2930 121),Z3971⟩,⟨(R u20 Z897 20),(R u57 (R u42 Z2070 42) 57),(R (R Z3236 u59 59) u64 64),Z4126⟩,⟨(R u20 Z1189 20),Z2395,Z3620,(R u20 Z1189 20)⟩⟩,⟨⟨Z309,(R u96 Z1582 96),Z2795,Z3896⟩,⟨Z647,(R u101 Z1898 101),(R u124 (R u121 Z2973 121) 124),Z4000⟩,⟨(R u20 Z990 20),(R (R Z2196 u11 11) u59 59),Z3331,Z4153⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2425,Z3718,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R u50 Z2547 50),Z3782⟩,⟨Z462,(R u37 (R u1 Z1678 1) 37),Z2855,Z3927⟩,⟨Z763,(R u101 Z1986 101),(R u57 Z3106 57),Z4046⟩,⟨(R u85 Z1103 85),(R Z2271 u106 106),Z3471,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1500,Z2643,Z3829⟩,⟨Z496,Z1799,Z2898,Z3952⟩,⟨Z830,Z2047,(R (R Z3183 u46 46) u58 58),Z4100⟩,⟨(R u85 Z1157 85),(R Z2380 u106 106),Z3569,(R u85 Z1157 85)⟩⟩,⟨⟨Z182,(R u96 Z1541 96),(R u101 (R u85 Z2746 85) 101),Z3876⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z1867,(R u121 Z2934 121),Z3977⟩,⟨Z926,(R u121 Z2102 121),(R Z3260 u128 128),Z4131⟩,⟨(R Z1206 u32 32),Z2408,Z3661,(R Z1206 u32 32)⟩⟩,⟨⟨(R Z352 u69 69),(R u96 Z1589 96),(R Z2804 u114 114),Z3904⟩,⟨(R Z666 u69 69),(R u37 Z1911 37),(R u124 (R u121 Z3027 121) 124),Z4007⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),Z2214,Z3341,Z4159⟩,⟨Z1288,Z2432,Z3724,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z1436 124),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3787⟩,⟨Z470,(R u101 (R u65 Z1704 65) 101),Z2862,Z3933⟩,⟨Z778,(R u101 Z1998 101),(R u57 Z3118 57),(R Z4080 u36 36)⟩,⟨(R u85 Z1109 85),(R u101 Z2317 101),Z3512,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1519,(R u124 Z2678 124),Z3833⟩,⟨(R Z507 u106 106),Z1809,(R Z2911 u128 128),Z3957⟩,⟨(R u21 (R u1 Z849 1) 21),Z2053,(R Z3207 u128 128),(R Z4105 u36 36)⟩,⟨(R u85 Z1167 85),Z2386,Z3575,(R u85 Z1167 85)⟩⟩,⟨⟨Z261,Z1546,(R u50 Z2766 50),Z3880⟩,⟨(R Z614 u80 80),(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),Z3984⟩,⟨(R u27 (R u20 Z941 20) 27),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3317,Z4136⟩,⟨(R u96 Z1223 96),Z2413,Z3670,(R u96 Z1223 96)⟩⟩,⟨⟨(R Z400 u80 80),(R u96 Z1637 96),Z2813,Z3909⟩,⟨Z677,(R u101 Z1935 101),(R u121 Z3039 121),Z4013⟩,⟨(R u85 Z1060 85),Z2220,Z3434,Z4164⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3756,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1456 21),(R (R Z2616 u52 52) u59 59),Z3810⟩,⟨(R u42 Z474 42),(R (R Z1763 u106 106) u114 114),(R Z2882 u52 52),Z3938⟩,⟨Z784,Z2011,(R u121 Z3138 121),Z4086⟩,⟨Z1129,Z2358,Z3522,Z1129⟩⟩,⟨⟨(R u20 Z155 20),(R u96 Z1527 96),(R (R Z2696 u84 84) u114 114),Z3841⟩,⟨Z545,Z1817,(R u57 Z2926 57),Z3964⟩,⟨(R u85 (R u65 Z875 65) 85),Z2057,Z3231,(R Z4110 u36 36)⟩,⟨(R u85 Z1171 85),Z2390,Z3598,(R u85 Z1171 85)⟩⟩,⟨⟨Z288,(R u27 Z1570 27),(R u50 Z2771 50),Z3884⟩,⟨Z621,(R u101 Z1892 101),(R u121 Z2942 121),(R Z3994 u36 36)⟩,⟨(R u20 Z946 20),(R (R Z2191 u44 44) u59 59),Z3322,Z4148⟩,⟨Z1235,Z2417,Z3712,Z1235⟩⟩,⟨⟨(R Z405 u80 80),(R (R u96 (R Z1655 u80 80) 96) u128 128),Z2829,Z3916⟩,⟨(R Z720 u80 80),(R u101 Z1940 101),(R u124 Z3098 124),Z4036⟩,⟨(R u85 Z1066 85),(R u124 Z2255 124),Z3447,(R u85 Z1066 85)⟩,⟨Z1336,(R Z2482 u128 128),Z3761,Z1336⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
