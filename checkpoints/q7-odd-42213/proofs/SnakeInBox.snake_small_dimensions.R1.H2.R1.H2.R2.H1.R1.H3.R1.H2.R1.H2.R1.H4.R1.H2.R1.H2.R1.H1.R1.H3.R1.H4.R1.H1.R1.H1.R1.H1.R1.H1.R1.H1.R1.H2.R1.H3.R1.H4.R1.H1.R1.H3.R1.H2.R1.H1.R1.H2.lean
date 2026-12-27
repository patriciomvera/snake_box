import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2632563 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819243183) (lf 69825498701915) (lf 3195211)) (node (lf 11610988677) (lf 4501284810151336230938) (lf 495453140528414758) (lf 16643981347)) (node (lf 1532059) (lf 5839118407) (lf 17114718383) (lf 136354743648356)) (node (lf 783718705347707014) (lf 6510223439) (lf 68726792364093) (lf 783718705347707014))) (node (node (lf 1409359877) (lf 97318390276241) (lf 15101321423) (lf 3162467)) (node (lf 792713258540826760) (lf 1548469) (lf 66527500754985) (lf 138549740404776)) (node (lf 122058542629006) (lf 5436383241) (lf 1007667) (lf 139654889193596)) (node (lf 128105521160329) (lf 1794259) (lf 1148555360443678910) (lf 128105521160329))) (node (node (lf 2617319431) (lf 837768498751226002) (lf 123709958062288) (lf 10939924496)) (node (lf 3556941843) (lf 17114325167) (lf 1117020816129425576) (lf 15033983072)) (node (lf 29139809902597) (lf 1925339) (lf 17114800375) (lf 29139809902597)) (node (lf 1925295) (lf 51682885550102) (lf 3195163) (lf 1925295))) (node (node (lf 73735) (lf 3422871575) (lf 486445941139456036) (lf 12080930868)) (node (lf 5838659591) (lf 581699) (lf 15906676941) (lf 126458199326806)) (node (lf 8412490009117514285188) (lf 6376005711) (lf 2056315) (lf 8412490009117514285188)) (node (lf 11611185293) (lf 6376104027) (lf 3309867) (lf 11611185293)))) (node (node (node (lf 9518817198302440767492) (lf 16040583343) (lf 69825364451415) (lf 3342667)) (node (lf 1216014781417381894) (lf 9224227824150620029082) (lf 131407143297191) (lf 17046683683)) (node (lf 12550627475) (lf 6912794631) (lf 16040960177) (lf 15772467302)) (node (lf 468400752277372964) (lf 15101206735) (lf 68726725247036) (lf 468400752277372964))) (node (node (lf 4630683653) (lf 11879653521) (lf 14967038159) (lf 3244397)) (node (lf 936845489248239752) (lf 2072765) (lf 7047258153) (lf 117659824472116)) (node (lf 1335331) (lf 57179973926920) (lf 67076786634802) (lf 1335331)) (node (lf 8560118009301034123400) (lf 14698569875) (lf 3162371) (lf 8560118009301034123400))) (node (node (lf 4765048839) (lf 32988906012708) (lf 123709958062288) (lf 13087408144)) (node (lf 1220755) (lf 12819341497) (lf 876643) (lf 15436636262)) (node (lf 55528894275589) (lf 6241787981) (lf 17114783959) (lf 55528894275589)) (node (lf 1417261) (lf 9076798002144061571270) (lf 3178789) (lf 1417261))) (node (node (lf 139273) (lf 3355754518) (lf 128108474179749) (lf 1597603)) (node (lf 2214780949) (lf 1630403) (lf 15906480301) (lf 138552827412566)) (node (lf 3154452519) (lf 7449862223) (lf 8523833435) (lf 3154452519)) (node (lf 8707709976289488437388) (lf 6376087635) (lf 3244337) (lf 8707709976289488437388)))) (node (node (node (lf 1597573) (lf 1369121227708629008) (lf 12913288357382577635406) (lf 3342675)) (node (lf 113811198713999) (lf 1423171021246464044) (lf 9076843046387410583718) (lf 13087604776)) (node (lf 12617728140) (lf 127007486173319) (lf 15638077617) (lf 16643981419)) (node (lf 97318121824421) (lf 15101206673) (lf 139105000063164) (lf 97318121824421))) (node (node (lf 13221568645) (lf 1466419) (lf 53332690051153) (lf 3244399)) (node (lf 3025491222364862709779) (lf 16980091053) (lf 128108608659625) (lf 12080472116)) (node (lf 811043) (lf 876621) (lf 2023603) (lf 811043)) (node (lf 876591) (lf 14497235092) (lf 3252619) (lf 876591))) (node (node (lf 13355786375) (lf 103916265447589) (lf 106993846205060452603936802) (lf 9664552976)) (node (lf 12147925125) (lf 104466222612656) (lf 1925347) (lf 16643981379)) (node (lf 125905692598437) (lf 7315628109) (lf 136905775456441) (lf 125905692598437)) (node (lf 4094009381) (lf 9076798002144061472918) (lf 3211559) (lf 4094009381))) (node (node (lf 92918464454789) (lf 136901614280873) (lf 1044961022799544484) (lf 15301640227)) (node (lf 2147663892) (lf 6778626117) (lf 69826438291503) (lf 15033262176)) (node (lf 56627600613383) (lf 14027448463) (lf 16980598971) (lf 56627600613383)) (node (lf 7449485359) (lf 14967070875) (lf 3211583) (lf 7449485359)))) (node (node (node (lf 1335443) (lf 11879702673) (lf 123710025162959) (lf 3211615)) (node (lf 1187857) (lf 16980091067) (lf 66527500755045) (lf 126455112319016)) (node (lf 14966841495) (lf 1035945575395639430) (lf 130857454665904) (lf 17046683755)) (node (lf 128104984289445) (lf 5839151123) (lf 69827176546398) (lf 128104984289445))) (node (node (lf 13221666949) (lf 417811) (lf 53332622934096) (lf 3342703)) (node (lf 10403111059) (lf 1432213954964701230) (lf 16712016101) (lf 139650057355316)) (node (lf 1859747) (lf 1695949) (lf 1859795) (lf 1859747)) (node (lf 1532077) (lf 1761367) (lf 3350935) (lf 1532077))) (node (node (lf 13355901063) (lf 828761849185206420) (lf 59930162520133) (lf 139647641436176)) (node (lf 188423) (lf 12752191664) (lf 68726792429613) (lf 17046683715)) (node (lf 125906229502117) (lf 13758931085) (lf 136905708339384) (lf 125906229502117)) (node (lf 11879686309) (lf 136904298930391) (lf 3162411) (lf 11879686309))) (node (node (lf 92368641532036) (lf 4228358203) (lf 61029808365639) (lf 876579)) (node (lf 1269787) (lf 13758931077) (lf 17114718439) (lf 139653010145376)) (node (lf 96218610196615) (lf 16040845519) (lf 9372081034554964132026) (lf 96218610196615)) (node (lf 4228243471) (lf 1567305453124927564) (lf 3178821) (lf 4228243471))))) (node (node (node (node (lf 155653) (lf 12819226791) (lf 53332690001999) (lf 3244363)) (node (lf 13758472325) (lf 12819341499) (lf 468430992672604198) (lf 16644333688)) (node (lf 1794203) (lf 6912860231) (lf 140203773452463) (lf 138553766936676)) (node (lf 1035923583015338118) (lf 6510223437) (lf 68727664902236) (lf 1035923583015338118))) (node (node (lf 2483101701) (lf 11879686289) (lf 17114603743) (lf 3195235)) (node (lf 936828446616682632) (lf 16980091061) (lf 7047274537) (lf 139649252048936)) (node (lf 122058542596238) (lf 57179973926980) (lf 811091) (lf 122058542596238)) (node (lf 6789194545579406164104) (lf 1728659) (lf 1148555360443547838) (lf 6789194545579406164104))) (node (node (lf 4764803079) (lf 1482805) (lf 123709958062288) (lf 92368640737296)) (node (lf 3556941829) (lf 2089151) (lf 1925227) (lf 15301640259)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 16712130791) (lf 55528894308389)) (node (lf 1532067) (lf 122610110881991) (lf 3244315) (lf 1532067))) (node (node (lf 2751537157) (lf 4228177943) (lf 468429893160960036) (lf 548899)) (node (lf 14429642899) (lf 680003) (lf 15906676909) (lf 14362173526)) (node (lf 8412526037914533249156) (lf 7449747535) (lf 8523849851) (lf 8412526037914533249156)) (node (lf 15906218149) (lf 6241869907) (lf 3326251) (lf 15906218149)))) (node (node (node (lf 1106053) (lf 8781505959783715618958) (lf 69825364418639) (lf 3162451)) (node (lf 9731956871) (lf 1548349) (lf 9076870068535266394310) (lf 17046986878)) (node (lf 12684845197) (lf 56630687948871) (lf 16040927409) (lf 136354877866086)) (node (lf 468396903785332744) (lf 14027448465) (lf 16980590828) (lf 468396903785332744))) (node (node (lf 4630814725) (lf 1450153) (lf 17114587351) (lf 3309933)) (node (lf 1204243) (lf 12685058221) (lf 8121032745) (lf 123157382692916)) (node (lf 303139) (lf 57179973910536) (lf 2056439) (lf 303139)) (node (lf 8560118009301034107016) (lf 14564352197) (lf 3187075) (lf 8560118009301034107016))) (node (node (lf 9597689991) (lf 32988906012692) (lf 15101264080) (lf 117657408552976)) (node (lf 12147925139) (lf 12819341489) (lf 1007723) (lf 1925187)) (node (lf 88255274378863047984037892) (lf 7315529805) (lf 16577781975) (lf 88255274378863047984037892)) (node (lf 3288703013) (lf 8191327264458147414166) (lf 3195173) (lf 3288703013))) (node (node (lf 2751602697) (lf 4161060886) (lf 130307497435301) (lf 14362001443)) (node (lf 1543675913) (lf 1728707) (lf 9298226494919463764140) (lf 139652339056726)) (node (lf 56628003282983) (lf 14027448519) (lf 8523833403) (lf 56628003282983)) (node (lf 1433647) (lf 8255168603) (lf 3178813) (lf 1433647)))) (node (node (node (lf 1204359) (lf 11879702697) (lf 123710025195735) (lf 3178845)) (node (lf 11745222791) (lf 1423205656064114732) (lf 9076870068535266164902) (lf 117659019165736)) (node (lf 12617678988) (lf 127008023044231) (lf 130857723298000) (lf 16644923512)) (node (lf 92919941079177) (lf 1008921229322190992) (lf 16980476092) (lf 92919941079177))) (node (node (lf 11074117765) (lf 434227) (lf 53332690051105) (lf 3260783)) (node (lf 10134659219) (lf 1564735) (lf 16712016103) (lf 15772057652)) (node (lf 1351843) (lf 745551) (lf 2056419) (lf 1351843)) (node (lf 876603) (lf 118761350267028) (lf 3260675) (lf 876603))) (node (node (lf 11208351879) (lf 103915996881045) (lf 15504023779) (lf 15771762704)) (node (lf 1237015) (lf 104466222612656) (lf 2056427) (lf 16644595832)) (node (lf 99517145063557) (lf 14027432133) (lf 136905775325369) (lf 99517145063557)) (node (lf 3020201997) (lf 9076798001593970114710) (lf 3227943) (lf 3020201997))) (node (node (lf 79174032212100) (lf 16711622825) (lf 1062975421309026468) (lf 15302156388)) (node (lf 1476558856) (lf 6778560517) (lf 13503584176538450182222) (lf 15772418144)) (node (lf 6912598055) (lf 14966972615) (lf 17114816731) (lf 6912598055)) (node (lf 4228243495) (lf 1126021967331868826) (lf 3244351) (lf 4228243495)))) (node (node (node (lf 1597587) (lf 1450159) (lf 140202833862871) (lf 3244383)) (node (lf 44533509529617) (lf 139100906021045) (lf 7047274597) (lf 11275165736)) (node (lf 104463940632718) (lf 5436399685) (lf 129757943038128) (lf 17047576702)) (node (lf 101716168319113) (lf 6107586579) (lf 69827176546366) (lf 101716168319113))) (node (node (lf 13221798021) (lf 12550840499) (lf 53332622934048) (lf 3252619)) (node (lf 12013756563) (lf 1564859) (lf 15638241449) (lf 14362001475)) (node (lf 1351717) (lf 1794253) (lf 1859763) (lf 1351717)) (node (lf 1925293) (lf 51682885648454) (lf 3244303) (lf 1925293))) (node (node (lf 13356032135) (lf 846776247694688404) (lf 59930162520101) (lf 11274616867)) (node (lf 5838659591) (lf 12617973936) (lf 13429720636300764741676) (lf 17047249022)) (node (lf 125906229436549) (lf 15906480269) (lf 136905708208312) (lf 125906229436549)) (node (lf 12685025453) (lf 16711950553) (lf 3195179) (lf 12685025453))) (node (node (lf 9731940485) (lf 4094124083) (lf 56631493189671) (lf 1925155)) (node (lf 155037179535378) (lf 15369543813) (lf 16040911055) (lf 126459138850916)) (node (lf 127005338443943) (lf 16040714383) (lf 2072701) (lf 127005338443943)) (node (lf 7449600047) (lf 1567320846287716428) (lf 3293509) (lf 7449600047))))) (node (node (node (node (lf 155655) (lf 11745419407) (lf 69825498701911) (lf 3260747)) (node (lf 918828891648401540) (lf 12550824091) (lf 495453140528185382) (lf 16912449571)) (node (lf 14698111123) (lf 6912925767) (lf 9372022478413690945710) (lf 139653278580836)) (node (lf 1384489) (lf 5436448785) (lf 68727664902204) (lf 1384489))) (node (node (lf 4630585349) (lf 1450157) (lf 14967070935) (lf 3228003)) (node (lf 936845489248256140) (lf 1548461) (lf 8121032805) (lf 12080144436)) (node (lf 6509830161) (lf 43985163288584) (lf 811059) (lf 6509830161)) (node (lf 8560118009301034123428) (lf 14698602707) (lf 1148555359906676926) (lf 8560118009301034123428))) (node (node (lf 2617434119) (lf 33538661834789) (lf 15101313240) (lf 98965710602256)) (node (lf 1243022085866012676) (lf 17114325179) (lf 893035) (lf 15302418532)) (node (lf 55528088969221) (lf 1679437) (lf 16712130775) (lf 55528088969221)) (node (lf 1925307) (lf 119311441649815) (lf 3211553) (lf 1925307))) (node (node (lf 73733) (lf 4161159206) (lf 486445941139210276) (lf 1597475)) (node (lf 14429642887) (lf 811075) (lf 16980484301) (lf 15772336214)) (node (lf 8412526040113556504708) (lf 6375989319) (lf 8389615707) (lf 8412526040113556504708)) (node (lf 15906349229) (lf 8255152219) (lf 3178801) (lf 15906349229)))) (node (node (node (lf 1204357) (lf 1450033) (lf 12913153249393756520526) (lf 3227987)) (node (lf 11745239183) (lf 68723570860085) (lf 9076870068535266394278) (lf 98967321215016)) (node (lf 10335977612) (lf 127008023109831) (lf 15906709713) (lf 138553901154406)) (node (lf 468400752277372936) (lf 15101206733) (lf 139105000063164) (lf 468400752277372936))) (node (node (lf 10000343173) (lf 11879653521) (lf 17114587343) (lf 3342701)) (node (lf 1543675923) (lf 139100905971885) (lf 15638257893) (lf 125356405981236)) (node (lf 319523) (lf 647245) (lf 2023651) (lf 319523)) (node (lf 483373) (lf 14564237461) (lf 3195139) (lf 483373))) (node (node (lf 10134560903) (lf 29140413874196) (lf 1859683) (lf 125353990062096)) (node (lf 1220741) (lf 12819308721) (lf 1941739) (lf 1597547)) (node (lf 88255274414894044026257412) (lf 6241755205) (lf 2039929) (lf 88255274414894044026257412)) (node (lf 4094042157) (lf 9076798002144061571222) (lf 3227941) (lf 4094042157))) (node (node (lf 335881) (lf 12416622761) (lf 1062977070778040516) (lf 14362632278)) (node (lf 2214780937) (lf 1859779) (lf 1957999) (lf 125359358771296)) (node (lf 2751782919) (lf 14966989007) (lf 17114833147) (lf 2751782919)) (node (lf 3288719399) (lf 6376087579) (lf 3277117) (lf 3288719399)))) (node (node (node (lf 1335431) (lf 97318524493969) (lf 140202833862875) (lf 3277149)) (node (lf 13892706439) (lf 12685107381) (lf 9076870067985174806694) (lf 123156577386536)) (node (lf 10403111055) (lf 963883583311200390) (lf 130857723297968) (lf 16912449643)) (node (lf 101716705222823) (lf 1728595) (lf 2089087) (lf 101716705222823))) (node (node (lf 13221601413) (lf 3959857203) (lf 53332689952801) (lf 3285391)) (node (lf 10403094675) (lf 8523341883) (lf 15638257833) (lf 136351522422836)) (node (lf 1368227) (lf 876635) (lf 2056403) (lf 1368227)) (node (lf 10994736881380318609442) (lf 14094467220) (lf 3293443) (lf 10994736881380318609442))) (node (node (lf 13355835527) (lf 846777897163571364) (lf 8634112179769926238370) (lf 136349106503696)) (node (lf 188435) (lf 12752224440) (lf 1941613) (lf 16912449603)) (node (lf 125906229469349) (lf 15906513101) (lf 136904835801273) (lf 125906229469349)) (node (lf 7315234853) (lf 15101272279) (lf 3260711) (lf 7315234853))) (node (node (lf 92368171745412) (lf 136351858458792) (lf 1062977070777794724) (lf 15435874339)) (node (lf 2147663880) (lf 11953940561512599404548) (lf 13503516619794991923246) (lf 136354475212896)) (node (lf 6912532487) (lf 16040714439) (lf 17114816699) (lf 6912532487)) (node (lf 3154436111) (lf 68725987057755) (lf 3277119) (lf 3154436111)))) (node (node (node (lf 873787397950718084) (lf 11879702673) (lf 15101321431) (lf 3293535)) (node (lf 2951695242168969052168) (lf 16980091067) (lf 57731273498665) (lf 15771959336)) (node (lf 122056126677134) (lf 4765294601) (lf 1007715) (lf 138555109113976)) (node (lf 128104447385737) (lf 12470404365078690807826) (lf 69827176415294) (lf 128104447385737))) (node (node (lf 7231862348606289805445) (lf 12148170899) (lf 53332622835744) (lf 3187075)) (node (lf 7748434236364146507923) (lf 17114325179) (lf 136904835899561) (lf 14362894422)) (node (lf 29140078370853) (lf 1925325) (lf 1728691) (lf 29140078370853)) (node (lf 1433763) (lf 51682885648406) (lf 3178773) (lf 1433763))) (node (node (lf 7305658333200028598407) (lf 846777897163456660) (lf 59930162274341) (lf 11275624488)) (node (lf 712727) (lf 1597507) (lf 13429788191944845393964) (lf 123159664394326)) (node (lf 6641602578041397330052) (lf 1695823) (lf 1121531562716496056) (lf 6641602578041397330052)) (node (lf 15906250925) (lf 136354476007638) (lf 3244331) (lf 15906250925))) (node (node (lf 11611021453) (lf 8254890043) (lf 61029808136231) (lf 1335403)) (node (lf 155037179789339) (lf 1026932878448541828) (lf 16040911023) (lf 15301697636)) (node (lf 127004935774343) (lf 8781650092566125265038) (lf 68727732019293) (lf 127004935774343)) (node (lf 4058562945784431820814) (lf 1826911) (lf 3342661) (lf 4058562945784431820814))))) (node (node (node (node (lf 286739) (lf 16040452263) (lf 69825498701903) (lf 3293515)) (node (lf 1171471) (lf 16845856923) (lf 128108608413863) (lf 16912769148)) (node (lf 14698373275) (lf 5839052807) (lf 16040960209) (lf 15435915366)) (node (lf 22542605918217) (lf 6510223377) (lf 68727664771132) (lf 22542605918217))) (node (node (lf 2483200005) (lf 11879686289) (lf 17114587355) (lf 3178861)) (node (lf 936845489248256136) (lf 16980091053) (lf 66527500738601) (lf 13087703092)) (node (lf 158336117121040) (lf 57179302821896) (lf 679987) (lf 158336117121040)) (node (lf 8560081976655523119240) (lf 14430134419) (lf 1148553160883421374) (lf 8560081976655523119240))) (node (node (lf 4764917767) (lf 33538661720085) (lf 15101313232) (lf 9664225296)) (node (lf 12147925139) (lf 17114325167) (lf 909419) (lf 15435874371)) (node (lf 55528894341157) (lf 5436448837) (lf 17114783975) (lf 55528894341157)) (node (lf 1053944579064430754) (lf 135804250415255) (lf 3293473) (lf 1053944579064430754))) (node (node (lf 2751602697) (lf 4161159190) (lf 125909316706469) (lf 1335363)) (node (lf 117657878806662) (lf 1614019) (lf 16980484269) (lf 136353804124246)) (node (lf 1368103) (lf 7449731143) (lf 8389615675) (lf 1368103)) (node (lf 15906218125) (lf 6241869851) (lf 3211569) (lf 15906218125)))) (node (node (node (lf 1335429) (lf 1369121227842879504) (lf 12913288357932669026382) (lf 3277139)) (node (lf 13892722831) (lf 68723570810925) (lf 8781695141208057757862) (lf 11274838056)) (node (lf 12617728148) (lf 118211393151111) (lf 15906709681) (lf 139653412798566)) (node (lf 468400752277356552) (lf 14027432081) (lf 16980590780) (lf 468400752277356552))) (node (node (lf 11074084997) (lf 1450129) (lf 1843297) (lf 3211631)) (node (lf 5570207763) (lf 16980091061) (lf 136904835916005) (lf 126455917625396)) (node (lf 417827) (lf 745549) (lf 2023635) (lf 417827)) (node (lf 483375) (lf 14497235140) (lf 3227907) (lf 483375))) (node (node (lf 11208302727) (lf 32988905898004) (lf 6913040483) (lf 126453501706256)) (node (lf 1482901) (lf 12685090993) (lf 1958123) (lf 1925315)) (node (lf 99517413531813) (lf 7315497029) (lf 136905775456473) (lf 99517413531813)) (node (lf 7315267629) (lf 9076770979996205891734) (lf 3309861) (lf 7315267629))) (node (node (lf 92918464454791) (lf 16711622837) (lf 1062977070778040484) (lf 15033720928)) (node (lf 2214764553) (lf 1613893) (lf 69826438291535) (lf 126458870415456)) (node (lf 6912548903) (lf 16040730831) (lf 16980599003) (lf 6912548903)) (node (lf 4228259887) (lf 16846151899) (lf 3326269) (lf 4228259887)))) (node (node (node (lf 1597575) (lf 11879702697) (lf 15101321435) (lf 3342685)) (node (lf 927837190414786694) (lf 1548475) (lf 1908841) (lf 125355600674856)) (node (lf 14966546575) (lf 1035941177349128326) (lf 130857723101360) (lf 16913358972)) (node (lf 128104984289447) (lf 6107619411) (lf 69826438225983) (lf 128104984289447))) (node (node (lf 11074183301) (lf 483379) (lf 53332555735073) (lf 3309935)) (node (lf 12013707411) (lf 8523341871) (lf 136904835915945) (lf 138550545711156)) (node (lf 1466531) (lf 12175328519692063703106) (lf 2056371) (lf 1466531)) (node (lf 1433773) (lf 14497120404) (lf 3326211) (lf 1433773))) (node (node (lf 11208417415) (lf 846777897163571348) (lf 1876069) (lf 138548129792016)) (node (lf 5838659603) (lf 12752224432) (lf 68726792429645) (lf 16913031292)) (node (lf 125905424130181) (lf 15906480325) (lf 136905708339416) (lf 125905424130181)) (node (lf 7315365933) (lf 16711885015) (lf 3309863) (lf 7315365933))) (node (node (lf 92368641532038) (lf 1531963) (lf 1892455) (lf 15436374118)) (node (lf 2147647496) (lf 15369609413) (lf 13503584176538449985582) (lf 138553498501216)) (node (lf 88859811084653856798556166) (lf 13893165199) (lf 16846119099) (lf 88859811084653856798556166)) (node (lf 7449468967) (lf 68725987057741) (lf 3350935) (lf 7449468967)))) (node (node (node (lf 1089541) (lf 11879686313) (lf 140202833862863) (lf 3318163)) (node (lf 2951695242168969035784) (lf 12685058221) (lf 8121032807) (lf 136350717116456)) (node (lf 122058542629014) (lf 5436399625) (lf 1007699) (lf 139654620758136)) (node (lf 128105521225897) (lf 1761491) (lf 1148555360443678942) (lf 128105521225897))) (node (node (lf 1105927) (lf 12550824083) (lf 53332488618016) (lf 3219847)) (node (lf 1220629) (lf 1564847) (lf 16712016041) (lf 15033172035)) (node (lf 55528357437477) (lf 1925327) (lf 1126035161941164210) (lf 55528357437477)) (node (lf 1532079) (lf 47834259308566) (lf 3227925) (lf 1532079))) (node (node (lf 1122313) (lf 4228276247) (lf 486445941139456068) (lf 12080021539)) (node (lf 5838659603) (lf 565315) (lf 16980484325) (lf 125358687682646)) (node (lf 8412526040113757855906) (lf 5436465223) (lf 136904768684216) (lf 8412526040113757855906)) (node (lf 12684992677) (lf 1794139) (lf 3260715) (lf 12684992677))) (node (node (lf 13758505101) (lf 4228341787) (lf 495453140528414790) (lf 1925283)) (node (lf 1269907) (lf 1630279) (lf 17114718415) (lf 15772450916)) (node (lf 127005338427527) (lf 1712209) (lf 68727731888189) (lf 127005338427527)) (node (lf 11879702695) (lf 53332690034775) (lf 3162443) (lf 11879702695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1672391c3050775 0xb040e347258ac6 0x147c2ce42bd857a 0x1c9e18283c08583) (w 0x6d415b816904c9 0x16c42e485dd0296 0x242d485af0b56 0x1cae03480f48e53)) (q (w 0xd0a396c52104cd 0xef2397c421082e 0x8cc13347318a4e 0x1cd62b6858a8e67) (w 0xf2e1e5852f07a1 0x162a1e8c6350ba9 0xafc0e345d58a56 0x113c23f47378576))) (q (q (w 0x1cee2b6858e8e73 0x180239ec4df0e69 0xb0c2d1473f8c7e 0x1d0e28f85988e83) (w 0x17023a2c17d00b9 0x87c0e345c18c7e 0x7e40fa82648e8f 0x7e611582da83eb)) (q (w 0x1baa3a4c2330499 0x164a3a5c5410a8a 0x187c303474d89be 0x1d3e0da83370bc2) (w 0x163a3a8c14f04b9 0x16e42f147538546 0xe7c1d845e3836a 0x1d5e29284628eab)))) (q (q (q (w 0x723acc571038d 0x164a369c6830da6 0x3fc00e475b89ca 0x1d7e2a085588ebb) (w 0x1d860aa822b0355 0x16723b1c4d50b25 0x2d408d47658ad2 0x17862f081b4816b)) (q (w 0xea61d4810507e5 0x161a3b3c2330495 0x15dc29f47698ac6 0x1db629085868ed7) (w 0x13d419b873f0c5d 0x1dc62b6859e8edf 0x16ba3b9c1ff0a31 0x1dd600485dd0c76))) (q (q (w 0xa6e14d82ad038d 0x11823bbc2330491 0x40c1f947798a3a 0x1df611982648ef7) (w 0xa7614e82b1038d 0x16da158c14308c5 0x2e407345b78b72 0x16e60a181888173)) (q (w 0x11b23bfc37f0a31 0xa2c16b478189c2 0x1e161eb85568f07 0x7fc0cac1950301) (w 0x15d62ba81c68f0f 0x1dcc09a81950a31 0x16c174831506d6 0xf020cac4870912))))) (q (q (q (q (w 0x1dce202848981ba 0x121c2a187850329 0xb641528736832b 0x12a40c5478985b6) (w 0x1e360a1806d0f17 0x121c2a181950ab1 0x121e2b18582832b 0x16be2d885af0011)) (q (w 0x144a0c0c1350301 0x7fc16b45b18726 0xdfc289478f8406 0x14641aa84ea8f23) (w 0x19c07a47938a2a 0x1dae1d2876a8f2b 0x6323cbc34f0b05 0x5ec0e3479980da))) (q (q (w 0x1e7608081108f37 0x6d23bac7750369 0x149413245dd8bba 0x180e30183368f3f) (w 0x1e861558295038d 0x1e8e2b984270ef5 0x9023d2c4df08dd 0x1a432140bb8176)) (q (w 0x150c2ac47a780da 0x16ac2d480088f53 0x16ae06e83be8b53 0x192a2bac4d30ae9) (w 0x36407a47ab80ce 0x1ebe2b685a08f5b 0xc523c3c1350f0d 0x1ec63c2831585d2)))) (q (q (q (w 0x9a23d9c05b0301 0x50c3c547b58466 0x1ede05f83b08f17 0x1ee61df852704d1) (w 0x3d23ddc2fb08e1 0x30c07b47bd80da 0x1f0607f810e8f7f 0x92a3e1c07d0149)) (q (w 0x3743dc476d8eda 0x43c03d875c8f8b 0x44a3aec3ad0226 0x89c05240818102) (w 0x1f261c3843c8f8f 0xed23e5c06d01ed 0x1f3e12587cd817e 0x1f4634984050d45))) (q (q (w 0x2e609080b90245 0x14fa3e9c103021d 0x1862143c287050a 0x155a39fc3370e7e) (w 0x1f5e1ed87d58a86 0x1f66238835708dd 0x1f6e126852508c1 0xd5628c83550a29)) (q (w 0x11fa3eec3d70ab9 0x1e823efc3bf0a46 0x1f8616c82d50432 0x29a3f1c4b90ab1) (w 0xf6c2ad47e5811a 0x150c25985588fcf 0xa5c15281c68fd3 0x8ec0b082548fd7)))))) (q (q (q (q (q (w 0x13c43a747ed8372 0x148c24147ef89de 0x1fce259855e8fe3 0x1cba3fac4d50b19) (w 0x1cda397c6a70d66 0x1fde16a82db044a 0xb62224c41d0891 0xa7c3d0873703fe)) (q (w 0xb6c111873683ff 0x23410547f985aa 0x7fc39b82190ff7 0x7fe3fc829f0f42) (w 0x1ff60b382ff0921 0x972144c1010511 0x43a017c02d005e 0x137c2c647ff8202))) (q (q (w 0x200e18283be9003 0x167a402c03108e1 0x14ec12c459f89f2 0x16de2db8008900f) (w 0x1242404c5470919 0x202e22984ad0a96 0x1202406c4d50a2d 0x137c239480f889e)) (q (w 0x204e01981129023 0x2056182844f0905 0xb6240bc5750b41 0x114c24548198e6e) (w 0x20762b1859a9037 0x169c2d185010ae9 0x169429585a68aeb 0xcc0f081608b4b)))) (q (q (q (w 0x4dc12045a78266 0x15e626985788483 0xc5a282c4cf0a09 0xbb422a431785d2) (w 0xbf617382fc88ab 0xc620c1c1350305 0x1334275431985d2 0x586099816089d7)) (q (w 0x58a0aec13302b9 0x4cc0b241638266 0x57e099815e82cb 0x2ea3c2c5450f09) (w 0x15143ee40bb850a 0x137626284dc850b 0x5da26dc4c509b5 0xb8c1ce4177825a))) (q (q (w 0xbd616f82f4873b 0x13ca27bc4c709ed 0x131c27a44f3898e 0x1146264845089eb) (w 0x5320a5c12b0295 0x126c40a414d8256 0x1fb60e187ec8fbb 0x1d723f7c4c70fdd)) (q (w 0x4ac394475d85ce 0x16d62da80088e53 0x222d6c5ad0011 0x17640da40098b66) (w 0x17662ed81b48b67 0xcda0dac5df0369 0x180419b45db8bfe 0x17fe30283368bbf))))) (q (q (q (q (w 0xcda300c607066d 0x18341ce43378c12 0x181e307839c8c0b 0xe72304c6110739) (w 0x1894228439d8c16 0x183631184508c17 0x16ca228c62108a1 0x18f42ed45b38c7a)) (q (w 0xe7631e839c8bb7 0x172a228c63d08a1 0x18fc2d645cb8c7e 0x176631f85d88b5b) (w 0x18322efc63f0bbd 0x18ec2df460d8c7e 0x173631d85cc8b7f 0x18122e9c63b0ba5))) (q (q (w 0x18ec30546058c76 0x183e31a86328c17 0x6d2004c6350011 0x18d42ff41b58c6a) (w 0x171e30f85c68bff 0x18722fdc61f0bf5 0x187c2da46118c3e 0x180630f86008b6b)) (q (w 0x722f7c5f70bdd 0xbac00e45f78d9e 0xb9e173801c85d7 0x7230ec6650039) (w 0xb7400e461f8d9a 0xba6174801c85bb 0x72176c2ed0039 0x1b1400e46218d22)))) (q (q (q (w 0x189636b801c8c47 0x72319c6db0039 0x1b2400e46358d7a 0x18f6360801c8c77) (w 0x7231fc6a70039 0x6c1a1401d8c92 0x192633483428037 0xd0a008c0110685)) (q (w 0x19fc3244017802e 0x17de33f85f68687 0x2ea22ac13908a9 0x4a430e40bb826e) (w 0x187e33e861e8c3b 0xbb216ec66705b9 0x4c422842ed8272 0x1836098860c88a3))) (q (q (w 0x1882305c1310c15 0x19cc31146218cba 0x189634386248c47 0x18d2319c68b0c65) (w 0x19dc31d46358cda 0x18f6337863c8c77 0x7231fc6610c7d 0x50c3ed401d8c82)) (q (w 0x19260a184648c83 0x19960a187570491 0x4400b801b0da5 0x8f412c46698e26) (w 0xc14357467f82aa 0xe6418385ae8d23 0x1c12353c3bd0782 0x129435646bd894a))))))) (q (q (q (q (q (q (w 0x1b1625287028d83 0x99a364c2ef0769 0xdc12a46cd8462 0x1d62367c7ed0476) (w 0x7762c9858f03ba 0x1b5e2a283d70ab5 0x5c60b581710ee9 0x95c01b81e302c1)) (q (w 0x164c2c7853704aa 0x8ec36782568db7 0x88c10c81c68d9f 0x1d6606a85ae8447) (w 0x2923edc2b305a1 0x10043b247ed86fe 0x20560b7880e8ecb 0x207e096812b0311))) (q (q (w 0x15bc21283a50ef5 0xe9c07180bc9043 0x31c07f823d1047 0x1c4c1118654818f) (w 0x1b3412d48258d06 0x99a366c0bf01d2 0x20a606a88278472 0x163a415c52704cd)) (q (w 0x5bc241482d8ae2 0x10a42128668905f 0x20ce0b682689063 0x1c6c00880170c65) (w 0x20de16182d6906b 0x22c41cc07d0141 0x1d6606c87589077 0x131426585850e29)))) (q (q (q (w 0x20fe2f58290907b 0x9e415c81b50be9 0xd6401a82fc9083 0x210e0678113076a) (w 0x14a2422c4cb0b05 0x159c2c34847846e 0x38c07286d29093 0x7bc0f8859a9097)) (q (w 0x213e2768516909b 0x1792428c0bf01ed 0x992429c20f0b66 0x31242ac237056a) (w 0x11822dec5a90b7a 0x149424148578992 0x216e0f7826490b3 0x62a422c4c51089))) (q (q (w 0x2176036812d0256 0x120a22dc45b0a51 0x113c230485f808e 0xd941b4847e90c3) (w 0x217e022885e90c7 0x117a432c4f90a31 0x18541fd4867889e 0x14dc2c743fb8bfe)) (q (w 0x131c2cc461584b6 0xd4422f48698996 0x21b627c85a490d7 0xed2437c44f10bd) (w 0x1b41944871873e 0x10f41b1859890e7 0x131442b4875880e 0x13640e6858490af))))) (q (q (q (q (w 0x116e2be845a90ef 0x16f22bec2ef10e1 0xec1734879815a 0x21f61c3832a90f7) (w 0x136626c877910ed 0x62a3bcc16f0315 0xe0c19b4877804e 0x6c00b862290ff)) (q (w 0x136c2c148818022 0x514031818e9107 0x61e0c38268828b 0x10f2442c0d10c49) (w 0x33c1da48878702 0x4cc43d4889873e 0x222e31884f490f7 0x166a446c27904cd))) (q (q (w 0x13fc3b8488f8ad6 0x23c1c580a49123 0x13ec186837c9127 0x2256214808f0716) (w 0xb0c2ba822505ad 0x180431584da912f 0x226e31c84f49133 0x6c00880170c69)) (q (w 0x14f4421489d8dca 0x210e08985a704b6 0x614150889f819e 0x228e27385929143) (w 0xbbc452c06d0655 0x22a61cf83d2914f 0x15d2455c5710b21 0xaf440b48ad857a)))) (q (q (q (w 0x118a40bc2250436 0x135442748af889e 0x22c61a58582909f 0x71a459c22f05ad) (w 0x15c4248848b040e 0x164c2c784e70a66 0x22de03d80a4916b 0x163245cc4fd0925)) (q (w 0x16360e3829b09ce 0xbf245dc01710f5 0x100430048bd8022 0x100430148bf880e) (w 0x1d9430148c1880e 0x231611b82649187 0x20d638d801b1069 0x231e1cf83d7075d))) (q (q (w 0x23261cf83d70761 0x1b62465c4b30f09 0x8243d048cd8856 0x7fe3fc81ff0fc2) (w 0x1f86112821b038d 0xbfc1e948cf85a6 0x10ac45648d181a6 0x234e11782da915b)) (q (w 0xba246ac22f0ca5 0x15942c148d78196 0x122c103818091b3 0xff421e48db8922) (w 0x1156268845491bb 0xbaa3fac28b0fe9 0x158c2cc48df874e 0x238e03f811291c3)))))) (q (q (q (q (q (w 0x292472c4e50e69 0x1682473c21d011a 0x282474c501058e 0x1b3c46748eb8116) (w 0x21f6034887c8d9f 0xc8c467c3650879 0x135c22f48ed8702 0xbfc1e448ef85e2)) (q (w 0x23ce1ab82fc91e3 0xe0447ac3030645 0x23e6431843c91ef 0x1d6447dc17504d1) (w 0x23f62f085dd0b6a 0x23fe1b1835f08fd 0x18bc27b48f991f2 0x6560ca848c9203))) (q (q (w 0x24162a089038916 0x162a483c1250f91 0x13e440b490989be 0x23408d490b8a8e) (w 0xf341b98316921b 0x15141d3890f879e 0x244624f8698874f 0x58601d846902c1)) (q (w 0x1c8a489c3a10769 0x56423747f18fe2 0x114c237491589c6 0x12bc229846c922f) (w 0x246e1cf83ce9233 0x247614b82230f11 0x240a48fc2a90e75 0x24862a184af08a6)))) (q (q (q (w 0x1a9c06b80db0b6d 0x1f8a06dc603066e 0x1fe23f1c4df0baa 0xf543aa491d923a) (w 0xfd41ff843a9247 0x4b40978264924b 0xb8c17085aa924f 0x7e613681f89253)) (q (w 0xe61d780390761 0x1aea495c16f04d1 0x20bc347492d9252 0x125c25984bf0d8e) (w 0x1692497c2e505c2 0x1d8436149318a02 0x12ac252805f0d1e 0xb841918325092e))) (q (q (w 0xf5449646c385be 0x24ce154858e8ec3 0x15243a049358daa 0x111a3a0c5630db2) (w 0x151c2cf49378722 0x9f613e88468b3f 0xb9417182330a51 0x6460c8848c9273)) (q (w 0xb8449dc4ab064d 0x152c1e742df85be 0x24f60f1815c85c3 0xb7a49fc2a90b25) (w 0x23343a042df80da 0x233621185a48e83 0x10b42d249418a02 0x158449a44ff89fe))))) (q (q (q (q (w 0xb94171857b0a52 0x15843a049358466 0xb9417185290ac6 0x24d436a89290d76) (w 0x21c2171c6a50466 0x1a407b46d585f6 0x15141eb83cc8e83 0x150c2598556926b)) (q (w 0x251625c85569287 0x251e1e480590799 0x25262a2839f07ae 0x252e02f822d034d) (w 0x155a4a6c0e507a5 0x1e124a7c54507b2 0xe34225492f925e 0x241627c890492a3))) (q (q (w 0x11ba496c92f1259 0x139417e492f84a2 0x374133495389be 0x255e06e80f492ab) (w 0x1b0a4acc30f07a5 0x9b40ff8647070e 0xb7c34786cb0cce 0x7fe49686d105c6)) (q (w 0x1afa171c0950245 0x251a323c1ff0ec2 0x1112361c52b0a6a 0x10740ff86bf0c8e) (w 0x24a435d81ff0d7e 0x191e1bf844283ff 0x111a35fc2a1021d 0x8ac28d47618846)))) (q (q (q (w 0x7e615181f8925b 0xec24adc06701ed 0x15c43f0495d8746 0xdb41b785a492bf) (w 0x258e25f855e92c3 0x259623883ad04b1 0xe3c4b3c07f0151 0x25ae137855892d3)) (q (w 0x14524b6c2af0e99 0xe941e6496f86de 0x224620f889092e3 0x11ba4b9c1e102b9) (w 0x1cc4134497589c6 0xf3418988de92ef 0x1d1246fc54b0796 0x9523a2c3130116))) (q (q (w 0x1d1a4bcc1550476 0x85c28a42138426 0x1d1e2c9829d09fa 0x25ee0bd82170351) (w 0xc524bec5470915 0x25fe246848f0a96 0x26061a883e1066d 0x260e27c85470925)) (q (w 0x261615a82b70e9d 0x5724c3c3db0aad 0x11b40ef89898076 0x1d342c5853308de) (w 0x3b421e498b89be 0xa74455498d8652 0x1cc413348ab838e 0x71a4c8c0dd131f)))))))) (q (q (q (q (q (q (q (w 0x163c2c581e50506 0x9c2db898083cb 0x9242c3824b0b0a 0x265614785869327) (w 0xa3c12481d50b11 0x9a402483be932f 0x8f430e499981c2 0x267606e82689337)) (q (w 0x12dc4cfc7dd0ce9 0x12cc4b549a1825a 0x4b418284829347 0x125c42e49a58262) (w 0x26a626a8460934f 0xef24d5c4ab0cb5 0x9b416a47438e86 0x4b42a1899e935b))) (q (q (w 0x267c4d08558933f 0x14b42988964933f 0x12f40aa85590abe 0x2596138899f0ce2) (w 0x19ac2a284bf0ab1 0x26924b2c27112ca 0x150c33586750946 0x26724cfc5590a8a)) (q (w 0x267a4cec12f025a 0x267e4b2865b04de 0x259432d84b91141 0x83416b4965933e) (w 0x9b432d89ab103e 0x259434082b30546 0x151c3d7481f924e 0x1b3a4d0c4f9133f)))) (q (q (q (w 0xa8c16988010456 0x1b3e40f867b0252 0xb4a400c2b3124d 0x19ec09486cf12be) (w 0xb4e40082a3103e 0xc8a367c06f0e89 0x17fc303434f869e 0x13b41fe85a48bff)) (q (w 0x158c20285988e8b 0x257e4ce866a903f 0x138c3d08979038d 0x5540d2846f02f6) (w 0x196c115845304da 0x125c25284ab0ce2 0x2594340867b0252 0x954017899a934b))) (q (q (w 0x6ac0be817b0f42 0x9b433d8129034a 0x1440468072805f 0x13f44bd84930416) (w 0x54c16887a102f6 0x9b411584b5005e 0x249c42e82b30cb6 0x152c33d8129134a)) (q (w 0x54e0bd88b8805f 0x25fa017c02f12bd 0x25e23d0c48f06d6 0x187214ac26d052a) (w 0x187205ac02d016a 0x13c33f8807100a 0x84c25d81a50356 0x9b433d8129052a))))) (q (q (q (q (w 0x2cc05a467f82aa 0x81433f802d0c3a 0x69402781830406 0xa5410984bb0356) (w 0x19ec094826d02aa 0x128442e40b5805e 0x259434080b50cb6 0x22b205ac02f0cea)) (q (w 0x4a633d81290a92 0x1da429483e30bfd 0xa7c09486890ac6 0x9b411582d10516) (w 0x120c159865b06ce 0x135c493885d0902 0x1c097812d10c2 0x19e433181310256))) (q (q (w 0x267433582d30d0a 0xbc33a86710932 0x1e05a89650d02 0x1234017c3750629) (w 0x1a04255885c816b 0x4b614588368253 0x1222098c28b0ec5 0x8162028183860a)) (q (w 0xed214fc28b0b1d 0xdb422542d38a6a 0x1876259890486db 0x19ac331c4bf0f09) (w 0x269c3c24671933a 0x267433586710cb6 0x146c1b785048cd7 0x2fc12646718a2a)))) (q (q (q (w 0x13941c6851a8ceb 0x19ee154875a8cf3 0x19fe115880105ad 0x196a094c66b0251) (w 0x92414581290cfe 0x4bc003865f0256 0x40c2bc853e800f 0x182a05dc2870176)) (q (w 0xb94228412985ca 0x4be172860c8257 0x21ba172c39f1269 0x8bc41b44518932) (w 0x18362a189028c17 0x260232dc0e50d9d 0x12d40a9465f898a 0x19ae24c886082a7))) (q (q (w 0x2052009c013074d 0x72c26c43a7893a 0x19fe25a874689b3 0x1de03b800b00f1) (w 0x1e6247852d0925 0x1d22247c4b91315 0x113c15844938286 0xa3414788528563)) (q (w 0x6c45d4681800e 0xed401d88f28d0b 0x1d4c30a85930a6a 0x244230ac0cf055e) (w 0x217c3ba46898956 0x9240f78279015a 0x1df41348189049a 0x1b3e003816f0466)))))) (q (q (q (q (q (w 0x1b3c0c481cd0491 0x932367c16f0466 0x7fc11986cf0042 0x5bc24e86cf8316) (w 0x9323a3c143089e 0x1d3430a475b8292 0xd5c2c942af855e 0x1d8e1bf83288c2b)) (q (w 0x1dfa3bac16f0fb9 0x1b4079477f89da 0x35c1df480181ba 0x205618288058732) (w 0x99c0b9827911f9 0x99242ec00704d2 0x1202430c27904f6 0x1e7e0f881ef0f3e))) (q (q (w 0x11fa437c46905f9 0x22e622788ad860a 0x220245dc0dd01e5 0xab42c948818dfe) (w 0x35c1de42ad89ce 0x177c30c840e81af 0x186606888d6881f 0x235e06f823904d1)) (q (w 0x25da0a6c1cb0299 0xa4195490381ba 0xc0406d806501e6 0x36e00380dd0782) (w 0x5c008801b0039 0xdb422249058ca6 0x24461c6844686db 0x249e1f183e90871)))) (q (q (q (w 0x181a49ac3d5075d 0x38c46f495f87d2 0x3600c800d083a 0x15a62b484090b31) (w 0x1d3a396c72d0b35 0x237e00384090816 0x10ea4b2c5390769 0x1fba4bcc43d0692)) (q (w 0x1c0b847ef800e 0x16a600385a882e3 0x16b2004c0070011 0x1c2db45ad800e) (w 0x16be00385ae8b6f 0x17822dac0070b69 0x1c2f145e1800e 0x177600385dc8bc7))) (q (q (w 0x17622d9c0070b65 0x1c0da45d9800e 0x1a9e00386a6836b 0x214a3a7c0070e9d) (w 0x1c2de4853800e 0x21e600388788b7b 0x1d62420c0071081 0x1c47e4759800e)) (q (w 0x25ee003898491fb 0x5da003c0071325 0x17824bfc5b50bae 0xe1c32b49818b6a) (w 0x52c2da85ce930b 0x15042a1870e9317 0x4400b863c9327 0xcda4cdc6f30036))))) (q (q (q (q (w 0x1494240499d8b6e 0xadc3be49a584d2 0x50c12649a782e6 0x1e6e09a879a9357) (w 0x184e2ed861307f1 0x9c4c543e787ce 0x9224c5c2490496 0xc4c24849af828e)) (q (w 0x180a4d8c54b02fa 0x268a4d9c40307fe 0x8cc4aa49a38a86 0x26de16687e8936b) (w 0x1a724dcc06b11a9 0x59c24a49bb8456 0x26fe25589ba937b 0x1c6c4e0c4050e49))) (q (q (w 0x23524e1c2b30586 0x3242fb49c5870e 0x125418983b1019a 0x152c1cf877d02ce) (w 0x134426789c3113a 0xcf419f899b0566 0x134c2c849c38682 0x270c38b49c7899a)) (q (w 0x1b924e1c2cb138e 0xacc4da49c9936a 0x71400682409397 0x22742a5839f0a7e) (w 0xcfc19e84d31396 0x270c12184d10682 0x716256848c801b 0x63a4e1c3d51391)))) (q (q (q (w 0x12b444089c98286 0x1ac4e183930a26 0x8ac34e822f120a 0x133c106800d137e) (w 0x13341a0833f067a 0x364db87130566 0x12542fb831307b9 0x974298823d01a2)) (q (w 0x63409d816704aa 0x17de26884cf031e 0x4ec12a823112a9 0x17dc1ea86e5031e) (w 0x8ac482869d00ce 0xcfc19e820d045e 0x1acc16682b30682 0x1c4c4df82cb001a))) (q (q (w 0x6640c845f7936e 0x122a0c8c4d1099e 0x6440b0848d00b6 0x14f411e83b310f6) (w 0x6ec12e82570a62 0x17dc06784d1099e 0x3435982cd0596 0x646189894c801b)) (q (w 0x6320ccc16f04c9 0x8cc0cc42cb82de 0x17de4e387168333 0xcf4267822f0b61) (w 0x26ea2d8c4cd067e 0x26e40c6494d8942 0x34384820d02de 0x25344aac22b0d3a))))))) (q (q (q (q (q (q (w 0x26ea4dbc00d0e12 0x343848955093a 0x157c1ed8392801b 0x1bfc11784b90a26) (w 0xb344db8713001a 0x133419f833d099e 0x157c1ed85b0801b 0x11b4237898904de)) (q (w 0x134426681bb0972 0x83403582ca8377 0xcfc11789050d3a 0x1c4c4a6833d0682) (w 0x90429f406b8376 0x1ae03586fe8377 0xb2a2d8c16f1205 0x26e434e494d893a))) (q (q (w 0x1ac34e820d129a 0x16e60b785b880d7 0x1d9a4a6c59704d5 0x8ac0354955851a) (w 0x1ac259870880d7 0x1c2426884cf0c1a 0x151c2d049b780d6 0x8a404b80b89373)) (q (w 0x3419f81c10302 0x14c02b81228173 0x2e61fe80b900a7 0x194a4ddc2ff00f1) (w 0xca434e80690452 0x26dc38989bf10e6 0x37405c89768e27 0x122c0b3854b0dca)))) (q (q (q (w 0x1ac38484d100f2 0x1c4a05cc4cf001a 0xbfc26784cd0f22 0x1e663cc869c8f23) (w 0x14a05cc7910171 0x65c4bb818107fa 0x37400681c102ce 0x96c167825880a7)) (q (w 0x229c0bb41c18a62 0xcdc2eb83b5070a 0x30c15b85b70b6a 0x1b2c26189b50182) (w 0x1a445d45d7817e 0x21ba2ebc4970bae 0x16f41da81c1003e 0x22ec05f85d70d66))) (q (q (w 0x1ac365833d00d2 0xe5c4bb80490a5e 0xf0418083bd0732 0x26e438d88d501ba) (w 0x133c006806b0e12 0x144422341c189a6 0x14c24a81c107fa 0x133c035870909a2)) (q (w 0x65c3cc40538172 0x152c24a819782ce 0x13441068053113a 0x125c267806b0e12) (w 0xcf419f83410172 0x125c106819680a7 0x12542a583dc832f 0x1c242688053032e))))) (q (q (q (q (w 0x26dc05c84cf00d6 0x22ec1cc85bc80a7 0x50c1ea86e50b56 0x5140c6818f02da) (w 0x241434e888100d2 0x834117822b095a 0x1b2c1a0833f067a 0x1bcc24b806b0e12)) (q (w 0x14c17f8713138a 0x178c44d40538172 0x2e4288844a828b 0x2714389405380a6) (w 0x133c2a5849505fe 0x706035870909a2 0x36c1fb858b0e2d 0x133426189c50872))) (q (q (w 0x3741de83970d96 0x1c244dc871b080a 0x134c267800d00d6 0x266c0cb81c10dca) (w 0xcf419f834100a6 0x11b2006c0b9092e 0x162a029c46f1312 0x16aa035c4cd09a6)) (q (w 0x36e06e80b99056 0xe20cbc39f1269 0x75c23041c1873e 0x12742dc434183a2) (w 0x144618287f089a3 0x15241fe81830dc9 0x17720c1c5a10b4a 0x216413245a18b9a)))) (q (q (q (w 0x1b44e445b982de 0x1c4e10689c88baf 0x16123c8c06d031d 0x133c28a47998ac6) (w 0x9223f8c00d099a 0x12cc3f8482b8286 0x1a741bf887290b3 0x133c25f8517060a)) (q (w 0x1fc424b800d099a 0x21bc1eb86e490df 0x156e42c87090ab6 0x1a7242cc00d05b1) (w 0x125c25f8305105e 0x1c24372844f0fe2 0x156e2ad85430a8a 0x1bfa437c2a105b5))) (q (q (w 0x156e3f8855b0972 0x9bc359816f0f15 0x1c2437f806d0ab6 0x12fc25984b90d3a) (w 0x15418b455b8fe2 0x134c16189b88fe3 0x34437489b899e 0x134c161818290df)) (q (w 0x60e44d8709099e 0x5a414586810bed 0x8cc3c58249031e 0x130c45086b30286) (w 0x12d434e849700da 0xe4c04c84ad0dfe 0x145419e8517067e 0x134e26684cf001a)))))) (q (q (q (q (q (w 0x1b9420e83d50795 0x1b322fbc0d301ba 0xb5c08982b30b4e 0x1b9244dc0bf0542) (w 0x1acc13a88591396 0x2fc1db889b07aa 0xbfc2fb80f301ea 0x156c19582ef10e6)) (q (w 0x125c34e806d06fe 0x133426785170a2a 0x12b425a84d3001a 0x3426684cf0a2a) (w 0x156e136886e89a7 0xca42fbc0650eb1 0xb04133847d1182 0x1b2c261877d103a))) (q (q (w 0x30447e48598466 0x92c4d7886f8186 0xacc15a82d70516 0x23bc4d3852910b2) (w 0x8cc03587170ac6 0x1bfc227855b0d66 0xdfc36584c30976 0x1bcc0c1871b092e)) (q (w 0x133c28b85150e12 0x16b2035c00d099a 0x214c2f382b51052 0x72c3cf820f0056) (w 0x6340c5832b0612 0x1a740b7806d10e6 0xcf41c9809900d6 0xdfc36584c3067e)))) (q (q (q (w 0x145424b87090a2e 0x1c6c26684cf001a 0xbbc0cb406b8306 0x17720c1c3050dca) (w 0x60c195433d8eb2 0xdfc28a84970652 0xe4432980690e12 0x3426684cf0a2e)) (q (w 0x60e01b815c801b 0x36269800d00d5 0x1ae060828f10b9 0x267219fc5b70c11) (w 0x8d412444c38182 0x133e3408853099b 0x1662269c85510a5 0x21e22adc40709de))) (q (q (w 0xf5422145e78052 0x2602340c41d0ca7 0x16cc313469d89b2 0xcac1a6843e8d67) (w 0x21ac21f46cb8706 0x16ba178c38305e2 0x160a372c5dd02da 0x1612379c56507c2)) (q (w 0x1ee237fc567051a 0x1c2606e80430082 0x1c5e0bb85d90ba1 0x145a38dc16704d5) (w 0x147424048558722 0x7cc0fd848090b3 0x50c22786ce90bb 0xf961f285288d9f))))) (q (q (q (q (w 0x24da435c36711c1 0x17c415c48798846 0x229e2b385849137 0x5360c5814d0319) (w 0x17b614981b50bd9 0x15d246ac2a905ad 0x1eba2bac897054a 0x225e2a38503058e)) (q (w 0x14a243bc02110ed 0x63a265c4cb0992 0x4f43944905839e 0x172394c1430466) (w 0x9e42ce49358116 0x114c4be499b8ad6 0x25a4bec4ad09f2 0xe241c8838d002e))) (q (q (w 0x25e00684470246 0x1772266c28d0999 0x8dc12f826103fa 0x25ce019897284bf) (w 0x712058c0df0161 0x7162a3845309f2 0x173a4d7c16f0909 0x14cc23645cf8bf6)) (q (w 0x26de256846c8bf7 0x26da06fc0df104d 0x3415e482788a6 0x71e00681c6857b) (w 0x1e2239bc00d0e6d 0x343c94789801a 0xa76006829c8f27 0x1fda3f5c00d0fd5)))) (q (q (q (w 0x343fc47f7801a 0x206600688188ff3 0x4214dc00d0535 0x340ee4011801a) (w 0x88e006822283bb 0x6a00bc00d002d 0x3445a401b801a 0x205e0068816916b)) (q (w 0x22f22c6c00d0b19 0x343f048bd801a 0x242e006890a8fc3 0x79248ec00d1239) (w 0x3410941e5801a 0x19fe006867e8427 0x1a12455c00d1155 0x343cd4685801a))) (q (q (w 0x1a2c0e28676801b 0x211a3cdc1350ce6 0x4431f48478ace 0x20fe2d9883e936f) (w 0x1612207c97b081d 0x5c31d49bf8a42 0x14624e1c0110036 0x12d44c149c589da)) (q (w 0x266611989989307 0x169441b85010fd5 0x26da4e3c2c30456 0x25d24dbc01b002e) (w 0xb424bac4bb02a2 0x18824e4c7370426 0x24c24e6c0110036 0x273e14d8931858e))))))))) (q (q (q (q (q (q (q (q (w 0x262a4e8c5210491 0x27442c3498b88ba 0x274e18383be93a3 0x274a4eac4ed0b49) (w 0x273c39d49d381c2 0x275e15e82d8939f 0x71a4ecc08d0141 0x43c03e89db8202)) (q (w 0xb5a4eec29d0226 0x24c02e49df8456 0x1594294405d82f2 0x273600b89cc82f3) (w 0x37c4f0c1f302ed 0x4044e449e391ae 0x87c39b49c9821e 0xa64109881893cb))) (q (q (w 0x7ec27a49e7854e 0x27ae0f0816493d3 0x111a4f6c1d50491 0x8ac3c449ef8712) (w 0x12ec26f85fa93e3 0xd2419145fb9212 0x27d63f082d693e7 0x12424fbc2330995)) (q (w 0x75c41f40b5816a 0x1ea24fdc1fb13f3 0x1d444e444b7896e 0x13f424647518542) (w 0x27f621086688f53 0x19524ffc42113dd 0x1bc41d4a01824a 0x137c25d846e9077)))) (q (q (q (w 0x28161fe87229407 0x200a503c22d0cb1 0x88441d480381ba 0x6840cf80a68443) (w 0xa942808792833f 0x343d4483b8fd6 0x1840794a09838e 0x283627680789417)) (q (w 0x9a2296c52d08e1 0xa2c3ed4a0f82ce 0x21060f988409423 0x1acc26d4a1384d2) (w 0x2856081810c8d67 0x210225ec4bd0ab1 0x174c4d94a17851e 0x4cc09a81a49367))) (q (q (w 0x286e0ba89809433 0x52a506c2ff1419 0x139c0e345a18b42 0x17b60e885ec943b) (w 0xe1c1944a1f84f2 0x54c14e88b49443 0x280e0998a0282a7 0x279c3c489e505a9)) (q (w 0x1ca60a0872893cb 0x111a4f3c20103b9 0x1182511c37306d6 0x205a512c44f0286) (w 0xbc46d450b8a16 0x205e092895a805f 0xb5a3cac1250f29 0x4c4320495b8e6e))))) (q (q (q (q (w 0x19843c44131849e 0x28a604981c6944f 0x19ca02bc0570921 0x4e432e84a70f4a) (w 0x267a515c4970266 0x129c34645038a06 0xaf4281499f8d5a 0x58a15ec29d054e)) (q (w 0x1cdc4fa4503806e 0x28be272851a945b 0x13f427d8343038d 0x14cc2b785710c1a) (w 0x20d2306c4e509ce 0x1f92518c4f909f6 0x41c1f9421d843a 0x1f9624e8a24820f))) (q (q (w 0x14e02981d908dd 0x28320ecc56f0b21 0x12b448b4a0d82ce 0x270e21389c2922f) (w 0x702512c13d0491 0x127415841c187aa 0x280e09c8a028563 0x2c2165c4a10595)) (q (w 0x12cc30640b18472 0x183613687508473 0x15d23a8c1730f3d 0x144f145758586) (w 0x1e7e15a888e800b 0x22e20a9c4b502a5 0xe64058488f8936 0x20ee154883a8163)))) (q (q (q (w 0xb1c162c2c50b19 0x28722c6c56d0ce6 0xa742c785930ae2 0x278e20b89fc9173) (w 0x15b444b82c51341 0x225e0a0824c858b 0x1aba4fec9e3088d 0x129434b4a1d9286)) (q (w 0x12ac3514a338956 0x28de20b8444946b 0x28e638284990e1d 0x19fa51dc49f0df5) (w 0x1aba501ca0309be 0x20b40e34a3d893e 0x126433b429b8536 0x129451d482d8ce6))) (q (q (w 0x1a2c27c88089477 0x163a404c1350272 0x50c0984a3f8a66 0x2576064895c8263) (w 0x77215ec2bd0e75 0x77615482d70432 0x44a39dc21b05ad 0x48a520c07b019a)) (q (w 0x279c16d4a43811e 0x8040e349e785aa 0x8e611c858e8403 0x12da522c0710141) (w 0x55c3dd44b784e6 0xbcc3ab4a4788a6 0xbf23abc1490eb6 0x170407e4a4986a6)))))) (q (q (q (q (q (w 0x26ec06d40fd87da 0x1c6c06e872d09da 0x170625a83ed81ba 0x2c42e880fd0779) (w 0x9e44bf81770732 0x1d9c0f9806100ca 0x8cc4da82691176 0x77207ec0dd03fe)) (q (w 0xe644bf41dd8cc2 0x170415981dc8e37 0x3f445d80690c8a 0x1ae20eec477030a) (w 0x11dc07e81dd123e 0x28343a141dd830a 0x26ee3b989770b83 0x3f2506c0c90c7d))) (q (q (w 0x3741198749030e 0x61c400868c830f 0x61e23b81dd1176 0x1c6a0eec0c90f81) (w 0x26444bb83bd056e 0x26ea38dc0dd03fe 0x1f823e0c40501ba 0x12cc3e049bb8532)) (q (w 0x293602483c09497 0x22f400a82130cf1 0x12441da84fb062a 0x14d42b8856f091a) (w 0x84e25a852b0a66 0x14d42b788bd0769 0x5c00d82e6949f 0xbee17d82f70686)))) (q (q (q (w 0x6c528c2eb0769 0xd0c00b8011117a 0x294e1ee83b0917b 0x1d0c35383671115) (w 0xd1c19346a78782 0xef40fd82c0868f 0x1dea353c6a70e86 0x5b42de488b8742)) (q (w 0xed4177832494ab 0xff4529844706fe 0x10402483950782 0xee40c2897f1332) (w 0x8cc06e826903fe 0x279a52bc9b5056e 0x8644ee4a598552 0xaa416a49dd85a2))) (q (q (w 0x295c13a89b50566 0x30406180bf08ee 0x293438d4a57830e 0x84a38dc0dd12ee) (w 0x22e4501858f02f6 0x1f0435582138552 0x198405f83b9096a 0x277615489dc9407)) (q (w 0xa9c14c87e11031 0x293613a8a589033 0x61c52b86611406 0xbf400587b09407) (w 0x137c28c896506d6 0x85e10b87a909ca 0x85a3d8c34305d1 0x150c33f815302f6))))) (q (q (q (q (w 0x54e45c84fd0966 0x22d428c836b149d 0x19ec154821b0b1e 0x22e427e8153091e) (w 0xf6c25985430cde 0x8e449f41539286 0x1f040a942178552 0x61c50180bf0966)) (q (w 0x8e61ed894282a7 0xee434582131499 0x84e0a98187017e 0x1cf427284151179) (w 0x151c39a859f1122 0x61c05f82130ada 0x19bc15e86f88427 0x294a109c1530426))) (q (q (w 0x10bc1dc8999072a 0x9d44ee86588cff 0x19fc4bf81850f2a 0x26d413482b303e6) (w 0x11dc34580dd0466 0x3040618153017e 0x61e0ff8213030e 0x85c0c389cb1341)) (q (w 0x268447481e4830f 0x84e2a3856d0cc2 0x54e0c381530d72 0x10240c3c3970779) (w 0x35e1cc80d68cff 0xe6615b81690ef9 0x20ca39ec08b0145 0x2fc364483381c2)))) (q (q (q (w 0xeda364c1310cca 0x139c5164891817e 0x139e2c785930ae2 0x20aa2b8c2fd075d) (w 0x8cc49548b58466 0x24ae1b9831491d3 0x5409a8139092a 0x268615484e69333)) (q (w 0x27760a184a9031d 0x1ae2501c0dd0f29 0x1952516c91f055e 0x9cc25e4a4d80d2) (w 0xed405b8240897b 0xb1c0f242418a7e 0x1f9433b42c78ada 0x139c26a865d0ce6))) (q (q (w 0x293e10b82a9127e 0x293a529c1ed10a5 0x1fd44154a4f891e 0xbea3fac2330fca) (w 0x17ee48485fb0ade 0x13541da82ef0c91 0xa2c2c785930a6a 0x14944d4858a8c93)) (q (w 0x50c364882b0a6a 0x4c4324c0bf0c92 0x223c3bf88728263 0x1a3426086af0d22) (w 0x1b2635a899f0d5a 0x19744f3865d1031 0x28ac09886728eff 0x1a0c40c413194b2))))))) (q (q (q (q (q (q (w 0x1dfc098868313ce 0x11cc0c183b48263 0x105620a859e8307 0x26823bfc34309cd) (w 0xb0c27f466f8cde 0x26d415988d49033 0xa8c1368254933f 0x15c212ac133026e)) (q (w 0xc143e245718072 0xacc4ea47c582de 0x26a606e80db0fbe 0x24ba4eac52f0769) (w 0x1f8c3a6848f0a66 0x1f8e25c84df1212 0x163c27285350ae1 0x145a2b8c2a90b26))) (q (q (w 0xd0c17549098a0a 0x279e1fe83c0925f 0x26a214dc2ad0535 0x1b3a156c0dd13ce) (w 0xad42f046cf82de 0x279e15786aa9353 0xb1c17789d50f5d 0x2fc39a84d508be)) (q (w 0x163c32e828b0ece 0x113c3fa888f09da 0xb1e23b86890ada 0x144422fc2b30e89) (w 0xc140b78199135e 0x11dc34482c70d2e 0x10b42138880858f 0x1a6414f882a8b1f)))) (q (q (q (w 0x13e44cc82bc853f 0x15b414f85470b3e 0x1bec2c7859e853f 0x15b41dc8233053e) (w 0x1a3214fc2c711ca 0xb1e3ba82bd855e 0x1abc4e7842d1385 0x84a216c8e50cee)) (q (w 0x167c27c8999058a 0xee4163842d0a8e 0x109c4e742138ada 0x1ab42c684ff1102) (w 0xa7c47282130ce6 0x1c8c13182c08427 0x1a8c3e885110e4e 0x215c367429f8772))) (q (q (w 0xa7c34a42c58286 0x139a14fc499058a 0x1a6433b882b0516 0xa7c12181530466) (w 0x22cc326429f8426 0xb0415982a9120e 0x1bea162c4050e46 0x1bb438282c502a6)) (q (w 0x84e1218213053e 0x16c415781530d5d 0x84c5168405057a 0xa7c10989e6853f) (w 0xa7e26f893e8427 0x3741de42138426 0x18c3df42bd872e 0xb164f4859880c7))))) (q (q (q (q (w 0x1462160c51f0582 0x223c38342c79462 0x7dc480442d898e 0x10b444787dd0bbe) (w 0xc8c01282f4885b 0xc1415640258652 0x30c06085b689cf 0x163e067860c8b1b)) (q (w 0x1c3a367c68b0d72 0x4c43644723893e 0x153413a88b90436 0x14641c4877e8263) (w 0x15bc33c82d70412 0xa6c15187530436 0x19da098c2130262 0x4c432e86730eea))) (q (q (w 0xbea098c54d0982 0x164c153818313fe 0x162c29a856f0a66 0xa8c109813109be) (w 0x4c609884df0b26 0x267a0c1c3a10f45 0x1a4415642138456 0x268412a8660855b)) (q (w 0x4c6098821304ab 0x84e496896f0bf5 0x36c3ef85970781 0x8a416840db81ba) (w 0xabc0a981308b17 0x70c0df829a8263 0x17ee25286728387 0x19ce0988a4f0d3d)))) (q (q (q (w 0x4c43e28a4f0e15 0x1f1434646738ce6 0xabc33986af0cf3 0x54a339c2af02a6) (w 0xad42ce46c98486 0xf541e447358ad6 0x12842404745873e 0x206a3bfc4c9098e)) (q (w 0x5a437247a389f6 0x89e11381c68dcb 0x30c372875904d1 0x122a3d7c2330182) (w 0xa223d9c48d0f66 0xca23fac52b0a62 0x14fa40dc0f511a2 0x228a415c1370272))) (q (q (w 0x4c43364881854e 0x1e2c0f6818e9147 0x82a468c14300da 0x17c079437586ea) (w 0x68e09a81330346 0x1a4c37384a70dbd 0xdac00b8316894f 0x24061c689b691cb)) (q (w 0x24b607a802101e1 0x150c22984af0915 0x25f402d81c492df 0x270e1478a24933f) (w 0x1eea29ec53d0761 0x120a403c15b100e 0x114407a80410086 0x248e067892288a3)))))) (q (q (q (q (q (w 0x273e17482eb0791 0x207a4eac4af08e1 0x4c435449e789da 0x11c449e846c93d3) (w 0x12fc50c493d8972 0x28661158a1893ff 0x20aa512c4df122d 0x5405a482b873e)) (q (w 0xeea05ac139026a 0x27ca515c39707c2 0x15b441549f3869a 0x1cfe39f840c9057) (w 0x28b609c813308dd 0x23d2527c2630e4d 0x152441548f591fe 0x4e409988109057))) (q (q (w 0x23fe1b2874e9023 0x295e0ba83090909 0xc5a478c3fd11e1 0x4cc3ec436b86d6) (w 0xc041e041398272 0x296e1fa88d88fb3 0x15fe290857f0495 0x30c4c0c0c11301)) (q (w 0x26ac4e1816d051a 0x199c468878b0eee 0x8cc03681430cfa 0xf241b584488ccf) (w 0x19f651183148893 0x112620d85490891 0x251a511c08d0fd5 0x147c1df49478826)))) (q (q (q (w 0x3d42f380f6877f 0x29761c8844a8bcf 0x12b4229852d0921 0x297e06085ac8a5b) (w 0x29863a587c51325 0x1600289b301ad 0x17c0348a070351 0x1bac03689569367)) (q (w 0x1fa438f495787ae 0x1f143754a0784a2 0xece1d9839f14c7 0xecc0b08a610ab9) (w 0x77c12882530d46 0x5841eb8a6282c3 0x1c7c503870f0d46 0x9463e2870e82c3))) (q (q (w 0x10fa1d9c9570d45 0x1fe22aec38307ee 0xecc092865904de 0xece1ed86f90d16) (w 0x24824abc30d0f45 0x250c1284a079462 0x33c29e82569287 0x1b3c0b083b304de)) (q (w 0x1a8a0b0c71f0d72 0x12e428143b39286 0x1bac1cf85570762 0x1a8c1218a610766) (w 0x246412843b38e3e 0xeb40b1815d03c6 0xf5c3758243006e 0xdc405045038d46))))) (q (q (q (q (w 0x281c12843718152 0x1bac35183b50742 0x784089425187ae 0x786128898903be) (w 0x2594128c4b90f01 0x44a0f0c1e105ee 0x7842d3815f03be 0x1c7c1d985030486)) (q (w 0x153c33a83b083c3 0xece119852f0276 0x1ddc345828b1391 0x26ca281c1510276) (w 0x1c143ee80f502ce 0xecc12680bf0a06 0x37411989930276 0x14bc1d843b38e96))) (q (q (w 0x8cc1d985530cea 0x9cc2ac43b38276 0x24721d9c3b3097e 0x1a2c092865904e6) (w 0x14bc13987e68a07 0x105c41a8353075e 0xf6c222844b06da 0x1cda225c5030df2)) (q (w 0x1fe411482d903be 0x140e13989f083bf 0x1c7c0f0844b0765 0x38c072863283c3) (w 0x5860f081608767 0x12ac22989b10d45 0x18ca0f0c4970e46 0x12ac0f086a302ae)))) (q (q (q (w 0x112e064863283c3 0x4ec05f87490d71 0xe2c289452f819e 0x14bc3aa453d8cb2) (w 0x154e03687788a9f 0xe0c1ef80ab1339 0x18cc03080650702 0xc4c19383230d0a)) (q (w 0x152c1e982ff061a 0xec17786d90e32 0x1ddc075806a8157 0x55435c82330e92) (w 0x1c6403680650d46 0x1ae387813b0db2 0x18a430184db14b5 0x304061828f0b5e))) (q (q (w 0x1a8a2abc7490eee 0x155c35c81550ef2 0xc9c1c083830612 0x1c64390806b0656) (w 0xbbc22b813b0db2 0x1be417b80ab0e1e 0x1ae1cf854f07aa 0xc9c17f85d507a5)) (q (w 0x1ac1cf846b05de 0x8541ba83d28157 0x22ac29582fb0122 0x1644159816703b2) (w 0x3ac145873304d2 0x1a2c11987490eee 0x5540a886b9073e 0x1ac055806d0d46)))))))) (q (q (q (q (q (q (q (w 0x21f432c846b0276 0x153c1ea86f905de 0x2461bf851a80d7 0x83411687910d45) (w 0x7661bc853c8157 0x11ac0ec84250d09 0x1ac37c82ef10fa 0x1ae2a782f707aa)) (q (w 0x34518823f0ed5 0x7662a5880b0916 0xea408285370179 0xf0c1868685042b) (w 0x12ac351815103b2 0xbdc035872303c2 0x584297839f08ce 0x11407a406b8a9e))) (q (q (w 0x14bc43841d980c2 0x11a4438406b80d6 0x206a035c52f00d6 0x23a435141e180da) (w 0xecc0ad81570d72 0x283a1bac06b01a6 0x12c435c84910466 0xf141e380d302aa)) (q (w 0x1c3c229854f00d6 0x15c46d437986ea 0x1c3c1bc8453095a 0x1ac1e383c506ea) (w 0x22840b140578a9e 0x21c2035c0570d46 0xde035803b006e 0x1ae3878a39115d)))) (q (q (q (w 0xc9c02f80ab0151 0x2ae43e865905fe 0x2a40ce81930921 0x1c3c2a580ab045a) (w 0x21f4226844f0cb2 0x1be4177813b08c6 0x1af417e835906a6 0xec382875507aa)) (q (w 0x1ae03587048157 0x152c1e783130895 0xbbc1cf813b00d6 0xdc05583ad0076) (w 0xec1d9816100ae 0x2ae1fa84dc8077 0xc7418d88dd1035 0x64e3e6874882c7))) (q (q (w 0x6764af83e30875 0x120a055c0ab0875 0xc8418d80f504c2 0x197c1f5843f0a52) (w 0x16dc301819d0156 0x2ae47c85af0012 0x35407880c10d9d 0x1ac17882f30156)) (q (w 0x11dc227866b08a2 0xee409d86d90e32 0x1c142a783d50df2 0x58402b80370d7a) (w 0x6740bc406b8c56 0x5e603087ac8157 0xce054803313d5 0x1b3c3bb828b13bd))))) (q (q (q (q (w 0x67601b813b0566 0x13cc26e825f0155 0xe1c30180890422 0x18a42f485bb0702) (w 0x186435c40898c62 0x19643a483d30cb6 0x1a4075887107fa 0x58c0448329087a)) (q (w 0x1c64345846108c6 0x6141cf83b90276 0x1d6406983d50df2 0x1ac387854b0012) (w 0x5e40ce88290b6a 0xdc01d86bd0a9e 0x1b640b080570e0a 0x1d2413686b88113))) (q (q (w 0x2ae02f80eb0352 0x77c0cd826d0065 0xca41bf83870cb2 0x8ac24882ff0156) (w 0x11341328167096a 0x4ec34580890a4a 0x1c3c2a583d50df2 0x67441485b500d6)) (q (w 0xdc35e854f02f2 0xce36c816100ae 0xcb4197841112f1 0x1b643ac861b0066) (w 0x153c1ea86f90772 0x1943df86ce8067 0x21c2019c0370066 0x226078806b817e)))) (q (q (q (w 0x21c2019c03b0066 0x1ae4136858b04a6 0x1a407586590e92 0x72409d80890e6e) (w 0xa2c40940898d16 0x1b3c306877702ca 0x2ae0e4813b0d16 0xcc04480f7017e)) (q (w 0xce02b80370076 0x99c13480ab1081 0x8cc3bb80bf01d2 0x1c6401986cf0e92) (w 0xce02b80370276 0x53c34587371359 0x285c3bb40378542 0x37438c89b504d2))) (q (q (w 0xee09887210466 0xea02bc7a10a31 0x1bac01b86b90276 0x1b9201bc1610066) (w 0x304061803b851a 0x9a43a487771386 0x1b6438c86b90466 0x37409887210276)) (q (w 0xa8442140898d46 0x53e1d083b08157 0xbbc23580911149 0xf741db4091895a) (w 0xe4416341638a9a 0x12b432c81631226 0x44a0b1c82709c2 0x58c04c80850542)))))) (q (q (q (q (q (w 0x56c048882709c2 0x83405f80ab02b2 0x1f143c888010e1e 0x28d404486a30276) (w 0x58401980370dd6 0xde25587908067 0x25c2044ca1304cd 0x114c4ea40918826)) (q (w 0x58621282fa8157 0x58e136822b0349 0x5960e681cb049d 0x114c4c9819512dd) (w 0x138425d851a832b 0x240c3fe83c08337 0xbdc1db419d81ba 0x77e25c87848353))) (q (q (w 0xcaa108c38f11cd 0xe3c517425380d2 0xe4479893e84bf 0xb1e1eb839f075e) (w 0xbce22784a30905 0x111218dc3891201 0xc861ec831d883a 0x1aa435784bf0cf1)) (q (w 0xf6c2af432d8642 0x1aa433c832d04e6 0xc9a190c6af0642 0x142c3c4432d8612) (w 0x156435a85410cc2 0xb5a197c6b50a82 0x20ec41b43758fd6 0x187448584b308a6)))) (q (q (q (w 0x1f1435743798cc2 0x9cc34683790753 0xcbe35a86a9065e 0x15041bcc42b0ae9) (w 0xcbe35a832f0cc2 0x9cc34687c51439 0xbcc35643b38d6a 0x10941e782fb05fe)) (q (w 0xe7c0b7842901ca 0xc4c07283ce85e7 0x18fc4a482f30d5e 0x23241d780390192) (w 0xecc3548545073e 0xbce35a82730d1a 0x1ab436b87750d51 0xbcc35a855f0972))) (q (q (w 0xecc3f986ae8767 0x1a321d9c2f30d6a 0x1ad417983b312c6 0x8ac1398a2685e7) (w 0x1fa41d443b38d6a 0xf5c35483b30d1a 0x1e4a1d4c6b505e6 0xede3f582a509fa)) (q (w 0x15543e287c10d5d 0x1ae41eb86a90752 0x1a3435a82f3065e 0x40c09042f38766) (w 0xea608189b6865f 0x1faa1d9c38f136d 0x1e243fb83c38436 0x123402d8786878b))))) (q (q (q (q (w 0x8e4190405b8916 0x8e635a82f30d56 0x1ae42a4866106f1 0xf341f7853e85e7) (w 0xe7c1d880b3016e 0x255a05bc4530a96 0x138441343218a96 0xc844db83cf85f6)) (q (w 0x26c4523863f016e 0x28f425584530d1a 0x85205bc6c1092e 0xe7c1d682fb084a) (w 0x85406483b4842b 0x18fc0718321073e 0x1a3424b89b1148e 0x1b0451e84530956))) (q (q (w 0x38c31f40b7816e 0x19403085ae842b 0xb44511812087b3 0x25f44cf831487d7) (w 0xf5c1cf83c887df 0x217c47d43c98a8a 0x109421489b68823 0xc8625683208897)) (q (w 0xc8a162c2c50b39 0x101c1c0859906ce 0x101c1c0843888a3 0x160c4fd88e088c7) (w 0x158c392876904f2 0xfa405785fe88cf 0xb8618982e0815f 0x1bc10682cb0d19)))) (q (q (q (w 0x22c39e80a500be 0xebc322835906a6 0xf2c1fe844b120e 0x21521f4c39f01ca) (w 0x23741e64469845e 0x8e62a68238879b 0xba2235c0cd1419 0xf244a482e50166)) (q (w 0x85607282148793 0x1192084c1091045 0x21742cd448383a2 0xfa4028873c89bb) (w 0xe7c23582e10d5e 0x19143aa82390d6a 0xbbc1a9835910fa 0x2dc1cf86ab075e))) (q (q (w 0xb864a882390d6a 0x1d5417080e508d5 0xfa63bd89b685c3 0x3941e586c3061e) (w 0x1d541cf846b0896 0x1d6430142e185c2 0x1744ed811c89e7 0x176072808b0442)) (q (w 0x1fac04682bf0245 0xb8433088710eba 0x454050450b88d6 0x85403d810d0452) (w 0x198402e846b0a16 0x17c43e864500bb 0x1a3419182ff0656 0x2dc1ea86ab114a))))))) (q (q (q (q (q (q (w 0x142e17083d70d6a 0xea408e452f8afa 0x174072808b061e 0x1a4322852f08d6) (w 0x291431f405d80be 0x3fc39b822100fa 0x26dc047811d0246 0xf4c114852b0ef6)) (q (w 0x49406982ff0c8a 0x17407b80f30652 0x1ad405b839f0cc2 0xb841ea86ab07ae) (w 0xacc46285dc80bb 0x72c3a881230eb2 0x154c165808f0056 0x1dec35789b702de))) (q (q (w 0x34c1e9852b0a96 0x205c07982ff0c8a 0x174346806d10e6 0xe7c35886a50a16) (w 0x1ad405b83d50d56 0x224a02ec2e107ae 0x4043f0873700fa 0x23c1e3811d0246)) (q (w 0x1ec02f80a28443 0x28e069821501e6 0x22dc113c8e7044d 0x404187863f00f6) (w 0x28c08e83d301fe 0xe7c330808f0442 0x28c08e450b85c2 0x71c03e8a148147)))) (q (q (q (w 0x28c045808d08d6 0x26dc081877b0aee 0xdfc1cf86610a16 0x1aac02e83870c8a) (w 0x26da02ec2e107aa 0x8a403d8a1506e2 0x17410a8071017e 0x142e092872a8147)) (q (w 0x14be135882914a9 0x48408082231125 0x26dc047852f0566 0x28c346807b142a) (w 0x85400f850b0c8a 0x2fc33086a501a6 0xb841ea86ab00ba 0x47c04783a88147))) (q (q (w 0xa9408941218246 0x1984090873700fa 0x2fc051850b0c8a 0x17417083d50d56) (w 0xca402385e6842b 0x230a1d4c38710fa 0x16fc09083810566 0x402380c50652)) (q (w 0x2b407586b10d4a 0x14ac11083e88003 0x179c19382ff07a6 0x1b2c1d486450002) (w 0x28c10a80eb01d2 0xe7c33086a500ba 0x1ad41ea86ab016e 0x292000c2e107ae))))) (q (q (q (q (w 0x88c0468047871e 0x43408981010fd6 0x29202ec07f0cc2 0x474080838f044e) (w 0x1fc33080e50116 0x28c235805c8147 0x15f443e40018002 0x49403480f7017e)) (q (w 0x1aac05b80010c8a 0xb841eb86b507aa 0x44c47387ea8003 0x176330846b00fe) (w 0x17602e808b0149 0x172051c22f00fe 0x17603f838f045e 0x86411187eb0f39))) (q (q (w 0x191402e844a816f 0x1aac00083fd120e 0xde2000c2e107aa 0x4179405d8a92) (w 0x7941048770818b 0x232208ec56d0b46 0xe7c1eb80390792 0x7960618a5e8243)) (q (w 0x76e14181db0401 0x1efc06180230e91 0x8063d380f28047 0x110210ac4770859) (w 0x1b449d42198a0e 0x161c13c89f88443 0xef40f9851f0b06 0x89e06e89911206)))) (q (q (q (w 0x17cc15c827f0161 0x278421f85d301de 0x37c0f98815063e 0x2c606b840511ae) (w 0x274a06bc4af0329 0x127c3cd40df8a4e 0x99c4f08268832b 0x121c1a5834e84f3)) (q (w 0x7ec470427f93e6 0x291a170c7250507 0x11dc06b431f8962 0x42611f810881af) (w 0x1e8a068c0d1100d 0xe944a3423f895a 0x5162638144869f 0x154a1d4c4a1135d))) (q (q (w 0x112418c43c98946 0xfa624f870c8633 0x55414a800d02c5 0x1052006c453122a) (w 0x242c43242958ae6 0x1e640ea8776882b 0xac437741d5851e 0xf842c3442d8dda)) (q (w 0x216c0c444498aca 0x9ee13d888c8313 0x94400b8311047d 0x44211fc54308a6) (w 0xafc39b87eb00fa 0x112e25c894e84a3 0x23821b2c36510d5 0x84a1b0c36306c2)))))) (q (q (q (q (q (w 0x8ac51d849709be 0x4c435042138d12 0x7cc0fd848488d7 0x14be25f894e8a4f) (w 0x195a29ec7c50e19 0x11f43a1453f824a 0x15cc21385a28a9f 0x1e402a820a8aa7)) (q (w 0x1cda02ac4ad02fe 0x1264433420b82b2 0x79c1ad84ea8933 0x10141fa846683cf) (w 0x119e20282e086b7 0x13ae22787ef09b9 0x177c1ec83470651 0xd1e27b862f0c62))) (q (q (w 0x13b427c888f0d5d 0x155e23b869089ef 0xb122b6ca05088d 0x1f1a2b9c6010c6e) (w 0xe44221457d80fa 0x1da44cd81448887 0x22c421c458b88c6 0x13b41d4459187ee)) (q (w 0xfbc2d286af0d22 0x1ad41fe88190586 0x1a421d4c6a90472 0xfba2ccc2ff12fa) (w 0x20bc35785a39032 0xea42cc83bb0a46 0x31435486b90d1a 0x1edc40043a98d5a)))) (q (q (q (w 0xb0c4dc853507ba 0x8e434680c50d52 0xea427b87750d5e 0x1ae434680c50d52) (w 0xeee1b2876e8753 0x119c20287730b62 0x164435286b1103e 0x158c00086a9080a)) (q (w 0x1ac400086a906b6 0xd6e35583a90d1a 0x1ae42a4842b0239 0x1ad433089e90002) (w 0x12ac1ad411d8472 0x1ad4346811d0d6e 0xe2c1d9411d8472 0xea6527851086b7))) (q (q (w 0x47435784b50f81 0x27a435b87250752 0x1aac00086a9080a 0x28f21d4c2390d6a) (w 0x1aa41d484970f82 0x8e435a86ab0002 0x100c06e87d88753 0x2c440243b38d56)) (q (w 0x3d4384892d0b6e 0x1a94358887f01ba 0x24941d9811d030a 0xee44f486b70d56) (w 0x89a058c2390d6a 0x1aac35880b1086a 0x1ad41dc89e90d6e 0xff44e340b18472))))) (q (q (q (q (w 0x47433080b10872 0x2c635583a90d72 0x20641ad80a3136d 0x60c35581250c8a) (w 0x2012051c3a90d72 0x1c242de80050aae 0x28c07a80f1125a 0x1ac406e80b107ee)) (q (w 0x1adc08e81850d4a 0x8e435a83b913d2 0x31435440058d56 0x12d44324005800a) (w 0x28f415640a38456 0x2c635782390d6a 0x141c4841f088d 0x13a413a89d6818b))) (q (q (w 0xc6c4db85170146 0x2c4485829509f2 0x8e406280050cc2 0x28e35c82f30d52) (w 0x1420e84470009 0xd141cb83ba8163 0xf04470872705c2 0x111c1fe872f077a)) (q (w 0x1aa44f480dd0d6e 0x1435286b10162 0x2c611c86b50146 0xe8435487cd1175) (w 0x1a419582ef0002 0xdfc1c8831b0c8a 0x605180050162 0x1cbc051c38d0335)))) (q (q (q (w 0x1b04255868d0456 0x411c86b5000a 0x22ec05f8a148163 0xc6c322808500d2) (w 0xc7c4ba84470722 0x28f422980b10d52 0x12ac346822b0146 0x8e435a80010d82)) (q (w 0x25d450440c5800a 0x1dea08ec4530aee 0x26dc08e83a50162 0x1411580a30642) (w 0x12ac34680c50a96 0x8e435a8a3d0d82 0x63308001092e 0x240a002c0d91415))) (q (q (w 0x1fc2051c0dd129a 0x1d3436d40b186ee 0x4760b48188818b 0x25f44cf892b10d9) (w 0x114c25687b28313 0xb2a0cdc54709f2 0x89e106822f0f56 0x26aa11cc2d31265)) (q (w 0xa7c36f84a70c92 0xa56119854d0d26 0x8ac16b82bf1171 0xa5633682a9052a) (w 0x14641b984950981 0x2274104838913de 0x15bc10d878f13ea 0xa6c0e184e50a56)))))))))) (q (q (q (q (q (w 0x164c3a9874d147e 0x70e0fc82a30cda 0x1e5a0fcc2a30001 0x19b43f54209869a) (w 0x4c4343858e8537 0x32e0658884855b 0x33c12e820b1141 0x82e35086870542)) (q (w 0x8ec34387e105a1 0x82c15080cf04ae 0x114c25689148417 0xbce27e87fa84af) (w 0x15ac11b82b50501 0x37e06f88328637 0x2de3f580b713b1 0x42e085890d0fd5))) (q (q (w 0x214a18fc2bf0fd5 0x270c267434580ce 0xd121a6c795031e 0x13140e7839910c2) (w 0x1f9426888b50316 0x73e0b78143093a 0x1cdc15f84e30ce1 0xb3c1db4345859a)) (q (w 0x14e284805286b7 0x15d21b9c7850d25 0x3ac0c5437787fa 0x35406c87290e92) (w 0x5bc3be88e9056a 0x5cc3a881fc8753 0x7d615b81f509e2 0x21220fec0230eb1)))) (q (q (q (w 0x7cc2f643b3851a 0x9ee134826704f6 0x1ccc13481f31435 0x1fac3ff43b78466) (w 0x82a10dc21b0fc2 0x1da2105c6e9055a 0x1b82156c7251422 0x150c25e43bb8262)) (q (w 0x107e06184c28807 0x1b421e88f10651 0x125645080008873 0x187427c85331371) (w 0x13ec1868078893b 0x61e1ff8186861b 0x6dc27e89210f25 0x4741a641b78966))) (q (q (w 0x12a40a1811d8466 0x6721a6c0dd00da 0x15dc14383f307fa 0x12cc2a181b7038e) (w 0xbdc2718a3100a6 0x1c1422980d708de 0x1be41d586a3069a 0x261c3ea84b70e42)) (q (w 0x12cc4b5800102a6 0xcc38c868b0a86 0x35c46586ea81af 0x19cc08e872081af) (w 0x1be403680dd0286 0x1e144c380010dd6 0x1a8c25484b312d6 0x1c1438c8543096e))))) (q (q (q (w 0x2ae01980d70156 0x35e07083070781 0x14e229805300b5 0xee0ff828f0075) (w 0x44497405b8492 0x13ec17d823e81c3 0x54e1b4873e823b 0x3820cec9a30001)) (q (w 0x230439a40e1802e 0x8cc02d8268836f 0x25ec3ac873280b7 0x22d401d878a847f) (w 0x1b424980c10186 0xeb43e9811c8077 0x251427e893d0fd6 0x150c201802f0016))) (q (w 0x114c336819d0486 0x2e4658921095e 0xf14139803b0d25 0x19b410b86e9033a) (w 0x232c00586df0dc6 0x17 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1474612),(2,163847),(3,170161456337575601869779096912309474443270),(4,1805979735667294212),(5,16711999574),(6,1044962122512375977),(8,119860593524869),(9,9187514495383337353363),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(17,3557031941),(18,11953958589105986699334),(25,17047003262),(27,66523675041828),(28,14497235077),(35,923334690366144652),(41,609136625549371931827889381544),(42,71939609694261269792940167),(43,71939646596776407676010630),(45,309517048311104395588531273732),(46,17114521762),(49,29139809861637),(53,14430011413),(59,11275468937),(60,1071984270166769830),(64,103365704056965),(68,4649056921673768730646),(72,9076811514592278274198),(75,8302034752146094014614),(81,69826438160422),(85,139654688727166),(87,262472003489930288054682533909),(88,15436669071),(90,1108013067185864867),(91,851269399746805896),(92,47833453936662),(93,76776087812551869449273499),(98,1139514072167260328),(99,14429888659),(101,1135006621899997308),(104,1044961019980849285),(107,6308945927),(109,572014334193623110),(111,5838807047),(112,981900731069595794),(126,459414994304696340),(131,1126021967331868859),(132,118210050556051),(133,7010614017409712005261),(144,136904097587362),(148,218259904036963),(149,213861857525859),(150,17114202173),(151,216060880781411),(152,16979533911),(156,127558718431395),(162,4095636594410358423596),(165,10773348923201055662084),(166,722988418703555085364703068164),(167,14698610836),(169,274854728797776962301364633666),(174,810742502202318980),(175,1026919682631073957),(176,1031446924644434117),(177,1044934630695026852),(178,29140346839060),(184,2150190453584585897409895756611588),(187,10847144907794660253702),(188,262151),(192,95668787273862),(193,2089179),(195,53332421566486),(196,1148544913942167742),(200,9076838537839242788999),(201,115461874688036),(202,734156016614973540),(203,15101255876),(204,56629010014249),(205,1148544913941840040),(206,16711999540),(207,8597119588787312271502),(209,6789194545579203674132),(212,125908578574484),(218,1806001728584532012),(219,119688342092277902438055995),(221,75566940541927565508903058),(224,15101255813),(225,9335169517714041905238),(226,140203236565158),(227,102266259734690),(231,572013784303312937),(234,69827377405997),(236,2617507847),(237,105016045478050),(238,1540243),(239,16711983319),(240,609133602644441471966393999392),(242,1769950940997263366),(243,138554371768461),(250,572014334193319983),(252,16980090932),(254,1787965339506835479),(255,67),(256,92368640589844),(258,69825901371479),(260,68727664648261),(261,9298122884637088776313),(264,112711687086220),(265,139103656943721),(266,311992023466418580665611681858),(267,16980582631),(268,1076490618170753240),(269,11879596180),(270,114360954527880),(272,66525151658025),(273,102266460979345),(275,7896003667209099067433),(284,16980148372),(287,65965515419316605992471599460181704708),(288,75566940541927566180040884),(296,105014233350289),(297,57179973910545),(298,16979927092),(299,127008962420909),(303,1139538262832316561),(316,10847144909993683369990),(317,4575269945378930466838),(318,53881573187643),(319,572025879132741702),(321,572025878461538351),(322,136904768676024),(324,1126004373065261234),(330,1139528361589784629),(333,117660429172822),(334,139100905914530),(335,2072805),(342,6789194522486909943900),(343,2072757),(344,463926291520200745),(350,6308978775),(352,13503588675189469765710),(354,13503588686185123004494),(355,139104932888791),(357,544992182982221832),(361,16845930644),(366,80273342496835),(367,8120721449),(368,69827377741871),(369,999912929481638023),(370,136904097587350),(371,887298196832829572),(372,896305396087570564),(373,950348591616016516),(374,124804368744580),(376,3837377684776531107872),(377,8523251542751781896337),(378,1459221259950268420),(381,125908712800453),(382,125358017388676),(390,1044962121573064870),(394,117661570228358),(395,126457663250566),(396,77077507516135193789915270),(397,69823015378970),(398,15101264087),(399,12819341474),(400,127008962699471),(406,468430990658830343),(407,122060489080974),(411,15053020595190753755202),(414,32038969451239472898433028),(415,27204004155144888637243396),(416,468429893160902701),(417,119860593524899),(418,76775349870732975021695138),(419,20937592543553154054227870507455594514),(423,9076811514592278274183),(426,130857454641328),(429,76170886965428710171680930),(432,69827377635407),(434,69827377619015),(437,126457864577158),(438,15101264079),(440,932341889620869256),(441,1121523861839069224),(442,104465417224354),(443,140204242649183),(444,140204243083426),(460,69822545518633),(462,1751949738842415122),(467,60480052568105),(468,38387305950939093246844969),(473,68725651234869),(475,2150190453584585937943940529537028),(477,1139537163924217958),(479,67625804152854),(481,12685025442),(482,1507490),(484,6912548900),(485,999917878962077846),(486,609131789255712075312540549152),(487,1040457422635385037),(488,3285287),(492,218257487446025),(498,441403896880578610),(499,32040076413527476763377691),(500,1135033558257049705),(501,67102393580119028158120081),(502,1044962115666501694),(503,1148544913942167758),(509,37480611536681379444654146),(519,2150173131189928839054456693186604),(520,468430992672440327),(522,1148545463832150178),(527,262470492037476332792856092678),(534,69521647351997886754103337),(540,4990007617582793113794749319684128),(545,123709958062225),(548,68725852823612),(549,136904567431383),(552,4686022491057880162372),(554,15436906723),(557,37782953708079925550268453),(559,140195182403647),(561,69825498677327),(563,572025878663061551),(564,130857723240593),(565,756672915240050728),(577,3984965149812410785837),(579,69827377856604),(580,6308945990),(583,1139547610291798184),(585,55528894308372),(586,15301247017),(588,544994935452770372),(590,140204444541118),(603,16711999657),(613,7181320242),(614,68723436593188),(617,38387305703209776183558160),(620,563007134804353069),(621,1639370194458083372),(622,38387896273771601955930159),(627,140194712707159),(629,172883715232398104363020297572664717205548),(633,32039854985043497655132164),(634,1648378493358686254),(639,17114456254),(641,16711491746),(642,1144045712428351662),(645,6509740049),(659,468430990793498671),(662,8523427195233286537380),(663,136904298913961),(670,1135033558256771113),(671,1134986279256858657),(679,38387195225429858958237718),(681,140204243116222),(685,572024229798355023),(686,68725986926624),(692,69826371084375),(694,1013424272280576082),(696,16980410584),(697,2576168109073645555594934409068610),(698,140204243140770),(700,1144052860663316666),(702,114360820310158),(703,563017579627978772),(709,2576175538225038555907869116842028),(710,1842008535035191302),(712,563017030140936269),(719,140204511650014),(720,262473513614020486333089488900),(721,140203236565206),(722,140203706269886),(724,1751936540138848260),(725,5839142982),(726,1769950938648330244),(727,1787965337157812228),(728,56631157776425),(729,1751958533056086060),(730,1823994134176776196),(731,1842008532686258180),(732,468430990793490473),(736,574473998380395573308752715798),(739,3318049),(741,3219749),(742,3252517),(743,2662693),(747,468429890140897321),(748,1769972931565568044),(749,14352044320389790793794),(750,1783483730447679532),(751,14499618272979467206722),(752,1819512527466643500),(753,1842030525603495980),(758,4575269945379467411493),(759,3350845),(763,218257487486985),(765,125355265302633),(767,262470492332655769768214151186),(768,14942340130748496445506),(769,14610298737421724516418),(770,1787978535861379090),(771,1801489334743490578),(772,1837518131762454546),(773,17114300561),(775,3285359),(776,3318111),(777,32040076413534073967444034),(778,139101979844796),(783,80273342496875),(784,756685010740740136),(785,1026900988382969956),(786,1134987379439861884),(793,1143994578694602878),(794,963850593599782998),(797,1035908187637710950),(798,1008886589873487968),(800,3984965149811403989012),(803,123709958062161),(809,123709958054096),(817,16711868585),(818,3837377668281373466665),(819,6014201575164118212649),(820,1117012568181407864),(823,16980377696),(825,16979918935),(829,2072781),(830,123709421052038),(831,69825095983126),(832,15101255888),(836,126455112474729),(846,170158797841034064484128716721079984373764),(851,38387158331941711203450884),(857,32947139744644019507281964),(862,1144039658134380649),(863,12147966100),(866,1135032458745421929),(868,139103723774005),(869,468427692728123400),(870,6936791013411459964949),(873,1116972980930379896),(874,125908510998661),(889,68726725271643),(895,68726724976693),(905,6530615831983322112008),(907,262474118076930293647676858374),(909,4685932413567103205380),(914,69827377741886),(915,56631157776406),(916,2576128482901506729126833940480006),(918,69826370846742),(920,51682885394454),(921,4161183766),(922,8523595835),(923,12819202210),(924,495453140528439366),(925,12752224431),(926,936828446482432135),(928,2147647505),(929,572017632124526614),(930,1108009218291196102),(931,477438192128532521),(932,3557064724),(933,136905774579798),(935,262470492037476332793191841836),(936,57181517258799),(939,468429890140667909),(940,218257487486980),(941,454892702778163205),(943,140204444549304),(944,17114603728),(945,114905944997896),(946,69825498669118),(947,4026966036),(948,69827377725500),(949,9076816018191838306482),(950,563000534983155732),(951,274854729019115366590001463342),(953,69825498636358),(955,4026966052),(958,4161183782),(959,544994385696464934),(961,12752126013),(962,16712007895),(964,12349472930),(966,55528894308390),(968,57177826205732),(969,9298230997419579277484),(972,69827377856572),(973,89618654216292),(975,8523726907),(976,71939646596776409890603142),(978,1139538264443338916),(979,11275468809),(980,9076843046387410395302),(983,982956430162043181591093911573),(984,65894058146399393546289284),(986,3557081110),(987,14497234965),(988,47833453740054),(989,1044961022799282309),(990,2751725590),(992,1044962115666583639),(993,936845491127328910),(994,6912925737),(996,53332622442513),(997,2751725588),(998,14094467093),(999,945863677914292274),(1000,9371909852130196578344),(1001,14698381460),(1003,136904768807137),(1005,103366442483775),(1006,56631627538470),(1007,4058752127208035762198),(1008,12483698850),(1009,139104932896936),(1010,486445391383273513),(1013,12685000866),(1014,792713258540826705),(1015,314470321470415540720478142508),(1018,135802438254779),(1019,12617973922),(1024,5838807060),(1025,6912925778),(1028,127558852305022),(1030,130855843790957),(1031,495453140528439334),(1032,139103590449315),(1034,6912925715),(1036,2089167),(1037,609133602644441471966393925640),(1038,69827377872958),(1039,572025879535558743),(1040,16980336855),(1042,1116994974048518160),(1044,507923),(1045,140204712845475),(1046,1035953269560516713),(1048,1117015317564457080),(1051,17114300592),(1052,792728651904958600),(1053,9408884438062431862946),(1054,16912310332),(1055,3910984495093021786156),(1056,4649056922774018555943),(1058,8389484636),(1059,68726054076475),(1061,1117010915222388856),(1062,69827176046639),(1063,114361021358189),(1064,9999482888),(1065,3910970979345934680080),(1067,58830852235300),(1068,554003234286264358),(1070,468430992672546863),(1071,468430992672219143),(1072,4094124070),(1073,468430992672809039),(1075,486445941273698372),(1076,8523702366),(1078,140203236507838),(1079,2150190453584585937947240675246101),(1080,14430011540),(1082,572024229395554336),(1083,468396903785209861),(1084,17114603665),(1085,108312969494662),(1086,57181114761233),(1088,2072749),(1089,110016861820443818581393452),(1091,53332622827552),(1092,14430011573),(1093,16779034843),(1096,14497120277),(1097,113811265822860),(1098,127008023109777),(1099,238718270792957957),(1100,269902968788186869195566759980),(1101,1765480327390117934),(1102,981902380337037398),(1103,125356943515816),(1105,139102583545977),(1106,57179973910569),(1107,68726724984891),(1108,1108007568553853078),(1110,495453140528414807),(1111,468430992873914404),(1113,12752224401),(1115,936845489248256133),(1116,16979968162),(1118,1026940575633997972),(1119,122408425186410819356295234),(1120,119688342092277903713206338),(1123,16711868612),(1124,16711868564),(1126,140203706294462),(1127,436893149622231072),(1128,468429890140889129),(1129,12617973905),(1130,16980099248),(1132,68726725247067),(1135,2576128491667288936085707345477676),(1136,69827377872990),(1137,112712559526033),(1138,1035947775090065607),(1139,114360954527884),(1140,56628405936150),(1141,792713258406576263),(1142,468427692862636064),(1143,563007134804754509),(1145,130307430326404),(1146,468430992672677956),(1147,468430992605569092),(1148,3837386691975785865248),(1150,2150190453584585924434242635448324),(1151,2150170653798176453410861072367660),(1153,6308945958),(1154,4021858607171692167176),(1155,6510329873),(1156,76775497444674020832575662),(1157,140203236139170),(1159,74357424381469331744276614),(1160,15101313229),(1163,129757876101284),(1165,1108004270018969750),(1167,2089213),(1169,15101255861),(1171,53332421533776),(1172,712771),(1176,17114579119),(1177,2072826),(1178,7305658333200229924999),(1179,15101313169),(1180,8187830325),(1183,2072812),(1184,140202833592495),(1186,136905708314840),(1189,8560050449808729710601),(1192,15101264077),(1193,139104127328388),(1194,68723436593172),(1196,74357129229057803783684231),(1197,103365905580194),(1198,1769619),(1199,1801492083522560018),(1200,140201759989950),(1203,936861434247258248),(1204,112711754195080),(1206,16980418741),(1209,98967322140813),(1211,51682885287958),(1213,314468809833471633322033012780),(1215,252559716987521837668862312452),(1216,2150098843603642681608405090615300),(1217,1148544911861424294),(1218,1134986279256858705),(1221,148374577907780417635271600271236178001926),(1222,3837359668177857462295),(1223,51682885484566),(1225,136905774579814),(1226,563017029805056045),(1227,563000534513369133),(1228,9076870067984973611171),(1232,2072738),(1234,495453140527923222),(1235,69825901010991),(1236,14905541226988338266156),(1237,454892702778335252),(1242,5838979125),(1244,1148555359906750654),(1245,139100905939106),(1246,9076870067985174806567),(1247,68726724984883),(1248,572025878663061566),(1249,562979093835259945),(1250,127557308907631),(1251,140202632093858),(1253,12818505781),(1254,981897982156013608),(1255,609133602681357510002217107588),(1256,563000534983155748),(1262,454892702644117512),(1265,1117016417612955768),(1266,139100570329250),(1267,1076430138319315031),(1270,490925348289396781),(1273,57180846399558),(1274,104466222629026),(1275,7181320245),(1278,1117016416606322808),(1279,1121497474097553571),(1280,1116971880478941217),(1281,53332152754193),(1290,14698053772),(1292,127555698237603),(1295,4575269946479180365861),(1296,468427692258238472),(1298,139103724937380),(1300,837764099563708551),(1301,51133398310982),(1302,129757943210147),(1305,125355600846953),(1307,15101288664),(1312,12617654405),(1313,999912929481638033),(1316,125358352932996),(1317,1121523309331882071),(1318,136349106503689),(1320,7231853341407437701252),(1321,3910970979345800421392),(1323,60480119693319),(1324,16980050082),(1326,15101264017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2632563,get4 s2632563 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2632563 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7fc2ee87af1001 0x8cc06e826902d2 0xee525800a805f 0x47614789ed0b09) (w 0xbe11989c3005d 0x114c02987a906e9 0x12a438982d680a7 0x59c02986ed06b6)) (q (w 0x1b44da82690566 0x1f5c25b85590d2a 0x85c0ce82330486 0x2d4055803b01ba) (w 0x12cc00583b90a86 0x6744e5849c8077 0x2005c00b0076 0x1e9c510403b84e2))) (q (q (w 0x109408340538c86 0x19741bc40ab874a 0xa8400040b58a8a 0x19741bb83c0820f) (w 0x2c34c83050a82 0x2d605a869301ba 0xf0a0cec26f0001 0xb1c34942178cba)) (q (w 0x9c622b86a10ce6 0x1a8413887e30d2d 0x12e4102837284e3 0x1a8c00586990d2e) (w 0xdca143c695016a 0xc1e2bd879313ce 0x39407180390c41 0xe1c09283cd069b)))) (q (q (q (w 0x46a1b9c39f0c86 0x2ec1b9808d069a 0x15441028693073e 0xa943f583070aaa) (w 0x15ec32e82170592 0xa1c22b84550d32 0x1a8c34a826f0016 0x1a4a05dc271016a)) (q (w 0xacc08c89c10242 0x190a08cc6a30cba 0x34c08c88b30a16 0x2ec13880b50d2a) (w 0x494043809c8233 0x190c3d3811b070e 0x1f8411782cd0202 0x6ea043c65d041a))) (q (q (w 0xb9421280130af2 0x1a4c2a2839f07ae 0xb5c15982bb1382 0x9bc05d8119010e) (w 0x1a5405a86a30af6 0xa1c22b845504e2 0x4e32e83c50016 0x21e1ed87e30ae1)) (q (w 0x28dc4a8836d1399 0x4e00983db013b 0xa8411d82bb0511 0x152432e8574816b) (w 0x46611789668177 0x2ee351842b0175 0x20dc090c2a104e9 0x4c32e83c50fc2))))) (q (q (q (q (w 0x9e210bc2770377 0x17d42ef83d10616 0x164410b82b90be2 0xef402481f30a3e) (w 0x61c1e089770e62 0x2ec349869b0d1e 0x99c351891f0d42 0x2ec34980dd0e62)) (q (w 0x15d414b87f48177 0xff4161865d0376 0x3ca05dc0bb0d46 0xb620c3c0650186) (w 0x1d8a090c2d70242 0x21b434c8447060a 0x1a4c35184230586 0x2ec3d3869507aa))) (q (q (w 0x66c10181888377 0x6263448a33038a 0xc416182d31371 0x2940258075005a) (w 0x11a425681e70152 0xe4409884f9082a 0x1a8c0c481bb045e 0x1a541ea86930cba)) (q (w 0xb6009869f0176 0x62401684e70d31 0x4c34f83d50d26 0x27435180bb0d2a) (w 0x1882016c0bb0d2a 0x26ec16a403181c6 0x25ec392404b85b2 0x28541528084813b)))) (q (q (q (w 0x3c205dc33b0fa6 0x1a3c46080f70bee 0xc8451941898d36 0x22dc03a419b8d12) (w 0x1441b541bb814e 0x2c403e87c30142 0x2c41b581ba8143 0x1cdc081811a8407)) (q (w 0x164053838f11ca 0x8bc050820300a2 0xbfc32e80b100a6 0x23840fd858a80b3) (w 0x25ea050c4010eca 0xb4058c69b0d1e 0x7dc3be82908407 0x80c40e876f035e))) (q (q (w 0x11dc05083370bde 0x1da40eb868f0d36 0xb4231827f090e 0x9d2050c05905fe) (w 0xafc4fa804b0546 0x1a84025c8b9037e 0x286009865d0142 0x1a84009865d0095)) (q (w 0x1dbc1b0898c8097 0x1f4440f84670782 0x165434d868f0d26 0xe042188572837f) (w 0x29040ee86208407 0x1ec018810a842f 0x197410b80b7063e 0xc4c101832900be)))))) (q (q (q (q (q (w 0x12c2b183f5037e 0x11dc02980a113e6 0x1a6c347802d00b2 0x285445e403185fe) (w 0x1ec43886d505f2 0x166491800080a7 0x2732050c0cf0001 0x10a44e640cf884a)) (q (w 0x8f611e8000837f 0x44a137c3f50875 0x9c603f865d0fd6 0x40408881db0235) (w 0x1cf4052804d0446 0x324310811b8116 0x19744738271019a 0x1cdc46a41db80fe))) (q (q (w 0xc1424f80da84e3 0x9e6155800081b7 0x212cc2590001 0x974000425b84b6) (w 0x9b6136800084bb 0x211dc23b0001 0x564000415582aa 0x56e0ad800082b3)) (q (w 0x57213ac24304e9 0x90c0af415d8486 0x31e063800082bf 0x2143c6cd0001) (w 0x1afc00042899112 0xa5e121848e8523 0x2150c96d0001 0x90c12042a3855e)))) (q (q (q (w 0xaae44f80008483 0x2068c0d10001 0x90c4b9416382c6 0x3600680008487) (w 0x2105c20b0001 0x31400040cb8196 0x70e0e18000818b 0x212bc2570001)) (q (w 0x61413a4001816a 0x166c0a98724816b 0x9d41e241538ac6 0xca2157c66d0a9a) (w 0x3ca15cc36106ca 0x89c37042bb8eb2 0x20343cc42279216 0xa6a166c28b059e))) (q (q (w 0x8ac16c82db057e 0xf7c308840c857f 0xe24146889d0bc2 0xda44888447000e) (w 0x207439281f707fa 0x1cdc37481c90ac6 0x99437580d9052a 0xacc16188290e66)) (q (w 0x1aec33686e3085e 0x72615f826d0466 0x207439284ef000d 0x108c4e340078ac6) (w 0x3644bf80070dd6 0x19b4371873304ca 0x1ddc01382330d76 0x7ac14587670182))))) (q (q (q (q (w 0x9b415486e90536 0x8ac0e482d7057e 0x245c1ad40078d26 0x135447e86e1096a) (w 0x1bac0ea8799056a 0xa6c0f580071282 0x1ba409d80270182 0xa2c15487770ece)) (q (w 0x19b437181c905ae 0x9b4119822b0d76 0xaba003c693057e 0xcf20e4c007030a) (w 0xa5611982690732 0x13543f282970dbd 0x9cc349819d127e 0x1ca214bc00b0dc2))) (q (q (w 0xd5444e42af856a 0x1bac2a984ff0a02 0xb5c2ee829b056a 0x270c37182b303de) (w 0xa5c37482730d26 0x664106819d0466 0x1b8435d81410eb2 0x67413986930016)) (q (w 0x9cc34983c90972 0x5bc0c6800b0dc2 0x1b400586e10946 0x23f20f7c2730d26) (w 0xabc15a824d0186 0x5bc119877d0732 0x1d2c15fc0d901aa 0x270c35d86e303de)))) (q (q (q (w 0x9cc349800b0dc2 0x67411982970dd2 0x5bc3c686de83df 0x7bc13442978d26) (w 0x2c370816f052e 0x67413986930466 0xa5e061889683df 0x4f43be82b50529)) (q (w 0x19b41e241418282 0x152445441ef83de 0x25dc2e083c0852b 0x5bc05189a4859f) (w 0xfb42cb82ce8147 0x25ec40e42d581ba 0x7044a9819685cb 0x209441c41c18b26))) (q (q (w 0x24120dcc1b90caa 0xd4426d4307827a 0x7dc0fd877c8617 0x1bfc0a1830a83f7) (w 0xb5a185c1ad099a 0x140411582c30536 0x2584213889c867b 0x169428c8355069b)) (q (w 0xd361c7834c86ab 0xb5c0d0821d0535 0xd541a6822b05b2 0x16941fe89070c96) (w 0xcf400386dd0586 0x48210ec1850456 0x89a090c54d0586 0x87409086930cda))))))) (q (q (q (q (q (q (w 0x8760f786e68243 0xe8407041218242 0x5fc3d440e18746 0xd9423e876e82ff) (w 0x240c3b988690e86 0x121c15b83f707ea 0x37420281ff1382 0x10cc011823e844f)) (q (w 0x8fe0ff84071182 0x240c3b9854f0e35 0x30c14dc40501ba 0x37425080a2867b) (w 0xd3620287428147 0xb5a1aac0c10b5d 0x2732166c2d9059a 0x1a24519819b079e))) (q (q (w 0xec405989ce8337 0x2441a784130072 0x1974344819b0a96 0x802048c3d5073e) (w 0xe3432940b38886 0xd3e1c486808403 0x10741a782011399 0x104c3db80b28403)) (q (w 0xf541cf80d30402 0xbbc32383228167 0xe7c1e582ff075e 0x1074059809107aa) (w 0x86c12b895a8123 0x1fdc13a80a10556 0x1a64145854d0cba 0xb4048869301b6)))) (q (q (q (w 0x80615e876e8167 0x1a3c235802d11c2 0xaf618283010d36 0xaf41a7c4490c25) (w 0x1e642b1858706a2 0x10bc235802d0166 0x1a4c180869b0d1e 0xd3c17042bd8122)) (q (w 0x161c1a88301057a 0xb405987990ac6 0x10bc048869308d6 0x184a15ec69b0d1e) (w 0x10bc347869b0816 0x1e641a88489005a 0x2cc2c382bd1456 0x1a4c235802d0ac6))) (q (q (w 0xc1410040918122 0x119c40f868f0d36 0xd9420285630b22 0x1dcc048869508d6) (w 0x2ce01680910d2a 0x96a021c0430b6d 0xe3c0ed420182b2 0xfd41fb80b083b7)) (q (w 0x2c411f87248163 0x158c43a83f70163 0x161c0ea869b07ea 0xb404886950ac6) (w 0x21d434d80b0847f 0x2732058c28f0ac6 0x1f4c34c81db112a 0x12942758643017e))))) (q (q (q (q (w 0x10ec26d83870312 0x189c0588487087e 0x1a3c34d85db0e9e 0x158c43a80b30d26) (w 0xa3c14580910d2a 0x626200826e8163 0x8fc0c4855d0161 0x2c60488695005a)) (q (w 0x245c08182430221 0x2cc34986890336 0x9d43ed87328223 0x8bc088832b01da) (w 0x121c26a84d70d2e 0x15341fb83830412 0x494321802d0ac6 0x1d92088c0910d2a))) (q (q (w 0x22642d988bf0506 0x136c23186270c56 0x33c091423f8b02 0x39404582b306ba) (w 0x10cc10b8725013a 0x1a54347869b07ea 0xa2c05986930122 0x153413a82ac813b)) (q (w 0x1a540928643045e 0x7ec2cd40cf8122 0x10043a7897b042f 0x76c04e8463019e) (w 0x190c2b1868f0d36 0x24434a828f024a 0x2c4016828b0222 0x33e21281be813b)))) (q (q (q (w 0x23c1c5803106f9 0x24434a89cd0336 0xc60598693019e 0x40c088c27507d5) (w 0x76c11780cf0062 0x238439284ed0566 0x190c04e85870866 0x153432e80b1024a)) (q (w 0xb42b180b30d26 0x442018c0910d2a 0x3e418d409d84a2 0x15340ed80cf013a) (w 0x9dc3f080b30d26 0xa3448386430cba 0x2760488695005a 0x2bc2e6845b0295))) (q (q (w 0x30c04e84071182 0x13342c3824b07ee 0x6b414688a7046a 0x1a54347869b0062) (w 0xb42b180b30122 0x14c41008736805b 0xc3c04a83d30246 0xbec31080cf01ca)) (q (w 0xa24155803506b2 0x41c06387d30226 0x1a4c1cf865d0142 0xb6025802d0166) (w 0x4e01680130d3d 0xb642681ed10b1 0x120a018c4510c05 0x1a0c4d0404b83ae)))))) (q (q (q (q (q (w 0x25639386e68123 0x8ac13989ff13c9 0x2be339821c813b 0x276057809d0121) (w 0x2be440868304e1 0x2bc52c822b04e9 0x14bc04340af8d06 0xc72043c09d015e)) (q (w 0x4c40e4809d87aa 0x19cc0e14087810e 0x95406281c1033a 0x1b9a043c08703f2) (w 0xadc10b4007800e 0x14e0668052815f 0xcac19180210085 0x35406c85a88043))) (q (q (w 0xadc0ea89a88087 0x2ce11182d88163 0x4a062c1210dd5 0x3431140cf8356) (w 0x12ac252863b0026 0x972006c497093e 0x8ac00940f9820e 0x4460aa80128207)) (q (w 0x4a090c23d04b1 0x59c3dc4155897e 0x374245848d05fe 0x6ae11281e88337) (w 0x6fe26b82090931 0xd0a0e0c5030025 0x12520e1c4130832 0xd2430941db8562)))) (q (q (q (w 0x135416a84870ad2 0x115c48b84ad0f36 0x41c12d41ed8cee 0x7b43118667042f) (w 0x229419380bf06be 0x2c36984ab1002 0x187c3e2806d0cee 0x21ec177801305ba)) (q (w 0x18d421782e7026e 0x741bf825283db 0x70c1ea8a5d0882 0x144a10ec2e705de) (w 0xce427083530a0a 0x127c17381bd043a 0x87622586d30c76 0xe7c1ea83190e89))) (q (q (w 0x1232111c5490836 0x4d410e854b0432 0x70c43d82ed08de 0x4e6173813907aa) (w 0xb9c09a81c50445 0xdfc34041398272 0x4c24b82ef114a 0x1a0209cc1390976)) (q (w 0x144a09cc1391492 0x2c28281ed097e 0x70e09c82e7037a 0xb3c15983fd012d) (w 0x39c33b84b507da 0x18d40de80dd01b6 0xce40e186d303da 0x18941ab83530676))))) (q (q (q (q (w 0x16541738139010e 0x18ec24d84e6812f 0xc5409a81ed1306 0x18d404386250672) (w 0x1a2c17b86230272 0x69a04bc2e7012e 0x7b4039822b0976 0x21ec3b0839105fa)) (q (w 0x25c09c82e7026a 0xc92073c0870c4a 0x1e8431d8069060a 0xbbc1768a2d0a0e) (w 0x4e431a82e7026a 0x7404b82fd06fe 0xc1411041c38722 0x12b436980130c76))) (q (q (w 0x70c0e2c4b90976 0x4e431a82ef05fa 0xbbc0e241c3812e 0x21c0f68624838b) (w 0x171c09341ed8272 0x26440e80b101ea 0x17c03984ed01ba 0x8ac0b181a70a32)) (q (w 0x4d443d861f03da 0x18940e2842f05ce 0x18cc09c8635010e 0x25c17e81c301ce) (w 0x292419c8908812f 0x13540de822b05fa 0xbbc173863b0932 0x18ec0ed80130c46)))) (q (q (q (w 0x18d4415862305de 0x4a073c2e70d0e 0xa2c0fc84b50cca 0xbbc117861504be) (w 0x39c17e887d003a 0x25c31e862305de 0xb9c2fd82e70d0e 0x4c4a5832681cf)) (q (w 0x21f417f801d0442 0x21ec17782ed0922 0x25c31e82e7026a 0x23440eb88528273) (w 0x199401b8465099a 0x4c24a887d0286 0x187c2a58139096a 0x39c311863505de))) (q (q (w 0xb9c2fd80970c7a 0x68c069890e82c7 0x68e1cf80bf075a 0x43408b811507a5) (w 0x4640d080a50346 0xc5c1ac839f05ce 0x9ba052c22d0672 0x9c2db41158892)) (q (w 0x3d407b833701aa 0x10d415641178312 0xcac1848117086e 0x2a402f81a1064e) (w 0x187c05285490c66 0x219c26b88af05ba 0xd6422788f51492 0x21f400e822d05fa)))))))) (q (q (q (q (q (q (q (w 0x18f4311863b05de 0x8b428d8013012e 0x4c524887d003a 0x25c31e886709aa) (w 0x76c311863b05de 0x39c2fd81630c76 0x18d431182e705de 0x198c0ed8012814b)) (q (w 0x2c31d862305de 0xb9c31a80a50d06 0x39e3318012814b 0x21f400e822f0151) (w 0xbf4524807506b2 0x25c31e82ef030a 0x12d43e08632822f 0xc9c18286771306))) (q (q (w 0xb9c09a80a900be 0x292408b80130456 0xbbc43e801d06b2 0xce418a80970c7a) (w 0x2a605283b905fa 0x202408bc49b0c75 0x45a0b1c4970c46 0x45e05486230016)) (q (w 0x45c36987c11059 0x294054849702c6 0x29604b863d05ce 0x2bc19283650e9d) (w 0x1bfc14781a700be 0x1e64101800d0456 0x4c24383f707ea 0xb7430f849f0956)))) (q (q (q (w 0x25c31e813505de 0x21ec3d286250ac6 0xb9c51684d505da 0x2862006c497014a) (w 0x128c00980a984e6 0x1a0c005863b022f 0x3624b82e7001a 0x3405284570329)) (q (w 0x45c341416385ce 0x125c006879b02c6 0x36052845705ce 0x29425c80a905cd) (w 0x1f143c28634822f 0x18ec25c81170026 0x18d208bc0a50016 0x4e426a854b044e))) (q (q (w 0x21ec25689171012 0x18f405282e7001a 0x4e608b86d3012e 0x30c1ec832d0b6d) (w 0xcdc301825b0182 0x1e641fb83f50516 0x2fc2b1855b090e 0x626145860a82c7)) (q (w 0xf6421b885f01e9 0xcdc30180210b6e 0x162447a83f707ea 0x30c0c485850a3a) (w 0x1a2c43e801d0182 0x4e431d84d502c6 0x4dc04b863d001a 0x187c16e82ef10f6))))) (q (q (q (q (w 0x2fc09b821705ce 0x85a010c87b05ce 0x4de173813710f6 0xfd42b289951105) (w 0x30c2db862d066e 0xc241c181370182 0x4c11088a50606 0x18ec0108a2d0976)) (q (w 0xb7430f80bf0272 0x1b4c04b863d05de 0xb9c0528457022e 0x22940094021801a) (w 0x8fc516834b0976 0xa34319848709aa 0x187c3b6828f0312 0x21f400e845705ba))) (q (q (w 0xbbc00680a505ce 0x1f2a08bc0970c7a 0xcaa09cc8a5086e 0x69c02f80f7086e) (w 0x4e400984bb045a 0x7409a887b022e 0x3405282e710fa 0x3604b863d05de)) (q (w 0x4da04bc26d0025 0x36010800d0142 0xb9c006829f0d0d 0x860cb800d814a) (w 0x2a2052c40107f5 0xe2c4e240a9897e 0x15841a182b30b36 0xaa449988211166)))) (q (q (q (w 0x69c451807304be 0x1b4c09981350456 0x29421f40738152 0xe1c48382f111f2) (w 0x67a052c44f024a 0x15bc2868343011e 0x19ec499893f05b6 0x29400e822b0552)) (q (w 0x17ec03984b50c76 0xb7430f80a90da6 0x18f400688110c46 0x6ea039c625010e) (w 0x1902052c38b06f6 0xe2c0528519092e 0x15bc26a80bf0686 0x24cc151893f0472))) (q (q (w 0x2044311822f0cf6 0x8e2052c013001a 0x34092806710a2 0x7400980870c7a) (w 0x19e3128073014a 0x1894033891f0d15 0x2aa033c6251342 0xce41e740738aee)) (q (w 0x2961c78118810f 0x152054c4a911a1 0x1314359405589fa 0x45e00682888157) (w 0x226208cc4c70edd 0xc7c0854137898a 0xb60f8802c8217 0x4a09cc21f0025)))))) (q (q (q (q (q (w 0x12ec00941638452 0x65625880128313 0x4a0cfc4b50025 0x1c400941a184e6) (w 0x1be037801280e3 0x4a0bdc17b0025 0x544009417d82fa 0x55e0ab801282a3)) (q (w 0x4a01dc03b0025 0x69c00941a3834a 0x6060c281808027 0x57a0aec18502b9) (w 0x61403b415f830a 0x1d60c2807480ef 0xf120c2c4c7068d 0xc1c3cc41a5816a))) (q (q (w 0x10ac14a41a7851e 0x6ec15f86328377 0x187c3da89c301a6 0x5bc03382e905ba) (w 0x624256863b0466 0x4ec23841bb822e 0x6ec00682ed0792 0x122c1038180837b)) (q (w 0xba4176854b0922 0x6f431d41818376 0x44423841818302 0x4ec1758192837b) (w 0xbb400681bd08e2 0x5720c0c1810376 0x64e236847103c6 0x23f20ddc4f109b9)))) (q (q (q (w 0xa3412285290736 0x6ec30083f50ed2 0x62423841bb8ac6 0x7163e6824e8387) (w 0x13542c285210f9d 0x7160e2813b08e6 0x64a0dec1890379 0x129431141d78972)) (q (w 0x2024174848a83b7 0x7b631982ed09f2 0x188c0f8c1430791 0x2c31d80e703ae) (w 0x1a720ebc2ed001a 0x2a44ee84cd008a 0x11603681430f1a 0x12b40c581710c75))) (q (q (w 0x64c147828d048e 0x3040228623038a 0xb7403687cb0f7a 0xe7c176800d0c3e) (w 0x1b4c03384ab00c6 0xb7427940a983ae 0x233c19441718c3e 0x91c08a81710702)) (q (w 0x129407b80f50d96 0x5240eb86d300ce 0x80e006806a83f3 0x101c2c2812d0c65) (w 0x10fc21e845d0afe 0x2a4081838111da 0x75c3698067094a 0x81e41b8632825b))))) (q (q (q (q (w 0xb7406a83d91182 0x5c210bc1030c3e 0xa2c10b843b07ea 0x5c210bc06701e2) (w 0x3c40968217022a 0x52403380a90406 0x1604230411583f2 0x4b6126824f0a4a)) (q (w 0x454006843f00d6 0x75c36984a50aba 0x5c407a406b80ce 0x180c06180c107b2) (w 0xb741fa812d02e3 0x12942ae81150c3e 0xe0403381d70da6 0x1004103412d80d6))) (q (q (w 0x187c16e817083f3 0x3dc3ab821682e3 0x274414581f902e2 0x1ac1c0812d0876) (w 0x19c252855d022a 0x2a408181d70da6 0x70c099818080d7 0x34054806b0c46)) (q (w 0xa2c0e2406b85da 0x4cc0e180b511a6 0xbb400686230302 0x740eb8067073e) (w 0x294a054c06b024a 0x1b40c7818b09b2 0x187c2558143099a 0x4940eb86d300ce)))) (q (q (q (w 0x6ea08ac0a900d6 0x1c5c0df844f0ab6 0x10414685e10ac6 0x1ed43b381f31082) (w 0x187c16e80ed0e66 0x19c3a481470292 0x115c0eb86d303b6 0x106054806b022a)) (q (w 0x7ec31980b11039 0xa2c14685dd106e 0x3543b387590b6a 0x8bc30f82dd01b2) (w 0x51c0a48125003a 0x104079806b0e92 0x2382020c0670152 0x12343b484ed0866))) (q (q (w 0x19c0cf854b03da 0xf8c30340d985da 0x159c42380090b0e 0x18ec22783b702ea) (w 0xb743bb814701b2 0x30406183b90c3e 0x10407487b502ce 0x19c054811500d6)) (q (w 0xc343d884908013 0xedc31d819f0a96 0xa3c14687d311c6 0x1ed40b380090516) (w 0x2fc06180c101d2 0x49400e81150082 0xbb430f82dd00d6 0x67c0f6400980ce))))))) (q (q (q (q (q (q (w 0x24010863c8083 0xdb407083ae8013 0x18d2010c00d12a2 0x40a035c0091396) (w 0xa2c16b820d0bae 0x2a603584a50ece 0x64c0ae850f08e5 0x18ca06cc103044a)) (q (w 0x135428687990ec2 0x93c09d847108e6 0x188c06c82d70516 0xbb4006806b0152) (w 0x841ed86d300ce 0x1e6442788e08043 0x22cc31983fd0516 0xe441178879126e))) (q (q (w 0x277408140e180ce 0x13b41664115841a 0x111c31983fd11c2 0x22f2096c0670ec2) (w 0x4540968389071a 0x38400e80bb00d2 0x8405f862300d6 0x14342b6863a803b)) (q (w 0x4d423884730a5a 0xed41ca82eb0266 0xbb4006867d003a 0x8405f80090c6a) (w 0x18ec1ca8802803b 0x341f783dd075e 0x742a680090c6a 0xf7444880a88043)))) (q (q (q (w 0x742a68009001a 0x8640c80210c46 0x7542ee87af0e91 0x187c010863308ce) (w 0x18d403384cd05ba 0x1ae00e863d0012 0x18cc035833d0e91 0x18d400e863d0042)) (q (w 0x52414d406b8012 0xbb400681c30c46 0x2431a80210c66 0x2a609d801d0c7a) (w 0x11cc06c850d0599 0x2a40a186230326 0x13b4159806b0276 0x18cc202881f0e4a))) (q (q (w 0x19c176800d0042 0x2431a801d0c7a 0x2c102863a8043 0x1562035c0090c6a) (w 0x15043e281550342 0x2c31d806b0c66 0x2431a80210da6 0x102004c01d0c7a)) (q (w 0x78c0d1401d8a8e 0x13b40b385150f26 0x18cc081881f0fba 0xec0de875f0c46) (w 0x15ec176800d02aa 0x2c31d800900ce 0x86005863b0f8a 0x1f140aa803b0abd))))) (q (q (q (q (w 0x24010863d07b6 0x86369800b0c76 0x240aa803b0509 0xee36980210c6a) (w 0x60425c813308e1 0x18d436982ed001a 0x125401d40218042 0x45a010c0090042)) (q (w 0x74319403b8012 0x1062528020803b 0xacc081809705b1 0x240cf801d07da) (w 0x85200ec03b0c6a 0xf042cb839710c6 0xc1406e80b90b56 0xb74477844f115a))) (q (q (w 0x10400e863b089e 0x7601d863500ce 0xe9c2d8845f04d5 0x167a035c0dd02de) (w 0x2a605f800d05a6 0x266448182e91379 0x151c40080a907fa 0xbb4035863b09f2)) (q (w 0x1ae01d8635003a 0x1494054c8ef0231 0x99c205840903ee 0xb744c7872d04d6) (w 0x28c06e80670082 0xec31a806b0c66 0x2a205cc01d0042 0xef41808523072e)))) (q (q (q (w 0x19c16e85970782 0xadc01d863501ba 0x1e64025883e8153 0x12e2b184d70412) (w 0x237c26c813f006d 0xad405488e10096 0x18cc05180b9056e 0xb74020801d00d6)) (q (w 0x18d403380090c3e 0x7631180210076 0x12b4238813314a1 0x1f14400863b017e) (w 0xec31a801d037a 0x3600682ed0012 0x82a00ec03505a5 0x61c4bf4037812e))) (q (q (w 0x11d201dc049060a 0x21a020c4e105ee 0x62428d404b8676 0x1f141c684e10206) (w 0xbdc0cb86e70e16 0x3e2025c04b07b6 0x11ec3da40678142 0x1ae29180dd0b56)) (q (w 0x133412580270295 0x172c2ec828d046a 0x114c0ab87ba8147 0x14448d40a9832a) (w 0x28a4010404d809a 0x47c09180ff0202 0xac01487488173 0x3662ec889a8053)))))) (q (q (q (q (q (w 0x23fa070c06f11d5 0x166c39c88e110ba 0x3e62b1844f0fde 0x44a080c2fb10e1) (w 0x8e426f88f3006a 0xd605f82a9127e 0x4560cf817b0f51 0x62427181390a35)) (q (w 0x5c008800c822f 0x28dc21080118036 0x15402b401792a2 0x114c0cf84fd02f6) (w 0x54427189168037 0x40c00d837480ab 0xb5c15982868037 0x4661f183e480af))) (q (q (w 0x3c2096c08f0021 0x4d60ff813383fa 0x1d244aa828f0b41 0x39449a41398ece) (w 0x4fe189817d00de 0x1daa0a4c2790401 0x17240a641578476 0x3ae43b804301d6)) (q (w 0x9ac134823701b1 0x5c603e81aa82bb 0x17720bac2331385 0x3944ac417d8576) (w 0x43407f80088303 0x25a403f806f00e2 0x54006400982c6 0x174007c019001e)))) (q (q (q (w 0x663ac87b4802b 0x1bfa0c5c0cd0da9 0x1d9a09bc1ad026e 0x29a0c7c7490bda) (w 0xd5409a40a7825a 0x2304096c1790046 0x29e4b480a6832b 0x25a4053838b0021)) (q (w 0x287c126419782c6 0x1f2432a41a18496 0xc8404386688357 0x5862148160835b) (w 0x10e20ddc1250e81 0x15144d5864d070e 0x6f421b8322837b 0xbfc21684970466))) (q (q (w 0x55405280e51236 0x1344a2878505fa 0x257417780bf03ae 0xe7c46388c90072) (w 0x70201cc5450016 0xf5c01c404d801e 0x39600789a08073 0x5bc11981410499)) (q (w 0x55600783c48283 0x1d9c4aa828f0e9d 0xc0c184841e837b 0x6ae09281aa837f) (w 0x3fc0ee831f023d 0x1cda08fc00f01c6 0xf141ad82d70102 0x10cc0ca4081801e))))) (q (q (q (q (w 0x6561fb86d10e22 0x4b6443812d0c05 0x290403d8071016d 0x42c08640b7801e) (w 0x3c06480ff03ba 0x1cdc418832e8383 0x1bc0dc80a5032e 0x212c0e0800d0116)) (q (w 0x4b40928655016e 0x1bd400786d10e22 0x1c741fa83f7032a 0x152c0c841b98dea) (w 0xa5c15a8980838b 0x269c2ce81750282 0x7120a0c2330ac6 0x5d61cf81ad084a))) (q (q (w 0x3c1c7807f0235 0x46c0d586548237 0x5d40a0870a8357 0xfe3688711007e) (w 0x32408f816110e1 0x860c5803f0042 0x29043f5831f05e5 0x4943c6865502ce)) (q (w 0x1c440e7870b025a 0x86c01087010da2 0x1c2a01fc00f019a 0xfc00681c5039e) (w 0x6540108701073e 0x1da01fc3f707ea 0xa940af803d0422 0x20c17c81130fd6)))) (q (q (q (w 0x3201ec00f019a 0xfc418803d0356 0x1c740dc81950042 0x8601c86f501ca) (w 0x14ec41883590481 0x47c08685310a6e 0x38c07f8109017a 0xe41cf80210192)) (q (w 0xdbc03e83928043 0x45c28a81e90082 0x40c15284e302a2 0x294526403d8312) (w 0x17438f403f80be 0x27400780390042 0xe600781a48043 0x212c03d807106e1))) (q (q (w 0x1060b1808f0246 0x1de42581c10019 0x1f4070807b816e 0x1b4409981250caa) (w 0xb5c39b81030dea 0xa3c2ee828b0206 0x1d9c146870b134e 0x39438e805d0e3e)) (q (w 0x3da041c00f0e22 0x22c03d40a5949a 0x20c40208011065e 0x22e08d807a8083) (w 0x4fc03d40418082 0x29604180a500f7 0x294092807b0ca9 0x177203dc0830dea))))))))) (q (q (q (q (q (q (q (q (w 0x2302041c28d051e 0x16bc21d843f0706 0x1d6404140a582f2 0x1c4401080a4817b) (w 0x17438f80a58da2 0x224c33440c9801e 0xc7c39b87d300fa 0x49432a808b0082)) (q (w 0x2fc06180c10192 0x3c08186f500f6 0x158c01085868083 0x1ee007805d0e3e) (w 0x93439b813b02e1 0x8bc05a823305a2 0x842c184d5001e 0xa2c02e871f0ac6))) (q (q (w 0x49432a800f00f6 0x104048871d0f96 0x14c03b40218dea 0x292029c89502ea) (w 0x17438f80c10186 0x50c02d405d801e 0x23a438580530e02 0x19544d0871d0e22)) (q (w 0x17409280e9001e 0x8437a80c10186 0x3c0e340218082 0x14e00787368083) (w 0x1faa02ec00f0f11 0x3c14e4077801e 0x1f6007890a80f7 0x22e2045c00f1075)))) (q (q (q (w 0x3c1a24091801e 0x326007821a814b 0xd6a066c00f0215 0x3c05940e1801e) (w 0x2e600780b88167 0xdd200dc00f0035 0x274010400f801e 0x3fe1d980d88043)) (q (w 0xb60b5802d0319 0x269c47482970179 0x17205ec2330ece 0x39c010405d8206) (w 0x1bec3db849281cf 0xf5c1cf84b90016 0x8416387028213 0x2f2085c0e703e2))) (q (q (w 0x1bf438287b703fe 0x42c0f883d7073e 0x39c01084b90212 0x8600a80210f0a) (w 0x252025c04b0351 0x84373870b080a 0xce41c489fc817b 0x111c1fe809481cf)) (q (w 0x7444540958042 0x278c33480bb142a 0x3cc05f8095071a 0x25200ec0e7149a) (w 0x1bd4385801d0722 0x24da00ec71f017a 0x256526803f13c6 0x1bd407a80091401))))) (q (q (q (q (w 0x140407988cd017e 0x20dc3348077007e 0x1b9c3e281030306 0x7416188190042) (w 0x67c167401d8e16 0x1a9a01fc4051002 0x11dc202803f0186 0x22c05a819e807f)) (q (w 0x168c03e8155106e 0x1b9c368803f0e3e 0x3ca01fc01d0042 0x2a4040407d812a) (w 0x19a2040c19f0206 0x39c48889370176 0x146c0f381128117 0x105c043838d01c2))) (q (q (w 0x554040808b13c6 0x8437386c9017e 0xe403e819f0206 0x37400e803f0dea) (w 0x51200ec0210dce 0xd341e083671386 0x8cc39282b7056a 0x244029873a807f)) (q (w 0x14c05c407d9102 0x7401081ee8103 0x136026801c8043 0x5e1ed80170889) (w 0x17c03481970cad 0x101406e803e80bf 0x2c01080e50a7a 0x1343e2804d003a)))) (q (q (q (w 0x5c377403f8042 0x74005803f002f 0xfe010804d0f8a 0x44046807f008d) (w 0x2064161855300ee 0x280c327822f106e 0x74005870f1326 0x1f14010803f009a)) (q (w 0x2c00b804d0042 0x13401087c5003a 0x11743028030802f 0x158c1fb83f508b6) (w 0x7fc11987690f32 0xcf407e401d8eee 0x6bc0bb88608043 0x17ac2d682930ba2))) (q (q (w 0x7fc13d804301aa 0x1c5c00c403183a2 0xa3405780830033 0x1d6c0e880310ac6) (w 0x7fc1198005049a 0x7fc00c85dc807f 0x170a023c1790033 0x100439980fb0eb2)) (q (w 0x15ac39a82b50502 0x3043bb802703fe 0xe72013c2330496 0x17240958529124e) (w 0xff440d404d8296 0xca2045c90700ff 0x2ca048c30900c2 0x234c14c82a700a6)))))) (q (q (q (q (q (w 0x10cc08e80fe812b 0xec06b81d9077e 0x30c06081f312fe 0x3f406e89b504d2) (w 0xeec38640b38466 0x141478018816b 0x25540be40b98ece 0x16c0b682ae8177)) (q (w 0x30407487b504ce 0x16e11982970176 0xcc419a83f91089 0x16e1cc805a8177) (w 0x82409383850649 0xc2a06bc5c7017b 0xbc2c683b30c5a 0x1c32017c80101be))) (q (q (w 0x289437640e781ca 0xc4092875b0dee 0x1d9c119806901ee 0x3ce3a4813b000a) (w 0x1f207bc0e50cad 0x77400640fb8516 0x1ba409f8031003e 0xa2c07980f701f6)) (q (w 0x8cc3b38749000a 0x4941c3808a800b 0xe7c2a5807e803f 0x1ba44c2853f120e) (w 0x39403480990dee 0xb240bd82f28063 0x40c03e809500f6 0x34212811e80f7)))) (q (q (q (w 0x4fc00480b70022 0x3dc03d86e9112a 0x39c00280bf0062 0x153404e8006800b) (w 0x160028007802e 0x2638780150dc1 0x14018c0e50e29 0xfa41098016800b)) (q (w 0x21c008407b802e 0x15408a804100e6 0x1b1402ac32108a6 0x1ec2a5801701ca) (w 0x3943744005800a 0x1ba2002c00500e7 0x6a03dc721002a 0x5c05a89b50566))) (q (q (w 0x38416b407d8772 0xacc081805d00ff 0xee405a819f136a 0x14098807d002e) (w 0x61c3534005802e 0x5c2a6803880fb 0xb92002c0050073 0x21d416284f50802)) (q (w 0x132043c5630aba 0x1da406180c1086e 0x8cc2b187670eee 0x14c459404d83aa) (w 0xccc160403d807a 0x2e2045c60512be 0x14a404580030182 0xa3404181b50252))))) (q (q (q (q (w 0x28c3178087009a 0x158c05781d50466 0x18c40f281348007 0x75404381790c5e) (w 0x72026c563015e 0x129406a80e9007e 0xd84162401d802e 0x12413f8329117e)) (q (w 0x2e400c863901de 0x1ed415a80b10bc6 0x13400e81870e66 0x2bc00184a5003b) (w 0x158c38386ef03aa 0x3201fc1ff002e 0xff40c88083823e 0x21a42a5839f0152))) (q (q (w 0xe00186e30dfa 0x6ec30f80b70ca1 0xff41238191023e 0x21a442b83950a96) (w 0x15ec4fb86e3107a 0x129400e8017094a 0x5c05781d50006 0xe01f81ff0ac6)) (q (w 0x54a00ec54b00a9 0xad439a84d707c2 0x11a02ac6ff0766 0x1d5c05c40478046) (w 0xb12043c017094a 0xd84243833707c2 0x9fc194832708b2 0x22c3da80490a52)))) (q (q (q (w 0x30c06080e90032 0x11c0938069010e 0x6d42ee86390b8a 0x129402a85e30bb2) (w 0x8cc01f801d0dda 0x158c05781ff03aa 0x5c00186dd0de2 0x17fc22d4003800a)) (q (w 0xfe05b800c8033 0x132023c0e30381 0xb7c383804980b6 0x5c255806d034e) (w 0x69c16f8048809b 0x12600b84ab00da 0x10cc218839503c1 0x21a4265854b07fa))) (q (q (w 0x8cc02486e3108a 0x20a024c0170956 0x62c0c98161038a 0x1561cf8453095a) (w 0xc00280490099 0x11402a86ec8093 0x1f2c03180f50182 0x1bc437786dd00b6)) (q (w 0x1b40d382df0092 0x5c00184ab000a 0x2740e480168007 0x2f2001c003008b) (w 0x102c20785c700c2 0x2c42da81d90076 0x30433f87b500fa 0x26d405786f10186))))))) (q (q (q (q (q (q (w 0x8407e81d501ba 0x7fc00180050ac6 0x2c406b840e8043 0x1e0a024c1d50ac6) (w 0x764024883d0206 0x25fc01d840b00c2 0x19fc3da807d0566 0x26d405780c30182)) (q (w 0x158c2bd80fd01ba 0x140ff8021085e 0x207c37840218006 0x5c16f802f098e) (w 0x163430b80ba8077 0xb7c06f802f1002 0x8401d842f002e 0xfa001c003000a))) (q (q (w 0x1bac32c813f03ba 0x7a010c103106e 0x5ec0d1401f80d2 0x7c010807701c2) (w 0xe7c019801d0d7a 0x40c0cf80150a96 0x8600b80c50af6 0x8401dc09d0df1)) (q (w 0x1401c80c5002a 0x1be2010c0030012 0xb6201cc6dd002a 0x26d4159801b00fe) (w 0x15ec387819f0206 0x1b1c05986ee8037 0x14e41d8403f8e0e 0x67c07e819b017e)))) (q (q (q (w 0xf7401f84f90a8e 0xc00280170a9a 0x3a01fc0210772 0x108c49881030586) (w 0xc002801b007e 0x6c444d400f8042 0x20044da81e50366 0x5c16f80df005e)) (q (w 0x1400780030042 0x63c09a81b68007 0x46421d400583fe 0x16342d783371182) (w 0x23e417880050182 0x10440ff81f50046 0x5c24f8233089e 0x1d9419f827c800b))) (q (q (w 0x68412587571052 0x3e0ff8233031e 0x6ec145803d0cad 0x6e07282330496) (w 0x860348387013d 0x230406687ed0879 0x23407a86cb01a6 0x1094197402f80ee)) (q (w 0x195c046802f00be 0x7fc0bc85af0042 0x32010c0770206 0x4c0378071008e) (w 0x14fc07487b502ce 0x4ec0e581d30042 0xa2c013877711fa 0x11dc02e80a505ae))))) (q (q (q (q (w 0x8cc24f81f50b2a 0x39408181ff0006 0x3040618189002e 0xd043bb40138036) (w 0x1ccc15a88fd028e 0x3c06180c101d2 0x7d422780050822 0x7fc00b8233093e)) (q (w 0x3940098702800b 0x160398003000a 0xc4002866f0ded 0x39403d4005800e) (w 0xa340134005800a 0x3e119886e800f 0x23bc294839b01f1 0x61c1db8139089e))) (q (q (w 0x7542b18939001e 0x5c119849f03ea 0x10dc05584868027 0xa43ad832b0706) (w 0x4d4009875901da 0x127c0fa85dd001e 0x158c49c81d50466 0x1822003c017000e)) (q (w 0x98c07880c10b1a 0x207452b84810866 0x1324422886913ee 0x127c0038335098e) (w 0x1e00b85631272 0x121c47084790231 0xe1430080ab0de6 0x1d6c193832b0606)))) (q (q (q (w 0x1d6407681270052 0x177400985c7026a 0x127c0fa89550bc2 0x158c49c81d50466) (w 0x13bc1f34013802e 0xecc3cf831b06a2 0x4c007828d0dfe 0x75449c80070de2)) (q (w 0x5c24f823303ea 0x6409b40078ac6 0x133437f83b307ea 0x1c001400f846a) (w 0x2362003c045000a 0xe0c21b81bd09b6 0x1d6c31688f70656 0x178c011802900ca))) (q (q (w 0x8cc4aa849f11fa 0x5c3b3874903a2 0x1043fa83d28027 0x11bc0e184e302c2) (w 0xbfc382844d0312 0x121440784810566 0x7ac0b981fb0efa 0x22406980d50026)) (q (w 0x1c6436c849f073e 0x4ec06280150466 0x1d9c145874903a2 0x31400a803b002e) (w 0x136c1fa85828027 0x203c2ae8629037e 0x3a43ac8859090a 0x23f41db817303f6)))))) (q (q (q (q (q (w 0x3040618017093e 0x2444c540198466 0xd44007838111ee 0xa3426686ff0766) (w 0x30400b849f0032 0xd8c012400f8466 0x163423f85fd066e 0xfdc0a38411037e)) (q (w 0x265c3bb851d0aca 0x127c007828f023a 0x27437c8233002e 0x5436c87190026) (w 0xc0028007018a 0x1b8c00a8718800b 0x3e06d8016800f 0x149c1cb88630309))) (q (q (w 0x1ac2d587270fbe 0xc1424f80dd136a 0x24a40078017102a 0xea2002c003000a) (w 0x3e00b816f0efe 0x4e09e81650f21 0x5c24f82df001d 0xb2c3a880d8801f)) (q (w 0x4c03680170332 0x39403d8955000e 0xc00b800f093e 0x257c2944013800a) (w 0x83c17a887c8033 0x1d442f285f90d96 0x1d1c165804301d2 0x5c16f849f11d2)))) (q (q (q (w 0x1ea00dc0c300da 0x6c37c4021806a 0x1c0628015013a 0x26fc124401b801e) (w 0xc1c3c881cd0042 0x4c007801b027a 0x1b400b8003093e 0xc00287c5000a)) (q (w 0x162148a428007 0x1b540b081810019 0x42007c39f05f6 0x55a009c7d311c6) (w 0x12ac00e40178006 0x484006401b87d2 0x68c067804f0196 0x4440c4810301a2))) (q (q (w 0x214a00ec003012e 0x8c400f8265056a 0x41c050825b0a62 0xb40b7839f0e2a) (w 0xb2c1e481cb0276 0x1bda010c00300da 0x860108023813a 0x41c32b80a10025)) (q (w 0x8c001839f003e 0x84386854b0642 0x7403d86e90036 0x41c06482d68037) (w 0x14c05f801f8006 0xdc29e82571002 0x394001801b0772 0x6c0ef871c8037))))) (q (q (q (q (w 0xa8438e4021853e 0x14f200dc0030036 0x8400d81ef0016 0x102005c0e5003a) (w 0x4091800d0126 0x96c295805302b6 0x34c11883d30292 0x9ac13283fd05fe)) (q (w 0x2c1cf87250b72 0x5bc06381070142 0xf1c17140018006 0xec40808161001a) (w 0xacc144818b001e 0x2843e980c7073e 0x28400f400f8006 0x41c009401b8006))) (q (q (w 0x56c3dd40138006 0x25c033401d8006 0x200fc0030222 0x60018107001e) (w 0x18bc307812f0031 0xae440e872509ea 0x5bc0b480090ac6 0x2b4075826304c2)) (q (w 0x12ac0ff87cb01ea 0x134a00cc00300da 0xb2c016877f0396 0x1b4255816f0792) (w 0x34028837c8043 0x3c214881d09da 0x1b84001800b018e 0x23c1c588b7014e)))) (q (q (q (w 0x41c11780130fa6 0x494010864f0142 0xc22b800b0032 0x1b7400086ee801f) (w 0x173c17a40018956 0x22940158209029a 0xf2416580210136 0x158c03684ab02de)) (q (w 0x16437040218006 0x6400780010042 0x600184570016 0x34c00982b30009) (w 0x8c40ae865904ca 0x96c0e58751024a 0xf2416580330072 0x274050810702de))) (q (q (w 0x1c0628009002a 0x6403684ab0002 0x600184570016 0x414020817f0019) (w 0x41c080810f002e 0x12b400e82570142 0xc2a5832108a6 0x95c029801a800f)) (q (w 0x600f80010006 0x32402b815900a5 0xc05f81070036 0x374036880101ea) (w 0x3aa000c001003e 0xc251816f03fe 0x142be80528013 0x1954009808f0716)))))))) (q (q (q (w 0x34c00487cb024a 0xc02c86f50142 0x22dc4258080800b 0x20c4047838b0afa) (w 0x195411788e30026 0x1bd405080050a16 0x16001810700b2 0x115c00280070e15)) (q (w 0x43738001003e 0x13c1888078800b 0xe2c053400780ea 0x3742858655045e) (w 0x12b427d801d000e 0x7c3e2870b08a6 0xf740d4814f0022 0x400283b9085e))) (q (q (w 0x42003c0030142 0x24dc28c83f109f6 0x44c042822f0722 0x12b400e81070522) (w 0x1f14385845304ae 0x1bd4025801f000a 0xc0508001000e 0x40ce81548003)) (w 0xc24a40018006 0x5540018096800b 0x1000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h96 h100 h106 h110 h120 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2632563 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1157 85),Z2385,Z3663⟩,⟨(R u78 Z290 78),(R Z1470 u157 157),(R (R Z2616 u59 59) u179 179),Z4011⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1770 36),(R u120 Z2841 120),Z4145⟩,⟨(R Z983 u91 91),(R u36 Z2016 36),Z3178,(R Z983 u91 91)⟩⟩,⟨⟨(R u1 Z37 1),Z1220,(R u79 Z2417 79),Z3765⟩,⟨(R Z400 u80 80),(R u96 (R u78 Z1538 78) 96),Z2656,Z4032⟩,⟨(R (R u79 Z774 79) u80 80),(R u36 Z1831 36),(R u57 Z2925 57),Z4167⟩,⟨Z1035,(R u121 (R u106 Z2096 106) 121),(R Z3259 u128 128),Z1035⟩⟩,⟨⟨(R u1 Z91 1),(R Z1282 u91 91),(R (R Z2482 u110 110) u128 128),Z3899⟩,⟨(R u12 Z462 12),(R u96 Z1588 96),(R Z2697 u100 100),Z4086⟩,⟨Z897,(R u101 Z1901 101),(R u121 Z3026 121),Z897⟩,⟨(R u85 Z1068 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3443,(R u85 Z1068 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u27 Z1355 27),(R (R Z2563 u58 58) u178 178),Z3984⟩,⟨(R u27 Z532 27),(R u37 (R u1 Z1672 1) 37),(R u120 Z2791 120),Z4126⟩,⟨Z932,(R u37 Z1960 37),Z3105,Z932⟩,⟨(R u85 Z1108 85),(R u37 Z2278 37),Z3524,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1170 85),Z2394,Z3670⟩,⟨(R (R Z322 u5 5) u15 15),Z1496,Z2639,Z4015⟩,⟨(R u79 Z656 79),(R u36 Z1775 36),(R u120 Z2889 120),Z4149⟩,⟨(R (R Z1011 u28 28) u148 148),(R u120 Z2045 120),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z44 1),(R u96 Z1225 96),(R u79 Z2426 79),Z3813⟩,⟨(R Z405 u80 80),(R u96 (R u78 Z1542 78) 96),(R u36 Z2663 36),Z4040⟩,⟨Z830,(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z830⟩,⟨Z1040,(R u121 Z2109 121),Z3317,Z1040⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2486 u80 80) u128 128),Z3905⟩,⟨(R u106 (R u78 Z492 78) 106),(R u96 Z1633 96),(R u37 (R u21 Z2719 21) 37),Z4090⟩,⟨Z903,(R u37 Z1907 37),(R u121 Z3037 121),Z903⟩,⟨Z1076,Z2217,Z3488,Z1076⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2583,Z3992⟩,⟨(R u12 Z566 12),(R u101 (R u65 Z1698 65) 101),(R u120 Z2795 120),Z4131⟩,⟨(R u27 Z941 27),(R u37 Z1972 37),(R u57 Z3117 57),(R u27 Z941 27)⟩,⟨Z1128,(R u37 Z2287 37),Z3547,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1208 u32 32) u56 56),(R Z2408 u15 15),Z3706⟩,⟨Z336,(R (R Z1521 u14 14) u32 32),Z2644,Z4021⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),Z1810,(R u120 Z2904 120),Z4156⟩,⟨Z1016,(R u120 Z2057 120),(R (R Z3209 u110 110) u122 122),Z1016⟩⟩,⟨⟨(R u65 Z65 65),Z1235,Z2437,Z3821⟩,⟨(R Z429 u137 137),(R u78 Z1546 78),Z2677,Z4044⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1876 37),(R u121 Z2938 121),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1052 21),(R (R (R u106 Z2166 106) u110 110) u122 122),Z3322,(R u21 Z1052 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1325,Z2511,Z3912⟩,⟨(R u106 Z505 106),(R u96 (R Z1653 u80 80) 96),(R u101 (R u85 Z2745 85) 101),Z4097⟩,⟨Z922,(R u37 Z1913 37),Z3087,Z922⟩,⟨(R u21 Z1081 21),Z2221,Z3500,(R u21 Z1081 21)⟩⟩,⟨⟨Z179,Z1435,(R Z2591 u122 122),Z4001⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u36 Z1724 36),Z2824,Z4135⟩,⟨Z946,(R u101 Z1988 101),(R u121 Z3138 121),Z946⟩,⟨(R u21 Z1133 21),(R u101 Z2317 101),Z3608,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1216 96),Z2413,Z3752⟩,⟨Z353,(R u96 Z1530 96),Z2649,Z4027⟩,⟨(R u79 Z769 79),(R Z1815 u100 100),(R (R u120 Z2910 120) u128 128),Z4160⟩,⟨Z1028,(R u57 Z2080 57),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1028⟩⟩,⟨⟨(R u65 Z70 65),(R u57 (R u27 Z1251 27) 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3825⟩,⟨(R u65 Z443 65),(R (R Z1577 u15 15) u32 32),(R u120 Z2684 120),Z4049⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),(R u121 Z2942 121),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1062 85),Z2170,Z3328,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1338 u122 122),Z2547,Z3917⟩,⟨(R u27 (R u12 Z520 12) 27),(R (R u96 (R Z1657 u80 80) 96) u128 128),Z2771,Z4101⟩,⟨Z927,(R u101 Z1938 101),(R (R Z3100 u122 122) u128 128),Z927⟩,⟨(R u85 Z1103 85),Z2255,Z3517,(R u85 Z1103 85)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u21 Z1449 21),Z2606,Z4005⟩,⟨Z618,(R u106 Z1756 106),(R u120 Z2837 120),Z4140⟩,⟨Z968,(R u101 Z1998 101),Z3155,Z968⟩,⟨(R u21 Z1143 21),(R (R Z2351 u14 14) u42 42),Z3632,(R u21 Z1143 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1166 85),Z2387,Z3665⟩,⟨(R u78 Z291 78),(R u85 Z1475 85),(R (R Z2618 u59 59) u179 179),Z4012⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1771 36),Z2850,Z4146⟩,⟨(R Z988 u91 91),(R u36 Z2022 36),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z988 u91 91)⟩⟩,⟨⟨(R u1 Z38 1),(R u96 Z1222 96),(R u79 Z2418 79),Z3767⟩,⟨(R Z401 u80 80),(R u96 Z1539 96),(R u36 Z2657 36),Z4033⟩,⟨(R (R u79 Z775 79) u80 80),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u57 Z2926 57),(R (R u79 Z775 79) u80 80)⟩,⟨Z1036,(R u121 (R u106 Z2100 106) 121),(R Z3260 u128 128),Z1036⟩⟩,⟨⟨(R u1 Z92 1),Z1288,(R (R Z2483 u80 80) u110 110),Z3900⟩,⟨(R u12 Z473 12),(R u96 (R u79 Z1589 79) 96),Z2700,Z4087⟩,⟨Z898,(R u101 (R Z1904 u69 69) 101),(R u121 Z3027 121),Z898⟩,⟨(R u85 Z1069 85),Z2201,Z3445,(R u85 Z1069 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u27 Z1358 27),(R (R Z2565 u58 58) u178 178),Z3989⟩,⟨(R u79 Z551 79),(R u37 (R u1 Z1677 1) 37),(R u120 Z2792 120),Z4127⟩,⟨Z933,(R u37 Z1961 37),(R u57 Z3106 57),Z933⟩,⟨(R u85 Z1109 85),(R u37 Z2281 37),Z3525,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1180,Z2399,Z3697⟩,⟨(R u79 Z331 79),Z1500,Z2641,Z4016⟩,⟨(R u78 Z705 78),Z1782,(R u120 Z2892 120),Z4151⟩,⟨(R (R Z1013 u28 28) u148 148),(R u120 Z2047 120),(R (R (R Z3205 u110 110) u122 122) u128 128),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z45 1),(R u120 (R u96 Z1226 96) 120),(R u79 Z2427 79),Z3816⟩,⟨Z406,(R u78 Z1543 78),(R u36 Z2667 36),Z4041⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z2935 121),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1041,(R u106 Z2145 106),Z3318,Z1041⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2487 u80 80) u110 110) u128 128),Z3908⟩,⟨(R u106 Z495 106),(R u96 Z1634 96),(R u37 (R u21 Z2720 21) 37),Z4092⟩,⟨Z906,(R u37 Z1908 37),(R u121 Z3039 121),Z906⟩,⟨(R u21 Z1077 21),Z2218,Z3489,(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2586,Z3997⟩,⟨(R u12 Z567 12),(R u101 (R u65 Z1703 65) 101),Z2804,Z4132⟩,⟨Z943,(R u101 Z1985 101),(R u57 Z3118 57),Z943⟩,⟨Z1129,(R u37 Z2290 37),Z3598,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1213 96),Z2409,Z3742⟩,⟨(R u79 Z343 79),(R (R Z1524 u14 14) u32 32),Z2645,Z4024⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),Z1811,(R (R u120 Z2906 120) u128 128),Z4157⟩,⟨Z1018,(R Z2059 u100 100),(R (R (R Z3210 u110 110) u122 122) u128 128),Z1018⟩⟩,⟨⟨(R u65 Z67 65),(R u57 (R u27 Z1239 27) 57),Z2439,Z3822⟩,⟨(R u65 Z434 65),Z1553,(R u120 Z2678 120),Z4045⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1879 37),(R u121 Z2939 121),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1057 21),(R (R u106 Z2167 106) u122 122),Z3323,(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1331,(R u121 Z2516 121),Z3913⟩,⟨Z512,(R (R u96 Z1654 96) u128 128),(R u101 (R u85 Z2746 85) 101),Z4098⟩,⟨Z923,(R u101 Z1932 101),Z3088,Z923⟩,⟨(R u21 Z1082 21),Z2222,Z3501,(R u21 Z1082 21)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u96 Z1438 96),(R Z2592 u122 122),Z4002⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u36 Z1728 36),(R Z2827 u56 56),Z4136⟩,⟨(R u27 Z954 27),(R u101 Z1995 101),(R u121 Z3143 121),(R u27 Z954 27)⟩,⟨(R u21 Z1140 21),(R Z2325 u110 110),Z3609,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 (R u96 Z1217 96) 120),Z2414,Z3753⟩,⟨Z373,Z1533,(R u36 Z2650 36),Z4028⟩,⟨(R (R u79 Z771 79) u80 80),(R u36 Z1819 36),(R (R u120 Z2911 120) u128 128),Z4161⟩,⟨Z1029,(R u57 Z2083 57),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1029⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u65 Z449 65),(R u96 (R u79 Z1582 79) 96),(R u120 Z2686 120),Z4083⟩,⟨Z883,(R u101 Z1891 101),(R u121 Z2943 121),Z883⟩,⟨(R u85 Z1064 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3385,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1339 u122 122),Z2548,Z3981⟩,⟨(R u12 Z521 12),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z2776 u56 56),Z4102⟩,⟨Z929,(R u101 Z1941 101),(R (R Z3101 u122 122) u128 128),Z929⟩,⟨(R u85 Z1104 85),(R u106 Z2261 106),Z3519,(R u85 Z1104 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u21 Z1452 21),Z2610,Z4006⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u106 Z1758 106),(R u120 Z2838 120),Z4141⟩,⟨Z969,(R u101 Z2000 101),Z3158,Z969⟩,⟨(R u21 Z1144 21),(R (R Z2354 u14 14) u42 42),Z3639,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1167 85),Z2388,Z3666⟩,⟨(R Z296 u69 69),(R u85 Z1490 85),(R (R Z2619 u59 59) u179 179),Z4013⟩,⟨(R u78 Z651 78),(R u36 Z1773 36),Z2858,Z4147⟩,⟨Z989,(R u36 Z2024 36),(R (R (R Z3180 u58 58) u64 64) u190 190),Z989⟩⟩,⟨⟨(R u1 Z39 1),(R u120 (R u96 Z1223 96) 120),(R u79 Z2421 79),Z3769⟩,⟨(R Z403 u80 80),(R u96 (R u78 Z1540 78) 96),(R u36 Z2661 36),Z4036⟩,⟨(R u12 Z795 12),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u57 Z2927 57),(R u12 Z795 12)⟩,⟨Z1037,(R u121 Z2102 121),(R Z3261 u128 128),Z1037⟩⟩,⟨⟨(R u1 Z102 1),Z1293,(R (R (R Z2484 u80 80) u110 110) u128 128),Z3901⟩,⟨(R (R Z484 u14 14) u42 42),(R u79 Z1595 79),(R u37 (R u21 Z2710 21) 37),Z4088⟩,⟨Z899,Z1905,(R u121 Z3028 121),Z899⟩,⟨(R u85 Z1073 85),Z2205,Z3470,(R u85 Z1073 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R Z2567 u58 58) u178 178),Z3990⟩,⟨(R u79 Z556 79),(R u37 (R u1 Z1678 1) 37),(R u120 Z2793 120),Z4128⟩,⟨Z934,(R u37 Z1969 37),(R u57 Z3111 57),Z934⟩,⟨(R u85 Z1111 85),(R u37 Z2284 37),Z3545,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1182,(R Z2404 u15 15),Z3701⟩,⟨(R u79 Z334 79),Z1507,Z2642,Z4017⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z1808,(R u120 Z2897 120),Z4152⟩,⟨(R (R Z1014 u28 28) u148 148),(R u120 Z2051 120),(R (R Z3206 u122 122) u128 128),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z63 65),(R u120 Z1227 120),(R u79 Z2428 79),Z3817⟩,⟨(R u1 Z408 1),Z1544,(R u120 Z2674 120),Z4042⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1873 37),(R u121 Z2936 121),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1046 21),(R u106 Z2158 106),Z3319,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2488,Z3910⟩,⟨(R u106 (R u78 Z503 78) 106),(R u96 Z1637 96),(R u101 (R u85 Z2736 85) 101),Z4093⟩,⟨Z908,(R u37 Z1910 37),Z3052,Z908⟩,⟨(R u21 Z1078 21),Z2219,Z3491,(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u96 Z1431 96),(R Z2588 u122 122),Z3998⟩,⟨(R u12 Z570 12),(R u101 (R u65 Z1704 65) 101),Z2806,Z4133⟩,⟨(R u27 Z944 27),(R u101 Z1986 101),(R u121 Z3132 121),(R u27 Z944 27)⟩,⟨(R u21 Z1130 21),(R u37 Z2291 37),Z3602,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1214,Z2411,Z3746⟩,⟨(R u79 Z344 79),(R u96 Z1527 96),Z2646,Z4025⟩,⟨(R u79 Z761 79),(R Z1813 u100 100),(R (R u120 Z2907 120) u128 128),Z4158⟩,⟨Z1020,Z2064,Z3211,Z1020⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),Z2444,Z3823⟩,⟨(R u65 Z437 65),(R u27 Z1566 27),(R u120 Z2680 120),Z4047⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1885 37),(R u121 Z2940 121),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3325,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1336 u122 122),Z2537,Z3915⟩,⟨(R u27 (R u12 Z515 12) 27),(R (R u96 (R Z1655 u80 80) 96) u128 128),Z2753,Z4099⟩,⟨Z924,(R u101 Z1934 101),Z3098,Z924⟩,⟨(R u21 Z1083 21),(R u106 Z2250 106),Z3503,(R u21 Z1083 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z1444 u76 76) u91 91),(R Z2593 u122 122),Z4003⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z1737 u42 42),(R Z2829 u56 56),Z4138⟩,⟨(R u27 Z956 27),(R u101 Z1996 101),(R u121 Z3144 121),(R u27 Z956 27)⟩,⟨(R u21 Z1141 21),Z2332,Z3610,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z1218 120),(R u79 Z2415 79),Z3755⟩,⟨(R Z378 u136 136),(R u78 Z1536 78),Z2651,Z4029⟩,⟨(R (R u79 Z772 79) u80 80),(R u36 Z1822 36),(R u57 Z2923 57),Z4165⟩,⟨Z1031,(R Z2086 u42 42),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1031⟩⟩,⟨⟨Z87,(R u121 Z1271 121),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3866⟩,⟨Z455,(R u96 Z1583 96),Z2688,Z4084⟩,⟨Z894,(R u101 Z1892 101),(R u121 Z2944 121),Z894⟩,⟨(R u85 Z1065 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3412,(R u85 Z1065 85)⟩⟩,⟨⟨Z139,(R Z1340 u122 122),Z2560,Z3982⟩,⟨(R u27 (R u12 Z522 12) 27),Z1659,(R Z2777 u56 56),Z4124⟩,⟨Z930,Z1958,(R Z3102 u122 122),Z930⟩,⟨(R u85 Z1106 85),(R (R Z2274 u76 76) u100 100),Z3521,(R u85 Z1106 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u21 Z1456 21),Z2613,Z4007⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1761 u100 100),(R u120 Z2839 120),Z4142⟩,⟨Z972,Z2009,Z3166,Z972⟩,⟨(R Z1154 u151 151),Z2382,Z3641,(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u85 Z1168 85),Z2390,Z3668⟩,⟨Z300,(R u85 Z1493 85),Z2630,Z4014⟩,⟨(R u78 Z654 78),(R u36 Z1774 36),(R u120 Z2888 120),Z4148⟩,⟨Z992,(R u36 Z2029 36),(R (R (R Z3181 u58 58) u64 64) u190 190),Z992⟩⟩,⟨⟨(R u1 Z43 1),(R u120 Z1224 120),(R u79 Z2424 79),Z3810⟩,⟨(R Z404 u80 80),(R u96 Z1541 96),Z2662,Z4037⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u57 Z2928 57),(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨Z1038,(R u121 Z2106 121),(R Z3262 u128 128),Z1038⟩⟩,⟨⟨(R u1 Z103 1),Z1305,(R (R (R Z2485 u80 80) u110 110) u128 128),Z3904⟩,⟨(R u78 Z491 78),(R u79 Z1599 79),(R u37 (R u21 Z2716 21) 37),Z4089⟩,⟨Z901,(R u37 Z1906 37),(R u121 Z3036 121),Z901⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2206,Z3473,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2577,Z3991⟩,⟨(R (R Z562 u76 76) u91 91),(R u101 (R u65 Z1692 65) 101),(R u120 Z2794 120),Z4130⟩,⟨Z936,(R u37 Z1970 37),(R u57 Z3112 57),Z936⟩,⟨(R u85 Z1112 85),(R u37 Z2285 37),Z3546,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1206 u32 32) u56 56),(R Z2406 u15 15),Z3703⟩,⟨(R u79 Z335 79),Z1518,Z2643,Z4020⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z1809,(R u120 Z2898 120),Z4153⟩,⟨(R (R Z1015 u28 28) u148 148),(R u120 Z2053 120),(R (R (R Z3207 u110 110) u122 122) u128 128),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z64 65),(R u120 (R u96 Z1228 96) 120),Z2435,Z3820⟩,⟨(R u1 Z415 1),(R u78 Z1545 78),Z2675,Z4043⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1875 37),(R u121 Z2937 121),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1050 21),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3321,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2490 57),Z3911⟩,⟨(R u106 (R u78 Z504 78) 106),(R u96 Z1643 96),(R u101 (R u85 Z2742 85) 101),Z4094⟩,⟨Z920,(R u37 Z1911 37),Z3086,Z920⟩,⟨(R u21 Z1080 21),Z2220,Z3495,(R u21 Z1080 21)⟩⟩,⟨⟨Z173,(R u96 Z1433 96),(R Z2589 u122 122),Z4000⟩,⟨(R u12 Z576 12),Z1712,Z2823,Z4134⟩,⟨(R u27 Z945 27),(R u101 Z1987 101),(R u121 Z3137 121),(R u27 Z945 27)⟩,⟨(R u21 Z1131 21),(R u101 Z2316 101),Z3604,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z1215 120),(R u79 Z2412 79),Z3749⟩,⟨(R Z349 u69 69),(R u96 (R u78 Z1529 78) 96),Z2647,Z4026⟩,⟨(R u79 Z765 79),(R Z1814 u100 100),(R (R u120 Z2909 120) u128 128),Z4159⟩,⟨Z1022,(R u57 Z2076 57),Z3231,Z1022⟩⟩,⟨⟨(R u65 Z69 65),(R u57 (R u27 Z1248 27) 57),Z2450,Z3824⟩,⟨(R u65 Z440 65),(R u27 Z1571 27),Z2682,Z4048⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1060 85),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3327,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1337 u122 122),Z2541,Z3916⟩,⟨(R u12 Z516 12),(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2770,Z4100⟩,⟨Z925,(R u101 Z1937 101),(R (R Z3099 u122 122) u128 128),Z925⟩,⟨(R u21 Z1085 21),(R u106 Z2252 106),Z3505,(R u21 Z1085 21)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1447,Z2594,Z4004⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u106 Z1755 106),(R Z2830 u56 56),Z4139⟩,⟨Z959,(R u101 Z1997 101),(R u121 Z3150 121),Z959⟩,⟨(R u21 Z1142 21),Z2343,Z3613,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1219 96),Z2416,Z3756⟩,⟨(R Z379 u136 136),(R u96 Z1537 96),(R u36 Z2655 36),Z4031⟩,⟨(R (R u79 Z773 79) u80 80),(R u36 Z1825 36),(R u57 Z2924 57),Z4166⟩,⟨Z1033,(R u121 (R u106 Z2093 106) 121),(R Z3258 u128 128),Z1033⟩⟩,⟨⟨Z88,(R u121 Z1280 121),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3868⟩,⟨Z459,(R u96 (R u79 Z1587 79) 96),(R u120 Z2691 120),Z4085⟩,⟨Z896,(R u101 Z1896 101),(R (R u121 Z2945 121) u122 122),Z896⟩,⟨(R u85 Z1066 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3415,(R u85 Z1066 85)⟩⟩,⟨⟨Z141,(R u27 Z1353 27),(R (R Z2562 u58 58) u178 178),Z3983⟩,⟨(R u27 Z528 27),(R u37 (R u1 Z1666 1) 37),(R u120 Z2790 120),Z4125⟩,⟨Z931,(R u37 Z1959 37),(R (R Z3104 u122 122) u128 128),Z931⟩,⟨(R u85 Z1107 85),Z2276,Z3522,(R u85 Z1107 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u21 Z1461 21),(R (R Z2615 u59 59) u179 179),Z4008⟩,⟨(R u79 (R u78 Z645 78) 79),Z1765,(R u120 Z2840 120),Z4143⟩,⟨Z981,Z2011,Z3168,Z981⟩,⟨(R u85 Z1156 85),Z2383,Z3661,(R u85 Z1156 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
