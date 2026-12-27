import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2507005 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094042145) (lf 132506789224625) (lf 57349)) (node (lf 1269901) (lf 6376005711) (lf 141303956250849) (lf 1269901)) (node (lf 8560118005452542083208) (lf 8255168603) (lf 100065222246416) (lf 8560118005452542083208)) (node (lf 797232803100295312) (lf 1062977070778040516) (lf 117659958689846) (lf 797232803100295312))) (node (node (lf 4765048839) (lf 6778691653) (lf 2056419) (lf 4765048839)) (node (lf 303139) (lf 6510223439) (lf 3277079) (lf 303139)) (node (lf 1417261) (lf 16980353243) (lf 15033679968) (lf 1417261)) (node (lf 1499191) (lf 136355080077480) (lf 1925315) (lf 1499191))) (node (node (lf 11342585993) (lf 5436399685) (lf 1121531562716496056) (lf 11342585993)) (node (lf 94569275629730) (lf 132505178579089) (lf 3326251) (lf 94569275629730)) (node (lf 7449485359) (lf 123710025162911) (lf 15302156388) (lf 7449485359)) (node (lf 136351858475176) (lf 68727060930605) (lf 14362173526) (lf 136351858475176))) (node (node (lf 936845489248256136) (lf 1925339) (lf 68726725247036) (lf 936845489248256136)) (node (lf 819750800968704162) (lf 47834259308566) (lf 3293533) (lf 819750800968704162)) (node (lf 7583703087) (lf 9445746397716005191888) (lf 131952670539816) (lf 7583703087)) (node (lf 16980091067) (lf 925807) (lf 16643981419) (lf 16980091067)))) (node (node (node (lf 1335431) (lf 4026925088) (lf 9445818464107209818288) (lf 1335431)) (node (lf 14832328845) (lf 5302181903) (lf 141303889133792) (lf 14832328845)) (node (lf 483373) (lf 53332555817045) (lf 123154966773776) (lf 483373)) (node (lf 3691421747) (lf 1062977070777794724) (lf 15772074038) (lf 3691421747))) (node (node (lf 11208351879) (lf 55531042021381) (lf 1859763) (lf 11208351879)) (node (lf 1368227) (lf 7583965261) (lf 3326241) (lf 1368227)) (node (lf 7315234853) (lf 16980353229) (lf 16107421808) (lf 7315234853)) (node (lf 34088551858198) (lf 909419) (lf 16644595832) (lf 34088551858198))) (node (node (lf 96216999387271) (lf 5369266184) (lf 8389615707) (lf 96216999387271)) (node (lf 25841275035655) (lf 6107603027) (lf 3350935) (lf 25841275035655)) (node (lf 7449600047) (lf 1008928926708973774) (lf 16644333688) (lf 7449600047)) (node (lf 12819341499) (lf 110016824881924623630434348) (lf 138552827412566) (lf 12819341499))) (node (node (lf 47832446984199) (lf 7315529805) (lf 1139548160517701820) (lf 47832446984199)) (node (lf 26391030841380) (lf 1108007568621101266) (lf 3178861) (lf 26391030841380)) (node (lf 3288670225) (lf 1153045214564909264) (lf 1597492) (lf 3288670225)) (node (lf 4228309039) (lf 909391) (lf 136355548954736) (lf 4228309039)))) (node (node (node (lf 4630585349) (lf 680003) (lf 811091) (lf 4630585349)) (node (lf 122608365592731) (lf 14027448519) (lf 3227907) (lf 122608365592731)) (node (lf 1532077) (lf 68725987057749) (lf 138548129792016) (lf 1532077)) (node (lf 3691405331) (lf 7382777894) (lf 688195) (lf 3691405331))) (node (node (lf 1122313) (lf 5839118407) (lf 16577650871) (lf 1122313)) (node (lf 29140078370853) (lf 6510223377) (lf 3326245) (lf 29140078370853)) (node (lf 15906250925) (lf 6510338135) (lf 426019) (lf 15906250925)) (node (lf 1107989974287311026) (lf 1958123) (lf 15301640276) (lf 1107989974287311026))) (node (node (lf 927837191354310790) (lf 1695949) (lf 16980599003) (lf 927837191354310790)) (node (lf 2751782919) (lf 50583239802948) (lf 3195211) (lf 2751782919)) (node (lf 11745419407) (lf 53332690051105) (lf 11274838056) (lf 11745419407)) (node (lf 4094124085) (lf 132507057823917) (lf 131956428636256) (lf 4094124085))) (node (node (lf 1777801) (lf 14027432133) (lf 8188182622) (lf 1777801)) (node (lf 97318121824421) (lf 136904298930391) (lf 3285391) (lf 97318121824421)) (node (lf 91882494582086001678942224) (lf 1876069) (lf 15301640244) (lf 91882494582086001678942224)) (node (lf 4228309039) (lf 1974385) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 2617319431) (lf 1728707) (lf 2056439) (lf 2617319431)) (node (lf 122058542669978) (lf 16040714439) (lf 3326211) (lf 122058542669978)) (node (lf 1925295) (lf 12839492374438441861196) (lf 12215107638) (lf 1925295)) (node (lf 4026966066) (lf 132506789388457) (lf 15033983072) (lf 4026966066))) (node (node (lf 9740061023700435124228) (lf 5839118407) (lf 141303956185273) (lf 9740061023700435124228)) (node (lf 55528894275589) (lf 123709085573265) (lf 3195179) (lf 55528894275589)) (node (lf 15906349229) (lf 12913153249393756520526) (lf 1597603) (lf 15906349229)) (node (lf 12416639145) (lf 68727060930661) (lf 16643981396) (lf 12416639145))) (node (node (lf 2951695242168969052168) (lf 1695939) (lf 68726792364093) (lf 2951695242168969052168)) (node (lf 88858040197222780681601030) (lf 1761367) (lf 3342667) (lf 88858040197222780681601030)) (node (lf 8781505959783715618958) (lf 53332622835744) (lf 123156577386536) (lf 8781505959783715618958)) (node (lf 8389107765) (lf 139104127590573) (lf 15772450916) (lf 8389107765))) (node (node (lf 14698143899) (lf 15906480325) (lf 67077592039486) (lf 14698143899)) (node (lf 128105521225897) (lf 136354476007638) (lf 10604380176) (lf 128105521225897)) (node (lf 97318390276241) (lf 59380406698020) (lf 16643981364) (lf 97318390276241)) (node (lf 105015844192430) (lf 62129789599792) (lf 105015844192430) (lf 105015844192430))))) (node (node (node (node (lf 155653) (lf 4161241136) (lf 9445818464107210014928) (lf 155653)) (node (lf 1548443) (lf 7449747535) (lf 141304157634800) (lf 1548443)) (node (lf 8560118009301034123400) (lf 14967070875) (lf 13087408144) (lf 8560118009301034123400)) (node (lf 1080961229026328744) (lf 1062977070778040484) (lf 123157516910646) (lf 1080961229026328744))) (node (node (lf 9597689991) (lf 5704818693) (lf 2056403) (lf 9597689991)) (node (lf 319523) (lf 7583965263) (lf 3293463) (lf 319523)) (node (lf 3288703013) (lf 139103322218701) (lf 15302115428) (lf 3288703013)) (node (lf 30239992635415) (lf 136355549880488) (lf 16107044931) (lf 30239992635415))) (node (node (lf 11611021453) (lf 5369282628) (lf 1153058409375531192) (lf 11611021453)) (node (lf 125355869642914) (lf 132506252353681) (lf 3178801) (lf 125355869642914)) (node (lf 4228243495) (lf 123710025097375) (lf 1335403) (lf 4228243495)) (node (lf 4228358203) (lf 68726792429645) (lf 15772336214) (lf 4228358203))) (node (node (lf 936845489248239752) (lf 1053962173398220994) (lf 1153060609606910172) (lf 936845489248239752)) (node (lf 783718705347707014) (lf 51682885550102) (lf 3211615) (lf 783718705347707014)) (node (lf 3288703017) (lf 1013431976714764496) (lf 138549740404776) (lf 3288703017)) (node (lf 16980091053) (lf 7584210991) (lf 16644923512) (lf 16980091053)))) (node (node (node (lf 1597575) (lf 1597507) (lf 1007715) (lf 1597575)) (node (lf 14832607387) (lf 7449862223) (lf 3162371) (lf 14832607387)) (node (lf 10994736881380318609442) (lf 68725987057755) (lf 15771762704) (lf 10994736881380318609442)) (node (lf 3959857203) (lf 7449894951) (lf 131953610063926) (lf 3959857203))) (node (node (lf 13355835527) (lf 97926681115943859833552900) (lf 1728691) (lf 13355835527)) (node (lf 1466531) (lf 62128917192781) (lf 3178789) (lf 1466531)) (node (lf 7315365933) (lf 1826911) (lf 16644292728) (lf 7315365933)) (node (lf 30239925518358) (lf 876643) (lf 16913031292) (lf 30239925518358))) (node (node (lf 96217938927759) (lf 647245) (lf 8389615675) (lf 96217938927759)) (node (lf 3154452519) (lf 5704933395) (lf 3227973) (lf 3154452519)) (node (lf 11879702695) (lf 1008928926708908190) (lf 16912769148) (lf 11879702695)) (node (lf 12819325083) (lf 110016824868412175078228012) (lf 125359358771296) (lf 12819325083))) (node (node (lf 1252030384766599174) (lf 6241755205) (lf 1153060608667254972) (lf 1252030384766599174)) (node (lf 22542538801160) (lf 1108004270019068102) (lf 3244397) (lf 22542538801160)) (node (lf 7583703081) (lf 1153045214430691536) (lf 688180) (lf 7583703081)) (node (lf 516151) (lf 909359) (lf 138554572243056) (lf 516151)))) (node (node (node (lf 4630814725) (lf 811075) (lf 811059) (lf 4630814725)) (node (lf 122608365592719) (lf 14966989007) (lf 3252619) (lf 122608365592719)) (node (lf 1925293) (lf 68725987057741) (lf 1335454) (lf 1925293)) (node (lf 92484965266054652776169490) (lf 6577242150) (lf 1597524) (lf 92484965266054652776169490))) (node (node (lf 2751537159) (lf 647239) (lf 2039929) (lf 2751537159)) (node (lf 29139809902597) (lf 7583965201) (lf 3211559) (lf 29139809902597)) (node (lf 12684992677) (lf 6510338127) (lf 1335348) (lf 12684992677)) (node (lf 1107986675685277862) (lf 1925347) (lf 876628) (lf 1107986675685277862))) (node (node (lf 1187857) (lf 1679555) (lf 16980598971) (lf 1187857)) (node (lf 3691372583) (lf 6174711890) (lf 3244363) (lf 3691372583)) (node (lf 12819226767) (lf 53332689952801) (lf 13087604776) (lf 12819226767)) (node (lf 8389107771) (lf 139104396091597) (lf 136354475212896) (lf 8389107771))) (node (node (lf 1777849) (lf 14832771277) (lf 8188182590) (lf 1777849)) (node (lf 101716705222823) (lf 15101272279) (lf 3252619) (lf 101716705222823)) (node (lf 97318524493969) (lf 59930162520101) (lf 876596) (lf 97318524493969)) (node (lf 105015911309471) (lf 62129856946225) (lf 105015911309471) (lf 105015911309471)))) (node (node (node (lf 4764803079) (lf 1859779) (lf 2023651) (lf 4764803079)) (node (lf 122058542669966) (lf 13893165199) (lf 3350935) (lf 122058542669966)) (node (lf 1532067) (lf 12839492372788973043788) (lf 1597598) (lf 1532067)) (node (lf 3557179428) (lf 136904835899561) (lf 15302418532) (lf 3557179428))) (node (node (lf 9731907719) (lf 118211393151111) (lf 1153058410315186392) (lf 9731907719)) (node (lf 88255274378863047984037892) (lf 132505178595473) (lf 3244331) (lf 88255274378863047984037892)) (node (lf 1433647) (lf 123710025195735) (lf 1335380) (lf 1433647)) (node (lf 136901614297257) (lf 62129722662989) (lf 16912449620) (lf 136901614297257))) (node (node (lf 792713258540826760) (lf 1794255) (lf 68727664902236) (lf 792713258540826760)) (node (lf 100617059377319) (lf 52232641470487) (lf 3178833) (lf 100617059377319)) (node (lf 1450033) (lf 53332488618016) (lf 125355600674856) (lf 1450033)) (node (lf 8389107757) (lf 139104127393965) (lf 131956697071716) (lf 8389107757))) (node (node (lf 14698373275) (lf 15906611405) (lf 141304224751857) (lf 14698373275)) (node (lf 6789194545579406164104) (lf 1794139) (lf 10939924496) (lf 6789194545579406164104)) (node (lf 132503030833321) (lf 55531914428452) (lf 16912449588) (lf 132503030833321)) (node (lf 105015844126878) (lf 62129655382064) (lf 105015844126878) (lf 105015844126878))))) (node (node (node (node (lf 155655) (lf 4161241120) (lf 9445818464107210014896) (lf 155655)) (node (lf 1810587) (lf 6375989319) (lf 141304157634784) (lf 1810587)) (node (lf 8560118009301034107016) (lf 9224371956933029675162) (lf 9664364560) (lf 8560118009301034107016)) (node (lf 1080961229026328720) (lf 1044961022799544484) (lf 125356540198966) (lf 1080961229026328720))) (node (node (lf 11208302727) (lf 6778560517) (lf 2056371) (lf 11208302727)) (node (lf 417827) (lf 62128917192783) (lf 3326231) (lf 417827)) (node (lf 4094042157) (lf 15101305037) (lf 1294443) (lf 4094042157)) (node (lf 34638307581975) (lf 1925227) (lf 16107724912) (lf 34638307581975))) (node (node (lf 13758505101) (lf 4698177544) (lf 2056315) (lf 13758505101)) (node (lf 1368103) (lf 1728595) (lf 3309875) (lf 1368103)) (node (lf 7449468967) (lf 122610245099679) (lf 1925283) (lf 7449468967)) (node (lf 4094124083) (lf 68726792429613) (lf 131955757547606) (lf 4094124083))) (node (node (lf 3422740499) (lf 1679437) (lf 1153060609606910140) (lf 3422740499)) (node (lf 1384489) (lf 9076798002144061571270) (lf 3318163) (lf 1384489)) (node (lf 3288702993) (lf 1153045214564942040) (lf 12214255668) (lf 3288702993)) (node (lf 1564735) (lf 7584211023) (lf 16912449643) (lf 1564735)))) (node (node (node (lf 13020446854) (lf 565315) (lf 1007699) (lf 13020446854)) (node (lf 1810573) (lf 7449731087) (lf 3187075) (lf 1810573)) (node (lf 1433773) (lf 68725718605909) (lf 131951059927056) (lf 1433773)) (node (lf 3557187603) (lf 7449665575) (lf 136351656640566) (lf 3557187603))) (node (node (lf 13356032135) (lf 13691822274) (lf 16712130775) (lf 13356032135)) (node (lf 1859747) (lf 53331750395921) (lf 3227941) (lf 1859747)) (node (lf 11879686309) (lf 6510338139) (lf 16912728188) (lf 11879686309)) (node (lf 34088551759894) (lf 1007723) (lf 14362001492) (lf 34088551759894))) (node (node (lf 113810124972175) (lf 745551) (lf 1007707) (lf 113810124972175)) (node (lf 30239321546759) (lf 6107619411) (lf 3293509) (lf 30239321546759)) (node (lf 12819243183) (lf 1843297) (lf 11274715176) (lf 12819243183)) (node (lf 9224227824150620029082) (lf 139104396091621) (lf 15033262176) (lf 9224227824150620029082))) (node (node (lf 1252047976952643590) (lf 7315497029) (lf 8255299679) (lf 1252047976952643590)) (node (lf 26391030841352) (lf 1108007568621101254) (lf 3309933) (lf 26391030841352)) (node (lf 62125695639569) (lf 1859683) (lf 14362001460) (lf 62125695639569)) (node (lf 516143) (lf 132507191861423) (lf 138555109113976) (lf 516143)))) (node (node (node (lf 1105927) (lf 1614019) (lf 679987) (lf 1105927)) (node (lf 104464276209806) (lf 14027448463) (lf 3293443) (lf 104464276209806)) (node (lf 1433763) (lf 68725718556749) (lf 11275583528) (lf 1433763)) (node (lf 12550856883) (lf 7382548518) (lf 14362001475) (lf 12550856883))) (node (node (lf 2751537157) (lf 712775) (lf 141303956300009) (lf 2751537157)) (node (lf 55528894308389) (lf 101553901350691461298487312) (lf 3227943) (lf 55528894308389)) (node (lf 11611185293) (lf 6376087639) (lf 12215148598) (lf 11611185293)) (node (lf 1107989974287311014) (lf 2056427) (lf 1925204) (lf 1107989974287311014))) (node (node (lf 26940249612297) (lf 1794253) (lf 2072701) (lf 26940249612297)) (node (lf 3154436103) (lf 5704925252) (lf 3260747) (lf 3154436103)) (node (lf 16040583343) (lf 53332622934096) (lf 11274977320) (lf 16040583343)) (node (lf 68723570860085) (lf 139104396091565) (lf 138553498501216) (lf 68723570860085))) (node (node (lf 14497022088) (lf 15906513101) (lf 8188051518) (lf 14497022088)) (node (lf 97318121824393) (lf 16711885015) (lf 3187075) (lf 97318121824393)) (node (lf 132503030849705) (lf 59930162274341) (lf 1925172) (lf 132503030849705)) (node (lf 105015642808479) (lf 62129789829200) (lf 105015642808479) (lf 105015642808479)))) (node (node (node (lf 2617434119) (lf 1613893) (lf 2023635) (lf 2617434119)) (node (lf 6509830161) (lf 14966972559) (lf 3211529) (lf 6509830161)) (node (lf 1925307) (lf 139103322218715) (lf 1294420) (lf 1925307)) (node (lf 32988906012708) (lf 136905372803241) (lf 1925187) (lf 32988906012708))) (node (node (lf 92918464454791) (lf 963883583311200390) (lf 1153058410315186360) (lf 92918464454791)) (node (lf 88255274414894044026257412) (lf 132506252353741) (lf 3260715) (lf 88255274414894044026257412)) (node (lf 3288719399) (lf 123710025195679) (lf 14362632278) (lf 3288719399)) (node (lf 16711622839) (lf 62129722662957) (lf 123159664394326) (lf 16711622839))) (node (node (lf 936828446616682632) (lf 1925327) (lf 68727664902204) (lf 936828446616682632)) (node (lf 100616656707719) (lf 52232641372183) (lf 3178845) (lf 100616656707719)) (node (lf 3288719401) (lf 141302345490649) (lf 11275165736) (lf 3288719401)) (node (lf 68723570810925) (lf 8855504637150434525356) (lf 16107044971) (lf 68723570810925))) (node (node (lf 120409073901723) (lf 1695823) (lf 141304224751841) (lf 120409073901723)) (node (lf 8560118009301034123428) (lf 6376104027) (lf 92368640737296) (lf 8560118009301034123428)) (node (lf 132503030833297) (lf 59380406452260) (lf 13087719478) (lf 132503030833297)) (node (lf 4228358177) (lf 141303419314385) (lf 4228358177) (lf 4228358177))))) (node (node (node (node (lf 9518817198302440767492) (lf 4161142816) (lf 8892402629997261095088) (lf 9518817198302440767492)) (node (lf 12684845197) (lf 7449731143) (lf 141304157569248) (lf 12684845197)) (node (lf 385069) (lf 1810525) (lf 117657408552976) (lf 385069)) (node (lf 1466419) (lf 1062975421309026468) (lf 12214689846) (lf 1466419))) (node (node (lf 13355786375) (lf 55531042086981) (lf 1859795) (lf 13355786375)) (node (lf 1351843) (lf 6510223437) (lf 3244321) (lf 1351843)) (node (lf 7315267629) (lf 16980386013) (lf 1925278) (lf 7315267629)) (node (lf 34088551858214) (lf 893035) (lf 16643981379) (lf 34088551858214))) (node (node (lf 87420906365063) (lf 5369282568) (lf 1024123) (lf 87420906365063)) (node (lf 30239724216359) (lf 5839167571) (lf 3178813) (lf 30239724216359)) (node (lf 4228243471) (lf 122609976598687) (lf 16107462768) (lf 4228243471)) (node (lf 4228341811) (lf 110016382146554406048989228) (lf 136353804124246) (lf 4228341811))) (node (node (lf 47832446984211) (lf 6241787981) (lf 1153060609606779068) (lf 47832446984211)) (node (lf 22542605918217) (lf 999917878962176198) (lf 3342687) (lf 22542605918217)) (node (lf 7583703085) (lf 1153045214564942032) (lf 548916) (lf 7583703085)) (node (lf 516155) (lf 7584210991) (lf 16913358972) (lf 516155)))) (node (node (node (lf 2483101701) (lf 581699) (lf 1007667) (lf 2483101701)) (node (lf 120958896783500) (lf 4058707078566841466894) (lf 3195139) (lf 120958896783500)) (node (lf 1417379) (lf 53332555767885) (lf 136349106503696) (lf 1417379)) (node (lf 3959873587) (lf 7382777926) (lf 138550679928886) (lf 3959873587))) (node (node (lf 891803995215036551) (lf 1630279) (lf 16712130743) (lf 891803995215036551)) (node (lf 1351717) (lf 7584096337) (lf 3309861) (lf 1351717)) (node (lf 12685025453) (lf 53332690001999) (lf 11275624488) (lf 12685025453)) (node (lf 855785096552530086) (lf 1941739) (lf 15033172052) (lf 855785096552530086))) (node (node (lf 927837190414786694) (lf 12175328519692063703106) (lf 1007675) (lf 927837190414786694)) (node (lf 3691323431) (lf 14698602707) (lf 3162443) (lf 3691323431)) (node (lf 12819226791) (lf 53332690051153) (lf 100066832859176) (lf 12819226791)) (node (lf 1548349) (lf 132507057823949) (lf 15772418144) (lf 1548349))) (node (node (lf 1515657) (lf 7315628109) (lf 7449862207) (lf 1515657)) (node (lf 26391030824968) (lf 1108007568553951430) (lf 3342701) (lf 26391030824968)) (node (lf 7583703057) (lf 827491) (lf 15033172020) (lf 7583703057)) (node (lf 4228341815) (lf 131407344681134) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 1543577607) (lf 1630403) (lf 67076786634802) (lf 1543577607)) (node (lf 122056462254222) (lf 14966972615) (lf 3318163) (lf 122056462254222)) (node (lf 1532079) (lf 12839366271999406669900) (lf 1294388) (lf 1532079)) (node (lf 32988906012708) (lf 136905372803301) (lf 14362894422) (lf 32988906012708))) (node (node (lf 2751602697) (lf 581639) (lf 141303956185305) (lf 2751602697)) (node (lf 55528894341157) (lf 132506252353743) (lf 3162411) (lf 55528894341157)) (node (lf 15906218149) (lf 6376054863) (lf 1335363) (lf 15906218149)) (node (lf 1107989974220161190) (lf 1941613) (lf 16107044948) (lf 1107989974220161190))) (node (node (lf 44533509529617) (lf 1925325) (lf 68727732019293) (lf 44533509529617)) (node (lf 3691307015) (lf 6174711876) (lf 3293515) (lf 3691307015)) (node (lf 16040452239) (lf 53332622934048) (lf 117659019165736) (lf 16040452239)) (node (lf 4094074925) (lf 139104127590605) (lf 15301697636) (lf 4094074925))) (node (node (lf 12550660251) (lf 14832738501) (lf 7382745150) (lf 12550660251)) (node (lf 128104984289447) (lf 16711950553) (lf 3219847) (lf 128104984289447)) (node (lf 132503030849681) (lf 59380406698052) (lf 16107044916) (lf 132503030849681)) (node (lf 860289795624386718) (lf 62129789829168) (lf 860289795624386718) (lf 860289795624386718)))) (node (node (node (lf 4764917767) (lf 5704884293) (lf 2023603) (lf 4764917767)) (node (lf 158336117121040) (lf 1712209) (lf 3211543) (lf 158336117121040)) (node (lf 1053944579064430754) (lf 15101305051) (lf 14362591318) (lf 1053944579064430754)) (node (lf 4026966052) (lf 131957033566376) (lf 1597547) (lf 4026966052))) (node (node (lf 11342520455) (lf 113263053914246) (lf 1153058410315055288) (lf 11342520455)) (node (lf 125905692598437) (lf 123709085556881) (lf 3309867) (lf 125905692598437)) (node (lf 4228259887) (lf 123710025162959) (lf 15033720928) (lf 4228259887)) (node (lf 16711622825) (lf 68727060930637) (lf 125358687682646) (lf 16711622825))) (node (node (lf 936845489248256140) (lf 1794243) (lf 68727664771132) (lf 936845489248256140)) (node (lf 100617059360903) (lf 51682885648454) (lf 3277149) (lf 100617059360903)) (node (lf 3288719377) (lf 141302345474265) (lf 15771959336) (lf 3288719377)) (node (lf 11658900734477227950124) (lf 1957999) (lf 16108052592) (lf 11658900734477227950124))) (node (node (lf 119859250970779) (lf 5436465223) (lf 141304224686305) (lf 119859250970779)) (node (lf 8560081976655523119240) (lf 6376087635) (lf 9664102416) (lf 8560081976655523119240)) (node (lf 132503030800529) (lf 130307766132901) (lf 12214501430) (lf 132503030800529)) (node (lf 4228259873) (lf 141303419314353) (lf 4228259873) (lf 4228259873))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6d22f7c23505bd 0x11d20d7c1af083e 0x103423a41b5888e 0x17c61f08472883f) (w 0x98a2f9c40f0351 0x6a22fac343067a 0x107417645f78312 0x102c23c42e785ce)) (q (w 0x15ec1e6857085db 0xf342d844798aee 0x118a2fcc5b70b76 0xdbc1c745fb8832) (w 0xbb6176838e8bfb 0xdea2ffc4f709a1 0xf341c046018822 0x181622384708c07))) (q (q (w 0x11c2303c34105d1 0xb52304c2df081a 0x111c239460b858e 0x15340df85788c1b) (w 0x183e0f584748af3 0x127c0354611888e 0x18560c4819a8c27 0xf342354617801e)) (q (w 0x125e24b84a28c33 0x93c25f84e509ad 0x3740d944a38216 0xa2414686088c37) (w 0x42c24d84c08513 0x130606e81ae851b 0x11da304c41306f5 0x6e42b2461d87c2)))) (q (q (q (w 0x126c252461f8a9a 0x15242d4800c894b 0xca41e9846a8b53 0x188e1a082e68c43) (w 0x6ca312c44d08e9 0x11d2313c41d0856 0xd0428a4629881e 0x18b620a82d48c57)) (q (w 0xfba25fc4bf0215 0x146c00642998532 0x10c40d945138a26 0x146e05480ab0a6a) (w 0x117a317c1890331 0x111c22e4631888e 0x18d60de85648c67 0xd2231bc1eb034d))) (q (q (w 0x25414b83038606 0xcc416f46398136 0x18f620a81988c77 0xcc431b840f0c1d) (w 0x190627984908c7f 0x134a321c0070976 0x190612780070c82 0xc12322c189032d)) (q (w 0xe0a323c0790642 0x6240d3464987ae 0x7840f1811e8c97 0x193605a837a83c3) (w 0x26c04b81cb03f1 0x126624d84988397 0x3a224dc41106ed 0xb1c16f464f816a))))) (q (q (q (q (w 0x194e223845a8ca3 0x66a32ac1eb0c95 0xee42c54657815e 0xf0422e46598b0a) (w 0x197611082d68cb7 0x1a32fc22105a1 0xb4a248c4930922 0x10541694493858e)) (q (w 0x117a331c19b0cc3 0x912332c44703b2 0x1dc04c46678442 0x19ae11085708cd3) (w 0x116a336c2210b09 0x794239466f84da 0x19ce03b808e8ce3 0xd6a321c6430215))) (q (q (w 0x103c0cc46758562 0x12ee25d810a8cef 0x117a269c4d3049d 0x90a33cc2d1081a) (w 0x18b40cd467b8442 0x19fe1ec83828cfb 0xb42340c6290c6d 0x122c0034683861e)) (q (w 0xb1c31d448b891a 0x8f610b823c891b 0x1102342c17d00bd 0x17fc271468785ea) (w 0x5a410445ff849e 0x1a2e14883628d13 0x1a360cd841306f1 0x182347c30706cd)))) (q (q (q (w 0xf8423846918096 0x43408881fa8d27 0x1a5610e838683f7 0x128a34bc02d0365) (w 0xe4a34cc3e907d6 0x53c071469b8822 0x1a7621586270362 0xe3a34fc02500e9)) (q (w 0xf841fb46a187c2 0x1a96205838e8d47 0x15a42ba85f50a2d 0x1a9e1a083688beb) (w 0x1aa615b833f06d1 0x1172355c32506d5 0x12c0ac46ad8772 0xb8e11a82e28d5f))) (q (q (w 0x11920e6c0770399 0x11942f346b1879a 0x1ad61f085b68d67 0xdaa35bc23505c1) (w 0x126400346b984ea 0x1aee01b82488933 0xfe235ec04b0135 0xe4235fc2b307c2)) (q (w 0x7940d746c186de 0x1432362c0c50d87 0x26a363c16b02d2 0x1b260fa81af02a2) (w 0x8d4365c36f0725 0x1b3e11a83948d9b 0x1b46012802900b5 0xe0a369c1a10a35)))))) (q (q (q (q (q (w 0x10841c346d58262 0x38236cc4630daf 0xec41f740e18152 0x8fe10b823e87df) (w 0x38a116c2150459 0xebc1ee40e38152 0x30605380c087bb 0xa62061c0a70185)) (q (w 0xe9c1e542998762 0xf261d383c88797 0x3621e3c3a7078d 0x2940c940a38146) (w 0x64e106822a81b3 0x2f205dc0a10175 0x107434e40bd8142 0xa2619b82888457))) (q (q (w 0x1a20ec3a90d31 0x123c0034495892a 0x123e25b810a800f 0x42a25bc4b90215) (w 0x131406c410b897a 0x12e6267824e81b3 0x93a25ec4d1049d 0x135c12744c589aa)) (q (w 0x93e26c824e899f 0x12e2247c4f5091d 0x13dc00344b989ea 0x12de27b84b6800f) (w 0x12b225ec4f70979 0x13cc25a44ad89e6 0x132e27984ca896b 0x1312085c4f10215)))) (q (q (q (w 0x139426644c589e2 0x134627284e0899b 0x133a24ac4e50929 0x132425844cf89ca) (w 0x12a626484a88963 0x32264c5a10019 0x864006425984b2 0x85610a800c8433)) (q (w 0x3226ac59f0019 0x85c006420b8416 0x86e10d800c842f 0x32129c2530019) (w 0x154c006425f84be 0x13662cd800c89af 0x32270c5930019 0x169400644e58b56))) (q (q (w 0x13ce2cb800c89e3 0x3227ac57d0019 0x15a400644f78b32 0x36281800c8aa7) (w 0x98a281c53904c5 0x1514281400b8016 0x13262a284c884c7 0x82a26ac54309a9)) (q (w 0x2b410d420b8a6e 0x135e29784d68437 0x138226cc54109b1 0x152c27244e18a76) (w 0x13c62a384f089cb 0x13d2279c53d09e5 0x14fc27b44f58a6a 0x140e299855289ef))))) (q (q (q (q (w 0x1a32006c4fb0019 0x18240cb44fb816a 0x190a2a2c0b50a73 0x2cc2a9c18d0316) (w 0x16a22b4c19f0332 0x100a2bec5e30016 0x119a1e7c3cf057a 0x6121eec3dd0272)) (q (w 0x4b40614593829a 0x16661f085768b2f 0x166e31380dd0431 0x65a1eec3dd08c5) (w 0x1ab4207859f816a 0x5340a9805a8b43 0xb2c16486408b4b 0x182615782488b57))) (q (q (w 0xe42320c62d0331 0x190e1b783e1019e 0x93a312c32d0c49 0x11a2152c2a50556) (w 0xeec1fa468d884a 0x1a7621182ea8d33 0x77a36dc0cf0d81 0xfda0efc48f098e)) (q (w 0x191a263c3a70752 0x191e2288345059e 0xf2e26784ed0795 0xb4236ec1910351) (w 0xcb41ab46df8612 0x10540d446e18612 0x12e426e831a8dc7 0x11d2373c2fd0dcb)))) (q (q (q (w 0x1ba617484450656 0x1bae1a383450af9 0xfea376c36f0d41 0x69a1bac0ef06ea) (w 0x10c02d46ef881e 0xaac1ad46f1808e 0xeb422e85e48de7 0x111c35646f5874e)) (q (w 0x1bde1d6845a8d5b 0x194a37cc44b08bd 0x50423946fb8772 0x50423b46fd827e) (w 0x13a41e446ff827e 0x1bf2380c3a70972 0x1bbe09f813d0dde 0x1aba26dc4b909b5))) (q (q (w 0x104c1c946af83ea 0x1bde1d386f68e07 0x1be2382c12508c1 0x7c1c9470783a6) (w 0x1c261b78378803f 0x1c2e142828b071d 0xdda00fc01d003d 0x9bc1be470d86de)) (q (w 0xea4238437d84d6 0x113c23a470f875a 0xdda389c1e70e23 0xa0c238471584de) (w 0x81238bc33306b2 0xdcc20b471983ce 0x49c382437388ae 0x1c160f6820688af))))))) (q (q (q (q (q (q (w 0xb9a38dc1e508e9 0x11d238ec22f0656 0x113c239471f8666 0x226044805e8e43) (w 0x1c8e02682bb00bd 0x1c9626784ed078d 0x12fa38cc1d30e31 0x13ca393c15d02c6)) (q (w 0x128a394c5c30016 0xb24168472b8e26 0xca4190857c8e5b 0x1cc622984688e5f) (w 0xb42399c36f06f5 0x79420f4735858a 0x32606480ec8e6f 0x1ce6199832d099d))) (q (q (w 0xd5a36fc2c90dbd 0xab41ad473b8622 0x1cf61588358855b 0x17c239fc3110b1d) (w 0x12c02f4741888e 0x11c02d474382ee 0x1d1e38583588e8b 0x7a60f480d3034d)) (q (w 0xe3a3a4c0d70355 0x1d1c13fc28304fe 0x1d2e0ec845c8e8f 0x1d3621682f5087d) (w 0x1d3e24784e9078d 0x13a3a8c3e107e9 0x13e04c809702a6 0x10fa0a9c3e10c09)))) (q (q (q (w 0x23402e475388fa 0x1d561dc83f6811b 0x118a3abc47f0805 0x10bc3a9475988fe) (w 0xf34231475b85ee 0x181e17986068ebb 0xd623afc3b706ed 0x11ec21f4761855e)) (q (w 0x1d9631382ea8ec7 0x17ba3b3c03b00e9 0x6bc062869b8d36 0x1da611a81b503ca) (w 0x10f2246c2350919 0x10223b5c47b072e 0x11c23b6c3b7053e 0xa24147476f87ca))) (q (q (w 0xa3e1f282310513 0x1dc61e685fb0ed5 0xdea3b9c235048d 0x126c16a47758442) (w 0x76c22b82088937 0xbf417f82d288af 0x1dde0f581a885ff 0xd8a2d0c1d90b41)) (q (w 0xcfc3454779853e 0xa5614a809a8d17 0x80a3bdc1370181 0x5a4103477d83d6) (w 0x1e0611d82e68eff 0x17c23c1c03f00e9 0x6243bb478583d6 0x1e2622387848f0f))))) (q (q (q (q (w 0x84e109820f0d41 0x1644106821105a9 0x18fe067863e8d43 0x1e2e20c842305d1) (w 0x1e0235cc6b908d5 0xc941b1478d867e 0x196e0ed865a8f1f 0x1e460b782b307f1)) (q (w 0xba2182c31f0609 0x84c2d14793859e 0x168e0df874c8427 0x11023cac16b07f1) (w 0x1140314797837e 0xfb420247998582 0x1e7607283a08f37 0x6da3cfc1bd0881))) (q (q (w 0x1dec1c047a183ca 0x18623bdc427070a 0x10c40db47a388fe 0x1e9e23d843c8f4b) (w 0x38a3d4c02d047d 0x9c3b247ab8d3e 0xd8a3d6c431004a 0x4d406047af8656)) (q (w 0x16d400584e0826b 0xe5c17a879e8f63 0xbf4127479f8862 0x7c425147b384de) (w 0x4cc06041f183de 0x1cc23dbc3830f6b 0x47a398c11f03c2 0x119c23181390392)))) (q (q (q (w 0x154e2a981988f73 0x19e416f824106a9 0xb9a120c2c70622 0x4a43a7467985e6) (w 0x117c22e826f06e6 0x6ac01082e086e7 0x8d41c941ab80d2 0x121e1ce84868727)) (q (w 0x6ba3a7c3310ed1 0x1d323b4c0db03ea 0x9b412147bb88fa 0x1efe1e3845c8f7b) (w 0x1f0621781bb0881 0x66a379c30f0de5 0x28629880a1014a 0xdaa052c1bd0eb5))) (q (q (w 0x6540e645318526 0x7641888630839b 0x1f0e09781808eb7 0x100a35cc3230d71) (w 0x1dc2201c3df076e 0x10c430d477188f6 0x1ece1d387b28c37 0xf2a3b2c4310ec9)) (q (w 0xcdc14743cb874e 0xc3c127428f8546 0xdbc32647c58612 0x642d582d48c9b) (w 0x90c1228269001e 0xdbc1bb837b0d96 0xb1c2f7400f8142 0x1f2605c819a8f8f)))))) (q (q (q (q (q (w 0x10f23e5c2c70cbd 0x1e9a3e6c42f0376 0x9dc11647a7873a 0x1dc61e687710702) (w 0x69a3e6c39d0f99 0xe3a0e1c1c3038a 0x1f3e1b781c5846a 0x28a3e8c41105a5)) (q (w 0x37408040198032 0x19bc1684101807e 0xac4286466f862a 0x4a41e447d3855e) (w 0x1f56208837b06ee 0x11a2298c53106c9 0xc941b347d7864e 0x5141fc47d9857a))) (q (q (w 0x10343b74145827a 0xfe409383ca8edf 0x76c22f47db87ea 0x69c00e806c8fbb) (w 0x9c17347df8352 0x17ce2f984728fc3 0x28419a83370945 0xd6413383568fc7)) (q (w 0x10b423d843a8fcb 0x1076050841c8fcf 0x122a2b4c0a10ad1 0x284003448b8142) (w 0x16ae05085aa800f 0x124224cc0a10931 0x28424a44918142 0x12fe05084be892b)))) (q (q (q (w 0x12ea146c0a10519 0x28424744bb8142 0x12de05084b6891f 0x1caa085c0a10215) (w 0x284251472b8142 0x1c9e05087268947 0x7c20efc0a103bd 0x2842a941f18142)) (q (w 0x28605083728aa7 0x40a1b9c39b0f81 0x16b23e0c03f01ba 0x11ec3e647e985ea) (w 0x16fc05a85568f9b 0x1fb602080fa8fd7 0x1d23f7c3ef080d 0x12d405147f18082))) (q (q (w 0xbc43a940a38976 0x1fce15783f8896b 0x1fd62e7800b09ed 0x65a3fbc499049d) (w 0x104c0ec81e70142 0xba2050c4110816 0x2d40cd47f98862 0x1ff621284628ff7)) (q (w 0xc5e25c84dd062d 0xb7a3ffc23f05cd 0x184a400c3370462 0x9d41b14613800e) (w 0x87c3fb427b84f6 0x200e11683868fef 0x1192402c32708d5 0xe02403c3af076a))))) (q (q (q (q (w 0xecc1d78257045a 0x202e1c485d89013 0x192a406c8070bcd 0xf843f9480f819e) (w 0x1d561f087549023 0x3bc12480af0d29 0x128a34ac3b3075e 0x2d40cf43c18782)) (q (w 0x20560d785889027 0x176240bc3410a4d 0x3041c148198706 0x206e1d983af0226) (w 0x72a40ec02b0135 0x884405481f8056 0x2032405c3af043a 0xb82406c1cf03b2))) (q (q (w 0x1f5c2f346138c26 0xba2410c57503b2 0x1d0435948238c4e 0x142c0bf85df0912) (w 0xebc1da85cf013a 0x7642ba46b38866 0x208435948258bce 0x1df410381cf0d67)) (q (w 0x56c1d783b503d6 0x17c420581c49043 0x5fc2ef882787c2 0x6e40d748298a16) (w 0x1d1c0fe871e9057 0xf8c06a86c08e8f 0xe9425185ab0e02 0x17c206ac2c90b3a)))) (q (q (q (w 0x177c247882d83da 0x173c18c847f09ba 0x9bc23580d50e8e 0xb5c20682c9060e) (w 0xdec1bb80b905aa 0x73c1b783af074a 0x7642f381d103ae 0x16d411080d58b6a)) (q (w 0x16223a3c8090bb2 0x80c0f2877d1056 0x6b23a3c15b0e8e 0x1d1c2ba42dd85ba) (w 0x123624685c28e8f 0x20be2da85cf05ea 0x20c60e881d70519 0x1df2419c41f0bdd))) (q (q (w 0x33c327483583b2 0x123624685b4906f 0x202c2da483985ea 0x202e0778245015e) (w 0x39c1c486cb0bb1 0x67a41dc3af015e 0x206241ec57503b2 0x20f405780e70d96)) (q (w 0x56c1d983af1016 0x8bc40b82e69017 0x1c0c31b480b9016 0x8843264703819e) (w 0x206c2ec85b50c9b 0x1d1e3a3855f0aea 0x12ea34dc2350d35 0x201c41244ad895a)))))))) (q (q (q (q (q (q (q (w 0x201e0ad8203039e 0x194611a86510b69 0x20dc2ba48198b86 0x16d434787ca907b) (w 0xffc16c88190656 0x60c1cb85d90802 0x1a3e3a381190226 0x794198841f0c75)) (q (w 0x8d431f8589035e 0x6f42af868f0b9e 0x1a3c2e7863f0b12 0x6f43a6463f8abe) (w 0x464089818307fe 0x18fe31f85c30e8e 0x56c31f883d0b11 0x60c1cb85d90abe))) (q (q (w 0x18fe3a381190226 0x179c25a87f30b9d 0x176407c815b0eaa 0xe742ef83e10736) (w 0x12d621687470c7e 0x1a3e0f281eb1029 0xf841cd87cf0bb1 0x1d1c31f839d0bbe)) (q (w 0x18fc25a85c28c7f 0x12d441085e2896b 0x1d5640785748c7f 0x1f2e31f855f03d6) (w 0x209240ac0cf0d01 0xffc1da83a10d62 0x1d1c08c81130306 0x12d40ad8203039e)))) (q (q (q (w 0x15d440681989033 0x20640f281b7030e 0x464089818307fe 0x1f2c2c484310e8e) (w 0xebc1da86b28f97 0x80c0e784b50bc6 0x1f2c07c868f040e 0x1f4225ac74702b6)) (q (w 0x11bc1b3838f060e 0xffc11a82df0656 0x170c16387470802 0x22c2314401896a) (w 0x90404c85e708ca 0x10042e783490662 0x80c0f285270b6a 0x9741da83ff101a))) (q (q (w 0x170c0ad83af04c2 0x9063a38575096a 0x14c07c86c31051 0x44c12081850306) (w 0x12d42e187470232 0x14c31f858880a7 0x1c0c16e868081f3 0x157c0c2c0cf03d6)) (q (w 0x170c029858901f2 0x3d40714053896a 0xb41754025804a 0x3dc078838281eb) (w 0x3e602983b3075e 0x3c607b80f10711 0x2341c483ff06d5 0x60407482c3015e))))) (q (q (q (q (w 0xa411680f10abe 0x56c1d782570226 0x4640298025018a 0x23407c80e2811b) (w 0x23602981190bb2 0x14c01280f300e9 0x1d5c2f340f18232 0x6041d0880b0586)) (q (w 0x1b342e180f10abe 0xec4089808d06e2 0x14c06283af0232 0x3e42ec408d8866) (w 0x60c1f086c101e3 0x464089808d0bbe 0x170a046c053018a 0x1b2c120c2f3046a))) (q (q (w 0x14c06280f1011a 0xffc237880681e3 0xe54163883b05be 0xbcc12085c3045a) (w 0x157c0c180ed01d2 0x464089808d01e2 0x14c062815b04ae 0x200a046c5cf0b6a)) (q (w 0x3dc2af80e9015e 0x56c1d983af04ae 0x3a64048053018a 0x35607480d50bb1) (w 0x92424e809d0071 0x35415380070412 0xb5405c85ab0596 0x394110823706f6)))) (q (q (q (w 0x16d40ad859d074a 0x1b2c360828706de 0x31407485d9011a 0x56c327855f00a6) (w 0x3a42ec8053018a 0x1b342ec40398aea 0x170c02980c501f2 0x23417a8074811b)) (q (w 0xe42f18119004a 0x1762012c05301e6 0x178c1cb808d8c9a 0x44c0c1855f0072) (w 0x1d9a06ac0250232 0x60424085cf1072 0x44c0c181bd01c6 0x14c08c802501c2))) (q (q (w 0x6f421e80390bc6 0x94070842f01aa 0xe42f180530232 0x157a012c5b50aea) (w 0x16240f581bf0eaa 0xbdc4174039837a 0x118a029c0390886 0x10b434340d5864e)) (q (w 0x3a6198865081c3 0x173c070c0e10919 0x1762078c05308fa 0x206c2ba816b106e) (w 0x6f40df85890abe 0x14c23d85df01e2 0x3ce198876081e3 0x38207bc0cf0ca9)))))) (q (q (q (q (q (w 0x1e242c440e18072 0x173c24085df085e 0x3c42f3805301c2 0x6060ec86ac81f3) (w 0x173c24085df0aea 0x14c07885e701c2 0x17643cb881a80a7 0x173c17b80f900a6)) (q (w 0x2bc0cf405381c2 0xee4157875081c3 0x3e611a86ec81e3 0xba4173802d0455) (w 0x1d342e1422b9046 0x177c1cd85d901f2 0x1d0216ec053073a 0xdee36080c50d1e))) (q (q (w 0xee604e87f10a15 0xffe173822f0dd9 0xe6c2ec83590656 0xee407985c3055e) (w 0xb7423e85cf086e 0x14c2af839d0bbe 0x3cc1bd85e681e7 0xe742ec85df07c2)) (q (w 0x3ce029855f0736 0x170c11a867b0b69 0xa7c02983970bb2 0xebc2ef83b10812) (w 0x173a16ec74d004a 0x177c16e848101d2 0x1a5c0fc881c81d3 0xba4173842b047e)))) (q (q (q (w 0x47408c832b0a4e 0x1d9c264411984ba 0x10dc04e811d8a16 0xb7424085cf00a6) (w 0x1cec2da437b8bbe 0x170c08c847b0bce 0x10dc24085cf01d2 0x14c2ef82dd086a)) (q (w 0x5ac408405386f6 0x46602980f301d3 0xb761de83bb0945 0x4721bdc1cf0405) (w 0x3cc029816b0d7e 0x14e08c85cf05ee 0x8fa079c0cf0d9d 0x466173809b0056))) (q (q (w 0x80a01cc03900a5 0x88416a405382d6 0xee60c58196823b 0xeee19983e908e1) (w 0x8d4166833505bd 0x10d624784e88803 0xd6a15ac4db0569 0x926153824904d6)) (q (w 0xfe221ec1e70e41 0xd52246c28107ca 0x334248449d855e 0x5ac1fd40cd8976) (w 0x112c0ea845c896b 0x178e0e787d689b7 0x59c101463f8406 0x131426f83188c9f))))) (q (q (q (q (w 0xd6a26fc337098b 0x5842514651861e 0xecc1d783868d0f 0x116c13383f48767) (w 0xa14121468f877e 0x79c25f46978502 0x1a942f846ad83da 0x19be163866e8d67)) (q (w 0x1322360c22f0e05 0x1dca367c0750fc2 0xa7c161850b006e 0xebc1d8847f0812) (w 0xecc04646ed804a 0x157c12b822d0b6a 0x2362ba81130182 0x1b0c2f841138372))) (q (q (w 0x7141ca840b018a 0x9061f082410d87 0x714366838d001d 0xb1c1b788010442) (w 0x157c1cc85b50bb2 0xec423f86ed080a 0x942ce83af074a 0x5a435f400f8bce)) (q (w 0xec01f850b0abe 0x44c264824100ea 0x3e2e7800f0bbe 0x18ba089c44f0be1) (w 0x9061d783b50bc6 0x16242e785750bce 0x207433c400f801e 0x178e0f285270682)))) (q (q (q (w 0x157c0b584c90c7e 0xed61d783b50372 0x18fe03a87ad0991 0xe821dac2f3076a) (w 0x157c0b480370d2a 0xbcc31f43a18072 0xb0c28583a10372 0x11fc2028409053e)) (q (w 0xebc1d883b50bbe 0x9042ba43a1804a 0x3c2e183a10b12 0x16d2007c5cf0bce) (w 0x11c41f2824f061a 0x7b40f387e3051a 0x111c2ce83a50406 0x11cc0f387e28483))) (q (q (w 0x9040b083f308e2 0x9bc2ce83a50cb6 0x906223845d0c62 0xe940cf80b10ad1) (w 0x5410181ed0b3a 0x58c37e85688743 0xe9426480150742 0x15d40ec84470b3a)) (q (w 0xe4a1d0c00f0abe 0x7b4050882b018a 0x1dca050c3a503ca 0x80c04f805700aa) (w 0x93c25480a1040a 0x16d4163830d1002 0x18c4137859d074a 0x764120844708ba))))))) (q (q (q (q (q (q (w 0x1561d0800f0aea 0x142c2af81690405 0x120c16181b90bc6 0xd941b186cf0992) (w 0x1542e182f3102e 0x764318830708aa 0x3c01c85cf0aea 0xe431785888073)) (q (w 0x3e2ba800f03b2 0x6bc01cc0c50729 0x15e0f2883280ab 0x27428580470991) (w 0x1b8425140a1801e 0x16741d281d70b6a 0xb342f74241801e 0x90410481630946))) (q (q (w 0x2841ac87e50542 0xe940f281ed0136 0x9741a683490b3a 0xcc438982d904c2) (w 0x2862ba855f001e 0x90600783311065 0x90212ec2210a89 0xe42050c5270142)) (q (w 0xf8434982418816 0xb36062869a84c3 0x3c19880571056 0x11dc1c6863a8693) (w 0xcc432a81eb083e 0xd242c44393801e 0x2862ba80a10726 0xab21a4c037048d)))) (q (q (q (w 0x5241c842ad8626 0x18bc2ba43938286 0xebe0c386568743 0x6e406e861b01f6) (w 0xf22012c03f004a 0xa8427584bb028a 0xb2c2d583770922 0x1f2416a830f0822)) (q (w 0xecc2ec82210cba 0x6243258615015e 0x8b4012858903d6 0xe9412b84c9002a) (w 0x75c05085c30b3a 0x3c2da81d903a2 0x197c1108600801f 0xe9604e877e84af))) (q (q (w 0x2842e180250991 0x3c1d04025811a 0x2342ba80250b12 0x89c38a82d0801f) (w 0x2361438604804b 0x232050c24d0631 0x112422f408d850a 0x71c06c4227861a)) (q (w 0x93601080ea838f 0x2f605e810901b1 0xe86234844508e1 0x128c274844b0f7d) (w 0x105a1d8c30d0972 0xfd42ee438b8716 0x113c1c684728767 0x7ac23943b581d6))))) (q (q (q (q (w 0xe9c1d6874a87e7 0x111c337824e880b 0x67a208c335066e 0x131a225c1d7016e) (w 0x1b1430e44bb82d6 0x1c6c0d844c784c2 0x105a264c419088a 0x67a275c3ad0756)) (q (w 0x93a285c0b103ae 0x11dc23a8287089a 0x151609380ee8a4f 0xba2afc1ef0e21) (w 0x8c425c402f808e 0x8c6135831909ba 0x2821dcc1d50771 0x2cc30a40a18496))) (q (q (w 0x73c07086d88497 0x3861e687a308fe 0x13b419784d10141 0x142c1be83c90e02) (w 0xb1c16984fb05fe 0x6c126432f816a 0x7400b80ea849b 0x1792075c24d05c2)) (q (w 0x17342eb85dd01c2 0xc1c10e826b098a 0x1a8416382d305aa 0x1f1c19b83350662) (w 0x3863e386a1065e 0xf2c1fd834f0989 0xb5417f850b04d6 0x5ac24684bb05a6)))) (q (q (q (w 0x3843e386a1058e 0x936019824681c3 0x8a43d9818d0931 0xb4c16a84fb0336) (w 0xa14309432f816a 0x66c1978229031a 0x2d435082c705aa 0x384197c0b501d6)) (q (w 0x122a070c7c7058e 0x8c426e82e100ce 0xbfc198826b0632 0x13ac12582d305aa) (w 0x1f1c16381890356 0xf1a070c6a101c2 0x574274824f091a 0x142c2b4848b0932))) (q (q (w 0x6640c6819f0166 0xcc39380c8831b 0x123a064c4cf0946 0xf1c07684e902ba) (w 0xb843ca8017003a 0x32414282810516 0x103c0c5845d031a 0x76428581990dea)) (q (w 0x10741ca401788aa 0x91a064c4a30196 0x5a073c39501ce 0x1a8416982ff062a) (w 0x1ac1704017858e 0x5740b583b080d7 0x1ab4101418d862a 0xc5417e84cf031a)))))) (q (q (q (q (q (w 0x38400b87c6831b 0x5e3e382c7065e 0x324140828b01cd 0xc5405881d5046a) (w 0xb4c30a82ff0332 0x1a84163818909d6 0x5e00b80e10f8e 0x19624c80650d6d)) (q (w 0x12f424f83b500d5 0x4406c81c70d42 0x93c03280030026 0x9ac17f86a1099e) (w 0x1c2c16382d305aa 0x12bc05e40658826 0xa14140824c80d7 0x4075806b099e))) (q (q (w 0xbfc1358065000a 0x1a8416382d305aa 0x15ca000c0170f8e 0x15da000c001002e) (w 0x137a002c56f08fe 0xbfc00084eb0d42 0xb4c16a826b0f8e 0x63e38331058e)) (q (w 0x1962c1847f0b15 0x302035c0670db9 0x61400040bd87b2 0x366007811e8003) (w 0x2a070c00f03c1 0x3c3dc400b801e 0x3e007873081cf 0x124a075c2670485)))) (q (q (q (w 0x76c064411f8622 0xdc04f40c983a6 0x58c094820901de 0x8d4064818d08ba) (w 0xcdc22384110952 0x47c3e382ff0d42 0x15cc16382d3062a 0xb541108001002e)) (q (w 0x2c2814001858e 0x2fc1e88382802f 0xf441c440c98732 0x65a08fc399017e) (w 0x75c25f4185881e 0xf64232418d83a2 0x71e025805a8357 0x7860ba817b01b1))) (q (q (w 0x8c60fa81f301b1 0x135a099c13308d5 0x2c27a424b8016 0x17cc1c681ac849b) (w 0x6b60f582c705c2 0x1a02133c2230fed 0xb7c0f58477071a 0x99c16a42e1858e)) (q (w 0x1a40f5806b058e 0xdbc0124069835a 0x11cc08f8598804b 0x140c26081e50462) (w 0x124c2628533088e 0x159c30f866b043e 0xcd42b280010a9a 0x87428b8331066e))))) (q (q (q (q (w 0x1a20d6c7c70c16 0x6b41708335066e 0x4a40cb40698ace 0x11fc15b8366835b) (w 0x117409480ba85c3 0x36218cc1d9033e 0xc62197c2310cd2 0x88c0348001088e)) (q (w 0x12c419884c50442 0xcdc19a826b049e 0x152000c60b041a 0x1bf4101405583ca) (w 0x1f1c000849280d3 0xeac1d481c48003 0x2fc33f40018002 0x88e18f857c838b))) (q (q (w 0xb8218cc09d0ce9 0xf437842e18686 0xeae23f875c871b 0xe0a1d8c3e10d49) (w 0x26a1c1c3cd0732 0x120422143b5829a 0x13921e8c39d0797 0x19241164411807e)) (q (w 0xe360bc838c8827 0x34e1f180d30721 0x13121c8c3bf0781 0xc9c1b243bf843e) (w 0xf4617b83d08783 0x5a111c3250445 0xc8c00b43e3863e 0x7b4034448b863a)))) (q (q (q (w 0xbdc208807480d3 0x2fc36a80fe8823 0x6240ec8198817f 0x124e009864081ff) (w 0x126618a830d0945 0x1afa21ac435078d 0xaf41b544a982de 0xf460df83d0895f)) (q (w 0x3f605380a901f9 0x1a4a258c09d0e79 0x10840e244bb889a 0x2740b78206897b) (w 0xb541df82d2898b 0x66c0eb80ba877f 0x5cc06c44dd8332 0x12b405d44df82f2))) (q (q (w 0x1f603e80d8895b 0xda2275c41d05d9 0x12a4284436985ee 0x29c1c185468953) (w 0x8f6015823c8707 0x162a284c2b10d75 0x15ba2bac585072e 0x99a163c2c70c76)) (q (w 0x2f41c2420d841a 0x5dc34840bd8702 0x7360e680d884cf 0x106420d87b70d61) (w 0x16261cb847b079a 0x1676228832108d1 0x11d423881e70839 0x170e07b85828b6b))))))))) (q (q (q (q (q (q (q (q (w 0x10fa2e6c2310135 0x1d22e7c42f037a 0x8c40e645d7837a 0x118a0e6c46907b2) (w 0x128a2ecc3d70652 0xbdc1b545df8316 0x3641ed846a8bc7 0x104c05e45e581c2)) (q (w 0x8b405e4413814e 0xf64099867e817b 0xf660b0818c8267 0x3b22f3c1fd06ad) (w 0x6e426045f38066 0x4060dc81008c03 0xe0a305c1b90f81 0x8442d54383815a))) (q (q (w 0xe461d383908423 0x1dc216ec3a705b9 0x109426445ab872e 0x7be0f787208993) (w 0x83e387820f0a4d 0x16aa0e6c0e10399 0x6da20dc76b0836 0xfda293c419084a)) (q (w 0x1af419743f78256 0xed40e5432f8462 0xed60ca84de8397 0x16ae0b381610519) (w 0x154a309c1fd0ced 0x112e225819f0172 0x6ca2a9c2b906c5 0x81a30dc0ab0152)))) (q (q (q (w 0xf66356820507b2 0x1ec231fc04d0135 0x18232bc31d0646 0xa4e026809b0526) (w 0x1ab232ec14d01b1 0x2b4073466982ce 0x634225466f8842 0x81433482088897)) (q (w 0x19a4083818c8cd3 0xf4017410787b2 0x19a60c5819887b3 0x82233ac2b90f61) (w 0x19de0eb819f0246 0x1c9a33cc16901dd 0x1a06104820503ce 0x26a348c04700b9))) (q (q (w 0x14c43d8435d86ba 0x14c60e786b9064e 0x26a34ac1890b3d 0x12c14980950606) (w 0xc0e2c4843a8527 0x7140f0879b01b1 0xe641e6842108a6 0x17bc0d2841e838b)) (q (w 0x696198869b05c6 0x19e2171c15d040d 0x7b4171441f806e 0x5dc16686ae85c7) (w 0x16260bb80d8859b 0x7940f581b70b05 0x1a4c20685ee8cf3 0x1822352c3310bdf))))) (q (q (q (q (w 0xe22112c035044a 0x8741db80af0746 0xdc35d83fb01de 0x5dc149416d82da) (w 0x2a43f6800c8527 0xeca1c4c009014e 0x64a1d9c3a70752 0x4612382430022)) (q (w 0x105a1fdc22f0729 0x1f3c419846d05b6 0x1b8c35b42db86de 0x11b40d182da88db) (w 0x6b435141a38d9a 0x80a16dc16703ae 0x15c0d7446d83da 0x5c424784c280af))) (q (q (w 0x5ac1ba860882e3 0x7ac2a74375855e 0x177415783b28987 0x1ea414d809a8767) (w 0x6bc19582ef0a4a 0x1c3c21881b10856 0x153e1d483ad0ce2 0x19c60a8802901c5)) (q (w 0x1abe015829b047d 0x1ade3d2842b05de 0x794292809b0ce2 0x6e438784730656) (w 0x10c41d483ad0a9e 0x18f416945258b0e 0x161e29285c08a9f 0x17aa063c0c70199)))) (q (q (q (w 0x154a066c5d50902 0xa541b145538686 0x9b41e342958686 0xbac1a3823e84db) (w 0xfc270463d85d2 0x2406c46718bae 0xb9c3d4823f02b2 0xc741b2415984b6)) (q (w 0x1aee41385ac84b7 0x68c2d846bd85e6 0x7ac35e85b70756 0xc7412d82f30b5a) (w 0x1f404c41a388a2 0x114423180e70272 0x1f622884670a76 0x155402580370a09))) (q (q (w 0x1b240fa81b90136 0xa7c11a824700fa 0x68c2bf851d06ce 0x96c18e82f30b5a) (w 0x19ac24d857080fb 0x5560aa81f88273 0x68e2b580010ad9 0x40c07d837f0185)) (q (w 0xdfe00084e0863b 0x14f424dc0010a75 0x1b36110870c8d93 0xbaa367c24108e5) (w 0x43d846d58862 0x2c11f46d98e52 0xcec12d46dd8522 0xf061a083c084b7)))))) (q (q (q (q (q (w 0x118c34ec4190d39 0xccc1f284768dc7 0x1bc6244846a8ddb 0x1ba620c84230dd1) (w 0xb9610b821905c9 0x1bd62c080010afd 0x1f20b6c2b302d9 0xaac34c407d867a)) (q (w 0x1a6c36288328557 0x1a6619881bd0567 0x1a6e17b84810b9d 0x1a6634d86990b5d) (w 0x6f403a87ad09c1 0x1a6634c87e90b5a 0x982115c22b0b59 0x11dc0f281af018a))) (q (q (w 0xcac198822a8d8b 0x2942d786b50d8a 0x6f4217853b0b76 0x8ae33886990b6e) (w 0x7940d7869f09c1 0x1a642db81bd0e82 0x1a942d7422b8456 0x16dc11582f70fd2)) (q (w 0x9c43f7422b8d32 0x42d7467184a2 0x1b163dd86c88d33 0xe2207ec39d01f9) (w 0x146a0b7c15b02de 0xe2600484f5037a 0x6fc07e815b1069 0x13c432a80cf0a5e)))) (q (q (q (w 0x2428183890f12 0x146e40784d681fb 0x1b260f580090736 0xf841cf816f0fe5) (w 0x110429f86c90a8e 0xbd421687bb0ec6 0x5be1c480090a06 0x135c1c480f70a05)) (q (w 0x152c0b78009037e 0x69429f40fd81fa 0x203c29783d102df 0x6f430d438983d6) (w 0x186e00484f5085e 0x140c07e853d0712 0x5ba1c4c5490012 0x3f429e81bf0d8a))) (q (q (w 0x152430d87890a96 0x7ac28d83890a8e 0x152400485030c36 0x5be0dc86d281fb) (w 0x3aa1c4c1eb09e9 0x9bc18b40eb84d6 0x146e2ff8338862f 0x8ce13f82330485)) (q (w 0xe1a13fc00909c1 0xe8c05680a7079a 0x146a053c0ad0826 0xc5418680ad87d2) (w 0x18c430681b50eb6 0x8b4053854b03b2 0x79421985430a6e 0x2ac0548431036e))))) (q (q (q (q (w 0x135c13f864d0a82 0x104e00484f302de 0x114160806f00c5 0x5a40b5800d09e2) (w 0x240ec820302b6 0x1cc34e454983ca 0x9dc32081cf08d2 0x152c05383d7043a)) (q (w 0x104c128823f0a92 0x5bc26b864d0a82 0x2ac21881b70da6 0x2427984330152) (w 0x189427540a784fe 0x14fc0f58739041e 0x150c29b862108fe 0xa1425140a984ca))) (q (q (w 0x102c226838f0157 0x7ac2f883e10c3a 0x2a42a385430a6e 0x75c2a5818d051a) (w 0x18bc0e781d903a2 0x6240f482650a86 0x14cc053800909ea 0x13d2054c0fd0936)) (q (w 0x126c29980a70c5e 0x5620b7c00901fa 0x151c1f083f902b6 0xd8c23f829f07de) (w 0xcec12d81f700a2 0x45408782630c8e 0xc9c00482f30236 0xcfc34582e6821f)))) (q (q (q (w 0x43e1798327021e 0xa94379820107f1 0x4562a1853707c2 0x136401282cb0fbd) (w 0x128c29781150706 0x14dc0f58625101e 0x125c0e881d7051a 0x43c29f81e9031a)) (q (w 0x62413f81d90a96 0x5bc2a180a709ea 0x3f424d84f30152 0x9613e85330012) (w 0x152c13186470a25 0x2a4299816f03b2 0x94004849b09e6 0x9616582d28013))) (q (q (w 0xb9c027829b012d 0x29e148823e809f 0xce2054c27306c9 0x188a07ec28d09ce) (w 0x85c289810f85e6 0x103416941158012 0x138430e85f106a2 0x96412f81150fea)) (q (w 0xe2208ac00904a6 0x20443fa411b8862 0x97c28982ef0682 0x8641298259042e) (w 0x45408d81ff0012 0xbcc3b087f4822b 0x97c12c8253022a 0xcac30e41598012))))))) (q (q (q (q (q (q (w 0x85c0ac82e682df 0x1fd20fbc16f0012 0x128c27082f30de6 0x81c142816705ce) (w 0x102c18081e9071e 0xf842f88721081e 0x45410b820b09aa 0x2412f825904a6)) (q (w 0xbba08ac1f702de 0x13d20fbc219042e 0x5bc0fb8431022a 0xcac0ac41158012) (w 0x45408d82eb05de 0x4560048219042e 0x1ca208dc31106a9 0x96412981150002))) (q (q (w 0x173a0acc00904be 0x564270416f85ee 0x12341f2860482b3 0x9460e8866883ef) (w 0x13ca131c03b09e5 0x19840ce4273807e 0x9de04e8688833b 0x1e4a13fc16b0fe5)) (q (w 0x49c10442a5868a 0xcec3c943018256 0xadc24083608707 0xe5c23d83028713) (w 0x494091819e8607 0x104e1a087fe87df 0xd941b582bd0be9 0xaf415b83e286d7)))) (q (q (q (w 0x17d21f1c2f706d6 0xdac1f18369064a 0x1e242b2436b85ee 0xe5c2bb82f70b9e) (w 0xda405382e687c7 0x29e17b833f0f02 0xf5c23184450f09 0xda62bd848b002e)) (q (w 0xcfc1b0829105cd 0x96c053836886c3 0x15dc1f1857b0346 0xbdc2e78565072e) (w 0x10ec21681a2814f 0x15ea053c2f7014e 0x12042bb847d0f12 0x8d43614369814e))) (q (q (w 0x10ac30343e387c2 0x1d43d68114891b 0x159431a83e30ada 0x12042bb82f706d2) (w 0xaf42f140a7814e 0xda616c81a2822b 0x15b41f1c3410a2d 0x10ea24dc56b0002)) (q (w 0x68c21685a3073e 0xdae1b580a705ee 0x10cc2bc86430c69 0x15b42cc87ce89cf) (w 0x126c240857707fe 0xdac17b80a70ae2 0x3942198578814f 0x10ac17a863c86d7))))) (q (q (q (q (w 0x145c0dd84c10362 0x10b40f281eb0aca 0xb920ddc3690ada 0x14cc17a81bf0f06) (w 0xcac1b4856d085a 0x6ee1f081bb08ee 0xb9602282c10e85 0x6ec2bb847b0b45)) (q (w 0x6ee1b4856d0af6 0x9fe2bb859904fd 0x15b21ffc1eb0ac9 0x9fa24dc36905ea) (w 0x6ec2a6849b0606 0x139c22043038af6 0x15c41b4856d085a 0xc0c0dd839f0aee))) (q (q (w 0x13061b4856d05ea 0x842273c7d50239 0xcc08e82d7061e 0x13ae36d83e9006a) (w 0x5c19483d30dc5 0x14de32382e7068e 0x13ac29b822f0489 0x18d42b5866b0a2e)) (q (w 0x15c40dd854d0ae6 0x126c3b1847b0606 0xda42b6842d0982 0x12bc00b41bb8af6) (w 0x91612d86a90916 0xade15b82bd002d 0x6ee0dd80a70add 0xef435181230e11)))) (q (q (q (w 0xabc08d81ba8607 0xda615783f48237 0x5a08dc11b0ad5 0xc442bd43bd8582) (w 0x130621882ee8917 0xb5a275c2f30345 0xbd43c94537843e 0x132c008453f885a)) (q (w 0x132e1f086b28023 0x15ec0d184eb0489 0x7e00f8748848b 0x5a2a0c3450a2d) (w 0x81a2a1c345068e 0x13042b24547813a 0x152620682c507e6 0x5a2a5c10f0a2d))) (q (q (w 0x87c3414579809a 0x113c0f6828c8b47 0x90c143847708e2 0xf2419982a109de) (w 0xfc42b985670e02 0xc3c16b43c988aa 0x1dd41bb81290792 0xa1c12143778dbe)) (q (w 0xf2619982a108e2 0x15c4335836f06ed 0x17d601d869086ef 0x9122ffc3770ad5) (w 0x11542ff856f000a 0xa841aa400587e2 0x7bc25142458666 0xdbc18180d30556)))))) (q (q (q (q (q (w 0x9c34840d387c2 0xcec19f80168607 0x186e09282068bff 0x1d0437680d30fb5) (w 0x159c2bb8599055e 0x158a069c6250ae6 0x4bc32e4623837e 0xe40db412f8392)) (q (w 0xba4173842b045e 0x7260ac84f08073 0x13c603c833d012d 0x155431ac0010aad) (w 0x11941af84688c7b 0x16e400085c686bf 0x4fc13484a28c87 0x1c1c104820508c2))) (q (q (w 0x9a43de445788ae 0x1812134c0eb0ca6 0x11860da81498292 0x179232ec3450a7d) (w 0x240e245e58652 0xd861798360838b 0x115a13cc2790ce1 0x3940b644578dee)) (q (w 0x1986116811e82db 0x19c618f833d06cd 0x13d2341c31108bd 0x86610b82190daa) (w 0x112622482fd08bd 0x1a262df80010b61 0x1a9a328c2a70ca1 0x104a054c3410152)))) (q (q (q (w 0x43c1798075004e 0xae419f8362804f 0xa0c14086048827 0x32606480d88d67) (w 0x322361c1d90411 0x16ea064c429032a 0x158a362c5c90002 0x203c208c6230822)) (q (w 0x1b4e2bd86c983d6 0x1b4e369816f0b1d 0x1d401d86bf0a21 0x163c0b584e5037a) (w 0x1b4c06682f70d92 0x3360dd8411069a 0x25203cc0790609 0xcc41594305825e))) (q (q (w 0xb24165820c8567 0x842208c2d705a6 0x88416b811d04de 0x7c425287de8423) (w 0x105416482cb049e 0x1296365857083e3 0x5a230c33108c1 0x842288c3830f02)) (q (w 0xcc2b5867b050e 0xdd411284b50f2a 0x842112c573055e 0x68a143c0350066) (w 0xa1c09c43758a96 0x8bc12186670546 0xdc42b9822106ea 0x4e62b582250ade))))) (q (q (q (q (w 0x1622112c3110ad5 0x150429f428782fa 0x15bc11281ba86eb 0x121c2204225814e) (w 0x10b40dd8455087e 0x6ea1b5c36b014e 0x1eaa243c32b0c22 0xbac21581b1029e)) (q (w 0xdac21681bd0eca 0x15da0a7c4870aca 0xd5c2b742eb8272 0x121e1958225014e) (w 0x1141818533042d 0x5c1a584ff0582 0x15dc2438375013a 0x1534053856f0272))) (q (q (w 0x4e60a7829706d6 0x15dc3cf86110ac9 0xcac053856f0236 0x46e09c85710376) (w 0x15bc157859907f1 0x15342bb816b014e 0xb1432f413986d6 0xe5c2b8856b05d2)) (q (w 0x46c112842d0272 0x89432f85708273 0xb1411282d0829f 0x15ac08d842d05d2) (w 0x6ec10e877a8377 0x10b417482c5029e 0x15ac09c811b06d6 0x8d405382c68237)))) (q (q (q (w 0x126c2b5811b0ada 0x46e1808632814f 0xbaa09cc0430d09 0xbaa002c571000a) (w 0xe20a7c57106ee 0x8bc2cc84cb03ca 0xfc41798341021e 0x9fc2a641bb8862)) (q (w 0x16641ca80c51056 0x9fc30f422587e2 0x684260842b0362 0x176400242978862) (w 0x54c30f84450af6 0xcac2a184c70d26 0x6ec1f884890342 0x1628b80a70346))) (q (q (w 0x4843f985a30d0d 0x79411886250dda 0x15cc29982970a92 0x68c0dd856f0ace) (w 0x145c1f88599087a 0x7941124005800a 0x15bc002822f0996 0x1628b81a30376)) (q (w 0x1b3412184850ed9 0x15bc2b8866b06ee 0x9e433040a7814e 0x7840538399023e) (w 0x8bc29981f30462 0x29e0dc87690532 0x20ac06280c90949 0x14cc11780a70362)))))))) (q (q (q (q (q (q (q (w 0x6e43b481a30862 0x29c2cd84c0814f 0x29e0d185330372 0x15c40a7848b0cbd) (w 0xcbc13b84fe8193 0x734234810d039e 0xc1c188857b08f2 0xb4c1b885170a66)) (q (w 0x1421182c50192 0xec015805a8193 0x10c0be8723047e 0xac41a4411f865e) (w 0xbbc117811f09fe 0x15bc053854d0192 0x142bb85170a66 0x140a053c1a30862))) (q (q (w 0xadc179878f0a22 0x15dc05382f30706 0x29e0d18431000a 0xb0402285f50a05) (w 0x150c2b784b109fe 0x68c053832b0682 0x15ac00285770a2e 0x29e22b835a800b)) (q (w 0x14dc39281f10cbd 0x7ac38f86250ace 0x117c22d812b0ae6 0x1594223856b0622) (w 0x68c16c83f1000a 0x105406786368193 0x15ac16980050aca 0x77c06781c2823f)))) (q (q (q (w 0xb8c103820502c6 0x15cc002856503d6 0x33c1a88814819f 0x142b281eb023e) (w 0x9fc2b780c90a9a 0x15aa064c54d0ade 0x7420840cf85a6 0x33c20a81a70352)) (q (w 0x15bc122856b0ae6 0xffa067c0050aca 0x26a067c0cf000a 0x55c23b85170656) (w 0x15940f583df02aa 0xef208bc117000a 0x7c41c5411f8576 0x113c0f7818f0386))) (q (q (w 0x8141998739097e 0x274258854702ca 0x145c323811f09fe 0x4ec0ba8117080e) (w 0xc3c16c85670ae6 0x15ec002856503d6 0x33c2b5856f0622 0x12f423441178192)) (q (w 0x14cc08b80e1001e 0xc442bd83070192 0xddc2b7856b019e 0x33c2b583110af6) (w 0xf341bb41178ade 0xdda095c3110af6 0x15ec09581170732 0x324067856b0622))))) (q (q (q (q (w 0x34c2b240c98ade 0xc3c06481eb000a 0x142b2856b019e 0x15e2064c1a30ade) (w 0x1040318061008a 0x13a067c11f02fe 0x5c3c080cf010a 0x32419285ff063e)) (q (w 0x1ba403c40178a2e 0xd8c15b82cf0a2e 0x15940f580c907c6 0x5e0d18017000a) (w 0x43a027c4eb0191 0x32400285650d82 0x15ac000856d0a2e 0x5e02780170a9a))) (q (q (w 0x13e0d1854b0191 0x16641c7840b07e5 0x159400b804f045e 0x165c3054005800a) (w 0xec434940178202 0x1e619e8078809f 0x252064c0010b6d 0x67a04cc099053a)) (q (w 0x33e0ee86330252 0x34e28f80010a39 0x1a0208bc6990b79 0x96a08fc2e3031a) (w 0x1d2a095c47d05e2 0x3342ea413b881e 0x55639c8106829f 0x6620abc1db0519)))) (q (q (q (w 0xafc125413b8276 0x68e2d085c8831f 0x6ee19083290f61 0xd620e1c2210aa9) (w 0x2c0e441df8dce 0x7be226851a83c3 0x6b60ee81ad08b9 0x7c629183410b7d)) (q (w 0x8962c286590e19 0x1ab211fc7e50839 0xc8c257411b8236 0xe2213cc6a90496) (w 0x1994002427f867e 0x15542b182978622 0xa761a3824a8533 0x4fc33b85df0331))) (q (q (w 0xd5a09fc2050412 0x10540d642b78616 0x59419784fc835b 0x26c02381c8858b) (w 0xb460418304858f 0xb4e1f386fd07f1 0x612174c1290d45 0xc04104874b0246)) (q (w 0x1d0c070418583ae 0x19c43d88621008a 0x14ec161847f05c2 0x4bc02f42eb864e) (w 0x2440f08045011e 0x154c1b1833d0126 0x1ec432386ba8127 0x14ec2a98093057e)))))) (q (q (q (q (q (w 0x24e19385b703ca 0x1af2180c8270b6d 0x19d2181c5b703ca 0x1142fa4305857e) (w 0xd9c182834303c2 0xbac193835d0ce2 0xc0e1758303008e 0x11c18184f10609)) (q (w 0xc0c17581c88607 0xd042f785ac8607 0xc1617585b70656 0xc0c1828093058d) (w 0x18b43e4409385d6 0x2b40da42298452 0x67a056c44708e6 0x10cc0b642c78926))) (q (q (w 0x1ce40a942eb87e2 0xc1634f84f28607 0x8620abc1d302ad 0x12343d242198012) (w 0x98c03a43238862 0xd2605885448687 0x11f424081a30b89 0xd7613783c68697)) (q (w 0xdae0ec845f0e96 0x47c1a8850b0e55 0xc2c03483bb099e 0x1704319863104de) (w 0x111c0ec85570b2a 0x76440285c8823f 0xedc34a8375839e 0x1a6c2e2437789f6)))) (q (q (q (w 0xddc2c080a50346 0x68e2df85570696 0x171405281810b91 0x1e242e2418187a2) (w 0x6060c0858107a2 0x106436683b701a9 0x172423e87530b5a 0xbdc0d181bf0302)) (q (w 0x35600285c70b7e 0x160400280f70aad 0xc140d7416f82de 0x16040de874103ca) (w 0x171422383e107e6 0x5bc23e84810b92 0x17220b7c5c705ee 0x110c2c0847d0f12))) (q (q (w 0x6fc1cd83730b8a 0xbdc06a816f07a2 0xa5c2d640d58b8e 0x16b20b7c0d50b7a) (w 0xedc36641818eb6 0x18bc0e784650347 0x16fc3d3841908f6 0x142e381bf0836)) (q (w 0x8bc1ec84f2860b 0x31428384cb0a3e 0x140f58655098a 0x3542de83050b8a) (w 0x5be2d6816f0b92 0x171c0df827300e9 0xc44057819c84e7 0x5fc2e4810503b2))))) (q (q (q (q (w 0x1fa402087a7073a 0x5bc2c0842f04e6 0x171c06a85bd037e 0x13cc0578100820b) (w 0x3c42df839b033a 0x9cc3f481d90622 0x17142e3816f0b02 0x3c606a85bd020a)) (q (w 0x3740d983b501f5 0x406020853d09e6 0x182c1cd82570b7d 0x3740d9819509be) (w 0x14f408080af09e6 0x160421782730fd2 0x4162e381bf02de 0x10dc061810d01cd))) (q (q (w 0x65426f860b0736 0x37430081b3084a 0x414183810109e6 0x6fc29e80f10b92) (w 0x9cc0b78581085e 0x4bc18e40f18b8e 0xf74231846707b6 0x1f340df8017086e)) (q (w 0x182a00bc60101ba 0x5c1cd80bf0b26 0x18040d984250852 0x14f403884f301ba) (w 0x17243e6842f037e 0x3542de83070622 0x3c42e382730fd2 0x2741ad816f0b02)))) (q (q (q (w 0x16f407885070562 0x1fa200bc00501aa 0x1dac3b185bf0c9a 0x10bc0de80170aae) (w 0x3a42e240bf8b8e 0x3542de80bf01e3 0x160205fc0170aae 0x5c2ab80bf01ee)) (q (w 0x2fc08f85c8817f 0x1400b80d50b7a 0x136c05a835c802f 0x81205fc1090772) (w 0xcb415b40d58236 0x1ce40a486248203 0x13a42768725091e 0x41622c83c7048a))) (q (q (w 0x3a086c3450539 0xb6c002400f82fa 0x103c0f580210146 0x1a4c23b804f0286) (w 0xf842ae82610e26 0xc8c14a87a88043 0x7942618515021e 0x42ab82f3036a)) (q (w 0x179c23a404f8aaa 0x13c2ac86830622 0x8fa027c555088e 0x75c0fe83a10dc2) (w 0xa0c09f40a3839e 0x12b208dc5510aba 0x11c420781970246 0xd643f282090236))))))) (q (q (q (q (q (q (w 0x1554389855d0dc2 0xcbc172810c8237 0x158c29781e301c2 0x4362aa80010aae) (w 0x47e071807301e9 0x149c08f80df09ad 0x43423484230992 0xb1c08d809d09fa)) (q (w 0x130c21880050146 0x158c2b081e503da 0x42ab87130a2a 0x12051c5510aaa) (w 0x111423481cf0332 0x158c05184750c52 0x108c30385148147 0x156423f87590bf6))) (q (q (w 0x158c2ab83cd0146 0xdc42aa804f0002 0xd9a010c0210ac2 0x48c322404f88fe) (w 0x1f6c18785368147 0xcb419983690722 0xf842aa8551055e 0xfd409384b68237)) (q (w 0xce415484e307f2 0xbcc1b1411f8a36 0x15442ae811e825f 0x8208fc3e105b2) (w 0x47c09fc55505fe 0x47e1b880210236 0xdb41fa83b70701 0x1a5c38582a3043a)))) (q (q (q (w 0xfc401083a3023e 0xbc41c1411f87c2 0xe42614143885a 0xa141f084cb03ca) (w 0xe621682f10656 0xbec1b18413031d 0x156416c832b0672 0x13f409384b709c6)) (q (w 0x15743c883f907ea 0xe43bc855905e2 0x46c2ac811f05e2 0xf84010832b06e2) (w 0x46e0f381128073 0x47e1f081610fe5 0xf8416981450481 0xaa409f851a824f))) (q (q (w 0x15442ae81270502 0x46c01c811f05b2 0x4f41bd40398042 0x111412083cd08d2) (w 0x7b430684730ac6 0x46e1f580390ac2 0x80c09181970009 0x11a42d181cf0946)) (q (w 0x11cc2078445081a 0x47e2aa85510aba 0x194425181210589 0x1544297855d03fe) (w 0x43427e41238aaa 0x73c0918209013a 0x130406283fa821b 0x43423484230a4e))))) (q (q (q (q (w 0x10f408f81e50986 0x90a086c51508aa 0x107408fc21f054e 0x1abc04d82310242) (w 0x48e21184c1045e 0x4fe04e8165040d 0x99a0a4c61b0409 0x7e40a687990dba)) (q (w 0xd4c12380310136 0x128c09f84fd0292 0xbbc11786af023e 0x155419585510aba) (w 0x11bc28a8333065a 0x15542a8852f0246 0x108c20c8515065a 0x944002411f8656))) (q (q (w 0x47e2288453023e 0x8141a8854f0009 0x11bc08f8469039e 0xcb42aa832b021a) (w 0xf3408d80210666 0x9e2086c0390ac2 0xeac228847f05e6 0xe42b0810d0ab2)) (q (w 0x194c13682d6821b 0xe5400c8246823f 0x1074142828107e6 0x47c18a82fd0932) (w 0x55c25b84ef0966 0x6622381d303b6 0x10f208fc0cf0009 0x47c39284350516)))) (q (q (q (w 0x18cc2248631062a 0x46c08685630032 0x15542a8855d0072 0x90200cc02106e2) (w 0x14da010c6fd027a 0x6431a40398622 0x42aa40198aaa 0xbcc3c084d6821b)) (q (w 0xc9418f824b067e 0x43608685570032 0x183208dc0150821 0x47e35684bf07d6) (w 0x48e325801d0bed 0xe408f83030209 0x111c31886530fba 0xdc42a8855d0e0e))) (q (q (w 0x15642aa8019060e 0x5426b4039821a 0x9f42aa855d0822 0xc84194824b060e) (w 0x6601c85630032 0x158a01cc2f50fcd 0x156c18383270df6 0x1dbc08e41058032)) (q (w 0x642ad81c30d2e 0xbf4238410d8aaa 0x58416e844d0e5a 0xf8421e83f507f2) (w 0x642ad85550aa2 0x414315812e823b 0x47414f82af0ab2 0x642ad81c3021a)))))) (q (q (q (q (q (w 0x102c3af8468820b 0x13a4273410d888a 0xc3c08683c90972 0x73c36f8455060e) (w 0x19042aa410d85ae 0x15442ae810d000a 0x41400c855b0386 0x9e208ec2990aaa)) (q (w 0x158c23f82f304b6 0x158400c855b0786 0x1b3408e8559020a 0x47600c855b0aaa) (w 0xb540ec82c90e01 0x8cc00281290c82 0x15441b7870d0e66 0x642ad81c30aaa))) (q (q (w 0x6631e811d020a 0x1aaa082c0930a09 0x8842d6411d857a 0x170410885ac823f) (w 0x1c3439982330172 0x6241b7801f023e 0x1ec200fc689000a 0x11fc170862100fa)) (q (w 0x73c19387cf0d6a 0x7c00080d30c5e 0x1200fc0050d12 0x404940b98f0e) (w 0x744063409381a6 0x3b431780b10166 0x14140b4800501de 0x1a8405c80670126)))) (q (q (q (w 0x3ca033c0010b66 0x11fc161840907be 0x5a406485f90a0a 0xdc422a815b02d6) (w 0x27a049c001003e 0xd40198491094e 0x1ac1038067006e 0xd34350809303d6)) (q (w 0x1ac40e28656806b 0x16da033c47f0f46 0x80c0e780670996 0x7c01a8019046a) (w 0x12035c1eb0002 0x1ae03582010c5e 0x8140e780670601 0xd400c806b03d6))) (q (q (w 0x1fa01ac001003e 0x444047805b008e 0x11412a80c1025a 0x10f40f687e280cf) (w 0xf843a081530d1e 0x42035c4470cb6 0xa22008c4d3056a 0x24e35983e9066e)) (q (w 0x27e06f81f50f49 0x141a05cc73f0afd 0x5a063c5050002 0x52c0db40f38866) (w 0x10241cc82870f86 0xb8439482bd079e 0x11c40f283df0a3e 0x1114228845308ea))))) (q (q (q (w 0x14f43ae85fb0ffa 0x147a08fc47f079a 0x183c2c0412985c2 0xaf4027832b023e) (w 0x111422881290e52 0x13e23f83270eba 0x13e02783270f45 0x1fac0dc80db0365)) (q (w 0x17ec3fe853901c2 0x16fc29e837508d6 0x11fc00281a3064e 0x16b4110801f0b02) (w 0x1c12027c04f0b7e 0x93c06a81570dfa 0x2741568101099e 0x169406c40d5888e))) (q (q (w 0x16dc35a87f28203 0x4a611585b8823f 0xa3201fc03f0031 0x81410481e702c6) (w 0x2b2096c2e31062 0x13ca097c30d062a 0x4c4378413d8002 0x169402d80d9050e)) (w 0x204179808300ee 0x11c3b380970136 0x14d40e084f50076 0x263))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(2,52),(3,1769950938648330244),(4,163),(5,119860593524871),(6,9664774160),(7,626470506366888292534120104081),(8,152464114680003253823547980636583344226320),(11,14362280022),(12,1376296),(15,1139536065151549495),(16,7382376495),(18,6174711827),(19,1013428127484280991),(23,7305658338148032249991),(26,1139534415144869943),(28,1139547611097530583),(31,9195020328),(39,1139543211977130070),(41,62126568210473),(42,828762944132661311),(43,828762947890954327),(50,9482765964655509372982),(51,544755581670555037872449192071),(52,8187772975),(53,563012082942533698),(60,1126023616599310495),(62,9445872500154771431508),(68,8154397726069541183630),(70,8389255239),(73,68725315854406),(76,113812205461658),(79,7932924208295196221575),(80,1567320846489067599),(81,270246217769164845),(82,139104932864183),(83,309514329667076999896671682592),(84,9445746394417134674079),(85,2150170653798176453410861072367660),(86,309517049897745089800708833342),(92,1135007168165814326),(93,10773348923201055662084),(94,9335097462319832727720),(95,110016861775403971802210345),(96,11544101029),(97,15302230181),(99,14362476560),(100,16107044951),(102,138555177050236),(103,8389042221),(105,1753246),(106,4612163453319438155793),(108,102266259734690),(112,139100905914530),(113,95668787273862),(115,77380587633858430155210914),(116,7584096297),(117,6241755206),(120,1080981564823355433),(121,16711860310),(122,9076770979996205637767),(123,3691421737),(124,7584129111),(126,2150173131189928875084352686768172),(127,8389058613),(128,57733070850102169126928520),(130,1139534411453857808),(131,1819516378978623520),(133,1806001728584532012),(134,5131726960332933441426692101390397),(135,123709488152735),(137,7583809595),(138,9445854494552758124749),(139,15034138720),(140,8191327264457878913183),(141,608044229986000974),(142,1153054010859258061),(143,131947905581104),(145,34088551882759),(147,7583957039),(148,12281905236),(149,1139547610023682263),(150,1842030525267910688),(151,309517049897758600600194924606),(152,42041865953991546390555383056441679926),(153,77380587552798587014054061),(154,11275640973),(156,1085481871016599694),(157,68726724984885),(158,14362394709),(161,136904298946775),(162,62127776063527),(164,4161118240),(167,138555176222816),(170,279806488991811963850456473632),(172,1097841),(182,9150666050372171538449),(184,277330607474187983474303238160),(192,963839046244286517),(194,68723033874464),(198,1819512527668027438),(201,11953940565911115702276),(209,15905628245),(210,6510272567),(213,9445872513899338105005),(214,563017029201076269),(215,104465954168998),(221,139103053660244),(227,6494042131301458346120),(228,1966214),(229,999899184713949326),(230,626473226191728011716364353695),(239,20605184110272661353157096541172285472),(240,131956026753228),(244,3691397167),(247,304565289740626086699383488578),(248,1026944425064693846),(251,68727060684848),(253,12819210398),(261,1097795),(262,32039855016569794759639046),(263,1837520330114523198),(264,32947139749152568278827012),(265,1966147),(266,13221773446),(267,13355991174),(268,118761685303350),(269,1859718),(273,1117016417478754424),(274,8855464076159572541494),(275,68725584339004),(276,55531041890309),(277,16711606356),(278,1671365),(280,860288145685758111),(281,6577315908),(286,117661570228367),(290,6510313551),(292,53331481591816),(294,981897982156128310),(295,15053020595190753755202),(296,483381),(297,13758644358),(300,13892862086),(301,9445872500154771898583),(302,454910295635566633),(303,14698168454),(305,117657476079702),(308,8389238854),(315,53330340814865),(317,1067476821644869837),(319,75264524615085071064031439),(323,1085469776657268881),(326,1842030525603495980),(327,7584014415),(329,596754806677513955429988835464),(330,8302025743848468627615),(331,8389402709),(338,1108005919353659551),(341,508967237811183693),(345,101167351472215),(358,596759036774116911270664585303),(360,851277647225020558),(361,67077793251375),(368,9335137992517053178015),(371,122060287959238),(372,62125628563493),(373,1031390842704961553),(374,60479448334398),(383,6376087637),(395,269902968640626434002379194434),(396,6510313489),(407,8191178622027722645649),(417,972895179605418070),(420,490921499461754888),(431,9335178530961349091516),(432,1153045214430683343),(436,62129789829217),(437,110016861820450416187842604),(446,55531578957860),(447,1097815),(449,1108009218089877719),(454,779215654939140231),(456,309519165997544756919495245870),(457,6577184815),(464,9335115471767988977758),(466,53330475032593),(471,12013838389),(473,16107004001),(476,68723436593188),(479,307041169819174328701557522498),(480,9445872500154570563743),(484,67076719501380),(485,9187564043776003080376),(503,3557171245),(505,8188182583),(507,508967235126427693),(512,745559),(513,9445818460806795092077),(514,8389484597),(520,477432143741042694),(526,4095582550115855319084),(527,2751758353),(538,277331515939669825596911108140),(542,901179),(548,68725852823612),(549,122105418945721022875549702),(560,68725987008559),(566,4026925103),(583,1751958533056086060),(586,1823994134176776196),(587,3318039),(590,62128917299292),(593,262470492037476332793191841836),(596,123154966913120),(600,6510329873),(605,7584071771),(607,1819512527466643500),(608,999917328870719671),(610,62128917037073),(611,101167351603294),(612,138001058816094),(613,7583875134),(614,3318085),(615,14942340130748496445506),(616,3318109),(618,1097835),(620,15301918820),(621,68726724976693),(622,10773348928149529100292),(623,837766848812695697),(624,1097812),(626,16912531580),(633,14362394710),(634,12214911030),(635,15033483360),(644,53330877685777),(645,3557138473),(649,1294470),(653,262472306053458114634320543810),(658,14429282358),(664,77380587521267341636304957),(687,6308716599),(692,262463237818372264577114382342),(698,9187527987483609169974),(702,1117012568181407864),(707,7181353014),(718,139104060399804),(719,454896551270432809),(722,860283745827127432),(724,16644096120),(725,1842034377115516977),(730,4501428941833227485228),(737,1008906378532003881),(742,8191178622027722645646),(743,140754200232119),(747,136903694672008),(748,1153060609606852813),(753,1153058408905801936),(754,9445872489157440684194),(759,7584071767),(760,8188207166),(761,26391030841351),(762,936836143399403655),(764,1067421288924741716),(766,7382802502),(769,9335137996365948010692),(770,8389509214),(771,1108009217821393055),(772,62128917086216),(776,8389378103),(777,67624193400865),(778,3691421732),(779,30240126607365),(780,9445872508951536042172),(782,7584071742),(785,1135044007711178792),(786,6510305342),(787,116010826260646),(788,6308741171),(791,4026982453),(792,8389361724),(793,8389492796),(796,8265105224756295360654),(797,53332153090118),(799,999912929481711761),(800,46733808074805),(801,16644751480),(803,139102919516319),(804,9335097462319832735908),(806,55531041890345),(807,62126568210477),(808,53332018831392),(810,3691421734),(814,136903896260767),(817,50583239565348),(818,8389361717),(820,4027015221),(822,1026920776303419446),(823,9445872501254350430382),(825,990895284665180300),(827,3557138464),(828,9076806988449306116159),(830,46733808017444),(831,9335097462319832473764),(833,563017030140862524),(836,15302574180),(837,8302025743849005637831),(838,1139540462862303411),(840,7674561686727914750087),(846,138003206561990),(848,67),(849,7584186416),(850,7584096343),(851,9445746394417134698655),(854,222108462866476),(855,1630351),(858,16107036756),(859,74357129229046807056924815),(860,9445872500154570481852),(865,68723033899040),(866,16913186940),(867,131951059410985),(870,7248584789),(871,7382482982),(872,792725353370058887),(875,1130533264211607716),(876,119861130412236),(878,119860794851527),(880,53332421550112),(881,77380587570808037050081478),(882,307041169708493863709275947074),(884,138003206561854),(885,9150589481488032718968),(886,62128917176382),(887,3691388975),(889,508960089911697440),(890,14362787894),(892,68725651243067),(894,8187682863),(895,6308634671),(900,7248584740),(901,6577446991),(902,7248584772),(903,876638),(905,770107),(907,67076719501344),(908,8389091360),(910,118761684983879),(914,2271899778577775274351287710793772),(915,1819512527466668073),(917,262471701406026817888745537580),(919,1139547059999326328),(922,116004651442244),(923,12818563155),(924,14942340134597927993410),(928,8389533758),(930,6493970066010503446663),(933,68727664902197),(935,828762945139515479),(941,68725986992181),(942,9445872513900143747292),(944,62128917299232),(945,9335174032860353593528),(955,3691397142),(958,4026982448),(960,999917878962151559),(964,8389533751),(965,138003609223383),(966,1013428677844263047),(970,62129789599785),(972,1085480221950484616),(974,136355080077353),(976,1107986125593821247),(977,9335137994716412084412),(982,7969961814929762754695),(983,1013430876934635615),(986,12684951717),(989,1139547610023649464),(994,123314344747336099095494722),(996,55528894382085),(999,7382802519),(1001,131951059804241),(1003,1139548160517742780),(1004,1153054010859307213),(1007,10256777048639016419346),(1008,999917878961578119),(1011,9335174030110970544343),(1012,136903760986196),(1017,62129789739056),(1020,999917878962176183),(1021,55528894382121),(1033,55529364168745),(1039,8191250685120124018823),(1046,8188207151),(1048,1842030525804879918),(1049,6308945982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507005,get4 s2507005 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507005 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x25c04d80810b49 0x85c40f802b0076 0x14d409882f505ce 0x94c01d85a48263) (w 0x114048808f01c2 0x4fe36b84688123 0xb44033864d0b0a 0x11c02d8535000a)) (q (w 0x114348827104ea 0x1dc26f80190076 0xec023805b012a 0x93404880450afe) (w 0x94c29a8647068e 0x191c1a3824d0a6a 0x1dc040810080cf 0x4c404b809b071a))) (q (q (w 0xec29a86f500ce 0x932033c4f5008e 0x1462048c3290642 0x1ba2048c09100ce) (w 0x13641e6846903d6 0x138400084f30c9a 0x6401d800500e2 0x48c20841018082)) (q (w 0x1384023851c8263 0x3641ea859c8297 0x1ec143805b0092 0xf4c0bb800e80f7) (w 0xec03d800b0f32 0x142007c009011e 0x1460bb828700ee 0x136430c83fd0179)))) (q (q (q (w 0x138400c80050c9a 0x1c410c407b8436 0x14403140718202 0x1b6403d807100ba) (w 0x23c007825304be 0xe64301400f8012 0x1c6004821480a3 0x1b3203dc4310f41)) (q (w 0xc1c33140bd8422 0x4d420f800d001e 0xe1c00c80af0f6a 0x86c0e48051079a) (w 0x96427284e100e2 0x434320400d8012 0x1364110815909aa 0x1394270820b001a))) (q (q (w 0x1b8c0d184d8801b 0xbcc193869d0eba 0x72400684f708fe 0x97c36c84e1042e) (w 0x2412c825309ca 0x3e1a38780801b 0x1c92028c3a70869 0x5040104071874e)) (q (w 0x4060ec813a8043 0x24a034c44700d1 0x6fc00c40938472 0x6209ac443021b) (w 0x5e400c413b873a 0x5360bd80188283 0x620a9c39b0031 0x5fc00c41578732))))) (q (q (q (q (w 0x5860ba801882b3 0x620b1c1730031 0xf400c40418082 0x5960dc8018807b) (w 0x6206dc0db0031 0x3ec00c40dd81ba 0x66081801881f7 0x302071c0e501c5)) (q (w 0x3940c140c181ca 0x5be07283a28207 0x7020b9c0e5073d 0xfc40b640e581ca) (w 0x36006800482db 0x5d60ee83490c65 0x3627082970019 0x85c006810f09ed))) (q (q (w 0x4dc060400d8a26 0x110209bc381070a 0x4dc21682f5021a 0x24006813c82ef) (w 0xbdc1e5413d89c2 0x9720bcc10d0276 0x1bf40b8417b83b2 0xa0422480a682e3)) (q (w 0x17aa053c35706b6 0xd408b417d8f2a 0x5940d9403585b2 0xb4c251417f8862) (w 0x111c1898333069e 0x63e1f485fc8307 0x5860a6816101b1 0x1b425580030175)))) (q (q (q (w 0x7440eb8497091e 0x35c0cc819b031a 0x2ee0c481a70352 0x9fa06bc00b0279) (w 0xd0428e419785e2 0x3740d7419d8b5a 0x18c011805e8347 0x17e31985c88047)) (q (w 0x1d20d3c1d70c9d 0x1eb409e41a98082 0x5cc08641b580ea 0x26a0b9c43f0876) (w 0x5820dbc2e70d5e 0x5940bf8019032a 0x187438e84ca8033 0xf8402a84ca82c3))) (q (q (w 0x4e009861480ab 0x4f20dcc1d50cd1 0xf43a2403f807e 0x18141c980aa837f) (w 0xdbc20e84730bfa 0x2dc1bc40ab888e 0xf407d40b7878a 0x16ac127403d81ba)) (q (w 0x8a411980bc8383 0x2f605d836f0442 0x29a0e1c18903d2 0x1402053c1d90622) (w 0x13406b40918122 0x4c30b8608838b 0x6e402881008393 0x40601f807480a3)))))) (q (q (q (q (q (w 0x17ca0dcc1bf09c1 0xb2c20b40d181a2 0xcc10641918322 0x6fe0ea86f88067) (w 0x136a0e9c1df06b5 0x5520edc10900e2 0x77e28e81dd8de6 0x77c32381dd0b75)) (q (w 0x191c29441dd8ec2 0x7761d981dd0bd6 0x79c31881830ec1 0x8142d985b702ce) (w 0x7740ec80a70412 0xbba053c6a105f6 0x10c411d80dd0c4e 0xecc187815482cf))) (q (q (w 0x60e3b082af06b6 0x1ad41b4826f02a9 0x1d841ad83b30306 0x20c20c1c2af0d42) (w 0x1ab410282070042 0x93c26781dd8cee 0x177413e86e10ca2 0x35c35081830b6e)) (q (w 0xecc0aa40a7814e 0x1a8405382650ec2 0x1ce42ee81dc82ab 0x1a843708333049e) (w 0x14a20c1c2650bba 0x38406c808f00ee 0x18c2f581630282 0xc1c1888041008a)))) (q (q (q (w 0xd641ab829f0fa6 0x29c0aa85b70306 0x77412740638012 0x1a8439c86510dc2) (w 0x1492053c3330ca2 0x29c1d683a907e6 0x4c60f58130814f 0x1cac35686ff040d)) (q (w 0xd641508677099e 0x30a0aac6510dc2 0x55200cc01902ae 0x29e35080a70e1e) (w 0x61438c80d502e1 0x1382061c4470d86 0x1b206ac16502ce 0x128438684dd0006))) (q (q (w 0x744247810b0956 0x81c0a482050dde 0x15fc0c4877703d6 0x9bc06b801b01aa) (w 0x99413580eb0492 0x16cc35082d90dca 0x191c19683330656 0x182001c51d0b76)) (q (w 0x56400dc799038a 0xa7c282806d8082 0x191c001835b0632 0x1a841f880c30b76) (w 0xe28e83330b66 0x564020814b00c1 0xd6414f82b10a0a 0xe03180a70006))))) (q (q (q (q (w 0x1e6400d82bb01ad 0x594263406382b2 0x29e1a885290a32 0x19e2c780670a01) (w 0x5940d181f501cd 0x2400640c38012 0x59426480c3001b 0x10cc24480a700ce)) (q (w 0x1d6c1838351069a 0x131c2f540c3813a 0x29c03381650186 0xd44183875b013a) (w 0x7ac00e81c2814f 0x760c487770caa 0x37401e81fb0031 0x5640b2800d0346))) (q (q (w 0x2427c85190082 0x5940d1813c8033 0x11dc090841c807b 0x19c01e81e50462) (w 0x1c4c00e80a70032 0xd44184830f0e1e 0x27435082d9060e 0x3200cc0090eb6)) (q (w 0xfcc2c3400d8236 0x3200ec3ad0752 0xb6400e8019048a 0x4c003400d8006) (w 0x48c3ef849f05ae 0x1e01281890d42 0x8c402181410371 0x2404e851d0a0a)))) (q (q (q (w 0x18742db4013807a 0x16ec020864700c6 0x7ac308851d0a0a 0x44a00cc351013a) (w 0xaac26e404383d6 0x123c25183e10956 0x7240d381450086 0x191c03185b7055e)) (q (w 0x189407f80410b76 0x19540f5851d0a0a 0x6242c885b3013a 0x4c2bf8019048a) (w 0x11da001c00d0006 0x302006c4710c26 0x8b409b40138266 0x1432009c0130652))) (q (q (w 0x78428483470c7e 0x19fc324821d0462 0x14a43238013070a 0x5bc07480090b16) (w 0xd3421984890006 0x8c404581aa8027 0x26c04b81f50cde 0x7841a384c10d5e)) (q (w 0x109c2c585290c8e 0x3a400484210bb2 0x10cc24480030026 0x2bc33e4013869a) (w 0x4dc10e822d0c92 0xf84157817c8033 0x1d6c00180130bd6 0x3a432685da8027))))))) (q (q (q (q (q (q (w 0x18a2009c0030026 0x128a021c18700f6 0x91c17f8285028e 0x194402c81d103ae) (w 0xe9401b82b10962 0x16604e816904ee 0x13409c83470b99 0x22203dc0090576)) (q (w 0xaec02680970396 0x14040338091068e 0x1d6c02c85190b1e 0xc35082d90b0e) (w 0xb426040138026 0x6cc19581f501c6 0x108c21284c90362 0x4b43e2402d8862))) (q (q (w 0x1072044c33306a2 0x3418783090a16 0x3604481550e26 0xa9c1a9812d049d) (w 0x54435b408b865a 0x24621881f50136 0xce1218033048d 0x8dc177820d0e69)) (q (w 0xcb40458033045e 0x9612280250656 0x1c9c019c0d10821 0x7fc019408b899e) (w 0xd54153808b0c4a 0x91401281550e26 0x17d41294025801a 0x92019c0450582)))) (q (q (q (w 0xb642c380030d42 0x35a009c0130862 0x24323807b0066 0xb6400e800c804b) (w 0x4c2006c0030d42 0x3416c801d048a 0x1dc04c400d8026 0xce07485b68027)) (q (w 0x87428480250a09 0x16c42fc85bb027e 0x1fec0e781d9015e 0xc28e81990336) (w 0x74a03bc3f1001a 0xdc15887170492 0x11540128505013a 0xdaa03dc5b30a3a))) (q (q (w 0x1ec2dd81d91026 0x1a840f6828d09de 0x142c1f8800d0b66 0x1ec2dd408b8006) (w 0x18a41a8820503b2 0x1dc207818b0116 0x1a840068033060e 0x64c1e440338006)) (q (w 0x13b40598071099a 0x75405f83b90b3e 0x111c084818b09b6 0x15fa038c30b0626) (w 0xfd2019c00d0066 0x4841db84a307ca 0x36c07080d908d2 0x6c40d78425032a))))) (q (q (q (q (w 0x240f681e703ca 0x1bb4267810680ef 0x20c203dc30f0612 0x70423b820307ce) (w 0xc3c18486ed0f8a 0xd4430e408b86a2 0xb640d0858700f6 0xc2418380770d42)) (q (w 0x6842c38431061e 0x1de35082af05b2 0x1bac2be81670b51 0xf40fa81f30bca) (w 0x59403b409b8c8e 0xbd401f85d680ef 0x26a03bc0770bd2 0x434080409b8012))) (q (q (w 0x22a057c2f5014f 0x1ee03d83510abe 0x1ec045c0af0b19 0x7ac045407b8d42) (w 0x1de03b83b300f6 0x1de03b80af0bd1 0xe203dc10d0351 0x107423b40398276)) (q (w 0x7ac128818d0e72 0x7a2045c62f03ae 0x169c2f0808b0312 0xc2418780770072) (w 0x10432380628117 0x18e04e850f0a56 0x1dc01c808b0b19 0x2ce0f2803c8117)))) (q (q (q (w 0x94287815f040d 0x81205fc52b0166 0x11da061c5e11062 0x30a06ac33307d2) (w 0x2cc06a87c5017e 0xe42d385e10116 0x1dc01c806300ee 0xac4036850e8073)) (q (w 0xe42dc406d853e 0xc6c268810680ef 0x4ec3f4843a8117 0x10b401c82d908f6) (w 0xcb425d40b380ee 0x9bc1fa408b8116 0x22e15785b30116 0x27428287e900f5))) (q (q (w 0x1154045407b85b2 0x1ec05986b50b6e 0x1f9a01cc03900ee 0xc442dc40778276) (w 0x40203dc0390bda 0x29a045c62305ea 0xc4403d82d90fd2 0xe601c807b0116)) (q (w 0xc4409480f70171 0x30203dc03908aa 0x3a401c408b83c6 0x224258409d8bd2) (w 0x169c2f080250a1e 0x27401c85b90a56 0x1632044c07b0bda 0xe4044809d81ee)))))) (q (q (q (q (q (w 0x276012809c8113 0x2ce17a81bd0369 0x3dc05cc22b0afd 0x3060448039017f) (w 0x30e05980f70b15 0x356044803901d2 0x19b428480670a31 0x1f9c2e7839701ee)) (q (w 0x19e17a830708f6 0x3dc06dc0b30b1d 0x22406a80c100ce 0x16ba01cc03900f6) (w 0xe405f810d0f76 0x50c08e80d680cf 0x1ee17881970902 0xa5408c40898b5e))) (q (q (w 0x67428e80c183ca 0x16dc17882d90e82 0x19c0a780890b5e 0x1da033c039060e) (w 0x11ec17a85cf0b86 0x4ac08a80d680ef 0x1de23d8077032e 0x160a044c1eb02c1)) (q (w 0x29c06ac0f70166 0x1b5a071c03905ea 0x176413886b90116 0xd8406b817307ae) (w 0x11f4095842d0bc6 0x38c3dd810d05e2 0x1de01c830700ee 0x22e15c82bf01ad)))) (q (q (q (w 0x5dc317866d0449 0x1b7401382710872 0xd941b184270d16 0xd04303810f0cba) (w 0x2cc17881d9085a 0x1e2428c402780f6 0x1ec05980270a52 0x1dc0a78067060e)) (q (w 0x1e2013c0e30072 0x19e16783830832 0x120c234809101c1 0x1de00487f90846) (w 0x20c3eb80ff0bd9 0x1634357878b012e 0x35c15e827b00ee 0xd941b1868b00ce))) (q (q (w 0x1de1798341021e 0xc1c01c85d30a56 0x58c0e34027804e 0x1e600480d88073) (w 0x8c203dc00901c1 0x242f240918012 0x36600481cc8167 0xa1a070c009065d)) (q (w 0xbc2d440098012 0x1340e580610522 0x19cc0594061868e 0x15f4022803900f6) (w 0x191c02080610e5e 0x13142f680c50a1e 0x16340f5875b0caa 0x59404d40398b72))))) (q (q (q (q (w 0x18633285ec8083 0x17a401380390082 0x14ac07484890ba6 0xd6a01cc5d30bd2) (w 0x9c031864700da 0x14aa020c02700c2 0x9c18c850f013a 0x9c295804100c2)) (q (w 0x16a201cc5d30072 0xbcc03b8223001e 0xbcc3c640398072 0xe601c852a8083) (w 0x86065802101d9 0x352030c0af0071 0x2a436e406381d2 0x182036c10f0d4e))) (q (q (w 0x1b428c407781ee 0x50c17a80a508fa 0x1b433280cc80db 0xe4030806300ee) (w 0x18401c80c3004e 0x43409d844080c3 0x15d2031c2f5085a 0xfc407b857f0c9a)) (q (w 0x19942c7406d80c6 0xbd403687e701ee 0x199406d406380c6 0x18c0de87630342) (w 0xe403082f5085a 0xc5c22e4027804e 0x8f201cc4470c62 0xb7a030c6390536)))) (q (q (q (w 0x18611780610e6e 0x190a031c1f50525 0xe44351406d804e 0x7b40f3828f066a) (w 0x1de0b585ef0e82 0x45c03686a501e5 0x3cc00085b7004e 0x7a04dc02700da)) (q (w 0xbdc23e813502a6 0x33405c80f70172 0x9c07980010136 0xbdc053401f80da) (w 0x7a04dc06d0136 0x5c350809b00ee 0x3242e2401f804e 0x15a200fc01f004e))) (q (q (w 0x69405c407780d2 0x26e0368027002e 0x7c03680bf02f1 0x4013809b022e) (w 0xfda00bc027002e 0x342db401f824a 0x41428e4027802e 0xaa40f7861c80db)) (q (w 0x49c0f6882d0546 0xfbc174819e8137 0x16ea00fc3e1003e 0x1df204ec017001a) (w 0x2da051c1d70146 0x6b431d40a586de 0x100401c40a7888e 0xe60ec80010126)))))))) (q (q (q (q (q (q (w 0x118425f8071037d 0x8425140718002 0x9a400881db006e 0x2d41dc80aa8043) (w 0x9a426780710042 0x8d400084010126 0x29c01b80108043 0x9a401080a502ea)) (q (w 0x8d400084010126 0x860e7868c8023 0xfac06581ed0d9d 0x1014109806a806f) (w 0x76403b406b87e2 0x146067805080e3 0x13e08b804f0b91 0x1d3a03bc1650201))) (q (q (w 0x3fc37a409382ca 0x1bd40d28034814b 0x24c01ac0a50d8a 0x16cc35080388127) (w 0xaca01cc0930002 0x1b62049c03502ca 0x11fc19387d905c2 0x3741958056814b)) (q (w 0x11fc03e84e1014a 0x8d406980550192 0x45c000803502ca 0xd601c86c50126) (w 0x111c350812f08bd 0x17040f581d90eb6 0x14201cc0350b5a 0x1a8428d808d031e)))) (q (q (q (w 0x1a422386830b82 0x23402a405783b2 0x1704350851b00ae 0x117c186831502ca) (w 0x111c2d681d90d06 0xe601a80390b02 0xc3401c80cf0b69 0x764350845f062a)) (q (w 0xe601a84470b5a 0x107439c820f05d9 0x944225830f1062 0x189405d80070c5e) (w 0x28c2e085ad0d42 0x7ac091818903d2 0x1c2c1df4057806a 0x1874205840d089a))) (q (q (w 0x15c02785c50be2 0x7ac01c85c10d42 0x40202bc0350b5a 0x594219834d05f2) (w 0x1f600b80570dea 0xa1417f801f01f9 0x1a8404d8055098e 0xf8421e85c10b5a)) (q (w 0x1bd40b2804f0b8a 0xd401c807d00ae 0xe00b8003003f 0x16dc23f825b0a61) (w 0x16bc17980890332 0x2f42dd40358312 0xe600f812305b2 0x113400380a1077d))))) (q (q (q (q (w 0x125426882cb0322 0x2ec1b787c90896 0x7a40918039006a 0xc350818903d6) (w 0x1e00f82d9003a 0x7940b080650781 0xbcc28c8341036e 0xc003858f0b06)) (q (w 0xd040604007803e 0xbcc1838519015a 0x160c318822704de 0x3fc0ec874b0afe) (w 0x111c00f82d90d42 0x1e00384050006 0x3740bf83af01f5 0x1dc179816509ee))) (q (q (w 0x174201ac01f000e 0xd40a681410952 0xbcc2908091007e 0xc003803d00ee) (w 0x3dc2bf4003803e 0x1e00b8003001a 0xa00fc0f70005 0x47a003c0070b86)) (q (w 0x114012805b02b6 0xec03880d7013a 0x142c00a800f008e 0xcc18c84e10a0a) (w 0x1a84006851d054a 0x1c0d085870862 0xd600b800305b2 0x9f400540398a42)))) (q (q (q (w 0xc1c194803d8822 0xf340e7859d08d2 0x58401b85d10ad2 0x175432685cb0dd2) (w 0x1a84285801500e2 0x574236403f8006 0x8433c40478006 0xcac021803f0332)) (q (w 0x172c1eb87f901ea 0x1c42ea83290c9a 0x161c350850b002a 0x35c00182d90342) (w 0x8621882a5001e 0x108c215809f01b1 0x172c2ea83290042 0x3c326807101ae))) (q (q (w 0x1a8427b85af002a 0xa9416c81a10b0e 0xe4001850b0862 0x9a007c007006a) (w 0x76404e802501d2 0x11bc3f940218006 0x9c24e816b00a6 0x84318809d004a)) (q (w 0x147401983190a0a 0xc00381a1001a 0xc8401e400d802e 0x8600a83070652) (w 0x142c35080470ad1 0x37c06c40258006 0x9e0d881af084a 0x9c0fa802d01b1)))))) (q (q (q (q (q (w 0x1c42ea80210a42 0x142c32680150b96 0x342d7807309ee 0x6842188587001e) (w 0xb6400186a1000e 0x35c15e8482800f 0x10cc345836506c6 0xd0408782f3002e)) (q (w 0x13e40b68528801b 0x1b1c07780b503e2 0x2c29686b908fe 0xc401d87e10676) (w 0xbcc21980e500ea 0x1c401281cf0082 0x5435082d9003a 0x5c001850b027a))) (q (q (w 0xbac291400f800e 0x147427c85290c9a 0xe0c00586b908fe 0x73c02082f30862) (w 0x5416c801d004a 0x8600b8003027a 0x12403f81110205 0x11402e8023011e)) (q (w 0x1ae423f80210116 0x1bc00583250a5a 0x3c21881b50706 0x740388025039e) (w 0xb6400186a10a16 0x1c020801505e6 0x1f5c006400f827a 0x25c192827b0106)))) (q (q (q (w 0x19c015878b0016 0x104007810f0682 0x1e00382f3027a 0x1bd2005c8130005) (w 0x1712006c007003e 0x18a007c007009e 0x1ec13b850704c6 0x1c08b8003039e)) (q (w 0x7600385ac802b 0x45c00186a100b1 0xff400d401f800e 0x108422980190012) (w 0x167430c846900de 0x26200dc3cd0006 0xaec09c8091010a 0x6c19486d9009a))) (q (q (w 0xbe41a180150b3a 0x10cc069801f018e 0xf3400b80070b82 0x6e3268688802b) (w 0x74001800d002a 0xa00ac0070b92 0x1c00a811701e2 0x5c1758002802b)) (q (w 0xa7c3d783a0803f 0xf843518795076e 0x86193800302d6 0x641db842106bd) (w 0x10cc0b786a30042 0x6600b800302d6 0x22c04385f50279 0x384025833d012a))))) (q (q (q (q (w 0x640f1807b0122 0x34069801f018e 0x741a6804f001e 0x6c00a80070b92) (w 0x3e001801d000e 0x45c00780070301 0x5ec0284015800e 0x764318831500d2)) (q (w 0x1c00780030b5a 0x5ac0fb83908033 0x1a405681e70032 0x17c318830d062a) (w 0x541a681d90b5a 0x1c2e080030d42 0x1e2007c00f08aa 0xaec09c80910026))) (q (q (w 0x1a840084013809a 0x79404080948023 0x2401780290da2 0x1324270806f08ea) (w 0x4234844508a6 0x261e6800d001e 0x1ec031803b06fd 0x56006800f000e)) (q (w 0x6ec00983ed0599 0x12c406380150012 0x3419885b700c2 0x16ec003811701a6) (w 0x1072004c00f0002 0x1a841be87cf0802 0x3600180b5001e 0x341ab81fd1065)))) (q (q (q (w 0x242d8800b03ae 0x1c08b83310e26 0x15a2004c00f0002 0x1e8c06880b1039e) (w 0x1b41938169083e 0x400185b30d42 0x16ec0018037001e 0x2400780010b6e)) (q (w 0x1c2416184028017 0x107c3ce80c70f9e 0x11fc00585b1016a 0x1c21985b70012) (w 0x3c00085bb0006 0x5ac08f4009802e 0x241f88003022e 0x1e0078001000e))) (q (q (w 0x16ec036801f0011 0x1e003800f0002 0x2400380f90b61 0x42003c00f0002) (w 0x400180070b66 0x3c003806b001e 0xa 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h28 h32 h36 h44 h51 h52 h58 h59 h63 h64 h74 h75 h76 h78 h80 h96 h100 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u78 (R u76 (R u74 Z486 74) 76) 78)
  have u66 := (R u78 (R u76 (R u74 Z496 74) 76) 78)
  have u90 := (R u78 (R u76 (R u74 Z497 74) 76) 78)
  have u106 := (R u78 (R u76 (R u74 Z498 74) 76) 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507005 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1620 32),Z2904,(R u1 Z3 1)⟩,⟨(R u78 (R u74 Z702 74) 78),(R u37 Z1960 37),Z3307,(R u78 (R u74 Z702 74) 78)⟩,⟨Z1039,(R u37 Z2290 37),Z3902,Z1039⟩,⟨(R Z1229 u96 96),(R Z2588 u122 122),Z4055,(R Z1229 u96 96)⟩⟩,⟨⟨(R u1 Z104 1),(R u36 Z1726 36),(R u121 Z2939 121),(R u1 Z104 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2016 36),Z3427,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1076,(R u78 Z2365 78),(R Z3972 u15 15),Z1076⟩,⟨Z1341,(R (R Z2697 u100 100) u115 115),Z4094,Z1341⟩⟩,⟨⟨(R u76 Z184 76),(R u36 Z1819 36),(R Z3102 u122 122),(R u76 Z184 76)⟩,⟨(R (R Z930 u66 66) u90 90),Z2053,Z3525,(R (R Z930 u66 66) u90 90)⟩,⟨(R u21 Z1133 21),Z2415,Z4002,(R u21 Z1133 21)⟩,⟨(R (R Z1442 u90 90) u96 96),Z2768,Z4127,(R (R Z1442 u90 90) u96 96)⟩⟩,⟨⟨(R Z404 u80 80),(R u101 Z1901 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z404 u80 80)⟩,⟨(R Z984 u115 115),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3747,(R Z984 u115 115)⟩,⟨(R u32 Z1191 32),Z2482,Z4030,(R u32 Z1191 32)⟩,⟨(R u78 Z1536 78),(R u63 (R u51 Z2811 51) 63),Z4156,(R u78 Z1536 78)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2909,(R u65 Z26 65)⟩,⟨(R u78 Z706 78),(R u37 Z1971 37),(R (R Z3315 u96 96) u127 127),(R u78 Z706 78)⟩,⟨(R u21 Z1046 21),Z2330,Z3909,(R u21 Z1046 21)⟩,⟨(R u57 Z1239 57),(R Z2593 u122 122),Z4060,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z126 65),Z1732,(R u121 Z2943 121),(R u65 Z126 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z2023 36),Z3475,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1083 21),(R u78 Z2375 78),(R Z3977 u15 15),(R u21 Z1083 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 (R u21 Z2716 21) 37),Z4098,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z332,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u57 Z3111 57),Z332⟩,⟨Z942,(R u57 Z2070 57),Z3613,Z942⟩,⟨(R u21 Z1144 21),(R Z2429 u127 127),Z4012,(R u21 Z1144 21)⟩,⟨(R u85 Z1475 85),Z2777,Z4131,(R u85 Z1475 85)⟩⟩,⟨⟨Z532,(R u37 Z1908 37),(R Z3209 u122 122),Z532⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z2219 u75 75),Z3810,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1199 32),(R Z2486 u80 80),(R Z4037 u90 90),(R u32 Z1199 32)⟩,⟨(R u32 Z1558 32),(R u63 (R u51 Z2823 51) 63),Z4162,(R u32 Z1558 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 (R u1 Z1677 1) 37),(R u57 Z2926 57),(R u1 Z39 1)⟩,⟨Z766,(R u101 Z1985 101),Z3321,Z766⟩,⟨(R u85 Z1062 85),Z2341,Z3916,(R u85 Z1062 85)⟩,⟨(R u57 Z1251 57),(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179),(R Z4081 u106 106),(R u57 Z1251 57)⟩⟩,⟨⟨Z141,(R u36 Z1770 36),(R u121 Z3041 121),Z141⟩,⟨Z894,(R u36 Z2029 36),Z3496,Z894⟩,⟨(R u85 Z1106 85),(R u63 Z2388 63),(R Z3983 u90 90),(R u85 Z1106 85)⟩,⟨(R Z1390 u75 75),(R u101 (R u85 Z2742 85) 101),(R Z4116 u106 106),(R Z1390 u75 75)⟩⟩,⟨⟨(R Z352 u69 69),(R u101 Z1889 101),(R u121 Z3137 121),(R Z352 u69 69)⟩,⟨(R u51 Z946 51),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3663,(R u51 Z946 51)⟩,⟨(R u85 Z1167 85),Z2439,Z4020,(R u85 Z1167 85)⟩,⟨(R u32 Z1501 32),Z2792,Z4137,(R u32 Z1501 32)⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),(R u101 Z1932 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u76 (R u74 Z606 74) 76)⟩,⟨Z1016,Z2255,Z3823,Z1016⟩,⟨Z1205,Z2541,(R Z4042 u90 90),Z1205⟩,⟨(R u63 Z1571 63),Z2859,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u101 (R u65 Z1703 65) 101),(R u121 Z2935 121),(R u1 Z91 1)⟩,⟨(R (R Z773 u75 75) u80 80),(R u101 Z1996 101),Z3327,(R (R Z773 u75 75) u80 80)⟩,⟨(R u85 Z1068 85),(R Z2353 u14 14),(R Z3965 u15 15),(R u85 Z1068 85)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2686,Z4086,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z162 u12 12),(R u51 Z1782 51),Z3096,(R Z162 u12 12)⟩,⟨Z903,Z2046,Z3519,Z903⟩,⟨(R u85 Z1111 85),(R Z2404 u15 15),Z3992,(R u85 Z1111 85)⟩,⟨(R u76 Z1428 76),Z2764,(R Z4121 u106 106),(R u76 Z1428 76)⟩⟩,⟨⟨(R Z378 u136 136),(R u101 Z1894 101),Z3178,(R Z378 u136 136)⟩,⟨Z957,Z2170,Z3670,Z957⟩,⟨Z1180,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4025,Z1180⟩,⟨(R u32 Z1513 32),Z2797,Z4143,(R u32 Z1513 32)⟩⟩,⟨⟨(R u78 Z648 78),(R u101 Z1937 101),(R (R u63 (R Z3237 u59 59) 63) u191 191),(R u78 Z648 78)⟩,⟨Z1033,(R (R Z2270 u100 100) u106 106),(R Z3897 u15 15),Z1033⟩,⟨Z1220,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z4047 u90 90),Z1220⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2906,(R u1 Z5 1)⟩,⟨(R u78 (R u74 Z703 74) 78),(R u37 Z1961 37),(R (R Z3312 u96 96) u127 127),(R u78 (R u74 Z703 74) 78)⟩,⟨Z1040,(R u101 Z2317 101),Z3905,Z1040⟩,⟨(R Z1230 u96 96),(R Z2589 u122 122),Z4056,(R Z1230 u96 96)⟩⟩,⟨⟨(R u65 Z115 65),(R u36 Z1727 36),(R u121 Z2940 121),(R u65 Z115 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2017 36),Z3428,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1077 21),Z2369,(R Z3973 u15 15),(R u21 Z1077 21)⟩,⟨Z1355,(R (R Z2698 u100 100) u115 115),Z4095,Z1355⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z3104 u122 122),(R u78 Z287 78)⟩,⟨(R (R Z934 u66 66) u90 90),Z2057,Z3545,(R (R Z934 u66 66) u90 90)⟩,⟨(R u21 Z1140 21),Z2417,Z4007,(R u21 Z1140 21)⟩,⟨(R u21 Z1449 21),Z2770,Z4128,(R u21 Z1449 21)⟩⟩,⟨⟨(R Z405 u80 80),(R u101 (R Z1904 u69 69) 101),(R Z3205 u122 122),(R Z405 u80 80)⟩,⟨(R Z985 u115 115),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3752,(R Z985 u115 115)⟩,⟨(R u32 Z1193 32),(R Z2483 u80 80),Z4032,(R u32 Z1193 32)⟩,⟨(R u78 Z1546 78),(R u51 Z2813 51),Z4157,(R u78 Z1546 78)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1659,(R u57 Z2923 57),(R u65 Z27 65)⟩,⟨(R u78 Z707 78),(R u37 Z1972 37),Z3317,(R u78 Z707 78)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2332,Z3913,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u57 Z1242 57),(R u51 Z2607 51),Z4061,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z127 65),Z1737,(R u121 Z2944 121),(R u65 Z127 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2025,Z3488,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1085 21),Z2382,(R Z3978 u15 15),(R u21 Z1085 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 (R u21 Z2719 21) 37),Z4100,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z334,(R u37 Z1873 37),(R u57 Z3112 57),Z334⟩,⟨(R u51 Z943 51),(R u57 Z2074 57),Z3635,(R u51 Z943 51)⟩,⟨(R u85 Z1156 85),(R Z2432 u127 127),Z4014,(R u85 Z1156 85)⟩,⟨(R u85 Z1487 85),Z2778,Z4133,(R u85 Z1487 85)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R u37 Z1910 37),(R Z3210 u122 122),(R (R Z533 u12 12) u15 15)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z2220 u75 75),Z3813,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1200 32),(R Z2487 u80 80),(R (R Z4039 u90 90) u106 106),(R u32 Z1200 32)⟩,⟨(R u63 (R u32 Z1560 32) 63),(R u63 (R u51 Z2824 51) 63),Z4163,(R u63 (R u32 Z1560 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 (R u1 Z1678 1) 37),(R u57 Z2927 57),(R u1 Z45 1)⟩,⟨Z770,(R u101 Z1986 101),Z3322,Z770⟩,⟨(R u85 Z1064 85),Z2343,(R Z3962 u15 15),(R u85 Z1064 85)⟩,⟨Z1256,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179),(R Z4082 u106 106),Z1256⟩⟩,⟨⟨(R u36 Z151 36),(R u51 (R u36 Z1771 36) 51),Z3052,(R u36 Z151 36)⟩,⟨Z897,(R u36 Z2030 36),Z3500,Z897⟩,⟨(R u85 Z1107 85),(R u63 Z2390 63),(R Z3984 u90 90),(R u85 Z1107 85)⟩,⟨(R Z1391 u75 75),(R u101 (R u85 Z2745 85) 101),(R Z4118 u106 106),(R Z1391 u75 75)⟩⟩,⟨⟨Z353,(R u101 Z1890 101),(R u121 Z3138 121),Z353⟩,⟨(R u51 Z954 51),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3665,(R u51 Z954 51)⟩,⟨(R u85 Z1169 85),Z2444,Z4021,(R u85 Z1169 85)⟩,⟨(R u32 Z1504 32),Z2793,Z4138,(R u32 Z1504 32)⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),(R u101 Z1933 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u76 (R u74 Z607 74) 76)⟩,⟨Z1020,(R u76 Z2256 76),Z3854,Z1020⟩,⟨Z1214,Z2548,(R Z4044 u90 90),Z1214⟩,⟨Z1591,Z2863,Z1591,Z1591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u101 (R u65 Z1704 65) 101),(R u121 Z2936 121),(R u1 Z92 1)⟩,⟨(R (R Z775 u75 75) u80 80),(R u101 Z1997 101),Z3328,(R (R Z775 u75 75) u80 80)⟩,⟨(R u85 Z1069 85),(R Z2354 u14 14),(R Z3968 u15 15),(R u85 Z1069 85)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2688,Z4088,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 Z172 76),Z1809,(R Z3099 u122 122),(R u76 Z172 76)⟩,⟨Z906,Z2047,Z3521,Z906⟩,⟨Z1129,Z2409,(R Z3996 u106 106),Z1129⟩,⟨Z1429,Z2765,(R Z4122 u106 106),Z1429⟩⟩,⟨⟨(R Z400 u80 80),(R u101 Z1895 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z400 u80 80)⟩,⟨Z967,Z2183,Z3689,Z967⟩,⟨Z1182,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4026,Z1182⟩,⟨(R u32 Z1515 32),Z2799,Z4144,(R u32 Z1515 32)⟩⟩,⟨⟨(R u78 Z654 78),(R u101 Z1939 101),Z3301,(R u78 Z654 78)⟩,⟨Z1036,Z2276,Z3899,Z1036⟩,⟨Z1221,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z4048 u90 90),Z1221⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2907,(R u1 Z9 1)⟩,⟨(R u78 (R u74 Z704 74) 78),(R u37 Z1969 37),(R (R Z3313 u96 96) u127 127),(R u78 (R u74 Z704 74) 78)⟩,⟨Z1041,Z2325,(R Z3907 u106 106),Z1041⟩,⟨(R Z1232 u96 96),(R Z2591 u122 122),Z4057,(R Z1232 u96 96)⟩⟩,⟨⟨(R u65 Z117 65),(R u36 Z1728 36),(R u121 Z2941 121),(R u65 Z117 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2019,Z3430,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1078 21),(R u78 Z2370 78),(R Z3975 u15 15),(R u21 Z1078 21)⟩,⟨Z1358,Z2700,Z4096,Z1358⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3105,(R u78 Z288 78)⟩,⟨Z936,Z2064,Z3560,Z936⟩,⟨(R u21 Z1142 21),Z2421,Z4008,(R u21 Z1142 21)⟩,⟨(R u21 Z1452 21),Z2771,Z4129,(R u21 Z1452 21)⟩⟩,⟨⟨(R u1 Z420 1),Z1905,(R Z3206 u122 122),(R u1 Z420 1)⟩,⟨Z989,Z2217,Z3756,Z989⟩,⟨(R u32 Z1196 32),(R Z2484 u80 80),(R Z4034 u90 90),(R u32 Z1196 32)⟩,⟨Z1553,(R u63 Z2814 63),Z4158,Z1553⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R u37 (R u1 Z1666 1) 37),(R u57 Z2924 57),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,⟨(R u78 (R u74 Z715 74) 78),(R u37 Z1974 37),Z3318,(R u78 (R u74 Z715 74) 78)⟩,⟨(R u85 Z1060 85),Z2335,Z3914,(R u85 Z1060 85)⟩,⟨(R u57 Z1245 57),(R u51 Z2613 51),Z4062,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1760 u66 66) u100 100) u106 106),(R u121 Z3028 121),(R u65 Z130 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2026,Z3491,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1103 85),(R u63 Z2385 63),(R Z3979 u15 15),(R u85 Z1103 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 (R u21 Z2720 21) 37),(R Z4114 u106 106),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z335,(R u37 Z1879 37),(R u63 (R u57 Z3117 57) 63),Z335⟩,⟨Z944,(R u57 Z2076 57),Z3639,Z944⟩,⟨(R u85 Z1157 85),Z2435,(R Z4017 u90 90),(R u85 Z1157 85)⟩,⟨Z1496,Z2790,Z4135,Z1496⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R u37 Z1911 37),(R u63 Z3225 63),(R (R Z534 u12 12) u15 15)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z2221 u75 75),Z3816,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1201,Z2488,(R Z4040 u90 90),Z1201⟩,⟨(R u63 (R u32 Z1562 32) 63),Z2842,Z4165,(R u63 (R u32 Z1562 32) 63)⟩⟩⟩,⟨⟨⟨Z88,(R u101 (R u65 Z1692 65) 101),(R u57 Z2928 57),Z88⟩,⟨(R (R Z771 u75 75) u80 80),(R u101 Z1988 101),Z3325,(R (R Z771 u75 75) u80 80)⟩,⟨(R u85 Z1065 85),Z2346,(R Z3963 u15 15),(R u85 Z1065 85)⟩,⟨(R u121 Z1274 121),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),Z4083,(R u121 Z1274 121)⟩⟩,⟨⟨(R u36 Z157 36),(R u51 (R u36 Z1773 36) 51),Z3083,(R u36 Z157 36)⟩,⟨Z898,Z2035,Z3501,Z898⟩,⟨(R u85 Z1108 85),(R u63 Z2394 63),Z3986,(R u85 Z1108 85)⟩,⟨(R Z1392 u75 75),(R u101 (R u85 Z2746 85) 101),(R Z4119 u106 106),(R Z1392 u75 75)⟩⟩,⟨⟨Z370,(R u101 Z1891 101),Z3158,Z370⟩,⟨(R u51 Z955 51),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3666,(R u51 Z955 51)⟩,⟨(R u85 Z1170 85),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4023 u106 106),(R u85 Z1170 85)⟩,⟨Z1507,Z2794,Z4139,Z1507⟩⟩,⟨⟨(R (R u76 (R Z616 u75 75) 76) u80 80),(R u101 Z1934 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R (R u76 (R Z616 u75 75) 76) u80 80)⟩,⟨Z1021,(R u76 Z2259 76),Z3866,Z1021⟩,⟨Z1215,Z2560,(R Z4045 u90 90),Z1215⟩,⟨Z1596,(R (R (R Z2880 u52 52) u64 64) u184 184),Z1596,Z1596⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1712,(R u121 Z2937 121),(R u1 Z102 1)⟩,⟨(R u32 Z797 32),(R u101 Z1999 101),Z3352,(R u32 Z797 32)⟩,⟨(R u85 Z1073 85),Z2358,(R (R Z3970 u15 15) u106 106),(R u85 Z1073 85)⟩,⟨(R (R (R Z1313 u10 10) u58 58) u154 154),Z2691,Z4092,(R (R (R Z1313 u10 10) u58 58) u154 154)⟩⟩,⟨⟨Z173,(R Z1813 u100 100),(R Z3100 u122 122),Z173⟩,⟨Z908,Z2051,Z3522,Z908⟩,⟨(R u21 Z1130 21),Z2412,Z3998,(R u21 Z1130 21)⟩,⟨(R u76 Z1430 76),Z2766,Z4124,(R u76 Z1430 76)⟩⟩,⟨⟨(R Z401 u80 80),(R u101 Z1896 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z401 u80 80)⟩,⟨Z970,Z2188,Z3742,Z970⟩,⟨(R u32 Z1187 32),Z2467,Z4028,(R u32 Z1187 32)⟩,⟨Z1518,Z2802,Z4154,Z1518⟩⟩,⟨⟨Z660,Z1958,Z3302,Z660⟩,⟨Z1037,(R u37 Z2278 37),Z3900,Z1037⟩,⟨Z1224,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4052,Z1224⟩,⟨(R u32 Z1609 32),Z2902,(R u32 Z1609 32),(R u32 Z1609 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2908,(R (R u1 Z18 1) u5 5)⟩,⟨(R u78 Z705 78),(R u37 Z1970 37),(R (R Z3314 u96 96) u127 127),(R u78 Z705 78)⟩,⟨(R u21 Z1044 21),Z2329,Z3908,(R u21 Z1044 21)⟩,⟨Z1235,(R Z2592 u122 122),Z4059,Z1235⟩⟩,⟨⟨(R u65 Z118 65),Z1729,(R u121 Z2942 121),(R u65 Z118 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z2022 36),Z3471,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1080 21),(R u78 Z2371 78),(R Z3976 u15 15),(R u21 Z1080 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 (R u21 Z2710 21) 37),Z4097,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z331,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u63 (R u57 Z3106 57) 63),Z331⟩,⟨Z941,(R u57 Z2067 57),Z3598,Z941⟩,⟨(R u21 Z1143 21),Z2426,Z4010,(R u21 Z1143 21)⟩,⟨(R u21 Z1458 21),Z2776,Z4130,(R u21 Z1458 21)⟩⟩,⟨⟨Z528,(R u37 Z1907 37),(R Z3207 u122 122),Z528⟩,⟨Z992,(R Z2218 u75 75),Z3757,Z992⟩,⟨(R u32 Z1197 32),(R Z2485 u80 80),(R Z4036 u90 90),(R u32 Z1197 32)⟩,⟨(R u63 (R u32 Z1557 32) 63),(R u63 Z2815 63),Z4159,(R u63 (R u32 Z1557 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 (R u1 Z1672 1) 37),(R u57 Z2925 57),(R u1 Z38 1)⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1983 u167 167),Z3319,(R (R u78 Z721 78) u80 80)⟩,⟨(R u85 Z1061 85),Z2340,Z3915,(R u85 Z1061 85)⟩,⟨(R u57 Z1248 57),(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179),Z4063,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z139 u75 75),Z1765,(R u121 Z3029 121),(R Z139 u75 75)⟩,⟨Z883,(R u36 Z2028 36),Z3495,Z883⟩,⟨(R u85 Z1104 85),Z2387,Z3982,(R u85 Z1104 85)⟩,⟨(R Z1388 u75 75),(R u101 (R u85 Z2736 85) 101),(R Z4115 u106 106),(R Z1388 u75 75)⟩⟩,⟨⟨(R Z349 u69 69),(R u37 (R Z1888 u5 5) 37),(R u63 (R u57 Z3118 57) 63),(R Z349 u69 69)⟩,⟨(R u51 Z945 51),(R u121 Z2102 121),Z3661,(R u51 Z945 51)⟩,⟨(R u85 Z1166 85),Z2437,Z4018,(R u85 Z1166 85)⟩,⟨Z1500,Z2791,Z4136,Z1500⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R u37 Z1913 37),(R u63 Z3231 63),(R u76 (R u74 Z605 74) 76)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z2222 u75 75),Z3817,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1202 32),(R u57 (R u51 Z2490 51) 57),(R Z4041 u90 90),(R u32 Z1202 32)⟩,⟨(R u63 Z1566 63),(R (R Z2858 u115 115) u127 127),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u101 (R u65 Z1698 65) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z90 1)⟩,⟨(R (R Z772 u75 75) u80 80),(R u101 Z1995 101),Z3326,(R (R Z772 u75 75) u80 80)⟩,⟨(R u85 Z1066 85),(R Z2351 u14 14),(R (R Z3964 u15 15) u90 90),(R u85 Z1066 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2684,Z4084,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u36 Z160 36),(R u51 (R u36 Z1775 36) 51),Z3095,(R u36 Z160 36)⟩,⟨Z901,Z2045,Z3517,Z901⟩,⟨(R u85 Z1109 85),(R u63 Z2399 63),Z3991,(R u85 Z1109 85)⟩,⟨(R Z1393 u75 75),Z2753,(R Z4120 u106 106),(R Z1393 u75 75)⟩⟩,⟨⟨Z373,(R u101 Z1892 101),Z3166,Z373⟩,⟨(R u51 Z956 51),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3668,(R u51 Z956 51)⟩,⟨(R u85 Z1171 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4024,(R u85 Z1171 85)⟩,⟨(R u32 Z1511 32),Z2796,Z4142,(R u32 Z1511 32)⟩⟩,⟨⟨(R u78 Z647 78),(R u101 Z1936 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u78 Z647 78)⟩,⟨Z1022,(R u76 Z2268 76),Z3868,Z1022⟩,⟨Z1218,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4046 u90 90),Z1218⟩,⟨(R Z1600 u96 96),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z1600 u96 96),(R Z1600 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u36 Z1723 36),(R u121 Z2938 121),(R u1 Z103 1)⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z2011,Z3424,(R (R (R Z799 u12 12) u14 14) u15 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u78 Z2359 78),(R Z3971 u15 15),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R Z2696 u100 100) u115 115),Z4093,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1814 u100 100) u115 115),(R Z3101 u122 122),(R u76 Z175 76)⟩,⟨Z922,Z2052,Z3524,Z922⟩,⟨(R u21 Z1131 21),Z2413,Z4000,(R u21 Z1131 21)⟩,⟨(R u76 Z1440 76),Z2767,Z4125,(R u76 Z1440 76)⟩⟩,⟨⟨(R Z403 u80 80),(R u101 Z1898 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z403 u80 80)⟩,⟨Z979,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3746,Z979⟩,⟨(R u32 Z1190 32),Z2473,Z4029,(R u32 Z1190 32)⟩,⟨(R Z1525 u14 14),Z2806,Z4155,(R Z1525 u14 14)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R u37 Z1959 37),Z3304,(R (R Z670 u69 69) u73 73)⟩,⟨Z1038,(R u37 Z2287 37),(R Z3901 u90 90),Z1038⟩,⟨Z1227,Z2580,(R Z4054 u106 106),Z1227⟩,⟨(R u32 Z1614 32),Z2903,(R u32 Z1614 32),(R u32 Z1614 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
