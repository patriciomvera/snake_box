import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (lf 17314365446) (lf 11879702673) (lf 1135030266232406172) (lf 3326247)) (node (lf 114908697043081) (lf 8389107757) (lf 1062977070778040516) (lf 15771762704)) (node (lf 319523) (lf 4765294601) (lf 13503584176538449985582) (lf 16912908412)) (node (lf 128105521160357) (lf 15101206673) (lf 16980598971) (lf 128105521160357))) (node (node (lf 13221798021) (lf 103916265447589) (lf 140202833862871) (lf 3277119)) (node (lf 47832446984199) (lf 8523341871) (lf 127008828350631) (lf 16644276344)) (node (lf 99517413499013) (lf 1925327) (lf 16040927441) (lf 1597547)) (node (lf 1925293) (lf 51682885648454) (lf 1153060609606910140) (lf 1925293))) (node (node (lf 13356032135) (lf 105015642841255) (lf 6510329936) (lf 3342673)) (node (lf 120407060603027) (lf 4161241136) (lf 16712016041) (lf 15302156388)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 1007715) (lf 15772418144)) (node (lf 12684992677) (lf 16644776150) (lf 1148555359906676926) (lf 12684992677))) (node (node (lf 112710479126669) (lf 4094124083) (lf 9445746397715736690848) (lf 3285391)) (node (lf 12819062935) (lf 5839118407) (lf 110016824868412175078228012) (lf 125355600674856)) (node (lf 26940786663461) (lf 16040714383) (lf 141303956185273) (lf 16644923512)) (node (lf 16040468655) (lf 68725987057755) (lf 3252619) (lf 16040468655)))) (node (node (node (lf 1597573) (lf 797232803100295312) (lf 53332690001999) (lf 3260715)) (node (lf 7674638247921714299016) (lf 139100906021021) (lf 1062977070777794724) (lf 1277987)) (node (lf 1368227) (lf 5369282568) (lf 17114718415) (lf 123157516910646)) (node (lf 8560118009301034123428) (lf 745555) (lf 9372081034554964132026) (lf 8560118009301034123428))) (node (node (lf 4764803079) (lf 103366241173668) (lf 17114603743) (lf 3260743)) (node (lf 118209782145171) (lf 12819325111) (lf 1044962122311188646) (lf 11275624488)) (node (lf 6641602578041397330052) (lf 5436448837) (lf 17248919761) (lf 17047249022)) (node (lf 1053944579064430754) (lf 119311441748167) (lf 2089087) (lf 1053944579064430754))) (node (node (lf 73735) (lf 828762948696850582) (lf 123709890961617) (lf 3244383)) (node (lf 121506572230797) (lf 1630403) (lf 909419) (lf 1335403)) (node (lf 127005338443943) (lf 5436465223) (lf 811059) (lf 126459138850916)) (node (lf 15906218125) (lf 8255152219) (lf 17249067257) (lf 15906218125))) (node (node (lf 918828891648401540) (lf 4501284810151336230938) (lf 13060772241828668530722) (lf 3187075)) (node (lf 999887088542466190) (lf 6912794631) (lf 16980484301) (lf 136350717116456)) (node (lf 26391030841380) (lf 5436465169) (lf 140754200363192) (lf 17047576702)) (node (lf 16040583343) (lf 68725987057741) (lf 3350935) (lf 16040583343)))) (node (node (node (lf 1335443) (lf 12282405043) (lf 69825364418639) (lf 3211569)) (node (lf 12013723795) (lf 139100905906333) (lf 60480052543558) (lf 12215091254)) (node (lf 55528357437477) (lf 745551) (lf 140203773452463) (lf 15772074038)) (node (lf 8560118009301034107016) (lf 14698569875) (lf 68727664902236) (lf 8560118009301034107016))) (node (node (lf 9597689991) (lf 34638307581975) (lf 140202699579599) (lf 3195211)) (node (lf 118209782145159) (lf 140200551833775) (lf 136904835916005) (lf 12215148598)) (node (lf 30239724216359) (lf 7315497029) (lf 15638077617) (lf 14362173526)) (node (lf 7315267629) (lf 122609976533143) (lf 69827176546366) (lf 7315267629))) (node (node (lf 2751602697) (lf 136901614297269) (lf 123709890896033) (lf 3342687)) (node (lf 990879889489084556) (lf 630853) (lf 1958123) (lf 16912769148)) (node (lf 100617059360903) (lf 7449731143) (lf 2056403) (lf 138553766936676)) (node (lf 4228259887) (lf 14967087323) (lf 141304224751841) (lf 4228259887))) (node (node (lf 13892722831) (lf 12819325107) (lf 59930162520133) (lf 92368640737296)) (node (lf 999903581216882830) (lf 127008023109831) (lf 139104127590573) (lf 1597620)) (node (lf 97318121824421) (lf 6510223377) (lf 2056315) (lf 97318121824421)) (node (lf 3288719401) (lf 123709890977949) (lf 3244315) (lf 3288719401)))) (node (node (node (lf 11074084997) (lf 12282388627) (lf 123710025195735) (lf 3309875)) (node (lf 1237015) (lf 4228341815) (lf 495452590436827174) (lf 15302099044)) (node (lf 125905692598437) (lf 1794253) (lf 16040960233) (lf 14362894422)) (node (lf 876603) (lf 761925) (lf 141304224768189) (lf 876603))) (node (node (lf 11208351879) (lf 34088551759894) (lf 1843297) (lf 3342667)) (node (lf 18925436955) (lf 4228358193) (lf 136904835915945) (lf 14362632278)) (node (lf 56627600613383) (lf 15906513101) (lf 1071986469257216176) (lf 139652339056726)) (node (lf 7315365933) (lf 999917878962077846) (lf 1153061709118554334) (lf 7315365933))) (node (node (lf 92368171745412) (lf 136351858475188) (lf 9445746397716005191888) (lf 3309933)) (node (lf 10805797015) (lf 125907840311429) (lf 68726792429645) (lf 100066832859176)) (node (lf 6715398561535624495238) (lf 14966972615) (lf 1728691) (lf 136354877866086)) (node (lf 7449600047) (lf 16846119067) (lf 3162371) (lf 7449600047))) (node (node (lf 927837190414786694) (lf 16845856923) (lf 59380406698020) (lf 117657408552976)) (node (lf 123705863938193) (lf 963883583311200390) (lf 1957999) (lf 15436513382)) (node (lf 128104984289447) (lf 14027448465) (lf 8523833435) (lf 128104984289447)) (node (lf 3288670225) (lf 139103322218653) (lf 3309861) (lf 3288670225))))) (node (node (node (node (lf 1106053) (lf 11879686313) (lf 1826911) (lf 3162411)) (node (lf 114910844559501) (lf 1423205656064114732) (lf 1062977070778040484) (lf 136349106503696)) (node (lf 417827) (lf 5436399625) (lf 17114718439) (lf 17047126142)) (node (lf 101716705222793) (lf 1008921229322190992) (lf 17114816731) (lf 101716705222793))) (node (node (lf 1105927) (lf 846777897163571364) (lf 15101321431) (lf 3350935)) (node (lf 1252047979033059334) (lf 69823216705591) (lf 131407143297191) (lf 16912711804)) (node (lf 125906229502117) (lf 1794243) (lf 17248936145) (lf 1925315)) (node (lf 1532079) (lf 51682885648406) (lf 1153060609606779068) (lf 1532079))) (node (node (lf 7305658333200028598407) (lf 105015642742935) (lf 6510313552) (lf 3277149)) (node (lf 12550627475) (lf 507952) (lf 1117020816129425576) (lf 15435874339)) (node (lf 88859811120685952352403462) (lf 15906480269) (lf 1007699) (lf 136354475212896)) (node (lf 11611185293) (lf 16644833497) (lf 141304359002361) (lf 11611185293))) (node (node (lf 95118293049477) (lf 8254890043) (lf 9445746396616225063072) (lf 3309935)) (node (lf 12819062927) (lf 6912860231) (lf 16980484325) (lf 126455112319016)) (node (lf 26940786663433) (lf 8781650092566125265038) (lf 141303956054201) (lf 16912449643)) (node (lf 12819226791) (lf 8389369947) (lf 3260675) (lf 12819226791)))) (node (node (node (lf 1204359) (lf 1466419) (lf 69825498701911) (lf 3309867)) (node (lf 7674638256168252850316) (lf 103915996946589) (lf 1892455) (lf 1335452)) (node (lf 1466531) (lf 5369266184) (lf 17114718383) (lf 125356540198966)) (node (lf 8560081976655523119240) (lf 6107619411) (lf 2072701) (lf 8560081976655523119240))) (node (node (lf 2617434119) (lf 103366442524836) (lf 140202699612375) (lf 3293511)) (node (lf 12282159239) (lf 140200551866551) (lf 1071984270166769830) (lf 1474595)) (node (lf 8412526040113757855906) (lf 6241787981) (lf 17248919729) (lf 123159664394326)) (node (lf 1417261) (lf 122610110881991) (lf 69827243663455) (lf 1417261))) (node (node (lf 2751537159) (lf 855785096552431766) (lf 141302345474265) (lf 3277151)) (node (lf 121508719730843) (lf 1728707) (lf 876643) (lf 1925283)) (node (lf 100616656707719) (lf 6376005711) (lf 679987) (lf 15301697636)) (node (lf 8707709976289488437388) (lf 6376087635) (lf 141304358969569) (lf 8707709976289488437388))) (node (node (lf 1216014783430647814) (lf 12819341499) (lf 15504023779) (lf 3219847)) (node (lf 999903581619568790) (lf 56630687948871) (lf 16980484269) (lf 138549740404776)) (node (lf 22542538801160) (lf 53331750412305) (lf 140754200232120) (lf 138555109113976)) (node (lf 16040452239) (lf 8389369933) (lf 3244303) (lf 16040452239)))) (node (node (node (lf 1597587) (lf 12550840499) (lf 12913153249393756520526) (lf 3309873)) (node (lf 14161207443) (lf 1135011022429913260) (lf 60480052543526) (lf 1597596)) (node (lf 1315075283132653602) (lf 1486246157188972620) (lf 131407143362735) (lf 136351656640566)) (node (lf 385069) (lf 981902380672499858) (lf 68727664902204) (lf 385069))) (node (node (lf 10134560903) (lf 34088551858214) (lf 14967038159) (lf 3244363)) (node (lf 188425) (lf 17114325175) (lf 128108608659625) (lf 1597475)) (node (lf 56628003282983) (lf 7315628109) (lf 17248690353) (lf 15772336214)) (node (lf 4094009381) (lf 999917878962176198) (lf 69827176415294) (lf 4094009381))) (node (node (lf 335881) (lf 136901614297257) (lf 141302345441489) (lf 3309923)) (node (lf 990895282853224602) (lf 6778626117) (lf 1925347) (lf 17046683683)) (node (lf 127005875364007) (lf 7449862223) (lf 2056371) (lf 139653278580836)) (node (lf 7449485359) (lf 14832853203) (lf 17249050849) (lf 7449485359))) (node (node (lf 11745222791) (lf 12819325083) (lf 59930162520101) (lf 12080775184)) (node (lf 10805813393) (lf 118211393151111) (lf 130307497500845) (lf 14362771542)) (node (lf 101716168335525) (lf 12396644407632502292496) (lf 8523849851) (lf 101716168335525)) (node (lf 3288719377) (lf 139103053766813) (lf 3326235) (lf 3288719377)))) (node (node (node (lf 13221568645) (lf 12550824083) (lf 140202833862875) (lf 3244349)) (node (lf 3691175943) (lf 8523341883) (lf 131407277777095) (lf 15436316774)) (node (lf 99517145063557) (lf 1925325) (lf 17248936173) (lf 15033983072)) (node (lf 10994736881380318609442) (lf 6174687300) (lf 141304224522429) (lf 10994736881380318609442))) (node (node (lf 13355835527) (lf 101717107957927) (lf 53332690051153) (lf 3178833)) (node (lf 10537361555) (lf 4161241136) (lf 16712016101) (lf 15033172003)) (node (lf 56628540203047) (lf 14832738501) (lf 1153052362329948336) (lf 125359358771296)) (node (lf 11879686309) (lf 999917328870719638) (lf 1153061709118554302) (lf 11879686309))) (node (node (lf 86321394720901) (lf 136351858475176) (lf 8302034753247350751392) (lf 3342701)) (node (lf 14966595739) (lf 112163408068740) (lf 68726792429613) (lf 13087604776)) (node (lf 8486285992611741450374) (lf 16040714439) (lf 137454121795762) (lf 138553901154406)) (node (lf 11879702695) (lf 9224371956933029675162) (lf 3187075) (lf 11879702695))) (node (node (lf 1187857) (lf 9224227824150620029082) (lf 55531914428452) (lf 123154966773776)) (node (lf 123156108116112) (lf 1035941177349128326) (lf 69826438291535) (lf 1474667)) (node (lf 101716168335497) (lf 15101206733) (lf 8523833403) (lf 101716168335497)) (node (lf 11215841098488869093392) (lf 139103053652125) (lf 3326245) (lf 11215841098488869093392))))) (node (node (node (node (lf 1204357) (lf 11879686289) (lf 53332690034775) (lf 3195179)) (node (lf 6493974569610265067656) (lf 103916399665309) (lf 1044961022799544484) (lf 138548129792016)) (node (lf 811043) (lf 5369282628) (lf 16040911055) (lf 13087719478)) (node (lf 128105521225897) (lf 1728595) (lf 17114816699) (lf 128105521225897))) (node (node (lf 1543577607) (lf 103366442524850) (lf 140202833862863) (lf 3211591)) (node (lf 12282159251) (lf 69823216672815) (lf 1071984270166999238) (lf 17046929534)) (node (lf 125905692565637) (lf 1053962173398220994) (lf 17248936113) (lf 16644595832)) (node (lf 1925295) (lf 47834259308566) (lf 1139548160517701820) (lf 1925295))) (node (node (lf 1122313) (lf 855785096552530086) (lf 141302345490649) (lf 3342685)) (node (lf 981886983818403986) (lf 491568) (lf 1925227) (lf 15436374118)) (node (lf 100617059377319) (lf 8707854109071898083468) (lf 1007667) (lf 138553498501216)) (node (lf 15906218149) (lf 1794139) (lf 17249067261) (lf 15906218149))) (node (node (lf 112710479093893) (lf 4228341811) (lf 1859683) (lf 3342703)) (node (lf 12819030159) (lf 6912925767) (lf 15906676941) (lf 11275165736)) (node (lf 26940786647049) (lf 1712209) (lf 136904835801273) (lf 16913358972)) (node (lf 11745419407) (lf 6510321741) (lf 3293443) (lf 11745419407)))) (node (node (node (lf 1335431) (lf 3959873587) (lf 69825498701903) (lf 3326251)) (node (lf 7674638256168252850312) (lf 139100905971885) (lf 61029808365607) (lf 11275567144)) (node (lf 1859747) (lf 647245) (lf 16040714415) (lf 126456051843126)) (node (lf 8560118005452542083208) (lf 14698602707) (lf 68727731888189) (lf 8560118005452542083208))) (node (node (lf 4764917767) (lf 1499191) (lf 14967070935) (lf 3342663)) (node (lf 14429642887) (lf 17114325179) (lf 1071983720075411622) (lf 1474723)) (node (lf 8412490009117514285188) (lf 7315529805) (lf 17248886993) (lf 125358687682646)) (node (lf 3288703013) (lf 119311441649815) (lf 69826438225983) (lf 3288703013))) (node (node (lf 2751602697) (lf 855784546461073558) (lf 123709890961569) (lf 3293535)) (node (lf 121508719730829) (lf 1859779) (lf 1007723) (lf 16644333688)) (node (lf 127005875314855) (lf 7449747535) (lf 67076786634802) (lf 15772450916)) (node (lf 1433647) (lf 8255168603) (lf 17249067233) (lf 1433647))) (node (node (lf 9731956871) (lf 12685107355) (lf 8634112179769926238370) (lf 10470162448)) (node (lf 999903581619568782) (lf 56630687883271) (lf 15906480301) (lf 139649252048936)) (node (lf 26391030841352) (lf 6510223437) (lf 136904768684216) (lf 139654620758136)) (node (lf 8781505959783715618958) (lf 12839492374438441861196) (lf 3277079) (lf 8781505959783715618958)))) (node (node (node (lf 873787397950718084) (lf 12148170899) (lf 12913288357932669026382) (lf 3195187)) (node (lf 14161240211) (lf 1135011022429847708) (lf 56631426072614) (lf 14362574934)) (node (lf 1315106069726666786) (lf 1695949) (lf 140203773255855) (lf 138550679928886)) (node (lf 483373) (lf 761939) (lf 68727664771132) (lf 483373))) (node (node (lf 11208302727) (lf 34088551858198) (lf 17114587351) (lf 3260747)) (node (lf 180232) (lf 17114325167) (lf 16712016103) (lf 1597603)) (node (lf 30239321546759) (lf 14027432133) (lf 1153052362330144976) (lf 136353804124246)) (node (lf 3020201997) (lf 999917878962176150) (lf 69826371108926) (lf 3020201997))) (node (node (lf 92918464454791) (lf 136901614280873) (lf 123709622460577) (lf 3342691)) (node (lf 990895282651873420) (lf 827461) (lf 2056427) (lf 17046986878)) (node (lf 127005338427527) (lf 14027448519) (lf 1859795) (lf 15435915366)) (node (lf 4228243495) (lf 14967070931) (lf 17249018081) (lf 4228243495))) (node (node (lf 13892706439) (lf 16845889723) (lf 59930162274341) (lf 100065222246416)) (node (lf 15100813469) (lf 127007486173319) (lf 139104127393965) (lf 15033860192)) (node (lf 101716705222823) (lf 15101206735) (lf 8389615707) (lf 101716705222823)) (node (lf 3288703017) (lf 139103322218701) (lf 3178789) (lf 3288703017)))) (node (node (node (lf 11074117765) (lf 103916265447603) (lf 15101321435) (lf 3277117)) (node (lf 5838659591) (lf 4228309039) (lf 128108608413863) (lf 1278059)) (node (lf 125906229469349) (lf 1695939) (lf 16040960209) (lf 15302418532)) (node (lf 1433773) (lf 1761367) (lf 139104127525053) (lf 1433773))) (node (node (lf 11208417415) (lf 105015777091751) (lf 53332622934096) (lf 3211601)) (node (lf 12550643867) (lf 4161241136) (lf 15638241449) (lf 15033720928)) (node (lf 56628540137479) (lf 15906480325) (lf 1153052362061512880) (lf 126458870415456)) (node (lf 12685025453) (lf 136904298930391) (lf 1153061709118423230) (lf 12685025453))) (node (node (lf 112709673787525) (lf 136351858458792) (lf 9445746397716005191840) (lf 3211631)) (node (lf 10805764239) (lf 125357547602052) (lf 13429720636300764741676) (lf 117659019165736)) (node (lf 8486322024707295297670) (lf 13893165199) (lf 2039929) (lf 139653412798566)) (node (lf 12819243183) (lf 1810525) (lf 3195139) (lf 12819243183))) (node (node (lf 44533509398537) (lf 1548349) (lf 486444291670442020) (lf 125353990062096)) (node (lf 1335331) (lf 1035945575395639430) (lf 69826438291503) (lf 1925300)) (node (lf 101716705222821) (lf 123709085556881) (lf 17114833147) (lf 101716705222821)) (node (lf 97318524493969) (lf 1135030266232520908) (lf 3211559) (lf 97318524493969))))) (node (node (node (node (lf 1335429) (lf 11879653521) (lf 69825498701915) (lf 3244331)) (node (lf 7674566190327676371080) (lf 139100906021045) (lf 1062975421309026468) (lf 139647641436176)) (node (lf 1351843) (lf 4698177544) (lf 16040911023) (lf 117659958689846)) (node (lf 128105521160329) (lf 712787) (lf 16846119099) (lf 128105521160329))) (node (node (lf 2617319431) (lf 101167217918116) (lf 15101321423) (lf 3227975)) (node (lf 14429642899) (lf 11732696719070832541742) (lf 1071984270166999206) (lf 11274616867)) (node (lf 125906229436549) (lf 1679437) (lf 17248919785) (lf 16913031292)) (node (lf 1925307) (lf 51682885550102) (lf 1153060608667254972) (lf 1925307))) (node (node (lf 2751537159) (lf 855785096552530070) (lf 141302345490641) (lf 3211615)) (node (lf 103914654638235) (lf 1614019) (lf 893035) (lf 1925155)) (node (lf 96218610196615) (lf 1695823) (lf 811091) (lf 139653010145376)) (node (lf 15906349229) (lf 6376104027) (lf 141304359002337) (lf 15906349229))) (node (node (lf 112711552966797) (lf 3959840795) (lf 6913040483) (lf 3252619)) (node (lf 855771900466610318) (lf 5839052807) (lf 15906676909) (lf 15771959336)) (node (lf 216195324652584968) (lf 6510223439) (lf 140754200363224) (lf 17046683755)) (node (lf 16040452263) (lf 8389402717) (lf 3326211) (lf 16040452263)))) (node (node (node (lf 1597575) (lf 1378133375436873762) (lf 69825364451415) (lf 3178801)) (node (lf 7674638256168252833928) (lf 139100905971869) (lf 61029808136231) (lf 1474716)) (node (lf 1351717) (lf 745549) (lf 140203773452495) (lf 12214689846)) (node (lf 8560118009301034123400) (lf 14430134419) (lf 68726792364093) (lf 8560118009301034123400))) (node (node (lf 4765048839) (lf 30239992635415) (lf 17114587355) (lf 3162443)) (node (lf 14429905047) (lf 12819292335) (lf 15638257893) (lf 12214255651)) (node (lf 1368103) (lf 6241755205) (lf 17248886961) (lf 126458199326806)) (node (lf 4094042157) (lf 118211661586583) (lf 69827176546398) (lf 4094042157))) (node (node (lf 139273) (lf 101717107974313) (lf 141302345474257) (lf 3318163)) (node (lf 846764701413228684) (lf 1613893) (lf 1941739) (lf 16912449571)) (node (lf 127004935774343) (lf 6375989319) (lf 2056419) (lf 136354743648356)) (node (lf 3288719399) (lf 4501428942933745877018) (lf 17249050873) (lf 3288719399))) (node (node (lf 11745239183) (lf 16845873339) (lf 1876069) (lf 10939924496)) (node (lf 999903581619536014) (lf 12027736550504854511622) (lf 139104127590605) (lf 12215287862)) (node (lf 26391030824968) (lf 53331750395921) (lf 1153058409375531192) (lf 139654889193596)) (node (lf 1450033) (lf 139103322218715) (lf 3162395) (lf 1450033)))) (node (node (node (lf 9463472261) (lf 12550856883) (lf 12913288357382577635406) (lf 3277107)) (node (lf 945853788618670227) (lf 1564735) (lf 60480052314150) (lf 15033663584)) (node (lf 99517413531813) (lf 1679555) (lf 9372022478413690945710) (lf 139650191573046)) (node (lf 483375) (lf 680005) (lf 68726725247036) (lf 483375))) (node (node (lf 13355786375) (lf 30239925518358) (lf 17114587343) (lf 3293515)) (node (lf 18925174811) (lf 1144019321196298414) (lf 15638257833) (lf 14362001443)) (node (lf 56628540153895) (lf 14832771277) (lf 1153052362330144944) (lf 138552827412566)) (node (lf 7315234853) (lf 972895731106496662) (lf 141304358985967) (lf 7315234853))) (node (node (lf 92918464454789) (lf 101717040857256) (lf 141302345375905) (lf 3178861)) (node (lf 990895282853224588) (lf 6778626117) (lf 1941613) (lf 12080971816)) (node (lf 127005875298439) (lf 16040730831) (lf 1859763) (lf 15772467302)) (node (lf 7449468967) (lf 14698569883) (lf 1157564759124410592) (lf 7449468967))) (node (node (lf 13892968591) (lf 12550824091) (lf 59380406698052) (lf 13087408144)) (node (lf 15100813457) (lf 127008023044231) (lf 9298226494919463764140) (lf 15302295652)) (node (lf 97318121824393) (lf 123709085573265) (lf 8389615675) (lf 97318121824393)) (node (lf 3288702993) (lf 123709890863261) (lf 3227941) (lf 3288702993)))) (node (node (node (lf 13221601413) (lf 101716973740197) (lf 123710025162959) (lf 3211583)) (node (lf 5838921751) (lf 8523341879) (lf 131407143526599) (lf 1925276)) (node (lf 125905424130181) (lf 1794255) (lf 16040960177) (lf 15436636262)) (node (lf 1532077) (lf 52232641372183) (lf 1153060609606910172) (lf 1532077))) (node (node (lf 13355901063) (lf 101717107859607) (lf 6510329948) (lf 3293521)) (node (lf 14698127515) (lf 507964) (lf 136904835899561) (lf 15301640227)) (node (lf 88858040197222780681601030) (lf 13758931085) (lf 1153051262549885104) (lf 15033262176)) (node (lf 15906250925) (lf 15034163414) (lf 1153061708313116862) (lf 15906250925))) (node (node (lf 95118293082253) (lf 4228358203) (lf 9445746397716005126304) (lf 3244399)) (node (lf 12819112087) (lf 1630279) (lf 13429788191944845393964) (lf 123156577386536)) (node (lf 1384489) (lf 16040845519) (lf 141303956185305) (lf 16643981419)) (node (lf 11879702671) (lf 6510321755) (lf 3227907) (lf 11879702671))) (node (node (lf 216182128902242312) (lf 8389107771) (lf 59380406452260) (lf 126453501706256)) (node (lf 303139) (lf 5436399685) (lf 13503516619794991923246) (lf 16644472952)) (node (lf 101716168319113) (lf 14027432081) (lf 16980599003) (lf 101716168319113)) (node (lf 11879702697) (lf 1135030266232520860) (lf 3309863) (lf 11879702697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8aa3b8c2e50741 0x91a3b9c1210516 0x46c11547758422 0x1de62b985b28eef) (w 0xe6a3bdc3870745 0x1dfe2c8877d8a86 0xd8a3c0c5430b65 0x78421380ef007e)) (q (w 0x10c41d9478383ba 0x1e1e1f4843e8f0b 0x1e2619f833b01a9 0x129a3c5c0470001) (w 0x15442dc478d8aae 0x1e4602780b48f1f 0xc923c9c5450469 0xe8a3cac427083a))) (q (q (w 0x15f42cf47978a96 0x8a40bf82248f33 0x1c0c2e1879882ff 0x1bda3ccc6ff0e02) (w 0x12423cdc70109c6 0x19ac318479d88ce 0x1e862be85a28f3f 0x11ea3d1c2b30495)) (q (w 0xacc12347a58a8e 0x1ea62a185ae8f4f 0x1e9a3d5c57d0b41 0x1d340d447ad8422) (w 0x1ebe0838117023a 0x1e823d8c29f0b65 0x138c2d347b38b8e 0x182c32786368f6b)))) (q (q (q (w 0x6a23dbc19b0626 0x9223dcc4d10a16 0x85411247bb8296 0x1efe08b822a8f7b) (w 0x18360cd85e90c19 0xb0a3e0c28f0b45 0x1c9400a47c3852e 0x13a42d347258d9a)) (q (w 0x53425547c587f6 0x1f2614782248f8f 0x6a23e5c1450495 0x9542b442ab8556) (w 0x1f3e26b85a68f9b 0x16ca3e8c4230771 0x138c29a47d38af2 0x1f5e2ac82488fab))) (q (q (w 0xc923ecc57f07b5 0x182c0cd47db87e6 0x1f761fc87c08c17 0xf6a3efc35b0a2d) (w 0x1ac2060c3910182 0x1f86084810b0492 0x1ce23e4c2110f91 0x1f8e2ca85730b92)) (q (w 0x16523f2c1ef0589 0xa7c11947e78ae6 0x1fae2c3855a8fd3 0x1fb6189879f0cb9) (w 0x15143d847ef89fe 0x1fce20587f18fd2 0x177a3fac57d0b71 0x430387f78cce))))) (q (q (q (q (w 0xa1c14681a88ff3 0x43fb86328ff7 0x9d42c447f78626 0x1ff610c855b048e) (w 0x89a3ffc54108f1 0x102c1d048018422 0x201614f82c29007 0x201e05f83f307b5)) (q (w 0x892160c27d0581 0x1524119480984fa 0xa2414881a89017 0x1f6e1fd87da8513) (w 0x3bc0748273056d 0x179e2f485e684e7 0x6422f4c215012d 0x95408e84830a56))) (q (q (w 0x156c1378222901b 0x64410181a90426 0xe6c2a38476901f 0xaa40e081a89023) (w 0x8443ba8227044a 0x205610b855a9027 0x5240bc38d0b0e 0x6a240cc7770f7a)) (q (w 0xe1c1d0481b842e 0x207e2b98590903b 0x160419284f50351 0xa242d385a30afe) (w 0xefc2b348218fb6 0x159c1d583be9047 0x209e24e8439104b 0x14dc1aa84ed0649)))) (q (q (q (w 0x5d4414c2c90a7a 0x78c2b481590352 0x16fc26a85830b0a 0x10408488270b72) (w 0x16fa413c4a3093a 0x209621c823d104a 0x20ae29e81bf0a69 0x127441388250ad1)) (q (w 0xeac2dc48258946 0x16fc1d58566904f 0x14d441584f6905b 0x20c61ac82f8905f) (w 0x20ce0ed817502b1 0x6a241ac8310b7d 0x27c1d348378b0a 0x20ee10587e89073))) (q (q (w 0x2d241ec0530611 0x135c29b483f8132 0x210e16a839a9083 0x207a422c3650885) (w 0x9540ba87031082 0xf9c251849d0ad2 0x17842ef80009083 0x16241ec8096908f)) (q (w 0x87c093855b002a 0x95c424c1a50346 0x15a42c5810902b2 0x14f419c84f69097) (w 0x6740ed884d8a6e 0x1d34427c25102b2 0x1b5a428c1090dee 0x162c08486e7109e)))))) (q (q (q (q (q (w 0x214e0298306909f 0x162c42882d5109e 0xc640cf8588909f 0xb6c2ad86fd0252) (w 0x212c010823b04a2 0x164426b84830902 0x212e2c581090ae6 0x135c3bfc2cf0efd)) (q (w 0x2124428c483090a 0x212c381825102b2 0x21261f3858b0212 0x2122425c0bd01d5) (w 0x159c1df83a9075a 0x213c25084390592 0x127425188251082 0x12742b482df0082))) (q (q (w 0x2106205881c904b 0x49c424c33505b5 0x164426b84830a72 0x215626b8590909f) (w 0x213c2b988578902 0x213e1f3857304ae 0x14e4424c0211091 0xe343f548598906)) (q (w 0x13940d4832510b7 0x120242ec4cf09ce 0x8ec42e885990b2 0x213e084884f02a6) (w 0x9440dd80210251 0x14ac0ac84830902 0x213e084884f03b6 0x214c42fc2d50ded)))) (q (q (q (w 0x214a430c2df0dae 0x1834332486385be 0x218c3f486d890cb 0x21a626b853890cf) (w 0xf9c1cd854b10cd 0x197433585dc90cf 0x103426484ff0002 0x1ec42d881030136)) (q (w 0x1c2a435c2330472 0xa7c435486d85aa 0x5640e6886710da 0xb24427886104a2) (w 0x10409781090916 0x15cc25084a3093a 0x217a427c82505e2 0x152c1cd82cf090a))) (q (q (w 0x5cc377829f0466 0x4bc427814d04aa 0x213e1f384a1093a 0xb0a430c3310b21) (w 0x21be2d8886783a6 0x21c62b9886b90d6 0xb0a439c8090b29 0x4bc438487583de)) (q (w 0x21de108822490e3 0xb3c240885f10da 0x21c415f827d10aa 0x21c62b983e70916) (w 0x4240a9881b048d 0x128424e885690f3 0x15b242bc2cf07ce 0x217c4368775075a))))) (q (q (q (q (w 0x21c414b829f10ae 0x215e2b984a1093a 0x54c43c824110b9 0x90626784e70212) (w 0x21640ed817102b1 0xb242c884d70906 0x128c24e80410212 0x21661f385730942)) (q (w 0xb6c18c831b0ff9 0x12042418021002a 0x2164120c2410ffb 0xb242b683ad0752) (w 0x128424e80410212 0x21662d4858b05e2 0x14e242ec02105b9 0x21ee1f38871908a))) (q (q (w 0x1dd426a82750351 0x6ec09582110ab6 0x21f610882228257 0x1b5c43fc05302d9) (w 0x22060f781bd10fa 0x85c441c2750ab5 0x54c08481a910f2 0x221610886fc90f3)) (q (w 0x220443c84d50ab6 0xeb41d4887b0256 0x128c24e812f0212 0x4ae0a9814d0942) (w 0x21e642b88630dad 0xa7c119854b0735 0x21e40a686ef1103 0x21e61f38857025e)))) (q (q (q (w 0x4240b88177101d 0x22041f3871110e2 0x5de1f3812f0292 0x5dc0ac81db10e1) (w 0x21e42b683a90256 0x128c24e80410212 0x216442b83e70942 0x5de0a481a88257)) (q (w 0x15cc42788550255 0xea43fe412b87ce 0x1ff6164856d075a 0x8da407c2970b61) (w 0x1fe40cd484f8166 0x215e091887c8ff3 0x121400d833d05b5 0x216608e880d0906))) (q (q (w 0x68c0ac82510ff9 0x85418c855b0b12 0x8400a82db071e 0x42416484810906) (w 0x94440047fd8082 0xc6c2e487fc90e3 0x120c010811d05b6 0x16423fec2c90902)) (q (w 0xe3c10a855b0ae2 0x4241648127002a 0x110a43cc4d70082 0x224343888186e2) (w 0x7940ed85c90a52 0x6c00f887102b2 0x21e4242833d05b6 0x42416487fd10b2))))))) (q (q (q (q (q (q (w 0x1c0a3fec58b0082 0x4ac3fe88598b92 0x20941f384a1093a 0x21e6303819a8ffb) (w 0xc4a443c54108ed 0xa140d446338c66 0x95440c88898516 0x22362e487689117)) (q (w 0x223444485c90d49 0xb240a482551032 0x165240cc0410212 0x214a446c39b0a86) (w 0x1d4c376888f85aa 0x216416f88190b92 0x4ae41287fd0256 0x1ff62e485cf0edd))) (q (q (w 0x20662be88270acd 0x78c0ac87cd0e02 0x4242b4882d047a 0x160440a48278082) (w 0x76c0ba81a902b2 0x2166084853d1056 0x15a41d4844306ca 0x209c3b787690ace)) (q (w 0x8a2413c0410ffa 0x224614787c10aa6 0x20840a488530dd9 0x1da43a986a505aa) (w 0x42416f82c90ede 0x10bc05f83da9043 0x20a41c688938b06 0x1a8c0ac8175109a)))) (q (q (q (w 0x20640f1823d0eca 0x4244108569105a 0xbc4251849d0082 0x127441387fd07ba) (w 0x120a410c4a10946 0x5cc19281a909e6 0x16e40ac85830b0a 0x20b41d581e3047a)) (q (w 0x42416485670ad2 0x1d943b787fd0082 0xbc425084a3093a 0x21362718482904f) (w 0x216427188490901 0x20641d48769109a 0x209c3fe85670ad2 0x127402082c91042))) (q (q (w 0x16240cc4a10946 0x70411248218032 0x21261ee8442904f 0x16042ad827707b6) (w 0x13a41b281a9064a 0x14dc29e84cf09d6 0x15a41d583a902ea 0x42416485cf0ace)) (q (w 0x128c25082f10292 0x17c0e54895893a 0x22661058228912f 0x9ea44dc25110f9) (w 0x13c338489d817a 0x9443ba489f80a6 0x228e27884829143 0xcdc41481bd0b4d))))) (q (q (q (q (w 0x6a427a804110b2 0x13542bf8581064a 0xb242b1823b0ab6 0x173c2b4423b8212) (w 0x12741da823b09eb 0x54c17884a10946 0x21662e785668477 0xeb411d48a58752)) (q (w 0x127445288590756 0x1f6c41d86908477 0x156c12b821d0b46 0x14dc27483250afe) (w 0x128c09782c90ac6 0x5640ed81a505e2 0x8ec27a80410212 0x12840958819112a))) (q (q (w 0x15142d9421d893a 0x26411c423b8fd2 0x127410e88588fb7 0xe6a10ec49d114a) (w 0x1514435485987ca 0xa7c097848b0fd2 0x1764000486b8e2a 0x14c0b545d98bb6)) (q (w 0x21ae43588188bb7 0x90244ac2510e01 0x223c3a842418212 0x15b41d683a90482) (w 0x21ac0a686eb112a 0x127402082df0592 0x20642d482f10942 0xe92095c12b043a)))) (q (q (q (w 0x90638a821d813e 0x944250c8890449 0xefc2b648198422 0x127421c825110d7) (w 0xe1c16f82410256 0x906380812b0e6e 0x225620182b30b81 0x20da452c3870439)) (q (w 0x2064352483789aa 0x1da4381871702a6 0x42416f88a50b92 0x1702420c2df1082) (w 0x10fa453c583085e 0x54c40c48a98806 0x222c0ac48198212 0x26c05a488b8212))) (q (q (w 0x177c3c580011157 0x9fc0cd86070bc2 0x1adc1f387e30502 0x7340a486dd0e62) (w 0x1a5440c87071116 0xb2442087330de6 0x904412812b0082 0x177e05f83248483)) (q (w 0x16ea120c5cf0481 0x42441945e18afa 0x127412088228c0f 0xbe2095c4390256) (w 0xa6c43242418592 0x16bc2d981d909fe 0xe942a5823685f3 0x1f8e02980b48f17)))))) (q (q (q (q (q (w 0x10fa40cc053107d 0x19a42f748258816 0x20ce04f878a8bdf 0x1102420c2050115) (w 0x102c376486586e2 0xab42e0488b8dba 0x22be41b81a9115b 0x156a458c20b044d)) (q (w 0x20c213bc27904ee 0xb1213cc2c90762 0x1e7c32343b183f2 0x20c620b879f8626) (w 0x22b2136c26d0525 0x79403c42938b0a 0x22ce0e08294915b 0x102c45ac5730f61))) (q (q (w 0x20b64168834916f 0xb24084815903c6 0x20a441b48358082 0x42445cc4d50b06) (w 0x22f621485b89177 0x181c41a81491176 0x22fe02084a3093a 0x22fc38488390e55)) (q (w 0xb7c45d85b90806 0x20d40a480410c0e 0x20e624e84a30256 0x42421a88b90b71) (w 0x181c41a81491072 0x20d6251849d0082 0xb2441a823d1059 0x15a4251849d0082)))) (q (q (q (w 0x229439c482d893a 0x1c5c16f8567077a 0x1274095882d0e8e 0x20e61288568906b) (w 0x127441688350e06 0x3ac1ae85de905b 0x177e164879501de 0x20b409585d50e8d)) (q (w 0x121419e8482906b 0x20b42e488349173 0x14f419c8536905b 0x22ee17883be906b) (w 0x124245fc3b30de5 0x15aa460c3a50a8e 0x155c24348c3877a 0x231e1ee845e918b))) (q (q (w 0x15a2464c06f0119 0x12a2465c4b50baa 0x17c06b48cd88d6 0xe3420c83b2919f) (w 0x2a41c783b691a3 0x235621485bc91a7 0x235e01f80410491 0x236627d84fd0f6d)) (q (w 0x129a46dc5470929 0x78c0ad48dd88d6 0x237e2ac87d7048e 0x1e52470c4d70b41) (w 0x11823cac6f10dfa 0x12b2471c375083e 0x922472c4f905be 0x15b2473c12f0132))))) (q (q (q (q (w 0x9ac45948e98962 0x892459c227044a 0xf74475c5a30aa6 0x238423f48ed8736) (w 0x8ac112810f0aa6 0x23be0a9824491c3 0x1252478c8db0749 0x2f406948f385be)) (q (w 0x90c01e815891eb 0x138c2d0424383c6 0x23e617283a491ef 0x88a47dc54f0b75) (w 0x155c11348fd8aae 0x179e2f3800091ff 0x240623584af0951 0x9220dfc1bf090d))) (q (q (w 0xe1c47c490382ae 0x241e03780ee920b 0xaaa484c06d0119 0x68c14a42ab8562) (w 0x243609382269217 0x16ec487c1e70489 0x922488c57d0562 0x244e108877503c6)) (q (w 0x89a48ac4670925 0x10841da4827904e 0x4bc14b824a922f 0x246e137855a9233) (w 0x23a48ec2ab0ee9 0x7406b491f8702 0x248e23384949243 0x15c42d2492585ca)))) (q (q (q (w 0x204e4898812924f 0x1fea494c07106c5 0x912488c2111222 0x11ac252492b807a) (w 0x24be2b985b0925b 0x16fc2de850b106d 0x24ce2a784869263 0x20dc0d482ad0b79)) (q (w 0x24de16a8750926b 0x4b600e81c30259 0x90a456c0391159 0x41c09642438212) (w 0x162626a8588825b 0xbea28bc4d10a2d 0xb3423642fb8592 0xe4e165839288db))) (q (q (w 0xb7216dc2c705b5 0x4240ac42dd858e 0x576084815c82b3 0xbf20adc10902b5) (w 0x133c27b42fd8592 0x4a6083812889ef 0x21723efc4d10fbd 0x131c270485d858e)) (q (w 0x137e26384de89c3 0x4fa26ec4c709b9 0x4040a1413f8202 0x50608081408287) (w 0x44a107c103041d 0x1324280411381fe 0x13fe26484fe8a03 0x452234c4cb08d1)))))))) (q (q (q (q (q (q (q (w 0x94443b411581fe 0x20a60d0882890ef 0x23622efc0f50bbd 0x77c3c148d98992) (w 0x17962f2800083bf 0x22eec5dd0001 0x180c0cd40018bc6 0x180e302819a8bc7)) (q (w 0x83a0cdc6090335 0x185410746058c2e 0x83e30c820e8c13 0xc4a30ac62f0625) (w 0x18d418946178c62 0x18be31b83128c33 0x11a2189c6390625 0x194c23446318caa))) (q (q (w 0x178e33485e288d3 0x177230ac6690c29 0x19ac30145dd8cd6 0x182633586088c07) (w 0x17da30bc66b0c2d 0x199c31345f78cce 0x18a633086288c4f 0x66a000c6610001)) (q (w 0x198430c419b8cc2 0x18ae327862a8c33 0x193231ac64f0c7d 0x193c2f246378c9e) (w 0x18be327862e8bcb 0x17ca2fdc6230bf5 0x188c30045f38c46 0x188e39180148c03)))) (q (q (q (w 0x5218ec31d0029 0xb1c00a42cb8596 0x18e63598014858f 0x5231fc7210029) (w 0xb3400a42c98592 0xc5e18b8014859b 0x52191c3230029 0x1c7400a464d8db6)) (q (w 0x194e39380148c9f 0x5232ac7290029 0x1c1400a46618e32 0x19a638f80148ccf) (w 0x52335c71b0029 0x19dc00a46b38de2 0x5634980148cef 0xc92009c0130649))) (q (q (w 0x2419246938d6a 0x3e00783248013 0x188a192c6cb0d25 0x43423646238d96) (w 0x18e607e863888db 0xb3231fc6c90c7d 0x41431842cd821a 0x11a608284688c63)) (q (w 0x193a326c6a90c99 0x1b44329464f8d82 0x195636a86548ca7 0x199a330c6b90cc1) (w 0x1b1433446678d62 0x19ae35e866a8cd3 0x19da349c6ad0d65 0x1a2c00a46778cde))))) (q (q (q (q (w 0x1ace25f880c802b 0x1ad62cb84d7090d 0x2400780130e49 0x53425446cb8ec2) (w 0x1bc645982448db7 0x1c16272837b0a69 0xa5641382950449 0x1be238cc5530b0a)) (q (w 0xb9c423471b85ca 0xb543a9471d874e 0x1c8608d82268e3f 0x12dc3c647238422) (w 0x53425347278a06 0x1d862bd87b08e53 0x16423c1c12d01ad 0x1fda406c4790a82))) (q (q (w 0x43c23d48b38712 0xe6c2a3822b1273 0x24f620183ba9277 0x24fe09981390ff1) (w 0x5a24a0c57d0b79 0x84c1124943825e 0x251e09b8492928b 0x16923e9c4070fa5)) (q (w 0x4dc48a49498aa6 0x42f680a29297 0x17b6109889c8147 0x253608080ff02d1) (w 0x15fc216838d100d 0xe3c0538096900f 0x193c4a7c0bb042a 0xac051495180b6)))) (q (q (q (w 0x25364a680b502da 0x1386317865909c1 0x254e05a809b0bcd 0x25564a980470bcd) (w 0x10fa4abc3df0735 0x25024acc3df080e 0x152c11a495b886a 0x257e21a85c092bb)) (q (w 0x168a4b0c10f0451 0x66c30e49638b02 0x100c2d9461d8506 0x259e21a83b292cb) (w 0x168a4b4c1370929 0x16c047496b8682 0x25be2a2823292db 0x14c4b8c2d50615))) (q (q (w 0x24007865492e7 0x17404749758ed2 0x41423c86be80bb 0x26c423497781fe) (w 0x25ee058865492f3 0x1d8a4bec3e70885 0x25fe26384cd0b26 0x35c09083410395)) (q (w 0x193c4a881a90012 0x1c403780bf017a 0x1b0407780eb00da 0x16424a8c94f0e9a) (w 0x15d44184981899a 0x16524c1c7e70b2a 0x4c40b649858aee 0x29c0568724930f)))))) (q (q (q (q (q (w 0x7440e985b09313 0x8a4108825a9317 0xac0b5498d8456 0x264602380b5131f) (w 0xeda4c9c2b31281 0x195c26f4995815e 0x6c419689978c2a 0xe244214999898e)) (q (w 0x10fc1a589991337 0xb5440849998886 0x265a4ccc999133b 0x267e0d88997898e) (w 0x262a4d0c10f02d5 0x25be0e881cf12de 0x137a31dc6150c75 0x17143fa49a38362))) (q (q (w 0x269e2658478934b 0x16c24d4c5c51281 0x152424a49ab89fe 0x2c40548652935b) (w 0x7440e78238935f 0x260626389809363 0x175c2d884f90a75 0x16a42c581ef0572)) (q (w 0x3fc0b549b38ae6 0x135c4d949b58202 0x10e42b987e70b22 0x165a4d9c44306ca) (w 0xb5c40849b7835e 0x266c41849b989b2 0xd2c4ddc9811337 0x261613f8984937b)))) (q (q (q (w 0x26d24dec9bd0885 0x26e44de49bf80a6 0xca44438590937b 0x26cc4de488789b2) (w 0x43c4c649999332 0x26664cc843e9367 0x24524dec02d0929 0x11e24e0c1d3039e)) (q (w 0xd4c24849c388ce 0xac4de49c5869e 0x271e21a85bc937b 0x14f24e4c4350edd) (w 0x119c23b49cb8a06 0xcbc199847e939b 0x8a42a985a2939f 0x267e199899e93a3))) (q (q (w 0x2d4051802d0611 0x26aa4e9c43b02ca 0x1edc30b829b0cba 0x11e44e185410996) (w 0x96c45849ab939e 0x5844e9822d0fd2 0x267c4bb89ab021e 0x26640af83c7081a)) (q (w 0x196a458c1f503e2 0x26ae26389a30c1a 0x274e26684c90b5d 0xa6c1ef83670f6d) (w 0x3fc4c6827d057e 0x7d40f8815f021e 0x27564e984410656 0x26ac4cf829b0fa5))))) (q (q (q (q (w 0x270c2a082f8933f 0x267e4e9899f08f2 0xa6c2a089ab08f1 0x267c1a685b50b5e) (w 0x11044ea89bf0656 0x7d40f889991162 0xa6c2bd85b29163 0x27561998476933f)) (q (w 0x275e1ef83e50625 0x276605a809b0bce 0x214a4edc4671379 0x2d4051802d0732) (w 0x50a4eec99902ca 0x196c2fe89a31386 0x277e0b585e70bba 0x277a4f0c27d057d))) (q (q (w 0x7c44e7899100a6 0x256a4eec99913ba 0x1d8c3b389df8b8a 0xafc14b829910f2) (w 0x26c423822b04fa 0x7c40878165016a 0xe6423f49e383ea 0x273c2f3865b1346)) (q (w 0x279e177885293cb 0x96c4f1899113c9 0x26640af89dd045a 0x135c2cf49dd9162) (w 0x1b4c4bb85c50afa 0xf7445889dd0d9e 0xd342d748b19332 0x269a4bbc40d0882)))) (q (q (q (w 0x6bc2c949a7898e 0xa6c15f49dd89b6 0x279621a871693c7 0x11fa4f4c021058d) (w 0xf9c45849eb8b1e 0xdc418548b19332 0x136c3ff89dc9333 0x25864b089908fff)) (q (w 0x25843f186bf0145 0x8443a88699051e 0xe542a649dd8e16 0x8cc131813708d2) (w 0x182c14c820d057e 0x22aa1cac1f503e2 0x17941ca49ed808e 0x1afc3a589dd13da))) (q (q (w 0x26421cac8b107ce 0x21e42f285f7022a 0xa3c34c49918c16 0x26143a880a312c2) (w 0x84435f874b1322 0x7d40f887e30e16 0x16c41c4841693bb 0x4dc31884ff0a9a)) (q (w 0x83415f823304c6 0x264432886650532 0x110c1a589dd12aa 0x1d2c0f881f5087e) (w 0x3c32744178d7e 0x16424c8c0090026 0x6c44db49dd89ba 0x27be194839a936f))))))) (q (q (q (q (q (q (w 0xe564588395082d 0x12aa20bc5030b81 0x26cc0b748b18a06 0x1e0e3c1898c9367) (w 0x27a24f8c2970b65 0x2bc12649e9820e 0x26ce0af89b293e7 0x20424fac10f08fd)) (q (w 0x1fa4fbc329065a 0x15c42e0406b80d6 0x27e632f84fe80ff 0x11da4fdc40d0b65) (w 0x16c24fec4c70996 0x14243fa49ff8af6 0xa3427587aa9403 0x3a4064808a9407))) (q (q (w 0x1b4007843306f2 0xde404540c9815a 0xbc41b14a0580e2 0x10cc03883790a0a) (w 0x1e862e287a0940f 0xb1413e80531365 0x196426e4395872a 0x199427f49b38c5e)) (q (w 0x282e26b853e9413 0x1652506c2810ff1 0x27641cd4a0f8aea 0xc1c01680a31166) (w 0x25cc16a836706da 0x1cc435b8053016a 0xe561ca89d98e5a 0x182a4f1c27f13c5)))) (q (q (q (w 0xb0a508c1f103ea 0x54c2534a138542 0x17145014a158a0e 0x240078660942f) (w 0xa9a50cc7330026 0xdb422146218c42 0x28761e183b49437 0xb0a50fc0530615)) (q (w 0x153c2e04a21853a 0x280c15585bc9447 0xe6a512c57d0b8a 0xb541da8a27870a) (w 0x25864b087f69453 0xe6a515c99f0f6d 0x16042d24a2d8712 0x28c6233847a945f))) (q (q (w 0x1252519c13702d5 0x4dc233894b06a2 0x23c06e8088946b 0x26416f83b88113) (w 0x12940f381a881bb 0x13ac2a785810952 0x1b2a51bc5a70b46 0x16042d04a398f8a)) (q (w 0x28f61a5843e9477 0x25043fa81e91269 0x25541894a039406 0x28fe4f0822492ab) (w 0xeb4520c5070955 0x1682521c4b50ada 0x29160d487fb09d6 0xa5c1088251147d))))) (q (q (q (q (w 0x291e0578a3f9142 0x11fa524c2cf060d 0x1eda525c11109b6 0xd9c1b68a4b12b2) (w 0xc43334a4d8616 0x6ec079808f0116 0x8a433a812d0242 0x154c185836506e2)) (q (w 0x1ac449885bd0516 0xe6a018c691129e 0xf7c4b047a58f4a 0x38c0454961887e) (w 0x3cc102805f019e 0xc2c1b283710cea 0xc415a8889126a 0x1a4435887110b92))) (q (q (w 0x29340f8894c8063 0x1c544a6c3e7130a 0x293638786af0b9e 0x25cc21d836712c1) (w 0xf741f287c10aa6 0x7bc43f4961851e 0x1c4386808b0272 0x35c1fd8009140e)) (q (w 0x1c44011866700b6 0x2d2527c0f3100e 0xdc433a8a4f0146 0x1c54147830b06ca) (w 0x253c0188717129a 0x1abc387886d0d22 0x14c0af8a470e16 0x258421f4031872a)))) (q (q (q (w 0x2794526894d0e2a 0x1abc387886d0d22 0xc42018a470e16 0x129a018c053072a) (w 0x172428185b90a9e 0x153c252494d896a 0x2534281812b0b72 0x24524a6c5c9096a)) (q (w 0xad4498496189f2 0x2936145888913cb 0x18ba479c8f30775 0x2882527c40d080e) (w 0x101c3194a2183e2 0x25e405a4a51881a 0x29561b3844094a7 0xb542f28a4b0c15))) (q (q (w 0x16fc4b0875a9497 0x21224b0c94d1282 0xbc43438a3706e2 0x1da436a84b5140e) (w 0x28c408887f89093 0x1f144ba88490eba 0x1a94147894f100e 0x292c3fe89610ede)) (q (w 0xa6414f829705aa 0xe244ab4849853a 0x21264f6884892af 0x1b4c518894d0d85) (w 0xa7c4fe884901fe 0x261452540ff85aa 0x280a424ca2107ce 0x25863ad87570d8a)))))) (q (q (q (q (q (w 0x21e4525c20d0465 0x25344b04a5794a6 0xb0c0fa8a5692c3 0x44452b4a599442) (w 0x5b252bc2d51462 0x286a52bca5703e2 0x3fc52c4a5b87ca 0x2d207fc2d513fa)) (q (w 0x26d44244a598462 0x25862e489609093 0xc2c1b3836d12a9 0xb544da8a5d8fa6) (w 0x25d6009897494bf 0x28dc3e082f10afe 0xa3c3e287690daa 0x25d63b4897494c3))) (q (q (w 0xd9c1b688b30735 0x12d453083dd0616 0x1ff43b786a50eba 0x4dc424896114be) (w 0x26d407f8a59026a 0x3fe16a89fd05aa 0x6ac424ca5310f1 0xa643a985c91262)) (q (w 0x1d2c3608297053e 0x4540b549618d7e 0x26c35f85d90bea 0x258411c82c303ea) (w 0x294452a49619442 0x1f4c1688a5312aa 0xa7c35f874b14ba 0x1d244a6875312ab)))) (q (q (q (w 0xe5407f8961026e 0x1d4a07fc03100a6 0x18b44f34395886a 0x26d44f6895312c3) (w 0xb544b049e785aa 0x294e21a876692c3 0x295a424c9b51091 0x44452988490532)) (q (w 0x26d41b389e71462 0x100c16a84411442 0xd9c4a989609093 0x4d409b81010882) (w 0xe561ca88490806 0xa7c16a89fd14bd 0x1f121cac39512aa 0x3fa424c5cf051e))) (q (q (w 0xc60298031072a 0x1eaa07fc0af0f4d 0x84407f43958b86 0x135c1ee881092a7) (w 0xe562be83950b46 0x110a4aac3e7087d 0x16e43b4496186de 0x41c11149b589aa)) (q (w 0x13444da49e78216 0x28862a98226936b 0x294e04c82df0775 0x295e1dd85550951) (w 0x223252cc3e70e29 0x33a52ec93b04fa 0x56252fc229025a 0x298625484a503ce))))) (q (q (q (q (w 0x237a236c4d308d9 0xebe11683af0fc2 0x298e1ee87c10d21 0x16ba532c38f0595) (w 0xab42dd4a678ae6 0x81410088370352 0x20be284882e94d3 0x22a535c5c90acd)) (q (w 0x16ea536c20100de 0x23ba537c50b056a 0xc44ec48ef855e 0x2766534853c8063) (w 0xbba534c2150451 0x13c4cc4a718c5a 0xc141a7844094e7 0x1b84127870a94eb))) (q (q (w 0xd9c1b6899a94ef 0x6a24cdc443087e 0x156c109821f112e 0x140c2db888908da) (w 0x44a10fc5390a16 0x6cc2dbc3130bf6 0x164440685970aea 0x29d61b38a74901b)) (q (w 0x16a437283e71335 0x29ee127803114f3 0xf9c38785a91335 0x29dc21c85d714f6) (w 0xa04162499b8062 0x1b402d866894ef 0x3cc4a7808d011e 0x29f633f869b14f7)))) (q (q (q (w 0x260c2a6827d1131 0x16a441885750796 0x260421f84430696 0x110c4438a7d08ce) (w 0x2d244cc44306e2 0x27041614a7f8606 0xb4c26c84769503 0x2a1613e82289507)) (q (w 0x2262543c5f70225 0x14bc0c384b70302 0x96c21c85d70a5a 0x22ba0c0c99b045a) (w 0x81c0ff86810cde 0xb2a0c3c5390406 0x15402b821f129e 0x29f4362867f0d36))) (q (q (w 0x61c292850309a2 0x110c1b2843f0806 0x12441178a7e843f 0x87c48a84670a9a) (w 0x15d41e5818709f2 0xc4406883109ae 0x221c1b289810b52 0xdc421f834b0806)) (q (w 0x7fc0d4421f8886 0x14b629c82930406 0x96c21c821f0bad 0x6060c0899b045a) (w 0x82c15687af0451 0x73c04c823312a2 0x73414e82c31362 0x1a6432b80f30bc6))))))))) (q (q (q (q (q (q (q (q (w 0x16540dc827d09ba 0x19f42ba82070b22 0xdc41b384031062 0x2614221843f06da) (w 0x16a40c0874b0d7e 0x8b412d84390bae 0x12417741819336 0x2714220421f860a)) (q (w 0x1afe17183048cdf 0x14b210fc21f0615 0xf9c0c0452d8a06 0x226651e84428303) (w 0x22be14e813b0465 0x17944bc813d046d 0x12424a8c60b10f2 0x19bc4cdc34d0692))) (q (q (w 0x14b625b852c8cdf 0x1b8251ec2df0609 0xc421c85d714f2 0x61c26b880c94f3) (w 0x221c4c0836506e2 0x61e20184b70a06 0x253c53d80550cd1 0x89233fc67f040e)) (q (w 0x19fc233854d0416 0x15d41e5827d0eee 0xd944c088311306 0x10fc2218371110e) (w 0x19fe32e85008797 0x110c2d481870795 0x61e0188899087e 0x193c1e5c0551211)))) (q (q (q (w 0x3cc2ca827d0eee 0x253c33e8575040e 0xd941b683711062 0x1d2c44c8443087e) (w 0x61e1f385a9030e 0x5e04680170115 0x14e2406c2d514b9 0xb12443c4b70a06)) (q (w 0x514122490983ee 0x29ee26b85969307 0x10fc1a589b91375 0xf9c34c85a90886) (w 0x175c0c08a79030e 0x10ac1d941818872 0x26ee0db8112830f 0x129a53cc4f90925))) (q (q (w 0x16a4252882d905a 0x2a261ad82fa94fb 0xfc13c449b8936 0x100418c83fe84f3) (w 0x100614f82be87ff 0x167a545c5cb0ad5 0x138c2cf4a8d8ba6 0x2a4616a8306951f)) (q (w 0x11da549c0090c99 0x173c2b54a9589ae 0x2a660958248952f 0xedc1da835905f5) (w 0x3c5494a9b871e 0x17c0474a938026 0x236e46d8770953b 0x2a7e27381230905))))) (q (q (q (q (w 0x129a550c4b50ad1 0x120a095c4a50256 0x12ec2b44aa388d6 0x243a553c5c9154b) (w 0x2ac326490f83d2 0x24ac4504aa9814a 0x173c552492b8422 0x12c4235812a9557)) (q (w 0x2abe2588568955b 0x179a558c1b7132d 0x18cc189871d013a 0x2ad62fb86329567) (w 0x16fc2de890f106d 0x76c0ad4ab78556 0x215e14588569573 0x2aee1f08405087d))) (q (q (w 0x2af614089b70589 0x2afe08081030465 0x16fa560c46b0ab5 0x23141144ac38a16) (w 0x2b1608e8228918b 0x117a563c0f708b5 0x2b2e2e98ac98702 0x16fa566c5030b71)) (q (w 0x2b462848acf884a 0x16fa569c4290b7d 0x29ba56ac509086e 0xd641db4a6f8afa) (w 0x7e41614ad7876a 0x2b6e25a856695b3 0x159a56ec29f0b61 0xf7422d4adf8962)))) (q (q (q (w 0x172c2b34ae186ca 0x2b9607b846095c7 0x2b9e1d9803f0769 0x2ba605682f30771) (w 0x2bae1de85d50acd 0x1172576c2db0909 0xa7c11a4aef81ea 0x2bce110848295e3)) (q (w 0x1fca57ac09f046d 0xbcc1dd47f3826e 0x77e0ef808c95ef 0x28ea57cc55115cd) (w 0x77429d4a3b89c6 0x2bf6235848495f7 0xaf23ecc4190fb1 0x160c1ed4aff853e))) (q (q (w 0x3d422d4b018836 0x10a45724b0387ee 0x2c161c68ae695cb 0x23a583c4b90ad9) (w 0x1ed2584c37f00c2 0xa3c47b4b0b851e 0x17145374b0d8afa 0x280e2e28a0294df)) (q (w 0x130a587c50d0a6d 0x142429e4b1182be 0x2c561c683b49627 0x156458bc2b30499) (w 0x2c6e3e1824c9633 0x167a58ec5d30f69 0x2c7e2be84e30b8a 0x15a2590c1d70a01)))))) (q (q (q (q (q (w 0x10417d4b238b92 0x2c9e0a68248964b 0x1692594c4b509e9 0x10842dc4b2b87ba) (w 0x28062128a00965b 0x17fa597c1c30251 0x93c11246358c6a 0x93c08e88009663)) (q (w 0x2cd614782289667 0x173418a8375105d 0x17b615685ec905f 0x8040d488371112) (w 0xbdc5324b37840a 0x1fe2532c3b9076a 0x1fe611988af0532 0x2ce60a481ff031d))) (q (q (w 0xc4a59dc3870749 0x1eda59ec333078e 0x4a2152c2a3054a 0x12040e081298042) (w 0x167c2a78483167f 0x2d062e784e30f6a 0x124424a81d7027d 0x2d1623586da9687)) (q (w 0x28be0d48289145d 0x15f415a85c3138d 0x2d1e1f3888c938f 0x1f661f7838d0fb1) (w 0x8d25a4c2ab0bc1 0x6a23cbc09f0f2e 0x168c2cf81c704d6 0x61e1c681869697)))) (q (q (q (w 0xe925a2c4b31689 0x2d360508237005e 0x230a5a7c2d508f5 0x2ac31c4b518baa) (w 0x26fe4df86a68c73 0x1eea5a9c297057d 0x2bc12447bb8162 0x2d5e157824a96ab)) (q (w 0x22243444b59828a 0x18e2344c6c701fa 0x514157824b014a 0x894113811b0d12) (w 0x237231cc24f0422 0x1ea41d1468982a6 0x18e631c89be8d8f 0xb6a3d4c7e90da5))) (q (q (w 0x13042b448dd824e 0x48c4514b5b84aa 0x40c0808af496bb 0x96a57ac6390d5e) (w 0xa5c4ad4b5f82be 0x140c2f04b61957e 0x40c08087e896c7 0x27c5b086b696cb)) (q (w 0x4043f482370da6 0x171431c86af0206 0x18e45b286ae96c3 0xc125b0cb610da6) (w 0x12d45754b678662 0x2dae12a89be96d3 0xeea5b6c33d05b5 0x1a9a5b7c5c10aa2))))) (q (q (q (q (w 0x17242b480310982 0x1a9e5b5839d154e 0x1aea545c3bd1515 0x1ea45b58a8b0d4e) (w 0x40408186390d5e 0x1a9c57a86b68d4f 0x1ea62e585688d4f 0x2dae2b9840b0b5d)) (q (w 0x13e428184930d85 0x41408085cd0b7e 0x2dc657a86b7086a 0x52424184e7106d) (w 0x26fc257854f023a 0x153c0c084af094e 0x3f428185c10b7e 0x1adc21a8b610d9e))) (q (q (w 0xa5c5b886bb15ea 0x1a9c5b286d3157e 0x29e207ec6390d5e 0x23ca353c1050202) (w 0x41435385c10aa2 0xa5c57a86b7086a 0x40411b8099157e 0x1abc5b286d30206)) (q (w 0x3f436141018c72 0x52452040fd8202 0x40e04c83ba8203 0x902082c7ed0a01) (w 0x1a9e253863986b6 0x15b2357c50314f9 0x3f435546b784a6 0x1aae1df86b681fb)))) (q (q (q (w 0x153235dc3f90b45 0xabc07746c38af2 0x1b4e2e48aa08d9f 0x145a357c4b50d5d) (w 0x23ce29b853f06ae 0x14fa4dfc02105b5 0x24aa520c4e906f6 0x17145b1492b84a2)) (q (w 0x2afe127872294fb 0x2ce257ac5c51619 0x131c59e4b0d896e 0x40625b81009673) (w 0x26e238cc57d0e31 0x2c54d49b987d6 0x20be190882e9537 0x1ffa270c4c709c1))) (q (q (w 0x3cc06447ff835a 0xe562e183948193 0x2d024fbc32b13ed 0xfe45854b3d8976) (w 0x2d061c388429617 0x2d8609c804702d5 0x2b225b1c5c70fe9 0x94c2b44b658b9a)) (q (w 0x2dce102853e96e3 0x4b609680f501ad 0x2dd62bf83f30f81 0x169a5bbc4c109e9) (w 0x9442b54b79867a 0x2df619d89be96f7 0x11725b8c4c116e1 0x9841194b7f8782))))))) (q (q (q (q (q (q (w 0x202c2494b8184be 0x2e0e0e981d11017 0x119c5c2c2e50921 0x26463a68990970f) (w 0x169a5c4c57d0ab5 0x4fa5c5c4eb051a 0xbac3fb413f804e 0x10525c6c0fd0742)) (q (w 0x1d9c5c7c6170c8e 0xfac430839a9723 0x3f450685949727 0x2e561a58308941b) (w 0x4525cbc1ad0229 0x14442e04b998bea 0x2e762e187f49737 0x117a5cfc4210775))) (q (q (w 0x2cc25d0c37b07ee 0xa042ca4b318422 0x108c0538a649747 0x16ba5d2c011000a) (w 0x16c25d3c579081e 0x10443db47938f26 0x264a5d4c0fd081e 0xcac21f49938b8e)) (q (w 0x3f417c4bab8882 0x236607e88d885f3 0x176249fc0fd127d 0x3f400045d981fa) (w 0x177607e85dc8003 0x179a459c0fd1165 0x3f442345e781fa 0x179607e85e4908f)))) (q (q (q (w 0x1832305c0fd0c15 0x3f443c460d81fa 0x178e07e85e290f3 0x66a301c0fd0c05) (w 0x3f438e419b81fa 0x28e07e80a28e3b 0x1eda515c0fd1455 0x3f450847b781fa)) (q (w 0x187607e861c9423 0x26aa3fbc0fd0fed 0x3f44bc49ab81fa 0x254607e895092f3) (w 0x1fe2559c0fd1565 0x3f415247f981fa 0x7bc1b2853e81fb 0x2eb61b387b6854b))) (q (q (w 0x5025b8c5cf16e1 0x182a5d7c5e50bfe 0x1e341244bb18bca 0x53425984a68f1b) (w 0xdc43424bb388d6 0x2ede28b8538976b 0x4c004800f0cd5 0xa645084bb98e82)) (q (w 0x124a5ddc2bf058a 0xed25dec2370a92 0x35a5dfc38f0152 0x2de206dc0d501b6) (w 0x640c44b798676 0x154c2cf4019831e 0x5de08481769783 0x31604a83d70189))))) (q (q (q (q (w 0x2f0e20882e10741 0x21f20cdc19b0c41 0xbdc2544621849e 0x10143194bc5829e) (w 0x74c27f4bc78812 0x91c0a2881a9793 0x170240dc2530496 0xb443fb4bcb8556)) (q (w 0x2f3e04f8234979b 0x2f4626784d50b41 0xc6c24089bf0905 0x129a5e9c4d3099e) (w 0x1042524bd5895e 0x134c2688bd7894e 0x2f6e09b816c97b3 0x12925eec2df0955))) (q (q (w 0x1b9a5efc4d309a2 0x4bc0a68be190fe 0x2f8e26984d1094e 0x2f9626784d50b3d) (w 0x4a624181290901 0x134c26a83850ab5 0x5640f78be297cf 0x134c25381a517b2)) (q (w 0x20143884bd989a2 0xfc01d827297c7 0x134426a889497d3 0x2fae097887e912b) (w 0x1b9c5f6c2df111d 0x2f665ec84af0e9a 0x13445ec8beb0959 0x2f6637381ef09a6)))) (q (q (q (w 0x1ebc2414bef896e 0x133c0d381a50e9a 0x134439441a789a6 0x1da45f1872989a6) (w 0x1ebe5ec81ef17de 0x13543d787c30b81 0x8723d7c1ef09a2 0x2f8e04f895d92ba)) (q (w 0x2fc65ec8885164d 0xe9c5f8809f0e21 0xb7c2018bd9030a 0xbdc39987af04f2) (w 0x134c2688041094e 0x2fce21a87ae97e3 0x100c5f987f10ed1 0x134c253812f0f5e))) (q (q (w 0x92a3f8cbef09a2 0x53439481850f86 0x2fc412087f10e22 0x2f640f7832104f2) (w 0x2fbc25542798f5e 0x5e425247af89a2 0x2f6426984d10f5e 0x7bc402417984f2)) (q (w 0x8940be822884f3 0x257c3b447af84fa 0x46c31147f1853e 0x257e10882448c47) (w 0x23e25ecc39f0471 0x9245f38bef8132 0x5e43ab824f0422 0x2a1c43c4bf18e66)))))) (q (q (q (q (q (w 0x6cc04f82350532 0x1d02543c15f098a 0x170420184290882 0x135414b829f0ed2) (w 0x82c5e74bf389a2 0x1f945f887110f5e 0x19fa5e7c6fd0e66 0x2fcc0dc86031336)) (q (w 0x2f3c23c8299053e 0x82c4578b85150e 0x1f945f887110f5e 0x69c23384c50e66) (w 0x69e0bc87570dfa 0x134426a82970fe1 0x6cc0dc84788f5f 0x1ebe3d782c288f3))) (q (q (w 0x188c0c647f183de 0x2a412782110f76 0x1c4412782110492 0x6360d386fd0fe2) (w 0x1c42311c21116a9 0x6340c186230f5e 0x60e0f786fd034e 0x63626884d51659)) (q (w 0x134426a85cb1179 0x188e057824a834f 0x1d023d7c7810ee1 0x211c52847bb8baa) (w 0x2a1e20584408fe3 0xee2596c0310df9 0x26b43f44b55815e 0xa043db49ad826e)))) (q (q (q (w 0xa5c04c824c970b 0xb0c05a8885179f 0x60c37381ef00a6 0x236e17288da97e3) (w 0x1c445f9c13710fd 0x1d5c37381ef17e2 0x23c20c1c18302f2 0x21d2478c2ed0142)) (q (w 0x13542dd8bf1852e 0x2fd60c1852f09a2 0x2fde2ba83e30b21 0x13445fcc29715a5) (w 0x1ccc172881c97f7 0x2ff612886fc903b 0x100c07b88c71681 0x14bc104839d103a))) (q (q (w 0x68425d874d0a62 0x5e43ab8183034a 0x102c3c088028343 0x1fcc388824b052e) (w 0x1d5c5fa876905ca 0x6843a0881902f2 0x1fcc3888bfd0dce 0x5e43ab81a10e82)) (q (w 0x6863738bf50ed2 0x60c25d8b2d0dcd 0x2643e845318342 0x9445ed87108fa3) (w 0xef402986fd0ad6 0x68439985310e82 0x1d5c0f786e70a5e 0x60c260818302f2))))) (q (q (q (q (w 0xa7c31187108343 0x1f5c1dd4531852e 0x9e43b44623815e 0x8a437e47d797ea) (w 0x1fce087827d0ab2 0x1fcc40ec05302dd 0x135437e82110ab6 0x1b9c3eb871109a6)) (q (w 0x9723f9c1ef057a 0x2bc12688c78422 0x6843f982970a62 0x1f5c3888bf50ed2) (w 0x61429882c28343 0x1da40c181ef0342 0x2fbc58d418597ea 0x5e43ab81ef17ce))) (q (q (w 0x2f8a0d0c1850e66 0x1ccc3ab853185ca 0x1c4414f8179030a 0x6865fa87690342) (w 0xa7c4d68bd90475 0x221438847d7826e 0x5e43ab86e70fae 0x6143998bf50ed2)) (q (w 0x2ea445a47d78342 0x84413f8a830e22 0x11e42d086fd0eca 0x2e1c27e87e504fa) (w 0x14bc25e874d08ce 0x1d5c26784c509aa 0x6840c2873302f2 0x2fd43b481830fae)))) (q (q (q (w 0x60e306866482f3 0x1bf20c2c2e50e65 0x7bc162827d0456 0x5c60bc817102ea) (w 0x7bc0bc812f17c1 0x27c482417182e2 0x13440b8853682f3 0x15cc2c941a1899e)) (q (w 0x1f5e14f85b48a5f 0x17fa3f2c5cf0341 0x21ea3f9cb430bca 0x21ee0b884cf09a2) (w 0x6843dd87e50eca 0x1eee45789508343 0x1b9a3f2c3870735 0xc12442c1a10982))) (q (q (w 0x1d5c39982e505aa 0x68425d874d096a 0x133c268853b06ca 0xe745964b1b82e2) (w 0x68425d8b1b110a 0x2ea446187409753 0xf843fb48c39636 0x2d43c3809d087e)) (q (w 0x2dac27d84c500a6 0x12d43ab88850816 0x17243b485d50e82 0x68446185cf0eca) (w 0x1d0459688849637 0x68425d88c30baa 0x69c3a048859636 0x26d42018440834f)))))))) (q (q (q (q (q (q (q (w 0x5c4267853b06ca 0x68426888850ac2 0x2cb20d3c769034e 0x134429d8365150e) (w 0x5c426788850ac2 0x68426086e70976 0x2ff438848c3834e 0xe0434081f9100a)) (q (w 0x14ec37388c30e82 0x5c426784d10982 0x69c0d088850ac2 0x69e01d82fa8343) (w 0x13c0c681850611 0xc8418d86810706 0xee4399418586ca 0x15861f3880c831b))) (q (q (w 0x203623d89bb08ed 0x1034442c4fb0b5d 0x6840c087329187 0xd944be41818b16) (w 0x197455d8616936b 0x24945c381d70a02 0x119c541866f0302 0x16a426284bd0e9a)) (q (w 0x6842c584390bae 0x196c4ee41818dfa 0x7c43db860d0aea 0x100c2e082970586) (w 0xf9c21f8abd130a 0xd9c26284d109aa 0x130c237897d06da 0x122c43d81810dce)))) (q (q (q (w 0x6842c584390bae 0x133c4da88868303 0xb7c41e487b82e2 0x134429c84a506ca) (w 0x221e0b884d3099e 0x27c388889512a9 0x221c25786fd0062 0x21ec3738053016a)) (q (w 0x10e42eb81810eae 0x6320c0c1a10b16 0x63618482df05ca 0x1ccc5e2807904e5) (w 0x1d5c3948711013e 0x13c05a8099031a 0x115c22983810d02 0x134429c8365088e))) (q (q (w 0x134c2678321034a 0x2ec203cc5cd02e2 0x24bc16184fd0ffe 0x6364f184c5053e) (w 0xb8c0d2c4db0b6d 0xf8c182847708f6 0x1c4412782d514ba 0x13144b88049031a)) (q (w 0x1bf42338a8302be 0x114e2fc8112888f 0x11dc23d85e509b6 0x119c05a89db05aa) (w 0x18d45a144578e9a 0x124181818d06e6 0x119c4cd8a83009e 0x28b20c6c74d08ae))))) (q (q (q (q (w 0x115e16a830387c6 0x1d5c3a6818d088d 0x57c03c84b7097a 0x1e63a085cd0ed2) (w 0xa0401782a11761 0xb1443f82c313c6 0xe0441e868103f2 0x195a0c6c4c506ca)) (q (w 0x13744c586358bc6 0x164c16283330362 0x278c2b984c50fce 0x43c49f816a90f7) (w 0x9f414086fd131a 0x68426289e310f6 0x130c23786e700a6 0x63429c81a10916))) (q (q (w 0x5c43a087690dce 0x21fa261c4cf09a2 0x12b4315812f1422 0x1314268839d05de) (w 0x134e16f875709a6 0x18ae08881f502dd 0x134c17c839f0e65 0x223c262802d0692)) (q (w 0x15cc4f180b512e6 0x1d5c257874d0c56 0x13440b8818d0a72 0xdca269c053099e) (w 0x130c269463b8c76 0x17343b480790dce 0x2d0a03cc1810e82 0x119c4ed839f013e)))) (q (q (q (w 0x4e417689228303 0x134e20883128987 0x1da40fc8bfb0585 0x14ec1c0818d0d02) (w 0x6360b884cf09a2 0xf841f4834f0c65 0x6343a084430882 0x14c05a802d108e)) (q (w 0x14ec1b284c5107a 0x6360b884cf09a2 0xe040c284470ed1 0x1d3425b875706ca) (w 0x14ec0c686e7097a 0x133c26881710a6e 0x6144be8740830b 0x134403c853b06ca))) (q (q (w 0x1fc203cc171099e 0x110c21f8b6106da 0x16944c683dd021e 0x135437e869f051e) (w 0x17143b484cf098a 0x1d942e987410dce 0x110a0c2c1a100f2 0x6361b6830b065e)) (q (w 0x284a0d0c40b1659 0x15e43178a2b1422 0x267c220836705f2 0x12bc3a6862b0342) (w 0x1da426281850eae 0x1b9c029818d0b8a 0x1e43b285d30e82 0x110401687f0830b)))))) (q (q (q (q (q (w 0x61429c8365107a 0x1d0402980b5031a 0x13442e285d30ed2 0x1d940b884cf098a) (w 0x18720c2c6e700f2 0x5bc12f81b30542 0x7e426282c50586 0x2fec1608bd08343)) (q (w 0x14c0fc81a10ed2 0x1e43b283810d02 0x13440c2853b0dce 0x2f920d0c171099e) (w 0x6843a0844307ba 0x13440c2853b06ca 0x1e43b28171099e 0x2d44ed8846830b))) (q (q (w 0x111e02488468343 0xdb416989d50885 0x1a7e02487f685a7 0xb4c4ac86330342) (w 0x68626284670cde 0xb4e3a684bd17a5 0x7ec02485dd0c21 0x25bc0d78309098b)) (q (w 0x1ec16182bf05be 0xd941c1829f17be 0x12dc39485390e22 0x134416981a10eae) (w 0x5c426783210636 0x1d042e2876902be 0x25c203dc7650ba6 0xd941c08681009e)))) (q (q (q (w 0x110c1ee859e8343 0xd943a681a10e82 0x1ec29b853b097a 0x135403c8765030a) (w 0x1e60b884cf09a2 0x183203dc29b13fd 0x4d4423417183ae 0xf1c2c8413590f2)) (q (w 0x2742f341858aea 0xb4e12787748343 0x1e2a18dc03f0481 0xc8604f8029004e) (w 0xe0e0a086030bf9 0x133e150829b0c15 0x22b407744d1949e 0x18461c38b9289ab))) (q (q (w 0x8e2340c12f092d 0x150424946e7825e 0x1c461f08bac8dfb 0x2582394c3e91435) (w 0x4f4478473387d2 0x7540ec84928e83 0x1d5e00d82da8e9b 0x3a23b2c3010735)) (q (w 0xbc0b647698076 0x161c154827a90f7 0x22240d480130176 0x1b403780710c9a) (w 0x221e03c86a90422 0x250244ac4291325 0x6cc30548ad8b8e 0x5bc2f281d504be))))) (q (q (q (q (w 0x27416182c502da 0xbb41d248f18166 0x28b24b0c1a10bce 0x9459d4971878e) (w 0x264e09c82ed02da 0x83c13282610579 0xe6c59c8476936b 0xd3c1e6863305ae)) (q (w 0xe1c478877b074a 0x211c4da854d099a 0x264c1c389610bca 0x174c3ee499388ce) (w 0x99e13383ce936b 0x26ee16b89d50735 0x13340cc86050a99 0x248c1a885008333))) (q (q (w 0x268c4e18161122a 0x18164e0865b0cca 0x182c189840f133d 0x58448a84c909f6) (w 0x196c30289a31386 0x7c40fa89610bca 0xe1c23389bb0986 0x5841a989148c0b)) (q (w 0xf8c23d8633171a 0xe1c30589850732 0x179423381f103ea 0xe1c0008199108e) (w 0x26ec30289a388ce 0x130e1c384670986 0x18162e983f91121 0x9fc2a68265057d)))) (q (q (q (w 0xe1c2f2860b0aee 0x27061a88a669123 0x2dfc3e284271525 0x3d42e9828f16ea) (w 0x190c1f649c380f2 0xc441f646438c32 0x27562148b6487db 0x21ea261c4c31325)) (q (w 0x6842f383a5008e 0x75414182ba90f7 0x18ac0b68143032e 0xf8c1e3877b0166) (w 0x1774189861b0bfa 0x214c17382e1108e 0xb5442189f713fa 0xa0e1c3887b12e6))) (q (q (w 0x10a415985cd0b7d 0x2f244ff461b8a06 0x277626784111327 0x21e20ccc4cb0331) (w 0x164a32fc65f1326 0x5ac2a0847304fe 0x6640a1889110f2 0x211c2ee80010bfa)) (q (w 0x7d41c380b3013a 0xf8c4c2489183e2 0x283a4c9c63310f2 0x19041b94a1387c6) (w 0x214c17382e10bce 0x7e44b982d513ee 0xf1c3fb42838506 0x210c17389f713fa))))))) (q (q (q (q (q (q (w 0xd3c1c3897305aa 0xa0a52ec3a51437 0x66447842838986 0xe1c04e88910002) (w 0x224602380b48987 0x10fc1a483df0c65 0xe1c22083a11756 0x2a4e4fb8442950f)) (q (w 0x2a1c2048bc713ae 0x68442380010332 0x1f8c58dc387013a 0x264c37542838506) (w 0x1e0a4c9c195032e 0xc4a3c1c28f07f2 0xe841708b2d88ae 0x2cb25c6c6e5070e))) (q (q (w 0x2e341cf8b950dca 0x3d43c186eb1372 0x11bc2ae80b30342 0x1e0a5c6c2830d1a) (w 0x2cb23c1c55d01ea 0x136c2c94b2d8bce 0x26e41738b2c972b 0xd3c3c186eb165b)) (q (w 0x1b7c5c6877b074a 0x1a34372846f070e 0xb5c1cd4b8d8506 0x10142f389d70626) (w 0x1dec1d280290812 0x1b945c68b1b016a 0x872141c3870506 0x27c3bd83871436)))) (q (q (q (w 0x26e43c186ea9437 0xf1c4eb83130dbe 0xd3c23785e71086 0x27c3bd8387043a) (w 0xa0c50d86e50d1a 0xe1c141821d05ce 0x1514133820e8507 0x996132820e84cf)) (q (w 0x5ac0b781cf0285 0xe94017816a8f07 0x16ba58dc09d008e 0x2c2a5c6c5a50ae2) (w 0x1d4c3a38b0b8ba6 0x15de2bb85929753 0x4540b681930285 0x23c20a1c783172e))) (q (q (w 0x2742f2899f1422 0x6cc15382ba8f07 0x2e5c08a81950326 0x17e41728142832b) (w 0x2cc2ee85e50bfa 0x1dec04e809f0506 0xc4a153c3870742 0x40cc883d0696)) (q (w 0xaee1cf809f0342 0x9844ff848d0a99 0x2f461cc8306975b 0xafa5e9c39f0166) (w 0x5ac14d857b175a 0x10544788b971422 0x2f4e5e982a6975b 0x6540b781f906e5))))) (q (q (q (q (w 0x2f1c188840f107a 0x187c423839f0576 0x17e400081990c7a 0x27c04e85dd0bca) (w 0x6643238bac832b 0x17942fc81430002 0x27405985dd0bfa 0xc3c1948443013e)) (q (w 0x2f4c1cd8195061a 0x2cc1538283070e 0x179c5cb8b1a8003 0x287a0cac5fb10f6) (w 0x17e40a141998656 0xb9c2ee85e50bfa 0xc4a0a1c05305ca 0x50c1d242a785a2))) (q (q (w 0x13241534143870e 0xd3c207829f0f26 0x1f8a153c387074a 0x2e5c0b640018002) (w 0x221c36742bb82d6 0x48c05e80610352 0x1aa411480d301ae 0x1bb2188c0790422)) (q (w 0x15d42bc86eb112a 0x18c418982670a9a 0xe6417282d105c2 0xe842f286d90dca) (w 0x9942a64267870e 0x10a41e486ed0b66 0xd94195845b0626 0xb8418583c10c62)))) (q (q (q (w 0x99c1cd83dd05ca 0xe1c1ce855d0742 0x1b7c07a85e50dca 0xc4403442658d1a) (w 0x8a406b81270246 0x207c37583f9051e 0xc3c1938331082a 0x1b7c07a8211061a)) (q (w 0x13740c240698806 0xf3437582679746 0xd2c22d831307f2 0x1a418483c106ca) (w 0x1b941ce855d0732 0x3d432d86510dc2 0xc1c201868d0dbe 0x1b6404c8265073e))) (q (q (w 0x275c4f7844280d3 0x2a1c2048bc704cb 0x2cc0d0884700d2 0x1b941c3809f013a) (w 0x264a034c0010506 0x1534376820f112a 0x11a418983cd081e 0xb9c2f285e7108e)) (q (w 0x1b941c386d905ca 0x7345064311869e 0x89414788890dd6 0xf342a6820b041a) (w 0x17942f384690626 0x8b412d82e505ce 0x1b941c3855d0622 0xb4403c834f0d52)))))) (q (q (q (q (q (w 0x1b7c1c383a50ef6 0x1a434682830732 0xb9c2f342838002 0x1b941e4c3130623) (w 0x187e1e383a5069e 0x187c1f589c30dd5 0x1b7c141839b07ba 0x1dec346839d0aba)) (q (w 0xa0e000838700d2 0x179c132c2650625 0xa0c20280b50052 0xe1c1d2834f0dca) (w 0x600080690ef6 0x1c0a034c7a70e05 0x1bbc38086f5112a 0xacc2e688d48507))) (q (q (w 0x1e0c03487030aa6 0x97437d86ef0dea 0x43bd809f0132 0x134c141461f8aba) (w 0x197a269c6fb0342 0x23c44dd81f108ce 0x103c20884cf09a6 0x179442382830c56)) (q (w 0x1bec1c3809d0166 0x134e1c38a5d1436 0x27426189a311e1 0x83a261c9b91436) (w 0x153458d820f8bca 0xe6c4c2847108ea 0xe1c1e383cd030a 0x28444ee841488e3)))) (q (q (q (w 0x21ec325865d03ea 0x186430b862f12c2 0xe941a784710626 0x286c26989b90986) (w 0x19ca238c6fb070e 0x3d447881f91596 0x1bd438083f90df6 0x6660cc839a88eb)) (q (w 0x1a3c23a84710285 0x66418941438806 0xd3c04f840f054e 0x2dfa0ccc387043a) (w 0x1bd420182a781ea 0x50c0cc87030b8e 0xe742ae870107f2 0x65437a86fb0d1e))) (q (q (w 0xc4a0a1c38708e2 0x103c20885730c22 0x11d65d184dc8333 0xc3c1e383cd04cd) (w 0x99e1c381950cb6 0x10541a7834b1079 0x50c0cc865104ce 0x1bec1c38471032a)) (q (w 0x21620a1c0010c3e 0x1bec543426785ae 0x11c63bd809d108e 0xc4c42381a11121) (w 0x1bec2028409178e 0x99e1c3826708e2 0x1bec133819504c9 0x11c42028409070e))))) (q (q (q (q (w 0x1b5c0a1c1430002 0xa045ca40018002 0x144415a85e0832b 0x99e2e68b7e84cb) (w 0x15da238c11502d1 0xb843fb44c384fe 0x15de0ab84a889a7 0x17862b889f1048d)) (q (w 0x169c4e884d713e9 0x1a442e387dc8c33 0x186230fc57d0e12 0x1a945d4828f0ba6) (w 0x1b4021465f8e8e 0x15ec12f85b28d9f 0x12bc281892c8f07 0xfac1f1863290b3))) (q (q (w 0x1cec1fc869890f7 0xfb618683ec910f 0x1a72478c5450b21 0x134a4c9c73f07f2) (w 0x2cba269c2d105ce 0x424122401d803a 0x140c5ea49a38216 0x4dc24b49bb88d6)) (q (w 0x27762e986f49387 0x1c224f7c54f0901 0x12bc24049f18ba6 0x1c0c4dd86f893eb) (w 0x26ec3aa4a0d8dee 0xc1250dc74b0ece 0x4bc4dd4a5d8696 0x27d623589f4950f)))) (q (q (q (w 0x2c6e37b86f90f36 0x204a0d4c0790351 0x1e4144481380f2 0x222603c88888513) (w 0xaaa2efc0790bbd 0x1e43fd42ab80f2 0x24d603c89348ff7 0x2472488c0791221)) (q (w 0x1e4004491d80f2 0x3e03c800e8013 0x2892009c0790025 0x1e45014a2580f2) (w 0x28de03c8a369407 0x322522c0791489 0x1e452640c980f2 0x128603c84a0949b))) (q (q (w 0x2762296c0790a59 0x1e455b49d980f2 0x2cbe03c8b4a956f 0x2cda5a4c0791691) (w 0x1e45174b3780f2 0x206e03c881a945f 0x5da5a5c0791795 0x26043b1407980f2)) (q (w 0x1b544dd86c482ef 0x1a4a362c1090d82 0x2ac1254b958012 0x2ea614e860a972f) (w 0x27f20a1c15f0285 0x4c3334bad85aa 0x18143484bc78012 0x2f4e00986529797)))))))))) (q (q (w 0x24009800f0cd1 0x2f662a785b897ab 0x2e5252ec34f14b9 0x2f7e0098b95801e) (w 0x12f408c84e70905 0x42c083822697c3 0x464273848897cb 0x9f435a4be7897a)) (w 0xc3418784148d6b 0x61b 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11275280471),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,85771705958532),(11,7674638256168252850309),(12,8560118009301034123397),(14,98967322140813),(24,1026920227353051177),(46,62871706577752443080212613),(52,6789226076824916902014),(53,668511197038682439720064057350),(60,1040433780048076967),(61,8523726907),(63,1148548761762906235),(68,7674638251220450508936),(81,47282624061446),(96,9224371956933029240979),(98,116010960257179),(100,547235391754325861582085693575),(109,1004423675800428684),(110,999917878961037335),(126,314468809833471633321831620652),(127,1148536114828992690),(128,127006881996969),(129,999917328870719511),(130,38085258972476226283339822),(137,160531650773029),(138,160535408902181),(148,71335183677961894102401192),(149,9187550532977523703905),(150,68917073743762315646640285),(154,32038674289823494663643175),(159,10846928735012546469897),(160,10847144907794660253702),(161,8120885289),(172,819750800968704134),(173,1035923583082487942),(174,1035927981531652230),(184,15089936610131060293671),(187,16912310364),(188,6912925751),(191,846776247694729353),(192,88859848225870223514075159),(193,1652879341253935148),(194,68726725271643),(195,1148538315999994054),(198,6510190600),(202,68727664844845),(204,15053115190026261225559),(205,38085074311363111413989420),(208,27448238103),(210,2535571103425283883350749396402213),(211,126457663250575),(212,102266259734690),(223,8449626707038779580580),(239,4564057206446336809721012212007047),(263,31889461501958),(270,47834259308599),(271,12027736550504988786756),(285,572008833883758630),(288,117661570228358),(289,105014636109975),(306,1153061709319823535),(307,77078171598925146539868320),(310,1135011022027194523),(313,76774980719648480066453646),(315,124258908332187),(316,11879309367),(321,810717210481524790),(324,1139514621251829917),(329,140203706269883),(330,9297996783847522844828),(338,1153051262548844593),(339,77380403053828803833544861),(341,1148522920622260386),(349,1315106069525348360),(352,12684083248),(355,887298196832829572),(356,896305396087570564),(357,950348591616016516),(358,124804368744580),(361,855784546662424726),(365,13691822212),(366,15302434948),(380,38387896255756103330676780),(381,126457663250566),(382,126458200121478),(385,8389353540),(390,1576329145255452749),(392,27448238151),(393,1837526928123871308),(395,923326993851793540),(397,117661570228375),(398,932334193106534532),(400,47832446869511),(401,986377388634980484),(402,119860593524899),(449,262474118076930293647676858374),(457,119861130453138),(458,9408979025199411011652),(471,569517405619501529370367164550),(472,4026867729),(484,3911115115426879209543),(485,7674638261117061832839),(502,1567320846489067599),(511,138553499295900),(512,8523317303),(523,1148555359436914878),(547,3252233),(553,222104301928485),(555,8389435483),(564,222108194734179),(566,15436906723),(568,10773348925400347385894),(570,110016861820448766920720460),(572,55531914371117),(589,131407277514886),(592,6789217068525882196125),(609,8389492795),(610,1807988108998335397897),(615,1819524075560099884),(616,38387305919409498479910956),(617,477431044363575365),(618,67102983902946036691419280),(622,1639370194458083372),(623,1639378441399271468),(624,37480722248671019093557292),(634,139104932921528),(635,1135037413527748780),(639,1648378493358686254),(640,1648386740299874350),(651,1144045712428351662),(662,77077728904088974469177506),(663,69827377856572),(664,56630687809591),(688,828761845627920481),(699,8560329705973257527431),(708,1144052860663316666),(731,32039854985043496178876453),(748,3186694),(749,2751774756),(750,3219462),(751,8301953676907440742550),(752,75866884406893704238850142),(753,1751958533056086060),(754,3317766),(755,3350534),(756,945855437886111891),(758,9408965480865357799581),(759,3186971),(761,3350811),(763,3252517),(765,3350821),(768,3350823),(769,1769972931565568044),(770,1139534412930908317),(771,833265998501306502),(772,216057927614515),(773,1819512527466643500),(774,1842030525603495980),(776,68727664730189),(778,1751958535203831884),(779,1769972933713313868),(780,77380587498732848476364868),(781,140203236532407),(782,4575269945379467411500),(783,9408978988365301678134),(784,846777347407683748),(785,8191322751510926254246),(787,3252551),(788,3285319),(789,55528357437448),(791,1824016129241759820),(792,224307217989731),(793,1783483732595425356),(794,1643872141999194156),(795,3318111),(796,131406002446470),(797,32040076400018327283007504),(799,80273342496875),(801,37480611550193828399530060),(806,756685010740740136),(807,1026900988382969956),(809,1134987379439861884),(810,1143994578694602878),(815,76776124588921681907286084),(816,963850593599782998),(819,819735405523927094),(820,1035908187637710950),(821,1008886589873487968),(823,56631426293839),(827,657604719426961424),(831,1765480330611507246),(832,91816603738182),(836,8781695141208258961583),(841,98965845491844),(847,477431043759636489),(851,70126220951341722831732870),(853,9187523506980571766953),(855,140204444541154),(857,77682671420237203461447816),(858,69219341984068278789578844),(859,1121523865061089449),(861,9445872513899069669533),(863,56630218186820),(865,572011034853392434),(866,89618654216292),(867,572017632124526614),(869,1117012568181407864),(871,7305658333200229924999),(873,140204444541112),(877,8560329705973257527465),(883,91813382119446),(888,76169115861799012679336092),(894,67627347927078),(898,9445804950009323200717),(904,2535563673064669888497507639869484),(908,1148555906038276252),(909,126455917502535),(910,218259367059478),(911,139653278580805),(912,828761849185247365),(913,828762948898201733),(914,1116972980930379896),(915,1148544910586355878),(916,8389402701),(921,68725986926609),(928,56630687752199),(934,56631426015279),(939,13691822217),(944,69825297080375),(946,50583038386185),(948,8191250673024153862279),(952,56631157776466),(953,828761848849604741),(954,855785096552554646),(955,846777897163497605),(956,69827377741886),(957,6308945942),(958,8255144004),(959,108310284828764),(960,69825297276990),(961,69825297096763),(962,9408812373322977894598),(963,68725987065933),(964,923346238124040346),(965,391851654179504150),(966,71939646596753318401589398),(967,1153061708313116883),(968,180241),(969,572017629976780822),(970,123710025072820),(971,51682885484599),(972,8707854093673433104504),(973,130304208502884),(974,60480052568134),(975,1580821749363753036),(976,140204712886460),(977,1148519072331514006),(978,55531511775268),(979,1148519072331612310),(980,1148554809748234424),(981,1153061709319864508),(982,1148519072331636886),(983,572013783833829438),(984,69827176415287),(985,1148557008301686972),(986,1153060608197492924),(987,32039854985043497118449708),(988,1148549309102653602),(989,3911173646277572706348),(990,103366442524819),(991,846777897163530409),(992,9445872513898734067869),(993,1564720),(994,1153060606586618013),(995,8781695141206178586793),(996,1139511873076895901),(997,7010591510958125162646),(998,1153058409375244457),(999,1153060607593250925),(1000,1013428677844189207),(1001,69825498669118),(1002,9445872507302470000848),(1003,69826371108919),(1004,1139534415481462938),(1005,83017289097254),(1006,9445872513899069612189),(1007,1144045712428294318),(1008,101166009729078),(1009,335894),(1010,6174728260),(1011,69827377725500),(1012,69822679760934),(1013,1017933926403367090),(1014,1652879343401680972),(1015,33551602663466231273193518),(1016,4685950429615417294854),(1017,3800470670434181120006),(1018,1153061709319880926),(1019,477431043759636486),(1020,32040334496792327546519558),(1021,1139514621721690274),(1022,141303955308668),(1023,68726255132717),(1024,101167352160420),(1025,572010484829143110),(1026,8523276336),(1027,139102919516317),(1028,101167217918013),(1029,495452588020785190),(1030,1315106623106613288),(1031,105011884277870),(1032,59380406648900),(1033,828762948898144406),(1034,1126024165750956215),(1035,1017933926738911415),(1036,1237033),(1037,75262642858011976906588310),(1038,3221561380),(1039,69827377856604),(1040,92370050818182),(1041,1153058409375596758),(1042,69825498677335),(1043,101167217918125),(1044,77380034150470326601253037),(1045,1153052362061512877),(1046,75264413966151874183225470),(1047,9408974512256620175567),(1048,38085074455495893823635532),(1049,47833453879334),(1050,1153052362061488304),(1051,1148555905367113890),(1052,1153058409375260853),(1053,98414813962278),(1054,5369282601),(1055,1237000),(1056,7674624745369370738828),(1057,6778749010),(1058,14026547292),(1059,3252230),(1060,1139547608681193629),(1061,8191210155471317213334),(1062,1139538264443338916),(1063,30239925518345),(1064,8560320698771720609884),(1065,4698177577),(1066,130300517498972),(1067,8449437548707872874653),(1068,140203236565190),(1069,1017933926738911410),(1070,15302434981),(1071,15302295621),(1072,563017029805252677),(1073,13355221033),(1074,6510329873),(1075,7449591855),(1076,1071984268623085677),(1077,1121523865598214328),(1078,125356539945014),(1079,69827176153135),(1080,136901480063140),(1081,6789217068522593534044),(1082,1450046),(1083,136901815623861),(1084,1783483730447679532),(1085,1783494179029753934),(1086,846777897297813668),(1087,3221561382),(1088,6510313489),(1089,1017928977325973682),(1090,572024229798330447),(1091,1139536064882180192),(1092,851279847053607069),(1093,9371909852130196578344),(1094,68725651308604),(1095,6778568745),(1096,2751643655),(1097,1148538865957093533),(1098,140204712927415),(1099,71333560125763489279221905),(1100,6510313551),(1101,1121499673590669476),(1102,9224227824150620029085),(1103,11275468809),(1104,1121500773102297238),(1105,9335097462319832473764),(1106,5839044663),(1107,140203706245310),(1108,14966071388),(1109,3691053063),(1110,1148557008301703358),(1111,56628540227631),(1112,1148545463832068262),(1113,477427195468939270),(1114,69827377741879),(1115,572025878663061559),(1116,1044961022799618212),(1117,1040454673789214919),(1118,1153061709118554337),(1119,8191327261708562890838),(1120,495452589698629654),(1121,572024229798355023),(1122,8707894634870333677732),(1123,1116994424695840936),(1124,7674638264415596716168),(1125,136904701649080),(1126,1044962122512515238),(1127,8117414164280642871441),(1128,1013430327178879174),(1129,972895730301067411),(1130,1153061709118447806),(1131,896317493198864519),(1132,38387490413869084560539692),(1133,56631157776422),(1134,1031436478075805861),(1135,569516195697485668369336287366),(1136,77380587354615461377253444),(1137,9445746394417134690464),(1138,1040455769877504071),(1139,828762948695810071),(1140,1121523316177961144),(1141,9445872497403912192181),(1142,77380587354615461377097796),(1143,1040432681274720431),(1144,68726725247027),(1145,77380624464302782478155950),(1146,990895284665188509),(1147,1153060609606852796),(1148,56630687973398),(1149,1153061708313157822),(1150,1022420481855627428),(1151,124806919266468),(1152,127008962560166),(1153,8523224525002509566087),(1154,6912925718),(1155,8191210148874247389329),(1156,4026900497),(1157,1135011021691650204),(1158,1031425481885761669),(1159,1076461478293684399),(1160,633902378470018916152197423266),(1161,828762948898250902),(1162,60480052568102),(1163,9408852906269715611798),(1164,828762946816958503),(1165,1017928977191755954),(1166,77075810226509984157679766),(1167,8301827554674377588872),(1168,8117414159882596360325),(1169,56631627399206),(1170,56631627538470),(1171,1139540462862303355),(1172,8781650092566125265041),(1173,1121500773102297223),(1174,1071984270167023814),(1175,69827377872958),(1176,9445881505702812680354),(1177,1130533264211607716),(1178,9445881505701738938530),(1179,138553766936645),(1180,90716488089668),(1181,6936804533558808641604),(1182,968389381894357087),(1183,3911173646276834435111),(1184,1153061709319749822),(1185,91812442480676),(1186,103366643876021),(1187,495452590436704297),(1188,1139540462862303411),(1189,495452590638030889),(1190,1148554809681100897),(1191,118209647976595),(1192,32040334510305875610419244),(1193,1148536114828992693),(1194,8389402718),(1195,6510305348),(1196,8523620443),(1197,1153061709319692478),(1198,391851654649405462),(1199,855785096552554662),(1200,224857040805970),(1201,1153060607593251003),(1202,122604070322238),(1203,1148536666665402566),(1204,463924642386993193),(1205,9445872513899875115196),(1206,62870636594536924620849285),(1207,69822679752751),(1208,6376087620),(1209,6778650665),(1210,1144034165945630846),(1211,69827176439887),(1212,26642669591),(1213,76774722469722402436710526),(1214,8389402704),(1215,16912310332),(1216,8389484636),(1217,7010591510958326538409),(1218,8389361723),(1219,247724370938896392),(1220,1117010915222388856),(1221,69827176046639),(1222,1116996073828974756),(1223,184667377475059719),(1224,1026940575633997924),(1225,139103052849248),(1226,972895731106496695),(1227,4575283472122610548780),(1228,53330877489160),(1229,56631426162767),(1230,7248584796),(1231,8523595835),(1232,90712461066248),(1233,104465954168995),(1234,140204713033950),(1235,7181475876),(1236,140204712902846),(1237,37480722140567033904218156),(1238,572013782222954537),(1239,9298127387684947132540),(1240,30239858483222),(1241,32947139744651717431099436),(1242,1139548159779184797),(1243,68725651152941),(1244,8389435469),(1245,140203236565158),(1246,56631425687559),(1247,13691822245),(1248,572025878461669447),(1249,495452588557656105),(1250,56631426277455),(1251,1148557009912258735),(1252,1135029716073300092),(1253,9445881511203122577584),(1254,59380540940356),(1255,55531578957860),(1256,9445872497403912167588),(1257,8523702366),(1258,1148541614802862225),(1259,1837526928593756238),(1260,77380661366798127675490449),(1261,56631627014151),(1262,141304224186464),(1263,140204712845502),(1264,1548350),(1265,8523849787),(1266,9445881505701806047394),(1267,103366442524835),(1268,108312969494662),(1269,4612140933121606918180),(1270,3691323399),(1271,1130533264413204676),(1272,1157564204669730870),(1273,968378385771675814),(1274,129757876101316),(1275,6778658893),(1276,1783486482179801134),(1277,572024229395554366),(1278,7181475908),(1279,69826370846779),(1280,1153061709319774415),(1281,1148557008100040866),(1282,932341890627543180),(1283,127008023109777),(1284,1837529677708247086),(1285,1153049061915754605),(1286,810739200848347236),(1287,68725651497020),(1288,1819512527466668073),(1289,8389353532),(1290,1044962122311065775),(1291,140204712566957),(1292,981902380337037398),(1293,747666814557536356),(1294,9150593988936689402006),(1295,5369266217),(1296,138001058799780),(1297,1148548762098712766),(1298,9408979010355669147810),(1299,14160724036),(1300,8191327264454120087644),(1301,314468809981099630207420448812),(1302,6174761028),(1303,76473265944715673285705885),(1304,56631627382820),(1305,463901000940683272),(1306,463926292258414633),(1307,633901773232535028718374453410),(1308,633901773822772284584671551608),(1309,1153060608197230779),(1310,13355319364),(1311,136901480063126),(1312,9445872504003465158832),(1313,75264155635147806638129303),(1314,77380587633839737786450082),(1315,136903627563189),(1316,13221019656),(1317,34088820334630),(1318,77380661294716892325626013),(1319,14942434715138039472204),(1320,14610393321811267543116),(1321,999917328869679127),(1322,6510329935),(1323,70126220933327874010955926),(1324,1135007168165814326),(1325,794701),(1326,6375989316),(1327,564557484106178380711456907418),(1328,70126220951332925597876358),(1329,77380587633837538762530870),(1330,69823657410009289765077124),(1331,69827377872990),(1332,103366241058963),(1333,140204444549336),(1334,936844940499099788),(1335,17114833071),(1336,15053002578593220976646),(1337,6510116881),(1338,6510207044),(1339,8389001261),(1340,131398552535078),(1341,130300517253180),(1342,140204712976574),(1343,5436399638),(1344,56631627333679),(1345,68726255534157),(1346,99517749035069),(1347,140203236565031),(1348,131407076188294),(1349,1148554809278390456),(1350,1139548160517742812),(1351,1153060609606852828),(1352,6778568712),(1353,55531847516237),(1354,130298906689604),(1355,139104932790456),(1356,616563962372835026019701407841),(1357,1035946675980648595),(1358,62870636653085369849487496),(1359,1044961022799421613),(1360,140754200355000),(1361,1062977070912282788),(1362,140754200338616),(1363,140204444524728),(1364,824251100920053800),(1365,139104932896952),(1366,1121527164602982497),(1367,1153058409308528824),(1368,4575283472122610548773),(1369,3911133131475260129356),(1370,1319612970976264268),(1371,633902377326298265033976938658),(1372,1035925232349929606),(1373,68725987041367),(1374,8389361709),(1375,100617462030469),(1376,1126026915805282482),(1377,1153061707239112879),(1378,1031427680909017257),(1379,8302034753247350751377),(1380,9445746397716004733073),(1381,9335065933273747423377),(1382,1153061709118496990),(1383,9445881514501254799550),(1384,1153061707440578750),(1385,1153061708313141438),(1386,140754602811582),(1387,972895731106570390),(1388,4161085457),(1389,140754200355032),(1390,69827176546359),(1391,1153058409308528856),(1392,8302034751044568457297),(1393,1148554809748234456),(1394,9445881507353825247377),(1395,999917878962176135),(1396,999917878962151559),(1397,136904768757975),(1398,8560320698774405283972),(1399,9445746397716005191837),(1400,69822679760918),(1401,71335183677961894706487477),(1402,1148557008569802909),(1403,8191322758109539254407),(1404,1130525566757953671),(1405,9445804952206936891567),(1406,1044962122512498852),(1407,69823015346224),(1408,9408852908469007302810),(1409,8302034751047790600349),(1410,999919528296767623),(1411,1121523315305283753),(1412,7563957791726800871560),(1413,1139536614907093149),(1414,1040432680737775752),(1415,9445795942808591663279),(1416,1117020816129425449),(1417,9445881511201579065520),(1418,999919528296767638),(1419,1148518522240155798),(1420,1148533915738488982),(1421,882804491333451876),(1422,1139536614907412668),(1423,140204712960220),(1424,1648386740299874343),(1425,140204444549304),(1426,126457663250599),(1427,8523224525002509721750),(1428,139104932913336),(1429,1139548160517439581),(1430,4612163455519065489479),(1431,77380587633858430155210914),(1432,103366375415977),(1433,125906363785385),(1434,1139510223473770653),(1435,9408654726442077364369),(1436,1837528577726980174),(1437,5839044630),(1438,9335174023513095176360),(1439,584377824689863841435209760933),(1440,6778749015),(1441,88859848212345678522023942),(1442,1040457421293019305),(1443,68725986852924),(1444,77380661434355418943291554),(1445,77078245444448234050519202),(1446,391858251249369095),(1447,6778798116),(1448,136904298913976),(1449,1564732),(1450,999917878962077879),(1451,828762948495523990),(1452,828762948495548566),(1453,140754199945385),(1454,9335097462319832539309),(1455,136351858475049),(1456,56627600588807),(1457,1148557009174143198),(1458,9408852909568585629841),(1459,59928753053766),(1460,136904701649111),(1461,572025879535558743),(1462,15906414724),(1463,77077802650529023699435670),(1464,139104932520105),(1465,9445795942808658747537),(1466,1153060607526084765),(1467,139104932528297),(1468,1153060606586691772),(1469,1153058408301519029),(1470,14832672933),(1471,77380403053828803833544864),(1472,33539064520742),(1473,463901001477644326),(1474,309517049676330112222100930606),(1475,60480052568151),(1476,1148557008368713906),(1477,1153060607593193645),(1478,76473265944723366846775390),(1479,38085074460002242498510924),(1480,76771438557433324471173196),(1481,68727664689229),(1482,981897982156112018),(1483,855785096552431751),(1484,213311967035429),(1485,9408965504507206680751),(1486,1148557009912447198),(1487,9408852905719624155286),(1488,9445746397714998100125),(1489,68727664771117),(1490,1040455223477985427),(1491,69826371084375),(1492,14905446627756328017964),(1493,6510329933),(1494,876645),(1495,459392453443903494),(1496,477413449425846278),(1497,1071983720276615337),(1498,1134986279256858705),(1499,628944875140655635248625090734),(1500,1008926177124515936),(1501,1819512527600934953),(1502,495452587550883862),(1503,999917878961954963),(1504,1153060608667254963),(1505,69824827506767),(1506,8560329705974398263431),(1507,8043708269823003770934),(1508,1648378493358686257),(1509,9335065911280897654838),(1510,477431043759579142),(1511,824256599484260375),(1512,6241697800),(1513,76170370343991457789018236),(1514,1035947774888738918),(1515,1071984270166999175),(1516,1153061708313157854),(1517,463901001410486280),(1518,1071984270166507591),(1519,119860593524916),(1520,125909249401001),(1521,47833453936695),(1522,12349513891),(1523,125907236135081),(1524,76774980796214072717869191),(1525,11207573545),(1526,13355491369),(1528,1564849),(1529,56628540211241),(1531,8389492827),(1532,1153061708313141311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fbe00480130c99 0x1fec5fac2b51585 0x2ff615a81a897f7 0x154c10987b90b81) (w 0xe1c4b086f88f73 0x261455e860a97ff 0x2d0e4de8b429803 0x300416281d1057d)) (q (w 0x179c01483a49807 0x30161c381a1016a 0xc4a603c24f0001 0xe6c2218c050652) (w 0x30262048405070e 0x1d961c387650749 0xd2c1d280b30611 0x30241c38b8f069e))) (q (q (w 0x1c2c08e88c49817 0x284c26b827d1682 0xe6c1678c0b030a 0x2d2462c001070e) (w 0x23143b2c09f0eca 0x23161c3839b05a2 0x1d6c57ec4b315f9 0x2d043a8811d05ca)) (q (w 0x1bac10e839b059e 0xe1c46287150286 0x240078bd2918b 0x1d9446286ee97a7) (w 0x45c2e68ab68ecb 0x1cec2cb827d0456 0xb5c1988be50ea6 0x100c0008b331816)))) (q (q (q (w 0x8441c3839b1812 0x21ca462c765180e 0x84460388c5079a 0x1c9c12648738eca) (w 0x26437c82b3029a 0xd3c1a983a50f3a 0xe6c60482d7171e 0xe1c43987030002)) (q (w 0x194418642d78eca 0xb7c5a28bff061b 0xe940d0830c8ca3 0xb5c60586f70ca2) (w 0x21cc1c387651812 0x11bc42f42d78002 0xc3643983870736 0x2d14328c8f90df1))) (q (q (w 0x1bdc1c382df073e 0x68432d84dc8e4f 0x2e8c1868727074a 0xb5c18783cd030a) (w 0x21cc1c387650002 0x194c444877685af 0x91405580a5028a 0x84415987a71346)) (q (w 0x1d42393c6a3061b 0x1bac3b28b411666 0xb5c380814305ae 0x1d9628587fa85af) (w 0x21ce1c384d30735 0x1794234820b0a99 0xa3c17382e50452 0x11a639d8697023a))))) (q (q (q (q (w 0x4741728afd0d35 0x11a42e387dd0d32 0xe1c10e857d079a 0xb5c30f821d10e6) (w 0xe1c1cd82cf1812 0x17fc47c814088d3 0x8d411b85e5053a 0xa3c114820b169a)) (q (w 0x1d4c352809f023a 0xe1c5a084690e2e 0x11a600082d70286 0x1a9408385c7156d) (w 0x1f2411388270d2e 0x11a41088c071812 0xe92234c2d70806 0x117a050c0a105ce))) (q (q (w 0x171c15345ff81ea 0x100c2ae839d07f2 0x1c0c60486f50d1e 0x2e6a16bc2d708d2) (w 0x13e42df4469856a 0x23162c5828290e7 0x268e05a83210fed 0x10245a6cc0513ad)) (q (w 0x2fec3d04b9b85ae 0xa3c3d04bfb8b8a 0x302610e869097ff 0x302e3338065178d) (w 0x1c24606c0f504cd 0x302410e84030aba 0xe1c1ce8b8f069e 0xb5c1f583c707ba)))) (q (q (q (w 0x15741ce8c0c9813 0x1d14607c3dd0806 0x302616b8c090d46 0x302420186b117f5) (w 0x211a5fdc2d707ba 0xd3c20a86490142 0xb5c1e38387114a 0xafa324cb9b17f6)) (q (w 0x47457e4bfb84fe 0x53424b873c95fb 0xd3c1a98245025e 0xf1c1f58b8f0566) (w 0x1924603821105ae 0x30265cd81430dbe 0x30243a28bff0d2d 0x30265cd82d707ba))) (q (q (w 0x2645c7834f1675 0xb5c1f583c70f4e 0x1efa608c211180e 0x1efe15882ab1112) (w 0x30463248b9b1821 0x1eca186cbff0619 0x1a8c34585c71222 0x30440008c07061a)) (q (w 0x192416b83dd1812 0xf9c1f58b8e861b 0x22941a782d7078e 0xf1c1f289a28c93) (w 0x2446452834f013e 0x2124d1c0f50d1d 0x303c37a408580de 0xc3416b868f1736)))))) (q (q (q (q (q (w 0xb7c5a2871a861b 0x7fc10181a8971f 0x188608e86209737 0x2ffe15782a90351) (w 0x4bc3a9824b10ae 0x2c9c3ae84970f3a 0xd3c1a983a50132 0x301c5c882110daa)) (q (w 0x1bb41e383870e06 0x1a941f383eb0286 0x1924186871705ae 0x19243e4876e8c93) (w 0x1c5c3528c07061a 0x2e461868703061a 0x24441cc865f0e05 0x19243b782d707ba))) (q (q (w 0x1c5216bcb91061a 0xd244eb430d8e4e 0x10fc1d08c050882 0x1dea324c2d7070e) (w 0x3c349465f813e 0x1bd4599873a8e4f 0x2643d687089223 0xc3444a861e9723)) (q (w 0xc363bd8b910002 0x30163bd85cd1721 0x10a411581171269 0x300460181cd04fa) (w 0xe8401685e50002 0x1dec04c87e1070e 0x1dec3248b91180a 0x192416b830d05ae)))) (q (q (q (w 0x1f865c8877a861b 0xe743488429054d 0x15743d682a78b9a 0x1eb63bd809907ba) (w 0x1f8230fc61f0e29 0x192416b830d0f5a 0x1e8c0a6871a861b 0x1bbc3bd80990742)) (q (w 0x416b8387061a 0x134c2ba83ce861b 0x261442385f1016e 0xe1c1d0802d0736) (w 0xf7415340b78ef6 0x1c2430f855d016e 0x119c37c40b7980e 0x15c428186f70a9a))) (q (q (w 0x24c446a85bf17ce 0x2614167820f0b9a 0xe1c1d0802d0736 0xa9e3bd84290d5a) (w 0xa9c1ee8c0d0d1d 0x1bd414184290566 0xe7418680b704b2 0x432482d70aba)) (q (w 0xe6a05bc2d70cbe 0x3c5f7428390f6 0xc360078bc6854f 0x1d721e7cb4d087d) (w 0x301c1088b2705ca 0x50c37680990e06 0xe1c1d0865f0e2e 0x2de05b82d70ef6))))) (q (q (q (q (w 0x121216bc211164d 0xd2418945f1821e 0x11044ac8bab0342 0x52c5cb461f8816) (w 0x1fec5ff87ca8c93 0x1e6c25e85368f5b 0x75c0a047cb8dee 0xa7c3c98239091e)) (q (w 0x5043008a088fc3 0x123c0eb802f169b 0xe1c1d287930472 0x2e5e19586429723) (w 0xd4424781d71699 0x50c14f85b50476 0x1dec1c383a1005a 0x2ac3354b4d816e))) (q (q (w 0xb9439e4bc7814a 0x301c3918bc705ae 0x1c8e05b840b0002 0x2cc44138bc70f59) (w 0x1eb610886bd157e 0x60404c82d70e79 0x6643918601074a 0x301c48887ad0e8a)) (q (w 0x102c0008143070e 0x17f43f04723816e 0x229411c802f0bba 0x1c8c384829f013e) (w 0x1c8e05b840b0286 0xe1c1d283110331 0x174c4764311816e 0x3c60547ad851e)))) (q (q (q (w 0xc2c027867506ee 0xc9c19580bf0176 0xe6c22d80d301ae 0x3d41fc828f0626) (w 0xe1c34885e709a6 0x2dc208840f0806 0x15741ce83c105ce 0x1f861c383a50e2a)) (q (w 0x23b63ad87c90d35 0x1f2434c491185ae 0x6b41624abf8ea2 0x273c0898bef8366) (w 0x17641cd83130bea 0xb9c2698abf0bce 0x10442078143070e 0x405b8c071666))) (q (q (w 0xe1c1d283110fc2 0x179c0cc43118e46 0x18623f0c09d016e 0x2f2a30cc71513e2) (w 0x1c5430c870b023a 0x1a441fc828f179a 0x404e87e10e2a 0x2dc208840f0816)) (q (w 0xc4230cc3110e46 0x98430447238fc2 0x16b42d5854d057e 0x6043ce84670bfa) (w 0x50c1c38abf11da 0xb5c3918c07073e 0x26430c8c071666 0x60605b80010622))))))) (q (q (q (q (q (q (w 0xa7c20881431721 0x604130c09f016e 0xc4619583048303 0xb9c1d28025060d) (w 0xf8c0d08312804b 0xe6c2b986110b57 0x182605b877b070e 0x1c2434887ad0e29)) (q (w 0x27c423146199222 0x2cc07a830b06ca 0x301c38486910e2a 0xe741e080990c32) (w 0xe1c1cd83dd0aba 0x1dec17283cf0c12 0x2dc1c38bc30742 0x83c31886c2879f))) (q (q (w 0xf3c16a84d30342 0xb44cf800105ca 0x6043bd83870742 0xd443044001816e) (w 0x2dc1c383a114ce 0x6045a68000879f 0x6644ee87008003 0x3d41e085e708ba)) (q (w 0x15741ce80250d1e 0x420586f50806 0xe1c05b839b07ba 0x2e3c0d083a4804b) (w 0xe1c168885f0626 0x1bbc2078411004a 0x405b81430dae 0x13e423284ac804b)))) (q (q (q (w 0x2acc2bc8ba70a9a 0xc2c38d832b029a 0x19141f683a105be 0x187c05985e7041e) (w 0x50c36b839b079e 0xb44cf80010dde 0x943bd83870742 0x2e3c42f40b7816e)) (q (w 0x1bbc01283a1016e 0x50c00086d7070e 0x41308b4c8003 0x16c45e482bc8003) (w 0x2de1ba845e804b 0x212c0d441818ba6 0x138c4f7419997fe 0x16d2130ca8f097a))) (q (q (w 0x2b143a5432b91b2 0x164413e839913fa 0x1b9437d84c70b26 0x13342a6820b0286) (w 0xf3e00084cb070e 0x43c08e89a70e95 0x8a4147869c87db 0x153410583cf0ec6)) (q (w 0xfb42658387099a 0x40a186e50df6 0x50e4448b308003 0x1b321e7c2110de1) (w 0xfb608386ad10e2 0x209c4448bff1305 0x1c92269c211044a 0x1942304c0ab014a))))) (q (q (q (q (w 0x2f341834619829a 0x18c6328809d0166 0x12e4322c6a70951 0x232c38d86308d4f) (w 0x1bfc208840f070e 0x41f684d30002 0x53447c86688c63 0x46c04c80ab014a)) (q (w 0x1a844388813079e 0x162c1f686310d1e 0x1a5a1e7c3870002 0xfb41e786f509a6) (w 0x1c021e7c40b0002 0x134c37f863196e2 0x52361c00107da 0x192435088a1014a))) (q (q (w 0x209c1138bff0236 0x1b0c1f6868f0422 0x125a00ac001079e 0x12e409786f90e36) (w 0x154c27c87a9048a 0x172c15985bd0b7e 0xfb426986ff0e06 0x9140a28142879f)) (q (w 0x50e108876d0f7e 0xac448288cb0eb9 0x51448982450132 0x8440a182251112) (w 0x1c6c3ce41438002 0x41e746498df2 0x1b0e25f856c879f 0x1a412280990c31)))) (q (q (q (w 0x1a638182b3070e 0x1a42a985c90b79 0x134c37f87030566 0x1a6201800107da) (w 0x209c35285c9156d 0x100c00082110d42 0xfb400a80690d1e 0x2643bd40158002)) (q (w 0x41f6881300d3 0x1866157824489a7 0x1792269c01509a5 0x182c32886f1813a) (w 0x206c12581ab029a 0x1de414b82a10536 0x541f6838700d2 0x18c400084d30dfe))) (q (q (w 0x1a600084d30dfe 0xe1c3bd861f0741 0x50c4aa874689a7 0x51412282b10ede) (w 0x8443e482251112 0x156c04982ca8287 0x24ac122814d08da 0x1a9438c891d0556)) (q (w 0x1a8443888270236 0x41088b330286 0x1c0c21483ce8287 0xefc260856c879f) (w 0x1bfc1e7839d0c3f 0xfb400a80690286 0x1a40a1868f0002 0x5600083ed002a)))))) (q (q (q (q (q (w 0x33a034c46514f1 0x7fc00c414380c6 0x174435d43cf8982 0x1aee25c85688c63) (w 0x1bfa38cc1191145 0x400a8253049e 0x1c8e47c8758802b 0x1ea60008387096e)) (q (w 0x1dea3d6c04f0d05 0x141c25347bf8816 0x212e1f886ca8fc3 0x118422e8ba106ea) (w 0x1ea449c81889147 0x1b3444481ff05aa 0x152409782250002 0x27c11a82390416))) (q (q (w 0x1ea60008713053e 0x1ea2476c09f0f7d 0x1ea600086a1002a 0xf04488c5cd1145) (w 0x24e61ce80f50852 0x17b24c1c0010eda 0x260a2f6c1a9106e 0xfdc36547a98f52)) (q (w 0x244423184250836 0x244607c85cd0702 0x27c10e8a7f0885 0x42b087429307) (w 0x435047a98f52 0x109c51c47a98f52 0x109c36549a78afe 0x174c4d38b7e93df)))) (q (q (q (w 0x3d43b5828f136a 0x26d62138180934f 0x1d0c35083f9134d 0x269e000876b073a) (w 0x27c61ee87c10d41 0xa3c2f6840317e9 0x285c4f886a1087e 0x27c62be86cd0b8a)) (q (w 0x269c04f87bf0eda 0x269e000876b0e26 0x269a4fec28f0d41 0x1c8a3d4c0150f52) (w 0xa2c0ff818900f2 0x8ac3668889050a 0xe1c350811d097a 0x1c4c04f80010e9e))) (q (q (w 0x1ea63d480150002 0x120a4d3c5d3151d 0x6a251cc4e3097a 0x77407744f189e2) (w 0x29fe19d82da94f3 0x17b2559c4030ee1 0xb9418245ed9112 0x2b165b68482957f)) (q (w 0x17545ad4b31890a 0xa5c46a4b338f52 0xe74599861e969b 0x173c2b7461f8f52) (w 0x1a6a2b7c3bf0982 0x1de23d4c8e1051e 0x45c0d448e18542 0x2cce112822b0426))))) (q (q (q (q (w 0xa7c11c4b5b9112 0xfdc0094b6d813e 0x232c37c4b8f87e2 0x54377809f120a) (w 0x2e4630f80010dfe 0x210a5d3c61f0dea 0xe1c37b8ba707ce 0x21aa5d3c61f0e02)) (q (w 0xe745d384bf1722 0x2ddc30f80010dfe 0x187e30f80010dfe 0xb545a08ae1157d) (w 0x1a8407a839d0782 0x404f877b0806 0x95400080150e26 0xfc3b44abf8c3e))) (q (q (w 0x1b2c25580bf0482 0x3d41ba852306f6 0x116c1ee88428a47 0x228c5b6812f0a46) (w 0xe741e086a101ea 0x27c3bd8403070e 0x2afc3ac84b70002 0x95400080150e26)) (q (w 0x9543a1874f0c3e 0x1d0a291c0010c3e 0x4350876d1272 0x148e30f852304aa) (w 0x148c3b4c3e71681 0x430f82550e9e 0x2afe1ee87a09273 0x1db449c89f10ed5)))) (q (q (q (w 0x1c4c04f85230f7e 0x54000861f04aa 0x12243ab818a8a47 0x116c294853306f6) (w 0x14ce1e084bd16fe 0x244449cc7910d05 0x2db2488c39d0782 0x99c299876d025e)) (q (w 0x29a43924267873a 0x22c00b8055019a 0x24e41038071011a 0xfc41fb86cb013e) (w 0x3d44518267089e 0xe741e086a1023a 0x95400087430806 0x99e00082550e26))) (q (q (w 0x99c45a89110ed9 0x1d0c38986a1013e 0x2f32133c00104aa 0x10fc204839b0142) (w 0xf9c55d844f870e 0x412a871304ce 0x430286a084cf 0x43a1876b023a)) (q (w 0x1db455f876a8a67 0x228e000809f0f7e 0x113e21f8405089d 0x1dac29989fd1146) (w 0x14542e045338002 0x148c13385329147 0x187c00a82550e26 0xb8418342678002)))))))) (q (q (q (q (q (q (q (w 0xe1c05085e70626 0xc4c52e87968143 0xfac05080490bce 0x54377839907c6) (w 0x3d4230452384ce 0x1bdc2918b408a67 0x3e4565452384ce 0x244605a804f0ce6)) (q (w 0x54377809f0806 0x1a3c1ee86f50e02 0x54377865f04ce 0x1bdc5a082670a46) (w 0x140c324452384ce 0x172c21485bf09f2 0x148c14b829f0e06 0x1bfc00a86ef0dee))) (q (q (w 0x148e13386f50002 0x179c18982e10439 0xe1c1cc80a10092 0x19ca050c3e307d6) (w 0x27c48846498f22 0xf7437a84030d1e 0x5437780a10e02 0x1bbc04f877b04ce)) (q (w 0x179a050c267002a 0x12140b986a70046 0x5e418986f908d6 0x12fc3f282cf05a2) (w 0x104405086ff0a46 0x1bbc04f877b081e 0x430f8267002a 0xe0432446a7873a)))) (q (q (q (w 0x172c22f8649813e 0x11ac328477b8e06 0x14245c787269223 0x12140be811f0a7a) (w 0x19243bd83f107ee 0x10a42e5839b059e 0x1c0c25f838701ea 0x27c1c3868f1222)) (q (w 0x187c35380010dfe 0x99c37a80150dde 0x2bba050c0a10a46 0x13042b3417d87f2) (w 0x1c0c1f387010b86 0x1bbc04f80a10f7e 0x413386ff002a 0x28421c83bf089e))) (q (q (w 0x99c00a86ef073a 0x2864f28934802b 0x28f2133c4bf0f99 0xfdc425444f86ca) (w 0xfc45c78b948a47 0x192602786728c3f 0x16040d480790fc1 0xfd45ef46a78a9e)) (q (w 0x104445a472787de 0x212e27c84aa8ef7 0x125240dcbff1035 0xf8c3db439f873e) (w 0x18d426e491187d6 0x24e6157824c8c6b 0x2bba4f2c37b08c5 0xefc2b549f18852))))) (q (q (q (q (w 0x1c3436987168ad7 0xbb417587f693fb 0xbb616f884a85d7 0x2ea2425c54f0e31) (w 0xf042314a3d8532 0x1f840d4446386f6 0x2ffc1268557042e 0x2b2e1b8830894d3)) (q (w 0x2b861f783f50619 0x117a577c00305b5 0x1c2a5b6c35906aa 0xd7c4a04b8f8976) (w 0x1bd24a0c57d0b76 0x200e17283871006 0x23e25c8cb410ded 0x1be43778b95813e))) (q (q (w 0x2ea6282853c974f 0x6a25e1c5050a69 0xf44365407380e6 0x300601e84a89797) (w 0x6a403c8511094d 0x300e274853e8a23 0x141c28283250351 0x153c2bf85810256)) (q (w 0x6a2602c4e909d6 0x28542d38c0789d6 0x168a604c54f0b02 0x30161ee85a7180a) (w 0x302e27581bd0a6d 0x902464c2011191 0x26d42558a690156 0x303614480f502a6)))) (q (q (q (w 0xa24148850b1691 0x30462868534981f 0xaac2848bcb0b79 0x168c27584e91692) (w 0x17142be86cd0f56 0x304e28c8b489797 0x4a424181bb0a7d 0xbb609782ec982b)) (q (w 0xe4a609c4eb1825 0x44085855b07aa 0x173c28c8c13173a 0x1c0c1ee87990afa) (w 0x11b437c88031722 0x162c1ce8823096a 0x2ff2236c4390b9e 0x30144214519855a))) (q (q (w 0x1c0c40186f9096a 0x10e42e78387072a 0x14da1cac85f0dee 0x9ac0d481dd152a) (w 0x140c53e84651816 0x1e662e784b50d5e 0x1c0a401c387174d 0xe54401879911da)) (q (w 0x1ab437b885f0dde 0xfe43d9439588da 0x1e6650a81a888db 0x30323d9c54f0b02) (w 0x200e14482910a0e 0x1a3c1fc8c090c61 0x18c635685cf096a 0x119c1ee87cf08ed)))))) (q (q (q (q (q (w 0x173c31886f91722 0x1c9a318c6f710be 0x1f3e2ce84491786 0x159c3e788030d1d) (w 0x1ab42e7839d096a 0x10442f38b388f9f 0x119c3b88477013a 0x1f3c37c86511722)) (q (w 0xe1c11688c50c62 0x18c637b86f510be 0x18c45d382571195 0xe561c383950dea) (w 0x12042418b79137d 0x138c2e788f70a9e 0xfe434746318976 0x12ec1ce88230ca3))) (q (q (w 0x3ba3e7cb3d0b9e 0x1f3c1ca480397fe 0x12bc55143958dfe 0x13c62c084f08f9f) (w 0x169a462c62f099d 0x13c614485a309e2 0x26fe025813902d9 0xe4a278c3f909e1)) (q (w 0x9ec1ebc09507ae 0x5b213dc217102a 0x93c16b404b8096 0x20562e38a0085af) (w 0x2752500c5d31481 0x10d450149d581ee 0x26ae0d889aa9407 0x2d6a520c58b1635)))) (q (q (q (w 0x279c5994aa397ca 0x2cce2e28c0e9637 0x2e0a59ccbe51025 0x154c2f04b5b8276) (w 0xbe64e982f88bc3 0x2b6a3dcc10b0f71 0x9445554b83877e 0xab61568a44974f)) (q (w 0x15aa522c36d132d 0x48c5ff456b84a2 0x2a5e1288a969787 0x301a5fec6fb0029) (w 0xa242d185a70b02 0x301e16d8488980b 0x2b8640a8ae1163d 0x932604c7670029))) (q (q (w 0x10744f74c0b8aa6 0x30362a785a493df 0x241e5ff89070331 0x2de429a85070ff5) (w 0x120409382db06f6 0x174c257846b0f9e 0x1d945a44b7989c6 0x285c2e286cd1796)) (q (w 0x9941568a7c8ecb 0x1eaa132c5c50afa 0x23b418642ad92d6 0x275c412496b92ea) (w 0x27c0d087170e1e 0x1c3c20584d28343 0x23b43524b498e2e 0x14340d44bcb8d22))))) (q (q (q (q (w 0x13602680b4981f 0x6843df88f90eb9 0x2dd44b5834715b6 0x2f2c1c385cf1092) (w 0x6861ce83bf152e 0x173c56d88f90e79 0x684384809f070e 0xe741ca83bf152e)) (q (w 0x25ae1ee8b408343 0x7c40fa87830c39 0x134a3c1c2c3057e 0x1d0c3b6840b0ebe) (w 0x298c5a041a18342 0xefc5358b7b171e 0x298e2e1857d073a 0x142428583251269))) (q (q (w 0xc9254bc5c30fea 0x29bc54b85ed086e 0x21242e18b75142e 0x27c47c869a94df) (w 0x298c1df8adb14de 0xe542e18387073a 0xa1c4a24a638342 0x1eac0e2822a928b)) (q (w 0xad45f287fb0352 0x96c36589451282 0x17143b287c516ea 0x6841ca86a1051e) (w 0xad445141a194c6 0xb543d44765886e 0x6a447788f90e92 0x204c4a288270132)))) (q (q (q (w 0xe1c128821107da 0xfb61ca81a10ba2 0xfe4147812d13a1 0x1a423d4c5d1025b) (w 0x6841ca87a907da 0x204e04f80b487db 0x1ea434688a380a6 0xfb61ca81a107da)) (q (w 0x1ea65858ba70d21 0x27c47c8b790d35 0x1ea4585868b070e 0xfb61f683950342) (w 0x684096c5d30259 0xe561f686a1072a 0x3ba3d4ca7904e5 0x2ffc4f780770c12))) (q (q (w 0x894365825b01ea 0x169c2a9812709de 0xa3c3e08b7513a2 0xfe427886ff033a) (w 0xfb436681a10d42 0x1de0d085d3072a 0x1da0d0c5cf15b5 0xe742b7439597fa)) (q (w 0xfb603b839504aa 0x13243aa8b870e95 0x174413386bb002a 0x1dc1ca825507da) (w 0x1d7c00a8076872b 0xb6a1cac39500ef 0x41ca43ed866a 0x13c62ab8246872b))))))) (q (q (q (q (q (q (w 0x15be2358b3f0f9d 0x14465cd88290a21 0x6a235dc3871305 0x129a366c7fb12c6) (w 0x42408686d50a06 0x20a62a785a28f83 0x251608581090491 0x3ba4b1c05b01ad)) (q (w 0x1aaa4c1c42700e2 0x7740d446ab8972 0x12b42ab824494c7 0x1e0416f84f9052e) (w 0x29be1d183a70d8e 0x1e4c27c8bdd17c5 0x1b9e04f86e7013e 0x1b1c38e835113f1))) (q (q (w 0x26448c471d874e 0x27604e88909233 0x1b1c1d181d90f01 0x30400943a38e3a) (w 0x7c00d80868d8f 0x16d447283a08e3b 0x183450447818f02 0x15be257856e9123)) (q (w 0x14245ce48e589c6 0x28262a788f693f3 0x2b3253cc35f0a75 0xb944194a978836) (w 0x153c5794833826e 0x2a3c55587b5167a 0xb2a555c4bb09c6 0x2e2c3664325864a)))) (q (q (q (w 0x2bce1b2883c8d9b 0xb0a59fc1d70f6d 0x28d42804b7983e2 0x2de2280c65d1296) (w 0xb944294b798542 0x2e3e10081a89717 0x1d9a4f3c9e70d59 0x76427f4b9d93a6)) (q (w 0x2d0c1d34ba78b5e 0x2f2e3b882e50a8e 0x1d525eec36d0625 0x1d52609c76714fa) (w 0x19fa60bc4c9170e 0x2e1c492861703ae 0xa94162467f982e 0x23dc1ee827d0886))) (q (q (w 0x15f458f85c5054b 0x12b2492c4bd09c6 0xa9458f4b878a9e 0x1202152c57d09c6) (w 0x93219cc339066a 0x13c62ab84f102e6 0x1a6a60bc27d0801 0x3dc22f4c1981ea)) (q (w 0x1fce17287f29837 0x10542eec5dd0c8d 0x23041d3838b06a6 0xb9404f8741043a) (w 0x11e623c861c882b 0x257a323c29f0dcd 0x183a373c14d049e 0xe82307c1fb0bc6))))) (q (q (q (q (w 0xa7c36c47418716 0x2a1c0b548c18dda 0x263408780530062 0x9f437d86e70dca) (w 0x1d543b38c1312fe 0x8f442b495f8aba 0x1a745d6874b1436 0x17342df82ab0df6)) (q (w 0x10843aa86c90a06 0x3e422f4a1b8ece 0x1cfc159895e950f 0x1c3c39887671436) (w 0x18fc486803092bf 0x24ac37380a90dca 0x1b2441382ab123a 0x944545873f0422))) (q (q (w 0x1d9c38786fb0e62 0x24761de8ae28dcf 0x1d54373895f0ebd 0x257e057870e8dcf) (w 0x165250dc12f1229 0x4c31f4ae387ce 0x5da609c00f0012 0x2afa60ec76307ce)) (q (w 0x23dc3a54abf84fa 0x110c17f85c5139a 0x12442be84c7157e 0x307413e84cb0992) (w 0x1d2a55fc6e70ece 0xf7417f8a8f139a 0x26a4201843f0882 0x2afc15f82970b8a)))) (q (q (q (w 0x132c26484c70922 0x1b9c3b38c1d0afa 0x4bc58c8b9e957f 0x1324248849305be) (w 0x257c39f870f0996 0x1b9c3b38731157e 0x132c26484928dcf 0x2afe07a869c92bf)) (q (w 0x10e455f89930301 0x24b6282892c9327 0x1b9455fcbeb0499 0x1bec3108211015e) (w 0x9f45d6874b0572 0xa5c26384cd0b26 0x2c6626484cd0b62 0x1cc437389930ec6))) (q (q (w 0x14c4d049938e1e 0x53424e86e5090a 0x93409784990eaa 0xee41da82df0ab2) (w 0x5b224cc4cb0992 0x1b9409780530572 0xa5c10882d3049a 0x1c3c58c873085a7)) (q (w 0xeea24ec7630dce 0xfd460949a185f6 0x174c3664b1987de 0x16c414b824d02a6) (w 0x84426484cd0d92 0x4bc407824c97d7 0x13345f5875512be 0x2c6405782110992)))))) (q (q (q (q (q (w 0x1c3c39886e70df6 0x1cc42118993093a 0x2a4058863e893b 0xa5c0578246901f) (w 0x264e26484cd0b62 0xb7c0298a490931 0xed41dc86e50aaa 0x264c2018297049e)) (q (w 0x13341e18b9d0b62 0x126610885a90992 0x244c3fd8bc31135 0x1b2424c82511142) (w 0x1c844074499815e 0x1d52364c24f0422 0x1b2459382491436 0x1d2c01886e5049e))) (q (q (w 0x1cfc10884c90932 0xb4c4bf44998e62 0x12643b180af125e 0xee2169c7310992) (w 0xb4c37d44998786 0xb4e38786e7093a 0x4d224ec40316a9 0x17543a241318262)) (q (w 0xcc619884dc826b 0x266c1a585470741 0xeb446b82408d93 0x129c25482490a0a) (w 0x1c8609d89148dcf 0x129c252804102b1 0x36458a8694901f 0xfbc22e80f5072a)))) (q (q (q (w 0x226c3ec86949137 0xfbc22e80f5072a 0x2d452983088fb3 0x91c0a2825c9137) (w 0xada4c9c2af049a 0x10412642b783d2 0x29261ca86f29437 0x273258cc3950d71)) (q (w 0xd6c29d4b5585aa 0x120c0e18128973b 0x2fae1ca8a189787 0x1f62609c5550765) (w 0xeb417e47d98832 0x143c17884a485fb 0x29de0fa8a76983b 0x1e5c20487330625))) (q (q (w 0xa0413f81f30c1a 0x307e55d82bf0586 0x308655e898510f1 0x1292456c4211159) (w 0x26ea611c46b0962 0xed2612c8590082 0x25962a8857112ca 0x5a2353c4b70d4d)) (q (w 0xf841894c278366 0x9c01484949853 0x2e12615c9db016a 0xb0a5c2c88d130a) (w 0x9c5d849b19362 0x8d411c80b5041a 0x15641d949b19362 0xb2416583b2985b))))) (q (q (q (q (w 0x30c62ea8ada985f 0x1212619c3950e0d 0x130435b4c358962 0x2d404c8b38986f) (w 0xc5419a8bb69873 0x30ee01886dc976f 0x30f642f8a1f0dad 0x30fe084810d0951)) (q (w 0x3106218842b17bd 0x2c0a621c4e30f9d 0x34322437d86fa 0xc42322c10d0212) (w 0x1e7c2094311865e 0x2c0e2108b628f3f 0x1afa5b1c29f0f25 0x13bc24346bf9336))) (q (q (w 0x15f42e288f689df 0x31161fd87a09337 0x2dba623c34f0f6d 0xd86077835d06c2) (w 0x2dbe09e82e9092d 0x16fc2a885091341 0xd5417d49a18b7a 0x43408388b89893)) (q (w 0x313611486ac9897 0x1ab24ffc2a313fd 0x41c085868b166a 0x2cd65f286ac8d17) (w 0x41c085827d1899 0x31360578b1697cb 0x241a5b6cb6d0481 0xef41d94c4f815e)))) (q (q (q (w 0x2e261088b8898a3 0x259e16582c912cd 0x33a629c42118a1 0x10a455b4c5580be) (w 0x6fe0dd81be956f 0x129220cc41915cd 0x153c2c185850a22 0x17345668503096e)) (q (w 0x2b9e2aa812a8a23 0x2a06233874d1501 0xe5462bc3e70edd 0x154c2cc822498b3) (w 0x316e54087b68b33 0x24b23f9c0490fe5 0x20cc3ae4c5d85e2 0x6ec0e288f298bf))) (q (q (w 0x139424048f3833a 0x2b432a4c618976 0xd7c1dc4c63814e 0x14c519435f86b6) (w 0x12401580b49467 0x319e029889a98cb 0x29824bdc0a912f5 0x6c41624c019802)) (q (w 0x1244554c698372 0x31ae0ea819a9157 0x346068826d01ad 0x9b61ba85d508b1) (w 0x308a61ac46b1869 0x272a416c46b105a 0x11d42c849cb8b9a 0x31b601189a088eb))))))))) (q (q (q (q (q (q (q (q (w 0x2922637c2570ad1 0x2f7a4e3c701138e 0xfec1f98c4113f2 0x1ab44e38b2f0d1e) (w 0x1c0452485c30afa 0x27e61f98bde938f 0x170c52489c712b5 0xe5438045c38e02)) (q (w 0x20d41bc8bde938f 0xdfc5364c418a7a 0x3cc2868bdf00c2 0x10cc03882728a1b) (w 0x3cc620850d0a2e 0x179c4eb4c71840e 0x110405a840d0136 0x217a639c371009e))) (q (q (w 0x2202130c2cf04c2 0x201c638867318e6 0x170c381848b0df6 0x173c5b886ef0982) (w 0x31c64e386f30e02 0x19ca286c50d1881 0x7fc2868c7398e6 0x130435683dd180a)) (q (w 0x2dc437785cf100e 0x1c0c4e386f30e02 0x31d644086fb0b86 0x31042868a050a2d) (w 0x19cc10380f300b6 0x29c056869318ea 0x1304245880718e2 0x271c37987010b9e)))) (q (q (q (w 0xdfc601450d8b86 0x1436286868e9807 0x30ba593c0af164d 0x30be53280ad014e) (w 0x81c5038c0317bd 0x26c5d78b80940f 0x2d40fb81f30c3a 0x19cc02782c3057e)) (q (w 0x1c0437d8807140e 0xa7c34786f902be 0x12e42e78b710dde 0x1c0c380850d0df2) (w 0x7ce4e386f30b86 0x4ac26b846508ed 0x27e20fbc4b50a6a 0x141c286cc0507f6))) (q (q (w 0xc2a4e3c6ad0a0a 0x173c0fb8a0786ca 0x1b5c02986f710be 0x1a3c2e789c703e6) (w 0x173c4e38aad0e02 0x95a0fbc7010d1e 0x11bc3cd49c7815e 0x8045878bde975f)) (q (w 0xec41fd867307e6 0x2cf425d827d0512 0x7cc36b86ad0c62 0x173c5d787010d1e) (w 0x25643fb42018e02 0x214c1b3836d05d2 0x1b5c37d885f187a 0x1be40f985c30e06))))) (q (q (q (q (w 0x2f7a0f9c20103ee 0x1f64471872713ca 0xdd41bd8bde83ef 0xef44d181f68403) (w 0x1bd438085d11492 0x6bc15f41f383e6 0x2e8430f845c83ef 0x170e21180f511c6)) (q (w 0x1a3a30fc4c115d5 0xba418345c38b86 0x279626b88108fb3 0x9da47dc8fb0255) (w 0x102c45f43d787ae 0xdfc5ef48bf8806 0x129c0208b6c961f 0x2cf6258846b1846))) (q (q (w 0x129425380410c0d 0x156c1ec85888c0f 0x2f4067458984ee 0x2ebe27289f496db) (w 0x61e0c38b0505f5 0xeea582c0a70d25 0xf744224c03815e 0x21646128240908b)) (q (w 0x1e163c78784980b 0x80437a83f10d1d 0xd543c24c418dea 0x2114620435786ae) (w 0x169428d85a28f0b 0x10b42198bde8b47 0x1436356850c908b 0x310628484311349)))) (q (q (q (w 0x3172195c99f0655 0xa843064c5d895e 0xd442da85af0af6 0x10341b3865b060a) (w 0x162c37d899709be 0x2e9e5d385b289bf 0xd9c2d783510609 0x2cbc4d44c71881a)) (q (w 0x15f44d2850b0d5a 0x14343474c758b8a 0x14362e289a50a16 0x137c347832713f1) (w 0x20443d28957036e 0x1bd442f850d0e06 0x143637b83dd0e4e 0x1e940db8a9309bd))) (q (q (w 0xb405a47279022 0x1fdc0248307134b 0x137c23b854118e2 0x217c37b89570df6) (w 0x10ec2d749f987ca 0x197402484ff0616 0x150463886170fee 0x255c37d8b5508ee)) (q (w 0x13fe1f2885f0dee 0x1c9c4fc819318d2 0x217c63a870312ae 0x313a286c50d0dee) (w 0xd9c21e472781e6 0x11fa63ac40d189f 0x39a5f7cc6917de 0x15434980bb0122)))))) (q (q (q (q (q (w 0x39e03788c9002e 0x1a4a4b6c05712d9 0x6a410d896d0796 0x2f12073c6ad01ce) (w 0x11721e5c46b0966 0xe6a63bc4610f0a 0x2a41244c799166 0x22043394c7b8432)) (q (w 0x31fe25e853898fb 0x11fa582c0ad1609 0x83459f4c818366 0x3f449782350472) (w 0x281207ec8b5080e 0x6bc1614b3f80be 0x320e14f89b10802 0x1202642c06d0115))) (q (q (w 0x26c2278c48909e2 0x1ffc62d4c87835e 0x2cbc0f487f48fff 0x25b23fac57d0b7a) (w 0x2bda4b6c20701e6 0xa7c56c4af7815a 0x11ac2598718965f 0x7c19f82da8967)) (q (w 0xcfe1a486c8803f 0x6f613581bd14c5 0x19fa364c11b10e1 0x1a044f9467f8916) (w 0xed41dc855905be 0xe443f54681815e 0x89411f85e88e33 0x7a412647eb8422)))) (q (q (q (w 0x12a20f4c1530d12 0xe3c005846b0c72 0x9ac11e82248c73 0x884598423d8422) (w 0x14235827b0eea 0x24e049838f0aa2 0x24c11e8639094d 0x2a4120409388d6)) (q (w 0x12a4253824d06b6 0x24c2ad82750016 0x9bc3f5846b0422 0x11ac049855b04ee) (w 0x71c114400b8422 0x7a2049c1230906 0x2c04981a9014a 0x2e108846b0022))) (q (q (w 0x8a40d483931235 0x120c12084e7063e 0x12020e3c003024e 0x138c3d985a314fe) (w 0x129c01f81e90ff6 0x2d7410881570952 0xe54330423d88d6 0x310a11ec00b047a)) (q (w 0x102c4aa426b820e 0x168e000874304f7 0x103414087290f6d 0xa6c1508595080e) (w 0x1cac49783e712aa 0x168e2b985a30e62 0x1ce431cc0010ed9 0x9ac36845a38b46))))) (q (q (q (q (w 0x144c12084a884d7 0x8a43fd81530d12 0x11ac11e8003024e 0x1d8c26940038422) (w 0x1dbc39b87450816 0xe2d1826b0006 0x4240ab81c70591 0x11ac25384a50d12)) (q (w 0x140c0e3c00b0422 0x8442358092847b 0x146c28e84588127 0xf4c18c82db0902) (w 0x9d42ad839307aa 0x94412683c10006 0x55c25488d7007e 0x13e4005821108d6))) (q (q (w 0x43924157838e 0xb1c240851b1072 0x2c23581570cc2 0x24c11e81a9038e) (w 0xf541e9845882af 0x146c28e855b0012 0xc1e0826f0a0a 0x120c12882d90452)) (q (w 0x55c093890d090a 0x84423581a9047a 0xe04981c709f2 0x144c0f4831b0951) (w 0x844235800302a6 0x2f3c59d4003838e 0x30fc13582df125e 0xc08486c50d72)))) (q (q (q (w 0x122c23781c709f2 0x176c32640038422 0x15da0abc10f024e 0x141400441c785ee) (w 0x12120f4c2c705b2 0x6a442d81e902ae 0x30fc09781530126 0x8442548b45094a)) (q (w 0x11ac00181c70016 0x2442d879882a7 0xb24093848505b2 0x71c00582110126) (w 0xc0a982f108d6 0x41c6258aec8007 0xe2358003000e 0x49c00482d909dd))) (q (q (w 0x24e05889028017 0xa0a9c3950db9 0x196c1984003895e 0x1bfc00086f282af) (w 0x8f61ca873483d3 0x9ae12688c70495 0x165c0e8832d0f6d 0x2af44c282c5057e)) (q (w 0x27d45be8c4283a3 0xccc3f6426f89c6 0x15cc3f38593004a 0xd4c2b98595078e) (w 0x20b2012c92f0ef2 0x2f9415f43198962 0x248c590879c8637 0xf4e1c08a868727))))))) (q (q (q (q (q (q (w 0xe6435686b50451 0xb3c08681070216 0xf5607c8b64821b 0xa5c18d44d38842) (w 0x2b340ee88368637 0x1c4422044ef9396 0x17e2289cbab087e 0x165e02485778bca)) (q (w 0x60e5e4896f0305 0xa0415e81b10b25 0x207c1968b66857b 0x76453345a38622) (w 0x1ad605e80ec8bb7 0x260a17ec03f05f9 0x12bc49646c581ee 0x10661c684188e23))) (q (q (w 0xd821abc43106ad 0x13244484361886e 0x1e6607989068863 0x1e9219ec33d176d) (w 0x30fc51b47a585aa 0x1fae02987f28f67 0x7423f6c9811841 0x70406b41d19302)) (q (w 0x216200ec01d01a2 0x4c00780090592 0x76c40740d192ea 0x2a5a0e0c539094e) (w 0x17fa3f9c5cd0b06 0x24c22ffc3f1083a 0xa04484482d8556 0x231e18d82aa9123)))) (q (q (q (w 0x129a288c4290a21 0x240e2a7883703b6 0x2b12483c37506c5 0x24262358afd023a) (w 0x1652485c19d1215 0x1cb248dc575078e 0x26c2f3492d872a 0xc4c2238975816a)) (q (w 0x25d24c1c40d14a2 0xf7c34fc3130d3e 0x1242f34a3787ca 0x13b41a24a6392ea) (w 0xbd43884a7f80ce 0xbd62358c61001e 0x49c08e83ed0381 0x12bc4fa87cf08d6))) (q (q (w 0x2a1e25d8aea8e23 0x7741028a3b0351 0x174c1c0853b037a 0x2b1612a8b06952f) (w 0x2f52576c3950e5d 0x2c861fc837b0302 0x117c5908b750df1 0x3d421183f90ba6)) (q (w 0xd3c4e04b2195da 0xd341a58a669383 0x85c5f081a89663 0x76424b4b3b8aae) (w 0x43b541d983aa 0x2d761fb8bd2968b 0x2c541c680d91601 0x108422c835717a6))))) (q (q (q (q (w 0x16f2580c5cb077a 0xee4629855101be 0x2d9621085cb077a 0x148422c83f70d45) (w 0x10842dc83bd123a 0x37c2df45218b96 0x2be448e89170936 0xef45b285210aa2)) (q (w 0x14ca24dc4210b96 0xef41f88bd306ae 0xd5e35184210b96 0xef41ab8b0108b9) (w 0x11821abc4210b96 0x126c22ec45d066e 0xef42e5842106ae 0x22cc22387d886af))) (q (q (w 0x126e1c486bf0c66 0x1baa290c7630029 0x5439b45338c3e 0x14ce3b186eb0a66) (w 0x18ac098461f9146 0x245e11a8239041a 0xb7c21187db0771 0x1d6c3a881371246)) (q (w 0xef42998adb150e 0x1cdc1ab876f053e 0xd5e21c81350c3e 0x1d6a299c12704ad) (w 0x2ce404c890511de 0x1b4411286a31112 0x7cc10882510e6e 0x187e1ab8715077a)))) (q (q (q (w 0x20ac253823f0f31 0x109c2ea88cb0a0a 0x4d45bd491d86ee 0xd5c38a843903e6) (w 0x235c1d741358c3e 0x119c2bb880c86af 0x2fc1f883da875f 0x187e0a686e687b7)) (q (w 0x2222373c1351689 0x1ff246bc22511de 0x2d14373874511da 0x1d6c373839d1706) (w 0x20cc37548ef968a 0xe742b548ef91de 0x23bc38a81f30dce 0x1dc43ad456b968a))) (q (q (w 0x102c5a28387096a 0xe7443586e70e8a 0x23bc38a81f304a2 0x1b9c5a2856b0ffa) (w 0x172428188fa8ad7 0x160c21785bc8dcf 0x21ae128856c8ee3 0x3002290c5210ad5)) (q (w 0xe3421683bb1806 0x236c48c83a68ad7 0x1ebe172840b0f5e 0x236e4ce8a450885) (w 0x17a4061894f0529 0x922061c215071e 0x26ec3ad42158422 0x2f2214ac12f026e)))))) (q (q (q (q (q (w 0x27ec0a086010cca 0x18741318b8100f6 0x9fc4fd81828283 0x6bc14f8573125e) (w 0x320c04d81af0282 0x100414f880512de 0xf8c1f5863a8283 0x2d401685e68803)) (q (w 0x115c4b983490626 0x14c16a88531372 0x1a52477c7310bd3 0x57c4778737025a) (w 0x11bc37980310e56 0x23ee2f38a7091df 0x14c421811502cd 0x182c50882c303aa))) (q (q (w 0x2af404e85e50bf2 0x14844c283870df6 0x13da0b3c6f31492 0x23820e4c1c90686) (w 0x5c433243438816 0x80441584ee82e3 0x1ab428187f30b7e 0xf9c0b344ef8b9a)) (q (w 0x136c49f892282cf 0x11bc37d885f08ee 0xef42e144f788ce 0x13641f585908b87) (w 0x2466170885291c3 0x2e4249fc6fb0bd1 0xe04557845f07ba 0x1bd433980f70baa)))) (q (q (q (w 0x22d4205804d0806 0x20cc37c86d30e06 0x95c377809f03e6 0x8145c74a4582be) (w 0x2c064f181f294e3 0x1a3c2ff891d17bd 0x175423586ad09ca 0xe0460a8381096a)) (q (w 0x11ac25a8bfd0baa 0x8245d48bde923b 0x17fc60a84e709ca 0x2f0c06b420988d6) (w 0x1e1459e851d0ade 0x247434780f50412 0x24fc37b846b142a 0x17541ce81f3096a))) (q (q (w 0x2bca104cbfd0dae 0x6d4035451d8e36 0x5bc0b681150266 0x179442385f90bd6) (w 0x2d041a389bf00a6 0x17fc22f8bdf07ba 0x2e82035c79501ea 0x175407a806b1566)) (q (w 0x7e428e83870df2 0x1ae5fe86d70d1e 0x2e845ef8205167d 0x3dc35685ff0f32) (w 0x145c38286f68267 0x1845808a6d09ee 0x10a43ca84270e06 0x3dc28e85d503e6))))) (q (q (q (q (w 0x1c6c37c806b0ce6 0x6d65fe86d70d1e 0x21c28f88210911 0x16c00b871d120e) (w 0x2d0434980710dee 0xbf405580a517be 0x117c0998ba107ba 0x1a3c2ff81b518ee)) (q (w 0x1474035867301ee 0x8245fe86d70baa 0x1b5c42f8b8a80d7 0x12ec10486f917fa) (w 0x2ff436b8a4500d6 0x1bcc2ea85c280d7 0x25b4339406b80d6 0x1a3c221836506e2))) (q (q (w 0x1ac37a81f307ce 0x6d61f388a88267 0x1bd40f98b05162a 0x2b5a099c13300d6) (w 0x155406b80d501b2 0x21542448483003e 0x4cc2c58bdf07fa 0x1f9c13e868f023e)) (q (w 0x7cc1f384c10ae6 0x122206ac06b0dea 0x47c06a84e505b2 0x236439040d58982) (w 0x261420682810f6e 0x1bec3e9843f0fce 0x1bd40f983e7053e 0x35437b89b900d6)))) (q (q (q (w 0x22fa06ac1f30df2 0x1bd4178850515ce 0xe1442140d980d6 0xc9c37d869e8413) (w 0x10fc20680d90012 0xf9c26081330fa6 0x1ac37a81f3053e 0x130453540d581aa)) (q (w 0x35417ec70301b3 0x1bd41f381f281ab 0x30dc37744f780d6 0xc9c3fb40d581aa) (w 0xb2c1798023001e 0xed454d83b9081a 0x2c1421f87d314ca 0x1ab406c8703053e))) (q (q (w 0x4cc06a84f70df6 0x1ac37a8c370dde 0x1ac37a84f71152 0x1ac21f86f481ab) (w 0x4ce20180d989ee 0x13dc029883f1451 0x1bdc09980d50dae 0xff228ec4bb0a2f)) (q (w 0x1214240801d0682 0x31f200ec555071a 0x1a3c167801d01e6 0x271c1da83850736) (w 0x4cc28e85170ada 0x1bd42c584f701aa 0x59c00ec1f300d6 0x35603586f503e6)))))))) (q (q (q (q (q (q (w 0x7cc37788b705f9 0x74379806b0dea 0x1b5c61b80d50dae 0x133c3bc401d81aa) (w 0x20941f089770c5e 0x65420587870df6 0x7cc03586f50ae6 0x4ce25d8a6a81ab)) (q (w 0x20aa0b3c3e70fc9 0x13e45b542fd86ca 0x1abc38184b50256 0x1ac37a81f30de6) (w 0x55e306815687fb 0x31ec10180190d25 0x2bc129814d1036 0x1bba28bc4b50d5a))) (q (q (w 0x7cc2b9851d95ba 0x293c26785b08a3f 0x14c53b830b06da 0x147c0e385170dae) (w 0xb5425a812b09f2 0x3640f985730df6 0x19ca2b7c06b0dea 0x6ac14087270762)) (q (w 0x293c2d884cf0d1e 0x7cc2b986fb0d5a 0x1b5c03586f50806 0x1ac52d86f48b87) (w 0x17ac2e1851c8bd7 0x13e406c81f30ae6 0x1bdc03586f5155a 0x147c0e385170ade)))) (q (q (q (w 0x1ac37a8aad09f2 0x1c0c2b786f70962 0x28aa1fec6af07fa 0xbf4220451794aa) (w 0x140c37384030556 0x35438185c9129a 0x1bdc03586f50d5a 0x1e5a06ac6f3096a)) (q (w 0x25343738403052e 0x35437788b70e06 0x1ac37a81f30de6 0x10d44a640d5896a) (w 0x14f217ec06b0dea 0x147a28ec29710ea 0x127e27c849f1806 0x100c4be83650a3a))) (q (q (w 0x155403586f501b2 0x7cc17e8703096a 0x29c424f853c8a3b 0x25f41b283710ce6) (w 0x9f43478403113a 0x1bd435687e701b2 0x12d42aa855700d6 0x7cc17e870309ee)) (q (w 0x1bba24fc51d0a9e 0x2a64601451d94c6 0x296c189851d015e 0x364201840d080e) (w 0x1bd437d849f0ac6 0x742aa855700d6 0x11ac06a82fd0e06 0x10143a040d587fa))))) (q (q (q (q (w 0xbf62048a5481b3 0x1bec63c80490fb1 0x1bd40f988991372 0x1bdc27b885f00d6) (w 0xefa1fec0d50df2 0x1ac00e8405873a 0xcf43ab8190803b 0x206c08c8be70406)) (q (w 0x12fc12980af16b2 0x2fec52d88d8867b 0x179224fc29f0fa6 0x127c28f451d8136) (w 0xcf437787e70502 0x1ac37a86ad0e06 0x13dc1fe80d50df2 0xcf60f9801d0de6))) (q (q (w 0xcd4347889317bd 0x14dc29f85090f0a 0x2f845f382030aaa 0x10d45fa893509ce) (w 0x7437985c90d5a 0xcf619e83fd097e 0x2fd449a84e716e5 0x12ec35684350b92)) (q (w 0x147e2e1851e893f 0x1f9c13f828111b1 0x1c0c21f84070a3e 0xdb41b88673093e) (w 0x1bd419e844306ca 0xff406a86f900d6 0x7cc00e86f309ee 0xc4c26e8bf6803b)))) (q (q (q (w 0x31a4297406b8cb6 0x7ce02f884081ab 0xcf600e80010dfd 0x11da1fec0f70119) (w 0x80c182836510d2 0x119435680af14d2 0x217c16f814d094e 0x127e23784b70f8e)) (q (w 0x13de21183c3076d 0xb7c2548a570aaa 0x133a28fc01d1522 0x15be2a085b10bca) (w 0x165c2b7885f1019 0x29a40d5851f0092 0x11bc24f84f9015e 0x5340af86fb0d5a))) (q (q (w 0x220c126449f896e 0x6a41c780a90432 0x1ab408f81190d26 0xa5c59d89f28a3f) (w 0x147c6218701125e 0x2ecc1e587e109f2 0x12dc24f86f708d6 0xcf437986ad029a)) (q (w 0x2bc13543cb8e06 0x1c044978297003a 0x14c18382cf1482 0x1b5c24588cd05be) (w 0x1f3a24fc6f7095e 0x13943498129024a 0x15ac6018bdf071e 0x11ac25781c718ba)))))) (q (q (q (q (q (w 0x234a094ca670806 0x9bc4f48b1d0786 0x745208c4311ca 0x11ac25781c70916) (w 0x4a4380451f8dee 0x1bdc24f84a30a3e 0x1c0c19e86f309f2 0x2cc403541298796)) (q (w 0x310c08a87010bf6 0xc1c08781ad05a2 0xb7c0b5816d107a 0x12bc25384a5025e) (w 0x1bdc235812900a6 0xf2c36b87030df6 0x189c4d282ee8253 0x214c1a4849f8c66))) (q (q (w 0xb54029897308ae 0x128e24586fb1372 0x27dc1a48957093d 0x15e41e382f8893f) (w 0x18ec2678ad885f3 0x265a17cc2f90c5e 0x18ac17c899d145a 0x214c1a489f7093e)) (q (w 0x128c42f8c3d00a6 0xf2c36b812908de 0x1c0c24586fb067a 0x18b41a482ee8253) (w 0x2cc2f383070616 0xf2e00e81e8867b 0x173400e85511439 0x140c2e083cb0b7e)))) (q (q (q (w 0x10d41e580af0252 0x4a415983cb0252 0x127e00f81ca8253 0x1bdc26b885f1399) (w 0x194458e85a70947 0x1bda28fc43913ba 0x26cc40f456b97c2 0x25644618729157a)) (q (w 0x13c22b7c57307ce 0x83c2a644f1897a 0x1be411684671856 0x4545b0420f8252) (w 0x13c42fd85e70dae 0xb3c10786f700d6 0xe245fb895709ae 0xd2c4c288310aea))) (q (q (w 0x25f41f38729157a 0x4a437c86fb12aa 0x1c0405786ff0002 0x1c0c21a82b31352) (w 0xeea107c01d03d2 0x2b542a88c0b164a 0x83c37a85cd11aa 0x4a438182b3086a)) (q (w 0x83e00e81e9015e 0x268c4ed856b0331 0x1ab43c880a30d1e 0x409486f9045a) (w 0x7a421180af0dfe 0x1745ef4199803a 0x66433986c501ee 0x52c0ba817b0d26))))) (q (q (q (q (w 0x264c123820104ba 0x15541c7838d049a 0x740f480af0ab2 0xc542ef868e80bb) (w 0xec4d180ee8333 0x1741dd819905f6 0x7a421180af0252 0x2f9c36b403b803a)) (q (w 0xc1c0fc82cf10be 0x31fa02ec04f0586 0x165c406419989ce 0x217c2338a91062b) (w 0x6660af81990dee 0x100403589850c19 0x1c044978b3109fa 0xca442f84e7152e))) (q (q (w 0x14c41e88531522 0xe0410281990dae 0xb7c3ef805d0ce6 0x1be437d86ad0776) (w 0x1bd42d4801d03d2 0xd5a02ec1ab052e 0x662194c55904ba 0xb7c3ef83291736)) (q (w 0x80409486f90d5a 0xd5e00e81e9071a 0x2a342fb887b0e01 0x1afc26b83dd0226) (w 0x119c5aa88431462 0x57c5f086f710be 0x19ca278c1ab0df6 0x21fc0f781f907fa)))) (q (q (q (w 0x188c01a8039025e 0x13c436b825d11be 0x15541c6820106ae 0x2ffc02e8551070a) (w 0x108c01d82a9055e 0x4a437c86ad0dea 0x16a400e81e9015e 0x100c195403b841e)) (q (w 0x10e41e18a5b076a 0x1ffa02ec01d12b2 0x15bc4dc89e31186 0xca2154c9590ae6) (w 0x1e1416f87df0332 0x259419585a5093a 0x13ac1e1805d14b6 0x7bc13e82a90e02))) (q (q (w 0x2ffc16182bf0356 0x1bec3568297055e 0x10e42d481e9015e 0x4a437c803b12b2) (w 0x6a2194c20f003a 0x31241ad81450332 0x2c9412e889d05be 0x91c347849d0082)) (q (w 0x25942ac832b049a 0x6bc1e1805d14b6 0xb0c15f81ef04fa 0x10e40f480af0d5a) (w 0x4a437c803b12b2 0x176194820f003a 0x91c12e81731471 0x5ce2ac8555049a)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991319),(1,127008962437301),(4,119860593524869),(5,76473007717344430653874309),(7,119860593524871),(9,119860593524883),(10,11342266455),(11,7674638256168252850309),(12,8560118009301034123397),(14,2039988),(15,1613965),(18,4686036002956609306684),(24,1026920227353051177),(29,12282396768),(37,26391030841351),(38,2751643665),(46,12282396734),(52,131406874075174),(53,123315045764147144525709356),(57,837764099563708551),(59,139104864895063),(60,1040433780048076967),(61,8523726907),(63,1148548761762906235),(66,6494042131851214160008),(68,7674638251220450508936),(73,8523364137141049639047),(78,5838807047),(80,1153061707238965410),(81,47282624061446),(91,9445746397716005118112),(96,9224371956933029240979),(97,9298127388236716359827),(98,116010960257179),(100,547235391754325861582085693575),(104,69823915673428575969886334),(106,69827377463341),(108,53332421566534),(109,1004423675800428684),(110,999917878961037335),(115,34563781993945026580072813165427269777),(126,2576175536713696728370554545209366),(127,1148536114828992690),(128,127006881996969),(129,999917328870719511),(130,38085258972476226283339822),(134,125905021149253),(137,160531650773029),(138,160535408902181),(148,15503646900),(149,9187550532977523703905),(150,9335079445719279796381),(152,3910970982644335321127),(153,140204444524760),(154,138555177050236),(159,10846928735012546469897),(160,4685950432364330410024),(161,6936754982421794078853),(169,139102583586856),(171,32947139744640171216584748),(172,819750800968704134),(173,1035923583082487942),(174,1035927981531652230),(179,68725987008580),(184,13540410107939457957927),(185,626472621728777675854025490582),(187,16912310364),(188,6912925751),(190,9445872500154973225117),(191,846776247694729353),(192,9335065933273747808416),(193,2576140874392781205153698860638252),(194,68726725271643),(195,77077507502626044578029774),(198,6510190600),(202,68727664844845),(205,38085074311363111413989420),(208,139104932913368),(210,2535571103425283883350749396402213),(211,126457663250575),(212,102266259734690),(218,14966300769),(222,105016045478050),(223,1031448572636569773),(224,589330793883527979947219402920),(227,8560329705974398378119),(228,138554371768461),(232,4612100399076565696572),(236,56629546967087),(239,4564057206446336809721012212007047),(244,16644751540),(249,7674624745370176069774),(251,4161151021),(256,123709689569460),(260,14160797788),(263,12282396798),(266,828762948898177174),(270,47834259308599),(271,12027736550504988786756),(285,572008833883758630),(286,139104865665144),(288,117661570228358),(289,105014636109975),(304,9445872497403375198277),(306,1148557008704020642),(307,1153058409173917865),(309,9150440845105727586454),(310,9187491980684071469263),(311,139103724937437),(313,76774980719648480066453646),(315,124258908332187),(316,11879309367),(317,69827377766487),(321,14610384314611006029892),(324,1139514621251829917),(329,140203706269883),(330,77078319190838247581622311),(338,9445881522748061950049),(339,981897982156013608),(340,4686036002956676702257),(341,1148522920622260386),(342,9445881522749269713084),(347,1144045709810942134),(349,1315106069525348360),(350,68727664525357),(352,12684083248),(355,887298196832829572),(356,896305396087570564),(357,950348591616016516),(358,124804368744580),(361,7181353014),(363,1040432131384615062),(365,13691822212),(366,15302434948),(373,3911173663871906447431),(374,1044962114592628775),(378,9187519006129992007815),(380,21103644621072312224760434836048805929),(381,126457663250566),(382,6510272591),(385,8389353540),(390,981897982156128310),(392,6241755206),(393,1837526928123871308),(394,454917442997911561),(395,923326993851793540),(396,1121527164602982526),(397,1564835),(398,932334193106534532),(400,47832446869511),(401,986377388634980484),(402,65894242622850078675615876),(404,12819292340),(408,1639370194458026028),(412,1044961022799651021),(414,459414445555376134),(415,56630687965263),(417,572025878663061551),(431,1076479072627450006),(432,9408807865323961450646),(446,8302034751047588880529),(449,262474118076930293647676858374),(457,13503584172140067930182),(458,2072663),(463,3800470684180291043351),(465,572013234078015510),(471,463926291520094214),(472,4026867729),(484,3911115115426879209543),(485,1753268),(487,9187307307257403064453),(489,9445746397716004708497),(490,9408852909568585605265),(491,124259176767643),(493,9224385468831423414429),(502,14027366532),(511,138553499295900),(512,37782843005097485089226768),(514,15034163287),(522,567510184340676663),(523,1148555359436914878),(524,1013430327178879111),(536,4095636594410358423596),(547,3252233),(551,14027382852),(553,222104301928485),(555,8389435483),(558,9445746397715736666272),(561,77380403053827703919190176),(564,1148555359436914863),(566,1148557008301424797),(568,10773348925400347385894),(570,13429792702690895822924),(572,37480611572714573369131054),(588,9150593988936689303702),(589,3911173668269684523076),(591,8707750515283405938852),(592,6789217068525882196125),(593,130307430187111),(601,1139537714687090857),(609,8389492795),(610,1807988108998335397897),(615,1819524075560099884),(616,38387305919409498479910956),(617,9408852908468738433169),(618,67102983902946036691419280),(622,1639370194458083372),(623,5131895326525431954028810218274860),(624,37480722248671019093557292),(631,9408884439714115600564),(634,139104932921528),(635,9150589481488435691670),(639,68915413117916931211108398),(640,118479379365666524575940649),(646,9335079444071690174561),(648,1148544913673363618),(649,37782843009601632928645164),(651,314468810091798115645257007148),(652,140200551743650),(654,27179540503),(655,1139534413400801383),(656,16912449623),(657,9150598491985956544632),(662,77077728904088974469177506),(663,69827377856572),(664,56630687809591),(665,8449442051756871950469),(688,828761845627920481),(699,2400262),(708,9372081020809457844379),(715,2400265),(716,1157564209300963509),(721,69827377602630),(725,37782842991583387470888983),(731,32039854985043496178876453),(748,3186694),(749,572025878461538351),(750,2875398),(751,8301953676907440742550),(752,9261094287949012394078),(753,1751958533056086060),(754,3317766),(755,3350534),(756,68726591103017),(758,9408654724793481052317),(759,3186971),(760,1044961022799544357),(761,3350811),(763,3252517),(765,3350821),(767,1153045214363517085),(768,3350823),(769,1769972931565568044),(770,1139534412930908317),(771,71939646596776408280121521),(772,1116993323036344440),(773,1819512527466643500),(774,1842030525603495980),(775,32038674262801896899411984),(776,68727664730189),(778,1751958535203831884),(779,1769972933713313868),(780,828762948696924326),(781,140203236532407),(782,4575269945379467411500),(783,574474002033404895991241785513),(784,1031427681043259561),(787,3252551),(788,3285319),(789,55528357437448),(791,1824016129241759820),(792,139104932896956),(793,1783483732595425356),(794,32947139744644019507281964),(795,3318111),(796,139654620758103),(797,32040076400018327283007504),(799,80273342496875),(801,37480611550193828399530060),(802,127558852722851),(803,1044962115666501687),(804,12080775177),(806,756685010740740136),(807,1026900988382969956),(808,139103322218676),(809,1134987379439861884),(810,1143994578694602878),(815,6308945975),(816,963850593599782998),(819,819735405523927094),(820,1035908187637710950),(821,1008886589873487968),(823,56631426293839),(827,657604719426961424),(831,38084963802053049397657676),(832,67103352950430147493609575),(836,8781695141208258961583),(837,2072739),(847,477431043759636535),(851,9335183031808640229538),(853,9187519003380944396457),(855,140204444541154),(857,77682671420237203461447816),(858,8191210155471317213326),(859,1121523865061089449),(861,53332488675383),(863,56631426146372),(865,1121522215793655977),(867,75566055071188231870718099),(868,1121496924677283973),(869,1117012568181407864),(870,9445872497403442348194),(871,7305658333200229924999),(873,140204444541112),(877,8560329705973257527465),(883,9408961001457939103841),(888,27179802647),(894,67627347927078),(898,9445804950009323200717),(904,8781713155606768435381),(908,1017933924859789459),(911,139653278580805),(912,495452590638030895),(913,9150620954450769625110),(914,1116972980930379896),(915,67103315912816914985099409),(916,8389402701),(921,68725986926609),(934,56631426015279),(944,69825297080375),(946,140204511453359),(948,68726255525975),(952,140754602909886),(953,828761848849604741),(954,855785096552554646),(955,846777897163497605),(956,69827377741886),(957,572025877991907383),(958,8255144004),(959,108310284828764),(960,69823804758733514997424190),(961,4686031499356445065257),(963,68725987065933),(964,923346238124040346),(965,391851654179504150),(966,71939646596753318401589398),(967,1153061708313116883),(968,180241),(969,572017629976780822),(971,51682885484599),(972,67102135271651103778979985),(973,130304208502884),(974,60480052568134),(975,32040076422541273759072332),(976,140204712886460),(977,1148519072331514006),(978,6778748964),(979,1148519072331612310),(980,76774980719650129333895310),(981,1153061709319864508),(982,136349106503689),(983,6789226047682825166935),(984,69827176415287),(985,77380587552799686122848444),(986,1153060608197492924),(987,32039854985043497118449708),(988,9408839381174900383916),(989,3911173646277572706348),(990,103366442524819),(991,69825498636310),(992,127558852305022),(993,1564720),(994,1153060606586618013),(996,1139511873076895901),(997,77380033916260054220111972),(998,1153058409375244457),(999,129757876101284),(1000,1013428677844189207),(1001,69825498669118),(1002,9445872507302470000848),(1003,69826371108919),(1005,83017289097254),(1006,9445872513899069612189),(1008,1044962122311000230),(1009,335894),(1011,69827377725500),(1012,69822679760934),(1013,463924643527835657),(1014,217711691661358),(1015,33551602663466231273193518),(1016,4685950429615417294854),(1017,140203236532443),(1018,9445881522747390787746),(1019,477431043759636486),(1020,32040334496792327546519558),(1021,1139514621721690274),(1022,141303955308668),(1024,101167352160420),(1025,67102135271651103980306574),(1026,8523276336),(1027,139102919516317),(1028,101167217918013),(1029,495452588020785190),(1030,1315106623106613288),(1031,71939646596776408078729384),(1032,59380406648900),(1033,5838921736),(1034,140204712927439),(1035,1017933926738911415),(1036,1237033),(1038,3221561380),(1039,69827377856604),(1041,1153058409375596758),(1042,69825498677335),(1043,101167217918125),(1044,1153060608063275196),(1045,1153052362061512877),(1046,9445881505702342918306),(1047,9408974512256620175567),(1048,38085074455495893823635532),(1049,56630687752233),(1050,1153052362061488304),(1051,1148555905367113890),(1052,1153058409375260853),(1053,98414813962278),(1054,5369282601),(1057,6778749010),(1058,122609976574132),(1059,3252230),(1060,1139547608681193629),(1061,9335183032362221281449),(1062,1139538264443338916),(1063,30239925518345),(1064,8560320698771720609884),(1065,4698177577),(1066,130300517498972),(1067,8449437548707872874653),(1068,140203236565190),(1069,1017933926738911410),(1070,15302434981),(1071,15302295621),(1072,563017029805252677),(1073,13355221033),(1074,6510329873),(1075,7449591855),(1077,1121523865061089461),(1078,125356539945014),(1079,69827176153135),(1080,136901480063140),(1081,1153061707239112815),(1083,136901815623861),(1084,1783483730447679532),(1085,1783494179029753934),(1086,846777897297813668),(1087,3221561382),(1088,6510313489),(1090,572024229798330447),(1091,1139536064882180192),(1092,851279847053607069),(1093,9371909852130196578344),(1094,68725651308604),(1095,6778568745),(1096,8388976657),(1098,140204712927415),(1099,71333560125763489279221905),(1100,6510313551),(1101,999917328869752840),(1102,9224227824150620029085),(1103,11275468809),(1104,1121500773102297238),(1105,5838921769),(1106,5839044663),(1107,140203706245310),(1109,450567),(1110,1148557008301646014),(1111,56628540227631),(1112,1148545463832068262),(1113,477427195468939270),(1114,69827377741879),(1115,572025878663061559),(1116,1044961022799618212),(1117,1040454673789214919),(1118,1153061709118554337),(1120,1144014372185038888),(1121,572024229798355023),(1122,38387305887874955239481388),(1123,140200551833772),(1124,936844940499099784),(1125,136904701649080),(1127,8117414164280642871441),(1128,1013430327178879174),(1131,69822255308822209512095901),(1132,38387490413869084560539692),(1133,37480427087256141175570476),(1134,1031436478075805861),(1136,68727664844877),(1137,9445746394417134690464),(1138,9335092958717722132648),(1139,828762948695810071),(1140,1121523316177961144),(1141,9445872497403912192181),(1142,69825498636343),(1143,117654522871849),(1144,68726725247027),(1145,9445877007603427811493),(1146,990895284665188509),(1147,1153060609606852796),(1148,56630687973398),(1149,459414446226857990),(1150,1022420481855627428),(1151,124806919266468),(1152,127008962560166),(1153,631425288912419899384035377314),(1154,6912925718),(1156,8560329707621384003716),(1157,138551150108828),(1158,1031425481885761669),(1159,1076461478293684399),(1160,37782842991578438326140972),(1161,828762948898250902),(1162,60480052568102),(1163,32040260741343978677518344),(1164,47834057965609),(1165,68725852823612),(1167,8301827554674377588872),(1168,8117414159882596360325),(1169,56631627399206),(1170,1148557008569704545),(1171,1139540462862303355),(1172,8781650092566125265041),(1173,1121500773102297223),(1174,139103523487844),(1175,69827377872958),(1176,9445881505702812680354),(1177,1130533264211607716),(1178,9445881505701738938530),(1179,138553766936645),(1180,824256600089084054),(1181,6936804533558808641604),(1182,968389381894357087),(1184,1153061709319626942),(1185,91812442480676),(1186,101167352012950),(1187,495452590436704297),(1188,1139540462862303411),(1189,495452590638030889),(1190,1148554809681100897),(1191,118209647976595),(1192,32040334510305875610419244),(1193,1148536114828992693),(1194,8389402718),(1195,6510305348),(1196,8523620443),(1197,1153061709319692478),(1198,391851654649405462),(1199,7181492262),(1200,224857040805970),(1201,8117414157133615865989),(1203,77076990962235442539315332),(1204,463924642386993193),(1205,14831886423),(1207,69822679752751),(1208,6376087620),(1209,6778650665),(1210,27447975944),(1211,69827176439887),(1212,26642669591),(1213,9371914363979785339006),(1214,8389402704),(1215,16912310332),(1216,8389484636),(1217,38387305919409499419541559),(1218,8389361723),(1219,247724370938896392),(1220,1117010915222388856),(1221,69827176046639),(1222,1116996073828974756),(1223,184667377475059719),(1224,1026940575633997924),(1226,972895731106496695),(1227,4575283472122610548780),(1228,53330877489160),(1229,140204712960188),(1230,7248584796),(1231,8523595835),(1232,633902377621617324592161013894),(1235,1139548160047980764),(1236,140204712902846),(1237,4575283464424686755886),(1238,572013782222954537),(1239,9298127387684947132540),(1240,477415649053081622),(1241,32947139744651717431099436),(1242,1139534415548506272),(1243,68725651152941),(1244,8389435469),(1245,140203236565158),(1246,56631425687559),(1248,69827377619015),(1249,495452588557656105),(1250,56631426277455),(1252,1135029716073300092),(1253,9408884439714115485872),(1254,59380540940356),(1255,55531578957860),(1256,9445872497403912167588),(1257,8523702366),(1258,140202833838225),(1259,1837526928593756238),(1260,77380661366798127675490449),(1261,56631627014151),(1263,140204712845502),(1264,1548350),(1265,8523849787),(1266,130298906640452),(1267,12617973923),(1269,4612140933121606918180),(1270,3691323399),(1271,1117016417612955768),(1272,9445881507354093748381),(1273,968378385771675814),(1274,129757876101316),(1275,6778658893),(1276,76472970616640665281077292),(1277,572024229395554366),(1278,9187307311102807556150),(1279,69826370822199),(1280,1139538264174731440),(1281,1148557007630278818),(1282,932341890627543180),(1283,14026309640),(1284,1153060608197550268),(1285,1153049061915754605),(1286,810739200848347236),(1287,68725651497020),(1288,1819512527466668073),(1289,8389353532),(1291,140204712566957),(1292,981902380337037398),(1293,7342659925882862485639),(1294,9150593988936689402006),(1295,5369266217),(1296,138001058799780),(1297,1148548762098712766),(1298,9408979010355669147810),(1299,14160724036),(1302,6174761028),(1303,76473265944715673285705885),(1304,56631627382820),(1305,56628540153892),(1306,463926292258414633),(1307,477434893056983095),(1309,1153060608197230779),(1310,1819512527802261548),(1311,136901480063126),(1312,1139518469944688740),(1313,75264155635147806638129303),(1315,136903627563189),(1316,16980295860),(1317,34088820334630),(1318,77380661294716892325626013),(1319,14942434715138039472204),(1320,14610393321811267543116),(1321,999917328869679127),(1324,1135007168165814326),(1325,794701),(1326,6375989316),(1327,564557484106178380711456907418),(1328,70126220951332925597876358),(1329,3350583),(1331,69827377872990),(1334,936844940499099788),(1335,571983915489803958286568579094),(1336,102266460979345),(1337,6510116881),(1338,6510207044),(1339,8388976681),(1340,9445795937860856701104),(1341,130300517253180),(1342,140204712976574),(1343,8117504253867792375965),(1344,6913040431),(1345,68726255534157),(1346,99517749035069),(1347,136904567431383),(1348,131407076188294),(1349,1148554809278390456),(1350,1139548160517742812),(1351,1153060609606852828),(1352,6778568712),(1353,55531847516237),(1354,130298906689604),(1358,62870636653085369849487496),(1359,1044961022799421613),(1360,140754200355000),(1361,828761848916811933),(1362,140754200338616),(1363,140204444524728),(1364,824251100920053800),(1365,9445872513349582553256),(1366,1121527164602982497),(1367,1153058409308528824),(1368,4575283472122610548773),(1370,1319612970976264268),(1371,633902377436978729476234248354),(1372,1035925232349929606),(1373,68725987041367),(1374,8389361709),(1375,7010587004608040009769),(1376,1126026915805282482),(1377,1153061707239112879),(1378,1121523315305259177),(1379,8302034753247350751377),(1380,9445746397716004733073),(1381,53331011706888),(1382,1153061709118496990),(1383,9445881514501254799550),(1384,1153061707440578750),(1385,1153061708313141438),(1386,140754602811582),(1387,972895731106570390),(1388,4161085457),(1389,140754200355032),(1390,69827176546359),(1391,1153058409308528856),(1392,9408979014206778425398),(1393,68727664812092),(1394,9445881507353825247377),(1396,999917878962151559),(1397,136904768757975),(1398,139103657705574),(1399,13691822215),(1400,69822679760918),(1402,1148557008569802909),(1403,999917328870793351),(1404,1130525566757953671),(1405,9445804952206936891567),(1406,1040457421158785193),(1407,69823015346224),(1409,1148557009174143191),(1411,1121523315305283753),(1412,7563957791726800871560),(1413,1139536614907093149),(1414,1040432680737775752),(1415,981899631557771409),(1416,1117020816129425449),(1417,9445881511201579065520),(1418,999919528296767638),(1419,1148518522240155798),(1420,16980295843),(1421,846777897163538601),(1422,1139536614907412668),(1423,140204712960220),(1424,1139537164662710374),(1425,140204444549304),(1426,126457663250599),(1427,8523364137141049639081),(1428,139104932913336),(1429,1139548160517439581),(1430,4612163455519065489479),(1431,69822679687185),(1432,69827377635407),(1433,9408978992213727133853),(1434,1507491),(1435,9408654726442077364369),(1436,101167352160406),(1438,5192913424614001442187910292619424),(1440,6778749015),(1441,88859848212345678522023959),(1443,68725986852924),(1444,1144014367420506166),(1445,77078245444448234050519202),(1446,1153061709118447679),(1447,6778798116),(1448,136904298913976),(1449,1564732),(1450,7248601189),(1451,828762948495523990),(1453,56628540219439),(1454,76170628665970185546735740),(1455,136351858475049),(1456,56627600588807),(1457,69826370789398),(1460,136904701649111),(1461,572025879535558743),(1462,846779545021554828),(1463,60480052191239),(1464,139104932520105),(1466,1153060607526084765),(1467,139104932528297),(1468,8523210793),(1469,1153058408301519029),(1471,77380403053828803833544864),(1472,33539064520742),(1474,309517049750171132812985925678),(1475,1130534363857469606),(1476,9408979012556504359093),(1478,76473265944723366846775390),(1481,68727664689229),(1482,56630687973431),(1483,37480611550193828399554638),(1484,213311967035429),(1485,102266461036706),(1486,9445795929614452318384),(1487,9408852905719624155286),(1488,9445746397714998100125),(1489,68727664771117),(1490,1040455223477985427),(1491,13503588686185123004494),(1493,6510329933),(1494,876645),(1495,127008962617540),(1496,477413449425846278),(1498,1134986279256858705),(1500,1008926177124515936),(1501,1819512527600934953),(1502,495452587550883862),(1503,999917878961954963),(1504,1153060608667254963),(1506,8560329705974398263431),(1507,1008906931979452512),(1508,1648378493358686257),(1509,10847149437785720930344),(1510,477431043759579142),(1512,6241697800),(1513,1135026966690889852),(1514,1035947774888738918),(1515,1071984270166999175),(1516,1153061708313157854),(1517,463901001410486280),(1518,15053020599039849799758),(1520,125909249401001),(1521,47833453936695),(1524,76774980796214072717869191),(1525,1139530566855147724),(1526,13355491369),(1527,6778552365),(1528,1564849),(1529,56628540211241),(1530,140754602934447),(1531,8389492827),(1532,1153061708313141311),(1535,105015642783906),(1536,70126220951332925597876375),(1537,999917328870719671),(1538,1148544913942167758),(1539,8707908163812231250052),(1540,139649319157847),(1541,1130507972356915350),(1542,1139540463332327612),(1543,1076474122878681250),(1544,9445795942808659026095),(1545,1022439175701061830),(1547,12684615735),(1548,126458938007654),(1549,9445746397716005126289),(1550,9408884439714182652111),(1551,37782843009597784906457105),(1553,1121527164602982598),(1554,140203236565127),(1555,274745968568901670),(1556,123315045764145496264917068),(1557,56631627628551),(1558,999917878962077875),(1559,8523395679932774629508),(1560,136904701649112),(1561,139102583701558),(1562,1121523316177797284),(1564,101167352160264),(1565,8412679167448890220630),(1566,125356406538320),(1568,140204712845519),(1569,139103724937380),(1570,1148557006959247517),(1571,262472003637472711597468532780),(1572,126457864577158),(1573,127558718431395),(1574,1148536114761842854),(1575,53332622934095),(1576,9187491980683735875782),(1578,6936754982421794078865),(1579,1144052852273717341),(1580,1143983581094977623),(1582,127008962699471),(1583,9371981886633818906665),(1585,1144032512986611838),(1586,319495),(1587,999917328869752873),(1589,38085074311363111413973031),(1590,633902377621617324592161013767),(1591,9445854489602069790888),(1592,572024229395554372),(1593,54406975116966974515290167),(1594,69825498677327),(1596,3911124117678197342214),(1597,968375087236694163),(1600,486444289657118765),(1602,7674638256168252833927),(1603,3910989000342117949462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155c0798be101cd 0x93433983650d1e 0x2c94432844104d6 0xed41db8ad70806) (w 0xf0c5aa86f702e6 0x7bc15487011356 0x2bc09486f90df6 0xec21c801d03d2)) (q (w 0x174150829b0652 0x302c59540e7841e 0x2114592843f09d2 0xed41db8ad70806) (w 0x11e20ccc0af0252 0x6640b986f708ce 0x1be437d87010786 0x740f480af0252))) (q (q (w 0xa6c194803b0872 0x9f4107805d0542 0x255414084d08253 0x1bec07382c50252) (w 0x296c02e803b041e 0x744221403b8076 0x73c0e9849680bb 0x1642073c1d90586)) (q (w 0x4a61f4843d065a 0x287a0b9c60d00d5 0x25e407e419985a2 0x101c01d86ef0c66) (w 0x66207ec6fb087e 0x31d407e819986da 0x15cc2ca85910372 0x125207ec6d707ce)))) (q (q (q (w 0xe142a3823714a6 0xbfc4be41d18a96 0x16445d1815683a7 0x12542a48541115e) (w 0x744421839b03a6 0xf9c4c286fb026e 0x27d20abc03b0dde 0x78c2e0857110aa)) (q (w 0xb3c257846b101e 0x210c1cd86f7141a 0x1c0c37c85030076 0x7a614e85e283a7) (w 0xcc409886570466 0x113c0e0420f85aa 0x140c257846b10b2 0xa7453a87b684bb))) (q (q (w 0x1bdc4dc81310466 0x2e8c26b820f04ba 0x152c2a183890b22 0x10d40ab86f903a6) (w 0x26141e586fb0e06 0xec36b86ef07ce 0x6644c140fd81fa 0xa7c3e986fb0f06)) (q (w 0x55e36b803b0dde 0x6662e28b5312b5 0x9f447b84350a19 0x15f462085c50332) (w 0x3f438081570e06 0x1c0207ec6f50796 0x26e446c4157916e 0x12dc25e86f90dee))))) (q (q (q (q (w 0x175c33982070a6e 0x16a407e89851102 0x207c26b858b0dea 0x207c0dc84f9003a) (w 0x1f4c49785730b2a 0x6dc46d41998dea 0x13820e9c6f70f4a 0x6e457f420f94b6)) (q (w 0x74c237820f0362 0xec37787d30332 0x2f320d8c6f518ea 0x4f45e641d3937a) (w 0x120423281d30472 0x1e6c16784bd1482 0x1bec421839b0dee 0x1c0407e803b0dde))) (q (q (w 0xc141b688b283a7 0x123c48086f8841f 0x83c37b812f05be 0x16c40158bcd133a) (w 0x152c2a18233046a 0x1f4c63a86fb03a6 0x66401d86ef0dea 0xec377829f0362)) (q (w 0x66627285388057 0x3c42d280c701dd 0x1e4c20185710132 0xadc0f585b50b62) (w 0x1bbc14f85a909f2 0x2c3a0d8c1a30076 0x14e44038c7306f2 0x1bbc37d81ff0362)))) (q (q (q (w 0xf9c380868f0076 0x3f401583dd0dea 0x28bc42585a48363 0x3f435681b10512) (w 0x1a3c1f3870107ba 0x28da0d8c6f50056 0x1bec0d8885f14ea 0xec37786f50056)) (q (w 0x13fc0c989f88363 0xf9c38084d709c6 0x2d545f784de8327 0x12f437c86f710be) (w 0xf940c981b1096e 0xac1f3870107be 0x55a015c6f501fa 0x1bbc01586f31492))) (q (q (w 0x1102015c6f50076 0x102404f83a70692 0x55e37a803b0dde 0x27c05a83210bcd) (w 0x2aec0ab86fb17ba 0x1c0401d86ef0dea 0x1bd4221839d1492 0xe74524870107ce)) (q (w 0xd9c51b41578dea 0x1bbc37d843f0882 0x30aa0c9c6f50076 0x2544423806b0a92) (w 0x2af44c287ed0c1a 0xa745ad82c28363 0x135c29686f90362 0xd941a5883117ee)))))) (q (q (q (q (q (w 0x1ab41f3872912fa 0xac38180fd0df6 0x1bbc0c9840302ae 0x14320d8c03b0dea) (w 0x1c0c07e8c41124a 0x100c0ab86f30056 0x6c438086f50326 0x10c40e6880e8057)) (q (w 0xd4c13f84af08d6 0x1de401286f709f2 0x15cc2f4892f057a 0xec377829f0df6) (w 0x1ed207ec6d70df2 0xbe463c415791ca 0xa7c48b809b069a 0x1df42d8419380a6))) (q (q (w 0x18ac0c9834905f2 0x217c61e8a9113ee 0x174c32881570dee 0x1bec37c80fd0e02) (w 0xac377829f0872 0x3f636b80530076 0x7c4106897910f1 0x2f6c3f48239035a)) (q (w 0x14c07e81371466 0x1b5c377829f0df6 0x37411c40fd8076 0x37614f8137135a) (w 0x100c21087970de5 0x55e015803b0dde 0x13bc25785e90ded 0x1b5c01586fb02ae)))) (q (q (q (w 0x29220abc0fd0e06 0xaa0c9c02b1606 0x1c040ab81ad97f2 0x1c0c2e685030326) (w 0x2e7a0abc02b01fa 0x27c4b486f305be 0x8cc11c85490132 0x4dc21481ad0f1e)) (q (w 0x64e015803b0dde 0x8cc5cf85511699 0x27c16f85490de6 0x2ef424b84930132) (w 0x4dc015819309f2 0x55c37c803b0dde 0x1b5c07e87030b9a 0x217c1d740fd8056))) (q (q (w 0x2dbc07e815f08de 0x55e37c803b0dde 0x10842e686ad1269 0xd40ae41938056) (w 0x4640c48191035b 0x1bda0d8c203097a 0x9640c981b102ae 0x13e407e803b003a)) (q (w 0x10e420a401d8a16 0x1bcc37786f90056 0x16a400e81578076 0x55e2d48156803b) (w 0x14f429d84bd0945 0x16142c18b9b0402 0x740ab84210b72 0x3f401586ad0b9a))))) (q (q (q (q (w 0x1924185401d8df2 0x14ec0abc3650702 0x1bdc42f8b5509ae 0x130c48841938056) (w 0xaf427e84fb103e 0x14dc2b9892f09ae 0x64c23784bd0f96 0xa7c37c80fd0df6)) (q (w 0xec00e87030dde 0xec13c86ee8327 0x74e4558bb08363 0xa7c2b982bd13c6) (w 0x80622b806a83d7 0x1c0449784fd03d5 0xac37d81930ba6 0x1bbc0d8829f0df2))) (q (q (w 0x64e00e87030076 0x24bc38089e10a3d 0x1c0c14f819309f2 0xac37786f9003a) (w 0x26c19e401d8076 0x55c29e419396c6 0x9840d8819309f2 0x1bbc1ca85d30ca2)) (q (w 0x12dc245803b0056 0x20120abc0fd003a 0x1fba0c1c3530306 0x65c4c283eb07c6) (w 0xaf43bc83530306 0x55c3808573125e 0xec37786fb053e 0x1c0a01dc01d0916)))) (q (q (q (w 0x3f400e803b0a22 0x44a00ec02b0d5a 0x1774209402b8b2e 0xd740d3403b938a) (w 0x55e2e987d481fb 0x1cba05bc425016d 0xfd450c418394fa 0xcbc430419387de)) (q (w 0x11ac2578a9e832f 0x8341518268834f 0x109c4c841b18af6 0x10b44c841eb883a) (w 0x2041b1420f8866 0x77e1bb81de8103 0x14540f6808306c5 0xdc04040838ea6))) (q (q (w 0xe540da87508103 0x7ac39d820f0e5a 0x33444e41b580c2 0x193c2c380c10436) (w 0x1bc03689910352 0x18402f86c100e2 0x20a060c1b500b6 0x1cb40ef873b0f7e)) (q (w 0x2b4019803f007a 0x6a404c89910c9e 0x1ad407780bf0176 0x3cc36080c101da) (w 0x6d402d806100be 0x2b4476872c8107 0xd541bb80430e76 0x78c0ee8081011a))))))) (q (q (q (q (q (q (w 0x2ffc38581a9056e 0x10e36085190ea6 0xddc1b184f90b61 0x23b43a8873b0ae6) (w 0x9cc056872d072a 0xa5c02181a317d2 0x14643a98bff0e16 0x17542ff40438d82)) (q (w 0x23b439d80010e9e 0x23b439d83810ea6 0x14643a98bff0e16 0x2644360805f0106) (w 0x3a4056872d00c2 0x3cc0218991017e 0x17c04181b500c2 0x20cc00a86e08087))) (q (q (w 0x2e1c36340818e96 0xadc04683770482 0x297c0668285037a 0x16c030824300b2) (w 0x2043a480150122 0x16c32786c10e96 0x1c2c476873b0dee 0x3a4053872d0ea6)) (q (w 0x3cc021864f0176 0x14645ff81b500b6 0x10e360805f0106 0x193c1c88271012d) (w 0x1b407189910352 0x10c072807100de 0x17c030805b0106 0x43c0e540438d82)))) (q (q (q (w 0xdfc27483448103 0x22c35a8a708107 0x3d41bb86c103d6 0xfc41fb899100e2) (w 0x2f453840918086 0x22c04881bd019e 0x2644038804306ee 0x1b0407a83f707e2)) (q (w 0x22e29087368087 0xf6a048c5030631 0x10ac58a40a7883a 0x336210882c8183) (w 0x1a52072c0010e71 0x450c41a38002 0x776000872e836b 0x1cb20efc3950e55))) (q (q (w 0x95400e41eb8002 0x1c2210dc8e9041f 0x17242ea871704f6 0x90638a8adf0e0e) (w 0x175428d812b0e11 0x2b7c24184b108d6 0x23a4299846b0962 0x2e9433342598436)) (q (w 0x203c253870902aa 0x904258846b0256 0x30ba0aac2590436 0x95c348822101b6) (w 0x7c16d833b0d62 0x55428d84810906 0x12c4235824104b2 0x173c10d88e915be))))) (q (q (q (q (w 0x9bc547415595be 0x12c463784b30d4e 0x2aaa10dc5cf0d62 0x173c3e6822184de) (w 0x23d210dc4b10436 0x2cf428381a91112 0x1754358869101ea 0x12c44658257153e)) (q (w 0x55438483bd08d6 0x966303853c8483 0xd0418683f10d21 0x120c19d88dc84bb) (w 0x964282825d0902 0x12c412b82410892 0x1c2446585d502aa 0x115412c424188d6))) (q (q (w 0x1c1c00a824084af 0x5543878709077a 0x55605e8788802b 0xc345d78691050a) (w 0x2a7c0d4821310b6 0x4ac35885050a0e 0x74258846b002a 0x1abc41287168483)) (q (w 0x904383846b002a 0x5410d871507ce 0x86e38c8012802b 0x54001c0030039) (w 0x90616c8008802b 0x183212ec1350e89 0xf8428b42618502 0x102c4128b790f0e)))) (q (q (q (w 0xbc421983ba84e3 0x9ee018801c84f3 0xb5a151c4a10d19 0x1b7a154c6c9178e) (w 0x1c2400e82a91032 0xaa6384801d147e 0x175416bc8390039 0x2217fc4b505f3)) (q (w 0x22f2190c3f707e2 0xca635785030a9e 0xaa2195c0f50d21 0x246443d42ff85fe) (w 0x27442388430e1e 0x30cc09a870b070e 0x1f3457586d90e0e 0xbfc00a886d003a))) (q (q (w 0x27615484b50baa 0xf9c1cd838704f5 0x5438582d5013a 0x9c653b82708553) (w 0xbfe5e285570449 0x9f43bb87bd0cce 0x742b983e70b2a 0x27415486d913fa)) (q (w 0x2c1c1df848b096a 0x27415486d90872 0xaa615486d9041e 0xcbe15483950e29) (w 0x9ec36c82550ddd 0xaa438a84f5065e 0xaa604e84b5002a 0x1aaa197c4b505ae)))))) (q (q (q (q (q (w 0xcf6154809d0872 0x71c29280190591 0x27425a812b0db6 0xaa41298c7b065e) (w 0xcf447786dc8033 0x9ea0e3c0150e5a 0x228200ac09d002a 0x20243f3433d815e)) (q (w 0x5436b82510422 0xd1604e83e70552 0x1adc04982cd0c3d 0x31ec25a82110d92) (w 0x24e1548253029a 0x6659385570031 0x71c1a280930039 0x94c0a680188127))) (q (q (w 0x1b4439b80150dd6 0xcbc2e782a90126 0x2ce404c83a2802b 0x5404e840b0916) (w 0x7200ac01d0552 0xaa400a801984a2 0xaa44358702802b 0xcbc2e48015096a)) (q (w 0x27659c801c8127 0x7410888d70d49 0x158c25a87c10552 0xcbc2e480150126) (w 0x24e6048738802b 0x23720e3c2e11659 0x120424183d70f12 0x141c28d81a91112)))) (q (q (q (w 0x3b2129c46b153e 0x204c00a42a981ea 0x1ce404986ed00a6 0xb862e782208127) (w 0x24a197c1490fc1 0x5545d7434596d2 0x6a4109885b01a2 0x2a7c62e85071112)) (q (w 0xc64258846b0daa 0x74049839d0062 0x1952068c3450e8e 0xbfe3bb87bd05fe) (w 0x290c17b80c30ca9 0xa1403c8101079e 0x1b5417f828b1112 0x7412a8b290126))) (q (q (w 0x1e606886ed0972 0x242457e801b0d65 0x12c4049c46b0f9a 0x1e603c86a48187) (w 0x2cf2068c435185d 0x5411682590892 0x2b7c55784b108d6 0xbfe2878ace84b3)) (q (w 0x2d1a18cc93b0039 0xd161f3893b04fa 0x3b603782b501d9 0x3b42f6888918a9) (w 0x17c2f642b58176 0x28f2067c0ed019e 0x24192434d8bca 0xd5e21b85b8864b))))) (q (q (q (q (w 0x12aa1adc57315b9 0x27c026435d85ee 0x1caa1bbc72d0cfa 0xc4370437f9876) (w 0x23bc39643918e76 0xf2e60083b88747 0x90609382411869 0xa7c3e989830b69)) (q (w 0xb9c20787f687af 0x229445a877b11c2 0x15cc45b873b0e7e 0x74045837f07b7) (w 0xf2e60983ca87bf 0xf2a1fec3530f3d 0xb54116840310c6 0x5412e86df116a))) (q (q (w 0x1f4c4c1843e8797 0x2304204c3e71372 0xf2c01886e50dd6 0x30c41ef839d0722) (w 0x8b456284b50342 0x7456d85c900f2 0x49c61743cb802a 0x2ab428d87cf020e)) (q (w 0x19ea1efc40315b6 0x6c04c8089009a 0x2c54294852b003e 0x49c1208483186a) (w 0x100c62e846b185e 0x30c41ef86df0d7a 0x22656d8ac5096a 0x540d088b504b9)))) (q (q (q (w 0x22456d85c900f2 0x10564aa86ea87bf 0xf7c55684f90fad 0x2b6c2e480790112) (w 0x13e41ad4089802a 0x1e400a8aad07bf 0x2240458adb0b92 0x6860d0801d0796)) (q (w 0xb7c34b82531845 0x19140d0872b114a 0x30c456d83cb0112 0x22600e8015096a) (w 0x68603c83df0029 0x962129c46b0d5e 0x11ac00a822d04ae 0x97412985d50962))) (q (q (w 0x232c2ea82550442 0x94e04483bf003a 0x13945dc80bf0d2d 0x78c0f280f10e22) (w 0x203c45d83ad0756 0x541168c23094e 0x7406184b108d6 0x552061c089077a)) (q (w 0x2ee45d786971112 0x141c0d4821310b6 0x11ac06181a718ba 0x2241de801d0d7a) (w 0x27942d040c384a6 0x1ecc25283dd0a9e 0x2dd45dc88bb0a0a 0x173c34b828f1092)))))))) (q (q (q (q (q (q (q (w 0x1cec16a801d096a 0x55604483bd0186 0x1abc281843517b1 0x40c11c42538b92) (w 0x12ac252812f0aaa 0x2de44f68bb08207 0x15cc0ca825793c6 0x1cfc36f825300f2)) (q (w 0x5404483bd0e76 0x155c0bf425384ba 0x19ac0a78bc5031e 0x7bc13e87bd0eee) (w 0x1e414f82c3057e 0x12d412982550da6 0x2241de801d002a 0x94e25c87cc82ff))) (q (q (w 0x556061815502fd 0x5540bfc3bf0111 0x27c0e383a484b3 0x2a120e3c015070e) (w 0x11f44bf820b021e 0x131c16a83870a9a 0x740e384cb099a 0x95446541c78b16)) (q (w 0x71c47786dd0757 0x94c36e41c7803a 0x9742e8839511de 0x720e3c01d038e) (w 0x175419442538756 0x100c0218ac88653 0x1e445a80f506ee 0x5434c85d50652)))) (q (q (q (w 0x94c37083950a42 0x30c12c81c70e5a 0x23b403c404382aa 0x2a842b280c38dce) (w 0x5560218089002a 0x5542af80c30029 0x1e22061c0430112 0x3c17a888904ee)) (q (w 0x6a4109885b18ba 0x2ab4283801d034e 0x10c21c8089077e 0x154444e415588d6) (w 0x6a4109888902aa 0x2ab4283801d034e 0x9dc04b41558086 0x29841d483ad0592))) (q (q (w 0x84c42d824102aa 0x12d400a822d0352 0x317400e81a708d6 0x141c21c8089077e) (w 0x30d204bc043155a 0x1c0838c4b05b6 0x102204bc4b5012e 0x1b8437286eb053e)) (q (w 0x10c00e80970062 0xc4a04bc0c3002a 0x1f4c1a38a6314b6 0xc414f82a70dca) (w 0xb842e7884916ea 0x30c021801d012e 0x12d43734097802a 0x25e021809700f2))))) (q (q (q (q (w 0xdc1df894f0599 0x4041978b0d079e 0x95421c80890292 0x10c04b84b9003a) (w 0xb340a7835c806f 0x2a8a061c4b90256 0x25c00e8255006e 0x12e4049801c806f)) (q (w 0xefc4a780c28127 0x22409588ff0236 0x95425c80430872 0x141c5514097803a) (w 0x25e00e8255012e 0x74202843506fd 0x24404b84390112 0x30e021894d0b52))) (q (q (w 0x86c080c00f0649 0x55606181a08257 0xc41c886e50811 0x10e400e8155155a) (w 0xdc04b8015052e 0x55602180c300f2 0x216c193812b1581 0xadc1eb821304ea)) (q (w 0x31742358aad09f2 0x1bac3b187370062 0x8b404b8037003a 0x10c0618079002a) (w 0x10cc081412b82aa 0xc415388bb0a0a 0x21241108b75077e 0x22400e812b0b9e)))) (q (q (q (w 0x12d414b80430872 0x22601b8097002a 0x1e4044840b0f2d 0x5401b82970186) (w 0x10e40bf40378086 0xd6c35140898086 0x25c0488078812f 0x2ab427c8037002a)) (q (w 0xe7401882e10086 0x56021801d0112 0x5600a80370d19 0x293c58d81cd0c15) (w 0x9f413f8281087e 0x1a8c34e87e71372 0xc41f386a28063 0x1b4c5bb80790d32))) (q (q (w 0x95402180370126 0x2ee200ac015003a 0x4bc4584031885a 0x10e14c81e8806f) (w 0x9441088827156d 0x1e635485cb003a 0x91c12482af02b5 0x226554864d0432)) (q (w 0x2b2a048ca71002d 0x72049c671113e 0x15c442a40979406 0x40e2dc853b0187) (w 0x2ec2095c2250039 0x16209dc13b027a 0x31240aac08d002e 0x436e417f81fa)))))) (q (q (q (q (q (w 0xd9c1b687f68343 0x2a444ab83050092 0x19745d341c785aa 0x7a61b3843b0c2e) (w 0x193206ac0d5099d 0x74403894f0016 0x1b8434686eb08d6 0xbc417b81c707ce)) (q (w 0x1ba40d082df0dca 0x22244c6400b802a 0x30bc02d812714da 0x71c1e186dd0dc2) (w 0x1aa4372801d0002 0x100c22183650872 0x24c079800b087e 0x1a3416f80150dd2))) (q (q (w 0x193417982a68017 0x26343768127188a 0x211c4a7828f14a2 0x1b74403855d003a) (w 0x71c3708a5b0002 0x86e37586e505be 0x1c9c1678465037d 0x5fc36c8307092a)) (q (w 0x8c455804918ca 0x3cc0e386e10436 0x2c37186a90dca 0x436e82df0126) (w 0x1ad2024c68d0806 0xb0c153829706b2 0x21c0f78a7100c2 0x1a340798807011a)))) (q (q (q (w 0x2c07e86a9008a 0x1b7437582df0126 0x12422083650002 0xb7c024843f17a2) (w 0x196c4ed83308093 0x1edc3068847030a 0x10ec4c28abd0fda 0x2d40c6836712aa)) (q (w 0x21e07383070612 0x39c1f384470fd9 0x2c3718049010e 0x1b8a005c6e505be) (w 0x1261c38015172a 0x2bec2dd40878dba 0x22ac63c40938a16 0x1b6437082d51132))) (q (q (w 0x1b942b38b7b0976 0x39e2e4801d07ce 0x115c0bfcab51019 0x1b9416a84671132) (w 0xc9c1f380150dc6 0x13743bf8488830b 0x2820c6c1ab0246 0x196c0c680a1886a)) (q (w 0x1b841f386a914c6 0x12ec27282510db2 0x740c286e1154e 0x16c20c2c5c9064e) (w 0x1f9c140827f11b2 0x23020c6c3e70ae6 0x101c0c68297067a 0x1bb400e83e7087e))))) (q (q (q (q (w 0x5437186eb030a 0x28fc36c4185864e 0xe920dfc099013e 0x1b5c0df8abb05d6) (w 0x5437183270dca 0x61436e86eb070e 0x71e450801c830b 0x94410888271059)) (q (w 0x1424153421b8b92 0x20c433889d9078a 0x2554440836506ce 0x39c2e4856512fa) (w 0xf9c1ce86a90b52 0x1f4c0c640e78dca 0x5437186ed1182 0x2a9c2b086e0831b))) (q (q (w 0x1b5c523818d01ce 0x39e0c28a5b0dd6 0x61e18f842b030d 0x6361e88433054d) (w 0x1b8c17281bf074d 0x6fe201801d002a 0x1b72110c3e1087d 0x1baa0dfc0e7037e)) (q (w 0x3cc067422587ce 0x22042e48671149a 0x1aa447686ed0dae 0x1702120c6dd017e) (w 0xabc487888b0b06 0x94410882a3087e 0x90436c86a90dae 0x172456a4241854e)))) (q (q (q (w 0x70c0798a0484a3 0x307c11486710376 0xa5c28c86d90aa6 0x94410d85b9149a) (w 0x1aa437285090b92 0x6ec445843e8377 0x6fc0c28241003a 0x89437580e70dba)) (q (w 0x21dc00e41858d1a 0x6fe145801c8377 0x72090c1210039 0x88c00e4117822e) (w 0x86e113801c8387 0x72111c7730039 0x8a400e42258eea 0x8a6115801c844f))) (q (q (w 0x7208dc11b0039 0x84400e422b849e 0x84e109801c8423 0x72120c2850039) (w 0x47400e424f850e 0x48e091801c823b 0x72093c1270039 0xa3400e4253851e)) (q (w 0x9663e4801c84ab 0x7213ac87d0039 0x21c400e42779112 0xa1e3fd801c850b) (w 0x72145c9130039 0x23f400e428d921a 0xa8e47f801c851f 0x72157c94f0039))))))) (q (q (q (q (q (q (w 0x285c00e42e1944a 0xbd64c6801c85d7 0x72192c8490039 0x274400e4329949a) (w 0xcc63ee801c865f 0x7219ec92b0039 0x254c00e435991d6 0xd7642b801c86b7)) (q (w 0x721bbcaf50039 0x2cdc00e437f9002 0xe96585801c8723 0x721d3cb750039) (w 0x181400e43a98ac2 0xeb63dc801c8757 0x721e5c5ed0039 0x99c00e43cf8c42))) (q (q (w 0x4b6096801c84cf 0x72132c2650039 0x30e400e43d78d9a 0x10165bd801c87bf) (w 0x72204c5990039 0x2a7c00e441d9712 0x109e388801c884b 0x7210ac2150039)) (q (w 0x21ac00e442d9442 0x69e0d3801c886f 0x721a2c3450039 0x33c00e42b5856a) (w 0x16c41fe8778803b 0x270418440cf8ae6 0x29433043fd9662 0xcd4244443b8156)))) (q (q (q (w 0x89a19ac4e50a7e 0x233c1e5443d84fa 0x904113444784ee 0xa8c242444f8426) (w 0x98613f82608547 0x7600e80ed04ed 0x4c4025c04b0bc9 0x106c1f883d481db)) (q (w 0x115607a8ba08837 0x11e6119854912d1 0x11f62c1842b0b71 0x10c4029896f130d) (w 0x941a9828104fe 0xb0a24ec779125e 0xe5429044a192de 0x11e609b84788947))) (q (q (w 0x11e414b88731385 0x12c60d186a08957 0xede1db84450775 0x111616a89eb0f49) (w 0x5ba259ca4f0a25 0xfc50d416f808e 0x139c0918488807f 0x12e653d8488896b)) (q (w 0x132e2cd8c11050d 0x6ac44887990ce1 0x35415f44d18d52 0x137e2e68ad081ab) (w 0xf2a270c7e70dd9 0x84413b82270246 0x6fc090822689d7 0x13be09182268243))))) (q (q (q (q (w 0x1f4a110c4070441 0x26cc2f18a4f0bb6 0x137463a86570cb2 0xa8443744f18b1e) (w 0x14362e78aaa89ff 0x39e54380e70dbd 0x12ec0c282f90dbd 0x128c3bc86e91182)) (q (w 0x16a436e81530002 0x14461c08c1a8a1f 0x1794035802d0b45 0x22443c884cf0c1a) (w 0xa8437285110ce2 0xeda288c4230536 0xc9c5c985df070a 0x1b94306806b0d1a))) (q (q (w 0x1a321c2c6eb0ae6 0x108c288838509a2 0xa6c15082970dd6 0xe162d488c1015e) (w 0x13ec1c289550dbd 0x11bc375877914ce 0x3cc0aa43858a1e 0x7940a888650ce2)) (q (w 0x23640d58a2f03b6 0x25644cf84e30d52 0x11041b2868d1756 0x230414b80af04d6) (w 0xe14286850f0b52 0x76e1298b8c82ab 0x5540fbc1f70585 0x2eac34681db11b2)))) (q (q (q (w 0xe144cf84e312b2 0x312455c853a82ab 0x2bc12683bb0082 0xa5c46084f90846) (w 0x15442b885b30b5e 0x1b7c2e98a8d1782 0x143c1c284e302aa 0x13c2020c5a90916)) (q (w 0x207c094825f0372 0x15cc3bc8ae307ce 0x1bb458f841482ab 0x10843fa41db8082) (w 0x97e35481530b8e 0xdec22f80f50d19 0xe3444d426b8842 0x117c05b8365054e))) (q (q (w 0x1a341ea80f5113e 0x283a135c26b0842 0x9aa1c2c7b71222 0x76c36f826b8b9a) (w 0x1bb21dbc0410dda 0x21c36c426b84d6 0x1b7400086e900f2 0x1bb40ed86df076e)) (q (w 0xe3405340418082 0xa2449340878b06 0x11043468a6d03d2 0x21944ab8671087e) (w 0x1bb435486e50dbe 0x55c0f083d683b7 0x12bc19c85d31402 0x3cc0ed41e188d6)))))) (q (q (q (q (q (w 0x1b7c43286710d1a 0xb6c193833903c2 0x27d4167801f0042 0x1aa458f84e31886) (w 0x10437184af08d6 0x1de400188c083b7 0x1c1415341e18b52 0x12bc28187f30b9a)) (q (w 0x1ba400086dd18ba 0x78437643b7802a 0x1bac4aa86df076e 0x10602086e303b6) (w 0x298c0edc34b00d5 0x25f40f0ca5b157a 0x230449743b787ce 0x1bac28183d58dda))) (q (q (w 0x1bb220ac00309f2 0x1fe40f859100fe 0x78c03f84d7084d 0x10542538003101e) (w 0xf9c23580410806 0x140c376407f8dd6 0x841e18c2e882b 0x100c35484810906)) (q (w 0x5421c804108d6 0x6a203fc07f09c6 0x11062358689102e 0xaa2053c553014d) (w 0x794053855b07b2 0x1a34220815903c6 0x139c27282a7071a 0x1b7c02084030d52)))) (q (q (q (w 0x12941788bd700fe 0x702053c46b094e 0x120c01083ed0006 0x8623580a70902) (w 0x269a053c5a907a9 0x97c3768add0ae2 0x13e403f86df0db2 0x29a03fc0030042)) (q (w 0x1bac001802109f2 0x12bc010841500fe 0x1fe312821e8043 0xef4468841905f5) (w 0x16940e782c0814f 0x1bac2b886fd09c6 0x13f4150892f0b62 0x39a0e0c0210dc6))) (q (q (w 0x27842d240e78a1a 0x97e2d88571039f 0xa5c46083c30d01 0x10e437185a904be) (w 0xb441b6830484bf 0xf0c00583b28553 0x100c2a884390dd2 0x100c12f85ad039e)) (q (w 0x138c01080e70082 0x73e129868c81cf 0x39e07386df163a 0x207c0dc8a5b1365) (w 0x101c20683e715c6 0xba4423425f8ae6 0xb0640f84dd0b46 0x2b7424b813f0611))))) (q (q (q (q (w 0x244446c834f0696 0x17f416083eb078e 0x98430188790cb6 0x4fe2b9827f0502) (w 0x26cc31a835300f5 0x1e7c1cc8a5c80f7 0x4fc48d87e707d6 0x70407386eb04be)) (q (w 0xe74020846f0dca 0x111a010c0210dc6 0x1a340798635039a 0x20c41e68bf71746) (w 0x261437686a90dca 0x19c439486eb07ce 0x11bc37583e71102 0x2c7c010839d0082))) (q (q (w 0x1bb2020c0210dda 0x1baa073c021163e 0x1041b380e712fa 0x1b7c010826a8083) (w 0x1060d080218082 0x1b7402080490dd1 0x12ec17c40498042 0x61436f80490db2)) (q (w 0x840a980410dd2 0x5418f80a68043 0x462e86dc8083 0xfdc1f882a70dd2) (w 0x15645cf40498042 0x32c05e82b70256 0x1d407480ef06c6 0x1124226841f015a)))) (q (q (q (w 0x9f43b284e080eb 0x154c10982f50352 0x193414681270446 0x96c1578075014f) (w 0xfdc1f882a70d52 0x841ee83f90dd6 0x1d637480010dba 0x1bb42b885150b71)) (q (w 0x9f413b87e70b2a 0x48c06640cb8d52 0x4fe27e892e81cf 0xeea0e0c4cf0c16) (w 0x179212fc38f0152 0x70412f864d0046 0x39c37685731746 0x1d406582f5024e))) (q (q (w 0x1b7420f86a90dca 0x12437189850002 0xfdc1f882a70dd2 0x112c1ee83f90dd6) (w 0xabc32640498042 0xbcc06582f5024e 0x1b7420f844b0092 0xfc415386e90002)) (q (w 0x1a341fc86eb07ee 0x2d2a024c02107ba 0x165437685710a2a 0x9f413b81bf0fce) (w 0x2efc326812705ea 0x1d601083dd0d52 0x1d412d82af014d 0x2ba401083dd0d52))))))))) (q (q (q (q (q (q (q (q (w 0x436e841f0092 0xfdc1f882a70dd2 0x8434683f90dd6 0x107c1de8ae88093) (w 0xcf41ae8bfe80eb 0x1b740bc86d90032 0xfc415386a900ea 0x54371802107ee)) (q (w 0x64146808880eb 0x1d603a80150422 0x1b7403a81790db1 0x1a3402480150dc6) (w 0x13c2024c049150e 0x207c0dc827f0e52 0xf7423786e50fce 0x1d602486df0042))) (q (q (w 0x183436c81cd09d5 0x26144aa806b076e 0x110c1b3836d157a 0x162c1ff80750dda) (w 0xf7423786a90dca 0x1d602486df0042 0x49c113800b1859 0xabc0c68ae90c9a)) (q (w 0x94c25186dd0786 0xa9c02486df0dd2 0x8434683f307f6 0x18c2005c0750dd6) (w 0x1d4375800b039e 0x1fa010c12d0017 0xa4405040498c2e 0xa9a03ac5c50d52)))) (q (q (q (w 0x310403a87c5100e 0x297462740758b8a 0xa0408985f50c2a 0xf9c5a389b90f4a) (w 0x1b944ab80750dd6 0x1d600586e105aa 0x136c3d289570b6d 0xf9c40f8c7509b2)) (q (w 0x1b8416a86e50dd6 0xa42ec407f8016 0x27dc15485f50616 0x150454a85a48113) (w 0x6e464040a78ae2 0x15040f4821e8197 0x185c5aa84770c4a 0x2032073c3e5132e))) (q (q (w 0x31d423989970112 0x31c2044c9571022 0x2241ee80e7014e 0x122044c9570b16) (w 0xf94073cc7103d2 0x2d5423b899d0a82 0x6dc044412d92ae 0x273c2a080e68113)) (q (w 0x22423d8a310f4a 0x1b944ab8253025a 0x2c37082d5073a 0x1d603a86ed00fe) (w 0x12b41dd823f04b5 0x15441538507083e 0x20a41d3835907ae 0xfe4198825305be))))) (q (q (q (q (w 0x27dc37583050ba6 0xb5435480151372 0x1d436f800b0dc2 0x43c1d5407f864e) (w 0x136419986eb0f4a 0x2c37082d5139a 0x1fc37180750dbe 0x276c2f2845280ff)) (q (w 0x17dc14140898f22 0x84089849b0dd6 0x1fc03a86df0dca 0x28c40db84670d7e) (w 0x2c37082d5139a 0x151c1c4817e8043 0xc2c1a48a9081cf 0x6dc073802b025b))) (q (q (w 0x1b942a38b4f08ee 0x1fc00586e105aa 0x1b8416a831481cf 0x654015417f8016) (w 0xeac375817f0a82 0x1b8403a86df021e 0x15040ca417f8016 0xc4c2fd880d0226)) (q (w 0x1bac181817f025a 0xb54372810f0756 0x1b8403f80750dbe 0xb43c8417f8016) (w 0x21ec200862705de 0x174c12985a6831b 0x70603e82c48373 0xdcc0e0818d1521)))) (q (q (q (w 0x185c313863d043e 0x2e7a0c6c30310f6 0x1e3c2df84ad0486 0x1bb421085cd0a06) (w 0x1bb20e0c2df1382 0xda4598867109a6 0x11140c681c1060a 0x119426b81b90dd6)) (q (w 0xf740bf847b08fe 0xe7437280e70736 0x1b7c00586e105aa 0x84371807f00ea) (w 0xc4c3008b428043 0x15cc207841111c2 0x23e436c80790dda 0x1b94172821d0742))) (q (q (w 0x1b8c23383870946 0x1b7400086e9002a 0x2e00586e10042 0x1b7c0c281a10dd1) (w 0x1a3401081530016 0x1b2c00a8bd48017 0x1d65d6874a8043 0x2dda03cc0ed0c15)) (q (w 0x100c0be407f841e 0x11b405380e50f62 0xf0416a81a307f2 0x174c03f892d047a) (w 0x171c2148ac280ff 0xafc14b829f0e72 0x9f41ca86b9050e 0x64c3fa407f80fe)))))) (q (q (q (q (q (w 0x174439c88150852 0xbc54840e78d72 0x20cc5764027804e 0x2c11e83a3002a) (w 0xa6403c402f80fe 0x5940964079853a 0x1fc1d1800a81db 0x54e03f800b1146)) (q (w 0x2c02b80550e49 0x2c40a8893882fb 0x5fe1e7800a82a3 0x17620c2c3dd0205) (w 0xe5439c41a18136 0x70600087068373 0x16820e7c0010e55 0x12ec2e784830a9e))) (q (q (w 0xdd426541e989c6 0x7a425d850d0326 0x157401786b909c6 0x12ec01741e982be) (w 0x1574017421d8aba 0x55c51d8c0e805f 0x7a41ba84cb11e6 0xbc271850d0326)) (q (w 0x8742e786b90b52 0xbe073801502be 0xbc005826700fd 0x173c16b402f8b9e) (w 0xe8a03fc02f0e0e 0x2dc4005807f0976 0x28a017c02f0e0e 0x12ec13d407f805a)))) (q (q (q (w 0x208a073c02f0e56 0x39c017c5cf005e 0x55e0878a3281cf 0x39c00584c1005d) (w 0x26d42318a18805f 0xbc2e98a8f0afe 0x39c1fc869481cf 0x39c07a869481cf)) (q (w 0x35427f826081cf 0x1ccc110862f0626 0x64400540d58ae6 0x5ce5c981728323) (w 0x10fa08ec11d0015 0x128a0c9ca5b1062 0x2a741e5416782ce 0x2a0f4c8c90722))) (q (q (w 0x4bc3c5421d8d86 0x27c25284a705be 0x8e416f80368443 0x884511829717c6) (w 0x20d201bc503013e 0xc2110c5bb17e2 0xd4c21840318866 0xf441a08a188487)) (q (w 0x97e00a872e84b7 0x99e33c80010d05 0x104a135c0af0449 0xb246014283861e) (w 0x1eac4a0825a8523 0x231c3d085c505c2 0x12b212dc2eb1632 0x141417883bb047e))))) (q (q (q (q (w 0x15f415642a7883e 0xfec1f9830c8553 0xb6c62582c6855b 0xb0618187f6856f) (w 0xb04175c68b0da1 0x287c183834905d2 0x19a402982db064e 0xadc25e84af0016)) (q (w 0xb7416382cf0c7e 0xb1e21e888c856f 0x42c177c43d168d 0xbce34586528217) (w 0x19aa17ac0970ca9 0x4c08042f984f6 0xbce00882f28203 0xc2186c0af0875))) (q (q (w 0x173405b40318846 0xc5630884a2816f 0x242066c5cd0199 0x131c31a4091800e) (w 0xcce27e8720863f 0x26ca19ec4c90fdd 0x1dec2514341898e 0xad600882b48693)) (q (w 0x721a7c3e70801 0x1674265401d81e6 0xd762338c2a86b3 0x2a1b1c4c10015) (w 0x45c00542038406 0xda625f800a822f 0x2a1c4c4bd0015 0x81c005438f896e)))) (q (q (q (w 0x7fe0ff800a840f 0x2a0fec1fd0015 0x15c005417582ea 0x15602a800a80af) (w 0x2a08dc11b0015 0x514005422b8456 0x51e0a3800a828b 0x2a0a4c1490015)) (q (w 0x534005414f829e 0x46608c800a829b 0x2a08fc11f0015 0x52c005417b82f6) (w 0x83e107800a8297 0x2a0c4c1890015 0x62c005418f831e 0x5660af81588017))) (q (q (w 0x1620adc15f02b5 0x24f44cf405982be 0x25bc4d8861d0132 0xa7c40282bf03ee) (w 0xc8c5f582cb0592 0x194c1798317063a 0xc8c5f582f50c7e 0x194c1798317063a)) (q (w 0xb0c64382be82bf 0xc8c1488bea8317 0xbcc1658317063a 0xa460af86670ca6) (w 0xc3413d822b0bc1 0xe5414884030062 0xc741918beb0ab6 0x107432a8211062e))))))) (q (q (q (q (q (q (w 0xb2c166815f0cce 0x300a148c65305e6 0xbd6333830d09ee 0x138c24084bb02be) (w 0xb2415b82cd0522 0xc8c5f583950596 0x194c1798317063a 0x100c0aa803082bf)) (q (w 0x259c32a80dd02ab 0x19a40af83170c7e 0xa444ca86668523 0x1952148c2cb0592) (w 0x117c05083dd103e 0x3dc26b852709ce 0x43c33b84870702 0x21fc519842303f2))) (q (q (w 0xa4415b82cd0786 0x4dc25d815f08de 0x199c1c484af0cd2 0x10d40aa86548523) (w 0xb2431f82911806 0x57c23783170596 0xb342f88a3282ab 0xb2c16482f5056e)) (q (w 0xa462ae8155073a 0x564601840314cd 0x129432a84f903ce 0x57c16688590952) (w 0xbce0aa82cb0592 0xa4617982910cd1 0xa44179c11d0909 0xa460aa82b7059a)))) (q (q (q (w 0x55415b82cd05e5 0x199c12b865485eb 0x57c31f82d70142 0x195440f815e8733) (w 0xf9c53b83990b92 0x2ee426b81c505ea 0x1c945438481090a 0x57c15b82cd0522)) (q (w 0x55418e8323062e 0x17ec13d811282ab 0x2d1c18984450196 0x32e23783031372) (w 0x193a148c1e302b1 0xe2417942f58752 0xc760838484862f 0x140c3e082c90949))) (q (q (w 0xc8e1c78655059a 0x193c48288e71245 0x199c1088019154a 0x19a417285d51066) (w 0x5e43334399802a 0x17541cc836305ae 0x19521ccc0150cd2 0x10dc591866711da)) (q (w 0xefc3358363041e 0x10da1d0c399073a 0x2d04333864f0976 0x19a41df83a11066) (w 0x19ac1f3839d002a 0xe66392815f0732 0xe8632783a90cd5 0xd8c107831715d6))))) (q (q (q (q (w 0x198416682b702be 0xc721d5c7250732 0xb3415b81550976 0xc761cc86610e4a) (w 0x1c9400c8b5105f1 0xc741d583990cc2 0xb7c1de87d085f3 0x198413d866b1246)) (q (w 0x4dc18e864f0732 0x5433482f90cce 0x14c05a83ab0e4a 0x140c4d042f98756) (w 0xa7c32a85cd0b7e 0xa5c05a80990846 0x44c5a7864e863b 0x17942fc8a11062e))) (q (q (w 0x8cc13f82810a92 0xadc31f82c3057e 0x8e404d815f059a 0x2a443274113863a) (w 0x129c16f84af0733 0xe621d5c2cd095a 0x19a409b848f062e 0xadc49784f90756)) (q (w 0x4bc18e815f059a 0xb541d7431d8226 0x4dc09e83170c9e 0xe6608982cd056e) (w 0x12b42df831b0591 0x10841cc86690a06 0xb3418e86550b9a 0xafa089c113025e)))) (q (q (q (w 0x93414b831b887a 0xeec16581070212 0x44c33382110846 0x8ac08688528213) (w 0xb2454889450c9e 0x2d404c810905be 0x4260af81130cce 0x9aa089c98b0c1d)) (q (w 0x65408982c3052e 0x57c31f857313c6 0xadc16683170c9e 0x3fc32a426b8456) (w 0x13c108822b04d6 0x18ba07fc10900a6 0x182c541845705c6 0x26142338a810f3a))) (q (q (w 0xf7433484f9157a 0x17344ea83230a76 0x724327863f0b52 0xe0402280f7011e) (w 0x162c0278677040e 0x424029831702be 0x44a047c2b7059a 0x15cc40289e3032a)) (q (w 0x3fc333808f0caa 0x193c027815f0c7e 0xb340848053062e 0x2cd40aa408f856e) (w 0xd2c48d805c81ef 0xc5c17a405d8886 0x19ac0af82cd056e 0x3dc13d40ff811e)))))) (q (q (q (q (q (w 0x23c335839d01fe 0x41c086810a81ef 0x3dc115827b02aa 0x23c335815f073a) (w 0x3dc2ae8b5e81ef 0x211c3f640ff85f2 0xc8a083c35d1502 0x193c08386690282)) (q (w 0xadc31f80ff062e 0x3dc33383e7059a 0x3de0af808f0cd6 0x3dc0af808f0741) (w 0x9f402e843e81ff 0x3dc07f815513ce 0x57c047866b07ce 0x198400082f881ef))) (q (q (w 0x258433240f781ee 0xb9433f83930716 0x81c07c891e81ff 0x24543a8410980b6) (w 0x80c08c800a8217 0x8443e189f2821b 0xd8426a41418e2a 0x5560578b170566)) (q (w 0x12942568159071d 0x57e56685030a9e 0x50a090c5530241 0x37c28c80e1037e) (w 0x3861c4853881bf 0x50e3af80150ea9 0x72610181ff0351 0x4c007800905f1)))) (q (q (q (w 0x157422e88e30082 0x56a135c3bd0baa 0x155c3c042b780da 0x2641258249052e) (w 0x552164c14d14de 0xa5c20b4155886a 0xb3610381908597 0x37606e84030475)) (q (w 0x1e8c10c814b05f1 0xd8c59142198f4e 0x2f403982f885eb 0x1ce07580ef0176) (w 0x63a05dc11d06fd 0x1e3205ec14d071e 0x3ae1c78503029a 0x7d45088a3d1495))) (q (q (w 0x4dc4dd873c831f 0xd8c27a42f9825e 0x9140de8188863b 0xb3602b82cc837b) (w 0x311a09fc2a1027d 0x16c43ce8a670e9a 0xd862b9846711b2 0xeea1aac3551739)) (q (w 0xcdc049437f94f2 0x13a4154859f050e 0x1af404b40938afa 0x1262154c74503be) (w 0x1afc55842fb85f6 0xcde2338b551462 0xd40d481170321 0xd541bf4035828e))))) (q (q (q (q (w 0xe3c0a487e086ab 0xe2e09b880a86ff 0x240078013011d 0x7221ccc3f507de) (w 0xe8629a853b1622 0x109a1d5ca091099 0x14fa1d7c4e30006 0xede1c484e70406)) (q (w 0x1a141c6804f1135 0xd941bd838117a6 0xac18543cd86ea 0x6dc19b89f7143e) (w 0x24dc3d28811145a 0x474244402b8ea2 0xcfc07f43cf8712 0xb943f58a830612))) (q (q (w 0x5c41c940ff88ce 0x240a0b8c9230f3a 0xcfe28189cb1056 0x13cc09282d91265) (w 0xd601a8188824b 0x4c007800901ed 0x2e7a007c3750013 0x1e3c0af84ad007a)) (q (w 0x1084566854f0a06 0xdec276853a8027 0x4c178800902bf 0xade03782b68027) (w 0x85216cc11704e9 0x2c6115814b0162 0x52e115825505b1 0xeca10ac22b06b5)))) (q (q (q (w 0x16fc2a88af91512 0x255c19b42d98b7a 0x17141c482a48727 0xece16a8392854b) (w 0xf4626b82cf079d 0x61c1eac0930011 0x162c17585c51882 0x296c1d981ea87af)) (q (w 0x162c1eb872f054a 0x7ae000855d0786 0x1c2a152c2150e29 0x115c1818bf707a2) (w 0x1ca400082d31062 0xf9c221843f0696 0xa9615285a9042a 0x19bc167846505e5))) (q (q (w 0x5ec0f643b394ea 0x7a428c850b00de 0x81c07984b50352 0x2ed416782a3089e) (w 0x275c2218c7906ca 0xbac1c4811d0766 0x1a8c52d88ab14c6 0x24dc1c9417b8ec6)) (q (w 0x1d6c52d817b0ea2 0x298c100819282f7 0x2af439489810002 0xf9c221843f0696) (w 0x146428d85c083db 0xf3c25a854f0142 0x8061c4843505e6 0x16a415281ed02f5)))))))) (q (q (q (q (q (q (w 0x5fc22b872c82f7 0x1740e0819304fa 0x25f41f381ed0696 0x5ec045873112aa) (w 0x1762d4800103d6 0x5ee00082150e55 0x1afc5dc84651171 0x82c3fc417f868e)) (q (w 0x261455e82c70276 0x22ac531831307d6 0xb3c0bf82cf0606 0x1af41c4811d0402) (w 0x1cac39f817b0e12 0x1afc0d2417b8002 0x115c2338b55169e 0x5ec39d82d51372))) (q (q (w 0xf0c0c383d70e8a 0x1cfc39e80010e56 0x22a02ec55d00ba 0x5fe0e0817b912a) (w 0x64e3fa88150731 0x69617580970e29 0x173426f87710011 0x2754044868483d7)) (q (w 0x1d4449b83dd1462 0x10841e683b70056 0x173417580a10356 0x17417580970eb6) (w 0x7b603880088057 0x2427680670395 0x24c42de81170b06 0x19e21085cd09be)))) (q (q (q (w 0xcd400483751625 0x8562e68389023a 0x80c273849f0401 0xba463c42a5822e) (w 0x2d5435f858f02e2 0x19a0b8c9b908ce 0x80c210832916a6 0x19e02e85cd0142)) (q (w 0x275451880890cd9 0x165434c83dd05aa 0x16f43b88571042a 0x19c34d8b530b9a) (w 0x173405081ab0406 0x19e015805d0842 0x2da044c5090205 0x241ba8509030a))) (q (q (w 0x173407a8455010e 0xb540b841038842 0x1d4081869b0d32 0x9fc0508203054a) (w 0x16a4033827d0502 0xae015805d0b9a 0x44003800d011d 0x54a015c05d0056)) (q (w 0xdd40da406781ce 0x11544f8846107e2 0x12c421485cd01ea 0x1742ae802b0782) (w 0x10842e681928057 0x1d62738c0680bb 0x120c047c557044d 0xcc20c2c4d702e3))))) (q (q (q (q (w 0x3407b41938afa 0x12e2003c011000e 0x22006c88d059e 0x9f40c240118856) (w 0x6d61378b1e830b 0x3074152c37b0011 0x1084566854f067e 0x2142163c7f30b9a)) (q (w 0x22175c46b023a 0x31042e2809308fa 0x46c166868485e7 0x3ac49b89af14e6) (w 0x1d1438a822b0006 0x84c10d40eb871e 0x69c08e837f0352 0x32a166c00708d6))) (q (q (w 0x21b4385844306ce 0xb4c3848a5905d6 0x46c0de82748197 0x53463d80b10646) (w 0x3ac06582110456 0x16a4281838f05e6 0x32e1ce802b000e 0xb0a075c2130385)) (q (w 0x18bc4ba8a3d00fa 0x1f61b7836b0626 0x11ac0d3837f0795 0x255c53a8312837b) (w 0x1d8c5318a5b126e 0x140c17986a3037a 0xdfc2a78468837b 0xb0c41b82ca84eb)))) (q (q (q (w 0x14e40f7820303fe 0xd2c4188bf709ae 0x10fc39483650806 0xe3c28185a912fa) (w 0xe74165c3e702ee 0x1c0de850305e6 0x22065c02b0196 0x37c1dc8b1505e2)) (q (w 0x4840e5841709da 0x9dc08b820300c6 0x10d413a83cb01a2 0xac2ae83c30d2e) (w 0x912065c0cb000e 0x8ac0dec14d0566 0x99404542eb8422 0xac065800704cb))) (q (q (w 0x162c00082ca8607 0xb2e181802b000e 0x1c2432f8403006d 0xe3c165872b05d6) (w 0x1b3a01bc02b0196 0xbdc0a78055015a 0x173440a83d48197 0x8540ba82cc829f)) (q (w 0x8820bac7f31376 0x241bd833f0b9a 0x17340a78175105e 0x1c281838f0fe6) (w 0xae01b802b029f 0xfc2e0835f05f5 0xed41dc85510ab2 0xfe0f2815a806f)))))) (q (q (q (q (q (w 0x89a0adcc6b10fd 0x6fc27742159242 0x21fc0978c4c8443 0xb365f9875a8597) (w 0x64a175c21310b5 0xb416041938b8e 0xb5405a8a91025a 0x27b42f2402d80a6)) (q (w 0x4dc43f82c1831e 0xc0e1e1803685f7 0x68405985f50575 0x10bc05f801c8167) (w 0xe601c803e8343 0x45201fc1830115 0x5a402381b30aee 0x844626812f02da))) (q (q (w 0x9f44cd808b0e2a 0x128c13d82c508de 0x25c3a241838056 0x128c00381830e56) (w 0x66619c81988307 0x1ac0ea85fb08e1 0xa04394834b0336 0xb144be895508de)) (q (w 0xf9c4c282d304f6 0x60c01585a90002 0x4165872a8307 0xac0c187090422) (w 0x7564ef87628307 0x26a462080930021 0x309c30e40118b8a 0x4413d82c5052a)))) (q (q (q (w 0xac14b800703aa 0xe740c1829d0532 0x10e0218b988127 0x1ca421f81db0885) (w 0xa7414c81d58c1a 0x76e2c583e702ee 0x9ec162846f0502 0xac0c18093073a)) (q (w 0x180c28080428127 0xb12021c29d0532 0x4dc0b480430366 0x16a4251803f0e62) (w 0x24c0c1802b052e 0x10e237827a807f 0xf9c55e800103b6 0xfe0158183007e))) (q (q (w 0x128c3a280110e55 0x251c39e4093800e 0x15042e0841709f2 0xfac18f41b38ae2) (w 0x1e20edc5950b26 0x60c015803f0e7e 0x6dc17c816880f3 0x6cc0ca85930e76)) (q (w 0xac000872b086a 0xfc03c80930502 0x2afa01fc2970306 0x1e62a98125135e) (w 0x1e4085812f0281 0x13e428180090eb6 0x1c5441685bf0b06 0x1c45684210b7a))))) (w 0xa5c26f802b0b9a 0x79807e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991319),(1,15504023735),(3,163),(4,14631420108),(5,8560081975006121230376),(6,8560320664684242632764),(7,123709689569484),(8,1148557007630352546),(9,348491517697192112757312915559641983074477),(10,2040039),(11,7674638256168252850309),(12,16711622839),(14,9408839365780126777489),(15,1613965),(16,981897982155620454),(18,4686036002956609306684),(19,6778314759),(21,17113751592),(22,563008234316202025),(23,139104932773974),(24,122609976574048),(26,574460400068223070640175898664),(27,42374172972746025171574599108940718230),(28,126455045546025),(29,31133455849312945391190022),(31,1148541058402476080),(32,136904298946775),(33,55531847467049),(36,262474119257702078143942721604),(37,222654326186022),(38,2751643665),(42,79723788034088),(43,79723788017704),(44,75325540171817),(46,1148557008301645986),(51,1139534415144861751),(52,131406874075174),(53,123315045764147144525709356),(57,4503165401215386987791949969260664),(58,8560320686677697003652),(59,139104864895063),(60,77076953658897183470436400),(61,2576135922632550353235091686539308),(62,32040113293506473158344721),(63,47283765166103),(64,8707709976289488240677),(65,9335043405928150999180),(66,6494042131851214160008),(67,1148541614736203933),(68,633902377326406364619038761052),(69,16913186940),(71,15235252388),(72,7674683292164526555269),(75,140204712845474),(78,12349530262),(80,1153061706769203362),(81,47282624061446),(83,9335043396577402855492),(88,118209782013992),(89,450390202058588183),(91,1148541614803247264),(93,125906430910504),(94,8523224525002375233576),(96,1148538315999994006),(97,138004615110748),(98,116010960257179),(100,547235391754325861582085693575),(101,1040449721154461736),(102,9408852905717812002978),(103,314474552821491685660534865982),(104,9408879927867479441540),(106,4686036002956273893393),(108,53332421566534),(109,1004423675800428684),(110,534855081420025464646959177766),(111,9408699754191678267525),(112,8781713154505847472168),(114,139652339056761),(115,1139536614907363414),(117,103366643876004),(118,3726598124646575710245),(123,9798992004),(126,15436669071),(127,4649142513159855857718),(128,119860929085644),(129,9408852905717342118013),(130,38085258972476226283339822),(131,68726389776476),(132,8301741978034516303912),(134,8560320669634796781608),(137,314473646126955815360006520848),(138,160535408902181),(139,11611185192),(140,125905692565544),(141,11074052136),(142,15369281576),(143,125905155432488),(144,138000320405637),(145,15369347237),(147,15369281669),(148,563017030140936269),(149,12617973938),(150,55530639360008),(152,3910970982644335321127),(153,140204444524760),(154,138555177050236),(157,3911173646277572657191),(159,69827377815599),(161,8053940326),(162,100617059360808),(163,96218475716648),(164,127005338427432),(165,139100503253032),(166,127005875298344),(167,140203236532264),(168,968374537145409671),(169,1139536065151549495),(170,9408807852129016610960),(171,90716621955113),(172,819750800901324841),(173,311992928758686608703535546409),(174,1035927981531652230),(175,9445804946159421489325),(179,6510272580),(183,26391030824967),(184,1062977070777729188),(185,2535603289866268373720951127654444),(186,1148544913942257704),(187,16912310364),(188,6912925751),(189,1148541614400397436),(190,9150242665829321605160),(191,9408852905164096348214),(192,9335065933273747808416),(194,1044961018638082109),(195,1148544363515281623),(196,8560118009300832780328),(197,58278277472278),(198,170158797800469254345060461718846252286012),(199,14905446623357677412390),(200,8560118009300698333224),(201,140204712927389),(202,68727664844845),(203,68727664648261),(204,8781695140108546187440),(205,38085074311363111413989420),(208,1148538312375640209),(209,14362574969),(210,1148536114694291510),(211,15504023725),(212,102266259734690),(214,1035927981531652233),(216,571990141984759834),(217,631417128072652479714986221609),(218,140204712976613),(220,139654957023358),(221,16711647415),(222,9408879910273146044456),(223,12684992669),(224,117659958976566),(225,103366442500260),(227,136901949841558),(228,102266460979240),(231,123159664599136),(232,8191322699277344890918),(233,477413450029842476),(234,309517050045350570885103599660),(236,56629546967087),(237,37783433318904098818736172),(238,126458199482470),(239,139103255052384),(240,309517050045350572536653029431),(244,77076695575638384162513032),(245,140202833707198),(246,119860458823823),(249,7674624745370176069774),(251,507949),(254,97318524297256),(255,11879702568),(256,9408870920117193818152),(257,11879686184),(259,11879456808),(260,14160797788),(263,16711622696),(264,1499315),(265,1532083),(266,8117414167029421940869),(268,77075810226492939042750504),(269,12349489316),(270,1121522215793655848),(271,12027736550504988786756),(272,125906028175517),(273,101166680875141),(274,104465954168982),(275,12617924772),(276,12617973924),(277,12416639016),(285,572008833883758630),(286,139104865665144),(288,12685107357),(289,4095636603756207259692),(295,16980091067),(296,140204444344510),(297,16980091037),(298,16980091053),(299,4686036002953455042601),(300,139100570443933),(301,9408979005957958197334),(302,138555176222816),(303,136903559790678),(304,1842040974185308206),(306,1148544912935108732),(307,136353804320784),(309,1121520017173307552),(310,9187491980684071469263),(311,139103724937437),(312,4686036002956273967145),(313,76774980719648480066453646),(314,1148544913472086056),(315,103915527094429),(316,1040449725517127830),(317,125350835830825),(321,12913153249393488019533),(322,16711606436),(323,139100905914530),(324,1139514621251829917),(325,101167352111254),(326,125906430869637),(327,124807187726500),(328,860287595594170409),(329,140203706269883),(330,77078319190838247581622311),(337,1044961020786180260),(338,123709689569486),(339,571996610760657136103563141303),(340,140202765942880),(341,1148522920622260386),(342,9335047910076594757686),(343,14429692051),(346,9408839364680615092369),(347,1035919733248090153),(349,1315106069525348360),(350,68727664525357),(352,477411800359706662),(355,9408884439714115543202),(356,69822255308792517060386856),(358,9298194909237321531433),(361,7181353014),(363,140754200363191),(364,77380661330763833635692734),(365,13691822212),(366,15302434948),(368,1148557008100057250),(373,124259512541371),(374,1044962114592628775),(375,801730902014828612),(377,1148557009174061218),(378,140204444155944),(381,58281028935721),(382,6510272591),(383,9445881510652964102334),(385,5172628536712161275826425996697750),(390,100615448461398),(392,6241755206),(393,1837526928123871308),(394,8187994189),(395,125909249589288),(396,846777891794157636),(397,11946721342),(398,139104932528168),(399,4021840609816753848364),(400,1013431426018943109),(402,139104932700317),(404,9445881505702745489565),(405,123707273257014),(407,1153060607593250980),(409,572013784303329327),(410,9445777926760680521892),(411,4575256456572965584964),(414,4095636601008770613294),(416,4021840617514677665836),(417,572025878663061551),(418,828731057691697220),(420,69824827482167),(422,477416198808895494),(423,4612163451120616325136),(426,633896634670517785849616531606),(427,1153061709118554319),(428,76473118375285377283367074),(429,140202162454711),(430,6913040391),(432,2576175536713918192889928480145452),(433,16712015912),(436,136904835899432),(443,140204712960157),(446,8302034751047588880529),(447,127008761045032),(449,262474118076930293647676858374),(450,309517049233599238457522503724),(452,15638241320),(453,495452588020785193),(455,15638257704),(456,1148515222631456913),(458,2072663),(460,1139534415615680718),(463,3800470684180291043351),(464,5192910948734107343373345679163554),(465,125358687567913),(466,139103590686877),(467,140754468692125),(468,101163459190881),(469,9445872504003733455012),(470,1148539963522310316),(471,139104194715877),(472,4026867729),(484,3911115115426879209543),(485,1148513574035144861),(489,9445746397716004708497),(493,8412724173755464212535),(495,12349530120),(510,69827377618952),(514,140754200232119),(516,141304224768184),(523,1148555359436914878),(525,1148541614735728785),(530,127558718603437),(531,1071986469190279350),(534,16845832356),(536,4095636594410358423596),(546,68726255231012),(551,12550701213),(554,1153045214564819101),(555,8389435483),(568,10773348925400347385894),(570,13429792702690895822924),(572,463909248687333417),(588,9150593988936689303702),(590,38388006936220543440314409),(592,69823149563951),(593,1015895),(597,77380661294669605875671081),(600,16644751516),(601,8214690364031748017880198472384556),(602,127558718357677),(609,8389492795),(610,1807988108998335397897),(615,1819524075560099884),(622,1639370194458083372),(623,140202833731774),(652,140200551743650),(654,27179540503),(657,9150598491985956544632),(663,69827377856572),(664,56630687809591),(708,9372081020809457844379),(725,37782842991583387470888983),(754,3317766),(755,3350534),(759,3186971),(761,3350811),(763,3252517),(765,3350821),(768,3350823),(772,1116993323036344440),(773,1819512527466643500),(774,1842030525603495980),(780,828762948696924326),(781,140203236532407),(782,4575269945379467411500),(788,3285319),(791,1824016129241759820),(792,139104932896956),(793,1783483732595425356),(795,3318111),(796,139654620758103),(797,32040076400018327283007504),(801,37480611550193828399530060),(803,1044962115666501687),(847,477431043759636535),(861,53332488675383),(863,56631426146372),(888,27179802647),(894,67627347927078),(911,139653278580805),(913,9150620954450769625110),(915,67103315912816914985099409),(916,8389402701),(944,69825297080375),(948,68726255525975),(956,69827377741886),(967,1153061708313116883),(968,180241),(975,32040076422541273759072332),(978,6778748964),(980,76774980719650129333895310),(982,136349106503689),(983,6789226047682825166935),(984,69827176415287),(986,1153060608197492924),(987,32039854985043497118449708),(989,3911173646277572706348),(994,1153060606586618013),(999,129757876101284),(1005,83017289097254),(1008,1044962122311000230),(1009,335894),(1011,69827377725500),(1012,69822679760934),(1016,4685950429615417294854),(1017,140203236532443),(1020,32040334496792327546519558),(1022,141303955308668),(1025,67102135271651103980306574),(1026,8523276336),(1027,139102919516317),(1038,3221561380),(1039,69827377856604),(1045,1153052362061512877),(1047,9408974512256620175567),(1048,38085074455495893823635532),(1049,56630687752233),(1051,1148555905367113890),(1053,98414813962278),(1054,5369282601),(1062,1139538264443338916),(1063,30239925518345),(1064,8560320698771720609884),(1066,130300517498972),(1070,15302434981),(1075,7449591855),(1078,125356539945014),(1084,1783483730447679532),(1087,3221561382),(1088,6510313489),(1090,572024229798330447),(1091,1139536064882180192),(1095,6778568745),(1096,8388976657),(1099,71333560125763489279221905),(1105,5838921769),(1106,5839044663),(1107,140203706245310),(1109,450567),(1110,1148557008301646014),(1114,69827377741879),(1121,572024229798355023),(1122,38387305887874955239481388),(1123,140200551833772),(1124,936844940499099784),(1136,68727664844877),(1142,69825498636343),(1143,117654522871849),(1144,68726725247027),(1147,1153060609606852796),(1149,459414446226857990),(1152,127008962560166),(1154,6912925718),(1157,138551150108828),(1160,37782842991578438326140972),(1169,56631627399206),(1171,1139540462862303355),(1172,8781650092566125265041),(1175,69827377872958),(1176,9445881505702812680354),(1185,91812442480676),(1188,1139540462862303411),(1189,495452590638030889),(1194,8389402718),(1195,6510305348),(1196,8523620443),(1198,391851654649405462),(1199,7181492262),(1201,8117414157133615865989),(1205,14831886423),(1207,69822679752751),(1208,6376087620),(1209,6778650665),(1210,27447975944),(1211,69827176439887),(1212,26642669591),(1213,9371914363979785339006),(1214,8389402704),(1216,8389484636),(1218,8389361723),(1220,1117010915222388856),(1223,184667377475059719),(1228,53330877489160),(1229,140204712960188),(1231,8523595835),(1232,633902377621617324592161013894),(1238,572013782222954537),(1242,1139534415548506272),(1243,68725651152941),(1244,8389435469),(1245,140203236565158),(1248,69827377619015),(1250,56631426277455),(1252,1135029716073300092),(1254,59380540940356),(1257,8523702366),(1259,1837526928593756238),(1264,1548350),(1265,8523849787),(1270,3691323399),(1271,1117016417612955768),(1273,968378385771675814),(1274,129757876101316),(1275,6778658893),(1277,572024229395554366),(1279,69826370822199),(1282,932341890627543180),(1283,14026309640),(1285,1153049061915754605),(1288,1819512527466668073),(1289,8389353532),(1294,9150593988936689402006),(1295,5369266217),(1299,14160724036),(1302,6174761028),(1304,56631627382820),(1306,463926292258414633),(1307,477434893056983095),(1309,1153060608197230779),(1319,14942434715138039472204),(1324,1135007168165814326),(1325,794701),(1331,69827377872990),(1334,936844940499099788),(1336,102266460979345),(1337,6510116881),(1338,6510207044),(1339,8388976681),(1343,8117504253867792375965),(1345,68726255534157),(1347,136904567431383),(1349,1148554809278390456),(1351,1153060609606852828),(1352,6778568712),(1353,55531847516237),(1379,8302034753247350751377),(1382,1153061709118496990),(1385,1153061708313141438),(1387,972895731106570390),(1388,4161085457),(1390,69827176546359),(1392,9408979014206778425398),(1394,9445881507353825247377),(1398,139103657705574),(1399,13691822215),(1400,69822679760918),(1403,999917328870793351),(1409,1148557009174143191),(1412,7563957791726800871560),(1416,1117020816129425449),(1422,1139536614907412668),(1424,1139537164662710374),(1426,126457663250599),(1431,69822679687185),(1432,69827377635407),(1433,9408978992213727133853),(1440,6778749015),(1444,1144014367420506166),(1448,136904298913976),(1450,7248601189),(1451,828762948495523990),(1453,56628540219439),(1454,76170628665970185546735740),(1455,136351858475049),(1456,56627600588807),(1457,69826370789398),(1461,572025879535558743),(1462,846779545021554828),(1468,8523210793),(1471,77380403053828803833544864),(1472,33539064520742),(1474,309517049750171132812985925678),(1481,68727664689229),(1483,37480611550193828399554638),(1488,9445746397714998100125),(1489,68727664771117),(1496,477413449425846278),(1501,1819512527600934953),(1508,1648378493358686257),(1509,10847149437785720930344),(1510,477431043759579142),(1513,1135026966690889852),(1515,1071984270166999175),(1516,1153061708313157854),(1517,463901001410486280),(1521,47833453936695),(1526,13355491369),(1530,140754602934447),(1531,8389492827),(1535,105015642783906),(1537,999917328870719671),(1538,1148544913942167758),(1541,1130507972356915350),(1542,1139540463332327612),(1547,12684615735),(1548,126458938007654),(1554,140203236565127),(1556,123315045764145496264917068),(1561,139102583701558),(1574,1148536114761842854),(1576,9187491980683735875782),(1579,1144052852273717341),(1580,1143983581094977623),(1582,127008962699471),(1583,9371981886633818906665),(1585,1144032512986611838),(1587,999917328869752873),(1590,633902377621617324592161013767),(1594,69825498677327),(1602,7674638256168252833927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x403c817b0e0d 0x9fc0ad4079807e 0xb4c01585a9058a 0x1a6a03cc0790002) (w 0x29fc34c409388aa 0x2d7c0e1812310ba 0x157418f859107ba 0x24a085c37b064e)) (q (w 0xb1413e810b1296 0x160c00482cd045a 0x13e428185530ae2 0x108449885bf0b7a) (w 0x137c2e68007115a 0x15243fc40938056 0x4dc25584930052 0x13e428181dd17b6))) (q (q (w 0x24c398842915a6 0x173414b8299053a 0xfc00080790056 0x173421089308053) (w 0x2fd41e581a280f3 0xa40d580790852 0x1c14b803f0b9a 0x309414840298586)) (q (w 0x2e4c18f403f9376 0x26401b407991e2 0x15743f183c31392 0x4438a802b0b52) (w 0x27844cd4011800e 0x4414b82b30e2a 0xf9c4c281d48023 0x2bc21a8302806f)))) (q (q (q (w 0x9f444b40938aba 0xafc27381230d2e 0x19ec04982970556 0x7d400880370e12) (w 0xac00381f903e2 0x4169802903de 0x413d401188de 0x1c2415980928217)) (q (w 0x46008802b0216 0x22c34a8b3304b5 0xda049c001000e 0x7d404980438086) (w 0x440e0872b03e2 0xa4015800105a6 0xbcc28582868023 0x1d8c0c740939336))) (q (q (w 0x24c4f685e5052a 0x9ec0158029000e 0x1a52085c0010056 0x22c13d800106ee) (w 0xac00882a90216 0x7c4021410b8002 0x26dc2c581770002 0x10e015802907ce)) (q (w 0x15142a5820d00f1 0x76c21a81b280f3 0x7d414b82990572 0x8344888078824b) (w 0xe2c23c823306a2 0x2d6c09b873f024a 0x115c317407983ea 0x63c03c89b9146a))))) (q (q (q (q (w 0x1cfc39e872b026e 0xa4000810b0086 0xda008c02b0022 0xde1f389b703e2) (w 0x440da80030e29 0x413d802a80f3 0x2203cc2a900f2 0xfc62e88a70332)) (q (w 0x7bc01584af08d6 0x8b400885030052 0xac000827b00f2 0xaa4008800704ca) (w 0xb2021c04300f3 0xc39d89b90e7e 0x10c008802b00f2 0x115c0768b84805b))) (q (q (w 0x26e40f882d50f4a 0x160c215841681db 0xfc21384e50012 0x18ba085c50318ba) (w 0x5840b2818f025a 0x58c427412585aa 0x11ec2a4818d025a 0x122c16a8125088a)) (q (w 0xf8c4dc873f0002 0x42c39d87090052 0x1e4000872b005a 0x3b4021802b0022) (w 0x1cac016810b0e76 0x403c80430e7e 0x4600880290056 0xb638a8ae10e15)))) (q (q (q (w 0x8443a882210d45 0x1c066800705c2 0xb60088421005a 0xb439680e70115) (w 0x282a016c0110002 0xe042378b551622 0x694170875b0d0a 0x17340f780070aba)) (q (w 0xb4014802b03f2 0x10b2016c0110842 0x14ec00481c5054e 0x1a14155838102be) (w 0x16fc3c7854f0e2a 0x140c3f98acd1606 0x7bc0038421005a 0xac0fc80110b9a))) (q (q (w 0xb6008817f0052 0x10e008800700b9 0x1d6c3b181370581 0xac01680290086) (w 0xca40e281c28087 0x2d7c29d86a30142 0x2c0c2a986850702 0x15740218503159a)) (q (w 0x8b42e681ef000e 0xac0fc8421005a 0x22a021c0110052 0x44000804300ce) (w 0x1fcc009402d805a 0x4e0ce85cd0a06 0x22021c1030d35 0xfdc02ec3dd0112)))))) (q (q (q (q (q (w 0xe0434883d30836 0x19e21085cd0cea 0x28c15980af18d9 0x10840008053016a) (w 0x173401681f900ce 0xac008802903de 0xb430d806680f3 0xa40f7802b03f2)) (q (w 0xbea033c0790022 0x10c03cc13712be 0xac033802d03de 0x4aa021c0110052) (w 0x135c2c9827d16be 0xbc4004837b0a76 0x15c441b81e3095a 0x4c2df854f0aa6))) (q (q (w 0x10c28187f3159a 0x17340f780070aba 0x1084014802b005a 0x4e033822d0022) (w 0x7bc5bf8ba100b9 0x3e41c0802d0b9a 0x157400982670836 0x44014802b03f2)) (q (w 0x4400981a30852 0x4e02784c48023 0xa6592803d0775 0xae08e83890015) (w 0xb6003838f058d 0xf64f180d50225 0x3cc58481ed0119 0x132456e82d28087)))) (q (q (q (w 0xde4004405d899a 0x10e1038b090086 0x200a033cc0d1099 0xde403881f30866) (w 0x22600380f3015e 0x1242046cbcd144d 0x230c27d82e30a82 0xba404683ba81db)) (q (w 0x1464039408d85be 0x1ce003805b00be 0x16d2021c0f30085 0x15a207cc40d09f6) (w 0x85c123410386d2 0x42e0038bff0352 0x26842a880291815 0xacc05782510b7a))) (q (q (w 0xa621a85c9002a 0xa92092cb210e79 0x47c00541418082 0x116413681408017) (w 0x47e1de85cb0842 0x3d422a81810011 0x3da0a0c5d30846 0x1154004415b80aa)) (q (w 0x21c07a80b70b9a 0x2160fe8084816f 0xeea0afc3e70eb5 0xe3405f80e901fa) (w 0x156401c824c817f 0x6a201cc0fd1806 0x1c14440e9800e 0x586003827681fb))))) (q (q (q (q (w 0x25a0b1c007050d 0x1c1944097800e 0x5a6003839082cb 0xf2a0bbc00717fd) (w 0x1c393417b800e 0x6060038a7082ff 0x332068c00701a1 0x1c05040cd800e)) (q (w 0x76003801c8143 0x7a20c1c00706b1 0x1c0e4418d800e 0xd600380348333) (w 0xe820cec0070401 0x1c06f41a3800e 0x68600381a081bf 0x5fa003c0070125))) (q (q (w 0xe407740938846 0x6962aa8af68073 0x21407e8b6d01d1 0xe6057803881fb) (w 0x6260c481ad0321 0x3be11f82b701dd 0x3da0d4c9ef158d 0x10c3d641ad80ae)) (q (w 0x5f402141b3808a 0xacc22a81ea836b 0xf0457241b78b9a 0x299a0e1c3810b9a) (w 0xe2400541c5867a 0x57457784888017 0xe24086811909ce 0x1d619a8074821b)))) (q (q (q (w 0x1cda08cc429036d 0x29407b402f805e 0x29610c80ab0432 0x1d6a055c05702b5) (w 0x153c426415b95da 0x10c342415d951e 0x22120dbc045009e 0x46434d41c98822)) (q (w 0x142441588c683ab 0x2bc24c41dd89be 0x7a6598883c83c7 0x13241698add0ecd) (w 0x51412241eb899a 0x506403814083db 0x1c5a0f8c0110eb9 0x1fc18341f38022))) (q (q (w 0x443b7407f816a 0x13245b5873e83fb 0x85e00887468403 0xeaa10cc0110e71) (w 0xdec007423f8712 0x9464da8008801f 0x1c5212dc0110ecd 0x108c01c42659866)) (q (w 0xbfc0ee803e8073 0x173460284af06ea 0x1d6c092869a807f 0x7760088752824b) (w 0x6e2136c17713e5 0x4435241b98022 0xa1e1f48c2884ef 0xa260cb84d91399))))))) (q (q (q (q (q (q (w 0xc12054c0a901ed 0x33a148c9c11662 0x40214ac3eb07c6 0x4dc06e410185e2) (w 0x8ac05d40dd853e 0x155c60b82268177 0xa9608e8389109a 0x7fc0a380550055)) (q (w 0x51e107821c80ab 0x7fe42685570635 0x4742e9838902b9 0x8761278a3a82bb) (w 0x3a2081c20f0205 0xf416142a7889e 0x15cc14f82bd13f6 0xaa62ab8424807b))) (q (q (w 0xd041968197143d 0x65e2b9881f1746 0xcf20b6c1f902d9 0xa1c1f086011796) (w 0x10fc17e83430402 0x10e42058b6b0252 0xaa411041298ae6 0xb3c503853e850f)) (q (w 0x81627384b5040a 0x98415f8a77099d 0x1ca427e862f0626 0xb945b588c301b2) (w 0xaa620589d30ae6 0x6163f38185103d 0x275a028c05102d9 0xd94022844312ea)))) (q (q (q (w 0x13e4097853d0056 0x98c4ff8b8112ee 0x6bc01e85d70c3a 0xafc0ff81ef12de) (w 0x10e414f880500ba 0xf61c4811d0022 0x5b6271825302e1 0x25520ffc389023a)) (q (w 0x1dbc62b897d03c2 0xf43b3827703fe 0x296201ec01108de 0x1a420f0c69103fe) (w 0x7840c2871503fe 0xe2408e803d03e6 0x1aec4768c56807b 0x445a48011072a))) (q (q (w 0x7fe20485a483c3 0x27fc09b89771791 0xafc508818f04c6 0x198c14f805d100a) (w 0x1ed427181fe84c7 0x441ee8c5703ff 0x15646318a1c8557 0x100c114812b024e)) (q (w 0x2eec13e82ab087e 0x179413187390ece 0x2d7c008843913da 0x7fa131c1e1007a) (w 0x1a4452c81ff84a6 0x65c38a42ab87ba 0xade21f840d12b2 0x252407b8af70559))))) (q (q (q (q (w 0x8a409581270ab2 0xabc15b84e304a6 0xaac21f84030d22 0x2d7c13181f30e0e) (w 0xf60f0846f007a 0xf9430e87f10ec1 0x7ea0f0c1af07ce 0x110c03e85e50c26)) (q (w 0x25bc0d7809b03c2 0x20144ac818b057e 0x1a7a03ec29f00ba 0x94c033418b92b2) (w 0xf741f3876b09c6 0x5c2033c389023a 0x6be13e817190aa 0xe242b9811d0fce))) (q (q (w 0x3cc0c641e180ce 0x3cc15a817c831b 0x100c4408683031a 0x19c4be843f06ca) (w 0x1daa033c1e10eda 0x4741c4806702da 0xf9c0ff876a80cf 0xa0412b416d87ba)) (q (w 0x1cc642417d8fce 0xeb2019c0f30066 0x5c146822301c6 0xad401980f7003a) (w 0x1a0c0b4818d01e6 0x10fc1b284031102 0x1d7c0be876d12fa 0x1c4c0338b5f02da)))) (q (q (q (w 0x296c0c5401d807a 0x1c3b68c750067 0x74251876b0e6a 0x19c3af8b5f02da) (w 0x62a00ec03d0e26 0x1cd2033cc750e52 0x1ce251876b000e 0x7601e801d0d41)) (q (w 0x3aa01ec4e7112d 0x6c15140e38482 0x66401a819101ee 0xd608e82af01c6) (w 0x1d6c3b180f90065 0x27843184033853e 0xce00a829f0066 0x1dbc31882530d49))) (q (q (w 0xb0c0f781ca81c7 0x16f4351829702ca 0x12d4212801f0a9e 0x2724050812309ce) (w 0xcc3fe80e3000e 0xce251802f0976 0x1c5431882530d21 0xd5a019c01d0066)) (q (w 0x26040be40e38a12 0x9f411440eb87ce 0x1a920bec7e702db 0x51c1df817d006a) (w 0x10e408e820f05ea 0x220a3c3e70976 0x18402c8485034a 0x29b44648017003e)))))) (q (q (q (q (q (w 0x113c074818100de 0xd940ab828701e6 0x1a944aa840312fa 0xd9c3438831078a) (w 0x25f44aa888114b6 0x317c3b3875d0e72 0xbba00bc0eb07ce 0x12d421282cf0aae)) (q (w 0x17241df80a10246 0x10e40a380170266 0x7401984bb002a 0x6241038674802f) (w 0xd4221890b06e2 0x83c2b683bf0452 0x162c52c8015023a 0x7e21c801d0976))) (q (q (w 0x16615480a30fc5 0x16c5368127054d 0x1441b2867501e6 0x8c09c80f70886) (w 0x1a44157828700b2 0x296425d82a90e0e 0x7400a870d0b16 0xb3c4cc867480b3)) (q (w 0xefc05084b5040a 0x16438b81330b92 0xcc00b801f00a6 0x5e00e84390976) (w 0x40a00ec4a3005d 0x8340b9401f8baa 0x4fc4e082bd0a96 0x4dc4d6829f0fd2)))) (q (q (q (w 0x284c03d40338ae6 0x16603582610a5e 0x141c2d88163124d 0x138c1d7826f09f2) (w 0xbac0e680e880df 0x109c28380e880f7 0xa0412140eb834e 0x943bc892f04fe)) (q (w 0x940e68158804b 0x13e426484a717ae 0x2542c44103925e 0x84c10a80d301ee) (w 0x1f8417b80e902c2 0x12bc0d3846b1202 0xfac03d87b6812b 0x207c5fb84c30012))) (q (q (w 0x22d426b84e506a6 0x24bc27c8427057a 0x15cc0d3846b053e 0xa943a3407b98ba) (w 0x2cc11c40d38022 0xa7c06981370267 0x5c008874708de 0xfac1f1879e81a7)) (q (w 0x4741c48353030a 0x11bc01988b515ba 0x34c3a285730e7e 0x5c0088747073a) (w 0x22069c017039e 0x160417585a50676 0x31744fa80eb049e 0x128c3a2872b09c6))))) (q (q (q (q (w 0x1ea075c46b002e 0x34c39e80eb0e7e 0x1ee00b80110e8e 0x12bc03d86470e55) (w 0x443a380d30e7a 0xd434b407b802e 0xd600b84bb041e 0xfac1f1829f019d)) (q (w 0x3ae237813281a7 0x5439e8035026e 0x5c03d8743053e 0x10d45ec84248267) (w 0x1a421241478142 0x1d1c2e480a1028e 0x12ec01a81370266 0x1ec3a180150e7a))) (q (q (w 0x5e439e4035802e 0xd43958017002a 0xd600b807b0e86 0x1ee2bc83c70b65) (w 0x13ec24783110c85 0x16d42a0803a8267 0x17403d81330b62 0x153411787908077)) (q (w 0x2f341cb83730af2 0x114183830905a2 0x190422781990056 0x13ec247848d0bce) (w 0x4f4097811d002e 0x271404684908267 0x16d404c85410af2 0xec0998b630b62)))) (q (q (q (w 0x108c14f8017027a 0xee01a839d00ba 0xc2c1cd8971172d 0xeec2aa8317059e) (w 0x12544e281b705be 0x74404c8549017e 0xec11c823b0fd2 0x5c1d2842301ea)) (q (w 0xd402e829f0916 0xdd40c1403b873a 0x174c0ae823f0732 0x1a8a046c389023a) (w 0x2343b581fd0076 0x2f4a01dc035150e 0x1f3c07484e505d6 0x11ac0d38c5d06fe))) (q (q (w 0x23408e803b0eb6 0xa540c2403b806a 0xa7c00b892f0992 0x2e42f78656817f) (w 0x2fc01d413389ba 0x4f61ce811d0712 0x182c18f86370505 0xaa0a3c2bd0b22)) (q (w 0x163415f402b8156 0x130c099826882af 0x124a099c20d04fe 0x26c2a48bb110ce) (w 0x4cc09d82390466 0xfac1f18157057a 0x1eea04dc25b08de 0x9f414081710a8a)))))))) (q (q (q (q (q (q (q (w 0x47404d800d130a 0xaa04dc25b0712 0x8c43c88687040e 0xd44082402b825e) (w 0x4162a086fd092a 0x4ce14c829d03a5 0x81c241806901c1 0x164c34384d70702)) (q (w 0x41409982811122 0xe2408e83eb07c6 0x23a034c29d0022 0x1a4006885104fa) (w 0x474157809b0056 0x9dc008825b0712 0xae21080b6801b 0x1d419a801b0219))) (q (q (w 0x2840ce8bf50406 0x17342108389023a 0x122c09e800d0eda 0x3601d8035150e) (w 0x3a427282eb0041 0x69c62e837f0f9e 0x8608e875908d6 0xdfc074844f04ed)) (q (w 0x2fc0f8846b034e 0xe2401d800d0042 0xd4543839d023a 0x4dc14f80ea801b) (w 0x82c087821a8043 0x25409787e902d6 0xe94092805301ea 0xfc45ae403b8b52)))) (q (q (q (w 0x317403786a30076 0x8414f8017024a 0x1a92010ca8716be 0xee00881fd074a) (w 0x8401d80730ed9 0xcc24e4021950e 0xa7c237892f0992 0xce01a800d0042)) (q (w 0xb0c11c851d031d 0x9fc5dd403b853e 0x22ac2f280b30262 0x1a60298a77016a) (w 0x34010846f04b6 0x121a010c033006a 0x139c11182db051e 0x2840b284550246))) (q (q (w 0x1db435084210b9a 0x345af80330042 0x39a006c035150e 0xe2405f4021872a) (w 0x42648069023a 0xa7c010808b125e 0xd4237801101ca 0x840454033801a)) (q (w 0x6c0a4800a8043 0x113c16d819901d2 0x69c3e7831709ca 0x5e43ac800b88d6) (w 0x47400f87350d42 0x6e01a800d0066 0x6a429185051251 0x1a0c201838106fa))))) (q (q (q (q (w 0x13445a82df0eb2 0x1a84452809f1066 0xea034c7350782 0x1be41981370e62) (w 0x103c2f383150625 0x22941a482e7116a 0x5403781430e5e 0x842b9801b00d2)) (q (w 0x6e01a800d0066 0x1c8a010cbf502f5 0x1db404f838702ea 0x1d62034c01f0e6a) (w 0x1cd43b68833007e 0x10a41438020807f 0x12ec39c869500df 0x1bc34d40738baa))) (q (q (w 0x17540398c5f1066 0x1a401f80150976 0xd400680330036 0xf8c0d78a12801b) (w 0xfac4c281468037 0xf8c3cf81c48067 0xff43db403587d6 0x9ca01fc04f1122)) (q (w 0x15602a80ad00da 0x15407b80570211 0xabc14d803f0cea 0x4fc067842301ea) (w 0x6c2d4839d0e1e 0x61434883eb0ae6 0x23438a8389023a 0x6e00680170e12)))) (q (q (q (w 0x1a4400d800b0e19 0x1a42005c00d023a 0x5c0068709074a 0xc3c1f581968037) (w 0xaf402c877880ab 0x123c41e40578ae6 0x7d4533834f10fe 0xf8c488879f007e)) (q (w 0xc7a01fc05307fa 0xfc02cc5911746 0xff402a80570536 0xe74237813f00a6) (w 0x2c00d87150ae6 0xfe006870f002e 0xa6c150803500b1 0x14c1fe810300aa))) (q (q (w 0xfc386846b095e 0x2c00d87150ae6 0x5c1ce870f08de 0x4e415d400b801a) (w 0x11d200dc5fb0bce 0xfe32d831307c6 0x166029801b062a 0x15cc38780698392)) (q (w 0x1c4c00f80150e1a 0x30cc38381c10e2a 0x34384846f0016 0x1bc348400b802e) (w 0x442e687130976 0x34384800b0e2e 0x17cc05c400b802e 0x1edc189827f0362)))))) (q (q (q (q (q (w 0x5e12e876a801b 0x7e045801d0479 0x1d0a036c25f0e69 0x86439a406f842e) (w 0x1d6042816080e7 0xf7a042c0bb0015 0x21400c808d80a6 0x25600d8312811f)) (q (w 0x26e02980ed14b6 0xb4c237874512b2 0x214005822d073a 0x2de0878b608167) (w 0x2564042846f0135 0x8b41ce82d30137 0x2dc11340b98016 0x1a5c05bc2530146))) (q (q (w 0x2cc05c8053016a 0x2141ce8211045a 0x43c4c740b38016 0x1a6c12982270146) (w 0x2cc3ad80530fc6 0x2140018211045a 0x1f8a051c39d0016 0x7f40f886a5016e)) (q (w 0x21400182110022 0xe74051800b045a 0x1dac003876c8167 0xe2003c0a30166) (w 0x28e11080f502ee 0x2c00182110d46 0x113456b40b3810a 0x23dc01c83990aa2)))) (q (q (q (w 0xb0c13e8297163a 0xdd41aa40b7858a 0x2c7447b83990aa2 0x319a05cc4e30ba6) (w 0x14ec0788365018a 0x9b40bb81e703ca 0x7bc05c825502c6 0x138c1d280850422)) (q (w 0x2c05785d3043a 0x174c05780b70846 0x2c00180850166 0x3d401c4007800e) (w 0x2ce15c80248073 0x182c2f28b6102de 0xb4c43c85f7022a 0x11bc0ed822d073a))) (q (q (w 0x2de44f18a770ae6 0x76205bc0850016 0x255c0cd801b0602 0xd2c41882c300d6) (w 0x25f44aa8037130a 0xb4c23783e70e52 0x29dc1ce81f1045a 0x2c0428003016e)) (q (w 0x6c051806e8037 0x2c00182770422 0x6e00380b7010a 0x1a0c0bf81230079) (w 0x21400581ef03f2 0x9f416180378036 0x10fc3f386a10806 0x6c3a1800707ce))))) (q (q (q (q (w 0x110c1b68a4e807b 0xe741698a11087e 0xf414d8085045a 0x6c3a1800707ce) (w 0x17dc238406b8016 0x2e8c042846f10f2 0xa6c4f9812f00d6 0xf9c01e82970542)) (q (w 0xe7416982110e86 0x2c0038573045a 0x6fc01b40078036 0x2c35084230126) (w 0x2140fc8683000e 0x1a8201bc2c30036 0x1c01b82970072 0x6c042800b0006))) (q (q (w 0x313421a80ee800f 0x1a0c079835b0566 0x214001821103f2 0x6c003876d0016) (w 0xde00d86a10586 0x2c108822102f5 0x49c06382268073 0x5440f280f701e2)) (q (w 0x55407d82af0072 0x2c1088c4d015e 0x3cc3504039886a 0x313421a803901de) (w 0x84401b829706b6 0x1db400580850006 0x1a8201bc01b000e 0x33400582110442)))) (q (q (q (w 0x1c3b6800b006e 0x2bc04e40078036 0x1e00580070032 0x6e04581b9003d) (w 0x22c073809b03bd 0x8b4001872f05a6 0x7e00380730016 0x17dc08a8b610bc9)) (q (w 0x29dc4f188790c16 0x11bc0398b79003e 0x1c001872f05a6 0x1e042800b045a) (w 0x7e00580190139 0x6400f828d0619 0x1e0058211000e 0x724042846f00b1))) (q (q (w 0xc3ac84a30ae6 0x1c000875f0016 0x3643948094803f 0x1d0c02982e505fa) (w 0x1d64251808508de 0x443af800b0006 0xe003801f0c72 0xc01bc1190d41)) (q (w 0x2c00f86390022 0xe005808f000e 0xb0c15084b3099d 0x6544bb80d50226) (w 0x1e2b9872913c6 0xa5c15f811702d9 0x8ac14582470216 0x2e10880af04f6))))))) (q (q (q (q (q (q (w 0x4aa00fc11b0435 0x5dc125814502c6 0xe611582110296 0xf622b89b9019d) (w 0x192c4fb8629043d 0x2b741a984130c86 0xf7403d80a70f62 0x2a4a02cc2d5053e)) (q (w 0x6b4021406b87ca 0x1c5438688070196 0x296c0038675066e 0x1a44157886d14e6) (w 0x9ec03e89590e16 0x23ea003c00300ba 0x4b45c089ff091e 0x25bc009861d1522))) (q (q (w 0x201415f81f71156 0x4e16a805d053e 0x2d7c06e80590631 0x1a5c3a282530026) (w 0xa7c1e182d5007a 0x174003873b0e12 0x6d434140078006 0x5da021c1b31332)) (q (w 0xabc12380f70446 0x2c41158211015e 0xc005800680b3 0x17602c86968017) (w 0x7d4088894304d9 0xb72042c2110356 0xfec0308083042a 0x19ec04480f30012)))) (q (q (q (w 0x94c403861d0762 0x18600182110e8a 0x7a2023c0470bc9 0x12c15c83851382) (w 0xa5c126804b825e 0x182c03087791372 0x8444cf80af010a 0x1860018b790e76)) (q (w 0xc39d8bed03c5 0x8b416980610806 0x1a5c003800b00ba 0xea404540078016) (w 0x1cac13d807c8017 0x96202ec003000e 0x8ac34a800b0456 0x1cac02e870704f6))) (q (q (w 0x1e00180070e5a 0x57c3b180f9146d 0x5414f843f07ce 0x164385400b800e) (w 0x2a2030c00300bb 0x2c4142809d0236 0x296421f407d841e 0x2e003807d0016)) (q (w 0xccc1898261057d 0xf9c03340839506 0x19e001874b0ea2 0x2161f38763146d) (w 0xafc044c27d0631 0x83c03382d5053e 0x1c005840d010a 0x1c5443683448017))))) (q (q (q (q (w 0x83c03e800b00c2 0xba005c003000e 0x10340414061916a 0xbc3988061080e) (w 0xa7c396806d08ce 0xbe00380030aba 0x6ec0b081450c31 0x2c01787070422)) (q (w 0x1a62005c007041e 0x83c1d4802f8006 0x2e00580070d46 0x34c16a80890fcd) (w 0x83c39f807d0e12 0xc003873b0e56 0xc74003800b04ba 0x9ec005c007041e))) (q (q (w 0x1f6c1da40618006 0x2db40484067826e 0x1b607980f700b6 0x89a03ecad90cf5) (w 0x43c3f3827d1076 0x1cfc06982d51462 0x6438481370e76 0x1c00a80610e7a)) (q (w 0xcba041c0030016 0x14433d408584a6 0x2b43d480c880a3 0x3cc1bc807100da) (w 0xabc018808500a2 0x2416a8a31021e 0x94c2e783a7064a 0x1c2409b80830e8a)))) (q (q (q (w 0x5439e85a90032 0x2c030873b000e 0x1cfc01d40318006 0x54030873d026e) (w 0x2a003c00b000e 0xc40038709011a 0x1e030869700c2 0x2c003827b0e55)) (q (w 0x2e47680078006 0xc6115814516ad 0x56a01dc22b0f5d 0x994115803b0592) (w 0xe201dc40b073a 0xe6108801f0c12 0xee003800b0075 0xec0058129000d))) (q (q (w 0xee25180068017 0x2c003820104e1 0xf6c003400b8076 0xe7c3bc403b8006) (w 0x71c1248297025e 0x14600c82110132 0xee003803b0945 0x2412030c001000d)) (q (w 0xec384846700a2 0x5439e80070946 0x2c39d80610e86 0x50434c40078006) (w 0x1c0018439110e 0xc3a880030e5a 0x2e0018751072a 0x4fc1a9803300ad)))))) (q (q (q (q (q (w 0x10e414f88b515ba 0x2c00385730e96 0xa7c25040338006 0xd44c284308077) (w 0x1d2c01984390076 0x22d41a9829f057a 0x2c2b9800715ba 0x17439640338006)) (q (w 0xce00180330d32 0x18341fe8055007d 0x4fc0198a7700a6 0x2c2b9874b13c6) (w 0x2cc40e40358006 0x76c43c85f7022a 0x278c0198a7716f2 0x2c01a85730e96))) (q (q (w 0x83421840338006 0x2bc420881d7091e 0x2f8c56e82bd0472 0x15cc14f809f116a) (w 0xca01ac00b0066 0x1a41b1403f8002 0x1d2c01a870b05ae 0x1d2400385d50ae6)) (q (w 0xcc01f874f002a 0x502005c0030016 0xa5c01e403387f2 0x4e009800a806b) (w 0x27dc31d807b1459 0x14c4b982d5025a 0x16a400981eb165e 0xa7c00580070872)))) (q (q (q (w 0x9403d81068027 0xd4c01d89b9001a 0xaf449784c90ef2 0x4c14f800b0ae6) (w 0x844115812a801b 0x1c5402c86a28027 0x9b40a281628077 0xfe108814b0026)) (q (w 0xec01f80330d21 0x1fa01dc00d000e 0xec01fc05305aa 0x231201dc00d0016) (w 0x21b401e84570522 0x65416980070872 0xf600189b90ae6 0x8ac05780350449))) (q (q (w 0x2c0038439007a 0xd600682d30076 0x27ca028c35d0bc9 0x14401282970096) (w 0x8444f18b790c16 0x65401a89b9007a 0x15cc00682d30016 0x3d412840258076)) (q (w 0xfe412983a70f8a 0x94c34a40358ba6 0x3439b87070026 0xc01283a3004a) (w 0x1140f780bc8027 0x92404c80b50586 0x8ac0a68245052e 0x115c1b0403b8422))))) (q (q (q (q (w 0x1cc401d872f0512 0x23bc2b9819513c6 0x34383800b0026 0x4e000800d804a) (w 0xc11581530e25 0xa7c298800c804b 0x8e4176892e8077 0xec3ac838f12ba)) (q (w 0x1dac01dc29f013e 0x1c006839d004a 0x96009822b0e26 0x5c0a980390e25) (w 0xc1ce80070872 0x3400980250076 0x89408d8608802f 0x7c30440398452))) (q (q (w 0x84401c81610062 0x45c0df8228803f 0x5c389801f02ee 0x5e00980250d42) (w 0x2d200fc7790945 0x65426786f1008e 0x2c00684a30ae6 0xe044b5845a804b)) (q (w 0x7c34184030782 0x1a8407a802515b2 0x1c00b80130ebe 0x4e006839d0016) (w 0x17541b1820f0ad1 0x30ca00bc0070026 0x7e09a800302a6 0x103c45288e10791)))) (q (q (q (w 0x20cc1a488b50286 0x15cc00b855d0016 0x341ce8013003e 0x7242d54025800e) (w 0x1c344828b4111c2 0x7c2b980250e1e 0x341ce800b000e 0x5a003c013002a)) (q (w 0x1c0098019011a 0x17541b182d6800f 0xc0ee874e8017 0x255c34f400d800e) (w 0xcc10b401380d6 0x1c7c35f82770026 0x4438b87670ede 0x1c00684670036))) (q (q (w 0x25c39a40178006 0x1c00b876b0eda 0x5e00b876b00ee 0xb5422b86bf0d3d) (w 0x119c0f9825b1506 0x7e0038017001a 0xb540c382af0085 0x1cd43b6848b0786)) (q (w 0x1c21c800d003e 0x68a012c01f0d42 0xf7428480e30186 0xac0078009033e) (w 0x108404384550042 0x122c39a80170b9a 0x94037801f0eda 0x7c35080070006))))))))) (q (q (q (q (q (q (w 0x5c0bc80fe803f 0x36003801f001a 0x8ac10882b103d9 0x1ce402c8276802f) (w 0x1c00680110002 0x860b08228803f 0x7c3b6822b0149 0x1a82012c007001a)) (q (w 0x5c012811b0042 0x34115801f0eda 0x23ec548400d800e 0x32c343804f025a) (w 0x9dc15780f70046 0x1ce4006875d0e3e 0x5e00180070ea6 0x35c1da80f50785))) (q (q (w 0x241fd806501b6 0x7e403825304f2 0x2ac1c181ab01f9 0xa6401380f300b6) (w 0x8d411b8687053a 0x156400f80990f22 0x9dc12982270416 0x1d7400b80050236)) (q (w 0x1d4c3b38739001a 0x4a002c003000e 0x1d44b1401394ea 0x114027868700b6) (w 0x1d4c1a3812d0642 0x7e001800701ea 0x1244bc87910c75 0x4c10b801f0c66)))) (q (q (q (w 0x5c38f845704ee 0x34002876f1372 0xc00387530ece 0x4400080070e2e) (w 0xed40608100800b 0x72c06f84ed0772 0x6640908063082e 0xa4c08d816102f6)) (q (w 0xf0c21a80d104ea 0x343ac8503005a 0x1c002876d0e6a 0x6a009c0050d42) (w 0x1d3c009839d0ed2 0x4e0038003000a 0x1db4006814f0eb1 0x1c00280130e86))) (q (q (w 0x4e00381f0800b 0x25ec15f811b02d9 0x4003822b0e72 0x5341248245052e) (w 0x34009822b0422 0x45c10d4017800a 0x5341228017118e 0x8ac108800d0026)) (q (w 0x6f43ac4013800a 0x84411580130eda 0x16003800d000a 0x143b7820f0639) (w 0x1410782f5000e 0x1d4c38f8344801b 0x1c0068005041e 0x1410782f50006))))) (q (q (q (q (w 0x2d440bc8738801b 0x1c00a875d0e8e 0x1c5a009c20f05ea 0x1c107801305ea) (w 0xbd2009c005001a 0x2c0024017841e 0x1c00687470026 0x9ea002c005002e)) (q (w 0x2e00180051146 0x1ba006c39d04f5 0x14001800704f6 0x1c3b680010027) (w 0x6e00386a4802f 0xd43b784570d3d 0x4b44b989f70ece 0x1c3a982d500a6))) (q (q (w 0x7cc00d8003000a 0x5e003876d002e 0x400b822d007d 0x1c00287530eda) (w 0x59c00940018006 0x443a1874f05aa 0x2c42009c0030002 0x20bc4c4878f04f2)) (q (w 0x115400482230a12 0x64c5af80870142 0x4400985cd0842 0x1a8400180050002) (w 0x4401b80010022 0x99a00bc0010026 0x4c04f804d0386 0x44389801700e6)))) (q (q (q (w 0x46400380050002 0x5c25880010026 0xc00680048003 0x31441ee8208801b) (w 0x3c2ea83bd08b2 0x248c16f84230082 0x17542028717026e 0x1d4c0068747077a)) (q (w 0x1400380150eba 0x28c2006c0010006 0x281400484ed0102 0x684079816900be) (w 0x1f2004c0a102ca 0x4441748009069a 0x4dc51889230d2e 0x1cfc39e870905aa))) (q (q (w 0x172400a827b0e76 0x10d40018005073a 0x2600680010052 0x16fc3c7829700cd) (w 0x2b9433e400f800a 0x1400185cb15b2 0x3c27c894a8023 0x3062007c0050842)) (q (w 0x3c1954013802a 0x2a2c00c80110026 0xa5c08f826b08a2 0x172c210801505b2) (w 0x40068009077a 0x1d1c62c8b408013 0x1c00487530e72 0x1e4002400d8006)))))) (q (q (q (w 0x3c005873c801f 0x2d02005c001002a 0x1c2c384870714b2 0x742c583bf080a) (w 0x400685c90012 0xe8a005c0030016 0x2600180050012 0xba006c0051146)) (q (w 0x2c38587530232 0xe0038003001a 0x2400182e5111d 0x7543864003800a) (w 0x5400680030eba 0x3800b0002 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h10 h12 h16 h28 h32 h33 h36 h42 h44 h52 h56 h58 h59 h64 h79 h100 h106 h120 h122 h123 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u9 := (R u42 (R u12 (R u10 Z463 10) 12) 42)
  have u14 := (R u42 (R u12 (R u10 Z472 10) 12) 42)
  have u2 := (R u42 (R u12 (R u10 Z474 10) 12) 42)
  have u26 := (R u42 (R u12 (R u10 Z475 10) 12) 42)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u33 33),(R u120 Z1218 120),(R Z2381 u106 106),Z3506⟩,⟨Z392,(R u32 Z1515 32),(R Z2588 u122 122),Z3913⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1822 36),(R Z2830 u56 56),(R Z4048 u26 26)⟩,⟨Z1030,(R u120 Z2057 120),(R u121 Z3138 121),Z1030⟩⟩,⟨⟨(R u65 Z71 65),Z1325,Z2414,Z3610⟩,⟨Z532,(R u32 Z1562 32),Z2636,(R Z3958 u14 14)⟩,⟨Z926,(R u101 Z1896 101),(R u120 Z2891 120),Z4093⟩,⟨(R u85 Z1064 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3206 u122 122),(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1378,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3696⟩,⟨Z651,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R u120 Z2691 120),Z4002⟩,⟨Z959,(R u101 Z1939 101),(R u57 Z2923 57),Z4136⟩,⟨(R u85 Z1107 85),(R (R (R Z2273 u76 76) u100 100) u106 106),(R Z3263 u123 123),(R u85 Z1107 85)⟩⟩,⟨⟨Z288,(R u21 Z1452 21),Z2486,Z3823⟩,⟨(R u79 Z762 79),(R u36 Z1770 36),Z2778,Z4026⟩,⟨Z990,(R u101 Z2000 101),Z3096,Z4157⟩,⟨(R u85 Z1159 85),Z2332,Z3322,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1229 u96 96),Z2387,Z3522⟩,⟨Z402,Z1536,(R Z2593 u122 122),(R Z3941 u14 14)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u120 Z2840 120),Z4056⟩,⟨Z1037,(R u57 (R u42 Z2070 42) 57),Z3155,Z1037⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1339 u74 74) u122 122),(R u79 Z2418 79),Z3647⟩,⟨Z554,(R u79 Z1591 79),(R Z2644 u123 123),Z3982⟩,⟨Z930,(R u37 Z1906 37),(R u120 Z2899 120),Z4102⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2198,Z3211,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R Z1391 u123 123),Z2472,Z3753⟩,⟨Z706,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),Z4007⟩,⟨Z969,(R u37 Z1959 37),(R u57 Z2927 57),Z4141⟩,⟨(R u85 Z1112 85),(R u37 Z2284 37),(R u120 Z3295 120),(R u85 Z1112 85)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1470 u157 157),(R Z2511 u33 33),Z3866⟩,⟨(R u79 Z772 79),(R u36 Z1775 36),(R u120 Z2793 120),Z4031⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u36 Z2018 36),(R (R Z3100 u122 122) u123 123),Z4161⟩,⟨(R u85 Z1170 85),Z2343,Z3328,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1265 121),Z2399,Z3546⟩,⟨(R u65 Z446 65),Z1546,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3945 u14 14)⟩,⟨Z896,(R u37 Z1879 37),Z2850,Z4060⟩,⟨Z1041,(R u121 Z2109 121),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1041⟩⟩,⟨⟨(R u65 Z115 65),Z1358,Z2425,Z3663⟩,⟨Z558,Z1597,Z2675,Z3986⟩,⟨Z941,(R u37 Z1911 37),(R u120 Z2904 120),Z4127⟩,⟨(R u21 Z1080 21),Z2214,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1080 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1424,Z2476,Z3757⟩,⟨(R Z719 u74 74),(R u42 (R u36 Z1723 36) 42),(R u101 (R u85 Z2742 85) 101),Z4014⟩,⟨Z979,(R u37 Z1970 37),(R u121 Z2940 121),Z4146⟩,⟨(R u21 Z1131 21),(R u101 Z2304 101),Z3302,(R u21 Z1131 21)⟩⟩,⟨⟨(R u79 Z335 79),(R u85 Z1484 85),Z2547,Z3900⟩,⟨(R u79 Z776 79),Z1808,Z2797,(R Z4037 u26 26)⟩,⟨Z1016,(R u36 Z2029 36),Z3105,Z1016⟩,⟨(R u32 Z1187 32),Z2359,Z3445,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1277 121),Z2409,Z3560⟩,⟨Z512,(R u32 Z1554 32),(R (R Z2620 u59 59) u179 179),(R Z3953 u14 14)⟩,⟨Z922,(R u101 Z1891 101),(R u120 Z2886 120),Z4084⟩,⟨(R u21 Z1057 21),(R u42 (R u10 Z2135 10) 42),Z3188,(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2435,Z3670⟩,⟨(R (R (R (R Z640 u5 5) u9 9) u14 14) u15 15),(R u32 Z1608 32),Z2682,Z3998⟩,⟨Z946,(R u101 Z1934 101),(R u120 Z2908 120),Z4132⟩,⟨(R u21 Z1085 21),(R Z2221 u123 123),(R Z3258 u123 123),(R u21 Z1085 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z1443 u76 76) u96 96),Z2482,Z3816⟩,⟨(R u79 Z751 79),Z1757,Z2770,Z4018⟩,⟨Z983,(R u101 Z1995 101),(R u121 Z2944 121),Z4151⟩,⟨(R u21 Z1144 21),(R u101 Z2322 101),Z3317,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z349 u69 69),(R u85 Z1493 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3908⟩,⟨Z818,(R Z1813 u100 100),Z2806,(R Z4043 u26 26)⟩,⟨Z1022,(R u120 Z2047 120),(R u57 Z3117 57),Z1022⟩,⟨(R u32 Z1199 32),Z2371,Z3495,(R u32 Z1199 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z1221 120),Z2382,Z3517⟩,⟨Z395,(R (R Z1525 u14 14) u26 26),(R Z2589 u122 122),Z3915⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1825 36),(R u120 Z2837 120),(R Z4049 u26 26)⟩,⟨Z1032,(R Z2059 u100 100),(R u121 Z3143 121),Z1032⟩⟩,⟨⟨Z88,(R Z1336 u122 122),(R u79 Z2415 79),Z3613⟩,⟨(R (R Z538 u9 9) u15 15),Z1566,Z2639,(R Z3959 u14 14)⟩,⟨Z927,(R u101 Z1898 101),(R u120 Z2893 120),Z4094⟩,⟨(R u85 Z1066 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3207 u122 122),(R u85 Z1066 85)⟩⟩,⟨⟨Z139,Z1384,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3746⟩,⟨(R u79 Z656 79),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R Z2697 u100 100),Z4003⟩,⟨Z962,(R u101 Z1941 101),(R u57 Z2924 57),Z4138⟩,⟨(R u85 Z1108 85),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3291,(R u85 Z1108 85)⟩⟩,⟨⟨Z290,(R u21 Z1456 21),Z2487,Z3824⟩,⟨(R u79 Z764 79),(R u36 Z1771 36),(R u120 Z2790 120),Z4027⟩,⟨Z995,Z2009,Z3097,Z4158⟩,⟨(R u85 Z1166 85),(R u42 Z2335 42),Z3323,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1235,Z2388,Z3524⟩,⟨Z403,Z1543,Z2594,(R Z3942 u14 14)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u120 Z2841 120),Z4057⟩,⟨Z1038,(R u57 Z2076 57),Z3158,Z1038⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1340 u74 74) u122 122),Z2420,Z3649⟩,⟨(R u79 Z555 79),Z1592,(R Z2645 u123 123),(R Z3983 u26 26)⟩,⟨Z931,(R u37 Z1907 37),(R u120 Z2900 120),Z4124⟩,⟨Z1076,Z2201,Z3225,Z1076⟩⟩,⟨⟨(R u36 Z151 36),(R Z1392 u123 123),Z2473,Z3754⟩,⟨Z707,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2719 21) 37),Z4008⟩,⟨Z970,(R u37 Z1960 37),(R u57 Z2928 57),Z4142⟩,⟨Z1128,(R u37 Z2287 37),Z3296,Z1128⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u85 Z1475 85),(R u121 Z2516 121),Z3868⟩,⟨(R u79 Z773 79),Z1782,(R u120 Z2794 120),Z4032⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2020,(R (R Z3101 u122 122) u123 123),Z4165⟩,⟨(R u85 Z1171 85),(R u42 Z2346 42),Z3385,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1268 121),(R Z2404 u15 15),Z3550⟩,⟨(R u65 Z447 65),(R Z1548 u96 96),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3948 u14 14)⟩,⟨(R (R Z904 u2 2) u26 26),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2851,Z4062⟩,⟨(R u21 Z1044 21),(R Z2112 u106 106),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2426 79),Z3665⟩,⟨(R u12 (R u10 Z567 10) 12),(R u79 Z1598 79),Z2677,Z3990⟩,⟨Z943,(R u37 Z1913 37),(R u120 Z2905 120),Z4128⟩,⟨(R u21 Z1081 21),(R Z2217 u123 123),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1081 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1429,Z2478,Z3773⟩,⟨(R Z720 u74 74),(R u36 Z1724 36),(R u101 (R u85 Z2745 85) 101),Z4015⟩,⟨Z980,(R u37 Z1972 37),(R u121 Z2941 121),Z4147⟩,⟨(R u21 Z1133 21),(R u101 Z2307 101),(R u120 Z3304 120),(R u21 Z1133 21)⟩⟩,⟨⟨(R u79 Z343 79),(R u85 Z1487 85),Z2548,(R Z3901 u26 26)⟩,⟨(R u79 Z805 79),Z1809,Z2798,(R Z4040 u26 26)⟩,⟨Z1017,(R Z2035 u56 56),(R u57 Z3106 57),Z1017⟩,⟨(R u32 Z1190 32),Z2365,Z3449,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1280 121),Z2411,Z3601⟩,⟨(R u12 Z520 12),(R u32 Z1557 32),Z2626,(R Z3954 u14 14)⟩,⟨Z923,(R u101 Z1892 101),(R u120 Z2887 120),Z4086⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3200,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1369,Z2437,Z3689⟩,⟨(R u79 Z645 79),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R u120 Z2684 120),Z3999⟩,⟨Z954,(R u101 Z1936 101),(R u120 Z2909 120),Z4133⟩,⟨(R u85 Z1103 85),(R Z2222 u123 123),(R Z3259 u123 123),(R u85 Z1103 85)⟩⟩,⟨⟨Z284,(R (R Z1445 u76 76) u96 96),Z2483,Z3817⟩,⟨(R u79 Z754 79),(R (R Z1760 u100 100) u106 106),Z2771,Z4021⟩,⟨Z985,(R u101 Z1996 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4152⟩,⟨(R u85 Z1156 85),Z2325,Z3318,(R u85 Z1156 85)⟩⟩,⟨⟨Z353,Z1496,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3909⟩,⟨(R (R Z829 u76 76) u96 96),(R Z1814 u100 100),Z2823,(R Z4044 u26 26)⟩,⟨Z1023,(R u120 Z2051 120),(R u57 Z3118 57),Z1023⟩,⟨(R Z1205 u56 56),Z2375,Z3496,(R Z1205 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z1224 120),Z2383,Z3519⟩,⟨Z400,Z1532,(R Z2591 u122 122),Z3916⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u120 Z2838 120),Z4052⟩,⟨Z1033,Z2064,(R u121 Z3144 121),Z1033⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1337 u74 74) u122 122),Z2416,Z3644⟩,⟨(R u79 Z550 79),Z1571,(R Z2641 u123 123),(R Z3960 u14 14)⟩,⟨Z928,(R u101 (R Z1904 u69 69) 101),(R u120 Z2894 120),Z4098⟩,⟨(R u85 Z1068 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3209 u122 122),(R u85 Z1068 85)⟩⟩,⟨⟨Z141,(R Z1389 u123 123),Z2467,Z3749⟩,⟨(R Z669 u69 69),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2700,Z4004⟩,⟨Z967,Z1957,(R u57 Z2925 57),Z4139⟩,⟨(R u85 Z1109 85),Z2276,(R u120 Z3292 120),(R u85 Z1109 85)⟩⟩,⟨⟨Z291,(R u21 Z1458 21),Z2488,Z3825⟩,⟨(R u79 Z767 79),(R u36 Z1773 36),(R u120 Z2791 120),Z4028⟩,⟨Z1001,Z2011,Z3098,Z4159⟩,⟨(R u85 Z1167 85),(R u42 Z2340 42),Z3325,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1248 57),Z2390,Z3525⟩,⟨Z404,Z1544,Z2607,(R Z3943 u14 14)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1873 37),(R u120 Z2842 120),Z4058⟩,⟨Z1039,(R u121 Z2102 121),Z3168,Z1039⟩⟩,⟨⟨(R u1 Z103 1),Z1341,(R u79 Z2421 79),Z3651⟩,⟨(R u79 Z556 79),(R u79 Z1595 79),(R Z2646 u123 123),(R Z3984 u26 26)⟩,⟨Z932,(R u37 Z1908 37),(R u120 Z2902 120),Z4125⟩,⟨(R u21 Z1077 21),Z2205,Z3231,(R u21 Z1077 21)⟩⟩,⟨⟨(R u12 Z158 12),(R Z1393 u123 123),Z2474,Z3755⟩,⟨Z717,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2720 21) 37),Z4012⟩,⟨Z971,(R u37 Z1961 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4143⟩,⟨Z1129,(R u37 Z2290 37),(R u120 Z3298 120),Z1129⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1481 85),Z2537,(R Z3896 u14 14)⟩,⟨(R u79 Z774 79),Z1785,(R u120 Z2795 120),Z4033⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z2022 36),(R (R Z3102 u122 122) u123 123),Z4166⟩,⟨Z1180,(R Z2353 u14 14),Z3427,Z1180⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1271 121),(R Z2406 u15 15),Z3555⟩,⟨(R u65 Z450 65),(R Z1550 u96 96),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3951 u14 14)⟩,⟨(R (R Z908 u2 2) u26 26),(R u101 Z1889 101),Z2852,Z4063⟩,⟨(R u21 Z1046 21),(R u42 (R u10 Z2124 10) 42),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u79 Z2427 79),Z3666⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u79 Z1599 79),(R u120 Z2678 120),Z3992⟩,⟨Z944,(R u101 Z1932 101),(R u120 Z2906 120),Z4130⟩,⟨(R u21 Z1082 21),(R Z2219 u123 123),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1082 21)⟩⟩,⟨⟨Z173,Z1435,Z2479,Z3774⟩,⟨(R Z722 u74 74),(R u42 (R u36 Z1726 36) 42),(R u101 (R u85 Z2746 85) 101),Z4016⟩,⟨Z981,(R u101 Z1985 101),(R u121 Z2942 121),Z4148⟩,⟨(R u21 Z1140 21),(R u101 Z2313 101),(R u120 Z3307 120),(R u21 Z1140 21)⟩⟩,⟨⟨(R u79 Z344 79),(R u85 Z1488 85),Z2560,Z3902⟩,⟨(R u79 Z807 79),Z1810,Z2799,(R Z4041 u26 26)⟩,⟨Z1020,(R u120 Z2045 120),(R u57 Z3111 57),Z1020⟩,⟨(R u32 Z1193 32),Z2369,Z3488,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1315,(R u79 Z2412 79),Z3602⟩,⟨(R u12 Z521 12),(R u32 Z1558 32),Z2630,(R Z3955 u14 14)⟩,⟨Z924,(R u101 Z1894 101),(R u120 Z2888 120),Z4088⟩,⟨(R u85 Z1060 85),Z2170,Z3204,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1372,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3690⟩,⟨(R u79 Z647 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u120 Z2686 120),Z4000⟩,⟨Z956,(R u101 Z1937 101),(R u120 Z2910 120),Z4134⟩,⟨(R u85 Z1104 85),Z2255,(R Z3260 u123 123),(R u85 Z1104 85)⟩⟩,⟨⟨Z286,(R (R Z1446 u76 76) u96 96),Z2484,Z3820⟩,⟨(R u79 Z755 79),(R (R Z1762 u100 100) u106 106),(R Z2776 u56 56),Z4024⟩,⟨Z988,(R u101 Z1997 101),Z3052,Z4153⟩,⟨(R u85 Z1157 85),Z2329,Z3319,(R u85 Z1157 85)⟩⟩,⟨⟨Z372,Z1500,(R (R Z2566 u58 58) u178 178),Z3910⟩,⟨Z830,(R Z1815 u100 100),Z2824,(R Z4045 u26 26)⟩,⟨Z1026,Z2052,(R u121 Z3132 121),Z1026⟩,⟨Z1214,(R Z2376 u106 106),Z3500,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z1227 120),Z2385,Z3521⟩,⟨Z401,Z1533,(R Z2592 u122 122),Z3917⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u120 Z2839 120),Z4055⟩,⟨Z1035,(R u57 (R u42 Z2067 42) 57),(R u121 Z3150 121),Z1035⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1338 u74 74) u122 122),(R u79 Z2417 79),Z3645⟩,⟨(R u79 Z551 79),(R Z1579 u15 15),(R Z2642 u123 123),Z3981⟩,⟨Z929,Z1905,(R u120 Z2896 120),Z4100⟩,⟨(R u85 Z1073 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3210 u122 122),(R u85 Z1073 85)⟩⟩,⟨⟨(R u12 Z149 12),(R Z1390 u123 123),Z2469,Z3752⟩,⟨Z700,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z4006⟩,⟨Z968,Z1958,(R u57 Z2926 57),Z4140⟩,⟨(R u85 Z1111 85),(R u37 Z2278 37),Z3293,(R u85 Z1111 85)⟩⟩,⟨⟨Z293,(R u21 Z1464 21),(R u57 Z2490 57),Z3854⟩,⟨(R u79 Z771 79),(R u36 Z1774 36),(R u120 Z2792 120),Z4029⟩,⟨(R (R Z1010 u28 28) u148 148),(R u36 Z2016 36),(R (R Z3099 u122 122) u123 123),Z4160⟩,⟨(R u85 Z1168 85),(R u42 Z2341 42),Z3327,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1256 u9 9) u26 26),Z2394,Z3545⟩,⟨Z405,Z1545,Z2613,(R (R Z3944 u14 14) u26 26)⟩,⟨Z883,(R u37 Z1875 37),Z2849,Z4059⟩,⟨Z1040,(R u121 Z2106 121),Z3178,Z1040⟩⟩,⟨⟨(R u1 Z104 1),Z1355,(R u79 Z2424 79),Z3661⟩,⟨(R u79 Z557 79),(R u79 Z1596 79),(R u120 Z2674 120),Z3985⟩,⟨Z936,(R u37 Z1910 37),(R u120 Z2903 120),Z4126⟩,⟨(R u21 Z1078 21),Z2211,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1422,Z2475,Z3756⟩,⟨(R Z718 u74 74),Z1712,(R u101 (R u85 Z2736 85) 101),Z4013⟩,⟨Z972,(R u37 Z1969 37),(R u121 Z2939 121),Z4145⟩,⟨(R u21 Z1130 21),(R Z2299 u173 173),(R u120 Z3301 120),(R u21 Z1130 21)⟩⟩,⟨⟨(R u79 Z334 79),(R u85 Z1482 85),Z2541,Z3899⟩,⟨(R u79 Z775 79),(R Z1791 u33 33),Z2796,(R Z4034 u26 26)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2026,(R Z3104 u122 122),Z4167⟩,⟨Z1182,Z2358,Z3441,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z1274 121),(R Z2408 u15 15),Z3559⟩,⟨(R Z455 u74 74),Z1553,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3952 u14 14)⟩,⟨Z920,(R u101 Z1890 101),Z2858,Z4064⟩,⟨(R u21 Z1050 21),(R u42 (R u10 Z2126 10) 42),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2428 79),Z3668⟩,⟨(R (R (R (R Z639 u5 5) u9 9) u14 14) u15 15),(R Z1601 u96 96),(R u120 Z2680 120),Z3997⟩,⟨Z945,(R u101 Z1933 101),(R u120 Z2907 120),Z4131⟩,⟨(R u21 Z1083 21),(R Z2220 u123 123),Z3239,(R u21 Z1083 21)⟩⟩,⟨⟨Z179,(R (R Z1441 u76 76) u96 96),Z2481,Z3810⟩,⟨(R Z723 u74 74),(R u42 Z1729 42),Z2753,(R Z4017 u26 26)⟩,⟨Z982,(R u101 Z1987 101),(R u121 Z2943 121),Z4149⟩,⟨(R u21 Z1142 21),(R u101 Z2320 101),(R Z3313 u96 96),(R u21 Z1142 21)⟩⟩,⟨⟨(R u79 Z346 79),(R u85 Z1490 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3905⟩,⟨(R u79 Z812 79),Z1811,Z2804,(R Z4042 u26 26)⟩,⟨Z1021,Z2046,(R u57 Z3112 57),Z1021⟩,⟨(R u32 Z1196 32),Z2370,Z3491,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1316,Z2413,Z3608⟩,⟨(R u12 Z522 12),(R u32 Z1560 32),Z2632,(R Z3956 u14 14)⟩,⟨Z925,(R u101 Z1895 101),(R u120 Z2889 120),Z4090⟩,⟨(R u85 Z1062 85),Z2188,(R Z3205 u122 122),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1375,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3694⟩,⟨(R u79 Z648 79),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2688,Z4001⟩,⟨Z957,(R u101 Z1938 101),(R u120 Z2911 120),Z4135⟩,⟨(R u85 Z1106 85),(R (R (R Z2271 u76 76) u100 100) u106 106),(R Z3262 u123 123),(R u85 Z1106 85)⟩⟩,⟨⟨Z287,(R u21 Z1449 21),Z2485,Z3821⟩,⟨(R u79 Z756 79),Z1765,(R Z2777 u56 56),Z4025⟩,⟨Z989,(R u101 Z1998 101),Z3095,Z4156⟩,⟨(R u85 Z1158 85),(R u42 Z2330 42),Z3321,(R u85 Z1158 85)⟩⟩,⟨⟨(R (R Z374 u16 16) u136 136),(R u32 Z1504 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3911⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1819 36),(R Z2829 u56 56),(R Z4047 u26 26)⟩,⟨Z1029,(R u120 Z2053 120),(R u121 Z3137 121),Z1029⟩,⟨(R u120 Z1215 120),(R Z2378 u106 106),Z3505,(R u120 Z1215 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
