import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2753375 : Store4 := (node (node (node (node (node (lf 286725) (lf 3288719399) (lf 51132995510293) (lf 3195139)) (node (lf 11745222791) (lf 136902151184553) (lf 9298167940976811344076) (lf 3318163)) (node (lf 4093911067) (lf 7121298999747529801888) (lf 495453140528185382) (lf 123156577386536)) (node (lf 2751782919) (lf 1794255) (lf 67076786634802) (lf 15301697636))) (node (node (lf 2483101701) (lf 1450033) (lf 999917878626533526) (lf 3178789)) (node (lf 10134659219) (lf 35738222026805) (lf 1843423) (lf 3219847)) (node (lf 270353) (lf 55531042086981) (lf 1958123) (lf 15772057652)) (node (lf 26940786647049) (lf 15906513101) (lf 2089207) (lf 138555109113976))) (node (node (lf 2617434119) (lf 12953460905) (lf 8255168603) (lf 3326257)) (node (lf 696341) (lf 106115557187765) (lf 53332622835744) (lf 11275624488)) (node (lf 319523) (lf 13893165191) (lf 9298226494919463764140) (lf 14228676692)) (node (lf 368675) (lf 16040714439) (lf 17114816731) (lf 368675))) (node (node (lf 9740061023700435124228) (lf 32988905898004) (lf 53332555767885) (lf 3195211)) (node (lf 188423) (lf 11732696719620923932718) (lf 486445941139456068) (lf 15436374118)) (node (lf 88255274378863047984037892) (lf 118761216065672) (lf 9372022478413690945710) (lf 123159530176596)) (node (lf 3288703013) (lf 123709085556881) (lf 69827243663423) (lf 3288703013)))) (node (node (node (lf 1106053) (lf 3154436111) (lf 414377900465750036) (lf 3293443)) (node (lf 44531361882121) (lf 1531963) (lf 1135028616763703500) (lf 3195245)) (node (lf 6241296397) (lf 869299194036617376) (lf 1071983720075411622) (lf 15771959336)) (node (lf 6912532487) (lf 1053962173398220994) (lf 2023603) (lf 139653278580836))) (node (node (lf 4630814725) (lf 35737416605737) (lf 1108007568218308758) (lf 3211559)) (node (lf 10403111059) (lf 68723570860085) (lf 17114587355) (lf 9664225296)) (node (lf 6509830161) (lf 14295867589) (lf 68726792429645) (lf 12885450816)) (node (lf 468400752277372964) (lf 14832738445) (lf 16712122552) (lf 468400752277372964))) (node (node (lf 11208302727) (lf 434227) (lf 16846135515) (lf 3309887)) (node (lf 3556941829) (lf 139101174472885) (lf 1013431976714764448) (lf 12886237248)) (node (lf 1368227) (lf 15503843527) (lf 69826438094895) (lf 15302418532)) (node (lf 483375) (lf 53331750412305) (lf 2072701) (lf 483375))) (node (node (lf 11342585993) (lf 828761849185206420) (lf 6510321741) (lf 3342667)) (node (lf 1543675913) (lf 140200686117039) (lf 486445941139210276) (lf 1925283)) (node (lf 125905692598437) (lf 745549) (lf 15973843152) (lf 15772319828)) (node (lf 4094009381) (lf 15101206673) (lf 69827176546366) (lf 4094009381)))) (node (node (node (lf 1204359) (lf 4058562945784431820814) (lf 121510330671253) (lf 3178765)) (node (lf 7674566190327676371080) (lf 8254890043) (lf 69825498701903) (lf 3162479)) (node (lf 414364153214566412) (lf 581699) (lf 57731273498665) (lf 105565196386356)) (node (lf 127004935774343) (lf 7315529805) (lf 1859795) (lf 138553901154406))) (node (node (lf 10000375941) (lf 11215908654132681342992) (lf 1843417) (lf 3244331)) (node (lf 1220629) (lf 68723839311925) (lf 1827023) (lf 125353990062096)) (node (lf 6510092321) (lf 15369543813) (lf 16980484325) (lf 125357211287616)) (node (lf 92919941079177) (lf 7449747535) (lf 8523849851) (lf 92919941079177))) (node (node (lf 13355901063) (lf 417811) (lf 14698569883) (lf 3227973)) (node (lf 117110136283283) (lf 1564735) (lf 1859683) (lf 1597603)) (node (lf 29140078370853) (lf 14564253893) (lf 17114718439) (lf 1925187)) (node (lf 1417379) (lf 1712335) (lf 68726725247036) (lf 1417379))) (node (node (lf 9887797121270329483268) (lf 4228177943) (lf 8389369941) (lf 3260753)) (node (lf 2147663880) (lf 1581121) (lf 1062975421309026468) (lf 16912769148)) (node (lf 125906229502117) (lf 876623) (lf 15973613744) (lf 125359358771296)) (node (lf 12685025453) (lf 12470404363979179180050) (lf 1148555360443678942) (lf 12685025453)))) (node (node (node (lf 1597587) (lf 12819226791) (lf 990909030104334484) (lf 3162383)) (node (lf 1543675923) (lf 12819325083) (lf 140202833862875) (lf 3309935)) (node (lf 855771900466610318) (lf 1630403) (lf 909419) (lf 123157382692916)) (node (lf 26940786663461) (lf 5167947789) (lf 17114800375) (lf 16912449643))) (node (node (lf 13221798021) (lf 11879702673) (lf 136904298930389) (lf 3178801)) (node (lf 5704425491) (lf 4094074925) (lf 53332690051153) (lf 136349106503696)) (node (lf 15101075617) (lf 1630279) (lf 16980484269) (lf 136352327729216)) (node (lf 828755251310133384) (lf 14027448519) (lf 8523833403) (lf 828755251310133384))) (node (node (lf 2751537159) (lf 1482805) (lf 53332555817045) (lf 3211591)) (node (lf 116560313360530) (lf 8523358271) (lf 8634112179769926238370) (lf 15033720928)) (node (lf 55528088969221) (lf 118761216065732) (lf 17114718383) (lf 16912449603)) (node (lf 1532079) (lf 15101206733) (lf 139104999932092) (lf 1532079))) (node (node (lf 1216014783430647814) (lf 4161060886) (lf 123709890928845) (lf 3162463)) (node (lf 12550627475) (lf 35738289143856) (lf 495453140528414790) (lf 105564391079976)) (node (lf 8412526037914533249156) (lf 1679555) (lf 1007667) (lf 136354475212896)) (node (lf 11611185293) (lf 1794259) (lf 1148553160883421374) (lf 11611185293))))) (node (node (node (node (lf 548869) (lf 4228259887) (lf 50583239802948) (lf 3227907)) (node (lf 13892706439) (lf 136352328261812) (lf 1008927827197329612) (lf 3342687)) (node (lf 4093911061) (lf 869299194305118384) (lf 495452590436827174) (lf 125355600674856)) (node (lf 6912548903) (lf 1925327) (lf 2056439) (lf 15772450916))) (node (node (lf 4630585349) (lf 35737416622121) (lf 1108007568621060246) (lf 3227941)) (node (lf 10403094675) (lf 4362575931) (lf 140202833862863) (lf 9663963152)) (node (lf 532513) (lf 55531042021381) (lf 1925347) (lf 136351522422836)) (node (lf 57727112224777) (lf 14832738501) (lf 2023655) (lf 139654620758136))) (node (node (lf 4764917767) (lf 11879653521) (lf 6376087579) (lf 3162431)) (node (lf 3556941829) (lf 139101174472891) (lf 53332488618016) (lf 12080021539)) (node (lf 417827) (lf 1892551) (lf 1957999) (lf 15033172035)) (node (lf 483373) (lf 16040845519) (lf 17114816699) (lf 483373))) (node (node (lf 9731907719) (lf 101716973625493) (lf 68725987057749) (lf 3244363)) (node (lf 1237139) (lf 12953575611) (lf 486445941139456036) (lf 876579)) (node (lf 88255274414894044026257412) (lf 118761216049288) (lf 16040960209) (lf 125358553464916)) (node (lf 4094042157) (lf 1843409) (lf 69827243532351) (lf 4094042157)))) (node (node (node (lf 1204357) (lf 7449468967) (lf 50583239688212) (lf 3326211)) (node (lf 44533509398541) (lf 4228358203) (lf 1135030266232471756) (lf 3244397)) (node (lf 270233571573268492) (lf 869298094524989600) (lf 1108012517094375590) (lf 136350717116456)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 2056419) (lf 15435915366))) (node (node (lf 10000343173) (lf 26941055115281) (lf 15101272277) (lf 3309863)) (node (lf 12013756563) (lf 8389107771) (lf 1827035) (lf 13087408144)) (node (lf 6510092321) (lf 15369609413) (lf 68726792429613) (lf 13087801408)) (node (lf 468396903785332744) (lf 1695823) (lf 136905708208312) (lf 468396903785332744))) (node (node (lf 13355786375) (lf 3959857203) (lf 14832853147) (lf 3350935)) (node (lf 5704425477) (lf 139101174472877) (lf 1013431976714698912) (lf 548899)) (node (lf 1466531) (lf 13893165191) (lf 13503584176538450182222) (lf 15435874371)) (node (lf 876591) (lf 53331750395921) (lf 68727664902236) (lf 876591))) (node (node (lf 756683911430455428) (lf 846776247694688404) (lf 8389402717) (lf 3178833)) (node (lf 2214780937) (lf 17114341567) (lf 129757741859012) (lf 16643981347)) (node (lf 99517145063557) (lf 876621) (lf 15973843120) (lf 136353669906516)) (node (lf 7315234853) (lf 1728595) (lf 69827176415294) (lf 7315234853)))) (node (node (node (lf 1335431) (lf 11879702695) (lf 990910679573217476) (lf 3195149)) (node (lf 7674638256168252850312) (lf 8254906427) (lf 1576312652513886286) (lf 3211631)) (node (lf 10805797015) (lf 680003) (lf 66527500754985) (lf 12080144436)) (node (lf 783718705347707014) (lf 5436448781) (lf 1859763) (lf 139653412798566))) (node (node (lf 11074117765) (lf 106114751783081) (lf 16711950553) (lf 3260715)) (node (lf 172051) (lf 4362575917) (lf 2089183) (lf 126453501706256)) (node (lf 53330676293649) (lf 125908377247941) (lf 15906676941) (lf 126456722931776)) (node (lf 6789194545579406164104) (lf 6375989319) (lf 8389615707) (lf 6789194545579406164104))) (node (node (lf 13356032135) (lf 12550840499) (lf 16846119067) (lf 3293509)) (node (lf 117110136283269) (lf 4362592315) (lf 6913040483) (lf 14227767331)) (node (lf 55528357437477) (lf 14027382921) (lf 16040911055) (lf 1597547)) (node (lf 1532077) (lf 14027448465) (lf 139104127525053) (lf 1532077))) (node (node (lf 112711552868493) (lf 4161159206) (lf 123709890978005) (lf 3293521)) (node (lf 2147647496) (lf 35738356260913) (lf 129757741613220) (lf 17046683683)) (node (lf 125906229436549) (lf 745539) (lf 15839396016) (lf 126458870415456)) (node (lf 11879686285) (lf 1745107) (lf 1148555360443678910) (lf 11879686285)))) (node (node (node (lf 873787397950718084) (lf 11745419407) (lf 990910679573102740) (lf 3211535)) (node (lf 3422724115) (lf 12550824091) (lf 15101321435) (lf 3342703)) (node (lf 999903581619536014) (lf 1728707) (lf 876643) (lf 125356405981236)) (node (lf 22542605918217) (lf 7315628109) (lf 16712130791) (lf 16913358972))) (node (node (lf 1543577607) (lf 106114751766697) (lf 16711885013) (lf 3211569)) (node (lf 46732801122323) (lf 68723570810925) (lf 53332690051105) (lf 138548129792016)) (node (lf 123708011454609) (lf 1468216364241534982) (lf 15906480301) (lf 138551351017536)) (node (lf 828759099802173576) (lf 14966989007) (lf 17114833147) (lf 828759099802173576))) (node (node (lf 1140924421) (lf 32988906012708) (lf 68725987057755) (lf 3227975)) (node (lf 116560313360516) (lf 69823350956079) (lf 1876069) (lf 15301640227)) (node (lf 55528894341157) (lf 972891882010476680) (lf 16040714415) (lf 16913031292)) (node (lf 1532067) (lf 1712333) (lf 1139548160517701820) (lf 1532067))) (node (node (lf 9731956871) (lf 106115288703145) (lf 139103322218709) (lf 3211615)) (node (lf 14698111123) (lf 35738289143840) (lf 495453140528414758) (lf 11274838056)) (node (lf 8412526040113556504708) (lf 1794253) (lf 811091) (lf 138553498501216)) (node (lf 15906218149) (lf 1728659) (lf 9408965512754617893054) (lf 15906218149))))) (node (node (node (node (lf 286727) (lf 7449485359) (lf 50583239802900) (lf 3252619)) (node (lf 13892968591) (lf 136351858458792) (lf 1135030266232520916) (lf 3342691)) (node (lf 6241624097) (lf 869299194305118368) (lf 1108016365720846534) (lf 126455112319016)) (node (lf 3154436103) (lf 1794243) (lf 2023651) (lf 136354743648356))) (node (node (lf 2483200005) (lf 26941189333009) (lf 1108004269683425430) (lf 3309861)) (node (lf 12013707411) (lf 68723839311931) (lf 15101321423) (lf 10939924496)) (node (lf 794657) (lf 11953868503918561476612) (lf 2056427) (lf 138550545711156)) (node (lf 57727649128457) (lf 15906480325) (lf 2039929) (lf 139654889193596))) (node (node (lf 4765048839) (lf 12953460881) (lf 4501428942933745877018) (lf 3211583)) (node (lf 5704425477) (lf 139100906021045) (lf 123709890961569) (lf 12080930868)) (node (lf 811043) (lf 1630343) (lf 69826438291535) (lf 15033983072)) (node (lf 876589) (lf 8781650092566125265038) (lf 16846119099) (lf 876589))) (node (node (lf 11342520455) (lf 846777897163571364) (lf 6510321749) (lf 3260747)) (node (lf 1237127) (lf 140200686117051) (lf 468429893160960036) (lf 1925155)) (node (lf 99517413531813) (lf 647245) (lf 16040960177) (lf 126458065109076)) (node (lf 3288702989) (lf 15101206673) (lf 69826438225983) (lf 3288702989)))) (node (node (node (lf 1335429) (lf 4228243471) (lf 121510599237781) (lf 3350935)) (node (lf 1771031555610981269512) (lf 4094124083) (lf 1826911) (lf 3309933)) (node (lf 414348759649124364) (lf 1597507) (lf 1108016365720617126) (lf 138549740404776)) (node (lf 96218610196615) (lf 5436448837) (lf 2056403) (lf 15772467302))) (node (node (lf 11074084997) (lf 35737416572945) (lf 1777877) (lf 3162411)) (node (lf 14161240211) (lf 35738221977645) (lf 17114587355) (lf 116557896908816)) (node (lf 4362346513) (lf 15369674949) (lf 13429720636300764741676) (lf 116561118134336)) (node (lf 468400752277372936) (lf 5436465223) (lf 16711876792) (lf 468400752277372936))) (node (node (lf 13355835527) (lf 3557187603) (lf 16846151899) (lf 3178821)) (node (lf 5704687637) (lf 139100905971885) (lf 1013431976446263456) (lf 1597475)) (node (lf 1859747) (lf 15503777927) (lf 13503516619794991923246) (lf 15436636262)) (node (lf 10994736881380318609442) (lf 1513254010252525584) (lf 68727664902204) (lf 10994736881380318609442))) (node (node (lf 3020038157) (lf 846777897163456660) (lf 68725718556749) (lf 3211601)) (node (lf 2147663892) (lf 17114325179) (lf 129757741858980) (lf 16644333688)) (node (lf 125906229469349) (lf 647235) (lf 130857723101360) (lf 138552693194836)) (node (lf 7315365933) (lf 6107603027) (lf 69826371108926) (lf 7315365933)))) (node (node (node (lf 1597575) (lf 12819243183) (lf 990910679573217428) (lf 3244301)) (node (lf 7674638256168252833928) (lf 12819341499) (lf 1576329145188302926) (lf 3244399)) (node (lf 10805764239) (lf 811075) (lf 66527500738601) (lf 13087703092)) (node (lf 1035923583015338118) (lf 6241755205) (lf 1728691) (lf 16643981419))) (node (node (lf 11074183301) (lf 11879702697) (lf 2040025) (lf 3309867)) (node (lf 3556941843) (lf 68723839311917) (lf 17114587343) (lf 9664552976)) (node (lf 12953329809) (lf 125908377182341) (lf 15906676909) (lf 12885778496)) (node (lf 828759099802173604) (lf 7449731143) (lf 8389615675) (lf 828759099802173604))) (node (node (lf 1122313) (lf 12148170899) (lf 9224371956933029675162) (lf 3342661)) (node (lf 98966046916740) (lf 69823350956091) (lf 106993846205060452603936802) (lf 14228414548)) (node (lf 29139809902597) (lf 14564335813) (lf 16040911023) (lf 16643981379)) (node (lf 1925293) (lf 15101206735) (lf 139105000063196) (lf 1925293))) (node (node (lf 112161729912964) (lf 4161159190) (lf 139103322218715) (lf 3342673)) (node (lf 1269787) (lf 35738356260897) (lf 1892455) (lf 17046986878)) (node (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 1007715) (lf 15033262176)) (node (lf 15906250925) (lf 14698586323) (lf 1148555360443547838) (lf 15906250925)))) (node (node (node (lf 1089541) (lf 16040452263) (lf 14967054535) (lf 3244315)) (node (lf 1812127763) (lf 16845856923) (lf 15101321423) (lf 3252619)) (node (lf 999903581216882830) (lf 1859779) (lf 1007723) (lf 126455917625396)) (node (lf 26940786663433) (lf 14027432133) (lf 2040055) (lf 17046683755))) (node (node (lf 2617319431) (lf 11879686313) (lf 6376104027) (lf 3260721)) (node (lf 172037) (lf 8389107765) (lf 53332622934096) (lf 139647641436176)) (node (lf 1335331) (lf 1695943) (lf 139104127590605) (lf 139650862661696)) (node (lf 828759099802157192) (lf 16040730831) (lf 16980599003) (lf 828759099802157192))) (node (node (lf 2751537157) (lf 32988906012692) (lf 6510321755) (lf 3342663)) (node (lf 1237015) (lf 8523341883) (lf 55531981545509) (lf 15302156388)) (node (lf 55528894275589) (lf 114362498449544) (lf 140203773452495) (lf 17046683715)) (node (lf 1053944579064430754) (lf 14027432081) (lf 139104060407996) (lf 1053944579064430754))) (node (node (lf 11745239183) (lf 136902151184565) (lf 139103322218701) (lf 3277151)) (node (lf 14698373275) (lf 35738289045536) (lf 4058752127208773959718) (lf 13087604776)) (node (lf 1368103) (lf 1925325) (lf 811059) (lf 139653010145376)) (node (lf 15906349229) (lf 14698569875) (lf 3162371) (lf 15906349229))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228243495) (lf 46734747664404) (lf 3260675)) (node (lf 1187857) (lf 136352328261800) (lf 1135030266232520908) (lf 3178861)) (node (lf 4093812749) (lf 869299194305052832) (lf 1108016365720846502) (lf 11275165736)) (node (lf 6912598055) (lf 1925339) (lf 2023635) (lf 138553766936676))) (node (node (lf 4630683653) (lf 35737416622097) (lf 1108007568620961942) (lf 3326245)) (node (lf 14161191059) (lf 4094124085) (lf 17114603743) (lf 98965710602256)) (node (lf 4362346513) (lf 11953940561512599404548) (lf 1941613) (lf 139650057355316)) (node (lf 216195324652584968) (lf 15906611405) (lf 16712122584) (lf 216195324652584968))) (node (node (lf 10134560903) (lf 1466419) (lf 14967087323) (lf 3277119)) (node (lf 5704687637) (lf 106115557138605) (lf 1013431976714764496) (lf 12885426211)) (node (lf 1351843) (lf 15503777927) (lf 69826438291503) (lf 15301640259)) (node (lf 385059) (lf 1712209) (lf 9372081034554964132026) (lf 385059))) (node (node (lf 11342520453) (lf 846777897163571348) (lf 68725987057741) (lf 3293515)) (node (lf 2214780949) (lf 12953575599) (lf 486444291670442020) (lf 1335403)) (node (lf 95119098552453) (lf 630851) (lf 15906513073) (lf 14227955796)) (node (lf 7315267629) (lf 1712273) (lf 69827176546398) (lf 7315267629)))) (node (node (node (lf 1597573) (lf 7449600047) (lf 119311307415701) (lf 3178761)) (node (lf 2951623176328392572936) (lf 4094124059) (lf 69825498701915) (lf 3342701)) (node (lf 414364153214615564) (lf 565315) (lf 66527500755045) (lf 139649252048936)) (node (lf 127005338443943) (lf 6241787981) (lf 2056371) (lf 136354877866086))) (node (node (lf 13221568645) (lf 11215841098488869093392) (lf 16711885013) (lf 3195179)) (node (lf 7748434236364146507923) (lf 4362575925) (lf 17114587343) (lf 123154966773776)) (node (lf 6509830161) (lf 14295801989) (lf 13429788191944845393964) (lf 123158187999296)) (node (lf 468400752277356552) (lf 6376005711) (lf 2056315) (lf 468400752277356552))) (node (node (lf 11208417415) (lf 483379) (lf 14967070875) (lf 3195205)) (node (lf 46732801122309) (lf 1135012671898730668) (lf 1013430876934635680) (lf 1335363)) (node (lf 1351717) (lf 14027382981) (lf 13503584176538449985582) (lf 876611)) (node (lf 1433773) (lf 15101206735) (lf 68727664771132) (lf 1433773))) (node (node (lf 5167521805) (lf 4228276247) (lf 6241820749) (lf 3244369)) (node (lf 1476558856) (lf 17114325167) (lf 125909249589412) (lf 16912449571)) (node (lf 125905424130181) (lf 745551) (lf 130857723101360) (lf 139652204838996)) (node (lf 11879686309) (lf 5704933395) (lf 572024230268092478) (lf 11879686309)))) (node (node (node (lf 1335443) (lf 16040468655) (lf 972894631594852500) (lf 3326221)) (node (lf 1204243) (lf 12685107355) (lf 15101321435) (lf 3285391)) (node (lf 12819112087) (lf 1614019) (lf 893035) (lf 116560312827956)) (node (lf 1384489) (lf 7315497029) (lf 1126035161941164210) (lf 16644923512))) (node (node (lf 13221666949) (lf 12953460911) (lf 15101272277) (lf 3326251)) (node (lf 5704425491) (lf 8389140541) (lf 1843297) (lf 15771762704)) (node (lf 15100813457) (lf 8412670172895966150788) (lf 16980484301) (lf 15772155968)) (node (lf 792726454291169416) (lf 7449862223) (lf 8523833435) (lf 792726454291169416))) (node (node (lf 22541129293831) (lf 12550824083) (lf 1810525) (lf 3162439)) (node (lf 116558232961156) (lf 4362592303) (lf 15504023779) (lf 15033172003)) (node (lf 55528894308389) (lf 14027366537) (lf 17114718415) (lf 16644595832)) (node (lf 1433763) (lf 123709085573265) (lf 139105000063164) (lf 1433763))) (node (node (lf 1216014781417381894) (lf 3355754518) (lf 139103053766869) (lf 3277139)) (node (lf 1270064576834265106) (lf 35738221944865) (lf 61029808365639) (lf 98967321215016)) (node (lf 8412490009117514285188) (lf 1695949) (lf 1007699) (lf 15772418144)) (node (lf 12684992677) (lf 14295916691) (lf 1148555359906676926) (lf 12684992677)))) (node (node (node (lf 1409359877) (lf 16040583343) (lf 1108007568621060294) (lf 3277083)) (node (lf 3422740499) (lf 1548349) (lf 17114603743) (lf 3187075)) (node (lf 1318945) (lf 1613893) (lf 1941739) (lf 12080472116)) (node (lf 57727649128487) (lf 14832771277) (lf 17114783975) (lf 17047576702))) (node (node (lf 4764803079) (lf 12953460909) (lf 6376087635) (lf 3309873)) (node (lf 434197) (lf 8389107757) (lf 53332622934048) (lf 11274616867)) (node (lf 303139) (lf 15503843527) (lf 139104127590573) (lf 14227767363)) (node (lf 385069) (lf 14966972615) (lf 16980598971) (lf 385069))) (node (node (lf 2751602697) (lf 29140413874196) (lf 68725718605909) (lf 3162443)) (node (lf 188435) (lf 8523341871) (lf 59930162274341) (lf 15435874339)) (node (lf 88253503491431971867082756) (lf 118760544960648) (lf 140203773452463) (lf 17047249022)) (node (lf 1417261) (lf 15101206733) (lf 2089087) (lf 1417261))) (node (node (lf 13892722831) (lf 136901614280873) (lf 139103053717709) (lf 3293535)) (node (lf 119859250946194) (lf 35738154827808) (lf 468430992672604198) (lf 116559507521576)) (node (lf 3154452519) (lf 1695939) (lf 679987) (lf 126459138850916)) (node (lf 1433647) (lf 1744981) (lf 3187075) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17aa3d3c0c701d9 0x15dc20147a98b62 0xba40ee47ab8b96 0x31c12e42e585ca) (w 0x107a3d7c2490f5b 0x9da3d8c5a1095e 0x1a3d9c4ff0afa 0x9ca3dac05900ba)) (q (w 0x5840e682df02fe 0x17fc30286210c62 0x1ede00385fd0c06 0x1ee62c3858d0be1) (w 0x17ac3ddc57904e9 0x129424d83888f7b 0x1efe12482748937 0x108a3e0c5bb0ba9))) (q (q (w 0x161c21347c38b42 0x127419e84218842 0x1f161978416884f 0x2fc12e47c781a6) (w 0x6523e5c2af0f93 0x14c438d47cd8432 0x14c43b147cf8e4a 0xb9c0ee47d18eda)) (q (w 0x134c27c47d385c6 0x1c8c21d87168fab 0x1f662dd85d88faf 0x19823edc5310f81) (w 0xf8c26347dd8d42 0x1f8616487d88fbf 0x169a3f1c2ef03b9 0x1a8431747e58b36)))) (q (q (q (w 0x1fa617585f48fcf 0x13aa3f5c2eb0239 0xd0c28547ed8a62 0x1fc61a184248fdf) (w 0x175a3f9c3290825 0xd1421047f58b76 0x1fe616c85ea8fef 0x1dc23fdc27f0b59)) (q (w 0x8ec0ee47fd8a1e 0x83410482728fff 0x2006194841a8413 0x97a401c2410615) (w 0x14c42ee48058492 0x20262c785d6900f 0xdd431a86810ccd 0x904181480b839a))) (q (q (w 0x203e1a2801a901b 0x432408c2c90bb1 0xa7c2ec481388ca 0x42e086810b08ae) (w 0x18de0e6860d0c6d 0x20561af839d06c1 0x6a40bc1ef03b9 0x17723abc6ed0eae)) (q (w 0xd1421248198a6e 0x203e18c880e9037 0x17aa40ec5270bb9 0x14c42b4481f8b6e) (w 0x208e2de84549043 0x131a08cc0a30231 0x15fc203482588fa 0x18d631a81cc904f))))) (q (q (q (q (w 0x1582414c1910375 0x5940de482b8782 0x9040dd423b8476 0x20b6157825c8377) (w 0x92412e482f8492 0x20ce22485969063 0x20d61e3805506c5 0x173a41bc4570b9d)) (q (w 0xb6417e48398b62 0x20f616c82729077 0x13ba41fc69f0c59 0x20fc3084841865a) (w 0x165a308c071039a 0xf6c1b1483f8b8a 0x15e42e748438652 0x211e2bf825c908b))) (q (q (w 0x1a4a424c2d104e5 0x212e2a683750fba 0x213641e85790ff1 0x180a427c5bb0be1) (w 0x1c31888518d3a 0xb1416681dc90a7 0x1c428866290ab 0x92412d485186ea)) (q (w 0x216634e866290af 0x139242dc24904e5 0x1834305485d82ae 0x183612a80ae8c17) (w 0x172a42fc0b10815 0x15ec27048618a4e 0x55c0d448638806 0x219e16c885a90cb)))) (q (q (q (w 0x9ca434c57b080d 0xac42e7486b8af2 0x21be25985f090db 0x13aa438c131097d) (w 0x14ec1c448738a66 0xc642b8856b0772 0x15c40fa856890eb 0x21e621785a690ef)) (q (w 0x108a43dc5c303b9 0x374078487d8956 0x22061e384c290ff 0x13b2441c5b10b95) (w 0x15dc202488590c2 0x222615887ae910f 0x222e3028603000d 0x64a446c57f0809))) (q (q (w 0x223412f488f8292 0x15c41d08540911b 0xa7c2e748918ad6 0x22562bc82769127) (w 0x20fa44bc0dd04f1 0x18dc34d483f87f2 0x226e06e80ec9133 0x77244ec3970b95)) (q (w 0x31c402489f831e 0x214e42981cc9143 0x972451c5af0b95 0x21b415880c70af2) (w 0x18c631881cc90db 0x172a452c57d04e5 0x172a453c4050aee 0x15d427048a98af2)))))) (q (q (q (q (q (w 0x22b608f80f29157 0x772331c66306e9 0x15dc2e748af8582 0x13b2459c4031163) (w 0x7dc13348b58a62 0x22de063825e83ef 0x1ed245cc24704d5 0x102a301c6050c06)) (q (w 0x15e42f546058182 0x17fc2fe80068f6b 0x17fe23284048bfb 0x12fa45dc465097d) (w 0x149443d48bd824a 0x22fe060840490f7 0x23062e084ad0bf5 0x172a461c48d097d))) (q (q (w 0x3840784895912a 0x37405880ec918b 0x23262dd85f2918f 0x83c2a682d51131) (w 0x9da44cc5e70bd6 0x14c44748cb8492 0x233e19a84ee919b 0x19ea468c0c301e5)) (q (w 0x9723f3c1cd0fce 0xbb42fd48d3908a 0x235e123826891ab 0x173a46cc2bd0f59) (w 0xa6c2cb48db88c6 0x1f7433d48dd853a 0x237e24a87dd86ea 0x22ba46ac5c311a9)))) (q (q (q (w 0x149c2e848af858e 0x238e02f86ae91c3 0x239622b811f0995 0x105a473c14f04c1) (w 0x11c42e748e987e6 0x15c41d0856a91d7 0x23be21785aa91db 0x175c2c781ef04c9)) (q (w 0x1f404941f583ea 0x23ce238840491e3 0x23d621883e306b5 0x107a47bc49d083d) (w 0x17d247cc3f9092e 0x8fc18548fb894e 0x193e350864e91fb 0x16c447548ff8cda))) (q (q (w 0x94c0bb826491d7 0x151c40541d383a6 0xf8c1b149018a8a 0x23f616388fc9207) (w 0x11f4482c3d9099d 0x1c54390849a920f 0xc2c11f87d28937 0x12842664721860a)) (q (w 0xf5424e84cc9213 0x86402781929217 0x243629885d68327 0x46a40bc215102d) (w 0xbc27740818102 0x24462c98264921f 0x9a2489c5510be1 0xf8c2b849158b26))))) (q (q (q (q (w 0x182e3058006922f 0x135c48cc5a30a15 0x1ee03d80929237 0x9a248ec4d309f5) (w 0x127c3e141f783ee 0x248629884f0923f 0xf12491c4d309fd 0x21ec2f9492580fe)) (q (w 0x105c1968176924f 0xf8c1b0492984d2 0x4e43e983089257 0x24be23d8414925b) (w 0xb0e16582c303b9 0x17a2498c4d70a09 0x156443d49338b62 0x1e4249ac5f90bea))) (q (q (w 0xb442fa4937856e 0x15e42d782751273 0xdd442c86509277 0x1f8c49a4651864e) (w 0x1f8e2cf855111aa 0x1754278c58b09e1 0x77417685f490b3 0x160c2fc493d90f6)) (q (w 0x7e40bb45f78bee 0x5240c940338066 0xce0a380328327 0x15820fcc5250b8d) (w 0xc7426c45618a42 0xcde18b833689b3 0x652213c431084d 0x147c2a041958292)))) (q (q (q (w 0x5de0a381768a83 0x5e20bac14702e9 0x51c0bd4179828e 0x171e0a487cc82f7) (w 0x21e22fcc5211055 0x167447747cd8b3a 0x205e0a388169057 0x14b2297c5170a5d)) (q (w 0x5040c5452d8a2e 0xfc618983f08317 0xcea193c30f064d 0x4fc0af433b8622) (w 0x153e28c854e82bf 0x152a192c30f0649 0x14642a6454b8a32 0x135628d84d48a9b))) (q (q (w 0x58a0b0c13f02c1 0x1944144163827e 0x8ee13d823a9053 0x21d20fac2cd03e9) (w 0x76c0e941d583aa 0x21d628c890083a7 0x1a3dbc13f0f6d 0x180400346098c12)) (q (w 0x1e30380068c03 0x732303c62d0399 0x18cc0e6462d8c5e 0x18be32f8374839b) (w 0xdd2319c66106e9 0x199c1ba465f8cca 0xdd633483748cc3 0x13521f8c67707e1))))))) (q (q (q (q (q (q (w 0x1a7c32144d58d0a 0x186634f86188c87 0x19e232bc69f0cad 0x1a7c34846658d3e) (w 0x181e34f86068ccf 0x184a317c69f0c5d 0x1a8434446138d42 0x180635086008cd3)) (q (w 0x18ca316c6a10c59 0x1a7431146338d42 0x196e34e865a8c47 0x19c231ec6970c79) (w 0x1a5c00346718d2e 0x73634b81cc800f 0x194a32fc6970cbd 0x1a0433946538d02))) (q (q (w 0x19de340867e8ce7 0x1982304c6810c11 0x192c31346618d02 0x185e32586168c4f) (w 0x6a320c64b0c81 0xc6c00d437f86fe 0xc5e18b801a8637 0x6a325c6cd0035)) (q (w 0xc3400d46798ea6 0xc6618c801a861b 0x6a18ec31d0035 0xe1400d437986f2) (w 0x19fe37e801a870b 0x6a340c7490035 0x1cac00d46858e82 0x1a463ad801a8d13)))) (q (q (q (w 0x6a34bc75f0035 0x1d1400d469d8e9a 0x1a8638a801a8d3f 0xe2200dc6ab0035) (w 0x1b441c440198032 0x3e00783888d57 0x1aaa00ac0150711 0x53426c43898dd2)) (q (w 0x192e09e864a89b3 0xc3233cc6e70cf1 0x53418e430d8d9e 0x13560a284d4863b) (w 0x1a0233fc6c10cfd 0x1b5434246818dba 0x1a2636486888d0b 0x1a5a348c6f10d21))) (q (q (w 0x1b8434e46978dea 0x1a7e36c869e8d3b 0x6a350c6c50d41 0x92c429401b8d4a) (w 0xcb41b1424d849a 0xb40bb46a587c6 0x1d5a355c26903ee 0x1e5c00780150032)) (q (w 0xf8c19883628d9b 0x5b412a82688da3 0x1ba621684168dcf 0x99237ec29f05fd) (w 0x74c1298715806a 0xfbc1f6885083a7 0x1d0623286048e57 0x13923a2c0c101e5))))) (q (q (q (q (w 0x1643954749829e 0x1d4e24684288e9b 0x17d23adc82704b9 0x74c133475f8b76) (w 0x15404a41d384a6 0x65c0a78033035e 0x209e06f888a8067 0x18d2477c18309f5)) (q (w 0x9c416e81a902a6 0x123c40f490185be 0x24fe05e80f2903f 0x6b24a0c1831239) (w 0x21424a1c0f104e2 0x4fc0d4494581be 0x38c05749478282 0x1ac24a5c3fb1293))) (q (q (w 0x1824480494d826a 0x3b402e805901be 0x1743a649019286 0x119406080f3080a) (w 0x253e070860a8e9b 0x3cc07880c5016e 0x37c05b80ec92a3 0x17402c860a92a7)) (q (w 0x9d24a8c95312a2 0x18c24aac0df04a2 0x47c44d495782fe 0x256e24784be92b3) (w 0x12cc3af495d88b2 0x16843af495f8b42 0x258e22b84be92c3 0x17624b2c4a90d99)))) (q (q (q (w 0xbac4b049678b7e 0x256a4b5c4b312d3 0x39418b495b88ba 0x25b62c482550846) (w 0x9ac01981ef02ed 0xcbc25f848d12da 0x65c20a841708ae 0xc92019c42d07e6)) (q (w 0x25b627084e302b2 0x3b24b7c0b30219 0x18c24b8c0df0166 0xb4c16b89430c06) (w 0x251c17f82b305fa 0x60c27f460392e2 0xc324bac4d312e7 0x1ef24bbc0d101a6))) (q (q (w 0x107c212848d01ba 0x1ec23dec5a30686 0x11fc3f94979867a 0x25f6069841492f7) (w 0x25fe25884ab0d99 0x25f24c0c0b30c11 0x38c366831908ee 0x107c2118345067a)) (q (w 0xfcc4bd897f0dda 0x5400c86889307 0x5434b4985801e 0x1e4a4c3c79f001e) (w 0x25d43c984b312c2 0x1ea4c4c3390686 0xbac183498b80c6 0x51427186da931b)))))) (q (q (q (q (q (w 0x384413498f827e 0xd0c1758792904f 0xfcc216841f1312 0x105446384229313) (w 0x130c2608457091a 0x3943fb499187e6 0x3444c9c7570fef 0x10b42098415065e)) (q (w 0x2f44a7499587e6 0x253e079897101e2 0x130a4c1c42d1305 0x734323499788c6) (w 0x172a0e6c28b05c2 0x10b420a49998a3a 0x173c2d988de9337 0x17a24cfc839133b))) (q (q (w 0x198446f86350516 0x206e072881a9343 0x173a4d1c24f0b01 0x269e15589a58b6a) (w 0x105a4d4c5a10bf5 0x3943ab49ab8162 0x8142f449ad81c6 0xc3c20149af8406)) (q (w 0x8142f649b18626 0x1042fe49b38406 0x137c07881ab0282 0x100c02f80c5016e) (w 0x19cc1f683cd080a 0x14bc343868d0c5e 0x130c25f8391075e 0x79c09285171362)))) (q (q (q (w 0x26de2a1856e936b 0x72c11849b98bd2 0x25441ba41c5838a 0x14e417289609377) (w 0x2c407949bd8fea 0x27064a88674937f 0x6aa4e1c28704d9 0x271602c80f10082)) (q (w 0xf344e3c05f0e89 0x130c25f83af1382 0xc844c789b1024a 0x18ea4dac9b510c6) (w 0xe44118852f0cd2 0x1a1c29749c183ce 0x79c1c889c98c5e 0x1740d549cb8a2e))) (q (q (w 0x272628b89c8939b 0x27224e7c7d3060d 0x21ac4d749d183ce 0x179a435c2030402) (w 0x274e2ba84d30a9a 0x275611886070c71 0x275e1e6862f0cd5 0x25b24ecc2dd04e5)) (q (w 0x19b43278633062a 0x66413949db879a 0x277627084e90afa 0x276c33a86410389) (w 0xb444ee838d079a 0x88443589c1060e 0xb744ea41c585e2 0x13a44ee81e113bf))))) (q (q (q (q (w 0x27044f0c9db071a 0x4d443586a30d6a 0x71616482f1038a 0x1ad62d18343083d) (w 0x7161d7848f0389 0x26224f1c1e70a5d 0x26343b787930b46 0x19a44f1896d09a6)) (q (w 0xb241e6866d0c9e 0x18f411849898442 0x277433e81e10406 0xe341c8849509d2) (w 0xebc246898906d2 0x25a435e463d85e2 0x714246863d026a 0x66412789d8838b))) (q (q (w 0xc5434384e50c0e 0x272429786cb061e 0x182c32a463d8a2e 0xc3c013867d864a) (w 0xc540ac88509313 0x262427084e90a36 0x264070863d131e 0x1bcc4a74851891e)) (q (w 0x14bc3fa868f0eba 0x43a4ecc2c90a4e 0xc540e688df0886 0x262427089dd0a36) (w 0x38442889d9131e 0xf2c07980f10132 0x17c045822b044a 0x12fc1d782f1038a)))) (q (q (q (w 0x146c4b641c58986 0x193c33489e313b6 0x108a4ecc3cd0cda 0x27724edc3f3085a) (w 0x6644d7883d13be 0x263c2be857503c2 0xe341c884e109d2 0x3c24efc9d906d6)) (q (w 0x21461e580f310a2 0x277c02f822b044a 0x9da4efc3af091e 0x3ca4f2c0f1033a) (w 0x17427489e7804e 0x37c070860102b2 0x263c4b6857d13ca 0xdcc327866913c6))) (q (q (w 0x27661e689d90cda 0x19ee300867b0929 0x5644f280df01c2 0x1384274898f0afa) (w 0xd9c1b4838d0722 0x276a4f4c3af13b2 0x1cb439e80dd0b42 0x27a402f822d01e2)) (q (w 0x130c4da81c513be 0x71609284bf091a 0x138a45cc14f1171 0x250439949df8a36) (w 0x168442785430aa2 0x8ac42849e98e7a 0x123c1d789e100be 0x1bbc3cc82f110d6)))))))) (q (q (q (q (q (q (q (w 0x1d641d7848f1396 0x21462a685e88457 0xe344ec49e18b72 0x1cec11682d913ba) (w 0xebc24789cb0456 0x15f427f422b8eb2 0x27943c8819d1397 0x37419c834301e2)) (q (w 0xfcc21689db083e 0x1db411587a50b42 0x130c25f848d038a 0xdd20e2c9b5024a) (w 0x145c29482310c82 0x12442e589af03c6 0x8ae2d88839091e 0x26d6101820104f1))) (q (q (w 0xc544ea828d0b01 0x78c18986cb0e9e 0x16c441c822b135e 0x276610182728457) (w 0x8aa4ccc5171331 0x4fc41e81ab00be 0xdd44a881410286 0x130c1d789991362)) (q (w 0x16c42e58529091e 0x88417989b893bb 0x134c2c049eb8b62 0x202c4d0824f0a9a) (w 0x6aa4d0c6610d32 0x26824f6c141027e 0x16024d0c65f07e2 0xc4c18a84e51172)))) (q (q (q (w 0x3844f689891342 0x3cc07880b10132 0x27744f5822b00be 0xa7c0f185270a52) (w 0x20e424785cb135e 0xebc1e389990b62 0x14a41e6422b8986 0x18fc2da86730b96)) (q (w 0x22e64cc823113aa 0x14ac4d0c1e30ba1 0xebc4cc874c93bb 0x218a4f5c9b10986) (w 0x27ac4f7c5290642 0x27c633983cc93d7 0x27ac0e382310c7e 0x27bc26183af13ba))) (q (q (w 0x27c64f8863493d7 0xebc4cc899f054a 0xa944d249f39362 0x27ce4f984c2934b) (w 0x13f436f85510ad9 0x195c333833b0a9e 0x263c29383cd0cd6 0x50400281450de6)) (q (w 0x8844f5822313e6 0x130c1d783c713ba 0x22e227ec9c713de 0x22e626183af13ba) (w 0x184c300807112dd 0x17402c83cd0cda 0x222c33783cc8c27 0x37c0ac80e112df))))) (q (q (q (q (w 0x110c30980f10356 0x27ae1d7899911be 0x22bc4f9c1351319 0x1d4439486a90eba) (w 0x27ae26189eb0d9e 0x14a41c688ab0b95 0x7fc10089ea9157 0x22ac4ee82211172)) (q (w 0x18fa45cc1250986 0x139411883250ca6 0x409f8145038e 0x130c45589dd1172) (w 0x26644f8463f824a 0x269426188ab075e 0x23fe47f83cc9173 0x4fc0a284e5064a))) (q (q (w 0x18fc11188b90002 0x130c45583af13ba 0x168c4ed463f824a 0x38444548b98f26) (w 0x19dc24a8373017a 0x26644d386350c62 0x3cc07889ed0132 0x13f431f805f044a)) (q (w 0x49426183af0456 0x1cf20e2c1c513ba 0x53c4e1422b8966 0x7160e288bc89fb) (w 0x247231fc04309fd 0x27924eec2050402 0x18ec127860101c2 0x1e424f5c23113aa)))) (q (q (q (w 0x1cea4f8c5f70aa2 0x31407949e993d2 0x138a4fbc05d13eb 0xc8439549f989a6) (w 0x27ee4d884050816 0x13e24dec2c91379 0x279a4fec3b3076e 0x26430549e780ba)) (q (w 0x6840ac80f301e2 0x22e645c876e93ff 0x138a31fc0410c7d 0x26d40d0857d1382) (w 0xc92500c0f113ca 0xe444f14a03871a 0x281e25987a4940b 0x28260e389c1131d))) (q (q (w 0x24663c983431231 0x1382505c5510ae1 0x27fc4e64a0d89a6 0x2736343868f0bfa) (w 0x283e1b783690799 0x28461ca839b09d1 0x1802509c3f31335 0x18ec0708a1581be)) (q (w 0x6840ac823101e2 0x279250bc13f03c2 0x15f428d89e7128a 0x27444c784e309d2) (w 0x23a4a2c9c51422 0x180430d80790212 0x3c407980e101be 0x4fc0d08159142e)))))) (q (q (q (q (q (w 0x12e421e8491128a 0xec42a6408f8976 0x279c44585e70d2a 0x13a44e280df0aea) (w 0x285c50089f909c6 0x42643589c11412 0x12ee4b6840109c1 0x195434d8a0513a6)) (q (w 0xe3c0cc89ff139a 0x2514138881e92db 0x38406f896d0356 0xf2407880f313da) (w 0x426260810900be 0x23a4a2c5390fa5 0x163c2ec408f90d6 0x4224b6c2c904d6))) (q (q (w 0x4940e2808f1366 0x1384164881c811f 0xc543ac87290213 0x71422b808f061e) (w 0x20761cd89d0811f 0x18cc16a869310a1 0x27e42ba851b1016 0x235a428ca1109c6)) (q (w 0x3cc41e80b1050e 0x21440a781a10332 0x10f4248881d131e 0x4c417881c5032e) (w 0x214604782290446 0x145c4f186370d1d 0x147428c85e691af 0x12ec2ba85e69367)))) (q (q (q (w 0x195422e880b0762 0xbec16a88d70c6e 0x3cc05889c3053e 0x65c0a7813f0342) (w 0xe3c114822305e2 0x12ee4d981310982 0x235c40e82d5103d 0x27e42ba8898903b)) (q (w 0x20764d9881d09c6 0xb542ba88d709c5 0x20741d885ed0bce 0x50c41e481d871e) (w 0x12ec40e88998282 0x4c40e288510982 0x12ee04782290446 0x207616a85b90bd5))) (q (q (w 0xd9c1b9863d09c1 0x12ec1b6830f062a 0x23e04782230452 0x1e6439a87e10f39) (w 0x18f620089888977 0x281c428c5510bed 0x27a24d9c7a50f22 0x150c4a049c18456)) (q (w 0xbac4d989d18bee 0x27044b687a5140e 0x53c0d080f30162 0x2cc31e496d88ae) (w 0x94431e84e49383 0x27144f280ed0afa 0x18f427449d39422 0x2714445868b13c6))))) (q (q (q (q (w 0x3cc4e980df1422 0x27aa4f3c0f3017a 0x9cc10182e10386 0x191c4f184e30afa) (w 0x17c0ce8007139a 0x274c06f89e700ba 0x4944b689c51422 0x71404784570976)) (q (w 0x1bcc3f086c68977 0x1f843ae46478dde 0x191c25d87590e52 0x12ee04781c508ae) (w 0x1544323c3430a09 0x274e269863e92db 0x13a44f180b31399 0x3c4076819d1382))) (q (q (w 0xd72059ca11138a 0xa7c17d49cd87ce 0x1e644af879c93cf 0xbec16882d30c62) (w 0x2c4445826d053e 0x3c407980df01c2 0x88c0a781a102b2 0x100407941a18452)) (q (w 0xb4c139819d0cfa 0x138c2be851b0c6a 0x182434789e309d2 0x284411482230c16) (w 0x100602e893e833b 0x271405980df033a 0x7140cb82870342 0x12ec09882f1011e)))) (q (q (q (w 0x16ec29385d48167 0x1bbc379898f033b 0x1d740ce84e08343 0x2cc18783150eb2) (w 0x71422b808f0342 0x13041d885e6811f 0x145c4ef40b38922 0x68616a82fa833b)) (q (w 0x12ee24a83cd0981 0x23a33ec039062d 0x1a02047c1c508d6 0x1f1c20a834501a2) (w 0x7161f9842d084a 0xfcc07680b11335 0x18241518634927f 0x3cc16c805d05f6))) (q (q (w 0x10542d080b10f12 0x1b6c3c0842d038a 0x37c06e83f30e8e 0x88c114893f01c2) (w 0x1744a749df88ae 0x198c1ba888b13c7 0x24fc4b880b301c2 0x1e242d7845d08d2)) (q (w 0x1cc416487d90bb2 0x1d1c36d878113be 0x16446249df88ae 0x27a62d780b2918b) (w 0x1e1c4ef84650ec5 0x277e047846b024a 0x6aa4ffc9db0ec5 0x3cc0c18a01804a))))))) (q (q (q (q (q (q (w 0x18242d1805d0efe 0x1b6c06e80df13fe 0x1822502c8c50e8e 0x2794078825100ba) (w 0x1b6c3c08635140a 0xbea502c8c50e8e 0x4c450282d30546 0x2712502c2290446)) (q (w 0x18c4304862302c6 0xfb424a49c58c6a 0x13542a685810bd2 0xbec13982910306) (w 0x1a0c34d82d3049e 0x27dc4a98951138a 0x130c24683af140a 0x4c41118229097e))) (q (q (w 0x1d1c36d878104b2 0x1b6c4f1860a89ab 0x278e06f88c50e8e 0x14042be85e504e5) (w 0x1dfc0c1833b09fe 0x27fc2d085a30f12 0x231406e89e30cba 0x3da2f2c3af091a)) (q (w 0x1874337810f141e 0x275444581e503c6 0x93c128805d00be 0x17944da89e501e2) (w 0x1e0446284bf0986 0x49426a87470db6 0x172a0f2c08f13be 0x27141e585b50a5a)))) (q (q (q (w 0x79c4d049c58462 0x25344c687889343 0x7fc112886b115e 0x8963c186dd0442) (w 0x1f4a4e2c9a11389 0x25344f5830703be 0x1e244ae83750796 0x27143c382c912d2)) (q (w 0x1e0c36e8259044a 0xebc24687310f02 0x18ec4a8868f0986 0x1b6c3a389530c02) (w 0x27dc11084bf118a 0x277c26a81e5024a 0x15442fd408f811e 0x56402e81ae83cb))) (q (q (w 0x13562168412844b 0x1d9c27083f3063e 0x1fc24a9c5170a36 0x3b24e2c3f3085a) (w 0x13a450882711382 0x251c0a981ed0352 0xdb425d49c1918a 0x180c234866b0d06)) (q (w 0x2704303863708ba 0xb5c16c805f12a6 0xa2c4a384571286 0x23c23282ff05fa) (w 0x1db406986908977 0x16842a8850c8d07 0x374255842092a7 0xc5c0768345002a))))) (q (q (q (q (w 0x105420980b101a2 0x1b2421687c712f6 0x198c1d583f30e6e 0x1ca439a872d1116) (w 0x1ea4e0c8c50e76 0x1a0c1f38245026a 0x2cc4c3407b8d76 0x10944ed83cd077e)) (q (w 0x160c2d785bd1322 0x19bc2ec842d07e6 0xfcc21684130652 0x374068807b0fb2) (w 0x1a0e50980b101da 0x34434182c900f5 0x1d6203dc88b1426 0x42618783150212))) (q (q (w 0x1f642ec89e90edd 0x1d9c3b686630592 0x15402f807a8d07 0x424462888b0d06) (w 0x2c4509407b9382 0x222c341807b01e6 0x11a44b889c10212 0x251c112846b08ba)) (q (w 0x12ec22b808f118a 0x6bc05884fc80f7 0x119403d410981e6 0x51c33e407b824a) (w 0xd14143826508bb 0x276c20984210b12 0x34407680dd085a 0x12fc2468a130162)))) (q (q (q (w 0x108225dc3f3032e 0x19f606e84fd891a 0xd1435dc0ed097e 0x105405880d10d12) (w 0xa7c17f842d0f8e 0x1cb225dc3f30976 0x12ec39f87670c06 0x26464a182fc8977)) (q (w 0x2612084c1970211 0x23c25d49858e6e 0x25d434e44bb80f6 0x1aec2d18339068a) (w 0x3b406e842d13b6 0x284c05880d301a2 0x255a4bac4bf091a 0x17c4cf81ad057e))) (q (q (w 0x25c4445866f079a 0x130c25f83af118a 0x1b4c455866f934e 0x130c11287670e7e) (w 0xf2c09a86ac92af 0x1f4c11b8683060e 0x23144b881dd1116 0x177424785bf0a72)) (q (w 0xb243ec876f0bb2 0x130c25f89570eda 0x1cfc3698769044a 0x1ec04789750daa) (w 0xa7c4cf44bb8976 0x218a4abc1090d07 0x25ba431c38d0722 0x3cc1f7805900be)))))) (q (q (q (q (q (w 0xebc43180c1080a 0x27dc4d884c3097e 0xce427e496f928e 0x1e404644fd81ba) (w 0x1e9450387e880f3 0x1ec047896e92e3 0x12ee09284bb12df 0xbfa4bac28b04e9)) (q (w 0x110c30949c1856e 0x1ca44cf8633057e 0x266404789471382 0x22ac02f83cd0cda) (w 0x1ec26184bf075e 0x264439489568c27 0x22ac25f83af1332 0x1ec04786130986))) (q (q (w 0x280c1c688fe8c27 0x139418a860291ff 0x185c33a4603833a 0x185e1c98071079a) (w 0x19c400383670799 0x27422180f70c3e 0x2c40768617021a 0xacc301814f1386)) (q (w 0x42402c805f11fe 0xbfc17e829f0516 0xebc1128947032e 0xdfa003c4c3097e) (w 0xcf421080e301ca 0x11dc21689850f8e 0x1b2439d83f308fe 0x12fc24680070e5a)))) (q (q (q (w 0x184c03d84bb011e 0x173c2d98494800f 0x5fc0d441099072 0xb7c1b984948887) (w 0x12fc1d789470cde 0x269c31689990986 0x42415f8999128e 0x12ee25f84c3075e)) (q (w 0x1d2c1f9842d0f79 0x152c4ad862f0e7e 0x66c49184bb0422 0x269c15f862d0886) (w 0x199c03b833b0212 0x19ac30c86570cca 0x16402f83cd0cda 0x12fc1d78225128e))) (q (q (w 0x1de26188ab1332 0x16bc084c5a10fd1 0x20e42e7899f0eba 0x18b2221c999091a) (w 0x5fc03c44bb82fe 0x12ec30d866d079a 0x54c4d38443020e 0x3cc0d781ad0082)) (q (w 0xebc4a3807701e2 0x130c4558999097e 0x24644b089b280ef 0xb4426884d302fa) (w 0x26c13a858104ee 0x123c21f844101da 0x12343008633142a 0x1e61d783cd0cda))))) (q (q (q (q (w 0x3a406f89010cf5 0x15f40cd827704e6 0xda41c884e109d2 0x23fc02c894700f2) (w 0x1e611283af00be 0x26e28b851b09c1 0xebc02f88ff00f2 0x19a42974079844a)) (q (w 0x13941e681530cda 0x1e418a836709c2 0xebc112805f11fe 0x11062dc85e880f3) (w 0x110e45c896912e1 0x222c34d89e10c61 0x3c40798099129e 0x13a64ed873e8977))) (q (q (w 0x12ec32a8a030135 0x5fc22184e9129e 0x16242c789430306 0x374112894704d6) (w 0x2c40d680f10082 0x6bc0a9814f01e6 0x60c2d187908137 0x26c164876d13b6)) (q (w 0x1e407881ad01ba 0x12fc03b83af091a 0x1ec04780070986 0x105c1d18486800f) (w 0x1e62ab884e80ef 0xb3403dc5390fe9 0x1e4b780068137 0x1a221c1d303b9)))) (q (q (q (w 0x3740e24007824a 0x4c44e041c5927e 0xa7c3ec87870977 0xc62274c13105fe) (w 0x25843c3454b8032 0x115c25f848d0976 0x4c417e82d109d2 0x12ee0038731011e)) (q (w 0xbf425d82d90f11 0x1c04787310262 0xe341c887aa8977 0x12fc1d7874d09d3) (w 0x1b6c3c084630986 0x7143b146038e8e 0x16843f087870c06 0x149c12285728c27))) (q (q (w 0x24ec02f85cb0d62 0x130c1e385e501e2 0x168430184bf091a 0x180c4de87868c07) (w 0x184c22b84bf091a 0x12fa301c7830dba 0x24fc23584c30bca 0x1a34296461387fe)) (q (w 0x13a40f686198cc2 0x118c26188390b96 0x186230dc5b112ba 0x172c24781ed0722) (w 0x115c26184bf1072 0x2cc30d87630c26 0x1e243a387810b62 0x1a6c2a646138c06))))))))) (q (q (q (q (q (q (q (q (w 0xf2c4a689ce8c37 0x25441ba84610986 0x8dc0e2876312ba 0x16bc2df80b303ba) (w 0x17742ec85390b06 0x1b6c3c087830dba 0xca30fc2c90e8e 0x2c402f86b1129a)) (q (w 0xffc2f280ed01e2 0x1812019c3c70dba 0x17964a88375071a 0xebc24780330ec6) (w 0x187c22b84c3097e 0x1e2430987870592 0x1d1c36d87810c06 0x23c00384bb024a))) (q (q (w 0x17ec0c98428800f 0x162c2c884b30067 0x65c4a985510a0a 0x149c2b9408f8b46) (w 0x1d8c0d287448977 0x144c3bf85a3038a 0x20ec3c446038a2a 0xd0c301808f811e)) (q (w 0x145439885130efe 0x230c20f4603800e 0x1d8a302c3f3085a 0x168c0d286050e8a) (w 0x1454289877f0686 0x1cc43018457011e 0x1454289877f0686 0x54447408f800e)))) (q (q (q (w 0xf440e780330952 0x23b4448858b0b22 0x15443f085050ae2 0xce1a185a312a6) (w 0x8fc2c582e50be5 0x168c2a880330a0a 0xebc2f240338686 0x1e244ae84bf0986)) (q (w 0x7143b184650066 0x1e043c186dd032e 0xce2d187470db6 0x8fc04d88ed0901) (w 0x17cc2f882e5088e 0x6962a885050b16 0x91418389450ae5 0x1e1c358894d0592))) (q (q (w 0x25441ba84e90796 0x12fc26183af078e 0x1d8c0d2878912ba 0x23c01984570c0a) (w 0x1e043c186dd096e 0xd0c2d187470db6 0x1c28a85130efe 0x16cc2e74007824a)) (q (w 0x23e15281a08067 0x68611182290c69 0x17420d2c2db05f9 0xadc4ce82b70a52) (w 0x1d543ca84c3075e 0x10a42c88504838b 0x172a240c3430aa2 0x11ac0e245e58a52))))) (q (q (q (q (w 0x71600387850e72 0x12fa301c2d705f9 0x7160e2861388d6 0x88c11485e51015) (w 0x16c4248848f05fa 0x11ac3fc89a505b2 0x1e5437581c50b62 0x1c39c87850eaa)) (q (w 0x64c2c585fa838b 0x15444a984810a0a 0x24a20c9c3430b46 0x1f1c12a80d103ee) (w 0x1bb424682871326 0xd6a0fbc3f30f8e 0x1b341ed861f8652 0x107c21284a9008e))) (q (q (w 0xd141f985a112f2 0x1956232876a8c5f 0x110a332c3ed0805 0xe7c2ea444390aa) (w 0x85436685370ade 0x213c2f984a9095e 0x16ec04d84430ab2 0x1e843cb86ed0b42)) (q (w 0x3044fd4443850e 0x1e54375805d00b2 0x10b40fb46678e8a 0x1bac23089ba83ef) (w 0x1dac33387550f2a 0x65c248848f03ee 0x115c4bf899483ef 0xfcc216897b097e)))) (q (q (q (w 0x7dc25f87a10caa 0x71422187a30f0a 0x10820e2c007032e 0x24d20fbc9ad12fe) (w 0xbac2fb444385ca 0x8dc17289268ccf 0x134c2724669847e 0x19be3a2876a8cd7)) (q (w 0x64c3c782eb13a1 0x14440cb848d0f46 0x65c3d181930f1e 0xe442e54671891a) (w 0x19ee26189d70ceb 0x1d543ca85b108d6 0x16f436646b180be 0x1f4c29c80730bae))) (q (q (w 0x1e5c37687a1060e 0x22bc3588135048a 0x254049807d00fe 0x1ae412283e7026a) (w 0x1e5c376805500be 0x1e54043867a80e7 0x1daa03ec46b0eaa 0x3844ed888b13ea)) (q (w 0x1d5437580dd01be 0x1d543ca866301e2 0xf2c03e86b8810f 0x11ac2d884c3010e) (w 0x38419d84fe80fb 0x3c4043c18309a6 0x1e3c2f286630cb6 0x16c4235807d0b46)))))) (q (q (q (q (q (w 0xf1203ec7550f2a 0x156c042833d07a2 0x16fc2de81dd0d9a 0x17742ec85370a72) (w 0x10a2042c7970dda 0x260c337409590fe 0x198c32d80868bcb 0x196e09a8306810f)) (q (w 0xf2c35c867b848a 0x1f4c07880870986 0x168c2eb878f0a72 0x21422b85e50b06) (w 0x1bb403e87a10592 0x12343aa87970f2a 0x1f6338848f0922 0x11ac3d082c90109))) (q (q (w 0x1814337408588ae 0x14443c783430b46 0x123c039807d010a 0x1e1424686710922) (w 0x13fa039c1c5000e 0x134c2888941076a 0xfcc35a407d8306 0x21425f4087885a)) (q (w 0x21603981c5000e 0x1b322f2c34306c1 0x1772302c3d107b6 0x1e84164853712c6) (w 0x1cc042897f0c26 0x1e0928007038a 0x12fa039c5bf0bad 0x87c49e4085875e)))) (q (q (q (w 0x71604d8961109e 0x1432337c2d90f51 0x14e42eb46718aaa 0x1172358c1dd10aa) (w 0x162c28246b5802a 0x24d23cbc5f10e9b 0x123c33047bd85de 0x88c30147e18922)) (q (w 0x124424786628c07 0x21fe2bc883c8ff3 0x1432448c5430bd9 0x130a45cc553067e) (w 0x93c13948c388ae 0x1e7c00c898691ff 0x2406259876e8f3f 0x24661f9842f0829))) (q (q (w 0x12fa493c4b30eb9 0xf2c261492988c6 0x8fc11b81dc9277 0x52c0a38264927f) (w 0x251604d82e49287 0x16a24a6c93f0605 0x157c2fb494f8b3a 0x255e19c842892a3)) (q (w 0x1644285496381ba 0x91435b49698852 0xcf41a2854a92df 0x25c615b82fa8a97) (w 0x1f1a4c1c0d10631 0xd0c210498787e6 0x874447499181ba 0xd824c9c50b0a0a))))) (q (q (q (q (w 0x1362031c06307ce 0xbc1ac49958a46 0xcdc1ac499d86c2 0x26ce0688416933f) (w 0x108238ac71504cd 0x16742d34897912e 0x26f600389bb886a 0x179a4e0c3fb0635)) (q (w 0x11fc3e049c38b62 0xbbc2f949cf8a6e 0x16642d349d18ab2 0x74e0e9894c93bf) (w 0x23ca4a6c2b505fd 0x277417e48f38182 0x26c439f49dd85ae 0x8f411a81dc93c3))) (q (q (w 0x13024f1c56d11aa 0x15444f149e593fa 0xc9c329868c93d3 0xc843d549eb8a5a) (w 0x21426149f58a52 0x209c0c48276810b 0x27f631a86310c12 0x27fe27c81890675)) (q (w 0x27941d883ad09f1 0x2796254841e875b 0x102a4b6c5a112d9 0x13ea501c323018a) (w 0x16bc2ba85fb0a86 0xac42e64a058b9e 0x122c1bd84849413 0x5de196817686f7)))) (q (q (q (w 0x1d2242c12b1175 0x24c0f980310752 0x12342f540318122 0x24629885d480eb) (w 0x154433441f38b7a 0xa5c07f43a98b3e 0x20de14f88368917 0x1fd2508c5330ae5)) (q (w 0x156416183030aca 0x14e42ee45659192 0x285e24687f6942b 0xc9a0bbc32f02ed) (w 0x13b250cc5fd0c9a 0x13b250dc53502e2 0x135c2754a1d89ae 0x28861f98424943f))) (q (q (w 0x288e06980d10cfd 0x104a2b2c9450ac9 0x10d42d54a2587e6 0x10dc19684128b57) (w 0x28a61f18572944f 0x28ae15a89a105fd 0x28b621883e30999 0x10fe21e843f0809)) (q (w 0x28be0a0814304e5 0xc3c18984710805 0xc4c06384069463 0x9ec4014a33861e) (w 0xc1414c88169007 0x30420343058616 0x205e18783130617 0x28d620980370829))))))) (q (q (q (q (q (q (w 0x1d1251bc18304ed 0x4940764745824a 0x23aa51dc0c11473 0x13243a14a3d856e) (w 0x1cfc06e81131476 0x108c054830d146a 0x1144225859d089e 0x29061878740947f)) (q (w 0x1cfa521c1250985 0x10bc3a18a459482 0x28fe51f8a478866 0x3b24d8c4631361) (w 0x292e0928a49817e 0x1cfa526c13101d9 0x26c439f4a4f880e 0x294e15b883894a3))) (q (q (w 0x105252ac5590bed 0x205c39f89770856 0x131a52bc44b08a2 0x35252cc3e30862) (w 0x105420980a3006e 0x132252dc44b08a2 0x28cc39f842b0272 0x112c2278a570e26)) (q (w 0x176414f87c88993 0x4243ae4a578eb2 0x160452b81098b62 0x114c18a83130492) (w 0x9aa52ec44b089e 0x3ec22e846b1126 0xc541898581048e 0x1cfc4bb84190212)))) (q (q (q (w 0x113c22884531362 0x20443ac48938896 0x114c52e87131126 0x132626487430896) (w 0x2c44bb882f0e25 0x112c2288a451336 0x1d743f1874a9023 0xbec27082d90a1e)) (q (w 0xc5418787510d9e 0x7f429385310e8e 0x17642ea829f1127 0x266e225844f08a6) (w 0xfa42654a458eb2 0x291408f81270d52 0x20443a1844b089e 0x1cfc519871287d3))) (q (q (w 0x28fc1f487549023 0x1cfa1f4c4c90e52 0x25f452d4a3f9462 0x1144518873f0856) (w 0x3ec18683e90896 0x125416b87e688a3 0x20e44d28a2b05f6 0xdb423582b7097e)) (q (w 0x4ac1b9874f0d96 0x22e045861086e7 0x28ac17d82ff05ae 0xadc261810f134a) (w 0x11443a1812b08d6 0x1b2c264872907d2 0x3d41b380030e9e 0x28ac04582fe87d3))))) (q (q (q (q (w 0x4ac15b84c3021e 0xc3a786cb08d6 0x167c0f2408b86ce 0x1b3c52a86b0821f) (w 0x14120f2c5bb0ea2 0x167c2ae8451867e 0x157628a84e48993 0x268a308c59f1225)) (q (w 0x1f9e18a83130522 0xc5418982490b01 0x235e0f188d69227 0x27a24bec5a30c8d) (w 0x128c2fb49e98b3e 0x3c1864a458aae 0x29761ea8a5b8032 0x20b252fc751073e))) (q (q (w 0x2986124882d819a 0x1d72531c55d0df5 0x135c4c94a658f86 0x1d1c533c5a30686) (w 0x1bec28985150e96 0x29ae0fd817494d3 0x25ca3f8c5a30fe1 0x2972536c3150622)) (q (w 0xc141364a5d87be 0x22bc119892c860b 0x1d443678305058e 0x5b413d826c860b) (w 0x94c12a80fe94df 0x29c616483e904d6 0x29ce186816b14c5 0x29d60a78315061e)))) (q (q (q (w 0x2ac133827b14c5 0xc54187874714ea 0x105a531c14f0592 0xd0c4c94a75865a) (w 0x299c3a54a778b46 0x29bc37d8a6914da 0x298e1648a7114c6 0x1cfc2168177082d)) (q (w 0x127c4a84a6f9362 0x23740fc81dd05ca 0x1d2c26b85a30b2e 0x1d443678a6914da) (w 0x1d0c0fcc6fb07d2 0xc3405680ab14de 0x1d640b9817102da 0x4e4182495194c6))) (q (q (w 0xc3c2ae430584f6 0x16bc084455d862a 0x49425f848d0b9e 0xc14534c74308d6) (w 0x1bec13d8267053e 0x29cc3a380ab0aba 0xc3c0a789510e8e 0xc165318759062a)) (q (w 0x10c41a183e31339 0x29b44de874b0e86 0x9b413d86fb0a2a 0x15763a3830d0916) (w 0x5f4120827b0369 0x143c53689230df6 0x1d0a4a8c7470622 0x10c42168a5194a2)))))) (q (q (q (q (q (w 0x1d644a8874b0fe2 0x15762ae80ad0152 0x16541fd848b04d5 0x9ac12980fe92a3) (w 0x29c61f483050916 0x1cfc539c32d0dd1 0xb1c0fc87431362 0x2ac134826b04f6)) (q (w 0x15743ac895114e2 0x7e61f48a63060a 0x293a182c4a70bed 0xc4c0fc80b112ee) (w 0x12d42fb41f9861e 0x22430b455d8aae 0x56c079810d0986 0x11ec3a18125100a))) (q (q (w 0xc1b685d908ae 0x1d64519873f0e8e 0x2fc418829f057a 0xc4c12485810b5e) (w 0x7e438980f5062a 0xdb64ce899e82b7 0x28a41f184310a6e 0x16ec16585d68c2f)) (q (w 0xb944af49518a7e 0x25463a886cf12a2 0xc5418985af0b01 0x66c3118160933f) (w 0x178c038885b0c2a 0x12fc26182b90112 0x1604079825d0216 0x11ec3a18125100a)))) (q (q (q (w 0xc189809108ae 0x136c07a8367062a 0x267c05f89510eba 0x1c61248a330e7e) (w 0x16bc044c9270211 0xc5418985810b62 0x9240ad80710eb2 0x1f22038c1f90e26)) (q (w 0x168447d41098492 0x22c3ae87430217 0xa6417d82d705b2 0x48c15b8289053a) (w 0xfa407a800b01fe 0x56e3ac80710e52 0x1cfc16c842b14c9 0x48c15b8a3105f6))) (q (q (w 0x66e05480ad0942 0xbec4d282d70115 0x1d0c09882b708d6 0x3d40ad830d0336) (w 0x22e3ac80710e52 0xbec27387e711ad 0xc5418786cb05fa 0x7743a381ff06ce)) (q (w 0xc2c39f40f582da 0x56e18783130856 0xa1c0a7816501e9 0xbec14f826704d6) (w 0x1ca42d287510d9e 0x1d7449381e481eb 0x172407a82d105b2 0x1c407c87290246))))) (q (q (q (q (w 0x3d605580a30116 0x1c4c0cdc2490f95 0x1c439480f503cb 0xfcc2158a3481eb) (w 0x7fe18681f988f6 0x99c135816b050d 0xd9e40b873e8617 0x22e07a808b03fe)) (q (w 0xa5c0f289770615 0x16941f480ff0536 0x1d0c520873f0e52 0x1c407a830d0116) (w 0x105c0588a4c80e3 0x3741a484d9066a 0x23742588423083e 0x28d423f80ff001e))) (q (q (w 0x1d442ce842f07e6 0x122c2ec408b861a 0x11ec51a858d01eb 0x1d0a0f2c30d0872) (w 0x176a045c1e50116 0xee4007839f0a7a 0x10220f2c36306be 0x7fe1878313019a)) (q (w 0x15421a833103c9 0x9fc37d8745137a 0xa740ff87130e2a 0x1d4407f8465052e) (w 0x7fe519873e83cb 0xc32185c2d905f1 0x1ca4045873f03ca 0x22e1f480710eaa)))) (q (q (q (w 0x10cc2528a5f0999 0x794089842683cb 0xa742ec847d001e 0x22c3a1848b01fe) (w 0x1c43aa83e90ea2 0xa6c07f408b861a 0x1c52045c3e90116 0x9244cf411384fa)) (q (w 0xee61eb84cc83cb 0x139a140c2811019 0x1d1c18a830f02ae 0x149c14086fb121a) (w 0xa6408987130bae 0x3fc14d8297053a 0x1d541f4830d0116 0xefc212408b80e2))) (q (q (w 0x10bc21141138846 0x243426c42818b3a 0x1d442588429067e 0x2b42ce85970b3a) (w 0x1d4400c80ab0152 0x11f44388742853b 0x11fc4f043bf88ae 0xa7614e85d908ae)) (q (w 0xb6403a8a470845 0x1d63ae80a9015a 0x1c4a204c27d04cd 0x24620f2c40903ca) (w 0x794394440988fe 0x160c2d785bb00ea 0x1d614e80a30156 0x249c055c2d905f5)))))))) (q (q (q (q (q (q (q (w 0x2a405684230246 0x1cfa0f2c59d053e 0x10cc21787430e82 0x620f2c30f03ca) (w 0x1cfc14084090962 0xb2438982490f5a 0x1d414f81e50e52 0x22c05180ad0152)) (q (w 0x1c43aa83e90ea2 0x22e15e87c880eb 0xe8c20b40a98492 0x24642178076815b) (w 0x2b420a41e587e6 0x1de03b8414815b 0x2a4389897703c9 0x277c3ae41e58eb2))) (q (q (w 0x1d541f481e48503 0x1d64528807500e2 0x8b417e41e580ea 0x10262a184f8853b) (w 0x1ca2212c75114b9 0x2a4389827d14a6 0x128421284c708ae 0xfa403a87590866)) (q (w 0x16b4038875503ca 0x1c43aa81e50866 0x10cc03887550502 0x1c6038875503ca) (w 0x108a03ac1370999 0x1082028c41f00a2 0xa0607281e58696 0x169a1f4c47d002a)))) (q (q (q (w 0x169a212c59d148e 0x13aa21cc59d0866 0x90c2b8448b865a 0x13661f986e8899b) (w 0x105422b8a17097d 0x25ea273c42d07e6 0x7722d6c3f3085a 0x1d4436787d30102)) (q (w 0x16fc22980fe8103 0x103c14d826688a7 0x18c14dc8af03ba 0x8ec029818d06ba) (w 0x1d4436781bb07ce 0xd72031c06504f6 0x14c0c683610536 0x13041e381bb0476))) (q (q (w 0x19403186a9025e 0x18e3a886cf04f6 0x12fc22b83f309a9 0x26f419681250477) (w 0x22f2031c0630df6 0x16c4044429b88ae 0x244c2d7829b14ae 0x18e03187130492)) (q (w 0xd2c044c42d0841 0x139c46384208697 0x12340928345085a 0x1d62031c36700c6) (w 0x1c4031872906e6 0x103e008845286e7 0xa5c00a83bf0bb1 0x123422780ff0962))))) (q (q (q (q (w 0xd2a1dfc0110ea2 0xe9c241801501ca 0x1d442ec85d70896 0x224c2ea434b896e) (w 0xa7c14b80ff0896 0xefc09880110696 0x18c3948373081e 0x18e03884250eaa)) (q (w 0x132c2ee8567060d 0x3fc09c82970532 0x20416585d8852f 0xa5c072813901fa) (w 0x20600884a108a6 0x39414c80830235 0x131423e80ff002a 0x204041c44b07d2))) (q (q (w 0x20600887510942 0x20e00884a10105 0x20c008845301e9 0x48c4cd40838ea2) (w 0x20604087290106 0x20e2c1858d00a1 0x1d5403180810e85 0xbea040c071084a)) (q (w 0x12843fb40f58246 0x128421587f681ff 0x18c3a18071147e 0x28b2031c0810eb2) (w 0x9042b94071893e 0xfdc025831a8103 0x289c420802d06b2 0x1b3c1f186a5065a)))) (q (q (q (w 0xa5e02f80f28237 0x47c09b89c70d51 0x1cfa08dc11b0e7e 0x14c43ac8a311082) (w 0x46c37d816d09da 0xf8c267411b82b6 0x46e0ad811b0533 0x164440b8a270e7d)) (q (w 0x127c263411b8236 0x181c14481dc8697 0x15b4310823d046a 0x7ac2a1820b02be) (w 0x138427c84ff0a4e 0x143c53686fb09ca 0x1b3c18885e50e96 0xc3a786cb0ea2))) (q (q (w 0xf8c12c8315061e 0x25dc1fb84148007 0x1940afc30d06ce 0x46c3a38003005e) (w 0xfcc3f8402f82b6 0x205c078873f01ba 0x1bec28a8a6d0e96 0x1d1c0018055005e)) (q (w 0xf8c267811f0236 0xd0c1ac400382b6 0x1bec28a8a6d0e96 0x19c0af402f87c6) (w 0xc017836300ca 0x46c3a3815b07c6 0x1d742d7810a8007 0xbec41c85cf05a2)))))) (q (q (q (q (q (w 0x11ec3ac811f056e 0xbe001845713c2 0x1ca2085c5bf127d 0x296a017c02f0272) (w 0x49c17f411b802a 0x1ce2988072824f 0x11cc23c890b0235 0x56c3a8802f13c2)) (q (w 0x46a001c00308ae 0x8542b7402f8ea2 0x57e00188108237 0xa261dd83bd0bed) (w 0x2c401783f5125d 0xa7c172825d0512 0x1f043ec81fd0742 0x1d621b3c7510d9e))) (q (q (w 0x9241b383738116 0x1d742d88a5686cf 0xd9e2d7824906ce 0x9241b387cb0e51) (w 0x128426343679226 0x57c0ad8367074f 0xdca0adc0030e26 0x9240af815b08f6)) (q (w 0x1432001c0030e26 0x23620adc5a30686 0xb6413a415f8492 0x1d6253807486cf) (w 0xe00184390ea9 0x16a21b9c46310d9 0x9042b743bf84fa 0x13e429386fb0a86)))) (q (q (q (w 0xc4428784e114da 0x10943aa8315061e 0x1cc49f85728623 0x1d2c18887470a62) (w 0x12fc1e3848d010e 0x1b3c22b81250986 0x1d0c40b873f0ea2 0xf442b843118006)) (q (w 0x774207c55b07d3 0x14e429b802f127e 0x17642ee85bd0b7e 0xc463a886cf0622) (w 0xa7c16481090e25 0x42639487590622 0x1ca4188c00314d1 0x10b403b444f8212))) (q (q (w 0x172417585f50b82 0x123440b873f07e6 0x1684092846b097e 0x42400187430eba) (w 0x1343f544538e52 0x25dc07680dd0852 0x1c4c24684530162 0x11ac15e8125097e)) (q (w 0xfcc3948063089e 0x1d742d088170e7e 0x13608480030e86 0x113e00181250e85) (w 0x1bec53781711379 0xa7c135826704f6 0x91c1f987290622 0x1c4c18a83130b02))))) (q (q (q (q (w 0x42402685b11226 0x205c39f80030e86 0xf1c29385688623 0x24cc26185cb0a86) (w 0x2c4076826f08d6 0x16c42c0844f0622 0x1d0c18a8313009a 0x261a026c1090006)) (q (w 0x205c39f8109885a 0xc3412a894884df 0xfcc031897704de 0x52137c8170e7e) (w 0x105405688b9088e 0x10b42d180870322 0x1d1c272850f0e96 0xc54187875102da))) (q (q (w 0x53c1f984250eaa 0x1bec53989bc8623 0xfcc00187430622 0xc4613788170e7e) (w 0x5dc216834506bd 0x1cfc37d89bd02e2 0x9bc0018743102e 0x1d2c21687f0889f)) (q (w 0x5b43a384e50a1e 0x3cc06e8055089e 0x53c18880b1149a 0x10943aa8315061e) (w 0xc3a1804d0262 0xc4640b873f07e6 0x115c246808308a9 0xf4426184c1005e)))) (q (q (q (w 0x19440a8361078e 0x1d0c031842d068a 0x205c39f83f30006 0xc3a1804d0262) (w 0x1234028402f84de 0xcb4420823b0b0a 0xbc37d89bd085a 0x1d0c02681310622)) (q (w 0x205c39f83f30006 0x66c026400384de 0x130a001c0030e26 0xd62017c0f3106a) (w 0x13619e83d1065a 0x2892031c12b05f5 0xfe443e4083865a 0x9be1fc84228477))) (q (q (w 0x13aa188c59109d5 0xc562c884ef14d6 0x104a212c20b0a9d 0x115c2ed444f88f6) (w 0x1e6251807888a7 0xcda251c2b105f5 0x13161ac899d074a 0x5400780190d09)) (q (w 0xd344e044d58ed2 0xd362d184210846 0x13860b6825304c9 0x1412119c2330ffd) (w 0x168c4e244e78b3e 0xb7416f880a89f3 0x5d601c81748acf 0x26322f1c3d31249))))))) (q (q (q (q (q (w 0x118c45946158272 0xfdc068860c8c47 0x7f414a81dc8c1b 0x9720fec5d90baa) (w 0xfe44f2424d849a 0x11e43f946a98b42 0x166441e86f28d9f 0x50c0a085a70b33)) (q (w 0x9f621a827d0d8e 0x16660a181410b31 0x169e13380a10c95 0x169a309c12b0c25) (w 0x123450245a78e2a 0x1ca609180ec8dd3 0x246a3a5c52709c5 0x135c4b6474f8686))) (q (q (w 0x1eb621883628ea3 0x1b6a3e0c5370fe9 0x144c28a86df14ce 0x127c3af47c98d7e) (w 0x1bcc168875f8b42 0x50c0a0883d145e 0x50c0a082768f97 0x1fae02a89ec8fcf)) (q (w 0xce41a184ff0dbd 0x37421884a10842 0x1f9e0a281410fce 0x5c40ee82371451) (w 0x175c2c585bf09da 0xb24372813d0a62 0x200a3f9c7cb0d8e 0x1b6c28a86bf0272)))) (q (q (q (w 0x1b1c16487e70fe6 0x16741df47cb8f96 0x16a21dfc7cb0dd6 0xefc363827d0b32) (w 0x1a8a13ec7cb0dd6 0x251c02f82210cb6 0xefe09f81410356 0x15cc27583551035)) (q (w 0x168c26b858d127e 0x14c436f85d700e6 0x26f41df87c90a26 0x1b1c164827b0d7e) (w 0x1b9409e82d105b2 0x26ec375827d0dae 0xfcc539427d945e 0x28bc168895e86ab))) (q (q (w 0x9f613e83bf8de6 0x16662a8859f1191 0xc0c486824103a5 0x9f4372813d0592) (w 0x16a61688a2e83a7 0x4f40e9810b0605 0x16a4164827d0dca 0x42e1df88990d8e)) (q (w 0x10a20e9c4d70c8d 0xefe2fd827d8b1a 0x150c2c689570a05 0xb4425988508a07) (w 0x16a644c86f3145e 0x5042fb85030be9 0xb4425985a1028a 0x50413b80dd145e))))) (q (q (q (q (w 0x226437985038286 0x191c2d486de8c8f 0x191e0c786708b53 0x9dc1f580dd0851) (w 0x11ac25f848d0b02 0xc0408f81390dae 0x1bcc2d88a2f05a2 0x5140a181410aa2)) (q (w 0x16a4363810b0dde 0x24a232dc3430b46 0x123436b8671824a 0x13e421484310da6) (w 0x164c2c885a70fe2 0x191c457865b0a0a 0x1b9409e82411052 0xd0c2d1810b0dde))) (q (q (w 0x169e2d486c704f6 0x16041f587530bcd 0x150c379804f0b62 0x142c282896d1326) (w 0x42c37781450286 0x13e2d383430b46 0x1b5c21887eb1255 0x135c36d80070a2a)) (q (w 0xd0c2d386bf009e 0x1382003c9bb0dd6 0x3ca027c27b0582 0x47c08c44e18242) (w 0x2c401580f30c96 0x243c325411980aa 0x6f402486e7122a 0x4f40278233036a)))) (q (q (q (w 0x16a4363827b0dca 0x28408c45a782da 0x86c2d3802b0c96 0x6d402481950432) (w 0x5b40278233037a 0x1b1c372813d04f6 0x8c2027c0070b52 0xed419d865d0c82)) (q (w 0x27b427d84ff00be 0x5140028141128e 0x144c2d481c70382 0x1c36f804f0d7e) (w 0xc92027c9bb0dd6 0x1964327863307da 0x13fc29483b50676 0x16044c784e509f6))) (q (w 0x40a181410b62 0x1b2c0a2813f000a 0x143c08586ef0dc6 0x1c36f804f0db6) (w 0xc9bb0dd6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12147744803),(1,67),(3,15503630371),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(23,7969876198701979140116),(24,66800826099900788803485832),(25,68725651497020),(38,125908578640079),(40,1108007568621060231),(49,53330676531260),(56,17114603680),(57,139103590383803),(58,1148541614534819985),(59,76170591758970140204089492),(60,1148557009711014095),(61,140204712624301),(62,56631627472937),(64,129756332302505),(65,125908847100117),(66,53332488609824),(67,15503966421),(68,122060086493334),(69,8389042226),(71,572025876515348512),(72,139105000005852),(74,9076797998844384378888),(77,140204712566957),(84,1024053),(85,69823350931488),(86,972894631594926228),(89,572024229395554336),(122,4362584124),(127,15101264007),(132,14295670917),(135,1148555359436914878),(137,1108004269683499158),(141,1071986467646464175),(147,35738154827793),(173,15973802150),(175,8389304373),(176,10773348923201055662084),(177,10773348927599370608644),(186,887308094182588581),(187,959375034069352613),(188,1026919682362613892),(189,1026919682631049348),(197,10847144907794660253702),(201,140203236507816),(202,126455515504774),(205,532533),(206,58830852235300),(208,122105418783587037975224354),(210,571992890025566240),(221,869295894495019144),(226,77078356160948073013878946),(230,311992928795602618697247981602),(233,135255904018661),(234,1071976571437711533),(242,999917878424813703),(249,139103590645979),(250,1139511872942645421),(251,9150557950242924298360),(252,139103322153093),(254,76473782516625421978943650),(255,14227628085),(260,3355828239),(274,468429889805295621),(277,122608432431168),(285,135254628827286),(294,17613609731752801004877582749682155524),(311,1108007568822435990),(318,1130538761300000918),(320,122060287893639),(324,140201759989950),(331,22542136016913),(332,123709823844512),(333,14831853662),(334,292768063391268881),(353,9335106449725394895010),(370,9408893426020367302818),(386,140203706294462),(389,69823350931504),(390,80273342496835),(392,129757741736132),(394,8449559153044570308740),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(402,1459212463857246212),(403,1459221259950268420),(411,1026937276964839556),(413,179225630400518),(421,1148541614803321040),(422,8523395679929217761412),(426,15369674900),(435,69823350849558),(438,8412688191693260423366),(441,563003285440045109),(442,15053020595190753755202),(444,923326993851793540),(445,138553499295956),(447,932334193106534532),(450,986377388634980484),(452,119860593524899),(467,123709823844560),(468,9408893446911222489250),(470,3837386691975785865248),(476,8302034751047723122833),(479,77078097870495645380886678),(500,15973605552),(504,1801489334609272850),(512,2751725573),(516,1076417492459208774),(519,13892976815),(528,122060287819926),(530,1648386740299874343),(531,15101190294),(540,2040033),(543,52232909922324),(544,69826370846779),(545,77078097852481246535712930),(551,9335065929974743187652),(552,1108016365720846543),(553,1139548160517439581),(558,108312969494662),(576,1148553160413659286),(578,53332622876737),(581,129757741859029),(589,1013432525396541492),(593,562985691710398496),(605,13960085613),(610,8744783630414852522182),(612,140203236540623),(614,130855843733649),(618,981901280825409620),(620,14295793812),(624,1342316552),(627,1148548762367180998),(628,563000536661106765),(632,1130533264211607716),(636,15503892630),(638,118753631723543),(641,17113604131),(662,1639370194458083372),(663,1639378441399271468),(672,1135037413527748780),(677,8634058123378378948740),(678,1648378493358686254),(679,1648386740299874350),(686,17114456254),(688,1144045712428351662),(690,631425893670486598186979205282),(691,2576128490155799620174094440693794),(716,140204712976574),(725,16712122552),(726,16980287693),(739,126456656355462),(753,1071978770998018193),(754,127008090226824),(763,140203706269886),(764,1144045712428294318),(766,14351864145614343290884),(767,53332018872340),(768,14499438098204019703812),(769,35737282355232),(770,136354073288824),(771,14352044302795457003554),(772,14942159955973048942596),(773,15089733908562725355524),(774,959366236768223379),(776,140204511650014),(777,68725987065921),(778,1148541612991152304),(779,9335079445721360416944),(780,269902968788186869195566759980),(781,1837529677708247086),(783,7969952820926124441736),(785,563003285440069692),(787,3350821),(790,14499618255385133416482),(791,9408956489061010301048),(792,14610298719827390726178),(793,14499618272979467206722),(794,14905446625006743552034),(795,15089914065743839068194),(798,28110329521906399559434246),(799,468430992672219143),(801,3187007),(803,1108012515215138985),(807,3219781),(808,262473514794756239832709087236),(809,3318085),(810,1117009263874285661),(811,3187015),(815,14794766178158820032578),(816,14942340130748496445506),(817,14610298737421724516418),(818,50583642480708),(819,140203706269889),(820,77078097870502242115002530),(821,468430992873914404),(823,69827377741889),(824,68725987065941),(825,3318097),(826,563017029805285453),(827,3318111),(828,80273342496875),(829,106115624304785),(830,118760544133143),(831,756685010740740136),(832,1026900988382969956),(833,467979117692874337247373656130),(834,954843394345042004),(836,864771401797632064),(840,1134987379439861884),(843,1143994578694602878),(846,1035908187637710950),(847,1008886589873487968),(848,810728206269186100),(850,1031448024223228040),(852,140202431152326),(853,68915560935102388437680265),(856,76473782516606729610182818),(858,70730204155725630730969234),(861,7969885205901233881108),(870,1117012568181407864),(871,1013428677710069965),(872,1031448024222597253),(884,42374132308861689457427293019811840038),(894,103908211294240),(906,846777897163571333),(912,8633945524590595031200),(916,4362256404),(917,2150145892881844370974053398265860),(928,6510256196),(930,6510256136),(932,743151119899574340),(933,1067410293070250020),(934,1130538762374013126),(935,15504023718),(936,17114652901),(939,1116972980930379896),(941,382843355748802580),(943,140204712927422),(971,9408947493957592137926),(975,1144034165945630846),(979,46732801212438),(980,69827377741886),(981,563009333223923780),(982,123709018374280),(983,5704745013),(984,1148536666329833670),(985,468430990793293846),(986,69825297104947),(987,172881056695185275556332245608118544809988),(988,140203706269907),(989,8254898198),(990,9408947485157740609698),(991,4161183766),(992,140204712763580),(993,1148539965267394710),(994,972894631594459269),(995,972894631594729605),(998,2040021),(999,1067452076055625780),(1000,1067469668241670228),(1001,1053948428495978658),(1002,495453140528439366),(1003,977380083239649332),(1004,140204712886460),(1005,140204712960220),(1006,12950091770787864870978),(1007,123709958095064),(1008,122408425186410819356295234),(1009,9408893446913168605346),(1010,16711999704),(1012,1148555360443547841),(1014,139103590695108),(1015,135255434215590),(1016,127008090243222),(1019,14899937415),(1020,119688342092277903713206338),(1021,136903694655657),(1022,8412724170455587283040),(1024,990910679573176468),(1026,3557064724),(1027,139103590645948),(1028,139104060145843),(1029,2150158270771006118241827568320546),(1031,109412279795844),(1033,3579051173861910544396),(1034,118761014739080),(1036,139102986543292),(1038,69825297129531),(1039,69825498669118),(1040,139104194699472),(1041,9335052421375286984858),(1042,9335065933273479381197),(1043,1787965338231693316),(1045,16711852216),(1046,46733606690866),(1047,4362510356),(1048,4026966036),(1049,9076816019291618558130),(1051,121508719468666),(1052,69827377725500),(1053,69823350833184),(1054,69823350849574),(1055,1108009767845454002),(1056,125909249728676),(1057,118761551667336),(1058,68725651243059),(1059,45633759518740),(1060,12818202662),(1061,274854729019115366590001463342),(1062,69825297129510),(1063,1148557009711120606),(1064,140203236507838),(1065,2150098843603384418178676142686212),(1066,9335106447525834768546),(1067,4026966052),(1068,9335115476717939490980),(1069,4161183782),(1070,3837377684774584754217),(1071,81919790981188),(1072,130300517498972),(1073,3837377681477190950989),(1074,3837377660034230853670),(1075,69823350874150),(1076,54431530385428),(1077,8523227183),(1078,563000536660975669),(1079,140204511772910),(1081,125909249663172),(1082,2576140873485644109582156943425570),(1083,15973613741),(1084,16712122581),(1085,1148555905367113890),(1087,69827243286566),(1088,114905475416096),(1089,69827377856604),(1090,8449626689443103457372),(1091,67626139820052),(1092,68725181521973),(1093,14647012050793696116740),(1094,414377898519330836),(1095,95668787273862),(1096,131400163115070),(1098,563009333223538710),(1099,999917877820112934),(1101,10133700628),(1102,563017029805252677),(1103,70730683680981960566825122),(1104,5704687652),(1105,137997098778716),(1106,6644285478),(1107,563009333223923732),(1108,68726725247027),(1109,4612154448320146317389),(1110,10804690952),(1111,8633945525140149616802),(1112,68725651431484),(1113,563000536661000252),(1114,139103590695076),(1115,46732801359908),(1117,53332622876704),(1118,6510329948),(1119,6174711890),(1120,1148553160883396798),(1121,121502545084448),(1122,2751725575),(1123,10134659104),(1124,1148557009711120574),(1125,3557081110),(1126,109413085282471),(1127,1031448573777313925),(1128,29139205685253),(1129,563000534983155732),(1130,1148553160883421371),(1133,563017030140862524),(1135,38085074455495893286748226),(1136,130300517253180),(1137,1008885487810977801),(1138,1013431975908450337),(1139,90713736257556),(1140,118761551593620),(1141,69827377668156),(1142,15973589168),(1143,495453140528414761),(1144,7674638264415596716168),(1145,8389304402),(1146,123708347285640),(1147,9076811512942608113862),(1148,1108009218089877702),(1149,1148555360443572414),(1150,869295895300382880),(1151,4161232934),(1152,122609774608468),(1153,123709555245192),(1154,1013430876934611104),(1155,1139534415280054432),(1156,123709555343520),(1157,123709555335328),(1158,139105000005820),(1160,1022420481855627428),(1162,1022418282630906004),(1163,15973753008),(1164,136903963353236),(1166,495453140528439334),(1167,1148541614534836374),(1168,1139536614974324900),(1169,468430992873930790),(1172,563003286044188704),(1173,123709555261576),(1174,70730462351584870983368866),(1175,9335065929974743187604),(1176,1108016365720871110),(1177,69827377872958),(1178,9408947485158747242658),(1179,1135033556780195901),(1180,1148555360443547711),(1181,436899746557460497),(1182,77078097852481245260644514),(1183,1053948428160475298),(1184,495453140528439337),(1185,103366442524835),(1186,77078356106882335416688802),(1189,97866870849683),(1190,562985690770808864),(1191,2039992),(1193,140203236311206),(1194,507923),(1195,1108007568217915463),(1196,10805764116),(1197,69825498669088),(1198,572010485097603104),(1199,17114833086),(1200,140204712902846),(1201,1108007568217268247),(1202,9408956492908831801464),(1203,139102986404027),(1204,9076838537838101577878),(1205,17114833089),(1206,17114652898),(1207,129205569724432),(1208,68723839320096),(1209,468430992672604201),(1210,33539064479766),(1212,140202229776591),(1213,1139529467276443853),(1214,15973802210),(1215,136354408792184),(1216,14942159955973250269188),(1217,64382642513860942950875268),(1218,981897982156210240),(1220,25390246427773483916345350),(1221,936845490254913671),(1224,127008492945431),(1226,15436906723),(1227,563003285440167968),(1228,8389484636),(1230,118761216065669),(1232,68725651152941),(1233,67076786634811),(1234,68725651284027),(1235,8389361723),(1236,1148555359906676926),(1237,972894631594852373),(1238,136349576364152),(1239,69827176046639),(1241,7969952822025031950483),(1242,3288719382),(1243,129756332163183),(1244,8707800048278948495422),(1245,249),(1246,125356473065513),(1247,9999482888),(1249,69827377872990),(1251,46731995906065),(1252,37480722203628425615786028),(1253,468430990793400358),(1254,108864805675144),(1255,140204712829133),(1256,140204511772847),(1257,468430992873545735),(1258,262462633281657466569179283472),(1259,32039854998555396720312336),(1260,27491079413798),(1261,135254830129302),(1262,3837386693622905561120),(1263,17114800344),(1265,5172623587370298549439398805840034),(1267,103908211408928),(1268,631420755293017883389604470946),(1269,4021840609817492029444),(1271,4612154448320146350157),(1272,9408974506756511072358),(1273,1148524020469465233),(1274,563005484933226573),(1275,46731995906053),(1276,486445941273698340),(1277,2150185509683442860682403876225028),(1278,17614360195764927892965315670666526724),(1279,98531513050719486512578599),(1280,3837107435808439205893),(1281,55531511914501),(1282,42374132388109497791028127430919815206),(1283,138553431408764),(1284,563017030878896181),(1285,140203236393136),(1286,486445941273698372),(1287,184724061036560),(1288,125908041703600),(1289,14765695124),(1290,139102986404013),(1292,247610979993596671374374518788),(1293,125909249466541),(1294,129757876101284),(1295,129757876101316),(1296,1108004269884752022),(1297,7859128219301800099880),(1299,1031448024491663570),(1300,15839535280),(1301,563000535318634528),(1302,15101313184),(1305,5704802357),(1306,990910679573217413),(1307,56628204609558),(1308,6509740052),(1309,6510256150),(1310,69827377668161),(1313,6510313552),(1314,140202833731774),(1316,3557031958),(1317,6509994006),(1318,53330676203540),(1322,140202632265903),(1324,15101313244),(1328,5704785973),(1334,57181517406249),(1338,1031443076219551892),(1339,127008760987782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753375,get4 s2753375 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753375 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bcc00385030dbd 0x2fc12f40018002 0x4361813f000b 0x155c1f440018286) (w 0x6441a3850a800f 0x42e21d89de809f 0xb0a08cc4630809 0x10dc267413d8ab2)) (q (w 0x5061e384c0827f 0x15820a1c13105fd 0x5162b58573077a 0x70629b83df0ae5) (w 0x71e1f9842b125d 0x3fa118c6570c99 0x10b404140ff8862 0x8ce21b86a48107))) (q (q (w 0x24721a3c50f1245 0x143c4e943bd8a1e 0x133e12289f287d3 0x1202026c42d0099) (w 0x143c4fc44818b42 0x169e23689f48a07 0xa722d4c42d0c5d 0x14444a0429d825a)) (q (w 0x1906288866a8c5f 0x36a325c1251175 0x1432005c0d90016 0x27ba06cc5090b0a) (w 0xe3c43140db88da 0x14361c788aa8a13 0x712274c46d09d1 0x14543bf41c58b42)))) (q (q (q (w 0x1943ab46578a26 0x55c402465b8e16 0x1a96269885c8d47 0x2f600080bd1301) (w 0x1a9235ac0190d69 0x18fc42946bf8a1e 0x96c101828b0132 0x216c13b81a904be)) (q (w 0x1b0e00081830492 0x1b0c0d481e304b5 0x97a361c1830492 0xc12486c3003e) (w 0x134c0c185110356 0x18bc28c86c382ae 0x1b2e0ae825e8d8f 0x13b2369c0011431))) (q (q (w 0x177236bc90d0b16 0x15445646db874a 0xa2c14682728dbf 0x1b9645284fa8dc7) (w 0x1772373c2050406 0x131a166c539059a 0x260a21bc3e3086e 0xd4420a46eb81a6)) (q (w 0x100a377c6eb0832 0x182c369837508be 0x227420146f38002 0x7840b1475388da) (w 0x1f2e31081628f93 0x5400780190035 0x127c21446b78d6e 0x10ac22747e78b42))))) (q (q (q (q (w 0x1fae15a85ce889f 0x1fce023804b0841 0x1fd62d1834311f1 0x10623ddc7bb0bd1) (w 0xe3c25f44198b22 0x443a438f8982 0x17f600085fc8fff 0x1caa300c0010c01)) (q (w 0x4305472b8002 0x200e000888a8c17 0x18d2304c0010c11 0x431b46358002) (w 0x18c600086308c6f 0x18b2303c0010c0d 0x44fd462d8002 0x202e000880a901b))) (q (q (w 0x27520d0c0010341 0x431e48118002 0x205e00089888c7b 0x209a0e6c0010399) (w 0x44fe481b8002 0x159e0008566904f 0x62a000c0010499 0x18d2126c6090c56)) (q (w 0x15842b6462b8c12 0x7ec0f7856c9053 0x1842fe860e906b 0x3c00a869e80c3) (w 0x15a2307c7770032 0xdd23bbc53707b6 0xb4c0d048538c16 0x13ea42ec2fb05fe)))) (q (q (q (w 0x15ca431c2770afa 0xe8c36d48718a62 0x17742de84828db7 0x4f446444838bae) (w 0x21d60a4889e827b 0xd6a2a6c2050a99 0x21f6197841b0056 0x15a2445c1571119)) (q (w 0x224e28f852107c6 0x122e291851f0915 0x149628f85250bad 0x6b244cc18304e5) (w 0x92444c489d8306 0x227e3ff85e89133 0x130a452c05f12dd 0x183c09488ab88ca))) (q (q (w 0x1da41c3837d0706 0x22e609784c28ed3 0xf1c449848b0ed1 0x1adc28f85210ad2) (w 0xdf41c38383048a 0xe0e06380ee86fb 0x22721bec37d0f05 0x229438443878a22)) (q (w 0xdf43848221070e 0xe1e0c1886486fb 0x25f21bec24106f9 0x14841be878d0a46) (w 0x122e31b861a86fb 0x5d6276817509d5 0xde01b80a30631 0xa7c15b85250f35)))))) (q (q (q (q (q (w 0xdf439b822105fe 0x14961d788528a47 0x9ca30dc13105f9 0xfcc22746b78f6a) (w 0x1c2609682fc889f 0x1da60f481ed09c5 0x20f21c3c511070d 0x19723c1c1831396)) (q (w 0x172a3c6c33b0c16 0xc123cdc5b308be 0x272c13947b585a2 0x162413248538306) (w 0x224e24686b690cb 0xdf439b81230a45 0x148e31b869a86fb 0x215a39bc5b10b99))) (q (q (w 0x31c3ad48a58562 0x147c290856a91af 0x206c318437d86fa 0x148606f80ec8a3f) (w 0x1a1a332c45f0cc9 0xc8c27248d98c0e 0x206c076415982b2 0x23e6105863691bb)) (q (w 0x243e31881811005 0x128a489c29f0bb9 0x11ac45e44a38262 0x62c31686289237) (w 0xb6c16a86348317 0x18a62ba84fa85ab 0x216a492c4671275 0x13ea493c2f90332)))) (q (q (q (w 0x96a497c207041e 0x92417c885b0332 0x24ee09488ba8333 0x6ba4a0c3c706b5) (w 0xed44e149478052 0x254609180f29293 0x17324b7c5090985 0x16407749778a56)) (q (w 0x260632282e080b3 0x130a4c1c5b50b99 0xb642f44987871a 0x6ac3e481ac9313) (w 0x263615782608f93 0x25da4c7c1310985 0xbbc4644977856a 0xd62464c59f0abe))) (q (q (w 0x224406c499387c6 0x2246152898281b3 0x28024a3c023128d 0x940d74983803e) (w 0x220c3cc41af803e 0x5443db499b8a2e 0x17aa4cfc1570492 0x139a4d8c5b90516)) (q (w 0x20124e0c55109ae 0x16024e2c0cf02aa 0x2162149c2730526 0x14c4403829f11ce) (w 0x239e1cb852c90b3 0x154428349cb8ba2 0x14024e9c59f09ae 0x194c31249d58306))))) (q (q (q (q (w 0x27962c584ea93c3 0x5f40c189d30f21 0x15f442485f693db 0x60c4ea84ff0a86) (w 0x1c743e78a1e93df 0xdf417247cf8e36 0x7761be81dc85cb 0x22ba3e9c37d0fa5)) (q (w 0xdf439048af86fa 0x1f8e1be87e28e43 0xb0a496c37d1259 0xdf442a42c386fa) (w 0x24f61be893c90ab 0x52007c37d001d 0xdf400c401586fa 0x7161be81c48033))) (q (q (w 0x1ac2334c37d0cd1 0xdf422146b186fa 0x15961be85648887 0x24fa4f4c37d13d1) (w 0xdf44f1493f86fa 0x25161be894493c7 0x152a1d4c37d0751 0xdf40fe454b86fa)) (q (w 0x1ad61be86b483fb 0x4f243ac37d10e9 0x93c149413d86fa 0xdf64cc87988527) (w 0x268a4f9c9d30ee5 0x3c35049a38b6a 0x27ee16b863493eb 0x1a724fec0190d21)))) (q (q (q (w 0x28060078019002a 0x27d600c801513e9 0x285e00780190cfd 0x29524e8c9d11279) (w 0x289642a8a1985de 0x1742177c2ef03b9 0x15e412d4a2f8562 0x3c00a89fc9463)) (q (w 0xa84156863493fb 0x290651885ce947f 0x10941a34a4789be 0x28943ec44258faa) (w 0x8d411e81dc944b 0x130402a8940949f 0x16cc222494181e6 0x29462538a24888b))) (q (q (w 0x285a529c4a70c21 0x53c3a54a17802a 0x212e22f884a8e97 0x295e05b80c50c15) (w 0x172a52dc1e105fd 0x15542834a5d88e2 0x298e52b837494bf 0x22fa44fc567113d)) (q (w 0xf412648bf88ae 0x1ef63de893c849b 0x2996299832b09e5 0x2592533c4d71169) (w 0x14e43e94965896a 0x29ae06085fe94d3 0x29be23a847d13e9 0x13ca1b3c24906cd))))))) (q (q (q (q (q (q (w 0x1d6a538c16f0662 0x84c0ca4a738052 0x29ee0be827694f3 0x29f6236845f1015) (w 0x73226ec4dd080d 0x23642964a7f840e 0x2a061ed857291b3 0x3b2541c4c51451)) (q (w 0x1fc0494a85823e 0x97c15681608127 0x14e40ee4a8784ba 0x27ee16989fa9513) (w 0x2a2e048858b1169 0x14f419589e50ba9 0x279601082608a7b 0x22d2546c589015d))) (q (q (w 0x5544cf4a8f828e 0x134c0ab84e2933f 0xa5e09782969523 0x55c4504a93818e) (w 0x175c5348302952b 0x29a62a985708baf 0x5ce198817309dd 0xcac35a83d10ae5)) (q (w 0x13b427585bd127e 0x14c448680730b16 0x157e2af85068d6b 0x2a5e38d85150ded) (w 0x21c254cc05f09c1 0x11bc2024a9b87c6 0x216622b885888df 0x157a54ec073127d)))) (q (q (q (w 0x157e2cf81dd10ea 0x77243ac3d114d1 0x8e44784a6985da 0x11462a984508473) (w 0x27e2478c5111521 0x156c2b449f98a22 0x215e0ab88569523 0x5d60ba81ef09d9)) (q (w 0x131a177c2ed05dd 0x28fa252c3cf094a 0xb4447d4a3f8c12 0x96e0a8825a953f) (w 0x74a3fac4310fe9 0xe5431e41d38b46 0x18f628886a4872b 0x1caa352c14d151d))) (q (q (w 0x12cc0e2472b8626 0x1b4e18786d2838b 0x25a244ec5131139 0x17243e749698b46) (w 0xc3e18786508f9f 0x1b9a30bca9b0c2d 0xb742204651830e 0x1b9e39586f28883)) (q (w 0x102a176c2ed0d61 0x16fc54446f3820a 0x22622eec5d90bba 0xf3c0074a8985a2) (w 0xbb42cc43d987b2 0x97a176c5bb1192 0x4ac05548c982aa 0x1c0c2878704951f))))) (q (q (q (q (w 0xe343694aa18cae 0x293c0ea855e9547 0x3f607e84548abf 0x2a963c4850f0f25) (w 0x2a9e38d850f0e39 0x15ca3fec7fd0ee5 0x220617f82211102 0x259e42a896703b9)) (q (w 0x1b7636e850f0dc1 0x5400c800f0639 0x2aae2c585d89553 0x2ab623b847f142d) (w 0x233c557c0350835 0x8dc18348cf866a 0x2ace11181a49563 0x135623a847d09a9))) (q (q (w 0x47c09a88e301e5 0x11dc23f86cc91c7 0xa8c1598634956b 0xa9c15c8634956f) (w 0x89e113861a9573 0x98255dc24b04b9 0xc5a52dc2ad14b6 0xccc1c480150032)) (q (w 0x11fc4fa4333866a 0x5fc42d433588ee 0xc4453a4abd85be 0x1b2a188c531065a) (w 0xfd420940c98192 0x1a9436e46cb88ee 0x28de1248a36957f 0x2b06120827b0605)))) (q (q (q (w 0x163c13d816504c9 0x9ec56085d70fa6 0x4f22ebc2c90482 0x1dca172c2cb05ca) (w 0x12643084a899512 0x12d625a8a188933 0x9922eec2c30bb9 0x51c0a582c904f6)) (q (w 0x2b1605080d49587 0xc6a3ecc2e50fb1 0xb344b34ac78712 0x157425a8a68859b) (w 0x1576105880a896b 0x130a42ecab710b9 0x180c42e496788d2 0x18bc03e854e8c07))) (q (q (w 0x5042b7485d8d26 0x15be14f88808283 0x218a440c9430d89 0x115c2b749438306) (w 0x14c42dd87db121a 0x259a534c7270adf 0xf4c04949678796 0xe841ce84ea8127)) (q (w 0x1ccc28787308743 0x27964f280f29593 0x2ada565c1390df1 0x12c1ac4acd817a) (w 0x4843574acf86c6 0xc2e110830a95a3 0x13e2c88587009d 0x7660ed81d90599)))))) (q (q (q (q (q (w 0x17aa0edcac30d91 0x107a166c5b905ba 0x6722dcc49f0862 0x107a0cec78102ae) (w 0x13ea561c3f30856 0x2b4e28d85190a26 0x1012498c5531261 0x5fc4874847908e)) (q (w 0x243c40d8276921f 0x2b5612480b50186 0x233628388cd0a09 0x1c8449682c1127d) (w 0x11d43ef42c191fa 0x23f601d80f28e43 0x52e0a5814d0b2d 0x107a165c2cb1429))) (q (q (w 0x24b624e8431067a 0x264a49fc4311215 0x6400783170a96 0x107a50ac431002a) (w 0x16844274ad78b22 0x2b6e1ef89f495b3 0x1c821dcc49d0771 0x16842dc4add892e)) (q (w 0x2b7e09c8a2c8b73 0x25642134ae18942 0x7c0764959927e 0x8a44a64ae381e2) (w 0x28ac4d28630929b 0x3cc01d880c95cb 0x274a573ca0301da 0x96a029c9c100a6)))) (q (q (q (w 0x8c395425b8576 0x3cc20584050076 0xfc27f42bb81da 0xfa61f480f1007a) (w 0x18aa4dac9b505f9 0x2b8c078824f007a 0x25544da827504f2 0x16242ca841e95d3)) (q (w 0xc6418d841e95d7 0xb643af869695db 0xaf41304aef85a2 0xe744144af1817e) (w 0x534285439d86ee 0x20a62d183430292 0x2bce25784a913e9 0x1cac32c82930c59))) (q (q (w 0x79c0d442938676 0x18b20a9c15313f2 0x18fc3498277049e 0x1e32149c2930a9e) (w 0x9e4139803f013e 0x60c328892f113a 0xfcc0a5403f8526 0x1f74249409f8b76)) (q (w 0xcee16c87ba8297 0xe2204fc5a1013d 0x2432249c4a9095e 0x51c490463f8b76) (w 0xecc405478d829a 0x1f761f784048f77 0x51c42040bb8176 0x11e4482414d829a))))) (q (q (q (q (w 0x24864588404920b 0x27e636282c91101 0x24224ffc9ff09f5 0x11cc1c44af58272) (w 0x3143044af788f2 0x10ac20b4af9816e 0x170c2af84e695f7 0x18442a8858b0b82)) (q (w 0x73c17482ce89cf 0x10ec3b74295852a 0xb3e3d187270ff6 0x1e4a174c3491261) (w 0x7ec0a2455f8c82 0x105c0bb81cf03de 0x98c43c85870b36 0x20ac3b787270876))) (q (q (w 0x5de3b787a3059e 0xc520fdc039155d 0x12131ca75065a 0x1a5a002c249029e) (w 0x5da167c0e301ca 0xb3c2134005800a 0xfcc36784730f3e 0x19f40764177885a)) (q (w 0x201221dc1251282 0xd1421d45878162 0x161c39380d10d2e 0x10b40a781770efa) (w 0xd40588083065a 0x10820bbc76f06aa 0x12f221dc3c10786 0x92453d4495892a)))) (q (q (q (w 0x168c1a488f68b0f 0x170e01a84168b37 0xfcc21582cf0072 0x37452587268c83) (w 0x1c3c4de86410efa 0x5e2320c6410efa 0x19f60bb870f137a 0x10b401a803911d1)) (q (w 0x170a33ec76f0cfa 0x7922e1c42b07e6 0x3443cf8697093a 0x104c20b847908e6) (w 0x10ac1f985c302f2 0x1bd41a6855e82f3 0x1c3c3c4814f0942 0x5e401c831f0856))) (q (q (w 0x5dc320867d0efa 0x2bc34b41798ede 0x108421183450b12 0x19aa057c4470896) (w 0x13e43c48793154a 0x140bb831f029e 0xe601c82cf0ede 0x1fbc22380a10831)) (q (w 0x11c0d8879f0d2e 0xd7c1e883db005a 0x13e41a1808706b2 0x6c6552842d0b46) (w 0x37405880af0835 0x1df409780f101e6 0xf441f183db0f3e 0x20d2057c3f306b2)))))))) (q (q (q (q (q (q (q (w 0x5ea0e7c1cf0bf2 0xd0c1a981cf1366 0x19435e8697015e 0xfcc02a802d00d2) (w 0x6241ca84c2815f 0x26cc393812f100a 0x1e4c0a78697012e 0x2ae452040978efa)) (q (w 0xc9439384570ca6 0x25c00e816b03f6 0x13fc3ea83970416 0x1b2c3d284e509c6) (w 0x1e4c35e879f09a6 0xd141e383e707b6 0x240c19c833d0686 0x1e74057835f06c6))) (q (q (w 0x6c43c483f3029e 0x140bb81790072 0x79c17f40058ede 0x10b4002401d83da) (w 0xb443df40058ede 0x25e1fb89b28073 0x130c25f83af0799 0x49e15b8126815f)) (q (w 0x101c202831f10b1 0x5e624b826e82ef 0x10520bdc3431325 0x2aa0c4c3f701a2) (w 0x13a426140ab856e 0x14ec54041b188c6 0x152c19e800e839f 0xeec1cf89f483cb)))) (q (q (q (w 0x11cc4fa41fb888e 0xf841eb89f484df 0x3940718aec86a7 0x2406a434d869a) (w 0xf361ea8ada872b 0x9ba1ebc32b10e5 0x10ac14c890b120a 0x15a411b85608533)) (q (w 0x4ec4e386a687c3 0x93c4874407823e 0x139621a89de8833 0x225a1f0c3e10ae5) (w 0x4bc353454b8672 0x15864dd87228abf 0xaea2c4c4b30e4d 0x1ba449445c38182))) (q (q (w 0x101c392871908c6 0xc2414f813d023e 0xa140c182eb0606 0x144c39385a10d8a) (w 0x158438e85a5032e 0x8fc2c48442827b 0x1c9c2d086c5027a 0x15442c48666827b)) (q (w 0x284209ec727027a 0xb0c54e428587b6 0xca44fa4237846e 0xfcc2cd817b0fea) (w 0x134367826e8613 0xfcc1848aa70106 0x11342cb426f8856 0x29605080a50846))))) (q (q (q (q (w 0x287a174c5a305d1 0x7ec1ac43098a66 0x20a0fdc0870686 0xf9c35381291186) (w 0x4bc0794407878e 0x15403486a7089b 0xd54058840706c6 0x1c7428986f7065a)) (q (w 0x7ee196808303f6 0x1a4353812f01e1 0x1fc406e85e500aa 0x12ac4fa440787e6) (w 0x21c20383db0776 0x10b40fd8aa7152e 0x7ec137871883f7 0x9be07186a083f7))) (q (q (w 0x121a1ddc1250e31 0x243c13b4407873e 0x1c422cbc57f07de 0x22e435345f9931e) (w 0x22e438c464187ce 0xf1c1f383e30d4e 0x4c44cb465388ae 0x19f61f187ac8ccf)) (q (w 0x3cc2058055063e 0x1c42374c1230182 0x1ba625086e915be 0xcf44fa8a6f0a79) (w 0x5ec1ac8add154e 0x26ec39183e30862 0x1eb657986108a7b 0x2b9a3f7c2c30d69)))) (q (q (q (w 0x1c6423288bb0922 0x1c7c17f82210c2e 0x1c5c060829f0e36 0x2a9c1a1812303f6) (w 0x1eb23f8c9bb0e46 0x1dde2dd85510eee 0x2a9c3bb87f10e4d 0x22aa3d6c9bb0e46)) (q (w 0x1c8c0fd8717078e 0x153430d47f19376 0x10a406e833b05b2 0xcec2c685d88677) (w 0x123424887e10d32 0x130c260845708c2 0x1c6c287871f0e26 0x7ec38b83430b46))) (q (q (w 0x2a9c3bb87270262 0xd723fdc9bb0e46 0x27d42ec80670746 0xfe402784510d42) (w 0x2a5c2c6859107f6 0x1c8c55383430b46 0xf413c404f9376 0x3c434a880305b2)) (q (w 0x2b9c06e833b016e 0x280c24684910852 0x4c438f8713097e 0x142c0be884c807b) (w 0xf422b84b91556 0x4c43f887fb009e 0xd0c2d1871b0a1e 0x1c9c0fd87170f5a)))))) (q (q (q (q (q (w 0x26ec3918aa70eee 0x14f436d836c807b 0xf438c83e30862 0x2a9c1a181fb0f5a) (w 0x226a01ec9bb0e46 0x12ac21480c1024a 0x204027853713ea 0x168c32386c50586)) (q (w 0x185c38c871710ea 0x2a5c01e87110482 0x1c8c553834303f6 0x157c3f8404f9376) (w 0x185c38c804f07ce 0x7ec01e87110482 0x1c8c5538343152e 0x7cc4fa403d9376))) (q (q (w 0x15cc2078653009f 0x8dc040c7ef050a 0x7ce01e85310d8a 0x15cc32983d1009d) (w 0x13e01e8531050a 0x27d2142c5771311 0x1f3a161c4ab0962 0x29c419886f70a26)) (q (w 0x1c8c01e853109b6 0x135c38e433b9376 0x103e37b81750a26 0x2b72228c13305f9) (w 0x29a229ec7190862 0x4cc228855f85b2 0x109c3f9826e8aef 0x7944fa83610786)))) (q (q (q (w 0x11f421883e30d8a 0xf8c04883c38ad2 0x16fc19d87190a7a 0xf4298840f149e) (w 0x13c4dd87230d8a 0x103c12186a70aee 0x7cc388804f0442 0x26ec391803d0a62)) (q (w 0x20c0268334807b 0x4c42af861a809f 0x1c644968a6e83e7 0x16442c2822103e6) (w 0x8dc388853102ea 0x5d42c580910d8a 0x1bf42ed40918a62 0x8842bb41758a62))) (q (q (w 0x1a9c36282370e22 0x14f41e141f38486 0x5d40f986530e32 0x293c35385bf025a) (w 0x1c440488a710486 0x14c43628221046e 0x2a6c09887188123 0x1c6445d81758122)) (q (w 0x13c38b80911536 0xe34013830e83e7 0x150c1428403080a 0x1c7c1e384b90ada) (w 0x7cc4ae88ab0922 0x136c0ba856f0e4e 0x24454d87190a62 0x1c42027c04f0e2e))))) (q (q (q (q (w 0x14c4048804f0102 0xf9403a404f8d8a 0x20619a8a3480eb 0xf8c2188a6f098d) (w 0xdc41140918e32 0x244094896682eb 0x5d40f241f3867a 0x1c5c1f985ad0826)) (q (w 0x2a0bac3450d8a 0x170a005c17507fe 0x284c11bc71708ca 0xcf4048871f0016) (w 0xcd42e187168017 0x8da142c71f08ae 0x7cc142800b085a 0x123404881290e3e))) (q (q (w 0xd0c38e8545067a 0x2c56c87268017 0xf43ea848d0a86 0x1c7419c804f0e36) (w 0x5d4509400b8686 0x12fc38b8457085a 0xcf404881291176 0x1c6449d87168253)) (q (w 0x4a416184a10b5a 0x15c2005c6a70016 0x150c00583e7048a 0xce4027871b0faa) (w 0x4a61a1871d007a 0x1bda0bac3e70999 0x150c56c87270f06 0xce4027871b0faa)))) (q (q (q (w 0x1c441a1871d007a 0x1d2c0db41298252 0x4a412180690ada 0x1f5427f854302fa) (w 0x1c742698339007a 0xf9c027871b0686 0x1d240db41298016 0x248a0f9c0690486)) (q (w 0xc7c26981f302fa 0x1c6c01e806906c6 0xd0c38e8339009e 0x4a420e800b07ce) (w 0xce401e89728017 0x1c6c1a1871d09a6 0x2e00586f7009e 0x1c641bb84a10121))) (q (q (w 0x1c5c22b86e88123 0x27d4252871908f6 0x1c64218853d0122 0xef4022872a8123) (w 0x29ac50183ad0faa 0xcd438b88c30a12 0x24401e871f08ae 0x26ec3918ad90a86)) (q (w 0x16ec308871d09a6 0xbec489804f0e36 0x274438885390256 0x1b144b082d112d6) (w 0x1c9c2dd85a10122 0x9ba022c7270966 0x1234094c4210fee 0x8de255812883e7))))))) (q (q (q (q (q (q (w 0x202142c64b0121 0x206142871707e6 0x27d42d6864b0e2d 0x2440058081046e) (w 0x8de09280908103 0x20421687171176 0x28d406a40818122 0x1c5c07d842d1426)) (q (w 0x123422b84651046 0xa16048808107f2 0x2b9a0f9c99d03e5 0x7cc21687170182) (w 0x1c7c14284c3078e 0x8dc248804f0e36 0x2c04880450102 0xc3e2328ae6850b))) (q (q (w 0x27d42d687170182 0x2042488237050a 0x13c38d871f008a 0x49418740458122) (w 0x1c5c040c71f0182 0x2c38d81f3085a 0x24402283d10756 0x155c56c41f3809e)) (q (w 0x10b443e8128846f 0x12fc22b80810e2e 0x1c6c2f186a7025e 0x13c1e883ab0016) (w 0xe3a005c091008a 0x27fc32c8633024a 0x179c38e85750b6e 0x1c4c00585430aa6)))) (q (q (q (w 0x1c9c1d5803d0e3e 0x7cc0488045046e 0x2b62005c0450962 0x131a01ec557095e) (w 0x16842214045879a 0x13c172807a809f 0x354056407b8b42 0x2400884210586)) (q (w 0x3941f9842d068a 0x246246829a8103 0x1c6424e847913e9 0x9ba048c4470122) (w 0x3e44a541f381ca 0x24440082c281f3 0x108c2258a8c8123 0x1a8409481f303ca))) (q (q (w 0xfcc3628081065e 0x2061f984150122 0x9d413c824f0ab9 0x22f424785671266) (w 0xfcc04084168123 0x242040c3f3015a 0x4a638f871301ba 0x108c2d1889f0e39)) (q (w 0x2cc4ad848d0252 0x20e415582bf097e 0x1c6439285b1024a 0x1c4c22b847908fe) (w 0x4a61c583f30e3e 0x1ffc29684d31345 0x168c49983f10e3a 0x197c2b3868d01be))))) (q (q (q (q (w 0x123c3f080910846 0x220c45e81ed091a 0xfcc1ff871f0e26 0xe2c0f9c46b1072) (w 0x49405942378e32 0x8de38c85b1046e 0x8dc137c00b0e49 0x4fa11bc3f30d9e)) (q (w 0x2c4542812907be 0x4a6040823701ba 0x3740948a390e31 0x4a604080b1046e) (w 0x792008c0110729 0xe440f942378d8a 0x290c39284911106 0xe0422b8335097e))) (q (q (w 0x3b406e8421046e 0x4a409280810162 0x104c01b845483e7 0x160c11b81f3050b) (w 0xfcc36284210846 0x49407680dd0252 0xb0c04080110162 0xc409f41f38252)) (q (w 0x154353835300fe 0x3b4077811f0242 0x37421340318162 0x1c6404089f50062) (w 0x131a018c12903e6 0xc423981290936 0x1c641f181f30e32 0xbf2018c42d03e6)))) (q (q (q (w 0xb645748a8f03c6 0xa641dd407f8262 0x1f643924081823e 0x1c9c2d086c508d6) (w 0x1f7a094c4570062 0x1c9c215813f893e 0x4a438c41f38062 0x1622094c45703e6)) (q (w 0x87c42741f38062 0x7f62dd85f503fa 0x7cc22b842b0089 0x11ac0fe8724808b) (w 0xc439385a10e32 0x87e362845703e6 0x1c84392893912e1 0x4a438881230b82))) (q (q (w 0x16840f9821f0856 0x87c02280310e4e 0x30c0108804808b 0xff441941f391a2) (w 0x8de15b872c843f 0x13aa14cc2bd0e75 0x4420b429b8666 0x117c22242c387ea)) (q (w 0x8b4093430f87da 0x80c1c8880a824f 0x269417f82fb0ba2 0x4ec1dc43339456) (w 0x184410a887a8277 0x39c17d42159416 0x15d420485fa8677 0x79c2e643538b5e)))))) (q (q (q (q (q (w 0x13521bbc2b505f2 0x95c07c438188f6 0x5ee218817a81f3 0xd3212bc3f315f5) (w 0x1464245434d8b46 0xe561c48a14871f 0x54a1cec3a50739 0xb5c4da41538a22)) (q (w 0xeae4cc8ae4874b 0x165a1dcc50f07d1 0x266419943138626 0x1e4428787868667) (w 0xf961f18a0a8787 0x2332184c32b0611 0xfa62b685070426 0x139a1f8c5c10931))) (q (q (w 0x84c28343fd894e 0x10262cf858b10f6 0xe52207c3d50789 0x5ec17487f50656) (w 0x16cc21e85ce883b 0x11160f084e2887b 0x25d2225c9d90351 0x13c4486428d851a)) (q (w 0x5b41a783e88917 0x287426b85a30a0a 0xecc4a443e9943e 0xec41d789c28933) (w 0x81c10785008937 0xd641d1836c840f 0x144c0c187b28973 0xfd42398a26899b)))) (q (q (q (w 0x170425685f489ab 0x182405e852089c7 0x100609184010c06 0x139e079805b045d) (w 0x181c30480bd0c72 0x37c41d886b156e 0x1fc15182b301c2 0x3842008131151e)) (q (w 0x283203fc00300fe 0x4942e140bd8a1e 0x1c8c3eb89de8567 0x10944ee852289e3) (w 0x3b405883550e36 0x107c38e80dd0672 0x12341d780870f86 0x17e451589a5097e))) (q (q (w 0x1c9c27885a103f6 0x1141f98031085a 0x1c5c09882f10e3e 0x141e2188af489e3) (w 0x142629587690e6d 0x14864ed88c706a9 0x1a6a291c2eb10a1 0xd1c0f6828d11f2)) (q (w 0x173c2e584250faa 0xbac29083530e36 0x276c06e81290e3e 0xfcc216841f0672) (w 0x1c7401887270b42 0xebc2b081fb010e 0x4a425984bf0986 0x20604080310e4e))))) (q (q (q (q (w 0x1c9c36284b300f5 0x204392803100f7 0xf3443b82148103 0x1b142a883f10bee) (w 0x7ee09887108253 0x164418a802d1081 0x85629d856c805b 0x1a3c1ba852d0f35)) (q (w 0xc5600e8736851b 0x4f21e6c46b1485 0xccc261413d8bbe 0x109623582b70667) (w 0xcd60fe803d0669 0xbf410082050a01 0x19d425e4201840e 0xf9c4c5420588ce))) (q (q (w 0x18dc1464207848a 0x14ae081840a8a43 0x1c4c331881b0121 0x280c38f88bd091e) (w 0x124424787130c32 0x1c5c231871f117a 0x24409281b08123 0x16c42e785cb03da)) (q (w 0x1c94048c71708c6 0x1c5c09e87270016 0x1c7209ec7190dee 0x1c8c2898a970ea2) (w 0x181a29ec6f71376 0xc9c021864d0402 0x7ec0d88a2b0da6 0x118c4d2871f0132)))) (q (q (q (w 0xa4a021c7110e2e 0x13dc2bc87530fd6 0x133413b82d7076a 0x260c021886304f2) (w 0x1c4438f84050806 0x1c5c23189bb0e46 0x258c27f40438306 0x15fc1f5857b04ee)) (q (w 0x134c0a9803e8133 0xc84317807d068e 0x101420180431306 0x64c38e81830132) (w 0x168423187130e3e 0x1c8c38b86f70966 0xfe393853d1376 0xfa021c2d70c0d))) (q (q (w 0x1c6409e826f0122 0x100201fc7190102 0xfc3888131118a 0x1bdc38c87130e3e) (w 0x202c080830e807f 0x1ea425e83b105be 0x12fc10282cd1386 0x220c0f687130e3e)) (q (w 0x2462d888db08c6 0x159c0d883970a55 0x220c0f687130e3e 0x123c2d888db08c6) (w 0x1902048c0910922 0x1c44120856d078e 0x1a9a080c03f0e32 0x15ac0ba822108a2))))))))) (q (q (q (q (q (q (q (q (w 0x150c44185270202 0x1c5c23180911266 0xfc00587250062 0x14cc2b640918e32) (w 0x4f609584248203 0x1c9203dc09100f5 0x20438b807b0ce2 0x11425f41938e32)) (q (w 0x1c4409884850e2e 0xcd2022c7190326 0x24439385a10d8a 0x1c920c9c045091a) (w 0x1c4438b819309e2 0x15f41dc41938e32 0x18dc4138803051a 0x31451589a50756))) (q (q (w 0x1b9a0fdc2bb016e 0x1c7c4f18543077a 0x16844dd87230e26 0xfc36289e90e3a) (w 0x11424680910e4e 0x7ec0c383a501c2 0x1e6c29389e90e3a 0xaec46f80c5016e)) (q (w 0x6c433383c7075e 0x1c4c38f86c508c6 0x12340488727007e 0x1c440c98131008a) (w 0x9bc4dd87230e32 0x2460be874e807f 0x6c44cb83af0565 0x1c5c39284630776)))) (q (q (q (w 0x1c7c01f808100f6 0x1e0a01fc0450e32 0xb640c185130a96 0x1ee56b897c808b) (w 0x11438e85a30686 0x1c9449984a10a86 0xfc16c800b0862 0x1bdc4dd87230e22)) (q (w 0x4a424f803e8103 0x3160408727007e 0x1f9a094c7b5007d 0x15f406e89730672) (w 0x4a43dc827304f2 0x129c4dd87230a26 0x2a7a0c9c03f0306 0x9cc2d087e70b1a))) (q (q (w 0x13ec06e83390afa 0x64c2a188630a02 0x1c8c2898183007e 0x1c9c062871d1376) (w 0x24f2040c6f70102 0x168401f849f0d8a 0x1260248194818b 0x8f40b481b5037a)) (q (w 0x2b0c25c84c682d3 0x1f5419c83e30862 0x3140b4871b154e 0x2044dd82830e46) (w 0xfc24f85590a86 0x1a9a062c71d0b42 0x245c0ba82210e12 0x31401f81290102))))) (q (q (q (q (w 0x224453e40c58e22 0xddc2a385451106 0x4a62d889330a4e 0x90c41d812d0d4d) (w 0x5a638880810442 0xf8c39281290ad9 0xc438b81690016 0x1c7401f87130e3e)) (q (w 0x1c44062872705b2 0x150c499826e8253 0x31439382d90252 0x11b442540c58e22) (w 0x2642094c1c9134a 0xe3c10582790862 0x12843d483b70252 0xc438b893306ee))) (q (q (w 0xb6400587250b62 0x1c4401f87130e3e 0x1c9a005c0c509ea 0x204062800b07fa) (w 0xfa005c03f0d8a 0xc601f8a590942 0x194c01f85070015 0x5fc225400b8062)) (q (w 0xfe457800a8063 0x2482040c2c90015 0x17a2062c4710182 0x4a616c818310fe) (w 0x1db20b4c4d71435 0x10c403d417588ca 0x279a03dc5a30686 0x94420c41938262)))) (q (q (q (w 0x62451a868883f7 0x80602f88108313 0x9be2318a031019 0x802159c8e70815) (w 0x145c0f38abd0dc6 0x23c41c388570356 0x8060c181570a22 0x6aa166ca950efd)) (q (w 0x3844cf880501d2 0x216c51b82dd01be 0x194410841ab8306 0xb7c1048547030e) (w 0xc860f9881a861f 0x151c0c3886b0421 0x27aa104c2df0412 0xd041ac4211872e))) (q (q (w 0xe340708524866b 0x3cc1f783ed0046 0x1d0445d80ed0986 0x49423280c10bfe) (w 0xe1e1d784c28683 0x2ba042c08515cd 0x11ac42243a58362 0xf121d8c08b057a)) (q (w 0x1cda1ddc33d093a 0x2fc00543bd857a 0xff60bc8388878b 0x2482200c49714b1) (w 0x1ac40054405857a 0x1096015837e8833 0x1dea225c5791411 0xad431b44518872)))))) (q (q (q (q (q (w 0x112e225825c890b 0x2a278c0c112a1 0xdce1b984f7937a 0x9aa21ac4350fc9) (w 0x20c227fc25501a2 0x10bc20945018562 0x5f44b4450787e6 0xd9c43380dd0a23)) (q (w 0x9d40fd82788a4b 0xac40cc41fb8006 0xf661ec899c84eb 0x1c32295c00f158d) (w 0x52a29ec6f9056e 0x542954545876e 0x27dc52b88dc8a57 0x2122a5c003118a))) (q (q (w 0x1cba2a9c12508ca 0x48c055455794c2 0x1576255860e8157 0x28d422a80a3062d) (w 0xf1441844558826 0x2d605a80ec878b 0x18c22afc2bd0b99 0xc12d883115aa)) (q (w 0x9fc00545618492 0xfec071842284ff 0x15de23d84368adf 0x1052021c2d30085) (w 0xa162de8477050a 0x3f61fc84ab01f9 0x2a1fccaad0bb1 0xf0442741c5838a)))) (q (q (q (w 0xf062d084af0f62 0xfcc1e082e507f1 0xf0636085bb0b42 0x1c321fcc4b30e1d) (w 0x11243f443b18762 0x2c5118077082a 0x1441e084b70762 0x1c3c1fc83f30b42)) (q (w 0x1c1c37d83408763 0xec61d886ff0783 0xec41e0842d0dfd 0xfe638a800a8763) (w 0xec43808acb00e1 0xaea1d8c2f10e1e 0x3043a08465130e 0x38c33f44498e0e))) (q (q (w 0x10b408487f70842 0x160c1a086fe8b07 0x12c419e87070df6 0x2222c1cae10e02) (w 0xd0452586ff01ba 0x1c1c37d85830016 0x2b8438084b1067a 0x2b841e087008113)) (q (w 0x160e2b387a88783 0x134c4ff82ab0ffd 0x123404387051542 0x18cc26d86590b06) (w 0x1c2c38386fb0c32 0x1bfc0f683b11376 0x2b144ed42ab8782 0x13cc5118585006a))))) (q (q (q (q (w 0x1fdc196835509d6 0x814294848d0e06 0xf0437f842d0556 0x1c042e585270b9e) (w 0x8161d885b115c2 0x18b4336812f141d 0x12fc25e89b1041e 0x1c1c247881f1386)) (q (w 0x1c042e585cf03da 0xaae1d885b115c2 0x81424d84910979 0xec457087010556) (w 0x816570870108d6 0x16f425587f708a9 0x10b42d68a13142e 0x1b043868aad07e6))) (q (q (w 0x2241e082050dfe 0x81607184208113 0x15f42bd84dd116d 0xc5416a42ab818e) (w 0xc5606382ba85ab 0xce41a789b70fa9 0x288c0cd800a869f 0x11561ef88248763)) (q (w 0x46e2ac811b0be5 0x234a24dc4b30f79 0x12c450b44dd88d6 0x95612a800a8b07) (w 0x2a22dc45b097d 0xb2614f82c9078a 0xf1609180bf14b5 0xbfc50481e11461)))) (q (q (q (w 0x261200ec2ad003a 0x4420f0c9fd056e 0x594005411188e2 0x996132800a82cb) (w 0x2a134c2690015 0xb1c005426784ce 0x9ae135800a855b 0x352136c26d0015)) (q (w 0x34400540d584b2 0x34e069800a81a3 0x2a13dc27b0015 0x94c005416b82d6) (w 0xb16162800a84a7 0x2a0b6c16d0015 0x964141417182e2 0x7d60fa800a8507))) (q (q (w 0x2a163c8550015 0x245400545899222 0x16f6355800a8b2f 0x2a04dc09b0015) (w 0x159400545bf8f8e 0x170e4a2800a8acb 0x2a2fcc60d0015 0x1bbc00541098212)) (q (w 0x1836375800a8bff 0x2a320c8650015 0x29440054647944a 0xbb6176800a8c97) (w 0x2a0b9c1730015 0x175c00546539582 0x76e0ed800a8baf 0x2a0ecc1d90015))))))) (q (q (q (q (q (q (w 0x96456242c18582 0x25e04b800a8cbf 0xb0a331ca1b0015 0x96400842c384b2) (w 0xfa61f4800a8023 0x2a016c2590059 0x13fc00541898312 0x96612c826289ff)) (q (w 0x162005c1690015 0x15143d4405981c2 0x9820b4c5b10bd2 0x52a067c0cf14e6) (w 0x2af428f4263887e 0x232221fc24904ee 0xb7421f45458186 0x5460aa815110b6))) (q (q (w 0x179221fc0df0c11 0xa9424245e58862 0xfcc2168978890b 0x19c607f869c8cdb) (w 0x234a21bc4a1086d 0x28a233ac0bf057a 0x38c213467f8482 0x10dc23c84730032)) (q (w 0xd6c3f984248d1b 0xcbc33844118822 0x10dc3708411082e 0x12742cd83e30d1a) (w 0x10961f98431067a 0x1ac094813b0d91 0x1ae218800d0d82 0xfcc20887c506fd)))) (q (q (q (w 0x19fc3644129867a 0x24ac499806b05b2 0x15043788425067a 0x4a423c847b03a2) (w 0x1a341f1849d01fe 0x1bd40268431086e 0x10dc21880ff0252 0x127433683e30d1a)) (q (w 0x103c08a890a80d7 0x1274213806b0a86 0x782035c33d0862 0x1e7c2d885cf15ea) (w 0x3c4fe83190b72 0xf8c035801515ee 0x11ec23984790d1a 0x10c41f9843708ae))) (q (q (w 0x11d423e81e480d7 0xbc411b80f48253 0x79c222413b85b2 0x78636a85d683a3) (w 0x1ad427b8ae10ec1 0x78437f80810daa 0x1b54480804e83c3 0x12a42f841e78ede)) (q (w 0x1ad2207c5a10b82 0x1b241a644118102 0x2a439d44258856 0x26120fcc42503f2) (w 0x622212c47908e6 0x1284028842503f2 0x168c1f9842b0b36 0x15fc45f8a588313))))) (q (q (q (q (w 0x128421080dd04ee 0x1ac39684310306 0x10962508a5883f3 0xce44b9857b117e) (w 0x144c035872d03f2 0x28241cd852c83f3 0x1e6a215c2b10b9e 0xcda21bc36913d6)) (q (w 0x83c42d439d873a 0xae428f420b8416 0x4e416042b9854e 0x111615e84dc8583) (w 0x121c55485310535 0xcb42d686cb08e7 0x494017404d809a 0xbe22b832d017e))) (q (q (w 0x29d223cc14f15e1 0xcb4033802b005a 0x16c4293855e8057 0x1f0c2c2877d09d6) (w 0x1ac1f9832d13b6 0x121c23c8a64805b 0xac32f802d088e 0x1ac026877b06aa)) (q (w 0x284016402b805e 0xef43be402d86aa 0x13cc2938563081e 0x111c0168385006a) (w 0x1dec0158363080e 0xbc1aa806b009a 0x121a015c32d029a 0x164403283d70466)))) (q (q (q (w 0xb0c53a831104b2 0xcb401580090022 0xfdc46780d48023 0x44209841b0b22) (w 0xf4419a4011865a 0xf8c239402b802a 0xdfc18d83590826 0x25c0a6831906f2)) (q (w 0x2b3a016c32d0022 0x16fa015c02b07b6 0xb2017c1730b22 0x44017832d0056) (w 0x1abc54c87008057 0xe142c28050805b 0x111c04b814d005e 0xfd419680110826))) (q (q (w 0x290c01640358056 0xf9c01a884102da 0x2c422b8acf078e 0xfd41c28a750826) (w 0x25c017802b09aa 0x10b4196814d0022 0x14d40b884f28023 0xb647084f28057)) (q (w 0xb1a017c44d0035 0xac422540359522 0x25e16a82fa809b 0x17a2050c48f08b5) (w 0x12ac2c142338416 0x4f41d7861284b3 0x4f62e785b30986 0x4c429e82c388d6)))))) (q (q (q (q (q (w 0x1c0437d80890df2 0x1fa16ac5c900d6 0x1be403587010e0e 0x2ab4336870f0112) (w 0xec2188c2d50e1a 0xc4450982590fee 0x224216897b0df2 0x9661f982d50e1a)) (q (w 0x31216ac2a11575 0x1c3412c86ff0a7a 0x202c53e80328623 0xa361d7828c8067) (w 0x5da196c0cd108d 0x5de066882d0afe 0xe1a19ac45d09d9 0x96437f844908ca))) (q (q (w 0xe1e2a3893286c7 0x61616f818510b5 0x10642d80410f7d 0x1bfc09883631175) (w 0xe3415d436384b2 0x217c13542bb8816 0x28bc5238622871b 0x27fa1d8c4630562)) (q (w 0xef632c86930a9e 0x285c1e8c4a11049 0x374213831115ba 0x1bfc060812301da) (w 0x1be41f1843104b2 0xd8c38040898112 0xf0437c40898112 0x22612c86ff0112)))) (q (q (q (w 0x1f4c29f81710915 0x206212cc0810f1a 0x241c3cf431188fa 0xd8e2188add127e) (w 0xf0636684351401 0x126a1fac0c109c1 0xb7c11943f78b42 0x101e23188a68467)) (q (w 0x106e06f80e10bf9 0x13da0bac46b02e9 0xb640c944479526 0x112629886d68327) (w 0x25c24289af0349 0x2494050866106ea 0x22204bc5b10266 0x1d4c29040a1837a))) (q (q (w 0x6962c982668267 0x2220dec2410111 0x940d3416d82da 0xaf423585d086eb) (w 0x6e60dc8088857b 0x18420ddc1bb0111 0x112e25784c90b16 0x183a226c4b30a45)) (q (w 0xea44768a0b0512 0xbac2f985c10db2 0x1572144c5510b3e 0x168443743a98962) (w 0xa140f244738b76 0xa161a283f30b5a 0xe3e4c483b7071d 0xbec1e282030001))))) (q (q (q (q (w 0x3cc07682ff0076 0x5a2000c0bf055e 0x20821e2c45f08da 0x1b0c27b447987c6) (w 0x1a0433c84310d3e 0x1a144d580f288f7 0x1a7c02f8447025e 0x111e1f383e30036)) (q (w 0x3841cb80c7102d 0x28dc35f880501be 0x121627b815711e2 0x2b840fc84f10d09) (w 0xd6c02a860f00d6 0x121423d852b088e 0x2244dd87570d02 0x3044568906888f))) (q (q (w 0x16f2243c5ad0d0a 0x111c24e80d715d6 0xa1c47a8055090e 0x226423d8add00d6) (w 0x1a7c57081f915de 0x1a744dd8757090a 0x214a223c0890d02 0x7e457784470672)) (q (w 0x1a74242869f15c2 0x26ec3ab86810a2a 0xf4419b41f98112 0x121434f806b07c6) (w 0x22434081f908f6 0x1d5c18e8a770d3a 0xcd43f641f99376 0x7e618e81f90a62)))) (q (q (q (w 0xcd624b849d0711 0xff21e8c63d09ed 0x10921fec431084e 0xcde03583370746) (w 0xff408f80c11135 0x13b21d1c5a100e2 0x131c22b88830a4e 0x1a4419a83a30d2e)) (q (w 0x1a1419b86a50656 0xc74035843107c6 0x1d0219ac31708ba 0x1a1419a869f063e) (w 0x1b240988000866f 0x1a7c18686790482 0x75c0a28317066a 0x19ac0ae80bd0a4e))) (q (q (w 0x1a0418f83170d3a 0x123c40e8606828b 0x75e29789c90d0e 0x75c1c8839b0985) (w 0x76c09889dd075a 0xf440f58089028a 0x1a7426980bd0cd6 0x1a0418f830d0cf2)) (q (w 0x1a7c19b809f0d2e 0x20a418b86f1066a 0x20a455f409f862e 0x27e18b86f1013e) (w 0xc5a0a2c8290db9 0x10f422d41d79052 0x8bc31d863303b7 0x4c44ee82b705fe)))))))) (q (q (q (q (q (q (q (w 0x6dc1ab85728737 0xc5c0a4845d0482 0x1684249841e86af 0x88404b834f0dea) (w 0xadc1d682ff0736 0x10b41ab86c90262 0x22429385290652 0x19ac1e88a0d03d6)) (q (w 0x5140eb869d09a6 0xc7c1868679013e 0x1a0419a869f062e 0xcda04bc33707e6) (w 0xc5c04b86ed0f9a 0x27e14f838c812f 0x27c31141d79166 0x53419b409f88c6))) (q (q (w 0x1a4204bc097062e 0x16c28f414d83f2 0x186c00d87690516 0x6dc110824305fe) (w 0x19e407680f300aa 0x1b520fcc131061a 0xc5e05880c109b2 0x134c09889dd03f1)) (q (w 0xcf4243838883f3 0x240c56e835900aa 0x7e434f843107c6 0x1a743ab8145062e) (w 0x5240a388291376 0x1a4404b878d0d02 0xba0a6c14d0d92 0x15418b802f80d2)))) (q (q (q (w 0x5240a38097036e 0x534570869f0482 0xc5e06a84d883f3 0x1a7c04b878d09ee) (w 0x7e436a808915c2 0x13da0fcc14d0d22 0xba19ac0c10d46 0x22412081b700aa)) (q (w 0x51c0fc80c1066a 0x25c3c686810292 0x1a440a68ae10d3e 0x52604b8316805f) (w 0x194c04487ed09ed 0x2b8434f8097063a 0x2220a6c6910102 0x5342eb825909ee))) (q (q (w 0x1a7c01780970292 0x1aea0a4c69115c2 0x23a420980b108ae 0xbc18d81310632) (w 0x524344844f0d3e 0x5262168691012e 0x19e41ca83410d3d 0xdfc0a48685061a)) (q (w 0x526017838506f2 0x3f2017c017005d 0x12c414040fd8b8a 0x7e625083a8829b) (w 0x81a120c6a50d69 0xf3c1dd4207826a 0xa064fc856484b3 0x185a18bc51711b1))))) (q (q (q (q (w 0x29c052433780d6 0x29e28b8618814b 0xee201ac5d30069 0x8f4044433d89a6) (w 0x59e0b38088847b 0x2220b2c1650111 0x90c044427b84f6 0x8d611a80888487)) (q (w 0x222034c0690111 0x5ac044406580ca 0x6360c6808882d7 0x2220c7c18f0111) (w 0x5bc04441918322 0x19e033808882df 0x22213fc27f0111 0x6cc04441b5836a))) (q (q (w 0x2260db80888367 0xa1a0dbc197111d 0x3042a94197832e 0x2d606f80b4850f) (w 0xd3e18686790681 0x6da12bc0d504ad 0x168c2858505043a 0x13aa1abc319063a)) (q (w 0x16c423185cb0a4e 0xe6e21889928713 0x183c0a4831d0711 0xe1404b83190736) (w 0x44342837906fe 0x13ac29388a88713 0x10a406e818304ee 0xe2434b85a10966)))) (q (q (q (w 0x1a141cd860f08c6 0xc741ab869d0022 0xde418d8319012e 0xd5e0a4837f070a) (w 0x57c1c4c16d09dd 0xe8e0a4831d012e 0x149c04b82bd0711 0xc741d186850536)) (q (w 0xa6e0a4838506fe 0x1a7c12b815f0d09 0xc741ab83890536 0x23a212bc149012e) (w 0x25c4cb8685137e 0xc6c04a429b8292 0x298c13740958632 0x3c434b80e112ba))) (q (q (w 0x24a424680950b42 0x6c34283c90796 0xd6402a8069085a 0x19e426183c706ba) (w 0x52412b8681061a 0xdfc1c2839b0c1e 0x25604b831906f2 0xa6a034c0691399)) (q (w 0xd7c1ac8055078e 0x2542318685085a 0x183c034801b025e 0xc640a480970736) (w 0x6e1bf838506f2 0x256105818709f5 0x6a097c219036d 0x2a40a44145828a)))))) (q (q (q (q (q (w 0x61c13f85aa830f 0x13ba10cc7570b3a 0xc7404b8257028e 0x13dc21c869e828f) (w 0x61c3ab8219028e 0x8665708688828f 0x23ec2c68431123d 0x86416c86970b42)) (q (w 0x3c616880f101ba 0x86407889710291 0x15404b867c81e3 0x48c34440f181e2) (w 0x1a7a078c0f115c2 0x6a10cc0f1024a 0x1a0c0c3827b1102 0xe240a286810a1a))) (q (q (w 0xc7404b8679061a 0x524078869f08d6 0x25e1d78147030e 0x1a7c04b801109ed) (w 0x12fc261818701e2 0x1a7c0a4846b0432 0xcca04bc68501e2 0x51626183af087a)) (q (w 0x11ac18684bf056e 0x1a7c34481310292 0x1a7a04bc09701e2 0x25e04b80f1069e) (w 0xcf44ee88030755 0x5260de80a0828f 0x30c077802104bd 0x3be1f185e48187)))) (q (q (q (w 0x2fc15789e50001 0x1e640c3c1230003 0x15443a642198eb2 0x1f7430442578c22) (w 0xd44211425f95f2 0x16144bf826f8852 0x26b427984ed0656 0x17ba14dc4f30662)) (q (w 0xe6418a87f90a92 0x2ae416f88030e82 0xda418a42bd8c12 0xaf408680f706de) (w 0x221c153861d018e 0x37c070881b018e 0xc3612480c8857b 0x3b409282bd0659))) (q (q (w 0xaf609280c1061a 0x772181c27b0605 0x28ba186c23d046a 0x10cc252431588c6) (w 0x6260c487328633 0x26a218dc2d1021d 0x25cc2a1857d1092 0x197a18ec18313aa)) (q (w 0x20dc133432b946a 0x224c0224267882a 0x11c0258a208663 0x28453c81b8808f) (w 0x6e61a985ce8097 0x299426488c10c1d 0x1dc43b984d70aa2 0x69c28a8513029e))))) (q (q (q (q (w 0x9c4024333835a 0x18b44c0434f8052 0x6844fd88fe86a3 0x60c4f943538452) (w 0x15d42e6435782fa 0xb6e16d838686b3 0x1f544e1892f0f75 0x16c426987ff0bd2)) (q (w 0x1cbc226877286bf 0x17c1fa43698efa 0xde62d082e486df 0x2a436c82ad07ed) (w 0xbac181437f8ef6 0x18021c3c1bd070b 0x1a4c08f8ae3118a 0xb44334854f060e))) (q (q (w 0x150c1da820f04a2 0x13344a1827704f2 0x16344ab420f8306 0x12cc17585f513de) (w 0x2a41c3820f01ba 0xa243b986d90e86 0xdfe3bd837f0b42 0xe1e3bd86d90389)) (q (w 0x1754163839f0235 0x46e2dd85370f82 0x12a44b086111511 0x5dc3b843998b76) (w 0x1d84066898d02ae 0xf41cc860f139e 0x3363bd872f070e 0x103a0bbc19b0e5d)))) (q (q (q (w 0x46c16389850ab2 0xe1e1bc803d0b42 0x11dc1ccc32d0e59 0xde43ed829f08ae) (w 0xe621cdc63f070e 0x115c1cd8985139e 0xde401e87db053e 0xba1bcc63f070e)) (q (w 0x222017c00d0026 0x1544239438782ce 0xe6e50385228733 0x103c476800713f9) (w 0x6ca1d1c1bd0aa2 0x10640c6840d008e 0x163c12980970bb2 0x1904136826501a6))) (q (q (w 0x6f4040827b09fe 0x63e0c78a5e808f 0xe520d9c1830dc9 0x1cb21cac47d08ea) (w 0xd422443a995c2 0xeae2e4802f02da 0xee629a823d0ae5 0x10221ddc16d09e5)) (q (w 0xf262a88a0b10ee 0x1f9a1e5c0a90f21 0xce42a180dd0f72 0x60c4f781b304f2) (w 0x3c04b43cf893e 0x95a007c019002a 0x85200ac49f0b3e 0x541a4800f07be))))))) (q (q (q (q (q (q (w 0x663cc8340802b 0x4f2015c02b07ed 0x4f639f846b046e 0x3a10ac455001d) (w 0xd26522825789c6 0x5c006801301e1 0xf4614f861481e3 0x1e2a1fac5431351)) (q (w 0x27ec1b8851913fe 0x88432e82ab05fa 0x2843058609150e 0x15401d80df0c42) (w 0x3b452d841b029e 0x31c0f988a101e6 0xa0c00182490262 0x1e2c4fd403b8b4a))) (q (q (w 0x2a1c110850f05fa 0x15431086090142 0x106c0a780e101be 0x22843d38a5b01e6) (w 0xec09880c703e6 0x169414180030492 0xaae23184048077 0xec1fec7350681)) (q (w 0xc84076403b8006 0xec2ab43218006 0xc9c4f081608077 0x1d6c23681eb09be) (w 0x21b402680cf04c2 0xe52026c0c70562 0x13410c40cf807a 0xec24f8a59019e)))) (q (q (q (w 0x33c14c8846809b 0x1340638a5908ae 0x201dc03b093e 0x1cb439f87670262) (w 0x19d2000c03b0ec2 0x136067876d08ae 0xd2a0b0c3b907ed 0x421883e3009a)) (q (w 0x4ac09e40018076 0x312026c72d0077 0x39413740c5856e 0x9541c48173012e) (w 0x62072c5930b2a 0xbe0178003038a 0x10da09ec0030681 0x237c15d8665004e))) (q (q (w 0x24a40d88a2b075e 0x177c09882198cce 0x1724231837d0006 0x2dc0a3893684c3) (w 0x24a45018085028a 0x118c1be82610262 0xbe001802f0b92 0x39418f847103ad)) (q (w 0x16840b684b30056 0x16c40d41458db2 0x18e407980ed045e 0x18d4318860715f2) (w 0xbec17f82d303a2 0x84335405b8006 0x3cc076881b0046 0xa9431a863115f2))))) (q (q (q (q (w 0x277419e805b056a 0x1dc409184d30006 0x1dcc0e2877b028a 0x401787750db2) (w 0x39418f809e805f 0xae2d0816d0056 0x16e39a83410e5d 0xe32017c003005e)) (q (w 0x13cc276831f0b26 0x712072c527013f 0x108a078c0f10002 0x22fc1f580c11136) (w 0x10c452c8071023e 0xbe01785a1093e 0x516259802b0289 0x1e0409884630431))) (q (q (w 0x5162ef81450ffa 0x5c0068013012d 0xc00c877a801b 0x5e3c583408027) (w 0x51426d850f0ffa 0x71400680030026 0x66000800d005e 0x342ef822b0055)) (q (w 0x118c45881188057 0x1cec0158ac8828b 0x40e280190e5e 0x58200cc00d005e) (w 0x45c11d402b87c6 0x8f40e784890692 0x3452c807107ee 0x3c4218849f0b42)))) (q (q (q (w 0xc7c01640198032 0xec3b0402d9166 0x7143b6802f8e5a 0xee00c80010daa) (w 0xce417d82d10371 0xac3b184b90a1e 0x1c411b8457023e 0x127c21883e30696)) (q (w 0x16840e2876d0076 0x1d9439686d50002 0x1343b640018032 0xae254800e8033) (w 0x3a01dc29f01c9 0xbac1fb84e3039e 0x6f4026c5a1000e 0x23b401540018002))) (q (q (w 0xfc14a855914aa 0x2003c081000e 0xc843184001801a 0x3961cc873a807f) (w 0x232c50380dd0901 0x56c0be85df08e6 0x3c644480010aa2 0x1cbc06382ab01c9)) (q (w 0x3a078c00101e2 0x162c1e484c907be 0x51e1f8849f0c22 0x3c6006800101e2) (w 0x1544207844b001d 0x6f42a888ed02c3 0x3c607880010373 0x3a0e8c0c50e5d)))))) (q (q (q (q (w 0x75e01e811b081e 0x4a10cc59f0f2d 0x8be2cf855103ae 0x8d430d887b0635) (w 0x149c2b68221047a 0x12341d788df0f36 0x199c25f81b1078e 0x154400185df0262)) (q (w 0x15440eb846306fa 0x341fe822f0b3e 0x8be000800301e2 0x15440eb81d10ef5) (w 0x34000859f01e2 0xa7c1c241d1845e 0xe8c29384630ba2 0x154414482810ad6))) (q (q (w 0x167c0e8827b037a 0x51a078c0f10002 0x3c400081d1801a 0x6d440d858681e3) (w 0xb5c16982210c62 0x4c42518143003a 0x14040a780250506 0x11cc3b682b1114a)) (q (w 0x1d9c2d281b90e5a 0x154407887610e7e 0xc340ea401d8002 0x129c46a87e30432) (w 0x961f885510b3e 0x760068001003a 0x75c3b68147005d 0x167c00e85510372)))) (q (q (q (w 0x6078800d0002 0x17d200cc2ed0031 0xb4406e833904fa 0x168444c8a3713de) (w 0x163419c831c803b 0xbe2d084230842 0x236a078ca3701ba 0xfd20dcc2a90b6a)) (q (w 0x60c13c894305a2 0xce42c685b883ab 0x37424f84cd03aa 0x20fa017c49f005e) (w 0x10c401741d584a6 0xfbc2c0402f8a26 0x18843e4421984a2 0x8be4c1841b01d2))) (q (w 0x8d63bd85990ee5 0x145432b85990f0d 0x1d443b842378002 0x8ee28985150ee6) (w 0x128c3a10201 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,140201960611880),(1,67),(2,139649050722388),(3,9408708776235615141940),(5,127008962355252),(6,163),(7,14631420108),(8,1876181),(9,138553498501205),(10,77077802691066919245971629),(11,1035883995898486850),(12,631419243323910952481649754164),(13,729663412976517160),(14,9408839333890664865833),(18,1148544913673306152),(21,140202699505868),(22,8449347444823514849340),(23,1148541608158617641),(24,468401852191678500),(25,20771337580030681127386425495774412844),(26,76472712488368409553420340),(27,7342691439533838475398),(28,12818227222),(29,69217054195936639607873588),(30,17114833103),(31,32038674280816295408828436),(32,4161183751),(33,1751958533525987372),(34,67103352554075441764769833),(35,76472417272885594477199400),(36,126455515504777),(37,8486331026406911295528),(38,140200685994146),(39,1148539963723579554),(40,1108007568621060231),(41,140203236565127),(44,2751627271),(45,1008911875352051776),(48,19948751844240868136501252),(49,53330676531260),(50,9195020328),(51,9195003944),(52,108864805675048),(53,1843413),(56,17114603680),(57,139103590383803),(58,140202833805457),(59,76170591758970140204089492),(60,1148557009711014095),(61,130857387696350),(62,56631627472937),(63,69826102698049),(64,139101174472756),(65,15369732309),(66,32040260898990309553471508),(67,15503966421),(68,792724804889280552),(69,8389042226),(71,572025876515348512),(72,15504023591),(73,932341890627543176),(74,468430992672464943),(75,9798992004),(76,9076797940563893182502),(77,140204712501300),(79,71335072812815776356147252),(80,828759099466383400),(82,9076816018191905104019),(83,32946918338680239438708780),(84,1024053),(85,8523849793),(86,972894631594926228),(87,12396648917279309037584),(89,572024229395554336),(90,3557031955),(93,50583239565331),(94,544994935452770372),(97,29140413759493),(98,8389304385),(100,55528894382085),(102,9408848389469840867369),(103,140204712927453),(104,117107988783156),(105,117107988668468),(106,81923415244853),(108,8523287566048020906046),(109,563007134804648013),(114,1148544911458402368),(119,15503990920),(120,77077212327636037957754921),(122,4362584124),(124,12550570131),(126,14765744315),(127,1843335),(128,1071982619355881648),(132,14295277620),(133,17114800341),(135,1148555359436914878),(136,4612068857383210876940),(137,1108004269683499158),(140,563003285440184340),(141,9408979023551284920372),(147,68723839148049),(148,1139534415615549602),(151,105014568730665),(153,170161456337587983386382511922958882422828),(157,954832948380205121),(158,7114334293),(159,140202833838296),(160,8781713125361339580448),(161,53330676514864),(162,563003285440004116),(163,140203236532386),(164,869295894159228968),(165,32040076422541273222185026),(166,14497210503),(168,38387305779774817938227237),(169,463926289976598566),(172,3837377684775725506565),(173,15973802150),(175,8389304373),(176,17114652876),(177,10773348927599370608644),(178,95118829191208),(179,95118829854760),(180,314474552821491685659863695422),(181,90718635196456),(182,125905154768936),(183,125905155432488),(184,125905692565556),(185,125909249073204),(186,138552692973661),(187,123158187999285),(188,1108009218089877654),(189,15503990980),(194,69822545518599),(195,58278545989685),(196,1013427027032457280),(197,262474118076930293647676858374),(198,96218475716648),(199,1108012517094187048),(200,127004801294376),(201,103912372445249),(202,126455515504774),(203,136352328261673),(204,292768064666509353),(205,532533),(206,1026879545892315177),(208,14905446628855839596585),(210,1022420481855356980),(213,38387305950939093246844969),(215,468400752277233669),(216,563003285440143392),(217,495453140528119849),(218,828759099600830504),(219,95668719894569),(220,563003285439995957),(221,869295894293446696),(222,12953460776),(224,139103322087600),(226,140204712411188),(227,139103322153108),(230,38085074315869460290191404),(231,13758759085),(232,17114652897),(233,15973802213),(234,1108009767845453876),(235,9408979023553499512884),(236,139102986395700),(237,563003285842657312),(238,102266259734690),(240,1139527266909978676),(242,119860459266210),(243,954869235418382420),(249,3557031941),(250,1139511872674177076),(251,9150557950242924298360),(252,14966947936),(253,3910988990995329368068),(254,9408979023552426246306),(255,14227628085),(256,4685936921013477875753),(258,122060287819923),(259,12953198727),(260,69825900986415),(261,7449518127),(263,2843679882733143546441092344581993078993526806),(264,490947339595644932),(266,9335065933273613664462),(268,67076786659347),(271,9076816019291618295955),(274,468429889805295621),(275,436884902143975441),(277,122608432431168),(279,257521753752053890361208266773),(280,2679109),(281,69827176079407),(282,9408848388370329288800),(283,77077433670597804372729961),(284,936844940499099784),(285,9408848350435903012905),(286,11879686184),(288,139103590424764),(289,11879456808),(294,252559716987521837668862337028),(296,1071982620563841200),(298,12013690932),(299,1148553158735790270),(300,130856984895630),(301,562979093835259945),(303,14942277077604128309252),(305,262472306053435592238002880532),(306,846777896962129972),(307,4381527900320891116878976013778996),(308,828760198978109492),(309,846774597487591476),(310,846777896022474804),(311,1108007568218300566),(314,562985691710398505),(317,106115287646248),(319,136901613223976),(321,136352328261685),(322,9335052419175860986018),(323,58280895062101),(324,1148544913606451296),(326,67793163348704680956152361997153353772),(329,94294533977181262300711623239246915224621961246457860),(331,53329065574417),(333,9150648035980172623992),(334,35738288988177),(342,106115557072948),(345,110016271425549869557055508),(348,32038969464754120205459460),(350,314468810239385580133931302965),(352,1013416031379800116),(353,4612122903879489126432),(354,139100906020916),(355,1139514621251829812),(356,16980123837),(357,139102986444973),(358,8486529150702231920681),(359,139648111247486),(362,35738087759892),(365,572025879065534511),(370,9408979023550479835298),(372,15504023759),(375,140200551743650),(385,7121298999746991915048),(386,140203706294462),(388,15504023757),(389,97315302416444),(390,102266460979240),(391,572014334193319983),(392,139103322087612),(393,262468981064588178354757353476),(394,4612172460519162650677),(395,4021840609816753848364),(396,136904298954959),(400,218256615145492),(402,1459212463857246212),(403,1459221259950268420),(405,66498890031626626620629045),(406,50583239622709),(408,534828484830633015570338226214),(409,42374132393061257800559636903828439048),(410,1026876246887931945),(411,139103322030256),(413,292768064666263573),(414,544992186538917895),(416,58280626528322),(419,544992186539229222),(422,1040453574210109572),(423,4630945797),(424,38085074315869460088864812),(425,14905446628855235551270),(426,15369674900),(427,9408870925058284265511),(428,68726725304380),(431,172884213733463819398723349341585698930732),(433,1144053408673824894),(435,69823350874134),(436,1008875592609431616),(438,8412688191693260423366),(439,5704589329),(441,8412278300896995581993),(442,1771072099552969424901),(443,563017027993190445),(444,1148557008569647168),(445,138553499295956),(446,16912310364),(447,631425590627190270863875047520),(448,1139534415615606868),(449,46732801130504),(451,6494033127949890265128),(455,314473645979548504753575411756),(458,139103322218702),(461,9408974511704514740348),(462,628943061604271189872566714500),(466,101554380970547025157554192),(467,123709823844560),(468,123709285892160),(469,76473007694820935024934952),(470,3837386691975785865248),(472,4612140935321771057205),(477,1062975419294580776),(478,118479379370171226600882222),(479,77078097870495645380886678),(480,981897982155620454),(481,9298194966416557285481),(482,314474552821491687309735116862),(485,138553900974133),(486,8389402704),(487,9408852844689547051049),(488,1148541612991053885),(491,15369781453),(492,1013429777422925957),(496,9372008965414309183681),(498,140203236532400),(500,1071986469190279220),(504,140203236532443),(507,17114169506),(508,846777896961876020),(510,864744460473876544),(512,15101296859),(514,563000536660877332),(515,563009333559468052),(519,17114710235),(520,1139536612759453748),(524,9335178503470135394356),(526,15504023777),(528,122060287819926),(531,15101190294),(533,110016861820443816769265708),(538,2040039),(540,2040033),(541,131406136729750),(543,1823994134512320516),(544,8523726907),(545,9408947485158948569250),(546,68725986730004),(548,139103590383780),(552,138555176222816),(553,1139548160517439581),(554,1139534415682797773),(567,46734747738132),(572,139104194699489),(577,9335115473968623616188),(586,105785658232686375024066638),(588,69827377619015),(593,563003284097843253),(594,123709823844559),(602,140201625485474),(604,8412710711890688999622),(605,13960085613),(610,8744783630414852522182),(615,140200686092433),(626,2089209),(627,752682354924100121503320932357),(628,68725181653069),(635,125350835552297),(636,15503892630),(638,118753631723543),(641,544994935452770340),(643,136903963353284),(644,4686036001857030864941),(648,1040453573002051623),(657,140203236507841),(658,8523395670031263604789),(662,1639370194458083372),(674,29140413915141),(677,1842190506357235744),(678,1648378493358686257),(688,37782842842948655171092521),(691,314468809833471633322033012780),(695,135254830153875),(699,139103322226901),(708,1022420481855488052),(715,1022418281489924148),(716,140204712976574),(723,68726255427661),(724,1148554258716614776),(726,16980287693),(737,9408978994413287260212),(739,126456656355462),(750,1139531664957227170),(753,1071978770998018193),(763,140203706269886),(764,959351393092788276),(766,1751936540138848260),(767,66498779337645338905329716),(768,1769950938648330244),(769,1819512527936364576),(770,136354073288824),(771,1751958533056086060),(772,1823994134176776196),(774,7859209280796557885492),(776,140204511650014),(781,53330676531248),(783,7969952820926124441736),(785,563003285440069692),(787,3350821),(788,554003234286264358),(789,262463237744553761983627837444),(790,1769972931565568044),(791,60480052568105),(792,1783483730447679532),(793,14499618272979467206722),(794,1819512527466643500),(795,1842030525603495980),(799,140204712960188),(801,3187007),(803,9408979010358152020020),(805,9408979012007419461684),(807,3219781),(808,57181517258799),(810,1117009263874285661),(811,1035953266741813289),(813,9150242661430939549736),(815,83023128199221),(817,125909249400884),(823,69827377741889),(825,3318097),(827,3318111),(829,106115624304785),(849,55528894308372),(852,140202431152326),(859,69825297104934),(865,477438192128532521),(867,56631627259945),(869,1139531116745236676),(872,1031448024222597253),(879,10805649428),(889,382843355815747604),(912,1139534415682822360),(916,4362256404),(928,6510256196),(930,6510256136),(936,17114652901),(937,563017029335531597),(943,140204712927422),(961,4685941425713019625513),(973,68726725238869),(979,46732801212438),(981,563009333223923780),(983,5704745013),(987,172881056695185275556332245608118544809988),(997,14315123789751604518916),(1000,1067469668241670228),(1001,106115691282594),(1005,140204712960220),(1006,50583239294995),(1009,1148544913472061602),(1018,15503991003),(1019,14899937415),(1020,119688342092277903713206338),(1026,3557064724),(1027,139103590645948),(1028,139104060145843),(1029,262470492037476332793191841836),(1031,109412279795844),(1033,3579051173861910544396),(1034,118761014739080),(1037,218257487486980),(1039,69825498669118),(1043,2150190453584585924434242635448324),(1047,4362510356),(1048,4026966036),(1052,69827377725500),(1053,69823350833184),(1054,69823350849574),(1057,118761551667336),(1063,1148557009711120606),(1064,140203236507838),(1065,468430990793490473),(1069,4161183782),(1070,14462814863972964352041),(1072,130300517498972),(1075,69823350874150),(1076,54431530385428),(1077,8523227183),(1080,139103590547632),(1082,15503843504),(1089,69827377856604),(1090,8449626689443103457372),(1093,3726656680787848798228),(1094,414377898519330836),(1098,563009333223538710),(1100,56629010014249),(1102,544992182982221832),(1104,5704687652),(1105,137997098778716),(1106,68723839246372),(1107,563009333223923732),(1108,68726725247027),(1114,139103590695076),(1120,1148553160883396798),(1122,2751725575),(1125,3557081110),(1131,46733808074805),(1134,1787965338097451012),(1137,8265010628267090452500),(1138,1013431975908450337),(1141,69827377668156),(1143,495453140528414761),(1145,8389304402),(1150,17593729712135),(1152,122609774608468),(1153,123709555245192),(1156,123709555343520),(1159,262463237744544753136515039236),(1164,136903963353236),(1165,8389402718),(1166,495453140528439334),(1168,563000536660934676),(1171,2398355985748044619813),(1177,69827377872958),(1178,9408947485158747242658),(1187,468412297619251205),(1189,97866870849683),(1190,562985690569449504),(1191,2039992),(1193,140203236311206),(1194,507923),(1196,15101190164),(1197,69825498669088),(1199,17114833086),(1200,140204712902846),(1202,1148554259388268664),(1205,17114833089),(1206,17114652898),(1207,31435797989182994966487072),(1211,563017030409134125),(1214,15973802210),(1215,136354408792184),(1220,69827176546369),(1226,15436906723),(1227,563003285440167968),(1229,138546988802140),(1230,118761216065669),(1232,68725651152941),(1234,68725651284027),(1235,8389361723),(1238,136349576364152),(1244,8707800048278948495422),(1245,249),(1247,9999482888),(1248,140203236565190),(1250,46732801286149),(1253,110016861721360227189096492),(1255,140204712829133),(1257,140203236565158),(1259,32039854998555396720312336),(1261,135254830129302),(1262,3837386693622905561120),(1270,9408974510600371904551),(1272,9408974506756511072358),(1275,46731995906053),(1278,1135026966690889852),(1279,12027772589199156068430),(1281,55531511914501),(1282,42374132388109497791028127430919815206),(1283,138553431408764),(1289,14765695124),(1292,17114579119),(1294,129757876101284),(1300,15839535280),(1302,15101313184),(1305,5704802357),(1306,990910679573217413),(1307,56628405936150),(1309,6510256150),(1310,69827377668161),(1311,2150098845719558045365482201071620),(1314,140202833731774),(1316,3557031958),(1317,6509994006),(1318,53330676203540),(1321,140204511650017),(1324,15101313244),(1326,68727664902229),(1328,5704785973),(1330,15369609380),(1331,139103724937380),(1334,57181517406249),(1342,2535563671855448907461402672087084),(1343,38085074315869460290175015),(1345,68917073725761113961316528),(1349,139103590645924),(1351,69825498456124),(1354,55531041890345),(1357,139103590686896),(1361,3689713644246086500356),(1362,9371981942711529709673),(1368,869299194305044640),(1369,571992889958408224),(1370,9335169515514951745656),(1374,69822545518633),(1382,32038969482772916761436166),(1384,123154966773793),(1385,544994385696464934),(1388,140204713033950),(1390,139103322202328),(1392,1843393),(1396,32038969482773466383122454),(1397,122060287819955),(1404,1824004582758588422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753375 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e62129c3d7001d 0x46c015426192be 0xae2d08961007a 0xc16882610681) (w 0x9861cb83168237 0xec418a862304b6 0x1f2a13ec2b10492 0x272c31142818086)) (q (w 0xa34261429588c6 0xa5417a81b1097e 0xc02186370d0e 0x118c1be82d705a6) (w 0x564149428d8b92 0x1f4269834702a6 0xa320a9c1830c5e 0x13dc0a184db056a))) (q (q (w 0xb4c16b811b04fa 0x2174140411b8002 0x50e16b82d30c5a 0x4a146c4db09ed) (w 0x1012009c2d112be 0x842149c463018e 0x248431185d1035e 0xacc203429988c6)) (q (w 0x15c05742a988c6 0x2e408185fd0362 0x189c339868f0552 0x6b40b186210c4a) (w 0xdf40018a7f0352 0x15e14c85c908c6 0x2be4a381af0815 0x2bc149828d00ad)))) (q (q (q (w 0x97c324405788c6 0x7ac0d4818105c2 0x118c05780030ba2 0x125205cc1bf0386) (w 0x606193836509d2 0x15e02b82bf0171 0x188c2e880270421 0xe9205cc463028a)) (q (w 0xaa40838103011a 0x189431386730d1e 0x145423181a302c6 0x101c108840a811b) (w 0x844454410388c6 0x3a418982770806 0x83404681a70206 0x118c1be8a7f06a2))) (q (q (w 0x2e414582930b92 0xaa2046c0570a2a 0x32e30386870196 0x8e0148023034d) (w 0x8c205801f06e9 0xa2c04680cb02fe 0x1724231837d0172 0xb8200fc0570a2a)) (q (w 0xe5c193864d0c86 0x118c2ef86230ba2 0x602011c0010a2a 0x1914324864f0cee) (w 0x7b43cd87ab05c2 0x145423185df0046 0x8e0df81c30002 0x2360a280270c45))))) (q (q (q (q (w 0x7b420380270f55 0x15c00f8023011a 0x118c08d80010bbe 0xb9431f401f8026) (w 0x1b0c2d081770ee2 0x343bd82350056 0x1dca011c7750002 0x17ec087854311de)) (q (w 0xc5a013c5af0aea 0x15e2e785cd08da 0xccc0d480210501 0xb443b8842b06ae) (w 0x1dd402186870002 0x23642887728043 0xb4c001803300fa 0x8406d877505ae))) (q (q (w 0x8c2d084b3004e 0xadc00082d1003e 0x8ec168801f0046 0x6a2010c01f0002) (w 0x17343b881eb06ae 0x1684259802712ee 0xce01182b50002 0xdfa03ec23b0001)) (q (w 0xcc01040cb8bbe 0x172403e80cb0e5e 0x7e168801f0046 0x8617f88e50b9d) (w 0x82019c02f0f21 0x3c01983df056e 0x17d42a885af0b82 0x16843af849f0bee)))) (q (q (q (w 0x861688001148a 0x152a081c0330001 0x132c347868b023e 0x173c2e684570a5a) (w 0x992083c3df0716 0x65c00e811b82e2 0x15ca0b1c7330e62 0x41c14f8163047e)) (q (w 0x16bc2c780010b4a 0x14ec1ef85f70aa2 0x29142fa85c1001e 0x127c00685a1126a) (w 0x173c11f83d0820f 0x431784710e66 0x150c2d7800d126a 0x16842fa85f70aa2))) (q (q (w 0x40c083c107093e 0x1d7c24f85f70aa2 0x86168801f0042 0x195c2c585c104a5) (w 0x168424f81470bea 0x40e5228001001a 0x58e2d0849f1269 0x7c081802103be)) (q (w 0x186c00fc00d05a2 0xce406e83be8043 0x6cc42982790a86 0x2340bfc5a10306) (w 0x12cc00f80010042 0x25840bf89f0811b 0x69e00084b30303 0x216c0dc80bb121d)))))) (q (q (q (q (q (w 0x1724231837d0006 0x162c33184f6835f 0x34399804f0bea 0x2144027c5a10002) (w 0xda423180af035e 0x69c00085df02fe 0xda2046c01f011a 0x6c64e28899035e)) (q (w 0x4ba046c4b30119 0x9e2097c9d300a6 0x6fe44e818301d6 0x243c0fd80eb0359) (w 0x4bc3b88955044a 0xc04681bf0ee6 0x334152877505fa 0x7c00082f905e2))) (q (q (w 0x25ac39940218042 0x3ae00088990f22 0x1544427839b01c9 0x3962ef85a101d6) (w 0x13dc1bc82eb0e75 0x13da075c001001a 0x39407541ad825e 0xbac39940e58966)) (q (w 0x3a404c811881d7 0x3aa04cc89d0306 0x3942d08099035a 0x8aa04cc001003e) (w 0x2bc0fd809905d6 0x172423181b106fa 0x23400f85df01ca 0x170a04cc0210002)))) (q (q (q (w 0xda41bf80af9132 0x23401080990e5e 0x7c000800d0bbe 0xad430d80cc8043) (w 0x7c00082f105f2 0x3940d3408d8042 0x396124825a8133 0x3a62e781ed0b95)) (q (w 0x12cc027c10f009d 0x16bc139818305de 0x118c07280e90af2 0x77c00f800d0132) (w 0x86000808d0042 0xdfc17588990055 0x234010872f06d2 0x7c000800d0bbe))) (q (q (w 0x1e439082148043 0x3a015c49f0b42 0x168452285f50b82 0x48c17e4079893e) (w 0x33c52c408d803e 0x77c08340cf893e 0x127c00681630302 0x154403d41078002)) (q (w 0x41e7810701d6 0x84046849f003e 0x1ee3a882368043 0x2364548753062d) (w 0x8403e8513002d 0x254a00bc0010006 0x7c42d817d0686 0x14cc0b04107802e))))) (q (q (q (q (w 0x427b855107d2 0x1f400b81070233 0xbf407540178042 0x144c00f8071023e) (w 0x5c01081030002 0x5e0068017028e 0x1a1c14a82f70749 0x269431a86070ce6)) (q (w 0x136c1b9401f88c6 0x15641634021803e 0x3ae2d0863f03ae 0x182457c80df1499) (w 0x1e641a941038006 0x23144fb810313da 0x3453080eb0262 0x72083c001002e))) (q (q (w 0x13dc00082cd0966 0xbc40668001020e 0x4c04c41078002 0xb440574013820e) (w 0x1dcc06680230ef6 0x4e000800d0026 0x6bc101827d06a1 0x17241be89c50372)) (q (w 0x82011c4631342 0x17241be822d0446 0x232010c4631342 0x2362bc857f049e) (w 0x1724231837d0279 0x15c2598026815f 0x168416882d305e6 0x232013c72f0452)))) (q (q (q (w 0x9cc1da824f14fa 0xc01381b310a6 0x8a432881830eea 0x169c0a940578e5e) (w 0x1dcc065865100ae 0x4c2e480af0eea 0x4e00080170bbe 0x26841168223003d)) (q (w 0x1e2c09e401f88c6 0x4c03e80010a26 0x2304128800e8027 0x426b812f05d2) (w 0x15442cf80170442 0xbdc0a040578026 0x123400781990a6e 0x75c56c840f05a2))) (q (q (w 0x167c110803d0b32 0xcd43c3408d8aa2 0x5c0068057011a 0x17da02bc0010026) (w 0x2641688599140e 0x4c2a885df00ae 0x15c14480cc80af 0x40202bc0130002)) (q (w 0x12a425e800f078e 0x228c027408d891a 0x4bc1f4808d0a4e 0x154427a822105d2) (w 0x8c01084630026 0x400b80570bbe 0x42ef802309ee 0x15a010c057002e))))))) (q (q (q (q (q (q (w 0x9c493402388e2 0x32c45282b1152a 0x5c11180570b92 0x4c27a85df06d2) (w 0x43a013c0210002 0x14cc00785c10952 0x1544174812f07d2 0x149c40d8894809f)) (q (w 0x5f4268856d02b2 0x18c40ad896d07ce 0x13c3b88023134a 0x88c11486af004e) (w 0x1d0c3ba8369045a 0x42ef80570042 0x154427a80170442 0x216c08c40218026))) (q (q (w 0x67c009807b05a2 0x8e00080170042 0x46442d82030399 0xdf44d0801f0172) (w 0x177c01185c908c6 0x840cf85150026 0x8403e8001002e 0x4c01980cf0027)) (q (w 0x5c11083e50002 0xfc400a401f8026 0x31400f40158aa2 0x1c409c8732803f) (w 0x4c00f8001005e 0x5c11083e4803f 0xeb2009c01f0026 0x5e405831706b2)))) (q (q (q (w 0x25842a182d10365 0xac42b0401f95b2 0x50a010c2d705a6 0x60c44e81a900ba) (w 0x5c2338a048047 0x136c01182f303b6 0xb4c16b802109ee 0x1cfc3b385df05a2)) (q (w 0x4c44a681830026 0x91c08d40178002 0x9cc27b82ef053e 0x5c251817f00c6) (w 0x169400f876d032e 0x16841788013001a 0x177c48080010306 0x4c3b287610026))) (q (q (w 0x177c480884e802f 0x10aa00fc5510b3e 0x10c08786870b5e 0x3940ab892705a2) (w 0x1db425988a50562 0x5c0098767003e 0xbc400680190002 0x5e00b80130ec2)) (q (w 0x1d8c52283810fb5 0x444c86c305a2 0xe0200cc0130ece 0x6404d864b096a) (w 0x66009876d001a 0x16ec00c8a530ec9 0x6600b80130eda 0x7e000802f002d))))) (q (q (q (q (w 0x65c0f881ef04c9 0x129c308858f002a 0xc143f182d104ea 0x7c3b28551094e) (w 0x4c00685a50032 0x5600b800105e2 0x230400783db0201 0x167c09781b70426)) (q (w 0xcfc02989d30aa2 0x1d9428a87631382 0x4c00080150a26 0x177c480801c802b) (w 0xa5c26786ac802f 0xab426d820f045e 0x16840f3801709ee 0x144c39f800d0bbe))) (q (q (w 0x60c00980150e5a 0x4c3b087650002 0x54291872c802f 0x5e00b84b30026) (w 0x4009802f0ec9 0xbac1824001802e 0x1cb400b80010aa2 0x3a000c013002a)) (q (w 0xf40fe801388ee 0xb0a00ac5a1139e 0x5b40444017856e 0x4c400180168033) (w 0x19c0b780a0803b 0x5e0958016803f 0x19c025816707ed 0x107c0718283101e)))) (q (q (q (w 0x169421689db00a2 0x3400083f30b42 0x170401c85f48043 0x73c20f80dd03ca) (w 0x6f4221842d13b6 0x41f985a10042 0x21c0004021801a 0x87c03b40218042)) (q (w 0x203c30685ff04aa 0x424028841f132a 0xfcc2d0842d0022 0x4011c00d002a) (w 0x8600080870042 0x82013ca4b0ef5 0xf2a010c00100d6 0x84000801501e2))) (q (q (w 0x21c0088657001a 0x560008021085a 0x5400080870045 0x56259800100d6) (w 0x8628e85191311 0x8e16f820b0bd9 0xb640cc8041147d 0x273c4b2402f957a)) (q (w 0xce00685a103fa 0xcc3d182af151d 0x25fc14281f68073 0x10e21685ad146a) (w 0x115c23280390ed5 0x265405240399376 0x11ac3d0404b801e 0x20ba028c039009f)))))) (q (q (q (q (q (w 0x115c0ba89190162 0x3a01cc03900a2 0xca402540518956 0x197c06a81130106) (w 0x141c2178919146a 0x12e2ce843507e6 0x100400783df074d 0x1d84029c4330632)) (q (w 0xe422b8a610096 0xe421887788097 0x129400740578096 0x1daa031c45515ba) (w 0x18c3d0847100d6 0xe43bc84a100ae 0x105201cc4570096 0xfcc021404b8656))) (q (q (w 0x26ec22b8043801a 0x13c4dd87790caa 0x2b84027c9bb0ef2 0x13c02980390e72) (w 0x26740fb403988ae 0x25fc23b82850c0a 0x3421685ad0086 0x1e141e388708087)) (q (w 0x1d5409282bd0986 0x10c3b580390f2a 0x25ac3d14043837a 0x22c3d040438086) (w 0x10e3bc82490086 0xca027c067070d 0x1ce2019c03d156a 0x10e021803d8336)))) (q (q (q (w 0x25fc04382010f1d 0x10c2d680110f0a 0x2fc41780330f46 0xcc22287a08067) (w 0x1e12019c779017e 0xcb414f82411116 0x1e8439c8039018e 0xcc3b5804302be)) (q (w 0xcc178803c8067 0x109c0bc800e8067 0x340ee40398862 0x10e00687d2807b) (w 0x712029c00d058d 0x3420c4057801a 0x1c600681e480c7 0x191a01bc00d006d))) (q (q (w 0x342ee407b801a 0x226006834c80fb 0xfda045c00d05dd 0x34160408d801a) (w 0x29600684108133 0xd2057c00d0251 0x344074035801a 0x32e00684b48173)) (q (w 0x1a066c00d0509 0x340264007801a 0x33e006830c809b 0x11a00dc00d0035) (w 0x340eb4047801a 0x96006802481ab 0x1ce2006c00d01d5 0x3ae01980e595c2))))) (q (q (q (q (w 0x3ac0358a610ed5 0x1c419b40338066 0x3ae2188add0382 0x282078c0af0971) (w 0xca024c1b50092 0x10c55840339376 0x47203ec2cb00fa 0xf4c00741018436)) (q (w 0x19c0328096820f 0x43e008878880cf 0x972020c0410315 0x206c30e41138676) (w 0x2fc37988d68233 0x47600a80328237 0x2624094cae10e69 0x4ae28e85190f3a))) (q (q (w 0xbe1b380df005d 0x2c406381c70edd 0x4e600a8792825f 0x1cf209ec0150f49) (w 0x543be4141802a 0x51e00a879c8287 0x4be0198015025d 0xcc0c18ad30355)) (q (w 0x4f4097817682a7 0x7a4402412f8066 0x11fc00941579062 0x32415c88308027) (w 0x32612480bf1496 0x56e12582a704b9 0x57e05f88fd1491 0x1d820b0c8fd01d9)))) (q (q (q (w 0x2b843be41638752 0x7cc0304167802a 0xfec033416f81e6 0xf8c250841f06c2) (w 0x5e61a185a30862 0x5fe16c804110cd 0x216a01fc2d5007d 0x20c401f82f50082)) (q (w 0x543c4403f85aa 0x60603587648083 0x57c0f980b50f6d 0x92409280c902b6) (w 0x1bc086418b900a 0x18743fc80f708d2 0x2554092832102de 0x8c16f81850b6e))) (q (q (w 0x2fc0c581c90466 0x43606e8a4a80df 0x5be246851110b5 0x130c05d80291545) (w 0x11943a0815f111a 0xa60638125050e 0x57e3998ae10ee5 0x61604385ad03f1)) (q (w 0xc7c0bd80690d5d 0x1a61a181210236 0x37416f816f0045 0x1a419080ed0c62) (w 0x2fc0ad818502c6 0x1cea034c15f0686 0x1a40b7c77b15c2 0x4c025406980de)))))))) (q (q (q (q (q (q (q (w 0x12e1f984f9085a 0x12c014c0290edd 0x540de816710ea 0x1a409c813d0282) (w 0x115c509404b8066 0x123407684bf0162 0x1a627c808701ba 0x6d41218a2d0d5d)) (q (w 0x4b40738805029e 0x21ac24682fd023e 0x5f4150817f0046 0x219c1b382830226) (w 0xcc2d2824905b2 0x8e025807f05e2 0x2d416b822700c1 0x31c079803f02c2))) (q (q (w 0x4c40f980690ede 0xcc09c8033002a 0x3bc36f8362807f 0x4f40bb8015025e) (w 0x8c09c803f0066 0x8e019804b05e2 0x232c1c180c30499 0x10a43b380dd0432)) (q (w 0xfac2f3848d010e 0x9241a185a30b02 0x146428d878b028e 0xcc011851d0396) (w 0x123406c40238006 0xb64433852502fa 0x12e1a0876e807f 0x8c030c0bf02ad)))) (q (q (q (w 0x1ccc14f82408047 0x1dfc0aa802f04ba 0x4e405f86a3100a 0xc01982490f16) (w 0x1be0a78a66805f 0x21e27c810d0309 0x1edc0d18a670339 0x292c09280df01e6)) (q (w 0x9242a2800302b6 0x20140a780590d46 0x2b843b840b5817e 0x2284351806f0e62) (w 0x21c05a8163018e 0xfa037c023005e 0x8c017806f0686 0x12c0928068807f))) (q (q (w 0x51c001873d02ce 0x51c0c38033002a 0xcc011802f007e 0x41a017c0610006) (w 0x374013403f87ba 0x1e1a013c4f900d6 0x228435181510122 0x1d64013876d018e)) (q (w 0x1e44019813d0f32 0x18aa011c023005e 0x55c07080df03e6 0x2fc525812502b6) (w 0x9e12482090006 0x43c26980950191 0xcc27a8027154a 0x8c44ff402f8006))))) (q (q (q (q (w 0x2f4287815d064a 0x146428d87810a06 0xbc28b837106d6 0xffc01980150022) (w 0x9c011402f8046 0x143c138891c80c3 0x90408f87810f4e 0x6f4168829f060e)) (q (w 0x1d9c39a85e90f5e 0xcc030851d0a32 0x12a030c02f0046 0x7fc00a8061028e) (w 0x1af2017c033005e 0x1c4258843b0bc6 0x2c423b8013052e 0x10b42d683550106))) (q (q (w 0x29b406e81530082 0xcc2898a370d8e 0x12e011802f023a 0x60c0a98ad30051) (w 0xcc0ff80010a26 0x66c011802f0096 0xfc5688a488053 0x6c197835b0d96)) (q (w 0x108406e80e300ce 0x10b40fc80cd0fee 0x209a00dc06b0b5a 0x46c082834f0176) (w 0x18c43d782490642 0x55c10480c702b6 0x6c0b180c70492 0xbc0958774805f)))) (q (q (q (w 0x28cc0b1402f8bbe 0x54a00dc01b005e 0xc019801b0a26 0x6c0b381408037) (w 0x8c014819b0066 0x8c3cc80268037 0x61c0b740238036 0x6c01187990eb2)) (q (w 0x8c09e80328047 0x12c4028401b8036 0x9e000876e8047 0x6a014c3d90111) (w 0x1284014401b8152 0xbe3fa83430862 0x15c2019c06b0751 0x5e4399403f837a))) (q (q (w 0x1861a18a828097 0x12c40a68205012d 0x11dc009832f00e2 0xfcc2168a13082e) (w 0x1fd41a1802880d3 0x70414f830a8053 0x16b4034406f8622 0xb640c1833080d3)) (q (w 0x20e00d81d480e3 0x6c0234087807a 0x6c0b68a8a808f 0x6c16280728113) (w 0x24600d809880e7 0x6c12a80d104d1 0x23c1c7866e812b 0x29a047c5b11566)))))) (q (q (q (q (q (w 0x114c04f40998722 0xec44140a78036 0xadc016403b805a 0xee00d803a805b) (w 0x15e431485e104e5 0x40c9876e8153 0x3b406e826e816b 0x2c422b84bf091a)) (q (w 0x164405a826b0bb6 0xeec2c2858b0b26 0x4ec3b687d1116a 0x4400084db0ede) (w 0x2c600d816d0262 0x2d605880210681 0x2d405dc79d0681 0xc00880010162))) (q (q (w 0x1dbc3b3807e8163 0x3a03fc0110002 0x74c1848555010e 0x60c059854c810f) (w 0x6841a982910882 0xb64010883b05f6 0x40c05d86990262 0xc03f88c513ee)) (q (w 0x4405881310002 0x2c6008817480ff 0x115c0588081100d 0x20600d80110e5a) (w 0x12fc261848f0131 0x220c0f681250166 0x1dbc26d85b11072 0x78204cc0110002)))) (q (q (q (w 0x262058c01b0022 0x1cb4058876d0102 0x1fc23280818022 0xdf41a040998006) (w 0x264001807f0102 0x1fc1fe80808133 0x6c04c80a50006 0x6c430809e80ff)) (q (w 0x16c40b68839053e 0x162444240818036 0x164414d40998036 0x1e8429888b5013f) (w 0x443b5816d0102 0x17408c40818036 0x2a3c147809d01ee 0xe4c40987451476))) (q (q (w 0x12fc261849113ae 0xa74092881f08ca 0x11943ca808105b2 0x51202ec0110ed6) (w 0x343d04081856e 0x1e8c040800d8036 0x176008876b00ba 0x402040c01b0149)) (q (w 0x171c0ca89ad0146 0x135c2cb806500ce 0x2840da801f12fe 0x6f413d8a65110a) (w 0x6c04087a102da 0x3c07e803c803f 0x8e42b985330a6a 0x91409a83e70126))))) (q (q (q (q (w 0x3cc14b80550d72 0x1ce4040837b024a 0xc3b580c100ba 0x7c00884b700fe) (w 0x119404087a10b62 0x304001805d0e72 0x7e03f80110ed6 0x1ce4046823f0099)) (q (w 0x1e8c00180c100ba 0x4403f876b003e 0x13607c8096803f 0x25c3fb814d00a1) (w 0x14600d83d702e6 0x198c04580cb04ad 0x7a02ec01b07ae 0x9fc4a7401f9376))) (q (q (w 0xa7c04c407f8036 0x24e00d82648117 0x9b204cc01b04d5 0x6c068409d8036) (w 0x28e00d80d28143 0x5c2052c01b04a9 0x6c0fa40b18036 0x14e00d8052816b)) (q (w 0x15a04dc01b0135 0x6c03140578036 0x2f600d84f680c7 0x17e205fc01b07f1) (w 0x6c08440c38036 0x1ee00d807a818f 0x2a064c01b03b1 0x6c0f0400b8036)))) (q (q (q (w 0xd600d8034819b 0x9ea068c01b02d9 0x6c0d240d38036 0x37e00d816a81b3) (w 0xc0a073c01b02c9 0x6c00340ef8036 0x3de00d8266800f 0x35207cc01b0755)) (q (w 0x6c11740d58036 0x6600d801881fb 0x10c42c980a500a1 0x15fc12781328037) (w 0x20f416d849906ee 0x16c40c1878305b2 0xa7c05340518a26 0x34445a858b01ea))) (q (q (w 0x1df416c85310ec2 0x98a053c0110002 0xecc2bf80fd08de 0x1e0c41e86b704f2) (w 0xb6405381830a26 0x1df43ba800309b6 0x4400f87610002 0x29c040872e814f)) (q (w 0x117c0a54081803e 0x3441db803b08da 0x136c028866f1312 0x16c43b087750006) (w 0x43be80810ef6 0x173a053c01f0022 0x34406984710116 0xc5a045c0110ec2))))))) (q (q (q (q (q (q (w 0x102c2bf8397061e 0x23cc44180e9134e 0x144c2d880c108e2 0x16c4053872f0116) (w 0x1df426d80810ef6 0x4400f87610002 0x2c26b80868103 0x2043b985a305d2)) (q (w 0x26ec3bc4081803e 0x3e2040c01f0102 0x1db4044838107aa 0x1b4404b40878022) (w 0x652045c0ff00ce 0x6401b85c70202 0x88404c84211206 0xbf414f80dd00aa))) (q (q (w 0x48c07a80ed01e6 0x13d425080ff0182 0x21c068801b0862 0xf5401a401985b2) (w 0x3440448449072a 0x1e8400c813c8037 0x6604084390036 0xf4299808313f9)) (q (w 0xba42d1818f143a 0x643c884d70016 0x66040801b01a2 0x24cc28c83c50075) (w 0x7c00180110276 0xd6068801905b2 0xb201bc4310115 0x344008802708e2)))) (q (q (q (w 0xe408b8078805b 0x127c2d08a65145a 0x10e401a802d0f46 0x6600c80d10102) (w 0xf429980830781 0xba42d1818f143a 0x3443c784d70016 0x123421880448017)) (q (w 0xb60c182d90d6e 0x2a6c05a82170079 0x1e8401ac07308f2 0xbc421c8197005a) (w 0x107401a8790805b 0xbc421c8197005a 0xe601a813c805b 0xb401c800d0f45))) (q (q (w 0x361788439032e 0xddc0288123011d 0x136c09d89330a32 0x16c416c80030022) (w 0xb60408019001a 0xb401cca3d0ed5 0x6400684390022 0x314013402d8102)) (q (w 0x20400c800d0022 0x14d404f400d805a 0x1684046805d0162 0xb400687a30872) (w 0x6d2006c0810872 0x6f401f8049043a 0x1614442401981a6 0x34401b856f08e2))))) (q (q (q (q (w 0x1cec008872d0862 0x5042d884a10036 0x10741f180190e76 0x24200dc01b01a2) (w 0x14640b4402d81a6 0x3400d40379266 0xf8c00c401b8102 0x6c39c800b09ea)) (q (w 0x20421c800d01a2 0x9e427e88528017 0x660c180a90bd6 0x2b8439d81970069) (w 0x25641f0401b8872 0x11c444180c10a4e 0x3a4130403587c6 0x30423888a70816))) (q (q (w 0x6416e82df0752 0x10c400884db0a26 0x4620e815f0b62 0x6c0088ae10281) (w 0x2c0068081003e 0x2c00680e48017 0x1e82005c0810872 0x9c3b5400d88a2)) (q (w 0x660a187788023 0x31c21687f7012d 0x16b405080230037 0x2b34273401f80d2) (w 0x181c070881b0c72 0x78c1518ae90c62 0x20ec17d886b0042 0x2f4001802385b2)))) (q (q (q (w 0x1cb2013c00b0262 0x150c2b4403b803e 0x149c29485671266 0xf340748883078e) (w 0x16c4059846b12b6 0x1cc439a803b0e76 0xc01381250016 0x1d8400f877a804f)) (q (w 0x48c16c82fb056e 0x25a013c0270e5e 0x25ba01dc0a10146 0x48c011403f88c2) (w 0x182430140238006 0x8c09189f7118a 0xb644aa8003008b 0xc02d80270042))) (q (q (w 0x34c0dd4021804e 0xb240de80ee804f 0x12407380428093 0x6340134047808e) (w 0xf1c30f405180ca 0x12c425584c1001e 0x19c05c801b091a 0x1da02ac42d018e)) (q (w 0x2844a5805b81f6 0x49402a805d814a 0x1561f9842d003e 0x8402a80cd0ed9) (w 0x159c0de89b880ab 0x149c1e683c70722 0x123c24882bf0a2e 0x16c425f88391106)))))) (q (q (q (q (q (w 0x1a623581250006 0x15202ec05d012d 0x7e202ac02100d2 0x10b403287f71086) (w 0x29405080f680d3 0x31c2168069012e 0x11c3bd85b107e6 0x8406980550ec2)) (q (w 0x15600580bd008f 0x17c09089bf0159 0x81c3fb86af03f2 0x7c02e842d07e6) (w 0x1d841f980c7085a 0x11e02380550042 0x9e0328191004d 0x37c0c7804d0079))) (q (q (w 0x168c04e80d901ce 0x10a407180d6807b 0x1362c98591017e 0x15615f806d0221) (w 0xc0ba899b0681 0x2024049405d87fe 0x12402180e70a72 0x174024c2c901a6)) (q (w 0x237202ec021008e 0xb7c1808631023e 0xfb40de803705a2 0x269c14f82bf1406) (w 0x304475847111e6 0x1d0c3b8877b0b4e 0x11c069805d0eea 0x84024800b0042)))) (q (q (q (w 0x17600580bc806f 0x182426f80310c69 0xafc50185cb0afe 0x269c02c87dd0816) (w 0x304475847111e6 0x1d0c3bd80318b62 0x1743b885150eea 0xe7c4dc405f8016)) (q (w 0x18c29c85af0906 0xb9c02182e300fa 0x91433d88e305a2 0x1abc06082c907fe) (w 0x21a40ac404386de 0x10c02f40638646 0x11c01b802100ba 0x2e440a897e806f))) (q (q (w 0x6e063865b0036 0x6c050805b0185 0xfcc063842d135a 0x1441ce835c8037) (w 0x240328345004e 0x2972004c00b037a 0x13401e40278a52 0x1e3c2d1834312fa)) (q (w 0x202c49985470a86 0x269c3ca87550ace 0x2401389d700aa 0x1e543aa85df078e) (w 0x49406987850b62 0x1244247848d08d6 0x2c3b580c11236 0x263b58125132e))))) (q (q (q (q (w 0x304004829f0289 0x1de43d0801b0ed6 0x8401b8779017a 0x12401040098016) (w 0xdc3bc80bd0012 0x2962004c9bb0016 0x15dc21883e301e2 0x1143b1401b8016)) (q (w 0x1d1c4aa84a10aee 0x2b8439882d90f02 0x322010c00b0012 0x6c067849d072a) (w 0x843c3402781d6 0x2b8439840218016 0xdc0558020806f 0x602010c00b0012))) (q (q (w 0x1284014402f805e 0xdb2014c4310f22 0x10c4035834300de 0xde005800907c6) (w 0x24241b781370d65 0x1c40178029006e 0x24011843107c6 0x6c39d40238156)) (q (w 0x2401184a115c2 0xa601980088037 0x11c40de84bb1105 0xfb439a835e805f) (w 0x142423888f3134e 0xf8c017804b09a6 0xa401880db0012 0x2400d81290006)))) (q (q (q (w 0x1cb200dc0210046 0xa6004802d0312 0x12c1e181bd00c1 0x2c21883e3004e) (w 0x13141a18034805f 0xf8c02581bd1452 0xffc00485df0862 0xa41ff802f0016)) (q (w 0x2400d850f0a2a 0x3200dc0230042 0x962010c4b7004e 0x2fc08a80530ab6) (w 0x2bc0fb842715d6 0x128452c8455072a 0x10c41f181971212 0x12dc0068ae10872))) (q (q (w 0x86004801b0042 0x394004806b0071 0x10e4010801b0012 0x1043c240098012) (w 0x1e8a00dc0090016 0x12b403d402180ae 0x26c0658013001e 0x7c09e400f939e)) (q (w 0x241de40138012 0x280c05b8600803f 0x7c3198459010a 0xfc4ee833d075a) (w 0x134c00180190262 0x243ce801b0a1e 0x43d28011004e 0x1e82009c0090026))))))))) (q (q (q (q (w 0x4e00480130042 0x314008401b803a 0x6c0a1801300d6 0x29410f401b8012) (w 0xec04b841500ee 0x10b406383f30b52 0x1e8c2d085c900d6 0x3040a2401d8012)) (q (w 0x7e0048011056e 0x2e411e8195009d 0xd142b7808d1432 0x16841f1813f0972) (w 0x640058431093e 0x13d44ca801d003e 0x2400d87a30026 0xd0400c40138016))) (q (q (w 0x1e4c004879d02f2 0xb3c27c401b8026 0x240098793018e 0x7400d8010803b) (w 0x4f200dc0030012 0x240008017001e 0x3c0128142801f 0x4c09c801b0006)) (q (w 0xec03b40038012 0x10b41a185a90d52 0x1e8c2cf855101aa 0x1e8c0e8800907e6) (w 0x2400980030f1e 0x6406a87a1003e 0x1e3c2cf81d10aa2 0x2400187a30026)))) (q (q (q (w 0x34c0a4400380fe 0x14069809500ce 0x4400480030e7a 0x1d7405d40058012) (w 0x1cf2002c0050012 0x1df40048003005a 0x3ba002c009000a 0x1e0de800705d6)) (q (w 0x1ce2007c0150009 0x14001800f000e 0x2c05e80039376 0x14035877c800b) (w 0x3e00a80078012 0x3c002810b0ef1 0x1dba003c06b000e 0x24003801109ca))) (q (q (w 0x2405e8018801f 0x180a008c0030016 0x1ca402c8123087e 0x1d743ce80c100c6) (w 0x3c00187890a2a 0x1e8c39e800b0012 0x49c35c400b8012 0x4015800d00ea)) (q (w 0x1c0018431096e 0x2c00080110e72 0x10e43be4001800e 0xe0008009000a) (w 0x600184e50001 0x44dd8ae10021 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h14 h15 h27 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h100 h107 h116 h120 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753375 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1130 21),Z2135,Z3319⟩,⟨(R u79 Z343 79),Z1438,Z2376,Z3756⟩,⟨(R u14 Z674 14),Z1653,(R (R Z2619 u59 59) u179 179),Z4025⟩,⟨(R u27 Z944 27),(R u101 Z1895 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4142⟩⟩,⟨⟨(R u1 Z38 1),Z1182,(R u107 Z2218 107),Z3488⟩,⟨(R u65 Z434 65),Z1501,(R u107 (R u79 Z2415 79) 107),Z3868⟩,⟨(R u14 (R u12 Z788 12) 14),Z1729,(R u101 (R u85 Z2742 85) 101),Z4045⟩,⟨Z1001,(R u101 Z1934 101),(R u121 (R u107 Z3037 107) 121),Z4165⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1226 120),(R u37 Z2290 37),Z3551⟩,⟨(R u14 (R u12 Z472 12) 14),Z1527,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3982⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1798 100),Z2804,Z4082⟩,⟨(R u21 Z1045 21),(R u101 Z1996 101),(R u121 Z3143 121),(R u21 Z1045 21)⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2340,Z3663⟩,⟨(R u27 (R u12 Z520 12) 27),(R Z1577 u15 15),(R (R Z2562 u58 58) u178 178),Z4004⟩,⟨Z906,(R (R u100 Z1869 100) u116 116),Z2858,Z4115⟩,⟨(R u21 Z1077 21),Z2052,Z3226,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1141 21),(R (R Z2142 u58 58) u170 170),Z3325⟩,⟨Z366,Z1447,(R Z2380 u78 78),Z3811⟩,⟨(R u14 Z689 14),(R Z1657 u128 128),(R Z2643 u116 116),Z4029⟩,⟨(R u27 Z956 27),(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121),Z4147⟩⟩,⟨⟨(R u1 Z45 1),Z1193,(R u107 Z2222 107),Z3500⟩,⟨(R u65 Z443 65),Z1507,(R u107 Z2420 107),Z3904⟩,⟨(R u14 Z792 14),(R u100 Z1749 100),Z2770,Z4065⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1940 101),(R (R (R Z3100 u116 116) u122 122) u128 128),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z117 65),(R u57 (R u27 Z1239 27) 57),(R u101 Z2310 101),Z3611⟩,⟨(R u14 Z476 14),Z1539,(R Z2484 u128 128),Z3988⟩,⟨(R u85 (R u65 Z868 65) 85),(R u107 Z1808 107),Z2826,Z4088⟩,⟨(R u21 Z1050 21),Z2020,Z3158,(R u21 Z1050 21)⟩⟩,⟨⟨(R u100 Z186 100),(R Z1338 u122 122),(R u14 Z2344 14),Z3670⟩,⟨(R u12 Z567 12),Z1588,(R (R Z2567 u58 58) u178 178),Z4008⟩,⟨Z922,(R u37 Z1875 37),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4119⟩,⟨(R u21 Z1081 21),(R u120 Z2057 120),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1154 u151 151),Z2161,Z3372⟩,⟨Z401,(R u21 Z1456 21),Z2390,Z3818⟩,⟨(R (R u14 Z697 14) u142 142),(R u37 (R u1 Z1672 1) 37),Z2651,Z4035⟩,⟨Z972,(R u37 Z1908 37),(R u121 Z2942 121),Z4152⟩⟩,⟨⟨(R u65 Z66 65),(R Z1206 u56 56),(R u107 (R u100 Z2254 100) 107),Z3521⟩,⟨Z459,Z1513,(R u107 (R u79 Z2426 79) 107),Z3910⟩,⟨(R u12 Z796 12),(R u100 Z1754 100),(R u120 Z2790 120),Z4071⟩,⟨Z1018,(R u37 Z1961 37),(R u57 Z3106 57),Z1018⟩⟩,⟨⟨(R u65 Z129 65),(R u57 (R u27 Z1251 27) 57),(R u101 Z2320 101),Z3635⟩,⟨Z495,Z1553,Z2488,Z3992⟩,⟨Z894,(R u100 Z1846 100),(R u120 Z2837 120),Z4092⟩,⟨(R u85 Z1061 85),(R u120 (R u100 Z2043 100) 120),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1061 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u27 Z1358 27),(R u14 Z2348 14),Z3692⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1606,(R Z2592 u122 122),Z4014⟩,⟨Z927,(R u37 Z1880 37),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4133⟩,⟨(R u85 Z1104 85),(R Z2086 u43 43),(R Z3258 u128 128),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1166 85),(R Z2168 u122 122),Z3382⟩,⟨(R u1 Z408 1),(R u85 Z1487 85),Z2411,Z3824⟩,⟨(R u79 Z771 79),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),Z4041⟩,⟨Z990,(R u37 Z1912 37),(R u121 Z3026 121),Z4158⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1218 120),Z2261,Z3545⟩,⟨(R u14 Z466 14),(R u14 Z1517 14),Z2437,Z3915⟩,⟨(R u79 Z813 79),Z1765,(R u120 Z2794 120),Z4076⟩,⟨(R Z1039 u116 116),(R u101 Z1985 101),(R u57 Z3118 57),(R Z1039 u116 116)⟩⟩,⟨⟨(R u12 Z149 12),Z1288,Z2330,Z3644⟩,⟨(R (R Z508 u76 76) u78 78),(R u27 Z1560 27),Z2537,Z4000⟩,⟨Z899,(R (R u100 Z1865 100) u116 116),(R u120 Z2841 120),Z4099⟩,⟨(R u85 Z1066 85),(R u100 Z2048 100),(R (R Z3207 u122 122) u128 128),(R u85 Z1066 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2366,Z3750⟩,⟨(R u79 Z656 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z4019⟩,⟨Z933,(R u101 Z1890 101),(R u57 Z2925 57),Z4138⟩,⟨(R u85 Z1108 85),(R u121 (R u107 Z2102 107) 121),(R Z3262 u128 128),(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1131 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3321⟩,⟨(R u79 Z344 79),(R (R Z1443 u76 76) u91 91),(R Z2377 u78 78),Z3757⟩,⟨(R u14 Z683 14),(R Z1654 u128 128),(R (R Z2620 u59 59) u179 179),Z4026⟩,⟨(R u27 Z945 27),(R u101 Z1896 101),(R u121 Z2935 121),Z4143⟩⟩,⟨⟨(R u1 Z39 1),Z1187,(R u107 Z2219 107),Z3491⟩,⟨(R u65 Z437 65),(R u14 Z1503 14),Z2416,Z3898⟩,⟨(R u14 (R u12 Z789 12) 14),Z1732,(R u101 (R u85 Z2745 85) 101),Z4047⟩,⟨Z1005,(R u101 Z1936 101),(R u121 (R u107 Z3039 107) 121),Z4166⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1227 120),(R u37 Z2291 37),Z3606⟩,⟨(R u12 Z473 12),Z1530,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3983⟩,⟨(R u21 (R u1 Z847 1) 21),(R u107 (R u100 Z1799 100) 107),Z2806,Z4085⟩,⟨(R u21 Z1046 21),(R u101 Z1998 101),(R u121 Z3144 121),(R u21 Z1046 21)⟩⟩,⟨⟨(R u100 Z174 100),Z1328,Z2341,Z3665⟩,⟨(R u107 (R u79 Z551 79) 107),(R u79 Z1582 79),(R (R Z2563 u58 58) u178 178),Z4005⟩,⟨Z908,(R (R u100 Z1870 100) u116 116),(R u120 Z2888 120),Z4116⟩,⟨(R u21 Z1078 21),(R u120 (R u100 Z2054 100) 120),Z3227,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1142 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3327⟩,⟨Z369,(R u21 Z1449 21),(R Z2381 u78 78),Z3813⟩,⟨(R (R u14 Z692 14) u142 142),(R Z1658 u128 128),(R Z2644 u116 116),Z4031⟩,⟨Z959,Z1905,(R u121 Z2939 121),Z4148⟩⟩,⟨⟨(R u65 Z63 65),Z1194,(R u107 Z2250 107),Z3505⟩,⟨(R u65 Z449 65),(R u14 Z1510 14),(R u107 (R u79 Z2421 79) 107),Z3905⟩,⟨(R u14 Z793 14),(R u100 Z1750 100),Z2771,Z4066⟩,⟨(R (R Z1013 u28 28) u148 148),Z1958,(R (R Z3102 u116 116) u122 122),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1242 57),(R u101 Z2311 101),Z3613⟩,⟨(R u14 Z477 14),Z1541,(R Z2485 u128 128),Z3989⟩,⟨(R u85 (R u65 Z873 65) 85),(R u107 Z1809 107),(R Z2827 u56 56),Z4089⟩,⟨(R u21 Z1052 21),Z2026,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1052 21)⟩⟩,⟨⟨(R Z188 u76 76),(R Z1339 u122 122),(R u14 Z2345 14),Z3689⟩,⟨(R u12 Z570 12),(R u79 Z1589 79),(R (R Z2588 u116 116) u122 122),Z4011⟩,⟨Z923,(R u37 Z1876 37),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4121⟩,⟨(R u21 Z1083 21),Z2064,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1156 85),(R Z2164 u122 122),Z3373⟩,⟨Z404,(R u21 Z1462 21),(R (R Z2404 u15 15) u43 43),Z3820⟩,⟨(R u79 Z751 79),(R u37 (R u1 Z1677 1) 37),Z2656,Z4036⟩,⟨(R Z983 u91 91),(R u37 Z1909 37),(R u121 Z2943 121),Z4153⟩⟩,⟨⟨(R u65 Z67 65),Z1213,(R u107 Z2255 107),Z3522⟩,⟨(R u14 (R u12 Z460 12) 14),(R u14 Z1514 14),(R u107 (R u79 Z2427 79) 107),Z3911⟩,⟨Z797,Z1755,(R u120 Z2791 120),Z4072⟩,⟨Z1036,(R u37 Z1969 37),(R u57 Z3111 57),Z1036⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1268 121),(R u101 Z2322 101),Z3639⟩,⟨Z505,(R u27 Z1554 27),(R u57 Z2490 57),Z3995⟩,⟨Z896,(R u100 Z1851 100),(R u120 Z2838 120),Z4093⟩,⟨(R u85 Z1062 85),(R u100 Z2044 100),Z3204,(R u85 Z1062 85)⟩⟩,⟨⟨Z289,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2356,Z3694⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1608,(R (R Z2593 u116 116) u122 122),Z4015⟩,⟨Z929,(R u37 Z1882 37),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4134⟩,⟨(R u85 Z1105 85),(R u121 (R u107 Z2093 107) 121),(R Z3259 u128 128),(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1167 85),(R Z2169 u122 122),Z3384⟩,⟨(R u1 Z414 1),(R u85 Z1490 85),(R u79 Z2412 79),Z3825⟩,⟨(R u79 Z775 79),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2719 21) 37),Z4042⟩,⟨Z992,(R u37 Z1913 37),(R u121 Z3027 121),Z4159⟩⟩,⟨⟨(R u1 Z90 1),Z1219,(R u100 Z2263 100),Z3546⟩,⟨Z469,Z1518,Z2439,Z3916⟩,⟨Z823,(R (R Z1787 u36 36) u43 43),(R u120 Z2795 120),Z4077⟩,⟨(R Z1040 u116 116),(R u101 Z1986 101),(R u121 Z3132 121),(R Z1040 u116 116)⟩⟩,⟨⟨(R u12 Z152 12),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2332,Z3645⟩,⟨(R (R Z511 u76 76) u78 78),Z1562,Z2541,Z4001⟩,⟨Z901,(R u100 Z1866 100),(R u120 Z2842 120),Z4100⟩,⟨(R u85 Z1069 85),(R u120 (R u100 Z2049 100) 120),(R Z3209 u122 122),(R u85 Z1069 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1431,Z2367,Z3752⟩,⟨(R u79 Z657 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z4020⟩,⟨Z934,(R u101 Z1891 101),(R u57 Z2926 57),Z4139⟩,⟨(R u85 Z1109 85),(R u121 (R u107 Z2106 107) 121),Z3263,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u21 Z1133 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3322⟩,⟨(R u79 Z346 79),(R (R Z1444 u76 76) u91 91),(R Z2378 u78 78),Z3774⟩,⟨(R u14 Z687 14),(R Z1655 u128 128),(R Z2641 u116 116),Z4027⟩,⟨(R u27 Z953 27),(R u101 Z1898 101),(R u121 Z2936 121),Z4145⟩⟩,⟨⟨(R u1 Z43 1),Z1188,(R u107 Z2220 107),Z3495⟩,⟨(R u65 Z440 65),Z1504,(R u79 Z2417 79),Z3899⟩,⟨(R u14 (R u12 Z790 12) 14),(R Z1734 u36 36),(R u101 (R u85 Z2746 85) 101),Z4048⟩,⟨Z1008,(R u101 Z1937 101),Z3052,Z4167⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1228 120),(R Z2299 u173 173),Z3608⟩,⟨(R u12 Z474 12),Z1533,Z2474,Z3984⟩,⟨(R u21 (R u1 Z849 1) 21),(R u107 (R u100 Z1800 100) 107),Z2823,Z4086⟩,⟨(R u21 Z1048 21),Z2009,(R u121 Z3150 121),(R u21 Z1048 21)⟩⟩,⟨⟨(R u100 Z177 100),(R Z1336 u122 122),(R u14 Z2342 14),Z3666⟩,⟨(R u107 (R u79 Z556 79) 107),Z1583,(R (R Z2565 u58 58) u178 178),Z4006⟩,⟨Z920,(R u37 Z1873 37),(R u120 Z2889 120),Z4117⟩,⟨(R u21 Z1079 21),(R u100 Z2055 100),Z3231,(R u21 Z1079 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1143 21),Z2156,Z3328⟩,⟨(R Z374 u136 136),(R u21 Z1452 21),Z2382,Z3816⟩,⟨(R (R u14 Z693 14) u142 142),Z1659,(R Z2645 u116 116),Z4032⟩,⟨Z968,(R u37 Z1906 37),(R u121 Z2940 121),Z4149⟩⟩,⟨⟨(R u65 Z64 65),Z1199,(R u107 (R u100 Z2251 100) 107),Z3517⟩,⟨(R u65 Z450 65),Z1511,(R u79 Z2424 79),Z3907⟩,⟨(R u12 Z794 12),(R u100 Z1752 100),(R Z2776 u56 56),Z4068⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1959 37),(R (R (R Z3104 u116 116) u122 122) u128 128),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1245 57),(R u101 Z2316 101),Z3632⟩,⟨(R u14 Z478 14),Z1544,(R Z2486 u128 128),Z3990⟩,⟨(R u85 (R u65 Z875 65) 85),(R u107 Z1811 107),(R Z2829 u56 56),Z4090⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2034 u36 36) u56 56),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u14 Z261 14),(R Z1340 u122 122),Z2346,Z3690⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u79 Z1595 79),(R (R Z2589 u116 116) u122 122),Z4012⟩,⟨Z924,(R u37 Z1878 37),(R u120 (R Z2908 u116 116) 120),Z4122⟩,⟨(R u21 Z1085 21),(R u57 Z2070 57),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1157 85),(R Z2166 u122 122),Z3375⟩,⟨Z405,(R u85 Z1475 85),(R (R Z2408 u15 15) u43 43),Z3821⟩,⟨(R u79 Z755 79),(R u37 (R u1 Z1678 1) 37),Z2662,Z4037⟩,⟨(R Z988 u91 91),(R u37 Z1910 37),(R u121 Z2944 121),Z4156⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1215 120),(R u107 (R u100 Z2257 100) 107),Z3524⟩,⟨(R u12 Z462 12),Z1515,(R u79 Z2428 79),Z3912⟩,⟨(R u79 Z811 79),Z1758,(R u120 Z2792 120),Z4073⟩,⟨(R Z1037 u116 116),(R u37 Z1970 37),(R u57 Z3112 57),(R Z1037 u116 116)⟩⟩,⟨⟨Z141,(R u121 Z1271 121),Z2325,Z3641⟩,⟨(R (R Z506 u76 76) u78 78),Z1557,Z2511,Z3996⟩,⟨Z897,(R u100 Z1855 100),(R u120 Z2839 120),Z4097⟩,⟨(R u85 Z1064 85),(R u120 Z2045 120),(R (R Z3205 u122 122) u128 128),(R u85 Z1064 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2358,Z3696⟩,⟨Z618,Z1609,Z2594,Z4016⟩,⟨Z930,(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z4135⟩,⟨(R u85 Z1106 85),(R u121 Z2096 121),(R Z3260 u128 128),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1168 85),(R u107 Z2201 107),Z3445⟩,⟨(R u1 Z417 1),(R u85 Z1493 85),(R u107 Z2413 107),Z3854⟩,⟨(R u79 Z776 79),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2720 21) 37),Z4043⟩,⟨Z995,(R u101 Z1932 101),(R u121 (R u107 Z3028 107) 121),Z4160⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1221 120),(R u37 Z2278 37),Z3548⟩,⟨(R u14 (R u12 Z470 12) 14),(R u14 Z1519 14),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3917⟩,⟨Z830,(R u107 (R u100 Z1796 100) 107),Z2796,Z4078⟩,⟨(R Z1041 u116 116),(R u101 Z1987 101),(R u121 Z3137 121),(R Z1041 u116 116)⟩⟩,⟨⟨(R u12 Z155 12),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u14 Z2333 14),Z3651⟩,⟨Z512,(R u27 Z1566 27),Z2551,Z4002⟩,⟨Z903,(R (R u100 Z1867 100) u116 116),Z2849,Z4101⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u100 Z2050 100),(R (R Z3210 u122 122) u128 128),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1433,Z2369,Z3754⟩,⟨(R u79 Z660 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2617 u179 179),Z4021⟩,⟨Z936,(R u101 Z1892 101),(R u57 Z2927 57),Z4140⟩,⟨(R u85 Z1111 85),(R u121 Z2109 121),Z3317,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1140 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3323⟩,⟨Z353,(R (R Z1445 u76 76) u91 91),(R Z2379 u78 78),Z3810⟩,⟨(R u14 Z688 14),(R Z1656 u128 128),(R Z2642 u116 116),Z4028⟩,⟨(R u27 Z954 27),(R u101 Z1901 101),(R u121 Z2937 121),Z4146⟩⟩,⟨⟨(R u1 Z44 1),Z1190,(R u107 Z2221 107),Z3496⟩,⟨(R u65 Z441 65),(R u14 Z1506 14),(R u79 Z2418 79),Z3901⟩,⟨(R u14 Z791 14),(R Z1735 u36 36),Z2753,Z4049⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1939 101),(R (R (R Z3099 u116 116) u122 122) u128 128),(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z116 65),Z1235,(R u101 Z2304 101),Z3610⟩,⟨(R u12 Z475 12),Z1537,(R Z2482 u128 128),Z3987⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1801 100),Z2824,Z4087⟩,⟨(R u21 Z1049 21),Z2011,Z3155,(R u21 Z1049 21)⟩⟩,⟨⟨(R u100 Z183 100),(R Z1337 u122 122),Z2343,Z3668⟩,⟨(R u12 Z566 12),(R u79 Z1587 79),(R (R Z2566 u58 58) u178 178),Z4007⟩,⟨Z921,(R u37 Z1874 37),(R u120 Z2901 120),Z4118⟩,⟨(R u21 Z1080 21),(R u120 (R u100 Z2056 100) 120),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1144 21),Z2158,Z3351⟩,⟨(R Z375 u136 136),(R u21 Z1455 21),Z2385,Z3817⟩,⟨(R (R u14 Z695 14) u142 142),(R u37 (R u1 Z1666 1) 37),Z2649,Z4033⟩,⟨Z969,(R u37 Z1907 37),(R u121 Z2941 121),Z4151⟩⟩,⟨⟨(R u65 Z65 65),(R Z1205 u56 56),(R u107 Z2252 107),Z3519⟩,⟨Z455,(R u14 Z1512 14),(R u107 Z2425 107),Z3909⟩,⟨(R u12 Z795 12),(R u100 Z1753 100),(R Z2777 u56 56),Z4070⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1960 37),Z3105,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 (R u27 Z1248 27) 57),(R u101 Z2317 101),Z3633⟩,⟨Z479,(R Z1550 u78 78),(R Z2487 u128 128),Z3991⟩,⟨Z883,(R u100 Z1845 100),(R Z2830 u56 56),Z4091⟩,⟨(R u85 Z1060 85),(R u100 Z2042 100),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1060 85)⟩⟩,⟨⟨(R u14 Z262 14),(R u27 Z1353 27),(R u14 Z2347 14),Z3691⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u79 Z1599 79),(R (R Z2591 u116 116) u122 122),Z4013⟩,⟨Z925,(R u37 Z1879 37),(R (R u120 Z2909 120) u128 128),Z4123⟩,⟨(R u85 Z1103 85),(R u57 Z2074 57),(R (R Z3237 u59 59) u191 191),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1159 85),(R Z2167 u122 122),Z3380⟩,⟨Z406,(R u85 Z1481 85),(R u107 Z2409 107),Z3823⟩,⟨(R u79 Z756 79),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z4039⟩,⟨Z989,(R u37 Z1911 37),(R (R u121 Z2945 121) u122 122),Z4157⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1217 120),(R u100 Z2260 100),Z3525⟩,⟨(R u12 Z463 12),(R u14 Z1516 14),Z2435,Z3913⟩,⟨(R u79 Z812 79),Z1763,(R u120 Z2793 120),Z4074⟩,⟨(R Z1038 u116 116),(R u37 Z1972 37),(R u57 Z3117 57),(R Z1038 u116 116)⟩⟩,⟨⟨Z147,(R u121 Z1280 121),Z2329,Z3642⟩,⟨(R (R Z507 u76 76) u78 78),(R u27 Z1558 27),(R u121 Z2516 121),Z3999⟩,⟨Z898,(R u100 Z1857 100),(R u120 Z2840 120),Z4098⟩,⟨(R u85 Z1065 85),Z2046,(R (R Z3206 u122 122) u128 128),(R u85 Z1065 85)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2361,Z3703⟩,⟨(R (R Z644 u5 5) u15 15),Z1620,Z2606,Z4017⟩,⟨Z932,(R u101 Z1889 101),(R u57 Z2924 57),Z4136⟩,⟨(R u85 Z1107 85),(R u121 Z2100 121),(R Z3261 u128 128),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1170 85),(R u107 Z2217 107),Z3446⟩,⟨(R u1 Z420 1),Z1500,(R u107 Z2414 107),Z3866⟩,⟨Z777,Z1712,(R u101 (R u85 Z2736 85) 101),Z4044⟩,⟨Z996,(R u101 Z1933 101),(R u121 Z3036 121),Z4161⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1223 120),(R u37 Z2287 37),Z3550⟩,⟨(R u14 (R u12 Z471 12) 14),(R u14 Z1520 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3981⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1797 100),Z2797,Z4081⟩,⟨(R u21 Z1044 21),(R u101 Z1995 101),(R u121 Z3138 121),(R u21 Z1044 21)⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2335,Z3661⟩,⟨(R u27 (R u12 Z515 12) 27),(R u27 Z1571 27),Z2560,Z4003⟩,⟨Z904,(R (R u100 Z1868 100) u116 116),Z2850,Z4102⟩,⟨Z1076,(R u120 Z2051 120),Z3211,Z1076⟩⟩,⟨⟨(R u79 Z335 79),Z1435,Z2372,Z3755⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z4023⟩,⟨(R u27 Z941 27),(R u101 Z1894 101),(R u57 Z2928 57),Z4141⟩,⟨Z1129,Z2117,Z3318,Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
