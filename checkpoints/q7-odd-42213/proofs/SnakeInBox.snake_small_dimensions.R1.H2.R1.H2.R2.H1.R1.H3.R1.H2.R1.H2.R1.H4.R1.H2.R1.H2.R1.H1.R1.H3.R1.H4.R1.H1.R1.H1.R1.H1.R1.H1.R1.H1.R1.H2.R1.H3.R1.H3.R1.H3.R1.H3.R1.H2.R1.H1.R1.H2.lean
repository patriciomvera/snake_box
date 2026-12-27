import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2756143 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819259559) (lf 972895731106496662) (lf 69827176546366)) (node (lf 10403111059) (lf 140200686117051) (lf 123710025162959) (lf 3211601)) (node (lf 53330676293649) (lf 56630687883271) (lf 128108608643271) (lf 15772155968)) (node (lf 12684992653) (lf 16040714383) (lf 9372022478413690945710) (lf 17047576702))) (node (node (lf 4630814725) (lf 12819341499) (lf 8255168603) (lf 3318163)) (node (lf 46732801122309) (lf 35738356260897) (lf 53332689952801) (lf 3285391)) (node (lf 55528894341157) (lf 745549) (lf 860263) (lf 1597547)) (node (lf 16040452239) (lf 1728595) (lf 811091) (lf 16040452239))) (node (node (lf 10134560903) (lf 35738221977645) (lf 68725987057749) (lf 3326247)) (node (lf 2214780949) (lf 869298094524989600) (lf 1013431976714698912) (lf 15771762704)) (node (lf 126455515504774) (lf 5436448837) (lf 1958123) (lf 139652204838996)) (node (lf 864788446912544912) (lf 51132995510293) (lf 136904768684216) (lf 864788446912544912))) (node (node (lf 13892722831) (lf 139100905971885) (lf 1135030266232520908) (lf 3309887)) (node (lf 14966513807) (lf 55531042086981) (lf 130307766132933) (lf 123157382692916)) (node (lf 1925295) (lf 6376005711) (lf 130307497500845) (lf 126459138850916)) (node (lf 103915996995749) (lf 990910679573102740) (lf 68727732019293) (lf 103915996995749)))) (node (node (node (lf 548883) (lf 104465954029718) (lf 136903762043093) (lf 140204511707358)) (node (lf 1220629) (lf 12953575599) (lf 15101321423) (lf 3277151)) (node (lf 123708011454609) (lf 127007486173319) (lf 131407143297191) (lf 14227767363)) (node (lf 3288719399) (lf 5436465169) (lf 16040927409) (lf 3288719399))) (node (node (lf 13221568645) (lf 12819325083) (lf 14967070931) (lf 3162391)) (node (lf 116558232961156) (lf 35738289143840) (lf 53332622934048) (lf 3187075)) (node (lf 125905692565637) (lf 12175328519692063703106) (lf 991337) (lf 16912449603)) (node (lf 3288719377) (lf 6107619411) (lf 2056419) (lf 3288719377))) (node (node (lf 13355835527) (lf 68723839311917) (lf 8389402717) (lf 3260715)) (node (lf 262164) (lf 680003) (lf 6913040483) (lf 12080021539)) (node (lf 6979715110) (lf 7315497029) (lf 68726792429645) (lf 14362173526)) (node (lf 11289668610479358230546) (lf 50583239688212) (lf 8389615707) (lf 11289668610479358230546))) (node (node (lf 44533509529617) (lf 1135011022429913260) (lf 69825498701915) (lf 3227973)) (node (lf 999903581619536014) (lf 117111747289221) (lf 1062977070778040516) (lf 15772057652)) (node (lf 3288703013) (lf 5302181903) (lf 69826438291535) (lf 138553766936676)) (node (lf 101716973625493) (lf 52232641372183) (lf 563017030879117372) (lf 101716973625493)))) (node (node (node (lf 1597573) (lf 16711688377) (lf 136354006221012) (lf 1148555359906676926)) (node (lf 46732801122323) (lf 17114325179) (lf 17114587355) (lf 3342691)) (node (lf 417827) (lf 1035945575395639430) (lf 1071984270166769830) (lf 15033172035)) (node (lf 7449468967) (lf 12396644407632502292496) (lf 130857723297968) (lf 7449468967))) (node (node (lf 11074183301) (lf 9224227824150620029082) (lf 1810525) (lf 3178789)) (node (lf 1252047976952643590) (lf 106115557171377) (lf 123710025212065) (lf 9664225296)) (node (lf 125356406513796) (lf 1925325) (lf 16712016101) (lf 117661971955796)) (node (lf 11215908654132681342992) (lf 14698586323) (lf 1859763) (lf 11215908654132681342992))) (node (node (lf 9195012228) (lf 8389107765) (lf 123709890978005) (lf 3211569)) (node (lf 6241394709) (lf 1728707) (lf 1876069) (lf 16643981347)) (node (lf 483375) (lf 15906513101) (lf 16980484325) (lf 139652339056726)) (node (lf 1532083) (lf 121510599237829) (lf 17114833147) (lf 1532083))) (node (node (lf 7674638256168252850316) (lf 69823350956079) (lf 69825364451415) (lf 3227975)) (node (lf 532513) (lf 1026932878448541828) (lf 1062977070777794724) (lf 12885450816)) (node (lf 7315234853) (lf 14027448519) (lf 17114718439) (lf 136354877866086)) (node (lf 828761849185206420) (lf 51682885550102) (lf 139105000063196) (lf 828761849185206420)))) (node (node (node (lf 106662426886276) (lf 4228358203) (lf 6376104027) (lf 3227907)) (node (lf 3556941829) (lf 2089151) (lf 17114587343) (lf 3342701)) (node (lf 6778363941) (lf 6979977286) (lf 7047274597) (lf 15435874371)) (node (lf 12819226791) (lf 15101206733) (lf 129757943038128) (lf 12819226791))) (node (node (lf 1543626759) (lf 68723839311931) (lf 68725718605909) (lf 3162407)) (node (lf 1237127) (lf 869299194305118384) (lf 123709622460577) (lf 123154966773776)) (node (lf 10847144907794593103878) (lf 1794243) (lf 909419) (lf 14227955796)) (node (lf 106114751766673) (lf 14698569875) (lf 136904835801273) (lf 106114751766673))) (node (node (lf 94567664820356) (lf 139100906021045) (lf 139103322218709) (lf 3309875)) (node (lf 270233571573268492) (lf 6778626117) (lf 486445941139456068) (lf 12080144436)) (node (lf 1433773) (lf 15906611405) (lf 16980484269) (lf 15772418144)) (node (lf 32988906012708) (lf 990910679573217476) (lf 17114816699) (lf 32988906012708))) (node (node (lf 5570207763) (lf 1432213955031851054) (lf 12913288357382577635406) (lf 3260747)) (node (lf 6510092321) (lf 6912925767) (lf 495453140528414758) (lf 123158187999296)) (node (lf 15906250925) (lf 14966972615) (lf 17114718383) (lf 16644923512)) (node (lf 12416606375) (lf 119311441649815) (lf 139104060407996) (lf 12416606375))))) (node (node (node (node (lf 286727) (lf 104465954128038) (lf 999917878962077846) (lf 69827176415294)) (node (lf 14161207443) (lf 12953575599) (lf 140202833862871) (lf 3293521)) (node (lf 12953329809) (lf 98531217821735768159698950) (lf 131407277777095) (lf 136352327729216)) (node (lf 15906349229) (lf 8781650092566125265038) (lf 16040960233) (lf 138555109113976))) (node (node (lf 9463472261) (lf 12685107379) (lf 14967087323) (lf 3326211)) (node (lf 117110136283283) (lf 35738356162593) (lf 53332555735073) (lf 3309935)) (node (lf 55528894275589) (lf 876623) (lf 8121032805) (lf 1925315)) (node (lf 8781505959783715618958) (lf 5839167571) (lf 811059) (lf 8781505959783715618958))) (node (node (lf 11208302727) (lf 4362575925) (lf 6510321749) (lf 3162411)) (node (lf 2147663892) (lf 1597507) (lf 1013431976446263456) (lf 136349106503696)) (node (lf 3288653861) (lf 6241787981) (lf 1925347) (lf 123159664394326)) (node (lf 1466419) (lf 50583239802948) (lf 136904768684216) (lf 1466419))) (node (node (lf 11745222791) (lf 864795044787683500) (lf 1135028616763703500) (lf 3326271)) (node (lf 855771900466610318) (lf 55531042021381) (lf 130307766132901) (lf 125356405981236)) (node (lf 1925307) (lf 7449747535) (lf 139104127393965) (lf 15301697636)) (node (lf 99517816152213) (lf 1761367) (lf 68727664902236) (lf 99517816152213)))) (node (node (node (lf 9518817198302440767492) (lf 104465551376534) (lf 136904298930391) (lf 140204511707326)) (node (lf 172051) (lf 140200686117039) (lf 17114603743) (lf 3293535)) (node (lf 123158188531856) (lf 127008023044231) (lf 1071984270166999238) (lf 14228676692)) (node (lf 4228259887) (lf 6510223437) (lf 15906709713) (lf 4228259887))) (node (node (lf 10000375941) (lf 16845889723) (lf 14698569883) (lf 3277079)) (node (lf 1237015) (lf 35738289045536) (lf 53332622835744) (lf 3219847)) (node (lf 125906229436549) (lf 1695949) (lf 15638257893) (lf 16913031292)) (node (lf 4362477613) (lf 5839151123) (lf 2056403) (lf 4362477613))) (node (node (lf 11208417415) (lf 8389140541) (lf 68725718556749) (lf 3309867)) (node (lf 14698373275) (lf 811075) (lf 106993846205060452603936802) (lf 548899)) (node (lf 6979715108) (lf 7315628109) (lf 68726792429613) (lf 15772336214)) (node (lf 1482931) (lf 121510599237843) (lf 8389615675) (lf 1482931))) (node (node (lf 360305563516649484) (lf 1135012671898681516) (lf 53332690001999) (lf 3293509)) (node (lf 999903581216882830) (lf 125907840311429) (lf 1062977070778040484) (lf 136351522422836)) (node (lf 4094042157) (lf 7449862223) (lf 69826438291503) (lf 139653278580836)) (node (lf 103915996881045) (lf 51682885648454) (lf 68726725247036) (lf 103915996881045)))) (node (node (node (lf 1204359) (lf 136902151184565) (lf 136354476007638) (lf 3162371)) (node (lf 172037) (lf 17114325179) (lf 140202699579599) (lf 3178861)) (node (lf 811043) (lf 5436399685) (lf 1071983720075411622) (lf 15033983072)) (node (lf 7449600047) (lf 15101206735) (lf 1071986469257216176) (lf 7449600047))) (node (node (lf 13221666949) (lf 1548349) (lf 53332555817045) (lf 3227941)) (node (lf 1237139) (lf 106115557171361) (lf 123710025179297) (lf 13087408144)) (node (lf 1368103) (lf 1695939) (lf 136355080093924) (lf 123159530176596)) (node (lf 106114751783057) (lf 14295916691) (lf 1728691) (lf 106114751783057))) (node (node (lf 9887797121270329483268) (lf 8389107757) (lf 139103322218715) (lf 3326257)) (node (lf 6241624097) (lf 1859779) (lf 59930162520101) (lf 16912449571)) (node (lf 876591) (lf 14832738501) (lf 15906676941) (lf 125359358771296)) (node (lf 1466515) (lf 121510599237781) (lf 16980599003) (lf 1466515))) (node (node (lf 7674638256168252850312) (lf 1432179870104240174) (lf 69825364418639) (lf 3162443)) (node (lf 794657) (lf 1630279) (lf 1892455) (lf 13087801408)) (node (lf 7315365933) (lf 14966989007) (lf 16040911055) (lf 138553901154406)) (node (lf 846776247694688404) (lf 119311441748167) (lf 139105000063164) (lf 846776247694688404)))) (node (node (node (lf 1089541) (lf 4094124083) (lf 6241869907) (lf 3252619)) (node (lf 5704425477) (lf 17114325167) (lf 1843297) (lf 3162479)) (node (lf 3557072901) (lf 6979977284) (lf 7047274597) (lf 15436636262)) (node (lf 11745419407) (lf 123709085556881) (lf 1007715) (lf 11745419407))) (node (node (lf 2617434119) (lf 4094124085) (lf 6241869909) (lf 3211559)) (node (lf 14429642887) (lf 869299194305118368) (lf 1013431976714764496) (lf 125353990062096)) (node (lf 11745419399) (lf 1925339) (lf 876643) (lf 15772319828)) (node (lf 12953460909) (lf 8043744303020015894674) (lf 16712007896) (lf 12953460909))) (node (node (lf 112161729912964) (lf 106115557138605) (lf 139103322218701) (lf 3162431)) (node (lf 10805797015) (lf 6778691653) (lf 486445941139456036) (lf 13087703092)) (node (lf 1532077) (lf 8707854109071898083468) (lf 15906480301) (lf 136354475212896)) (node (lf 32988906012692) (lf 990910679573217428) (lf 16846119099) (lf 32988906012692))) (node (node (lf 3025491222364862709779) (lf 1432213954964701230) (lf 123710025195735) (lf 3293515)) (node (lf 4362346513) (lf 5839052807) (lf 468430992672604198) (lf 125357211287616)) (node (lf 12684992677) (lf 16040714439) (lf 16040714415) (lf 16912449643)) (node (lf 12819308711) (lf 118211661586583) (lf 2089087) (lf 12819308711))))) (node (node (node (node (lf 548871) (lf 104465954128022) (lf 999917328870719638) (lf 69826371108926)) (node (lf 14161240211) (lf 1581247) (lf 15101321431) (lf 3162451)) (node (lf 15100813457) (lf 127008023109831) (lf 128108608413863) (lf 138551351017536)) (node (lf 8707709976289488437388) (lf 1712209) (lf 16040960209) (lf 139654620758136))) (node (node (lf 10000343173) (lf 12685107355) (lf 14832853203) (lf 3350935)) (node (lf 117110136283269) (lf 35738221944865) (lf 53332622934096) (lf 3342703)) (node (lf 88255274414894044026257412) (lf 745539) (lf 8121032805) (lf 16643981379)) (node (lf 1450033) (lf 6107603027) (lf 679987) (lf 1450033))) (node (node (lf 13355786375) (lf 68723839311925) (lf 68725987057741) (lf 3195179)) (node (lf 180244) (lf 565315) (lf 1013430876934635680) (lf 138548129792016)) (node (lf 57177826181156) (lf 7315529805) (lf 2056427) (lf 125358687682646)) (node (lf 3959857203) (lf 50583239802900) (lf 2056315) (lf 3959857203))) (node (node (lf 13892968591) (lf 1135012671898730676) (lf 1826911) (lf 3350935)) (node (lf 999903581619568790) (lf 97926681115943859833552900) (lf 128108474179749) (lf 126455917625396)) (node (lf 128655344124076) (lf 6375989319) (lf 9298226494919463764140) (lf 15772450916)) (node (lf 103916265447589) (lf 52232641470535) (lf 68727664902204) (lf 103916265447589)))) (node (node (node (lf 1106053) (lf 12953526453) (lf 136904298930389) (lf 140204511576254)) (node (lf 3556941843) (lf 17114341567) (lf 140202699612375) (lf 3318163)) (node (lf 303139) (lf 963883583311200390) (lf 1071984270166999206) (lf 14362001475)) (node (lf 7449485359) (lf 5436448785) (lf 15906709681) (lf 7449485359))) (node (node (lf 11074117765) (lf 12550824091) (lf 16846119067) (lf 3293463)) (node (lf 5838659603) (lf 35738154827808) (lf 53332488618016) (lf 98965710602256)) (node (lf 98967590576260) (lf 1679555) (lf 136904835916005) (lf 17046683715)) (node (lf 3288702993) (lf 102157552558725185994768402) (lf 2056371) (lf 3288702993))) (node (node (lf 13355901063) (lf 4094074925) (lf 6241820749) (lf 3326251)) (node (lf 119859250946194) (lf 1614019) (lf 15504023779) (lf 14362001443)) (node (lf 483373) (lf 14027432133) (lf 13429720636300764741676) (lf 136353804124246)) (node (lf 12550840499) (lf 119311307530437) (lf 8523833435) (lf 12550840499))) (node (node (lf 360314360616329228) (lf 1564735) (lf 69825498701911) (lf 3342661)) (node (lf 1318945) (lf 125908377182341) (lf 1044961022799544484) (lf 138550545711156)) (node (lf 7315267629) (lf 7449731087) (lf 13503516619794991923246) (lf 15435915366)) (node (lf 846777897163571364) (lf 51682885648406) (lf 139105067180221) (lf 846777897163571364)))) (node (node (node (lf 1597575) (lf 136352328261812) (lf 136354476007636) (lf 3187075)) (node (lf 434197) (lf 1564847) (lf 14967038159) (lf 3195245)) (node (lf 1351717) (lf 57179973926980) (lf 1908841) (lf 15301640259)) (node (lf 11879702695) (lf 123709085573265) (lf 130857723101360) (lf 11879702695))) (node (node (lf 13221798021) (lf 35738222026805) (lf 68725987057755) (lf 3309861)) (node (lf 14429642899) (lf 106115557105825) (lf 123709890961617) (lf 116557896908816)) (node (lf 6912598055) (lf 1794255) (lf 1925227) (lf 125358553464916)) (node (lf 12953460911) (lf 14698602707) (lf 137454121795762) (lf 12953460911))) (node (node (lf 112709673787525) (lf 106115557187765) (lf 139103053766869) (lf 3227955)) (node (lf 4093812749) (lf 1613893) (lf 55531981545509) (lf 17046683683)) (node (lf 876603) (lf 15906480325) (lf 15906676909) (lf 126458870415456)) (node (lf 1482805) (lf 119311307415701) (lf 16980598971) (lf 1482805))) (node (node (lf 7674638256168252833928) (lf 11732696719620923932718) (lf 12913153249393756520526) (lf 3195211)) (node (lf 4362346513) (lf 5839118407) (lf 61029808136231) (lf 116561118134336)) (node (lf 11879686309) (lf 16040730831) (lf 16040911023) (lf 139653412798566)) (node (lf 846777897163456660) (lf 122610110881991) (lf 139104999932092) (lf 846777897163456660)))) (node (node (node (lf 2483200005) (lf 4228341811) (lf 8255152219) (lf 3260675)) (node (lf 5704687637) (lf 1581121) (lf 53332690051153) (lf 3211631)) (node (lf 6778429477) (lf 647245) (lf 8121032807) (lf 876611)) (node (lf 16040452263) (lf 15101206673) (lf 1007699) (lf 16040452263))) (node (node (lf 4764917767) (lf 68723570860085) (lf 8389369947) (lf 3227943)) (node (lf 1761431) (lf 869299194305052832) (lf 8302034753247350751392) (lf 126453501706256)) (node (lf 15503581351) (lf 1053962173398220994) (lf 1007723) (lf 136353669906516)) (node (lf 11879686289) (lf 1744981) (lf 16712007864) (lf 11879686289))) (node (node (lf 9731956871) (lf 139101174472885) (lf 139103053717709) (lf 3211583)) (node (lf 10805764239) (lf 5704818693) (lf 468429893160960036) (lf 116560312827956)) (node (lf 1925293) (lf 1695823) (lf 139104127590605) (lf 138553498501216)) (node (lf 29140413874196) (lf 972894631594852500) (lf 9372081034554964132026) (lf 29140413874196))) (node (node (lf 10134659219) (lf 12953575611) (lf 140202833862875) (lf 3342667)) (node (lf 6509830161) (lf 6912794631) (lf 495453140528185382) (lf 126456722931776)) (node (lf 11611185293) (lf 13893165199) (lf 140203773452463) (lf 16913358972)) (node (lf 12819308695) (lf 999917878962176198) (lf 69826438225983) (lf 12819308695))))) (node (node (node (node (lf 286739) (lf 101167016493206) (lf 123709622509781) (lf 572024230268092478)) (node (lf 7748434236364146507923) (lf 17114341567) (lf 140202833862863) (lf 3211615)) (node (lf 15101075617) (lf 118211393151111) (lf 127008828350631) (lf 139650862661696)) (node (lf 1433647) (lf 6510223439) (lf 16040960177) (lf 139654889193596))) (node (node (lf 11074084997) (lf 16845873339) (lf 14832853147) (lf 3244301)) (node (lf 98966046916740) (lf 35738289143856) (lf 436900847076114464) (lf 3252619)) (node (lf 125906229502117) (lf 876635) (lf 860261) (lf 16644595832)) (node (lf 4362477615) (lf 5704933395) (lf 67076786634802) (lf 4362477615))) (node (node (lf 11208351879) (lf 4362575917) (lf 6510321741) (lf 3244331)) (node (lf 262166) (lf 581699) (lf 1859683) (lf 139647641436176)) (node (lf 6979633188) (lf 6241755205) (lf 1941613) (lf 126458199326806)) (node (lf 3557187603) (lf 46734747664404) (lf 8523849851) (lf 3557187603))) (node (node (lf 927837190414786694) (lf 1135012671898730668) (lf 53332690034775) (lf 3178821)) (node (lf 999903581619568782) (lf 125908377247941) (lf 130307497435301) (lf 12080472116)) (node (lf 1417261) (lf 7449731143) (lf 1957999) (lf 136354743648356)) (node (lf 103916265447573) (lf 47834326425623) (lf 68727664771132) (lf 103916265447573)))) (node (node (node (lf 1204357) (lf 16711622837) (lf 123159866687700) (lf 140203706269886)) (node (lf 5704425491) (lf 1564859) (lf 14967070935) (lf 3342687)) (node (lf 319523) (lf 1035941177349128326) (lf 1044962122311188646) (lf 14362894422)) (node (lf 4228243495) (lf 6510223377) (lf 130857723298000) (lf 4228243495))) (node (node (lf 13221601413) (lf 16845856923) (lf 9224371956933029675162) (lf 3326231)) (node (lf 5838659591) (lf 106115691421857) (lf 123710025212121) (lf 105562780467216)) (node (lf 125355869642884) (lf 1794253) (lf 16712016103) (lf 17047249022)) (node (lf 4362477585) (lf 14430150867) (lf 1859795) (lf 4362477585))) (node (node (lf 13356032135) (lf 68723570810925) (lf 8389369941) (lf 3178801)) (node (lf 4093911061) (lf 1630403) (lf 1053968771944571074) (lf 15301640227)) (node (lf 385059) (lf 14832771277) (lf 13429788191944845393964) (lf 138552827412566)) (node (lf 12148170899) (lf 119311307530389) (lf 8523833403) (lf 12148170899))) (node (node (lf 7674638247921714299016) (lf 69823350956091) (lf 69825498701903) (lf 3211591)) (node (lf 270353) (lf 954875284410613892) (lf 1062975421309026468) (lf 139650057355316)) (node (lf 4094009381) (lf 4058707078566841466894) (lf 13503584176538449985582) (lf 15772467302)) (node (lf 846777897163571348) (lf 47834259308566) (lf 139105067049149) (lf 846777897163571348)))) (node (node (node (lf 1597587) (lf 1531963) (lf 1794139) (lf 3195139)) (node (lf 696341) (lf 17114325167) (lf 17114587351) (lf 3309933)) (node (lf 3557138469) (lf 6979895364) (lf 66527500755045) (lf 15302418532)) (node (lf 12819243183) (lf 14027448465) (lf 130857454665904) (lf 12819243183))) (node (node (lf 1105927) (lf 4362575931) (lf 6510321755) (lf 3326245)) (node (lf 14429642899) (lf 7121298999747529801888) (lf 123709890961569) (lf 117657408552976)) (node (lf 6912532487) (lf 1925327) (lf 893035) (lf 126458065109076)) (node (lf 11879702673) (lf 14430134419) (lf 2039929) (lf 11879702673))) (node (node (lf 112711552868493) (lf 139101174472891) (lf 123709890928845) (lf 3277107)) (node (lf 6241296397) (lf 5704884293) (lf 59930162274341) (lf 105565196386356)) (node (lf 10994736881380318609442) (lf 13758931085) (lf 16980484301) (lf 15033262176)) (node (lf 33538661720085) (lf 121510330671253) (lf 17114816731) (lf 33538661720085))) (node (node (lf 1543675923) (lf 1432213955031851066) (lf 12913288357932669026382) (lf 3244363)) (node (lf 6509830161) (lf 6912860231) (lf 495453140528414790) (lf 117660629778496)) (node (lf 12685025453) (lf 14027448463) (lf 17114718415) (lf 16643981419)) (node (lf 12819308723) (lf 122610110881943) (lf 1139548160517701820) (lf 12819308723)))) (node (node (node (lf 4630683653) (lf 4228341787) (lf 6376087635) (lf 3293443)) (node (lf 5704687637) (lf 35738356260913) (lf 53332690051105) (lf 3244399)) (node (lf 6778298373) (lf 630851) (lf 8121032807) (lf 1925187)) (node (lf 16040583343) (lf 1008921229322190992) (lf 1007667) (lf 16040583343))) (node (node (lf 4765048839) (lf 8389107771) (lf 53332555767885) (lf 3309863)) (node (lf 14429642887) (lf 869299194036617376) (lf 1013431976714764448) (lf 9664552976)) (node (lf 15503515783) (lf 1679437) (lf 1941739) (lf 138552693194836)) (node (lf 12953460881) (lf 51132995624981) (lf 16711876792) (lf 12953460881))) (node (node (lf 11745239183) (lf 139101174472877) (lf 1008927827197329612) (lf 3277119)) (node (lf 14966595735) (lf 6778560517) (lf 486445941139210276) (lf 117659824472116)) (node (lf 1532079) (lf 5436465223) (lf 139104127590573) (lf 139653010145376)) (node (lf 32988905898004) (lf 990909030104334484) (lf 2072701) (lf 32988905898004))) (node (node (lf 14161191059) (lf 12953575611) (lf 15101321435) (lf 3178833)) (node (lf 6510092321) (lf 56630687948871) (lf 495452590436827174) (lf 12885778496)) (node (lf 15906218149) (lf 16040845519) (lf 131407143362735) (lf 17046683755)) (node (lf 12416508055) (lf 999917878962176150) (lf 69827176546398) (lf 12416508055))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8123c4c2f907d5 0x171c301478b8396 0x1e3e1d183ec8f1b 0x1e462f1859d0785) (w 0xa06140828b02c9 0x76a145c59d0c05 0x124c1fe4793813a 0x1e5e17c83f08f2b)) (q (w 0x19a3ccc4450951 0x16c4286479b8342 0x1e7e2d586088f3b 0xf6c2a8803305e1) (w 0xec42e985f107b2 0x122423f833c8f43 0x17c42d583da8f47 0x1e9e2e885f08f4b))) (q (q (w 0x76a3d4c3a30789 0x74406647ab812a 0x154437147ad83a6 0x41c38247af8dda) (w 0xa240b247b18eba 0x132427b427f84fe 0x1ed62e885f48f67 0x1ede3ad81070e05)) (q (w 0x1bec3dcc5510f4d 0x19d23ddc7050e0e 0x9743da47bd8d56 0x1f06146860c8f7f) (w 0x13723e1c2990411 0xa6410247c58b42 0xffa3e4c7070f8f 0x16742ff47cb890a)))) (q (q (q (w 0x17ca3e7c3eb0f9b 0x15442fc47d18ba2 0x1886310862c8fa7 0x19ea316c5ad0be5) (w 0x55c194864b0d1a 0x28c0e781ee8fab 0x1f6605180188faf 0xda61b4836d0f9d)) (q (w 0x19321b6c25d0be9 0x1372326c1570c4a 0x17540b247cf8b46 0x1f7613682aa8fb7) (w 0x592317c6250c5d 0x1c9c00c47df82ea 0x1f862ab85f88e4f 0x5923f1c46d0955))) (q (q (w 0x151c2fc42918522 0x1f9e2e686028fcb 0x10ba3f4c5b3040d 0x116c25d47eb8ba6) (w 0x1fbe2d283c68fdb 0x1602325c64b02ad 0xd4c19e47f186f6 0x90c0ed47f38846)) (q (w 0x1fde12885e68feb 0x2943ec47f98892 0x69407682ac8fb3 0xf743f983da8ff7) (w 0x1ff62e385e68fe7 0x16d23ffc1af0d69 0x9440ec48018bb6 0x20162cf85e69007))))) (q (q (q (q (w 0xfaa403c5a503b5 0x1ef434e480988da 0x1822405c56d0652 0x6542cb480d8ba2) (w 0x20463538618901f 0x592409c00b0c8e 0x19da40ac25904c2 0x2046194800b1022)) (q (w 0x177240bc5470bc9 0x74c2da82050456 0x206e11785dc9033 0x7c240ec2330bc9) (w 0xb6c1e1481f8396 0x208e08e84dc9043 0x21a311c6250c45 0x151c2f141cf839e))) (q (q (w 0xf0c2d084d88c4b 0xa3c0bd8164904b 0x72c3c581f103de 0x20a60e885b4904f) (w 0x592415c11d0289 0x27c1e2482d83a2 0xe142cb482f8886 0x20ce0d282ac9063)) (q (w 0x137241ac2450bcd 0x20e608e88378a4e 0x1b5c41dc0ff0951 0x20fe16d86fa907b) (w 0x20ea420c55309d1 0x156c19e48438882 0xb3c2cb859106e2 0x211e2ad858e908b)))) (q (q (q (w 0x21262cb81790b1d 0xfd630783f50b75 0x1592425c4090b75 0xc32426c58f1092) (w 0x213e167860f06f2 0xf8c42781fb0b79 0x213e2848505009e 0x5921fac1fb07e9)) (q (w 0x18240ca88518bb2 0xdc41bc85971092 0x16f41fa874b061a 0x141402782cf109e) (w 0x914156484f8a12 0x1bdc36f80ff10a7 0x165c0d28211041e 0x13c167830d06e2))) (q (q (w 0x165a42ac5050a12 0x206c2da485786e2 0xde407583eb0742 0xb3c1868335066e) (w 0xc341be85df05e6 0x11b40fd81ff03f2 0x2154283804f059e 0x215604a80c89037)) (q (w 0x1c1c07f820f0dde 0x164240dc2111036 0x3fc42981a5102e 0x141410786dd048a) (w 0x1b72429c5c70a12 0x214c37a82130ff2 0x206c42587410b8e 0x171c3fc481b8a0a)))))) (q (q (q (q (q (w 0x206e427881a8ff3 0x51a429c0ab018d 0x206c2de48598a4e 0xe14256481b8a0a) (w 0x21762e385e290b7 0xf12312c62509d5 0x1864005485f8b3a 0x18943b546198c36)) (q (w 0xf1230dc115023a 0x218e04e88618b4a 0x274431861b03b9 0x1104283850510be) (w 0x186e40d809d109e 0x163a42fc2db0791 0x171c3fb439f873e 0x186e40d861b0882))) (q (q (w 0xaf23fbc86103b9 0x812430c199032a 0x8442de4863850a 0x219e1c2858e90cb) (w 0xc5a043c42d010d 0x83c371442d8a4e 0x21ae16d842c90d3 0x56c2ee486990d2)) (q (w 0x16d4374812d065e 0xd40fc820f05de 0x178c2a384eb09d2 0x1bba2eec5df0b8e) (w 0x11041de85dd041e 0xb3c2dd840f07e6 0x21a41de85070936 0x1414427881b0c36)))) (q (q (q (w 0xb6c18b45dd85e6 0x14142ee85bc8c37 0x206e26b81468bbb 0xcf4434c3b51001) (w 0x14fc2aa855302ca 0x21be16d86e290db 0x178a438c64d0d49 0x20b410248738692)) (q (w 0x804436482d827a 0x14fc2aa813d105a 0xcbc19888188403 0x13ac01a801905de) (w 0x7b2100c20109d2 0xe3c35648198396 0x21d6136860090db 0x207a409c81302ad))) (q (q (w 0x167c0ed481f841e 0x20d4122809d10ef 0x191e3238156906b 0x32243cc59b09b1) (w 0x19dc194487b81da 0x21f612a81648cef 0xf0c43fc59d0bcd 0xfd61fa85bc9103)) (q (w 0x6540b285d51051 0xe14441c5971092 0x16ec1f980f3095a 0x110c1fa87870f02) (w 0xfd628385090a0a 0x772442c55109d5 0xc40f748878fde 0x222e0bd81ee9113))))) (q (q (q (q (w 0x12aa446c09d03b9 0x83c40c488f81fe 0x224e107878a9123 0xf1a44ac55f09d5) (w 0x5dc2fc489785aa 0x158c441834f108a 0x174c2ea833d02ca 0x7e42da85450ac7)) (q (w 0x142428285bd059e 0x226609e83050a0e 0x141444c83f30b75 0x226e04b83c89133) (w 0x184e30a86130015 0x1bb430ac09d0191 0x21ac3b4489d841e 0x17041fc83f30402))) (q (q (w 0xbcc16780ff113a 0xef42838505009e 0x8061fa85fb060a 0x804382850510c9) (w 0x1ea2100c5dd1132 0x226604b83f58886 0x12a244ec4430951 0xa1c305489f81e6)) (q (w 0x228e14c86109143 0x2296055826d1125 0xf12428c54510a1 0x124430848a7812e) (w 0x119425448a98bae 0x22b62e8860a9157 0x1414457c40f0b75 0x80624d83bd0402)))) (q (q (q (w 0x1bda458c3a307dd 0xb3c18648b38422 0x8940c18262916b 0x16d41e585f50be2) (w 0x15b41378870916f 0x21c62ff86030326 0x220c2d588b701d5 0x7ec0fc81ff1107)) (q (w 0xcdc1be837106f2 0x126c167840f061a 0x16ec283804f07c6 0x142428285bd041e) (w 0xdc41bc8882916f 0x158c2da488386fa 0x1cec207830507e6 0x1424282849b059e))) (q (q (w 0x220a1f9c1f90a0e 0xfcc20488b50e96 0x83c0ff81fb03f2 0x1424027813d116e) (w 0x16f42dd82010a0e 0x47442c41f98a0a 0x16f410881f887e7 0x229414541f98a0a)) (q (w 0x158e236880907e2 0x31a42cc2ed09d9 0xffc055888381e6 0xc1420483af0fe6) (w 0x584167804f0fb2 0x142428288568fe7 0x65402782cf061a 0xab437b47f38fe6))))))) (q (q (q (q (q (q (w 0x158c156870690af 0x15942c981a510ae 0x16d41d980190256 0x89c11080f30c22) (w 0xdc41bc816504aa 0x8cc186832b066e 0x17040f7817b0812 0x1fcc10781cb103e)) (q (w 0x13c17982cf0fb2 0x7e428385090a0a 0x159623684a88ac7 0x8042b185dd0e7d) (w 0x264064420183f2 0x1f6612288168ac7 0x12aa3f9c80503b5 0x3cc42a4817871e))) (q (q (w 0x229622484a890af 0x22de1d981d30b69 0x84438280ff10a9 0x14142ee85bd0dda) (w 0x179a0fcc20103f2 0xebc1ff42018882 0x8bc11685b48bbb 0x8be0d782ac845b)) (q (w 0x11e419487bd0d0d 0x19e0cd80668f7b 0x9aa43ec25b10f9 0x1302132c26502b6) (w 0x16f2135c43101da 0x2740ef48b9841e 0x4540ef48bb823a 0x91444b84ed117b)))) (q (q (q (w 0x1c1c2c785510f0e 0x21ac3b58741013a 0xc343a083a306e2 0x16ec205840d0ea2) (w 0x22e437785bd0422 0xb3c179884f0ebe 0x14242838505009e 0xb541f0430d83f2)) (q (w 0x213e1d783dc8a0f 0x92c435c0f10559 0x22fe22785e6912f 0x168c26d48c184a2) (w 0x1ea2462c1dd1187 0x232604f88c7889e 0x232e2cb83510b21 0x23361f785a109ed))) (q (q (w 0xafc15d81b310f9 0x234604b88c6919f 0x16fa469c5310b79 0x5d40f648d58816) (w 0x235e0bc85f30b5a 0x1ca46cc1b5057d 0x113c1e248db80be 0x237e20685be91bb)) (q (w 0x143a470c52f0b79 0x239629688e3899a 0x22260e588891121 0xff2473c407109d) (w 0x1002474c3b508f6 0x1832475c0b7076e 0x21f2476c2870906 0x1832477c25d0efa))))) (q (q (q (q (w 0xb5427748f18916 0x23d60dd82c091e7 0x1f2245fc5c7117d 0x4bc0f647c98156) (w 0x81a47bc15b039a 0x1c9a47cc04d009e 0x7bc40c807d0062 0x15ac3ea48fb8396)) (q (w 0x168427d48fd8ad2 0x240629785c291ff 0x502481c4cd0a19 0x1fa4482c2050332) (w 0x4cc27c49078b66 0x242e0da887c9213 0x1e8a47ac25b11e9 0x9fa3d1c6db0dd2))) (q (q (w 0x243615d82c10376 0x243e1d1886f078d 0x130a488c3930985 0x12042614913890a) (w 0x2ac10349158726 0x14b42e049178266 0x24660ca82be8b83 0x246e12d887d04fe)) (q (w 0xaec16081b904fd 0x247e02f81a2923b 0x21f448d827f0366 0x80a48dc91d04b6) (w 0xa1c1014921827a 0x249620385dc9247 0x17ca493c2d509b9 0x17cc3be49298aa2)))) (q (q (q (w 0x24b617c83ee9257 0x7d40e681970fbd 0x182a3efc2c103de 0x24c6289892f8b52) (w 0xc6a499c28111b1 0x15c4304493585aa 0x24e61a884c4926f 0x100a311c6230015)) (q (w 0x14ac287493b8906 0x2464101493d899a 0xa0c43e49198506 0xa4249fc2c1057e) (w 0x57c1334291852e 0x250609581f084cf 0x182c4a1c19d0405 0x81a4a2c5d1052e))) (q (q (w 0x6660e5878b0332 0x7c24a3c4c909f1 0x120c1ff488b9116 0x252e11385b49293) (w 0x13ea4a6c2910f15 0x254617c894f8992 0x1e2a413c199104d 0xbe418b4953850e)) (q (w 0x72c4a2881492ab 0x2566428860a92af 0x256e083827f057d 0x2a2458c2f91161) (w 0x80a4aec013001a 0x11641ed495f8096 0x59414188d892c3 0x59246cc25f04ae)))))) (q (q (q (q (q (w 0x9a24b1c25f04ae 0x142a134c15902be 0xa141044965899a 0x25a62e3860092cf) (w 0x183c306857910a1 0x25b6125877292d7 0x242e49f890b1219 0x17c449fc5a909dd)) (q (w 0x594149860c92df 0x14fc2f9497190a2 0xaec0f787df0b5a 0xb6c3b447df84ba) (w 0x1e6e1c0879a92e7 0x1602033c04700cd 0xb3c18745818a82 0x133e16984ce861f))) (q (q (w 0xbba1ddc2d10775 0xb3417842ef859a 0xc46167831085e3 0x254a3f8c5410fe1) (w 0x14dc2a74953841a 0x153629b854c8a9f 0x72209cc10f0271 0xb241d641c98222)) (q (w 0xb9616282e4875b 0x15ba181c2c70605 0x14e42b6456f8a72 0x132e29d84ca8adb) (w 0x2222092c10d0249 0x14644a84889841e 0x235e13088d692a3 0x2472422c15d1089)))) (q (q (q (w 0xce43d049758206 0xda623983688f43 0x246a47ec53911f9 0x187c005491b8206) (w 0x185e30b800a8c3f 0x55a005c61d0015 0x19140ab461d8c86 0x55e32481568c87)) (q (w 0x722322c6550391 0x19640e446498cae 0x195633983288393 0xca232bc6750651) (w 0x19ec19446598cf2 0xca633e83288ce7 0x132a1d6c6850759 0x1aa432d44cb8d22))) (q (q (w 0x18a635486288cb7 0x1a6a31cc6a90c71 0x1aa430e46758d52 0x195635486548c3b) (w 0x1a521d6c6a90759 0x1aac30b46798d56 0x190e35586428c2f 0x18ca32bc6ab0cad)) (q (w 0x1a9c31e46338d4e 0x19a635386688c7b 0x1912338c6a70ce1 0x1a8400546458d4e) (w 0x55e35081568017 0x19aa32cc6a10cb1 0x1a34341466b8d1a 0x19f6346868a8cf7))))) (q (q (q (q (w 0x19ca30fc68d0c3d 0x199433146738d1a 0x18de33286368cc7 0x194a320c6650c81) (w 0x1c8c00c46538cca 0xcce19980188ccb 0x62168c2d10031 0x1c8400c42cd859a)) (q (w 0xb0e16180188d07 0x62167c2cf0031 0xcb400c42d385a6 0xce619c8018865b) (w 0x62342c7170031 0x1bcc00c468b8e16 0x1a4639580188d1b 0x6234ac72f0031))) (q (q (w 0x1c6c00c469b8e1e 0x1a9e38980188d43 0x62354c6db0031 0x5c19e40198d66) (w 0x46008833c802f 0x132a00ac0150679 0x20b4104433d8226 0x1aae19787a08997)) (q (w 0x137a359c11d1189 0x1f3c0ec46db823a 0x71440946f3823a 0x76c08d870b838e) (w 0x5c393470f83be 0x1c4e3bc8011002a 0x1c5e23e84870029 0x1b9238dc1830be9)))) (q (q (q (w 0xbec30c472185f2 0x1c8e1f683f10756 0x1cd2395c5230ed5 0xe4c25d472f8a46) (w 0x20b629186e28f43 0x258c0d98283057d 0xb541ef48c5923a 0x25e601881ec92ef)) (q (w 0x59447bc8f7039a 0xb0415d88d7032e 0xe9440842c18fbe 0x25c06447df874e) (w 0x1fbe3f781da9023 0x17e42fa81790fb5 0x1f6e20485be82f3 0x204e09a81371025))) (q (q (w 0xb024bdc5d10c19 0x5fc09742c184ba 0x16b40f681ef0062 0x5124bec5f90bea) (w 0x80c4bfc1150266 0x7ba4c0c1cb1032 0x5920e6c1cd11ee 0x1f9a0d9c1b90366)) (q (w 0x24c06441b988d2 0x43c08681448fcf 0x260e005862a91ef 0x261e01d89858162) (w 0x2606142820d1301 0x72c10680bd10c5 0x262e21983c29313 0x10cc4c6c4690951)))))))) (q (q (q (q (q (q (q (w 0x51448b80c2931f 0x264e24b897a9323 0x54613b815104f1 0x206213bc4d50b4d) (w 0x10c42544279841a 0xdfc2468712932b 0x7ca4cbc8ad12f6 0x26660e58089022a)) (q (w 0x25ea4cdc5d50be9 0x267e24b899d851a 0x16a4c6c4371319 0x24c4c349a186ae) (w 0x32406381490116 0x4540448990930f 0x72c106881903de 0x265c1ac85f49323))) (q (q (w 0x1c4a4cbc5d10fa2 0x187a4d1c495091e 0x5c34649a58116 0xc6a4d3c011002a) (w 0x5434a49a985b6 0xf124d5c7810022 0xa3415e49ad8862 0x26c61068204935f)) (q (w 0x1b3a4d9c9890df5 0x44e086811309b6 0x137410681151031 0x26d616282cb0e2a) (w 0x12b24dbc0bf0d29 0x17943bd49b98882 0x178a4ddc5370a7a 0x17243de49bd8a7a)))) (q (q (q (w 0x172c2f349bf8bce 0x1c9a4e1c23f1383 0x18024e2c0b50176 0xf0a4e3c18b031a) (w 0x18124e4c2c9058a 0x3224e5c18b031a 0x72c0f949cd8112 0x31c01d8146939f)) (q (w 0x274e14c897a93a3 0x6c42a786790ca1 0x10024eac16d068a 0x1a4c2a749d7817a) (w 0x5b41a289d98caa 0xe9441049db8a6e 0x12a41b089c913b6 0xb6c41249dd895a))) (q (q (w 0x277607989dd13bf 0xc624ecc53713b1 0x5b44ec49e185e6 0x279608a814693c7) (w 0x279e0d8861d0c9d 0x19fa4f4c01f09bd 0x5b42a749eb8caa 0x72c10681ee93db)) (q (w 0x4f414a891e93df 0x7c064491f8aea 0xb1c162842c93e3 0x14ec317832893e7) (w 0x18be4e884db0162 0x59432781870361 0x27d637f87010caa 0x1db44fbc13d1029))))) (q (q (q (q (w 0x82c4a387d50a6a 0xaa413685fd04de 0x9640e589f5034e 0x50c4e7823304c2) (w 0x44c317811502d2 0x276c04480770156 0xe2c4f980c9018e 0x136a2fec46906c2)) (q (w 0x15c426749f58a76 0x174440681cb0b6a 0x135c21649f9875e 0x18a405889d1007a) (w 0x1dc0b6854f0d26 0x1dfa4fdc0c70192 0x27f623287bd13a6 0x1bd438089f90e0d))) (q (q (w 0x2c416f898293f3 0x1dc4f989d109be 0x191a4c1c0c70192 0x1dd24ffc21d0c8a) (w 0x20524fbc78113ee 0x10b2500c541033a 0x27fc4c2803d04ee 0x47c4e782330552)) (q (w 0x107c2108983022a 0x69c0d589fd064e 0x1dc4fd811313f2 0x27cc06480c70112) (w 0xd8423281d50716 0x27744c4838f0bfa 0x9de07984ad0952 0x173c2fec56d0c01)))) (q (q (q (w 0x50c27d869d04de 0x260c26a86570faa 0x1014179842d0716 0xebc369877b017a) (w 0x6ac0d3872913b6 0x119423489890e0a 0x25aa4fcc73f06c2 0x83414382b904b6)) (q (w 0x1a42501c1a513fb 0x169a502c0bf016e 0x273c11982a913fe 0x10844c1811509aa) (w 0xbcc21687bd083e 0x22403b80ab080a 0xe2c06480c713f6 0x1b4c3bd836103aa))) (q (q (w 0x6ac0d383af0e52 0x11943c38a030e0a 0x12a413b873f13f2 0x9de4ee80f3095a) (w 0x15240d886530651 0x178c4e3816b0a6e 0x171c3fe846908de 0x279c10d85a69307)) (q (w 0xb24365871d0596 0x1ff44c189c702d6 0x47c0a3421b8b8e 0x260e29b89bc8e3b) (w 0x31c00180070161 0x271c10d82390faa 0x196431587fd02d6 0x11a425683611306)))))) (q (q (q (q (q (w 0x1e2e385e30a92 0xb2c32386450b4d 0x8e416486cb0012 0x271c4c1821b000e) (w 0x1e3fe816b0b8e 0x2c4001823f0fa9 0xe03b86590c56 0x31c00189b50de1)) (q (w 0x75400381af0192 0x11a425683611306 0x1ff40b58233138e 0xe2e385e30a92) (w 0x1e2b684c90b4d 0x86e087810d028d 0x152c315c16b0bd5 0x152417088248c8b))) (q (q (w 0x26d611c89c08d97 0x19144c189c313cd 0x261401e842c937b 0x51c03b811f09ae) (w 0x17242f180c9018e 0x27061b089830f7a 0x21f44d7c103135d 0x1c7c37886b10e5a)) (q (w 0x178a358c4ad1382 0x21e62a4834110f2 0x26f40c381890d61 0x3cc2568879034a) (w 0x92c2f346b18436 0x27cc3ea85c9137b 0x12b443c83611306 0x69c10d89c1936a)))) (q (q (q (w 0x1ac607986450d62 0x1924269c4d30b4d 0x178c049861913a2 0x11e419285c9083e) (w 0x192c0ab86470cfa 0x1dc4c181d51386 0x6a406480c70436 0x12b41b080030d62)) (q (w 0x6a613b864501e6 0x227a13bc4970e0d 0xf427d41a98352 0x11e604d80c8864b) (w 0x7d2322c4c909b5 0x13da0fac20d11de 0x27ba358c36506d6 0xc409749dd84ba))) (q (q (w 0xc9601d832493f3 0x174414c84970c19 0x1e1a4fdc7050e0e 0x27540894a03892e) (w 0x132426c414f829e 0x282609c8146940f 0x7ca4f4c11f13d1 0x7d43828701102a)) (q (w 0xe1c33b41f58396 0x83412e88189417 0x283e3bd86ff141b 0x7d6064808903e9) (w 0x15e4508c2971159 0x194422386569427 0x283c0fa81870362 0x137a0fac11502d2))))) (q (q (q (q (w 0x1862328c3470696 0x180250ac6770116 0x6c42b6814d04e6 0x197c32986a3138e) (w 0x196419486730b36 0x278c32284db0a76 0x106424f81f50ca2 0x35c03541f588de)) (q (w 0x1dc08f89850072 0x19444f1862e8073 0x32410d80770072 0x106423781f5018e) (w 0xeb201cc49f093a 0x1ae1df841b00f2 0x1a03cc0bd0415 0x180c2ff89ff06c6))) (q (q (w 0x173c03b867500d6 0x279c06380c90c9e 0x4540b48a0f0362 0x2822003c9cb03aa) (w 0xd8c2b686a50c82 0x191426d859b0bfe 0x27540a7800713a2 0x12ac1c784ab1396)) (q (w 0x1e0d4803901e6 0x7cc01cc5ad0be9 0x1a4c31480b080d7 0x136412e87e481af) (w 0xb1416587290de2 0x1e0d48431000e 0xc620a7c34b13c5 0x32403b8985007a)))) (q (q (q (w 0x127407f811f018e 0x9bc34e85fc8363 0x166c29d87d50cae 0x6c432884db0c8a) (w 0x1064237814f0226 0x1c0d581a70352 0x27b432686988363 0x14e42ff41f58a6e)) (q (w 0xe1c3ea43ad8a7a 0x8cc154826f086e 0x4340648089139e 0xd0c0d581a7022a) (w 0xefe1d680ff0956 0x7d40a7826f0371 0x19142cd8870829f 0x53e1d6814f09b6))) (q (q (w 0x9bc2cd81f509b5 0x53c1b186050bfe 0x12ac1df821b0686 0x69c07f81a90362) (w 0x180a0a7c0070356 0x31a0d8c26f0b9e 0xc7c26c89ed01ae 0x1400482c50596)) (q (w 0x1600380ff029e 0x183a003c98913f5 0x1dcc50180d78ae2 0x14003414f8f0e) (w 0xc7e2648324800f 0x53e3c38299029d 0x22b21dfc3af07bd 0x9b410589f71402))))))) (q (q (q (q (q (q (w 0x72c03582330552 0x2ac4c2831f029e 0x22408f81150862 0x3fc06380c900ee) (w 0x1ae00380050352 0x18ec4f686450271 0x1dc31186170d32 0xaa20a7c1470192)) (q (w 0x27440a745fd8466 0x3fc0d380c70ca2 0x1a4c31c8138829f 0x137c26e89ed0992) (w 0x19440a789f1028e 0x3fc0d4806b13a2 0x17c2003c007034e 0x44c035c5d10a8e))) (q (q (w 0x1362089c6d30daa 0xb2c394872d00d6 0x140898007058a 0x17fa002c1a90862) (w 0x1e23784ab06c6 0x1792035c53713e9 0xaa2089c54b02d6 0x1784269414f84de)) (q (w 0x137e0e589b089a7 0xc6a2f0c0350599 0x11240024629871e 0x4f410540058352) (w 0x1dc04989848353 0x18be38a86cf0192 0xc6431883870ca9 0x401e89d1024a)))) (q (q (q (w 0x10dc22380c70c5e 0x1c543b181d50356 0x17e42ac812e8003 0x97450689dd0062) (w 0x1da421880010df6 0x6002844901e6 0xe2c18b89f105c9 0x1cd41d7840505e6)) (q (w 0x4944e886228c5f 0x31c06489f100ee 0xbcc33683170c6e 0x75442984050c5e) (w 0x1cd41d787150d9e 0x18c600e81468c5f 0x18be0d580ff0c5d 0x119431780ff1021))) (q (q (w 0x26cc07f84a9095a 0x5c00a86848c5f 0x431746398022 0x5b43154001800a) (w 0x18ae2b88610800b 0x522317c11f0295 0x2943484641831e 0x3244cc814a8c9f)) (q (w 0x194e13686028ca3 0x261a33ac4650805 0x269a367c8f713e6 0x436746d38e02) (w 0x23de12582ac8dab 0x20924c3c25d1321 0x19d2412c341068a 0x280c3e0467585e6))))) (q (q (q (q (w 0x1a7c2b649918f0e 0x1b5607986d49333 0x13624d3c63d0271 0x18024d8c5370a76) (w 0xd4c23049b38b9e 0x15dc40649d187ba 0x9842ac87d093ab 0x27c6099820a93c7)) (q (w 0x8cc32849f38156 0x1bec07f8651855a 0x1e424fac6d50002 0x254a4fbc341068a) (w 0x2602500c0c70156 0x260622487fd0466 0x282633986970a99 0x260650089810ed5))) (q (q (w 0x1da2500c6a50ad9 0x27d40798981130e 0x1662000c0010daa 0xe8445346d58a8e) (w 0x629480009303 0x19bc099871d0c2d 0x13cc2b883030a26 0x17242f3466f85e6)) (q (w 0xab44f684370e3b 0x188c11986990652 0x137408a811f139e 0x19bc3a384c909b2) (w 0xc6c01e835f0716 0xf6c16a85af062e 0x1d2438686cd07c2 0x1dc04485250dee)))) (q (q (q (w 0xc5c01e89848cdf 0x32403b847905b6 0xca24c3c525018e 0x27b603b8623131a) (w 0x1274001846913b5 0x6ac2cd84c910e2 0x47c31789e909ba 0xf41af838b13da)) (q (w 0xb543a883170636 0x261c39883e10cde 0x104c06380c90112 0x1d2438686cd0936) (w 0x43a285250dee 0x19be2bc88148007 0x12a40d381ab1381 0x53a47bc8f70a4a))) (q (q (w 0x6ac325414f8472 0x9c43ea4987834e 0x270615682ab0492 0x14324edc2710555) (w 0x23da4f4c575027a 0x25ea47bc6f70d9a 0x1d3c4f1874b0522 0x10c4254846511ee)) (q (w 0x23de00087450006 0x9bc4d9831f0ad9 0x1dc04986190d46 0x32433b86730faa) (w 0x69c292838b018e 0x1d2438686cd0356 0x12a423484ad06c2 0x149436786f70862)))))) (q (q (q (q (q (w 0x1d1400188f70ea2 0x11243a740038002 0x25aa366c4310f7e 0x1b3e14389fd0376) (w 0x1b3636684a908ca 0x5c00880150d35 0x27344f748f78e96 0x1d4422487fd0466)) (q (w 0x1b3600080030d9a 0x27b610682830571 0x8344fac2850571 0x27f446b89f893fb) (w 0x97410689dd141a 0x400186cd0e9e 0x15242f5400181e6 0xd8412589bf0496))) (q (q (w 0x1d9c3928777095a 0x197c13d40038002 0xe00184a884f7 0x1f54366c38b0959) (w 0x1ddc36881a70356 0x11a423789b50e4a 0x12b41c589c0937f 0x1b442378469137e)) (q (w 0x12a44da87250eee 0x438184490006 0x26fe2d486108007 0x17444f182910c19) (w 0xebc4f084049383 0x27e44d4873c93f3 0x10124fcc7670a4e 0x12744fc4a0f875e)))) (q (q (q (w 0x8dc15449f988ca 0x28663ea8a1784de 0x1ddc36884ad0716 0x19440d581a70e4a) (w 0x11bc23480bd13f2 0x1de423289c10f0a 0x149c00187830e06 0x27e6000874d0ece)) (q (w 0xa44456866f132d 0x19be3c1877913c6 0x28624cbc133028d 0x12ac1a18387086e) (w 0x6ac39287770da2 0x1c0c3378785034e 0x1c0c3b385270ca2 0x19be1d283c28ca3))) (q (q (w 0x1d344fc86510951 0x25aa001c0010006 0xa3430746518502 0x6d4140895893f3) (w 0xb7c18b49598376 0x286e26484dc9433 0x400189890e99 0x6fc08182bc8003)) (q (w 0x607980008007 0x17ca50ec33508c1 0xd842544a1f8baa 0x2f44e688269443) (w 0x2242fe81ee9447 0x15642f945fd8192 0x289e0b28815144b 0x9b40e5820f0bf9))))) (q (q (q (q (w 0xc5a2fec0bd1126 0x149c4d44a2985aa 0x17f62fe80009353 0x17f4380820f1445) (w 0x542f045fd8002 0x28ae00882f09447 0x28b61ed83dd06a6 0x15c430485a90a19)) (q (w 0x16a42854a2f8a5e 0x28bc2b881f90c12 0x11244de4a2f8a5e 0x11bc23486729463) (w 0x11bc23486769467 0x28de1c384aa946b 0x1b324c5c3a51315 0x5c4d5443f887e))) (q (q (w 0x125c3a046cd8f02 0xebc20483da9357 0x28ee2e38a309473 0x1f1a51ec4410951) (w 0xdec3084a3f817a 0x233c0cf887c9483 0x233e08189751236 0x5922fec9890bf9)) (q (w 0x1e0248dc1bb036a 0x25d62a085450c12 0x1012521c5ad03e1 0x17f2522c0ab05e6) (w 0x92c15445fd81e6 0x292605182ce948f 0x133a525c4650955 0xfec48344cf8a86)))) (q (q (q (w 0x25e64bc81ee87f7 0x17fa526c3b705a1 0x72c51f4a4f8b8e 0x21362bb884c94a3) (w 0x12b41c3838b0f79 0x11242f385c90952 0x1c343a780ff0496 0x1e9a529c5fb0e92)) (q (w 0x252ac55708ba 0xa6c3054a579172 0x294c37b4a598af2 0x160c3054a538bfa) (w 0x289c40a82930fa2 0x1d2c52985d114b2 0x2482529c5fd14ae 0x214c4134a57852a))) (q (q (w 0x1d4451d86f694b7 0x296a51dc5fd14a6 0x66440a4a53841e 0xf4c34d897d0172) (w 0x103c52980a3014a 0x83c51d874f0b7e 0x3fc3a580010936 0x7ca51dc5fd0dee)) (q (w 0x233c35b43d787ae 0x11243a584ad071e 0x17f451d80f30426 0xf4c2074a538002) (w 0x25f410989dd0b7e 0x126c529874f04ba 0x451d82130bfa 0x17f612482ac8003))))))))) (q (q (q (q (q (q (q (q (w 0x136251dc09711b9 0xbc2529c2d90a92 0x19ac34b4a5b86aa 0x1524170879094bb) (w 0x288651084ac8f23 0x297e1b1835f09ed 0x1c2530c69d0add 0xff2531c0730046)) (q (w 0x159c27c4a65891a 0x179c2e2859b0c22 0x142c186850c94cf 0x9142f2430d8bf6) (w 0x29ae1bd830e94d3 0x4416745038a06 0xf7422b845100fa 0x205a536c04d07b2))) (q (q (w 0x8c02d481781fa 0x2272011c07100e6 0x15442f84a6f81f2 0x2432539c5d314e3) (w 0x15c44ac48d991b2 0x29de2a384d894eb 0x258c15c85870fa1 0x17e253cc8ad0af2)) (q (w 0xde41874a7b8ab2 0xedc2008a7d87fe 0x2a0617b84f694ff 0x2a0e47a82810575) (w 0x2a1601a84e5025d 0x4cc47fc8ff0f11 0x1e5c13680ab0412 0x155409384ea950f)))) (q (q (q (w 0x142c0fc850c9513 0x2a3626684ea9517 0x2a3e29684cd09d1 0x10024a1c19f1285) (w 0x4cc4a84a91875e 0x2a5609f88e49527 0x224e0e5895f1125 0x226a4afc3850b29)) (q (w 0x12c0a04a9785b6 0x2a6e09982089533 0x2a7629684cd1515 0x1c8c05680af0c45) (w 0xdba54fc6770652 0xbe418c436986d2 0x18344a1885086df 0x502550c2910c1e))) (q (q (w 0x11642fc4aa3832a 0x231608488c4954b 0x12a2553c0bf1521 0x2aae21a8aa988ce) (w 0x1612480050559 0x107e20c841f0789 0xb14164809d078d 0xb2404b83c6955b)) (q (w 0x13342da4aaf858a 0x2ace2e385a69563 0x2ad61ec803307b5 0x30a55bc0f31021) (w 0x92c45f4ab981e6 0x272622089c89577 0x1ff255ec0950185 0x15e43074abf8496))))) (q (q (q (q (w 0x2b0e1ce84c09583 0x2b1616482c71011 0x2b1e2bb84870c1d 0xc5a3fac09f0fe9) (w 0xb141638ac98a52 0x2b360bf812c9597 0x183a567c2ed07bd 0x12643074ad18916)) (q (w 0x97c2f94ad38aee 0x100256ac55f0ba2 0xffa56bc3ff06f2 0x84c0f74ad98812) (w 0x2b76206896095b7 0xf7256fc2510f55 0xf6a570c3db06a6 0x6bc15549d193a2))) (q (q (w 0x2b9629785ba95c7 0xf82573c52d0b75 0x14c42dd4ae988ae 0xff402683fe95d7) (w 0x2bbe183840295db 0x2bc61d7840915d9 0x1002579c40b0b75 0xe642624af58096)) (q (w 0xc362b8830c95ef 0x101257cc1e509d5 0x16ac5764307860e 0x24e649c85f895f7) (w 0x92c57ec0f10551 0x2c0624584c095ff 0x287a581c0f50559 0x65c2ca4b058aa2)))) (q (q (q (w 0x1fae23d87ea960f 0x2c2616282c7062d 0x2c2e1b983750c1d 0x2aca586caed059d) (w 0x17c2559c2cb0592 0xd441ec8b0f8b56 0xed45764b11869a 0x2c5622088349627)) (q (w 0xff258bc0f90551 0x2c2c2ca4b19861e 0x2c6e1da83fe9617 0x82a58ec3850981) (w 0x6442b74b1f8386 0x2c8e22c83d89643 0x22b2592c34d0b25 0x121c4ea4b278ace))) (q (q (w 0x2ca628e84f693ab 0x82a595c55509d5 0x2ac4b34b2d8532 0xcac1c9884c965f) (w 0x4400b868a909b 0x2932598c73b002a 0x293620183ff0616 0x2cce1a584190651)) (q (w 0x4b259ac40d0b75 0x13a40bd8b37806a 0x17c42d484eb1673 0x220259dc5510fa6) (w 0xed43f54b3d8882 0xa4445647eb88a6 0x60c1108164967f 0x76a5a0c5f50be2)))))) (q (q (q (q (q (w 0xed4532470b8e16 0x20de16d883694cb 0x51a5a1c46d0f1d 0x16f4086810f0a2a) (w 0x83c469410f841e 0x2d1e07880c2968b 0x80a5a4c26d0551 0x10c43fe4b4b850a)) (q (w 0x2d3e07c88a4969b 0x136a481c13d1205 0x2f42024b518a8e 0x43c29486d096a7) (w 0x1b463e683ec821f 0x86a3e6c24b0bc9 0x155c3e8410f821e 0x2d5609388948437))) (q (q (w 0xc525abc5711159 0x11943074b598692 0x2d761aa82ee96b7 0x2d7e2e3846d0bfd) (w 0x22aa5b0c0ef0191 0x24cc43e48ab81da 0x22d2499ca8311ea 0x14a40a34a8386f6)) (q (w 0x43404a81dc96c7 0x436088810f0d92 0x2a3a087c2330fc9 0x16ac1ef411187a2) (w 0x141e04485068d93 0x13125b2c57912c5 0x11b441d4b6786e6 0xd7c2ce88089077)))) (q (q (q (w 0x3fc1564b69800e 0xc36297830c96d7 0x16442cc83750b01 0x2dbe1ce891296db) (w 0x16625b8c03505dd 0x24e25b9c5570732 0x101c4b0493988b6 0xb2c19e4b75875e)) (q (w 0xcf610788928597 0x253a449c3af15b1 0x145c4a3494f8a2e 0xc7e28b831e928f) (w 0x2c424d7c1bf135d 0x14dc5994ad9869e 0x1aae22a86aa9623 0x1e42599c5170c89))) (q (q (w 0x4c53f47918896 0x213619b884c94ff 0x2b8a485c20d1215 0x146c50d4ae381f6) (w 0x28761958a1c96ef 0x1b2a5bcc0f31139 0xd0c41246cb8896 0x2cee2988b3a904b)) (q (w 0x27da43cc34310f1 0x14943b049f78896 0x13244114b7b8a3e 0x43404989a49047) (w 0x288e00b8a22934b 0x7725bec5171045 0xe8c4104b7f8246 0x2e0e09b81469703))))) (q (q (q (q (w 0x15645c2c1bd0b31 0x2e260db86ae970f 0x1bec37a8431152d 0x15a427b4b8b8a62) (w 0x17c417b85d10e0e 0x136408c854713b2 0x13242ef86f109ba 0x2e2c54b843b089a)) (q (w 0x1bf428a86f5107e 0x113629886fb0a5e 0x16fa1aac3550bf1 0x2e362068b8b841e) (w 0x16fc40a83d312f9 0x2ac10788270332 0x2e3437c80f3018e 0x1136298844d0e02))) (q (q (w 0x22e2418c5671061 0xd4c5b8444d889a 0xfba5c7c4eb171b 0x2e4617c83ab015a) (w 0xbc25c9c411097d 0x2e56570803509ca 0x13245cbc2f909ed 0x18e63b286389733)) (q (w 0x17e25cdc5d10b69 0x18e25cec55904c2 0x25aa5cfc45308b6 0x20342bc81831682) (w 0x17c42ab863908fa 0x1d944ea8b9f0f6a 0x16841e24b9f8ba2 0x2e8e05683ec9743)))) (q (q (q (w 0x1a1e32b868708ed 0x492524c0a51491 0x3dc2564ba582d2 0x153a07bc449071e) (w 0x168426e84d902e2 0x4400b8018974f 0x12fa5d4c6c1002a 0x120c2024b6796ce)) (q (w 0x2eb62038b229757 0x100a5d7c09d0d65 0x17fa020c041008a 0x1e4a022c5cd08e2) (w 0x16bc1ef4793838a 0x12ac1a184a89763 0x21c608688709767 0x1c3a47ec10d11f9))) (q (q (w 0x434409470f821a 0x184e08686129027 0x185a005c10d0015 0x4343ef4617821a) (w 0x188e08686228fbf 0x187a30cc10d0c31 0x434325461f821a 0x1936086864c8c97)) (q (w 0x1872323c10d0c8d 0x434321461d821a 0x55e08681568c87 0x2612391c10d0e45) (w 0x4343ea4985821a 0x27fe08689fe8fab 0x279a4c3c10d130d 0x43450a49e7821a))))))) (q (q (q (q (q (q (w 0x7d608681f4942b 0x1c2a54fc10d153d 0x187c325410d821a 0x15b430c869e8e17) (w 0x1e24404836705f6 0x202608e87448d3f 0x2ed60bf81750b25 0x5c00880150d4d)) (q (w 0x188c1944bb78eb2 0xedc05b83fe9773 0xd561a983549777 0x22b25dec11d03b9) (w 0x16b42f84b6596ca 0x21421580cc977f 0x293418784029783 0x5640af82629787))) (q (q (w 0x9ee0ab827a978b 0x2f1e23584670ced 0x2f26227809f0fe5 0x2ee25e5c2910c21) (w 0x2941ef4bcd85ae 0x7742d18838979f 0x2f4608e87f69073 0x2f4e29f85450be5)) (q (w 0xcc42748b7109d5 0x14325eac5430a7e 0x4740a54bd78a56 0x1434027850a97b3) (w 0xe7a5edc5430a82 0xcdc1988541037e 0x10345ea439f8a7e 0x2cdc10985c3073e)))) (q (q (q (w 0x57429884e909d6 0x23ca1cfc5430a7e 0x14fc0a5831b022a 0x2f561c788f38a86) (w 0xc5c17c80bd11ed 0x4cc27782d50412 0xcc40a58149022a 0x150c29f833b066e)) (q (w 0x1de428f8285034a 0x2743744bdd873e 0x4dc3ef89ef078e 0x23cc1c4838d0292) (w 0xb54177801b0066 0xcdc5d4871f0a6a 0xe3639d83310676 0x23ce27781150295))) (q (q (w 0xe362a1853f071a 0x150c29f81a511e5 0x2a9c475866491e7 0xbcc17c88f7080e) (w 0xcec19b8331062e 0xb545ea82ed0eb2 0x2f74158838d11e6 0xcdc0df8ba9034a)) (q (w 0x1de428f83310676 0x274062438d873e 0x19960998202873f 0x23ae57883af1631) (w 0x22821c6c38d0ec9 0x1992450c5450a82 0x52408e86e90396 0x69428d86658296))))) (q (q (q (q (w 0x1ba2479c38d050a 0x52c58cc11d041a 0x23cc1c6851b034a 0x80c54c8204871b) (w 0x137c54c820291e7 0xebc2da4a998396 0x170a5d4c5430a8a 0x42426245c38422)) (q (w 0x2f7604a81de97ab 0x2f7e1c6852f0edd 0x1d642e1c40b0b85 0x142c5ed8a8b116a) (w 0x150c19b854117be 0xc625edc38d0ede 0x2f6c3bc8bdf8a52 0x1dbc2a1850a97b7))) (q (q (w 0x2f6a5f0c541071a 0xbcc2a0853f10ce 0x41c074486797c2 0x28063268a0097b7) (w 0x18e40a58b190cc9 0x1dbc14281a50a56 0xcc419b833b071a 0x2f4a1c6c8670a2a)) (q (w 0x5863be816111de 0x19962758b3709d1 0x1df2433c5290291 0xab4119824b17a6) (w 0x2c661c68701034a 0x2f8629f85450be1 0x22d25f1c0ff0555 0xebc5d64be58816)))) (q (q (q (w 0x11641d78ab4975b 0x249e49383de97cf 0x2fa60b7817309b5 0x204a5f5c28b0f11) (w 0x100a5f6c1c5038e 0x9243ea4bef817a 0x2fce08d814a97e3 0x2fd613680ab0415)) (q (w 0x2d3a47fc2f911fd 0x10e42f14bf788ca 0xa644784bf98b92 0x2b425fec54517f7) (w 0x29c25ffc54104da 0x1fa42024c0188b2 0x91449547e9817a 0x24ae29f85450466))) (q (q (w 0xe3438080f11631 0x5040278aa6871b 0x2bd60278af49633 0x762601c04f061d) (w 0x102458c4c05822a 0x301e2e385e49633 0xe3429f85410b21 0x302e08e81d89813)) (q (w 0x3022606c0f30191 0xe1418c4c0f8a5e 0x1504608c59505f2 0x302428a838d0a7e) (w 0x16541c289a89827 0x304c3a584090e76 0xe3429f85410b7e 0x2e5a607cc0f0ede)))))) (q (q (q (q (q (w 0x1d92609c7890b42 0x303e6048c0f0a62 0x137260ac09d0fdd 0x303a60bc11f05be) (w 0x11944474c198422 0x14fc2ca838512ea 0x150460c8701071a 0x223c5fe8758911f)) (q (w 0x98c5e9488f8f02 0x58e000816302ba 0x2c5439d8a4b11d5 0x437481630efa) (w 0xcdc07f87e30e96 0x15042ca83850b72 0x1c041c6853f181e 0x302429785311832))) (q (q (w 0x24ac1564163911e 0x6bc07d820f0dd2 0x58c3ac839d0d82 0x15042ca8c190e02) (w 0x58e607838d0a7e 0x1eaa19bc049061d 0xb6c1e347ab8466 0x3cc22484ac911f)) (q (w 0x23ae0b083850eb2 0x5842e3881d04f1 0xfcc08a84d70dd2 0xbcc2898133028e) (w 0x14ac3b283190636 0x1c0445087810a86 0x16541c285910a2a 0x5861c6853f0a82)))) (q (q (q (w 0x2ea23b2c7f90ef9 0x29c43d5845f0386 0xcec198854517a6 0x15042ca88eb0dd2) (w 0x1ba43b2838d0a7e 0xc6417c874b11d6 0x22843c087590a66 0x164428a870102c6)) (q (w 0x14fc2a08595070a 0x1d2a198c76f071a 0x145418c82f91312 0x15042ca83850b22) (w 0x4b219dc38d0a7e 0x13bc1ee845f8062 0x14fc0ae8407075e 0x8cc0ed415d8a86))) (q (q (w 0x261414281c7057a 0xb7406280c901da 0x14cc0ae873b013a 0xbf417c82d50e96) (w 0xcec37483190636 0xe140b0876f0662 0x15042c885950a2a 0x1c041c6871f0a7e)) (q (w 0x4cc4a3415d82c6 0xcc61068a9882c3 0xcee23785690bfd 0x150e311866d05c9) (w 0x151624284070979 0x1ba616d84390cdd 0xbe41d4847107d5 0x7403b870a8e03))))) (q (q (q (q (w 0x324124803f04e2 0xaac0a5814f018e 0x6bc07d82ad0292 0xe141ce83190d82) (w 0x1de4294871f0a6a 0x1874349416382c6 0x1cee0d5814a8e17 0x27ac1c8474b8232)) (q (w 0x47c17184dc8ecb 0x4dc180894e823f 0x1d641ce86c08edf 0xaaa3bcc0ff01f6) (w 0x1b043c081af17fe 0x16543bc839d02c6 0x58e1c6853f0a82 0x10d422283650ced))) (q (q (w 0x58c3ac84ad0956 0xf403b801f0c32 0xc6418d80c70192 0x164428a871f0a6a) (w 0x15042ca8779070a 0x58e0ae838d0a7e 0xe2c18d83470959 0x32406a806c8a6b)) (q (w 0xe7436081af055a 0x16540ae8779070a 0x1b61c6853f0a82 0x1d64256843117c1) (w 0x16541c2877900da 0x5741c6853f0a82 0x26ca036c1630efa 0x112c2f140d584de)))) (q (q (q (w 0x172420c85e282bb 0x2b4057862282c7 0x14fe02688b4871b 0x1f522a0c449113d) (w 0x9bc32546c18682 0x4cc27e471f84e2 0x1de61ce85948eb3 0x2d6a3bec59b09f1)) (q (w 0x50c0ec478184da 0x47416d88388287 0x208416d87c48ff3 0x1fd42d2882e8f8b) (w 0x20e605780c4903b 0x228615682470e3d 0x52a475c48b13a5 0x5bc325492b8042))) (q (q (w 0x52c30f818f0432 0x2bc15582ad0292 0xc041f749758182 0x169a180c38d0c46) (w 0x192629e81550c92 0x1da44d9cb9f0ed5 0x11c40d849eb8ea6 0x10742d34a4b8652)) (q (w 0x2e7e1b38a4e96b7 0x223a5d4c0f10191 0x122c5614bd38746 0x2ff614c860e97c3) (w 0x30262b88bff8916 0x1922607c29916ad 0x10cc33b46498a76 0xfac5d984a906be)))))))) (q (q (q (q (q (q (q (w 0x2f4a219c3a30956 0x152c2f24c19812e 0x307630187069837 0x4e260fc28509bd) (w 0x30860a3814b0312 0x308e3578ac30df1 0x277450680310151 0xfbc01f81468153)) (q (w 0x9744be4c25815e 0x4940a681c8984f 0x18d420e8c210b4e 0xb2c17a8a9f0c76) (w 0x2b41c686170c3e 0xd1c1f582c7015e 0x1bfc1d182dd029b 0xfac1e281d505f2))) (q (q (w 0xb2e3c783a3078e 0x191a20ec0f108f1 0x52c0c4863d0356 0x53401081471842) (w 0x18f605783ad0362 0x2b400586490299 0x5361f582c7015e 0xfac0ea82f9083a)) (q (w 0x72c596441d8746 0x30ae2e585e49853 0xf141e3841d0595 0x25d2165c78f0746) (w 0x2bc30f81b1130e 0x25c165441d815a 0xbe40a642cb9832 0x8344b3414d87d6)))) (q (q (q (w 0x25d60a3813312cf 0xf141e3814d0042 0xe8c3c780ab03aa 0xb2e60c82cb012e) (w 0x192418c83610651 0x2b4162838d0016 0x3bc611400b87d2 0x3b4218846501e2)) (q (w 0xd1c0058479093e 0x7541e3841f1072 0x192616583a3078a 0x1922611cc290e0d) (w 0x2ac005802112ea 0x20e4165841f03aa 0xe8c1e283c7068e 0x12f43ab400b818a))) (q (q (w 0x51c5d281488597 0x19264ee8768897b 0x322005c0970015 0x127e1d183c5093e) (w 0x1bba4bac1bf0579 0x22841554c298f8e 0x23ac37748a1930e 0x77a616c6ed0dc2)) (q (w 0x30c608e8c2f8486 0x10ec07886ff153d 0xe8c1f582f5058e 0xf141e383470192) (w 0x13d43024c338746 0xa940ef8c2d0c7a 0x77a31ec3eb0546 0x1e3c31e86d701a6))))) (q (q (q (q (w 0x18f61d183c7078a 0x1f0c2cf826d1839 0x307636b888d0412 0x1bbc3708be10d59) (w 0xa8c152878d03be 0x4cc31e8c1d01f6 0x11e40a3814b01da 0x10c461982e30042)) (q (w 0x2ac1d183c5078e 0x16b45fd42a38f1e 0x1b8420e8c290dde 0x27404d86e70dae) (w 0x1e3c05582150546 0x2c1d183eb058e 0x134443742a38b6e 0x153a171c3a3078e))) (q (q (w 0x47420ec1df02e6 0xe3434c82e3175e 0xd1c3c783eb058e 0xb8e1d183c5078e) (w 0x9cc47586070efd 0x54c29c87570ef6 0x34c54f87930a7a 0x53406482f50876)) (q (w 0x185c32e829d05c6 0x2bc1f582c7015a 0xf141e383470f1e 0x53604b88c70746) (w 0xb8e04d82dd078d 0x2c1d182a3029a 0x3b41658328829b 0x1044064838506c2)))) (q (q (q (w 0xf8c1f4838d0632 0xef406282c508ca 0xf1c1a38431083e 0x5342db83a3078a) (w 0x72630f81c8829b 0x1b5a0a6c0970299 0xe8c17142a381e2 0x304219414d829a)) (q (w 0xfd404d86190dce 0xfac16380ad015e 0xe8c417878f0746 0xb8e07f84ac8597) (w 0x2c1658097093d 0x4840ef400b829a 0x218410541218482 0x53603682bd02f2))) (q (q (w 0x306a165c09d17a5 0x15f4508441f8492 0x127e11c8c2a8867 0x143a2a7c9a70c8d) (w 0x194c1024607827e 0x9fc102463d8b8a 0x740a5465380da 0x1e4e31d8c20803b)) (q (w 0x20be29b885d0ef5 0x1aca430c5cd0651 0x53220ec11d083a 0x157c27740398072) (w 0x173c10c8602829b 0x14ac2b889648b9f 0x269e0368b3e918f 0x1b8a148c06d0521)))))) (q (q (q (q (q (w 0x1bb2508c06d1216 0x22f44b74b3f8f72 0x22f62a887d30466 0x77a5d7c81309f1) (w 0x188a5e9c117049a 0xd242a64c1b838e 0x2f5a614c5eb183b 0xc5a5ebc4cd0ae2)) (q (w 0x5c40a54c3385f6 0x14e02980d8986b 0x366377899d0dad 0x13a261bc5a909d1) (w 0x1ebc61cc4cd0a56 0xa023d7c6e30dca 0x1b40b2428180da 0x9fe036827e82cb))) (q (q (w 0x209a265c06d0995 0x1b443e482780da 0x2436036890c90fb 0x256a485c06d1215) (w 0x1b44b1495b80da 0x2056036881492c7 0x255a4b8c06d12e1 0x1b44a6495780da)) (q (w 0x460368010929b 0x2472160c06d0581 0x1b40bc491d80da 0x6ce03681b282f3) (w 0x5a00ac06d0029 0x1b438b401780da 0x270603689c08e2f 0x289a4acc06d12b1)))) (q (q (q (w 0x1b45164a2780da 0x19460368650945b 0x29e2515c06d1455 0x1b44674a7980da) (w 0x246e036891a919f 0x24ca536c06d14d9 0x1b453a493380da 0x236603688d894eb)) (q (w 0x2312550c06d1541 0x1b45a048c580da 0x288e0368a229683 0x2d925e5c06d1795) (w 0x260c3bd406d80da 0x2a6e54d814696cb 0x1aa215bc1a5056d 0x2e41044c3b8022))) (q (q (w 0x7260e485a6987b 0x30fe0c8818f12d1 0x1bb2620c59f0bc9 0x4145614c4381b2) (w 0x311600b86909587 0x4400b80150d41 0x229e1d188a6988f 0x30ea624c1071215)) (q (w 0x25aa625c017002a 0xc8423b4c4d8522 0xa6c560431d863a 0x17c223bc8150537) (w 0x3014278435186a2 0x30162f385470b3e 0x762627c2450bd5 0xd0419441d98b3e))))) (q (q (q (q (w 0x4400a8c4498a3 0x8d4120864a988b 0x90604e86e0846b 0x20520ecc1d90bcd) (w 0x2c844a74c538af2 0x11dc3da4c558f66 0x315e20c868688ef 0xa3e14a828f02c9)) (q (w 0x1b4a62cc9530f91 0x17e262dc4910932 0x72c62c4c5d82f6 0x122c23b4c598156) (w 0x2ac43187c898bf 0xe341af83288f93 0x26c255898f1766 0xb1e163846d0182))) (q (q (w 0x2f32630c9dd0eb9 0x2e43534bcd85ba 0x26c3114c638166 0xb145e64c65811e) (w 0x15b60c9856c98cf 0xa9a634c3930981 0x154461b4c6b938e 0x31b647e8604986f)) (q (w 0xaf21a1c3430629 0x113c2f14c6f9236 0x1c9a638c53d0a6e 0xfaa639c0b90166) (w 0xb1e1d1878f058e 0x1d6c07f84410ac9 0x22fe11988be98eb 0x14323d4c4310f51)))) (q (q (q (w 0xe6c3894c778aea 0x12243894c79872a 0x31f62448c6898f7 0x1c4a63fc57b0b29) (w 0xd4c1774c818922 0x321623287889907 0x2d72643cb5d09d5 0xce27684eb0066)) (q (w 0xc325aec4991901 0x116c6254c81899a 0x9c46354c8988a6 0x322e17d8bb898d7) (w 0x1a42646c8f9059d 0xf1a647c0b30172 0x1c2c2a644d589aa 0x32461cc82ee8e17))) (q (q (w 0x178a649c2950415 0x25cc1e34c958862 0x326607680c2992f 0x1c4a64dc7890ee1) (w 0x1c4a64ec45308b6 0xe1418a4c9f86ea 0x328e45a85129943 0x17e4652c55902c9)) (q (w 0x32a620884c4994f 0x90c45d4cab8732 0x32b663b81649177 0xa3c10585b103a2) (w 0x11b44e98784995f 0x9fc15c4cb188ca 0xc6265ac5591967 0xdc42604cb7871e))))))) (q (q (q (q (q (q (w 0x14c43b04cb986f2 0x47426d4cbb8a5e 0x2b541404cbd8992 0x256265fc60d15ab) (w 0xdfc4bd45898b12 0x25f24acc5d10c16 0x330612e82c1096e 0x322661c44d0dad)) (q (w 0x103c2df4cc581fa 0x11c45e64cc78422 0x95c0d94bcd88e6 0xa14081891d057e) (w 0x103c08388d8923b 0x8442df83e3077a 0x332e10888e09993 0x1c3a666c19d0411))) (q (q (w 0xa1c53c4ccf97a6 0x77c08786b299a3 0x7543d48b3a821f 0x332404e82cb0df6) (w 0xa02165ccc91986 0x32d42f947a98ab2 0x2d5c3d487d0996b 0x332617983168f53)) (q (w 0xd52669c4230e25 0xd459b82ef04be 0x154429584e909d6 0x2c140b24b37899a) (w 0x335e4b182bc99ab 0x22b266cc5250ea5 0x235c4fe4cdb8afa 0x80a46bca0d025e)))) (q (q (q (w 0x11fc3d64cdd84fe 0x336a071c0e901c6 0xa064b1825f0502 0x72c14389451531) (w 0x9fc6374945841a 0x31be07682bc9533 0x326a66dc4311179 0xe8c4478767166e)) (q (w 0xb2c1de86eb013a 0xc5c05780ad179a 0x1dc417c892d0a42 0x1c943bb83bd166e) (w 0x1bac04e888f0ece 0x2a59bc2cb0746 0x2cde59b8bcd8a52 0xae464dcb051235))) (q (q (w 0x83412e812704fe 0x25e446b8cdf941a 0x235e12e820d0396 0xfd43ad4b37966e) (w 0xfd6375809d11d6 0x23ea036c28700d9 0x8344ee895312ba 0xef43c283f504ba)) (q (w 0xfd65e68b370596 0x16442e985730da5 0x5ec0ba83551252 0x1334275866509d2) (w 0x147c37d86fd0aa2 0x24da47dc5150a4a 0x2f343814b3798b6 0x2de2165c2cb07ea))))) (q (q (q (q (w 0x27a465343f588da 0x2de62fa85a90baa 0x1642653c29302c9 0x236a670c55902ee) (w 0x1c7c15548db836e 0x6542c84ce3930e 0x32f628d8cbc99cb 0x203a673c5570d99)) (q (w 0x594147820b033a 0x191628d8644901f 0x1832672c19d19c9 0x269c148857719a6) (w 0x1f442fa85590aae 0x2d744e94cd38ba2 0x160e2c189a699d3 0x2a3a675c1750b31))) (q (q (w 0x2e3e29884cd171e 0x33ae3328ceb09d5 0x33b6332817509d5 0x5922c1c5590b05) (w 0x16a42ea8cef93d2 0x10c43f284d899e3 0x13ac1aa8b7089b3 0x154449485a909d2)) (q (w 0x14ac54643558a62 0x2a3624484ba8fcb 0x322265c28f0995 0x3fc0644b7181f6) (w 0x33d62488c4699e7 0x324a67bc22104c5 0x317444a4c93827a 0x5ec27748958abe)))) (q (q (q (w 0x15f62be890282f7 0x216042842b0775 0x10ae0e888290462 0x19403181a11945) (w 0x20a601789a080c7 0x208a4d0c40717cd 0x4145f048238a36 0xb2616487de97c3)) (q (w 0x7d23efc4971381 0x177c3d741f582da 0x2f9e2fd8c588f5f 0x18f2031c19b00c5) (w 0xeb4438463d8b5a 0x2e6628c8b9890e3 0x1f225e4c2511791 0xa4c51347c98bf6))) (q (q (w 0x3176147820298b3 0x17d42fc85d51949 0x329647086e49947 0x31ea67cc5ad0415) (w 0x2ea41654c7b88fe 0x334c62989a68597 0x31645ab4c5393c6 0x772219c5d10866)) (q (w 0x9640e64c598236 0xb2e04b82ca99a7 0x11f438b80171875 0x147c3aa4717890e) (w 0x33ee28f87749877 0xbba43bc2a110ed 0x11fc25f4cfd869a 0x339463b4cff88a6)))))) (q (q (q (q (q (w 0x133459c87e498ef 0x69442d85989673 0x2e434a4ce5855a 0x340e28e86e49a03) (w 0x266e40a899b02c9 0x5400b801105a5 0x341e2d485f49a0b 0x43a684c5270dc5)) (q (w 0x2b4061410f823a 0x77c091810c9a17 0x33fc31c410d8242 0x3b42628b6715b2) (w 0x2b643d1412188b2 0x116407684c5097e 0x2cec088840e9a1b 0x2e3a088cae50aa2))) (q (q (w 0x154459d8111166a 0x2ce43e941118a5a 0x1bd25c7c52b0aa2 0x11b406c4d0f90ca) (w 0x84437c40d988ca 0x343e68785bd166a 0x1ae2688c21111bd 0x1b82689c0ef123a)) (q (w 0x345636e86d71a22 0xb2c606852f1a1d 0xc41f04d0f9752 0x1d9c293810e9a2f) (w 0x1cf422c86eb171e 0x343c606875b0596 0x3466236863c9a1f 0x1c6e2e8871b0f4d)))) (q (q (q (w 0x346e2fa81830be1 0x17c4b14d199a32 0x11944ca871a9a3b 0x17445ab89370522) (w 0x9fc09e8b1e9a3f 0x8cc12f896303b6 0x25d614289749a43 0xd6a4edc1a713b5)) (q (w 0x14943594d2380ae 0x349e07886f49a4b 0x11640878b8f0df5 0x349c07886f911f6) (w 0x343c06482cb181a 0x3a2151c0c90546 0x2cc247dc48900c2 0x32a2693c45308b6))) (q (q (w 0x2e4c23f8b310736 0xa142db88fb1a4e 0x32a407786b49953 0x3b416583e30156) (w 0xb2c39980c9018a 0x25d64ba86b89953 0x34a62ae82e709dd 0x25d63708d2112e9)) (q (w 0x17d40bc813d19f1 0x3bc4ba4179857a 0x303415180ab0192 0x38a4bac0c510f6) (w 0x258c64985b100c6 0xf8c055828502f2 0x41c06280e388b2 0x343c6068ca912ea))))) (q (q (q (q (w 0x117438941798546 0x2d2410542a388aa 0x2d260cb816492eb 0x3c45a38bf50551) (w 0x2fd612181db0386 0x136a654c431113d 0xc2400a41f583ea 0x8dc123864a8613)) (q (w 0x8ec126864a9a1f 0x2dfc16f87ce849b 0x74410541238246 0x2dfe0e281da8f9f) (w 0x1e72140c2810f51 0xb323cecbbf0b16 0xbb41738015002e 0x5c16883de8f53))) (q (q (w 0x348600a80111456 0x322a695c09502f1 0x322e18d831905b2 0x1b4439183671331) (w 0x9c434f436787e2 0x2a7c1d480450372 0x1e4a34fc46d070e 0x3b406347238c2e)) (q (w 0x26661a083168f27 0x31c1c683e90652 0x1b9c23884731916 0x18f468d4d2d8db2) (w 0x34b406380ab0996 0x8545c7882d0dc6 0x5e4078808b0126 0x1b7422c86eb0dae)))) (q (q (q (w 0x132a31ec2cb1a56 0x20ec05584311a32 0x1b8407f8215018e 0x132e69586d70c7a) (w 0x312a31ec0af018d 0xe541cd83df0762 0x3bc18d86ad05aa 0x38c26080c7070a)) (q (w 0x1b7422c8465020e 0x41c07143958596 0xfb40c9828a81c7 0xe5407183670da2) (w 0x11645c7882d0126 0x13cc36c86dd0112 0xe1c50a40e38596 0x26340638367815e))) (q (q (w 0x24c0798bb30956 0xa7406c86d90dce 0x1bac26580e30dc2 0x12aa06cc1791a56) (w 0x11b41d685350d3e 0xe562068ae481c7 0xaa4265c26f130d 0x342407146d1855a)) (q (w 0xf8c10886d70222 0x22c2798ca50db2 0xe5437080f30126 0x5e406c82cb0dba) (w 0x126440640d99a56 0x44622e8c4a81c7 0x29645a084910932 0x5e62e88b57126e)))))))))) (q (q (q (q (q (q (w 0x36437782cb0dba 0x115408840d99a56 0x12ac4c68a0a8223 0x230c6054a0b9766) (w 0x1d4c2a388c3823a 0x25da50aca710be2 0x25de08786f30112 0x474379850703bd)) (q (w 0x17542ac8a988a0f 0x2c8a52cc5f50bf2 0x115431c42f185e2 0x29542e887b51252) (w 0x329608e8b329533 0x2ce62a8852b1671 0x333a68cc5a107d5 0x165268dc095015e))) (q (q (w 0x30a695c6c7072e 0x1b1a68dc0951a36 0x25466282850006 0x4743228c469a5b) (w 0x1f4454c84550a8e 0x2b4c52a806d0f6a 0x3cc68d4a99851a 0x1dfc1198963030e)) (q (w 0x16844934d2f8e5a 0x124414d49278742 0x97c12b8c4b02ca 0x34c61468ad304ba) (w 0x312a253c465094d 0x34c43da8455128a 0xa3452a828115a6 0xf5e1eb84ee928b)))) (q (q (q (w 0x1b4c149c29315a5 0xa4c0b24d31944e 0x2d7423b829b0546 0x16d2151ca5513c6) (w 0x5dc2ca42238446 0x34ce1b98b5d8ab2 0x540b282d10445 0x124426780170022)) (q (w 0x17444bd8b5715a6 0x1c6c2fa8b411426 0x284c52a85d10f72 0x38e2bb80e28447) (w 0x5416880a707bd 0x15743d480170022 0x2ad452d83d88e37 0x2a4c1014a138be2))) (q (q (w 0x34de1e884e89a6b 0x15cc1e88a730f51 0x2b942a88a9d151e 0x34e610985be94e7) (w 0xf4c56d85ad1969 0x34e4669897d1236 0x84c469825d0426 0x32943aa444d889a)) (q (w 0x32d6370875b0ea6 0x333a669c017014d 0x285269dc0951072 0x1b6a50ac9770b56) (w 0x16ac2a383df05aa 0x8cc2fa85f90db7 0x28560878089142a 0x16ac2d18b510be1))))) (q (q (q (q (w 0x47422c89771816 0x2a9436d85f492ef 0x43c04489770466 0x61c69d46db88b2) (w 0x1c543b1823312c6 0x2d46076885492ef 0x9fc48d8d3b857a 0x2a942fa85590baa)) (q (w 0x116429486db12ee 0x34840088cd29a7b 0x13145b386ab0732 0xc62159c4590566) (w 0x1b943908b991062 0x1bac41686e30a66 0x20b629286da898b 0xb542bd895f0629))) (q (q (w 0x45469484ef176e 0x16a42e982f917ba 0x8cc370855114e2 0x30ec3aa89630562) (w 0x15ec60848319672 0x20c422a845d176e 0xac44b187551876 0x31ba418c5511672)) (q (w 0x326c04a80c9050a 0x20c6370875b1062 0x9fc15f80ed1a35 0x8cc37087570e22) (w 0x61c12b891b04be 0x326c4fa495f92c6 0x22f2418c83112be 0x16524afc3df0112)))) (q (q (q (w 0xe4c63489f586fe 0x13bc22f83de97bb 0x30460838bdc88bf 0xad660882b518f9) (w 0x95c4b1891b18fd 0x269c699880c9823 0x1b6c4d94c6f8aee 0x31fe23e89369367)) (q (w 0x17b44d9872b16f6 0x20b641686389367 0x1cae3b5872b0db5 0x155c4d9882d13aa) (w 0x11643d3872a905b 0x1cac37747a7905a 0xbe4514895e8e57 0x1ee43778775105b))) (q (q (w 0x29c42d58b8f0a52 0x25e409749b388b2 0x9740e58a0d041a 0xe141b78754825f) (w 0x15ec2c885950a56 0x2edc1eb812702ca 0x16a42d685d308ba 0x326c58287d30a52)) (q (w 0xdbe2a8825d1252 0x1ae25bdc4990535 0x6940d78595072e 0xa743db8a58971f) (w 0x296622c8c5e8f6f 0xbe40558c930ee9 0xf7c16a842d018e 0x12240754c5f88b2)))))) (w 0xa3c6738cd380ca 0x2f042f880c70156 0x57c22c85ab0762 0x19cf)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,125356473065558),(1,106115624304785),(2,563000535318634528),(3,572024229395554336),(5,66527433515093),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(14,57177826041861),(17,62871669684270893737582734),(25,8560320698774942154901),(28,76472675527316921807798422),(32,999917878961578119),(34,69826371084375),(41,5435873958800129803247055141994500),(49,1040455773099253903),(51,113260906021007),(53,58830852235300),(54,140204712665277),(60,118210252128422),(66,117661972979867),(67,75868175800576053846638739),(84,1139527266910773394),(106,69826370871355),(107,140203236507838),(108,139103724535895),(113,17114833103),(123,8389402641),(134,2150185501824687082370019671310342),(135,9335043350396437700628),(136,9335047913926496256052),(137,563017030409003053),(143,468429893161099269),(144,76472970819351584564871201),(145,468429890140667909),(146,10773348927599370608644),(151,1139536063003795628),(156,1324114368627269638),(161,270245118056210471),(166,9335083949869669654692),(167,572025876515348512),(168,174830805057599),(171,1806001728584532012),(174,563017030879060045),(176,752167665607172197),(177,68726725271643),(178,12483674284),(188,9408979015305484730420),(189,8707894651363545030829),(204,101167217893526),(212,1040435979474034838),(216,69825297129531),(217,106115355779217),(220,69825498669118),(228,2474696632678618259810439525351428),(230,1026924081684349109),(231,7748447747163028619411),(236,563000534983155748),(250,2515276312909971341079932716826660),(252,1121523314164293729),(256,563017030140862524),(269,140204712763580),(273,140204712886485),(278,124258908332187),(279,35738154696721),(282,14905446628856040955950),(288,1008905279020638229),(294,1819512527668027438),(306,138551351550132),(307,1135012671898640556),(308,138551150149807),(309,1013431975908450337),(315,1004420927289540672),(316,106115490029732),(317,4649056922773817245740),(319,12953575596),(320,140204712976577),(325,69825297276990),(327,1564844),(328,17114325164),(329,17114456251),(333,17114579119),(337,9408979024651333574776),(345,5132014198391834056799578366615732),(346,8707876633667238895805),(347,7121298999747529670705),(352,9335079428127295185056),(353,80273342496835),(355,38387305919408949462474773),(356,32039670540121858879045636),(357,16979255381),(358,108311694327940),(359,109411205955716),(360,116008275722372),(361,124804368744580),(369,53332488618049),(370,11953940565911115702276),(375,116561924366468),(376,626466576952128180762808254596),(384,123616465476733269268643844),(385,12027736550504854511622),(387,8191322758109539254407),(388,1040451374381850759),(390,140204444541154),(391,126457663250566),(392,126458200121478),(398,1576329145255452749),(399,544992186538844167),(402,468430992672219143),(404,15053020595190753755202),(406,112709740839044),(408,1035934029919461550),(409,113809252466820),(411,126457663250575),(412,120406322233476),(413,572024229798355023),(414,136901949825159),(417,468425493705179204),(424,1139548159443869901),(426,1139547610292060348),(435,17614238560737193724666483896536440836),(436,38387453479846891496267846),(438,1139548159443738805),(439,5132016673969570402113434432569431),(454,1842020080779714564),(458,136904701649109),(463,5704687638),(470,8523702366),(477,981902380739747986),(479,990910129817288852),(491,4787215711312250152694669966196900),(505,6778429478),(506,69825498636373),(509,8486470663838111301766),(526,110016824845891426551504916),(527,563017030409134125),(533,75566202618122521378521275),(534,6778568772),(537,140204712976565),(543,53332018831392),(550,1139547609218064448),(559,4787215711312213259218618181648556),(571,1148557008100360373),(572,5704515589),(591,68726725025851),(595,1004356049392238624),(606,10773366968386696036356),(610,74961887345300598124372020),(613,14905541226988472623153),(615,15436906723),(617,37782953708079925550268453),(618,3726688205987186515988),(620,76471494534826903252738116),(623,106115624247446),(641,131407277514886),(643,66498890031568349148184629),(666,57181114834976),(671,117661570228375),(672,8389402718),(673,247613398103503846055725809668),(674,8302025743299115614368),(678,1639370194458083372),(679,32040297616812779986280454),(689,3557031941),(690,572010485164728352),(694,1648378493358686271),(695,1648386740299874350),(702,1148545463832322223),(704,1144045712428351662),(705,140204713025769),(708,140203370487985),(736,1121523316177961144),(737,1121523865665331393),(743,69825297096763),(750,999917878962200726),(752,108312969494662),(766,562985690770808864),(771,1044962122311188615),(777,1751936540138848260),(778,5704687648),(779,1769950938648330244),(780,1787965337157812228),(781,57181383336006),(782,1751958533056086060),(783,1823994134176776196),(784,3318039),(785,1842008532686258180),(786,70126147164337935236415580),(788,57181114761233),(789,1148555359436914878),(790,139104060145843),(791,57181383032837),(792,57177154953221),(793,3252517),(795,3350821),(796,1026940575633997924),(798,5838733319),(800,57178832896047),(801,1769972931565568044),(802,59380540940324),(803,1783483730447679532),(804,8412584591855373484132),(805,1819512527466643500),(806,1842030525603495980),(807,76170185763930494244798588),(808,140202632290476),(809,869295895099048086),(810,14352044320389790793794),(811,14499618272979467206722),(812,14794766178158820032578),(813,3187007),(817,3350847),(818,8707908163813707776172),(820,3252549),(821,3318085),(823,50583642480708),(824,3252551),(825,14942340130748496445506),(826,972895727079120967),(827,14610298737421724516418),(828,3219821),(829,3318097),(830,3318111),(833,80273342496875),(834,1026900988382969956),(835,311992929976338370547801489474),(837,954843394345042004),(838,864771401797632064),(840,1134987379439861884),(842,1143994578694602878),(845,963850593599782998),(847,21103644608690191306068116806440206340),(848,1035908187637710950),(851,1008886589873487968),(852,810728206269186100),(853,139102919524565),(856,468430992672809039),(857,486445941139087380),(864,2150158271677774283444292021501996),(868,1130524467044843668),(869,563007134804648013),(870,1144034165945630846),(871,140202632290485),(872,14905541226988472598560),(873,981897982156210240),(874,127557308907629),(877,9335065928318159986741),(884,68726255476821),(889,468429891147628597),(896,69825901322327),(901,32947139744644019507281964),(903,262463237818372264577114210310),(905,1117012568181407864),(907,9408852910117267865652),(909,626469297182814283415617650868),(910,68725651497020),(911,14905541226988472623148),(912,1035926876180766772),(913,31435834743028763114651652),(915,1116972980930379896),(917,628950012927792529581838155897),(919,1026937271394050132),(925,57178967089188),(933,57181383172141),(940,752161617890566214),(946,262472305868950137102397882384),(951,544992186539368455),(956,1071986468787191953),(958,554003234286264358),(960,140203705229375),(964,56631157776466),(965,104465954152598),(966,69827377741886),(967,51682885672982),(968,68726255427661),(969,1318934),(970,9408812373322977894598),(971,56631157776406),(972,563003286044123168),(973,131401304367238),(974,76473339781256855275593894),(975,140203706269907),(976,1013431976714764495),(977,1013432525396541492),(978,9335115471769868869780),(979,626466576952114656764148785205),(980,1031444175731146949),(981,12684009522),(982,14631198875),(983,9334935305786890158132),(984,1134995625105686592),(985,495453140528439366),(986,140204712886460),(987,76473708666583888748806240),(988,140204712960220),(989,8117432152838212714560),(990,311992929939422362203222278210),(991,1148557007965921461),(992,140204511576257),(993,140200081932438),(994,468429892758446116),(995,140200082030742),(996,1148519071995133975),(997,1013428677844287638),(998,68727664902209),(999,104466155356310),(1000,140204713017532),(1001,139103590645948),(1002,262470492037476332793191841836),(1003,959370087072440467),(1004,1067421839351357493),(1005,136903627808952),(1006,105007722922016),(1007,140204712845493),(1008,139102986543292),(1009,572010484829126688),(1010,129757876101284),(1011,262149),(1012,999917328065298598),(1013,1139534415481462938),(1014,9335065933273479381197),(1015,382843355748802580),(1016,1144045712428294318),(1017,563000534983155732),(1018,46733606690866),(1019,414377898519330836),(1020,55531041890324),(1021,97317584117820),(1022,69827377725500),(1023,954842291477422129),(1024,1017933926403367090),(1025,68723033915428),(1026,68725651243059),(1027,45633759518740),(1028,1026938368556441637),(1029,274854729019115366590001463342),(1030,140204713033950),(1031,8560226101190253183126),(1032,696352),(1033,262474420603587145679784525828),(1034,139100905971886),(1035,6510329873),(1036,103366442524836),(1037,490949540766588966),(1038,53332018733109),(1039,136901345706132),(1040,55531511914578),(1041,56631627382837),(1042,468429892288651341),(1043,101167217688724),(1044,13221855373),(1045,468429890140897318),(1046,5132016672760644659017666517458997),(1047,138546988802140),(1048,5132063717202626439530382254407767),(1049,97311141625888),(1050,563000536660975669),(1051,55531914567716),(1052,5838635015),(1053,572010485164728385),(1054,7084360425570017443892),(1055,1026926273861558336),(1056,1044961022799618244),(1057,563003286044188737),(1058,8781695134059420057773),(1059,1071984268623323309),(1060,130857454665901),(1061,136904768676053),(1062,9408974512256620175567),(1063,972895731307806868),(1064,140204578291884),(1065,1237024),(1066,434208),(1067,794677),(1068,8560320698775009263749),(1069,114905475416096),(1070,69827377856604),(1071,55531511914516),(1072,123315119627687931564097602),(1073,106115221569686),(1074,16712007873),(1075,8120565798),(1076,1017933926738911410),(1077,4362567728),(1078,810727104274112564),(1079,1026919676791791668),(1080,38387896237737305700835372),(1081,563017029805252677),(1082,105011884277870),(1083,4538191810746502094868),(1084,563007134804615245),(1085,1318932),(1086,106115557138606),(1087,68725651431484),(1088,563000536661000252),(1089,794646),(1090,1139538264443338916),(1091,382843355278901268),(1092,136901815607429),(1093,828761849185280148),(1094,46732801359908),(1095,55531042127892),(1096,136901815607460),(1097,1121518367436087446),(1098,9335097462319832858797),(1099,8389140528),(1100,6510272597),(1101,6174711876),(1102,53332622876704),(1103,6510329948),(1104,14905541226988472582176),(1105,140204511707358),(1106,68725987065888),(1107,6174728277),(1108,140203706245310),(1109,122606351818844),(1110,140204713033918),(1111,1121523865598214356),(1112,56630687997974),(1113,1121513967375269952),(1114,117661570228358),(1115,137454121820307),(1116,16712007861),(1117,55531041988661),(1118,9335083946571133788180),(1119,103912372674645),(1120,68727664713781),(1121,486445941139144757),(1122,1139534413736378513),(1123,140203236565190),(1124,68725315903541),(1125,130857454641328),(1126,4058752127208035762198),(1127,106115221594257),(1128,8389320789),(1129,16711983288),(1130,136904298913976),(1131,16980123829),(1132,139101174431904),(1133,936844940499099784),(1134,68725181661204),(1135,136904298897592),(1136,16711999672),(1137,1044962122512515238),(1138,1121523316177813670),(1139,1013428127954141332),(1140,1013430327178879174),(1141,17114833121),(1142,1148555359034204353),(1143,869298644079460476),(1144,140204511600830),(1145,1035932380249342126),(1146,869295895300382880),(1147,981902380337037398),(1148,109413756452999),(1149,8301967182756507205777),(1150,314470321470415540720478142508),(1151,468430992404308006),(1152,136904701575352),(1153,1071984270167023791),(1154,8486331034105573195910),(1155,1035943925121204358),(1156,752161617890566242),(1157,12953493664),(1158,106115490054304),(1159,8412525993378942713876),(1160,1013431976446255264),(1161,1013428677844271264),(1162,1013428677844263072),(1163,101167015452695),(1164,869295895099072672),(1165,12953534641),(1166,139101174431889),(1167,127005405601937),(1168,1040435979876712623),(1169,1148524020201046182),(1170,1013431976379195542),(1171,66498779058369931111981092),(1172,139105000005820),(1173,57179235549189),(1174,56630687973398),(1175,140203706310846),(1176,9408911461310067622054),(1177,1148524020201070752),(1178,13221298256),(1179,140204511650014),(1180,9335065929974206136480),(1181,9408852906269715513494),(1182,127008962560166),(1183,1130533264211607716),(1184,8449437547608159715461),(1185,131403989008559),(1186,1148557007496159284),(1187,544996034964398118),(1188,9408852906269715611798),(1189,1017928977191755954),(1190,1148519072197345430),(1191,544992186539229222),(1192,56631627538470),(1193,140200686035094),(1194,57181517570116),(1195,1148557005885472949),(1196,140204712779966),(1197,1013416031379914924),(1198,14228299911),(1199,76473007690320084379140149),(1200,9335065929974743187604),(1201,139101174472878),(1202,1071984270167023814),(1203,106115020144790),(1204,69827377872958),(1205,140202632265900),(1206,1135033556780195901),(1207,9335115476717939490980),(1208,140202632134828),(1209,1135032458745126981),(1210,6567788570246478528544),(1211,76472970675221545498632245),(1212,846777897163571333),(1213,140204712902846),(1214,9335079442970970620085),(1215,91820294733872),(1216,14160724053),(1217,8389484636),(1218,3173137230899041058820),(1219,1819512527936503857),(1220,14429986997),(1221,53332421550148),(1222,69825498669088),(1223,572010485097603104),(1224,9298285031266909667452),(1225,140204712845502),(1226,121502545199136),(1227,11208032292),(1228,57180041093190),(1229,1139531664151920812),(1230,140204712902849),(1231,140204712845505),(1232,1139534415213011077),(1233,1117015317564457080),(1234,222655533981702),(1235,140204713033900),(1236,6778691664),(1237,1004420928631717972),(1238,121501739794452),(1239,140200686092433),(1240,58830852235332),(1241,626466879183569555473640136791),(1242,68725651284027),(1243,9371914346387263750270),(1244,563003285440167968),(1245,16912310332),(1246,68727664771137),(1247,1148548762098712766),(1248,140204712902837),(1249,8389361723),(1250,1117010915222388856),(1251,69827176046639),(1252,68725986992195),(1253,69825296998447),(1254,1220640),(1255,103366241058964),(1256,76170591758970140204089492),(1257,17114833118),(1258,140204712927439),(1259,118761685926086),(1260,37480722203628425615786028),(1261,69823350824992),(1262,139101174407316),(1263,486445941139406933),(1264,13355515984),(1265,140204712566957),(1266,11073814566),(1267,32038895664264827462058000),(1268,127558852821167),(1269,1026889992595341408),(1270,869298094323663023),(1271,106115490029716),(1272,104465551245351),(1273,104465550336023),(1274,1062972121566273712),(1275,68725181653069),(1276,140203706269889),(1277,968379481457655872),(1278,106115490029744),(1279,32038858743756181790359570),(1280,33551602663459632861003820),(1281,1135029716073300092),(1282,1135025313731870844),(1283,486445941273698372),(1284,269902968788186869195566759980),(1285,119688342092277903646015520),(1286,139101174407332),(1287,999917329072046230),(1288,1026926828650790964),(1289,76473782489603825892761810),(1290,626465367841827554666956455989),(1291,69823350923296),(1292,57181383213061),(1293,468430992873914404),(1294,138553499295951),(1295,139104060145851),(1296,53332488609824),(1297,981897982156251301),(1298,139104999669933),(1299,1139548157161939118),(1300,13221298246),(1301,1026940575633998021),(1302,68916815471344631917691028),(1303,1148554809681100897),(1304,68727664812097),(1305,122408425186410819356295234),(1306,119688342092277903713206338),(1307,53332622827552),(1308,1121517267924459668),(1309,8389304402),(1310,563003286044188704),(1311,140202162454706),(1312,9408965499558397796542),(1313,1130504673687797908),(1314,999917328869679127),(1315,68723839320096),(1316,959376134184804486),(1317,8275537587099604324139358300414011),(1318,8523395679932774531204),(1319,69827377872990),(1320,140202162454709),(1321,563007134804754509),(1322,140204712829133),(1323,127005942497455),(1324,1148557008301629621),(1325,130307430326404),(1326,2990405),(1327,468430992672694351),(1328,1765480330611507246),(1329,7674638256168252850309),(1330,1148538315999994054),(1331,5172564151737207253092909745405990),(1332,563017030878896181),(1333,131407076188294),(1334,557138307531939158265110757527),(1335,53332622876737),(1336,139105000005852),(1337,9335174024613211054177),(1338,140203236270257),(1339,1067410293070250052),(1340,1148557006153957560),(1341,139102986404013),(1342,69521204589670402033369222),(1343,1035946675980648595),(1344,495453140528414799),(1345,131406002446470),(1346,128106326491301),(1347,55614425088962718127931455),(1348,1044961022799421613),(1349,9187550532977523703905),(1350,1013430876934635727),(1351,1121526065091354820),(1352,972895731307823254),(1353,91816133959767),(1354,1121523316177813639),(1355,6778749013),(1356,9408979014755729023029),(1357,855785094337331236),(1358,1121527164602982497),(1359,262471701406067351385574752260),(1360,1148539963119648940),(1361,126455716831366),(1362,1139540463198052540),(1363,972895731307823239),(1364,436899747497435168),(1365,563003285842878496),(1366,5704802357),(1367,696387),(1368,1126026915805282482),(1369,69827377520690),(1370,990910679573217413),(1371,794709),(1372,6509740052),(1373,69827377668161),(1374,3557031958),(1375,69827377725505),(1376,140202632265903),(1377,123709958094993),(1378,69825498636355),(1379,140202833731774),(1380,8120746052),(1381,991299),(1382,130304208838788),(1383,8449599694789078581381),(1384,140203706294462),(1385,17114456254),(1386,1148557008569901247),(1387,972895731106570390),(1388,1139529467276435661),(1389,9187347846801680384148),(1390,9335174021313602404500),(1391,8389042226),(1392,972894631594926228),(1393,4362584081),(1394,16711999704),(1395,136904701681880),(1396,8302007727800557535380),(1397,16711983320),(1398,999917878962176135),(1399,8191327264457945694343),(1400,1121518367436087431),(1401,136904768757975),(1402,972895731106242695),(1403,1013430876934611104),(1404,71335183677961894706487477),(1405,1130525566757953671),(1406,4362584124),(1407,8389140542),(1408,1148541614803255456),(1409,35738154827793),(1410,139103590383803),(1411,1071986467646464175),(1412,852035),(1413,9408911464059450671280),(1414,67103352950441143683924100),(1415,139104060408019),(1416,15053034108739421585474),(1417,999919528296767623),(1418,563003285440045109),(1419,53330676531260),(1420,9187514494833447518375),(1421,999919528296767638),(1422,1013431976714305617),(1423,104464745938995),(1424,1648386740299874343),(1425,9335065929974743187652),(1426,8781713156154913759408),(1427,140204712640623),(1428,544996034964373574),(1429,1044961022799356068),(1430,140199679279254),(1431,106115221471255),(1432,981901280825409620),(1433,544994935452770340),(1434,136904768757973),(1435,9408965504505998737472),(1436,1139537714687221940),(1437,1139547610292125876),(1438,563003285440069692),(1439,9408870922864898834484),(1440,1139548159443722414),(1441,572010484829167638),(1442,16711983285),(1443,4362256404),(1444,105015844151468),(1445,106115221569702),(1446,121504558719036),(1447,68725987065921),(1448,1318965),(1449,122060220809414),(1450,9335097462319832539309),(1451,140204712976574),(1452,490949539357368390),(1453,441403896880578610),(1454,1139541561568633005),(1455,572025879535558743),(1456,163857),(1457,8120483876),(1458,16912310364),(1459,1013430876934627488),(1460,4685909891720273322016),(1461,53330676514864),(1462,9372008966515296960686),(1463,1013428677843878033),(1464,4362240017),(1465,1139538264174731440),(1466,1139534415213011092),(1467,56631627382820),(1468,1139538264577507516),(1469,17114456239),(1470,544992186539212853),(1471,32989308690452),(1472,55531511930965),(1473,57181517152263),(1474,1062977069368320145),(1475,1139538263033618577),(1476,864788446978768912),(1477,16711876789),(1478,121510263562405),(1479,71939794139193349230829617),(1480,6912925715),(1481,74961702850860256048349344),(1482,70427898945374174525563028),(1483,495453140528414807),(1484,60480052568151),(1485,1148557008368713906),(1486,139102986346669),(1487,572025878461669447),(1488,54432000286740),(1489,51682885648403),(1490,10773348927599706152964),(1491,110016824845891427021455428),(1492,532500),(1493,9408852905719624155286),(1494,1139534415213011140),(1495,18279035134983241956565567279026290692),(1496,1022438075987951764),(1497,53332622811168),(1498,1071984268623061157),(1499,1008926177124515936),(1500,262470492037476332790507159556),(1501,122060287959187),(1502,55528894382100),(1503,139104060407987),(1504,14161494171),(1505,67103352950438941372235908),(1506,105565801316527),(1507,119687567288493311217205314),(1508,8389304373),(1509,1148555359906676908),(1510,8120885333),(1511,8117526774614708363397),(1512,454914145603985428),(1513,3557138452),(1514,8302025743848535761041),(1515,140203236565158),(1516,57181383073840),(1517,8302034738402198470798),(1518,8707876633667238756512),(1519,8120827974),(1520,140202833838225),(1521,53330676531248),(1522,9187491977934352736390),(1523,1148519072196460567),(1524,468429893160902701),(1525,572013783833829438),(1526,262474420603564631530274086916),(1527,122060287959238),(1528,20771337592410081520240230993746149422),(1529,57178161807365),(1530,91263827615764),(1531,122603935899713),(1532,68726725238869),(1533,17114808545),(1534,17114710238),(1535,17114710241),(1536,1139548160047980757),(1537,126457663250599),(1538,574473396463276071850569334837),(1539,69827377856572),(1540,17114652897),(1541,55529364168754),(1542,794644),(1543,17114833127),(1544,9335115465172194959549),(1545,495453140528382039),(1546,46733808074805),(1547,57181383442437),(1548,6778708053),(1549,15089733919010300411908),(1550,1639370194458026028),(1551,12953493654),(1552,1324115471896969222),(1553,7084364967106554347584),(1554,468422195505561607),(1555,9335079442971306164405),(1556,110016861721360227189096492),(1557,68726724984891),(1558,810717210481524788),(1559,35737684967444),(1560,55529699713044),(1561,57180443672583),(1562,59930363428909),(1563,1139548710005153988),(1564,129757876101316),(1565,1035951067718557792),(1566,104465954029703),(1567,69827377356839),(1568,68726724984883),(1569,8191165085937522180148),(1570,1135026966690889852),(1571,1035947774888738918),(1572,15101075637),(1573,981897982156111924),(1574,17114579116),(1575,563009333223759925),(1576,123314344715804304164298818),(1577,1148557009844871288),(1578,906210194384796718875747663942),(1579,311992929976338372197068931138),(1580,29140413743109),(1581,1148540514217754688),(1582,101167016542374),(1583,2832539043357571183385018042808531470709874720),(1584,8265010639265697071200),(1585,123155436830816),(1586,1842018981268070406),(1587,32039855016569794759639046),(1588,1013431976714690720),(1589,572024227247915055),(1590,2576121063724932449364843182899244),(1591,140204712779965),(1592,8389484629),(1593,136349576364152),(1594,614085964017483046235933417537),(1595,1062977070912258223),(1596,9150598490336890331256),(1597,1117016417612955768),(1598,123709823770784),(1599,1148555359436939483),(1600,140204444541157),(1601,121510263562372),(1602,122602459422802),(1603,70126147164364328347664516),(1604,9335065932723052249140),(1605,17614380564840007066381478429936730116),(1606,896317492863058052),(1607,138548599619708),(1608,1013426478418272388),(1609,127005539819670),(1610,121504424476780),(1611,9298185902040080334868),(1612,10804707348),(1613,1139536612759666865),(1614,9335169517714511872120),(1615,9150661540731674001528),(1616,114905944997956),(1617,139102986404014),(1618,544994935452770357),(1619,140200551760044),(1620,14831853662),(1621,74961702841849758124449952),(1622,8560329705972452130982),(1623,1044962118687047830),(1624,9335169459981829005399),(1625,869298094524989612),(1626,74961887345324787648790624),(1627,57181114777617),(1628,1013430876330582176),(1629,136904834859108),(1630,59380540940341),(1631,9408979025751919280321),(1632,76472970819352132979196085),(1633,1139547607807819828),(1634,6509723665),(1635,1121519466880598209),(1636,13355515972),(1637,16711999681),(1638,1076464776895651990),(1639,32038969460250520578064390),(1640,140204712665272),(1641,8301967182757513871510),(1642,1139536612424007852),(1643,9334921800490532847776),(1644,1026943868463816800),(1645,9335083933370082041876),(1646,869295895099048102),(1647,139103590424757),(1648,1139541563179245741),(1649,122106193731489567393284128),(1650,71335183083413068291997728),(1651,5152358504997339306755732316078112),(1652,1148557009845059704),(1653,8707908163813708005556),(1654,8707908163813707776177),(1655,1044962122311090348),(1656,1139548710005170348),(1657,6510092308),(1658,9408875428115539132518),(1659,864796144500637868),(1660,138001461330070),(1661,1144040757646008425),(1662,116562259910788),(1663,1139534415481471136),(1664,1143997328278978686),(1665,1035926878462746676),(1666,124809201172684),(1667,139103456428220),(1668,125356406022196),(1669,47830903455763),(1670,76472860098353094178799649),(1671,1819512527936528430),(1672,136904298897601),(1673,9335061413728785006625),(1674,9187289249422479196212),(1675,8117540287062857785477),(1676,54432134520902),(1677,32039744250527062904127520),(1678,1139516821281579151),(1679,1148557008703332384),(1680,68916889267328125742186644),(1681,71334740861516989100040337),(1682,544994935318159380),(1683,9335065932723455115348),(1685,76775571258671361665515536),(1686,9371815287535084249141),(1687,628950011636358267001258041397),(1688,5172640922156961785695998066409536),(1690,7010591508204513697879),(1691,71335183677961896854233301),(1692,136903694753973),(1693,869299194305052725),(1694,626466576952114658962836217909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756143,get4 s2756143 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756143 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72c67389cd18bd 0x296438380f11336 0x11645ce85df13d6 0x131c53b85f093d7) (w 0x4f42ba85130b52 0x10b417c82f30dfa 0x29de22c83df05aa 0x119417980650705)) (q (w 0x334a1c1c3ed07de 0x15ec1c180ab051e 0x17c42ab86d30726 0x16ac1d083b11782) (w 0x305a1c1c15f08b2 0x25543ba43ed8a4e 0x15ec2c7852b07df 0xf7c16a87a90726))) (q (q (w 0x3c429489cd0b56 0x2e742ef87bb1336 0x174c2a887b909a2 0x116453887d304ba) (w 0x317e4b18ca29783 0x2eda651c28d15a5 0x31a669c45508ba 0x155c6904ce781de)) (q (w 0xbc23d2c6ab0f4a 0x332178c459156a 0x20607480e70102 0x1ed2073c07d014d) (w 0x2540874d2180da 0x34ce07888549a53 0x34fe0f785ef0b69 0x1f4c59d85a915f1)))) (q (q (q (w 0x14c42a88a7111a6 0x25468980c895f3 0x344e10885be9677 0xbc26a0c6db0dad) (w 0x2a942fa85570b56 0xace22c82b31a87 0x296c6a2c5ab1645 0x79c0528aa50bea)) (q (w 0xe4c64284ba9a8f 0x116456e87a50742 0xe4c5464add881a 0x351a3d2c4590f4a) (w 0x273456e4a8d88b2 0x16ec65d812115bb 0x14c459a4121881a 0x17d42708d44990b))) (q (q (w 0x2c8a270c459154a 0x11643d4871b161e 0xb645f489d88e37 0x4744118c0b1666) (w 0x266a587c4c90a46 0xe4c6084b23973a 0x351642482909977 0xa064a282811531)) (q (w 0x159c3e88ce1134d 0x2ccc5cc85330a8e 0x1bec08e85b709e6 0x2ccc59b86fc9667) (w 0xa061408a550ba2 0x2cce5698b7b194d 0x2c9e14c8b271731 0x274c24c84910c71))))) (q (q (q (q (w 0x302a59bca55164e 0x31bc3e84ca78486 0x136c1d88547188e 0x4740e185a31736) (w 0x29542678529194e 0x261c612861e89b7 0x16940e281c7003e 0x1ac60586f303be)) (q (w 0x136a5cdc525023a 0x136e1408b37181e 0x1d4c3b080f91a3d 0xa061408b3709b6) (w 0x311a24cc49919e9 0xa6c22a8a270526 0x1744372849908ee 0x10cc0bc429394aa))) (q (q (w 0x159c5cc41798526 0xa0459381788527 0x1aac4ac863882f3 0x1b8c4f184130522) (w 0xf8c52a828102f2 0x15a458741798b6e 0x1e245cc85a50752 0x1c1c6978d2c8503)) (q (w 0xca460d8b0e8867 0xa041a482df08e2 0x1d5465a8b7d0ede 0x334c3af80d906ba) (w 0x1c443ab8cd9142a 0x5e42db85df10ae 0xc35d428183aa 0xa2c1368977102e)))) (q (q (q (w 0x1d8224cc46d0f12 0x1dac24c84db81b2 0x5e414087530df6 0x854104449983aa) (w 0x4cc055828b04da 0x16dc47f87970f12 0x11b4294829d03aa 0xa043a9876b09b6)) (q (w 0xa060bc81d50932 0xa2e38388d70ddd 0x56424cc1b70045 0x2634049836689b7) (w 0x32406384ab1766 0x11b41d68ac501e6 0xd9e0bc82810516 0x242c50ac08910f5))) (q (q (w 0xd9c37086f918c2 0x12b21b3c2810bbe 0x2282223c38b088e 0xe1c450c98d0ce6) (w 0x1b9c513c4ab1766 0x3fc36c846d0362 0x247c3ba4b0f8dde 0x61c0db856f1732)) (q (w 0x1b1c5ce869d1336 0xe3c21884370cae 0x2b2c25584a9070e 0x247e07c84470efe) (w 0x32406380930719 0x11ac233899b8652 0x1dfc07c8447123e 0x2b2c513491f9596)))))) (q (q (q (q (q (w 0xeb40d880ff08da 0xd9c587891f08da 0x228248fc1790502 0x3e45d984ab16d2) (w 0x338a450c46d0362 0x31c057874b134a 0x33643ab87110192 0x247c3af80f1142e)) (q (w 0x19221b3c17906ce 0x1b8c2ef8a11142a 0x247e68782ac8c93 0x19cc5918987030e) (w 0x12a44c683870862 0x3e40d88bb30956 0x1dac23686490df6 0x1d4c3b187150dc6))) (q (q (w 0x5e60bc828106ce 0xa0614589450dad 0x29543df8c5b08ed 0x316c14d8d308517) (w 0x29542e8828b08aa 0x346a145c1d5128a 0xd9e12182ad034e 0x247a23bc9a50191)) (q (w 0x18f423b4649930e 0x3282324c1b10c92 0xb543d48c1105f2 0x2ce422f877519f6) (w 0x16ac2e9825f04ba 0x1ee453887d30b52 0x154426885df0f76 0x2a6463786d28f77)))) (q (q (q (w 0x11542a887d11672 0xa043dd843308ba 0xa2c66f87068503 0x3b404042818502) (w 0xe141bb83730956 0x27cc3cb40819822 0x1ea404086fd11fe 0x2efc0ea895f1672)) (q (w 0x174c2ea85ab0aa2 0x1714301826d0fa6 0x206140846d14e2 0xb542ca87211941) (w 0x97c59c845f1236 0x16a43e9855104ba 0xa2e53885d50b56 0x16540db838f0d5d))) (q (q (w 0x2c8c07984ab070a 0x159c040828b0dae 0x154453885c50bfe 0x8a040c28108da) (w 0x202011c0710302 0x206140846d1952 0x16a412f825d0cc9 0xa062a88a710fa6)) (q (w 0x202145c46d113d 0x33e2040c1790a52 0x6942ca43778266 0x10ce25582ad070a) (w 0x1eee2ff856701fe 0xb5429483ef08da 0x1ee40ea8b3912be 0x29c42e285ab0aa2))))) (q (q (q (q (w 0xf7a1f7c7d30466 0x34aa3dfc96f03d6 0x15ec15681a5035e 0x2c8c07c87bf0f52) (w 0x16ac3dc85510dde 0x1f4c1198a710ba6 0x17142a887ba91ff 0x11b43e9823314e2)) (q (w 0x1b321f7c3ef11fe 0x1cb468d47bb8c1a 0x16543dd85770efe 0x69c1368465070a) (w 0xaa425484ad034a 0x17bc07c8233055a 0x10c422e84550aa2 0x3e41b347bb87de))) (q (q (w 0x1eec3e8877f0e5a 0xfbc218883b0aa2 0x6941368b0a86cf 0x312c2bb82ad0552) (w 0x1eee11985510dde 0x15e415487810865 0x8cc2a886cd102a 0x1e062bd88148867)) (q (w 0xab40d2885b0b29 0x1eec219878110b7 0x117422a84310aa2 0x10ce1f783670466) (w 0x12b4233838b0fa9 0x216c12382370952 0x61c2bd872d0efe 0xf5c1ae812702ca)))) (q (q (q (w 0x16a42d686cd0dde 0x10cc4948b050fa2 0x1154218855101f2 0x20ec1b383ef08ba) (w 0x5e404083ef0862 0x16dc1b788308103 0x334a11bc08102f2 0x15443dc87d118de)) (q (w 0x5921b3c08102f2 0xb544aa436f836e 0x1d5461d882c87df 0x16ac04081d51672) (w 0x21aa219c17914e2 0x1efc3d4857b171e 0x174c21986e1102a 0x5e42a88a710b56))) (q (q (w 0x8cc04082370df2 0x1c444ed8d1a8867 0x1b8407882330eae 0xe5c26d47818df2) (w 0xab407680f50d72 0x20542bd8b8f00ca 0x10cc22e8cd30f02 0x1be40bc85510466)) (q (w 0x2041b3875f046e 0x13f42d181428867 0x15cc3aa82f9172e 0x50e1568b8f0ace) (w 0xc5c13782710d81 0xbe430080450632 0x14ac2ca87550ace 0x5940b38b87037a))))))) (q (q (q (q (q (q (w 0x1ae41cb806109b6 0x90c0a180ed01ea 0xd743ab87110aa2 0x9b4631820a8287) (w 0x1ae41cb84988d83 0x1b0415580ed01ea 0x2e3c0a2813300ca 0x4ac09381650af6)) (q (w 0x50c37083d7022a 0x171422e8cd30a52 0x2c143e985a90b5a 0xd9c3af84331252) (w 0x154404082370df2 0x4fc101406582f2 0x3d60ab865e8103 0x77a0a1c49b00c9))) (q (q (w 0x12aa0abc0d301a2 0xeb43bf417996d2 0xd9e02f84da846f 0xab20bcc46d02f1) (w 0x17fa123c2470356 0x184c33344338ada 0x136e09a856e8933 0x119c21bc4370951)) (q (w 0x13ec35284da8adb 0xeac1f2862309ee 0x197e00a82d089b7 0x1e5a3c0c0ed057d) (w 0x272c68747bb8156 0x1dfc5ab876c9063 0x14e45cc876c90b7 0x195c0c88a6091ff)))) (q (q (q (w 0x247e47f8b9912a2 0x33924a2c1a50b31 0x1ee449484310466 0x188a4afc5510ba2) (w 0x13da4e5c099011a 0x2e5a1f2c5a107ca 0x4432f49f38ace 0x26764ce86fe8cbf)) (q (w 0xf961f28b2109f5 0x312a508c0b31a01 0x2545fa4a2788aa 0x2a6604a8c2e94c3) (w 0x1ea2585cd410df5 0x1ea422f4b0f98fa 0x2fca15ac25f056a 0x19a41c882e5035e))) (q (q (w 0xd0432b86770d02 0x11c4590c3170632 0x26942654b2788e6 0x3c406482a9055a) (w 0x2694685861e8997 0xab41378987166f 0x13125abc0f10552 0x1b6c4bb4b699236)) (q (w 0x2da212bc25716d2 0x95c2fa85d51a7a 0x14a422c85b71616 0x154415a425780ca) (w 0x174c2d585a90fa6 0x1b5a15ac45914e2 0x29c42d582b5105a 0x14a4032845904ae))))) (q (q (q (q (w 0x165c0778b88905b 0x2241c285670192 0x29dc17c83191732 0x14cc09786fb0706) (w 0x11645ce8b230b6e 0x25de2948065105a 0x29c42d583ef0f7d 0x20b44bb85510fa6)) (q (w 0x20b6294806508b2 0x20b437e82b504ad 0x9744f6425780ca 0x1bf462f81b504ae) (w 0x95e0328459105a 0x16841d48a5f1641 0xbe418c8b270f12 0x1b6c3d387150ec6))) (q (q (w 0x204a15ac1430596 0xb7c1538c2d04de 0x253c3a5842d034a 0x1c8437184c51722) (w 0x177c15a86d90dce 0x14a412b81430b6e 0x1d8215ac23300ca 0x1eea38ac6e50db6)) (q (w 0xbe41c9880f164e 0xb2c36d87630c72 0x65462e47a78286 0x2b2c3d384c502ca) (w 0x16b42ea85d30e56 0x1ed42fa85570ab2 0x14cc38a82b5154a 0x16dc14e821508b2)))) (q (q (q (w 0xad6294806504ae 0x132a262c17b08bd 0xfbc38c876d1866 0x16ac26283ef85aa) (w 0x29c44d982330b52 0x116415a85510fa6 0xad612b852900ca 0x297c40986231495)) (q (w 0x254447f874b05be 0x1c561a084c90ede 0x31c17280af0931 0xd0438a80f10fce) (w 0xbe45c889550632 0x10b224cc2cb1596 0xfa41c68c8b18a2 0x31c03b847308e2))) (q (q (w 0x1f9c0c380c90c92 0x1db43b08b2301e2 0x50c4f584990e32 0xad412b829d08b2) (w 0x1efa0a1c52900ca 0x2f0411985ab07de 0x50c2a887d314e2 0x11642948257056a)) (q (w 0xe34336414380ca 0x3c43f380c705ca 0xad64d28d0e84af 0x2e8a1f7c0b90415) (w 0x338467b44998756 0x11dc31f46498aee 0x18fe06c814288ef 0x4bc37d838314ed)))))) (q (q (q (q (q (w 0x19422c8b9d1646 0x18f426543838c7e 0x165c3fd84c08997 0x3445a839306f2) (w 0x17c45d8823314b6 0x33c44f48b790a22 0x4f42ba845907c6 0xa5407081a28a23)) (q (w 0x68a070c13d1926 0xaa4136820b01ba 0x3c426540dd81da 0x37407084c08997) (w 0x17d42c5858d0466 0x37609e85750be2 0x18c15681a50345 0x8cc09e80f1052a))) (q (q (w 0x16ac1ef8a85139e 0x15d428880dd0b52 0x50c5ce83e31646 0x19422c83830396) (w 0x79c52b40638c7e 0xc2416740dd8396 0x341c2e985570a26 0x4f406e85f50bf2)) (q (w 0x28c0528b230aea 0x18fc22c814300c6 0x4fc1f7406380ca 0x3860af8b2281bb) (w 0x13ba031c52900c5 0x154463b415f85da 0x50c40a84cd0a56 0x57a0a1c63f00c6)))) (q (q (q (w 0x50c3e9415f8256 0x18e031806508b2 0x2cea032ca5519d1 0x215c3ad86f90422) (w 0xe3c3f1414380c6 0x29e435680f30dde 0x1b5c1088285123a 0x18c0a186eb0dc2)) (q (w 0x68e1c583188287 0x289a0f3cd330285 0x38e52a822301c6 0x24c1c684370651) (w 0xe1c1c580c90447 0x11b4184c4ab018e 0x1b6437380e30dde 0x50c0f386e101fe))) (q (q (w 0x18c36d876681c7 0x1b6c09041438a42 0x48607181430a42 0x4843b085270db5) (w 0x343456e412181c6 0x48437586e5081a 0xa8a071c06301c6 0x305c34f412180c6)) (q (w 0x3cc65883088287 0x18c3ad87250eee 0x2c8c429819883cf 0xf4c1e58d3e8547) (w 0x83c5c581cb0546 0x79c22684cf01e2 0xe1440741e781c6 0x146c06380ab0632))))) (q (q (q (q (w 0x3c40e58b9d01c2 0x2e74097870305f2 0x38c29981e708b2 0x38603187710ece) (w 0x103446f8a8d0f49 0x3860f380e301c2 0x265459140e381b2 0x72c06380ab1926)) (q (w 0x48407c878508da 0x38c03188d70e06 0x38e031875b01c2 0x2282090c1d501b1) (w 0x362097c7770e4a 0x384071852f1172 0x38c1ca80e081c7 0x72c4298c9283cf))) (q (q (w 0x1c0c07884591646 0x79c07080d900c6 0x9743db42a381c6 0x126c07080d90546) (w 0x18c0f380e308b2 0x142c42281648547 0x16a42eb85d913d2 0xa1c2b88a750c16)) (q (w 0x1dec12589ba8613 0xe0e14c86ff10b6 0x1dfa1cac77f12a6 0x47403543838706) (w 0xc24295806b8ec6 0xc263bf876d0706 0x1b9c1c1c20f11c1 0xfbe08e88368797)))) (q (q (q (w 0x1ce41f78c810ec5 0x1dfc29d8ae50812 0xe521e5c7490796 0x1b9a1cac749017a) (w 0x1ddc29483950612 0x1fa2184c76d0796 0x13dc27c82f30266 0x120c28e853b0a72)) (q (w 0xf2e05e8748872b 0x1dea21bc0a51281 0x49c40c8a3104c2 0x14f44a9894d0dfe) (w 0x14744848208889b 0x1dec53486ff050e 0x14ec29c853d0a6e 0x1dfc66886fe8a23))) (q (q (w 0x18fe28a895e8aeb 0x18fc27c813314c1 0x1b9c288857501fe 0x1dfc29d8539089a) (w 0x144629b8ca4889b 0x1b9c0e58161040d 0xf2c22687630a22 0xc241ca87570a72)) (q (w 0x1d8a0b0c7490efe 0x1f6c39c83ef11a6 0x160c3e843958a76 0x1b9a1e5c8b912ae) (w 0x5843bb839514a2 0x1a0a0b0c77f0e92 0xe5600a8011002e 0x212c28a853100d5)))))))) (q (q (q (q (q (q (q (w 0x1b9c37f881d0e72 0x2d921f7c20f0422 0x1ed2226c77b0892 0x1d8a288c2330862) (w 0x12b41898a071252 0x13dc2e885370a22 0x1ddc29d85390a3a 0x1dfc1f7844d0466)) (q (w 0x144618481610e92 0x230c3b1806d1251 0x14dc37f820d0dce 0x1d8a2bac77f0ba2) (w 0x10c41898a71140e 0x25ec23284a90956 0x14442ba82a904da 0x14e429b851d09ee))) (q (q (w 0x1ddc22685d10a76 0xc243a4877f07de 0x125c4ce43ef82c2 0x1dfc22683ef01fe) (w 0xe7c39c43ef8e92 0x2eac1fe80ab080e 0x16ac28f84f705e6 0x83447687770dce)) (q (w 0x120c29d85390422 0x540088682889b 0x2eec58d8b4108b6 0x1446241897b0ba2) (w 0x4cc5d585b31659 0x147427b84f905e6 0x14ec29c840b0eee 0xa5c28845758eae)))) (q (q (q (w 0x120c406897b06f6 0x2ca43bb45119276 0x160e29d8539041e 0x1dec2c18a690dcd) (w 0x15d449d82f30a22 0x113437f853d0a6e 0x101c1fe444d8eae 0x2f42264511875e)) (q (w 0x1dfc3a4816107de 0x40411741618612 0x14e428f84f88203 0xb6c4d843098a76) (w 0x6d44a1859487df 0x296c62f8ad9177e 0x26845d6845905e2 0xfbc39c83af080e))) (q (q (w 0x32ec3d442f189a2 0x101c5d686ab09c2 0x204439c43ef8aa2 0xbc43b183ef089b) (w 0xfbe46c80ed0a2a 0x204439c84590501 0x1d8c29182f08503 0x236407683ef0502)) (q (w 0x3a468e80028503 0x3bc35f8485050a 0x32406280ed0156 0xa0410686e7012a) (w 0xa0622c844c8007 0x25c5b842f181da 0x1bfc08286bf07df 0x101c3bb87390006))))) (q (q (q (q (w 0x1d2417884bb0816 0x3c414042f18726 0x102c3bb80030dfe 0x1d24178891518d2) (w 0xa0605e88fa8007 0x1db2178c57312c9 0x1444179830509ee 0x14e4417844f0e72)) (q (w 0x1136294877b0a76 0x12ec05e892508c5 0x102c19a832b0726 0x584001844d0eee) (w 0x114451540038e92 0x1a0c55a82e905da 0x24942888af114da 0x1dea226c40b075e))) (q (q (w 0x21d410544e198e2 0x113427087388aeb 0x2792226c40b1776 0x141427684e18a52) (w 0x82c09984ff0eda 0x100c1ff82f30b66 0x249227fc53b0a72 0xa7c0a44505817a)) (q (w 0x82c37f81330a52 0xa7e13681cb09be 0x11d413986630d1d 0xc9c0a981550646) (w 0x14f429b8a6902a7 0x1b9c05e829e82ab 0x25a42f28a4f02aa 0x1d2429c853d0a6e)))) (q (q (q (w 0x11343bb877b02c2 0x556001849b0e92 0xe52191c30f0809 0x2c8a193c45308b6) (w 0x1804136820b027a 0x11360e585390a7a 0x1db418481330ae9 0x72c29c853d089a)) (q (w 0x812184c327017a 0x1d8c10a8551177e 0x1b9c2db85371a4a 0x8dc1368153053a) (w 0x1b9c04a80bd0c02 0x17ec29c853d0612 0xc9c3a481610936 0xe520a9c00302aa))) (q (q (w 0xc262d583b506a2 0xc241a8c9e107f9 0x12ec2dd83850a2a 0xc9c0a987770816) (w 0x12143a4800302aa 0x2f410240038e92 0x14e429e860104da 0x556055882682a7)) (q (w 0x14ac5aa8cf10b69 0x14a427b876d099a 0xc260e5853b0a72 0x66410385c11631) (w 0xc9e0e5820f0812 0xbcc2028465046d 0xebc19387770612 0x28a427f43098bf6)))))) (q (q (q (q (q (w 0xffc20185af05e6 0x8dc300846504da 0x14f43bb84150a52 0x2d1418485fb0a72) (w 0x1d243ab8001017a 0x72c10781528613 0x25a414f89ba82a7 0x1dec05e81530eee)) (q (w 0x54e3a485390612 0xa7e29d85391651 0x8dc18c84a110a9 0x1052184c5290bf6) (w 0xc9e2018405075e 0x119405e830905e6 0x1d5c2fd85b7046e 0x1d2400181530dce))) (q (q (w 0x10244eb423782c2 0x18543734309875e 0x844431439581e6 0xc241ca8738889b) (w 0x201c1e243098eee 0x13fe2188233072b 0x224c37386150e71 0x14ee1d68465017a)) (q (w 0x6cc1be837114c5 0x7e40278c030d06 0x113410481d303a2 0x1bfc05e8211050a) (w 0x3b407e80ff0d7e 0x7e63bb83090a76 0xc2629c851b0f65 0x7e229dc46517dd)))) (q (q (q (w 0xc3ab8153046e 0x34620a9c74902c2 0x246a0b0ca5f06c2 0x23d4486895b04aa) (w 0x8de355873c83f3 0x1d343f580db1635 0x114c25f82370596 0xb6c28c8a06846f)) (q (w 0x17c42c585ba8a7b 0x12ec11b85d308a6 0xbd4645423788a6 0x32404580930632) (w 0x1c2453887350e5e 0x105c16580630e72 0x15d61c284530ba6 0x1fac06d89e10805))) (q (q (w 0x1aac53887310e5e 0x8dc2ba83850ba6 0x114c25d84bf01da 0x8de076881081b7) (w 0x36e22984bf01b6 0x15d637a80630ded 0x160e0638a450631 0x16be2918a710e89)) (q (w 0x17c07480ab0189 0xa2406480ef0d6e 0x60c0b28263020e 0x17d42f8842f044a) (w 0x1cc436f83b1012a 0x2e4a131c4530ba6 0x1b7404a80c901da 0x16dc229826300c6))))) (q (q (q (q (w 0x23ac265874084c7 0x18c38487390466 0x15d42e984530bea 0x174c229826306da) (w 0x22449a83de8513 0x114c2d783b10192 0x3c426083850ba6 0x8bc35b45af88a6)) (q (w 0x17d411985af020a 0x1cc42e9845301e2 0x98c1b685750512 0x300a131c4530ba6) (w 0x72c40a820b1926 0x101442a86dd0bea 0xa26154826d017a 0xa2614482330be9))) (q (q (w 0x1bd41b688550db9 0xe7435a42898512 0xa2407680ef0982 0xcd413183b5080e) (w 0x98e06d84530ba6 0x8140cd8bdb0429 0x82a144c2950416 0x6a40b245af809e)) (q (w 0x97c53d41a984fe 0x17c0d98cd68b83 0x1e6c3ce820a8c2b 0x124187861500ce) (w 0xa1405e80e9080a 0x1fac1da83350196 0x41c23d84530982 0x1b7416586de8c2b)))) (q (q (q (w 0x1a7e23e87c08c7f 0x114c1de847f1725 0x98e23f82628d7f 0x1854108874d0d7e) (w 0x38230ac10711b2 0x2364108873d14e2 0xdb406c82cb020e 0x98c30a85d308a6)) (q (w 0x20aa131c6150596 0xaf40d2862f17da 0x2f4c39b82850466 0x25406c81df03ba) (w 0x1ce438481d5023a 0xb021b6c0630a4a 0x18c3754615841a 0x236235fc6dd1a2a))) (q (q (w 0xdb436dc73d0422 0x36435f80e10e6a 0x38614e849b0c2a 0x349c49485511975) (w 0xdb60708a7101c2 0x974093827f0575 0xdb215dca0d041a 0x1ea21b6c0e11802)) (q (w 0x246422f82b117ba 0x98c12f89630bda 0x116415d85ad0b52 0x117e22c87d30b56) (w 0x22f22f6cc9b0579 0x25542f682d50bde 0x1b6c28f8095050a 0x36435f845f0e6e))))))) (q (q (q (q (q (q (w 0xdb414e849b0576 0x2a2070c10701c2 0x12c439882bb9776 0x18546138cc108b2) (w 0xdb6070820d19be 0x1b7408e8525028d 0x2a9222fc73d0e6a 0x4cc22f8bad14b6)) (q (w 0x2dc329820704be 0x74c007836d11aa 0x1d342928d2888bf 0x1d1422c8d110963) (w 0x38422f86df0e62 0x289413f445f86da 0x81c10485ad055e 0x2f40a3813311b2))) (q (q (w 0x235408e873d0a4a 0x38439887350dba 0x29c4b042af86da 0x17b61d784071342) (w 0x12c636f84b10e89 0xabc22c8d110bda 0xabe1b680e108be 0x116425884070565)) (q (w 0x120463442b38422 0xfcc0c4814a88bf 0x1074349861d023a 0x71426e8349012a) (w 0x34945de8bd30b46 0x1cf404a8525023a 0x84415987350dba 0xdb400185df055e)))) (q (q (q (w 0xa1447d42af81c2 0x3b407780ab0d6a 0x349c04a80c9018a 0xc940d487368567) (w 0x168c0628ccf0156 0x258c3d58095030e 0x17e42ea823304be 0x2cc42ae85f1177e)) (q (w 0x14a41598b5108be 0x6a636e870904c6 0x1cf412fc21111a9 0xc39881a90567) (w 0xe15780e106da 0x12042888bbb1619 0xebc20389a10e36 0x3240768c688353))) (q (q (w 0x1b7c04a848908b2 0x131220ec2630352 0x17c455285a90b56 0x10743d488f70aba) (w 0xabc00184590352 0xe070826306da 0x281a070c501099d 0x1df430041a985b6)) (q (w 0xdb61bd8594855f 0x22404e89dd0dbd 0x21ec160441d8596 0xc20e820d19be) (w 0xac450f81b28583 0xc20e80c88367 0x55e0ab87f68563 0xb542d289ad12dd))))) (q (q (q (q (w 0xaf411987ef03b6 0x55c08a88090366 0xb2c07786b701da 0x3bc35b88c5050a) (w 0xb2c16086df083a 0x1d120abc2b10006 0xb0436f8d250aa2 0xb2c0ab841d0a8e)) (q (w 0x3bc35b41578006 0x55c3a68211118a 0x55e00182cb0562 0xc0d9c09716c1) (w 0xac60ab825f0d86 0x424160c4850981 0x97c158826318f2 0xa14140441d82ae))) (q (q (w 0x42420e8c9d0503 0xac60ab825f0562 0x3b407782810d75 0xaea140c0970192) (w 0xc1de820d1982 0x2f4443742bb82ae 0xa0420ec0971136 0x55c00184810576)) (q (w 0x2a420e42bb8862 0x116c15d8639002e 0xc1de82630862 0x12140838b1c8153) (w 0x55c00180a91352 0x1aec1cd82c08577 0x18e406480ed01de 0x2a404b82630576)))) (q (q (q (w 0xaec14081570006 0x258a054c00302ae 0x39401c87ad0512 0x12140838285017a) (w 0x337c0ab825f04c6 0x23ec35640398152 0x41c14280bd01de 0x25c0ab8c890192)) (q (w 0xc0548cdf0072 0x52401d89848153 0x8cc15e81a5018a 0xf142d283a703b6) (w 0xa143fb811b155a 0xb2c01c80970862 0x14a443d80a90006 0xe00182b1012e))) (q (q (w 0xe647b82cb1661 0x36a054c3991895 0xfe4188426388f6 0xa260d585fc8503) (w 0x120c4bd42b181fe 0x1334296850a8577 0x231c0278bd68623 0x107622b83d887f3)) (q (w 0x2fc218fc31f018d 0xff222fc881136a 0x12c620585bb0a06 0x13b2262c00b0ded) (w 0x159c5af44dd8a5a 0x2640ee45019516 0x24b41b585a509b6 0x254409b88cd07e2)))))) (q (q (q (q (q (w 0x13242fd8709023a 0x77639a82f90a32 0xa64245829b11e5 0x77436e81cb041e) (w 0x2a4c67c41dd89e6 0x774055829911e2 0x302439b41dd8e6a 0x14bc45741dd83ba)) (q (w 0x182a1f8c73707c6 0x31c0558cf90526 0xa6468986f501fe 0x103c1f889510266) (w 0xf8c39a81dd0e66 0xe2c264814283bb 0x31c05685190956 0x1ce438480ff08da))) (q (q (w 0x1bd40ee87410e6a 0xf8c24d840f1a26 0xfc61428d348287 0xac43f1838710e1) (w 0x1cfc23680ff0b8e 0xac639b81d501b2 0xac436e820f1201 0x126c20787370e82)) (q (w 0x344c37a42b187c6 0x126c20781430562 0x8ba0a1c1dd07c6 0x1f642cc422f81f6) (w 0x6940d786b5073a 0x14bc2e3811d0296 0xe0c36e80d90e7e 0x7743a08ccb0dea)))) (q (q (q (w 0x1cd429381430e66 0x25412881de83bb 0x1b721c1c11d0563 0x1cfc39a83831892) (w 0xf8c0a1873302ae 0x151c149859482af 0x6bc35a839d197a 0x149c08e814b034a)) (q (w 0x2ac04488268527 0x3c426dc0c70192 0x1bd414986dd041e 0x1cd40ee873702ae) (w 0x13c20a1c1430e66 0x76c08a859f0fb2 0x2d1a0abc24503be 0x18c39941dd812a))) (q (q (w 0x342418d42938596 0x18fa2aec6dd10de 0x13a22f6c6df00c6 0x17be29884ed159a) (w 0x464322816d0289 0x5b62a887e48233 0x20321a1c3470685 0x10c42f545fd8906)) (q (w 0x185616a84d707c2 0x24a2322c01f17d9 0xe9c1e246bb8ba2 0xc62048c0910d7f) (w 0x15dc19146db8a3a 0x1c56306860f0b56 0xf1238cc371061d 0x2743fc471b90fe))))) (q (q (q (q (w 0x1cbe08389128e57 0x12fa3b6c34f097d 0x2f4596479b88a2 0x1e9665c88b48f3b) (w 0x1e9e047809b0c3d 0x2b6a3d5c40907b9 0xf623d6c1cb10fa 0x58c1f547b5880e)) (q (w 0x11ec57647b78752 0x1f461ce8bd48f77 0x94c0d68c350bc9 0x254c0258922835b) (w 0x302a025c1cb041a 0x151c3f247d9900a 0x1fde5e384a88fc7 0x79407988df0ebd))) (q (q (w 0x1fec0aa80c68ff7 0x5563c281e503d6 0x1e1c2da85c51461 0x49c38380e3099e) (w 0x1a5419e828f050a 0x22240f787d7079e 0x1d7c27981cb041e 0x38e2048751081a)) (q (w 0x1a5409f8a11040d 0x28c05281e903c6 0x83c0e581ee83c7 0x38e071877503c6) (w 0x78e1c584450959 0x1dd21e7c30505e1 0x5fc5b644cf96ee 0x2e2a0bac15902ea)))) (q (q (q (w 0x1e14377815501c6 0x2e541ee40e38e82 0x344c699870682ab 0xd468b47fb881a) (w 0x203e2908954900f 0x1fec40cc8570ebd 0x20b610888d28ff7 0x1e12417c5311081)) (q (w 0xebc3d547fb8ff6 0x2d605a89b6906f 0xebc01a80310f55 0x1d043fd80e28f57) (w 0x1ea420e86cc81c7 0x10761d7848108f6 0x1c1c0a5827f056d 0x45406480ed01e2))) (q (q (w 0x49c0f481eb0a52 0x1bba0f5c0e30112 0x30343af42b784a2 0x1e1c12187070006) (w 0x7ac37781df056e 0x1ea20f5c089022a 0x2934200842306f2 0xd405a42b7875e)) (q (w 0x1d040f583af07ba 0xdec1bf8402816b 0x1b1c1cb858e8ff7 0xc5433a84a4872f) (w 0x16c020806e8ceb 0x5640db81a11786 0x1fec51185810846 0x1b1c33a83850b1e))))))))) (q (q (q (q (q (q (q (q (w 0x139c16a8ae10c52 0x38c0aa85290862 0xf6c01a80b5056e 0x1d040f583af07ba) (w 0x1d7c20e89248083 0x1063a080b50082 0xebc16a8cc90809 0xdfc1cb40b58e82)) (q (w 0x6842478a228343 0x1d7c16a862909ce 0x1d041738407016a 0x2d607185290082) (w 0x92c37789ef0e0d 0x1e1c2f5823304a2 0xefc21885470aa2 0x6863a080b503d6))) (q (q (w 0xa3a15bc03b018d 0x51c099820b02ea 0x6842748c390b62 0x38c05a8529022a) (w 0x101c079875e816b 0x150a0bac7410082 0xc5c063801f00ee 0x101417980c91706)) (q (w 0x12b4254838b08ca 0x13441d781150e5a 0x145402084070ebe 0x2d427283bf0862) (w 0x1dd40ba81eb0e82 0x10605e80b50a56 0x201c22b84510021 0x5d61f18000816b)))) (q (q (q (w 0x1040ba88570ddd 0x2d424083fe82eb 0x2bba05ac407075e 0x28c36686950902) (w 0xf641ee845708a2 0x101c1d780b50262 0x121452684ce816b 0xb54203876b022a)) (q (w 0x5d43af80b5006a 0x1063a08041017a 0x150205ac3af0f95 0x115c57b413188ca) (w 0x31c076890a82eb 0x45415841a18156 0x1bbc3a880630f0e 0x1d0407181a103d7))) (q (q (w 0x307c0f541a18082 0x10407187410342 0x7ae07880c68343 0x52a1cbc24b0f0d) (w 0x107629282451736 0x7aa267c9ff15f9 0x52c0d384cf015a 0x1c1c292841d0efe)) (q (w 0x1d0403187870342 0x45407180410ea2 0x1e1c2a5824b0e5a 0x1043a8874100c6) (w 0x7ae07181a10e0e 0x9ea20ec0f10555 0x51420e821d031e 0x2bf2267c1150efe))))) (q (q (q (q (w 0x1a4c30e8239043a 0x18c3c3877f0a9a 0x1c1c02087510e82 0x7ae0f580e30342) (w 0x7ac1a483450635 0x68438384cf034e 0x14a439d80e30a52 0x38c0d08707022a)) (q (w 0x18c3c3859f0f9a 0x1c1c02087510e82 0xe5a0f5c0e30342 0x1d440d0870700c6) (w 0x21ac3a080e30082 0x52a10ec1a10e0e 0x249c61243978a52 0x133e33c86170a9a))) (q (q (w 0x249c2d384c91841 0x18ec4d286970a9a 0x14c08a8089099e 0x1ea029c6190c4e) (w 0x14c05683ab0116 0x10c41a585290c7a 0x26d42e58c2b043e 0x6bc0d587e704f6)) (q (w 0xaa40c5872d0efe 0x18c3c3824b01e2 0x68438381eb043a 0x38c3a080410ea2) (w 0x14e0e6891a8083 0x2c0a03dc34105c9 0xb5466d40e38496 0x2c6a0d0c3c7078a)))) (q (q (q (w 0x133426e41cd88f6 0x87624787a883d7 0x5ae0b5816903bd 0x25240fe84b10c1d) (w 0x120c20585ab15f6 0x12b210fcbfb11aa 0x1b5a1e3c44113ee 0x12c6119824b135e)) (q (w 0x108c1b9834f1895 0x13761738ae8899f 0x212a272c4511895 0x38420044e78a62) (w 0x17440fb81fd0b6a 0x102437687db1096 0x284a070c4e7075e 0x25642468c4b08ba))) (q (q (w 0xebc27380e112f6 0x38637685d10812 0x38436f81e70dd9 0x24a20fbcb3f01c3) (w 0x256456a85310c92 0x1bb42e881f70222 0x2adc36e40e181c2 0x1b822a1c0e103ef)) (q (w 0x38431f8543043e 0x32a457c40e18dda 0xa8c07086ef08da 0x38637683e30c7e) (w 0x28b42a1c00d014d 0x100456b8a7f061e 0x1aac42983af0812 0x1b742048ae515d6)))))) (q (q (q (q (q (w 0x1b7c37680f3156e 0x148427d40e181c2 0x2bdc625458f8992 0x169e13189151912) (w 0x169a054c3930151 0xef431f840b046e 0x169e07086e10dda 0x185e05f80b70d51)) (q (w 0x103436f80b51342 0x1b842d386dd0546 0x2d626886ed01c2 0x1b843768c850c7d) (w 0x169e05a86e301c2 0x169c313c40b15d5 0x38437080b50dc6 0x38624284be816b))) (q (q (w 0x2b9405380e714fd 0x1b741d78a39156a 0x1ff405a8431089e 0x1b5c10f86ef0496) (w 0x2a439745a7816a 0x2dbc3564629839a 0x2ac06380ed01de 0x102c2d3c5a70c52)) (q (w 0x1b742278b808c53 0x14c4371821111be 0x219431486df016a 0xe1439086da8c77) (w 0x2d3426046498dca 0x24540ba84e48ceb 0xc5a070c40701c2 0x40c15f44e585fa)))) (q (q (q (w 0x183233cc287037e 0x112447985ad094e 0xa1c47082b904d2 0x177c33c86ad01fa) (w 0x2a2a07ec6e1016a 0x21411644a7925e 0x1b843ed81f6810b 0x1bac10886eb0c52)) (q (w 0x1b3646880b48d8f 0x1b7436386df0dd6 0x1b6e10886ea8d8f 0x162407e867910d9) (w 0x103437086db0b7a 0x1bac68986eb0d8e 0x19e645386dc81fb 0x1132363c567149d))) (q (q (w 0x344c375444d817a 0xa2e224828a8db7 0x1b7c07e86ef016a 0x7dc37586db0812) (w 0x143402787a481fb 0x7de29684cd0622 0x1bac07e863b0dc1 0xb2c46886ec81fb)) (q (w 0xc4424b86de8623 0x8dc15e43118dde 0x18ee22085e70466 0x16641a9817b0a65) (w 0x8dc1cc84c1057a 0x312c2ad863b0dc2 0x16a42e285d70aee 0x31343e08c430c1e))))) (q (q (q (q (w 0x1bbc14e82870622 0x19420bdc0fd0b6e 0x1bbc0bd81bb0622 0xd4e24b86ee82f7) (w 0x5ec2b8831113f1 0x9f43e7417b8dde 0x6d44b18c9a84fb 0x18ee2a98c388623)) (q (w 0xc41ef46db8f52 0x155442e812d0862 0x30e427686ed0a8e 0x133427984d10f5e) (w 0x3cc37040318a56 0x10c41c284ad0e5f 0xfe445a473b8936 0xd4436f47af918e))) (q (q (w 0x114421286dd0016 0x133c1c284b50152 0x1cec37043518a52 0x1e7c3ca435186a2) (w 0x10c41c282e28e77 0x19e6228867885c7 0x2d42e384311379 0xd4407e86d70dd6)) (q (w 0x1b8421886788f2b 0x1cea33cc6e10152 0x1c621bac37506e2 0x312c5898a6515ca) (w 0x1bbc33c86df06ea 0x133c37084b50f2a 0xdd61a886eb069e 0x1b5a267c0ff1371)))) (q (q (q (w 0xd441ba80fd05c6 0x10241d783fc85c7 0xdd62aa8c3886a3 0x19e624784951895) (w 0x203239dc97f09d5 0x31b2249c5770926 0x14ac1e747958362 0x10ce2198602879f)) (q (w 0x31a3e6c0a90975 0x16a3e7c03d0946 0x3dc37648078302 0xb8c25f40f78bda) (w 0xb241e148458986 0x3cc255485b8136 0x74c05b820690c7 0x112462f86ec90cb))) (q (q (w 0x6fc3bc486b8862 0xb5466484008ef3 0x224a436c3af07c2 0x108c5164875817a) (w 0x2ac0448ad707b6 0xebc29880c70192 0x169c37080ff1096 0x21d42db80fd0dae)) (q (w 0x16dc07e883c8b4f 0x21d62328ca8907b 0x120443fc4571895 0x21d621188750dc2) (w 0xf84174861710d9 0x1bac43a86790a52 0x2f41ff45a78b4e 0x169e2d383af0c2f))))))) (q (q (q (q (q (q (w 0x3cc25484650c2d 0xebc21884570dc2 0x1f5412482728c2f 0x180c52781930b9e) (w 0x173e33986610b8e 0x224301cc0d0dc1 0x19861d787cb0b4e 0x326430b83990a89)) (q (w 0x169c33080ab0112 0x151455c86e08a8b 0x169c04486610156 0x150e00985428a8b) (w 0x3cc06180ab0bb9 0x151433c85a70112 0x11ec2408c4a8187 0x30c37085450a0a))) (q (q (w 0x30c20386028187 0x101c44186e08a8b 0x4441df45a78186 0x51c26b885d0dda) (w 0x1ec4a786e5060a 0xc5c5a9849d05aa 0x186415b803d0632 0x1b9c36c8a350cd2)) (q (w 0x1dc04483af077a 0x15142d380c10a6a 0x1bac29484070dc2 0xefa088c0c30812) (w 0x10c430c803d1452 0x1b9c36c84a91416 0x1bac20386e10a52 0x24c08880c30812)))) (q (q (q (w 0x169c06080770112 0xa0c43540c18a8a 0x2c5c33988308223 0x127625181b90556) (w 0xab22a2c6731a1d 0x128c3398545130e 0xe1c24e82710362 0x3042328679067e)) (q (w 0x1b9c06184070dc2 0x33e224ec6d70db2 0x317c2ca85f1033a 0x150437645458aae) (w 0x12740df81110a8a 0x1ab421884a3131a 0x19e423283f7102e 0x101c37083850182))) (q (q (w 0x101c370889f0186 0x218c06084650186 0x101c37080c108ca 0x38439740c18186) (w 0x348437640c381da 0x10c406086ef0892 0x12ec1c289e081c3 0x1bbc20384830a22)) (q (w 0x44607e85290182 0x10c408880e10dc1 0xd4e060835281c3 0x18345a0819f1019) (w 0x101c3e643f78ba2 0x1bb224ec3530862 0x1bbc370844907ee 0x151621883530182))))) (q (q (q (q (w 0x1bb4523826d0c19 0x1b5c07885d701b6 0xd4c2a2840701c2 0x151424e80c10dde) (w 0xd4e228887e81b7 0x7f430741118222 0x224c42585bf0a06 0x1bac204835115e2)) (q (w 0xbba0fec0c10dde 0x582017c02f06ae 0x5dc5a4416186be 0x297403d41778442) (w 0x840b884d7183a 0xd5e279891e86a3 0xde645a83791481 0x156174805506b5))) (q (q (w 0x1c22174c0951861 0x200224ec72900c6 0x7fc0e743b98772 0x82a0e7c1cb03de) (w 0x67e09e8903033e 0x4c2668a830a1d 0x7ec0f74503876e 0x13b20f7c1cb0442)) (q (w 0x10ac3c581e5190e 0xecc2d5800f099a 0x1432041c083076e 0x1fc04181ef0a06) (w 0x2dc45a407f899a 0x143c286820b06f6 0x1fc2da822b0026 0xca041c4cd0396)))) (q (q (q (w 0x28c03e878b03d2 0x89c1158083039e 0x133403f85b5045a 0x92c37a407f8396) (w 0x4f454481648107 0x2caa0e7c07f099a 0x67c103816503d2 0x73c03f81cb00fa)) (q (w 0x60c0f9407d899a 0x32b40f2c12709d6 0x133403f81cf00fa 0xcc4a0407d8396) (w 0xeec4a5407f8256 0x155419a81f302ca 0x4ac27588b50066 0x320c27441cf801a))) (q (q (w 0x20542a88cf10bea 0x4fc287804d033e 0x7a62668b550396 0x7a434582cb0d35) (w 0x2ac5a141e980fa 0x1a2c34d86950d4e 0x834040878b00fe 0x1f40e584cd050a)) (q (w 0x2d7c5e6873283df 0x1cf463a87028443 0x1f52110c1ef0442 0x11a42378249078e) (w 0x28f413782710bce 0x1d0c07f89690882 0x1d2439886f70e1a 0x8860f785c70442)))))) (q (q (q (q (q (w 0x1d443a08bcd0f09 0x22d428742218442 0x205409e89030afe 0x34095803303e6) (w 0x7a60e584cd03d2 0x11b43bd82c719e5 0x1cfc3a787050eba 0x7bc11081e90f0e)) (q (w 0x4fc0e782ce83d3 0x1334286850b1206 0x15c40e7c07d0396 0x49c01981e483df) (w 0x12ea0f2c1cb099a 0xcbc17784e90b0a 0x16d41dd8429084a 0x82c20881e90456))) (q (q (w 0x143c47c804d041e 0x1f40e584cd027e 0x1c9a110c1cf0ace 0x1a2c34d88b9179a) (w 0x7bc0b2807d0442 0x109425d422183ca 0x16142da80110852 0x7a420882270ae6)) (q (w 0xcc10782eb03e6 0x4ac03f84ed09d6 0x13340b281ef0442 0x7940e785670396) (w 0x67c29f850e8067 0x1334019813d0afe 0x52019c1cf0396 0x16d41d887a91082)))) (q (q (q (w 0x22d4026820b0456 0x2a240b281cb0a12 0x15cc01984cd13d2 0x67e5b1872680ff) (w 0x4fc09981150256 0x13b442c82cc839f 0x7a445c81ce83d3 0x1f403f850f027e)) (q (w 0x7a203fc033099a 0x142c09f82cf0256 0xcc03e84cd0a1a 0x22e40cf403380fe) (w 0xb3c49e813300ff 0x1f40f481150256 0xc2c303419f899a 0xbac2b98010839f))) (q (q (w 0x4ac03f41e9859a 0x21a40f484ed022a 0x4cc09e81e502ca 0x1f40e5850f0a16) (w 0x133401981cf033e 0x444348cee80ff 0xb3c09584ed05d6 0x67c03e81cb03ca)) (q (w 0x1fc18284cd039e 0x21ec26040338066 0x14ac019407d870a 0x49c13081f28067) (w 0x21f4093827880ff 0x49c0a6419f84fe 0x7963d484e8829b 0x1b74375800b0dbd))))) (q (q (q (q (w 0x1cf4165874c83d3 0x38e0d780e283df 0x17ac0c583450fa9 0x144da82ad0552) (w 0x89e04a8b608443 0x8b63f3863d0c31 0x154461c8b8d02d9 0xb1e42d83c884e3)) (q (w 0xd0c42e834516b1 0x1e340c98a4e8617 0x114422b871286f7 0x11be22c8cd28853) (w 0x1412140c04d0501 0x41447d4503890a 0x14fe2eb869e8a0b 0x1eea178c52b05e1))) (q (q (w 0xa0c0cf4545876a 0x15fe291861a833f 0x4622d3c5391401 0x1efc2fc41198a36) (w 0x95e16282568a37 0x88a2dac3ad0b9d 0x260c110422381e6 0x16fe28e87728443)) (q (w 0xb541e08c05189d 0x175c63f43c1848a 0x17762458c4c8b9f 0x1a9419484710865) (w 0x56413345eb90c2 0x1d4c411875484cf 0xe641c986388beb 0x181e16587348c07)))) (q (q (q (w 0x2dc19146178e8a 0x83466e43238026 0x198649f89288c37 0x5dc0cb81bd19a9) (w 0x244a0bbc39d0b2a 0x1cda0cbc4850eda 0x1e82334c2cb00c6 0xd945cf46798902)) (q (w 0x33c06887fc86cb 0xd8c1b08a4e819f 0x63c0c984fc81a3 0xc6403d83168327) (w 0x13ec1bb88a280f7 0x11fc3cd43778ace 0x12fc1a784c28d3f 0x114422b8c44897f))) (q (q (w 0x1cbe39587688987 0x102c3a78c190ed1 0x209a3b6c40d0e7e 0x664103814112ba) (w 0x24b401981cb0156 0x83c3b680330ee6 0x102c3a783a3016a 0x319a3b6c40d0e7e)) (q (w 0x1c123c5c47108e6 0x324469821101e2 0x1db4206873f013a 0xe8c3b6809d192e) (w 0x102c206874f0e7e 0x1e6e68987048edb 0x1e6c5c58d330dd9 0x23e41fd476d8eda)))))))) (q (q (q (q (q (q (w 0x1db45e6878287f7 0x129e2b884a68f37 0x1e862eb84910c19 0x1e6e3cd88990eb9) (w 0x1eee1da848f16a5 0x2faa3dfc8ef04f1 0x1f2e17c846d150e 0xf141d283a718cd)) (q (w 0x24cc37b43a78792 0x1f3606480ed01e2 0xf24447834b0591 0x2243e642c985b6) (w 0x47436f8115103e 0x134427985330b72 0xb263a482c88b73 0x149c2b482f70f65))) (q (q (w 0x149c16481a88f9b 0x16e42de41a98f9a 0x286c08f81a90ea2 0x13241de84110a4e) (w 0x1d1c16d842d05fa 0x47e1de841111c2 0x47c1098ba90ded 0xef4208872b0dbe)) (q (w 0x10e42258764823f 0x31c01e8c648353 0xca43b280fb16e2 0x1b2c37489a906be) (w 0x3ee16d85271592 0x23da164c0971751 0x33fc2188b671272 0x97406480ed0792)))) (q (q (q (w 0x1b7c000874305b6 0x1d3c04b811f0e56 0xb2437b411f89a2 0x113c1e4411f823e) (w 0x47e04b811f05b6 0x3fc1e183411371 0x1b7c31f879b0746 0x18643fb43c38dba)) (q (w 0x3fc36c86e70c7a 0xf1404d808f0786 0xf0e36f86dd0746 0x211421cc1750f45) (w 0x152c5f48c068b73 0x18fe14680d68a97 0x1ab43de84b10e39 0x1b64373838b071e))) (q (q (w 0xd8406086ef07c6 0x38406184ad0952 0x3044cf86ee8187 0xf92061c0c30dda) (w 0x171445140e18b42 0xe2c18a83490bc6 0x1b9c34e8657088a 0x119c23584650db2)) (q (w 0x2ff218ac46d0dde 0xf9623686ef08ca 0xf942b3813509f9 0x18321f2c51d05f2) (w 0x159c27e813319f2 0x24b405584650a3a 0x11b437782f90532 0x15bc3ac8cf88963))))) (q (q (q (q (w 0xf9425883151146 0x147449680ab0532 0xbe41f185ed0dda 0x11b4377846b08ca) (w 0x1a740d18656862b 0x11ac233831501c2 0x147436c86e708da 0x128c44f40e185f2)) (q (w 0x2a7c18b801f0192 0xea418c81610716 0x1b6437380e10f12 0x2822070c2f90a3a) (w 0x28646038765035a 0x2bc30c85b50632 0xc2c2b487970cee 0x17b437686d90dce))) (q (q (w 0xeac1d4859d07c6 0x14742d082f909ee 0x195c4cc83188347 0xc620d6c56f0d3a) (w 0x1b9c0d181ad06c6 0x13dc0c883a90db2 0x14742d082f909f6 0x5d438b88448347)) (q (w 0xef422083c2862b 0x110406d86dc86c7 0x2a46a2860a8757 0xc342b885cf0b52) (w 0xf0c40786e48787 0x1344437821f0dbe 0xf963758b350dba 0x1344233c86f101d)))) (q (q (q (w 0x2a41a984ba8947 0x122c14c87a115a6 0x1b7c25186dd081a 0xf9429786e5043e) (w 0x38c35643e58dd6 0x10342dc84b1820a 0x1b5c37584a30dba 0x18a436f44a381fa)) (q (w 0x128e37584a309ef 0x134436c8c65121d 0xbec36c86e70bd6 0x5762a4815c8adf) (w 0x1344437856f0859 0x10b20aec5c702ba 0x18a436f815d05ea 0x14bc59a86dd10de))) (q (q (w 0xf9437784a30dca 0x4620aec4d10dd6 0x293c21988fd09ea 0x171c351868908ea) (w 0xd7c0bd86730cb2 0x1e4437489a90dae 0x1b9c07d800b0afe 0x57424d85270db2)) (q (w 0xc54055879281f7 0xebc20386ef1292 0x2e64372415d8182 0x1b7c5ff85670ae2) (w 0x204a18ac6ef02ba 0x2e444a88a190a96 0x1b9c37287210992 0x31a1f2c5270db2)))))) (q (q (q (q (w 0x17ac1c680c5019e 0x128e36c86e70616 0x17ac19088791915 0x21e418d43218c46) (w 0x22c062454985b2 0xb7c190c321071a 0x17ac18c831b05f6 0x128a17dc5270a92)) (q (w 0x17aa189c31305be 0x1b6437385490642 0x271c089864c8643 0xc4c61983210c5e) (w 0xf9427985eb05f6 0x1b6437383150b8e 0x1b740ae86df0a92 0x1bba089c52701f6))) (q (q (w 0xe2406886ad17c2 0xd7417a83530632 0x1b740ae86df0226 0x2d207dc52701f6) (w 0x16dc07e86d7112e 0x5761378ae28227 0x30aa137c1bd06dd 0xe7413785990a8e)) (q (w 0x85c11c815d0d5a 0x2d42db80fd0dae 0x1e8c64a84c082bb 0x171c08285470aa6) (w 0x14bc1e186ef016a 0x14bc1ce8ceb073a 0x6bc08942f5899a 0x3ec37182f50d5a)))) (q (q (q (w 0x14bc1e186ef02ba 0x16dc07e86d7016a 0x2cd436686dc82bb 0x57423386e485eb) (w 0x10e20aec2f50a62 0x3f436b80b50962 0x57436e840d0b6e 0x1b5c25880b485eb)) (q (w 0xbd442285b701fa 0x5760ae86dd081a 0x13da17ac4850975 0xeac05a415d82ba) (w 0x20f4189c15d0dc2 0xc56232815d0dc2 0x1b7405e898107fd 0x16dc189831503fa))) (q (q (w 0x2b41168bc683fb 0x1b9c06480c70446 0x57437080ff0db2 0xe1c2db80fd0dae) (w 0x1b7c07f84ad0716 0x7f42db80fd0dae 0xf82111c15d0dc2 0x3fc1118431139a)) (q (w 0x1b5c1b186dd05aa 0x2d40fe85b701fa 0x1e32111c15d0dc2 0x10d400386730e3e) (w 0x1e6436c86e71076 0x3fc2e3841f08da 0x3f436b815d0dc2 0x18ac0b50b6e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,125356473065558),(1,16980385985),(2,563000535318634528),(3,572024229395554336),(5,66527433515093),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(14,57177826041861),(17,62871669742819887916654734),(23,14228693133),(24,571997517012277463609884270644),(25,15504023733),(28,9335034403677772824780),(32,139649050722388),(34,69826371084375),(37,140200686035079),(41,8412584595706080567473),(42,71334740884036637108084869),(49,139102516093015),(50,1148557009845133432),(51,113260906021007),(53,125351507066933),(54,140204712665277),(60,118210252128422),(61,11953958589106255085572),(62,1013431976713658388),(63,9335083925129450070164),(64,1040435979876712583),(65,954868682508107837),(66,1017931177758515355),(67,75868175800576053846638739),(72,50583239565331),(84,1013429776953016372),(90,136901278269492),(96,968391029953650740),(97,7933059324530689581108),(103,69827377242133),(104,69827377635407),(106,69826370871355),(107,140203236507838),(108,139103724535895),(109,968391029953372212),(110,127006345150599),(112,6641372858721709514804),(113,8389140497),(115,98966181159044),(122,1436706559140151340),(123,7896017178007578247185),(125,8301845549828480122932),(126,106114952658996),(128,53330676514833),(134,2150185501824687082370019671310342),(135,9335043350396437700628),(136,68010010412654569465479220),(137,136901277679664),(140,56631627194406),(143,117654522871893),(144,139103723774005),(145,468429890140667909),(146,10773348927599370608644),(151,9150157083689821593665),(152,14966300769),(156,1324114368627269638),(161,1121521665768611924),(166,9335083949869669720237),(167,572025876515348512),(168,174830805057599),(169,876630),(170,8597155632980245651604),(171,70126147029208501911461908),(174,136904298627124),(175,8707894651364685815941),(176,468430991934496847),(177,68726725271643),(178,12483674284),(181,29140346839060),(182,139103724937380),(186,1013428677710028960),(187,76473339803779802288611473),(188,572010484829118496),(189,869293692585418804),(201,468430990793498671),(203,1013428677844246688),(204,101167217893526),(207,125907034955957),(208,9335083872346448502804),(209,445694987949241917927500439604),(212,2535563672762438451610998977085456),(214,2555858464789203375760238099054638),(216,69825297129531),(217,696337),(220,69825498669118),(228,2474696632678618259810439525351428),(230,1013430327178879126),(231,1044962122311327879),(236,563000534983155748),(238,4362510358),(241,68725986926624),(242,71335183677961896652873934),(243,1139547610224959575),(244,9150548947440507879476),(245,1121523316177797284),(247,1139547059529613432),(250,2515276312909971341079932716826660),(251,616566079173813657413963399328),(252,1013416031379955872),(254,1121515068900933684),(256,563017030140862524),(269,140204712763580),(270,8449613206687674122437),(271,140204444491991),(272,2535529008627506978150144409042976),(273,1121515066551214132),(275,434193),(278,1787976885251342354),(279,4362567697),(282,14905446628856040955950),(283,1318997),(288,1008905279020638229),(291,4362444832),(294,1819512527668027438),(299,3689740674094080761921),(303,136904298913985),(305,1139534415481471191),(306,138551351550132),(307,138551351550127),(308,138551150149807),(309,1013431975908450337),(311,12483698833),(312,1139537714687484116),(315,1004420927289540672),(316,106115490029732),(317,4649056922773817245740),(318,106115422797974),(319,12953575596),(320,126458401448087),(324,68723839180832),(325,69827377766487),(327,1564844),(328,17114325164),(329,1139533859148005463),(333,17114579119),(335,66527634972742),(337,139103523479639),(343,4685968447862754230310),(344,8389042212),(345,8302003223650368421972),(346,32038969482772916761436166),(347,2617507847),(349,1148557008301646014),(352,1013430876867526816),(353,80273342496835),(355,32039928803546090068017158),(356,696385),(357,16979255381),(358,108311694327940),(359,109411205955716),(360,116008275722372),(361,124804368744580),(369,121510062096436),(370,11953940565911115702276),(372,6778527797),(375,116561924366468),(376,127008962633926),(378,1013430876934693072),(381,2576175536713881299400132062199874),(384,123616465476733269268643844),(385,12027736550504854511622),(387,8191322758109539254407),(388,58830785126470),(389,572025879132741702),(390,140204444541154),(391,126457663250566),(392,139103590424753),(393,1121514516795596852),(394,9187289266466050465844),(398,1576329145255452749),(399,544992186538917895),(401,8486502191235264528531),(402,468430992672219143),(403,9150593988936689303702),(404,15053020595190753755202),(406,112709740839044),(408,1035934029919461550),(409,113809252466820),(411,126457663250575),(412,120406322233476),(413,572024229798355023),(414,136901949825159),(417,57180846399558),(424,490938544308133925),(425,8302030245798761365556),(426,1139547610292060348),(427,311992023466418580665611681858),(434,69827377619015),(435,936860884424458385),(436,38387453479846891496267846),(438,1062963875161890992),(442,127008962543789),(443,5172564151738129621822343108902982),(444,9408965495159814340742),(445,69827377741871),(449,8389435445),(454,1842020080779714564),(458,414377898989232148),(459,8120565796),(463,5704687638),(467,3911124121526621863942),(470,8523702366),(476,1017933924859789459),(477,981902380739747986),(479,990910129817288852),(480,574473393843658247406673633301),(483,563003285440143392),(485,1148557009912004789),(487,127008962699471),(491,4787215711312250152694669966196900),(502,6778798085),(503,5704785937),(504,7121271972646771007575),(505,6778429478),(506,69825498636373),(507,140204712902876),(508,140203236565127),(509,8486470663838111301810),(526,4362584112),(527,563017030409134125),(532,9150598491986426708088),(533,75566202618122521378521275),(534,6778568772),(537,13503588686185123004494),(539,8449568153646822473861),(543,53332018831392),(547,6510190624),(550,136903627645106),(559,170158797597617920302580027809389938745390),(567,1139532216055480416),(571,162182394544134),(572,5704515589),(585,140204712845519),(588,6308945939),(590,558512880086581315),(591,68726725025851),(595,9408961001457939103841),(606,10773366968386696036356),(607,1013431976446238880),(609,9298172444576103121020),(610,7896071221203576725568),(613,4685950424115912908860),(615,563003285440168001),(617,37782953708079925550268453),(618,3726688205987186515988),(620,76471494534826903252738116),(621,12349513760),(622,8449622214436684669076),(623,106115624247446),(624,11073953830),(626,57181517414407),(627,136904567349461),(639,995399427202392084),(640,616564265785070670788873166935),(641,15101255893),(642,1013423728363749521),(643,66498890031568349148184629),(648,1013431976379195590),(653,626468994951359377009343496373),(666,57181114834976),(669,118761685827679),(670,59380540940373),(671,140202833830081),(672,8389402718),(673,12080816263),(674,1013430327178879111),(676,68726456885325),(678,1639370194458083372),(679,32040297616812779986280454),(686,1026937275353268276),(689,3557031941),(690,572010485164728352),(694,53332421566496),(698,9335016377178527531072),(702,1148545463832322223),(703,66527232172102),(704,1144045712428351662),(705,8191322758102626467872),(708,140203370487985),(711,56631627399206),(723,4095636594410358423596),(727,896320791397974151),(735,1135033558257049705),(736,139102986444973),(737,1121523865665331393),(743,140203236532443),(750,17114603692),(752,108312969494662),(758,1139528365549494324),(759,9187509997279993299076),(762,8486529217773179535413),(766,1148557009174143191),(769,1026944424730042468),(771,1139536064278200407),(777,1751936540138848260),(778,534854477731978009061391564837),(779,1139536064413335652),(781,869294245831606438),(782,1751958533056086060),(783,1823994134176776196),(784,3318039),(785,1842008532686258180),(786,70126147164337935236415580),(787,136904567431383),(789,1148555359436914878),(790,139104060145843),(792,57177154953221),(793,3252517),(795,3350821),(796,1026940575633997924),(797,127008962617540),(798,5838733319),(799,140203236507841),(800,57178832896047),(801,1769972931565568044),(802,2150190454491575450563941530656789),(803,1783483730447679532),(804,8486443625192681562164),(805,1819512527466643500),(806,1842030525603495980),(807,76170185763930494244798588),(808,140202632290476),(809,869295895099048086),(810,14352044320389790793794),(811,14499618272979467206722),(813,3187007),(815,981900731069595794),(816,9335115476716328812708),(817,3350847),(818,8707908163813707776172),(820,1139537157682937943),(821,3318085),(823,50583642480708),(824,3252551),(825,14942340130748496445506),(826,68010268644528310065274940),(827,14610298737421724516418),(828,1013430876934693071),(829,3318097),(830,3318111),(833,80273342496875),(834,1026900988382969956),(835,311992929976338370547801489474),(837,954843394345042004),(838,864771401797632064),(840,1134987379439861884),(842,1143994578694602878),(845,963850593599782998),(847,1013430327178862752),(848,1035908187637710950),(851,1008886589873487968),(852,810728206269186100),(853,139102919524565),(856,468430992672809039),(857,486445941139087380),(861,140204712960188),(863,50583239294995),(864,8264943077023875334207),(867,131400163369054),(868,1130524467044843668),(871,140202632290485),(872,14905541226988472598560),(873,981897982156210240),(874,127557308907629),(877,8523427206229543993549),(884,68726255476821),(889,468429891147628597),(896,69825901322327),(901,32947139744644019507281964),(903,262463237818372264577114210310),(905,1117012568181407864),(906,77077507502623843809411206),(908,126457864577158),(909,563000536660934676),(911,14905541226988472623148),(912,1035926876180766772),(913,31435834743028763114651652),(915,1116972980930379896),(917,6778691637),(919,1135032458745126965),(925,71335183677961893229428784),(933,57181383172141),(946,262472305868950137102397882384),(950,138555177050236),(951,544992186539368455),(956,1071986468787331217),(958,554003234286264358),(960,869299194036617249),(964,56631157776466),(965,314468810017979611403778146310),(966,69827377741886),(967,51682885672982),(968,68726255427661),(969,1318934),(970,2576121063724932449364843384258604),(971,56631157776406),(973,138546787311701),(974,140202162405542),(975,140203706269907),(976,17114554558),(978,8302025742748419883142),(979,1824004582758588422),(980,1031444175731146949),(981,1121514519010779269),(982,1121502422235463828),(983,1148544913942167758),(984,1134995625105686592),(985,495453140528439366),(986,8302025743299115630788),(987,563009333156831302),(988,140204712960220),(989,14698602694),(990,311992929939422362203222278210),(991,869294245563105404),(992,140204511576257),(993,140200081932438),(994,468429892758446116),(995,140200082030742),(996,1148519071995133975),(997,6788973833459308699735),(999,436900296582029319),(1000,1013430876934512785),(1001,139103590645948),(1003,959370087072440467),(1004,563005484933021749),(1005,136903627808952),(1006,105007722922016),(1007,140204712845493),(1008,139102986543292),(1009,127008962281581),(1010,129757876101284),(1011,262149),(1012,999917328065298598),(1013,1139534415481462938),(1014,9335065933273479381197),(1015,382843355748802580),(1016,1144045712428294318),(1017,563000534983155732),(1018,46733606690866),(1020,55531041890324),(1021,1076479072627450006),(1022,69827377725500),(1023,954842291477422129),(1025,68723033915428),(1026,68725651243059),(1027,112162870763652),(1028,1026938368556441637),(1029,274854729019115366590001463342),(1031,6912925764),(1032,696352),(1033,262474420603587145679784525828),(1034,139100905971886),(1036,139653010145333),(1037,490949540766588966),(1038,53332018733109),(1039,136901345706132),(1040,55531511914578),(1042,468429892288651341),(1043,101167217688724),(1044,13221855373),(1045,468429890140897318),(1046,16711983297),(1047,1121522216464916676),(1049,97311141625888),(1050,563000536660975669),(1051,1121514519011033236),(1052,5838635015),(1053,572010485164728385),(1055,1026926273861558336),(1057,563003286044188737),(1059,1071984268623323309),(1060,130857454665901),(1061,136904768676053),(1062,9408974512256620175567),(1063,972895731307806868),(1064,140204578291884),(1065,1237024),(1066,434208),(1067,794677),(1068,8560320698775009263749),(1070,69827377856604),(1071,55531511914516),(1074,118209849376915),(1075,8120565798),(1076,1017933926738911410),(1079,1026919676791791668),(1080,38387896237737305700835372),(1081,563017029805252677),(1083,4538191810746502094868),(1086,106115557138606),(1090,1139538264443338916),(1091,382843355278901268),(1093,828761849185280148),(1094,46732801359908),(1096,136901815607460),(1098,9335097462319832858797),(1099,8389140528),(1102,53332622876704),(1103,6510329948),(1104,4685950429614880342081),(1106,68725987065888),(1108,140203706245310),(1109,122606351818844),(1110,140204713033918),(1112,56630687997974),(1113,1121513967375269952),(1114,117661570228358),(1115,137454121820307),(1116,16712007861),(1117,55531041988661),(1119,103912372674645),(1120,68727664713781),(1123,140203236565190),(1124,68725315903541),(1125,130857454641328),(1126,4058752127208035762198),(1127,106115221594257),(1128,8389320789),(1129,16711983288),(1132,139101174431904),(1133,936844940499099784),(1134,68725181661204),(1135,136904298897592),(1136,16711999672),(1137,1044962122512515238),(1138,1121523316177813670),(1139,1013428127954141332),(1140,1013430327178879174),(1141,17114833121),(1142,1148555359034204353),(1144,140204511600830),(1147,981902380337037398),(1150,314470321470415540720478142508),(1154,8486331034105573195910),(1155,1035943925121204358),(1157,12953493664),(1160,1013431976446255264),(1162,1013428677844263072),(1163,101167015452695),(1165,12953534641),(1168,1040435979876712623),(1170,1013431976379195542),(1172,139105000005820),(1173,57179235549189),(1174,56630687973398),(1176,9408911461310067622054),(1177,1148524020201070752),(1179,140204511650014),(1182,127008962560166),(1183,1130533264211607716),(1186,129757943038001),(1187,544996034964398118),(1192,56631627538470),(1193,140200686035094),(1201,139101174472878),(1203,106115020144790),(1204,69827377872958),(1205,140202632265900),(1206,1135033556780195901),(1208,140202632134828),(1209,1135032458745126981),(1210,6567788570246478528544),(1212,846777897163571333),(1213,140204712902846),(1214,9335079442970970620085),(1218,3173137230899041058820),(1219,1819512527936503857),(1220,14429986997),(1221,53332421550148),(1222,69825498669088),(1223,572010485097603104),(1224,9298285031266909667452),(1225,140204712845502),(1227,11208032292),(1229,32039855025576994484535328),(1231,140204712845505),(1233,1117015317564457080),(1234,222655533981702),(1235,140204713033900),(1236,6778691664),(1237,1004420928631717972),(1239,140200686092433),(1242,68725651284027),(1245,16912310332),(1246,68727664771137),(1247,1148548762098712766),(1248,140204712902837),(1249,8389361723),(1250,1117010915222388856),(1251,69827176046639),(1252,68725986992195),(1253,1842008535035191302),(1254,1220640),(1256,76170591758970140204089492),(1257,17114833118),(1258,140204712927439),(1260,37480722203628425615786028),(1261,69823350824992),(1262,139101174407316),(1263,486445941139406933),(1265,140204712566957),(1267,32038895664264827462058000),(1268,127558852821167),(1270,869298094323663023),(1272,104465551245351),(1273,1076417492459208791),(1274,1062972121566273712),(1277,968379481457655872),(1278,106115490029744),(1279,32038858743756181790359570),(1281,1135029716073300092),(1282,1135025313731870844),(1284,269902968788186869195566759980),(1287,999917329072046230),(1290,1319061),(1291,69823350923296),(1294,138553499295951),(1296,53332488609824),(1297,981897982156251301),(1302,68916815471344631917691028),(1303,1148554809681100897),(1305,122408425186410819356295234),(1307,53332622827552),(1308,1121517267924459668),(1309,8389304402),(1310,563003286044188704),(1311,140202162454706),(1313,1130504673687797908),(1315,68723839320096),(1316,959376134184804486),(1319,69827377872990),(1321,563007134804754509),(1322,140204712829133),(1323,127005942497455),(1324,1148557008301629621),(1327,468430992672694351),(1329,7674638256168252850309),(1331,5172564151737207253092909745405990),(1332,563017030878896181),(1333,131407076188294),(1335,53332622876737),(1336,139105000005852),(1337,9335174024613211054177),(1338,140203236270257),(1342,69521204589670402033369222),(1344,495453140528414799),(1349,9187550532977523703905),(1351,1121526065091354820),(1352,972895731307823254),(1354,1121523316177813639),(1355,6778749013),(1356,4362510372),(1357,855785094337331236),(1358,1121527164602982497),(1359,262471701406067351385574752260),(1360,1148539963119648940),(1361,126455716831366),(1362,1139540463198052540),(1363,972895731307823239),(1364,436899747497435168),(1365,563003285842878496),(1367,696387),(1368,1126026915805282482),(1369,69827377520690),(1370,990910679573217413),(1371,794709),(1373,69827377668161),(1374,3557031958),(1375,69827377725505),(1376,140202632265903),(1377,123709958094993),(1378,69825498636355),(1379,140202833731774),(1380,8120746052),(1381,991299),(1383,8449599694789078581381),(1384,140203706294462),(1385,17114456254),(1387,972895731106570390),(1388,1139529467276435661),(1391,8389042226),(1393,4362584081),(1394,16711999704),(1395,136904701681880),(1397,16711983320),(1401,136904768757975),(1402,972895731106242695),(1404,139104932896988),(1405,1130525566757953671),(1407,8389140542),(1408,1148541614803255456),(1410,139103590383803),(1411,1071986467646464175),(1412,852035),(1415,69219305198682468634894496),(1416,15053034108739421585474),(1418,563003285440045109),(1419,53330676531260),(1423,104464745938995),(1425,139102986346670),(1426,8781713156154913759408),(1428,544996034964373574),(1430,140199679279254),(1431,106115221471255),(1433,17114456236),(1434,136904768757973),(1435,14942254549158349291524),(1436,1139537714687221940),(1438,563003285440069692),(1445,106115221569702),(1447,68725987065921),(1448,1318965),(1449,122060220809414),(1451,314468809722737119636530184196),(1453,441403896880578610),(1454,1139541561568633005),(1455,572025879535558743),(1458,16912310364),(1461,53330676514864),(1464,4362240017),(1465,1139538264174731440),(1466,1139534415213011092),(1469,17114456239),(1471,32989308690452),(1473,57181517152263),(1474,1062977069368320145),(1477,16711876789),(1480,6912925715),(1483,495453140528414807),(1488,54432000286740),(1490,10773348927599706152964),(1491,110016824845891427021455428),(1492,532500),(1493,9408852905719624155286),(1494,1139534415213011140),(1495,18279035134983241956565567279026290692),(1496,1022438075987951764),(1497,53332622811168),(1498,1071984268623061157),(1499,1008926177124515936),(1500,262470492037476332790507159556),(1502,55528894382100),(1506,105565801316527),(1507,119687567288493311217205314),(1508,8389304373),(1509,1148555359906676908),(1510,8120885333),(1511,8117526774614708363397),(1513,3557138452),(1515,140203236565158),(1516,57181383073840),(1519,8120827974),(1520,140202833838225),(1521,53330676531248),(1522,9187491977934352736390),(1523,1148519072196460567),(1526,262474420603564631530274086916),(1531,122603935899713),(1532,68726725238869),(1533,17114808545),(1537,126457663250599),(1539,69827377856572),(1540,17114652897),(1541,55529364168754),(1542,794644),(1543,17114833127),(1545,495453140528382039),(1546,46733808074805),(1550,1639370194458026028),(1553,7084364967106554347584),(1554,468422195505561607),(1556,110016861721360227189096492),(1557,68726724984891),(1559,35737684967444),(1560,55529699713044),(1563,1139548710005153988),(1564,129757876101316),(1566,104465954029703),(1567,69827377356839),(1568,68726724984883),(1570,1135026966690889852),(1572,15101075637),(1573,981897982156111924),(1574,17114579116),(1575,563009333223759925),(1577,1148557009844871288),(1578,906210194384796718875747663942),(1579,311992929976338372197068931138),(1580,29140413743109),(1583,139102986444974),(1584,8265010639265697071200),(1586,1842018981268070406),(1589,572024227247915055),(1593,136349576364152),(1597,1117016417612955768),(1598,123709823770784),(1602,136904567431381),(1606,896317492863058052),(1607,138548599619708),(1608,1013426478418272388),(1609,127005539819670),(1615,9150661540731674001528),(1617,17114456257),(1621,74961702841849758124449952),(1623,1044962118687047830),(1625,869298094524989612),(1627,57181114777617),(1631,9408979025751919280321),(1633,1139547607807819828),(1634,6509723665),(1635,1121519466880598209),(1637,16711999681),(1638,1076464776895651990),(1651,180241),(1653,8707908163813708005556),(1654,8707908163813707776177),(1657,6510092308),(1660,138001461330070),(1662,116562259910788),(1665,1035926878462746676),(1666,124809201172684),(1668,125356406022196),(1671,1819512527936528430),(1672,136904298897601),(1673,16711876801),(1681,71334740861516989100040337),(1689,532533),(1690,7010591508204513697879),(1691,71335183677961896854233301),(1692,136903694753973),(1693,869299194305052725),(1697,76472970819353783790379196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756143 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88c57287210859 0x1b8a0fec1fd0dbe 0x21220fec1fd15d6 0x14bc2804223870a) (w 0x2d436f830d0dde 0x1b82190c15d0dc2 0x3f436b815d1086 0xd7605a86dd0b6e)) (q (w 0xe2c519871f0c01 0x159c68482890636 0x134416d852f1516 0x1b5c07f86d90dce) (w 0x171c36e85b701fa 0x7f4204835d016a 0x44a1b1c15d0dc2 0x1b9c51980d5130e))) (q (q (w 0x1b5c0ae86e10db2 0x1b82089c5b701fa 0x102436e815d087e 0x1b5c07f811303fa) (w 0x10241ae85b701fa 0x1b8454e856703fa 0x1bbc1b186e302ba 0x12aa190c30d0642)) (q (w 0x129c23282910446 0xc543778a2f0ae2 0x1b5c0ae86e101fe 0x14bc37185b701fa) (w 0x125c51742238dbe 0x1b5a18ac15d0dc2 0xc4c2db80fd157e 0x88c05a83150dde)))) (q (q (q (w 0x12a2111c321099a 0xe34063431588d6 0xb6416f83150652 0x1b643738aa9101e) (w 0x1b5c0ae86e101fe 0x28da16fc5b701fa 0x1394163431588d6 0x146451087910dce)) (q (w 0x3f436b80b501fe 0x21bc0ae86e10b6e 0x7f420483130dba 0xb1e11186e50dc6) (w 0x57405a84490dc1 0x1b9416386df05be 0x182a163c6e30446 0x14842d484c713e6))) (q (q (w 0x1e843d48c4b105e 0x1b8216fc29915a6 0x11b405a815d114a 0xb7c377815d0dc2) (w 0x3fc0fe83e3081e 0x3f436b815d0dc2 0xb1c11186e50b6e 0x25c42aa8b8483fb)) (q (w 0xa6e29884970536 0x1ff411c824911f9 0x1bbc25484690226 0xe2c1c786ad0536) (w 0x3fc36c84ad070a 0x3f436b815d0dc2 0xb1c11186e50b6e 0x2d40fe86df0626))))) (q (q (q (q (w 0xca42a68bf8816b 0x171c21940fd8d32 0x1c33986a308da 0x171c27986d90dce) (w 0x3643768445086a 0x1bbc079846d0952 0x2d45ef86ea800f 0x364376836501a2)) (q (w 0x202c20b80a88227 0x1ff42a3834b0b2a 0x85c10c8c2b1236 0x1a942b3866304e6) (w 0x1b9c219837b149e 0x57614e85c70db2 0xec437182d50061 0xe1405482fb0636))) (q (q (w 0x1b7427986d90dce 0x36437686e1179a 0xc605a86eb0a52 0x1304232815d0f19) (w 0x1b8427981070062 0x2d5a018c0d90dda 0x92c265415d8c7a 0x1bb40fec6d90dce)) (q (w 0x44c01886d701b2 0x13342958cea8063 0x3ec42e86e30a8e 0x1bb42e385e7047e) (w 0xc421882e301b2 0x1e37780070dc2 0x1002018c10500e5 0x32ba039c485082a)))) (q (q (q (w 0xc5c16a80bd06ea 0x1bac471852905e6 0x3ee371852b016a 0x1aa433281290fc9) (w 0x2d4c62583b70aa6 0x14ac0e783cf0f76 0x44e5278465099a 0x1b8c59c82710fa5)) (q (w 0x73c08986ec839f 0x1b8c06080fb0a12 0x1bbc00386df0ace 0x18dc06880fc81f7) (w 0xb740b681250dda 0xc5c08a816905ae 0xbcc0a3814917be 0x14ac286850b0266))) (q (q (w 0x1b8c26680fb0a52 0x30436e86d90dce 0x1bac37780070dbe 0x1a41c840fb816a) (w 0xfc06381490942 0x19fc2198303007a 0x19dc32a86a30ce2 0x1ba4216835f0ce6)) (q (w 0x1e442e382db1352 0x13cc36c86e70a4a 0x1bac36f80c10dba 0x1f3c410403f816a) (w 0x1a5c3388ba70606 0xd7c4c586730cee 0x10644384069904a 0x1c7c57141138b9a)))))) (q (q (q (q (q (w 0x44e08986730eca 0x44c4ef866f13b1 0x1b8400186d70e96 0x10b41af882500d2) (w 0xfc376886f0aba 0x1b7407d84d10a4a 0x1b9c00386df0182 0x1bac37784f30db2)) (q (w 0x2246064007816a 0x1b8420989d1007f 0x182c2d585d70916 0x14940f4857101ae) (w 0x2d437585ed000e 0x15545da84ea80d3 0x4f41bc837110a2 0xfe429588c70f5e))) (q (q (w 0x1b8c00384cd17ae 0x1a6003857100d2 0x3ee20285090c21 0x1c24b80d7000d) (w 0x1e003829900d2 0x1a605a86eb1a06 0x1b64264831f0391 0x2d437580070dca)) (q (w 0x4f60928b828227 0x44c07e863718ca 0x26c04785c9074a 0xd844da80c90f7a) (w 0x133c22083c7000a 0x1b6437380ff147a 0x1bac00580070dca 0x125c14c897b0dda)))) (q (q (q (w 0xef403481e90dde 0x300c2024113816a 0x23c456985ab19f2 0xa6424b81130dc2) (w 0x7a405e80070dde 0x44e05a83bd00d2 0x7262d982150409 0x1a40f480bd053a)) (q (w 0x1ab20e7c0b5077a 0x88e282821787de 0x1240748105042d 0x73c2028223061e) (w 0x7a424280bd000e 0x73e05a83bd00d2 0x6a407e89b50c99 0x1bb44b480d10ad6))) (q (q (w 0xd04437855502ee 0x1ab418c8ac90afe 0x101417987f115c6 0x1bac37286d90dce) (w 0x17ec05a83bd03d2 0x5de0b3826d0dc2 0x6a62d9821507f5 0x2d41de81e9000e)) (q (w 0x6bc01886ac842f 0x11c0998149034a 0x85448387e90086 0x5dc1da80a9042e) (w 0x12140e78295051e 0x2f4003829d0dc2 0x2d41de806903d2 0x11943ca40318226))))) (q (q (q (q (w 0x1b6420a843f07fe 0x3fc4c7849b077a 0x6a429d4043816a 0x1054021843f0f2a) (w 0x1b64136828f02ce 0x1a40f480bd053a 0x3fc4c7849b077a 0x2d400386e50062)) (q (w 0x119444e40438226 0xa7420a81c907fe 0xef403481e9017a 0xc407f849b016a) (w 0x68c3c440318086 0x1bb40fe86de8087 0xc436e80c10bda 0x12b2054c0b50dd6))) (q (q (w 0x44e224824b0442 0x12a406d80e10dbd 0x1bb20bbc0b50dd6 0x1ef44bd8421137a) (w 0x1bbc36c86e70532 0xe2c0bb84650152 0x1b7c06d84ad070e 0x1c37280310dba)) (q (w 0x1b8407086e101fe 0x1c37280b50dd6 0x315c0b0831882ef 0x126c05486d90dce) (w 0x1b7c17c834302ee 0x147401886dd01b6 0x1c37280b50dd6 0x68e22c83f681b7)))) (q (q (q (w 0xbcc39085110dbd 0x6240c684fc8353 0x13243588c548393 0xd8434341cf8a3a) (w 0x1a642a6831902c6 0x1432686a5039e 0x1a3c18e851d136a 0x126c36c86e70c9a)) (q (w 0x2d43758005136a 0x64c0e482aa800b 0x2d4375851d000a 0x1b940d186ed01e2) (w 0x5dc23281a901b6 0xc436e80a90dde 0x140c36e4005800e 0x2e5a018c1770062))) (q (q (w 0x1684055829906ee 0x147417c87890f2e 0x2d437580070dca 0x1b7c00280a90dde) (w 0x2a4377848b0062 0x110c36e400582ee 0xe3c07b84ad0186 0x1b5c07681030d5a)) (q (w 0xc605a86eb000a 0x1b7437680c30bd9 0x2d437584430892 0x1baa054c0050dae) (w 0x1c37280b501c2 0xc3c20a840281b7 0x2f4074806100ba 0x1ab406d86df0186))))))) (q (q (q (q (q (q (w 0x12a42568465071e 0x2d424d80070152 0xc400286d7050a 0xd4c260403181e6) (w 0xf8c0f4848b1946 0x1a400381070c92 0xc437080050dae 0xe5a054c0b50dd6)) (q (w 0x178c15e8351034a 0x130433a84310466 0x119402140c38b8e 0xbe440783190186) (w 0x2a43778649179a 0x1bb43728107050a 0xc437080690006 0x1bac00380050dae))) (q (q (w 0x4cc13e4007816a 0x10e0d2891b0292 0x2f402188bf0579 0xc3768069050a) (w 0x1b7400286d70dc2 0xc400386df0182 0x1b7c06086dd046e 0x5ec36b4043800e)) (q (w 0x44436e4069800a 0x120c307857700d2 0x1b7c02186ef050e 0x1b5c01886e1000e) (w 0x328c3d74005800a 0xc62a98592800f 0xcda021c0f90225 0xc44029406986fa)))) (q (q (q (w 0x1f4c4be405384ba 0x2d643e80048153 0x306229845b11ed 0x21ca061c25d0009) (w 0x121c47b40db868e 0x25c38d40e188fa 0x47c39840f7889e 0x4cc27087be8207)) (q (w 0x44464789668223 0x72c106887d12f2 0x44e0e5861a8223 0x58e2948115132d) (w 0x7c20bbc0a30c9d 0x72c09d817702c6 0x4440ac8113041a 0x72c1068d348223))) (q (q (w 0x1dcc64784370ed2 0x83414189210332 0x25443b441138396 0xcf409f819f0ee6) (w 0x4cc08987ad02ee 0x8340888b4b0f06 0x239c3ae41118396 0x10dc0f88001006a)) (q (w 0x72c05f8a0502ee 0x101c3ae41138e9e 0x67c0bb800115ea 0x44c26f8207104e) (w 0x72c088874f075e 0x110c39f4111841a 0x58e03186068227 0x5de3a7879b0e7d))))) (q (q (q (q (w 0x20120bdc58719d9 0x64e56f82510892 0x120d1c49516a5 0x120c62641a9841a) (w 0x73e1288c068393 0x1cc20f4c0950d65 0x312400241fd9022 0x1d445e68740840f)) (q (w 0x8864858004842f 0x88e3a38bcd0e6d 0x1211bc6cf0009 0x94438d427d9312) (w 0x83412e80a88537 0x83632e82728153 0x93c603817103bd 0x446088817684bb))) (q (q (w 0x9ce15c8a751545 0x1d0a155c6690e8d 0x58c3a242c78526 0xb5e11386b682c7) (w 0x2be2106c6430419 0xd4648427184e2 0xb7e539827085bb 0x187c4ed82350da1)) (q (w 0x33cc04c808d05c7 0x1cfc204874f0c7a 0x3fc3bd8729103a 0xcc0028ae705f7) (w 0xc0e266830d0f0e 0xf541e68087116d 0xd3405982ef1446 0x13ac2cc80350bc2)))) (q (q (q (w 0x2a2c019817b0ae6 0x5a043c52d099a 0x21a4207417b8772 0x5ec16682ed0022) (w 0x21c2aa855302ca 0x2a2c2b989e90936 0x25d2043c52d099a 0x21c09f8a95009a)) (q (w 0xcc00280ff048a 0x4fe2e38a68810f 0x2a3c0f585470082 0x2c54266830d010e) (w 0x200a043c033000a 0x5942aa84eb022a 0x27a404381c303a2 0xcc002852d099a))) (q (q (w 0x21e16f8ae70606 0x154c0e888690021 0x5ee3328165025a 0x4a42748cfd19d5) (w 0x103c312817b0aaa 0x14b44f4803315ce 0x1c1c13887050b8e 0x5ee41684cd061a)) (q (w 0x5ea0f5cb5f0ded 0x14b454585730936 0x9c43828441099a 0x7aa0bdc82d0dea) (w 0x14b454585670812 0xc343838a730e0a 0x21c0bd8ae7099a 0x102c1314087905a)))))) (q (q (q (q (q (w 0x7ae175801082f7 0x1d7216fc59f14d1 0xb2c3a143038eda 0x2be469b82708627) (w 0x14b4266855115ca 0x1be4699800484e3 0xc762068033105a 0x1437c813f0ebd)) (q (w 0x1bd446486f6827f 0x176c2154321800a 0x102c6998320866f 0x145478547027e) (w 0x1334186882d0066 0x4fe18e82710606 0xb7627582dd19d5 0x12d425c858503ed))) (q (q (w 0x7ec19b43218816 0x9941bf850f0022 0x133426081f70f4a 0x7de00680330a5a) (w 0xdf428681ff01d5 0x8ac0f582f10ae6 0x1334042852d0bb6 0xcd45f288e483d7)) (q (w 0x2ac411883bb03f6 0x7dc259826503d6 0x3c0e888e104e2 0xc842a982ef001a) (w 0xb742aa8165010a 0x102c29689e90066 0x1094558400d899a 0x74400684630bb6)))) (q (q (q (w 0xb742aa855302ca 0x133429689e90066 0x9043f7400d84e2 0x3437c8733048a) (w 0x1418e813f05aa 0x9c4181882d0066 0x432006c08715ca 0xb7c0ed40859072)) (q (w 0x1d143958730810f 0x1bec39586f4821b 0x141c21887d8827f 0x7de141892083d7) (w 0x10120f5c52703d5 0x120fdc305092a 0xa1461e40018002 0x3417487528457))) (q (q (w 0x9c6395873284cb 0x9961328ccb0df1 0x994141c8b90009 0x50c39842658a5e) (w 0xb762e388c08287 0x1d0216fc72b0ed5 0x432174c76b0e56 0xa42177c00501b2)) (q (w 0x182c31c8603108e 0x173c426872b0b52 0x3416f830d0ae2 0xb7429788b9000a) (w 0xbbc3b68143000a 0x342978b351172 0x14bc1328af304ca 0xb76395873e84cb))))) (q (q (q (q (w 0x2b942048d33027d 0x22e400288e10422 0x22ca16fc00d0a5e 0x22e400280d91a66) (w 0x1206cc8e10a5e 0x22e406c870505f6 0x84416f8ae50a5e 0x129a177c26511c2)) (q (w 0xbbc3c382f18532 0x14bc13282df01b2 0xfcc15b872281b3 0x32404680990a4e) (w 0x202445980ff011b 0x3427987450e1a 0x22e400288e104ca 0x47404642df8a5e))) (q (q (w 0x3fc39a8709011b 0xb7c204813f162a 0x2b94132800d09e6 0x1406c88e10422) (w 0xbc216fc52f1172 0xb7a177c2650a5e 0x36613280d90516 0x99429782f10e0d)) (q (w 0x1dac396808c85bf 0x22e4002800d09e6 0x36416f80ff0a5e 0xbbc13288e10422) (w 0x23658a8000801b 0x1cca06cc22f0d6d 0x18c430f42658626 0x2ac40f085f685bf)))) (q (q (q (w 0x7862e984550762 0x1bda177c01105a1 0x40c3a242f18496 0xbee2478bb68207) (w 0x2f820abc2d502ad 0x1f7c002430d8862 0xc7610989328627 0xf62109c2130009)) (q (w 0x96c0f643218f52 0x25e400241ed824e 0xcde2d583dc84b7 0x168c2d084d51119) (w 0xe643f64343813a 0x15443d48c38868f 0x15e4583860a869b 0xd7624b8c4c86a7))) (q (q (w 0x1e821b1c2450fe5 0x18c39c436f8532 0x7c400243758ef6 0x83e107800483e3) (w 0x1212ac2550009 0x75405341f383e6 0x28e0518004814f 0x12052c0a50009)) (q (w 0x96400241cb8396 0x49e093800484b3 0x852095c12b0009 0x754096421583aa) (w 0x9861308004825b 0x121bbc8910009 0x207c0024379904e 0xdfe4a9800486fb)))))))) (q (q (q (q (q (q (q (w 0x121c4c88b0009 0x664002438f902a 0x9a60ea82688333 0x121d5c4df0009) (w 0x270400243b593ba 0xeee4f180048773 0x121e1c9ed0009 0x27f4002427984f2)) (q (w 0xf564678004879b 0x1219ec33d0009 0x292400243d99266 0xcc6198800487cb) (w 0x2f121f7cbcf0009 0x308c00243f983aa 0x105e630800487f7 0x12120c1d50481))) (q (q (w 0x314c002441997ce 0x10ae52c8004884b 0x12216cd390009 0x146c00243d787ae) (w 0x57e0af8004886b 0x1221ccb230009 0x7e4002444589b6 0xf2e1e5800483f3)) (q (w 0x17ba233cb8b0009 0x754073446b83aa 0x121e3eb800481cf 0x12025c04b0009) (w 0x67c00240338066 0x1fe03f8004833f 0x120eac1d50a85 0x5340024437886e)))) (q (q (q (w 0x123e5218004829b 0x12088c1110009 0x2a4002405380a6 0x7860f080048153) (w 0x1218ec31d0009 0x3439b400583da 0x3bc0fe41ed8e7a 0x41c0fc44a38d6e)) (q (w 0x3441b2831883f3 0x2e4059869a86cb 0x41c5e482208167 0x2e6398800302ee) (w 0xb5a253c4f500f5 0x1b1c3a844b1873a 0x151c23280e10ef2 0x10c42f281090982))) (q (q (w 0x89c3f9859f0d6e 0x944258809515be 0x1d42070c0030e9e 0x11942b38a4f1602) (w 0x4242a384c10ef2 0x89c2cf86b70bca 0xc3a7825115be 0x2e407084570732)) (q (w 0x4540558a9a81c3 0xe240f88ce704fe 0x6a40e580c90112 0x88407681090d6e) (w 0x24a2070c52901c2 0x22ca1c4c531186e 0x26462c44b1853a 0x7b416587468967))))) (q (q (q (q (w 0x101c1d78320896b 0x108c1a787128643 0x175c24686088847 0x12ee281874e8973) (w 0x131e39f84c18eba 0x219a265c2cb0f35 0x20c5c18b031e 0x114436944cf8066)) (q (w 0x2dec1c744d588ae 0x115422e88f70d76 0x64c3a744db8f72 0x15c41988d3b12c6) (w 0x64c19844df850e 0x64c26744e1850e 0x137c456874f09c2 0xb5c19844df850e))) (q (q (w 0xa1c26f8a75037e 0x4c43a142d78e86 0xa1c07082d71582 0x5642bc89a70e9e) (w 0x38637b80e105ae 0x4c62bc88550169 0x183c2d680df0409 0xafc07681310c16)) (q (w 0x16f42c482870572 0x1bdc070874d0962 0x34142a881e481c3 0xec432f413188c2) (w 0x1342d741e58766 0x21e1228086809b 0x816116808b0191 0x2d3a15fc20f0795)))) (q (q (q (w 0x1724256804306c2 0xb5e22480438bce 0xa8a0f0c1e102d9 0x3052198c5bb0a62) (w 0x55e122809d02ae 0x102c4748545061d 0x1fd42d281a086c3 0x6243be41a1813e)) (q (w 0x23442654189938e 0x3419a83608763 0xd8638f8b16866b 0xd7e18d835f0afd) (w 0x9fc2af81270cc1 0x116c3f043cb8186 0x1814210847488c3 0x271420244218c02))) (q (q (w 0x138622c8d4289bf 0xb8a272c1e507bd 0x1d9418c42e38ac6 0x15a4239836889d7) (w 0x112408940d181a2 0xd5427f8af88227 0x2cd4398809d021a 0x8cc283410d8506)) (q (w 0x103422c820f09c2 0x14c43a2810311be 0x2612086c10d0a2a 0x34cc0004355807a) (w 0xda608687430a62 0x10c41e883950e61 0x20242a88af909e2 0x90c04a8a99022a)))))) (q (q (q (q (q (w 0xda414183690b76 0x17042588cb286d3 0xda437b8c5f036a 0x6d442b80c2836b) (w 0x4343a183690dee 0x103c1e983b4836b 0x1bdc0798855085a 0x6d4086874306d2)) (q (w 0x8cc08280d8821b 0x1bda06cc4590fa6 0x23da0dac00301e2 0x29c42e98c7d1956) (w 0x15ec1c74369821a 0xab40d285950342 0xc37b80c10726 0x1cc41b482330aa2))) (q (q (w 0x22458786c886d3 0x116453885d30192 0x1bda0dac1b506d2 0x3b40fe800301b2) (w 0x41425140d9836a 0x1c4017814c836b 0xd9c030826f02ca 0x1bdc0da81a10946)) (q (w 0x16a422d8b050006 0x24a43e980c10726 0x154406c8aa50e62 0x3060708750805f) (w 0x2a06cc27f0755 0x20b43a9414d8a3e 0x7f62aa8594836b 0x6a415c81f70169)))) (q (q (q (w 0xda624b863e83ef 0x4cc1f94007800e 0x3740fb88b51262 0x29d4651860b0b5a) (w 0x1c3a98571051a 0x125417d400786d2 0xbee1b585a683ef 0x2d4a1cac20f11bd)) (q (w 0xbbc00883b5859e 0x10140ff851285df 0xc162408573060a 0xa0a1e8c1071601) (w 0x119417742838a62 0x29c1ef84310952 0xce419982d1059a 0xae2177c0f3065a))) (q (q (w 0x1a9c00083110352 0x103e34880c30006 0xbbc20783cb0001 0x1a6c00186a7059a) (w 0x79a177c69100c6 0xb3441b869b105a 0xccc19c82ef0e26 0x1a6a0f3c691065a)) (q (w 0x84c1c487db0546 0x1c4c0f380a70186 0xce419982cd05de 0x4c20f3c691065a) (w 0x10341518af90a62 0xccc19c80630e26 0x1c4c1988691065a 0xce4196869100c6))))) (q (q (q (q (w 0xb3c20241318666 0x33cc35342a385a2 0xb340f3868d175a 0xbbe098869b0d22) (w 0x12a423288530545 0x1a345d686a701fe 0x10c4098869b03ce 0x1a44177808907be)) (q (w 0xe2098c2cd05a2 0xcb43488339017a 0xb3c20081310666 0x1a4419c803905a2) (w 0x4c420a8333065a 0x2ea20f3c5b70936 0x1a9c001868d013a 0x1a44098868b03ce))) (q (q (w 0x4c4395868a83cf 0x79c389846b0d0a 0xcb419c82cd05a6 0x132c24e41e78666) (w 0xbbe26583748547 0x108a059c0bd0165 0xaac25a433186e6 0x7de24281f686e7)) (q (w 0x32fa195c32b0db5 0xedc19143758ba2 0xe2629b870a8647 0x6221dbc5371411) (w 0x145c62a4189831a 0x10062e38c6a8797 0x3421afc52306bd 0x148c2a440d185fe)))) (q (q (q (w 0x6b629c81ac85ff 0xccc19c83b50071 0x1a44168832d0262 0xed400081f6876b) (w 0xce401c868b0596 0x79c19681310666 0x1cc5a941e78d22 0x154427485310166)) (q (w 0xb3c16682d303ce 0xe434582cb05a2 0xcb409883330672 0x67c1d540398d22) (w 0x2ce24b8a0e80e7 0x2d4c232854103ed 0xe419682d1059e 0x7de5e4803883cf))) (q (q (w 0x13a4276817f0259 0x2cf40eb885e8597 0x75e16d84410f8a 0xb4c2b882cf0a15) (w 0x64c01c42cf8d2a 0x94421887f2865b 0xb3405383e1012a 0x1a2c19686a7080e)) (q (w 0x1a520fbc03903ee 0xe412887fd0916 0xb3405383e10862 0x1ff43e086948667) (w 0xf8419b82510862 0xb3401c8333014e 0x25421883628667 0xb3401c80a707c2))))))) (q (q (q (q (q (q (w 0xe22053c3330d1a 0x2f8434a8401010a 0x5c41a58019038a 0x21c5b881db03be) (w 0x1a0c161824506c6 0x660fb869b0072 0x2f62042c11d03bd 0x21411982bd034a)) (q (w 0x13ba042c2850a46 0x6ec165812d0b1a 0x301c1e8869482e3 0x13b427785470b16) (w 0xaf411981df022a 0xa14042868502e2 0x41c01c82d3059a 0x103439380190d1a))) (q (q (w 0x24fa00cc095014e 0x1f042f486850a8e 0xac42cf8115010a 0x1ff4346869515be) (w 0x12bc04a825106c6 0x1c9c00c8431096e 0xe416680a7081a 0x6419686a68033)) (q (w 0x7dc5e6869a8033 0x1a12042c0190d16 0x214393846b0e56 0xb4c16680190d16) (w 0x22c448b858e8033 0x72c10788d30d0a 0x3435082f90032 0x1a9c07f8444810b)))) (q (q (q (w 0x214345820f11be 0x37c11b40a78032 0x159434a817186fe 0x1a3411080f30892) (w 0x237c3538039014e 0x2143458019041e 0x79c34d40858e4e 0x35c38a4085810a)) (q (w 0x2f3404240a7851a 0x2120fbc1e70d36 0xc0435242cb8a46 0xbe41ab83cb0752) (w 0xc6452f82d39722 0xc0617c8a5307da 0xb0c16786a10992 0x79c34d80390596))) (q (q (w 0xf72167c685010a 0x1a9c209803f05a2 0x16dc16685331812 0x2140f381f70d16) (w 0x192a01fc2cf0d2a 0x53c20f854f05be 0xde40d4868d13b6 0x31c04480ab015a)) (q (w 0x1a0c161863d0192 0x79c34d82cb0032 0xb2e27980390b8e 0x3b407882210d19) (w 0x2ee2165c0190596 0x344166c70107da 0x1a84264876f1722 0xb0c01f82ff0596))))) (q (q (q (q (w 0x79c34d80390d06 0x88201cc685010a 0xfe0d4844501da 0xc641a082570d1a) (w 0xcc35082f9101e 0xe40fb852909a2 0x2140f3869b0032 0x3464a387688073)) (q (w 0x72c07887dd00f1 0x1420fbc705042a 0x154c3b4400f801e 0x151c161c0950d66) (w 0x1c14078815c8597 0x8cc3c382cb016a 0x1dec07282310916 0xb0c0f9415d8e52))) (q (q (w 0x1c12112c547044a 0x3140788095016a 0x8c40ae80ab018e 0x9402a86c9044a) (w 0x4c400d80270052 0x4140bb8457001e 0x744147805d0e9e 0x10ba007c05f02ca)) (q (w 0x114423f80cb0bb6 0x59400781e5188a 0x3e030805f02ee 0x7cc0f2818300a9) (w 0x1c8a098c1cb07de 0x71c0e28813184a 0x302c1f9811d0b4a 0x61427782330ed2)))) (q (q (q (w 0x59c3a787290ef6 0x1da42b084e482bb 0x4c40ae854703d2 0x9c01480251762) (w 0x14403a81770036 0x18402e8075001e 0x184261810500e2 0x3e0bb810500e2)) (q (w 0x963d386bf0c3d 0x313a013c5690f65 0x102c33c40298882 0x4c6242873080e3) (w 0x5762a982e709e1 0xcaa0c1c3af0f69 0x14843b84185865e 0x7a62068529030a))) (q (q (w 0x162112c05d0281 0xac02c402d805a 0xae01684ef1762 0x5f40c0822704f1) (w 0x1b0c1cc835b0056 0x154c206845705ce 0x82c13481408057 0x88407382bd03aa)) (q (w 0x13bc2d88bb1037e 0x882016c1090006 0x15c13f802d025a 0x4241cd805506b6) (w 0x115c17385530056 0xb6336807a8057 0x324049808b0c46 0xf7c1d982d1006e)))))) (q (q (q (q (q (w 0x7a426883bd139a 0x1d343b882f90e4a 0x103422b82e70306 0x1c0c22b805501e2) (w 0x154c1cd840d0056 0x1184071878280ab 0x154361822f0466 0x614206802b0e06)) (q (w 0x126c3d882c08057 0x484031837280ab 0xec391405787c6 0x48c06281c717da) (w 0x1661f9811d177a 0x1be201ec03d0189 0x29545db4109800e 0x48e53e8a908243))) (q (q (w 0x213a0becab501cd 0x2a9c042418385da 0x1eac1be4085991a 0xebc0914185814a) (w 0x2dc48288648247 0x149441541c783a6 0x8c611e8b7e83d3 0x1d52134c34b0711)) (q (w 0x9fe3af86f906d2 0x11bc1fb848d0241 0xb060558b1e8243 0x1012161c37106d9) (w 0x6340a442cb93ea 0x13ec27c803d0e1e 0x168c1058133022e 0x1c440ed81df0386)))) (q (q (q (w 0xa1c00387550eae 0x2f4119803d812a 0x5c60b88220831b 0x9cc101418d831a) (w 0xa1c0d481cb0096 0x5040ac835c8097 0xb0456f41c3800e 0xa1c02581c3157a)) (q (w 0xaf40dd835c8387 0x94401e427381da 0x12c13981c3017e 0xf63ae818d050e) (w 0x6363ae8313058d 0x17c41c7834f06a5 0x70e2e885570436 0x302c4a386451861))) (q (q (w 0x1d5c38887530bea 0x1cca10dc2430eaa 0x86c3dc81a108aa 0x24dc2b38c4d02ce) (w 0x1744163848d0972 0x4740d087528437 0x2954399809f185e 0xb1c249821b176e)) (q (w 0x27e3ae86f9031a 0x1d4a090c4930241 0xb1c09087331176 0x1be40d086f90eba) (w 0x1d7416381210e66 0x1b4c2bc84b88243 0x1b424981c3071e 0x6861878326831b))))) (q (q (q (q (w 0x283c066804901d5 0xa343d080bb0bb2 0x12600989911406 0x29e05e8a03014d) (w 0x17ca10dc2c30595 0x5c0f342738186 0x116c2298011002a 0x2d740e0859483cf)) (q (w 0x168419241c18b02 0xb2e00186f48583 0x3141e282c1074d 0xd409642c18a3a) (w 0x132428e8300806b 0xb3e397873e825b 0x158409482eb127d 0x5400880388253))) (q (q (w 0x561c98011802e 0x5e1cc855b0b29 0x6405f804d1755 0x156c2cc85330252) (w 0xc8c2d585ad0392 0x441cc848311da 0x6629f8287158e 0x232c2ca85530a65)) (q (w 0x95405a891b0af2 0x245400842558096 0x41c0cbc1970d3e 0x17c1124107880e) (w 0x65e2038196844b 0x16941d484b3153d 0x122400842d18f12 0x216440342df8d3e)))) (q (q (q (w 0x3c29584cd02ba 0x1b143b48115073a 0x89c5e9805903be 0x1ca415e8233012a) (w 0x3e14281970ef6 0x1bd20aec42708c5 0x29ac1fe4197898a 0x183430785ab15f6)) (q (w 0xaf60e1801083bf 0x10a173c41b16b5 0x10e38484490106 0x79a07ac0f504e9) (w 0x79c2fc427593aa 0x1faa175c4930ab2 0x15e400881650452 0x17f4249846105d6))) (q (q (w 0x1e8400842298576 0x267c3ae42eb958e 0xc8e03682288603 0x21a193c5fb13f5) (w 0x5da043c2310712 0x3e4021432b91d6 0x92c07b40438dea 0xcbe07c856c865b)) (q (w 0x42021c0430e7d 0x64c39f4333891a 0x1bec0eb8704866f 0x70c25c801083af) (w 0x275415e43398926 0xa5c6668bca857b 0x4dc433429782b2 0x18443fd81a08697))))))))) (q (q (q (q (q (q (q (q (w 0x100c2d585b3009a 0x66c0a041a187fe 0x8f42e582008337 0x1f0c2d980fa8403) (w 0x3ee51f80bd0b5a 0x68211ec2c90e09 0x11c0cd434f882a 0x2844958886808f)) (q (w 0x207409040a18236 0x4cc0a44121853a 0x5dc0e5879d0337 0x45b582330d76) (w 0xc4c3ae43538996 0x14a41a943138e86 0xc4e26581210626 0xc9e265832701c1))) (q (q (w 0x3844fd8ab70601 0xc062fd84cb0626 0xcc3a943139792 0xd4e28f85250eaa) (w 0x8821adc8970601 0xfea1aec2371156 0x17ec1ae80bd0336 0xd6c18985290337)) (q (w 0x382189c3010882 0xc4e1ad8313179a 0x147c005803d0e85 0xc4c37c80070eaa) (w 0x1e18085df06b6 0x25ec24981c30665 0xc061a483888387 0xc4e2208c291679)))) (q (q (q (w 0x76495801d0791 0x4a450289f10291 0x7dc10141298b5a 0x1dcc09480d10266) (w 0x175c2b385710022 0x1834626860f0b5a 0x2b1c2db82bb0906 0xcac14e800704da)) (q (w 0x9ac2f340d1800e 0x190413d4129855a 0x54c2fd81290472 0xe642e280d1179a) (w 0x120c30685d70022 0x7de003826d158e 0xe642e282f10251 0x9b424582eb17f6))) (q (q (w 0x7dc14e8007179a 0x6ec00c40d181a2 0x16dc38282370033 0x196c0a841bb8906) (w 0xcfc2f2854d0d26 0x86432080f482a3 0x17140a985fb02a2 0x2b1c30685d70022)) (q (w 0x25ac30785710376 0x38413682bb0906 0x54600380d1179a 0x7a44a3804b0df9) (w 0x8cc10c80f5031e 0x17ec0a8844f0bce 0x18342e2856702a6 0x25ac30785710376))))) (q (q (q (q (w 0x38413682bb0906 0x12e00380d1179a 0x1772068c48312d5 0x1c294804b02ce) (w 0x1d72025c41d000f 0x52207ac993156e 0x24405082011026 0x2c0a9819b0882)) (q (w 0x1cea048c4410de2 0x178c2958bd70a8e 0x133c22085df03ae 0x15c431589bf0b8a) (w 0x2c37c80910dfa 0xd72048c04b01ea 0x24401e84411792 0x24624b80f50bbe))) (q (q (w 0x1c12050c03d0df1 0xa141934151850e 0x24614c8090831f 0x2440708be30e85) (w 0x27a048c00b000e 0xa74153824917c6 0x3d2003c091000e 0x2c070818f831e)) (q (w 0x110412781d88337 0x3d20ebc1170336 0x1be4148803d0bbe 0x299a01ec00b01c2) (w 0xfec099814502de 0x133c05e82770dfa 0x75c22085fb06ba 0x2c070803d0336)))) (q (q (q (w 0xa640488167000e 0x179c0b985e2800f 0x183c2b881ba807b 0x246241897b01a2) (w 0x8a43dc813f0319 0x24207ac32304ea 0x2f24048c0f502a2 0x1afc2d08bae81eb)) (q (w 0x28ec4e18097003a 0x54c37886fd089e 0x159c06881670122 0x384241860f0ae2) (w 0x8dc003804b0016 0x12c070848301ea 0x14a414c80070016 0xa41808b3c800f))) (q (q (w 0x21a00ec2450402 0x90441a80298896 0x6ac0d384d1003a 0x68200ec0070242) (w 0x31c20a8a030156 0x70c07885fb0b6e 0x3f200ec299003a 0xa941e384ad070e)) (q (w 0x187432686930626 0x12e4e48441136a 0xd3a00ec32d0039 0x16dc1ae8277017a) (w 0x63c2208bc90bf6 0x177c0508299003a 0x7d200ec01d031e 0x1bcc2d181c505c2)))))) (q (q (q (q (q (w 0x2043c11d1816 0x2c04f80d1903a 0x23207ec29d003a 0xcb407e41218016) (w 0x2c5e4800081fb 0x3f40c785df0142 0x11941dc401d803a 0x3840bb881d14de)) (q (w 0x134404640a18016 0x69c0d580a10096 0x54c00e80e10e86 0x7629480070016) (w 0x1aec19c8579071d 0x7440e8032811b 0x28400580d08143 0x27e0cd829d013e))) (q (q (w 0x6ac02584d10241 0x12e0058153034e 0x2862eb863b0021 0x129400883850061) (w 0x2c92018c465091a 0x214405080110aaa 0xc42be862b0bae 0x15c4220852b079e)) (q (w 0xa6400381a5003a 0x1c04f804b01c2 0x2f2404f40318016 0xc600580310002) (w 0x1fca025c3c1062d 0xbcc122804b0052 0x134429588c70066 0x17ec13f81ab034e)))) (q (q (q (w 0x113c04f402989e6 0x1ba41af845e8097 0x12c3c881a705b6 0x27c00380290ea6) (w 0x17ec13f87570e22 0xc43a1801d09e6 0x8f200ec5290016 0x120c699829d0772)) (q (w 0xbc0bb4029803a 0x745e680290e8a 0x69c12180868053 0x14f429986d48063) (w 0x1b141ce804b89a2 0x16dc01883b90ee6 0xa400381af034a 0x123a018c01d0906))) (q (q (w 0x3240bf83050112 0x5c07885950022 0x1b1414882dd073a 0x17f4307879f0b52) (w 0xc42b885cf126e 0x6bc00e81a50906 0x741958029000e 0x2f3404880e08053)) (q (w 0x14a40144031803a 0xc619680298062 0x1aba043cc090039 0x2e845404091846e) (w 0x159c22780970582 0x1bf402586fb03fa 0x2441ce81c9046e 0x1c0d285b70366))))) (q (q (q (q (w 0x3d40a984830052 0x740188bcd01c2 0x10a003c0870a52 0x1c399829d13a6) (w 0x1c2fd89ab003b 0x22b42b38c128053 0xa64003873f08ca 0x11945a780070e6e)) (q (w 0x1c3988733003a 0x303c021401d8052 0x1c00e8733053a 0x1c475873e803b) (w 0x2f843ff4029803a 0x179c1cc84310252 0x2fec14c85c505d6 0x7401482450916))) (q (q (w 0x11f41dc4029800e 0xc3435a4031857a 0x171404180e30bce 0xc439f829d17f6) (w 0x14a4003801d0052 0x25466286b4803b 0x1bd419b806d135e 0x1ccc0b88007003a)) (q (w 0xa6003801d0dea 0xe6412a80190391 0x14fc1438ac70022 0x11945a884be8033) (w 0xbe45ef816105a2 0x95400c87310822 0x2b1c008833f0732 0x1cdc28f82870a7e)))) (q (q (q (w 0x1bd438487390b6e 0x66003801d0052 0x642b8828d15a1 0x1c00e86f50052) (w 0x6605d8306800f 0x761798853141d 0xfdc014c4550021 0xb5a018ca550926)) (q (w 0x332021c0f90496 0xc3c025c0eb0026 0x29a036c0690502 0xa5c0a040498092) (w 0x28fc3e185ad009e 0x8541d780bd16a6 0x3ea027c0070b6e 0x16dc10a804f0532))) (q (q (w 0x56c0368b52809f 0x77c3e085d70ca2 0xa1c307857701ae 0x13e00383af009e) (w 0x18dc1a58ba51705 0xb94333866d0c26 0x7403b8ac9003e 0x3242c1838b018e)) (q (w 0x133c07884d10ee6 0xc439487050002 0xebc1de83e30a52 0x1a018c04f000e) (w 0xf8c00083750092 0xc602780310bf6 0x5a44f384491385 0x32dc0a48147030e))))))) (q (q (q (q (q (q (w 0xbcc02681330282 0x2f42028b2d0532 0x133c29481cb075e 0x2b2c02183e302a6) (w 0xc60278031000e 0xec6158351028d 0x744c2827b1592 0x31c3f381a700ee)) (q (w 0x225c12380c90b06 0x17ec078824b148e 0x1c443ab83af077a 0x1c1dc875d06a6) (w 0x7601883e3009e 0x13c00e827d0df1 0x140c003401d8062 0x181200ec497003a))) (q (q (w 0x2ca2018c5ff10ee 0xcec2b482f70b36 0x13e24b83f68093 0x1b607381d50245) (w 0x13a2041c4950439 0x29c42d48885006a 0x28e455a806c806b 0x1b600683af0812)) (q (w 0xd629885510069 0xd4043c72b0ea5 0x3400981c68123 0x14c42d488948027) (w 0x1cac2ac87530be2 0x9bc00b409f8122 0x7042ea81650b02 0xe6423085f107f2)))) (q (q (q (w 0x3403880110aae 0xbd200bc17b009e 0x1c419a80110732 0x98c33c8010809f) (w 0x5f41ed4071868e 0x29e42b87328143 0x170405384430121 0x16ec298806d027e)) (q (w 0x1cca048cd330862 0x244218806d0226 0xb3c220808680db 0x24403683bd15d6) (w 0x1be422186f480db 0x254290810e810f 0xd422181ed0e6a 0xd621885c10812))) (q (q (w 0x21c01a809f0e65 0x1b42048d330862 0x1ccc2278302806b 0x1b420480350226) (w 0x1b642b875a806b 0x841724035806a 0x11ec24083208043 0x113c083873c810f)) (q (w 0x1c0c01a80030f06 0x102c02740919a66 0xd621880350122 0x2d4c2d980470415) (w 0x41c381404780d2 0xd414d404f80da 0x1b438180030f06 0xd6027873d013a))))) (q (q (q (q (w 0x101c22c808700e1 0xd66998034809f 0x1a605e804701d1 0x1b609a81890291) (w 0x120404384570021 0x1d843958736810f 0x27e2048d128123 0x27460640a7806a)) (q (w 0x2d4446c40bb8e6a 0x47410882b1059e 0x14c405380bb8176 0x20b405d40a7806a) (w 0x29e01a80a71096 0x97c05dc2710ea5 0x2ea04fc531013e 0x27c425882d0b86))) (q (q (w 0x5a04fc035014e 0xac4181401788b2 0x1bec09f811d002e 0x27c42b86f90c4e) (w 0x1d5200bcd33006a 0x2b5c51640358a06 0x7fc11280e8813f 0x2ee04a80c4814f)) (q (w 0xac405d811b0719 0x34601584dc819b 0x141406bc2270d85 0xac1c1876681c3) (w 0x35c56187d118f6 0xc3c180e10852 0xa1405588570eb6 0x1d32015c7030176)))) (q (q (q (w 0x5c015873d0762 0x166456c8c9e8057 0x1e1205dc6ab0b22 0x272c064406580ca) (w 0x12ac380838b0652 0x3fc18a846d0c7a 0xae699802a81af 0x1d3a070c45903dd)) (q (w 0x344437b40e7821a 0x3468886fc81d3 0x5c0c980e681d7 0x3a43a140f58056) (w 0xac00b873101ea 0x14c40f5874481d3 0x39c122840d166a 0x1cc407a874301d2))) (q (q (w 0x39a074c0170056 0xac07480171792 0x3d6416814281d3 0x3ee07488c90995) (w 0x1a7c16f89110021 0x3f6076840d02ea 0x20e4056878b0f11 0xe8c04e88b1101e)) (q (w 0x44e42b8754821f 0x34cc015800d01d6 0x25459780c48237 0x20b43a989510266) (w 0x3a408d8d110422 0x215208ec02b10ae 0x215c08e86f901fa 0xeb406b40fd8056)))))) (q (q (q (q (q (w 0xb8a06bc46d158a 0x3f431e80c7015a 0x47607e80f101d2 0x48607482c5101d) (w 0x1d5c1848c850ec5 0x3f406b8121023a 0x46c074802b05f2 0x24441686fc81af)) (q (w 0x1bd2048c02b001a 0x20b43b140f581ea 0x2743fc810f0dfe 0x3a4015809101ea) (w 0xb8a048c0d7002e 0x77405680af01e2 0x1c2439c80e90122 0x2aec26540ad81ae))) (q (q (w 0x24407480ad015f 0x31c48d87808123 0x82410180ab03a2 0x1d52056c211050a) (w 0x6d206bc00d01d6 0x321437d40eb9a22 0xaa075c0eb0df2 0x3a44a88133015a)) (q (w 0x33e426a80a0815b 0x2fec14c8ad30b56 0xac20680910e0e 0x254409980ad0df2) (w 0x3d442b80d701d6 0x3ec01580e9002e 0xae1c6802c802f 0x13ea00bcd33002d)))) (q (q (q (w 0xbf418c402d8322 0x28615587728123 0x2a42056c0030ded 0x31456480ab05e6) (w 0x2dd45d6808905aa 0xb2c39f40d7880e 0x2b6056874e81d3 0xf8c10b80630f0d)) (q (w 0x14dc0e7877e81d7 0x3ee11386bc81eb 0x25a207ecc4103b5 0x43e106878d05f6) (w 0x1bec1e4834309b1 0x1d1a08dc0e9107e 0xc5a08ec775003a 0x1bf2090c0c706aa))) (q (q (w 0x1dcc00180951752 0x3054119811a8247 0x46e074883f013a 0x4a63c3801d0e9d) (w 0x48e42b81230ea9 0x2b2409982f31279 0x30e408a82d5028e 0x4fe294855102da)) (q (w 0x14a404a8bd300b1 0x1d4c0a2c0171596 0x14a409f806b10ae 0x46a035c123002e) (w 0x35c09f80031a66 0x2b206bc0170a52 0x48c03580d71a66 0x1ac42b875c80d7))))) (q (q (q (q (w 0x3941ac815c81af 0x121414280550b32 0x89c362839d037e 0x274064870501da) (w 0x34cc39f839f0156 0x1563a7852b0976 0x126c02a84c1059d 0x156035877301ae)) (q (w 0x1b143d881bf001d 0x5dc00b8529044e 0x215c382875d07c6 0x34cc00b83e30142) (w 0x3e00b805500ae 0x171c4e38c3f0291 0x974118810e80ab 0x5c2948055012a))) (q (q (w 0x34cc2fd800f01ea 0x1c1c00e86f680ab 0x41c5e4874080af 0x5c00e8055001e) (w 0x30400e88570ebe 0x1ae00b805500ae 0x2763a1801d0ebd 0x35e00b801d1031)) (q (w 0xba43a0852b02ad 0x47400e80d70a06 0x215c3a140d7802e 0x47406b87511812) (w 0x5c02a800f00d6 0x206442b810880d7 0x2f8206bc0550226 0x14fc00880fb08ae)))) (q (q (q (w 0x1dd411186fd1946 0x1f8c3b540f5802e 0x254128814501fa 0x3d460480410efe) (w 0xf8c02a800f01ae 0x1ac00b85290016 0x1164038400f9a66 0xe6400a4055880e)) (q (w 0xbf418f807a802b 0xe42035c66b0c3e 0xc5c03d82d9004e 0x19ec30f82fd0122) (w 0x1ac32540278cd6 0xa4c3ae406b8a3a 0x18d4335807a80e3 0xdac01681ac80f7))) (q (q (w 0x24b446685a10752 0x5c17c851d0f2e 0x45c0b5814a805b 0x35e2e684748123) (w 0x19f40a484f50841 0x8ec12689e7041a 0x1c3c17b8857044e 0x54c036809105fa)) (q (w 0x3d600b851d1596 0x13d401880d70c01 0xa84152867d0292 0xbdc38780f5046a) (w 0x54c04880c905fa 0x5c28e806d1596 0x168c192403190ae 0x8206bc70f03b6)))))))) (q (q (q (q (q (q (w 0xe5c1a5892b004a 0x93406989e70cd6 0x35c06482270476 0x147456580c50122) (w 0x5c5648bdf0682 0x2440a9806d00b2 0x5c018851d1596 0x121403440219a66)) (q (w 0x7442b875f050a 0x3b427980c100ae 0x34cc00b80210192 0x1d92010c095001e) (w 0xb44380846d044e 0x584565880f0682 0xbe414f851d17be 0xa641754025802e))) (q (q (w 0x3ac074807d08ae 0x33434c403180e2 0x2b2c01887b7183a 0x34cc04880170016) (w 0x24425080590d0e 0xd0416884650192 0x14745ef8161101e 0x2b2c01282f9053e)) (q (w 0xb4c0154031802e 0x9401680310132 0x2c5ef81610682 0x2b2c01082f9101e) (w 0x3e00b800f0a3a 0x26345198a370ce5 0x194a00bc0f9088e 0xd32010c0b703a6)))) (q (q (q (w 0xb0c0d14025879e 0xa622e8028805b 0xc63a980030ed1 0x1e202cc0ad0e85) (w 0xbbc3a4406d851e 0x2f3403180e880f3 0xaba02cc2c700b2 0x147c2b581350316)) (q (w 0x246003874080fb 0x2563a380350e6d 0x1bda04cc5030de9 0xec439940ad8172) (w 0x33629187448173 0x1d42069c51d0f95 0x18d409e40d789b6 0x1f9c1238017130a))) (q (q (w 0x1dcc06480c700ee 0x1ca426880330b7e 0x3c09480ff0ef6 0x2b2429a825681eb) (w 0xcc05085bf05f2 0xf8c07f83bd09a2 0x3d6260800f01ea 0xbe4063801f0055)) (q (w 0x16fc00fc80f0192 0xf8c01980f10142 0x1ca41de84d101ea 0x10dc502402b801e) (w 0x1d3c0e580730352 0x286007802b0e0a 0xac38283e30221 0x92015c00f0142))))) (q (q (q (q (w 0x96007855103c2 0x654414806f0215 0x13438c80510282 0x20c5a98069008e) (w 0xa3c05e83af05da 0x20e00781cb00da 0xe140a081950435 0xa425684950032)) (q (w 0x1b404183bf0862 0x15440e583af00fe 0xd82050c00f017a 0x2b2c00b82471a1e) (w 0x28200bc0ff13b6 0x126c07980c90112 0xf0c0b240a1827e 0x17e42d483d7024e))) (q (q (w 0x30c58289290c5a 0x28400785510622 0x285c03540a18056 0x31c03b87e7048e) (w 0x2b2c1de80f10192 0x4fc3aa801d0ebe 0x67c15c40f5809e 0x3e618880c30352)) (q (w 0x1d5403e80f50df2 0x54c027813f0ebe 0xac031801d0142 0x3e42ba407d801e) (w 0xac1de8079002e 0x1f406b800f00fa 0x1e6007802b00c6 0x1f403c802f0e85)))) (q (q (q (w 0x212015c02b00c6 0x72c10781850026 0x3c01587830812 0x1f6052818280f3) (w 0x1ba027c04f0eb5 0x1440a0810b036e 0x6403480470e32 0xa44d1805b0346)) (q (w 0x1b414783df08ba 0x1fc09589c50106 0x9424d83af03e6 0x3c01581cb00f2) (w 0x65401680288033 0xe3c041806d07be 0x324044807f0032 0xebc2a880250396))) (q (q (w 0x1c0c07f849b00f2 0xac027800f0056 0x137a00cc4e700f2 0x5942bd85950662) (w 0xb0c0af83d7024e 0x9cc31680290b52 0x154418887d3160a 0xac00780c3075e)) (q (w 0x1f6a012c01900f2 0x3c00c80250426 0x1d3409780648033 0xac38187830032) (w 0x15ec4198594804b 0x174c21a87a90726 0x10e407882330b56 0x1c0c2a887d314e2)))))) (q (q (q (q (q (w 0x1e0c012875b08b2 0x552012c00f0056 0x3cc1eb80c90112 0x18b405d85a90b56) (w 0x154418887d304e6 0x3c001875b0186 0x1e0c01280030826 0x2c1200cc0190056)) (q (w 0xa0a012c00f04b2 0x6600c802b801e 0x13aa016c00f03f1 0x3c03e40478616) (w 0x24940e68086809f 0x36c18d405b880e 0x217401e83b7068a 0x12f2032c5290b8e))) (q (q (w 0x11a403240698c6a 0x1962948365113e 0xbe438080ef008d 0x832023c365003e) (w 0x12f201ec9c3007a 0x261415b82fd00f6 0x1dc02187e7012a 0x2b2c07880c9018e)) (q (w 0x2fc01c4043801e 0x364010843700df 0x15a010c1a9000a 0x31c03280ab00e6) (w 0x2b2c268844901e6 0x2dc0374057801e 0x13e203805b009e 0x72c02780210df1)))) (q (q (q (w 0x81c37b4021801e 0x6402b80210e86 0xef42688043001e 0x8600780330032) (w 0x10e3fe8269180d 0x26940d3813900d1 0x25b415684770fce 0x3c4064863d003e)) (q (w 0x15e0078acb0bbe 0x8142238b65178d 0x177c224854101e6 0x64010805b9596) (w 0x3c01f86f880cb 0x1bfc02386fc80d3 0x3c10340479596 0x115c2a98d2280df))) (q (q (w 0xbac357838512d6 0x2f7c16a848b0532 0xbe4407870701de 0x1bc37e8047003e) (w 0x13441de80331596 0x19400780690032 0xef4268802100ae 0x14a400780330032)) (q (w 0x7f410d85808043 0x5040368555037a 0x11e00781cb0066 0x6742cb84e30b29) (w 0x99c0db806d03e6 0x12b41c2804702b2 0x22c4c280ab006e 0x1f9c06386c30112))))) (q (q (w 0x92c22481010192 0x72c39285df0bf6 0x1d6c078829d075e 0x64010874d009e) (w 0x20c1df4037801e 0xf940a08a1d02b2 0x1e74059804d061e 0x642ef80bd0532)) (w 0x3c02781cb0066 0xa743a680370f0a 0x378042 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,125350835830836),(1,16980385985),(2,8449478081654073696308),(3,17114497145),(5,66527433515093),(6,2040039),(7,53),(8,14631420108),(9,136903627571347),(10,15101280465),(11,572023680243867713),(12,15369674876),(14,17114521721),(15,31435871789667339840536608),(16,15369674873),(17,62871669742819887916654734),(18,16980418747),(19,67294743410153691381266448413897129988),(20,139103053717710),(21,2040037),(22,15101075640),(23,1139536614907363414),(24,1026926826234871904),(25,15504023604),(26,1035946126090223712),(27,1117018615964155969),(28,9798992004),(30,37783433345943289171796014),(31,1581108),(32,139649050722388),(33,38388006909175855663398956),(34,69826371084375),(36,572023680042541135),(37,67103426624814250409967751),(41,1139516820946296884),(42,1139534415682789589),(44,9335016339795132284992),(45,68727597703255),(49,139102516093015),(51,113260906021007),(53,164714279949974549503727336136980417363972),(54,118209446772902),(55,1843393),(56,1008874494372872279),(64,1040435979876712583),(66,534855084593230300672601129080),(70,1148557008570081332),(72,116556689252436),(76,1013428126543937600),(78,1008875593884500054),(79,564566552341264233518515536020),(81,117107988783156),(82,117107988668468),(83,69521425837995549820977297),(84,139102986444852),(86,1013427578130317376),(87,69824827531329),(90,106115557081140),(92,123159530176599),(96,117656200593472),(97,139101174472756),(102,1026938370905677910),(103,69827377242133),(104,8449622212786879889528),(105,6788973842805157535831),(106,69826370871355),(109,68727664648261),(110,127006345150599),(112,9335169517714511937656),(113,8389140497),(115,136903559970902),(116,1013426472713093184),(117,1143983582907146327),(123,8389304380),(129,125358688600150),(132,1148544913605656640),(134,139104932773974),(136,1135024766794563636),(140,56631627194406),(143,117654522871893),(144,31435244456242097277779972),(146,10773348927599370608644),(147,125905692565556),(150,38085775548871432930517058),(151,9150157083689821593665),(152,1013432525932642388),(161,1121521665903853652),(166,66527366406229),(167,572025876515348512),(169,876630),(177,1139536064412590180),(178,12483674284),(187,138552828133500),(188,572010484829118496),(194,1121514519010517044),(203,7896161332229927927872),(204,101166815035444),(212,12953526324),(216,69825297129531),(217,696337),(220,69825498669118),(229,1466420),(230,1013430327178879126),(241,68725986926624),(242,117112150016204),(243,1139534415615680718),(248,828760198978109492),(249,846774597487591476),(253,1040449725517127830),(258,218258897125408),(263,16711622708),(265,136902151184436),(269,71334556403085101264928918),(271,140204444491991),(272,12953321524),(277,106115221471367),(278,1787976885251342354),(279,4362567697),(283,140202632290356),(291,4362444832),(301,846777896961876020),(304,139100905906228),(306,1139533865390080096),(307,138551351550127),(311,12483698833),(316,106115489890356),(317,4649056922773817245740),(318,14429986868),(321,16711983156),(324,68723839180832),(325,69827377766487),(327,1564844),(337,68177841807427),(345,8302003223650368421972),(346,32038969482772916761436166),(347,2617507847),(351,140204713123892),(356,696385),(358,172881056756119172260660641850780519907334),(371,53882311630898),(373,140202833707198),(375,68177841971287),(383,68727597736013),(385,138555176222816),(394,53332153065504),(398,1148554807130456116),(399,544992186538917895),(404,15053020595190753755202),(406,8389304385),(407,53332421566529),(413,572024229798355023),(414,136901949448244),(426,3173159772537013551108),(427,311992023466418580665611681858),(431,544991085953933380),(434,69827377823823),(435,936860884424458385),(439,2089179),(443,136901815468084),(445,69827377741871),(446,136900204724276),(447,140200685781044),(454,1842020080779714564),(455,139100905914420),(458,136904298897460),(472,712789),(477,140204712501300),(479,990910129817288852),(486,106115489988660),(490,106115221299252),(492,1148524020200898612),(504,7121271972646771007575),(506,69825498636373),(507,140204712902876),(512,572025876515356719),(523,8265010621122144370740),(524,1148519064344625175),(527,563017030409134125),(530,1148557009844371508),(532,9150598491986426708088),(533,1148557008301629492),(537,13503588686185123004494),(539,8449568153646620778548),(540,139102986289204),(543,53332018831392),(546,12348456992),(550,136903627645106),(563,16711876660),(567,1139532216055480416),(572,5704515589),(579,959370087072161844),(588,6308945939),(591,68726725025851),(595,802218696985807417168655343620),(606,10773366968386696036356),(611,1134975282261442644),(613,8322211925),(617,37782953708079925550268453),(641,15101255893),(642,1013423728363749521),(666,57181114834976),(703,66527232172102),(723,4095636594410358423596),(778,534854477731978009061391564837),(779,1139536064413335652),(784,3318039),(785,1842008532686258180),(789,1148555359436914878),(792,57177154953221),(793,3252517),(795,3350821),(798,5838733319),(803,1783483730447679532),(805,1819512527466643500),(806,1842030525603495980),(809,869295895099048086),(811,14499618272979467206722),(825,14942340130748496445506),(827,14610298737421724516418),(864,8264943077023875334207),(905,1117012568181407864),(911,14905541226988472623148),(933,57181383172141),(946,262472305868950137102397882384),(951,544992186539368455),(966,69827377741886),(967,51682885672982),(969,1318934),(979,1824004582758588422),(995,140200082030742),(996,1148519071995133975),(1001,139103590645948),(1005,136903627808952),(1011,262149),(1022,69827377725500),(1031,6912925764),(1032,696352),(1037,490949540766588966),(1042,468429892288651341),(1053,572010485164728385),(1062,9408974512256620175567),(1080,38387896237737305700835372),(1104,4685950429614880342081),(1108,140203706245310),(1133,936844940499099784),(1134,68725181661204),(1135,136904298897592),(1150,314470321470415540720478142508),(1172,139105000005820),(1186,129757943038001),(1209,1135032458745126981),(1218,3173137230899041058820),(1223,572010485097603104),(1229,32039855025576994484535328),(1234,222655533981702),(1236,6778691664),(1242,68725651284027),(1245,16912310332),(1250,1117010915222388856),(1254,1220640),(1256,76170591758970140204089492),(1261,69823350824992),(1279,32038858743756181790359570),(1290,1319061),(1309,8389304402),(1321,563007134804754509),(1322,140204712829133),(1323,127005942497455),(1329,7674638256168252850309),(1355,6778749013),(1360,1148539963119648940),(1365,563003285842878496),(1367,696387),(1369,69827377520690),(1371,794709),(1373,69827377668161),(1377,123709958094993),(1380,8120746052),(1381,991299),(1383,8449599694789078581381),(1393,4362584081),(1407,8389140542),(1412,852035),(1416,15053034108739421585474),(1428,544996034964373574),(1430,140199679279254),(1433,17114456236),(1435,14942254549158349291524),(1449,122060220809414),(1451,314468809722737119636530184196),(1464,4362240017),(1465,1139538264174731440),(1473,57181517152263),(1480,6912925715),(1497,53332622811168),(1510,8120885333),(1520,140202833838225),(1531,122603935899713),(1539,69827377856572),(1540,17114652897),(1574,17114579116),(1593,136349576364152),(1597,1117016417612955768),(1609,127005539819670),(1633,1139547607807819828),(1635,1121519466880598209),(1671,1819512527936528430),(1673,16711876801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756143 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1432984371389 0x1d3401b87030352 0xde00780210396 0x11e0f18aab1335) (w 0x6418a87770e4a 0x13601080f1006e 0x39428280cb0e25 0xa3c0b28c7b020a)) (q (w 0x7945678050809f 0x17403080750852 0x6f40f980230302 0x3441b3804f024e) (w 0x4141ce80210396 0x31c05589cd001e 0x3c400c80e30d86 0x136010804d0eb6))) (q (q (w 0x171c079833b008d 0x11c037875a808f 0xdc39287770032 0x13438180330ee2) (w 0xdfa00cc00f0042 0x10dc00c878518e6 0x72c02687030352 0x3c141800f0042)) (q (w 0x8626580e68033 0x84a01bc00f03e1 0x3c0d44047801e 0x13e00781f2809b) (w 0x29202bc00f0145 0x3c0e5405d801e 0x196007812480c3 0x982034c00f0185)))) (q (q (q (w 0x3c1bb4073801e 0x1e6007837c80eb 0xdfa03dc00f0169 0x3c110407d801e) (w 0x20e007838e80ff 0x9f2043c00f0331 0x3c1dd4095801e 0x28e00782788143)) (q (w 0x27fa052c00f0799 0x3c11b40b3801e 0x60078000816b 0xf6205bc00f0679) (w 0x3c12d40bb801e 0x30e0078cc2817f 0x105a065c00f0979 0x3c20c40d1801e))) (q (q (w 0x366007842481af 0x10e2072c00f0855 0x3c22240e7801e 0x3d600782be81e7) (w 0x121a07cc00f08cd 0x3c01940fb801e 0x3f600781108067 0x2a2029c00f00a5)) (q (w 0x3c00240a9801e 0x406007820e800b 0xf52083c00f0639 0x3c1ca410b801e) (w 0xfe007803e821f 0x232088c00f0309 0x11c016400f801e 0x44e55d873c811b))))) (q (q (q (q (w 0x18dc31181370195 0x26e04d808f0197 0x1bd208bc3030f05 0x24439e411b8566) (w 0x1d340038750823b 0x54c00b87328247 0x64007874107c6 0x51c25380d4802f)) (q (w 0x32c08a806b0cda 0x22c02789db048e 0x134406480890126 0xf8c0a980f100c2) (w 0x147c00787410e12 0x3e00c80330e6e 0x1ad40438105014d 0x4c411780bd00da))) (q (q (w 0x1cc04182a904da 0x18400b800f0466 0x1cfc01983e301e2 0xac39e400f8032) (w 0x10a007c019001e 0x134400bc2890496 0x3c08e814f13b6 0x3ca007c01901e2)) (q (w 0x3c021c10101e2 0x10fc04d8328801f 0x147c26880c90092 0x3c4408800e8093) (w 0x16ac1c9821a801f 0x15443e9892903ce 0x1ce3d380c880db 0xcc3ba814d0f09)))) (q (q (q (w 0x2da043c019023a 0x263c024409b84da 0xcc3a3870d02a6 0x6439881230e9a) (w 0xbc132800f01e2 0xbe007801902ee 0x18cc0328b8300e5 0xa240a786470c96)) (q (w 0x147c4ed8479005e 0x3c4268874d0246 0x1c340a980190e62 0xac00780330e8e) (w 0x1344384801e801f 0x1cf401987370a3e 0xec4078800f0032 0x502007c02b001e))) (q (q (w 0x147c0cb401f84ce 0x1cc2017c6fd0e06 0x3c00c86f5012a 0x1be4032cab70093) (w 0xe040114073801e 0x16540f3845b00da 0x3b41ce8ac304de 0x25c0d980c90d5e)) (q (w 0x2f43828551004a 0x2ca2011c00f090a 0x36c5a988fd05e6 0xf241d085a1074a) (w 0x113c46e823f04a6 0x8c2e3809701ee 0xcc37e86f10092 0x3c37b8073090a)))))) (q (q (q (q (q (w 0x2b403287428047 0x8c04a8019001e 0x9604a874c8047 0x1d42024c00f0e06) (w 0x1c0118707012a 0x8e00780190092 0x3c0198019005d 0x1cca017c02307c6)) (q (w 0xbc026802d01a6 0x6439b8007010e 0x8c5e680230066 0xb41fa875a8067) (w 0x1cf4017804d0046 0x2a82016c0190066 0x21c3e4878f08ca 0x14019873d005a))) (q (q (w 0x64011802f009a 0x16015800f00c2 0x3e07d80bf0071 0x6602b805d0071) (w 0xad2011c0050001 0x13c08a81470076 0xae04487110466 0xd40278c930105)) (q (w 0x2c40a3831f022a 0x1c7c36086210266 0x54c030802b0552 0x2ac3a5808913b6) (w 0x3c406480c700ee 0x143a187530a46 0xd40fd846e8057 0x261416a831f077e)))) (q (q (q (w 0x1c44015801b0242 0x1dc0558089075e 0x148c07880c9018e 0x6e00287430ea6) (w 0x301c015cb1110e1 0x92c3f380270ffa 0xd94325864d01c6 0x6c26385c7029e)) (q (w 0x276c063874b00ee 0x1d6c38885230192 0x3c401187530e66 0x1be200dc00502a6) (w 0x1400d80278002 0x25400280270592 0x6c01187428037 0x18408880848037))) (q (q (w 0x1cca013c4090b6e 0x40400980271022 0x6c01186f901e2 0x3bc08586b88027) (w 0x1f6c39980970192 0x6c0118013008e 0x4c00087428027 0x6e1458013800a)) (q (w 0xfac27a81190165 0xea40dc804505ce 0x19da011c4c908da 0x9e07f8bb3045a) (w 0x114011874b0b4d 0x6c40bc883b004e 0x1ca429289db0932 0x11b43c187690ef6))))) (q (q (q (q (w 0x4ba011c00501fe 0x8e009802300c6 0x9e38180630e09 0x2282011c0130046) (w 0x8c37a87390e12 0x8e00d80130996 0x8c07f810101e5 0xb40618704805b)) (q (w 0x8e009828b0046 0x3f403480530149 0x4c01183e3009a 0x58c3b4401b8036) (w 0x1d6a011c0050ece 0x6c00980710086 0x344c1e980a8805b 0x1d7401686f901a2))) (q (q (w 0x6c00980710eb6 0x276c1028646805b 0x107c078802f829e 0x171c3ab87110ea6) (w 0x4c00d86f9005a 0x2e441664033800a 0x1c4401ac76f0992 0x6c3a980130eae)) (q (w 0x1ec0074039800a 0xe43aa8a570102 0x148c1b282ff050a 0xb43ad8061009a) (w 0x14019801b0ea6 0x6c1f88752805b 0x1d5400280610026 0xcc016800d008e)))) (q (q (q (w 0x6c00980b90036 0x140c16487348027 0x4c24d80310df6 0x185a00dc0050e8a) (w 0x6c1f18023021e 0x6e00280130ed2 0x6c078814f002d 0x5e00d824b0802)) (q (w 0x4c00b806f0df5 0x23c0904017800a 0x25cc23c80c90037 0x1439484c701e2) (w 0x454041804e8047 0xadc39b81471926 0x2240458985063e 0x1c2406487e7018e))) (q (q (w 0x1840788503017a 0x6a011c49b0046 0x3c423c80c905b6 0x5c00980231596) (w 0xaa00dc0170a4a 0x22c3fe8c0700d6 0x3241b2824b0fce 0x276c32685030e12)) (q (w 0x107c00980f1029e 0xcb40a980170b8e 0x6e00b85250036 0x6c04a80990025) (w 0x2a5c21d87648037 0x26a41af88250366 0x4c24d8aaf05b6 0x148c00d801702a6))))))) (q (q (q (q (q (q (w 0xc7c3a3401b802e 0x39c05589851926 0x116406380930116 0x4c3a781030192) (w 0x3c4030870d002e 0x301a011c0050036 0x269401d81211036 0x192c049808b0496)) (q (w 0x107c4ed80c9018e 0x8c2e380cd029e 0x1c3400b86f701e2 0x1bc002801b0e92) (w 0x30c381401b8026 0x3c4408873c8047 0xb620580f88057 0x45c24280550056))) (q (q (w 0x8a018c0130936 0x6c08b80310006 0x1d32001c0130936 0x126c08b8003021a) (w 0x1c0a001c01b0026 0x4c04a85030226 0xc00d8013005a 0x40446f81028007)) (q (w 0x4c00d874d000a 0x3f401340038006 0x126c07480590037 0x343a011cbcd07c6) (w 0xbbc3f38b57166e 0x3c44ed863d0546 0x2cc55940318006 0x1f9c4dd8b570012)))) (q (q (q (w 0x18f42ef824b15fe 0x171c20f80f113b6 0x260188003002e 0x2400180230025) (w 0xc01a80168047 0x3141f483188063 0x10cc07780cf0722 0x195c35182050d02)) (q (w 0x4c24d86730cee 0xbfc1b280310b8e 0xc600180170a4a 0x10f43c6837b0079) (w 0x1bc37f803108e2 0xc2e380131596 0x14ca004c0090046 0x298c5b9805101ba))) (q (q (w 0x6dc02f836711b6 0xa54030839d020a 0x26945b84023800a 0x1d2c001863d0e3e) (w 0x39c01186c315c6 0x1ddc00183e301c2 0x1bc38180f10e4a 0x2400b85270026)) (q (w 0x171c20f802e8047 0xc00b80230f06 0x1c0c07887250eee 0x26004801300de) (w 0x40446f80af0285 0xc00483e30026 0x203c0014023800a 0x1bf200bc01705b6))))) (q (q (q (q (w 0x50c011801700de 0x24006810111be 0x1400183e30026 0x80c00f800e8007) (w 0x404030800d016e 0x4424883f68013 0x29540508b330052 0x2d406f80ba801b)) (q (w 0x3e381804d00fa 0x4031805b0f0d 0xaa2008c0050006 0x1e411980190136) (w 0x3c4008878500ea 0x4ec11540118006 0x28c01b807b0032 0x1840088707009a))) (q (q (w 0x4600180410ebe 0x4e5298aab06ad 0x14d41c6832f0651 0x31c5658001062a) (w 0x1429480c90c62 0x2b241f384d2802f 0x1d7430a849f136a 0x2cc00b8753013a)) (q (w 0x8cc15489bb04f6 0x6ac0d38115009e 0x2cb40998149028e 0x31c0558077001a) (w 0x14a420980c90112 0x18400885b7003a 0x36002800301e2 0x4a00bc0f501b1)))) (q (q (q (w 0xc5439287710992 0x1400187670a4e 0x16ac5fb862a8027 0x374454801913a2) (w 0x104c3c180130ae2 0xa6400b80f100c2 0x24002800107c6 0x4e14c8017053a)) (q (w 0xa6400980090eb5 0x4414e800d002e 0xfc02d8026801b 0xc00e80c10b6e) (w 0x6c09687548027 0x18c00987530212 0x16dc00e8acb0182 0x41a009c0050006))) (q (q (w 0x1f1c00480b501be 0x3c08080610532 0x440068013002e 0x61f180008013) (w 0x2408e87330286 0x27a004c003000a 0x141d78407039a 0x135c1f38ac8801b)) (q (w 0x82c099814709a6 0x3ac13d849f136a 0x69c059800d0ea2 0xab4055807704da) (w 0x8cc063874b0552 0x1dfc0648089009e 0x3c4030876b0a4e 0x1e12006c0050006)))))) (q (q (q (q (w 0x1d04020800d021e 0x522006c0030012 0x54099855b128a 0xdbc5968c4d05d6) (w 0x184299848b0532 0x3c406380ab0a52 0x340878c09000a 0x12c0a0400f8012)) (q (w 0xa641b78b2d00ce 0x31345f0815902b6 0x213424580ab0852 0x3940308533018e) (w 0x3c6048005021e 0x3e0788009001a 0x3c08e821f0285 0xc0028009001a))) (q (q (w 0x1fc50a8036801b 0x340208707009a 0x1bf2007c00300c2 0xc37d8027025a) (w 0x35c3c94011800a 0x42009c04d00fe 0x2c2406080131812 0xc087801d0a52)) (q (w 0x4403787028023 0x46c0a14011821e 0x3c008811d0122 0xc0028009001a) (w 0xd52006c3bd0013 0x3242bf80c7011e 0x149400580f108f2 0x1cb43b587070f0a)))) (q (q (q (w 0x3e00280030012 0x3c003802b0e05 0x14000400f801a 0x44016875e8023) (w 0x22008c00f0006 0x437c40138592 0x4410f80050026 0x47c3a24001801e)) (q (w 0x4600280090002 0x3c0008a3b0041 0x600480110746 0x343b580070ecd) (w 0x48a002c003000a 0x1e14292800b012a 0x40018009000a 0x1c0124005801a))) (q (w 0xec40068001000a 0x18422640058012 0xc00080050182 0xf8c66340038026) (w 0x3400080050006 0xc04680008007 0xa 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h14 h15 h20 h28 h36 h44 h58 h59 h64 h76 h78 h79 h81 h91 h100 h120 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2756143 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u91 Z1378 91),(R Z2220 u123 123),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z443 65),Z1583,Z2413,Z3690⟩,⟨Z797,Z1785,Z2623,Z4074⟩,⟨(R u85 Z1110 85),(R u101 Z2000 101),Z2858,Z4161⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1475 85),(R u37 Z2290 37),Z3326⟩,⟨Z479,Z1609,Z2444,Z3823⟩,⟨Z901,(R u37 Z1875 37),(R u36 (R u20 Z2657 20) 36),Z4093⟩,⟨(R u85 Z1171 85),Z2064,(R u57 Z2926 57),(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1511,Z2341,Z3506⟩,⟨(R u12 Z566 12),(R Z1658 u128 128),(R Z2485 u128 128),Z3913⟩,⟨(R (R Z985 u81 81) u84 84),(R u37 Z1906 37),(R u101 (R u85 Z2742 85) 101),Z4123⟩,⟨(R Z1229 u84 84),Z2135,(R (R Z3102 u122 122) u123 123),(R Z1229 u84 84)⟩⟩,⟨⟨(R u79 Z335 79),Z1544,(R Z2379 u78 78),Z3611⟩,⟨(R u79 Z768 79),Z1729,Z2579,Z4041⟩,⟨(R u85 Z1068 85),(R u37 Z1960 37),Z2798,Z4141⟩,⟨Z1319,(R Z2169 u122 122),Z3166,Z1319⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R u91 Z1392 91) u123 123),Z2252,(R (R Z3258 u123 123) u128 128)⟩,⟨Z459,(R u79 Z1587 79),(R u79 Z2417 79),Z3754⟩,⟨Z823,Z1810,Z2639,Z4081⟩,⟨(R u21 Z1130 21),(R u36 Z2018 36),(R u120 Z2892 120),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1487 85),(R u101 Z2313 101),Z3422⟩,⟨(R (R Z507 u76 76) u78 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3866⟩,⟨Z928,(R u37 (R Z1888 u5 5) 37),(R u36 (R u20 Z2667 20) 36),Z4099⟩,⟨(R u20 Z1188 20),(R u57 Z2076 57),(R u121 Z2939 121),(R u20 Z1188 20)⟩⟩,⟨⟨(R u65 Z127 65),Z1515,(R u14 Z2345 14),Z3522⟩,⟨(R (R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3983⟩,⟨(R (R (R u20 (R Z1014 u4 4) 20) u28 28) u148 148),(R u37 Z1911 37),Z2770,Z4127⟩,⟨(R Z1256 u27 27),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3111 57),(R Z1256 u27 27)⟩⟩,⟨⟨Z373,(R Z1551 u78 78),Z2385,Z3635⟩,⟨(R u79 Z775 79),Z1756,(R Z2588 u122 122),Z4045⟩,⟨(R u21 Z1077 21),(R u37 Z1971 37),Z2823,Z4146⟩,⟨Z1328,Z2188,(R (R Z3183 u58 58) u190 190),Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z1427 91),(R (R Z2273 u76 76) u100 100),(R Z3263 u123 123)⟩,⟨Z469,(R u91 Z1592 91),(R u79 Z2424 79),Z3774⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1815 u100 100),(R Z2645 u123 123),Z4085⟩,⟨(R u21 Z1142 21),(R Z2035 u56 56),(R (R u120 Z2907 120) u128 128),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1496,Z2329,Z3488⟩,⟨(R (R Z538 u15 15) u27 27),Z1643,Z2465,Z3904⟩,⟨(R (R Z933 u81 81) u84 84),(R u101 Z1892 101),(R u120 Z2684 120),Z4114⟩,⟨(R Z1206 u56 56),(R u121 Z2096 121),(R u121 Z2943 121),(R Z1206 u56 56)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R u14 Z1519 14),Z2356,Z3546⟩,⟨(R u14 Z684 14),(R u101 (R u65 Z1703 65) 101),Z2541,Z4011⟩,⟨(R u21 Z1050 21),(R u101 Z1934 101),(R u120 Z2790 120),Z4132⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2154,(R u121 Z3132 121),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z403,Z1562,Z2394,Z3645⟩,⟨(R u14 (R u12 Z789 12) 14),(R Z1761 u100 100),(R Z2593 u122 122),Z4065⟩,⟨(R u21 Z1083 21),(R u101 Z1985 101),(R u120 Z2837 120),Z4151⟩,⟨(R Z1338 u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3205 u122 122) u128 128),(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u21 Z1449 21),(R u37 Z2278 37),Z3321⟩,⟨(R u12 Z473 12),(R u91 (R u79 Z1598 79) 91),(R u79 Z2428 79),Z3817⟩,⟨(R u20 Z896 20),(R (R (R u36 (R Z1843 u4 4) 36) u44 44) u164 164),(R u36 Z2650 36),Z4089⟩,⟨(R u85 Z1166 85),(R u120 Z2051 120),(R (R u120 Z2911 120) u128 128),(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z99 1),Z1504,Z2335,Z3498⟩,⟨(R u91 (R u79 Z555 79) 91),(R Z1654 u128 128),Z2479,Z3909⟩,⟨(R Z962 u27 27),(R u101 Z1898 101),(R u37 (R u21 Z2716 21) 37),Z4118⟩,⟨Z1222,(R u121 Z2109 121),Z3098,Z1222⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z1533,Z2367,Z3560⟩,⟨(R (R u14 Z692 14) u142 142),(R u36 Z1724 36),(R (R Z2562 u58 58) u178 178),Z4036⟩,⟨(R u85 Z1060 85),(R u101 Z1939 101),(R u120 Z2794 120),Z4136⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2164 u122 122),(R u121 Z3144 121),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z1578 u15 15) u27 27),(R Z2408 u15 15),Z3666⟩,⟨(R u14 Z793 14),(R u36 Z1773 36),(R (R Z2616 u59 59) u179 179),Z4070⟩,⟨(R u85 Z1106 85),(R u101 Z1995 101),(R u120 Z2841 120),Z4157⟩,⟨(R u91 Z1369 91),Z2205,(R (R Z3210 u122 122) u128 128),(R u91 Z1369 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R u91 Z1389 91) u123 123),(R Z2221 u123 123),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z447 65),(R u91 Z1584 91),Z2414,Z3694⟩,⟨(R u79 Z811 79),Z1791,Z2626,Z4076⟩,⟨(R u85 Z1111 85),Z2009,(R u120 Z2886 120),Z4165⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1478 85),(R u101 Z2304 101),Z3327⟩,⟨Z495,Z1614,Z2450,Z3824⟩,⟨Z903,(R u37 Z1880 37),(R u36 Z2661 36),Z4094⟩,⟨Z1180,(R u57 Z2067 57),(R u57 Z2927 57),Z1180⟩⟩,⟨⟨(R u65 Z117 65),(R u14 Z1512 14),(R u14 Z2342 14),Z3517⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1659,(R Z2486 u128 128),Z3915⟩,⟨(R u20 Z990 20),(R u37 Z1907 37),(R u101 (R u85 Z2745 85) 101),Z4124⟩,⟨Z1235,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3103 u123 123) u128 128),Z1235⟩⟩,⟨⟨(R u79 Z343 79),(R Z1547 u78 78),(R Z2380 u78 78),Z3612⟩,⟨(R u79 Z771 79),Z1732,Z2580,Z4042⟩,⟨(R u85 Z1073 85),(R u37 Z1961 37),Z2799,Z4142⟩,⟨Z1322,Z2170,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1322⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u91 Z1393 91) u123 123),Z2255,(R (R Z3259 u123 123) u128 128)⟩,⟨(R u14 (R u12 Z460 12) 14),Z1588,(R u79 Z2418 79),Z3755⟩,⟨(R (R Z829 u76 76) u78 78),Z1811,(R Z2641 u123 123),Z4082⟩,⟨(R u21 Z1131 21),(R u36 Z2022 36),(R u120 Z2897 120),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1488 85),(R u101 Z2320 101),Z3427⟩,⟨Z512,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3868⟩,⟨Z929,(R u101 Z1889 101),(R u120 Z2674 120),Z4100⟩,⟨(R u20 Z1193 20),(R u57 Z2080 57),(R u121 Z2940 121),(R u20 Z1193 20)⟩⟩,⟨⟨(R u65 Z128 65),(R u14 Z1516 14),Z2346,Z3524⟩,⟨(R u79 Z660 79),(R u37 (R u1 Z1678 1) 37),Z2511,Z3989⟩,⟨(R (R (R u20 (R Z1015 u4 4) 20) u28 28) u148 148),(R u37 Z1913 37),Z2771,Z4128⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2144,(R u57 Z3112 57),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R (R Z375 u4 4) u136 136),(R Z1552 u78 78),Z2387,Z3639⟩,⟨(R u79 Z776 79),Z1757,(R Z2589 u122 122),Z4047⟩,⟨(R u21 Z1078 21),(R u37 Z1972 37),Z2824,Z4147⟩,⟨Z1331,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190),Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1433,(R (R Z2274 u76 76) u100 100),Z3317⟩,⟨(R u14 (R u12 Z470 12) 14),(R u79 Z1595 79),Z2425,Z3810⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1819 36),(R Z2646 u123 123),Z4086⟩,⟨(R u21 Z1144 21),(R u120 Z2045 120),(R u120 Z2908 120),(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1500,Z2330,Z3491⟩,⟨(R u91 (R u79 Z550 79) 91),Z1644,Z2468,Z3905⟩,⟨Z936,(R u101 Z1894 101),(R (R Z2697 u84 84) u100 100),Z4115⟩,⟨Z1216,(R u121 Z2100 121),(R u121 Z2944 121),Z1216⟩⟩,⟨⟨(R Z270 u5 5),(R u14 Z1520 14),Z2358,Z3551⟩,⟨(R u14 Z687 14),(R u101 (R u65 Z1704 65) 101),Z2548,Z4013⟩,⟨(R u21 Z1052 21),(R u101 Z1936 101),(R u120 Z2791 120),Z4133⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2156,(R u121 Z3137 121),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨Z404,(R (R Z1574 u15 15) u27 27),Z2399,Z3661⟩,⟨(R u14 (R u12 Z790 12) 14),Z1765,Z2594,Z4066⟩,⟨(R u21 Z1085 21),(R u101 Z1986 101),(R u120 Z2838 120),Z4152⟩,⟨(R Z1339 u122 122),Z2198,(R (R Z3206 u122 122) u128 128),(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1452 21),(R u37 Z2281 37),Z3322⟩,⟨(R u12 Z474 12),(R u79 Z1599 79),Z2435,Z3818⟩,⟨(R u20 Z897 20),(R (R (R u36 (R Z1844 u4 4) 36) u44 44) u164 164),(R u20 Z2651 20),Z4090⟩,⟨(R u85 Z1167 85),Z2052,(R u57 Z2923 57),(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u14 Z1506 14),(R u14 Z2336 14),Z3500⟩,⟨(R u79 Z556 79),(R Z1655 u128 128),(R Z2482 u128 128),Z3910⟩,⟨(R u91 Z979 91),(R u101 Z1901 101),(R u37 (R u21 Z2719 21) 37),Z4119⟩,⟨(R u120 Z1223 120),Z2112,(R (R (R Z3099 u122 122) u123 123) u128 128),(R u120 Z1223 120)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1537,Z2369,Z3606⟩,⟨(R u79 Z751 79),(R u36 Z1726 36),(R (R Z2563 u58 58) u178 178),Z4037⟩,⟨(R u85 Z1062 85),Z1957,(R u120 Z2795 120),Z4138⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2166 u122 122),(R u121 Z3150 121),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z429 u137 137),(R (R Z1579 u15 15) u27 27),Z2409,Z3668⟩,⟨(R u12 Z794 12),(R u36 Z1774 36),(R (R Z2618 u59 59) u179 179),Z4071⟩,⟨(R u85 Z1107 85),(R u101 Z1996 101),(R u120 Z2842 120),Z4158⟩,⟨(R u91 Z1372 91),Z2211,Z3211,(R u91 Z1372 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R u91 Z1390 91) u123 123),(R Z2222 u123 123),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z450 65),(R u91 (R u79 Z1585 79) 91),(R u79 Z2415 79),Z3697⟩,⟨(R u79 Z812 79),Z1808,Z2630,Z4077⟩,⟨Z1128,Z2011,(R u120 Z2888 120),Z4166⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1481 85),(R u101 Z2307 101),Z3328⟩,⟨Z505,Z1620,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3825⟩,⟨Z908,(R u37 Z1882 37),(R u20 Z2662 20),Z4097⟩,⟨Z1182,(R u57 Z2070 57),(R u57 Z2928 57),Z1182⟩⟩,⟨⟨(R u65 Z118 65),Z1513,Z2343,Z3519⟩,⟨(R (R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),(R Z2487 u128 128),Z3916⟩,⟨(R (R (R u20 Z1011 20) u28 28) u148 148),(R u37 Z1908 37),(R u101 (R u85 Z2746 85) 101),Z4125⟩,⟨(R u57 Z1242 57),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3105,(R u57 Z1242 57)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1549 u78 78),Z2382,Z3613⟩,⟨(R u79 Z773 79),Z1737,Z2583,Z4043⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1969 37),Z2804,Z4143⟩,⟨Z1325,Z2181,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u91 Z1421 91),Z2261,(R (R Z3260 u123 123) u128 128)⟩,⟨(R u12 Z462 12),(R u79 Z1589 79),Z2420,Z3756⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1813 u100 100),(R Z2642 u123 123),Z4083⟩,⟨(R u21 Z1133 21),(R u36 Z2024 36),(R u120 Z2898 120),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1490 85),(R u101 Z2322 101),Z3428⟩,⟨(R u12 Z516 12),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3901⟩,⟨(R (R Z930 u81 81) u84 84),(R u101 Z1890 101),Z2675,Z4101⟩,⟨(R u20 Z1194 20),Z2086,(R u121 Z2941 121),(R u20 Z1194 20)⟩⟩,⟨⟨(R u65 Z129 65),(R u14 Z1517 14),(R u14 Z2347 14),Z3525⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3997⟩,⟨(R u21 Z1046 21),(R u101 Z1932 101),(R Z2776 u56 56),Z4130⟩,⟨(R u121 Z1268 121),Z2145,(R u57 Z3117 57),(R u121 Z1268 121)⟩⟩,⟨⟨(R (R Z379 u4 4) u136 136),Z1553,Z2388,Z3641⟩,⟨Z777,Z1758,(R Z2591 u122 122),Z4048⟩,⟨(R u21 Z1080 21),(R u37 Z1974 37),(R Z2829 u56 56),Z4148⟩,⟨(R Z1336 u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3193,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1446 u76 76) u84 84),(R (R Z2275 u76 76) u100 100),Z3318⟩,⟨(R u14 (R u12 Z471 12) 14),(R u91 (R u79 Z1596 79) 91),(R u79 Z2426 79),Z3811⟩,⟨Z883,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2647,Z4087⟩,⟨(R u85 Z1156 85),Z2046,(R (R u120 Z2909 120) u128 128),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1501,Z2332,Z3495⟩,⟨(R u79 Z551 79),Z1646,Z2472,Z3907⟩,⟨(R u20 Z943 20),(R u101 Z1895 101),Z2700,Z4116⟩,⟨(R u120 Z1217 120),(R u121 Z2102 121),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u120 Z1217 120)⟩⟩,⟨⟨Z286,Z1527,Z2361,Z3557⟩,⟨(R u14 Z688 14),Z1712,Z2551,Z4015⟩,⟨(R u21 Z1057 21),(R u101 Z1937 101),(R u120 Z2792 120),Z4134⟩,⟨Z1288,Z2158,(R u121 Z3138 121),Z1288⟩⟩,⟨⟨Z405,(R Z1575 u27 27),(R Z2404 u15 15),Z3663⟩,⟨(R u14 Z791 14),(R u36 Z1770 36),Z2613,Z4068⟩,⟨(R u85 Z1103 85),(R u101 Z1987 101),(R u120 Z2839 120),Z4153⟩,⟨(R Z1340 u122 122),Z2201,(R (R Z3207 u122 122) u128 128),(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1458 21),(R u37 Z2284 37),Z3323⟩,⟨(R u12 Z475 12),Z1606,Z2437,Z3820⟩,⟨(R u20 Z898 20),(R u37 Z1873 37),(R u36 Z2655 36),Z4091⟩,⟨(R u85 Z1168 85),(R u120 Z2057 120),(R u57 Z2924 57),(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1507,(R u14 Z2339 14),Z3501⟩,⟨(R u91 (R u79 Z557 79) 91),(R Z1656 u128 128),Z2483,Z3911⟩,⟨(R u91 Z980 91),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2720 21) 37),Z4121⟩,⟨(R u120 Z1224 120),Z2117,(R (R (R Z3100 u122 122) u123 123) u128 128),(R u120 Z1224 120)⟩⟩,⟨⟨(R u79 Z331 79),Z1539,Z2372,Z3608⟩,⟨(R u79 Z755 79),(R u36 Z1727 36),(R (R Z2565 u58 58) u178 178),Z4039⟩,⟨(R u85 Z1064 85),Z1958,Z2796,Z4139⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2167 u122 122),Z3155,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z434 65),(R u91 Z1580 91),Z2411,Z3670⟩,⟨(R u12 Z795 12),(R u36 Z1775 36),(R (R Z2619 u59 59) u179 179),Z4072⟩,⟨(R u85 Z1108 85),(R u101 Z1997 101),Z2850,Z4159⟩,⟨(R u91 Z1373 91),(R Z2217 u123 123),Z3231,(R u91 Z1373 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R u91 Z1391 91) u123 123),Z2250,(R (R Z3237 u59 59) u191 191)⟩,⟨Z455,(R u91 Z1586 91),Z2416,Z3752⟩,⟨(R u79 Z813 79),Z1809,Z2636,Z4078⟩,⟨Z1129,(R u36 Z2016 36),(R u120 Z2889 120),Z4167⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1482 85),(R u101 Z2311 101),Z3375⟩,⟨(R (R Z506 u76 76) u78 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2457 u44 44) u176 176),Z3854⟩,⟨Z927,(R u37 Z1885 37),(R u36 (R u20 Z2663 20) 36),Z4098⟩,⟨(R u20 Z1187 20),(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u20 Z1187 20)⟩⟩,⟨⟨(R u65 Z126 65),(R u14 Z1514 14),(R u14 Z2344 14),Z3521⟩,⟨(R (R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),Z2488,Z3917⟩,⟨(R (R (R u20 (R Z1013 u4 4) 20) u28 28) u148 148),(R u37 Z1910 37),Z2753,Z4126⟩,⟨(R u57 Z1245 57),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3106 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R Z349 u69 69),(R Z1550 u78 78),Z2383,Z3632⟩,⟨(R u79 Z774 79),Z1755,Z2586,Z4044⟩,⟨Z1076,(R u37 Z1970 37),Z2806,Z4145⟩,⟨Z1326,Z2185,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1326⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u91 Z1424 91),(R (R Z2271 u76 76) u100 100),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u12 Z463 12),(R u91 (R u79 Z1591 79) 91),(R u79 Z2421 79),Z3757⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1814 u100 100),(R Z2644 u123 123),Z4084⟩,⟨(R u21 Z1140 21),(R u36 Z2029 36),(R (R u120 Z2906 120) u128 128),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1493 85),Z2325,Z3430⟩,⟨(R u12 Z521 12),Z1635,Z2462,Z3903⟩,⟨(R (R Z932 u81 81) u84 84),(R u101 Z1891 101),(R u120 Z2678 120),Z4102⟩,⟨(R u20 Z1199 20),(R u121 Z2093 121),(R u121 Z2942 121),(R u20 Z1199 20)⟩⟩,⟨⟨(R u65 Z130 65),Z1518,(R u14 Z2348 14),Z3545⟩,⟨(R u14 Z683 14),(R u101 (R u65 Z1698 65) 101),(R Z2537 u81 81),Z4001⟩,⟨(R u21 Z1049 21),(R u101 Z1933 101),(R Z2777 u56 56),Z4131⟩,⟨(R u121 Z1271 121),Z2147,(R u57 Z3118 57),(R u121 Z1271 121)⟩⟩,⟨⟨Z402,Z1557,Z2390,Z3644⟩,⟨(R u14 (R u12 Z788 12) 14),(R Z1760 u100 100),(R Z2592 u122 122),Z4049⟩,⟨(R u21 Z1081 21),(R Z1983 u167 167),(R Z2830 u56 56),Z4149⟩,⟨(R Z1337 u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3194,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1447,Z2276,Z3319⟩,⟨(R u14 (R u12 Z472 12) 14),(R u91 Z1597 91),(R u79 Z2427 79),Z3816⟩,⟨(R u20 Z894 20),(R (R (R u36 (R Z1842 u4 4) 36) u44 44) u164 164),Z2649,Z4088⟩,⟨(R u85 Z1157 85),(R u120 Z2047 120),(R (R u120 Z2910 120) u128 128),(R u85 Z1157 85)⟩⟩,⟨⟨Z88,(R u14 Z1503 14),(R u14 Z2333 14),Z3496⟩,⟨(R u91 Z554 91),Z1653,Z2474,Z3908⟩,⟨(R u20 Z946 20),(R u101 Z1896 101),(R u37 (R u21 Z2710 21) 37),Z4117⟩,⟨(R u120 Z1218 120),(R u121 Z2106 121),Z3052,(R u120 Z1218 120)⟩⟩,⟨⟨Z289,Z1530,Z2366,Z3559⟩,⟨(R u14 Z689 14),(R u36 Z1723 36),Z2560,Z4035⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),(R u120 Z2793 120),Z4135⟩,⟨Z1305,Z2161,(R u121 Z3143 121),Z1305⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1576 u15 15) u27 27),(R Z2406 u15 15),Z3665⟩,⟨(R u14 Z792 14),(R u36 Z1771 36),(R (R Z2615 u59 59) u179 179),Z4069⟩,⟨(R u85 Z1104 85),(R u101 Z1988 101),(R u120 Z2840 120),Z4156⟩,⟨(R u91 Z1368 91),Z2203,(R Z3209 u122 122),(R u91 Z1368 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1461 21),(R u37 Z2287 37),Z3325⟩,⟨(R u14 Z478 14),Z1608,Z2439,Z3821⟩,⟨(R u20 Z899 20),(R u37 Z1874 37),(R u20 Z2656 20),Z4092⟩,⟨(R u85 Z1170 85),(R Z2059 u100 100),(R u57 Z2925 57),(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u14 Z1510 14),Z2340,Z3505⟩,⟨(R u91 Z558 91),(R Z1657 u128 128),(R Z2484 u128 128),Z3912⟩,⟨(R u91 Z982 91),Z1905,(R u101 (R u85 Z2736 85) 101),Z4122⟩,⟨(R u120 Z1228 120),Z2124,(R (R (R Z3101 u122 122) u123 123) u128 128),(R u120 Z1228 120)⟩⟩,⟨⟨(R u79 Z334 79),Z1541,(R Z2377 u78 78),Z3610⟩,⟨(R u79 Z757 79),(R u36 Z1728 36),(R (R Z2567 u58 58) u178 178),Z4040⟩,⟨(R u85 Z1066 85),(R u37 Z1959 37),Z2797,Z4140⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2168 u122 122),Z3158,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z441 65),(R u79 Z1582 79),(R u79 Z2412 79),Z3689⟩,⟨(R u12 Z796 12),Z1782,(R (R Z2620 u59 59) u179 179),Z4073⟩,⟨(R u85 Z1109 85),(R u101 Z1998 101),Z2851,Z4160⟩,⟨(R u91 Z1375 91),(R Z2219 u123 123),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u91 Z1375 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
