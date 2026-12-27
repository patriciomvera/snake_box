import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2692197 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 6778560517) (lf 1859763) (lf 11274731560)) (node (lf 103364630364300) (lf 7584096337) (lf 3178761) (lf 876630)) (node (lf 10994736881380318609442) (lf 1826911) (lf 3391829) (lf 10994736881380318609442)) (node (lf 12148162724) (lf 893035) (lf 3359103) (lf 12148162724))) (node (node (lf 4765048839) (lf 180324605132808) (lf 16980598971) (lf 116560312827956)) (node (lf 1368227) (lf 186923151433748) (lf 3424553) (lf 16644866148)) (node (lf 15906218149) (lf 1585320401323032608) (lf 3211615) (lf 15906218149)) (node (lf 4094124085) (lf 110016824868412175078228012) (lf 15436218384) (lf 4094124085))) (node (node (lf 918828892453707908) (lf 6241755205) (lf 1139548160517701820) (lf 1884214)) (node (lf 99517413499013) (lf 136354476007636) (lf 3359031) (lf 99517413499013)) (node (lf 1450033) (lf 1603336999258325028) (lf 3457381) (lf 1450033)) (node (lf 139100905971869) (lf 132507192058031) (lf 131951865233436) (lf 139100905971869))) (node (node (lf 46732801187861) (lf 5302181903) (lf 141304157569248) (lf 16107724912)) (node (lf 26940786663433) (lf 68725718556701) (lf 3211591) (lf 26940786663433)) (node (lf 1466419) (lf 9076843046387410583718) (lf 3506545) (lf 1466419)) (node (lf 175926021685280) (lf 8892402629997261095088) (lf 15033172003) (lf 175926021685280)))) (node (node (node (lf 1409359877) (lf 117111747289221) (lf 1153058410315186392) (lf 11274993704)) (node (lf 1269903) (lf 132506252353743) (lf 3293467) (lf 16912449622)) (node (lf 1433763) (lf 6510338135) (lf 3539285) (lf 1433763)) (node (lf 170428463505458) (lf 1941739) (lf 3473791) (lf 170428463505458))) (node (node (lf 2751602697) (lf 745551) (lf 1711436586065690716) (lf 15436513332)) (node (lf 29140078370853) (lf 120960776315090) (lf 3162411) (lf 16108011632)) (node (lf 3288719399) (lf 1153045214564942032) (lf 3440993) (lf 3288719399)) (node (lf 4094074909) (lf 139104396091565) (lf 138548129792016) (lf 4094074909))) (node (node (lf 1187857) (lf 14832771277) (lf 7449862207) (lf 16912449590)) (node (lf 8412490009117514285188) (lf 14698569883) (lf 3506487) (lf 8412490009117514285188)) (node (lf 7583703085) (lf 130307497435301) (lf 3309933) (lf 7583703085)) (node (lf 1135011022429847708) (lf 62129856946257) (lf 11275624488) (lf 1135011022429847708))) (node (node (lf 1769608) (lf 14966989007) (lf 3195139) (lf 16913031292)) (node (lf 1333091880732508168) (lf 123709890977949) (lf 3424585) (lf 1333091880732508168)) (node (lf 12550840499) (lf 136904835916005) (lf 3539315) (lf 12550840499)) (node (lf 565315) (lf 1007715) (lf 1884195) (lf 565315)))) (node (node (node (lf 11074084997) (lf 1630279) (lf 140754200363224) (lf 11275165736)) (node (lf 6509830161) (lf 123709085556881) (lf 3326241) (lf 15772418144)) (node (lf 1417261) (lf 12913153249393756520526) (lf 3473751) (lf 1417261)) (node (lf 4228358203) (lf 1941613) (lf 10939924496) (lf 4228358203))) (node (node (lf 11342520453) (lf 1695939) (lf 1711436585126035516) (lf 16644472884)) (node (lf 55528894341157) (lf 188022797295686) (lf 3326251) (lf 16108052592)) (node (lf 7449468943) (lf 13060772240729089523746) (lf 3539297) (lf 7449468943)) (node (lf 8389107741) (lf 9298240007368015970476) (lf 10469425180) (lf 8389107741))) (node (node (lf 936828446616682632) (lf 13758931085) (lf 210014103650366) (lf 15033172035)) (node (lf 10846892702916925472774) (lf 68725718605909) (lf 3350935) (lf 10846892702916925472774)) (node (lf 7583703057) (lf 1062975421309026468) (lf 3244399) (lf 7583703057)) (node (lf 516143) (lf 13577312605488510795824) (lf 1335350) (lf 516143))) (node (node (lf 14698127515) (lf 14966972559) (lf 3326211) (lf 15436775508)) (node (lf 792726454291169416) (lf 123709890928845) (lf 3162443) (lf 792726454291169416)) (node (lf 33538661720085) (lf 136904835915945) (lf 3219847) (lf 33538661720085)) (node (lf 1630403) (lf 2056439) (lf 1925283) (lf 1630403)))) (node (node (node (lf 13221798021) (lf 13826056386) (lf 8389615675) (lf 138549740404776)) (node (lf 319523) (lf 119860996235458) (lf 3309863) (lf 15436906596)) (node (lf 11879686309) (lf 53332690051105) (lf 3440987) (lf 11879686309)) (node (lf 16845889723) (lf 68727060930605) (lf 13087408144) (lf 16845889723))) (node (node (lf 112710479126669) (lf 1053962173398220994) (lf 139104127525053) (lf 14227767350)) (node (lf 125905692598437) (lf 136904298930389) (lf 3424565) (lf 16644964464)) (node (lf 16040468655) (lf 59930162520101) (lf 3342691) (lf 16040468655)) (node (lf 139100906021045) (lf 7584210991) (lf 123155772080156) (lf 139100906021045))) (node (node (lf 936845489248239752) (lf 5436465223) (lf 141304224686305) (lf 1884227)) (node (lf 126455515504802) (lf 53332555767837) (lf 3473729) (lf 126455515504802)) (node (lf 97318390276241) (lf 131407143297191) (lf 3408241) (lf 97318390276241)) (node (lf 4228358177) (lf 132507192107185) (lf 14227767331) (lf 4228358177))) (node (node (lf 51129505521685) (lf 62128917192783) (lf 3482023) (lf 138552693194836)) (node (lf 1044931881915941000) (lf 123709890863261) (lf 3293515) (lf 1044931881915941000)) (node (lf 1387141674136010772) (lf 136905372803241) (lf 3441021) (lf 1387141674136010772)) (node (lf 5704884293) (lf 2056419) (lf 2031779) (lf 5704884293))))) (node (node (node (node (lf 1335429) (lf 55531042086981) (lf 1728691) (lf 11274838056)) (node (lf 120956816408716) (lf 6510223377) (lf 3244303) (lf 1925206)) (node (lf 1433773) (lf 53332690034775) (lf 3424597) (lf 1433773)) (node (lf 103366241173668) (lf 909419) (lf 3383707) (lf 103366241173668))) (node (node (lf 1122313) (lf 180325276237832) (lf 1135045110511911098) (lf 12080300084)) (node (lf 1466531) (lf 186922681532436) (lf 3457321) (lf 138553766936676)) (node (lf 15906349229) (lf 123710025179345) (lf 3318163) (lf 15906349229)) (node (lf 4094124061) (lf 139104396091621) (lf 15771762704) (lf 4094124061))) (node (node (lf 1216014781417381894) (lf 7315497029) (lf 1153060608667254972) (lf 876598)) (node (lf 125906229502117) (lf 6376104027) (lf 3408183) (lf 125906229502117)) (node (lf 3288719401) (lf 1603340847750348836) (lf 3506533) (lf 3288719401)) (node (lf 139100905906333) (lf 131407143362735) (lf 16644276252) (lf 139100905906333))) (node (node (lf 46732801122309) (lf 7449862223) (lf 141303889133792) (lf 2031683)) (node (lf 10920688686960707141640) (lf 105181121531399715726917660) (lf 3227975) (lf 10920688686960707141640)) (node (lf 3691421747) (lf 9076870068535266164902) (lf 3539313) (lf 3691421747)) (node (lf 1441185969645944864) (lf 9445818464107209818288) (lf 15033720928) (lf 1441185969645944864)))) (node (node (node (lf 2483200005) (lf 125908377182341) (lf 140754200477928) (lf 123156577386536)) (node (lf 122058542629006) (lf 123709085573265) (lf 3178785) (lf 125359358771296)) (node (lf 1532079) (lf 6510338127) (lf 3359063) (lf 1532079)) (node (lf 170427993702438) (lf 1958123) (lf 3506559) (lf 170427993702438))) (node (node (lf 9740061023700435124228) (lf 12175328519692063703106) (lf 1711436586065690684) (lf 12080472116)) (node (lf 55528357437477) (lf 118761551708356) (lf 3195179) (lf 2031846)) (node (lf 7449485359) (lf 1153045214564909264) (lf 3473761) (lf 7449485359)) (node (lf 8389107765) (lf 139104127590605) (lf 10940022812) (lf 8389107765))) (node (node (lf 18143082831881) (lf 15906513101) (lf 210014909087838) (lf 14228676692)) (node (lf 1368103) (lf 1810525) (lf 3522871) (lf 1368103)) (node (lf 3288670225) (lf 1062977070778040516) (lf 3342701) (lf 3288670225)) (node (lf 516155) (lf 62129856946225) (lf 12080021539) (lf 516155))) (node (node (lf 50029725442067) (lf 14966972615) (lf 3227907) (lf 14227783764)) (node (lf 1333091880732491784) (lf 139103053766869) (lf 3457353) (lf 1333091880732491784)) (node (lf 102266662445218) (lf 128108608659625) (lf 3252619) (lf 102266662445218)) (node (lf 581699) (lf 1007667) (lf 1884323) (lf 581699)))) (node (node (node (lf 13221568645) (lf 5839118407) (lf 2056315) (lf 15771959336)) (node (lf 1297089471455658000) (lf 132506252353681) (lf 3309861) (lf 131956428636256)) (node (lf 3288703013) (lf 15101321435) (lf 3490135) (lf 3288703013)) (node (lf 94905178124558541550665754) (lf 68727060930661) (lf 92368640737296) (lf 94905178124558541550665754))) (node (node (lf 11342585993) (lf 1794255) (lf 139105067049149) (lf 138550545711156)) (node (lf 55528894275589) (lf 22952001623) (lf 3457327) (lf 2031723)) (node (lf 91277957943850287122137102) (lf 15504023779) (lf 3195235) (lf 91277957943850287122137102)) (node (lf 68723570810909) (lf 9298226494919463764140) (lf 13087506460) (lf 68723570810909))) (node (node (lf 7674638247921714299016) (lf 15906611405) (lf 1720442135247568958) (lf 15033983072)) (node (lf 10846928735012479320070) (lf 51133398294557) (lf 3375425) (lf 10846928735012479320070)) (node (lf 97318524493969) (lf 1062977070777794724) (lf 3285391) (lf 97318524493969)) (node (lf 4228341815) (lf 1657386792661942320) (lf 548899) (lf 4228341815))) (node (node (lf 1286173) (lf 1712209) (lf 3350935) (lf 15772319828)) (node (lf 1044931881915957412) (lf 139103322218709) (lf 3195211) (lf 1044931881915957412)) (node (lf 1387141674136125476) (lf 136905372803301) (lf 3375485) (lf 1387141674136125476)) (node (lf 1728707) (lf 2023651) (lf 16107044899) (lf 1728707)))) (node (node (node (lf 882795696314450053) (lf 5436399625) (lf 1007707) (lf 12080037940)) (node (lf 417827) (lf 1744981) (lf 3326247) (lf 15301697636)) (node (lf 15906250925) (lf 1585320401457348688) (lf 3178845) (lf 15906250925)) (node (lf 12550824091) (lf 68726792429645) (lf 116557896908816) (lf 12550824091))) (node (node (lf 95118293049477) (lf 1679437) (lf 1153060609606910172) (lf 704566)) (node (lf 99517145063557) (lf 15101272277) (lf 3473717) (lf 138554572243056)) (node (lf 16040452263) (lf 59930162274341) (lf 3375461) (lf 16040452263)) (node (lf 139100906021021) (lf 7449731119) (lf 125354795368476) (lf 139100906021021))) (node (node (lf 46731190509587) (lf 6376005711) (lf 141303956250849) (lf 1884355)) (node (lf 1384489) (lf 68725987057693) (lf 3506497) (lf 1384489)) (node (lf 132503030833321) (lf 9076870068535266394310) (lf 3441009) (lf 132503030833321)) (node (lf 4094042145) (lf 132507057856721) (lf 14228414548) (lf 4094042145))) (node (node (lf 51131384602653) (lf 6510223437) (lf 3514795) (lf 15033172054)) (node (lf 385069) (lf 139103322218653) (lf 3342667) (lf 385069)) (node (lf 103915996995749) (lf 1080992019110461608) (lf 3473789) (lf 103915996995749)) (node (lf 5167947781) (lf 2056403) (lf 16912449571) (lf 5167947781))))) (node (node (node (node (lf 1597573) (lf 55531042021381) (lf 1126035161941164210) (lf 13087604776)) (node (lf 120958896808090) (lf 7583965201) (lf 3522833) (lf 16107044950)) (node (lf 1417379) (lf 6510338139) (lf 3473749) (lf 1417379)) (node (lf 12617949348) (lf 876643) (lf 3408255) (lf 12617949348))) (node (node (lf 2751537159) (lf 180325276221448) (lf 2072701) (lf 123157382692916)) (node (lf 1859747) (lf 1531274456545656852) (lf 3506473) (lf 1884267)) (node (lf 15906218125) (lf 1013431976714764496) (lf 3375457) (lf 15906218125)) (node (lf 8389107771) (lf 132507057823917) (lf 131951059927056) (lf 8389107771))) (node (node (lf 11745239183) (lf 7315628109) (lf 8255299679) (lf 16107044918)) (node (lf 125906229436549) (lf 6376087579) (lf 3424567) (lf 125906229436549)) (node (lf 7583703087) (lf 130307766132901) (lf 3539301) (lf 7583703087)) (node (lf 851282596235411612) (lf 1080995317913600174) (lf 138548935098396) (lf 851282596235411612))) (node (node (lf 10182836931262867980292) (lf 100949364644900102929432590) (lf 3162371) (lf 2031811)) (node (lf 1333091880732508196) (lf 123709890978005) (lf 3375433) (lf 1333091880732508196)) (node (lf 3959873587) (lf 9076870067985174806694) (lf 3359091) (lf 3959873587)) (node (lf 175926021586976) (lf 9445818464106941382832) (lf 15301640227) (lf 175926021586976)))) (node (node (node (lf 4630683653) (lf 954875284410613892) (lf 140754200477912) (lf 125355600674856)) (node (lf 2214830097) (lf 132505178595473) (lf 3211553) (lf 15436873824)) (node (lf 1925295) (lf 6376087639) (lf 3408215) (lf 1925295)) (node (lf 170428463505446) (lf 1925347) (lf 3539327) (lf 170428463505446))) (node (node (lf 9731907717) (lf 1695949) (lf 1711436586065559612) (lf 15772057652)) (node (lf 55528894308389) (lf 120960574963908) (lf 3244331) (lf 16913318012)) (node (lf 7449468967) (lf 1153045214430691536) (lf 3490145) (lf 7449468967)) (node (lf 4094009373) (lf 139104127590573) (lf 92369446043676) (lf 4094009373))) (node (node (lf 82209907429036952849072140) (lf 14832738501) (lf 210014909087806) (lf 704579)) (node (lf 30239724216359) (lf 53332555817045) (lf 3391803) (lf 30239724216359)) (node (lf 7583703081) (lf 1062977070778040484) (lf 3162479) (lf 7583703081)) (node (lf 4228309039) (lf 1657386792662171728) (lf 12080930868) (lf 4228309039))) (node (node (lf 1270046982634954770) (lf 16040714439) (lf 3252619) (lf 123159530176596)) (node (lf 97318121824421) (lf 121510733455517) (lf 3490121) (lf 97318121824421)) (node (lf 1482805) (lf 136905372803303) (lf 3449251) (lf 1482805)) (node (lf 811075) (lf 811059) (lf 876579) (lf 811075)))) (node (node (node (lf 11074117765) (lf 5839052807) (lf 1024123) (lf 131952670539816)) (node (lf 1335331) (lf 1080978823360118928) (lf 3211559) (lf 16644833376)) (node (lf 7315267629) (lf 15101321423) (lf 3539287) (lf 7315267629)) (node (lf 12685107355) (lf 62129722662989) (lf 98965710602256) (lf 12685107355))) (node (node (lf 86321394720901) (lf 1925327) (lf 141304224653501) (lf 548918)) (node (lf 88255274378863047984037892) (lf 22951944262) (lf 3375413) (lf 2031851)) (node (lf 11879702695) (lf 1876069) (lf 3228003) (lf 11879702695)) (node (lf 95509714816837451367415836) (lf 1957999) (lf 116558702215196) (lf 95509714816837451367415836))) (node (node (lf 936845489248256140) (lf 15906480269) (lf 141304224751857) (lf 15301640259)) (node (lf 127005338443943) (lf 53332555767885) (lf 3408193) (lf 127005338443943)) (node (lf 132503030849705) (lf 128108608413863) (lf 3342703) (lf 132503030849705)) (node (lf 4228309039) (lf 1657386792527724592) (lf 1597475) (lf 4228309039))) (node (node (lf 33537051025429) (lf 6510223439) (lf 3416479) (lf 131955623329876)) (node (lf 1044928033423917192) (lf 123709890928797) (lf 3244363) (lf 1044928033423917192)) (node (lf 1387141674136125460) (lf 132506789388457) (lf 3391869) (lf 1387141674136125460)) (node (lf 1859779) (lf 2023635) (lf 16107462768) (lf 1859779)))) (node (node (node (lf 2617319431) (lf 5436383241) (lf 1007675) (lf 12080144436)) (node (lf 811043) (lf 51132995510293) (lf 3375401) (lf 15772450916)) (node (lf 12684992677) (lf 1585320401457348640) (lf 3277149) (lf 12684992677)) (node (lf 16845856923) (lf 68726792429613) (lf 9664380944) (lf 16845856923))) (node (node (lf 918828891648401540) (lf 6241787981) (lf 1153060609606910140) (lf 15033172022)) (node (lf 125906229469349) (lf 16711885013) (lf 3506485) (lf 16913465468)) (node (lf 12819226767) (lf 1603340847750594628) (lf 3391845) (lf 12819226767)) (node (lf 103915996946589) (lf 13503521126143666798638) (lf 15436316700) (lf 103915996946589))) (node (node (lf 46732801122323) (lf 6375989319) (lf 141304157634800) (lf 1597547)) (node (lf 26940786663461) (lf 68725718556749) (lf 3522881) (lf 26940786663461)) (node (lf 132503030800529) (lf 9076870068535266394278) (lf 3457393) (lf 132503030800529)) (node (lf 1441185969645944864) (lf 141303419347121) (lf 704547) (lf 1441185969645944864))) (node (node (lf 51131384569877) (lf 7583965261) (lf 3547567) (lf 15301640278)) (node (lf 368675) (lf 139103053717661) (lf 3359055) (lf 368675)) (node (lf 103366241173668) (lf 1117024664621465768) (lf 3506557) (lf 103366241173668)) (node (lf 6778691653) (lf 2056371) (lf 16912769148) (lf 6778691653))))) (node (node (node (node (lf 13020446852) (lf 125908377247941) (lf 16712130791) (lf 116559507521576)) (node (lf 120958896808076) (lf 62128917192721) (lf 3178773) (lf 2031702)) (node (lf 1532077) (lf 53332690001999) (lf 3490133) (lf 1532077)) (node (lf 1396149973036711974) (lf 1007723) (lf 3441023) (lf 1396149973036711974))) (node (node (lf 2751537157) (lf 647245) (lf 68726792364093) (lf 125356405981236)) (node (lf 1351717) (lf 990910679573217476) (lf 3522857) (lf 1925350)) (node (lf 1433647) (lf 1153045214564942040) (lf 3408225) (lf 1433647)) (node (lf 4094074925) (lf 139104396091597) (lf 16644177936) (lf 4094074925))) (node (node (lf 13892722831) (lf 14027432133) (lf 8255299647) (lf 2031670)) (node (lf 6641602578041397330052) (lf 12765696389844770185242) (lf 3473719) (lf 6641602578041397330052)) (node (lf 3288703017) (lf 128108474179749) (lf 3178861) (lf 3288703017)) (node (lf 1135011022429913260) (lf 1974385) (lf 11274616867) (lf 1135011022429913260))) (node (node (lf 1777801) (lf 14027448519) (lf 3187075) (lf 16912449603)) (node (lf 1333088032240467976) (lf 139103322218715) (lf 3408201) (lf 1333088032240467976)) (node (lf 3691405331) (lf 132506789404901) (lf 3391859) (lf 3691405331)) (node (lf 175925887369248) (lf 9445818463007429755056) (lf 15302156388) (lf 175925887369248)))) (node (node (node (lf 9463472261) (lf 1026932878448541828) (lf 136905708339416) (lf 15436415016)) (node (lf 6509830173) (lf 132506252353741) (lf 3293473) (lf 15033262176)) (node (lf 1053944579064430754) (lf 6376054863) (lf 3424599) (lf 1053944579064430754)) (node (lf 1396149973036711974) (lf 2056427) (lf 9663963152) (lf 1396149973036711974))) (node (node (lf 92918464454789) (lf 1679555) (lf 14020088513050138345532) (lf 131953475846196)) (node (lf 55528088969221) (lf 120960776315076) (lf 3309867) (lf 16107044971)) (node (lf 7449600047) (lf 1859683) (lf 3514795) (lf 7449600047)) (node (lf 8389107757) (lf 8855504637150434525356) (lf 98966515908636) (lf 8389107757))) (node (node (lf 792713258540826760) (lf 15906480325) (lf 210014908956734) (lf 1597526)) (node (lf 30239321546759) (lf 53332555816989) (lf 3309885) (lf 30239321546759)) (node (lf 62125695639569) (lf 1044961022799544484) (lf 3211631) (lf 62125695639569)) (node (lf 516151) (lf 1657386792662171696) (lf 442403) (lf 516151))) (node (node (lf 12550643867) (lf 13893165199) (lf 3293443) (lf 125358553464916)) (node (lf 128104447385737) (lf 139103053766813) (lf 3539273) (lf 128104447385737)) (node (lf 33538661834773) (lf 132506789404841) (lf 3187075) (lf 33538661834773)) (node (lf 1614019) (lf 203417839222834) (lf 1335403) (lf 1614019)))) (node (node (node (lf 13221601413) (lf 12027664488512300269574) (lf 8389615707) (lf 16644374568)) (node (lf 303139) (lf 14698586323) (lf 3227943) (lf 138553498501216)) (node (lf 7315365933) (lf 1843297) (lf 3359067) (lf 7315365933)) (node (lf 12819325107) (lf 62129722662957) (lf 9664118800) (lf 12819325107))) (node (node (lf 95118293082253) (lf 1794243) (lf 141304224522429) (lf 1597494)) (node (lf 99517413531813) (lf 188022797295686) (lf 3391797) (lf 16912449643)) (node (lf 12819243183) (lf 59930162520133) (lf 3309923) (lf 12819243183)) (node (lf 103916399665309) (lf 7584211023) (lf 10469687324) (lf 103916399665309))) (node (node (lf 936845489248256136) (lf 1695823) (lf 141304224751841) (lf 15302418532)) (node (lf 95668787273890) (lf 68725987057749) (lf 3440961) (lf 95668787273890)) (node (lf 132503030849681) (lf 127008828350631) (lf 3375473) (lf 132503030849681)) (node (lf 4228358193) (lf 141303419363565) (lf 1597603) (lf 4228358193))) (node (node (lf 33537319477269) (lf 7583965263) (lf 3449251) (lf 16644735060)) (node (lf 1044931881915957384) (lf 139103322218701) (lf 3260747) (lf 1044931881915957384)) (node (lf 1387137825643986964) (lf 136904835899561) (lf 3416479) (lf 1387137825643986964)) (node (lf 1613893) (lf 2023603) (lf 2031651) (lf 1613893)))) (node (node (node (lf 4764803079) (lf 180325276237892) (lf 16980599003) (lf 13087703092)) (node (lf 1351843) (lf 186923151433796) (lf 3408169) (lf 131956697071716)) (node (lf 11611185293) (lf 1585320401457250336) (lf 3342685) (lf 11611185293)) (node (lf 1548349) (lf 110016382146554406048989228) (lf 123154966773776) (lf 1548349))) (node (node (lf 918828892453732493) (lf 7315529805) (lf 1153060609606779068) (lf 15301640246)) (node (lf 125905424130181) (lf 16711950553) (lf 3522869) (lf 125905424130181)) (node (lf 8781505959783715618958) (lf 1603340847750594596) (lf 3424613) (lf 8781505959783715618958)) (node (lf 139100905971885) (lf 132507192058063) (lf 10469859356) (lf 139100905971885))) (node (node (lf 46731190509573) (lf 7449731143) (lf 141304157634784) (lf 16107044931)) (node (lf 22542605918217) (lf 51132995575837) (lf 3547567) (lf 22542605918217)) (node (lf 1080961229026328720) (lf 8781695141208057757862) (lf 3482023) (lf 1080961229026328720)) (node (lf 175926021685296) (lf 9445818464107210014928) (lf 1335382) (lf 175926021685296))) (node (node (lf 51131384569869) (lf 62128917192781) (lf 3383707) (lf 1884246)) (node (lf 483363) (lf 139103053652125) (lf 3375445) (lf 483363)) (node (lf 12617949362) (lf 1117024664621449384) (lf 3539325) (lf 12617949362)) (node (lf 5704818693) (lf 1859795) (lf 98967321215016) (lf 5704818693))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61235fc56d0a51 0x105422746c18176 0x11e4282829e8d87 0x7f41a184798a82) (w 0x14f2363c3930d8b 0x160c285453d8aee 0x1302365c4e50d93 0x15dc2ba46cd8b06)) (q (w 0xd72368c5270d9f 0xaa2369c3f70802 0xfac0c446d5852e 0x161c26486d7889e) (w 0x143c289847708f6 0xc5418982388db3 0x10ec1fd82a88db7 0x1b7e2c185808dbb))) (q (q (w 0x1562370c035000d 0xe8c31346e38d9e 0x10ea372c62f0c66 0x160c27f46e787e2) (w 0x15dc26a46e98a16 0x1bb62b884f28dd7 0x1604377c5830a49 0xfba379c31f0de3)) (q (w 0x12e22b2c47f0aca 0x15dc28044b98ada 0x142a37bc5270deb 0x14bc29646ef8dde) (w 0xc7c26dc4db0a5b 0x1bee37584b68df3 0x113a37ec56d0a05 0x160c26946ff839e)))) (q (q (q (w 0x1c0e36684d28e03 0x155a382c3f702fd 0xe8c22147078b06 0x12bc29184f88e13) (w 0xac2385c1010456 0x11cc258426184c2 0xfb41a044b18202 0x1c3e0e0843e8e1b)) (q (w 0x792388c2fd0551 0x12da389c31f09b6 0x199400344b78aee 0xe9c22146658bf2) (w 0x12f238bc2ff0e2b 0x5dc38cc5070a5e 0x1c6e0b181778546 0x1c762a0855f0a09))) (q (q (w 0xc8238fc3410546 0x1c042c047218dee 0x1c8e29785068e03 0x1c9604f80a101e9) (w 0x10fa393c41b089d 0x12bc08047298596 0x1c1e3838580895f 0x1132395c45107a6)) (q (w 0xbec387472d8e0e 0xea40ad83e68e5f 0x177c327800682b7 0x192c2ed800687cf) (w 0x192e38181e08bb7 0x1182327c56d0af1 0x10b2381c3b307c2 0x8c0344731882a))))) (q (q (q (q (w 0x61c36685728e67 0x1cd620a81cf085a 0x61a39bc3010dfd 0x192c0c34739839e) (w 0x1bac2ba464b839e 0x135a39dc1e10dd7 0xec239ec4a10ada 0x1bb42a7473f849e)) (q (w 0xac23a0c3bd0456 0x61c264847b0a26 0x143a3a1c1cf0612 0xac42c387458ada) (w 0xc243a183eb0dfe 0x1d1e2b684e88e87 0x15b426247498a52 0x131622781870b0e))) (q (q (w 0xd2c1a781210761 0x46c09080f88e97 0x108c20241218762 0x1d3e0df810e8e9b) (w 0x156c3a8c56d0941 0xe4405383d501ca 0x1d3a3a9c34b069e 0x15d4216474f8372)) (q (w 0x1b44216475588ea 0x5ca3acc3210eaf 0xc24158475b82c6 0x14042bb84e68ebb) (w 0x1d861d5834c8ebf 0x43a3b1c163030d 0xd023b2c1bb0386 0x1bc42274767815a)))) (q (q (q (w 0x11c623984708ed3 0xd3c08d83dd0e7d 0x46e05e834d01f2 0x11ce23a8501053d) (w 0x11d614f81f70695 0x144a280c6c90ae5 0x1cfe26485138a5e 0x1b0a3b5c0ad01c9)) (q (w 0x161c18e842d03b2 0x11fc23b85250ae6 0x1054158850b0a1e 0x73c3b1447f85ae) (w 0x143e0e784c48a17 0x1db616c80610541 0x1912368c6d10641 0x10b23b7c63f0726))) (q (q (w 0x1bec0f0473b8e76 0xa04190477182ea 0x1d5e3ab831c8ee7 0x3a2135c26b0431) (w 0x13b423d84a5029a 0x62a3bac2810446 0x1d0c32247778e7e 0xe661cc842a8ef3)) (q (w 0x1294276c52f09d9 0x14be143831e894b 0x15e23bdc1fd053d 0x141c150477d8dfa) (w 0x223dc4bd08f6 0xa82235c46d08d6 0x10b42bc84770a06 0x11de184847e88db)))))) (q (q (q (q (q (w 0x18fa23fc4b10aa9 0x90c214450783fa 0x128635f84a08487 0x129a0ccc1990809) (w 0x11f426544a788fa 0x1afe06a810e8997 0x12fa3bfc2810445 0x1d2419044bf88fa)) (q (w 0x11ee23d81748e93 0x4023c0c281043d 0xfa419e44ad895a 0x13d627a822a8f07) (w 0x6de0de81b7021d 0x6f60c280bb000d 0x15723c2c6eb0861 0x1e1e295855d8abe))) (q (q (w 0x87a3c4c32107aa 0xff40c1478b83fa 0x1dae0a6876a8f1b 0x13741ea847d0ac5) (w 0x1e3e08e817e88fb 0xa8a3c8c55f09d5 0xeb41a647938ebe 0xd3c0fb82a28f2b)) (q (w 0x1e661f5844e8f2f 0x119623384650001 0xc72233c55f0945 0x1ddc15a44a385b2) (w 0x1dca3cec1630f37 0x15d439847738a4e 0x1e863a185b08f3f 0x11fa3d1c1f10431)))) (q (q (q (w 0x113c09783bd0396 0xa04342447f8896 0x3543a781bc8f4b 0x28406b47a78142) (w 0x1c06287028f53 0x1cea381c40b030a 0x10aa3d5c415039e 0x1bbc18f47ad8356)) (q (w 0x1ec610582ae8f5f 0xf8421181070765 0xc243044107871e 0x108e15e840e871f) (w 0xc823d9c355080e 0x1d0c30d44db89b6 0x1ed610880cb0c46 0x8c01480570b2d))) (q (q (w 0x191430087b78eea 0x15c2ce47b98e86 0x1a143ba80230052 0x4d422a87b90c12) (w 0x84406587a70f52 0x8641378267046a 0x1d0c32447a783e2 0x1ee634482110196)) (q (w 0x101c20587b50f4e 0xa043d747a786aa 0x1ebe18486450eba 0x1d723dac4e50f15) (w 0x13ae275855f0a22 0x1daa3ddc02d00a1 0x1ef6140878b094a 0x1efe26085830939))))) (q (q (q (q (w 0x1d0c30447c18ed6 0x1de434247c38c02 0xcc37080508ef3 0x2443d0859700a3) (w 0x32c3a187af011e 0x1b860f882110142 0x2442db80510b39 0xcc02b4051811e)) (q (w 0x5040a8859d0f43 0x160c269805103ca 0x18ec0e7850b0982 0x9bc13380a10dc2) (w 0x8443bc81f10432 0x101c20584550196 0x1eda028c7a706aa 0x5c10644c18e86))) (q (q (w 0x167433e80530ea6 0x19ac01180290f7a 0x13043d287750846 0x8442038779029a) (w 0x9bc133822d03e2 0x14c22a83e480a7 0x14406b87c3026a 0xd5410880a10196)) (q (w 0x99c3d3835906ae 0x1463dc81f10432 0x14e16c87210ed9 0x11ee0d9806108f5) (w 0x1d32260c3930851 0x66c202416b82d6 0x65c0cc419b833a 0xa640b5819b0116)))) (q (q (q (w 0x1ecc10c823304de 0xd5c0f884070142 0x22e0b68051084a 0x8620b5c1f104d5) (w 0x7c40b5808b046a 0x8ac37685208117 0x6560ca81c682d7 0x15a0cbc73f0569)) (q (w 0x84423b41998046 0xd54211862100a2 0x22e0458623080e 0x67606587430c71) (w 0x6720e3c3c708c1 0xd54211866b0422 0x4d4381419d880e 0x61400380d70182))) (q (q (w 0xa7a060c0a1037a 0x15e40fb856d0a06 0xe441d98431069e 0x10940bd846107c2) (w 0x1b1c33e417b833e 0x15dc28682b50d0a 0x104c083842d0aea 0x1c14c8405018a)) (q (w 0x29c16b8423084a 0x40c09a817b0302 0x67c11983570422 0x99c060819d05ae) (w 0x28410c8235045a 0xd6418b84250116 0x14420381f106aa 0x5ee0ae87a0820f))))))) (q (q (q (q (q (q (w 0xc84141859d01ae 0x16dc2bb808f0a4e 0x11dc16b80a10f3e 0x67408381b708c2) (w 0x99c13780c1033e 0x22c10c8235045a 0x7c410884070142 0x109418b835906aa)) (q (w 0x101c205405180a2 0x14602883550117 0xc24060c4150dfd 0x41e15e840881af) (w 0x103a0cec4070811 0x86620381bd857e 0x10c4119c77d053d 0x11ea1aac1fd04d7))) (q (q (w 0x160c29d435785c2 0x10161f6833e86b3 0x184236c2e108d9 0x1cb41e741b38366) (w 0x11ee1a2817c88ef 0x10341f883f7087a 0xd642c045038822 0x148615c840c86b3)) (q (w 0x101c1b6845b0815 0xda419983608aeb 0x1d7c1124581880e 0x193e327853e8dc3) (w 0x612376c3430856 0x9b41e24703814e 0x1cb636582208e43 0xf4a39fc56d0ab5)))) (q (q (q (w 0x440c047438aae 0x15b429f474d80d2 0x15b638e833c8a7f 0xcaa3a9c3910879) (w 0x1444158475f8602 0x187c31686da8edb 0x1b6e144832a8c5b 0x1bb23bac3930855)) (q (w 0x10ba376c1fd0726 0x1502217c3430c9e 0xda420745418abe 0xdb4208464f880e) (w 0x13a23cfc45b0ef3 0x8941ea84e98e7e 0x5fa39fc029050a 0xa7c165843f07fa))) (q (q (w 0xff43a983428f43 0x1d4e0c2817f014e 0x10f23d2c0110309 0x1b8c1ea47a78746) (w 0x10040be47af8852 0x1ede14282248f67 0xcb23dcc4010301 0x11c400047bd8496)) (q (w 0x1f0e20a87ae88e3 0x6023e2c0290449 0x1c0422847c7818a 0x1e3e3c781808f93) (w 0x16923c9c7930441 0x13723e5c14d0296 0x1f360f184dd89be 0xf8a3e7c28507a9))))) (q (q (q (q (w 0x52c2d344398872 0x1f4e17982a88fa3 0xaaa3eac33306b5 0x105437647d78026) (w 0x1f6e20a844c8fb3 0x3223eec1fd0d45 0x47e04f8015023e 0x83214cc1f30531)) (q (w 0x7bc107420d83de 0x36605080d8841f 0xeba1e2c38b0789 0xe241d843af8712) (w 0xece1c483b28763 0x31a064c09f0191 0xe2c39040c7813e 0xe861c083a08e43))) (q (q (w 0x34a1cfc381073d 0x26406840d38132 0x85e0f5821681a3 0xcc21dec3830779) (w 0x25c05a4331870a 0x4861c48120816b 0x1cfa130c30f04c1 0x11bc0004389829e)) (q (w 0x6234800088df 0x402234c4a90201 0x12cc09941018956 0x64e26681928267) (w 0x8aa254c4f10455 0x13dc11544ab89e6 0x133627c822a8967 0x992115c4fb0455)))) (q (q (q (w 0x145c163426589fa 0xb1e28c82c689e3 0xcc2279c5350661 0x14cc19844f78a72) (w 0xcc629b833089f3 0xfba27dc56707dd 0x160c13243ef8ad2 0x13c62c184f084cb)) (q (w 0x13ea0c9c5770325 0x157c09944fb8aee 0x121626f84848267 0x11a226fc56f0a99) (w 0x15bc25444698ade 0x62b880008953 0x12aa080c5710201 0x15c427c44ab8ae2))) (q (q (w 0x125e2b5849689f3 0x13ca271c56b09c5 0x154c25944f38ad6 0x122629184888967) (w 0x11ba247c523091d 0x148c266446f8a46 0x126e268849a899b 0x1a248c4d10921)) (q (w 0x7cc00342318462 0x7be0f7800683e7 0x1a268c5d5000d 0x7c400344fd8cba) (w 0x7d60fa800683e3 0x1a117c22f000d 0x18140034237846e 0x146632b80068a2f)))))) (q (q (q (q (q (w 0x1a291c669000d 0x18dc00345338cc2 0x14de32d80068a6b 0x1a29cc653000d) (w 0x1664003454d8c3e 0x1e2d980068aa7 0x8e22afc5d70471 0x17c42af4005800a)) (q (w 0x25604a84d08473 0x7d2268c5ef09f9 0x27427b41f5814a 0xcc604e833089ef) (w 0x13ca27cc09d09f1 0x172428b44f3813a 0x145e2f3851889fb 0x14ca28cc5fd0a45))) (q (q (w 0x174429a45238bea 0x14d62f585368a67 0x153229bc5e30a71 0x16442a945398b9a) (w 0x1e2d580068a9b 0xd0a08dc3770235 0x1c340b94553815a 0x6ac2e2455f815a)) (q (w 0x4406445678352 0x157a2b4c1810f1e 0x19922afc4b70a7a 0x5ca2b5c6b5000a) (w 0x15e425f853f080a 0x2b41c9842b0afe 0x15be2658188880b 0xd340b483a50391)))) (q (q (q (w 0x2f43dc81850302 0x48c21f457186ea 0x93c1fd8577875e 0xbcc36e82a9055e) (w 0x5441c987ce8b07 0x6ac0d885ae8b23 0x15de2bb843a8b33 0xaca2d5c1ef055d)) (q (w 0x150419f45b38db2 0x10140b983e90976 0x10141f58393015a 0xd941da844c880b) (w 0x1bfa2e4c3f90826 0x4f402745cd883a 0x47c0434137826e 0x8922eac185027b))) (q (q (w 0x1d2411245d78502 0x17c625380ea8bdf 0x5fa302c6f50545 0xc14393461f82d2) (w 0x9e413f822a8c6f 0xe041c183ce84f3 0x26404b80e48ca7 0x13342a483a08caf)) (q (w 0x18dc378831c8cb7 0x62232ec2cd060a 0x64107466182ce 0x89236ec24f0cd3) (w 0xcec1ea44e989d2 0xe441e6433b81d6 0x27419f85e48de3 0x1b7c36b470d812e))))) (q (q (q (q (w 0x199c1c9833c8daf 0x1c9e0f481ed0caa 0xe041c3842b0d6d 0x1d261c384288e7f) (w 0xcfa006c00d0685 0xe043a447cf870a 0x1f7e10184728e93 0xd0a006c0af0019)) (q (w 0x10fa3f0c241048a 0x112a3f1c18307fa 0x113a3f2c3870706 0xcf23f3c1cb083a) (w 0xe4421d47e9848a 0x1f3e1c087ce8fd7 0x7ba3f6c7830855 0x2c07347ef8032))) (q (q (w 0x1fce00285168fe3 0xcf23f7c09f0fdd 0x11323fac381070a 0x15241cf47f7883a) (w 0x15541de47f9899a 0x1a0c00283e68ff7 0x134c36f844e8d07 0x79439e80e88ffb)) (q (w 0x1ff63fe81e08fff 0x7923f3c7e70e15 0x1b3436b47c98f92 0x200610082208daf) (w 0x12ba401c41f0ad5 0x934107480583aa 0xd8a403c2a90556 0xe7421748098782)))) (q (q (q (w 0x83a217c0ab035e 0x6c439d480b800a 0xc1427a473b85b6 0x1cf40ee43058616) (w 0x28c04f817c83bb 0x203616b84728e7b 0x134c407c6cd0311 0x1b5e0e786d69023)) (q (w 0xd841ad813b0f51 0x205637b82a09027 0x10542254817863a 0x206e16b86c69033) (w 0x87a40ec217043d 0x3c02a481f8422 0x3c020482180ae 0x128a02ac05500ae))) (q (q (w 0x13ec2c244a3811e 0x209622b840c9047 0x11de1c9841508ed 0x10ea413c2f3055d) (w 0x15a403448298746 0x20b62ae83d29057 0x13a614284e90b21 0xaca417c01309f9)) (q (w 0x20c618e86ef8dde 0x1d5620a87550b09 0x1e22419c02d00d1 0x3223c4c151050e) (w 0xd3a41ac019068e 0x1b4421848378f72 0x6043c780c88da3 0xee420e870a8193)))))))) (q (q (q (q (q (q (q (w 0xac4228844f04be 0xd3241cc6c90dbe 0x14a061c3a50186 0x1441ae4053811e) (w 0xccc1a6405186b6 0x20ee1b9840a874b 0x20f61b483330695 0x4d4027483f8722)) (q (w 0x20ea420c7a9008a 0x1da418e483b88aa 0xda41998050863b 0xda42054769880e) (w 0x9841324843880e 0x98636483b70426 0x9961d186e71075 0x20d2373c7070799))) (q (q (w 0x15b4151478f8f1e 0x26404d81868adb 0x10160d58404830f 0x1a20e4c1230391) (w 0x1fbc0c248458062 0x73c36c4847855a 0xdb432c46d98612 0x7ac10f82810cbe)) (q (w 0x1da2424c79103d2 0x8cc398484b876a 0x128a426c2e10362 0x1c640ba44a38612) (w 0x214615d82a8909f 0x214e22c82930651 0x5d242ac0bd0309 0xd24156485780c2)))) (q (q (q (w 0x216617e84408693 0x1a242dc56f0a29 0x934155485d8026 0x20440f0485f8552) (w 0x218e0a581e490c3 0x2196289858b0181 0x219e32c864f0e4d 0x672434c1cf0899)) (q (w 0xb2c192486b86d2 0x15ec1ea842904e6 0x1c9c29e85410ab2 0x195633386550726) (w 0xd32393c2f1055d 0x8341a7486d8746 0x101c20747618ec2 0x7ac424876c90df))) (q (q (w 0x2126184886f0edb 0x53436f87370ca9 0xdc443386030a76 0x197c20a840f0c9e) (w 0x194422b845b0cce 0x103232ac4071092 0x193431a8655080e 0x1cde15f86508cab)) (q (w 0x101c184876d0815 0x73c0c4476d8c9a 0x1db63b687369093 0x197a433c1631091) (w 0x304333465f8f02 0x1e442c5865f08aa 0xc243ae85110a26 0x1db432681e903d6))))) (q (q (q (q (w 0x195439b86550c6a 0x18d61b9841083d7 0x13ea0f5c1eb0cb1 0x7ac331465582c6) (w 0x196609283b083d7 0xa8a32fc333069d 0xfec21d4737909e 0x92e123824b054e)) (q (w 0xf4a1ccc1af0731 0xec23b6c151050a 0xdc420747818246 0x21be0a683d2909f) (w 0x5ca1e8c55d07a1 0x1142438c0a7096e 0x23c0f046f38de6 0x1dc6047877090e7))) (q (q (w 0xf5243ac0cb01d1 0x103243bc4410722 0xb2c3f54879857a 0x115420547eb867a) (w 0xa9e17982a690f7 0x176a43ec2bd00d1 0x1312339c673000a 0x105432587350632)) (q (w 0x5a40be4319839e 0x55407b44c5817a 0x754385464b81aa 0x64063487f83a6) (w 0xd341a5811d018f 0x17403184709103 0x1ac400285229107 0x5400780f0910b)))) (q (q (q (w 0x1ce43df8656802b 0x222618482b2910f 0x17a2445c3690bd1 0x534443488d880e) (w 0x163c01985c6910f 0x77a2c7c151029a 0x73c447c6cd09a6 0x224604d80990e72)) (q (w 0x38a287c50f0b9d 0xc426385c708ce 0x2642e780950316 0x25601180970136) (w 0x10542ee83090a1d 0x115422d85fb0bc2 0x26404a858f0be6 0x144c44440958136))) (q (q (w 0x26c04c818b0992 0x178415f80688317 0x2542e785dd0316 0x62e0a68656812b) (w 0x143e16d81b10ead 0x13ea2c7c2bd0555 0x20923abc09d0136 0x100c0c04893911a)) (q (w 0x224e44985f6912b 0x17da443c8870be5 0x102a449c893057e 0xdc42f4488d911a) (w 0x17a244cc88d112f 0x195c0a685f306da 0x22642e384c708ce 0x26439c489b911a)))))) (q (q (q (q (q (w 0x173c44d889d8136 0x62c2f9489b8bee 0x114418485dc8317 0x26439c84cb0b1a) (w 0x73c44985e10136 0x133c0da45dd8b9e 0x79431b808f099a 0x1b3426584d30b1a)) (q (w 0x26c04c87391122 0x17b42e980ff01fa 0x224c2f0842502da 0xf2c1ca85cf039e) (w 0x11542f983b70e1a 0xed43b485e51136 0x3f644985e10bba 0x3f42a284cb030d))) (q (q (w 0x17a42fb85cf039e 0x26422a888681fb 0xa041e940ff8136 0x133e127820c836b) (w 0x17ec2e9c4150ead 0x173c39c84c301fa 0x60207ec0990136 0x178621185dd87ee)) (q (w 0x17a620a83090895 0x20222f6c2830641 0x9b43d145f381aa 0x108a386c35d04db) (w 0x130a3abc40706da 0x10422e9c89d0ba6 0x174c2e74809857e 0x95409283ae8ba7)))) (q (q (q (w 0x195c0eb8172910f 0x132c25384bf030e 0x17943d3818a830f 0x67c21f82cb0ef6) (w 0x12dc37a846702e6 0x26c44e84c3098e 0x62e07e85cb012e 0x104c27d84c30a15)) (q (w 0x172c04e809b0132 0x174c2fd818b01fa 0x62c44c85c68317 0x17dc04a85cf0bee) (w 0x75e17d843e8317 0x225c04ac0951119 0x25644580948caf 0x172c04b809b030d))) (q (q (w 0x195c2e385cf01fa 0x12d4366850a830f 0xfec21e819f02e6 0x171c07f809b0132) (w 0x174c2fd85cf0cae 0x61c2a2833f0722 0x3f42e58097013a 0x15141a081f70556)) (q (w 0x27404b82bd030e 0x179204bc18b0bb2 0xcb204ac097012a 0x2542fb409784d2) (w 0x91411e83d4812b 0x10542bf842c8133 0x27600c820c8137 0xcc207ec2930655))))) (q (q (q (q (w 0x7b427940ff83da 0x62e0f684f6830f 0x19620f6c1ed09f1 0x101c028426984aa) (w 0x926124824a80a3 0x192a125c45504c9 0xdbc2f9426586de 0xbae17586d48663)) (q (w 0x196a279c2dd0fbd 0x23c39d44f78702 0x171e1f885c889f3 0xd8a130c30f04c1) (w 0x9821afc35f07e6 0xb54115426184ee 0xfec1a44363859a 0xbf421f84430fc6))) (q (q (w 0x1b7415643498382 0x1c3c3f1844307f6 0x21a2e4c2fd0382 0x173e22185cb910e) (w 0x4bc0c881870959 0x10a4361844b022e 0x1b3c27d858b0e92 0x59c159850d0a26)) (q (w 0x64440245d3812a 0x1d2421486c3022e 0x143428986cf0b16 0x1d403645d9812a) (w 0xe7c1db84cd058e 0x6440ea84690a8e 0x10a4361844b022e 0x1b3c2c584890e92)))) (q (q (q (w 0x143428987450bb2 0x7f40f585d30566 0xaca036c09503f2 0x1b415040758d92) (w 0x1d42b984ff085a 0x45e03a84fe80db 0xa7a036c06d053e 0xb1e0fe81d58dc2)) (q (w 0x67c150871902f1 0x122621d843d0596 0x174e20f82ef0e1d 0x110a2ecc37910f5) (w 0x1e3c0c045e5849e 0x10341fa83f70556 0x93404e45f3857a 0xe8c125834b069a))) (q (q (w 0xa8c4418362813b 0x83a2fbc0950ef6 0x1b421a3c019068e 0x1fca2fdc2810726) (w 0x90c14f464b8d3a 0x90e36786f505ba 0x254232848700c9 0x58c0d5831880cb)) (q (w 0x168c002854c8633 0x25e04b8326890f 0x13da2a6c2fb0881 0x168e1e683d3022a) (w 0x73c0b1881103bd 0x196623088788caf 0x196e20d830d0895 0x254186830f0e15))))))) (q (q (q (q (q (q (w 0x15fc26e81de8d3b 0xa4414580048da3 0x11fe04a847e8dab 0x2232c09508c9) (w 0x2542384001812a 0x11ae04a846a88e3 0x12ba237c09508dd 0x25425844af812a)) (q (w 0x12b604a84ac8963 0x402234c09508d1 0x2543f34101812a 0x1b8604a870a8dbb) (w 0x21fa385c0951071 0x254441470f812a 0x1c6615e8686812b 0x1cee1b883770d31))) (q (q (w 0x1266237849901a1 0x8541de846b0aa1 0x19aa2a8c75d04be 0xdc435447198e32) (w 0x254115474986f2 0x2d423784928f1f 0x124e140872a816b 0x1f7e18182cd102d)) (q (w 0xaca3f3c4710455 0x87a3f9c5870e8a 0x1792402c2750426 0xe6c37045e5849a) (w 0x6cc1f583569073 0x49409180868367 0x49605086be8247 0x2c05a46bf86be)))) (q (q (q (w 0x62a05ac17302ea 0xef243fc215012a 0x6a442b48838256 0x221e0fc87e690af) (w 0x1b2445c0cb06c9 0xd2a446c4150612 0x5f2063c34d018e 0x1e8c1ad489182c2)) (q (w 0x1bee37d81de9127 0x225e20b82d10851 0x1a9a448c0a71121 0x1bd423a489980a2) (w 0xe341c5889888eb 0x103c20386a69133 0x1a4644c8691057e 0x226614083090635))) (q (q (w 0x1a9a44dc03300d1 0x184e348861306e2 0x1ac4348836d0d4d 0x22761ca86e08d63) (w 0x1ea41b2489f872e 0x8d4086838b0f46 0x101c30980db071a 0x184c06d869106f6)) (q (w 0x1a9a086c6b1078e 0x436348810d06d2 0x10a411ac77d0ef5 0xe3605681728717) (w 0x77a214c6d10ee9 0x7f415146138e02 0x7f4168829e8d23 0x2bc10283408d4f))))) (q (q (q (q (w 0x1ac60e587f6840b 0x1df625680cf08d5 0x77a450c14d07a9 0x9e418f48a3829a) (w 0xc8616a8320914b 0x1ad2453c49501a1 0x32c0c6410d821a 0x22a613981d48d6b)) (q (w 0x3760ef80dd0ec5 0x12ba455c1fd08e5 0x22be26688ad8156 0x22c6131825b07a5) (w 0x1cba03bc07703bd 0x11ec2a6472f88b2 0x1fa414f447b8382 0x97c40c47e98406))) (q (q (w 0xb8a40cc30f0562 0xb8a259c4b30a3a 0x1a9c11542298452 0x22ce10a851d88e2) (w 0x39c075812901a5 0x4a601080e681a7 0x22d622084130895 0x8aa45bc4190855)) (q (w 0x59425748b983f2 0x7fc10987e69177 0x22fe2388362917b 0x17c16982df0fcd) (w 0x1fc600487f08fcf 0x26004800b01d5 0x2e1c383850ac9 0xf32069c49501a5)))) (q (q (q (w 0x5e212cc25904be 0x8aa12fc0a9034e 0x14740c544958836 0x644227451d88e2) (w 0x84c2544191883a 0x90612082e30a36 0x84c07fc4cd01fd 0xe8612283a08953)) (q (w 0x146e16e82d109e9 0xa7a113c2270451 0xbfc44242299172 0xbbe2e085cf05de) (w 0x22e60fc82151179 0x7e15a801f0251 0x22c416180990965 0x1f8416182e28133))) (q (q (w 0x85401282208253 0x1f8602d87e685c7 0x87a3f3c3670695 0xccc3f3425b84b6) (w 0x43e086810e8fcf 0x1d9208dc10d0235 0x4340db4765821a 0x1d2e086874a836f)) (q (w 0x123a7c10d0e9d 0x4344054005821a 0x1b5608686d49017 0x49235fc10d0d7d) (w 0x5942b2410d821a 0x1429c41258832 0x22f623788ac9163 0x96a460c0050a69)))))) (q (q (q (q (q (w 0xdd441b425b84ba 0x27c0c0425d817a 0xc407c40a38146 0xe5c1ea4837841a) (w 0xdac32f41498292 0x2d408981de8cbf 0x69c25740b582e6 0x85415a41138342)) (q (w 0xdc01c83ae9187 0xd0a01cc0870882 0x2f432f43af8726 0x1d940a9804e8cbf) (w 0xd404180870112 0xb061608844918b 0xe422082550079 0x6141fe80b70e5e))) (q (q (w 0x1b040bf8855010e 0x1400340398382 0x956048852e800f 0x2c60d380b102e5) (w 0x6c1d583ad007d 0xfe3b680928037 0x16c3f084710451 0x7fc443422980be)) (q (w 0x126e24d80d083ff 0xa8c0f4c1e903fd 0x1cbe1dc844c8a5f 0x221e226888303bd) (w 0x231e22c82890651 0x174031846b0a35 0xd82464c2a3053e 0xd72386c3710e1a)))) (q (q (q (w 0x1e1c1e947218e42 0x1a8c3ee83408f0f 0x23361b886289197 0x205625182d91029) (w 0x11b620a81b108d9 0x1dca0ebc45703ad 0xdc404547738dea 0x1b8e3718774919f)) (q (w 0x5542d386b90b22 0x35435548d182a6 0x67c0db88d101e2 0x199405d86c10062) (w 0x8d439846c18bf2 0x234e0d882e111a3 0x170a432c8650565 0x1b0620a88d30d82))) (q (q (w 0x15aa46ac3c106b9 0x234c2e142e985d2 0xa2c148856a91af 0x17b604885ec91b3) (w 0xcb246dc15501f1 0x1af246ec4590526 0x1d3c38a48df8072 0xc5418980450ad6)) (q (w 0x214c22c829302f6 0xa44020417b8bf2 0x35402b804f002a 0x1d3c0df804502a6) (w 0x5f405b810c802b 0x1061fe84210b8e 0x63c22683b901a1 0xe4419e83ed07d2))))) (q (q (q (q (w 0x125c00a80410882 0x84435584f5039e 0x230c15a82b304b6 0x1b2436f87910a82) (w 0x142427f85050996 0x17e406d81fd0546 0xcc0bd86b90d2a 0xb7c169808d0b4e)) (q (w 0x1af446f85c300f2 0x15aa020c2cb0d2a 0x80c2594057862a 0xb2c46f869482f7) (w 0x99613286aa84b7 0x1d3c13280310cc9 0xc5446342658bf2 0x107c1d3856b0883))) (q (q (w 0x1164132843f0886 0x230c11482a289eb 0x135436482610dea 0x54355471589a6) (w 0xcc46fc5f9118f 0x238635c81510b4e 0x1c560e7871503c5 0x1ae42e1819f11c2)) (q (w 0x4c43b648e183fa 0x9842ae804d0dc2 0x142427f8505090a 0x6b40d1807f0546) (w 0xa140a8871500fa 0x1992026c2d305be 0x238403ec1850176 0xb2c27a85c305a6)))) (q (q (q (w 0x1af4020825b0d2a 0x5f2020c64703d6 0xd7c132816901da 0xefc0ad86bf07ca) (w 0xad410886ab06de 0xa243bd84ff0d92 0x13d417382f70ad6 0x237c03e407f88b2)) (q (w 0x2272076c0390066 0x6b40d1830d0772 0x78c159876d07aa 0x137436482610aba) (w 0xa1428484ff0a0a 0x73c0a8808d0ef6 0x3b42e185a70263 0x1ae432381eb0072))) (q (q (w 0x5403e403980fe 0x170c09885a70066 0x1ae4355803905f6 0x17e432381eb00fe) (w 0x5602086950d7a 0x20c201cc1c100f9 0x170c16c80418612 0x1dcc3bd407d8072)) (q (w 0x170c047807c80ff 0x1b6415940398072 0xe400a407d8612 0x5442d340158d7a) (w 0x63c24d83628073 0x11443cc83b70772 0x56360801481db 0xd341278155106d))))))))) (q (q (q (q (q (q (q (q (w 0x6143dc825d036e 0x63a0adc375017a 0x12a406884fb0986 0x13ea068c8c3056a) (w 0x125c068850d030e 0xc3c43240d1882a 0x73c068851b02fb 0x49c068c2d105ba)) (q (w 0x6140c081b702c2 0x1a8405e85f901b6 0x191c0f582e10b86 0xa6c0ad8570830f) (w 0x229a0adc4250bf2 0x15940c788c303da 0x15fc2b984cb0d92 0x63e20a81cf0e62))) (q (q (w 0x6dc0c0812702c2 0x1a8405e85f901b6 0xc34114425b833e 0x1d437e88c304bb) (w 0x15cc2bc86c904c2 0x96c2e1846d0e62 0x1ae432381eb033e 0x1a8442a86a102b6)) (q (w 0xb04332415b830e 0x56e00a815a830f 0x20a212dc1c10309 0x231c2d3426588b2) (w 0x6c1a842c18bf2 0x124046804d03ee 0x170c33280310582 0x1ae43dc818504b6)))) (q (q (q (w 0x2f40c083fd04ca 0x6e35e86a10596 0x1261d183750699 0xacc461825d0541) (w 0x135436482610dea 0x2340a881e309a6 0x170c33280310582 0x6140cf81cf04b6)) (q (w 0x2f43dc80490d72 0x7ac35e801b0d42 0xeb4087401b8c8e 0xb640478040809b) (w 0x2f412d85c30083 0x1af4350801b0d2a 0x78e3ca810e8037 0x6a160c24d0419))) (q (q (w 0x78a00ac01502b6 0x4d43a784c50f66 0x10b200dc0f501f2 0x2114299415b846a) (w 0x13a429141e3857e 0x8dc243837903fa 0x8c4117840f0a32 0x1a41fb80230066)) (q (w 0xafc42280a30302 0xb4e22d8410846b 0xdc435642df86f2 0x101c3ec86a8875b) (w 0x101c382819f0d5a 0xb7c03480ef081e 0x5411a80a7057e 0x10641ce8838846b))))) (q (q (q (q (w 0x56c1aa8127082e 0xf960c2819f036e 0x1dbc1fec7830981 0x11fa20cc3350c8a) (w 0xd0c1f4839d0612 0x7ac1f280a70682 0x139c40285850ba2 0x15f420c83c708e6)) (q (w 0x1dec28285410e46 0x234c2d8439d85ae 0x1924283863d073a 0x236a1cec235066a) (w 0xdc434643e586f2 0xc41f284610816 0x67c0ad82d70a6e 0xfdc0518185036e))) (q (q (w 0x223220cc4150302 0x2ec29b846d85ae 0x541ce82350832 0x11b446985b88833) (w 0x15042be83fc890b 0x1dec1c985050e46 0x8d420c8484890f 0xc428c4419873a)) (q (w 0x11841d6840a890b 0x6dc1fb848507ca 0xeb62fe81850302 0xf9618487f30dfd) (w 0xfa446580750a75 0x29c184833507ca 0x43a1d6c697075a 0x1fa1f2c1b70c3e)))) (q (q (q (w 0x149c251407f811e 0x125e16c877b0dea 0x106434b83ad0b8a 0x8d600a8235073a) (w 0xb5c0fb839104d5 0x67c31e834f069a 0x2f442a81e30f72 0x63a135c63f06ee)) (q (w 0x6dc0b0812701a2 0x28c0c28181033e 0x211406d8517017a 0x46c20540d1857e) (w 0x60429b83f70062 0x1a2c1bb80bd0f72 0x93c1d8411b88da 0x46a0c7c34f069a))) (q (q (w 0x540f5826b01a2 0x5a40e440d1846a 0x21543dc8181069a 0x18fc08dc0bd06ee) (w 0x9ae39d81bc8393 0xfdc135846d0d15 0xd32135c1810236 0x9ac0e4439d899e)) (q (w 0x34600a823501a2 0x34405e80bb0a2d 0x6dc0c240d1846a 0x3d409a811b0393) (w 0xddc05e848501f2 0x8d406885fd0d46 0xafc41240d1802a 0x1fe16c807e8237)))))) (q (q (q (q (q (w 0x8d634686a90b7a 0x16c431e807f0c89 0xde41b8823484d7 0x6041fb811b04b6) (w 0x106606a870c875b 0x46c1d6887b046a 0x1ee40c0874f07ee 0x8d612d80a3030a)) (q (w 0xeb62bb87bd0875 0x1d3c1fb84190d31 0x179c0c287b90302 0x10043864235846a) (w 0x7041f2817f01aa 0x46c320826b07cb 0x1c743d044198bb2 0x2ec29a44858ea6))) (q (q (w 0x11e623c83408937 0x54068849b0469 0x2dc04f83e48937 0x46c05d853687cb) (w 0x4e609c80f68953 0x1702262c6f70ef5 0x15640a444cf892e 0x52629d853d0e16)) (q (w 0x1c2c1b084e5103d 0xd0c1a08397065e 0xb5416681cf0292 0x526140830903fa) (w 0x1dec274c6f71131 0x434267814909eb 0x52605b80a70372 0x4341e187a306c1)))) (q (q (q (w 0x10040b48051021e 0x27c254814902fe 0xf941b885d9016e 0x27c0f584190936) (w 0x540688235016e 0x10440778068821b 0x1a32077c457057e 0x101c2de80ef092e)) (q (w 0x34438281c1002a 0x540688235021a 0x16f440a868c81df 0x16ec1f28698821b) (w 0x52608d868b0082 0x3bc0a484070d31 0x3be0688015046a 0x6143dc84350699))) (q (q (w 0x2f4392801a8293 0xc40fa87608037 0x3bc1bb80bd0036 0x5606880150536) (w 0x34606a815301e5 0x3be28483ed0add 0x213a079c4c30311 0x208c3fb41b9880e)) (q (w 0x43a11ac41d02ca 0x5fc0c28169016e 0x14e21e1c1b7016f 0x18c431282bf108a) (w 0x18cc00a861b08da 0x193c31443e5802a 0x18a221ac2bf0833 0x18c41f28457119e))))) (q (q (q (q (w 0x8540764497802a 0x18bc14081cf0f16 0x1dec31484070bb2 0x132c37a87910b16) (w 0x145428685110a26 0x186c0f580db0566 0xc24313863107ca 0x3b600a84970c4a)) (q (w 0x126e13084e51009 0x1241a580bf0581 0x1b94125883b07e6 0xddc19a84250c5e) (w 0x1da41da85a28093 0x226431482d5059a 0x1444364855d0a4a 0x126c14083350c62))) (q (q (w 0x20f41da86f08497 0x7dc31482c18ed2 0x2224288824b0aba 0x124140842503d6) (w 0xf94076829b0c62 0x5600a84970c4a 0x15aa024c7eb053d 0x7f424340ed80e2)) (q (w 0x1dec37488c28497 0xa7c077834087cb 0x230c10a872c81df 0x125e17d8326890f) (w 0x102a16fc2bf05bd 0x12a61bb80bd0bba 0x22c2174c2f905d1 0x232217cc2e705ee)))) (q (q (q (w 0xc3c37a85131186 0x6242d984c30992 0x191c28dc163039e 0x1a8400a81fd0cc6) (w 0x85402e851c8aef 0xad4151833d04b2 0x1b2437e853f0aba 0x2cc2b985790af6)) (q (w 0xb740fe86ed0eea 0x22ca28ec39306aa 0x1c8c2ac82b504b2 0x14ec2a1853d0d92) (w 0x15b419e805d00c6 0xd5416e851d07d2 0x1af212cc39303fa 0x211429143558aee))) (q (q (w 0x96400a451d857e 0x147400a81ab03d6 0x146228ec45b04b3 0x147429fc2bf108a) (w 0x211428b451d86aa 0xf2c3d64577857e 0xd5428e85768797 0xc3407f84fa86ab)) (q (w 0x16cc26181f9061e 0x10540b181890a36 0xcd433180ff839e 0x12e42ad451b802a) (w 0x1af428d86468973 0x3fc0f1451b86aa 0x78e19a801503d6 0xd5228ec2bf0c9d))))))) (q (q (q (q (q (q (w 0x1ab20f1c51b03c6 0x78c15f85778c9e 0x117c0f1c3550a36 0x1cc428082b286ab) (w 0x130c43880f888bf 0xc432b81890282 0x18f429b8163039e 0x11b4468863e8a03)) (q (w 0x117a28dc2d70356 0x140222fc2d70612 0x540d583790a36 0xd561aa81e308c2) (w 0x13ec0b983390855 0xce607984b70d9e 0x1a2c0b18415039e 0x52280c1ab0c7a))) (q (q (w 0x2443c4451b8a36 0x15b60fe856c8af3 0x205222fc1ab08bd 0x1f434b457b80c2) (w 0x168e32481e30afb 0x743cd435586aa 0x4822e2c215090e 0x3fa090c24f0062)) (q (w 0x78c31e8015066a 0x3620f1c1eb06aa 0x117c00a40d9826a 0x11cc2c241e383c6) (w 0x78c2d1435583ee 0x168e1db86e083c7 0x176616e82d10dc1 0x3fa30fc1f7107d)))) (q (q (q (w 0x58c20a81ab0672 0x198c3238339839e 0x15aa360c0150d7a 0xa3c19646d98512) (w 0x1ba616f86c08dcb 0xafc20882590e75 0x14fc37486c103c6 0x1c404142598d82)) (q (w 0x1ba616b824a80e3 0x140619a85010029 0x140628083350a35 0x117c0f580ff0c79) (w 0x3fe12c80150a02 0x78c36088cf0d59 0x101c38640ff81fe 0x1e2c10a85f683c7))) (q (q (w 0x264462803884b3 0x157442b877b0b86 0x130c26384b70dea 0x199403385b30312) (w 0x17e433180ff084a 0xe600a81cf02c6 0xee4245803f03c9 0x230c24c8465028a)) (q (w 0x1b242ae850b0cc2 0x14140d484dd0996 0x1cdc059850909fe 0x58c0fe871b0546) (w 0xe4422403f839e 0x1842e1866505f6 0x3fc00a84590d72 0x116435c803f0d2a))))) (q (q (q (q (w 0x3fc00a80db0d2a 0xc5c0c340398cc6 0xe614d86470072 0x3e43ca80d502bd) (w 0x2314199836b01ea 0x12dc42b85c30d56 0x19c0c480bf0986 0x2ce0b185f90cca)) (q (w 0x215c2e182fb108a 0x19940c484c3096e 0x1a8407f8459039e 0x1a520a2c01502c6) (w 0x191c0a2815f80fa 0x7411140398072 0x2440a881e4803b 0x61e23e81de828b))) (q (q (w 0xe8411e84450799 0x8ac14f81a709f6 0x22e405a887f0a96 0x134c46182b5012a) (w 0x1324366855d0a26 0x109406d8189098e 0xc3c0e7816301fe 0x17437a84b7061a)) (q (w 0x7e425940b5802a 0x2d4111c2a30542 0xc3c07f84250dea 0x540b180f3061a) (w 0x73c2d940b5839e 0x1e6c3c8801c879b 0x7646182150a22 0x215c151817b0541)))) (q (q (q (w 0xad20bdc4b70dea 0x215c15182a10482 0x132425b86f50a26 0x9060b181890986) (w 0x5660ac8153021d 0x512222c85b0565 0x117e14380910df2 0x76425887df1149)) (q (w 0x54432b447d834e 0xfa40b8802b110e 0x1dec3f48129044a 0x14f43c884d30b1a) (w 0x131c36684cb0dea 0x73c11581890986 0x1554240830f061a 0x7404a84650a3e))) (q (q (w 0x9cc0fe864702c6 0x18c2e182fb0652 0x5406d805d00c2 0xe433180ff084a) (w 0x3ca24cc6950602 0xc3c18681cf02f6 0x5424c864702c6 0x3ce33180ff084a)) (q (w 0x5ee17382f70ad5 0x191a079c30901e5 0xacc28a84cb10ce 0x3ce07980150933) (w 0x8ec220880304c9 0xc340e7822b0166 0xbec1938663061e 0x7404a86470602)))))) (q (q (q (q (q (w 0xc0417d832904e6 0x170c331864702c6 0xe407986a100c2 0x7634a801501fe) (w 0xe618681cf0481 0x7433184250c8e 0x111200ec0ff002a 0x1262059c163039e)) (q (w 0x191c03e8015003a 0x5440158224803b 0x12043bd8099047a 0x1bd43c8855d0456) (w 0x130c263809508ca 0x109406d88670b8a 0x58c186830f01fe 0x2d40fe806300ba))) (q (q (w 0x1944015c01500c2 0x115c31e84550d26 0x194401c801d01fe 0x115c212863d002a) (w 0x18f201cc01d01fe 0x7422b8039079a 0x2d6184803981fe 0x14cc44c82cb1189)) (q (w 0x7422a864481e7 0xcc079423b81fe 0x3fc2e885b10b2e 0x149412a801500c2) (w 0x2d4159823b0d92 0xb0432040f38072 0x7411d85070502 0x7dc288855d0072)))) (q (q (q (w 0xacc28686f50546 0x2ca01cc0f3016a 0xe600a8039016a 0x233c20882bf0d19) (w 0xe405ac7490167 0x12ca079c01d0612 0x139410f829f04fa 0xafc19540ff89fe)) (q (w 0x8f646786408477 0xac120c039003a 0xae079830903d6 0xe400e83cd0479) (w 0x1f411e402b8056 0x962079c039003a 0x143428886f50f22 0x2d400e423d83fa))) (q (q (w 0x2ca05ac0f30072 0x7406d803f0e76 0x540f5802b0072 0x90403e8241016a) (w 0x1bd429e80488057 0x12605387968073 0x46a059c7770565 0x183c30580b5880e)) (q (w 0x2b40fe817681e7 0x1a34421868a8483 0x96625080ea84ab 0xa7422183910aa5) (w 0x8543cd42658596 0x131418d42c1819e 0xd8c293889888cb 0x8542fb80950dea))))) (q (q (q (q (w 0xa0424d823d0eba 0xa43db448183fa 0x128627482a08933 0x12ce1b683730d31) (w 0x18a4242c1fd0909 0x204a264c36d0966 0xfb438f44e984da 0x1602120c24109f7)) (q (w 0xac407382110196 0x12d425d86c908ce 0x2b40fe82408a03 0x144e08f878c8483) (w 0xac228dc56d0d35 0x3b22e2c2210d96 0x33c05940ed8882 0x11061dc86e08167))) (q (q (w 0xf041df8239021d 0xfe420f842100a2 0x16f21d4c3a70752 0x1e9a0ebc68d03ae) (w 0xe8c1f883f31102 0xd322e8c37308aa 0x112a08cc0c70232 0x1b061da84ff0dbe)) (q (w 0x1b12378c2410965 0xea439486c5815a 0x190a1d4c4550722 0xb8c0b985f702c6) (w 0x139c25f8723100a 0xd0c2af85450a86 0x1bde0f580ad03fa 0x12fc23c83ed02e5)))) (q (q (q (w 0x17dc238850906c6 0xe04273880505c6 0x2b40fe86f70abe 0x1bde02e806303d6) (w 0x104c3bd86c100a1 0x110c21e82cb07f2 0x11fa1d4c4550752 0x2c2768413100a)) (q (w 0x14ec2a1843f0dbe 0xc2436283430596 0x1bfa005c1fd015a 0x1dec32084ff0dbe) (w 0x110c21e82cb0826 0xea4005c00b0722 0x90437b816f034e 0xea61848455078e))) (q (q (w 0xea421ec07d0c7d 0x5bc0d3800a8753 0x1bc425983090dee 0x11541e383a906da) (w 0xea637b82408017 0xea434c84b30115 0x2e22a800b033e 0x2c1d4c07d0c35)) (q (w 0xdb422a808a8017 0x75a360c68d0117 0xafc0ce840907e2 0x1b04120806108aa) (w 0x1b1617d85bc83af 0x1b1422183db0659 0x1b040eb836d057e 0x75e120806108aa)))))))) (q (q (q (q (q (q (q (w 0xdb43b3832f11a9 0x12ec3468541080e 0x142c3b281730196 0x178c31e85b902c6) (w 0x67c2af84c3015a 0x5cc0b1864087b7 0xe442a98545097e 0x102436283f10876)) (q (w 0x18405682bf033a 0x1902204c24103fa 0xf6c204836d10ce 0x75c0cf855f0986) (w 0x115412081fd00c2 0x67434c41d78016 0x75c34582bf0966 0x6720ebc00b08aa))) (q (q (w 0x18a40cec36d057e 0x115400581d70c4a 0x2c2e8883a8017 0x75e03e86008017) (w 0x75c305819d0c1d 0x17da005c00b08aa 0x13b4391880505c6 0x1b2c402419d83fa)) (q (w 0x112c23f83bb0aa2 0xfb41f480b10612 0x162c25e85430ece 0x198c35983c7033a) (w 0x90402e806303fa 0xef40e784528777 0x15541f48129044e 0x2543b3877b0a3e)))) (q (q (q (w 0x12f417185410e46 0x49c27385850976 0x67c3b2855f02e6 0x2b42fc8663084a) (w 0x90403085c303fa 0x3b4042412982c6 0xf1c32381290e2e 0xeec34a82fb08b2)) (q (w 0x3b612080610b86 0x17410a8213117d 0xa8c14f875d00c6 0x16142c386f50e8a) (w 0xbfc1f083b5116a 0x7dc00c820d048e 0xd2c1a681190386 0xa6c1b38333018e))) (q (q (w 0x170c35583090746 0x198c35986950af6 0x18c430b80ed0d42 0xd9c35541298016) (w 0x5e4053834d044f 0x6a41508509097e 0xb2c17d85c300c2 0xe8c3d3870907f2)) (q (w 0xbfe22c80ed0d42 0x20a41fc8227018d 0x1a841d182fb0386 0x4a417f845901da) (w 0x70e00586310c2e 0x1aac113c3670749 0x10cc24480a7074b 0x116407686a10746))))) (q (q (q (q (w 0x4741d243bb85fe 0xeec4148421038a 0x116407686a10746 0x18c42e1806105fe) (w 0x2c30b81290386 0x129c364801e8017 0xd643e740ed812a 0x1efc3b1411d8fca)) (q (w 0x4a60e680cd0ed6 0x44c0b980750969 0x58c05680b308de 0x20b428841c38252) (w 0xd8c13c82b3076e 0xb3418481eb012a 0x127c286801e838b 0x129c3a2801e839b))) (q (q (w 0x168a17fc58d0b0e 0xfa417f844b0772 0x157c1a081a70342 0xb340e281cd0a7a) (w 0x4740a6829d05aa 0x7160f58309015a 0xbfe2af84d503bd 0x11bc11581130406)) (q (w 0x7ac02e8063012a 0x33c3e0886686b3 0x5340e7812906b2 0xe9609386e086b3) (w 0x2ca026c4210099 0xf42059c64102c6 0x151c13c852b0742 0x12c423e87df102e)))) (q (q (q (w 0x10940e881d908d2 0x6840d381eb0612 0xedc1b1881684f3 0x69c13c81d90962) (w 0x7440e581eb0612 0x9e611f84f683b3 0x19021b1c86f079e 0x7921d0c3b50ed2)) (q (w 0x134c07180430096 0x131c36684670266 0x120c1dc80cd0a16 0x534237846b0226) (w 0xafc4354043839e 0xbec43583ac8097 0x38e03085c1057e 0x110a099c2bf0659))) (q (q (w 0x1363b2843f009a 0x210c1ddc2410879 0x98412f86e087a3 0x1f432043db897e) (w 0xd8a1e8c3d10813 0x141425f855d04be 0x9521b1c14d0a12 0xf321e8c24107a2)) (q (w 0x21ac193863f0602 0xf4412082fb057e 0x73c37d88568843 0x6a40a6863f02c6) (w 0x108402585bb0d3e 0x88a210c3d10482 0x10fe187830d06c6 0xc9c18083cd0c81)))))) (q (q (q (q (q (w 0x215a234c2fb057e 0x11f62de864102c6 0x11f40d481cf0df5 0x1aa40a685bd0c82) (w 0xf461e8842108d2 0x67c23f825705dd 0xfb41f481730162 0x162c25e85430682)) (q (w 0x1a7c05681fd033a 0x1abc34983091086 0x13d2058c1eb00c2 0x1bbc44c4173838a) (w 0x13ac171419d8612 0x126c1158095042a 0x67414e82d5059a 0x7ac0b9869b038b))) (q (q (w 0x9dc13087b485df 0x67c13242138426 0xaca132c53d0abe 0x45c3bd82650a1a) (w 0xbbc345811783fa 0xc341ac863c84cb 0x1a2c10982650843 0x210c05882ef0d1e)) (q (w 0x7ac0e240b187a2 0x2c4354868d0d4a 0x139c3e240b187a2 0x67c148855f0b4a) (w 0x25c2e78273110a 0x107c17d81fd0266 0x18407185c10d3e 0x1bfa071c2bf10d6)))) (q (q (q (w 0x45c31f81cf0c26 0x173c2098301033e 0x53417d83ad064e 0x45c1868358838b) (w 0x16fc2dd85b10426 0xafc43580e3038a 0x38e05883d100c2 0xe442b284130875)) (q (w 0x44c0ef818709a6 0x58c0e7818b024e 0x190404a846f009a 0x2cc08b85eb0d32) (w 0x4cc19382730602 0x7ac02e806305f6 0x16f40a686a5057e 0x18405880e30d52))) (q (q (w 0x8f415940b187a2 0x2ce14083090426 0x2cc071c8430c19 0x185430186110c16) (w 0x180401f860c8167 0x2cc18b82bf10d6 0x183c05886150c06 0x1204071403f8162)) (q (w 0x185430186110c16 0x73c18084448167 0xbec300832702c6 0x1842d680b3057e) (w 0xfe058803f0c1e 0xb3417188050f1d 0x1dfa058c29d05aa 0xc0c0ff88b9004a))))) (q (q (q (q (w 0x2c414f831b060e 0x158437a87470a5a 0x17414085590ab6 0x1a4c03e86448167) (w 0x45e01f845701c7 0x155c0e581d107b5 0x5340da872b0ac6 0x1f92099c2810612)) (q (w 0x6d409985570dbe 0xeea099c309029a 0xb3409983b50ed2 0x19040f584a105aa) (w 0x196c111413380fa 0x155c37a86df04c2 0x17c4284418b8ab2 0x29c02c82a30046))) (q (q (w 0x31c08c803703ee 0xe442cf883d069a 0x21bc1e7876d04e6 0x53421280730316) (w 0xccc1b4868f0ca2 0x7e432d86e0806f 0x181436f826104be 0x155c0e581d1097e)) (q (w 0xf4c39585630ab2 0x14040bc4059829a 0x7dc10e834f014e 0x196a08cc33306d2) (w 0xa8c30283630b0a 0x109402c82770232 0x12e40bc40598482 0xd3c1c880a7079e)))) (q (q (q (w 0xd8c15181f7107a 0x6a402c830f061a 0x53421280370b72 0xccc1b4868f0ca2) (w 0xde12081330d16 0x129c37a804901c9 0x32c15a85150a1a 0xed41ad835d0422)) (q (w 0x101c1b48333006e 0x115c099868b029a 0x115c099868d0482 0x139405480ec806f) (w 0xedc27b822b09de 0xf5416a82cd0162 0x1094059819d10de 0x5cc14081eb029a))) (q (q (w 0x1f9438386528093 0x1260a683090092 0x17403181c30c79 0x1084024868f03d6) (w 0x115c024868f0426 0x9841db874280b3 0x44406340a984ee 0xf3c13e839109ee)) (q (w 0x155a058c14d10de 0x7ac21280b100ea 0x7fa059c14d0152 0x129c07f80e9004a) (w 0x32c15885150d92 0xed41ad835d0422 0x17403084250166 0x534054804903d6))))))) (q (q (q (q (q (q (w 0x21d42c040b38666 0xac443782110436 0x162425387450aba 0x53432d858d0b0e) (w 0x132c285863c81db 0x84406582b10a2a 0x3b41da835b06ba 0x101c1b483330166)) (q (w 0x124345868f0d1a 0x132c433863c8167 0xda419980b10ac6 0x2a434581eb084a) (w 0x164059830d029a 0x115c08b80370092 0x1e7431e40b1807e 0xd6c1ae82110196))) (q (q (w 0xda419980b1076a 0x164345868d080e 0x115c08b80370092 0x75c3054037807e) (w 0xde01b803f08ae 0xe201fc04b0c4d 0xacc222850d07da 0x12942eb403983fa)) (q (w 0x12e17d804c8093 0xcb411d82f70c59 0x1652026c2bf08ae 0xb2c17c81310516) (w 0xc0424b83270b5e 0x186c0e7804d0b66 0x18bc30e862b057e 0xfc1d4862508ae)))) (q (q (q (w 0xdc1d4862508ae 0xde00580370c52 0x10fa01fc6f903cd 0x1104249404d884a) (w 0x12840ec82d5059a 0x6840d380a90612 0x2c6164829880b3 0x9f40f287c50125)) (q (w 0x13743c8848f03f2 0x142428281130d3a 0x13411183b90892 0x6a40548425061a) (w 0x90402c81a1034e 0xf34323404d829a 0x2c35c804d00b3 0x1acc33186310c2e))) (q (q (w 0x1bec0ba404d806e 0x191c059c163039e 0x185c0a68631009a 0x13600580370d72) (w 0x53405482c10085 0x1acc0b781710c8e 0x2c35c86170cc6 0x18c4026805d00c6)) (q (w 0x195c3234043806e 0x2c35c814d0086 0x10e01b86310c2e 0xf0a032c1eb00c9) (w 0x1cf405b40ed8146 0x3fe1c0889e816f 0x1b204ec3730139 0x74c11a406d882a))))) (q (q (q (q (w 0x45e3f2847e8223 0x231204cc6530131 0x100c42341198006 0x4c60e082fd02fe) (w 0xbcc15c83f50551 0x1722099c4570a42 0x704382416f8692 0x20ec1f9809c82e3)) (q (w 0x23c16c8816813b 0x22c32041738b62 0x62e267869282f3 0x67634988150b81) (w 0x18fc2ea82cb09e9 0x69c0628532834f 0x191431e81c104b6 0x18f41848173034f))) (q (q (w 0x1d34299417382f2 0x5cc08d82bf07ee 0x5c4264887a82e7 0x5e622a816d0382) (w 0x1422086c08b021a 0x1a2c34881c38ade 0x7040bf816100fa 0x1a7a0e2c173039e)) (q (w 0x22440c4418b8316 0x7940cf807b01de 0x1374265854103be 0x7f434885090a0a) (w 0x53403e868b0b72 0x4340e781c50316 0x212c24940ef82e6 0x53429b818b8612)))) (q (q (q (w 0x38e12d80c501c6 0x1b24330801f03d1 0x158c2ab84cb094e 0x198446181e8803f) (w 0x3ac24e86cd0d92 0x29c00f88a1043a 0x7dc1a5834f0722 0x9e41e9401f829a)) (q (w 0xa94282855d079e 0x77c0f281ad00f6 0x71430284d4838b 0x746265818c838b) (w 0x126411081990b3d 0x9bc09a81d109de 0x32c3d187a904ce 0xed41ad835d0422))) (q (q (w 0xf34186801f038a 0x2a40c5868f0b72 0xccc071819d029a 0x101c077833506d2) (w 0x4340e781eb084a 0x1f4346401f82e6 0x7e0b9801f01df 0x81438f80cd1179)) (q (w 0xfac1f4841d0e72 0xfb406f8738821b 0x8ac11f856d0686 0x1e4c10f802708e2) (w 0x1e4428484cb03fa 0x37e34885050a82 0xed4149843911b9 0x16820c5c4530b42)))))) (q (q (q (q (w 0x52c0c5830101fa 0x1fd408681df0282 0x1b7c2a086611186 0x141426e84cb0d92) (w 0x7f4348850909fe 0x1044259819f039e 0x7ac08d82bf0e0a 0x5cc00f857508ae)) (q (w 0x101c1bd84108317 0x7c22b811b057e 0x147400f41998316 0x1a94297419d8332) (w 0x1b2437a86611186 0x77c26984d50d9a 0x73c1e6830d061e 0x7140a686a8838b))) (q (q (w 0x67415f8503033e 0x7c22b818b0332 0xc5c079401f82e6 0x7c03e860a8317) (w 0xdc00f818b02e6 0xe041c2851a803f 0x62e1bb81738056 0x1f920ccc6430055)) (q (w 0x1a3c32a83090b0a 0xac1c383850c56 0x20220ccc01f0332 0x7c0c5819908ae) (w 0x2f40a484a88333 0x7c0cc818b02e6 0x15e1898056803f 0x7c359801d0099)))) (q (q (q (w 0x5ce00f8646809b 0x1b7c2a0810d0dfd 0x142427f85050996 0x57a0c5c1fd0d22) (w 0x1d3a0afc173003e 0xa3c2f283df0782 0x89c1a580c5041a 0xe8c22c83670666)) (q (w 0xa4c3e285a68333 0x1d3c0c1419d84e6 0x2ac23584ad024e 0x5941a08205014e) (w 0x198c359816107da 0x1a4428285410bf2 0x1984026818903fa 0x230c0e785090996))) (q (q (w 0x1a440b984ff0d92 0x7430b40ab803e 0x7c35980ab038b 0x6660cc86aa8157) (w 0x17e414d80ab0d42 0x7c35c815f009a 0x84435a835e8157 0xc3422680df076a)) (q (w 0x230c0c5810d0d56 0x1b2436f85410cc2 0x141430b837f0996 0x1a4400a850909fe) (w 0x1acc19a81fd0426 0xf1c0e7816d0cc6 0x1bf 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(2,119860593524869),(3,981897982155915292),(4,1333091880732368901),(5,9335137967774550909013),(6,13134568224769045602309),(10,761166616981053492),(13,9335097462316812542088),(14,1116985623434682453),(15,1139547600761561108),(21,92915846799445),(27,9335173996571569872981),(28,5192923331756296422553007468036151),(31,3579091732649117876256),(32,53332153114653),(33,1139509673046237269),(36,1337631218246123528),(37,77380587539285585618550941),(38,1139509667610402836),(40,9187550532977523703905),(41,436895898468261917),(42,62871669684270893469147278),(43,136354543165644),(44,16643768407),(50,1918587496001439842308),(54,4612109407375734775863),(56,120960977182860),(58,27716730967),(59,11806195456741503901717),(62,6510272567),(63,508962289740324893),(69,139104932995303),(74,15089819494550180372486),(75,1153045214430691535),(76,7464233777429254097189286195888156),(77,237502900961340),(78,1139547611097506004),(81,1482915),(84,62128246087728),(85,1139472284215058452),(88,14228807835),(89,270246217769156628),(90,139104932913377),(91,103366241140905),(96,210015110283319),(97,8892375604550803300525),(99,71335183677961894102401192),(100,1026920232789540996),(104,8560329677933764706449),(105,118485651037942217458122758),(107,1720443783642538039),(108,15436488871),(110,792375319181330021054232731685),(111,614072967548305250375304667156),(113,344407132413708832925298110670436546625577),(118,99517480640669),(119,126458870292535),(121,1139547606197469224),(126,9445818456959444779153),(127,279807395833728110513388732462),(128,1769972931565568044),(131,1153058410315186389),(135,102266259734690),(136,60479716679735),(137,1819512527668027438),(139,14093861973047596662828),(140,76472675419212385923170437),(141,139104933036257),(142,58830650851364),(143,125355601207437),(144,76171182140357686848725125),(145,130306893258909),(146,1860055372157902903),(148,4169419054460850004009),(152,139102516584605),(153,139104932864213),(155,860283745827127432),(156,8818588598565325815944),(158,8412706192894945697949),(162,1441214009675595793),(164,9482765992151152500900),(172,837766848812695697),(173,4612235513113439019068),(175,1139533856866213908),(181,12950091770787864870978),(183,1153060607123431581),(184,139104798285981),(185,1139458540185239572),(187,3136252766445698842644),(188,9335174030107547508821),(189,1139547060267884750),(190,68725315854391),(195,4169450593402741030960),(199,76171182117838041390612644),(200,210013029638203),(201,126035017979635242799349786),(202,1135011022027194523),(203,20871569478),(204,626472622171580617659747049634),(205,1108009767241474203),(206,99141067878951371544231977),(211,5132043908649253976255577696411702),(217,68725181423645),(218,1657386792662081584),(219,851279847053607069),(220,136904701575337),(222,136905708339425),(225,187470893735986),(226,1116950987543322664),(227,141304157438065),(228,815247201072857245),(230,1873545276493692935),(234,414377900331532296),(235,92365487005736),(238,1337603178216423456),(241,1121523315976249510),(244,32039855016569794759639046),(245,67),(246,26374602851),(247,13221773444),(248,13355991172),(249,14161297540),(250,1859716),(262,116561924366468),(263,125358017388676),(265,508962289069236303),(267,1468220762757849094),(268,136904768807137),(273,56494705102122083274512521021310074900),(275,1085497268072390820),(276,6896281735733863683899087871188998),(277,15053020595190753755202),(279,13758644356),(280,13892862084),(281,209463139803204),(283,14698168452),(284,119860593524899),(288,454910295165706260),(289,1878069772278210637),(292,9445872495206566863053),(293,563012082607030357),(298,1153058408837709920),(300,1589797059492610056),(301,139100368961693),(302,56494339991511816412573418473323143174),(308,138554573168781),(309,8855446047465801424950),(310,1958087),(339,9335065929974743187652),(355,454914145604206600),(361,1121528813937500376),(367,136905372737705),(372,1117016417478754461),(373,139102919524565),(383,30527885981719576963317801),(386,14610298741271156064322),(396,563003283426680870),(398,4501442454832206561312),(400,12986944723789992796192),(408,9076883578782177681577),(412,37782842964560689389559861),(413,7464659628802952667877398832029704),(419,128106796458149),(426,210569697919061),(427,562996686222671901),(431,1071984270166769830),(452,508966136084504593),(453,4612235516962333753429),(454,11363649245956354228265),(455,92365487071272),(460,1711436586065731629),(462,70126147164364328347664516),(463,13429734148748914294828),(464,1121522208746512438),(466,433311053604868139712348897324),(471,13134644792563807584292),(472,1135039063399170220),(473,1135037413527748780),(478,1648379043718479918),(482,131957436039342),(485,114852565098909483380678705),(486,6308945975),(498,454914145738465287),(499,1081430),(503,237502699683890),(510,940942028867029695485570678852),(514,563012082606710825),(516,15435833431),(524,1121522215793623092),(529,136905708339413),(532,37783433377473434231472176),(535,37783433323425291303231529),(538,1121522216397602868),(542,125351037247575),(559,508960090515554321),(562,3726679203736405581904),(563,3481897),(565,1787965337157812228),(566,563003285574426679),(567,1823994134176776196),(569,229254349103172),(570,126039224602988905170174037),(571,4612194985665198800944),(572,3726683706236051423268),(573,626473226339342519792901177501),(578,9445872479811255705685),(579,47833319276551),(584,3350817),(586,15053097165180512075842),(593,1585320400987529245),(595,3547433),(597,14499618272979467206722),(598,1783483730447679532),(599,1819512527466643500),(600,1842030525603495980),(601,136905372803172),(603,3416373),(607,3547445),(608,14020088513050473963612),(610,194070581051477),(613,3547447),(614,14942340130748496445506),(616,1081451),(621,1445708812874547232),(622,3547457),(623,3187055),(625,3252551),(628,9076874572134893764776),(630,3514697),(632,15237560095721850101786),(633,1878069770868924493),(636,563017030140674077),(637,3726625146244474109972),(638,11275370536),(643,125350030385206),(645,170427993727014),(647,4612235510914549547037),(649,9261292449083476476045),(651,15301902436),(652,16912515196),(657,16107208816),(662,3514721),(665,1081398),(666,1884292),(667,15033466976),(668,12080676916),(670,3416421),(671,1135044010395902076),(678,9335178530961348853917),(686,3481969),(687,15385039458423552778281),(691,138548934582325),(692,1026920232789541001),(693,136354073264332),(695,238048428613682),(696,9298244506566039773340),(698,136905372786913),(699,1135044010664722556),(700,508966138031079441),(702,1135030259721887799),(704,1121523316177813670),(705,77380587588826834210062549),(711,136903493566660),(712,1657393389933207569),(716,98966516506685),(725,990910679572824196),(729,51682885484599),(738,423386198426812424),(739,14094443002827449352254),(741,8855504633851362640029),(742,210013029621815),(745,1153060607526084765),(746,8412706192895818137757),(747,1477242806694608904),(748,2535563671855448907461402672087084),(749,14228160596),(750,16577372324),(752,1121523864859746468),(756,1720443784515035223),(758,193520556802065),(759,3579082725450399875080),(761,9445854490153905987752),(765,37783101282034714921107488),(783,1121523316177084485),(794,1153058409979617496),(795,210013231210558),(805,1026940575633997924),(807,136904701681880),(811,32989040255024),(812,9298280544712867446997),(814,436899197338763296),(815,1040457421158785193),(816,170428463505427),(818,2031748),(820,125358017388709),(825,981901280825409620),(833,119860593524822),(840,186923755413524),(846,262472003526792244406432153644),(851,1531292599561445461),(856,25636487227),(863,71939646596761015184359593),(864,1139547611097464928),(865,210015110283326),(867,4612194980716792684580),(868,3383639),(870,3383607),(871,3416445),(872,209461126332464),(873,1071984270166614182),(874,1013429776952729733),(875,27716730935),(876,9150670551779823460556),(877,9445818456959444779215),(878,7748142940296344128765738736795692),(879,3383679),(880,262470492037476332793191841836),(881,13614260143428863828028),(882,9445818456959310561485),(883,1724940787072729168),(884,563012082607071317),(885,3121473),(886,37783433377473435774976036),(889,4058720597062372016160),(890,3416405),(892,1445708813008764960),(893,169878707732528),(895,210014908956727),(896,3137857),(897,12617949221),(898,16577429685),(903,262470492037476332793527459884),(904,1139529467276443805),(905,3579091732649252093984),(908,14563328084),(912,609139043437913678974176051366),(915,1013428677710028996),(919,1720442135448633391),(920,208915598639164),(921,1769481),(922,4612100382582146220070),(924,170427993702438),(927,208924121587772),(928,277332120402534598015944507438),(930,3449175),(931,3449161),(933,76171182117838041390874820),(934,118759403962501),(935,1139514621721690274),(936,3449129),(938,210564866080828),(939,136905372786901),(940,37783433305410893599178784),(941,1387141674270367780),(943,1153045214162190431),(946,1139514621251829917),(948,1121527164602982497),(952,29318738792165015527071764),(954,14020088513050473963580),(956,1153058409979633880),(957,186923755470933),(958,17613609726801645310645872814238875652),(960,1135039063399170237),(962,1445724207111176252),(963,1589832798251384880),(965,1477236208819634246),(968,3481929),(975,1121528813870391512),(977,1687751),(978,103366240837765),(980,11678318759),(981,563000534983172128),(983,37783433377477284535599152),(984,1031445275444158597),(988,15235195044),(989,936828446616682629),(993,4612194984565083340848),(994,1477224662806372369),(995,125906229543045),(996,495447640218402848),(997,131951059410985),(998,1950092727538810912),(1000,136349105922089),(1001,1139534415280120018),(1002,9076870068535266418886),(1003,972894631594369157),(1005,210015110414398),(1006,1135032458745126981),(1008,262471398990104467994314973190),(1009,9445872497403912167588),(1010,25636462686),(1011,1085497268072390852),(1014,114861087508179586625601596),(1015,1613989),(1016,1333088032240345093),(1020,2271899778577775274351287710793772),(1021,1837530228068040750),(1022,549490835746947104),(1023,2287612460464636952584),(1024,1477236207812411397),(1026,1477234009930588228),(1027,1026939476592181380),(1029,1026940575633998021),(1030,1878069770600489028),(1031,227053312335922),(1032,176475777458226),(1033,9076843046387410583720),(1036,1720563082533199951),(1037,4612194980717128228900),(1038,99143944872889204607582214),(1040,936845489248256133),(1042,1139547611433017560),(1043,1139534415280120004),(1045,1026939474444435624),(1047,108313170747432),(1049,14496702597),(1050,1049447026616762533),(1054,1121526065091354820),(1056,756696556351094920),(1057,140754200355045),(1058,14496899205),(1060,20804198450),(1062,68725181546525),(1064,123709823819986),(1065,9335137992517187502225),(1066,125906699329705),(1068,9335178530960543547549),(1070,14497128581),(1071,118761551708365),(1072,279256165937201184),(1073,1441185968370745361),(1075,20804198453),(1076,210014909087799),(1078,9335137996365948010660),(1081,1441205211233746973),(1083,911200342696493439755529879600),(1084,140754200477909),(1086,16711852168),(1089,1648379043718479921),(1093,9076870067985174806567),(1095,170978219360304),(1097,9076870068535266394318),(1098,14161453220),(1099,1711436585126027349),(1101,14496899217),(1104,1657386792527724585),(1105,1441214007326769193),(1108,941302905360121864),(1109,229254953140309),(1110,122105418945716624359235621),(1111,17614319690372888063741565640026431525),(1115,1711436585125773371),(1117,14905446623357811671084),(1120,126458468614348),(1121,22951944199),(1126,1121524412400869428),(1127,140754200354985),(1130,74357830281905344559308966),(1131,1116978477884285013),(1132,1117016417277452433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692197,get4 s2692197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ac086c02703a9 0xf340b9418b84fa 0x79403d81de83a3 0x1bd426982a10446) (w 0x4320e9c4c30d9a 0x62c34e410d84fa 0x170c03d81ad095a 0xed41af85c708f6)) (q (w 0x77c15a844d0422 0x137436486df03ca 0x7a4151850909fe 0x59406580cf019a) (w 0x6240c6816107d6 0x74418681d30cc2 0x198c35984250d56 0xc5c06f86a1039e))) (q (q (w 0x2a4026817302be 0x71400f80ab029a 0x16f200fc01f0d66 0x10604581790082) (w 0x1f431f81a704d5 0x128c2d8404d8082 0x6d42b081a70a5a 0xf3432283a1029a)) (q (w 0x10402681d70612 0x198400480648083 0xf9423984c3093e 0x1cc0e085d50596) (w 0x792004c1fd02da 0x1f843bd404d80ee 0x135436486f51186 0x242dc804d09a6)))) (q (q (q (w 0x182c34781eb0d16 0x73c071868c8013 0x160410882b480e7 0x52405380e50196) (w 0x1a3419a836904aa 0x134c26b86c90ea2 0x2403985b9009a 0x1b04349814d0152)) (q (w 0x104305863d039e 0x162004c01f006e 0x24020c6950612 0x12602480ea8013) (w 0x24414384db0289 0x70409e87e280b3 0xfdc415407385f6 0x11e203bc2bf104a))) (q (q (w 0x1ee1f68165115a 0x1352055c025090d 0x37e02687e11156 0x1de01b80770011) (w 0x230c0f5825d0b65 0x134c26a86c90dea 0x53412b804d809a 0x1a942de86a91182)) (q (w 0xbdc29980f3039e 0x6041a2843b05ce 0xfc41fb81710f8e 0x2094208809d0c9e) (w 0x7c14d8077057e 0xdc0048457062e 0x21c289854c806f 0x11640e082fb0b96))))) (q (q (q (q (w 0x10c004807380e6 0x10c24286a080ef 0x10cc01c409d806e 0x27432381cf0d42) (w 0x2343e64039806e 0x214c0ce85a709de 0xa42e240e38652 0x4d41b285a70422)) (q (w 0xf8c1f883f902ae 0x15c19183a70876 0xf0401b86170012 0x214c3e880e281cb) (w 0x185c2e1803901ca 0x191c0e786a103fa 0x1d3c0cf80770012 0xdc2fc8043013a))) (q (q (w 0x8a403d81c28073 0xe4187830d0fc2 0x1acc04e874f024e 0x2ac23781cf0bf2) (w 0x185c0fe80430c8e 0x170c02d805f0d42 0xdc331801f00ee 0x1b6a01cc0370d56)) (q (w 0x16e17b817b00ae 0xcb4193828f00ad 0x2401c805b80b6 0x2ac06f4039806e) (w 0x84c32381fd039e 0x170c35086630d66 0x185c0a6801f00ee 0xe402fc6b9006e)))) (q (q (q (w 0x116402f4039806e 0xe601b80090072 0x2a02fc0570651 0xe42fc829b0332) (w 0x15aa005c0370012 0xeac01e805f0516 0x1f8c2218087018a 0x12c0e085d30206)) (q (w 0x13201ec5f905f6 0x170c025c647039e 0x53402180a9007a 0x2400f800b0d72) (w 0xe401b86170d66 0x22842ae84c68017 0x58414283910312 0x5c0c185a706a2))) (q (q (w 0xccc33280c5006a 0xbec0e080870072 0x1ae40218647039e 0x24005861708b2) (w 0xe601b86ab006e 0x53435980a90095 0x2c22c86b90c2e 0xdc01c85c30012)) (q (w 0x11543bc4009803e 0x233c352802a8017 0x1f9201bc009003f 0x1abc18482810dce) (w 0xac1c083830d1e 0xde01b84550012 0x2401b8457003d 0x1acc00e8008803f)))))) (q (q (q (q (q (w 0x1e8c35f4009803e 0x212200ec10b0782 0x1e1c18f401f82c2 0xbe0178118806f) (w 0xe60cf81db10ed 0x83a01ec2811141 0x91c13382950daa 0x202c0f982ac8087)) (q (w 0x34a025c239000a 0xc3415940018002 0x17e10a82b6809b 0xfa03ac30900e9) (w 0xc9201fc281029a 0x1b5402587bb04e2 0xabc10480170416 0x12e15d82a9052e))) (q (q (w 0x1de0a681510b25 0x79203dc02508dd 0x54414286570072 0x1b342d3855d09a6) (w 0x219c0e7804b098e 0xbcc35c86470cca 0x18c415d87d307f6 0x7bc15340398d2a)) (q (w 0xa3c002823903e6 0xbcc196809705d6 0xe4002c4590576 0x27625887fa8073) (w 0x14da01cc0390d29 0xbf404382af002e 0xaf40cf81a90b72 0x2ac32b863c8157)))) (q (q (q (w 0x1a4c0dc860b029a 0x4cc31282bd0016 0x124404940398072 0x2401c86768157) (w 0x37e37d838c81a7 0xe433680b501a5 0x17cc20840d38012 0xaec02d40e3857a)) (q (w 0x2bc100834080b7 0x3ce15e841081cb 0x152085c15d01ed 0x8042eb4055808e) (w 0x172c42c4119804e 0x4bc1de413585fa 0xccc1be412f8896 0xe44053835106a6))) (q (q (w 0x1f141ea80eb03ee 0x160a09ec14f0052 0x82c1a841498576 0x3bc320415f818a) (w 0x3bc09986aa81df 0x1c1421b82a881df 0x5c615e840f07ea 0x5ce0148259063d)) (q (w 0x3fc03582cf09e1 0x464450846b088e 0x157425681e500be 0x68c26e86c90e8e) (w 0x14a429583b9035a 0xdc01f85310a4a 0xc24140808f063e 0x149201bc14d0152))))) (q (q (q (q (w 0x5ca02fc31f00ea 0x1ae048814b0506 0x1d608b841b0db9 0x41a054c1cf0c8d) (w 0x104203845506da 0xcec2eb411981de 0x1e442338281029a 0x101c43c41738aba)) (q (w 0x16c20bcc0ef0082 0xdc2d7417b80fa 0x23c0d4803e8307 0x217c334403f8b76) (w 0x6140bf84030556 0x20d40c0418b857a 0x10dc15482af0806 0x62e15e818b037e))) (q (q (w 0x3bc20384230072 0x5ca0ccc04102f2 0xc2415985110e66 0x73c3224173887a) (w 0x18bc09a819f05fe 0xfec09881730d3e 0xbf415781f70e22 0x3841124173857a)) (q (w 0x1d4322827b0a16 0x130c2738585100a 0x18bc09a819f0abe 0x50c0a386af0d3e) (w 0x7ac1848173029a 0x7dc38883fb0262 0x1d615e82fd055e 0x5ea070c18b02e1)))) (q (q (q (w 0x7ac056811d006e 0xde184803f0612 0x1694034802d0a45 0x1a7c056806b007f) (w 0xde18482bd006e 0x189c31581830c5d 0xde0f58075006e 0xa041c7808f00bd)) (q (w 0x20bc034405f8c2a 0x17c2d682fd055e 0x66407082bd006e 0xde02081790232) (w 0x52401b40418266 0xdc020805a80bf 0x12c2d5405b80be 0x1cc2e1808d0b4e))) (q (q (w 0x17e17982bb0bf2 0x204c18080430649 0x17c0f284d30dae 0xfd41ff82970c8e) (w 0x3bc15480a9104e 0x1ae40a6837f05e6 0x10430b805b08b2 0xc5c01c80370576)) (q (w 0x1f5201bc0ef006e 0x3343be4039877e 0x1a5c22d86ba8087 0x15fc1e5844c80b7) (w 0x2cc25a84bf0dbe 0x17e20a816302ea 0xd72035c2db0bf5 0x2431140738f52))))))) (q (q (q (q (q (q (w 0x2433940758c42 0xedc22840b38d06 0x69434e40e18616 0x105421440ef835e) (w 0x2431c4119839e 0xa1409e411d8c76 0xa40ee80ea826b 0xecc1f0413d8296)) (q (w 0x179c1b4818e8293 0x27c0828425080a 0x1e8a04fc5f5014a 0xdb41b0835d077e) (w 0x29405085eb080e 0x2840f141058bf2 0x1c842c04171814a 0x242ed804106d2))) (q (q (w 0x5c427e809f0bfa 0x14e408285eb080e 0x2842fc85df0146 0xe0018109014a) (w 0xc42020c3a3044d 0x217c107409f82d6 0x28e0fc829e8143 0xc9a052c2f5055d)) (q (w 0xb44216410585ca 0x28e16e80a28213 0xd841ad813b0789 0x542c785da8277) (w 0x7bc0f9816d09a2 0x8dc11782310d06 0x7bc2c740158006 0x192a0b5c00303e6)))) (q (q (q (w 0x5c61c88393107a 0x7e366801f0191 0x15cc3ba819f0ba9 0xb2c1708007003e) (w 0xda428b85330716 0x7c40fa84071026 0x2cc28c8171002a 0x8c40b585db03de)) (q (w 0x1e0018237045e 0xfa419e801f0a75 0xda428b81fd000e 0x7d420381711026) (w 0x146400a81f103de 0x8c411782370166 0x14cc0b585db0006 0xac27e40078a6a))) (q (q (w 0x2428c84d1080a 0x8dc11782310d06 0x5600385390006 0x5432583690e95) (w 0x7bc0fa83c70a6a 0x8bc11886830012 0x108a00ac003046e 0x14d400fc40706e2)) (q (w 0x1462059c0150bb6 0xda428b8037080a 0xf1c29a84070276 0x1c29c81f103ea) (w 0x2cc27e80150bb6 0x8dc11782310d06 0xaec05240158006 0x5600a8664814b))))) (q (q (q (q (w 0xaaa059c03107cd 0x61409dc85f068e 0xaf4050858e82d7 0x6600c82ae8143) (w 0x1b92008c01100d1 0x654043417185e2 0x2340f340838106 0x116c31a41738362)) (q (w 0x73c0b1886082f3 0x2174155417b8362 0x62e2bb86a28307 0x1aec02d87790d59) (w 0x62a02dc133062e 0x62e0b1814d01be 0x7ba0c7c1330a7d 0x65605280690026))) (q (q (w 0x16c30c85670315 0xafc0e7818f032a 0x4cc32481330bfa 0x7cc0f782aa80b7) (w 0x4444a81828317 0x16c319818b0023 0x16e09985fd057e 0x3020c5c2070e4d)) (q (w 0x18a20c7c5990eaa 0x16c03a41998aea 0x664317419d8c66 0x69e3d188128333) (w 0x16520d6c2190c51 0xb7c2ff814b1066 0x21142ff41bf857e 0xafc0df862f029a)))) (q (q (q (w 0x165414287c2837f 0x6fc15f8069005a 0x67416586270726 0x1e140b941bf886a) (w 0x6fe0df819882e7 0xa140cf86e307a9 0x3c2ca8087029e 0x1a420a8393005a)) (q (w 0x67421a8627057e 0x46430d400f837e 0x674313814d0362 0x3e00785af086a) (w 0x6b400788cd0bfd 0x6bc2ec400f8332 0x11dc08c83b7034a 0x14e20a7c1cf029a))) (q (q (w 0xa42f7400f801e 0x1d400f86288333 0xda4211419d8c66 0xdc31481ad880e) (w 0x1d63198075033a 0x1e2c2eb8025042d 0x1d4311419d8502 0xd34090834e80eb)) (q (w 0x2c40cd40bf817e 0x4860b280428163 0x66e03a80d70c35 0x1c2097c12f089d) (w 0x1b3c3f6407185da 0x94410641bf8a7a 0x23c28741c3802e 0x8b41338148838b)))))) (q (q (q (q (q (w 0x760aa8331003a 0x219a085c0330215 0x542914149898e 0x181c004860883a3) (w 0x1a241ab85b683a7 0x1a1a0ebc66b0c46 0x6da0ecc6770012 0x21542b8835d01aa)) (q (w 0xdbc19980bd0bba 0x614062801483b7 0x77c08a842a802b 0xbc42b54115835e) (w 0x1bac39841dd85ca 0x78e0e781b103be 0xe20cbc1970319 0xde4085403986ce))) (q (q (w 0x2761c1809c8217 0x4d20b9c1b102e5 0x1cbc25740db81b6 0x9a40918082826b) (w 0x197c05e839c8247 0xc3409741e78666 0x3e2097c5550456 0x76c1a6801307b2)) (q (w 0xccc32f80bd03ce 0x4be24a812e8027 0x218a0edc27b0641 0xc4c08241e9811a) (w 0x16c0158678820b 0x7be34486190d6e 0x2640c880af0085 0x7a433080eb01d2)))) (q (q (q (w 0x129c36f856103be 0x13b41cb84dd0996 0x8941c484ef09ca 0x193c35187dd058e) (w 0x199c35b82850d5a 0x2660a58029039e 0x26435d85750d59 0x19e415f81ef062e)) (q (w 0x20cc28c405b80b6 0x16e15f805b0b52 0x2661ae83b510d1 0x5da02dc05b0c91) (w 0x137406e40e989f6 0x16c35e40dd8996 0x9b4199881281d7 0x5de20383690ed2))) (q (q (w 0x15f2089c1290225 0x20a075c64901d6 0x20f41a681c30172 0x1d32041c3330246) (w 0x32205cc7d70806 0x28632780a10806 0x32614b82e510a1 0x662091c0eb0d11)) (q (w 0x24433e828303fa 0x72c36888b68323 0xb741c54199834a 0x222c07341c38736) (w 0x2be07280af065e 0x78a0e5c209055d 0x6c403541e985c2 0x1d5c32c406b811e))))) (q (q (q (q (w 0x109431481ef880e 0x7c6310800f00ea 0x1dec27f86df0335 0x188c03a81f105ae) (w 0x1064313800f0c4a 0x7c60e788728337 0x189403a846d0c35 0x188c15e8621001e)) (q (w 0x149c0ed400f8336 0xe7c44b407589e6 0x20020cdc54b0456 0x84405741db804e) (w 0x1ca013c1db004e 0x18c2057c09d024e 0xbdc341400f801e 0x157401e41db85ce))) (q (q (w 0x15bc2c6403d8292 0xedc07f863703eb 0x58c06f81a1036a 0x15740a68129039e) (w 0xf601e864d0292 0x73c0a6881103c9 0xfac0b281348253 0x18dc07084cd0252)) (q (w 0xe5c1ca864d0d02 0x5340f284d30dbe 0x943ff4129839e 0x12bc072804308de) (w 0xfb40b381650e5e 0xe5c326868107d6 0x135429e84d30dbe 0x10e0e7814d03ca)))) (q (q (q (w 0x85c1f78337043d 0x113c22682630792 0x1d1c26986df09ba 0x1a0425684e309ae) (w 0x95c0ed40e5872e 0x104c20d843b01fe 0x115c1c8864d01ca 0x3961c986890d0e)) (q (w 0xe543268681013d 0x110c17d85b6813f 0xb140c9819f0346 0x1ac42e683b7013e) (w 0x33422b80e5083a 0xc5c0218739019e 0x13541c986890722 0x1a1c26986df0d9a))) (q (q (w 0x10e0e7814d03ca 0x10e02181290cf5 0x4c433581fd0339 0x1a2433d880f09ca) (w 0x1a0425584e10726 0x16dc1ca81cf0c9a 0x10c01e800f011e 0x7d431b80e10cf6)) (q (w 0x5fa04fc67b039e 0x3c0e0809f02c2 0x1a24047803d0b6e 0x10e33d83930086) (w 0x27e19983670185 0x1d6a061c09103c1 0x72a067c4bf01ba 0x19c05c40dd85e2)))))))) (q (q (q (q (q (q (q (w 0x2e60b3812080cf 0x472070c2bf0c79 0x17a431d40e5857a 0xf5c028863c8243) (w 0x4a61b4833308b6 0x193a08ec1ad0239 0x31406340e181c2 0x1d2c1d8820d069a)) (q (w 0xd6c08187a3045a 0x482039c33300e6 0xd2c0fb880d0b0a 0xed408e864907ae) (w 0xda419980e100a2 0x93404140c59086 0x31e1b481e7041a 0x20f43a582530105))) (q (q (w 0x14c2d88083818e 0x3840f38281001e 0xda4199811d017e 0x14e31c80c50c8a) (w 0x14a062c36903cd 0xd2a029c64f057a 0xed409485e906aa 0xda419980e100a2)) (q (w 0x31e421811d0c92 0x6d41c884750ab1 0x19140a682810f5e 0x38402883b5018e) (w 0x14c30083690666 0x18ec31c811d0c92 0x192420a864f057a 0xaf431c4053823a)))) (q (q (q (w 0x1924327805305ae 0x1a5a029c0e1023a 0xac31d405b80b6 0x101c32184230c72) (w 0x1ba407540c786e2 0x386029863f0012 0xe242cb88330a65 0x2407583930a0e)) (q (w 0x18f415f80530c7e 0x1914063860101c2 0x60c40340e18c76 0x3c3a680a0823b) (w 0x192408e8403080a 0x18fc15e863b006e 0x1914063860100a6 0x16da070c0e10c72))) (q (q (w 0x38208ec5b50012 0x4ba090c63d0aea 0x16140e68819012a 0x3a42af81c30a1a) (w 0x25620a80ad03fa 0x2072074c30908c9 0xc14012879109c6 0x11940ea85050616)) (q (w 0x10540fe81c3053e 0x45a074c2d701d2 0x9d436f863b0612 0x10bc14f80e909fe) (w 0x7ac07083c7082a 0x7f409082d70c86 0x14e029863f0c72 0x14e029875701c1))))) (q (q (q (q (w 0x14e02980c70c01 0x192407080e50015 0x1b3c1fe405380a6 0x312063c3930a7a) (w 0x3161b88333017e 0x262070c4230ce9 0x1cd42b980cb0dbe 0x166a04cc4150e62)) (q (w 0x38408c81511136 0x108c327866f00a6 0x3961b884070356 0xdc420384230cd5) (w 0x1374061859a81d3 0x35c065858d0216 0x6ac22d866d0632 0xafc07240c3839e))) (q (q (w 0x14c07480c308c2 0xdc42038423084a 0x35e06583188187 0x71a061c0c3119d) (w 0x101c0de840b084a 0xf0400e40e586e2 0x7142da80ed0206 0x39407084150612)) (q (w 0x19b40dc8719084a 0x101c061800f037a 0x4c062401d86e2 0xdc42128003003a) (w 0x101c21180c3001e 0x1f438c401d86e2 0x19e408d81b90cda 0x14c203801d003e)))) (q (q (q (w 0x7e1b88218803b 0x7c33d868f0055 0x73c02f401f803a 0x3e40b481588057) (w 0xcc0e880bb0302 0x7423680528187 0x2443d540e1803e 0x2fa072c1ab00a6)) (q (w 0xf1c125867d0666 0x35c08540bf884a 0xccc04140d780a6 0xdc412580bf0cfa) (w 0x109414d816303ae 0x1a1416b800f00a6 0x3c072859d01ae 0x3440e4408385ae))) (q (q (w 0x15e405385b70b3a 0x19f41c9881b00d6 0x109414d8685018a 0xf9a035c37105ae) (w 0xcc0ae80f90176 0xe9405b40bf86e2 0x67c0d781a50616 0x1d6403a865d063a)) (q (w 0x2fc2ce80910506 0x4c33e8415039e 0x384340808300d6 0x14c0f5842505ae) (w 0xc00e829b06e2 0x2cc00d4013803e 0x1ae00480b28037 0x1b4a03ac4c50bd9)))))) (q (q (q (q (q (w 0x3b40bf80d50272 0x1d416c811d0382 0x6c33e829b00d6 0x30c2ce401b8012) (w 0x1dc200dc0090036 0xf9a030c0610352 0x1bc035c081006a 0xcc07b81590376)) (q (w 0x56402740758012 0xd4035806f0112 0x1d406a876507ce 0x1a1402c859d0066) (w 0x3c0b18061023a 0x73c1b880030036 0x7c004808b00a6 0x7414d80130246))) (q (q (w 0xbe01783e6806b 0xbc2ce88110289 0x58c030811d0d0a 0xdc4001801b001e) (w 0x240458053039e 0xb2c14d80130246 0x4e00f801d006a 0x1b3c239861f0861)) (q (w 0x1d0407d87f88037 0x2064434842b05a2 0x1b7c367801b0486 0x7ac26984d50d92) (w 0x7620a8053066a 0x230c213800d00c9 0x1d14330877b0d22 0x161c26586f50a7a)))) (q (q (q (w 0x632006c58d0b0a 0x7e0f581890172 0x6fa017c1cf00a5 0x53a01ac39303fa) (w 0x29c363800d0e5e 0x61412a867b0cda 0x6ac0d8800f01c6 0x1a3c01781eb033e)) (q (w 0x105402980130c16 0x13e21283c708c2 0x41c22683b500e5 0x1a2c26983690dbe) (w 0x118402781191146 0xbc20383c7029a 0x109402980130c16 0x95c441404f882a))) (q (q (w 0x40426f81a70222 0x24c246848b03da 0x16634583330d1e 0x1614187809d0899) (w 0x26400d806d02ca 0x51c0a1805905c2 0x740ef81e10296 0xbc203868b0666)) (q (w 0x1054009860b0d1e 0x14c027869306da 0x6e15e866d0cf6 0x1a44461802700c9) (w 0x14f43a287470cc2 0x161c26584a70dea 0x1d04434858d0b0a 0x6dc09383c102fa))))) (q (q (q (q (w 0xb4400785b90baa 0x2540e182cb05c2 0x19b400d833502b6 0x7ac20382bd0cf6) (w 0x182c347802f0006 0x1a4c20a80530026 0x37c1cf401b809e 0x1d042a480fb0286)) (q (w 0xb0c1228263099a 0x7621580c1089a 0xdb4203801b081d 0x2ba00dc04f0d26) (w 0x3342584027876a 0x1b3c121819b0e72 0x16342c2800d0996 0x584200802710d2))) (q (q (w 0x19ec0bf866d02fa 0x6bc0d2800f03de 0x6c0cf81ab0362 0x1054027869306da) (w 0xbc0f58407084a 0x14c009860b0d1e 0x24211866c801b 0xda401b401b880e)) (q (w 0x19ec004866d0036 0x36009800d00b6 0x1634398873f0039 0x7ac20a80cf0afe) (w 0x14c00dc1ab02c6 0xbc00680b500b6 0x743cf8614803b 0x76009800d057e)))) (q (q (q (w 0x1e940c4819f111d 0x20cc03481610f96 0x1854013c1d10e9a 0x14c00e800f0f3e) (w 0x4c017800d057e 0xf1c15f8026803b 0x1dc0cf8118804f 0x1a4003802d0f4a)) (q (w 0x14c013860d057e 0xbc05a805b003a 0x3415f864f0026 0x15fc2658866800f) (w 0x9e0d584150eea 0x9c306814d0cad 0x193c003800f0356 0x16c029801d057e))) (q (q (w 0x1e009800d016a 0x36003801302ed 0x14a00ec1cf0035 0x19f2013c00700fa) (w 0x6a006c027001a 0xf1c0098609084a 0x13a4028401b80a6 0xb60038013080e)) (q (w 0x55c0228137027d 0x47c42081b70782 0x10043dc856902fe 0x167427c85b7005a) (w 0x1c6416b8191082a 0xbc00d800f081e 0x1c001840706da 0x4c304800d066a))))))) (q (q (q (q (q (q (w 0x1c6400880a08037 0x101400786e90cd6 0x4c304801b0d0a 0x742008c00d000e) (w 0xc242d9401b9066 0xbc0298011000e 0x76212801c8023 0x44a016c0110245)) (q (w 0x12402e806300f6 0x58c056824101be 0xbe0fe81cf03d6 0xf5419f827f115d) (w 0x1bfc2e680ff07d2 0x1b7c29e855d0c6e 0x13641c183b9076e 0x7943e484d309aa))) (q (q (w 0x1160e7814d03d6 0x114184807f0cd5 0x4c0e98053011e 0x116003802d001a) (w 0x96c05387330091 0x1a140a68007001e 0x7f408e802f0016 0x1a14335814d008a)) (q (w 0x1c0e980270d02 0x2c00680530026 0x100c0bf402f805a 0x3c0cf840f02d6) (w 0x73c01e8043030e 0x18243428281029a 0xb4005802f006e 0x4c0038317080e)))) (q (q (q (w 0x2e006833500a6 0x15642ea82cb1155 0x3c450811d0382 0xf4021828100fe) (w 0xb60e98335062e 0x1c64016808b0d09 0x2c15e8123001a 0x1c02980130022)) (q (w 0x6444a4007804e 0x8cc260400b8552 0x1c0a006c2dd0406 0x14f401a83af033e) (w 0x5b40c7401183fa 0x660d5802a8027 0x5ec398807902e9 0x183a013c1b102c6))) (q (q (w 0xaec06e402b800e 0xbe055822a805b 0x3a01ac181001d 0x2ec0074037830a) (w 0x10e0b4800e807b 0x3a022c0bd001d 0x1d3c0074049836e 0x1463a6800e809f)) (q (w 0x3a029c7c7001d 0x178400740598f72 0x1ae0b7800e80c3 0x3a036c1c9001d) (w 0x96c00740738bba 0x1de0b680d280eb 0x3a03dc15f001d 0x22540074015802a))))) (q (q (q (q (w 0x19e033800e80ff 0x3a040c09f001d 0x44007400b8016 0x19dc0038670801f) (w 0x44004867e8023 0x1b8410180c68107 0xe4c36788970bb2 0x22e15d81948113)) (q (w 0x1a1a048c00901d5 0x1032049c67f000e 0xfd409d409580e6 0x25643c80f3012a) (w 0x272015c02b0c2d 0xafc0bc4099825a 0x2860d98090813f 0x2ae2b580071181))) (q (q (w 0x7ca057c00503b1 0xbcc15d88510016 0xfdc02885da8017 0x2c0ec82bf0236) (w 0x2e04980090006 0xc5c028c0770d55 0x2e00580930266 0x76403bc0070105)) (q (w 0x11b4048400b8016 0x2d620b81088167 0xaa010c0210441 0x11401540b781f2) (w 0x2e607a802a808b 0x1d02054c0070151 0x5f404840bb8706 0x17e0d5805e817b)))) (q (q (q (w 0xaa05fc3790055 0xdd401540c386ee 0x31e1b5802a818b 0xaa068c36f0055) (w 0x54c01540d382aa 0xce019802a81af 0xaa018c0310055 0x354015403d807a)) (q (w 0x376078802a81ab 0x36a015c0f70055 0x1141a740db878e 0xafc16940df818a) (w 0x1c29a40bf817e 0x1c35240e18cca 0x8407340e38d66 0x86273849f004a))) (q (q (w 0xda012c04500c1 0x30c012403d807a 0x2dc06c80b8804b 0x36619c809080c3) (w 0x39634a80070d19 0x2352073c03101c1 0x2aa074c0d101aa 0xc5405540eb8512)) (q (w 0x39c05b40ed820a 0x114062806d01a6 0x2de073806880db 0xd3c1278781006d) (w 0xccc0638045069a 0x43c021803481e3 0xccc040804501d2 0x35401540438006)))))) (q (q (q (q (q (w 0x33a015c0d101a6 0x4ac04e40cf8356 0x34600385bc813b 0x34e14582910155) (w 0x122074c003021d 0xc02740498006 0x3ce00185aa809f 0x1b2045c0030115)) (q (w 0x1c32040038006 0x6ac067809a80db 0x6a40f8409b839e 0x7600e86ac819f) (w 0x33e04786f9019d 0x3d6323807d0d0d 0xa5202ac28d00a9 0xcb404b824911b2))) (q (q (w 0x34c3af40f785e6 0x23403c85a70026 0x3dc35e817b00be 0x73c2e186b9020a) (w 0x4e07a86950576 0x19dc009805108b9 0x1a1c359866301b2 0x1b64192401381ea)) (q (w 0xb400b805700e2 0x5e05282f50576 0x4c06c808b0ced 0x1a5434386b30cc6) (w 0x9a009c64701ea 0x130c35e84b70d9e 0x1a542e18849000a 0x191c045816301ea)))) (q (q (q (w 0x1607a86950026 0x191c359866301b1 0x1634380050cee 0x4e0ef87010fb5) (w 0x1902013c08d02f5 0x140038281019e 0x1c35480930612 0x1400385bd000a)) (q (w 0xcc43e402d81ca 0x1c099808280a3 0xc5c002805b000a 0x14401385a080bf) (w 0x1c32080a10ce2 0x6403c817a80a3 0x14400386410136 0x24c016800500be))) (q (q (w 0x24409986748033 0x146002831700b6 0x1415f8027007d 0xb4049801900a2) (w 0x1200cc0190c8a 0x102200cc01901a2 0x24c0728005000e 0x24403b8678804f)) (q (w 0x22c00c402d8126 0xafc05b4019804e 0x19c406c8640804f 0x1400380190d4a) (w 0x2aa00cc09303d6 0x5c408280ed0db6 0x1024049403f8572 0x16e0028051800e))))) (q (q (q (q (w 0xf1c00280070039 0x116c01f401d8032 0x3940028019007f 0x14003867100b6) (w 0x16c05f80e480bf 0x72038c019000a 0x17c03880930012 0x1a401180008013)) (q (w 0x18c2af8021093e 0x9040fe80ad00ba 0x116c0f584110966 0x2440d580710032) (w 0xafc004809300be 0x602d80e5000a 0x21b2002c28f01d5 0x402280c500b2))) (q (q (w 0x6600080248013 0xed406380d50da5 0xc240e786f30d56 0x170c027808f0502) (w 0x76000804500ea 0x7434a82f310a1 0xdc00c86b90c8e 0x114004807f006a)) (q (w 0x1fbc3f340098002 0x661d186ab0082 0x422a82bd0129 0x23c38940198032) (w 0x1ac35585c30152 0x1ae4231814d0502 0x6418483170012 0x6c2d040098002)))) (q (q (q (w 0xc240e786a908be 0x2400382bd0c82 0x1ec33240098032 0x2600480928033) (w 0xbcc00dc7b101e5 0x48c00480e50576 0x7603e80928013 0x1fc155820b01c1)) (q (w 0x39400080450576 0xbd400d401d803a 0xe44113401b8576 0x52c09e8173014e) (w 0x62010c1b1011a 0x842d3805507ba 0x15c19583250596 0xccc040801b0b86))) (q (q (w 0xa240e780090d56 0xaec0c580c90156 0x66000807d01ca 0x240d8808d0f55) (w 0xaec17a80968037 0x236400d85a68043 0x15c04b832b0596 0x6422e80210b86)) (q (w 0x3240558009084a 0x1f407282bb0316 0x22ea004c01d0126 0x1c3c0c68189019a) (w 0x7c0fd81eb099a 0x243234019809a 0x1a403380e08013 0x2415e801b8002))))))))) (q (q (q (q (q (q (w 0x38401880608013 0x1140398043003b 0x13a010c001018a 0xc401e80b901aa) (w 0x7600080e1003a 0x48c00e80c70d55 0x1aaa00ec001008a 0x8400e842501e2)) (q (w 0x2cc323401d8002 0x8634380090cee 0x42011c0910125 0x190404980b30012) (w 0x19da010c021000e 0x2433a866d013e 0x402440258042 0xd600080648063))) (q (q (w 0x20201bc00100e5 0x400740418002 0x10e0008044801f 0xf2001c0010005) (w 0x406f403d8002 0x1260008052808b 0x6f2000c0010029 0x39200ac0c3006e)) (q (w 0x7dc42640378042 0xccc00180450b86 0x1243324003813e 0x212022c09f07ee) (w 0xf0407480310162 0xccc00482e91126 0x65a020c3670082 0xe41ae82110196)))) (q (q (q (w 0xccc0228041077e 0x27c3558367039e 0x153c0f681248073 0x1f6c18783bd013a) (w 0x51c2b986df0d86 0x6c40f487310286 0xc01c85c305c2 0x8c0498335039e)) (q (w 0xdc04f86ab004a 0x1aa400386b88007 0x191a001c0030047 0xc31e8645013e) (w 0x59442440038042 0xfac39c40258dc2 0x1b340e780cd0e5e 0x5400e40398dbe))) (q (q (w 0x9200ac0370086 0x1b3c1218399016a 0x134c26a83b90d9a 0x73c20a88a30026) (w 0x36c0174013829a 0x13fc2ab81e50146 0x7ac269849d09ca 0x76001814d0042)) (q (w 0x642ec810d01dd 0x1b343648039003e 0x6bc2d9830d003a 0x2f40f48013034a) (w 0x1acc09181cf029a 0x2434381d90cee 0x66001801503d6 0x200ec009005a))))) (q (q (q (q (w 0x2f43528013033e 0x44049800703d6 0x2400180150032 0x35c06e4001803a) (w 0x1b432340038066 0x56a000c0010013 0x14407a40138362 0x1c350401581ca)) (q (w 0x6600086990002 0x7600a82bb016d 0xaa00fc03d0cc9 0x7c01886ab01ce) (w 0x7433b809111ae 0x4a00ec0190126 0x59404c401385c2 0x1b7c424818d0fb6))) (q (q (w 0x6a010c1cf0d9a 0x2bc00a401b8576 0x5400b86648057 0xb2c0258664802f) (w 0x23436785a70e62 0x5436187fd0b0a 0x2082016c1b1082a 0x52c07085a7008e)) (q (w 0xb2c0ee81e30282 0x140168301064a 0xaec06480170b86 0x740158123002a) (w 0xec0704005839e 0x214043806f01d2 0x8427f40178062 0x3ec00b82cb0ef6)))) (q (q (q (w 0x21a418680bb024e 0x2f42e181cf089e 0x19dc00c84150386 0xac0918647000a) (w 0x1fc200bc6630126 0x230c0128035019a 0x45433086910d4e 0x129c37a86cf0e8a)) (q (w 0x16142c384dd0996 0x2f40e180170b1a 0x6420a86630d66 0x19dc0e7802b0246) (w 0x24c00e8647000a 0x191c00286770026 0xac0918019082a 0x4e00d8014800b))) (q (q (w 0x5e00280bf0029 0x6e00a803f0009 0xcac01482cb1151 0xafc07e85a1064e) (w 0x440fe85b30602 0x116c0038093039e 0x6400b8005002a 0x14003801b0c82)) (q (w 0x2c00a40058046 0x29c00140078246 0x164437680d50b4e 0x1aac2ac819f0062) (w 0x19dc20a800f003e 0x4c00380050d42 0xb8412540038002 0x1a8433b80030b86)))))) (q (q (w 0x40098007000a 0x401380148003 0x304006869c8003 0xee41db80890b0a) (w 0x46423b80e3035e 0xe4c0cc8009039e 0x640088091082a 0x140098001029a)) (w 0x1eb0126 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h32 h36 h41 h44 h51 h52 h58 h59 h63 h64 h74 h75 h76 h79 h80 h92 h100 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u67 := (R u79 (R u76 (R u75 Z543 75) 76) 79)
  have u91 := (R u79 (R u76 (R u75 Z544 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692197 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u36 Z1728 36),(R u121 Z2943 121),(R Z4018 u91 91)⟩,⟨(R (R Z718 u74 74) u80 80),(R u36 Z2028 36),Z3351,(R Z4127 u107 107)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2382,Z3708,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R Z1338 u74 74) u92 92) u122 122),(R u37 (R u21 Z2710 21) 37),Z3880,(R (R (R Z1338 u74 74) u92 92) u122 122)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z3138 121),Z4039⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3510,(R Z4145 u60 60)⟩,⟨(R u85 Z1109 85),(R (R Z2461 u44 44) u64 64),Z3752,(R u85 Z1109 85)⟩,⟨(R u32 Z1501 32),Z2778,(R Z3911 u51 51),(R u32 Z1501 32)⟩⟩,⟨⟨(R Z298 u69 69),(R u37 Z1910 37),(R Z3209 u122 122),(R (R Z4058 u51 51) u91 91)⟩,⟨Z926,(R (R Z2270 u100 100) u107 107),Z3572,Z926⟩,⟨Z1182,(R (R Z2565 u52 52) u58 58),Z3780,Z1182⟩,⟨Z1545,Z2839,Z3957,Z1545⟩⟩,⟨⟨Z478,(R u37 Z1971 37),(R (R Z3314 u96 96) u127 127),Z4096⟩,⟨Z995,Z2348,Z3644,Z995⟩,⟨Z1235,Z2644,Z3831,Z1235⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2908,Z3999,(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1756,(R Z3099 u122 122),(R Z4024 u107 107)⟩,⟨(R u79 (R u75 Z761 75) 79),Z2045,Z3447,(R Z4131 u107 107)⟩,⟨(R u85 Z1065 85),(R u63 Z2388 63),Z3715,(R u85 Z1065 85)⟩,⟨(R (R (R Z1364 u11 11) u28 28) u59 59),(R u101 (R u85 Z2736 85) 101),Z3884,(R (R (R Z1364 u11 11) u28 28) u59 59)⟩⟩,⟨⟨(R u36 Z160 36),(R u37 Z1879 37),(R (R Z3179 u58 58) u64 64),(R Z4043 u51 51)⟩,⟨Z894,(R (R Z2166 u74 74) u122 122),Z3517,(R Z4150 u51 51)⟩,⟨(R u21 Z1130 21),(R Z2485 u80 80),Z3760,(R u21 Z1130 21)⟩,⟨(R u32 Z1512 32),Z2794,Z3916,(R u32 Z1512 32)⟩⟩,⟨⟨Z353,(R u101 Z1933 101),(R u63 Z3231 63),(R Z4063 u91 91)⟩,⟨Z932,(R u101 Z2320 101),Z3578,Z932⟩,⟨(R u32 Z1197 32),Z2586,Z3816,(R u32 Z1197 32)⟩,⟨(R Z1550 u96 96),Z2862,Z3982,(R Z1550 u96 96)⟩⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u80 80) u92 92),(R u101 Z1986 101),Z3319,Z4100⟩,⟨(R (R Z1014 u28 28) u52 52),Z2359,Z3654,(R (R Z1014 u28 28) u52 52)⟩,⟨(R u121 Z1268 121),Z2675,Z3841,(R u121 Z1268 121)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u57 Z2923 57),(R Z4003 u51 51),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1765,(R (R Z3104 u92 92) u122 122),Z4028⟩,⟨(R u32 Z797 32),Z2052,Z3475,Z4136⟩,⟨Z1076,(R Z2404 u15 15),Z3721,Z1076⟩,⟨(R u21 Z1449 21),Z2753,Z3899,(R u21 Z1449 21)⟩⟩,⟨⟨(R u76 Z181 76),(R u101 Z1894 101),(R (R Z3184 u58 58) u64 64),(R Z4047 u60 60)⟩,⟨Z901,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3525,Z4155⟩,⟨(R u21 Z1145 21),(R Z2511 u51 51),Z3764,(R u21 Z1145 21)⟩,⟨(R u32 Z1516 32),Z2803,(R Z3945 u91 91),(R u32 Z1516 32)⟩⟩,⟨⟨(R Z401 u80 80),(R u101 Z1938 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4085⟩,⟨(R Z959 u51 51),Z2335,Z3613,(R Z959 u51 51)⟩,⟨(R u32 Z1202 32),(R Z2592 u122 122),Z3821,(R u32 Z1202 32)⟩,⟨(R u63 (R u32 Z1562 32) 63),(R Z2883 u64 64),(R Z3986 u91 91),(R u63 (R u32 Z1562 32) 63)⟩⟩,⟨⟨(R u79 Z648 79),(R u101 Z1999 101),Z3327,(R Z4117 u51 51)⟩,⟨(R Z1036 u92 92),Z2366,Z3661,(R Z1036 u92 92)⟩,⟨Z1305,Z2682,Z3868,Z1305⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u121 Z2935 121),Z4008,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z1813 u67 67) u100 100) u107 107),(R u57 Z3112 57),Z4032⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2112 u73 73) u107 107),Z3505,(R Z4141 u51 51)⟩,⟨(R u85 Z1103 85),Z2439,Z3737,(R u85 Z1103 85)⟩,⟨(R u85 Z1488 85),Z2768,Z3905,(R u85 Z1488 85)⟩⟩,⟨⟨Z288,(R u101 (R Z1904 u69 69) 101),Z3204,(R Z4054 u91 91)⟩,⟨Z922,Z2261,Z3566,(R Z4162 u60 60)⟩,⟨(R u85 Z1159 85),Z2548,Z3774,(R u85 Z1159 85)⟩,⟨Z1533,(R u63 Z2815 63),Z3952,Z1533⟩⟩,⟨⟨(R Z405 u80 80),(R u37 Z1959 37),Z3304,(R Z4089 u51 51)⟩,⟨(R (R Z988 u67 67) u91 91),Z2342,Z3617,(R (R Z988 u67 67) u91 91)⟩,⟨Z1220,Z2639,Z3827,Z1220⟩,⟨(R u32 Z1609 32),Z2889,Z3995,(R u32 Z1609 32)⟩⟩,⟨⟨Z684,Z2019,Z3335,Z4122⟩,⟨(R Z1041 u92 92),Z2370,Z3668,(R Z1041 u92 92)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2691,Z3876,(R (R Z1314 u28 28) u58 58)⟩,⟨(R u36 Z1723 36),(R u121 Z2939 121),(R Z4012 u60 60),(R u36 Z1723 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1729,(R u121 Z2944 121),Z4020⟩,⟨(R (R Z719 u74 74) u80 80),(R u36 Z2029 36),Z3385,(R Z4128 u107 107)⟩,⟨(R u85 Z1060 85),Z2383,Z3710,(R u85 Z1060 85)⟩,⟨(R (R Z1339 u74 74) u122 122),(R u37 (R u21 Z2716 21) 37),Z3881,(R (R Z1339 u74 74) u122 122)⟩⟩,⟨⟨Z141,(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z3155 u127 127),(R Z4040 u107 107)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3512,Z4146⟩,⟨(R u85 Z1111 85),Z2466,Z3756,(R u85 Z1111 85)⟩,⟨(R u32 Z1503 32),Z2790,Z3913,(R u32 Z1503 32)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R u37 Z1911 37),(R Z3210 u122 122),(R Z4059 u91 91)⟩,⟨Z927,(R u37 Z2278 37),Z3574,Z927⟩,⟨(R u32 Z1187 32),(R (R Z2567 u52 52) u58 58),Z3782,(R u32 Z1187 32)⟩,⟨Z1546,Z2851,(R Z3958 u60 60),Z1546⟩⟩,⟨⟨Z479,(R u37 Z1972 37),(R (R Z3315 u96 96) u127 127),(R Z4097 u60 60)⟩,⟨(R Z1010 u28 28),Z2353,Z3645,(R Z1010 u28 28)⟩,⟨(R u57 Z1239 57),Z2645,Z3832,(R u57 Z1239 57)⟩,⟨(R (R u32 Z1630 32) u64 64),Z2909,Z4000,(R (R u32 Z1630 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1758,(R (R Z3100 u92 92) u122 122),Z4025⟩,⟨(R (R u79 Z774 79) u80 80),Z2046,Z3469,Z4133⟩,⟨(R u85 Z1066 85),(R u63 Z2390 63),Z3716,(R u85 Z1066 85)⟩,⟨(R (R (R Z1365 u11 11) u28 28) u59 59),(R u101 (R u85 Z2742 85) 101),Z3885,(R (R (R Z1365 u11 11) u28 28) u59 59)⟩⟩,⟨⟨(R Z162 u12 12),(R u37 (R Z1888 u5 5) 37),(R (R Z3180 u58 58) u64 64),Z4044⟩,⟨Z896,(R (R Z2167 u74 74) u122 122),Z3519,(R (R Z4151 u51 51) u60 60)⟩,⟨(R u21 Z1133 21),(R Z2486 u80 80),Z3761,(R u21 Z1133 21)⟩,⟨(R u32 Z1513 32),Z2796,Z3942,(R u32 Z1513 32)⟩⟩,⟨⟨Z358,(R u101 Z1934 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4082⟩,⟨Z936,Z2329,Z3579,Z936⟩,⟨(R u32 Z1199 32),(R Z2588 u122 122),Z3817,(R u32 Z1199 32)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z2863,Z3983,(R u63 (R u32 Z1557 32) 63)⟩⟩,⟨⟨Z625,(R u101 Z1995 101),Z3321,(R Z4114 u107 107)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2361,Z3656,(R (R Z1015 u28 28) u52 52)⟩,⟨(R (R Z1282 u73 73) u91 91),Z2677,Z3854,(R (R Z1282 u73 73) u91 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u57 Z2925 57),(R Z4004 u51 51),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u36 Z1770 36),Z3105,Z4029⟩,⟨(R (R Z799 u12 12) u15 15),Z2057,Z3495,Z4137⟩,⟨(R u21 Z1077 21),(R u79 Z2412 79),Z3722,(R u21 Z1077 21)⟩,⟨Z1470,Z2764,Z3900,Z1470⟩⟩,⟨⟨(R u76 Z184 76),(R u101 Z1895 101),Z3194,Z4048⟩,⟨Z903,(R (R (R (R Z2193 u11 11) u41 41) u44 44) u59 59),Z3540,(R Z4156 u60 60)⟩,⟨Z1154,(R u121 Z2516 121),Z3767,Z1154⟩,⟨Z1519,Z2804,Z3948,Z1519⟩⟩,⟨⟨Z402,(R u101 Z1939 101),(R u63 (R Z3237 u59 59) 63),Z4086⟩,⟨(R Z962 u51 51),Z2336,Z3614,(R Z962 u51 51)⟩,⟨Z1214,(R Z2593 u122 122),Z3823,Z1214⟩,⟨(R u63 Z1566 63),(R (R Z2884 u52 52) u64 64),Z3989,(R u63 Z1566 63)⟩⟩,⟨⟨Z671,Z2011,Z3328,Z4119⟩,⟨(R Z1037 u92 92),Z2367,Z3663,(R Z1037 u92 92)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2684,Z3873,(R (R Z1310 u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u121 Z2936 121),Z4009,(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R u36 Z1825 36),(R u63 (R u57 Z3117 57) 63),(R Z4034 u91 91)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2117,Z3506,Z4142⟩,⟨(R u85 Z1106 85),(R (R Z2456 u44 44) u64 64),Z3742,(R u85 Z1106 85)⟩,⟨(R u85 Z1490 85),Z2770,Z3907,(R u85 Z1490 85)⟩⟩,⟨⟨Z290,Z1905,(R Z3205 u122 122),(R (R Z4055 u91 91) u107 107)⟩,⟨Z923,(R u76 Z2262 76),Z3568,Z4163⟩,⟨(R u85 Z1168 85),Z2560,Z3775,(R u85 Z1168 85)⟩,⟨Z1536,(R u63 Z2826 63),Z3953,Z1536⟩⟩,⟨⟨Z466,(R u37 Z1960 37),Z3307,(R Z4090 u51 51)⟩,⟨Z989,Z2345,Z3618,Z989⟩,⟨Z1221,Z2641,Z3828,Z1221⟩,⟨(R u32 Z1620 32),Z2897,Z3996,(R u32 Z1620 32)⟩⟩,⟨⟨Z687,(R u36 Z2022 36),Z3337,(R Z4124 u107 107)⟩,⟨(R u21 Z1044 21),Z2371,Z3670,(R u21 Z1044 21)⟩,⟨Z1319,(R Z2696 u100 100),Z3877,Z1319⟩,⟨(R u36 Z1725 36),(R u121 Z2940 121),Z4013,(R u36 Z1725 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1732,(R (R u121 Z2945 121) u122 122),Z4021⟩,⟨(R (R Z720 u74 74) u80 80),(R u36 Z2030 36),Z3399,(R Z4129 u107 107)⟩,⟨(R u85 Z1061 85),(R u63 Z2385 63),Z3712,(R u85 Z1061 85)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u122 122),(R u37 (R u21 Z2719 21) 37),Z3882,(R (R (R Z1340 u74 74) u92 92) u122 122)⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3158,Z4041⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z2143 u44 44) u58 58),Z3514,(R Z4148 u51 51)⟩,⟨(R u85 Z1112 85),(R Z2483 u80 80),Z3758,(R u85 Z1112 85)⟩,⟨(R u32 Z1504 32),Z2792,Z3914,(R u32 Z1504 32)⟩⟩,⟨⟨(R u79 Z334 79),(R u37 Z1913 37),(R u63 Z3225 63),(R Z4061 u91 91)⟩,⟨Z929,(R u37 Z2291 37),Z3575,Z929⟩,⟨(R u32 Z1191 32),Z2580,Z3783,(R u32 Z1191 32)⟩,⟨(R Z1547 u96 96),(R Z2856 u127 127),Z3959,(R Z1547 u96 96)⟩⟩,⟨⟨(R Z480 u12 12),Z1983,Z3317,(R Z4098 u60 60)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2356,Z3652,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u57 Z1248 57),Z2646,Z3833,(R u57 Z1248 57)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2910,Z4001,(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1760 u100 100),(R (R Z3101 u92 92) u122 122),Z4026⟩,⟨(R u32 Z791 32),Z2047,Z3470,(R Z4134 u51 51)⟩,⟨(R u85 Z1068 85),(R u63 Z2394 63),Z3718,(R u85 Z1068 85)⟩,⟨(R (R (R Z1366 u11 11) u28 28) u59 59),(R u101 (R u85 Z2745 85) 101),Z3886,(R (R (R Z1366 u11 11) u28 28) u59 59)⟩⟩,⟨⟨(R u76 Z178 76),(R u101 Z1889 101),(R (R Z3181 u58 58) u64 64),Z4045⟩,⟨Z898,(R (R Z2168 u74 74) u122 122),Z3521,(R Z4152 u51 51)⟩,⟨(R u21 Z1142 21),(R Z2487 u80 80),Z3762,(R u21 Z1142 21)⟩,⟨(R u32 Z1514 32),Z2797,Z3943,(R u32 Z1514 32)⟩⟩,⟨⟨Z377,(R u101 Z1936 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z4083 u107 107)⟩,⟨Z941,Z2330,Z3591,Z941⟩,⟨(R u32 Z1200 32),(R Z2589 u122 122),Z3818,(R u32 Z1200 32)⟩,⟨(R u32 Z1558 32),(R (R Z2880 u52 52) u64 64),Z3984,(R u32 Z1558 32)⟩⟩,⟨⟨(R (R Z639 u5 5) u15 15),(R u101 Z1996 101),Z3322,Z4115⟩,⟨Z1016,Z2362,Z3658,Z1016⟩,⟨Z1288,Z2678,Z3861,Z1288⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u57 Z2927 57),Z4005,(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u36 Z1774 36),(R u63 (R u57 Z3106 57) 63),Z4030⟩,⟨Z830,(R Z2060 u100 100),Z3500,(R Z4138 u60 60)⟩,⟨(R u21 Z1080 21),(R u79 Z2417 79),Z3724,(R u21 Z1080 21)⟩,⟨(R u85 Z1481 85),Z2765,Z3901,(R u85 Z1481 85)⟩⟩,⟨⟨Z284,(R u101 Z1896 101),Z3199,(R Z4051 u91 91)⟩,⟨Z906,(R (R (R (R Z2194 u11 11) u41 41) u44 44) u59 59),Z3563,(R Z4157 u60 60)⟩,⟨(R u85 Z1156 85),Z2541,Z3769,(R u85 Z1156 85)⟩,⟨Z1525,Z2806,Z3950,Z1525⟩⟩,⟨⟨(R Z403 u80 80),(R u101 Z1941 101),Z3301,Z4087⟩,⟨Z969,Z2340,Z3615,Z969⟩,⟨Z1215,Z2630,Z3825,Z1215⟩,⟨(R u63 Z1571 63),(R (R Z2885 u52 52) u64 64),Z3990,(R u63 Z1571 63)⟩⟩,⟨⟨Z677,(R u36 Z2016 36),Z3331,Z4120⟩,⟨(R Z1039 u92 92),Z2368,Z3665,(R Z1039 u92 92)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2686,Z3874,(R (R Z1311 u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u121 Z2937 121),Z4010,(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u36 Z1831 36),(R u63 (R u57 Z3118 57) 63),Z4036⟩,⟨(R u21 (R u1 Z849 1) 21),Z2135,Z3508,Z4143⟩,⟨(R u85 Z1107 85),(R (R Z2458 u44 44) u64 64),Z3746,(R u85 Z1107 85)⟩,⟨(R u85 Z1493 85),Z2771,(R Z3908 u107 107),(R u85 Z1493 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u37 Z1907 37),(R Z3206 u122 122),(R Z4056 u91 91)⟩,⟨Z924,(R u76 Z2265 76),Z3569,(R Z4165 u60 60)⟩,⟨(R u85 Z1169 85),(R (R Z2562 u52 52) u58 58),Z3776,(R u85 Z1169 85)⟩,⟨Z1543,(R Z2829 u51 51),(R Z3954 u51 51),Z1543⟩⟩,⟨⟨Z469,(R u37 Z1969 37),(R (R Z3312 u96 96) u127 127),Z4093⟩,⟨Z990,Z2346,Z3619,Z990⟩,⟨Z1227,Z2642,Z3829,Z1227⟩,⟨(R u32 (R Z1627 u28 28) 32),Z2900,(R Z3997 u107 107),(R u32 (R Z1627 u28 28) 32)⟩⟩,⟨⟨Z690,(R u36 Z2023 36),Z3339,(R Z4125 u107 107)⟩,⟨(R u21 Z1045 21),Z2374,Z3680,(R u21 Z1045 21)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z2698 u100 100),Z3878,(R (R Z1336 u92 92) u122 122)⟩,⟨(R u36 Z1726 36),(R u121 Z2941 121),Z4014,(R u36 Z1726 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1755,(R u121 Z3027 121),Z4023⟩,⟨(R (R Z723 u74 74) u80 80),Z2031,Z3412,(R (R Z4130 u60 60) u107 107)⟩,⟨(R u85 Z1062 85),Z2387,Z3713,(R u85 Z1062 85)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u37 (R u21 Z2720 21) 37),Z3883,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u36 Z157 36),(R u37 Z1873 37),Z3178,Z4042⟩,⟨Z883,(R Z2164 u122 122),Z3515,(R Z4149 u51 51)⟩,⟨Z1129,(R Z2484 u80 80),Z3759,Z1129⟩,⟨(R u32 Z1511 32),Z2793,(R Z3915 u60 60),(R u32 Z1511 32)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1932 101),(R u63 Z3226 63),(R (R Z4062 u60 60) u91 91)⟩,⟨Z930,(R Z2299 u41 41),Z3577,Z930⟩,⟨(R u32 Z1193 32),Z2583,Z3810,(R u32 Z1193 32)⟩,⟨(R Z1548 u96 96),Z2859,Z3981,(R Z1548 u96 96)⟩⟩,⟨⟨(R u76 (R u75 Z600 75) 76),(R u101 Z1985 101),Z3318,Z4099⟩,⟨(R (R Z1013 u28 28) u52 52),Z2358,Z3653,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u57 Z1251 57),Z2674,Z3835,(R u57 Z1251 57)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2911,Z4002,(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1761 u100 100),(R (R Z3102 u92 92) u122 122),(R Z4027 u51 51)⟩,⟨(R u32 Z793 32),Z2051,Z3473,Z4135⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u63 Z2399 63),Z3719,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1367 u11 11) u59 59),(R u101 (R u85 Z2746 85) 101),Z3898,(R (R Z1367 u11 11) u59 59)⟩⟩,⟨⟨Z179,(R u101 Z1890 101),(R Z3183 u58 58),Z4046⟩,⟨Z899,(R (R Z2169 u74 74) u122 122),Z3524,Z4154⟩,⟨(R u21 Z1144 21),Z2488,Z3763,(R u21 Z1144 21)⟩,⟨(R u32 Z1515 32),Z2802,Z3944,(R u32 Z1515 32)⟩⟩,⟨⟨(R Z400 u80 80),(R u101 Z1937 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z4084 u107 107)⟩,⟨Z944,Z2333,Z3603,Z944⟩,⟨Z1201,(R Z2591 u122 122),Z3820,Z1201⟩,⟨(R u63 (R u32 Z1560 32) 63),(R (R Z2881 u52 52) u64 64),(R Z3985 u91 91),(R u63 (R u32 Z1560 32) 63)⟩⟩,⟨⟨(R u79 Z647 79),(R u101 Z1997 101),Z3325,Z4116⟩,⟨Z1031,Z2365,Z3660,Z1031⟩,⟨Z1294,Z2680,Z3866,Z1294⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4007,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1791 u51 51),(R u57 Z3111 57),(R Z4031 u60 60)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u121 Z2096 121),Z3501,Z4139⟩,⟨(R u21 Z1085 21),Z2435,Z3733,(R u21 Z1085 21)⟩,⟨(R u85 Z1484 85),Z2766,(R Z3902 u91 91),(R u85 Z1484 85)⟩⟩,⟨⟨Z287,(R u101 Z1898 101),Z3200,(R Z4052 u91 91)⟩,⟨Z920,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3564,Z4158⟩,⟨(R u85 Z1157 85),Z2547,Z3773,(R u85 Z1157 85)⟩,⟨Z1532,(R u63 Z2814 63),(R Z3951 u107 107),Z1532⟩⟩,⟨⟨(R Z404 u80 80),Z1958,Z3302,Z4088⟩,⟨(R (R Z983 u67 67) u91 91),Z2341,Z3616,(R (R Z983 u67 67) u91 91)⟩,⟨Z1218,Z2636,Z3826,Z1218⟩,⟨(R u32 Z1608 32),Z2887,Z3992,(R u32 Z1608 32)⟩⟩,⟨⟨Z683,(R u36 Z2017 36),Z3333,(R Z4121 u60 60)⟩,⟨(R Z1040 u92 92),Z2369,Z3666,(R Z1040 u92 92)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2688,Z3875,(R (R Z1312 u28 28) u58 58)⟩,⟨Z1712,(R u121 Z2938 121),(R Z4011 u60 60),Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z3137 121),Z4037⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3509,Z4144⟩,⟨(R u85 Z1108 85),(R (R Z2460 u44 44) u64 64),Z3749,(R u85 Z1108 85)⟩,⟨Z1500,Z2776,Z3909,Z1500⟩⟩,⟨⟨(R Z297 u69 69),(R u37 Z1908 37),(R Z3207 u122 122),(R Z4057 u91 91)⟩,⟨Z925,(R u76 Z2268 76),Z3570,Z925⟩,⟨Z1180,(R (R Z2563 u52 52) u58 58),Z3778,Z1180⟩,⟨Z1544,Z2838,Z3955,Z1544⟩⟩,⟨⟨Z477,(R u37 Z1970 37),(R (R Z3313 u96 96) u127 127),Z4095⟩,⟨Z992,Z2347,Z3620,Z992⟩,⟨(R Z1232 u96 96),Z2643,Z3830,(R Z1232 u96 96)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2906,(R Z3998 u107 107),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩⟩,⟨⟨Z691,Z2025,Z3341,(R (R Z4126 u51 51) u107 107)⟩,⟨(R u21 Z1053 21),Z2375,Z3707,(R u21 Z1053 21)⟩,⟨(R (R (R Z1337 u74 74) u92 92) u122 122),(R Z2699 u100 100),Z3879,(R (R (R Z1337 u74 74) u92 92) u122 122)⟩,⟨(R u36 Z1727 36),(R u121 Z2942 121),Z4017,(R u36 Z1727 36)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
