import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2475784 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 128657491050586) (lf 286739) (lf 286739)) (lf 7315267629) (lf 52232641470487) (lf 3326221)) (node (lf 270353) (lf 3825623063) (lf 122610245099727) (lf 3342661)) (node (lf 120407060603027) (lf 105015844126878) (lf 8389501035) (lf 3424627)) (node (lf 1351717) (lf 7315497035) (lf 141303956185305) (lf 14362402902))) (node (node (lf 1613957) (lf 3288719399) (lf 14564384981) (lf 3227927)) (node (lf 82814444134824463330082835) (lf 2039993) (lf 15772475619) (lf 3473749)) (node (lf 14832345243) (lf 11880072519325024026691) (lf 138554371571884) (lf 3416479)) (node (lf 56628003266595) (lf 5436465227) (lf 141304224522429) (lf 12483436602))) (node (node (lf 368645) (lf 8781505959783715651750) (lf 122610245001371) (lf 3424553)) (node (lf 1237015) (lf 846779546229620890) (lf 128108608643271) (lf 3440993)) (node (lf 6375858207) (lf 15503909063) (lf 140203773485287) (lf 1187973)) (node (lf 10920724715757726105608) (lf 16040714439) (lf 140203773386943) (lf 17046839422))) (node (node (lf 647185) (lf 1466531) (lf 1826911) (lf 3522871)) (node (lf 972878685320429716) (lf 16980091053) (lf 13355938164705535279146) (lf 3359083)) (node (lf 88521290514576) (lf 1663051) (lf 202317522370640) (lf 16644087928)) (node (lf 10994736874783114616866) (lf 102157552558725185994768402) (lf 3326211) (lf 138550948364346)))) (node (node (node (node (lf 1204359) (lf 128658296356966) (lf 1204359) (lf 1204359)) (lf 90673421238059478307651620) (lf 1540282755446358038) (lf 3293455)) (node (lf 1319057) (lf 1396149973103820838) (lf 140202699612319) (lf 3293511)) (node (lf 120409073901723) (lf 139650795946142) (lf 7315742765) (lf 3252619)) (node (lf 10773096719422698307588) (lf 14027432139) (lf 140754200363224) (lf 15436144742))) (node (node (lf 319495) (lf 4228243499) (lf 16711885013) (lf 3277083)) (node (lf 12013723795) (lf 11584834534455804051498) (lf 7315431461) (lf 3424599)) (node (lf 12684861589) (lf 5704818755) (lf 7449960527) (lf 3539325)) (node (lf 96218610196643) (lf 5302214727) (lf 140754468700348) (lf 14362484822))) (node (node (lf 1286289) (lf 401453) (lf 120960977551514) (lf 3195179)) (node (lf 5838725143) (lf 4094124061) (lf 1044962122311188646) (lf 3539297)) (node (lf 12819112095) (lf 15638143175) (lf 140203773485231) (lf 12483338298)) (node (lf 128105521160359) (lf 663631) (lf 140203706269886) (lf 119858042454056))) (node (node (lf 1302673) (lf 12685090995) (lf 6376087583) (lf 3522875)) (node (lf 1269787) (lf 516155) (lf 130307900137643) (lf 3539307)) (node (lf 3422855203) (lf 12175256455500821782594) (lf 202317387923504) (lf 17046741118)) (node (lf 129204227498147) (lf 186922681647124) (lf 3482023) (lf 126458065109076)))) (node (node (node (node (lf 1089541) (lf 136355146301546) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 122609976533143) (lf 3522835)) (node (lf 1543675923) (lf 1396149972701069334) (lf 1144036915530023070) (lf 3244363)) (node (lf 1286173) (lf 1441185969646010400) (lf 8389500973) (lf 3449251)) (node (lf 774711505958748292) (lf 14027432133) (lf 2072701) (lf 16644104312))) (node (node (lf 1368199) (lf 11879702695) (lf 1794139) (lf 3178789)) (node (lf 46731190509587) (lf 105016045559963) (lf 195720318058532) (lf 3391835)) (node (lf 2214846491) (lf 116561924366468) (lf 7449927727) (lf 3441023)) (node (lf 783718705347707014) (lf 7449862223) (lf 210015244632158) (lf 15436226662))) (node (node (lf 1417349) (lf 97318323159184) (lf 121510733455517) (lf 3326251)) (node (lf 14429708439) (lf 8389107757) (lf 136904835915945) (lf 3457381)) (node (lf 14966579355) (lf 15638143173) (lf 1144045712696983726) (lf 14362386518)) (node (lf 8560118005452542083208) (lf 6107603027) (lf 17249042680) (lf 138549740404776))) (node (node (lf 1433735) (lf 12685090965) (lf 8523604047) (lf 3408193)) (node (lf 32437539397651) (lf 1040447) (lf 129207851638955) (lf 3408241)) (node (lf 11476967587) (lf 129206509478091) (lf 1851570) (lf 1187975)) (node (lf 129205167055019) (lf 121510599237781) (lf 3178761) (lf 139652204838996)))) (node (node (node (node (lf 565253) (lf 139654620758136) (lf 565253) (lf 565253)) (lf 15906349229) (lf 999917878962077846) (lf 3277077)) (node (lf 3422740499) (lf 8120639529) (lf 23623090208) (lf 3342675)) (node (lf 4093878293) (lf 4765294659) (lf 139104127639725) (lf 3187075)) (node (lf 3154452519) (lf 15906480325) (lf 208915598770236) (lf 17046757502))) (node (node (lf 1384585) (lf 16040452267) (lf 1558295504352788506) (lf 3326245)) (node (lf 14295408787) (lf 105015911211163) (lf 196819964190790) (lf 3539291)) (node (lf 2080595991) (lf 12027664488512300269574) (lf 61030076833839) (lf 1105925)) (node (lf 1035923583015338118) (lf 13893198023) (lf 1720444884026638398) (lf 16644186232))) (node (node (lf 1679533) (lf 417811) (lf 139103053717661) (lf 3408183)) (node (lf 12416360585) (lf 12685107357) (lf 1925227) (lf 3408231)) (node (lf 1318945) (lf 1044949476048404616) (lf 7449976913) (lf 15436128358)) (node (lf 58827831877675) (lf 5839151171) (lf 3219847) (lf 119859250413626))) (node (node (lf 1695919) (lf 101167016476820) (lf 52232909938719) (lf 3547567)) (node (lf 50031738707987) (lf 8523341871) (lf 1062978719843958954) (lf 3506545)) (node (lf 15235080355) (lf 128656686547147) (lf 25233924152) (lf 12483354682)) (node (lf 1417261) (lf 118761551593620) (lf 3195149) (lf 136353804124246))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136354072559706) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 47834326425623) (lf 3162383)) (node (lf 401425) (lf 3825524759) (lf 140202699612375) (lf 3162439)) (node (lf 120409073885339) (lf 139650796044462) (lf 7315742765) (lf 3473779)) (node (lf 2751766563) (lf 5436448837) (lf 141303956185273) (lf 14630469639))) (node (node (lf 1105927) (lf 4228259887) (lf 16711885015) (lf 3162395)) (node (lf 10134659219) (lf 16711622825) (lf 15504007331) (lf 3490133)) (node (lf 10805813397) (lf 1613893) (lf 1957999) (lf 3441021)) (node (lf 6912532515) (lf 5436465223) (lf 139104127525053) (lf 14227767313))) (node (node (lf 368669) (lf 1450033) (lf 122060556427466) (lf 3457321)) (node (lf 2080563219) (lf 855786745484361882) (lf 131407277777095) (lf 3473761)) (node (lf 86441664369572614550798358) (lf 1035945575865442438) (lf 131407411994831) (lf 11274616837)) (node (lf 10920724719606218145800) (lf 16040845519) (lf 140754603065566) (lf 102265856147496))) (node (node (lf 385055) (lf 1466515) (lf 6376087639) (lf 3359035)) (node (lf 972878684649324680) (lf 16980091037) (lf 1630362445917274154) (lf 3391851)) (node (lf 1335331) (lf 58829979623499) (lf 202317522370608) (lf 16912449541)) (node (lf 102816082665643) (lf 1744981) (lf 3350935) (lf 139650460008506)))) (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 11611234469) (lf 1540278906820018198) (lf 3326223)) (node (lf 1450129) (lf 1396149973103820822) (lf 140202699579599) (lf 3342663)) (node (lf 120409073868947) (lf 4228358193) (lf 1024109) (lf 3375481)) (node (lf 11342749859) (lf 13758980293) (lf 140754200363192) (lf 15704342535))) (node (node (lf 581639) (lf 4228243495) (lf 1777877) (lf 3391773)) (node (lf 12013756563) (lf 11584834534455804051482) (lf 23891640388) (lf 3473751)) (node (lf 14832345237) (lf 5704884293) (lf 7449960495) (lf 3359103)) (node (lf 127004935774371) (lf 6375989323) (lf 139104060407996) (lf 14630469649))) (node (node (lf 1417361) (lf 401449) (lf 122060489179290) (lf 3244331)) (node (lf 10256777031044682629126) (lf 8389107771) (lf 1071984270166769830) (lf 3375461)) (node (lf 14966595743) (lf 14564253833) (lf 140203773452495) (lf 14227767301)) (node (lf 128105521225897) (lf 663629) (lf 141304359002361) (lf 126455112319016))) (node (node (lf 1433745) (lf 12416606373) (lf 6376054863) (lf 3277117)) (node (lf 17044376608787) (lf 8523341883) (lf 131407411962059) (lf 3285391)) (node (lf 2886000675) (lf 12175328513094859710530) (lf 679987) (lf 139271)) (node (lf 129205167038635) (lf 1531270608053633044) (lf 3514795) (lf 128657088397396)))) (node (node (node (node (lf 73733) (lf 138554169589866) (lf 73733) (lf 73733)) (lf 12685025453) (lf 122060287959238) (lf 3178773)) (node (lf 1812111379) (lf 1515577) (lf 1144036915261587614) (lf 3293515)) (node (lf 1946378261) (lf 1441185969645944864) (lf 8389501005) (lf 3473785)) (node (lf 1368103) (lf 14832771277) (lf 25502392428) (lf 16912449543))) (node (node (lf 1630343) (lf 12819243183) (lf 52232909840411) (lf 3195173)) (node (lf 1243008891726479364) (lf 103916399648939) (lf 195720318058532) (lf 3440987)) (node (lf 2214846487) (lf 1630279) (lf 8523735119) (lf 3473791)) (node (lf 8486285992611741450374) (lf 14027448523) (lf 210015244632126) (lf 15704342545))) (node (node (lf 1679493) (lf 1466419) (lf 139103053766861) (lf 3391789)) (node (lf 118208171532435) (lf 8389107741) (lf 15638257833) (lf 3506533)) (node (lf 12819095703) (lf 15637979273) (lf 1076488969238724782) (lf 14630469637)) (node (lf 8560118009301034123400) (lf 5704933443) (lf 3162371) (lf 139649252048936))) (node (node (lf 1695879) (lf 12416491669) (lf 8523603999) (lf 3440961)) (node (lf 50031738724379) (lf 8523341871) (lf 1071986469458690250) (lf 3441009)) (node (lf 15235063971) (lf 129207314784459) (lf 2039929) (lf 11274616839)) (node (lf 129205167022243) (lf 121510330671253) (lf 3211529) (lf 119861129461846)))) (node (node (node (node (lf 1122437) (lf 139654889193596) (lf 1122437) (lf 1122437)) (lf 8707709976289488486564) (lf 122060220711062) (lf 3326229)) (node (lf 5570224147) (lf 8120639529) (lf 193520355377184) (lf 3375445)) (node (lf 10478020867438799962132) (lf 5033730115) (lf 138554371817676) (lf 3219847)) (node (lf 56628003282983) (lf 15906611405) (lf 208915598770236) (lf 11274616849))) (node (node (lf 237585) (lf 12819226791) (lf 122610379350219) (lf 3211559)) (node (lf 1286293) (lf 855787295844221098) (lf 196819964190758) (lf 3318163)) (node (lf 6375596059) (lf 12027736546106338197510) (lf 69826438291535) (lf 1089543)) (node (lf 1384489) (lf 14966972619) (lf 1720444884026638398) (lf 16912449553))) (node (node (lf 918828892453732484) (lf 3959840803) (lf 995415378645057692) (lf 3424567)) (node (lf 14564139157) (lf 16980091067) (lf 1630363545496281162) (lf 3424615)) (node (lf 2214846493) (lf 1044953874094915720) (lf 7449976881) (lf 15704342533)) (node (lf 58827831894059) (lf 5839151123) (lf 3227907) (lf 126456320278586))) (node (node (lf 927837191354318982) (lf 103366039732372) (lf 69825364451407) (lf 3490115)) (node (lf 10404224882845128286226) (lf 8523341855) (lf 1071985919098699946) (lf 3539313)) (node (lf 12013887651) (lf 1679437) (lf 25233924152) (lf 14227767303)) (node (lf 3288703019) (lf 120960574849172) (lf 3244301) (lf 138552827412566))))) (node (node (node (node (node (lf 1204357) (lf 138553095848026) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 52232641372183) (lf 3211535)) (node (lf 663569) (lf 4228276263) (lf 122610245099679) (lf 3211591)) (node (lf 102815008776339) (lf 139650796044446) (lf 8389501035) (lf 3506547)) (node (lf 3020202019) (lf 7315497029) (lf 141303956054201) (lf 14630838362))) (node (node (lf 73735) (lf 7449485359) (lf 1777879) (lf 3195163)) (node (lf 10403094675) (lf 1531963) (lf 15772442787) (lf 3359063)) (node (lf 12684894365) (lf 46734412128323) (lf 7449960551) (lf 3473789)) (node (lf 6912598055) (lf 6376005711) (lf 140754468831452) (lf 14228267092))) (node (node (lf 630829) (lf 401455) (lf 122060556427418) (lf 3522857)) (node (lf 47830836371475) (lf 1548349) (lf 1071984270166999238) (lf 3490145)) (node (lf 10805829787) (lf 15637995717) (lf 131407411994799) (lf 11275378728)) (node (lf 10920724719606218129416) (lf 8781650092566125297862) (lf 140754603065534) (lf 116559507521576))) (node (node (lf 647215) (lf 12550824099) (lf 6376087631) (lf 3391803)) (node (lf 972878685320429704) (lf 1135011022429847708) (lf 131407546245323) (lf 3441003)) (node (lf 2617548835) (lf 58829979639883) (lf 1657385143260282928) (lf 16912523388)) (node (lf 129204361732267) (lf 46734814781461) (lf 3416479) (lf 117661971955796)))) (node (node (node (node (lf 1335443) (lf 138553901154406) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 1540282755446259734) (lf 3358995)) (node (lf 1712273) (lf 1396146674166186006) (lf 140202699579551) (lf 3162443)) (node (lf 837756402579759250) (lf 4094107697) (lf 893005) (lf 3408249)) (node (lf 11611185315) (lf 14832738507) (lf 140754200232120) (lf 15704580202))) (node (node (lf 1122439) (lf 7449468967) (lf 16711885013) (lf 3490077)) (node (lf 801725406134829203) (lf 11584834533905444192282) (lf 23891640356) (lf 3490135)) (node (lf 14832607389) (lf 11953868503918561476612) (lf 8523735143) (lf 3383707)) (node (lf 127005338443943) (lf 6375989319) (lf 2089087) (lf 14630920282))) (node (node (lf 1679505) (lf 97318457409680) (lf 121510733455565) (lf 3260715)) (node (lf 10671546515) (lf 68723570860077) (lf 1071983720075411622) (lf 3391845)) (node (lf 10671579287) (lf 15637995657) (lf 140203773452463) (lf 14228168788)) (node (lf 6789194545579406164104) (lf 114912791199888) (lf 17249059068) (lf 128654135607336))) (node (node (lf 1695889) (lf 12416606357) (lf 8523604055) (lf 3350935)) (node (lf 32437673631771) (lf 516143) (lf 131407411962027) (lf 3342703)) (node (lf 3422871587) (lf 12175328519692063703115) (lf 24830951474) (lf 1187847)) (node (lf 102816082649251) (lf 1531270608053633044) (lf 3547567) (lf 136353669906516)))) (node (node (node (node (lf 172037) (lf 139653681234026) (lf 172037) (lf 172037)) (lf 12684992677) (lf 122060287959190) (lf 3195157)) (node (lf 3422724115) (lf 466985) (lf 6376005665) (lf 3342667)) (node (lf 2214830101) (lf 1441185969377509408) (lf 8389500973) (lf 3506553)) (node (lf 2751782947) (lf 15906513101) (lf 208915598770236) (lf 16912539772))) (node (node (lf 1122313) (lf 11745452199) (lf 1558297154224275530) (lf 3227941)) (node (lf 1220755) (lf 103916399648923) (lf 1892455) (lf 3473755)) (node (lf 4228128799) (lf 56630687883331) (lf 8523735087) (lf 3506559)) (node (lf 1035920284480454790) (lf 14027448519) (lf 210015244501054) (lf 15704662122))) (node (node (lf 1417373) (lf 483379) (lf 139103053766813) (lf 3457325)) (node (lf 963857191810515078) (lf 11658900734477227884572) (lf 16712016041) (lf 3539301)) (node (lf 14966579351) (lf 1044953874766020804) (lf 1144045712696787118) (lf 14630821978)) (node (lf 8560118009301034107016) (lf 5704933395) (lf 3187075) (lf 116560715481146))) (node (node (lf 1433759) (lf 103366442500260) (lf 52232909938767) (lf 3473729)) (node (lf 50029859659795) (lf 8523341855) (lf 1071986469458690218) (lf 3457393)) (node (lf 11476983971) (lf 129207314800843) (lf 3080313) (lf 11275395112)) (node (lf 837765199746654370) (lf 120960776315076) (lf 3227913) (lf 126458199326806)))) (node (node (node (lf 1220741) (lf 1433647) (lf 14564384981) (lf 3162391)) (node (lf 3422773267) (lf 1515689) (lf 193520355377184) (lf 3391829)) (node (lf 10537361557) (lf 5570601027) (lf 138554371817644) (lf 3375485)) (node (lf 6912548903) (lf 8707854109071898132676) (lf 141304224653533) (lf 11275477032))) (node (node (lf 368657) (lf 16040452263) (lf 122610379350171) (lf 3375401)) (node (lf 1745045) (lf 855787295844221082) (lf 196819494158374) (lf 3375457)) (node (lf 4228112407) (lf 14430101703) (lf 69826438291503) (lf 1187845)) (node (lf 26940786663461) (lf 16040714443) (lf 141304358887647) (lf 16912621692))) (node (node (lf 253969) (lf 3959840787) (lf 1135028616763637916) (lf 3473719)) (node (lf 828750302433935496) (lf 139100906021037) (lf 1630363545496281130) (lf 3457383)) (node (lf 270367) (lf 1044953874766020744) (lf 7449747505) (lf 15704563818)) (node (lf 58827831861283) (lf 6107586627) (lf 3260675) (lf 128655343566906))) (node (node (lf 1187857) (lf 103366442385556) (lf 69825364451359) (lf 3178821)) (node (lf 10404368998033204142098) (lf 140200551866543) (lf 1941613) (lf 3359091)) (node (lf 15235113123) (lf 5436448843) (lf 25233924152) (lf 14228185172)) (node (lf 3020251173) (lf 990910679573102740) (lf 3260685) (lf 139652339056726))))) (node (node (node (node (node (lf 1335429) (lf 139652607492186) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 1540282755446358086) (lf 3244303)) (node (lf 1187977) (lf 3422871575) (lf 140202699612367) (lf 3227975)) (node (lf 120407194820755) (lf 1144019321196232862) (lf 7315742797) (lf 3539315)) (node (lf 3020234789) (lf 12249124497688531386436) (lf 136904835801273) (lf 15435874311))) (node (node (lf 188423) (lf 3154468903) (lf 16711885015) (lf 3244315)) (node (lf 10403111059) (lf 94902964506261946789871642) (lf 128658297348258) (lf 3408215)) (node (lf 14832378013) (lf 5167947843) (lf 8523735147) (lf 3506557)) (node (lf 88859811084653856798556166) (lf 7449747535) (lf 140754468831420) (lf 14362001425))) (node (node (lf 9887797121271134814212) (lf 3288703017) (lf 999920078253801626) (lf 3162411)) (node (lf 5838659603) (lf 4094124077) (lf 1071984270166999206) (lf 3514795)) (node (lf 10805829783) (lf 15638077639) (lf 140203773485263) (lf 12482723845)) (node (lf 128104447402149) (lf 1712209) (lf 140754602934462) (lf 117659019165736))) (node (node (lf 9961593105864873607174) (lf 12550824083) (lf 8523604059) (lf 3440955)) (node (lf 972878685320413320) (lf 1564735) (lf 130307900334283) (lf 3457387)) (node (lf 2885984291) (lf 58829979607107) (lf 202317522141232) (lf 17046683653)) (node (lf 102815948431523) (lf 186922681647172) (lf 3449251) (lf 119860995244116)))) (node (node (node (node (lf 89070240841860) (lf 139653412798566) (lf 89070240841860) (lf 89070240841860)) (lf 15906218155) (lf 12617996332616565440534) (lf 3424531)) (node (lf 1204243) (lf 1396149973103722518) (lf 1004422578034032798) (lf 3195211)) (node (lf 981871590655615122) (lf 1441185969646010416) (lf 892973) (lf 3424633)) (node (lf 11611218085) (lf 15906480331) (lf 136904768684216) (lf 16643981319))) (node (node (lf 1237127) (lf 7449600047) (lf 2040025) (lf 3490079)) (node (lf 1220629) (lf 105016045559979) (lf 23891312676) (lf 3359067)) (node (lf 1302559) (lf 14295867589) (lf 7449927759) (lf 3408255)) (node (lf 127005338427555) (lf 7449731143) (lf 69826438225983) (lf 15435874321))) (node (node (lf 1286277) (lf 97318457376912) (lf 139103053766869) (lf 3309867)) (node (lf 14429642899) (lf 68723570860061) (lf 16712016103) (lf 3424613)) (node (lf 12819095707) (lf 15638077637) (lf 1144045712696983758) (lf 14362001413)) (node (lf 8560081976655523119240) (lf 5839167571) (lf 17249059064) (lf 136350717116456))) (node (node (lf 1302663) (lf 12685041813) (lf 6376054815) (lf 3375425)) (node (lf 50029859676187) (lf 516127) (lf 131407411765419) (lf 3375473)) (node (lf 11208532131) (lf 120410416455883) (lf 1859763) (lf 1105937)) (node (lf 129204361715875) (lf 186922681532436) (lf 3383707) (lf 138552693194836)))) (node (node (node (node (lf 303109) (lf 138555109113976) (lf 303109) (lf 303109)) (lf 15906218149) (lf 118761685827734) (lf 3227925)) (node (lf 1812127763) (lf 991289) (lf 23623090256) (lf 3391821)) (node (lf 4093911069) (lf 1441184869865881632) (lf 139104127639757) (lf 3539321)) (node (lf 56627600613411) (lf 14832738501) (lf 25502392380) (lf 17046683655))) (node (node (lf 1188959098322862084) (lf 12819226795) (lf 1558297154224275482) (lf 3309861)) (node (lf 14295408787) (lf 105015911276699) (lf 61029808136231) (lf 3490139)) (node (lf 6375612447) (lf 56630687948871) (lf 69826438324327) (lf 3539327)) (node (lf 1035923583082487942) (lf 14966989007) (lf 1720444884026638398) (lf 16643981329))) (node (node (lf 1679517) (lf 417827) (lf 139103053717709) (lf 3359031)) (node (lf 12416376981) (lf 12685107373) (lf 136355080093864) (lf 3359079)) (node (lf 14966841503) (lf 972891882010476680) (lf 1144045712428351662) (lf 15435874309)) (node (lf 1400875) (lf 6107619411) (lf 3195139) (lf 117660227125306))) (node (node (lf 1695903) (lf 103366442500244) (lf 69825364451415) (lf 3522881)) (node (lf 50031738740763) (lf 8523341883) (lf 1071986469458493610) (lf 3482023)) (node (lf 12013854883) (lf 119860593524939) (lf 25233924152) (lf 12482723847)) (node (lf 1053937981860438178) (lf 120960776315028) (lf 3178765) (lf 128657222615126)))) (node (node (node (lf 1351813) (lf 3288719403) (lf 136903762043093) (lf 3211543)) (node (lf 5570256915) (lf 16711622825) (lf 23622975520) (lf 3424597)) (node (lf 12684861595) (lf 5033746499) (lf 130307833036972) (lf 3391869)) (node (lf 3154436131) (lf 1695823) (lf 141304224653501) (lf 12482723857))) (node (node (lf 630801) (lf 16040583343) (lf 121510733373595) (lf 3408169)) (node (lf 14295474325) (lf 855787295844155546) (lf 1612349146650951718) (lf 3408225)) (node (lf 6375596055) (lf 15503843527) (lf 110621361574202983892762670) (lf 1089553)) (node (lf 10920724719606218145828) (lf 14966972615) (lf 141304358756543) (lf 17046683665))) (node (node (lf 385041) (lf 1532083) (lf 1135028616360984732) (lf 3506487)) (node (lf 972865490509791368) (lf 139100906021021) (lf 13355938164705535279146) (lf 3539303)) (node (lf 270365) (lf 1044953874766004360) (lf 7315529777) (lf 16643981317)) (node (lf 10994520702001000833058) (lf 6107586579) (lf 3293443) (lf 136351925076026))) (node (node (lf 139273) (lf 3825623079) (lf 69825364418639) (lf 3195205)) (node (lf 120407194837147) (lf 140200551866527) (lf 893035) (lf 3391859)) (node (lf 8338730055520019054755) (lf 5167996997) (lf 25233924152) (lf 14362001415)) (node (lf 3288703013) (lf 1761367) (lf 3293453) (lf 126458467762266))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15f240ec29304e9 0x2f41fc457d852e 0x1bf4396870a903f 0x1c8a410c56d0aee) (w 0x20962c988238bce 0x1812413c60500cd 0xc03385d70e36 0x20ae0d181a51053)) (q (w 0x16ca416c3410825 0x121c221482f85ee 0x16a419c3751063 0x15d241ac5190a2e) (w 0x1a9441bc5ef0e16 0x20ee0c084ac9073 0x1cb432b483d89fa 0x15ec144870b107f))) (q (q (w 0x174c38c85f69083 0x3a421c003008e 0x174c0014845894a 0x211e29284ba8ba7) (w 0x176602385d90bf1 0xe3c02d48498c0a 0x212e27a84fb0432 0x21361328267001d)) (q (w 0x16a427c2df1069 0x17bc34d485188a6 0x2156250857090a7 0x10241f488530d49) (w 0x215e0ce828890a7 0x111242cc5e90da1 0x12342e4485b8216 0x2bc1f4485d85fe)))) (q (q (q (w 0x218637b86dc90bf 0x31c41548638cba 0x1c8438648658192 0x78c15f48678d9a) (w 0x21ae15a844490d3 0x18f2436c38f0b49 0x21be0df86d70e5a 0x3a438c38f0891)) (q (w 0x8fc03d48738946 0x1b8639686e090eb 0x141426d48778e3a 0x21ee27f84dc90f3) (w 0x1ea43ec1f309f5 0x21d243fc54d0782 0x87c0ef48758782 0x21b61c6886c9103))) (q (q (w 0x1b5a441c0b907ed 0x1bac32648858e5a 0x108c20b464d8c52 0x107420b48878682) (w 0x222e1e883ea9113 0xf5c23a8337080d 0x223e3848686911b 0xd0426448918c0e)) (q (w 0x225638887309127 0xec425c48978d52 0x222244cc337080e 0x1c2c2bf489b8682) (w 0x94c2b6489d8bde 0x198e2f78662913f 0x106a450c6f70e25 0x1c4437948a38906))))) (q (q (q (q (w 0x221438548a58e1e 0x1caa454c4b9114f 0x22b638588ab8e5a 0x22be296857f0b66) (w 0x1a72458c29f0b1d 0x1bdc35048b38e42 0x17ac35148b58da2 0x1a8e38685788bd7)) (q (w 0x131a45bc69d0bca 0x227432b48b98a46 0x228645086429177 0x222a45ec4670b69) (w 0x1c7a445c019002a 0x165c38688bf8e42 0x7043a148c18afe 0x12041ba844a8383))) (q (q (w 0x190e2f486429187 0xfaa462c2cb0b2d 0x231e00c8015079e 0x1cac2f786ef0ac5) (w 0x232e16d82bc9193 0x1892466c50b0959 0x97c15e46258e36 0x16d41d885b2919f)) (q (w 0x234e26a88b091a3 0x19ca46ac19d0ead 0x188a46bc70f0e22 0x179c38746238e32) (w 0x195c396866e91b3 0x237644a85b291b7 0x70246fc7210d99 0x70600b801309aa)))) (q (q (q (w 0x12e2470c3a70b61 0x179c36048e38666 0x239e11d807a91cb 0x16cc41bc8370e55) (w 0x23ae1a084c491d3 0x122c476c54b0b85 0x23c646f863e91df 0x12ea479c46d0b69)) (q (w 0x14b425c48f58a5a 0x23e6411869e91ef 0x12ba47dc4d50b15 0x1b2a47ec019002e) (w 0x1c4432048ff9156 0x240629d85b08c83 0x23f2322c5ed0c89 0x1a741f748f191e2))) (q (q (w 0x142c2c949038bca 0x1a7439086be920b 0x2426149858c920f 0x10da485c10b0895) (w 0x1272486c3d708c6 0x182a487c3150aba 0xfba2f1c0670bc6 0x2382305c019002a)) (q (w 0x42c05648e1874a 0x244e28585949223 0x9e20e0c8f10381 0x10bc2c748f1842a) (w 0x23540e049158542 0x16044698743099e 0x10bc2c641c1922a 0x70615081c111ab)))))) (q (q (q (q (q (w 0x1aa248bc72d0d49 0x225c20349198e22 0x246e17885b4912f 0x246a0e0c1c10ebd) (w 0x234c3a1491d88da 0x1d7c48a8581052a 0x22ac38e491f8382 0x2422491c5931243)) (q (w 0x1d7c0e0891f085e 0x242625084c48383 0x163248fc2a10b15 0xbc42d949258542) (w 0x24a6459870c924f 0x240e2bc89030e19 0x1332495c2f711e5 0x20dc2da492d8326))) (q (q (w 0x17943868574925f 0x24ce1f5869d1263 0x105a49ac8670ae9 0xcfc26249378682) (w 0x214622a88509273 0x106c05384550219 0xcc249dc44b0886 0xe2c198493d872e)) (q (w 0x1a3638c868c927f 0x210a2dbc2eb0b6d 0x3cc07c836706c6 0x7640ee8437086a) (w 0x250e498871e9283 0x1b3a4a2c5010b26 0x25262558947904a 0x252e38a85eb07d1)))) (q (q (q (w 0x1c7c4a6c5050b25 0x17542e9494f8bca 0x175622187ac8ba7 0x17524a8c8250e1d) (w 0x11a2eac46108ce 0x13fc25649538bee 0x574177831492ab 0x256629b892692af)) (q (w 0x123a4adc29d0399 0x7fc18b495d889e 0x16543de495f8406 0x80c0ff830e92c3) (w 0x2126424806692c7 0x175a4b2c4d3039d 0x13fc25545d78e36 0x25a6162827492cf))) (q (q (w 0x1e844b5c2550ad9 0x14142ca496d85b6 0xfac057827892df 0x141c19584aa87d7) (w 0x25c6131800e8a0f 0x67425e497384c2 0x25de149857e92eb 0x9ea4bcc4250f51)) (q (w 0x25824b6c0db12da 0x9e413d896d058a 0xf9c1f484a9015e 0x1e941e7889f0302) (w 0x25e438f86ff0d3a 0x25b61ec85d292c3 0xc5a4b0c42b12c1 0x14dc25d497b8496))))) (q (q (q (q (w 0x24c6498896092fb 0xa2a411c8230d9d 0x208c4b7496184aa 0x23e647c859892ff) (w 0x24c44c0c42f0f71 0xf3c47c83e89307 0x149c23685b091f3 0x261e29b84b8930b)) (q (w 0x14944c4c19d0975 0x17bc36584ac9317 0x17b433b498d8e56 0x19de25385708bdb) (w 0xbac45e498f801a 0x264e1bc844a9323 0x12b24cac4ff0f69 0x12b24cac9951306))) (q (q (w 0x15e438685e50d9a 0x149c4c685b0932f 0x20861e788209333 0x17da4cdc9350959) (w 0x267602383690d1a 0xfa24a3c9470959 0xa7c2c5499f879e 0x179434e899e9343)) (q (w 0x2bc3d285750e1a 0x10bc4bc87b9017a 0x268e29185c292f3 0x16c24ccc4ff1331) (w 0x1a844cf49a58a4e 0x13fc25686d10bd2 0x10a43d289830f6a 0x1b460b985708bd3)))) (q (q (q (w 0x135444f82790322 0x25e40258741079e 0x1b2c2f786fd0b0e 0x227e23184968b0f) (w 0x161e2c384290f49 0x25524d3c3cf07cd 0x161e4c187b50b0e 0x1ed44c1846d1331)) (q (w 0x92c2b149998f82 0x1a416d83009353 0x10ec1bb49ab80d6 0x26be2bd87b8935b) (w 0x267a4d8c0af04ed 0x245c38548b7916e 0x2bc1e788529367 0x39a429c0c10f52))) (q (q (w 0x1a942f7870b12ee 0xf3c04480870812 0x39a4bbc0c10f52 0x214c4bb87b90542) (w 0x1e942308089010e 0x25de12581c290a7 0x117a4dac2c50b2d 0x12449284930b96)) (q (w 0x26de0368069009a 0x22da472c8e50e1d 0x39406f8293015e 0x1ee44298089010e) (w 0x214e3d287a9136e 0x21ce3b8874110e5 0x22de3da893112a9 0x30405780ad108a))))))) (q (q (q (q (q (q (w 0x1a743668409133e 0x1c342f785e50d4a 0xf3c3b887410e16 0x26043d287a90aea) (w 0x1c8437f49318ae2 0x3425349558d4e 0x17bc37e856c9303 0x214c2308930936f)) (q (w 0x1a4036848f087a 0x1dc43a0897090a7 0x68c25d493184c2 0x1d044b9885292e3) (w 0x12422f48538ee2 0x1cac48d4973809a 0x128427949b98bde 0x26f64a5857a9377))) (q (q (w 0x1cc44dfc7110db5 0x196e388865a9383 0x270e26a89890f39 0x1c2c14982a1135d) (w 0x14b42d8872b0bde 0x270c211858e935f 0x1b6c4d785750f72 0x1cc42f785e70e16)) (q (w 0x26be29685b10e56 0xd04267842306b9 0x27163d8808d010e 0x23942ba49af935e) (w 0x271e4dc870a91cb 0x26bc3dc89c98aea 0xce44488066935f 0x272e27e84aa9123)))) (q (q (q (w 0x1343a0833106ad 0x26ba4e6c08d010e 0x16c24d7c7c108c2 0x179e36d85e70e62) (w 0x16c24d7c9af10a5 0x109c49249cf906e 0x26bc241845a93a3 0x214e026804910a6)) (q (w 0x9ea4d7c0bd01cd 0x190436049d38172 0x107c2e5892493ab 0x276614f879c93af) (w 0x37a43ec4a510f9 0x2240438411017a 0x277617487a093b7 0x15c4129884d0516))) (q (q (w 0x3c4b387b5094a 0xd5c06080cf0646 0x1dc43a089db1112 0x17bc32b808d010e) (w 0x1c342f286cd0e16 0x275c3dc82930aee 0x124026848308ba 0x275e429841d10a6)) (q (w 0x12e24edc559092d 0xfcc1ab49df8a4a 0x394073841113c3 0x10740468089010e) (w 0x12424ebc9d710a6 0x214c0368069089e 0x179438f890493c7 0x279e32281c493cb))))) (q (q (q (q (w 0x273a4f4c5cd0b19 0x1e824f5c7b10a5a 0x165c16282cb119e 0x246c39585ef0e3a) (w 0x1f0403580690612 0x17bc38e890493db 0x27b43de49ef8e56 0x27c639686ee93db)) (q (w 0x27d62b089f38e56 0x1a4248843d13d9 0x275c4f1846100da 0x278e442871c93af) (w 0x15dc4a8c50b12a1 0x1b4034895c93db 0x164a4aec9d710a6 0x16224ebc5e50e3e))) (q (q (w 0x24143de49f78852 0x11724aec95d13f3 0x25724fdc04d0092 0x278406f495d9286) (w 0x10a415089ae93c3 0x1ee44fec089010e 0x214e429895d13ff 0x2302276c4ed03ed)) (q (w 0x21142a948c1852e 0x1ac3b8874110e6 0x13bc1bc495d80da 0x2574085844b0586) (w 0x12422e85c90ae2 0x1684429806d009a 0x280628584aa89df 0x15c2277c25f09dd)))) (q (q (q (w 0x15c24aec10b12ba 0x2574087800d09da 0x172412f82bb057a 0x1ac034804b0092) (w 0x1372276c4ef10a6 0x97c15d44ef90ee 0x281612f85709407 0x1742503c10b1325)) (q (w 0x124026845f13fa 0x30419989e093fb 0x118c4f0c409080e 0x234044808707ae) (w 0x282e0c084ae9413 0x2f41fc827b0646 0x1054060828b04a6 0x1a943668a090f52))) (q (q (w 0x1c342f785e50cae 0xb9c42985770e16 0x1b1c36245e5852e 0x1b1627685c68bdf) (w 0x282637b86dd0971 0x116a506c4070d56 0x283e024804d0856 0x15d2454c8a90ae9)) (q (w 0x181c033495192a2 0xa2c43282889423 0x26562a089949427 0xf9a50ac2630ae1) (w 0x171a494c5751252 0x285e2e585a71356 0x1bd250cc84d03e9 0xccc2034a1b8dee)))))) (q (q (q (q (q (w 0x287e4a887bc943b 0x1c4436d88f71389 0x1eb423385b50e62 0x271617884130666) (w 0x39a510c4cf0b1d 0xd5c1ae83f30b06 0x28740468089010e 0x247439887110d52)) (q (w 0x1f042338a0f07ae 0x28764fd87ad0b96 0x288e47b89c10b69 0x1f0450e89c50f51) (w 0x27ec50788530b96 0x28762678588938b 0x28963ce84d506b9 0x1bdc37a85630496))) (q (q (w 0x288c2da83330e66 0x21c50e87b10a5a 0x169c27e82f1011a 0x2762511c7ad08ce) (w 0x1634149830f0496 0x246c395872d0cde 0x119c51182c505e2 0x2254380472b8f5a)) (q (w 0x14b444ac56d0b62 0x2714507872a93b3 0x286c33a472b93f6 0x270e36d89c29447) (w 0x270c38886f31351 0x1ec42c484d50f3a 0x270c27e8a169387 0x170c2c484cf0a46)))) (q (q (q (w 0x214c4e2872b0f82 0x1b5a395c9fb141e 0x2184355489d913a 0x10d418f833a8d57) (w 0x181c3848687080e 0x12642da813500ce 0x1ac436087310d4a 0x1c2c39087110e5a)) (q (w 0x14d4299870d0e1e 0x1db403e89cf0aea 0x20b43d483d708ce 0x181e23389eb096a) (w 0x17242e185a10bc9 0x1bdc36e84b90a46 0xccc14b85770e26 0x1ee430387c10826))) (q (q (w 0x283c3d689fb0e56 0x9842b845e590a6 0x179441687b08c0f 0x27822f2c853141e) (w 0x15d4385872d0d4a 0x17943d483d708c6 0x224043872b0f72 0x116c50787ad011a)) (q (w 0x3a024c049009a 0xb6c2b8827b02e6 0x9541f487a1015e 0x1d043b882530ad6) (w 0x171c27687a08bcb 0x179414582e705d2 0x105406080cf052e 0x195c38687210d3a))))) (q (q (q (q (w 0x1e942ba870b0e5a 0x13b64298049089e 0x21cc2f2c8f70f61 0x23dc1a087b08caf) (w 0x1bdc36e84130666 0x1f0442985750e26 0x170a276ca1f09da 0x9ac0e746878a82)) (q (w 0x64c0ce879d03a6 0xd240458087097a 0x1b742b887b10666 0x13b42ba87130dee) (w 0x1cae055810c84d7 0x3a135c34104d5 0x1d043b889c584c2 0x1b124f0c41b0152))) (q (q (w 0xbc43e046c590a6 0x15c442989e093d7 0x1b144ee426b84d6 0x1ed24eec9eb05ce) (w 0x14b429387b10942 0x24ea4f5c5b313c3 0x128427587b111c6 0x17243628523116e)) (q (w 0x214c03489eb0f82 0x1c3439086cd13ba 0x1cc438986f70dba 0x9ac2ba870f0e22) (w 0x1b162768049143e 0x13c42e185a10581 0x29c225830109d6 0x124429806b00d2)))) (q (q (q (w 0x1d043b888450ade 0x9cc488830091c7 0x6743ce81d3039e 0x106c19984bd0692) (w 0x22c043806911c6 0x21142b7804910a6 0x12840dc87b10e82 0xc24252877100d6)) (q (w 0x1bdc36e806b00d2 0x287c13585750e26 0x1b3445b86c509da 0x13b42ba870d0e42) (w 0x9ae05389928373 0x15c427a817b1431 0x9ce17888e882f7 0x1ea2276c6790cc1))) (q (q (w 0x22ec14741b98372 0x1b1620e882c8cc3 0x27fa416c4f10895 0x2712422c9730372) (w 0x282439940a98152 0x13044f589e10f62 0xa842c780a90ae2 0x10543a0877105e2)) (q (w 0x6e43dc84130666 0x2a63e088530f52 0x25742a984eb0895 0x104c2c484c30ade) (w 0x1a403685c30602 0x1243d488530b8e 0x6e43dc80a90b96 0x15c2261c06b108a)))))))) (q (q (q (q (q (q (q (w 0x171c18084c3109a 0x1d043b880a90b96 0x2114429806b00d2 0x1ee421181b90f72) (w 0x2662054c7a90372 0x1a416d83010b8e 0x13428f85a700d6 0x2a442981b98096)) (q (w 0x16c419988968987 0x15542368527098a 0x1b426185cb0f82 0x161c1e787b500d6) (w 0x2a4024844f0f4a 0x161e4cc80a88987 0x2652367c7110d9d 0x170c3de894d1046))) (q (q (w 0x130c3da88530b0e 0x251a261c4c313fa 0x1ef43da84ff1306 0x16842c289b08b0f) (w 0x15bc2c385e90372 0x6e605488530986 0x1aa4203833306b9 0x11b42d887310e22)) (q (w 0xf3c2e587c10a4e 0x21c22787a50b12 0x27f40548049011a 0x6e42c487b50372) (w 0x130e45a84aa8373 0x1bc20dcc4cf0371 0x17a62b0858793ae 0x1aa61f388250d3d)))) (q (q (q (w 0x15c234fc7110d3d 0x6e425088239262 0x14b42e187c08373 0x10a44b948258a46) (w 0x21c1998356908b 0x1c7c4fc484d811a 0x1ec425c86d90e42 0xc8c4a4471f8372)) (q (w 0x2114285871f109a 0x92c2b4471f8f7a 0x209245dc4fd108b 0x1ec4429871f13fa) (w 0x172c2e1471f8372 0x169c27e89c291c7 0x172c2e388251356 0xccc4e648258f62))) (q (q (w 0x1f04236852d141a 0x1e941e78853104a 0x2a4024871f089e 0x6e60dc87b1085e) (w 0x226425e88650815 0x102a38fc6dd0d4a 0x185405948258182 0x219425d48e98e36)) (q (w 0x1cf423684090a5a 0xcd419b876d00fa 0x15d438986f70dba 0xa7406e49118f72) (w 0x2bc04480870182 0x143c12485689263 0x1cf424a815f008e 0xb9c2e4494780fa))))) (q (q (q (q (w 0x25ce101831312bb 0x11c08c8297062d 0x15642ae84ad12e6 0x1c6c2fc8947093e) (w 0x148c29880670c0a 0x1b343b6807d0e7a 0x1bdc37a870d0e42 0x1c4436086730e26)) (q (w 0x20aa2aec5750e1e 0x1db403e873d0162 0x180c0d280668bf3 0x143c02385f70e32) (w 0x1cf40e68181095a 0x1db4045808700fa 0x12ec2fc829d0326 0x24c4204846f0aba))) (q (q (w 0xcd419b84b509ae 0x1c4c37b86dd0d9a 0x1a741f489110f82 0xd642ba870d0e42) (w 0xcac043808d0646 0x214c3dc83331252 0x12422787a5079e 0x1ee441c80a90372)) (q (w 0x1cb438f455d8372 0x1c4c38583290dee 0x1cf42ae85751252 0x6e43dc876d00fa) (w 0x12422787a5079e 0x16740bd455d8152 0x22dc25085410b86 0x1ac02587410ee2)))) (q (q (q (w 0x5ee0dc87b910a6 0x45419d88e90d09 0x125c24c80910746 0x1db439e84070812) (w 0x37c19988248bef 0x11b43e0817b06ae 0x1a941f480af0bee 0x1cb4366869d0d82)) (q (w 0xc8c19487210e22 0x24a4386870f0e16 0x23404480870aea 0x1e941e781b90f72) (w 0x1ec40548049089e 0x17442e140498aba 0x7401083fa8153 0x15b44aa840682f7))) (q (q (w 0x17de38c86028abb 0x16a22fcc79100f5 0xe4c2d2460385b6 0x7401083f88c0b) (w 0x1a9601888e68d3b 0x1b3639686fd12d5 0xa2236ec6ff0ad9 0x1bfe12a86fd85d2)) (q (w 0xb2c3ee470f852a 0x3941a684168e3f 0x20e61d18406904b 0x214e22c845700b5) (w 0x20ba36dc8dd0db5 0x1d418148b793ea 0x21b402d4303860a 0x11142218219023e)))))) (q (q (q (q (q (w 0x237622785a9060b 0x239e02b80550a3d 0x23a612a82f70555 0x1472341c7190d05) (w 0x17c228dc51b00b2 0x212a28ec0670bee 0x244616182bb023e 0x1654498c8bf0de1)) (q (w 0xf5c3f349478ac6 0x1b5e4f886d692ab 0xd5a4b5c50b128d 0x7324b9c323078e) (w 0x17224cac2430326 0x6044ca49998906 0x265625685630976 0x273a4d5c1f30575))) (q (q (w 0x14dc2d849b188ce 0x27162a085c89387 0x3924e6c20b0575 0xaea4e7c039085e) (w 0xe406e49dd83ee 0x27c627f87ea93d7 0xaea33fc71b0cfd 0xd0448449f583e2)) (q (w 0x175e2eb800293f3 0x1b0a4fdc8bf0d4d 0x101a37ac6f50dee 0x17fa4fec47707ae) (w 0x13322ffc0470d76 0x11cc2da49ff8942 0x8b41444a0985f6 0x17dc0334a0f845e)))) (q (q (q (w 0x285e0f582ba8bef 0x1122371c7210dc5 0xe40734a1989d2 0x1b9e37b86e6943f) (w 0x16ca513c3750789 0xdd42214a2993e6 0x95c0c484ac9457 0x62c0c781f6945b)) (q (w 0x24fe010893e945f 0x642518c38b06f1 0x841984191803e 0x6ce01881b28663) (w 0x5820dac0310369 0x22c12641618112 0x35601780d4849b 0x6da0d8c0310361))) (q (q (w 0xcc43a41b78062 0x22060fd888090eb 0x93a128c08b04a1 0x2341e6424f8116) (w 0xd0e0198342879b 0x2ca49ec0211279 0x4c01b40b3802a 0xde00c832c8027)) (q (w 0xce2196c02b0675 0xa40d343398056 0x62600b8188834f 0x21fa065c0270195) (w 0x97c465433b8066 0x232e15189ce90ff 0x263a47dc2a311f5 0xa441540ab8156))))) (q (q (q (q (w 0x219601388649057 0xa2edc5db0005 0x177c00145dd8bba 0xe2f080028bbf) (w 0x11a2f0c5fd008d 0x180402345fb8bf6 0x19e3048066808f 0x2822fec60d0141)) (q (w 0x183c05046018c22 0x1826316811a8143 0x50a08dc62b0235 0x194c10441438c5e) (w 0x82632a82088c1b 0xe1a190c67b0641 0x1a641f043878d2e 0x183e381856c87c3))) (q (q (w 0x15b2308c7010ad9 0x1c1c2b6462b8e0a 0x82637b82088adb 0x1ada316c6c70d59) (w 0x1b1c304462f8d8e 0x50e36381428c13 0x19a2190c6c70641 0x19e430046538cf2)) (q (w 0x195639686ae8c03 0x19922fec72d0bf9 0x1c8435846658e42 0x46e390811a8cd3) (w 0xe1a306c7210c19 0x1c8436e43878e42 0x28638880a08cf3 0x1872308c7110c21)))) (q (q (q (w 0x1c64323461d8e32 0x185638d86148c8f 0x1922319c71b0c65 0x1c6c34746498e36) (w 0x17d638485f48cf7 0x188230bc7090c2d 0x1c2431a46218e12 0x176e38485da8c6b)) (q (w 0x17822eec6eb0bb9 0x1aec34445e18dd6 0x1a3e35d86928d13 0x19a2efc6bb0bbd) (w 0x19b430d40678d76 0x18e633686388c37 0xa328c66d0ca1 0x19b402340038cda))) (q (q (w 0xbe017800e808f 0x3a039c073001d 0x8c007466d8e72 0xb6016800e8047) (w 0x3a018c031001d 0x1bc00740338066 0x1c6038800e80df 0x3a349c76f001d)) (q (w 0x1e1400746978ee2 0x1ab63bc800e8d33 0x3a357c775001d 0x1e3400746b18f12) (w 0x1aee3cc800e8d6f 0x3a363c791001d 0x1df400746dd8f2a 0x3e3c0800e8dd7))))))) (q (q (q (q (q (q (w 0x1ea004c00900f5 0x94009400b8016 0x44336401380fe 0x8e39d802280f7) (w 0x1a4a016c01b0059 0x1d0434b466d8e7e 0x1a5e3aa86988d27 0x1aba34cc7490d59)) (q (w 0x1d6435846ad8e8a 0x1ac63ae86b68d5f 0x1b1a35bc7690d75 0x1d9436e46bb8ec2) (w 0x1b763a686ea8d8f 0x15a2007c751001d 0x12b2375c49b0dea 0x4c0e146f5830e))) (q (q (w 0xc3a37bc295033a 0xa540ce828911b6 0x13ea380c25505d2 0xc3a381c4f3041e) (w 0x642382c2e9052a 0x1c1e13c8277042a 0x100c14647098172 0x1c460ce8679097a)) (q (w 0x1c6601980310999 0x1c6e00f801d04f9 0x1c22390c0570219 0x1122384c00d04c6) (w 0x9840c8472d821a 0x9d239cc27704fa 0x1d06130857102e6 0x124a3aac15501a9)))) (q (q (q (w 0x181a3aec07300de 0x7413c4607894a 0x1d42494765803e 0x1dc61e185570edf) (w 0x1dd63e98975101d 0x12aa3bcc2f70b69 0x544086477d8a0a 0x1e1629284da8f03)) (q (w 0x20523c4c815101e 0x1e46255878d8a0a 0x1e56019802f082d 0x1e660378073091d) (w 0x236e27d870303e9 0x21220d7c1af0999 0x24424bac3cb0792 0xefc1ae491183e6))) (q (q (w 0x79427b43b7876e 0x273e12a8288931f 0x28ce3fe8463100d 0x28cc233846d0fe5) (w 0x1f9c23187e49467 0x28de2ed8690946b 0x1a2a51cc32b07cd 0xac1d4832d0006)) (q (w 0x28f633c872e9477 0x82251fc6211421 0x250426e42098a12 0x1c02520c6550dc2) (w 0x2c34b4a438496 0x12723d6c7ad0012 0x210a24ec0850102 0x7641044a4581f2))))) (q (q (q (q (w 0x8260c382c7048e 0x1862523c2551479 0x14dc44a4a498bba 0x292e17b828a912b) (w 0x293612a82950511 0x159a527c12d08b5 0x3dc4144a518496 0x19f2529c3df07ba)) (q (w 0x92c1874a558d06 0x29661e3849694af 0x296e0cd81971051 0x26a21eec3dd0cf1) (w 0x1e1c4244a5d8a4a 0xf542e94a5f8f5e 0x10a41fb4a6187a6 0x2943c04a63889e))) (q (q (w 0x4a402d886d0892 0x8640bd88dd14c6 0x237622785a90b4a 0x1692531c8350b4d) (w 0x1582182c5a9060a 0xc2532c50d0796 0x57c24c4a678012 0x29ae1e7861094d3)) (q (w 0x13d2536c3cf0811 0x1842537c4a503d2 0x10bc50e4a7187a6 0x3f432681e094e7) (w 0x29d625084f48c9b 0x32a470c8e1092d 0x28fe1458a0f147e 0xc961e9832507cd)))) (q (q (q (w 0x29de16280e90555 0x896112822d037d 0x29e603f80830389 0x24da53dc5271021) (w 0xf3c3fe4937884a 0x29fe0ba81f494fb 0x28442ed832512a5 0xf542eb43258bee)) (q (w 0x11b45364a8187a6 0x254c05885d69507 0x26f41f3832b0652 0x2a162fb88271502) (w 0x2402470c47111c1 0x101a23fc47f112e 0x21843074897875e 0x2a2633282aa950f))) (q (q (w 0x1ab2545c00b0d75 0x10b42c64a8d8016 0x4e404b80fc951f 0x11c3b580029523) (w 0x1fa23b5c36b0d2a 0x49c0734a938a5a 0x2a5e45f88c4952b 0x292a420c19d1081)) (q (w 0x145437a4a4b84aa 0x2a6e33286709533 0x10da54ec1510891 0xf2c24b4a9f81e6) (w 0x2a7654e84429543 0xf32551c7810891 0x167422143b5876a 0x28862178a20954b)))))) (q (q (q (q (q (w 0x101a553c6850671 0x2144ba4aa9879e 0x2aae1ec840692eb 0x2ab602d838b0891) (w 0x32a557c44f07ed 0x4dc24f4ab18122 0x17b43644ab3892e 0x2ade0cb84ba956b)) (q (w 0x15a255cc19d139d 0x25d42ec8abb8a1a 0x14342ec4abd904e 0x9741554abf904e) (w 0x2b0e28885949583 0x16ca562c4fd0b55 0x9c2054ac78a4e 0x20c2b34ac98056))) (q (q (w 0x286c2b04acb810a 0x2b3e42c860e959b 0x2b464b388ff1349 0x16c44d2852d1011) (w 0x2b561e787c495a7 0x1ca256bc5eb0c55 0x195421a4ad98ca6 0x7f40f04adb8e3a)) (q (w 0xf4421b41e182ce 0x2b7e005802e95bb 0xa3246dc56f11b5 0x209a570c28b0456) (w 0x1b5c2b14ae38282 0x142c115822311ea 0x142c2c342238a5a 0x17fc31b81888457)))) (q (q (q (w 0xc64236833895cb 0x178c3458949075a 0x88c0a0850b1596 0x16c41d6802b0b66) (w 0x142c2c3852d13de 0x165418585628447 0x1b644df88bf0de6 0x27bc2d982230972)) (q (w 0x12aa111c50b0a5a 0xdfc01b430b959e 0x27ce4f989a893df 0x237c37845b78b6e) (w 0x2b3e29384ab1352 0x89e113816b03bd 0x2b9e2b088a50aed 0xb0a574c2cb1485))) (q (q (w 0x1962575c2bd041a 0xba41458aed8cf2 0xb84171805a95df 0xcd419b882895e3) (w 0x102c35584bc95e7 0x2bd6162827a8d57 0xa8457bc0bd04ed 0x1454168859a95f3)) (q (w 0x54c0a480dc8a2b 0x238c2e3823f0602 0x235615088d495f7 0x37457ec14b02c1) (w 0x1457d84270eaa 0x172c2c6801d0036 0x2bee12f86988eab 0x53c1804aff85d2))))) (q (q (q (q (w 0x13c13487549603 0x1d562e585a904be 0x1262581c3bb0891 0x29b406080dd02b2) (w 0x1cc439a89190bde 0x7400d82a11236 0x1d440bd874d08da 0x1c720bdc7550ed2)) (q (w 0xca4421474d936e 0xb9438d47518656 0x144027825f0542 0x10a434e417b82f6) (w 0x13c029859108be 0x1e4180469d82f6 0x2c162e588d48eab 0xd7a583c5410b89))) (q (q (w 0x6c029835b076a 0x23542c285830042 0xed62d0871a8043 0x39c071814702c1) (w 0x10bc1da858c8b0b 0x5ec34e86c70042 0x246a010c007000a 0x92c382417b88ee)) (q (w 0x1a7612581be876b 0x932584c2a30b19 0x7c0e881d50462 0x221a0eac0510036) (w 0x1d6432d828b0182 0x92c18787010ce6 0xb140108253052a 0x1c6c12f874905d2)))) (q (q (q (w 0x18c40c440218542 0x752443ca610463 0xa84010874509aa 0x844e486ba8043) (w 0xafa0eac007000a 0x1aea4e4c15702a2 0x1c00280210aea 0x842bc86ba9617)) (q (w 0x249a586c007000a 0xbc41444b0f9156 0x8414b86ba9623 0x1d22010c007000a) (w 0x16523a4c25f05d2 0xb1438d4b139286 0x2c2c38688bf0b2a 0x165238dc50b0526))) (q (q (w 0x23645864b0b8596 0x2bec38d88c50e46 0x1c6e00280070d8e 0x2c561228a0f0ac5) (w 0x25d458bc15d0931 0x17bc230873b0022 0x118424b8b0d0e2a 0x20fc58a87150bde)) (q (w 0x2c343898a1b0e16 0xb1c57d4b1984a6 0xc3a58dc007000a 0x2c641248b1b15fe) (w 0x1458687170bda 0x17bc2308a69000e 0x26b257fcb0d0e2a 0x16f427989ad8776))))))))) (q (q (q (q (q (q (q (q (w 0x15bc02985a70b56 0x35406e4b198e36 0xddc244848304d2 0x16f457e84f30776) (w 0x13c00e801b00a6 0x13e58c80050ade 0x7d2029c0531359 0x13e42a482698566)) (q (w 0x13c2d2805309e6 0x13f427f86b11632 0x142b7805115fe 0x13e010871b000e) (w 0x13c3b4846103a9 0x14cc23885b0809f 0x92458d830e80a7 0x8458687170bda))) (q (q (w 0xec455f41d58e92 0x442b38569141e 0x286c129873f0e76 0x2c34385883f0e26) (w 0xa743a244718042 0x57c06e84710496 0x127c24b8159026e 0xa2c060801d0036)) (q (w 0x94c385883f0e92 0x2c3438a85ef03aa 0x25943ac41378042 0x6640d2824d0e8a) (w 0x14400d801f043a 0xb2457d40518326 0x1c5c2f6815f0622 0x1c0028021161a)))) (q (q (q (w 0x109420a44718e92 0x25d4064800f0e37 0x4409b805108e2 0x304144804f0e76) (w 0x1c2c41f87490516 0x1c0028021161a 0x267a008c1d504a6 0x4544cf40218232)) (q (w 0xc3a027c0210622 0x1c2a028c315022e 0x3242044117936e 0x75618d8368826f) (w 0x102a238c5e10cd5 0x24c07d466b9366 0xa2c09f85b48e77 0x149c43d42fb85f6))) (q (q (w 0x1d2619485da8e7f 0xb0a0a3c14701a9 0xc223acc1f105fa 0x6b42654769847e) (w 0x26b6398891c92cb 0x9e255fc3d107d1 0x1d863b08afd8542 0x4400e801f15f9)) (q (w 0x1d862bb876095fb 0x1d9600882930ec9 0x165a57fc32907cd 0x4400e801f15ea) (w 0x1c8c46c8760961b 0x4400e801f161a 0xb6c13d47618eca 0x4400e801f161b))))) (q (q (q (q (w 0x2c643b086c69633 0x1400382e90d32 0x7400f827a8ec3 0x64c14740118022) (w 0xa7406e81cd0182 0x90c12581590e8a 0x44162830f0622 0x1c2c38b883f0bda)) (q (w 0x7400d801f0afa 0x2bf435d87610eca 0x19e2002c007000a 0x19c2003c25907aa) (w 0xc3c2ca8011917e 0x151c24385c88037 0x7e1e7840a803b 0x1d161eb84630811))) (q (q (w 0xd623b0c4770811 0x14dc2d94765878e 0x1d861eb876095fb 0x165a58cc9191505) (w 0x61c0df4b1b85a6 0x118c2034247848e 0x60c4214b1d87ae 0x12ea590c187163f)) (q (w 0x17620cdc19b044a 0x296c41381bf0402 0x12b437a8b1e9647 0x102c1d68408963f) (w 0x2c7c0cd8b22964b 0x13540e9419b9642 0x14018802d0e72 0x1a4c41a82e30176)))) (q (q (q (w 0x1428c8071049a 0xf341ab4b1f8542 0x2ec21280e29647 0x25d4064800f053a) (w 0x158c4d482490d5a 0xb4011807b15ce 0x1c4c50d8111005e 0x2c9e00282970aee)) (q (w 0x12ac203831d1425 0x120c29784b7001e 0x17241bb86af08c2 0x2c9c29188db0e32) (w 0x245c58a82890516 0x1c2c46f8a1b107e 0xa5c2bb870d0e26 0x19b403d830105d2))) (q (q (w 0x1bc03880730046 0x97c34c82530ade 0x1c643574b27800a 0x16cc594c5230a5a) (w 0xa5c2bb870b1156 0x1a6459386b705ee 0x145c27e856f04be 0x2c7c35d8693106a)) (q (w 0x2ec13d4b27800a 0x237c17184ad0302 0x13f414b85770e1a 0x2c7c35d8693106a) (w 0x133258fc005164e 0x2b8a593c4a10a82 0x14a45084ae3874a 0x2ca60028b289657)))))) (q (q (q (q (q (w 0xd5a596c20b03e9 0x4ac22d83f307e2 0x2cbe08f810c87e3 0x2ab2435c44510d6) (w 0x1416e82b505be 0xb8c1c58aa2856b 0x9bc1fd82b515e2 0x1bc2d5886b0d26)) (q (w 0x83413442b5800a 0x21ae1c5837684d3 0x21ac27c89670d61 0xc8c2ba870d11be) (w 0x1cc35d826f07f6 0x16ac13482b50ade 0xfda134c00500e2 0x16ac134842904de))) (q (q (w 0xfc421480de84d3 0x113c0178033005a 0x115c0b08073079a 0x14134845900de) (w 0x21ae21580de856b 0x118c24c815907e2 0x1a5c0178033005a 0x1cc22b83cd089e)) (q (w 0x9a42ba87150bde 0x9a600282b50d76 0xcc1348889001d 0x2b4a134c005005e) (w 0x149447186b713e6 0x135435785530d5a 0x1cc2148589143a 0x298c35884fd00e2)))) (q (q (q (w 0x1a5c007846308b2 0xbc01988890f32 0x167434985a3089e 0x15d215ac00504d2) (w 0xad435d83f1822e 0x1a5c444800f07ae 0x94c0178033089e 0x9bc1fd42b5800a)) (q (w 0x9be10c851f065e 0xf322c4c4770b61 0xfda2d1c00500e6 0x2bea3ccc2b5017e) (w 0x1ab4594846d0b6e 0x15bc2e584d50d6e 0x27ce0028795001e 0x1aec50ec93512cd))) (q (q (w 0x16a42d1835d13e6 0x1e6441a826f0d62 0x1a4c1fa83230732 0x9a427e8033005a) (w 0x9a62158005056a 0x213a137cacd0e25 0x1441a42b5800a 0x1e66002884a8b47)) (q (w 0x214202dc00500b5 0x144294835800a 0x1c6600287189097 0x1e52019c0050065) (w 0x140184795800a 0x1ce00280728063 0x1ba017c005005d 0x143ae406f800a))))) (q (q (q (q (w 0x1c600280708ebb 0x299a427c0051221 0x141824851800a 0x214e0028a62860b) (w 0x2bc2488c00515bd 0xc645554005800a 0x298e124884893e7 0x299e3fa8ab90fad)) (q (w 0x43a551cb030889 0x24b2555c0b9017e 0xbdc41782890a46 0x15dc4338966925b) (w 0x1c12b85da955b 0x6400b84b29573 0x2b7e37e87e0959b 0x16a2578c1ad098d))) (q (q (w 0x19e257dc5a305c6 0x97c57b4b0384b6 0xe6c096805a9653 0x15dc45285629663) (w 0x18bc39a4b338496 0x2cde44284b8966b 0x1bb259cc5490b91 0x86402d46ed8bc6)) (q (w 0xb5c16c805a9677 0x2cfe12f8275167b 0x9e413a81291675 0x2cee0f984f88253) (w 0x9543828a9b0551 0x13fc26d470585d2 0x280e16d8a029537 0x26ba5a0c0bd07ed)))) (q (q (q (w 0x26be04480870526 0x39c07280a301a9 0x2d0e2b583e881ab 0x1eb25a2c10b0891) (w 0x16c4230846710b6 0x2184399882f0f42 0xcc44f0884d11ee 0x12943e087b10d26)) (q (w 0x1ef43da85cb0942 0x1b4026850b09fe 0x24940dc806b00d2 0x29c349484d87c6) (w 0x1eb41bc8445094a 0x1ea420a84670baa 0x1b4026846108da 0x16c2034c06b00d2))) (q (q (w 0xccc2f245d593c2 0x21c1af83570982 0x1ccc2ea45e5811a 0x175603485e510c2) (w 0x12b42cd818112d1 0x17962b788df117e 0x1a4c2b780b50e0d 0x12e429287b5094a)) (q (w 0x172c3de85e50db2 0xccc3d885d50f82 0xd5c2c184d50982 0x6e4046808706be) (w 0x1341f18331124a 0x2e443945d5909a 0x26a41998a248bcb 0x1ccc4df8a1b0cae))))))) (q (q (q (q (q (q (w 0x21c03489a50e62 0x149427f81b9011a 0x26a4469879c80d3 0x1ef43be88df0de2) (w 0x149403487c10b96 0x24943da898109fe 0x17543d283f50646 0x1a4a034c7b10372)) (q (w 0x1a432bc4a50172 0x6e42ea87a507ee 0x17543d283f70bca 0xfea034c42f0372) (w 0x140435441b992f2 0x179628589488bab 0x1aa603489510f71 0x12b20dcc1b907e9))) (q (q (w 0x42c160479d8a0a 0x1ef402481b88f83 0x219c25741b98d52 0x1ee44c1884d8aea) (w 0x21ce0dc832300d2 0x6e419189af1559 0x1ed403487b910e6 0x12443983f70cae)) (q (w 0xc3a0dcc6a90f7a 0x13f42ad85ab058a 0x21ce057899e8caf 0x72413c81b90f4a) (w 0x1ac0bc81b3038e 0x1c3445984b50ade 0x1ae03487b90aea 0x135c045808712b5)))) (q (q (q (w 0x12b40c08069096a 0x1ee42ba870d11be 0x804187408b80d2 0x17ec58185da82f3) (w 0xf3c3b6807d0e7a 0x1ee43d485750e1a 0x16ac16d87a100d2 0x1aa43de804909fa)) (q (w 0x6e43d283290656 0x1f412e867880fb 0x1c34459804f079e 0x1e84174830f0402) (w 0x15d438b85ed05b6 0x1ee40dc87a50f52 0x13f42d582c500d2 0x22c35487bd0092))) (q (q (w 0x1c34459806b134e 0x6e43d287a90aea 0x1ee2035c0690f72 0xd640358069052e) (w 0x134198808d010e 0x1b425a83430372 0x1b6060871a80d7 0x104a03ec55b0625)) (q (w 0x6ce199808b884a 0x1ed20e3c42500d5 0x33c34984a50a4a 0x1c4c43084b9082a) (w 0x1ac20983330aea 0x147a0e4c0690f72 0x12e025804d094a 0x37c02580b50d25))))) (q (q (q (q (w 0x72403584110112 0xcc4046808706ae 0x37a025c1b9009a 0x22404380e504e2) (w 0xd5c208804b0b56 0x1ef4024808d010e 0x1ac02683310d52 0x1260e381b90392)) (q (w 0x1ee4025c4ff1335 0x12844c187b500d2 0xd5a034c0490f62 0x234043835f0982) (w 0x1ec402681b90662 0x2b12024c0690092 0xec42b0404d85b6 0x14f42d94069874a))) (q (q (w 0xec444b406b85e6 0x22617c85b2810f 0x158a046c3cf1251 0x298a0dcc5110492) (w 0xa5c14741c7848a 0x80605789bc8393 0x234a09ec13d0811 0x24644d642718852)) (q (w 0x135421188b085e7 0xe9626988ea85f3 0x26a2208c4671235 0x12ea288c5271452) (w 0x156e178819d0db6 0x15da349c50f12a5 0xbd42da46a98536 0x1b6e16885d885eb)))) (q (q (q (w 0x12aa39ec9c10b71 0x6044cd476d91be 0x1e9633c86a68f43 0x12b229fc6ed0a7d) (w 0x18cc0c446ed82ca 0x1ea612f88548c67 0x127a024c0491045 0x1ed618b87b18abe)) (q (w 0x228a3dcc2e912c1 0x2f413d47bd8182 0x225e0f984f49047 0xb52458c42b07ed) (w 0xb6c2d542d588e2 0x23ae0b8819088e3 0xb2c58580110769 0x22e60c988b88023))) (q (q (w 0x2f44adc29d04f1 0x25a616583b492c3 0x273a4bcc8b3134d 0x11ac203498385ee) (w 0x21460058850935b 0x1c62352c0490d49 0x26be02480090016 0x2435749399272)) (q (w 0x2cb24f0c0490016 0x8d453f4a2582e2 0x27be18d89ee9453 0x6ba531c4a51675) (w 0x21457141af8946 0x28ee18f8a3a94ff 0x296a52fc75714bd 0xac5794a5b8052)))))) (q (q (q (q (q (w 0x2b8e00b8b20958b 0x153e2a780790aa1 0x1546024811d00b5 0x24b2567c4ff159d) (w 0x124428492d84aa 0x21d211ec23d10a3 0x8cc0e94af382a6 0x2c00486c69607)) (q (w 0x21942044b218092 0x2cee11f8552965b 0x2d1e24585470b85 0xcdc19a84ed1425) (w 0x2d261e7855d0ada 0x117a543ca8713bd 0x112c2218121072e 0xe241e64b4b927e))) (q (q (w 0x2448843898766 0x2bcc2e143b38092 0x432488c0490b8e 0x15422f4af3814e) (w 0x110c090810c969b 0x54c1804b4f8896 0x1d363a6859296a3 0xe341bc4b53879e)) (q (w 0x2d5e29b855a96ab 0x1822490c9210ef1 0x2c454f82cf092a 0x175c440836901f2) (w 0x209c324867b1502 0x7f41e4821f12ea 0x15842b1832902ce 0x14142f28507095a)))) (q (q (q (w 0x286c39186cf0e4e 0x21ec43c871d0caa 0xb3e4a687250dce 0x16ea304c6db104d) (w 0x16ee17b86790e5e 0x25d2324c1ab03a1 0x26e438e46db82ba 0xbdc12a82909373)) (q (w 0x45e12a81169503 0x2d6e2bd8b59879e 0x10e421a813b0e75 0x2d7654b870c8e77) (w 0x17dc31a8a2d1629 0xc3a58ac9530bf6 0x6225afc2d10492 0x2ca5b0c19d0346))) (q (q (w 0x53c2224a499492 0x2d9619e841296c7 0x2d8a5b3c1030581 0x5345794b6982ae) (w 0x2dae2a685c895e7 0x1802449c4d31125 0x17642eb80b101e2 0x18061dc837681e3)) (q (w 0x2bee0248afb0b49 0x114c22a800510a5 0x8dc0fa4b6d8092 0x284a5b8c4a516df) (w 0x2dd61748b73852e 0x2dc62798b7109ed 0x12400580090d31 0x1240048b1e96ef))))) (q (q (q (q (w 0x1cf639e88f496f3 0x14c455e4b7b8a5a 0x218425e84bb075e 0x273c163865d1436) (w 0x2af64ab830f00a2 0x143c18c8ab90bf5 0x12bc25e82890a1a 0x237c442883f095a)) (q (w 0x6040df863f0c7a 0x97c59482750fde 0x1d8c0ce8abd0fc2 0xb1402887bb0f26) (w 0x18f612582a1061e 0xbf415d82390b91 0x2df60908af2957b 0xef422588a30886))) (q (q (w 0x2a360248a8c96ff 0x16c41a8373088d 0x12416f82dd0562 0x1242d184f49703) (w 0x86410b827c9707 0x85409682e4970b 0x2e2657b8279170f 0x15da59ec0491679)) (q (w 0x2e3614b8b8b96ba 0x12424384890bf1 0x2a2e0248a8a8bf3 0x169c5c7c21704f5) (w 0x1aea5c8c049000a 0x3b45084b938946 0x2f45c44b958bf6 0x2f409383f69713)))) (q (q (q (w 0x2e6621083f8972f 0x124228844d00b5 0x2c01984ca889b 0x2e6e02488510012) (w 0x168a15ac0490569 0x1243cc45a38092 0x16e024805a8f33 0xcea43ac04910e9)) (q (w 0x12441a433b8092 0x212e024884a906b 0x2a004c0490011 0x124427400b8092) (w 0x237602488dc909f 0x214a182c0490609 0x12400248538092 0x2cfe0248b3e800b))) (q (q (w 0x2cc2094c0490251 0x2dc45840498092 0x2cc615c8b6e9163 0xa5412b81951621) (w 0x5e6103817896df 0x13be4b7850509dd 0x16a4b7c3631091 0x43a16fc2df05ba)) (q (w 0x17125cec2c1029e 0x7bc0054b9f8a9a 0x2e860c5827483df 0x179e29b85e712f9) (w 0x124bec95712e9 0x2e8e2d385a508ae 0x16a50bc2dd142d 0x1114221810306e6)))))))) (q (q (q (q (q (q (q (w 0x2e9e1e889bc974b 0xdd4127851b0435 0x1e403b805b021e 0xf3c33585748a37) (w 0x98c13086b68cd7 0x152c2a683b29753 0x2eb6251802e9757 0x9325d7c5470b91)) (q (w 0x7460e981d10422 0x3a126c5d10b8d 0x13325d8c0090016 0x2435b4bb3975a) (w 0x2ede44785fa976b 0xaaa5b2c41d16c9 0x122c1d94ad995b2 0x226e362889b091a))) (q (q (w 0x295a5dcc93f06b1 0x3cc5224bbb8536 0x1b6e36d8314948b 0x9f25ccc0bd1731) (w 0x212c002827d831e 0x2e6405e83f7072e 0x10845a04bbd8842 0x2efe12e89b68843)) (q (w 0x9ea324c18b0c91 0x28c42244ba99752 0x97c5864bc19546 0x2ed60058bb4961b) (w 0xc2244ec89d0975 0x2cf45b34bc38476 0x2f16415828896cf 0x2cfc02d81cb0435)))) (q (q (q (w 0x2a8c19782b90206 0x170a0e5c18b1696 0x17442438443077a 0x2f262518570978f) (w 0x2f2e22382b10b55 0x2f2c1b782df0b55 0x2f3649f84429797 0xdbc0b984d50a35)) (q (w 0xac408184430ae2 0x9940068aa30572 0xdbe2438bcb178e 0x1e4228dc9670fed) (w 0x1a8445588590b6a 0x2b4440946a18d36 0x2f0c0bf4bc79036 0x13325e1c4a304ca))) (q (q (w 0x2f0e2518bc302de 0x9945e5c29d04e9 0x2f0c26b82650da2 0x11241e182b90562) (w 0x204a5e1c0770886 0xd145e14bcf8096 0x20625e1c36f127e 0x1c4c2ba8811158e)) (q (w 0x2f4636588591156 0x2f4e2da88ff0955 0x286c2ba8a7b0ac5 0x16d4398873311b2) (w 0x86c1218bd10f22 0x6045e884b297ab 0x142c23082e717aa 0x1184197805b178e))))) (q (q (q (q (w 0xdbc1918a630886 0xac42d581030572 0x1fe25e1cbc31546 0x72c26b4bd188da) (w 0x11042d582651792 0x72e55182b11786 0xf16531854f0789 0x2f0e40885d50fd9)) (q (w 0x2f4c3fe89a70fe1 0x118428582e70d42 0x12ac47f89848d43 0x206c3fd881309fe) (w 0xf1424086a108e2 0xe445318345099e 0xdbc1918331127e 0x93c10d436f8396))) (q (q (w 0x11b43fa424f80f2 0x206c23687fa878b 0x93e368824e8d43 0x2e82368c29f04e9) (w 0x93c02d4ba1853e 0x40c15c84d5065e 0x72c1b78aa30562 0x219c3c841cb84ca)) (q (w 0x206440d8575049f 0x2bf447f877c86df 0x219e408880b102e 0x4341838487088d) (w 0x34198893f00ae 0x23fe0e5807900ee 0x2f4e3eb83cf0fa9 0x5de26681770ae1)))) (q (q (q (w 0x28045eac9671025 0xfda5ecc8df17af 0x43408e8bdb86a2 0x1dc0068aa317bb) (w 0x21320e5c8ff0396 0x62c0bf48ff8302 0x2f7e08e810c9547 0x1cb25f0c18d00b5)) (q (w 0x53c223472d801a 0x1cb6396844782ae 0x16d43e986a91031 0x1b2c42c88ab0e26) (w 0x20625f1c461095e 0xb2c4b5486790ce 0x1f8c40a824b0a4a 0x2f963e9881b101e))) (q (q (w 0xcc449f80570e59 0x8fc11b84f48e5b 0x16cc29683c497cf 0x1aa43e943c58b6a) (w 0x1b2c442884697d3 0x203c40a8791033a 0x20623c8c7d31036 0x2b3c4084beb909a)) (q (w 0x1cc446c85750f9e 0x5fc0c08beb0b6a 0x99426784a309a6 0x2fa2567c1ed08c2) (w 0x15da127c81b049e 0x16d439888d9103a 0x60422482b1049e 0x219c230826517c6)))))) (q (q (q (q (q (w 0x2052127c2e714c6 0x23fc0e64a1d943a 0x1cc446c85770526 0x219c1278a1d0b6a) (w 0x736531846105ce 0x93e2d582b10891 0xbf435284710399 0x7360ab800b0466)) (q (w 0x219e28584ff1025 0x16d439886cf17ad 0x11c423087918f22 0xbf456781cd09aa) (w 0x110c0ab800b0d4a 0xc8c49f8a6306a6 0x73639681cb05ce 0x1cb617e82ff0015))) (q (q (w 0x7340068bdd1781 0x12945f348ff80ea 0x2da400588ff159f 0x9945e448ff8396) (w 0x2f762c1874097af 0xcbc02d818d0435 0xac40818233046e 0x7345b4800b1782)) (q (w 0x2c56788ff0396 0xb920e5c1cb16d2 0x2f0a0e6c05700b2 0x1fb440b87f9079e) (w 0x15d45ec870c91ff 0xc8c47fc8ff159f 0x133c05580709787 0x110c18184831786)))) (q (q (q (w 0x2eca5f1c93f0892 0x2f7a5d9c417014e 0x13543c84bdf814a 0x72c5f14791899e) (w 0x2fa62df85a497c7 0x105c579811f0b55 0x259c40a4beb8926 0x1e41a28bea97db)) (q (w 0x2f8c2218be906a2 0x2f8e03a893f0892 0x15d4408894d102d 0x1cc439788d9117e) (w 0xdbe230836f0b6a 0x112400487210661 0xc1c49f88310e43 0xc1e5f1893f088e))) (q (q (w 0x72c224810b00e1 0x27825f1c307127e 0x133c26a8a8d1316 0x221438985751516) (w 0x141425586cb10b2 0x20c40048b210d62 0x2fa649f84470646 0xb9c191836f0885)) (q (w 0x1e421b7cbe9127e 0xdbc5e684610646 0x2f8c0e582e717d2 0x93e183893f049e) (w 0x53c183cbdf17b5 0x9da1b7c24f1782 0x2ab43ef4791853a 0x1cc5184bcd8fba))))) (q (q (q (q (w 0x15d457c85f897b7 0x141425588590e26 0xbf44188b210d62 0x1c41844be38886) (w 0xadc5b4832317c6 0x42c5ed82b10b56 0x93c1b781cb1782 0xac653387c6849f)) (q (w 0x274a15bc555135d 0x24bc35b436f84c6 0x270457e46b78d76 0x8fc4c78b70925f) (w 0x1c8649f872093a7 0xf0c198805916e1 0x111c4e987210886 0x88c4054447927e))) (q (q (w 0x220a390c819102e 0x93c223807106a2 0xc1c22244478396 0x1c3446f8a00860f) (w 0x111c18048838aea 0x28ac004444796d2 0x13dc15c84489457 0x2da6267855694cf)) (q (w 0x170423080730d6e 0x2d14221807114ce 0x93c0e582e7127e 0x220c59041cb888e) (w 0x72c1a88b40849f 0x111e59e827a8397 0x1706090814f0219 0x1fe235bc8671291)))) (q (q (q (w 0x1c4c2ba87ed134e 0x1b4e36988590bd6 0x205a441c93d0395 0x133c2e849498bca) (w 0x112c08685c30156 0x1e403a823f1462 0x72c441844f08a2 0x53c518844a821b)) (q (w 0x2b3c4a44a6780ee 0x299c086830097b7 0x141449a84aa821b 0x299e00580090d62) (w 0x15c450a826100e1 0x203452187d097c7 0x86c16286b70fc2 0x133c5f184a702e6))) (q (q (w 0x8dc119832309aa 0x5cc2f28b2082e7 0x4340ab848717b6 0x220c227844d0646) (w 0x9ea086c3030396 0x1ba0b9c2110426 0x2b403742118e12 0x1ade303806e8427)) (q (w 0x112c2758be3942a 0x2fa611f8301029e 0x2fae22785d10b86 0x160c108816101cd) (w 0x11342288a6f0b86 0xd445f584d517d2 0x43449e83f306a6 0x254436342118396))))))) (q (q (q (q (q (q (w 0x8441814be98d76 0x274c0ab83008423 0x4340e582110876 0x84611f85c2821b) (w 0x2fae13082630f29 0x2fbe3f783cf0ff5 0x155a14cc2991081 0x210621d84f30786)) (q (w 0x13d427c83750aad 0x111a5f8cbe703d6 0x120c209444784be 0x121c2a38a2697e7) (w 0x42c42686ba944f 0x604105818d0582 0x113412f8b3d088e 0x15bc252821297eb))) (q (q (w 0x2806500881a8427 0xfcc086832317e9 0x220e0e58883072e 0x20425fac1eb09f1) (w 0x1b4c28d808d12ce 0x2fdc4b387ea97ef 0x8cc10d46d38da6 0x63433b421b846e)) (q (w 0x1134267825f088e 0x220c086833107e6 0x21aa33bc1cb072e 0xbfc51381610766) (w 0x242c039486b85fa 0x8fc5b483c31217 0x2cf41604b6989ee 0x15bc2528b69087e)))) (q (q (q (w 0x133c0f5886b17e2 0xfcc2268353069e 0x4341a2833108a2 0x19dc0e583971106) (w 0x14b42938808821b 0x165c4a6871e8397 0x19de03b8a3088a3 0x1f7238fc44f1279)) (q (w 0x100433c486b85d6 0x1c240a380e29107 0x2ac3c040e381ce 0x2f7a0a3c4490157) (w 0x2f7c13d470982a2 0x2fc6537806e96d3 0x11141838551014a 0x2fde106827a8aa3))) (q (q (w 0x1c2622187090891 0x3fc0838bf100b5 0x12940f484f897e3 0x12940f784f483d3) (w 0x105c051879489f3 0x2fee197800497f3 0x2f225fec5d10b89 0xc8c5ed4bc984c2)) (q (w 0x2ffe3b6870c97b7 0x30062a681ad0999 0x2fa2601c4a117c5 0x135c2508bc9142a) (w 0x4341264c0597b6 0x3026083806e980f 0x7962a481e509e9 0x155a4adc18f12b5))))) (q (q (q (q (w 0xfdc183855100ea 0x2fa22a8c44306ea 0x11344ad826104c6 0xcbc1a8855107e6) (w 0x30142698c071696 0x15244c7455197b6 0x256e2a48bfc8aaf 0x256c5a5c24f0bf1)) (q (w 0x4341918a270912 0x15445ed834f068a 0x13dc03c81f4869f 0x3420b87710926) (w 0x112454e8af30f02 0xcc449f805700b2 0x88c5da41f5927a 0x28023c0cb2113c2))) (q (q (w 0x1c2c46f88ab0b62 0x1de43ed495b8e1a 0x22ac5008a278a5a 0x1c34385895b11be) (w 0x11841a787210aea 0xc8c60284d30aa2 0x2bcc0b080de869f 0x24fc02b84490e12)) (q (w 0xba2a8c71f0662 0x2fec2d540a38146 0x1c7c1a883530aa2 0x142d54551869e) (w 0x28c4500c37312b7 0x1c7c2a88a9d00ee 0x6bc38c434f869e 0x95433c4551935e)))) (q (q (q (w 0x12ac2878ae48e33 0x9542ae4bdb909a 0x1f5c17482b097f7 0x4040f2805a980b) (w 0x25ec3e541e58012 0x289e51385b092f7 0x206253eca7d0fe1 0xbac3ed4c0797a2)) (q (w 0x303617487e29817 0x9ea607caf30889 0x1f72608c2c5015e 0x158a609c779134a) (w 0x30442cb4c158a02 0x1c3445988bf07de 0x304640d87f10aea 0x2312387c19d0e1d))) (q (q (w 0xa8413a49219242 0x306619185e4982f 0xa5432d86730c79 0x1f443878c1b85d2) (w 0x30643f0880d183b 0x169260fc34f09aa 0xd3c2e588dd127a 0x307e2678c1e9843)) (q (w 0x1f4a610c34f1842 0x308e3f1880f15d2 0x2f04518807717bd 0x290c3e94a318e12) (w 0x2aa5e0c7e3101e 0x3084221844903ea 0x15c1a2893f127a 0xd3c26783510662)))))) (q (q (q (q (q (w 0x7d6611881a8157 0x1f44224c52d0ab5 0x1bc3c04c21901a 0x1dba611c07100e6) (w 0x307c1a7476f80f2 0x2ac3848aae983f 0x16042d580050716 0xd3c60f871f0b4a)) (q (w 0xd3e60888188157 0x1fd43e38b570fed 0x1cc037824e8e3f 0x2f0a557c6bb00e2) (w 0x72c4a34b5797e6 0xaec121834f058a 0x1e040f681a90482 0x2a742308481178e))) (q (q (w 0x2d5c2a788ff0886 0x2abc531818b10ce 0x2d1412f832309ae 0x11c41a2810d127e) (w 0x25fc3be41ed8156 0x7b45eb8be8869f 0x2ac49f8b4508e2 0x142c26189a683db)) (q (w 0x130e36e86c7001e 0x97c15d8171182d 0x203452e88128a9f 0x1c9437889130fa2) (w 0x219c255885911be 0x153e531854f058a 0x153c6118bf30985 0xd140f684d5099e)))) (q (q (q (w 0x24fc5a284710646 0x9d20f6c0ab021a 0x7b21a2c27b01b6 0x299a0f6c93d06a2) (w 0x42435d86c700e6 0x233c0f381eb03c6 0xcbc59e805b0576 0x2fc05c825f0646)) (q (w 0x11c40f6810d07ee 0x129a261c3510156 0xaec2b881e703d6 0x97c1978b3d00b6) (w 0xfdc055810d017e 0xd4426184cf03da 0x2cf44e6844683cf 0x79c1cb83f3089a))) (q (q (w 0x2ac086825f03da 0x4360f982c28157 0x1c4039806f056d 0x7b62ea87e883cf) (w 0x23220f3c26503cd 0x15c215bc9a50a4e 0x40c02d435184ce 0xe2e22184450716)) (q (w 0xd3e408834f102d 0x26aa086c2650219 0x2cf415d44c384ca 0x1df6534899c8a9f) (w 0x1f42464cb2f16d1 0xb7443448ff9352 0x262c431870e90d3 0x203c3e988150fc6))))) (q (q (q (q (w 0x25164a286b0928f 0x153a4bfc2e90fc1 0x153e223825f0416 0x1fd24cec19d0f89) (w 0xd124d5c7c71312 0x25643ed49cd800a 0x192a4acc7dd0fc6 0x1645a64a5d8bb6)) (q (w 0x299e0048a8a94c7 0x1134096838d08bd 0x216c57582bd0896 0x248c2d9412d8216) (w 0x1f0613387c088bf 0x16ca545c2f11031 0x4042224aaf8396 0x1abe50a86ae969b))) (q (q (w 0x2d5e20d83490829 0xeb437989bf130d 0x10ac40f4b6980d2 0x2f1e37387329787) (w 0x1f524acc82f12b1 0x1a0401b4bd7905e 0x30461d581d497d3 0x1aa260fc15f093d)) (q (w 0x144c25548d991b2 0x82c47545138656 0xc8c4e580aa91d7 0xe761b9839c9397) (w 0x12f25d2c8351749 0x127a612c02b0052 0x12e2613c0850102 0x245464c298746)))) (q (q (q (w 0x2040418314951b 0x30b600981c49857 0x213a617c2670259 0x22427c4a504ca) (w 0x230c161848503e2 0x4b60858267025a 0x2d9e12f8b6700b5 0x13ca618c8c50d31)) (q (w 0x26041a84a019402 0x78e0f182ba86a3 0x2cf215dc2370579 0x2efc2e9498186e6) (w 0x10ac5a04bbf94c2 0x30d611187fa9867 0x9da61bc2230fdd 0x249a091c123024a))) (q (q (w 0x15d438588ab0a5a 0x4944a8880c824b 0x1c41541258e42 0x2e165c2844c9873) (w 0x49440d89510e41 0x2db65b68afa824b 0x140c78beb04e9 0x109414e8453106a)) (q (w 0x21b438480e69877 0x239c16d800502c2 0xc142d285a9090a 0xe42128c3b16da) (w 0x4942e784d7053a 0x30f61738a029877 0x1c2c4558aaf12b2 0x142d3820f0afa)))))))))) (q (q (q (q (w 0x2db40e58453106a 0x14436814692b3 0x16942d488e705b6 0x173c5b68959060a) (w 0x28645b34147824a 0x173c5b641038206 0xf3c129889492b3 0x63c5e887f904ea)) (q (w 0x20d43f68c3b000a 0xa74405844f08a6 0x135c09289591022 0x28662e785a8912b) (w 0x1b3c4df8a1b1329 0x1f7c41787310e66 0x13fc44a8a1905b6 0x14b409289591022))) (q (q (w 0xe414e81471016 0x1a3c31b414789ae 0x169a347c18903aa 0x1f0244ac45305be) (w 0x29c597495983d6 0x16a24cac44516ae 0x2abe2d18455056a 0xe641c7870907f5)) (q (w 0x16a42d282db000a 0x28dc1b44399889e 0x11bc06481428e13 0xce4075815b05de) (w 0x1a0c2e985f70bfe 0x5940c486310c6e 0xca412282490792 0x158c2b089df108e)))) (q (q (q (w 0x286c4308bed0a0e 0x1c4c38a804b11be 0xe643f885750e1a 0x20643cb87670f7e) (w 0x2db440a852509fe 0x49426b81bb0b9e 0x209a075c147101e 0x49629885591566)) (q (w 0x14c425d82210ac5 0x112a0a1c8611436 0xba0a3c5bf1662 0x2436e415b819e) (w 0x1f5a110c2ff0e5a 0x170a51bc7fb118a 0x20b43e04ab38906 0x2f7c1fd482d8216))) (q (q (w 0xbf4427807087f7 0x120c0a98b56965f 0x12f414389b69663 0x2d9e0648ac4850f) (w 0x1f725e8c94d0ff5 0x1fac3fb857516b2 0x1b361e786cc96b3 0x273a1fdc3fb0889)) (w 0x61dc7d5133a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725355524),(2,16980213949),(3,27985092627),(4,113261375897747),(5,113261375938718),(7,117658617004118),(8,68726724976681),(9,2162697),(13,4612172441276031369264),(14,1148547112294277310),(15,1540278907021344790),(16,1531271707766530077),(17,10872832007),(22,10872832137),(23,10872873106),(24,11208507538),(25,13355991186),(27,1459212463857246274),(35,15089778950057228369924),(36,130306960498860),(37,8121049124),(38,139102986395757),(39,102770500975310554949681181),(40,1441185969377509405),(41,25636626511),(45,13691617436),(51,14942214005766452543494),(52,202317388046415),(53,210015244574767),(54,14899929111),(55,10872938642),(56,11745378450),(57,13892862098),(61,10872832005),(62,11806416166660296114208),(67,1540292101295194191),(68,210015244632111),(69,14899929286),(70,66526292648004),(80,127242468005662085500534803),(81,10872873109),(84,1148556460089524446),(85,129758010237125),(89,151734483853330),(101,1252047977422446610),(106,7969957311328592052360),(113,65289890425021410097397896),(117,1144050660432199899),(120,324044966071572089839918787096436322206920767369691140),(129,586854611130726402679532519581),(134,1058450378587398298),(139,25300713531),(141,15384854791045540691988),(145,101167016452253),(146,970651380367532356241274830854),(148,1067465274222330020),(150,76170997591842810142089363),(155,1540282755446358047),(158,12617996332616565383199),(161,233653469503535),(163,636378257294269630332454396066),(173,14429733015),(176,10805821596),(185,97868414558356),(187,1071983720075411619),(188,1441211808303480877),(189,210015244476503),(196,1315075283132653602),(200,94569275629730),(205,2194800032385321308686015562851482927395126465505192361988),(211,10847144907794660253730),(215,1071983718196175011),(216,95668787273890),(217,14899929159),(218,126455112851618),(219,126455515512999),(220,202318529019949),(224,983045),(227,193141617527008043445176549380),(228,1396182409099395094),(229,128658296529007),(230,138552223965370),(232,8560118008201522495624),(234,12175256455500821782597),(240,1342130966160039973),(241,7010609527555859275949),(242,42373929596210786096567615317511200915),(243,76775423662211219951345810),(244,1062978718233108643),(246,69521056610337214534664260),(247,1058459173606678686),(250,9372081023006870405246),(256,671102870636609592),(260,1914088669464338473),(264,1153061707239121071),(265,8670992119180412764308),(269,8707723493685574607012),(272,77076843347766401886961748),(273,8523849831),(274,10920972421984172711972),(275,1342104577746755623),(277,3022973),(280,1747420847360221218),(286,131405465313438),(291,1333096279047479334),(294,1148556460089393342),(295,9298086850340968144964),(296,11879678120),(308,1139527815726907538),(309,70730351788226115544473747),(311,207265324695632),(312,16711852201),(313,8523817070),(318,846777896626626708),(323,15238622950181040603159),(332,544992183921819689),(344,767592345487607837058130231352),(346,1139541013624758459),(347,572016533485371440),(349,6936818042713390014618),(359,309518259229370525263004221444),(362,307032101584110996091390001156),(367,139101912670395),(377,23019380823),(378,210015244501023),(380,16711868585),(381,14094708658021329158175),(385,17047216314),(386,1153060607727730907),(387,576947161807529617883995259038),(389,59379131383858),(400,15827675751098868072515),(402,3791242392715865111832347824879312316426928132),(406,1468229558850871362),(408,14228750533),(412,1468220762757849154),(413,1148549312122773662),(417,126458200178887),(418,119309629538468),(423,9298276034508115968060),(424,128658297020563),(439,117110606168211),(451,15385070990219155161156),(452,1712331),(453,8191345281054807646380),(460,140754468692181),(462,71335294317890093301997764),(466,1071983720075550889),(473,113261375897751),(474,175925887459369),(475,1044957723593662600),(482,1720501515855061054),(486,14027440332),(494,229254281846834),(496,123313754401981196552126482),(501,102765483870793504295370820),(504,8120844338),(509,67103500542409780936261790),(520,25636626523),(528,14765711573),(547,112162736734356),(548,8523669545),(550,121510733455532),(552,208922914275453),(559,572025879535648830),(568,139104060407995),(575,4685936913318104653894),(590,23623090193),(609,1058450378654703779),(630,3547447),(631,563010433741979690),(636,8781713157804248031390),(643,195720251088973),(648,572016533485109289),(649,195721459048525),(650,25502392365),(653,1603410124566347844),(654,9777125665127778091014),(671,2555858464789129534723152861593606),(679,918838790138994836),(680,71939609680759268480106642),(683,9408902456310104449197),(685,69826371182633),(686,423386199232135218),(694,28991701042),(702,3080313),(706,972878685051977864),(707,24764194924),(708,1720444884026613847),(721,139104127639708),(731,4685968450061173481513),(733,4685968442363786780722),(736,995400533492850834),(745,14351864145614343290884),(746,563008782998323268),(747,14499438098204019703812),(748,14499483139698522718212),(749,14647012050793696116740),(750,14794586003383372529668),(751,14942159955973048942596),(752,14794631044877875544068),(753,15089787958356128956422),(754,1024068),(755,572015983461122086),(756,68726859595856),(757,3514709),(758,3547457),(759,3514721),(762,3252489),(763,14351918195407746891782),(764,9408956492909703970936),(765,14610163604140780027908),(766,124824616366432827151122451),(767,14942204997467551956996),(768,119860459299015),(769,140754468700347),(770,1153060608667164877),(771,1925283),(772,20770769650273719131777556246398287876),(773,22817710085),(774,126034501461787381667807268),(775,28454830130),(776,28253503538),(778,3219733),(779,3252501),(781,3350805),(782,3186967),(784,3252503),(785,3186971),(786,3219739),(789,28723265586),(790,3514711),(791,3514715),(793,1769938845497073698),(794,3252517),(796,3350821),(798,792357796656316149263606677545),(800,3449129),(801,3481897),(802,3547433),(803,3186987),(804,8560329682881567023240),(806,17614096474918247351157474233877225490),(808,3350827),(809,3547451),(810,3383643),(811,96723400612524579241836600),(813,3449143),(816,544969643530698774),(817,3383611),(818,3416379),(820,3416411),(821,544983389372465174),(822,10872832017),(827,128656485163167),(828,27985068082),(829,3219787),(831,3219781),(833,3187015),(835,1153061708111864030),(836,3318087),(838,3187019),(839,1825610005947136752539713860313122),(841,14315164335341316472836),(843,119857640259674),(844,102265454215226),(846,1333096278779019300),(847,3449173),(848,1144052858179518559),(849,27918278712),(850,113262516822174),(852,25233924137),(853,3800421137436423536662),(854,92369849565224),(855,126459005124710),(856,128653733281898),(859,15771885714),(861,136350314676344),(866,127008492937429),(867,138549337931900),(870,227054990303291),(871,3449189),(872,1121499673255026852),(873,1117021364811366468),(875,3023207),(877,53170762860096022305413001884616146948),(878,116559105376340),(880,3383659),(881,3416427),(883,3481963),(885,486440442171621408),(886,195720317820963),(890,195720317870121),(891,1333210632149139497),(894,1396148323836379174),(895,170428262187046),(896,463903750927810601),(897,1071985919098699949),(898,270248416456818729),(899,828760199246659732),(900,1825610005947136739023415943413764),(903,170431215001641),(904,1032550203062307902871061282857),(908,27985068091),(909,14899929238),(911,8634112172069384872022),(912,1144052860462088312),(917,837767947586076827),(918,1148531167496462499),(924,846777896559509652),(925,856739739813442738857416294421),(926,4685968447312394436646),(927,199020128329770),(928,12617973923),(930,188022595969046),(932,119989023854011543407607812),(934,68726725165106),(936,1724175665335251888982071854546948),(938,113812272791710),(940,9408897926320587399322),(942,1144036915261227154),(944,1540300897656692758),(946,1044943978355556433),(948,139654017310878),(949,17613853160288775911932482322849480708),(950,27985281092),(951,139652943757487),(952,1144045712428490966),(954,13209012797536503578694),(956,210015244501051),(958,58487938583891825593881201907446448132),(960,9372081023008212631710),(962,1630362445917511754),(964,109417158675082149861621834),(966,1144042956669296749),(968,103366039773332),(970,118761685532818),(972,8781708649255677542556),(974,195721459228708),(976,11073953900),(978,23019012146),(980,15772475579),(982,981897980142665818),(984,193521361756192),(986,12987949039699693600800),(988,170428262187030),(990,1148538315932745751),(992,986391685037899923),(1038,103366039732281),(1039,14497259716),(1040,544983389372350514),(1041,117110606282916),(1042,8597155634078012407958),(1043,14462598659850004201478),(1044,1582191371073917402547305542893572),(1045,255039224581416696507137130500),(1046,71032767724088454567911571),(1047,210015244632123),(1048,1148538865957069002),(1049,1148547112361484495),(1050,139103053766828),(1051,3137657),(1052,12617996332616565530703),(1053,23892107372),(1054,23892697253),(1055,3383607),(1056,5152316418058945409741850786095278),(1057,1541626551262151142884897198227460),(1058,202317387923497),(1059,196819762864166),(1060,1582216129875072045039775274549252),(1061,139103053717676),(1062,8120729636),(1063,1071985916682657955),(1064,113261375971486),(1065,1153060608599883932),(1066,15772475570),(1067,11437445230550160130089),(1068,3481957),(1069,999920078253678739),(1070,1148548761293119647),(1071,186926976639058),(1072,3481959),(1073,2941239),(1074,255041945107354289329886330884),(1075,16913350765),(1076,9334908288042316177562),(1077,1053944575909773375),(1078,140754468577483),(1079,13245014472893621649444),(1080,1067474072664383642),(1081,186926976655445),(1082,131404995747998),(1083,3121515),(1084,1630371791967707210),(1085,199018987479082),(1086,1071985917487964323),(1087,139100973129882),(1088,1342104578082299938),(1089,1878053277254696983),(1090,3383655),(1091,210474893512765293103008497668),(1092,118211795796118),(1093,186923084324869),(1094,1540287703517159503),(1095,3252551),(1096,212949263430302813884499755014),(1097,1040455773166313638),(1098,9445872506202220093627),(1099,8781713157805590405283),(1100,13209409044479287640143),(1101,1148544913002635438),(1102,544996034964029478),(1103,193520154107984),(1104,3088681),(1105,1148538315932745878),(1106,3088753),(1107,3088743),(1108,66527836299334),(1109,3383679),(1110,3137913),(1111,572023680042254392),(1112,14765695123),(1113,3416405),(1114,2924885),(1115,572017633063993403),(1116,1044962122310475815),(1117,202326044966953),(1118,210015244476478),(1119,3416445),(1120,8389599292),(1121,1058466323385409690),(1122,25502392379),(1123,186922815889413),(1124,6862990526324183097490),(1125,136900540366998),(1126,23891779620),(1127,104466222637210),(1128,210015244378174),(1129,16711876777),(1130,2097401),(1131,3088705),(1132,28253823017),(1133,71939757146614470708412578),(1134,9445872513348911407290),(1135,3416421),(1136,210030344265807),(1137,1148557009912447198),(1138,2891897),(1139,15906717853),(1140,1414200106009714714),(1141,11476992165),(1142,1153061707843354831),(1143,1153061707843297487),(1144,851281496589574292),(1145,210015244443710),(1146,196821105041446),(1147,196821105041478),(1148,4612172455021604470804),(1149,17181909161),(1150,2916357),(1151,13577938637723626487916),(1152,1720444883556876367),(1153,544982288719872020),(1154,3113085),(1155,2892117),(1156,1071985919501590726),(1157,8191340770858446053538),(1158,190221619224602),(1159,106397278542245781333016608),(1160,1153061707239186583),(1161,25502392380),(1162,2040040),(1163,3383639),(1164,3449175),(1165,25636626526),(1166,25636626519),(1167,17181909224),(1168,69827377741883),(1169,25703719020),(1170,17181909208),(1171,25636626542),(1172,66526158405700),(1173,210015244443707),(1174,945879890288464348213743673400),(1175,1616862092395864126),(1176,3121521),(1177,544982289659494420),(1178,2924665),(1179,15503909014),(1180,8781695141208057561246),(1181,626464763342033320286784798878),(1182,14832795845),(1183,14228742341),(1184,57491281268285435705404506314727538692),(1185,3121273),(1186,1053931383045464185),(1187,9371999958213577736318),(1188,138555109081156),(1189,207263646760980),(1190,25502392427),(1191,27985420395),(1192,1024121),(1193,14315015698961427202052),(1194,981901272838471763),(1195,175925618933791),(1196,8670956106328527184019),(1197,139104060408012),(1198,140203706269759),(1199,1441182670104338464),(1200,117109935120548),(1201,1441185969377484837),(1202,8781695141206178521257),(1203,23891632196),(1204,175930249535529),(1205,68726859202608),(1206,117571246064808974679588868),(1207,145655974592827369775372087065332959723524),(1208,196819964190755),(1209,972886380290646085),(1210,24482445145825900224364548),(1211,1333096278779019272),(1212,229254013558852),(1213,96722551828105056888487968),(1214,6490571636381631336493312626442244),(1215,138550948364351),(1216,1058466322579955899),(1217,1396185707433099302),(1218,210015244607575),(1219,1612358492768493638),(1220,196819964190761),(1221,196819762864169),(1222,25703579684),(1223,8781713157803979694253),(1224,210015244476475),(1225,8634076146023695745178),(1226,576947161807529618982970015902),(1227,66527701696548),(1228,1148548761561784510),(1229,8121057316),(1230,954855486892179495),(1231,186922815889428),(1232,140754200363177),(1233,140754602934383),(1234,210015244607582),(1235,186922815889476),(1236,202317522370601),(1237,13208904702349353533526),(1238,1540278906820091974),(1239,8781690634858308944030),(1240,69827109437531),(1241,3088727),(1242,25502916733),(1243,27716632626),(1244,25569517662),(1245,1071986469458731210),(1246,544982289659396116),(1247,3449191),(1248,3137895),(1249,1720444883825385566),(1250,1148547113099706558),(1251,25301082206),(1252,1004406083547381919),(1253,195728707903685),(1254,1139530016428015780),(1255,1396149973305196582),(1256,17181909207),(1257,8707921659766834151599),(1258,2892073),(1259,27985420396),(1260,572013783833788466),(1261,193521496465502),(1262,579413369298807706251911594146),(1263,196819762864198),(1264,1035941175671111782),(1265,3121511),(1266,3416189),(1267,15975132595802635272200),(1268,1144052860529082552),(1269,828755250907365524),(1270,8389599288),(1271,178126521458757),(1272,128657088421972),(1273,1540282755446251587),(1274,8670825501939333480623),(1275,140754200363221),(1276,1071985919501590743),(1277,3121495),(1278,1540300897656692806),(1279,1071985919434211494),(1280,76473339803783100890841307),(1281,139100973129898),(1282,1851579),(1283,70730351788226115544768659),(1284,25636626463),(1285,23892107332),(1286,4058747618660606165062),(1287,1396176911138701359),(1288,14610172612439680614406),(1289,421967250557172199599835668073178181189636),(1290,1851539),(1291,9335110951675620638893),(1292,1144053410217820348),(1293,3481969),(1294,1144042956669263940),(1295,972878685924491412),(1296,16711999672),(1297,3023169),(1298,102266259726501),(1299,1720501513976012894),(1300,102266125508775),(1301,71032583247640517277892755),(1302,107605171330657843182632964),(1303,1053937981793312933),(1304,8634067138823836876949),(1305,139652608213087),(1306,981902380738797652),(1307,1711506411228708950),(1308,186922681647181),(1309,3763473600043745951748),(1310,25703366706),(1311,421968579764885573702909693880184774721542),(1312,562164749229097569010649193682298346717188),(1313,56628875845673),(1314,15121510078609214046209153087049875460),(1315,25703366715),(1316,19948530528350729278636036),(1317,1396185707433099286),(1318,1396149973305073702),(1319,995415378645057725),(1320,202317522141225),(1321,15121652085187000624538223610226065412),(1322,2679109),(1323,1441185969646010409),(1324,23624032350),(1325,2089281327771039405301756061679620),(1326,11031450212346624000004),(1327,569483248557709473859642834972),(1328,14351949740946371952644),(1329,138553297895597),(1330,24696963149),(1331,1117005968963780728),(1332,23623090205),(1333,231453036814386),(1334,1540282755446382614),(1335,1071986469458256035),(1336,231452902449202),(1337,17181909223),(1338,1071986469458731178),(1339,11585406543835483824178),(1340,1333096278779002897),(1341,1117021358972141679),(1342,1144031967324389459),(1343,14462675240287337824262),(1344,1396185707432951830),(1345,1540300897388240918),(1346,3791291394540425290104393029911012724640366596),(1347,481941790480973874),(1348,15384863813639971684378),(1349,139654620708927),(1350,927837192025522216),(1351,140754200207544),(1352,1270064574820999191),(1353,1035944471051493460),(1354,8154433759264740901000),(1355,27985420347),(1356,195721458720809),(1357,199018987479114),(1358,120960977551519),(1359,12765570287405265018909),(1360,23623090253),(1361,8338730055520220397731),(1362,9482765994899462119626),(1363,1765458338164301890),(1364,1540282755446382662),(1365,981901827359596693),(1366,66527634686008),(1367,9445872506752915431611),(1368,1252047977422446613),(1369,1153061708313092311),(1370,2892097),(1371,1612349146650714147),(1372,126045163792461872479911940),(1373,202315508850736),(1374,9408839380075791401135),(1375,186923084324884),(1376,11584834534455803854867),(1377,208915598377005),(1378,2089303612203088261587729672962052),(1379,210015244607550),(1380,188022327492615),(1381,24696963089),(1382,23891640325),(1383,138554169565252),(1384,69826169782340),(1385,1720503715952058462),(1386,954855485818429480),(1387,22884794418),(1388,14056698240332883968026),(1389,1715923141182242890),(1390,1558297154224300058),(1391,93701049016884614824083494),(1392,1396146674166259734),(1393,188186834760201105790816354310),(1394,188180185631299740482142339076),(1395,544996035299770424),(1396,68726389432361),(1397,855786745484386458),(1398,20871528498),(1399,369327608795906070),(1400,8781695141208057569449),(1401,102265051635863),(1402,97867541938237),(1403,117110606332082),(1404,136903493386418),(1405,140754468823260),(1406,1720444883825385534),(1407,186922681647171),(1408,105015844126875),(1409,70124745022643199228035208),(1410,17114833145),(1411,1153061708111863998),(1412,140754200232105),(1413,208915598770235),(1414,139100771614868),(1415,27717001326),(1416,1396185707231723558),(1417,68727597793340),(1418,275402814367532537542466506478242976436925906087362564),(1419,23623090207),(1420,1896085267950510102),(1421,25502392349),(1422,188022595969094),(1423,1139541013624537234),(1424,1135020367473262716),(1425,7969921293529239814280),(1426,1540278906820091926),(1427,1148547113099509926),(1428,117110606356664),(1429,119687751800943102725849094),(1430,56826586140753354236536873405254860804),(1431,9408911463508352557202),(1432,9408888936716001861791),(1433,544996035299573801),(1434,3137883),(1435,227056533954630),(1436,1148547112495464623),(1437,1076488969238724799),(1438,13691756731),(1439,112162736898212),(1440,14765719765),(1441,186922681393172),(1442,990912328102273171),(1443,1153061708111732943),(1444,17115717207660793917627839853122076676),(1445,5172638445672604840130561298382916),(1446,999920078253432979),(1447,8191340768108593004690),(1448,105015844126871),(1449,563009332888379442),(1450,128657693196491),(1451,128108004565142),(1452,8634040113377043226730),(1453,544983389372375096),(1454,25301065787),(1455,1441220604396503085),(1456,1315107718994124837),(1457,999920078253711519),(1458,122060220833999),(1459,2089303612203088261583881382264836),(1460,4685959442312767201359),(1461,1148544913472209071),(1462,140754468823259),(1463,170432825466915),(1464,71939794188730202729169068),(1465,421970241644703555866608625085242981531652),(1466,421970241644703555866608611574444099420164),(1467,927843789497942074),(1468,76473302905775407435628702),(1469,572013783833624614),(1470,121508518387863),(1471,631421661544606689548570247354),(1472,76473229060259465408258235),(1473,9335124487216131555484),(1474,8744752106866795282580),(1475,1135028614817333413),(1476,9298154425777735008434),(1477,68727597391928),(1478,8389599291),(1479,1067456477726613652),(1480,9445872488607147991188),(1481,1117019716415799416),(1482,65798368007487139863547262943834980356),(1483,118761551306909),(1484,14430150852),(1485,8781695141206715383966),(1486,539799590273130441112164728978),(1487,1153061707843092655),(1488,1121499673255026851),(1489,140754468831445),(1490,9335110969269954240684),(1491,544985588395606036),(1492,1144017670452183166),(1493,1148549312122437783),(1494,127008827957394),(1495,1148547112495603902),(1496,963883581633183830),(1497,71939609635728220008792219),(1498,1144027566728003710),(1499,12064512921968861904900),(1500,8560244127685068505224),(1501,1441218405373280297),(1502,1139528917520416937),(1503,1022656043621925392297821782020),(1504,9371981919624604139580),(1505,1745092),(1506,421967250374600801396880577554948905107460),(1507,3137899),(1508,1892515),(1509,103366039773348),(1510,9150639005131887558712),(1511,1135035757280305188),(1512,1711506411228061782),(1513,963886880972759098),(1514,1603420021513486404),(1515,14094267337698205089876),(1516,229265087742020),(1517,7220837423361601242986404535992324),(1518,1157562009069781155),(1519,102265185853589),(1520,112161260331164),(1521,15772434591),(1522,76776087758510871333372030),(1523,1062978719843868847),(1524,1837514832556367938),(1525,14497276083),(1526,1603421121025130564),(1527,1135024768069632083),(1528,71939794188739549450199195),(1529,1148538315999994054),(1530,8707921672961711890605),(1531,801735852904710292),(1532,972895730300895381),(1533,423386199232135227),(1534,1148556460089524414),(1535,25300926532),(1536,9408879933363896836265),(1537,15772475551),(1538,93700237486280253547135032),(1539,1144050659156230239),(1540,120407396180123),(1541,1035930177400258623),(1542,139650460008511),(1543,8191345281054069194903),(1544,12175278980096028401733),(1545,1720503712999268446),(1546,1657393389731930160),(1547,136901815582884),(1548,1613949),(1549,94003280755515051796291625),(1550,9298280501824128344123),(1551,23622975517),(1552,1135033561209888892),(1553,1144052859253571730),(1554,24025817095),(1555,2883601),(1556,1612349146651041871),(1557,175926021652497),(1558,10921661472727227506724),(1559,9298158932676165722259),(1560,1711470123855003773),(1561,1802453),(1562,1135024762365206614),(1563,1135023662853578836),(1564,8458019846063391011268019555008516),(1565,767586904288320802571554373688),(1566,139100771663935)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475784,get4 s2475784 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475784 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba61fc38d0895 0x202a620c2ff185e 0x1b343fd4c438e1e 0xfea366c7e10fde) (w 0x53c2e44307860e 0x2d5c579899287f7 0x2a8e1308aa29327 0x143c4cd81ff0ac5)) (q (w 0x54c0724c4581e2 0xb9206ac0d50292 0x2dd20a9c799041a 0x2dfc1d9420d84aa) (w 0x8fc5988b5710ea 0x21d619a886485cb 0x2dd62e885c301d5 0x832623c41d17e5))) (q (q (w 0x1fec624c337066a 0x20fc25c8333188e 0x1d8c389870b10c2 0x15d440687bb0f26) (w 0x1f840758b750a46 0xb942e34c4792a2 0x11bc622882685cb 0xcdc19a886514da)) (q (w 0x69417287fb079e 0x12ec25c825512e2 0x245c054852314ca 0x1c2c38b8a1b10c2) (w 0x311c3f785750e26 0x1e4c3dd880d0fc2 0x174407589510ec6 0x31164f184ba85cb)))) (q (q (q (w 0x1c2623c3750e05 0x11120f2c4f903ca 0x29c135844b071a 0x9ae1e08b7e814f) (w 0x7a622581e91811 0xe3603b80750aa5 0x1f320e6c1cd06f1 0x168c5f84b7f94a2)) (q (w 0xc1c22180ff06e6 0xc02625c44f088a 0x63c2e4821b8436 0x98c05a827a989b) (w 0x63c5378c4d00de 0x3ac41a859d0b42 0x6a45514c4d96da 0x3fc0808b1f0016))) (q (q (w 0x256c2d184e709d2 0x1114419844306e6 0x20843eb40ff989a 0x13a617481a98faa) (w 0x3fe07580ff05c9 0x1932551c02f16ad 0xc3c188821f0262 0xf241d684968263)) (q (w 0x68c0d284b9150a 0x227445988610bde 0xa5c38687130e2a 0x1f545bb8575025e) (w 0x1d1c3bb87db0f3e 0x34c1d9464d8a46 0x7a2069cb571546 0x1b72551cbe309d6))))) (q (q (q (q (w 0x2a8c0048bb11042 0x34c14b82550c0e 0x7e428c86070c9a 0x151c172844f106a) (w 0x193607580ff0a92 0x110c1b984e512b5 0x3fe07f82e50c9a 0x16a272c3730885)) (q (w 0x3fc26b411f823e 0x19362928a9a81ff 0x277a598cb311331 0x1dc3aa4c4f866e) (w 0x1e8c50987e48eab 0x16aa628c7e90ef6 0x2cc4579899511ce 0x86a629c44516ae))) (q (q (w 0x170c4cc8b310b3a 0x11bc204421b906a 0x211c44c8a8510ca 0xca429289710286) (w 0x1f743eb8bd309fe 0x1ddc3ed879f0faa 0x218438688b30032 0x15d438589170e26)) (q (w 0x1f946278c50950b 0x68c4434b318fd2 0x1fd43bf82890096 0x19e418e8b31079e) (w 0x2184386801909d2 0x15d4385883f0e26 0x13a65428b5904aa 0x2cc63ea8bd307d1)))) (q (q (q (w 0x1fd2627c64d0fd1 0x313c1e7864d8c9a 0x112c1b08b590cf2 0x94c13185c90b82) (w 0x1b8c274829304ea 0x86c36985750e1a 0x113c0dd80ff01d6 0x20d4170818f03f2)) (q (w 0x1fd22e0c4d705ca 0x7f426f4c518a4a 0x12c2928297150a 0x1f6c3ee84ff12ce) (w 0x15d438686e311be 0x19345ad8c4e83fb 0x15d438686e316b2 0x30cc0fec29703fa))) (q (q (w 0x17042218c5306c2 0x137e07f82e501d6 0x2d5c579805706f1 0x264e13589928b83) (w 0x264c369829709d1 0x20d4229845503f2 0x6ec17280eb089e 0xb9607f84df09ae)) (q (w 0xef42e0830703f9 0xb94222844306c2 0x3fe07f84df071a 0x7f6404870f0f99) (w 0x1f0a172c3bd06f1 0x14c44b544df9352 0x29ac3fc44e9848a 0xc7404f8a5c950b)))))) (q (q (q (q (q (w 0xaa4308816703c2 0x1d7c12a82e90556 0xba456c409f8f1e 0x297612a82cb1616) (w 0x2b665ba8c4d09ad 0x265454286670555 0x17245b185ab058a 0x3a462587ed09ce)) (q (w 0x3ac5ba82e904aa 0x299a4cac0ff0fbe 0x9ea0f2cbf103ca 0x1aec08e82610316) (w 0x7942d1859f0202 0x135c07f8305132a 0xdcc5ba84451066 0x7960758ad90886))) (q (q (w 0x1a54182c6390311 0xe0c1d0868e8b3f 0x77446685610f0a 0x9243678a1b0dce) (w 0x1c8c392834f09de 0x205c58582cb12d6 0x204427f880b0a4a 0x1a3e37086ee869f)) (q (w 0x7540ee859f0959 0x21ec2b086cb0746 0x1bcc4db8a870f0a 0x2a141e7832b0dca) (w 0x86c12a87f90da6 0x1fb40fc82e1031e 0x202c292844f106a 0x7941a7881109fe)))) (q (q (q (w 0x3fc3ef84d70376 0x284a10dc0eb0862 0x95419a82ab061a 0xf2462987f913be) (w 0x194c37885610ac6 0x1ba4371865b137e 0x3a41b087850dca 0x1d7c10d84450886)) (q (w 0x202c29287b70f1e 0xd3c4ae881109fe 0x10c426b81bb03ca 0x79607580ff0fbe) (w 0x198c466809f0955 0x1c8c38e84e90d9e 0x205c2858b0b0596 0x3fc26c880b0fbe))) (q (q (w 0x86e6048444813f 0x86c41a859d1545 0x151c5338b6d0c0e 0x3fc0f280eb0a92) (w 0x18e45b0409f813e 0x75425d84ad0d2a 0x1e1419b86d910b2 0xcac54386790c1e)) (q (w 0x2a1436983cf0dca 0x7e44c982550ff2 0x20d422984550fda 0x794291880b089e) (w 0x6ec1a7881109fe 0x10c407f87df09ae 0x2a12075c0eb013e 0x1e1437285c104aa))))) (q (q (q (q (w 0xc1c1b083bd0fda 0x202c07584450886 0x204427f81e5071a 0x27e07f809f0fbe) (w 0x3ae2218b7d0895 0x170c2e3826b1675 0x2194078882681ff 0x12ec4b88337034a)) (q (w 0x218419583290972 0xf3c307856d0616 0x14dc3fb40f184aa 0xbdc3ea41e58ffa) (w 0x9ae0ce8a808437 0x38a183cad50f8d 0x38e05e82a1085a 0x1842186cae90f89))) (q (q (w 0x1f1a1a7c3cf04aa 0x196c1a78c05052a 0xc342858b0b0e46 0x22644ab8826869f) (w 0x26fc0a185ed0bae 0x1ca419482591232 0x17945a987230e4a 0xb4c4ba43bd8b26)) (q (w 0x211448985150a62 0x1bcc39189571352 0x14de14a824b0ce6 0x1b3c46681830779) (w 0x170612582950a6e 0x1f545e987770a16 0x1d1c3cf87d70f86 0xd3e04f84d5069e)))) (q (q (q (w 0xd3c3f08c1d013d 0x1f8a1a7c09f09aa 0x1b5c4c446398446 0x942374c9a90dc3) (w 0x13c4181824102e6 0x34c0da80a309d6 0x2d5c303857101d6 0x108c209833d17d6)) (q (w 0x88c5f240d3813e 0x27c26a834f01a6 0x28e051870682e7 0x28c25281cd17b9) (w 0xcf448885710b06 0x2d5c2098beb01d6 0x27c26a809f0846 0x5ce1a781730147))) (q (q (w 0x12e436f84ed04d5 0x2d5c20980c10666 0x1f8404f87d10846 0xd3c051881b0a5a) (w 0x5ce04f84d502e6 0x2e40dac6071845 0x73604f842907f2 0x86410b836f0369)) (q (w 0x734055832f0a42 0x72c2928814836b 0x9061118c20839b 0x6d60b981b517ca) (w 0x94601980731645 0x9ae5e1835301c5 0x171c2e187551675 0x6d4051826a8607))))))) (q (q (q (q (q (q (w 0x27c26a8173013e 0x5ce1cd85208147 0x1f2a0dac52d1035 0x164c39485ed12d2) (w 0x28c406850b0fb6 0x492051c09f09aa 0x262461585d9075e 0x23f447a8c250eea)) (q (w 0x237c43085ef0ce6 0x197432f865b0592 0x290c14a82e90cb2 0x143c286819d0e1e) (w 0x14b4523882e84d7 0x16da183c7d3060e 0x21121a7c52d08da 0x286c0a1867312fa))) (q (q (w 0xb1c164865d0cb6 0x1e5c5e0870f052a 0x1124275c24b0ece 0x1f0a135c30704d6) (w 0x9ac3f184f18892 0x14422c1c0d304d7 0x13fc4d4451189fe 0x15c2298c0e8b6f)) (q (w 0x3ac20983b906f2 0x160c1358b570846 0x256a135c09f0146 0x1394002439d873a) (w 0xf141e78a3c8773 0x20221e2c80f0fea 0xbdc1e280d30a22 0x1fa440787cb04aa)))) (q (q (q (w 0x27c26a826b0fb6 0x9ae56b83e681a7 0x20d400282170b4d 0x2db418143c588a6) (w 0x28c04f80d30b96 0x2ac2d18a3081a7 0xfdc22283f5023a 0x34c46e844f0b02)) (q (w 0x1c3a04fc09f0146 0xd52051c25515da 0x1fc2069c333078e 0xa842c74303986e) (w 0xfde3aa85c886ab 0x3f2272c3db12d9 0x21d425d45838c46 0x20ce04f89148eeb))) (q (q (w 0x270a43ac42306a9 0x69425d48dd88da 0xdb24b5c53912bb 0x18b4190840708d6) (w 0xdb629788268643 0x68629881a10975 0xc5a4b6c46f162d 0x15a24bec0810106)) (q (w 0x7fc102895f092a 0x257e24a8314840b 0x254c41381a10ba5 0x86402449938bb2) (w 0x7561bf81d48093 0xfd21bfc37f1821 0x9845d043f5889e 0x73625a81cc932b))))) (q (q (q (q (w 0x2de2509c549165d 0xfcc5184a3d8016 0x153e02c854e9463 0x5da540c0591721) (w 0x15bc0f341778946 0x5e00b888683cf 0x11fa443cacd1459 0xb4128447f866e)) (q (w 0x40e081805a84a3 0x2f12516cacd1629 0x2a8e14580c9018e 0x13ec5f3838f0c01) (w 0x1a9426689af046e 0x2c1c47785c3091a 0x18062a08ab30942 0x2ef2559c3d10871))) (q (q (w 0x99c0f34ad5853a 0x2b5e14d8b3283cf 0x18f229bc50b0a6d 0xcd42ae463d852a) (w 0xe541e64ad987b2 0x2c5600586dc872b 0x124c0aa814b1195 0x10bc01c84d5076e)) (q (w 0x5560048b148297 0xda21dbc6390fc1 0x234a31cca9b0a0e 0xc3618688cb885e) (w 0x247c37484d50f89 0x2db43f5852509fe 0xc3618687ef0b96 0x11845bd814b1339)))) (q (q (q (w 0x20cc18687f105d6 0x247e5238778861b 0x291e4db871d1189 0x1f1a58ac3cf04aa) (w 0x232c58a8ae995d2 0x1bdc4ab851c962b 0x218431686731132 0x197432f865b0c86)) (q (w 0x1476125870f052a 0x87428e88cb0fa1 0x1eec3c98b21079e 0x292228ecb150ff6) (w 0x27cc12e825b14d2 0x231c4d3899f1592 0x1a7c48c86110bde 0xf3c46287230e4e))) (q (q (w 0x1224243851c8cbf 0x2194423451d9066 0x1476582851c962b 0x20cc0a5824103e9) (w 0x14740a541f58a3a 0x156a120c833061a 0x2802591c947039a 0xd3c27548419082)) (q (w 0x1c1c05a875c869f 0x13f4420856f094a 0xc1c59182a1069e 0x14740fa87710ede) (w 0x7d61208833061a 0x196c387814b0f8d 0x7d43fe891b0e62 0xc3428e883308c2)))))) (q (q (q (q (q (w 0x7d658c87308297 0x101c0c1809116cd 0x24644668b3114da 0x1f8429b86cf0d3e) (w 0x1e7c3a38bd30eee 0x1ba2120c7d50fae 0x2db43ee852509fe 0x232c3e182410b96)) (q (w 0x121c2448b77043a 0x12ea120c83308c2 0xcdc3ba430790ca 0x24644df8a83080e) (w 0x14b417885b90e62 0x20cc23082410fc6 0x1f543cf874717a6 0x20320a5c14b0fae))) (q (q (w 0x11843fa865f160a 0x9063f487db1066 0xf3c120891f101d 0x52c3f487f50fb6) (w 0x209a0a5c83308c2 0x96c19485d709d2 0x1a7c54289a704ba 0x2314235846f0e46)) (q (w 0x1edc3af82cb0cbe 0x1f7c3fc880b0f1e 0x2b12120c14b0fda 0x143c29884ad030a) (w 0x31c43289930976 0x28e45368a690192 0x17bc42c8861066e 0x2b642ae85eb0c5a)))) (q (q (q (w 0xf3c12a862b0c1e 0x9761dc827684b7 0x1edc3af825b0ff1 0x1fb43ef880b0f1e) (w 0x764078425b8296 0x3c629284ff10f6 0x2db413b85a104b9 0x98c13086ba84bb)) (q (w 0x3c4408885f04ba 0x1b9c62187cf053a 0x15b430785eb09da 0x1edc3af82550c56) (w 0xf3c3ef880b0f1e 0x1fe412d846f08c2 0x52c3f68241102e 0x20d42ce855681e3))) (q (q (w 0xcd401b414b8876 0x882120c4b914ca 0xae427b422185fa 0x112c531817304b7) (w 0x741ba85471062 0x1224620425d890e 0xc36084810d0573 0x284c133810b0eb1)) (q (w 0xd3e17f830c84cf 0xee612e82671642 0x1aaa275c8950b49 0x147601580270052) (w 0x176229bc2450ac5 0xbfc2e34557983e 0xcd425c465f8912 0x7de57581f68d57))))) (q (q (q (q (w 0x136a0a3c14709f5 0x11bc2f1869503aa 0x10fc15f475988d6 0x262c36b89a8857f) (w 0x20543e9878d039a 0x23e4406443f9036 0x11c428b81028daf 0x5cc4384103906a)) (q (w 0x281407841738a42 0x308440d475d8ae6 0xc0e18187e88edf 0x285c038806f0611) (w 0x97c16d810312b2 0x64410a87c08207 0x173446a421591d6 0x1d7425281030ee3))) (q (q (w 0x2db23bac57301e2 0x13540e8478d8b96 0x1704356429f853e 0x1cb4186429f853e) (w 0xa7a2e0c2670016 0x19b403d8023079e 0x142c0aa89e1005a 0x170415c800910a2)) (q (w 0x99c3c683b904ba 0xa7e2b980f10eea 0x33605a80cd0159 0x112a1dcc0c914d9) (w 0x1ab6085882d1302 0x16e623681cb0b71 0x129e14f84a70eb9 0x203a3aec5cd11f5)))) (q (q (q (w 0x1c74455891d087e 0x219c3ae876f0b26 0xb9c4c685b8887f 0x305c0c081711406) (w 0xa7c12f847109fa 0x129c2b980f105b6 0x20d40c68c168b73 0x1f4c0e686e89083)) (q (w 0x11c42dc84fd101e 0x97c16d89951082 0x129c14f857301e2 0x253449889a8894f) (w 0xa7c253843e8b73 0x16a41e28c16887f 0x129e12f82db0b96 0x1f42420c2590bb5))) (q (q (w 0x1f4242fc5250dd2 0x1c8c2cd88131316 0xfa434d869f110a 0xd5a36bc6d7079e) (w 0xf340168331085e 0x64402c80730686 0x1b5c1628275042a 0x219c12f8707015e)) (q (w 0x15cc078843f094e 0x204a198c8cb053e 0xa84198485f90be 0x9e4367883a8663) (w 0x1b5c2cd80af0e46 0x22d41f446d790be 0x9dc0c080af119a 0xf3c36b82c504ea)))))))) (q (q (q (q (q (q (q (w 0x219c12f82a110be 0x25b42958b2a8daf 0x286c2f785db1352 0x2d4c392872704b2) (w 0x20340f6894d0652 0x1e1c3d788090f96 0xcc40b186d70eae 0x10fc2538867079e)) (q (w 0x232c14f857301e2 0x1f1429285b883db 0x7b43f487eb0fde 0x10fc25388671196) (w 0x7b614f857301e2 0xf9c12c82570e91 0x263214fc69f0c22 0xbc43688afd0302))) (q (q (w 0x97c16d84ff0e3e 0x1fdc3fe857301e2 0xcc60f687f50eea 0x1fec4a68b0f0e39) (w 0x1dd43fb81e50662 0x7960f687f50ffa 0xae62e082b91761 0x976133878d04ba)) (q (w 0x21ec1b481670b3d 0x23344d481b90f0a 0x1b3c50d86e70652 0x1c942f283cb0792) (w 0x1fec5e885e90e46 0x1fdc253886718a2 0x1f943fa81e504ba 0x15cc078843103da)))) (q (q (q (w 0x7b651788ea83cb 0x2d1212ec2bf17e9 0xafe2d082df06e6 0x13da198caaf09d5) (w 0x2cf416b837302e6 0x243b481f10f82 0x42c35688c3090a 0x15c40818c23025a)) (q (w 0x40e0f2825f0c0e 0x1e5415082db0e81 0x5ce2db87ca825b 0x261a096c12d03c9) (w 0x108c09641f1925e 0x40e08181e506a2 0x4b62258b550889 0x105a081c1030ee1))) (q (q (w 0xe7216bc33302b6 0x5c33c43518156 0x13fc43d84ad03b2 0xbe40f2439d8dc6) (w 0x129e2ad87c2887f 0x209216bc2d711ed 0x292c18a80c102b2 0x1f2c3ed82950496)) (q (w 0x26745bd459f9816 0x181c16b421b8436 0x76400b891e85af 0x21ec28884ad0dda) (w 0xac16b81fd09fe 0x86c17588f716f6 0x1b3c2cf852d094e 0x1b8c39889bf0cb6))))) (q (q (q (q (w 0x289c39b85ed0e5e 0x20cc23082a10b1e 0x794213843f0206 0x6045fc8ba883fb) (w 0x218425e81bf0666 0xb14303865d0c86 0x1c3c14a824b033a 0x203c3e98bc1128e)) (q (w 0x79421381fd0fc6 0xf32081c43f0206 0x7f61ae835b0722 0x106a15dc2bb0581) (w 0x2122017c033005e 0xb5e3ad878b0f66 0xd6e02b80550a41 0x217417f830d0719))) (q (q (w 0x22fc2cd885e861b 0x20221aec4b90db2 0xd743e5880d0b72 0x2af443382c505f2) (w 0x30bc291802f04ca 0xecc17e82671332 0xcf448885cb061a 0x108c5f984150666)) (q (w 0x79408184831066 0x30bc086806e8207 0x72c49341e58212 0xc3661a87f484cb) (w 0x13221aec3b70fb5 0x13121c8c4c70782 0x97211ec4c9047a 0x20d422a85a303d6)))) (q (q (q (w 0x1faa12ec45305be 0x2c01742df8a4e 0xc401984c8876f 0x136c5e385b28783) (w 0x129e52b87d2887f 0x21f2264cc3f140d 0x149c21f45118a86 0x14461ba8510887f)) (q (w 0x132608584c910b5 0x13120fbc1f70585 0xf321dfc3bf0786 0xbf45b543938726) (w 0x48e09181608787 0x40c262c2a11441 0x132c25085548b37 0xcc01880710782))) (q (q (w 0xf062a28af08063 0x12f2265c4291611 0x163a2a2c65d10c2 0x10b4150881f0156) (w 0x2d0405e82a1170a 0x1a9458140ab885a 0x2dda2aac7550602 0x24016459f85d2)) (q (w 0x121c1ba890a8b73 0x1a9636788cc8b83 0x4b2356c54b07ed 0xc420a7c5c9029e) (w 0x15c57946d182be 0xde60758379025a 0x14164088505102d 0x174236bc9451641)))))) (q (q (q (q (q (w 0x9bc2ba471f889e 0x1534054426f89fe 0x53e03b814e8e83 0xdbe10b821906dd) (w 0x3fa3a4cb8d1019 0xbbc41540ff8ba2 0xe361c683fa8ed3 0x17021fdc7490fb5)) (q (w 0x17062a3837510fa 0x2fda3a4c63516c1 0x13dc46d80b9144a 0x29bc03c837500e6) (w 0x1e361a78a668eeb 0x211c2b181ff16c1 0x128c03847c18a4a 0x125a412c571103f))) (q (q (w 0x128c26348338706 0x6b626981ad00e2 0x21264ad8005171d 0x2ac17e871f0b89) (w 0x1b5e00586d68e3f 0x237c45f859317a9 0x9e414985770e1a 0x28c40388261031a)) (q (w 0x219c2268bc30646 0x636619844f0e3e 0xc8c1498bd90d45 0x6341318bc31712) (w 0x636619844f0e3e 0x113c0c680090dad 0x63624484871866 0x2f0c351c323159d)))) (q (q (q (w 0x6360c685bd0732 0x21222dec44f1291 0x256c473851f0e56 0xc8c2de8c328a3f) (w 0x2ac0c685bd9786 0x136c43b8912831b 0xb9617280a88daf 0x15fa0f1c2fd03c5)) (q (w 0x13f410b881d17fe 0x63422784710716 0xcbc59e832304be 0xb94221438b9786) (w 0x111a172c32f0156 0x219c17283f30f42 0x6345e1832f0716 0xe2e2278c3285cb))) (q (q (w 0xb9605582e50b79 0x111422186770a3d 0x1a8c2deca31089e 0x2f0c0c682e5065e) (w 0xcbc2de89488cef 0xb9433b8bc30646 0x2a20c6c0ab031a 0x2d3a172c0ab0a92)) (q (w 0x2c822dec07706ea 0xd3c004467792a2 0x278c25e434f8b82 0x1c7e0248b8e8d47) (w 0xd3a2dec5c10b79 0x181c58f434f84ce 0x1c22e0c44f12b6 0x2d2c0c6872b8c0e))))) (q (q (q (q (w 0xc8c0c680ab0b82 0x12242438bc3065e 0x207622788b08b83 0x113421d871f131d) (w 0x2e400485491162 0x121c24485c104c6 0xfcc22240b9831a 0x86410b88c904f6)) (q (w 0x1c427c82610a42 0x16f403a82670a92 0x10ee0c6832f0716 0x2ac35b824f14cd) (w 0x6341c585bd0646 0x93e5e180b90876 0xb921b7c36f0a41 0x93c0c680b9103a))) (q (q (w 0x151c3ba844c85cb 0x3321c5c0091456 0xdbc172838b020e 0x93c131881d069e) (w 0x6345e1832f0172 0x33617f85c88173 0x41e41a843d10d1 0x29b20c6c4d312c9)) (q (w 0x1d7c35386d9162a 0x283419a83370f6e 0x2092127c525079e 0x17142e8887f0216) (w 0xb962a682fd04be 0x31c14486ed0005 0xd3e14b825505d2 0x77429483a909c1)))) (q (q (q (w 0x102420684e5065a 0x1c2c48b870d0dc6 0x19f4340834f0d06 0x259c41989f3006e) (w 0x1c3446f84b509fe 0x17bc3858917107e 0x1dec3a585750e2a 0x118424187e50faa)) (q (w 0x3144ba436f8172 0x1f0c5718845030e 0x259c2838329031a 0x31610e804b09fe) (w 0x31408bc1170ae9 0x286c46f854d14d2 0x231c38a85ef0e26 0xf3c564870d1166))) (q (q (w 0x245c5368aa90666 0x17bc24e85750e16 0xdbc2ba84610e2a 0x1bb400b438b85ca) (w 0x19e4144896315c6 0xa5c12a82e9000e 0x141c194801791be 0x237c28d84ff0096)) (q (w 0x17b4385883f0e1a 0x29a43bf85750e2e 0x12741b7838b0fae 0x11842ba87150bde) (w 0xed21b7c2e50906 0x6343e6819115ea 0x2b421e851f00b2 0x13342b7881f016a))))))) (q (q (q (q (q (q (w 0xba440982890326 0x6bc14b8b5d04aa 0x2aa453683330182 0xdbc3f587f70fba) (w 0x1c5c41f89170bda 0x122423085750e16 0xb942a680b90906 0x31c57187ce835f)) (q (w 0x29b453484ad031a 0x1b2c19988330652 0x1574185862d0bde 0x1e3c12a862b136e) (w 0x11841b7c3cf0f6e 0x13fc3f687f90a9a 0x120c17287df1022 0xc120d7c0b9035e))) (q (q (w 0x158c37686810492 0x149442382411352 0x1fa427f804b12ce 0x286c38688df0fd6) (w 0x9062ba871310c2 0x36c06c839506ad 0x41c58682750b56 0xbf412f848705b6)) (q (w 0x41e44c8b1481b7 0x6bc4a780db101a 0x1c6408387da85cb 0x604191832905ca) (w 0x218446f804b12ce 0x1c542f7849d0e26 0x1c3445988c7079e 0x9045368aa90666)))) (q (q (q (w 0x15d4385891708c2 0x36a083c1af0172 0x6144cd40db8302 0x31c4c98ac50a1e) (w 0x28e40c2c3350192 0x41c4048a691132 0x231c5548a6d1592 0x22cc10e8241079e)) (q (w 0x245c38988610e1a 0x1c542f7849d0e16 0x2e423081af0aea 0xce41248bb6820f) (w 0x13fc19483c90ac6 0x29a44ef826f14ca 0x1f943fb8c510a36 0x127408387f50e9e))) (q (q (w 0x237c50d88610bde 0x15d438687130e2a 0x120c0d780b908c2 0xa5c3b48aa2820f) (w 0x24ca172c3db0ad6 0x223c059832d13e6 0x2aa44138a110c2a 0x102406380c91592)) (q (w 0xf3c2ba870b122e 0x205c19180da860b 0x13fc4a684ab095a 0x3c412788bf11be) (w 0x20442928a0d0666 0x120c3fc87ed079e 0x41c230880b0172 0x36e05c859b035e))))) (q (q (q (q (w 0x28da083c20305a9 0x1c2c45f89171552 0x250c51b41af8e1a 0x29a44b68608849f) (w 0xd3c4198be88717 0x20fc38688df0956 0xf6420687150bde 0xd3e3858917080e)) (q (w 0x11841a784fd1401 0x1f943bd874b0942 0xe5605c87d50906 0x2c1c0a5854904ce) (w 0xa5c4e743db81b6 0x2c9c0c9843b85d2 0x2e0c22a839489cb 0x139419983db046e))) (q (q (w 0x15242ba870b107e 0x36c13387d50942 0x98c2a843958172 0x118455483330ae2) (w 0x12842a48489090e 0xf6e06d870b122e 0x255c272c2c712e9 0x92c5dd84fd0ad2)) (q (w 0x134c1a387c706a2 0x273c0c98b27098e 0x286c250829705d2 0x17b4385883f0e26) (w 0x120c3bf874f0e2e 0x52c1ed87d714d2 0x99c10e8461160e 0x17bc06d84830a92)))) (q (q (q (w 0x16fc5b643478e2a 0x15d41ca80db068e 0x64c52687ce868f 0xba41998b271802) (w 0x20fc3fc84a1080e 0x25d445d4351922e 0xa544ab82c71402 0x1e3c3af824b076a)) (q (w 0x128426983c0872b 0xe540a58b6c87b7 0x99c3ef8549043a 0xe541ed87ce872b) (w 0x1af4377866f14d2 0x1f7c250846106a2 0x120c3fc83cf04ce 0xd1c06d80b90fda))) (q (q (w 0x1fbc58587d4868f 0xd4638681af117e 0x101c16589fb0b29 0x1fb43ef8817079e) (w 0xccc1a885750ff2 0x8ec5f38b2709fa 0x11841a385d1160e 0x128405c848304ce)) (q (w 0xf64106434781b6 0x2b1459b84070a5e 0xa2c0d180c70192 0x1c2c41f8917139e) (w 0xba414b82550afe 0xd463bd87a30e96 0x1f943f483958faa 0xd1c078821d08c2)))))) (q (q (q (q (q (w 0x36c13384830172 0x2b1412b882087b3 0x102414b80c70192 0x1d1c3ed87d7080e) (w 0x20cc57243db97a6 0x147e25684ab12c6 0x12e428f814b0cad 0x273c53481a316da)) (q (w 0x1d3c14b82e90e1e 0x1c3446f8aa90fea 0x17b441f871310c2 0x17bc24e83db0e2e) (w 0x15d438589170e2a 0x87406d826701e2 0x148605c84610906 0xc141e483af15cd))) (q (q (w 0x2db40a58a0109fa 0x29a42a4821d052e 0x15d438a85ef08c2 0x1c3445988c71892) (w 0x17bc24e83db107e 0x15d438589170e2a 0x87406d826701e2 0xac05c84610906)) (q (w 0x280427e851e860b 0x273c0d18b6d0296 0x29a414b82e90e1e 0x152418287f50e9e) (w 0x17b441f870d11be 0x17bc24e83db0e2e 0x15d438589170e2a 0x87406d826701e2)))) (q (q (q (w 0x148405c84610906 0xa9a182c34707b2 0x16ac27b82c503ae 0x3a422081010b46) (w 0xba412a80b5015a 0x29b40608b6d0296 0x3c424e83db0a92 0x120c10e80db04ce)) (q (w 0x210a0a5c0b908c2 0x2f6c28f83190a1e 0x1bf40d184b714ca 0xa5c17482550e1e) (w 0x52c3fa874f14d2 0x237c04785210056 0x1c4c50d870d0cca 0xf6c38b85ed107e))) (q (q (w 0x245c38a85ef093a 0x99c07885750e16 0x1184241821d01b6 0x15bc25280710172) (w 0x36c1a383d9060a 0xc161ca87e48297 0x20cc4ba838b1585 0x29a44d3896d092e)) (q (w 0x127410688c70fc2 0x28dc19b8335118e 0x22fc41f85ef0056 0x1c2c38a81af1166) (w 0xfec18285750e1a 0xd1c078814b043a 0x118424180db04ce 0x61453640db8172))))) (q (q (q (q (w 0xf3c38988611132 0x15d438589171552 0x2e42cd80da8297 0x134c5718a8c81b7) (w 0x12c283896713e6 0x6be53680c71736 0x158c1e482491459 0x13fc283826f1352)) (q (w 0x19b401181af0a46 0x21440198b270d62 0x1c3446f80090016 0x29a441f87131436) (w 0x29b406487150bde 0xa5c2bc870b122e 0x2ec405c815508c2 0x6be24484870906))) (q (q (w 0x17e2182c4d306b1 0x12ea0d7c0db035e 0x28e40c283478a62 0x218438688b3079e) (w 0x32441585750e26 0x4540638337066a 0x267c5368aa90932 0x1c5445989170bde)) (q (w 0x6162ba870d0e16 0x6121c5ca5906b1 0x24336807b0046 0x278405c81550016) (w 0x2ec423085f9035e 0x122424380db0906 0x2e45398102830b 0xe2a0d7c1850b96)))) (q (q (q (w 0x1c9c19185ef099e 0x6bc590894d0baa 0x6140818b270d62 0x2c01683cf0066) (w 0x5545d888510012 0x120c243848901b6 0x1faa06dc0b908c2 0x61627e84ff14ea)) (q (w 0x6141a784030cf1 0x1c34385883f0516 0x9543bd874b0aee 0x220c1454185852e) (w 0x614386870b107e 0x1f5412a82970af2 0x15341e180b90fda 0x36c5b5823705ce))) (q (q (w 0x2e0c2ce8b4c830b 0xe2e25084f5035f 0x237c5ad80c50fb9 0x2b243898a1b0e1a) (w 0x1c542f78a69079e 0x245c554833314da 0x2c9c14b85790e16 0x231c554849d0666)) (q (w 0x1c5445989170bde 0xa5c2bc870d0e16 0xf3c2ae40c58a9a 0xe561e187df04aa) (w 0x2c9c40884ff06dd 0x3143ef83950666 0x2dac11d854d0786 0x1762062c18501b6))))))))) (q (q (q (q (q (q (q (q (w 0x143c4cd436f858e 0x22cc51c85d9040a 0x17b43898a1b0e1a 0xc3a102c5790e2e) (w 0x30ac0e385d9058e 0xc3c0fd82a6872b 0x81441342a7858e 0x231c564804f1856)) (q (w 0x1c5c45989170bda 0xa5c2bc870d0e16 0x816235846f079e 0x8121ecc04f0729) (w 0xf62220c2e7043a 0x1c5c45985ed1472 0x30b2241c3cf0e1a 0x984320817f0302))) (q (q (w 0x22cc51c83d90ce6 0x92c3c7875f079e 0x2aec1ca4487852a 0x1bc418a8051092a) (w 0x92c14a84870ce2 0x207c03881ad0f9e 0x8ec3af823705ce 0x28442fa88270a9a)) (q (w 0x11bc10e878f0f6e 0x27ac3e741ad88d6 0x28e41ec8293052a 0x26dc0b0869b0cde) (w 0x29c0968bdf0202 0x209c12a81ad0716 0x1d7c3c787b70fbe 0x314237846b0882)))) (q (q (q (w 0x8dc17385c3043a 0x1d41e18185079e 0x1e42a680db16d6 0x31612087ec814f) (w 0xcd419b82e51659 0x2e413380c48203 0xe245dc4161814e 0x172414e8554830b)) (q (w 0xba414b8c3b0072 0x3143858549107e 0x27c3f480750aea 0x29c0b087d501b6) (w 0x8320b0c0b90fda 0x1c2c430883f0d56 0x6b614b857f0e26 0xbf4106c0db0b91))) (q (q (w 0xb9411c8a0285cb 0x1c643ed423985fa 0xb961e785750e1a 0x1c2c48b883f0201) (w 0x211c38688b3118e 0x1494565886113be 0xf0e2ba87131436 0x18dc02584ff0f81)) (q (w 0xf0c237844180ce 0x286c10e85251596 0x245c17288991592 0x15d438988610e16) (w 0xffc053823901e2 0xf0e0b083cf0172 0x17bc10e8a690295 0x1c3445988c70e2a))))) (q (q (q (q (w 0xf3c38589171592 0xba4241414b8f66 0x1c3445988c7052e 0x28e40a5846f104e) (w 0x22641e187b30fba 0x1c34459821d05ca 0x245c564871310c2 0x8e407885750e16)) (q (w 0x2e41ff8161079e 0xf64413414b814e 0xa740e943c3918e 0x159c3e582430072) (w 0xf0c1e483af14a2 0x64c0648205080e 0xba412a86fd0516 0x1ebc3ed8a39052e))) (q (q (w 0x1c4c50d870d1166 0x2b2438b85ed107e 0xf3c2ba870b122e 0x101c62483da83a7) (w 0x1c3445988c7107e 0x15d438589171592 0x29c0b080f1079e 0x90e10e80b907fe)) (q (w 0x2ae456283290641 0x6a4003832184ae 0xf3c1ff8a39052e 0x8120d4c8b3118e) (w 0x1a540d4820585d2 0x11bc23585e31422 0x2b2438687150486 0xf3c2ba870b122e)))) (q (q (q (w 0x3c40a584d903a6 0x58411c80db013e 0x87405c83ff014e 0x1c542f78c270862) (w 0x29c11c80f10aea 0x1b32053c0b907fe 0x1c3438588bf08a2 0x29c06d87408297)) (q (w 0x4de237813682c3 0x932121c9131025 0x253440443d985fa 0x36c1ec43db901a) (w 0x266a228c0a707b3 0x844a982070406 0x15d438688b3118e 0x1fbc5c687d48043))) (q (q (w 0x15d4366870a88df 0x2e4053895107fe 0x52c2ba445188a2 0x120e54882a68297) (w 0x4dc5088ac51359 0x96412b8919053e 0x14144a68b530e46 0xf3c3db878f0ebe)) (q (w 0x99c243c8171022 0x114440580f10fda 0x2e41ff80a702c2 0x8e41ec40a7843a) (w 0xaac164895282c3 0x4b437680e9177e 0x258c1958329139e 0x237c332883f0bda)))))) (q (q (q (q (q (w 0x1c5c27f804b155a 0x9542bc870d0e16 0x1e45b582e7052e 0x1f943bf87a70e9e) (w 0x4b63eb87f70172 0x193413783a10c71 0xf4c2ed869118a2 0x9544b880070cf2)) (q (w 0x31443bf874f0862 0x218438686e311be 0x2e43f285750e26 0x1f5c09687f50fee) (w 0x4b60b080a701b6 0x36c1bc83411145 0x99e096816100f2 0x277c14583330f79))) (q (q (w 0x1c4c3858861107e 0xba412a82970afe 0xf6605c87e90faa 0x21843ed81b313bd) (w 0xd8454d41b38e26 0x11464ef83331276 0x5941e483290e11 0x2ab42838a9b0512)) (q (w 0xa5c003804b04de 0x237c3ab878704aa 0x1c2c41f870d0dc6 0x148c17484510913) (w 0x1c3437180750862 0xf640d9871310c2 0xb2408d449d81b6 0x176c4a98b9502be)))) (q (q (q (w 0x59419483e514c2 0x14a433c828912c6 0x1c0258aad0a0e 0x1e1c2448255052e) (w 0x1c3446f87570f5e 0x1c5c2f6870b107e 0x46c29284508237 0x6cc24e899905ce)) (q (w 0xf6410e80750862 0x218438686e301b6 0x58409682670e26 0x1b4145411b8aea) (w 0xba4385883f00db 0x1f7414b82550aea 0x58409680db0236 0x8dc1c5872a8237))) (q (q (w 0x15245b5812d8b86 0xd0a0d9c0db0236 0x1d242fd426780f2 0x12ac4cd832b12c6) (w 0x13e45c184fd0222 0x1d403c84a503de 0xba414b87a70e9e 0x8dc0d78be680eb)) (q (w 0x4462a485c90b86 0x6120d7c4e71549 0x6bc4e981ef8072 0x1f1c59c81110b86) (w 0x1d403882670532 0x954385883f0512 0x1c5c2f6829705d2 0x1fd42ba870d11be))))) (q (q (q (q (w 0x6cc04f87e50fae 0x46c05385490172 0x256a03ac0db02c2 0xd2c0e7818f106a) (w 0x73c0678414839f 0xccc25e819d0f86 0x228a0e7c7db013e 0x274c1b981cf019e)) (q (w 0x181c0388111035e 0x170c2ba871310c2 0x1d44cc823b0466 0x58408d85490366) (w 0x954036411181b6 0xa5c2ba870b107e 0x1d44cc82e701b6 0x1b6088811b0a92))) (q (q (w 0x1b4127874101fd 0x1d606d8161014e 0x1d42a4806d0151 0xde438d406d81b6) (w 0x36c05387f900f2 0x266203ac06d0472 0x1fe207fc549025a 0x44603680a7084a)) (q (w 0x202c621819d0a89 0x46c01c87ce8237 0x3ac1c4893f06be 0x2e41998111082a) (w 0x1f7c03a80ff013e 0x1b405387f90472 0x1fe406d808b01b6 0x2a2036c0a700da)))) (q (q (q (w 0x1b406d824d047e 0x21fa036c0b90b36 0xf1c18240758212 0x2b5c5738323151a) (w 0xa5c35884ff155a 0x299c19d800b0b72 0x1d4053c54b0a46 0x17242a584c900da)) (q (w 0x6045e5407581b6 0x97c3f687eb0096 0x6ac1c840ff85b6 0xf2c16a41118946) (w 0x92c5dd884500a2 0x17b44b180ff0f8a 0x15dc38987171436 0x1fac14b84ff0096))) (q (q (w 0x16443f6874b0f46 0x7bc48540ff854a 0x134c5cd833f0222 0x44603680db0172) (w 0x2eec51c81070095 0xf3c027866d0d62 0x24546829700f6 0xb9c152872d1762)) (q (w 0x5dc039410785fe 0x12c0c08b0d016a 0x258c256411b867e 0x28e416a850f025b) (w 0xa5c1e7804f1776 0x1d6c3d987f70f9a 0xa942c881070236 0x17b438688b311be))))))) (q (q (q (q (q (q (w 0xb9c07f85750e2e 0xbfc08880b900da 0x2d458640ff80ea 0x28145c984a3042a) (w 0x1d417f811101fe 0x29e00480a681ff 0xbfc03680ff0a96 0x14a4137407580ea)) (q (w 0x9c335877e81ff 0x100c1a741078056 0x26dc41f828b0802 0xa5c2bb84ff0e16) (w 0x1f543f582e904aa 0x4463a5877b0fca 0x2ddc12a82971041 0x1ab40a7811b9762))) (q (q (w 0x13820b0c06d01b6 0x1a540c481d502ce 0x91450885e30c6a 0x158c4d483c903fe) (w 0x2ab41378acb020e 0x1c3437184ff0096 0x148c2bc87131436 0x46c097843102c2)) (q (w 0xa5c03680db0d5a 0x283c04383c282c3 0x5de12a82e9079e 0x2dfc5dd819909c9) (w 0xba43c5875b0f9a 0x134c14e81d08367 0x64c0bb81b30072 0x17b451c8289009e)))) (q (q (q (w 0x22cc50d883f122e 0x1c34389870b0e2e 0xf3c17482550af2 0x1ecc3fb87dd052e) (w 0x46c09781610f16 0x36c356806d0222 0x2aa2088c0b900ea 0x28ec1e1811b88d6)) (q (w 0x137426d81db03ba 0xba41458177018e 0x17ac2b685ed09da 0x1844372862b0c5a) (w 0x269a0b0c255079e 0x31c51d8aa90eb2 0x64c0ed81dd0522 0x148c0e884dd09b6))) (q (q (w 0x1f3c0a7803909a6 0x28e40b08293052a 0x13b42f5862d0dca 0xba42b6862b0c22) (w 0x4bc1e7825509fe 0x1fb43fc88110fbe 0x1d7c3c787b714ce 0x12d403684310222)) (q (w 0x2e403a80db0d5a 0x174c0638b2480eb 0x7c3bf41118bee 0x141a00fc02b004e) (w 0x21ea0a7ca39116a 0x14ac0ed89a90d1e 0x804586416189fe 0xa5c1e7804b0302))))) (q (q (q (q (w 0x5de03a80b90482 0x6ce12485030ac5 0x73e2a980cd1761 0x1f0419c86890c6d) (w 0x146c27f804b0652 0x21840e7839f13be 0x1c3438988df1436 0x5dc3f287f50aea)) (q (w 0x1d405c806d01b6 0x194235835082ef 0x1fa43ea8525035a 0x1963a587a30ef6) (w 0x211c09b81a50881 0x1c2c48b88611132 0x286c2928acb079e 0xb940e7c5750e26))) (q (q (w 0xe72032c065020e 0x1c4c46f886112e2 0xba42ba82990e1a 0x1f5c62887f504aa) (w 0x5dc032877f0fca 0xc82032c0750172 0x1d6c33c80071472 0xf3c40487b30f16)) (q (w 0x209c508867b1166 0x1e2c218853102ef 0x1c3438a88090f66 0x15e43858917026e) (w 0x74605c87eb079e 0x1c343d9878b02ed 0x1c2c48b81370e2a 0x10c40e8895d079e)))) (q (q (q (w 0x15e438988611012 0x46a0bbc0b90fd6 0x245c0bb811b866e 0xa5c40485790e16) (w 0x2e403287eb0fee 0x334533406580ea 0x21cc58641778aa6 0x1fb427f84ad0302)) (q (w 0x1fe446f88b30172 0x30f20e8c0b901e2 0x9645e58aa3145e 0x25ac4b886ab158a) (w 0xb6c12f852513be 0x1b6409b898b0f9e 0x1d7c0e886590d4e 0xf3c40588110f6e))) (q (q (w 0x5dc1cf87f90fda 0x1d403280b901e2 0x1ca0e8c0db00da 0x1e4405a82750316) (w 0xa543e7825f05b6 0x36c0bb81d10526 0x2e403280f100da 0x14436d406580ea)) (q (w 0x1b432f80a680eb 0x174406d85c311da 0x2e40a580a780ca 0x50c16b414b80ca) (w 0x25b416982d10a26 0x22640e788130486 0x3141ed8107079e 0x1c3445f88df10ce)))))) (q (q (q (q (q (w 0x1c2c48b871310c2 0x52c2ba87150bde 0x1fda062c0b900ca 0x1c3445f80c517a2) (w 0x2ca062c0650aea 0x186455c828b018e 0x145419485e10bf6 0x22fc45983cf1472)) (q (w 0x164a0bbc04f0297 0x74640b88bf0a0a 0x44c04981dd1491 0x95415582a914e2) (w 0x198c4cf878f0ebe 0x2314391871d0d3e 0xb9c05387df0596 0x205c40887ed049a))) (q (q (w 0x2e403280c50ff2 0x75443c40a781b6 0xa7c37389a70d22 0x14e439187250d3e) (w 0x1e3c3af8487129a 0x10c44088817079e 0x744353880b0236 0x3143f680650ff2)) (q (w 0x2b82032c0b9014e 0x254c2ed8111018e 0x311c0a340a78bf6 0x170c4d783750a22) (w 0x27142a084a105fe 0x112c2ce825a818b 0x170c0aa83751062 0x1b405c80cd0b92)))) (q (q (q (w 0x20b412e411181b6 0xcc4037885b057e 0x5540a3c109021a 0x2e408885470442) (w 0x13da088c06d01b6 0x20c45d2859d03d6 0x3144f0815586ea 0x7e441a41d1819a)) (q (w 0xc3c51e82d50b56 0x4dc336804f038e 0x2451c811b052e 0x1644152806d0e5a) (w 0xb9c4638917079e 0x7440aa80db1702 0x1c2c08385c90b86 0x1c3445987170bda))) (q (q (w 0x194088806d0aea 0x2562066c0db019a 0x4340378ba5057e 0x7464f081098212) (w 0x4dc3368c390975 0xf3c004800b0236 0x80635588b3118e 0x3142e381d10212)) (q (w 0x2782084c0db00da 0x245c08482ff0402 0x1c34389870b10c2 0x36c03680c50aea) (w 0x3342a385230222 0x51c5d840c580ca 0x5542e140cd803a 0xbfc06641098a8e))))) (q (q (q (q (w 0x36c08480c51762 0x19da062c06500da 0x1940f2806d003a 0x52a00ec0c501b6) (w 0x2c336802300f6 0x20fc1e789bd0012 0x1c5c2f6804f0e16 0x22cc4d3829705ce)) (q (w 0x2e4110857d0e1a 0x31403682ff1642 0x151c054401d803a 0x19406d801d019b) (w 0x42c007401d818a 0x151c1ba887d0896 0x36c062801d0572 0x51a007c06500da))) (q (q (w 0x760848a6705fe 0x21f4225810b0d75 0x743c6854706ea 0x19403680db001e) (w 0x18a407e82a6801f 0xa2c06385dd014e 0xca44d3401d84aa 0x19941e78a39003a)) (q (w 0xba414b88b3009e 0x22cc46387af0fb6 0x284433d81a8803b 0x29e17482ed104e) (w 0x69425b82051551 0x1c5405389cf035a 0x1c3445988c7107e 0x15d438589170236)))) (q (q (q (w 0x9b442a40c5852e 0xd241a680df01aa 0x1bf40c984cd098e 0xa5c2bc870b107e) (w 0x128405c87d504aa 0x356180814916a2 0x1c2c41f81ef1875 0x27c1a187e90afe)) (q (w 0xb9c05c829701aa 0x1b40078b010896 0x35606d8065041a 0x3c1808c0300c9) (w 0x70a06fc20d00da 0x1f0c01a80fd833a 0x28e40e381ef030a 0x4261e787db0236))) (q (q (w 0x10c400e81630d5d 0x42e0368301025e 0x42a088c8730425 0x13c6158109018a) (w 0x4bc17384d9052e 0x190c083809f0896 0x1c2c48b883f0e26 0x44446387170bda)) (q (w 0x2d442ba870d1166 0x36c03683011602 0x10c405c800f00ca 0x83406a80df0686) (w 0x12e419b81ac81ab 0x1e8c3bd87d50fd2 0x21842a085230e96 0x37e05c85750e26)))))))) (q (q (q (q (q (w 0x29c415825916e5 0x1f6c08d86ab0976 0x218438a870d0f3e 0x245c09b883f0e26) (w 0x29e1e785750e16 0x3140e9819f0039 0xa5c17486fd1856 0x4dc38b85ed107e)) (q (w 0x9541e7870b122e 0x1c3445988c7014e 0x148c26c84310aea 0x3c06f8107013e) (w 0x36c06a85410172 0x7a441a401d80ca 0x2db45f181af153a 0xba4158834303de))) (q (q (w 0x300c04f87d7052e 0x2e42ba870b107e 0x194007806d1762 0xfda00ec01d01b6) (w 0x3c00e809f8a8e 0x6c200ec0db00ca 0x5dc4d340a782ea 0x26f4459883f0bda)) (q (w 0xa5c386870b0e2e 0x1ddc3cf87e10afa 0x2a2062c3cf0e8e 0x7403280db0a82) (w 0x17dc01089128153 0xcac08d80c505da 0x1c2c04688bf122e 0x2ddc2be812f0e1a)))) (q (q (q (w 0x863bb879f0fc2 0x31c31284830649 0xa2c0d281a3104e 0xba437e8c2b009e) (w 0x7c08d813704aa 0x20fc48b85ed118e 0x1c2c38b88b30cca 0xa5c1e785790e1a)) (q (w 0x93c1fd846f0042 0x86298895c803f 0x1b421880a9003d 0x33405c801d001e) (w 0x7603280db003a 0x1b42508be314cd 0x3c05c801d01e2 0x194007809f00ca))) (q (q (w 0x241db400f81b6 0x7e068871a803b 0x36c036800f003a 0x13e19e808a803b) (w 0x166c00e800f01b6 0x443e2400f8172 0x170a008c7ef0faa 0x2c358401d8a9a)) (q (w 0xf1c42240658012 0x3c2e7839880db 0x204c41b89a48117 0x22c046c81b102e) (w 0xb0204fc461001e 0x20d4024820f03ce 0x13ac301800f087a 0x304a054c00f0b9e))))) (q (q (q (w 0x204405cc575115a 0x29a400b40c5902a 0x1c5c41f85ef0bda 0x12c386870b0e2a) (w 0x1f8c2ba832b0652 0x1fc43cb87bf143a 0x2e427f800f08c2 0x17bc3be401788c2)) (q (w 0x1cd419583290742 0xadc21f8249116e 0x1f7c609852715a2 0x1edc3f688191516) (w 0x10c427f80170ebe 0x2a40078461018a 0x1184007808d013e 0x20540e787fc802f))) (w 0x2b4c40787f10f2e 0x27e2ba870b1156 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725355524),(2,16980213949),(3,27985092627),(4,113261375897747),(5,113261375938718),(7,2089179),(8,9298113878536473116756),(9,2162697),(11,9150639029881302376572),(13,4612172441276031369264),(14,1153061707843354799),(15,14899929247),(16,24025817135),(17,10872832007),(22,10872832137),(23,122060220416146),(24,9371990951565420937362),(25,13355991186),(27,1459212463857246274),(35,15089778950057228369924),(36,15906611389),(37,8121049124),(38,139102986395757),(39,14899929295),(40,1441185969377509405),(41,25636626511),(45,13691617436),(50,1053955574180593770),(51,14942214005766452543494),(52,202317388046415),(53,210015244574767),(54,202324166148137),(55,10872938642),(56,11745378450),(57,13892862098),(58,6490571638195315222828735581437956),(61,10872832005),(62,11806416166660296114208),(67,1540292101295194191),(68,210015244632111),(69,139104865706197),(70,9372081032905695920222),(79,76775423657701024931455070),(80,127242468005662085500534803),(81,56630352240681),(83,95668988608679),(85,16711901397),(89,151734483853330),(101,1252047977422446610),(105,1044953873959755847),(113,1121513969254989960),(117,999919527357005975),(126,10920936393187220856840),(127,66527634784335),(128,56830784666394908399766016761977241604),(129,136904634491092),(134,1058450378587398298),(139,8120844347),(143,112162871017627),(145,101167016452254),(146,970651380367532356241274830854),(148,1067465274222330020),(150,13135522991739748417581),(152,3568263526443546791099684667418792828747341842),(155,188022327492639),(158,12617996332616565383199),(161,233653469503535),(167,58829577011277),(169,76171108344370893684162716),(173,14429733015),(176,58827831894057),(185,13577839558530884788326),(188,1441211808303480877),(189,210015244476503),(196,1315075283132653602),(198,1071983718196175017),(200,94569275629730),(205,2194800032385321308686015562851482927395126465505192361988),(208,196819493969955),(211,10847144907794660253730),(216,95668787273890),(217,202317522362413),(218,1144052852139614311),(219,126455515512999),(220,202318529019949),(224,983045),(227,193141617527008043445176549380),(228,1396182409099395094),(229,128658296529007),(230,139653681111143),(234,1486237360290619461),(240,1342130966160039973),(241,9408686257138100986029),(246,128654538793125),(248,572015983460925502),(250,1724948482110431254),(251,70729171052474814881349786),(254,1044953874631803016),(260,1914088669464338473),(264,1153061707239121071),(269,64079931385045329512218708),(273,8523849831),(274,10920972421984172711972),(275,1342104577746755623),(277,3022973),(280,1747420847360221218),(286,8560329705973794521246),(291,1333096279047479334),(294,1148556460089393342),(296,972889682852724882),(306,210022426263679),(308,1139527815726907538),(309,46734747664434),(311,66527836332112),(312,16711852201),(313,8523817070),(318,846777896626626708),(323,15238622950181040603159),(332,544992183921819689),(346,1139541013624758459),(347,572016533485371440),(349,846779546229661850),(359,309518259229370525263004221444),(362,307032101584110996091390001156),(363,579387977797812130688010534940),(367,1053958869560975444),(377,23019380823),(378,210015244501023),(380,16711868585),(381,14094708658021329158175),(385,1144052859253981268),(387,7261375016048990735296176840638468),(389,59379131383858),(390,1135033564296896598),(406,1468229558850871362),(408,1153060608600137915),(412,1468220762757849154),(418,119309629538468),(419,196819493969958),(426,16712007896),(429,16913375389),(430,1144052859253768250),(438,118478825963314075041660934),(439,118779765956988535008526340),(447,1486240109874995269),(451,15385070990219155161156),(454,9408893446363412684955),(457,14832771278),(458,534977051501762795910669878080344730681348),(460,140754468692181),(466,1071983720075550889),(473,113261375897751),(474,175925887459369),(476,1540282755446382623),(478,1393943594006249017603099852902606791250067460),(479,1044962122311393487),(480,8671014676765800259753),(482,1153060607660613797),(486,14027440332),(494,229254281846834),(496,123313754401981196552126482),(501,102765483870793504295370820),(504,8120844338),(506,1139531116745236676),(520,25636626523),(528,14765711573),(541,170432422961190),(543,572016533485207614),(547,112162736734356),(548,8523669545),(550,121510733455532),(559,572025879535648830),(568,139104060407995),(575,572013783364026447),(595,96723437271833789220749368),(609,1058450378654703779),(610,2040039),(613,140754200207529),(623,13577641400147280494650),(628,68726389440559),(630,3547447),(631,563010433741979690),(632,837761898191315002),(643,195720251088973),(649,195721459048525),(654,56630687973383),(667,202317522370607),(671,2555858464789129534723152861593606),(679,104466155413652),(683,118789948645294962523635716),(685,69826371182633),(694,28991701042),(702,3080313),(705,14351972229807048187922),(706,972878685051977864),(707,24764194924),(708,1720444884026613847),(717,16711901396),(719,927843789497942079),(721,139104127639708),(731,202317522362409),(733,4685968442363786780722),(745,14351864145614343290884),(747,14499438098204019703812),(748,14499483139698522718212),(749,14647012050793696116740),(751,14942159955973048942596),(752,14794631044877875544068),(753,15089787958356128956422),(754,1024068),(755,572015983461122086),(756,68726859595856),(758,3547457),(759,3514721),(762,3252489),(763,14351918195407746891782),(765,14610163604140780027908),(766,124824616366432827151122451),(767,14942204997467551956996),(768,1153061708111864023),(770,1153060608667164877),(771,1925283),(773,22817710085),(774,126034501461787381667807268),(775,28454830130),(776,28253503538),(779,3252501),(781,3350805),(782,3186967),(784,3252503),(785,3186971),(786,3219739),(789,28723265586),(791,3514715),(793,1769938845497073698),(794,3252517),(798,96723363849647967439405097),(800,3449129),(801,3481897),(802,3547433),(803,3186987),(804,8560329682881567023240),(808,3350827),(809,3547451),(810,3383643),(813,3449143),(816,544969643530698774),(817,3383611),(818,3416379),(820,3416411),(822,10872832017),(828,27985068082),(829,3219787),(831,3219781),(833,3187015),(835,1153061708111864030),(838,3187019),(841,14315164335341316472836),(843,119857640259674),(844,102265454215226),(846,1333096278779019300),(847,3449173),(848,1144052858179518559),(849,209463877877798),(850,28253855780),(852,25233924137),(853,1612349146651091011),(866,127008492937429),(867,138549337931900),(871,3449189),(872,1441185969646010397),(873,1117021364811366468),(875,4612181473767207813180),(878,116559105376340),(880,202867278143529),(881,3416427),(883,3481963),(884,60480388128809),(885,486440442171621408),(886,195720317820963),(890,195720317870121),(891,1333210632149139497),(895,170428262187046),(896,463903750927810601),(897,1071985919098699949),(898,270248416456818729),(899,828760199246659732),(903,170431215001641),(904,1032550203062307902871061282857),(908,27985068091),(911,1067474619668471956),(912,1144052860462088312),(924,846777896559509652),(925,856739739813442738857416294421),(926,4685968447312394436646),(927,199020128329770),(930,188022595969046),(934,68726725165106),(936,1724175665335251888982071854546948),(938,13893099706),(942,139654890201257),(944,1540300897656692758),(946,1044943978355556433),(949,17613853160288775911932482322849480708),(950,27985281092),(951,1144052859253620860),(952,17047716089),(956,210015244501051),(960,9372081023008212631710),(962,1630362445917511754),(964,109417158675082149861621834),(968,103366039773332),(970,118761685532818),(972,8781708649255677542556),(974,195721459228708),(976,11073953900),(978,23019012146),(980,15772475579),(982,981897980142665818),(984,193521361756192),(986,12987949039699693600800),(988,170428262187030),(1041,117110606282916),(1043,14462598659850004201478),(1044,1582191371073917402547305542893572),(1047,210015244632123),(1049,193520355352645),(1050,139103053766828),(1051,3137657),(1052,12617996332616565530703),(1053,23892107372),(1054,23892697253),(1055,3383607),(1056,14647012060140618694660),(1057,1541626551262151142884897198227460),(1058,202317387923497),(1059,196819762864166),(1060,9335043405377187455124),(1061,139103053717676),(1062,8120729636),(1063,1071985916682657955),(1064,113261375971486),(1065,1153060608599883932),(1066,15772475570),(1067,11437445230550160130089),(1068,3481957),(1070,1148548761293119647),(1071,9298212947829717827687),(1072,3481959),(1073,2941239),(1075,16913350765),(1077,1053944575909773375),(1078,140754468577483),(1079,13245014472893621649444),(1082,16712007895),(1085,199018987479082),(1086,1071985917487964323),(1087,139100973129882),(1088,1342104578082299938),(1090,3383655),(1091,13135396890949443747880),(1092,118211795796118),(1093,186923084324869),(1094,1540287703517159503),(1095,3252551),(1096,212949263430302813884499755014),(1097,1040455773166313638),(1099,8781713157805590405283),(1101,1148544913002635438),(1102,544996034964029478),(1103,193520154107984),(1104,3088681),(1106,3088753),(1107,3088743),(1108,66527836299334),(1109,3383679),(1111,572023680042254392),(1113,3416405),(1114,2924885),(1116,1044962122310475815),(1118,210015244476478),(1119,3416445),(1120,8389599292),(1122,25502392379),(1125,2039977),(1126,23891779620),(1127,104466222637210),(1128,210015244378174),(1129,16711876777),(1130,2097401),(1131,3088705),(1132,28253823017),(1134,1720444883825385559),(1135,3416421),(1136,210030344265807),(1137,1148557009912447198),(1138,2891897),(1139,15906717853),(1140,1414200106009714714),(1141,11476992165),(1142,1153061707843354831),(1143,1153061707843297487),(1144,851281496589574292),(1145,210015244443710),(1146,196821105041446),(1147,196821105041478),(1150,2916357),(1151,13577938637723626487916),(1152,1720444883556876367),(1153,544982288719872020),(1154,3113085),(1155,2892117),(1156,1071985919501590726),(1158,190221619224602),(1159,106397278542245781333016608),(1162,2040040),(1163,3383639),(1164,3449175),(1165,25636626526),(1166,25636626519),(1167,69825297268795),(1168,69827377741883),(1169,25703719020),(1170,17181909208),(1171,25636626542),(1172,66526158405700),(1173,210015244443707),(1174,945879890288464348213743673400),(1178,2924665),(1179,15503909014),(1180,8781695141208057561246),(1182,14832795845),(1184,57491281268285435705404506314727538692),(1187,9371999958213577736318),(1189,207263646760980),(1190,25502392427),(1192,1024121),(1193,14315015698961427202052),(1194,981901272838471763),(1195,175925618933791),(1197,139104060408012),(1199,11806344093673095364656),(1200,117109935120548),(1201,1441185969377484837),(1203,23891632196),(1204,175930249535529),(1205,196819762864175),(1207,145655974592827369775372087065332959723524),(1208,196819964190755),(1209,972886380290646085),(1210,24482445145825900224364548),(1211,1333096278779019272),(1212,229254013558852),(1213,96722551828105056888487968),(1214,175925887434769),(1215,138550948364351),(1217,1396185707433099302),(1218,210015244607575),(1220,196819964190761),(1221,196819762864169),(1224,210015244476475),(1227,66527701696548),(1229,8121057316),(1231,186922815889428),(1232,140754200363177),(1233,140754602934383),(1234,210015244607582),(1235,186922815889476),(1236,202317522370601),(1237,13208904702349353533526),(1240,69827109437531),(1241,3088727),(1242,25502916733),(1243,27716632626),(1244,25569517662),(1245,1071986469458731210),(1246,544982289659396116),(1247,3449191),(1248,3137895),(1249,1720444883825385566),(1250,1148547113099706558),(1251,25301082206),(1252,1004406083547381919),(1253,195728707903685),(1254,1139530016428015780),(1255,1396149973305196582),(1256,17181909207),(1258,2892073),(1259,27985420396),(1260,572013783833788466),(1261,193521496465502),(1262,579413369298807706251911594146),(1263,196819762864198),(1264,1035941175671111782),(1266,3416189),(1267,15975132595802635272200),(1268,1144052860529082552),(1269,828755250907365524),(1270,8389599288),(1271,178126521458757),(1272,128657088421972),(1273,1540282755446251587),(1274,8670825501939333480623),(1275,140754200363221),(1276,1071985919501590743),(1278,1540300897656692806),(1279,1071985919434211494),(1281,139100973129898),(1282,1851579),(1284,25636626463),(1285,23892107332),(1288,14610172612439680614406),(1290,1851539),(1291,9335110951675620638893),(1292,1144053410217820348),(1293,3481969),(1294,1144042956669263940),(1295,972878685924491412),(1296,16711999672),(1297,3023169),(1300,102266125508775),(1305,139652608213087),(1306,981902380738797652),(1308,186922681647181),(1309,3763473600043745951748),(1311,421968579764885573702909693880184774721542),(1312,562164749229097569010649193682298346717188),(1313,56628875845673),(1314,15121510078609214046209153087049875460),(1315,68724980146226),(1317,1396185707433099286),(1319,995415378645057725),(1320,202317522141225),(1321,15121652085187000624538223610226065412),(1322,2679109),(1325,2089281327771039405301756061679620),(1326,68726724976666),(1327,569483248557709473859642834972),(1328,14351949740946371952644),(1330,24696963149),(1331,1117005968963780728),(1332,23623090205),(1333,231453036814386),(1337,17181909223),(1339,11585406543835483824178),(1340,1333096278779002897),(1341,1117021358972141679),(1342,1144031967324389459),(1343,14462675240287337824262),(1344,1153060604774555796),(1346,15533275520426828275762),(1347,481941790480973874),(1348,15384863813639971684378),(1349,139654620708927),(1350,927837192025522216),(1351,140754200207544),(1353,1035944471051493460),(1354,8154433759264740901000),(1355,27985420347),(1356,195721458720809),(1357,199018987479114),(1359,12765570287405265018909),(1360,23623090253),(1363,1765458338164301890),(1364,1540282755446382662),(1365,981901827359596693),(1366,66527634686008),(1368,1252047977422446613),(1369,1558295504554115098),(1370,2892097),(1371,1612349146650714147),(1372,126045163792461872479911940),(1374,9408839380075791401135),(1375,186923084324884),(1376,11584834534455803854867),(1378,2089303612203088261587729672962052),(1379,210015244607550),(1380,188022327492615),(1381,24696963089),(1382,23891640325),(1384,69826169782340),(1385,1720503715952058462),(1386,139102651064489),(1388,463922444504686642),(1389,1715923141182242890),(1390,1558297154224300058),(1391,93701049016884614824083494),(1393,188186834760201105790816354310),(1394,188180185631299740482142339076),(1395,544996035299770424),(1396,7895963137011475988539),(1398,20871528498),(1399,369327608795906070),(1403,117110606332082),(1404,136903493386418),(1405,140754468823260),(1407,186922681647171),(1410,17114833145),(1411,1153061708111863998),(1414,139100771614868),(1416,1396185707231723558),(1417,68727597793340),(1419,23623090207),(1421,25502392349),(1422,188022595969094),(1423,1139541013624537234),(1424,1135020367473262716),(1427,1148547113099509926),(1428,117110606356664),(1434,3137883),(1438,13691756731),(1439,112162736898212),(1440,14765719765),(1441,186922681393172),(1443,1153061708111732943),(1444,17115717207660793917627839853122076676),(1455,1441220604396503085),(1456,1315107718994124837),(1458,122060220833999),(1460,4685959442312767201359),(1462,140754468823259),(1463,170432825466915),(1464,71939794188730202729169068),(1473,9335124487216131555484),(1475,1135028614817333413),(1477,68727597391928),(1483,118761551306909),(1484,14430150852),(1486,539799590273130441112164728978),(1487,1153061707843092655),(1489,140754468831445),(1491,544985588395606036),(1493,1148549312122437783),(1494,127008827957394),(1495,1148547112495603902),(1496,963883581633183830),(1497,71939609635728220008792219),(1498,1144027566728003710),(1499,12064512921968861904900),(1501,1441218405373280297),(1507,3137899),(1508,1892515),(1509,103366039773348),(1510,9150639005131887558712),(1511,1135035757280305188),(1514,1603420021513486404),(1515,14094267337698205089876),(1520,112161260331164),(1525,14497276083),(1526,1603421121025130564),(1527,1135024768069632083),(1533,423386199232135227),(1534,1148556460089524414),(1539,1144050659156230239),(1542,139650460008511),(1546,1657393389731930160),(1548,1613949),(1549,94003280755515051796291625),(1552,1135033561209888892),(1554,24025817095),(1555,2883601),(1556,1612349146651041871),(1557,175926021652497),(1560,1711470123855003773),(1561,1802453),(1570,209464347910182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475784 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce40d98a69176d 0x1c541e48a1b0bde 0x9bc19583290e26 0x28742ba81cd1152) (w 0x1fc43b387bf102a 0x2a6230800f101e 0xffc054883715a5 0x22c230800f013e)) (q (w 0x5c230800f011a 0x3b416488e88117 0x19442f18047044e 0x15841be83690d2a) (w 0x19943718a1b10f6 0x69412483a9063e 0xadc21f872f0e66 0x13fc56981f10e7a))) (q (q (w 0x2064545880b0a4a 0x1d7c3c787b71022 0x118400784310116 0x4cc1454017802e) (w 0x149c54d408b826a 0x27e1e88806811b 0xa540ce886f1311 0x10b45cb80e68153)) (q (w 0x210a05cc0bf0542 0x1ff205fc0950232 0xf3c3f940c5861a 0x3561f480cd87a2) (w 0x36e40588471021 0x124a06fc39b08b5 0x12f2073c48f001e 0xff2076c575114e)))) (q (q (q (w 0x2f42d08005065e 0x13442c540f195f2 0x1260248ba2820f 0x1bb40ff81bd15c9) (w 0xce2084c4ad0ac6 0x1434349410b8632 0x2cf41978b988223 0x4ce06689548237)) (q (w 0x1f920a3c2f11819 0x3c066c133019a 0x25e4353413394fa 0x52e3d487d48293) (w 0x11720aac2c906dd 0x2ac5cc8b41072e 0x1efa055c42d0172 0x1f820bac7ab001e))) (q (q (w 0x2ec20bbcadf04aa 0x7ac5c1402f805e 0x2c3ca418580aa 0x10220cfc4230012) (w 0x11fc3988919060e 0x24336807b0b62 0x2ec4355846d0016 0x272c1fa41a9833e)) (q (w 0x1a5c21481fd0f02 0xb41e783d70dba 0x2ec400580090066 0x26fc0d441ad833e) (w 0x16c439886cf035a 0x2ec45da846d096a 0x133c01841a9833e 0xc40d489e08063))))) (q (q (q (q (w 0x278429680090016 0x2c0048bb50062 0x286c03683568063 0x164c2f287250646) (w 0x7f426a850b151a 0x148c4718b21085e 0x2c0048033005a 0x1b6018819f01ce)) (q (w 0x142c2f489730bc9 0x2c0048033005a 0xd5c28b86048353 0x6b6019802d04a2) (w 0xfcc1348a811095 0x154c0d68afb127a 0x6a436385cb11c6 0x12d4018819f01ce))) (q (q (w 0x10bc005800900da 0x133c21781fc8063 0xcc016803113c2 0x299a018c00b0012) (w 0xba036c0310aea 0x244e3846108da 0x299a017c06d0016 0x164a036c0311182)) (q (w 0x254c07484390702 0xb1416882d3119e 0x278444685f700da 0x1ec0118851164e) (w 0x2c00480330cda 0x22fc00787ad07ae 0x1c2c48b870d0cd2 0x299c0178bb50aea)))) (q (q (q (w 0xb644ee406d8062 0x97c0fb810f00aa 0x1b402ac00b0012 0x3c17382ed05de) (w 0x1b62cf802f176a 0x2c7c087812108e1 0x2c004805510fe 0x1b4363859f00ab)) (q (w 0x2ed4007800b0012 0x152036c2e7005e 0x2ed42cf82e7001e 0xecc4444055805e) (w 0x2ec400580090066 0xeac559406d80da 0xbbc07485f715ba 0xe14467895305da))) (q (q (w 0x164c1f382c505a2 0xf442cb8b1b1862 0x22fc334806d0dba 0x2c842ba870d1166) (w 0x1ec01182e700aa 0x299c00580090cda 0x2ed400787ad0062 0x2ae433c4055805e)) (q (w 0x17ec311873b0636 0x165c103838512a6 0xf9c58d88c50b26 0x22cc45f8669157e) (w 0x1ec01185750e1a 0x299c00580090cda 0x3c3d683d10062 0x1e42036c02f176a)))))) (q (q (q (q (q (w 0x1b4363825f05b6 0x26f4057800b0012 0x2ed400787ad07a2 0xc45338297005e) (w 0x1b438c869880db 0x299c14b85790e1a 0x3c3d683d10062 0x2c004802f176a)) (q (w 0x4861e8867880db 0x67e14b85790e1a 0xa7405e812301b9 0x1b74134802d0766) (w 0x1b6005800900da 0x164c036850b1641 0x299c2ba870d117e 0x1b60368b210062))) (q (q (w 0xc8c26b83cd06b1 0x6040c884af00b2 0xc425a8033005a 0xb6005800900da) (w 0x208c05789bd0db9 0x1a6416d825f161a 0x24005829b0e1e 0xc4533806d151a)) (q (w 0x1aa4385883f005a 0x1b4546803114ce 0x2fc2cc402d91be 0x144c1f383290952) (w 0x26d441140bf957e 0x6040c180bf0dba 0x22cc336807b0046 0x1b45468a99117e)))) (q (q (q (w 0x2c8433c825311be 0x2400787ad005a 0x2c8446f88cd0016 0xa6c533402d805a) (w 0x2fe0368a8d0062 0xf4436e80331111 0x1c3401683d71762 0x2c00480bf0af6)) (q (w 0x3c3d6803114ce 0x16bc14c402d8766 0x12fa06ec56b1312 0x646480853b075a) (w 0xc6420e83e70db9 0x2ec441384190bae 0x1184202813f0a7a 0x246c0c885b3097a))) (q (q (w 0xa3c588856b04b2 0xecc0ce82f116de 0xcc336807b0046 0x1c34459800b0012) (w 0x20fc455871310c2 0xb45da857f0e16 0x299c0368a8d0536 0x15403a402d8062)) (q (w 0x92c4d488450a56 0x1c4c50d807b0046 0x12b40c387170bda 0x2fc2bd870d11be) (w 0x19427f803114ce 0x21440178bb5164e 0x24019802d13c2 0x260368a8d0016))))) (q (q (q (q (w 0x280a005c2e10b4d 0x267c3f94023973a 0xb6c011402d8fce 0x1bc018402384be) (w 0x8c0b8807300e2 0x9d4594859b0176 0xb6c1508277016a 0x241c1f4402f84be)) (q (w 0x15603c83088067 0x1962d8822f0b69 0x30ca036ca2909f5 0xf443a64079889a) (w 0x2fe0b781b080f7 0x9642ed83670869 0x634004413f84ae 0x5be245848d0682))) (q (q (w 0x5c626b839306bd 0x220c8c4771009 0x1be037807300e2 0x2c9a038c3410835) (w 0x1b6250854100da 0x164a039c3bf0479 0x1c3c3f141a995b6 0x220d6c80f0fa6)) (q (w 0x171c5cf81af891a 0xbf400441b191de 0x23bc0d881bd85fe 0x73e47385a68363) (w 0x4220e8c52d0b11 0x250444041098a1e 0xdac27f82b710f6 0xea42ed864b0d22)))) (q (q (q (w 0x2b7421a8acb013a 0x1ccc33486e31436 0x30942d8816d0e5e 0x23d429688f70c22) (w 0xcac00c89bf07a2 0xe3c1bb41d38652 0x273a0f2c4f509f6 0xb020f3c25515da)) (q (w 0xc9c2ec41e984be 0x1dc02a41ef8bae 0x14bc614856080ab 0xd0458e87e480ef) (w 0x984131806e83e3 0x169452785a683ef 0x80642b87c883fb 0x2a52102cb35086d))) (q (q (w 0x7d44c2420d8176 0x73e17181ce83eb 0x37e2d480df0b4d 0xb04052811d0045) (w 0x8e12f82db161a 0x170a04fc09f0fe1 0x1ba052c5c502ae 0xf5c40340ad815a)) (q (w 0xba40f341578ffa 0x84e1b2896e83cf 0x220d5c1ab1125 0x6da10ac5470a92) (w 0xbfc00441b78476 0x762e388ed003a 0x256a083c2a3020d 0x2682110c05711ce))))))) (q (q (q (q (q (q (w 0x2f42c242278b9a 0x11a41ef8a9e8467 0x17dc2e980471102 0x11e33e86810c8e) (w 0x214a067c0cf1759 0x169211bc5a908b2 0x8dc16e82b51096 0x44c18d88428473)) (q (w 0x2bda11dc437086a 0x163a08dc25f0236 0x1a0c196423d885a 0x1284381806c847f) (w 0x109400b841280db 0x150c49c40178682 0x29ca120c3c10012 0x285403742438b9a))) (q (q (w 0x1fd457487d6848b 0xbc440d424f8ff6 0x96e23c83b884a3 0x9760da852317f9) (w 0x98619e84250831 0x1ba006c00d021d 0x2d4037408f811e 0x2de05b806e816b)) (q (w 0x26ea037c10500dd 0x150403641058a82 0x43e0a8838c80db 0x8ea022c0450211) (w 0x172c2e24109802a 0x17dc088884482a3 0x92c4ab805100ea 0x22629a80888477)))) (q (q (q (w 0x172c05583531731 0x234c3e184490fc6 0x2ae211858d0b1e 0x255c1de88910979) (w 0x14c42978295033a 0x1f0c26f824b0306 0x17b4256842f11a6 0xca436789bf1436)) (q (w 0x179439187250e52 0x1e7c3bb850b120a 0x1f841e887db0e8e 0x40c3ec87d5160a) (w 0x1f6c46584f084c7 0x98e13182678fc6 0x12611b804915f5 0x2ac4bb803501c5))) (q (q (w 0xa5439182a10c82 0x172c3f08905033a 0x1f6c3e1826704c6 0x2ae1318429124a) (w 0x2ae055827104c5 0x1b52071c1f70ae1 0x1314055423793ce 0x98e23e82f48157)) (q (w 0x14bc2ac85570249 0x10b405c8584824b 0x22cc06a40b9817a 0x99e191884c81ab) (w 0x104c06880cf00e5 0x12040044073882e 0x122c0d740cf890a 0x8ce14e8232835f))))) (q (q (q (q (w 0x103a134c3d70e99 0x14c41b6426d9476 0x996491826484df 0x204a071c4c101c5) (w 0xbf40d7429f8e7e 0x23d2153c5c30b8a 0x28420e8c1d11382 0x2862158c47508f2)) (q (w 0xad60078573058a 0x35c49b826102e1 0x1ff44e6829d01b2 0xb04459899f087a) (w 0x4a4107870d015e 0x2c2ba8a81078a 0xad441a84530b9e 0x15cc16287e304be))) (q (q (w 0x1afa005c00f0646 0x133c40740d793ca 0x14944094129839a 0xb4c4bd4171901a) (w 0x21144ab897502be 0x1e1c3ab82950496 0x17b43ce81870f96 0x1c9439486cf1436)) (q (w 0x14ac3e589050e46 0x133c0b884d50a4a 0x16041ab426190ce 0xf1c17380350b8a) (w 0x2114125823b0386 0x67425e8333052a 0xc8c3d9875b0f16 0x286c4df86410bca)))) (q (q (q (w 0x2a6439485ed0e4a 0x1f3448287230d9e 0x14bc267880909aa 0x98440a88090a62) (w 0x133c0b881cb0a46 0x734407403590ce 0x2e615080b882e3 0x4a401a85cb13a1)) (q (w 0x5440178754839b 0x29447181cd01ce 0x4a429180350b96 0xd426781ca806b) (w 0x2962178355006b 0x2aa201ac03510e9 0x253440d41298292 0x232c01789468293))) (q (q (w 0x52640a8149098a 0x29446585b70fa5 0x5243928a1b102a 0x7364b480aa8293) (w 0x2bda130c6a50e45 0x40c03c80bd11e2 0x79c05540798542 0x55c3b8802f056b)) (q (w 0xa54407819d00f2 0x27c15a41578fa6 0x1e44f480f1005e 0x55c21182a113a2) (w 0x203c3e9819d052a 0xa54010823a80f3 0x91c25e8989075e 0x286c32188610ce6)))))) (q (q (q (q (q (w 0x67414a865d0cb6 0x1e412f81ad028e 0x1efc3b38797101e 0x7dc42a40798fa6) (w 0x1e603c8149028f 0x2aa20a4c2611209 0x269c191849701a6 0x249c54b872e81a7)) (q (w 0x26e448241578156 0x17bc21780d2835b 0x1cc439a869f1232 0x131418180c51236) (w 0x34e2cd8a3300f2 0x34c26781ad1841 0x27442cd8a3300f2 0x113c2d440d38b9a))) (q (q (w 0xa94162800b0fe2 0xa742f684a68017 0x15dc55687170016 0x8c501829305ce) (w 0x16c10b820f167e 0x73c2d385a90736 0x173c40c84d905b6 0x2c3441e85a68017)) (q (w 0x15dc38688df05b6 0x27c3f889bd015e 0x37a04fc3310472 0x97c16d82770176) (w 0x8e440c809f0526 0x173c00588150662 0x27e1f281168017 0x15d438688b31685)))) (q (q (q (w 0x75400b8788822f 0x5e40a84ff0862 0x5a07fc3c901fd 0x1d9c3cb80030d2a) (w 0x1c200bc3d50652 0xd040c680cf01d6 0x1f4c407852306c2 0x60c423887b09c6)) (q (w 0x3fc00b816502ce 0x27c08b83f10266 0x237c371886117da 0x15d44cd870d0e26) (w 0xe6440a87f109fe 0x16442e7881916da 0x2c5a00bc00b0fc6 0x27c1f4407188d2))) (q (q (w 0xf4438689291166 0x1f8c00b88070aea 0x11a005c8190016 0x158c18d89ef0dda) (w 0x50c532887b0366 0x203c0b887890976 0x13fc3df87670f2e 0x27e4308a1b102a)) (q (w 0x33e1968a55006d 0x28cc58e883313e6 0x27c25a8b990ffa 0x19a437189170bde) (w 0x1c34389870b0e2a 0x2064403857501fe 0x2fb419188150fe2 0x2c3f88049126a))))) (q (q (q (q (w 0x2e00b85cf1032 0x206400589511035 0x15d445285688017 0x107405b83f8802f) (w 0xf242328496813f 0xa4c057890281d7 0x45e002827504f6 0x20a20b2c31d0cf1)) (q (w 0x1e20b8c78f0ebe 0xce203cc42f11a6 0x2adc0cb84bd075e 0x20144fe87fa831b) (w 0x20c0428016832f 0x5c25483ee802f 0x1c3445980bd0f46 0x5e53c80af0af6))) (q (q (w 0xb142bb88d712f9 0x5c0fb81ad84f6 0x1c4c3218a790302 0x133c3db40178aee) (w 0x70a00bc295002e 0x190c0e7cacb1172 0xa6c2bb87131436 0x5c250808300fe)) (q (w 0x126c55a8c2a841f 0x172c03c846705d6 0x1e7c04080850b4e 0xba418a4217805e) (w 0x13f42b486fb0bda 0x20c0408085042e 0x73a10bc02f0f3e 0x19cc33a86411436)))) (q (q (q (w 0x5c250808300fe 0xb1410b8174802f 0x5c18a897d05d6 0x20c040802f0f3e) (w 0x5e14a820f0f6e 0x73e2bb88a114f1 0x22fc4628a050f3d 0x21428585690de2)) (q (w 0x5c3dd84a10106 0x6b614d81ac802f 0xa14178819f02e9 0x70c05e87a31856) (w 0x1c4c38b86430bda 0x6b4041807f0aea 0x13143db41758536 0x13fc2b2417582ea))) (q (q (w 0x70e1498a20835b 0x190437980a50359 0xb5c041808514f2 0xfc02f803b00ba) (w 0x6040e1803d00c2 0x252a0d6c01702ea 0x73a0e1c57507a2 0x1edc0ba81810536)) (q (w 0x23643394175835a 0x20c04082e9062a 0x5d412f879f052a 0x2b2c5118314835b) (w 0x294041808105d2 0x97c3cf81ad0f6e 0x5e14a8175002e 0x214285822b0ad1)))))))) (q (q (q (q (q (q (q (w 0x1b8456541758106 0xfc00b8a5f0a5a 0x17c01e80610076 0x17bc61341ad80ba) (w 0x1220e7cacb0df2 0x1efc0e780a50b96 0x83e0ba87bb035a 0x21b427b82af16e1)) (q (w 0x13f42d381fd00b2 0x238c230820f0dd6 0x73c29180a502a2 0x3c0418081010a) (w 0x1eec0d687bf0b96 0x1c4c354408182ea 0x3f404087b70c86 0x297c041807f0536))) (q (q (w 0x18401d803f002e 0x1edc02e805f007a 0x239461340178102 0x5c465879a8077) (w 0x288200bc03b0f6e 0x6443fd403b8546 0xaf4261806e807b 0x95c420403f85fe)) (q (w 0x15ec4d98ac880bb 0x1e0c1eb851c80bf 0x9c015840c80c3 0xbcc007879708da) (w 0x3b2037c00f0f2e 0x1fe3c780290056 0x54a030c06f00c1 0x2412037c79903e6)))) (q (q (q (w 0xac2e587930d46 0x20bc3bb402b8052 0x1e4c430802f0e66 0xa4111852d11ea) (w 0xae03f802b0f2e 0x1843bf89d100fd 0x13143c3402b8056 0x109403940618056)) (q (w 0x1e3a039c4d30682 0x17e1eb806100be 0x72427687170af9 0x1e3c014802705e2) (w 0x1cc3bf402780c2 0x1e0c015878700be 0xa5c0138797001e 0x9e3b980610f1e))) (q (q (w 0xa5c014802512ed 0x228401380610f1e 0x1843c782970aee 0x28fc04d8678804b) (w 0xbdc52582fb0762 0x9412a882f0ef2 0x56c0704027802e 0x12841204029816a)) (q (w 0x9543ef402b89a6 0x1f7c05187ce80bf 0x5c4a040619016 0x5c52d407f804a) (w 0x20e00b89528103 0x17ea042c0170bb1 0x5c2ff40a3802e 0x3f600b85e081db))))) (q (q (q (q (w 0x19e012801700cd 0x54601280170bc5 0x54e00b80250bed 0x5d601280171421) (w 0x6460128017104d 0x176a0d6c0250ba5 0x5c52941c9804a 0x942eb41cf804a)) (q (w 0xe0128002841f 0x28fa10bc0250bbd 0x25d2115c025002e 0x945304239804a) (w 0x98600b8ac48483 0x66a151c02514fd 0x2b8a0cdc017004a 0x2902157c025002e))) (q (q (w 0xb5215ac025002e 0x9416742b9802e 0x945a442bd802e 0x5c52242bf802e) (w 0x5c0e342c1804a 0x9403a41c7804a 0xb3e012839480eb 0x1d42080c0170201)) (q (w 0x14fa16ac025002e 0x7ba16bc017004a 0x4420f7c017004a 0x5c0aa4111802e) (w 0x4fe012813e82ab 0x422022c0170089 0x8ea084c025002e 0x84a11dc017004a)))) (q (q (q (w 0x11a109c017004a 0x9ba023c025002e 0x492137c025002e 0xac2092c017004a) (w 0x5c2158c025002e 0x9402e4017802e 0x1760a98082804b 0x16aa0b8c1ad0105)) (q (w 0xa1c20542d99096 0x25c413084b885bb 0x5742c1808285c7 0x3c40142e582be) (w 0xbce3fc8c0708c6 0x14da17ac05f136d 0x29453d42f78a62 0x12e41d4878485f7))) (q (q (w 0x1cc439789bf0dc6 0xc062968b690b62 0xff2181ca030fb1 0x19ec0c843058856) (w 0x2410885c6860f 0xa7413e40e781ce 0x9f62458b648423 0x2f442585a10421)) (q (w 0xc364e484908613 0x10a446a81f701e1 0xc76183836a81e3 0xc860ed81d90425) (w 0x15ac442891705b9 0x14b42ad87c885bb 0x17d40ba43258ffe 0x1d603a8844864f)))))) (q (q (q (q (q (w 0x232c03c84c50649 0x142c125801a864b 0x2942c389a88037 0xcc628588cb0f92) (w 0x2ec05a84a500dd 0x26a4291833104f2 0x23340c087251436 0x232c3e482a10b22)) (q (w 0x142c2c987230d9e 0x97c52180aa80df 0x28843ff82c500de 0x1be46587c90542) (w 0x1bc13a825f0399 0x1f2415088cd0302 0x17b439186cf1196 0x1be28585930e52))) (q (q (w 0x1ffc01787010155 0x172c0fe886d020a 0x92c192806f100a 0x2ee16288cb0f92) (w 0x201405d85170009 0xa8439c40bb80de 0x16a406f85190256 0x20142e580bb0b4e)) (q (w 0x124465832500de 0xc9403788050b96 0x262c26287fe80df 0x92c2b186f3137e) (w 0x232c3e480a509fe 0x27ba037c06f1002 0x13745328563008e 0x1a02023c5250f0a)))) (q (q (q (w 0x53407240bb8006 0x24143fd40df828a 0xa74106823281cb 0x1ba43e341058072) (w 0x151c3fb850109aa 0x170c17f852301ce 0x118400e87f50b8e 0x516007806f08c6)) (q (w 0x164426784d5049d 0x514007806f08c6 0x164426780c4828b 0x3160a2807908da) (w 0x118c03c800f00dd 0x5363fb814588da 0xaf43e384cb0fc9 0x11a43fa874f0dd2))) (q (q (w 0x151c0a6806f028a 0x171c2e182ff01ce 0x118451989a3003a 0x744fb859a803b) (w 0x93a00ec50b018a 0x7406285911342 0x41c3e340e7828a 0xb2c2c582930036)) (q (w 0x314007807905d6 0x39c0a2801d0156 0x6c3438a328037 0x6e230814d01ce) (w 0xb2c52e84330dad 0x29400e80ab0a16 0x3c037801b09b2 0x29400e8156818b))))) (q (q (q (q (w 0x6e03c801b09b2 0x1fd200ec1450f8d 0x31400d40e7828a 0x164400785cc8037) (w 0x6e45b0401b8036 0x32c14840c58976 0x6244438b610002 0x15a424a83128003)) (q (w 0xb9c00082d103fe 0x118406285230b92 0x196c36781490376 0x1ca42f68723137e) (w 0xbdc0ba86350c42 0x164407287251436 0x28cc285803b01ce 0x6c037846508d2))) (q (q (w 0x600d806f08c6 0xb9c24a82950629 0x26a442285230b92 0x1c943948a1b0bda) (w 0x92c230850b0b26 0x6c5198001003a 0xd6c5f0817e8003 0x79427a81b706e2)) (q (w 0x12940f9884f10fa 0x217412f81230052 0x306c0bb401b801e 0xa614a819d0156) (w 0x12a40c088b307d5 0x262437480a90db2 0x6c3f7852307a2 0x108c014825f0236)))) (q (q (q (w 0x133c406800f00de 0xa8426a87d10496 0xbb41e481528077 0x18f4062c5670be2) (w 0x19142f686f30dee 0x2436f89bf025e 0x148c2a485471312 0x1f4412584cf101a)) (q (w 0x255c06240e589aa 0x17b437986f70c7a 0x262436f89bf0c8a 0xc9a062c2950496) (w 0x19142f686f712ae 0x18fa073c2950dbe 0x2f44bb87ef01aa 0x17c43838013015e))) (q (q (w 0x255c1738153109e 0xa54125819d0c7a 0x394014825f0542 0xec06285310a5e) (w 0x203426a87d1001e 0x3d42fe40d5899e 0x54c05780c304b2 0x17c42f98279041e)) (q (w 0x1a7437b81810306 0x354339866f0c82 0x14c407384bd066a 0xa412f80c50a5e) (w 0x133c406819d0ec6 0x13543e882950496 0xec3fd83d70542 0x217a014c00f00de))))))) (q (q (q (q (q (q (w 0x219c267880d09aa 0x8d405340298052 0xa601489148077 0x25c403b81b3008d) (w 0x1b9c0a183190c5e 0x18ac18586d90de2 0x29e33c860f150e 0x25c403b820f154d)) (q (w 0x31636c86f10972 0x35626280290edd 0x35401485cd0995 0x98c032819081ab) (w 0xae4140830e80cb 0x3240e3891f0c22 0x3545f7876304a2 0x1d8439b85ed007a))) (q (q (w 0xc9440d87311232 0x10da072c7fb0052 0x1cc434f83e90226 0x269a07ac72f0cd2) (w 0x1140e841078656 0x46e40d8763036a 0x46c19683290955 0x1b3c34280e50a1e)) (q (w 0x24640cb87331436 0x2fbc40d803d01ea 0xc94398869f020e 0x3543f787fb0052) (w 0x148c48480a481cb 0x26a43ae87d08247 0x46c40684cf0246 0x1d8c07280850a1e)))) (q (q (q (w 0xccc3998a1b0d9e 0xf407a8919032e 0x1a7c0838bef1036 0x1fec01483250e62) (w 0x1f42072c0d50fde 0x14cc1d188cb14a2 0x246450d819701ca 0xa440d87310e66)) (q (w 0xa448d881a81cb 0xa440d803d01ca 0x40c0148242807b 0x34c17c80d5007a) (w 0x5c2014c0d50052 0xf61b3836303b2 0x35626a8591044d 0x3542c883e301a5))) (q (q (w 0x24c08980fa81a7 0x29a404980b281ab 0x19542f783e9086e 0x1c8c38e87270d3e) (w 0xdac0d4409387a2 0x1a540c8852508d2 0xc1078077018a 0x50c12c83290656)) (q (w 0x17940b489bf1436 0x1c8c39288bf0e9a 0xf44482850b0292 0x234c05a8706818b) (w 0x181c12f842f0542 0x2bc0ac80e081cb 0x1d141f484990182 0xa8446989ab01c3))))) (q (q (q (q (w 0x24644df85ef085e 0x241439187270d3e 0x34c007806f07a2 0x39405284c50002) (w 0x24642f780e081eb 0x93c39187270d3e 0xa8421788d3120a 0x131400080f507a2)) (q (w 0x1644069800f00de 0x24e30d809281c3 0x1a541b5807f09dd 0xc6c30582cd0126) (w 0x10d4391869f07ce 0x1fe1e8871d0caa 0x20c34682b506d5 0xc6c54f860b00fe))) (q (q (w 0x10d4391869f07ce 0x1fe1e8871d0caa 0x13641b580930d29 0xc6c285807f006a) (w 0x1a7c32a83e7086a 0xf2c48287230e3a 0xf4406b849701d6 0x384069800f00de)) (q (w 0x6c01a407f8156 0x6e15084270a46 0x26a401ac0c50f95 0x286c47e88d30036) (w 0x142c39187250d9e 0x1bc2c88427120a 0xffc26280d3001e 0xc5200dc07f01c2)))) (q (q (q (w 0x158c1498495045e 0x71c13b81530ad2 0xfa451c80af0106 0x286c2f68acd0a16) (w 0x1c9439486cf0d3e 0xb44482850b0e46 0x11941e882c505a6 0x34c007806f08d2)) (q (w 0x6c070842317d6 0x142c422803480ff 0x6400a83ec806b 0x17b4062897a802b) (w 0x1c8c34f80150e52 0x9e2049c59707a2 0x125404982931076 0x286c367850b006a))) (q (q (w 0x1c8c34f80150e4a 0xfa405783d10b2e 0x2fac46983ff098a 0x1a7c07084230036) (w 0xf4403f85970e46 0x56069800f00de 0x6e0528c451209 0x266a01ac0910515)) (q (w 0x1c3203fc17912c6 0x1c2c41f88ab004e 0x24e2a481ae804f 0x31614d819d0cc1) (w 0x188414384050195 0xa6406e817504b2 0x1c4c430806b018a 0x22ac17888d11236)))))) (q (q (q (q (q (w 0x4d418b406b8e16 0x22c18840c5861e 0x17b4385883f05de 0xbb4144408b8e2e) (w 0x3c3e940d3834a 0x4843f640d78f92 0x3043a287f881bb 0xa7450f89eb084a)) (q (w 0x3d631280d481c3 0x21c034883915cd 0x1c2c48b87131436 0xca401289b680d3) (w 0x1bb412b8288810f 0x46e2e88b0681f7 0x30ca090c2ef0321 0x200a082c42b020a))) (q (q (w 0xb62091c06f12a2 0x21540c284f50566 0x13fc40084a10a82 0x2f4586412f89fa) (w 0x5164198036826b 0xc33e83e10802 0x1ee407d809b035a 0x59409a87d905d2)) (q (w 0x1d4c4cb84ab0302 0x1c2c41f88df07c6 0x1c3433c87150bde 0x4d603788030aee) (w 0x2dc13d8a770159 0x1c34332818103ee 0x20fc3dc80c105d2 0x6b2056c5770e16)))) (q (q (q (w 0xb9408882ad02d6 0x2de286850f02be 0x59405b87b10629 0x1ee404d80ad095e) (w 0x199446f82e90dfe 0x1c542f7870b107e 0x1c3433c87170bda 0x63c100409b8aee)) (q (w 0x7ac50b802305ce 0x4bc23887ff1096 0x181c04d87d904be 0x4d427e84ff1002) (w 0x15dc385883f0ea6 0x26e0378803100e 0x63c1cf823b0f91 0x7ac0f180230f5a))) (q (q (w 0x1ffc425803f0042 0x13fc09784711002 0x286c3a984fd0a1e 0x1c5c2f6871310c2) (w 0xb6c03788030aee 0x265c0c088228047 0xb6c03788030046 0x212c02689968047)) (q (w 0x2f4586854f0302 0x9543ec802305ce 0x200c403809b04a6 0x1bc401829700de) (w 0x13609188048047 0x2f43c840238046 0x80c10384b08137 0xf54059861901fa))))) (q (q (q (q (w 0x22cc46f83e707de 0x80c1038996815b 0x1ffa05bc06f1006 0x1e4449b87c9031a) (w 0x58c0fb80b502b6 0xfa44cf802d0482 0x218438688b30ea6 0x1bc40185790e26)) (q (w 0x2443dc40c18fce 0x185c44780c10166 0x2dc15c80a30106 0xb143a980ad0652) (w 0x1c2c41f870d0246 0x1f9c03788030af2 0xcf400440918046 0x2af4212801f0826))) (q (q (w 0x1f64016846104be 0xb14164811914d2 0x1c542f7870d1166 0x7dc5058116803f) (w 0x200c2bc870d11be 0xdec19587e700de 0x2014403801f0122 0x1bc40185790246)) (q (w 0x200c14b80230fce 0xa5c401401f80de 0xb54494402d80de 0xc440bc815f0123) (w 0xca410782a2815b 0x57c5348929093e 0x2b4176850f0122 0x1d4c33c800704ae)))) (q (q (q (w 0x1c542f7870d003e 0x1f9c2ba87170bda 0xb4011806f1006 0x2b60af87b48123) (w 0x6543ff80730f91 0x724065828d0346 0x22c28780a30c42 0x15ac385883f0ea6)) (q (w 0x2b41e983cf07aa 0x17b40168091019a 0x15d438a85ef0e2e 0x1f9c00f806f1006) (w 0xb92045c50d0046 0x25c0fd81310a0e 0xaac15480fb02be 0xba43dc8311061e))) (q (q (w 0x237c3a9829704aa 0x1c2c41f870d0cca 0x22c2ba87170bda 0x8c3f3806f1006) (w 0x1e8413a4023803e 0x1832048c06f1006 0xc0c11c81d7030e 0x31411782e702be)) (q (w 0x26a44228bbb062e 0x1bc40187530496 0xb4048829d0f92 0x8c3ec825f05b6) (w 0x1c5c4028a1b0bda 0x15d4589870d0e26 0x1bc401801f0116 0x22ac4798026803f))))))))) (q (q (q (q (q (q (q (q (w 0x7c17585790e16 0x200c14b806f1006 0xf54115402380de 0x8b4147402d8ad6) (w 0x22e30e81531562 0x1b4201ac0950069 0x184c01a80b30232 0x234401689bd0116)) (q (w 0x17b4504891d0b66 0x1c2c38b88ab107e 0xa5c00f87e70afa 0x1052016c06f1006) (w 0x1b143ff403582b6 0x282448d806b1466 0x1c2c02a88ab061a 0x23ac3e486a90606))) (q (q (w 0xb6c016809b1046 0x1bc40182f1009a 0x1f6412f801f0b5a 0x129444b401f8046) (w 0xb611282d68047 0x32a026c52b0a6d 0x187c31d81a700c6 0xf7c14487b9041e)) (q (w 0xf7433c883f07ae 0x15612a870d0e16 0x18e1b3836302e1 0x1f7a035c0791031) (w 0xbc014406f8156 0xc2048c0150117 0x1022018c2ff05fa 0x2aaa04ac3d70f4a)))) (q (q (q (w 0x1ba204bc2c3021e 0x2443f487c513e2 0x39405282f9098a 0x131413280788147) (w 0x25a056c0e50a16 0x97c2b8809f02fa 0xfe413e8031001e 0x1c8c36784ab0646)) (q (w 0x142c056841f0b26 0x22c07284c50146 0x1bc44eb808a8063 0x29427f827102e6) (w 0x22e26280e51012 0x50c32a81b9008d 0xd9c2f282570dce 0x1c9438e86f106ca))) (q (q (w 0x24144eb81a9014e 0xa411180d707ae 0x1f1c3e68743005e 0x39401886e9003a) (w 0x394052808b07c6 0x740178866803b 0x11a00ec27101ca 0x694373865516be)) (q (w 0xd9c12b828504fe 0x1c7433886f106ca 0x29c2f2801b0e4a 0x28d44a689d70352) (w 0x334014850b014a 0x1fac3a5859b003e 0x7426287e901ca 0x6e048802f0062))))) (q (q (q (q (w 0x7626e832109b5 0x247a017c21b0fd1 0x7c233802f07a2 0x27442e680f10206) (w 0x6c0558079098a 0x334519891e805f 0x2ac03c80f10206 0xc600d84c5005e)) (q (w 0xc401480011241 0xbc00d80ab00f2 0x142c00840019196 0x23542e58029002a) (w 0x46000801b1196 0x2bdc13c8b8707f9 0x2e400d81f706a6 0x2f421682a1047a))) (q (q (w 0x40088a8f0b96 0x3c00f40018542 0x211c18e8434801f 0x1b64317832b0042) (w 0xafc13580c90506 0x2b6404a86790c56 0x5612a8aee8023 0x2e1a005c0010015)) (q (w 0x26c4b08ad5167a 0x18a00dcb99072e 0x1f7c40880f901e6 0x46a014c0010ebe) (w 0x84171402f8002 0x11e00085d08063 0x27d200dc01b0841 0x8c2031c1af0b7e)))) (q (q (q (w 0xf7442b83df035a 0x403040798cf2 0x22e1b5843880c3 0x1fb2048c0011015) (w 0x43fc40978002 0x27e00088168137 0x173a051c0011021 0x43e740a58002)) (q (w 0x2ae0008bcc814f 0x1b4a056c0010e41 0x454540b38002 0x2e60008a84816f) (w 0x36a060c0010499 0x412e40c58002 0x5e00080168197 0xbd202fc00100bd))) (q (q (w 0x417940cd8002 0x36e00080dc81af 0x21ea000c00101c1 0x24405189c3178e) (w 0x110c00f40dd8396 0x39614b80a281c3 0x13a078c4a30355 0x6416a404f8916)) (q (w 0x6600c81ee81fb 0x27a067c319019d 0x1040224103979e 0x1162b5813e8083) (w 0x7a087c2950475 0x115400f411788a6 0x7e222801e8233 0x3208dc43106ed)))))) (q (q (q (q (q (w 0x164424400d8862 0x106021804080b3 0x10e14b8295014d 0xa240d1896300f1) (w 0x12bc286803680f3 0x6b433e8079095a 0x20fc46f82890346 0xf7438b85ed0e16)) (q (w 0x1c3433c83df07a2 0x6840a840378aee 0xce4342868b041e 0x544088814280f3) (w 0x1e434586830162 0x24a419480710672 0x17bc3898861174e 0x12aa03cc5770e2a))) (q (q (w 0x9bc33f814513b6 0x4be4ea89768247 0x4a2098c4ff0145 0x642094c3350652) (w 0xaa4156815501ee 0x57c0ae805c826b 0x16ea09fc31100bb 0xaec0f6414580be)) (q (w 0x8142d8414d83d2 0x5a0abc56b08ce 0x26a0adc0c9018e 0xcdc008416384d2) (w 0x5964cd80968023 0xa41648ac1002d 0x136c0e0801d06ca 0x28c09884dd03b6)))) (q (q (q (w 0x21b408f401d80de 0x16a410c80e1003e 0x514037401f8b4a 0x136c01e84dc81c3) (w 0xf626c81310382 0x1b1444d854d02dd 0x20fc2318100823f 0xbb40904101922e)) (q (w 0x51623481908243 0x84209ec1410279 0x414021416f85c2 0x5ce05285a882e3) (w 0x16a0bbc32f0609 0x2f40fb817700b2 0xf2419340598442 0x255c422804d0026))) (q (q (w 0x19142f686f1038a 0xc8c25986d511be 0x10ac41183f90302 0x5bc053824b03ee) (w 0x16442582e1017a 0x16609880a302e2 0xeec5d782e7021d 0x190408d86750de6)) (q (w 0x14bc0df84f70c86 0x2a40ce85230a62 0x21540c0820b0122 0x29c12581f71046) (w 0x16842ce830903f2 0x3c619884b08ae 0x1240e08171014a 0x2f40bb404980b2))))) (q (q (q (q (w 0x2a61788ac680b3 0x208c0c0826707f1 0x2f605e842b03ee 0x9540b7c2e9006d) (w 0x12605e804882e3 0x124002845700b1 0x4f40ae890e8093 0x17bc38688df0246)) (q (w 0xcd438b85ed0e2a 0x15e43858917080e 0x3ac1e5805c80b3 0x34a05ec499092e) (w 0x127a069c02110c6 0xe1c042405d80ba 0x8e429481910032 0x28c01481db007a))) (q (q (w 0x3dc37181c10262 0x6603780f301f2 0x28e2014c83717ad 0x4544de403d87a2) (w 0xf40aa82cf0622 0x1c5c2f6870d1166 0x2f2a042c3d10aee 0x1842079c2db04be)) (q (w 0xd044ff40f780be 0x11ec1d4843481f3 0xb041588adc822b 0x5ca091c3290392) (w 0xb6c2d3413d85b6 0x1c7c5e480b482bb 0x97c09e839b00b6 0x4f6052815d11ce)))) (q (q (q (w 0x232014c2df0051 0x20bc23380ab03aa 0x64433d8527134a 0x4fa055ca090112) (w 0x16c19581f902aa 0x118400f839b0eda 0x21ac3ee80850b6a 0x239c27e80ab0eb6)) (q (w 0x14c50480890322 0x1c5c2f6870d0dc6 0x7c05480e4803f 0x2c01480a50aea) (w 0x7e41b8049027a 0x169c2d281170009 0x294054886b117a 0x20dc09e801f0016))) (q (q (w 0x7c0e58272803f 0x2dc2d9401f8016 0xa600f800b05f6 0x29a433c809901f9) (w 0x26c06b83cf03ea 0x11cc5344053812e 0x3c4047801701fa 0xca40b383a100a6)) (q (w 0x12b40d9804d0ac2 0x136c26e80970956 0x17bc2db80a70dc6 0x1ccc39a86cf1436) (w 0x12401487310e5e 0x7c05182fb0262 0x17bc029405b8016 0x1cbc39a816b0492))))))) (q (q (q (q (q (q (w 0x179c06e82b715a2 0x4c404d80d711ba 0x1a12029c0a30122 0x6cc0b3810b0c66) (w 0x12b44ef84dd0b6e 0x26fc3718a1b0956 0x1cc439787330d9e 0xc0402983ff0052)) (q (w 0x2c17d81310092 0x7c051805b0122 0x29a45508082803f 0x11b43bc814a8053) (w 0x24b40a540538fca 0x128400580490682 0x15f4385883f003e 0x2c00f8053052e))) (q (q (w 0x1442940538092 0x1657d8119022e 0x70c56e80f500c9 0x14504899108ce) (w 0x16e2ba870d0cd2 0x7c052800b0a66 0x26c4002405380a6 0x14c00f80a50016)) (q (w 0x238402d4053906e 0x1c2c38a88ab0bde 0x2a4c4d8405b8aea 0x2c024800500b6) (w 0x14e029801f014a 0x3da02dc4110009 0x49c00088eb088e 0x13ec2d185170256)))) (q (q (q (w 0x19a421a836109e6 0x16c398872f1232 0x2bec00283d108ce 0x148c0248097014a) (w 0x2c29680910942 0x38202dc01f00a6 0x141e884670f52 0x25c00f80a50016)) (q (w 0x19602d80530092 0x29400584670009 0x2940024083803e 0xc7c3b54005803e) (w 0x1040b681150226 0x23dc1f6843514ca 0x74c3348a1b11ea 0x274367869f137e))) (q (q (w 0x1cc4397873302ae 0x141e885b113b2 0x7c26c800b0106 0x16c02480970382) (w 0x1602980650122 0x1bd2005c5090259 0x2bfc012401f8a12 0xb2418840538ad6)) (q (w 0x7c41ab405b82be 0x1fa41e383cb019e 0xd1406c898b108a 0x1400780f30f8a) (w 0xc8c02489f10fd6 0x97c16d8275161a 0x3ec087805480cb 0xba412a80370016))))) (q (q (q (q (w 0xa5c0c080650faa 0x12c4b380ff009a 0x237c3a587eb13e2 0x1c4c4308a1b0e1a) (w 0x17b43858917107e 0x1400785750e2e 0x1c40ba400b8092 0x259c07f8087009a)) (q (w 0x286c46f870b09fe 0xf4438a85ef0e26 0x1c34459800b1116 0xde002800f0aea) (w 0xdac34880530cf1 0xca40a680e90872 0x2bc49480eb161a 0x1f740e182db04be))) (q (q (w 0x1c542f78669006e 0x2c445803d07a2 0x3c2ba870d1166 0x2c1e88719000a) (w 0x1400785750e1a 0x1fa402c80308017 0x4dc3a280c710aa 0x1d2c00787e508c6)) (q (w 0x245c3898861052e 0x622018c5750e16 0x14201bc16501f6 0x1434088805d0abe) (w 0x11a40a98631006e 0x8403f80bd021e 0x172417387a90fd2 0xfc10a82a700c6)))) (q (q (q (w 0xa5c3a582db04be 0x218450d870d11be 0x17b4385883f0e26 0x17bc00780eb0e2e) (w 0x1400585750e2a 0x4cc01840378092 0x97c2d68049006e 0xa2018c0050016)) (q (w 0x143c2318b1d047e 0x227201bc7f501d6 0x2c7444f81010ab2 0x494454404b922e) (w 0x12c075850f00f2 0xf448b84ad006e 0xf441f383291116 0x9dc0c082930f52))) (q (q (w 0x17bc1f480af161a 0x1c2c38a88df1166 0x97c16d85750e1a 0x14005800f07a2) (w 0x13c00440318062 0x261538063157a 0x97c01f82150062 0xc6002800b05b6)) (q (w 0x64c59380e3098d 0x1fa421d85410942 0x954385816f107e 0x1d2c3ea8575052e) (w 0x21c0ba4037801e 0x1a4406a808a8097 0x19e412a80530c4e 0xfa4445803d0cd2)))))) (q (q (q (q (q (w 0xf4445983e70652 0x17bc03884d901d6 0x3c2ba870d0e2a 0x2c0248037000a) (w 0x1e42005c031000a 0xc616d825f016a 0x1afc1918765113d 0x2fec33c826b0666)) (q (w 0x1924018806f00be 0x35c01c829d09a6 0x3c024809707a2 0xc6005809b000a) (w 0x6041f488b50959 0x97c3c88275015e 0x12404b83d105b6 0x2c14e8005001e))) (q (q (w 0x9d40c580b4806f 0xa7416d825f0f22 0xba40088bfa807b 0x24401e806f00be) (w 0xf4406b81c10062 0x140078049012e 0x12b2008c00b0136 0x2bc0194031846e)) (q (w 0x6040c38b0d0052 0x6b42f980130062 0x92c12c8257041e 0x7c10984348063) (w 0x18bc0648a69009a 0x25435f86f10d96 0xc433c89b70c56 0x35c0e080b30652)))) (q (q (q (w 0x26c024809707a2 0x4c400880a70086 0x14007800b0146 0x8241958122803f) (w 0x6540cc80c70c5e 0x54315860f04d6 0x7c037805f03ce 0x26c1e881c10146)) (q (w 0x140078049012e 0x2c00880a70086 0x8e40cc81e6802b 0x16c4ab889f058e) (w 0x29ac33986c1076a 0x1ea4037805f05d2 0x25c04d83d10382 0x92c021800f0092))) (q (q (w 0x440538005002a 0x4c09740158016 0x6b428785f10052 0x4e12c82570062) (w 0x31c1958a690335 0x1b04177863f0d96 0x19e44db809504d6 0xf440e080b9057e)) (q (w 0x39c04d80910252 0x34c12586e90a5e 0x12a434e401f8122 0x1b0434f864107ce) (w 0x34c00f850f017a 0x2440ce83d10382 0x7c009805e803f 0x54048819d0252))))) (q (q (q (q (w 0x7040088043014e 0x12404b83d101ae 0x2c04d8005001e 0x2c3408e800c8023) (w 0x133401d80bf03d2 0x106425180d11756 0xd040078abd006a 0x36212825f05b6)) (q (w 0x1534501803b1765 0x340d782fd0576 0xb6c12f8073084a 0x2a22006c341000a) (w 0x19c40ee81d90032 0xba405183b50e0a 0x512009c24b00de 0x14a4087401588ca))) (q (q (w 0x1b2450d82b50bda 0x5405e86c30d7a 0x53c00982c702aa 0xba403980a702c2) (w 0x704006806f00be 0x12404b801107a2 0x28c0988005001e 0x15041d2400d8016)) (q (w 0x1d5408d40138942 0x17b41238074802b 0x1ad435c86411436 0x6bc21a821d0d66) (w 0x13f400a89c508c2 0xd845c184f500ae 0x3e403681930076 0x10c053824b0682)))) (q (q (q (w 0x128403782e90026 0x70400687a90a82 0x12404b801107a2 0x360058005001e) (w 0x14943748037014d 0x3404881310146 0x10400e40138016 0x24406285250346)) (q (w 0x1c403782e90146 0x1b6437386530652 0x9ac36586bd0dde 0x33406d860f0ada) (w 0x25c1e8801300be 0x34002800f0092 0x85400440138016 0x4416d825f007e))) (q (q (w 0x12b2004c0050026 0x7840ac84b900fa 0x193c0aa80010672 0x64409a80af0d16) (w 0x3ac1f4815100ce 0x1a9c34d802100e2 0xca433386730d82 0x18442c88610656)) (q (w 0x9ac3088679136e 0x1bc02f82e90c1e 0x24400984d90012 0xffc1e881c1001a) (w 0x12400580970022 0x27e2000c005001e 0x504183400589a6 0x2b1c11483ab06fe)))))))) (q (q (q (q (q (q (w 0x2f5414f808d134a 0xba004c0011026 0x2e000802b05fe 0x1f42006c0010fc1) (w 0x43fd40118002 0x56000881a8027 0x1fba00cc0011019 0x4023401d8002)) (q (w 0xa6000809e803f 0x1d8a015c0011025 0x443340318002 0xde0008bd48067) (w 0x1a8201dc0010159 0x447f403d8002 0x1060008102807f 0x942021c0010181))) (q (q (w 0x406540478002 0xbe000802e8093 0xd72027c00112fd 0x24c02140018002) (w 0x10e5a382a7037a 0x10a029c13b0869 0x25c40ef4043803e 0x149428084dd12d6)) (q (w 0x65c5800080ab 0x3400a80270aed 0x1de2013c3ff0002 0x15dc38588ab007a) (w 0x9c000800d002a 0xc40b8800e8003 0x27b4000800d0032 0x98404083468003)))) (q (q (q (w 0x7c3004027866a 0x1661ef82ae80af 0x64c07c892b0025 0x2441789830a46) (w 0x237c00a800d0002 0x20fc455870d0dc6 0x16e4f685770e16 0x22ac00a89910019)) (q (w 0x16c4f685770e16 0x47c0cf801c80b7 0xe0c02c405d801e 0xb242b483f107ba) (w 0x92c0198041006e 0x4402b804f1776 0x16c12a800f00ba 0x1c3446f800d0002))) (q (q (w 0x1c5c2f687131436 0x19e2000c9ed0aee 0x3c000801307ae 0x1c34006805b04aa) (w 0x614b89ed0aee 0x3600a80471179 0x1062bb870b1156 0x8540de80df0219)) (q (w 0xe401a80230a8e 0x8c1224035853a 0x12011c4a10a82 0x22bc00c85b30a46) (w 0x3c00a8009008e 0x1b8c38588ab11be 0x254414b85770e1a 0x3c00a891b007a))))) (q (q (q (q (w 0xa5c2bb870b1156 0x2544006400592a2 0xd2004c70b1156 0xfa4084842508c2) (w 0x1c4db82571252 0x1c3433488b30e16 0x741e8850f0a1a 0x24000825f0036)) (q (w 0x254414b8577000a 0xb7201ac4fd0066 0x41400e825b04c2 0x844db825704b2) (w 0x245c38988610062 0xf5c14b85770e16 0x8600289510026 0xd401080230031))) (q (q (w 0x427e80330012 0x144a882970aee 0x254414b80408013 0x258c0c44023800a) (w 0x85c10786370242 0x26dc003832904ae 0x237c03b84ad0956 0xd600f81b0800f)) (q (w 0xf4401180070032 0x412f801b003a 0x286c385870d0062 0x1c5c2f6871310c2) (w 0x6ec4a882970aee 0x12a003c009000a 0xc40158037009a 0x96c034800b0037)))) (q (q (q (w 0x6400a8105003a 0x4c01083d702f6 0x40028009000e 0x1c4c50d870d11be) (w 0x15dc38589171156 0xae2002c951052e 0x41528bbb00a2 0x1e4a8824b0062)) (q (w 0xbc00c80491311 0x143c00382e7008e 0x1c4c43080330a1a 0xa5c2bb87170bda) (w 0x264a880050022 0x54023895f1235 0xe0c003400b801e 0xa9a00cc6f50956))) (q (q (w 0x4005800d003e 0x2e4a8824b052e 0x9a006c91d0029 0x12f40c182ef04b2) (w 0x67425680190e22 0x4c41f88610062 0xfc29183a70016 0x243898a1b108a)) (q (w 0x1c5c2f680050022 0x1c3446f870b1156 0x564a882970aee 0x5d42308045136d) (w 0xbb417785c905ae 0x3c2d6852305ce 0x97c41d88228033 0x5400c8bbb058a)))))) (q (w 0x34000800f07ae 0x237c291800b0026 0xfc42283a71156 0x19a43898a1b0012) (w 0x17b4018870b0e1a 0x4414b85770e2e 0xc951000a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1745017),(1,1842008533760098308),(2,1384569),(3,96718530023543831987060777),(4,991341),(5,115464222761379177232474153),(6,210023767572567),(7,2089050),(8,11275305000),(9,14362312790),(10,991335),(11,36270652577777240387076114),(12,8377491897888442005269665586601988),(13,68628860090614460460292229384815362078),(14,14228095060),(18,218257487716356),(20,1015928),(22,49183991702506676426975589881530843166),(24,1015813),(26,140203236450491),(29,17047535736),(31,1657417030171476076),(33,140203504885947),(41,12765556771658043482139),(42,896376798298293305053200990252),(47,12483231795),(51,222656339492894),(53,17046683768),(55,12483231802),(59,1657521482702315599),(61,563009333156814898),(67,15238798580670903394308),(72,15436021862),(75,14228062292),(77,14362280022),(80,127242468005662085500534803),(81,15704457322),(83,11275272232),(91,17046634559),(93,1463706165060976644),(103,3763514136291501989957),(107,14362280031),(118,1823999633479925764),(130,1745065),(131,186922815889485),(161,233653469503535),(163,1925351),(164,1024036),(169,213860246470686),(173,36270984673224758609068055),(177,7895769479479055573042),(186,217708537167902),(212,4612172458870298001482),(217,202317522362413),(224,983045),(231,225330175238654026754770034692),(267,1823994135250616324),(301,1540281106178940959),(310,56826565858343750584852921065794584580),(344,1783477685348655150),(346,8376907545761727824965852404867076),(350,4612181473215975243780),(381,128651384258671),(559,572025879535648830),(628,68726389440559),(754,1024068),(756,68726859595856),(758,3547457),(801,3481897),(810,3383643),(817,3383611),(820,3416411),(871,3449189),(883,3481963),(884,60480388128809),(974,195721459228708),(1058,202317387923497),(1085,199018987479082),(1088,1342104578082299938),(1109,3383679),(1113,3416405),(1122,25502392379),(1135,3416421),(1154,3113085),(1158,190221619224602),(1163,3383639),(1164,3449175),(1190,25502392427),(1192,1024121),(1247,3449191),(1259,27985420396),(1271,178126521458757),(1293,3481969),(1315,68724980146226),(1326,68726724976666),(1357,199018987479114),(1369,1558295504554115098),(1484,14430150852),(1546,1657393389731930160),(1548,1613949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475784 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1c26c81870059 0x74083825b0036 0xf5c00a80190002 0x4c00685ad001e) (w 0x211429183a70016 0x140088009007e 0x190c45589170bda 0x237c45986691436)) (q (w 0x1c34389870b0e2e 0x254414b80310aee 0x702002c0290003 0x17c52340078002) (w 0x26000800500de 0x1dc1548167039d 0x26fc50d8663095a 0x1c9438e84e90d9e))) (q (q (w 0xba452e8a470e46 0x1bc02f88c50596 0xec007850b0122 0x2e0008005000e) (w 0x36000803b0086 0xc6c008c2590175 0x60c0b185e513de 0x142c06b81490352)) (q (w 0xec007809b07ae 0x29c0008005000e 0x41f1800d020a 0x1ba408280a6801b) (w 0x24400680a30a4a 0x3600080050a16 0x4e1e880531565 0xdac29281b300a9)))) (q (q (q (w 0x1a5403b80170026 0x1b9c0a186550c9e 0x85c00189bf1436 0xcac39187250e3a) (w 0x164c12c82570652 0x3404b807b0bca 0x142c007800b054a 0x400280910076)) (q (w 0x2e25a8003800e 0xa006c50b0009 0x40514015828e 0x2dc22f4017802a) (w 0x14006806b05f6 0x3c00ac001002a 0x1460c8b98801f 0x103c09c81528033))) (q (q (w 0x1954067867d121a 0x1794353836313de 0x25344eb81a90e3a 0xf5c295852901ae) (w 0x5c005800f0136 0x64000800d000a 0x402f401b87c6 0x6c04b807b006a)) (q (w 0x540018001001a 0x4a001c00f000a 0x56c0ba82b104da 0xc04d808704b2) (w 0x14ac294807b02d2 0x1c7432a891907a2 0x241439186cf0f3a 0x6c04b85e50652))))) (q (q (q (q (w 0x400780070016 0xe00b800d000a 0x1c00784690579 0x1bc15a8017000a) (w 0x2414001871d07a2 0x1c0008019012e 0x14007800d002e 0x3bc05880a08017)) (q (w 0x19c07682170186 0x77c327864b004a 0x2c0b38365054a 0x21ec54d821f03fe) (w 0x286c373879d182a 0x1c941c183290d9e 0x24142f485e50e46 0xc00c809707a2))) (q (q (w 0x5c0008007001e 0x22005c00d000a 0x4005809b07ae 0x95c0084009801e) (w 0x17940b1836713de 0x26c1eb80d70352 0x3c00b80070016 0xf8c000800d000a)) (q (w 0x2204043864a801b 0x21ec0b38009054a 0x286c373879d182a 0x1c8c392871d0d9e) (w 0x3404b89050bca 0x2c04d83d70006 0x1400b8001000e 0x1e)))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h46 h48 h49 h50 h52 h56 h58 h59 h61 h64 h76 h90 h97 h100 h105 h114 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u49 := negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u26 := (R u90 Z1269 90)
  have u91 := (R u27 Z1322 27)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475784 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4135,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1073 6),Z2183,Z3380⟩,⟨(R u7 (R u6 Z317 6) 7),(R u27 Z1325 27),Z2419,Z3641⟩,⟨Z613,(R (R Z1581 u91 91) u96 96),(R u56 Z2755 56),Z3837⟩,⟨Z845,(R u6 Z1915 6),Z3095,Z3960⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u7 Z1116 7),(R u76 Z2253 76),Z3425⟩,⟨Z391,(R u90 (R u76 Z1417 76) 90),(R u121 Z2525 121),Z3712⟩,⟨(R u70 Z668 70),(R Z1661 u49 49),(R (R Z2805 u114 114) u120 120),Z3875⟩,⟨Z911,(R u7 Z1962 7),Z3200,Z3988⟩⟩,⟨⟨(R u6 Z259 6),Z1158,Z2317,Z3510⟩,⟨Z474,(R Z1479 u125 125),Z2623,Z3760⟩,⟨(R u7 Z706 7),(R u100 Z1780 100),Z2843,Z3902⟩,⟨(R Z975 u52 52),(R u71 Z2003 71),Z3257,Z4014⟩⟩,⟨⟨(R u7 Z287 7),(R u121 (R u90 Z1251 90) 121),Z2382,Z3579⟩,⟨(R u76 Z576 76),(R u90 Z1525 90),(R Z2724 u61 61),Z3801⟩,⟨(R (R Z789 u96 96) u112 112),Z1852,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3934⟩,⟨(R Z1027 u5 5),Z2086,Z3327,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4153,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1079,(R (R Z2193 u44 44) u59 59),Z3388⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R u27 Z1344 27) u59 59),Z2424,Z3649⟩,⟨Z622,(R (R Z1585 u91 91) u96 96),(R u50 Z2760 50),Z3854⟩,⟨(R Z866 u26 26),(R u70 Z1935 70),(R (R Z3099 u122 122) u123 123),Z3968⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1124 7),(R u100 Z2263 100),Z3446⟩,⟨(R u65 Z408 65),(R Z1450 u61 61),(R u50 Z2560 50),Z3719⟩,⟨(R u70 Z676 70),(R u50 Z1701 50),(R u56 Z2809 56),Z3879⟩,⟨Z925,(R u7 Z1971 7),(R (R Z3207 u122 122) u125 125),Z3996⟩⟩,⟨⟨(R u70 Z271 70),(R u56 (R u32 Z1178 32) 56),(R (R Z2327 u105 105) u125 125),Z3519⟩,⟨(R u27 Z493 27),(R u32 Z1484 32),(R Z2644 u123 123),Z3764⟩,⟨(R u71 Z720 71),(R u100 Z1833 100),Z2847,Z3912⟩,⟨Z986,(R u56 (R u48 Z2019 48) 56),(R (R Z3263 u123 123) u125 125),Z4039⟩⟩,⟨⟨(R u71 Z301 71),(R u90 Z1296 90),(R u48 Z2386 48),Z3596⟩,⟨Z580,(R u32 (R u27 Z1535 27) 32),Z2736,Z3809⟩,⟨(R u1 Z800 1),(R Z1874 u5 5),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3938⟩,⟨Z1037,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3335,Z4117⟩⟩⟩,⟨⟨⟨⟨Z35,Z4159,Z35,Z35⟩,(R u70 Z1095 70),Z2214,Z3410⟩,⟨(R u1 Z370 1),(R (R u27 Z1348 27) u59 59),(R Z2432 u112 112),Z3665⟩,⟨Z633,(R (R u32 Z1610 32) u64 64),(R u56 Z2768 56),Z3861⟩,⟨(R Z894 u114 114),(R u70 Z1944 70),Z3158,Z3974⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1142 71),Z2276,Z3488⟩,⟨Z428,Z1457,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3735⟩,⟨(R u7 Z688 7),(R (R Z1744 u97 97) u114 114),(R u56 Z2813 56),Z3883⟩,⟨(R Z945 u91 91),(R u7 Z1978 7),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4004⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z1215 u96 96) u120 120),Z2362,Z3525⟩,⟨(R u76 Z507 76),(R u32 Z1496 32),Z2682,Z3780⟩,⟨(R u71 Z727 71),(R u100 Z1839 100),(R Z2854 u120 120),Z3920⟩,⟨Z1001,(R u57 Z2070 57),(R (R (R Z3316 u96 96) u112 112) u120 120),Z4046⟩⟩,⟨⟨(R u71 Z309 71),(R u90 Z1307 90),(R u48 Z2390 48),Z3615⟩,⟨Z586,(R u32 (R u27 Z1541 27) 32),Z2745,Z3827⟩,⟨(R u65 Z824 65),Z1881,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z3942⟩,⟨Z1045,Z2156,Z3351,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4166,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1103 70),(R Z2221 u123 123),Z3417⟩,⟨(R u1 Z382 1),(R u27 Z1384 27),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3706⟩,⟨(R u6 Z650 6),(R u1 Z1644 1),Z2788,Z3866⟩,⟨(R u27 Z903 27),(R u70 Z1950 70),(R (R (R Z3183 u46 46) u58 58) u61 61),Z3978⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u71 Z1152 71),(R (R Z2301 u46 46) u61 61),Z3496⟩,⟨(R u90 Z457 90),Z1468,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3741⟩,⟨(R u7 Z697 7),(R Z1768 u36 36),Z2819,Z3896⟩,⟨(R Z950 u91 91),(R u71 Z1997 71),(R (R Z3236 u59 59) u64 64),Z4010⟩⟩,⟨⟨(R u70 Z279 70),(R u57 (R u27 Z1232 27) 57),Z2374,Z3574⟩,⟨(R u76 Z567 76),(R u90 Z1513 90),Z2700,Z3786⟩,⟨Z739,(R u100 Z1848 100),(R u56 Z2862 56),Z3928⟩,⟨Z1013,(R u57 Z2078 57),Z3320,Z4081⟩⟩,⟨⟨(R u71 Z313 71),(R (R u90 Z1319 90) u122 122),Z2395,Z3620⟩,⟨Z599,(R u27 Z1552 27),(R Z2751 u125 125),Z3831⟩,⟨(R u65 Z834 65),(R (R Z1901 u69 69) u97 97),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3952⟩,⟨Z1057,(R (R Z2167 u105 105) u122 122),Z3373,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4137,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1074 6),Z2185,Z3382⟩,⟨(R u7 (R u6 Z318 6) 7),(R u27 Z1330 27),Z2420,Z3642⟩,⟨Z616,(R (R Z1582 u91 91) u96 96),(R u56 Z2757 56),Z3839⟩,⟨(R u50 Z849 50),(R u6 Z1918 6),Z3096,Z3961⟩⟩,⟨⟨Z88,(R u7 Z1118 7),(R u100 Z2257 100),Z3441⟩,⟨(R u65 Z396 65),(R u76 Z1421 76),(R u121 Z2529 121),Z3713⟩,⟨(R u70 Z670 70),Z1693,Z2806,Z3876⟩,⟨(R u27 Z913 27),(R u7 Z1965 7),Z3204,Z3993⟩⟩,⟨⟨(R u6 Z261 6),Z1163,(R (R Z2323 u105 105) u125 125),Z3512⟩,⟨(R u27 Z486 27),(R Z1480 u125 125),Z2626,Z3761⟩,⟨Z709,(R Z1798 u97 97),Z2844,Z3905⟩,⟨(R Z976 u52 52),(R u71 Z2004 71),(R (R Z3258 u123 123) u125 125),Z4034⟩⟩,⟨⟨(R u7 Z295 7),(R u121 (R u90 Z1252 90) 121),(R u48 Z2383 48),Z3589⟩,⟨(R u76 Z577 76),(R u90 Z1526 90),(R (R Z2725 u49 49) u61 61),Z3803⟩,⟨Z792,Z1860,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3935⟩,⟨Z1032,Z2117,Z3328,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4155,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1089 70),(R (R Z2194 u44 44) u59 59),Z3390⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R u27 Z1345 27) u59 59),Z2425,Z3651⟩,⟨Z625,(R u32 Z1589 32),(R u56 (R u50 Z2764 50) 56),Z3858⟩,⟨(R u90 Z873 90),(R u70 Z1938 70),(R (R Z3100 u122 122) u123 123),Z3969⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1127 7),(R u100 (R u76 Z2264 76) 100),Z3452⟩,⟨(R u65 Z411 65),(R Z1451 u61 61),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3721⟩,⟨(R u70 Z677 70),(R u50 Z1710 50),(R u56 Z2810 56),Z3880⟩,⟨Z928,(R u7 Z1973 7),(R (R Z3209 u122 122) u125 125),Z3997⟩⟩,⟨⟨(R u70 Z272 70),(R u56 (R u32 Z1181 32) 56),(R (R Z2328 u105 105) u125 125),Z3521⟩,⟨(R Z496 u12 12),(R u32 Z1485 32),(R Z2645 u123 123),Z3775⟩,⟨(R u71 Z721 71),(R u100 Z1834 100),Z2849,Z3917⟩,⟨Z995,(R u56 (R u48 Z2025 48) 56),Z3291,Z4042⟩⟩,⟨⟨(R u71 Z302 71),(R u90 Z1297 90),(R u48 Z2387 48),Z3602⟩,⟨Z581,(R u32 Z1538 32),Z2738,Z3823⟩,⟨(R u1 Z804 1),(R Z1875 u5 5),(R u57 Z2928 57),Z3939⟩,⟨Z1039,(R (R Z2141 u44 44) u58 58),Z3337,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4160,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1097 70),(R (R Z2217 u105 105) u123 123),Z3412⟩,⟨(R u1 Z373 1),Z1375,(R Z2433 u112 112),Z3668⟩,⟨(R u6 Z638 6),(R (R u32 Z1611 32) u64 64),(R u50 Z2770 50),Z3862⟩,⟨Z898,(R u70 Z1946 70),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3975⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1144 71),Z2291,Z3489⟩,⟨(R (R Z442 u12 12) u26 26),Z1459,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3737⟩,⟨(R u7 Z691 7),Z1746,(R u56 Z2814 56),Z3884⟩,⟨Z947,(R u71 Z1988 71),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4005⟩⟩,⟨⟨(R u70 Z276 70),Z1216,Z2363,Z3528⟩,⟨Z513,(R u32 Z1497 32),(R u100 Z2683 100),Z3782⟩,⟨(R u71 Z729 71),(R u100 Z1841 100),(R Z2855 u120 120),Z3921⟩,⟨Z1002,(R u57 Z2072 57),Z3317,Z4047⟩⟩,⟨⟨(R u71 Z310 71),(R u90 Z1309 90),(R u48 Z2392 48),Z3616⟩,⟨Z590,(R u32 Z1543 32),(R Z2747 u125 125),Z3828⟩,⟨(R u65 Z828 65),Z1886,Z3052,Z3945⟩,⟨Z1048,Z2161,Z3352,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4167,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1105,(R (R Z2222 u105 105) u123 123),Z3420⟩,⟨(R u1 Z383 1),(R u32 Z1393 32),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3707⟩,⟨(R Z656 u46 46),(R u1 Z1647 1),(R (R Z2800 u114 114) u120 120),Z3868⟩,⟨Z905,(R u70 Z1951 70),(R (R (R Z3184 u46 46) u58 58) u64 64),Z3981⟩⟩,⟨⟨(R u6 Z255 6),(R u71 Z1153 71),Z2304,Z3500⟩,⟨(R u90 (R u76 Z459 76) 90),(R Z1476 u125 125),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3756⟩,⟨(R u7 Z701 7),(R Z1769 u36 36),Z2823,Z3897⟩,⟨Z951,(R u71 Z1999 71),(R (R Z3237 u59 59) u61 61),Z4011⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z1234 57),(R Z2377 u112 112),Z3575⟩,⟨(R u76 Z569 76),(R u90 Z1514 90),(R (R Z2721 u49 49) u61 61),Z3787⟩,⟨(R u48 Z743 48),(R u100 Z1849 100),(R u56 Z2863 56),Z3929⟩,⟨Z1019,(R u57 Z2080 57),Z3321,Z4084⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R u90 Z1320 90) u122 122),Z2396,Z3629⟩,⟨(R Z601 u5 5),(R u27 Z1553 27),(R Z2752 u125 125),Z3832⟩,⟨(R u65 Z835 65),Z1905,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3957⟩,⟨(R u6 Z1060 6),(R (R Z2168 u105 105) u122 122),Z3375,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4138,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1076 6),Z2188,Z3384⟩,⟨(R u7 (R u6 Z319 6) 7),(R u27 Z1333 27),Z2421,Z3644⟩,⟨Z618,(R (R Z1583 u91 91) u96 96),(R u50 Z2758 50),Z3840⟩,⟨(R u50 Z852 50),(R u6 Z1924 6),Z3097,Z3962⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1120 7),(R u100 (R u76 Z2258 76) 100),Z3443⟩,⟨(R u65 Z399 65),Z1428,(R u121 Z2532 121),Z3716⟩,⟨(R u70 Z673 70),Z1698,(R u56 Z2807 56),Z3877⟩,⟨(R u27 Z916 27),(R u7 Z1967 7),(R (R Z3205 u122 122) u125 125),Z3994⟩⟩,⟨⟨(R u6 Z263 6),(R u56 (R u32 Z1172 32) 56),(R (R Z2325 u105 105) u125 125),Z3515⟩,⟨Z487,Z1481,(R Z2641 u123 123),Z3762⟩,⟨(R u71 Z714 71),(R u100 Z1828 100),Z2845,Z3906⟩,⟨(R Z977 u52 52),Z2005,(R (R Z3259 u123 123) u125 125),Z4037⟩⟩,⟨⟨(R u7 Z297 7),(R u121 Z1260 121),(R u48 Z2384 48),Z3591⟩,⟨(R u76 Z578 76),(R Z1531 u96 96),Z2729,Z3805⟩,⟨(R u1 Z795 1),Z1866,(R (R u56 Z2883 56) u64 64),Z3936⟩,⟨Z1034,Z2126,Z3331,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4156,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),(R (R Z2195 u44 44) u59 59),Z3401⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R u27 Z1346 27) u59 59),Z2427,Z3661⟩,⟨(R Z627 u69 69),(R u32 Z1598 32),(R u56 (R u50 Z2765 50) 56),Z3859⟩,⟨(R u90 Z876 90),(R u70 Z1940 70),(R (R Z3101 u122 122) u123 123),Z3970⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1129 7),(R u76 Z2265 76),Z3456⟩,⟨(R Z417 u105 105),(R Z1454 u61 61),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3722⟩,⟨(R u70 Z679 70),(R Z1715 u36 36),(R u56 Z2811 56),Z3881⟩,⟨Z931,(R u7 Z1976 7),Z3211,Z3998⟩⟩,⟨⟨(R u70 Z273 70),(R (R Z1213 u96 96) u120 120),Z2360,Z3522⟩,⟨(R u76 Z501 76),Z1490,(R Z2646 u123 123),Z3776⟩,⟨(R u71 Z723 71),(R u100 Z1835 100),Z2850,Z3918⟩,⟨Z998,(R (R Z2061 u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120),Z4043⟩⟩,⟨⟨(R u71 Z303 71),(R u90 Z1298 90),(R u48 Z2388 48),Z3613⟩,⟨Z583,(R u32 (R u27 Z1539 27) 32),Z2739,Z3825⟩,⟨(R u1 Z806 1),(R Z1876 u5 5),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3940⟩,⟨Z1041,(R (R Z2142 u46 46) u58 58),Z3339,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4161,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1100 70),(R (R Z2219 u105 105) u123 123),Z3413⟩,⟨(R u1 Z376 1),(R u32 (R u27 Z1380 27) 32),(R u48 Z2444 48),Z3670⟩,⟨(R u6 Z644 6),(R (R u32 Z1612 32) u64 64),(R u50 Z2771 50),Z3863⟩,⟨(R u27 Z900 27),(R u70 Z1947 70),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3976⟩⟩,⟨⟨Z141,(R u71 Z1148 71),(R (R Z2297 u46 46) u61 61),Z3491⟩,⟨(R u90 (R u76 Z450 76) 90),Z1460,Z2594,Z3738⟩,⟨(R u7 Z694 7),Z1760,(R u56 Z2815 56),Z3885⟩,⟨(R Z948 u91 91),(R u71 Z1991 71),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4006⟩⟩,⟨⟨(R u70 Z277 70),(R u57 (R u27 Z1229 27) 57),Z2365,Z3531⟩,⟨(R Z526 u91 91),(R Z1506 u26 26),(R u100 Z2693 100),Z3783⟩,⟨(R u71 Z730 71),(R u100 Z1846 100),(R Z2856 u120 120),Z3922⟩,⟨Z1003,(R u57 Z2074 57),Z3318,Z4079⟩⟩,⟨⟨(R u71 Z311 71),(R (R u90 Z1317 90) u122 122),Z2393,Z3617⟩,⟨Z593,(R u32 Z1544 32),(R Z2748 u125 125),Z3829⟩,⟨(R u65 Z830 65),Z1892,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3946⟩,⟨(R Z1051 u69 69),(R (R Z2164 u105 105) u122 122),Z3353,Z4126⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1110,(R u100 Z2251 100),Z3422⟩,⟨(R u1 Z385 1),(R u90 (R u76 Z1415 76) 90),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3708⟩,⟨(R u70 Z664 70),(R u1 Z1649 1),(R (R Z2801 u114 114) u120 120),Z3873⟩,⟨(R u27 Z907 27),Z1952,Z3198,Z3982⟩⟩,⟨⟨(R u6 Z256 6),(R u71 Z1155 71),Z2306,Z3508⟩,⟨(R u90 (R u76 Z463 76) 90),(R Z1477 u125 125),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3758⟩,⟨(R u7 Z703 7),(R u100 Z1777 100),Z2824,Z3900⟩,⟨Z952,(R u71 Z2000 71),Z3245,Z4012⟩⟩,⟨⟨(R u7 Z285 7),(R u57 Z1235 57),(R Z2379 u112 112),Z3577⟩,⟨(R u76 Z574 76),Z1516,(R (R Z2722 u49 49) u61 61),Z3789⟩,⟨(R u48 (R u32 Z749 32) 48),(R u100 Z1850 100),(R u56 Z2869 56),Z3930⟩,⟨Z1022,(R u57 Z2081 57),Z3323,Z4085⟩⟩,⟨⟨Z315,(R (R u90 Z1321 90) u122 122),Z2398,Z3632⟩,⟨(R Z602 u5 5),Z1575,Z2753,Z3833⟩,⟨(R u65 Z837 65),(R u6 Z1909 6),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z3958⟩,⟨(R u6 Z1063 6),(R Z2169 u122 122),Z3376,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4139,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1077 6),(R (R Z2191 u44 44) u59 59),Z3385⟩,⟨(R u71 (R u70 Z342 70) 71),(R u27 Z1336 27),Z2422,Z3645⟩,⟨Z619,(R Z1584 u96 96),(R u50 Z2759 50),Z3841⟩,⟨(R u50 Z858 50),(R Z1926 u46 46),Z3098,Z3967⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1122 7),(R u76 Z2259 76),Z3445⟩,⟨(R u65 Z405 65),Z1449,(R (R Z2537 u97 97) u114 114),Z3718⟩,⟨(R u70 Z674 70),(R u50 Z1699 50),(R u56 Z2808 56),Z3878⟩,⟨Z921,(R u7 Z1968 7),(R (R Z3206 u122 122) u125 125),Z3995⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u32 Z1174 32),(R Z2326 u125 125),Z3517⟩,⟨(R u27 Z490 27),(R u32 Z1483 32),(R Z2642 u123 123),Z3763⟩,⟨(R u71 Z717 71),(R u100 Z1831 100),Z2846,Z3911⟩,⟨Z981,Z2011,(R (R Z3260 u123 123) u125 125),Z4038⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z1261 121),(R u48 Z2385 48),Z3593⟩,⟨(R u76 Z579 76),Z1534,Z2732,Z3806⟩,⟨(R u1 Z798 1),Z1869,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3937⟩,⟨Z1035,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3333,Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4157,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u70 Z1093 70),(R Z2196 u59 59),Z3405⟩,⟨Z368,(R (R u27 Z1347 27) u59 59),(R Z2430 u112 112),Z3663⟩,⟨(R Z628 u69 69),(R (R u32 Z1609 32) u64 64),(R u56 (R u50 Z2766 50) 56),Z3860⟩,⟨(R u90 Z882 90),(R u70 Z1941 70),(R (R Z3102 u122 122) u123 123),Z3973⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1130 7),(R u100 (R u76 Z2269 76) 100),Z3465⟩,⟨Z421,Z1456,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3733⟩,⟨Z686,(R u100 Z1730 100),(R u56 Z2812 56),Z3882⟩,⟨Z937,(R u7 Z1977 7),Z3231,Z4003⟩⟩,⟨⟨(R u70 Z274 70),(R (R Z1214 u96 96) u120 120),Z2361,Z3524⟩,⟨(R u76 Z504 76),Z1491,(R u100 Z2681 100),Z3778⟩,⟨(R u71 Z726 71),(R u100 Z1837 100),(R Z2853 u120 120),Z3919⟩,⟨Z1000,(R u57 Z2067 57),(R (R (R Z3315 u96 96) u112 112) u120 120),Z4045⟩⟩,⟨⟨(R u71 Z308 71),(R u90 Z1301 90),(R u48 Z2389 48),Z3614⟩,⟨Z584,(R u32 (R u27 Z1540 27) 32),Z2742,Z3826⟩,⟨(R u65 Z821 65),Z1880,(R u121 Z2943 121),Z3941⟩,⟨Z1043,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3341,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4165,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1102 70),(R (R Z2220 u105 105) u123 123),Z3415⟩,⟨(R u1 Z379 1),(R u32 (R u27 Z1382 27) 32),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3672⟩,⟨(R u6 Z647 6),(R (R u32 Z1613 32) u64 64),Z2787,Z3864⟩,⟨Z902,(R u70 Z1949 70),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z3977⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u71 Z1150 71),(R (R Z2299 u46 46) u61 61),Z3495⟩,⟨(R u76 Z451 76),Z1466,Z2613,Z3739⟩,⟨(R u7 Z695 7),Z1763,Z2817,Z3886⟩,⟨(R Z949 u91 91),(R u71 Z1993 71),(R (R Z3235 u61 61) u64 64),Z4009⟩⟩,⟨⟨(R u70 Z278 70),(R u57 (R u27 Z1231 27) 57),Z2372,Z3572⟩,⟨(R u76 Z556 76),(R u90 Z1512 90),(R (R Z2695 u114 114) u120 120),Z3784⟩,⟨(R u71 Z732 71),(R u100 Z1847 100),(R Z2857 u120 120),Z3927⟩,⟨Z1004,(R u57 Z2076 57),Z3319,Z4080⟩⟩,⟨⟨(R u71 Z312 71),(R (R u90 Z1318 90) u122 122),Z2394,Z3619⟩,⟨Z596,(R u27 Z1547 27),(R Z2750 u125 125),Z3830⟩,⟨(R u65 Z832 65),(R (R Z1900 u69 69) u97 97),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3951⟩,⟨(R Z1053 u69 69),(R (R Z2166 u105 105) u122 122),Z3372,Z4127⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u7 Z1113 7),Z2252,Z3424⟩,⟨(R u1 Z386 1),(R u90 Z1416 90),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3710⟩,⟨(R u70 Z667 70),(R u1 Z1653 1),(R (R Z2802 u114 114) u120 120),Z3874⟩,⟨(R u27 Z909 27),Z1958,Z3199,Z3987⟩⟩,⟨⟨(R u6 Z257 6),(R u71 Z1156 71),Z2311,Z3509⟩,⟨(R u90 Z466 90),(R Z1478 u125 125),(R (R Z2619 u52 52) u59 59),Z3759⟩,⟨(R u7 Z704 7),(R u100 Z1778 100),Z2832,Z3901⟩,⟨(R Z973 u52 52),(R u71 Z2002 71),Z3247,Z4013⟩⟩,⟨⟨(R u7 Z286 7),(R u121 (R u90 Z1249 90) 121),(R Z2381 u112 112),Z3578⟩,⟨(R u76 Z575 76),Z1517,(R Z2723 u49 49),Z3792⟩,⟨(R u48 (R u32 Z755 32) 48),(R u100 Z1851 100),(R u56 Z2875 56),Z3933⟩,⟨(R Z1025 u5 5),(R u57 Z2083 57),Z3325,Z4087⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u27 Z1324 27),Z2399,Z3633⟩,⟨Z610,Z1576,(R u56 (R u50 Z2754 50) 56),Z3835⟩,⟨Z840,(R u6 Z1912 6),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3959⟩,⟨(R u6 Z1069 6),Z2170,Z3378,Z4134⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
