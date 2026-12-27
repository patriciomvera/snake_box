import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2464545 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 117660227125306) (lf 286739) (lf 286739)) (lf 58827831861283) (lf 7449862223) (lf 3326221)) (node (lf 1695919) (lf 11289668611578869858322) (lf 121510733373595) (lf 3375433)) (node (lf 10330428900450345598996) (lf 1548349) (lf 1908904) (lf 3449251)) (node (lf 14966841503) (lf 1663171) (lf 25233924152) (lf 1106022))) (node (node (node (lf 303109) (lf 128657222615126) (lf 303109) (lf 303109)) (lf 7315267629) (lf 5839151171) (lf 3408153)) (node (lf 3422773267) (lf 11437233557518980268054) (lf 1135028616360984732) (lf 3359063)) (node (lf 10404224882845128286226) (lf 1135011022429847708) (lf 893035) (lf 3441023)) (node (lf 1351843) (lf 5839052867) (lf 208915598770236) (lf 12483436602))) (node (node (node (lf 2751668233) (lf 138555109113976) (lf 2751668233) (lf 2751668233)) (lf 3288719403) (lf 120960776315076) (lf 3408169)) (node (lf 10537345173) (lf 66524279136297) (lf 122610245099727) (lf 3375461)) (node (lf 1946378261) (lf 96114251522628260181950494) (lf 130307833036972) (lf 14362001413)) (node (lf 56628003282983) (lf 58829979639883) (lf 141304358887615) (lf 17046839422))) (node (node (lf 1679533) (lf 16040452263) (lf 118761685827734) (lf 3359035)) (node (lf 87421443301523) (lf 1531963) (lf 2883616) (lf 3408241)) (node (lf 4228128799) (lf 11806195463340117327904) (lf 140203773485263) (lf 1187975)) (node (lf 26940786647049) (lf 5167996997) (lf 3260675) (lf 119858042454056)))) (node (node (node (node (lf 1335429) (lf 136351925076026) (lf 1335429) (lf 1335429)) (lf 129204361732267) (lf 16040714443) (lf 3260687)) (node (lf 401425) (lf 12617973924) (lf 999920078253801626) (lf 3490121)) (node (lf 119309428007063) (lf 68723570860077) (lf 1630363545496281130) (lf 3187075)) (node (lf 2214830105) (lf 46734412128323) (lf 141303956185273) (lf 16644104312))) (node (node (node (lf 1351813) (lf 14630568026) (lf 1351813) (lf 1351813)) (lf 11879686315) (lf 102157552558725185994768402) (lf 3162395)) (node (lf 10403111059) (lf 101717107859607) (lf 8523604059) (lf 3490135)) (node (lf 120407060603027) (lf 4228341791) (lf 8389501035) (lf 1105925)) (node (lf 1351717) (lf 6912925767) (lf 140754468831452) (lf 14362484822))) (node (node (lf 237585) (lf 4228243499) (lf 1761367) (lf 3162411)) (node (lf 7822122132367603810436) (lf 11511308765289750265880) (lf 140202699612319) (lf 3506533)) (node (lf 4093878293) (lf 140200551866543) (lf 8523735147) (lf 835589)) (node (lf 56628540137507) (lf 12175328519692063703115) (lf 140754603065534) (lf 116558433779736))) (node (node (lf 647185) (lf 3288719401) (lf 136903762043033) (lf 3277117)) (node (lf 118208171548823) (lf 11584834534455804051482) (lf 7315431461) (lf 3506545)) (node (lf 6375596055) (lf 1441184869865881632) (lf 131407344681134) (lf 11275395112)) (node (lf 92919941079177) (lf 14832738507) (lf 3449251) (lf 138549740404776)))) (node (node (node (node (lf 1597575) (lf 119860995244116) (lf 1597575) (lf 1597575)) (lf 129205167055019) (lf 8781650092566125297862) (lf 3178773)) (node (lf 1712273) (lf 103366442385556) (lf 139103053766869) (lf 3342667)) (node (lf 7969822186296669536392) (lf 11658900734477227884572) (lf 15906726059) (lf 3416479)) (node (lf 88521290514576) (lf 630853) (lf 140754200363192) (lf 17046757502))) (node (node (node (lf 188423) (lf 139652607492186) (lf 188423) (lf 188423)) (lf 11879686309) (lf 186922681647124) (lf 3178789)) (node (lf 46731190509587) (lf 101167352037526) (lf 6376054815) (lf 3318163)) (node (lf 120409073901723) (lf 8523341879) (lf 892973) (lf 10200743941)) (node (lf 10773096719422698307588) (lf 113263053914246) (lf 2089087) (lf 1187942))) (node (node (lf 368669) (lf 11879702699) (lf 1540282755446358038) (lf 3277107)) (node (lf 30238650343447) (lf 101717107875993) (lf 1004422578034032798) (lf 3457383)) (node (lf 10805813397) (lf 860289795624386718) (lf 7449927759) (lf 16643981317)) (node (lf 100616656707747) (lf 129207314784459) (lf 17249059068) (lf 128653061865496))) (node (node (lf 1302673) (lf 97318457409680) (lf 136354006204568) (lf 3408193)) (node (lf 118209782145171) (lf 105016045559963) (lf 195720318058532) (lf 3424627)) (node (lf 10805829783) (lf 5570601027) (lf 24696963120) (lf 12483354682)) (node (lf 8560118009301034123428) (lf 14832738501) (lf 3383707) (lf 117659958689846)))) (node (node (node (node (lf 873787397950718084) (lf 138552693194836) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 6107603027) (lf 3211543)) (node (lf 3422724115) (lf 34638307680279) (lf 139103053717709) (lf 3391829)) (node (lf 32437539397651) (lf 139100906021037) (lf 131407411765419) (lf 3539325)) (node (lf 2886000675) (lf 112163408068740) (lf 25502392428) (lf 11275477032))) (node (node (node (lf 1237127) (lf 17046683750) (lf 1237127) (lf 1237127)) (lf 15906218149) (lf 121510599237829) (lf 3211559)) (node (lf 10268876947) (lf 3825655849) (lf 69825364451415) (lf 3473761)) (node (lf 981886983952629915) (lf 69823216705583) (lf 139104127639757) (lf 12482723845)) (node (lf 774711505958748292) (lf 22012280840) (lf 210015244501054) (lf 16644186232))) (node (node (lf 1417361) (lf 11745452199) (lf 119311441649815) (lf 3473719)) (node (lf 47832447049751) (lf 16711622825) (lf 2883678) (lf 3391851)) (node (lf 14832345237) (lf 1144019320927797406) (lf 69826438324327) (lf 17046683653)) (node (lf 819750800901554310) (lf 981897982156300482) (lf 3187075) (lf 100066832859176))) (node (node (lf 1433735) (lf 3691405347) (lf 1558297154224209946) (lf 3522881)) (node (lf 7896026205551489900678) (lf 104466222637210) (lf 196819964190758) (lf 3252619)) (node (lf 12819095707) (lf 13624713411) (lf 2039929) (lf 14362402902)) (node (lf 8560118009301034107016) (lf 1695823) (lf 3195149) (lf 136351656640566))))) (node (node (node (node (node (lf 548899) (lf 119859250413626) (lf 548899) (lf 548899)) (lf 10994520702001000833058) (lf 16040730831) (lf 3162383)) (node (lf 927837191354318982) (lf 12685090965) (lf 122610245001371) (lf 3408201)) (node (lf 10330428900450345598984) (lf 4094124077) (lf 16644907176) (lf 3473785)) (node (lf 1318945) (lf 1613893) (lf 25233924152) (lf 15704342535))) (node (node (node (lf 565253) (lf 136353804124246) (lf 565253) (lf 565253)) (lf 4094009381) (lf 5839151123) (lf 3424537)) (node (lf 82814444134824463330082835) (lf 11437260579666835849238) (lf 1826911) (lf 3408215)) (node (lf 10404368998033204142098) (lf 1564735) (lf 8389501035) (lf 3473791)) (node (lf 11476983971) (lf 6912794691) (lf 141304224653533) (lf 14227767313))) (node (node (node (lf 79790579942186610048679940) (lf 139654620758136) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719399) (lf 120960776315028) (lf 3424553)) (node (lf 117108525703317) (lf 3825541145) (lf 140202699612375) (lf 3391845)) (node (lf 4093878299) (lf 105015911309487) (lf 138554371571884) (lf 14362386518)) (node (lf 56628540153895) (lf 58829979607107) (lf 141304358756543) (lf 92369177608216))) (node (node (lf 918828892453732484) (lf 16040583343) (lf 122060220711062) (lf 3391803)) (node (lf 100615582834835) (lf 33539064487979) (lf 1925315) (lf 3441009)) (node (lf 6375612447) (lf 1441185969646010416) (lf 140203773485231) (lf 10200743943)) (node (lf 10920724719606218145828) (lf 7315497035) (lf 3326211) (lf 11275124776)))) (node (node (node (node (lf 1597573) (lf 138550948364346) (lf 1597573) (lf 1597573)) (lf 102815948431523) (lf 14966972615) (lf 3293455)) (node (lf 1187977) (lf 12617973908) (lf 120960977551514) (lf 3539273)) (node (lf 6789122479188201341064) (lf 68723570860061) (lf 1630363545428901930) (lf 3219847)) (node (lf 2214830105) (lf 5167947843) (lf 141303956054201) (lf 16912449543))) (node (node (node (lf 1613957) (lf 128657491050586) (lf 1613957) (lf 1613957)) (lf 11611234469) (lf 1744981) (lf 3195163)) (node (lf 84672462880915) (lf 105015642742935) (lf 6376087583) (lf 3539287)) (node (lf 120409073885339) (lf 8523341883) (lf 7315742797) (lf 1089543)) (node (lf 2751766563) (lf 56630687883331) (lf 140754468831420) (lf 14630469649))) (node (node (lf 368657) (lf 4228243495) (lf 52232641470487) (lf 3195179)) (node (lf 1237015) (lf 12416639145) (lf 140202699579599) (lf 3359079)) (node (lf 10537361557) (lf 140200551866527) (lf 7449960527) (lf 1089638)) (node (lf 56628540203047) (lf 120410416455883) (lf 140754602934462) (lf 117657945423896))) (node (node (lf 385055) (lf 401455) (lf 136903762026649) (lf 3277119)) (node (lf 118209782161559) (lf 11584834534455803985946) (lf 23891640388) (lf 3539313)) (node (lf 6375858207) (lf 1597507) (lf 139654017433774) (lf 12214255623)) (node (lf 128104447402149) (lf 15906480331) (lf 3482023) (lf 139649252048936)))) (node (node (node (node (lf 1335443) (lf 14227914836) (lf 1335443) (lf 1335443)) (lf 129205167022243) (lf 14027440272) (lf 3227925)) (node (lf 1204243) (lf 1499191) (lf 121510733455517) (lf 3195219)) (node (lf 7969822190145161576584) (lf 12685107373) (lf 130307900137643) (lf 3441021)) (node (lf 2617548835) (lf 696389) (lf 140754200232120) (lf 10200743953))) (node (node (node (lf 319495) (lf 15704342630) (lf 319495) (lf 319495)) (lf 12685025453) (lf 1531270608053633044) (lf 3195173)) (node (lf 46731190542357) (lf 855785096552431766) (lf 8523604047) (lf 3375457)) (node (lf 120409073868947) (lf 8523341871) (lf 8389500973) (lf 10201636888)) (node (lf 11342749859) (lf 117661100425350) (lf 69826438225983) (lf 15704342545))) (node (node (lf 630829) (lf 11879702695) (lf 1540278906820018198) (lf 3359031)) (node (lf 47830836387863) (lf 136901614297257) (lf 1144036915530088606) (lf 3506535)) (node (lf 12684894365) (lf 1144019321196298414) (lf 7449927727) (lf 16644087928)) (node (lf 100617059377319) (lf 120410416439491) (lf 17249059064) (lf 136349643374616))) (node (node (lf 1433745) (lf 97318457376912) (lf 1794139) (lf 3440961)) (node (lf 118209782210711) (lf 103916399583387) (lf 195720318058532) (lf 3473779)) (node (lf 12819112095) (lf 5033746499) (lf 24696946736) (lf 14227767303)) (node (lf 8560081976655523119240) (lf 15906480325) (lf 3178761) (lf 119858981978166)))) (node (node (node (node (lf 1089541) (lf 139652204838996) (lf 1089541) (lf 1089541)) (lf 3288703019) (lf 5704933443) (lf 3227927)) (node (lf 1812127763) (lf 30239992635415) (lf 139103053717661) (lf 3424597)) (node (lf 50031738724379) (lf 139100906021021) (lf 15772246187) (lf 3359103)) (node (lf 3422871587) (lf 116561454579844) (lf 208915598770236) (lf 12214255633))) (node (node (node (lf 1368199) (lf 136355146301546) (lf 1368199) (lf 1368199)) (lf 15906349229) (lf 121510599237781) (lf 3227943)) (node (lf 117108257235091) (lf 3825655833) (lf 69825364451407) (lf 3490145)) (node (lf 981886983818403986) (lf 69823216705567) (lf 139104127639725) (lf 12483338298)) (node (lf 1368103) (lf 22012264456) (lf 1720444884026638398) (lf 16912449553))) (node (node (lf 1679505) (lf 12819226795) (lf 122609976533143) (lf 3506487)) (node (lf 84022336846697872777953286) (lf 16711622809) (lf 23623090208) (lf 3457387)) (node (lf 14832607389) (lf 4228325425) (lf 61030076833839) (lf 17046741118)) (node (lf 1384489) (lf 1053955576194228418) (lf 3195139) (lf 102265856147496))) (node (node (lf 1695879) (lf 3691405331) (lf 1558295504352788506) (lf 3547567)) (node (lf 7896026205551422750854) (lf 855787295844155546) (lf 196819494158374) (lf 3375481)) (node (lf 14966579355) (lf 1614019) (lf 3080313) (lf 14630469639)) (node (lf 1400875) (lf 5302214727) (lf 3244301) (lf 138550679928886))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12483084346) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736874783114616866) (lf 13893198023) (lf 3211535)) (node (lf 139273) (lf 12416491669) (lf 122060556427466) (lf 3424585)) (node (lf 10330428900450345582600) (lf 4094124061) (lf 1925227) (lf 3506553)) (node (lf 2214846489) (lf 5704818755) (lf 25233924152) (lf 15704580202))) (node (node (node (lf 1122437) (lf 138552827412566) (lf 1122437) (lf 1122437)) (lf 7315234853) (lf 6107586627) (lf 3490073)) (node (lf 10134659219) (lf 11437260579116744491030) (lf 6376087639) (lf 3424599)) (node (lf 120407194837147) (lf 4228341815) (lf 7315742797) (lf 3506559)) (node (lf 1368227) (lf 5839118407) (lf 141304224653501) (lf 14228267092))) (node (node (node (lf 684626317392527492) (lf 139654889193596) (lf 684626317392527492) (lf 684626317392527492)) (lf 4228259887) (lf 118761551593620) (lf 3457321)) (node (lf 14295441557) (lf 8120639529) (lf 122610245099679) (lf 3424613)) (node (lf 2214830101) (lf 105015911309471) (lf 1957999) (lf 14630469637)) (node (lf 30239724199971) (lf 12175256455500821782594) (lf 140203773386943) (lf 100065759117336))) (node (node (lf 253969) (lf 8781505959783715651750) (lf 136903762043093) (lf 3506491)) (node (lf 118207768879251) (lf 94902964506261946789871642) (lf 1925283) (lf 3457393)) (node (lf 2080595991) (lf 1441185969646010400) (lf 139654017663182) (lf 10201653272)) (node (lf 10920724719606218145800) (lf 7315497029) (lf 3350935) (lf 128654135607336)))) (node (node (node (node (lf 1204359) (lf 139650460008506) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 16040714439) (lf 3326223)) (node (lf 1319057) (lf 12349374612) (lf 122060489179290) (lf 3195211)) (node (lf 7969714099905612644488) (lf 8389107757) (lf 16040960235) (lf 3375485)) (node (lf 270365) (lf 5704818755) (lf 136904835801273) (lf 16912539772))) (node (node (node (lf 1105927) (lf 136354072559706) (lf 1105927) (lf 1105927)) (lf 12684992683) (lf 46734814781461) (lf 3277083)) (node (lf 1220629) (lf 104465954168998) (lf 6376054863) (lf 3391835)) (node (lf 102815008776339) (lf 4228309039) (lf 1024109) (lf 1089553)) (node (lf 3020202019) (lf 56630687948871) (lf 140754468700348) (lf 14630920282))) (node (node (lf 630801) (lf 7449468967) (lf 52232641372183) (lf 3244331)) (node (lf 30238247673875) (lf 12416639129) (lf 140202699579551) (lf 3408231)) (node (lf 12684861595) (lf 140200551833775) (lf 7449960495) (lf 15704342533)) (node (lf 88858040197222780681601030) (lf 129206509478091) (lf 140203706269886) (lf 119856968712216))) (node (node (lf 647215) (lf 401453) (lf 119311374647448) (lf 3350935)) (node (lf 100615985488019) (lf 11584834533905444192282) (lf 23891640356) (lf 3359091)) (node (lf 86441664369572614550798358) (lf 4765294659) (lf 24696963180) (lf 12214919222)) (node (lf 128104447385737) (lf 14832771277) (lf 3514795) (lf 102266795671606)))) (node (node (node (node (lf 1597587) (lf 128657088397396) (lf 1597587) (lf 1597587)) (lf 837765199746654370) (lf 14027423888) (lf 3277077)) (node (lf 1543675923) (lf 34638441930775) (lf 139103053766861) (lf 3342675)) (node (lf 7969822190145161560200) (lf 12685107357) (lf 16040943819) (lf 3473789)) (node (lf 2885984291) (lf 5704884293) (lf 136904768684216) (lf 10201735192))) (node (node (node (lf 581639) (lf 16643981414) (lf 581639) (lf 581639)) (lf 15906250925) (lf 1531270608053633044) (lf 3227941)) (node (lf 10182728842672787832836) (lf 104465886920854) (lf 8523603999) (lf 3408225)) (node (lf 837756402579759250) (lf 8523341855) (lf 8389501005) (lf 11275378728)) (node (lf 11611185315) (lf 22012280900) (lf 210015244632158) (lf 15704662122))) (node (node (lf 9887797121271134814212) (lf 12819243183) (lf 1540282755446259734) (lf 3408183)) (node (lf 47832447000599) (lf 136901614297241) (lf 1144036915530023070) (lf 3539303)) (node (lf 14832378013) (lf 1144019321196298398) (lf 8523735119) (lf 16912449541)) (node (lf 100617059360931) (lf 129207314800843) (lf 17249042680) (lf 138548666662936))) (node (node (lf 1695889) (lf 97318323159184) (lf 1558297154224275530) (lf 3473729)) (node (lf 6715326495144419672198) (lf 105015911211163) (lf 61029808136231) (lf 3506547)) (node (lf 14966595743) (lf 11880072519325024026691) (lf 679987) (lf 14228185172)) (node (lf 8560118005452542083208) (lf 15906611405) (lf 3227913) (lf 12214648886)))) (node (node (node (node (lf 73733) (lf 119861129461846) (lf 73733) (lf 73733)) (lf 3020251173) (lf 5704933395) (lf 3277079)) (node (lf 3422740499) (lf 11437260579666835947558) (lf 995415378645057692) (lf 3473749)) (node (lf 50031738740763) (lf 16980091053) (lf 1071986469458493610) (lf 3383707)) (node (lf 11208532131) (lf 954875284410613892) (lf 25502392380) (lf 12215001142))) (node (node (node (lf 1630343) (lf 138554169589866) (lf 1630343) (lf 1630343)) (lf 8707709976289488486564) (lf 119311307415701) (lf 3309863)) (node (lf 10537312403) (lf 8120639543) (lf 69825364451359) (lf 3514795)) (node (lf 1286173) (lf 69823216672815) (lf 138554371817676) (lf 14227767301)) (node (lf 30239321546787) (lf 1663051) (lf 1720444884026638398) (lf 16912621692))) (node (node (lf 1417373) (lf 16040452267) (lf 122060287959238) (lf 3522871)) (node (lf 84023517438318590189256710) (lf 136901614182553) (lf 23623090208) (lf 3285391)) (node (lf 1302559) (lf 4228259873) (lf 69826438291535) (lf 139271)) (node (lf 26940786663461) (lf 1053962173263995074) (lf 3219847) (lf 116559507521576))) (node (node (lf 1433759) (lf 3959840803) (lf 122610379350219) (lf 3391811)) (node (lf 1253401) (lf 103366643761306) (lf 1612349146650951718) (lf 3408249)) (node (lf 12819095703) (lf 13624729795) (lf 25233924152) (lf 14630838362)) (node (lf 58827831877675) (lf 6375989323) (lf 3260685) (lf 139650191573046))))) (node (node (node (node (node (lf 1204357) (lf 128655343566906) (lf 1204357) (lf 1204357)) (lf 102816082665643) (lf 14966972619) (lf 3244303)) (node (lf 270353) (lf 12684927125) (lf 122060556427418) (lf 3457353)) (node (lf 119307280507029) (lf 8389107771) (lf 1630363545496281162) (lf 3539321)) (node (lf 270367) (lf 565315) (lf 141303956185305) (lf 16643981319))) (node (node (node (lf 1220741) (lf 139652339056726) (lf 1220741) (lf 1220741)) (lf 7315365933) (lf 6107586579) (lf 3522841)) (node (lf 10403094675) (lf 105015777091735) (lf 6376087631) (lf 3473751)) (node (lf 102814874558611) (lf 4228341807) (lf 7315742765) (lf 3539327)) (node (lf 1400995) (lf 6912860231) (lf 141304224522429) (lf 14362001425))) (node (node (lf 756683911430455428) (lf 7449485359) (lf 120960574849172) (lf 3522857)) (node (lf 14295474325) (lf 8120639513) (lf 140202699612367) (lf 3457381)) (node (lf 4093911069) (lf 140200551866551) (lf 7449960551) (lf 14630821978)) (node (lf 56628003266595) (lf 12175328513094859710530) (lf 140754603065566) (lf 102264782405656))) (node (node (lf 385041) (lf 1450033) (lf 119311441764505) (lf 3522875)) (node (lf 100615985504407) (lf 11584834534455804051498) (lf 15705063586) (lf 3482023)) (node (lf 4228112407) (lf 1441185969377509408) (lf 139654017663150) (lf 11274616839)) (node (lf 10920724719606218129416) (lf 13758980293) (lf 3416479) (lf 136350717116456)))) (node (node (node (node (lf 1335431) (lf 117661971955796) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 16040845519) (lf 3522835)) (node (lf 1450129) (lf 12617810068) (lf 121510733455565) (lf 3244363)) (node (lf 7969822190145161576596) (lf 8389107741) (lf 15906726091) (lf 3391869)) (node (lf 270361) (lf 5704884293) (lf 140754200363224) (lf 17046683655))) (node (node (node (lf 73735) (lf 138553095848026) (lf 73735) (lf 73735)) (lf 15906218155) (lf 186922681647172) (lf 3522847)) (node (lf 46730922074131) (lf 104465954168982) (lf 8523604055) (lf 3490139)) (node (lf 120407194820755) (lf 4228309023) (lf 893005) (lf 1187973)) (node (lf 3020234789) (lf 118211393151171) (lf 139104060407996) (lf 835601))) (node (node (lf 368645) (lf 7449600047) (lf 1540282755446358086) (lf 3309867)) (node (lf 47830433718291) (lf 16711622839) (lf 1144036915530088654) (lf 3424615)) (node (lf 14832345243) (lf 140200551833759) (lf 8523735143) (lf 15704563818)) (node (lf 88859811084653856798556166) (lf 120410282221763) (lf 141304359002361) (lf 10201382936))) (node (node (lf 9961593105864873607174) (lf 401449) (lf 136354006220952) (lf 3375425)) (node (lf 118208171532435) (lf 105016045559979) (lf 23891312676) (lf 3391859)) (node (lf 10805829787) (lf 5033730115) (lf 202317522370608) (lf 12482723847)) (node (lf 6789194545579406164104) (lf 15906513101) (lf 3547567) (lf 116560447045686)))) (node (node (node (node (lf 1597603) (lf 136353669906516) (lf 1597603) (lf 1597603)) (lf 1053937981860438178) (lf 5839167571) (lf 3162391)) (node (lf 1812111379) (lf 34638307680295) (lf 139103053766813) (lf 3375445)) (node (lf 1269787) (lf 16980091067) (lf 16040943787) (lf 3506557)) (node (lf 3422855203) (lf 117111747289283) (lf 2072701) (lf 11274616849))) (node (node (node (lf 1122439) (lf 16912449638) (lf 1122439) (lf 1122439)) (lf 12684992677) (lf 186922681532436) (lf 3309861)) (node (lf 10182981046450943836164) (lf 1515577) (lf 52232909938767) (lf 3440993)) (node (lf 981871590655615122) (lf 69823216705591) (lf 8389500973) (lf 12214902838)) (node (lf 11611218085) (lf 180324605132808) (lf 210015244632126) (lf 16643981329))) (node (node (lf 1286289) (lf 16040468655) (lf 122610110881943) (lf 3424567)) (node (lf 47832446984211) (lf 12416524441) (lf 1144036915261587614) (lf 3359083)) (node (lf 12684861589) (lf 1144019321196232862) (lf 8523735087) (lf 16912523388)) (node (lf 783718705347707014) (lf 129207314768067) (lf 3162371) (lf 139648178307096))) (node (node (lf 1302663) (lf 3959873587) (lf 1558297154224275482) (lf 3506497)) (node (lf 7895918115861830975622) (lf 104466222637226) (lf 196819964190790) (lf 3539315)) (node (lf 10671579287) (lf 13356277955) (lf 24830951474) (lf 14362001415)) (node (lf 8560118009301034123400) (lf 8707854109071898132676) (lf 3178765) (lf 128655075131446)))) (node (node (node (node (lf 172037) (lf 14362132566) (lf 172037) (lf 172037)) (lf 3288703013) (lf 6107619411) (lf 3375385)) (node (lf 5570224147) (lf 11437260579666835947542) (lf 1135028616763637916) (lf 3490133)) (node (lf 50031738707987) (lf 16980091037) (lf 1941613) (lf 3408255)) (node (lf 11476967587) (lf 1630279) (lf 208915598770236) (lf 12482723857))) (node (node (node (lf 1122313) (lf 139653681234026) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 121510330671253) (lf 3375401)) (node (lf 14295408787) (lf 31339772715033) (lf 69825364418591) (lf 3539297)) (node (lf 2214830107) (lf 69823216672799) (lf 138554371817644) (lf 14228168788)) (node (lf 56627600613411) (lf 58829979623499) (lf 1720444884026638398) (lf 17046683665))) (node (node (lf 1679517) (lf 12819226791) (lf 122060287959190) (lf 3178809)) (node (lf 84023517546408279781031942) (lf 1116994424628641944) (lf 23623090208) (lf 3375473)) (node (lf 2214846487) (lf 3825606689) (lf 69826438291503) (lf 1105937)) (node (lf 31338833174537) (lf 1679437) (lf 3227907) (lf 117659019165736))) (node (node (lf 1695903) (lf 3959840787) (lf 122610379350171) (lf 3490115)) (node (lf 13745439023113) (lf 104466155389082) (lf 2031849) (lf 3424633)) (node (lf 14966579351) (lf 1630403) (lf 25233924152) (lf 835591)) (node (lf 58827831894059) (lf 6375989319) (lf 3293453) (lf 116560715481146))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f62423c2b70511 0xaf42c14849858a 0x212e06284448b07 0x1bea426c39f09f5) (w 0x15dc2be86ed0e3a 0x21462f48712909f 0x181403748538b32 0x176c385860490ab)) (q (w 0x72c42bc00500de 0xcdc2db48598392 0x2176263848490b7 0x14e4031485f87aa) (w 0x1b2c27b48618a76 0x17c437d857a90c7 0x219e38e865290cb 0x21a62c0829d0df6))) (q (q (w 0x1542eb87090bed 0x139400c486b800a 0x175c002486d89c6 0x21be2a384f88baf) (w 0x177602a85dd0bf1 0xc6c43045f98c0a 0x21c624a80628c0b 0x1a5a431c5f110c5)) (q (w 0x21d635088738be2 0xa7a43bc1c30539 0x17ac363487981aa 0x21f6099848690f7) (w 0x21fe1a584cd0b99 0x1b42440c0ad0861 0x221632c88838dce 0x221e06c80d710b1)))) (q (q (q (w 0x222636187110df9 0x16a2445c38309dd 0xfac245488d87d6 0xfac1178062911f) (w 0x224e13180829123 0x142236bc71d0dad 0x103444948958a42 0x90612082029127)) (q (w 0x223244bc46508bd 0xe4c277488d87d2 0x226e38e86ca9133 0x10ca44ec2cf0561) (w 0xeb4227489f8832 0x12de20f84b71143 0x1a94451c7010e41 0x113c20084f6914b))) (q (q (w 0x17b434448a7875a 0x17c437d85848d13 0x19862f886609153 0x1c0a31dc6f90c75) (w 0x13ba455c6870dce 0x22b637e85e70d86 0x22be01180210b02 0x118a458c3a709ed)) (q (w 0x1c0437148b38986 0x1bea45bc6ff116b 0x1c7438d48b99136 0x165245ec6fb1177) (w 0x1c4434c48bf85b2 0x1a72461c6831183 0x10cc462c6c70dce 0x1a7e2f6869e918f))))) (q (q (q (q (w 0x15fa464c2cb0561 0x1bf42bf48cb917a 0x194a466c6990bce 0x128c22f48a99152) (w 0x234625485b8919f 0x227a469c4a30b71 0x164a44fc023003e 0x11942ca48d588ca)) (q (w 0x179c387859c91af 0x236e388870e91b3 0x123246ec3970881 0x191246fc4c107aa) (w 0xc1c2ce46458bd6 0x238e16782ae91c3 0x13e2472c4170865 0x2392473c7031106))) (q (q (w 0x15ba472c023003e 0x23a638d85f10dbe 0x16e2475c31705f1 0x16e2476c5f10e36) (w 0x23c62bf88ef917a 0x14b427648f3895e 0x23de25184da91eb 0x16da315c70b0c55)) (q (w 0x15f247cc5b90802 0x23ee33985e90dfe 0x23f637f87010ce5 0x1bfa314c7090c51) (w 0x1c7433748ff8bd2 0x226c35949018ca6 0x241645185b69207 0x1b0a312c6bd0c49)))) (q (q (q (w 0x242634189078e22 0x164a465c8cb0b69 0xe7c27b490b859e 0x243e3388364921b) (w 0x1ada439c8730e35 0x1a6c27089118bd2 0x245612f80829227 0x16d448bc8bb0d65)) (q (w 0x246e432871a9233 0x12bc2dc491d8b6e 0x24861a382f8923f 0x13ea491c54f09f1) (w 0x153c27b49258752 0x8c01084ee924f 0x231e46388989253 0x24ae0c0825f06ad))) (q (q (w 0x190a496c8bb0d81 0x15742da46438e02 0x191e2f78646925f 0x1652498c18f0209) (w 0x14b42cc4933859e 0xec249bc713126b 0x1c4435a493986ee 0x244c21b493b8d32)) (q (w 0x24a448483ba9227 0x1a02484c023003a 0x183249ec6cb0e3a 0x166a2f2c06f0bca) (w 0xea427b460d8a5a 0x182436e866a927f 0x250644d86c08cd7 0x13624a1c26f03cd)))))) (q (q (q (q (q (w 0x1c7435049459222 0x252638086a4928f 0x247c4a5c8a5089d 0x16e24a6c3a9095e) (w 0x2546257894f8662 0x1c324a9c4690b29 0x1b1c27749559176 0x16424abc69d0bd6)) (q (w 0xb6c2c9495985b6 0x257619885b692b7 0x1a1a4afc8c10df9 0x23fc2bd49618dce) (w 0x259648d85b892c7 0x259e2f386fd0af5 0x11824b4c8890af5 0x125c438496b88ce))) (q (q (w 0x2a424b813490e3 0x25b6246848508c6 0x25be41384651035 0xe724b8c3f10739) (w 0x16ea1cec37907ce 0xefc43545bb8656 0x11d408d811f0786 0x25ce0fe820108ee)) (q (w 0x231627588c5085d 0x259c38749758726 0x25e642986c492ef 0x25f61c9897b89d6) (w 0x25fe382869f0861 0x1c3c4c0c5290b31 0x261637e89838bce 0x175a4c3c3a9089d)))) (q (q (q (w 0x25a427545d78bb2 0x13aa4c4c3930bb3 0x214c37f498b8726 0x263e2bd87b8931b) (w 0x10ba2fbc5f700a9 0x14844c549918832 0x26560c781009327 0x128c4cbc18f09bd)) (q (w 0x219436549998b8e 0x61c197836690cb 0x14241f183c49337 0x218c36f450b8a16) (w 0x267e1d4899d8ada 0xe4c3d284650f52 0x17a4371856c9343 0x1ee44d1c57b0dfe))) (q (q (w 0x268636184eb1342 0x26824d2c49109a1 0x26863da85210a8e 0x269e111821f06d1) (w 0xd8a4d4c0d508a5 0x1ba4d5c223043e 0x23dc2e645f98bf2 0x176e38585da935b)) (q (w 0x13aa4d7c3230569 0x241432b49b18a42 0xe4c3d249b3853a 0x26843d849b588ca) (w 0x15cc45a86229343 0xc0414448b58206 0x26e613b8576936f 0x187a4ddc5290b35))))) (q (q (q (q (w 0x13aa30fc6530e3a 0xa32295c52b072a 0x107443549bd815a 0x70c27d49bf8836) (w 0x270e0c784e09383 0x270a4e2c383088d 0x27262f489c78d6e 0x63427049cb8dfe)) (q (w 0x354192829e939b 0x274621085d6939f 0x274e1c383a1076d 0xa3a1c8c39109d5) (w 0x9bc1b449d5818a 0x27662ac84f893af 0xa224b3c9671341 0x214436249db859e))) (q (q (w 0x6ec43787b090a3 0x2776047808b03de 0x26ea4efc277053d 0x9bc2b949e190a2) (w 0x1e6429086e113c7 0x1ed44d085e705b2 0xa324f2c9670f72 0xb0c08249e78352)) (q (w 0x11a43ca818f0082 0x4140f0836093d3 0xabc191818f0586 0x354144879d0602) (w 0x6a416189950196 0x279c05689e90f52 0x1b1c4d843618f32 0xe4c219869d0bd6)))) (q (q (q (w 0x1e5423587a5082e 0x2b44f487a906c2 0x6a44ee879913ce 0x1b344b387b913ca) (w 0x26842f386210ce2 0x12bc2da43618f6a 0x17a436284ec8c43 0x1ef429489bb0e26)) (q (w 0x18824d0c3610f6a 0x173c3e086218a92 0x27962ac84f693bb 0x11b421d85410b51) (w 0x2684224805b00b2 0x1b0427649e78602 0x27b638d85f113d7 0xd843da89e713ba))) (q (q (w 0x268618089a101fa 0xd942f7c5ef0cf1 0x5427349dd8e4e 0x14844d049e78026) (w 0x14843da49a18f6a 0x17ac34e843693df 0x1e944f784f10d8e 0x26843d48465136a)) (q (w 0x16024d0c0ad06c2 0x179c37e89f1858e 0xd844f9c4ed0d86 0xd924d0c9a10f72) (w 0x27de19589f5831e 0x26863da85211341 0x12324fcc32b11a1 0x245c2dd49fb87b6))))))) (q (q (q (q (q (q (w 0x12343d084a309b6 0x29c10b83db05fa 0x10ec0648013002a 0x15042a485af031e) (w 0x16c02c80570e5e 0x268407e807500e6 0x13b24fec7b50f82 0x15fc37e85e70d86)) (q (w 0x27ce4f987b893ff 0x16bc500c43b0939 0x16402b89fd0a82 0x16aa4fec9a100b6) (w 0x15c5004a038a82 0x173c5014a0180b6 0x213a501c05b00b2 0x280c4f94a05882e))) (q (q (w 0x27bc4d0836113fa 0x27ce4b484ec9343 0x1ef44bcc97909d9 0x105c21849fd86c2) (w 0x281e16c85909407 0x26864f789a113f9 0x1e944f7c9691131 0xd844d08795018a)) (q (w 0xe4c46349fd8f72 0x27f423487a9082e 0x26843ca80c50f4a 0xac24d0c361015a) (w 0x15142e349fd85a6 0x12442424a098946 0x28362a485b49417 0x1362507c393085d)))) (q (q (q (w 0x105c2174a11894a 0x285629084ec9427 0xd4250bc26f0add 0x1cc03883171216) (w 0x11f41c083d89433 0x286e03a805b0a3a 0xbbc50ec1a70429 0x171c2d585a91436)) (q (w 0x286e03980590b92 0x262a50fc0d508a1 0x2886290870310f6 0x1ec2511c9470df5) (w 0x136a512c2a10386 0x1a842f88a278d66 0x3540c784511453 0x28b613781e49457))) (q (q (w 0x1bfa517c3010b39 0x15fc26d89119222 0x10ba518c2c7031e 0xea41c9844f10ea) (w 0x1e943d48875882e 0x1c443774a338f62 0x1bb42bb4a358d46 0x128c51946ed8be2)) (q (w 0x15cc2f686e89467 0x28de0e484f88bdb 0x28e602d80570941 0x1b3a51dc97f0b01) (w 0x28fe3908a3d8e02 0x1c8432bc7010cad 0x290e0e184f89483 0x1362522c9970f29))))) (q (q (q (q (w 0x291e38d85f10d66 0x24442bd4a498b6a 0x283a526c4d91497 0x1ec234cc5e70d32) (w 0x29462da8a4f8a9e 0x136435985f10e36 0x295639085b494a7 0x16d22f4c6cf0bd2)) (q (w 0x128c5294a578a9e 0xbe43d04a538f82 0x246e48d85b494b3 0xbfa52dc46912b5) (w 0x130c24e4a5d8a2e 0x16c02b8a3314a6 0x294e1bf83b09467 0x45252fc0c505bd))) (q (q (w 0x119c0894a61818a 0xb1c3ce879501d6 0x23404582b7057a 0x299605f828e94c7) (w 0x1aea50dca1b0f69 0x151450d45ed8bda 0x15cc2b8851f0a42 0x1ae426c4a1b8b9e)) (q (w 0x286c2f5c6e50bd6 0x1e6250dc4a304de 0x11942c98a1b05b2 0xc943d04a1b8b9e) (w 0x29a62a384f694cf 0x128c50d8a4d0f71 0x16c261849f1466 0x124426a4a1b80ae)))) (q (q (q (w 0x29ae519807500e2 0x163a536c2d50225 0x1c3c49a4a6f8ba2 0x236c35a4a718bce) (w 0xc8c06588e294e7 0x29de2e8859294eb 0x29ee2328a79859e 0x29f650d8a6b1466)) (q (w 0x1bf453fca630af9 0x28cc49a870f0bce 0x29ac3de8a7d0f72 0x25542ce4a7d9436) (w 0xc041838a5892ab 0x1c6c2f8870d0b3a 0x1cc0388359129e 0x2a063de879d0f82))) (q (q (w 0x1c6c541c71d0dbd 0x2a02543c56d150b 0x1d403884d508fe 0x29f450d8a6b0946) (w 0x29ae44d870c9437 0x15f44c6c52d1319 0x1d403889a494fb 0x16624d2ca1b1466)) (q (w 0x166250dc5e70e1e 0x1b2c29485f10e1a 0x28ce4a386b28be3 0x2a0627681a913b5) (w 0x2a260628a2f0515 0x2a2e02d8057093d 0x1c3c2f386b509b1 0x1ef449a84a3151b)))))) (q (q (q (q (q (w 0x11ac53049a5934a 0x2986046808b05b6 0x15a2547c517042d 0x1cc3b0872f10da) (w 0x14641ed4a9180ea 0x54099848d05fe 0x15c24f85cd1522 0x169c4d2807500b6)) (q (w 0x2a4e29684ea8a33 0x2a3a548c1331521 0xbe454881370026 0x16402b85cd05ee) (w 0x14644d2807300e2 0xaf44c2857e8a33 0x2a3e1c184ea930b 0x179c548c6e10ad9))) (q (q (w 0x2a5e2cc8a958e1e 0x1ed454cc5470a46 0x63c4874a9b8f62 0x1c3c3ca85e70576) (w 0xbf418085a114c2 0x4cc246852d0a36 0x1cbc2ea8a9b10da 0x12843de89a50ec2)) (q (w 0x1e74191805700b6 0x15c24f8519068e 0x1294526490f80b6 0x31405f80f494c3) (w 0x13ba54dc0710ec2 0x2a7e1c18a9d8352 0x117c54d8445051e 0x179c3618a610f52)))) (q (q (q (w 0xaf44d2857d0dfa 0x1af435d45e78f3a 0x1c1454dc4e10d87 0x146628c85ca9543) (w 0x291437d846b131d 0x1144350871d0d66 0x107c25287a90196 0x24442c2498f8f52)) (q (w 0x29164e585849223 0x11943ca87b914c6 0x136a4c7c98f08ce 0x1acc4cb4aa3922e) (w 0x11ba350c6a10e3a 0x1e544e5857914fe 0x1b9c36884f694ff 0x2a9e22786a7154b))) (q (q (w 0xea43d84aa98752 0x1adc38086a5089e 0x1ea4252841f09b2 0x1a9653f87b908ca) (w 0x1362488c91109b1 0x251437f4a7f8d6e 0x2aae2528910928b 0x11ac15b87a90f72)) (q (w 0x263c352810b08ce 0x15c02d849d1402 0x1a963d6808d0116 0x1ba4c6c98d0af5) (w 0x221c14e46078c0e 0x1a6437e498f853e 0x252c2da4a018af6 0x10ba556c54f0752))))) (q (q (q (q (w 0x16da466c393119a 0x257c2174aaf8656 0x28642e5495f8af6 0xed250cc5cf0b56) (w 0x1b9c3724ab18752 0x283255ac5711567 0x117a55bc549150e 0x1e8417c81370152)) (q (w 0xc8c03880570656 0xc8c1958a589573 0x2aee19182ac94b3 0x1ec255ec98d0f79) (w 0x1c8438086cf124e 0xe7c3d684a90b72 0x296255ccab908ba 0x1c9423b891f022e))) (q (q (w 0x1aec38886bd0d5a 0x169c20f84d90d6a 0x1eb42e787c10952 0x28fc2dc46bb9516) (w 0x2ae43d44a59924e 0x169c2e787c10d76 0x1aee54586a5134a 0x1ec42a78a870b71)) (q (w 0x1e8428882f69573 0x150455c83230656 0x16402d85ab0a3e 0x136a55cc7ad0952) (w 0x19e633c867b0d7e 0x1e640c7826f06d2 0xadc16a82d30f2a 0xb743cc4abf8b26)))) (q (q (q (w 0xd8c0c7826f0f2a 0x164c560c2b706ca 0x253c38d871d0cde 0xc0455f879d0662) (w 0x1c6e3d684a91572 0x15dc2da88a30de1 0x1a9438d48a38a9e 0x19d238dca8b0d76)) (q (w 0x1ae42704ab99566 0x2afe372818f0dce 0x140416e856d0f2a 0x2862561c58f0b26) (w 0x171c2a28ac30a3e 0x269435d871b0f82 0xd4235dca8b0d4a 0x220c353471b862e))) (q (q (w 0x2b0e2548a4c9433 0x169c2f380f110d9 0x15142a385c70f6a 0x1c0c37386d109ee) (w 0x298c39787610afa 0x1f0422e839f08be 0x2a2c35d87b91586 0x1ec44d286a50f5a)) (q (w 0x179c53087a88bcf 0x12743d686bb0f72 0x16da2f3c05700b6 0xe4c1da46a58646) (w 0x1174530c39f0d77 0x15ec38186e70d0e 0x26942f384910f4a 0x2a2e53886cc94c7)))))))) (q (q (q (q (q (q (q (w 0x15b2561c393086d 0x298c55e4ac58a8a 0x2b1e296898a94c7 0x2b26531857908e1) (w 0xe4c2bd88ab0769 0x2b240758463073e 0x1aea455c7a5134a 0x1462343c6e70d0e)) (q (w 0xcc43e04519934a 0xc8c28c8a669593 0x146c17f4a679592 0x2b2e52785b69593) (w 0x14543d8890d12d9 0x173428c854512ce 0x26940388acb0f82 0x1c0c37386d114ce))) (q (q (w 0x15ec37f87010e42 0x179c55e88ab0f3a 0x169c17e451994c6 0xd4428a851b0b8e) (w 0x1cc03880a9091a 0x1d8443685e7134a 0xec423146d18e5e 0x138c4d280750da2)) (q (w 0x1cc03883590ec2 0x259c28c8abd1156 0x14b42b6451994c6 0x14642488abc8da3) (w 0x243c3d045198bce 0x2a44fd46ff91c2 0x14643d448ab802a 0x197633d865c8a33)))) (q (q (q (w 0x1a12454c8a90545 0xee4389890d8e02 0x1d8403a8a5292cf 0x12842328a5388ba) (w 0x1ee44d2805700b6 0x1232531c7a90a32 0x2a943914abd8a36 0x188e3808622954b)) (q (w 0x26945294acb8e42 0x27243424a538f52 0x11a43ca89b5076a 0x14643dc839f14a6) (w 0xc5c14549c98f52 0x25b64b682cf159b 0x22ac1ed80f50192 0x1cbc3b0807500b6))) (q (q (w 0x118c234807100ae 0x15d415d829e959f 0x1b9c329869d085e 0x194e36086c70e3a) (w 0xd9413b89011449 0xb643d08799031e 0xa341808317056e 0x11a43ca8a63051e)) (q (w 0x272423180cb14a6 0x1ea44d285190f72 0x299c32988990352 0x3c4052879d136a) (w 0x1e94397876110da 0x294c23487950922 0x1ee44e484630196 0x179c3d48a630a32))))) (q (q (q (q (w 0xe044b64653934a 0x22ac56780f50192 0x1d8403a805b0ca6 0x124403880570e5e) (w 0x118c529846914c6 0x14643dc85e71392 0x16d202bc7a9134a 0x146635486bd0e4a)) (q (w 0x1e62329c7010d89 0x105c4ba46c783ee 0x22ae25784d88e3b 0x2a5a4b6ca1b0dc1) (w 0x214c34d49c98a8a 0x28961c98853885e 0x289234dc7010d35 0x171c3e04a258a5a))) (q (q (w 0x1b1a529c5450a9e 0xee427d80410376 0x1c4c38086850d9e 0x22c2c58587126a) (w 0x2a2c27b4685811e 0xea43428a530d8f 0x1ec44d2846b0f2a 0x1a163de8a3900ae)) (q (w 0x2a4a531c9350f79 0x1c3c5314a678706 0x1ec427b86cd0e22 0x298e02b87b10752) (w 0x294c2a786ff0f81 0x1ef44d287b114c6 0xea40dd84fa8dff 0x21b422280a50562)))) (q (q (q (w 0x1b3c3388ac114ce 0x1c3c38087110d8a 0xd4418386ff0e26 0x243c2e687a10646) (w 0x153c52987b50f82 0x1a1453185450a8e 0x1cc038872f0ec2 0x1ef402b87b1134a)) (q (w 0x12bc43a46859472 0x15c3d887c10d8b 0x179c34284910f4a 0x1c3e2e785c68dff) (w 0x15a436c1a909d9 0x26943d88a53127e 0x1bfe34286ff0b9e 0x105c37f86990d99))) (q (q (w 0x179c02b84910f4a 0x230c21746858d0a 0x1a661d48393076a 0x280237fc3470569) (w 0x26963d2890f882e 0x15ca4abc957085d 0x1ee251cc53104da 0x179c2488685134a)) (q (w 0x1b7430e405780ae 0x179e03780db0c12 0x111a30ec5d50b8d 0x13aa4d2c0270056) (w 0xf6a529c4f71282 0x1c243014a6386f2 0x26e451a8a1e8c07 0x28d60a6848a9373)))))) (q (q (q (q (q (w 0x20a533c17d08c5 0x13342e54a8b8f12 0x11942214a93869e 0x2b3e1c989569583) (w 0x2452568c419141d 0x6a456749158076 0x1bbe3778576959f 0x23161c984191189)) (q (w 0x9dc569c3250539 0x201a56bc2b915ab 0x55c0644ad9860e 0x15b256dc28d0512) (w 0x2b7e2a38add8a46 0x137a570c18106ad 0x12640314ae3895a 0x97410b4ae58936))) (q (q (w 0x1b3e48286ce95cf 0x1152482ca8710b5 0x2ba61d4857b1446 0xd4e1aa807d06a5) (w 0xd560be8181112d 0x8ec0a6888d00c5 0x16b4575c487090a 0x1742a04aed8922)) (q (w 0xcdc1744aef80be 0x18429f4af184ee 0x180c2f9453d8a7a 0x236c370453f80de) (w 0x2bce2b7859b0be7 0x1b2a57ac41f1021 0x2a0e2b686cb9506 0x7ba57bc52d15e5)))) (q (q (q (w 0x173257cc2670376 0x128c22e4afb8986 0x2bfe291881495fb 0x246a580c21305ed) (w 0x15642da491b8952 0x1732582c4a91607 0x8ac17b4b078a8a 0x2c2e4528a1e9613)) (q (w 0x1f220f8c1bb03e1 0x85c17b4b0d81aa 0x2c460d182f6961f 0x287a589c5211029) (w 0x84417b4b158aea 0x914121829c962f 0x176e2ed8004848b 0xee2335c66b00dd))) (q (q (w 0x1b9c35c4b1992c2 0x1ac42ff46e58dca 0x12d42dc45ff80aa 0x93c126829c9637) (w 0x2c7e25185ca963b 0x1ba590c22f042d 0x83417b46038c06 0x2c960bd82f89647)) (q (w 0x122a36cc7110db1 0x1b9c36d45138a26 0x1b9e1ea84108db7 0x9c2593ca850b6d) (w 0x6c427642298452 0x6dc10b4b2984f2 0xac1ce4b2b8366 0x298e1f38a62873b))))) (q (q (q (q (w 0xe620dcc0290371 0xec0eb43998056 0x76601d81d883af 0x9c20c8c08d0321) (w 0xe407d4271811e 0x3e601c80f881f7 0x3d207bc03901ed 0xf444940f58072)) (q (w 0x90610d82409127 0x9d2022c0370089 0x23c1394275811e 0x32601380c884e7) (w 0x11a20ac0910829 0xac1cd4047806e 0xec601e83b08737 0x104a1d9c03d0765))) (q (q (w 0xac4b840918122 0x104e01e89388057 0x2d2114c08f0451 0x7402140b5803e) (w 0x73601981cc8087 0x36a0e7c033039d 0xc406f40db8062 0x6c601081b081bf)) (q (w 0x37200fc01f016d 0x151c49f40b78062 0x2166019885881bb 0x25e2443c031110d) (w 0x177c00249398a5a 0x17862f080048bbf 0x152002c5e30009 0x17ec02a45e38bfa)))) (q (q (q (w 0x15630080548bf7 0x1ba2fec60900dd 0x183c051406f8c16 0x5b6317816c8147) (w 0xdd2140c6510501 0x19f41ba46018cfe 0x182634a842886eb 0x15da214c6930851)) (q (w 0x1bc42bb460b8de6 0x18be37a85768c1f 0x1aa22bbc6f70aed 0x1af435746518d7a) (w 0x180635e86008cfb 0x199a313c67b0c4d 0x19ec05146678cf6 0x5b633d816c8147))) (q (q (w 0x1ab2331c7110cc5 0x1c441ba467b8e22 0x19fe38886ee86eb 0x185a307c7010c1d) (w 0x1c2432446178e12 0x18ce38586328c93 0x1a32325c70b0c95 0x1c2c214468d8e16)) (q (w 0x17d637c85f48853 0x186a309c6f90c25 0x1be431a461b8df2 0x177e37c85de8c6b) (w 0x178a2f0c6dd0bc1 0x1b742fe45e38dba 0x1be358806e8bfb 0x152002c66d0009))))))) (q (q (q (q (q (q (w 0xe400c40558cda 0x1ee03d80188073 0x62336c7290031 0xdc00c402d805a) (w 0xee01d8018806f 0x6201ec03d0031 0x1e400c407780ee 0x1a4e3af801880f3)) (q (w 0x6234ac7610031 0x1dc400c46a98efa 0x1abe3b480188d5b 0x62358c7810031) (w 0x1e1400c46bd8eca 0x1bbe3c880188dbb 0x62378c7890031 0x1db400c46f38f1a))) (q (q (w 0x1bde3ba80188deb 0x20a00cc7790031 0x3c041400d801a 0x460088082801f) (w 0x10e042802f0085 0x11a022c0250089 0x9441144047804a 0x6e00d866c8107)) (q (w 0xda016c72b0059 0x1cb43494037804a 0x94639786948453 0x1ab2336c7470d51) (w 0x1cd435746938e76 0x1aa63a586b08d2b 0x1b72356c7330d79 0x1d6c37746af8e9e)))) (q (q (q (w 0x1af63a986f08d63 0x1bd236ec7570de5 0x1cfc37b46ef8e6e 0x663a180188de3) (w 0x13b2379c5ed09b9 0x24041b146f5835e 0xc9415c81c3053a 0xb0c1b446f784ee)) (q (w 0xae41b146f9831e 0x8dc0dc4701864a 0x2fc384c28d0516 0x3c4157470b8026) (w 0x11140ac84408e23 0xb0c15c87c48e53 0x1f6415d87c28e57 0x22c023472b8e56))) (q (q (w 0x1cb60d08288808f 0x135a397c17f01ed 0x133a39dc07b00ee 0xa32267c4d300fe) (w 0x135a269c029004e 0x103c2b5873f80fa 0x20e44e087fc8e87 0x1041dc47478fd6)) (q (w 0x1d3e19b85b88e97 0x13aa3abc94f0fd9 0x5ec09a475f8a52 0x1d962a385068ec3) (w 0x13ac3b4c529107d 0x1dc619585b88edb 0x278c3e147578eae 0x1de60bf80f88eeb))))) (q (q (q (q (w 0x11823becadf0f9d 0x1fda3c0c03d0072 0x35422a47858a52 0x132c26680108f13) (w 0x826104851c8f1b 0x20c23c8c2770539 0x20724b8c827094a 0x25c44bcc4a9095e)) (q (w 0x2cb620f845092e3 0x2cbe40884a5101d 0x1c7a598c395085d 0x2cd63a78b338cfe) (w 0x1bda59bc61b0c0d 0x3c3364b3984de 0x19b63d68011001a 0x1ff23d6c08709bd))) (q (q (w 0x47c4354b3b864a 0x11ac16a8592967b 0x2d0619b829e967f 0x13625a1c5ef0e4d) (w 0x56c24e4b459466 0x29262a78a48968f 0x15c25a4c93b085d 0x47442b4b4b84de)) (q (w 0x1be25a6c427084a 0x3ac15746f984de 0x2d461378362969f 0x6fe0e081bf10ad) (w 0x117a0e0c4250cfd 0x2d562338b5381d6 0x17e25abc547142d 0x163a5acc7af0efe)))) (q (q (q (w 0x148455b4b5b88ca 0x128c0658896956f 0x106c20e85d696bb 0x10b621684ee96bf) (w 0xe6403183791469 0x12444d2844707e6 0x29c3b04a358476 0x55c031888d0916)) (q (w 0x8ec4d28aed146a 0x269624885ad0b52 0x16aa51ac40714c5 0x2bac2d44aed90c2) (w 0x14bc2b64aeb8b5a 0x2d8e02083ba96c3 0x2d96008800d0075 0x1f0a5b3c18d09b5))) (q (q (w 0x105c2284b6981aa 0x2db61c984f296d7 0xa7c58e8b37016d 0x106c1c4842e966f) (w 0x17dc1ca84368713 0x45c1744b6f8c06 0x2240f34b718602 0x105c4134b73810a)) (q (w 0x233e06588ce96eb 0x181c2ef83890bed 0x12bc52b43898c06 0x2dde2578b6a94af) (w 0x4125bcc393076d 0x12cc26c4b7b8166 0x2d4e2348b5296fb 0x11425bfc62d0245)))))) (q (q (q (q (q (w 0x1f2a5c0c4230136 0x20d25c1c46508d6 0x27c06d4b858ab2 0x136a5c3c455089e) (w 0x3c35e4b898d86 0x2e3600786949717 0x48a5c7c46b0b25 0x1204dc1650136)) (q (w 0xf1c34880550eba 0x5962a7881280ab 0x21a23aec30713e9 0x9dc5a048698386) (w 0x1bd629b86f49683 0xab25c8c0430771 0x5ec2454b9383aa 0x2e5e08d8476972b))) (q (q (w 0x12125ccc5250ad9 0xddc1cc4b95972a 0x2e76298856e9737 0x29b25cfc5a30909) (w 0x113a536c0eb08d2 0x251c3404ba1882e 0x2e96210844e9747 0x15741d38aa5125d)) (q (w 0x2e9e2488442954b 0x2da5d4c4670885 0xe845d24bab812a 0x2ebe1f2856c975b) (w 0x2ec626c816309c1 0x1afa5d9cba30769 0xca442b4bb58bde 0x17d42fd4bb7864e)))) (q (q (q (w 0xde41f383989773 0x2ef60e187909777 0xb0c5dfc18f06cd 0x2f0e53985989783) (w 0x16da5e2c51f0b5d 0xc42294bc78a92 0x155c2db4bc9806a 0x2242b84bcb8672)) (q (w 0x2f3e43d860a979b 0x16d4506854f1065 0x2f4e51e893e97a3 0x1c6234fc69f0c5d) (w 0x87410246678cce 0x106423b4205832a 0x2f5e1c1844097ab 0x102e230840b0825))) (q (q (w 0x2f6600780110071 0xe8621083a108a5 0x2f6e14f824b0541 0x1b425eec17701e9) (w 0x14b44b64bdf8a9e 0x119422e4bdf97be 0x17fc31b81b097c3 0x2f8e16782ac8bff)) (q (w 0x13aa5f2c34f01ed 0xd1c17b4bcf979e 0x2941a280f697cf 0x2fa6167889d055a) (w 0x13aa5f5c9070dc1 0x96c5904bd797ae 0x15f25f6c2f905fa 0x2fc62b68bef916e))))) (q (q (q (q (w 0xbfa5f9c3071671 0x19525fac2f9045a 0xc7c0314bf78cfe 0xeb442b4bf9863a) (w 0xd741514bfb8756 0x189c32e81e50206 0x26a435386ab0c8a 0x70c06a83a90082)) (q (w 0x24f649e83b88d57 0x114c5feca1909f5 0x3006180828e97ff 0x1682601c0c50515) (w 0x1d5a29bc537061a 0x5d40c845a1895e 0x2ed65da836482eb 0x122a602c17906a1))) (q (q (w 0x1bb43864c07880e 0xe541c6886a9813 0x2f0e5e184d89817 0x303638b86c3132d) (w 0x1c5c607c6c31385 0x14b4609c5991823 0x1a863508986982b 0x64260bc93b09b5)) (q (w 0x306608a811102e2 0x15ca380c26f0e01 0xb742c94c1b9566 0x64260fc469183b) (w 0x3a608a811101d2 0x6c246cc8d90ce1 0x2d7e5af8c218c62 0x28f430784ef146e)))) (q (q (q (w 0x241439085310ca6 0x118a611c39310b6 0x23fc4f84c258762 0x27c60c783650ce6) (w 0x309e06581830215 0xa72614c57f0d79 0x63c3564c2b8662 0x30be2488446985b)) (q (w 0x15ba618c3070b35 0x136a58ec26b163a 0x12cc2da4c33830e 0x52450145558aaa) (w 0xd940a28a02986b 0x51c1b14145986a 0xcec58d4c3586ce 0x239e473857c8677))) (q (q (w 0x114258dc6ed0df5 0x19741504c3781b2 0x25de4bb859c9873 0x19a261dc36f0789) (w 0x288c22946698bc6 0xcfc068829e9447 0xa7c0b485b8987b 0x129450f433f867e)) (q (w 0x5c60b880fa987f 0x3106108834905fd 0x13da621c26306b1 0x2ee40214c4587fe) (w 0x311e10882fe9773 0x10c2624c72112a1 0x4346164c4b8832 0xa3c18083650306))))))))) (q (q (q (q (q (q (q (q (w 0x2c00480070052 0xa7c0658027004a 0x27d43564c2d8e6e 0xa3414782db0602) (w 0x303c33b4c4d8ea6 0xa414682db0d5a 0x9c0058009000e 0x19cc47f8c29185a)) (q (w 0x2c0048007185a 0x1c1c2be8c4c981f 0x303c32b865d0ce6 0x2c00480070052) (w 0xadc269465d804e 0x1ab232ec65d181f 0xb6c614c6950df2 0x17bc2be875305b2))) (q (q (w 0x303c389871911fe 0xa41478301051a 0x1c0058009004e 0xa3c18b86dd145e) (w 0xa432e83250d26 0x9c0058009000e 0xe34217465d8e6e 0xa4600859c985b)) (q (w 0xc046144c4d804e 0xa3414782d905b6 0x23fc2f7857d0ea6 0xa462687130e32) (w 0x2c0048c0f004e 0xc5c1474753800e 0x313e01380291853 0x1a4c62787530db9)))) (q (q (q (w 0x2c39b865d04ee 0xd9232ec0070012 0x2a6c33b475391b2 0xc04607818f06ca) (w 0xa3416d86ad051e 0x2400380270052 0x128c33c4a9b8016 0x1d6c0c785cb06d2)) (q (w 0x9bc54d83230662 0x162c18086950d5a 0xa3414782d905b6 0x2c00480070052) (w 0x19746078737004e 0x1bf446d8c4c8cbb 0x197435e86dd0b06 0x1cdc1928693189e))) (q (q (w 0x19e6003800b0012 0x1d6e0138029051d 0x7bc06581bb0545 0x1cd439982d70216) (w 0x99c1378183031e 0x1d6c180836306ca 0x1bec38388670bde 0x9c01280290b06)) (q (w 0x1af433c8737181e 0x2c00480070cba 0x9c0148c00804b 0x9ec20e867e804f) (w 0x92c12183628053 0x19e612f81d68cbb 0x9c239ac3470b99 0xaac231473784aa))))) (q (q (q (q (w 0x158426385cc8eb7 0x30061d48bfe9537 0x313620f84a508a1 0x16e2627c323055d) (w 0x32c6274c518972 0x314e25c8450989f 0x16da62ac38709dd 0x107c6294c578ab2)) (q (w 0x316607982b498a7 0x257a62dc30f0b39 0xca40b64c5d8832 0x12944c3411d823a) (w 0x19ac1a0416d883e 0x107c252844e8653 0x19ae0bb80f68683 0x161438385ef13ad))) (q (q (w 0xb3c35e82cb0d2a 0x303c0058009000e 0x63c2698025004e 0x1c1668732800f) (w 0x402003c02509a6 0xffc228400981aa 0x306c33a400b88a6 0x1ab434a826f1782)) (q (w 0x2412012c2db05b2 0x23ac34986a90a9e 0xcc4012828b0296 0x1dc03c86b106b2) (w 0x944430831f0a3e 0xe401d889d0dde 0xb640dc4025800e 0x564013c28b051e)))) (q (q (q (w 0x942e785ad09a7 0x944430831f0a76 0xaf45f84025800e 0x4040688b6e8e67) (w 0x1bc40c789a70aa6 0x2b406080c70d5a 0x13b42a881a9051e 0xb4114801b0d52)) (q (w 0x2304483831f027a 0x17bc38286250dfa 0x147c15e857d0e0e 0x9435e825110c2) (w 0x30435649a7800e 0x2fc615b82c70516 0xb341378bc10d59 0xad415886950646))) (q (q (w 0x1c01d80391192 0x1bbc4d387328d2b 0x9435e851f0d2a 0x2fc42c287070bde) (w 0x1af41288861063e 0x4da012c007004a 0x8ac10a4695829e 0x269e0a681348e67)) (q (w 0x1e024f8c2c713e1 0x8cc1384bf188ca 0x306e1f383d8981f 0x15ea5f8c00717e1) (w 0x31c2214b1b9636 0x25a64b489b098bf 0x372630c3f30731 0x151c2b6486590ca)))))) (q (q (q (q (q (w 0x56c0a782fa98c7 0x1816003860485f7 0x18a430c00710c1 0x1c4484063800e) (w 0x21c600388709123 0x2b9256dc00715b5 0x1c01e4ae5800e 0x1e060038780807b)) (q (w 0x1ea01dc0070075 0x1c01c407b800e 0x1de00380768073 0x1e239dc0070e75) (w 0x1c5b24079800e 0x2bae0038aea96cb 0x2f62576c00715d9 0x1c5fc4bd9800e))) (q (q (w 0x2e961b68ba4800f 0x20025fcc26d0bf1 0x1f3a5dec81f177a 0xa7414f81c301aa) (w 0x1cbc15a4c65977a 0x5f407b4c678b96 0x4400686ac98d3 0x121a635c795001e)) (q (w 0x31c09b4c07980e 0x22244d84c6d817e 0x9e42ef4c6f8afa 0x842794c718052) (w 0x4437744f38046 0x31ce3ce800f001a 0x16b263ac5350721 0x48263bc861063e)))) (q (q (q (w 0x56c0314c798c5a 0x11942204c7b87ea 0x15f445b856e98fb 0x19f43924c7f84de) (w 0x320e2b185cc9903 0x18a642c23b00c5 0xa24643c313062a 0xa240ab8c849913)) (q (w 0x540644c85851a 0xac433c82ae9917 0x323e2908506991b 0x1fb2648c31705ed) (w 0x3142214c93860e 0x325e0b38ae8992b 0x3142140c5e10501 0x3182599c41f1666))) (q (q (w 0xb642804c6186f6 0x326e2c9858f1933 0x13aa64ec37b0731 0x327e1c9856d17d6) (w 0x16f2650c1330915 0xcc415d818f13ba 0x3c4072879d0f2a 0x1ea422e84610946)) (q (w 0x19b23cec39f0752 0x16d425184a910fa 0x220c3918aaf0f42 0x944527879d124e) (w 0x138c3e083010f62 0x1ed42e785af09ca 0x147c29685210f7a 0x1a14039807100ea))))) (q (q (q (q (w 0x6a44db479d9936 0x153c2e787c08f6b 0x26de4be8c9f0f7a 0x1e7664d879d0f62) (w 0x117a4eec18f1545 0x32742204c9b89aa 0x16c342879d0f4a 0x328e64e84468f3b)) (q (w 0x293c5578acb13d1 0x1f043d080ad0f32 0x173c18b828d03f2 0x16a42d7858b0b0e) (w 0x2b1c28f81a90f7a 0x23c04584eb09de 0x11943d289b50d0a 0x293c557408f8f3a))) (q (q (w 0x173c18b87c10f42 0x14b43de85a90b5e 0x1f023ccc6850a3e 0x327c2a2854f1332) (w 0x22ec3618799136e 0x1e5404786c10d92 0x1e7423287a508d2 0x2f4c390408f8f62)) (q (w 0x293c2578a510f2b 0x1ea43d885cf0f82 0xea44934799811e 0x293c5578721147a) (w 0x1e8404787a90f62 0x1a143cc85ad062e 0x42c651846c8f43 0x134424580a9014e)))) (q (q (q (w 0x1c3c2e48351059e 0x138c01287a10f82 0x143c286831709ca 0x1e642d485ad0a82) (w 0x1c402c807500b6 0x1a14046808b00e6 0x25f202cc08f0f3a 0x1643de80718a5a)) (q (w 0x1394271825080b3 0x1ce22389a1017e 0x16c64e80590f4a 0x214a02cc79d0d0a) (w 0x14b44bd408b8a46 0x23e05f8446811b 0x143602c898d0f71 0x11ba039c0730881))) (q (q (w 0x3946124685818a 0x1e7609982fc8f33 0x14343de805700e5 0x15ea02bc05b193a) (w 0x2b4501405b915a 0x886110836280e7 0x15c3d2890f0f51 0x27d2286c0590f72)) (q (w 0x1e6412847a1858e 0xd8423884e509c6 0x143402b805900ea 0xd861bf83b084a3) (w 0x22641b0825108b9 0x1d42bd86fd120e 0x1643dc80570f4a 0x2b6a02bc4a30a1a))))))) (q (q (q (q (q (q (w 0x293203ac28d014a 0x15e02c87b900ae 0x262202cc52113e5 0xc5c5e242518a42) (w 0x1e661eb84848a1b 0x15b23d2c33110f1 0xb0c4a147a98802 0x157c2db47b18082)) (q (w 0x12fc22847b98666 0x22741ac47bd81a6 0x14cc136856e8f83 0x214e1358bf88a67) (w 0x261a456c0ad1475 0x289a4a1c41f0972 0x12bc198818f11da 0x26664a48c4892f7))) (q (q (w 0x253a4d0c37d0761 0x2c9c50b49b58952 0x1b3c27c49b78a92 0x27a619881c30d9f) (w 0x15f2513c5310bed 0x6740dc4a4f858a 0x26ec3da84ec94a3 0xcd42dc47b58a52)) (q (w 0xaba4ddc4b5066b 0xe544af4acb859a 0x2d8c2748572964f 0x190c4868ab303ce) (w 0x9bc26f86b70d72 0x79e02082c3031e 0x27ca5e2ca3f0b79 0x31262908bf98352)))) (q (q (q (w 0x157c2db824b09f1 0x32960c984ec9947 0x63c1638aa10b09 0x329e28085909543) (w 0x32a61628bef13c5 0xab24efc32513bd 0x241c2754cab83a2 0x32be06588b2995b)) (q (w 0xc4229fc53f0085 0xc5c2d743118cd2 0x32c60cf81b88cd3 0x1b52512c4171449) (w 0xb5c1464c399872 0x24ba65ac0c51967 0xc1c3804cb78966 0x1d40098c8c8e03))) (q (q (w 0xb341584cb995b6 0xd1c1564cbb81d6 0x32fe25484d8997b 0x1e421afc35f09bd) (w 0x3c5b24cc1866e 0x245602b891496cb 0x1aa2335c0a90cd5 0x15c007800d0022)) (q (w 0x2f760548bdc9987 0x2682399c19f0e65 0x1d245ac49a1880a 0x33162a38aa896b3) (w 0x2fea0dfc033037d 0xae43554bfb806a 0x159404085668d57 0x15c0a580628acb))))) (q (q (q (q (w 0x1e9615d87a48acf 0x9845b2c05716c9 0x33260d488f4998f 0x1b72665c25503ed) (w 0x15c0078011001a 0x333e4438450999b 0x1722668c2630ad1 0x15842e34cd38ac6)) (q (w 0xd346694cd58996 0xbfc0d181d699a7 0x74c1564cd785a6 0x15c0068bd899b3) (w 0xaec192875c97b3 0x3376054813499b7 0x4d266fc05d0941 0x33862468485029e))) (q (q (w 0xf6a671c17d06a1 0x15644f443db87d2 0x339e0fd850899cb 0x1662070c0e100ed) (w 0x7240d84c0d981a 0x5e42434ce98386 0x33b609582fc99d7 0x3372675c18119d5)) (q (w 0x10645004cdd82ee 0x33c600a80f699df 0x28a679c0f10569 0x17742ed80b10232) (w 0x37450c84548147 0x1c8c52b40b18752 0x31dc2d441199106 0x1c5764a1980ae)))) (q (q (q (w 0x295e02b8495092e 0x31de272825b0429 0xc944c7c2bd131d 0x31de63b851c99eb) (w 0x3c00680110d25 0x9b45ce4cf780ae 0x340088024973b 0xcc42de4cf980ae)) (q (w 0x33f6247848a99f7 0x153c5e2cbc51245 0xdb463885fa99ff 0x13ec14e852f0a62) (w 0x226c43384ed09de 0x78c320863f120e 0x300c14488190352 0x1eec3c587550386))) (q (q (w 0xb6c1b18301186a 0x78e1378bc10faa 0x2c9231fcbb308a5 0x29407a46418302) (w 0x1fe25d9c45f164b 0x53c66e4d018af6 0x123445984851a07 0x2e32683c4091a0b)) (q (w 0x12225c6c0570022 0xbc4031887107a2 0x342602b831b0632 0x18c43883cf0909) (w 0x8e41484d0b80ae 0x56c1904d0d8476 0x321a688c2371a1f 0x116c3bc4c8780ae)))))) (q (q (q (q (q (w 0xfcc1fa844688b7 0x345666382b49a27 0x14a44be4d178b92 0x131c2648a8a9a33) (w 0x445c54a8b80ae 0x8e41474b8b80ae 0x15c00385ab1a37 0x5560aa84429a3b)) (q (w 0x119c2224d1f818a 0x124c24780629a43 0x107442c449380ae 0x5e434a4d238836) (w 0x181234ac2fd05ee 0x15c430460580ae 0x18e02b806290c3 0x112449c0571125))) (q (q (w 0x15c448404580ae 0x21c602b88709123 0x1e32572c05715c9 0x15c008478d80ae) (w 0x3602b800c8023 0x2692007c057001d 0x15c57549a580ae 0x2bb602b8aec95d7)) (q (w 0x3222003c057000d 0x15c6424c8980ae 0x15e02b8c7a990b 0x5e418c820b05ed) (w 0x30aa63dc13700c6 0x6f615c8279037a 0xa3a110c2270441 0x17e252fc28914be)))) (q (q (q (w 0xc640314d25877e 0x4da694c31b1a4f 0x34ae17b82fd0696 0x34b617e8179026d) (w 0x2f02697c1b30511 0x14844104d3184de 0x15642f489d89a67 0xc2c184886a8bd3)) (q (w 0xbb4175827d04fe 0xe4c5a48a1085d7 0x16a424c80068613 0xb1c3e8430b8b56) (w 0xb1c15e87c49693 0x34de1658c849a6b 0x256269cc3191645 0xf440314d3b8a02))) (q (q (w 0x34f624384850256 0x15ea69fc4191475 0x1472511c4171446 0x246426e4a1d943a) (w 0x35063c684629233 0x6e26a1c34d0559 0x351656d80c900ba 0x9c26a3c2cb19b1)) (q (w 0x8c60fb81f50462 0x236618388d90eb9 0x172a47dc8fb1a61 0x25406f4d498baa) (w 0x34007801881bf 0x9bc5794d4b8022 0x339e67382f69a9b 0x2dea6a7c0f108c5))))) (q (q (q (q (w 0x98c00741898312 0x1ac25bdc40f0302 0x98c6a8c00d0022 0x1f5a6a9c181081e) (w 0x10c26aac4a31462 0x2dec6a94c17982e 0x31661a78c5896f7 0x354e6a784cb0019)) (q (w 0x350600883af1a81 0x354e6a784cd1aa5 0x11026abc1a71641 0x426acc447020e) (w 0xba26adc34d069e 0x8b410b46678cce 0x35760bd82ff0c82 0x161445bc8b71695))) (q (q (w 0x13342658b649abf 0x358e0a681389ac3 0x2cf25a8c2c516a1 0x2fbc2b94b3d8236) (w 0x34860628d2097df 0x2ee60c6818f1771 0x1c6b2c1b70521 0x31422183f115ca)) (q (w 0x32526b3c4671a42 0x3bc2314d6988ce 0x301c531848a81df 0x35460078d509ad7) (w 0x3ee0bb80a901f5 0x35b60be817705fd 0xa72676cc8719d9 0xc6c0314d6f90b2)))) (q (q (q (w 0x12141e58c9c9ae3 0x26c44104d73898e 0xa3c16b80c89aeb 0x5c1cd4d778512) (w 0x35ee49684ea9af3 0xe626bec4af1045 0x22c40b4d7f8796 0x1df43e84d819076)) (q (w 0x20dc08c80dc8efb 0x360e4228825107a 0x1f3c3108b431a61 0x20e440f87e31066) (w 0x361e257881e9b0b 0x362642284af1049 0x362e00b8d7f0909 0x20e43b68beb15bd))) (q (q (w 0xb641444d8d907e 0x35ee6bd8bd09b1f 0x34ba6c8c52d1b1a 0x36446c14d9385b2) (w 0x362c25184c109ca 0xbc42d78d730706 0x35fc42e4d73980e 0x2e1441d4d7f802e)) (q (w 0x15ec444876c970b 0x1d7a6c5c843108a 0x20d44208c57125a 0x105c3ff492d9076) (w 0x1b2c56f4d919002 0x249441c4d9581ba 0x52c09a4925904e 0x1fc04083569b2f)))))))) (q (q (q (q (q (q (q (w 0x12226b9cd731afe 0x210a6bfc18102f2 0x22ec38185b90afa 0x210a6ccc6c110f6) (w 0x153c6c3492d925a 0x1f726cdc5b90b6e 0x20543f7881319ca 0x367e69a857c9b3b)) (q (w 0x368629685211079 0x368e1a4834b001d 0x369609a805f0731 0x1f400b80131ad6) (w 0x3540584da789ca 0x20943ea87fb0163 0x3a6d4c83d106e 0x369e6b98ceb1b4e))) (q (q (w 0x1db2477c8ef1b3d 0x367c6cc86fb11da 0x23bc422476d9a6a 0xb5c281476d8eda) (w 0xe0c496876d1806 0x3c1a183490646 0x298c24284a319d6 0x35ac17885af1ae6)) (q (w 0x1402281cda71af2 0x35ac17885031b26 0xc82281c4e51b4e 0x30c23b6c05f00c2) (w 0x105c6c0485190a2 0x23be40b88411046 0x20fa496c0a71b2d 0x26044204d739362)))) (q (q (q (w 0x23fc46d857b1076 0x362c2dc87210e3e 0x206c03888449af3 0x362e1bd80789b03) (w 0xe6a6cbc1c310dd 0xdec1cd4d998022 0x369e3c0873a9b3f 0xa2a6d5cbbb0909)) (q (w 0x31bc4044dad85ae 0x279c03c4c6f900e 0x346d24daf86f6 0x36ac2638daf0022) (w 0x36962818d6b02f2 0x36be41e8559106d 0x36c60408a630909 0x140423282d30b25))) (q (q (w 0x2042e884d709fe 0x33ac1ab83531b62 0xf26d2cda51b3e 0x36ce0788db1875e) (w 0x1304008800d0f01 0x36366c688449b6b 0x1f4a6aacd551085 0x23fc2f7858513ea)) (q (w 0x35542dc87210e4e 0x135c23382b1056e 0xd5c1a9808104be 0x2eec24284a30b86) (w 0x5345d38cdd0b0e 0x35ac2d48301125a 0x33ac1918da50b5e 0xde403d43539b3e))))) (q (q (q (q (w 0xe0c6bc49f594c6 0x1cea5d3c4a30646 0xd1c5d3837b17e2 0x217400884e6974f) (w 0x362c1ac4cdd8692 0x16bc6758ba719ba 0x4cc4fa848505e2 0x367c1a985031ad6)) (q (w 0x27d60db8d8e86a7 0xac25d3c08106a1 0x151c5534cdd80ea 0x209c41c83a9082e) (w 0x2ef43ef4d55907e 0x153c4024bbd8fe2 0x117c6d9845c9af3 0x11742348bdc9b3f))) (q (q (w 0x2a6441c4da588c6 0x32826d9c83f108a 0x315a6dbc00d080e 0x259435e4a3f947e) (w 0x31da6dcc6b10946 0x31da6ddc2630412 0x2f7c41a4dbd80c2 0x36ea6dfc8431082)) (q (w 0xe626ddc3531776 0x36ac2e28bbb1b7a 0x33ac6dd885f0022 0x36ec675835706a6) (w 0x36e60068db89b77 0x36f628e82f50915 0x362c6de840f1b31 0xe746bf8ca1090a)))) (q (q (q (w 0xe766dd83530a06 0x98c6bfcbbb1b79 0x35fa6c5cdbb06a6 0x36ec6d583530b8a) (w 0x24fc5f88d4a9aff 0x330c2df8721147a 0x103c5bd80111b72 0xc8c5dd8dbd0a8a)) (q (w 0x140c6758db70946 0x36ec6d58d8b06a6 0xa3a1a9cd7f073a 0x5e409a439d990e) (w 0x279c281c48d029e 0x2dee1f883988b7f 0xd4c6bfc3f11939 0x362e055807686a7))) (q (q (w 0xa326ccc17d02f2 0xb1c47d4db7859a 0x36e613185c691f7 0x20f441280dd106d) (w 0x200406a87c69b77 0x3706165828c9b7b 0x370e0ac815b051d 0x3226e2cc571025)) (q (w 0x371e1478289059a 0x206a6e4c25503dd 0x20926e2c8151b8a 0x140a6e5c819082e) (w 0x21a2281c01507ae 0x130c22e48698582 0x131c2b086e69b9b 0x373444985c69b9f)))))) (q (q (q (q (q (w 0x3c6da4dd18986 0x362e2728d8a9b6b 0x20826e9c4c117b1 0x131c0084dd5895e) (w 0x374c2304dd78692 0x15244194dd397c2 0x260456c4dd98a9e 0x3409a4ddb8b3a)) (q (w 0x377e19588069bbb 0x12126f0c32b1015 0x378e5dd839907e2 0x45438581710221) (w 0x202c19b87fa8223 0x1c2e0bd892c82e3 0x2f626f2c3370fdd 0xabc156803903aa))) (q (q (w 0x1214385848a9bcf 0x37ae19887ec9bd3 0xa226f6c5d50b91 0x4bc03b4def836e) (w 0x15ae03e856a9be3 0x8226f9c52d17ad 0x20410a4df58ac6 0x2f7c6a84df78a3a)) (q (w 0x1fd26fccccd1986 0x1c226fdc8050e9e 0x29401c4dfd85be 0x16ba700c4e51bff) (w 0x38161e88e03800e 0x1fe2703c2770cfd 0xc943f74e0984ee 0x20d45f987f89c17)))) (q (q (q (w 0x203a706c8090fce 0x1fd2707c813130e 0xc945de4e119562 0x1fc25dec8010fe2) (w 0x230c1da4e119c22 0x1f72461c3a91426 0x1f3a37cc7c90df2 0xa22709c81f143e)) (q (w 0x12bc4004e158596 0x2dd65ba881a9c2f 0x210a70cc1770911 0x5fc70c4d7d9afa) (w 0x386e19588049c33 0x1ba259dcb3b1019 0x2a401c4e1d8d12 0x38862ac8e1a9c3f))) (q (q (w 0x388e5b28bd90565 0x38862dc8e211bbd 0x373457d840d0761 0x2b5e0e18ad69c4b) (w 0x322713c54f155d 0x38a6147828905b6 0x20143ff88c31001 0x38ae19287f49187)) (q (w 0x1f1c3f680b1100d 0x1c22716c8051002 0xb3c1468e2f8342 0xb646f4828a9c63) (w 0xe6428083f10eda 0x16a2719c4ff1776 0x13fc2e789a50056 0x2ce43f2402b9c66))))) (q (q (q (q (w 0x24b259cc7f71066 0x37a46b58a6300fe 0x35566aa881a9c67 0x1fa43fd854f13d1) (w 0x1dc6fc4e35906e 0x110a71bc07900f6 0x85428e4e399bd2 0x4c6fb89e6842b)) (q (w 0x2e543a1876109ae 0x38e423284850916 0xe6402f806107e2 0x13fc1cd802b1776) (w 0x1cfe040873e8057 0x238c1678e191bcd 0x18fe1d4863e9bcf 0x1f7c4108ce50fe1))) (q (q (w 0x27843af4ce5903e 0x21ec38a860c8ebf 0x36a46d0830117ae 0x19a427281a705ee) (w 0x1a8c4838df293c3 0x6437783a90f12 0x278436e86a90d5a 0x19a471284c71bce)) (q (w 0x128c22180bf192a 0x36346d08d7a8d5b 0x128c5dd86ad09ca 0xe6c33483531bc6) (w 0x278627f83830056 0xec46f38bdd08c1 0x278439d4bd78982 0x378c67e86ad17ae)))) (q (q (q (w 0x13fc1a98bbb0732 0x110c05f8c950056 0x14b452946ad8736 0x330c2e483a90a8a) (w 0x1b7403d80190e76 0x32845ca81a100f2 0x16345dd8de3051a 0x1ab421e84650b0e)) (q (w 0xd4c1c1866909fe 0xe722c6c39b0056 0x124c356cc871612 0xe6c2c683f1087e) (w 0xbfa015c02b06a6 0x275c3f243538426 0x1cee19887f48b1b 0x23a24ebc8391b0a))) (q (q (w 0x16ba474ca0d0a92 0xcc43fb49e18632 0x20ec3af884094a7 0x2b262418ac89613) (w 0x37645ebc119127d 0x33f6419883f1042 0x33ea6bdc52111d1 0x1fdc6ec8571150a)) (q (w 0x253c3fb4d85907e 0x212615e88489b1b 0x349a6c6ca0d1b19 0x327a693c5af072e) (w 0x38842da4de78a92 0x20f46f388189be7 0x374e2328dd29bcf 0x1fa26f3cda11bcd))))))) (q (q (q (q (q (q (w 0x11ac64a4df7942e 0x269c02e80269c33 0xaa710c135125a 0x28c43ea402b86f6) (w 0x365c4428ad69c77 0x1fac41f87fd101a 0x6dc14648859072 0x1f740e187ee9c7b)) (q (w 0x39066438e289c7f 0x1f7c40f8a430fe1 0x39161958b3a9c87 0x1ada723c0071b8d) (w 0x4c42464e498ca6 0x38745b14e4b8022 0xbf412d82169c3b 0x18466f4e4d85f2))) (q (q (w 0x393e1e9807a99bf 0x111a728cbf50925 0x3092342c4410d0a 0x118a612c01117b2) (w 0x345c54e539342 0x56c1f484a09717 0x2fd417c848d0926 0x29a272ac13310fa)) (q (w 0xf3c0314e57873e 0x396624384850256 0x375272dc493088d 0x22ec4768d8718ae) (w 0xd141a1800e9bab 0x397e1d488249cbb 0x121a727ce4f10b9 0x37642db4e618926)))) (q (q (q (w 0x16d42a7873a9cc7 0x58c081473b8b72 0x31c72d416382d2 0x2e462fa8b909cb7) (w 0x3532071c0e30071 0xb1c3e14d4d860e 0x236c3da4e65858a 0xff461d47b5920e)) (q (w 0xe5429a84ea9ccf 0x32c61158cb09cd3 0x34f2735c3d107ed 0xcc27d4e6d90e2) (w 0x8340314e6f806a 0x39ce04384e09ce3 0xbe417b812b1ce1 0x39c469c8d709ce3))) (q (q (w 0x2e360068b8c9ae3 0x39d6043808906cd 0x1dc273bc4931a79 0x8440064b439686) (w 0x395446f82ff098a 0x33b40314e798266 0x39ee470869299db 0x2dfa73ec0430775)) (q (w 0xbb417385fd0286 0x65427c85b30abe 0x15d420e8b5f0326 0x39fe1898dee96ff) (w 0xee2740c1d316c9 0x3a0e04287a70752 0x198c2778b7f085d 0x1c7c329869b147a))))) (q (q (q (q (w 0x3225bfc5b70e42 0x81c17b4e858026 0x3a2601583f69d0f 0x321a745c25b05f1) (w 0x107405a4e8d87a2 0x3a465ef88249d1f 0x1f1a749cbdf1031 0x54c1454e279c4e)) (q (w 0xa442c4e9582a2 0x3a6673f84929d2f 0x2b6a74dcd0d0925 0x279c1bf84e70342) (w 0x286274ec2cb08ba 0xc8c6484a5794ae 0x36b406088609d3f 0x2abc70b4ea18b5e))) (q (q (w 0x4ac2898cec9c2f 0x33b636c8c8e8a27 0x2576557895d0fd9 0x8ce11b823303dd) (w 0x16aa751c13300f5 0x1e72752c4951a52 0x18142d64ea7841a 0x111a754c861092e)) (q (w 0x1c1f983eb1bd2 0x12442d685a9062e 0x154c5d888549d57 0x13e4121856e9763) (w 0x90e4418ab30aa6 0x31aa756c0e50071 0x1bc2757c4a31462 0xd2c6d18011001a)))) (q (q (q (w 0x209447088009d63 0x3ad626185c69d67 0x1e7272dc05d1cb5 0x111a55ec133157a) (w 0x139403c4eb7925a 0x5e4729848c9d73 0x376a75dc4c302fa 0x376e2bd86fd11b6)) (q (w 0x27ea75ec34d0b91 0x203a4fdcddd0022 0x3afe4098ddd927e 0x3b0627d829b0dd9) (w 0x1cd2728c47f1ca1 0x36ac3424ec38a8a 0x3a0e74187ae9b57 0x24b275bceb7090d))) (q (q (w 0x3b16243844702f2 0x1da763c14d0641 0x1212764c34b1caa 0x5e42e64ecb87ea) (w 0x5cc0be81129d9b 0x33d613b8cf48227 0x37c2683c40d1a0d 0xa3a767c48d09ca)) (q (w 0x10246684ed18476 0x1fc03e85689da7 0x2b6656c8b389dab 0x385259cc2cd01ed) (w 0x21c42d38ed7836e 0x1ffc50288009db3 0x3b6e1928c72940b 0x18a76ec3d10909)))))) (q (q (q (q (q (w 0x4d42464edf829a 0xf4e03f801507a6 0x1732770c34f0b99 0x1fc5d34ee3869a) (w 0x3b9657785ae974f 0x1fda773c547103d 0xc7476b4ee9857a 0x3bb666885ca9dd7)) (q (w 0x1f42777c4911d6d 0x285c3ed4ef1831e 0x9ac2a98af69de7 0x30c419286669deb) (w 0x121a333c277060e 0x12326f8c7991be2 0x3342681c4851a06 0x3bde2e385cb1a0e))) (q (q (w 0x215277cc49115d5 0xeb40e588870146 0xe3427b84f9146e 0x15dc5e78883072a) (w 0x28e13b84170c16 0x15de40a85591035 0x156641385591041 0x1174305c9a11a05)) (q (w 0x37966f287fe9df7 0x2f8277ec01501e9 0x24fa305c8970c16 0x138c6ff4eff8be2) (w 0xb3c2728e31191a 0x3bee77d845e9e03 0xa2405681a9118d 0x442463c3930516)))) (q (q (q (w 0x44606282db08d6 0x26f2781c90115ad 0x2fcc3f749bd8352 0xfc57c4f058fba) (w 0xee427d85730352 0x243451e8ab311ea 0x30c438987150ca6 0x2b1a57cc52d0752)) (q (w 0x1c4407485190a2 0x3c1e16c8af9158f 0x3c1c3ff83931185 0x1a62461c4ff0a02) (w 0x3c264128f07882e 0x2032461c8c31032 0x35343ee4f0b97be 0x285c3658a429a9b))) (q (q (w 0x2f7c428881a9e1b 0x2f6444e48518a5a 0x1212787c34f198e 0x24b46e045bf8b7e) (w 0x2274246807f03d6 0x353c07889a10762 0x13fc27284e31c6e 0x3c4e1c9881a9e23)) (q (w 0x3c566d9897d1d25 0x3092428c8511e15 0x171c75d8cd504c6 0x3bec2c385cb1dee) (w 0x230c4288ebb89fe 0x1fec13b8c2290a3 0x1e2c3aa880b1e22 0x76c75d88450a9e))))) (q (q (q (q (w 0x211440c85011bce 0x21464618ebb10a2 0x13da461ca3d1bb9 0x24143f7493d927a) (w 0x37766ca880e9847 0x2052788cf050ffd 0x38f42494ddd9bba 0x38dc71ec08f017e)) (q (w 0x139478084e31bc6 0x36544134f17859e 0x365653d8cfd17be 0x3c5c6ca8a7b1b05) (w 0x334c2b08f0e9b2b 0x2272787c5cb0b8e 0x111405f8dff0076 0x138c6f18f0f0b0e))) (q (q (w 0x3b4c2df4f0f89ca 0x238a2dfc5cb0b8e 0xf4c1c08d5b1a06 0xd3c06280f69a07) (w 0x68444e8be3051a 0x396c68184e7034a 0x3c3c29e89e70056 0xb3c4288d951d76)) (q (w 0x139471b4d5b89fe 0x37642a3883e9b2b 0x171c5d38cd09da7 0x38f46ca4f0f8b96) (w 0x365627f82d909c6 0xe5c2a1843f1a19 0x2eec6f1802b090a 0x13fc16c8d95087f)))) (q (q (q (w 0x209c7698efe9a1b 0x376477f8e909b2b 0x182c67e8d831b2a 0x13fc28088511a1a) (w 0x124c1198dee9b07 0x1dc01d80371d6e 0x139416c8e3d09c6 0x6941194d9589fe)) (q (w 0x1e44fd4eff8e5a 0x4d24fdc07700f6 0x8cc24681d900fa 0x27ec77f8def0702) (w 0x161c42580451dfe 0x396c24784931e1e 0xb6421f8d951c7a 0x356c2808d8309fe))) (q (q (w 0x161c2e5413590a2 0x10fc09a84411d8a 0x13fc28082d91b06 0x2f4c721413590a2) (w 0xfd42a14851947a 0x15ae03f856a93f7 0x379a5e9c54f1089 0x356e6d08db31e2a)) (q (w 0x13942318d4f0071 0x360e3cc84851342 0x121c24289a11b49 0x2f3e1c98bce9b67) (w 0x249a57ccaf90ffd 0x20946f3c3a90232 0x2bfc6a64f15908a 0x20dc038881295ff)))))))))) (q (q (q (q (q (q (w 0x2a4278bc1351a9b 0x34344198dd91306 0x14b441c8f170a02 0x3652548c135106e) (w 0x13fc28082d9087e 0x8cc2494d0d9e2e 0x212c220872d008a 0x340c2c386a9034a)) (q (w 0x10fc72d8e3d0b7e 0x13fc09a850105b2 0x8ce6868f171522 0x195c3e782bb10f1) (w 0xc942c387131096 0x1fd413b8f0f1862 0xb6421f8d0d0466 0x201475d881f0a02))) (q (q (w 0x13fc78b852d1522 0x1f4209ac135106e 0x17bc50b8d310a42 0x2abc39187271566) (w 0x2fac27642338656 0x10fe41f8521142e 0x10fa2dfc521136d 0x14844f642338466)) (q (w 0x8cc3f587e5155e 0x12bc1378d7a8467 0x200440687db100e 0x32e40d482328d53) (w 0x148450b42338d52 0x21c40db8e46936f 0x2bac4f38495092e 0x4d477d858714ae)))) (q (q (q (w 0x39ac7014a9189fe 0x14e44368d369a1b 0x2040488d0d0a3e 0x22745f1817d06ae) (w 0x194c51e84f90376 0x3b642a78aaf0e42 0x3b74003486d94ae 0x2dd440d88c71a1b)) (q (w 0x200436287fe918f 0xb64463886d0d8b 0x4d427f8a571db2 0x295c76c87990736) (w 0xe6e2808a91026a 0x3afa436cc9f1035 0x1c843298a3d1326 0x148443686c5155e))) (q (q (w 0xe6c463ced319fa 0x37ba1cdc5011522 0x36cc24a8871000e 0x33f627f82d9026a) (w 0x64c13b8b5f0c1d 0x226470884eb044a 0x24a448686530726 0x28f47378ebf09f2)) (q (w 0x153c55787210ca6 0x35ec5eb88009af7 0x1a6440d4bd78a9e 0x2f5e5eb882716ea) (w 0x3fc0c1810b0f9d 0x137c056803f0196 0x1b0c21983bb16ee 0x1c9434d890d1292))))) (q (q (q (q (w 0x366c1c984170e42 0x1404548881f1b0e 0x201440988390656 0x3fe27f82cf0736) (w 0x309a0c1c1db17ad 0x2ddc26f80ad007e 0x10cc1dd8e130737 0x1a6c48689490d86)) (q (w 0x105c48f87210e4a 0x207c6c383370726 0x201440988390fea 0x140416c8cfd0306) (w 0x10ba07fc4ff01fe 0x46475f469f8d3e 0xe6c1dd4119901e 0x24344a486c30866))) (q (q (w 0x385c6c6439b8d36 0x10ce6ec88510e42 0x21c400382390b55 0xb3c65c4a91892a) (w 0x2a4469d8f0f184f 0x172c6688409090a 0x3fc2e78a570e1e 0x3c3a67ec13509fe)) (q (w 0x2a440038cfd1c2a 0x33442048485092a 0x173c2e5870f14ae 0x3fe07f813509fe) (w 0x38ca67ec3930d3d 0x11040a5802b10c2 0x12442c38443090e 0x13fc09a80ff134a)))) (q (q (q (w 0x4d615d875c81ff 0x227412f807f06ad 0x353c07887110762 0xa2c0ac80c9002a) (w 0x2206440828a9a9f 0x3226a7c2cf1a9d 0x3b1a6bdc0a70296 0xa341458e31036e)) (q (w 0x36cc6cac4871af6 0x385e07f859508d2 0x1fba719c20116bd 0x365209ace0b026a) (w 0x2b6c3b680bd0942 0x6a409a8e151b82 0x194c2f788f50df2 0x14b42cd87130e32))) (q (q (w 0x1c43ff87c9060e 0x2be47808f10826b 0x11a4409880f1bba 0x2b1a37cc0ff0b2a) (w 0x4d423486f9144a 0x204a09ac0ff0b2a 0xb3c16c80711e22 0x11a47844135826a)) (q (w 0x3c2441b46f9906e 0xa440d48898944b 0x244c35b80ad0ca6 0xe4c6878ac789c2) (w 0x1f540c78e1719be 0x3fc2ca88190df2 0x4d440c8a25026a 0x2b6e7818d30944b)))))) (q (q (q (q (w 0x1fec3f487d5064a 0x289416782d905b6 0x4d609a880b106e 0x273e13b82bb139d) (w 0x206a512c2cf0b21 0xb6c2ca4d0f9d26 0x385e48089ce9b2b 0x203c3f787c90eba)) (q (w 0x382c3f787c90576 0x391e19287c48ebb 0x230a735c1a90521 0x108c4e848c38a9e) (w 0x2c36586880e93a3 0x3c3a314c6290245 0x173c2c88a57059e 0x327a749c13501fe))) (q (q (w 0x367440d4ebb8a42 0x22146ec8c9e9b3b 0x1c2d5851f1b3a 0x125474980ff140e) (w 0x15dc08c4d9d826a 0x1a6208cc8131036 0x1a66413883916ea 0x28946ce8aeb0269)) (q (w 0x1a6440d4d9d81fe 0x28c25889b88d33 0x3b6416782328147 0x3b4c29080a30ffa) (w 0x1efc3eb883f16ea 0x20e440687590f1e 0x21c410c88271036 0x1c9436188aa8147)))) (q (q (q (w 0xdbc42b4233955e 0x3340e58cad07f6 0xaec0e4829f01a2 0x249c2908c8f04ee) (w 0x20843f887cb09f2 0x207c3a087a70eee 0x195c51e86d90466 0x391455787210e3e)) (q (w 0x215e4f380c886df 0xdba4dcc2cf0516 0x27d4354436f9bb2 0x125c05189b906de) (w 0x21b2051c5a710e2 0x20e441f8ed30a42 0x21b62908c2286df 0x13b24dccdd9102a))) (q (q (w 0x148444a860f1c66 0x1d8c3e8827713d2 0x270c32987c50e62 0x1c7c36c87210432) (w 0x1cc655787250d86 0x1cc44fac9931065 0x2abc39086531372 0x201a398c36f1bb2)) (w 0x376439887ff1d76 0x3a4c0518d4f06de 0x367409a85a710e2 0x147))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,16980213949),(4,84628017358724685541613588),(5,1540278906820091926),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,963876983758012502),(13,106663500726277),(15,1243039678521843730),(18,9335119983614356635794),(19,1121499672852316308),(20,229253879095315),(21,129758010237125),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,145138219417609),(34,1245321),(35,1376393),(42,17613853160288775911932482322849480708),(43,130306960498860),(44,8121049124),(45,8120729636),(49,13691617436),(55,14942214005766452543494),(56,1024085),(57,186926976655445),(58,954864287079399575),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,1450155),(69,563008782998323268),(70,1024068),(71,120960574849171),(72,1712334),(77,1270064574820999191),(81,616564869915916617361925816472),(88,3948067154218348634137),(90,1243008891927830546),(91,10256777031044749778962),(100,954848893111279762),(109,10256632915856673923090),(110,196819762864215),(111,10256777044239291965461),(112,873787398823288983),(113,873798943896707223),(116,65289927187889774153334920),(119,999917328065093779),(122,819742003801809042),(123,963857191877664914),(124,963870386419859607),(125,117659959255191),(127,128108004597946),(136,75263528436841001277137032),(137,7969853728537095381128),(140,1144042962575589460),(142,130869688371029469389119510),(154,9298280531517318529210),(162,102770500975310554949681181),(170,972894628306198676),(177,10330604554030355259400),(178,116556756279380),(182,188023401308247),(184,9297996782744386895935),(186,14966595740),(193,76774685706857888081059943),(196,10330559518033947336712),(200,10805821596),(216,1315075283132653602),(220,94569275629730),(222,1396185707164540963),(223,2089281327771039405301756061679620),(224,229254281846834),(230,10846928735012546469922),(231,10847144907794660253730),(235,95668787273890),(236,100067236438178),(241,6490995070208541894767465902563369),(243,6308569113),(248,8560118009301034106919),(258,1342130966160039973),(260,8781713157803979694253),(266,589330793994077818007768629410),(272,1441211808303480877),(276,106663500726289),(280,8560118008201522495624),(281,69826371051579),(288,1342104578082299938),(289,233653469503535),(290,11437233557518980358191),(296,8121049173),(312,11879694508),(313,11879694504),(314,11879678120),(320,163425616602532670644250787844),(373,427415423581759406123752360328824545656836),(381,995399983804268701),(388,50033618231378),(389,140754468831445),(392,307032101584110996091390001156),(404,2555776747748960717202868393869318),(410,210015244501023),(413,210015244214303),(415,115463853326510728799469599),(416,188022595969094),(425,1058450378587398298),(426,1121514519010992287),(431,193520355188785),(432,1687751),(439,139653681938558),(442,15384953893329838833731),(452,3791242392715865111832347824879312316426928132),(456,23891640397),(460,13691822274),(461,71288390624017431593231717050794786884),(462,112162736734356),(464,188022327369750),(472,13826056386),(473,14362927298),(489,8191340770857976283292),(493,1053963822665654466),(517,1004421478589440150),(521,13826056389),(522,1712332),(532,118780282578426337146978322),(534,1603328202158407701),(537,70730056491688951932772455),(543,9371999901033871777828),(557,1004412130525642903),(585,121510733455532),(603,1540287703517159503),(615,139652943790294),(617,9187473947590642647197),(633,23891640325),(641,71032583252144118314819770),(645,896368328881499156793367478314),(646,139102986395757),(649,586854611130726402679532519581),(652,188574767890526),(661,195720251088973),(665,202318529019949),(667,25502392365),(670,16913375466),(671,193132550251319538200571092998),(682,25636626511),(684,9371999949412451016790),(690,17047609578),(691,112161730027669),(693,17047609503),(699,9371999948312939389012),(705,25233924151),(710,96722699402059845588156448),(720,1720477324451766359),(733,1720444884026638395),(735,69826169520169),(747,14351864145614343290884),(748,8121057348),(749,14499438098204019703812),(750,14499483139698522718212),(751,14647012050793696116740),(752,14794586003383372529668),(753,14794631044877875544068),(754,15089787958356128956422),(755,1582161660512826952449269436645382),(756,572015983461122086),(757,3022942),(758,23690313776),(759,3547457),(760,24093106283),(761,3121521),(762,3252489),(763,14315015698961427202052),(764,1582216129875072045039775274549252),(765,14610163604140780027908),(766,14794640053176776130566),(767,188180185631299740482142339076),(768,15827675751098868072515),(769,14351918195407746891782),(770,1139541013624758459),(771,14610172612439680614406),(772,123313754401981196552126482),(773,9187478468235586347194),(774,25502392380),(775,28253503538),(777,3252501),(779,3186967),(781,3252503),(782,1148556460089524446),(783,2547993),(784,210015244607575),(785,3449113),(786,3514649),(787,3547417),(788,14351972229807048187922),(789,3219739),(791,28723265586),(793,3219749),(794,3252517),(797,3252519),(799,463918595878453270),(800,122608164495519),(801,3449129),(802,3481897),(803,3547433),(804,3186987),(805,3219755),(808,3514711),(809,3449189),(811,3449143),(814,1441184869865873447),(816,3383611),(817,3416379),(819,563009331009085466),(820,139104060407995),(821,117658147291287),(822,981897980142665818),(828,105014636109986),(829,3416411),(830,3514715),(831,27985068082),(834,1117013668229980356),(835,28521963590),(836,3514697),(838,3219787),(841,873800593164091450),(842,8154442768665032343698),(844,139652339761278),(845,3449173),(847,46734747664434),(848,463922444504809497),(850,210019539738734),(852,9371999949417484714042),(853,3800421137435416928281),(854,918838790138994836),(855,1053948976305422442),(856,1144020968852832382),(861,22012403782),(862,1116999371088609400),(865,3514721),(866,7896161328931795689530),(867,68726859554886),(869,3023207),(871,572017632728301606),(872,24697086062),(875,3383659),(876,3416427),(877,3481963),(878,1135013769598091388),(882,3023201),(883,71939757236704607144108230),(886,27716632626),(887,873798394140835894),(888,954869784503271508),(889,59379936526368),(890,195721458720809),(891,3800299527601094262825),(892,9298280528764109553749),(895,1148520721598955670),(896,1441220604195168297),(900,101166345371796),(901,122608030015637),(903,1148557009912447198),(904,968378385838825619),(909,9334912792741924946078),(910,7248470101),(916,118761551593629),(917,100066833662009),(918,12617973923),(919,1004420374849577106),(921,102266259726501),(922,1148548761762881719),(923,12819243180),(925,210018935758942),(927,139652943757487),(929,139654017573078),(931,13209012771148224512070),(933,180324604911641),(935,1720444882952609847),(937,562984042308763680),(939,1720477324451766366),(941,8191322751511396016295),(942,64685353588608617151103035),(943,68726657941564),(944,1004404981955256466),(946,1630362445917511754),(948,1144042956669296749),(950,138552223965370),(952,210015244501051),(954,1657417032050507800),(956,1004420376862851223),(958,1657453315934363672),(960,972895730032459922),(962,1053942376752324662),(964,12617996332615760011289),(966,1148540514955976878),(968,11437260581316170539046),(970,210563859538007),(972,1058467972988494019),(974,986391685037899923),(976,1441218405373280281),(978,11437553330685045260313),(980,202317388046415),(982,23623090193),(984,162730472669209),(986,229260523446379),(988,210015244574767),(990,12618144951404268347417),(992,76775976884360857431294102),(1059,12617809977),(1060,100066833408057),(1061,118761551593625),(1062,196825936879654),(1063,66525956866098),(1064,15533122380450533064807),(1065,193141617527008043445176549380),(1066,14462598659850004201478),(1067,1053958871507468437),(1068,2089281327771555914135819929124868),(1069,1720444884026351671),(1070,1148538865957069002),(1071,1148547112361484495),(1072,139104127639708),(1073,227056533954630),(1074,66527634972759),(1075,3383607),(1076,4464575970687882510377),(1077,1541626551262151142884897198227460),(1078,64079783626435809533132859),(1079,196819762864166),(1080,139103053766828),(1081,3137877),(1082,56631157776469),(1083,93695551328666912121307177),(1084,93694961032856553415655449),(1085,3481957),(1086,999920078253678739),(1087,1148548761293119647),(1088,1531327239747706962),(1089,3481959),(1090,9371999934024053489790),(1091,2089303614319446410256819423412228),(1092,3088741),(1093,23892369444),(1094,140754468577483),(1095,1067474072664383642),(1096,130305752391836),(1097,131404995747998),(1098,199018987479082),(1099,1121518367436087446),(1100,23891451940),(1101,3383655),(1102,136901479940246),(1103,186923084324869),(1104,12618036868861838114895),(1105,572013783833788466),(1106,3137879),(1107,13209409044479287640143),(1108,4464391319804625338390),(1109,23623360599),(1110,671102870636609592),(1111,8120631301),(1112,196819964190799),(1113,1148538315932745878),(1114,32643063381121619164577800),(1115,25300942889),(1116,3088743),(1117,3383679),(1118,3137913),(1119,136904768684201),(1120,3416405),(1121,15533122396940455960660),(1122,7248502869),(1123,9371999949419229692007),(1124,100616656699542),(1125,572023680512278584),(1126,66526158405688),(1127,118761684983831),(1128,210015244476478),(1129,210021687222334),(1130,1153058408234655928),(1131,1121523864994226360),(1132,562984042241654809),(1133,3416445),(1134,990910679573176515),(1135,1058466323385409690),(1136,25502392379),(1137,136901949841558),(1138,186922815889413),(1139,544996034964029478),(1140,572016533485371440),(1141,139100973129882),(1142,227057674731582),(1143,76171477274742172721020996),(1144,572023679438274616),(1145,572023678968512568),(1146,23891779620),(1147,23624146976),(1148,210015244378174),(1149,66524614565913),(1150,3088705),(1151,3449209),(1152,2629943),(1153,2941281),(1154,572017633063821367),(1155,3416421),(1156,5),(1157,140754200232119),(1158,3449161),(1159,8120885333),(1160,8120942648),(1161,46733807845396),(1162,113262516822174),(1163,3137889),(1164,69826371108896),(1165,69827109437531),(1166,69827109437502),(1167,210015244443710),(1168,1148521271623344282),(1169,196821105041446),(1170,1612428318937694246),(1171,196821105041478),(1172,2916357),(1173,1144036913717919911),(1174,102265185853589),(1175,1720444883556876367),(1176,1261038683667202056),(1177,136904768684215),(1178,3113085),(1179,3440765),(1180,1024036),(1181,2892117),(1182,60480052314120),(1183,196819964190807),(1184,2941285),(1185,1540300898462031959),(1186,3088478),(1187,3383639),(1188,3449175),(1189,1724930340168548422),(1190,572013783364026430),(1191,210015244501047),(1192,210015244443703),(1193,1121523864993988761),(1194,25703718972),(1195,46734747664420),(1196,140754200363161),(1197,140754200232089),(1198,1720477324451766382),(1199,66526158405700),(1200,3481929),(1201,3448953),(1202,69827109306430),(1203,25569050632),(1204,8121049156),(1205,968391031161823382),(1206,24764194924),(1207,9372067505057135509588),(1208,139652608213087),(1209,57491281268285435705404506314727538692),(1210,7248453714),(1211,8389599292),(1212,119861129764959),(1213,69824827285529),(1214,8389492821),(1215,207263646760980),(1216,25502392427),(1217,27985420395),(1218,68727597785143),(1219,1540287703718486098),(1220,8121057365),(1221,23891640405),(1222,1024121),(1223,3456780219553411529659257856720847195212922884),(1224,186923084324932),(1225,23891632213),(1226,1261038683667218452),(1227,23623090201),(1228,188574767702071),(1229,1441182670775517215),(1230,60480388128838),(1231,60480388128855),(1232,1663175),(1233,8121073772),(1234,1153060607526346938),(1235,851282594758877330),(1236,12617964804669589348377),(1237,1441185969377484837),(1238,1585407272540422176),(1239,100616455241791),(1240,23891632196),(1241,38387453335714659312222246),(1242,210015244476471),(1243,202317522362409),(1245,25636626463),(1246,12348334101),(1247,1724210337328127398455371941068804),(1248,1612345296145539113),(1249,2883609),(1250,120960574455877),(1251,3440665),(1252,16040042604),(1253,3088409),(1254,2883613),(1255,1396163717200535577),(1256,14351958748145626693636),(1257,180325745975304),(1258,117110606168217),(1259,76775423585625835754946662),(1260,1612358492768493606),(1261,136901815623844),(1262,25703464985),(1263,1396148323836420118),(1264,1139540462862295213),(1265,24696946729),(1266,1612358492768493638),(1267,1917075),(1268,572017632728244265),(1269,27649736740),(1270,25703579684),(1271,8120868900),(1272,66524614721561),(1273,8121057316),(1274,195728774053973),(1275,11806488197316097802265),(1276,210015244476475),(1277,138554371711148),(1278,1121496923871953046),(1279,66527701696548),(1280,8120868946),(1281,186922815889428),(1282,64685353606605968733831218),(1283,140754200363177),(1284,140754602025055),(1285,1139532766214004938),(1286,210015244607582),(1287,22817710162),(1288,23623065687),(1289,186922815889476),(1290,23891632164),(1291,202317522370601),(1292,140754468823260),(1293,27985420396),(1294,71939794188730202393526444),(1295,12617996332616565317657),(1296,25300918357),(1297,544983389372465174),(1298,140754200363191),(1299,14315164335341316472836),(1300,23019110432),(1301,423386199232012313),(1302,1333096278779019272),(1303,25502916733),(1304,8120942617),(1305,2892119),(1306,128657827389637),(1307,1612349146650828835),(1308,3014701),(1309,544982289659396116),(1310,3449191),(1311,1616862092395864126),(1312,3137847),(1313,1612349146650828841),(1314,8120631321),(1315,3137630),(1316,8523669598),(1317,2891897),(1318,991326),(1319,25233924137),(1320,94569275646117),(1321,1053942376886517823),(1322,230905965559902),(1323,140754468823259),(1324,572013783833690174),(1325,140754200223897),(1326,1076489516310028442),(1327,9150544430646875717796),(1328,22013337685),(1329,128656686538949),(1330,117110606168211),(1331,999917328065355935),(1332,196819762864198),(1333,3121511),(1334,9187446923243293974664),(1335,1144052860529213656),(1336,3416189),(1337,3121505),(1338,136901479096343),(1339,1144052860529082552),(1340,1144052860529082551),(1341,9372081033454177394871),(1342,8389599288),(1343,3440734),(1344,1603418369159520364),(1345,24092983404),(1346,3137905),(1347,25703596140),(1348,1711484968738431101),(1349,9408956492909703970936),(1350,3121246),(1351,23892369516),(1352,1153060607660613797),(1353,1153061706769293471),(1354,25569378412),(1355,8389509228),(1356,8389484647),(1357,1148547112294277310),(1358,23892107332),(1359,23892369573),(1360,991257),(1361,25703464992),(1362,69825901346895),(1363,4058747618660606165062),(1364,495452590168531026),(1365,66526561099832),(1366,572013783833829458),(1367,210015244632123),(1368,180326819881028),(1369,3481969),(1370,28522168368),(1371,8523702366),(1372,3023169),(1373,101167352037439),(1374,8670969634169906749587),(1375,3022873),(1376,1121517267924459668),(1377,22817710100),(1378,24698019948),(1379,846777890720219168),(1380,8670974137770540777659),(1381,104465886814358),(1382,139100771778708),(1383,11073658962),(1384,22817759317),(1385,11437247068867953836070),(1386,1396148323836420134),(1387,1396172513293557801),(1388,70729023455998726221152315),(1389,3800308534800348946457),(1390,202318529020011),(1391,202318528995431),(1392,1144036913717919918),(1393,193519885606944),(1394,139103053717676),(1395,1076488965346123938),(1396,544992186069606422),(1397,1153060607727730907),(1398,1153060608599883932),(1399,15906717853),(1400,11585127268431583174682),(1401,563010433809088560),(1402,981901272838471763),(1403,68726859202608),(1404,524942798496776313002382778452),(1405,1148548761561784510),(1406,118761685827679),(1407,70729982623616523827839035),(1408,1058450378654703779),(1409,1720444883825385566),(1410,1720444883825385563),(1411,140202632265839),(1412,9298276034508115968060),(1413,14130629346660748550169),(1414,7896161310237211942935),(1415,70729171056983362311127202),(1416,855787295844130979),(1417,128657088421972),(1418,12617996332614753345561),(1419,1058450378654703791),(1420,28521840648),(1421,8120844338),(1422,111232612872291133767958575),(1423,140754602672223),(1424,1067481766225600674),(1425,1058450378654703789),(1426,819742003801809045),(1427,66526158405709),(1428,881501563540767069599198150660),(1429,1053937981793312933),(1430,1540282755714834454),(1431,981902380738797652),(1432,186922681647181),(1433,572007186294095922),(1434,4685896378171135549490),(1435,28317832031714857941190544562782150670487830790150),(1436,7896039730094670012562),(1437,1144016572148334655),(1438,15121510078609214046209153087049875460),(1439,1153058408100192409),(1440,11437553315291949621270),(1441,176480139853883),(1442,2809950),(1443,995415378645057725),(1444,1053925883809447993),(1445,24696963113),(1446,15121652085187000624538223610226065412),(1447,968378385838825625),(1448,1441218405373280297),(1449,1121518367435841689),(1450,999917329071923353),(1451,1657384043681734697),(1452,30830486434547406045691932),(1453,1153058409375523029),(1454,1121514519010205719),(1455,210474893512765293103008497668),(1456,24696963149),(1457,180324470693913),(1458,113261375971486),(1459,23623090205),(1460,6198790603742216781847),(1461,1540282755446382614),(1462,195720318197796),(1463,462798143642073377909074563627525817286660),(1464,11585406543835483824178),(1465,1333096278779002897),(1466,1144031967324389459),(1467,1540300897388240918),(1468,180325611782152),(1469,14832672962),(1470,23623360591),(1471,6378209738273277663058231157120769656682034388552838419628036),(1472,1540282755445907475),(1473,1121515618521759768),(1474,1117021358972141679),(1475,846835010684043062270151082008),(1476,28790472736),(1477,1117005968963780728),(1478,927837192025522216),(1479,1153058408100200601),(1480,1788109376670990360),(1481,855785096552505507),(1482,120960977551519),(1483,12765570287405265018909),(1484,202317522362445),(1485,13691838661),(1486,24696963117),(1487,9482765994899462119626),(1488,1540282755446382662),(1489,2810185),(1490,1540282755446251587),(1491,113812272791734),(1492,990910129816936596),(1493,10256777031044749778965),(1494,188022797295683),(1495,202317522116677),(1496,118487717330017739367120902),(1497,67103352950425747769720981),(1498,1589804757349236768),(1499,1582191376212774491127563522457604),(1500,22971214066318568870453252),(1501,1663173),(1502,93699647064366906251853880),(1503,1441185969377509401),(1504,1441185968840581145),(1505,8389492830),(1506,4685968447312394436646),(1507,210015244607550),(1508,188022327492615),(1509,210015244214319),(1510,24696963089),(1511,59379332825138),(1512,210022425419870),(1513,1144052852139614311),(1514,1558297154224300058),(1515,76774685706857888080519208),(1516,113261375897751),(1517,11437233557518980341782),(1518,100065961246871),(1519,8523849831),(1520,1121518367436087494),(1521,136901949841574),(1522,77076917067184301919101074),(1523,1148521271623344298),(1524,75263528319747960587092117),(1525,3023205),(1526,8744810636617775857818),(1527,66527701696560),(1528,9187446939738250166418),(1529,563006582230016041),(1530,104466155413658),(1531,20871528498),(1532,11073953900),(1533,2089303612203088261587729672962052),(1534,188573156950054),(1535,3800421137436423536662),(1536,463918595878207510),(1537,117110606332057),(1538,860289795624386715),(1539,120960977592474),(1540,25569148978),(1541,1724175665335251888982071854546948),(1542,68726725263385),(1543,12685025454),(1544,3121177),(1545,8389492761),(1546,1024025),(1547,423385099720196116),(1548,7969822187946138304648),(1549,981897982089142466),(1550,1153058408301404313),(1551,1153058408234295449),(1552,1747420847360221218),(1554,999917328602087582),(1555,9187433412444948824216),(1556,139100771614868),(1557,11437553313642615029798),(1558,186922681647171),(1559,1139531116543770772),(1560,208915598770235),(1561,23623090207),(1562,1441185969377509405),(1563,12617996332616565317663),(1564,13245014476742516326422),(1565,12175256455500821782597),(1566,93696436745360302324047897),(1567,12617982821817683206169),(1568,1148547110146531482),(1569,1144045709810909342),(1570,1612349146651156559),(1571,1058450378587496602),(1572,11073953899),(1573,186923084324884),(1574,188022595969046),(1575,101167351193623),(1576,1720444882751512638),(1577,1540300897656692758),(1578,23891304484),(1579,1720444883825385534),(1580,1148536114761744543),(1581,25502392349),(1582,66526561083460),(1583,120960776315037),(1584,1941701),(1585,202317388144743),(1586,6288076871689490675713935965306921),(1587,633902377031177381451582865554),(1588,963875333819523218),(1589,927837191354384408),(1590,981901827359596693),(1591,9150639005131887558712),(1592,1032561981787847661557481783300),(1593,927841590474686518),(1594,23891779661),(1595,71939794188730202729169068),(1596,14757656484240582467602),(1597,626463553862685261213461602450),(1598,1121517267924459716),(1599,544996035299573801),(1600,3137883),(1601,1148547112495464623),(1602,130305819607204),(1603,13691756731),(1604,112162736898212),(1605,954870333856481429),(1606,828762948025729174),(1607,199018987479114),(1608,139100973129898),(1609,837769594638147638),(1610,120960776315033),(1611,4464575988282216144927),(1612,16712016057),(1613,76774833298840820796080278),(1614,1671365),(1615,7382859861),(1616,990912328102273171),(1617,1720571878760570927),(1618,195720317820963),(1619,140754199969960),(1620,8121057321),(1621,855785096552456355),(1622,27985281092),(1623,1148538315932745751),(1624,11476992165),(1625,92919739654292),(1626,117109331099801),(1627,210015244574799),(1628,7822248250200875630744),(1629,118209782268057),(1630,1148520721666203814),(1631,23623360603),(1632,11437553315291949621286),(1633,113261375897702),(1634,481941791286419538),(1635,131405465313438),(1636,23892107389),(1637,70124745022643199228035208),(1638,1135020367473262716),(1639,465523393665051477905710066944645456330756),(1640,131407344681151),(1641,1153061708111470767),(1642,1153061708111732943),(1643,616551570440466621900990505114),(1644,855785096552505513),(1645,1441220604195168281),(1646,7822248250200741413016),(1647,138553297895597),(1648,8191340768108593004690),(1649,860289795624386711),(1650,8634040096883160899670),(1651,109414797284651491606233195),(1652,10773362440047520178213),(1653,120960977461407),(1654,229255557242954),(1655,8120918101),(1656,963877533245440151),(1657,968378385771577491),(1658,421970241644703555866608611577192878489604),(1659,927843789497942074),(1660,76473302905775407435628702),(1661,1720444884026638391),(1662,5704925234),(1663,572013783833624614),(1664,206724830511158),(1665,631424683859155715124981325980),(1666,77077212341207866380173498),(1667,77077839544019371282784442),(1668,76473229060259465408258235),(1669,9335052420823920246940),(1670,9335110969270021611709),(1671,1144052858045128788),(1672,1135028614817333413),(1673,130306423758996),(1674,8818471513222290849942),(1675,77380661222659848177696918),(1676,8389484629),(1677,130304745775252),(1678,1153060606519386260),(1679,972894628306198681),(1680,118211795779737),(1681,2089298664070889265111775794298884),(1682,145655974592827369775372087065332959723524),(1683,626468994619286449688080244892),(1684,139101912670395),(1685,77077064627628292944658578),(1686,65893504672012992762839186),(1687,103366442426531),(1688,175926021529625),(1689,128657222639702),(1690,100065759666233),(1691,1067465274155147428),(1692,1139539911093215405),(1693,140754199838873),(1694,8670969634721742938284),(1695,544985588395606036),(1696,9408807858725817925782),(1697,1148519072331587750),(1698,64079857598088279416283282),(1699,104465886994601),(1700,1148556460089393342),(1701,963883581633183830),(1702,16913170534),(1704,1144027566728003710),(1705,9408807860375689478291),(1706,9371999949419229200478),(1707,130307832791211),(1708,990909029164458135),(1709,1144052859522416743),(1710,70730388551099426396192927),(1711,66527835914281),(1712,1148540514955804839),(1713,981888635099136155),(1714,846777896626626708),(1715,9335020892327255548057),(1716,120960709206169),(1717,1053963273782206618),(1718,102815747006615),(1719,3456755715068729765043245875887660757487321092),(1720,9335110967619680190651),(1721,1603421121025130564),(1722,1603410124566347844),(1723,7822266256902535217298),(1724,102263105118266),(1725,116558635663509),(1726,1144050659156230239),(1727,1810629),(1728,139654889898110),(1729,8670969634721743167671),(1730,9371999931819929354288),(1731,117656267833439),(1732,1144052858179518559),(1733,8670843500392709537940),(1734,1720503712730832990),(1735,136901815509156),(1736,963886880972759098),(1737,136901815509155),(1738,136904768684185),(1739,1612347497383387177),(1740,873803341943267476),(1741,210021083242558),(1742,77380439987849347831857338),(1743,8191327264457945964706),(1744,16913350765),(1745,1148531167496462499),(1746,9187478466035421986971),(1747,9371950410921632088210),(1748,76170960675818520093622366),(1749,9150584980638191501525),(1750,103365435662484),(1751,1135035757481656431),(1752,968387732694122642),(1753,9187478468785610612918),(1754,67405695090315592111341726),(1755,100616321048724),(1756,1153061707239121071),(1757,1612427220768964732),(1758,7896044216645155479575),(1759,139654890193016),(1760,100616656683156),(1761,14832402589),(1762,14094456515276537757758),(1763,7822266264599116611730),(1764,57732997076640522871013512),(1765,1135024768069632083),(1766,1148538315999994054),(1767,9408897943914786971846),(1768,77380661281220939132428446),(1769,75263712913305982071062686),(1770,1860115303326801982),(1771,77077249234685017944711326),(1772,15704514671),(1773,128655343722617),(1774,8634040113372949438548),(1775,1053944575909773375),(1776,1135009369202589759),(1777,122060489138370),(1778,7822257256847622438975),(1779,8523669591),(1780,990912328102264981),(1781,837769594772381754),(1782,1148556460089524414),(1783,103366442459305),(1784,8670969634721742733471),(1785,1720503712999268446),(1786,9408902456310104449197),(1787,13577938637723626487916),(1788,1144052857643057310),(1789,14094150241908870135902),(1790,9150404808061968646292),(1791,106663500767381),(1792,129205636620437),(1793,139104060408012),(1794,9335115480016474562763),(1795,229253677801527),(1796,1116992771199557683),(1797,954863182198333499),(1798,9150422830157461954680),(1799,12618536833292132057170),(1800,1477298337736065078),(1801,103371053468117566887706679),(1802,103366375317668),(1803,1445703313101611033),(1804,136903963353241),(1805,102263105044543),(1806,202864459063321),(1807,106663500800151),(1808,9187316307309093937298),(1809,7600914343464887763102),(1810,9408825884671951257790),(1811,14094150225416195727384),(1812,9187433415193459392658),(1813,100062403747899),(1814,70730056491688950858760250),(1815,101166345396372),(1816,136901479956628),(1818,1135007172930822268),(1819,1144052856837652626),(1820,8117553799512148492474),(1821,1134990677303566430),(1822,8080633278769902461075),(1823,7822239234750920949799),(1824,75263454609335058303254674),(1825,13208832627163129561174),(1826,1144016572147818555),(1827,819738699293483032),(1828,2924897),(1829,67103463590368790980288686),(1830,8633923006041897058458),(1831,9408830389920308936850),(1832,8228243272802927886523),(1833,122060220752022),(1834,9298158932676165722259),(1835,196825936912487),(1836,8191345281054673428652),(1837,120410819035293),(1838,927846539149631651),(1839,1135024762163880007),(1840,999919528095088794),(1841,210022425419838),(1842,92369178271801),(1843,12175278980096028401733),(1844,195721459048525),(1845,103366442254373),(1846,9335110969269954240684),(1847,24025817095),(1848,8670956115124821655739),(1849,2883601),(1850,175926021652497),(1851,8670969634171584471212),(1852,76170997591842810142089363),(1853,14020399296612423319677),(1854,1477325817876119576),(1855,102816686645417),(1856,927842139895029918),(1857,22013460497),(1858,954852741670437013),(1859,855787295844196525),(1860,71335220530913798463791306),(1861,846779546028302490),(1862,1058466322579955899),(1863,10182985580287610781717),(1864,1135024762365206614),(1865,9408960995959575838906),(1866,12349350045),(1867,69288098578951299164379678737409638404),(1868,8154447286008555176105),(1869,8744752106866795282580),(1870,579423041738508410894912135320),(1871,139100771663935),(1872,9335110968168362090649),(1873,8080606256072827879579),(1874,9445872506202220093627),(1875,8670956106328527184019),(1876,9445872506752915431611),(1877,140754468692181),(1878,968380583385440407),(1879,8228175694065814405241),(1880,77076843347766401886961748),(1881,1711506411228708950),(1882,1153061708313092311),(1883,67103500542409780936261790),(1884,129205636817042),(1885,7382851669),(1886,1153061708312797359),(1887,1612406328570789972),(1888,124834799207883084621340695),(1889,1148539963321016431),(1890,67103500542409780936302778),(1892,631425590553520425547173478559),(1893,1067475172176011466),(1894,1148548761762652315),(1895,8670969634170846331039),(1896,130303739068564),(1897,139653681111143),(1898,16040935583),(1899,103366375350441),(1900,9482765986103167475881),(1901,7600878309168632029243),(1903,112162871017627),(1904,1148548761762848927),(1905,1148548761762848943),(1906,1139539363350675613),(1907,117655194132566),(1908,1053942376483864633),(1909,139100503253161),(1910,9445881515051614716110),(1911,76472749431399451878441118),(1912,128653061865505),(1913,13577641400147280494650),(1914,68726389440559),(1915,77380661348778232346501306),(1916,1153060607727722709),(1917,999919528296767674),(1918,878301993499820183),(1919,828757450534707336),(1920,136904969740456),(1922,64079783811091640324096059),(1923,6912925781),(1925,1144016568322940986),(1926,495455339551318057),(1927,9445881512302030045366),(1929,139652204838981),(1930,1144052858179518567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2464545,get4 s2464545 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2464545 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc634c81830865 0x1fd420b82770c1d 0x1c8408c8731103e 0x46634c8dd9155e) (w 0xa2c0da81071919 0x21c476c85950512 0x1aa2398c2db0b4e 0x254c16d81191bde)) (q (w 0x169c05182db0e62 0x367474980ff10e2 0xfac2a040a3826a 0x9dc5fb89ce8233) (w 0x20343eb8b750ffa 0x46424246a9904e 0x46609a80a30b5e 0x203c3e489cf0fdd))) (q (q (w 0x148412188549373 0x1f143fb85db0f7a 0x183c13b827d04fe 0x252420b83ad0756) (w 0x249c01a86531252 0xaec4fb4243947a 0x90a3dec7f10f96 0x1fd2121cab3179a)) (q (w 0x105c1218d871c26 0xc044dc87bd0487 0x195c4a485ef0232 0x2abc39087230e4e) (w 0x46674986a91bb2 0x201c2578b0b0c41 0x20046c887c70fda 0x90e4a482429617)))) (q (q (q (w 0x339449182d903e1 0x28f43918243103e 0x8e411a8aaf0e42 0x18432b8e031372) (w 0x2c2c55781190e42 0x28c07f86a91bb2 0xa3208cc1351d26 0x35ec1c084e70342)) (q (w 0x4641678487090a 0xe0427341198146 0x38c414681b303e3 0x12146bd8db3059e) (w 0x28e0518119090e 0x15c4137826b0a7d 0x28f425684b10dc6 0xea406e8d55127a))) (q (q (w 0x1e3c3df883f0a8e 0x20ca08cc8271072 0x14fe40982439d76 0x3a4c08c8dd9118e) (w 0x254a354c0a301fa 0x28c35488c785b6 0x3a4c34c40a381fe 0x8ce2a782328d53)) (q (w 0xc0c18289bf0c1d 0x1ef413b8a3716c2 0x1d043d387770fe2 0x2acc2f789b90466) (w 0x1c8c3938657147a 0x8ce2a78aaf0e42 0x35ec1e880070515 0x3c0476c8487090a))))) (q (q (q (q (w 0x4d40518a57059e 0x105c4a48e128f7b 0x207c6c387f50e42 0x39141198d9b1026) (w 0x8ce74986a90f7a 0x2f5c1c98a431c21 0x1c844868a3d1186 0x1ef6362854f155e)) (q (w 0x1cc47808d0d1d41 0x295c36282330f7a 0x28c74986a901fe 0xe6c39246c5826a) (w 0x366c1c982db0e42 0x386c6c38233082e 0x1b144028813103e 0x169c56342338d52))) (q (q (w 0x2a4729439b94ae 0x1e6424284870d62 0xe4c3eb818f0736 0x11a42728e931036) (w 0x295c1198efb0b16 0x360a1cdc1350146 0x1aa652b8f011db2 0x63c2708917155d)) (q (w 0x204c3e486c58a9e 0x12d40f08b7e8e63 0x13641d383bb0ae2 0x39bc5e683931132) (w 0x8642398929124e 0x1c8451e890d0ca6 0x1c9436187231566 0x2b1a0f0c54f155e)))) (q (q (q (w 0x1f3c3dec393031e 0x3bec2c5846903c2 0xe6c2348e450e62 0x1aa46d988710b4e) (w 0x28c1198a571df6 0x1f1a0f0c1351d26 0x169c0f087ff0f7a 0x11a42c586a91b66)) (q (w 0x28c1198a571df6 0x12bc58140a3826a 0x7860e584f8826b 0x12b41e442338ab6) (w 0xe6e3288601089e 0x13e21e4c55110a9 0x8c20e3c553038e 0x156e65581d1069a))) (q (q (w 0x1806043808906d1 0x1aa610f82250ae5 0x17dc42a81c70bad 0x8ec02b41c78bba) (w 0xde61bc8c1a80af 0x399a398c3e11875 0x124422043e187c2 0x24f61708e448f7b)) (q (w 0x1e624a9c1811bad 0xb842d045038a06 0x26e62618d048b43 0x1ab24dfc00f19f1) (w 0x18468e46ad80c2 0x2c2e03e8d5c958f 0x2d7a00ec01d1771 0x13cc59440218042)))))) (q (q (q (q (q (w 0x4ee63d813a89e7 0x357a184c4170611 0x144c0314b29858a 0x36406b8d6e8a27) (w 0x106423d4b5f853e 0x2dfe16b8d6696eb 0x2c2a5dcc4e31b15 0x21c00e4b0b8302)) (q (w 0x2f5e1628c7e803b 0x78a09dc0130275 0x151c40a41e38572 0x151c290899c97ef) (w 0x308e00786f09837 0x308a61dc5471d75 0x1ff2611c00d0022 0x202a50fc7d7143e))) (q (q (w 0x14ac1e24c7b9e16 0x351c7804c7f991e 0x3c1416b8af899f3 0x33e23aec80f0eba) (w 0x308c6ee875d069a 0x1d7605184c9098e 0x203c57cc3a91835 0x20642e78a57102a)) (q (w 0x230c390475d8eba 0x1d7440d84a30ee2 0x2d9444e475d8146 0x2fcc3ef48c397b2) (w 0x21d45468eb29837 0x63c30880b499f3 0x9f45b384db0bae 0x280c5e48ba504fe)))) (q (q (q (w 0x183c36188e51426 0x1c4c38b869b1292 0x33e25d2c41711c2 0x21ba67cc0a30946) (w 0x30ec4104d05910e 0x173c43a8a571a1b 0x33e605184a319f2 0x1d7468ec4a310e9)) (q (w 0x60c3ef4d4f8146 0x1cec390865715ae 0x128c6a788270fe2 0x60e3ae8cf90146) (w 0x24926a7c1bb19fd 0x252444187210ee2 0x105c25184510d4e 0x2f8c47181bb0196))) (q (q (w 0x33e4051873f15c2 0x2f8c1958d4e924b 0x2b840c18925104e 0x128c3ae8cf90e7e) (w 0x347405141838146 0x60e0c188010ffe 0x295c4198521179d 0x9dc5d288370b9e)) (q (w 0x1d7640f84170fea 0x1a6c50180ad0e11 0x173c41b88e10e26 0x2e4c5f182610b92) (w 0x1d74167834d1a8e 0x128c26384c91986 0x207c40988050146 0x249670387f48ebb))))) (q (q (q (q (w 0x25245bb80cb11c6 0x2b843b887210e3e 0x105c3ae873f1072 0x60c409881f100a) (w 0x205a0c1c0a30946 0x60c41a88231e0e 0x273c30f80088307 0x76230fc18f0576)) (q (w 0x94e0fc81f504a6 0x1fea3aec2771669 0x335c15a4b3597be 0x1adc4554b93855e) (w 0x2e961a48eb09157 0x27ec5e7c2f50a39 0x158442e848d19be 0x335e2638a9b07aa))) (q (q (w 0x392a67cc4e31d71 0x13247648d1d87ae 0x4c41a98d4f80fa 0x33e40998c409aab) (w 0x33e61a58d549883 0x357666b8c41199a 0x15ba6afcea50b51 0x2a0c06e4d6784d6)) (q (w 0xea435d4d6f8a8e 0x362e4e685dc9b07 0x12d425989cd10a5 0x1adc371857114aa) (w 0x62e0c584da8967 0x2ae62b78ab906d1 0x3646264834b0b95 0xb4c65e81bb09f1)))) (q (q (q (w 0x1d2e1d4874a9b3b 0x15c26ebc3ab09ed 0x2fd410b4e1190a6 0x25845c886069c27) (w 0x2f6437f8c729723 0x355466146ff96ca 0x141a719cc411536 0x12c42f286910e62)) (q (w 0x24041514507895a 0x365c3658a169203 0x1ff43f587691da6 0x20623b4c845107e) (w 0x20f26eec8131bba 0x13247644e459ade 0x19a429c85129c97 0x27ec447451390e2))) (q (q (w 0x38d442245438a86 0x27ee6878812911f 0x1e403b80390f81 0x144c7538d390076) (w 0x1c437c4513862e 0x27ec16c859308da 0x6e411b879c8df3 0x1cec50f47c19962)) (q (w 0x1a5c25188bb128e 0x2b41e88a03091a 0x287e20b828d1912 0xf4405587790919) (w 0x1de60998c870506 0xbe439f864106b1 0x1f0450f8779157a 0x4cc37c8f011a76))))))) (q (q (q (q (q (q (w 0x144c2e88e3713f6 0x15e40c184e309ca 0x287e2e78a568ef3 0x31040078da31aa9) (w 0x14b44be8c229a1f 0x357466b8d0f1a9e 0x60c3bc8c41143e 0x27a43fd47798af2)) (q (w 0x357641b88450fd2 0x3b61a280ed11c5 0x4cc55e8e8d0919 0x1746588e409c6b) (w 0x390672682fd00c2 0x27aa2decdd90b79 0x46464883231baa 0x147c39f80fd1656))) (q (q (w 0x39343348e591af6 0xa2c0d481b710e2 0x60c18b82d91b1e 0x4663bc84e70af2) (w 0x20fa4f5c8bb1cc5 0x1a7443d89eb142a 0x1f7243dca030d2e 0x16fe40d88150b7e)) (q (w 0x6a471880ad10f5 0x32c464883230b7e 0xc5c720812b1c52 0x4642bc818313ce) (w 0x253434c487b8ef2 0x16fc20b82db13ae 0x253625785bc8d33 0x20fc3fe8d970fd5)))) (q (q (q (w 0x22ec44d894d1072 0x1c240568a030d2e 0xc8c2df887b0d32 0x4ac7148cb11922) (w 0xc5c4f381191c82 0x4663bc85790306 0x1be234bc4af0e75 0xa1c17e46998ba2)) (q (w 0x1d43358cb10df3 0xb3c64687091a76 0x1a5c3b4883880eb 0x223c2cc870d1176) (w 0x36842e8869900ea 0x1de42bc81830232 0xc5c167872c80eb 0x46603a85790306))) (q (q (w 0x324419189ed1299 0x2bbc71481a9033e 0x1de400986690a3e 0x1d42bc8183062e) (w 0x21c40da8e288d2f 0x3c323b4c013092e 0x20e43fe87eb1da6 0x1da433486970a3e)) (q (w 0x60c18b8d930232 0x1d603a87790af2 0x236c55985991bed 0x12bc2da871f0e46) (w 0x285a08ccda11bb2 0x1fac76989810be6 0x46441c8845107e 0x1de403a8da10d32))))) (q (q (q (q (w 0x8bc3ce8e2880eb 0x16b457788711522 0x46618b85cf0b56 0x122a34bc27b0bbd) (w 0x1aba0f8c2f303e2 0x1c7234cc87d1cb2 0x1de403a81191b42 0x377238ec5790306)) (q (w 0x15e40c180750232 0xd1c65540758ef2 0x1d638e80748ed3 0x1c762a38f0d0fd1) (w 0x1fea2c6cef10b19 0x228238ec83d0e3a 0x35721e2c3c507c2 0x144a1f0c8451b5e))) (q (q (w 0x2da3bcc4e509c6 0x1de4748487b8576 0x209c40f85790306 0x7ec648477980ea) (w 0x1b5c4f588950646 0xa240d484ed0d82 0x7ee2908317059e 0x363c62b81a913d9)) (q (w 0x7ec3f88ce50662 0x15e40c183170a42 0x1de44108559104e 0x20920fdc075103e) (w 0x1de441081fb1a32 0x352a0fdc075101e 0x335c2accd0f1a9e 0x2092360cc41143e)))) (q (q (q (w 0x4646d08ee7152e 0x1d40fd86c11042 0x280a03ac5790306 0x2cac658411990e6) (w 0x13041b0846083f7 0x1b062348b5301d6 0x1b5e01c803b0561 0xd1446f89150561)) (q (w 0x1b5c388813301e2 0x1de616984e309ca 0x169c69483d11941 0x223e7548d5e90e7) (w 0x2d3c2608e5d1919 0x22865a980eb05aa 0x12124a6c25703ed 0x37e24f5c45d1342))) (q (q (w 0x1472501c343068a 0x321c18983d10a86 0x3462182110f3a 0x38d446f84c51406) (w 0x144c71b8e790266 0x150e03a84e509c6 0xdf4501cbdd0919 0x2c0a50fc45d08be)) (q (w 0x363248bc4df122e 0x20fa548cdd9150e 0x1fda581c8391876 0x30ec3fa4d198a42) (w 0x169c10382fc9abb 0x2a4223fc87108fe 0x342c33484a30a3e 0x1e0406081b710e2)))))) (q (q (q (q (q (w 0xc5c3968dad1b1e 0x1d416e86c11606 0x35743fb4a918a86 0x2a442808d949607) (w 0xcc45438dc49523 0x15dc29086c10fde 0x2a44409881b102a 0x27922bbc54300ea)) (q (w 0xd0c66c49e5947e 0x13042628db4947f 0xb4c51f8e9d1523 0x342e03a85770a86) (w 0x16542d382a705ed 0x117c28089eb0b1e 0x11741bf8781034e 0x1f440f387e49abb))) (q (q (w 0x147c2d28ce69abf 0x9940d381f099cf 0x339c2d7831904ea 0x357c2da871f0db2) (w 0x1654230847f0552 0x128c28083610b1e 0x1d454883430982 0x6a461341f19bb2)) (q (w 0x20e43f58ed3087e 0x1d46858d5d03e2 0x7c62bb85430aca 0x1234243807f07b5) (w 0x117c50f8bdd01ea 0x9d627b853e84cb 0x37646c68721147a 0x3d4230839f06de)))) (q (q (q (w 0x7c413284a3098a 0x7c62a180750aee 0x121420884950829 0x161c2408aea84cb) (w 0x7440d3823105fa 0xf2c1c08d2900f6 0x118c0798bd904ca 0xb4c51f8469008a)) (q (w 0x27f40e8807a84cb 0xaa622c836106fe 0x131422b8b6513f9 0xaa413283cb8982) (w 0x1ab2132c2d3147e 0x11a423180f502fa 0x10fe77884e08553 0x279222ccb030fdd))) (q (q (w 0x13dc481843f0662 0x11fe22c8dd90a7e 0x11fc064839f0551 0x279c6d9849710e2) (w 0x137a154c07508d2 0x894435447f9de2 0xe4c44c83a309d6 0xa4295892916ce)) (q (w 0x63c48b44818f5a 0x28dc23f84810f92 0x12066ec84f71cde 0x1f941c98e1d1695) (w 0x15de6ec8c3b0fa2 0xc5c7188d7b05f1 0x14fa2dfc5bf0646 0x9942df8dd90aee))))) (q (q (q (q (w 0x7c41b784690aca 0x9962a1807513ce 0x194c51e86c30901 0x3634390871f0e4a) (w 0x14fc23482a90946 0x99403a84591bb2 0x150c4f381f106de 0x356c6ec824283e3)) (q (w 0x121a121c9fb1b02 0x90a132c48d07b6 0x1b5a0f8c1f10a86 0x139446484e301e2) (w 0x7c40518a9103a6 0xac2154c2d300ea 0xb4c15484571d02 0x7c405184c50982))) (q (q (w 0x122a154cf0100ea 0x139c71083db8702 0x3ac76c8cdd0366 0x13dc1cf846101e2) (w 0x14fc5e88721147a 0x164c0e9836f1bb2 0x28c26284a31522 0xb4c0f882a900ea)) (q (w 0x150e5b282308903 0x23242b2c91511c5 0x130424084570aef 0x1d40f880a3098a) (w 0xb3c28085948903 0x159444e44818902 0x130424084570acb 0x1d40f880a3098a)))) (q (q (q (w 0x120415482428903 0xeec00e84de8487 0x243429785310d86 0x33ec52a8c9f0e4a) (w 0xaa62a787ed0726 0x118407284e30071 0xaa41958a59073e 0x138c07286f08903)) (q (w 0x379452c839f08c2 0x291c6fd44818902 0x8427744818902 0x724298875d0ca6) (w 0xe4c5e289050e42 0x138c07286b08b7f 0x243435d839f08c2 0x120440d84d90d6e))) (q (q (w 0x3612240c1db09ca 0x8433f435f86be 0x148444a84ed03fa 0x2d041af81fd8db2) (w 0x194c38f82a904ee 0x39bc39286c30cae 0x36343908a3d146e 0x21b43ff435f9bb2)) (q (w 0x1184065835f102a 0x14fc51e8275073e 0x363422c8dd90e42 0x1d4234848106de) (w 0x28c0ed82430946 0x391c2df427583e2 0x1f1c71387630f8a 0x2a8c3b8435f8a9e)))))))) (q (q (q (q (q (q (q (w 0xaa61af818f0552 0x1f3a1afc9dd0ee1 0xaa61548dfb13ba 0x1ffc0c78aa30e9d) (w 0xaa615487c90fde 0x3441d3830510a5 0x1aec1b283670a5e 0x24342f784eb053e)) (q (w 0x1adc35f86530cae 0xaec13b839309be 0x1efc3fe87d7031e 0x20e440d87590f1e) (w 0x128c154880d1676 0x9d405181db0486 0xaec3f7427583e2 0x24d441b42a98f92))) (q (q (w 0x1166198829e86df 0x1d4240c501118d 0x27a43f645bf84ea 0x38fc67f46b18fb6) (w 0x34c43e7486d9bca 0x72481ce1b0fc6 0x2e741dd84df03ba 0x2d842b883931132)) (q (w 0x21b4358832b19fe 0x1b0c2f789030a9e 0x1c9c329890d1566 0x1d5c39087230e4a) (w 0x16fc0f880a30946 0x1f5a436c2750486 0x20e43fe87eb15b6 0x16fc436880d1676)))) (q (q (q (w 0x7c60f8824304ea 0x117422f89a11405 0xb4c51f83ca8487 0x9d61698a3f1522) (w 0xd1448a81331b61 0x394c15781d1091a 0x9d416989fd08c6 0xf2e6d2848c84eb)) (q (w 0x38c46588d7b0df1 0x16fe45082cf1972 0x1be61c0837f0795 0xa0c436ce8b05f9) (w 0x131422d800d0156 0x139401e81331c6a 0x1fa456b87fa88b7 0x29043ab48a19016))) (q (q (w 0x241642288a11207 0x245e01e803908c5 0x90c22f83af1d59 0xf2a494c4c31b9a) (w 0xd1c66888930812 0x1c3c44785cb1b22 0x36724f2c4c30b9e 0x7e40d484ed1282)) (q (w 0x367c66f858704e2 0x2f646d0853f1c9e 0x1de46558a3f01e6 0x39542e582d304ea) (w 0x1cd42a289e5068e 0x130c05186c1008a 0x28c2df807503e2 0x9d603a81f10986))))) (q (q (q (q (w 0x21fc1a58d551da9 0xe7c4ce45bf80fe 0xbec25083e90796 0x36842a2825d0a7e) (w 0x30941a48c4115f6 0x27942df82751b66 0x1d40f884c30146 0x3ad420688b28797)) (q (w 0x14fe234858701ea 0x1cb424682f11c49 0x24a44d083af05b6 0x16fc29f8dcd0486) (w 0xf2c66b827513ce 0x7c426180a313ca 0x35ec14743af80ea 0x12340d08afb05e2))) (q (q (w 0x22cc7298917081a 0xebc46380f50df2 0x16fc1e58cd713ce 0x130c05189e504ea) (w 0x347203ac07503e2 0x1da051c07d00fe 0x28c0988e5506a6 0x1ff459a87f483e3)) (q (w 0xebe5ef87ce84eb 0x163a1e5ce91103d 0x31ec402453f8a02 0x81c72c80788d83) (w 0x1b82103c87d041e 0xebc3ea46f98f6a 0x24a61698a3e8ef3 0x15de4948bd90aed)))) (q (q (q (w 0x33345c6852d1e19 0xd2437f8cc31283 0x81c648499d8696 0x279610582fc840f) (w 0x1fea4f4ce1305fd 0x25542da4a1f8662 0x28fe03e89e892ab 0x642045c4170115)) (q (w 0x2fac4f14a419d2a 0xf4a52ac5211326 0xf4e2468485029e 0x1c2252cc3d719c1) (w 0x3c2734a919a8a 0x35461c89c095d7 0x27061d481c3057e 0x2b6442886e315bd))) (q (q (w 0x9bc0c78ab890a3 0x148c42887cf0fc6 0x36a4183872b15b2 0x1d7c6af48519c5a) (w 0x321c24183f70706 0xbdc17f853d0602 0x128c4288da91ca2 0x124c1ed475f8122)) (q (w 0x6840db80791c42 0x11403e82d903de 0x281c7448c8687b7 0x394417b82ff0906) (w 0x319c3af809107b6 0x3aac29e85cb0986 0x331c12b825d13ce 0x24603e854504c6)))))) (q (q (q (q (q (w 0x24412bc46b12b5 0x1f3c0f387e28123 0x214456c85470907 0x128c6d48e2d07b6) (w 0xd3412a89e7134a 0x3ad448a82570692 0x1f404885c70b92 0xf6e630802a8123)) (q (w 0x1aae4e085750d55 0x2f6448a889d06a1 0x330c0588c6a8ebf 0x1abc3af82570dfe) (w 0x44006800f1a96 0x172475a84a30992 0x24604885690b8e 0x2892058c6cb1695))) (q (q (w 0x2442638f0f01fe 0x390c2f888208d97 0x368438e85f1933e 0x1c7449c88368e3b) (w 0x14f4139823d0352 0xb6473f423d9df2 0x14f62358c1c84e7 0xbc417a82730479)) (q (w 0x123424986cb068e 0x15142048dd3090a 0x131c2e585c71126 0x246048807f0102) (w 0x1fb43ed86ab0f8d 0x1aac635423d9002 0x3b42365cb8d0222 0x11f421d851d0472)))) (q (q (q (w 0x23c03c471d8926 0x318428e475f89c6 0x1c743af88519776 0x13242e2835104b6) (w 0x10ec5dc425b89ca 0xd446718ec502f2 0x171c28185631bc6 0x244280858f04b6)) (q (w 0x33dc5f98c728b8b 0x158c6668cc3171a 0x172c2e48a9b0992 0x1d7e261860a8e3b) (w 0x269404885c50e39 0x70c48083668b8b 0x1cac0c780d504de 0x31ac6a58cc3171a))) (q (q (w 0xc8c26184c70dfe 0x15142b0899c86cf 0x1c741b385c68e3b 0x1bfa1b3cc411b22) (w 0x2a6c71985451282 0x364469d83670b92 0x2442e28c41111e 0x267a1b3c0911e02)) (q (w 0x33346618d4b0a5a 0x96c2e485450ac6 0x164c07f84c70992 0xd9c04882d9140e) (w 0x1e2212dc75f134a 0x17160c783a91452 0x1bfc6618c6b1a96 0x1c7625184c3098e))))) (q (q (q (q (w 0x14f438e82731ced 0x2446208d9106ce 0x131c26488c28e3b 0x334c169859101fe) (w 0x2441b3871d04b6 0x1fd470b87008123 0x1f3c3f1881f100a 0xd9e70b8cda84b7)) (q (w 0x278c3ba89cf0fb1 0x1c5432b8ab3177a 0x14b411e8c310e26 0x30c211ec72b04b6) (w 0x17143e3425b951a 0x96c40088050fda 0x2e2432d425b8a5a 0x1f54412818f139e))) (q (q (w 0x173c12d880b0ff6 0x96e04884c30946 0x17163c28d6f0fed 0xb6c425802b0b29) (w 0x31416d8e9b08d6 0x96c380c46b192a 0xd4448a8cca84b7 0x3bfc0ec471d974e)) (q (w 0x1f40bc82311cc2 0x1c7607f82d90e3a 0x150e2a18cc71299 0x10243afc9e719c1) (w 0x173407f85431536 0x8c427281d88a87 0xb642a1807d1daa 0x150e38e85cd01fe)))) (q (q (q (w 0x8f6022825b047a 0x1fa238ecedb19ed 0x40c0f1803f0a86 0x196c32b86250ce6) (w 0x63c15d89cf01aa 0x1fec3ea8825064a 0x173c11e880b106e 0x96c305825b0122)) (q (w 0x1aac3f241e38e02 0x8f63e887f71042 0x368411e85470be1 0x10406a88b4847b) (w 0x207c3fa818f04de 0x368411e87cf0fc6 0x8f6048872b0b9e 0x96e37f86cb1a95))) (q (q (w 0x150e2638e3500f5 0x392c2a1825b1985 0x8f462084e509c6 0x1140f180910b9e) (w 0x96e2e287f0847b 0x150e23f8a330f11 0x39842e682f11b25 0x15142a184a30d32)) (q (w 0x124c1d48d6f133e 0x1be456f454384e6 0x150c3e845c59042 0x173c6d085c51ade) (w 0x96c11e81e305b2 0x1ad4270425b8122 0x150c16c87b48a87 0x96c3e78833031e))))))) (q (q (q (q (q (q (w 0xf6c220425b847a 0xb6424982310b0e 0x353c37f45c584e6 0x13940ec85c48be3) (w 0x11411e825b1882 0x353a11ec1e30122 0x5440aa425b80fe 0x1c0411e41518322)) (q (w 0x12342718ea282ab 0x90a11ec4c707aa 0x55426184650e02 0x20946d08e4482ab) (w 0x2442e78155106e 0x96c11e8ccc8b8b 0x171412dcc4109ca 0x2442e781e302aa))) (q (q (w 0x1b8c6d0856c8b8b 0x20f42a38a69147a 0x130c5f0839f106e 0x78c0aa825b0b8a) (w 0xab20aac0910b9e 0x78e167889d17ca 0x19e4646872f0b99 0x4212dc1d704c2)) (q (w 0x12122e2c4c70992 0x396c2e28d031d32 0xe0412d81d306f6 0x279c0f181a50076) (w 0x388a01dc155059e 0x131c26485c319b2 0xee380803a83c7 0x31042728a9b0be1)))) (q (q (q (w 0x3fa12dc293068e 0x1e622f8c50103c6 0x1b5a21ccde30872 0x10e42728e3d09c6) (w 0x173c12d85f10b2a 0xec780809102aa 0x78c780425b82aa 0xec0aa809104b6)) (q (w 0x389201dc155059e 0x554305834706fe 0xec2618be108ca 0xc4c11582fc8077) (w 0x260c2a14091873a 0x6341b24155831e 0x31ac30f8cf683c7 0x1f1a12dcc731a96))) (q (q (w 0x32a43f244399c8e 0x20ec29488408be3 0x182e29089a28a53 0x36845268bc31081) (w 0x323c41e465b8922 0x171c01d85d48d33 0x20ec6b788348d57 0x36842ec86cb9046)) (q (w 0x3443286ae8df3 0x368c5458cc31a96 0x131c26189530692 0x130c34247858992) (w 0x171457547898076 0x32422e2c4c9098e 0x1e241bd84e7041e 0x1ed601d87850b8a))))) (q (q (q (q (w 0x1ed46d085d91611 0x139c10782f70602 0x17143c4838306f6 0x128c32d803b0f0a) (w 0x3b943b0420f8076 0x1be42e2c9e7134e 0xec3c483831ad6 0x196c10784c90986)) (q (w 0x1b2a107c4a30076 0x176641d88410a46 0x1f475b8349040d 0x204107848514c6) (w 0x175477685c6840f 0x204107803b040e 0xbcc44885ae840f 0xec1078daa8cb7))) (q (q (w 0x1be65dd8eee8d97 0x2f74204861d0e6a 0x118c233817717b2 0x121c01d86cb13d6) (w 0x81c10784851342 0x1b2e49f8824840f 0x236c44185991b75 0x36842bd86fd0e06)) (q (w 0x280a3b0c2070922 0x3744204846308ce 0x172c1a38cd11126 0xec2ea861d0b7e) (w 0x16fe1038491041e 0x175477b47858ec2 0x81c248803b0f13 0x81e3b0820f0f0a)))) (q (q (q (w 0x1a241da83830d09 0x208c1d480dd0da6 0x1d8641a883b0922 0x4ac32d83471921) (w 0x1be42488485090e 0x118c2338bdd02ee 0x12144d0876113d6 0x83c01d8491090e)) (q (w 0xec2ec865b840e 0x1e242df8207840e 0x81c01d865b041e 0x83e1978858840f) (w 0x108c2a884fb10f2 0x26a41d0893f0aea 0x3b321d0c3a901aa 0x128c52645bf9daa))) (q (q (w 0x11bc05d8eb88bb3 0x196e61787bd09c6 0x63c27d88870bcd 0x154426f842302be) (w 0x1ae44c38bad08aa 0x258444d894710c6 0x1af22f3c3a90d02 0x6dc272805714ca)) (q (w 0x1a14249847d0412 0x17544208cd31c1a 0xed41c184e30cb6 0x31042b183a90bce) (w 0x2a2c41a8823047e 0x17643a887870f6e 0xec26184a3040e 0x3bbc3cc8de288fb)))))) (q (q (q (q (q (w 0x196e30e85e78922 0x81c620856300fa 0x278237cc03b08fa 0x1aac3b0c4910a76) (w 0x1aae103847d1cee 0x1aac2b08cf91985 0x81c23e8e770ec2 0xecc20a8dce8d57)) (q (w 0x217c1ea83d3091e 0x1b2a1e9c47d040e 0x24fc40046cb9106 0xec40bb88b28f0b) (w 0x8f23c4c799090e 0x3324147423d89ca 0x352c1d08c6b018a 0x220c43389471d06))) (q (q (w 0x1c0c37d890712c2 0x6c666857b0dfa 0x3a9c00887611a1e 0xd2c11e86ff057a) (w 0x39dc18980611ce2 0x8f4612820708fa 0xc4c738834b0d56 0x11f41038e7700c2)) (q (w 0x378c34246ab8df2 0x1ed624887990df3 0x1b2c425c5450c39 0x1ed441b857b0e06) (w 0x263401d820708fa 0x4be097848c8d97 0x179e2488df10bcd 0x1f523dac5d519a9)))) (q (q (q (w 0x3bec23388659386 0x81c23e84e50bce 0xec3da8c249123 0x81c23e84e50bce) (w 0x1c0c55986d08f6b 0x224430e85450af6 0x179c2bd87050d86 0xec35586cb09ca)) (q (w 0x2e2a2f3c47d040e 0x8f43b086ab99f2 0x81c01d8e771882 0x196a11ec5e708fa) (w 0x11f41038b8b0ac6 0x196e01d85e7047a 0x196c04087b507a5 0x1e2437c423d847a))) (q (q (w 0x1fc23e82070f32 0x2a5a103c03b047a 0x1244420852d1096 0xec2f3847d040e) (w 0x15bc10f8ce88077 0xa3a103c54710de 0x1c68d423d97f2 0xaec00443d39c06)) (q (w 0xd247434009831e 0x10141be826488fb 0x1fc1ea8ce08bcf 0x1b2e53584fa8cb7) (w 0xad2363c6c71069 0x17320eac34d03aa 0x85c5f346f98696 0x179e2f3848c8ec3))))) (q (q (q (q (w 0x7e40dd82b711cd 0x374409478983e6 0x136472489928f6b 0x1fe2425c83b102e) (w 0x32c0dd8887056a 0x1a8c3668b6b10de 0xeac1d687b70ea2 0x22462a38417154e)) (q (w 0xec2ec84a31095 0x220c3da88148bb3 0x34123dac57b0e06 0x212e40287ed114e) (w 0x1fd434883c50ec9 0x9fc13b827d000a 0x2f2436c884b0cfe 0x14c40d689f2878b))) (q (q (w 0x36406b81c717f6 0x83c5af41ad8756 0x83e2118575057a 0x6ec4378a310f9d) (w 0xd3415782b5059a 0x114406587031106 0x105c2bd86fb128e 0xec03a85d89097)) (q (w 0x224e01d80748bb3 0x25f2045c3930115 0x224245ac8410a52 0x205c411898111b6) (w 0x33d2448c83b1082 0x218c22785510842 0x72406b80d917f6 0x219c4a38791053e)))) (q (q (q (w 0xaf413b85850df6 0x1e8c39e87ef1c16 0x29340c144218ee6 0x128c26185d91882) (w 0x10843ff45d98076 0x6b45b54901901e 0x105c3818883114e 0x15ec37d89471742)) (q (w 0x23264648b8c835b 0x330c01d88751845 0x17642618d4b0946 0x3382261c4c9098e) (w 0x14c44f9437d86fa 0x230459885dd0d52 0x15fc3818ab30dfa 0x17741818362898f))) (q (q (w 0xb92264ce7510a6 0x86e18183630436 0x51473a84c710a9 0x251c2f788e51792) (w 0x1bf437d87071182 0x12c420b82bd0afe 0x51426442e5895a 0x132662487f6898f)) (q (w 0x23042f78b31098d 0x176620b86fd0e0e 0x333a354c7b5102d 0x83e1d583ad041e) (w 0x245601d8c410d51 0x240477185630f69 0x130c4098449047e 0x250648a803b102e))))))))) (q (q (q (q (q (q (q (q (w 0x273c67a804313a5 0x219c77187ef15ae 0x1c0c37d856312c2 0x204c39e857b0d52) (w 0x1dcc25886070bea 0x250425687a3047e 0x10e48a87ff0986 0x33d2354c03b102e)) (q (w 0x1bec44188671bae 0x245615e85850e06 0xd244a0c4c30b99 0x253412e8c90929b) (w 0x2e64708494d8692 0x212c2a2850692a7 0x19fc13b87f51dc6 0x20cc40289b10a42))) (q (q (w 0x1b64483823f0f5e 0x1bec4a38bc90dfa 0xf12283c4170af6 0x83c68c84eb0a56) (w 0x241c20b84511096 0x239437d894710ce 0xeac43786fd1182 0x151c5e6888314d2)) (q (w 0x83e2bd87031566 0x32945eb82070399 0x18dc31e80590a42 0x2f3410784b100de) (w 0x241c11f854710de 0x229c5e486fd1566 0x251c23984c30a0e 0x15ec38188830df6)))) (q (q (q (w 0xec224894d0306 0x3452107c6a9082e 0x32c3fb8ee3069a 0x2042288b67035a) (w 0x1c14361823f00fa 0x2f2437e88c111ca 0x1ecc20b86fb128e 0x1fdc19285d8835b)) (q (w 0x1bf446088e51dd2 0xab459c82b4878b 0x279c663834d08a3 0x12c442a83c51dc6) (w 0x1ecc4038b31035a 0x11cc28388a7041e 0x8fc03e80810986 0x1c0c44186fd1182))) (q (q (w 0x15ec37d89471792 0x1aa420b894d0306 0x21520d6c03b0892 0x113c1d288e5098e) (w 0x9dc14f80d905ca 0x1fd459882bd064a 0x1bf446087af100a 0x2f2438385ef10ce)) (q (w 0x105c2bd86fb128e 0x2fec1c6839a81b3 0xa4107c27918e2 0x1fb459882bd140a) (w 0x230447284170892 0xb9619282e48737 0x15ec38189611b05 0x158c77180d9074b))))) (q (q (q (q (w 0x25342618183035a 0x8fc01d84490d52 0xf162588c36835b 0x131e26183491a91) (w 0x10e487803b0085 0x1b6c34887310ec9 0x12b425887150bca 0x224447789810a46)) (q (w 0x20ec3db87870892 0x60c62083491082 0x11240d68043106a 0x10e11f803b08e6) (w 0x182a0d6c94d098d 0x131e02188211dce 0x29a414f839f195d 0x1c0c37d888310ce))) (q (q (w 0x1fbc13b82bd0b0a 0xec40987ff1c16 0x541be45079442 0x6b428384c686fb) (w 0xdf41d845078af6 0x219c14f80cb1166 0x9dc2bd83250df6 0x141c4038ee90fee)) (q (w 0x131c261807d0102 0x33b437e437d835a 0x33cc67083bd0a8a 0xdf41a68ee3198e) (w 0x1f426181ad098e 0x3ac23845078102 0xe7c295c8b308ba 0x3b8c2a2803b09ee)))) (q (q (q (w 0x1c0c28388831066 0x130c263837d0af6 0x1f452c807886fb 0x141e2878b9e898f) (w 0x13d401f81a90f11 0x1aec1c983bb13de 0x1f7c4b08c8304aa 0x1bec433829d10d2)) (q (w 0x1c0c15e832504ee 0x3b8c3f8881f0af6 0xec07f880f1002 0x6b41be80430ac6) (w 0xec4459450f8986 0x117407284708bb3 0x139426383b11166 0x143c57d85030076))) (q (q (w 0x2040d6837d0ac6 0x30ec41a41ad8986 0xdf641d803b102e 0x139401c44c7835a) (w 0xec423888b301ca 0x2bec28180811df6 0x2534263803b0ac6 0x6b426180431046)) (q (w 0x3524131861c8073 0xec03a80390986 0x205c30588148073 0x3962a5860a8087) (w 0xd40188a230eed 0x201c19287f6835b 0x143e2568ba0898f 0x180c2eb80d70015)))))) (q (q (q (q (q (w 0x182e4f187dc8017 0x30a2073c0e71595 0x105c02c81a9115a 0xaf426488468c6f) (w 0xec3da83170c6e 0x9b4293856e8993 0x1324128880e8c6f 0x12b421042518076)) (q (w 0x1fbc2a3891500da 0x1e8c3b988130ffe 0x2494402406d8e7a 0x10862bd86fd082e) (w 0x18cc290820700b1 0x21bc1e281cb10aa 0x1bec4a38883114e 0x2acc2a38bcd082e))) (q (q (w 0x31fa103c57b0e06 0x9fc13e85df0d1e 0x229c10387ed0cfe 0x239421085471bae) (w 0x230436c8883128e 0x1bf438186fb120e 0x1b420b857b035a 0x220c51b81fc80db)) (q (w 0x21a437e8703120e 0x207c13b83250af6 0x203c40087f11dce 0x11cc128806d0eee) (w 0x2cc4107406d8076 0x1e0c3a6867f0052 0x230420b88330f66 0x7f642a86070d1a)))) (q (q (q (w 0x1ecc3c184730aa6 0xf1437e87051066 0x105c2bf86fb128e 0x7f2103c03b102a) (w 0x1c1437e87b30f06 0x105c37d8947078a 0x20cc239820703c2 0x20542bf87031106)) (q (w 0xeb428741fd8076 0x1bec4a381fd040f 0x1fdc77488330afe 0xec03688151042) (w 0x15a437c8b8a80db 0x6a40398c2883fb 0xec40b852109da 0x60c41189071182))) (q (q (w 0x14942ee420f8076 0x18dc11988550ada 0x2cac74f42518a8e 0x24c13d8d7716be) (w 0x375c1288bfb027a 0x151c5348233146e 0xf146cb87e7062e 0x195435186cd0dc2)) (q (w 0x1edc3c38751041e 0x105c41a87f91076 0x7f41fc8823102e 0xe4036803b0306) (w 0x21c4727413d8986 0x2e414481b70366 0x1f4c3f383171b5a 0x4f415b82bb0572))))) (q (q (q (q (w 0x1fe401c84c303fa 0x1b601d806d0306 0x371c0d1822b042d 0x23ac095813308a2) (w 0xd1c76a83171922 0x130c01d813d8e6a 0x27d20fec06d0072 0x204c2bd86fd120e)) (q (w 0x2d440e6420f8076 0x1a4428581ff05c6 0x9f42ed80050c72 0xec3da41ff84fe) (w 0x9f45db81fe8467 0x8ca0ffc6ed04fe 0x352a107c20f074a 0x7fa119c5691dc2))) (q (q (w 0xe3450b8ca50042 0x1d046ba852100b2 0x208431b87770f4e 0x17bc437823307f2) (w 0x241c36c8ab31106 0x1bf438186fb0e0e 0x3b9c40f88010af6 0x7f4107880f1042)) (q (w 0xec01c84c308e6 0x4f2010c06d0526 0xe403681830986 0x2062010c0210076) (w 0x236c01d88151302 0xec3f785830dfa 0x35c05a406d921e 0x1854638829f10f2)))) (q (q (q (w 0x14dc1c685e30bf6 0x236c46084171662 0x1b6010806c827b 0x20943f889851041) (w 0x3522036c02100da 0x1b401084c3068e 0xec6ed881880db 0x7f6487802100da)) (q (w 0x840fe8ddb1049 0x22c41d406d80da 0x1b441188171082 0x2f6a010c0210076) (w 0x17dc2ef800b01ae 0x168c5e7400b8bf6 0x308c1ea885d091a 0xec37c85cd0b8e))) (q (q (w 0x2af2036c4c30072 0x223c045c07710e6 0x28c0fec13106a6 0x15845d28c2303ff) (w 0xe4261803b00da 0x168c106851c80db 0x83e1ea885d1cda 0x21c2119c6f91986)) (q (w 0x26fc18885af0432 0x8a40a2885306c6 0x2cc410382bd078a 0x31cc6d1800d0022) (w 0x105c2cb82e10072 0x342419188e5128e 0x171c119820f0986 0x17bc37d81ad0b9a))))))) (q (q (q (q (q (q (w 0x15ec37e88c10e0e 0x1be4010806d0072 0xd4c04542338986 0x330c045c0a30262) (w 0x8a474b84f884a3 0x440078207078a 0x239420b8c73001a 0x22c171cdd71182)) (q (w 0x130c01c85cb04a2 0xd2c1718cc28117 0x1bec44189470116 0xe42bd86fd0e06) (w 0x8cc2b0854500da 0x4c4244406d8042 0x35c437f887107a2 0xa4c1a38a9b1a72))) (q (q (w 0x2a6c0ff8d4a8117 0x158410785c683ff 0x352c1a581fe841f 0x130c045820f00da) (w 0x3332036c0210072 0x7c401c8a9b131a 0x22e03684c30042 0x8a4016801b0279)) (q (w 0x28ec006800f0022 0x51437d8867082e 0xaf419187070bde 0x160c37e88c11426) (w 0xd2c666803b174a 0xd2c036803918e6 0x158430e408b8116 0x84261808b027b)))) (q (q (q (w 0x7c437f408b80da 0x7c614983471536 0x123409984e30031 0x22c2ac83d509ca) (w 0xe4261806d03e2 0xd2c0fe40198042 0x1b61078b8b0146 0x123409984e30d79)) (q (w 0x1b435583d509ca 0x8401c84c30032 0x22e1c383748033 0x2c31681230435) (w 0x9dc14f80d70bc2 0x2c1c68a128017 0x51433184171662 0x1fd471582bd1182))) (q (q (w 0x230447287af100a 0x181c346839a8017 0x28e192832d10aa 0x72c27a82e51741) (w 0x1c140518791122a 0x1bf446088e510ce 0x15ec37d8947040e 0x22c4434123857a)) (q (w 0x24045fd84ad0896 0xa7c0e581c901ae 0x1bf437d886715a6 0xaf413b88130b0a) (w 0x1cf43d187ff0fde 0xef40ae83230076 0x641a88c05091a 0x22e26189410072))))) (q (q (q (q (w 0x1bf446080731771 0xd446028ce30af6 0x22c00c80210072 0xeb448a40739282) (w 0x1ffc3f7881309ee 0x151439e87a30ee6 0xec2bd87031106 0x216413d898e8117)) (q (w 0x81c6eb84f90146 0x1c1437e879f100a 0xf1443387031106 0x105c2bd86fb128e) (w 0x3640e2800a8147 0xc945698e750246 0x1c1c2f78867057a 0x105c37d8947078a))) (q (q (w 0x230447280a304ee 0x1fd2005c57b0dfa 0x1414239800b127e 0x15ec38188830a8a) (w 0xec00c808b035a 0x308a005c02100e6 0x15ec38189611b06 0xec2e6834f1986)) (q (w 0x3afa039c4c30072 0x1c0c44180730a8a 0x22e01d800b0af6 0x330c27185151d9d) (w 0x1cc6c184c30072 0x15ec045870312c2 0x257a005c0210016 0x1aec1c983a71a46)))) (q (q (q (w 0x1e9c3a082bd15a6 0x200413b815d101e 0x1bec433881f12c2 0x1fc401d857b0e06) (w 0x2c00c80391a96 0x2ca416587de80e7 0x151427c81bb055a 0x220c6a5834f0b9a)) (q (w 0x1cc40f857b0e06 0x2e00584c30072 0x169c4968733051d 0x141c42f848d0a3a) (w 0x15841ea85c700fe 0x8400c800b00e7 0x782045c4c30072 0x4f400540a38aa6))) (q (q (w 0x60c01084c30116 0x245a005c03b0032 0x661a58da30022 0x138c00c8b01122d) (w 0x39b410683190f3a 0x2c2b48afa8033 0x179c45940218072 0x268a045c17d02f2)) (q (w 0x22c01040d79b42 0x130c0058039184a 0x1a1c27b88128043 0x15141cf87031106) (w 0x15ec01d800b15f6 0x145409789168117 0x26e41eb80d989ca 0xe400c8c250116)))))) (q (q (q (q (q (w 0x84261800b15f6 0x6428185d88117 0x3094045817d0042 0x6600584c30072) (w 0x5640bc817d1771 0x121c24683d10942 0x646a4803b02f2 0x130c01c8c250042)) (q (w 0x151c02140198016 0x2b32021c8151026 0x22cc22e8109020e 0x1c0c4b0804314c2) (w 0x130c005803b0af6 0xec23882428087 0x10e00584c30086 0x10c683835115f5))) (q (q (w 0x2c261807f0072 0x32435640438032 0x354c438849701d6 0x102420684851166) (w 0xec01c83470e6a 0x130c02180190016 0x1d7c202852a8117 0x1fc021808b020f)) (q (w 0xec00c800b0986 0x10c10780728087 0x10e00c84c30072 0x2bea045cb4b0fc5) (w 0x1872084cd07174e 0x4be26181238086 0x10c097854501ad 0x10c00c803b19ae)))) (q (q (q (w 0x6468381228087 0x6602184c30016 0xdf2021c13104c9 0x2c4521406d80da) (w 0xe4261806c8163 0x205c45a806d8032 0x1aaa06bc0190076 0xe401d80d719ae)) (q (w 0x422036c06d0032 0x130c010807f020e 0x86036803b0016 0x35e57d85030761) (w 0x13dc36986890d75 0xec40b80d70a8a 0x2bea06bc39f106a 0x26e40be83d701b2))) (q (q (w 0x130c5c580d71166 0x1b400c800b0072 0x130c01080730042 0x1b1a039c06d0072) (w 0x2104261861d0a8a 0x35e1cf801900e6 0x337c2508ecb18ed 0x237c42f865b0252)) (q (w 0xec54d856107aa 0x22cc0be8d488077 0x1b401d8b8b01ae 0x1cc01080390032) (w 0x38a2005c00b0986 0x2bfc40c40199b86 0x2e449800a8043 0x44006800f0d5d))))) (q (q (q (q (w 0xee1a385ca8073 0x1b65ec8b651191 0xa7a039c2bb0fa5 0x323a06bc16102be) (w 0x107c61f40d98a92 0x31c11c8062820f 0x1382084c28b1912 0x1ad41dd801d803a)) (q (w 0x48e34e88c112c2 0x21d2094c4191061 0x452097c82712e2 0x31c16d846b1a3e) (w 0x2640a4886a827b 0x9a41938bc08307 0x6cc0e881f4835b 0x7861e58826838b))) (q (q (w 0x7c620c84171039 0x135a0fec3f50939 0x13ea0ffc4d10016 0x7fa103c57b1172) (w 0x2a14557420f82fe 0x4540898a408437 0x16540f581ed055a 0xb54062846b196a)) (q (w 0x15e02b830a8227 0x329410f81dd0bfd 0x5b208ac4ed0ade 0xe820eec681128e) (w 0x8ce51e89490cae 0xe62128c52f144d 0x3d422180150932 0x104c5f040f5964a)))) (q (q (q (w 0x3d4132c07f02fe 0x102c44b426988ca 0x119416c859285c7 0xb8e23282e285cb) (w 0x204655866906ad 0x104c01e849907e6 0x2b82193cb9b06ee 0x1b5c26a8cab0102)) (q (w 0xfcc1cb802b0cd2 0x1c6f780628057 0x117456080c70056 0xb8c07880f3064e) (w 0x119417285cf0b12 0x2b942d38dee8057 0xb8c134802b064f 0x20a2015c2e50b12))) (q (q (w 0xc9c63e42698952 0xae17285890056 0x12a4474835d1231 0xcc452987f31a32) (w 0x20cc290856c864f 0x1c8c51e8ab309ee 0xc9c2db43518e42 0xaa193cdd906a2)) (q (w 0x994592402b96fe 0x11740bf80f484cb 0x2d7422c40f588c2 0x22ec33986570eae) (w 0xac45f43518cde 0x12a43f9402b88ca 0x54c0b7819086bb 0x5be21e8d9882a7)))))))) (q (q (q (q (q (q (w 0x1f2a1bac93d0f21 0x7c457a437d932e 0xe8619887f28737 0xe9659d893d1bd5) (w 0x7c61cd81f1101d 0x26d21cdcc930ff5 0x63c25483ad9546 0x1f543fd8845105e)) (q (w 0xeee4868b628763 0x195c4a48b150f49 0x20021e2c9510e42 0x36241e243d592f6) (w 0x29454843c5908a 0xf143fd440b8e12 0x104e4de8104878b 0x20ba1e2c3c50fa9))) (q (q (w 0x2992210c8450952 0x17424f44518f82 0x1114221802707e2 0x114600980bf08a2) (w 0x15c222cc3f1093d 0x2acc51683b909ea 0x1adc35c8643121a 0x9bc020818f09c2)) (q (w 0x7760ee874a8913 0x12943fe800b0fe5 0x2c3df44a1895e 0x14446ab44ad8f56) (w 0xe742b382fd10da 0x23441744c3990e 0x134640884c98726 0x23e419d8bcb0bf1)))) (q (q (q (w 0x32b445d85310a5e 0x138405986b50d66 0x2b3226ac3931226 0x13544898803015a) (w 0xe4c3d5877b0e8a 0x5cc52044d5831e 0x5ce16d8a6d169e 0xb6c09e80c501d1)) (q (w 0x32fc3f540e988ca 0x264441744d796c6 0xf1441244f58726 0x13de5bd8444878b) (w 0x321c27284510db9 0x220c426445188ca 0x2284251865917c2 0x1fa43fd81c3120a))) (q (q (w 0x11141f88ac08a07 0x114436e80bf0a0f 0xf8428184e509c6 0xf161e2883708ca) (w 0x29da1f0c5d11839 0xf161e2845185b2 0xec61e280750761 0x128c1e2c9171a95)) (q (w 0x3c00685b9123e 0x26645bb45038022 0x129451540d581aa 0x3c00887808a1f) (w 0xafc2444515801a 0x31cc661846918d6 0x48a28ac5151186 0x10bc298852b8a5e))))) (q (q (q (q (w 0x106428a839312ea 0x2fc437880750cda 0x1456007800d0022 0x5b229bcab31695) (w 0x16262528559968a 0x14546a5800b0cda 0x379c6a845d99986 0x14546a58cc30bb2)) (q (w 0x107c25c8aac8a2b 0x314c25c85188bb3 0x14542bd8b8a8a33 0x17e603686ee8bcf) (w 0xf1230ec8610b5d 0x1bba1e2c4a3095e 0x2d944a785b9135e 0x44007800d17b2))) (q (q (w 0x341e286fb1176 0xf162f38011001e 0x179e28a89771715 0x45c23d83e30b31) (w 0xc3418782f90bee 0x12dc30185e70602 0x8a400d802d1986 0x107c0078011001a)) (q (w 0x19ec46d800b0cda 0x15ec37d89470dfa 0x14545c583c51aa2 0x17418a8b0e87c7) (w 0x3c00689e9026e 0xcb419783e2862b 0xf146a883230dfe 0x1b6036871c87c7)))) (q (q (q (w 0x19a21f1c1db07c6 0x23ac0128137029e 0x44007800d062a 0xf8c36e806d004b) (w 0x76c008800f001a 0xc8c1e28d510016 0x1b60ed806c862b 0x1b4191800b0049)) (q (w 0x3092012c3c51aa2 0x2f64036c96b1d5e 0x3c008800d007a 0x14545c583151a96) (w 0x2f541fe8b74862b 0xcb419781170c06 0x1bfc1f282f90bee 0x16642178301061a))) (q (q (w 0x10642ce8c5b1cf6 0x236c33d83150de2 0x33342bd86fd1182 0x6c0168323004a) (w 0x44007800d0452 0x2c33685151716 0x2332012c3c51aa2 0x3544005866d0832)) (q (w 0x14545c582bd078a 0x44007800d0bf2 0x1e046a5431583b6 0x31ac21d8c73020e) (w 0xc7465a828f1c2a 0x2c3368ae5036e 0x1bec4a383150de2 0x441e28d510af6)))))) (q (q (q (w 0x14545c5800f001a 0x96c47b8916820f 0x26fc6358bed031e 0x4dc65a8e15015a) (w 0x6dc18e83d31c06 0x1bc4005806100ba 0x15ec38286c3062a 0x3400883c51aa2)) (q (w 0x41c28a8b8b001e 0x329418285fe84b7 0x63c4d5879106ca 0x385463582b718e6) (w 0x6a43498cb503de 0x150402c8d2b07be 0x26fc01c8b2115de 0x6c5b285af0a3e))) (q (q (w 0x2c0ed8229006e 0x241c18a86f1004a 0x17bc37d88670dfa 0xf146a8857b0e0e) (w 0x2e2c007800d0022 0x96c13881070a2a 0x2e2c01287a0820f 0x290408540258a2a)) (q (w 0x9463582d7018a 0xdc5ec81070602 0x1c1c2f783150de2 0x3c00680110af6) (w 0x12c5151716 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725355524),(3,16980213949),(4,1261055728110739476),(5,2089179),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,9187473960785855938706),(13,106663500726277),(14,1585308853229387785),(15,1243039678521843730),(16,76170960666803621438586939),(18,1139523967100723358),(19,1121499672852316308),(20,229253879095315),(21,1139547609352544425),(22,106663500726279),(28,1053955574180593770),(29,1153061707239088311),(30,109414427410578),(33,70730351788226114873680031),(34,1245321),(35,1376393),(42,17613853160288775911932482322849480708),(43,1153060607660564669),(44,8121049124),(45,8120729636),(49,13691617436),(54,532378599793558363972847190137),(55,14942214005766452543494),(56,1024085),(57,1116976278525124663),(58,16711901396),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,1450155),(69,202321414701158),(70,1024068),(71,120960574849171),(72,918837139931873428),(77,1270064574820999191),(81,196819494035503),(88,60480052191273),(90,1243008891927830546),(91,10256777031044749778962),(100,954848893111279762),(106,572004987136565273),(107,11437233557518980227103),(108,199020128329802),(109,10256632915856673923090),(110,196819762864215),(111,10256777044239291965461),(112,873787398823288983),(113,873798943896707223),(114,8121049167),(115,104465886863513),(116,1121514519010680968),(118,1121499123834675347),(119,999917328065093779),(122,626462949805720936355001188504),(123,963857191877664914),(124,963870386419859607),(125,117659959255191),(127,128108004597946),(132,8744716069821761413304),(136,75263528436841001277137032),(137,1121513417485918361),(138,7464808180701230785185554253348868),(140,210562315886612),(142,130869688371029469389119510),(145,1535769258938957864),(148,1144034160575946835),(151,9371927891819419721813),(154,1720444883825385559),(157,9335034398176925941915),(158,1121513415740956808),(162,102770500975310554949681181),(168,118761551306910),(169,12684894363),(170,8389484569),(177,10330604554030355259400),(178,116556756279380),(182,188023401308247),(183,65592084914384825035800735),(184,9297996782744386895935),(185,1121514516997415048),(186,14966595740),(193,12629004750034642023317240070635831300),(196,10330559518033947336712),(197,193520354959385),(200,10805821596),(214,1441184319506030617),(216,1315075283132653602),(220,94569275629730),(222,1396185707164540963),(223,2089281327771039405301756061679620),(224,229254281846834),(226,8560118013149324796040),(227,3991973599833667554436032245523369743328788484),(230,10846928735012546469922),(231,10847144907794660253730),(234,1148518522038804630),(235,95668787273890),(236,100067236438178),(238,463920795237031961),(240,139654889914454),(241,1441185969646010397),(243,6308569113),(248,119861130461267),(253,128654538793125),(254,1067474622353146012),(255,122609909481630),(258,1342130966160039973),(259,66527366266918),(260,8781713157803979694253),(263,122609909481623),(266,589330793994077818007768629410),(269,202868419051579),(272,1441211808303480877),(276,106663500726289),(280,8560118008201522495624),(281,1042376646128130968809153626116),(286,103364026114156),(288,1342104578082299938),(289,8191340775807120752792),(290,11437233557518980358191),(296,1747456580682645508),(297,70124486759215669169111176),(299,140754200207513),(306,616559127186123947810525208725),(308,119855291088991),(312,11879694508),(313,136901748433065),(314,139654889652278),(320,163425616602532670644250787844),(340,954863186761908281),(369,1121514519011041430),(370,1153058408234655913),(373,427415423581759406123752360328824545656836),(381,995399983804268701),(388,6107619413),(389,140754468831445),(392,307032101584110996091390001156),(403,1053962171786977350),(404,2555776747748960717202868393869318),(410,210015244501023),(413,210015244214303),(415,115463853326510728799469599),(416,188022595969094),(424,53340324183239657721817338744377106482),(425,1058450378587398298),(426,1121514519010992287),(430,981884782848499766),(431,69825297080345),(432,1687751),(435,562997786136993817),(439,25503432806),(442,93701122785810777024946214),(444,119860593516741),(446,1585384726779904086),(452,3791242392715865111832347824879312316426928132),(456,23891640397),(460,13691822274),(461,1135009372893061174),(462,112162736734356),(464,981884782848458815),(466,139650460467263),(470,572008835829915680),(471,83571407560728),(472,76776087826057168893968508),(473,14362927298),(477,231451761385497),(484,118478825963314075041660934),(485,138552827437142),(489,1139531665695416468),(490,7896044202901260132377),(493,15638159557),(496,9372081033454244143257),(517,7822248241954135670935),(521,84631596027065089589977096),(522,1712332),(528,1144052858447954015),(532,118780282578426337146978322),(534,1603328202158407701),(537,70730056491688951932772455),(540,837769596450103320),(543,193529751208042),(552,1144052860529082537),(556,1135028616763580572),(557,39050514756261587397473790933752791192),(574,1148521271623278765),(575,1585395721896280158),(576,136903627440281),(577,92369178116190),(580,56628607262745),(585,121510733455532),(592,100061934182454),(598,8456454161),(601,126941897027968527096659972),(609,1067465274423607460),(611,1053944579600760895),(612,138553095569493),(615,139652943790294),(616,138553096568922),(617,9187473947590642647197),(618,626463553124545242150497402905),(619,106397574334206391276306457),(633,107605171330660042675683368),(634,1531362426401816661),(635,995414279200456852),(641,14094240309505451614270),(643,9187451444438664585364),(645,896368328881499156793367478314),(646,139102986395757),(647,409875400349900825),(649,628950013702600819973387935906),(650,136903023509662),(652,572017631923200022),(660,1135043461243666541),(661,1535787400880816168),(665,202318529019949),(667,28522168361),(670,1153058408100077721),(671,140754200232104),(673,3407904),(682,25636626511),(684,56631157809239),(685,77077581118445759212314760),(690,1121509569195131030),(691,112161730027669),(693,17047609503),(699,9187406393047214530718),(705,25233924151),(708,6912958551),(710,96722699402085137442635832),(720,1720475121737195579),(733,1720444884026638395),(734,1720503709039575102),(735,1148546562739396763),(738,76473192171275467036541083),(747,14351864145614343290884),(748,69825901322327),(749,14499438098204019703812),(750,14499483139698522718212),(751,14647012050793696116740),(752,14794586003383372529668),(753,14794631044877875544068),(754,15089787958356128956422),(756,572015983461122086),(757,3022942),(758,23690313776),(759,3547457),(760,1053934679902486634),(761,3121521),(762,3252489),(763,14315015698961427202052),(765,14610163604140780027908),(766,14794640053176776130566),(767,188180185631299740482142339076),(768,175925887434769),(769,14351918195407746891782),(770,1139541013624758459),(771,14610172612439680614406),(772,123313754401981196552126482),(773,1657441222380060756),(774,25502392380),(775,28253503538),(777,3252501),(779,3186967),(781,3252503),(782,1139539913106489500),(783,391845606865444884),(784,210015244607575),(785,3449113),(786,3514649),(787,3547417),(788,14351972229807048187922),(789,3219739),(791,28723265586),(794,3252517),(795,202317522362413),(797,3252519),(799,463918595878453270),(800,122608164495519),(801,3449129),(802,3481897),(803,3547433),(804,3186987),(805,3219755),(808,3514711),(809,3449189),(811,3449143),(814,1441184869865873447),(816,3383611),(817,3416379),(819,563009331009085466),(820,139104060407995),(821,117658147291287),(822,981897980142665818),(828,105014636109986),(829,3416411),(830,3514715),(831,27985068082),(834,1117013668229980356),(836,3514697),(838,3219787),(841,873800593164091450),(842,8154442768665032343698),(843,119988322814695694584037380),(844,13356577745122995585098),(845,3449173),(847,46734747664434),(848,463922444504809497),(850,210019539738734),(854,104466155413652),(856,56221765983597650670051386),(861,22012403782),(864,139654889685050),(865,3514721),(866,69825901060121),(869,209463877877798),(871,572017632728301606),(872,24697086062),(875,873799495061880978),(876,3416427),(882,3023201),(883,71939757236704607144108230),(886,27716632626),(887,873798394140835894),(888,954869784503271508),(889,59379936526368),(890,195721458720809),(891,3800299527601094262825),(895,9408767321931125080118),(896,136903896244377),(900,101166345371796),(901,122608030015637),(903,1148557009912447198),(904,968378385838825619),(909,9334912792741924946078),(916,118761551593629),(917,100066833662009),(918,12617973923),(919,1004420374849577106),(920,1486237360290619461),(922,1148548761762881719),(923,12819243180),(925,210018935758942),(927,139652943757487),(929,139654017573078),(931,13209012771148224512070),(935,1720444882952609847),(937,562984042308763680),(939,1720477324451766366),(941,8191322751511396016295),(942,572008835225968695),(944,631420149132809441467375648930),(948,9408681751889541669027),(950,138552223965370),(952,210015244501051),(954,1657417032050507800),(956,138548666687512),(958,1657453315934363672),(962,13208832629358260445242),(966,1148540514955976878),(968,11437260581316170539046),(970,210563859538007),(972,1058467972988494019),(980,202317388046415),(982,23623090193),(984,162730472669209),(988,210015244574767),(990,1139531116745236676),(1059,12617809977),(1060,100066833408057),(1062,196825936879654),(1063,66525956866098),(1064,130857655902378),(1065,193141617527008043445176549380),(1066,14462598659850004201478),(1067,1053958871507468437),(1068,2089281327771555914135819929124868),(1069,1720444884026351671),(1072,139104127639708),(1073,227056533954630),(1074,193530959167612),(1075,3383607),(1076,4464575970687882510377),(1078,103366643802266),(1079,196819762864166),(1083,93695551328666912121307177),(1085,84023517559932823028293650),(1086,999920078253678739),(1087,1148548761293119647),(1088,1531327239747706962),(1089,3481959),(1090,9371999934024053489790),(1092,3088741),(1093,23892369444),(1094,140754468577483),(1098,199018987479082),(1099,1121518367436087446),(1100,23891451940),(1101,3383655),(1102,136901479940246),(1103,186923084324869),(1105,572013783833788466),(1106,3137879),(1107,13209409044479287640143),(1108,4464391319804625338390),(1109,28186763351),(1111,8120631301),(1112,196819964190799),(1115,25300942889),(1117,3383679),(1118,3137913),(1119,136904768684201),(1120,3416405),(1122,7248502869),(1123,136904768675993),(1125,572023680512278584),(1127,118761684983831),(1128,210015244476478),(1129,210021687222334),(1130,1153058408234655928),(1131,1121523864994226360),(1132,562984042241654809),(1133,3416445),(1134,990910679573176515),(1136,25502392379),(1137,136901949841558),(1139,544996034964029478),(1140,572016533485371440),(1141,139100973129882),(1142,227057674731582),(1144,572023679438274616),(1145,572023678968512568),(1146,23891779620),(1147,23624146976),(1148,210015244378174),(1149,66524614565913),(1150,3088705),(1151,3449209),(1153,1400721750908461150),(1155,3416421),(1156,5),(1157,140754200232119),(1158,3449161),(1160,8120942648),(1161,46733807845396),(1165,69827109437531),(1166,69827109437502),(1167,210015244443710),(1168,1148521271623344282),(1169,196821105041446),(1171,196821105041478),(1172,1121499123834806441),(1173,1144036913717919911),(1175,1720444883556876367),(1176,1261038683667202056),(1177,136904768684215),(1178,3113085),(1179,3440765),(1180,1024036),(1181,2892117),(1185,1540300898462031959),(1186,3088478),(1187,3383639),(1188,3449175),(1189,1724930340168548422),(1191,210015244501047),(1192,210015244443703),(1193,7464199113294101001563278451720196),(1194,572025879535534140),(1195,46734747664420),(1196,140754200363161),(1198,1720477324451766382),(1199,66526158405700),(1200,3481929),(1201,3448953),(1202,69827109306430),(1203,25569050632),(1204,8121049156),(1206,24764194924),(1207,9372067505057135509588),(1208,139652608213087),(1209,57491281268285435705404506314727538692),(1210,7248453714),(1211,8389599292),(1212,119861129764959),(1213,69824827285529),(1215,207263646760980),(1216,25502392427),(1219,1540287703718486098),(1220,8121057365),(1221,23891640405),(1222,1024121),(1225,23891632213),(1226,1261038683667218452),(1227,23623090201),(1229,1441182670775517215),(1231,60480388128855),(1233,8121073772),(1234,1153060607526346938),(1237,1441185969377484837),(1238,1585407272540422176),(1239,100616455241791),(1240,23891632196),(1241,38387453335714659312222246),(1242,210015244476471),(1243,202317522362409),(1245,25636626463),(1246,12348334101),(1247,9335119983615162040478),(1249,2883609),(1250,120960574455877),(1251,3440665),(1252,16040042604),(1253,3088409),(1254,2883613),(1255,1396163717200535577),(1256,14351958748145626693636),(1258,117110606168217),(1259,76775423585625835754946662),(1260,1612358492768493606),(1261,136901815623844),(1262,25703464985),(1263,1396148323836420118),(1265,24696946729),(1266,846779545894019226),(1268,8633932013241286017178),(1270,25703579684),(1271,8120868900),(1272,66524614721561),(1273,8121057316),(1275,11806488197316097802265),(1276,210015244476475),(1277,139654889898068),(1278,1121496923871953046),(1279,66527701696548),(1280,8120868946),(1284,140754602025055),(1285,1139532766214004938),(1286,210015244607582),(1287,22817710162),(1288,23623065687),(1290,23891632164),(1292,140754468823260),(1293,27985420396),(1294,71939794188730202393526444),(1295,1135007170179334207),(1298,140754200363191),(1300,23019110432),(1301,423386199232012313),(1302,1333096278779019272),(1303,25502916733),(1304,8120942617),(1305,2892119),(1306,128657827389637),(1307,1612349146650828835),(1308,3014701),(1309,544982289659396116),(1310,3449191),(1311,8633932013240480686234),(1312,12349350046),(1313,1612349146650828841),(1314,8120631321),(1315,3137630),(1316,8523669598),(1317,2891897),(1319,25233924137),(1320,94569275646117),(1321,1053942376886517823),(1322,7181344809),(1323,140754468823259),(1325,140754200223897),(1326,1076489516310028442),(1327,9150544430646875717796),(1330,117110606168211),(1331,999917328065355935),(1332,196819762864198),(1334,9187446923243293974664),(1335,1144052860529213656),(1336,3416189),(1337,3121505),(1338,136901479096343),(1339,1144052860529082552),(1340,1144052860529082551),(1341,9372081033454177394871),(1342,8389599288),(1343,3440734),(1344,1603418369159520364),(1345,24092983404),(1347,25703596140),(1348,1711484968738431101),(1351,23892369516),(1353,1153061706769293471),(1354,25569378412),(1355,8389509228),(1356,8389484647),(1358,23892107332),(1359,23892369573),(1360,991257),(1362,69825901346895),(1363,4058747618660606165062),(1364,495452590168531026),(1365,66526561099832),(1367,210015244632123),(1368,180326819881028),(1369,3481969),(1370,28522168368),(1371,8523702366),(1372,4058770117964964692000),(1373,101167352037439),(1375,3022873),(1376,1121517267924459668),(1377,22817710100),(1378,24698019948),(1379,140754468315284),(1380,8670974137770540777659),(1383,11073658962),(1384,22817759317),(1386,1396148323836420134),(1387,1396172513293557801),(1389,3800308534800348946457),(1390,202318529020011),(1392,1144036913717919918),(1393,193519885606944),(1394,139103053717676),(1395,1076488965346123938),(1396,544992186069606422),(1398,1153060608599883932),(1399,15906717853),(1400,11585127268431583174682),(1401,563010433809088560),(1403,68726859202608),(1404,7181492311),(1406,118761685827679),(1408,1058450378654703779),(1410,1720444883825385563),(1411,140202632265839),(1413,1053964920901877919),(1414,7896161310237211942935),(1416,855787295844130979),(1417,128657088421972),(1419,1058450378654703791),(1420,28521840648),(1421,8120844338),(1422,111232612872291133767958575),(1423,140754602672223),(1425,1058450378654703789),(1426,819742003801809045),(1427,66526158405709),(1430,1540282755714834454),(1431,981902380738797652),(1432,186922681647181),(1433,572007186294095922),(1435,28317832031714857941190544562782150670487830790150),(1438,15121510078609214046209153087049875460),(1439,1153058408100192409),(1440,11437553315291949621270),(1441,176480139853883),(1443,995415378645057725),(1444,1053925883809447993),(1445,24696963113),(1446,15121652085187000624538223610226065412),(1447,968378385838825625),(1448,1441218405373280297),(1449,1121518367435841689),(1450,999917329071923353),(1451,1657384043681734697),(1452,30830486434547406045691932),(1453,1153058409375523029),(1456,24696963149),(1457,180324470693913),(1458,113261375971486),(1459,23623090205),(1460,6198790603742216781847),(1461,1540282755446382614),(1462,195720318197796),(1463,462798143642073377909074563627525817286660),(1464,11585406543835483824178),(1465,1333096278779002897),(1468,180325611782152),(1470,23623360591),(1471,1139528917520294041),(1472,1540282755445907475),(1473,1121515618521759768),(1474,1117021358972141679),(1475,846835010684043062270151082008),(1477,1117005968963780728),(1478,927837192025522216),(1479,1153058408100200601),(1480,8620217221355987573371737276022790),(1481,75262642876032423065501846),(1482,120960977551519),(1483,12765570287405265018909),(1486,24696963117),(1489,2810185),(1491,113812272791734),(1492,990910129816936596),(1493,10256777031044749778965),(1494,188022797295683),(1495,202317522116677),(1496,118487717330017739367120902),(1497,67103352950425747769720981),(1498,1589804757349236768),(1501,1663173),(1502,93699647064366906251853880),(1503,1441185969377509401),(1504,1441185968840581145),(1505,8389492830),(1507,210015244607550),(1510,24696963089),(1512,210022425419870),(1513,1144052852139614311),(1514,1558297154224300058),(1516,113261375897751),(1518,100065961246871),(1519,8523849831),(1520,1121518367436087494),(1521,136901949841574),(1523,1148521271623344298),(1524,75263528319747960587092117),(1526,8744810636617775857818),(1527,66527701696560),(1530,104466155413658),(1531,1053958868487168084),(1532,11073953900),(1534,188573156950054),(1535,3800421137436423536662),(1536,463918595878207510),(1537,117110606332057),(1539,120960977592474),(1540,25569148978),(1541,1724175665335251888982071854546948),(1542,68726725263385),(1543,12685025454),(1544,3121177),(1545,8389492761),(1546,1024025),(1547,423385099720196116),(1548,7969822187946138304648),(1549,64683730018398011298111543),(1551,1153058408234295449),(1552,1747420847360221218),(1556,139100771614868),(1557,11437553313642615029798),(1558,186922681647171),(1559,1139531116543770772),(1560,208915598770235),(1561,23623090207),(1562,1441185969377509405),(1565,7181492309),(1566,93696436745360302324047897),(1569,1144045709810909342),(1570,1612349146651156559),(1571,1058450378587496602),(1573,186923084324884),(1574,188022595969046),(1575,101167351193623),(1576,1720444882751512638),(1577,1540300897656692758),(1578,23891304484),(1579,1720444883825385534),(1580,1148536114761744543),(1582,66526561083460),(1583,120960776315037),(1584,1941701),(1585,202317388144743),(1586,6288076871689490675713935965306921),(1588,963875333819523218),(1589,927837191354384408),(1590,981901827359596693),(1591,9150639005131887558712),(1593,927841590474686518),(1594,23891779661),(1595,71939794188730202729169068),(1596,14757656484240582467602),(1598,1121517267924459716),(1600,3137883),(1602,130305819607204),(1603,13691756731),(1605,954870333856481429),(1606,828762948025729174),(1608,139100973129898),(1610,120960776315033),(1611,4464575988282216144927),(1612,16712016057),(1613,76774833298840820796080278),(1614,1671365),(1615,7382859861),(1616,990912328102273171),(1617,1720571878760570927),(1618,195720317820963),(1619,140754199969960),(1620,8121057321),(1621,855785096552456355),(1622,27985281092),(1624,11476992165),(1625,92919739654292),(1626,117109331099801),(1627,210015244574799),(1628,7822248250200875630744),(1629,118209782268057),(1630,1148520721666203814),(1631,23623360603),(1632,11437553315291949621286),(1633,113261375897702),(1634,481941791286419538),(1636,23892107389),(1638,1135020367473262716),(1640,131407344681151),(1641,1153061708111470767),(1642,1153061708111732943),(1645,1441220604195168281),(1650,8634040096883160899670),(1652,10773362440047520178213),(1653,120960977461407),(1655,8120918101),(1656,963877533245440151),(1662,5704925234),(1663,572013783833624614),(1664,206724830511158),(1670,1053959967461785685),(1672,1135028614817333413),(1673,130306423758996),(1675,77380661222659848177696918),(1677,130304745775252),(1680,118211795779737),(1682,145655974592827369775372087065332959723524),(1683,626468994619286449688080244892),(1684,139101912670395),(1686,65893504672012992762839186),(1687,103366442426531),(1688,175926021529625),(1689,128657222639702),(1690,100065759666233),(1691,1067465274155147428),(1692,1139539911093215405),(1694,8670969634721742938284),(1695,544985588395606036),(1696,9408807858725817925782),(1697,1148519072331587750),(1699,104465886994601),(1700,1148556460089393342),(1701,963883581633183830),(1702,16913170534),(1704,1144027566728003710),(1708,990909029164458135),(1711,1053934681982845022),(1712,1148540514955804839),(1713,981888635099136155),(1714,846777896626626708),(1715,202317522370607),(1716,120960709206169),(1717,1053963273782206618),(1718,102815747006615),(1719,59380809392215),(1721,1603421121025130564),(1724,102263105118266),(1725,116558635663509),(1726,1144050659156230239),(1727,1810629),(1731,117656267833439),(1732,1144052858179518559),(1733,14500726150788936761348),(1734,1720503712730832990),(1735,136901815509156),(1739,1612347497383387177),(1741,210021083242558),(1744,16913350765),(1747,9371950410921632088210),(1750,103365435662484),(1751,1135035757481656431),(1755,100616321048724),(1756,1153061707239121071),(1758,7896044216645155479575),(1759,139654890193016),(1760,100616656683156),(1761,14832402589),(1764,57732997076640522871013512),(1765,1135024768069632083),(1770,1860115303326801982),(1772,15704514671),(1775,1053944575909773375),(1776,1135009369202589759),(1777,122060489138370),(1779,8523669591),(1780,990912328102264981),(1782,1148556460089524414),(1785,1720503712999268446),(1786,9408902456310104449197),(1790,9150404808061968646292),(1791,106663500767381),(1792,129205636620437),(1793,139104060408012),(1794,9335115480016474562763),(1795,229253677801527),(1796,1116992771199557683),(1797,954863182198333499),(1799,12618536833292132057170),(1802,103366375317668),(1804,136903963353241),(1807,106663500800151),(1812,9187433415193459392658),(1813,100062403747899),(1815,101166345396372),(1816,136901479956628),(1820,8117553799512148492474),(1821,1134990677303566430),(1830,8633923006041897058458),(1832,8228243272802927886523),(1835,196825936912487),(1839,1135024762163880007),(1840,999919528095088794),(1841,210022425419838),(1842,92369178271801),(1844,195721459048525),(1845,103366442254373),(1847,24025817095),(1849,2883601),(1851,8670969634171584471212),(1853,14020399296612423319677),(1854,1477325817876119576),(1855,102816686645417),(1857,22013460497),(1858,954852741670437013),(1863,10182985580287610781717),(1878,968380583385440407),(1885,7382851669),(1886,1153061708312797359),(1888,124834799207883084621340695),(1889,1148539963321016431),(1897,139653681111143),(1898,16040935583),(1899,103366375350441),(1903,112162871017627),(1909,139100503253161),(1912,128653061865505),(1913,13577641400147280494650),(1914,68726389440559),(1918,878301993499820183),(1920,136904969740456),(1923,6912925781),(1925,1144016568322940986),(1929,139652204838981),(1930,1144052858179518567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2464545 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x333201bc23504e1 0x236c2cc80250a5a 0x14545c5857b0dfa 0x39ea012c025199a) (w 0x236c008800f001a 0x14545c5857b0dfa 0x14742a28b4a820f 0x1841ec85210072)) (q (w 0x6a465881b909da 0x293c3818ab30016 0x945c685151716 0x31aa11ac011001e) (w 0x323419182cd11f6 0x2f640078b65056a 0x945c685151716 0x2b451d86f084b7))) (q (q (w 0x1a4c18b8c2914be 0x3c1628c7315ae 0x945c6800d0022 0x8d412d85151716) (w 0x2e2c52786fb10ce 0x8d60128b8d0a2a 0x147c4df8b570071 0x293c3818ab3046a)) (q (w 0x14545c58025171a 0x60c2cf4039920e 0x39a4217838d09d2 0x1bfc08341839896) (w 0xa4c5178a5e820f 0x6ac0c186f1020e 0x8a400d802d0352 0x2e3437a88db1182)))) (q (q (q (w 0x333433f8907004a 0x1454005866d0072 0x23d4008800f001a 0xe601c8ccd120e) (w 0x2e3428a82c51715 0xf40364107804a 0x107c6a584190de2 0x41c2c086fd0072)) (q (w 0x2e2c008800f001a 0x2f64005866d0a2a 0x290c2d988688073 0xffc27e403d8aea) (w 0x176a036c92f0aba 0x5a42af88550746 0x253c03685b709f6 0x6f41518c2b04f6))) (q (q (w 0x6c01681c30662 0x3c008800d0452 0x219c45d87031106 0xe46a885850df6) (w 0x2e2c0128b8d058a 0x22ec281401b8a2a 0xe46a885850df6 0x2e2c0128b8d058a)) (q (w 0x6c37789af0a2a 0x3c0068bd916ca 0x2b42006ccc30022 0x4626c800f9276) (w 0x291a00dcd2d1921 0xd1409b402592e2 0xb618b8c9105fa 0x24a401cc4e3042d))))) (q (q (q (q (w 0x8ac0cf86d71962 0x300c03a80b9005a 0xb6c14580c10512 0xc5c00d402d862e) (w 0x1e403b85148037 0xd6417c406d80f6 0xe2083c13710da 0x173c016810700fa)) (q (w 0x6c0cf806d0456 0xa2460180750182 0xc5c16d828b0172 0x16ac1fa85ac805b) (w 0x6c1158063005a 0xa2c03a80c10172 0xc5c16d8c030512 0x5640cf8026805b))) (q (q (w 0x8bc57280630032 0x16ac2d683f50d2a 0x1742694039862e 0x2fb40538ac682d3) (w 0x4c0b48aed00c6 0xc5c2d585ad07ea 0x6f624880748307 0xc5c2d681830072)) (q (w 0x5a406480268073 0x6600c819f0456 0x5a619383a919c9 0x357c0b48af9104d) (w 0xdfc5f0897113ae 0x1b416781070c82 0x834115820b0512 0x64572849b04e6)))) (q (q (q (w 0xb418b81bd0d2a 0x1ef200cc0390b9e 0x42400d858b193a 0xc5c030805d045e) (w 0x1b600c86690072 0x110422183f30acd 0x5a617e858b020f 0x13e40c1c9970f9d)) (q (w 0x375439086b3147a 0x209a105cdd90b7a 0x82c41f88391ade 0x1cfc1ac8be90376) (w 0xfcc2428c7d0946 0x424636853907d6 0xc8c0bc81690516 0xb418b8c9105fa))) (q (q (w 0x64334851f0b9e 0x7da0b4c03900da 0x32c429c821704b2 0xa240848045033e) (w 0xb418b858b0b0e 0x2182041c0390106 0xfcc220419f98be 0x20c334819f0a82)) (q (w 0x1b400c866902d2 0x8e40d081b880db 0x204c06a87f48107 0x1742614169903e) (w 0xb640418e2900be 0x1b400c8669062e 0x1f3c0b488388107 0x153c14d851882d3)))))) (q (q (q (q (q (w 0x3543e68cff1666 0x1fcc08c8c5081ab 0x153c28c40d581aa 0x35440887ef161a) (w 0x1ff451587d681ab 0x5a44b881f101aa 0x2bbc28882fc81ab 0x20c14580c91af6)) (q (w 0xc5c00c866900da 0x1b0c5084019805a 0x20a4628872500db 0x1fdc20f8a2a8107) (w 0x11da064c7d11056 0x1ab40134119883e 0x4c18b88eb014e 0x144c51a41698032))) (q (q (w 0x6f443e8ca1011e 0x4c01c85cf00ea 0x1ff20cfc019002a 0x2fc14582cf1456) (w 0xb3c34d8880837b 0x28ac26d87fd0d6e 0x107c0c781bd1036 0xc8c04188310fae)) (q (w 0x64016831702d2 0xe42e7819f12e2 0x6f6167828a8107 0x25c41be88ed0d65) (w 0x5a419181f7904e 0xe42e7802d0106 0x2a464d4083833e 0x32c41ac82fd0102)))) (q (q (q (w 0x119401583551c62 0x173c18b80bf14ca 0x5a400c819f0072 0x17424e83d28417) (w 0x4c18b802700c2 0x19a2114c19f0032 0x8be030822f093a 0x63c20c84a9182d)) (q (w 0x1f3c41c88131052 0xb41058229015a 0x20c0cf80390b9e 0x393402e822e8107) (w 0x113a105c31705fa 0x10441cf823597fa 0x3b444e85650376 0x133c0f881f701aa))) (q (q (w 0x291c2dc40d592e2 0x1f3426a881081db 0x255a076c0ed0952 0x20c44b78f130832) (w 0x7ac45f81a901da 0xb3c44e8f010512 0xfb428b80d50892 0xbf4117806307d2)) (q (w 0x82c05e88610cd2 0x2b405280131af6 0x20c0b483230452 0xe42e78019033e) (w 0x3ba076c317005a 0xd6403f864106c2 0xfb428b80d501da 0x18c430866907d2))))) (q (q (q (q (w 0xbf4436820b045e 0x2b46bd80bd014a 0x173c01683170452 0x20c0cf80190026) (w 0xb60b483230072 0x1112041c08106b1 0x162c03080a58732 0xb405f828b004e)) (q (w 0xe400c8013002a 0x103c2e54019862e 0x32016cba70b92 0x93c2dc4039869e) (w 0x2b9433440bd8b6a 0x314206ac2cb1cfe 0x314a076c4b91296 0x2d3a077cc51114a))) (q (q (w 0x9dc3f84169859a 0x31dc2e641f79002 0x1fd44e787ce8417 0x4942454229900a) (w 0x1ec03c800c824b 0x164415407780ee 0x1ee20f80ec80f3 0x13d2076c18114cd)) (q (w 0x8e40dc422f8d36 0x157c19c85b6849f 0x206c65f881084b7 0x1e6443e80768537) (w 0x28445198986862b 0xc9e408880f03e2 0x3219cc4cd0019 0xd621aac34b0692)))) (q (q (q (w 0xe8e17e82f702f2 0x4521e2c69b15a1 0x25cc12041158a62 0xf1c29088e9112a) (w 0xfec2ef864d0d1e 0x2f5423a8bcd0142 0x1c8c33d86d91566 0x39bc2da819b0e3e)) (q (w 0x248c2a789270c1e 0xe540118a3d0832 0x1d40974023871a 0x30c0ad8442825f) (w 0x9061a18c468187 0x2eca1cac3f10889 0x4dc23284c11e02 0xf8e053814b1af6))) (q (q (w 0x132c66a858b08bd 0x5e45ee800d07cb 0xfb617b82fd0746 0xd6603f83e506b1) (w 0xd64006836101d9 0x1dc6ff80a705f2 0x32c4109828f09c6 0x32076c2cf07da)) (q (w 0xbdc17e817907c6 0x3b4144828b1962 0x225c2728da681db 0x29c6bd846509c6) (w 0xbdc1a18bdd0692 0x822109c86d0422 0x138c22d806107b2 0x139423081b9049e))))))) (q (q (q (q (q (q (w 0x1d41ec43598102 0x138c23280610412 0x13941ac81b9049e 0x2f74109828f0516) (w 0x21b417b834304c6 0x3b607680810422 0x6e62ed838b0bb9 0x15b2041c07f0105)) (q (w 0x17442c842098aa2 0x32ec4958b528427 0x7a1acc2d5169e 0x7e0818105012a) (w 0xe2e2cc8a731421 0x1ada1f1c8451062 0x2ed44e143bb8776 0x86e10d8b4a87cb))) (q (q (w 0x3b541f6c40f03fd 0xff62e785cb0b92 0x203a1ffc51f0a11 0x2c24e444f9422) (w 0x304166828a88b7 0x16a45a385aa8183 0x12de0c081fe893b 0x122225ccad71051)) (q (w 0x130e3e387db0e56 0x11da266c8770fc1 0x2a4c00644cf9902 0x1dc2269ccd519a6) (w 0x7f42d544d5948e 0xaec1f241fd8b5a 0x17b44e143e5831e 0x2f8c634889c89d3)))) (q (q (q (w 0x29c0a5801a89fb 0x140e18b8c2905fa 0x171a094c1291035 0x1da284c5c90302) (w 0x261c3f140ab8156 0x107c41845138fbe 0x107c3f94565904e 0x2c9422245678fe2)) (q (w 0x117423080f502fe 0x1f2420c87cc81eb 0x20a420c88128b3f 0x16f625488108b67) (w 0x75a2f3c46d1215 0xabc156872f0026 0x8d61d482348bdb 0x270a1e0c3c11a49))) (q (q (w 0x158c00645f99276 0x1de43eb46338ac2 0xc6c05481368c7b 0x345c12e8be705fe) (w 0x17242078ed50ad2 0x1212054c3470076 0x35ac5dd8b950b8a 0x275a18dc19f0922)) (q (w 0x7d427e88850866 0x380c1e78077034a 0x2c2d28287011e 0x26942c5858718fa) (w 0x12440cf8c2f1bd2 0xc6c3de846b008a 0x8e42c58c84811f 0x30bc6f483eb0a82))))) (q (q (q (q (w 0x2694248808f0b5e 0x23e18d87bd033e 0x1d20cfc4a303cd 0x278c3f5408f811e) (w 0xc6e25087f08473 0x249a207c46514ed 0x128c5f0839f1506 0x20dc00588451b5e)) (q (w 0x2a1c5e84433811e 0x10cc6c444a19b5e 0x23c00588450942 0x12862e88b5a8867) (w 0x10ce0478da10865 0x13f66d08dd90ad9 0x13f441f8c631071 0x10cc2cc87151566))) (q (q (w 0x1d4005808f1b42 0x13f652b808e8867 0x15062d6849b15d9 0xc643028ae50b51) (w 0x11ac2ca458b8a82 0x181607582e28b8b 0x442320c0c51b6d 0x14fa088c04701d2)) (q (w 0x694646453f8b9e 0x8ac00d464d8562 0x5645728491017e 0x1c4465580768037) (w 0x21145e9891c8cb3 0x1a1e25487cc8cb7 0x1f22349c4a90fc1 0x1a5640c87ff11b2)))) (q (q (q (w 0x209440f8c1b1001 0x261c11446a98fe2 0x1cac32b8949177a 0x1aae0c787d48453) (w 0x1172357c5f30ae5 0x287c42246bd8f1a 0x1a1e34384d88d8f 0x1b5e2da87711af1)) (q (w 0x20dc41785d91049 0x107c28746db908a 0x1b7634387d68a1f 0x1bbe41784a51049) (w 0x1bc65e985451bd9 0x82244c2c30911 0x8640987ff17ee 0x1bd63f187b10f9d))) (q (q (w 0x4da07bc01301ed 0x5409b40138026 0x24e0498076802b 0x1da053c0a700ed) (w 0x2e403b41338266 0x2ee05d80768173 0x1da078c0f100ed 0x49c03b412d825a)) (q (w 0x1de05f8076824f 0x13fa05fc12d147d 0x5ec2df41378866 0xdd614983748b7f) (w 0x2a2119c2bb0465 0xa4c1a840a98016 0x14e02981148577 0x172208ace6f038d)))))) (q (q (q (q (q (w 0x1dc22341c78b9e 0x180c12889e286a3 0x1be6137899b186a 0xcce2ab83330b6d) (w 0x3c022abcf01011d 0x1bfe2a3880703b6 0x2d441b481610651 0x26b20b0c2c504de)) (q (w 0x23ec0c783298646 0x6a414482cd0f8e 0x58418087050d86 0x16c452787070bde) (w 0xda63b7879f0526 0xc440a383291869 0xda44ff852f0a62 0x15141378739126a))) (q (q (w 0x1b0c37e88db058a 0x1c1c2f781610e0a 0xa4c2d88809149e 0x154c37f876f0f3e) (w 0x2ad438141478aa2 0x9bc2e78809149e 0x6a44ed880882c3 0x194c47f88f5149e)) (q (w 0x3bcc57986e30602 0x51c0b0880b0a5a 0x2db20a3c1db04de 0x15ca0b0c531035e) (w 0x14c41368cad0dc2 0x12a436b41af8726 0xda638080748653 0x1ffa37fc7851009)))) (q (q (q (w 0x153c37f802b078a 0x200c1948721147a 0xca6402880d06d2 0x2b444008d210ffd) (w 0x14b4275838302da 0x2014329869b1292 0x24dc1b488031016 0xc243ff43c59016)) (q (w 0x173c60f8b8f1002 0x200c16e83c50652 0x2004240832986d2 0xf163ff88051e0e) (w 0xe4c20c85f9085d 0xf143e387ff0bf3 0x29221e2c0751006 0x1bfe402880d0952))) (q (q (w 0xda401583d50f8d 0xf1440287ed0d62 0x1ac66f3880487ab 0x1ac4400802b0aad) (w 0x202c37f880307aa 0xf144028f0b0a9e 0xb4c53b43d5901a 0x1cfc57085ec8aaf)) (q (w 0x150402b8a188bdb 0x20040ee87c680af 0x7762c78b5b08d6 0x7740a381110985) (w 0x200c1e288050a02 0x51e3ed83d50016 0x12940eeca2902d9 0x172401684b68987))))) (q (q (q (q (w 0x220c3c285450b8e 0x107c1d484530d4e 0x2c40188011b7a 0x51c3f68329100a) (w 0x51c1e282e507aa 0x173c60a880a805b 0xf5419487c7005a 0x15c405402d828e)) (q (w 0x1a8c40388db126a 0x107c252816d198a 0x200c2c984651002 0x1f1a172c2d30016) (w 0x173c194880b182a 0xf540a3802d05ca 0xb8a016c805078a 0x139403b414781e2))) (q (q (w 0xca60be80f685cb 0xab444e817d19e1 0x12f419a43c5859e 0x24bc2ae8c44866b) (w 0x15446c58bb087ab 0x387c0bb8014896f 0x12f40bb8012897b 0x16e4254882c82ef)) (q (w 0x1c3447f88bb0afe 0xb0442744bd8e26 0x4f460c42c184ee 0xce209ec0c508d6) (w 0x119449943398996 0x15061668c028997 0xf22351c52316ad 0x3bf405243c98aa6)))) (q (q (q (w 0xd2419c40a5964a 0x1b721a4c5c70b92 0x23044b086b509ae 0x135e20c842f0d3a) (w 0x1f243ee83bb0535 0x29c435a429b89ae 0xa6c7898cbf0777 0x134214dc46508d2)) (q (w 0xa6e14d859708ca 0x301c0068ceb1591 0xc5409982410916 0x2f4c41b424189ca) (w 0x9062718240862b 0x1843a1873f0429 0x2eec1cc8de3028e 0xe620a3c4e50016))) (q (q (w 0xbf210ac4471a26 0x124c099820d0626 0x20dc2a3883c89a3 0x8d620f823489af) (w 0xe0c5088d21103d 0x166438b808d0d86 0x304c41487cf1a9a 0x20822e4c4d71b42)) (q (w 0xe0c4a4816d1a42 0x1c4046871317ee 0x151c41587d10b32 0x368426b8c130b92) (w 0x3b4c41c4137826e 0x4f616d813c8b93 0x9bc357c6af0b31 0x1b7613784e88d63)))))))) (q (q (q (q (q (q (q (w 0x139a2f3c5cf0bcd 0x3de4fe83c501ee 0x151c41582351041 0x214c069811c846b) (w 0x19ec5598b970ae6 0x60c35a86b90d7e 0x207c3e7841f031e 0x1d243d7877f1052)) (q (w 0x7ac69b83df046a 0xc2c28f80f70376 0x128c04785010bce 0xd1c016870f0672) (w 0x3af400683f9038e 0x151409b85cf0a12 0x207c184881281a7 0x3c1c41040f79052))) (q (q (w 0x3dc08ec54717ee 0x204207bc137011e 0x7ae41587e114aa 0xce40698b3f01ed) (w 0x4dc2e7870f1d7a 0x11fa069c5450b92 0x1b2436181830a8e 0x2fdc40940f79132)) (q (w 0xb640f781a901ee 0x128c02285010056 0x1c3c19c825504be 0x4dc2a285c9038e) (w 0x1f4456d87f681ef 0x3da11ac5470fca 0x172409b85cf14b6 0x8d652d823481ef)))) (q (q (q (w 0x34c0e38019174d 0x142438780f703fe 0x17242a281370b9e 0x20ac25484d481a7) (w 0xb4069808f0a92 0x1f3a069c1370032 0x207a07bc54702aa 0x20a406988c70716)) (q (w 0x148c6ec85c90016 0x3de41980f71066 0xb6c46385c50239 0x151c0698c150fa2) (w 0x1b0c0c140f781ee 0xb643f18d310cee 0x1c3c25185910f9e 0x173c2a281c70646))) (q (q (w 0x172407b80d309ae 0x34c2e789591bb2 0x37642e480f709ae 0x11a4235811c826f) (w 0x34c26b85cf0b1e 0x4dc6ec85c901ee 0x164416780c8823b 0x1c3c25180d30b9e)) (q (w 0x2c2a280f709ae 0x151c08e8dd90b92 0x4dc2a38821026e 0x3af416c82348193) (w 0x3241a48339005a 0x71c2c88323026e 0x3dc26b85cf0e1e 0x376406985450b92))))) (q (q (q (q (w 0x2b046bf84448193 0x1dc14540d388ca 0x20fc0648eba81ef 0x15944b88aa8823b) (w 0x5560158137904e 0x1b8c18086531501 0x63c290856f1572 0x32400c88850586)) (q (w 0x1fac13787eb107e 0x32404787d702aa 0x5d211ac81b1072 0x18145aa8a6d0e52) (w 0x11ac02380b10ffa 0x32409b883903b6 0x1faa09bc839011e 0x20e411a813702aa))) (q (q (w 0x4de40d80c9011e 0x20fc09b89811089 0x37441c411d823a 0x4743898a3d104e) (w 0x2a5c42240dd907e 0x3744c9881b0056 0x194c41f80c90a42 0x1faa06ec11d0e26)) (q (w 0x20fc06480dd136e 0x37608e87151566 0xbdc1a283430019 0x4de116851c823b) (w 0x1d1a0aac0bb0885 0xe7c1dc86811136 0x5d63f587d70082 0x2f84230817f0149)))) (q (q (q (w 0x5d60ba80a588ca 0x1a2c05686271261 0xe0c1f883b71582 0x24d2116c39f0fae) (w 0x31f424c884512ce 0xafc020839f045a 0x5d43f587d70ffa 0x5fc5928506845b)) (q (w 0x5d41168be108c2 0x1404265417588ca 0xb0c081417582ea 0x140446b4103831e) (w 0x6ac2008388845b 0x34c45a580950496 0x4140b18a2d0f62 0x1b8c0b081890206))) (q (q (w 0x230431386470bde 0x1a0c345890d120e 0x1e3c78981e716c6 0x206c02087bf0eb2) (w 0x1fac3eb82c3031e 0x12dc41c416182ea 0x1ad45a582390a5e 0x1e3c34e88c11566)) (q (w 0x6bc3f587bf0eb2 0x10bc03a812882c7 0x58e789816302eb 0x3a440d41898856) (w 0x3a602381610312 0x20e20b0c0470279 0x58c40d412f825e 0x4bc40d416382c2)))))) (q (q (q (q (q (w 0x6264308d26825f 0x38120d5cabf0471 0x12440d584850a3e 0x4bc3f581e70946) (w 0x1fac06e81e712e2 0x3a60b187d701d2 0x58c3eb852d0355 0x20a2074c0e9108a)) (q (w 0x12a4210812f97be 0x4941eb80aa82c7 0xe62092c15b02ae 0x1bb20d5c44509c6) (w 0x12ac61941e784fa 0x270c65a87d6846b 0x148402c82390352 0x1c0c5598057107e))) (q (q (w 0x174c2bd87050d86 0x295c41842399086 0x206c7898d7318ba 0x15ec37e89070472) (w 0x211211cc5d31086 0x8e64218239131a 0x33e0c580cf0229 0x84a08ac4a709b1)) (q (w 0x2c07482d30922 0x138c03b418b80ea 0x92e0db828d0427 0x1d4248843b14ed) (w 0x9f600580e905a6 0x4cc2bb8d6d0155 0x128c07f86e7041a 0xecc4cf8bc30a8a)))) (q (q (q (w 0x9f422280d312de 0x10ac41c84e30732 0x105421984e50926 0x1244422852d091e) (w 0x2c074818b00ea 0xd9c139880c8317 0x25bc228427d81d2 0x10ac3fe80e904fa)) (q (w 0x124c0c587d7108a 0x1c0400580750922 0x19e45a7418b80ea 0xdc433f427d9976) (w 0xd1670f84628687 0x20c21b8c9c30fad 0x11a441380751422 0x5d440d437186e2))) (q (q (w 0xdc435b869b1e26 0x1dc1ed844682eb 0xdc651284e509c6 0x1adc13988f71a79) (w 0x1ff41b38233101a 0x62c06e85d106e2 0x1efc42284c31062 0x10ac4b780e90eb2)) (q (w 0x11ac3eb818f1072 0x241c445423382ea 0x6a40568655088e 0x1ff4129861f139e) (w 0x203407482d90fae 0x51a129c0190316 0x1dc0de84470b4a 0x62c272825309c6))))) (q (q (q (q (w 0x11ac022842b12de 0x37402b85870032 0x7720a3c1750466 0x51c0eec83112e2) (w 0x20e4215896f08ca 0x5d423587d7031e 0x5d61f087d6828f 0x1c0422280c308b1)) (q (w 0xb740628c03192a 0x25d40d7852a8187 0x20c40948f1315a2 0x3a40ed881b00ea) (w 0x1ad44e181748467 0x211429681471436 0x5d607482330056 0x13ac36486891561))) (q (q (w 0x51c0c584410706 0x20e40ba88270466 0x14b41f188450a5a 0x94e0ba8827108a) (w 0x1a9c2a985511721 0x5b45538187031e 0x20c42b2897103ba 0x209c1d4878f0f7e)) (q (w 0x13940c4813283bb 0x2eec2458e390256 0x94c0ee818b0f7a 0x3740a380e903b6) (w 0x3760ba88390466 0x3a62be88fd0c01 0x25fa095c1050f25 0x1aba0a3c57b0832)))) (q (q (q (w 0x62604481758a5a 0x2f8a0c5c1c30f35 0x290c0dd879b0d4a 0x22ec3718a3d1246) (w 0x2d642a78bcd0dbe 0x12c0348049009a 0x39ca0eec06500ce 0x8ce5e686e90d86)) (q (w 0x324129c5cf00ad 0x1eec0ee87bf0466 0xbbc63b42738312 0x1274030888d0a3a) (w 0x9cc379851f0b56 0x3240e3870f0946 0x22404382330a8a 0x7743df85cf0016))) (q (q (w 0x4aa0c4c1890f76 0xa3c14480ad059a 0x3a438283010c4a 0xb1404280870afa) (w 0x2dcc0d481890f6e 0x21e0c487b7058a 0x1edc3228703149d 0x21c0c540e98312)) (q (w 0x21416280e903ca 0x1240268b590112 0x194033804b00d2 0x39ca024c1890f6e) (w 0x12bc25640659496 0x48c5684067894a 0xe4c025804d0092 0x1edc3d180750f56))))))) (q (q (q (q (q (q (w 0x5d43dd404b80ca 0x1e5c044804b0056 0x12603287b70092 0x1eb435b890d1d05) (w 0x12602487a700ce 0xe8a025c691078d 0x13603e807f023a 0xbe458084e30259)) (q (w 0x102c64640658696 0x1a613c869680cf 0xcc018803517fd 0x12bc22a4085883e) (w 0x2143bd800b0f1e 0xd427d86d30ca2 0x81a018c0330062 0x2163c38033006a))) (q (q (w 0x173c3c586cb1269 0x1dba043c033006a 0x220c00c8723155e 0x2f7c2a789230f16) (w 0x214043878f0066 0xb3c46a8cb8810f 0xafc516408994b6 0x1d8c3238033005e)) (q (w 0xc43bb808514b6 0x22643b94033810e 0xb3c04488d50352 0x1ddc3b380330ed6) (w 0x241c36a80870062 0xce0428e6f0d9a 0xb6446a8b790ee5 0x21c01780350066)))) (q (q (q (w 0x1a240188777010a 0x1ac2017ce6f0da6 0xbc3bf40318a5a 0xbb40a1809a805f) (w 0x27c33f403385ce 0x2d0419f8401166e 0x9dc42d874f066e 0x43a01ac049005e)) (q (w 0x2022042c0b91d5a 0xca415640879c12 0xbc14040898562 0x7844bd863c8137) (w 0x43e024885881d3 0x17da095c049037d 0x1242ee41438092 0x62602485fa82eb))) (q (q (w 0x1ba0c5c0490bc5 0x17f2037c02f0092 0x17920dfc02f0092 0x180a0e3c02f0092) (w 0x181a0eec049005e 0x21520f2c02f0092 0x175a103c02f0092 0xbc2ef4233805e)) (q (w 0xbc0248b4c84e7 0xafe01785da8503 0x1216ec02f0bc1 0x12459b4005805e) (w 0xbc5b74329805e 0x12418843378092 0xbc0248b3c8623 0x12401782ea867f))))) (q (q (q (q (w 0xbc024885285d7 0x12401784b286cf 0xe2601789d086e3 0xe2e017804912a5) (w 0x302a1d1c0490bfd 0x6e21d9c02f0092 0x9420dcc049005e 0x12402942518092)) (q (w 0x12401786f880a7 0x12401783c0876f 0xbc02483c88783 0x12401784b6878b) (w 0x12602480ce8793 0x1f8a017c02f00d1 0x1a63ef87e10bb2 0xe8a067c1dd0285))) (q (q (w 0xe4c44c84eb044a 0xe8e0ec8230844b 0x7e21ebc9c30f95 0x20a21edc2870506) (w 0x3b0422943e1930e 0x1bec4a387031106 0x61c314814287c7 0x2c4164401831a)) (q (w 0x102e4118d7d094a 0x359a228c1330915 0x49403144558aa6 0xbe45fa83d106a6) (w 0x69c05f41258262 0x10c0c0813105fe 0x4945ca404380fe 0x10c0c0817f1ca2)))) (q (q (q (w 0x834189804c817f 0x2fc730800b0086 0x2fe27180438262 0x27a40c083810919) (w 0x4c40218017017e 0x3245c2401780fa 0xad416581d68087 0x61c1b340bf855e)) (q (w 0x1adc26f8573024b 0x27e43ed41318dc6 0x39942c241818fd6 0xe61a680388627) (w 0x128c2548a0b1059 0x346dc85ca86a7 0x17ac2b6438183fe 0x116603b844287a3))) (q (q (w 0x3702246c2d71ac9 0x169c246449d8366 0xe2a256c0c515ca 0xf021c5c18d030e) (w 0x14221e0c18d030e 0xff42e7838119a2 0x12ce372856c8703 0x2afc2b644b78306)) (q (w 0xd5a265cb830987 0x4dc63b44d78ad6 0x17042e18410826f 0x3c464645098072) (w 0x135c2b080388a57 0x99613282e289af 0xb0c08180df0209 0xc7c14540df831e)))))) (q (q (q (q (q (w 0x1f40ff410382b2 0x28a44c341058102 0x171c26b85ca83ff 0x32456e44d799a6) (w 0xec26b45619056 0x15ae2cb84c88077 0x1a6c44c89bd1585 0x15de53f82d90ca6)) (q (w 0x89427c81c90fe5 0x14bc3298a3d09ae 0x327c35b80b31056 0x63c4e189131876) (w 0x15141c988290e8a 0x640ed85cf0e1e 0x15dc251856b105e 0x2cc36280dc8167))) (q (q (w 0x20bc00c802d1052 0x3c1c40e40b38ad6 0x2cc3e68c1f1052 0x29241cf8afc844b) (w 0x14bc1b8890d0d76 0x153c40e8c9f08d2 0x37441487451e0e 0x2cc3e682250b9e)) (q (w 0x28244cf40b38992 0x379c06e852d1786 0x324290899e844b 0x89441780571056) (w 0xb6446a881d1052 0x7e2112c0b31022 0x150c13389071992 0x1f34022818f09d2)))) (q (q (q (w 0x14b416c846b0b0e 0x379c06e85cf105e 0x99e11280b31022 0x31d4306830f02e9) (w 0x150c136890711b6 0xdc6296818f09d2 0x4f406281ed1965 0x99c2ca83710f9a)) (q (w 0x2f0c4cf84b1078a 0x3742e7882f0a5a 0x89416c87451bce 0x207441480b31022) (w 0x127c0ad8290844b 0x31470c81ed07e2 0x270c3e6813d1a42 0xac46b882f0776))) (q (q (w 0x2cc40882d9044a 0x31f4394849e8167 0x994560422588ca 0xdec700426598fa) (w 0x99e63e8ac105c6 0x1f3214dc29b14f1 0x1c8a171cd310222 0x20a42a78aaf156a)) (q (w 0xb405987e104de 0x15821b8c01901ba 0x20ba1ddc52d12da 0x4be06e8371025e) (w 0x138c03b820d004d 0xc0419184e505ee 0x23842cd8bc1005a 0x1b8437588db0bde))))) (q (q (q (q (w 0x1f342b9826f0a5a 0x1f8413783bb0a5a 0xdc605981610166 0xdc61b880711021) (w 0xeee2d58aef03f9 0xb437b8f010fe5 0xdc441788290032 0xc0405987e104de)) (q (w 0x19cc32b84b8878b 0xb6c19287cd1782 0x6f4145802d0fe6 0x16b40fe81590032) (w 0xdc441785cf078a 0x2cc3f0826f025e 0xdc441785cf00ae 0x14045124159825e))) (q (q (w 0x1fcc19282e2837b 0x1bac2f785cf037a 0xb4290826f0ade 0x1f8409780c90032) (w 0x20bc0ac882b0166 0x2cc0ac81eb06e2 0x2cc2bd882c8167 0x1f345aa87f282b3)) (q (w 0x12a425189791022 0x7ae30d81e4837b 0xac20fec9351049 0x2792168c2d101c6) (w 0x2b942488d290276 0x153c134413b8932 0xb8e54a8c3084d3 0x1040d681eb01bd)))) (q (q (q (w 0x12bc2cb81e081bf 0x2c05941ad81ba 0x78625784a501ba 0x1f7a0d6c00b0359) (w 0x78440f437183c2 0x13e42998ce8878b 0xa9443d829c895f 0x6c42798ce90002)) (q (w 0x410f85728003 0x12bc2a285cd0646 0x194c49c81db0946 0x186c3898a3d0cae) (w 0x2acc22a81e50c6a 0xf142cb81fd0e2a 0x129c25589710a5a 0xc82000c1ad0166))) (q (q (w 0x165c10c85331d86 0xb419182e6843f 0x6544e487350b9a 0x55c10f81b1032e) (w 0xc6c4ed8dc10602 0x11540f286350002 0x1c543868ab30cc2 0x129c0fe852d1272)) (q (w 0x25c42cb84a30956 0xf140ed81ad0166 0x60d680b3094a 0x600081a91271) (w 0x81a0cbc14d02ed 0xc41b841ad8c96 0x4142e640318002 0x87e11786b683fb))))))))) (q (q (q (q (q (q (q (q (w 0x25841dc803f0279 0x209472f816d0d4e 0xfe41b800b0166 0x34c27184e50175) (w 0x2f8201fc03f0177 0x8fc1e040d39cae 0x34c251833909ba 0x1a6444a84ed043a)) (q (w 0x194c51e86d90d86 0x15b437186e10dd2 0x2c05987551b42 0x20dc01f883d0192) (w 0x397c20f8aa681a7 0x32406986ef104a 0x20dc00580b3007e 0x2acc5a58122807f))) (q (q (w 0x25d40d7869d0a5e 0x206420c84f50726 0x34e00580b3007e 0x230429786b50791) (w 0x13d44ba8123835e 0xfc40c841901a6 0x2c0598755106e 0x1bbc0ff8824807f)) (q (w 0x2c64e822481a7 0x7fe2728212835f 0x99c0d783f1088a 0x87606481af88ca) (w 0x87e40c821f10c9 0x130c0d7c1af1b41 0xfc10f87d5043a 0x107c069421f8016)))) (q (q (q (w 0x2cc355821f104a 0xfe41b803f0016 0x212069c19d03ad 0xf6428e408589c6) (w 0x89621084d8843f 0x44459f803f0ba1 0xfc2e8853c845f 0x128c121422f845e)) (q (w 0x249c36986c309b2 0x99424780a5073e 0x3c54232822f108a 0x155a11fc03f106e) (w 0x1404537424388ca 0x3c54232823f0486 0xec211fc837007e 0xfc36d84650aae))) (q (q (w 0x1282117c23f045e 0x8fc01f86db0a02 0x3c112422f845e 0x1d2007c12f1032) (w 0x2b4440c412f845e 0x8fe64584e6844b 0x37044ed815710ad 0xcd405e820682af)) (q (w 0x8bc097800e817b 0x167c67e400f807e 0x16f41d6403f8f92 0x16ac10083fe825f) (w 0x3740c485cf04e6 0xe141c780af0fca 0x10c444f8b4b136a 0x1b6455988bb085e))))) (q (q (q (q (w 0xc0418183050d36 0x1adc35a86b90d66 0xc9420c89c307ca 0x50409040af8192) (w 0xcfc04d4097812e 0x24d42f986d08137 0x25414f41218192 0x8844d589f2812b)) (q (w 0x8be2b183388403 0x1c441b85cf14b5 0xf1400842439026 0x2c41488130486) (w 0xb140e188a88487 0x3b0422680b684cb 0xf40f2827b0c36 0x220c3dc826510d2))) (q (q (w 0xcc447c894f0e06 0xd9201ec6fb1176 0x1bec433832f01ae 0xa72132c7070bde) (w 0x25a133c1cb065a 0x2ec3e240978c56 0x1b0c0b689c30fe2 0x1c4c38b80c91292)) (q (w 0x2c3f98935152e 0x165c29687f504ea 0x292213ac0710fde 0x1ff43fa807506ba) (w 0x1fbc03887fb0b9e 0xc2427e80b2854b 0x1fbc03887fb0fe2 0xb6c152859308d2)))) (q (q (q (w 0x1fea12bc257054b 0x11142568383011a 0x31412b846b192a 0x4461528111054a) (w 0x1fcc08885f90f89 0x1fd212bc7ef00ea 0xac3f8831b0d42 0xa9608887c504ae)) (q (w 0x2c3fe89dd0e75 0xac18d82a50ace 0x95e12b81110f8a 0x95e12b82750ff5) (w 0x1f6408884890f89 0x3404088c7f504ae 0x4444b187f884af 0x1adc50887f084eb))) (q (q (w 0x9d600587f304ea 0x119c18d894504ad 0x95c55087c484af 0x81a12bc1110ff2) (w 0xbc37642a58a9a 0x65c17b432d871a 0x329413c829c8663 0xb1c54487cc866b)) (q (w 0xadc2bd86fd11b6 0x10b21aec0b3105a 0x10bc21b80ad1cd6 0x167415b83010726) (w 0x1bf448388c111b6 0x20b41ae88110af6 0x237422c435d8166 0x2cc2be882c86e3)))))) (q (q (q (q (q (w 0xe3e1f18580870b 0x43a1c2c35d0709 0x3365a08c3d019a 0xeb605988f11059) (w 0x4740cbc19705fd 0xacc16587e0823b 0x32c27d81bb0256 0x2ba41d4892f0846)) (q (w 0x2eb43a2882907c2 0x2daa095c0b3105a 0x402159c16702d6 0x4a0c2c18501a2) (w 0x23cc40e43b1829a 0xf061ae80b3105a 0xbf209dc49b0275 0x146c2038405068a))) (q (q (w 0x20a21a2c4e509c6 0x27c21482070412 0x63c0c280090202 0x30a405680c50f9a) (w 0x18943818ab30856 0x2cc416857d0e0a 0x18c465481b08013 0x26ac19a809f0466)) (q (w 0x24401832513be 0x27fc27581a90686 0x2acc4838745163a 0x17bc37d88670e06) (w 0x15f437e867f0e0e 0x942004c0b3105a 0x4061c4844b16ce 0x2aa0c2c0050c11)))) (q (q (q (w 0xe2603b828f16e2 0xe241b581010309 0x198c21581a90326 0xc9438286c30dfa) (w 0x277c04f80cb15aa 0x4062be86fb10ce 0x94417681990465 0x14bc298818d0802)) (q (w 0x404277834309c2 0xc9456a89df013e 0x1bec4338663120e 0x1bf433f87050d86) (w 0x6dc266409f8afa 0x83469c85030646 0x200c334882915ca 0x148441584e5013e))) (q (q (w 0x219c3a280090a3e 0x2cc416857d0df6 0xfe41db87e08013 0x11f4281866d036e) (w 0x2b9403280a3041a 0x1484334882b1052 0x220c55987450a3e 0x15f438385ef0e06)) (q (w 0x27e18b80b3105a 0x6c431883870465 0x6a44d58a5f03b6 0x1d1404f89ff09d6) (w 0x1c1c2f786fd120e 0xa4c059882d0afa 0x26543e6409f862e 0x27fa080c0ad018a))))) (q (q (q (q (w 0x1ab40d48ae50a1a 0xc8c14c81011852 0x9dc13d8803013e 0x1c14312800904f2) (w 0x2cc41688310afa 0x3141668e2e8013 0x27e4e187cd0c82 0x6dc2778ae51389)) (q (w 0x61632080c50352 0x2b941c184e306a1 0x6840db84ef00f2 0x1e6059882d0352) (w 0xc040808c4f06c9 0x63c03c82891b82 0x27c16581850f9a 0x1b0c2f780090fe6))) (q (q (w 0x1c1438389070c4a 0x2cc416857d0dfa 0x61444481588013 0xb1c3f987e10f9a) (w 0x20b400482bd058a 0x24d441740098166 0x15ec37e88db0012 0x36b2004c0b3105a)) (q (w 0x3a3c21b4079818a 0x6243098393085e 0x230446d85990a6a 0x15fc186830f0dfa) (w 0x20b4408874506ba 0x13c204fc0fd0166 0x18540c58223044e 0x10bc21b841d016a)))) (q (q (q (w 0x1d141c988c1120e 0x20b42bf86fd01fa 0x40600488110166 0x230440881491585) (w 0x14bc4c541858dfa 0x1bf448381850202 0x2044059882d0afe 0x6a44f741018012)) (q (w 0xb143f987e11c2a 0x20441808101057a 0x406059882d0012 0x35840c2c84d08c5) (w 0x32ec07581bb03a6 0x1f844148a0f03e2 0x20c415e82c50fe6 0x1c0c44186fd1182))) (q (q (w 0x2cc41688110af6 0xacc1b241a18012 0x91c4734223830e 0x5140a181dd0cba) (w 0x2c1a0a2c3630442 0x6ec5b588e70946 0xc8c15782ad0196 0x1d144538223028a)) (q (w 0x20a4059882d1662 0x63412380ce828b 0xd8c11083f9030e 0xc8c01c88e706ca) (w 0x207465d81690376 0x1d141668829028a 0x516059882d1662 0x14c44e683b312bd))))))) (q (q (q (q (q (q (w 0x5143f9802904f2 0x40441887450cfe 0x1c0c44186fd1182 0x1c1436186fb128e) (w 0x20442bd87070bde 0x68400480b3105a 0xa840c989ee8053 0x62430d8273016e)) (q (w 0x5a43f982650a62 0x2cc41687450646 0x51637d886701fa 0xa7c3f9834702d1) (w 0xba430d8803016e 0x8840c384010312 0x3f43a2814506ca 0x15d437d88670cc6))) (q (q (w 0x273420d8417083a 0x17bc0d0802903e2 0x1bf438286c30e0e 0x404059882d0af6) (w 0x14bc41880091022 0x2044059882d1312 0x2a843e640098012 0x2cc41680090053)) (q (w 0x1dc41348aae8013 0x20b42bf86fb1176 0x20a2080c0090166 0x118c0dd839f09f6) (w 0x128c4b880eb1976 0x1bec44188bb0ee2 0x1f340ac85b10e06 0x40415e82c70fe6)))) (q (q (q (w 0x40600480b3105a 0x2b0a04fc09f0b39 0x20440ac86fd1182 0xc5c1458541015a) (w 0x51616681011006 0x207204fc09f105d 0x16e419181690256 0x26ec04f842b037a)) (q (w 0x236c44188bb128e 0x15fc37e87030df6 0x20b40a2882f06ba 0xa4c07e80090166) (w 0xf601e88288257 0x1f841c283ad096a 0x34841f88c8700f2 0x3f408088031ad2))) (q (q (w 0x20bc1e087f3057a 0x20b4004812b0742 0x12f404f41458166 0xaf400483a1028a) (w 0x2cc416812b0fe6 0x15d420e8328813f 0x2eac12682a2828b 0x2520acc61703ba)) (q (w 0x5240f140958132 0x5643088095016a 0x16dc47c81451476 0x17bc4dd809592a2) (w 0x1bec38388bb10ce 0xaf400488110b06 0xf204cc0b3105a 0x293c37d88bb1376))))) (q (q (q (q (w 0xc5c04c80790fc2 0x4ac3f983a1013e 0x24059882d01fa 0x20b401481011006) (w 0xc28540098166 0x359a001c1cd0332 0x2efc05b40298a9a 0x18e40e7806b048a)) (q (w 0xa744ef82bf0c32 0x219c2f7841f084e 0x1bec38381c10cfe 0x54201ec2770dfa) (w 0x314233810d02ba 0x1ae06587d7016e 0x63c4f88305003d 0x1854023806b0082))) (q (q (w 0x4a415f82dd0c32 0x106420f84270aca 0x9dc4ef81c10cfe 0x219c37e87eb08e6) (w 0x7e38286250df6 0x2022035c0dd1085 0x173c0544099805a 0x2a600c800e813f)) (q (w 0x1cd419c8c4d101d 0x1d400484f90a8a 0x204c65e81bb1252 0xb4c1a382af0196) (w 0x28f44fd800f00e2 0x14b42cc87131292 0x383a059c00f00e2 0x6405940b583e2)))) (q (q (q (w 0x144409382fc8167 0x12243e4410189c6 0x4440741298fba 0x260429b87148257) (w 0x205405987dd0192 0x51600c800f00e2 0x38a0a4c29b001d 0x13940598c8d09c6)) (q (w 0x19a0a8c2d5028a 0x51427280b3059e 0x314c1be406782a2 0x1c4c38b89490d86) (w 0x1b0c626837c8167 0x1c8439281459292 0x2acc351806882a3 0x242548bd10e46))) (q (q (w 0x10fc2cb814901ba 0x2cfc5e887250d86 0x2425485970ba2 0x321c084406981ba) (w 0x19c2cb8a7a8213 0x314c53a8d9a8293 0x1adc35989491176 0x63c0a483cb09b6)) (q (w 0x58c2e88b3f075e 0x165c00480dd00ce 0x138c27280f08293 0x58e5a587de82b3) (w 0x2a20aac46b02a9 0x65c58841498292 0xd1c5f181898346 0x16fc00941978292)))))) (q (q (q (q (q (w 0x7545888b93029a 0x5241a38197056a 0x5241a388e28027 0x27a457381fc832f) (w 0x35620d0c2ff17ea 0x68470f866b06f6 0x3c41bd8c7c8343 0x19c00981970342)) (q (w 0x4e7808149068e 0xd1c5f1818911c5 0x9640eb41898292 0x53c0bb82b5032f) (w 0x53e1a38be71242 0x238c0bb819705fd 0xd1c0a7815b17c6 0x4e0c480130292))) (q (q (w 0x19c2e7858b013d 0x51438b409f8292 0x2484180859d0e26 0x56470f80e30062) (w 0xabc065876909c6 0x5241a3801305a6 0x27e004809f001e 0x5dc02e814d0ec1)) (q (w 0x1da4157809f13d2 0xd1c00982d31252 0x27e21980138292 0x138c12084e509a1) (w 0x4e0338013013e 0x321c1f483e7088d 0x310a033c51b05fa 0x344c643409f8c66)))) (q (q (q (w 0x9a0a2c2fd0a3a 0x27c0a2820d05de 0xb94055817d00ce 0x19e271801309ca) (w 0x5520a2c4650a0d 0x51407c846b072a 0x53e2e7858a8293 0xf641bc83e9088d)) (q (w 0x344c68d806282b3 0x27c17881590a3a 0x4cc053812702f2 0x19c17a84e309ca) (w 0x214422341598026 0xf34689851c8313 0x49c0998159093e 0x4c0bc809f0312))) (q (q (w 0xbd427284e3014e 0x20c10f415980ce 0x5640a788610932 0x29c093809f0312) (w 0x5e427184e50266 0x19e009806705ea 0x18c69c849f0311 0x19c0c482fb00ce)) (q (w 0xfd41f4851c8107 0xbfa041c1890106 0x20c04fc4e3014e 0xbfa041c06709ca) (w 0x20c0a7c4e30266 0x1142041c06709ca 0x124c006840709c6 0x84410680171cee))))) (q (q (q (q (w 0x29c1798026802f 0x20c27284e3041a 0xb940a480aa804f 0x18c271801300fe) (w 0x83401382f902b6 0x52603384e50106 0x173406e80b30b39 0x32c070820f0062)) (q (w 0x14540ff80ab028a 0x2b94031800f0292 0x24108820d02b6 0x13942718083002e) (w 0x19c01382f90602 0x4440a8894e8167 0x5fc2e680dd0026 0x2cc0aa80cb01f2))) (q (q (w 0x5c004801309c6 0xc403384e50106 0x2aa00bc465001e 0x138c013801705ca) (w 0x2cc22c801909ca 0x127a00bc4e509c6 0x83403084e5029e 0x9e0338b230632)) (q (w 0x834013809f1581 0x29a013c4e500ce 0x18c0a28a5d09c6 0x139400b8067004e) (w 0x138c0938a5c804f 0x5c03384e5004e 0x5c0338a5c804f 0x55400c80e88107)))) (q (q (q (w 0x37401380130222 0x20c271812d0c66 0x127a04fc01709ca 0x255400740a79a52) (w 0x3744b880a70932 0x18cc17b809f0602 0x49c099812d0a2e 0x19c272808309c6)) (q (w 0x5e01380170a8a 0x1c7c46d8935001d 0x44406e85bd129e 0x1c400b80750026) (w 0x2e2013c019001e 0x1394145806789c6 0x203c51587c905b6 0x7c401880130222))) (q (q (w 0x64007807100ea 0x25247074083802e 0x20c180859d0e26 0x1c403a81f10062) (w 0x20e00b8019001e 0x27e06b832f0ea5 0x186c15089c3016d 0x109421381e5021e)) (q (w 0x27c296860f0412 0x1cf4009811104ce 0x1c4c32b80830892 0x1c5c36187151566) (w 0x6400780710b3a 0x27e00b80750012 0x634053c1b9040d 0x17bc3a989ab030e)))))))) (q (q (q (q (q (q (w 0xba059c59d0e32 0xa5c0f284fb06da 0x9e413d80b3065e 0x24e4051873d013e) (w 0x14b4104865309d6 0x1c545598713147a 0x4c40981110b3a 0x640078071002e)) (q (w 0x13945208084813f 0x11a42b6854510fe 0x14b404f82b70552 0x4c2ce87151566) (w 0x3c03880270106 0x3b2009c0170032 0x6a41448d8f05b6 0x6400780831272))) (q (q (w 0x12ca009c0130602 0x20841be80178a42 0xe641bb80a48033 0x9e2328145088a) (w 0x20e29680311785 0x27e007808588ca 0x3c03881291025 0x2a40098120814b)) (q (w 0x2a60d682028027 0x2ce1fe8ba70701 0x2de05d81ff004d 0xb8a059c0130165) (w 0x324059800f0a46 0x20841498013005a 0x4c171802c8177 0x35e00780c91b42)))) (q (q (q (w 0x119406b802b0a7d 0x94c00740bb8176 0xa4c05d80b70106 0x1ee1d4807a8177) (w 0x31945a08b691779 0x4c016811104ee 0x1d44da800881c3 0x9dc33782bb1176)) (q (w 0x1f3a074c013005a 0x9bc0748bc10902 0xae4009802d1c56 0x1f3a074c7e30222) (w 0x3b61378bc1118e 0x15143e7819f0e1d 0x238404588c7001e 0x19c433a88db1566))) (q (q (w 0x3a4035850101da 0x4c01685791c56 0x104209408b8fc6 0x1f3c37a82c3031e) (w 0x1f8c0238173059e 0x10632186230116 0x5cc02089c70f9d 0x329a020c0470116)) (q (w 0x86a045c2cf0b9e 0x22c00740e98a9e 0x3b6009802d060e 0x29410e826f15ed) (w 0x1ac076808b001e 0x4c016857901d2 0x3a602381730082 0xb3c045822d0149))))) (q (q (q (q (w 0x235a052c04702e6 0x128c349807501fe 0x2abc39286c309be 0x63c05280dd0a9e) (w 0x4c01680e90f86 0xb3c02381730082 0x3a660488e0814b 0xb2076c02b081d)) (q (w 0x382c34a40f989aa 0x3c0388013005a 0x4862908d5e821f 0x49e0478cbf0011) (w 0x1c94361835f0d0d 0x12a4009802d0b6a 0x1d401241298012 0x120406e81611b36))) (q (q (w 0x967808013074a 0x1c844a480111c1d 0x37425480130dae 0x4c1ac811303e2) (w 0x2d2089c3690012 0x29dc038846908d6 0x2425482db001e 0x386205ac0dd06d2)) (q (w 0x11e2096c53d095a 0x2d8414080050096 0x153c0518a37154a 0x109c20c85b30e7a) (w 0x2d4096875d084a 0x252451e867b1566 0x1d5c390871f0e46 0x2425481130222)))) (q (q (q (w 0x374282802506d2 0x492002c013005a 0x8141754025831a 0xd9c191864b0236) (w 0x128c25585cd040e 0x15cc1c3802509ba 0x23463a85450aa2 0x23d477a86d10a5a)) (q (w 0x194c55986610d86 0x1c4c38a870d0e2e 0x204c39e830711c2 0x2c004800f00e2) (w 0xc9a025c013005a 0x4aa046c813165e 0x2c00482430ab2 0x1402585cf14b6))) (q (q (w 0x7dc34f40b58a0a 0x128c0f0803b0726 0x296c0f8808d016a 0x2c282804b0b9e) (w 0x6aa01dc013000a 0x7b4025c2910eda 0x3145c785cf008e 0xec09e85c508d6)) (q (w 0x1600982db000a 0x21400981ff0095 0x20c007403b801e 0x11146bf84428097) (w 0x165428081b30426 0x1ada01dc03b013e 0xc4508841f0452 0xb6416780b70d52)))))) (q (q (q (q (w 0x4c00580090076 0x38201dc00f000a 0x4c1d2872b1206 0xec2e8408381ba) (w 0x235464c8b5a8077 0xc42ac403b8076 0xee01d804a810b 0x25e46f182e5185d)) (q (w 0x291c36b404b8946 0x4c06e84e30096 0x12e01d80570b9e 0x13947808213004d) (w 0x1401d804b0056 0xee0188082804f 0x374254801301f1 0x11b2025c0750012))) (q (q (w 0x1f22041c59309a6 0x3c03889351822 0x1402580830b9e 0xaa2041c2cf004e) (w 0x27e007810f00e2 0x329427580d1014d 0x1e4413384270412 0x2acc376851f13be)) (q (w 0x1acc2d586530cae 0xc0c18286b70d72 0x173c1f289c30602 0xaa40c7812f00d6) (w 0x204c39e87c91c16 0x44413b80090af2 0x20c04f8013005a 0x17e4013800500ea)))) (q (q (w 0x20c0888277007e 0x1d4009802d0012 0x372002c005004e 0x23c04580278252) (w 0x9a01fc0050192 0x9e002808f0192 0xb43ee80af0f85 0x2c404780090026)) (w 0x112402080bb0192 0xfc08880270166 0x27800a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1121513966301847647),(1,492783703919645825499044041838465598685223),(2,2040043),(3,16980213949),(4,1785946),(5,2089179),(6,13825851550),(7,16913473660),(8,6308978773),(9,2039995),(10,981891931754954907),(11,23690330219),(12,8634040080386593898582),(13,9335047913925221064853),(14,1585308853229387785),(15,4204036224724157930360649981569000087258152964),(16,9298212972023134879828),(17,127244128451356887637205061),(18,351322555665358852),(19,139104932397208),(20,202317388144687),(21,1139547609352544425),(22,16711630906),(23,1787965339641208836),(24,136903559979103),(25,777511577262194832877031866391),(26,8458710684609197477786517288443928),(27,15906250926),(28,140201558532279),(29,76775976987948047041495165),(30,62641938332467560658086419635305201668),(32,136903627440230),(33,128651384258671),(34,1245321),(35,1376393),(36,32705024206645849549620255262709363948130402492420),(37,17047691476),(38,1144017671995867295),(41,111234309981747065913573380),(42,17613853160288775911932482322849480708),(43,140754468823253),(44,8121049124),(45,8120729636),(49,13691617436),(50,1148547110213738655),(51,129203489153173),(52,5152348604197292594298782894497895),(53,17046683768),(54,28790448215),(55,222656339492894),(56,1024085),(57,1116976278525124663),(58,16711901396),(59,117111008805013),(60,117110606209177),(61,572013783632502846),(66,9187442387754003685463),(67,1116994974384062515),(68,7896035226495579611288),(70,119861130461268),(71,139104932937947),(72,918837139931873428),(73,13020446739),(74,520004632062886819282091139540655389523992),(75,1769946541407297557),(76,12483231802),(77,15121510078607703147234091677817913348),(81,196819494035503),(82,136903627563176),(84,23576193511987594215571486),(85,873787398487720084),(88,60480052191273),(92,106663500783765),(93,1148554808472027191),(94,14463967798671241338958),(95,855784546192605334),(96,103366375219353),(97,9298280528218380640409),(100,16712024175),(102,3456788386330035060783271328283228950782746628),(103,23576857594774246886965252),(105,95668787273893),(106,9335115467919631769769),(107,16913473770),(108,199020128329802),(109,10256632915856673923090),(110,17047691390),(111,6491064345585317428149157447843865),(113,873798943896707223),(114,8121049167),(115,104465886863513),(116,68724980146226),(118,9372067503963463155881),(119,572007186294095894),(120,968380584794800279),(122,76472528052456168988524696),(123,959373385875783842),(125,117659959255191),(127,128108004597946),(128,8744815140217403228317),(129,139103053480093),(130,14967029935),(131,8744747601617900372123),(132,1067470223366906040),(136,16711598134),(138,23623065679),(140,1558297154224316442),(142,65894058083342404176658583),(144,1053934681982869598),(145,12581179417758848950276),(147,1585406173767352447),(150,1139547609217966233),(152,126941195979637235634110468),(154,1720444883825385559),(155,71939794188730202729193658),(157,1139532216055324835),(158,136903493099656),(161,1747438439814627332),(163,66526561083412),(169,12684894363),(171,75264266302100899854844056),(177,1657442321891704918),(178,116556756279380),(180,118210252169369),(182,188023401308247),(183,65592084914384825035800735),(184,9297996782744386895935),(186,1769956437951479812),(187,119857237680279),(192,14094456488885305958440),(193,193524247871582),(194,13208868674100882366502),(197,1805985234970443780),(200,10805821596),(215,9408974521601596498029),(216,1315075283132653602),(223,220457316237342),(224,229254281846834),(226,8560118013149324796040),(227,224855362748446),(234,1148518522038804630),(235,95668787273890),(236,100067236438178),(238,213860246470686),(240,16710885463),(242,217708537167902),(243,227054654545955),(245,153387106943006),(251,963872587053187123),(253,128654538793125),(255,15772328085),(256,1441218405373247533),(258,1342130966160039973),(259,215509513912350),(260,202317388111951),(261,631421359829732681397136998572),(266,1067474072261640340),(274,1531362425999163483),(279,1148549312391405783),(280,8560118008201522495624),(281,1751936541212688388),(282,23623065631),(284,17047683198),(286,103364026114156),(287,8634031078687984779413),(289,1148554808405467238),(290,11437233557518980358191),(293,8670929082530800148642),(295,130303403532450),(296,213312570884100),(299,119311307292726),(301,1720444883556589615),(312,11879694508),(313,1787965338231652356),(314,140202095329334),(318,7932928714643132924057),(320,225330175238654026754770034692),(338,1765472084005863454),(349,6511270041899372280465039273943090),(352,544980638848442409),(360,7158160952250988773529),(369,68726859595835),(370,129206912041109),(388,6107619413),(389,140754468831445),(392,37479504587904174327562244),(393,206719461556345),(394,139654889177199),(397,117659958763574),(404,421968579764885573702909716409178833223698),(406,124836237972856040606588932),(408,8043636202882311872663),(409,25636626479),(410,107605835413450544845873187),(411,6896229738623997239903726631813124),(412,140202699579566),(413,210015244214303),(415,225328059175747842285173432324),(416,188022595969094),(417,229252805451826),(418,8670938102376452030651),(420,1153061708313059515),(425,76473708635063635065897055),(426,140201558532283),(432,1687751),(439,25503432806),(440,990910679573176482),(442,11438125272444625674278),(446,1585384726779904086),(453,13577299093038347591684),(455,36573806464479968958545975),(456,23891640397),(460,13691822274),(461,1135009372893061174),(462,112162736734356),(465,70124486759218418283724936),(466,139650460467263),(472,981888633555632283),(475,7464719039345298490370751593783300),(477,9445872505102507081916),(482,136903559790687),(488,7382859870),(489,1139531665695416468),(490,1720571878760570959),(491,193528409030742),(493,8560140527299170836616),(498,34088887443481),(502,131406606549150),(517,136353804124255),(522,1712332),(537,16712024283),(540,837769596450103320),(543,193529751208042),(551,1585384730806411348),(556,990910679573086370),(557,1148539415243096220),(574,1148521271623278765),(575,1585395721896280158),(577,92369178116190),(580,6912548889),(582,846771849044107412),(590,100616656674964),(603,684607623748436062),(609,7382859801),(611,1053944579600760895),(613,9187455946931867320406),(615,1724930340436983834),(617,1153061708111732919),(635,995414279200456852),(644,77682892686577302802784439),(647,50033617985561),(649,12618536809102876229672),(652,572017631923200022),(660,1135043461243666541),(661,7932973751190169125026),(672,117110606323865),(682,25636626511),(684,56631157809239),(685,77077581118445759212314760),(708,6912958551),(710,96722699402085137442635832),(720,1720475121737195579),(733,1720444884026638395),(756,572015983461122086),(758,628940945467460929470976032920),(759,3547457),(760,1053934679902486634),(762,3252489),(764,6107602969),(773,1657441222380060756),(779,3186967),(782,1139539913106489500),(784,210015244607575),(786,3514649),(791,28723265586),(793,140203773485214),(795,202317522362413),(797,3252519),(798,139654889406488),(799,463918595878453270),(800,117110270623897),(804,3186987),(806,101167352053910),(809,3449189),(812,7932973754488771240105),(813,9372080964728391524414),(816,3383611),(817,3416379),(819,563009331009085466),(820,139104060407995),(829,3416411),(830,3514715),(831,27985068082),(834,1117013668229980356),(838,3219787),(845,3449173),(854,104466155413652),(862,9408812373322172489902),(864,139654889685050),(865,3514721),(867,1144052856032034879),(871,572017632728301606),(876,3416427),(878,7248093209),(888,9298276010319128944743),(900,101166345371796),(901,122608030015637),(903,1148557009912447198),(909,9334912792741924946078),(918,12617973923),(920,1486237360290619461),(922,1148548761762881719),(923,12819243180),(941,8191322751511396016295),(950,138552223965370),(952,210015244501051),(954,1657417032050507800),(958,1657453315934363672),(968,11437260581316170539046),(970,210563859538007),(980,202317388046415),(1059,12617809977),(1060,100066833408057),(1063,66525956866098),(1072,139104127639708),(1073,227056533954630),(1075,3383607),(1078,103366643802266),(1079,196819762864166),(1083,93695551328666912121307177),(1089,3481959),(1094,140754468577483),(1098,199018987479082),(1103,186923084324869),(1105,572013783833788466),(1109,28186763351),(1111,8120631301),(1112,196819964190799),(1115,25300942889),(1117,3383679),(1118,3137913),(1120,3416405),(1122,7248502869),(1125,572023680512278584),(1127,118761684983831),(1128,210015244476478),(1129,210021687222334),(1130,1153058408234655928),(1133,3416445),(1136,25502392379),(1141,139100973129882),(1148,210015244378174),(1149,66524614565913),(1151,3449209),(1155,3416421),(1156,5),(1157,140754200232119),(1160,8120942648),(1165,69827109437531),(1167,210015244443710),(1169,196821105041446),(1171,196821105041478),(1178,3113085),(1185,1540300898462031959),(1187,3383639),(1188,3449175),(1191,210015244501047),(1198,1720477324451766382),(1199,66526158405700),(1200,3481929),(1202,69827109306430),(1204,8121049156),(1210,7248453714),(1211,8389599292),(1212,119861129764959),(1222,1024121),(1226,1261038683667218452),(1227,23623090201),(1233,8121073772),(1237,1441185969377484837),(1240,23891632196),(1241,38387453335714659312222246),(1245,25636626463),(1249,2883609),(1253,3088409),(1254,2883613),(1258,117110606168217),(1260,1612358492768493606),(1265,24696946729),(1268,8633932013241286017178),(1270,25703579684),(1273,8121057316),(1275,11806488197316097802265),(1276,210015244476475),(1280,8120868946),(1286,210015244607582),(1288,23623065687),(1290,23891632164),(1292,140754468823260),(1293,27985420396),(1294,71939794188730202393526444),(1298,140754200363191),(1304,8120942617),(1308,3014701),(1310,3449191),(1313,1612349146650828841),(1314,8120631321),(1320,94569275646117),(1321,1053942376886517823),(1325,140754200223897),(1327,9150544430646875717796),(1332,196819762864198),(1342,8389599288),(1351,23892369516),(1356,8389484647),(1358,23892107332),(1359,23892369573),(1360,991257),(1364,495452590168531026),(1365,66526561099832),(1367,210015244632123),(1368,180326819881028),(1369,3481969),(1371,8523702366),(1373,101167352037439),(1378,24698019948),(1379,140754468315284),(1383,11073658962),(1384,22817759317),(1393,193519885606944),(1394,139103053717676),(1398,1153060608599883932),(1399,15906717853),(1400,11585127268431583174682),(1410,1720444883825385563),(1413,1053964920901877919),(1417,128657088421972),(1419,1058450378654703791),(1420,28521840648),(1421,8120844338),(1423,140754602672223),(1426,819742003801809045),(1427,66526158405709),(1430,1540282755714834454),(1432,186922681647181),(1440,11437553315291949621270),(1441,176480139853883),(1444,1053925883809447993),(1445,24696963113),(1447,968378385838825625),(1448,1441218405373280297),(1450,999917329071923353),(1456,24696963149),(1459,23623090205),(1470,23623360591),(1471,1139528917520294041),(1472,1540282755445907475),(1475,846835010684043062270151082008),(1483,12765570287405265018909),(1486,24696963117),(1489,2810185),(1492,990910129816936596),(1495,202317522116677),(1501,1663173),(1502,93699647064366906251853880),(1505,8389492830),(1507,210015244607550),(1514,1558297154224300058),(1526,8744810636617775857818),(1527,66527701696560),(1532,11073953900),(1535,3800421137436423536662),(1536,463918595878207510),(1537,117110606332057),(1542,68726725263385),(1543,12685025454),(1552,1747420847360221218),(1556,139100771614868),(1558,186922681647171),(1562,1441185969377509405),(1574,188022595969046),(1578,23891304484),(1579,1720444883825385534),(1580,1148536114761744543),(1584,1941701),(1591,9150639005131887558712),(1596,14757656484240582467602),(1603,13691756731),(1608,139100973129898),(1610,120960776315033),(1611,4464575988282216144927),(1614,1671365),(1617,1720571878760570927),(1618,195720317820963),(1620,8121057321),(1621,855785096552456355),(1622,27985281092),(1624,11476992165),(1625,92919739654292),(1626,117109331099801),(1627,210015244574799),(1629,118209782268057),(1630,1148520721666203814),(1631,23623360603),(1632,11437553315291949621286),(1642,1153061708111732943),(1645,1441220604195168281),(1655,8120918101),(1656,963877533245440151),(1662,5704925234),(1670,1053959967461785685),(1672,1135028614817333413),(1673,130306423758996),(1680,118211795779737),(1687,103366442426531),(1688,175926021529625),(1689,128657222639702),(1690,100065759666233),(1692,1139539911093215405),(1695,544985588395606036),(1696,9408807858725817925782),(1697,1148519072331587750),(1699,104465886994601),(1700,1148556460089393342),(1713,981888635099136155),(1716,120960709206169),(1718,102815747006615),(1719,59380809392215),(1725,116558635663509),(1731,117656267833439),(1732,1144052858179518559),(1734,1720503712730832990),(1739,1612347497383387177),(1741,210021083242558),(1744,16913350765),(1750,103365435662484),(1751,1135035757481656431),(1759,139654890193016),(1761,14832402589),(1764,57732997076640522871013512),(1765,1135024768069632083),(1772,15704514671),(1775,1053944575909773375),(1776,1135009369202589759),(1782,1148556460089524414),(1785,1720503712999268446),(1786,9408902456310104449197),(1790,9150404808061968646292),(1793,139104060408012),(1795,229253677801527),(1802,103366375317668),(1815,101166345396372),(1821,1134990677303566430),(1841,210022425419838),(1842,92369178271801),(1854,1477325817876119576),(1855,102816686645417),(1858,954852741670437013),(1863,10182985580287610781717),(1885,7382851669),(1886,1153061708312797359),(1898,16040935583),(1899,103366375350441),(1903,112162871017627),(1909,139100503253161),(1912,128653061865505),(1914,68726389440559),(1923,6912925781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2464545 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x44405d81e10ab1 0x21201fc00b0012 0x20e013800f0892 0x2943ef84890f95) (w 0x14010803f0106 0x2c004801300e2 0x120a01fc027001e 0xfc020c041078a)) (q (w 0x28942f680fe807f 0x8401d82cf00d2 0x4c0078071000a 0x104013803f0ba2) (w 0x70c66d87c28077 0xe9413b89b30576 0x235448582b70222 0x1744020803b08ca))) (q (q (w 0x324010803f01ba 0x1c40028013005a 0x22010c027001e 0x107c55440278016) (w 0x324265403b83c2 0x78401d84b6807f 0x11b4185851f007e 0x2416c85cf0b26)) (q (w 0x1401080c90016 0x1b844cb877c8077 0xc46d08a1b0d6a 0xc6002803b001e) (w 0x44bc808f001d 0x644a181828003 0x252406484330012 0x37cc39286c30e42)))) (q (q (q (w 0x4c06e80210002 0x12a000c0050062 0x14841e8401981da 0x440044031902a) (w 0x1406484330062 0x1c6c56781568023 0x2c7c1dd8ed504c6 0x106400785cf0e1e)) (q (w 0xb64000801900e2 0x10cc00480110946 0x270a008c021000a 0x4440a87c9002e) (w 0xb8a008c0050192 0x44015800f035e 0xb6400080c90032 0x14009802d0042))) (q (q (w 0x11c09680c28003 0x3e000813d08d6 0x296c0468f071a19 0x400285cf0486) (w 0x49a000c00f00ea 0x12a42dd87250d86 0x4c016800101ba 0x1d400480d70192)) (q (w 0x11e2000c005001e 0x3af419c4005867e 0x411c400f8b8e 0x2dfc6438d108023) (w 0x34841f88079196a 0xf0c1df809a8027 0x46f640178142 0xbdc1d882fe8033))))) (q (q (q (q (w 0x1740bb40219ada 0x75a015c9e9042e 0xb61a382b5034a 0xb41a382cb055d) (w 0x27a40158330805b 0xac0d380208057 0x861a3802d0016 0x47412e81050e69)) (q (w 0x840058081068e 0x14a460687d28057 0x1cd407584a31082 0xd1c08e802b04ba) (w 0x4010800b0102 0xb453e8e3a805b 0xadc251802b01d6 0x96412e8cbd0e6a))) (q (q (w 0x2041a3800b023a 0x53400a402b8042 0x96417b82ff09ce 0x1f401582b503aa) (w 0x861a3800b0042 0x1fe2015c0010ba9 0xb60008d3500e6 0x3152018c3a9071d)) (q (w 0xee3248233040a 0x2c5a009c0131ad1 0x308201fc3390b86 0x70443b84270466) (w 0x1d6c2e640418cfe 0x5e46b1404b8672 0xb9405582af0516 0x2c16584e301e2)))) (q (q (q (w 0x13dc22c400b89ca 0x19f423b406980ee 0x107c04e8b810c5e 0x427f4071965a) (w 0x1d6000883480e7 0x205a03cc0010fa5 0x423840838002 0x22e0008822810b)) (q (w 0x2102046c00108dd 0x43fc408f8002 0x27e000883a8137 0x1d42052c0010ba5) (w 0x43f340a78002 0x2ce00082de815f 0x31ba05ac00114bd 0x46df40b78002))) (q (q (w 0x30e00086848177 0x1bc2064c0011a91 0x404340d18002 0x35e0008dfc810f) (w 0x102a06ec00106a5 0x31c10a40018002 0x15742af81ea81c3 0x1bec4a38863170e)) (q (w 0x22076c57b0752 0x22bc05340f9890a 0x43e5a4809e81ff 0x242088c2cb0389) (w 0xb3413e409180c2 0x46e32d808e8227 0xeda027c04f00a5 0x130400440538572)))))) (q (q (q (q (q (w 0x4962628008823b 0x22093c4950011 0x12440044129879e 0x4b624b80088257) (w 0x22097c4870011 0x11cc09c40098916 0x4e623983d88267 0x5209ec47307b9)) (q (w 0x1841e9401588e6 0x526087858c828b 0x13a0a7c2cb0495 0x97c0b4404f80a2) (w 0xae405740519976 0x13820a8c8490136 0x2ebc00e4155804a 0x2e745a583b9076a))) (q (q (w 0x63c5d78e7c803b 0x7942fa84e1004a 0x741d384d90956 0x765a5857104d6) (w 0xa740e489ab0081 0x13b44e682508083 0xa740e482330082 0x1b0c37d8867120e)) (q (w 0x70438385ef0e0a 0x15f437e867f084e 0x5560aa8bee8083 0x6341c581750549) (w 0x15b20abc5270a4a 0x4c65b381310a96 0x12320acc521013d 0x4dc10581130172)))) (q (q (q (w 0x118c22f8405010a 0x1cd427284e301e2 0x2e619c85cd0072 0xabc16584e503ad) (w 0x18cc2e08c5901e6 0x82a05cc4d30172 0x1704202813300ba 0x118c0bc8039068e)) (q (w 0xb9407880ab017e 0x134c05c84e309ca 0x1f9202ec339004e 0x2e629087d111f6) (w 0x2fe2e6832302b2 0x43a089c5211de1 0x2b9411f410f8a42 0xa2c08181b3036e))) (q (q (w 0x40e16585af1c2a 0x139c1bf80850d79 0x214742849c810b 0x12c1bb84e6810b) (w 0xf6c1188111088e 0x303c0428073008a 0xb2c08185a7063e 0x3c28f805d017e)) (q (w 0x33bc589400f8672 0x9c0078b550097 0x147c02e81590672 0x10340758462801f) (w 0x12e0258158810b 0x1b0c05fc11309c1 0xc7408183130e0a 0x522081c1590a3e))))) (q (q (q (q (w 0xc4c38385ef0a42 0xe5c21e84e7093a 0x380c2d783f70602 0x12c22e810315ca) (w 0x10342018409010a 0x1740ac800f0ad2 0x3e19c851f004e 0x12e6d0802b09a5)) (q (w 0xa0c055400f801e 0x17c1f481330b5e 0x964648851d0272 0x138c078852b056a) (w 0x204013856309ca 0x17e1a68d4700fa 0x173425180510241 0x12c02f834d1a8e))) (q (q (w 0x22dc3f240858a3e 0xadc0ac85210afa 0x2142a282611a86 0xd346a3804b00be) (w 0x12007c51f001e 0xeac0f38b9700aa 0x19fc4198807013a 0x107c29085310a5e)) (q (w 0xd04626867b094a 0xe41a383f9128e 0x31340658909055e 0x9c37e86fb128e) (w 0x564166857b000b 0x56408785848073 0x2b8c1d580488097 0x44c41987d102ce)))) (q (q (q (w 0x1484298852f0172 0xb2c62683411212 0x1444189470d86 0x12c38186fb0e0a) (w 0x56469984a50072 0x33f2002c00f004e 0x61c0674039810e 0xc5c2a04049831a)) (q (w 0x10c3ca81348097 0x22042c09f00ea 0x4ca04ec0f90e16 0x47400640b982f6) (w 0xb2c65840cf824a 0x23ac6bd828b051e 0x132081c3171922 0x7ea026c07d03f6))) (q (q (w 0x16d2087c2fd10da 0x44e2ba84a9099e 0x2f0a054c2490151 0x1b3a08ec08f0002) (w 0x48619e855f0396 0x3de27284e301ed 0x20a092cd2f00ed 0xfa409e413593e6)) (q (w 0x4bc4468ede826f 0x16a42d6823b01f2 0x4ac2d880a511a6 0x2fc275412f91a2) (w 0x1bf448387050d86 0x151c26140bf8b0a 0x27c0ac807500f2 0x742a3843e8273))))))) (q (q (q (q (q (q (w 0x1c1448486c31566 0x4f62c2870312c2 0x9c09e89691065 0x5262a888b0827b) (w 0x2aa0adc3171805 0x111c1cb828d0366 0x1c5788499022e 0x2942d641618602)) (q (w 0x5842468ae502cf 0x253c38f86630132 0x3142bd809b0002 0xb40ad815116fe) (w 0xc6a0b0c5b1056e 0x2594000c001057a 0x5820b9c5b1074a 0x22c04c85a1117a))) (q (q (w 0xb40ad815116fe 0xadc0ad8173056e 0x586016815116fe 0x2dfc15e82750ff9) (w 0x9a0bac02d02a2 0xc7424641779422 0xb415b8c0282f3 0xba4036866482ff)) (q (w 0xa540b0806b004e 0x26c04580870132 0x45c1808b7f02b6 0xadc14681b30156) (w 0x5fc00383970196 0x3140bc8ae5088e 0x5d2036c02d02a2 0x2dfc15b815b02e6)))) (q (q (q (w 0x5da0b9c02d02a2 0x9c59689490d6e 0x5445bf808b0002 0x60b9806d005a) (w 0x58407780fb0011 0x1b4192800100d6 0x5cc04d808b0132 0x5e457284471776)) (q (w 0x3140a88b7f02b6 0x212000c2b7005a 0x5ec1f68105143a 0x2eec1f9800901f2) (w 0x5142238317000e 0x112403582b70516 0x41c334402d8256 0x2eec04e80091cfe))) (q (q (w 0x314095808d0186 0x31403c82c3015e 0x2622482b7005a 0x52c00d861d0085) (w 0xc5c17c828b0512 0x3bc191832b0132 0x1ac15b80090a32 0x5bc09980aa805b)) (q (w 0x2bc24e865901e2 0x111c03c83970586 0xc7c5728ba90886 0xa2c11b8317000e) (w 0xd5a036c2b7051a 0xac40f7817d04aa 0xd5a042c1d11956 0x27a077c2ab1b92))))) (q (q (q (q (w 0x6ec03a85e909c6 0x3cc07782ad020b 0xac2077c0af00d6 0x21403b80ef020a) (w 0x1ac15b82870952 0x31403c82c3015e 0x37ca077c00100da 0x6a40ac84a913da)) (q (w 0xadc07782890c3a 0x1ac000806d018e 0x3ce026801481df 0xa2430e812517da) (w 0x3bc18b80d50e5a 0xb0c0578eeb15ca 0x31c0628079008a 0x35600082b700da))) (q (q (w 0x274042812900ed 0x74c0674085850e 0xe5c07880f90562 0x214223849d1776) (w 0x1140b38317000e 0x4ac00082b716fe 0xb0c0758078810b 0x35404280af0c9a)) (q (w 0x415b802d0116 0x77c58c86a6805b 0x107c1d48bff08a6 0x314036808b00ea) (w 0x9c00082c300f2 0x2260e8808881df 0x5f4678808d08b1 0x3bac57282b1055a)))) (q (q (q (w 0x3e615b80010112 0x3e40dd8c0100e9 0x2bc013808b083e 0x138c09c40f981de) (w 0x1b4039855b00ee 0x9c15b804501f2 0x401680ef015e 0xe0c20f863e81f3)) (q (w 0x2dfc223808b00ea 0x3bac57280f9018a 0xb401380ef015e 0xc5c04e402d8002) (w 0x2204ec5ad111a 0x1ee035807500f6 0x1ec04580d50109 0xb0c057806b0656))) (q (q (w 0x11403981f880f7 0x32c1578737010b 0xb0c057802d1dd6 0xa1c15b800100f2) (w 0xabc1bf850881ab 0xfac1f781670b5a 0x32c06a81250b5e 0x2bc7758ae5005a)) (q (w 0xadc00080790586 0x9c036808c81ab 0x110c18b809900f6 0x3bac57280d50516) (w 0x403c82c3015e 0x31c145406d856e 0x3bac036800700c6 0xadc03c82c3015e)))))) (q (q (q (q (q (w 0x9c004406d8002 0x2ac06d815d0266 0x197c1cb86170126 0x76c0d982c9088e) (w 0x3f401680cb0526 0x22c18f80070096 0x190411b8ae51752 0x1b406280010a82)) (q (w 0x2452882b08013 0x1b43208541046e 0x415b802d0196 0x18c0db8e648013) (w 0x15041458289018e 0x2400082b7000e 0x7d40e98c0e805b 0x12e0228073010a))) (q (q (w 0x190406282b71c5d 0x7a416840638002 0x38c05581530216 0x18c0d98447072e) (w 0xadc32080c50a82 0x18e01684990002 0x1264046808906e1 0x344c143804a80db)) (q (w 0x39940b380a50b52 0xadc000800900c6 0x350203dc02d0932 0x2c11884e70556) (w 0x4441a3834f069a 0x11403d82b700e6 0x240318e650002 0x9c45fc80848017)))) (q (q (q (w 0x184007800b1a8e 0x240318e6500f6 0x1b401682b70002 0x2401680631cca) (w 0xf92000c2b70002 0x35bc03a40098602 0x27c09c8d690116 0x365c03a400b82b2)) (q (w 0x26c2b986e3147a 0x3140bc80af04de 0x27c0058ae50272 0x6cc080402d82b2) (w 0x42406380b3073a 0xc5c334861d0a72 0x31c630844680c3 0x24031c61d0b5e))) (q (q (w 0x26404d832500f2 0x1472004c02d00c2 0x834319800d068a 0xa3a030c06508fa) (w 0x2bc0db84e305ca 0x270c35f85ef1a62 0x22c0308099064a 0x26c01380790a1e)) (q (w 0x2457285a70b46 0x260168057014a 0x1d40b68ba31561 0x22c01384470706) (w 0x1af2030c0c51752 0x2eec1cc83771bea 0x1d2036cd2108ce 0x1b403dc08b0b12))))) (q (q (q (q (w 0x2b9424c85a3004e 0x15c052800900c2 0x1b7403c4009805a 0xc7476b8541015e) (w 0x240ac800b15ca 0x16bc070861c8017 0x2bc2448074805b 0x138c0168ae51dae)) (q (w 0x24005854100f2 0x17602f805c805b 0x2eec4fb80dd1685 0x138c172844700f2) (w 0x111a02fc06b1ad2 0x1c843298061953e 0x1e432080c5123e 0x247c39385ef13ee))) (q (q (w 0x1ac195805f0116 0x17403d405f8132 0x169c2d2805f004e 0x15c0168301062e) (w 0x2600080090016 0x4bc2548ab71bbd 0x161437d88bb0017 0x30a016c0090002)) (q (w 0x1bf4483851f151e 0x16bc00480010b0a 0x7cc0d281d880bf 0x542734037806e) (w 0xa140d983a280d7 0x1cb41274037806e 0x1bf203dc0b3016a 0x30a042c585195a)))) (q (q (q (w 0x21604280898706 0x118a059cc610185 0x20403e8361164a 0x128c03d8045006e) (w 0x35a422380731222 0xdc1c180be806f 0x24000805f1ad2 0x2fe470a40378b5e)) (q (w 0xa9c56285cc808b 0x29a465487e280bf 0x1cb4127828880e7 0x1cc1cf846300be) (w 0x2acc25180450be2 0x147c2c287031106 0x118c1cf8072808b 0x220c23f8ab300be))) (q (q (w 0x161438286c30e06 0x60a02fc0090002 0x115c15a81bb10de 0x3854144805f0b86) (w 0x11423f89f30352 0x1b0c0598c610882 0x161438187051106 0x16bc28f80370a82)) (q (w 0x2400081670b5a 0x1160528056806f 0x209a01bc063006d 0x35a02fc4a50952) (w 0x3632031c28f036e 0x161437d88bb0952 0x2401b812b0022 0x6d403140738002)))))))) (q (q (q (q (q (q (q (w 0x79c63c4063851e 0xefc00b813f0316 0x213c038847508ee 0x107c6268ef102be) (w 0xa4c02f837d09b6 0x1bec4a386fd0cf6 0x161438289090d86 0x4200bc0010012)) (q (w 0xb601b812b005a 0x2c2c153801505f1 0xa241bf845d08c2 0x4ac09d801b00ee) (w 0x5c016843b0936 0x2b9403982190256 0x1b0c65f4017806e 0x129c06f401b8e0a))) (q (q (w 0x1f5c4068a310956 0x1bec45d81810036 0x1c1c2f787050c4a 0x244026806a8037) (w 0x2340da84490036 0x4ac00b8445051e 0x3b5c2c282930936 0xdc0048ae500e6)) (q (w 0xdc24c8c9d0002 0x209c02f8118802f 0x1ab408b832311a2 0x107c160401b8122) (w 0x1ff4413880d0fd6 0x22ec00d83a511a2 0x161437e86fb0cf6 0xe7407980908037)))) (q (q (q (w 0x7c0c9805a805b 0x1d643fe880d06ea 0x1bec45d886711a2 0xe64016857d074a) (w 0x5e400d8d210706 0x400b80c50a82 0x126c572812b0012 0xf5a00bc0370932)) (q (w 0x1b0c09584d9094a 0x401b85850e0a 0x270c3e7401b8012 0x3d41cf843f14d2) (w 0x1c1436187031106 0x10ec00480010b0a 0x265200fc01b006e 0x2acc3ba8a31119e))) (q (q (w 0x161438286250e06 0x6c00f80051dae 0x5c57280ad0876 0x6e0048001006e) (w 0x7e01b806315c9 0x1411e402d8036 0x5c004801b005a 0xd0450a88208037)) (q (w 0x5409b8411073e 0xd541a585c10b86 0x2443568ac70352 0x28445de402d873a) (w 0x251c361802d009b 0x1bec382890710ce 0x2400085850dfa 0x126420a849b0256))))) (q (q (q (q (w 0x31457281790a82 0x5e01b80170036 0xddc22e84a31221 0x5c69084670732) (w 0x126400480010036 0x1fc1b04017806e 0x6e05c813308c6 0x5a016c045002d)) (q (w 0x1a200fc01f03fe 0x7c02e84e3011a 0xdc572853b09ca 0x11ea00fc02d002e) (w 0xca40b140458aea 0x11426c84a50956 0x43404983bd04ae 0x3ec00a851d07f2))) (q (q (w 0x18cc0068323022e 0x34e423e80910322 0x139424d812b00ca 0x5e4023854101fa) (w 0x2acc37e867b018a 0x1b0c37d88670e06 0x126403685850e0a 0x5c00480010a76)) (q (w 0x7c4ea822b005a 0x4ac026803715ca 0x219c06281790a82 0x161438286c30df6) (w 0x14ec24c801f00da 0xdc016801715ca 0x102006c0090002 0x66401d4015864a)))) (q (q (q (w 0x940a487ce802f 0x220c1b18365031e 0x242438385ef0e06 0x10e200fc3df0b0a) (w 0xc04003801f148a 0x3418b80010012 0x274689830a803f 0x1bec45d800b0932)) (q (w 0x44052858500ae 0x1c18b80090002 0x6c055400b801a 0x139427182e501e2) (w 0x21200dc31f062e 0x2341b884e5000a 0x1c24c80090002 0xb6006801f0016))) (q (q (w 0x193406589950ee9 0x2b414382830096 0x189409e8383088e 0x15fc38187051566) (w 0x9c016800f0036 0x24000801f0016 0x6e00680070932 0x201c07281570261)) (q (w 0x2c6a00fc1870e72 0x107c64a825704ee 0xf7c252801f004e 0x1c0c55988ff004e) (w 0x17bc1b287050d86 0x9200fc5850e0e 0x7c3a0882101ca 0x17bc1ef836306ca)))))) (q (q (q (q (q (w 0x7e6b485850e0e 0x7c26380891361 0x35a42c286fd120e 0x2a746598512803f) (w 0x241c06280c30706 0x251c252841f0dfa 0x9c6b485850df6 0x161438385ef16a2)) (q (w 0x1c24c801b0016 0x400683010012 0x50c08f8016804b 0x91413682e905ce) (w 0x20040fb818d0f22 0xd9401287410fe2 0x241c01383df06c6 0x1bec43386fd0cc6))) (q (q (w 0x35a42c287070bde 0x6c005801f0a0a 0xc0418b80070932 0x5e0008009001a) (w 0x200200fcaab004d 0x5c00f87f1064a 0x6c0058d69062e 0x400680070932)) (q (w 0x184320400b8012 0x161437e89070016 0x1c24c801b018a 0x60008009001a) (w 0xe42004c0a91129 0x124270400b8a5e 0x154c0058149001b 0x35ec5f6400b803a)))) (q (q (q (w 0x5ac00440179d0a 0x28345e385490f52 0x6e0b481028013 0x5a00ec4191661) (w 0xc5c614828905ae 0xc8c00d8a52802f 0xfec23a401b8002 0x1cc406c401f8976)) (q (w 0x2abc25480b7004b 0x81c3468549141a 0x1f1a016c9bb0666 0x257419182c702d2) (w 0x15245e3802d155e 0x3294004402d8aaa 0x18846c38d3309f2 0x1b6448388cb0c6e))) (q (q (w 0x1c0c4418ab30dfa 0x376437d88bb155e 0xde45588208013 0x24699835b0add) (w 0x376401b85b70c42 0x22ec3818ab311fe 0x26c2004c0110df6 0x1a3436c8907004a)) (q (w 0x26ec1998555040e 0x9637d88bb0dfa 0x246c012801b1cc5 0x376400486fb1176) (w 0xb4403401b8022 0x376455780090036 0x22ec37e86d90022 0x20a004c57b0df6))))) (q (q (q (q (w 0x27c02180011d76 0x2bb2004c0090022 0x28640968127000e 0x2f5404b80bc800f) (w 0x26ec4fc84a9028e 0x15ec37e867b000e 0x1c1445d86c316fa 0x246a00dc57b0df6)) (q (w 0x4003801b02ca 0x6e00480a50022 0x6c008854f00e9 0x442548006804b) (w 0x1a016c009014a 0x152003c009014a 0x66c00f814106e6 0x10d423a8b61009e))) (q (q (w 0x19ec5598923124e 0x194c34d8a3d0046 0x1c7c39181130142 0x10642da88a30e42) (w 0x1414008802d000e 0x404180a70012 0x1e00d8075004a 0x32ec07581bb0309)) (q (w 0x2402880ce8013 0x15d4616802e8037 0x6341828364803f 0x2c9c4e58e8e8047) (w 0x230407f83370286 0x774308857f0dfa 0x2bbc00b860a804b 0x55200bc0011626)))) (q (q (q (w 0x19a46e1845b07be 0x2c4c39e8007002e 0xf200bc001057a 0x9dc020833500a6) (w 0x6a400b87ff064a 0x1640728029057a 0x1cf440a8b130fde 0x1c0c55986fd120e)) (q (w 0x1c1436186fb10ce 0x9c2bd87070bde 0x34fa00bc001000e 0xc5c6148847015a) (w 0x9c00b80590352 0x8d40f2402d800e 0x39419680298052 0x14844d8802d0fda))) (q (q (w 0x1c0c55989070df6 0x227c20c87050d86 0x15ec37e88c1002e 0x19fa016c007004e) (w 0x11ec1e3868f003e 0x30a41c6810f022e 0xc5c056895f022a 0xb43fb8807028e)) (q (w 0x106438286c30cf6 0x230400b889f003a 0x1c013857b0dfa 0x9fc1398028803b) (w 0xe3408a85211636 0x1fda00fc41912be 0x740f3801f1c0e 0x230400b8419113e))))))) (q (q (q (q (q (q (w 0x1bec3818ab30dfa 0x9c2bd87050d86 0x33bc0134017800e 0x268a00fc007003b) (w 0x1440a88130a8e 0x5c0008007003a 0x1b0c2278026800b 0x6c200bc57b0e0a)) (q (w 0x3200ec135066a 0x774318801d0a5e 0x80426c80530956 0x173419188130146) (w 0x1943198349007e 0x241c15e873d062e 0x1c0c4418ab30dfa 0x1c1c2f786fb10ce))) (q (q (w 0x1c143618027022a 0x400380050af6 0x1c00087ef002e 0x54409400d803e) (w 0x1fbc3ff82bd04ee 0x400f80270e7a 0x1f22006c00d000e 0x169443080c11396)) (q (w 0x1b0c22784d300ba 0x9c000857b0e0a 0x7c0068007000a 0x20c184808a800b) (w 0x1400380270002 0xa240d98066801b 0x5616b83171b5a 0x1c01381591189)))) (q (q (q (w 0x5e00280010106 0x20c00a85f900f1 0x5c00280270002 0x48c0584015800e) (w 0x2bc20c8ad112ea 0x404180a7002a 0x1403a809b004e 0x20c20c8039000e)) (q (w 0x1c0138001000a 0x3c4628026802b 0x40028083002a 0x32ea000c00d000e) (w 0x2592002c05101a6 0x2762003c4bf192e 0x20f46d78b050006 0x79431d81c70d22))) (q (q (w 0xe000883707aa 0x1fa2006c0011015 0x4190400f8002 0x5e0008824802b) (w 0x20da00ec0011089 0x440c401f8002 0xb600087d48053 0x23a015c0010055)) (q (w 0x43fd402f8002 0xe60008754806f 0x378201dc0010ed9 0x40b8403d8002) (w 0x1060008da0807f 0x3622021c0010175 0x41b740458002 0x12600080c8808f))))) (q (q (q (q (w 0x372a025c0010735 0x4363404d8002 0x146000811a809f 0x18f2029c00101a1) (w 0x418a40558002 0x1660008d1080af 0x6202ec0010449 0x401040198002)) (q (w 0x17e00086c08043 0x122000c0010239 0x33541a48355045e 0x7c00380ec8093) (w 0x122003c045002e 0x53400a40498056 0x3dc078814f0156 0xb2c27184e505ca))) (q (q (w 0x236c470805e802b 0x1902030c57d0dfa 0x540014005800a 0x1bf436c829303b6) (w 0x22ec19d87031106 0x74006857d0df6 0x144e5802c8007 0x220c45d8ca30006)) (q (w 0x742be87030df6 0x16a001c061003e 0x18b41a18033040a 0x6fc01a80cd0c9e) (w 0xcec6608b4100de 0x219c46888f918ae 0x1bf437d86631176 0xfc13b81210afa)))) (q (q (q (w 0x7c006801d006e 0x112400180610072 0x8c10080248007 0x96c19d8cb7007a) (w 0x1bec38388bb0bde 0x3400e80290af6 0xe0018061003e 0x1bec45d80450ee1)) (q (w 0x184006801d0afa 0x28e400540038006 0x2acc4b088830d86 0x1bf43818705120e) (w 0xe400180270afa 0x3a001ca7d003e 0x12c4bb4005858a 0xda005c003057a))) (q (q (w 0x2e005800d857a 0x2402340158006 0x220c45d84a31b36 0x1c0c37d896511b6) (w 0x442bd832b0dfa 0x152004c01500be 0x260018009058e 0xec02c8c9d0185)) (q (w 0x4632085410026 0x230446d893500b9 0x4400ac57b0dfa 0xc0058009004e) (w 0xc4c680048013 0xb1c01640098012 0xe4c680090006 0x26003801b003d)))))) (q (q (q (q (w 0x32ec00b8abb123d 0xb343208709033a 0x15f437d88bb003a 0x22002c0c5000a) (w 0x26149801d01fa 0x240278095006d 0x7407e805d1376 0x2601488671176)) (q (w 0xd1c07386330031 0x4c003400b8042 0x263400e829301fa 0x1c2728708800f) (w 0xc16680c50016 0x7c19180508023 0x9c166898d169e 0x640268a008033))) (q (q (w 0x263402080110052 0x6e67780288033 0x440148cef0031 0x268a008c98d0082) (w 0x66013898d00ae 0x164c680070009 0x12003c0110031 0x1c00a80030016)) (q (w 0x23040098008800b 0x1c1c2f787031106 0x15f437e86fb004e 0x1144c68005001a) (w 0xdc013801d129e 0x342be86fb1176 0x6a003c98d000a 0x264c680070026)))) (q (q (q (w 0x140068031006d 0x1c4c68017083e 0x1e4c68009003e 0xb845a88c350621) (w 0x263413780390006 0x7c0298a428007 0x14bc29880030646 0x17bc3818883006e)) (q (w 0x14006857d0e0e 0x278c4c68007001e 0x1c0c5598007001e 0x2634002800d0afa) (w 0xc550802c8007 0x160178003931a 0x454c84d3013d 0x10c29680750056))) (q (q (w 0xa02003c0050006 0x13b410482e7032a 0x3bd43298ab30cc2 0x3a438987150e1a) (w 0x238418383250cce 0x26c03a8099010e 0x10c013852d000e 0x12400180051212)) (q (w 0x2003c0030086 0x1c00280030a5a 0x1454c80748003 0xc000809f0006) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h36 h44 h46 h48 h50 h52 h56 h58 h59 h61 h64 h89 h90 h100 h105 h114 h115 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2464545 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4080,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1022,(R u7 Z1978 7),Z3380⟩,⟨(R u71 Z313 71),(R Z1237 u26 26),Z2311,Z3652⟩,⟨(R Z550 u44 44),Z1481,(R (R (R (R Z2696 u100 100) u114 114) u115 115) u120 120),Z3861⟩,⟨(R u71 Z732 71),(R u113 (R u65 Z1685 65) 113),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R Z3968 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4127,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1073 6),(R u57 Z2078 57),Z3433⟩,⟨(R u1 Z385 1),(R Z1346 u59 59),(R Z2381 u112 112),Z3716⟩,⟨(R Z601 u5 5),(R Z1531 u96 96),(R u56 (R u50 Z2754 50) 56),Z3883⟩,⟨(R u113 (R u65 Z828 65) 113),(R u36 Z1748 36),(R (R (R Z3184 u46 46) u58 58) u64 64),Z3988⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4165,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u7 Z1113 7),(R (R Z2164 u105 105) u122 122),Z3509⟩,⟨(R u90 Z459 90),Z1384,Z2419,Z3775⟩,⟨(R u6 Z638 6),Z1560,(R (R Z2802 u114 114) u120 120),Z3919⟩,⟨Z905,Z1866,Z3246,Z4014⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z1155 71),(R (R Z2220 u105 105) u123 123),Z3589⟩,⟨Z501,Z1428,(R (R u48 (R (R (R Z2461 u40 40) u44 44) u46 46) 48) u64 64),Z3827⟩,⟨(R u7 Z694 7),(R u32 Z1608 32),Z2846,Z3942⟩,⟨Z963,(R u6 Z1912 6),Z3323,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4087,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1034,(R u71 Z2000 71),Z3386⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R u90 (R Z1317 u89 89) 90) u122 122),(R Z2326 u125 125),Z3658⟩,⟨Z563,Z1490,(R (R Z2722 u49 49) u61 61),Z3866⟩,⟨(R u32 Z751 32),Z1698,Z3096,Z3974⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4134 u115 115),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1086 70),Z2086,Z3441⟩,⟨(R u65 Z405 65),Z1356,(R u48 Z2385 48),Z3722⟩,⟨Z613,(R u32 Z1537 32),(R u50 Z2758 50),Z3896⟩,⟨Z845,(R u36 Z1754 36),(R (R Z3205 u122 122) u125 125),Z3996⟩⟩,⟨⟨(R u6 Z255 6),(R u7 Z1124 7),Z2170,Z3517⟩,⟨Z469,(R Z1399 u26 26),Z2424,Z3782⟩,⟨(R u6 Z650 6),Z1575,(R u56 Z2808 56),(R Z3927 u115 115)⟩,⟨Z913,(R Z1876 u5 5),(R (R Z3259 u123 123) u125 125),Z4021⟩⟩,⟨⟨(R u7 Z287 7),(R u32 Z1168 32),Z2259,Z3602⟩,⟨Z507,(R Z1451 u61 61),(R u50 Z2560 50),Z3831⟩,⟨(R u7 Z704 7),(R (R u32 Z1613 32) u64 64),(R (R Z2855 u115 115) u120 120),Z3946⟩,⟨Z980,(R u70 Z1940 70),Z3333,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4114,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1045,Z2005,Z3412⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R u90 Z1321 90) u122 122),Z2361,Z3670⟩,⟨Z577,(R Z1506 u26 26),(R u113 Z2733 113),Z3875⟩,⟨(R (R Z789 u96 96) u112 112),(R u50 (R u36 Z1705 36) 50),(R (R Z3100 u122 122) u123 123),Z3978⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4139,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1095 70),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3488⟩,⟨Z428,(R (R Z1372 u89 89) u123 123),(R u48 Z2389 48),Z3756⟩,⟨Z622,(R u32 Z1541 32),(R u56 (R u50 Z2766 50) 56),Z3903⟩,⟨(R Z866 u26 26),(R (R Z1795 u100 100) u115 115),Z3211,(R Z4004 u115 115)⟩⟩,⟨⟨(R u6 Z261 6),(R u71 Z1139 71),(R (R Z2193 u44 44) u59 59),Z3559⟩,⟨Z480,Z1409,(R Z2430 u112 112),Z3789⟩,⟨(R u70 Z670 70),(R Z1581 u96 96),(R u56 Z2812 56),Z3933⟩,⟨Z926,Z1886,(R (R (R Z3314 u96 96) u112 112) u120 120),Z4027⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1213 u96 96) u120 120),(R (R Z2275 u100 100) u112 112),Z3615⟩,⟨Z516,Z1457,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3837⟩,⟨(R u71 Z717 71),(R u1 Z1649 1),(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z3952⟩,⟨Z999,(R u70 Z1949 70),Z3341,Z4067⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4121,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1057,(R u57 Z2070 57),Z3424⟩,⟨(R u1 Z376 1),Z1334,Z2372,Z3708⟩,⟨Z586,Z1516,Z2742,Z3879⟩,⟨(R u1 Z804 1),(R (R Z1742 u100 100) u114 114),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4157 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1102 70),Z2154,Z3500⟩,⟨(R u90 Z450 90),(R u32 Z1380 32),Z2394,Z3761⟩,⟨(R Z630 u69 69),Z1549,Z2787,Z3911⟩,⟨(R Z894 u114 114),(R (R (R (R u36 Z1824 36) u40 40) u44 44) u52 52),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4010⟩⟩,⟨⟨(R u70 Z272 70),(R u71 Z1148 71),Z2205,Z3577⟩,⟨Z493,(R u90 Z1416 90),(R (R u48 (R (R (R Z2456 u40 40) u44 44) u46 46) 48) u64 64),Z3803⟩,⟨(R u70 Z677 70),(R Z1585 u96 96),Z2817,Z3937⟩,⟨(R Z950 u115 115),(R Z1900 u69 69),Z3318,Z4033⟩⟩,⟨⟨(R u71 Z309 71),(R u57 Z1231 57),(R (R Z2300 u46 46) u61 61),Z3619⟩,⟨Z525,(R (R Z1477 u89 89) u125 125),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3854⟩,⟨(R u71 Z726 71),(R u65 Z1673 65),Z3052,Z3960⟩,⟨Z1003,Z1958,Z3373,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4081,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1025 u5 5),(R u71 Z1994 71),Z3382⟩,⟨(R u71 (R Z314 u69 69) 71),(R u90 Z1307 90),Z2317,Z3653⟩,⟨(R Z552 u44 44),(R u32 Z1483 32),(R (R (R Z2697 u100 100) u114 114) u115 115),Z3862⟩,⟨Z739,Z1693,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z3969⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4129,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1074 6),(R u57 Z2080 57),Z3434⟩,⟨Z391,(R Z1347 u59 59),Z2382,Z3718⟩,⟨(R Z602 u5 5),Z1534,(R u56 Z2755 56),Z3884⟩,⟨(R u65 Z830 65),(R u36 Z1749 36),Z3198,Z3993⟩⟩,⟨⟨⟨Z162,Z4166,Z162,Z162⟩,(R u7 Z1116 7),(R (R Z2166 u105 105) u122 122),Z3510⟩,⟨Z460,(R u32 Z1392 32),Z2420,Z3776⟩,⟨(R u6 Z641 6),Z1571,(R (R Z2805 u114 114) u120 120),Z3920⟩,⟨Z907,Z1869,Z3247,Z4015⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u71 Z1156 71),(R (R Z2222 u105 105) u123 123),Z3591⟩,⟨Z503,Z1433,(R u121 (R u113 Z2531 113) 121),Z3828⟩,⟨(R u7 Z695 7),(R (R u32 Z1609 32) u64 64),Z2847,Z3943⟩,⟨(R Z973 u52 52),(R u6 Z1915 6),Z3327,(R Z4042 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4088,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1035,(R u71 Z2002 71),Z3388⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R Z2327 u105 105) u125 125),Z3660⟩,⟨Z574,Z1491,(R (R Z2726 u49 49) u61 61),Z3868⟩,⟨(R u48 Z752 48),(R u50 Z1699 50),Z3097,Z3975⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4135,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1089 70),Z2117,Z3443⟩,⟨(R (R Z417 u89 89) u105 105),Z1365,(R u48 Z2386 48),Z3724⟩,⟨Z616,(R u32 Z1538 32),(R u50 Z2759 50),Z3897⟩,⟨(R u50 Z849 50),Z1760,(R (R Z3206 u122 122) u125 125),Z3997⟩⟩,⟨⟨(R u6 Z256 6),(R u7 Z1127 7),Z2183,Z3519⟩,⟨Z474,(R u90 Z1403 90),Z2425,Z3784⟩,⟨(R u70 Z664 70),Z1576,(R u56 Z2809 56),(R Z3928 u115 115)⟩,⟨Z916,Z1880,(R (R Z3260 u123 123) u125 125),Z4022⟩⟩,⟨⟨(R u7 Z295 7),(R u56 (R u32 Z1172 32) 56),Z2265,Z3610⟩,⟨Z510,(R Z1452 u61 61),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3832⟩,⟨(R u7 Z706 7),Z1640,(R (R Z2857 u115 115) u120 120),Z3949⟩,⟨Z981,(R u70 Z1941 70),Z3335,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4117 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,(R (R (R Z2062 u100 100) u112 112) u120 120),Z3415⟩,⟨Z368,Z1322,Z2362,Z3699⟩,⟨Z578,(R u90 Z1512 90),Z2736,Z3876⟩,⟨(R u1 Z795 1),(R u50 (R u36 Z1707 36) 50),(R (R Z3101 u122 122) u123 123),Z3979⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4153 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1097 70),(R (R Z2141 u44 44) u58 58),Z3489⟩,⟨Z434,(R Z1373 u123 123),(R u48 Z2390 48),Z3758⟩,⟨Z625,(R u32 Z1543 32),(R u56 Z2768 56),Z3904⟩,⟨(R u90 Z873 90),(R (R Z1796 u100 100) u115 115),Z3231,Z4005⟩⟩,⟨⟨(R u6 Z263 6),(R u71 Z1142 71),(R (R Z2194 u44 44) u59 59),Z3572⟩,⟨Z481,Z1410,(R Z2431 u112 112),Z3791⟩,⟨(R u70 Z673 70),(R Z1582 u96 96),(R u56 Z2813 56),Z3934⟩,⟨Z929,Z1889,(R (R (R Z3315 u96 96) u112 112) u120 120),Z4029⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1214 u96 96) u120 120),Z2276,Z3616⟩,⟨Z519,Z1462,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3839⟩,⟨(R u71 Z720 71),(R u1 Z1653 1),(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z3957⟩,⟨Z1000,(R u70 Z1950 70),Z3351,Z4068⟩⟩⟩,⟨⟨⟨⟨Z35,Z4122,Z35,Z35⟩,(R u6 Z1060 6),(R u57 Z2072 57),Z3425⟩,⟨(R u1 Z379 1),Z1336,Z2374,Z3710⟩,⟨Z590,Z1517,(R u113 Z2745 113),Z3880⟩,⟨(R u1 Z806 1),(R (R Z1743 u100 100) u114 114),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3985⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4159,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1103 70),Z2156,Z3501⟩,⟨Z451,(R u32 Z1381 32),Z2396,Z3762⟩,⟨(R Z631 u69 69),Z1550,Z2788,Z3912⟩,⟨Z898,(R (R (R (R u36 Z1825 36) u40 40) u44 44) u52 52),(R (R Z3235 u61 61) u64 64),Z4011⟩⟩,⟨⟨(R u70 Z273 70),(R u71 Z1150 71),Z2214,Z3578⟩,⟨Z495,(R u90 Z1417 90),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3806⟩,⟨(R u70 Z679 70),(R u32 Z1592 32),Z2819,Z3938⟩,⟨Z951,(R Z1901 u69 69),Z3319,Z4034⟩⟩,⟨⟨(R u71 Z310 71),(R u57 Z1232 57),(R (R Z2301 u46 46) u61 61),Z3620⟩,⟨Z526,(R Z1478 u125 125),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3858⟩,⟨(R u71 Z727 71),(R u113 (R u65 Z1676 65) 113),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3961⟩,⟨Z1004,(R u7 Z1971 7),Z3375,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4084 u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1027 u5 5),(R u71 Z1997 71),Z3384⟩,⟨(R u7 (R u6 Z316 6) 7),(R u90 Z1309 90),(R (R Z2323 u105 105) u125 125),Z3654⟩,⟨(R Z553 u44 44),(R u32 Z1484 32),Z2700,Z3863⟩,⟨(R u32 Z745 32),(R u36 Z1695 36),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3970⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4130,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1076 6),(R u57 Z2081 57),Z3437⟩,⟨(R u65 Z396 65),(R Z1348 u59 59),(R u48 Z2383 48),Z3719⟩,⟨Z610,(R u32 Z1535 32),(R u56 Z2756 56),Z3885⟩,⟨(R u113 (R u65 Z834 65) 113),(R u36 Z1751 36),Z3199,Z3994⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4167,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u7 Z1118 7),(R (R Z2167 u105 105) u122 122),Z3512⟩,⟨(R u90 Z463 90),(R u32 Z1393 32),Z2421,Z3778⟩,⟨(R u6 Z644 6),Z1572,Z2806,Z3921⟩,⟨Z909,(R Z1874 u5 5),Z3257,Z4017⟩⟩,⟨⟨(R u7 Z285 7),Z1158,Z2252,Z3595⟩,⟨Z504,Z1449,(R u121 (R u113 Z2532 113) 121),Z3829⟩,⟨(R u7 Z697 7),(R (R u32 Z1610 32) u64 64),(R (R Z2853 u115 115) u120 120),Z3944⟩,⟨(R Z976 u52 52),(R u6 Z1924 6),Z3328,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4089,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R u71 Z2003 71),Z3390⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R Z2328 u105 105) u125 125),Z3663⟩,⟨Z575,(R u32 Z1496 32),(R u113 Z2727 113),Z3873⟩,⟨(R u48 (R u32 Z755 32) 48),(R u50 Z1701 50),Z3098,Z3976⟩⟩,⟨⟨⟨Z88,Z4137,Z88,Z88⟩,(R u70 Z1091 70),Z2126,Z3446⟩,⟨Z421,(R (R Z1370 u89 89) u123 123),(R u48 Z2387 48),Z3735⟩,⟨Z618,(R u32 Z1539 32),(R u56 (R u50 Z2764 50) 56),Z3901⟩,⟨(R u50 Z852 50),Z1763,(R (R Z3207 u122 122) u125 125),Z3998⟩⟩,⟨⟨(R u6 Z257 6),(R u7 Z1129 7),Z2188,Z3521⟩,⟨Z477,(R u90 Z1404 90),Z2427,Z3786⟩,⟨(R u70 Z667 70),Z1578,(R u56 Z2810 56),Z3929⟩,⟨Z919,Z1881,(R (R Z3263 u123 123) u125 125),Z4023⟩⟩,⟨⟨(R u7 Z297 7),(R u56 (R u32 Z1178 32) 56),(R (R Z2271 u100 100) u112 112),Z3613⟩,⟨Z512,(R Z1454 u61 61),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3833⟩,⟨Z709,(R u1 Z1644 1),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z3950⟩,⟨Z993,(R u70 Z1946 70),Z3337,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1051 u69 69),(R (R (R Z2063 u100 100) u112 112) u120 120),Z3417⟩,⟨(R u1 Z370 1),Z1328,Z2363,Z3706⟩,⟨Z579,(R u90 Z1513 90),(R u113 Z2738 113),Z3877⟩,⟨(R u1 Z798 1),(R u50 Z1710 50),(R (R Z3102 u122 122) u123 123),Z3980⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4155 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1099 70),(R (R Z2142 u46 46) u58 58),Z3491⟩,⟨(R Z442 u26 26),(R (R Z1374 u89 89) u123 123),(R u48 Z2392 48),Z3759⟩,⟨(R Z627 u69 69),(R u32 Z1544 32),(R u50 Z2770 50),Z3906⟩,⟨(R u90 Z876 90),(R (R (R (R u36 Z1820 36) u40 40) u44 44) u52 52),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4006⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u71 Z1144 71),(R (R Z2195 u44 44) u59 59),Z3574⟩,⟨Z484,Z1411,(R Z2432 u112 112),Z3792⟩,⟨(R u70 Z674 70),(R Z1583 u96 96),(R u56 Z2814 56),Z3935⟩,⟨Z935,Z1892,(R (R (R Z3316 u96 96) u112 112) u120 120),Z4030⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1215 u96 96) u120 120),(R (R Z2297 u46 46) u61 61),Z3617⟩,⟨Z521,Z1468,Z2613,Z3840⟩,⟨(R u71 Z721 71),(R Z1661 u49 49),(R u57 Z2928 57),Z3958⟩,⟨Z1001,(R u70 Z1951 70),Z3353,(R Z4071 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4123,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1063 6),(R u57 Z2074 57),Z3427⟩,⟨(R u1 Z382 1),(R Z1344 u59 59),(R Z2377 u112 112),Z3712⟩,⟨Z596,(R u90 Z1525 90),(R Z2750 u125 125),Z3881⟩,⟨(R u65 Z821 65),(R Z1744 u114 114),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4160,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1105,Z2158,Z3505⟩,⟨(R u90 Z453 90),(R u32 Z1382 32),Z2398,Z3763⟩,⟨Z633,Z1552,(R (R Z2800 u114 114) u120 120),Z3917⟩,⟨Z900,Z1852,(R (R Z3236 u59 59) u64 64),Z4012⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z1152 71),(R (R Z2217 u105 105) u123 123),Z3579⟩,⟨Z496,Z1421,(R (R u48 (R (R Z2459 u40 40) u46 46) 48) u64 64),Z3823⟩,⟨Z686,(R u32 Z1595 32),Z2823,Z3939⟩,⟨Z952,(R Z1903 u69 69),Z3320,Z4037⟩⟩,⟨⟨(R u71 Z311 71),(R u57 Z1234 57),Z2304,Z3623⟩,⟨Z527,(R (R Z1479 u89 89) u125 125),(R (R Z2619 u52 52) u59 59),Z3859⟩,⟨(R u71 Z729 71),(R u65 Z1679 65),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3962⟩,⟨Z1013,(R u7 Z1973 7),Z3376,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4085,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1032,(R u71 Z1999 71),Z3385⟩,⟨(R u7 (R u6 Z317 6) 7),(R u90 Z1312 90),(R (R Z2325 u105 105) u125 125),Z3656⟩,⟨Z557,(R u32 Z1485 32),(R (R Z2721 u49 49) u61 61),Z3864⟩,⟨(R u48 (R u32 Z749 32) 48),(R u50 (R u36 Z1696 36) 50),Z3095,Z3973⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4131,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1077 6),(R u57 Z2083 57),Z3439⟩,⟨(R u65 Z399 65),Z1354,(R u48 Z2384 48),Z3721⟩,⟨Z612,(R u32 Z1536 32),(R u56 Z2757 56),Z3886⟩,⟨(R u113 (R u65 Z837 65) 113),(R u36 Z1752 36),Z3200,Z3995⟩⟩,⟨⟨(R Z190 u100 100),(R u7 Z1120 7),(R (R Z2168 u105 105) u122 122),Z3515⟩,⟨(R u90 Z466 90),(R u32 Z1394 32),Z2422,Z3780⟩,⟨(R u6 Z647 6),Z1573,(R u56 Z2807 56),Z3922⟩,⟨Z911,(R Z1875 u5 5),(R (R Z3258 u123 123) u125 125),Z4018⟩⟩,⟨⟨(R u7 Z286 7),Z1163,Z2253,Z3596⟩,⟨Z506,(R Z1450 u61 61),(R (R (R u113 Z2537 113) u114 114) u115 115),Z3830⟩,⟨(R u7 Z703 7),(R (R u32 Z1612 32) u64 64),(R (R Z2854 u115 115) u120 120),Z3945⟩,⟨(R Z977 u52 52),(R u70 Z1938 70),Z3331,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4113,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,(R u71 Z2004 71),Z3410⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2360,Z3665⟩,⟨Z576,(R u32 Z1497 32),(R u113 Z2732 113),Z3874⟩,⟨(R u48 (R u32 Z758 32) 48),(R u36 Z1704 36),(R (R Z3099 u122 122) u123 123),Z3977⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4138,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1093 70),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3467⟩,⟨Z425,(R (R Z1371 u89 89) u123 123),(R u48 Z2388 48),Z3739⟩,⟨Z619,(R u32 Z1540 32),(R u56 (R u50 Z2765 50) 56),Z3902⟩,⟨(R u50 Z858 50),Z1783,(R (R Z3209 u122 122) u125 125),(R Z4003 u115 115)⟩⟩,⟨⟨(R u6 Z259 6),(R u7 Z1130 7),(R (R Z2191 u44 44) u59 59),Z3524⟩,⟨Z478,(R u90 Z1405 90),(R Z2429 u112 112),Z3787⟩,⟨(R u70 Z668 70),Z1579,(R u56 Z2811 56),Z3930⟩,⟨Z921,Z1883,Z3291,(R Z4026 u115 115)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u56 (R u32 Z1181 32) 56),(R (R Z2274 u100 100) u112 112),Z3614⟩,⟨Z513,Z1456,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3835⟩,⟨(R u71 Z714 71),(R u1 Z1647 1),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3951⟩,⟨Z998,(R u70 Z1947 70),Z3339,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4120,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1053 u69 69),(R u57 Z2067 57),Z3422⟩,⟨(R u1 Z373 1),Z1333,Z2365,Z3707⟩,⟨Z580,(R u90 Z1514 90),(R u113 Z2739 113),Z3878⟩,⟨(R u1 Z800 1),Z1724,Z3158,Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4156 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1100 70),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3495⟩,⟨(R Z446 u26 26),Z1375,Z2393,Z3760⟩,⟨(R Z628 u69 69),Z1547,(R u50 Z2771 50),Z3910⟩,⟨(R u90 Z882 90),(R (R (R u36 Z1823 36) u44 44) u52 52),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4009⟩⟩,⟨⟨(R u70 Z271 70),(R u71 Z1146 71),Z2203,Z3575⟩,⟨Z490,(R u90 Z1415 90),(R Z2433 u112 112),Z3801⟩,⟨(R u70 Z676 70),(R Z1584 u96 96),(R u56 Z2815 56),Z3936⟩,⟨(R Z947 u115 115),Z1895,Z3317,Z4031⟩⟩,⟨⟨(R u71 Z308 71),(R u57 Z1229 57),(R (R Z2299 u46 46) u61 61),Z3618⟩,⟨Z522,(R (R Z1476 u89 89) u125 125),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3841⟩,⟨(R u71 Z723 71),(R u65 Z1670 65),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3959⟩,⟨Z1002,Z1952,Z3372,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4126 u115 115),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1069 6),(R u57 Z2076 57),Z3432⟩,⟨(R u1 Z383 1),(R Z1345 u59 59),(R Z2379 u112 112),Z3713⟩,⟨Z599,(R u90 Z1526 90),Z2753,Z3882⟩,⟨(R u65 Z824 65),Z1746,(R (R (R Z3183 u46 46) u58 58) u61 61),Z3987⟩⟩,⟨⟨⟨Z141,Z4161,Z141,Z141⟩,Z1110,Z2161,Z3508⟩,⟨(R u90 Z457 90),Z1383,Z2401,Z3764⟩,⟨(R u6 Z635 6),Z1553,(R (R Z2801 u114 114) u120 120),Z3918⟩,⟨Z902,Z1860,(R (R Z3237 u59 59) u61 61),Z4013⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1153 71),(R (R Z2219 u105 105) u123 123),Z3581⟩,⟨Z500,(R Z1426 u96 96),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3826⟩,⟨(R u7 Z691 7),(R u32 Z1604 32),Z2824,Z3941⟩,⟨Z959,Z1905,Z3321,Z4038⟩⟩,⟨⟨(R u71 Z312 71),(R u57 Z1235 57),Z2306,Z3629⟩,⟨Z529,(R (R Z1480 u89 89) u125 125),(R (R (R (R Z2694 u100 100) u114 114) u115 115) u120 120),Z3860⟩,⟨(R u71 Z730 71),(R u113 (R u65 Z1682 65) 113),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z3967 u115 115)⟩,⟨Z1019,(R u7 Z1976 7),Z3378,Z4079⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
