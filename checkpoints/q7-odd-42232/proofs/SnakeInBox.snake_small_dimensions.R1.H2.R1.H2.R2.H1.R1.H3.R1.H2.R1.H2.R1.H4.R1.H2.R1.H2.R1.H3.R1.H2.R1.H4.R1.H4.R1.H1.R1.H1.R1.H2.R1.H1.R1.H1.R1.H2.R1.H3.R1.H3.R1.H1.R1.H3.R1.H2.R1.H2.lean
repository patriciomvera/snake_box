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
private def s2475463 : Store4 := (node (node (node (node (node (lf 548883) (lf 1499191) (lf 1958121) (lf 16912523388)) (node (lf 3422724115) (lf 16980091053) (lf 140754200363192) (lf 11275157544)) (node (lf 120407194820755) (lf 120410416455883) (lf 3490073) (lf 120407194820755)) (node (lf 128104984289445) (lf 118761685827734) (lf 3457381) (lf 128104984289445))) (node (node (lf 319495) (lf 104465886920854) (lf 1630363545496281130) (lf 14362402902)) (node (lf 14295474325) (lf 69823216672799) (lf 210015244632126) (lf 136351925076026)) (node (lf 12684861589) (lf 6375989323) (lf 3522871) (lf 12684861589)) (node (lf 4094009381) (lf 122610379350171) (lf 3391859) (lf 4094009381))) (node (node (lf 1679505) (lf 101717107875993) (lf 16913375404) (lf 12215001142)) (node (lf 118209782161559) (lf 1441185969645944864) (lf 3162371) (lf 138553095848026)) (node (lf 14966841503) (lf 6107619411) (lf 3408201) (lf 14966841503)) (node (lf 4228243499) (lf 6376087639) (lf 3441021) (lf 4228243499))) (node (node (lf 1695879) (lf 104466222637226) (lf 24696963120) (lf 17046839422)) (node (lf 119309428007061) (lf 116561924366468) (lf 3293453) (lf 119309428007061)) (node (lf 1368103) (lf 120960776315028) (lf 3424599) (lf 1368103)) (node (lf 401455) (lf 140202699612367) (lf 11275378728) (lf 401455)))) (node (node (node (lf 9798992004) (lf 34638307581975) (lf 15637995687) (lf 1187975)) (node (lf 10403094675) (lf 4228341815) (lf 25502392428) (lf 102266795671606)) (node (lf 981871590655615122) (lf 5167996997) (lf 3309861) (lf 981871590655615122)) (node (lf 8560118005452542083208) (lf 136903762043033) (lf 3391851) (lf 8560118005452542083208))) (node (node (lf 1368199) (lf 8120639543) (lf 8389501035) (lf 1106026)) (node (lf 30238650343447) (lf 140200551866543) (lf 141304358887647) (lf 119860995244116)) (node (lf 2214846487) (lf 13893198023) (lf 3506491) (lf 2214846487)) (node (lf 11611234469) (lf 122060489179290) (lf 3375481) (lf 11611234469))) (node (node (lf 918828892453732484) (lf 16711622825) (lf 7449960527) (lf 14228267092)) (node (lf 7895918115861830975622) (lf 5033730115) (lf 3227907) (lf 17046683754)) (node (lf 2214830105) (lf 6107586579) (lf 3539273) (lf 2214830105)) (node (lf 7449600047) (lf 6376054863) (lf 3359103) (lf 7449600047))) (node (node (lf 927837191354318982) (lf 104466155389082) (lf 2039929) (lf 116558433779736)) (node (lf 7969822190145161576584) (lf 12027664488512300269574) (lf 3260687) (lf 7969822190145161576584)) (node (lf 11745435815) (lf 52232641470487) (lf 3391835) (lf 11745435815)) (node (lf 97318457409680) (lf 1004422578034032798) (lf 12483338298) (lf 97318457409680)))) (node (node (node (lf 303109) (lf 11437260579666835849238) (lf 16040648871) (lf 11275395112)) (node (lf 46730922074131) (lf 8523341879) (lf 141304224522429) (lf 12214681654)) (node (lf 4093878293) (lf 13758980293) (lf 3424553) (lf 4093878293)) (node (lf 58827831894059) (lf 1117012018962530456) (lf 3375473) (lf 58827831894059))) (node (node (lf 684626317392527492) (lf 3825541145) (lf 7315742797) (lf 16912539772)) (node (lf 47832447049751) (lf 860289795624386718) (lf 140754603065566) (lf 139652204838996)) (node (lf 10805829787) (lf 16040845519) (lf 3408193) (lf 10805829787)) (node (lf 12685025453) (lf 139103053766861) (lf 3473785) (lf 12685025453))) (node (node (lf 385055) (lf 1531963) (lf 17114718415) (lf 14630920282)) (node (lf 10330428900450345598996) (lf 565315) (lf 3482023) (lf 10330428900450345598996)) (node (lf 2617548835) (lf 186922681647124) (lf 3457357) (lf 2617548835)) (node (lf 12819226795) (lf 8523603999) (lf 3473791) (lf 12819226795))) (node (node (lf 401425) (lf 8389107771) (lf 25233924152) (lf 136349643374616)) (node (lf 50031738724379) (lf 22012280840) (lf 3162391) (lf 50031738724379)) (node (lf 1384489) (lf 1540282755446358038) (lf 3440993) (lf 1384489)) (node (lf 3959840803) (lf 23623090208) (lf 14362386518) (lf 3959840803)))) (node (node (node (lf 1351813) (lf 104465954168998) (lf 61030211084363) (lf 12483354682)) (node (lf 117108257235091) (lf 34638576148511) (lf 139104060407996) (lf 116560715481146)) (node (lf 14832345243) (lf 14832738501) (lf 3359031) (lf 14832345243)) (node (lf 12483657899) (lf 1558297154224275530) (lf 3482023) (lf 12483657899))) (node (node (lf 630801) (lf 11511308765289750265880) (lf 893005) (lf 10201735192)) (node (lf 100615582834835) (lf 1144019320927797406) (lf 141304359002361) (lf 138552827412566)) (node (lf 12819095707) (lf 5839167571) (lf 3522881) (lf 12819095707)) (node (lf 1433647) (lf 995415378645057692) (lf 3219847) (lf 1433647))) (node (node (lf 1433745) (lf 11584834534455804051498) (lf 24696963180) (lf 16644186232)) (node (lf 84122774184073) (lf 696389) (lf 3178765) (lf 84122774184073)) (node (lf 3020234789) (lf 121510599237781) (lf 3473749) (lf 3020234789)) (node (lf 16040583343) (lf 69825364418639) (lf 1187845) (lf 16040583343))) (node (node (lf 1712273) (lf 12685107357) (lf 141303956185273) (lf 102265856147496)) (node (lf 10404368998033204142098) (lf 58829979639883) (lf 3375385) (lf 10404368998033204142098)) (node (lf 10920724719606218145828) (lf 122610110881943) (lf 3539297) (lf 10920724719606218145828)) (node (lf 12617973908) (lf 23891640388) (lf 1089642) (lf 12617973908))))) (node (node (node (node (lf 9518817198302440767492) (lf 34638441930775) (lf 1908935) (lf 17046741118)) (node (lf 5570207763) (lf 16980091037) (lf 140754200232120) (lf 136350717116456)) (node (lf 120409073901723) (lf 13826097355) (lf 3522841) (lf 120409073901723)) (node (lf 128105521160357) (lf 122060220711062) (lf 3506533) (lf 128105521160357))) (node (node (lf 581639) (lf 1515577) (lf 1630362445917274154) (lf 14630469639)) (node (lf 7822122132367603810436) (lf 105015911309487) (lf 210015244501054) (lf 138550948364346)) (node (lf 14832345237) (lf 7449731143) (lf 3178809) (lf 14832345237)) (node (lf 7315234853) (lf 122060556427466) (lf 3424627) (lf 7315234853))) (node (node (lf 1417373) (lf 136901614297257) (lf 15906472108) (lf 12482723857)) (node (lf 118209782145171) (lf 1441185969377509408) (lf 3187075) (lf 139652607492186)) (node (lf 1318945) (lf 5839151171) (lf 3424585) (lf 1318945)) (node (lf 7449468971) (lf 6376087631) (lf 3473789) (lf 7449468971))) (node (node (lf 1433759) (lf 104466222637210) (lf 24696946736) (lf 92369177608216)) (node (lf 6789122479188201341064) (lf 1630279) (lf 3162383) (lf 6789122479188201341064)) (node (lf 30239321546787) (lf 118761551593620) (lf 3473751) (lf 30239321546787)) (node (lf 3288703017) (lf 140202699612319) (lf 12214255621) (lf 3288703017)))) (node (node (node (lf 1089541) (lf 11437260579666835947558) (lf 1958087) (lf 10200743943)) (node (lf 10403111059) (lf 4228341807) (lf 208915598770236) (lf 116560447045686)) (node (lf 981886983952629915) (lf 7315497029) (lf 3162407) (lf 981886983952629915)) (node (lf 8560118009301034123400) (lf 136903762026649) (lf 3441003) (lf 8560118009301034123400))) (node (node (lf 1630343) (lf 31339772715033) (lf 7315742797) (lf 16643981319)) (node (lf 47830836387863) (lf 140200551866527) (lf 141304358887615) (lf 14227947604)) (node (lf 4228128799) (lf 14966972619) (lf 3522875) (lf 4228128799)) (node (lf 12684992683) (lf 121510733455565) (lf 3408249) (lf 12684992683))) (node (node (lf 253969) (lf 16711622809) (lf 7449960495) (lf 14362001425)) (node (lf 7896026205551489900678) (lf 5570601027) (lf 3326211) (lf 138555109113976)) (node (lf 270365) (lf 1744981) (lf 3162443) (lf 270365)) (node (lf 12819243183) (lf 8523604055) (lf 3383707) (lf 12819243183))) (node (node (lf 1187857) (lf 1548349) (lf 3080313) (lf 117657945423896)) (node (lf 7969822190145161560200) (lf 14430101703) (lf 3178773) (lf 7969822190145161560200)) (node (lf 12282306727) (lf 52232641372183) (lf 3318163) (lf 12282306727)) (node (lf 3959873587) (lf 1144036915530023070) (lf 14227767301) (lf 3959873587)))) (node (node (node (lf 565253) (lf 105015777091751) (lf 130857454583974) (lf 12214255623)) (node (lf 46731190542357) (lf 8523341871) (lf 140754468831452) (lf 136351656640566)) (node (lf 10805813403) (lf 14832738507) (lf 3457321) (lf 10805813403)) (node (lf 58827831861283) (lf 136354006220952) (lf 3408241) (lf 58827831861283))) (node (node (lf 756683911430455428) (lf 8120639529) (lf 7315742765) (lf 17046683655)) (node (lf 84022336846697872777953286) (lf 1144019321196298414) (lf 140754603065534) (lf 119861129461846)) (node (lf 10805829783) (lf 8781650092566125297862) (lf 3440961) (lf 10805829783)) (node (lf 12684992677) (lf 139103053766813) (lf 3506553) (lf 12684992677))) (node (node (lf 647199) (lf 34638710399019) (lf 17114718383) (lf 868369)) (node (lf 10330428896601853558792) (lf 5704818755) (lf 3514795) (lf 10330428896601853558792)) (node (lf 3422855203) (lf 1531270608053633044) (lf 3375445) (lf 3422855203)) (node (lf 16040452267) (lf 52232909938767) (lf 3506559) (lf 16040452267))) (node (node (lf 1187977) (lf 8389107757) (lf 25233924152) (lf 138548666662936)) (node (lf 50031738740763) (lf 22012264456) (lf 3211543) (lf 50031738740763)) (node (lf 26940786663461) (lf 1540278906820018198) (lf 3473761) (lf 26940786663461)) (node (lf 3959840787) (lf 23623090208) (lf 14630469637) (lf 3959840787)))) (node (node (node (lf 1613957) (lf 104465954168982) (lf 61030211084331) (lf 14227767303)) (node (lf 10537312403) (lf 69823216705591) (lf 2089087) (lf 117660227125306)) (node (lf 10805813397) (lf 15906480325) (lf 3408183) (lf 10805813397)) (node (lf 1417261) (lf 1558297154224275482) (lf 3506545) (lf 1417261))) (node (node (lf 9887797121271134814212) (lf 12416639145) (lf 892973) (lf 11274616849)) (node (lf 118207768879251) (lf 11806195463340117327904) (lf 17249059068) (lf 139652339056726)) (node (lf 14966579355) (lf 6107603027) (lf 3547567) (lf 14966579355)) (node (lf 3288719399) (lf 1135028616763637916) (lf 3375485) (lf 3288719399))) (node (node (lf 1695889) (lf 11584834534455804051482) (lf 202317522370608) (lf 16912449553)) (node (lf 101715094462613) (lf 5704884293) (lf 3195149) (lf 101715094462613)) (node (lf 10773096719422698307588) (lf 119311307415701) (lf 3490133) (lf 10773096719422698307588)) (node (lf 8781505959783715651750) (lf 122610245099727) (lf 1089553) (lf 8781505959783715651750))) (node (node (lf 1204243) (lf 16980091067) (lf 141303956054201) (lf 116559507521576)) (node (lf 120407060603027) (lf 58829979607107) (lf 3408153) (lf 120407060603027)) (node (lf 10920724719606218145800) (lf 122609976533143) (lf 3375461) (lf 10920724719606218145800)) (node (lf 12349374612) (lf 23891640356) (lf 16643981317) (lf 12349374612))))) (node (node (node (node (lf 1204357) (lf 34638307680295) (lf 1908903) (lf 1187847)) (node (lf 5570224147) (lf 1135011022429847708) (lf 136904768684216) (lf 138549740404776)) (node (lf 120409073868947) (lf 14631403723) (lf 3162395) (lf 120409073868947)) (node (lf 128104447385737) (lf 136903762043093) (lf 3539301) (lf 128104447385737))) (node (node (lf 1122439) (lf 3825655849) (lf 1941613) (lf 14630838362)) (node (lf 1237015) (lf 105015911309471) (lf 1720444884026638398) (lf 139650460008506)) (node (lf 14832607389) (lf 7449862223) (lf 3391803) (lf 14832607389)) (node (lf 7315365933) (lf 122060556427418) (lf 3473779) (lf 7315365933))) (node (node (lf 1679517) (lf 136901614297241) (lf 1957999) (lf 12483436602)) (node (lf 118209782210711) (lf 1441184869865881632) (lf 3195139) (lf 16643981418)) (node (lf 2214846489) (lf 5839151123) (lf 3457353) (lf 2214846489)) (node (lf 4228243495) (lf 8523604059) (lf 3506557) (lf 4228243495))) (node (node (lf 1695903) (lf 855787295844155546) (lf 679987) (lf 100065759117336)) (node (lf 7969714099905612644488) (lf 5839052867) (lf 3211535) (lf 7969714099905612644488)) (node (lf 10846892702916925472774) (lf 120960574849172) (lf 3490135) (lf 10846892702916925472774)) (node (lf 401453) (lf 140202699579599) (lf 12214902838) (lf 401453)))) (node (node (node (lf 73733) (lf 11437260579666835947542) (lf 1958055) (lf 10201653272)) (node (lf 84672462880915) (lf 8523341883) (lf 25502392380) (lf 117659958689846)) (node (lf 2214830101) (lf 1495254455082893380) (lf 3211559) (lf 2214830101)) (node (lf 8560118009301034107016) (lf 136354006221012) (lf 3457387) (lf 8560118009301034107016))) (node (node (lf 1122313) (lf 66524279136297) (lf 7315742765) (lf 16644104312)) (node (lf 47832447000599) (lf 140200551833775) (lf 141304358756543) (lf 136353669906516)) (node (lf 6375596055) (lf 16040714443) (lf 3350935) (lf 6375596055)) (node (lf 15906218155) (lf 139103053766869) (lf 3424633) (lf 15906218155))) (node (node (lf 385041) (lf 136901614182553) (lf 8523735119) (lf 14362484822)) (node (lf 7896026205551422750854) (lf 1613893) (lf 3416479) (lf 139654620758136)) (node (lf 270361) (lf 46734814781461) (lf 3195211) (lf 270361)) (node (lf 16040468655) (lf 6376054815) (lf 3408255) (lf 16040468655))) (node (node (lf 139273) (lf 4094124077) (lf 25233924152) (lf 119856968712216)) (node (lf 1269787) (lf 117661570228358) (lf 3227925) (lf 1269787)) (node (lf 12282355879) (lf 1540282755446358086) (lf 3375457) (lf 12282355879)) (node (lf 3691405347) (lf 1144036915261587614) (lf 14228168788) (lf 3691405347)))) (node (node (node (lf 1122437) (lf 105015777091735) (lf 16712016041) (lf 12214919222)) (node (lf 10182728842672787832836) (lf 8523341855) (lf 140754468831420) (lf 138550679928886)) (node (lf 10537361557) (lf 15906480331) (lf 3162411) (lf 10537361557)) (node (lf 10994520702001000833058) (lf 136354006204568) (lf 3441009) (lf 10994520702001000833058))) (node (node (lf 237585) (lf 8120639513) (lf 68726792478797) (lf 17046757502)) (node (lf 84023517438318590189256710) (lf 1144019321196298398) (lf 140754602934462) (lf 14362165334)) (node (lf 14966595743) (lf 114912791199888) (lf 3473729) (lf 14966595743)) (node (lf 15906218149) (lf 139103053717709) (lf 3539321) (lf 15906218149))) (node (node (lf 9961593105864873607174) (lf 34638576115755) (lf 139654017433774) (lf 1187946)) (node (lf 10330428900450345598984) (lf 5704884293) (lf 3547567) (lf 10330428900450345598984)) (node (lf 1351717) (lf 186922681532436) (lf 3391829) (lf 1351717)) (node (lf 12819226791) (lf 69825364451415) (lf 3539327) (lf 12819226791))) (node (node (lf 1319057) (lf 8389107741) (lf 25233924152) (lf 139648178307096)) (node (lf 50031738707987) (lf 1663051) (lf 3227927) (lf 50031738707987)) (node (lf 31339370061861) (lf 1540282755446259734) (lf 3490145) (lf 31339370061861)) (node (lf 12685090965) (lf 2883616) (lf 14630821978) (lf 12685090965)))) (node (node (node (lf 73735) (lf 101167352037526) (lf 61030076604459) (lf 14228185172)) (node (lf 14295408787) (lf 69823216705583) (lf 69826438225983) (lf 119859250413626)) (node (lf 12684894365) (lf 15906611405) (lf 3424567) (lf 12684894365)) (node (lf 3288703013) (lf 1558297154224209946) (lf 3539313) (lf 3288703013))) (node (node (lf 1286289) (lf 12416639129) (lf 8389501005) (lf 11275477032)) (node (lf 100615985504407) (lf 1441185969646010416) (lf 17249059064) (lf 14630600794)) (node (lf 12819095703) (lf 5704933443) (lf 3227975) (lf 12819095703)) (node (lf 4228259887) (lf 1135028616360984732) (lf 3391869) (lf 4228259887))) (node (node (lf 1302663) (lf 11584834533905444192282) (lf 202317522370608) (lf 16912621692)) (node (lf 119307280507017) (lf 13691822212) (lf 3244301) (lf 119307280507017)) (node (lf 11611218085) (lf 121510330671253) (lf 3359063) (lf 11611218085)) (node (lf 1450033) (lf 140202699612375) (lf 1187973) (lf 1450033))) (node (node (lf 1543675923) (lf 139100906021037) (lf 136904835801273) (lf 117659019165736)) (node (lf 120409073885339) (lf 12175256455500821782594) (lf 3424537) (lf 120409073885339)) (node (lf 10920724719606218129416) (lf 122060287959238) (lf 3391845) (lf 10920724719606218129416)) (node (lf 12617810068) (lf 23891312676) (lf 16644087928) (lf 12617810068))))) (node (node (node (node (lf 1204359) (lf 34638307680279) (lf 16040927431) (lf 1105937)) (node (lf 10134659219) (lf 1564735) (lf 2072701) (lf 139649252048936)) (node (lf 837756402579759250) (lf 1679437) (lf 3178789) (lf 837756402579759250)) (node (lf 6789194545579406164104) (lf 119311441764505) (lf 3359083) (lf 6789194545579406164104))) (node (node (lf 1237127) (lf 3825655833) (lf 893035) (lf 868359)) (node (lf 30238247673875) (lf 140200551866551) (lf 1720444884026638398) (lf 117661971955796)) (node (lf 1302559) (lf 14027448523) (lf 3440955) (lf 1302559)) (node (lf 90673421238059478307651620) (lf 120960977551514) (lf 3252619) (lf 90673421238059478307651620))) (node (node (lf 1679533) (lf 12416524441) (lf 8523735147) (lf 14227767313)) (node (lf 6715326495144419672198) (lf 4765294659) (lf 3219847) (lf 16912449642)) (node (lf 270367) (lf 6107586627) (lf 3490121) (lf 270367)) (node (lf 7449468967) (lf 6376087583) (lf 3539325) (lf 7449468967))) (node (node (lf 1695919) (lf 103366643761306) (lf 24830951474) (lf 102264782405656)) (node (lf 7969822186296669536392) (lf 5839118407) (lf 3244303) (lf 7969822186296669536392)) (node (lf 100617059377319) (lf 1761367) (lf 3539287) (lf 100617059377319)) (node (lf 401449) (lf 140202699579551) (lf 12482723845) (lf 401449)))) (node (node (node (lf 172037) (lf 11437233557518980268054) (lf 1630375) (lf 11274616839)) (node (lf 1220629) (lf 4228309023) (lf 208915598770236) (lf 119858981978166)) (node (lf 4093911069) (lf 14027432139) (lf 3375401) (lf 4093911069)) (node (lf 58827831877675) (lf 119311374647448) (lf 3285391) (lf 58827831877675))) (node (node (lf 2751668233) (lf 66524279136281) (lf 8389501035) (lf 16912449543)) (node (lf 47832446984211) (lf 140200551833759) (lf 140203773386943) (lf 138552693194836)) (node (lf 6375858207) (lf 14966972615) (lf 3375425) (lf 6375858207)) (node (lf 11879686309) (lf 121510733455517) (lf 3449251) (lf 11879686309))) (node (node (lf 647185) (lf 1116994424628641944) (lf 8523735087) (lf 14630469649)) (node (lf 1253401) (lf 5704818755) (lf 3449251) (lf 139654889193596)) (node (lf 88521290514576) (lf 186922681647172) (lf 3244363) (lf 88521290514576)) (node (lf 11745452199) (lf 8523604047) (lf 3441023) (lf 11745452199))) (node (node (lf 270353) (lf 4094124061) (lf 25233924152) (lf 10201415704)) (node (lf 32437673631771) (lf 22012280900) (lf 3277077) (lf 32437673631771)) (node (lf 819750800968704134) (lf 12617996332616565440534) (lf 3408225) (lf 819750800968704134)) (node (lf 3691405331) (lf 2883678) (lf 14362001413) (lf 3691405331)))) (node (node (node (lf 1220741) (lf 105015642742935) (lf 16644907176) (lf 12482723847)) (node (lf 10268876947) (lf 34638576148527) (lf 140754468700348) (lf 139650191573046)) (node (lf 12684861595) (lf 14832771277) (lf 3457325) (lf 12684861595)) (node (lf 11678351531) (lf 1794139) (lf 3457393) (lf 11678351531))) (node (node (lf 368657) (lf 66524279021593) (lf 1024109) (lf 10200743953)) (node (lf 84023517546408279781031942) (lf 1144019321196232862) (lf 140203706269886) (lf 136353804124246)) (node (lf 10671579287) (lf 14027423888) (lf 3506497) (lf 10671579287)) (node (lf 15906349229) (lf 139103053717661) (lf 3187075) (lf 15906349229))) (node (node (lf 1302673) (lf 32439015923739) (lf 7449976881) (lf 16643981329)) (node (lf 10330428900450345582600) (lf 630853) (lf 3383707) (lf 10330428900450345582600)) (node (lf 2751766563) (lf 121510599237829) (lf 3424597) (lf 2751766563)) (node (lf 16040452263) (lf 52232909938719) (lf 1105925) (lf 16040452263))) (node (node (lf 1450129) (lf 12685107373) (lf 141303956185305) (lf 100066832859176)) (node (lf 10404224882845128286226) (lf 58829979623499) (lf 3277079) (lf 10404224882845128286226)) (node (lf 26940786647049) (lf 122610110881991) (lf 3514795) (lf 26940786647049)) (node (lf 12617973924) (lf 7315431461) (lf 868357) (lf 12617973924)))) (node (node (node (lf 188423) (lf 855785096552431766) (lf 1630363545496281162) (lf 14362001415)) (node (lf 14295441557) (lf 69823216705567) (lf 210015244632158) (lf 12483117114)) (node (lf 14832378013) (lf 1695823) (lf 3473719) (lf 14832378013)) (node (lf 7315267629) (lf 1558295504352788506) (lf 3359091) (lf 7315267629))) (node (node (lf 1417361) (lf 16711622839) (lf 16913375436) (lf 12214255633)) (node (lf 118208171548823) (lf 1441185969646010400) (lf 17249042680) (lf 136354072559706)) (node (lf 14966579351) (lf 5704933395) (lf 3342663) (lf 14966579351)) (node (lf 7449485359) (lf 1826911) (lf 3416479) (lf 7449485359))) (node (node (lf 1433735) (lf 105016045559963) (lf 202317522370608) (lf 17046683665)) (node (lf 119309428007063) (lf 14228693124) (lf 3260685) (lf 119309428007063)) (node (lf 94569275629700) (lf 120960776315076) (lf 3408215) (lf 94569275629700)) (node (lf 3288719401) (lf 122610245099679) (lf 10201636888) (lf 3288719401))) (node (node (lf 1812111379) (lf 139100906021021) (lf 140754200363224) (lf 119858042454056)) (node (lf 102815008776339) (lf 12175328513094859710530) (lf 3473689) (lf 102815008776339)) (node (lf 92919941079177) (lf 122060287959190) (lf 3424613) (lf 92919941079177)) (node (lf 103366442385556) (lf 195720318058532) (lf 16912449541) (lf 103366442385556))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19da368c22303ed 0x8a423946d38466 0x1b5604f836288e7 0x16a236bc0c10701) (w 0x119c236859f0b96 0x122426785c08db3 0x1b7627280548db7 0x15426285b909c9)) (q (w 0xa6c25046df8006 0x1b8e1f083a28dc3 0x1b9626b85a908d5 0x172c28c46e78aba) (w 0x13042db84d88dd3 0xa375c0030076 0x131c26d46ed8982 0x136e27284c78076))) (q (q (w 0x1602272c3b10091 0x4141d246ef89a2 0xaac1f384b68de3 0x1bd604783508de7) (w 0x1bde2be85bf0b55 0x143a37cc3150925 0x172c2c3450f8b96 0x1bee217841e8b0f)) (q (w 0xdfa37ec4270841 0xc4c37c46ff870a 0x1c0616c83fc8df3 0xd4a381c23f0439) (w 0x169c29e47058676 0x15842d785ce8a7b 0x151e26985468e0f 0x1514384c5990b61)))) (q (q (q (w 0x1c361ee83828e17 0x16b4387c5af0b29 0x1c4e2e585c88e23 0x92424247158b52) (w 0x1c662df85548e2f 0x1c6e2c085990ab1 0x134c2ad471d86a6 0x1c7e11d821c8ab7)) (q (w 0x155426685ab08dd 0x1c2638485128e43 0x128a391c3bf06fd 0xefc2514725878a) (w 0x4c00787048e4f 0x1ca60b5821c8e0b 0x1212287c50f0b91 0x16f4246472b870a))) (q (q (w 0x16fc2de472d899a 0x1234398c5ab0e5f 0x1344289473388ea 0x1cd6138848c8a27) (w 0xd4a39bc23f0435 0x1ce6009800f0672 0x128a39dc27b04c5 0x127a39ec4d70b92)) (q (w 0xc8c24f473f889a 0x1c54251474186da 0x1d161e5874388de 0x12823a3c3bf07e1) (w 0x11b23a4c4a3064a 0x1d2e29984cf0b5a 0x1d362d685af0a65 0x16b2282c5b70a09))))) (q (q (q (q (w 0x15dc280474f899e 0x1d4e2df857c8ea3 0x3417947558a82 0x16cc23747578026) (w 0x8fc241475989a6 0x1d7626785708eb7 0x1a23afc55707ea 0x1c4c2b6476183aa)) (q (w 0x1d960b5871e8ec7 0x12c2372c6e50b91 0x1da61f2876788a2 0x98a3b5c3cb0945) (w 0xf041f8476d854e 0x4c00883fc8edf 0x1dce38e87008ee3 0x14423bac1d5056d))) (q (q (w 0x41413445118b5e 0x1de611f84848eef 0x15ba3bdc4370911 0xd523bec5550b7e) (w 0x1d54179475f8ebe 0x4c00687710eab 0xd041e0839a801b 0x82610482c28027)) (q (w 0x155c3b8c75d07dd 0x1e062e5855c8eff 0x128a2b0c5af0ac1 0x1e161e587838522) (w 0x16ea3c3c3890909 0x12023c4c4890e26 0x92c241478b8496 0x1e3e14884a08f1b)))) (q (q (q (w 0x15123c8c7190b55 0x1d3c23547938b32 0x1e5e37284a28f2b 0x13343ccc5ab08d5) (w 0x1e761a985550f37 0x13923cfc6f708d5 0xecc08344e58766 0xea41d183830116)) (q (w 0x1aec1c286b08767 0xb8618c82e08f43 0x152a3d1c16b0315 0xa34252454b8b6e) (w 0xfe438d834e894b 0x16f23d3c2d90f4b 0x10a424487a98f36 0x1eb636d857e8f57))) (q (q (w 0x1ec616c87af87f2 0x156e2d9855b06a1 0x16f43d9c42f0911 0x1ede2d587b5899a) (w 0x652376c4c30dd9 0x1e7c1fc41958386 0xfe23dcc2d90387 0x1b6c2d647bb85b2)) (q (w 0x1efe23586588f7b 0xd3a3e0c4d90075 0x109c3dd47c38676 0x1f1e0a680d08f8b) (w 0x1b7a3e4c2490319 0x8440a981ef0152 0x18142ec806b0416 0x1f360a683f28f97)))))) (q (q (q (q (q (w 0x1f3e261850702b5 0xb0a3e8c7b30cb9 0x11623e9c147051e 0x11ac2d684cf0b2a) (w 0x1f5e1d683e88fab 0x108a3ecc4b10926 0xc164841f032a 0x141c26184c10a2a)) (q (w 0x54c0f581ef02b6 0x14561718372832b 0x1f6e23480cf0725 0x6323eec48b0cb9) (w 0x1dc0398187080a 0x1f6e3ed8639048e 0x1f7e0d0819d0579 0x12da26dc4db00a9))) (q (q (w 0x1f8e22287e18e8e 0x142a3edc1550fb5 0x6740df81650f9e 0x17640a8846308b2) (w 0x142e1fb81710c0a 0x18e41178195041d 0x19242318387033a 0x18142ec850b0f76)) (q (w 0xfdc0b885890afa 0x16542d484d70a32 0x65623585ad099e 0x10241c183bf07dd) (w 0x1dc0398187031a 0x1f8a117c0a502aa 0x130c26c803b0292 0x2a4143805509c6)))) (q (q (q (w 0x112c31c86610f96 0x11641c38449088e 0x1eec16b82d10c92 0xfdc30285d900d6) (w 0x15c42d484d70a32 0x11ac2d684cf0b2a 0x16e426240a9833a 0x29c001850d0813)) (q (w 0x112c31c815102ca 0x118c22c83870152 0x88c3dd82d10c92 0x16543ed8195045e) (w 0x11ac2d684cf0ae2 0x5c42be86050bb2 0xa1c11040a987ee 0x5ac11d8186832b))) (q (q (w 0x1dc03980a90c82 0xfe2054c1550caa 0x19542be822f884e 0xb6432440a98152) (w 0x10543e444c5870a 0x1dc03980a90cb2 0x1c3c27e40a982aa 0x79c06a84630a17)) (q (w 0x88c11f8641015a 0x83c0b984628e1f 0x135c26785190b2a 0x2b406a84f909fa) (w 0x9ec15b47c98456 0x122c39b865d0972 0x7dc04e826b0192 0x18243e4864103f6))))) (q (q (q (q (w 0x19340aa805900ae 0x124c32e47c98c72 0x7dc1ac826b0916 0x52438787c903f6) (w 0x130426184d90076 0x1ac23283450006 0x19340aa86050bb2 0x124a0a4c38b0c72)) (q (w 0x9ec15b83458972 0x1cdc3ee805900ae 0xd6404e826b0192 0x182411f81fb03ee) (w 0x7da3e4c38b00ae 0x1f3e24587cb84d6 0x119a387c14d0e1d 0x9ec32287db83d6))) (q (q (w 0x1f3c0fb865d0fc7 0x5243e486410e1e 0x554020803f0886 0x55c0ac85bd0b42) (w 0xb5c262864d07ee 0xe2c31c802f05a2 0x2a431e82d90c92 0x1c3e217848a8293)) (q (w 0x8bc32a47c98cba 0x14642e584f88f9f 0x15f40a487ce89f3 0xb140bb80d68293) (w 0x133c26985330a02 0x53423a85ad0b66 0xb6c1fc4237846e 0x23c0fd45018862)))) (q (q (q (w 0x7dc11bc26b046e 0x110c24c47cf82aa 0x5243e786588fcb 0xd523e7c0a90c7a) (w 0x192416c81fb011e 0x5543e78639070e 0x1eec32447cf8aaa 0x88c23a47e7870e)) (q (w 0x1fae0a683f48fd3 0x1faa3f6c2cd06c9 0x16b43f7c4cf0ae2 0x18e432c87e90fe3) (w 0x1fce0a4864d0f9e 0xec3fac14b07e9 0xc26084c309b2 0xd541a78083067a))) (q (q (w 0x15c430285d900d6 0xfdc3f485ad099e 0xe1c3f386490862 0x195432687cf0fe6) (w 0x55c0ac857d0aaa 0x2a431e81490cb2 0x7f43f1864080d7 0x1f72041c0e1047a)) (q (w 0x7ec0fe808304d6 0xd3c1a883f7011e 0xce41b381550722 0x16f42d085550c92) (w 0x7ea035c14900d6 0x8dc32c4391813e 0x1ac1c886390292 0x8de0aa80a90c7a))))))) (q (q (q (q (q (q (w 0xe4605682890419 0x8de0aa823703ed 0x1f44020803f0fc9 0x195403583590b7a) (w 0x10c616b83f880d7 0x1ae0aa806b03f9 0xa2410581730579 0x20c13d84650c8a)) (q (w 0x1904135822302aa 0x135c28c87c9047a 0x16b426785330b52 0x20e135822308e2) (w 0x5340b9c1e70589 0x16b426785330983 0x18e4135822308e2 0x196411b806b0106))) (q (q (w 0x16f4054863d0292 0x1e6c035c6550b42 0x1cc20a818c8107 0x7ac10640a980ee) (w 0x109c22384588293 0x8de0f38462831b 0x92431e84270b26 0x196432a806b099a)) (q (w 0x5540fd44c38106 0x146611880d689b3 0xe2431c814d005e 0x35c0bb82ba8bb3) (w 0x86c143814d0462 0x2b40fb864104d6 0x55411887c7014a 0x136404785d90c9a)))) (q (q (q (w 0x160411741778c7a 0xb641a9855909a2 0x1924302c3390577 0x19340bb86390716) (w 0x18f426c808f0bb2 0x196426181550152 0x133427d85310106 0x127a035c65500d6)) (q (w 0x15fc1fd40a98796 0x10bc38785c1099e 0x5de03586550cba 0x1984054c4470151) (w 0x63433044c38972 0x133e2218492831b 0x10401f838f06b2 0x1766135817706ce))) (q (q (w 0x172426b857b07f5 0x19542ec84c30f37 0x9ac0bb80cf00d6 0x135626a853882ef) (w 0x5de32a842702ed 0xd522ecc4270ca9 0xffc2c084d10ab2 0xe1426286490bb2)) (q (w 0x23c03581770c9a 0x1eec16c871c82ef 0x16ac11a84708e3b 0x1f261fd857d099a) (w 0x5de0bb865900d6 0xa343e7c14d057d 0x195421381768fbb 0x1f8e146872482ef))))) (q (q (q (q (w 0x12923f2c3030751 0x19141df83f10ec6 0x65c18182670752 0x5341ac80a30112) (w 0x177422184470932 0x164020803f007a 0x19840bb80cf00b6 0x15f41fd47e78caa)) (q (w 0x1fa623785ab099a 0xee23e4c7c90cb1 0x110c24c87f386b2 0x10401f803d0fce) (w 0x1e6c24f47e782ee 0x110c24a479b888e 0x10401e87f28fef 0xfc25c87f68fe7))) (q (q (w 0xce436c47f98082 0x1f9c3fc87c88ff7 0x5de2ec817700d6 0xfea3e4c79f07f5) (w 0x1ac32e87ad8f5a 0x1fe619c83508fcf 0x1f9a3fec2490901 0x1c020bbc5d902ee)) (q (w 0x27c324879f8f3e 0x196403581770c72 0xce416c87728fff 0x1ffc1c4864d0ee7) (w 0x5dc31c809f0c92 0x8720bbc06b011e 0x11143ec47ff8486 0x15c3f384590986)))) (q (q (q (w 0x1954213836700b6 0x13342e48593031a 0xfec2bd857d09ae 0x10401f8443084e) (w 0x195403587730c92 0x130e213879a831b 0x130a3b9c3ad0745 0x111c24f44c38796)) (q (w 0x1cc12187a28f37 0x10bc3f347d980ee 0xb641a747e78cba 0x13442ac83391003) (w 0xf041f745818b02 0x19241d686511007 0x15f4266856f0b02 0xfc02084430926))) (q (q (w 0xce41a7480588ee 0x202621383fa900f 0x20160358655100a 0x20143f3c7e70ca9) (w 0x195403584c2900b 0x79c22d44c38cc2 0xdc43ac85649017 0x1d6605683708acb)) (q (w 0x1eea406c23f0c81 0x11bc21385b10dde 0x204604781f8901f 0x16a2390c7210ff1) (w 0x154c40048138f02 0xce41b8855d09ae 0x19241df80a50c9a 0x20562b683f08aa7)))))) (q (q (q (q (q (w 0x5341b8855d09ae 0x206631c8817815a 0x12e43ad824b0c82 0x10401e83ed077a) (w 0xce41df805b00ae 0x5ea40dc6490c9a 0x9ac246481d83ce 0x206e40d8482903f)) (q (w 0x206c1f684b90779 0x16c02b8041007a 0x1d763ae85ac9037 0x534237882187e2) (w 0x23c3904823846a 0x18e407480e50446 0xefc03a80731046 0x193440d86590aa6))) (q (q (w 0x177400445538c92 0x20c38047218c12 0x11ac2d584cd0afa 0x8fc06547018c92) (w 0x234402848101be 0x196425c872102ee 0x193402b86090e02 0x157c2df85a08e03)) (q (w 0x135c2cf84669037 0xe8438085528b3f 0x154e02b805b07d2 0x134e23184d30b35) (w 0x10401e85530779 0x154e02d805707da 0x1c06020803d0779 0x177406080c30145)))) (q (q (q (w 0x156c2384825807a 0x14762d7851c904f 0x1f3431c48298b9e 0x135c2b683ee9057) (w 0x20be24f882d8b92 0xfbc418c75d08d5 0x13342aa88009067 0x17243cd86548aab)) (q (w 0x20d61f7856d09ae 0x191241bc661077e 0xe243c6483984c6 0x20dc1ee83b89077) (w 0x154e020803d0aa6 0x3aa41bc09f049d 0xe1c074483d813e 0x8d432086390182))) (q (q (w 0x1d403982230452 0x210604e81fc907f 0x118a269c4d30ae9 0x15cc1f748438bb2) (w 0x210c268c59709a2 0x18f2421c3bf03ce 0xe1424188430492 0x20cc32c48438972)) (q (w 0xeec2a983bf1086 0x210e01e804107ba 0x16c02b83ad07d5 0x16f43bd48458aa6) (w 0x1cbc2b74847899a 0x8fc25d84829093 0x210c4228553070a 0x213641f846c9097))))) (q (q (q (q (w 0x1dec2de84cd0b56 0x197442586590aa6 0x20e2425c843108a 0x16ec246826b04e2) (w 0xae43c185c909ae 0x1904330805900ae 0x172c2c844d78cba 0x214622c884f8b92)) (q (w 0x15c1f583a109ad 0x210c42283bf00b6 0x21c06344d79096 0x210e02b860901b6) (w 0x11b43dec4370f79 0x16c02b87d6908b 0x122226bc4d70aa6 0x15b22a9c4cd0b7a))) (q (q (w 0x207c0fc47d78f02 0xf41dd484b813e 0xe2c40c48538082 0x21562b783ee9033) (w 0xefc42bc5bd099a 0x135e26b865d0ef6 0x1cc125838b1079 0x4143f2485980ea)) (q (w 0xf41dd872110b7 0x217626b805b0082 0x98242fc43707f1 0x1edc2374861832e) (w 0x164c22c48638452 0x1224266c5bd099a 0x219e1e0883290cb 0x21a6166815507f9)))) (q (q (q (w 0xfd4435c5770ae9 0x1efa437c5b310db 0x15b441585a90716 0x2941b8855d0b96) (w 0x19341a083c10c9a 0x1d763ae84748abb 0x196441f87f108e9 0x15741c383850c72)) (q (w 0x1d8e3b183f08abb 0x1fc4234884d0725 0x206440647bf8c72 0x12023f8c3850c9a) (w 0x19343f884b9100a 0xf0441a47f1870a 0xd041e087f10cc2 0x1efc32c83850c9a))) (q (q (w 0x1d763ae83ee8f7f 0x1d722d6c7710b59 0x88c32686590782 0x1efc07183870716) (w 0xee41dd87f30aba 0x1d4039803d0082 0x1ef423543bb8ca2 0x139e27380548abb)) (q (w 0x1954213808307f5 0x11ac2aa85aa8107 0x1dc614684a08aab 0x1e462358791069d) (w 0x1e6a3dec5990b2d 0x20e23dfc44710a2 0x19723f8c287051a 0x100c24247f38aba)))))))) (q (q (q (q (q (q (q (w 0x1fc240cc37d101b 0x174c1cd876b01da 0x15d42df85770ad2 0x12441a083ef0ade) (w 0x194425c8661078a 0x8fc421457590a6 0x1bfc40c82dd06c6 0x177402085750c9a)) (q (w 0x11622bac3bb09ae 0x1fda2bbc5990b2e 0xfc23f8c03f0082 0x14e629c853b0af2) (w 0x18f40a681e7058a 0x88c12282430c72 0x93431e47f78906 0xaf40a681e70c72))) (q (q (w 0x120c40cc223057e 0x1e0c2e485cb0a5e 0x9ac3fb86410522 0xeec32883c50fe2) (w 0x14d22e4c8530aea 0x206422c85cb8f7a 0x110c213849504d6 0xa1c01f80410caa)) (q (w 0x15cc1fa47f1888a 0x1fde2cb814d0b32 0x12c425a87f10905 0x135c2ba85c90cc2) (w 0x1c822bac8530776 0xdfc16e8363010e 0x135c1dd85dd0082 0xeec433864c8777)))) (q (q (q (w 0xee432885750cb2 0x98a1ddc03d0082 0x15c30480c70116 0x172616c82ee8aeb) (w 0x15141be87f185c6 0x192423585b10b32 0x20ae26b83bb075a 0x1fca41ac2d906a9)) (q (w 0x15142e447f39056 0x111c32a45458b32 0x16fc2be80829057 0x20e3f9846b0b56) (w 0x1f922bec43708b1 0x20c32647f38116 0x148629d85208107 0x65a41cc09d03f1))) (q (q (w 0x150a41fc059007e 0x30c39048438b5e 0xf402083bd0dfe 0x1934041865909ae) (w 0x21643f980c68e43 0x15c304805b0082 0x135c326837f0e42 0xeec38080830cb2)) (q (w 0x1041c283bc8e03 0x20c32c864d007a 0x100c23f47018e02 0x1934041865906fa) (w 0x151428f472189ae 0x191412585748a8b 0x19222bac64103d6 0x15d410682e30a8a))))) (q (q (q (q (w 0x203432080a50446 0xae414887210922 0xeb402c80570c82 0x1964380837d06fe) (w 0x135c1dd864d0106 0x98408345458cc2 0x16c020883f0fca 0x13f22bac057007a)) (q (w 0x8540fc47218b5e 0xeb441284910aea 0xdfc2a280c30e02 0x1d6c32684d70776) (w 0x85604186590a8a 0x12c41be840708fd 0x85425c864d09ae 0x85638080830cb2))) (q (q (w 0x131417787ef0a85 0xb8c10a83890c72 0xbbe32680830cb2 0xecc11f827b03f1) (w 0x1fcc18180c70146 0x1774304805b0082 0xe0c1c48057007a 0xbbc10a8701075a)) (q (w 0x135c04186590776 0x12d4261403d8c9a 0x15c11f827b0562 0x104221849500b2) (w 0x15fa02bc481007e 0x201401e40598b5e 0x124423d881080b7 0x16c3f3818d00ae)))) (q (q (q (w 0x20ba02bc03d09ae 0x12e433084470796 0x18e202dc03d08fe 0x1f64122863d0982) (w 0x14c440c82890c82 0x9c424785bd0b7e 0x1214111885d0c8a 0x15c02d865d0852)) (q (w 0xdac178405b8caa 0x23c017817501a6 0xd8c31c83ef08c6 0xb3416c864910b2) (w 0x165c2b783f907f6 0x16fc2bf84fd0a86 0x170c2de85af0b32 0x197401e84890b82))) (q (q (w 0xce43d34083884e 0x109c04183ad0c92 0x15c02d84150c7a 0x15e01e83bb0caa) (w 0x164a02dc3cb07dd 0x1b6c2ab40838aa6 0x63616c8175869e 0x63210ac5af0aad)) (q (w 0x12e4258418d886e 0xdae153822085df 0x19241d9c3390aa9 0x130614384b6891f) (w 0xeb402b848f0cb1 0x13da01ec03d0776 0x15405984e90b1e 0x123e25f84b08777)))))) (q (q (q (q (q (w 0x131600b801b06c9 0x1d6226bc5b709c5 0x1a2271c7db1036 0xe141b044e98c5a) (w 0x13f619d880089ef 0x1d822a1c2a90965 0x168423345458052 0xb6419d87a48aa7)) (q (w 0x15d6144820a8aaf 0x28a2bfc2710d3d 0x165e0fd81f70242 0x1222d0c42908b1) (w 0x1b822dec3b7076a 0x18c15945dd90a2 0x50437f42b3856a 0x1be402442b5827a))) (q (q (w 0xe941d181b7022e 0x19161d684970c13 0x1b6e02280430885 0x1c060f5829b04b5) (w 0x11023b0c16b0431 0x164a21fc43f008e 0xd0435444418e5e 0x1e9e1ee84b68f4b)) (q (w 0x1aaa3ecc1a904c1 0x6ec10547db884e 0x102400141bb837a 0xec2b584e08813) (w 0x15ae1e884a289c3 0x1f9e0e481c70415 0x1523f7c1ad032d 0x16fc2c4405589ae)))) (q (q (q (w 0x16262cc858c89af 0x65a2c6c84f0941 0x145420947f382ba 0x844106816108ca) (w 0x200618883028a2b 0xb720afc01902bd 0x1d40a742dd8036 0x1de03b81e880eb)) (q (w 0x5ba066c0270199 0x9c065414f8052 0x32601380c88197 0xc2063c027018d) (w 0x5c0514031804a 0x5be03c83348147 0xca03cc079066d 0x6c16f4033804a))) (q (q (w 0xb7e01582ec83d3 0x25200dc01b05c1 0x8c174400f801e 0x5960108164812b) (w 0x2da059c01f0165 0x440ad40b7803e 0x2d600f80b482b7 0xa170c4370f59)) (q (w 0x132c00142e98992 0xbb626f803a8007 0x69a01dc4dd0075 0x154418641a78a2e) (w 0xcd62d28466861b 0x69a19bc5a308cd 0x166418641a78b32 0x119e29d8502861b))))) (q (q (q (q (w 0x1492264c53b0a55 0x16fc2b444cb8b7e 0x137e2df855289bb 0x13c219bc5af066d) (w 0x16e42a644f18b6e 0x13b62d384ec8a07 0xba227ac5a709e9 0x163c17642e98b4e)) (q (w 0xe296800285db 0x22013c0270011 0x175c004406180c2 0x9601280088a2f) (w 0x22014c0290011 0x174004402b8056 0x17e02f800880bb 0x22292c6070011))) (q (q (w 0x1864004452b8c4a 0x14ee30880088a5b 0x222a6c60d0011 0x18d400445518c52) (w 0x15a631680088aa7 0x222c7c6310011 0x187400445998c2a 0x2631080088b47)) (q (w 0xc2003c00700d1 0x540194031802a 0x2e00585168067 0x1492012c0150049) (w 0x17d429540698bb6 0x14962f4852c8a2f 0x1532295c5e10a75 0x17e42a8452d8bbe)))) (q (q (q (w 0x153630185528a77 0x163a2a8c5fd0ad1 0x17942cc45538c02 0x163e2f685a28ad3) (w 0xfea004c5f10011 0x8c4162459982b2 0x89415e45a3829a 0x6cc0af45a58512)) (q (w 0x16be0fd81f90b4f 0x30c10d45b7813a 0xd8c091835e8b73 0x19b4056868e8b7f) (w 0x8c411286648baf 0x19dc11386628bb7 0x1cc01945db8bb6 0x18402e83ec8067))) (q (q (w 0x6400b81fa80e7 0x17b614d84a28bd3 0x41a2f8c7830d11 0x10bc36445f58276) (w 0x128a300c3f90bf3 0x17c62f88607851a 0xe02306c13f0195 0x1c3a308c02b004e)) (q (w 0x15a429d84730e62 0xa2412d46158aa2 0x82a30ec69f0c33 0xf04361462183d6) (w 0xf2c35946258d76 0x18963128629878a 0xd3a316c34106e1 0xc29f463185b6))))))) (q (q (q (q (q (q (w 0x14fe26f85cc8007 0x69a31ac4f509cd 0x1c28b41a78866 0xa2434b46518ca2) (w 0x3d607a86ea8e63 0x1eb61c582450905 0x9b40f1818f034d 0xa6c10641a782b2)) (q (w 0x20163be834e83c7 0x168a406c1e708c1 0x30410d481183ce 0x206e0f382bc9033) (w 0xdfa412c34709bd 0x20fe1c3882f8182 0x2523dfc4270f7d 0xbcc29e8095858e))) (q (q (w 0x14f601784e705e2 0x213619e833f0dd9 0xb721a6c34d07f9 0xeb41b288518636) (w 0xe9c04485f490a7 0x214c09080490df2 0x124c0db84c50c8a 0x2002090c3ad092e)) (q (w 0x182424944c58656 0xbc17945f5892e 0x191600380288c13 0xdc2429c14b07e1) (w 0x18d405a48598672 0x5e231ac20d0fce 0x5f20dfc1bf038e 0x191242ec06d00e2)))) (q (q (q (w 0xce435d486785d6 0x128c052872290e3 0x146e28d85cd041a 0xdb2391c3cb10b1) (w 0xf643a043238646 0x78e0f581e28e83 0x2166011801d05e1 0xbc178809505e5)) (q (w 0x21ce09d83a6812b 0x116243ac0f10735 0x21cc1d148778856 0x21e619c836c90e7) (w 0x158e2b1879310b1 0xd0c1b6437586ea 0x21ee1d683608687 0x2d243ec38706c1))) (q (q (w 0xb941a1487f80fa 0xd0e26a857885cb 0xb0a440c31105b9 0x22161188883829a) (w 0x1262443c8490911 0x111c2504889884a 0x8c00f83729117 0xa7422784a0911b)) (q (w 0x223e0388460853b 0x171a448c6ef0669 0xce42b244c98992 0x224e19d839a8acb) (w 0x622179c06d05e5 0x31a44ac16b0486 0x114425b4897826e 0xe141be489987ca))))) (q (q (q (q (w 0x1384284815a9137 0x142644883f889c3 0x86404382a50191 0x164a448c23f0e06) (w 0x7443f7489d8ea6 0x11b244fc26304ce 0x6ac13448a18e22 0xc6c02441ab84c6)) (q (w 0x125c249827d04fe 0x122451c121075a 0x7f2452c2810506 0x27c0fc48a784d6) (w 0x17c2455c24b1153 0x4d403a48ad8796 0xd0e1a182be826b 0xe92457c32b074d))) (q (q (w 0x22c603a8131026a 0x1baa459c59f0b75 0xfba45ac2db05a6 0x21ac3e64887910e) (w 0x21ac3f548b78b8a 0x10dc24485c51173 0xb6440283ee9177 0x4cc03a48bd8672)) (q (w 0x169245fc0eb01ce 0x1ef423145a583ce 0x39c05f80749183 0x1cb429840bf81d6) (w 0x230e2a385368e5b 0x9960a0813b04c9 0x1b62462c46f0aa1 0xa4410548c78682)))) (q (q (q (w 0x232e0a6852c9193 0x122a466c3ad06c9 0x51c1f848cf84e2 0x11341e7849e91a3) (w 0x235608887f891a7 0x235415f810d0ff1 0xb0c08782bc91ab 0xa7e14f856a91af)) (q (w 0x12322b5c59f0b51 0xb2417e47a98f52 0xdce409837285fb 0xa84106812d0945) (w 0xa8622386fc825b 0x1212409c3c10eb1 0x4cc06648d9882a 0x236e0b484128267))) (q (q (w 0x1e1246ec7130f09 0x39446548df8b9e 0x7f413582bf0286 0x5c00a80050032) (w 0x3962f2820d014a 0x92c13587cf0a59 0x232e2fe81fb03fa 0x14b4470c8b90a6d)) (q (w 0x1400c81fb0496 0x1d3c46280e5002e 0x39600280e50a66 0x14cc2da846d1195) (w 0x64072851d0a42 0x17a2072c017000a 0x39607288c58446 0x232e29588110a59)))))) (q (q (q (q (q (w 0x11b42fe82490496 0x17042e3874f09aa 0x7f413581fb118a 0x207c00280170032) (w 0x14940fe827b0aa6 0x1400c80e50512 0xd3a072c5e5002e 0x229c246481f85a6)) (q (w 0x232a471c0170032 0x7f4124824b04d6 0x135423685fd03f6 0x238c2e085c70e9e) (w 0x1446280170032 0x232e13d81fc8bfb 0x154a472c0170032 0x7ac29288e50bfa))) (q (q (w 0x39600285e501ca 0x145628e85610a29 0x53415f886d0a6d 0x14b40fe826b118a) (w 0x5c00c81fb0496 0xefc29c45fd800a 0x180c0a684b5058a 0x79c2fe82870522)) (q (w 0x11ec135852b0a5a 0x7ec0fe82490496 0x179400b80050032 0x238a072c0e5118a) (w 0x154c23985ab0e5e 0x149447280e50aa2 0x14e600285e50512 0x17f600b801903f9)))) (q (q (q (w 0x61c05281610421 0x17842ef824701c6 0x7740f38143029a 0x17f413582bd057e) (w 0x16a42da86e909aa 0x5c00a801908e6 0x154429c85e5118a 0x229a00ac00501ca)) (q (w 0x137a00bc0170032 0x12da00cc1ef067e 0x72c03b40e5854e 0x178620a88948a73) (w 0x17961a083c106e1 0x128a2fec2870435 0x2942fe460387aa 0xd041ea83708bfb))) (q (q (w 0x2256062822090db 0xdb2453c2750919 0x3221b6c3410782 0x13540b948e3826e) (w 0x8ec29584750b6a 0x2314002823f0aa2 0x5342f48015002e 0x1411e85de800b)) (q (w 0x342002c0150bd2 0x55c3754015815a 0x230429a401782b2 0x7f4124815e81a3) (w 0x5ce091815983f2 0x18422efc1190211 0x6c403b45e9870a 0x17a600285e88363))))) (q (q (q (q (w 0x127a375c56b08d5 0x1402443d587aa 0x139600284e48093 0x16f22cbc0050b2d) (w 0x1401545bd800a 0x184600286108057 0x182014c0050051 0x140134061800a)) (q (w 0x176002805c804f 0x17a039c00500e5 0x14322405f800a 0x219e00288668c8b) (w 0x22922fac0050be9 0x1445148a5800a 0x228e0f284da800b 0x230631c80070a59))) (q (q (w 0x8ba457c8af0749 0x1a52462c46d0dee 0x15a22bac6a30aea 0x122320c641000e) (w 0xe92472c31d024a 0x116a080c3df0202 0x1c460f3846d0e22 0x122473c4150e2d)) (q (w 0x7dc474c27704f2 0x23b6213841e91d7 0x1a22477c27b04c1 0x27c1b048f184e2) (w 0x3a404380cc91e7 0x1c4c39f40e981d6 0xfc02084ce8e7f 0x1cb444248f580ae)))) (q (q (q (w 0x92c31e863903ce 0x197424182870492 0x1004259472d84d6 0x1cb647a847f0e5a) (w 0x564390808f01ad 0xfc01784630b2a 0x79c0a6863d086e 0x924125863d0c72)) (q (w 0x23d432e84830446 0x22743e246398e5a 0xd7c32484590c7b 0x10421b865505ba) (w 0x18e4330882b00ae 0x116444e83f88c73 0x133c32e472d85b2 0x15c01f80410c72))) (q (q (w 0x18e608283a6899f 0x1f4247ac1550f95 0x1cb441586610972 0xfe437785c30caa) (w 0x133e26785d905b2 0xd7a2ecc3eb06fd 0x15c267864905ba 0x1ac40444cf8082)) (q (w 0xd1432e406b8caa 0x20ac3878661068b 0x1bbc396826b0b86 0x5dc035842702b2) (w 0xe1432486550886 0x133c02b803f0082 0x170c38783448cc3 0x9ac261806b0dde))))))))) (q (q (q (q (q (q (q (q (w 0x1954221817702b2 0x133c02b803f0082 0x1ec201fc6610c9a 0x5dc1b24057886e) (w 0x5d6214817480d7 0xd920bbc4370f5d 0x157432c4345813a 0x1ac1af44c3807e)) (q (w 0x133e04f839280d7 0x99a326c42f07f5 0xf40354661820a 0x10416e84c30cba) (w 0x1060cf82bc807b 0x1f3a035c08b0749 0x5141f8419f846a 0x7ec0438596828b))) (q (q (w 0x197621387c88987 0x19543d7c4270f71 0xfc32c803d0c92 0xfe13d8888807b) (w 0x1d02324c4470ee1 0xc8a32ac7810e26 0x7844514323864a 0x53439e88148cb3)) (q (w 0x237a3a0c3cb0522 0xf143c147d18ac2 0x111c2c6880a9057 0x222621d87c08b1b) (w 0x7da451c23308d9 0x23d41fd48df82aa 0x128a47ac42f0e1e 0x86a47bc3d1052a)))) (q (q (q (w 0xfdc23148f9847a 0x210c3de817d0c12 0xfcc2b885730a22 0xbc118814d03ce) (w 0xfde0aa87c882fb 0x5441fd48fb884e 0x8d4437847491fb 0x228411b486f829a)) (q (w 0x522480c23311ff 0x1d4c1fc41498512 0x241613d84989207 0x7ea483c3390319) (w 0x3aa484c09f048e 0x8f410e490b8712 0xa9c10c490d8182 0x24461e283ee921f))) (q (q (w 0x1abc36787230d71 0x151601e85449227 0x225a471c08b11c5 0x4400b48978116) (w 0xf408a80488023 0x191601e8644802f 0x72c0c541d783ae 0xf400385528397)) (q (w 0xc9c187816e922b 0x46418b83bc82df 0x5be0b783a90746 0xc3e01e8007004d) (w 0xef218bc08b020d 0x46408343278086 0xc0a48bc3a90746 0x22dc24449198626))))) (q (q (q (q (w 0xce40f5856a916f 0x4e41d2447188e2 0x4dc18b456b8282 0x155619d8554862f) (w 0x88248dc453096d 0x1c292491d8186 0xa44253491f807a 0x8fc04385ae9243)) (q (w 0x21c06349238e06 0x249e2358692924b 0xe8c08cc119062d 0x7fa494c3a90e1a) (w 0xa12495c1b7036a 0x24be0d9892d824a 0xd92474c03d11d1 0x1ec2498c31b063a))) (q (q (w 0xf8c27447b1885e 0x7f2274c03d07c2 0x229424a8933836a 0x3bc2734935807a) (w 0x47c1b040ef8076 0xe1c1b1411f813e 0xebc1d58048926f 0xac2094939807a)) (q (w 0x24ee01e8645000e 0x99c13081390bbd 0x12601e80488bbf 0x1392018c03d0061) (w 0xf42de44e5807a 0x1e01e80068b7b 0x482433c03d10cd 0xf42fa4121807a)))) (q (q (q (w 0x229601e88a48beb 0x23aa002c03d0009 0xf447248eb807a 0x17342658700807b) (w 0x7b40b188c891cb 0x69402048c9844a 0x7dc41b81fc8083 0x24f617b84da906f)) (q (w 0x9f613f827d0091 0x98413382ab0211 0x24fe22984b284ff 0x250633e88110cd5) (w 0x1ad24a1c1e71109 0xab448d4945884e 0xb644028802928f 0x124c1da88a4900b))) (q (q (w 0x8d43374949892a 0x8d411486649297 0x253e19d8826929b 0x11aa4a8c7630ed5) (w 0x1d21b9c33906e6 0xc3a089c0e30226 0x8624a9c45108a6 0x57a4aac16d055a)) (q (w 0x165e2cb80a30086 0x62c0c481af00ed 0x1d2e3a58942835f 0x2da4abc4bf0969) (w 0x219c1c140b780fa 0x100c1c1486782da 0x1c00449599276 0xbac003802a92b7)))))) (q (q (q (q (q (w 0x257e11d876092bb 0xf9c06284110705 0x258606183828823 0x19d24b1c0070a99) (w 0x259e1df89659046 0x2252061c0c3004d 0x24740134895855e 0xf9400349698442)) (q (w 0x3144a9496b92c2 0x25841f3896a818b 0x1326264825a92a7 0x1c324b4c16d12d1) (w 0x8cc40d496b804e 0x3d607880f49037 0x118a4b6c4170825 0x27c49b48a19142))) (q (q (w 0x25be0ae81fe926f 0xd8418c85bd114a 0x25c61c38937013e 0x167a4b9c38711e5) (w 0xcec359497583e6 0xe9a403c807069e 0x1b72457c8af1002 0x142214bc2970532)) (q (w 0x22c0664299884e 0x111c29d40cd826e 0x25e612f849892ef 0x28a4bdc22f0d69) (w 0x25f60fb81fd048e 0x124a4bfc65d0d8d 0xf2c35b4981897a 0x1b3c1e586b89307)))) (q (q (q (w 0x261e12481f6930b 0x1b3c23586f70c01 0xce434c46018d9a 0x8bc36349898d36) (w 0x217e3a9885f1317 0xada4c6c115020d 0x250a4c7c06500ce 0x109c363499189aa)) (q (w 0xbc3aa4993886e 0x26561bb82de8eab 0xa1602280470509 0x217e235885f0b55) (w 0x26324cbc5c3119d 0x1ecc365498d8112 0x1d3c397846b0d8a 0x180425185cf0b9a))) (q (q (w 0x1ac402b86ce8c03 0x266e44083a29333 0x1a824cec24703f1 0x26724cfc69f118a) (w 0xe4c4b682dd050a 0x16ba142c3610806 0xa141b0847d082a 0xf742a28139131a)) (q (w 0x4e44cd83e1095e 0xe8a142c1e9115e 0xd824d0c0671002 0x25b24d1c8af131a) (w 0x268c1bb83790eca 0x25b41c2875a92db 0x268403383ed0976 0xadc15981d903aa))))) (q (q (q (q (w 0xa1614281e90ad6 0x19c24b3c9670d99 0x1d3c26a84750f9e 0x259c25185cf0baa) (w 0xfb41c3821d0446 0xadc159806703aa 0x22041d183bf095a 0x45c43d831708ee)) (q (w 0x22bc249826b131a 0x15ac14382850932 0x184400428583d2 0xa1c16686008567) (w 0x17a403942b7877e 0x14aa039c2a7056e 0x22ac20a88c11286 0x13542d8846b09d2))) (q (q (w 0x10bc1fc85850dde 0xaa437189150a76 0xae215bc3a3050e 0xb3403982b700be) (w 0xe8c12f84990ad6 0xa1445781050566 0x5744c3407383d2 0xa1603382b084bf)) (q (w 0xade003832b0c71 0xace37882b30745 0x1b2a2c2c8e903f9 0xb72300c85f02ee) (w 0x10bc0e147cf8632 0x245427480070a76 0x1ce3e780728387 0x4f409c808d00b9)))) (q (q (q (w 0x22ae11e81fa90bf 0x7ea3a5c2350e95 0x4940fe49678476 0xce435c41238246) (w 0x1ecc2bf496d8d5e 0x1c083457f891a 0xf841f181c2930f 0x6e1d6801a8387)) (q (w 0xe8a4d0c28d0d3d 0x268e44082dd0632 0x39a1b4c36909bd 0x4ce07585b70266) (w 0x26324d2c4050441 0x22bc43d89a78276 0x26ae14d868a9353 0x26b635a89a10ed5))) (q (q (w 0xe9a4d7c2890d29 0x1a224d8c3a3134e 0x12fc25949b38522 0x18061668600936b) (w 0x7ea4dbc15d03ed 0x66412381db0302 0xb7420b8169008e 0x45c1c984a9130e)) (q (w 0x7a424c887b0926 0xf7440083a71362 0x6c4cd807307c2 0x6c4c041818c02) (w 0x16ba0c0c1810c02 0x21c0134199849e 0x93e452849883b7 0x60443980651001))))))) (q (q (q (q (q (q (w 0x137a00dc6010036 0x7ac349418183d6 0x2606144868a8c03 0x204633488110cf5) (w 0xe941d383e11001 0x26ee11d81f69373 0xe0a438c8710d61 0x260c36649bd826e)) (q (w 0x1cc639886a49307 0x87a4dfc08b004d 0x16ba10fc645061e 0x1944c649c1847e) (w 0x20064d888af1002 0xd824e1c16d0431 0x11f42d749c59362 0xc6420a89c506b6))) (q (q (w 0x6c0f4888105ba 0x271e14886928037 0x2694130826b0c29 0x9c02f8553032e) (w 0x220416e8639008e 0x185600d890500e6 0x14b421b875507f1 0x27420a852b0aa6)) (q (w 0x2414166836111e6 0x269600d81e90c2a 0x7ec023841502bd 0x26941ad847d05ba) (w 0x161230ac1e90c2a 0x24e43ecc8e90fb2 0x7a430a831906ba 0x1a4200dc01b00e6)))) (q (q (q (w 0x1e0c34840738522 0x185611486d283d3 0x1cb2369c79b03d1 0x11524d2c427088e) (w 0x208c33949c98662 0x1a140be86729397 0x1eae3d5853a939b 0x1cc24d7c9af0d45)) (q (w 0x1642b849cf851a 0x99c0e8819693a3 0xc4c47489d384c6 0x11c19349d58752) (w 0x275e0d58938864f 0x133e1af84cf06c9 0xef24ecc0070aa1 0xea449c81250626))) (q (q (w 0x41437881ab04c6 0x4144ea86f093b7 0x1e263c484a093ab 0xe9215bc2b70de1) (w 0x271c36649dd9272 0x277e05c8026938f 0x1a624f0c5890ba1 0x8d433149e38ee2)) (q (w 0x1cbc47a49e58466 0xc8417e48f58ea6 0x27a60d4815e93cf 0xf4436e88a7098d) (w 0x1bc1fa48a7879e 0x6f40e2817893d7 0x14aa0dec1bf0942 0x1c416141c5800e))))) (q (q (q (q (w 0x6ac4ee49ed80de 0x18418149dd8206 0x26de13b89b693df 0x22920e8c1d104c5) (w 0x25d437649f18762 0x25d63e0884d909a 0x7e24f9c33f001d 0x24e208dc11b023a)) (q (w 0x1e3c344492b9256 0x26c41b2478f8ee2 0x9ec452831b062a 0x26c61d684970926) (w 0xd922c5c7950b15 0x53400a49f5931a 0x27e6337869113ef 0x11ac2d5872f0afd))) (q (q (w 0x27f615684b293f7 0x1ad23f2c9870fc9 0xe844eb49f993f2 0x27fe4cd84ce93af) (w 0xe8a500c1f112e9 0x27d41d24a038602 0xd9409c898c93eb 0xc4c1d44a05874a)) (q (w 0xaac4ed805c940f 0x266e4cd89f49413 0x1a02064c23d0191 0x5744dd4a0b901a) (w 0x283e2728491141b 0x1902500c2d31401 0x45c0244a118512 0xa1603282849427)))) (q (q (q (w 0x1a2434d89f70ccd 0x2856114869093ef 0x19ba50bc2811419 0x202c33c4a19829a) (w 0x233c14484c89437 0x96a138c1eb04e2 0x161c2c844c98a4e 0xe8c08c83a8919f)) (q (w 0x17d61d685f48233 0x19324d5c9ab0d31 0xe2c0994a1d82aa 0x1c0a099c09f0496) (w 0x287e15781d7061e 0x1f92510c2d90d61 0x288e02e806100be 0xfea284c2d90a11))) (q (q (w 0x109c2c643fb913a 0x2896213880a8b1b 0x7e20dac1b503ed 0x93424246f58dea) (w 0x4540514a278712 0x89c1c840a38112 0x8fc240411583d6 0x28a612584848723)) (q (w 0x7e2515c285096d 0x5540ff4a2d812e 0x3e628280f883ff 0x16a517c4270e59) (w 0x1a7a518c5d310d6 0x92c3c34a33945e 0x28de1e688d0946b 0xb1603780710589)))))) (q (q (q (q (q (w 0x6760ce81a308c5 0xbf201ec1b70079 0xcbc4ca41a38612 0xc2618489e685fb) (w 0x273a4cac3ad06bd 0x94445649cf84a2 0x22b61ee892884a3 0x1f621aec35d1001)) (q (w 0x76450f47d9808e 0x24a602389349003 0x265249ac30f12b1 0xf6439f49599352) (w 0x1cfe19c880487b3 0x1862089c98d0225 0xcec1cf461988ca 0x25c61238970900b))) (q (q (w 0x25624b4c2ad12d1 0x8cc3884959875a 0x26a6003858e8e23 0x279e18786450e05) (w 0x181a284c4270a11 0x13e400a4a1f9462 0x13e60a68227022a 0x12d2518c1e108b5)) (q (w 0x118251cc3e30556 0x6ac0cb4a3b8cb2 0xc3c1b58640947b 0x6cc330436b8c8a) (w 0x19ea51fc9e902be 0x290635886ab0b1a 0x28da521c1ef05d1 0x1fcc4f44a3790d6)))) (q (q (q (w 0x9c014821c8fe7 0x291e2a2821c948b 0x147a0e6c1cd0315 0x109c348451f8f7a) (w 0x19bc0be86809493 0x293650c83f29497 0x24661d489190749 0x19e2527c645035d)) (q (w 0x7441334a51901a 0x914523881883a3 0x9c1c14a478182 0x194c26d4a538056) (w 0x1b1a26dc5f70c4e 0x295636786850b1a 0x1a2a52bc0a304cd 0x26942c74a598e5a))) (q (q (w 0x1bc22a6c53b0a9a 0x296e2a6885b0762 0x153252ec4470d55 0x276c2a64a5f8de2) (w 0x6ac2724a5b94b6 0x18408289db0de2 0x278425041ab94b6 0x276e2238427083e)) (q (w 0x216a4f0c1d908a9 0x297c082885b940e 0x84c0fb4a078a9a 0x10144914a5b8826) (w 0x296c530c41514bf 0x9f433081a90572 0x19c03281ab09ca 0xca419686f10626))))) (q (q (q (q (w 0x281c03081050752 0x65c09286608357 0x6ac092c327077a 0x41437883a90626) (w 0x65e503806700c2 0x6ae082885b0de1 0x1b3c34a829114a9 0xcb63e286c884fb)) (q (w 0x1c4c36986618d62 0x216e2e085bb00b2 0x122a503ca3d04d1 0x1aaa13ec27d10b6) (w 0xa4434a448b8b92 0x28f60318a0690b7 0x27240e9877700bd 0x17c0e787769393))) (q (q (w 0x27264e4893b0826 0x27242a289e10825 0x12ec2488a5a9393 0x5ac1098a3f0902) (w 0x41415b8a070572 0x19c19880610826 0x121215bc1971392 0xddc0e8808d03ea)) (q (w 0x24ec1f6810506f6 0xadc205832f0056 0x264c13e41f5832e 0xade15c8a0684fb) (w 0x65c1df827b04f9 0xadc0e8826b082a 0x9f60fa854d020a 0x153215bc9a50cdd)))) (q (q (q (w 0x7d60fa827d14c2 0x7d408181411479 0x11145174197832e 0xa42c7841303eb) (w 0x246a13ec53b0056 0xbbc092437b8552 0x1c1d484510602 0x65c1bd81050de2)) (q (w 0x1536517853a824b 0x24540bac33902e9 0x184177800905b2 0x100429d8a530b1e) (w 0x2726092819706f6 0x9f208dc11b00e9 0x1532092c1251392 0x9f64d4893b088a))) (q (q (w 0x65c09283e100be 0x13543fc89409393 0x1c3c2e085c7042a 0x1fe616f84128b8f) (w 0x114c1548777039e 0xf841ee89c9000e 0x8da3bbc197024a 0x109c44ec7c5113a)) (q (w 0x26a40e2853b1283 0x19ec0be86689393 0xf8402f89c893c3 0x65c0928777082a) (w 0x27342e38a4a9393 0x7ec047809713c2 0x24fc13584b908f2 0x1c51f81d10552)))))))) (q (q (q (q (q (q (q (w 0x1ddc20a89c9020a 0x4941df83dd07c2 0xaac51e4125832e 0x4960cb81250206) (w 0xa402f84550825 0x165c2d744558056 0x171e21f801a8b2f 0xd923bbc3e10ecd)) (q (w 0xe2c3c649b99372 0x2726428801a8f1b 0x1a5433984f90d71 0x6c2424a3f8d46) (w 0x24ac1c5824b0daa 0xe2c479809f0496 0xac42a281ca8dab 0x75c0e641cb850a))) (q (q (w 0x284448f41cd949e 0x24ae2b783f483af 0x24aa508c0070049 0x238c5034a55829a) (w 0x296e153821b12aa 0x291404384050439 0x12c2202c48506c6 0x11dc3bb84b51002)) (q (w 0x29860b581ae9003 0x2912531c9ef122d 0x251c4008a610b6e 0x251e156893e9003) (w 0x2916460817d0389 0xefc20a8477128e 0x87a530c3e307c2 0x298424084ad1386)))) (q (q (q (w 0x101440083e107c6 0x171a202c6d50062 0x86a400c48510f6 0x238c5308481095a) (w 0x20041ab88af0746 0x296c202888106ba 0x154a202c23f0daa 0x23ac2db815505c2)) (q (w 0x23644ca835f0756 0x1bc41ac808c85c3 0xa40828a090196 0x105424084b9035e) (w 0x142c06940cb86f6 0xbc056842708c6 0x14b40f38225011e 0x14ac2b485af0012))) (q (q (w 0xb8406585b70a76 0x2620286d50062 0x5a4065c2fd0825 0x236424084a9149e) (w 0xefc52240d3882a 0x17c0d7c3e307c2 0xf841f180d30b6e 0x2636a80090062)) (q (w 0xb864e688570afd 0x2417084b91361 0xf841f180d3077e 0x1fe217ec6d50062) (w 0x246c25881d508ee 0x28aa285c7e508a6 0xeac28547e588a2 0x10143f289f5075e))))) (q (q (q (q (w 0x1336266857e875f 0x27da285c3590b5d 0x23b427d8589132e 0x13e433744fb8f6a) (w 0x13ec34886b50d3e 0x11144c98a3f0bb6 0xbd425a84b70972 0xd941d18a05011e)) (q (w 0x1b5400484050a16 0x4e448c44fb85fa 0x16dc511450b896e 0x13ec1af85bf0756) (w 0x116227dc2fd0012 0x1a8c33981150a3e 0x111426686950d72 0x12e44c9850b099b))) (q (q (w 0x105446c8481075e 0x1b5417e87e509f6 0x171a004c009080a 0xbf624184850972) (w 0xf8401880d30b5d 0xd5c1ad88730746 0x2444082fd0716 0x9dc0d482668013)) (q (w 0x150c49d40d38b0a 0x114c12481ae8353 0x11ec23e82fd8352 0xebe1f183e10716) (w 0x92413b81d1035d 0x1b541af83a11272 0x24aa0d7c009075e 0x14ec13bc14d0f6a)))) (q (q (q (w 0x17d40d588c1122a 0xe2c23d87771472 0x154a1d0c37b0012 0x27429d852d04ee) (w 0x13ee0a582be875f 0xe841b18995075d 0x32a0d7c6d5035e 0x12cc1f182b103aa)) (q (w 0x13e448f40cb8962 0xe86320895b1182 0x4844c984cd0195 0x10141c5847b08fa) (w 0xb821d7c1af0012 0x6bc00483bf0492 0x288a170c3af132a 0x16fc0d782e1013a))) (q (q (w 0xebc1af83ab06c6 0xbf415941af8daa 0x11f41ab87771472 0x6bc004838b08f6) (w 0xb861d582dc8567 0x11fc25480290825 0x6c002843e8053 0x18e4014400588f2)) (q (w 0x22041f082df05c2 0x240d780050566 0x32a00dc1af1346 0x11423d898708a6) (w 0xb8416e88af138a 0x220420283e107c6 0x240d780050036 0x1842002c1af1346)))))) (q (q (q (q (q (w 0x226c17583850356 0x11418b400987ba 0x6e08c83031232 0x1bfc44d82eb0012) (w 0x14aa002c00507ba 0x1c5088a4f0e22 0x6a4222845309d2 0xf841f184bf1326)) (q (w 0xa61d684ce8013 0x275a004c0050012 0x12fc0d484cf095e 0x32e00283e307c2) (w 0x23341c980e10011 0x2600280cb132a 0x32e362842f0d95 0x245423987b70a75))) (q (q (w 0x12fc51c864113b2 0x123c22881ab06f6 0x1eac48a40e1800a 0x264c43286ca8233) (w 0xa400480e08353 0x162c37d4029800a 0xdaa070c9d9122a 0x394153845113ba)) (q (w 0x24014837b0402 0xa637880608013 0x24ec25484930385 0x2144170863900be) (w 0x141f083e3098a 0x244d18009059a 0x133c1d684be8013 0x6be00282a9127e)))) (q (q (q (w 0xefc0d7883309d1 0x6be00489c9000a 0x27bc25b831512f1 0x38429d41c38802) (w 0x70c247844508a2 0xe9437882f50206 0x6bc1bd80090746 0x40c08c4009800a)) (q (w 0x11440d481ab1232 0x241d6848f088a 0x2600281af06f6 0x1f52070c9c9099d) (w 0x13a42228119884e 0x1407041af800a 0x20cc44386ca81c3 0x3840e1c3ad1326))) (q (q (w 0x1692070c005077e 0x1a4c21382370b96 0x267c3ae86c50d06 0x4d413580e30446) (w 0xb3442880fb0932 0x23344dc8033019a 0x104c04c816902da 0x3841df845300be)) (q (w 0x25641c983e105be 0x14ea004c0050012 0xf8449d8007035e 0x15144da409987c6) (w 0x26422980090826 0x141f083e305be 0x5a43fc400981c2 0x70c004409988a6))))) (q (q (q (q (w 0x27fc004c005077e 0x281425b40e1800a 0x3841d6848e81f7 0x6a2004c0050012) (w 0x2409ac4450faa 0x1407083ad1326 0xac43f280988013 0x24ec194841281c3)) (q (w 0x12dc07082ad02d6 0x1f940ea87f881c3 0x294a0b4c4b70562 0x3ea0d4c3dd0de2) (w 0x26f44cd40fb87ba 0x22040d480fb080e 0x241ee83a3074a 0x264c09a848e81f7))) (q (q (w 0xeb409ac00907ba 0xa207dc00501f6 0x1bcc247893b075a 0x6a61ee837b000a) (w 0x11440d7c1ab14a5 0x2407d83dd0352 0x27d40808a5281f7 0x241ee83a31102)) (q (w 0x1409a400981f6 0x298a002c009075a 0xf7417587e512c2 0x3ee46784588013) (w 0x20ca080c1470cb1 0x1fac3394135877e 0x70e1fb81fc8353 0xace12788a51265)))) (q (q (q (w 0x560a682270029 0x41e022805d020d 0x24ca170c3291231 0xb841d4403d807a) (w 0xfbc4e887c485fb 0xfca18ac6c50d5a 0x40617384630202 0x1409a83bf0629)) (q (w 0x26620a8098826b 0x26433d84d1046d 0xeae11f895486af 0xefc355842706ad) (w 0x1409a83e107ba 0xebe4a0867886af 0xfde0f583390a11 0x109c1fb889d0ced))) (q (q (w 0x58c17386de8803 0xb9443c87d3015e 0x158426a820d0416 0x8942ca859d0a3a) (w 0x10044a0867c82c7 0xd5c1d58099075e 0x141ee83e1024a 0x27c424a42e5826a)) (q (w 0x10944c984b90926 0xa240f5816308c6 0x1a040f383ab0d22 0x6e41f083bf0132) (w 0x1a7c32986270bee 0xf7435a8005024a 0x58e1ab813505ca 0x5d2172c2d90f39))))))) (q (q (q (q (q (q (w 0x7c1dd417585b2 0x1c3e2853a86af 0x8a423785ab0ea6 0xeee38f81c4875f) (w 0x26a415881f50965 0x1c002853b024a 0x12e40b183e307c2 0x19141878703026a)) (q (w 0x4d41f083e302c6 0x4d44838914826b 0xf8c0b189a912b6 0x4d600283dd07c2) (w 0x16a437483690419 0x8a423788330b56 0x1a640b1c68b03d6 0xa1c1bd80050d5a))) (q (q (w 0x7d609a891b055a 0x11c41b4c7c50d3d 0x8a423785ab0ea6 0xf863d7869087bb) (w 0xdec002831507ba 0x7d409a891b055a 0xf7613684c6862b 0x131c0ce843b0f91)) (q (w 0x1ef42d587190c62 0xaf20cec46f0b62 0x27b432c84c704da 0x27b40ce86dc87c7) (w 0x135439c888d11aa 0x16a42da87190f02 0xce4114846f0b56 0xf8a0cec3c9079a)))) (q (q (q (w 0x23ec348440191aa 0x88c4a6809703f6 0x1c6426a86310802 0x1b7423585ab0b6a) (w 0x1a2430985e30c7e 0xa1c0dc805f033a 0xf241e68339055a 0x7ac28486c4833b)) (q (w 0xc540ce86a10d26 0xdec0fa8339055a 0x12da0cec1351236 0x23ba0dcc2a9026a) (w 0x6e615481b903a6 0x8820fac8771475 0x1b72064c2190192 0x255a18ac7390802))) (q (q (w 0xdee0dc81350552 0x213412d826f0f81 0x188448c88fd01da 0x13543ef82db05a6) (w 0x23143a984cb0dd2 0x16a42da84270cba 0x8a40f5846f0b56 0x246c14382ad0d1a)) (q (w 0x187c32585ef00ce 0x1a6c35a80050d4e 0xf261bd819d026a 0x19ec406841b046d) (w 0xbc40168113048e 0x132c3de879304ba 0x7ac23a85ab0b62 0x1a64355868b0452))))) (q (q (q (q (w 0x1ebc245402d81da 0xb423585b10f26 0x1c341bf82e3072a 0xa1c156801b1232) (w 0x19c09a80051236 0xb61e4837b00c6 0x160c38685470fe1 0x1ab403387c50036)) (q (w 0x67435b86c5000a 0xb601681b9026a 0x4d44ab81d9091d 0x11e42d7402d805a) (w 0x12c4156809902d2 0x263403384531236 0x4d4092891900c6 0x2660338005005a))) (q (q (w 0x11ec01881cb0b5d 0xdfc4c684770712 0xab4033801b1232 0x114c092891b0962) (w 0x4d404c800500c6 0x15344d4402d805a 0x44e08c86aa8133 0x1cea0b4ca4914b1)) (q (w 0x1404c81038206 0x111409a81ab005a 0x67609a84b708a2 0x172451d82e712f5) (w 0x6ae447875705b2 0x23c12380150cd1 0x5543a888cb03ee 0x1a2c235865d0b66)))) (q (q (q (w 0x9ec35686a70d56 0x7e407480a2802b 0x1d44be8183030a 0x27e2074c0fd020a) (w 0x16cc3a987510f8a 0x181436240fd8b56 0x3f607e846b0d6e 0x7dc0478223048e)) (q (w 0x3a413387f31196 0xb420b827b002a 0x141c6819d0556 0x54480867a81d3) (w 0x5635686ab084e 0x1b44123808f01f9 0xec40ae88eb01a6 0x18401489d5020a))) (q (q (w 0x1409a801504f6 0xea41708412802b 0x540308105029e 0xb40ce82ab1276) (w 0x26200ac13501d2 0x11142288029800e 0xb400280150133 0xdaa00ac19d0556)) (q (w 0x39415384510206 0x4d401680150402 0x3a62248118802b 0x8c00f83730c3d) (w 0x1a7c144869081fb 0x1a644c081628207 0x8a43fd41058d4e 0x19044ad891f03d6)))))) (q (q (q (q (q (w 0x203c11483e0829f 0x1f9c191831482c7 0x6ac0f582890672 0x1e0426a863111aa) (w 0x1c643de87930dd2 0x16c42d485b50ea6 0xce4144846f0b56 0x1ad434f8691142a)) (q (w 0x49c0b186270ca6 0x1f940168105029e 0x4160028015026a 0x1b1434983f70d41) (w 0x5408286ad0d6e 0x235c4ba4105800a 0x55c1698287029f 0x32431881e7034e))) (q (q (w 0x14ec295865d118a 0x1ce4446871f00d2 0x1c187891f0672 0x16c44d4895b0c8a) (w 0x16a43c085ab0e32 0x32623785b509aa 0x16ac3a983690d31 0x6c40c3416388de)) (q (w 0x26ec11d84c301b2 0x3663b2816b12ce 0x3640c1c2370cf5 0x1aac213865d02aa) (w 0x61623785b10f7a 0x1d94507806b00c1 0x1f7c500406b8eee 0x197446285010ff6)))) (q (q (q (w 0x1ce44f687530b52 0x1c642da84d511aa 0x53a0cec46f0b56 0xb4c0f381a702ae) (w 0x25ec33e865d0a02 0x16a42d8819d0bde 0x13544f685ab0ea6 0x53e07e846f0b6a)) (q (w 0x7dc0aa81bf1475 0x1f040a3823d00aa 0xb0c135826d0cde 0x1d2c19c88d50c62) (w 0x17dc35a81e71036 0x1ac07e814f0d02 0xa1c4f68163030a 0xb418f8451096e))) (q (q (w 0x1c640828015026a 0x16c428987bd0b56 0x1423785b509aa 0x109c4af8a1a81fb) (w 0x9543fd414f8d3e 0x11bc2d584d70dfa 0x58c512867c82c7 0x11142d887bd12be)) (q (w 0x282a0b1c46f096e 0x16c43de816312be 0x11bc15784b7088a 0x61605e88f882c7) (w 0x257c340874b0cde 0x53c08981630232 0x32415784b7088a 0x11bc2d887bd01fa))))) (q (q (q (q (w 0x41400a8135005a 0x55406c40c9800a 0x198a06cc67b0cba 0x87c4af821b017a) (w 0x3f611184b708a2 0x1ae3b2806b061d 0x36600287af01b1 0xabc06c806b0d01)) (q (w 0x32411a823301fa 0x326082802d026a 0x1ae4af82af00d5 0x51c1618a370a6d) (w 0x18c438d850081b3 0x250c12985a281fb 0x135437e81850ce2 0x202c2c9859d09ae))) (q (q (w 0x109c15784b7088a 0x235c1f1411383ce 0x14cc02c87c48233 0xce407e86dd0232) (w 0x1bf206cc1e701b2 0x112c0c8880b119e 0x25c2a840fd884e 0x1244501411983f2)) (q (w 0x8c43388119114a 0x130407e80d90446 0x276418f84510eee 0xb403586830226) (w 0x195c31585fb026a 0x1b1400286ad0d42 0x41400a80c90d6e 0x1aac3d986ae802b)))) (q (q (q (w 0x11cc2d5872f000a 0x541d980050d16 0x1a3443186b480d7 0x1ae00a806b0d72) (w 0x5409a82a712ad 0x27ec357406b80d6 0x32600a806b000a 0x12dc15780e10dc5)) (q (w 0x3261d980c881b3 0x5406489fb0d71 0x5d4362406b80d6 0x1ac35b86ad0d96) (w 0x1a7a00ac015000a 0x6ba035c69103d6 0x294a064c015026a 0x102c38640e1800e))) (q (q (w 0x1e9c09a80c90036 0x2474015401b802a 0x31606284110e1a 0x4f409c82fd0e19) (w 0x3f64c987d48193 0xb407080c90035 0x18200dc135002a 0x386175870d0176)) (q (w 0x1bc427283b101a5 0x3840638897124a 0xbac38680650fca 0x31e00a81350036) (w 0xbac063895312d5 0x5600d8015005a 0x3f200dc135091e 0x6e00a801b088a)))))))))) (w 0xbac00483011159 0x980ca 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,12064467880474358890500),(2,17114554581),(3,113261375897747),(4,1148538315932819642),(5,1196037),(6,5),(7,1243008891927830546),(8,188186834760201105790816354310),(9,190221619224602),(10,140204713115867),(11,112161730027669),(12,229253879095315),(13,140204377333881),(18,1196169),(19,1237138),(20,954876382378442862),(21,1630354),(22,17114554543),(24,1245321),(25,1376393),(29,14610163604140780027908),(30,130306960367764),(31,139102986395757),(32,1441211808303480877),(36,13691617436),(42,14351918195407746891782),(43,1024085),(44,3449189),(45,23623360599),(46,1302674),(47,1433746),(48,1695890),(52,1196049),(53,102266796064819),(57,100064081821759),(58,10805821596),(59,11879694508),(60,1712332),(65,24764194924),(74,12102532333116223463449),(76,1148549310847500446),(81,116558635663509),(84,210015244607575),(89,10256632915856673923090),(90,10256777031044749778962),(91,10256777044239291965461),(95,65289927187889774153334920),(97,14429905047),(98,77077839530506371699499167),(100,9408839397120100786335),(101,138555109081197),(102,117659959255191),(104,21542830128),(105,918837139931873428),(108,347127563498300573903491951631286012403881),(114,1148548761762881719),(116,8121049167),(119,65798368007487139863547262943834980356),(122,15121510078609214046209153087049875460),(124,14351972229807048187922),(125,24361418860),(128,500954132330168950735202048416555498258436),(129,102266796064831),(131,112712425365650),(138,1396163717200535577),(141,12349350046),(143,972894628306198681),(144,1153060607526346938),(145,14832402589),(146,136903896236219),(150,115463853326510728799469599),(153,75263528436841001277137032),(154,17114587355),(162,193520354975769),(164,1396148323836420118),(172,136901815533716),(173,1315075283132653602),(175,11544101029),(178,1324083581899038754),(180,116560447258678),(183,1135029166586626257),(185,1121517815867998365),(187,1024068),(190,6308569113),(192,229253677801527),(193,1657441222380060756),(198,8389304402),(202,100616455241791),(203,1144051209248342203),(204,1116992774421545108),(207,1441218405373280281),(209,1486237360290619461),(212,193530959167612),(218,130304745865389),(221,11437233557518980358191),(222,115463336817676664395079716),(225,103364026114156),(226,927837192025522216),(230,72241877939066984071413896),(232,103366643802266),(235,7600896327966262542399),(237,1237141),(241,11437553315291949621270),(244,1720475121737351262),(250,7464199113294101001563278451720196),(255,103366442254373),(260,96716131852230959848226839),(266,3449173),(279,23891632196),(283,24696946729),(295,139104060408012),(296,1720475121737195579),(303,136901815541929),(306,1004406083547381919),(312,563009331009085466),(315,8389484569),(318,8560244126583610392722),(319,77077064627628292944658578),(322,113812272791734),(331,118477608298068373619736582),(332,58829375569970),(334,210015244214319),(335,210015244214303),(336,199020128329770),(345,1139531665695416468),(346,1121514519010992287),(347,83571407233048),(349,58829577011220),(354,175925887434769),(366,1671365),(367,14362984647),(370,66526158405652),(372,14647012050793696116740),(374,14794631044877875544068),(375,1148557009912447198),(377,22012264465),(382,122060489154714),(388,1486240109874995269),(390,1914089220428349508),(391,113261375897751),(395,102265051635863),(403,138553297895597),(406,195730116427861),(410,28454830130),(411,28253503538),(417,1589804757349236768),(418,120960574849171),(422,1603328202158407701),(427,193134968324319696343904960528),(430,986405429604466837),(438,188022595969094),(442,423386198426435591),(456,140754200363191),(464,529900603356861457279573229588),(469,140204444147887),(471,7600842271573037195319),(477,62266432002201985425260584),(490,1720444884026613847),(492,227057674674255),(494,118779765956988535008526340),(497,534977051501762795910669878080344730681348),(509,24764055588),(516,14499438098204019703812),(520,9408915956112595148959),(536,23891640397),(544,3121521),(554,139653547671698),(563,3547417),(569,25233924151),(594,1720444884026638395),(610,14966939845),(611,14499483139698522718212),(612,15495544278082228994074),(613,3416379),(615,1117013668229980356),(616,3022942),(617,23690313776),(618,3547457),(619,3416427),(620,12349243429),(621,32039412254162035220398108),(622,3416411),(623,27985068082),(624,188180185631299740482142339076),(625,3468379744108913549337),(626,139103053766828),(627,14610172612439680614406),(630,3252501),(632,3186967),(634,3252503),(635,1121517267924459668),(637,1441185969646010397),(638,22817759317),(641,3219787),(642,3186971),(645,9408911456363674714271),(647,3137833),(648,3449129),(649,3481897),(650,1042417452724238359358389805078),(651,14630928474),(652,10330361346455935025160),(653,1030031402612367521627907743794),(654,3449143),(656,3547447),(658,12483444794),(661,11275485224),(668,12819243180),(669,1196138),(670,6652843299260255752066110331158534),(671,25703366706),(674,113262516822174),(677,3187019),(682,8120918101),(683,7248502869),(685,207263646760980),(686,1024121),(688,3449175),(689,2809863),(690,4464535452037144838166),(692,12215009334),(693,120960977461407),(698,767598993546580010801077567526),(699,28522168428),(702,24697086062),(704,23958577237),(706,112162736734356),(707,3383659),(710,69826169520169),(711,14228275284),(715,954864287347835026),(716,195720317870121),(719,27716632626),(720,202318529020011),(723,12684951717),(726,3088478),(727,12349407380),(732,968378385838825619),(734,139103053717676),(740,22012403782),(747,8043600154838470156311),(748,76774833298840820796080278),(749,100066833662009),(750,572017633063821367),(751,8154442768665032343698),(752,1121496923871936648),(754,188022595969046),(756,136903627808914),(758,1720444882952609847),(760,1720477324451766366),(764,139646433468525),(766,101167351193623),(768,1116992771199557683),(769,1720444882751512638),(771,210015244501051),(772,180324470693913),(774,1004420376862851223),(776,14497276050),(778,100066833408057),(780,11584929110047978872858),(782,94907539505958359709138970),(784,11437260581316170539046),(786,139652608213087),(788,119861129764959),(790,1540282755714834454),(792,186922681647181),(794,28317832031714857941190544562782150670487830790150),(796,990912328102273171),(798,24764047445),(800,927841590474686518),(802,113261375971486),(804,210015244607547),(806,195721459228708),(808,981897980142665818),(810,1860056470931521615),(812,193141617527008043445176549380),(814,8121049124),(816,195730117132414),(872,12617809977),(873,210018935758942),(874,136903896244377),(875,972895730301067417),(876,66525956866098),(877,1941661),(878,14462598659850004201478),(879,1582191371073917402547305542893572),(880,1720444884026351671),(882,3137657),(883,2809977),(884,3383607),(885,8120844338),(886,14351864145614343290884),(887,3481957),(888,999920078253678739),(890,1531327239747706962),(891,3088741),(892,140754468577483),(896,11585127268431583174682),(897,136901479940246),(898,186923084324869),(899,3137879),(900,3088681),(901,3088713),(903,208915598762044),(905,3383679),(906,3137913),(907,136904768684201),(908,3416405),(910,59379332825108),(912,3449113),(913,1540300897388240918),(914,210015244476478),(915,210021687222334),(916,101167352062102),(917,1121523864994226360),(918,7382859861),(919,3416445),(920,1144016572148334655),(921,68727597400120),(922,25502392379),(923,136901949841558),(925,139100973129882),(926,227057674731582),(927,6107619413),(928,69824827285529),(929,572023679438274616),(930,572023678968512568),(931,23624146976),(932,210015244378174),(934,3088705),(935,3449209),(936,3514649),(937,3416421),(938,196267389296665),(940,12617996332616565317657),(941,140754200232119),(942,8120942648),(943,46733807845396),(944,104465954169001),(945,25703464992),(946,12282306710),(947,140754602934479),(948,140754602877135),(949,210015244443710),(950,1148521271623344282),(951,193520154107936),(952,210015244632123),(953,1139532766214004938),(954,1144019321196175518),(956,136904768684215),(957,3113085),(958,2892117),(959,2793566),(960,3383639),(961,210015244501047),(962,210015244443703),(963,1121523864993988761),(964,572025879535648830),(965,140754200363161),(966,140754200207513),(967,1720477324451766382),(968,66526158405700),(969,3481929),(970,3448953),(971,69827109306430),(972,3407993),(973,210015244607582),(975,8120868900),(976,9372067505057135509588),(977,8560118013149794607240),(978,981901272838471763),(980,8389599292),(982,1153058408100192409),(984,8389484629),(985,25502392427),(988,8121057365),(989,23891640405),(990,3481969),(991,8523702366),(992,14315015698961427202052),(993,186923084324932),(994,23891632213),(995,1261038683667218452),(997,12349374525),(998,23623090201),(999,1810629),(1000,188574767702071),(1001,1441182670775517215),(1003,2892119),(1004,104466155413652),(1005,14227972180),(1006,11806488197316097802265),(1007,1441185969377484837),(1008,1585407272540422176),(1009,210015244476475),(1012,66527701696548),(1013,2883609),(1014,120960574455877),(1015,15906226347),(1017,11678343333),(1018,2883613),(1019,3022873),(1022,140754200363177),(1023,1121496923871953046),(1025,23623065687),(1026,1558295504554115098),(1027,1531343734435389508),(1028,23891632164),(1030,24696963113),(1032,11806871062664293548092),(1033,12617982821817683206169),(1034,27649622048),(1035,423386199232012313),(1036,968378385838825625),(1037,1441218405373280297),(1038,1333096278779019272),(1039,186922681647171),(1040,25300811808),(1041,8120942617),(1042,229254281846834),(1043,544982289659396116),(1044,3137847),(1045,210015244476471),(1046,3137630),(1047,999917878961954969),(1048,2891897),(1050,22817710100),(1051,9150544430646875717796),(1052,117110606332051),(1053,140754200223897),(1054,7969952807728964640904),(1055,999917329071923353),(1056,117110606168211),(1057,3449161),(1058,8389599288),(1059,3416189),(1060,3121505),(1061,1711484968738431101),(1063,3137905),(1064,1941701),(1065,23623090205),(1066,3407966),(1068,2686983),(1069,1135007170179334207),(1070,1333096278779002897),(1071,12819095700),(1072,855787295844188332),(1074,8389509228),(1075,8191322743263447990422),(1076,23892369573),(1077,3514721),(1078,1540300897656692758),(1079,991257),(1080,1144031967324389459),(1081,120960977551519),(1082,12765570287405265018909),(1085,1139531116745236628),(1086,990910129816936596),(1087,10256777031044749778965),(1088,1663173),(1089,1441185969377509401),(1090,1441185968840581145),(1092,14315164335341316472836),(1093,210015244607550),(1096,75263528319747960587092117),(1097,1558297154224300058),(1098,1148536114761744543),(1099,100065961246871),(1100,140202162643134),(1103,130304745889946),(1104,66527701696560),(1105,25233924137),(1106,16980213949),(1107,63140905975316892338747881808950509572),(1108,117110606332057),(1109,100616321048724),(1111,120960977510554),(1112,120960977215644),(1113,25569148978),(1114,1724175665335251888982071854546948),(1115,68726725263385),(1116,3514393),(1117,1024025),(1118,6308946005),(1119,7969822187946138304648),(1120,927837191354384408),(1121,2695489),(1122,66527634686008),(1123,544985588529823794),(1124,1396185707164540963),(1125,139100771614868),(1128,23623090207),(1129,25636626511),(1131,1441185969377509405),(1132,136903694680233),(1133,1071984267951988905),(1134,227057674674231),(1135,12617973797),(1136,2629657),(1137,117658147291287),(1138,14130777950603501297690),(1139,16711876777),(1140,13691756731),(1142,199018987479114),(1143,139100973129898),(1144,837769594638147638),(1145,120960776315033),(1146,229260523446379),(1147,25636626463),(1150,195720317820963),(1151,66527701696553),(1152,8121057321),(1153,27985281092),(1154,139104060407995),(1156,117109331099801),(1157,75263565199712663867916424),(1158,118209782268057),(1159,1148520721666203814),(1160,23623360603),(1161,103372529658065006959230998),(1162,1135020367473262716),(1163,8191340768108593004690),(1164,122060489212058),(1165,140202632265903),(1167,927843789497942074),(1168,1720444884026638391),(1169,1121496923804844179),(1170,819742003801809045),(1171,206724830511158),(1172,140754468315284),(1173,3407904),(1174,1135028614817333420),(1175,1135028614817333413),(1176,130306423758996),(1178,8781650096414348656798),(1179,118211795779737),(1182,145655974592827369775372087065332959723524),(1183,140754602672303),(1184,7181344809),(1185,175926021529625),(1186,14362189910),(1187,140754602614959),(1188,140754468831445),(1189,83571004751929),(1190,100065759666233),(1191,544985588395606036),(1192,572008835561537568),(1197,963883581633183830),(1198,118210856075422),(1199,12752183465),(1201,1144027566728003710),(1202,1143997876692525150),(1203,100616656683156),(1204,140202162446511),(1206,1135024768069632083),(1207,846777896626626708),(1208,1139528917520294041),(1209,120960709206169),(1211,9798934639),(1215,138546787590180),(1217,1144050659156230239),(1218,1144052858179518559),(1220,963886880972759098),(1221,195729982193732),(1222,102265185853589),(1223,139651869827258),(1224,238048428498969),(1225,2064493),(1228,139654889898110),(1230,103365435662484),(1231,1116994966733144120),(1232,102263105077311),(1234,8523702357),(1235,122608030015637),(1237,7822257256847622438975),(1238,1720492717882990698),(1239,1135009372893577279),(1241,837769594772381754),(1242,1148556460089524414),(1243,102816686645417),(1245,103366375317668),(1247,1269911),(1248,136901479956628),(1251,1144050657008746559),(1253,1134990677303566430),(1255,139650191056955),(1257,103366643777690),(1260,1117005968963780728),(1261,69826169618494),(1263,12282175639),(1264,954855490180595796),(1265,14094267337698205089876),(1266,92369178271801),(1267,1121509569195262110),(1268,11476992165),(1269,2883601),(1270,175926021652497),(1273,10182985580287610781717),(1278,1153061708312797359),(1283,104466155421850),(1286,103366375350441),(1289,112162871017627),(1290,100063679168569),(1291,139100503253161),(1292,10201415713),(1294,195724143730795),(1295,69825297309755),(1296,139652204838981),(1298,202317522362409),(1299,1121523864993865881),(1300,136904768684185),(1302,103366442295443),(1303,7382851669),(1304,202317522370607),(1305,102261964054586),(1306,136904768675993),(1310,104466155298970),(1312,1144030864859627582),(1313,119988322814695694584037380),(1315,9187446935889221238937),(1316,12214706230),(1317,92369178148958),(1318,193524247904350),(1319,70125298424964860758704264),(1320,1657426928728916026),(1321,14899929234),(1322,3407897),(1323,7822266266798542487701),(1326,116556756279380),(1327,1121524412602187923)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475463,get4 s2475463 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475463 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2a063c4111129 0x1435680150f62 0xa200ac01b0d8a 0x111425c8767005a) (w 0x1400a813505de 0x1aac07d88ec8037 0x2462070c72d0053 0x12d400d81390ece)) (q (w 0x6e09a80150972 0xb409a8099096d 0x6343514099800a 0x24b40ac40fb9312) (w 0xca44c683a3064e 0x6c09a82df05fa 0x3f60028015024a 0x41600381070605))) (q (q (w 0x14092841501b1 0xe8c4c681051382 0x3660028125074a 0x1c48c8105122d) (w 0xc040b983bc820b 0xc9c49681050666 0xac425580fd01b2 0x4d40b781250132)) (q (w 0x1400a802d0036 0x4d43b3810481b3 0x540028125005a 0x364004893481fb) (w 0x4d404c80fd0956 0x1400a8125005a 0xb6032850a8013 0x1aba04cc009026a)))) (q (q (q (w 0x28bc36340d990ca 0x3f64c9816904e2 0x3f607e80ed1231 0x49409a80d901f6) (w 0x264222800900ca 0x1400a801b1326 0x246409b873681f7 0x4d400a800900ca)) (q (w 0x26604c84ab01f6 0x38207dc4150ff9 0xbd42588993088a 0x12d409c801b0752) (w 0x1400481350132 0x36407e8a328133 0x264c2228065024a 0x4d4004802d0036))) (q (q (w 0xb40628005002a 0x4d400480990192 0x26003853a800b 0x5618786450775) (w 0x83200dc2270ce1 0x23b2016c12b0252 0xd044094099888e 0x9e05d8026818b)) (q (w 0x23c43881431215 0x1ac41aa834f07ea 0x3aa05dc5730ab2 0x284125838b023e) (w 0x77c14588848193 0xcec19c86b281b3 0x3f618e83b881c3 0x4161f4800507d9))))) (q (q (q (q (w 0x26ac5204107827e 0x213c3b841138d62 0x47e16c88068233 0x1a5a092c4150901) (w 0x10e4444412989c6 0xd841da82dc8257 0xe041be813f124a 0x4de1c288e6826b)) (q (w 0x1d209ec3c50d1d 0x217a08ec11d0262 0x1f34335413186b6 0x53e07087a48287) (w 0x1aca0b1c2910d1d 0x273c4d941698bae 0x384353416f8e62 0x23c434a40e1829e))) (q (q (w 0x21c400280e0829f 0x1a5c3b1825082eb 0x29c1638002830b 0x23241788609012a) (w 0x1c8428e884301aa 0x452001c02f029a 0x41a04ac7851052 0xe941d383790656)) (q (w 0x21c2cb40a78e52 0x9bc1ee41078b5e 0x6763d986bc822b 0xf0434b80050d1d) (w 0xc8417f41a78796 0x403f88051126 0x193c002865e8003 0xb640bb86c080ff)))) (q (q (q (w 0x10ec06882c08357 0x196402a87c104da 0xa343a4829f053a 0x6c60618764835f) (w 0x16544a1849d1019 0x18242a4884309aa 0x27c05f41b982fa 0x2fe1c2824b0192)) (q (w 0x6fe16c87550f89 0x15bc30489110d0d 0xd3c2ac87190f26 0x21520e5c33b05b2) (w 0xd3c33a8719078a 0xcec41d82d90396 0x7ac34a41cb81f6 0x1b020ecc5750d46))) (q (q (w 0xd8a0efc2d90f86 0xc6427b421f8f9e 0xb640dc425386c6 0x9c6529895a84ab) (w 0xa2e4f380250265 0xa7605687d10e45 0x184214fc3c1102d 0x17a413e42b1800e)) (q (w 0xac423e827d800e 0x9f420a8596858f 0x17a41588389058e 0x1ef4406427d800e) (w 0x25dc24f85d10563 0x144b183cb058f 0x9f44ad873f0a2e 0x1c16342df800e)))))) (q (q (q (q (q (w 0x9f4003828a858f 0x256c1e582c68517 0x5c414542c784fa 0x1c16f858f1182) (w 0x19441e0817c8517 0xa2c1638963000a 0x2302145c27d12b6 0x9342b08641018a)) (q (w 0x116452785950486 0x1422284270ca2 0x105422a84130a76 0x94322828b0a56) (w 0x1c13e895b0056 0x9f423589d884fb 0xb1e00a85688517 0x9c61df83cb04e1))) (q (q (w 0x1e0c25181950ad1 0x1c4c003830f0c8a 0xa2c00382710b52 0x10c13c8860832b) (w 0xa1c0038a070212 0x9c60ca8963000a 0x5c4138801503ad 0x9f41d789d8802b)) (q (w 0x75e0b88007058e 0x1904062861112b5 0x7f44dd88c106b2 0x16f40ae82811212) (w 0x75c2c780050ca2 0x258c23585a90f02 0x9f44ec8007032a 0xe843a38a52818b)))) (q (q (q (w 0x23c460889f029a 0x93c08489091376 0x10c0ae82810566 0x75c2c78005008e) (w 0x258c23585b310d6 0x9f44ec8007032a 0x9bc2704109818a 0x1f7c31082bf11fa)) (q (w 0x23041118641029a 0x149448481871376 0x197413f830702aa 0x243f786db0886) (w 0x2c3228499084a 0x140b88069004a 0x1d4c0eb858f002a 0x13542d486e90b56))) (q (q (w 0x6544b1846b0b6a 0x31413e89d9000e 0x67a005c10900ee 0x5613e89d9002a) (w 0x91c04f811b01c5 0x2c13580151182 0x75c2c78025061e 0x1c23585b509aa)) (q (w 0x2452003c27d13b2 0x1cbc2448007086e 0x9f44ec846b0b56 0x2762003c007122a) (w 0x1c0e2827d0466 0x5621a84888017 0x9f44ec800b11fd 0x1c0e28009084e))))) (q (q (q (q (w 0x261408494800f 0x13f2005c7c50d21 0x1b0a012c3ef0efa 0x17413e40698e7e) (w 0x25c03bc06100be 0x31613d824b03f2 0x177c0d681730091 0x9ec24a8497063a)) (q (w 0x46e02181728213 0x12444f80891251 0x125424b831d0236 0xeb40cb411b84f6) (w 0x46c084800502e7 0x5a084c27b092e 0x5e1af83610636 0x174c08dc86b1005))) (q (q (w 0x27a452b41878c06 0x85c3b281f703f2 0x1aa414e868f047e 0x205a0cac1870cda) (w 0x19bc35e86910682 0x7161a0839a833f 0x173426e858d0cfe 0x34c076819f0152)) (q (w 0x564124823f008e 0x1a3a0ebc09d03f2 0x61c33686a9053a 0x7e40ca8890830f) (w 0x18940eb8187047e 0x2243ec8158830f 0x65603b827b0e76 0x1bc431c84c50689)))) (q (q (q (w 0x42425c819702e6 0x205c34b417380ee 0x75e04e81f9047e 0x15c411f82150de9) (w 0x1ac440b83f10d2e 0x19d41a0814d03ae 0x65414381870d86 0x189403b80c504f6)) (q (w 0x61e08484b902e6 0x18940a1873d0ad9 0x61c0ca82870d76 0x5cc08484b9018a) (w 0x19c04585d8830f 0x27044f482b904ce 0x21041c28137056a 0x42425c827b013a))) (q (q (w 0x4260ca807702e6 0x11c02183b90565 0x10e0b9827b02b2 0x11c0d683b91209) (w 0x28c04d826713a6 0x31413d81090086 0x10e0c3807702e6 0xd8a03bc0670571)) (q (w 0xcc425a409b85ba 0x1a062c2850966 0x7242514109855e 0x1c1c4364187893e) (w 0xcec37541958c06 0x75e11e88188393 0x174030805f000d 0x17e32e86bc80bb))))))) (q (q (q (q (q (q (w 0x18633a84470cdd 0x24fc10bc3e7000d 0x1a138c769096a 0xae213cc2ab0552) (w 0x9f613382610272 0x2213fc33b0355 0x1641964009836a 0x6d633a87eb0ae2)) (q (w 0x288405d86ef0659 0x92c51a84150066 0x1a05dc34b036a 0xf7c1bb81cd11b6) (w 0x19403b41b587b6 0x736424880280ef 0x289a142c3430fd5 0x464406428b882a))) (q (q (w 0xa7621284208233 0x20ec14389430cd1 0x200c35342ab84e2 0xaae00286a90556) (w 0x181a159c0050771 0x3f424a42b5905a 0x89c14240fd892e 0x134c3f54285829a)) (q (w 0x19e432486808573 0x6e60dc8678858f 0x1af216fc24903f1 0x12c2170c6911056) (w 0x172173c4b30282 0x4a433a408d811a 0xd0436141298d4a 0xd0434743018d76)))) (q (q (q (w 0x24941b1430f8d1a 0xdf41c08135027e 0x19a419d866c826b 0x19fc19d867a827f) (w 0xc7e1c7875a862b 0x1a9a191c3850269 0xbe449e43279076 0x15043a4853c85f3)) (q (w 0x1f5c3ac43298b9a 0x934092432d87e6 0x16421383fe8687 0x149a1acc6d30b9e) (w 0x186411380ad0a2a 0x1e8409486750d2e 0x140b783590d4a 0x19bc04a869086b3))) (q (q (w 0xd64364869f0d6a 0x126413581fb02aa 0xb341a588510436 0x238c23d847701da) (w 0x263c1df88af0716 0x21cc0828331000a 0x22041d1812109ee 0xeb40b9835d10f6)) (q (w 0x4861a2805c812b 0x93a04ac095075a 0x19e2022c0450db6 0x1a7c34c8667037e) (w 0x1a2c52e85dc82e7 0x6fc34343318d62 0x23620dfc6c90cea 0x15ac3ba43458486))))) (q (q (q (q (w 0x1439b870306b3 0x1054053871686b7 0x8fc1ad81070116 0x1ac2053c005032e) (w 0x2c4084107837e 0x16428e84d503c6 0x41c36985cf0baa 0x239c0b985af0446)) (q (w 0xc0c023815904d6 0xefc306832b06f2 0x22c04383a7074a 0x140538197014a) (w 0x1a02005c09500ba 0x44c15b8255134a 0x254043c197020e 0x25402e80a7000a))) (q (q (w 0x6fe42185c88117 0x6fc299814d0581 0x297401441bf856e 0x1ac2014c1bf0fb6) (w 0x5bc01480bb8176 0xb7c0c5826b03ba 0xbd404482e3081e 0x6d41d183a50706)) (q (w 0x1740538031071e 0x10540058005032e 0x25404588e70492 0xa644589ac8017) (w 0x1a5c0f58a210531 0x22636486a502ea 0x22e34f858d0cf1 0x1a62053c9a50d15)))) (q (q (q (w 0x1ac05381eb134a 0x5bc29f802880d7 0x65c044806b014f 0xcc20dac095000a) (w 0x1f1435a41bf8fb6 0x173c02c81bf0672 0x2240da89890052 0x254002819702de)) (q (w 0x9ac077861c8053 0x10e40ab849905d2 0xfe41fe84250876 0x194c313833d067e) (w 0x3aa044c69f0bee 0x2241a9808f1162 0x1c64265824b008a 0x146c226844f0ea6))) (q (q (w 0x1ac112811905b2 0x1a7c34886810d56 0x65c0b783890d92 0xa41458033000a) (w 0x1a1a044c00b012a 0x109c44580eb846e 0x15ec3a987130b26 0xcc434c40ef82de)) (q (w 0x3be07787c50fb6 0x2c014828b0112 0xa60028095032e 0x2e410d83590439) (w 0x65c122800500ba 0xa40058095000a 0xa64d286b48017 0x140148339014d)))))) (q (q (q (q (q (w 0xa04516805c8113 0x29e125800b09ca 0x174c43580ef1499 0x165a05cc1070da6) (w 0x2e411f816d1246 0xefc1ef83db000e 0x2540538005032e 0x28c4c789188173)) (q (w 0x8fc4e085970b72 0x2540538005032e 0x29c04340ef8172 0x2540778087800a) (w 0x41c035808881df 0x21a035c0050226 0xe3c3bc4087812a 0x29c04a80ef010e))) (q (q (w 0x8fc52f8596810f 0x11f423b80088113 0x225c17e40098502 0x2e4004837f06fa) (w 0x65c043808900d6 0x2c27280a7000a 0x1394140825f012a 0x12ec3fe40098016)) (q (w 0x2362035c4150017 0x1a32043c38b049a 0x20e402e4089834e 0x24002806a812b) (w 0x6c42dc8596814f 0x16e401540b9847e 0xac0a08a468057 0xe2441786d705d6)))) (q (q (q (w 0x12e423f402b848a 0x44e1c5848481df 0x4ca08cc09f1155 0x172099c033017e) (w 0x53433941978b72 0x6d62208462834f 0xa7a0dfc85b0d9d 0xf0435c41dd8682)) (q (w 0x1ec02e424d8d82 0x25e04b805c80f7 0x17207fc0ff00b9 0x3fc51e405d813a) (w 0x3fe25c84b2813b 0x235c02a812b046d 0x512095c1e70fa6 0xa4c250414587a2))) (q (q (w 0x14c17f4255889e 0xe6c1cc800101ee 0xe64164842f0676 0x6943e0854b0a0a) (w 0xd3c244830b0c86 0xcec1a8848d0222 0xa1c3f040018bce 0x3de2c087c480a7)) (q (w 0x85439784dd0001 0x61f785710ade 0x1a6c0a683d91029 0xf3c04381370cce) (w 0xac1ec869a84bf 0x199c38989210d12 0xf3c528817d0b22 0x97e12f8679089a))))) (q (q (q (q (w 0x1d2149c0870265 0x39c064883d017a 0x21c1c5809f0066 0x14e43d14075847e) (w 0x6cc2d3841512be 0x1d401881f903f6 0xca203ac05d047e 0x14ca05ec05b093a)) (q (w 0x1d044a1825f0006 0x8ac2f3861702de 0x1d4001c6a50d12 0x79c21b82b881cf) (w 0x199c07384b90d46 0x140ee869c81cf 0x15b438985f083bb 0x774352805b0796))) (q (q (w 0x19e447383850d36 0x199c03a868901ce 0x1a6c0ee800281cf 0x120c09283850cf2) (w 0x199c03a868901ce 0x354104881c8007 0x15e4390851109aa 0x79c01787eb0ae2)) (q (w 0x1a24333814d0cf2 0xc124822300ea 0x2001c0750526 0x12ec002869d0782) (w 0x600186990d46 0x1a9402d88dd0ad9 0x1e2c34d80010972 0x222c34f4001946a)))) (q (q (q (w 0x5bc3f5856d0e26 0x80424084b90d4a 0x19e202dc0010cce 0x8040b789430492) (w 0x199c3f5857909aa 0x12e407d817280eb 0xc000805b00ea 0xc02b86988003)) (q (w 0x22a000c0010d46 0x61488001082a 0x1a742ab84270d3d 0x1a6400086a5000a) (w 0x3dc34d40018006 0xc34c876900b7 0xabc138805a80eb 0x251c34f8075123e))) (q (q (w 0x1a2400186990972 0x15c351405b8002 0x16e001869900b6 0x1a6434d83cb1179) (w 0x1d602d86a50006 0x1d401581b90ccd 0x16c35280010d12 0x6c4001869905b2)) (q (w 0x6000868900ea 0x11bc25183c50d7d 0x17042dd874f0e26 0x7ac11686d88007) (w 0xe2c06488be80b7 0x15142094075813e 0x32612581128117 0x22a2073c3e5042d)))))))) (q (q (q (q (q (q (q (w 0x2ac1b840f7847a 0x1b1a055c34107ae 0xaa407341258542 0x139a0b9c4b10966) (w 0x15ba0dcc3d307ae 0x1744e041dd908e 0x170c3de80ea8413 0x1b2400486cf0f66)) (q (w 0x244c980a7000a 0x1d61258074842f 0x79c115c1b50911 0x1d443581a8845b) (w 0x155c11b86af0b36 0x264c019822d0d82 0x21ac3f58662845b 0x1dec33d85c500ea))) (q (q (w 0xcc116868500ae 0x1eca12fc415045b 0xc9c33441b5836a 0x15c36a86aa8533) (w 0xfbc0a280bc853f 0x1cbc435829f00c2 0x194c31384890b8a 0x14364844f0d02)) (q (w 0x97c36384151326 0x2f612f8217088e 0xbc4421859501d5 0x19d409a802f05c6) (w 0xe143438033017e 0x5f434340bf884e 0x79c15c41458782 0x1ac403a8675042f)))) (q (q (q (w 0x2f400486c30aae 0x109c20a86870066 0x12e418f425f8d92 0x12e44fe80e70412) (w 0x105405e844505de 0x21ac26a82aa853f 0x19ec11b859b0b3a 0x2f425c873f0fb6)) (q (w 0x250435442a1882a 0x155a154c6bd0cfe 0xa8435a86a7084e 0xa7c3d684150552) (w 0xbbc00489fd01ce 0x111412f80bd0972 0x12e402180c4853f 0x12e417382ef020a))) (q (q (w 0x2f4222825f018b 0x100c1c042a1853e 0x118a155c47d124a 0x21ac12c8a4d0836) (w 0x14d429b84cb0f7a 0x19ea157c2bd0a62 0x79c22b83150e3a 0x24a40ac826b055e)) (q (w 0x2423e82ab026a 0x176c0008287077e 0xb9c20184151076 0xa8425c8173053e) (w 0x111412f80ff05de 0xaec5254159817a 0x20ec4f084b91076 0x5f409f42ab8972))))) (q (q (q (q (w 0x16bc02e82ab062a 0x20ec1df800902b2 0xbbc15084b9082a 0x4fe05e844504be) (w 0x56633f817d0cd9 0xa660be85570531 0x109c14c80250cf5 0x4d441d83671496)) (q (w 0x4fc04785af08fa 0x105441d83bf02b2 0x12e414f84030012 0x111412f82ef0542) (w 0x155c3454135817a 0x56409a81eb1492 0x2441d84030646 0x420a829f077e))) (q (q (w 0xbbc15084b902e6 0x4d605e844504be 0x111c35e83c50569 0x10c00081350012) (w 0x111c35e40bd817a 0x6c44a18680826b 0x10c0f489a1135a 0x15b42bc871309aa)) (q (w 0x18450c83c507e2 0x2409a84470936 0xac41682e0827f 0x4d409f83c5088e) (w 0x1cfc35a413f8012 0x4d42238a5d027e 0x2f4064813f8012 0x250c09b86808193)))) (q (q (q (w 0x17543a084d50d6a 0x566170869100e6 0x4d41e284471495 0x14e209ac0090192) (w 0x5ce0c5821902ba 0x90c0b580310312 0x3240308159026a 0x126c05e8009027e)) (q (w 0x126c03580c9888e 0x4fe4708942826b 0x4d4340839100e6 0x32424d80bd0976) (w 0x18624d8061088e 0x324039c0570d8d 0x2f451440c9888e 0x1840648a5d0716))) (q (q (w 0xbbc1df8a4c80c3 0x32603086c9088a 0x21ac064877b0d8d 0x32629885370e5e) (w 0xa1c07f88bb0d8d 0x1a040f380c9110a 0x18436484450492 0x22a064c24b0cde)) (q (w 0x3fc173876906ee 0x22e07784b905de 0x92404580bf020d 0x18405e8445047e) (w 0x1b3a045c24b0192 0x324030867504ee 0x8b205fc08b0496 0x92405f80050116)))))) (q (q (q (q (q (w 0x2fe24481a88117 0x1c6410a856f0b82 0x1cac03080ba8193 0x7ea05dc0bd0116) (w 0x77c1a8808f143a 0x2952064c0c904fe 0x324357866911ea 0x32403986aa8193)) (q (w 0x2ec00284b91326 0x22c39587870902 0x170c05f4073817a 0x1cc2c186ef10d6) (w 0x120405d84b91326 0x1ce05e808b0f0e 0x2662045c05d0b5d 0x2403440bb80c2))) (q (q (w 0x1cc35d86b10176 0x90c0b9406980c2 0xcb205dc5e102d6 0x2fe35d83010c4a) (w 0x53405d8697014e 0x2f404380310cea 0x326034806100e6 0x1b3c3de85f908c5)) (q (w 0x2fc06a800909fe 0x1aec0a6802f015a 0x8940f3807300c2 0x2fc03a8674817f) (w 0x1a1c01980690d2e 0x44a05fc0610192 0x51436140ef848a 0x19d41c884bb0012)))) (q (q (q (w 0x1a406480bf01de 0x1cc03080bd0d76 0x264c14380fe80d3 0x166c29b8237110a) (w 0x2fe22281e71172 0x3bc01880bb0411 0xcbc20940c9817a 0x50424080070426)) (q (w 0xbbc07f84b9055a 0x41e21481b481ff 0x1ef41cc8419046d 0x200c2b7857309ba) (w 0x41c35c86c1049a 0x7343d9410783ce 0x41c33e867f0d0a 0x1aac0c686c6820f))) (q (q (w 0x3743ff4107820e 0xd140b580bb071e 0x1a4002810681bb 0x32406e806102ea) (w 0x111407f80bd00e6 0x19aa064c069017a 0x8dc3f5867d010e 0x170c2e287bd10d6)) (q (w 0x1ad435c84290f66 0x9ac124809481bb 0x21ac02940958e1e 0x2542e085c50a2a) (w 0x89c05f814d0cfe 0x1af4149866d02d2 0xc3c06e83410d82 0x314002806102ea))))) (q (q (q (q (w 0x2f403980690192 0x29543364053888a 0x171443588030e5e 0x1ecc0cf4061800a) (w 0x32400280610782 0x25433f40ff80d2 0x3fc35e866d017e 0x186034800500c2)) (q (w 0x93433981a70659 0x92408340958d2a 0x254030838f090a 0x1cc22280bd018a) (w 0x14c03480050192 0x2560ee880280c3 0x254149818d0d51 0x14064805300c2))) (q (q (w 0x1cfc357409580d2 0x254360824b0226 0x324062800500c2 0x111405e807300d2) (w 0x3740c686a680c3 0x31402980610d72 0x111403980690192 0x1b24030ca2f00a7)) (q (w 0x10c099812880d3 0x19d204ac6bb0c4a 0x10c51a816f027e 0x203204ac687012a) (w 0x3bc05ec6750fee 0x1a5a04ac687012a 0x19d40a6832d0176 0x21c01886bb0c4a)))) (q (q (q (w 0x2f204ac095026e 0xc0409b8687146a 0x2560048053012a 0x1a1c02980750179) (w 0x1ac404a84150066 0x2543d986ce812b 0x1aa05ec0690d92 0x1a404a406b890e)) (q (w 0x1a1a034c06b0d9e 0x1b240298069144a 0x1a605e85c30f7a 0x98415282a3000d) (w 0x53411880d480d7 0xce0198074812b 0x1d6087811101ad 0x234205ec1f10b3d))) (q (q (w 0x242433a40bf878e 0x197407581550fd6 0x16c43de86c9084e 0x1b3423585b310d6) (w 0x11ac2d587530cc2 0xf0c1f740c58d9a 0x37616584de8193 0x3ae31585fb0dbd)) (q (w 0x9ac236874d0589 0x1c2442e40ef83fa 0x8cc07740ff88da 0x41e13582c481df) (w 0x81414881c900fd 0x7dc11e863f13da 0x18dc04f8647020e 0x1d4426a817b01ae))))))) (q (q (q (q (q (q (w 0x16c42d985b50a26 0x1c4036806f08d6 0x3be11980ef011e 0x191c029863d08c1) (w 0x12c26d8071013e 0x13c01c804d006a 0x41e0778657006e 0x43e038842708bd)) (q (w 0x1bc2ca87210a31 0x41c31b808f00da 0x136c029810e80db 0xe402680350096) (w 0x1b4083c037009e 0x41a036c0ef0cae 0x9ac16285350f7a 0x1b40fd81fd0446))) (q (q (w 0x1172036c0ef0cae 0x1c4029842707f6 0x12c26d806d02aa 0x13c01c804d006a) (w 0xcec2ad4035806e 0x8cc07f403788d6 0xd432b806d02aa 0x1c421b822a806b)) (q (w 0x12e41889ea8073 0x1361e083cb00fd 0xe432d84b90ff9 0x12c32b84150cbe) (w 0x18fa01cc0350c76 0x192c01887410176 0x105404381370c6e 0xd431d804b0cae)))) (q (q (q (w 0x1344a8404f8072 0x230c161404d80de 0x18dc16c822705e6 0x192c0d8828b0c7e) (w 0x10c321828d009a 0x1c4037804f0c8e 0xd431d804b0cae 0x195c20a800b0072)) (q (w 0x126c01a863b0096 0x1ac13e400b8072 0x290a01ac06300ca 0x1c2c42c403983da) (w 0x1cc432404b88d6 0x186a026c62f086e 0x5f4012860f026e 0x13425c8633078a))) (q (q (w 0x20ac287881c809f 0xa2c309860f044a 0x74027860b0056 0x13425c86330042) (w 0x89c0d886128043 0x119c04a80d50c1e 0x182c0a688590a92 0x188a00ec01d003e)) (q (w 0x20ec02680210012 0x158c1b7401d803a 0x1431183410782 0x7430f801f0046) (w 0x8c1e583748043 0x187c0108633003e 0x12c315401d803a 0x21426f401d803a))))) (q (q (q (q (w 0x78c09683250c6a 0x7ac37085ed0536 0x1a8200fc00b003a 0x2c3e040218c02) (w 0x12e00584c68047 0xbb201dc00b0075 0x7402a404d8016 0x2c273404f8016)) (q (w 0x2c36e4055803a 0x743764065803a 0x1b600e82e880d7 0x18d2037c01d0811) (w 0x42038c01d0016 0x3d2008c01d0016 0xa5a039c01d0016 0x229a03fc00b003a))) (q (q (w 0x196206ac00b003a 0xd5a077c01d0016 0x2c0fa40f58016 0x7408040ff803a) (w 0x741f141018016 0x7400588b4820f 0x2c00e81ae821f 0x45600581148227)) (q (w 0x4a6005801d0255 0x4ae005801d05f1 0x4b600e800b0371 0xe2005c00b01d5) (w 0x13c011401d803a 0x3ae03580228073 0x52c0a380f90045 0xf0400286be8047)))) (q (q (q (w 0x1b1207cc6b71306 0x36c1b14135888e 0x14c09a40db81be 0x4d6477869c81bf) (w 0x118c09fc14701dd 0x5062ca857107e6 0x51634387e30cf1 0x192084c2ad0211)) (q (w 0x1dcc35f41598a06 0x11620b4c3bf078a 0x1741b0417389a2 0x5f6123896e82f7) (w 0x62604f85bd0922 0x3fe0a5814701fd 0x11620c5c26507d5 0x63c095418d8fee))) (q (q (w 0x2dc06b41918322 0x2560a68231012a 0x19e03380630209 0x2de35e80530b41) (w 0x44a06bc4870355 0x24c48187130872 0x1fac3af856f0ada 0x12e4034814d05b2)) (q (w 0x10c00085f301f6 0x19b2049c0d70d82 0x1dfa06bc0930686 0x12e414588070c4a) (w 0x24c33682d901ae 0x1cbc0ce40938356 0x21c336814d1256 0xad206bc0930d52)))))) (q (q (q (q (q (w 0x12e400080690c4a 0x3ec06b86c10086 0x24e04986a9026e 0x35e4a181330cd9) (w 0x20e21b8083016d 0x27a413380970145 0x3f205bc1f903ee 0x35a07ec4950db6)) (q (w 0x1354104868f0512 0x109c0f3845b0b3a 0x19fc02980430002 0x20c36086bd0126) (w 0x1afa041c0930552 0x1a3a049c08308d6 0x18a4354866d107e 0x15206bc3c5077e))) (q (q (w 0x277c10e410589ea 0x2520cec2410227 0x25601780d9020a 0xf0403480050105) (w 0x18436340d98796 0x21c01940618d5e 0x6a2030c0610067 0x264c2bb80610ae6)) (q (w 0x1f407a406180a6 0x3d627e86ae810f 0xbec17b818f01d5 0x167c20f842103e2) (w 0x64c14e40eb8b0e 0xec25c806d092a 0xb54048868100d2 0x1c14406882b059e)))) (q (q (q (w 0x1ef4389834f06a2 0x9b4137821509ae 0x15bc2b9856d04d6 0xcec3f582850ae2) (w 0xe0a048c0530512 0x424082c2eb0186 0xeac07380b9031f 0x31e06380068173)) (q (w 0x12da0c9c45108a6 0x39a0c7c193031e 0x11042be40e792d2 0x8320c9c0530ef6) (w 0x25c2d7407d80fa 0xa3c01682be833f 0x16d426a85a90dd2 0x15c0048694805b))) (q (q (w 0x4f401241a78d16 0x12e434b81a70d1e 0x9634580570d2a 0x1a3439f80090105) (w 0xe2434580570d2a 0x9612580250906 0x5dc34a413d8f1a 0x23cc1b18189059a)) (q (w 0x9404f813d0716 0x1a2a012c0250266 0x14c3488137145e 0x12e40c286888267) (w 0x1a3404480fb0086 0x64c34a814d0266 0x85a099c0250cca 0x19dc01286651492))))) (q (q (q (q (w 0x4ce49380258266 0x4de01287950d25 0x4dc2b888030d19 0x4ca09bc0050d1e) (w 0x4ce1c380890b5a 0x1a4c099886f0cc9 0x112c0324133804a 0x137c0f980ea827b)) (q (w 0xb4c00e859e81d7 0x626411866c830b 0x69e47e81ed0415 0x1cbc11a884b0cd9) (w 0x1afc111846b0b56 0x7fc1a641a98106 0xb641a78355011e 0x1cbc246822304d6))) (q (q (w 0x11ac2d587530e32 0x20c35f81a90d52 0x20c23686be8353 0x1afa0d7c1a90357) (w 0x9a20dac0830e86 0x203433f41b9937e 0x1114228810912be 0x17a0e4c5b10f7a)) (q (w 0x9ac4dd805f82aa 0x5344a182bf0cfe 0x44a0eec0830d7e 0xa1c0ee866d047a) (w 0x16d426a81c9096e 0x67433641df8356 0x8cc11a867f03c7 0x77e04186bf03be)))) (q (q (q (w 0x84c0aa87cb1035 0x135425b8179050e 0x16c42da81c90a26 0x20c35f81e70356) (w 0x77c0b5867f02c2 0x77c0b5867f0466 0x1afa0e4c0830d7e 0x78a0efc0830466)) (q (w 0x77c33f816b046a 0x5e20efc0830d7e 0x206c0f3826b11be 0x44c0b0816b0cfe) (w 0x13540ee866d047a 0x6ac2d885b50a26 0x20c35f81df050e 0x159404586a88227))) (q (q (w 0x1acc1df821b014a 0x1afc0ef81c901ce 0x5860b581130106 0x7241df88210355) (w 0x8f4336814d03be 0x8f40c4416182c2 0x1afc0e483bf0432 0x44e0b081130106)) (q (w 0x20c35f87450d65 0x109c35e41618352 0x5e602e88ca82d7 0x1ac283890102b5) (w 0x5243ef81a7010a 0x3740bc869d0512 0x17cc3f483f902aa 0x13542d486e90ea6))))))))) (q (q (q (q (q (q (q (q (w 0x11b42d584df0b6a 0x2160b580830d7e 0x56c28382d100d5 0x5543ef883702e2) (w 0x17cc0b587e907f2 0x16d426a85ab0ea6 0x80404186bf08da 0x1f1c336406b84f6)) (q (w 0x1fa206ec08f013e 0x1f640aa85bd007e 0xa1c10380dd1196 0x7ac0f7869d00d6) (w 0x16cc3a8808503da 0xfe04186bf08da 0x1ae04f823d0b5d 0x1fb2042c7eb0cda))) (q (q (w 0x5540ae83fd0b7a 0x1afa0adc119013e 0xafa02fc08300be 0x259c13580dd0bfa) (w 0x19b40a6805f03ee 0x1a3c042823b02b6 0x1d4443584d5007e 0x16ac2d985b50ea6)) (q (w 0xfe04186bf08da 0x19b40ad86f70125 0x8cc11a868f0cfe 0x20c35f803f0452) (w 0xfc3bd86c0807f 0x1afc23585ab0e5e 0x27c4ce403f8106 0xd3c4f9835480bf)))) (q (q (q (w 0x10f401d84ed05b2 0x16ac38c872f0912 0x6a4237827304ea 0x20c35f86a90be6) (w 0x6941ff4085819e 0x3c277804d0342 0x1d4c1a78355067e 0x33c2f982d90e32)) (q (w 0x20c35f846f0b56 0x20d2026c03f0d52 0x16ac38c86a90222 0x13421c87ba81bb) (w 0x11bc2d5875301ba 0xfc35480830d7e 0x26ec0aa879e809b 0x8a4119868f0cfe))) (q (q (w 0xfc354826b009a 0x1a3a026c0830d7e 0x1afc36182290226 0x43c3c840dd8106) (w 0x640f6843b0fea 0x17cc26f81130d1e 0x16cc43585ab0d86 0x20c35f86a908d6)) (q (w 0x5443cf4019807e 0x13d403680b5041e 0x1a3c016843b0076 0x1afc2f9828703ae) (w 0x16a437480cf0106 0x1a3c15381d6805b 0x13d434e80b5041a 0x51c011803b04b6))))) (q (q (q (q (w 0x17cc01682bf0082 0x16a437484cb019e 0xcf419c833f08ca 0x37400c80e10fea) (w 0x16cc43585b509aa 0x20c35f846b0b56 0x1b0c01f86a9009a 0x20c35f87b90872)) (q (w 0x86a00cc03f0d52 0x8f4153876d137e 0xb6437866c8047 0x6604186bf0032) (w 0x67a01dc0c10ec9 0x7c347803b047a 0x1dac37485ab0cda 0x1c4c3038625051a))) (q (q (w 0x20c35f846f0b52 0x21ac3f580190936 0x20c35f846f0b66 0x181c01d8624803f) (w 0x24c24d85a90e26 0x8d4347867f0cda 0x1afc00f82290466 0x123200fc0190106)) (q (w 0x1c6441a403f810a 0x23c35480930b56 0x1a7413d81f901ee 0x1b02020c23d003e) (w 0xa1c3b0403f807e 0xfc1a580d70946 0x16ac2d4872f0e26 0x10436081a908de)))) (q (q (q (w 0x33c00c80830d7e 0x16ba020c23d0402 0x1cbc11e803f013e 0x20c35f88a30b56) (w 0x2da026c0410cfe 0x1a74026827b01ee 0x106020823d003e 0x6f406a80150d79)) (q (w 0x9cc39785130e26 0x1ccc2d585b10b52 0x55433f81af036a 0xc64474858500be) (w 0x17cc04f8973126e 0x1a3c114801f0d3a 0x1040b186c102c2 0x5604186bf0032))) (q (q (w 0x58c00a8003007d 0x10434782290032 0x1c2001c0830d7e 0x84200ac465067e) (w 0x13c4027887f038e 0x136040807c807f 0x134007811109f5 0x54413803f09d6)) (q (w 0x3e3c284a10e92 0x1c4c37484d511ee 0x1aa423985a90b6a 0x20c35f82290032) (w 0xe1c013837e802b 0x1c4c0c587830c4a 0x228c09a85a900ee 0x17c41b89e90cfe)))))) (q (q (q (q (q (w 0x58c001827b002a 0x1afc06780410d1e 0x1a7400c849b0106 0x20c35f802d003e) (w 0x30c43382208007 0x112c5184015813a 0x6ec44180b48033 0x13cc286816500a2)) (q (w 0xd24105814900de 0x137c37484d50682 0x16ac2d485b5104a 0x1a4366401f83d6) (w 0xb600086a0804f 0xfe0a38295057d 0x182020c3370991 0xac42e140438086))) (q (q (w 0x203433e404d8f66 0x1461c28252809f 0x19bc21385770669 0x14404d407180a6) (w 0x64c0214051870a 0x1de45987348087 0x401285db0291 0x17942b385210086)) (q (w 0x18203ec2090006 0xf5401384b90f66 0x1f407d8053149a 0x158439785710b9e) (w 0x36423485e50abe 0x7ac038407d8006 0x2b40218001004a 0x1f40018341004a)))) (q (q (q (w 0x1c43b2820880e3 0x1c6019807d014a 0x10c06c82b50001 0x1c403ec00500d2) (w 0x12e450f806880e3 0x20606c80430002 0x20342c980eb0b21 0x17ac33d86ab0fb6)) (q (w 0x10c00080530e7e 0x384001814b0107 0x2041a1807100fa 0x21d4041408586ce) (w 0x2141f8856f09ba 0xc06c80430002 0xd0c038807d01c2 0x47a040c3670102))) (q (q (w 0x27841f78571042a 0x1f406c838f11ce 0x1c61b380710102 0x1c403081cd0e69) (w 0x10c000807d0006 0x1860c9806080e3 0x1c4c2f680bb0049 0x10c00081430ada)) (q (w 0x18a2018c031082a 0x1c40198031014e 0x18407d84b900d2 0x12e401480688063) (w 0xc4353806101f6 0x64420f402980e2 0x28bc35340318842 0x1f602980710d6a))))) (q (q (q (q (w 0x942ce82891321 0xcc104866b009e 0xa433e805300fa 0xa603880430002) (w 0xce014805d00a1 0x14622c84271495 0x1c60e583c513c1 0x1a437083c51059)) (q (w 0x3ec0d884b9004a 0xc01480430002 0x14203ec0610012 0xa341e284a7109e) (w 0x10c00084b900d2 0x1c2028c0090006 0x19a2038c0290936 0x28bc3374081850a))) (q (q (w 0xc02180010122 0xa1c13580810012 0x2e413880fd004a 0x1f40288071004e) (w 0x18423480090006 0xa019c0330052 0x174c43580091222 0x12e401280690dc2)) (q (w 0x4019883b0056 0x14c01480610086 0x260a5813e8003 0x63a002c0050005) (w 0x4062402581ce 0x25c4474892e8053 0x24dc18c805f1212 0xce00089b48057)))) (q (q (q (w 0xca021c9bf140d 0x10c1538221081a 0x19c0724033854e 0xcc15381b903a6) (w 0x32c45b86708087 0x39406083bf0d96 0xa9c0dc804303a6 0x272a028c0010066)) (q (w 0x10c0608051108a 0x243c0728223077e 0xa9c0dc81cf03a6 0x5b411040438066) (w 0xce15380330086 0x44a6801b0d25 0xae01589728037 0x10e35c86e706d9))) (q (q (w 0x14602e821f02f5 0x1ab2029c0010ce1 0x435b405f8002 0x19e000839280c3) (w 0x1a4a034c0010d95 0x436240718002 0x20600084bc80fb 0x1a0a041c0010bf5)) (q (w 0x44cf40858002 0x24e00084ce8123 0x2a04dc001138d 0x4010400b8002) (w 0x27600081988043 0x3e2053c00102d1 0xe8c00140018002 0x2d64a5807c815b))))))) (q (q (q (q (q (q (w 0x34a05bca1500f9 0x25fc0344047808e 0x10e02180688173 0xa05dc2250251) (w 0xf7c00140c187b6 0x32e1d88002818b 0xa069c3ad0005 0xe9c00140d5874a)) (q (w 0x35e1cb810a8007 0x75a06cc3970609 0x21206ec90d03aa 0x38630a8071044a) (w 0xe7a072c00907e9 0x1374232842304ae 0x39445040eb89ae 0x3fc025813c81cb))) (q (q (w 0x12e216842b0296 0x214c0a0844908b1 0x12dc48d80c681f3 0x67a063c0e71132) (w 0x3ee11e89df0e52 0x16cc43588031289 0x31e063800508d6 0x31c07ec42700f9)) (q (w 0x4240738104818f 0x1a04119875c81cf 0x1e042f280a50eca 0x251423583c10b52) (w 0x109c07e80e7000a 0x3cc03240c7818e 0x39e12c825d022a 0xe60a581470071)))) (q (q (q (w 0xafa07fc27b01ed 0x239425141058072 0x34c00180a701da 0x42e188824e8213) (w 0x22c02982230fb9 0x175426a876501f6 0xa3408484a300e2 0x45c18b80a7005a)) (q (w 0x9ac1b2810b0006 0x29e01380d30932 0x42e05689a70005 0x1a087c13b01ad) (w 0x27a2003c0c50182 0x28c0fc81fd0476 0x30613d88ef0e76 0xd603187f30069))) (q (q (w 0x18e13381d10fe5 0x2be05880af0015 0x284a058c31301b1 0x6dc05680d50df2) (w 0x1c9c062c493092e 0x1c94069849b0102 0xefc04080c481ab 0x22a206cc0d30936)) (q (w 0x3b4046411184f6 0x125a089c26b0e02 0x5f42de81178102 0x1734265802d0226) (w 0x11ac03880010f06 0x4440708971013e 0x44e24d82230036 0x22600082290111))))) (q (q (q (q (w 0x47e24d816f0f2e 0xb412887150225 0x444070897100c2 0x44408f82230036) (w 0x6c07089710446 0x8a409b86968227 0x4a600d80e112e2 0x5f209ac8030009)) (q (w 0x88c45441378502 0x46c294413b8036 0x44c013800504b6 0x184010802d0406) (w 0x9ac4b8811100e2 0x294111808d01da 0x6c070809f0276 0x44408f81288237))) (q (q (w 0x6c07089710446 0x15842b88134823f 0x18404480050c5a 0x46c00d80e112e2) (w 0x3340014089823e 0x2240138113032a 0x184016811b0512 0xd94440811f00e2)) (q (w 0x25c408881370b7a 0x88c00d809f01c2 0x229418d80a68037 0x88c0fc836504f6) (w 0x5c482408981a6 0x22040858003136e 0x27c06980670126 0x27c0298231010a)))) (q (q (q (w 0xe1b382230112 0x7dc471876513d1 0x9ec07f826311de 0x654143828d005a) (w 0x6c111800306ce 0x35c0464017804e 0xd940cb80c30262 0x9ec14185bd06c2)) (q (w 0x88c0fd81f90366 0x1a044c01b00ba 0x30c056821d02ce 0x88c02e83651102) (w 0x22404580d30036 0x5e111801700c2 0x5c4118806b00a5 0x19c0bd406b8036))) (q (q (w 0x6c50b85bd0113 0x5c012806b010a 0x5e00d80fb0036 0x125c37c827b0215) (w 0x8c43b2808480d7 0x6c0298017014a 0x35c00280028117 0x1ec04680b3024e)) (q (w 0x5c411c852309e2 0x33c00b80a50402 0x21f4030828301fe 0x3dc08c81b30b7a) (w 0x57c045809f0036 0x22c08c80f70366 0x5744f240038036 0x7e40fb80a10092)))))) (q (q (q (q (q (w 0x6c11188a501ee 0x88c2d740038006 0x5fc0ce4017813e 0x277c046811d01c6) (w 0x46404f80f7002e 0x22200bc01b0446 0x9ec08b407b876a 0x28602e89308117)) (q (w 0xc1da80810926 0x5c03d801b004a 0xc408440038006 0xafc01f802d0296) (w 0xa44041826b04f6 0x14c04f817c802f 0x5c24b85bd0fd6 0x3f424d80030102))) (q (q (w 0x163404289db05ea 0x175426a85d310d6 0xa4444585cd09ae 0x5e06f807d00e2) (w 0x9840d680a10091 0xa24016827b120a 0x6e0228071050e 0xc624c88510241)) (q (w 0x6c018826b0509 0x41a00dc05300e2 0x3c403280ef01a2 0xa24020803f81e6) (w 0x2294010802d060e 0x1124018826b04f6 0x1c404181730896 0x25cc03083410002)))) (q (q (q (w 0x1f4001801b000a 0x600b802701fa 0x39c01f841d0739 0x112422583f905ae) (w 0x3bc16b830c8037 0x6c13783c70256 0x840168289050a 0x1374042815d02f2)) (q (w 0x11240f380590996 0x15c42b785730896 0xc3f5818d0572 0x1407e80710106) (w 0x66c00b802700fa 0x6e02980010b7a 0x200c030838700a1 0x14231859b10d6))) (q (q (w 0x27c09b808503ce 0x3f400085bd0036 0x362000c017004e 0x14bc38984a5078a) (w 0xb413580df0fba 0x9c0128088802f 0xc018827b002e 0x407d80530002)) (q (w 0x21410b8052802f 0x16f41408a0d01ee 0x600080fd002e 0x1a6a00bc86906c9) (w 0x1efc4d0401b8c92 0x24a01fc0d5078a 0xf1435d4041859a 0x57404e40458782))))) (q (q (q (q (w 0xf14369405183fa 0xa423a85a90e26 0xc000803101a6 0xefc39289648107) (w 0xa1c151895d0706 0x11c3ec8035137e 0x21ac488403583fa 0xf0c04a40898b66)) (q (w 0x19d43528823078e 0x16a438981450112 0x16d426a85b30ea2 0xd8c0338367006a) (w 0x1c4c10080d300ba 0x20c50684750b52 0xc01880010b7a 0xd601883b505ba))) (q (q (w 0x1c9435d80450389 0x11c3ec80ed050e 0x1a1c1a0805a808b 0x1c9434b86bb0d4a) (w 0x1374389804502de 0x11623a85ab0b52 0x114023c2dd126d 0xd404f80f7026e)) (q (w 0x16f406980010006 0x16f201ac031076a 0x11602e803100a2 0x17402280c70385) (w 0x1ad2022c0350002 0xccc171836d1012 0x9e425584ad0162 0x16143ec892902aa)))) (q (q (q (w 0x1114009804e80a3 0x43c06b8139096e 0xb7406d808d01da 0x1e04028809f1152) (w 0x16a43a984dd0f7a 0xc23a85ab0b62 0x1e41db80d30002 0x27c2de8137076a)) (q (w 0x11c0188035008a 0x4e01883b5008a 0x78450c80e90071 0x135415e82bf03ca) (w 0xc623a800d0b6a 0x40c46282cd0241 0xc183826b0062 0x22941da827b0002))) (q (q (w 0x24c44a440318026 0x1c4c01f83b500d6 0xa404084750b52 0x229413d80010006) (w 0x1ec45240358026 0xc401a80250026 0x3a402580f88063 0xe60a385e70d3e)) (q (w 0x23cc09981eb0dd5 0xf0401c80050682 0x1ef43a78005060e 0xafc2d9886b0b62) (w 0xe623a85b509aa 0x17bc35a80e90011 0xc1c15e82bf0072 0x25cc23a85b509aa)))))))) (q (q (q (q (q (q (w 0x40c020822e8013 0x11d42d587530012 0xed4018803512e6 0x4c135827b114a) (w 0x462004c0030002 0x16ac3a98009002e 0xed4018809f08ea 0xc0008013114a)) (q (w 0x30c4ae83828003 0xe00a82a3054a 0x10c2004c14b0edd 0x28c44f40138872) (w 0x111c3e289e2802b 0x16a438985ab0ea6 0xc637289e2802f 0x209a01ac33b0c61))) (q (q (w 0x45408382bf021a 0x13542d58719006a 0xe619d846d0b6a 0x232c0fb82470029) (w 0x9ec24a403f84f6 0xf404b80148083 0x9ec045831d0092 0x20402080010db6)) (q (w 0x26b4054801a802b 0xc200dc6e50052 0x68c04c403194ba 0x1e6c3b883c50122) (w 0x9540328503088e 0x454082403d91ee 0x240c02482db0336 0x128c1df80c5063a)))) (q (q (q (w 0x17dc4d0869f0072 0x19436d8425007a 0x135c46988f704aa 0xe62da84d50b56) (w 0x5c05b803b0169 0x401c8233058e 0xc400d808108d6 0x1b9400080150052)) (q (w 0x8d40eb8666802f 0xf43b8878f050e 0xc646984471116 0x125424980cb1149) (w 0x135c01889a10e4a 0x6c3cc80290102 0x563728015002e 0x37c0008a2f00bd))) (q (q (w 0x5600a802900fa 0x7200bc4330b31 0x60a00dc465103e 0xa600087db007e) (w 0x48c159830701c9 0x17ac00a8029120a 0xa600082290fb6 0xa240d380bb003d)) (q (w 0x8a40aa80290d32 0x1a2c32e80e90032 0x1d4c2f586ab0fb6 0x1ba42d887bd0b56) (w 0x13542d9886b0b52 0x54002846b0b6a 0x23c4a740298002 0x55413d88cb0da2))))) (q (q (q (q (w 0x5400280290cba 0x6405f80548063 0x1a2407481850073 0x16a4213822f0062) (w 0x21ac2d887bd0ea6 0xa4382833b0b66 0x1423585ab0e32 0x6c26f4031802a)) (q (w 0x3b41cf82ff0a9e 0x32446582d300c6 0xdc13d808f0f22 0x137401886910d3e) (w 0xd419d85b310d6 0x16ac38c80290e0a 0x6e00a800508d6 0x1bac0f9806d0071))) (q (q (w 0x1e4416980c9084e 0x60434840318676 0x1c1400d80bd0062 0x16ac38c80290676) (w 0x21ac2d485b10f7a 0x54002846b0b66 0xa62aa80048037 0x9ec15380230181)) (q (w 0x192011c0150002 0x3ac17d806f017e 0x1437580bd03e6 0x21ac2d480e90bd6) (w 0x1ef400c85ab0b66 0x5d200cc46b0b62 0x1aac34c8019004a 0x5401480c70936)))) (q (q (q (w 0x6600d80230002 0x5400280fd0aad 0x600c800100be 0xc84184812f02b1) (w 0x2643cd888b0382 0x4363898b024a 0x6600086a2802b 0x1ae200dc0010d09)) (q (w 0x436740238002 0xa600086ae804b 0x1a2018c0010ce5 0x434a40358002) (w 0xe600086c6806f 0x76201dc0010bfd 0x4489403d8002 0x1060008992807f))) (q (q (w 0x2612022c0011315 0x405c40478002 0x12e000814e8093 0x6fa027c00112d9) (w 0x407a40518002 0xce000803280ab 0x26ba021c0010085 0x2ac02940018002)) (q (w 0x1d4c00a405b80c2 0x135c01285a90e26 0x1f8c422846d0b56 0x6423685a90e26) (w 0x12200ac845004a 0x8ec3b281db09b2 0x174480801a80bb 0x23f400f405d818e)))))) (q (q (q (q (w 0x5c401e80010082 0x17401b80050076 0x1d4c2d486e90032 0x211400a846d0b56) (w 0x112403f825a8003 0xc4017845900ea 0xb340378073126e 0x11400b81570022)) (q (w 0xa401c80410092 0xcec1a483470026 0xec000801b09be 0x17401b81eb000a) (w 0x132c3a98019002a 0x1d442d887bd0b56 0x6422846d0b66 0x7ac00088c70045))) (q (q (w 0x211400c805d006e 0x1ea2000c015000a 0x4600082290096 0x44009c229006d) (w 0xc2008c0fb0002 0x15740088001046a 0x37400380028003 0x19540c380868007)) (q (w 0x8c023803f05ca 0x41008003009e 0x23dc0148781019e 0xda001c0250e26) (w 0x23dc0018051001e 0x1c4c01280cf00aa 0xa2001c0290dd2 0xac00140078aaa)))) (q (q (q (w 0x142da84d50e32 0x4c23685ab0b52 0x1e0c023855d01f6 0x1c4c01b8005004a) (w 0x3ec009846d0b52 0xac00340038aba 0x402003c55d0006 0x10c18383c10012)) (q (w 0xec00088a911d2 0x16cc43585b10f7a 0x91c07d801308da 0x1c01180410006) (w 0x1c6400180550aba 0x3ec009846d0b56 0x10411b40018aba 0x16c43de80010036))) (q (w 0x157407d801308da 0x443780308003 0xe01a80018aba 0xc016802100ed) (w 0x78002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121),(1,124),(2,2089050),(3,12483739730),(5,36270652577777240387076114),(6,5),(14,1787965339641208836),(19,17046683768),(22,12483231802),(25,17114292407),(32,109),(38,68726859587625),(41,10201530392),(43,1024085),(44,3449189),(45,12618536800308528111647),(47,14228062292),(48,14362280022),(56,12214796342),(62,983146),(66,11275272232),(77,139650191523903),(87,297131906443057227474093228055),(111,8523808879),(140,117110270623897),(150,1783477685348655150),(187,1024068),(411,28253503538),(688,3449175),(806,195721459228708),(957,3113085),(964,572025879535648830),(985,25502392427),(1013,2883609),(1074,8389509228),(1077,3514721),(1179,118211795779737),(1199,12752183465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475463 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x17a004c77b0005 0x403e400f80ae 0x9c06f804c8023 0x4e00180110002) (w 0x2144af82870f11 0xc01380df0026 0x1e22009c0410002 0x4c01380df0136)) (q (w 0x4e00080030082 0x24dc0294005800a 0x5dc43582cd0fd6 0xc00087b30b8a) (w 0x16c00540158022 0xb400381f30232 0x1841a0844b0892 0x1e0088001000a))) (q (q (w 0x74057812d06e1 0xb44003803300e2 0x19341fc815502a6 0x170402c8561066e) (w 0x5403083410012 0x4002844b0892 0x1040088013001a 0xc000800f0006)) (w 0x20800310ca 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u113 Z2488 113)
  have u117 := (R u121 (R u115 (R u113 Z2525 113) 115) 121)
  have u97 := (R u121 (R u115 (R u113 Z2528 113) 115) 121)
  have u81 := (R u121 (R u115 (R u113 Z2529 113) 115) 121)
  have good : Claims4 f s2475463 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1322,(R u115 (R u113 Z2621 113) 115),Z3936⟩,⟨(R u1 Z376 1),(R u90 Z1525 90),(R (R Z3100 u122 122) u123 123),(R Z4043 u117 117)⟩,⟨Z619,Z1880,Z3437,Z619⟩,⟨Z990,(R (R Z2220 u105 105) u123 123),Z3780,Z990⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1374 u89 89) u123 123),(R (R Z2722 u49 49) u61 61),Z3960⟩,⟨(R u90 Z466 90),Z1553,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4087⟩,⟨(R u70 Z676 70),(R u7 Z1973 7),Z3579,(R u70 Z676 70)⟩,⟨(R u6 Z1074 6),Z2306,Z3835,(R u6 Z1074 6)⟩⟩,⟨⟨(R u70 Z273 70),Z1409,(R (R (R Z2801 u114 114) u117 117) u120 120),Z3986⟩,⟨Z510,(R (R u32 Z1611 32) u64 64),Z3317,Z4138⟩,⟨(R u71 Z732 71),(R u57 Z2076 57),Z3653,(R u71 Z732 71)⟩,⟨(R u7 Z1124 7),(R u48 Z2383 48),Z3876,(R u7 Z1124 7)⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1476 u89 89) u125 125),(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z4014⟩,⟨Z569,(R (R Z1744 u97 97) u114 114),Z3378,Z569⟩,⟨Z898,(R (R Z2166 u105 105) u122 122),Z3719,Z898⟩,⟨(R u56 (R u32 Z1172 32) 56),Z2422,Z3906,(R u56 (R u32 Z1172 32) 56)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1339,(R u115 Z2630 115),Z3942⟩,⟨(R u65 Z399 65),(R u32 Z1535 32),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z4063⟩,⟨(R Z628 u69 69),(R u6 Z1912 6),Z3495,(R Z628 u69 69)⟩,⟨Z1001,Z2259,Z3803,Z1001⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u32 Z1382 32),(R u56 Z2755 56),(R Z3970 u117 117)⟩,⟨Z480,Z1575,Z3245,Z4114⟩,⟨(R u7 Z691 7),(R u71 Z1997 71),Z3595,(R u7 Z691 7)⟩,⟨(R u70 Z1089 70),(R (R Z2328 u105 105) u125 125),Z3858,(R u70 Z1089 70)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u90 Z1416 90),(R u56 Z2809 56),Z3994⟩,⟨Z522,(R u1 Z1647 1),Z3321,(R Z4161 u117 117)⟩,⟨(R u48 Z752 48),(R u57 Z2083 57),Z3660,(R u48 Z752 48)⟩,⟨(R u7 Z1130 7),(R u48 Z2387 48),Z3880,(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z1480 u89 89) u125 125),Z3052,Z4021⟩,⟨Z578,(R Z1772 u51 51),Z3386,Z578⟩,⟨(R u115 Z931 115),Z2183,Z3735,(R u115 Z931 115)⟩,⟨(R (R Z1213 u96 96) u120 120),(R Z2430 u112 112),Z3912,(R (R Z1213 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1347 u59 59),(R u115 Z2639 115),Z3946⟩,⟨Z425,(R u32 Z1541 32),Z3200,(R Z4072 u117 117)⟩,⟨(R u6 Z650 6),(R u70 Z1938 70),Z3510,(R u6 Z650 6)⟩,⟨Z1019,(R Z2272 u112 112),Z3826,Z1019⟩⟩,⟨⟨(R Z189 u100 100),(R u32 Z1392 32),(R u50 Z2759 50),Z3976⟩,⟨Z493,(R Z1581 u96 96),(R (R Z3258 u123 123) u125 125),Z4122⟩,⟨(R u71 Z714 71),(R u71 Z2004 71),Z3615,(R u71 Z714 71)⟩,⟨(R u70 Z1097 70),Z2363,Z3862,(R u70 Z1097 70)⟩⟩,⟨⟨(R u7 Z295 7),Z1428,(R u115 Z2849 115),Z3998⟩,⟨(R Z550 u44 44),(R u50 (R u36 Z1696 36) 50),Z3335,(R Z550 u44 44)⟩,⟨(R u1 Z795 1),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3675,(R u1 Z795 1)⟩,⟨(R u71 Z1150 71),(R u48 Z2392 48),Z3884,(R u71 Z1150 71)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u32 Z1485 32),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4029⟩,⟨Z590,(R (R (R (R u36 Z1824 36) u40 40) u44 44) u52 52),Z3422,Z590⟩,⟨Z951,(R (R Z2193 u44 44) u59 59),Z3760,Z951⟩,⟨(R u57 Z1234 57),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3920,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1370 u89 89) u123 123),Z2703,Z3952⟩,⟨Z451,Z1546,(R (R Z3209 u122 122) u125 125),Z4079⟩,⟨(R u70 Z668 70),(R u70 Z1949 70),Z3572,(R u70 Z668 70)⟩,⟨(R (R (R Z1055 u69 69) u81 81) u117 117),(R (R Z2297 u46 46) u61 61),Z3830,(R (R (R Z1055 u69 69) u81 81) u117 117)⟩⟩,⟨⟨(R u6 Z257 6),(R Z1399 u26 26),(R u56 (R u50 Z2765 50) 56),Z3980⟩,⟨Z503,(R Z1585 u96 96),Z3291,Z4130⟩,⟨(R u71 Z726 71),(R u57 Z2067 57),Z3619,(R u71 Z726 71)⟩,⟨Z1110,(R Z2377 u112 112),Z3868,Z1110⟩⟩,⟨⟨(R u71 Z302 71),(R Z1450 u61 61),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z4010⟩,⟨Z555,(R u50 (R u36 Z1707 36) 50),Z3372,Z555⟩,⟨(R u50 Z858 50),Z2156,Z3712,(R u50 Z858 50)⟩,⟨(R u71 Z1156 71),Z2399,Z3900,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u90 Z1513 90),Z3096,Z4034⟩,⟨(R Z602 u5 5),Z1866,Z3432,(R Z602 u5 5)⟩,⟨(R Z973 u52 52),Z2203,Z3764,(R Z973 u52 52)⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),(R Z3930 u117 117),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1328,(R u115 (R u113 Z2623 113) 115),Z3938⟩,⟨(R u1 Z377 1),(R u90 Z1526 90),(R (R Z3101 u122 122) u123 123),Z4045⟩,⟨Z622,(R (R (R Z1901 u69 69) u97 97) u117 117),Z3439,Z622⟩,⟨Z992,(R (R Z2222 u105 105) u123 123),Z3782,Z992⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1375,(R (R Z2725 u49 49) u61 61),Z3961⟩,⟨Z469,Z1571,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4088⟩,⟨(R u70 Z677 70),(R u7 Z1977 7),Z3581,(R u70 Z677 70)⟩,⟨(R u6 Z1076 6),(R (R Z2323 u105 105) u125 125),Z3837,(R u6 Z1076 6)⟩⟩,⟨⟨(R u70 Z277 70),Z1410,(R (R (R Z2802 u114 114) u117 117) u120 120),Z3987⟩,⟨Z516,(R (R u32 Z1612 32) u64 64),Z3318,Z4139⟩,⟨Z739,(R u57 Z2078 57),Z3654,Z739⟩,⟨(R u7 Z1126 7),(R u48 Z2384 48),Z3877,(R u7 Z1126 7)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1477 u89 89) u125 125),(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z4015⟩,⟨Z574,Z1746,Z3382,Z574⟩,⟨Z900,(R (R Z2167 u105 105) u122 122),Z3721,Z900⟩,⟨(R u32 Z1174 32),Z2424,Z3909,(R u32 Z1174 32)⟩⟩⟩,⟨⟨⟨Z35,(R Z1344 u59 59),(R u115 (R u113 Z2632 113) 115),Z3943⟩,⟨(R u65 Z405 65),(R u32 Z1536 32),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4066⟩,⟨(R Z630 u69 69),(R u6 Z1924 6),Z3498,(R Z630 u69 69)⟩,⟨Z1002,Z2265,Z3805,Z1002⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1383,(R u56 Z2756 56),Z3973⟩,⟨Z481,Z1576,Z3246,(R Z4118 u117 117)⟩,⟨(R u7 Z694 7),(R u71 Z1999 71),Z3596,(R u7 Z694 7)⟩,⟨(R u70 Z1091 70),Z2360,Z3859,(R u70 Z1091 70)⟩⟩,⟨⟨(R u7 Z285 7),(R u90 Z1417 90),(R u56 Z2810 56),Z3995⟩,⟨Z525,(R u1 Z1649 1),Z3327,Z4165⟩,⟨(R u48 (R u32 Z755 32) 48),Z2117,Z3661,(R u48 (R u32 Z755 32) 48)⟩,⟨(R u71 Z1144 71),(R u48 Z2388 48),Z3881,(R u71 Z1144 71)⟩⟩,⟨⟨Z315,Z1481,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4022⟩,⟨Z579,(R u115 Z1789 115),Z3412,Z579⟩,⟨(R u115 Z933 115),Z2188,Z3756,(R u115 Z933 115)⟩,⟨(R u57 Z1229 57),(R Z2432 u112 112),Z3917,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1353,(R (R u115 Z2645 115) u123 123),Z3949⟩,⟨Z434,(R u32 Z1543 32),(R (R Z3205 u122 122) u125 125),Z4074⟩,⟨(R u70 Z661 70),(R u70 Z1940 70),Z3512,(R u70 Z661 70)⟩,⟨Z1022,(R (R Z2274 u100 100) u112 112),Z3827,Z1022⟩⟩,⟨⟨(R Z190 u100 100),(R u32 Z1393 32),(R u50 Z2760 50),Z3977⟩,⟨Z495,(R Z1582 u96 96),(R (R Z3259 u123 123) u125 125),Z4123⟩,⟨(R u71 Z717 71),Z2005,Z3616,(R u71 Z717 71)⟩,⟨(R u70 Z1100 70),Z2365,Z3863,(R u70 Z1100 70)⟩⟩,⟨⟨(R u7 Z296 7),Z1430,(R u115 Z2850 115),(R Z4005 u117 117)⟩,⟨(R Z551 u44 44),(R u50 Z1701 50),Z3337,(R Z551 u44 44)⟩,⟨(R u1 Z800 1),(R (R Z2141 u44 44) u58 58),Z3707,(R u1 Z800 1)⟩,⟨(R u71 Z1152 71),Z2393,Z3885,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u32 Z1496 32),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z4030⟩,⟨Z596,(R (R (R (R u36 Z1825 36) u40 40) u44 44) u52 52),Z3424,Z596⟩,⟨Z952,(R (R Z2194 u44 44) u59 59),Z3761,Z952⟩,⟨(R u57 Z1235 57),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3921,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1371 u89 89) u123 123),Z2704,Z3957⟩,⟨(R u90 Z453 90),Z1547,Z3211,Z4080⟩,⟨(R u70 Z670 70),(R u70 Z1950 70),Z3574,(R u70 Z670 70)⟩,⟨Z1057,(R (R Z2299 u46 46) u61 61),Z3831,Z1057⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u90 Z1403 90),(R u56 (R u50 Z2766 50) 56),Z3981⟩,⟨Z504,(R u32 Z1608 32),(R (R (R Z3314 u96 96) u112 112) u120 120),Z4131⟩,⟨(R u71 Z727 71),(R u57 Z2070 57),Z3620,(R u71 Z727 71)⟩,⟨(R u7 Z1116 7),(R Z2379 u112 112),Z3873,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 Z303 71),(R Z1451 u61 61),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4011⟩,⟨Z556,(R u50 Z1710 50),Z3373,Z556⟩,⟨(R Z866 u26 26),Z2158,Z3713,(R Z866 u26 26)⟩,⟨Z1158,Z2419,Z3901,Z1158⟩⟩,⟨⟨Z368,(R u90 Z1514 90),Z3097,Z4037⟩,⟨Z613,Z1869,Z3433,Z613⟩,⟨(R Z976 u52 52),Z2214,Z3775,(R Z976 u52 52)⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3933,(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1333,(R u115 (R u113 Z2624 113) 115),Z3940⟩,⟨(R u1 Z383 1),(R Z1531 u96 96),(R (R Z3102 u122 122) u123 123),Z4046⟩,⟨Z625,(R (R (R Z1903 u69 69) u97 97) u117 117),Z3441,Z625⟩,⟨Z993,Z2252,Z3783,Z993⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 Z1380 32),Z2753,Z3962⟩,⟨Z474,Z1572,(R (R Z3235 u61 61) u64 64),Z4089⟩,⟨(R u70 Z679 70),(R u7 Z1978 7),Z3591,(R u70 Z679 70)⟩,⟨(R u6 Z1077 6),(R (R Z2325 u105 105) u125 125),Z3839,(R u6 Z1077 6)⟩⟩,⟨⟨(R u70 Z278 70),Z1411,Z2806,Z3988⟩,⟨Z519,(R (R u32 Z1613 32) u64 64),Z3319,(R Z4159 u117 117)⟩,⟨(R u48 Z746 48),(R u57 Z2080 57),Z3656,(R u48 Z746 48)⟩,⟨(R u7 Z1127 7),(R u48 Z2385 48),Z3878,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1478 u125 125),(R u57 Z2928 57),Z4017⟩,⟨Z575,(R u36 Z1748 36),Z3384,Z575⟩,⟨(R Z921 u51 51),(R (R Z2168 u105 105) u122 122),Z3722,(R Z921 u51 51)⟩,⟨(R u56 (R u32 Z1178 32) 56),Z2425,Z3910,(R u56 (R u32 Z1178 32) 56)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1345 u59 59),(R u115 (R u113 Z2633 113) 115),Z3944⟩,⟨(R (R Z417 u89 89) u105 105),(R u32 Z1538 32),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z4067⟩,⟨(R u6 Z644 6),(R (R Z1926 u40 40) u46 46),Z3500,(R u6 Z644 6)⟩,⟨Z1003,(R (R Z2270 u100 100) u112 112),Z3806,Z1003⟩⟩,⟨⟨Z141,Z1384,(R u56 Z2757 56),Z3974⟩,⟨Z484,Z1578,Z3247,Z4120⟩,⟨(R u7 Z704 7),(R u71 Z2000 71),Z3613,(R u7 Z704 7)⟩,⟨(R u70 Z1093 70),Z2361,Z3860,(R u70 Z1093 70)⟩⟩,⟨⟨(R u7 Z286 7),Z1421,(R u56 Z2814 56),Z3996⟩,⟨Z526,Z1693,Z3331,Z4166⟩,⟨(R u48 (R u32 Z758 32) 48),Z2126,Z3663,(R u48 (R u32 Z758 32) 48)⟩,⟨(R u71 Z1146 71),(R u48 Z2389 48),Z3882,(R u71 Z1146 71)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u32 Z1483 32),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4023⟩,⟨Z580,(R (R Z1794 u97 97) u100 100),Z3415,Z580⟩,⟨(R u115 Z942 115),(R (R Z2191 u44 44) u59 59),Z3758,(R u115 Z942 115)⟩,⟨(R u57 Z1231 57),(R Z2433 u112 112),Z3918,(R u57 Z1231 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1354,(R u115 Z2682 115),Z3950⟩,⟨(R Z442 u26 26),(R u32 Z1544 32),(R (R Z3206 u122 122) u125 125),Z4075⟩,⟨(R u70 Z664 70),(R u70 Z1941 70),Z3517,(R u70 Z664 70)⟩,⟨(R Z1025 u5 5),(R (R Z2275 u100 100) u112 112),Z3828,(R Z1025 u5 5)⟩⟩,⟨⟨(R u6 Z255 6),(R u32 Z1394 32),Z2761,Z3978⟩,⟨Z496,(R Z1583 u96 96),(R (R Z3260 u123 123) u125 125),(R Z4127 u117 117)⟩,⟨(R u71 Z721 71),(R (R Z2061 u112 112) u120 120),Z3617,(R u71 Z721 71)⟩,⟨(R u70 Z1102 70),Z2372,Z3864,(R u70 Z1102 70)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1439,(R (R Z2856 u117 117) u120 120),(R Z4006 u117 117)⟩,⟨(R Z552 u44 44),(R u36 Z1704 36),Z3339,(R Z552 u44 44)⟩,⟨Z845,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3708,Z845⟩,⟨(R u71 Z1153 71),Z2394,Z3886,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u32 Z1497 32),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4031⟩,⟨Z599,Z1852,Z3425,Z599⟩,⟨Z962,(R (R Z2195 u44 44) u59 59),Z3762,Z962⟩,⟨(R u90 Z1307 90),(R (R u48 (R (R (R Z2461 u40 40) u44 44) u46 46) 48) u64 64),Z3922,(R u90 Z1307 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1372 u89 89) u123 123),Z2716,Z3958⟩,⟨(R u90 Z457 90),Z1549,Z3231,Z4081⟩,⟨(R u70 Z673 70),(R u70 Z1951 70),Z3575,(R u70 Z673 70)⟩,⟨(R u6 Z1069 6),(R (R Z2300 u46 46) u61 61),Z3832,(R u6 Z1069 6)⟩⟩,⟨⟨(R u70 Z271 70),(R u90 Z1404 90),(R u50 Z2770 50),Z3982⟩,⟨Z506,(R (R u32 Z1609 32) u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z4135 u117 117)⟩,⟨(R u71 Z729 71),(R u57 Z2072 57),Z3645,(R u71 Z729 71)⟩,⟨(R u7 Z1118 7),(R Z2381 u112 112),Z3874,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z308 71),(R Z1454 u61 61),(R u56 (R (R Z2882 u40 40) u52 52) 56),Z4012⟩,⟨Z562,(R (R (R Z1742 u97 97) u100 100) u114 114),Z3375,Z562⟩,⟨(R u90 Z882 90),Z2161,Z3716,(R u90 Z882 90)⟩,⟨Z1163,Z2420,Z3902,Z1163⟩⟩,⟨⟨(R u1 Z370 1),Z1516,Z3098,Z4038⟩,⟨Z616,(R Z1874 u5 5),Z3434,Z616⟩,⟨(R Z977 u52 52),(R (R Z2217 u105 105) u123 123),Z3776,(R Z977 u52 52)⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3934,(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1334,(R u115 Z2626 115),Z3941⟩,⟨(R u65 Z396 65),Z1534,Z3158,Z4047⟩,⟨(R Z627 u69 69),Z1905,Z3488,(R Z627 u69 69)⟩,⟨Z998,Z2253,Z3801,Z998⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u32 Z1381 32),(R u56 (R u50 Z2754 50) 56),(R Z3969 u117 117)⟩,⟨Z477,Z1573,(R (R Z3236 u59 59) u64 64),Z4113⟩,⟨Z686,(R u71 Z1988 71),Z3593,Z686⟩,⟨Z1079,(R (R Z2327 u105 105) u125 125),Z3854,Z1079⟩⟩,⟨⟨(R u70 Z279 70),(R u90 Z1415 90),(R u56 Z2808 56),Z3993⟩,⟨Z521,(R u1 Z1644 1),Z3320,(R Z4160 u117 117)⟩,⟨(R u48 (R u32 Z749 32) 48),(R u57 Z2081 57),Z3658,(R u48 (R u32 Z749 32) 48)⟩,⟨(R u7 Z1129 7),(R u48 Z2386 48),Z3879,(R u7 Z1129 7)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1479 u89 89) u125 125),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z4018⟩,⟨Z577,(R u36 Z1751 36),Z3385,Z577⟩,⟨Z929,Z2170,Z3724,Z929⟩,⟨(R u56 (R u32 Z1181 32) 56),Z2427,Z3911,(R u56 (R u32 Z1181 32) 56)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1346 u59 59),(R u115 (R u113 Z2636 113) 115),Z3945⟩,⟨Z421,(R u32 Z1540 32),(R (R (R Z3182 u46 46) u61 61) u64 64),Z4068⟩,⟨(R u6 Z647 6),(R u70 Z1935 70),Z3508,(R u6 Z647 6)⟩,⟨Z1013,(R (R Z2271 u100 100) u112 112),Z3823,Z1013⟩⟩,⟨⟨(R u36 Z161 36),Z1385,(R u50 Z2758 50),Z3975⟩,⟨Z490,Z1579,Z3257,Z4121⟩,⟨(R u7 Z706 7),(R u71 Z2002 71),Z3614,(R u7 Z706 7)⟩,⟨(R u70 Z1095 70),Z2362,Z3861,(R u70 Z1095 70)⟩⟩,⟨⟨(R u7 Z287 7),(R Z1426 u96 96),(R u56 Z2815 56),Z3997⟩,⟨Z527,(R u36 Z1695 36),Z3333,Z4167⟩,⟨(R (R Z789 u96 96) u112 112),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3665,(R (R Z789 u96 96) u112 112)⟩,⟨(R u71 Z1148 71),(R u48 Z2390 48),Z3883,(R u71 Z1148 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u32 Z1484 32),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z4027 u117 117)⟩,⟨Z583,(R (R (R (R u36 Z1820 36) u40 40) u44 44) u52 52),Z3417,Z583⟩,⟨(R Z945 u81 81),(R Z2192 u44 44),Z3759,(R Z945 u81 81)⟩,⟨(R u57 Z1232 57),(R (R u48 (R (R (R Z2456 u40 40) u44 44) u46 46) 48) u64 64),Z3919,(R u57 Z1232 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1365,(R (R (R Z2699 u100 100) u114 114) u120 120),Z3951⟩,⟨(R u90 Z450 90),Z1545,(R (R Z3207 u122 122) u125 125),Z4076⟩,⟨(R u70 Z667 70),(R u70 Z1946 70),Z3531,(R u70 Z667 70)⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),Z2276,Z3829,(R (R (R Z1053 u69 69) u81 81) u117 117)⟩⟩,⟨⟨(R u6 Z256 6),Z1395,(R u56 (R u50 Z2764 50) 56),Z3979⟩,⟨Z500,(R Z1584 u96 96),(R (R Z3263 u123 123) u125 125),Z4129⟩,⟨(R u71 Z723 71),(R (R (R Z2063 u100 100) u112 112) u120 120),Z3618,(R u71 Z723 71)⟩,⟨(R u70 Z1103 70),Z2374,Z3866,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z301 71),Z1445,(R u56 Z2863 56),Z4009⟩,⟨(R Z553 u44 44),(R u50 (R u36 Z1705 36) 50),Z3341,(R Z553 u44 44)⟩,⟨(R u50 Z849 50),Z2154,Z3710,(R u50 Z849 50)⟩,⟨(R u71 Z1155 71),Z2395,Z3896,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u90 Z1512 90),Z3095,Z4033⟩,⟨(R Z601 u5 5),Z1860,Z3427,(R Z601 u5 5)⟩,⟨Z963,Z2201,Z3763,Z963⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u50 Z2560 50),(R Z3929 u117 117),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1373 u123 123),(R (R Z2721 u49 49) u61 61),Z3959⟩,⟨(R u90 Z463 90),Z1550,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4085 u117 117)⟩,⟨(R u70 Z674 70),Z1958,Z3577,(R u70 Z674 70)⟩,⟨(R u6 Z1073 6),(R (R Z2301 u46 46) u61 61),Z3833,(R u6 Z1073 6)⟩⟩,⟨⟨(R u70 Z272 70),(R u90 Z1405 90),(R (R (R Z2800 u114 114) u117 117) u120 120),Z3985⟩,⟨Z507,(R (R u32 Z1610 32) u64 64),(R (R (R Z3316 u96 96) u112 112) u120 120),Z4137⟩,⟨(R u71 Z730 71),(R u57 Z2074 57),Z3651,(R u71 Z730 71)⟩,⟨(R u7 Z1120 7),Z2382,Z3875,(R u7 Z1120 7)⟩⟩,⟨⟨(R u71 Z309 71),Z1457,(R (R u56 (R Z2883 u40 40) 56) u64 64),Z4013⟩,⟨Z563,(R (R (R Z1743 u97 97) u100 100) u114 114),Z3376,Z563⟩,⟨(R (R Z894 u81 81) u114 114),(R (R Z2164 u105 105) u122 122),Z3718,(R (R Z894 u81 81) u114 114)⟩,⟨(R u32 Z1168 32),Z2421,Z3904,(R u32 Z1168 32)⟩⟩,⟨⟨(R u1 Z373 1),Z1517,(R (R Z3099 u122 122) u123 123),Z4039⟩,⟨Z618,(R Z1875 u5 5),Z3436,Z618⟩,⟨Z980,(R (R Z2219 u105 105) u123 123),Z3778,Z980⟩,⟨(R (R u90 Z1321 90) u122 122),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3935,(R (R u90 Z1321 90) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
