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
private def s2475784 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 196625) (lf 286739) (lf 286739)) (lf 837765199746654370) (lf 8781650092566125297862) (lf 210015244501054)) (node (node (lf 139273) (lf 136354072559706) (lf 139273) (lf 139273)) (lf 12416606357) (lf 120960977551514) (lf 3490077)) (node (lf 120407060603027) (lf 12685107357) (lf 128108608643239) (lf 3424599)) (node (lf 15235113123) (lf 14564253833) (lf 69826438324327) (lf 3441021))) (node (node (node (lf 1613957) (lf 16643981329) (lf 1613957) (lf 1613957)) (lf 11879686309) (lf 1744981) (lf 3195139)) (node (lf 82814444134824463330082835) (lf 11437260579666500304918) (lf 6376087631) (lf 3309867)) (node (lf 10478020867438799962132) (lf 8523341883) (lf 13355938164705535279146) (lf 3473761)) (node (lf 56628003282983) (lf 12175328513094859710530) (lf 1144045712428351662) (lf 1187973))) (node (node (node (lf 630801) (lf 102265856147496) (lf 630801) (lf 630801)) (lf 11879702695) (lf 47834326425623) (lf 3227913)) (node (lf 954848892909928580) (lf 66524279021593) (lf 122610245099679) (lf 3440961)) (node (lf 4228112407) (lf 1441185969645944864) (lf 1071985919098699946) (lf 3391851)) (node (lf 22542605918217) (lf 14027432139) (lf 25233924152) (lf 15704563818))) (node (node (node (lf 385041) (lf 139650460008506) (lf 385041) (lf 385041)) (lf 97318457409680) (lf 16711885015) (lf 3522835)) (node (lf 10330428900450345598996) (lf 105015911211163) (lf 15772442787) (lf 3195211)) (node (lf 2214830105) (lf 116561924366468) (lf 139104127639757) (lf 3473779)) (node (lf 58826892337187) (lf 5302214727) (lf 208915598770236) (lf 14227767303)))) (node (node (node (node (lf 1204359) (lf 12482723857) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 14027448525) (lf 141304358756543)) (node (node (lf 1187977) (lf 136354877866086) (lf 1187977) (lf 1187977)) (lf 12416491669) (lf 121510733455517) (lf 3178789)) (node (lf 120409073901723) (lf 16980091053) (lf 1071984270166999206) (lf 3359067)) (node (lf 3020202019) (lf 15638143113) (lf 69826438291503) (lf 3359103))) (node (node (node (lf 319495) (lf 17046683665) (lf 319495) (lf 319495)) (lf 15906349229) (lf 1531270608053633044) (lf 3293443)) (node (lf 10403111059) (lf 1396149973103722518) (lf 8523604055) (lf 3424567)) (node (lf 10805813397) (lf 140200551866543) (lf 131407546245323) (lf 3375461)) (node (lf 6912532515) (lf 129207314784459) (lf 7315529777) (lf 11275378728))) (node (node (node (lf 9887797121271134814212) (lf 126455112319016) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452267) (lf 1540278906820018198) (lf 3195149)) (node (lf 5838675991) (lf 94902964506261946789871642) (lf 140202699579551) (lf 3547567)) (node (lf 10671579287) (lf 5033730115) (lf 7315742797) (lf 3539307)) (node (lf 10920724719606218129416) (lf 14027432133) (lf 25233924152) (lf 16912523388))) (node (node (node (lf 9961593105864873607174) (lf 128657088397396) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 483379) (lf 52232909905995) (lf 3211543)) (node (lf 1269787) (lf 846779546229620890) (lf 23891640356) (lf 3342667)) (node (lf 10805805200) (lf 12027664488512300269574) (lf 130307833036972) (lf 3375481)) (node (lf 10994520702001000833058) (lf 7449731143) (lf 208915598770236) (lf 14630469639)))) (node (node (node (node (lf 1089541) (lf 14362001425) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 5704933443) (lf 140754602934462)) (node (node (lf 1204243) (lf 138554169589866) (lf 1204243) (lf 1204243)) (lf 101167016476820) (lf 139103053717661) (lf 3326245)) (node (lf 981886983952629915) (lf 516155) (lf 16712016103) (lf 3490139)) (node (lf 11342749859) (lf 1044953874094915720) (lf 140203773485263) (lf 3473791))) (node (node (node (lf 1368199) (lf 14227767320) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 121510599237781) (lf 3416479)) (node (lf 1220629) (lf 466969) (lf 52232909938767) (lf 3359035)) (node (lf 8117414157133615939732) (lf 139650796044446) (lf 131407411962059) (lf 3506533)) (node (lf 127004935774371) (lf 1679437) (lf 202317522141232) (lf 14228168788))) (node (node (node (lf 1286277) (lf 139649252048936) (lf 1286277) (lf 1286277)) (lf 8781505959783715651750) (lf 122609976533143) (lf 3326221)) (node (lf 5838725143) (lf 105016045559987) (lf 6376005665) (lf 3293509)) (node (lf 14966579351) (lf 11880072519325024026691) (lf 7315742765) (lf 3441009)) (node (lf 128105521160329) (lf 15906480325) (lf 136904835801273) (lf 1105937))) (node (node (node (lf 1302663) (lf 119861129461846) (lf 1302663) (lf 1302663)) (lf 3959840787) (lf 1558295504352788506) (lf 3424537)) (node (lf 32437539397651) (lf 4094124061) (lf 1892455) (lf 3375445)) (node (lf 3422855203) (lf 15503909063) (lf 8523735147) (lf 3473785)) (node (lf 129204361732267) (lf 14966989007) (lf 139104127525053) (lf 15704342535)))) (node (node (node (node (lf 565253) (lf 15435874321) (lf 565253) (lf 565253)) (lf 90673421238059478307651620) (lf 5839151123) (lf 17249059064)) (node (node (lf 1812127763) (lf 139654889193596) (lf 1812127763) (lf 1812127763)) (lf 4228276263) (lf 1135028616763637916) (lf 3522857)) (node (lf 4093878299) (lf 516143) (lf 136355080093864) (lf 3342687)) (node (lf 1368103) (lf 58829979623499) (lf 1144045712696983758) (lf 1089543))) (node (node (node (lf 9740061023700435124228) (lf 15704342552) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4228243495) (lf 118761551593620) (lf 3547567)) (node (lf 10182728842672787832836) (lf 8120639513) (lf 69825364418639) (lf 3277117)) (node (lf 6375612447) (lf 4094107697) (lf 1071986469458690250) (lf 3424615)) (node (lf 1035920284480454790) (lf 5436448837) (lf 1859763) (lf 14630821978))) (node (node (node (lf 1679517) (lf 126456320278586) (lf 1679517) (lf 1679517)) (lf 3288703017) (lf 999917878962077846) (lf 3260687)) (node (lf 117658348609670) (lf 103916399648923) (lf 193520355377184) (lf 3227975)) (node (lf 2214846489) (lf 5704818755) (lf 8389501005) (lf 3539313)) (node (lf 8560118005452542083208) (lf 5436465227) (lf 136904768684216) (lf 11274616839))) (node (node (node (lf 1695903) (lf 138552827412566) (lf 1695903) (lf 1695903)) (lf 12550824099) (lf 122610245001371) (lf 3195163)) (node (lf 10404224882845128286226) (lf 8389107757) (lf 196819494158374) (lf 3490133)) (node (lf 15235063971) (lf 15637995717) (lf 7449927759) (lf 3219847)) (node (lf 102816082649251) (lf 16040714443) (lf 139104060407996) (lf 16912449543))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1187864) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053937981860438178) (lf 1712209) (lf 1720444884026638398)) (node (node (lf 270353) (lf 138553095848026) (lf 270353) (lf 270353)) (lf 12685041813) (lf 122060489179290) (lf 3359007)) (node (lf 120409073885339) (lf 16980091067) (lf 131407277777095) (lf 3473751)) (node (lf 8338730055520019054755) (lf 15638077637) (lf 61030076833871) (lf 3473789))) (node (node (node (lf 1105927) (lf 16644186232) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 46734814781461) (lf 3219847)) (node (lf 10134659219) (lf 1396149973103820838) (lf 8523604059) (lf 3457325)) (node (lf 10537361557) (lf 69823216705567) (lf 13355938164705535279146) (lf 3490145)) (node (lf 6912548903) (lf 12175328519692063703115) (lf 7449976913) (lf 196613))) (node (node (node (lf 368645) (lf 116559507521576) (lf 368645) (lf 368645)) (lf 12819243183) (lf 52232641372183) (lf 3293449)) (node (lf 1237015) (lf 16711622825) (lf 140202699612367) (lf 3473729)) (node (lf 6375596055) (lf 1441185969377509408) (lf 1941613) (lf 3441003)) (node (lf 26940786647049) (lf 13758980293) (lf 25233924152) (lf 16643981317))) (node (node (node (lf 647185) (lf 117661971955796) (lf 647185) (lf 647185)) (lf 97318457376912) (lf 16711885013) (lf 3178773)) (node (lf 10330428896601853558792) (lf 855787295844221098) (lf 128658297348258) (lf 3244363)) (node (lf 270365) (lf 1630279) (lf 139104127639725) (lf 3506547)) (node (lf 58827831877675) (lf 6375989323) (lf 25502392380) (lf 14228185172)))) (node (node (node (node (lf 1335431) (lf 12483436602) (lf 1335431) (lf 1335431)) (lf 3020251173) (lf 114912791199888) (lf 140203773386943)) (node (node (lf 1319057) (lf 138553901154406) (lf 1319057) (lf 1319057)) (lf 12684927125) (lf 139103053766861) (lf 3195173)) (node (lf 120409073868947) (lf 16980091037) (lf 1044962122311188646) (lf 3391835)) (node (lf 3020234789) (lf 1044953874766020804) (lf 140203773485287) (lf 3383707))) (node (node (node (lf 581639) (lf 17046839422) (lf 581639) (lf 581639)) (lf 8707709976289488486564) (lf 1531270608053633044) (lf 3318163)) (node (lf 12013723795) (lf 1396149972701069334) (lf 6376054815) (lf 3473719)) (node (lf 12684861589) (lf 140200551866527) (lf 130307900334283) (lf 3391845)) (node (lf 6912598055) (lf 129207314800843) (lf 202317522370640) (lf 12482723845))) (node (node (node (lf 1286289) (lf 128654135607336) (lf 1286289) (lf 1286289)) (lf 12819226791) (lf 1540282755446259734) (lf 3244301)) (node (lf 2080563219) (lf 11584834534455804051498) (lf 1004422578034032798) (lf 3490115)) (node (lf 12819095707) (lf 5570601027) (lf 7315742765) (lf 3285391)) (node (lf 101716168335497) (lf 14832771277) (lf 141303956185305) (lf 17046683653))) (node (node (node (lf 1302673) (lf 136353669906516) (lf 1302673) (lf 1302673)) (lf 417827) (lf 52232909840411) (lf 3227927)) (node (lf 17044376608787) (lf 855786745484361882) (lf 23891312676) (lf 3391821)) (node (lf 1335331) (lf 12027736546106338197510) (lf 138554371571884) (lf 3408249)) (node (lf 10994736874783114616866) (lf 7449862223) (lf 141304224653533) (lf 14630838362)))) (node (node (node (node (lf 73733) (lf 14362484822) (lf 73733) (lf 73733)) (lf 4094009381) (lf 5704933395) (lf 140203706269886)) (node (node (lf 1543675923) (lf 139653681234026) (lf 1543675923) (lf 1543675923)) (lf 103366039732372) (lf 1135028616763703500) (lf 3211559)) (node (lf 981886983818403986) (lf 4228341807) (lf 136904835915945) (lf 3539291)) (node (lf 11611185315) (lf 1044953874766020744) (lf 140203773485231) (lf 3506559))) (node (node (node (lf 1630343) (lf 14362001432) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 121510330671253) (lf 3449251)) (node (lf 46730922074131) (lf 991289) (lf 69825364451415) (lf 3391803)) (node (lf 1302559) (lf 1144019321196232862) (lf 131407411962027) (lf 3539301)) (node (lf 127005338443943) (lf 5436448843) (lf 202317387923504) (lf 14362001413))) (node (node (node (lf 1417349) (lf 116560715481146) (lf 1417349) (lf 1417349)) (lf 1450033) (lf 122060287959238) (lf 3162383)) (node (lf 84023517438318590189256710) (lf 105016045559979) (lf 23623090256) (lf 3342661)) (node (lf 14966841503) (lf 1613893) (lf 1024109) (lf 3457393)) (node (lf 6789194545579406164104) (lf 15906611405) (lf 140754200363224) (lf 1187975))) (node (node (node (lf 1433735) (lf 126458199326806) (lf 1433735) (lf 1433735)) (lf 1532083) (lf 122610379350219) (lf 3490073)) (node (lf 50031738724379) (lf 8389107771) (lf 61029808136231) (lf 3391829)) (node (lf 2886000675) (lf 127008023109831) (lf 7449960527) (lf 3506553)) (node (lf 102815948431523) (lf 16040730831) (lf 140754468831452) (lf 15704580202)))) (node (node (node (node (lf 1122437) (lf 15436226662) (lf 1122437) (lf 1122437)) (lf 11611234469) (lf 6107586627) (lf 17249042680)) (node (lf 3422740499) (lf 4228276247) (lf 1135028616360984732) (lf 3162411)) (node (lf 2214830101) (lf 516127) (lf 1925227) (lf 3375457)) (node (lf 2751782947) (lf 58829979639883) (lf 1144045712696983726) (lf 1106053))) (node (node (node (lf 756683911430455428) (lf 16643981336) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449468967) (lf 120960574849172) (lf 3383707)) (node (lf 10537312403) (lf 3825541145) (lf 105785658223678075989245982) (lf 3350935)) (node (lf 2080595991) (lf 11806195463340117327904) (lf 1071986469458690218) (lf 3457383)) (node (lf 1035923583015338118) (lf 7315529805) (lf 1851570) (lf 15435874309))) (node (node (node (lf 1679533) (lf 128655343566906) (lf 1679533) (lf 1679533)) (lf 401453) (lf 122060220711062) (lf 3293455)) (node (lf 18143619768341) (lf 103916399583387) (lf 23622975520) (lf 3293511)) (node (lf 2214846489) (lf 5704884293) (lf 8389500973) (lf 3359091)) (node (lf 8560118009301034123400) (lf 5436465223) (lf 1153058409375531192) (lf 11275395112))) (node (node (node (lf 1695919) (lf 139652339056726) (lf 1695919) (lf 1695919)) (lf 12550824083) (lf 122060556427466) (lf 3244315)) (node (lf 10404368998033204142098) (lf 8389107741) (lf 1612349146650951718) (lf 3539285)) (node (lf 11476983971) (lf 14564335815) (lf 7449927727) (lf 3375485)) (node (lf 129204361715875) (lf 14966972615) (lf 2089087) (lf 16912539772))))) (node (node (node (node (node (lf 1204357) (lf 11274616849) (lf 1204357) (lf 1204357)) (lf 1053944578930204834) (lf 663631) (lf 1720444884026638398)) (node (node (lf 401425) (lf 139652607492186) (lf 401425) (lf 401425)) (lf 12013838485) (lf 121510733455565) (lf 3490079)) (node (lf 102815008776339) (lf 139100906021037) (lf 131407143526599) (lf 3490135)) (node (lf 1351717) (lf 15638143173) (lf 61030076833839) (lf 3506557))) (node (node (node (lf 73735) (lf 16912449553) (lf 73735) (lf 73735)) (lf 12684992677) (lf 186922681647172) (lf 3227907)) (node (lf 10403094675) (lf 1396149973103820822) (lf 6376087583) (lf 3359031)) (node (lf 12684861595) (lf 8523341871) (lf 1630362445917274154) (lf 3514795)) (node (lf 3154436131) (lf 120410416455883) (lf 7449976881) (lf 1089560))) (node (node (node (lf 368669) (lf 117659019165736) (lf 368669) (lf 368669)) (lf 11745452199) (lf 1540282755446358086) (lf 3326217)) (node (lf 1677910035) (lf 16644513960) (lf 140202699612319) (lf 3506497)) (node (lf 6375858207) (lf 1441184869865881632) (lf 893035) (lf 3457387)) (node (lf 10920724719606218145828) (lf 14832738507) (lf 25233924152) (lf 16644087928))) (node (node (node (lf 385055) (lf 119860995244116) (lf 385055) (lf 385055)) (lf 97318323159184) (lf 136354006221012) (lf 3195157)) (node (lf 10330428900450345598984) (lf 855787295844221082) (lf 7315431461) (lf 3260747)) (node (lf 270361) (lf 56630687883331) (lf 138554371817676) (lf 3539315)) (node (lf 58827831894059) (lf 7449731147) (lf 208915598770236) (lf 14362001415)))) (node (node (node (node (lf 1335443) (lf 14227767313) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 5839167571) (lf 140754603065566)) (node (node (lf 1450129) (lf 139653412798566) (lf 1450129) (lf 1450129)) (lf 103366442500260) (lf 139103053766813) (lf 3227941)) (node (lf 837756402579759250) (lf 1135011022429847708) (lf 1071984270166769830) (lf 3440987)) (node (lf 10773096719422698307588) (lf 972891882010476680) (lf 131407411994831) (lf 3408255))) (node (node (node (lf 1122439) (lf 11274616856) (lf 1122439) (lf 1122439)) (lf 1433647) (lf 186922681532436) (lf 3326211)) (node (lf 12013756563) (lf 1515577) (lf 8523604047) (lf 3506487)) (node (lf 14832345237) (lf 105015844126878) (lf 130307900334251) (lf 3424613)) (node (lf 88859811084653856798556166) (lf 119860593524939) (lf 202317522370608) (lf 12483338298))) (node (node (node (lf 1417361) (lf 136350717116456) (lf 1417361) (lf 1417361)) (lf 16040452263) (lf 12617996332616565440534) (lf 3260685)) (node (lf 47830836371475) (lf 11584834534455804051482) (lf 1144036915530023070) (lf 3178821)) (node (lf 14966579355) (lf 5033746499) (lf 8389501035) (lf 3375473)) (node (lf 101716705222793) (lf 15906513101) (lf 141303956185273) (lf 17046741118))) (node (node (node (lf 1433745) (lf 138552693194836) (lf 1433745) (lf 1433745)) (lf 417811) (lf 1558297154224275530) (lf 3375385)) (node (lf 32437673631771) (lf 1548349) (lf 195720318058532) (lf 3195219)) (node (lf 2617548835) (lf 14430101703) (lf 1957999) (lf 3424633)) (node (lf 96218878664867) (lf 14027448523) (lf 141304224653501) (lf 15435874311)))) (node (node (node (node (lf 172037) (lf 14630469649) (lf 172037) (lf 172037)) (lf 7315234853) (lf 6107619411) (lf 141304359002361)) (node (node (lf 1812111379) (lf 138555109113976) (lf 1812111379) (lf 1812111379)) (lf 103366442385556) (lf 995415378645057692) (lf 3424553)) (node (lf 1286173) (lf 4228341791) (lf 15638257833) (lf 3277151)) (node (lf 11611218085) (lf 1044953874766004360) (lf 140203773452495) (lf 3539327))) (node (node (node (lf 1122313) (lf 14630469656) (lf 1122313) (lf 1122313)) (lf 4228243499) (lf 120960776315076) (lf 3482023)) (node (lf 46731190509587) (lf 3825541145) (lf 52232909938719) (lf 3440955)) (node (lf 2214846487) (lf 139650795946142) (lf 131407411765419) (lf 3359079)) (node (lf 127005338427555) (lf 5167996997) (lf 679987) (lf 14362386518))) (node (node (node (lf 1679493) (lf 117660227125306) (lf 1679493) (lf 1679493)) (lf 3288719401) (lf 122060287959190) (lf 3211535)) (node (lf 118208171532435) (lf 105016045559963) (lf 23623090208) (lf 3162439)) (node (lf 8191210140627843104918) (lf 46734412128323) (lf 893005) (lf 3482023)) (node (lf 8560118009301034123428) (lf 8707854109071898132676) (lf 140754200363192) (lf 196615))) (node (node (node (lf 1695879) (lf 128657222615126) (lf 1695879) (lf 1695879)) (lf 1466531) (lf 122610379350171) (lf 3522841)) (node (lf 50031738740763) (lf 68723570860077) (lf 196819964190790) (lf 3424597)) (node (lf 10699336765825203077155) (lf 1035945575865442438) (lf 7449960495) (lf 3539321)) (node (lf 129204227498147) (lf 13893198023) (lf 140754468831420) (lf 16643981319)))) (node (node (node (node (lf 1220741) (lf 15704342545) (lf 1220741) (lf 1220741)) (lf 12684992683) (lf 6107586579) (lf 3162371)) (node (lf 5570224147) (lf 3422871575) (lf 1826911) (lf 3195179)) (node (lf 4093911069) (lf 1040447) (lf 1630363545496281162) (lf 3408225)) (node (lf 56627600613411) (lf 58829979607107) (lf 1076488969238724782) (lf 1187845))) (node (node (node (lf 237585) (lf 16912449560) (lf 237585) (lf 237585)) (lf 7449600047) (lf 1761367) (lf 3178761)) (node (lf 14295408787) (lf 8120639529) (lf 122610245099727) (lf 3375425)) (node (lf 4228112411) (lf 1441185969646010416) (lf 1071986469458493610) (lf 3539303)) (node (lf 1384489) (lf 7315497029) (lf 2039929) (lf 15436128358))) (node (node (node (lf 918828892453732484) (lf 136351925076026) (lf 918828892453732484) (lf 918828892453732484)) (lf 401449) (lf 14564384981) (lf 3326223)) (node (lf 31337759301653) (lf 105015911276715) (lf 15772475619) (lf 3342663)) (node (lf 270367) (lf 11953868503918561476612) (lf 8389501005) (lf 3391859)) (node (lf 8560118009301034107016) (lf 6376005711) (lf 2072701) (lf 12482723847))) (node (node (node (lf 927837191354318982) (lf 126458467762266) (lf 927837191354318982) (lf 927837191354318982)) (lf 12685090995) (lf 122060556427418) (lf 3277083)) (node (lf 120407194837147) (lf 11658900734477227884572) (lf 131407277777123) (lf 3359063)) (node (lf 12013854883) (lf 15638077639) (lf 8523735119) (lf 3391869)) (node (lf 129205167055019) (lf 16040714439) (lf 210015244632158) (lf 17046683655))))) (node (node (node (node (node (lf 1335429) (lf 11275477032) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 663629) (lf 141304358887647)) (node (node (lf 663569) (lf 128658296356966) (lf 663569) (lf 663569)) (lf 12685090965) (lf 139103053766869) (lf 3457315)) (node (lf 120407194820755) (lf 139100906021021) (lf 1071984270166999238) (lf 3539287)) (node (lf 2751766563) (lf 15637979273) (lf 69826438291535) (lf 3539325))) (node (node (node (lf 188423) (lf 16912621692) (lf 188423) (lf 188423)) (lf 15906218149) (lf 186922681647124) (lf 3260675)) (node (lf 12013707411) (lf 1396146674166186006) (lf 6376054863) (lf 3408183)) (node (lf 14832345243) (lf 8523341855) (lf 131407546245347) (lf 3539297)) (node (lf 56628003266595) (lf 129206509478091) (lf 7449747505) (lf 11274616837))) (node (node (node (lf 630829) (lf 119858042454056) (lf 630829) (lf 630829)) (lf 12819226795) (lf 1540282755446358038) (lf 3178765)) (node (lf 2080579607) (lf 1531963) (lf 140202699579599) (lf 3522881)) (node (lf 86441664369572614550798358) (lf 4765294659) (lf 8389501035) (lf 3506539)) (node (lf 10920724719606218145800) (lf 15906480331) (lf 25233924152) (lf 16912449541))) (node (node (node (lf 647215) (lf 126458065109076) (lf 647215) (lf 647215)) (lf 1466419) (lf 1794139) (lf 3277077)) (node (lf 10330428900450345582600) (lf 855787295844155546) (lf 23891640388) (lf 3293515)) (node (lf 10805821584) (lf 56630687948871) (lf 138554371817644) (lf 3252619)) (node (lf 58827831861283) (lf 6375989319) (lf 208915598770236) (lf 14362402902)))) (node (node (node (node (lf 89070240841860) (lf 14228267092) (lf 89070240841860) (lf 89070240841860)) (lf 4094042157) (lf 6107603027) (lf 140754603065534)) (node (node (lf 1712273) (lf 136355146301546) (lf 1712273) (lf 1712273)) (lf 103366442500244) (lf 139103053717709) (lf 3309861)) (node (lf 981871590655615122) (lf 1564735) (lf 1071983720075411622) (lf 3473755)) (node (lf 95119098552483) (lf 1044949476048404616) (lf 131407411994799) (lf 3441023))) (node (node (node (lf 1237127) (lf 12482723864) (lf 1237127) (lf 1237127)) (lf 3288719403) (lf 121510599237829) (lf 3350935)) (node (lf 801725406134829203) (lf 466985) (lf 8523603999) (lf 3522871)) (node (lf 14832607389) (lf 139650796044462) (lf 130307900137643) (lf 3457381)) (node (lf 96218610196643) (lf 128656686547147) (lf 1657385143260282928) (lf 14227767301))) (node (node (node (lf 1679505) (lf 138549740404776) (lf 1679505) (lf 1679505)) (lf 16040583343) (lf 122610110881991) (lf 3293453)) (node (lf 5838659603) (lf 11584834533905444192282) (lf 1144036915261587614) (lf 3195205)) (node (lf 12819095703) (lf 5570617411) (lf 7315742797) (lf 3408241)) (node (lf 128105521225897) (lf 14832738501) (lf 141303956054201) (lf 1187847))) (node (node (node (lf 1695889) (lf 139652204838996) (lf 1695889) (lf 1695889)) (lf 3959840803) (lf 1558297154224275482) (lf 3408153)) (node (lf 50029859676187) (lf 4094124077) (lf 195720318058532) (lf 3342675)) (node (lf 2885984291) (lf 15503843527) (lf 7449960551) (lf 3449251)) (node (lf 102816082665643) (lf 14027448519) (lf 141304224522429) (lf 15436144742)))) (node (node (node (node (lf 303109) (lf 14630920282) (lf 303109) (lf 303109)) (lf 7315365933) (lf 5839151171) (lf 17249059068)) (node (node (lf 3422724115) (lf 139654620758136) (lf 3422724115) (lf 3422724115)) (lf 3825623079) (lf 1135028616763703452) (lf 3457321)) (node (lf 1946378261) (lf 8523341883) (lf 16712016041) (lf 3318163)) (node (lf 774711505958748292) (lf 1663051) (lf 140203773452463) (lf 1105925))) (node (node (node (lf 9739988966106397196292) (lf 15435874328) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449468971) (lf 120960776315028) (lf 3514795)) (node (lf 46731190542357) (lf 8120639529) (lf 69825364451359) (lf 3522875)) (node (lf 4228128799) (lf 4228358193) (lf 129207851638955) (lf 3408231)) (node (lf 783718705347707014) (lf 7315497035) (lf 24830951474) (lf 14630469637))) (node (node (node (lf 1417373) (lf 119859250413626) (lf 1417373) (lf 1417373)) (lf 401455) (lf 118761685827734) (lf 3244303)) (node (lf 86871553228934) (lf 103916399648939) (lf 193520355377184) (lf 3211591)) (node (lf 2214846493) (lf 5167947843) (lf 892973) (lf 3506545)) (node (lf 8560081976655523119240) (lf 1695823) (lf 140754200232120) (lf 1105944))) (node (node (node (lf 1433759) (lf 136353804124246) (lf 1433759) (lf 1433759)) (lf 1466515) (lf 121510733373595) (lf 3162395)) (node (lf 50031738707987) (lf 68723570860061) (lf 196819964190758) (lf 3473749)) (node (lf 11476967587) (lf 14564253893) (lf 8523735143) (lf 3187075)) (node (lf 129205167038635) (lf 14966972619) (lf 140754468700348) (lf 16644104312)))) (node (node (node (node (lf 1351813) (lf 15704662122) (lf 1351813) (lf 1351813)) (lf 15906218155) (lf 102157552558725185994768402) (lf 3187075)) (node (lf 5570256915) (lf 4228177943) (lf 6376087639) (lf 3244331)) (node (lf 4093878293) (lf 8523341855) (lf 1630363545496281130) (lf 3440993)) (node (lf 3154452519) (lf 12175256455500821782594) (lf 1144045712696787118) (lf 1089553))) (node (node (node (lf 368657) (lf 17046683672) (lf 368657) (lf 368657)) (lf 11879702699) (lf 52232641470487) (lf 3211529)) (node (lf 14295474325) (lf 8120639513) (lf 140202699612375) (lf 3408193)) (node (lf 6375596059) (lf 1441185969646010400) (lf 1062978719843958954) (lf 3359083)) (node (lf 26940786663461) (lf 12249124497688531386436) (lf 3080313) (lf 15704342533))) (node (node (node (lf 253969) (lf 138550948364346) (lf 253969) (lf 253969)) (lf 97318524526761) (lf 136903762043093) (lf 3424531)) (node (lf 10330320810210796666888) (lf 105015911276699) (lf 15504007331) (lf 3162443)) (node (lf 2214830105) (lf 14295867589) (lf 8389500973) (lf 3424627)) (node (lf 1400875) (lf 7449747535) (lf 25502392428) (lf 12483354682))) (node (node (node (lf 1187857) (lf 128657491050586) (lf 1187857) (lf 1187857)) (lf 12416606373) (lf 999920078253801626) (lf 3391773)) (node (lf 102814874558611) (lf 12685107373) (lf 128108608643271) (lf 3408215)) (node (lf 15235080355) (lf 15638143175) (lf 8523735087) (lf 3416479)) (node (lf 129205167022243) (lf 16040845519) (lf 210015244632126) (lf 17046757502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x171a44dc2ad0519 0x1e2c3b445c78566 0x22762db85c10eb6 0x177c44fc6330f01) (w 0x228e32a80689143 0x1a431087790ca9 0x6a40d588a58006 0x22a61b88452914f)) (q (w 0x11ea455c3210bfd 0x22be1d588ad8986 0x22c62b1856100b9 0x18ec459c7690b7d) (w 0x22de0c284e8916b 0x1e2c35248b98a86 0x171415187691177 0x18743bb8646917b))) (q (q (w 0x3a45fc0030092 0x187400148c189c2 0x23162b784f69187 0x192602486230c91) (w 0xf1c02e46558caa 0x231e29d85410452 0x232613c827b001d 0x172465c3071161)) (q (w 0x18ec37848cd8916 0x234626e85ba919f 0x1bf2469c52d0b75 0x68c15148cf919e) (w 0x235e06482a491ab 0x11f246cc6350e5d 0x132430948db8216 0x2c421348dd8656)))) (q (q (q (w 0x23863aa873a91bf 0xa8c27b88e38d56 0x34406788a691cb 0x1cac3bf876a91cf) (w 0x23ae16c847c91d3 0x1202476c3c70be5 0x87c02e48ef878e 0x137c00748f1878e)) (q (w 0x23d6127807c91e7 0x1dec39fc78b0e7d 0x23e62a6851c91ef 0x150247dc5450a3d) (w 0xff403e48fd83fe 0xff447a48ff8b2e 0x1b7c3bb86cc91eb 0x240611781e88dbf))) (q (q (w 0x23b2481c45f08a9 0x2f421b48ed878a 0x241e3c58734920b 0x24261b8846108ad) (w 0x10a2485c45d08ad 0xd9c222490d881e 0x1b62487c4150962 0x244e32b89118ece)) (q (w 0x1e3a48ac3710a15 0x246638089178ede 0xd9c22283eb09e9 0x24761b8890a9237) (w 0x18ec48fc7690b91 0x248e13385b69243 0x1dc2358c63b0d61 0x12fc22d49258eaa))))) (q (q (q (q (w 0x1db43b78750924f 0x24ae48387689253 0x1e2c3c4492d89ea 0x17fc498c769125f) (w 0x1762499c5770b92 0x1dfc37949358586 0x1cbc3aa86f6926f 0x24ee1b184569273)) (q (w 0x170a37cc6370df1 0x15b428449319262 0x24964928696927b 0x180249fc49d08a9) (w 0x18c439b49418946 0x6400a890c9287 0x251622f85d8921b 0x251e318877d0bc5))) (q (q (w 0x1dac4a4c77f0ef9 0x120a4a5c5c90bc6 0x1a5a4a6c4bd0756 0xbcc2f146978c6a) (w 0x542068428929f 0x1d342d649518032 0xb924a9c7890c76 0x1e2430049558606)) (q (w 0x154c27449578c76 0x256e24e84d492b3 0xb9233cc7790cf1 0x10b43d7495d84e6) (w 0x18041f585fe92bf 0x258e28b893492c3 0x1b04319876d0b81 0x1db43b786c092cb)))) (q (q (q (w 0x19de3bb867692cf 0x1af24b4c6330ed9 0x25b6352896b8f16 0x17fa4b7c5770bfd) (w 0x117c4b14917922e 0x25ce392867292e3 0x170c07389758ee6 0x25e63bf872a92ef)) (q (w 0x170a498c9310bf9 0x25ee33986370ee6 0x13d24bec3df0bf9 0x1afc19f497f86c6) (w 0x260e319871e9303 0x1c6a4c2c24b00f9 0x4c4bb4987925e 0x22d43c44977802a))) (q (q (w 0x25de15f8976916b 0x25da4c4c3710a0d 0x1654306497782ca 0x18024c6c4c71317) (w 0x15dc27b498f8952 0x264e2bb84f49323 0x17524cac89f0de9 0x5c27549978a2e)) (q (w 0x24bc39449998032 0x1a563b786949337 0x1a624cec5870bf9 0x42c17546998c72) (w 0x26862a985de933f 0x1c7c4ad890312bd 0x19c431886330de6 0x4c0b280e70cde)))))) (q (q (q (q (q (w 0x1ecc0618019002a 0x1bcc3bf871c92b7 0x256e158895a92bf 0x26624d1c10b0905) (w 0x127c23749a58e5e 0x3244ad49a7882a 0xd0c2d384d892b7 0x1a4317865c9353)) (q (w 0x6400a842c8c5f 0x26ae21982928cbb 0x1f0a4bec3dd12f9 0x2ba4adc95b12ee) (w 0x154c2f049778216 0x26be4ad87a2935b 0x11124d8c78b0df9 0x18d44d248cf919e))) (q (q (w 0x1c024d2c9510dee 0x246422249b38ede 0x26de18e8600936b 0x24bc3bd49b98952) (w 0x141a4dec5df1377 0x1cbc27549bf89ba 0x17fa4e0c6f70c6a 0x24dc3b549c3863a)) (q (w 0x271e190898e938b 0x16fa4e4c1990a1d 0x22d430049cb92d2 0x273e3b585be939b) (w 0x10a437989d18c62 0x274e47485be8853 0x23324eac36f0a0d 0x123408648cd891a)))) (q (q (q (w 0x120c23d845b0152 0x27661e7836093af 0x142a4edc8ed0759 0x2ac06b49dd836a) (w 0x27861e1836093bf 0x22fa301c3170c05 0x3cc07b839d0732 0x78c0f3846f08da)) (q (w 0x27964e8877c93c7 0x1cb24f3c5470bbe 0x27ae27389e99142 0x1e144f6c6f9084d) (w 0x27b64f6877293df 0x1df44f8c54d0bbd 0x187c46149f38c62 0x27d623d88169187))) (q (q (w 0x201a4fbc8a10ed9 0x128c4fa49f983ae 0x191c02449f5893a 0x27ee28a85068c8f) (w 0x13a24fec16501c1 0xb0c0ee49ff8a8a 0x31406388a69403 0x280e3e7879d00fe)) (q (w 0x116a502c16501c9 0x10c41494a078186 0x282e0b284d89413 0xd0a506c9f1104d) (w 0x270a507c15d0636 0xdd41c74a118b02 0x1bc3e984610a2e 0xd4c278808f0112))))) (q (q (q (q (w 0xd7405980e29427 0x18fc36880030072 0x188c3158a030c3a 0x1a2c34788030c3e) (w 0x74c156818d0d12 0xd1c1dc83db041a 0x16ac2d6819902da 0x1d4433984f709ea)) (q (w 0x18ec31986370e6a 0x16fc3b4876d0ee6 0x1fc2738a131046 0x1f3c3ce808d0112) (w 0x18760de872b030a 0x187230fc4870995 0x187640f85450ade 0x188e109820d0689))) (q (q (w 0x1122315c0c90891 0xe3c2da8a1586c6 0x22415c82a70a2a 0x285e4018813011e) (w 0x2866109820d0679 0x200a32ac65500d1 0x1a9437e8a170192 0xd4c2df87690c76)) (q (w 0x14540eb4a179026 0x22450b81991437 0x285e40d8185011a 0x22428a8371071d) (w 0x1de43104a1d811e 0x206c50e8a168c43 0x139a50bc61d06a6 0x207c3958a1d8a8a)))) (q (q (q (w 0x245c3544a17942e 0x144c5004a1f8546 0x187440d8a171046 0x18760c2808d0112) (w 0xa32500c6150be5 0x9a42db4a1785da 0x2cc05b88be9443 0x288e3e7879d00fe)) (q (w 0x2242e88a15071d 0x118c407840d011e 0x10345118426944b 0x203c401835b06b2) (w 0x1bcc230881308c6 0x187440381870316 0x289e2a685e09447 0x19b2514ca1d103d))) (q (q (w 0x394515c6a50f16 0x288c5144a2d854a 0x9dc0604a238e56 0x12c3d0828d052a) (w 0xd140e180e69453 0x18cc31b86c10ce6 0x5942e4876d0ee6 0xd6c27341c38582)) (q (w 0x9dc007454f8a9e 0x2c414882750c6f 0xbb40e187d30f42 0x17e20e1c1851452) (w 0x13414a84310ad2 0x1b0419f4673809e 0x17243b686330622 0xc0c4058a2f82ca))))))) (q (q (q (q (q (q (w 0xb040e1867305da 0x201c5118823030a 0x104c45f41c38c3a 0x70c40146738822) (w 0x70e3be881f141a 0x70a506c1a309f1 0x70e511861d058a 0x187606483110549)) (q (w 0xd12511c4171185 0x160427b4a3184ba 0x27464e881c29467 0x206a44fc89f0e59) (w 0x7740cc8513118a 0x28d6046808903a6 0x208a51bc2690549 0x289a51cc9d108c2))) (q (q (w 0x209c2738a3b913e 0x207c2a282ed0606 0x28f41a98a24947b 0x3244fe80b10526) (w 0x6141398a391026 0x200c15686ff0cde 0x274441181c30c62 0x28e62308812944b)) (q (w 0xc4413482a50192 0xab44018a251016 0x208c0e186310d4e 0x5944014a2593a2) (w 0xa8c0df833b147b 0x99c17682af0622 0xcee0c28291052a 0x27f251fc2bb01cd)))) (q (q (q (w 0x290e15d8a418192 0xcec05884611026 0x28d440188071016 0x26542f3433b830a) (w 0x204c52188028bcf 0x9cc14880b108c2 0x289451a88070676 0x1afc39b89d11046)) (q (w 0x70c318866f0d4e 0x109a0e1c81f030a 0x17f219dc40d0bce 0x1cb427445e78952) (w 0x289c4cac7810c66 0x70c40f88270a9a 0x28d62b885e6944b 0x13d2521c6151056))) (q (q (w 0xa1c2ea4a458b02 0x29260d184f6948f 0x201c40d8a4b8ade 0x18ec39a85170a22) (w 0x207c52384e90e52 0x1ca42744a478386 0x290c526c7890c76 0x28940e1881f148e)) (q (w 0x18e43634a2585da 0x290e27185ba8c73 0x15145124a47801a 0x1712512ca39103e) (w 0x18c43b58a39857e 0x70c527c4e90e56 0xcfa512ca251046 0x294e18b8a5182ca))))) (q (q (q (q (w 0x289640f85451449 0x120a52ac3171281 0x151440f4a57875e 0x29640e184e894b3) (w 0x13544c3860294b7 0xba4241880b093a 0x9dc0528203075e 0x59421880c1001a)) (q (w 0x1e842b485710bf2 0x1b4027804d0096 0x207c4158a2500de 0x18c439584e894bb) (w 0x208a52fc5c30ed6 0x10c424a4a4f949e 0x12c52e85690bf2 0x2976512804f009a))) (q (q (w 0x29862b88a4d0bf9 0x1854531c5690be9 0x2272532c04f009a 0x2994527489d881a) (w 0x296451281c314ba 0x293e4e984e8944b 0x209c4f4c9e909d1 0x10342134a5d8386)) (q (w 0x299e16185d494cb 0x200c52c8a2514b9 0x29662b6860c944b 0x11ea52ec54514c1) (w 0xd8c1c74a61890e 0x29ae2b885fc94d3 0x1cbc31a86f714c9 0x70c40f854509d2)))) (q (q (q (w 0x16ea31ac463101e 0xa440cb8a6d82f2 0x1e8420685171246 0x1d6c2e88a25009a) (w 0x134a491c7290c76 0x118c4074a6f893e 0x103421249239246 0x207c49189fe94e3)) (q (w 0x12a452e49238386 0x2976415881f0386 0x201c539c25d0b59 0xc0c1964a758586) (w 0x29e6036806b14ef 0x111a53dc1810b75 0x2c41474a7d8192 0x2a064d8876894ff))) (q (q (w 0x1c74541c16509a9 0x2a1e3798631150b 0x1bf431d871b09a9 0x2a260648165088e) (w 0x204c206849d1006 0x9740e34a8b901e 0x233e4678a64951b 0x1db2547c2ed0bc5)) (q (w 0x170c26a89839306 0x200c548c2bf02ca 0x1f4c3d088f29527 0x207c4e889fe91e7) (w 0xdd41b0838e93a3 0x1bc3e9804f0f42 0x1d724ffc08f0112 0x138a54ac6ff0efe)))))) (q (q (q (q (q (w 0x1d6c2db4a97801a 0x1c943564a998c76 0x1e8431b4a9b8e0a 0x13da31bc2750fa6) (w 0x12c24d4a9d8352 0x1e244db4a9f809e 0x27b42e24aa18c76 0x2a963b787389547)) (q (w 0x1dbc3544aa78f1e 0x1d72554c78f0d53 0x68c2db84f71286 0x145c52488069287) (w 0x2ab654188029557 0x17f43c4863b0e36 0x11842ec4aaf8aee 0x144423083929563))) (q (q (w 0x2ace047808906e2 0x2abe5578ab59036 0x1da24c1c9830b7d 0x208c2df8ab79542) (w 0x244c0344aaf955e 0x150c273491386d2 0x1e841b0838c9573 0x2aee0478089009e)) (q (w 0x2abe415849d155d 0x1ce4319878f0bf9 0x2abe5578a8a957b 0xbaa55fc8b50bf9) (w 0xc743024ac18a66 0x2abc25f84949587 0x2a2e027804b1516 0xa4a557c3530719)))) (q (q (q (w 0x1cac45c8ac5817a 0x15a42dd86311182 0xd0c2fa82730d7e 0x1e841878a79065a) (w 0x1ac3e9804f009a 0x18542eb82ad00da 0xbb42a185f4958f 0x1af43a6834514ea)) (q (w 0x15b427b87350c76 0x68c12e8ac70c1e 0x175c156880302ca 0x117c559881b0c2a) (w 0x2b1c1618806958f 0x2b1e30a845f0bae 0x202a47ec4e111f9 0x2a4c4114ac98622))) (q (q (w 0x13c25f8499158e 0x2b1e24e8a8b0096 0x13d2565c5a309a5 0x121c2664acd8ade) (w 0x2b3e545806f00d6 0x2b46318877d1341 0x175a569c9490e39 0x15dc55f4ad58c2e)) (q (w 0x25744054ad79036 0x1dec2f182ed05e6 0xcd44db87890c76 0x2b66415806d00d6) (w 0x1e2431d877b1341 0x2b6656c882695b7 0x1e2456ec78b0e99 0x2b62570c5ab15bf))))) (q (q (q (q (w 0x1bc03584cd08ea 0x2b1e5638acf093a 0x27da567c9070ef5 0x2b662e089f78aa6) (w 0x2a2c037806b0c3d 0x1df42ef461f958e 0x26c438d4a8b8c62 0x2b8e23185d2958f)) (q (w 0x1262572c9a1104d 0x2b62573c04f0096 0x1c745564ae98572 0x268424e877d0c62) (w 0x80a30fc61f104e 0xacc4a545338a66 0x23cc460859c9297 0x1bc03687d30f42))) (q (q (w 0xbac29a83ae955b 0x16ec556810b0906 0x13c02584990c26 0x14d62f7861f00de) (w 0x14d2575c55309cd 0x2ab42dd453584e6 0x14cc2dd4aad8216 0xb94556810f001a)) (q (w 0x12c309827305c6 0x187c036806b009a 0x23dc28f45338a6a 0x2bb613982e28a6b) (w 0x2aba577c2730b75 0x13d423184e706c6 0x18ec31987350e5a 0x2242ef877b0f02)))) (q (q (q (w 0x207c2b78547011e 0x295a319c8f31036 0x13c3198aaf8216 0x2602319c61f00de) (w 0x200c31882b102ca 0xba417685e90efa 0x42c24185530a6e 0x1e8430d86331182)) (q (w 0x126c413861f0fa6 0xc3c2dc804b009e 0x12c24c8aef0a66 0x127c5484633809e) (w 0x2a4e24f8a929303 0x1ac3e980bd01ad 0xd4c0c284ea95e3 0x99c57884390526))) (q (q (w 0x204c22a80c3054a 0x18c4352872b1526 0x17043b4876b0c76 0x18c6159830f0c3e) (w 0x184231dc7250e45 0x261c26a45338a66 0x1c8e24f8a828d4b 0x200c22e89811025)) (q (w 0x1d5439d84f49303 0x2bc62228703130f 0x12544c084631045 0x260640b804b009e) (w 0x16fa496c92d0b7d 0x195c03449f793ee 0xa9447382a295e7 0xc7454d82a495eb)))))))) (q (q (q (q (q (q (q (w 0x2a6e06482b114fa 0x16ea57bc58b14b5 0x27142124af984ee 0x29e430849c58b7e) (w 0x1d4a57dc6150bea 0xd8c2224afd8eaa 0x2c064fb882695ff 0x1dbc39c89931569)) (q (w 0x205c25186010f1e 0x2ad618e845306c6 0xab4581c5110bb1 0x15dc55e8992960b) (w 0x2c161b18b051036 0x145c40382bb1005 0x2c1404780890726 0x185441584a31302))) (q (q (w 0xd0a582cae7102e 0x145c403825d147a 0x2bfc04780890726 0x1e2c38086bd063a) (w 0x26e43c787890ede 0x20ac2518981082a 0x2c1457388170c2a 0x264c553860095ff)) (q (w 0x2bfc55a8812960b 0x260430f86151056 0x14442e94ab595ce 0x201c28b839295ff) (w 0x1d4c2d6825d160f 0x18041b187910eaa 0x2bfc40d8577160a 0x150c18e808f0112)))) (q (q (q (w 0x2c2640b84a30bea 0x1b1c364872709a9 0xab451e833e8d8f 0x1e2c35e85d7147b) (w 0xbb418e89b70f12 0x260440b84a31612 0x1b0a584cae7156a 0x1ce45554b0b95fa)) (q (w 0x1dbc3a88a72961b 0x145c586c807161a 0x2bea587c81b0ba6 0x14442b68b0f0a86) (w 0x2c24415860d0ba6 0x2b9c4c0861f156a 0x24864908734956b 0xdaa381c8e10e05))) (q (q (w 0x1b64222846d069a 0x4dc03486570ece 0x1e3c37e84d50c02 0x1dbc3c5870b0e3e) (w 0x1dac3b687690efe 0x2afc2df857f0afa 0x105425187cf00fe 0x2b5c27888a91026)) (q (w 0x17bc31846578946 0x13d42b686130c1a 0x17043b887550e76 0x20ac22983630566) (w 0x2b9c55a88230cae 0x18c630f8981102e 0x206a32bc2750b75 0x187c4c086311152))))) (q (q (q (q (w 0x18c454988128c63 0x125440b8ab51046 0xd0a318c04b009e 0x13d430985a7061e) (w 0xdc440d85bb0a62 0xebc1b1816509b6 0x277c15c80a90906 0x1bc027880301ae)) (q (w 0x114c22a806b0fa6 0x1b043b887550e76 0x16fc3b6876f0e3e 0xb9236cc61f0c62) (w 0x1f4c06b89df0152 0x264c40d498180d6 0x206a55ac8f31527 0x114c1b1899306e2))) (q (q (w 0x16fc3b887550e76 0x1b6636c882b0c3e 0xd0a56bc58b0c19 0x75a573c4db0b4e) (w 0x68c40381db04fe 0x23404484f90332 0x16ec40d836306fe 0x16fc3b887550e76)) (q (w 0x2b4086427f8db2 0x9fe1b8827e95f7 0x1f4c584c275001d 0x2c4622d80ab0f42) (w 0x20aa299c61f0a65 0x187c5884b13863a 0x2b2213fc27f0b76 0x2b26589830f0a66)))) (q (q (q (w 0x15c440d84dd103d 0x14dc1754b118aee 0x2c5658885fe9627 0x14c440d897f13ad) (w 0x14cc2b689d109ba 0x1ac58a882b0c26 0x1dfc3958ac90c3e 0x1dc43aa873b0ed6)) (q (w 0x16fc3b6876f0f1e 0x1b643188b0104fe 0x18342f782e88a67 0x120c19685310a6e) (w 0x187c036806b0152 0x1f4c46085b90c62 0x25dc196497f8f42 0x201c0ed81d70512))) (q (q (w 0xd8c27c837f0346 0x224035897f08b6 0x16e4318861f011a 0x6ec40d87a11182) (w 0x13843e9806d09ba 0x1cec036806b066a 0x9fc2df87710eaa 0x274429986d91602)) (q (w 0x16fc3b5877f0e56 0x2a452b427f8db2 0x1b661b18a068a67 0x204a460c6c90d5d) (w 0x1174454427f84fe 0x25fe12e834292ef 0x16ec4e8c5370905 0xa92503caaf05d6)))))) (q (q (q (q (q (w 0x9a4564c33f12da 0xac4503880b05e6 0x1bc027833502ca 0x209c2fd806d00d6) (w 0x2c0622a80a90186 0xc3c1908a071015 0x2a4037804f1602 0x18cc1964b0188aa)) (q (w 0x14c4309860d162f 0x20ac2dd85330906 0x35c4ef80a91602 0x1f4c037804f1006) (w 0x204c22a806d00d6 0x126a580c6310c3e 0x204c025804f08be 0x12e580827f1046))) (q (q (w 0x9a415288e31325 0x2ac0548a071016 0xd8c061806f009e 0x1ac3e980d71036) (w 0xc742eb8ab3055a 0x9fc411845508a6 0x281e30f86311026 0x260613489811015)) (q (w 0x1e54559896f1035 0x260415286af0d92 0x1abe41580c3055a 0x1e42055c0ab1611) (w 0x2c54588881b130e 0x176405585bb09fe 0xc7450385ef0d5e 0x1ac3d087d3066a)))) (q (q (q (w 0x114c1b1845500da 0x204c13f88230096 0x19c2055c82b0c3e 0x14c424146718ede) (w 0x140c2dc8aad0b3a 0x183419684530ba6 0x187c308806b00de 0x2ac30a86311026)) (q (w 0x1b4025827f1046 0x1abc46485ba8d5f 0x2ac30a8611065a 0x1b403587a10fa6) (w 0x9fc411804b0c3e 0x204c13f882308c2 0xcb43088a5c8097 0x17d4036806b0606))) (q (q (w 0x2ae026804f0ad2 0x26d213fc04b0c3e 0x15c428385fd06c6 0x1854415859f0952) (w 0x207c036806f04fe 0x121c4078923081a 0x17f213fc04b0c62 0x1abe38287250f26)) (q (w 0x1cb2464ca5d0095 0x227c57b472d8ede 0x2324306882713e2 0x227e13f881f0c3e) (w 0x202c0e18995129d 0x207c46485470c66 0x9fe13f889f104e 0x207c2a281c313d1))))) (q (q (q (q (w 0x173c53f489f904e 0x227c31a80ab0bde 0x12c30f827f0b72 0x9fe1b183928157) (w 0x1e3c3b78701088a 0x20ac2b884a90bfa 0x203c2e9840d0c2a 0x18c40478089090e)) (q (w 0x26f453546358096 0x209c2a3882b0952 0x1afc1888a3c913f 0xbcc2f2877d0efe) (w 0x176444f86331016 0x18d441385470096 0x2ac2e9881f0156 0x18ce49c84e68157))) (q (q (w 0x1d3a055c5110155 0x227e2d586359516 0x228621288a10de9 0x184a464c76f0de9) (w 0x18dc2dd4923962e 0x2ae05584dd0c6f 0x15b42bb860d1055 0x26062318a9e92df)) (q (w 0x23c04483630719 0x1dfc3be8ae4930f 0x2ac40d84f50e6e 0x261c1a989ea8efb) (w 0x209c4c085530efa 0x260612e85b28efb 0x248c41549958a86 0x1df42b6857712de)))) (q (q (q (w 0x206c30f806d00d6 0x1854306477d8156 0x135406d88029247 0x1c0438d8427088e) (w 0x1e243b7878b0dea 0x15dc2fe840d0f1e 0x121c407882b0952 0x2ac40d877d0c62)) (q (w 0x145c40346f58096 0x28f419f85d50576 0x2aac1c7470182ca 0x13d4212836306a6) (w 0x203c206808f0112 0x206c4b7804b090e 0x1bd430a861f0156 0x201a3c4c6310efa))) (q (q (w 0x139c2d6825d1426 0x1c0417685f50a86 0x1afc3a7872f1006 0x1bcc37b877f0eaa) (w 0x2ac40d896f0f12 0x185430f8611061e 0x28a2397c77d0dea 0x150c53a84e9030a)) (q (w 0x200c38082ed0bea 0x1e2c395874d0d7a 0x1cbc39b87350efe 0x2ac40d896f090e) (w 0x18c430f8611061e 0x1bd63be86f50c2a 0x29e42fa8543161d 0x206c30a861112de))))))) (q (q (q (q (q (q (w 0x2bc41b18aba8e03 0x1c0441584a90aee 0x121c407840d0c3e 0x1bd402586310efa) (w 0x1122055c0ab1036 0x1bf448d84f911ce 0x1d543c589870e76 0x1dc43b4835306b2)) (q (w 0x1fc3ce85bf138a 0x1bd6407840d0f9e 0x184a380c9c10849 0x119437a472b861e) (w 0x18c4243843d1046 0x25fa37ac04b0156 0x12a44158613061e 0x111440380db01ba))) (q (q (w 0x140c28a84270892 0x1bcc36086fd06c6 0x1dbc3c5838d072a 0xd4c40184650efe) (w 0x27143b5876d0ed2 0x10f404780890b7e 0x12c243880f081a 0x2ac41186311036)) (q (w 0x1832025c6f50c3e 0x8421d40dd8c36 0x2a542224503803a 0x1ddc32946318b6e) (w 0x288454a8a7c8ca7 0x1bd63fb807c8de7 0x10da397c3cb0be5 0x8421c473b88be)))) (q (q (q (w 0xc44c2476d803a 0x1e2c3ad8a208efb 0x1d763ae85b68eb7 0x9a43c4c3110545) (w 0x216a4bfc2af12df 0x123c02e498585e6 0x245c39c49c18922 0x1bf64b586fc8e73)) (q (w 0xac40b28a7d067e 0xcc403b832e922f 0x53c0a98902865f 0x494476805c8663) (w 0x25ae23e847b0452 0x15a24f4c4870bee 0xb32503c05900ae 0x1b52509c2690642))) (q (q (w 0x16c2b346d58eee 0x194c31e45658aca 0x494463456780d2 0x1d3a510c2eb05c6) (w 0x16b42f08a299292 0x29d620a8864947b 0x28f239acadd0e69 0x100c1c64a798aa6)) (q (w 0x29fa54ac35314ff 0x12fc3094a7f86c6 0x2aae0ff82e2953f 0x17f2556c4a3157d) (w 0x11842ed4ab38b02 0x162c30945db8a2e 0x2afe10d82e29577 0x20c256ec91914f9))))) (q (q (q (q (w 0x80c1714ae58192 0x9fe201827e95ef 0x1b3a580c54510d1 0x16d453e46cf8ef2) (w 0x2c3e0fe82e29613 0x2c5611982310545 0xa368c7170da1 0x26ec4f846218c42)) (q (w 0x252437f4b1794d6 0x1d4c3aa87209633 0x12cc20a84448ea7 0x12438b864e9637) (w 0x2c7626e850e8c9f 0xc9c58fc4af0c01 0x8f411d82a29643 0x2c9624e86109647))) (q (q (w 0x1a2593c21f0405 0x7dc17146538ca6 0x2cae0a682e49653 0x12023a0c77f0e81) (w 0x1d543a24b2d8a5e 0x2cbe1d584008e8b 0xeac26e858d0a71 0x2cce56f85fe9663)) (q (w 0x13a259ac3ab08f5 0x80a59bc26b031a 0x143259cc191032a 0xa940cc85b5142a) (w 0x844f04a158552 0x2cee1e183ae93c3 0xd820cbc01f032d 0xc40dd43618042)))) (q (q (q (w 0x6e601881b88377 0x6da130c08d04c1 0xbc06c41b78062 0x35e01780d681b3) (w 0x240247ac03311e9 0x22c0b449018412 0xee016803a82d3 0x992045c08b02cd)) (q (w 0x2341314167811a 0x30600e80c084c7 0xdd2132c08f0815 0xbc4ef43758066) (w 0x276601089d88817 0xe205cc0150171 0x4c01b40398026 0xd7600c835c806f))) (q (q (w 0xda21b5c02b06d5 0xa40d643698056 0x63600b818c835b 0x23fa069c02701a5) (w 0x137c4ee48ff8066 0x2556139895493bb 0x229a056c0ad148d 0x9c47348a78052)) (q (w 0x1896312800291cf 0xa313c6270005 0x18b400146298c52 0x18b632680488007) (w 0x122325c64b0091 0x196403440498ca2 0x1a632d80688c9b 0x282328c6610141)))))) (q (q (q (q (q (w 0x1a0409040a18cbe 0x48633f81208cb3 0x51a32dc683028d 0x1a1c0ba41478d0a) (w 0x866351821882eb 0xefa1a8c6cb06a1 0x1bbc20f43bf8dd6 0x107e376841e8cbf)) (q (w 0x16da330c7610b6d 0x1d8c2db467f8ebe 0x16de3b285b68d03 0x8620bac75502e9) (w 0x1c9438242198eaa 0x1a1639287108d07 0x51a32cc7250cb1 0x1c941a841478e4a))) (q (q (w 0x19d6364867486a3 0x1942343c6c90d6d 0x1e2c38446518d92 0x196e3c5865a8d47) (w 0x1c2a359c77f0d65 0x1dfc09046b78efe 0xefe3bf83be8243 0x282364c77f0eb9)) (q (w 0x1dbc33f40a18ede 0x1a6e3bb869a8cff 0x1a2a332c7790cc9 0x1de434e468b8ef2) (w 0x1b2e3bc86e08d3b 0x190220fc779083d 0x1d9c33546418ece 0x1a363b3868c8cd7)))) (q (q (q (w 0x1b92312c7670c49 0x1d2c31346e18e96 0x18b63a5862c8c4f 0x190a326c74b0c99) (w 0x1c5c36d46438e2e 0x1b9638b86e68db7 0x1a2314c7170c51 0x1aec32240698e2e)) (q (w 0x1a4635d86908c8b 0x122001c6bb0005 0xbc00740498d76 0x1d603a800e805f) (w 0x3a35dc797001d 0xb400740238046 0xc6018800e805b 0x3a019c033001d))) (q (q (w 0x1cc007407180e2 0x1b9e3e8800e80e7 0x3a375c7d3001d 0x1f7c00746ed8fd6) (w 0x1c163ed800e8ddf 0x3a384c7ef001d 0x1fcc007470b8fae 0x1c5e3ff800e8e23)) (q (w 0x3a392c7f7001d 0x1f8c007474b8ff6 0x3e3f3800e8eab 0x1f2004c00900f9) (w 0x1e6c03e400b8016 0xe6012803880fb 0xe201bc025006d 0x20401b40398102))))) (q (q (q (q (w 0xee00d803a806f 0x8a35dc0110d75 0x6c01640238f32 0x1b9e3cf86e6805b) (w 0x1f2375c7a10dd5 0x1ee4376407d8f42 0x1bbe3d686ee8ddb 0x1c22382c7a90e09)) (q (w 0x1e9438547098f7a 0x1c463e087108e17 0x1c9238bc7cd0e2d 0x1f243a547258f8a) (w 0x1d563d887548e97 0x16ca007c7b5001d 0x13a23a9c4d70ea6 0x29f401b475d8316))) (q (q (w 0xde15781a3038e 0x68c151896d0679 0x1d7e1348311055e 0x1d860b282bb0689) (w 0x1d8e29c821f0a81 0x1d9618882af0679 0x65a3b3c4631605 0x1dbe148828f044a)) (q (w 0x1d8c02e4777817a 0xa9a3bcc4730912 0xc4287477f8882 0x7414a478b8066) (w 0x1640864797803e 0x14241bf850e8f37 0x3413b87768f3f 0x187c24287788eef)))) (q (q (q (w 0x1de606488348c3f 0x20b23dcc10d0901 0x1aaa3e0c2af0562 0x61c0f382a702ea) (w 0x65a0bac2690336 0x1f26147829504ea 0x9d42dd81790519 0x1f4e1af838c8fa3)) (q (w 0x1f5e03a8071099d 0xa423edc4e10cad 0x133a3efc01f003a 0xffc2d087e380ee) (w 0x2144506888c8fcf 0x1fbe19086008fd7 0x4323f9c54d09cd 0x15bc28e47f7829a))) (q (q (w 0x1ffe449888d0ff7 0x139c4efc54d1125 0x291e1fd8374941b 0x115a581c15101b1) (w 0x132a59ec033005e 0x80259fc07100ea 0x143a5a0c5410ec6 0x3242254b43836a)) (q (w 0x21cc2b7851e968b 0x101432a4b4790ea 0x7fc5104b49880e 0xc44179833c9443) (w 0xfc41fd83929697 0x2d3e0f8853c969b 0x22125a8c2690545 0x21c25a9c87b093e))))))))) (q (q (q (q (q (q (q (q (w 0x2d4c5aac4a30952 0x219424f886296a7 0x2d6631286e296af 0x1b725adc35b0849) (w 0xac1f0836b0006 0x2d7e364878c96bb 0x8625b0c66b15e5 0x278c28f42198aa2)) (q (w 0x1d7a5b1c6a30e7e 0x2c3764b6584ba 0x136240bc8170012 0x2bfa5b3c0870106) (w 0x78c10c4b6988c6 0x8660c582ef04b2 0x199a5b5c26916bd 0x36c26a4b6d8c4e))) (q (q (w 0x2dbe19082a481b7 0x2dc613482af0545 0x12525b9c6390f29 0x278c1654b75825e) (w 0x22925bbc6b50e1a 0x2de620e841b01ea 0x1b325bdc25d0ec1 0x97419e4b7d8daa)) (q (w 0x56c32986cc96ff 0x2e0e20d86c89703 0x19525c2c56f14e5 0x174a5c3c8190fda) (w 0x30c4814b8988be 0x104c4614b8b893a 0x118c21b4b8d8822 0x1fda5c8c487171f)))) (q (q (q (w 0x1744768481014a 0x140c4f48b910256 0x121c2fb85f30452 0x2e4e1fb8b3a93d3) (w 0x17ca5cac8b10be9 0x16aa4b5c5f712d6 0xc25cbc555080e 0x58c26a4b998012)) (q (w 0x2e76206867e9737 0x111a5cfc0c91059 0x7d429d4ba1881a 0x104433f4ba389c2) (w 0x2e9e2308394974b 0x14ea5d4c46115fd 0x25f42694bab89ba 0x2c8c5b080d292fb))) (q (q (w 0xd542124b61854a 0xd6c21643558822 0xb325d6c6530c8e 0x7225d7c2ed01d2) (w 0x223a0e4c081010a 0x103443d4bb18ae2 0x1804061893e9767 0x24fe353878d054a)) (q (w 0x191a5dac17b0401 0x194c579862506aa 0x10442098620976f 0x2eee2548ba09773) (w 0x18825dec6cb1145 0x2dc059864706aa 0x2efc5dc8aa2977f 0x62c5dfc6531146))))) (q (q (q (q (w 0x191c05a86209783 0x2a8c212835b06b2 0x2f0e32988a31772 0x26724bec4ad12f9) (w 0x198225cc4b9136a 0x256c07149b591c2 0x111a009c0150026 0x1352071c0930832)) (q (w 0x2f163c2895b8c76 0x1c925e3c6b30599 0x2c3824bc98016 0x4ec04c80fa9797) (w 0x2f362bb88668133 0x253a5e7c2f314a1 0x68c45e4bd19292 0x2f4e18b8bce917b))) (q (q (w 0x1d725b7c26916dd 0x1acc35f4bd58abe 0x2f660a6848097af 0x16ea5edc0f308dd) (w 0xc8446b4bdd89c2 0x2f8620384d297bf 0x12025eccbd908f5 0xfbc1324be38fee)) (q (w 0x2f9e351871a97cb 0x11ea454c4611151 0x1b5c1b44be98bd6 0x2fb6206844497d7) (w 0x21c5a44bef86c6 0x2fc620b84449693 0x1745f9c3c30901 0x2fde243843697eb)))) (q (q (q (w 0x136a5fcc45d0869 0x1c9a5fdc4d30272 0x19043254bfd8c72 0x30060d18b5097ff) (w 0xaec601c1650685 0x301e13882cc980b 0x2e82604caa51325 0x26cc31d8a6501b6)) (q (w 0x156c2f04c0b9192 0x178a17ac2f5181b 0x15642ef4c0f85ee 0xbd617a8c0f0c8e) (w 0x17fa2acc5430bf1 0x9c2244c0f8ae2 0x2142d84c118056 0x2bf42d54c13810e))) (q (q (w 0x305e46c8660982b 0x306650e899b14d5 0x17f45358577110d 0x307620688429837) (w 0x1e1a60fc6f90d01 0x1a8c2364c218d0e 0x82c0f54c238ef6 0x103c23741eb82de)) (q (w 0x309e1a98434984b 0x2fe2614c00b005d 0x16e45a04c2b86be 0xa9411c82a69683) (w 0x30be0a288a2985b 0x35a618c4df0e21 0x1cd42d64c338292 0x154c11c82331322)))))) (q (q (q (q (q (w 0x154c31a42338aee 0x30d622f84528473 0x30de327868f0319 0xf9c1a384a906d1) (w 0x304c31786dd13d6 0x17fc11981450aa6 0x2b6c2fe83e70056 0x8ce2a986350aee)) (q (w 0x1d442f083370b59 0x13d439b8aa51292 0x15dc56d85ff0466 0x305c27342338aa6) (w 0x18d61da835c866f 0x180c56dcadf14e5 0x30b418d86528c07 0x57c1a24c17854a))) (q (q (w 0x25e43a74c2d85f6 0x30e62b884e714e6 0x16ec05382790065 0x309e61384e69877) (w 0x25741748247164d 0x16ac49485c0987b 0x31061798b64987f 0x310e172821d05d5)) (q (w 0x17ca622c6c90d4d 0xc2c02e4c4787a2 0xd9c4524c498612 0x1c0c27c4c4b86ca) (w 0xbb414947038892 0x157c17c85e8989b 0x17dc05588cc8abf 0x3245644c4f8f2e)))) (q (q (q (w 0x3a564c1650562 0x1c0028ac908c2 0xbb430a85d704ce 0x2b263cb87ad0622) (w 0x10543aa89e90dd9 0x1ab43418a7d1742 0x1c00280c9054a 0x117c3b647a18f42)) (q (w 0x183c2c9856898a3 0x1c9c31c833f061e 0x154158816509aa 0x17dc2f982ed00a6) (w 0x131c03e8c51092a 0x14402a84bf0992 0x1bba628c49d0c2a 0xa941888c5384e6))) (q (q (w 0x99c00380051182 0x52c1964c558562 0x9f4564870a98af 0x9cc13ec007000a) (w 0x1202564c6150bee 0x2a6c3d24c5987ee 0x10342548c5b84ce 0x1f343da85030f62)) (q (w 0x2a643bd45039592 0x1e1c4a78c529593 0x1c00280c918aa 0xd6c1ac88be98ab) (w 0x1ed462a87a498bb 0x1400385030e96 0x315628b85d88a07 0xebc03e814b0905))))) (q (q (q (q (w 0x18442c585950b2e 0x127425487cd0c1a 0x18ec5414c5f80aa 0x1db6231876c98c3) (w 0x14402a85dd0936 0x14a42414c638a06 0x1e40a585f50b3a 0x248c127832d04fa)) (q (w 0x120a632c6150c22 0xcac16f807d07f2 0x184462f824f18ca 0x1f3437686151246) (w 0x1424e84a9093e 0x16442b44c5f800e 0xcac168807d0bea 0x248c127805300aa))) (q (q (w 0x125203ec6150c22 0x15463282d18eda 0x298a3b6c07d00a2 0x1f43b6858b04fa) (w 0x185402980551246 0x1db603d832c80fb 0xab43d04a6382a6 0x132c13e8c4f0e16)) (q (w 0x14c187815314c6 0x1f430a8c5f04ce 0x140038c630e96 0x1e82531c7b50a06) (w 0x313c38582ad0622 0x14c003800504fa 0x132c3d6861504ce 0x298c30783ff18be)))) (q (q (q (w 0x318c3a5807d0c2a 0x1ed400280070a06 0x1e860d1870484fb 0x15413e84c505a1) (w 0x1d2c281807d00a2 0x146002800718c6 0x14203ec58b0c1d 0x99c54d405184e6)) (q (w 0x103462f8c5a84fb 0x257c26a42d18f62 0xe445f283948f63 0x86010801b00aa) (w 0x1bb4385841504f9 0x317c28182d1090e 0x140038c630e96 0x1463da80510f9a))) (q (q (w 0x1d9202ac4b3136d 0x9740e2427d84ba 0x774120826085a3 0x14c00d801f03b2) (w 0x9064a386be83bb 0x140e179825d1696 0x1d2c2b68c510c19 0x264428184f70f9a)) (q (w 0x68c15186ab11c2 0x1c2c156805104ce 0x173413987ad0622 0x1416187050042) (w 0x14443de4503800e 0x14423080210a06 0xa9406189088043 0x1d7c36087bd0d52))))))) (q (q (q (q (q (q (w 0x99c157825d067a 0x1eb418882ed00a2 0x146010879704e6 0x2e34281c6890319) (w 0x1ea428b81dc8ebf 0x28e2010c02100a2 0x59419f86c112d2 0x7762e1872480a3)) (q (w 0x1e5e00380050042 0x270a3dac16109b5 0xc7415147cd925e 0x257e0b2870a928f) (w 0x1c92531c4870875 0x1c00280210566 0x9cc18887ac8043 0x2d2e17985e08f5b))) (q (q (w 0x2f9612b8b230b59 0x314a627c15d09a9 0x3146003800505de 0x17f262dc2d70401) (w 0xcf262fc57d095a 0x1dd431c825b18a2 0x31463d680210f2e 0x18ec26d81650f49)) (q (w 0x318e01087970ee6 0x9843d48a1b0f79 0x7c116819f0356 0x6e0cc80530036) (w 0x58c19f82f118a5 0x843cb87750c72 0x14e3d68007000a 0x14c5a480c70f49)))) (q (q (q (w 0x1e640088c630036 0x22ec3d682a50546 0x99c01087970ed2 0x47c532401198a2) (w 0xcfc08d8a648037 0xee453840218036 0xd0c08e833c80a7 0xc8e1918b1e823b)) (q (w 0x1da23cbc49d0c25 0x22ec15347999532 0x1ea606884468f4b 0x1ae23d6c349073d) (w 0x2a0422446b98c5a 0xc9c06382a49437 0x2c7e04a80f89503 0xc9c15281430c01))) (q (q (w 0x31462b888fa864f 0x1892631c49f14f9 0xca41754c6586b2 0x93c19a4c6783fa) (w 0x31ae0d9850c98d3 0x26e2636c32905c5 0x103c2134c6f8f1e 0xbb44af833e98e3)) (q (w 0x1400f8c738526 0x31d6008801d000e 0x3243de8909001d 0xb0c382870b0346) (w 0x1c002801f0522 0xa940618011003a 0x1b044b481dd0546 0x776003800518ea))))) (q (q (q (q (w 0x77435486c118e5 0x740038005003e 0xab43ef41dd8022 0x7760ee87bd8022) (w 0x1f7e3828b7b0e15 0x18e42e087c50586 0x1ef43c0878712d2 0x7c14982ed0522)) (q (w 0x140038011003a 0xa4c181874b151e 0x7c0ee83110dde 0x4400e8007000a) (w 0x24261ac842483bb 0x7400f8c4d0bc5 0xbb43ef4c4d8022 0x1f1414882930586))) (q (q (w 0x1e1c4b486390b82 0x7400f8c4d0f02 0x1400387bd0022 0x1f1618182928f7b) (w 0x46008801d003e 0x1bbc00887bd0e95 0x1400381dd04d2 0x1e187833e800b)) (q (w 0x4635489b31429 0x2e8200ec241067d 0x104c364401f8192 0x252435f41dd84da) (w 0x164426186128f7b 0x285620684488fbf 0x313620a849f088d 0xe3a639c4b30c01)))) (q (q (q (w 0x12cc2234c758a22 0x31e62c085fe98ef 0x2eea63bc41518ed 0xbec2f14c7b9366) (w 0x31fe187861098fb 0x96612c818b0389 0x320620a849f0889 0x22fa641c0c901c1)) (q (w 0x321e0c58c85830e 0x1d76274875d1909 0x321622483e7088d 0x76a644c4a909a5) (w 0xb43e48c8b8a2e 0x13a23e4c0050062 0x1aa407382a30382 0x3014360872d0ce2))) (q (q (w 0x594158870504ba 0x2c4142870b03a6 0xc2c2a1802d0f92 0x1cc13086eb1162) (w 0x99c018831d0ac6 0x2a6a0e0c0050e2e 0x3c3aa84a9081a 0x17ac2e78b3d086e)) (q (w 0x15b43014285800a 0x1bb44ed84a31682 0x1c1414285f7119a 0x1bbc14082c30e16) (w 0x1d413382730382 0x22c438b830b00e6 0x142a185630dd6 0xa06132838c8383)))))) (q (q (q (q (q (w 0x4b41b085f70b9e 0xb0c0cb8293017e 0xc2c019802d00ea 0x322c0cb4285800a) (w 0x9840e08285051a 0x15842b18073005a 0xc437588b10616 0xb0c0cb41c1800a)) (q (w 0x1e82142c28f0526 0x1cdc1c784f70a2e 0x15b42c587090d92 0xa1413382731682) (w 0x99437689db081e 0x2334096875506c2 0x70430a85f70922 0xcc039802d00ea))) (q (q (w 0x22c418585610ac6 0x1c2a0e0c0050dd6 0x16b412d8b49018e 0x45401186bb187e) (w 0xacc2e0877115fa 0x11141a58af48f43 0x15e4279800f09ce 0xeb4384849d097e)) (q (w 0x15b45a0878b0c26 0x2f9415182a50f42 0x25e457e88bb1362 0x17043b587710ed2) (w 0x1aec19683110566 0x1cc03a80230dce 0x1bbc13385b900e2 0x1c223e4c00504e6)))) (q (q (q (w 0x276e2b685770f16 0x17043b4892f0bfe 0x1f2438b83210566 0x150c2dc82730dde) (w 0x1c9437588b10ac2 0x2eb23e4c0050382 0x188c2bd80e1018e 0x2fc385875502ca)) (q (w 0x15e40c282930162 0x1aec58e870909d2 0xc401980230dce 0x25e42b6830b022a) (w 0x1dcc4b9876b126e 0xacc2e087750c72 0x1bac4588543000a 0x143e481c10e4a))) (q (q (w 0x2a6e15f870a8f93 0x2eb612e8c050e15 0x1e843478b37182d 0x95c12d86470c9e) (w 0x16b45398b97080a 0x1b9c35d87c9187e 0x22c408a85430046 0x25e40e087250dd6)) (q (w 0x22ec3b88afd0ed6 0x1e862e480050ed2 0x1f2626e858b0a1d 0x7043928a9b0f41) (w 0x1e861ee8c2e8383 0x2bca54dc127021d 0x144ed4c178ae6 0x30be10d820093b7))))) (q (q (q (q (w 0x23ac645c1250219 0xafc0284c8d88fa 0x323e22f8b3c80a3 0xc1416c830717e9) (w 0xf0c5f14bf5800a 0x10ec5fa8c490616 0x17e464686eb0506 0x9825f1c00500e2)) (q (w 0x87462d4bf58446 0x32361e183ac98b7 0x323429f8a1d0e21 0xd4c2df876b12f2) (w 0x1d439282830876 0x17e462d8be30b72 0x10da5f1c00500e6 0x17e45f184630506))) (q (q (w 0x17d430a871697c7 0xd1460282ed063a 0xaec26a87270c72 0x1c1412e870b02ca) (w 0x127c23183930a2e 0x121c3768033005a 0x2f8c247807504ca 0x146474c5b800a)) (q (w 0x323c62d800e991f 0x127c4af84d498b7 0x1dcc31d84870dda 0x316c3928be30b7e) (w 0x2f8e485800e92bf 0x14017803312be 0x1c5c56d8c1a92bf 0x1674382856f1246)))) (q (q (q (w 0x174c57f85170e12 0x150c039807508c6 0x127c2488b950e22 0x242c59f86ed001e) (w 0x17c4243802f0066 0x144af85eb0dd6 0x2b6e3cc85be8be3 0x3c20a85f10e4a)) (q (w 0xcc24386ed1216 0x17c60028267005e 0x15a41af82830875 0xd4c2734b3f8452) (w 0x323e25985fc98b7 0x3246002807504c9 0x17c4649c0bf086d 0x12a43018c52992b))) (q (q (w 0x145c38b870513b6 0x2cf400785b90c2a 0x274c50e4603800a 0xe4c301872513b7) (w 0x2cfc38885f71922 0xd4c1e88c951162 0xcc01686eb086a 0x142f8895f0a86)) (q (w 0xafc0588c828c07 0x1c2c21d8b3f82ca 0x1dcc4b985f1070a 0x2f8c30187250b7e) (w 0x17c6002802f0066 0x17c25f1cc150ee1 0x32422f8c60308c6 0x25e462d838f079a)))))))) (q (q (q (q (q (q (q (w 0x150c01685bf0ed6 0x180c231872512be 0x17c600280330be2 0x180e097812705cd) (w 0x22c2465c0051195 0x1446348b1800a 0x176002805c918f 0x2332478c00511e1)) (q (w 0x144e048cd800a 0x1e2e002878a92bf 0x2cf2019c0050065 0x1401849c1800a) (w 0x1d600280748063 0x1c2017c005005d 0x1430f4071800a 0x1f5e00287d68c3f))) (q (q (w 0x2882039c00500e5 0x145cc4a21800a 0x25ae002896a967b 0x2e525ccc0051875) (w 0x146144b95800a 0x160028c48982b 0x16942fc82ed0689 0xd1c5f84c298a86)) (q (w 0x30ee12d865497e3 0x30064398c0110a9 0xa940d180c9106d 0x1c2a624cc010546) (w 0x314e401800b0012 0x1b861d086e10cf9 0x43a62ccc5908f9 0x272262dc0bd017e)))) (q (q (q (w 0xc8445582a30ada 0x17044748a1c9393 0x77413586249923 0x6400b84ee992b) (w 0x32663c4885e992f 0x17da64dc1b30a11 0x1b2264ec8b10616 0x19f431280f904de)) (q (w 0x45c11e864d15e6 0x18041f2813d012a 0x4f635b846d184a 0x9be1e9812f00b9) (w 0x9742e089290b59 0x24a6161803a87cb 0x184a64fc90709e9 0xc0402e4ca18b26))) (q (q (w 0x9cc1468ca385fe 0x329e0ff853e994b 0x9a43b28bd70595 0x16d43bf47658622) (w 0x2f5e2a2851c8eff 0x200a654c30315d9 0x2d7c6394cab8572 0x1a9c46b4cad882a)) (q (w 0x29dc3074caf8d92 0x17dc2f985690a4e 0x1b4035804d009e 0x9046024a778156) (w 0xb0c403880304ba 0xbb441385d7061e 0x206c1618b0c9963 0x15b427e8553161b))))) (q (q (q (q (w 0x175c2e98cb10c1e 0x109a27eca77104e 0xa8c4078cb18b6a 0x22ec05880bd1192) (w 0x1bac14286c10d7a 0x207c18784e1180a 0x68c2b6856f0c1e 0x974288881b161a)) (q (w 0x154c16188071006 0xab42e985b9009a 0x13f453b88270bae 0x8cc57f881a89fb) (w 0x2c3253bc4fd1056 0x17cc2a1856909ba 0x13c5888a77104e 0x175c2e980ab009a))) (q (q (w 0x120227ec4fd1056 0x236c40b4a778216 0x202c2fe849d0946 0x264c47087911156) (w 0x1bac1b08b11130e 0x1374270882b1036 0x1514413881f0c2a 0x1ac037804f0aa6)) (q (w 0x108427e80ab00da 0x138405486ea930f 0x27d440b83af08fa 0x12a440984550946) (w 0x1ac037804f093a 0x2c442fe49f580da 0x13fc1b18a9295ff 0x23c0448395071a)))) (q (q (q (w 0x23843c88afe9527 0x285a549c9f51526 0x13a42f48b0d830a 0x32ce2dc89791292) (w 0x1d7417d8b7b1005 0x1fc3ce84e706b2 0x32d604888070f9e 0x23643c18a170bd1)) (q (w 0x13843758197196a 0x26042b78407103e 0x1afc39b874f09ea 0x20ac30a88271966) (w 0xd8c403881b1526 0xe342e6851709fe 0x23c044804d072a 0xd8427e80ab0b72))) (q (q (w 0x261e4c3804f0842 0x2a4e4db81650d49 0x23ca266c4cd08a9 0xd8c58348f3817a) (w 0x2a9457e8ab514e6 0x27d4535878f0f22 0x1514055808f0112 0x258c4034ab58ade)) (q (w 0x1fcc4bc874f14e6 0x2ad44158615104e 0x207c54b85450ade 0x203c21a835309fa) (w 0x13f640d80ab130e 0x2ad627080bd0dd5 0x261c407843709fa 0x203c21b88f30156)))))) (q (q (q (q (q (w 0x209a27ec0ab130e 0x118427e48f39402 0x1e0c51388f2930f 0xbb452e8a5b11b2) (w 0x207c2b48a25050a 0x13402784dd09be 0x204c27e80ab0b72 0xd841c748f3930e)) (q (w 0x2a944c9836308c6 0x20ac2548aff0f1e 0x22402785cb0c2a 0x23cc40d84fd011e) (w 0x76a4c9c9871026 0x66440385170586 0x2a9457e899114e6 0x2c44455878f0f22))) (q (q (w 0x23cc40d808d0112 0xc0c40585f30a86 0x202e05589930bee 0x202c415832d0c1d) (w 0x17dc2b485270606 0x13402789930be6 0x136055806d00d6 0x205c2ce853108f5)) (q (w 0x2a1424e849f0c1a 0x1bc2e885cb1966 0x200c055806d00d6 0x13f423189ff09fa) (w 0x2ad451240ab9026 0x2ac41544fd8876 0x13441385530466 0x1364c388f31036)))) (q (q (q (w 0x2dea055c5471141 0x154c4f545278c72 0x204e05e843a9017 0x228602689f71045) (w 0x13a227ec4fd0869 0x42c17448f38a9a 0x209c02584fc930f 0x6644fc44fd9142)) (q (w 0x30a41a284f704ba 0x23404482bf02ca 0x1dc44708803070a 0x13ac0c287750c72) (w 0x139c2a185f905da 0xd4c2df876b12f2 0x208c26e881b09fa 0x2284413804b009a))) (q (q (w 0x16fc47484ea9327 0x208c4c981c313f3 0x264e27e8353009a 0x13f41a98cab1921) (w 0x2ad440f804d1046 0x209c0258993086e 0xbb419e44fd9142 0x264e2a185a50bf2)) (q (w 0x11924ffc0b114c9 0xcf2500c4fd009a 0x5fc0dd4a258422 0xe320bfc4f100da) (w 0xd8404780891402 0x13c41ba84fd009e 0xb045e04a0180de 0x6140b681d7100e))))) (q (q (q (q (w 0x234044807f0f3a 0x203c02688230f9e 0x280a160c19909fa 0x200c16089f906b2) (w 0x13d427c83eb0476 0x115422d836306fe 0x127450080c30286 0x1dc4470876b126e)) (q (w 0x208c27e880f0b7e 0x1ed432442c1809a 0x1fc3ce85a30aae 0x280e15f8a508f6b) (w 0x228c3dac7b51005 0x296e1f587cf00fe 0x17e417685a50681 0x2284413804b0a86))) (q (q (w 0x8ec52d81450272 0x4e415f833e8b4b 0xbb40268823028a 0x2284413804b0bf2) (w 0x2cc0b280de8273 0x69c0d080030072 0x1914401813915e6 0xf9c1b486dd1222)) (q (w 0x1fc3ce85a509ea 0x2384500843d0f9e 0x1dcc31d89730ee2 0xb042df87750c72) (w 0x203c4fc835906b6 0x208c527854309fa 0x1ed436b40df809a 0x13e427b83e706d2)))) (q (q (q (w 0x293c1ad835901be 0x2384500843d13f2 0x16fc3b9863b0ee2 0x13441184fd101e) (w 0xda41a7842481bf 0x169427c87b50dae 0x1dac49b8a01087a 0x1dcc31d877111c2)) (q (w 0x203c2df87750c72 0x1394026882309fa 0x6862aa83eb01be 0x4e415c81ab177d) (w 0x13dc1f3816d1006 0x150c10a81a109ea 0x24dc3e7807f0f3a 0x18e43b888e10ed6))) (q (q (w 0x13f440785bf0eea 0x68606f804d1046 0x188427080910dd5 0x5b422986d70386) (w 0x13dc1b183e706d2 0x10f43e7879d09ea 0x11ea1a7c49d1402 0x129409c88170a56)) (q (w 0xda427c823b15e6 0x24431086250dae 0x70c40184e10dd6 0x1b4035879d00de) (w 0x209c02587cf00fe 0x1274500843d1142 0xd3c1f587750c72 0x229a09cc77111c2))))))) (q (q (q (q (q (q (w 0x236c0488817094a 0x207c270832d0dd6 0x20ac27c86130ade 0x1bc1c689f506c6) (w 0x1fc036806b0f3a 0x209c025808f0112 0x127402783611142 0x15b427e880f06b2)) (q (w 0xab4153404b87d6 0x5c4403817f03a6 0x12c09c818702da 0x6842738359069e) (w 0x23404480df030a 0x1dc4470876b12f2 0x203c2df87691176 0xb04026882309fa))) (q (q (w 0x13454888228097 0x293a025c8030096 0x134411806b8a8a 0x206c26e81c3103e) (w 0x13fc1c6404d8096 0xd840478089072a 0x12c40d804f09fa 0xc0c2ac404b809a)) (q (w 0x13e18e88d6809b 0x1b61ee83eb0b55 0x2712037c3250bfd 0x96c2d6407f881a) (w 0x95c61d40898ab6 0x23e15982a8811b 0x111a06fc0b11545 0x118c4b141398282)))) (q (q (q (w 0x5fe4d98c6e8283 0x68628b84611269 0x26da0e1c5151311 0x954329423b8946) (w 0x15c45998a7284ab 0xd3e39c84f68583 0x191a272c31d0346 0xaf42e044fd8aae)) (q (w 0x289c58684e88ab3 0xc7c300455b8a9a 0x191617c86488b4b 0xd12375c3bb09b5) (w 0x1812108c211042e 0x25e42734739954e 0x1ed60c28a4e8f3b 0x6323e7c16d09d1))) (q (q (w 0x9cc468468b8d16 0x1ccc34c82d09007 0x12e025863685a3 0x176a31bc5a909b5) (w 0xb0c4cb45db8586 0x1e5e3cb84d4900f 0x249a407c311146d 0x1ae417e481b8186)) (q (w 0x1ae618185f885fb 0x9f240fc177032d 0xbcc5a588238f7a 0x20ae0cc893c904f) (w 0x6da3bfc77f14f9 0xbcc13e48a182fa 0x1e046058784927b 0x27d61908b50932f))))) (q (q (q (q (w 0x1bea500c4a70889 0x2cf237dc0e10cea 0x12c3be4a378016 0x24005878a8efb) (w 0x27564ea8a5b8096 0x12c00580090e11 0xe441f7839494bb 0x2a1626e8c3087df)) (q (w 0x30ba553c0a91865 0x9145da4ab582ee 0x18d61a4863495ff 0x2d0a583c4e1194d) (w 0x21c3d04b0d89be 0x2c461a68b5c8f43 0x312a599c7bb170d 0x5c6434b3d8056))) (q (q (w 0x124c02c84969687 0x166403d859a8927 0x12c091805c892f 0x13e158804e8b33) (w 0x27222cdc5451871 0x12c51b49c984d2 0x23d2126c24d146f 0xf241b04b5d829e)) (q (w 0x1d2a5c3c3910726 0x2ed6025800b0012 0x16725dfc8e7088d 0x16443064bc1849e) (w 0x26d45664c0b898e 0x49c1e7849a936b 0x30a64f0848308f6 0xf061f683c104c9)))) (q (q (q (w 0x11ec09383cb0935 0x7521f6c3c10906 0x7560c2819904a6 0x305602580091829) (w 0x30be1588311179d 0x12c3088b5d0c19 0x30c6054810c96bb 0x30ce0b282b101c9)) (q (w 0x43261cc0570935 0x30ee241847b024e 0x177a625c14f0659 0x31be2068ac99592) (w 0x1422643c3c5075d 0x16042724ca78a22 0x32ce4a48b4a9957 0x2f6c17b84d10cb1))) (q (q (w 0x24041cf80f7016a 0x1a743658bb90c42 0x10141178b491146 0x16b41ac816f0416) (w 0x202c2a784e90b56 0x1e0439687850a9a 0x23e43bd86a315fa 0x27c43c1874511f6)) (q (w 0x191632288a285ef 0x2d2232cc9bb1695 0x2a843bd469d82ba 0xc8413482aa9377) (w 0x12c0e6803a9543 0x32d60a780ae839b 0x1e6265bc0d500e1 0x32e6206879984d2)))))) (q (q (q (q (q (w 0x4fc58f4cbb8b8a 0x1daa58fc47108da 0x2cdc5f24cbd97a2 0x191c32586530d1a) (w 0xbe412d833c997f 0x68c0d4818c9983 0x2db65b680b89987 0x114a662c14b08f9)) (q (w 0x94c6014cc786da 0x332e08182e89993 0x30c2666c1531989 0x165c30941498292) (w 0x245628a89149863 0x188405a80f10ca1 0xfd41d640f18c92 0x12c64e85f28ca3))) (q (q (w 0x12340028b94993b 0x802667c04b0916 0x334e2708cd1848e 0xc4466ac2b315e9) (w 0x14e4669853c99af 0x2c00486ee99a7 0x9241004cd98096 0x70266dc53f0a72)) (q (w 0x264266ec04b0012 0x20f239cc5770e72 0x2caa66fc25d180a 0x9243094b2b82a6) (w 0x35a670c32905c6 0x339622a8ce38146 0x11ec673c1270291 0xfe4674c483124e)))) (q (q (q (w 0x2f2e0258bca99d7 0x17446683a908fd 0x12c183830505aa 0x33be06b845a99db) (w 0x33c602588b10a75 0x12c288803b071d 0x2f4c3de8b4a99e7 0x33de097830c99eb)) (q (w 0xa92651c04b1945 0x170267ccacd11c6 0x33ee1598cbd997a 0x10ea67ec4511605) (w 0x1bd267fc3d107a6 0x1bd602584c3098a 0xa4a5e4c04b1791 0x142fa8d01844e))) (q (q (w 0x137c3924d038096 0x192c0768af29a0b 0x1224242805c81db 0xcc2864d078096) (w 0x12c51b80090016 0x342e1b7850c9a13 0x34362088413114d 0xba4171814b1535)) (q (w 0x232e02588ca9537 0x231a458c04b1161 0x12c02e48c78096 0x23d602588f480bb) (w 0x23c201dc04b0075 0x12c47f48f18096 0x233602588cc91ff 0x224afc04b12bd))))) (q (q (q (q (w 0x12c00540098096 0x28860258a208017 0x25aa4f4c04b13d1 0x12c5ca496b8096) (w 0x160258004972b 0x24a2652c04b1949 0x12c13749298096 0x9be1708cd08097)) (q (w 0x52c18281f305c5 0x284a668c10f00ba 0x251a687c78d0d66 0x66e157826b0336) (w 0x14d2512c2171449 0xa3229aca270a9a 0xe6432a4d11858a 0xc1c182805c9a27))) (q (q (w 0xba4195810e9a2b 0x52c0874d1785c6 0x165c3074d1985d2 0x21145bd88329a37) (w 0x7ee0fd800a9a3b 0x301268fc1910519 0x2af45194d2184ba 0x283c5a44a338b02)) (q (w 0x17cc2478004957b 0xc145944d238bea 0x40c1d4805c9653 0x2a8a692c47d08f6) (w 0x15941154d27881e 0x17408783ab04c6 0x16fa694c07b00f2 0x305250dc40d1436)))) (q (q (q (w 0x982695c5950b2e 0x34b60ed81d90442 0x2f3a697c12d0181 0x3482120c2f30482) (w 0x186c308496592ca 0x34ce1788b489a63 0x34d6004800b001d 0x34de1b980090065)) (q (w 0x305269cc0b71691 0x1c5a69dc58f0b1a 0x2a4441f4d3d8012 0x1ec42134d3f893a) (w 0x3506488864a8f63 0x2c9a685c5951a15 0x11746634d438302 0x308661082cc998f))) (q (q (w 0x247426484c71829 0x27841c74d4592ee 0x352612581b69a8f 0xd0a5bfc2bd16fd) (w 0x16e4148469d8d3a 0x9c61388a989a97 0x353662c8b3b0901 0x1dfe37f86a70efd)) (q (w 0x293a3e2c2730f89 0x2c69e4d4f8aa6 0x13540a180e49a7b 0x248427b4d5182b6) (w 0x332e6518cca9243 0x1726a9c8a70545 0x73c1154d55860e 0xb840818ca500ba)))))))))) (q (w 0x6446148c5906be 0x11ec1fc860c9aaf 0x16ea6acc61b0986 0xb542fc4d5b89be) (w 0x34542fc4d5d88fe 0x6aecd5d074a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725355524),(2,16980213949),(3,1441256888146001952),(4,113261375897747),(5,113261375938718),(7,117658617004118),(8,1042417452724886891449029165078),(9,153935386189829),(13,1531271707766530077),(14,562984042308763680),(15,1540282755446382617),(16,102770500975310554949681181),(17,10872832007),(22,10872832137),(23,10872873106),(24,11208507538),(25,13355991186),(27,6937317024745032777343609151553577),(28,17717067785),(29,1376393),(36,15089778950057228369924),(37,130306960498860),(38,139102986395757),(39,1396185709312098329),(40,66524614721561),(41,1531271707766693965),(42,210015244476503),(46,13691617436),(52,14942214005766452543494),(53,8121049124),(54,202317388046415),(55,210015244632111),(56,10872938642),(57,11745378450),(58,13892862098),(62,1153061708111863998),(63,66526292648004),(68,202318529019949),(69,1319070),(70,193141617527008043445176549380),(71,1396182409099395094),(76,1270064574820999191),(80,127242468005662085500534803),(85,563008782998323268),(86,128658296758419),(92,1243008891927830546),(96,116558702747794),(105,10256777031044749778962),(107,10604437650),(108,14362591383),(109,1585318747558830101),(110,1148556460089524446),(111,671102870636609592),(113,1540282755445858323),(118,65798368007487139863547262943834980356),(120,324044966071572089839918787096436322206920767369691140),(142,1441185969377509405),(144,15384854791045540691988),(156,12617996332616565383199),(158,38094646038151463995753657945095232084282968162308),(160,16711852201),(163,129660762420795607546544150),(164,102265051635863),(179,11879678120),(180,1319068),(186,3947868974940936232982),(191,23019380823),(198,1315075283132653602),(203,94569275629730),(205,170432825466915),(208,16711868585),(214,10847144907794660253730),(219,95668787273890),(220,126455112851618),(221,126455515504802),(224,1139541013624537234),(225,1071983720075550889),(228,1333096278779002897),(230,12416589961),(234,8560118005444689322021),(238,27985092627),(245,1342130966160039973),(253,1058459173606678686),(264,1441211807900737568),(268,1914088669464338473),(281,8523849831),(284,3022973),(285,25636626523),(288,562984042241654809),(294,131405465313438),(298,117570913870297109673148422),(300,1333096279047479334),(304,11879694508),(305,11879694504),(306,14027440332),(311,860282098304696475),(312,227054654545939),(318,175925887459369),(319,1044953869933224007),(320,7969921293529239814280),(322,9187325323305381281940),(352,572016533485109289),(360,1607815856048619556),(378,14316384837780449132548),(379,309518259229370525263004221444),(382,307032101584110996091390001156),(401,210015244214303),(403,14094708658021329158175),(407,17047216314),(408,1121514519010992287),(411,59379131383858),(413,4612172455021604470804),(423,572017632728301606),(424,15827675751098868072515),(426,186922681606211),(430,1459212463857246274),(432,14228750533),(436,1468220762757849154),(437,1468229558850871362),(442,126458200178887),(479,15385070990219155161156),(480,1712331),(498,544996035299573801),(502,1135029166586626257),(503,1044953874698895496),(517,12013781143),(527,118780282578426337146978322),(532,544982289659494420),(585,138553297944788),(587,139654017663206),(604,4685936913318104653894),(614,76774833298840820796080278),(626,69826371182633),(638,14315164335341316472836),(641,1747420847360221218),(659,238048294281241),(665,70730351788226115544473747),(666,563010433741979690),(679,195720251088973),(684,25233924137),(685,14021128878653619282027),(687,25502392365),(690,16913375466),(691,9777125665127778091014),(716,112161730027669),(717,69826169569321),(722,210015244501023),(731,28991701042),(739,3080313),(749,140754200223913),(755,210015244632151),(760,1139527815726907538),(769,995399983804268701),(782,11437373171306854760473),(783,71939757254721205549359317),(784,14499438098204019703812),(785,1441182670104338464),(786,14647012050793696116740),(787,14794586003383372529668),(788,14942159955973048942596),(789,1540278906820018201),(790,14794631044877875544068),(791,15089787958356128956422),(792,423386199232135218),(793,22885007428),(794,178126521458757),(795,193521361756192),(796,3547457),(797,3514721),(800,3252489),(801,3318025),(802,20770769650273719131777556246398287876),(803,14315015698961427202052),(804,14499483139698522718212),(805,14610163604140780027908),(806,14794640053176776130566),(807,14942204997467551956996),(808,119860459299015),(809,14351918195407746891782),(810,1582216129875072045039775274549252),(811,1851555),(812,210564866211899),(813,124825059142337090847719446),(814,22817710085),(815,123313754401981196552126482),(816,28454830130),(818,3219733),(821,3252503),(824,3449113),(825,1724210337328127398455371941068804),(826,3547417),(827,3186971),(828,3219739),(831,28253503538),(832,28723265586),(833,3514711),(834,3514715),(835,3547451),(837,1769938845497073698),(838,3252517),(840,3350821),(842,3449129),(843,3481897),(844,3547433),(845,3186987),(846,53170762860096022305413001884616146948),(849,3383643),(850,25703464992),(852,3449143),(855,188574767890526),(856,3383611),(857,3416379),(859,3416411),(860,139104060407995),(861,10872832005),(867,21542715424),(868,27985068082),(869,3219787),(871,3219781),(872,3318085),(874,3187015),(876,122060219670551),(877,3318087),(879,2711877),(880,10441334570166161858626),(882,3318091),(883,10872832017),(885,193521361985568),(886,119857640259674),(887,102265454215226),(889,423386199232045081),(890,9408956492909703970936),(892,3514709),(893,12580931677442910896148),(894,2810177),(896,46734747664420),(897,3800421137436423536662),(898,92369849565224),(900,126454710026342),(901,10872832024),(904,128653733281898),(907,139648849559678),(913,193520154107929),(914,136350314676344),(917,140203706269759),(918,3449189),(919,1153060608667164877),(922,3023207),(924,572013783833624614),(925,1121517267924459668),(927,3383659),(928,3416427),(930,3481963),(933,138549337931900),(937,486440442171621408),(938,116559105376340),(941,27716632635),(942,59152836500852785484785768382091804676),(943,210474893512765293103008497668),(944,1441184869328953369),(945,1071985919098699949),(946,270248416456818729),(947,136904701550776),(950,113812272791710),(951,828760199246659732),(955,117110337765523),(956,119852807938071),(958,113262516822174),(959,125731753619659495567573017),(964,1396148323836379174),(965,1071983720075116690),(971,1585407272540422176),(972,25300713531),(973,923340188796805266),(974,27985281092),(975,1071983720075567270),(976,14462675240287337824262),(978,1860017435785347094),(980,1540282755446358047),(982,12175256455500821782597),(984,423385099720196116),(986,11073953900),(988,66499000662538279307149458),(990,3121473),(992,1376313),(994,139100771614868),(996,1148547113099509926),(998,27717001326),(999,195720317820963),(1000,12617973923),(1001,7969952820926124441736),(1003,1144036915261227154),(1005,1925283),(1007,1148547112294277310),(1009,1144036915261587631),(1011,1144045712428490966),(1013,13209012797536503578694),(1015,210015244501051),(1017,195721459228740),(1019,1004404981955256466),(1021,1630362445917511754),(1023,109417158675082149861621834),(1025,15772475579),(1027,17181909161),(1029,1024068),(1031,170428262187030),(1033,120960574849171),(1035,981897980142665818),(1037,1148538315932745751),(1039,94569476980901),(1041,209460992106537),(1043,68726724976681),(1045,1044962122310475815),(1101,103366039732281),(1102,544983389372350514),(1103,68726859595856),(1104,98417969004711),(1105,14462598659850004201478),(1106,1582191371073917402547305542893572),(1107,255039224581416696507137130500),(1108,136904701624535),(1109,210015244632123),(1110,1148538865957069002),(1111,1148547112361484495),(1112,139104127639708),(1113,3375225),(1114,3137657),(1115,23892107372),(1116,23892697253),(1117,3383607),(1118,4464575970687949619241),(1119,1541626551262151142884897198227460),(1120,3547447),(1121,14351864145614343290884),(1122,196819762864166),(1123,8781708649255677542556),(1124,3449173),(1125,1139541013624758459),(1126,139103053766828),(1127,3468379745759724617748),(1128,15772475570),(1129,130307899932843),(1130,11437445230550160130089),(1131,11437373172956122202137),(1132,3481957),(1133,999920078253678739),(1134,1148548761293119647),(1135,186926976639058),(1136,3481959),(1137,2941239),(1138,4058747601066339483686),(1139,255041945107354289329886330884),(1140,3088741),(1141,8191345281054270775475),(1142,140754468577483),(1143,1067474072664383642),(1144,130305752391836),(1145,195721459228708),(1146,131404995747998),(1147,3121515),(1148,1630371791967707210),(1149,199018987479082),(1150,1071985917487964323),(1151,1148549312122773662),(1152,1342104578082299938),(1153,1121518367436087446),(1154,120960776315027),(1155,3383655),(1156,186922681647171),(1157,118211795796118),(1158,186923084324869),(1159,1540287703517159503),(1160,3252551),(1161,212949263430302813884499755014),(1162,1040455773166313638),(1163,3468379744109114916889),(1164,3137879),(1165,13209409044479287640143),(1166,127008023158934),(1167,27649843256),(1168,544996034964029478),(1169,1148557009912447198),(1170,3088681),(1171,1148538315932745878),(1172,16711622793),(1173,3088743),(1174,66527836299334),(1175,3383679),(1176,572023680512278584),(1177,572023680042254392),(1178,136904768684201),(1179,3416405),(1180,2924885),(1181,118761685434439),(1182,175930249535529),(1183,125736255201705019729969202),(1184,210015244476478),(1185,495452589362921513),(1186,1121523864994226360),(1187,1396185707231723558),(1188,3416445),(1189,8389599292),(1190,1058466323385409690),(1191,25502392379),(1192,186922815889413),(1193,210563859578928),(1194,139100973129882),(1195,227057674731582),(1196,23891779620),(1197,28790472736),(1198,104466222637210),(1199,139103053717676),(1200,210015244378174),(1201,16711876777),(1202,544969643530723353),(1203,3088705),(1204,3449209),(1205,1153060607727730907),(1206,2629943),(1207,170428262187046),(1208,136903627808937),(1209,3514649),(1210,3088665),(1211,127008492937429),(1212,3416421),(1213,18858582072),(1214,210030344265807),(1215,170428262064166),(1216,202317387923497),(1217,2891897),(1218,1053944575775555645),(1219,8080520683831013228691),(1220,1071984270166999255),(1221,1153061707843354831),(1222,1153061707843297487),(1223,210015244443710),(1224,196821105041446),(1225,96723400612524579241836600),(1226,202326044966953),(1227,1715923140913831961),(1228,2916357),(1229,3137893),(1230,1720444883556876367),(1231,8080529691030267969683),(1232,3113085),(1233,999919527357014163),(1234,5839167493),(1235,190221619224602),(1236,106397278542245781333016608),(1237,8154420255614764990628),(1238,25502392380),(1239,188421),(1240,3383639),(1241,3449175),(1242,481941790480973874),(1243,25636626526),(1244,25636626519),(1245,25569517662),(1246,25703719020),(1247,1071985919501590726),(1248,118761685532818),(1249,25636626542),(1250,66526158405700),(1251,210015244443707),(1252,945879890288464348213743673400),(1253,3448953),(1254,69827109306430),(1255,3407993),(1256,8670992153819391287450),(1257,2924665),(1258,8781695141208057561246),(1259,626464763342033320286784798878),(1260,14832795845),(1261,8121049156),(1262,1044962120431952035),(1263,1144042956669296749),(1264,14228742341),(1265,57491281268285435705404506314727538692),(1266,3121273),(1267,8389599339),(1268,9445872513348911407290),(1269,8389492804),(1270,207263646760980),(1271,209462670016532),(1272,25502392427),(1273,27985420395),(1274,1396185707433099302),(1275,1024121),(1276,8120729636),(1277,1071983720075411625),(1278,1261038683667218452),(1279,186926976655445),(1280,1540278906820091974),(1281,1441218405373280281),(1282,1261038683667218440),(1283,15906717853),(1284,8154438278809367494820),(1285,193520355377177),(1286,13135225823437870047300),(1287,175925618933791),(1288,210015244607591),(1289,1414200106009714714),(1290,1540278907021344790),(1291,101167016476733),(1292,1441185969377484837),(1293,544983389372465174),(1294,23891632196),(1295,4685968424769855832102),(1296,71939757254703061325463715),(1297,117571246064808974679588868),(1298,1441211808303480877),(1299,208915598762044),(1300,3121521),(1301,2547993),(1302,18740416464560582910197768),(1303,544968544220545049),(1304,1441184869865824288),(1305,572015983461122086),(1306,210015244607575),(1307,113261375971486),(1308,25233924121),(1309,196271215042620),(1310,563010433809088560),(1311,10330361346455935025160),(1312,1261055728177848340),(1313,128658296946850),(1314,1612358492768493638),(1315,126458804224199),(1316,196819964190761),(1317,196819762864169),(1318,25703579684),(1319,8121057316),(1320,1441185969646010393),(1321,11806488197316097802265),(1322,210015244476475),(1323,8634076146023695745178),(1324,140754602934383),(1325,8781690634858308944030),(1326,1035941175671111782),(1327,66527701696548),(1328,1139532766214004938),(1329,1139531116543770772),(1330,186922815889428),(1331,140754200363177),(1332,1044949475913695303),(1333,210015244607582),(1334,11946729635),(1335,193520154107984),(1336,186922815889476),(1337,202317522370601),(1338,981901272838471763),(1339,990912328102273171),(1340,68726859202608),(1341,11946778787),(1342,1540282755446358041),(1343,972885280779018311),(1344,11437553313642279329817),(1345,23623090201),(1346,127008827916394),(1347,22884892697),(1348,51682885648409),(1349,27985420396),(1350,1333096278779019272),(1351,25502916733),(1352,8120942617),(1353,8523595801),(1354,972886380290646085),(1355,128658297348243),(1356,27716632626),(1357,66801195160903945496641682),(1358,196819964190755),(1359,1148548761561784510),(1360,1396185707432951830),(1361,544982289659396116),(1362,3449191),(1363,1269911),(1364,3137847),(1365,8670825501939333480611),(1366,69827109437531),(1367,70730351788226115544768659),(1368,136904768676024),(1369,1720444883825385566),(1370,102266259726501),(1371,25301082206),(1372,23892697156),(1373,1148547113099706558),(1374,6490571636381631336493312626442244),(1375,7010609527555859259557),(1376,72241988714110318246510746),(1377,210015244632158),(1378,959370086669648019),(1379,2892119),(1380,68726725165106),(1381,193521496465502),(1382,196819762864198),(1383,3121511),(1384,3416189),(1385,3121505),(1386,1144052860529082552),(1387,1153061708111864030),(1388,8389599288),(1389,8120844338),(1390,1724930340168548377),(1391,3137905),(1392,210563859578960),(1393,140754200363221),(1394,116554071703575),(1395,12987949040799339446304),(1396,8389599257),(1397,23891779652),(1398,104466222637226),(1399,1851579),(1400,4058747618660606165062),(1401,14610172612439680614406),(1402,421967250557172199599835668073178181189636),(1403,579413369298807706251911594146),(1404,1851539),(1405,837767947586076827),(1406,3481969),(1407,102266125508775),(1408,128657088421972),(1409,14967029911),(1410,572013783833690174),(1411,1062978718233223331),(1412,1540282755446104089),(1413,3023169),(1414,1071983718196175011),(1415,8670825501939333480623),(1416,3763473600043745951748),(1417,71032767638504118662086810),(1418,1396146674166276143),(1419,69827377848414),(1420,3121495),(1421,1540300897656692806),(1422,1071985919434211494),(1423,856739739813442738857416294421),(1424,25636626463),(1425,1396176911138701359),(1426,140754602672223),(1427,1067481766225600674),(1428,9335110951675620638893),(1429,1004406083547447455),(1430,8744815157811736830106),(1431,71939757236704607144108230),(1432,1062978720179642575),(1433,569483248557709473859642834972),(1434,1058467972988494031),(1435,107605171330657843182632964),(1436,1053937981793312933),(1437,128656686538949),(1438,2089303612203088261587729672962052),(1439,1261089817400893465),(1440,71939757146614470708412578),(1441,188186834760201105790816354310),(1442,1540282755446259737),(1443,109416420787296005668913194),(1444,24482445145825900224364548),(1445,208915598770235),(1446,1044957723593662600),(1447,8781713157803979694253),(1448,1396149973305196582),(1449,139652608213087),(1450,119861129764959),(1451,981902380738797652),(1452,12212041833064035303428),(1453,186922681647181),(1454,1153061707239186583),(1455,25703366706),(1456,3456766605433942619774236212266476973188055046),(1457,562164749229097569010649193682298346717188),(1458,56628875845673),(1459,23623090193),(1460,140754200355029),(1461,25703366715),(1462,163418362088262686699541282820),(1463,1396185707433099286),(1464,1396149973305073702),(1465,3137857),(1466,995415378645057725),(1467,4683302148164747874172463977097869418901323780),(1468,15121652085187000624538223610226065412),(1469,175925887311897),(1470,2679109),(1471,1441218405373280297),(1472,98228100742947845613682694),(1473,229254281846834),(1474,1657384043681734697),(1475,1044953875034456200),(1476,1153058409375523029),(1477,1121514519010205719),(1478,14351949740946371952644),(1479,136903963353236),(1480,1139547609620979860),(1481,128657827389637),(1482,1153060608599883932),(1483,24696963149),(1484,124258170134677),(1485,23623090205),(1486,231453036814386),(1487,92364815532055),(1488,1540282755446382614),(1489,1071986469458256035),(1490,231452902449202),(1491,9187523502032366895240),(1492,140754200355031),(1493,1071986469458731178),(1494,1441240950998810665),(1495,11585406543835483824178),(1496,1117021358972141679),(1497,1144031961552691283),(1498,1135020367473262716),(1499,3791242392715865111832347824879312316426928132),(1500,14499523693536048365572),(1501,1540300897388240918),(1502,12212095882857438904326),(1503,56826586140753354236536873405254860804),(1504,1076488969238724799),(1505,3791291394540425290104393029911012724640366596),(1506,25569247264),(1507,15384863813639971684378),(1508,9150512897751291936888),(1509,7600842277073078861864),(1510,1035944471051493460),(1511,11806479191216354689049),(1512,27985420347),(1513,11806488233050225704985),(1514,195721458720809),(1515,199018987479114),(1516,120960977551519),(1517,12765570287405265018909),(1518,15772041379),(1519,93696436884974090198597657),(1520,23623090253),(1521,207265324695632),(1522,13578199813512101249071),(1523,2892123),(1524,9482765994899462119626),(1525,1765458338164301890),(1526,1540282755446382662),(1527,1540340480276619349),(1528,1540282755446251587),(1529,990912328303681690),(1530,12685025454),(1531,1139531116745236628),(1532,120960709206212),(1533,23622975519),(1534,2892097),(1535,9777116656828877504516),(1536,767592345487607791976542830633),(1537,1441185969377509401),(1538,1441185968840581145),(1539,11584834534455803854867),(1540,231455721316422),(1541,1153061708111732943),(1542,208915598377005),(1543,210015244607550),(1544,188022327492615),(1545,24696963089),(1546,113261375897751),(1547,119687751800943102725849094),(1548,69826169782340),(1549,1720503715952058462),(1550,954855485818429480),(1551,22884794418),(1552,14056698240332883968026),(1553,1715923141182242890),(1554,1558297154224300058),(1555,1603402428120211564),(1556,1135029166586626245),(1557,120960709206221),(1558,11806479187917081387033),(1559,175930249535513),(1560,1148544913472209071),(1561,153933305790472),(1562,1121518367436087494),(1563,188180185631299740482142339076),(1564,1135028616360984749),(1565,8191340768108593004690),(1566,71637488735172820901052570),(1567,544996035299770424),(1568,68726389432361),(1569,855786745484386458),(1570,20871528498),(1571,1153060607593390277),(1572,767592345487607778782000594985),(1573,105015844126871),(1574,188022595969046),(1575,23623090207),(1576,199020128329770),(1577,113261375897624),(1578,136903694680233),(1579,105015844126875),(1580,120960977592474),(1581,981901827359596693),(1582,1724175665335251888982071854546948),(1583,25636626511),(1584,28790472729),(1585,1540281106178916377),(1586,119989023854011543407607812),(1587,9408897926320587399322),(1588,139654017310878),(1589,8781695141206178521257),(1590,9408686257138100986026),(1591,563009332888379442),(1592,186923084324884),(1593,1720444882751512638),(1594,9187518994583777738888),(1595,1540300897656692758),(1596,1720444883825385534),(1597,1896085267950510102),(1598,25502392349),(1599,140754602934335),(1600,188022595969094),(1601,10330568525233403404308),(1602,1540278906820091926),(1603,128657693196491),(1604,193522570027088),(1605,851282594758877330),(1606,119860593516741),(1607,1720444884026613847),(1608,66527634686008),(1609,120960776315037),(1610,126045163792461872479911940),(1611,23891640325),(1612,93701049016884614824083494),(1613,8781695141208057569449),(1614,140754468823260),(1615,227056533954630),(1616,1148547112495464623),(1617,13691756731),(1618,112162736898212),(1619,1121527164602957990),(1620,139100973129898),(1621,69826169856041),(1622,572007186294095922),(1623,3210102798083525328921),(1624,186922681393172),(1625,229256563884091),(1626,7047457964312231051411),(1627,118208372924567),(1628,207263781003323),(1629,544983389372375096),(1630,68727597391928),(1631,275402814367532537542466506478242976436925906087362564),(1632,1441220604396503085),(1633,1315107718994124837),(1634,999920078253711519),(1635,122060220833999),(1636,1441249191698825241),(1637,8080592741425051156637),(1638,120960977461407),(1639,1153060608600154331),(1640,5131989433243117727418520215707794),(1641,71939794188730202729169068),(1642,421970241644703555866608625085242981531652),(1643,421970241644703555866608611574444099420164),(1644,927843789497942074),(1645,71335294344902343740719266),(1646,76473302905775407435628702),(1647,1441290427545665577),(1648,9408839380075791401135),(1649,10604437653),(1650,999917878961750165),(1651,121508518387863),(1652,77077212341207866380173498),(1653,631421661544606689548570247354),(1654,76473229060259465408258235),(1655,999917328065085586),(1656,9335124487216131555484),(1657,9187518994583777738920),(1658,4686036004053235204121),(1659,1135028614817333420),(1660,32342566019256577125924886),(1661,8389599291),(1662,14966907031),(1663,130306423758996),(1664,1067456477726613652),(1665,9445872488607147991188),(1666,1117019716415799416),(1667,121510733455532),(1668,8781695141206715383966),(1669,1148545463832141990),(1670,255041340828965965948392701956),(1671,1724948480298278938),(1672,1116996073627648164),(1673,145655974592827369775372087065332959723524),(1674,139101912670395),(1675,631415313429530980201629188242),(1676,539799590273130441112164728978),(1677,1153061707843092655),(1678,1441269539777724476),(1679,846777896962171043),(1680,175926021529625),(1681,140754468831445),(1682,8670969634721742938284),(1683,544985588395606036),(1684,343039023768811125495969792743295698559122),(1685,1148549312122437783),(1686,8560118008201522495624),(1687,121510263169170),(1688,1148556460089393342),(1689,200564724659903718100427653124),(1690,963883581633183830),(1691,8523364145386782736542),(1692,1724205376501026591808506092896260),(1693,1076489519061254295),(1694,1144027566728003710),(1695,139652943036537),(1696,12064512921968861904900),(1697,1067481769782395051),(1698,1148544913002635438),(1699,8560244127685068505224),(1700,105014636109986),(1701,124806919127188),(1702,1053963273782206618),(1703,8389599268),(1704,12987768866575594233864),(1705,421967250374600801396880577554948905107460),(1706,1139522868595876012),(1707,23021282593075204085108809803130377180367321112739),(1708,9408974521052176277711),(1709,15503605923),(1710,626468994693104963275743289531)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475784,get4 s2475784 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475784 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x357e69086390e65 0x34a26b0c9e108f5 0x16ec1d281790a2e 0xb8416a810308f6) (w 0x356413c800d18b2 0x21d2694c4c31aba 0x18045064d59943a 0x1bc437b892f11b2)) (q (w 0x226460c88908def 0x358e06082929abb 0x9e45368279001a 0x22426b2c48105aa) (w 0x18642f94d6780d6 0x278402c8d649ad3 0x303c44b4d6586c2 0x24bc3b885bf111e))) (q (q (w 0x139a6b5c72911b2 0x16b26b6c6011336 0x25a457e85bf1762 0x2834300878f0f22) (w 0x35be11582531ad6 0x35bc0c28d6b09dd 0x35742a9849d061e 0x11ec24e835f00ba)) (q (w 0xb846948353160e 0x316416a85f90206 0x12a443b4d659aca 0x356c6ab85189ad7) (w 0x359423c85f904f2 0x10026abcc5905aa 0x21aa6b2cb07092e 0x21ba6b7c88f0156)))) (q (q (q (w 0x1bdc6b6887b14e2 0x1bde24e8553061e 0x1514273899b1469 0x1ae444c88791122) (w 0x14446b284bd0dee 0x27841e48b0706f2 0x355c694835306c2 0x1ec131822a8def)) (q (w 0x359625488729a53 0x35b644c84a910f1 0xa32536ca6d1a51 0xb0c68f4d298586) (w 0xd7c536805c9a3f 0xb5408182e10a2e 0x9e46ab86f718b2 0x29b64748a0c8def))) (q (q (w 0x355e44b88990b7e 0x225463c899b0fe5 0x11fa4cdc88f1112 0x16408683330986) (w 0x1e4006836113c2 0x114a6b8c6f700f6 0x214a6b9c38506f2 0x16ea6bac855081a)) (q (w 0x22426bbc50f02fa 0x35ee5758d79943a 0xe1421b4d7d92f2 0x360608681231aff) (w 0x1bdc03c800d18b2 0x6144fc46f79ae2 0x360e0c881829ae3 0x1ee26c2c1230219))))) (q (q (q (q (w 0x52c23f47b9801a 0x1ee63dc847f82a6 0x18044288559112d 0x1ca446c892f0ee2) (w 0x225a6c3c49d09d6 0xbcc53c499b9336 0x2184449825d0ade 0x36264288899111a)) (q (w 0xd844f080590f71 0x93c123853a8f73 0x17fc2bb8d649b17 0x15644284d8d8c02) (w 0x1ca448388c49b1f 0x22344498a0d0346 0x225a506c8511132 0x166c4474d9193f2))) (q (q (w 0x1e3c4b485bf109a 0x60c0c28d910c02 0x9e428884df0a2a 0x363a2cdc1f9093a) (w 0x1702536c89914da 0x18043c789691136 0x61424082d514da 0x266c24e82791b0e)) (q (w 0x224a536c30f160e 0x35c40e949db93b6 0x1e3c4b485c1055a 0x266c53689db0c02) (w 0x266e583849d061e 0x276e2fc82d50901 0xca43be86b91335 0x266e0a9800b0486)))) (q (q (q (w 0x29b62a985451121 0x18043c7872d1af5 0x1ae424e8a0d941a 0xca42cd899b0a2e) (w 0x11ec0a9800b0efa 0xd4c4f08b07070e 0xe1e3dc86f7061e 0x166e194832b0015)) (q (w 0xe1c0068d811a99 0x13846c547b980ee 0x23ca3dcc7b91337 0x1ee40054d718e5a) (w 0x356a3dcc6f7199a 0x17343e84d7b84f2 0x1740c9822a9b03 0x40c121824706be))) (q (q (w 0x33340058d4d05aa 0x266c3dc86f7070e 0xe1e37b8ccd0016 0x1bde02c805b0619) (w 0x225443b840d1add 0x35f43b547b990d6 0x1ee63dc899b8b7e 0x2b40394d6f86a6)) (q (w 0x12fc6b785111b0f 0x2784240847b065e 0x36160528d849b1f 0x283628885171419) (w 0x17ca6c7c3871b1d 0x4942fc4d918c12 0x364e26784570292 0x364a6caca1d1125)))))) (q (q (q (q (q (w 0x36441c2807b06f2 0x27842408d8f08f6 0x27c444a4d8f80ee 0x25a44a485bf111e) (w 0x355c300878f0f1a 0x1e6c1b04d57893a 0x3646240879b8012 0x11fc19989e1115a)) (q (w 0x1ca199cd8f13c2 0xe1c2408d8f8216 0x29726c9c33313c2 0x144428b8bcb1496) (w 0x241c3b885bf1792 0x1534273872911b2 0x22b40048bb50e22 0x365e4f0847f06a6))) (q (q (w 0xc3c1a98d5708f5 0x28326abcd9713c2 0x355c6b0849d06a6 0x364c1c3830f1b2e) (w 0x1f5e4e087d6941b 0xccc4f089db1419 0x276e6c28d7e8667 0xcce1998d4d0296)) (q (w 0x283642d8c9110b9 0x355e44885811115 0x2fda6b0c0bd00e5 0x1d459d4d7f870a) (w 0x314c6908bca9b27 0x138c2df86f50a26 0x236431c87710b76 0x1c442a684e70e66)))) (q (q (q (w 0xc3c19488ad176a 0x1cc19a4d9788f6 0xb7c66683531b2e 0x42c6c982d50bf2) (w 0xcce19983871a9a 0x35d442a8a7d105d 0x4e00987a29b2f 0x296a600cc011089)) (q (w 0x9dc5624d998b3e 0x241fb8a76958b 0x236c6c9847a9b37 0x1c944e687169b27) (w 0x93c5a78cd29b3b 0x36464f08d909b3f 0xffc1b0805b19a5 0x11fc6cf8d9108f6))) (q (q (w 0x8cc444447f93c2 0x24126d0c897112a 0xccc23f8073070a 0x276c23e447f870e) (w 0x1dac4bc8aea920b 0x11fc19649db8b7e 0x27345e4447f999a 0x2cd659a8008939b)) (q (w 0x368e29e82e10901 0x36746d2c5110b41 0x368c305849d00ea 0x278453b847b00e6) (w 0x11fc1998387061e 0x309e2a98c268667 0x1c9428b8bad0e09 0x236431c87710b8e))))) (q (q (q (q (w 0xe141878c270e66 0x11f416a85f9176a 0x236c0398075199a 0x2972613c38708fe) (w 0x309c1994d9d8466 0x338c48584ce984f 0xca41c28379086e 0xccc666847f00f6)) (q (w 0x276c5da4333984e 0x1ccc31c8bac93b7 0x145c382855309ce 0xc3c5da89db0e4a) (w 0xd4c30484c30be6 0x309c1998d9b070e 0x2732399cccd08fe 0x273638b8075093a))) (q (q (w 0x1d2c4e685111b39 0xe1c18780750e2e 0x11fc61383331b36 0x172199c733199a) (w 0xc1418382d517e6 0xc1e23f83330bf2 0x432199cca30525 0x27aa1c3c1270296)) (q (w 0x29c443b447f94da 0x1be43b885bf10d6 0xc1a37cc73111b2 0x202c44a471793b2) (w 0x2b4288861a8e63 0x2cec241810d0c1a 0x122403d8077049e 0x1cce1838717090e)))) (q (q (q (w 0x1e40a58b3b0905 0x27ae4cd8730939b 0xcb25d6c0ad0219 0x139a399c9cd0e66) (w 0x24388854d13a6 0x2ed437a8bf38016 0x2be413a8072984f 0x2d944274d9d8b76)) (q (w 0x11fc6d1c85f1116 0x138c0bc822b05da 0xd4c28b85111b3a 0x2ed223fc2470486) (w 0x130c4f5847f1016 0x341c1a9873302a6 0xcbc1838717090e 0x884111829288ff))) (q (q (w 0x305448583608447 0x54c23984bd1b3e 0xc1c1e783791ae6 0x1ddc038473388fe) (w 0x35ce05780708eef 0x2be46cec7db00e1 0x52c24185311b4f 0x18346d4c24f065a)) (q (w 0x2ba6d5c4870c36 0x1cc06c85b908ee 0x1ddc1968d8b1b3e 0x341c5d1860d0b9a) (w 0x1ccc6d585171b52 0xc1c23f89d90866 0x1c944fb874a8e67 0x1cce399832e8eef))))))) (q (q (q (q (q (q (w 0x11cc6cf81530659 0x11fe23f83070e66 0x1832399c2bf12c9 0x3244174965849e) (w 0x4bc1494da990aa 0x9dc4e04dab825a 0xadc45e4dad84ea 0x22f64b68d20856f)) (q (w 0x30522f3c5e710a9 0xeac2d04daf829e 0x362c0fb853b0a7e 0xcce13983329b63) (w 0x2cba6d9c4bf08a5 0x1c92597c4c30b22 0x64c174810b13f2 0x328c19981850436))) (q (q (w 0x35ca6dacd0704e6 0x27326b9c5b909c2 0x2bac44c49cd82a6 0x11fc1a98db495d7) (w 0xc1c38b83cf0866 0x36d60fb853e8e2f 0x223a6dbc1950455 0x1be46ac807f143a)) (q (w 0x36e450e88689b73 0x90c11546f98df2 0x64c5214db9848e 0x341c28882730666) (w 0x1c5c23f83610866 0x314a6ddc307079e 0x2f2c2a984e71abe 0xcac5978009176a)))) (q (q (q (w 0x1d26afc30f0652 0x36941ff89a39346 0xba26d2c53d049e 0x13846d284771946) (w 0x7dc6af8db10b72 0x341c1c185170a22 0xd4c1bc8361090e 0xc1c1e7871708fe)) (q (w 0x15c444343079b76 0x27c44c2447f8aee 0x14042dd47178bc6 0x2eb2102c20504a2) (w 0x2cea280c48100b2 0x11ec4828bad80f2 0x3696004810c9abf 0x309e26184c5184d))) (q (q (w 0x216a6ddc48713b1 0xc5c42f4dbd862e 0x370621f86c89b7f 0x370e23d8d5f13c1) (w 0x12046e2c0ad0fed 0x37260a68d849b8f 0x263a6e5cd4d17ee 0xa4a6e6c8751b7a)) (q (w 0x2e8c0384dcf9b0a 0x24142cc80a51ba3 0x8741494dd388fa 0x11ec6e484809bab) (w 0x41c6e8805c9baf 0x7d429f4dd181fa 0x7ec29d4dd989c2 0xd7c0024ddb89c2))))) (q (q (q (q (w 0x377e30d860e9bbb 0x357c6a68dc9086d 0x372613a8d5a9abf 0x1daa4f5c35313d5) (w 0x6cc2874de18f3a 0x7ec66d4de38b2e 0x278402d853f17b2 0x137459889d906c2)) (q (w 0x143c0f88afe99b7 0x130460a8d3b0a76 0x13745988453123a 0x14ec1228a5a923b) (w 0x1f426286070f92 0x369a69dc4dd1662 0x2be43bb4de589ba 0x379e28c84dd1b92))) (q (q (w 0x27aa69dcd3b1575 0xc1c6984de79bce 0x37ae08380709bd3 0x37b62c981f10a75) (w 0x178c42f8a2f1079 0xab42e3876b1292 0x654149829105da 0x374c03b85a0945f)) (q (w 0x11ec1d58437120a 0x63e0c781828b43 0x28bc13a82770eed 0xe142d084331a0e) (w 0x37a46d08c2906be 0x16864f58de70a2a 0x377a517c593169d 0x276c37a4dd38b26)))) (q (q (q (w 0x2cbc2628dd31bd3 0xe0c1bc830706a6 0x8021c1c5a113d6 0x1f9c267853d00f6) (w 0x5243fb800d08ae 0x16402d848117b2 0x8064ec836113c2 0x2ed452e82331a79)) (q (w 0x24bc2fe8aea8fcf 0x27ae3b5876912f2 0x2cbe2bb87ef10b1 0x27ac4bc892f15d6) (w 0x36842df876b0ed2 0x14542d0849d0706 0x8121c1c3531bce 0x165c57d8167161a))) (q (q (w 0x1e6c02c805b0a2a 0x375c6bf837906c2 0xc1c2618b3b0902 0x8161c18dbb1b86) (w 0x8141c18dbb1ad1 0xd844f08500840b 0x370c10283851b96 0x133a102c3831b76)) (q (w 0xe141bc891d1a76 0xc1c5988cdb120a 0x140610283831b76 0x365c13483110591) (w 0x1da44d8876b0d66 0xc4448b45a18b7e 0x21dc435883b081a 0x77c17685a110ba)))))) (q (q (q (q (q (w 0x36442c9853d0bf2 0x80407484c3097e 0x278423d8481093a 0x28c01745a19b76) (w 0x16846ee85f88f37 0x36ec280838506f2 0x17e2102c2050706 0x16861d48501800a)) (q (w 0x8145ec80791676 0x1e2a102c3831b76 0x1b221c1ca5b161a 0x155c61b491784d2) (w 0x300248ec9f909ce 0x1724f5c8550622 0x2bae00481011bda 0x2122586c0fd00b9))) (q (q (w 0x2dec4214b319462 0x29f441c4c019062 0x29f441b4cdb90ea 0x22ac2f34d3b90e6) (w 0x2cbe59785fc8bcf 0x225a5d9cbb310dd 0xc5c42c4d699ad6 0x35fe18888609ad7)) (q (w 0x11f26c8c0a9005d 0x2c41494dd38292 0x151c2d64ddd85da 0x10b46ee85e29bcf) (w 0x16fc3b589371292 0x25fa216c89910de 0x15dc455497f8346 0x37b61a9880a9bbb)))) (q (q (q (w 0xc4435486c119bd 0x37c6427897f1bdf 0x145c6f6885f1116 0x27642f94df3840a) (w 0x37d6102861513d2 0x37d46f9c5111be5 0x2d944254df5840a 0x1e46c24df7910e)) (q (w 0x37e66eb8d4d1676 0x21844468b6510a1 0x12041008dc49bf7 0x27844ec8df508f6) (w 0xe141b0805906f2 0x1392100c2050a22 0x222c4278dc58aee 0x1d403887e69beb))) (q (q (w 0x375c21b4dfd80e6 0x1f8e03d87e29bff 0x2fda6f9cdf30409 0x141e182011bae) (w 0x36ec2f985cb0bf2 0x225a100c2051be6 0x2ac4434205885a 0x32ac43a442d90ce)) (q (w 0x276a655c873108a 0x1c94039807500e2 0x35be6d98d6e9be7 0x814176847f1479) (w 0x6bc12882e304a6 0x12f46ae87e703f2 0x1ee423d8bd9093a 0x6445368d6f092e))))) (q (q (q (q (w 0xd4c28c8df3160e 0xc1c4f08a7704e6 0x81610086b906f2 0x1dda24bca3b0fe5) (w 0x29dc35c82051af6 0x29c2102c20113c2 0x1d2c00785530c66 0x5dc6b146338eaa)) (q (w 0x22423bbc27305c6 0x26b4427888b170a 0x23644bc87830e9e 0xbb43dcca6d09ce) (w 0x18ca3bbcb070eee 0x14443bb8dfd1b66 0xde402c82050a2e 0x29dc35c835306c2))) (q (q (w 0xe14100830713c2 0x1d45f9420593b2 0x7bc08487250e96 0xb8c4ae81f303ee) (w 0xd4c1af8ca300ba 0x10dc05f80bd04e6 0x80435c8205060e 0x7dc2714633870a)) (q (w 0x17417185bb03e6 0x2fc139835f1946 0x81421b8201060e 0x18ce1c286330a22) (w 0x341c6518abf0665 0x81431983cf0866 0x806100830704e6 0x212a102c1ff05d5)))) (q (q (q (w 0x32437d43079462 0x1d40388d988c67 0x2ac43346fb80e6 0x1fce13c86fa8eef) (w 0x254e535857112a5 0xbaa518c27b0b75 0x40c02e4a3b8212 0x28f623d847d0786)) (q (w 0x223c24bc4971129 0x2c1e0d78250957f 0x2aaa102c2790409 0x11e45894aab84f2) (w 0x328c1714b138b72 0x2fce6458dce970b 0x310a6aec3ff0b3d 0x2a4441e4d6f84e6))) (q (q (w 0x373e471897e9b33 0x214444988611496 0x6141994df3911a 0xcc01784589c03) (w 0x63e0d7818e9c07 0x217a702c9e70e21 0x86c5c24e078622 0x210a5c2c33304e6)) (q (w 0x9cc6b14e098346 0x284442c4e0b9946 0x35fa508c85b10c2 0x29144474e0d862e) (w 0x189434f4e0f9112 0xba412382029c23 0xf146518e1392ba 0x16c61c4e158906)))))))) (q (q (q (q (q (q (q (w 0x385e6218d069873 0x126a5e4c0091791 0x120c683812f078a 0x42c46d8c4305ca) (w 0x386e56688909c33 0x9cc0858e1511b5 0x3876683843a9c2b 0x261a70fc9bd0bfd)) (q (w 0x366c46d498784f6 0x3886683847c9b37 0x17fa711c31d112d 0x40423e4e2588fe) (w 0x387605f8e1c9c4f 0xdfe22d837f08a9 0xf9c3a88aa51489 0x1d143c84a4580da))) (q (q (w 0x28464558a109c53 0xd72715c8ab10a5 0x25242ad4e2d8da6 0xf8c3d6455b92f2) (w 0x38c60b184da9c5f 0x139a4b4c9690ab1 0x207a2aec35b0aba 0x2ae4100481f8436)) (q (w 0xea41ea4ab986a6 0x38d64668d249c67 0x38de015802909f1 0x136a71cc1f700b9) (w 0x192271dc0870106 0xee42734e3d8aba 0x59437584db1c7f 0x1dcc31d876b12f2)))) (q (q (q (w 0xb8c0818e388dd7 0x2ca46aa4e3985ca 0xf6c27a4d559c72 0x2f2e0048bca9c73) (w 0x390604180850685 0x380a692cd071a49 0x9ec70c4e038fb6 0x138413c8a209c87)) (q (w 0x13040fe80089443 0x9ec70c894d05d6 0x24441b44e458216 0x332c02e4e4789f2) (w 0xea429f4ccb84e6 0x32d40044e499996 0xeba65ac27b1c32 0x9cc1464e1980ea))) (q (q (w 0x14e2725c2ff032a 0x2a5c51845398b42 0x393600680c08b43 0xb920f7c1ef05c5) (w 0x9e41744e4f848e 0x394e1d48ca29ca3 0x65c0bc81771c91 0x39561b184f89c93)) (q (w 0x9c65c682711185 0x21b272bc23310f1 0x253c41e4e598466 0x15dc4e14e5b905e) (w 0x39762df8769125e 0x368472e89f71115 0x397e0ee88a69cbb 0x397444c89f71b41))))) (q (q (q (q (w 0x333e6678c9c9cbb 0x2844730c30f1951 0x171c3b4892f1c4a 0x233400285f5043e) (w 0x2846667847f0916 0xc0c00288ed1b8d 0x25ac2f985f7140e 0x397430c8ccf1422)) (q (w 0x40c5968cca9423 0x397430c8cce965b 0x1eb4372868e9997 0x28641ed86e5831a) (w 0x2a7428e85ab0772 0x18e427384e91c1e 0x1cb4552874115fa 0x1e3c3c687910f2a))) (q (q (w 0x15dc71182b118f2 0x332c44785451112 0x20ec28c81bd08ce 0x34542fa4a119422) (w 0x7dc4c34ccb8916 0xdfc0548c8a9b8f 0x232c2fb4e0f88fa 0x10ea712c8b1091a)) (q (w 0x141e883c71bae 0x121c2fb85f30606 0x272e4e587429cc7 0x51a5accb59073d) (w 0x55c18d84ab01a2 0x194c327836901d6 0x1a2434786d51186 0x96c202816d031a)))) (q (q (q (w 0x2b34462835904ae 0x36542a785ad0b56 0x1ac4bc8afd11c2 0x16fc3b587710ee6) (w 0x1f2c4148e6310de 0x15bc2a288970ffa 0x6f430c8ccf1126 0x28444468e5d0a32)) (q (w 0x168c5fd88a281d7 0x8c42d641478af6 0x238457e857b09ee 0x1824137848282af) (w 0x2846232838c84df 0x2fee24e8a9118a5 0xcac2cd80090ea9 0x21e44a788549cbb))) (q (q (w 0x399e25f860c9ccb 0x261a70ec0571c39 0x10ea4e8c10b13a2 0x28840394e699b0a) (w 0x290441c4e6b8652 0x12fc0a7837e9cdb 0x36966d28a569cdf 0x3852736ce6d10e9)) (q (w 0x385a738c8db1872 0x34459e4e1788ea 0x39d64f888789ce7 0x21d42df8cb910b5) (w 0x10343ad4cb990d2 0x39de25588a68eb7 0x3612734ce6908f9 0x39e623e843b0296)))))) (q (q (q (q (q (w 0x38264298e0916a1 0x1c273dc3c50905 0x222273ec32b1c86 0x1d6c43c4e7f92fe) (w 0x39a23adc85f10da 0x52c3094905920a 0xdfc0a48a569d03 0x3a0e2ce861294af)) (q (w 0x16b26c1c2751b05 0x3c42ab8a4f041a 0x3a164a78cd881e3 0x876463821d0619) (w 0x3052186c26919ad 0x39bc1bf88f519d6 0xd944734cd7849e 0x186c30680ea9d0f))) (q (q (w 0x3a2e22e8db29d13 0x3a361b383650619 0x13d41b18e8b10f2 0x1dc43b488e11176) (w 0x222c41287f90f8e 0x3ac744856d0b7e 0x1842745c9f710be 0x3c44514cd799ae)) (q (w 0xd944738ba10956 0x335c43c840d06ce 0x13d41348a9d0356 0x3742b68b9709ee) (w 0x1dd457e88e11362 0x21b42df87710ed2 0x2094445885f1d16 0x3ac4fb87c70ff2)))) (q (q (q (w 0x2b3c27b40f18c36 0x3a3e1d587629d17 0x2bae6ed8aeb00e5 0x14cc24183c508f9) (w 0xff467545338152 0x120c6ec8dea99d7 0x1e403b859c9bb3 0x3a4e4c28df69d23)) (q (w 0x374274ac6f7075d 0x11ec07e83a91162 0x3a5e243847d120a 0x23342f781951b71) (w 0x16ec23e84830a56 0x312c01782770152 0x333c1bf8a9f0fb6 0x3a666dc832c9897))) (q (q (w 0x284274dc1950c26 0x1c413b828d03a2 0x3a6c03c826506ea 0x17bc0ca82011746) (w 0x3ac466848b0bd6 0x6bc6c141d1999e 0x3f408081c10016 0x1404458852b0a5e)) (q (w 0x11f4457847b0752 0x215207ecc4b03a2 0xc440d7c853113a 0x3c474b80fc8a5f) (w 0xbc1bf40fd81d6 0x10141f384d29423 0x6a40d584f51786 0x248449b88e10c76))))) (q (q (q (q (w 0xacc3b587710ee6 0x214c66c85bf0266 0x1eac3ee88591012 0x35460a4d838ada) (w 0x3762508c37f1422 0x1d5274dcda70a62 0x3a6c0048d35113a 0x284415982690fb6)) (q (w 0x81c2b187db1b06 0x16440788487119a 0x360e07580fd0b26 0x11ec1d485290a01) (w 0x3f607e80f11b06 0x894092c12500b9 0x3f607e85188a53 0x2a7a6c1c56f17ad))) (q (q (w 0xd9c5664e6f9cde 0x1db603c876c9d3b 0x1f844068af510c5 0x281c2fc4e9f90ce) (w 0x39bc0a48e0f1d43 0x3a62751c47d06fe 0x183454f8e6f0bd6 0x12ac2234e6f919a)) (q (w 0x231448d8bc311ce 0xd642b78a9d02ae 0x216c42a8d750a8a 0x1f7442c880910a6) (w 0x23843b589370032 0x16fc3b489b10ee2 0x218c74e8e9e9787 0x6a43af4e9990ce)))) (q (q (q (w 0x21cc3f282a300d6 0x1b241a58e99081a 0x23843b580190a5e 0x16fc3b488bb0ee2) (w 0x14be5e18cb904d2 0x3a664298d75084d 0x21ca74ecd8310cd 0x3a742068d839b06)) (q (w 0x120c1cb8cb90d92 0x99c13b8613070e 0x1d0429782ad051a 0x39bc37c85bf0ed6) (w 0x121c0de80fd01d6 0x23341848195040e 0x20ba1c3c51901e2 0x21ca74fc8551482))) (q (q (w 0x290441b4ea58ade 0x150c28e8ea50ff6 0x6644b74ea7872e 0xa2c1438bf503a6) (w 0x39b474f8ea70bf2 0x1dc1c480b10566 0x370c48284350876 0x82c290428b88f6)) (q (w 0x1ac2b782b31786 0x216442d8545143a 0x16fc3b5874112f2 0x360c65d8e9c8417) (w 0x16fc3b587411972 0xa2c105c2b30416 0x1dcc3a088bb12e6 0xe5c2df876b0ed2))))))) (q (q (q (q (q (q (w 0x3ac1c3847b1d46 0xa2e28c80fd01e2 0xdfc0a48059075d 0xe266758a56870f) (w 0xe2437c82b30a5d 0x2334245848d040e 0x6f407880eb090e 0x3c607e828b0a32)) (q (w 0xfe41c389050415 0x3c423e847b072e 0x3c607e828b1d22 0x20e207ec4871cd1) (w 0x235c41c420b82ca 0x25fc425428b90ea 0xfe41d74521910e 0x295e53988408a5f))) (q (q (w 0x2f0e42c885b0ade 0x2fd612b857b14f1 0x384265ccb9d10ed 0x5bc0f5834b013e) (w 0xc4416682cb0cfe 0x27e3fa87c304d2 0xbcc5a583111841 0x312c0e84c2184d2)) (q (w 0x3a240758e970a32 0x32e435a82cc83a3 0x33142fc82ed1c1e 0x3a5c435852b0c26) (w 0x3a24188826901d2 0x1ad6078885d01d6 0x2bae6e88aeb1791 0x48c13a81910525)))) (q (q (q (w 0x22c42f681010e4a 0x3c44b586b515d6 0x3a2423e88af0a32 0x3ac0e8847b0752) (w 0x17b6348818c83a3 0xf6437246b58dd2 0x25642d587fb0772 0x1cb457e874503ce)) (q (w 0x1e0c55f853504b6 0x2d2c1798a790f02 0x1514444856f112a 0x1cfc3a64535911e) (w 0x79c35a84e88dcb 0x16ac39483db0f5a 0x2a644da87fb11f6 0x10341ad87430ea2))) (q (q (w 0x9a443b86f91972 0x81c18481951cde 0x15bc24388cd10d6 0x14d444785451112) (w 0x217428c81bd03a2 0x29e6075846701e2 0xd94166833915e9 0x3a8c43b8acd04d2)) (q (w 0x1d3c2d585ad080a 0x1d043548aa50d0e 0xe5c3fd87430e92 0x29e423e847b01d2) (w 0x15bc41087f50f86 0x1cac44785451112 0x14640de81d10a6a 0x3ac078885d08ce))))) (q (q (q (q (w 0x256404f84e683a3 0x1dec5fa872d0d62 0x154c5a582f30f02 0x146c444885d112a) (w 0x37ac23e409f81e2 0x23342f58e9a8673 0x2f2466787db0672 0x74407585930b22)) (q (w 0x330a04fc09f01e2 0x13dc27486e90d22 0xd9c39b88d90f5a 0x26d436486610ff6) (w 0x1be4206874306b6 0xe2413488771972 0x122c246886b040e 0x15b44448487119a))) (q (q (w 0x14d4447854503a2 0x3c442e8519037a 0x3ae075809f08ce 0x1d0c1c382691971) (w 0xe5c1fc886b0ff6 0x3ac23e847b120a 0x15140e88e911112 0x3c404f885d111e)) (q (w 0x11ec6738482813f 0x18446758bc081d7 0x121c4b540f18c1a 0x21ec2c0887483a3) (w 0xe261908852870f 0x211229ac1a31541 0x25b44bf4581983a 0x1cae62088428df3)))) (q (q (q (w 0x241620682690cfd 0x24144f582af1089 0x154c5a587810d52 0x283c4514a798e56) (w 0x55c31c86211236 0xd6413689b3154a 0x31bc3c087830f0e 0x2d22550c5df1016)) (q (w 0x26b42af857b05f6 0x1e045078a731302 0xabc12e86c10ea2 0x25640c38aa0957f) (w 0x9741578abf0e5a 0x35d43ee855315d7 0x202442a884110a6 0x27c28b8a790f56))) (q (q (w 0x29e46f8885e94f3 0x218253cc09f0a2e 0x1cd45244af58466 0x2922625ca73183b) (w 0x88c0b34cb99b9e 0x14c429b832f04a2 0x3ac50881b90f36 0x36b41bf87db0b76)) (q (w 0x27c230845306da 0x59c1198d8882cf 0x6e604f851714f2 0x3602111c79b0edd) (w 0x173411184e11d2a 0x3ac1b68b5d0b76 0x11841bf84531b5a 0x88e04f8517013e)))))) (q (q (q (q (q (w 0x14d20dcca790372 0xd8c27a873d1182 0x11841bf84530186 0x15dc42f809f109e) (w 0x6e453c82231132 0x2ba0dcc09f0a2e 0x3a4c42d425181b2 0x1cae39588528a6b)) (q (w 0x2f4508c7db1bf9 0x29e604f84630872 0x8a41138ac51421 0x29e4100835f0ad6) (w 0x11fc2b788929423 0x36241198df494f3 0xa02508c1b91422 0x2682140c03300ea))) (q (q (w 0xa02662c4f5159e 0x10e401d8485017a 0x339e3ed8463086a 0x9a40d187a50e51) (w 0x1bbc27382b50192 0x2b1400787050e16 0x150c2b58229044e 0x339c1a9820106be)) (q (w 0x1b7c1cf470b8fb6 0x2e5c1a483e10c6a 0x202c56687fb0ade 0x2bf43a28bc30a42) (w 0x1e043c186a9154a 0x17965368da30bca 0x1844306876d1781 0xbb41408d810f4b)))) (q (q (q (w 0xec24280bd0bca 0x159410084350872 0x118c50882230e16 0x6e4210809f08ce) (w 0x1d40398da48373 0x145c0dc422380e2 0xf4c2b541b9813e 0x18e449e88488bcb)) (q (w 0x154c42c85df0f0e 0x27c28b81b91116 0x19241f481468373 0x38dc3f58a491c82) (w 0x18ec36089991322 0x1aa4178897911c2 0xc4435386ab0d5a 0x68c4bf8b65055e))) (q (q (w 0x22aa385c5570aaa 0x21442c0857716d6 0x1b0455e89808b03 0x1aac3548afd02ae) (w 0x25fc15782ef05e2 0x9743e587fd1bf6 0x16062c0870b1b8a 0x16044308dc51081)) (q (w 0xb02385c1670b03 0x151453942c18a8a 0x1642458dd28fd7 0x3ac22983f5075e) (w 0x1c2c2c0837f08c2 0x14021bfc09f0372 0x10345af45819c66 0x1c2e44688731b1a))))) (q (q (q (q (w 0x1c2c0b382c1110d 0x223442482690642 0x145c1bf885910ce 0x307c2124167813e) (w 0x1411385f486ff 0x1e92385c48b119a 0x59c4ccc615199e 0x120a0b3c1b9013e)) (q (w 0xe32508c0ad0a5e 0x22c46fc45d18ba2 0x11f421a81230402 0x27a424385cb086e) (w 0x27e04f81b902ce 0x99c2da88df051d 0x29409180c082cf 0x2f0604f8ab08373))) (q (q (w 0xa3c14886f70a51 0x18e461745298372 0x154c2f086f78f0e 0x214c41882f31787) (w 0x339e6178832983f 0x18e43c0867f081a 0x360660f89a10f0e 0xa441128cf708f9)) (q (w 0x59c29484270162 0x23246c082670b6a 0x2ac460f89a10f02 0x97401c4167813e) (w 0x188455080e50c7e 0xd64136826b0ce2 0x26844058c6f0f02 0x1eac15880c902ca)))) (q (q (q (w 0x21542a987dd1012 0x20bc55885299aea 0x59e60f809f02ce 0x21644d086f7106d) (w 0x219a0b3c1670c7f 0x24144f5472b8e56 0x1cac4d087810d52 0x14a6294882e920b)) (q (w 0x2e9a395c72b120a 0x27c3958c2907da 0x59c1618929055a 0xbbc5ff41678c7e) (w 0xcfc010863f8072 0x1b045ad80e519be 0x1ab4354893712e6 0x103446b80c90d4e))) (q (q (w 0x59441287c710f2 0x1cae158831104d2 0x21b442f883d1782 0x1be4690490582ce) (w 0x24141618df08df3 0x59e0b3885f1116 0x187613482b10c39 0x1872482ce5910dd)) (q (w 0x20c45e78bc192da 0xc4441882b110c6 0x307e3b6861297ff 0x337e1c9837507fa) (w 0x2f4a511c4191445 0x218a5e9c94f0f7a 0x19dc07d4ae595ca 0x59e4cc816681f7))))))))) (q (q (q (q (q (q (q (q (w 0x20dc4ccce8709ed 0x11144d7840502ca 0x2eec6448b6709aa 0x2a944d9840d0952) (w 0x22ac3c9863b0f1e 0x36061e385689913 0x3626431861d1061 0x368e41982b114a5)) (q (w 0x8419f8d210c7d 0x25cc3608b5b01ca 0x1a9c35686a9126e 0x35fc30e82b10192) (w 0x59441487cb10c2 0x2ecc437887b0c7f 0x32226e1c167107e 0x19cc33f4c898aee))) (q (q (w 0x2a745cb82ef05e2 0x20443f28da304d2 0x18e46c48c890f66 0x1e543548aa515fa) (w 0x15dc455878f0f22 0x10344d98d3a8ce7 0x219c4398d650f1e 0x322670686731b1a)) (q (w 0x15dc2548add1585 0x216442a8d75105e 0x59e6e181671912 0x24a41e089e10729) (w 0x118422a85d901d6 0x2aca0b3c09f02ce 0x6ac27b4ac38952 0xe8a6b2c58515bb)))) (q (q (q (w 0x1a0c1a88445094e 0xe8e2bc88a286a3 0x69e2bd81a709ed 0xd126d1c4ab189d) (w 0x134a6e1c083010a 0x13442d94dc5880a 0x85610682150c46 0x191c45181a71185)) (q (w 0x8a402546238c92 0x1eb61da87ac8097 0x10d26e7c3b51c5d 0xb1c7064dd1890e) (w 0x347e13a8d1e9ba7 0x39aa53cc4f114f1 0x12fc6744deb8b26 0x33760058cdc99d3))) (q (q (w 0x2e126f8c4331bf1 0x9cc61e4b8580b6 0x340e02d8d02987b 0x37426bbc4df1aed) (w 0x9cc7094dcb9b96 0x1fce2dc87f29bf3 0x2cda00bc0170ebd 0xd9c25c475f992e)) (q (w 0x44e66881128973 0x32d2140c02d0501 0x2cb402e4b378216 0x32d66af8434965b) (w 0x4f23aecc970eb9 0x325c65f413d802a 0x3440678d52997f 0xf1c3284cd1854a))))) (q (q (q (q (w 0x296c12385411b16 0x1834264877d0a1e 0x399c26e807d131a 0x103c2384d538b16) (w 0x372e2438dca9abf 0xf923f9c27b0fe5 0x3408943e5857a 0x2afe2a98abe8227)) (q (w 0x1d5209ec40f0279 0x20fa706c0090016 0x2bd442f4e0f94fa 0x4c6080813095eb) (w 0x38465eb854f073d 0x1aa442186c11a41 0x17544188d890586 0x145c4214e2f8622))) (q (q (w 0x15bc2a28e2f1896 0x21b430a8ccf10d2 0x32244374e2f97fe 0x2dac3f74e2f9c5e) (w 0x2a643bd894e96d7 0x396620682691c67 0x39943c3863919cd 0x31044224ce79cb2)) (q (w 0x1cae395883c9ccf 0x246c01b8a0f0acd 0x1a5c47086830d82 0xabc35586ad0d52) (w 0x1caa01bc25d12fe 0x239c462456799ce 0x314c11680368e57 0x1bcc40087d5105a)))) (q (q (q (w 0x211201bc807081a 0x15bc2a28c4b100e 0x185401b8ccf10ea 0x159c24e84c3098a) (w 0x18fc41f403782ce 0x38bc01b840d0ce6 0x159c644887a8acf 0x1e3a01bce2f006e)) (q (w 0x14a442f456798f6 0x14a642988070c2a 0x11140c380931ce5 0x26cc4ac8e991742) (w 0x217c55f872d1192 0x20243d58d750fba 0x312a31fc85310aa 0x216c2b786738a8a))) (q (q (w 0x210431f8615199e 0x131466c822d0a52 0x14a60b3849d0986 0x266231fc8e709ed) (w 0x2a945dd844506ce 0xc74302878f1366 0x127429488610aee 0x20243d58d7502ce)) (q (w 0xde01b885510a6 0x21cc20686f3106d 0x219c42c8167093a 0x1bcc41c4037806e) (w 0x239e46484268a53 0x20ea4ccc40309b5 0x9a42db88c10c3a 0x32262068c7b90ba)))))) (q (q (q (q (q (w 0x1d140ab8bbd1c21 0x2ef62a2856f11b2 0x32264358c8910ed 0x17ac5174037806e) (w 0x320a673c473119a 0x594158861d1456 0x38be61c85e49457 0x13d45cb836506b9)) (q (w 0x39761948e5c9cd7 0x1794737c2e10a79 0x164445684831872 0x39ce26187df0756) (w 0x81473ec4c51cf9 0x42c6334e878212 0x3a1a633cdeb04f6 0x319c5da8deb8656))) (q (q (w 0x332c2f94e899ce6 0x3a4e24e8c7e9997 0xac01380290e05 0x3a5e12b85ac9d2b) (w 0x26042d5856f1095 0xd640598e769d33 0x320c53e8c8509ee 0x19c44d98aa509ce)) (q (w 0x3216064840d0e5a 0x2d2405b863314c9 0x392319c1651b46 0x38c43244e77806a) (w 0x3a6e0b084d49c63 0x3a762d68b0b0689 0x3a8e262832b0c21 0xd0a753c36509e9)))) (q (q (q (w 0x80a754c31904ae 0x9bc2a04eab9886 0x1f7c7438a5c84df 0x11dc1734ead98ce) (w 0x11de4b682a885cf 0x29e4525873514e5 0x2264449885113be 0x37e414380ae8e6b)) (q (w 0x9cc70a810b1606 0x3abe2068a889c2b 0x2cb219dc33b1115 0x2cb646686b90ac2) (w 0x17962b585e511dd 0x23be2de8aef006d 0x22c46b18db11c91 0x32a468f82e90206))) (q (q (w 0x7fc00682730606 0x37d66fa88989b63 0xcd2482c90510cd 0x371c594807300e2) (w 0x2cb61398303165a 0x207c0cb8225130d 0x26c44db8e0e844b 0x120c378849d125e)) (q (w 0x329405883a914ca 0x120a6a5c40d1a96 0xa1c1d480af1606 0x383e08582731946) (w 0x25743f18b2b0669 0x8946a58e0f13a2 0x37f4482810b100e 0x23bc2708b2d0c2e))))) (q (q (q (q (w 0x352e2de803704e6 0x34b2707c615199d 0x1c12696c2c30a2e 0x3a1a382cd2d15d6) (w 0x2bae633800b0b36 0x1aec011840d0e09 0x383452e802d0dce 0x39f40048a370aa6)) (q (w 0x383c7448e7315d6 0x16f401b8d4b18ce 0x2264272884e8e0b 0x10344674d2d9116) (w 0x27447298482919f 0x207c7054d4b8216 0x37e4174805b00ae 0x11fc3024e0b84e6))) (q (q (w 0x21a416088428c0b 0x12a43024e4990de 0x1c1427188ee8c0b 0x394e30b880691df) (w 0x24bc4dc87351119 0x394c6fa85df0ef6 0x2934302473594da 0x6140bb8ca9061e)) (q (w 0x1ae42a18a071ac6 0xc0c382800d04e6 0x181647785bd006e 0x123446681931ac5) (w 0x29e46254e53801a 0x150c744c88d10a2 0x347c72986b90c0a 0x16f401b82730606)))) (q (q (q (w 0x29ca302c8ef0e0a 0x1cd2477c9f11452 0x358a302c7050c0a 0x2334385821f130e) (w 0x18542fa85f7140e 0x1892385c2730606 0x18cc26d473584da 0x321412b825b0e3e)) (q (w 0x20f415881651d3a 0x103474a89a5104a 0x13dc0ea85ac8c67 0x1cb45528afd12b2) (w 0x18cc2f487810f06 0x28a646d871083ab 0x127431c80070c25 0x17a41588a890f0e))) (q (q (w 0x15bc44888390416 0xb0c28b81d50ada 0x5947544007881a 0x20dc2538af30562) (w 0x9ac69d8da30c4a 0x26cc31d863904da 0x1e043c2878718de 0x222c21689f106b2)) (q (w 0x1eec3f68819110e 0x29b4176840d000e 0xdc38286050e16 0x6e46fc40078b7a) (w 0x1c694828f032a 0x1c142de803704e6 0xac473b41d58586 0x66412981db15ca))))))) (q (q (q (q (q (q (w 0x20c446285ad02ca 0x156c33787370e9e 0x21a4436856f0a2e 0x1c2c536827310ce) (w 0x1c142de80370c0a 0x1c68f4c858586 0x213a003cc8503aa 0x213a0eac56f1896)) (q (w 0x1e042f488911496 0x109c37888c9120e 0x382a19dc33b081a 0xbb414682250372) (w 0x9cc3b780b10676 0xdc302870b14da 0x321600387050b7a 0x18ce448856f0c65))) (q (q (w 0x2ef2183c20b060d 0xc1c2b78c131b46 0x2bf431d86391236 0x1e143c389b3154a) (w 0x18cc2f487810f06 0x1ee41ac840d1d2a 0x1ef43b0430794da 0x20dc4f8825d0c67)) (q (w 0xc1c44388491116 0x7560ea8890860f 0x15ec3968e3d1145 0x312c55f84a70956) (w 0x212c17c82fb1512 0x103474a8839103a 0x2ef431d8da28f73 0x1e141ac8087080a)))) (q (q (q (w 0x27c4055889f0f06 0x3a544d287b90ade 0x230a055c1d5081a 0x191c637826d04d6) (w 0xbe417d835b06b2 0x1fb440c888b085a 0xab418380ab0f76 0x1c2c5368467190a)) (q (w 0x1c142de80370c0a 0x22da216c40d000e 0x2c43c082910e5a 0xcee0ea833b0bd2) (w 0x2c44ac8939084d 0xbb4146828f030a 0xcee0ea840d0676 0xcec15680ab060d))) (q (q (w 0x305a055ca6d04e6 0x18945398da30aea 0x1e141368afd0c76 0x27c41ac8c6f0f06) (w 0x221c424888b0eee 0x2ac3dd87ed1032 0x119c206842d02d6 0xdc302870b14da)) (q (w 0x2ae00387050b7a 0x21b4421856f11dd 0x1c055886710d2 0xdc302870b14da) (w 0x34b2003c7050b7a 0x36c2055c8991aae 0x3192183cb2d09c2 0x19fc212826d04d6))))) (q (q (q (q (w 0xac4069433b9192 0x13b60c284ec885b 0x16f401b83071cad 0xc1e003887b10e6) (w 0x34a463c81851499 0xc0c2a28cab063a 0x21ec2de803704e6 0x1c439830710ea)) (q (w 0x27c43e6877a8bd3 0x21d41c385e910f2 0x1c439887b060e 0x2bac73e8d34860f) (w 0x319c7078e73070f 0xe7c0b786b48bd3 0x29cc04487fb11f6 0x2bf43a2835912b2))) (q (q (w 0x202c20384050e5a 0x39d444f87810f06 0x1c2c5368ea510f2 0x21cc18385e910ea) (w 0xdc233800710c6 0x2ce440f40078b7a 0xb9e1738db4860f 0x17bc68a83a914ed)) (q (w 0x17a67128cca873f 0x14f2302c5170ba5 0x328c17f83a90bca 0x2463481fd130e) (w 0x42c6a5894d0982 0x16ec5968dfd1c8a 0x179600382730fb6 0x19ca35ac7eb1091)))) (q (q (q (w 0x2234428889314f2 0x11f403c8c868ce7 0x115455380d70906 0x13d435a88868e0b) (w 0x1e3c3c88aa515fa 0x19cc35ac47f1836 0x35c22b836312c6 0x1c382849d0982)) (q (w 0x1c2d084610bca 0x185c30245e58bca 0x120c643847c8ce7 0x11541b68aa70e0b) (w 0x8042c0470b88a6 0x78c00b86c88eef 0x1d042a288fb09d2 0x1ef615888308f73))) (q (q (w 0x13ac2a183530b01 0x684003458189d2 0x23be27288408f9b 0x35ac4248d21106d) (w 0xe441e48264929b 0x173466743c98726 0x342dd876f152e 0xf2406b8ce30816)) (q (w 0x37d41b1846108ae 0x23bc18b8233160a 0x1e5431c894d0aee 0x130425e849d165e) (w 0xec00385e502ce 0x1be441f440b8f9a 0x21846bf888d10a2 0x102e2f287cd0816)))))) (q (q (q (q (q (w 0xba22f2c27917b9 0x2bc14387cd9c9e 0x352c2608cfd0012 0x16ec2f280330216) (w 0x25fc427494d84e6 0x2aa44db49a590be 0x2a5e44c89a5149b 0x116a582c46118a9)) (q (w 0x1952017c033005e 0x19563df87f1103a 0x23741958e871d21 0xca472180d6977b) (w 0x2d7430a8bbd182a 0x11846d9845506da 0x1c20584bf02ce 0x390c1028070800f))) (q (q (w 0x11fc4e141678212 0x2f7611988368817 0x216260bce5710e5 0x7e40394af595ea) (w 0x15dc50f4c1b91b6 0x9ec4cf4c558346 0x2f765ee883c933f 0x2ed45e585531895)) (q (w 0xcac1948a5d18cb 0x14241fe850a990b 0x142c1268506990f 0x23ac2b185f8849b) (w 0x16ea475c5bb1c6a 0xe040ed4cab8fe6 0x23ac65541db8bb2 0x7dc17348eb800e)))) (q (q (q (w 0x3454466848d1162 0x16ec3f982e78916 0xe3a3f9c00711d6 0x364c019802d0782) (w 0xe3a475c8db08f6 0x9945578033005a 0x23ac2458dbb1957 0x144c3f984df09ba)) (q (w 0x28ec68447f3800e 0x6d628481b502f6 0x33ca51dc57110d1 0x11ec6c980330782) (w 0x1c26e84df11b6 0x2abc0198cf29997 0x332c2458dbb04ca 0x1fcc57784df09ba))) (q (q (w 0xb463a47f3800e 0x137c61483ed0066 0x1fcc7218aef07db 0x310c46647f3800e) (w 0x1d40858e4311b6 0x1fcc57785b909be 0x2c01747f3800e 0x332c28988ea9853)) (q (w 0x31d600384df09ba 0x33ca1f6c3ed000d 0xcc2854ccb86de 0x1c46344cfd8062) (w 0x123437d82dd19e2 0x28c42dd82df08fa 0x147471485fe85bb 0x34b62b885451463))))) (q (q (q (q (w 0xb726abc24f0b3d 0xb763f980071af6 0x31d424589d91955 0x1c16e84dd09be) (w 0x142216ec0070a22 0x23d6126877d11ea 0x42c557ce7b155d 0x2bbc26e83ed18ea)) (q (w 0xba216ec00705ba 0x163447e43ed83e6 0x28c62b88a3098eb 0x1fca63ac3ab18e9) (w 0xb7403d8079066a 0x80c097898685bb 0x236a101cc390936 0xbaa3f9c10b155e))) (q (q (w 0xffc2834aaf9d56 0x9ec5574cab87f6 0x1ca6b5c07700e2 0x35766ae8249133e) (w 0x14340398245133d 0x14326aecd5d1a12 0x355e6ae877d1aae 0x1d40858335155d)) (q (w 0x16e416e8d5700f6 0x1c57784dd09be 0x2bc14385d89aaf 0x42c228844f0f9a) (w 0xfec0198d09099e 0x16e416e8d570a0a 0x14440038aef09be 0x1444003444f800e)))) (q (q (q (w 0x118401d8b8688a3 0x54c6b54d5786e2 0x137c26e844f0212 0xb7600382dd15de) (w 0xe3c227c3cb04c9 0xb403a88eb13b2 0x1c67e84dd0066 0x35746bd80069abb)) (q (w 0x364e1948c309abb 0xeac1d289230405 0x236c00484830b2a 0xb746c9800d0216) (w 0x11446ae4203800e 0x3abc62942038406 0x12740398d351c1a 0xb7410184c3097e))) (q (q (w 0x166c2cb81b488a3 0x6d626f82790016 0x34720edc2c303b5 0x1e1c464863914ca) (w 0x21d2513ca270f02 0x1bf45a248cf919e 0x213c41e825d0ec2 0x2c44678a2710f2)) (q (w 0x42c13d80d9015e 0x30042ad86be8dfb 0x385437e886910da 0x914286836303b6) (w 0x267c6218615047e 0xca46338d1b05da 0x42c00487cd0b2e 0x1c0da845104f6)))))))) (q (q (q (q (q (q (q (w 0x80c26184bf093a 0x6d6003851105ba 0x35ec084832b1ad5 0x6d4262832b1576) (w 0x167a0dac00705ba 0x1cc67e850d09ba 0x326a101c0330062 0x1594100423f8b1e)) (q (w 0x156e231860488a3 0x8041c6844f0869 0xec2b284630792 0x184425f855b06ea) (w 0x10e2227c24f1cc6 0x11462e98bf708a2 0xa1c1448db91a0d 0x174c2eb8451196a))) (q (q (w 0xca44f4856508c6 0x2f3a144c44f0c1e 0x3212227c8d712da 0x398c23185d30a2e) (w 0x1c441968a5d0ade 0x183c26280090016 0xa26144859d0c1a 0x114614484c30f49)) (q (w 0x98c115817909c5 0x392a0e8c1d10aca 0x16ec0e8858f8586 0x114416f82d505c2) (w 0xfe423d84831a0e 0x1ec26186110c1a 0x238427c41d18512 0x89c4d542898d56)))) (q (q (q (w 0x16e41ba838d0096 0x11cc30f82650a7a 0x10da228cd07090a 0xcb412384511ac2) (w 0x174c04f84c50c16 0x7443ed876d08c6 0x2f2c6208cd888a3 0x13142c98bb514ba)) (q (w 0x167e308860f0fbe 0x2e2425f8cd70c19 0x167c01d84508baf 0x11464f485d703a2) (w 0x9740d184770685 0x2f2c3e081650192 0x130c6298d3514ba 0x321223bc30f097e))) (q (q (w 0x18322cfc56d0b22 0x319c751859f08ee 0x3ab42b68c6488ef 0x3a8c23b860f0fbe) (w 0x7442288c670bd2 0x1bdc5a541d1900e 0x15bc6258841105a 0x21645e0893c88a3)) (q (w 0x114441b884910e6 0x75444544518a6a 0x29b4228847794da 0x14d65e08c2e88a3) (w 0x167e0b28bc51695 0x20dc5b281411059 0x2d122cfc2f30b3e 0x1e044a489b30efe))))) (q (q (q (q (w 0x21040d185df0baf 0x20bc158846312c6 0x154c2cf885510b2 0x18744ad86ac8b3f) (w 0x217c41e887902ca 0x12fc24e86150b3e 0x1db43ef459f83a2 0xf0423d848504ca)) (q (w 0x185401d845119be 0x118c2cf809f03a2 0x18161888cd888a3 0x2e9a228c14108a1) (w 0x5041e0803b1bda 0x213c12981da8c17 0x13e469083430332 0x1aac35488e10d82))) (q (q (w 0x9a41888165054a 0x182c42f888b107a 0x30c0758363055a 0x117c4818c350bb2) (w 0x27c0e8861508a2 0x352c03a44518b3e 0x24016459f8986 0x130c1d589a28c17)) (q (w 0x1bf63548abe8def 0xc6c381cb3d0e05 0xa9c15485b504da 0x20e443a80c90dfa) (w 0x15bc3df87f1103a 0x1d860d18c4b0af6 0xd8c20187d30665 0x3845668e990162)))) (q (q (q (w 0x27cc33787370e9e 0x211442581650192 0x5ac0bc8761105a 0x1cb44ac47618076) (w 0x118c3b084e28eff 0xbe45a447618f82 0x283c61685b30f4b 0x1afc3a78b311d52)) (q (w 0x21240b2825d13e6 0x1eec3f68837110e 0x5042dd87c10ec2 0x1c0a3b0ca6d04e6) (w 0xc6c2da826b04da 0x1bf4154857b054e 0x1aec06481a31896 0x314c5e580230dce))) (q (q (w 0x297400485531a6a 0x5042dd87c10b3e 0x179473e8c6704e6 0x74430a84510ec2) (w 0x179437b8c148b3f 0x240c5de870b18ce 0x18542cf84bf08be 0x2ed22cfc45103a2)) (q (w 0x319c2f28e7d0dee 0x1bf40a084768dfb 0x74430a84510b3e 0x11461ba83c883a3) (w 0x34822cfc595183d 0x1c0e18886fd9782 0x1c2e309814b0e09 0xccc17f821b05d1)))))) (q (q (q (q (q (w 0x28ac66c476184e6 0x1e2a3e9cd3518a6 0x162c26e85e504f6 0x5223c5c1d111a2) (w 0x3ac1d7870500b2 0x385c6a684348293 0x3424039827b0216 0x130c26286090c0e)) (q (w 0x35ec23185110ba6 0xf221d7c78b03a2 0x1fcc467c02d0066 0xe4421980ae92b7) (w 0x1d40e5810b01b2 0x27540db85b911d6 0x1e42ca836f1a16 0x1e2c1d78d9312b6))) (q (q (w 0x74428887671af6 0x24a41ca439188c6 0x118c21a848504ca 0x16e458180ae875f) (w 0x37c421b847515f2 0x118c2888767075e 0x356c0be850888eb 0x342423a807309be)) (q (w 0xe4426184c50c0e 0x74423185110ba6 0x14446e488ce88eb 0x1bf441e478b88c6) (w 0x1bf643c884f10be 0x30c418781411016 0x1c143c581070012 0xe443b383af06a6)))) (q (q (q (w 0x118c28885d30c2a 0x11d42cf847503a2 0xc21c8c39103a2 0x2344284817d15f2) (w 0x14441c884dd0b16 0x12fc4bb439183a2 0x22520e8c1d10722 0x2ed21c8c88f0a9a)) (q (w 0x272c47c43af9c0a 0x186a23acbc9176a 0x2f43b0478b890e 0x130c2628a5a919f) (w 0x15145f185be91d7 0x25b65eb889092b7 0x25b44d688f91309 0x3724c2c9490e82))) (q (q (w 0x187443c499f8b2e 0x272e26f80709357 0x27a630681d10c35 0x1e2a385c0790e15) (w 0x1e2e2c5860d03a2 0x2b12513c6570065 0x1fda55fc2270452 0x1fde0568c8b1d42)) (q (w 0xb8a57cccfb1115 0x9e400581f90b36 0xb6c47885f8968b 0x3c630d80f091e3) (w 0x3a025b2c31b114d 0xb6c2fc4ba79d22 0x2c4c2b0853d0902 0x17942f885bb1aaa))))) (q (q (q (q (w 0x121c2628c671b36 0x2162589c6070c12 0x177c4454af995f2 0xeac47e86f6977b) (w 0x1a3466146f78b22 0x2f1608384829783 0x2d0405e8ab51ba9 0x1ec1d580750a7a)) (q (w 0x37ac5e44ab59746 0x20dc52088729683 0x16b41068cc29483 0x1a445e7c56f118a) (w 0x139c527835d0da6 0x238457e876b12f2 0x290415985c90ee2 0xacc2e4877312e6))) (q (q (w 0x25540fc8d8e8d23 0x1ae419485651952 0x2f8c1948dde97c7 0x137c0394be383a2) (w 0x314a620c5bb1803 0x139c1a9843b167e 0x1dac3b9897912e6 0x34d438885450b7e)) (q (w 0x12fc5f180090016 0xe3a59fc4c50986 0x134a5f1c5190076 0x9d42f84c658772) (w 0x1a42642cc010b76 0x25e42738bf118ca 0x18ec3b489b10ed6 0x151415985c90ee6)))) (q (q (q (w 0x25cc7368c851b06 0x17243b587730e82 0xe5c058849d0842 0x12fc21d8dd70566) (w 0x27743fb4691967e 0x35341c2837700e6 0x2cfc2628dcb0d22 0x1e7c13a80308d23)) (q (w 0x39b2018cc010b76 0x25cc1598af90ff6 0x16fc3b587730e82 0x2c46eb83970062) (w 0x12fc59f84350876 0xa4a018c69114da 0x1cc64582750f6a 0x13140188df11a9a))) (q (q (w 0xc659f869114da 0x1a4628080051a01 0x3534080805d1336 0x204c05e835306be) (w 0x1112018c03104ee 0x79c2b98a2306d6 0xe5c292851d0ff6 0x1b3436a843b1bae)) (q (w 0xd4c5f88c6506ba 0x1d044d8863b09ce 0x1dac3b4877312f2 0x1aec01185450b7e) (w 0x2c69a8cd90e22 0x108459f80310012 0x131426184bf093a 0x23842ef8e1a8063))))))) (q (q (w 0x1fde3b587711292 0x1dac4a485df1b31 0x121c536849d0b7e 0xd9c5c040318062) (w 0x21e441e8e6b09aa 0x177c6be87f71c6e 0x238431d8b67177a 0x1dc43b9894915fa)) (w 0x127421085bf0ed6 0x398c536856d097e 0xc42cb822d0c0e 0xfef)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725355524),(2,16980213949),(3,136904634491092),(4,113261375897747),(5,113261375938718),(7,117658617004118),(8,1042417452724886891449029165078),(9,18790940677),(11,25692736024507482068238342),(13,1531271707766530077),(14,562984042308763680),(15,1540282755446382617),(16,102770500975310554949681181),(17,10872832007),(22,10872832137),(23,122060220416146),(24,77077802704576618683867257),(25,13355991186),(27,8486488679886760657016),(28,17717067785),(29,1376393),(36,15089778950057228369924),(37,15906611389),(38,139102986395757),(39,1396185709312098329),(40,66524614721561),(41,1531271707766693965),(42,210015244476503),(46,13691617436),(52,14942214005766452543494),(53,8121049124),(54,202317388046415),(55,210015244632111),(56,10872938642),(57,11745378450),(58,13892862098),(62,1153061708111863998),(63,66526292648004),(68,202318529019949),(69,1319070),(70,193141617527008043445176549380),(71,1396182409099395094),(76,1270064574820999191),(79,1049465171914481850),(80,127242468005662085500534803),(85,9372081025208846450812),(86,128658296758419),(92,1243008891927830546),(96,116558702747794),(105,10256777031044749778962),(107,10604437650),(108,14362591383),(109,1585318747558830101),(110,1148556460089524446),(111,671102870636609592),(113,1540282755445858323),(117,999919527357005975),(118,65798368007487139863547262943834980356),(120,5172638445673010718048577922982074),(125,14351972229807048187922),(126,76472749431399451878441118),(137,76472601789873624123146395),(142,1441185969377509405),(144,15384854791045540691988),(146,112162871017627),(152,66499000599473590805627027),(156,12617996332616565383199),(158,567654461237064957555437951453100645679110),(160,16711852201),(163,970651380367532356241274830854),(164,8634076146023695597719),(171,233653469503535),(179,76170997605355808047456415),(180,1319068),(186,3947868974940936232982),(191,23019380823),(198,1315075283132653602),(199,68310876637341842926805155),(203,94569275629730),(205,170432825466915),(208,16711868585),(211,196819493969955),(214,10847144907794660253730),(215,64685353606605968733831218),(218,136903896236219),(219,95668787273890),(220,14228349077),(221,126455515504802),(224,1139541013624537234),(225,1071983720075550889),(228,1333096278779002897),(230,12416589961),(232,140204444442837),(234,9298212947829717827687),(237,9187523493234126168230),(238,27985092627),(245,1342130966160039973),(247,7010609527555859275949),(253,1058459173606678686),(256,129758010237125),(257,9371990951565420937362),(258,1058450378587398298),(261,15704342561),(264,1441211807900737568),(266,13578244842361549332517),(268,1914088669464338473),(270,76171108344370893684162716),(273,579423041849139321446207815826),(274,8080516169785152913555),(281,8523849831),(284,3022973),(285,25636626523),(287,8671014676765800259753),(288,562984042241654809),(294,8560329705973794521246),(296,7896008191153114611859),(298,117570913870297109673148422),(300,1333096279047479334),(304,11879694508),(305,11879694504),(306,14027440332),(311,42706621968369845023650999375186198690),(312,1022656043621925392297821782020),(318,175925887459369),(319,1044953869933224007),(320,972889682852724882),(322,9187325323305381281940),(324,170980970905638),(325,93700385060188855644651570),(347,544992183921819689),(352,69826169520169),(360,1607815856048619556),(366,1144051209248342203),(371,76473229078274965308424379),(378,14316384837780449132548),(379,309518259229370525263004221444),(382,307032101584110996091390001156),(387,128654538793125),(390,51510039263269477034498121527801724932),(401,210015244214303),(403,14094708658021329158175),(407,17047216314),(408,1121514519010992287),(409,112162736734356),(411,59379131383858),(412,999920078253473951),(413,15533946485850255704068),(423,572017632728301606),(424,71286544731605811105251309416549482563),(426,186922681606211),(430,1459212463857246274),(432,14228750533),(436,1468220762757849154),(437,1468229558850871362),(442,126458200178887),(447,46734747664434),(449,71939609680759268480106642),(451,5172638441743448329912429539868758),(452,954865384107442239),(456,1135043461243666541),(463,77682819021207543148404883),(465,118478825963314075041660934),(471,623992509561121388130422898809),(479,15385070990219155161156),(480,1712331),(484,1044953874631803016),(498,66527836340265),(502,6936818042713255731354),(503,1044953874698895496),(517,210022426263679),(527,118780282578426337146978322),(532,544982289659494420),(534,10256777045888559407122),(551,37782141875681603420045337),(552,8560325196877145948296),(570,623996740801490037130289569866),(571,1135035764394229884),(575,128658296529007),(585,138553297944788),(587,9298275971835080769596),(604,572013783364026447),(614,76774833298840820796080278),(626,69826371182633),(630,195724143591492),(638,14315164335341316472836),(640,139104060408012),(641,1747420847360221218),(656,11438035294467839049787),(659,238048294281241),(660,8633553659739457077307),(663,131407344664779),(665,8634076146023695310995),(666,68725315690521),(668,76473339803783100890841307),(679,195720251088973),(684,25233924137),(685,140754200207529),(686,195721459048525),(687,25502392365),(690,16913375466),(691,1724948482110431254),(704,107603733056670166991634468),(711,136901748433065),(716,112161730027669),(717,1148531167496462499),(719,1148544913472348346),(720,128658297020563),(722,210015244501023),(731,28991701042),(739,3080313),(744,75264229390606602075578504),(747,14056842370364165373977),(749,140754200223913),(754,15772115107),(755,1720492717882990702),(756,1153060608600137915),(758,1841996439535001634),(760,1139527815726907538),(769,995399983804268701),(770,927843789497942079),(773,927837191622869129),(782,170430141259801),(783,71939757254721205549359317),(784,14499438098204019703812),(785,3991973599833667554436032245523369743328788484),(786,14647012050793696116740),(787,14794586003383372529668),(788,14942159955973048942596),(789,1540278906820018201),(790,14794631044877875544068),(791,15089787958356128956422),(792,423386199232135218),(793,1715904446598553625),(794,178126521458757),(795,193521361756192),(796,3547457),(797,3514721),(799,7261375016048990735296176840638468),(800,3252489),(801,3318025),(802,20770769650273719131777556246398287876),(803,14315015698961427202052),(804,14499483139698522718212),(805,14610163604140780027908),(806,14794640053176776130566),(807,14942204997467551956996),(808,119860459299015),(809,14351918195407746891782),(810,579387977797812130688010534940),(811,1851555),(812,210564866211899),(813,124825059142337090847719446),(814,22817710085),(815,123313754401981196552126482),(816,28454830130),(818,3219733),(821,3252503),(824,3449113),(825,1144052860529082537),(826,3547417),(827,3186971),(828,3219739),(831,28253503538),(832,28723265586),(833,3514711),(834,3514715),(835,3547451),(837,1769938845497073698),(838,3252517),(840,9335043405377187455124),(842,3449129),(843,3481897),(844,3547433),(845,3186987),(846,53170762860096022305413001884616146948),(849,3383643),(850,25703464992),(852,3449143),(855,188574767890526),(856,3383611),(857,3416379),(858,8634112146777865699398),(859,3416411),(860,139104060407995),(861,10872832005),(867,21542715424),(868,27985068082),(869,3219787),(871,3219781),(872,3318085),(874,3187015),(876,122060219670551),(877,3318087),(879,2711877),(880,10441334570166161858626),(882,3023211),(883,10872832017),(885,25300672537),(886,119857640259674),(887,102265454215226),(889,423386199232045081),(890,9408956492909703970936),(891,1148547112294277307),(892,463904850439381017),(893,9371999958766017855634),(894,9298122885735727988798),(896,46734747664420),(897,47832715567129),(898,1053964373293908122),(900,126454710026342),(901,9408911462960945914015),(904,128653733281898),(907,208922914275453),(913,193520154107929),(914,136350314676344),(917,7261367588408755023014527445893124),(918,3449189),(919,1153060608667164877),(920,138555109081156),(921,66524614565913),(922,14647012060140618694660),(924,572013783833624614),(925,1121517267924459668),(927,3383659),(928,3416427),(930,3481963),(933,138549337931900),(937,486440442171621408),(938,116559105376340),(941,15238145629652159774844),(942,7220805236920506040623262741954566),(943,13135396890949443747880),(944,918837139931873428),(945,1071985919098699949),(946,270248416456818729),(947,136904701550776),(950,13893099706),(951,828760199246659732),(955,76473266012302106510975184),(956,119852807938071),(958,113262516822174),(959,28253855780),(964,1396148323836379174),(965,77077692010600827922899157),(971,1585407272540422176),(972,25300713531),(973,10872873109),(974,27985281092),(975,1071983720075567270),(976,14462675240287337824262),(978,309509492819902224035546710020),(980,1540282755446358047),(982,1486237360290619461),(984,423385099720196116),(986,11073953900),(988,69293230090486790414452452445915463686),(990,14227767353),(992,1376313),(994,139100771614868),(996,1148547113099509926),(998,846779546229661850),(999,195720317820963),(1000,12617973923),(1001,7896134307337186033684),(1003,1144036915395444882),(1005,1925283),(1007,1148547112294277310),(1009,139652943757487),(1011,9372081023008212631710),(1013,202317522362409),(1015,210015244501051),(1017,8634076146023695605907),(1019,77077655081082233680158841),(1021,1630362445917511754),(1023,109417158675082149861621834),(1025,15772475579),(1027,17181909161),(1029,1024068),(1031,170428262187030),(1033,120960574849171),(1035,981897980142665818),(1037,1148538315932745751),(1039,11476992165),(1041,209460992106537),(1043,68726724976681),(1045,1044962122310475815),(1101,103366039732281),(1102,544983389372350514),(1103,68726859595856),(1104,98417969004711),(1105,14462598659850004201478),(1106,1582191371073917402547305542893572),(1107,255039224581416696507137130500),(1108,136904701624535),(1109,210015244632123),(1110,1148538865957069002),(1111,1148547112361484495),(1112,139104127639708),(1113,3375225),(1114,3137657),(1115,23892107372),(1116,23892697253),(1117,3383607),(1118,170978219204633),(1119,1541626551262151142884897198227460),(1120,3547447),(1121,14351864145614343290884),(1122,196819762864166),(1123,8781708649255677542556),(1124,3449173),(1125,1139541013624758459),(1126,139103053766828),(1127,7859231812540200861843),(1128,15772475570),(1129,130307899932843),(1130,11437445230550160130089),(1131,11437373172956122202137),(1132,3481957),(1133,999920078253678739),(1134,1148548761293119647),(1135,186926976639058),(1136,3481959),(1137,2941239),(1138,4058747601066339483686),(1139,231452902572052),(1140,3088741),(1141,77077802691067469337682094),(1142,140754468577483),(1143,6862945469983722627130),(1144,76472675572351267673178267),(1145,195721459228708),(1146,8560329705973794463902),(1147,3121515),(1148,1630371791967707210),(1149,199018987479082),(1150,1071985917487964323),(1151,1148549312122773662),(1152,1342104578082299938),(1153,1121518367436087446),(1154,1144052859253981268),(1155,3383655),(1156,186922681647171),(1157,118211795796118),(1158,186923084324869),(1159,1540287703517159503),(1160,3252551),(1161,212949263430302813884499755014),(1162,1040455773166313638),(1163,27985068091),(1164,3137879),(1165,13209409044479287640143),(1166,7220837423361601242986404535992324),(1167,27649843256),(1168,544996034964029478),(1169,1148557009912447198),(1170,3088681),(1171,1148538315932745878),(1172,16711622793),(1173,3088743),(1174,66527836299334),(1175,3383679),(1176,572023680512278584),(1177,572023680042254392),(1178,136904768684201),(1179,3416405),(1180,2924885),(1181,118761685434439),(1182,175930249535529),(1183,125736255201705019729969202),(1184,210015244476478),(1185,495452589362921513),(1186,1121523864994226360),(1187,1396185707231723558),(1188,3416445),(1189,8389599292),(1190,71032472544650931736109241),(1191,25502392379),(1192,186922815889413),(1193,572016533485371440),(1194,139100973129882),(1195,227057674731582),(1196,23891779620),(1197,66527836332112),(1198,104466222637210),(1199,139103053717676),(1200,210015244378174),(1201,16711876777),(1202,1153061707239121071),(1203,3088705),(1204,28253823017),(1205,1153060607727730907),(1206,13356577745122995585098),(1207,170428262187046),(1208,136903627808937),(1209,3514649),(1210,3088665),(1211,127008492937429),(1212,3416421),(1213,18858582072),(1214,210030344265807),(1215,170431215001641),(1216,202317387923497),(1217,2891897),(1218,15385719593235207012426),(1219,986391685037899923),(1220,1071984270166999255),(1221,1153061707843354831),(1222,1153061707843297487),(1223,210015244443710),(1224,196821105041446),(1225,96723400612524579241836600),(1226,202326044966953),(1227,1715923140913831961),(1228,23624032288),(1229,138554169565252),(1230,1720444883556876367),(1231,9408974521052914499759),(1232,3113085),(1233,8191340770858446053538),(1234,11438116335071876055143),(1235,190221619224602),(1236,106397278542245781333016608),(1237,11438116350462085521433),(1238,25502392380),(1239,188421),(1240,3383639),(1241,3449175),(1242,481941790480973874),(1243,25636626526),(1244,25636626519),(1245,25569517662),(1246,25703719020),(1247,1071985919501590726),(1248,118761685532818),(1249,25636626542),(1250,66526158405700),(1251,210015244443707),(1252,945879890288464348213743673400),(1253,127008828022930),(1254,1053962722549948575),(1255,3407993),(1256,71032767724088454567911571),(1257,2924665),(1258,8781695141208057561246),(1259,626464763342033320286784798878),(1260,14832795845),(1261,9298086850340968144964),(1263,1144042956669296749),(1264,14228742341),(1265,57491281268285435705404506314727538692),(1266,3121273),(1267,8389599339),(1268,9408974515554752356565),(1269,93700237486280253547135032),(1270,207263646760980),(1271,209462670016532),(1272,25502392427),(1273,27985420395),(1274,1396185707433099302),(1275,1024121),(1276,8120729636),(1277,1071983720075411625),(1278,1261038683667218452),(1279,186926976655445),(1280,1540278906820091974),(1281,1441218405373280281),(1282,1261038683667218440),(1283,15906717853),(1284,8154438278809367494820),(1285,193520355377177),(1286,9150639005131887558712),(1287,175925618933791),(1288,72241951834150564043260051),(1289,1414200106009714714),(1290,1540278907021344790),(1291,101167016476733),(1292,1441185969377484837),(1293,544983389372465174),(1294,23891632196),(1295,4685968424769855832102),(1296,1071985916682657955),(1297,14351958748145626693636),(1298,1441211808303480877),(1299,15168233618),(1300,70730351792736860856664170),(1301,47832715436052),(1302,18740416464560582910197768),(1303,9408902456310104449197),(1304,572016533485207614),(1305,572015983461122086),(1306,210015244607575),(1307,113261375971486),(1308,25233924121),(1309,1053958869560975444),(1310,8191345281054807646380),(1311,10330361346455935025160),(1312,10331212626846233853972),(1313,128658296946850),(1314,4685959442312767201359),(1315,126458804224199),(1316,196819964190761),(1317,196819762864169),(1318,20871897182),(1319,8121057316),(1320,1441185969646010393),(1321,11806488197316097802265),(1322,210015244476475),(1323,13577641400147280494650),(1324,140754602934383),(1325,8781690634858308944030),(1326,1035941175671111782),(1327,66527701696548),(1328,1139532766214004938),(1329,1139531116543770772),(1330,186922815889428),(1331,140754200363177),(1332,1044949475913695303),(1333,210015244607582),(1334,16913350765),(1335,193520154107984),(1336,186922815889476),(1337,202317522370601),(1338,981901272838471763),(1339,990912328102273171),(1340,139653681111143),(1341,11946778787),(1342,1540282755446358041),(1343,972885280779018311),(1344,11437553313642279329817),(1345,23623090201),(1346,127008827916394),(1347,22884892697),(1348,51682885648409),(1349,27985420396),(1350,1333096278779019272),(1351,25502916733),(1352,8120942617),(1353,8523595801),(1354,972886380290646085),(1355,76776087542304000197845086),(1356,27716632626),(1357,66801195160903945496641682),(1358,196819964190755),(1359,1148548761561784510),(1360,1393943594006249017603099852902606791250067460),(1361,544982289659396116),(1362,3449191),(1363,1269911),(1364,3137847),(1365,1058450378654703779),(1366,69827109437531),(1367,70729171052474814881349786),(1368,136904768676024),(1369,1720444883825385566),(1370,589330793994154394047055610029),(1371,25301082206),(1372,195728707903685),(1373,1148547113099706558),(1374,6490571636381631336493312626442244),(1375,130306423496851),(1376,72241988714110318246510746),(1377,1720444883825385559),(1378,117110606168211),(1379,2892119),(1380,68726725165106),(1381,193521496465502),(1382,196819762864198),(1383,3121511),(1384,3416189),(1385,3121505),(1386,1144052860529082552),(1387,1153061708111864030),(1388,8389599288),(1389,8120844338),(1390,196819964190767),(1391,3137905),(1392,210563859578960),(1393,140754200363221),(1394,117661971939351),(1395,12987949040799339446304),(1396,8389599257),(1397,77078319217912082282799267),(1398,104466222637226),(1399,1851579),(1400,4058747618660606165062),(1401,14610172612439680614406),(1402,1144052859253768250),(1403,579413369298807706251911594146),(1404,1135033562417799270),(1405,837767947586076827),(1406,3481969),(1407,102266125508775),(1408,128657088421972),(1409,14967029911),(1410,136903627571369),(1411,71938096822548198619160739),(1412,1540282755446104089),(1413,3023169),(1414,986400480124199067),(1415,8670825501939333480623),(1416,3763473600043745951748),(1417,636378258548796863727747637435),(1418,1396146674166276143),(1419,69827377848414),(1420,3121495),(1421,1540300897656692806),(1422,1071985919434211494),(1423,856739739813442738857416294421),(1424,25636626463),(1425,1396176911138701359),(1426,140754602672223),(1427,1067481766225600674),(1428,9335110951675620638893),(1429,1004406083547447455),(1430,9372085529357491593378),(1431,1720501513976012894),(1432,96722551828105056888487968),(1433,569483248557709473859642834972),(1434,71032583247640517277892755),(1435,623988883263422019092392083603),(1436,1053937981793312933),(1437,128656686538949),(1438,2089303612203088261587729672962052),(1440,5172638445673047561988331200168056),(1441,188186834760201105790816354310),(1442,9408767322481753350302),(1443,109416420787296005668913194),(1444,24482445145825900224364548),(1445,208915598770235),(1446,1044957723593662600),(1447,8781713157803979694253),(1448,1396149973305196582),(1449,139652608213087),(1450,119861129764959),(1451,981902380738797652),(1452,1825610005947136739023415943413764),(1453,186922681647181),(1454,1153061707239186583),(1455,25703366706),(1456,3456766605433942619774236212266476973188055046),(1457,562164749229097569010649193682298346717188),(1458,255039224581524787845996347396),(1459,23623090193),(1460,140754200355029),(1461,69825297268795),(1462,163418362088262686699541282820),(1463,1396185707433099286),(1464,1396149973305073702),(1465,3137857),(1466,995415378645057725),(1467,4683302148164747874172463977097869418901323780),(1468,15121652085187000624538223610226065412),(1469,175925887311897),(1470,2679109),(1471,1441218405373280297),(1473,229254281846834),(1474,104466155413652),(1475,1044953875034456200),(1476,1153058409375523029),(1477,1121514519010205719),(1478,14351949740946371952644),(1479,136903963353236),(1480,1139547609620979860),(1481,128657827389637),(1482,1153060608599883932),(1483,24696963149),(1484,124258170134677),(1485,23623090205),(1486,231453036814386),(1487,92364815532055),(1488,1540282755446382614),(1489,1071986469458256035),(1490,231452902449202),(1491,9408893446363412684955),(1492,140754200355031),(1493,1071986469458731178),(1494,128656485163167),(1495,11585406543835483824178),(1496,1117021358972141679),(1497,1144031967324389459),(1498,1135020367473262716),(1499,3791242392715865111832347824879312316426928132),(1500,14499523693536048365572),(1501,1540300897388240918),(1502,1711506412301811814),(1503,56826586140753354236536873405254860804),(1504,1787985679868026917),(1505,68723503751193),(1506,999919527356784787),(1507,15384863813639971684378),(1508,1117005968963780728),(1509,927837192025522216),(1510,1035944471051493460),(1511,111234384588413132113502245),(1512,27985420347),(1513,572025876112670745),(1514,195721458720809),(1515,199018987479114),(1516,120960977551519),(1517,12765570287405265018909),(1518,138553901178904),(1519,93696436884974090198597657),(1520,23623090253),(1521,9150621002836731265192),(1522,13578199813512101249071),(1523,2892123),(1524,9482765994899462119626),(1525,1765458338164301890),(1526,1540282755446382662),(1527,1540340480276619349),(1528,1540282755446251587),(1529,6862990526324183097490),(1530,68726389440559),(1531,1139531116745236628),(1532,120960709206212),(1533,1004415978279518329),(1534,2892097),(1535,963886876879126587),(1536,127008828154002),(1537,1441185969377509401),(1538,1441185968840581145),(1539,11584834534455803854867),(1540,231455721316422),(1541,1153061708111732943),(1542,208915598377005),(1543,210015244607550),(1544,188022327492615),(1545,24696963089),(1546,113261375897751),(1547,1135033564296896598),(1548,69826169782340),(1549,8191345281054136459435),(1550,202867278143529),(1551,1148548761763045562),(1552,68726724976666),(1553,1715923141182242890),(1554,1558297154224300058),(1555,631425591512818687319546904644),(1556,8191322755908301471890),(1557,120960709206221),(1558,11806479187917081387033),(1559,175930249535513),(1560,1148544913472209071),(1561,153933305790472),(1562,1121518367436087494),(1563,188180185631299740482142339076),(1564,138553297895597),(1565,8191340768108593004690),(1566,8744810636617775857818),(1567,544996035299770424),(1568,127005539819666),(1569,855786745484386458),(1570,20871528498),(1571,1153060607593390277),(1572,767592345487607778782000594985),(1573,60480388128809),(1574,188022595969046),(1575,23623090207),(1576,199020128329770),(1577,113261375897624),(1578,4685936899572464238633),(1579,105015844126875),(1580,120960977592474),(1581,981901827359596693),(1582,1724175665335251888982071854546948),(1583,25636626511),(1584,28790472729),(1585,1540281106178916377),(1586,193520355352645),(1587,1148547112294113455),(1588,139654017310878),(1589,8781695141206178521257),(1590,9408686257138100986026),(1591,563009332888379442),(1592,186923084324884),(1593,1720444882751512638),(1594,8671010166567828152483),(1595,1540300897656692758),(1596,1720444883825385534),(1597,1116994970223042642),(1598,25502392349),(1599,140754602934335),(1600,188022595969094),(1601,10330568525233403404308),(1603,1044962122311262374),(1604,1117010369560658040),(1606,119860593516741),(1607,1720444884026613847),(1608,66527634686008),(1609,120960776315037),(1610,126045163792461872479911940),(1611,23891640325),(1612,93701049016884614824083494),(1614,140754468823260),(1615,227056533954630),(1616,1148547112495464623),(1617,13691756731),(1618,112162736898212),(1619,1121527164602957990),(1620,139100973129898),(1621,1044962122311393487),(1622,572007186294095922),(1623,3210102798083525328921),(1624,186922681393172),(1625,229256563884091),(1627,118208372924567),(1628,60480052224041),(1629,544983389372375096),(1630,68727597391928),(1631,33618507613224186711726868466582394584585681895430),(1632,1441220604396503085),(1633,1315107718994124837),(1634,68726859554886),(1635,122060220833999),(1636,1441249191698825241),(1637,9187518994584381718696),(1638,120960977461407),(1639,140754468823259),(1640,51509674140279809521464314950339133444),(1641,71939794188730202729169068),(1642,421970241644703555866608625085242981531652),(1644,927843789497942074),(1645,12618626906384996483154),(1646,9335119983615162040478),(1648,9408839380075791401135),(1649,10604437653),(1650,999917878961750165),(1651,636378258548796863727881904303),(1652,9408825884121323061434),(1653,77077839544019371282784442),(1654,76473229060259465408258235),(1655,999917328065085586),(1656,9335124487216131555484),(1657,9187518994583777738920),(1658,4686036004053235204121),(1659,1135028614817333420),(1660,32342566019256577125924886),(1661,8389599291),(1663,130306423758996),(1664,1067456477726613652),(1665,1153060604774555796),(1666,1117019716415799416),(1667,121510733455532),(1668,8781695141206715383966),(1669,1148545463832141990),(1670,255041340828965965948392701956),(1671,1724948480298278938),(1672,1116996073627648164),(1673,145655974592827369775372087065332959723524),(1674,139101912670395),(1675,631415313429530980201629188242),(1676,539799590273130441112164728978),(1677,1153061707843092655),(1679,136901815509155),(1680,175926021529625),(1681,140754468831445),(1682,8670969634171584471212),(1683,544985588395606036),(1684,1121499673255026852),(1685,1148549312122437783),(1686,69826169618494),(1687,121510263169170),(1688,1148556460089393342),(1689,200564724659903718100427653124),(1690,963883581633183830),(1691,8523364145386782736542),(1692,1724205376501026591808506092896260),(1693,12618608891986218565714),(1694,1144027566728003710),(1695,139652943036537),(1696,12064512921968861904900),(1697,1067481769782395051),(1698,1148544913002635438),(1699,8560244127685068505224),(1700,105014636109986),(1702,1053963273782206618),(1703,8389599268),(1704,12987768866575594233864),(1705,1153061708111864023),(1707,9187523510828929810600),(1708,1603410124566347844),(1709,15503605923),(1711,1558295504554115098),(1713,7822266261850337542290),(1714,196819762864175),(1715,1135035757280305188),(1716,1144050659156230239),(1717,8633932013240480686234),(1718,1144052858179518559),(1719,104466155413658),(1720,231455587131428),(1721,8670992119180412764308),(1722,963886880972759098),(1723,130857387475107),(1724,1603420021513486404),(1725,15503679651),(1727,139650460008511),(1728,130307833028780),(1729,13356478654934936109130),(1730,102265185853589),(1731,1053968768387268763),(1732,1396233546456793147),(1733,1062978719843868847),(1734,1720501515855061054),(1736,10872905879),(1737,1148544913472184495),(1738,1603421121025130564),(1739,12618536833298306154554),(1742,15771885714),(1743,8707921659766834151599),(1744,1144052860462088312),(1745,23623032863),(1746,4746633558828223189341617905713308),(1747,15772434591),(1748,117660226895895),(1749,121507981590685),(1750,14497276083),(1751,113262516879511),(1755,8707709976289488486569),(1758,1053944575909773375),(1759,1135009369202589759),(1760,1878053277254696983),(1761,175925887434769),(1762,23623090255),(1763,8670956106328527184019),(1764,1892515),(1766,14094366432287129591914),(1767,1486240109874995269),(1768,1139531116745236676),(1769,17046167611),(1771,990912328102264981),(1772,71335294326897292153823391),(1773,8781713157804248031390),(1774,210015244574779),(1776,25300926532),(1777,9408879933363896836265),(1778,15772475551),(1779,1657393389731930160),(1780,5172638445672604840130561298382916),(1781,9408974513905283326111),(1782,1613949),(1783,1400758030899306537),(1784,8634062631925674623125),(1785,9371999958213577736318),(1787,8634112146776456134715),(1788,8633923006041897058458),(1789,9371981919624604139580),(1791,8117553799512148492474),(1792,112162736603173),(1793,1058467972720025746),(1795,138550948364351),(1796,767586904288320802571554373688),(1798,954876382378442836),(1800,7343113789570314768062400013385794),(1801,70729097265498519908925594),(1803,67405768890801585246396594),(1804,1053954476615155858),(1806,120410819035293),(1807,572025879535648830),(1808,999919528095088794),(1809,139654620708927),(1811,999920078253432979),(1812,3137899),(1813,14094267337698205089876),(1814,1837514832556367938),(1815,138554371711188),(1816,118789948645294962523635716),(1817,68724980146226),(1818,9335110969269954240684),(1819,24025817095),(1820,1612349146651041871),(1821,2883601),(1823,195720318165069),(1824,175926021652497),(1827,119999095929426767482732582),(1828,9371999948316764438590),(1830,116559172567189),(1832,846779545692692634),(1834,196825936879654),(1836,68725315903547),(1837,208924122234904),(1838,9408794353975390855252),(1839,8458019846063391011268019555008516),(1840,139100771663935),(1841,140754468692181),(1842,1711506411228708950),(1843,7895963137011475988539),(1844,67103500542409780936261790),(1845,911232079728881003990379823173),(1846,10331230641245011771412),(1847,71939794188730202729177243),(1848,623992510151619887962097205395),(1849,77078319217912082685616315),(1850,1711506411228061782),(1852,67103500542409780936302778),(1854,9408974505107042615455),(1855,11438098344859400626217),(1857,77077655112609079869554862),(1858,14020453339808757170301),(1860,9371999958212369432684),(1861,209464347910182),(1862,6287846589754574801783710407507972),(1863,8781708649257691111597),(1864,131407344877727),(1865,140754601893951),(1866,56630687973383),(1867,202317522370607),(1869,193520354959385),(1871,10331140553856080347156),(1873,1153061707037761695),(1874,1035945569489346646),(1875,1612349146651091011),(1876,175925618925600),(1879,51682885672985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475784 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e45f98ca31689 0x2b403982750b76 0x266e1a9899a815b 0x1b7e31a86df0f59) (w 0x256c23a8c27080a 0x1fdc004800b0e22 0xc42b686071cc6 0x130c0e8842108ce)) (q (w 0x345424b4031898a 0x29dc3928b4505da 0x1cc223ac4c50986 0x28ac42e4497890e) (w 0x2c468285bb04e6 0x19bc3a0851e8fef 0x77c0b282b11906 0xca425f88771952))) (q (q (w 0x1c924eec1d10dea 0xf5465141f983f2 0x7e417582e308f2 0x27cc3a785ab0806) (w 0x9cc4ee88950aca 0x20ec2a286f50652 0x15bc21d80b11026 0x7e60e8888f1112)) (q (w 0x217425f8a2b10ed 0x2c43fb81f903a2 0x12fc43b88130876 0x7e601881d11076) (w 0x13540b0815b1691 0x27c43c2863b09a6 0x341c2438207112a 0x1f0c24e883b03f2)))) (q (q (q (w 0x1bd4116888f0fea 0x1a420adc1d10062 0x1404503856915f6 0x175c51182f482c3) (w 0x32415a86f302ea 0x14340cc81b3109a 0x20843fa87c30b2e 0x584056889510ee)) (q (w 0x37c46ff8377070a 0x353441d847510ba 0x131426184bf093a 0x744018888f0dea) (w 0x56c5c9835f06a6 0xc40ad8353092e 0x25d4641403183a2 0x314c15c81650b7e))) (q (q (w 0xac464140ad9a6a 0x23dc4d6415b82ca 0x42462141758a3a 0x23dc47c41f98656) (w 0x424241839713e2 0x3742b685951792 0xae60e888951b26 0x1e0c3a286df11f1)) (q (w 0x386217ac9f11016 0x1ae423d8813078e 0x279c5424377890e 0x39f42ca87f3176a) (w 0x16ec26f837701ba 0xe1613981d11b26 0x15bc0ab81e90a45 0x5ac0c686890d36))))) (q (q (q (q (w 0x29047368377149e 0x1dcc0de874112e6 0x81c688876b0ee2 0x89c05883970b92) (w 0x11ec15985431b02 0xc0c35c8bf914c6 0xe1413982c7090e 0x1c221bbc1d10062)) (q (w 0x34c21eaca290ff6 0x16641d283d50b36 0x10ec4098a6d03a2 0xe9623e847b072e) (w 0x3721eacc1b18d9 0xe9402d84758a5e 0x11ec2df876b0e82 0xddc0e88031070a))) (q (q (w 0x7be19481ee870b 0x7e41bb8075075d 0xe1468382ff03de 0x73c1f743a584e6) (w 0xccc13181cd0862 0x64c005822b194a 0x9cc17f81ef03e6 0xe9408588ce839b)) (q (w 0x341c24281f9039a 0x9cc1bb8565070a 0x226c6f085c8839b 0x1ae451e8543044e) (w 0xd4c1398031090e 0x73e0e6835f1946 0xd7c0e8847508f5 0x10cc3da833283f3)))) (q (q (q (w 0xd7c0e78a6d03f2 0x22220e6c031039a 0x19bc6bb87410ff6 0x2f240ad872507ea) (w 0x21dc05883970a5e 0x204c1ea8109078e 0x1ae45fc8a6308f6 0x9cc243847d0606)) (q (w 0x74441d888f0a8a 0x16ac20282f4839f 0x15bc0fcc9f30e9e 0x73c44a82b91112) (w 0x1514018842108ce 0x73e0e881cd111e 0x21dc0ad879d0cdd 0x20ec3488cc70162))) (q (q (w 0x121c23d8a3d1676 0x744447854504e6 0xd4c398835f06a6 0xc40e881cd039e) (w 0x1d042ef896c839b 0x73e4e78a6d1292 0x39b215cc3f50e09 0x1dcc3a089730a3a)) (q (w 0x17e42a185c30ed6 0x16ec2b682830566 0x204c07e89cb0c26 0x298c0588bf91cf2) (w 0x2e9c243847b072e 0xc4243847d01fa 0x39e469840fd839a 0x73401881d10507)))))) (q (q (q (q (q (w 0xe5c24142f581fa 0x18443b5814b130a 0x36942b6861b0b8e 0xbd424289e90b2a) (w 0xc44cf81cd1c3a 0x88a17ac1d101fa 0x41c4e585bb04ea 0x2e9c73442238906)) (q (w 0x734018837788fa 0x30ec1cb81ce870b 0x27a42b68e911422 0x121407e81cd0062) (w 0x58207ec2f5070a 0x121c23e847b175a 0x195c03841619be2 0x266a0e7c1071396))) (q (q (w 0xc40e6835f02c2 0x2c451540fd81fa 0x21dc14182f594c6 0x74442e883b12ee) (w 0x14741cb82228507 0x15b42ca87451792 0x12144f889e90f06 0x2254536899f0506)) (q (w 0x73442e888f05ea 0x3f443b883b1c3a 0x88e0e8803112ee 0x121c2a281f91129) (w 0x88c444856f06ee 0x223c018842108ce 0x7e60e881cd01fa 0xd4c1af81610e61)))) (q (q (q (w 0xc40e680fd03f2 0x2c4c2f4403183a2 0x3874458850081fb 0x298c07e8dd70752) (w 0x314a07ec031090e 0x1bd40b0cbb515d2 0x130c01881d118ce 0x1e7a0e6c0fd098a)) (q (w 0x2344053807302fa 0x162c26e84350876 0x13742c588eb0062 0x9d40c741f98062) (w 0x63e03981f109c2 0x16fc3b589491d09 0x2f8c0c786f5176a 0x1314261803103a2))) (q (q (w 0xf04523805d03e3 0x204c21d8dd70752 0x12fc01881f91c3a 0x7c20fcc1cd01fa) (w 0x89c26e8375158a 0x164c517861f0096 0x11cc68384c3097e 0x1f240f842238062)) (q (w 0x28dc00580090066 0x341c24282650446 0x131407e81cd03f2 0x43207ec0310986) (w 0x2f22086c07718ce 0x2b60e88109015a 0x4340568d9d1cd1 0x204c5fc843b0162))))) (q (q (q (q (w 0xc4457847d1c3a 0x164c06e40ad81fa 0x2bac140410d83a2 0x30ea0e6c0310dee) (w 0x2f220f8c0790756 0x37ac00441f982c2 0x2b3c27c42238dee 0x10c47008d4e8507)) (q (w 0x37ac0e68bc9176a 0xc40e88c670dee 0x2f8a0e6c487090a 0x28220c7c375031e) (w 0x64c0fa838b118e 0x1c41ba84e104ea 0x222a17acd070912 0x154c5de437789ea))) (q (q (w 0x60a1bbc37709ea 0x9d40fa82910396 0x2f8c038819509c2 0x23841bb4183871e) (w 0x16fc3b587711292 0x2254662888886ef 0x60a1bbc36306ee 0x15b41bb838b0862)) (q (w 0x9940c781f905ea 0x7440e6809f03e2 0x1e2c24384851a0e 0x60e01880fd015a) (w 0xc40c1845d1c05 0x1bdc59b418381fa 0x12c680418f98ce 0x396c4d5885e839b)))) (q (q (q (w 0x1da44a488bb0bc6 0x2f0c41d41f98ed6 0x7e42df885d112a 0x7e60ca8ac505da) (w 0xbd6132837517c5 0x7e417a85911569 0x10e422e818f039a 0x1e2c0c18277017a)) (q (w 0x2b46838485090e 0x2b601881d101fa 0x7c207ecb0d1c41 0xde428741838dee) (w 0x22bc666877d11ea 0x1e2c55d84dd0b16 0x319c111418f8062 0x14043ed81c083e3))) (q (q (w 0x1f6c0394223890e 0x88c6f4803105eb 0xd7c1a9803103a2 0x88e26284c3015a) (w 0x1404581311161 0x22e05e84870a02 0x40402e8abf169d 0x164c58180af08f2)) (q (w 0x88c13b80bd0012 0xc425f84c3098a 0xb12080c0ad06be 0x9d4149828f0322) (w 0x1445881c1017e 0x4c60e884870a02 0x2fcc149843308f9 0x9d42b58229044e))))))) (q (q (q (q (q (q (w 0x319c2c980731bb6 0xd7c098818300ee 0x276c5e442238062 0x60c1a981d11b3a) (w 0x88c018835f0262 0x22a098c0ad0202 0x22e00684870672 0x4320c1cabf0ad5)) (q (w 0x4c401881010116 0x341a086c0ad06be 0x2459a8591156a 0x11440fc803a8447) (w 0x11f4057842f01aa 0x88c03c810701fa 0x7c404f8183021a 0x4c413b80bd0116))) (q (q (w 0x2b41af8101031e 0x184a018c03103a2 0xae4241408b8656 0x35663086c4815b) (w 0x1ec55d84dd11e9 0x53c30940fd80ee 0x4361ac8b428203 0x2e82098c51518d5)) (q (w 0x1f0c37f87370e56 0x2bc41b283671042 0x31020c1c56f081a 0x183c30d89550216) (w 0x63e2cb832904e6 0x33c15187cf0005 0x74615982690622 0x79c2b983e10a45)))) (q (q (q (w 0x111c2258a2306d6 0x1da44d8876b0e82 0x1b3436981d10daa 0x28746328bf106ba) (w 0x1dac4bc84f10a8a 0x18ec3b489b11176 0x1f843d785bf0ee6 0x127425f886310a6)) (q (w 0x3345a441f18062 0x21045a189810316 0x28742a783590262 0x7e6116806b0a8a) (w 0x7e4111c7990b7d 0x2bf44bc85971736 0x25443b9863b0ee2 0x1034608876b126e))) (q (q (w 0x26c45d08bed06c6 0x18ec5b385bf0ed2 0x7c42df849d0ee6 0x1f3c00b42b9831e) (w 0x1b241518a191686 0xacc134831103ba 0x1ac2a7835912f2 0x1dac4bc8d590a8a)) (q (w 0x1dd431c87691176 0x21545cd87e50b7e 0x18ec5b381f10572 0x12fc24e85bf0ee6) (w 0x103466d4017831e 0x26c400b886910ea 0x12fc24e85bf0ed2 0x2d0c42640178062))))) (q (q (q (q (w 0x2e6c2748131019e 0xd8c63283591742 0xcdc341863b0e52 0x9a43408a990c62) (w 0x7c620688210fea 0x13a42738b9b0219 0x12740f8410d8a9e 0x151443588770b2e)) (q (w 0x12fc0c7885d111e 0x17b200bc031002e 0x16b43e786d304b6 0x15bc4628e6b14e6) (w 0x219c2a2806b143a 0x2bf43b5897910d2 0x63e2df877111c2 0x1f142d081030181))) (q (q (w 0xae6194803112aa 0x222c19cc91b0e55 0xdde00b89f30572 0xddc48b833910b1) (w 0x1ac50e818506b2 0x2d9c3b888e112f2 0x254420687730c76 0x63c5d0876b126e)) (q (w 0x16fc3b489b1093a 0xae219cc0170062 0x62452742b9830a 0x33c3118b3d0aae) (w 0x2d6c0c4c36501a2 0xce44438b9b1236 0x25445f68ba11822 0x24dc116818f081a)))) (q (q (q (w 0x26c43b888e10ed6 0x1dcc31d8b670ed2 0xc424e80170b7e 0xda412d8d408673) (w 0x15141ac84050b5a 0x2e6c566895b172e 0x218c43a8ea51ab2 0x2d9c19c88730f66)) (q (w 0x25e457e88e10c76 0x16fc3b587710ee6 0x12fc00b8031093a 0xacc5b28cd08673) (w 0x10a21bbc4190b6a 0x244405c836b17e2 0x2fb44518af30cca 0x33c0688a7d1822))) (q (q (w 0x16fc3b489b1088e 0xae444a4379881a 0x25e42a289f109d2 0x223c01b81831292) (w 0xc425f887710d6 0x5c19c849d1112 0x34844038842802f 0x4443686c10c2a)) (q (w 0x20c457287bd17fe 0x218c2cb83110a22 0x6d400384bf10a6 0xae601880170307) (w 0x1d6a19ccb491301 0x26c43c18d971696 0x29b4274872911b2 0xe040ec8615030a)))))) (q (q (q (q (q (w 0xb0c53381b30262 0x165c0da849d12c6 0x5c01880070a22 0x2a2441741b3897e) (w 0xce20eccd7510aa 0x86412e8a0f023a 0x1e8c3ea86c10ea2 0x1bcc5ce8661105a)) (q (w 0x1514206831104d2 0x1cb431d810c8433 0x300436086c50122 0x151418788f51a42) (w 0x1f041168218821b 0x18544a48e748433 0x4346908d1b0d7e 0x1f9442288330622))) (q (q (w 0x6cc0ec82191022 0x6d415c849d0a22 0x1c25f84c3098a 0x14a2086c0170062) (w 0x43443a885b081a 0x5c0da84bf093a 0x399200bc2b90062 0x1da44a489b117da)) (q (w 0x2794732410d8ed6 0x2e6c6d186448367 0xd645a188f283b3 0x7446328e2c8433) (w 0x22ec3b5897909ce 0x105c22587730c76 0x7463b489b1088a 0x12740e885430a71)))) (q (q (q (w 0x218c3f087af09ba 0xae60188853097e 0x1f4673859318ce 0xacc5a84339802e) (w 0x1f240cc83858622 0x33c424682b8874b 0xe941b18339048e 0x164c2df87691176)) (q (w 0x5c633885309ba 0x9dc1c142b98062 0x12745f683630b76 0x13742c984c50986) (w 0xce600b87691362 0x16cc50782ef1691 0x1ddc12e8b7f0a86 0x142428a837d108a))) (q (q (w 0xc445a881990f92 0x1dc457e84dd0566 0x1dd431c87691176 0x2e6c25f87e50f66) (w 0x1f4673833910aa 0x164c633822d093a 0x1dcc31d8017097e 0xce43048cce8673)) (q (w 0xae62df82b9002e 0x378c0cc8b711099 0x111418883630f92 0x26c445d887709ba) (w 0x14e45a489948673 0x9f41578a0f05de 0xdf63fa87c304ba 0xe0e26e8515047d))))) (q (q (q (q (w 0x8b41be8ce7199d 0xdf6633885d0b26 0x2e6c1be83831099 0xce438d874d0d7a) (w 0x319c42e84dd093a 0x21ac25f8877081a 0xae615c80170062 0x25244368b4b10a5)) (q (w 0x178219cc76b021a 0x103422282f31632 0x21dc435885d112a 0x150c1b183390b7e) (w 0x1f41258d8b0f92 0x319c24e82b90c36 0x5c26e8031097e 0x15e420b830c8573))) (q (q (w 0x34459e8c9f088a 0x2d4415281a9019e 0x17243b488bb1362 0x1ebc18882b304d2) (w 0x214c19cc7e1101a 0x1274431886706fb 0xc415c8037045a 0xe0e00b8c67097e)) (q (w 0x34459e826b1139 0x111422382b3019e 0x35d43d5885910aa 0x28646328c36874b) (w 0x264a1d7c4e909ce 0x333c27a83af19ce 0x25fc5a88b9b0352 0x21cc3d982b30622)))) (q (q (q (w 0x23843b5897917da 0x1dd431c88bb0ee2 0x1dcc31d8b67074a 0xdc2df87691362) (w 0x12fc116801718ce 0x30fa1e3c031093a 0x150c1bc840507d2 0xacc6678ce70a72)) (q (w 0x12745cd8593045a 0x3a342df87730c76 0x22ec3b5893712a2 0x1dcc31d8b67074a) (w 0xdc2df87691362 0x12fc116801718ce 0xde60158031093a 0x339c29c8543075d))) (q (q (w 0x25fc5a881a9199e 0x1ecc5cd82b30622 0x25e42c9837910e6 0x1dd431c88bb0ed6) (w 0x1dcc31d8b67074a 0xdc2df87691362 0x12fc116801718ce 0xe0c1e38031093a)) (q (w 0x127469d43798572 0xe9420689511d1a 0x5c633803716ce 0xc424e84bf045a) (w 0x155c45f43d58056 0x2e5c48e83af068e 0x25fc3c481a909e6 0x2e6c159831104d2)))))))) (q (q (q (q (q (q (q (w 0xac1ea88730f66 0x24dc4bc8091078e 0x22ec3b88afd0ed6 0x2d9c1d287750c72) (w 0x1da44d887730c76 0x5c63380370b7e 0xc424e84bf045a 0xe0c1bc84e100e6)) (q (w 0x218a1bcc0170572 0x764606437d86fa 0x368c2698c651692 0x254442f8b9b14e2) (w 0x25445b3830d03b3 0xac732836706ca 0x24dc4a488bb0c76 0x1dac3b48773021a))) (q (q (w 0x8b457c837d0b7e 0x319c15c803706f2 0xc424e84bf002e 0x246c0c48ba0821b) (w 0x2fb4206877111c2 0xae62df87691362 0x1314261851111e9 0xde6018800709ba)) (q (w 0xdf626e8513047d 0x60e01881830219 0x12fc42f83110df9 0xde403e861518ce) (w 0x434018800706fa 0x14441264383802e 0x1c7c6e281d8875f 0x1bfc4d989371292)))) (q (q (q (w 0x21541d7836317da 0x33ca0ecc7dd1012 0x134c1a9840317de 0x23244d9863b14e2) (w 0xdf44a787810f0a 0x60c0ec8031000e 0x13741bc807d0c2a 0x5c633810d000e)) (q (w 0x12fc26184c5045a 0xebe1c18031093a 0x21141e3c2f31045 0xe0c0ec83af1cca) (w 0x131426184bf093a 0x185426e8c67045a 0x1c1be837900fa 0x60c00b810d0062))) (q (q (w 0x14545a18bca802f 0x1ac2a78a1d17e2 0x4365d080cf1a12 0x16b4202825b197d) (w 0x15142a7895b14e6 0x1b9c011810d0ada 0x28dc01987c90e22 0x1dac4bc80090016)) (q (w 0x2e6c45d877115fa 0x2e8406887730c76 0xacc2e187691362 0x34d40188e0d093a) (w 0x43626284c3097e 0x1bd20c1c515071d 0x13da086c017021a 0x10345ad81890af6))))) (q (q (q (q (w 0x1dc4470876b126e 0xd9406888a70b7e 0x135408d80cf06ce 0x18ec5328ba117da) (w 0x1da43b989371362 0x1aec01185bf0ed6 0x383400580090dce 0x1bd40868a5d0062)) (q (w 0x5c25f8d35093a 0x314a086c4c50986 0x34d4206849d0de6 0x6d466c8e0d097e) (w 0x5c26284c30062 0x2eac4344017821a 0x1b22086c5430a8a 0xa9408681d10882))) (q (q (w 0x17043b587691176 0xacc13487e10f5e 0x22ec6e082a4821b 0x170c086876b0ed2) (w 0x21ac42982690566 0xc3c2cb8d930062 0x43600b8c31048e 0x62667885eb1c4d)) (q (w 0x216a0ecc4dd0a76 0x1dac4bc8cbb03f2 0x1034608877115fa 0x2e843b9863b1736) (w 0x1da44d88bed06c6 0xd8c3e482b30b86 0x18ec4a88bed16ce 0x1da43b989371362)))) (q (q (q (w 0x165c15985c30ed6 0x9a4206863083f3 0x7c21bccd9310ba 0xd8c3e4888f0a8a) (w 0x364c0fc885d06f2 0x5c618824b0b2e 0xbbc32441f1821a 0x8542ab8a4e83f3)) (q (w 0x1dac49b8b5b0c92 0x1dd431c877115fa 0xbbc19e42158b86 0xde6720808d0c92) (w 0xbbc19e82090591 0x390410a88a28593 0x18e44a88c110042 0x1da43ba89371362))) (q (q (w 0x103415985c30ed6 0xde210ac4a70956 0x8b410a43838042 0x2d6c1c143af861e) (w 0x1dac3ba89370c72 0xebc63d4383881a 0x364c086840d03e2 0x21aa086c0171862)) (q (w 0xddc5df41f1831e 0x7c21bbc36506ce 0xebe086803118ce 0x36221eac3c11a8d) (w 0x10f42df87691176 0xc443583af10a6 0x22ec753830c875f 0x17243b8876911c2)))))) (q (q (q (q (q (w 0x5c309430d8566 0x32a220bc32907df 0x92619484170492 0x16fc3b5891710b1) (w 0x22ec1bb4417881a 0x24dc4a887691362 0x238456688c50ed6 0x1dc457e856f1826)) (q (w 0x15145e744198b7e 0x10a6034868f00d6 0x15bc60984190956 0x246c6088afd045a) (w 0x23843b489b1082e 0x92401b85bf0ee2 0x1034018843d021a 0x2e6c15c4419875e))) (q (q (w 0x25443b9863b045a 0x26c4608876b126e 0xae640e840d0ed2 0x254415983110705) (w 0x12ac451876b126e 0x207442d8b5b0572 0x8b420b891b0832 0x1dc4470876b126e)) (q (w 0x16fc3b489b11822 0xebc2068249006e 0xae60868031087a 0xe0e42c861d106d) (w 0x10662df87691176 0x22ec2228e8d0749 0x30443b5893712a2 0x10342df87691362)))) (q (q (q (w 0x10f408683af006e 0xd421d2c22d0062 0x9ac64a8b3d06b2 0xacc0d781dd06a3) (w 0x2544206843d16b6 0xc4410a41af926e 0x2bcc37481af042b 0xe9425584a70c5e)) (q (w 0x26c4608876b0ee6 0x106420685bf0ed2 0x92401b82b90a36 0xc421e810d075e) (w 0x18ec71d8467045a 0x92401b85bf0ee6 0xae6018843d021a 0x1da44a487170eb5))) (q (q (w 0x12ac3d443a58ed6 0x10be4d68890875f 0x221a239c3291a61 0x11e6445847593e2) (w 0xae4239c01708e5 0x85c1098a4e890b 0x24dc4a8801b0c8e 0x214a00dc5bf0ed6)) (q (w 0x1da2109c86d19f6 0x27dc21e85bf0eb6 0x121624280310572 0xb221d2c3a50b7d) (w 0x2cf450042c98132 0x26cc19d83af15e6 0x31bc3c0826d04d6 0x1fd43e1839113e2))))) (q (q (q (q (w 0x2254447840d1042 0xdc4358c670913 0xae408684851112 0x4361168031087a) (w 0x191a15cc24908e5 0x3a413882cd05e2 0xd645a887050f9e 0x22ec31c8a1906b6)) (q (w 0x1ac64889790d66 0x1dac3b487750a8a 0xc3c15982690b86 0x20443d9807b1862) (w 0x21d401888630fca 0xf64708427190aa 0x1b8c7528d8312b6 0x77436484110c4a))) (q (q (w 0x1ecc2338269153a 0x1d044bc8ea50fca 0x16fc3b888e10ed6 0x21cc43a803110c6) (w 0x43400b885504e2 0xdc449342718572 0x1ec00b84118292 0x206a239c2710572)) (q (w 0x22ec56682a506c6 0x17243b8876911c2 0x214c18882690566 0x33ba242c03110ce) (w 0x2b341b189270a66 0x238403b807b10b2 0xe5c5eb44978ee2 0x12fe566836313ae)))) (q (q (q (w 0x5b4202835916b1 0x32442a78bd70546 0xacc0ee806b12b6 0x25e43dd87ed04d2) (w 0x1da445d876b0e82 0x15b418884bf0987 0x1dac3a0807708ce 0x121424b877111c2)) (q (w 0xbc409044c5802e 0x189432380ed02c6 0x5b41ac8423171a 0x15cc36482a31432) (w 0x7740358c910a9e 0x1fb426182690566 0x1dac4bc87bb1032 0x1dd431c87691176))) (q (q (w 0x3b42b784be81db 0x125c2628a9f061e 0x1214116807708ce 0x23843b58741002e) (w 0xae413884730ee2 0x6446c340ed8b7e 0x82c1a1825303ae 0x249c22a87050702)) (q (w 0xa8c15281990186 0x1dd442588bb0c72 0x16fc18882b70ed2 0x216c44382b304d2) (w 0x11cc04f807b01da 0x3b615c8271002e 0x183412381d905e9 0x3b42c98c310243))))))) (q (q (q (q (q (q (w 0x1ec1ba41d9802e 0x28645e0864a84e3 0x4542738a4f06b6 0x7ec6ed8cf10a86) (w 0x1ecc03b807b09c2 0x7ee18882b31022 0x183412381891b15 0x2fa20c4c5930c26)) (q (w 0x11941c542f58a56 0x367c1c5c9e10782 0x32840c4860d05ea 0xa8c0fd807304e2) (w 0xc4413487691176 0x25e43ba86390566 0x215443985bf0ed6 0xc40ec809f10c6))) (q (q (w 0xae4076810d0b26 0x23342c041fb802e 0xe040eb8185032a 0x30c493845506f6) (w 0x210c4bc88bb054a 0x171c15b876b0ed2 0x219c42982690566 0x1402138c031013e)) (q (w 0xe040eb8195119a 0xd4502882e83af 0x75c22a83950186 0xd8c27c81a31082) (w 0xa4a1bdc859013e 0x2f8c2f788cd032a 0x249c054879b08fa 0xf041d489e106f6)))) (q (q (q (w 0x6242dc82f51b3e 0x23844b987db00e6 0x16fc15987710ee6 0x92c121860d0062) (w 0x164c0ec81fb153e 0xdee00b82b901da 0x75c4248733106d 0xa94061892708aa)) (q (w 0x109a1c0c2b304d2 0x1dbc06380b11a1a 0x75c2bc82c5105a 0x249c22a836309ea) (w 0x2d4415280c3135e 0x2332232c26912fe 0x11ce00285011b6e 0x1dac49b8e4108c9))) (q (q (w 0x1da445d877111c2 0xacc2df87750c72 0x16fc3b488bb0702 0x367c1d48017013e) (w 0x1cc0c485b905ea 0x90c138860d0fb6 0x7ec54f830f0496 0xae4076859303b2)) (q (w 0x3c2076c37b002e 0x43407681b3133e 0x372078c0170572 0x5c078859301da) (w 0x3c603d841081db 0x230415181a90f71 0x1cdc39e82b112f2 0x249c1b18acd1076))))) (q (q (q (q (w 0x22242b78c4b0292 0x1fd403d854501e2 0xc44134803110d6 0x43443b885d111e) (w 0x3c60768249002e 0x4862c98121153d 0x75c42688bd1cfd 0x62417a853d0752)) (q (w 0x183441d87db0e4a 0x2a7c12382430496 0x3c4090809f0b26 0x43443b885d0622) (w 0x766124801701da 0x222473f81a30511 0x5941588a2c83f7 0x27841ca80351076))) (q (q (w 0x115406180eb0782 0x48404f803103b2 0x2174134831101e2 0x3b408688770492) (w 0xbd423941d9802e 0xea44f0818917c6 0x7644eb8cef0782 0x92401880770242)) (q (w 0x91c12180170c1a 0x21dc0788593153e 0x372076c10d01da 0x3b400b8d31049e) (w 0x26cc315882e81db 0x215442f87170f02 0x76c37e40f19aea 0xd8c07885111842)))) (q (q (q (w 0x1c1407485110a1a 0x248c5368243061e 0x5c618824b036a 0xc407680070b2e) (w 0x144407e40f180f6 0xc4076800701e2 0x22a400340f1802e 0x3b400b80f10062)) (q (w 0x3c6084895481db 0xd4c5e584030305 0x151464883e5187e 0x2c30582b30e22) (w 0x16542b68bc911fe 0x1fcc07680f101fb 0x43600b86130b2a 0x1f14058815b1061))) (q (q (w 0x1ac3b9818512e6 0x21ac43188690b7e 0x137c0d88c868243 0x60c1c589a28307) (w 0xc428a8d0906de 0x34420c1c0ed002e 0xc0c139806b030a 0x76650c84e88313)) (q (w 0x2dfc5ad82fd0aae 0x212c159840d0042 0x6243df881d10ea 0x24dc4bc82c70bba) (w 0x16fc3ba86390ed6 0x60c018830f0242 0x3442090c10d0656 0x2bbc68284df044a)))))) (q (q (q (q (q (w 0x60c09082730606 0x3f2090c10d0656 0x4842ca80fd8012 0x436086832b01da) (w 0x1f92090c57312b5 0x60e01580271436 0xa9421f844103a1 0x15143b48a991176)) (q (w 0xc4413482b30b82 0x1f84431885310d2 0xacc44e41898f5e 0x74669a8cd904d2) (w 0x3b400b859f0e16 0x1eb40b7852283b7 0x18bc34686e9031a 0x1014106825715e6))) (q (q (w 0x304c0c185ad14e6 0x15140358c9112b6 0x1dc457e876b0e82 0x119c0ed856d0b86) (w 0x5c2cf81d10266 0xa2a0e8c2b301da 0x9a42e187691176 0x74442d82b30622)) (q (w 0x626018810d0312 0x32220e8c4a717d9 0x436018810d0312 0xac0138a150fc9) (w 0x2d6c49c854e8313 0x90e08e837883b7 0x79453986e511f5 0x232123c5450aea)))) (q (q (q (w 0x25442d685ab00a6 0x37c3e240539826 0xacc206806b030a 0x37e0868031031e) (w 0x63e12d854b0b59 0x9262ce808b1a69 0x2f3c1b486db0d1d 0x35642a2806b06b2)) (q (w 0x238412483d7159a 0x1dac3b8897915fa 0x37c43188730b7e 0x43401880ed002e) (w 0x19c253833881bf 0x219c429856f061a 0x19e3d7880d0fc2 0x23141d781ab0851))) (q (q (w 0x1da44d888e11236 0x2bf42b78c13081a 0x105c124c5bf0ee2 0x1ee2033c0670306) (w 0x1dc44bc88e1153a 0xc442df82b70ed6 0x2154752887304d2 0x37c03387e510c6)) (q (w 0xd42033c10d0062 0x1efc36481dd16b6 0x1034443881d0fe2 0x228c57986cb126e) (w 0x1fc4233857b01bf 0x1dac3b98887103a 0x170c3b489b1075e 0x7760188869081a))))) (q (q (q (q (w 0x1dac40e87f101bd 0x1da44d883af0ee6 0x119c0ee8add081a 0x170c3b888e1110e) (w 0x74206fc03110d2 0x26c406f81d186ce 0xacc44385c30ed2 0xc4033886910ea)) (q (w 0x22c5e44067821a 0x27fc3e240df8b3a 0x21ac2a284e9030a 0x21dc4bc89370062) (w 0x19220eec031006e 0x2d2445185ab0a92 0x92e2b7818f1aca 0x358c6688b391cc1))) (q (q (w 0x2cf408a809104da 0x359454e8ea70496 0xc0c139856f159a 0x1d3c1d78a4b109a) (w 0x77435386ff0e6e 0x223c41087f50f86 0x21dc435840d1112 0xc401b80df07ae)) (q (w 0x5c076810d00ce 0x776158883a821b 0x1a72033c067021a 0x3a8c07e410d823a) (w 0x5c306898b01da 0xe9407ec0670c36 0x1952125c0670062 0xbec17c855d02ae)))) (q (q (q (w 0x924448842f1b46 0x11e40c1840d1236 0x25244bc8a6d03e2 0x26c43b888e10ed6) (w 0x16fc3b9863b0ed2 0x7c601880670496 0x25240f88e7510e9 0x7c603385bf0ed6)) (q (w 0xa9446b80cf0171 0x18b43258667192a 0x10345ad855f06b2 0x84124c949126e) (w 0x95e08487048497 0x22544a483910bbd 0x2540f38b6c8513 0xb341658ba5022e))) (q (q (w 0x1fd43e1861d04d2 0x23243588a6510ee 0xbcc4a787810ef6 0x34c418780fd10ba) (w 0x1a9c44a888f10d6 0x19c0f888770512 0x23e207ec0170062 0x1d1453886e30f5a)) (q (w 0x1e043c188c90676 0x1f0c24489f10b0a 0x223c44a840d0fea 0x1bfc44481d108ce) (w 0x21ac03388770512 0x19e01880fd03e2 0xeac63a8e8f04dd 0x1374195860d14b6))))))))) (q (q (q (q (q (q (q (q (w 0x39ba07ecabb0b16 0xeac45684830bd6 0x22c309860d1c1a 0x7c600b80ed0062) (w 0x236c1cf89d105cd 0x42410285e900e2 0x164472e8e0d04df 0x3b400b803103e2)) (q (w 0x17ac0fb853c83e3 0xa261d588ad1c6a 0xa2e04580fd14ba 0xbf42fc82071199) (w 0x84046833d19ba 0x74415983af0dce 0x3b42cd800916b6 0x26c420685dd058e))) (q (q (w 0x5c676830f12a2 0x184c306828b0512 0x1dd431c87690306 0x3b42df876b126e) (w 0x5c045806703e2 0x38d41cf8dc68117 0xa2e084820500e2 0x397c27b42b794ba)) (q (w 0x2c0e883af0dce 0x24dc4a8840d0012 0xadc14582b99d4e 0x5c07680fd0c22) (w 0xcac15c8a5c8517 0x1da447089b10516 0x3f42df876b0ee2 0x15b40f8801701da)))) (q (q (q (w 0x22e033808b0b22 0x3f63ef826f1a69 0x7c62c882890c19 0x22c69a832b01f9) (w 0x19c076801703e2 0x3b43ef81608117 0x22c00b806702ce 0x8c35d824881fb)) (q (w 0x2a8c004800b0dce 0x843b488bb081a 0xacc18787750c72 0x171c3b5893714e2) (w 0xcac5da80311cba 0x3f607e808b01da 0x3f40b0c59101b9 0x3f60458067002e))) (q (q (w 0x23f4241810b001d 0x3f41c385910756 0x19c07680170116 0x2f24195826e801f) (w 0x42c392408b83e2 0x16441d588fd0906 0x5c007808b1682 0x6ba007c06701da)) (q (w 0xc644518af30d96 0x8545f640fd8622 0x2d4418681ab09e6 0x254445d877301fa) (w 0x26c40e8876b126e 0x59e15985bf0ed2 0x3c1968de500cd 0x71a0d7c3ef01da))))) (q (q (q (q (w 0xe2c24142158346 0x5c0768c57013e 0x6bc1ba8031001e 0xd9c18641af87de) (w 0x1f84429886709ea 0x162c2b687af101a 0xc42df877111c2 0x229c1368cd48493)) (q (w 0x74475384f701fa 0x1dcc3b5880910b2 0xebc45d877111c2 0x10342df87691362) (w 0x39040b3841881fb 0x1dd431c82b30622 0x10343b489b1075e 0x1dac49b895101fa))) (q (q (w 0x15b428d84670b7e 0xc400782490306 0x3f603381af0b16 0x30ea0b3cdd91199) (w 0x59c5ec418387aa 0xe2c6678da705ea 0xc46f2809f06ea 0x19c00780ed1a6a)) (q (w 0x307a07ec0fd002e 0x3c07e81678b22 0x6da07ec01700ce 0x92c538417b82f6) (w 0x2a8c49b88bb0c72 0xacc3b587690eea 0x1f74404885f0b8e 0x3720d7c40d0f56)))) (q (q (q (w 0x3f403380170b16 0x194c00d89ac8493 0xd6c0e881af0632 0x1da403f89491362) (w 0x33642e381330ed6 0x6e3ee880910be 0x33c33c82c9176d 0xa940d581a91146)) (q (w 0xc443c48e410042 0x6240e883af04d2 0x22ec4d8863912a2 0x1da43ba89370d66) (w 0xacc20685c30ed6 0x6cc57c82130036 0x862bd8adc8037 0x3b423382490035))) (q (q (w 0x58401880fd001e 0x6e033801701fa 0x1fe26e8da71791 0xc400d803701da) (w 0x3c0b38067001e 0xba007c01700ce 0x95c614401b8b36 0x3c07680170fe6)) (q (w 0x6c555802e806f 0x38d40fb8305130e 0x19e0048c288037 0x249c0838505144d) (w 0xdc03381490e0a 0x3c54f80170b3a 0x2b449340fd81da 0x3f4083c14f0296)))))) (q (q (q (q (q (w 0x5c00780ed00ce 0x3f46f2806681fb 0x52600b80ed001e 0x21620b0c4f510cd) (w 0x2f140174189925a 0x6be6d387db0a62 0x3c54f80ed00ce 0x228a0d9c0fd002e)) (q (w 0x15e437582530486 0x9c441882691646 0x1f84429886702c2 0xd8c1878133101a) (w 0x1da445d877111c2 0x25cc00987750c72 0xacc01885c70ee6 0x3f400d8149124e))) (q (q (w 0x3b403381b3029e 0xa8a0b0c00f002e 0x202442c85791a1a 0x33241c041d18b6a) (w 0x122c187809f106e 0xacc66688cd0ac6 0x6cc07e801b0292 0x5c076800f00ce)) (q (w 0x1dd431c87691176 0x90e2bc8d0c8427 0x1dc447084f91c76 0x1da445d81d10426) (w 0x369c6b980b11546 0x5840a5830f06c6 0x23342b18ba30376 0x4cc15989730026)))) (q (q (q (w 0x171c3b9863b199a 0x3f400d8149124e 0x3b403381b3029e 0x84a0b0c00f002e) (w 0x6ec0b0818909ea 0x23342b183631746 0x171c3b888e1199a 0x3f400d8149124e)) (q (w 0x3b403381b3029e 0x3f40d7800f002e 0x5c00780ed00ce 0x53c6b98da68037) (w 0xea424d812d0296 0xc40a5847d0906 0x19c07e801b1a62 0x6e007801701da))) (q (q (w 0x236c466848b0ec1 0x3f606b8aa719c6 0xdcc49380790b3e 0x52600780170036) (w 0xdb40b0c5a119dd 0x6c03c800f002e 0xcb454f41498292 0x1e4076814919d6)) (q (w 0x52600d800f002e 0x5c0a481f102cd 0x1db454f41498036 0x39c403a418999d6) (w 0x35dc0d9c0170062 0x52400d83730b2a 0xff406e41d1801e 0x3760a4801b002e))))) (q (q (q (q (w 0x74400d807902c1 0x39cc007801701ba 0x6240a4801b0062 0x6e00b800f0036) (w 0x3761b982571791 0x22c06e836d01bd 0x3f419580f08117 0x3b400b808b124e)) (q (w 0x33ba045c01b001e 0xdb40d980dd801a 0x3c00b803700f2 0x39cc5a040378116) (w 0x6c0768031006e 0x3aa469c40378116 0x18ec31c80e109b6 0x1d1c3a482070ce2))) (q (q (w 0x11f45eb88cd0e86 0x5940618aa7072e 0x20ec4938ce90562 0x21ac3fa87c306e2) (w 0x223c01b81330062 0x41c54f859d0ada 0x5c00780ed1792 0x3c00b81890036)) (q (w 0x90c27a408b806e 0x1aa4552842716a2 0xa4c36080b11192 0x94c11082770686) (w 0x6ec158816503ae 0x17bc5d1883b0e4a 0x1154466848b0bd6 0x2a7c306814f199a)))) (q (q (q (w 0x4cc43588210f86 0xc4188809f1792 0xd8c0fd884d1112 0x2f240d7885d00fe) (w 0x53c0d78a9e80ff 0x5c5e4807f124e 0xdc00d800f01da 0x5c04581670116)) (q (w 0x30bc41d400f806e 0x21744a787870c72 0x6c0078895006e 0x23fc0a580ac801f) (w 0x184400389230b16 0xc400780170c2a 0x182c28881828037 0x3b401bc0090016))) (q (q (w 0x5c30a898b036a 0x6c018800f000e 0xf044038cf280ff 0x248c2c589cd0906) (w 0x52c00d8031000e 0x3c30a861100fe 0x23fc01b401b802e 0x3b400b86130b2a)) (q (w 0x3c01881b5000e 0x1fe67b8284806f 0xcb2045c12d0509 0x3c01881b501da) (w 0x36ac6b14037806e 0x1c0e78704813f 0x5c018803700f2 0x144c5334037801e))))))) (q (q (q (q (q (q (w 0x38bc57f853a815b 0x1444284847d1872 0x162c00d8c5709ba 0x5c00380371576) (w 0xc400781b501da 0x5e2cb860c801f 0x6e004800b0e21 0xa92018c4031301)) (q (w 0x2f5a01bc137026a 0x105463140df8ae2 0x3c6007885681db 0x3f621e8b531511) (w 0xf4414685cf0869 0x87c3f18569060e 0x23c42fc847b1162 0xb7408184871cc6))) (q (q (w 0x9cc65489550606 0x10d2081c30f1afe 0x121c2fc83d108c6 0x172083c2dd0606) (w 0xa3c65280bf044e 0x19c4070413384e6 0x2fdc69080b10d82 0x4cc16185cf10a2)) (q (w 0x121c73185f9020e 0x20fc0b2830305ba 0x2bcc3208038820f 0x1b040728ea91a42) (w 0x1aa425384ab12e6 0x218430e86f30d5a 0x20a43fe8103020e 0xac40b280c9087a)))) (q (q (q (w 0xebc59e4103907e 0x16d4136826b0892 0x4d62078884820f 0x21c209bcc1710f5) (w 0x223a0a4c40f081a 0x12520b0c889118a 0x3c267416787a6 0x24ac27c41838996)) (q (w 0x5440c141898b7e 0x21bc1c48e48835f 0x12e0258d228367 0x1f3c10681bf186d) (w 0xda20ddc4e90b5a 0xbc416641bf868e 0x7462aa84fc839f 0x2d420ebc27907d9))) (q (q (w 0x2a0c41941f19ba6 0x84e0a48a7483f7 0x88641f86f310c1 0xaa2121c87b1766) (w 0x35fa124cb511b52 0x524431424b863a 0x6dc28641498426 0xb8c0a58c688427)) (q (w 0x3c0a4425385d2 0x24645f6426f9766 0x8ea138c4a9131e 0x594144c4a30d4a) (w 0xa2e41e88991106 0x191c3f48255108d 0x84425184ad095e 0x136c71d83430776))))) (q (q (q (q (w 0x197463e85df09aa 0x23244a4863b0c72 0x1e3c3c687930f2a 0x26cc584804e84ab) (w 0x13e4dc878f0d52 0xae642a82b78952 0x13e44c8d6d009d 0x20fc43087c1089d)) (q (w 0xb26125889910f6 0x20fc442841501f9 0x13c41e40fd90f6 0xb9e0da8884809f) (w 0x220a17ac80310a5 0x7e2186c8990946 0x89456241f985e2 0xce602b8498844b))) (q (q (w 0x10e421b8285079e 0x9cc00680bd044a 0x218413482c8844b 0x205400788288593) (w 0xe6c2c1851c86a3 0xdbe110887a86cf 0xba43e6852d1a85 0x16e465183330b32)) (q (w 0x4f609e85fc86e7 0x115a1bdc0b7084d 0x936655824d02a2 0xe0664c826910bd) (w 0x1d2a027c04f10f1 0x117c65185e5044a 0x30d44708e54844b 0x2a5c4d2849d0d56)))) (q (q (q (w 0x1cea1c3c84f0346 0x2f41c4c439079e 0xe1c2f282250e96 0x13c445845f0156) (w 0x89630b8ba88157 0x2ae02786730156 0xa2c0038225009d 0x34d2055c0ab044b)) (q (w 0x7dc678402f805e 0x1b041a1438780ae 0x5fc5dd438b8d52 0x127c54443918192) (w 0x2400589c0872b 0x18fc223439f88c2 0x17f425c878f1366 0x2c00486e70d76))) (q (q (w 0xe7c69a8ea70952 0x1f9c55c8dd0874b 0x1d5437684630792 0xcc016840d082a) (w 0xe7c69a800b0012 0xeac55283a48757 0x13c42fe878f0e5a 0xe7c69a8d3d0952)) (q (w 0x80e2888202874b 0x2c10183a514b9 0x80c52e85770012 0x80e00580091a7a) (w 0x118c6298eaf0ea9 0xe7c69a8817093e 0x80c007800b0012 0x2bf4018838c874b)))))) (q (q (q (q (q (w 0x177c405878306a6 0xf2428b85531796 0x15b44918bb5074a 0x2c0048033005a) (w 0xc6101839f0306 0x154c44f8a951015 0x2c0048033005a 0xe342b0872e8757)) (q (w 0xa06019802d0502 0x10cc2f88d0312bd 0x16741408c9d13b2 0xeac3a586151246) (w 0x13c4101839f0306 0xe9400580090062 0x14441d283c88063 0xcc016803114ba))) (q (q (w 0x1aba018c00b0012 0x2f22101cc770966 0x17e2140c0310b7e 0x12a4017439f9162) (w 0x2c0048ab7093a 0x252c5e4402f8502 0xedc2ef42818062 0x257432380e908e2)) (q (w 0xa0417682f905f6 0x1f2452e890f0ca6 0x1b9c35d8023146e 0x105400580090066) (w 0x1adc4a4800f102e 0x16fc3b489b10ed6 0xc45e4802f1a7a 0x15c1808af68503)))) (q (q (q (w 0x241398aaf021e 0xc6c14083a58016 0x34f4007830f0632 0x1ae2140c605005e) (w 0x25540e0810f024e 0x18140058009074a 0x2c00482810e96 0xc3c0178d3d001e)) (q (w 0x34d45fd8066824f 0x19e0188bc9024e 0x2c7c1a48c950d91 0xef4323864b0cee) (w 0x253c2ef85e3042e 0x1adc638842518fa 0x16fc3b589371292 0x2437386bb0046))) (q (q (w 0x103c0188bc90016 0xbc69e800f102e 0x1b9c35d82fc824f 0x7061598aa3023e) (w 0x228c64a81a50545 0x4fc33d86790c4a 0xed42388b1f012a 0x24dc21286b706aa)) (q (w 0x59462941a5881e 0x19c1078343042f 0x70425081a4841f 0x2437386bb0046) (w 0x22ec09380670016 0x47c2e1876b0ed2 0xc45e482b31546 0x34f40078817081e))))) (q (q (q (q (w 0x1dd431c820f005e 0xc45e482b30b86 0x85c19f4127858e 0x1dd431c8067024e) (w 0xc45e482b30b86 0x49c48b86ee824f 0x2f2415985c30ed6 0x3c40b840f0062)) (q (w 0x2c004802f1a7a 0x69620786c8824f 0x205c0e0c5c30ed6 0xacc0178d3d001e) (w 0x392107c0311792 0x2e401c81590276 0x19ec333863d01f2 0xd2464a86271186))) (q (q (w 0x1094237846d022e 0x1dcc49b86b712e6 0x9ac55185c30ed6 0x8c163820f04da) (w 0x6f400580090d76 0x34f40078817081e 0x2f241598127005e 0xacc0e041278062)) (q (w 0x1bbc134820e8383 0x49e004800b024e 0x10c407689c11a69 0x654184829318a6) (w 0x17c4007881712be 0x1da44d881270eaa 0x240178d3d0b7e 0x83e0188bc90016)))) (q (q (q (w 0x30f41a98bf90fa5 0x2c42a18cdd09ce 0xc243488501021e 0x17c4007805b00ae) (w 0x1dac4bc81270eaa 0x240178d3d0b7e 0x83c0188bc90016 0x1f3c1788c36842f)) (q (w 0x59450c8b51067e 0x1bbc0e98c53055a 0x1ac68b83b1030a 0x6c5938a070ad2) (w 0x28dc2fc854319ba 0x6f4373802d0d76 0x1d542f88067001e 0x22ec3b58979024e))) (q (q (w 0x16fc3ba86390ed2 0x2c004802f1a7a 0x98410780311792 0x19c5014127842e) (w 0xbb462980311792 0x16fc3ba8639024e 0x2ed2093c0311792 0x25242ef81270aa6)) (q (w 0xc45e485bf0ed6 0xe3a093c127176a 0x16c1a9851904ca 0xb40c2819709d6) (w 0x49c01884f10066 0x3442016c00b0012 0x25fc377830304e6 0x49c5e580090016)))))))) (q (q (w 0x1da445d802d0062 0x2f2c0188bc90ab2 0x3442016c979024e 0x49c4a48185151e) (w 0xb45da86c904ce 0x2ed44bc89590062 0xaf45e4402d805a 0x74e0938bcb0062)) (q (w 0x103c3aa80331215 0x1dac01684151a6a 0x2c00481d30b8a 0x3c40b80311792) (w 0x2d982a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15089733908562725355524),(2,16980213949),(3,136904634491092),(4,113261375897747),(5,113261375938718),(7,2089179),(8,1042417452724886891449029165078),(9,18790940677),(11,1153061707843354799),(13,1053955574180593770),(14,562984042308763680),(15,1540282755446382617),(16,24025817135),(17,10872832007),(22,1148531166355374183),(23,113261375897727),(24,136903023509662),(25,13355991186),(27,1396146674166145055),(28,17717067785),(29,1376393),(36,15089778950057228369924),(37,1153060607660564669),(38,139102986395757),(39,139654889914492),(40,66524614721561),(41,61151384097750824571548839980612943878),(42,210015244476503),(46,13691617436),(51,113261375897663),(52,14942214005766452543494),(53,8121049124),(54,202317388046415),(55,210015244632111),(56,10872938642),(57,11745378450),(58,13892862098),(62,1153061708111863998),(63,623997043586401317193675718804),(68,202318529019949),(69,75263786578665843771850909),(70,193141617527008043445176549380),(71,1396182409099395094),(76,1270064574820999191),(79,8154415747066664091794),(80,127242468005662085500534803),(85,1144052860529082492),(86,140754200354985),(92,1243008891927830546),(96,116558702747794),(105,10256777031044749778962),(106,21542715417),(107,10604437650),(108,14362591383),(109,1585318747558830101),(110,999917328065126558),(111,199020128329802),(113,1540282755445858323),(117,999919527357005975),(118,188022595969049),(120,140200215527482),(125,14351972229807048187922),(126,139652608213118),(128,1148548761762652311),(129,76776124719546961821884498),(131,846782119921018362428951494660),(134,6490571638195315222828735581437956),(137,76472601789873624123146395),(142,1441185969377509405),(144,66527634784335),(146,112162871017627),(147,113261375987870),(152,1071983718196175017),(153,8744716069821761413304),(154,1144034160575946835),(155,1144052859253997654),(156,12617996332616565383199),(158,69293757475222517906150688145845387270),(160,16711852201),(163,970651380367532356241274830854),(164,119861130461267),(171,233653469503535),(173,153937466564628),(176,13208985778141923311654),(179,1067474622353146012),(180,1319068),(186,4612181473767207813180),(189,95668988608679),(191,23019380823),(193,122609909481630),(196,66527366266918),(198,1315075283132653602),(199,202317522362413),(203,94569275629730),(205,170432825466915),(208,16711868585),(210,229254281994290),(211,196819493969955),(214,10847144907794660253730),(215,122609909481623),(217,9371999948317973086292),(218,136903896236219),(219,95668787273890),(220,14228349077),(221,7464808180701230785185554253348868),(223,1468220762757849157),(224,66526561083442),(225,1071983720075550889),(228,1333096278779002897),(230,1067474619668471956),(231,11584834533905444085786),(232,1747456580682645508),(233,113261375897657),(234,9298212947829717827687),(235,846779545894019226),(236,13135522991739748417581),(237,58829577011277),(238,16643981369),(245,1342130966160039973),(247,9408686257138100986029),(248,1396255526421463078),(252,14499483149046451929092),(253,193528408555606),(256,129758010237125),(257,572017631923200022),(258,1058450378587398298),(261,15704342561),(264,1441211807900737568),(265,71939646596761014379020450),(266,10920936393187220856840),(268,484582861853278811651903221000348882829318),(270,76171108344370893684162716),(272,9371783728250684629074),(273,8120844347),(274,1144052860529049724),(281,8523849831),(284,3022973),(285,25636626523),(287,8671014676765800259753),(288,562984042241654809),(289,9371909876325425332318),(291,58827831894057),(292,11437945198278921879590),(293,17047175231),(294,70126220951346671775310022),(296,7896008191153114611859),(297,9372022453122037596330),(298,7768702670835288657977487651176480),(299,8634076146023695605919),(300,1333096279047479334),(305,11879694504),(306,14027440332),(311,117661972283475),(312,572004987136688190),(318,175925887459369),(319,1044953869933224007),(321,209463877877798),(322,9187325323305381281940),(324,8523571232),(325,139654889947260),(347,8523538457),(348,963872583361970201),(352,69826169520169),(356,9372081014210777383038),(360,1607815856048619556),(366,1144051209248342203),(371,9372067502312450408538),(378,1058472920252842042),(379,309518259229370525263004221444),(382,307032101584110996091390001156),(387,128654538793125),(390,1144052858447954015),(401,210015244214303),(403,14094708658021329158175),(407,17047216314),(408,1121514519010992287),(409,112162736734356),(411,59379131383858),(412,1135028616763637933),(413,15533946485850255704068),(423,572017632728301606),(424,8456454161),(430,1459212463857246274),(432,14228750533),(435,13355929156956256428111),(436,1468220762757849154),(437,1468229558850871362),(439,9371909862027747377234),(441,8744779120216477368484),(442,126458200178887),(443,56830784666394908399766016761977241604),(444,534977051501762795910669878080344730681348),(445,1531270608053313561),(446,1121525515335098537),(447,46734747664434),(448,11438116335068922708006),(449,1396242340805132375),(450,170432422961190),(451,9335124487216131694765),(452,9187451444438664585364),(453,1400653572731174944),(456,69824827531289),(458,50033618206745),(463,1139539913106489500),(465,118478825963314075041660934),(471,188022327492639),(479,15385070990219155161156),(480,1712331),(483,209465354182697),(484,1044953874631803016),(490,1044951675407220872),(517,210022426263679),(527,118780282578426337146978322),(534,10256777045888559407122),(552,8560325196877145948296),(570,1711496516697301094),(571,1135035764394229884),(575,128658296529007),(585,138553297944788),(614,76774833298840820796080278),(626,69826371182633),(630,195724143591492),(640,139104060408012),(641,1747420847360221218),(656,11438035294467839049787),(659,238048294281241),(666,68725315690521),(684,25233924137),(685,140754200207529),(691,1724948482110431254),(711,136901748433065),(722,210015244501023),(731,28991701042),(739,3080313),(744,75264229390606602075578504),(749,140754200223913),(754,15772115107),(755,1720492717882990702),(756,1153060608600137915),(769,995399983804268701),(782,170430141259801),(784,14499438098204019703812),(786,14647012050793696116740),(788,14942159955973048942596),(790,14794631044877875544068),(791,15089787958356128956422),(793,1715904446598553625),(794,178126521458757),(795,193521361756192),(796,3547457),(797,3514721),(801,3318025),(803,14315015698961427202052),(804,14499483139698522718212),(805,14610163604140780027908),(806,14794640053176776130566),(807,14942204997467551956996),(808,119860459299015),(809,14351918195407746891782),(810,579387977797812130688010534940),(812,210564866211899),(813,124825059142337090847719446),(814,22817710085),(815,123313754401981196552126482),(816,28454830130),(821,3252503),(824,3449113),(826,3547417),(828,3219739),(831,28253503538),(832,28723265586),(833,3514711),(834,3514715),(835,3547451),(837,1769938845497073698),(838,3252517),(840,9335043405377187455124),(842,3449129),(843,3481897),(844,3547433),(845,3186987),(849,3383643),(852,3449143),(856,3383611),(857,3416379),(858,8634112146777865699398),(859,3416411),(860,139104060407995),(861,10872832005),(867,21542715424),(868,27985068082),(869,3219787),(871,3219781),(872,3318085),(874,3187015),(876,122060219670551),(880,10441334570166161858626),(883,10872832017),(889,423386199232045081),(892,463904850439381017),(893,9371999958766017855634),(896,46734747664420),(897,47832715567129),(913,193520154107929),(918,3449189),(921,66524614565913),(922,14647012060140618694660),(924,572013783833624614),(925,1121517267924459668),(927,3383659),(928,3416427),(930,3481963),(937,486440442171621408),(938,116559105376340),(942,7220805236920506040623262741954566),(943,13135396890949443747880),(944,918837139931873428),(945,1071985919098699949),(946,270248416456818729),(947,136904701550776),(950,13893099706),(951,828760199246659732),(956,119852807938071),(959,28253855780),(971,1585407272540422176),(973,10872873109),(974,27985281092),(976,14462675240287337824262),(978,309509492819902224035546710020),(982,1486237360290619461),(984,423385099720196116),(990,14227767353),(992,1376313),(994,139100771614868),(996,1148547113099509926),(998,846779546229661850),(999,195720317820963),(1000,12617973923),(1003,1144036915395444882),(1005,1925283),(1013,202317522362409),(1015,210015244501051),(1021,1630362445917511754),(1023,109417158675082149861621834),(1025,15772475579),(1027,17181909161),(1029,1024068),(1031,170428262187030),(1033,120960574849171),(1035,981897980142665818),(1039,11476992165),(1043,68726724976681),(1045,1044962122310475815),(1103,68726859595856),(1104,98417969004711),(1105,14462598659850004201478),(1106,1582191371073917402547305542893572),(1107,255039224581416696507137130500),(1109,210015244632123),(1112,139104127639708),(1113,3375225),(1114,3137657),(1115,23892107372),(1116,23892697253),(1117,3383607),(1118,170978219204633),(1120,3547447),(1121,14351864145614343290884),(1122,196819762864166),(1123,8781708649255677542556),(1124,3449173),(1125,1139541013624758459),(1126,139103053766828),(1127,7859231812540200861843),(1128,15772475570),(1129,130307899932843),(1130,11437445230550160130089),(1133,999920078253678739),(1134,1148548761293119647),(1135,186926976639058),(1136,3481959),(1137,2941239),(1138,4058747601066339483686),(1139,231452902572052),(1140,3088741),(1142,140754468577483),(1143,6862945469983722627130),(1145,195721459228708),(1146,8560329705973794463902),(1149,199018987479082),(1152,1342104578082299938),(1153,1121518367436087446),(1154,1144052859253981268),(1155,3383655),(1156,186922681647171),(1158,186923084324869),(1160,3252551),(1161,212949263430302813884499755014),(1162,1040455773166313638),(1163,27985068091),(1167,27649843256),(1168,544996034964029478),(1169,1148557009912447198),(1170,3088681),(1172,16711622793),(1174,66527836299334),(1175,3383679),(1176,572023680512278584),(1177,572023680042254392),(1178,136904768684201),(1179,3416405),(1181,118761685434439),(1182,175930249535529),(1183,125736255201705019729969202),(1184,210015244476478),(1185,495452589362921513),(1186,1121523864994226360),(1187,1396185707231723558),(1188,3416445),(1190,71032472544650931736109241),(1191,25502392379),(1193,572016533485371440),(1194,139100973129882),(1195,227057674731582),(1196,23891779620),(1198,104466222637210),(1199,139103053717676),(1200,210015244378174),(1201,16711876777),(1202,1153061707239121071),(1203,3088705),(1204,28253823017),(1205,1153060607727730907),(1207,170428262187046),(1208,136903627808937),(1209,3514649),(1211,127008492937429),(1212,3416421),(1213,18858582072),(1214,210030344265807),(1215,170431215001641),(1216,202317387923497),(1217,2891897),(1220,1071984270166999255),(1221,1153061707843354831),(1222,1153061707843297487),(1223,210015244443710),(1224,196821105041446),(1227,1715923140913831961),(1228,23624032288),(1230,1720444883556876367),(1232,3113085),(1235,190221619224602),(1236,106397278542245781333016608),(1240,3383639),(1241,3449175),(1242,481941790480973874),(1243,25636626526),(1244,25636626519),(1245,25569517662),(1246,25703719020),(1247,1071985919501590726),(1249,25636626542),(1250,66526158405700),(1251,210015244443707),(1252,945879890288464348213743673400),(1257,2924665),(1258,8781695141208057561246),(1263,1144042956669296749),(1265,57491281268285435705404506314727538692),(1269,93700237486280253547135032),(1270,207263646760980),(1271,209462670016532),(1272,25502392427),(1274,1396185707433099302),(1275,1024121),(1276,8120729636),(1277,1071983720075411625),(1278,1261038683667218452),(1283,15906717853),(1285,193520355377177),(1286,9150639005131887558712),(1287,175925618933791),(1289,1414200106009714714),(1291,101167016476733),(1292,1441185969377484837),(1294,23891632196),(1295,4685968424769855832102),(1296,1071985916682657955),(1298,1441211808303480877),(1304,572016533485207614),(1305,572015983461122086),(1306,210015244607575),(1307,113261375971486),(1308,25233924121),(1309,1053958869560975444),(1311,10330361346455935025160),(1313,128658296946850),(1314,4685959442312767201359),(1316,196819964190761),(1317,196819762864169),(1318,20871897182),(1319,8121057316),(1320,1441185969646010393),(1321,11806488197316097802265),(1322,210015244476475),(1323,13577641400147280494650),(1324,140754602934383),(1326,1035941175671111782),(1327,66527701696548),(1328,1139532766214004938),(1330,186922815889428),(1331,140754200363177),(1332,1044949475913695303),(1333,210015244607582),(1334,16913350765),(1335,193520154107984),(1336,186922815889476),(1337,202317522370601),(1339,990912328102273171),(1340,139653681111143),(1341,11946778787),(1342,1540282755446358041),(1343,972885280779018311),(1344,11437553313642279329817),(1345,23623090201),(1347,22884892697),(1348,51682885648409),(1349,27985420396),(1350,1333096278779019272),(1352,8120942617),(1353,8523595801),(1354,972886380290646085),(1356,27716632626),(1357,66801195160903945496641682),(1358,196819964190755),(1360,1393943594006249017603099852902606791250067460),(1361,544982289659396116),(1362,3449191),(1363,1269911),(1364,3137847),(1365,1058450378654703779),(1366,69827109437531),(1368,136904768676024),(1369,1720444883825385566),(1373,1148547113099706558),(1374,6490571636381631336493312626442244),(1376,72241988714110318246510746),(1377,1720444883825385559),(1378,117110606168211),(1379,2892119),(1380,68726725165106),(1381,193521496465502),(1382,196819762864198),(1384,3416189),(1385,3121505),(1386,1144052860529082552),(1387,1153061708111864030),(1388,8389599288),(1389,8120844338),(1391,3137905),(1392,210563859578960),(1393,140754200363221),(1394,117661971939351),(1395,12987949040799339446304),(1398,104466222637226),(1399,1851579),(1401,14610172612439680614406),(1402,1144052859253768250),(1406,3481969),(1407,102266125508775),(1408,128657088421972),(1410,136903627571369),(1411,71938096822548198619160739),(1413,3023169),(1415,8670825501939333480623),(1416,3763473600043745951748),(1418,1396146674166276143),(1419,69827377848414),(1421,1540300897656692806),(1422,1071985919434211494),(1424,25636626463),(1426,140754602672223),(1428,9335110951675620638893),(1429,1004406083547447455),(1430,9372085529357491593378),(1431,1720501513976012894),(1432,96722551828105056888487968),(1433,569483248557709473859642834972),(1438,2089303612203088261587729672962052),(1441,188186834760201105790816354310),(1442,9408767322481753350302),(1443,109416420787296005668913194),(1444,24482445145825900224364548),(1446,1044957723593662600),(1447,8781713157803979694253),(1448,1396149973305196582),(1449,139652608213087),(1450,119861129764959),(1451,981902380738797652),(1453,186922681647181),(1454,1153061707239186583),(1455,25703366706),(1456,3456766605433942619774236212266476973188055046),(1457,562164749229097569010649193682298346717188),(1460,140754200355029),(1461,69825297268795),(1463,1396185707433099286),(1465,3137857),(1466,995415378645057725),(1467,4683302148164747874172463977097869418901323780),(1468,15121652085187000624538223610226065412),(1469,175925887311897),(1470,2679109),(1471,1441218405373280297),(1473,229254281846834),(1474,104466155413652),(1475,1044953875034456200),(1476,1153058409375523029),(1477,1121514519010205719),(1478,14351949740946371952644),(1479,136903963353236),(1480,1139547609620979860),(1481,128657827389637),(1482,1153060608599883932),(1483,24696963149),(1484,124258170134677),(1485,23623090205),(1487,92364815532055),(1491,9408893446363412684955),(1492,140754200355031),(1495,11585406543835483824178),(1496,1117021358972141679),(1500,14499523693536048365572),(1507,15384863813639971684378),(1508,1117005968963780728),(1509,927837192025522216),(1510,1035944471051493460),(1512,27985420347),(1513,572025876112670745),(1514,195721458720809),(1515,199018987479114),(1516,120960977551519),(1517,12765570287405265018909),(1518,138553901178904),(1519,93696436884974090198597657),(1520,23623090253),(1522,13578199813512101249071),(1523,2892123),(1525,1765458338164301890),(1526,1540282755446382662),(1528,1540282755446251587),(1530,68726389440559),(1531,1139531116745236628),(1532,120960709206212),(1534,2892097),(1535,963886876879126587),(1536,127008828154002),(1537,1441185969377509401),(1538,1441185968840581145),(1539,11584834534455803854867),(1540,231455721316422),(1541,1153061708111732943),(1543,210015244607550),(1545,24696963089),(1546,113261375897751),(1548,69826169782340),(1550,202867278143529),(1552,68726724976666),(1553,1715923141182242890),(1554,1558297154224300058),(1557,120960709206221),(1558,11806479187917081387033),(1561,153933305790472),(1562,1121518367436087494),(1566,8744810636617775857818),(1569,855786745484386458),(1570,20871528498),(1571,1153060607593390277),(1572,767592345487607778782000594985),(1573,60480388128809),(1574,188022595969046),(1575,23623090207),(1576,199020128329770),(1578,4685936899572464238633),(1580,120960977592474),(1581,981901827359596693),(1582,1724175665335251888982071854546948),(1583,25636626511),(1586,193520355352645),(1588,139654017310878),(1593,1720444882751512638),(1595,1540300897656692758),(1596,1720444883825385534),(1599,140754602934335),(1600,188022595969094),(1606,119860593516741),(1607,1720444884026613847),(1609,120960776315037),(1611,23891640325),(1614,140754468823260),(1617,13691756731),(1619,1121527164602957990),(1620,139100973129898),(1621,1044962122311393487),(1622,572007186294095922),(1623,3210102798083525328921),(1624,186922681393172),(1625,229256563884091),(1627,118208372924567),(1628,60480052224041),(1630,68727597391928),(1632,1441220604396503085),(1633,1315107718994124837),(1634,68726859554886),(1635,122060220833999),(1637,9187518994584381718696),(1639,140754468823259),(1641,71939794188730202729169068),(1648,9408839380075791401135),(1649,10604437653),(1650,999917878961750165),(1656,9335124487216131555484),(1657,9187518994583777738920),(1658,4686036004053235204121),(1660,32342566019256577125924886),(1663,130306423758996),(1664,1067456477726613652),(1665,1153060604774555796),(1667,121510733455532),(1669,1148545463832141990),(1671,1724948480298278938),(1672,1116996073627648164),(1673,145655974592827369775372087065332959723524),(1674,139101912670395),(1676,539799590273130441112164728978),(1677,1153061707843092655),(1679,136901815509155),(1680,175926021529625),(1681,140754468831445),(1682,8670969634171584471212),(1683,544985588395606036),(1684,1121499673255026852),(1685,1148549312122437783),(1686,69826169618494),(1687,121510263169170),(1688,1148556460089393342),(1689,200564724659903718100427653124),(1690,963883581633183830),(1691,8523364145386782736542),(1694,1144027566728003710),(1695,139652943036537),(1698,1148544913002635438),(1700,105014636109986),(1704,12987768866575594233864),(1705,1153061708111864023),(1707,9187523510828929810600),(1709,15503605923),(1711,1558295504554115098),(1713,7822266261850337542290),(1715,1135035757280305188),(1716,1144050659156230239),(1717,8633932013240480686234),(1718,1144052858179518559),(1719,104466155413658),(1720,231455587131428),(1724,1603420021513486404),(1725,15503679651),(1728,130307833028780),(1729,13356478654934936109130),(1730,102265185853589),(1732,1396233546456793147),(1734,1720501515855061054),(1736,10872905879),(1737,1148544913472184495),(1738,1603421121025130564),(1744,1144052860462088312),(1745,23623032863),(1747,15772434591),(1749,121507981590685),(1750,14497276083),(1751,113262516879511),(1758,1053944575909773375),(1759,1135009369202589759),(1761,175925887434769),(1764,1892515),(1766,14094366432287129591914),(1767,1486240109874995269),(1768,1139531116745236676),(1771,990912328102264981),(1774,210015244574779),(1779,1657393389731930160),(1782,1613949),(1783,1400758030899306537),(1784,8634062631925674623125),(1785,9371999958213577736318),(1787,8634112146776456134715),(1788,8633923006041897058458),(1789,9371981919624604139580),(1795,138550948364351),(1796,767586904288320802571554373688),(1800,7343113789570314768062400013385794),(1801,70729097265498519908925594),(1803,67405768890801585246396594),(1807,572025879535648830),(1808,999919528095088794),(1809,139654620708927),(1812,3137899),(1813,14094267337698205089876),(1816,118789948645294962523635716),(1817,68724980146226),(1819,24025817095),(1820,1612349146651041871),(1821,2883601),(1823,195720318165069),(1824,175926021652497),(1827,119999095929426767482732582),(1830,116559172567189),(1832,846779545692692634),(1836,68725315903547),(1841,140754468692181),(1843,7895963137011475988539),(1857,77077655112609079869554862),(1860,9371999958212369432684),(1861,209464347910182),(1864,131407344877727),(1865,140754601893951),(1866,56630687973383),(1867,202317522370607),(1869,193520354959385),(1871,10331140553856080347156),(1876,175925618925600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475784 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26742c383e709f5 0x11742128754841f 0x228c22c8621068e 0x110c0a185891a6a) (w 0x83c2ff84f9093a 0x251c2da826d136e 0x68c18e819b0552 0x1b9c35d8023182a)) (q (w 0x24dc00580090066 0x24bc3b888e10ed6 0x34f42e487691176 0x49c5e582bd005a) (w 0x432016c0311792 0x29cc4c0857500ce 0x2bf435d802304ba 0x62c3ba86390ee2))) (q (q (w 0x17143b5897909d2 0x15140188bc903a6 0xbc69e87c90036 0xcc0168a5d146e) (w 0x49c5e5800b0012 0x2e5a683c88013 0x117c1b8851112ee 0x8e68c8ca88037)) (q (w 0xb64328a6510e1 0x8e13983030045 0x1d403980710061 0x4b40bb8284805f) (w 0x87c4af805d013e 0x17dc1e982731536 0x22a019c3030bea 0x294681406780ae)))) (q (q (q (w 0x19c5ca805d187a 0x17dc1e98273001a 0xb72045c3030bea 0xcc0078127890e) (w 0xce18185f70116 0x86c03380c10509 0xba033c09f02ee 0x2a6c033895f03e6)) (q (w 0x18541398303024e 0x1ad474440678066 0xf244818363093a 0x16ec03d8c0108a2) (w 0x173c0848aa7066a 0xba4011803b0b9a 0x87c2c781331952 0xc0c02d80570ac6))) (q (q (w 0x150c019861504e6 0x3742045c0670d72 0x324c458409f88c6 0x5de1e88434825b) (w 0x118c35c812d0ad2 0xeb2045c08b00ce 0x281c19a854100f6 0x8c0bc814b00b2)) (q (w 0x65c65482e904a6 0x9cc1818227103e 0x21cc1c88866825b 0x15c1b985ba82f3) (w 0xb0c0968d6300b2 0x1ae430a82730606 0xcc04581b500ce 0x20dc0bc888c825b))))) (q (q (q (q (w 0x15dc14e820282f3 0xe4441a8739195a 0x2b942bb82028337 0x20fa0cdc19b10ca) (w 0x2d4c0a4819b1512 0x234c174417982f2 0xa3c06081b9140e 0x19c35c808b025a)) (q (w 0xdaa033c2730606 0x3e41a6867b1222 0x368c237846d07b6 0x18ec2228b9b14de) (w 0x1e343c989b30d6e 0x712045cc730f1e 0x2a22060c25d0576 0x20e443f812d882a))) (q (q (w 0x211c20a846e8337 0x28d43c686b70582 0x1ec1d6853d0336 0x94c0748105066a) (w 0x16c113821b0ec2 0x2b1414782850586 0x7160068273017a 0x22c41a839110c9)) (q (w 0x24416381c50292 0x2e14142408b96a6 0x9cc1818955014a 0x2e4a0e2c067001a) (w 0x236c53b8813165a 0xcc30a82dd024e 0x20fa093c067001a 0xc3c0458885025a)))) (q (q (q (w 0x2d4c0338303038a 0x22e0198615024e 0x2d4c0fd89570e35 0xb04422412d90f6) (w 0x714187812c83a7 0x49c01986150116 0x1ec05484cc8117 0xcc440f833505d2)) (q (w 0xc0c562845f12e2 0x49c019861504e6 0x1a42054c1c500ce 0xa1402d8057092a) (w 0x19c00682730606 0x125435c4057824e 0x1ec20f9c05b043e 0x21f40b2840f0946))) (q (q (w 0x137441b888d10ce 0x2ec17481f31bf2 0x2a402b80b10372 0x3401986150606) (w 0x9cc03385bb024e 0x5e4096408b8116 0x118422a40bb89e2 0x2ec19a8b2b025b)) (q (w 0x15c0dc80a30f9a 0x19c30a82730606 0xc3c019808b024e 0x1ec19a4057838a) (w 0x233c08284510147 0x24a42e685cf00b6 0x2f4054828f050a 0x22c27881c500ae)))))) (q (q (q (q (q (w 0xcc30a8067001a 0x942019c30304e6 0xbc22880790222 0x124468181930b9a) (w 0x2fdc21b892912be 0x15e019828f0526 0x257c02e81770bf1 0x2cbc23f8ae080cf)) (q (w 0x1ad413f808b89e2 0x150c2b18b531be6 0x17dc2fc8c590b9a 0x29fc04540a989e2) (w 0x150c2b18df30d6a 0x29ec115408b89e2 0x121c2198b530116 0x64c14682630152))) (q (q (w 0x1ec0178d1f0076 0x2fc03380bd0066 0x17da045c4f100ae 0xe341c984330b9a) (w 0x64c1ba803b051a 0x2f4132802f1a3e 0x15c05f806700b6 0x3614045402f89e2)) (q (w 0xcc02b802f00f2 0xffc308402f89e2 0xe3202bc76d0c1e 0x10cc02b826506ea) (w 0xec1e9895f1a06 0x18540a085f50bee 0xbe2788033005e 0x19e2fe823d0c01)))) (q (q (q (w 0x2b22045caff0a81 0x66450f40a9881e 0x2205dc56d0a16 0x131c26483710262) (w 0x1d403980088223 0x9dc37d407180e2 0x116a039c5b904ea 0x22c3e4407586e2)) (q (w 0x65a045c4dd0b16 0x15c441c4177844e 0x308c2ef4179907e 0x7160ff8e508327) (w 0x2234428897f10c1 0x6d4019849283e7 0x85e2648008841f 0x86e4c686111a36))) (q (q (w 0x8ae19583290011 0x17d210dc98d0436 0xf643704251940e 0x94e6d184d301f2) (w 0xba4171814b0669 0x6ee2ab81ba84c3 0x1034582803306dd 0x98e1618b0510f6)) (q (w 0x98c13fc10316a5 0xb0c582887b081a 0x98c0a0886e84c7 0xa065a986f284c7) (w 0x355a13fc27f06dd 0x108413182a98a22 0x21ec019827e8663 0x9fe210833104de))))) (q (q (q (q (w 0xa1c21b83cf0871 0x127c3bc42879946 0x2562198c4450892 0x12f467242d185a2) (w 0x48c0dc810f08be 0x173c22a410f814a 0x241a6c4c71816 0xba4130814b154e)) (q (w 0xd3419a435585c6 0x54c096433580f2 0x29417283350012 0x7fc14980710f36) (w 0xcd61398355103e 0xba40a5810f0011 0xa34147881f05c6 0x1f5a087c273066a))) (q (q (w 0x6e422f89030bca 0xb8c5538329014a 0xcd613987cd03fa 0x253402d83ad169d) (w 0x179422b819702ee 0x6d41d6434d80f6 0x5dc22f805b169e 0xa3c2f2834d032e)) (q (w 0x93c55383350526 0x1ec0fe87cd05c6 0x2d42087c10f04e6 0xba20bbc269188a) (w 0xd5c324419784e6 0x1e405143358c42 0x15e471c85aa8147 0xd5630b85d4869b)))) (q (q (q (w 0x362213dc27b00e1 0x348442182c3160a 0x21bc42983171062 0xdbe007849486af) (w 0x9d613a827700e1 0xdce2f98b750be9 0x211a1c9c97f10f9 0x2c22943a591aa)) (q (w 0x5f60be8d5a8017 0x9421d5c5671469 0x59c2fa42518616 0x2dcc60241678bee) (w 0x34ca185c31714aa 0xc4e189831505de 0xba405281230045 0x8e13983030f8a))) (q (q (w 0x48e42986f310c5 0x21ba1dac2c3051d 0x54c3064135826a 0x2bc03843b78c1e) (w 0x21ec20a8884815f 0x21f420788668777 0xf262518864877b 0x239a0bbc31102ed)) (q (w 0x15c0c143cf8162 0x1f603e8ad702a6 0x24521edc39b1a25 0x164c00443e58362) (w 0x2f7441f43e78b22 0x13645638a7c87db 0x5c195800887df 0x2e4200bc6111316))))))) (q (q (q (q (q (q (w 0x27e04f81271be2 0x3c03880731ab5 0x20e2093c09f000e 0x14021fec8750722) (w 0x133a1ffc059140e 0xf441e68ba91996 0x36042b480ad17b2 0x25ac04f8007001e)) (q (w 0xf362f985f70452 0xf4651883fd10d1 0x74e1fe827103a5 0x74c43d826f0205) (w 0x355c5c383630366 0xb7412580070a22 0x40e01d800f013e 0x90c1b181d30365))) (q (q (w 0xec1258d5707aa 0x375c0dc847d093a 0x40c2e585cf0ede 0x3c039800d05ba) (w 0x27c0038127079a 0x90e6078dcc8207 0xd5c1e8854507f9 0xe4442a42718496)) (q (w 0x1acc5098853105e 0x9c21abc2430f1a 0x1e3c3548481072e 0x2c1412187950c72) (w 0x92c08182630586 0x90e007809f05ba 0x2941ab82ed0769 0x98c582824301d2)))) (q (q (q (w 0x1cc12581030586 0x1c00782dd024e 0xaa40034103813e 0x3c0394127813e) (w 0xfcc03d821280e7 0x74c1b18cf304ca 0x356c12581b304fe 0xb74093807306c2)) (q (w 0x122c04f8007001e 0x27c00385110206 0xa5413b8d2e80e7 0x1cc0ca82c31a52) (w 0x27c08188cd0612 0x27e30b8a6680e7 0x3c1aa41038a26 0x49e28b82c300e6))) (q (q (w 0x2f6a0d9c46315a9 0x12448084a5083a 0x1b4c34d86531186 0x54c47a40498d9a) (w 0xdc405d898883a7 0x18542e940bb8a22 0x17dc2488b948427 0x232c4af85f28487)) (q (w 0x982138c243060a 0x1b541b5426180ee 0x13743b1808a84ef 0x242c689d48117) (w 0x9ee13c827a8553 0xc2a11fc23f0551 0x21f4424883704ba 0x90441842dd90b2))))) (q (q (q (q (w 0x177a1aac86d10a6 0xd5e43c886313de 0x21e44398e6710a9 0xed618882408723) (w 0x21621e6c1651079 0x22621e8c84904fa 0x315443e43f3863a 0x10541ca43fd908e)) (q (w 0x220c24f8878872b 0x3600680d68823 0x1c2048c09100e1 0x29c03840a5814a) (w 0x35e0858070814f 0x1c2082c10500e1 0x2f403840ff81fe 0x2f60828d6a80e3))) (q (q (w 0x22a085c26917bd 0x5345d3408b8b16 0xd5e0a48356829b 0x183a023c0470375) (w 0x7444c041bb8c2a 0x283c08e810d0ca6 0x15fc037441784ba 0x106605b8aa280df)) (q (w 0x1444214c3710015 0x10be23089630076 0x10d64c08c2d1579 0x1e0c3c38afd0c72) (w 0x1eac3ee882f1342 0x2182220c2af04ba 0x2dc32540f181e2 0xcec5ad842704b2)))) (q (q (q (w 0x110e15d88c90d2a 0x1c7c1a18e9309a9 0x67462e44498d82 0x2d0c3ae80c10aae) (w 0x109405b80b306b2 0x232434a8b5b084e 0xaec12e84490e5a 0x201c420882f02ca)) (q (w 0x18543d588090fba 0x1c42b8859081e 0x312c42040c190a6 0x67642d856f0a8a) (w 0x2152224c7811341 0x113e230882f0e46 0x283c550891309f1 0x15ec2bc82af0346))) (q (q (w 0x210452b825d030e 0x18e4274844f12c6 0x1cb45528afd0c76 0x1e0c3c2878706b2) (w 0x154c4d0880b0f02 0x21643d588090fba 0x214c060885f081e 0x2682060c00710ae)) (q (w 0x2cba227c49f132e 0x59426a871b125e 0x304430882f0946 0x20ba060c00710ae) (w 0x216447789710572 0x218442c85770182 0x41e08382a68573 0x12e121804b1939)))))) (q (q (q (q (q (w 0x1e0c0c581570881 0x26842a9824385a2 0xaec0d1804b10be 0x30442c819d1082) (w 0x154c0d18242833b 0x67430a885f1342 0x216442082b90576 0x504060419d905e)) (q (w 0x9d42dd40c1833a 0x90e3ed8070833b 0x3c615b839501e1 0x228c17c8e3f0c91) (w 0xa9e1ef8ea9068a 0x3c641780f110a9 0x306078842f0181 0x169203ecd5300f9))) (q (q (w 0x38c40a340f1896e 0x220a3c5790b46 0x2ba15cc4c1097a 0x131c10b43df81ae) (w 0x11065ae8452842f 0x323a228c4151591 0x2c44226445795be 0x119620a86f288b3)) (q (w 0x36ba239c415195d 0x32e4427424f849e 0x15ec1d144799116 0x102e4de840a8747) (w 0x22420cec4ff0339 0x238c46a448398a2 0x12260da80c0890b 0x18343078329042d)))) (q (q (q (w 0x127c06d8c4c8927 0x12c425a8af281b7 0x125e568871c892b 0x126e53c85111119) (w 0x12c6445856f1121 0x2d240b182fb1661 0xabc12e8981141e 0x62c42487ed0f76)) (q (w 0x1cb457e863911e6 0x26843c087830f0e 0x145c2b785751092 0x12ce53685110962) (w 0xd430785cb0719 0x105c0e38403061e 0xd8c157898104ba 0x1efc3f881a309f2))) (q (q (w 0x1a544058353103a 0x18e43c18afd154a 0x1e043968bd50f0e 0x221c28b884b1342) (w 0x221c2bd85790a22 0x11fc2b684b31126 0xd653685110962 0x3482259ca791119)) (q (w 0x37da25ac1650d8e 0x3541e844b78ade 0x59c17684b7106e 0x79c5bc89e281ab) (w 0xb361348765059a 0x228c07a80c70cb5 0x1acc35b82cd03f2 0x1d4c35f86bd080e))))) (q (q (q (q (w 0x15cc0b2825d1a42 0x1fb443e88371092 0xb3644387bb1032 0x15bc42586f91071) (w 0x3546918543059a 0x1274039851704a2 0x185424980c1061e 0x6ec4918217045a)) (q (w 0x144424d80350ada 0x6ec019876c81ab 0xedc49180d50306 0x126c2b680350c2a) (w 0xd4288847e806b 0x3562b8887e806b 0x3542b8820b0511 0x2ea443a40d580e6))) (q (q (w 0x11fc2fd8617056e 0x17ec0bc857101aa 0x5e626f807081ab 0xa26187863b0f2d) (w 0x11d2166c11112ed 0x30b43d243d18ade 0x18e45058345141e 0xf443c287870c76)) (q (w 0x1fb43dd8575093a 0x138a1e8c1650ade 0x173c1e88455001a 0x15bc41b82bb04ba) (w 0x12cc2b6849311ba 0xd4558400d81aa 0x3441380c087a3 0x15bc42483d10a8e)))) (q (q (q (w 0x2bbc42c400d8342 0x26843c38639127a 0x342b781a11092 0x341ca8872801b) (w 0x3c443887d106e 0xd0a006c0d50966 0x1e1c18786390562 0x168c24e85df0c26)) (q (w 0x15b426d84d50b4e 0x354259849702ca 0x36006856f1072 0xcc02b84610305) (w 0x174c2b68923076e 0x3401a84b10c2a 0x10bc006c0d50966 0xf46038828e876f))) (q (q (w 0x111223ac3fb1245 0x9b413589b31622 0x177c22881930f02 0xe5441e449b893e) (w 0x74c0dd44b79106 0xcc11041d39246 0xedc06a822196a6 0x83c62383608973)) (q (w 0x6dc0e58057071e 0x32ac68583f109be 0x17540c1807b07f6 0x6ec30a846302a6) (w 0x12e40e5c9230426 0xd400683b7096e 0x84c441420f8ada 0xeec137841508c6)))))))) (q (q (q (q (q (q (q (w 0xedc06a8035041e 0x3c0398898841f 0xb22107c0d5041e 0x2da4137849b05ce) (w 0x3543e589df0c2e 0x17741db800d09e2 0x60c6c94213841e 0x20d2164c07b00ee)) (q (w 0x2a242a387a30936 0xa2400842e78336 0x21fc4f887810f0a 0x3c0648165072a) (w 0x9ac50788a48023 0x11441ce863904da 0x105424f81930f0e 0x15d42b9854713e2))) (q (q (w 0x20e43d187d5106a 0x3c2b680111002 0x974107800d006a 0x20b2109c2130f82) (w 0x125c26a4289872a 0xa24423436182ca 0x3541098851001e 0x20d415880108427)) (q (w 0x1d9c13782e7093e 0xedc27880d50ada 0xd4006800f041e 0x84c04f82130586) (w 0x4601a820f0bba 0x7ec2d384a5054d 0x18ec31c80b709b6 0x1e143c383570e5a)))) (q (q (q (w 0x50443185df0f02 0x204441981650562 0x151c2ee87e50f66 0x21ec007887110ea) (w 0x2de1db801101aa 0x2f20dbcdc9036d 0x342c26f80090656 0x30416481b70a12)) (q (w 0x15b405b8845104e 0x21d42a3800d006a 0xedc00880d510f6 0x6de1768b7a816f) (w 0x21ec05b81cb10f1 0x35401a856d0022 0x35c2006c3b7001a 0x2262008c781030a))) (q (q (w 0xcc6f9403593e2 0xd413f80b784c6 0x88443d41cb9126 0x2514494801a841f) (w 0xeea107c20f0037 0x1444039820f0036 0x224c01a80b710de 0x113c41f401b8396)) (q (w 0x504131886f1132 0x2c14093888510f6 0x1fac42840358586 0x2bf4449800d006a) (w 0x16c200dc01b0f06 0xfe41d6403588ae 0x41a05bc53b0a7e 0x241c45d89b10042))))) (q (q (q (q (w 0x49e3bf8780820f 0xcc01782ed1bf5 0x10d2017c463111a 0x1d3435e818b0af6) (w 0x154c08382d11896 0x32415781a304ba 0x3f4003802f1132 0x20a43e587fd107e)) (q (w 0xbe43d8851111a 0x178c44982ed021d 0x2264221878113e2 0x4d40bb80c10066) (w 0x1f2c3fe886f000e 0xabc017883f1052 0x41e44688510346 0x2b5400d8287021d))) (q (q (w 0x41c01784610066 0x7cc12588bc805f 0xbe428883f005e 0xfa41578021082d) (w 0x1b0412c84f91492 0x1aa457e869711c2 0x92c0d182af0d56 0x2234017827303e6)) (q (w 0x214441487cb0ffa 0x41e13a88d0805f 0x268200dc02f0036 0x8cc43e402f824e) (w 0x1222093c4a3061a 0x80c35488830c3a 0x21e42ff80c90f1e 0x1e320c5c83d07e6)))) (q (q (q (w 0x72e06089c317a2 0x62e00d818b036a 0x2ea40c588d101a9 0x185c00d800704ea) (w 0x62e4dd89a081ab 0x3545a9801b0516 0x4dc15b83ec83e7 0xc740b282548407)) (q (w 0x49c1f687c1136e 0x11845d480ab120a 0x6c30b80d503e6 0x2de27080b681ab) (w 0x7a2093c12b015d 0xd245eb85250aea 0x193c32586a10c4a 0xba473181b883e7))) (q (q (w 0x89c0e6821f0046 0x17d42fb83d300ba 0x146c139830304a2 0x22e42fa420f8c32) (w 0x1dac4bc83030f8a 0x21bc55180b10b82 0x4d62f48271026a 0x225c09a82bf107d)) (q (w 0x4d630c820f1126 0x88a107cbb91531 0x24dc65842138846 0x1cca10fc5bf0ed6) (w 0x228c41f818d062a 0x3844292857503c6 0x119c41487fd0f5a 0xd644498545112e)))))) (q (q (q (q (q (w 0x48620281208443 0xc34486e90441 0x1f2c3fe820f171a 0x1d2107c41306b2) (w 0xdc409882b901d6 0x2144446856d072e 0x61c46288fb0a4a 0x484107816d02de)) (q (w 0x84c10f8adb04de 0x25e43a088e11b2a 0x293c3b587710ed2 0x224c43785450b7e) (w 0x186444b8ccf1cc6 0x313a075c13510c2 0x84c213416d894a 0x103c3b589c5126e))) (q (q (w 0x218407588850b7e 0x12209ac897026a 0x16b41a486350f9e 0x55c5cb88fb031e) (w 0x223425987ff09ee 0x151441487cb0ffa 0x61e4708afd1126 0xd72107cd3f12ed)) (q (w 0x87e1b5821396fa 0x2d4c6408c6517e2 0x61c278820f10f6 0x1adc3a089b10c76) (w 0x1dac3b887690ee6 0x225c44285bf0242 0x274c6ca889310de 0x225c09a886f0096)))) (q (q (q (w 0x2262075c0eb0c32 0x3ae44b80eb13ee 0x4d622e80710871 0x61e20284a109a5) (w 0x1fa2107c34b0d91 0x1f0c4524221801e 0x364422d42238fea 0x40c00380fc84a3)) (q (w 0x118c00d846104c6 0x3f44b1801a81fb 0x25cc07388008037 0x20404185c50ee6) (w 0x259c6e140fd8162 0x40e14982ed0b82 0x7240c280fd04ea 0x9562e087710d2e))) (q (q (w 0xabc12a85111041 0x304c41581c684ab 0x1dc457e8697038f 0x21404082bd0b82) (w 0x3902131c25509ba 0x128c18b84d717fa 0x21c2fa86150036 0x9fe01988090106)) (q (w 0x1d6431c83110685 0x21c13f85430b66 0xcc40480850106 0x1a5457e81c684ff) (w 0x21404086c10d86 0xd420e3c25509ba 0x370c18b82ed04fe 0xcc40481c70686))))) (q (q (q (q (w 0x98c41080850106 0x24940e441c7855e 0x2bbc40442558b82 0x16cc3a78949129e) (w 0x137404280870aa6 0x40a0e3c1c7104a 0x3f615e80fd057a 0x21c081c5450b5d)) (q (w 0x19c451f4263810a 0x2c404080830ea2 0x34131427f9002 0x18401e805f0caa) (w 0x98e01f80630082 0x3f441081c704fe 0x1b0c57e826284ff 0xa4c15682ed1b86))) (q (q (w 0x3f4410827f0522 0xaec40040fd838e 0x1d44006810284c7 0x21404381c90d2a) (w 0x18401e805f0caa 0x98c01f80630082 0x40e0e380fd030a 0x7262df840f13d9)) (q (w 0x3f40c282bd04a9 0x1b0207ec1031042 0x20c188834312d2 0x9cc40482af010a) (w 0x2c2c1a1410381fa 0x21404183111826 0x20240818821001a 0xabc07e81c704e6)))) (q (q (q (w 0x154c11c85b281fb 0x304a081c085010e 0x3f45998577183a 0xfc031803d0082) (w 0x38ea0e3c05f00c2 0x8e660987570c76 0x8e400686150095 0x40c41281c71052)) (q (w 0x14f41698cd284ab 0x17d41b9805b11da 0x127412a87530a86 0x15b400681bb1246) (w 0x21404180870472 0x71c4148615001e 0x1562081c103104a 0x40c41086970ee2))) (q (q (w 0x21404082bd042a 0xf402080fd1666 0x17c030803f00c6 0x38ea01ec1031042) (w 0x25ec072403f9306 0x127c25483508083 0x18607f805c80bf 0x208401e8b051009)) (q (w 0xf440282c3007e 0xfba01ec03f1042 0x20c043841500be 0xfe400803d1022) (w 0x200401e82b71021 0x34da01ec03f06a2 0x13742c585071b4e 0x20f41ca8878807f))))))) (q (q (q (q (q (q (w 0x11d40e9405f9106 0x2b4437f40638a0e 0x20d420a83630662 0x18c0078833107a) (w 0x14241be81b1007e 0x144c2c584dd0a0e 0xcac12080c08103 0x127455d830f0552)) (q (w 0xfc1ca849703f6 0x1374284837d0362 0x20415885130b16 0x21657780c08107) (w 0x3c04188710a6a 0x14241be81b1007e 0x204289858b09ba 0x105437980848107))) (q (q (w 0x20c43c88830822 0x6c401f800f0102 0x162c031837d0a12 0x41201fc51309ba) (w 0x2aac082408183fe 0x1cd2041c32b05ca 0x105474a408584d6 0xac22540878fd2)) (q (w 0x3c3fe84a9004e 0x39600787fd02fe 0x1fd4014802b0311 0x21e072808681fb) (w 0x39646381ff0439 0x18543fc82831341 0x1f72081c0290056 0x238401987911156)))) (q (q (q (w 0x8cc2bb89910ff2 0x3f408187fd0052 0x9c0b280408207 0xad45464041804a) (w 0x1f5434c8029004a 0x176c71b873d0fb2 0x21c3f280fd0206 0xa421787ec8053)) (q (w 0x21e11087fc8053 0x9601280271865 0x112c62684a9010d 0x1f52013c0270056) (w 0x1f92012c66d004a 0x944d88029004e 0xacc02087d4804b 0x262012c0250fea))) (q (q (w 0x9e16582cf0232 0xfac5b0809d0d91 0x1fbc1908b6f064e 0xf401282691156) (w 0xae26f8cb68053 0x10628a84dd047d 0x229a043c26910b9 0xf44f14099807a)) (q (w 0xf432340fd804a 0x46601e86488207 0x193a0bfc03d0c95 0xf43164189807a) (w 0x9401e80688363 0x9401e864c80d3 0x9401e862e8377 0xf40128652838f))))) (q (q (q (q (w 0x9401e8af283a7 0x9401e88a283ff 0x87601288c2842b 0x2de2110c0250c49) (w 0x2dda11cc025007a 0x188211fc03d004a 0x940014241804a 0x95601286288007)) (q (w 0x2cf2131c0251691 0x943d0427f807a 0x9401e8b428507 0x9401e8b62850f) (w 0xa2e01e82fc8513 0xa9e01e802505ed 0x236012803d0119 0x862154c0250675))) (q (q (w 0x14a10cc03d004a 0x940864053804a 0xad60128378821b 0x317215cc03d06ed) (w 0x4f215ec025007a 0xcd209ec025007a 0x742164c03d004a 0x9418941d1807a)) (q (w 0x7e601e81f885a3 0x105a023c03d008d 0xf6a173c03d004a 0x12217bc03d004a) (w 0xe8a024c025007a 0x51a17ec025007a 0x12520a3c03d004a 0x7ca186c025007a)))) (q (q (q (w 0x88a0f9c03d004a 0x94042403d807a 0x2160e98102804b 0x2922111c21d0205) (w 0x257c2fc4313920e 0xc9e1c18872862b 0x9fe54e827f09e9 0x58c0ae80fb0205)) (q (w 0x127c007888081f7 0x2a62198c8771ad2 0x35c2404335810e 0xd2e2bd8e968677) (w 0xea4102812700b9 0x49e08482e51886 0x4241758a7b0179 0x9ec03c825702a6))) (q (q (w 0x385c0938bd8817b 0x2f413d815302a2 0x7dc17f8260824f 0x3884007827b017a) (w 0x2ec205ec109024e 0xf843fd4109801a 0x1e34552874109ea 0x15dc52285fd0f1e)) (q (w 0x54e6548856824f 0x21f2066c0cd0439 0x852102c837072a 0x298444042578d96) (w 0x852130c49d0946 0x259430842ff83f2 0xd21a8c1830012 0x1424177856d021a)))))) (q (q (q (q (q (w 0x6640cf827d04ba 0x9243d18835105a 0x1c421b40358216 0x67e02d83388217) (w 0x33e219cc4c7198d 0x1b5c1108369018a 0x292a0bfc11902fe 0x95c1d04221890a)) (q (w 0x1fbc5c58b6e86af 0x7940f182f686d7 0x2f6c5f38e9a85ef 0x1ec03b818286e7) (w 0x9a419083fc8307 0x348418986bc86ef 0x15dc27288468627 0x3aa40ff437990fa))) (q (q (w 0xaa431c84ab094e 0x1e043c382b11512 0x52443887b71342 0x258c0b2842108c2) (w 0x7e4d9801e8553 0x7c1becb0510e1 0x1fbc00d401f8586 0x7c3c788070c2a)) (q (w 0xaa444180330182 0x2d4c30a8806803f 0x7c1548883087a 0x7e41a82c306fa) (w 0x7e00f814110c9 0x24bc2178ddd10f9 0x211c18b8d210d7a 0x352154c835003e)))) (q (q (q (w 0x26021bec421003e 0xa04438410d821a 0xddc26e80bb106a 0x3041908269003e) (w 0xabc00d837d0066 0x303a05dc01f108e 0x9a405d887f16be 0xdf401980c10642)) (q (w 0xaa40a440bb8036 0x108401980c10176 0x20d205dc01b06fa 0x7c42382819a42) (w 0x30d45cc80c08553 0x21c424e873b06d6 0x1aa449789b90c02 0x219415486c10d7a))) (q (q (w 0xb0443f84dd0176 0x211c1578379063a 0x302154c01f0036 0x21c42b6836b070e) (w 0x1aa449789b90bfe 0x211c15786c10d7a 0x257c140831d003e 0x137405d88650552)) (q (w 0xde418e82c110fe 0xaa600f801b108e 0x8cc43e861716d1 0x219400d82a91106) (w 0x7dc14240bb8176 0xb0631985e08553 0xa0a072c4e101c9 0x301417c8119047a))))) (q (q (q (q (w 0xaec54182c1185a 0x29cc4c08407106a 0x1e1c57e863b0c72 0x1edc2ef87830f0a) (w 0x7c423825d0aa6 0x17d450381668507 0x1aa46a9839282cf 0x301438186c110e2)) (q (w 0xcc0608311106a 0x2ec14188830c2a 0x2ee00f884704ba 0x1d6431c83110501) (w 0x3042a2825d0b5a 0x7c423800d0066 0xa0c44180bb10fe 0x16b40248634803f))) (q (q (w 0x15bc3fd851f172e 0xa0600186d28177 0x13ba141c9a110f1 0xaee0c285c111d2) (w 0x257c24381f5016d 0x44c0eb40b7891e 0x123c4af84871a2a 0x145c62588448227)) (q (w 0xd442c888750a8e 0x1844306832b0ada 0x127c24e801710e6 0xe420ebc00f003e) (w 0x127c2ee85110a2e 0x75e0eb800f003e 0x12a42ee8511026d 0x7a09bc1d70036)))) (q (q (q (w 0x12a424f801b001e 0x218a0fac87503af 0x312c15388450ab6 0x75c25288730f66) (w 0xd442c881f5003e 0x5c308860d0656 0x5e24e8b5314b2 0x4dc00b8ae30369)) (q (w 0x299c1c840178aa6 0x75c00b81370bba 0xab467a88328583 0x4dc007801b0baa) (w 0x75c00b80c10aa6 0x4dc56b8b52826f 0x4de24e81f50582 0xbcc610846b02e9))) (q (q (w 0x5c06085530583 0x7c09b851b001a 0x5c0e54321801e 0x6c09b851b001a) (w 0x4de0eb8844802f 0x5a0e5c1d710e5 0x3c30b40178642 0x285a00bc0170bba)) (q (w 0xb04060817504e6 0x3400f85dd14da 0x5c5a9803f03ea 0x29470943218586) (w 0x5d413982ed050a 0x65453682c10182 0x7c2ee83210322 0x2d4c01f81f5001a))))))))) (q (q (q (q (q (q (q (q (w 0x444f84175802e 0x5c5a9803f03ea 0x237c0a08b568023 0x232413980110522) (w 0x27c416087810182 0xfc0fa800d0a9a 0x5d423482c316a6 0x330a008c017003e)) (q (w 0xa8a0bac4f70112 0x330c00082ab085a 0xd02000c18d0ebe 0xbe410685b309a2) (w 0x15b4309830f0002 0xbc0de849d02ea 0x1e0455286a90e5a 0x1a3433587870c72))) (q (q (w 0x1e0c57e834b03fe 0x440e585dd0506 0x12842528b530aa6 0x7c24f8017003e) (w 0xabc1a14001802e 0x15b4309830f09a2 0x2bf431c8a731302 0x154c2ef87830f0e)) (q (w 0x409b825d093a 0x184a000c01716a6 0x3c02f40118306 0xc3c1c58380802f) (w 0x31fa0bac60f0926 0x15b42c98313042e 0x5c41e83cd02ea 0x144444581a30b9a)))) (q (q (q (w 0x145c42782af04ba 0x18e40db810e82eb 0x292423c873d10be 0x60e41e884f1116) (w 0x2a94671893b09f1 0xd1407286c10ede 0x9cc46e82ed0602 0xc441c540e5821e)) (q (w 0x15b407280c10702 0x222c0d183cd0306 0x213c157825d0a22 0x39623081750a2e) (w 0x68c0608def0701 0x39402f4175855e 0x145c0ea40e5801e 0x39453685111116))) (q (q (w 0x3c1ca801e81cb 0x5e21780168307 0x11da0bdc24502f5 0x63c05d41b7802e) (w 0xd1c3428a9d069a 0x1cdc3a7874502ae 0x19844da8681066e 0x9045f541d58d92)) (q (w 0x1d3c27a8a9d069a 0xb0c0db41f58e6e 0x21e20dbc0e50bb2 0x6dc0c1c4610306) (w 0x149c39e41b7907a 0xd8c08784f905da 0x17c0d1800b02ea 0x6dc007884f0076))))) (q (q (q (q (w 0x5c072883d1116 0x20f40c180e5126a 0x17e1d6853c802f 0x2aa027c017009d) (w 0x13e027845f002e 0x19e07880670429 0x2ae2b689bf0019 0x29c421383590279)) (q (w 0x1bfc4d989370f1e 0x13c00b822481cb 0xe640f18222802f 0x4a40b4404f873a) (w 0x145c2ee809e81e3 0x177421080d4813f 0x45c07c409f813e 0x25405c40d5812a))) (q (q (w 0x109c2378a831736 0x1e1446486a30c76 0x2e620787810ef6 0x16ea07cc17d1a91) (w 0x4600885091142 0xec28884610851 0x114c3038110822f 0x4a65d4846106e2)) (q (w 0x6c208bc09f022e 0x199c47d821d03c2 0x2e404a819b0cc6 0x7ec5cd8c650692) (w 0x1974213842508de 0x23243a286a30c76 0x1e043c1877b0f0a 0x154c00689a10326)))) (q (q (q (w 0x4007801f081e 0x2e604f803f022e 0x137400880f90a11 0x86441640118b16) (w 0x2e6c04a8c650336 0x109423781fb1506 0x2324351863b084e 0x1e043bd87850e5a)) (q (w 0x7c20780111342 0x45c000809f001e 0x64a008c5110172 0x8542b784a50742) (w 0x9041a681f50dd2 0x9b41ac835b0006 0x5c45528afd02ae 0x1e0c4a48ac91016))) (q (q (w 0x26842a9802f0f02 0xed44164095881e 0x13544f8820a8173 0x24dc464871d0f02) (w 0x14c0fd40f98002 0x18ec0b681871736 0x154c3c1878515fa 0x27c007801f1342)) (q (w 0x2fb2029c0f90002 0x134c0fd840314d2 0x45e2b6805281f3 0x3c40dc879b02a9) (w 0x38c1a4825281e3 0x11b423781fb1736 0x1a8c31d8427084a 0x1dec3c288c91366)))))) (q (q (q (q (q (w 0x328c2f183b10f02 0x38e163840f05da 0x2cac17180f10551 0x9cc000801f01c6) (w 0x108400787db0a36 0x164c2c880090656 0x112208bc09f022e 0x17441ea413d9192)) (q (w 0x89c29e83c10ca2 0xa4c494805b03ee 0x2c41a9828f050a 0x38c09e8427084a) (w 0x103c210851b0fb6 0x9cc000800f003e 0x14a071c117013e 0x302029c0e3001a))) (q (q (w 0x253a071c0531cb2 0x30407181fb15a6 0x2122029c00100a6 0x1e8c04a40e3812a) (w 0x44007801f106e 0xd8404f8053087a 0x134411e8342822f 0x74c2d985ad055a)) (q (w 0x2c4081808d051e 0x325c2a9842716b6 0x1cb44648afd0c72 0x154c3c087830f0e) (w 0xbb417d82f91342 0x7c25284a1081e 0x11846d6809f001e 0x38a09ec11700a6)))) (q (q (q (w 0x10aa071c5531302 0x2cc200ac019002a 0x543c38639012a 0x178c20787811192) (w 0xab445b829082ab 0x154c07184d102aa 0x543c18afd0e5a 0x103c2f187811192)) (q (w 0x10f400884270162 0x118408b8dad12c6 0x178c3c088c900a6 0x3c00f840f027a) (w 0x3a2c4d04011813e 0x24c1524015801a 0x289450c8a4e80a7 0x27e2c982168127))) (q (q (w 0x38e0d583190545 0x45e423800f10a1 0x35209ec1a510d5 0xe7405d41558cf2) (w 0x16ea0b4c7fb06ce 0x9454c417582f2 0x9ac151417d86b2 0x27dc44041838f9e)) (q (w 0xdb4200419b803e 0x241d380608347 0x1860fe81f70102 0x2dbc54080c50131) (w 0x3160dc87c48103 0x6960ac80c701c1 0x44a0d8cafd0fd5 0x9440cb41138922))))) (q (q (q (q (w 0x138429b83f707ea 0x12ec0dd8714836f 0x14ec16b831483c3 0x13742c588d1070e) (w 0x82e2a1854510fe 0x5e410a834d10f9 0x38404e85bb083e 0x20d40b281a502b6)) (q (w 0x108413987c50162 0x25cc3b888e115fa 0x7c44085c10ee6 0x866632835c834b) (w 0xc366865f087e 0x203c0c1809d043a 0x83c0d288570622 0x2f9452f84e7030a))) (q (q (w 0x2bf44bc84210f6e 0x18ec3b488bb0ee2 0x17043b586c90ee6 0x2ba0d2c01f1102) (w 0x9d40388293175e 0xc443b586b3030a 0x1da445d880f0186 0x5cc10e42258b82)) (q (w 0x58c07d81d1059e 0xd0a07dc5550aae 0x13ac10780fb0c6e 0x25bc407809d044a) (w 0x22ec35989790622 0x18e43b9863b0ed2 0x17043b586c90eea 0xc3c0ca83a4813b)))) (q (q (q (w 0x257c0fb8b290046 0x9cc10586b910fa 0x21fc3ed809d10ae 0x1edc0d285430a8a) (w 0x22142e087691176 0x211a04ec01f1102 0x205c0ca83d705ce 0x840fb81ef0046)) (q (w 0x21fc43e895f0106 0x155c2a2820b0d72 0x238457e87b70a86 0x17043ba86390ee2) (w 0x8e181801f1102 0x39c34786430071 0x6f441a818d02ca 0x28643e28d110162))) (q (q (w 0x25cc0118a5f030a 0x17043ba86390ee6 0x8e181801f1102 0x39e05889fd1069) (w 0x6144af804d14bd 0xa6c07387c5170a 0x9a442b8023061e 0x25cc04e826704d6)) (q (w 0x220444285c10ee6 0x7c44082b3003e 0x1360cd88828047 0xc4442b40238046) (w 0x7c5278880813b 0x1c641a581c681cf 0x50c03a84bb10fa 0x1034548849d00da))))))) (q (q (q (q (q (q (w 0x3840618aa30292 0x39c0c282930162 0x1dc457e8165057e 0x20d451c877312e6) (w 0x8c432801f1102 0x1840d1802c80db 0x2aac08f83e70012 0x54c4ae808303fa)) (q (w 0xb4418788570516 0x100c2d483450686 0x2a4426d887f093a 0x1b42aa82110a8a) (w 0x59415f88850f6e 0x1dcc31d876b126e 0x20d451c87750c72 0x1774011801f1102))) (q (q (w 0xc0c04e833e8047 0x59415f802305da 0x20d451c87750c72 0x782011c01f1102) (w 0x31c54184db07ba 0x203c30e83430462 0x9cc42b831112de 0x22ec0b282bf0046)) (q (w 0x18e43b9863b0ed2 0x220441a8a390eea 0x14a011c04d003e 0x18e4573402d812e) (w 0x170c3b987750c76 0x59400f8881057e 0x13601188350bfe 0x24bc026831d0045)))) (q (q (q (w 0x220441a82bf123e 0x15d474b401f803e 0x2c5460180d28047 0x19a434981ad00ca) (w 0x1074151880f0482 0x1b2445d8639082a 0x1dac3b487751706 0xe64111404d84d2)) (q (w 0x6c44b4053873a 0x1b6060885c80c3 0x25e0ae831f067d 0x4404ec033002d) (w 0x29c41a980f881a7 0x1e4c46489b30c76 0xba2070cc8f0f1e 0x2aa073c52d01fe))) (q (q (w 0x2c6c2fe80ab86c6 0x1c7c38d89b3125e 0x13742c5806281f3 0x38607081fa80c7) (w 0x26cc31d8c7703f5 0x7ea07dc7810f0a 0x1e4c4d9863b189a 0x328c099411f8f1e)) (q (w 0xf141e1843a8267 0x50e29b81971946 0x328a0a9c3e718d1 0x66e0cb853d19fe) (w 0x66c0fb82d30509 0x2bc0a7814302a6 0x9cc2f28aef0486 0x53e22f83888287))))) (q (q (q (q (w 0x1854138419b81b2 0xcac19480308347 0x32341e2843a8063 0x340402e41a5875a) (w 0xb540d2853d19fe 0x29407f814b02a6 0xb8416f85e501ae 0x33fc29e41a58286)) (q (w 0x35c0d28499074e 0x52c0a98b8f01fe 0x50c17085e5014a 0x123c051805e834b) (w 0x2e3c0d281a31162 0x35c05280ff02a6 0x50c170814b0bca 0x2ca424c8b8e80bf))) (q (q (w 0x2bbc02f805d0b72 0x28e02f8b8f0c06 0x28c1e983c50a79 0x29417540a3971e) (w 0x2884051814384e6 0x35c17540a380be 0x2884051827b01af 0xfdc19d40a380be)) (q (w 0x2f46928d070012 0xa120a5c1fd03ee 0x28840fb80a505b6 0x2ba0a9c0a300be) (w 0x17403c82430336 0x7dc0a982e5025e 0x66e02f8a210146 0x68e02f8a2100e1)))) (q (q (q (w 0x184c00d80fb0bc5 0x53c06181af0002 0x5c0cd81a3015e 0x7dc097895f00ba) (w 0x2884051814b003e 0x17c0a982e505da 0x6c08f89b681f7 0x30c06c81510c26)) (q (w 0x2884051814b003e 0x117c00b800100be 0x28c12180ae8147 0xcc02f8a2102a6) (w 0x17c51080fb0216 0x7dc57640a384e6 0xb6406b8498815f 0xc140fb805b0bca))) (q (q (w 0x17c6b7805f015e 0x2bc0a1873a815f 0x2be2f2805f03ee 0x35e13d8ac115dd) (w 0x2bc02e814f014a 0x2962f280a300be 0x179405280ff01ad 0x35a052c0a300be)) (q (w 0x80a02fc0a300be 0x2bbc26e80a50066 0x17c08283e70036 0x39a02fc0a30bca) (w 0x329c1ba40a38b72 0x218c5448830814b 0x6d4057c1490002 0x17c01980170022)))))) (q (q (q (q (q (w 0xdc18d801c81af 0x7fc04c8e46806f 0x19fc1a6841b083a 0x1ebc07180370aa6) (w 0x2a9435480d7087a 0x178c3c18afd0f02 0x7c01980170022 0x85201bc05f036a)) (q (w 0x28640ae81630592 0x178c3c38639003a 0x13e41a38024803b 0x7418d829903fe) (w 0x1ebc01b826b04da 0x1cb4273802f0042 0x1e045528553069a 0x219c2f1878315fa))) (q (q (w 0x5c008805f1006 0x5c00887bd0066 0x43a00ec05f0066 0x35c01781851a52) (w 0xbb41398033002e 0xf2458b401d803a 0x7443481b50036 0x210c09480ae805f)) (q (w 0x27c43c18afd14e6 0x6d4017800d0a8e 0x34c04e801d10d2 0xde20a867e805f) (w 0x211202fc141005d 0x29cc057c82d01da 0x154c54586ff0e9e 0x7c00b805f085e)))) (q (q (q (w 0xcc00e800d001e 0x6c251818a80bf 0x35e019805f002e 0x2e240bc80d907bd) (w 0x2f428885bb1af6 0x17c30b80d7003e 0xbe019802f04e6 0x17e175814d18b5)) (q (w 0x312a05eca9d02d1 0x34c43388431602 0x7400681a1005e 0xbc205801a81af) (w 0x17a06cc01d0aa6 0x9cc2dd81350302 0x10e419c8031001e 0x1e0439684e706a6))) (q (q (w 0x154c06c845f0bbe 0x27400e802f01ae 0x21cc15b88368063 0x21ca02fc02f0062) (w 0x3c0178031040a 0x17e2de805f00c2 0x55c35180890175 0xe74405826b0e8a)) (q (w 0x1e0c3bd874f0736 0x2684545819303aa 0x5c1198117082a 0x211442587a70066) (w 0x740188c4b026e 0x74006805f0842 0x17c0198a6c80bf 0x2ea02fc141003a))))) (q (q (q (q (w 0x6ac3a286a31982 0xe741358299052e 0x1dec35f874f0736 0x75440580150f06) (w 0x2d5c4f88a8b0326 0x52400b8553001a 0x21a43d781b5003e 0x17c0178867003a)) (q (w 0x5606980330062 0x31245b78b9f13d5 0x7600a80c104d2 0x5406087c1101d) (w 0x7c62687071182 0xdc3a8402f8282 0x9a42a2800d14e6 0x50441680150182))) (q (q (w 0xbc00f80c91072 0x75c0c5801a805f 0xf1c05c4031802e 0xc401f87c11342) (w 0xbc00a80c1002e 0x14443e080348063 0xbc26e843d0282 0x1e3c3ca86390d52)) (q (w 0x92c00a80c1138e 0xc402586150036 0x179a017c02f002a 0x29b400680170cb2) (w 0x6c00a80c100e6 0xc621e8107001e 0x2ac222402f805e 0x10f407280f901c2)))) (q (q (q (w 0x8fa019c51103ae 0x19fc3d188390622 0x59c176826908ca 0xcc030861500c6) (w 0x3040a481d70b7a 0x144421e802f002a 0x6a019c031003e 0x24a42ea861516d6)) (q (w 0xc40a481d70066 0x144421e80150182 0x1bcc4184033805e 0x75c00a80c10066) (w 0x10f401780310292 0x5c0088bfe8063 0x30421e802f0062 0xab41da402f802a))) (q (q (w 0x30443188330ece 0x5c008802f002a 0x2f4c4184031885e 0x30400d86171712) (w 0xce00b8011002a 0x54060831106a9 0x294a01ac0170022 0xac40b28ea905fe)) (q (w 0x6642b680a4806f 0x24bc0f889c31392 0x30436086bd0d52 0x13b201fc01b002a) (w 0x3c438f82950e5a 0xd6c2aa8d1f09b6 0x294c01b82ed080e 0x13740208079007e)))))))) (q (q (q (q (q (q (w 0x2d5425684af00e6 0x5941588a93093a 0x5044318833065e 0xb0c05686150036) (w 0xc400a80c10f66 0x15b46534037805e 0x7c445584dd0332 0x7c354892f00e6)) (q (w 0x348418586c10d7a 0xabc18b825d0bf6 0x211441980150182 0xfe0178031006e) (w 0x10628f82f70a39 0x17e69081b10d85 0x211406088330622 0x1f40068875006e))) (q (q (w 0xbc0188615002a 0x10bc2de803f00c2 0xc65a98b6a805f 0x7201bca4d0039) (w 0x1f0401b401d9552 0xde00d80150496 0xd8c5978c090f1d 0x6c00584a305ba)) (q (w 0x121c30a85cd003e 0xec231802f0096 0x1fa005c0150282 0x804019403f802a) (w 0xfc0cf81cd001e 0x90c21c876f0016 0x1f6c08581410f82 0xda005c27508c6)))) (q (q (q (w 0x25fc05740018002 0x30435489b3064e 0x3c00f8449002a 0x3632000c0170002) (w 0x185400d824b003a 0x2c01780150096 0x2c00081410f82 0x1ef2005c02f0282)) (q (w 0x7600b80350022 0x201c30a80310035 0x1ef43e0840f160a 0x7c00a80c1055a) (w 0xbc0058007003a 0x6c2518b6a8063 0x103c00a80c10c2a 0x128c5af86008067))) (q (q (w 0x9a400f801b0496 0xd5a01ac0150182 0xdfc47083590042 0x61c1d980f50cc2) (w 0x1c7c236846f09a6 0x304134867f0e1a 0x12d201bc40f002a 0xdc42488370622)) (q (w 0x72a01bc0150182 0xbfa01fc49d025a 0x1e9c19f8ea9172e 0x20b2031c31302ca) (w 0x1b043a880631286 0xc3c127803f0cfe 0x1294592860d14b2 0x15c01b849d0942))))) (q (q (q (q (w 0x540608269006a 0x7400f8033081e 0x146c0198807000e 0x1c00f8031003a) (w 0x382200ec02f0016 0x11844b18843117a 0x20c4188847310c6 0x9a4018801d10ce)) (q (w 0x3040058007003e 0x2922005c02f002a 0x1aac470801d801a 0x304134800b11aa) (w 0x30418887c1002a 0x18d45eb4031802a 0x1b4c4bc874109ce 0x106c20e800303ea))) (q (q (w 0x23940d4847303aa 0x212c188800d0a8a 0x1f0401887a7105a 0x5406082690016) (w 0x5245ab81228007 0xb0c0a08b051062 0xe23380150006 0x41348cb3127d)) (q (w 0x6cc2a982ad0496 0x6c0a08463002e 0x304007800700e6 0x6005802f002a) (w 0x139c1b184611529 0x26d405785450b56 0x3401d801d0a42 0x2a64394867f0ea2)))) (q (q (q (w 0x1a04341866111c2 0x30413485b71182 0x103c005802f002a 0x76000801f0006) (w 0x201c30a88ab0035 0x9a433f878f003a 0x3420780150182 0x7c0018011002e)) (q (w 0x21ca000c00b0002 0x2c1400383bd195e 0x30413482c30282 0x3402f4003802a) (w 0xac40018849110e 0x30400088370622 0x6005802f002a 0x102001c00f003d))) (q (q (w 0x10544f5400786f6 0x3600080ea8017 0xa3c14981950589 0x3cc029400f8002) (w 0x1f0c42e888f01ee 0x8413f40118002 0x5e000861a802b 0x6e00082b303b9)) (q (w 0x7610b8609161d 0x140a017c0a30b75 0x2e0c46a841d043a 0xe5441d40318d92) (w 0x11c2019c00110ee 0x444440358742 0xfe000883a806f 0x21da029c00110d5)))))) (q (q (q (q (w 0x444a40578002 0x18e000888e80bf 0x1f0a039c0010c31 0x442640798002) (w 0x1fe00082c480fb 0x2832044c0011a21 0x46d0409d8002 0x2960008e228147)) (q (w 0x582055c0011a61 0x401e40ad8002 0x21e0008086807b 0x982057c0010669) (w 0x419840b98002 0x6000813c8177 0x18c5598e2911f5 0x7a060c47f006e))) (q (q (w 0xacc03140c988f6 0x35e26f83e481a7 0x30aa06cc2790225 0x16c3b040e1891e) (w 0x39600c82bc81c7 0x87a073c0190591 0x359c02f40eb868e 0x10e021804681e3)) (q (w 0xb9a023c2090091 0x122c00f4049855e 0x3ee243801e81f3 0x7a07fc48d003d) (w 0x120400f410588fa 0x43e23383ac803f 0x3a7a089c05b0d21 0x11402141178036)))) (q (q (w 0x11611780468087 0xa8c0d48a190061 0x13ac2aa835c8063 0x874366803109d2) (w 0x22ec4bc82a30352 0x2e0c3ba86390ed2 0x1dac364841d081e 0x11e14f80318b82)) (w 0x1b7412081a7038d 0x8fc3690dae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1878117600899850290),(1,2089050),(2,16980213949),(3,4036897683232130972154737435432025799155458052),(4,13825851550),(5,767592345487607837058465947704),(6,2080894),(7,103366039806100),(8,579412157863798495400436187163),(9,18790940677),(10,108202919603124119625940996),(11,2105596),(13,57),(14,636378257884660029478548234418),(15,120959836307546),(16,24025817135),(17,202317388144687),(18,218257487716356),(19,777511577262194832877031866391),(20,1032557456617333676487611973656),(21,1040456322922045591),(22,1396149973103583251),(23,71637525628660968320155805),(24,36573806482483371412176900),(25,14362280027),(26,7018530795329298214214326133735450),(27,15436021862),(28,17717067785),(29,1376393),(30,36270652577777240387076114),(31,983064),(32,7342504655975492619816148031209476),(33,1657520383324430375),(34,57495702826147462303601497234519375876),(35,299612622704476753711516016644),(36,911220585857580376627039510532),(37,140754468823253),(38,7646720987850044025645313890205700),(39,2170443155347414701820859834843140),(40,66524614721561),(41,14228062292),(42,210015244476503),(43,14362280022),(46,13691617436),(47,16912449656),(48,17046683768),(49,15704457322),(51,14463967798671241338958),(52,222656339492894),(53,8121049124),(54,12483231802),(55,25636626479),(56,14295515285),(57,2105598),(58,127008492937366),(60,983045),(62,11275272232),(63,1515688),(64,421971238565678108005770425813074329149444),(65,9408897926870947217567),(66,23576857594774246886965252),(67,12483231795),(68,103366039765156),(69,9408897950511454011578),(70,2878034376010418585604),(71,1396182409099395094),(72,1327123),(73,1441218405373247533),(74,4612149939222558187524),(75,1441221703773913119),(76,31132717844411217835343876),(78,1053944571949957176),(79,1148549312391405783),(80,127242468005662085500534803),(81,139654890045560),(82,17046634559),(83,12013813909),(84,563009333156814898),(85,140204645793982),(86,1612417324895109158),(87,227061634367570),(91,9335115480016541622435),(92,9335011879076861247583),(93,14362280031),(94,275403362966188375526665668208827506040904809997238276),(96,8634112124237407567914),(98,1139527266507980955),(100,122060556288090),(102,117571245988247781886844932),(105,15704342585),(106,1270046982769172501),(107,127008022798499),(108,1139532216055324835),(109,12988048108997702787093),(110,999917328065126558),(111,199020128329802),(112,139102651064525),(113,102815948292244),(114,3136257265096450080786),(115,14499451614501533876242),(117,3763514136291501989957),(118,188022595969049),(120,138554169589796),(124,139103053652058),(125,139103053717594),(126,856686849419555600068040286212),(127,139103053258842),(128,1148548761762652311),(129,1747438439814627332),(130,122060555894874),(131,1925351),(132,128651384258671),(133,120960776315042),(134,61150978444593087590208488353030283268),(135,113263389532251),(136,9408911461311745548457),(137,1139531663950586004),(139,1261125555890634772),(140,1769956437951479812),(142,1441185969377509405),(143,7261357679750173933691630566653956),(144,8121049167),(146,112162871017627),(147,572016533485445199),(152,1071983718196175017),(153,1067470223366906040),(156,12617996332616565383199),(163,106389567794220720227450884),(170,1769946541407297557),(171,233653469503535),(173,153937466564628),(180,33618574564460443728468169660059800596248065753092),(182,23623065631),(186,127007888654485),(187,45083936620582),(188,127008828465301),(189,11476992167),(190,15238798580670903394308),(191,80076315075364727422707486495309399190658835261104132),(193,13135477955743474712611),(195,23623065679),(196,1823999633479925764),(198,1315075283132653602),(199,202317522362413),(201,4612172458870298001482),(203,103366643761306),(206,15638257863),(219,71032767692556661113192635),(220,14228349077),(221,220457316237342),(223,1468220762757849157),(224,66526561083442),(225,1071983720075550889),(226,1058449279075770522),(227,224855362748446),(228,66526561083412),(230,1067474619668471956),(231,11584834533905444085786),(232,213312570884100),(233,213860246470686),(236,13135522991739748417581),(237,58829577011277),(245,1342130966160039973),(247,9408686257138100986029),(249,492746814049868006792061154962635462164484),(252,1769956439092584452),(255,217708537167902),(263,229252805451826),(265,1472723262739357762),(266,215509513912350),(267,140202699579566),(268,12987967045853476593730),(269,1153061707843297467),(270,1751936541212688388),(272,3948067136624082173993),(277,140201558532283),(284,225330175238654026754770034692),(285,25636626523),(289,15772328085),(291,58827831894057),(292,11437945198278921879590),(293,17047175231),(294,70126220951346671775310022),(298,1823994135250616324),(299,181974409265182),(300,1333096279047479334),(305,2988579729715075710980),(306,14027440332),(311,117661972283475),(314,179),(315,1751956335375212610),(318,175925887459369),(320,1463706165060976644),(323,2804202359321729925138),(324,8376907545761727824965852404867076),(325,37479504587904174327562244),(339,4612181473215975243780),(346,65304815857148778797689194101604581380),(348,6937351643847034716768312593014788),(349,743160466217926712),(358,9408911461311208661161),(378,1058472920252842042),(382,215511728971806),(387,128654538793125),(390,1783477685348655150),(401,210015244214303),(403,1396242342684868710),(409,112162736734356),(412,140202162692303),(421,202317388111919),(422,1657521482702315599),(423,572017632728301606),(430,1459212463857246274),(435,13355929156956256428111),(436,1468220762757849154),(439,1148539415243096220),(441,3468397758507422818329),(447,46734747664434),(450,170432422961190),(458,6107619353),(463,1139539913106489500),(469,572015982387306518),(471,188022327492639),(479,15385070990219155161156),(486,16912449569),(487,231457197563986),(488,959370087072415906),(499,140203773485214),(505,139654889177151),(511,139103926190237),(524,4464494916889773056025),(544,9445881505704557863063),(552,563009333156831282),(556,56826565858343750584852921065794584580),(575,128658296529007),(577,13356577745123197026346),(585,1153061708313059515),(600,1135035764393869423),(731,28991701042),(739,3080313),(794,178126521458757),(796,3547457),(797,3514721),(816,28454830130),(826,3547417),(831,28253503538),(835,3547451),(837,1769938845497073698),(838,3252517),(842,3449129),(849,3383643),(852,3449143),(856,3383611),(857,3416379),(859,3416411),(860,139104060407995),(868,27985068082),(869,3219787),(871,3219781),(872,3318085),(874,3187015),(876,122060219670551),(889,423386199232045081),(896,46734747664420),(918,3449189),(927,3383659),(928,3416427),(930,3481963),(946,270248416456818729),(950,13893099706),(973,10872873109),(974,27985281092),(982,1486237360290619461),(992,1376313),(994,139100771614868),(996,1148547113099509926),(998,846779546229661850),(999,195720317820963),(1000,12617973923),(1005,1925283),(1013,202317522362409),(1015,210015244501051),(1025,15772475579),(1029,1024068),(1031,170428262187030),(1103,68726859595856),(1109,210015244632123),(1113,3375225),(1114,3137657),(1117,3383607),(1122,196819762864166),(1128,15772475570),(1134,1148548761293119647),(1136,3481959),(1138,4058747601066339483686),(1142,140754468577483),(1145,195721459228708),(1149,199018987479082),(1152,1342104578082299938),(1155,3383655),(1156,186922681647171),(1158,186923084324869),(1162,1040455773166313638),(1163,27985068091),(1168,544996034964029478),(1174,66527836299334),(1175,3383679),(1176,572023680512278584),(1177,572023680042254392),(1179,3416405),(1184,210015244476478),(1191,25502392379),(1193,572016533485371440),(1198,104466222637210),(1199,139103053717676),(1200,210015244378174),(1209,3514649),(1211,127008492937429),(1212,3416421),(1214,210030344265807),(1223,210015244443710),(1228,23624032288),(1232,3113085),(1235,190221619224602),(1236,106397278542245781333016608),(1240,3383639),(1241,3449175),(1250,66526158405700),(1251,210015244443707),(1252,945879890288464348213743673400),(1272,25502392427),(1274,1396185707433099302),(1275,1024121),(1276,8120729636),(1277,1071983720075411625),(1283,15906717853),(1292,1441185969377484837),(1294,23891632196),(1305,572015983461122086),(1308,25233924121),(1309,1053958869560975444),(1313,128658296946850),(1319,8121057316),(1320,1441185969646010393),(1322,210015244476475),(1333,210015244607582),(1334,16913350765),(1335,193520154107984),(1345,23623090201),(1347,22884892697),(1348,51682885648409),(1349,27985420396),(1356,27716632626),(1361,544982289659396116),(1362,3449191),(1363,1269911),(1366,69827109437531),(1373,1148547113099706558),(1377,1720444883825385559),(1381,193521496465502),(1382,196819762864198),(1388,8389599288),(1389,8120844338),(1395,12987949040799339446304),(1399,1851579),(1402,1144052859253768250),(1406,3481969),(1408,128657088421972),(1411,71938096822548198619160739),(1422,1071985919434211494),(1424,25636626463),(1442,9408767322481753350302),(1443,109416420787296005668913194),(1453,186922681647181),(1463,1396185707433099286),(1471,1441218405373280297),(1473,229254281846834),(1482,1153060608599883932),(1485,23623090205),(1507,15384863813639971684378),(1510,1035944471051493460),(1515,199018987479114),(1520,23623090253),(1523,2892123),(1528,1540282755446251587),(1530,68726389440559),(1532,120960709206212),(1539,11584834534455803854867),(1541,1153061708111732943),(1543,210015244607550),(1548,69826169782340),(1552,68726724976666),(1554,1558297154224300058),(1566,8744810636617775857818),(1574,188022595969046),(1583,25636626511),(1596,1720444883825385534),(1600,188022595969094),(1611,23891640325),(1614,140754468823260),(1620,139100973129898),(1630,68727597391928),(1634,68726859554886),(1648,9408839380075791401135),(1650,999917878961750165),(1656,9335124487216131555484),(1671,1724948480298278938),(1680,175926021529625),(1681,140754468831445),(1683,544985588395606036),(1685,1148549312122437783),(1686,69826169618494),(1698,1148544913002635438),(1704,12987768866575594233864),(1705,1153061708111864023),(1711,1558295504554115098),(1718,1144052858179518559),(1724,1603420021513486404),(1729,13356478654934936109130),(1749,121507981590685),(1758,1053944575909773375),(1759,1135009369202589759),(1767,1486240109874995269),(1779,1657393389731930160),(1782,1613949),(1788,8633923006041897058458),(1795,138550948364351),(1807,572025879535648830),(1813,14094267337698205089876),(1817,68724980146226),(1830,116559172567189),(1857,77077655112609079869554862),(1864,131407344877727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475784 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2d40e381d102ad 0xda408f86dd0daa 0x349c4e2835902da 0x1dcc31d877111c2) (w 0x2b2c273411f8b82 0x48e17e86cf0432 0xc342238bf10199 0x1054344868d03a6)) (q (w 0x4a66268832819b 0x852096c54500c5 0xb2c16781f901ea 0x58c0ae8084825f) (w 0x180209ac33f010b 0x7c05c80e91a1e 0x1f34183401f81f6 0xa340dc80b9832e))) (q (q (w 0x2a1c2124137851e 0x11b45f384d4827b 0x6e47268df88283 0xf2c1f882648287) (w 0xdc44bb803b071a 0xf201dc45d17f2 0x15a068c0d1019e 0x6ac1a7414988a2)) (q (w 0xf420a5c3250b12 0x14a0a6c5b909c2 0x72402f414f949e 0x54e126845282a3) (w 0x441788c070079 0x147403c80410736 0x18c096851f03ca 0x23b4092415780da)))) (q (q (q (w 0x17dc11480c9020a 0x13c28f40c98be6 0x146c09680790a3a 0x10dc09585f8809f) (w 0x290a082c05d12be 0x2c1c08880a7814e 0x49610b86090c0e 0x3514095c5970221)) (q (w 0x7b4053416192ee 0x85c12f8111024a 0x3a4408040a78c0e 0x11744bb845519ca) (w 0x1c400287d08203 0x29e07080a700fe 0x402082c5690209 0x65414980a7814e))) (q (q (w 0x38413a8105000a 0x15bc472410188ba 0x9a403180370622 0x22ec24f82b8820b) (w 0x129410a41119362 0x59e2518930824b 0x4e2046c15f0119 0x1cc2fb4139828a)) (q (w 0x6060bc800e82bf 0x1b40b18041003d 0xbb4181833f012e 0xd7200fc31d00f2) (w 0xd0c2738183008a 0xe741cd839902ca 0x7c2fb80fb007e 0x1e400d842100e6))))) (q (q (q (q (w 0x34b41cb812d0bf6 0x1adc3c786a90e5a 0x1d0447d87950c72 0x18c18e8c0f0f1a) (w 0x1fc3e8401f8212 0x17dc22e810b0202 0x25e00f8061008b 0x25e04b80e10009)) (q (w 0x44c02e835f0875 0x1b40ad82730162 0x105438386f30cea 0x25c02b80bb01da) (w 0x1841ff8003007e 0x35147414097803e 0xce40f7822b042e 0x440e7817e8227))) (q (q (w 0x2f5c1b38b830732 0x4b403c86b30e82 0x58e036831100c6 0x135c06382f104c5) (w 0x1afc38e880f067e 0x6ac0d481630d4e 0x59403c8037020a 0x1b41888087072a)) (q (w 0x4162208454818f 0x4142b7849d018d 0xdc110807d0202 0x21c03683110302) (w 0x117413a85bb0226 0x6c01f839500ae 0x7c030800300c6 0x25c4af8309040e)))) (q (q (q (w 0xccc0c8802e803f 0x158409980bf00fe 0xc0c13986b9073e 0x105405d86f2805f) (w 0x42a04bc03f00ae 0x1b404b845d0fb6 0x12c0398003005e 0x90c149402f803e)) (q (w 0x5340ca807e812f 0x17bc13a85bb012e 0x7c025802f12be 0xbe18e8c0e803f) (w 0x138a02ac05510ea 0x1de03d8077168a 0x32023c047101d 0x1da449780fb00aa))) (q (q (w 0x15600f85c702be 0xec0bc851502a5 0x59a03dc45d06e2 0x6c006807b08fe) (w 0x57c07d8433003e 0x9d4007405580aa 0x57c03dc95f001f 0x269c5a3405580aa)) (q (w 0x21d204bc6a30e7e 0x25a063c83902b6 0x32a44ae81df01d2 0x8dc06640978a86) (w 0x18d46c185250a3a 0x28640c6868f0da2 0xc3c115818307ae 0x139c45d873f012e)))))) (q (q (q (q (q (w 0x25e464b89b1018e 0x25e00180b10a86 0x45c4628269008d 0x293c0638097064e) (w 0x25e44b98639192e 0x17243b587730eea 0x22ec48385430006 0x5d2023c0b11166)) (q (w 0x6f4023809784ea 0x15400f801b0842 0x9cc00586c8808f 0x293c0c2828d04ce) (w 0x1fc2e4876b012e 0x6c45988bb008e 0x1542a18003003e 0x2e02a80450bf2))) (q (q (w 0x2f2022c0d900e1 0x114193834b0ade 0x4c063854509ce 0x1dcc4bc8afd12e6) (w 0x25c2e4876b0ee2 0x241c39f88bb0d46 0x7c00d84211166 0x257c10380b10006)) (q (w 0x952009c0550016 0x18d4236841d0836 0x139c0c6868f0da2 0x1adc0b58c9709d2) (w 0x6f43b5807112f2 0x150c11380890b82 0x9d40828d23093a 0x10c41038013014e)))) (q (q (q (w 0x6c210800b12be 0x2e02a8003003e 0x10ec1af800f0ad1 0x2e005807b0bf2) (w 0xd4c13a82bb0525 0x150c00f801b0876 0x2c1cf80bf0bf2 0x11618880308027)) (q (w 0x2dc038404784d2 0x2c009804b0bd6 0x20bc07688548017 0x257c005800e8097) (w 0x14441f400b8026 0x263c5288832801f 0x1dd44978639001e 0x6c07085c30ed2))) (q (q (w 0x92c00282ed003e 0x12a007c00b0606 0xa7456d40138622 0x20cc0948249082a) (w 0x26c431c833f02ca 0x171c3b487751176 0x1da44d880128097 0xc070804b0b8e)) (q (w 0xbb400f801b001e 0x2e00580050606 0xcf419f81590119 0x4e40ae89a8801f) (w 0x18ec3b589790246 0xd943ba86390ee6 0x170c3b489b1088a 0x61c20380848027))))) (q (q (q (q (w 0x136a00fc4d509a6 0xefc08c404b810a 0x98c2b9821501ce 0x18c00881e5009e) (w 0x3d43a08079025a 0x4603680f301ee 0x10603285750081 0x13e72681b91879)) (q (w 0x2d6a028c8b51c55 0x46c5514055881e 0x1540fc82b5067e 0x1dd431c876b126e) (w 0x2c72032c40f0b82 0xc0c0af407186e2 0x21618185f480f7 0xf4c02e804f0399))) (q (q (w 0x281c181827300f6 0x1ee03980850016 0x37a028ca3b00a1 0x22ac251809d0f5a) (w 0x854365857114d6 0x4d2042cb2100de 0x1741ad820703f2 0x127406483d30f3a)) (q (w 0x36f442d80650c02 0x281c2a180850f7e 0x317c590806f042a 0x1dd431c876b0e82) (w 0x19401780d280cb 0x3402880730b7e 0x14645a800b00f6 0x17d42f980f90009)))) (q (q (q (w 0x1cc0178dbd1282 0x22d403d8051001a 0x42405285fe805f 0x392028c02f001a) (w 0xeac5cd86c90136 0x14c02b80bb081a 0x3942578b9a80cb 0x19406b8091007a)) (q (w 0x16ac1ac816f07b2 0x139c274818f0046 0x1d0428e851f00a6 0x2bf431d87eb00fa) (w 0x1e343c887930e5a 0x4b400580510f1e 0x3401780630212 0x96c31d8064807b))) (q (q (w 0x30643c6879302e6 0x2b0c51980c112a6 0xdc09680570176 0x1a2c36b406580c6) (w 0x1fac0c7816f037e 0x139c2748acd0a3e 0x1cb4552874115fa 0x1443c7878d0f22)) (q (w 0x2c0938065087a 0xdc0068109025a 0xbe0178063007a 0xf65cd8be10205) (w 0x218c25487ef05e9 0xdc44e482f480a3 0xbc26e800d0016 0xacc2e387691176))))))) (q (q (q (q (q (q (w 0x2c006802f00a2 0x3e40028b9480a3 0x19a002cc9d01fe 0x128c0e48c2502aa) (w 0x1adc0028b2114aa 0x15f4032c5bf0ed6 0x1440178073001a 0x34556800480a3)) (q (w 0x22d4028802f00e6 0x18ec4be806480a3 0x16fc3b48773125e 0x1945e68aac80cb) (w 0x1cc006800b000a 0x12028c051005e 0x2a0c01f40658476 0x128c03287930c76))) (q (q (w 0x1440068073000a 0x15440ec4005805e 0x16d44848024801b 0x2c503804e805f) (w 0x50a027c3030f8a 0x1ae46d5836f00b6 0xc0c13987c5009e 0x132027c00b000a)) (q (w 0xc400681830092 0x13c429831104d2 0x48401182b3030a 0x1ebc4348b0100d6) (w 0x1dc457e876b12f2 0x1dd431c87691176 0x2c00280030b7e 0x8c0b681fe801b)))) (q (q (q (w 0x151450e812102fa 0x1dc457e89790ed2 0x243420787730c76 0x16fc3b58937001a) (w 0x1b22018c0050006 0x11c41d086e3005e 0x1f141ac80b901d2 0x9cc05889c5030e)) (q (w 0xc442d81c90606 0x103c3b9863b0d6e 0x24dc006890d00aa 0x1400185bf0ed6) (w 0x1dac006840f122e 0x3600280030b7e 0x234443380130029 0x127c1d78c4d019e))) (q (q (w 0xacc3d7800310c6 0x1da44d8877111c2 0x60c0c640138b7e 0x16a408e4015829e) (w 0x542aa81d10096 0x12425281d30d12 0x219c0108093003e 0x74309830f1006)) (q (w 0x9cc04183e70926 0x25e415987af0606 0x1dc44708afd0ed6 0x1dd431c87691176) (w 0x1dcc31d8003030e 0x2c002800d0b7e 0x541378012802b 0x3413985fb0016))))) (q (q (q (q (w 0x9dc01e4013800a 0x61c2ab849f1902 0x168c490401590e6 0x26c46408a6f0222) (w 0x47c0a3892c8043 0x5401081870aae 0x243402a89b109d2 0x200c207842506b2)) (q (w 0x1f141478185055a 0x24dc31d84270162 0x1dac3b4877312f2 0x103c13983030b7e) (w 0x4c002800d0006 0x10040b28998802b 0xdb457781b7106e 0x861398493003a))) (q (q (w 0x26427c86d9011d 0x124c00e802d0042 0x2c414782ad07ae 0x18ec213816d04e6) (w 0xd6449b88e11176 0x1dc43b487730032 0xc3c2df89c50ed6 0x200c67086130012)) (q (w 0xf9c00a8493003a 0x103c18182730106 0x4c002800d0006 0x1f240ce85088027) (w 0xe142c584dd0332 0x1da402288bb10ce 0x214c2df82b304d2 0xd200ac0030f5e)))) (q (q (q (w 0xbc33d86e301aa 0x15435b86c904d2 0x10941ac8427121a 0x146c0c3840f126e) (w 0x1dac3b9863b02da 0x5400280030b7e 0x4c002800d0016 0x2ec544803e801b)) (q (w 0xc0058053081e 0x4e0068057000a 0x2a9c3cd80e31bf1 0x116c0958216802b) (w 0x561b880d7002a 0x54139807f026d 0x56002800b0606 0x34ac30981310659))) (q (q (w 0x24dc3a080068033 0x15b40cc82a10d4e 0x6401589fb122a 0x127425280750186) (w 0x6c1b88003081e 0x3f4020812e800f 0xe6c35986b70e82 0x2a0c0a0835b0e3a)) (q (w 0x594003813d06e6 0xc2078079007e 0x1e0368311010e 0x79c0f18011178d) (w 0x18c13e87650d7e 0x4612e806d0622 0x12200cc4a10249 0x2bf414486390ae6)))))) (q (q (q (q (q (w 0x7c390871b0e4e 0x4417781f90032 0x1c03e824703b6 0x5403680870622) (w 0x14c009840f00f2 0x4b400280030016 0x70a003c00d00c6 0x43a008c4dd0b16)) (q (w 0x96408640158eda 0x1c4c34a8afd0c72 0x11b4116870d0e1e 0x5455d849d042e) (w 0x33c429d80590a86 0x22c0cc817b072e 0x1f412e837100e2 0x1b418880110f82))) (q (q (w 0x1c401858b09ba 0x14c009840f00f2 0x3400280030016 0x138c1b680dc800f) (w 0x3a4446e40118012 0x466708010802b 0x540088077042d 0x4c13983030b76)) (q (w 0x55a008c005000e 0x2b42b781a90086 0x1b41888063006e 0x2cc04c8176802b) (w 0x6603c803f0036 0x1a1c1ac816d0029 0x1c6c3a687370e8a 0x19842db837f0e52)))) (q (q (q (w 0x4404380af0002 0xc0058053081e 0x60068007000a 0xc0c0e281910189) (w 0x3c2ab828a8023 0x1cb41ad863909d2 0x1c0438f8727022a 0x10240c284db00ba)) (q (w 0x100407187c50806 0x116c0db8aa70f36 0x5941b6801115de 0x1e42ee803f0036) (w 0xc0058053081e 0x184c18782c7001a 0x74670800907ae 0x20c00983e70926))) (q (q (w 0x1400082730606 0xa3c1e786c08013 0x1f401f807f1a42 0x74309830f0012) (w 0x9cc04183e70926 0x14c009840f0606 0x400680030016 0x642134001800a)) (q (w 0x1c7c378816d030e 0xdfc33f8a9906b2 0xdc000806d010e 0x34029840f000e) (w 0x600280030016 0xf8c6e7814504ad 0x37c5358c0f046a 0x44488d790906))))) (q (q (q (q (w 0x1e000885e800b 0x21e2004c001109d 0x444c400b8002 0x3e000888a801b) (w 0x20f2008c00110d9 0x400b40138002 0x5e000805e802b 0x1f1a00cc0011121)) (q (w 0x46df401b8002 0x7e0008a6c803b 0x28a010c0011af1 0x46b6402b8002) (w 0xbe00080f0805b 0xfca018c0010155 0x41e640358002 0xfe00084b0807b))) (q (q (w 0x2bd2020c0011c0d 0x40a840438002 0x8ac04f80308003 0x11b2018cc0b0926) (w 0x540184045827e 0x10e65e80428063 0x83c01381eb13f1 0xa404086a10cfa)) (q (w 0x27d45b780690376 0x25044b08c790646 0x1da4359892f1176 0x9a40a585c10ed6) (w 0x3c003800d003a 0x7621e80430036 0x1da4497802d0fdd 0x10c003800d0b82)))) (q (q (q (w 0x11c001401d803a 0x74003800f0036 0x546a9401d95b2 0xa620e8286804f) (w 0x66403889c70015 0x1445589f50ada 0x25e40068007003a 0x22ec497876b0e82)) (q (w 0x1656c85c10ed2 0x24bc0068a55000d 0x1456c85c10ed2 0x5840e08010800b) (w 0xee4014402d8006 0xbc42d98adb1706 0x97400f802f0042 0x24013804116fe))) (q (q (w 0x141348003005a 0x1dac4bc8007003a 0x1dd431c877115fa 0x1b22004cad90b82) (w 0xc004800b082a 0x1dac003800504d2 0x161598ad90b82 0x12003c0150435)) (q (w 0xd449940099006 0x3c00982bf001a 0xc4076800a803b 0x9e0018013000a) (w 0x231401187cf02d1 0x7c01f8021031e 0x25e4210801b0032 0x2bf43b587410d6e)))))))) (q (q (q (q (q (w 0xafc2e0877111c2 0x74001800f0026 0x1da44d8802713ee 0x7400982bf0b82) (w 0x26004800f93ee 0x2400c8035181d 0x17043b4892f001a 0x264fb8013057e)) (q (w 0x54076821b0015 0x26c400780090006 0x1415f85c10ed2 0x17fa004c9f70026) (w 0xafc01e803515ce 0x1dd431c87730c76 0x4c51c8769125e 0x2a006c9f7001a))) (q (q (w 0x14018800101b6 0x1da44d8800d0006 0x442df87730c76 0x64fb80130012) (w 0x7fa005c40f0831 0x16b42b985751aa2 0xa1c106863d0072 0x5f413681f3043a)) (q (w 0x8456d817106b2 0x400c801f005e 0x6c00282c70016 0x1d044bc8769081e) (w 0x18ec4b9877115fa 0x1dac49b80550ee6 0x2400880130b7e 0xafc006800313ee)))) (q (q (q (w 0x5c000c9f70026 0x260008078800b 0x1403680871c65 0xd1c109400b8002) (w 0x202c2028407037e 0x1404a889f198a 0x5bc11c400d8012 0x1ac4274834d0596)) (q (w 0x2fd43968aa515fa 0x38cc3c087830ef6 0x253c17983111842 0x154c01b806d010e) (w 0x14004802b0006 0x401580310002 0xac0198002801f 0x3e00780118002))) (q (q (w 0x32009c26d0501 0x15bc01580030aa6 0x10f40008005006e 0x44000800f00c6) (w 0x103c0228d5e801b 0x46278800c801f 0x3200ac5530009 0x40314017820e)) (q (w 0x29470f4019802e 0x1400a80610212 0xc00bc001002e 0x34166803a8007) (w 0x6e0028ded002e 0x269c226813b03a5 0x18d435180eb0d9a 0x1dec40586ff0732))))) (q (q (q (q (w 0x2ec4f88a8b0326 0x15c20a85750ae6 0x1400c80110006 0x15b400d8001002a) (w 0x4043401d8842 0x7402980a9000e 0x5c0068001002a 0x3a003c003000a)) (q (w 0x3440ff830d08b2 0x1c02b817d04da 0x15d42b980a902e2 0x1dec35189b3081e) (w 0x26843c0872d11e6 0x74029880b06b2 0x400180090022 0x1e00c8015000a))) (q (q (w 0x346a285970035 0x1294153400d802e 0x6400280090006 0x1dec207806d0512) (w 0x3402989a1000e 0x5400c80090002 0x282007c0050006 0x95406580ef016a)) (q (w 0x1a7c01280690312 0xe6c16381e90d42 0x8bc106800f02de 0x23cc6f388fb17ae) (w 0xd643968afd0e8a 0x202c3c087830772 0x14c20789a1113e 0x240018007001a)))) (q (q (q (w 0x5400280190002 0x15c20a800a801b 0x2e0018001001a 0xe7431a826b0025) (w 0x2ec0c9880b0292 0x240068057082a 0x5400280030032 0x1a7a007c4210002)) (q (w 0x2c163890102fa 0x23cc6f388fb02de 0x1dec3968afd0e8a 0x268440587810f06) (w 0x1054003800f00a6 0x4004800d00ae 0x180050032 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R u90 Z1269 90)
  have u91 := (R u27 Z1322 27)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475784 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3979 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1051 u69 69),Z2005,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4137,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u90 Z1298 90),(R (R Z2327 u105 105) u125 125),Z3456⟩,⟨Z613,(R u90 Z1513 90),Z2624,Z3719⟩,⟨(R u65 Z837 65),(R u100 Z1834 100),Z2817,Z3876⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4009,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1095 70),Z2117,Z3319⟩,⟨Z391,(R u27 Z1343 27),(R u48 Z2384 48),Z3524⟩,⟨(R Z656 u46 46),(R u27 Z1547 27),(R Z2723 u49 49),Z3761⟩,⟨Z905,(R Z1875 u5 5),(R Z2857 u120 120),Z3902⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4034,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1142 71),Z2185,Z3353⟩,⟨(R Z469 u76 76),Z1395,Z2421,Z3616⟩,⟨(R u7 Z703 7),(R (R u32 Z1611 32) u64 64),(R Z2752 u125 125),Z3803⟩,⟨Z954,(R u70 Z1935 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3930⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4089,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1213 u96 96) u120 120),(R u100 Z2257 100),Z3410⟩,⟨(R Z550 u44 44),Z1468,(R u121 Z2532 121),Z3663⟩,⟨(R u48 Z752 48),(R (R Z1744 u97 97) u114 114),Z2787,Z3839⟩,⟨Z1011,(R u7 Z1971 7),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3987,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1060 6),(R u100 Z2038 100),Z3247⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4155,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u90 Z1309 90),Z2362,Z3488⟩,⟨Z622,(R u90 Z1525 90),(R Z2642 u123 123),Z3733⟩,⟨(R u50 Z852 50),(R u100 Z1845 100),Z2824,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4013,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1103 70),(R (R Z2141 u44 44) u58 58),Z3325⟩,⟨(R u65 Z405 65),(R (R u27 Z1347 27) u59 59),(R u48 Z2388 48),Z3575⟩,⟨(R u70 Z670 70),Z1575,Z2729,Z3775⟩,⟨(R u27 Z913 27),Z1886,(R u56 Z2875 56),Z3906⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4042,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1152 71),(R (R Z2194 u44 44) u59 59),Z3373⟩,⟨(R u27 Z484 27),Z1449,Z2427,Z3620⟩,⟨(R u71 Z723 71),(R u1 Z1647 1),(R u56 Z2756 56),Z3809⟩,⟨(R Z977 u52 52),(R u70 Z1944 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3936⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4118,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 (R u27 Z1229 27) 57),Z2287,Z3424⟩,⟨Z580,(R Z1479 u125 125),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3670⟩,⟨(R (R (R Z791 u76 76) u96 96) u112 112),(R Z1768 u36 36),(R (R Z2802 u114 114) u120 120),Z3858⟩,⟨(R Z1025 u5 5),(R u7 Z1977 7),(R (R (R Z3184 u46 46) u58 58) u64 64),Z3961⟩⟩⟩,⟨⟨⟨⟨Z35,Z3995,Z35,Z35⟩,(R u6 Z1073 6),(R u57 Z2072 57),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z368,Z4160,Z368,Z368⟩,(R (R u90 Z1319 90) u122 122),Z2374,Z3496⟩,⟨(R Z630 u69 69),(R u32 (R u27 Z1535 27) 32),(R u100 Z2681 100),Z3739⟩,⟨(R u90 Z873 90),(R u100 Z1849 100),Z2846,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4021 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1116 7),Z2156,Z3331⟩,⟨Z421,(R u32 (R u27 Z1381 27) 32),Z2393,Z3589⟩,⟨Z682,(R (R Z1583 u91 91) u96 96),Z2738,Z3782⟩,⟨Z928,Z1905,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3918⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4047,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1158,Z2214,Z3380⟩,⟨(R u27 Z493 27),Z1455,(R u48 Z2444 48),Z3639⟩,⟨(R u71 Z730 71),(R Z1661 u49 49),(R u50 Z2760 50),Z3828⟩,⟨Z997,(R u70 Z1950 70),Z3098,Z3941⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4123,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1235 57),(R (R Z2301 u46 46) u61 61),Z3434⟩,⟨Z586,(R u32 Z1484 32),Z2594,Z3707⟩,⟨(R u1 Z800 1),(R u100 Z1780 100),(R u56 Z2808 56),Z3862⟩,⟨Z1034,(R u71 Z1993 71),Z3204,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4003,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1079,(R u57 Z2080 57),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u1 Z379 1),Z4167,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u27 Z1333 27),(R Z2379 u112 112),Z3515⟩,⟨(R u6 Z641 6),(R u32 (R u27 Z1539 27) 32),(R (R Z2695 u114 114) u120 120),Z3757⟩,⟨Z898,Z1860,(R Z2853 u120 120),Z3897⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4027 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u7 Z1127 7),(R (R Z2167 u105 105) u122 122),Z3339⟩,⟨(R Z442 u26 26),(R u27 Z1385 27),Z2399,Z3602⟩,⟨(R u7 Z695 7),(R u32 Z1598 32),(R Z2747 u125 125),Z3787⟩,⟨(R Z948 u91 91),(R u6 Z1918 6),(R u121 Z2943 121),Z3922⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4084,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1174 32),(R Z2221 u123 123),Z3386⟩,⟨(R (R Z525 u76 76) u91 91),Z1460,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3645⟩,⟨(R u32 Z745 32),(R u50 Z1701 50),(R u56 Z2767 56),Z3832⟩,⟨Z1001,(R u7 Z1962 7),(R (R Z3102 u122 122) u123 123),Z3945⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4130,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1260 121),Z2317,Z3443⟩,⟨(R Z601 u5 5),(R u32 Z1496 32),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3713⟩,⟨(R u65 Z828 65),(R u100 Z1828 100),(R u56 Z2812 56),Z3868⟩,⟨Z1041,(R u71 Z2000 71),(R (R Z3209 u122 122) u125 125),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3980 u76 76),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1053 u69 69),Z2011,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4138,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u90 Z1301 90),(R (R Z2328 u105 105) u125 125),Z3460⟩,⟨Z616,(R u90 Z1514 90),Z2626,Z3721⟩,⟨Z840,(R u100 Z1837 100),Z2818,Z3877⟩⟩,⟨⟨⟨Z88,Z4010,Z88,Z88⟩,(R u70 Z1097 70),Z2126,Z3320⟩,⟨(R u65 Z396 65),(R (R u27 Z1344 27) u59 59),(R u48 Z2385 48),Z3531⟩,⟨(R u70 Z664 70),Z1550,(R Z2724 u61 61),Z3762⟩,⟨(R u27 Z907 27),(R Z1876 u5 5),(R u56 Z2862 56),(R Z3903 u76 76)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4037,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1144 71),Z2188,Z3357⟩,⟨Z474,(R u90 Z1416 90),Z2422,Z3617⟩,⟨(R u7 Z704 7),(R (R u32 Z1612 32) u64 64),Z2753,Z3805⟩,⟨Z963,(R u70 Z1938 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3933⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4113,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1214 u96 96) u120 120),(R u100 Z2263 100),Z3412⟩,⟨(R Z551 u44 44),(R Z1476 u125 125),(R (R Z2537 u97 97) u114 114),Z3665⟩,⟨(R u48 (R u32 Z755 32) 48),Z1746,Z2788,Z3840⟩,⟨Z1013,(R u7 Z1973 7),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3988,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1063 6),(R (R Z2061 u112 112) u120 120),Z3257⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4156,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u90 Z1312 90),Z2363,Z3489⟩,⟨Z625,(R u90 Z1526 90),(R Z2644 u123 123),Z3735⟩,⟨(R u50 Z858 50),(R u100 Z1846 100),Z2843,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4014,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1105,(R (R Z2142 u46 46) u58 58),Z3326⟩,⟨(R u65 Z408 65),(R (R u27 Z1348 27) u59 59),(R u48 Z2389 48),Z3577⟩,⟨(R u70 Z676 70),Z1576,Z2732,Z3776⟩,⟨(R u27 Z916 27),Z1892,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3911⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4043,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1153 71),(R (R Z2195 u44 44) u59 59),Z3375⟩,⟨(R u27 Z486 27),(R Z1450 u61 61),(R Z2430 u112 112),Z3629⟩,⟨(R u71 Z726 71),(R u1 Z1649 1),(R u56 Z2757 56),Z3823⟩,⟨Z985,(R u70 Z1946 70),Z3095,Z3937⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4120,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 (R u27 Z1231 27) 57),Z2291,Z3425⟩,⟨Z581,(R Z1480 u125 125),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3672⟩,⟨Z792,(R Z1769 u36 36),(R (R Z2805 u114 114) u120 120),Z3859⟩,⟨(R Z1027 u5 5),(R u7 Z1978 7),Z3198,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3996,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1074 6),(R u57 Z2074 57),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z370 1),Z4161,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u90 Z1320 90) u122 122),(R Z2376 u112 112),Z3500⟩,⟨(R Z631 u69 69),(R u32 Z1536 32),Z2682,Z3741⟩,⟨(R u90 Z876 90),(R u100 Z1850 100),Z2847,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4022 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1118 7),Z2161,Z3333⟩,⟨Z425,(R u32 (R u27 Z1382 27) 32),Z2394,Z3591⟩,⟨Z686,(R Z1584 u96 96),Z2739,Z3783⟩,⟨Z931,(R u6 Z1909 6),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3919⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4079,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1163,(R (R Z2217 u105 105) u123 123),Z3382⟩,⟨Z496,Z1456,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3641⟩,⟨(R u71 Z732 71),Z1693,(R u56 (R u50 Z2764 50) 56),Z3829⟩,⟨Z998,(R u70 Z1951 70),(R (R Z3099 u122 122) u123 123),Z3942⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4126,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 (R u90 Z1249 90) 121),Z2304,Z3437⟩,⟨Z590,(R u32 Z1485 32),Z2613,Z3708⟩,⟨(R u1 Z804 1),Z1789,(R u56 Z2809 56),Z3863⟩,⟨Z1035,(R u71 Z1994 71),(R (R Z3205 u122 122) u125 125),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4004,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1089 70),(R u57 Z2081 57),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨(R u1 Z382 1),(R u27 Z1334 27),(R Z2381 u112 112),Z3517⟩,⟨(R u6 Z644 6),(R u32 (R u27 Z1540 27) 32),Z2700,Z3758⟩,⟨(R u27 Z900 27),Z1866,(R Z2854 u120 120),Z3898⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4029 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u7 Z1129 7),(R (R Z2168 u105 105) u122 122),Z3341⟩,⟨(R u90 Z453 90),(R u32 Z1392 32),Z2408,Z3613⟩,⟨(R u7 Z697 7),(R u32 Z1608 32),(R Z2748 u125 125),Z3789⟩,⟨(R Z950 u91 91),(R u6 Z1921 6),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z3927⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4085,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u56 (R u32 Z1178 32) 56),(R (R Z2222 u105 105) u123 123),Z3388⟩,⟨Z528,Z1462,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3649⟩,⟨(R u48 Z746 48),(R u50 Z1710 50),(R u56 Z2768 56),Z3833⟩,⟨Z1002,(R u7 Z1965 7),(R Z3103 u123 123),Z3946⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4131,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1261 121),(R (R Z2323 u105 105) u125 125),Z3445⟩,⟨(R Z602 u5 5),(R u32 Z1497 32),(R (R Z2619 u52 52) u59 59),Z3715⟩,⟨(R u65 Z830 65),(R u100 Z1830 100),(R u56 Z2813 56),Z3873⟩,⟨Z1043,(R u71 Z2002 71),Z3211,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3981,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1055 u69 69),(R u56 (R u48 Z2019 48) 56),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4139,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u90 Z1303 90),Z2360,Z3465⟩,⟨Z618,Z1516,Z2632,Z3722⟩,⟨Z845,(R u100 Z1839 100),Z2819,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4011,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1100 70),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3321⟩,⟨(R u65 Z399 65),(R (R u27 Z1345 27) u59 59),(R u48 Z2386 48),Z3572⟩,⟨(R u70 Z667 70),(R u27 Z1552 27),(R (R Z2725 u49 49) u61 61),Z3763⟩,⟨(R u27 Z909 27),Z1880,(R u56 Z2863 56),(R Z3904 u76 76)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4038,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1148 71),(R (R Z2191 u44 44) u59 59),Z3359⟩,⟨(R u27 Z477 27),(R (R (R Z1426 u76 76) u91 91) u96 96),Z2424,Z3618⟩,⟨(R u7 Z706 7),(R (R u32 Z1613 32) u64 64),(R u56 (R u50 Z2754 50) 56),Z3806⟩,⟨(R Z973 u52 52),(R u70 Z1940 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3934⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4114,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1215 u96 96) u120 120),(R (R Z2272 u76 76) u112 112),Z3413⟩,⟨(R Z552 u44 44),(R Z1477 u125 125),(R u50 Z2560 50),Z3666⟩,⟨(R u48 (R u32 Z758 32) 48),Z1760,(R (R Z2800 u114 114) u120 120),Z3841⟩,⟨Z1019,(R u7 Z1974 7),(R (R (R Z3182 u46 46) u61 61) u64 64),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3993,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1069 6),(R u57 Z2067 57),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4157,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R u90 Z1317 90) u122 122),Z2365,Z3491⟩,⟨(R Z627 u69 69),(R Z1531 u96 96),(R Z2645 u123 123),Z3737⟩,⟨(R Z866 u26 26),(R u100 Z1847 100),Z2844,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4015 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1110,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3327⟩,⟨(R u65 Z411 65),Z1375,(R u48 Z2390 48),Z3578⟩,⟨(R u70 Z677 70),(R (R Z1581 u91 91) u96 96),Z2733,Z3778⟩,⟨Z921,(R (R Z1900 u69 69) u97 97),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3912⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4045,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1155 71),(R Z2196 u59 59),Z3376⟩,⟨Z487,(R Z1451 u61 61),(R Z2432 u112 112),Z3632⟩,⟨(R u71 Z727 71),(R u1 Z1653 1),(R u50 Z2758 50),Z3826⟩,⟨Z994,(R u70 Z1947 70),Z3096,Z3938⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4121,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 (R u27 Z1232 27) 57),(R (R Z2297 u46 46) u61 61),Z3432⟩,⟨Z583,Z1481,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3699⟩,⟨(R u1 Z795 1),(R u100 Z1777 100),Z2806,Z3860⟩,⟨Z1031,(R u71 Z1988 71),Z3199,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3997,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1076 6),(R u57 Z2076 57),Z3291⟩,⟨⟨(R u1 Z373 1),Z4165,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R u90 Z1321 90) u122 122),(R Z2377 u112 112),Z3510⟩,⟨Z633,(R u32 Z1537 32),(R u100 Z2683 100),Z3754⟩,⟨(R u90 Z882 90),(R u100 Z1851 100),Z2849,Z3886⟩⟩,⟨⟨⟨Z141,(R Z4023 u76 76),Z141,Z141⟩,(R u7 Z1124 7),(R (R Z2164 u105 105) u122 122),Z3335⟩,⟨Z428,(R u27 Z1383 27),Z2395,Z3593⟩,⟨(R u7 Z691 7),(R (R Z1585 u91 91) u96 96),Z2742,Z3784⟩,⟨Z937,(R u6 Z1912 6),(R u57 Z2928 57),Z3920⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4080,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u32 Z1168 32),(R (R Z2219 u105 105) u123 123),Z3384⟩,⟨Z513,Z1457,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3642⟩,⟨Z735,Z1698,(R u56 (R u50 Z2765 50) 56),Z3830⟩,⟨Z999,Z1952,(R (R Z3100 u122 122) u123 123),(R Z3943 u76 76)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4127,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 (R u90 Z1251 90) 121),Z2306,Z3439⟩,⟨Z596,Z1490,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3710⟩,⟨(R Z814 u49 49),(R Z1798 u97 97),(R u56 Z2810 56),Z3864⟩,⟨Z1037,(R u71 Z1997 71),(R (R Z3206 u122 122) u125 125),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4005,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1091 70),(R u57 Z2083 57),Z3317⟩,⟨(R u1 Z383 1),(R u27 Z1336 27),Z2382,Z3519⟩,⟨(R u6 Z647 6),(R u32 (R u27 Z1541 27) 32),(R (R Z2721 u49 49) u61 61),Z3759⟩,⟨Z902,Z1869,(R Z2855 u120 120),Z3900⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4030 u76 76),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1130 7),Z2170,Z3351⟩,⟨(R u90 Z457 90),(R u32 Z1393 32),Z2419,Z3614⟩,⟨(R u7 Z700 7),(R (R u32 Z1609 32) u64 64),(R Z2750 u125 125),Z3792⟩,⟨Z951,(R u6 Z1924 6),Z3052,Z3928⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4087,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u56 (R u32 Z1181 32) 56),(R u100 Z2251 100),Z3390⟩,⟨Z530,Z1465,(R u121 Z2525 121),Z3651⟩,⟨(R u48 (R u32 Z749 32) 48),(R Z1715 u36 36),(R u50 Z2770 50),Z3835⟩,⟨Z1003,(R u7 Z1967 7),Z3158,Z3951⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4134,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u90 Z1296 90),(R (R Z2325 u105 105) u125 125),Z3446⟩,⟨Z610,(R Z1506 u26 26),Z2621,Z3716⟩,⟨(R u65 Z832 65),(R u100 Z1831 100),(R u56 Z2814 56),Z3874⟩,⟨Z1045,(R u71 Z2003 71),(R (R (R Z3232 u59 59) u61 61) u64 64),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3982,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1057,(R u56 (R u48 Z2025 48) 56),Z3245⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4153,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u90 Z1307 90),Z2361,Z3483⟩,⟨Z619,Z1517,(R Z2641 u123 123),Z3724⟩,⟨(R u50 Z849 50),(R u100 Z1841 100),Z2823,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4012,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1102 70),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3323⟩,⟨(R u65 Z402 65),(R (R u27 Z1346 27) u59 59),(R u48 Z2387 48),Z3574⟩,⟨(R u70 Z668 70),(R u27 Z1553 27),Z2727,Z3764⟩,⟨Z911,Z1881,(R u56 Z2869 56),Z3905⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4039,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1150 71),(R (R Z2193 u44 44) u59 59),Z3372⟩,⟨(R u27 Z480 27),Z1428,Z2425,Z3619⟩,⟨Z709,(R u1 Z1644 1),(R u56 Z2755 56),Z3808⟩,⟨(R Z976 u52 52),(R u70 Z1941 70),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z3935⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4117,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1216,Z2276,Z3417⟩,⟨(R Z553 u44 44),(R Z1478 u125 125),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3668⟩,⟨(R (R (R Z790 u76 76) u96 96) u112 112),Z1763,(R (R Z2801 u114 114) u120 120),Z3854⟩,⟨Z1022,(R u7 Z1976 7),(R (R (R Z3183 u46 46) u58 58) u61 61),Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3994,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u6 Z1071 6),(R u57 Z2070 57),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4159,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u90 Z1318 90) u122 122),Z2372,Z3495⟩,⟨(R Z628 u69 69),Z1534,(R Z2646 u123 123),Z3738⟩,⟨Z872,(R u100 Z1848 100),Z2845,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4018 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1113 7),Z2154,Z3328⟩,⟨(R Z417 u105 105),(R u32 (R u27 Z1380 27) 32),(R u48 Z2392 48),Z3579⟩,⟨(R u70 Z679 70),(R (R Z1582 u91 91) u96 96),Z2736,Z3780⟩,⟨Z925,(R (R Z1901 u69 69) u97 97),(R (R u56 Z2883 56) u64 64),Z3917⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4046,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1156 71),Z2201,Z3378⟩,⟨(R u27 Z490 27),(R Z1454 u61 61),(R Z2433 u112 112),Z3633⟩,⟨(R u71 Z729 71),(R u1 Z1655 1),(R u50 Z2759 50),Z3827⟩,⟨Z995,(R u70 Z1949 70),Z3097,Z3940⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4122,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1234 57),(R (R Z2299 u46 46) u61 61),Z3433⟩,⟨Z584,(R u32 Z1483 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3706⟩,⟨(R u1 Z798 1),(R u100 Z1778 100),(R u56 Z2807 56),Z3861⟩,⟨Z1032,(R u71 Z1991 71),Z3200,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3998,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1077 6),(R u57 Z2078 57),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u1 Z376 1),Z4166,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u27 Z1324 27),(R Z2378 u112 112),Z3512⟩,⟨(R u6 Z638 6),(R u32 Z1538 32),(R u100 Z2693 100),Z3756⟩,⟨(R Z894 u114 114),Z1852,Z2850,Z3896⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4026 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u7 Z1126 7),(R (R Z2166 u105 105) u122 122),Z3337⟩,⟨Z434,(R u27 Z1384 27),Z2398,Z3596⟩,⟨(R u7 Z694 7),(R u32 Z1589 32),Z2745,Z3786⟩,⟨(R Z945 u91 91),(R u6 Z1915 6),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3921⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4081,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u56 (R u32 Z1172 32) 56),(R (R Z2220 u105 105) u123 123),Z3385⟩,⟨(R (R Z521 u76 76) u91 91),Z1459,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3644⟩,⟨(R u48 Z743 48),(R u50 Z1699 50),(R u56 (R u50 Z2766 50) 56),Z3831⟩,⟨Z1000,Z1958,(R (R Z3101 u122 122) u123 123),(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4129,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 (R u90 Z1252 90) 121),Z2311,Z3441⟩,⟨Z599,Z1491,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3712⟩,⟨(R u65 Z824 65),(R u100 Z1827 100),(R u56 Z2811 56),Z3866⟩,⟨Z1039,(R u71 Z1999 71),(R (R Z3207 u122 122) u125 125),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4006,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1093 70),Z2086,Z3318⟩,⟨(R u1 Z386 1),(R u27 Z1339 27),(R u48 Z2383 48),Z3521⟩,⟨(R u6 Z650 6),(R u32 Z1544 32),(R (R Z2722 u49 49) u61 61),Z3760⟩,⟨(R u27 Z903 27),(R Z1874 u5 5),(R Z2856 u120 120),Z3901⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4031 u76 76),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1139 71),Z2183,Z3352⟩,⟨(R u90 Z466 90),(R u32 Z1394 32),Z2420,Z3615⟩,⟨(R u7 Z701 7),(R (R u32 Z1610 32) u64 64),(R Z2751 u125 125),Z3801⟩,⟨Z952,(R Z1926 u46 46),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3929⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4088,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1190,Z2252,Z3405⟩,⟨(R Z549 u44 44),Z1466,(R u121 Z2529 121),Z3661⟩,⟨(R u32 Z751 32),(R u100 Z1730 100),(R u50 Z2771 50),Z3837⟩,⟨Z1004,(R u7 Z1968 7),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3952⟩⟩,⟨⟨⟨Z315,Z4135,Z315,Z315⟩,(R u90 Z1297 90),(R Z2326 u125 125),Z3452⟩,⟨Z612,(R u90 Z1512 90),Z2623,Z3718⟩,⟨(R u65 Z834 65),(R u100 Z1833 100),(R u56 Z2815 56),Z3875⟩,⟨Z1048,(R u71 Z2004 71),(R (R (R Z3233 u59 59) u61 61) u64 64),Z3978⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
