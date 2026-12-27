import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2227489 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 128657491050586) (lf 286739) (lf 286739)) (lf 8560118005452542083208) (lf 128656686547147) (lf 62129655382064)) (node (lf 1712273) (lf 7583703081) (lf 46734747664404) (lf 3178773)) (node (lf 7969714099905612644488) (lf 103916399648939) (lf 8523604055) (lf 15435874309)) (node (lf 1335331) (lf 5704884293) (lf 136905372803241) (lf 92369177608216))) (node (node (lf 1613957) (lf 129205167038635) (lf 1695823) (lf 1851570)) (node (lf 801725406134829203) (lf 3691405347) (lf 51682885648406) (lf 3244331)) (node (lf 102815008776339) (lf 4228341807) (lf 1004422578034032798) (lf 12214255623)) (node (lf 15235113123) (lf 98531217821735768159698950) (lf 129207851638955) (lf 117659019165736))) (node (node (lf 7379454313395251101828) (lf 12684992683) (lf 14966972615) (lf 141304358756543)) (node (lf 1237015) (lf 279253416822489110) (lf 119311441666201) (lf 3293515)) (node (lf 12684861589) (lf 105015911309471) (lf 6913024035) (lf 16107044871)) (node (lf 56628003282983) (lf 114912455614661) (lf 7584194605) (lf 139650191573046))) (node (node (lf 1695889) (lf 7449468971) (lf 1080978823225868432) (lf 3326211)) (node (lf 118209782210711) (lf 855785096552431766) (lf 122610245001371) (lf 10200743941)) (node (lf 10671579287) (lf 4765294659) (lf 56631426072614) (lf 14227767313)) (node (lf 127005875364007) (lf 8560226109437932765320) (lf 62129856897071) (lf 16644636744)))) (node (node (node (node (lf 1204359) (lf 128658296356966) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 486432745389113412) (lf 141303419314385)) (node (lf 3422724115) (lf 132503030849705) (lf 121510330671253) (lf 3211543)) (node (lf 7969822190145161560200) (lf 105015911211163) (lf 69825364451415) (lf 16107044869)) (node (lf 6644080675) (lf 112163609419908) (lf 1080992019110232232) (lf 116558433779736))) (node (node (lf 581639) (lf 129205167022243) (lf 7449747535) (lf 136904835801273)) (node (lf 5704425491) (lf 12550856883) (lf 122610110881943) (lf 3211569)) (node (lf 837756402579759250) (lf 4228309023) (lf 6376005665) (lf 13422362631)) (node (lf 3020202019) (lf 127008023109831) (lf 1062978719843958954) (lf 131952670539816))) (node (node (lf 1417361) (lf 15906250925) (lf 5436465225) (lf 17114579134)) (node (lf 47832447049751) (lf 34088551759894) (lf 136903762026649) (lf 3342675)) (node (lf 2214846491) (lf 140200551833775) (lf 128658297348258) (lf 17046683655)) (node (lf 56628540203047) (lf 119311039013063) (lf 132507057873101) (lf 119859250413626))) (node (node (lf 1433759) (lf 11879702699) (lf 5704933395) (lf 3227913)) (node (lf 7896026205551422750854) (lf 136901614297241) (lf 120960977551514) (lf 12214255621)) (node (lf 14966579351) (lf 5033746499) (lf 127558852821190) (lf 14630469649)) (node (lf 1384489) (lf 1663051) (lf 61030076833871) (lf 126458065109076)))) (node (node (node (node (lf 1089541) (lf 131957099724906) (lf 1089541) (lf 1089541)) (lf 10994520702001000833058) (lf 15906480331) (lf 1085497268139327664)) (node (lf 3422773267) (lf 1080961229026295952) (lf 118761551593620) (lf 3195163)) (node (lf 50031738740763) (lf 855787295844155546) (lf 122610245099727) (lf 17046683653)) (node (lf 3615787041520735256611) (lf 1630279) (lf 59930565173323) (lf 128653061865496))) (node (node (lf 1630343) (lf 1053944579064422562) (lf 6375989319) (lf 136904768684216)) (node (lf 5704491029) (lf 12550824083) (lf 122060287959190) (lf 3178821)) (node (lf 2214830101) (lf 34638576148527) (lf 6308888608) (lf 14362001415)) (node (lf 335909) (lf 1035945575865442438) (lf 7584194667) (lf 109963377180726))) (node (node (lf 1679493) (lf 8707709976289488486564) (lf 7583965261) (lf 17249009904)) (node (lf 100615582834835) (lf 105015777091751) (lf 1794139) (lf 3252619)) (node (lf 6375596059) (lf 1144019321196298398) (lf 7248560164) (lf 11274616849)) (node (lf 100616656707747) (lf 128106595147913) (lf 130307833036972) (lf 16644522042))) (node (node (lf 1187857) (lf 12819226795) (lf 6107586627) (lf 3293453)) (node (lf 17593863946260) (lf 136351858475160) (lf 121510666272924) (lf 13422362629)) (node (lf 2214846489) (lf 46734143692867) (lf 127008761233574) (lf 15704342545)) (node (lf 26391030841352) (lf 58829979607107) (lf 69826438291535) (lf 139652204838996)))) (node (node (node (node (lf 565253) (lf 139654083887216) (lf 565253) (lf 565253)) (lf 102816082665643) (lf 14832738501) (lf 811059)) (node (lf 12013707411) (lf 483379) (lf 52232641470487) (lf 3227943)) (node (lf 120407194837147) (lf 12685099164) (lf 140202699612319) (lf 10200743943)) (node (lf 11476983971) (lf 56630687883331) (lf 495455339820105770) (lf 100066832859176))) (node (node (lf 79791760605864921497911300) (lf 3288703013) (lf 14027448519) (lf 8523726942)) (node (lf 117108525703317) (lf 3355738132) (lf 119311441764553) (lf 3162443)) (node (lf 12684861595) (lf 69823216705567) (lf 876643) (lf 15435874311)) (node (lf 94569074278532) (lf 43985364631620) (lf 7315742765) (lf 126456051843126))) (node (node (lf 918828892453732484) (lf 4228259887) (lf 132505178595529) (lf 3219847)) (node (lf 118209782161559) (lf 105015642742935) (lf 50033282596890) (lf 1106053)) (node (lf 10805829787) (lf 507952) (lf 1892455) (lf 12482723857)) (node (lf 127005875314855) (lf 128107668906181) (lf 62129856929871) (lf 119860189937736))) (node (node (lf 663569) (lf 3288719401) (lf 46734814781461) (lf 3244303)) (node (lf 101715094462601) (lf 34088820293658) (lf 6376087631) (lf 14362001413)) (node (lf 270365) (lf 5704818755) (lf 136904835915977) (lf 2031633)) (node (lf 101716705222821) (lf 129206509478091) (lf 62129856716849) (lf 131955757547606))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131956025983066) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 5167996997) (lf 141303419347177)) (node (lf 1204243) (lf 91882494582086001678942224) (lf 5704810516) (lf 3195157)) (node (lf 7969822190145161576596) (lf 103916399648923) (lf 6376054815) (lf 15436128358)) (node (lf 2617548835) (lf 97926090784102505085681668) (lf 132506789159081) (lf 100065759117336))) (node (node (lf 73735) (lf 102816082649251) (lf 5436465227) (lf 141303956185305)) (node (lf 1220629) (lf 3691405331) (lf 47834259308566) (lf 3260715)) (node (lf 120407194820755) (lf 4228341791) (lf 1144036915530088606) (lf 12214919222)) (node (lf 8338730055520019054755) (lf 118211393167559) (lf 129758144512202) (lf 119858042454056))) (node (node (lf 630829) (lf 15906218155) (lf 999913480378728646) (lf 17181958366)) (node (lf 47830836387863) (lf 34088551858214) (lf 136903762043033) (lf 3178833)) (node (lf 14832345237) (lf 140200551866551) (lf 15772475619) (lf 16107233392)) (node (lf 56628540153895) (lf 119310502125765) (lf 7584194605) (lf 109963645616186))) (node (node (lf 1302663) (lf 4228243495) (lf 5839167571) (lf 3350935)) (node (lf 6715326495144419672198) (lf 855784546461073558) (lf 122060556427466) (lf 10201636888)) (node (lf 12819095707) (lf 5033730115) (lf 128108608643271) (lf 14228267092)) (node (lf 6715398561535624495238) (lf 8560262138234951729288) (lf 69826572574799) (lf 139651399532616)))) (node (node (node (node (lf 1335431) (lf 131956831289446) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 14027432139) (lf 141303419314353)) (node (lf 5570207763) (lf 132503030833321) (lf 120960776315076) (lf 3227927)) (node (lf 1269787) (lf 102816351084699) (lf 69825364451359) (lf 16107217008)) (node (lf 2886000675) (lf 116561655931012) (lf 1117020816129196200) (lf 117657945423896))) (node (node (lf 1122439) (lf 837765199746654370) (lf 5302214727) (lf 140754200363224)) (node (lf 1946361877) (lf 12282388643) (lf 119311441649815) (lf 3244337)) (node (lf 981871590655615122) (lf 8523341879) (lf 770128) (lf 13422878792)) (node (lf 303139) (lf 963883583378350214) (lf 129207784521898) (lf 16644374568))) (node (node (lf 1679505) (lf 12684992677) (lf 62127843434569) (lf 141304358969585)) (node (lf 84022336846697872777953286) (lf 105015777091763) (lf 136903761928345) (lf 3318163)) (node (lf 2214846487) (lf 140200551833759) (lf 7315677253) (lf 17046757502)) (node (lf 88858040197222780681601030) (lf 114912455614601) (lf 132507057873069) (lf 126456320278586))) (node (node (lf 1695903) (lf 11879702695) (lf 6107619411) (lf 3178765)) (node (lf 1253401) (lf 136901614182553) (lf 122060489179290) (lf 12214902838)) (node (lf 14966841503) (lf 6644392003) (lf 127558852821158) (lf 14630920282)) (node (lf 26940786663461) (lf 50033081294923) (lf 61030076833839) (lf 128657088397396)))) (node (node (node (node (lf 73733) (lf 16644915306) (lf 73733) (lf 73733)) (lf 10994736874783114616866) (lf 14027432133) (lf 1153054011597390000)) (node (lf 5570256915) (lf 1080961228892078224) (lf 120960574849172) (lf 3244315)) (node (lf 50031738707987) (lf 846779546229620890) (lf 140202699612375) (lf 17046741118)) (node (lf 11476967587) (lf 47833655337027) (lf 61030076801099) (lf 131951596797976))) (node (node (lf 1122313) (lf 1417261) (lf 7449731143) (lf 1153058409375531192)) (node (lf 83418980732527781374738436) (lf 3422855189) (lf 118761685827734) (lf 3342661)) (node (lf 17594132414484) (lf 34638576148511) (lf 655392) (lf 14362402902)) (node (lf 368677) (lf 1646665) (lf 62129722712109) (lf 116560447045686))) (node (node (lf 1417373) (lf 1433647) (lf 7583965257) (lf 3162371)) (node (lf 118207768879251) (lf 105015777091735) (lf 52232909905995) (lf 3187075)) (node (lf 4228112407) (lf 1144019321196232862) (lf 6577225764) (lf 11275477032)) (node (lf 127004935774371) (lf 119311039013061) (lf 131957301805228) (lf 139650460008506))) (node (node (lf 139273) (lf 12819226791) (lf 6107586579) (lf 3326221)) (node (lf 13745371906056) (lf 136351858360472) (lf 121510263619740) (lf 13422862408)) (node (lf 270367) (lf 4899512387) (lf 136905372803303) (lf 15704662122)) (node (lf 128104447402149) (lf 12175256455500821782594) (lf 69826438291503) (lf 119861129461846)))) (node (node (node (node (lf 1122437) (lf 17047683198) (lf 1122437) (lf 1122437)) (lf 129204361732267) (lf 15906480325) (lf 679987)) (node (lf 10403111059) (lf 417827) (lf 47834326425623) (lf 3309863)) (node (lf 102814874558611) (lf 12684984476) (lf 140202699579599) (lf 10201653272)) (node (lf 12013854883) (lf 56630687948871) (lf 486447590205374506) (lf 102265856147496))) (node (node (lf 110512261243017) (lf 7315267629) (lf 14966989007) (lf 8523726910)) (node (lf 702645114753925252) (lf 3355738132) (lf 136903762043093) (lf 3195211)) (node (lf 14832345243) (lf 69823216672799) (lf 811075) (lf 15436144742)) (node (lf 94569275629700) (lf 40136872591368) (lf 7315742797) (lf 128655075131446))) (node (node (lf 9961593105864873607174) (lf 7449485359) (lf 132505178579145) (lf 3227907)) (node (lf 100615985488019) (lf 855785096552530086) (lf 122610379350219) (lf 1187845)) (node (lf 10805829783) (lf 507936) (lf 56631493189671) (lf 12483436602)) (node (lf 100617059360931) (lf 128106595131529) (lf 62129856929839) (lf 126457259802696))) (node (node (lf 1187977) (lf 7583703087) (lf 5704925252) (lf 3260687)) (node (lf 119307280507017) (lf 32438948806682) (lf 8523604059) (lf 14362386518)) (node (lf 270361) (lf 46734412161093) (lf 136904835915945) (lf 2031761)) (node (lf 6789194545579406164104) (lf 129207314784459) (lf 62129789829200) (lf 16644751446))))) (node (node (node (node (node (lf 1204357) (lf 16644784218) (lf 1204357) (lf 1204357)) (lf 8560118009301034107016) (lf 5436448837) (lf 141303419347153)) (node (lf 1543675923) (lf 97318524526761) (lf 121510599237829) (lf 3227925)) (node (lf 7969822186296669536392) (lf 103916399583387) (lf 8523604047) (lf 15704342533)) (node (lf 2885984291) (lf 117111747322053) (lf 136904835670185) (lf 102264782405656))) (node (node (lf 188423) (lf 129204361715875) (lf 5436465223) (lf 141303956185273)) (node (lf 1677893651) (lf 3959840803) (lf 51682885550102) (lf 3309867)) (node (lf 120409073901723) (lf 8523341883) (lf 1144036915530023070) (lf 12482723847)) (node (lf 1351717) (lf 127007486189767) (lf 129758144512170) (lf 126455112319016))) (node (node (lf 9887797121271134814212) (lf 11879686309) (lf 1712209) (lf 17181958334)) (node (lf 47832447000599) (lf 34088551858198) (lf 136903762026697) (lf 3211601)) (node (lf 14832607389) (lf 140200551866543) (lf 15504007331) (lf 2031623)) (node (lf 56628003266595) (lf 128106595147973) (lf 893005) (lf 116560715481146))) (node (node (lf 1433735) (lf 7449468967) (lf 6107603027) (lf 3178761)) (node (lf 7895918115861830975622) (lf 101717107875993) (lf 122060556427418) (lf 11274616837)) (node (lf 14966579355) (lf 5570601027) (lf 128108608643239) (lf 14362001425)) (node (lf 8486285992611741450374) (lf 8560262142083443769480) (lf 69826572574767) (lf 117661971955796)))) (node (node (node (node (lf 1335443) (lf 16644882534) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 13758980293) (lf 1153054011597586640)) (node (lf 1812127763) (lf 797232803100295312) (lf 990910679573102740) (lf 3277079)) (node (lf 32437673631771) (lf 855787295844221098) (lf 69825364418639) (lf 2031621)) (node (lf 3422871587) (lf 116561924366468) (lf 1117024664621220008) (lf 119856968712216))) (node (node (lf 1237127) (lf 1053937981860438178) (lf 6375989323) (lf 140754200363192)) (node (lf 46731190542357) (lf 12282388627) (lf 122609976533143) (lf 3277119)) (node (lf 1286173) (lf 8523341871) (lf 770080) (lf 14227767303)) (node (lf 3020234789) (lf 1035941177416278150) (lf 1941613) (lf 139649252048936))) (node (node (lf 1286277) (lf 15906218149) (lf 7583965263) (lf 17249059064)) (node (lf 84023517438318590189256710) (lf 101717107957927) (lf 977398781112287384) (lf 3285391)) (node (lf 4228128799) (lf 860289795624386718) (lf 7315431461) (lf 10200743953)) (node (lf 88859811084653856798556166) (lf 128107668906183) (lf 131957302051020) (lf 128655343566906))) (node (node (lf 1695919) (lf 12819243183) (lf 5839151171) (lf 3195149)) (node (lf 18143619768341) (lf 101717040758936) (lf 121510733455565) (lf 12482723845)) (node (lf 8191210140627843104918) (lf 1613893) (lf 1044962122311188646) (lf 15435874321)) (node (lf 26391030841380) (lf 58829979623499) (lf 69826438324303) (lf 131955623329876)))) (node (node (node (node (lf 172037) (lf 139653681234026) (lf 172037) (lf 172037)) (lf 10994736881380318609451) (lf 14832771277) (lf 1153054011328954544)) (node (lf 10134659219) (lf 1466419) (lf 1761367) (lf 3277083)) (node (lf 10404224882845128286226) (lf 855786745484361882) (lf 122610245099679) (lf 1187847)) (node (lf 12013838499) (lf 47834058006599) (lf 61030076604459) (lf 16644243480))) (node (node (lf 40134926082057) (lf 3288703019) (lf 7449862223) (lf 2089087)) (node (lf 117108257235091) (lf 409636) (lf 999917878962077846) (lf 3227975)) (node (lf 10805813403) (lf 69823216705591) (lf 1859683) (lf 14630469639)) (node (lf 95119098552483) (lf 44535120453701) (lf 893035) (lf 117659958689846))) (node (node (lf 1679517) (lf 3288719403) (lf 101553901283135817486237712) (lf 3187075)) (node (lf 100615985504407) (lf 101717107859607) (lf 51683154083914) (lf 3219847)) (node (lf 6375596055) (lf 1144019320927797406) (lf 59380205125668) (lf 12214255633)) (node (lf 100617059377319) (lf 128107132035269) (lf 62129856929895) (lf 116561655005256))) (node (node (lf 270353) (lf 855780697969082534) (lf 102157552558725185994768402) (lf 3162383)) (node (lf 17593863946248) (lf 1531963) (lf 1826911) (lf 14227767301)) (node (lf 2214830105) (lf 46734412128323) (lf 132506789404873) (lf 16107044881)) (node (lf 101716705222823) (lf 12175328513094859710530) (lf 110620845065368920025317422) (lf 126458199326806)))) (node (node (node (lf 1220741) (lf 102815948431523) (lf 15906611405) (lf 6577340466)) (node (lf 12013723795) (lf 417811) (lf 51682885648454) (lf 3162411)) (node (lf 120407060603027) (lf 1564735) (lf 140202699579551) (lf 11274616839)) (node (lf 15235080355) (lf 98530627489893313900199942) (lf 130307900334283) (lf 109962437656616))) (node (node (lf 6198790635083801870468) (lf 11879686315) (lf 13893198023) (lf 8523595838)) (node (lf 954848892909928580) (lf 294932) (lf 119311441764505) (lf 3244363)) (node (lf 10805813397) (lf 96114251522628260181950494) (lf 811043) (lf 15704342535)) (node (lf 1368103) (lf 43985364631560) (lf 925805) (lf 131953610063926))) (node (node (lf 1302673) (lf 3154468903) (lf 941365585509941392) (lf 3260675)) (node (lf 118208171532435) (lf 855785096552530070) (lf 122610379350171) (lf 1089553)) (node (lf 12819112095) (lf 4161142816) (lf 60480052543558) (lf 13422362641)) (node (lf 127005338427555) (lf 8560262142083443769540) (lf 69826572574823) (lf 128656283091016))) (node (node (lf 1319057) (lf 3288703017) (lf 5704925204) (lf 3293455)) (node (lf 119309428007061) (lf 105016045559979) (lf 6376087583) (lf 14630469637)) (node (lf 88521290514576) (lf 5167980613) (lf 128108608430249) (lf 17046683665)) (node (lf 8560118009301034123428) (lf 129207314800843) (lf 62129789829168) (lf 139652339056726))))) (node (node (node (node (node (lf 1335429) (lf 139652607492186) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 7315497029) (lf 141303419347121)) (node (lf 1812111379) (lf 132503030849709) (lf 121510599237781) (lf 3277077)) (node (lf 7969822190145161576584) (lf 105015911276699) (lf 8523603999) (lf 15704563818)) (node (lf 3422855203) (lf 954875284611965060) (lf 1117024664621465768) (lf 109961363914776))) (node (node (lf 319495) (lf 129205167055019) (lf 6376005711) (lf 141303956054201)) (node (lf 46730922074131) (lf 3959840787) (lf 122610110881991) (lf 3178801)) (node (lf 120409073868947) (lf 4228309039) (lf 1144036915261587614) (lf 12483354682)) (node (lf 2751766563) (lf 127008023060679) (lf 129758144315562) (lf 128654135607336))) (node (node (lf 1286289) (lf 12685025453) (lf 5436465229) (lf 140754602934462)) (node (lf 47832446984211) (lf 30239925518358) (lf 119311307448473) (lf 3260753)) (node (lf 8117414157133615939732) (lf 140200551866527) (lf 15772442787) (lf 2031751)) (node (lf 56628540137507) (lf 110514274869385) (lf 892973) (lf 117660227125306))) (node (node (lf 1695879) (lf 7449600047) (lf 5704933443) (lf 3211529)) (node (lf 7896026205551489900678) (lf 136901614297257) (lf 999920078253801626) (lf 11275378728)) (node (lf 12819095703) (lf 6644342851) (lf 127008828350631) (lf 14362484822)) (node (lf 8486322024707295297670) (lf 8560262142083443753096) (lf 69826438324327) (lf 119860995244116)))) (node (node (node (node (lf 89070240841860) (lf 139653412798566) (lf 89070240841860) (lf 89070240841860)) (lf 58827831861283) (lf 14832738507) (lf 1153054011597586608)) (node (lf 5570224147) (lf 1080961229026328720) (lf 120960776315028) (lf 3162395)) (node (lf 50031738724379) (lf 855787295844221082) (lf 69825364418591) (lf 2031749)) (node (lf 6644097059) (lf 954875284611965060) (lf 1925227) (lf 126454038577176))) (node (node (lf 1368199) (lf 1053944578930204834) (lf 7449731147) (lf 140754200232120)) (node (lf 5704458261) (lf 12550824099) (lf 122060287959238) (lf 3350935)) (node (lf 1946378261) (lf 8523341855) (lf 6308888608) (lf 14228185172)) (node (lf 3020234789) (lf 1035945575462789254) (lf 7584194667) (lf 102266795671606))) (node (node (lf 1417349) (lf 15906349229) (lf 5436448841) (lf 17249059056)) (node (lf 87421443301523) (lf 101717107957911) (lf 1117012018962432152) (lf 3309935)) (node (lf 2080595991) (lf 1144019321196298414) (lf 7248560196) (lf 10201735192)) (node (lf 96218610196643) (lf 119310502125705) (lf 131957302050988) (lf 131953878499386))) (node (node (lf 927837191354318982) (lf 11745452199) (lf 5839151123) (lf 3244301)) (node (lf 18143619768329) (lf 136351858475176) (lf 121510733455517) (lf 12483338298)) (node (lf 1318945) (lf 42336097181763) (lf 127558852591782) (lf 15436226662)) (node (lf 22542538801160) (lf 58829979639883) (lf 69826438324271) (lf 16644735060)))) (node (node (node (node (lf 303109) (lf 16644964464) (lf 303109) (lf 303109)) (lf 96218878664867) (lf 15906513101) (lf 811091)) (node (lf 10403094675) (lf 450611) (lf 52232641470535) (lf 3211559)) (node (lf 10404368998033204142098) (lf 12685099180) (lf 140202699612367) (lf 1187975)) (node (lf 15235063971) (lf 56630687899719) (lf 495455339820105802) (lf 139648178307096))) (node (node (lf 79790579942186610048679940) (lf 3020251173) (lf 14027448523) (lf 69826438225983)) (node (lf 117108525670547) (lf 409620) (lf 122060220711062) (lf 3342663)) (node (lf 10537361557) (lf 69823216705583) (lf 843875) (lf 14630838362)) (node (lf 92370051022980) (lf 44535120437257) (lf 7315742797) (lf 119858981978166))) (node (node (lf 1679533) (lf 3288719399) (lf 132505178595533) (lf 3195139)) (node (lf 118208171548823) (lf 105015642841239) (lf 51683154083866) (lf 1089543)) (node (lf 6375858207) (lf 4228259873) (lf 7248314404) (lf 12215001142)) (node (lf 127005338443943) (lf 114912455598217) (lf 69826572574827) (lf 117661166649416))) (node (node (lf 401425) (lf 1450033) (lf 1744981) (lf 3211535)) (node (lf 17593863929864) (lf 34088820293674) (lf 6376087639) (lf 14228168788)) (node (lf 2214830105) (lf 5167947843) (lf 132506789404841) (lf 16107315312)) (node (lf 101716168335497) (lf 120410416455883) (lf 1974385) (lf 128657222615126)))) (node (node (node (lf 1351813) (lf 129204227498147) (lf 8707854109071898132676) (lf 1859763)) (node (lf 12013756563) (lf 3959873587) (lf 423386199232135190) (lf 3195179)) (node (lf 120409073885339) (lf 4228341815) (lf 1144036915530088654) (lf 11275395112)) (node (lf 12013887651) (lf 98531217785703672605851654) (lf 130307900334251) (lf 116559507521576))) (node (node (lf 7379382255801213173892) (lf 11611234469) (lf 14966972619) (lf 69826371108926)) (node (lf 954848893111279748) (lf 1499191) (lf 136903762043081) (lf 3260747)) (node (lf 14832378013) (lf 105015911309487) (lf 7181492323) (lf 15704580202)) (node (lf 56627600613411) (lf 43985364615176) (lf 7584194637) (lf 16644489270))) (node (node (lf 1433745) (lf 4228243499) (lf 1080978823360118928) (lf 3293443)) (node (lf 118209782145171) (lf 828762948696850582) (lf 121510733373595) (lf 1187973)) (node (lf 14966595743) (lf 393248) (lf 60480052543526) (lf 13422960712)) (node (lf 127005875298467) (lf 7969930299079227113608) (lf 62129856897103) (lf 131954818023496))) (node (node (lf 1450129) (lf 7583703085) (lf 46734747664404) (lf 3326223)) (node (lf 6789122479188201341064) (lf 105016045559963) (lf 6376054863) (lf 14630821978)) (node (lf 88521290481808) (lf 5704851525) (lf 136905372803273) (lf 17046839422)) (node (lf 8560081976655523119240) (lf 119860593524939) (lf 62129789599792) (lf 126458467762266))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ca40ec1d90ad9 0x74c2b6481f81b2 0x208e33b805a9043 0x16c32b86d50ced) (w 0x71c0e488258006 0x20a61d384ae904f 0x2072415c3350c75 0x145c271481d8c3e)) (q (w 0x1b0a417c3fd105b 0x19aa418c6750da6 0x20ce02286530da6 0x20de05888358006) (w 0xa41cc547001d 0x17542af46538ca6 0x11432c866c9077 0x16241fc677107b))) (q (q (w 0x16942d5824f0822 0xabc158800e9083 0xc0d988329087 0x211632b80029067) (w 0xb12423c5430c41 0x49c2724849818a 0x21360a2830e9097 0x1922427c0a30571)) (q (w 0x209a428c3470a3a 0x1392429c0c9018e 0x104427448558606 0x21662a2800e90af) (w 0x165a42dc64b0c85 0x166242ec5390b6a 0x218629c885f8b5e 0x1ac2431c2290b55)))) (q (q (q (w 0x84235cc6b90da6 0x12ec258486584aa 0x195c29d800290cf 0x119430e48698cb2) (w 0x21b629b855090d7 0xae2437c37f0aa5 0xa6415a4871852e 0x1a5436686a290e7)) (q (w 0x21d625c84b28d47 0x157235ac6d10d69 0x21de1cd849d086a 0xae243cc3a710e9) (w 0x15ba43dc017002a 0x1b4434c487d8aea 0xab4155800e8d33 0x220629b855290ff))) (q (q (w 0x12ca441c513096d 0x13d425848858722 0x222627d863c910f 0x18c2445c4bb0c5d) (w 0xff4275488d8976 0x11fa448c511111f 0x11fe00c801508c6 0x224e24e84330c71)) (q (w 0x1a4244ac5bd10d9 0x45c33b86918daa 0xa5c161467780b6 0xaf244cc32b112f) (w 0x18ea44dc017002a 0x1a3a44ec63d086a 0x15fc315468f8da6 0x10a62148638913f))))) (q (q (q (q (w 0x18aa450c3910ab9 0x9cc03748a38ae6 0x229e1d38568914b 0x18f2454c51b0c85) (w 0xd0c18748ab8a02 0x7642b548ad8552 0x14dc2ee855e915f 0x22ce29b85609163)) (q (w 0x177445ac5370ab9 0x22e6154830e916f 0x22ee00c80171101 0x18e245ec5050c7d) (w 0x49c18a48bf8be2 0x230e27a85309183 0x1692462c8bb0e01 0x6f417048c78c3e))) (q (q (w 0x114c29848c9863a 0x16c331867e9197 0x6400a84828cc7 0x10a621384288cff) (w 0x14fc466c3970ab9 0x23462c0864e919f 0x18f2469c5731189 0x15e446248d58656)) (q (w 0x235e28088d4918b 0x18ea46cc4c30c61 0x16d438248db8656 0x237e0de82c291bb) (w 0xb7a470c3910ae1 0x15d42b548e383a2 0x239e25e84b291cb 0x1872474c3a50ad1)))) (q (q (q (w 0x12da269c59709a6 0x1fc2475c4b10792 0x3da476c7fd0976 0x10641c648ef806a) (w 0xe1e20c838691e3 0x15aa479c3a90ad1 0x76410148f583ba 0xc64029831691ef)) (q (w 0xc66206838c862f 0x44c1f883ed1069 0x83c26b84d5021e 0x1b2c36748f98416) (w 0x23ee02d85f50cfa 0xada47ec37f0a9d 0xe5c24e48ff815e 0x194e32a86529203))) (q (q (w 0x11f232ac4e30ed5 0x24162318903815e 0x1952483c6110eed 0x11232ac4f509f6) (w 0x5ec078466b8cd6 0x5ec07a4909815e 0x24360bd835a9217 0xb12487c0ab056d)) (q (w 0xca40648911852e 0x245622985fa9227 0x184248bc23906bd 0x31425149198ba2) (w 0x24761c884a29237 0xd6248fc297058d 0x20fc02d49218472 0x230e4618648907f)))))) (q (q (q (q (q (w 0x196632c83791089 0x195a422c17b06bd 0xc34b89238daa 0x14e42d7854e924b) (w 0x24a60d88752924f 0x14e42db83810a9d 0x119c23488348b6f 0x24b60e185609257)) (q (w 0x314497c31f0589 0x24ce23686529263 0x24d61b983930775 0xd6249bc37d0a9d) (w 0x179c2af493983d6 0x24f61cb85609277 0x1fc03d82e70409 0x25062298600927f))) (q (q (w 0x15ec3bb883b0edd 0x7ec10281bd0b02 0x1daa4a1c07f00f6 0x1d8c323851310d6) (w 0xcac3b3877f0976 0xb1c16180c5063a 0x1d5c3a781bd052e 0x1d4c17382eb03fe)) (q (w 0x14e403f807b0362 0x1dcc3148627034a 0x250c49449458ef6 0x14e40d2877b128a) (w 0x140431c49298ee6 0x15724a2c5d71287 0x152431049478bce 0x252e192890c9293)))) (q (q (q (w 0x13aa4a6c3251111 0x16d43b9494f8802 0x254e20084e292a3 0x15b24aac5390aa1) (w 0x77c2b8495783be 0x14e4494855092b3 0x118c23e495b8ee6 0x25464a8895a92bb)) (q (w 0x15424afc2e705bd 0x175c31c49618b6a 0x1ec17388f692c7 0x65c310496580fe) (w 0x25a627b852a92cf 0x118c23d496b88a6 0x12c024891892db 0x11ea4b7c08100fe))) (q (q (w 0xa042fe497186fe 0x25d606284a092e7 0x7c24bbc17b0a59 0x6c444041f18502) (w 0x1c5c36f88589103 0xec41c683e090b3 0x18438b804b0dbe 0x24024bcc08100f6)) (q (w 0x342a4497b88c6 0x25fe14b861c92fb 0x260629b81c70abd 0x260e025804709e5) (w 0x168a4c2c0d9020d 0x6c415a49878a86 0x262e174874e9313 0x157a4c6c4530a55))))) (q (q (q (q (w 0x264629b898f8386 0xae24c9c5850ea6 0x12fc3184995815e 0x15e425f83e4932f) (w 0x2666040807b074e 0x1d5a4cdc5ad0a9d 0x21b245cc75b1172 0x25f4310499d8362)) (q (w 0x26861b68490933f 0x13c2473c0d911cd 0x268e023804b0a26 0xad24d0c0a31341) (w 0x30444249a5852e 0x218e2a38862910b 0x269e2ea853f0ab9 0x3644d4c2e9020d))) (q (q (w 0x18aa4d5c07d00f6 0x137418749ad8c9e 0xc943ad82a90a4a 0x11c18d863d063a) (w 0x13d4030805d0092 0x1d3a4d7c9a30efe 0x193430949b192ee 0x1d5c46a877e9367)) (q (w 0x26de2de8776936b 0x26bc4d184f51369 0x26be4c487529347 0x1ddc3b785dd1325) (w 0x24b24c9c57f1332 0x17429349998a6e 0x26c24dcc9a300c2 0x26724ddc62b0992)))) (q (q (q (w 0x1d4c30989bd8b5a 0x26ec2b985810ede 0x13d4040807f0ef6 0x192c3bd49bb9306) (w 0x13c24ddc9b91376 0x214a4dfc04b008e 0x15842ae846d0bbe 0xe5c29b849d094a)) (q (w 0x15ec2c2876f0ebe 0x26bc38a86db00e2 0x30425249af852e 0x4044e1c3911383) (w 0x1d7c3a784c507ca 0xadc229817b0146 0xa5c4d7852b0a5a 0x13d4040807d00f6))) (q (q (w 0x26ec3bb89a30ece 0xada4d1c9830ef6 0x271608489af8146 0x1d7c3a784c505d2) (w 0x14ac296845302f6 0x13d414c807d00f6 0x1dec4c189bb0eee 0x13c24ddc9a30eae)) (q (w 0x26ec3ad88ad09ba 0x12c02480470636 0x268e4d187571372 0x15424dcc5bd0a9d) (w 0xdb42a749bb8b5e 0x1d7a4e4c491138f 0x114c1b689cb87be 0x256c2fd854f0722))))))) (q (q (q (q (q (q (w 0x16c4040807b0aba 0x21643b787730baa 0x49c4a7495b8a6a 0x184025895b139b) (w 0xc6c189495b9346 0x20e409384eb0b42 0x12436f877712b6 0x187c02389a30e2e)) (q (w 0x273c42d877a939f 0x210c31049cf9346 0x13c438b86df139e 0x25da4e7c04b008e) (w 0x5ec29949d189ee 0x16a4eac45313a7 0x214c16146798cf2 0xe5c45a49d7858a))) (q (q (w 0x276e192863a93b3 0x12724eec8430455 0xc9445c49df8722 0x1dda45cc31d0656) (w 0xbac3a949e18bba 0xd640bd82810e9e 0x26743a949e386b6 0x1841d883e493cb)) (q (w 0x279e040807b0e2e 0x27a6229837f0771 0x23f24f5c37f0905 0x27be29b89ed8b7a) (w 0x21fe36f871710fd 0xc524f8c09f0251 0x16f42fd49f38b42 0x27de04d894e93eb)))) (q (q (q (w 0x18842d2819f13b9 0x27e625c882893bb 0x12444fdc36d1101 0xb9c05d875313fb) (w 0x27fe3b780470dbe 0x18c2500c839129d 0xe2442c83c513fe 0x2ec248887f0c42)) (q (w 0x219c25789ab01be 0x1b7c02584f30976 0x1d9c3bd89a3008e 0x280e2d084ea93ff) (w 0x7fc502c2ed0c61 0xe240dc81e7078a 0x12bc31089f70a86 0x25424884b1001a))) (q (q (w 0x1c5c030804b01c6 0x17c02e80490dbe 0x27de258807f00f6 0x241a500ca010c41) (w 0x273c3bf899312b6 0x20e409483ad0ba2 0x34c3108a0110b2 0x1c5c030804b13ee)) (q (w 0x17402480470dbe 0x260c257808100fe 0x1d5c4d187670962 0x21664df877b13fe) (w 0x210a483c32b1221 0x2442421c6df0e2e 0x210c3ad895b863e 0x268c25880c110b2))))) (q (q (q (q (w 0x210e4ff87570ece 0x11c02584bb09e5 0x210e421877b0ece 0x1d4a42cc1b110e1) (w 0x25143bf49938406 0xa0442249bf8eee 0xba43a9874f13ef 0x278c18f875712ca)) (q (w 0x18c44df89cf0eb6 0x1dcc4a887771086 0x27fe1548620937f 0x15424b7c96f137d) (w 0x16bc29c89bf8362 0x15cc3a987771403 0x25be3b9896f0af6 0x17c36f871713b9))) (q (q (w 0x12c2e9896f0a86 0xd32503c5730092 0x17432489cf0596 0x150c31089a300be) (w 0xeac2b442cb92de 0x150c24a871700c2 0x1dfc28089b49413 0x282426286310596)) (q (w 0x12c279862110fe 0x25bc2a18843008e 0x190c3bf42cb940e 0x3bc299487f8bba) (w 0x13243a783bd0946 0x1d7c421839708a6 0xb2c3b78983098a 0xd40de899281df)))) (q (q (q (w 0x189c31183bd0ac2 0x15724b7c07f00f6 0x3bc30b896f10fe 0x1d3c3af8453072e) (w 0x1dbc4d184c9098a 0x3be4c188430596 0xdb443fc5371371 0xe441cb89ca92df)) (q (w 0x1dba4c9c08100f6 0x264a45ac2cb116a 0x14dc2de88b5138e 0x210c165876f01de) (w 0x18061408600916b 0x264c4dac1bd0ac1 0x20e4248809505be 0x14dc4ee896f0c3e))) (q (q (w 0xc741a689e30ba6 0x1dcc3bf89cf0c92 0x3bc45a85d50bba 0x1b7c38b804b0bee) (w 0x268c02f805d0092 0x260c42182cb0ede 0x124405a89b081df 0x1c5c02588390712)) (q (w 0x277241cc57f0dbe 0x16043a98839137a 0x17c02486df0e2e 0x1dfc2f387730a02) (w 0x262c170483990b6 0x6f43ab831d02f6 0x235c455852d0182 0x1d7c1cb84a50ac2)))))) (q (q (q (q (q (w 0x14dc24a883913ce 0x216c3bf85010ede 0x22d62bf89e69073 0x1d7c1cb88390ab9) (w 0x12543b78537116a 0x260c16588431346 0x25da165c0ef0eee 0x216c3bf88398a02)) (q (w 0x268c16584c90e9e 0x3bc3bb89831086 0xb2e076895c81df 0x1a32421c34305c5) (w 0x16c065867b0d9a 0x6b414d82b49307 0x19b432b80450006 0x194432146578daa))) (q (q (w 0x7401084928cdb 0x201426287d89317 0x19d636986749327 0x26c629b85391011) (w 0x1ba4e3c167096d 0x147432349cb8e8e 0x12ec24749cf8696 0xa6414b87ae93bb)) (q (w 0x279e25f889e93c7 0x1242503c46512e1 0x1852504c01d0042 0xd143224a0b8512) (w 0x229601788a4941b 0xb0a507c3b50a55 0x284e14f8a11863e 0x117250ac53711f9)))) (q (q (q (w 0x16c42fd4417882e 0x286622985d5142f 0xd4a50dc64b0c55 0x57c2584a1d82d6) (w 0x12ca50fc13d02fa 0x287c0838a2187a2 0x184250fc2e901b2 0x255a511c3ab0872)) (q (w 0x1a41a749578a8a 0x5ac433434f86a2 0x77c171435182ce 0xa7c19a82f8944b) (w 0x28a60ec82da944f 0x17362e680570b9d 0xc5418681391081 0x210629b855e8b9f))) (q (q (w 0x17f2515c46b0fcd 0x6f40fd4a2d8b7a 0x144c3244a2f84ee 0x28ce2d887ea9463) (w 0x16a51ac2290619 0x18e2418c4551062 0x12fc3194a378bce 0x9bc18a4a398b0a)) (q (w 0xec26581069477 0x66c0cc830c947b 0x29060c981b8947f 0x290e04b81370179) (w 0x29162c284cb0c65 0xa463c8c70619 0x31416349239246 0x11ac24e4a47852e))))) (q (q (q (q (w 0x11436586709493 0x292e283863c8ce3 0x9941614a4d8676 0x11142984a4f84ce) (w 0x191a529c4f514a3 0x90c1164a5589ea 0x19d633a805a94af 0x29662e485cb00b1)) (q (w 0x42252dc165061d 0xff42214a5d8076 0x29861fe898694bf 0xc6a531c3fd0b51) (w 0x5142798a6580ae 0x29a61548a2894cf 0x15ba535c23d051d 0xb140de861b123a))) (q (q (w 0x8418c491d8592 0x29b620684008633 0x6da521c01d1485 0x7c0dc41b7803e) (w 0xe3e010838e8373 0xe321c4c0210711 0xbc0f2438d8042 0x79e01781e683cb)) (q (w 0x6ea0bec07d02f9 0x1fc14741bb803e 0x2fe00e80be851f 0x78a074c02d01d1) (w 0xb407341e3805e 0x39601680e481cf 0x2192071c02d01c5 0xac01f4235846a)))) (q (q (q (w 0xf6015803c807f 0xa4a0bfc07d02fd 0x1fc148429380fe 0xa3603f828c8523) (w 0x2ea05ec01d0179 0x20422f40bb803a 0x1176040845c88bf 0x102230c08108c1)) (q (w 0x841c540418056 0xeb601883ac8717 0xeaa1d7c031075d 0xc41d843ab8062) (w 0x219601088f08763 0xe1a478c57b12c9 0x130c4d543878042 0x105e040841692cb))) (q (q (w 0x29024d5c07f14d5 0x4c01c4a41847e 0x115603c84548073 0xe0a009c013006d) (w 0xa41cf40378032 0xe7e01483a08707 0x72a1cec0290739 0x9c0e641cb804e)) (q (w 0x32e01280ca839b 0xa0a059c0150165 0x150c2d5428380ee 0x33601280cc8743) (w 0x28f2535c54511e9 0xaac5124a3d85d6 0x29161758a44944b 0x22d2537c5d5119d)))))))) (q (q (q (q (q (q (q (w 0x27c4cf48b5898a 0x288e0188a22933f 0x214a413c027104d 0x16f42a84853804a) (w 0x196e32d800294e3 0xa32ec65d0005 0x1984001465f8cbe 0x198633780448007)) (q (w 0x16a022c6730089 0x19f402d466f8cf6 0x11d6364847480b7 0x1a0a339c6d30d39) (w 0x1b5434f467b8daa 0x1a0e36a86ba8cfb 0x1a12334c6d10cd1 0x1b4434546858da2))) (q (q (w 0x196e368865a8d17 0x1b1a34ec6cd0d7d 0x1b3432e469f8d9a 0x19be366866e8cbb) (w 0x197a35dc6cb0d81 0x1b2c02d465f8d96 0xe357800280b7 0x3a022c6af0089)) (q (w 0x19c007402d805a 0xae015800e80cf 0x3a017c02f001d 0x18c00740318062) (w 0x196032800e80c7 0x3a357c717001d 0x1c9c00746bf8e6e 0x1b1e38f800e8d83)))) (q (q (q (w 0x3a364c73b001d 0x1cac00746cb8e36 0x1b4639f800e8d9b 0x3a369c74b001d) (w 0x1c8c00746d58e8e 0x1c6e397800e8e2f 0x3a38fc733001d 0x24037400f8e86)) (q (w 0x2e005806e8013 0xe2037c6d900dd 0x8c00940398046 0xe603980388027) (w 0xfa009c0730025 0x6c01e403f8036 0x10600d8040807b 0x2902134c2691355))) (q (q (w 0x6c01546d9803e 0x1abe36f86ae8057 0x1afa037c6df00dd 0x1bbc36046bf8dfe) (w 0x1b1e37386c68d83 0x1b2a364c7030d91 0x1bcc36646cb8dc6 0x1b4638386d08d9b)) (q (w 0x1b52369c7130da5 0x1bac38b46d58e1e 0x1bfe37b871a8dbf 0x3a38bc6fb0e3d) (w 0x6bc436400f8e16 0xc7c0e182c2835f 0x90c2d5471b853e 0xc7c1ac471f8b46))))) (q (q (q (q (w 0x1c9e14c89888e47 0x1314395c5790c61 0x1cce1c4848a8e5f 0x16239bc3fb09b6) (w 0x1cee26d84ef0e3e 0x1cfe2d1871f0ba5 0x15c224dc49b058d 0x4a23a1c031005e)) (q (w 0x37c16e474780aa 0x268c276873a8e97 0x12440a1848a8e77 0x268c278848a9347) (w 0x29062a3800e9357 0x29ce0cf83ff0b55 0x29d63c680c50f6d 0x3a2020c07b0081))) (q (q (w 0xe141ef4a7782d2 0x29ee0b480e494f3 0x149a53ec6030b45 0x147a53fc06700c6) (w 0x149a28fc52300d6 0xcd431e452380d2 0x16f42da88109503 0x2a1629c854e9507)) (q (w 0x23543d74a878da2 0x26c42da854e9513 0x2a3654288149517 0x165a547c1650251) (w 0x16d440a4a918baa 0x18f2546ca8d1527 0x2a265448a95864a 0x14ba49dc53f1275)))) (q (q (q (w 0x5a40734a9782f6 0x1e3c50c87869533 0xb42594a9b8f26 0x1c7c1154a9d8062) (w 0x1b421f8a9f8b56 0x8a452c85a49543 0x2a960ee85709547 0x1eea553c1650255)) (q (w 0x3142524aa98b6a 0xf4c1ec86109557 0x2ab618f82f887a7 0x2abe228844d107d) (w 0xf922e7c2290b9d 0x169a558c43b0882 0xa7c1614ab38436 0x1ff427b8806956b))) (q (q (w 0x13ec28087f2956f 0x11ac2504ab7956e 0x1f9c27b87e49573 0x2af629b87f49577) (w 0x11ea55fc5370fd1 0xc35b4ac18702 0xa421583838706 0xdfc05483829587)) (q (w 0x14dc014847b12ba 0x19e21c1c53d0a76 0x14f45614ac58d16 0x23e42cc4ac78a6e) (w 0x2400586be91f3 0x1d4298476b8ed6 0x15e43154ac980f2 0x1f02566c4c51597)))))) (q (q (q (q (q (w 0x44c41a4acf863e 0x2b4e174862e95a3 0x15cc3164ad58992 0x2cc32e868695af) (w 0x2b6630f82dc8d0f 0x2b6e19c8337107d 0xb1256ec2811281 0x1a143494adf866a)) (q (w 0xd62570c1170166 0x112441f4ae38502 0x204422987dc95cb 0x11c4088882495cf) (w 0x6b415a4ae988e6 0x2bb606c82dc95d7 0x14aa577c44f0a55 0x6fc4124af1888a))) (q (q (w 0x3642584af38382 0x242a57bc4bd15eb 0x1ce441f490b806a 0x12ec3154af98eda) (w 0x1ad41b0839e95f7 0xd433c83bd077e 0xefe239865a873f 0x1ad627a80c110cd)) (q (w 0x194a57ec98d0f39 0x154a57fc46708d2 0x2baa580c61708f2 0x10fc5364aeb8532) (w 0x19de13086769607 0x17ea582c1b10aad 0xbe2583c5bf08a2 0xba584c2b7025e)))) (q (q (q (w 0x2c415b4b0b8012 0x14b2587c299161b 0x118c30e4b1182f2 0x2c560b9835a9627) (w 0x169258bc4630941 0xf9a58cc547043e 0x132c5654b1b897e 0x2c7e228852e963b)) (q (w 0x84a590c5390fed 0x2b2a591c1170d46 0xdfc2ab4b25897e 0x1d3c4b28766964f) (w 0x10a429549658eae 0x293c56280cc9653 0xdd423d4ac5858a 0x9940f6437588ce))) (q (q (w 0x14e4409425b84b6 0x77c1d48b0a9657 0x13041d384b2965b 0xaac15686d2965f) (w 0x2cce2618ad29663 0x221a59ac4630ff9 0x221e162863d0182 0x19aa59bc1990455)) (q (w 0x19d433c865b06ea 0x119c234892286eb 0x2c5a59dc9031673 0x14f44344b3d8a02) (w 0x2cfe2ba88a690d3 0x2ca21ddc37f0775 0x143445f4b298a0a 0x143628688929683))))) (q (q (q (q (w 0x224e26585790c65 0x2d0e23480a908f9 0x1eb25a2c4c315e9 0x2342504b478e4e) (w 0x69c41a4b4988de 0x2d3606c81049697 0x1ecc3c48b450fc9 0x2d4630f856a969f)) (q (w 0x2d4e25d84c90f15 0x13d42808af70ff5 0x2d5e224853096ab 0x12825acc5e71019) (w 0x221a5adc08508de 0xa645844b5d8986 0x1efc5aa87949613 0x2d7e00586d496ab))) (q (q (w 0xbdc31d80870ced 0x141c28282b705f2 0x2c2438e87510532 0x2c3634b098c7a) (w 0xc943938b0896c3 0x13fc4114b0989a2 0xe541de4b6382ae 0x2c245a34b658892)) (q (w 0x53c04681169613 0x1c9c4a687a296cf 0x1172584cb471612 0x2dc0a34b478816) (w 0x2b7e14f8ade96d3 0x208a5b5c5c7035d 0x14ca19bc339066e 0x243a5b6c07900ea)))) (q (q (q (w 0x54433b4b6f8532 0xadc17c82f70152 0x25c05d46778532 0x76c16d4b71826e) (w 0x7be0d881ee96e7 0x13a25bac1e10ae1 0x5940504b7782ca 0x23860de88e096f3)) (q (w 0x18825bdc10f09ad 0x2dfe1558b7d8a8e 0x138a5c0c2ad0c41 0xf141c44b7796ee) (w 0x2e1629b861c9707 0x187429a89df0ad9 0x20a625f8828970f 0x26a606c84c31351))) (q (q (w 0x229a395c4cb0e55 0x118c24e4b898af2 0x2aba5c6c3911717 0x11b424e4aaf80f2) (w 0x2e46229879c971f 0x213a4e0c9c105b9 0x14dc407484f834a 0x2e5604280cc9727)) (q (w 0x17ea5cbc393171d 0x20fa203c451080e 0x5ec0594b998642 0x2e765b884929737) (w 0x10341c44b9f89ca 0x2e8e0e18ab49743 0x2c5a5d2c17b06b9 0xaac5b942cb8596))))))) (q (q (q (q (q (q (w 0x2e9e2b9863096e7 0x2ea62ae86170939 0x128a5d5c5d70c75 0x18725d6c029004a) (w 0xdfc4934baf8a72 0x1e403b85fe9763 0x258c2ee88088bff 0x118c3cf4bb38c72)) (q (w 0x2d9e3478b66976b 0x2ede0c282370425 0x135a5dcc0950175 0xdb42454bbb88ca) (w 0x2efe22083ac977b 0x2c0164bc18966 0x2a7e30f8a9e9787 0x20d241dc53f1075))) (q (q (w 0x154c2e285c706e6 0x29430c829b0aa2 0x2f1615e82b50156 0x2f1e052829d056d) (w 0x2f260ec82e70401 0x2f2e23683930945 0x2f361628263058d 0x38a5e7c5450da1)) (q (w 0x98c4584bd182c2 0x17ec1da854e9163 0x2f4e2ee85370b7a 0x10c41b085010739) (w 0x17fc33186b70a9e 0x22c40ab85370b7a 0x10c45e980290c76 0x17742ae85dd0c72)))) (q (q (q (w 0x150c2b4439d8a6e 0x198e0d588328bff 0x1ade29e829b0c39 0xc32419c403006d) (w 0x186415a48b18686 0x153a5eac55117a7 0x2f5e29a8bbd977a 0x8425ecc1b117a9)) (q (w 0xc5212ec25d0316 0x1e5a5edc30f0482 0x13fc5554bdd818a 0x2f8608f84e897bf) (w 0x20925f1c4651205 0xf9a5f2c3990736 0x14c2e84be78afe 0x6cc4aa45d180aa))) (q (q (w 0x2fa60af817c92ab 0xd325f5c4bb1411 0x10fc2744bed82c6 0x2fc6231897497df) (w 0x19225f9c5bd001d 0xffc5fac3470a32 0x9bc21e806f0456 0x15ac2d185a50ad2)) (q (w 0x1b3438186d10af2 0x174c1bf85370a72 0x235c30e87130c96 0x187c027805108f6) (w 0x262c37b8463052a 0x1400386fb0dd6 0x2fe6062890897ef 0x2c41c083791069))))) (q (q (q (q (w 0x2d0c0d981ab17f7 0x445ea895d08f6 0x16f423186dd0dae 0x26243634bfd8dee) (w 0x1c002858117ff 0x2ffe1758bfe9803 0x1c0028c010c5a 0x1b8c5fe870b052a)) (q (w 0x1bec3758bf717f2 0x18c25fbc98b0dee 0x1b342658bf98b0a 0xba4393837f0dce) (w 0x1bdc23d89030dc6 0xaa43778007000a 0x262c37b846317ee 0x30c57946e78df6))) (q (q (w 0x25dc365498b8ac2 0x282400280070992 0x1b9c026805109e6 0x2ff64ea800e97ef) (w 0x13d4280871310b6 0x132437986cb17ee 0x142798a09098a 0x1bec026800700a2)) (q (w 0x15e41d540518dce 0x3c50086c68dcf 0x1c00285730af6 0x4140ad817c97ef) (w 0xa043914c038212 0x301e14a82b6980b 0x1b8c2618bff0c61 0x1c0028c07015e)))) (q (q (q (w 0x1445f586f7052a 0x7400d8b4c97ff 0x302605789ea969b 0x2fac37b89ef0d91) (w 0x1c002800f00a2 0x15ec58286c69817 0x300400785bd1816 0x2ffc14a8007000a)) (q (w 0x1445f586f706fe 0x30065ec86c680a3 0x3c605c5bd1339 0x15fc36386c9181b) (w 0x14436685850af2 0x146003800517fe 0x18ba5ffc28103d9 0x6c415c4c0f85d6))) (q (q (w 0x14ec29e86529823 0x41406b817c9827 0x13400e801b0212 0x7400d8c02982b) (w 0x5941884c17809a 0x14436a4c1982d6 0xb0a028c007000a 0x89c2d24c1b8656)) (q (w 0x9ec52785fc983b 0x307e0bc835a949f 0x2572610c4c10961 0x22f2098c35b0262) (w 0xce452548bd8bc6 0x292e1918b148673 0xc7458ac4f50c91 0x32606484a09847)))))) (q (q (q (q (q (w 0xc3a612c36307e5 0x18f426b831d0216 0x21c08a4c2789f6 0xb140aa863c9853) (w 0x78c2b841558676 0x30ae0578c108677 0x2aaa616c58105d9 0x248c5b18823072a)) (q (w 0xad41638bcb0306 0x1b7436b8011178e 0x2d5a163c0c5052e 0xb1c379439589fe) (w 0x28245f584c50df6 0x1bac4868329064e 0x1c00288ff0dfe 0x1436a86eb052e))) (q (q (w 0x13dc4ba42c7800e 0x30c618d830e985f 0x18c2619c3790cb5 0xc3c3604c358af6) (w 0x5841628167063e 0x1c00280c101d2 0x1bac24a829700a2 0x30e618f835a986f)) (q (w 0x2d2a61dc16f0201 0x8b41894c3d835a 0x89c1a28314987f 0x310e18e86489883) (w 0xa5c15a89390581 0x1c00282eb0d8e 0x1b5416386e30dd6 0x1460a81010182)))) (q (q (q (w 0x1b8c00e801b000e 0x130c36a4c15858e 0x146218c15188b 0x5f416386e3000e) (w 0x31140804c15809a 0x6c00380050182 0x311e16386e3003a 0xc52624c4310ab9)) (q (w 0x2fdc36a4c4b844e 0x1c1c2a4826f0ade 0x1b041a28c41062a 0x2a9c375805112b6) (w 0x144c28d806f009a 0x12b40028007182a 0x7400d81010182 0x1340be8c150c42))) (q (q (w 0x311402882c70dc6 0xb1c3718005000e 0x5f462389108e0f 0x1c1c389832b009a) (w 0x15dc2b547078dd6 0x2fde0608910954f 0x4040268be90961 0x1b8c06b801b003a)) (q (w 0x146228707058e 0x1c1e16386e3000e 0xdec1b882371069 0x25b4439818f05ee) (w 0x1b5c008861d0262 0xb1406384630dba 0x1bac18f8297156a 0x1bec38784cb0de6))))) (q (q (q (q (w 0x31e16386e30e0e 0x24440608c3b1871 0x1b8c00e801b018e 0x31e375831f058e) (w 0x1c0638a090dfd 0x132436a4131800a 0x1406386ff0262 0x31e16386e3000e)) (q (w 0x15ba098c1591861 0x248415a418f83ae 0x24860c182b4846f 0x13c026831b186d) (w 0x1400386d4982b 0x5f40ae81309863 0x4c6028804f009a 0x1c1e3838c150df5))) (q (q (w 0x1b1c60ac2971311 0x6c38380ff05d6 0xb1c37186eb003a 0x31c3608c310262) (w 0x237a063c005000e 0xb1e1958131852e 0x191a375c46508f9 0x1c2c383c4f50c96)) (q (w 0x30de32588a291bf 0x30ee299842708a9 0x2482622c25706b1 0x98c622418d831a) (w 0xb8c06c82f29243 0x3116063805105b6 0x2092623c1e505c5 0x6f41714c4d88da)))) (q (q (q (w 0x314613981e4989f 0xa3a629c3430c91 0xb6425b4c5584da 0x316628b864898af) (w 0x7c5e4c57b1791 0x168a00fc0c70036 0x130c5a64c5b87fa 0x13246014b4d818e)) (q (w 0x76026801d0036 0x317623584f70941 0x14cc18e845311bd 0x1bcc0bd890d0a5a) (w 0x743658a09098a 0x237e00280071862 0x1b2c46f88390e25 0x30c45f5801d0df6))) (q (q (w 0x240a00ec007000a 0x1b2c41cc8ff0c36 0x317e2bc83e091bf 0x3c2630c31d1219) (w 0x5ec63082dd0182 0x7437b8051015e 0xdfc4b640f1818e 0x132c37d86f318c7)) (q (w 0x3c43718b4d182e 0x300200ec01d0dee 0x7436a401f803e 0x1b2a00ec007000a) (w 0x1406080d91212 0x1282078c0c7000e 0x6f41004b4d8a12 0xd0419f806e9803))))))))) (q (q (q (q (q (q (q (q (w 0x14ec2a9406f818e 0x179c31d4c1786e6 0x304430c886e98cb 0x11ac5a64c118362) (w 0x319e1ce800e969b 0x311a634c0ab0579 0x144003806901c2 0x28ec0f24c6b818e)) (q (w 0x1440038c451477 0x2bc15e4c458ab2 0xba45f586cb0dee 0x7406381b1188a) (w 0x4ac00380050d8e 0x14026855918d6 0xd0c4448712809b 0x1afc063804d063a))) (q (q (w 0x1bba026c005000e 0x1b1c02686bf8e4e 0x1b1a026c007000a 0x1afe00380050d7e) (w 0x31c377c3431461 0x157a444c04d0d7e 0x2fac37b80f1189e 0x31c29b805105e6)) (q (w 0x12dc26083ac988b 0x311406380d915ea 0x3112627c559003a 0x1b40f282e301b2) (w 0x156400e8051189e 0x12da028c0c7000e 0x7402882d31142 0x1b52028c0c70a6e)))) (q (q (q (w 0x31c6228c4f85d2 0x1bc0038005003a 0x1afc02680510a22 0x12c45298be6809b) (w 0x3c447786cd097e 0x1b2c37b817b015e 0x1c2c38782e917d6 0x8400d804d0bba)) (q (w 0x1c00286c7003a 0x6e4448713018e 0x1b7436b80111789 0x31c00e82e90d96) (w 0x13143798005000e 0x1bfc6188a090362 0x241400380050d8e 0x31c00e82e90d96))) (q (q (w 0x6c37d8005000e 0x4600380050daa 0x12c200dc3ad096d 0x13dc24e40218a2a) (w 0x1461cb804d88d6 0x1400882e70da9 0x4600e80c7000e 0x184451183c91411)) (q (w 0x17fc2b581e1051a 0x13c1798beb0ae6 0x22ba027c543018e 0x150c027806f8aee) (w 0x16f42da870b0da2 0x31c00380050b5a 0x1400f870e809f 0x44381804f000e))))) (q (q (q (q (w 0x5840724011803a 0x1bfc0758010803f 0x4600280071072 0x1b8a027c5431839) (w 0x1400e8011189e 0x3042002c0c7000e 0xa6c15c4007815e 0x210c36040118356)) (q (w 0xa5414b82990dbe 0x76002802f005a 0x31e0e0825b0abd 0x208c0f6823b1079) (w 0x6bc5a540f195e6 0x10c425041af90da 0x31c078423b8946 0x31e29b8c3d035e))) (q (q (w 0x3c61c083790cc5 0x1b220d7c5010a55 0x15c212dc5dd0e86 0x1412d44a38a86) (w 0x8fe11f822a84b7 0x7fa35fc4bb1539 0x10341ff46d784ee 0x1afe00286be8dbb)) (q (w 0x2ea371c4c70201 0x1bce2458493098e 0x2ea37bc41b0711 0x175448a46fb8282) (w 0x51409d83108e07 0x2cec33380388e17 0x2bc0bd801101ee 0x3de38a86db0023)))) (q (q (q (w 0x296202cc00500b1 0x1454e4667800a 0x1c4e00287428e1f 0xba018c0050061) (w 0x14033402f800a 0xb6002802c80cf 0x1cea031c00500c5 0x1453f473b800a)) (q (w 0x19600280648e87 0x2a8a2e7c0050b9d 0x145854889800a 0x28260028b2c91df) (w 0x2e3a002c0051785 0x9fc41f4a5386c2 0x29fe31481fa94b3 0x2a7603f807b03fe))) (q (q (w 0x1604024804b0ba5 0xe1e1ec83869547 0x2c2e3fa8ba30f8d 0x1b2a596c2971709) (w 0x2cee3a7800b0012 0x1a761fa869d0d29 0x155a5a5cbef09c9 0x1b7a2abc019002e)) (q (w 0x2e3e3ab800b0012 0x15aa49bc5c5126d 0x2f4c2a94bc383ae 0x34c2a2802e97a7) (w 0xe9c43c8b3f0ade 0xefe23883be97d7 0x2fbe20e814500b1 0x262a608c4bb0915)))))) (q (q (q (q (q (w 0x17c430b846d08de 0x262e5d4849d094a 0x1b7a618c3450c91 0x16a2622c2af0562) (w 0x314416e4c4f8452 0x186c24d4c6b85be 0x31b6173862c8937 0x186415c4c6f8b02)) (q (w 0x41c04a80e88573 0x1ec02e8c718212 0x2743104c7380fa 0x16f429a89be98eb) (w 0x23fc3998762937f 0x16143ab874f052e 0x26fc3a982e705d6 0x18bc31580ef0096))) (q (q (w 0x1fc2d686128e67 0x14d447e89bf8102 0xe24245876318ef 0x1ccc3bb857f0ebe) (w 0x1cce31580ef0096 0x1aba63cc12709d1 0x100427285470136 0x12c427d86550ed6)) (q (w 0x12c27a85010ece 0x195602f805d00c2 0x16142b189e50edd 0x20403d83e707be) (w 0x16f40258477071a 0x1d7c29a88fc93cb 0x24624f2c5bd13ca 0x12402585430ae6)))) (q (q (q (w 0x1d5a63dc08100fe 0xeb425980df11aa 0x16d43b985470d5e 0x1dbc4bd88fd0ece) (w 0x1dfc3af865518f6 0x27943bb864b17ce 0x1840258477071a 0x3bc29a808100f6)) (q (w 0x22e41ad46558e66 0x2d43a7831b02f6 0x22e60248047012e 0x22e435785471231) (w 0x123c040807f0092 0x15fc399864b0efe 0x19543b1848b0712 0x26e2399c04b01de))) (q (q (w 0x1ccc3bb836d0a6a 0x3bc32a87630916 0x13141c484928cab 0x161460587528e67) (w 0x1dbc32a84c512f2 0x79c551893e9173 0x16b44ce8753153a 0x1240dc865500be)) (q (w 0x2a7248cc76f0a8e 0x16f44ce8753136a 0x6e445c875f072e 0x195429a80490a8e) (w 0x26ea024c7670ede 0x1d8a45cc7731252 0x12fc25d875f13de 0x22e42a180490ede))))) (q (q (q (q (w 0x2582024c6550a6a 0x14d42a187731252 0x16b447e47738caa 0x14d4040807f0c22) (w 0x31da45cc0490eee 0x1ddc45c86550c46 0x15fc4bc48b98092 0x1d8c45c875f097e)) (q (w 0x1dcc02487770caa 0x20403f86109173 0x25443b989189253 0x21c43ab49198caa) (w 0x16043a98c6b0362 0x25448c89290c52 0x28c4a885470d5e 0x1ddc3b988b90e66))) (q (q (w 0x3bc30f804b0092 0x1b1422a40498caa 0x1abe09383128cab 0x1392024c0490ef5) (w 0x5c429647338136 0x22e600680bc8ee7 0x17ea48cc28106bd 0x17f2213c427086a)) (q (w 0x29622e1c5c304fe 0xba4318492984f6 0x41c04a80bc92a3 0x1f403d80470212) (w 0xdee1bd847a92f3 0x54e31e81530941 0xada4dac0490c41 0x1244ff49bb852e)))) (q (q (q (w 0x296604c862093cb 0x21243b389dd0176 0x18c414b82eb0e9e 0x12402384c50b0a) (w 0x11e07787570656 0x3bc02583891821 0x12c46b87668097 0x15a2023c757008e)) (q (w 0x12743b783910af6 0x1d7c28080491202 0x118c1758c730996 0x12e02387630ece) (w 0x118c02589750e9d 0x1d8c3ab87670a02 0x7a407b404b808e 0x12dc39980e281ef))) (q (q (w 0x114c1bf83b90722 0x3ac077805d01ee 0x235427a84fb0ed6 0x1d5c02f805d00c2) (w 0x17602580470ec6 0x1d3c17584c312f1 0x11e023804b00ba 0x1dea025c4bd0961)) (q (w 0x26543a74047808e 0x7fc10181a505d6 0x1ec14b8897037a 0xbac101405d80fe) (w 0x225c42481bd0e9e 0x17e03f807b052e 0x1d9c0ff884f13b9 0x17402f81bd0ec6))))))) (q (q (q (q (q (q (w 0x1fc03d8297112e 0x13ec46a405d81de 0x1604195805c80bf 0x1d5c02387770ef6) (w 0x1761858620808f 0x1d5c0238c150ea5 0x3de2eb8972808f 0xc2e1548b090eb5)) (q (w 0x68a399c9e5008d 0x1ccc3ad47578376 0x1d6a399c63b064a 0x26d23adc2a91296) (w 0xcbc31e430b8616 0x2d5a4cac507109f 0x22d44f049e58a0a 0xe5c25249e18ede))) (q (q (w 0x22d4083875f0182 0x125403e807b0992 0xec41f2407d8ab2 0x25ec3af84cb0afe) (w 0x17743bb807d0ec6 0x20403d80610ab2 0xba428084950e66 0x2e9a03dc0470ef6)) (q (w 0x23c4185407d8992 0x1dec03d876f0617 0x1d8a03dc635008e 0x22d603d874f120a) (w 0x18d445a830b13c1 0x12543bd8733008e 0x22d60bd88ca8617 0x15cc4f0c3ab0ad1)))) (q (q (q (w 0x262a024c04900c2 0x1ddc024876f072e 0x1c436d8753116a 0x1d3c28084950e2a) (w 0x1dec185875f00f6 0x6942d685508093 0x1ddc2c0893f0c22 0x23c43b785dd0a6e)) (q (w 0x1ccc023808100fe 0x26d2024c0490ef6 0xafc02489650eb6 0x2122023c77b008e) (w 0x98c4204049852e 0x72a030c5f30c76 0x114c50b4071924a 0x14f40c1855080f7))) (q (q (w 0x2060cd862080ff 0xd6c1af82590505 0x1b6e58a852c8617 0x5ec1ad8715863a) (w 0x1d6e023877f0e67 0x1dda478c39b17bd 0xb6a3bbc5bd137e 0x131c247492583a2)) (q (w 0x1dfc32589b6927f 0x11e3bb877b008e 0x1d8c3b38c630ebd 0x1d3c26484c30996) (w 0x1d4a3afc77b0eb6 0x25e4175875397b2 0x1d7c023875b0e9e 0xa5c4d747638ef6))))) (q (q (q (q (w 0x1dbc29b8bbc8ecf 0x1d3c17586310af6 0x1d7c02380ef0eb6 0x11c3a9877b0ec6) (w 0x3be24d8974808f 0x208224dc19b03c5 0x141445f474f8756 0x1d6e00680ba8ea7)) (q (w 0x1d7e154834305b5 0x12723b1c3351569 0x2c477476f89fe 0x1dee02388a48eef) (w 0x20323bfc0b50141 0x1c4a410c7ab03b2 0x229602380090016 0x229200fc09b003d))) (q (q (w 0x25c43d848e991d2 0x2c00486c891df 0x10e41f34965808e 0x150c5e7497987c6) (w 0x26de04d8bd0936b 0xeb20c9c193047d 0x9bc59b423f887a 0x22c615488b0937f)) (q (w 0x313a419c3631065 0x15145524a178a8e 0x251e29f8946953b 0x2b0a551c36b158d) (w 0x1c0457c4aa586d2 0x29ce30f8a729587 0x2bca563c29911fd 0x18d45844af3804e)))) (q (q (q (w 0x2cde0148be495f3 0x30f2078c01701e1 0x4dc02c4017802e 0xab43a54b57808e) (w 0x16e62dc89548e97 0xe0a4aac58f1515 0x23fc3c7438388c6 0x2f3e5ec87a49517)) (q (w 0x1e2a3bbc0470eed 0x23fc3c14bd191fe 0x1fe460587a097bf 0x2f9e47f878097cb) (w 0x313e2d685a31505 0xf8c1f284130719 0x31de59b849c98e7 0x79263dc3490c89))) (q (q (w 0x31f617383150332 0x41263fc1410635 0x5f40bf813d0076 0x320e0ea82da9903) (w 0x138c09d841909e5 0x117a642c31909d6 0x13ca643c4370816 0x13ac271813b082a)) (q (w 0x88c1864c89990e 0x119c0d588369917 0x323650a87de906f 0x323e3f4887f0fd9) (w 0x153a648c8390f1d 0x32443f44c938a6e 0x11c0048004992b 0x325e18f890c800b)))))) (q (q (q (q (q (w 0x1f3a64cc09b0251 0x14c2794c9b8b7a 0x138c09d8128993b 0x59c1a64c9f89d6) (w 0x328e0d8879a9943 0x1f3c3cd8c0b0f95 0x329e2078400994b 0x251a654c29f0c39)) (q (w 0x10bc47d4cab872e 0x18f431c84d504ce 0x32b62f3899091f7 0x8fa657c36d1371) (w 0xb2c2964cb1897e 0x32d611e828c9967 0x25c2067c0cf00c5 0x32de1bf89b90c2e))) (q (q (w 0x2d1a4efc9df0ad1 0xbac52e4cb9886e 0x32ee0b380a094bb 0x30a265ec0dd00c5) (w 0x54626c84d502a2 0x19ac33a8297149d 0x30a61d184ae89b3 0xb8a64cc1611931)) (q (w 0x15ec2b54cbf81be 0x330e21e83fe9983 0x2de630f816916f1 0x33162a382710455) (w 0x169a663c67b0d11 0x1b02662c5a3198a 0x3326023800b0012 0x296a665c4ed09d1)))) (q (q (q (w 0x2540714a5b82d6 0x333e09d8c98999b 0x3346275888309c6 0x38a5b0c04716c1) (w 0x334e25784b70982 0xf841ee84cb0079 0x206266ac0470af2 0x10742494cd78656)) (q (w 0x146c5af4cd98836 0x285266dc0470a3a 0x146c0044cdd8b6a 0x336e0238cdb0a3a) (w 0x11c28b85191395 0x2d7e0238b5e9397 0x6e266fc2e515d9 0x14e44b04ce18496))) (q (q (w 0x1984086867892c3 0x198625e8490821b 0x11c27784ed00b1 0x2616172898499c7) (w 0x2c672c0310add 0x339e02387770012 0x15d4674c3a50add 0x166023805899d7)) (q (w 0xf201fc047007d 0x11c333403d808e 0x287e0238a1e8ccf 0x2a004c0470011) (w 0x11c2e7400b808e 0x222602388888b9f 0x2fba504c0471411 0x2d449f4047808e))))) (q (q (q (q (w 0x33b610e830c97df 0x33be29c85b50b31 0x20fa678c1df06a9 0x89400543ed87da) (w 0x2e961408ba499e7 0x286a67ac3490c91 0x18c267bc4c50afe 0x16142628cf985ce)) (q (w 0x33f625d84ae99f7 0x33fe17482e70079 0x138c08f83fb00b1 0x106c02c4d0189ca) (w 0x106e4ee8c110282 0x340e305860304a1 0x340c14885cd04a1 0x1ac02c812b07fa))) (q (q (w 0x76416f4d0580da 0x66c0ca81fe9a0f 0x342e14486109a13 0x4d607f813502f9) (w 0x34360f0834905b5 0x15ba687c4390755 0x15140164d118afa 0x804122828e9a27)) (q (w 0x199401c4d158406 0x78450484b68073 0x22942b184b68ccb 0x2c38b4d1799ce) (w 0x240184d198012 0x9241464d1b8752 0x12da124c6150c1a 0x243694d1d81be)))) (q (q (q (w 0x348613686129a3f 0x348e1718cbf0059 0x1922692c0d505c1 0x15f46744d278882) (w 0x34ae0ea82e09a53 0x34b624889a30175 0x30a2697c1d505c5 0x78465f4c298972)) (q (w 0x2a72698c2ad0012 0x7841718d23095a 0x34d601885709a67 0x784699861f0556) (w 0x34ce28e851b1a62 0xc5452d82410459 0xbca120c1650552 0x146c3bb4d3781a2))) (q (q (w 0x34ee2a286de9a73 0x125f5c57517d5 0x27e443c851d0a36 0x34e628e8d389a7b) (w 0x344269fc27303c5 0x43c5684d11874e 0x350606984b695a3 0x18726a1c543114d)) (q (w 0x11943f94d45854e 0x13a26a3c96d08f6 0x11ea6a4cb4b14da 0x21bc5a18483106e) (w 0x347e0058d1e906f 0x352e0e085eb0abd 0xcc619883331045 0xcce0b0809b01d1)))))))) (q (q (q (q (q (q (q (w 0xc526a6c27306a9 0x2d7a6a7c16702c2 0x5041894d518012 0x26d43644d53823e) (w 0x96e12d85dd0bae 0x205c6aac5d51459 0x1fea6abc80d1026 0x35663df87950092)) (q (w 0x19446adc5170c85 0x1eec50c87b89abb 0x138a6afc7b10f7a 0x16146824d618632) (w 0xfdc0cb83890c86 0xbfc08f84e30c42 0xabc0068b4b0612 0x2a32682c5171aba))) (q (q (w 0x14d42a74d5d8c7a 0x358e54182af0346 0xabc6b1819d0c41 0x13a418482af12ce) (w 0x358e1b68319142e 0x35726b2c5450c41 0x285c27184f5063a 0x35a6682836d1acf)) (q (w 0x355a6b5c5010ff5 0x161c0da825104ee 0x1641fe82af1aca 0xbfc6b483f7023e) (w 0x1fba6abcb4b0612 0x25b43f84d6988f6 0xabc3104d6d8ffa 0x202c1cb87de9adf)))) (q (q (q (w 0x1b414882509ae3 0x206428087f89ae7 0x1eb4605880e9aeb 0x35e628087f49aef) (w 0x35d46bb8d7b873a 0x259e4b38d729afb 0xfdc1c480590b0a 0xbfc08f830909c6)) (q (w 0x35ce1578d571696 0x20443fc8d71128d 0x2a326bfc8191016 0x1625d9cd7f1766) (w 0x2ecc2c2838512ce 0x13d4288843f142e 0xc24682836d1ae6 0x35945a582ff023e))) (q (q (w 0x259e1578d571ac6 0x204a682c28d1365 0x1b46824d5792aa 0xe2c2c184e30a2e) (w 0xc641c680570826 0x15fc1c54d6392ce 0x2dc26b1c9671ac6 0x5f424782ef18e2)) (q (w 0xf6c2c184af0686 0xfdc21e838907b2 0x47c0358517105a 0x2d644094d739696) (w 0x204c632880c96b3 0x15d418e8d819036 0x138c1fb83fd0712 0x360e4b38d631ae6))))) (q (q (q (q (w 0x13d46c2c31d0c79 0x360c4b38d731036 0x6c43d34d639ac6 0x35ce4d8855312aa) (w 0xe24206882d1acd 0x259c1b68d630afe 0xd4c28b84e692cf 0xe3418c80550252)) (q (w 0x259c036806b001a 0xf641e284ae9ac7 0x1f1c23187c49acf 0x1fb423187f89b07) (w 0x362648687929b0f 0x157a6c5c90d0f1d 0x4f405e4d8d8a7e 0x1e9205ec105020e))) (q (q (w 0x2042b84d8f95c6 0x364614c82f88103 0xe246c9c3d9091d 0xfdc09481371b2b) (w 0x3428b84e31696 0x358e6b1896700d6 0x1ff4407893d0fc5 0x365e58487d0927b)) (q (w 0x1f3a6ccc1370251 0x1f4c3e58d9b873a 0xd4a6cfcb091b3b 0x259c6b1806b00da) (w 0xd2c1a4800a92cf 0x3409484e89ac7 0x5ac0b184e69b43 0x35526d0cda11b47)))) (q (q (q (w 0x205440c8d558502 0x36826d2c7ad101e 0x36861c6831900aa 0x35e26d3c2710b49) (w 0x18f431d8d750bba 0xd1427a8d5c9b53 0x285c271816b0016 0x259c18e836d0632)) (q (w 0xd1c0054da19b42 0x88c0d14dab868a 0x36b602a8d948347 0x346a481291b32) (w 0x369a6d0c0691b42 0x36866d08daf8a8e 0x18ba4d9c26d1365 0x13926d8c2d30c9e))) (q (q (w 0x36d60b58db382c6 0x2a6dbc4a70755 0x36864b38db51b42 0x26726dcc2af1ac9) (w 0x36ee3d6880f1526 0xc746dec36d1ab9 0x29b427184f51b7f 0x259c6da800b068a)) (q (w 0x36d40058daf1b42 0xf141c5496792ce 0xf54209838e9b43 0x37061ce88169b5f) (w 0x1f8c4078a931429 0x19043264dc38fe2 0x9b46d786130afe 0x118c6b44daf8716)))))) (q (q (q (q (q (w 0x35a61b687ef0ff6 0x37161b68a830a9d 0x35a42bc8dc79362 0xb26b4c38b0a26) (w 0x36842598dc98136 0x149c1ec831909d2 0x1b418c838b09c6 0xc642718d6900d2)) (q (w 0x366604b8d989ad3 0x259c2718daf1ad1 0x2ec440c4d698632 0x36be3f888150fc6) (w 0xe326e5cb090f89 0x1d1e27480090e8e 0x20ea6e6c9110f7d 0x16d45434dcf8386))) (q (q (w 0x20b40048dd18da2 0x368e18c8da306da 0xcea6dec4f51b79 0x36f46b0433b8af6) (w 0x35a44b3831d1b46 0x35a638787429ac3 0x9426d1c1b704a1 0x160c0db8dd3862e)) (q (w 0x10346ca4dd58c16 0x35240b18d9909c6 0x104c22e4d959ac2 0xbe43e84dd787aa) (w 0x1e6a6ecc10b13c6 0x2a0c17c8ddb97b2 0x37644cf857b13c6 0x153a6ecc10b00ca)))) (q (q (q (w 0x37626eeca831362 0xc7413683490c26 0x246d681289bb3 0x145c3208dd71bb2) (w 0x35240b18d991b2a 0x19326b0cd6112ce 0x36566eb86130c46 0x36b60368a6d09c5)) (q (w 0x36b26ecc3c50755 0x36d418e83531b7a 0x243874d619ac2 0x20326dec5111b5b) (w 0x204c3f087fb1956 0x37860338a6c9bbf 0x3524093836d1ba1 0xd326b0cd6112ce))) (q (q (w 0xb4c0844dd180da 0x94402c4de38202 0x1f426f2c0b7062e 0x2c2c3d04de79b22) (w 0x130c4db4b0b8f6a 0x203a6f4c4b7095e 0x20543f188191432 0x2421f8c789bd7)) (q (w 0x212c6f084e29bdb 0x37c65598cc49bdf 0x33123a3c3190e8d 0xc641c68df380ae) (w 0x6dc2c28d589beb 0x9c418e83491bca 0x20326fbcbef04da 0x149a6e0c81b1b82))))) (q (q (q (q (w 0x25427288751bee 0xf641e2848f1b32 0x37c45d083fb00ca 0x35846fa8db500da) (w 0x36646c94df592ce 0x364e27184e51742 0x37ce5d08df30711 0x1b542c287270d8d)) (q (w 0x20bc0048cc91be6 0x259c6b08db51bea 0x37ce6fa8db506a6 0x13a26fac0090da9) (w 0xc646fbc5a70612 0x3a6fccdf31ac2 0x154c2de81a51a06 0x14dc310864317ae))) (q (q (w 0xbc1b684a312ca 0xf641838d010442 0x36d427282ff0062 0x37cc425806500ce) (w 0x2d7a17fc9671ac2 0x25941ce800f0afe 0xbfc36985a50a86 0x19403382211742)) (q (w 0x259c4258d0109c6 0x37e46da8df31ac2 0x2f5e6bb881885ff 0x123c66688750a4d) (w 0x2e841ec83c517de 0xd1419f80651bee 0x37cc6b0896700da 0x35de17f8df91b6a)))) (q (q (q (w 0x3c6fccc0b0d8d 0x259436a857f0b0a 0x37643bd8ba10946 0x259c28985171bee) (w 0xbfc6bb8ded1ac2 0x37da6fdcdb51be6 0x19c5af4df79742 0x3c1ce89649bfb)) (q (w 0x1b4c6fe857f0af2 0x35844b38df700ce 0x37cc17f8d771bda 0x4a217fcdfb1b6a) (w 0x13ac4b3c13b02c6 0x35de43282fe9ac3 0x19426f9c9b9102d 0x190c4cf85790aea))) (q (q (w 0x1a453684eb0252 0xbfc6bb84ef00da 0xaac15686d49bef 0x58c53684ea9bf7) (w 0x246b04dfd80d6 0x355a6b0cdfd14da 0x19a6ffc66d0aea 0x374a700c2ab055a)) (q (w 0x18842a481a1032e 0x15e41a682911c02 0x35846ff857f0b0a 0x10641b683891bee) (w 0x35dc6fe82ff19c6 0x14d42b889b09ac3 0x9b43098df29ba7 0x37126fbc6411396))))))) (q (q (q (q (q (q (w 0x37166e9826d0c26 0x15fc6ffc9b9001d 0x3714004800b0712 0x1dec6eb8dd31bee) (w 0x190428985171bb2 0x10641b68d6102d6 0x32642754d6185fe 0x374c6f94dc5896a)) (q (w 0x9b4139864d0c26 0xc746d48da49ba7 0x374c2bf85850af2 0x3584257836d0712) (w 0x375c20c8b83090a 0x374e17f8d7700da 0x374c6b08dfd06a5 0x26ce4d983529ba7))) (q (q (w 0x374c27a8d611b7d 0x13bc2428dc49ac3 0xe3e20c838f1742 0x2e0c1c783d9095d) (w 0xe221c7c2ff0832 0x37c4002838d10ea 0xe3c0b584db0a22 0x358417f84191706)) (q (w 0x36fe20c8388871f 0x37161a583491aa1 0x1eac4068ba30f7d 0x160c18e8dc50fa2) (w 0x2e0c52f885b0aea 0x35846df83d50832 0x21fc0074ba385fe 0x375e00489651ba7)))) (q (q (q (w 0x19b42bc8a5f1632 0x18a6fbc34b0692 0x137c0504e038142 0x1940738e058c3e) (w 0xd340848da71be2 0xbdc6524e0782fa 0x187c14a85a5040e 0x59c0b180630142)) (q (w 0x2c6432186251c0e 0x15e467184ef063a 0x338c6fb866d0b0a 0x297c58c8df49bef) (w 0xdb45d18df69beb 0xf641c784191706 0x219424483d507b6 0xe3e17f8d611b7e))) (q (q (w 0x58c03182ad0141 0x26cc5d1cb7f02ce 0x37ca4d9c57f069e 0x37d46d38df78a6a) (w 0x2c2a38a629beb 0x36c47024a63843e 0xd4c6d38df100ca 0xd3c5d18df51632)) (q (w 0x1224671838f1366 0x36fc1ec83d510ca 0xbfc20c8b8306da 0x37141a6438f9ac2) (w 0x15fc1a9816b0a2e 0x14d46ff49b382d6 0x5ac28b873b0012 0xdb41c489b306a6))))) (q (q (q (q (w 0x21946718a630832 0xe3c26d8df102d6 0x1e121c7cd6105fe 0x206a4d9c7c7018a) (w 0x2bc2414ba38c76 0x1f4a6b0c7ef0f2a 0x12141c34db19612 0x1eec2d887bc870f)) (q (w 0x37fe18484ea9beb 0x12ba702c2210b49 0x4246ac4e078a26 0x37ca704c58305de) (w 0x272c3364e0b9362 0x383e28b8a5e9c1b 0xd1418e8e091c19 0xe241ed83431c0e))) (q (q (w 0x12241c384191706 0xe3c277834702fa 0x36f2704c2ff1aee 0x12bc2888e0d8016) (w 0x5ac25a4e118682 0x3846708835502ce 0xb7c00283fd0b4d 0x36041108a6318a2)) (q (w 0xaa40be8de305e6 0x380a628c31d0682 0x3814701c61f0a8e 0x59c092816b1bfa) (w 0x19346908c5106aa 0x12242778387071e 0xf6c7048d7719c6 0x10641c4857507aa)))) (q (q (q (w 0x37dc3104c5185fe 0x35726fbc2a906da 0x27e470884f5009e 0x14045904e05863a) (w 0x2c8640d8d5d1be6 0x188415882af00c5 0x2c842a1804f06aa 0x2e0c1c485871c0a)) (q (w 0x31446fb831d06da 0xe3c6bb8e09070e 0x1c3a590c2ff0832 0x314631082b1055e) (w 0x126aec16b1bf9 0x14043fb4d778a22 0x37f62c183889bef 0x3702702c9b91031))) (q (q (w 0x2c846fe83890afa 0x2c8617f8e090832 0x37ca704c2210b51 0x30fa6f9c8130a72) (w 0x94261fc33f0552 0xe22708c27104da 0x15e46ee4e138afe 0x2c84709836d0712)) (q (w 0x12ca70ac2ff0832 0x375a6bbccfd1aee 0xd141a38e0f14c6 0x33f46d48bd694c7) (w 0x88453185a709b6 0x338c1ea85850af2 0xdb45c1838d0712 0x2c84709838f063a)))))) (q (q (q (q (q (w 0xbfe70a82ff0832 0xe3e40585e71021 0xe3c2ee85d71011 0x9d42b28620871f) (w 0x27c40068009045e 0x182c28c85170252 0x192402a80571996 0x2e841c4838b0c8a)) (q (w 0xdb46ab4a638aea 0x298e17f8a631643 0x138c6c9806b14d9 0x385600481289baf) (w 0x1f443df83351b01 0x386619287cc9c2f 0x36063e883251b01 0x2e841c4841909c5))) (q (q (w 0x298c6c0881a9c37 0x365a6c0ce1b0aea 0x1c9c3d54e1d8b06 0x385a710c7d11c3f) (w 0x377c2888e151a5e 0x59404f8d970aee 0x1546658a8f1932 0x2e841c4838b1036)) (q (w 0x360453182ff1c3a 0x36060f082e294c7 0x1e626efc1651b31 0x76c0024e178362) (w 0x387616e82db005a 0x38663fb8e191155 0xb8c4f182fb0fa1 0x81c4df810b1932)))) (q (q (q (w 0x13a402a80570c3e 0x2e841c485a30b4e 0x3872711c2ff14c6 0x123c05c80b705e6) (w 0xb8a70ec055071a 0x169c274826f1932 0x37523a3c3190e8e 0x1646cc84e90b42)) (q (w 0x1d1c6eac385091e 0x20bc31085471c3a 0x191471183d90b06 0xbfc53186490a32) (w 0x2dc36a47479bf6 0x37ee02a838d091e 0x31c46ea836d1ac1 0x151c6fd8be905de))) (q (q (w 0xf1470383db0c42 0x388c2c1874707b2 0x298c32485190c8a 0x26436a474785fe) (w 0x169418c819f091e 0x19143a3861f14fa 0x388c1ec82ff14c6 0x1d1e58c80628633)) (q (w 0x35426b0c2ff0c91 0x14646eac4db1566 0x383c4328ce31ac2 0x10645c1838907aa) (w 0x13a218cca630632 0xb21eac4e31bbe 0x12cc31080df0a8e 0x387618c8d969bf7))))) (q (q (q (q (w 0xb8c16d8d370059 0x48c3a380589a6f 0xa246ca47478232 0x169c115848f00da) (w 0x13a41ea8a8f001a 0x15c206838b1c36 0x38746fe858300aa 0x365a531c31914c6)) (q (w 0xc6453184191bfa 0x151c67985a48633 0x12cc04a870e94c7 0x387619587ae9b2b) (w 0x37ca711c6510c89 0x123a712c31906da 0x375e6eb8d491bbe 0x377e3f6839d0fd1))) (q (q (w 0x15c2713c39d0f79 0x9bc4524e2983ae 0x298428c84a30b4a 0x365c715c6490a86) (w 0xbfc2c68587078a 0x168a2c3ce250632 0x365e2be85431742 0x1b8a716c21b0b49)) (q (w 0xbfc7114e2f82fa 0x1b41154e318632 0x319c68f422b8b4e 0x3812633c9650016) (w 0x246334b939726 0x1f2c54087b898cf 0x1ef454087ce9c0b 0x3702719ce050bba)))) (q (q (q (w 0xc642c38d971c62 0x25401643199c4a 0x1c4a6cbc5470b0f 0x1efa712c8a5153a) (w 0xc7c3d94e31853e 0x38de18f87bc9c6b 0x38e6406871b0f7d 0x1fa43f289010fa9)) (q (w 0x1ec448087b89c77 0x1ed418f8b0a9c7b 0x195c4114b0b8f8e 0xbe412f82128caf) (w 0x24643d24e3f85f6 0x1e244fb879e9c83 0x1fd44ba878e9c87 0xfc17881fa9c8b))) (q (q (w 0x13a428b8a6c9c8f 0x38cc31c4e4989ca 0x2cd659a87f09c67 0x1f2a6b5cd6b1035) (w 0x2b3c3e94e4b864a 0x393657c87cc959f 0xb82727caf90f9d 0xb72728c777000a)) (q (w 0x25b43e34e5385d2 0x1e7a72bc7c51cab 0x21fc3fc4e599816 0x381c647896d0fea) (w 0xe2c6d083d90afe 0x1f32647c31906da 0x1f2c3e787c714de 0x192c3224da18f86)))))))))) (q (q (q (q (q (w 0x397639387a89cb7 0x1c9c3d2487f90fe 0xdb4652887f1cbf 0xc6417f85851cb6) (w 0x123c311864490ff 0xe24730c41907aa 0xc64647887f1742 0x39841c5487f85fe)) (q (w 0x21fc2bc8ba10712 0x366243fc31905fe 0xf546a48a6d00d6 0x1ef45718798991f) (w 0x16142bc8d9e9cc3 0x21fc18c838b0afe 0x398e60587ac8717 0x2642732c1e105b5))) (q (q (w 0x21fc6cf49918bba 0x319a733c3190b0a 0x39a6032806700c6 0x267a735c3d5091d) (w 0x2a3c293800d0456 0x12ec27184e916ee 0x35ec5d94a8f9cd6 0x2a3a5d9ca8d1afe)) (q (w 0x2a3e02a80570832 0x21fc7338ba10712 0x148a6bdc3190716 0x2e84547452380da) (w 0x21fc6bd857f1c26 0x2f621c5c3190716 0x2c24547c79b1936 0xc641c585730af6)))) (q (q (q (w 0x68c005431990fe 0xe2e19587be8347 0x1e7c3f58cad0f65 0xa3c0fd4d7b8fd2) (w 0x399e11483149aff 0x1ee2736c17b0f1d 0x335c3de4e6f8656 0x7ce0f9827499af)) (q (w 0x39c63de8a010f31 0xabc3894e73852e 0x3c49386d09ceb 0x68c0ee800a924f) (w 0x249a0d1c2af0a8a 0x11042b8492786da 0x49c6dc89269cef 0x1b5273cc3191a92))) (q (q (w 0x15d45d08c791b72 0xeaa73cc3191cf2 0xbfc71583c51462 0xac43104e7b94c2) (w 0xc642a186d51cfb 0x31e436a4e7f9cf2 0x3a0e09283149d03 0x39fc15782290016)) (q (w 0xbfc73c8a61009e 0xcac3dd4e798632 0x103408f80589cff 0x2c82742c4e309ca) (w 0xe3c31c4b219cf2 0xc6a743ca8d1cf3 0x179c3d34e89823e 0x73c13a4e8b8f4a))))) (q (q (q (q (w 0x1b542a385ce9d1b 0xbfc463884b10aa 0x2c8418c8d010442 0x49c6208dec9d1f) (w 0x282748c5190562 0xabc7334e9382d2 0x13a418285a89ccf 0x3a5e15886d49d2b)) (q (w 0x37b2180c3010b49 0x1640a086d51d26 0xc0418a8221044e 0x3a4e74a84e11cce) (w 0x3a042708e97061d 0x3a66747831905fe 0x28d274dc1270da9 0xbfc74c8a35855e))) (q (q (w 0x27ca74ccb210632 0x3a044f9c61f09c2 0x285c2708e669d03 0x3a542068e929d3b) (w 0x3a3c74e8e991d02 0x2c86590831905fe 0x1b1c2b989fb0d91 0x15fc5d08c790b02)) (q (w 0x28d44fdcb210632 0x39a2740c2ff0632 0x2e8418785790562 0x1742d44e8f89c2) (w 0x13a4734854300bb 0x28d45908e8f18f2 0x3a3e74082ff0632 0x37e65d085851bf1)))) (q (q (q (w 0x302c3128d7f0d8d 0xc3436c82210c8a 0x37e4274805d0c3e 0x3c01780650056) (w 0x3a3c73d8e910d92 0xbfc18c8a351642 0x884463405d9d02 0xc6417f805d1a02)) (q (w 0x27cc180862080bb 0x39a251ac2ff0632 0x31e474a8d7f8a86 0xbfc18c8e9d146a) (w 0x3a446e986c8946b 0x1741b68a351cf6 0xbfc18c8e9d13f6 0x384c6bf85a493f7))) (w 0x19241fe8a63081a 0x138c2728125060a 0xbfc02e89fb1096 0x2ecb210632)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725355524),(2,113261375897751),(3,46734143463449),(4,113261375897747),(5,113261375938718),(7,131952268165232),(8,3136270773695704776708),(9,145138219417609),(11,188186834760201105790816354310),(13,8486502191234996043926),(14,140198605373491),(15,117658147291287),(16,986407080079646870),(21,10872832137),(22,10872873106),(23,11208507538),(24,13355991186),(27,11953868503918762827842),(28,213310087954441),(30,11275534473),(31,13423018121),(32,13423149193),(34,15089778950057228369924),(35,130306960498860),(36,47832917008409),(37,999917329071677590),(38,6107619398),(39,1062978720179380399),(40,56630956449865),(44,13691617436),(45,14942214005766452543494),(46,8707921676811210809541),(47,8523571255),(48,8523669551),(49,10872938642),(50,11745378450),(51,13892862098),(55,1085494518957400233),(56,1338772745269375909803418336673796),(61,62129789821001),(62,9187564043225441697945),(63,7248076835),(64,127008761233571),(89,10182981046451145187346),(93,85772108734610),(94,65289816507423682427240584),(95,116558702772373),(99,140209296686012100231980354602061877264388),(100,423386199232012319),(101,10256632915856673923090),(102,10256777031044749778962),(103,89071113412759),(113,819742003801809042),(114,963857191877664914),(115,963870386419859607),(116,963870386419851410),(119,3468379738061331021849),(120,25692219484141622464217094),(123,572019282331656233),(134,65798368007487139863547262943834980356),(152,11207688247),(154,55616417571542299204288648),(168,85232627959588627222331413),(169,572008835561701407),(170,69822679760927),(190,10805821596),(191,10805821592),(198,319523),(199,1044962120431952041),(201,102266259726501),(209,8523323606392395554974),(215,8523538512),(219,11275640994),(220,11544076450),(221,11544101029),(229,10846928735012546469922),(230,10847144907794660253730),(241,819750800968704162),(242,1035923583082487970),(243,1035927981531652258),(247,2751774728),(248,62125158744072),(249,70426939548029912150778021),(277,71335294259333950820679842),(282,1342104578082299938),(283,4161159213),(285,47834259382294),(287,126457461932231),(288,579423343010606505986220114079),(292,9445818460806795608232),(301,729663412506599535),(302,1342104577746755623),(308,16107577515),(321,11216124826914795126824),(326,97318457409704),(327,131953275027628),(328,131953275027624),(329,131953275011240),(348,6644072468),(355,11208220727),(357,423386199433158681),(383,1062977619862528191),(384,8707921672960839475379),(389,1369155862324903968),(395,1548474),(396,1062977619862528186),(408,118477608298068373619736582),(409,117659959255191),(411,118479416146543790858043398),(412,8523309087),(413,616564568016525613482655465634),(423,139650796044470),(424,1121514519010992287),(442,115708965659177771275718529090860410257412),(445,46734747738185),(449,3652847186496551706628),(451,128107937472709),(452,13691846853),(453,136351656697919),(454,14228750533),(455,1080992568865448047),(458,47834058006560),(462,8523751527),(463,138849496527483489941546202082566601834502),(464,129208120066218),(469,117661570236615),(470,126457663258823),(471,126458200129735),(472,126458200178887),(477,46734143701000),(479,14647124667723489001476),(489,8892393612350565425328),(490,990912328102264981),(502,145655974592827369775372087065332959723524),(515,62129789575237),(523,130306155331784),(525,75264377018611734270156972),(531,62129655504975),(532,8523489359),(554,12396716465226540220488),(558,114912791199944),(559,131955422773452),(560,131955422757064),(570,123313754401981196552126482),(575,5839167493),(589,819753550150434983),(593,129208120033446),(617,33249445018061266142060594),(620,153825576008423414444884663127163933868036),(646,69824827506767),(655,139652943790294),(657,139652943757487),(683,884741),(707,10872873109),(731,7181344845),(732,876589),(737,7584202797),(742,16108069098),(743,8670987632625430446243),(744,15906717853),(767,129208187412678),(768,62129655382057),(809,14351864145614343290884),(810,14462751801482010001480),(811,106180727484045694018586548456651508203524),(812,118780098034396914232901636),(813,14647012050793696116740),(814,14794586003383372529668),(815,14942159955973048942596),(816,968391031027605652),(817,188186834612586615306801168388),(818,69823657405488098287272086),(819,132507057873052),(820,3252489),(821,14315015698961427202052),(822,140204377506014),(823,14794640053176776130566),(824,14942204997467551956996),(825,3186987),(826,14351918195407746891782),(827,18444965493282954268237189415126040582),(828,14610172612439680614406),(829,3219733),(830,3219755),(831,696325),(833,3219787),(834,3252501),(835,1703885825068828578298268649308164),(837,3252503),(839,3186971),(840,3219739),(844,3252519),(846,10441334570166161858626),(847,3285329),(849,2449691),(855,8080520683831013228691),(858,1121514519010205719),(859,671779),(860,2711877),(861,3318091),(863,1121514519010754706),(864,102265454215226),(867,92369849565224),(868,126454710026342),(869,89070643593240),(870,109962035609672),(872,128653733281898),(873,139648849559678),(874,16644325522),(875,8560050449808729636913),(876,1400997),(877,17114316832),(878,119860593516741),(879,100066430959670),(881,64382716206256697879199880),(883,9187528014428490023111),(885,6107602964),(887,1148538315932655799),(889,8117526769666905833618),(891,15906439365),(893,103914050592914),(895,116559105376340),(897,508966138702258249),(899,1148554810351927391),(901,995399983804268701),(903,118761685532818),(905,127008760938642),(906,17113276448),(907,117658617004118),(909,56628808704041),(911,129207784521901),(913,3959873584),(915,483369),(917,1121523314298650777),(919,1121523315104096440),(921,2088985),(923,71032620136623418419798216),(925,8670987650769654341845),(927,1080993118353457354),(929,1144036915261227154),(931,8707921669113555181723),(933,968378385838825619),(935,574474002033391397288128356515),(937,8523669583),(939,68310876623829394643009699),(941,89620667891861),(943,1148520721666203814),(945,69822948237350),(947,1220663),(949,981897980142665818),(951,47834259382342),(953,6308487193),(955,113261375971486),(957,113262516822174),(959,7859114700806605160595),(1038,8560329690579088072873),(1039,972895730301067417),(1040,1116993324109840424),(1041,14462598659850004201478),(1042,1582191371073917402547305542893572),(1043,2089281327771555914135819929124868),(1044,1121523315708190921),(1045,69826370822199),(1046,1148538865957069002),(1047,1148547112361484495),(1048,2271830445472209030955562512285702),(1049,1459212463790161989),(1050,1541626551262151142884897198227460),(1051,1987886613936826319775244381896708),(1052,696345),(1053,62129588461606),(1054,14499483139698522718212),(1055,1582216129875072045039775274549252),(1056,7382818854),(1057,9408681751339450286230),(1058,393241),(1059,15772475570),(1060,391847256133091353),(1061,999920078253678739),(1062,8154316667325106069658),(1063,8523595807),(1064,140202162479263),(1065,2089303614319446410256819423412228),(1066,8191345281054270775475),(1067,1067474072664383642),(1068,3691323412),(1069,140204444623070),(1070,7382851658),(1071,508967238213845034),(1072,62129789820970),(1073,129206173786275),(1074,14832795845),(1075,1121518367436087446),(1076,1769969080590188548),(1077,53882177364018),(1078,7248601124),(1079,53881774612516),(1080,3691282452),(1081,483364),(1082,968391031363518614),(1083,463924643528065103),(1084,1040449725718405270),(1085,409605),(1086,1085494517279801510),(1087,9408902455211733852346),(1088,6912770089),(1089,1148538315932745878),(1090,118761684787223),(1091,7969961783585560518706),(1092,8892389113697800577180),(1093,1153058408234655928),(1094,1121523864994226360),(1095,1058467972921286810),(1096,1058466323385409690),(1097,9445854489053589078169),(1098,7584145444),(1099,4161200166),(1100,8523276326),(1101,5),(1102,8523472958),(1103,1153058409979510985),(1104,109408789782626),(1105,1153058409979633880),(1106,1040455772562374814),(1107,1044962122311327945),(1108,140754602877135),(1109,8523538494),(1110,1148521271623344282),(1111,1044962122311065769),(1112,1148521271623344298),(1113,6912786470),(1114,62128715800601),(1115,69826572509254),(1116,116559172567189),(1117,843781),(1118,69826572312638),(1119,69825901346895),(1120,8080529691030267969683),(1121,140200483880992),(1122,136904835670021),(1123,8707921653169563066538),(1124,828762946816958503),(1125,62128715800608),(1126,495452590436966473),(1127,495454789795766345),(1128,1157564758922961065),(1129,136905372803077),(1130,8523595831),(1131,8523538487),(1132,1121523864993988761),(1133,8523726903),(1134,15704367109),(1135,89070643593301),(1136,127008760193063),(1137,6789226075724801400982),(1138,1085494518957547686),(1139,968391031162069145),(1140,8560329705973458780318),(1141,999917328803635350),(1142,9372067505057135509588),(1143,900819986737152054),(1144,463918595677020185),(1145,1044962122311327951),(1146,1044962122311000227),(1147,70126220762173494508462216),(1148,149742188193616512539712136254334768824324),(1149,21103766325435267874733969002140401670),(1150,59380205264969),(1151,5704663065),(1152,463922444504809545),(1153,5704925209),(1154,5839167513),(1155,8523276310),(1156,5704458262),(1157,40134926082070),(1158,507929),(1159,3355680793),(1160,4161200150),(1161,5838921759),(1162,62129789829193),(1163,3020202016),(1164,7583637536),(1165,391858252256043033),(1166,8560329629548071542806),(1167,3691298838),(1168,385063),(1169,14499438098204019703812),(1170,7010591510958326489251),(1171,1080992566651142290),(1172,2292105426830165765949484571869188),(1173,1724210337328127398455371941068804),(1174,463924642386993193),(1175,32439284416534),(1176,391845606865649689),(1177,117571246064808974679588868),(1178,47833655304200),(1179,6577299529),(1180,34087612244005),(1181,69826169856038),(1182,76775276011683138864168998),(1183,990909029500002452),(1184,62129655324720),(1185,8523726935),(1186,69826572542039),(1187,69826169856070),(1188,128658296946850),(1189,8523309081),(1190,8523571259),(1191,8634076146023695745178),(1192,1121523865061089433),(1193,8634076146574323990732),(1194,15435915332),(1195,1044962120432017571),(1196,1040455772025577635),(1197,3959873558),(1198,5839167508),(1199,9187302805307043135638),(1200,876580),(1201,69826572542046),(1202,1035941175671111782),(1203,995400533492850834),(1204,6107619408),(1205,62128514588745),(1206,5839167556),(1207,13221372007),(1208,5704925257),(1209,62129789829161),(1210,423386199232012313),(1211,770073),(1212,8560262141533687939208),(1213,463922444504834121),(1214,128658297348243),(1215,6577340471),(1216,60480052191267),(1217,1582161660512826952449269436645382),(1218,65289927183393321821347976),(1219,129758144553162),(1220,409641),(1221,21103583754033739709358545163446697988),(1222,7584071753),(1223,495452590436704297),(1224,572019281995685929),(1225,981904030073307208),(1226,1040415),(1227,1121523864994128056),(1228,56629546901545),(1229,15905603652),(1230,7248601129),(1231,128658296758419),(1232,118761550553109),(1233,118761551593629),(1234,450596),(1235,62129588461638),(1236,9187446923243293974664),(1237,981903480318427332),(1238,1144051210657792216),(1239,1220658),(1240,15705358435),(1241,7896044216645155479575),(1242,127008827916394),(1243,100065961246871),(1244,7584104516),(1245,450580),(1246,15905644585),(1247,102266125508775),(1248,57430765657770605566156870),(1249,109411541172311),(1250,7969822190145161461810),(1251,999917328065355935),(1252,972894627433381986),(1253,1148554259388391598),(1254,70730351788226115544768659),(1255,1153061706769293471),(1256,6107619353),(1257,655385),(1258,7583899673),(1259,17115575208504905251150354185971613700),(1260,60480052453449),(1261,8523726907),(1262,1121517267924459668),(1263,8560329705966277419090),(1264,8560329705974331457736),(1265,12483739699),(1266,69824290562080),(1267,1153058409979502793),(1268,62128111820870),(1269,5704851476),(1270,62128984334409),(1271,62129319878729),(1272,837767947586076827),(1273,71032767728592055201939643),(1274,7584202832),(1275,7583637529),(1276,1040453574143418569),(1278,972894627433340969),(1279,15168135351),(1280,7584178217),(1281,8670992153819391287450),(1282,9187523502580377649304),(1283,6107603017),(1284,69823399079013472785457310),(1285,9445818460806795616425),(1286,140754602647727),(1287,51681946034245),(1288,32439284416550),(1289,3959873574),(1290,59380540809289),(1291,1062978718233223331),(1292,62129588461641),(1293,1148554810352271576),(1294,1144036913717919918),(1295,616564567463073753324802220181),(1296,8597155634079153176713),(1297,72846488539936973401940144),(1298,1040435979809480854),(1299,69822948237338),(1300,8523251547150365376681),(1301,981901272838471763),(1302,7584202800),(1303,6789163017631221293095),(1304,140202431144126),(1305,1053958868621434964),(1307,69826169856094),(1308,9445854480257496055977),(1309,569509848947590638010625179802),(1310,9187383865151929393302),(1311,855787295844130979),(1312,1080993118420090992),(1313,14228349077),(1314,1153058407294771353),(1315,47832447107097),(1316,51683154124870),(1317,483359),(1318,8523276319),(1319,508966135212163119),(1320,14026522656),(1321,51682885541955),(1322,140754602672223),(1323,1067481766225600674),(1324,15167824019),(1325,1004406083547447455),(1326,75263602169766953224446100),(1327,8670969634171249090758),(1328,1062978720179642575),(1329,1062978718501462174),(1330,13758865564),(1331,14832795837),(1332,8523251548799699968169),(1333,127558852403363),(1334,128656686538949),(1335,508965588677877833),(1336,7584104484),(1337,8670951612625645363363),(1338,8043600154838470156311),(1339,1004420376862843026),(1340,65289853509026811628535944),(1341,1004420374849577106),(1342,9482711950605160300746),(1343,616564567499791583493427069064),(1344,69825297080375),(1345,16108044397),(1346,7248633924),(1347,1053931383045324868),(1348,102266796236894),(1349,1035911484024725554),(1350,139653681233988),(1351,131953878958138),(1352,4169450608248899780682),(1353,139653681234029),(1354,8523595835),(1355,6308888601),(1356,1004420376862851223),(1357,8855473093256244191256),(1358,127006881996963),(1359,8670879544034813395106),(1360,8670987650768714547362),(1361,3652793136153727483908),(1362,30830375736082308503060484),(1363,1085494518957285542),(1364,128655075156022),(1365,423386198426705945),(1366,32439284416538),(1367,279798931323641768027426439172),(1368,8560293671679284551816),(1369,1062978718233125037),(1370,34088820334630),(1371,139652608213087),(1372,51683154124822),(1373,981902380738797652),(1374,126458199302230),(1375,126458065084500),(1376,5704925261),(1377,569483248557709473859642834972),(1378,151099661696032835897648551077282467414022),(1379,5704736793),(1380,770065),(1381,1153058409308422345),(1382,1153058409308397769),(1383,1144016572148334655),(1384,15121510078609214046209153087049875460),(1385,1153058408301519001),(1386,1153058408100192409),(1387,1153058409979633848),(1388,1022421581367271574),(1389,21103076649220553042591711637287256068),(1390,62129655324713),(1391,69822948237334),(1392,222854595620511116751668420626),(1393,7583809577),(1394,13459975101205300746142956716715720708),(1395,1080992566852010065),(1396,15121652085187000624538223610226065412),(1397,3959791657),(1398,7932955736791659724953),(1399,6308864073),(1400,1712222),(1401,2089281327771039405301756061679620),(1402,999917878961954969),(1403,999917329071923353),(1404,11275329595),(1405,1153058409375523029),(1406,900812292034904104),(1407,14351949740946371952644),(1408,46734814511125),(1409,128657827389637),(1410,7248314409),(1411,7584202829),(1412,17047027771),(1413,8486466146493447602262),(1414,5704663069),(1415,5704736797),(1416,770077),(1417,53881908928562),(1418,17114316895),(1419,51682885672982),(1420,129758144077987),(1421,75264192528649149941842056),(1422,1153058409308299417),(1423,62128715833376),(1424,9150648038179867418821),(1425,17614096474918247351157474233877225490),(1426,1153058409308414153),(1427,59379332751396),(1428,1040463),(1429,16644915299),(1430,6912884791),(1431,1040449724912705686),(1432,139650259116158),(1433,1153058408234410137),(1434,1144031967324389459),(1435,2089303612203088261587729672962052),(1436,14499523693536048365572),(1437,927837191354384408),(1438,69824827531286),(1439,1085494518957662409),(1440,69825901289551),(1441,696339),(1442,1121518367435841689),(1443,114912791191752),(1444,51682885197843),(1445,120960977592474),(1446,69825095983126),(1447,75263823580189798806503448),(1448,127558852436134),(1449,1121515618521759768),(1450,9150544397105931665432),(1451,112161730027669),(1452,1117021365884412015),(1453,51682885148691),(1454,75263565060082927369904178),(1455,1117005968963780754),(1456,7600842277073078861864),(1457,118478235595455469220659206),(1458,47834058006536),(1459,1751949734949642263),(1460,66498779238544706291056787),(1461,6912581673),(1462,17),(1463,3959660569),(1464,10403119253),(1465,855785096552505507),(1466,1040455772025577647),(1467,120960977551519),(1468,1022439721631121555),(1469,423388398255300637),(1470,15772041379),(1471,15772082339),(1472,15168102547),(1473,128106796474565),(1474,6912884786),(1475,70126220681059766974955570),(1476,1121523315976626377),(1477,51682885673030),(1478,109407715909717),(1479,927841590474686518),(1480,900812292034797608),(1481,1144046262183510084),(1482,10256777031044749778965),(1483,51682885574723),(1484,12961514578031085517010171115945902084),(1485,10182981049200192692242),(1486,990909029164474520),(1487,8191345281055881461912),(1488,13624737989),(1489,139654620627006),(1490,62126568054809),(1491,1121528813870317752),(1492,495452590168531014),(1493,69826572542014),(1494,5839142919),(1495,7181320242),(1496,62129588314185),(1497,76775645036653104183443524),(1498,954855485818429480),(1499,1342130966160039973),(1500,85772108750997),(1501,51683154108442),(1502,990910679572381794),(1503,126458804109511),(1504,8486506695384983208086),(1505,1044962122311000233),(1506,2693386778093149011972),(1507,204819),(1508,9187518980837935972488),(1509,47833655304214),(1510,30239925592086),(1511,126455112368230),(1512,963853888913055794),(1513,557092),(1514,884772),(1515,1144046262183854206),(1516,884777),(1517,855786745484386458),(1518,9371630605862884007959),(1519,819738700769837106),(1520,990912328102273181),(1521,6107602969),(1522,1080981569588224086),(1523,756688305986617384),(1524,14966595740),(1525,8892371093253722284185),(1526,860289795624386715),(1527,990909029500002451),(1528,423386199433338905),(1529,131952268165229),(1530,140202430914719),(1531,10133946423),(1532,1121515067961442473),(1533,1724175665335251857456874462953476),(1534,1080952980809261081),(1535,62125158744100),(1536,8560118005452407636007),(1537,7969822187946138304648),(1538,62126366842921),(1539,1466388),(1540,5704851481),(1541,7584145449),(1542,1080952980809506857),(1543,1153058408301404313),(1544,1121517267924459716),(1545,1751954682080706564),(1546,450601),(1547,4899495972),(1548,1004406083547381919),(1549,69822679760934),(1550,1062978719843836079),(1551,507933),(1552,999917328266371222),(1553,17113538623),(1554,12175256455500821782597),(1555,6936818042710168133714),(1556,999917329072120009),(1557,46732599959577),(1558,9187564044323074261144),(1559,409875400349900825),(1560,140202632241327),(1561,119989023854011543407607812),(1562,1121523315305283753),(1563,1148554810352263384),(1564,3959873568),(1565,12396716472922987364384),(1566,1541626550355567458638367574507524),(1567,579413671530262612657850040474),(1568,9408897926320587399322),(1569,17114579007),(1570,102816552476726),(1571,569509848800016688719550759062),(1572,495452590437032015),(1573,8670825501388973662362),(1574,14457038087290613236432695419927052292),(1575,131956563591277),(1576,124259311214779),(1577,140202632241335),(1578,131954214576300),(1579,8191322751511396016295),(1580,140202431078590),(1581,1062978719844098255),(1582,6107619350),(1583,75264155603631956639121544),(1584,1564697),(1585,5839167561),(1586,69826169856062),(1587,9372026979812684185758),(1588,2416156697),(1589,69520023853916902279889046),(1590,1153058409375260841),(1591,1153058409979240617),(1592,534854781291855223646099546248),(1593,8560262144282467025032),(1594,15167840403),(1595,17115717207659886632868228335751266308),(1596,990912328102273171),(1597,140754602614959),(1598,41376886793488085464959554867162308762),(1599,12684984469),(1600,65289410679062857648423062),(1601,7010591510958326538409),(1602,122060489261253),(1603,16107839691),(1604,1080985971058180305),(1605,7010609527555859275939),(1606,8855337936885958631509),(1607,8634067138823836876949),(1608,126454038577237),(1609,7248601156),(1610,126458065518694),(1611,3959873561),(1612,102265051635863),(1613,131953878474810),(1614,121510263619757),(1615,8191340768108593004690),(1616,860289795624386711),(1617,102265856147493),(1618,1080990366889738298),(1619,128657693196491),(1620,53881573171255),(1621,572015983461064777),(1622,572015983460802601),(1623,13221372002),(1624,9187514495933093601479),(1625,51682885672985),(1626,97318457401512),(1627,7583998025),(1628,14027415752),(1629,7047457964312231051411),(1630,118208372924567),(1631,7932955736241568268435),(1632,1121523315976249510),(1633,119860459299015),(1634,8707921659766834151596),(1635,2285845),(1636,927843789497942074),(1637,986405430141468826),(1638,819742003801809045),(1639,121508518387863),(1640,77077212341207866380173498),(1641,67103315993896003271114898),(1642,75264155603631956639121576),(1643,1144046258962169919),(1644,130306423758996),(1645,1148554259388358830),(1646,58830784995401),(1647,7932955736241568293017),(1648,12684927138),(1649,121510733455532),(1650,1044962118284361874),(1651,1044962120968814750),(1652,1044962121036144806),(1653,1085494517682479270),(1654,7010609527555859259555),(1655,7382851626),(1656,76775312801574203954585758),(1657,1058459173606678686),(1658,140202632208559),(1659,1148554810352115913),(1660,1121523865061089449),(1661,1121513418693992617),(1662,1121518367436087494),(1663,136901614297225),(1664,8670969634721742938284),(1665,77682376290325531360313508),(1666,628948502250182894058537844904),(1667,8523224525002509721750),(1668,8560095491302897246344),(1669,8892393620597372215465),(1670,9408879910273146044591),(1671,117661771563207),(1672,1040449724912836774),(1673,127008827957394),(1674,72544109294885952004866184),(1675,69823657405500743140753558),(1676,963883581633183830),(1677,8523364145386782736542),(1678,999917328065290387),(1679,1144027566728003710),(1680,9445818463005819003055),(1681,7932955736241568268450),(1682,7010591510957521100953),(1683,140201625706686),(1684,1040445326866325670),(1685,7010591510958125162646),(1686,972894630654967954),(1687,7010587004609718722710),(1688,69823399110542519071654035),(1689,77077544400615590856155311),(1690,1040455769877921938),(1691,74960411403111618080719010),(1692,1148540514955804839),(1693,1040456320707346486),(1694,9408879927317589729454),(1695,860287595661549730),(1696,999917328065044627),(1697,1058473471284797641),(1698,53881573171219),(1699,119861129420868),(1700,1053963273782206618),(1701,481941791554527273),(1702,1144019320927740062),(1703,842270998262964375),(1704,136353267695774),(1705,8080516175283046555797),(1706,62129588461609),(1707,136355147202628),(1708,1117010367547113534),(1709,140754602909903),(1710,1053962722549948575),(1711,8855491124150649929782),(1712,9408902455211935359173),(1713,1148531167496429731),(1714,15503605923),(1715,1049460773398061253),(1716,1144036915395444882),(1717,139654621479007),(1718,1144031967324389444),(1719,15168135331),(1720,8855473093253559672903),(1721,128658296864836),(1722,1144046261109653599),(1723,616560336222705108720767320222),(1724,1035945570563047519),(1725,70730646904592900950057044),(1726,9372026979813221007455),(1728,8523251546600273993878),(1729,963886880972759098),(1730,12818833502),(1731,1080981572541087827),(1732,131951596798014),(1733,126454038577214),(1734,60480321019942),(1735,1035920280856084542),(1736,4161232922),(1737,576947161807529617883995259038),(1738,972895730300895381),(1739,129207851212949),(1740,102265185853589),(1741,1080966173673971770),(1742,1144046262184001594),(1743,1144046262184001704),(1744,72544183289049822015209530),(1745,71333560125763489681965218),(1746,9372026982013318004862),(1747,1062978719843868847),(1748,9372026979813220671550),(1749,1148531167496462499),(1750,7969961827023786885278),(1751,9372026982012110307454),(1752,139650460352638),(1753,999920078253711519),(1754,120960977461407),(1755,1004422027741298887),(1756,15503679651),(1757,1144042963648970878),(1758,67405695090315589963759774),(1759,14832697541),(1760,139654621692134),(1761,9371999958215322828926),(1762,1148554258247311543),(1763,131957100691653),(1764,10872905879),(1765,1144030866068275284),(1766,136351656165398),(1767,508965588677615657),(1768,932350138709885086),(1770,5030621960436777110260937177538718),(1771,579426366432104320314365223098),(1772,1049456374747553989),(1773,102265856557114),(1774,131957100691524),(1775,1080990368634232916),(1776,1053953926456688786),(1777,65289041739672835490742408),(1778,4787176090580609573917170106278035),(1779,136351924600858),(1780,9187478466035421986971),(1781,9372026982013318267006),(1782,67405731997299143102152851),(1783,70730351792736861527957666),(1784,8707921659766834151599),(1785,136355549888580),(1786,1080992565644075062),(1787,1053959969072562271),(1789,8670942610373790326962),(1790,1085495616992747689),(1791,8191340768108928786603),(1792,13893034163),(1793,8670992119180412764308),(1794,8486340043501166444638),(1795,1148538315999994054),(1796,8707921672961711890605),(1797,1117024664688574532),(1798,67405695090315592111341726),(1799,9408897943914786971846),(1800,8707723493685574607012),(1801,1121528814004437189),(1802,7600896323567142273179),(1803,100066832859173),(1804,1053959973032157290),(1805,122060489162949),(1806,837769594772381754),(1807,16644374587),(1808,16644522152),(1809,140204377505982),(1810,8523413688832585089170),(1811,1080963974650716214),(1812,1040455772025512105),(1813,77077728922108321519419582),(1814,1062978719843737773),(1815,527423211087881405179851079816),(1816,136351656140851),(1817,8855473085561676226654),(1818,954863182198333499),(1819,1080963973643755579),(1820,1117019163639373865),(1821,69521130789177803707940946),(1822,69520614145177476433330230),(1823,90068884536773368699174938),(1824,1035920280856084512),(1825,954855490180751444),(1826,69521130518907949995933751),(1827,614078712491936917093268881560),(1828,9408893440865653530778),(1829,1035930177400258623),(1830,1053944578661408874),(1831,1080966176425631856),(1832,7600914343464887763102),(1833,9187334333253817671830),(1834,963872580543479866),(1835,963886880972636218),(1836,954855487563423828),(1837,140204444623038),(1838,131952670539835),(1839,126455112319035),(1840,1080963977401843766),(1841,1144006672785481831),(1842,8523251547150365376687),(1843,1058450378587398298),(1844,1144046262183805074),(1845,8117553799512148492474),(1846,126454038577185),(1847,1035927978377003071),(1848,1080963977402212406),(1849,1080963977402212403),(1850,1040455771287347346),(1851,1040455773703495846),(1852,1080992568865448030),(1854,15168135315),(1855,1053942376886517823),(1857,8080529691030267969695),(1858,8191345281054807646380),(1859,9372026982013317398596),(1860,986392234793730203),(1861,8634112146777865838632),(1862,7010555477762724143267),(1864,77077691974570931257827475),(1867,136351992668322),(1869,1117013116661809307),(1870,71335294331400890976002211)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2227489,get4 s2227489 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2227489 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1c4ff8cad0dbd 0x152436886d30d92 0xc162b9858118f2 0xc344fdc1a10c41) (w 0x28d65818305055e 0x2a1e00785b1150d 0x249e5818c79124d 0x2c22085711d0d)) (q (w 0x28fc18682230342 0xdb451a8927055e 0x28d65818b7709ea 0x1b44543ce5b150d) (w 0xabc645800a995b 0x2ddc51a8517195a 0x28d61b68b0318f2 0x37bc74282af19d9))) (q (q (w 0x2c8418c82ff146a 0xc144934a3580ba 0xdb43688a871606 0x384a182cb0318f2) (w 0x2c0c274811f14ca 0x17418c8b21146a 0x359427a836d1d0e 0x13a418182ff060a)) (q (w 0x2c8451a805d1606 0x192c50649278632 0x145c0058dc7150f 0xbfc1828d65124e) (w 0x13a41818b771642 0xc6451a805d1606 0x35947098ddc8607 0x138c6f78855081a)))) (q (q (q (w 0xdb402e8a350606 0x1e4a02ecb210632 0x1fe43f687bd17e2 0xc1646a87ba8607) (w 0x2032206c43b0c25 0x204c42ac7e119ba 0x28d60ea8274924f 0x18f4182896319ad)) (q (w 0x322e54288129643 0x1632656c26b04a1 0x24243c8458d9c52 0x6c43cf4ced8fd6) (w 0x374e13785709aff 0x37762d785d71229 0xc126fcc2f305b9 0x1e42714c6390bce))) (q (q (w 0x1f743d387eb000e 0x2a1458287a69cf7 0x35da740ca83160b 0x272c6b44d778976) (w 0x87418a4e8580ca 0xac4742421d855e 0xe1c671821d17b6 0xc6420c838d09ba)) (q (w 0x2f621c3c05d05fe 0x204c3d58e858b6a 0x204c51b880c9d0f 0x32b61378cac9d1f) (w 0x1ec2736ce6d0a59 0x1f0c3ce87db0e36 0x3a5620c8e129d27 0x1d0a74cc05d070e))))) (q (q (q (q (w 0xc6410e8bdb0562 0x338c02e84dd05fe 0x17420c838d00ba 0x187c7048dc69d3f) (w 0x137426d887f17b6 0x3a7c02e8ce305fe 0x38ac740487f9d32 0x3a641b6887f0af6)) (q (w 0x145c6ec82ff070e 0x17420c838d1d3e 0x1ea439387ce870f 0x8741588d6890ff) (w 0x1214671831917b6 0x144c02e84dd05fe 0x17420c838d070e 0x87474b8bda870f))) (q (q (w 0xe3667185a909be 0x187c2a38e9b17b5 0x16a66718221071a 0x8745ed82b11bc1) (w 0x16a46b94dc789d6 0xbfc1b683191bfa 0x12d22d4c05d0832 0xc4225ac031005a)) (q (w 0x88426f8bdb0602 0x49c73443019c12 0xc0430f854717b6 0xc64705830199c6) (w 0x17417f836d0b52 0x16a41c38d608b53 0x16a474a805c8b53 0x16146be8e789ac3)))) (q (q (q (w 0xdb41808bb3151a 0x2e0c67e8d6105fe 0x16a41c3805d0832 0xe1c17f86490632) (w 0x16a622987d48603 0x1fdc3da81c31b19 0x2b3a546c7a10fea 0x32b40f24bb3864a)) (q (w 0x358628087e4995b 0xc046bec3871909 0x203444087aa8603 0xe36110838c9b1b) (w 0x17420c85750711 0x38246f94dd98602 0x37842a286d49bc3 0xdb427581271bb2))) (q (q (w 0xc041c3805d19c6 0x187c1c64dd99afa 0x376426f8bdb1b8e 0xe1c17f8d7d19c6) (w 0xe2217fc31900ba 0xbfc02e84190af2 0x251c409405d8602 0x196c35042ff901a)) (q (w 0xe1e02b8c9c8633 0x69c14d81bf0321 0xe365ed8ce2837f 0x6a64ec33f0011) (w 0x8fc25b401b800a 0x31161548c449afb 0x338c0a2840f09e5 0x212c5ed830f09d6)))))) (q (q (q (q (q (w 0xac43574dc7824e 0x9d4092800a8d5f 0x37da6ecc2af062a 0x378631e8d7918ca) (w 0x37de1a0833f0015 0x37f61a2834716bd 0x31e26f6cded1095 0x246fe4e098802)) (q (w 0x13926fec347068a 0xe2c40d4e0b99c6 0x38ae6718b4a8717 0x18e466b85dd1cdd) (w 0x42c6f34e818c7a 0xcde34183369d2b 0x2e7274bc29905ed 0x13aa5cece0b19c6))) (q (q (w 0xf342584e998276 0xc23a4e9f896e 0x3a86068802c88eb 0x24bc0a7808d104d) (w 0x17ea751c29f1b22 0x1f32752c81115ce 0xc2753c7cb0bce 0x10b46124ea981be)) (q (w 0xe042e2854e9d57 0x3abe0bc852e9d5b 0x266e1b6899b0601 0x107a758c27d06b1) (w 0x9c2b04eb387f6 0x17cc4204eb58052 0x298c25a41c18382 0x12bc25883a301be)))) (q (q (q (w 0x3ae622a85329d6f 0x2d8275dc4250ab9 0x1dc1ae4b618012 0x13b420f407780ea) (w 0x17241fd845b070a 0x107e6718d0086bb 0x14ba50bca171d35 0x3af6411845502e6)) (q (w 0x195a75fc9a50f7d 0x7041bc829d0162 0x14dc5e9861d057a 0x2c0415e41c18362) (w 0x1de43a2870d0382 0xac46e341c18362 0x141428381c08caf 0x1fbc29b87ab1d5a))) (q (q (w 0x34dc0938a3a8383 0x27fc2a38d850daa 0x1c9c75f87d10552 0x173a51dc7ab0362) (w 0x222e7c547055e 0x224418a8515044e 0x2c0609382b11b8e 0x70640681c11475)) (q (w 0x28ee74f80e11d6d 0x307419f89f30b4d 0x14542888d51044e 0x169a51dc4b91476) (w 0xcfc6a883fd1bfe 0x173c36a4dff8682 0x37fe6ff86571d6f 0x10342d3823d1a09))))) (q (q (q (q (w 0x103632683fd08b2 0x5ac0b48e9d188d 0x37fc291840d0a4e 0x3afc3e882a91476) (w 0x1eac0d881c10e4e 0x267440641c18b16 0x1eac40985b5081b 0x3af20e0c1c11477)) (q (w 0x10343d54c478d8a 0x704682c5ad081b 0x371c65d80088383 0x50c02c4cbb8562) (w 0x87c1284dc787f6 0x316c53141b5836a 0x19c2004e9d8a8e 0x285e50b84ea9d7b))) (q (q (w 0x88435781b50da9 0x3b0614b88869d7f 0x120c23d80b11255 0x28542e388369257) (w 0xdfc29b8ec39d5a 0x1de43a2870d1d8b 0x7042c187e1101a 0x17cc5d14ec78fde)) (q (w 0x2b6e3358adb0cea 0x1fec0de804b1c8d 0x18740608499112e 0x92c14b838b1b9a) (w 0xa2c6ff8ebf0f7e 0x13d42c1841f0b96 0xaec3528bb68097 0x3a5c2f9812f00b6)))) (q (q (q (w 0xa6419a882b144e 0xcd44878b54866b 0x1de43a2870d15b6 0x8cc14c858f101a) (w 0x1f8449b85070a0a 0x203429b81c10b06 0xc7417c43358fa2 0x1b5414482251d1a)) (q (w 0x16408c811d1aa2 0x138c08583fb07fa 0xa6419a8ce31c16 0x704763804b0fa2) (w 0x12e406853709ea 0x16c352825d19dd 0x18ec218826302ae 0x1d1417a82ff1276))) (q (q (w 0x16e440685e70ef2 0xcdc1f942259026 0xbfc2cb863b0862 0x1f446ab837d06e6) (w 0x204c2da85e7044a 0x20343f085370096 0x160c26887450ef2 0x6ac71f404b8382)) (q (w 0x1fec5808eb6844b 0xc743f787e112f6 0x98e0ea877684bb 0x18f412e8a950fa1) (w 0x12c0e08583101a 0x2e845f0866684bb 0xe5c55542ff8602 0x1d941cb83bc8603))))))) (q (q (q (q (q (q (w 0x122a039c07900e6 0xbfc0b4877f099e 0x2f6c2918ce31bda 0x49c15886571602) (w 0x160c31e831d1d6e 0x1e612e804b0382 0x2a520e0c2ab1249 0x3a3c03c87d10096)) (q (w 0x14043eb404b8096 0x9764be8e7c80f3 0x1eca17fc6671565 0x3524249433588c6) (w 0xfce14c861c866f 0xc4a218c271061d 0x12c40d4925855e 0x24ee3338e9c8097))) (q (q (w 0x19d436281731d71 0x194a513c66b107a 0x2b6e3358aff1a8a 0x2bfe3098b470b4d) (w 0x1fe25a3c08b0165 0xe743f64ba3873a 0x12e0258dc097c3 0xf7a6a2c71f083d)) (q (w 0x236c3d74dcd88be 0x131c2454dff93b6 0x3ae658880f09d1f 0x79a75fc12700cd) (w 0x3522763c26f0332 0x2dc42474ec996e2 0x123c764848a9d97 0x21b4078854e9d93)))) (q (q (q (w 0x2a40784ecd8a6e 0x210412b85fc9d9f 0x2e449f42578bc2 0x3b46069802c927f) (w 0x36ca769c0090dfd 0x144c3214db38a32 0x19146ad8d629dab 0x3b664f986489daf)) (q (w 0x151c2d2819f0c41 0x49c50186ae9db7 0x13ac04b84909407 0x17470783fd079a) (w 0x3b766cc8492879b 0x37546714edf8e8e 0x340a6eac5190a2e 0x131c0bf4d038436))) (q (q (w 0x47405b848d028e 0xd740328d0300b2 0x13947598ede828f 0x340c10d81f29dbf) (w 0x2dc24941f38c16 0x1940f980591a07 0xd142e7806483e7 0x253e70a894e9dc3)) (q (w 0x1f5c771c46307e5 0x1c9c3cf4ee58faa 0xe3626e838c9dcf 0x1ce3b680730eb9) (w 0x174759831703e5 0x24ba0f9c6090c06 0x2bdc25887bf0182 0x243414c8795097a))))) (q (q (q (q (w 0x1f44518831d1d67 0x11b418c4ee98096 0x62c041861d0426 0xbdc1198b190daa) (w 0x204c3a2870d19c6 0x62e3e88299063a 0x62a18cc4cf0921 0xe5c4ec88b304ca)) (q (w 0x1fec29b85830fc2 0x1c6c6e287be8317 0x62c2c587ab079a 0x3b7c6718b190daa) (w 0x17430487d1101a 0x204c301804b1dd2 0x7ca0c5c04b0c92 0x6f413a821b19c6))) (q (q (w 0x160c3f083971166 0x51a0f9c7fb0c16 0x17418b81b71baa 0x162c30185191d3a) (w 0x19044e58e9d03e6 0x180c0c585190a26 0x51e0258813101a 0x1c8c43682390cd5)) (q (w 0x11bc09681c70ca6 0x16b43338aef1166 0x2bfc1cb8901172e 0x1c6c3d585830fc2) (w 0xd2413682710f7e 0x20343bc87450e1a 0x145c27a8ed50ff6 0x190c322804b1396)))) (q (q (q (w 0x1f440258813028e 0xc7475987d0828f 0x379a0c5c04b0c82 0xafc0e58699021a) (w 0x1f443bc87450e1a 0x1efa086c1e9063a 0x338c119810d1d46 0xc743e887790e1a)) (q (w 0x43474a84e4821b 0x22cc2f585e900fe 0xe5c467837d06e6 0xc742da85830fc2) (w 0x62c70f810d8ff6 0x2554406804b0c82 0x1c20c5c1470fa2 0x11bc03f81c790a6))) (q (q (w 0x240445984a50bd2 0x1f841cb88cf06e6 0x1d1438681e90b06 0x387c0f9c7fb0ef2) (w 0x192427a89cb04a6 0x2034025818b1462 0x51c3e889550b6a 0xd246ad8d508317)) (q (w 0x13d40f943cd8696 0xbdc3d5820d021a 0xf343df829f0e36 0x19142da87d1063a) (w 0x51c4aa818b1daa 0x2b6a086c80d0096 0xbe417b812f030a 0x120c2e3861b08ce)))))) (q (q (q (q (q (w 0xdfc4378a1508f6 0x138a0a3c5371d5a 0x62e1fe8cc5070e 0x204c6a58c1f144d) (w 0xd246a884210316 0x1c6c5b587bf0696 0x51c3f085830f56 0x1c342fb831d0c82)) (q (w 0x1f4475687790e8a 0x62e30187ef0a6e 0x115432484f50a55 0xa9449186c508cf) (w 0xde430e88770112 0x25b4231895d06fe 0x17dc0c58a310ff6 0x1f4475687450e1a))) (q (q (w 0x119a0c5c7ef0a6e 0x248c3df86c5079a 0x21dc04482a5053e 0x25741bf83790c3a) (w 0x3b543fd896d08c6 0x4343f78ead0316 0x1d1438685f70096 0x4363e8880d0a6e)) (q (w 0x209a0c5c66718b5 0x364a1e6c46f0a06 0xff450b44679b7e 0x2140a588268c13) (w 0x244444b835b056e 0x1b163df87790e1a 0x1f844aa8373052e 0x10843df880d1852)))) (q (q (q (w 0x187423686c490ef 0x26743d546c58a6e 0xc7462986c4919f 0xd141a38d510842) (w 0x204c43b87fb052e 0x314c3df880d0c12 0xd141a38d51063a 0x1b16301804b021a)) (q (w 0x28543f08583119d 0x1fbc30488130b6a 0x354440686030d8a 0x12c0868345068e) (w 0x1b161fe8d448c13 0xff40c58e99105d 0x35443048d5a90ef 0x12c0868345068e))) (q (q (w 0xe32304c04b0c92 0x3adc74888cf8562 0x169a50bc9cb068a 0x89c1a28c1d1db2) (w 0x289c3018a0c944f 0x2f640f987aa944f 0x204c2da880d1aae 0x289c129851309ea)) (q (w 0x12c08686091396 0x7ce76e84e4821b 0x139424981631b31 0x289e20784ea8c13) (w 0x2b6e1a3865700c5 0x194260ec41d09c5 0x364c0f94d45821a 0x364e0b186489a97))))) (q (q (q (q (w 0x2fce004800b17e5 0x37160ae8167020d 0x41c63883490009 0xff439f4dd59b8a) (w 0x3514321804a8e7f 0x3a461fe871e9a8b 0x1e0a548c53f1521 0x45a74ac7b31206)) (q (w 0x52459146a38d46 0x21c1ac835b04aa 0x2c8e0358dd084ab 0x24263f689090f25) (w 0x1e426e8c17b0f21 0x1002424c7f71092 0x1c6c3d44e9980aa 0x36642754ea38f7a))) (q (q (w 0x9ec2f08a2c9d5b 0x3ade58987fa9d67 0x1efc556c29f1559 0x3b3e0588ece9db3) (w 0x333c2754edd88fa 0x3ab42484ccf89c6 0x1ecc38d879e9d5b 0x3ba64668e929dbf)) (q (w 0x3bae3f585e70fe1 0x3bb63ee85e70fc5 0x12bc777c23f199d 0x1e9c38d87ba9de3) (w 0x14044bd4ef38f9a 0x3bde1bf8a849deb 0x3bbe4338eef19f9 0x12c277cce5f0f95)))) (q (q (q (w 0x2f143c24ef19de2 0x1d6439287c31946 0x3bc42618b090dda 0x351442d85810afe) (w 0x2ed65da87a09df7 0x1f1c3e28ef50f85 0x1e603c8a949deb 0x15fc77d8b091de9)) (q (w 0x3bee6a2885b0b02 0xaf277ec5011529 0x180c02e84910146 0x1e1277fc4c915aa) (w 0x2a246518eff1316 0x1c943e183970a02 0x1bb43ac87c70f36 0x3bbc2c0857f1612))) (q (q (w 0x351442d857f1df6 0x351442d85811b62 0x3bfe6bc8a949df7 0x3bec6a285811df1) (w 0x1f7c6ba897a9df7 0x18d45d18be1073a 0x6940198a2e9e03 0x22541de88b31282)) (q (w 0x1f5422985bd072e 0x318c3ef4a2f8fda 0x1f5c4f787e49e07 0xdfc72b4f058ff2) (w 0x3c1e3e28e578f86 0x1f8a6cdcd9b0fa5 0x3c261ce87f113de 0x3c2e3f8837f0fc5)))))))) (q (q (q (q (q (q (q (w 0x37ac1ce8c8d17c1 0x37ae3118642991b 0x2052786cd451de2 0x3732787c38f0baa) (w 0x2a326e6c03100ce 0x3bec6cf4a8d9dd2 0x32b46f882e29dd3 0x6c405788709e23)) (q (w 0x1fb43d487bd0f26 0x1f8c63187fc90e3 0x174a780cf010fe2 0xab47344f13883a) (w 0x2746be4f158556 0x188476d8e690b46 0x8ac1d64d7d9e26 0x8ae2a38ccf096e))) (q (q (w 0x12dc0608f091211 0x130c6be822b047e 0xe1c7808f131de2 0x8ae6a285851df6) (w 0x3ba2484c27303cd 0x2a0c6464d7d8456 0x3b6e2c28d9e991b 0x35f477d8d45191a)) (q (w 0x393e72788189afb 0x398e727839d1cc5 0x151c25b8d1d0059 0x3c5e2718621047e) (w 0x161477d8f151e02 0x8fc6f44f159a8a 0x3c046f4c4e509c6 0x3c52780cefb1a8a)))) (q (q (q (w 0x3ba42c28c8d1afa 0x3c026becefb1a8a 0x161477d8c8d0456 0x8ae6be8d451dd2) (w 0x35f629b89ef1dc9 0x16f46be8a150f85 0x28be7828a2f1e06 0x1fb2772c58905ce)) (q (w 0x14dc7714ee99cb2 0x376c780c58517ca 0x1614774887f0b7a 0x2dca772cee51e2b) (w 0x1425a86250692 0x38425783a30c86 0x3c3474f84bf01be 0x3bec7728f199a8a))) (q (q (w 0x1fb2772c22b1a8a 0x3c6e3fc8f039e06 0x4bc1b9837d0cc5 0x153c5ea82b7010e) (w 0x1cb43d987d5155a 0x16f44f186f50ec2 0x3c6c78385371afa 0x1e7a331cee51df6)) (q (w 0x16f47808d7d933a 0x35142c28ca510fe 0x1e62331cefb0cc6 0x21fc2de899d125e) (w 0x24be06089e3194a 0x198c78685851d3e 0x3bec6a2822b1dca 0x20641928da88457))))) (q (q (q (q (w 0x6ac5e38c4c8cc7 0x2f1430e83951496 0x1e5c14c8eb302f6 0x1d243be87fd0fc6) (w 0x2b54331839d0e22 0x3bec6cd85370c9e 0x2a021cacd450456 0x198e40c87bd1aea)) (q (w 0x214c41385030949 0x24f4236846f0bbe 0x1f041cb861d119a 0x1c443be87fd0fc6) (w 0x278c29b8663073a 0xe561ca8efb1b36 0x1c2331c397116d 0x1584236846f0356))) (q (q (w 0xbdc130861d0576 0xd2c23384910146 0x190c3248623063a 0x276415f82990a6e) (w 0x3514115858903d2 0x1f7c3a087090f9e 0x275a038cefb1ae2 0x3754019893516ca)) (q (w 0x12461c879302de 0x192431286231646 0x1dd43a087090c86 0x1fe43e78e370532) (w 0x1f7c03887bd1a8a 0x1c61ca8efb0ff2 0x1d7433c83231d2d 0x20ec1cb84330426)))) (q (q (q (w 0x1a5c0e585610abe 0x11bc32d89230d42 0x6ac0d9861d08da 0x155c44a8eb50532) (w 0x16f429b81e904ae 0x119c1fe8eac8427 0x188c1a4834b1992 0x175432186490f9a)) (q (w 0xafc10987c313b2 0x34646cc888e8647 0x188c1a4834b0922 0x28643fb86430c92) (w 0x162419187d71336 0x351411583951df6 0x352a038c0710a6e 0x26bc24843239b6a))) (q (q (w 0x188c1918dbf0867 0x278c191c6430c92 0x11d60d5847488cf 0x8ac1ca807108cd) (w 0x125c29540719a8a 0x72c01b8561080a 0x197c001869b0d66 0x6ac30e846d08de)) (q (w 0x153c75a8299133a 0x2f9412b88c5112a 0x14dc2c283b308ee 0x376c6a282bf0b7a) (w 0x1c42c2887f0b7a 0xe6a28efb0456 0xc4f1899b0865 0x1c411584c50a6e)))))) (q (q (q (q (q (w 0x8ac77780039a8a 0x351477d8edb1a8a 0x278c6b3843280e3 0x12ec0388f191e1a) (w 0xe6a2822b0006 0x2c242c28cb70fb5 0x3bec3f4880b1a8a 0x1fa2038c0030f96)) (q (w 0x3c343fa822b98c6 0x351472f85850fb6 0x1c600180710f96 0x2be42c28eef1dfd) (w 0x203c03887cb1a8a 0x161419143958006 0xc3e582991cbe 0xe1ca8d4500e2))) (q (q (w 0x25c2038c5af01ed 0x1e7207bc7e3166a 0x2c243e54323933a 0x1eb46158796872b) (w 0xe544c88e4e88cf 0x125e584879b0f5e 0x1fda32fc0df18d5 0x202a34dc7a11402)) (q (w 0x1e2a41dc7cf1d46 0x3b7c3e24853921a 0x22de77a87d2911f 0x23163f88efd0fc9) (w 0x1f0459a85371951 0x1f4c46b87ae926b 0x1f2c77f880e927b 0x24f649e87c69323)))) (q (q (q (w 0x1be43b28731028d 0x1e41bf847b08c6 0x2a54280885280f3 0x24143c249d7864a) (w 0x1fc44a5878896cb 0x2edc58786a29857 0xbdc17c88730be6 0x11a463283390c76)) (q (w 0x1a8e19289e30c3a 0x1e2626c90d0f2d 0x231407b88c5064a 0x18742318bd080f3) (w 0x1e1c3a68ec497a3 0xa6433f88ff0e32 0x20e43c24d459856 0x35166a287c51a97))) (q (q (w 0x30aa462c8c50f89 0x30ae3e28dcb05d6 0x1a8c3e08acf1221 0x30ac58482e70a6e) (w 0x278c65182b48d47 0x1e145a282eb1acf 0x134461586a31072 0x30ae47f87968d47)) (q (w 0x132c45b84cb00f1 0x22de14c8bd080f3 0x22da6eacac70f2d 0x1f1a727c8c50a6e) (w 0x1e47278b6596ca 0xc3184079918a 0x393c1758b089c9f 0x14044a88a889c9f))))) (q (q (q (q (w 0xc72787c70fa6 0x275c49a4e4f80f2 0x2c245b24935927a 0x393c49a863105ce) (w 0x1e603c88c50006 0xcbc35b8b4318ed 0x140431c88ab0be6 0x1d643e387d31b06)) (q (w 0x351249ac8c50dda 0x275e03c84c3097e 0x18c425880c10d45 0x1e603c800313ae) (w 0x18742aa84790575 0xbac31842bb8532 0x32444ebc4c30d47 0xc4c887e9072a))) (q (q (w 0xa645c2407980f2 0x26465fb84b0872b 0x18c25b2cc2b0fe1 0x130c7788bf78996) (w 0x23fc3c94e4f8006 0x216c03c4ea393c6 0x3c145fb8bd080f3 0x14c25e8c61d08c6)) (q (w 0x248c5258aaf16c6 0x2dbc0bd81b30356 0x2254236846f121a 0x28bc5fb861d0f12) (w 0x3ba429b82991d66 0x1d8439687e50fda 0x11f25b1c7c50dea 0xa643e788950566)))) (q (q (q (w 0xc5b18bd10c36 0x1f6a5b1c53700f2 0x23fc115878f17ee 0x1f2c3f487f50532) (w 0x11d25b1c00316c6 0x22542a7847586ca 0x393c3c4861d178e 0x1fb42de85370532)) (q (w 0x13443e286f50e5a 0x2f465b1849500f2 0x20e43c989ef0f0d 0x3bc42618bd117ef) (w 0x2d8c0018079132e 0x1fa4563878e97a3 0x2f44756c7cb1c9f 0x2d8c4cb8ef10986))) (q (q (w 0x24343c449978006 0xbac5e8ce3516c7 0x3b163e28ee905ce 0x20e476dc8b70f09) (w 0x2c4c5f24edf8a6e 0x3b7c17582e913c6 0x1e9276fcec50a6e 0x1f2c756872705d6)) (q (w 0xadc23c89b89dcb 0x278c29b8ea30c3a 0x2fdc25f83e719fe 0xbac49784b088f3) (w 0x265c7728b450986 0x11e4762492f80f2 0x32244978ee51dbe 0x3b940018edf190a))))))) (q (q (q (q (q (q (w 0x300203cc079132e 0x11e65e288b3034a 0x24be1c8844507b9 0x1fc2498c29f1261) (w 0xc7c3c1499797c2 0x3006591864897c3 0x2972751c2eb0c65 0x14046594a5d8996)) (q (w 0x24ce23789329967 0x37563f88dd50fa5 0x225a730c2c51cc1 0xc946324ec58386) (w 0x3bd61928d889dcb 0x12fc2588ea9095d 0x391672287b89d53 0x32c62588cb1096d))) (q (q (w 0x202c404807b0fb5 0x3bd677a87ce9df7 0xa6440685371d6d 0x1e43e880790fde) (w 0x3bfe1a5894e9d6f 0x18fa780c501146d 0x208a31fc32d0be6 0x7142af4f078bbe)) (q (w 0x5cc2964f0d8bc2 0x31da78dc5031e33 0x194a294c1730a52 0x20f433588231e1a) (w 0x11e127804698ef 0x36da612c4031849 0x100c7554db78882 0x2ece17a8bb29d57)))) (q (q (q (w 0x2822444c5471111 0x15144ac4a0983c2 0x106e127841a92b3 0x6fa17dc29905f5) (w 0x156478741bf8a82 0xbfe02982fe8a83 0xada49fc4ef127d 0x144c6684f0d8532)) (q (w 0x323e2448c8e99a3 0x90243bc51710ed 0x1468b424180d2 0x2062a280809a2f) (w 0x197a73ac61f1ce9 0xac6e6465f855a 0x287e2658a1e9b9b 0x2c8265dc1271975))) (q (q (w 0x375c2454b218c6a 0x4d66cc81349baf 0x19da03ac0750a51 0x155c26c4529886a) (w 0x369c2088cc289b3 0x15c445282710b56 0x22a4321851d0ef6 0x19de76a85430c8a)) (q (w 0x106a65fc2ad197d 0x17dc2a0441b808e 0x9060b582408a83 0x36f2699c3491a65) (w 0xac473a4dbd8a2a 0x197e006865e9ceb 0x21b2717c03b1c5d 0x11f2436c5c10366))))) (q (q (q (q (w 0xc743224f0f8162 0x192c3c48f1d921a 0x3c86236861c9e3f 0x3b4e63d8ed71da5) (w 0x16b420b8a451af9 0x223a6bec60f0c2a 0xd341368d7d0b02 0x192c3228ed317a2)) (q (w 0x1c9c5228bb4911f 0x1be439881470fae 0xc741f984630eca 0x223c3258645116e) (w 0x1fc2447c5170a32 0x1ff245bc4f5152a 0x223c45b8ee3152a 0x26f43cd488f89ea))) (q (q (w 0x1f0c2bf8a450c1e 0x3324322826d12f6 0x1e1428b85190c96 0x1f1449a84f5120a) (w 0x14c2447c88f0f8e 0x5ec5b78a4b155e 0x6cc39686f50f12 0x13d42de8eb317aa)) (q (w 0xdb41d883e2926b 0x153c78a84cb0076 0x3b7c77485bd145e 0x223c3f689350fda) (w 0x3ae42a749358a2e 0x1d9439885bd0576 0xfcc6c3846308d2 0x223c27a89350577)))) (q (q (q (w 0x24d415d88b6926b 0x3b3215dc88f09ea 0x1d643928c9b1686 0x223c15d87c51622) (w 0x132c50d42bb89ea 0x91c309488f8afe 0xaee15d8eb6916f 0x1faa49ac58518d9)) (q (w 0x6ac34349bd8baa 0x1bfa343c9a5056e 0x31ec59d4a2f8016 0x2400586cc976b) (w 0x28be0048a2e98db 0x1fd43f48ee30f95 0x23fc59d42bb8576 0x185420b860e9afb))) (q (q (w 0x12742128382882f 0x13d438086170a56 0xaec29b87f50fd2 0x160475142bb9d6e) (w 0x1fec77187d0884b 0x34aa751c2bb0fde 0x14dc7514d2b85ca 0x396a15dc2bb101a)) (q (w 0x325c3c54ea38692 0xb6c15680e49d6f 0x394426581d505c2 0x24d417386310c82) (w 0x9ac0f34eb98b0a 0x1fc20f3c2050402 0x3b4e3f287b311ae 0x32ec200822900c5)))))) (q (q (q (q (q (w 0x299c27983130286 0x49427284eb081e 0x19646234ed780d2 0x25b423f8bad1592) (w 0x196628084631582 0x2d0430e829b053a 0x25fc3e04ac988c6 0x250a623cb351683)) (q (w 0x18fc56449439dd6 0x31b2564c94312f6 0x744bd8d7d111e 0x2594517800b1a32) (w 0x216c27a85190012 0xaec543864b1ab6 0x132c2bf86309afb 0x1f8c771c2e91dbf))) (q (q (w 0xa5c1bf87970f82 0x2cd430e8d6d1072 0x35b640785370fe2 0xc7432b85cf0dfd) (w 0x1f943f489431156 0x3ba66be8d6d0576 0x18fc29580750a59 0x118c35b867f1686)) (q (w 0xc742e740758a02 0xcb432c4eeb8c7a 0x25b45a188ab06fe 0x3c5635b850d0cb3) (w 0x35f46b684630bee 0x23c5624f239dd2 0x2934162863b113a 0x3c9614b832b12fe)))) (q (q (q (w 0x3b7c3eb837f1d85 0x1e2c79287b505d2 0x3b0e3fa85371072 0x3c8c37c87650e62) (w 0x3ba66be8d6d1dd2 0xb7417182e703c9 0x399c76982a91e47 0x2b263f485371592)) (q (w 0x17dc56484631e29 0x1ed41548e529593 0x1f9441c88d50f16 0xb8a564cd6d1592) (w 0x31f615482dd18fa 0x296c5ed8c7f0141 0x13d45644a5b8562 0x149c0b2816902d6))) (q (q (w 0xaec6be8ee90a46 0x394e18e88aa9593 0x31e40938a67061e 0xff4154886300ce) (w 0xaec3f489431da6 0x250e6be8d6d1592 0x17dc23186b70cb1 0x35b456489430842)) (q (w 0x3b0c3f246599afa 0x196437c87650e62 0x19e232ccd7d1ada 0x2cdc32d855d0bbe) (w 0x244c30e846d08de 0xe1c7894765852e 0x1dd476789a49287 0x2db47664ac98f7a))))) (q (q (q (q (w 0x3b7444a4d6d8b7a 0x1df459a88191726 0x2e4e40787f10e92 0x2f3a03ac0751745) (w 0x8ac3c787db148a 0x1fd440589050b7a 0x193c5c98ddf00ea 0x316428c8eb880eb)) (q (w 0x22cc1cb87d518a6 0xd0c173875f037a 0x1e7c0d587650f66 0x1bd47598bd9112a) (w 0x14dc3f2872d0ec2 0xc242d3422b8b7a 0x13ac1c38f131727 0x145c62c83fd105a))) (q (q (w 0x1fa411587ec9afb 0x140c063422b8576 0x161458b823b0f52 0xd0c16e86310182) (w 0x1f7c17484cb0552 0xde41bf87931592 0x2b0423e8f0f1686 0x1d04384896d1072)) (q (w 0x31e3fc8d870eea 0x3c3c5a18bad1ad9 0x1614351423b88c6 0x1e2c5d6c4cb1593) (w 0x20e411d8f050f42 0x2b6a11dc5bd133a 0x8ec0634d6d8a32 0x18c42c28bce818f)))) (q (q (q (w 0x269426587b905d2 0x25741bf8ecf0fb6 0x202c2de896d1922 0x31c39c876d0fea) (w 0x31e32c822b0576 0x8ae0928e671ad9 0x3b8415881271881 0x1db61a3822a8477)) (q (w 0x1d632c80c700e9 0x2e02063c27b0bf9 0xaa44af465992fa 0x5de0bb852c9883) (w 0x24a40b985030a61 0x1bd43ea85a91282 0x191a648c72d0ec2 0x3b0e28c8ddf868e))) (q (q (w 0x2a1c3258d5b1676 0xd9c2ae4ecd8f26 0xaa416d43678732 0x3b765ed822c9da7) (w 0x145c78c451085 0x8ac4b248438eee 0x1eb2770c23b18b2 0x206440a87c11b9e)) (q (w 0x174c78988569b9f 0x265e4cb87e890af 0x37b4187804718b5 0x316e09383550012) (w 0x1fc43f580710f3d 0x373c40740718fda 0x3ba61a181c09b9f 0x11ec15182a11865))))))))) (q (q (q (q (q (q (q (q (w 0x307c41e4c338c3a 0x29361958a4d1046 0x192c6ad8ec31a31 0x47c2794f05950e) (w 0x39e278ac4e309d6 0x170441b4f278a02 0x16fe1bf89150b7e 0x1706016802f05bd)) (q (w 0x224441bc77b05bd 0x1d2c09380df0682 0x27fc17385470b82 0x16143154f298552) (w 0x31aa796c4bf1e57 0xba457685111bee 0x3cbe1548b4501b2 0x2d14576833f1b79))) (q (q (w 0x3644714dbd8986 0x215e127885691c7 0x39a2798c24f0635 0x203a799cd6f1cfa) (w 0x12bc27a8e8117ee 0x280a5fbcf29181e 0x3cd603a8de914ce 0x2841138d53017d)) (q (w 0x3cd428a84a90012 0x22441d68bf70986 0x151c7948e69024e 0x193c03a8f330c3e) (w 0x2fde32780751e5a 0x6ea6a9c4f51d01 0xd046334f35849a 0x299c4254f37867e)))) (q (q (q (w 0x3cdc5eb8d531406 0x39a458081271122 0x1d45fb8f330a8e 0x26dc2754bd7932e) (w 0xc3c0a080be97ef 0x3cbc06f833f0142 0x2bc0794d53824e 0x2646195899081e7)) (q (w 0x2644734ce710f75 0xaa419f8c829323 0x144428a8e0c9907 0xa4e12382929c1b) (w 0x20443ee88b50f21 0x3cce50087a49ce3 0x3cde387819d05c5 0x3ce6404899d0f4d))) (q (q (w 0xeb462081d100cd 0x3102255c4bf0956 0x144428a84a90eee 0x32341c78efa9e77) (w 0xb9c51c4c8d9b5e 0xc3414982749473 0x37dc005822303b6 0x12c475483a301c2)) (q (w 0x3692149c2a9095e 0x28e414984f51cf2 0x2f5c3278075191a 0x28e614b8c2a8527) (w 0x2f5c646864f1e55 0x26464c88dba9857 0x329e2758ca709c9 0x3a046e74da5936e))))) (q (q (q (q (w 0xa4c615899109ea 0x3232149cbd700ea 0x1d45eb8293097e 0x3641d684b28527) (w 0x2f5e2ee86389323 0x3bd45eb8e4b1b15 0x144427a89911baa 0x264603a829300f2)) (q (w 0xaac156806506a5 0x98c5ebc2df05c2 0xb9c4c882638952 0xa4c03c85150a22) (w 0x22d43c2499180ea 0x3bd45848c2b8f86 0x1fc414c8466991b 0x2362233cc8d0fa6))) (q (q (w 0x26442c4846705d2 0xa4c03c84f500ea 0x26461738bf888cf 0x2f2646c7771a29) (w 0x364174865f8cbe 0xba446c8a211b9f 0x18ba510c4bf01b2 0x319c0ea8bd70952)) (q (w 0x1e428a851105ce 0x12a632780750526 0x373c25983d10c65 0x2f5e25f80d905d2) (w 0x119c5eb8e631d59 0xa4c03a864f0952 0x1f0c29b85be88cf 0x177437687250eb2)))) (q (q (q (w 0x2a543e744a9952a 0x1f12254ce050952 0x3132254c4a9152a 0x3c2440c45bf959e) (w 0x13d423384a9101e 0x275a254c29300f2 0xcac16245dd8b0a 0x177471985be97af)) (q (w 0x1e427a80750952 0x125a254c4670526 0x36c425484670526 0x117a149c4a90526) (w 0x119e1f283e30826 0x2fda24bc29711fd 0x12a625784b1047e 0x1fa43dc84970f1d))) (q (q (w 0x12c41d18da48bbb 0x39bc31e4bf7895e 0x238c6de4c4d9c52 0x1e42633c2e70552) (w 0x426d2c78719ba 0x33b26dec7290de2 0x33766d28dbd19ba 0x14cc07a83b712a9)) (q (w 0x1fac3c487d502f6 0x7a425b80c119ba 0x3ca44be84ab18ce 0xa4c2c082e70c62) (w 0x3cea1dbc07513fe 0x18c41db82e71906 0x1d4149858105ce 0xede03a8c67192a)))))) (q (q (q (q (q (w 0x1d3438c8f250f05 0x2df2255c5371072 0x12542554b7d855e 0x12ae03a858113ae) (w 0x17cc0d989371499 0xcac44e863b178a 0x1e243d987d50a6e 0x12ac37a87610e5a)) (q (w 0x17742c0807513ae 0x12ae2c0807513ae 0x177614b832b110d 0xede1db84ab0525) (w 0x3ca4255ca390f81 0x1fc46e1807513ae 0xede1498581076e 0x280c62d82710d5d))) (q (q (w 0x12d406e8b010562 0x12d44258a670962 0x12d641c878281bb 0x1c3c51ccd851601) (w 0x3ca45be80dd09ea 0x37603a83b7097e 0x1fa2526c5dd0969 0x2fdc27a8a4d1c52)) (q (w 0xedc25f89d71322 0x37403a82930b02 0x275c4c884aa81bb 0x3743f88581097e) (w 0x3761498075076e 0x130c1dbced10961 0x6c45e944ab80ea 0x29363d8879906fe)))) (q (q (q (w 0x34c2594c5b91aa 0x316c46a87b298cf 0x37479784ab09ea 0x237a255c07516fa) (w 0x2df478b8a671406 0x280e03a82a913fe 0xaa459d8d530d95 0x280c41c85150a22)) (q (w 0x2f12365c07516fa 0x1cb43c487d51afe 0x1b2c3b0c6f50ec2 0xa5c4c48be68d97) (w 0x12ac3b086cb096a 0x177452644ab81ba 0x37403a8f2f0986 0x37403a8f2f1af6))) (q (q (w 0x36943c746cb8956 0x12ac06e87611072 0x30543e044ab8d96 0x3cbc41c87968d97) (w 0x12ac3f887ad0d96 0x3832255c0dd00ea 0x2df47548d691aa6 0x1d861548075097e)) (q (w 0x3214200840b1635 0x3cdc53384ad09c6 0xc46fb81a1061a 0x1d84639825d0746) (w 0x37415489ff19fe 0x12fc149857f0c62 0x1f023b0c0750956 0x28c51c87ad10b2))))) (q (q (q (q (w 0xac409380d30142 0x2df41db84f50e1e 0x18c43b080dd05da 0x12ac25f82930afe) (w 0x10c4189485980ea 0x116c2008f148863 0x12bc07c83a31636 0x15fc3188c850962)) (q (w 0x13d46264a03897e 0xbb442c8dbb1406 0x12fc2bf863101ba 0x1d84255829300ea) (w 0x12ae2618dce81bb 0x160417382630c61 0x3ab2131c5150a22 0x1d402084ab1a8a))) (q (q (w 0x2c246a544ab81ba 0x98c2558a211b96 0x1d406e80790526 0x12ae5448dd484c7) (w 0x36c23b0c58113ad 0x98c25587611512 0x37403c84f50526 0x75410140dd80ea)) (q (w 0xd4c72842638512 0xba441b8aec8527 0x12fc5fc44ab81b2 0xc401684b6906f) (w 0x1cf43b8883e90b3 0x1ac76b47058e0a 0x144c6298078907f 0x28c2501c07501ba)))) (q (q (q (w 0x214400d8a21868a 0x1d406e851300f2 0x18840ce82028037 0x190c51883070c4e) (w 0x38c65884eb10b2 0x144c4eb84a9007e 0x293618e89109473 0x144c25880c11462)) (q (w 0x2c6c3118ed49637 0x6c6be8a031abe 0x1d406e851300f2 0x396447f8da497cf) (w 0x1fa2438c29710e2 0x130c14b88711516 0x2f9c51c8d5f1636 0x1b41478d7d04ba))) (q (q (w 0x214400d8de9070e 0x37428980791406 0x374289885b00ea 0x2884002401b80ea) (w 0x12c41d1885110e3 0x1e400d84bf1c0e 0x6e03a80dd0a26 0x1d63e08e270f71)) (q (w 0x1e63c7839d0f25 0x1ed206ecba30fe9 0x1dec16e4335866a 0x280e15482e71882) (w 0xc4a510c5890c55 0x6e251cc2431e62 0x91c1864a8b849a 0x39fa58dc28d047a))))))) (q (q (q (q (q (q (w 0x7c18a4ba38b6a 0xac44604be785c6 0x1abc15780649183 0x14fc2cc4c418862) (w 0x313612186ae8b33 0x3a2262dcf310619 0x37641868315048e 0x10f41ee4c95855e)) (q (w 0x320e1738c829963 0x1f6a501c0051405 0x320c5014cdd9dda 0x25947628b609407) (w 0xd1418e8ced9086 0x16f44b94d45868e 0x36ac0048b61001e 0x2d826a5c347068a))) (q (q (w 0x10f42b44d53933a 0x35ee4f487dc9ad3 0x1b4c0078ddd0d99 0xf824dac545136a) (w 0x37bc018802b190e 0x339a6bec84b09c6 0x15ac0ee81991d06 0x36ee2eb87ea9b4b)) (q (w 0x26d40188c8719a9 0x151442584e31bde 0x3892643c01b0a86 0x39d43104dbd8756) (w 0xac62f4dc38036 0x26d46428c890062 0x195c6e18c5f8a8a 0x2c9c3ee4dc38036)))) (q (q (q (w 0x372e2a28858964f 0x35f26e7c00b10b1 0x150c64389b50af6 0x321e425801b0a8a) (w 0x1f5c3ef89450fb9 0x317e62f801a928b 0x20426eec3a519a9 0xc42b64d7b9af6)) (q (w 0x6c2b98de9805e 0x5142724e058cae 0x4945ed830f0636 0x38141578a6b0016) (w 0x3392702c01b0ae6 0x381e2a28ce5805e 0x381c7028d6f00cd 0x370c32b801b0ae6))) (q (q (w 0x370e13985709adf 0x20fa702c77b0ad5 0x6c702801b1cea 0x21646de483f9ade) (w 0x50c65d806310b3 0x103c4a184f31b4e 0x15e46b784eb09ca 0x49c42c4cbb8036)) (q (w 0x6c2bc8cbb024a 0x34d241fc83f194e 0x20fc09281270ef6 0x7fa41fc01b1ade) (w 0x3b5c7024859879e 0x20fc157801b1977 0x3cd40274d359ade 0x6c76b800b0346))))) (q (q (q (q (w 0x34d42bd883f055e 0xe1c4a94dbd8036 0x3b5c0d181bb00ae 0x20fc6de82af0036) (w 0x68e00d8d350af6 0x49c0ddca271399 0x68c2a18c5f190e 0x39f403341a38036)) (q (w 0x10f44ac483f8346 0xe1c184875692a7 0x15ec15784e309d6 0xd540ef89530ad6) (w 0x1b40358d6f0036 0x35823abc83f0346 0x2c144a2863d06fe 0x1c241fca831b5e))) (q (q (w 0x118c34d494588fa 0x28c03889451b0e 0x15bc16c81d90142 0x8b40a286ae80e3) (w 0x27361c3894589e6 0x49c42584eb081e 0x15142a18a2780ce 0x6c0d1806d0eae)) (q (w 0x205429c8c468347 0x3b5c15880628eaf 0x35bc00d85731c0a 0x3afc2754c478346) (w 0x15cc6238d6918bf 0x2992623c01b0346 0x15cc65d4a6580aa 0x35bc0d182af0036)))) (q (q (q (w 0x33c42b54c87988e 0x311c5358c8700d6 0x6c0d185731ade 0x49c0dd884a988f) (w 0x1b41fb89448377 0x212c0dd84eb070e 0x15142a18e07024e 0x6c0d18573188e)) (q (w 0x1f7c2eb87dc8347 0x2c9e4b08b26928b 0x311e11085cb0b49 0xace2aa82b30c39) (w 0x1f7a643cdbb0fd9 0x1fb43c987a9000e 0x32ee34d87f8800f 0x33c63e080490f2d))) (q (q (w 0x27fc24d4d358ffa 0x11042b4857b0c42 0x68c00d806d1cee 0x35be137856a9ac3) (w 0xc26ddcb211b5d 0x3b7418a4dbd9182 0x90459087569c0f 0x68c27a88a50a2a)) (q (w 0x36f2590c01b1ac2 0x2c840348d6f1c0a 0x2c866b0801b0ad2 0x296e0b4816b14b5) (w 0x68c6dec1251bd2 0x2c040184e298036 0x38a429385691c0a 0x35840d1801b1642)))))) (q (q (q (q (q (w 0x138442b8c409603 0x138602782270b56 0x374c6e188c100c9 0x129c62848578036) (w 0x68c29388a510ae 0x36ea42bc01b1ac2 0x68c27a88570482 0x215e00d8b010af2)) (q (w 0x22940928a5b00c5 0x35840d1885709c2 0x138600d8db90036 0x215e3fc8d870939) (w 0x15a252dcd7b0fd5 0x35bc4604b018882 0x2c047028de90012 0x15cc0d18dbd0ae6))) (q (q (w 0x3692590c01b09c2 0xabc535800b02d6 0x13842b98b011642 0x2a270c1a30036) (w 0xac47034b2194d6 0x23026b0c06900c6 0x339c2b7806504de 0x35ee3bd856e9183)) (q (w 0x1c41aa48c19182 0x144403381271c0e 0x187c0d188c100da 0x6c27085430a8a) (w 0xadc7398a5a80e3 0x50405f84ab05d6 0x10c405086310146 0x49c1d384ad094e)))) (q (q (q (w 0x11040188ce70a4e 0x187c0d180710722 0x6c27085430a8a 0x2fe1aa8e0680e3) (w 0x150c0d184f51b75 0x1c400d857909c2 0xc742bd883e9183 0x15140d185231c0e)) (q (w 0x150c2bc89b5024e 0x1c4270861f0036 0x144464e8cbe907f 0x15944da88c1107e) (w 0x13840d180710af2 0x235436940718036 0xf2369c5451a76 0x31cc259863101f2))) (q (q (w 0x382207cc3a7097e 0x10c441fca6514ce 0x49c05f806d1183 0x187c0d184f50da6) (w 0x6c27085430a8a 0x26d60f0856e8da7 0x30fc52dc0470c21 0x381c1c381d9051a)) (q (w 0x10ec0938ded0ade 0x149c29187430882 0x151446f86fe8e87 0x2419f8d3091bf) (w 0x1d0c28884ab11be 0x150c2a2861f0346 0x1c400d857309c2 0x5ac6b040718da6))))) (q (q (q (q (w 0x15142a18071024a 0x1c600d81a309c2 0x6a0d1c02f0add 0x133450244e199ca) (w 0x290c0be81008da7 0x299c1894743823e 0x189c07f44e789ce 0x47c521874302fa)) (q (w 0x190c15786d309ce 0x23a402081991ad2 0xea4074856b03a6 0x6c2a280710ad2) (w 0x1e1a273c4e10016 0x1b4e4b8879d174a 0x13ac1fe83f71399 0x34093884b0012))) (q (q (w 0x22923a1c0711862 0x6c0388c3100ce 0x318c38b48df8e86 0x237c6e586ff0d9a) (w 0x1c5e00d85790e86 0x30c43a184e71b72 0x339a273c0710036 0x139c28b801b00ca)) (q (w 0x36ac6d248df80e2 0x20fa4e6c545055e 0x24218883f8476 0x237c521c2b1024e) (w 0x139c28b801b139a 0x2ec436848df80e2 0x31b400780310946 0x1e72533c777145e)))) (q (q (q (w 0x2a0c5d88b270362 0x1f5445a8788964f 0x2f41818e7b164e 0x8ec32286230c4a) (w 0x145c27a8a67068a 0x237c2bc857b0082 0x139c28980e90036 0xeac54e40bd80e2)) (q (w 0x290c05e43038016 0x145c46f85790606 0x1c400d84e70a26 0x139e0328842817b) (w 0x343446fc6250c89 0x138438b85171086 0xd0c15482bf0036 0x15aa270c071017a))) (q (q (w 0x15140ef875f11be 0x20fc42147178686 0x49c3a1830f0a2e 0xaa41a1871709c2) (w 0x1c400d80bd057e 0x2a1c6ad8ce6817b 0x6c05e85730c96 0xd1c32440bd80e2)) (q (w 0x1c45fa80bc89c3 0x1c5e2b98ce6817b 0x1723a1c3971259 0x1d0c3d3483f8b9a) (w 0x16c46fa87f711bf 0x39242494a43922a 0x21240768a9a94cf 0x30e44dd831f1222)))))))) (q (q (q (q (q (q (q (w 0x3caa076cda11abe 0x278c0764849898a 0x20fc24840ed8a26 0x16141764a9b8c56) (w 0x3b4262862b0c5e 0x26ba076c349068a 0x132454d89af93c6 0x19141a2834901da)) (q (w 0x1bdc02e40ed8c86 0x26c45468ef89537 0xf5474c80ba953b 0x2aac3c04ba58926) (w 0x267450787990f42 0x16b47498d8b1ae6 0x2e94276845d1a42 0x1ee24bec97d063a))) (q (q (w 0x2e963c787cb192e 0x52c33c4a8d951a 0x1cc252852d0cb6 0x24042f4807f08de) (w 0xe5c75a8ef31166 0x3a4c2a783730aae 0x2c2c5468ba500e7 0x2a6c4be4a8d9362)) (q (w 0x16b4690497d8b02 0x94c2768a8d08ba 0x124c20583d4951b 0x105c309805d08ba) (w 0x1f2c49887b887ab 0x2ea5d2c78f0fea 0x17444f88a670132 0x25f43108a8d07aa)))) (q (q (q (w 0x160442d84f500d2 0x3b5472d826d082e 0x3b467b8a0d1d46 0x2a740398b0a8177) (w 0x34842d68ef91362 0x13246eb84ed08ba 0x13d420b85810176 0x396c42d8ed504da)) (q (w 0x3b467b8a0d1d46 0x14641a6407384a6 0x1cc05dc85b0c8a 0x191c27a84a481db) (w 0xe5c00e82c5063a 0x240058c6d018a 0x210c7828ecd12ca 0x17dc03980ed1d86))) (q (q (w 0x243459d43d599ee 0x191418e834b12fb 0x3b21eac07307aa 0x3b676a83d515aa) (w 0x2d8436885b51339 0x3b0c12e89650016 0xf542648c0f01da 0x25f2076c0731daa)) (q (w 0xf5618e834d15aa 0x131431585851a95 0x3c2ea8a6f0d9a 0xf544b280090016) (w 0x240058d190da2 0x190c3228ed50a32 0x303a039c07301da 0x356c03940ed8992))))) (q (q (q (q (w 0x24344ce878080e7 0x1bdc24584c9174a 0x2bfc2d685cb19c6 0x356c05d827104da) (w 0x33dc322831d1daa 0x24345da40bb80e6 0x14646ad80bb15aa 0x2ee322831d10b6)) (q (w 0x356c05d8a8719d9 0x191418e885b0a32 0x31400e82c48177 0x3464004800b171e) (w 0x105c26482891676 0x2ec2c08c6f1436 0x216c3228519063a 0x766ad8cf71daa))) (q (q (w 0x2ee5d086f70b4d 0xf5617685890c59 0xf561ea84c91441 0x4bc043814f15c1) (w 0x3ac6c88f0d1cc2 0x13143178ca505da 0x11dc268831d07aa 0x53e322801d13c6)) (q (w 0x53c32185171a89 0x246068b6087ab 0x2df41ea8c591dc2 0x1cc0a78ec30476) (w 0x1c9c5b0414f803a 0x190c1a585171992 0xf560a7864518f6 0x3b0c1a18c591085)))) (q (q (q (w 0x53c15f8c7b07aa 0x65453f848a829f 0x188439d86f71a12 0xada1eac54714c6) (w 0x26bc248497d93c6 0x1cdc2d38a218dee 0x187c050806494cf 0x29fe26e873b090e)) (q (w 0x15c1c489af0925 0x53c31481ff0372 0x14d42a84a8d807e 0x6940dc824d1c5a) (w 0x53c0398a8d03f6 0x24c43fc4a8d807e 0x326c2de87930f7a 0x745338a7f151a))) (q (q (w 0x9c4136803f07aa 0x2a640a78b230ef6 0x1cc28c834d1daa 0x53c076814f1092) (w 0x278c15a43d58c8a 0x190a53fc1a514cf 0xc0463643d587aa 0x210c4b28b3b1a32)) (q (w 0x190c27a85130a2e 0x3b0c0a780ed1092 0x3a039c0730476 0x3464664800b0426) (w 0x145c28c89650012 0x31ec173862d0006 0x1cc76a83d5057e 0x7600e814f1092)))))) (q (q (q (q (q (w 0x1f3a039cc050f71 0x53e3c987bd192e 0xf564be80a31391 0x325c0bd88cb0f61) (w 0x1f0c18087849393 0x2a363e387cb0f5e 0x14dc5ea81ab0ec9 0x1b8438c8b3b04a6)) (q (w 0x1e3c3c1878b0e9a 0x53a4e4ca8d1392 0x14dc1ea4a8d8b7a 0x13144bb878f07ab) (w 0x3be0778aaa953b 0x53c5468a9d1391 0x145c28984f50c96 0x1eea4e4c01d0a32))) (q (q (w 0x263254ec7bd14de 0x2b863de87b109ea 0x173402e87670921 0x132441d82eb0c62) (w 0x256c5b38680974b 0xadc043812f0166 0x3ac23b84d1155a 0x29bc3e14b67853e)) (q (w 0x2d9c3e387cb0f9a 0x1a1a5b3cae1174a 0x2e9615b8aad025e 0x14dc5968f2108de) (w 0x202c3a087090ff2 0x2ed64f180eb08ee 0x1b345fac0b50921 0x1cec4c685470712)))) (q (q (q (w 0x2ab408584e91996 0x2b845da873709ea 0x26343e146cd8992 0x13d436687cf15c3) (w 0x302c3cc46cd96ce 0xd942a74b678f72 0x3984046861d174a 0x16f4372871d155a)) (q (w 0xc7c6c7871b0a6e 0x278c41d8ca516ce 0x11dc3668ac9011b 0x9d21b2c4c901d6) (w 0x2722366c21b050a 0x74325851306ca 0x20ee53f81fe86cb 0x6ac29b82570ec9))) (q (q (w 0x2db43c1878b0e32 0x362c48682b510f6 0x2a340a7831d13c6 0x7432583650c92) (w 0x382c6718eca8ecb 0xc7c1ea87b89393 0x1e4c64b87bc87ab 0x5e40c28254951b)) (q (w 0x9561ad8e971b22 0x2a3412a85bd07a9 0x1f2c64d8c9287ab 0x28c248836d07aa) (w 0x163c25d897d14ce 0x26dc5fb8e0b0466 0x1d9425d88671dde 0xd9400e864b09a2))))) (q (q (q (q (w 0x3ac23b808c87ab 0x18c4175801d0c96 0xf541b280030992 0xd9629b8742811b) (w 0x1ef43fc87df0f52 0x237c3ee43d59016 0x1e723a1c7bb0fee 0x1d0c4ce85d51486)) (q (w 0xf544d88a83179e 0x2d823a1c01d0c96 0x210c68c8c6d06ca 0xd9611d85170a32) (w 0x1e643b2c5bd17b1 0xa5c62182c491bf 0x302c3c087a1018a 0x314526436586ca))) (q (q (w 0x1e3c3fa8a439dc2 0xf543a188df06ca 0xd96046801d0c96 0xf563d88a9d0f69) (w 0x19ac3a1c1ab1265 0x2ac5ea861d149b 0x16e44aa82b706fa 0x1e4c3fc87df1022)) (q (w 0x26c43ba87410e12 0x39c461182c4951b 0x2a7614b8a6f018a 0x1fda5b3c5d50bf5) (w 0x114c5b38791153a 0x2ac2268928953b 0x2c1c51685fb0652 0x3142ea82c5056e)))) (q (q (q (w 0x1d743c387d70fba 0xa5c54e86f10e52 0x2a0c1ea8297151a 0x14ca516c01d0c96) (w 0x27543ed4a9d88a6 0x28b45b3c78f1016 0x3a516c01d0c96 0xc7462c822b0012)) (q (w 0x1fe40628297058a 0x2ed611d87930f7a 0x1ec2605cd6d1085 0x308e3c18c0d93aa) (w 0x19e433480130779 0x1784299845302e6 0x14dc46680138bbe 0x1d3438c878b072e))) (q (q (w 0x31b21dec45313aa 0xb1418e8c590456 0x1e1c3eb80c5052e 0x8ae11d8c23077a) (w 0x1e3c3fa8a430f71 0x28b45be8bb50456 0x74325836503d2 0x268415b422b811a)) (q (w 0xef614b895506cb 0x1e9a334c7bd1022 0x2f944ce879d14de 0x174219474d9506) (w 0x13243a682eb0c62 0x19a41ea82970b9a 0xef43dc43d58992 0xef626483d51012))))))) (q (q (q (w 0x5f409e813f091d 0x4fe004802a827b 0x1b1427581271481 0x31c409f851707fa) (w 0x35c44cc87a905d6 0x192c40587bd0ff2 0x2df46b6813d0476 0xf5600e84c9011a)) (q (w 0x245438e87510025 0x114c1cb85bd1332 0x192c5f285bd0646 0x4c3b287a48027) (w 0xef41ea80eb11be 0x4e00e822b0c96 0xf5628b83fd18bd 0x4c1758c71027e))) (w 0x8ec5be8d6d027a 0x192c11584c9077a 0x9c08d003a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1049465171914481850),(2,113261375897751),(3,8855392028464025632880),(4,113261375897747),(5,113261375938718),(7,131952268165232),(8,3136270773695704776708),(9,631424684154303630751506694326),(11,188186834760201105790816354310),(13,136904634491092),(14,9445881520548904394965),(15,117658147291287),(16,986407080079646870),(21,10872832137),(22,10872873106),(23,11208507538),(24,13355991186),(27,11953868503918762827842),(28,213310087954441),(30,11275534473),(31,13423018121),(32,13423149193),(34,15089778950057228369924),(35,15906611389),(36,47832917008409),(37,1144050660432199899),(38,6107619398),(39,1062978720179380399),(40,56630956449865),(44,13691617436),(45,14942214005766452543494),(46,129758010237125),(47,8523571255),(48,8523669551),(49,10872938642),(50,11745378450),(51,13892862098),(55,1085494518957400233),(56,1144051209248342203),(57,8486321991167827730473),(58,1144046262183968822),(59,507921),(60,1080990364607701016),(61,62129789821001),(62,9187564043225441697945),(63,7248076835),(64,15503769763),(70,77078208514929642358390966),(89,10182981046451145187346),(93,129206039650474),(94,136903896236219),(95,5152311451789907329214400867582106),(99,62129789829167),(100,423386199232012319),(101,10256632915856673923090),(102,10256777031044749778962),(103,89071113412759),(110,1080990368768450646),(113,819742003801809042),(114,963857191877664914),(115,963870386419859607),(116,963870386419851410),(118,1153058408100077721),(119,423386197419933721),(120,25692219484141622464217094),(121,46730922082312),(123,9371909876326364856405),(124,75264192600710593008705704),(134,1117025214377279707),(152,11207688247),(154,56221839725553345283408008),(158,118761551306910),(159,927837191622869129),(163,255041340459959037874340413444),(167,1080966177365360752),(168,85232627959588627222331413),(169,572008835561701407),(170,69822679760927),(187,6308470809),(190,10805821596),(191,10805821592),(197,8892389113699948421276),(198,319523),(199,1044962120431952041),(201,102266259726501),(209,1044962120431845522),(215,8523538512),(218,71335294173751263377039523),(219,11275640994),(220,11544076450),(221,8634076146023695605907),(223,56627667738659),(224,855785096552456355),(227,9409386978912889161430792830281159425619870662660),(229,10846928735012546469922),(230,10847144907794660253730),(241,819750800968704162),(242,1035923583082487970),(243,574473698252265855907775398024),(247,2751774728),(248,62125158744072),(249,67103500542409780936261790),(265,60452526489191761144406070),(270,855786745148760218),(274,90068884536773368699199514),(282,1342104578082299938),(283,4161159213),(285,1148547112294113455),(287,126457461932231),(288,8634080632029593223327),(292,9445818460806795608232),(298,32039854912976556292087829),(299,62129655570479),(301,729663412506599535),(302,128658297020563),(305,72846340749794557503545480),(308,16107577515),(321,11216124826914795126824),(326,97318457409704),(327,131953275027628),(328,131953275027624),(329,76774390441858018972123294),(345,486442641329258517),(348,6644072468),(349,1035948325181489338),(355,11208220727),(357,423386199433158681),(381,3959767066),(383,1085496716369977517),(384,3800452665382795665433),(385,8523359645637190901918),(386,1053942376886517854),(389,1369155862324903968),(395,1548474),(396,74961296981947241467150484),(401,900812291699433544),(408,118477608298068373619736582),(409,117659959255191),(410,963886880704323638),(411,8634067138824910356628),(412,8523309087),(413,616564568016525613482655465634),(423,139650796044470),(424,1121514519010992287),(430,8892389109851255054537),(434,118761550553138),(435,495452589698621507),(442,115708965659177771275718529090860410257412),(445,46734747738185),(449,3652847186496551706628),(451,14832795821),(452,13691846853),(453,139654621216831),(454,67405768890801585246396594),(455,1080992568865448047),(458,6912884795),(462,8523751527),(463,138849496527483489941546202082566601834502),(464,129208120066218),(469,117661570236615),(470,126457663258823),(471,126458200129735),(472,126458200178887),(475,999917878961782937),(477,46734143701000),(479,14647124667723489001476),(486,17115737490069793696729305591088021508),(489,8892393612350565425328),(490,9408897943914719699106),(502,145655974592827369775372087065332959723524),(505,6577340475),(515,62129789575237),(518,136354878259308),(523,9445818460806661603504),(525,1121526613773295805),(527,8670969634171584471212),(530,9445854494552153727129),(531,62129655504975),(532,8523489359),(536,846779546229661850),(554,12396716465226540220488),(558,114912791199944),(559,131955422773452),(560,131955422757064),(563,72544109439018734414512264),(570,1825629815405912105754700181192708),(572,315812612174597920999439743318107105574916),(575,5839167493),(587,5704704025),(589,819753550150434983),(593,129208120033446),(596,569519521534910338388012220568),(597,75263565298804501731590297),(602,100065759371318),(617,33249445018061266142060594),(620,18777536133840748833604084854390128646),(624,140202632241311),(627,77076621901253179587313718),(646,69824827506767),(655,139652943790294),(657,139652943757487),(660,2251582701816766806387677150183430),(672,1144042955796766823),(683,884741),(707,10872873109),(710,614090803631948688221258956975),(716,495455339820146730),(724,954873079749312593),(731,7181344845),(732,876589),(735,1144016572148547710),(736,828762948696817810),(737,7584202797),(742,16108069098),(743,129205368479907),(744,15906717853),(750,118761685246007),(767,129208187412678),(768,62129655382057),(772,67103500542409780936302778),(799,69825901346863),(809,14351864145614343290884),(810,14462751801482010001480),(811,999919526551707795),(812,128658296987795),(813,14647012050793696116740),(814,14794586003383372529668),(815,38219686411669016857175189368389943432),(816,968391031027605652),(817,572019281995948105),(818,69823657405488098287272086),(819,132507057873052),(820,72544183289050922399219824),(821,14315015698961427202052),(822,140204377506014),(823,14794640053176776130566),(824,14942204997467551956996),(825,3186987),(826,14351918195407746891782),(827,1153061708111864023),(828,14610172612439680614406),(829,3219733),(830,3219755),(831,696325),(833,3219787),(834,3252501),(835,1703885831416500806030362813710340),(837,3252503),(839,3186971),(840,3219739),(844,3252519),(845,1053959971824083030),(846,10441334570166161858626),(847,3285329),(849,1121523865060974745),(855,986391685037899923),(858,1121514519010205719),(859,671779),(860,2711877),(861,3318091),(863,1121514519010754706),(864,102265454215226),(866,71032730830600308826693819),(867,92369849565224),(868,126454710026342),(869,139650191573033),(870,8670825494791568302246),(872,128653733281898),(873,60452489771349496616861758),(874,16644325522),(875,8560050449808729636913),(876,1400997),(877,17114316832),(878,119860593516741),(879,100066430959670),(881,64382716206256697879199880),(883,9187528014428490023111),(885,6107602964),(887,1148538315932655799),(889,8117526769666905833618),(891,15906439365),(893,103914050592914),(895,116559105376340),(897,508966138702258249),(898,579387977797812130688010534940),(899,1148554810351927391),(901,995399983804268701),(903,118761685532818),(905,127008760938642),(906,17113276448),(907,9187564043224971853982),(909,56628808704041),(911,129207784521901),(913,3959873584),(915,483369),(917,1121523314298650777),(919,1121523315104096440),(921,2088985),(923,71032620136623418419798216),(925,8670987650769654341845),(927,8855495625552529318092),(929,14351958748145828020228),(931,8707921669113555181723),(933,968378385838825619),(935,574474002033391397288128356515),(937,8523669583),(939,9371999949419229659262),(941,89620667891861),(943,1148520721666203814),(944,1121528812796190873),(945,69822948237350),(946,925737),(947,1220663),(949,981897980142665818),(950,1148547112294113439),(951,47834259382342),(953,6308487193),(955,113261375971486),(957,113262516822174),(959,7859114700806605160595),(1038,8560329690579088072873),(1039,972895730301067417),(1040,1116993324109840424),(1041,14462598659850004201478),(1042,1582191371073917402547305542893572),(1043,2089281327771555914135819929124868),(1044,1121523315708190921),(1045,69826370822199),(1046,1148538865957069002),(1047,1148547112361484495),(1048,2271830445472209030955562512285702),(1049,1459212463790161989),(1050,1541626551262151142884897198227460),(1051,1121514518205628585),(1052,696345),(1053,70124560546195812633591944),(1054,14499483139698522718212),(1055,1080992569067528389),(1056,7382818854),(1057,9408767321931125080118),(1058,393241),(1059,15772475570),(1060,1153058408100339881),(1061,999920078253678739),(1062,8154316667325106069658),(1063,8523595807),(1064,140202162479263),(1065,117657945423934),(1066,1117019164847726677),(1067,8855401042256591568966),(1068,574469769870617971911373930660),(1069,140204444623070),(1070,7382851658),(1071,508967238213845034),(1072,62129789820970),(1073,129206173786275),(1074,14832795845),(1075,1121518367436087446),(1076,1769969080590188548),(1077,53882177364018),(1078,7584145453),(1079,53881774612516),(1080,77077101642724076804096151),(1081,483364),(1082,968391031363518614),(1083,9408924974309852274895),(1084,1040449725718405270),(1085,409605),(1086,1085494517279801510),(1087,131953878958192),(1088,6912770089),(1089,1148538315932745878),(1090,118761684787223),(1091,7969961783585560518706),(1092,1085496715363246236),(1093,1153058408234655928),(1094,1121523864994226360),(1095,1148554810352017561),(1096,1058466323385409690),(1097,9445854489053589078169),(1098,7584145444),(1099,4161200166),(1100,8523276326),(1101,5),(1102,8523472958),(1103,1153058409979510985),(1104,109408789782626),(1105,1153058409979633880),(1106,1040455772562374814),(1107,1044962122311327945),(1108,140754602877135),(1109,8523538494),(1110,1148521271623344282),(1111,1044962122311065769),(1112,1148521271623344298),(1113,6912786470),(1114,62128715800601),(1115,9445818463005818986669),(1116,116559172567189),(1117,843781),(1118,69826572312638),(1119,69825901346895),(1120,4746626129072367216168775810498707),(1121,140200483880992),(1122,1144031967324880980),(1123,8707921653169563066538),(1124,828762946816958503),(1125,62128715800608),(1126,495452590436966473),(1127,67405768890801585246396563),(1128,1157564758922961065),(1129,136905372803077),(1130,8523595831),(1131,8523538487),(1132,1121523864993988761),(1133,8523726903),(1134,15704367109),(1135,100066833342518),(1136,127008760193063),(1137,64986552030362042941857945),(1138,1085494518957547686),(1139,968391031162069145),(1140,8560329705973458780318),(1141,999917328803635350),(1142,9372067505057135509588),(1143,900819986737152054),(1144,463918595677020185),(1145,1044962122311327951),(1146,1044962122311000227),(1147,70126220762173494508462216),(1148,149742188193616512539712136254334768824324),(1149,21103766325435267874733969002140401670),(1150,59380205264969),(1151,5704663065),(1152,463922444504809545),(1153,5704925209),(1154,5839167513),(1155,8523276310),(1156,1035932929870848162),(1157,40134926082070),(1158,507929),(1159,3355680793),(1160,4161200150),(1161,5838921759),(1162,62129789829193),(1163,3020202016),(1164,7583637536),(1165,391858252256043033),(1166,8560329629548071542806),(1167,3691298838),(1168,385063),(1169,14499438098204019703812),(1170,846779545692692634),(1171,1117021365885010005),(1172,2292105426830165765949484571869188),(1173,210472778778042695788045320196),(1174,463924642386993193),(1175,8560262138234816569415),(1176,47832715681817),(1177,14351958748145626693636),(1178,1153058407294886057),(1179,6577299529),(1180,34087612244005),(1181,8892389109847899226268),(1182,1144031965580017722),(1183,986405429872664729),(1184,62129655324720),(1185,131957301944532),(1186,8855491107653075984456),(1187,69826169856070),(1188,128658296946850),(1189,8523309081),(1190,8523571259),(1191,4746633558828223189341617905713308),(1192,1121523865061089433),(1193,1040445327000658083),(1194,15435915332),(1195,1044962120432017571),(1196,127006882062499),(1197,3959873558),(1198,5839167508),(1199,9187302805307043135638),(1200,876580),(1201,69826572542046),(1202,1035941175671111782),(1203,995400533492850834),(1204,6107619408),(1205,62128514588745),(1206,5839167556),(1207,13221372007),(1208,5704925257),(1209,62129789829161),(1210,423386199232012313),(1211,770073),(1212,8560262141533687939208),(1213,463922444504834121),(1214,12483739668),(1215,6577340471),(1216,60480052191267),(1217,1582161660512826952449269436645382),(1218,65289927183393321821347976),(1219,129758144553162),(1220,409641),(1221,21103583754033739709358545163446697988),(1222,7584071753),(1223,495452590436704297),(1224,1121515067961434281),(1225,981904030073307208),(1226,1040415),(1227,1144046262184214612),(1229,1049465171712974946),(1230,7248601129),(1231,128658296758419),(1232,118761550553109),(1233,118761551593629),(1234,450596),(1235,62129588461638),(1236,9187446923243293974664),(1237,981903480318427332),(1238,1144051210657792216),(1239,12483739797),(1240,15705358435),(1241,7896044216645155479575),(1242,1044962120432017583),(1243,100065961246871),(1244,7584104516),(1245,450580),(1246,8634031051746929598548),(1247,102266125508775),(1248,57430765657770605566156870),(1249,109411541172311),(1250,7969822190145161461810),(1251,999917328065355935),(1252,8191340775806986453144),(1253,1148554259388391598),(1254,77077581330134735391252643),(1255,1153061706769293471),(1256,6107619353),(1257,655385),(1258,7583899673),(1259,1121523864993865881),(1260,60480052453449),(1261,8523726907),(1262,1121517267924459668),(1263,8560329705966277419090),(1264,8560329705974331457736),(1265,12483739699),(1266,69824290562080),(1267,1153058409979502793),(1268,62128111820870),(1269,5704851476),(1270,62128984334409),(1271,62129319878729),(1272,837767947586076827),(1273,71032767728592055201939643),(1274,7584202832),(1275,7583637529),(1276,1040453574143418569),(1277,11946778787),(1278,972894627433340969),(1279,15168135351),(1280,7584178217),(1281,9187406393047214530718),(1282,9187523502580377649304),(1283,6107603017),(1284,8523364145387386757278),(1285,9445818460806795616425),(1286,140754602647727),(1287,51681946034245),(1288,32439284416550),(1289,3959873574),(1290,59380540809289),(1291,77078171643961692502270139),(1292,62129588461641),(1293,1148554810352271576),(1294,1144036913717919918),(1295,75264229422133447861936277),(1296,8744729585569251147958),(1297,72846488539936973401940144),(1298,1040435979809480854),(1299,579423041849175361789776740514),(1300,8523251547150365376681),(1301,981901272838471763),(1303,954876382378442836),(1304,140202431144126),(1305,1053958868621434964),(1306,7010587003510207103145),(1307,69826169856094),(1308,8744598961936791732378),(1309,136355147202728),(1310,9187383865151929393302),(1311,855787295844130979),(1312,1080993118420090992),(1314,1153058407294771353),(1315,47832447107097),(1316,51683154124870),(1317,483359),(1318,1764775156535430752814065325752324),(1319,508966135212163119),(1320,14026522656),(1321,51682885541955),(1322,140754602672223),(1323,1067481766225600674),(1324,15167824019),(1325,8892375600151548895408),(1326,9187383865151929393300),(1327,8670969634171249090758),(1328,1062978720179642575),(1329,1062978718501462174),(1330,1679549),(1331,12483739684),(1332,8523251548799699968169),(1333,127558852403363),(1334,128656686538949),(1335,508965588677877833),(1336,7584104484),(1337,8670951612625645363363),(1338,8043600154838470156311),(1339,1004420376862843026),(1340,65289853509026811628535944),(1341,1004420374849577106),(1342,9482711950605160300746),(1343,12483739813),(1344,69825297080375),(1345,16108044397),(1346,7248633924),(1347,1148554810351902895),(1348,102266796236894),(1349,15906152610),(1350,4868357730335917194824214207365170),(1351,131953878958138),(1352,508966138702258250),(1353,139653681234029),(1354,8523595835),(1355,6308888601),(1356,1004420376862851223),(1357,128107803115717),(1358,7583899680),(1359,8670879544034813395106),(1360,8670987650768714547362),(1361,3652793136153727483908),(1362,30830375736082308503060484),(1363,1085494518957285542),(1364,128655075156022),(1365,423386198426705945),(1366,3959873562),(1367,279798931323641768027426439172),(1368,8560293671679284551816),(1369,1062978718233125037),(1370,34088820334630),(1371,139652608213087),(1372,51683154124822),(1373,981902380738797652),(1374,126458199302230),(1375,126458065084500),(1376,5704925261),(1377,569483248557709473859642834972),(1378,151099661696032835897648551077282467414022),(1379,5704736793),(1380,1121515067961319577),(1381,1153058409308422345),(1382,1153058409308397769),(1383,1144016572148334655),(1384,15121510078609214046209153087049875460),(1385,1153058408301519001),(1386,1153058408100192409),(1387,1153058409979633848),(1388,1022421581367271574),(1389,9408839397118221500575),(1390,62129655324713),(1391,69822948237334),(1392,900822187639554106),(1393,7583809577),(1394,13459975101205300746142956716715720708),(1395,1080992566852010065),(1396,15121652085187000624538223610226065412),(1397,3959791657),(1398,7932955736791659724953),(1399,6308864073),(1400,1712222),(1401,2089281327771039405301756061679620),(1402,999917878961954969),(1403,999917329071923353),(1404,11275329595),(1405,1153058409375523029),(1406,900812292034904104),(1407,633898146602668144122588954794),(1408,1044962122311393487),(1409,128657827389637),(1410,128654135623748),(1411,7584202829),(1412,17047027771),(1413,8486466146493447602262),(1414,5704663069),(1415,5704736797),(1416,770077),(1417,53881908928562),(1418,17114316895),(1419,51682885672982),(1420,129758144077987),(1421,7010605019008362463400),(1422,1153058409308299417),(1423,62128715833376),(1424,1044962120968724638),(1425,113812272791734),(1426,1153058409308414153),(1427,72544183153916538587537493),(1428,1040463),(1429,16644915299),(1430,6912884791),(1431,1040449724912705686),(1432,139650259116158),(1433,1153058408234410137),(1434,1144031967324389459),(1435,2089303612203088261587729672962052),(1436,14499523693536048365572),(1437,927837191354384408),(1438,69824827531286),(1439,1085494518957662409),(1440,1144014369366753362),(1441,696339),(1442,1121518367435841689),(1443,10182981076687983411221),(1444,51682885197843),(1445,120960977592474),(1446,69825095983126),(1447,75263823580189798806503448),(1448,127558852436134),(1449,1121515618521759768),(1450,9150544397105931665432),(1451,112161730027669),(1452,1117021365884412015),(1453,51682885148691),(1454,75263565060082927369904178),(1455,1117005968963780754),(1456,927837192025522216),(1457,116558433779774),(1458,1144030863786229810),(1459,1080990367829131366),(1460,66498779238544706291056787),(1461,6912581673),(1462,17),(1463,3959660569),(1464,10403119253),(1465,855785096552505507),(1466,1040455772025577647),(1467,120960977551519),(1468,1022439721631121555),(1469,423388398255300637),(1470,15772115107),(1471,15772082339),(1472,15168102547),(1473,128106796474565),(1474,6912884786),(1475,70126220681059766974955570),(1476,1121523315976626377),(1477,51682885673030),(1478,109407715909717),(1479,927841590474686518),(1480,900812292034797608),(1481,8707921659766834159771),(1482,10256777031044749778965),(1483,51682885574723),(1484,12961514578031085517010171115945902084),(1485,10182981049200192692242),(1486,8191340774156578160792),(1487,8191345281055881461912),(1488,13624737989),(1489,1053942376886542399),(1490,1703885832625611192164920886083588),(1491,1121528813870317752),(1492,495452590168531014),(1493,69826572542014),(1494,136902687924377),(1495,7181320242),(1496,62129588314185),(1497,139650191056955),(1499,1342130966160039973),(1500,85772108750997),(1501,51683154108442),(1502,990910679572381794),(1503,126458804109511),(1504,8486506695384983208086),(1505,1044962122311000233),(1506,2693386778093149011972),(1507,204819),(1508,9187518980837935972488),(1509,47833655304214),(1510,30239925592086),(1511,126455112368230),(1512,954863186761908283),(1513,557092),(1514,884772),(1515,69822679760918),(1516,884777),(1517,855786745484386458),(1518,9371630605862884007959),(1519,819738700769837106),(1520,819738699293483032),(1521,6107602969),(1522,1080981569588224086),(1523,529895767690480992709749555352),(1524,14966595740),(1525,8892371093253722284185),(1526,860289795624386715),(1527,990909029500002451),(1528,423386199433338905),(1529,1080977171944816749),(1530,972894630654976147),(1531,579423041849193380587272323224),(1532,1121515067961442473),(1533,1724175665335251857456874462953476),(1534,1080952980809261081),(1535,62125158744100),(1536,1148539964663218358),(1537,7969822187946138304648),(1538,62126366842921),(1539,1466388),(1540,5704851481),(1541,77077101602181233924915254),(1542,900819988615970841),(1543,1153058408301404313),(1544,1121517267924459716),(1545,1751954682080706564),(1546,450601),(1547,4899495972),(1548,1004406083547381919),(1549,69822679760934),(1550,1067475172176011466),(1551,507933),(1552,999917328266371222),(1554,1486237360290619461),(1555,6936818042710168133714),(1556,999917329072120009),(1557,7379535382584979341370),(1558,9187564044323074261144),(1559,409875400349900825),(1560,140202632241327),(1561,119989503541441444655972356),(1562,1121523315305283753),(1563,1148554810352263384),(1564,3959873568),(1565,12396716472922987364384),(1566,1541626550355567458638367574507524),(1568,8080520683830811902106),(1570,12550823990),(1571,1085496717980688557),(1572,495452590437032015),(1573,8670825501388973662362),(1574,8744743082623365390483),(1575,131956563591277),(1576,124259311214779),(1577,140202632241335),(1578,131954214576300),(1579,8191322751511396016295),(1580,140202431078590),(1581,8744612477683811827868),(1582,6107619350),(1584,1564697),(1585,5839167561),(1586,69826169856062),(1587,972895730300821651),(1588,2416156697),(1589,69520023853916902279889046),(1590,927851486079336520),(1591,1153058409979240617),(1592,534854781291855223646099546248),(1593,8560262144282467025032),(1594,15167840403),(1595,10323003935430875534498645089957017381335975641092),(1596,990912328102273171),(1597,140754602614959),(1598,616563659809352239834249511062),(1599,12684984469),(1600,65289410679062857648423062),(1601,1121499123834806441),(1602,122060489261253),(1603,8855491114250145751124),(1604,1080985971058180305),(1605,136355146203204),(1606,594281344155407496812338331784),(1607,8634062631925674623125),(1608,4300366046146007574679324675637276),(1609,7248601156),(1610,66196289538246060597887139),(1611,3959873561),(1612,102265051635863),(1613,131953878474810),(1615,8191340768108593004690),(1616,860289795624386711),(1617,102265856147493),(1619,1053964373293908122),(1620,53881573171255),(1621,572015983461064777),(1622,584377218714082317750443999394),(1623,13221372002),(1624,70125667467950870230540484),(1625,69824827531289),(1626,97318457401512),(1627,7583998025),(1628,14027415752),(1629,1080992567792042070),(1630,118208372924567),(1632,1121523315976249510),(1633,119860459299015),(1634,8707921659766834151596),(1635,2285845),(1637,986405430141468826),(1638,819742003801809045),(1639,999919527357005975),(1640,9408825884121323061434),(1641,67103315993896003271114898),(1642,75264155603631956639121576),(1643,1144046258962169919),(1644,130306423758996),(1645,1148554259388358830),(1646,9371999958214516793416),(1647,7932955736241568293017),(1648,12684927138),(1649,121510733455532),(1651,1044962120968814750),(1652,1044962121036144806),(1653,1085494517682479270),(1655,7382851626),(1656,9371765728147973791806),(1657,1058459173606678686),(1658,140202632208559),(1659,1148554810352115913),(1660,1121523865061089449),(1661,1121513418693992617),(1662,1121518367436087494),(1663,136901614297225),(1664,8670969634721742938284),(1665,990909029164490899),(1666,136355348529320),(1667,8523224525002509721750),(1669,8892393620597372215465),(1670,9408879910273146044591),(1671,117661771563207),(1672,1040449724912836774),(1673,127008827957394),(1674,72544109294885952004866184),(1675,8523395679382414934174),(1676,963883581633183830),(1677,8523364145386782736542),(1678,999917328065290387),(1679,1144027566728003710),(1680,9445818463005819003055),(1681,7932955736241568268450),(1682,7010591510957521100953),(1683,140201625706686),(1684,1040445326866325670),(1685,7010587002960048496790),(1686,972894630654967954),(1687,7010587004609718722710),(1689,9408879931715770310831),(1690,9371909859830469214270),(1691,74960411403111618080719010),(1692,1148540514955804839),(1694,9408879927317589729454),(1695,860287595661549730),(1696,999917328065044627),(1697,1058473471284797641),(1699,119861129420868),(1700,1053963273782206618),(1702,1144019320927740062),(1703,842270998262964375),(1704,136353267695774),(1705,7600842277073078550631),(1706,62129588461609),(1707,136355147202628),(1708,1117010367547113534),(1709,140754602909903),(1710,1053962722549948575),(1711,8855491124150649929782),(1712,8633932013240480686234),(1713,1148531167496429731),(1714,15503605923),(1715,102266796572730),(1716,1044962122311262411),(1717,139654621479007),(1718,1148538314053402783),(1719,1044962122311000235),(1722,1144046261109653599),(1723,75263712913305982071062686),(1724,1035945570563047519),(1725,8560329694978141315230),(1726,4868357730940675342645540307820706),(1727,116559507521573),(1728,8523251546600273993878),(1729,963886880972759098),(1730,12818833502),(1731,1080981572541087827),(1732,131951596798014),(1733,126454038577214),(1734,136354878259268),(1736,4161232922),(1737,140202632011931),(1738,972895730300895381),(1739,129207851212949),(1740,102265185853589),(1741,1144046259230531642),(1742,1144046262184001594),(1743,1144046262184001704),(1745,71333560125763489681965218),(1747,1062978719843868847),(1748,9372026979813220671550),(1749,1148531167496462499),(1750,7969961827023786885278),(1751,9372026982012110307454),(1752,139650460352638),(1753,1148538865956937887),(1754,120960977461407),(1755,122610110759111),(1756,15503679651),(1759,14832697541),(1760,139654621692134),(1762,7969853728537095381128),(1763,8670965130571285889173),(1764,10872905879),(1765,1040456323392266386),(1766,72543519089162431065505938),(1767,8191322755908301471890),(1768,128653061865505),(1769,1040455772025512107),(1770,1144030866068144254),(1772,542280003897311731716694786211),(1773,102265856557114),(1774,75264155603635255375331496),(1775,1153061707239088287),(1776,1053968771004227646),(1777,65289041739672835490742408),(1778,4787176090580609573917170106278035),(1779,136351924600858),(1781,1148554809815318745),(1783,70730351792736861527957666),(1784,8707921659766834151599),(1785,136355549888580),(1787,927846539149631651),(1788,74960411403111618080604310),(1789,8670942610373790326962),(1790,1148554258247311547),(1791,102266796236910),(1792,13893034163),(1793,8670992119180412764308),(1794,8560329705973794463902),(1795,70729171052474814881349786),(1797,999919528095088794),(1798,1004423127924138158),(1799,9408897943914786971846),(1800,8707723493685574607012),(1801,1121528814004437189),(1802,7600896323567142273179),(1803,100066832859173),(1804,1053959973032157290),(1805,122060489162949),(1806,837769594772381754),(1807,16644374587),(1808,16644522152),(1809,140204377505982),(1810,8523413688832585089170),(1811,1080963974650716214),(1813,986405430275440794),(1814,1062978719843737773),(1815,527423211493718783650184741012),(1816,136351656140851),(1817,8855473085561676226654),(1818,954863182198333499),(1819,1080963973643755579),(1820,1117019163639373865),(1821,69521130789177803707940946),(1822,69520614145177476433330230),(1823,90068884536773368699174938),(1824,1035920280856084512),(1825,954855490180751444),(1826,69521130654043427144712274),(1827,614078712491936917093268881560),(1829,1035930177400258623),(1830,1053944578661408874),(1831,1035944472729141307),(1832,7600914343464887763102),(1833,12818833495),(1834,963872580543479866),(1835,7896161336632336359482),(1837,140204444623038),(1838,131952670539835),(1839,126455112319035),(1842,8523251547150365376687),(1843,1058450378587398298),(1844,1080992565644558390),(1845,8117553799512148492474),(1846,126454038577246),(1847,1035927978377003071),(1848,8855491107654753665118),(1852,1080992568865448030),(1853,8634031099579511013482),(1855,1053942376886517823),(1856,9372026979811073187934),(1858,876585),(1859,16644915368),(1861,8634112146777865838632),(1862,7010555477762724143267),(1863,990909029500354713),(1864,1058470171944542381),(1866,954863186761891894),(1867,4161232938),(1869,1117013116661809307),(1870,1062978719373877406),(1871,1049460773398061206),(1872,100616186830999),(1874,8855491107651935109226),(1875,8634112156673470488634),(1876,9187478466035623321762),(1877,1486240109874995269),(1879,6308888605),(1880,4161118249),(1881,7584145455),(1882,6913015815),(1883,963853888912842807),(1884,5172631010476250655314609458978974),(1885,495452590436917327),(1886,1053954476615155858),(1888,972895725535346743),(1889,1153061707037761695),(1891,126456052408487),(1892,8634067138825112166552),(1895,3136257261247286870022),(1896,118208372875415),(1897,855786745887121574),(1900,136351656140826),(1901,7896044216647840079896),(1903,1121528811856789657),(1905,1121528811856781465),(1906,69826169856059),(1907,116559507521595),(1908,9408681751889541669027),(1909,1058448727709048926),(1911,616563660990087993334540337338),(1912,69521425968616984666505402),(1915,59380809244745),(1916,126456320819302),(1917,8855491124150649340006),(1918,8523538491),(1919,347126898681471153537009208638884063592604),(1920,69826169856087),(1921,1080980472224153687),(1923,970579147049783329211019296774),(1925,1144030867007455301),(1926,483348),(1927,5704925213),(1928,176617634212126636273123424154500696775275899987968150),(1929,131957301944492),(1932,770079),(1933,712735),(1934,17181958169),(1935,9408961006404466049108),(1937,616563659809334222686961025174),(1939,1080992568865448023),(1942,1153058408234557609),(1944,15906349212),(1945,1035920280856125542),(1948,1053968767917064298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2227489 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a0c696836d1925 0x3d449980388457 0xa5c0c082b70566 0x1ee4364817b018a) (w 0x1c0439c878f0fea 0x18c417681e90456 0xecc696836d00ba 0x173454189b1098a)) (q (w 0xa5c1b2403984ba 0x39a4115cc930303 0x2a0c01c8ac9179e 0x16146a94039898a) (w 0x2fcc09f803108ce 0x35b41ea89650012 0x192c01c823b16fa 0x4c262808d003a))) (q (q (w 0x1ec438187ba8027 0x26ec3dc40399376 0xe654186690072 0x8ec5be83d50009) (w 0x1984051803884bb 0x1ef201cc4bb1c36 0xe425442b39376 0x192c428825d0976)) (q (w 0x4c2898867003a 0x30a44384039811a 0x144c43388510072 0x1e9a009c08d0026) (w 0x1ea43ce87a51432 0x29ea01cca8317b2 0x75417082db055a 0x145c28c86411ca2)))) (q (q (q (w 0x1f3c14c8a8c811b 0x267c4b3864884bb 0x2a72170c4e309d6 0x97454887dd1ba2) (w 0x2a0c17083e916ce 0x192c01c82e7011a 0x234629801d0026 0x192c009803905ce)) (q (w 0x7040324039803a 0x145c28c86411ca2 0xb86629800284bb 0x17424880b504ba) (w 0x132417486310b12 0x192c00985cd0072 0x31646054039803a 0xafc1a1823b16fa))) (q (q (w 0x7543668ce284bb 0x190439b8e511cd6 0x162400185170a32 0x192c26482e90c62) (w 0x75600e801304ba 0xd962c4808d0005 0x19241a583491919 0x15c23083af1c1e)) (q (w 0x7541b2803f173a 0x4c00e864b04ba 0x1c9c36043bd9c36 0x33d400244338d8e) (w 0x10cc1568c6b01b6 0x15c23083af1c1e 0x2dfc70d83bd173a 0x4c01c825d03aa))))) (q (q (q (q (w 0xc8a1dec01d0c96 0x397c5f284a5072e 0x21fc65685ad15c2 0x30404a849319c6) (w 0x10cc1568c6b05b6 0x31aa191c317036e 0x13a4219801f055a 0x2341918ba1090a)) (q (w 0x18c41de84f50c82 0x7412e864b06ca 0xe40ea801316fe 0x9441a48290811b) (w 0x13ac2ce85a10c92 0x12446968b711702 0x4c12e83170c96 0x324a191c9c9003a))) (q (q (w 0x386c19143658b5a 0xb9c0db862703aa 0x75600e801316fe 0x16b4191cf0d1bb5) (w 0x2405180951e22 0x187c1c484330922 0x39ac67184ed0e76 0x75428b85190e6e)) (q (w 0xb9c31381b7062e 0x2dfc00e825d011a 0xe3201cc0130072 0x2d4032408d8552) (w 0x1745b9849103ab 0xef626286310b9a 0x196401c84c51a59 0x39441de859d8026)))) (q (q (q (w 0xb8428b85190c82 0xe4262863100ba 0x7432585cd0026 0x19a600f82e2877b) (w 0x15240d0819d17cd 0x1b261a189ff0552 0x1b2443f89b11371 0xef4174859d06da)) (q (w 0xe467d801d0c96 0x2d46e643bd8026 0x1676245849109da 0xf6c03280b50211) (w 0x25416e46c98b3a 0x1b362488d2d055a 0x2e0429a8caf10fd 0x394436486cd00ca))) (q (q (w 0x145c28c8641027a 0x974262863105c2 0xe467d83bd16fe 0xb8600e864b0026) (w 0x1e121d8c3b108cd 0x42c6c8835b02f6 0xff418e851709d6 0x189467f83b118b2)) (q (w 0xef412e82e105d2 0x743258039098a 0x1bbc77740398026 0x97601c85130026) (w 0x2a0c696836d1609 0x9747548cfb16fe 0x2d1425d886701be 0x192c00980390a26)))))) (q (q (q (q (q (w 0xe343244013803a 0x3af200ec3430552 0x74191403992a6 0x17424584910146) (w 0x30d43188a830b9a 0x7600984c9174e 0xb74686801f1c0d 0xd0c4ff82a90a8a)) (q (w 0x2542b282de84bb 0x124469682ad1702 0x10ca170c0130c62 0x191c6b1834b0012) (w 0x4c2bd86231ab6 0xef60ec8d148763 0x368a01cc039193d 0xaac6b244338462))) (q (q (w 0xc5c2198b9c8d93 0x17341de82910d9b 0x33d41d8862d0c96 0x3a1d8c0130d92) (w 0x31b400486ef916a 0x15cc3118c7b1676 0x1cde28c851709ea 0x39440f08b511cc9)) (q (w 0x146439b862d0c82 0x1b2417083b10a2e 0x4c00e825d007e 0xb8641f863084bb) (w 0x190456c43b1974e 0x1cdc1d5862d0ad2 0x3524271882d003e 0x9745d083b1090a)))) (q (q (q (w 0x76009801d0d92 0x122c696838d0cad 0x3b0c63d884284bb 0xaa412e86271ab6) (w 0x97617482bf0686 0x8c414885cd1bc9 0x8c6653806d10b6 0x241d8c3491b01)) (q (w 0x25411885170a32 0x34b42768b71055a 0x1b240db848b0922 0x14c77f42318026) (w 0x356c5ce864700ae 0x1c5c377473798f6 0x14640048b3b18da 0x356c63d873709ea))) (q (q (w 0x1b2412e82310c4e 0x8c617382e90026 0x145c28c8c7909cd 0xafc1c48e1b09da) (w 0x9765d080130d92 0x39ac70a862718f5 0xe2402a84ed1996 0x97470d85170a32)) (q (w 0x7600e82311742 0x742a18b810e25 0x31c200ec0130d92 0x37143244231827a) (w 0x132461a80410462 0x237a118c01d0026 0x7412ec2b31376 0x2e9c61a84910146))))) (q (q (q (q (w 0x121c05044e78026 0x49c56d80e71096 0x74c01787378562 0x15ec316864b1a2a) (w 0x3a3a6c0131862 0x6ec5b086d11402 0x356c76186471b56 0x19c67346479862)) (q (w 0x210e6188649068e 0x14640208be918e1 0x13241188c351346 0x210a118c01d0026) (w 0x7432386230e6e 0x139c3a680131b72 0x216c00e8231007e 0x191e6db856e89cf))) (q (q (w 0x18b43258c8d03ae 0x34b23a6c57b186a 0x210e320838d0562 0x13d459d86ef18d9) (w 0x2bf2377c5190a2e 0x25dc3c948719402 0x1d3427a8e7110e2 0x4c01f85170a32)) (q (w 0x1c5a438c23109ce 0x145c28c8871150e 0x1f0a273c01309ce 0xa044a087b1180a) (w 0x21c6541814f15fa 0x1d3427a84e7003a 0x8c401f85170a32 0x192c56b48b58026)))) (q (q (q (w 0x254e1d5856e9267 0x192432182730c46 0x7cc27784ed129e 0x2666009801d1802) (w 0xa44366854513c1 0x25cc5c846cd8b9a 0x37ac366499f8bf6 0x1a400e8c010462)) (q (w 0x4c49988b51332 0x58c653423189ce 0xc8a4e4c6490d9b 0x8c42488a830146) (w 0x8c6009893309ce 0x8c461a89c91331 0x24cc00e88b51802 0x1bba118c4e70026))) (q (q (w 0x2e842428c7900ca 0x36e46f780131b72 0x24cc17084850992 0x30aa273c2310026) (w 0x13d40a788df155a 0x145c499803f0e9a 0x2ddc08584e709c6 0xb8426484851a92)) (q (w 0x4c499801d1742 0x283467342318462 0x4c313862905c3 0x18aa273c5190a2e) (w 0x4c176857b1086 0x26ec36f46ef8916 0x124405186ef016a 0x36e4118801d09ce))))))) (q (q (q (q (q (q (w 0x2ff459d44e78026 0x356c76181bb18da 0x36e411884c90c4e 0x1ec236fc0131862) (w 0x26ec3dd46ef9376 0x1a9460f86708e9b 0x1dc2cd81850422 0x26e4538801906fa)) (q (w 0x17ec2ed853505ea 0xacc377874d08a6 0x13ac310831d07d2 0x34b45b882b10cae) (w 0x12440518a83003a 0x1b7c2458ce30466 0xbac12e401989ce 0x1b7c24880a30032))) (q (q (w 0x66118801d09ce 0x15cc03bcec305c1 0x4c00c864b1ab6 0xd3413986468033) (w 0x61632186450a32 0x7400986270c52 0x63a12ec0190462 0x34b400484e78756)) (q (w 0x145c28c88710af6 0x6400e801309ea 0x2dc4653464784ba 0x6400e86471802) (w 0xc8a323c25d0922 0x2a0c051864705d6 0x64118825d0922 0x15cc0c28a1a84bb)))) (q (q (q (w 0x6412e83238c96 0x1da00cc01d0026 0x8c431386291ab6 0x13b41c440778026) (w 0x97463c81a284bb 0x36e45d085170756 0x386c00c883f0026 0x4c03b8c370032)) (q (w 0x39ac313818480ef 0x2e8400e801304ba 0x8c400c883f00ee 0x7400980770646) (w 0x1de28b89e08033 0x150c5be82b10e25 0x68e0098185908e 0x2294249809900c9))) (q (q (w 0x145c28c873b0606 0x6400988470a86 0x204139833a8463 0x30041d584a30ad2) (w 0x169212ec5430c92 0x22941d58dd30dee 0x97428b85190462 0x7400c85430346)) (q (w 0x6ec38740198026 0xea425d8db90346 0x76009851319fa 0x100465380551931) (w 0x1044e24231999e 0x4f40718cc10c4a 0xd4416b877b1c0a 0x211c3248295013a))))) (q (q (q (q (w 0x190c00e82310a86 0x12ec4338cfd0752 0x6600980190a26 0x49c1c68d490915) (w 0x190467380650562 0x15e431585170a32 0x4c6dc8019098a 0xc4233401d8346)) (q (w 0xcee0dd83238056 0x39c1f184890141 0x19c56481f7024e 0x314c0f1861f1afa) (w 0x1ac1d28ce911d2 0x68c00e8c310676 0x15e467b872f1b72 0x7600c84c50026))) (q (q (w 0x117c1f38cff12f9 0x122c24884ed0146 0x1b8c17641a3898a 0x15ac04e83c703ae) (w 0xcee67386210ad2 0x28454c8ac91609 0x15e4397833b0c3e 0xcee262836d1506)) (q (w 0x33ec29a89b910fd 0xdb409e833b1702 0x68c647848f09ba 0xcee26285790e5e) (w 0x15146b2819b0ad5 0x1464673833b00ca 0x15e467b801d0a2e 0x1e1219dc0190026)))) (q (q (q (w 0xd641af817b17c2 0xf1c128810104ee 0x66c0ac856d062e 0x35940cf86c9032a) (w 0x17341918c9f0a8a 0x338c653823114da 0x1cbc0d18c8f091e 0x38420acc4c50af2)) (q (w 0x19242e6831714fe 0x564091800919ea 0x323c653848f19c6 0x33dc00e872f0346) (w 0x6400984c50af2 0xb4432441598676 0xcec0ac8c0119d2 0x4c00c872f0af2))) (q (q (w 0x9543c24159803a 0x4044be8a67121a 0x192418e877b02ba 0xf1c671873b0466) (w 0x26404e8491091e 0xe94166819b005e 0x150c42385690ad6 0x134400e81590b1e)) (q (w 0x131400985790e5e 0x144c4fc401d8032 0x4e0098019003a 0x145c28c865105c1) (w 0x296c18840198026 0x137410c828708ba 0x204a00ecce309da 0x754267409d8b6a)))))) (q (q (q (q (q (w 0x1842080c4930916 0x74080415988ba 0x641708ce70c82 0x4c28b8519139a) (w 0x76009866c8033 0x151403341958032 0x93c62641a39ad2 0x15bc0f1828b0c22)) (q (w 0x49c2758437087a 0x338c6dc81d580ce 0x212c0d1421999ce 0xd1c673821909c6) (w 0x30c462981950c92 0x49c66540198032 0x2c84673838900ca 0x2e8470d85170a32))) (q (q (w 0xd1471140198032 0x4c4e58013032b 0x866009866d0347 0x192127ca650801) (w 0x3a1a12ac345119e 0x6410c82cd8aee 0x146445240198026 0x61400c42198a2e)) (q (w 0xb8600989ca8033 0x13d43f0898d102d 0x30143ce43118026 0x174409443238f62) (w 0x388219dc05d1a92 0x4c18885770032 0x3c6c0bc8ae487c7 0x14e449b852d0a56)))) (q (q (q (w 0x1de43f087fb1026 0x117e129870d0e8a 0xe2437b84130c21 0xeac2b7826b0202) (w 0xf8c67380130606 0x9ae18885190a2e 0x9ac671823308bd 0x145c27a83e319ce)) (q (w 0x19b4135c0130a32 0x126416243038026 0x1efc29c829f0c3a 0x117c3fd88130fa2) (w 0xf8e324831d19ea 0x10ca22fc06b0d99 0xd3401c800d062e 0x8cc1f1845f129e))) (q (q (w 0x18242778ce309da 0x190c305860300ba 0x4c18186490aee 0x18a181c26b0032) (w 0x1d3c03143e38a8a 0x1824324445f87c6 0x642718ba10933 0x300427344cf84d6)) (q (w 0xb9418c456d869a 0x366404f856d1a0e 0x333c275896702c6 0x192418180190026) (w 0x10f42b7431984d6 0x15b41a481d919ce 0x1ac4e4456d8c92 0x642b683188c17))))) (q (q (q (q (w 0xc0e13583030c16 0xd34600827312a5 0xc0c71043198c92 0x386c26780130032) (w 0x16342b4401984d6 0x150c10c80130756 0x1692135c5170032 0x1dec13786450c06)) (q (w 0xc0e2a183ab0946 0x146410c826b00ee 0x1de00c85430a2e 0x1694705821f03c5) (w 0x15dc30181630696 0x128c2b4877b04e6 0x190c00e88770756 0x642a180770c92))) (q (q (w 0x64289866c8033 0x48c65340778026 0x3416681d4843f 0x12f44db80e31c16) (w 0x345c1d484b7095e 0x144c6188c5310a2 0x75603b80190026 0x144c2718ba10c11)) (q (w 0x9ae0ea80191462 0x144c65389f10c41 0x100466842cd89de 0x133e27682cd0ac6) (w 0xea46008d1d0071 0x391c710458d8a26 0x329c04b824d0cc2 0xd241368dcb0c22)))) (q (q (q (w 0x1dec22e82cd099e 0x338c009858d1a2e 0x28c41358dbf09da 0x6428981d500ee) (w 0x75600c85130c16 0x30c436288511a2d 0x3882135c5430a26 0x169411e86110aee)) (q (w 0x338c276866708ba 0x4c70d849909de 0x150c43b851304d6 0x6600c81d500ee) (w 0xc3203bc3491a55 0xabc00582231b56 0x814126861083ab 0x11bc0e3426b8516))) (q (q (w 0x12942b085e90306 0x2f645d489611202 0x1d143868d5706e6 0xe5c409853f0ef2) (w 0x1fec3f0880d013a 0x4c6a882530307 0x145c28984f50032 0xa1c0ac41c78a32)) (q (w 0x3fe02080fe82b3 0x184411e82470d5d 0x49c0dd84eb086e 0x22cc2f48826859b) (w 0x11b4489839713b2 0xa5c4dd861d0116 0x204c29f87790e1a 0x1f840e38c530f7e)))))))) (q (q (q (q (q (q (q (w 0x4c00c87fb101a 0x17ac2f488248933 0x3c6c4b089d90356 0xa6430e846d08de) (w 0x1f843bc87450e1a 0x1fec409880d0a7e 0x4c24c87d10032 0x255404584748933)) (q (w 0xa5c4dd82b50c3a 0x203429f87450e1a 0x11dc2688c530f7e 0x4c00c8813038e) (w 0x379a23ac499092a 0x42c51884cf863a 0x2e62304c01309ca 0x24345258449089e))) (q (q (w 0xa6415b80ab0a66 0x1f443bc87450e1a 0x1824671823302f6 0x11d477884bd0f2a) (w 0x4c3f081c70032 0x3a7408041c78932 0x169c11e86108203 0x136c333845d089f)) (q (w 0x11d62778ce309da 0x126617181bd1165 0x4b42a881b31499 0x40449b85ad0cce) (w 0x1d1438685370c3a 0xa643f087fb0ef2 0x11146858d8c8203 0x1f8408683650772)))) (q (q (q (w 0x1f44080836d101a 0x20343f087fb072e 0x285c23a85130a32 0xc4400c810d1396) (w 0x40600981c70a2e 0xc461fe886307a9 0x1d1a0f9ce1b03e5 0x13941fd81190cce)) (q (w 0x1db46a8411989c6 0xee611d831106cb 0x19b21eac1c70026 0x7ca23ac0130202) (w 0x35420f9c10107aa 0xc7474b415982b2 0xff42d3820718b2 0x338c276866702b2))) (q (q (w 0x6400181f309de 0x40423a83d50fa2 0x387a0acc013038e 0x199c22e86110516) (w 0x4642778ce309da 0x64001815900d6 0x40423a83d50fa2 0x7f200cc013038e)) (q (w 0x131c24641018afa 0x15140324159816a 0x7ce202852a838f 0x1941eac5450ad5) (w 0xfca202c57d03ae 0x23d223ac5390e86 0x87412a448d838e 0xb8a25ec4dd19c6))))) (q (q (q (q (w 0x124c3df80950692 0x1e541c8861f1556 0x75c0ac856f0ad6 0x13d400c84050afa) (w 0x4c28987fb1396 0xdc23a86b0880b 0x15442ea840706ce 0x1d14386880d12aa)) (q (w 0x205c2d785390ff6 0x1f4450087ab080a 0x641d984770346 0x4c40988170a26) (w 0x26940d28e1086cf 0x388c1a483170f7e 0xd9c67185cd0346 0x37ca1b3c0131396))) (q (q (w 0xd9e1b3836d0026 0x1efa202c3c703fd 0x5c455744079262 0xd9e1b3801c82e3) (w 0x12e4263800d0e6d 0x3a3c5cf44758032 0x15403181288c13 0x4a621e8ca680ab)) (q (w 0x1efc3fd89310f29 0xd2469746478fa2 0x1b1678687d08ce3 0x68c24980a30026) (w 0x1b7e3288c7a8d9b 0x131c39d85470b39 0x2822cec3670032 0x19436f8a99135e)))) (q (q (q (w 0x272c39d861f0a8e 0x13740d1851306ce 0x1b342ce80130d9a 0x167630480188347) (w 0x182603583fd193d 0x2fd20d1c1a30039 0xf1424646cd898e 0x150c71282190e26)) (q (w 0x203210cc5190a2e 0x298c2d683c59926 0x146428b89cb00ca 0x68c1b680190432) (w 0xf1236fc01306ce 0x721e2c8170b7a 0xf642b446df8dbe 0x21143c243c38786))) (q (q (w 0x2641e1848e87b3 0x642a188470e76 0xd9c36f8013078a 0x7600e81a306da) (w 0x124c0518c070861 0xd9e1448a348347 0x1bec09b81a30d89 0x1bcc24984c70146)) (q (w 0x4de00c80130916 0x68e47281dd00c9 0x12f20eec6711bf1 0x68a09bc137068a) (w 0xbbc08141a3838e 0xec13141c79c5e 0x24c45d243c385ca 0x25dc3ca43c58532)))))) (q (q (q (q (q (w 0xf143df83c3097b 0x11b4237899d0f56 0x27440682990c3a 0x1c343a287d10ff6) (w 0x144c27a8477026e 0x68c4d88013021a 0x4c4e58019003a 0xbbc1eb8c70826f)) (q (w 0xa1c0ed81cf0c22 0xc6c5f48c9500ba 0x75408f82231e62 0x145c2898013068a) (w 0x64263801d0a32 0x1b8c01d82ee8347 0x131c53b81d58206 0x131c0d18e6a8787))) (q (q (w 0x352400c80651606 0x3bc3ca41a3826e 0x6f40ed87fb0f7e 0x13d41a28223192a) (w 0x3be00985130a2e 0xd240ed82ab05c5 0xf1676c87d08447 0x3bc19d848d1aad)) (q (w 0xdb400985190346 0x9d2077c13700ca 0x8720d1c34903b6 0xf0c32341db868a) (w 0x85c0d181db17d2 0x338c26e8489050e 0x144c03280ef09de 0x6409b8013003a)))) (q (q (q (w 0xc3a077c0131396 0x31e41588345049e 0xec432c4137824e 0x124c04a80990c8e) (w 0x56428b85190012 0x4c289801901de 0x5661a481dc8133 0x146400481370131)) (q (w 0x216204cc51701de 0xbcc13a84910db2 0x34340f0887d0b0e 0xab41a481590aea) (w 0x4c36686470cb2 0x3412a85130032 0x2404c8ce3050e 0x7428b851901de))) (q (q (w 0x68e0f088e48133 0x4c5f781590789 0x26c04f810b026e 0x2400c80991a92) (w 0x26e28b851901de 0xbbc5ba8d050c21 0x38bc1ed83c707ae 0x16414386e30206)) (q (w 0x15d4086409f870a 0x75c01d81fe821b 0x9341e08610826f 0xa1c0eb81370ade) (w 0x31d404f41db9c42 0x4c08681db0a92 0x26424484850032 0x1464004825519c6))))) (q (q (q (q (w 0x74077800d0a2e 0x27e04d84ef17d2 0x9d41e082430c21 0xd2432c81e10ade) (w 0x7467182870032 0x144c04f864683b7 0x26c0ed800d04aa 0x145c28c80090132)) (q (w 0x6400e810d01de 0x26e2ce80998026 0x30c204fc9bb0f7d 0x131c0e340ef8132) (w 0x12e45fb41c782fa 0x42c1e241db8032 0x1b40778cf5194e 0x32c2077c0130132))) (q (q (w 0x116c53c41dd88b2 0x2c2008031027e 0x1394425812503ba 0x3a4081413f89c6) (w 0x27c61482ef0146 0x2d7c22c83e70076 0x314c27784c702fa 0x43407784c7027e)) (q (w 0x26400e80190026 0x49c0ee84ea8207 0x1384081413f8376 0x7408684c7027e) (w 0x40e04c80130032 0xba0eec22d1161 0x110c0fe84df124a 0xf3c798824d0486)))) (q (q (q (w 0x1164145826b0c22 0x7f61d28a3a805f 0x34b210bc03d07c2 0x2d7c22c8217005e) (w 0xbc467184ef021a 0x6423a813e805f 0x1384017413f803a 0x314c09f810301de)) (q (w 0x7408680990136 0x1922017c0130032 0x4a42754103869a 0x40a09fc1630253) (w 0xbc07780990c16 0xf7401d81fc8207 0x19220fec45907ce 0x40c0fe894f0696))) (q (q (w 0x264009801d021a 0x13b4277802f01de 0xbe00c84c70136 0x1e5204dc1d919d1) (w 0x40e18e80ef921a 0x264324802f0026 0x71c051809e805f 0x40e0818648813f)) (q (w 0x47c6148333013e 0x138c2728a6d024a 0x314c00c802f0026 0x28c4074409f8132) (w 0xb320fecc530cae 0xccc07482b11472 0x7f41a280051852 0x3a6629801d0032))))))) (q (q (q (q (q (q (w 0x76c324831d1ab1 0x122427080e9038e 0x314c04f84ef19c6 0x4c00e8099021a) (w 0x192204fc019005e 0x264272810b099e 0x71a074c09f0026 0x1dfa0e3cb230462)) (q (w 0x137c674803905b2 0xec70084431476 0x378c4a783c707ae 0x35740be81c70692) (w 0x4c00e810d0c92 0x323c00c83850132 0x3a424284ef013e 0x4c04c8103005e))) (q (q (w 0xe60098a17005f 0x3a7402c8d0300c9 0x6204cc607050e 0x2dfc323409f9d1e) (w 0x4c24980b700ca 0xbc04f80390a26 0x40e08e8b6881d3 0x9440db83670c8d)) (q (w 0x199c02c8e9d0436 0x4c04c809f01d2 0x144c00c802f06ba 0x7401c83170a32) (w 0x26600989cb0c82 0x4c04f8c7b0c8d 0x272c04c80390a26 0xbfc4e540998026)))) (q (q (q (w 0xbc04c8ce309b6 0x40a04cc013003a 0x164032893f02fe 0xd7430382871d3a) (w 0x24fc49d8064813f 0x56420340e997de 0x194247861f012a 0x16474e83d31c5a)) (q (w 0x4c3ca835d0cce 0x56600c801d01d2 0x3a746798e8d1a09 0x56408186d50432) (w 0x3a40bf87d10ff6 0x144c0178013013e 0x6404c85190a2e 0x190400e8039062e))) (q (q (w 0x164143860e813f 0xf5c10140e98cce 0x10345058289039e 0x8640328e9d0b5a) (w 0x14640bf82f10206 0x31ec01c83170132 0x4c086809f01d2 0x74017801906ba)) (q (w 0xd7404f80e9127e 0x64009810d005e 0x136c17f4039803a 0xb8401c809999c6) (w 0x381201cc02f003a 0x1a403686490a86 0x8ec00983c4813f 0x1394085802f19ea))))) (q (q (q (q (w 0x21cc3e840e98072 0xa1c18b8251034a 0x13bc67186670436 0x74017823b01d2) (w 0x4c6a840e98026 0x3a401c801d0232 0x1922081c02f105e 0x46600983111bfa)) (q (w 0x354422c83fd089d 0x40c67184ef0cce 0x6400e810d01d2 0x7520acc02f0026) (w 0x328407784c7016a 0x192418e815d0696 0x6408c815900c6 0x2c6407480390026))) (q (q (w 0x7401784ef0cce 0x8ba009c10319c6 0x16a43f640198486 0x1f7c5078856803b) (w 0xe62be818e805f 0x2eba074c53907e5 0xa643fd810388c6 0x65440987d10fde)) (q (w 0x139a08cc0130a26 0x1c9c3cf81598af6 0x2eb43cf417f8766 0x63e71a8bd916c6) (w 0x1f540c78eb91dcd 0x1fac3e285af02fe 0x6c28c85170a26 0x5fe0098119017a)))) (q (q (q (w 0x2ec43e187270f39 0x2eb43c2418f82b2 0x13d475c87af17e2 0x328c2a841958f8e) (w 0x65629c85af032a 0x214a0dbcbad17bd 0x14d40db831f1626 0x75c6608bad13c6)) (q (w 0x28043d041b79d72 0x127a0e3c9e30206 0x1c9c3d041cf88c6 0xb8c06081cf03ab) (w 0x15ac2b7861f0722 0x6dc0e381e10692 0x13d40c78579032a 0x2e2c29a88e0831f))) (q (q (w 0x656231861d0586 0x146405e818f02fd 0x4c00d85130a2e 0x1c9c3d3418f8232) (w 0x1f3400d851702b2 0x6de2898013017a 0x1e9c5638bad0f21 0x63c0db87cd0e4e)) (q (w 0x5fc0098119017a 0x1f3c074881082ff 0x2f4289817f1b0e 0x139a08cc1190026) (w 0x46428b8e870aee 0xac4460417f8a26 0x183a0c7c013024e 0x6e413a824d0c82)))))) (q (q (q (q (q (w 0x6430841b78db2 0xbc41e5834906ce 0x6dc09b81ff0202 0x29ac14481d70072) (w 0x1fec08188128033 0x34da081c7ef13c6 0x40c0f08349055a 0x29ac032818f0032)) (q (w 0x144c009817f021a 0x322a00cc1190a2e 0x40e3f0809d06fe 0x60a086cbd10f89) (w 0x144c00c825309ea 0x3c6c1cd8830826f 0x118c5608b8b0a56 0x1de43fd880d0fde))) (q (q (w 0x17dc12984f50e8a 0x144c00c81190026 0x185200cc1370766 0x228c2b784170792) (w 0x192c2b9827304da 0x46400c801b1cb6 0x258200cc5170026 0x2ad200bc379002e)) (q (w 0xc7c1c884a3037a 0x4663fd87bf093a 0xe443fd8b8b0fdd 0x194432282730946) (w 0x64009851309ea 0x784181856a826f 0x1f4423181190346 0x150c09b87fb0fde)))) (q (q (q (w 0x8ec28c851709ea 0x46600985130032 0x46400c823b0575 0x128a08cc0130a26) (w 0x9cc70281378dce 0x150c28c85170a26 0x2f0a0bfc0130036 0x1f120c1c5430af6)) (q (w 0x60c11d818f9dce 0x6408c80130036 0x15a42bc8ae08347 0x6de3e38b8d0f9e) (w 0x33520e3c0251305 0xdb41918445171a 0x60c4b6898d0a56 0x6520edc0130036))) (q (q (w 0x76c3de8e37053e 0x68c0db80130036 0x6c2a1817f1cb6 0x144c00c823b0232) (w 0x1e820edc01309ea 0x76c3da87f9180a 0x8ec28984f5036e 0x60c0bf8e5b0a86)) (q (w 0x6408c80130036 0x1b9c2b5417f8346 0x145c28981e116ea 0x5fc009801b0a86) (w 0xf8200cc0190232 0x644e5411995e2 0xdb42bc811882ff 0x6c631847b18da))))) (q (q (q (q (w 0xac231803102fe 0x28bc68c80090016 0x144c28b85190032 0xc0a00cc01309ea) (w 0x1b42a1809f11ca 0x466324827300d2 0x1efc23185391951 0x4643f787d11026)) (q (w 0x19243368c310692 0x46600984950032 0x1dba064c5030191 0x30cc0648679166e) (w 0x1c3458982a30542 0x14fc23187790e8a 0x33d43df80c99026 0x203415d87ef0476))) (q (q (w 0x6400984950232 0x27a43e1411984a6 0x180c6d3417f8f8a 0x329a0d1c543013e) (w 0x181474e41b780da 0x130401d83b707ce 0x38e43d581470fc2 0x68c4328003101a)) (q (w 0x42c3ca84e5036e 0x1efc14f82f9192e 0x1de43a2870d00d2 0x19b43fd8643063a) (w 0x46432483450fa2 0xd2400987ef0032 0x39ea08cc0190c92 0x4d40a7810d164e)))) (q (q (q (w 0x56418c80410c4a 0x1924321885b0692 0x1872086c06900da 0x14d46c88d8313c6) (w 0x42c08685791c0a 0xd2418e8231194e 0x643248069017a 0x1b400981190036)) (q (w 0x43409b809e821b 0x6c324827300da 0x43600c80130232 0x130c6c48d9102fd) (w 0x220c258810b0722 0xc740368231194e 0x20a405e864910b6 0x6408680130036))) (q (q (w 0x14c64c41358232 0x10442e984b109ca 0x369c2d586231286 0x43409a8543013e) (w 0x1924138885b0c86 0x4c08c801b017a 0xdfc3f0410d8032 0x4d6108859a8233)) (q (w 0x4de3e6831f0f75 0x34a20a3c4ff1715 0x16cc2fe415983b2 0xe6c0a341a384fe) (w 0x6de00c8642828f 0xd2c0ac856d1059 0x13fc1ba41598c92 0x65411b818d1242))))))))) (q (q (q (q (q (q (q (q (w 0x1efc18e8297112e 0x1d143868c530c92 0x3c3c00c8f1b0ef2 0x1fbc5a187fb08c6) (w 0x3a43e8418d8026 0x1fbc4098463031a 0x2172074c0130ff6 0x30cc4b686bd184a)) (q (w 0x1d1438680c90bd6 0x1344409853f08c6 0x1fbc3fd880d028e 0x1efa064c01301d2) (w 0x3a415d80c918a6 0x169a064c0190026 0xee406440e98442 0x4c6098856a831b))) (q (q (w 0x19242a1834b1149 0x76e0cc81e2832b 0x180c1d585a50946 0x7f62a185750aee) (w 0x3a4453e89bf0ad5 0x85e1fe85430742 0x7f42b581bd1421 0x6543df829f0ca2)) (q (w 0x190c2a187d1021a 0x63400c80130576 0x30742e941fd8192 0xff45308e91042e) (w 0xaec2a1864303fa 0x6400980c9031a 0x6360928ca68193 0x43400c81bb1b9e)))) (q (q (q (w 0x4a444141fd8192 0x1f3a10bc16702c6 0x35c610417f82fe 0x86e48887b28433) (w 0x289a10ecb231461 0x8be08680190026 0xea42c683f719a1 0x6346a8423180d6)) (q (w 0xe8c49342378752 0x334c0814237846e 0x8dc035822f001a 0x32400987ef03fa) (w 0x3a6a081c019021a 0xd941fe889110c6 0x314c064810d0206 0x85c51841038032))) (q (q (w 0x32408680191aa2 0xe8c1d4885483fb 0x7f440980130fde 0x36407742178192) (w 0xc7410b8883043a 0x40c06481fd1462 0x1694301813083fb 0x1efc14f82f7040e)) (q (w 0xea418e81950ca2 0x6432485430cee 0x40c3e880c9021a 0x325c3ca413183fa) (w 0x643df83ad0432 0x4c408187d10192 0x28c2098c10d1aa2 0x4346a880c90696))))) (q (q (q (q (w 0x307466241318262 0x182408e838709e6 0x31641fe8891105e 0x59c32442078026) (w 0x81c6a881311106 0x640fe810d0206 0x6432440c98192 0xdf40bc8c908207)) (q (w 0x14e42ec89b9153a 0x1f943f587ed0faa 0x118c0ea41319506 0xba417380070da6) (w 0xb7c2b38b80800f 0x1c06480130036 0x10f47008c9f199e 0x40c1a6831d0756))) (q (q (w 0x192c72b810d0032 0x1e00980c9017a 0x15600480550801 0x5620fec2910865) (w 0x4c05e801b0af6 0x56418b81fc82b3 0x19c1fb811d00b2 0x2f427284e300aa)) (q (w 0x327a08ec5cd0026 0x1560048ca700aa 0x15ec42984630da5 0xb64068856f1b12) (w 0x137c27981430142 0x3804221806707ee 0x1c4ac811d00aa 0x2f4081834d063a)))) (q (q (q (w 0x43400c864b1912 0x1e00980c90036 0x1fb400e81310bf5 0x192c5418013000e) (w 0x32246ee40078192 0x15e4673809b190a 0x64325834d000e 0x4c05e801b021a)) (q (w 0x345a003c1030192 0x640db80070462 0x32405e801b021a 0x6430540078026) (w 0x2f412e4007800e 0x32400c801b000e 0x307439f40558026 0x150c0ca83fd14c2))) (q (q (w 0x250c4df85a48207 0x15ac6d9811d870e 0xd342a180550af2 0x1c324885b0206) (w 0x2f408680190036 0x15aa02ac0130192 0x1394258811d0c46 0x40c5f68ca100aa)) (q (w 0x192442d80bd021a 0x6c00386430a86 0x1e06480190026 0x4e004800b0da1) (w 0x2a1200cc4450c01 0x5e2d885b7002e 0x1e7202ac2a30ca5 0x3264b987a71762)))))) (q (q (q (q (q (w 0xb12081c1190fdd 0x30ba086c14d0296 0x24e460d411988d6 0x16aa08ec32b056a) (w 0x187c53985a50822 0x2adc4ba4131833e 0xa5c5b24143892a 0xb9c3e082eb029b)) (q (w 0x56461a801a82b3 0x6de2328806832b 0x1fca06ec0dd0ff9 0x11f40fec46508c6) (w 0x12e003804a840f 0x85e29080070a4d 0x2ab43e3421982d2 0x15ec457421d8f6a))) (q (q (w 0x18b2118c543045f 0xf4402042378af6 0x13245ee88ec8477 0x2eb43cb424388ee) (w 0x21bc30b847a849b 0x93e3f883b31e16 0x6542618c090f2d 0x1fc459a8465100e)) (q (w 0x93c0d887ad08f6 0x206c1d98f0b0fe2 0x94636587ac849f 0x18c212ac2eb05d2) (w 0x6c43d6825d8b02 0x206c14b8255056a 0x9ce5e0886684ab 0x2562488d2d012a)))) (q (q (q (w 0x1ac0b483ad19f9 0x9ce25d82728523 0xaee66b89110f79 0xb363c1894b0f5d) (w 0x10c41aa42df97ae 0xb7e4f182de85c3 0x1f02148c2911999 0x279433a42ef9376)) (q (w 0xc2c197832d0d4e 0x1ec43c1817b121a 0xaf414b81b30e42 0x17dc0f48b6d056e) (w 0x2bec05182ef0c9e 0xbce6df849085e3 0xbc625d82f1091e 0xb7a17fc4fb0f6d))) (q (q (w 0x2a2427a88670182 0x2f6c63f830e85bf 0xc46036828c8607 0x28aa18cc9770f15) (w 0xcac3db433383fa 0xd9653a87f28677 0xb221bac5b51001 0x38721cdcab51366)) (q (w 0x1f921d8cacf1766 0x9220fec33303fa 0xcce1d58d0f00da 0xede18e830d0761) (w 0xee659a800703f9 0x50a1e1c5091715 0xbda0a1c80708d6 0x374429643c5841a))))) (q (q (q (q (w 0xf3e02984f08793 0xf4e549800706e9 0xf6e22e80570519 0x13dc3e080070f6d) (w 0x1c3be43dd8a02 0x17a42cb43f78ed2 0x32dc3f3440187de 0x15a46a08dca880f)) (q (w 0x105c1ed8248881b 0x10ce2648ac887b7 0x2772227c4f511a9 0x18c222dc4910832) (w 0xbac607846d91a2 0x11b6236862e88eb 0x242e082a90525 0x13dc4bd42938016))) (q (q (w 0x2ccc63686ff1a32 0x223c3b5896515aa 0xa4c00387170c96 0x1236005800905d2) (w 0x2c00488390dfd 0xb8a246c48d1676 0x2be43608c451ca6 0x347c14982e7057e)) (q (w 0x1afc68c80050eee 0xa4e004800b091a 0xa4a24fc46b0c39 0x123435f821710b6) (w 0x31ca149c0090016 0x281c37f448d897e 0x6a25cc00b0012 0x2401887770ade)))) (q (q (q (w 0x12e43b544cf8016 0xdfc44044b9899e 0x25942c08b610dfe 0x2c00484b90ae6) (w 0xa4c4968b8e8973 0x12e435f8d19072e 0x1c5c4b280090016 0x3b448d8b3a899f)) (q (w 0x2e3c29b84cf0d8e 0xe5c23582930c96 0x2c25c86bf1a32 0x1dac38b89650012) (w 0x235c5c744cf800e 0x34642678d1f0526 0x2400584b90d7e 0x133e0628b3c8973))) (q (q (w 0x24018802b0919 0x12e4636857f0016 0x31b42bf8c72891b 0x24018802b0972) (w 0x30bc3b544dd8016 0x2cec2678d1f000e 0x1bfc23184dd0996 0x2c00484b918da)) (q (w 0x133e1498b8f1a32 0x133c67b88d71a3d 0x31b41498b8f1a32 0x1afc24642938972) (w 0xa4e00580090526 0x2cea246c00b1b59 0x31b422984c313a6 0x24149800f097e))))))) (q (q (q (q (q (q (w 0x18e2246c48d0016 0x24149800f04b6 0x2804009425b8016 0xa4c00787770946) (w 0x4e00580090062 0x123468c850104b5 0x15ec2b7425b9a3e 0xc43bb80130d8e)) (q (w 0x1daa009c00b0012 0x123468c800700a2 0x347a25cc01312ca 0x4c4b284b90cc6) (w 0x2c0048293001e 0x1bfa009c48d1a32 0x132c2628b3b1206 0x1dac235801318da))) (q (q (w 0x2c004848d1a32 0xf7a12dc25b000e 0x14dc4dc836d0032 0x119c2c28bf316c2) (w 0x3c018802b04b6 0x31b400580090526 0x96c233400f8026 0x31b400789650af2)) (q (w 0x24018802b0026 0x3544004c2930016 0x3e0ba830a8017 0x2bcc33c85f30abd) (w 0x186414d829d0cb6 0x6655884668027 0x12ec1d3857913f2 0x1eec23589748057)))) (q (q (q (w 0x1e1a0bac7911002 0x1b41aa425b86fe 0xf7e59186448527 0x2a233c9bd0fd9) (w 0xb9c3dd448d8696 0x99c31e44b98f4e 0x146c00542678c72 0x57c64044cf8a3a)) (q (w 0xec57a80d9130a 0x137e4df85aa89bb 0xd241a5809b0015 0x13860a284f08137) (w 0x331432444f38832 0xe9c01c800a89ff 0x1e4a281c51b0a3a 0x144e40187f913a2))) (q (q (w 0x145e3c589f70f41 0x15aa28cc57703c5 0x62c78945218a86 0x4ec2a18a610e3e) (w 0x22441fe851109c6 0x7642bb85208317 0x15b636c81fe8a4f 0x18c03380650015)) (q (w 0x1962eb881680c7 0x1dec033c16b138d 0x14aa2b8c0310ae2 0x330c2b4458d803a) (w 0x128a2cbc5430822 0x1e4226fc54309be 0x1f422cec7970bae 0x38ea2d9c81b13b6))))) (q (q (q (q (w 0x18a103c1fd040e 0x2dc03145b79096 0x1706277801a816f 0x2a2e9c9d51031) (w 0x19142f4c347068a 0x1a722f9c8a90bd7 0x3c6c29581150846 0xc340b183548c0b)) (q (w 0x281c3ef41638626 0x182620388028c0f 0x182e3ef839d0fb5 0x119440189ed0fb1) (w 0x207468346198c2e 0x196619f8c4a8c8f 0x16aa331c4190921 0x10441ff466d887a))) (q (q (w 0x20f2338c5a50b56 0xa4a1bbc92306ee 0x3aec2fd429380d6 0x193c316469d8bbe) (w 0x1afe2be86bd85ce 0x56e0ae815b05c5 0x18c4317857f0c9d 0x1b064b5880682bb)) (q (w 0x1b1e47b827706bd 0x203c365c39708f1 0x18c4476817b0d8e 0x33ec17387e3007e) (w 0x11dc3be87490e22 0x3492363c58101d6 0x2a2c30846cd85ca 0xa2413181010796)))) (q (q (q (w 0x15dc2b78ceb0016 0x6e4100410183b2 0x404687803f04d6 0x15142b780df01a2) (w 0x341c0b3856b1a26 0x4060ec85771452 0x2cc408082e71035 0x11040b4800a8da3)) (q (w 0x33c4175807c8da7 0x1b5624a83b91766 0x67c158c2b100c5 0x275a36fcc410862) (w 0x90410b46e38af6 0x1b9e14686108483 0x2a0cdc19b1ac9 0x1bbe4548c7b139e))) (q (q (w 0x5c629681710a55 0x1e9a12dc25b0f11 0x142c75546f38b6a 0x84435286bb00b6) (w 0xe6c16646bb885a 0x278c5c28ef88737 0x3fe07f84cc8df7 0xb20dbc1b70fe1)) (q (w 0x5ac322402d81b6 0x1bfe10b885a81b7 0xf8a387cb2d0f95 0x28403143e396f2) (w 0x1e7465587a08143 0x14e472647138f4e 0x1f1c235870e8e6f 0x1ff423588068e1f)))))) (q (q (q (q (q (w 0x1ed423587b68e77 0x1d1e27d87e68e87 0x25623a6cb090f35 0x85c1ef8aa10882) (w 0x150c322864302d6 0xfb61f783ec8e9f 0xe7e22988bd073d 0xfbe3e28be30f09)) (q (w 0x2ec43c347698f92 0x96a3b5cbe30c0e 0x96e23e847b015e 0x18be3158c2d0c5d) (w 0x24343b6cae30f01 0x1dde48187968edf 0x8da08ec2970239 0x2e845cf477985d6))) (q (q (w 0x203a271c4f509c6 0x18a3bfc7e314de 0xb9c61a481d8a8a 0x20be5d58e18905b) (w 0x145410fc06b043d 0x1c0388dd49063 0x212e76d87889087 0x14e442588391189)) (q (w 0x210c00380711c32 0x23dc12281b89097 0x1b2401f88539792 0x20de2bd82e7106e) (w 0x6f46ea82c30599 0x212c41b83b113c6 0xb3600380710036 0x212c41b857b1075)))) (q (q (q (w 0xb3400380710036 0x9dc1ac483b807e 0x212c41b83b11076 0x344400380710036) (w 0xb3600d884b059a 0x4fa41dc64f046d 0x3543668647143a 0xbac2bd800703b2)) (q (w 0x130c06b8020827f 0x1ac10f845e8043 0xec4455821c81af 0x225c19a421d8eae) (w 0xec470c85390c3a 0x2a2222fc75713c6 0x1d5c06b864789ea 0xb34010857b00e2))) (q (q (w 0x117a06bc0070036 0x42c094856f037a 0x15ec16686e3043a 0x87600380710036) (w 0x13d42888a890ead 0x1c038800b043a 0x1b8c1d540d781ae 0x15ec03681d70ade)) (q (w 0xd4c30f8a28843b 0x87406b813f115e 0x6c2bd800700e2 0xbac39582cd05d6) (w 0x30d2038c01b059a 0x4fe26480d785d6 0x18c51186571441 0x1c0058d4d1602))))) (q (q (q (q (w 0x87403583aa843b 0x15ac2b481d303ea 0x1f4c36a87fc843b 0x381c4f18a890c3a) (w 0x48c10f84f502d6 0x18ac61a864f05ce 0x187c29a80070af6 0x25f2091c81d0a8a)) (q (w 0x12440518b710606 0x13b463c8e6a843f 0xd5410f8ba10712 0x87430f881d0246) (w 0xb9c09f80070c9e 0x1c42bd862b186a 0x15ec00382f0843b 0xb3661a82e7027e))) (q (q (w 0xb3410e806d09cd 0x15b210ec57b00e2 0xd3c10f8275078e 0x193c29182890376) (w 0x3444660861f103a 0x1c03681d70072 0x18ac61a82e7027e 0x6ee10e80710af6)) (q (w 0x207400588310245 0xf9422c864e8247 0x7de1d2856f03ee 0x87e0318a590921) (w 0x1abc1d8839b1a69 0x18442e88f3114ae 0x18ac327821f0782 0x74c0fa8063000e)))) (q (q (q (w 0x229c2b58569037a 0x8740dd81f70246 0x15ec315813f000e 0x48e0388c3505ce) (w 0x247a0ddc3dd0f69 0x7de00388990486 0x8041ea828b0371 0x6ec4bb41b98406)) (q (w 0x7dc10fc783043b 0x4fc0de81d90976 0x214a0fbc12300e2 0x193a121c57b05ce) (w 0x6e62bd82370372 0xedc0a7882f1a69 0x91c2b5861f02c6 0x9a61348007050a))) (q (q (w 0xa3c13ac06d12a5 0x58c533426984d2 0x33842b5861f04ea 0x9a40ff81a50db2) (w 0x9a600383d5007e 0x7e60fc8a8b0c1d 0x9d62b78d0f0c19 0x104466c8b711995)) (q (w 0xe24681427584ea 0x9d402c856b103a 0xfc0ff828b19c6 0x189c13481f904d2) (w 0x7dc1ea82430372 0xfc25d857b000e 0x1c409f8123098a 0x6e625d846c8247)))))))) (q (q (q (q (q (q (w 0x7de27a839119f9 0x20620fcc64f15f5 0x9a679388150efe 0x18aa13ac00701ba) (w 0x7e43278275098a 0x9d6091800700e2 0x202c51b81f7128d 0xe3c3058ea5122a)) (q (w 0x1c0c3f141f79506 0x7dc40a8819101e 0x1c541826901ba 0x48c03882750b0a) (w 0x1f7446687f683ef 0x1d8404a42759012 0x12e446442858976 0x158445580c10f76))) (q (q (w 0x7a428084a51556 0x132435142cd872e 0x179c1668791069f 0x7dc2c089b100e2) (w 0xb36003812319ba 0x39bc17382a91381 0x2a543e5863d063a 0x3abc56143538a02)) (q (w 0x2554197837d076a 0x17b41a985b90c7a 0x48c2f385010bde 0x33ec46b87b886a7) (w 0xe6c1a98cdc8737 0x48c00385e700e2 0x1ee47378ec086a7 0x1fd425d863105ce)))) (q (q (q (w 0x7dc2c0807106a6 0x5721a9c1230bce 0xe145ab415d898a 0x338c245848f1a92) (w 0xed60fb85888737 0x8d427e847316f5 0x19cc33a8653008a 0x2bb2022c6b10d66)) (q (w 0x2f8c3f643b78686 0xf1e26584c50f26 0x14dc0d583bf0c39 0x8e4141880b0d56) (w 0xd7c15a8d43064e 0x5ec289829706b6 0xbac17387930f7a 0x16143a0870903d2))) (q (q (w 0x161431880071006 0x1c40187df078e 0x1f7c1e38bf88473 0x166a1e3c0071006) (w 0x19cc60981ab046a 0xc9c14183ed0d4e 0xd6c1af89170652 0x325c4d280ab014a)) (q (w 0x1e4c3de82b302f6 0x20441e382eb05ce 0x7a400388030472 0x8d63ba87410e12) (w 0x8e640c88d70ff1 0x7dc0c581830015 0x3812010c01b0042 0x12b4512418b82d6))))) (q (q (q (q (w 0xb6433240318062 0xf1e702856b1602 0x12ac15582ad0ae1 0x207c1d48af502d6) (w 0x1d2c01843dd8986 0xf7430f84aa8063 0x207c1d4803102d6 0xc617484c315ea)) (q (w 0x319a1eec9890f51 0x344a208c81d0ac6 0x2cbc453845f81a6 0xf72273c579095b) (w 0x15b63de83dd852e 0x26222b8c9d70062 0x10443d48621052a 0x104626185710af6))) (q (q (w 0x25b411a854b0c39 0x1ea409f87ed140e 0x10443fc846b0e4e 0x1c40187cf0532) (w 0x344c6938568846b 0xb7406880d5000a 0x1d7c154834303c2 0xbc51e8cd4800b)) (q (w 0x5bc222896d06da 0x14b429580c10722 0x13dc3f68c5d10ae 0xbe20888030ff2) (w 0xbc3de813f07b9 0x10fc6278bd8805f 0xb7432487a90432 0xd0c002856503b2)))) (q (q (q (w 0xbc174875f0552 0x160038411046a 0x8e2017ce850f51 0x34620887bd000a) (w 0xba456a88931e05 0x34620887f901a2 0x1606880050c9d 0x4146e280b902f9)) (q (w 0x2362068c2dd020e 0xaa440f80d10476 0x20d206ac0d905d2 0x135c26a812f06c6) (w 0x20641db87f882fb 0x17140be84fb09ee 0x2f645e98b6b057a 0xad430d829b053a))) (q (q (w 0xaa43ba87410e12 0x57400d42358362 0x202c11a8803000e 0xba443f87a9000a) (w 0xede5fd82bc846b 0x54211ac2350ad9 0x1aac185415187d6 0x8d65d6823487bb)) (q (w 0x9ca208c6f70b45 0x2e8420840d381a6 0x152e26486308823 0x8d40698a410821) (w 0x146c1d640d3800a 0x2b5457a881f0c9e 0x124405189bb0f7a 0x132411a800501a6)))))) (q (q (q (q (w 0x1c028880281a7 0x8d43ef80051016 0x15b43278ad48adb 0x2bd45df881e8adb) (w 0x142b687f90ae3 0xacc2b6c4c9046a 0x166e00388028567 0x132424880a30565)) (q (w 0x182e02887f88567 0x2e605c84ef091d 0x255440880d30c15 0x8d43ef80051016) (w 0x1ea2069c2b306da 0x225c31981c305d6 0x200c0038cd70c9e 0x1ef4002880b01a6))) (q (q (w 0x266a2b6c4c90ada 0x34c401856d0a6e 0x34e002880b0566 0x36417480410cbd) (w 0x1fb411a86068567 0x14069801b1006 0x150c38f84de81a7 0x13dc2cd8d7489bf)) (q (w 0xabc158456d892a 0x166e5e188e88563 0x181e5c08b7f00c5 0x1e1a191c3230f85) (w 0x38f42508901018a 0x30bc3d8460b9c8a 0x22319c7d90f0e 0x1ec232bc4cf1bbe)))) (w 0x32fc79915ba 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1049465171914481850),(2,1121528264113987696),(3,2089179),(4,136903023509662),(5,13825851550),(7,11216124824165613281305),(8,3136270773695704776708),(9,21103583714413310890697127511323623428),(11,279806790780301788967342309382),(12,72544109470549429364244616),(13,136904634491092),(14,1080980472223924305),(15,117658147291287),(16,75264487694572576832823449),(21,75264487748615772428640392),(22,100616186880151),(23,131952670539883),(24,1121523315238166681),(27,11953868503918762827842),(28,1040442028130164905),(30,11275534473),(31,13423018121),(32,13423149193),(34,29687766798371226153418411210227015990651394244612),(35,15906611389),(36,47832917008409),(37,136355080093915),(38,6107619398),(39,1062978720179380399),(40,56630956449865),(42,117570471175466436234625028),(44,13691617436),(45,14942214005766452543494),(46,129758010237125),(47,8523571255),(48,8523669551),(49,1327250),(50,1117024657506951275),(51,118210789105823),(55,1085494518957400233),(56,1121524964774281385),(57,8486321991167827730473),(58,1144046262183968822),(59,9408663732542290206870),(60,1080990364607701016),(61,62129789821001),(62,9187564043225441697945),(63,7248076835),(64,15503769763),(70,67405768890801585246396599),(74,616563660768709048951132160152),(76,72846451605920278902382767),(77,77077581330124838779936937),(78,16644915309),(79,9408897951063156179119),(80,801729804449792148),(89,10182981046451145187346),(91,117108861280405),(92,986407079945412761),(93,129206039650474),(94,136903896236219),(95,5152311451789907329214400867582106),(99,62129789829167),(100,70729539901752157729030229),(101,10256632915856673923090),(102,10256777031044749778962),(103,89071113412759),(104,534854479060404833483702321288),(105,136905305038960),(106,616559429491437888107554603161),(107,1121523315305160857),(109,140754602942623),(110,1144046262184230998),(113,819742003801809042),(114,963857191877664914),(115,963870386419859607),(116,1062978718233223341),(118,1153058408100077721),(119,16644243518),(120,25692219484141622464217094),(121,46730922082312),(123,9371909876326364856405),(124,75264192600710593008705704),(127,4401812786409674590713741585858708),(128,8892371076209278599337),(129,136353670561861),(134,30239925477407),(140,50033617985561),(142,8523276329),(145,1121524965579645097),(148,1053964373293850778),(152,1058465773025386659),(154,6044425489279064998303697939562530),(155,1053944579600760895),(158,118761551306910),(159,1121523315103834265),(161,9371927843438290460697),(163,56630687998031),(166,1144030863786229815),(167,1080966177365360752),(168,698225688244972562650849574933),(169,572008835561701407),(170,69822679760927),(172,9372067502312316543102),(173,824256599485063327),(174,1144051208845598904),(177,76773726363573865208463530),(184,279802860332555514472531279876),(186,70730204047610646264266839),(187,6308470809),(190,1048258900738627100027169511259241871484960772),(191,8855392028465232920634),(192,118761550553143),(193,1121525515335098537),(194,15772475579),(197,8560329705974935437503),(198,8634076146023695605919),(199,116560716169300),(201,102266259726501),(202,76775977010484739828949118),(205,15503515811),(209,62129789820973),(215,8523538512),(218,71335294173751263377039523),(219,1144034166347645011),(220,9372067503963463155881),(221,117659958763574),(223,56627667738659),(224,855785096552456355),(227,193134968324319696343904960528),(229,10846928735012546469922),(230,10847144907794660253730),(231,423386199433461782),(234,117659019165755),(237,819750801170038951),(238,631420149132809441467375648930),(241,819750800968704162),(242,1035923583082487970),(243,574473698252265855907775398024),(247,2751774728),(248,62125158744072),(249,6308864069),(251,1121528264315855017),(252,9372067517708633825493),(254,119861130461267),(259,69521278372144196822482964),(265,60452526489191761144406070),(267,122609909481630),(268,122609909481623),(269,954863182198325270),(270,117659958427673),(271,117659959230518),(273,1148518522038804630),(274,90068884536773368699199514),(277,972894624748986423),(279,1121523315976364201),(280,1121525515335164073),(282,1121528262100721776),(283,1153058409308160169),(284,1144046261109653559),(285,128106460676233),(287,126457461932231),(288,70730388659196263686135970),(289,9187518980837935956104),(292,9445818460806795608232),(294,9372067496263928496152),(295,139652204838985),(296,139650191917182),(298,9372031475712172998711),(299,62129655570479),(301,954873082366566482),(302,1121528812863422633),(305,72846340749794557503545480),(307,8523595823),(308,9372026982013318266967),(309,72846340857881498182033544),(313,9187514494833447731350),(314,70730646913609991916961890),(321,11216124826914795126824),(322,616566985831221823245230047401),(326,97318457409704),(327,131953275027628),(328,5050889508714959228571028810817685),(329,139651869827254),(344,1532083),(345,5050889509017264524504074156310681),(348,6644072468),(349,1144046258962169878),(355,11208220727),(357,423386199433158681),(358,5050899413443719576240112960069719),(367,75263565330331348659011711),(368,628931273101677823104461815962),(375,139650191573012),(376,5152348603592719004036372838555800),(377,995414279200506004),(381,3959767066),(383,981884782848499766),(384,3800452665382795665433),(385,855786745484230805),(386,1053942376886517854),(389,1369155862324903968),(392,113811333152936),(395,1548474),(396,117657945489494),(401,7379535399081344901192),(408,118477608298068373619736582),(409,77380144830932569902604456),(410,963886880704323638),(411,8634067138824910356628),(412,8523309087),(413,981884782848458815),(423,1121523864859648153),(424,1121514519010992287),(425,75264266333618397846036587),(430,8892389109851255054537),(434,8043744286523381202967),(435,8892186428074263658665),(442,128657491075162),(443,7971157823259966379557825250639876),(445,46734747738185),(449,3652847186496551706628),(451,14832795821),(452,13691846853),(453,139654621216831),(454,67405768890801585246396594),(455,1080992568865448047),(458,6912884795),(461,8634062633576015929516),(462,8523751527),(463,1416251144685944247914580761970395344879616006),(464,129208120066218),(469,117661570236615),(470,126457663258823),(471,126458200129735),(472,139650460467263),(474,75264487762136468056400072),(475,1724175665335325702979964456976388),(476,117661972283475),(477,46734143701000),(478,594281345077744705445953872008),(479,14647124667723489001476),(481,572007186294284358),(482,481919248948936751),(483,70126220951342272050815134),(484,128653061865566),(486,17115737490069793696729305591088021508),(487,121510666272941),(489,128651317059674),(490,127558852329635),(492,102264782405680),(493,77380144830928171855888552),(494,1783487028042989600),(495,1153061706232447158),(497,1040456323458916500),(502,17780270328602092265278209970992627716),(503,954865385785221178),(505,6577340475),(507,8456454161),(512,3984978661712818036815),(514,574464934093543529900582158500),(515,981901274583351369),(518,8560329703775375245465),(520,129207784505541),(523,9445818460806661603504),(525,1121526613773295805),(527,8670969634171584471212),(530,9445854494552153727129),(531,62129655504975),(532,8523489359),(536,846779546229661850),(537,1121513418693877913),(551,14966317111),(554,12396716465226540220488),(557,9187451444438664585364),(558,114912791199944),(559,1040456322921996439),(560,131955422757064),(563,8855491114249071943764),(566,1144051209046786217),(570,1144051209046663321),(572,315812612174597920999439743318107105574916),(575,5839167493),(582,1148531167496429742),(587,5704704025),(588,7010587004608040460358),(589,819753550150434983),(591,53882177380402),(593,129208120033446),(596,569519521534910338388012220568),(597,75263565298804501731590297),(598,1044962121573015705),(602,100065759371318),(604,9187532492732100952104),(606,16644243550),(615,140202699579566),(617,33249445018061266142060594),(620,18777536133840748833604084854390128646),(622,65289927264466362994860185),(623,1058472919582687418),(624,121510666272957),(625,8117553797862008225887),(627,1121523315238314137),(633,121510666215613),(639,77077728922103372576145580),(641,9408879931715770458281),(646,69824827506767),(649,1080983771698888816),(651,963862689435492438),(652,72846377854951337586122914),(655,139652943790294),(656,129208187412646),(657,139652943757487),(659,1085496718316200105),(660,2251582701816766806387677150183430),(672,1144042955796766823),(677,1121523864859771033),(683,884741),(694,131948912304215),(696,8486475169636829028505),(707,10872873109),(710,1080980472224006228),(715,8744815164409612288203),(716,495455339820146730),(717,8560329705973458739358),(718,9371999915327724838936),(724,954873079749312593),(729,139654621249646),(731,999920078253678754),(732,876589),(735,1144016572148547710),(736,1121522765885300893),(737,7584202797),(742,16108069098),(743,129205368479907),(744,15906717853),(745,1144046255203754009),(750,118761685246007),(756,140201558532283),(757,140754602803387),(761,140754602877115),(767,129208187412678),(768,62129655382057),(770,17614177706077417766533020896658153490),(771,15772434615),(772,1080983771564163145),(773,569517102982141677299638657106),(780,1080983770758815827),(791,9445854494552153833624),(793,65893836686365474746417224),(799,69825901346863),(803,122608030236799),(809,14351864145614343290884),(810,14462751801482010001480),(811,77380661416328377593716910),(812,8670811988391068295322),(813,14647012050793696116740),(814,14794586003383372529668),(815,7379517376982562996278),(816,968391031027605652),(817,995414279200546964),(819,132507057873052),(820,64684541936387269961408664),(821,14315015698961427202052),(822,1058470171139170474),(823,14794640053176776130566),(824,1058470171877425322),(825,3186987),(826,14351918195407746891782),(827,1153061708111864023),(828,14610172612439680614406),(829,3219733),(830,3219755),(831,696325),(833,3219787),(834,3252501),(835,1703885831416500806030362813710340),(837,3252503),(839,3186971),(840,3219739),(844,3252519),(845,1053959971824083030),(846,508966138433781839),(847,3285329),(858,1121514519010205719),(859,671779),(860,2711877),(861,172879228499638258845803380607088704225286),(862,9372067517708633563305),(863,76775977105068577602855081),(864,9371927843440035553353),(866,16644522004),(867,628948804481534201180170731545),(868,15503646883),(869,315812612174597920999956265662969855131652),(872,9372031483960523825278),(873,122608902586519),(875,8560050449808729636913),(876,1400997),(877,17114316832),(878,119860593516741),(879,986391685037940890),(881,1121523315238051993),(883,72846488539933673122005160),(885,6107602964),(887,140754602877111),(889,128654135631912),(891,15906439365),(893,1035930181091786834),(895,9408961006404600709278),(898,579387977797812130688010534940),(899,1148554810351927391),(901,995399983804268701),(903,8486466146487339794487),(905,70730056554731647382904872),(906,17113276448),(907,9187564043224971853982),(909,56628808704041),(913,3959873584),(915,483369),(917,1121523314298650777),(919,1121523315104096440),(921,2088985),(923,1053944578661408867),(925,1144034166481862739),(927,8855495625552529318092),(929,981902378725433398),(931,981901275522916436),(934,139650460352552),(935,9445881512852390068410),(937,8523669583),(941,89620667891861),(943,1148520721666203814),(944,1121528812796190873),(945,69822948237350),(946,925737),(947,1220663),(948,981901279482806330),(949,8855337958876123979861),(950,756688307865763864),(951,92369178206270),(953,6308487193),(955,1143997876692230226),(956,1153058409308037273),(957,113262516822174),(1040,1116993324109840424),(1041,14462598659850004201478),(1042,1582191371073917402547305542893572),(1043,2089281327771555914135819929124868),(1044,1121523315708190921),(1045,69826370822199),(1046,1121523315305275561),(1049,1459212463790161989),(1051,9187518998431061581976),(1052,696345),(1053,9372067517708566462633),(1054,14499483139698522718212),(1055,1080992569067528389),(1056,7382818854),(1057,1121516717966819454),(1058,393241),(1059,15772475570),(1060,1153058408100339881),(1062,8154316667325106069658),(1063,8523595807),(1064,140202162479263),(1069,140204444623070),(1070,7382851658),(1071,508967238213845034),(1072,62129789820970),(1075,1121518367436087446),(1076,1769969080590188548),(1077,53882177364018),(1078,7584145453),(1079,53881774612516),(1081,483364),(1082,968391031363518614),(1084,1040449725718405270),(1085,409605),(1087,131953878958192),(1090,118761684787223),(1091,7969961783585560518706),(1092,1085496715363246236),(1093,1153058408234655928),(1094,1121523864994226360),(1096,1058466323385409690),(1097,9445854489053589078169),(1098,7584145444),(1099,4161200166),(1100,8523276326),(1101,5),(1102,8523472958),(1103,1153058409979510985),(1104,109408789782626),(1105,1153058409979633880),(1108,140754602877135),(1109,8523538494),(1110,1148521271623344282),(1111,1044962122311065769),(1112,1148521271623344298),(1113,6912786470),(1115,9445818463005818986669),(1116,116559172567189),(1117,843781),(1119,69825901346895),(1121,140200483880992),(1123,8707921653169563066538),(1125,62128715800608),(1126,495452590436966473),(1129,136905372803077),(1130,8523595831),(1131,8523538487),(1132,1121523864993988761),(1133,8523726903),(1134,15704367109),(1135,100066833342518),(1137,64986552030362042941857945),(1139,968391031162069145),(1140,8560329705973458780318),(1141,999917328803635350),(1142,9372067505057135509588),(1143,900819986737152054),(1144,463918595677020185),(1145,1044962122311327951),(1147,70126220762173494508462216),(1148,149742188193616512539712136254334768824324),(1149,21103766325435267874733969002140401670),(1150,59380205264969),(1151,5704663065),(1152,463922444504809545),(1153,5704925209),(1154,5839167513),(1155,8523276310),(1156,1035932929870848162),(1157,40134926082070),(1158,507929),(1159,3355680793),(1160,4161200150),(1161,5838921759),(1162,62129789829193),(1163,3020202016),(1164,7583637536),(1165,391858252256043033),(1166,8560329629548071542806),(1167,3691298838),(1169,14499438098204019703812),(1172,2292105426830165765949484571869188),(1173,210472778778042695788045320196),(1174,463924642386993193),(1175,8560262138234816569415),(1177,1148554810352263352),(1178,1153058407294886057),(1179,6577299529),(1182,1144031965580017722),(1184,62129655324720),(1186,8855491107653075984456),(1188,128658296946850),(1189,8523309081),(1190,8523571259),(1192,1121523865061089433),(1194,15435915332),(1195,1044962120432017571),(1196,127006882062499),(1197,3959873558),(1198,5839167508),(1199,9187302805307043135638),(1201,69826572542046),(1204,6107619408),(1205,62128514588745),(1206,5839167556),(1207,13221372007),(1208,5704925257),(1209,62129789829161),(1210,423386199232012313),(1211,770073),(1212,8560262141533687939208),(1213,463922444504834121),(1215,6577340471),(1216,60480052191267),(1219,129758144553162),(1221,21103583754033739709358545163446697988),(1222,7584071753),(1223,495452590436704297),(1224,1121515067961434281),(1225,981904030073307208),(1226,1040415),(1227,1144046262184214612),(1230,7248601129),(1231,900812292035035244),(1232,118761550553109),(1233,118761551593629),(1234,450596),(1235,62129588461638),(1236,9187446923243293974664),(1237,981903480318427332),(1238,1144051210657792216),(1240,15705358435),(1242,1044962120432017583),(1243,100065961246871),(1244,7584104516),(1245,450580),(1247,102266125508775),(1249,109411541172311),(1256,6107619353),(1257,655385),(1258,7583899673),(1259,1121523864993865881),(1260,60480052453449),(1261,8523726907),(1262,1121517267924459668),(1263,8560329705966277419090),(1265,12483739699),(1267,1153058409979502793),(1269,5704851476),(1270,62128984334409),(1271,62129319878729),(1273,71032767728592055201939643),(1274,7584202832),(1275,7583637529),(1276,1040453574143418569),(1277,11946778787),(1278,972894627433340969),(1279,15168135351),(1280,7584178217),(1281,9187406393047214530718),(1282,9187523502580377649304),(1283,6107603017),(1284,8523364145387386757278),(1287,51681946034245),(1289,3959873574),(1290,59380540809289),(1292,62129588461641),(1293,1148554810352271576),(1295,75264229422133447861936277),(1300,8523251547150365376681),(1305,1053958868621434964),(1307,69826169856094),(1311,855787295844130979),(1314,1153058407294771353),(1315,47832447107097),(1316,51683154124870),(1317,483359),(1319,508966135212163119),(1320,14026522656),(1321,51682885541955),(1322,140754602672223),(1323,1067481766225600674),(1326,9187383865151929393300),(1327,8670969634171249090758),(1329,1062978718501462174),(1330,1679549),(1331,12483739684),(1332,8523251548799699968169),(1334,128656686538949),(1336,7584104484),(1344,69825297080375),(1345,16108044397),(1346,7248633924),(1347,1148554810351902895),(1348,102266796236894),(1351,131953878958138),(1352,508966138702258250),(1353,139653681234029),(1354,8523595835),(1355,6308888601),(1357,128107803115717),(1358,7583899680),(1359,8670879544034813395106),(1361,3652793136153727483908),(1362,30830375736082308503060484),(1363,1085494518957285542),(1364,128655075156022),(1366,3959873562),(1367,279798931323641768027426439172),(1368,8560293671679284551816),(1369,1062978718233125037),(1370,34088820334630),(1371,139652608213087),(1372,51683154124822),(1373,981902380738797652),(1374,126458199302230),(1375,126458065084500),(1376,5704925261),(1378,151099661696032835897648551077282467414022),(1379,5704736793),(1380,1121515067961319577),(1381,1153058409308422345),(1382,1153058409308397769),(1384,15121510078609214046209153087049875460),(1385,1153058408301519001),(1386,1153058408100192409),(1387,1153058409979633848),(1388,1022421581367271574),(1390,62129655324713),(1391,69822948237334),(1393,7583809577),(1395,1080992566852010065),(1396,15121652085187000624538223610226065412),(1397,3959791657),(1399,6308864073),(1401,2089281327771039405301756061679620),(1403,999917329071923353),(1404,11275329595),(1405,1153058409375523029),(1407,633898146602668144122588954794),(1408,1044962122311393487),(1411,7584202829),(1412,17047027771),(1413,8486466146493447602262),(1414,5704663069),(1415,5704736797),(1416,770077),(1417,53881908928562),(1418,17114316895),(1419,51682885672982),(1421,7010605019008362463400),(1422,1153058409308299417),(1423,62128715833376),(1424,1044962120968724638),(1425,113812272791734),(1426,1153058409308414153),(1428,1040463),(1429,16644915299),(1435,2089303612203088261587729672962052),(1436,14499523693536048365572),(1439,1085494518957662409),(1440,1144014369366753362),(1441,696339),(1442,1121518367435841689),(1443,10182981076687983411221),(1444,51682885197843),(1445,120960977592474),(1446,69825095983126),(1447,75263823580189798806503448),(1449,1121515618521759768),(1450,9150544397105931665432),(1452,1117021365884412015),(1453,51682885148691),(1454,75263565060082927369904178),(1457,116558433779774),(1461,6912581673),(1462,17),(1463,3959660569),(1464,10403119253),(1467,120960977551519),(1469,423388398255300637),(1470,15772115107),(1471,15772082339),(1473,128106796474565),(1474,6912884786),(1475,70126220681059766974955570),(1476,1121523315976626377),(1477,51682885673030),(1481,8707921659766834159771),(1482,10256777031044749778965),(1483,51682885574723),(1485,10182981049200192692242),(1486,8191340774156578160792),(1488,13624737989),(1489,1053942376886542399),(1491,1121528813870317752),(1493,69826572542014),(1494,136902687924377),(1495,7181320242),(1499,1342130966160039973),(1500,85772108750997),(1501,51683154108442),(1502,990910679572381794),(1506,2693386778093149011972),(1507,204819),(1508,9187518980837935972488),(1509,47833655304214),(1510,30239925592086),(1512,954863186761908283),(1513,557092),(1514,884772),(1516,884777),(1517,855786745484386458),(1520,819738699293483032),(1521,6107602969),(1525,8892371093253722284185),(1531,579423041849193380587272323224),(1532,1121515067961442473),(1535,62125158744100),(1537,7969822187946138304648),(1538,62126366842921),(1542,900819988615970841),(1543,1153058408301404313),(1544,1121517267924459716),(1545,1751954682080706564),(1546,450601),(1547,4899495972),(1548,1004406083547381919),(1549,69822679760934),(1551,507933),(1555,6936818042710168133714),(1556,999917329072120009),(1560,140202632241327),(1564,3959873568),(1565,12396716472922987364384),(1566,1541626550355567458638367574507524),(1571,1085496717980688557),(1572,495452590437032015),(1575,131956563591277),(1576,124259311214779),(1577,140202632241335),(1578,131954214576300),(1579,8191322751511396016295),(1581,8744612477683811827868),(1582,6107619350),(1584,1564697),(1585,5839167561),(1586,69826169856062),(1588,2416156697),(1589,69520023853916902279889046),(1591,1153058409979240617),(1595,10323003935430875534498645089957017381335975641092),(1597,140754602614959),(1598,616563659809352239834249511062),(1601,1121499123834806441),(1603,8855491114250145751124),(1609,7248601156),(1611,3959873561),(1613,131953878474810),(1617,102265856147493),(1619,1053964373293908122),(1623,13221372002),(1625,69824827531289),(1626,97318457401512),(1627,7583998025),(1628,14027415752),(1629,1080992567792042070),(1630,118208372924567),(1633,119860459299015),(1634,8707921659766834151596),(1635,2285845),(1638,819742003801809045),(1642,75264155603631956639121576),(1644,130306423758996),(1645,1148554259388358830),(1647,7932955736241568293017),(1648,12684927138),(1649,121510733455532),(1651,1044962120968814750),(1653,1085494517682479270),(1655,7382851626),(1658,140202632208559),(1659,1148554810352115913),(1660,1121523865061089449),(1661,1121513418693992617),(1662,1121518367436087494),(1663,136901614297225),(1664,8670969634721742938284),(1667,8523224525002509721750),(1677,8523364145386782736542),(1680,9445818463005819003055),(1681,7932955736241568268450),(1689,9408879931715770310831),(1690,9371909859830469214270),(1691,74960411403111618080719010),(1692,1148540514955804839),(1694,9408879927317589729454),(1695,860287595661549730),(1697,1058473471284797641),(1699,119861129420868),(1703,842270998262964375),(1706,62129588461609),(1707,136355147202628),(1711,8855491124150649929782),(1712,8633932013240480686234),(1714,15503605923),(1715,102266796572730),(1716,1044962122311262411),(1717,139654621479007),(1719,1044962122311000235),(1722,1144046261109653599),(1723,75263712913305982071062686),(1724,1035945570563047519),(1725,8560329694978141315230),(1727,116559507521573),(1730,12818833502),(1733,126454038577214),(1736,4161232922),(1737,140202632011931),(1738,972895730300895381),(1739,129207851212949),(1741,1144046259230531642),(1742,1144046262184001594),(1743,1144046262184001704),(1748,9372026979813220671550),(1751,9372026982012110307454),(1752,139650460352638),(1754,120960977461407),(1756,15503679651),(1759,14832697541),(1760,139654621692134),(1763,8670965130571285889173),(1764,10872905879),(1772,542280003897311731716694786211),(1773,102265856557114),(1776,1053968771004227646),(1784,8707921659766834151599),(1787,927846539149631651),(1789,8670942610373790326962),(1791,102266796236910),(1793,8670992119180412764308),(1794,8560329705973794463902),(1795,70729171052474814881349786),(1797,999919528095088794),(1798,1004423127924138158),(1801,1121528814004437189),(1803,100066832859173),(1805,122060489162949),(1808,16644522152),(1809,140204377505982),(1811,1080963974650716214),(1813,986405430275440794),(1816,136351656140851),(1817,8855473085561676226654),(1818,954863182198333499),(1821,69521130789177803707940946),(1823,90068884536773368699174938),(1824,1035920280856084512),(1825,954855490180751444),(1829,1035930177400258623),(1831,1035944472729141307),(1833,12818833495),(1834,963872580543479866),(1837,140204444623038),(1838,131952670539835),(1842,8523251547150365376687),(1843,1058450378587398298),(1845,8117553799512148492474),(1846,126454038577246),(1848,8855491107654753665118),(1852,1080992568865448030),(1855,1053942376886517823),(1856,9372026979811073187934),(1858,876585),(1861,8634112146777865838632),(1866,954863186761891894),(1867,4161232938),(1871,1049460773398061206),(1872,100616186830999),(1874,8855491107651935109226),(1875,8634112156673470488634),(1876,9187478466035623321762),(1880,4161118249),(1881,7584145455),(1882,6913015815),(1883,963853888912842807),(1891,126456052408487),(1892,8634067138825112166552),(1895,3136257261247286870022),(1896,118208372875415),(1897,855786745887121574),(1903,1121528811856789657),(1905,1121528811856781465),(1906,69826169856059),(1907,116559507521595),(1908,9408681751889541669027),(1909,1058448727709048926),(1915,59380809244745),(1917,8855491124150649340006),(1918,8523538491),(1920,69826169856087),(1923,970579147049783329211019296774),(1926,483348),(1927,5704925213),(1929,131957301944492),(1932,770079),(1934,17181958169),(1935,9408961006404466049108),(1937,616563659809334222686961025174),(1942,1153058408234557609),(1944,15906349212),(1945,1035920280856125542),(1948,1053968767917064298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2227489 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4a332c9a50f6d 0x34c28946a381a6 0x1a410b8cf48d5f 0x1db43c946b380da) (w 0x39600680e48d9b 0x4aa071c00d01c5 0x20c031400d801a 0x4ae15680628107)) (q (w 0x18a04bc09700c5 0x2d40314127824e 0x37e06f8062816b 0x18a090c12100c5) (w 0xaac09540638236 0x4ae15486588237 0x238a156c1211ac1 0x1c0ca42ab8556))) (q (q (w 0x100629f8400832b 0x364a1dac3b50095 0x235c0a1453f82ca 0x196608d8dfa8287) (w 0x182a34ec5370d39 0x11fc1c1460b892a 0x1b5608d8d368707 0x14a2159c0310565)) (q (w 0x540be4529961e 0x1c0e75a8c7682fb 0x1c7e3ed89ed0fd1 0x248c33c83310789) (w 0x161a198c29f0cb6 0x6ac1bb43c58a8a 0x1d2e43485510a9e 0x137617284c109b9)))) (q (q (q (w 0x18ea3abc5070ee5 0x2823b6c5e5065a 0x192c4f347738146 0x13ec27b87d30f8e) (w 0x115434f86948eff 0x3c6429581150846 0x135c26a8087025e 0xdfc1c087c30efe)) (q (w 0x11942fb86eb08f6 0x16d46ed44238f8a 0xec234fc5430f9a 0x14b40a7831d0e0e) (w 0x5ec48689d50486 0x1f1409f8785007e 0x151409187c9140e 0x1c1e3e187d10a86))) (q (q (w 0x1f1c3e9864b15f5 0x5ec29684f709f6 0x281c3e2813f0f0a 0x306a3bfc7d10af6) (w 0x14843d789e3037a 0x1c09187d30a4e 0x1dfc3e4481d8af6 0x1dfe3e187d1103a)) (q (w 0x5fc09f89d30f09 0x1f3c22985690722 0x1f442bd87070efe 0x1474255417f8f86) (w 0x13fc3d7861f0a36 0x107420789bb0b46 0x268c27880a300ae 0x1e145a98c110cc2))))) (q (q (q (q (w 0x1443e689d50f8e 0x27bc3e287c91432 0x324c1b68d9b0f86 0x12ae3e58c9b0f9e) (w 0x243c34e874b1045 0x33ec3d789e30652 0x1e143b4890d178e 0x21b437687590e4a)) (q (w 0x3acc3cd84ab175a 0x1f2c3e78c9b0eca 0x6c264846c8957 0x12ac27fc2eb000e) (w 0x3b7c50387c28e0f 0x1c1c27f87c905d6 0x1da42a587c48ed3 0x1c1e17587070b02))) (q (q (w 0x6c3e484230955 0x184414380588847 0x30444ee83c1016e 0xd742d680990afe) (w 0x144470683ad17b2 0x367432c80df10ce 0x108c5bf879b0976 0x13d44508cfc8133)) (q (w 0x26475385370c72 0x26621187cb0fa6 0x367404c858119f1 0xb7a04cc4230976) (w 0x33f2143c7d309fe 0x70c45983910c8e 0x2643d782870f36 0x26621187d30f96)))) (q (q (q (w 0x1f4c27d8a890fa5 0xb7a143c0990f92 0x5f415e42df8ec2 0x186c14e829b17a6) (w 0x328c5ec82b50b8a 0x2dac0f487590e4a 0x11b21aec7d309f6 0x13fe3cd83c185ce)) (q (w 0x1f2414384bb06ba 0x2663e584230132 0x328c5e989a10579 0xa1e27f842303d2) (w 0x1e6c2c082e708f1 0x22cc04780c315e6 0x22fc24e84a5172e 0x1f0c01f8501072e))) (q (q (w 0xa1c26484c50f0a 0x108c37687590e4a 0x1f1c6ce87cb0fa6 0x26449e408f8132) (w 0x1c255408f811e 0x30407a4099811e 0x13d429640c390ce 0xd402887c70186)) (q (w 0x1e6c3e5878502f6 0x2a3c2118cf70f86 0x30e04780070f92 0x30c56a8c150f5d) (w 0x23c2118a8f0c96 0x2bec38740c38f36 0x1ebc04c864b0b02 0x23c00387c90846)))))) (q (q (q (q (q (w 0x192c63740998186 0x1c1c4ea8784850f 0x33ec3e182870f9e 0x108c04780c30132) (w 0x26606f8272811f 0xaca061c16f1351 0x13144d642b38986 0x16d42aa435d8af2)) (q (w 0x1f343e987371946 0x6bc31b839e8847 0x23c09f8d66835f 0x11e63b2879a873f) (w 0xe7c174807d151d 0x1f321cfc08f027e 0x1f3c2b985211d0a 0x23ea255c08f0eca))) (q (q (w 0x13ec19784d507da 0x1f4c13c827d121a 0x1d64392864b07b2 0x1e1404785590dda) (w 0x1f0a13cc7cf073e 0x9e4566827d978a 0x2ffc63482b50c36 0x1d6439284ab037a)) (q (w 0x1e6c3c2808f0dda 0x9f213ccca3073e 0x9f637687590e4a 0x108c255c5430c0d) (w 0x9f4262849106da 0x1e1404782bd0146 0x1f240038ca3073e 0x9f43c2427984f2)))) (q (q (q (w 0x9e4176872f073e 0x9e61cf808f1946 0x1f1c54b84f513f1 0x1f243e78119155e) (w 0x243c0d9800719ee 0x278c53383b10652 0x9640bf8cfb0f5e 0x1bb439283d9121a)) (q (w 0x9e41cf8785011e 0x9e441c87c484f3 0x1f121cfc78504fb 0x130c3e3827918c6) (w 0xe7a1ecc7c3073e 0x1eba1cfc3d90996 0xe7c047857312a2 0x305406b879a87b3))) (q (q (w 0x9f43c283d9073e 0x139c0bf40d7811e 0x1e6c7678e55011e 0x1c943b289bb056a) (w 0x1f3c13c87c50eb2 0x1f120bfc29701ae 0x5fc3c28279092e 0x1f3c118847882ff)) (q (w 0x14e43e687af01ae 0x1d3a118c17f011e 0x27b43e2427d8cee 0x8c406b87cf04f2) (w 0x193c56542318f86 0xf66174872a873f 0x5fc3d7823107de 0x1f1a1f7c279011e))))) (q (q (q (q (w 0x1f141cf84bf1966 0x1ebc11883d90f0a 0x9e406b808f02fe 0x1f22047c0070fa6) (w 0x132047c08f07de 0x142c427417f8722 0x22fc2f88c488463 0x22e0458b9a84f3)) (q (w 0x5866e481610019 0x1f721cfc5b50f21 0x16d43f543ef8b6a 0x6c0fe89708847) (w 0x125e2da87f688f3 0x1c120a9c50f02a5 0x37a27fc5b50b8e 0x142e1d480e11642))) (q (q (w 0x1c4287cb09011d 0x2aa22aac007017a 0xf8c3bd4607992e 0x216c32283df0ade) (w 0x2c7458480fd0666 0xbd42b98ad71146 0x2c2207ec607073e 0xafc07e83338c96)) (q (w 0x10ec38b40fd892a 0x216c322860d0696 0xf8e2b9864b18f6 0x16b407e8aa91612) (w 0x181e3b08a8281fb 0x18c454982e705bd 0x2b1c21184bb1436 0x160417a8607073e)))) (q (q (q (w 0x4dc44b46079506 0x2a9c03781bd1552 0x135429a89b10b22 0x2a0c23584f70c3a) (w 0x181c24b800706ea 0x125a2c8c29905ea 0x16445498efd0c0e 0x181e2da88088b23)) (q (w 0x16462c887270de5 0x144628a85110015 0x98c01c83cb0c21 0x341c0b3800b04da) (w 0x33ac08d85751452 0xb9c04e463783b2 0x18de2d68a830c6e 0xe9c25984bf0139))) (q (q (w 0x15d41d3895701be 0x140454946479506 0x1c1648284228ddb 0x36e40938241194d) (w 0x2a4c2808a4906ea 0x1644047870519ee 0x27432384971506 0x9061c883ef073e)) (q (w 0xfbc12083d90139 0x191e1a082ac8483 0x1c16541857512ae 0x2a0c06bc59101ad) (w 0x1c163828707813a 0x90438289b50015 0x90654183ef0aea 0x20e41f284c50845))))))) (q (q (q (q (q (q (w 0x15d41ec839f007a 0xfbc22c83a50c6e 0x90604e8a830482 0x18de2bb81d90add) (w 0x12cc58d86270c1d 0x37c56c869f03c2 0x15a42b785910236 0x25642d6809d0ae6)) (q (w 0x37a34fca830c6e 0x15cc04e470592b2 0x1a7c03383c70e1f 0x20e421143c79506) (w 0x193401884bb073e 0x1dec69c843b0c1a 0x12dc03381e10aca 0x2a0c34f87050966))) (q (q (w 0x15ba1e3c3c70b5a 0xf1e54183c70e1e 0x1c1a34fc33f0e0d 0xea434f800b0682) (w 0x27fc047469f878e 0xb8c2b3809d0b22 0xf1c08d869f01c2 0xb8c387850a8e0f)) (q (w 0x46c54187071412 0x2721e3c69f078e 0xf8e54185ad07c6 0x187c04e82e70201) (w 0x49a285ca8300de 0x23c1ba84eb1b72 0x10f42808b091492 0xf8c54983910882)))) (q (q (q (w 0x1a7e28583c7092e 0x125c0938e531c0d 0x1b41f18a93078e 0x2db444d88248e0f) (w 0x18740a9829b04ce 0x11ac52480290726 0x23c38383750a12 0x20c29a861f01fa)) (q (w 0x108434f89590ad2 0x2a4c1e384970482 0x2a0c2b9850b07c6 0x23c323800a82a7) (w 0x15a42b780fd03c2 0x142c2b983ab12b2 0x9041d983c7092e 0x3f604e81531506))) (q (q (w 0x192c321843b0bd5 0x192c30680d702a7 0x2a0c04e85730b5a 0x9061768ad681af) (w 0xdd21c9c4c91145 0x2a4c2aa83c780be 0x27407e8aa901ae 0x36e4093812887c7)) (q (w 0x125c1ba84f519fa 0x23c46b805f0c7a 0x2e8c554813f1612 0xf8c06b8a9301fa) (w 0x48c1764421813a 0x235c24b84bb0c62 0x2a4c07e8aa90842 0x2742b983e301ae))))) (q (q (q (q (w 0x35c54983c71506 0x181c06bc0fd1552 0x2a0c32586ec81fb 0xe5c4d88560878f) (w 0x108a1f1c0d701fa 0x2402210c0d708f2 0xf1c23cc2b50c36 0x12540d8842115aa)) (q (w 0x2f12210c6f301fa 0x23742da81b10ee2 0xf8c0138421073e 0x295452443e38de6) (w 0x1c325834306ea 0x23c07e83971506 0x29241ba44218b22 0x2a4c13a8501059a))) (q (q (w 0x35c4d885b50842 0x3f41cb84950766 0x13dc1e9427587c6 0x3f41cb8a490a02) (w 0x1c46b8a92859b 0x9d455482cd06ea 0x16043b082f084eb 0x24b444282c8859b)) (q (w 0x12ec4d886f30386 0x9d424b80d70036 0x2a4c5d18aa901fa 0xecc54182cd000e) (w 0x6c0038275092e 0x68418640fd81ae 0x27fc1c480df14ca 0xb3c1698b09011e)))) (q (q (q (w 0x18c413980070782 0x6c25d85ad00ba 0x125c1d980fd01ae 0x35404742cf84ea) (w 0xa1425d8b09012a 0xb3c07e80d71506 0xecc06b80070036 0xe7a07ec275092e)) (q (w 0x12ec261842317c6 0x3f41ba8275092e 0x13ec6298a92850b 0x1644047852d09ea) (w 0xe7c07e837502f6 0xecc06b82850ae2 0x1bca142c275092e 0x2a0c2a981b10ec2))) (q (q (w 0x35c13a84971362 0xb3c2a689a4859f 0x195a167c2851552 0xbc63258a871152) (w 0xf4e5548ba3110d 0xa5c06b89b10c39 0x192c54943e39552 0x108c25d862f07a6)) (q (w 0xb3c14b83e308ca 0x3f41ba82851552 0x3f65418275092e 0x9962b082650ab9) (w 0x184a07ec0fd0139 0xdd213ac35f04ee 0x35c23b801b17c6 0x131444f4285813a)))))) (q (q (q (q (q (w 0x27454180fd07de 0x184413b8844859f 0x3f41f7857f0b5a 0xf1c528809d1506) (w 0x108c167817b092e 0x2fda167c09d050a 0x13ec1ba84f5098a 0x3ac0bd82cf0a5a)) (q (w 0xa142118cf71526 0x27454180fd07de 0x42c0558132878f 0x2c1298ca709fe) (w 0x30a41ba83c701c2 0x141c27d850510ce 0x5ec167852d09ea 0xa142118cf71526))) (q (q (w 0xfbc541809d0b8a 0x2544554413381fa 0xfbc2658a830afe 0x274099839f01fa) (w 0x6c1ba846512fe 0x35c04e89b10846 0x305421986f2850b 0x4cc1cf80fd07de)) (q (w 0x2aa2142c09d050a 0x4cc1cf82851dc6 0x2a0c07e83ef013a 0x3f65ec879c813b) (w 0x1d343d680d50e25 0x2742648bd90f4a 0x18c476f864b0b02 0x13241748ad500fa)))) (q (q (q (w 0x4ce5ec879881ab 0x354264809d084a 0x1ed43b08132850b 0x192c3e085e7119a) (w 0x27403e87b9050a 0x3543d887bb0a72 0xa16175813280fb 0x1f606a809d00fa)) (q (w 0x35403e82851dbd 0x12ec10f407d813a 0x1b2a142c07d174e 0x13143da87b1007e) (w 0xa143dc86310976 0x1d5404e81330b02 0x1f43c187210dd2 0xd8c5b781348267))) (q (q (w 0x96433986530e96 0xc2c1af86a70d52 0x153c5e381ab121a 0x14e40bd85b917aa) (w 0x17dc04e81e9026b 0x1c8437487550f76 0x4cc176807d0f06 0x164c30e413380fa)) (q (w 0x27fa12cc46b09aa 0x2be404742858a86 0x1e3405787e6859f 0x1f545638786873f) (w 0x1e7c5638780878f 0xf8e2f08f0687a7 0x12421f7c7650f59 0x3652210cccd0712))))) (q (q (q (q (w 0xfbc40c44238eb6 0x10ce3b287a687df 0x22545428ecf0dd5 0x1d4438e879f0f46) (w 0x13fe21985b11aaa 0x141e4018be30d45 0x21fa285c57d115d 0x1536069814f05ce)) (q (w 0xc0a2a9cb710605 0x2f6a2aacb7118c2 0x29b22aecce318c2 0x124c10c82171c06) (w 0x13945a584e913ba 0x157630f80bd0aba 0x49c6b28b7f04d1 0x1fe411c84c50f7a))) (q (q (w 0x2f400389dd091e 0x9a60698b710c3e 0x1216242883f0c55 0x164625d8d750a59) (w 0x12442428547024d 0x34c5b882690b22 0x1a8c0bd80bd000e 0x9a42aa855c84d3)) (q (w 0x193c35180d30c3e 0x1ad446a4269800e 0x27fc3de82bb0472 0x2f4003881904d2) (w 0x9a635c83f48473 0x27ca15dc5d30fc5 0x13a45a5800b1b6a 0x2dfc2db81270256)))) (q (q (q (w 0x30543dc448593fe 0x1eb40d88a708aab 0x150440785390af6 0x1e922aec8151032) (w 0x15e42c285d51d0a 0x2a0c2bc85851e72 0x1ea45418bd88b23 0x4d22c8c5910b0a)) (q (w 0x1dd438487411506 0x16222c9c6a31022 0x164e2c8859303d2 0x174e3ed85d50fb9) (w 0x357c155c2ab0169 0x1fd433080a31376 0x1c7c4dc836d12d6 0x26c43ff878f05d6))) (q (q (w 0x1eea2f0c5d313aa 0x198405189bb0556 0x119c1b680510fee 0x1e4417589ed1372) (w 0x27542f085d51002 0x16241da89b10ba6 0x203a155c5910b26 0x219c3fc45418a82)) (q (w 0x14b406084f50ada 0x14e447e87ed01ea 0x1f7c3d4817b006a 0x1d9c32f40358d46) (w 0x1e043d080310cc2 0x1e7c1b689d512d6 0x1e7429c89ed1372 0xd42c9ca010f46)))))))) (q (q (q (q (q (q (q (w 0xaac541857b0b22 0x1f7456e87a6806b 0x15ec2c880351022 0x29c201ac2ab1506) (w 0x12440d880a30572 0x32dc3f587a70992 0x1d5c0d742b99022 0x1cf415c859d131a)) (q (w 0x20542f287a70ee2 0x15645738811000e 0x16443ee85cd00ba 0x6be01a82ab0af6) (w 0x6bc2bd85d7005d 0xd4003855d0556 0x1fe408c87bc806b 0x1fa20d7c6a31006))) (q (q (w 0x175c40042ab88ce 0x235c25c42b99006 0x321c57d862d0fee 0x175c01a81e91072) (w 0x175c21986350c9e 0x2512233c6350b3a 0x119c26584b9996e 0xae428483048abb)) (q (w 0x1fdc2ae882d03ee 0x12e2284c5d7071e 0x119c1c7850909ce 0x10ca25cc5d70866) (w 0x119c25c8c87027e 0x26b21c7c38f0bae 0x18b2233c0350c6a 0x144c32782390a9a)))) (q (q (q (w 0x18d401a84670976 0xae211cc38f01a6 0x2b1c3e780bd0dd6 0x321c1c786a3015e) (w 0x42c05042398472 0x25dc35142b98182 0x206439986a2871f 0x17e446144678472)) (q (w 0x5ec1ad835f063a 0x1b5a284c4670973 0xbb45388941034a 0x3f2289c787007e) (w 0x2a0c28986e3131a 0x314429a85670c62 0x30c469984f5094e 0x119c1d483a70016))) (q (q (w 0x144e01a88510a12 0x12cc5a984bf0b19 0xc540858dc91776 0x30c41a2826f09ea) (w 0x1e222a6c2b1092a 0x20a467e87910ed6 0x6742a684cf081a 0xd4289856f0ad2)) (q (w 0x32dc155440d8a12 0x8e428485408557 0x142623385d50f1e 0x1e94289c76508cd) (w 0xd42a582aa8a9b 0x2eb42e9455d88ce 0x119c2a682eb0aba 0x119a284c8090a12))))) (q (q (q (q (w 0x2eb43ee42ab8556 0x12e43c884ff0556 0x119c2a080070baa 0xbac21942ab8472) (w 0x12e43c882ab0a96 0x175411c8541006a 0x1e42155c50908ce 0x119c11c88150972)) (q (w 0x103409b8ae28867 0x10cc01882eb0f4e 0x8e440a80071002 0x197a09bc2ab08ce) (w 0x1e8a219c08f063e 0xbac155840d1402 0x103609b8467000e 0x24a4198836f0811))) (q (q (w 0x83c0a48113021e 0x36441ad87230b2a 0x1e743cc84531d2e 0x1b943a8871d0f46) (w 0x103404784331402 0xaac27380310bb2 0x119c2d8800705d6 0xbac11c83ef026e)) (q (w 0x193c59282ba841f 0x83c15582390f2e 0xb0614f82c08577 0xb02198c78317c2) (w 0xb541988c0d063e 0x2e2410784670182 0x3144047856b037a 0xb0625d82ab006a)))) (q (q (q (w 0x133c50481d705d9 0x15ac16088670a3a 0xaec10782ab0ad2 0xac1c442c1806a) (w 0x12440eb8419007a 0x12bc6ca84cf13ba 0x75e2a284bb0ace 0x12ec16ac2f313b9)) (q (w 0xc0c786808e85e7 0x25c2c388670c82 0x15bc1d382f30146 0xb0430f854503ae) (w 0x83c155803515f6 0x6441441d78576 0xf42c983a7097e 0x4dc1558467006a))) (q (q (w 0x83c15d80071506 0x4de28188288033 0xb063c485a913a5 0xcc6160861904b5) (w 0xaac2338019026e 0xaec00381d7041e 0x19240b38e048033 0x75e2b483a90962)) (q (w 0x2234107c2391b5d 0x6401a8631097e 0x1c19884668577 0x236431884bf0576) (w 0x6601a8019111a 0x315215dc2b10c41 0x23dc30f82db048a 0x2f2411781d905ce)))))) (q (q (q (q (q (w 0x7dc55b853085b7 0xaac09f879702f6 0x1f8c00c846708a6 0x2052107c20f0472) (w 0x8e410787ad1402 0xba42a5420f88ce 0xdbe4ea84668663 0xdbc3c5896b0f19)) (q (w 0xcc4003801908ce 0x1f621b7c035041e 0xdbc3c387d713a2 0x1c00c80350662) (w 0x21c00b436f841e 0x13dc4ae84d71622 0x1f543eb879d0fb2 0x5e3ee87290eba))) (q (q (w 0xa0614085b11281 0xa043d0896b0f45 0xa044b887ea8503 0x3ec4af4017802e) (w 0x76416d84cd0c3e 0x119a07dc82d045e 0xee41078007002e 0x641b780fb0472)) (q (w 0x1e2a00bc0350556 0x18044ea87a1027e 0x1fdc3eb84530b62 0x4fc30087a28503) (w 0x20042d887d908a6 0x247418e88c285b7 0xb6c3c6836502f6 0xa0423587d908a6)))) (q (q (q (w 0x1c11c83b90e86 0xaac00c820f002e 0x1e321b2c03508ce 0x1c4b5836f93aa) (w 0x83c00b80070c66 0x1f9a206c36508ce 0x10344b582db12e2 0xaac107800706ca)) (q (w 0x2a9424e42db88ce 0x96426a82a30542 0x1ec43ec82a389ee 0x156416d87dd0de2) (w 0xaac1078017000e 0x25c43f2401786ca 0x5c3eb8281041f 0x119c155801906ca))) (q (q (w 0x83e10787d6802f 0x1e32140c9770f05 0x5d44ba86e10546 0x5ec38a891c82eb) (w 0xa5c12c42a3818a 0x25dc3c0425989ee 0x13dc12c879907b2 0x1e9c3d680070f46)) (q (w 0x5c15582390a26 0xb9c08d8a2885b7 0xa8c3c6409b8136 0x2eb410f817509ee) (w 0x156411c872f0772 0x26c00383b30032 0xd4155801705b6 0x1e4412c878c82eb))))) (q (q (q (q (w 0x5d417580070546 0x87c01a82ab05b6 0xd404d817505d6 0xb6c00b80190556) (w 0x2b34522814c806b 0xd435f87c10c9e 0x5c155823905b6 0x1ff425c878a806b)) (q (w 0x8e42338017175a 0x1e8200bc019006a 0x6401a80170a26 0xd648a8818802f) (w 0x53640a8a011031 0x7dc4038be30499 0x5d60a687ad0fe2 0xa5c29c873b0c39))) (q (q (w 0x7e467d87c103ee 0x5343d6858502ea 0xd43f1414d902a 0x20642d88017029a) (w 0xcfc0054035902a 0x123a0a6c30d0682 0x2e0c04a4175816a 0x12cc0b48420843f)) (q (w 0x206211cc4bb19fa 0x93c3f1424d9196 0x95612a83ee849f 0xd42a189ff0a1d) (w 0x27fa12cc3310b12 0xaa40688ea10a8e 0x132412c80d51b62 0x34612782e90082)))) (q (q (q (w 0x1f0412784c904a9 0x1d245e240d181a2 0x1e5c3f1877d0e22 0x3463d681b101a2) (w 0xa7414d83b717a5 0x6c45ec82b50b8e 0x1df4388874901ab 0x2a12ac7ad0fe2)) (q (w 0x1164181812b0682 0xaa424883e716e2 0x9641b68bd284b3 0x15fc19884c50362) (w 0xaae5498bd88547 0xf415582a31b61 0xfbc2bf82510662 0x34606887ad04aa))) (q (q (w 0xdb4295892f1715 0x13ec401425192da 0x13ec1ce87fe84ab 0x132c128425584aa) (w 0x21a41f588228547 0x44e29d811315a2 0x92e125814100b1 0x1242155c5470b49)) (q (w 0x50405042db816a 0x14f4152861c8283 0xede27e8f1886cb 0x27e443c816901c5) (w 0x113427c852a81c7 0xfae0938bda87cf 0x3421f7c1270625 0x11b2206c0070d7a))))))) (q (q (q (q (q (q (w 0x10342bd801b090e 0x108600380d105ce 0x49c5018d4f0141 0x13d40018a5f0442) (w 0x108417983af131a 0x7dc5bf8ce30fc6 0x6c2c284ed08c2 0x2064068840d0af6)) (q (w 0x1e5a206c11b000e 0x1b4400d83310d8e 0x1c068840d0b02 0x8140d289a4881b) (w 0xa2c2c0854b007e 0x4d2210c00701a2 0x1c443a488151526 0x2df415883ea826b))) (q (q (w 0x24443e9831d026a 0xbac3cb8c97018a 0x7a426883f70842 0x1ff467185f70f82) (w 0x1c20680d1059a 0x344262825c826b 0xcc07a425d800e 0x49c0cb819d03fe)) (q (w 0xc74158862117b6 0x31464b8d350fa6 0xa2c2c087c1092a 0x974175879702f6) (w 0x1c068840d19c6 0x26dc4334033826a 0x3d6671838d17b6 0xac407a831d06b5)))) (q (q (q (w 0x65c1d8835a832f 0x1e5c0bd80330ffa 0x34409a825d05d6 0x3da019c007081a) (w 0x65442184cb0986 0x1c06880330fe2 0x8426580f68067 0x3440ca80330fe2)) (q (w 0x10342df4021800e 0x860108007017a 0x5ec5668a9d0fc5 0xcc40c80210c9e) (w 0x136207bc0070f2e 0x2ac22684510652 0x3144dd85331222 0x5ec2de82330e92))) (q (q (w 0x3cb410f8238826b 0x4d447687fd03f2 0x11dc3e080d10c9e 0x2fe209ac8190f2e) (w 0x3dc09a4197898a 0x13b420684d107ee 0x1c019802119c6 0x4d605d82da81ef)) (q (w 0x132409f822b101d 0x206401085bd01ee 0x34420687c10066 0x2a8c5c54021800e) (w 0x1c39a403389aa 0x87e3508e3e81ef 0x62a115c5430b49 0x23c41e6418b9602))))) (q (q (q (q (w 0x247c48d8bcb0602 0x23b43f18397018a 0x1c443be8477098a 0x31640787970f82) (w 0x12fc26583b90eed 0x201a119c7f1049e 0x5ec126423980a2 0x203c11c802109c6)) (q (w 0x11dc47684c50fc6 0x13243cb80c50d8e 0x342062c0d10466 0x1f4a11cc0c51076) (w 0xb9c3e08c970576 0x34401a85430472 0x8cc2648797018a 0x14840de8a46806b))) (q (q (w 0x1b1c3e081430246 0x1e5c062857b006a 0x8cc23b84c911da 0x28c177403581a2) (w 0x842428035091e 0x8ce23a8796818b 0x199c02c828b0369 0x2e605c80b5062e)) (q (w 0x3443638c390f81 0xfec05c879702f6 0x123c06287d31cd6 0x2e606880350042) (w 0x3443cb86c705dd 0xd40518475018b 0xd423a41b581a2 0xefc5a0423981a2)))) (q (q (q (w 0x1a9c35581ab1826 0xad41af89170506 0xd6c3e08327052e 0x3140bd80a50d8e) (w 0x2e440382390f2e 0x17dc0f487110e92 0x16ec20440b981a2 0x1aa433a883d088e)) (q (w 0xa0c1f6836d0d4e 0xca41af89170922 0xd6c15a80ab064e 0x1df440381b5018a) (w 0x17dc0f487110e92 0xd40bd80b9102a 0x1e5c36387c1052e 0x8476440c581a2))) (q (q (w 0x11d401a80b9018a 0x1dda05cc0d1006a 0x1fc40ca81b70472 0x2e601a80d10172) (w 0x3160688585049d 0xd406881590c61 0x2adc12840c5818a 0xd44ea823282b3)) (q (w 0x3140fc85850fc6 0x65605c881901a2 0x31401a80211779 0x20642de880f0a6e) (w 0x1543e040218172 0x20cc0c38cfb0d62 0x18744dc87e306c6 0x1b0455b889509aa)))))) (q (q (q (q (q (w 0x1d2401088070e76 0x31423b80d10e22 0x203c29b81950ffa 0x26b2010c0b91032) (w 0xd405c80210af6 0x30ec296402181a2 0x1562a18b3e806b 0x2bdc4d4815f0279)) (q (w 0x11941cf40b98992 0xa5415b8b6304b6 0xc741a884c30c42 0x133c68d864903ae) (w 0x150c2b480071712 0x1e2c026878c818b 0x60c0e980c5000e 0x150c2b483910ad6))) (q (q (w 0x3184324404d8af6 0x31408c831909ea 0x150c2b5818303a6 0x31410e804d0af6) (w 0x8bc2b5818303a6 0x346026857b0a86 0x3443f98a470f6d 0x60c0e980c5000e)) (q (w 0x150c117856b037a 0x1f62026c04d0af6 0x12744b6837f09ee 0x150c2b48391000e) (w 0x1f52068c6350772 0x1c06887e712d6 0x1cac31a83b9041e 0x15ac0e980c5027e)))) (q (q (q (w 0x24cc35181830a86 0x134075857b05d6 0x20ac0dd8638809b 0x34624e820e818b) (w 0x150c2b4873f0755 0x1ac0a68162827b 0x9b4322414d80d2 0xfd20b1c5750c2a)) (q (w 0x60e1b186830b6a 0x7c20c3c5371d69 0x7e20cac0270046 0x32dc00c872d009a) (w 0x15ec2de85f7122a 0x193a00cc1870e72 0x1c7400c8729026e 0x61c39c85f7032a))) (q (q (w 0x9c01181ee8033 0x20b44838720832b 0x192c3a481950e3a 0x1ce401280190e82) (w 0x20e43964019830e 0x6425d84c30e32 0xc448f87208033 0x61c39c8027004a)) (q (w 0x2bec079872c832b 0x6401180250af6 0x65438c81870e72 0x228c0f8874081e7) (w 0x6401380230976 0x3cc38e81870e72 0x9c1dd872c804f 0xa400c8b250e52))))) (q (q (q (q (w 0x660c387390046 0x317428080f70e91 0x1cc40128029094a 0x15f425640198032) (w 0x6600c87448047 0x2cfc1d3845f0965 0x151465e40258982 0x15f42a1859a804f)) (q (w 0x16ac21f86708053 0x3de71887d081e7 0x61e3098d210519 0x1ec20cac5550f49) (w 0x1ed20dac79d023a 0x37208ec7a1023a 0x2db441341b791ae 0x7be5b6866a83af))) (q (q (w 0x16a0f8cb6d1079 0x19ba02dc01916da 0x19d2117c01916da 0x19e2119cb6d0032) (w 0x208a11cc01916da 0x194a126c01916da 0x6432d424f8032 0x645b68ae884bb)) (q (w 0xc0600c892285df 0x2b1218bc0190cb9 0x2aba1cfc01916da 0x6429443b98032) (w 0x6459c43bb96da 0xfae5b68b36879b 0xfde00c8b6d1789 0x3c600c8b6d01e1)))) (q (q (q (w 0x10265b680191315 0x23e21dfc019077d 0x304a206c01916da 0x6449544218032) (w 0x64767443396da 0x2db4494444796da 0x64008445f8032 0x11865b687028023)) (q (w 0x71a233c0190d0d 0x6400941c796da 0x6461e401396da 0x640b8447596da) (w 0x2db400c837682e3 0x645b686ba86ef 0x645b6817c894b 0x2db400c874a82fb))) (q (q (w 0x2db400c83ec895b 0x645b6804487db 0x645b683e2808b 0x2db400c80d487c7) (w 0x645b6811281ab 0x44e11981ee8033 0x1a5225cc24f03dd 0xdae1b584c1862e)) (q (w 0x35ac27b80071009 0x3dc30e44d18ff6 0x138e09384e889b3 0x1de06c807719b5) (w 0xfec733814100b1 0x506092830f17b6 0x204a27fc2971c2d 0x27ec156406580ca))))))))) (q (q (q (q (q (q (q (q (w 0x6340b58125062a 0x2dda0c6c2b100d6 0x5ac0b4838d0282 0x6ea0a0c18d0562) (w 0x284051863d1376 0xc74010835116fa 0x2f6c0c6834102ce 0x50470580070562)) (q (w 0x6dc03a4503824a 0x12c30784b11036 0x18840508543090e 0x11c1a0816716fa) (w 0x634110814d048e 0x2f6c00385030c9a 0x50427282b11c16 0x4a467e404b824a))) (q (q (w 0x5c03241298a22 0x5060b9845e80cb 0xf520a6c3490919 0x4643dc418d83a6) (w 0x11720dbc78f0ffe 0x74e306860f0622 0x23c192894b0d99 0x90c67d803e8623)) (q (w 0x188424d856a8487 0x15b43fc434980da 0xd0c33488ac87ab 0xf3e02b83ce88bb) (w 0x30a2246c06d0dcd 0x306429245038a36 0xf6c21d82488a13 0x31aa1edc64b10b6)))) (q (q (q (w 0x2b7a289c11b01be 0x9ca28dca810d6a 0x325c3c342918522 0x82c1f645298f62) (w 0x82e0878111041a 0x72e11c86990395 0x8360368069042d 0x62e321818b0c89)) (q (w 0x19121f6c16518f9 0x6b40f745318686 0x101e23b84068a83 0x1e342038bad0fb1) (w 0x17743db44079072 0x5660ac87f28a97 0x20e43c682eb1dbd 0x10ca2a6c4071006))) (q (q (w 0x17141bf886f0356 0x15343ec8a150b8e 0x152a219c6fd0a6e 0xdfc6a384c30062) (w 0x10cc3ff88390f1a 0x101c401864b0042 0x132c01181588a97 0x10cc3ff854b0fb2)) (q (w 0x101c40185810c96 0x1fca0acc8390f1a 0x182421284c312da 0x29143ec837f08ee) (w 0x56641c878d02b2 0x12ec60889a309e1 0x5e40f883e2880f 0x2a7449b89d902e6))))) (q (q (q (q (w 0x151c16d43e38a6e 0xf3c789840f0b46 0x2d4c3f98c11080e 0x27541f188010f1a) (w 0xf8e40186fd1432 0xddc194869d0499 0x26ec5e3890d0156 0x2b2467d878d0f6e)) (q (w 0xdb41f187d91326 0x225464982570356 0x5643f386fd10da 0x16a055c8030b7a) (w 0xee43528a97085a 0xca40d58211121e 0x217c42e8297192e 0x5c3db86650a72))) (q (q (w 0x9ec13f8cfb1002 0x24341af87d9009a 0x1bf40bd89d50c9e 0x1ffc09f878d1006) (w 0x2ae0ac87e70156 0x22341bbcab70a59 0x5ec486833b05ce 0x192c010834f0f1a)) (q (w 0x5643f380ab0b02 0x1fcc78e81428157 0x16046378afb0f6e 0x1f9c05580ed0f1a) (w 0x3b41b7414382b2 0x21243ec81431006 0x2ae0ac87e70156 0x27720a1c6c90485)))) (q (q (q (w 0x365c20841598522 0x90e60889dd04e6 0x2ac3d186fd01a9 0xcee3b288028523) (w 0x1e8a1b7c5e30499 0x11e21dcc0ab0eca 0x2643f943e38a02 0x27fc3ff854707c6)) (q (w 0x1e8c0d887d9050a 0xd041f6442d8156 0x3aa406f852500d2 0x15432c8b7f0746) (w 0x5ec1bb83ed898a 0x10b40ae82e90f1a 0x8440182910fce 0x30543db43778772))) (q (q (w 0x2f621dcc0ab0f46 0x1e8c1dc837706ea 0xdd6055850f0156 0x19921bbc1390255) (w 0x1914393808f0686 0x1e8c0d883750c96 0x2ac3d1833b0156 0x15d40b182488157)) (q (w 0x85c0af810682c7 0x80a083cab10432 0x20ca0afc201048a 0x166458385fd008a) (w 0x23a2022c5d51522 0x32e445b42018af2 0x88415885a707de 0x80e20f8b7d0b96)))))) (q (q (q (q (q (w 0x2f62122c4f50c85 0x6c3d08203092e 0x15cc2bf85810006 0x842808ab709ea) (w 0x7dc34d433b848a 0x2adc1ea80210a02 0x150c4ff811c86eb 0x14041ba80dd0af6)) (q (w 0x2b743eb43758042 0xc2bd85790f42 0x140455b84f506ea 0xf542de83d50042) (w 0x2aa001c2450676 0x140427b8021000e 0x2ada1bac7f70677 0x10b627a83b98c86))) (q (q (w 0x1e82219c5d711b5 0x10cc0dd82e71232 0x35d419d8b5302f6 0x8405e862b0c5a) (w 0x35e2219c42d000e 0x107c02b839d027a 0x18ac262843306ea 0x1c05e80211aea)) (q (w 0x4f600184f5085a 0x37619d824501b9 0x1d943c587790f41 0x23c00380211296) (w 0x37419d83d5027a 0x1e8206ec4f50772 0xcec3fa413d8676 0xcac1a9863a848b)))) (q (q (q (w 0x3742c78c6f0376 0xee621680070042 0x4f2216c09d17b1 0x1d8a1dcc3b91d0a) (w 0x2e52219c521037a 0x26ec345833b192e 0x55444e81c90472 0x10cc6bc8adf1426)) (q (w 0xc9400181bb053e 0xee41ba885b0042 0x2c220aac0dd09ea 0x55427a885b18de) (w 0x1314101415581ba 0x55404780bd0c56 0xee41ba885b156e 0xe27a800301ba))) (q (q (w 0x24444dd80c10ee5 0x2c18e812b0376 0x169c09383fd17b6 0x2df42e582210562) (w 0x37602584f5083e 0x2f406e8c6506e9 0x6ec19580030c9e 0x4f20aac0070042)) (q (w 0x5546bc8123182a 0x8405e80dd0376 0x55600180070c9e 0x13ac705843704d5) (w 0xb7418e8de08407 0xfc101801f1a0e 0xb9c1a78cfb1406 0x1c01084f50b02))))) (q (q (q (q (w 0x80e05e82a90096 0x554101842d0279 0x1c32780bd01ba 0x319401040dd8006) (w 0x48c6bc4155800e 0xdd4003802102aa 0x9ac65c85a682ab 0x172c14582050326)) (q (w 0x16041a7803f173a 0xfc13181551c36 0xc9427a834f19f6 0x160401080dd011e) (w 0xb9c00180070c9e 0x6c293812282ab 0x1c001864f02aa 0x8406e82ce82ab))) (q (q (w 0x5560aa8193800e 0x6c1a7833b1d6d 0x5540dd80dd011e 0x1c32781930b02) (w 0xd4c1ba42038006 0x226406281bd0a42 0x6ec0c985810406 0x8406e808f02aa)) (q (w 0x31600180070c9e 0xef401f84c901f5 0xb9c67a882d0136 0x12e206ec57b0c96) (w 0xd7a0aac0a90162 0x14e4269419388be 0x2adc32580170156 0xa5c1ba8003018a)))) (q (q (q (w 0xdd432586af0b62 0x2adc06e81bb009a 0x80e27a8003018a 0xd84180829d0c39) (w 0x9140e5856084c7 0x9341df826312fe 0x109c0d584fd0472 0x3acc64988951176)) (q (w 0x192c29b86af0b7a 0x3140558003156e 0x80e101824503d2 0x932131c13902c1) (w 0x1d941ea426b8cfa 0x80c09e80030c96 0x1922062c0c5156e 0x3c4c2d142cf841a))) (q (q (w 0x101c6088057081e 0x2d2195c411000e 0xcae19582f30a8e 0xd4e0038389080d) (w 0x90c1a984190129 0xd4e00b82438976 0x35ea121c2431505 0x216c454851d094e)) (q (w 0x192c2b988a31cb6 0x216c10683da86eb 0xac01c803c8773 0xae1d3864b1a7a) (w 0x19c401cc26f03b5 0x150c2b58569074a 0x68c022403d800e 0x95c1b089810d3a))))))) (q (q (q (q (q (q (w 0x68e29b89a70a9e 0x2a0edc08709ad 0x49c2d3812b07fa 0x193a1b0c6670442) (w 0xb9c03882370a4e 0x99c12640718036 0x193c59243a58462 0x35e4c380d6877b)) (q (w 0x2aa1eac5730771 0x13401e43db8dd6 0x12d446b878a807b 0x12d21fec0211072) (w 0xa8c3da441180be 0x31454083351d2a 0xa8e01084770b0a 0x2e2219aca890041))) (q (q (w 0xa4400d81230a86 0x23c151833509f6 0x1042151c02108ee 0x2f405580210046) (w 0x104219ac4770546 0x13ec74080210ec2 0x11dc15180bd0156 0xff2151c3350042)) (q (w 0x2a92151c2a3175a 0x135437580a90d6e 0x2f405583c31136 0x31408e8a8908c6) (w 0xa8c1d9802108ee 0xa8c23b80f90ab2 0x3543cc43358af2 0x14dc232861d052e)))) (q (q (q (w 0x544dd86e88787 0x6c05581950786 0x56151833508ee 0x84503805f0f61) (w 0x45c348824c8547 0xbe417b812f04c2 0x11ec241861b08d2 0xdfc5948dff0672)) (q (w 0x11dc05e83b1011e 0x8400a82a30522 0x325c5ae8786822f 0x843d887d7053e) (w 0x45c05e83b1011e 0xa4405e83b11156 0x5401084770546 0x45e00b8638802b))) (q (q (w 0x452130ca070f61 0xfd2148c087025e 0xd8c201829d175e 0xa440968481022a) (w 0x2f6c348868300b2 0x10bc0858a65049a 0x135426b8c27063a 0x18e431e82670462)) (q (w 0x2c22085c4fb08ca 0x11dc05e808f00e2 0xaa40854071802a 0x2ac27d8a95011e) (w 0x5600a802100e2 0x11ea038c031106d 0x6b40d3837b02fa 0xad43c087870152))))) (q (q (q (q (w 0x42e23289030dd6 0x42a0d3c64b0a61 0x3c3c23a410b8532 0xdec1b888731686) (w 0xf1c232867f08f6 0x12ca0d6c47707a6 0x2eb450f81050476 0xba446c84c301b2)) (q (w 0x96a082c4c30ae2 0x119425f823b88ee 0x41400a80070156 0x2ac232823a84b7) (w 0x8ee00a8105000e 0x20e4151c7650f01 0xbde00a80070a0e 0x96c082823b1322))) (q (q (w 0x15fc0d6808e8477 0x8ec1438a1b034e 0x1c055810504b6 0x15fc0854105802a) (w 0x2ac1438a1b15a6 0x192c04780c5000e 0x540d38105002a 0xba417382f68217)) (q (w 0x5244368460835b 0x7cc1b18abd0fea 0x317426a84d707ce 0x19fc23d8b431e1e) (w 0xb7406084650a5a 0x11fc5a48aa28477 0x8ea12dcabd1716 0x23c14a8343035a)))) (q (q (q (w 0x263412d83f30c3a 0x42c26b84d50d5e 0x2ac08280c508ca 0x2aa085c015000e) (w 0x6b600a8007140e 0x34c0d38395011d 0x5400380ab08ca 0x42c26581ad0fb6)) (q (w 0x1a240c182568477 0x100c0a580cb038e 0x2c5c0a38b5b09aa 0x8ec296820708f6) (w 0x1c055846508ee 0x3ac06282bf002a 0x132c0d687d70fb6 0xbda0a3c1050216))) (q (q (w 0x133449a862d0afe 0x4140a384770216 0x23c1ca8e4e8217 0x2ac23282f7034e) (w 0x540a38477000e 0x1e3a085c10b05ce 0xb2c58b81c71d66 0xe3c1f380870292)) (q (w 0x11f426b852d0632 0x3140a3810b0c96 0x1c0558465020a 0x3352082c2bf002a) (w 0x1e1c1c885790136 0x11ec1b682cb1716 0x114c00380ab08ca 0x11142968015020a)))))) (q (q (q (q (q (w 0x26e06283190a56 0x286c14381630999 0x26c1c7864b0ae6 0x14ac2228105002a) (w 0x12da04dc477018a 0x19240a683a90e0a 0x54082809b0217 0x52669984ce828f)) (q (w 0x41400a809b028e 0x51e32480148137 0xc741008ae30f39 0xc4062898d0696) (w 0x5432580d3020a 0x2744cf41638136 0x150c1ec8183802e 0x192c06e80d302c6))) (q (q (w 0x41404d8cf50062 0x543218015028e 0x51e322801481bb 0x1f742d880330819) (w 0x135c4c680870fae 0x119400b867f08fa 0x34c06280070156 0x26c01880150c96)) (q (w 0x3fa019c08f020a 0x5bc08484df0da6 0x135429680a307d2 0x11dc106846508fa) (w 0x1c05580330082 0x51c01880c505d2 0x4141ec80dd002a 0x77c75040338136)))) (q (q (q (w 0xcc154875f05ba 0x41404d801505d2 0xcc2bd80fa8067 0x26c018847707b2) (w 0x540a3864b020a 0x34c00b80c88067 0x9f404e8933046e 0xcc1a186411126)) (q (w 0x41404d82e901ba 0x19dc0c14033802a 0x34c0b58b23042e 0x5c2c786048137) (w 0x135c58880870806 0xda423e847b133e 0x1c055846509aa 0x16b406b40c9802a))) (q (q (w 0x10fc107849d0192 0xbd41a285f30016 0x2ac23284770136 0x2c740198015000e) (w 0x34c0b584f50ef2 0x286c26183b88137 0x2c7400a809b0ae6 0x26e00a86430ef2)) (q (w 0x267a064c57b0305 0x281c19140d78b7a 0x2ac2bd80c9030a 0x192c0698033000e) (w 0x359206ec0150136 0x27c2b58d3f0936 0x190401981830a86 0x5404d864b01a6))))) (q (q (q (q (w 0x2634552409f81ba 0x2c4c24e82a10cfe 0x20c477820f09aa 0x11dc2ac84650a6a) (w 0x34623b80d08107 0x31404185690722 0x37404f89d7031a 0xcc00380ab08ca)) (q (w 0x5404d864b01a6 0x27e0cd8d3e8107 0x73c26b80a30571 0xe4430f854508fa) (w 0x27c2b7856b0d36 0x139c5d6803d018a 0x192c06980830af2 0x1c05584650136))) (q (q (w 0xe0a041c033002a 0xa5c26a8b130856 0x1194068820f11de 0x17dc0c1409b88ee) (w 0x275c062809a813f 0xcc00380ab013e 0x35bc079409b802a 0x15a458083ab099e)) (q (w 0x1c04d85430c92 0x3f204dc0150106 0x13544c683e9189e 0x3242a1864909ea) (w 0x2ac232809b0af6 0x17dc0418015000e 0x26c72d80d28137 0x1a6a04dc083002a)))) (q (q (q (w 0x34c019803d04a2 0x26c2bc84cb1436 0x192201ec0c5002a 0xf4175803b020e) (w 0x26c2bc84cb0106 0x8c07c403d802a 0x11dc04d8579007a 0x3a5422389a48047)) (q (w 0x2ac232847d08f6 0x8c23b8033000e 0x2af44bf4023802a 0x1a3c148403d8f6a) (w 0x96c22a83f30d86 0x25a450781f30856 0x5cc4b684d509ae 0x11941ed8a490a5a))) (q (q (w 0x31400a80070156 0x2ac232803d0046 0xcc0118015000e 0x2e2c5a18aa28107) (w 0xa4414d84c08137 0x26c0a5861d07e6 0x135c4c6852d14a6 0x25b45a18c5d09aa)) (q (w 0xf4232867f08fa 0x2ac23280c50106 0x8c0198015000e 0x1c43580aa807b) (w 0xfa426a4083802a 0x133c32282710b56 0x14d44d8885b09ea 0x26e32580070156)))))))) (q (q (q (q (q (q (w 0x26c04182f113c5 0x5400380ab08ca 0x26e01e80230066 0x14dc44a84ff0c39) (w 0x34c4818792813f 0x1c0558465013e 0x98204fc033002a 0x14dc232861d052e)) (q (w 0x9340668bcc8193 0x34634484f909fa 0x4b40f388b91805 0x3a5407882eb0076) (w 0x1ef444a89b9034a 0x12fc0418297053a 0x14dc04f80c90b0a 0xf404d846508ee))) (q (q (w 0x1c05580330046 0x34458f409f802a 0x2974256815502de 0x1e3c29e853b0366) (w 0x1e9405180b10152 0x23fc04187db056a 0x32dc2de87651376 0x1ee4380880b052e)) (q (w 0xf424a809b013e 0x1c05580330046 0x325c3c04015802a 0xf7c06d86fe8047) (w 0x5c42040338c96 0x20e15186a2807b 0x184a04dc7650f41 0xb1204fc5a5196a)))) (q (q (q (w 0x35a41d54085810a 0x1a9c00781ee8193 0xdcc0d981ab049e 0x14dc2a783f7126e) (w 0x4a007cbc7133a 0x305c15a82790462 0x234c3cc81b10a6e 0xaaa009c1b50bba)) (q (w 0xd8467140d18452 0x12c5be84850b82 0x13c409d884c81b7 0x124407a80dd8832) (w 0x12c2078c553091e 0xfbc21885091b92 0xf5c6ca849081e7 0x106c0ff86110796))) (q (q (w 0x89c079858519c2 0xa4c1a8800b0512 0xf045be80f11212 0xac42c2862b0c9e) (w 0x1244279843081e3 0x12c466689b7091e 0x4ca079c00b0a4a 0x8416f80f10bba)) (q (w 0x1614315864f0782 0x3e646a828081eb 0xf0401080f5018a 0x3ee3a388d481eb) (w 0x8207fc01b0f66 0x36fc0ac40f981f2 0x3e40628105812a 0x541e080ff01ea))))) (q (q (q (q (w 0xa7408a40f58042 0x37424840ff856e 0x3fa06ec553091e 0x1a441df84d70522) (w 0xcbc13383a50472 0x25dc05940ff8c7a 0x3fc000829b056e 0x1e92000c3a50cf6)) (q (w 0x1fa4076807d182a 0x543f44109802a 0x72419382c2822b 0x1e8c00387ac828f) (w 0x27f442381948297 0xa5403e82bd0146 0x6c43b282b50f7a 0x1ecc2628ac90f32))) (q (q (w 0x1d943de4155802a 0x543d98cf702c7 0x1e0c0bd86da82df 0x10041f880448307) (w 0xc740c140459522 0x60e3c1817b06b6 0x543d9813f11bd 0x6144ea8782830b)) (q (w 0xcac3c141858f62 0x5c02889d50f6a 0x1d400387b7122a 0x17dc2de81850f72) (w 0x1d63d880150f66 0x8aa0c2c581069d 0x107a01cc5210072 0x4d411382210a22)))) (q (q (q (w 0x2c243da808f16fa 0x4cc01c87b907c6 0x1e640d88bd50b5a 0x286c3e087b1030a) (w 0xe600a87b30992 0xa745e9817d0579 0xbfc15a861b0536 0x171c2e280390f6e)) (q (w 0x6143cc81b117aa 0x1ecc2648a1b0f82 0x10bc07f4039802a 0x135c26a8639025e) (w 0x21cc15e861b0536 0x17b407f4135856a 0x4d207fca950c72 0x286c3e082ff0362))) (q (q (w 0x1e6426487b70dd2 0x58c00a87b3030a 0xe20bec2eb0f32 0x5f4003864f02aa) (w 0x1eca01cc4c90c56 0x1d940024155802a 0x3b43cc862b0ae6 0xb6a002c1550992)) (q (w 0x2df400980ab00ba 0xf8c58487b5011e 0x6c43dc86350027 0x141d9858900fa) (w 0x3b43cc8bd90b5a 0x1760aa84c90c56 0x1ed40bec3971491 0x1edc04784f50be6)))))) (q (q (q (w 0x1f04003872710b6 0x3b43cc858900ba 0xecc0aa84c90c56 0x58a002c0050f72) (w 0x1e6400287b10afe 0x55426480ed0c56 0x132401c8630800b 0x4c3d8403982aa)) (q (w 0x15cc2bf87c10f72 0x16b455487bd0c96 0x13240d88bd90eca 0x1e6401c800502aa) (w 0x17603a87bc8027 0x5540098581032e 0x1600280390c4a 0x60c07a40138502))) (w 0x4c06284bb000a 0x3982aa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,314465183092933300278666690564),(1,140754200215647),(2,136901412724790),(3,2089179),(4,136903023509662),(5,13825851550),(6,981874339568910491),(7,4132557117900443557892),(8,382845553429651460),(9,136901412241462),(10,2039893),(11,136905305702511),(12,16451042332821105475138180444626051076),(13,136904634491092),(14,1080980472223924305),(15,117658147291287),(16,17047691390),(17,756688304241827880),(18,1085494518219350169),(19,1040456322922045591),(20,1058472919515340958),(21,636378258401204892341112479896),(22,100616186880151),(23,131952670539883),(24,1121523315238166681),(25,77078208564471437349830838),(26,1513271052548505632),(27,11953868503918762827842),(28,1121522763267645494),(30,1121528264314904614),(31,13423018121),(32,13423149193),(34,1260139123480003810055887431170166471581253636),(35,15906611389),(36,47832917008409),(37,120410818961567),(38,1148554809949610153),(39,1062978720179380399),(40,56630956449865),(42,1085496718316462281),(44,13691617436),(45,222656339492894),(46,1121528262033850422),(47,8523571255),(48,8523669551),(49,102815210119323),(50,131957099847791),(51,118210789105823),(55,1085494518957400233),(56,1121523315238166697),(57,8486321991167827730473),(58,1121506270592770102),(59,77078171589914096511033497),(60,1080990364607701016),(61,62129789821001),(62,9187564044874708885558),(63,7248076835),(64,15503769763),(65,1121528259886120984),(66,279253416822349843),(69,10182981076688318988309),(70,67405768890801585246396599),(71,16711630906),(74,616563660768709048951132160152),(75,10872905877),(76,75264118741675603815489698),(77,117659019386966),(78,1917037),(79,633898146602668155118242087080),(80,801729804449792148),(85,16711893082),(89,10182981046451145187346),(90,117108861247637),(91,117108861280405),(92,9187446939737511895176),(93,129206039650474),(94,136903896236219),(95,5152311451789907329214400867582106),(97,9187446923242824073249),(98,16711860319),(99,62129789829167),(100,70126220951341723100446919),(101,10256632915856673923090),(102,10256777031044749778962),(103,89071113412759),(104,129758144192675),(105,136905305038960),(106,5704589316),(107,109962437992558),(109,616566986015756821276143345847),(110,65894427121808319333154968),(111,118209782235287),(113,69823399142073763710132376),(114,963859941059395735),(115,963870386419859607),(116,1062978718233223341),(119,16644243518),(120,345768261779978058951473875218390018498712),(121,345763110636091470824879550294451754877080),(122,9372067512210001567896),(123,136351925583923),(124,1144051206764822622),(125,981901275522826295),(126,109962437951560),(127,38387342799384645174788100),(128,8892371076209278599337),(129,136353670561861),(130,616563660768709048951132045464),(131,574471583812817283805734969480),(132,77380440019381143030931558),(133,1148544913472413879),(134,30239925477407),(137,23576857594774246886965252),(138,136904634433638),(139,1121528264315101278),(140,50033617985561),(141,1499315),(142,963870387090743382),(144,102815210135707),(145,1121524965579645097),(147,120409073926299),(148,75264266333643692385353882),(149,1058448729051619482),(152,1058465773025386659),(153,9187564044874709123126),(154,572008835829760004),(155,9408961000907109638313),(158,1121513966234492968),(159,1121523315103834265),(160,34155032438489284805361668),(161,9187518997331549954200),(163,56628540227631),(164,1148544913539522743),(165,92367433187368),(166,140201558532279),(167,1080966177365360752),(168,698225688244972562650849574933),(169,1148554810352083131),(170,136903426228278),(172,616563660916283001540808458392),(173,824256599485063327),(174,1144051208845598904),(175,8560118007651766681736),(176,119857237680279),(183,9408960984412219424809),(184,34155622599188905575260164),(186,990910679572824217),(187,6308470809),(190,463922444773285961),(191,13355409495),(192,118761550553143),(193,140199947599926),(194,1121528812661973145),(195,77380144848943669273002152),(197,1153061707910537442),(198,127558852354211),(199,116560716169300),(201,34155032438479938755198980),(202,126456052383846),(203,1121513418694000809),(209,18777576772945729440268892567314554884),(211,1148554810351902903),(215,9187559532479055839344),(219,8486484158690920022103),(220,9372067503963463155881),(221,117659958763574),(223,56627667738659),(224,855785096552456355),(227,23576045938027306682605586),(229,23576045938032805247467550),(230,10847144907794660253730),(233,633898146602654632224195182760),(234,117659019165755),(235,255039224581488759049782706180),(237,423388398254989331),(238,631420149132809441467375648930),(241,819750800968704162),(242,1035923583082487970),(247,1747438439814627332),(248,1769956437951479812),(249,6308864069),(251,1121528264315855017),(252,9372067517708633825493),(254,119861130461267),(257,136903560339551),(261,32342123319915156093493252),(262,14967029935),(265,60452526489191761144406070),(267,122609909481630),(268,122609909481623),(269,954863182198325270),(270,117659958427673),(271,119687567117331783479476250),(273,1148518522038804630),(274,90068884536773368699199514),(279,220457316237342),(281,213860246470686),(282,1121528262100721776),(283,1153058409308160169),(284,217708537167902),(287,126457461932231),(288,77380440019379490542387352),(289,5172631015614775725026137013944429),(290,1121522765414580319),(292,9445818460806795608232),(293,112162870960277),(294,215509513912350),(295,1751936541212688388),(298,1080990369036886111),(299,62129655570479),(300,328071252490214743209334861936117387821192),(302,1787965338231652356),(305,119859452272791),(306,56631426072623),(307,8523595823),(308,11990861072357764194370),(309,164382223220766),(313,9187514494833447731350),(314,1153054011597389856),(316,69825901379663),(318,1153061708111863994),(321,11216124826914795126824),(322,129208119943351),(323,1148554810351870121),(326,97318457409704),(327,131953275027628),(328,1270046982769172501),(329,139651869827254),(342,1053946778960019615),(344,1532083),(345,75263565325835445680275609),(349,1851579),(352,954873082366795860),(355,11208220727),(358,628948804481543224874180722857),(359,140202095394991),(362,9187451444438664544404),(365,972894630655049881),(367,616566985277810478990073602175),(368,628931273101677823104461815962),(375,225330175238654026754770034692),(376,1148554810352132283),(377,1121514519011066004),(381,3959767066),(383,981884782848499766),(384,1769950939722170372),(385,855786745484230805),(386,1053942376886517854),(389,1369155862324903968),(392,9187559514883782541439),(395,1805979736741134340),(396,117657945489494),(405,631424684523310570369491468441),(408,1121523864859762841),(409,1157562009606488123),(411,8634067138824910356628),(412,8523309087),(413,16710885463),(420,8560329705973861499048),(424,1121514519010992287),(425,5172631015614775725026137013944431),(430,9372067517708566700233),(434,5503410211),(435,8892186428074263658665),(437,10441303043316683784196),(439,14462819373070820950046),(442,1148554810352263383),(443,8670820997789681836189),(451,14832795821),(452,13691846853),(453,139654621216831),(454,67405768890801585246396594),(457,9445854494553160720537),(461,8634062633576015929516),(462,8523751527),(463,2251560415268433628941305742819346),(464,129208120066218),(470,126457663258823),(471,126458200129735),(474,8855491125801930940616),(475,745503),(477,4095605075811848667195),(478,9372067517708566716617),(479,1787979085415464964),(482,127008827957397),(484,128653061865566),(486,1769961388371099652),(487,14832844973),(490,77078208564475835396456616),(492,1121523314298642585),(494,1783487028042989600),(499,7584047183),(501,255041944849009797557095907332),(502,42208039782920519601835896163590955191),(514,574464934093543529900582158500),(515,9187460451637919318212),(516,314467903286721404036261814276),(523,9445818460806661603504),(527,8670969634171584471212),(528,213861655527428),(529,7969961822624532332693),(530,9445854494552153727129),(531,62129655504975),(532,8523489359),(536,846779546229661850),(547,46733874995221),(551,14966317111),(557,9187451444438664585364),(558,631414104503711368321770504344),(559,34155032438489284604035076),(563,207993875905334571048628273156),(566,1144051209046786217),(578,1058466873409495223),(582,72846488539933675336597672),(588,7010587004608040460358),(591,53882177380402),(593,129208120033446),(594,2576101250941131395784070798860322),(596,569519521534910338388012220568),(597,15772475575),(598,14499627254886598590468),(606,16644243550),(615,140202699579566),(616,16644751455),(620,1116994974383882322),(622,968384433085554841),(624,121510666272957),(625,990912328102273186),(627,1121523315238314137),(641,1148536116775346377),(645,1040455772226904233),(646,69824827506767),(647,139654688358568),(649,8486470648993630453922),(651,963862689435492438),(652,72846377854951337586122914),(653,9187446939733753028663),(655,139652943790294),(656,129208187412646),(657,139652943757487),(659,1085496718316200105),(660,900819991233364027),(671,17114063003),(672,14315015697312763838468),(681,855786745484214421),(683,884741),(696,8486475169636829028505),(707,10872873109),(710,1080980472224006228),(715,8744815164409612288203),(716,495455339820146730),(729,139654621249646),(731,999920078253678754),(732,876589),(737,7584202797),(743,129205368479907),(744,15906717853),(750,118761685246007),(756,140201558532283),(757,140754602803387),(761,140754602877115),(767,129208187412678),(770,17614177706077417766533020896658153490),(773,69520614145209362740338770),(791,9445854494552153833624),(795,1085494517078352041),(799,69825901346863),(810,14462751801482010001480),(817,995414279200546964),(819,132507057873052),(822,1058470171139170474),(827,1153061708111864023),(834,3252501),(844,3252519),(846,62129655570511),(849,136905304703000),(855,1121528263242072176),(857,140202095337647),(858,1121514519010205719),(859,671779),(866,16644522004),(874,9150440845105727586466),(876,1400997),(878,119860593516741),(879,986391685037940890),(883,72846488539933673122005160),(885,6107602964),(887,140754602877111),(891,15906439365),(893,1035930181091786834),(901,995399983804268701),(909,56628808704041),(913,3959873584),(915,483369),(931,981901275522916436),(934,139650460352552),(937,8523669583),(941,89620667891861),(943,1148520721666203814),(946,925737),(947,1220663),(950,8523751471),(951,92369178206270),(1040,1116993324109840424),(1049,1459212463790161989),(1052,696345),(1055,1080992569067528389),(1059,15772475570),(1064,140202162479263),(1069,140204444623070),(1070,7382851658),(1072,62129789820970),(1075,1121518367436087446),(1077,53882177364018),(1081,483364),(1082,968391031363518614),(1084,1040449725718405270),(1085,409605),(1087,131953878958192),(1092,1085496715363246236),(1093,1153058408234655928),(1094,1121523864994226360),(1096,1058466323385409690),(1098,7584145444),(1099,4161200166),(1100,8523276326),(1101,5),(1102,8523472958),(1108,140754602877135),(1109,8523538494),(1110,1148521271623344282),(1112,1148521271623344298),(1113,6912786470),(1117,843781),(1123,8707921653169563066538),(1130,8523595831),(1131,8523538487),(1133,8523726903),(1139,968391031162069145),(1141,999917328803635350),(1145,1044962122311327951),(1157,40134926082070),(1158,507929),(1160,4161200150),(1161,5838921759),(1162,62129789829193),(1177,1148554810352263352),(1179,6577299529),(1184,62129655324720),(1188,128658296946850),(1189,8523309081),(1190,8523571259),(1194,15435915332),(1197,3959873558),(1201,69826572542046),(1206,5839167556),(1207,13221372007),(1209,62129789829161),(1210,423386199232012313),(1211,770073),(1212,8560262141533687939208),(1213,463922444504834121),(1215,6577340471),(1219,129758144553162),(1222,7584071753),(1223,495452590436704297),(1224,1121515067961434281),(1226,1040415),(1227,1144046262184214612),(1230,7248601129),(1231,900812292035035244),(1233,118761551593629),(1234,450596),(1237,981903480318427332),(1240,15705358435),(1244,7584104516),(1245,450580),(1247,102266125508775),(1249,109411541172311),(1258,7583899673),(1261,8523726907),(1262,1121517267924459668),(1263,8560329705966277419090),(1265,12483739699),(1269,5704851476),(1274,7584202832),(1275,7583637529),(1276,1040453574143418569),(1277,11946778787),(1279,15168135351),(1281,9187406393047214530718),(1282,9187523502580377649304),(1289,3959873574),(1290,59380540809289),(1293,1148554810352271576),(1305,1053958868621434964),(1307,69826169856094),(1311,855787295844130979),(1316,51683154124870),(1317,483359),(1319,508966135212163119),(1323,1067481766225600674),(1329,1062978718501462174),(1330,1679549),(1332,8523251548799699968169),(1345,16108044397),(1346,7248633924),(1347,1148554810351902895),(1352,508966138702258250),(1354,8523595835),(1355,6308888601),(1357,128107803115717),(1359,8670879544034813395106),(1363,1085494518957285542),(1366,3959873562),(1368,8560293671679284551816),(1369,1062978718233125037),(1370,34088820334630),(1372,51683154124822),(1373,981902380738797652),(1374,126458199302230),(1375,126458065084500),(1376,5704925261),(1380,1121515067961319577),(1382,1153058409308397769),(1386,1153058408100192409),(1393,7583809577),(1397,3959791657),(1399,6308864073),(1403,999917329071923353),(1405,1153058409375523029),(1407,633898146602668144122588954794),(1412,17047027771),(1413,8486466146493447602262),(1414,5704663069),(1416,770077),(1418,17114316895),(1421,7010605019008362463400),(1428,1040463),(1429,16644915299),(1442,1121518367435841689),(1443,10182981076687983411221),(1444,51682885197843),(1445,120960977592474),(1446,69825095983126),(1447,75263823580189798806503448),(1450,9150544397105931665432),(1452,1117021365884412015),(1453,51682885148691),(1457,116558433779774),(1463,3959660569),(1464,10403119253),(1469,423388398255300637),(1470,15772115107),(1471,15772082339),(1474,6912884786),(1475,70126220681059766974955570),(1476,1121523315976626377),(1481,8707921659766834159771),(1488,13624737989),(1493,69826572542014),(1494,136902687924377),(1499,1342130966160039973),(1500,85772108750997),(1512,954863186761908283),(1514,884772),(1516,884777),(1517,855786745484386458),(1525,8892371093253722284185),(1538,62126366842921),(1543,1153058408301404313),(1544,1121517267924459716),(1546,450601),(1551,507933),(1556,999917329072120009),(1571,1085496717980688557),(1577,140202632241335),(1579,8191322751511396016295),(1581,8744612477683811827868),(1582,6107619350),(1585,5839167561),(1589,69520023853916902279889046),(1591,1153058409979240617),(1598,616563659809352239834249511062),(1601,1121499123834806441),(1609,7248601156),(1611,3959873561),(1619,1053964373293908122),(1623,13221372002),(1628,14027415752),(1629,1080992567792042070),(1633,119860459299015),(1634,8707921659766834151596),(1635,2285845),(1644,130306423758996),(1647,7932955736241568293017),(1649,121510733455532),(1651,1044962120968814750),(1655,7382851626),(1659,1148554810352115913),(1661,1121513418693992617),(1662,1121518367436087494),(1663,136901614297225),(1664,8670969634721742938284),(1667,8523224525002509721750),(1677,8523364145386782736542),(1680,9445818463005819003055),(1681,7932955736241568268450),(1690,9371909859830469214270),(1697,1058473471284797641),(1703,842270998262964375),(1707,136355147202628),(1723,75263712913305982071062686),(1727,116559507521573),(1730,12818833502),(1733,126454038577214),(1743,1144046262184001704),(1748,9372026979813220671550),(1756,15503679651),(1760,139654621692134),(1763,8670965130571285889173),(1764,10872905879),(1772,542280003897311731716694786211),(1776,1053968771004227646),(1784,8707921659766834151599),(1787,927846539149631651),(1795,70729171052474814881349786),(1801,1121528814004437189),(1808,16644522152),(1809,140204377505982),(1811,1080963974650716214),(1813,986405430275440794),(1817,8855473085561676226654),(1818,954863182198333499),(1821,69521130789177803707940946),(1824,1035920280856084512),(1825,954855490180751444),(1829,1035930177400258623),(1838,131952670539835),(1842,8523251547150365376687),(1846,126454038577246),(1848,8855491107654753665118),(1852,1080992568865448030),(1855,1053942376886517823),(1856,9372026979811073187934),(1858,876585),(1861,8634112146777865838632),(1871,1049460773398061206),(1872,100616186830999),(1874,8855491107651935109226),(1880,4161118249),(1881,7584145455),(1883,963853888912842807),(1891,126456052408487),(1896,118208372875415),(1897,855786745887121574),(1906,69826169856059),(1907,116559507521595),(1908,9408681751889541669027),(1909,1058448727709048926),(1915,59380809244745),(1917,8855491124150649340006),(1918,8523538491),(1920,69826169856087),(1935,9408961006404466049108),(1937,616563659809334222686961025174),(1944,15906349212),(1945,1035920280856125542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2227489 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0c37483b30021 0x463d981e9000a 0x2bc00889eb0f61 0x15ec2fb81f90f66) (w 0x18d400287830072 0xb3402a81328023 0x1ef400a87b30072 0x172008c6350022)) (q (w 0x443e0813706ea 0x143c1821d0072 0x22340dd80128023 0x15cc00a87b305da) (w 0xd72009c011000a 0x1ef400280750306 0x4e00980150f66 0xe61cb833b0811))) (q (q (w 0xbfa02ec00501f1 0x12ec02e84f50952 0x1ba41d980390f6a 0x443cc80050f06) (w 0x55400987b90c6a 0x13142bf8a048073 0x4400280390f62 0x55400987b91c4e)) (q (w 0x1ef4325862e8073 0x1e64002816f00ea 0x1601c87c10022 0x13143da80510f61) (w 0x1c3db80050976 0x1ee40aa80390f82 0x150c0c540058026 0x22cc13281ca8023)))) (q (q (q (w 0x143df40138a6e 0xe1405b80588073 0xc4a02ec48b091e 0x34d203acb710496) (w 0x98c18640af8c7a 0x3e603f81cc81db 0x7c2099c3290499 0x98c18a41558b8a)) (q (w 0x112c2ef85fa82c7 0x67c336813082df 0x2062a388470102 0x2012098c1390019) (w 0x89c26740ab8156 0x15ba0c1c8b118a6 0xa7412e418b8752 0x169c53283fe8337))) (q (q (w 0x224042419f918e 0x8cc2a081ec810b 0x26542968b2906ae 0x15d465c4089865a) (w 0x168c146809f0c1e 0x150c293804f188e 0x6d60f88654835b 0x206a063c5db018d)) (q (w 0x23c3e841bb8042 0x133c62e87e48393 0x320c05e80ab18a6 0xaa41a182dd0182) (w 0x265a0e5c01505ce 0xb9c0e5864f046e 0x5e400041cb802a 0x1d1c31c852d0be2))))) (q (q (q (q (w 0xbd40d387e90042 0x72c05e86f50156 0xaa40e58101002a 0x27543c4400185ce) (w 0x72e16087ec8203 0x1fb400087650f3d 0x4d20d3c015034e 0x2f405587471afe)) (q (w 0x8400080150dea 0x13ec08b4001834e 0x840558285022f 0xb440c58008834f) (w 0x44468341067e 0xaa425d80dd0ae6 0x73e00085730662 0x1e9c3c0817701fd))) (q (q (w 0x226c09a81b10356 0xcc40a181cf018a 0x8400081a70ae6 0x3fe15488470156) (w 0xc6209acb4d0631 0x115c221417798ba 0xc742cf8314834f 0x3bac31e862100c6)) (q (w 0x6c61548021018a 0x6c41f686f7080d 0x6c600085c90cce 0x407f83ed0131) (w 0x330c074828c839f 0x2c22c83e50c22 0x33fc06e8341067e 0x57467d84c50662)))) (q (q (q (w 0x6c415483891c26 0x33fc12c40e98002 0x574262857f05d2 0x25c24941df8002) (w 0x91c1e782210626 0x18a4313860f03a6 0x44d582a905ce 0x160403a820483a7)) (q (w 0x16463582210516 0x415480b70b0e 0x5146c2830e80eb 0x1d424984f10276) (w 0x26ac0e984c9007e 0x73c06280e903be 0x151c154802101fe 0x1d600081b113fe))) (q (q (w 0x4ac074c4430015 0xb72016c01f005a 0x18320e7c2a91726 0x2840e786290c4e) (w 0x10542078487005a 0x426484bb0552 0x2c2d081a6805b 0x154c09583130682)) (q (w 0xebc016849316e2 0x3fc25d84c90a3e 0x6c44ff85470552 0x77c03a8a650002) (w 0x147c1d780e8805b 0x10542078341067e 0xb6c24580dd012a 0xaa407f81df005a)))))) (q (q (q (q (q (w 0x1d400089ff0a8e 0xd0419f80e8805b 0x89c6e48f22812b 0xebc04a830d061e) (w 0x2e8420980990a3e 0x1d4532802d070a 0x415489ff0a8e 0x28dc736402d81fe)) (q (w 0x1f427d83c90042 0x2ac00082bf005a 0x1e2016c02101fe 0x9543278ad512ee) (w 0x3fc0108001005a 0x1d65be80de805b 0x5d203cc13f0285 0x58c51f407d8992))) (q (q (w 0x5a462940958332 0x2644ee80e48133 0x2543af82e90aa6 0xb41a180010552) (w 0x4e429f800c812b 0xb8c1118a3f18fa 0xd0c1548db9012a 0x189c3224095805a)) (q (w 0xd0c16e82e901ba 0x26601680010552 0x37c6e482cf1c0d 0xd0c15480950132) (w 0x299422e4095805a 0x1314359838903ca 0x154c06e89dd0926 0x2541a1807d108e)))) (q (q (q (w 0x173c000802d0552 0x2560168343012a 0x3204cc1450635 0x264456853f0276) (w 0x3604a802d079e 0x9bc0f288470459 0x22b409d816105c6 0x2641a182a91162)) (q (w 0x3404a802d079e 0x3a840628176801b 0xb740608ee900ea 0xd0c154800d05ce) (w 0x77203ac0ab005a 0x381c0b080530272 0x320c77482dd00ea 0xb41a1800d05ce))) (q (q (w 0x49c703400d8552 0xb9c00682a90382 0x15ec1da402d9906 0x57c71540758b02) (w 0x378204ac2d9003e 0x223401f80951a0e 0xb418e80750662 0xaa467d82e71406)) (q (w 0x1c01080010096 0x18f4010402d801a 0x1d60068007018a 0xc74769819d0a91) (w 0x1d6154862100ea 0x36141548e651c0d 0x8403a8545024e 0x3141548621000e))))) (q (q (q (q (w 0xcfc0464075801a 0x340258d7719fa 0x2d143ad408d8002 0x158c1d684410a26) (w 0x304424889a3011a 0x1d425d888d1536 0xaa400680010c42 0x4003815d005a)) (q (w 0x12244bc402d801a 0xb4c00480a11696 0x49c2bc8bdb067e 0xaa4310804b0a92) (w 0x1314006839b19fe 0x18f203ac02d0002 0x2ac4258808d818a 0x8418e8df705a6))) (q (q (w 0x4262807519fe 0x2560068007005a 0x7c1238c291bb1 0xc541c682e3061a) (w 0x188424781a1033a 0x14c03a875b0552 0x417484c50736 0x20fa06fc00d005a)) (q (w 0x124406f80950afe 0xb417480750eb6 0x34262839b00a6 0x4a404640758002) (w 0x23204ac0070042 0xcfc04a8b7105e6 0x40038021063a 0xb4006807505d2)))) (q (q (q (w 0xb8c0ce8126811b 0x2342a982f3003e 0x188403a802d05d2 0x7e00682a90002) (w 0x7c5ed8ce3066d 0xb4174808d0aa6 0x7e00680010552 0xc7400588911b51)) (q (w 0x36c0938bdb0256 0x12142558b7f19c6 0x1c0258021003e 0x61548001001a) (w 0x3607882ed02b9 0x219c2578ed1047e 0x136c31e80c50976 0x1b7c2a180471566))) (q (q (w 0x2df40008ce30576 0x3200fc0070042 0x410b81590976 0x1f42a1804b000e) (w 0xd5400f84e50576 0x1c18e80010526 0x116a006cb7d0096 0x198c03e401f8976)) (q (w 0xb600f80e70992 0xf3c0b3809905c1 0x405a807d0142 0x31405740758562) (w 0x12ec1a880f2811b 0x3418e8075011a 0x1d600082930562 0x2dc03e80e70141))))))) (q (q (q (q (q (q (w 0xbf42d38f31008e 0x1d41a382b10002 0x2563b38004811b 0xe240c389b90469) (w 0x132416d8c0f06da 0x254050802d01ce 0x23418982210b3e 0x42f986430876)) (q (w 0x2c15d85350562 0x23603a8347068a 0xb6a04ac50305e5 0x1abc07384c9195e) (w 0x1d9c29a80a1012a 0x2343258095800a 0x1d41a383450016 0xaec158800d0002))) (q (q (w 0x10fc42d8094811b 0x1d4532834707fe 0xaec04685a10626 0x3600680010562) (w 0x1d61a383450011 0x216a006cb7d0019 0x124a046c293087e 0x2341ff86dd081e)) (q (w 0x3a02046c6670b4e 0x150c03a802104aa 0x25c031808d0c42 0xc241838b7d024e) (w 0x2ea046c001001a 0x2562478493098a 0x13c41fc8cd90b4d 0x2540318127011a)))) (q (q (q (w 0x341848b7d012e 0x1c2c2788094801b 0x169a046c00d012a 0x254046841d081e) (w 0xac404b8314811b 0x23600685cf011a 0x23415881270629 0x138a046c00d0b9e)) (q (w 0x107c671800b087e 0x25611382210096 0x26c057c46b0c15 0x189c14786af03f6) (w 0x110c28f86450c96 0x31401fc03f075e 0x123c24984c50826 0x168404a80ab00fa))) (q (q (w 0x89c090800b1d8e 0x18c02c801f0db2 0x404b808d0442 0x342e786210a86) (w 0x1314264803e816b 0x106420a80c50922 0x2c00f86d9016a 0x18c04b812100b2)) (q (w 0x25405582270442 0x18842a18ec70b42 0x234000800d0b9e 0xc0c01680a0807f) (w 0x51402c800100d6 0x234110803f061e 0xc0a031c00d0b9e 0x82035c00d007e))))) (q (q (q (q (w 0x8640628649026a 0x28400f80c1019e 0x164031800900d6 0x2ac1138221028a) (w 0xc3c2e7808d012a 0x12004c00d007e 0x8400fc00111aa 0x1f407381690c92)) (q (w 0x342e780010012 0x282031c4bb018a 0x173c01f80630606 0x29941c44063801a) (w 0x24031848b00ba 0x234110803f061e 0x168a004c00d0b9e 0x122c4d5841d081e))) (q (q (w 0xfe46a8020801b 0x82004c2b10011 0x100c302405d8c72 0x3ec010406386c6) (w 0x1ae05e8001000a 0xa4203ec0150012 0x135c26a808706d6 0xad430e89130312)) (q (w 0x3143f282971376 0x400282f503fa 0x2437a80bd0156 0x1346bf4087802a) (w 0x434194835a809b 0x2cc66380cc811b 0x86c60f8085121a 0x1a041f38232812b)))) (q (q (q (w 0x11c40eb855e812f 0x135c22685f90c2e 0x5e4097852f06be 0x25e04b80b2816b) (w 0x5ec228844d0325 0x25e05a8097152e 0x2c5404b847303b5 0x51c0468095063a)) (q (w 0x26ec15a804d0fd2 0x2ac0008005052e 0x1fb424a86f5017a 0x5403e808705e2) (w 0x165c2d540098012 0x1362a18227009e 0x185422081f50add 0x17ac0a982491266))) (q (q (w 0x15cc42d864b150e 0x25d45d6878880fb 0x4dc0fe87e5018a 0x24543ea89730f3e) (w 0x1f400b87ed0b62 0x2f4000800500d6 0x1ae00a80090fd6 0x46430e85390f21)) (q (w 0x2ac18c808788d6 0x25e00280c5052e 0x1ac09f80090002 0xbca059c0090246) (w 0x4002802b0ece 0x15ec0598afb027e 0xb3432740b580d6 0x1ac2bd8afb0002)))))) (q (q (q (q (q (w 0x27742708430816f 0xf146e4802d017e 0x21e430f80270246 0x2d405b8b8901c6) (w 0x4fc00480010166 0x2408b402780d6 0xbc752402d8042 0x139c015402f933e)) (q (w 0xb42f9802f0057 0x1ac0048017004e 0x5c013802e805b 0x2ac0038009077a) (w 0x5c02e402d805a 0x14e44b987a6805f 0x32ec23582970c3a 0x9c00080050d5e))) (q (q (w 0x2ac0168009002e 0x174003802e80bb 0xb60168009018a 0x286c017c05f0041) (w 0x1ac00080050992 0x47202ec02d0ae6 0xbb44468297010e 0x1ac0048001000a)) (q (w 0x1f40108573004e 0x90202ec05d005a 0x49c05f405f8726 0x21e03683490c3e) (w 0x29942918beb0711 0x49c36f8ca705b6 0x1f46dc80870016 0x189c02580090ae6)))) (q (q (q (w 0x9c176806b00be 0x329a02fc02d0002 0x17c4468217024e 0x2ac0258db9010e) (w 0x9c035800900ba 0x4016807d0ae6 0x12013c009013a 0x401084bb0bba)) (q (w 0x12e00a81ca805b 0x1fb400e8a330bf5 0xba00ec009002e 0xbe000800505e2) (w 0x28cc00e83b30345 0x1401780170fda 0x1bd405e80ab0002 0x9c3f480090fd6))) (q (q (w 0xac406e401d802a 0x12ec2818bad00ea 0xadc05182f3003a 0x40028297005a) (w 0xb600481f7003a 0xb40c282f101e9 0xb600e84bb004e 0x1fb43cf8a3312e5)) (q (w 0x2400b802d002a 0x140c0854e805f 0xbc04e84bb0002 0xbe00480271362) (w 0xbc401088db0009 0xc1202ec02f0002 0x70c73f82c90d6a 0x7400080050bce))))) (q (q (q (q (w 0x84013805d1d16 0xb4004802f05e2 0xb40138001032a 0x192c0018318803b) (w 0x4240db402d803a 0x2400080070c96 0xfc00e80270fea 0x740008005048a)) (q (w 0x2473c802f804e 0x176013801d048a 0x9c00480171df5 0x131456481b680bf) (w 0x9c00e87f50002 0x17c02e81bb000e 0xbc4058f33005e 0xbe01380091012))) (q (q (w 0x24541ce81a30295 0x144b987a70dca 0xbc23b80090002 0x1744c787a880bb) (w 0xbc4d88001000a 0x2a0c0138009002e 0x24541405d8012 0x7400081ae80bf)) (q (w 0x1d6135821080d7 0x4002846b12fd 0x7dc05580271362 0x11203ec00900ba) (w 0x26e412b807f0b86 0x9c4d88915007a 0x17c055801708ee 0xbc02e81f700d6)))) (q (q (q (w 0x1f437c80090fee 0x235c010403d803a 0x17e000800500bb 0x1ae00380510155) (w 0x3f2017c02f00be 0x174004809d19ee 0xf40008005005e 0x74062801e805f)) (q (w 0x2ac67b80ae803f 0x400f81bb000e 0x61400e80c5004e 0xfa00fc03d005e) (w 0x3140008005005a 0x7c00e803d030a 0xb45ec87a0805b 0x74004809d003e))) (q (q (w 0x44bf8004803f 0x26c400e80bd03fa 0x6004801f004e 0x26000871b011d) (w 0x2ec57f89a30ccd 0x12ec267827104da 0x192c01988a90c8a 0x1fe200ec00110b6)) (q (w 0x7e3fb801700f6 0x1e8400f81851d6d 0x24000808f0fae 0xdcc0498466803f) (w 0x2554556861d02f2 0x1e7418f8c9706b6 0x26c42c087a70dca 0x23c14f84771436)))))))) (q (q (q (q (q (q (q (w 0x1a8a013c4bb0002 0x40478915192e 0xb601380171506 0x2a442cc820b05f1) (w 0x1bc43ef85b1063e 0x9c00b802d0fba 0x1c055829f003e 0x260048001011e)) (q (w 0x12ec00e832b0209 0x177c22f8940803f 0x24541be8111021e 0x2af42de89b9155a) (w 0x404780070156 0x7c3fc87d70df2 0x2400e82bf0012 0x192c3774009857e))) (q (q (w 0x404787270e9a 0x192c00f8108803b 0xbb428d81bb0012 0x23c24a801d000a) (w 0xccc445401d8002 0x3b9c000808f003a 0x7600a8001011e 0x1e940008073011d)) (q (w 0x1e3a00fc01d1016 0x1e944fb8e410186 0x74020880b003e 0x741a980d6803f) (w 0x74159804a804f 0xb405c8026805b 0x242c3ef40278082 0x7401387a90d46)))) (q (q (q (w 0x125400f8009000a 0x1e1a00fc2730182 0x13dc0be84f712ee 0x14b2016c0070156) (w 0x1fe2017c64b0006 0x1e2c0bd802f0a2e 0x914736402d805a 0xc24e402d805a)) (q (w 0x1c055846b0c96 0xbe000850e8007 0x540008bd1011d 0x53c60280228067) (w 0x8e0028001011e 0xf64cf85af1ce1 0x14b201fc1790281 0x543c4817b018a))) (q (q (w 0x12e64b878e8083 0x3b9a02ec0070155 0x54000808f084a 0x2aec71d405f8c96) (w 0x17c26184cb03fa 0x6ec78f801b002a 0x404780ab129a 0xb202fc0150036)) (q (w 0x11ac585407395aa 0x160400e80730df6 0x17c67b80011436 0x7600380ab0c96) (w 0x12c00483970005 0xb463780050a52 0x192c00e84bb0992 0x17c000808f19ee))))) (q (q (q (q (w 0x23a00ec02f0007 0xb60628001152a 0x61401684bb01e9 0x17c0018021003a) (w 0x416f802c8007 0x7600180790042 0x80c5a784c30bb9 0x252c54a88ab09ea)) (q (w 0x23c00e832516c6 0x2c2401080150002 0x25a00ec001011e 0x2bec1c98011000e) (w 0xc2b9801d0c96 0x4414383d48023 0x192c2b98cf715f6 0x102008c003003a))) (q (q (w 0x7449982e906ea 0x7ac3cf404b8006 0xcc509872305d6 0x44439804b000a) (w 0x24cc00a8001011e 0xf2001c003003a 0x5c00386af018a 0x32454f40118006)) (q (w 0x1acc42380810ad2 0x4400380010a86 0x2a0c4cf40118662 0xc00b80070d5e) (w 0x188c5d0800c802f 0x211c040827d153e 0x400b85430d66 0x5c2006c011000e)))) (q (q (q (w 0x21ec3b781b30642 0x23c14c82b50106 0x11ac5bd80010006 0xf6435780c50136) (w 0x23c00380ab001a 0x3601780030002 0x4600081d5011d 0x5e0008727011d)) (q (w 0x40478a950041 0x11ac5c287a4803b 0x7400380ab002e 0x34000808f0532) (w 0x1f6a006c0110676 0x4fc008c245131a 0x33ec03c8010802f 0x1e4001880b001a))) (q (q (w 0xfc2974011801a 0x25040b7837d08a6 0x22ec2de89b90fae 0x23c06285370426) (w 0x4467d82bf0002 0x1ac0dd401d801a 0x743ef87f91dfa 0x33ec0018001011e)) (q (w 0x104006c011001a 0xc2c6401187b2 0x543f2833b0022 0x2afc30e4011801a) (w 0x6c0fe8299002a 0x4047800d0022 0x2644000818e801b 0x4600687d5097e)))))) (q (q (q (q (q (w 0x3400180270fbd 0x2e41e888e6803b 0x1262019c00d0662 0x108c5dc811b0722) (w 0x26e41b689a30922 0x534019887f0a6e 0x12ec6cf801d0a06 0x15640008003001a)) (q (w 0xbbc022821e803b 0x6ac0d9869d077e 0x22542de861d1372 0x2ac14c85371d66) (w 0x11b43ef86f1000e 0x12ec00e82e719f6 0xc000808f0022 0x7c3f64011801a))) (q (q (w 0x15640068003004e 0x23c58480110766 0x2534055401d8002 0x23c01081b90036) (w 0xb9c00685590002 0x130c2b8401d803a 0x441d98101003f 0x2452013c00d0ab2)) (q (w 0x7c001824306a6 0x9c01ec00d0766 0x9e00e80110ab2 0x1c243f68243001d) (w 0x7400f80270d46 0xc2ac80110766 0x1e472e400f801a 0x4047880b0fda)))) (q (q (q (w 0xc42008c00f0006 0xc00080790062 0x162200ec021001a 0xcc417480330372) (w 0x8400e8e4b1b16 0x3c00680030002 0x34019801e803b 0x33ec01e87da803f)) (q (w 0x7c3c7817b1c82 0x7e00e8011001e 0x7c013c1490215 0x390a00ec00d003a) (w 0x743f4803100e2 0x54006800f0022 0x2ac27d8e32801b 0x400680210036))) (q (q (w 0x113c257400f8006 0x1401084bf074e 0x7e2007c00f001a 0x2c2400780030b0a) (w 0x21d2007c001011e 0x30413b8491080a 0x256c39180a3037a 0xadc0d2831f112e)) (q (w 0x278c002808f10e6 0x42c284bf001a 0xadc04680948023 0x1400a80111c6a) (w 0x23c24a800d13c6 0x2b8c3cf40118002 0xc7c00180150fda 0x340028001011e))))) (q (q (q (q (w 0xac566401b8022 0x1e944b78490803b 0xadc0698ae30146 0x12fc4f180030046) (w 0x74000808f063e 0x34002800f0036 0x28c16a400f8022 0x1425d800f1376)) (q (w 0x292c04a400f801a 0x125400a8e351376 0x23c007800d000a 0x14f400c400f8002) (w 0x11ac30e8aad09aa 0x4f4372827f04f6 0x292c60283590f42 0x1418f80ab13c6))) (q (q (w 0x23c0068007035e 0xbc001800f0002 0x66007802c8023 0x444f1857b170d) (w 0x1c055846b0676 0x2ad40de80190376 0x23c0068005063e 0xcec24e401b8002)) (q (w 0x4540cb8016803b 0xbac00e861d0ab6 0x3c0d7801113c6 0x1c055846b0006) (w 0xc7c55a80190376 0x4047800d000a 0x2e143c740038036 0x124235801b0006)))) (q (q (q (w 0x1c055831f13c6 0x404780190376 0x12001c00d000a 0x4047800d1d6e) (w 0x1fd2000c003001e 0x1f9409f81970012 0xc00082eb002a 0x3400280190376)) (q (w 0x3bc000c011001e 0x89c19f83668007 0x13ac6e380a0800b 0x388a004c16b02ce) (w 0x4c418a400d8002 0x466a7800f861a 0x381c116805302c1 0x3458d8610802b))) (q (q (w 0xab46298ce70876 0x18840ce81e50aca 0x5e154834305c6 0xaa41a18a5718b5) (w 0x314a00bc0170ba2 0x664007831502ca 0xd0c1718007002e 0x7444a4400f8552)) (q (w 0xaa4171800f03b2 0x54076400f8686 0x46ab40159c0e 0x544fd8010802f) (w 0xaa41a1800f000e 0x3c1068c52801f 0x36427a84bc8023 0x46000801118a6))))))) (q (q (q (q (q (q (w 0xb8c11181e11291 0xd0c154800f0022 0x460008650801f 0x56324831d0005) (w 0x1e5400a84f512ed 0xcf475840158002 0x8bc0f786ad15d6 0x2bbc29584490466)) (q (w 0x1eac296817902e6 0x13d4267807704a6 0x415f86350e1a 0x1194081847a8033) (w 0x1f8400c8af70fde 0x6600080070156 0x1fec23584d109a9 0x6e00080070156))) (q (q (w 0x1fec26880630a9d 0x199c096858f0002 0x135c048801b05ea 0x1c30e80ab09a2) (w 0x133a00ec0010b5a 0x7e629818306ee 0x7400f82970f7d 0x7600086670c3a)) (q (w 0x6cc0bd83bf07b9 0x30544d284670356 0x11cc232861b0e1a 0x8600087bf08e2) (w 0x2ac23587fb003e 0x7e000812d000e 0x8e02688f30015 0x14d442885f30c06)))) (q (q (q (w 0x7c00e8537101a 0x42fb8667000e 0x13444ef87fa8057 0x2bbc302402d8002) (w 0xb42ba87e11692 0x1fec268801b09ae 0x14dc29d880d0056 0x17dc00f801d0a6a)) (q (w 0x4b400380ab0b1e 0x7600082f50cce 0x1eaa00fc5430045 0x16b400c899d09ba) (w 0x8426c40238002 0x5440685370046 0x4b400380ab0bee 0x8e000801d0cce))) (q (q (w 0x1fec07b8537093d 0x1a32015c001101a 0x2ae40658399062e 0xd940b982a71492) (w 0x14dc235852d0c3a 0x1f4440687fb09a2 0xac15f80eb0e1a 0x1c055801d0046)) (q (w 0x13444bb402b8002 0xac016c0010f2a 0x26fc1d040238046 0x9f430185970a42) (w 0x1c2e5801d0046 0x150c5538e20803b 0x315c32440238002 0x15dc0f1801b099e))))) (q (q (q (q (w 0x66402b8cc30bfe 0x1c01189bf04de 0x261c1f485430b4a 0xfa400d4023803a) (w 0x128a015c01d130e 0x346c00f8c530a32 0x13c0158851099e 0x74003802301a2)) (q (w 0x18842a38512803f 0x7c25b82d305ae 0x19c1a640238c92 0x8e26786490046) (w 0x12dc06089110071 0x192418e802318a6 0x8f42464023899e 0x10e42c585a70c22))) (q (q (w 0x7c00e83a3087a 0x23ac308402b8002 0x169c66283ad047a 0x19242f4801f003a) (w 0x15c20586e6805f 0x74003802f1986 0x8c015800b02ce 0x162a017c4cf0c92)) (q (w 0x2c0b3802f1d3e 0x133c32480230056 0xa011c001003e 0x19042c58e9f1da2) (w 0xffc2058d210c22 0xc741a2826d1be2 0x1a4531801f000e 0x4011806d003a)))) (q (q (q (w 0xae0008e208007 0xc0158227033d 0x74003802300da 0x6a40e281908007) (w 0x8cc1278209054a 0x14cc27c86c3036a 0xde405680a7006a 0x11ec375817b12ee)) (q (w 0x13743ca83b71582 0x1c343f7846509b2 0xecc3e8880d0a6e 0xc7c60f40238002) (w 0x14dc26c87bf0042 0xbe00087d1101a 0xbc00a807715ed 0xc00f80ab0bee))) (q (q (w 0x133a017c001000e 0x160018c53000a 0x841df817907b9 0x269430e81ab0366) (w 0x14dc38687bf052e 0x62010c001101a 0x1401780150046 0x1c05585f70042)) (q (w 0xe00181e9003e 0x314a002c0011019 0x160c01d84c7020e 0x843f081c905ca) (w 0x11ac30e80510532 0x142fb87fb0a6e 0x1c055801f0006 0xc016800103d2)))))) (q (q (q (q (q (w 0xd0c0f286d4802b 0xac3df80d10d66 0x7400a87ab182a 0x560008003003e) (w 0x1c343f780d50f55 0x5fc1f040198002 0x25dc22287950076 0x1f842c180010a56)) (q (w 0x1fec26887ef12f6 0x400380ab101a 0x1c1b6896c800f 0x5400c87fb0fde) (w 0xe000801f0006 0x2d6c46a8267038d 0x5cc286847d0942 0x1e231852d02f6))) (q (q (w 0xc0dd87fb09a2 0x22200ac0010fde 0x337c17187ab037a 0x14b40bd879501b2) (w 0x18f418e8b110e1a 0x72446a87bf0552 0xf3200cc001152a 0x337c23d87ab037e)) (q (w 0x14b40bd879503e6 0x10c10a80010e1a 0x1a9436785f50032 0xaa4594805b049a) (w 0x18f413387bf063a 0x72446a89950c72 0x6ec2c785f7152a 0x6600087ef0006)))) (q (q (q (w 0x224421880090015 0x49c1c380990562 0x11c68040098b6e 0xabc623811f0626) (w 0x151c06888890452 0x264158830e803b 0x16dc0938009070e 0x13ec1dd4009803a)) (q (w 0x1f4400181bb064a 0x13d400485b30002 0x640dd84fb0156 0x400187ef002a) (w 0x5600087948013 0x1fea00cc0010fdd 0x43f0401d8002 0x86000864c803f))) (q (q (w 0x204a011c001102d 0x43d5402b8002 0xbe0008b54805b 0x3702018c0011041) (w 0x41c540338002 0xee00086c4806b 0x134201ec0011655 0x45ac403f8002)) (q (w 0x15140f08d228003 0x155c25640418c3e 0x1161fd80aa8087 0x2aa023c5150155) (w 0x47c0554049824a 0x13627780aa8097 0x2aa028c4ed0155 0x13940554053824e))))) (q (q (q (q (w 0x17e27480aa80af 0x18e2bb81d90315 0x19e0bc81730225 0xd6a034c9bb0071) (w 0x22742f7806b80ce 0xe2036c89b0c76 0x3e14b81c9001e 0x2632038c25f00e9)) (q (w 0x1ce00f8023007e 0x14a03ac5e506dd 0x4ca025c04b1112 0x13f41264053864e) (w 0x1c6038886080ef 0x116022804b00bd 0x105a02fc1790115 0x275400f40798512))) (q (q (w 0xa6c0cd407b802a 0x109c0ab807080fb 0x1c64b18bab0bae 0x18ea03fc577013d) (w 0x3bdc00f4081806a 0x14140354025804a 0x1de27c807680d7 0xda041c57d1a85)) (q (w 0xa64007403788a6 0xfc003801c801f 0xac04e80250376 0x6441c80150012) (w 0xb426e801c800f 0x26747808081003e 0x1c0028001142a 0x24015809d0376)))) (q (q (q (w 0x1e00c8839002a 0x1c02e800f10d5 0x1e00c8009007a 0x93403a842913e9) (w 0x960d98bd48013 0x10c1c080a90901 0xde4180407583e2 0x2c45868481053a)) (q (w 0x2203ac3cd00ea 0x6cc03a876d132a 0x6444d8bd50356 0x6ec00380230b7a) (w 0xf4007861c8013 0x7c631801c8103 0x542013c50b004e 0x7bc12e80530d26))) (q (q (w 0x108429d8a13112e 0x2c4054886b039a 0xe40348297149e 0x150c3b2802d004e) (w 0x1adc03a86970102 0x9423285591136 0x16f400c800900ba 0x62004c0070046)) (q (w 0x2254223805d0dd6 0x6400285371372 0x1c00480330046 0x2665c85a2800f) (w 0x5b200cc2ad1a35 0x384023834102b6 0x2a013c2a90092 0x764013806300f2))))))))) (q (q (q (q (q (w 0x24306400b8aee 0xa41a3800c8013 0x9e0288044801b 0x10a014c5c702a9) (w 0xec5ea80a50366 0x72444d8b6f0052 0xad409782248087 0xa642e38029056e)) (q (w 0xbec0978b468053 0xec5ea8bb70c3a 0x1a1435280430052 0xce411c805b049a) (w 0x72414c827900c2 0x72477285371136 0x14bc22282748053 0x16b43a9863f00ce))) (q (q (w 0x1aa01dc5c50b8e 0xac45ed831d00c2 0x12c02b804d00b2 0xec27a84fb004e) (w 0x6ec44d85c70b8a 0x541548cde804f 0xd640bd831d006a 0x8cc35382830616)) (q (w 0x2f5401681b300c2 0x1d4c4ca802717b2 0x28da00ac5f70376 0x33bc0d58061094a) (w 0x5c5ea85b910ba 0x5404e802b0002 0x11dc002802905ea 0xe7a000c1bb000e)))) (q (q (q (w 0x243415b802f010a 0x276c1928a95086a 0x1fa00ac9950532 0x13c2d180091972) (w 0xb1c01c40098a86 0xb42bb85270a42 0x15400485ad17b2 0x63402080188013)) (q (w 0xe418e806f0c6e 0x5e2bb88d50c7a 0x2c49b803500d9 0x13d427d89f9003e) (w 0x2f642dc802d002e 0x2404e802b007a 0x6ec00380150392 0x60108001092a))) (q (q (w 0xfac03e846f0c39 0x2f540d580130732 0x99c01d823917b2 0x14dc3a9899511aa) (w 0x16b40d6809c8013 0x18dc4e182e28017 0x2c5ec802d0062 0xc7401a81c90552)) (q (w 0x840dd88ab152a 0x24002801d007e 0x226c000803f003a 0xe2000c0210376) (w 0x1a6407c8899050a 0x7c48a85e30472 0x724038802b0106 0xb41ce8495002a))))) (q (q (q (w 0x943b689950eca 0x6ec2de8bd50356 0xb94285807a8013 0xc740328a690a86) (w 0x18f431c80390392 0x2401f88d5152a 0x6ec0118765005a 0x60008033000e)) (q (w 0x1a0415b805f0615 0x6ac1df824f0d56 0x11dc01285511d0a 0x11cc01585f71136) (w 0x274007861d08e2 0xc01e805d0006 0x87a001c001000e 0xa6430e83bf05de))) (q (q (w 0xd8c13488328013 0xfc00d898d0806 0x1a7400481c90be6 0x226c29b8eb31926) (w 0x262c7805d0b7a 0x9f433b800d00e5 0x440118009000a 0x14bc2288036800b)) (q (w 0x1a04358807700be 0x11cc238824f0602 0x20454280c7056e 0x6ac002802b001e) (w 0x945ec8bd5005a 0x16f444d800708ee 0x402e80030046 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h32 h44 h46 h48 h50 h52 h58 h59 h61 h62 h64 h90 h97 h105 h114 h119 h122 h123 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u30 := (R u62 (R u32 (R u26 Z1494 26) 32) 62)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u190 := (R (R u62 (R (R (R (R Z3181 u30 30) u46 46) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2227489 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4135,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1001,(R (R Z1901 u69 69) u97 97),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u71 (R u70 Z345 70) 71),(R u32 Z1181 32),(R (R (R Z2142 u46 46) u58 58) u170 170),Z3412⟩,⟨Z575,Z1459,(R u48 Z2388 48),Z3927⟩,⟨Z792,(R u50 Z1710 50),Z2691,Z4015⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1039,Z1958,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R Z417 u105 105),(R u57 Z1231 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3521⟩,⟨Z618,(R u32 Z1536 32),(R Z2430 u112 112),Z3949⟩,⟨(R u65 Z837 65),Z1772,Z2745,Z4038⟩⟩,⟨⟨Z190,(R u70 Z1091 70),(R u71 Z2002 71),Z3247⟩,⟨Z474,(R (R Z1343 u28 28) u155 155),Z2258,Z3668⟩,⟨(R u70 Z676 70),Z1572,(R u57 Z2503 57),Z3971⟩,⟨Z905,Z1826,(R u50 Z2766 50),Z4076⟩⟩,⟨⟨(R u71 Z303 71),(R u7 Z1126 7),(R Z2063 u112 112),Z3327⟩,⟨Z519,(R Z1373 u123 123),Z2317,Z3903⟩,⟨(R u71 Z723 71),(R u1 Z1644 1),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3993⟩,⟨Z942,Z1848,Z2813,(R Z4110 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4153,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1006,(R (R Z1926 u46 46) u166 166),Z2902⟩,⟨(R u1 Z376 1),Z1196,Z2161,Z3424⟩,⟨Z579,Z1468,Z2394,Z3931⟩,⟨(R u1 Z802 1),(R (R Z1742 u97 97) u114 114),(R Z2696 u114 114),Z4021⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1048,(R u7 Z1968 7),Z3098⟩,⟨(R u26 Z431 26),(R u121 Z1255 121),Z2203,Z3546⟩,⟨(R Z627 u69 69),(R u32 Z1540 32),(R u48 Z2444 48),Z3955⟩,⟨(R u50 Z852 50),Z1789,(R Z2751 u125 125),Z4044⟩⟩,⟨⟨(R u70 Z272 70),(R u70 Z1099 70),(R u48 Z2016 48),(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨Z493,(R (R (R Z1347 u28 28) u59 59) u155 155),Z2265,Z3706⟩,⟨(R u7 Z688 7),Z1578,(R (R Z2537 u97 97) u114 114),Z3977⟩,⟨Z916,Z1830,Z2782,Z4081⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z1139 71),(R u57 Z2074 57),Z3353⟩,⟨Z526,Z1411,(R (R Z2327 u105 105) u125 125),Z3909⟩,⟨(R u71 Z730 71),(R u1 Z1653 1),(R (R Z2641 u119 119) u123 123),Z3997⟩,⟨Z951,Z1852,Z2818,Z4117⟩⟩⟩,⟨⟨⟨⟨Z35,Z4158,Z35,Z35⟩,(R Z1025 u5 5),(R u70 Z1941 70),(R Z2908 u119 119)⟩,⟨(R u1 Z385 1),(R Z1214 u96 96),(R (R Z2167 u105 105) u122 122),Z3443⟩,⟨Z596,(R Z1478 u125 125),Z2419,Z3937⟩,⟨(R Z814 u145 145),Z1746,Z2706,Z4027⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1056 u69 69),(R u7 Z1976 7),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u26 Z440 26),(R u121 Z1261 121),(R (R Z2219 u105 105) u123 123),Z3632⟩,⟨(R u6 Z644 6),Z1545,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3959⟩,⟨(R u50 (R u26 Z860 26) 50),(R Z1798 u97 97),(R u62 Z2755 62),Z4065⟩⟩,⟨⟨(R u70 Z276 70),Z1105,(R u48 Z2025 48),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨Z503,Z1353,Z2276,Z3854⟩,⟨(R u7 Z701 7),(R Z1583 u96 96),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3981⟩,⟨Z926,Z1835,(R (R Z2804 u114 114) u126 126),(R Z4087 u60 60)⟩⟩,⟨⟨Z315,(R u71 Z1150 71),(R u57 Z2081 57),Z3378⟩,⟨(R (R (R Z550 u28 28) u44 44) u140 140),(R (R Z1424 u90 90) u96 96),(R (R Z2379 u112 112) u126 126),Z3915⟩,⟨(R u48 Z746 48),Z1695,(R (R Z2646 u119 119) u123 123),Z4005⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),Z1869,Z2823,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4164,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1032,(R u70 Z1949 70),(R u57 Z2927 57)⟩,⟨(R u65 Z402 65),(R u57 (R u26 Z1223 26) 57),Z2183,Z3501⟩,⟨Z610,(R (R (R Z1530 u90 90) u96 96) u126 126),Z2424,Z3943⟩,⟨(R u65 Z830 65),Z1760,(R (R Z2722 u61 61) u181 181),Z4033⟩⟩,⟨⟨Z164,(R u6 Z1069 6),(R u71 Z1991 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z460,(R (R (R (R u26 Z1293 26) u28 28) u58 58) u154 154),Z2251,Z3661⟩,⟨(R u70 Z667 70),Z1550,(R u57 (R u50 Z2493 50) 57),Z3967⟩,⟨(R (R Z896 u90 90) u114 114),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u50 Z2760 50),Z4071⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u7 Z1118 7),Z2043,Z3320⟩,⟨Z510,Z1365,(R (R (R Z2301 u46 46) u61 61) u173 173),Z3898⟩,⟨(R u71 Z714 71),(R (R (R u32 (R (R Z1609 u28 28) u30 30) 32) u64 64) u160 160),Z2594,Z3987⟩,⟨Z933,Z1839,Z2809,Z4104⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u32 Z1168 32),Z2126,Z3385⟩,⟨Z561,(R (R (R Z1451 u30 30) u61 61) u157 157),(R u48 Z2384 48),Z3919⟩,⟨(R u48 (R u32 Z755 32) 48),(R u50 Z1701 50),Z2681,(R Z4009 u60 60)⟩,⟨Z988,Z1881,Z2869,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4136,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1002,(R u6 Z1912 6),Z2896⟩,⟨Z368,Z1186,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3413⟩,⟨Z576,Z1460,(R u48 Z2389 48),Z3928⟩,⟨(R u1 Z795 1),Z1715,Z2692,Z4017⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1041,(R u7 Z1962 7),Z3095⟩,⟨Z421,(R u57 Z1232 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3522⟩,⟨Z619,(R u32 Z1537 32),(R Z2431 u112 112),Z3950⟩,⟨Z840,Z1777,(R (R Z2747 u119 119) u125 125),Z4039⟩⟩,⟨⟨(R u6 Z263 6),(R u70 Z1093 70),(R Z2005 u119 119),(R (R (R Z3258 u119 119) u123 123) u125 125)⟩,⟨Z481,(R (R (R Z1344 u28 28) u59 59) u155 155),Z2259,Z3689⟩,⟨(R u70 Z677 70),Z1573,(R u121 Z2525 121),Z3972⟩,⟨Z907,Z1827,(R u62 Z2768 62),Z4078⟩⟩,⟨⟨(R u71 Z308 71),(R u7 Z1127 7),(R u57 Z2067 57),Z3328⟩,⟨Z521,(R Z1374 u123 123),(R (R Z2323 u105 105) u125 125),Z3904⟩,⟨(R u71 Z726 71),(R u1 Z1647 1),Z2623,Z3994⟩,⟨Z945,Z1849,Z2814,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4154,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1013,(R u70 Z1935 70),Z2903⟩,⟨(R u1 Z377 1),Z1202,(R (R Z2164 u105 105) u122 122),Z3425⟩,⟨Z580,Z1471,Z2398,Z3932⟩,⟨(R u1 Z804 1),(R (R Z1743 u97 97) u114 114),(R Z2697 u114 114),Z4022⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1051 u69 69),(R u7 Z1971 7),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u26 Z433 26),(R u121 Z1257 121),Z2205,Z3547⟩,⟨(R Z628 u69 69),(R u32 Z1541 32),(R (R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64) u176 176),Z3956⟩,⟨(R u50 (R u26 Z854 26) 50),(R Z1794 u97 97),(R (R Z2752 u119 119) u125 125),(R Z4045 u60 60)⟩⟩,⟨⟨(R u70 Z273 70),(R u70 Z1100 70),Z2017,Z3295⟩,⟨Z495,Z1349,Z2269,Z3756⟩,⟨(R u7 Z691 7),Z1579,(R u50 Z2547 50),Z3978⟩,⟨Z919,Z1832,Z2783,Z4084⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1142 71),(R u57 Z2076 57),Z3372⟩,⟨Z527,Z1421,(R (R Z2328 u105 105) u125 125),Z3910⟩,⟨(R u71 Z732 71),(R u1 Z1659 1),(R (R Z2642 u119 119) u123 123),Z3998⟩,⟨Z952,Z1854,Z2819,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4159 u60 60),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1027 u5 5),(R u70 Z1944 70),(R Z2909 u119 119)⟩,⟨(R u1 Z386 1),(R Z1215 u96 96),(R (R Z2168 u105 105) u122 122),Z3445⟩,⟨Z599,(R Z1479 u125 125),Z2420,Z3938⟩,⟨(R u65 Z824 65),Z1748,Z2712,Z4028⟩⟩,⟨⟨Z141,Z1057,(R u7 Z1977 7),(R Z3103 u123 123)⟩,⟨Z443,(R u26 Z1277 26),(R (R Z2220 u105 105) u123 123),Z3641⟩,⟨(R (R (R Z656 u30 30) u46 46) u142 142),Z1546,(R (R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64) u176 176),Z3960⟩,⟨(R u50 (R u26 Z863 26) 50),Z1799,Z2757,Z4066⟩⟩,⟨⟨(R u70 Z277 70),Z1110,(R u48 Z2028 48),Z3317⟩,⟨Z504,Z1354,Z2287,Z3866⟩,⟨(R u7 Z703 7),(R Z1584 u96 96),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3982⟩,⟨Z928,Z1836,(R (R Z2805 u114 114) u126 126),Z4089⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u71 Z1153 71),(R u57 Z2083 57),Z3380⟩,⟨(R (R (R Z551 u28 28) u44 44) u140 140),(R (R Z1427 u90 90) u96 96),(R (R Z2381 u112 112) u126 126),Z3916⟩,⟨(R u48 (R u32 Z749 32) 48),(R u50 Z1696 50),Z2678,Z4006⟩,⟨Z981,(R Z1874 u5 5),Z2824,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4166 u60 60),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1034,(R u70 Z1950 70),(R u57 Z2928 57)⟩,⟨(R u65 Z405 65),(R u57 (R u26 Z1225 26) 57),Z2185,Z3505⟩,⟨Z612,(R (R (R Z1533 u90 90) u96 96) u126 126),Z2425,Z3944⟩,⟨(R u65 Z832 65),Z1763,(R (R Z2725 u61 61) u181 181),Z4034⟩⟩,⟨⟨Z187,(R u6 Z1073 6),(R u71 Z1993 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z468 u90 90),(R (R (R (R u26 Z1294 26) u30 30) u58 58) u154 154),Z2252,Z3663⟩,⟨(R u70 Z668 70),Z1553,(R u57 (R u50 Z2496 50) 57),Z3968⟩,⟨(R (R Z897 u90 90) u114 114),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u62 Z2761 62),Z4072⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u7 Z1120 7),Z2049,Z3321⟩,⟨Z512,(R Z1370 u123 123),Z2304,Z3900⟩,⟨(R u71 Z717 71),(R (R (R u32 (R (R Z1610 u28 28) u30 30) 32) u64 64) u160 160),Z2610,Z3988⟩,⟨Z935,Z1841,Z2810,Z4107⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u32 Z1172 32),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3386⟩,⟨Z562,(R (R (R Z1453 u30 30) u61 61) u157 157),(R u48 Z2385 48),Z3920⟩,⟨(R u48 (R u32 Z758 32) 48),Z1704,Z2682,(R Z4010 u60 60)⟩,⟨Z998,Z1886,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4129 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4137 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1003,(R u6 Z1918 6),Z2899⟩,⟨(R u1 Z370 1),Z1190,Z2154,Z3415⟩,⟨Z577,Z1462,(R u48 Z2390 48),Z3929⟩,⟨(R u1 Z798 1),Z1730,Z2693,Z4018⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1043,(R u7 Z1965 7),Z3096⟩,⟨(R u26 Z424 26),(R u57 Z1234 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3524⟩,⟨Z622,(R u32 Z1538 32),(R Z2432 u112 112),Z3951⟩,⟨Z845,Z1778,(R (R Z2748 u119 119) u125 125),Z4042⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u70 Z1095 70),Z2011,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨Z484,(R (R (R Z1345 u28 28) u59 59) u155 155),Z2263,Z3690⟩,⟨(R u70 Z679 70),Z1575,(R u121 Z2529 121),(R Z3973 u60 60)⟩,⟨Z911,Z1828,(R u62 (R u50 Z2770 50) 62),Z4079⟩⟩,⟨⟨(R u71 Z309 71),(R u7 Z1129 7),(R u57 Z2070 57),Z3351⟩,⟨Z522,Z1409,(R (R Z2325 u105 105) u125 125),Z3905⟩,⟨(R u71 Z727 71),(R u1 Z1649 1),Z2624,Z3995⟩,⟨Z947,Z1850,Z2815,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4155 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1019,(R u70 Z1938 70),(R Z2906 u119 119)⟩,⟨(R u1 Z379 1),(R Z1210 u96 96),(R Z2165 u105 105),Z3427⟩,⟨Z583,(R Z1476 u125 125),Z2399,(R Z3933 u60 60)⟩,⟨(R u1 Z806 1),(R (R Z1744 u97 97) u114 114),(R Z2699 u114 114),Z4023⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1053 u69 69),(R u7 Z1973 7),(R (R Z3100 u122 122) u123 123)⟩,⟨Z434,(R u121 Z1258 121),Z2214,Z3610⟩,⟨Z633,(R u32 Z1543 32),(R (R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64) u176 176),Z3957⟩,⟨(R u26 Z856 26),(R Z1795 u97 97),Z2753,Z4047⟩⟩,⟨⟨(R u70 Z274 70),(R u70 Z1102 70),(R u48 Z2019 48),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨Z496,Z1350,(R Z2271 u112 112),Z3823⟩,⟨(R u7 Z694 7),(R Z1581 u96 96),(R u50 Z2560 50),Z3979⟩,⟨Z921,Z1833,(R (R Z2800 u114 114) u126 126),Z4085⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z1144 71),(R u57 Z2078 57),Z3373⟩,⟨Z528,(R (R Z1422 u90 90) u96 96),Z2360,Z3911⟩,⟨Z735,Z1693,(R Z2644 u123 123),Z4003⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),Z1860,Z2820,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4161,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1028 u5 5),(R u70 Z1946 70),(R Z2910 u119 119)⟩,⟨(R u65 Z396 65),Z1216,Z2170,Z3446⟩,⟨(R Z601 u5 5),(R Z1480 u125 125),Z2421,Z3940⟩,⟨(R u65 Z826 65),Z1751,Z2716,(R Z4029 u60 60)⟩⟩,⟨⟨Z161,(R u6 Z1060 6),(R u7 Z1978 7),Z3211⟩,⟨Z451,(R (R (R (R (R u26 Z1291 26) u28 28) u30 30) u58 58) u154 154),(R Z2221 u123 123),Z3645⟩,⟨(R u70 Z661 70),Z1547,Z2488,Z3961⟩,⟨Z872,Z1800,(R u62 (R u50 Z2758 50) 62),Z4067⟩⟩,⟨⟨(R u70 Z278 70),(R u7 Z1113 7),Z2034,Z3318⟩,⟨Z506,Z1356,(R (R (R Z2297 u46 46) u61 61) u173 173),Z3868⟩,⟨(R u7 Z704 7),(R Z1585 u96 96),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3985⟩,⟨Z929,Z1837,Z2807,Z4102⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1158 u119 119),Z2086,Z3382⟩,⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z1428,Z2382,Z3917⟩,⟨(R u32 Z751 32),Z1698,Z2679,Z4007⟩,⟨Z982,(R Z1875 u5 5),Z2829,Z4126⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1035,(R u70 Z1951 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u65 Z408 65),(R u57 (R u26 Z1226 26) 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3517⟩,⟨Z613,Z1534,Z2427,Z3945⟩,⟨(R u65 Z834 65),Z1768,Z2732,Z4036⟩⟩,⟨⟨Z188,(R u70 Z1086 70),(R u71 Z1997 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z472 u90 90),(R (R (R (R (R u26 Z1295 26) u28 28) u30 30) u58 58) u154 154),Z2253,Z3665⟩,⟨(R u70 Z670 70),Z1560,(R u57 (R u50 Z2497 50) 57),Z3969⟩,⟨Z898,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u62 (R u50 Z2764 50) 62),Z4073⟩⟩,⟨⟨(R u71 Z301 71),(R u7 Z1122 7),(R Z2059 u112 112),Z3323⟩,⟨Z513,(R Z1371 u123 123),Z2306,Z3901⟩,⟨(R u71 Z720 71),(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3991⟩,⟨Z937,Z1846,Z2811,Z4108⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u32 Z1174 32),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3388⟩,⟨Z569,Z1456,(R u48 Z2386 48),Z3921⟩,⟨(R (R Z789 u96 96) u112 112),(R u50 Z1705 50),Z2683,Z4013⟩,⟨Z999,Z1892,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4139,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1004,(R u6 Z1924 6),Z2900⟩,⟨(R u1 Z373 1),Z1193,Z2156,Z3417⟩,⟨Z578,Z1466,(R u48 Z2392 48),Z3930⟩,⟨(R u1 Z800 1),(R Z1741 u97 97),(R Z2695 u114 114),Z4020⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1045,(R u7 Z1967 7),Z3097⟩,⟨Z425,(R u57 Z1235 57),Z2201,Z3545⟩,⟨Z625,(R u32 Z1539 32),(R Z2433 u112 112),Z3952⟩,⟨(R u26 Z847 26),Z1780,(R (R Z2750 u119 119) u125 125),Z4043⟩⟩,⟨⟨(R u70 Z271 70),(R u70 Z1097 70),(R u48 Z2013 48),(R (R Z3260 u123 123) u125 125)⟩,⟨Z490,(R (R (R Z1346 u28 28) u59 59) u155 155),Z2264,Z3692⟩,⟨Z682,Z1576,(R u121 Z2532 121),(R Z3974 u60 60)⟩,⟨Z913,Z1829,(R u62 (R u50 Z2771 50) 62),Z4080⟩⟩,⟨⟨(R u71 Z310 71),(R u7 Z1130 7),(R u57 Z2072 57),Z3352⟩,⟨Z525,Z1410,(R Z2326 u125 125),Z3906⟩,⟨(R u71 Z729 71),(R u1 Z1650 1),Z2636,Z3996⟩,⟨Z950,Z1851,Z2817,Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4157,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1022,(R u70 Z1940 70),(R Z2907 u119 119)⟩,⟨(R u1 Z383 1),(R Z1213 u96 96),(R (R Z2166 u105 105) u122 122),Z3441⟩,⟨Z590,(R Z1477 u125 125),Z2401,(R Z3934 u60 60)⟩,⟨(R u1 Z808 1),(R Z1745 u114 114),Z2700,Z4026⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1055 u69 69),(R u7 Z1974 7),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u26 Z437 26),(R u121 Z1260 121),(R (R Z2217 u105 105) u123 123),Z3613⟩,⟨(R u6 Z638 6),(R u32 Z1544 32),(R (R (R u48 (R Z2459 u46 46) 48) u64 64) u176 176),Z3958⟩,⟨(R u50 Z858 50),(R Z1796 u97 97),(R u50 Z2754 50),Z4063⟩⟩,⟨⟨(R u70 Z275 70),(R u70 Z1103 70),(R u48 Z2022 48),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨Z501,Z1351,(R Z2274 u112 112),Z3824⟩,⟨(R u7 Z697 7),(R Z1582 u96 96),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3980⟩,⟨Z925,Z1834,(R (R Z2801 u114 114) u126 126),Z4086⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u71 Z1148 71),(R u57 Z2080 57),Z3375⟩,⟨Z532,(R (R Z1423 u90 90) u96 96),Z2362,Z3912⟩,⟨Z739,Z1694,(R (R Z2645 u119 119) u123 123),Z4004⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),Z1866,Z2821,(R Z4120 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4162 u60 60),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1031,(R u70 Z1947 70),(R u57 Z2926 57)⟩,⟨(R u65 Z399 65),(R u57 (R u26 Z1220 26) 57),Z2181,Z3500⟩,⟨(R Z602 u5 5),(R (R (R Z1529 u90 90) u96 96) u126 126),Z2422,Z3942⟩,⟨(R u65 Z828 65),Z1754,(R (R Z2721 u61 61) u181 181),Z4031⟩⟩,⟨⟨Z162,(R u6 Z1063 6),(R u71 Z1988 71),Z3231⟩,⟨Z454,(R (R (R (R (R u26 Z1292 26) u28 28) u30 30) u58 58) u154 154),(R (R Z2222 u105 105) u123 123),Z3651⟩,⟨(R u70 Z664 70),Z1549,(R u57 (R u50 Z2490 50) 57),Z3962⟩,⟨(R (R Z895 u90 90) u114 114),Z1812,(R u50 Z2759 50),Z4068⟩⟩,⟨⟨(R u70 Z279 70),(R u7 Z1116 7),Z2040,Z3319⟩,⟨Z507,Z1360,(R (R (R Z2299 u46 46) u61 61) u173 173),Z3897⟩,⟨(R u7 Z706 7),(R u32 Z1595 32),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3986⟩,⟨Z931,Z1838,Z2808,Z4103⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1163,Z2117,Z3384⟩,⟨(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z1450 u30 30) u61 61) u157 157),(R u48 Z2383 48),Z3918⟩,⟨(R u48 Z752 48),(R u50 Z1699 50),Z2680,Z4008⟩,⟨Z985,Z1880,Z2859,Z4127⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1037,Z1952,(R u121 Z2943 121)⟩,⟨(R u65 Z411 65),(R u57 Z1229 57),(R (R Z2192 u44 44) u171 171),Z3519⟩,⟨Z616,(R u32 Z1535 32),(R Z2429 u112 112),Z3946⟩,⟨(R u65 Z835 65),Z1769,Z2733,Z4037⟩⟩,⟨⟨Z189,(R u70 Z1089 70),(R u71 Z1999 71),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z473 u90 90),Z1322,Z2257,Z3666⟩,⟨(R u70 Z674 70),Z1571,(R u57 Z2499 57),Z3970⟩,⟨Z902,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u50 Z2765 50),(R Z4074 u60 60)⟩⟩,⟨⟨(R u71 Z302 71),(R u7 Z1124 7),(R Z2061 u112 112),Z3325⟩,⟨Z516,(R Z1372 u123 123),Z2311,Z3902⟩,⟨(R u71 Z721 71),(R (R (R u32 (R (R Z1613 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3992⟩,⟨Z939,Z1847,Z2812,Z4109⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u32 Z1178 32),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3390⟩,⟨Z574,Z1457,(R u48 Z2387 48),Z3922⟩,⟨(R (R Z790 u96 96) u112 112),(R u50 Z1707 50),Z2690,Z4014⟩,⟨Z1000,(R (R Z1900 u69 69) u97 97),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4134⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
