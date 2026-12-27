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
private def s2227489 : Store4 := (node (node (node (node (node (lf 286739) (lf 417811) (lf 69825364451415) (lf 14630469649)) (node (lf 1237015) (lf 69823216705583) (lf 495455339820105770) (lf 126458065109076)) (node (lf 14966595743) (lf 8560262142083443753096) (lf 141303956054201) (lf 14966595743)) (node (lf 8560118009301034107016) (lf 5704925252) (lf 3244337) (lf 8560118009301034107016))) (node (node (lf 109961364504713) (lf 34088551858198) (lf 770128) (lf 116558433779736)) (node (lf 18143619768329) (lf 393248) (lf 7315742797) (lf 128658296356966)) (node (lf 88521290514576) (lf 7315497029) (lf 140754602934462) (lf 88521290514576)) (node (lf 1417261) (lf 423386199232135190) (lf 3318163) (lf 1417261))) (node (node (lf 1695903) (lf 101717040758936) (lf 7248560196) (lf 131952670539816)) (node (lf 1269787) (lf 1630279) (lf 62129856897103) (lf 1269787)) (node (lf 335909) (lf 6375989323) (lf 3227913) (lf 335909)) (node (lf 3288719399) (lf 136903762026697) (lf 15704342533) (lf 3288719399))) (node (node (lf 1812127763) (lf 846779546229620890) (lf 127008761233574) (lf 119859250413626)) (node (lf 14832345243) (lf 1035945575865450695) (lf 62129789599792) (lf 14832345243)) (node (lf 127005875364007) (lf 5436448841) (lf 3227927) (lf 127005875364007)) (node (lf 7583703087) (lf 120960977551514) (lf 2031623) (lf 7583703087)))) (node (node (node (lf 303109) (lf 3959840803) (lf 140202699612375) (lf 15704342545)) (node (lf 47832447049751) (lf 105015911309487) (lf 129758144512202) (lf 139652204838996)) (node (lf 12819095703) (lf 58829979639883) (lf 140754200232120) (lf 12819095703)) (node (lf 58827831894059) (lf 5704810516) (lf 3342661) (lf 58827831894059))) (node (node (lf 1286289) (lf 105015777091751) (lf 655392) (lf 128653061865496)) (node (lf 17593863929864) (lf 1663175) (lf 893005) (lf 131957099724906)) (node (lf 2885984291) (lf 14027432133) (lf 17249059056) (lf 2885984291)) (node (lf 7315267629) (lf 122610110881991) (lf 3187075) (lf 7315267629))) (node (node (lf 139273) (lf 34088820293674) (lf 7248314404) (lf 109963377180726)) (node (lf 50031738707987) (lf 12027664488512367419398) (lf 69826438324327) (lf 50031738707987)) (node (lf 1368103) (lf 7449862223) (lf 3326221) (lf 1368103)) (node (lf 4228243499) (lf 977398781112287384) (lf 1187847) (lf 4228243499))) (node (node (lf 1220629) (lf 12684984476) (lf 136904835915977) (lf 16644522042)) (node (lf 14832345237) (lf 43985364631620) (lf 1153054011597586608) (lf 14832345237)) (node (lf 1384489) (lf 132505178595529) (lf 3244315) (lf 1384489)) (node (lf 91882494582086001678942224) (lf 121510666272924) (lf 11274616849) (lf 91882494582086001678942224)))) (node (node (node (lf 319495) (lf 3422855189) (lf 140202699579599) (lf 2031633)) (node (lf 118208171548823) (lf 140200551866527) (lf 129207784521898) (lf 131955757547606)) (node (lf 1318945) (lf 15772262603) (lf 69826438225983) (lf 1318945)) (node (lf 10994736881380318609451) (lf 990910679573102740) (lf 3195211) (lf 10994736881380318609451))) (node (node (lf 1679517) (lf 855785096552530070) (lf 811043) (lf 100066832859176)) (node (lf 119307280507017) (lf 1613893) (lf 131957302051020) (lf 139654083887216)) (node (lf 3422871587) (lf 15906480325) (lf 3195139) (lf 3422871587)) (node (lf 15906218155) (lf 118761685827734) (lf 11274616837) (lf 15906218155))) (node (node (lf 1187977) (lf 103916399648939) (lf 60480052543526) (lf 126456051843126)) (node (lf 120409073901723) (lf 15503794375) (lf 69826438324271) (lf 120409073901723)) (node (lf 56628003266595) (lf 14966972619) (lf 3260687) (lf 56628003266595)) (node (lf 7449600047) (lf 51683154083914) (lf 12482723847) (lf 7449600047))) (node (node (lf 1946361877) (lf 4228341791) (lf 136905372803241) (lf 119860189937736)) (node (lf 2214846487) (lf 119311039013063) (lf 811091) (lf 2214846487)) (node (lf 26391030841352) (lf 6107603027) (lf 3309863) (lf 26391030841352)) (node (lf 132503030833321) (lf 6376087631) (lf 12482723857) (lf 132503030833321)))) (node (node (node (lf 79790579942186610048679940) (lf 3355738132) (lf 1144036915530088606) (lf 92369177608216)) (node (lf 117659959230615) (lf 1144019321196232862) (lf 62129722712109) (lf 128657491050586)) (node (lf 2214830105) (lf 129207314800843) (lf 69826371108926) (lf 2214830105)) (node (lf 129205167055019) (lf 1761367) (lf 3178833) (lf 129205167055019))) (node (node (lf 1302673) (lf 101717107875993) (lf 1892579) (lf 117659019165736)) (node (lf 7969822190145161576596) (lf 5704884293) (lf 62129856929895) (lf 7969822190145161576596)) (node (lf 3020202019) (lf 5436465223) (lf 3293443) (lf 3020202019)) (node (lf 15906349229) (lf 119311441764505) (lf 14227767301) (lf 15906349229))) (node (node (lf 1543675923) (lf 102816351084699) (lf 127558852821190) (lf 139650191573046)) (node (lf 1946378261) (lf 14430101703) (lf 1974385) (lf 1946378261)) (node (lf 88859811084653856798556166) (lf 5436465229) (lf 3195157) (lf 88859811084653856798556166)) (node (lf 12819226795) (lf 122610379350171) (lf 14630469639) (lf 12819226795))) (node (node (lf 83418980732527781374738436) (lf 8523341879) (lf 1925227) (lf 16644636744)) (node (lf 6375596055) (lf 7969930299079227113608) (lf 1859763) (lf 6375596055)) (node (lf 6789194545579406164104) (lf 6107586579) (lf 3260715) (lf 6789194545579406164104)) (node (lf 1466419) (lf 8523604055) (lf 14227767313) (lf 1466419))))) (node (node (node (node (lf 1161947396767268868) (lf 3959873587) (lf 69825364451359) (lf 14630920282)) (node (lf 47830836387863) (lf 69823216705567) (lf 486447590205374506) (lf 128657088397396)) (node (lf 10671579287) (lf 1663051) (lf 136904835801273) (lf 10671579287)) (node (lf 1400875) (lf 5704925204) (lf 3277119) (lf 1400875))) (node (node (lf 109962438246537) (lf 30239925518358) (lf 770080) (lf 117657945423896)) (node (lf 17593863946260) (lf 1630405) (lf 925805) (lf 131956831289446)) (node (lf 88521290481808) (lf 486432745389113412) (lf 17114579134) (lf 88521290481808)) (node (lf 3288703019) (lf 51682885648406) (lf 3285391) (lf 3288703019))) (node (node (lf 1695919) (lf 136351858475176) (lf 7248560164) (lf 16644374568)) (node (lf 32437673631771) (lf 47834058006599) (lf 62129856897071) (lf 32437673631771)) (node (lf 368677) (lf 7449731147) (lf 3178765) (lf 368677)) (node (lf 4228259887) (lf 119311307448473) (lf 16107044869) (lf 4228259887))) (node (node (lf 5570224147) (lf 855786745484361882) (lf 136905372803303) (lf 126456320278586)) (node (lf 10805813397) (lf 1646665) (lf 62129655382064) (lf 10805813397)) (node (lf 100067236446375) (lf 7583965261) (lf 3277079) (lf 100067236446375)) (node (lf 3288703017) (lf 122060489179290) (lf 17046683655) (lf 3288703017)))) (node (node (node (lf 565253) (lf 3959840787) (lf 122610245099679) (lf 15704662122)) (node (lf 84022336846697872777953286) (lf 105015911309471) (lf 129758144512170) (lf 119861129461846)) (node (lf 14966579351) (lf 1486237360290627659) (lf 136904768684216) (lf 14966579351)) (node (lf 58827831861283) (lf 121510599237829) (lf 3227975) (lf 58827831861283))) (node (node (lf 1417361) (lf 105015642841239) (lf 1859683) (lf 131951596797976)) (node (lf 101715094462613) (lf 1859783) (lf 892973) (lf 16644915306)) (node (lf 3422855203) (lf 14832771277) (lf 17249009904) (lf 3422855203)) (node (lf 11879686315) (lf 122610110881943) (lf 3219847) (lf 11879686315))) (node (node (lf 270353) (lf 34088820293658) (lf 1892455) (lf 116560447045686)) (node (lf 10404224882845128286226) (lf 12027736546106405347334) (lf 61030076833871) (lf 10404224882845128286226)) (node (lf 56627600613411) (lf 14027448523) (lf 3162383) (lf 56627600613411)) (node (lf 7449468971) (lf 1117012018962432152) (lf 10200743943) (lf 7449468971))) (node (node (lf 1677893651) (lf 1564735) (lf 136904835915945) (lf 139650460008506)) (node (lf 14832607389) (lf 40136872591368) (lf 1085497268139327664) (lf 14832607389)) (node (lf 26940786663461) (lf 941365585509941392) (lf 3277083) (lf 26940786663461)) (node (lf 97318524526761) (lf 121510263619740) (lf 11275477032) (lf 97318524526761)))) (node (node (node (lf 581639) (lf 409636) (lf 140202699579551) (lf 2031761)) (node (lf 118209782161559) (lf 140200551833775) (lf 1941613) (lf 16644751446)) (node (lf 2214846489) (lf 129207314784459) (lf 8523726942) (lf 2214846489)) (node (lf 102816082665643) (lf 120960776315028) (lf 3244363) (lf 102816082665643))) (node (node (lf 1679533) (lf 828762948696850582) (lf 7181492323) (lf 102265856147496)) (node (lf 119309428007063) (lf 46734412161093) (lf 131957302050988) (lf 17047683198)) (node (lf 3615787041520735256611) (lf 15906611405) (lf 3219847) (lf 3615787041520735256611)) (node (lf 11879686309) (lf 122060220711062) (lf 12214255621) (lf 11879686309))) (node (node (lf 1319057) (lf 105015911276715) (lf 56631426072614) (lf 128655075131446)) (node (lf 102265185861787) (lf 118211393167559) (lf 69826438291535) (lf 102265185861787)) (node (lf 56628540137507) (lf 14966972615) (lf 3293455) (lf 56628540137507)) (node (lf 11879702695) (lf 51683154083866) (lf 13422362631) (lf 11879702695))) (node (node (lf 46731190542357) (lf 8523341883) (lf 132506789159081) (lf 126457259802696)) (node (lf 4228128799) (lf 119310502125705) (lf 811059) (lf 4228128799)) (node (lf 101716705222823) (lf 5704933395) (lf 3162411) (lf 101716705222823)) (node (lf 797232803100295312) (lf 8523604059) (lf 12483436602) (lf 797232803100295312)))) (node (node (node (lf 79791760605864921497911300) (lf 294932) (lf 1144036915530023070) (lf 100065759117336)) (node (lf 117659959279767) (lf 4228259873) (lf 893035) (lf 131956025983066)) (node (lf 270365) (lf 15772377291) (lf 141304358756543) (lf 270365)) (node (lf 102266259734699) (lf 52232641470535) (lf 3211601) (lf 102266259734699))) (node (node (lf 1433745) (lf 136901614297257) (lf 1925347) (lf 119858042454056)) (node (lf 7969822186296669536392) (lf 11953868503918762827780) (lf 69826572574827) (lf 7969822186296669536392)) (node (lf 303139) (lf 6376005711) (lf 3326211) (lf 303139)) (node (lf 8707709976289488486564) (lf 136903762043081) (lf 14362001413) (lf 8707709976289488486564))) (node (node (lf 1812111379) (lf 855787295844221098) (lf 127558852821158) (lf 109963645616186)) (node (lf 10805813403) (lf 15503843527) (lf 62129856716849) (lf 10805813403)) (node (lf 100617059377319) (lf 5436465225) (lf 3227925) (lf 100617059377319)) (node (lf 12819226791) (lf 122610245001371) (lf 15435874311) (lf 12819226791))) (node (node (lf 117108525703317) (lf 8523341871) (lf 59930565173323) (lf 139651399532616)) (node (lf 6375858207) (lf 8560226109437932765320) (lf 1851570) (lf 6375858207)) (node (lf 8560081976655523119240) (lf 12470404365078758055954) (lf 3309867) (lf 8560081976655523119240)) (node (lf 450611) (lf 6376054815) (lf 14228267092) (lf 450611))))) (node (node (node (node (lf 73733) (lf 3691405347) (lf 69825364418639) (lf 15435874321)) (node (lf 47832447000599) (lf 69823216672799) (lf 130307900137643) (lf 131955623329876)) (node (lf 12819095707) (lf 50033081294923) (lf 140754200363224) (lf 12819095707)) (node (lf 32438747504683) (lf 46734747664404) (lf 3350935) (lf 32438747504683))) (node (node (lf 630829) (lf 34088551759894) (lf 6308888608) (lf 119856968712216)) (node (lf 13745371906056) (lf 1663173) (lf 7584194637) (lf 16644882534)) (node (lf 88521156264080) (lf 14027432139) (lf 141304358969585) (lf 88521156264080)) (node (lf 3020251173) (lf 47834259308566) (lf 3309935) (lf 3020251173))) (node (node (lf 113261375897744) (lf 136351858475160) (lf 6577225764) (lf 139649252048936)) (node (lf 50031738724379) (lf 56630687899719) (lf 69826572574799) (lf 50031738724379)) (node (lf 1376421) (lf 6375989319) (lf 3195149) (lf 1376421)) (node (lf 7449485359) (lf 136903762026649) (lf 2031621) (lf 7449485359))) (node (node (lf 3422773267) (lf 12685099180) (lf 132506789404873) (lf 128655343566906)) (node (lf 14832378013) (lf 44535120453701) (lf 141303419347177) (lf 14832378013)) (node (lf 126455515512999) (lf 7583965257) (lf 3162395) (lf 126455515512999)) (node (lf 7583703085) (lf 121510733455565) (lf 10200743953) (lf 7583703085)))) (node (node (node (lf 73735) (lf 12550856883) (lf 140202699612367) (lf 16107044881)) (node (lf 84023517438318590189256710) (lf 140200551866551) (lf 129758144315562) (lf 126458199326806)) (node (lf 14966841503) (lf 1486246156383649867) (lf 1153058409375531192) (lf 14966841503)) (node (lf 10994520702001000833058) (lf 119311307415701) (lf 3342663) (lf 10994520702001000833058))) (node (node (lf 1679505) (lf 105015642742935) (lf 843875) (lf 16644243480)) (node (lf 119307280507029) (lf 1859787) (lf 132507057873101) (lf 139653681234026)) (node (lf 6644080675) (lf 15906513101) (lf 3162371) (lf 6644080675)) (node (lf 11611234469) (lf 122060287959238) (lf 1187845) (lf 11611234469))) (node (node (lf 401425) (lf 32438948806682) (lf 56631493189671) (lf 117659958689846)) (node (lf 10404368998033204142098) (lf 12027736550504854511622) (lf 61030076833839) (lf 10404368998033204142098)) (node (lf 56628003282983) (lf 14966989007) (lf 3211535) (lf 56628003282983)) (node (lf 4228243495) (lf 1794139) (lf 11274616839) (lf 4228243495))) (node (node (lf 46730922074131) (lf 4228341815) (lf 128108608430249) (lf 116561655005256)) (node (lf 8117414157133615939732) (lf 43985364631560) (lf 1153054011597390000) (lf 8117414157133615939732)) (node (lf 26391030841380) (lf 1080978823360118928) (lf 3211559) (lf 26391030841380)) (node (lf 132503030849709) (lf 1826911) (lf 12214255633) (lf 132503030849709)))) (node (node (node (lf 1122313) (lf 409620) (lf 1144036915530088654) (lf 17046683665)) (node (lf 100066162573463) (lf 140200551833759) (lf 7584194667) (lf 139652339056726)) (node (lf 270367) (lf 14698537163) (lf 8523726910) (lf 270367)) (node (lf 129204361732267) (lf 118761551593620) (lf 3260747) (lf 129204361732267))) (node (node (lf 112161730035856) (lf 855785096552431766) (lf 6913024035) (lf 109962437656616)) (node (lf 6789122479188201341064) (lf 5167980613) (lf 130307833036972) (lf 6789122479188201341064)) (node (lf 1351717) (lf 1695823) (lf 3227907) (lf 1351717)) (node (lf 15906250925) (lf 119311441764553) (lf 12482723845) (lf 15906250925))) (node (node (lf 1450129) (lf 105015911276699) (lf 128108608643271) (lf 131953610063926)) (node (lf 119857371906203) (lf 127007486189767) (lf 69826438291503) (lf 119857371906203)) (node (lf 56628540203047) (lf 999913480378728646) (lf 3326223) (lf 56628540203047)) (node (lf 12819243183) (lf 50033282596890) (lf 14227767303) (lf 12819243183))) (node (node (lf 5704458261) (lf 4228309039) (lf 136904835670185) (lf 128656283091016)) (node (lf 2080595991) (lf 128106595147913) (lf 679987) (lf 2080595991)) (node (lf 128104447402121) (lf 6107619411) (lf 3195179) (lf 128104447402121)) (node (lf 1080961229026328720) (lf 6376087583) (lf 13422362641) (lf 1080961229026328720)))) (node (node (node (lf 110512261243017) (lf 1499191) (lf 1144036915261587614) (lf 102264782405656)) (node (lf 1253401) (lf 507952) (lf 7315742797) (lf 16644784218)) (node (lf 270361) (lf 5167996997) (lf 17181958366) (lf 270361)) (node (lf 128654538801323) (lf 52232641470487) (lf 3260753) (lf 128654538801323))) (node (node (lf 1695889) (lf 136901614297241) (lf 7315677253) (lf 126455112319016)) (node (lf 7969822190145161576584) (lf 14295834821) (lf 62129856929839) (lf 7969822190145161576584)) (node (lf 3020234789) (lf 7449747535) (lf 3350935) (lf 3020234789)) (node (lf 1433647) (lf 119311441666201) (lf 14630469637) (lf 1433647))) (node (node (lf 3422724115) (lf 855787295844221082) (lf 1044962122311188646) (lf 116560715481146)) (node (lf 10537361557) (lf 15503909063) (lf 62129789829200) (lf 10537361557)) (node (lf 127005338443943) (lf 62127843434569) (lf 3277077) (lf 127005338443943)) (node (lf 855780697969082534) (lf 122060556427466) (lf 15704342535) (lf 855780697969082534))) (node (node (lf 10470228117) (lf 8523341855) (lf 61030076801099) (lf 117661971955796)) (node (lf 10805829787) (lf 8560262138234951729288) (lf 141303956185305) (lf 10805829787)) (node (lf 8560118005452542083208) (lf 1744981) (lf 3178801) (lf 8560118005452542083208)) (node (lf 483379) (lf 8523604047) (lf 14362001425) (lf 483379))))) (node (node (node (node (lf 172037) (lf 3691405331) (lf 122610245099727) (lf 15436226662)) (node (lf 47832446984211) (lf 96114251522628260181950494) (lf 129207851638955) (lf 16644735060)) (node (lf 14966579355) (lf 58829979623499) (lf 140754200363192) (lf 14966579355)) (node (lf 58827831877675) (lf 46734747664404) (lf 3178821) (lf 58827831877675))) (node (node (lf 9887797121271134814212) (lf 101717107957927) (lf 6308888608) (lf 126454038577176)) (node (lf 17593863946248) (lf 1859781) (lf 7584194605) (lf 139653412798566)) (node (lf 2617548835) (lf 14832738507) (lf 17249059064) (lf 2617548835)) (node (lf 3288703013) (lf 51682885550102) (lf 3252619) (lf 3288703013))) (node (node (lf 1187857) (lf 1531963) (lf 59380205125668) (lf 102266795671606)) (node (lf 50031738740763) (lf 56630687948871) (lf 69826572574767) (lf 50031738740763)) (node (lf 1409189) (lf 7449731143) (lf 3244301) (lf 1409189)) (node (lf 3154468903) (lf 136903761928345) (lf 17046683653) (lf 3154468903))) (node (node (lf 5570256915) (lf 12685099164) (lf 132506789404841) (lf 131953878499386)) (node (lf 12684861589) (lf 44535120437257) (lf 1153054011597586640) (lf 12684861589)) (node (lf 126456052433063) (lf 101553901283135817486237712) (lf 3195163) (lf 126456052433063)) (node (lf 7583703081) (lf 121510733455517) (lf 10201735192) (lf 7583703081)))) (node (node (node (lf 188423) (lf 12483739827) (lf 140202699612319) (lf 16107315312)) (node (lf 100615985504407) (lf 140200551866543) (lf 1062978719843958954) (lf 128657222615126)) (node (lf 8191210140627843104918) (lf 14698520779) (lf 2089087) (lf 8191210140627843104918)) (node (lf 10994736874783114616866) (lf 120960776315076) (lf 3162443) (lf 10994736874783114616866))) (node (node (lf 1417373) (lf 855785096552530086) (lf 876643) (lf 139648178307096)) (node (lf 101715094462601) (lf 124258371551428) (lf 132507057873069) (lf 16644964464)) (node (lf 2886000675) (lf 14832738501) (lf 3187075) (lf 2886000675)) (node (lf 12684992683) (lf 122060287959190) (lf 10200743941) (lf 12684992683))) (node (node (lf 663569) (lf 105016045559987) (lf 60480052543558) (lf 119858981978166)) (node (lf 120409073885339) (lf 14430052551) (lf 69826438324303) (lf 120409073885339)) (node (lf 56628540153895) (lf 13893198023) (lf 3244303) (lf 56628540153895)) (node (lf 7449468967) (lf 52232909905995) (lf 12214255623) (lf 7449468967))) (node (node (lf 5704425491) (lf 4228341807) (lf 136905372803273) (lf 117661166649416)) (node (lf 2214846491) (lf 114912455614661) (lf 1153054011328954544) (lf 2214846491)) (node (lf 22542538801160) (lf 5839167571) (lf 3227943) (lf 22542538801160)) (node (lf 132503030849705) (lf 6376087639) (lf 12215001142) (lf 132503030849705)))) (node (node (node (lf 40134926082057) (lf 3355738132) (lf 1004422578034032798) (lf 17046839422)) (node (lf 117658348617879) (lf 860289795624386718) (lf 7584194667) (lf 126458467762266)) (node (lf 2214830105) (lf 15772278987) (lf 8523595838) (lf 2214830105)) (node (lf 129205167038635) (lf 120960574849172) (lf 3293515) (lf 129205167038635))) (node (node (lf 9961593105864873607174) (lf 855784546461073558) (lf 15772475619) (lf 116559507521576)) (node (lf 7969714099905612644488) (lf 5704851525) (lf 131957301805228) (lf 7969714099905612644488)) (node (lf 2751766563) (lf 5436465227) (lf 3260675) (lf 2751766563)) (node (lf 15906218149) (lf 136903762043093) (lf 13422362629) (lf 15906218149))) (node (node (lf 1712273) (lf 105015911211163) (lf 128108608643239) (lf 16644489270)) (node (lf 1286173) (lf 127008023060679) (lf 110620845065368920025317422) (lf 1286173)) (node (lf 88858040197222780681601030) (lf 1712209) (lf 3178773) (lf 88858040197222780681601030)) (node (lf 11745452199) (lf 122610379350219) (lf 14362001415) (lf 11745452199))) (node (node (lf 5704491029) (lf 4228309023) (lf 1080992019110232232) (lf 131954818023496)) (node (lf 6375596059) (lf 8560262142083443769540) (lf 6577340466) (lf 6375596059)) (node (lf 128104984289417) (lf 5839151123) (lf 3244331) (lf 128104984289417)) (node (lf 1080961229026295952) (lf 6376054863) (lf 13422960712) (lf 1080961229026295952)))) (node (node (node (lf 92369178460297) (lf 34088551858214) (lf 6376005665) (lf 109961363914776)) (node (lf 18143619768341) (lf 507936) (lf 7315742765) (lf 139652607492186)) (node (lf 88521357631641) (lf 5436448837) (lf 17181958334) (lf 88521357631641)) (node (lf 128655344124075) (lf 51682885648454) (lf 3342675) (lf 128655344124075))) (node (node (lf 1433759) (lf 136901614182553) (lf 7315431461) (lf 128654135607336)) (node (lf 7969822190145161560200) (lf 14295867589) (lf 69826572574823) (lf 7969822190145161560200)) (node (lf 3020234789) (lf 5302214727) (lf 3211529) (lf 3020234789)) (node (lf 3288719403) (lf 136903762043033) (lf 15435874309) (lf 3288719403))) (node (node (lf 5570207763) (lf 855787295844155546) (lf 127558852591782) (lf 117660227125306)) (node (lf 12684861595) (lf 127008023109831) (lf 62129789829168) (lf 12684861595)) (node (lf 127005875314855) (lf 7583965263) (lf 3211543) (lf 127005875314855)) (node (lf 1450033) (lf 122060556427418) (lf 16107044871) (lf 1450033))) (node (node (lf 14228357269) (lf 69823216705591) (lf 495455339820105802) (lf 119860995244116)) (node (lf 12819112095) (lf 8560262142083443769480) (lf 141303956185273) (lf 12819112095)) (node (lf 8560118009301034123400) (lf 46734814781461) (lf 3211569) (lf 8560118009301034123400)) (node (lf 417827) (lf 8523603999) (lf 14362484822) (lf 417827))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xec235ac15f08b9 0xa9424446b78126 0x153401b46b9854e 0x14c42d5854c8d77) (w 0x55435ec003006e 0xc5415746bf82a6 0x1b0e16b83ac8d83 0x1ad2362c27f0a29)) (q (w 0x10341ee46b589f2 0x152c2d485988d8f 0x14b42d485428d93 0x1b3600186cb804e) (w 0xc6c24746cf80ee 0x14b400146d18876 0x1b4e25c84508a5b 0x151601385330a89))) (q (q (w 0x50c36546d58a9a 0x14c400146cb8006 0x1b6621b84fa8daf 0x97236dc0850441) (w 0x1a410b46dd81d6 0xa4420985228dbf 0x22404386be8dc3 0x1b8e292851c810f)) (q (w 0x1b96217849b08fd 0x10bc373c4950901 0x163c2d485868dd3 0x6fe0df818c8b1f) (w 0x1b5a375c3b7075d 0xdc427b45338a66 0x1bb621684428daf 0x85a377c2b70889)))) (q (q (q (w 0x7f410946f183f6 0x15ac2d185788de7 0x162e2d3858a8af3 0xb1c1cf8349089d) (w 0x2400382168deb 0x15be2d3856e8def 0xeca37cc42d0889 0xb041d846fb8812)) (q (w 0x1bfe18d83e28dfb 0xeba380c40b0765 0xfcc28b470387da 0x1c1e1db85088e0b) (w 0xf8a384c3b70a15 0x1c36203870b8632 0x2c003836f0709 0xe7c1a38512870b))) (q (q (w 0x1c4625186ec8e1f 0x15342b3c5ab0acd 0x87a2a6c037019a 0x1c5613c871383f6) (w 0x1c5e00480070435 0x1c6628b83490a29 0x14122b2c5a90ac9 0xcf4289471b88de)) (q (w 0x1c76160844e867b 0x11238fc4630a09 0xb5c22c472183b6 0x1c96208851c8e47) (w 0x972393c3f90a2d 0x116a394c20d051a 0x12fc228472b82be 0x10b4229472d885a))))) (q (q (q (q (w 0x1cc6216844e8e5f 0x1cce00580090df1 0x144a39ac3fd0a31 0xfb4213473789a6) (w 0x1cee39985be8e73 0x1cf613581490469 0x155239fc365084d 0xe2229ec0370a7a)) (q (w 0xcf22aac00b000e 0xb14227433d8676 0x14a23a1c4330e83 0x118c39d474588e2) (w 0x1d2613c85168e8f 0x1d2239dc4690e75 0xefc285474b87f2 0x1d3e13c85148e9b))) (q (q (w 0x87a2e0c49b0b81 0xb0423047518292 0x1d561dc83b08ea7 0x13da3abc2d508b1) (w 0x1a221e7c47f079e 0x11623acc695076e 0xb7c22c475b85ba 0x1d7e0af817e8ebb)) (q (w 0x996133802f04c9 0x31406483070d99 0x61c0c583d307a2 0x1d8615b844084cf) (w 0xe7a3b1c0750429 0x14bc2964765858a 0x14be03a83828a5b 0x150c013476786de)))) (q (q (q (w 0x1d408e80a28a87 0x1da608e80a68147 0x8523b5c11d053d 0x7ec110476d80e2) (w 0x1dc613b80890edf 0xa823b9c36509b9 0x12d42754775834e 0x1de604283a48eef)) (q (w 0x88a3bdc2c10749 0x1b5401b477d83f6 0x1ce639c85228dab 0x14c23bfc11d0541) (w 0x14c6001856d0b56 0x1e0621784950881 0x11023c1c1410bd5 0x1276217849d0572))) (q (q (w 0x114a3c2c3730d99 0x9b41104787829e 0x11023c5c0850f13 0x5ac14e478d856a) (w 0x1e4626484508f1f 0x6023c9c2c508a5 0x1e5602a80510476 0x181a3cbc36509c5)) (q (w 0x11c4235860f0da6 0x1440bc81810292 0x1b5c301479980aa 0xedc2fd85210812) (w 0x9ac13c85ff0c2e 0x7ec111821f010a 0x5ec2f785e70292 0x5042f5823b047e)))))) (q (q (q (q (q (w 0x4d4217805500a2 0x184c30585030a02 0x180c3cc87828c07 0x182c21781350c26) (w 0x1e0e1fc85128c07 0x132422747998976 0x1e76139876a8f37 0x182a382c2730e09)) (q (w 0x10bc221479f8936 0x10bc30184428f43 0xdbc1c146038c16 0x1e7e3cf86028f47) (w 0x110a3d2c23b0465 0x12ec28947a78936 0x14411d875e8f53 0xfbc21047ab80aa))) (q (q (w 0xe023d7c3650f5b 0xac3bb47b186de 0x1dde02b8055005a 0x137a3d9c2b70701) (w 0x2141d147b583ce 0x1ee608e84228f6f 0x1be20b8c1e702e1 0xdbc3b246f98282)) (q (w 0x1ef60fd84f68f77 0x1efe216815308a1 0x1f06016802907d5 0x12223e1c0930179) (w 0x50410947c5886e 0x1f2611e85e68f8f 0x11423e5c3650841 0x1f3e21687cd829e)))) (q (q (q (w 0x142a3e8c075042d 0x124c22047d38776 0x1f5e0a086ec8fab 0x1d523ecc2b10729) (w 0x10241f447558126 0x1f623edc029005a 0x7ec10947d980d2 0x1bf604086fc8fbb)) (q (w 0x24c3efc23d0179 0x14123f0c05300a2 0xf6412e47e38a52 0x9cc2f9820d0836) (w 0xa4134851704d6 0xfb401e80390056 0x179a3f2c7db0c2e 0x1d2430b47e78f72))) (q (q (w 0x128c30747e98bde 0x1f6c1f687e88fd7 0x1f1c2f547db8fca 0xe405580948fcb) (w 0xf401c841c8fd3 0xf143f3403d8fb6 0x124c3eb47e78a0a 0x181c2f584ed0fdb)) (q (w 0x184c3f3846308e2 0x1f041f6805700aa 0x1f9c29286128fcf 0xa41f447e7807a) (w 0x130404347ef805a 0x10b41d38453089e 0x11d430385f7058a 0x17242d6804708d6))))) (q (q (q (q (w 0xe9a3f2c1fb0fca 0x1fce16087f18102 0x179c1e082ff016e 0xd9408e80690bee) (w 0x1f942108423042a 0x15c029805103f6 0x183c3ed85ff07da 0x1f6e3e086130fce)) (q (w 0x2fc3f2c0690429 0x17dc2f383c1047a 0x10842118365023a 0xfb40fe805300a2) (w 0x184c3e087e70c1e 0xfa23f3c7db0bde 0x1f9c2f9872907b2 0xb4015802904d2))) (q (q (w 0xf63ed85ef007a 0x11023edc4a30881 0x1fd61ca87e78562 0x17da3fbc03d0a45) (w 0xd9415887f985f2 0x180c26e84410582 0x125c02b8051089e 0x10e4303860b0972)) (q (w 0x180e307843b0856 0xf430186e30c25 0xe541e286128c07 0x85408e80690bce) (w 0x9541f182a5053e 0xfac30184fb03f2 0x9ac01e802d0052 0xb401483e90fee)))) (q (q (q (w 0x1fee1f787b88c07 0xd943fec11d0851 0x153e2a780368fff 0x20061108087043d) (w 0x1452401c2c50e61 0xb041cf480584e6 0x202625f860e900f 0x79c2f3823f0bd5)) (q (w 0x202e14f829d023a 0x13ea406c7d70bd5 0xaf4180420f841e 0xba2407c05700a2) (w 0xe22408c365056e 0x128c3b04813856e 0xeca40bc42d102b 0xa40694819812a))) (q (q (w 0x121c131481b8072 0x207625184dc890f 0x1b0a40fc31b0911 0xac437c4821876a) (w 0xa8c1ca4823872a 0xedc1d687e100fa 0xf4014802d07d6 0x142a412c5ff0c26)) (q (w 0xaac27d48278482 0x20a601e85ff075a 0x185c415c2790edd 0xaa41f182550fee) (w 0x17fc1d78081075a 0x1fde3f785ef007a 0x17cc416c26d0edd 0xebc04088290fee))))))) (q (q (q (q (q (q (w 0x20942f785ff007a 0xb41db83ea8fef 0x1fdc30985ff0052 0x20960bf85ea8fef) (w 0x1e6630787990c2d 0x179c414c1e70efd 0x17bc3d5823d0bd6 0x180c2f9880b04da)) (q (w 0x183c3fb850b0f32 0x13ea301c60b0f3e 0x1ddc3014799841a 0x10bc0a084428c07) (w 0x17ac3078777892a 0x182c301846b08c6 0x206c12c84908c07 0x13ec21b831b07c6))) (q (q (w 0x180c21b87ef007a 0x12fc28e86168c07 0xe9405084289017 0xd941e285e705da) (w 0xf042fb87f7058a 0x28630186070f82 0x114c00b81491049 0x14428084fd05da)) (q (w 0x202c227481b80aa 0xb1405084f11036 0xf042f385f706ca 0x180c303803d078a) (w 0x1fe2050c7c10fee 0x15c02882c1058a 0x180c39886068ff3 0x1cc43f387f88e63)))) (q (q (q (w 0x181c050842d0946 0x138a050c7f70c06 0x10ec40f44e383ce 0x12e430584b70e63) (w 0xac01684d90142 0xb63f786030c0e 0x17ac21d87ed103d 0x185c264860b08e2)) (q (w 0x1f2411a40a18dc6 0x5242f7826b023a 0x1d2c39384230102 0x17dc16283a708a6) (w 0x181c21680a1101e 0x286371861707f2 0x113a3e4c46f101d 0x1f242fb82c50142))) (q (q (w 0x1fdc01e8607085a 0x183c3f787c10c06 0xfe43dc40a1805a 0xf142f386e30c2e) (w 0x1f043fb803d0142 0x1e8a016c02d0c1e 0x168c2b140a1813e 0x180e01b808b0aa2)) (q (w 0x19c23e0c52b0a39 0x152a3f3c69d0782 0x10bc350454b8b52 0x4241d947ef885a) (w 0xa5420985208fef 0x202e1db83928ff3 0x203e0fe81fb0c8d 0x1eca40dc3bb0e35))))) (q (q (q (q (w 0xa3c28f482586e2 0x20c61728420905f 0x20ce101826d043d 0xdaa41ac42d0ec1) (w 0x125c26e4837865a 0x20ee1b284b91073 0xa6241ec5250a09 0x4041d7483f821a)) (q (w 0xec2420c0e30242 0x210405e884385ea 0x1baa420c23d0126 0x92a422c109021a) (w 0x8ba423c20304fe 0xcc259484982be 0x10b422844b18962 0x212e1ba867e8967))) (q (q (w 0x5e2426c4a309bd 0x148a427c1df0292 0x125c34148518812 0x215616783b090a7) (w 0x1b261b386c9006d 0x143242bc4c90a25 0x2f242cc4750776 0x1fa42dc01d078e)) (q (w 0xf1c286485d81ba 0x214111485f88ea 0xdd41cf486183f6 0x21961ff851690c7) (w 0x73c10f4867850a 0xd5c213486983a2 0x21b61f6852090d7 0xd22a5c54b006d)))) (q (q (q (w 0x972256c4ad095e 0x7405f486f820e 0x21ce18c87c490e3 0xfac43ac03304d1) (w 0x834424487781d6 0x13d43bd845e90f3 0x1dee11282210292 0x7d2090c0530241)) (q (w 0x68c0df41f580aa 0x49602981248347 0x7da091c0530245 0x1540f941bf80aa) (w 0x7de02b836c83e7 0x1eaa1b5c05706d5 0xefc3f0436d88d6 0x1f8602b88368f57))) (q (q (w 0x6a0d6c1ad028d 0x13c1b3401b800a 0x16002801886cf 0xb2a00cc00b0575) (w 0x4c16642bb8026 0xb2600982c88597 0x5620abc01102ad 0x3c04541598022)) (q (w 0x1e600380788117 0x12420f4c04d03d1 0x3c04642cd886e 0x20de11f885a811b) (w 0x1d0a42dc23f10bd 0xf043e4485f8972 0x1afe00886be8f93 0x110a043c00f010d)))))) (q (q (q (q (q (w 0x14d4001487b8946 0x14de29b80028a6b 0xa29cc5390005 0x151c01340038a76) (w 0x9e2a480268a77 0xda2a3c551006d 0x167c1bd40378aa6 0x15262d4857286f7)) (q (w 0x15d22a8c5ab0ab1 0x16ac2c845538b56 0x15062d385408ab3 0x15822adc5a70ab5) (w 0x169c29a45618b4e 0x15ce2d185948a6b 0x14da2bac5a30b39 0x168c2a345378b46))) (q (q (w 0x16462d085968a8f 0xda29cc5a10a71 0x161400140378b42 0x9e2c280268007) (w 0x1200dc00d0035 0x12400d4005801a 0x1602480048037 0x1bb22c2c4390eb5)) (q (w 0x53c10f413f827e 0x12422cac20304da 0xaba0d8c4890362 0x9b414e45978636) (w 0x167e0fe87c68b3b 0xf042d0c4690a15 0xf9c0d880348b47 0x6c425b45a787ae)))) (q (q (q (w 0xa9415f85a98912 0xf41f285a68b57 0xe54074838e807b 0x3a41f4838e81d3) (w 0x1894042864e8b4f 0x8e028802290fb 0x25a43fc43908b1 0x10ec27d48818216)) (q (w 0x221627284889107 0x105620c80410829 0x145a20cc03f0839 0x126c354488784fe) (w 0x10bc22048898946 0x22363a486469117 0x1fbc447c49b0881 0x224e08380d29123))) (q (q (w 0x194a44ac4b908fd 0x1ab244bc6550f52 0x9cc28b48998936 0x1e42446c88d1137) (w 0x47421247918866 0x189c41d861e913b 0x6c40cd489f8c56 0x10c1a888a18922)) (q (w 0x229625684889147 0xe9a453c49b0ca5 0x9b412548a9810a 0xd8c1af86d49157) (w 0xd341a982fe915b 0x10442098044915f 0x22ce15183b09163 0x65424648b5872a))))) (q (q (q (q (w 0x22e6101821e916f 0x22ee34a83ef0d3d 0x22ec1f983f90d15 0x22f61ba83a29177) (w 0x22fe33f83ef0cf9 0x1a02460c42d0d19 0xae41c048c3885a 0xaec001858c918b)) (q (w 0x231e009833f0577 0x1e8c15b806f0575 0x10c421680130702 0x23262b0854e8577) (w 0x232e2168431118d 0x109a133c2670901 0x1412466c04f0096 0x23461e088cf88d2))) (q (q (w 0x1b32469c26d0cb1 0x8f428448d58192 0x141a46cc3c511af 0x14dc2ae48db88c6) (w 0x13e4118455d80f2 0xa0c14086d491bb 0x23860f3879691bf 0x15a2471c27f0441)) (q (w 0x239606680790ab6 0x1b52473c1e70539 0xd9433a48e986b6 0x31c35e48eb8d52) (w 0x4f410948ed86f2 0x23c6049823091df 0x1082479c3610841 0x52c35e48f586ae)))) (q (q (q (w 0x24c1d748f7829a 0x1da247dc3b911f3 0x176c36a4769802e 0xedc28248fd8c0a) (w 0xbb42c582ca91ff 0x14d2165c0170a9e 0x204375458b86f2 0x1f2c31a490187da)) (q (w 0x24161b9852c9207 0x1532477c1fd11dd 0x504224454d8396 0x12941b184dc920f) (w 0x85406c824a9213 0x243603b82149217 0x46c211490f83fa 0x244e1b784f69223))) (q (q (w 0xe8a48ac115053d 0xf1c467491786de 0x246e1b184249233 0x112248ec3bb119d) (w 0x1eac2ff491f856e 0x10823d5c5ef0bce 0x23240464921867a 0x5b2464c22110d2)) (q (w 0x1aaa0e2c1c5039e 0xefc46b4923885e 0x249e1b78694924b 0x88428b80810e05) (w 0x24a61b985328e07 0x10c4299492b8a5e 0x24be2328722925b 0x2482175c2b705d5)))))))) (q (q (q (q (q (q (q (w 0x1014387492187fa 0xf1c234850c880b 0xdcc03783828e1f 0x24ce1df88f89263) (w 0xe8a49ac59f0c89 0x1b3249bc37700c2 0x24cc33e4939826e 0x116a49dc64b0c42)) (q (w 0xf14311493d89f2 0x23ec349493f876e 0x109a4a0c3ed07f2 0x1324352494386b6) (w 0x1641bb83a2928b 0x25261df8702928f 0x18b2485c1fd1215 0x15324a0c6571282))) (q (q (w 0x92c124851500b6 0x7f41ff83fd042a 0x145c48585cd0bd2 0x252e1e285089217) (w 0xf34139859f1215 0x3ec1fb86ba9217 0xd6c16182ec929b 0x242e48589348587)) (q (w 0x253e07a80610199 0x242c2cf87050c75 0xc941b5490b926a 0x238e10188e2926b) (w 0x1aea4a8c4ab027d 0x10a2140c2830502 0x1db24a9c04f0096 0x3dc2a6495583fa)))) (q (q (q (w 0x854125824900de 0x37403e454d83fa 0x5be0a0816e92af 0xf824acc16108c1) (w 0x255c1f0495b820e 0x1d4e0a4875292bb 0xf724afc0c507a5 0x224c1f0495b92b6)) (q (w 0x258621684f69127 0x13dc215880708b9 0x1b0e1dd86c292c7 0x1f7e04983bf0fbd) (w 0x1c8a2d0c3c70b41 0xdbc1cf496588d2 0x25a6071812092cf 0x18d2456c04f1159))) (q (q (w 0x1fc4118496b86ca 0x1b7e09a86de8fe3 0x2324b6c42d0d4d 0xc8426e496f80b2) (w 0x9bc36a432186c6 0x25ce08e807892e3 0xf7c4bac957072d 0x25e60a788b892ef)) (q (w 0x142a050c0a1122d 0x13c41cf497b88c6 0x12ec28a497d889e 0x4c00783a492ff) (w 0x260e21784f69303 0x13823c0c2b70f01 0xbaa026c04f009a 0xdbc31b44e1802e))))) (q (q (q (q (w 0x253e2b2894e930b 0x69609481a5031d 0x22824c3c2b1071d 0x10cc36948a189f2) (w 0x262600e82fc8da7 0x110c25484ab0d99 0x1c403584f303fe 0x8524c5c21b0426)) (q (w 0x5f24c6c06b0402 0x88a4c7c15f0476 0x2524c8c221039a 0x73439649938206) (w 0x137417284408e5b 0x265625f842d0946 0x16341a283f90591 0x1cb407d804d0a7a))) (q (q (w 0xd144ca80130a2a 0x12fc22784bf0a26 0x10dc22c404d885a 0x14f609d86ca8593) (w 0x163621881ff09ed 0x96a365c31d0031 0x13cc109472d851a 0x11024cbc443132b)) (q (w 0x5044cb4987930e 0x71c097818c9333 0x9740d78262825f 0x266e042862e838f) (w 0xf824cec3f71151 0xdc4297499f819e 0x268e16386bc9343 0x12d24d2c46f0601)))) (q (q (q (w 0x1e8225ac031005e 0x40409047a18286 0x26a61a883e0934f 0x48407e89a707bd) (w 0x26ae1b787b681fb 0x26b6148840f0a45 0x26be03b82b90d99 0x23da4d8c4750a15)) (q (w 0x16724d9c4530106 0x7e410a49b583ce 0x26e603a8812936f 0x14224ddc4a30fad) (w 0x50410b49bd847e 0x2706218852c937f 0x270e086810704bd 0x122a4e2c279043d))) (q (q (w 0x21a426f49c78332 0x46c14f486983c2 0x1cd626287349393 0x2452141c28310c9) (w 0xfb4291486584e2 0xe8a4e5c26b122b 0x30412e40898112 0xfcc28b83d304d6)) (q (w 0x273e02d80ca939b 0xa1411080f90a2d 0xa160b1846081f3 0x9024e8c075137d) (w 0xfdc4a149d388e2 0x275e1f787b693ab 0xa7a4ecc46b0a15 0x4f449c49db84da)))))) (q (q (q (q (q (w 0x277e0ce826093bb 0x148a4f0c1990921 0xd1422749e384d6 0x279e0cc826293cb) (w 0x1dba4f4c46708b5 0x57422f49eb8102 0x27be093821293db 0x1d424f8c1fb0f8d)) (q (w 0xe0a3a8c27903f6 0x149429049f386e2 0x149438f49f587da 0x10a419d836693ef) (w 0x27ee0e0829c93f3 0x27ea098c13113dd 0x76c0b249ef839a 0x27f6146852293f7))) (q (q (w 0xeca4ffc1d503e9 0x10342914a01845a 0x263e235898e9407 0xe8a502c3190911) (w 0x14ba503c37507de 0x1daa504c76309ea 0xadc3d84a0b84d6 0x283e0a4817c941b)) (q (w 0x1bba508c4c90a29 0x26fe0a089bf09e6 0x1382509c28d10a1 0x102c1d744e1858a) (w 0xdd41f7839e942b 0x1caa50cc2c5142f 0x40c04b4a1b88ce 0x287e21b89c6943b)))) (q (q (q (w 0x85a4dfc075137d 0x1142510c13b03fe 0x15120e2c14d038a 0x23dc35d816d0352) (w 0x1bb409f89388353 0xe941a283a2827f 0x4fc0e281a8874b 0x14f209fc42d13ba)) (q (w 0xfe421041a98572 0x24e621b8460838b 0xe3c1cb83c300f9 0x2896073807c9447) (w 0x97a513c4b90ee5 0x6a514c0eb01c2 0x2884054892b0a7e 0x16b400dc075023a))) (q (q (w 0x79436a40a98b92 0x1a344bc865e8a7f 0x25e60fd89609257 0x15aa510c5e70089) (w 0xf7a2b9c30d0ae6 0x2422449a99352 0x12a43c6400b8016 0x1e360ae845a8893)) (q (w 0x26542224a2b88ce 0xccc0758034932b 0x28be1db838e945b 0x134c27883771365) (w 0x26ce4be839f074e 0x8c2518c28f0a45 0x141a4fdc23313f6 0x28d62388a338476))))) (q (q (q (q (w 0x28de15582a90911 0x2f210bc4f3042d 0x14401c8a398136 0xa9c1c74a3b80a6) (w 0x124c2764a3d8bf6 0x181a51fc05700aa 0xbe423a8455101a 0xa9c02b80510602)) (q (w 0x10ac3b042f98946 0xbe625182f90bee 0x1d8424d843b0c15 0xbe430789a50bee) (w 0x10ac02b8051054e 0x1e7a17cc02d147a 0xd9a17cc2f90876 0xbe430944558b36))) (q (q (w 0x182e089842285f3 0xf723cfc1e70541 0xd2426e480d8636 0x78429f433b8676) (w 0x28f611e850a8a7f 0x144014807f017d 0xacc1c0402980a6 0x290617c84fa8567)) (q (w 0x1e62521c1fb0429 0x59c0bc4a4585f2 0x1fa4285814708d6 0xedc40582a30762) (w 0x14401d802b145e 0x17fa015c02d00aa 0xae2f7802b0e96 0x181c160846b08b1)))) (q (q (q (w 0xfe417c8765073e 0x8fc51d83c70bee 0xac2fd85ff06de 0x1fa43db85e68fd3) (w 0x17bc2ff83f906de 0x2a23f4c02b0bf6 0xb0440c40a982d2 0x2a41b282b705d2)) (q (w 0x1d241f6809d0072 0x1fa401585fb0bde 0x8fc1df80288153 0xac3f480a90bce) (w 0x1f442f3402b8c26 0x5ec0bf8135047e 0x1440fd87130292 0x8fc0bf40a980aa))) (q (q (w 0x1c4c36d81490bce 0x1f4602a805103f6 0x17fc0bd86df1015 0x2a43e881490bf6) (w 0x15402881fb0e26 0xfcc3a440a9805a 0x11c413c80a88dbf 0x17bc015860f0c26)) (q (w 0xac4f885ea8057 0x242c2f9402b8bde 0x291401540a9841a 0x17be28a82730be6) (w 0x17ce106879d0be5 0x145a3e8c0a91481 0x20661ff87e984fa 0x20224a1c3fd1285))))))) (q (q (q (q (q (q (w 0xe9a404c6070f92 0x2f42fb8081058a 0x14c02883c50f92 0x269415182fe80a7) (w 0x1eec2fb83c708de 0x12fc30780530bf6 0xfe42f7805700a2 0x1460158613047a)) (q (w 0x25ea029c3f912cd 0xdb43e847c9878a 0x184c02886070fa3 0x17ea028c50f0056) (w 0x269602885e70ece 0x143c4d287d11011 0x1f4630985ef0056 0x8c2404c11d0e7d))) (q (q (w 0x25c1c782990a02 0x13bc22c82a30f32 0x15401d803908c6 0xe601682f900ae) (w 0xe430382c51365 0x17ac05488090c1e 0x143c2e480470b5a 0x179c1fc83990056)) (q (w 0x184c3e885f700a2 0x4d424984428073 0x183c238879509d6 0xdb430384bf085a) (w 0x17bc015805700aa 0xb04029403b8c26 0x1384303846308b2 0xe440485fb0c1e)))) (q (q (q (w 0x1f442fb803b0bd6 0xbe41fc80510bce 0x17cc52040398c26 0xac10e80390f56) (w 0x7ec36d402b8c26 0x14540e684b28073 0x14c40ab403b89aa 0x1461b28838808f)) (q (w 0x14e21881270885 0xa7c15081c303d1 0x15e48a842280ab 0x47414f80a984d6) (w 0xdb6015861705f3 0x183a270c2c71339 0x1faa298c4a3147e 0x184c01586170a4a))) (q (q (w 0x28342fb402b8a62 0xefc1e385fb0bfe 0x184c1b685e7078a 0x16b64cc85ea8a63) (w 0xdb42f38029047e 0xa630985310056 0x261a2e4c1fb0fc9 0x142c2358607085a)) (q (w 0xb41b685e7047e 0x184c01485310056 0x1cda014c02b0b5a 0xa34117402b87fa) (w 0x140c05b402d841a 0x14c61f9842086db 0xe7a2d6c27f1171 0xa439045e787ee))))) (q (q (q (q (w 0x190c0af86a48bd7 0x17ce01480448bdf 0x1ecc32445f78eae 0x17fe0eb819a8bf7) (w 0x1e6a303c20d0e59 0x16fc47e460f8866 0x16ae15385aa8c27 0x23da30bc1fd0ec5)) (q (w 0x143c48547218022 0x1d5e00989a28e5b 0x27720d4c0090351 0x127c3d040098012) (w 0x1e5623c8890893f 0x189a15dc36f0575 0x266431e479b8ec6 0x1eae3b186228f43))) (q (q (w 0x18e23e8c7630c35 0x18623f5c6911376 0x7540bf48398ec6 0x124c24488889123) (w 0x23f63ab839e91ef 0x9a24cec2930a3d 0x7405d49a381ce 0x48e090812301c6)) (q (w 0xfaa4d2c15b045d 0xf8c1ee80e1065e 0xc940fb4a3b854a 0xcac1f54a3f8696) (w 0x28fc1f183dd01c2 0x1b3e09d86ce947f 0x189a520c8350ced 0x10b42204a459412)))) (q (q (q (w 0x29265228680948f 0x199a525c26d0ed5 0xbc1f54a4d8946 0xf7407080d2949f) (w 0x5043194a5187c6 0x18cc4dd866294a7 0x80c27b4a558cce 0x2966162860e94af)) (q (w 0x108a52dc4c90f9d 0x6ac0f94a5d8142 0x1f6c27887b28357 0x201c22c4a5f856e) (w 0x29861a58934900f 0x13ba438c23f10e1 0x3dc4e748f591ea 0x21a207bc3d507a2))) (q (q (w 0xf562a1854b03f6 0x34a4e7c2d30759 0x11ac22d4a638206 0x66e0ec819a94cb) (w 0x1232533c5510abd 0x434437419b8336 0x298e0708a6290df 0xeb41d983bd0129)) (q (w 0xbdc1e3801e94d3 0x29ae014846905f6 0x22c2536c2790d61 0x126c41a48b18052) (w 0x1034207804494df 0x8e447840458052 0x1e9e21787a694e3 0x30e29d80c30a9d)))))) (q (q (q (q (q (w 0xd229dc3b90729 0x29ce01483e707ca 0x117a3e1c2390f85 0xa401a4a7585aa) (w 0x860148020806b 0x12b200fc029003d 0xa442044ad8052 0x229601488a49083)) (q (w 0x1202014c0291459 0x1b52516c42f0936 0xa4c2914307860e 0xf04237883c8dab) (w 0xf0411d850a94ef 0xedc1d64a7988ea 0x8f411d801e94f7 0x33c189803494fb))) (q (q (w 0x8ca53fc3df07ba 0x7bc2754a8182be 0x2a1645883b29507 0x2a1e0b08293045d) (w 0x7d2544c46d08bd 0x2a2e0bf817d0366 0x13bc27381b503e5 0x2a360ea84ec836b)) (q (w 0x10e4547c2dd08c1 0x2a4e04782349523 0x2a1254ac3530a45 0x1ad216cc5f305b2) (w 0xe3a542c46d05a2 0x8d2056c397015a 0x2a664588a9782b6 0x2a6e04988fb0472)))) (q (q (q (w 0x2a761ca80e900f9 0x2a7e14982950be5 0x2a421dac3b5139d 0x6bc0ce49cf82c2) (w 0x41c106826310de 0x2a460ed8162835f 0x2352544c2d71511 0x2442f948d5818a)) (q (w 0x2a861d683af05be 0x13da551c4370e45 0xdc43454aa58416 0xf82553c7b10702) (w 0x1b3c1c44aa9854a 0x1142367c6ef1262 0x26a0a6c14d099a 0xc4c4524aab8206))) (q (q (w 0xccc2444aad806a 0x2ac625c884c955f 0x1942559c40d0a39 0x192432a86531076) (w 0x2ade15283dc956b 0x1a2255cc3f90d25 0x19da55dc6950f62 0x1a4255ec6a3058a)) (q (w 0x1a3255fc6b107f2 0x1e543554ac187f2 0x25164a286aa9587 0x11143ca81410c7d) (w 0xdbc32e4ac58fde 0x10cc3404ac78cbe 0xdbc3484ac98d06 0x1dac3154acb8d0a))))) (q (q (q (q (w 0x2b3e3b58626959b 0x1fa568c43308a1 0x1fe05d80bd01c6 0x92a569c8e70c79) (w 0x1e4c33d4ad583fa 0x34a3c9c6950d4e 0x1343334ad781ba 0x2b6e335866315b3)) (q (w 0x79c5584add9216 0x1a9c35686b11563 0x12fc5604adf8c8a 0x2b8628b8515157e) (w 0x2b8e086810507bd 0x191435388990fad 0x2b9e02686ae95cb 0x19ec35388991069))) (q (q (w 0x1e043584ae98d12 0x2bae34486ad0cf6 0x1b4a576c90b0cb9 0x11ac1424aef829e) (w 0x2bce0a281ba95e3 0x110257ac9990c65 0x17ca57bc8890fde 0x10bc4474af9880e)) (q (w 0x2bee0218296911f 0x18e257ecad50cd1 0x264a495c64d1256 0x2bfe1d983ad077e) (w 0x19ec358883b0d4d 0x2b9c3524b018d5a 0x4140694ae78d66 0x2c161f18b0381c2)))) (q (q (q (w 0x14543594b07854a 0x2c2e485866a9613 0x17ca586c31b1609 0x2c3e58688a3021a) (w 0x93e129824f0375 0x2c4632984970ca9 0x13ea589c4090759 0x93e14781bf049e)) (q (w 0x1ac258ac3f90d1d 0x65c2474b178fb6 0xa3c20685f2891f 0xa2410689de9633) (w 0x2be657c8a7a93bf 0x2c6e35184c90d51 0x2c6c25f84bb0d41 0x2c7613986649637))) (q (q (w 0x19a458fc59f0c85 0x2c8e0838ad69643 0x1c9a592c1410c61 0xf8258ec68f163a) (w 0x191a593c3dd1646 0x14ac28f4b2984f2 0x2aa459183929657 0x1343404b23956e)) (q (w 0x13432a4b2d8d0a 0x2cc60ca848a965f 0x19424b6c96d162d 0x199a58bc663110e) (w 0x2c5c25f8655110e 0x2cd610186569667 0x195259bc26d0c95 0x165432b4b3984da))))))))) (q (q (q (q (q (q (q (q (w 0x1d943364b3b8d4a 0x194259ec6810cfa 0x24aa59fc6490eca 0x24ae32f864d04da) (w 0x93412581c9031d 0x2d0e3cf863c9683 0x2d1631088290c6d 0x2d1e34687b70c4d)) (q (w 0x1a22599cb330a25 0x2ae43594927924e 0x2d2613986629573 0x199a469c8d30cd5) (w 0x1e743144b4b8e5a 0x23c2f94b4d8cca 0xf844ad80d2969f 0x2d4e3d8865e96a3))) (q (q (w 0x26ec31b4b558cba 0x197c42f866496af 0x2d6632d86630cce 0x19025adc5250a3d) (w 0x167c31e4b5d8b3e 0x1954473863096bf 0x2d8e4dd864496c3 0x1f3a5b2c161045d)) (q (w 0x2c9c1c947cf897e 0x1066021841896cf 0x2da63198a4d1331 0x192a5b5c2790cad) (w 0x1a0431b868314b6 0x2db608e862694b7 0x19525b7c2790ca1 0x1ddc3184a6d94da)))) (q (q (q (w 0xd4c2304b718caa 0x2dd613c865296e7 0x18fa5bbcb1b0a25 0x121a5bcc63d0992) (w 0x20ba243c4f907b6 0x26ac3154b7b8a4a 0x2df634886850caa 0x2dca5bfc7490ca5)) (q (w 0x223c3554b8182c6 0xa9415384890562 0x19e453786a4911f 0x2e160ad81dc9707) (w 0x145c5bf87a914d9 0x6ee0e981ba970f 0x28e34180a30c51 0x11825c4c1410c6d))) (q (q (w 0x2e360ce8b8b83ae 0x2e3e28984c916fd 0x2b1623184711589 0x10345c8cb7b0be5) (w 0x12241588ac49727 0x2b1615282a7111e 0x18a2449c0311125 0x19d431f8683137e)) (q (w 0x222c483863e937f 0x2bda483c2b11112 0x223c158890708d6 0xa9456282a70912) (w 0x101c20585f2911f 0x2b1624d8998920f 0x1a9257bc6ab0c86 0x6ea5cac6ab10ae))))) (q (q (q (q (w 0x2db421141bb83ae 0x19cc2ca864896db 0x1a0a5cbc65b0c6a 0x199a5ccc6370eee) (w 0x1b425cdc6410b3e 0xd943364b9d832e 0x19340a78ad0973f 0x2b4631c868d0d1e)) (q (w 0x5925d0c27311a5 0x1be432141bb8376 0x3441f146f98d4a 0x183c3554ba38be6) (w 0xcc5274ba58d4a 0x2e9e18a85f2949f 0x4dc0ff814b0265 0x2ea60e38a728297))) (q (q (w 0xf74067830f0069 0xb3c157430f87be 0x2b045088b149757 0xc541f14b158a2e) (w 0x29cc1ef4bad84aa 0x2dae5b586b2975f 0x2dba5d8ca731351 0x145c2898a6d097e)) (q (w 0x2ed60608afc9767 0x922140c5590501 0x29cc4ba4bb783fa 0xc1bd4975975e) (w 0x3d403086be86f7 0x2ee61018ad50f12 0x2eee35488eb09b9 0x2ef633184c90cc9)))) (q (q (q (w 0x11025dfc3410615 0x10925e0c2b90952 0x1f544474bc38236 0x78c14e47d58562) (w 0x4c008845283c7 0x2f1e16783ac978b 0x10a22cbc43b0b2d 0xce42274bc986ce)) (q (w 0x10ec18d8baa9797 0x29fe5398a7e9757 0x1aec1b381150849 0x2f3e3eb86a4979b) (w 0x2f4632186ab0936 0x166c5e64bd38e62 0x124c5e78642979b 0x271c5d14bcf97a6))) (q (q (w 0x2f4e21d831b140a 0x2f5621d831b0361 0x1e125ebc1fb0e05 0x1e161c4838100ee) (w 0x2f0441a84ab0d9d 0x2f6e15b842d17b3 0x1a9430885e10b8a 0x1a1c5e784730cf2)) (q (w 0x152c26a8b0897bb 0x2f4a46fc54311be 0x2c261f68a7f095e 0xdc10c857b0349) (w 0x211c5db84d501b2 0x9fe0fe827f0d8a 0x237c13f876d1281 0x1a9430885e10b8a)))))) (q (q (q (q (q (w 0xff40d081fd08f2 0x11cc33c844907fe 0x19a4352842d179e 0x9fc539880c84ff) (w 0x9fe1f68bdd1612 0xdc2bd812f1459 0x14541a281cd01f6 0x17841238ba50f22)) (q (w 0x127c35284c90c22 0xa04185412f8d56 0x2e9423f8515068a 0x4bc3348ac3056a) (w 0x9fc355849b0992 0x18443528679085a 0x2f3c23983cd0bc2 0x73609d8b40825f))) (q (q (w 0x19e441a84930e61 0x56c2f9427f8d0e 0x11cc13f86a48503 0xb14454427f979e) (w 0x17f416282ec868b 0x267a024c04f0092 0x12bc256831b14e6 0x9fe13f804f8e62)) (q (w 0x9fc334812f1135 0x19ba097c12f172a 0x12b445b427f87f2 0x1e461b7864a87fb) (w 0x13da423caa9072d 0x76412e48b783fa 0x4be09786b291bf 0x152c2cd81151791)))) (q (q (q (w 0x14b24cfc5430a8a 0x24162a18905154a 0x24d627689350919 0x1a42552c05f00f1) (w 0x1343424b09809a 0x4be0978ae6972b 0x191a5d2c1b114fd 0xe3a5e4c8050e9e)) (q (w 0x24440d44bcf8786 0xe3c4ab8aa897a7 0x6a42204bdd8726 0xe5a5efc42d0dda) (w 0x1bc0d44be1964e 0x12cc0e084de8353 0x102428e41c18986 0x121e243852297c7))) (q (q (w 0x22da5f2cad7072d 0x19b43378be786de 0x2fae2cf863697d3 0x17d25d4c3d91751) (w 0x1e22024c6050092 0x23ec1d786570102 0x1dac0fe862d0772 0x2c36586880c97db)) (q (w 0x2fbe35584e50e61 0x167437681a70a85 0xddc06b81530a5a 0x124c25688f30e5e) (w 0x19e449a82c50eca 0x195c2ca864308e6 0x171414981d503b2 0x1a4c35286110bc2))))) (q (q (q (q (w 0x11420683ed17c6 0x2fbc28e851f025e 0x54e334812f0d56 0x146c1358bed0cd1) (w 0x30c57e4bed825e 0x171410e81570ade 0x9ac33486110bc2 0x2ee432b40c382d2)) (q (w 0x171453981a10186 0x30e13586690c22 0x14c0618bb507bd 0xad439784cd0996) (w 0x11cc33c82c50e86 0x30e349826b0936 0x4bc28d8bed163e 0x54c33487950d4a))) (q (q (w 0x2ee60438046976b 0xe9c265837700a6 0xb143a187650e5e 0x17140b484730cf2) (w 0x1d0e34986110bc2 0xfb402281bd163e 0x4bc5da88510a46 0x54c334849b0d4a)) (q (w 0x2fb655985f2976b 0x1d0a5f7c2950526 0x190c0c480c307da 0x195c10185950492) (w 0x126c334826b17de 0x1e545da8be30a3e 0x30e352812f02a6 0x92406c81291209)))) (q (q (q (w 0xe2425584f50496 0xadc37788350702 0xf72094c42d1782 0x54e18c819b149e) (w 0x1aac0a689c9133d 0xa4c2f9833502a6 0x16544a88657052a 0x4a433c84730c86)) (q (w 0x171426c826b0a36 0x19a45e086110bc2 0x5362728687085a 0xd9c29183ed0841) (w 0x824299859b02a7 0xadc27b86f500ba 0x1a4c3d8836f0f46 0x171426c814d10a2))) (q (q (w 0x10b43348bc10bc2 0x2fbc0a9414d8d0e 0x80c29986570b36 0x13dc37a805d0412) (w 0x1ec41b787a3056e 0x2f040a68be30d26 0x136409780c30d0e 0x1a9421685e10b8a)) (q (w 0x12b450240c38cd2 0xddc1fd86be829b 0x11ce5838ab682a7 0x85402c80f10d7d) (w 0x17143b78713053e 0x9ac4fe86570c22 0xa3c14885f3066a 0x27f432b86a503f6))))))) (q (q (q (q (q (q (w 0x2e9219ac12f0186 0xcd4291459b8632 0x121c2464335825e 0x121e0cc828f138e) (w 0x121e24384e5105d 0x1a944cc87430c85 0x10241f686ab0936 0xcd40228487037a)) (q (w 0xf7a061c12f0186 0x41456b433597ca 0x14aa243c3df072e 0x2adc19a46f58186) (w 0x1d0e0828522866b 0x2f2189c313155d 0x17ca07fc0ff0212 0x241607f8a390526))) (q (q (w 0x4ba4cfc3190b51 0x225237ac6f50a3a 0x14bc30d48958866 0x15e406649c78c96) (w 0xc5406983e28af3 0x10457d43158082 0x2bee08e8628955f 0x1b6e34786db0c51)) (q (w 0x2e9632a85950c81 0x18ca5dacad707c5 0x199425c86670f6a 0x21325e0c6630cce) (w 0x1a4a5f2c1e10986 0x80c4554bf19226 0x6a603b81a89157 0x298c1f14bf38706)))) (q (q (q (w 0x2ed41ca4a6387ba 0x192c2ca8636976b 0x2fde3a08b9697eb 0x2fe634184c90d11) (w 0x2fee33a84c90cf5 0xeb4531c2a914c5 0x18fc2ca865297fb 0xfe43dd4bff8cca)) (q (w 0x300e15b888a9803 0x298e3758a6314f5 0xeba602cb5f0cc5 0x262c30e4bfd97fa) (w 0x16d42f885d114a6 0x11c45fe83bf1216 0x18e2603c6f50dc6 0x300432d4985930a))) (q (q (w 0x226a600c65f0cba 0x242c6004c0984fe 0x1b8c238846f180e 0xfe444d4c078dea) (w 0xe54034821a9817 0xf1446c84e5111e 0x30344d9861c981b 0xb141fc888d14a6)) (q (w 0x197c31985d10cb6 0x11bc48585b50be2 0x1b8c6038a6308e2 0x1b8c2388b0b0dea) (w 0x2b0444d4c078dea 0x1bd42388c04981b 0x544274c07980e 0xbb43978797026a))))) (q (q (q (q (w 0xd9425182c50e22 0x19da427c6850cda 0x205c33e4c0f941a 0x2d52608c6910cde) (w 0x2d5632e865b056e 0x19ea56ccad90cd5 0x304e0268689102e 0x305634482b70cf5)) (q (w 0x2c040268a411729 0x2ff427e851c9483 0x12e43564b018dea 0xc541704c179636) (w 0x2fdc5684c198b2e 0x2fde6038adc95a3 0x18ac0a080750de1 0x1bc634286410caa))) (q (q (w 0x1cc460dc333096d 0x2902398cc07149e 0x11d456e4a419112 0x1cc460386f51482) (w 0x2d2e5a586b08e63 0x2d8e5a5804d16c5 0xf7c1ee82a915fd 0x2904398880c983b)) (q (w 0x301c37a8bf708ea 0x10b440b8be88e63 0x2fa441a865a97d3 0x30444278c0f0946) (w 0x2fde23b823b109f 0x2f9a60fcb570d09 0x308623a87eb085a 0x307c5cd84a315ea)))) (q (q (q (w 0x2fde5fb8c2388ea 0x2fda5e3c3bb178d 0x1cc437a8c071602 0x3096607868497ef) (w 0xad429e4c278d22 0x265c10a805b01b2 0x192c33688ab0882 0x203c2dc85f90baa)) (q (w 0x2d542168be90946 0x14f65fb8c07184e 0x30845aac7d70c6d 0x11d452a8b9b0946) (w 0x14f6603853d0dea 0x128c3eb87890c61 0x2044078a551736 0x1cc4580853c8f13))) (q (q (w 0x1ac41398ae08a7b 0x4ec4c686bc8e63 0x4744c589d510ca 0x1a5433d862f17ca) (w 0x1342e385e30c2a 0x2b6429488d90e62 0x1cc637a853d180e 0x1ac432a8abf110d)) (q (w 0x1afc1fd83a693ab 0x1e4c1bb84c1010e 0x196416284f70e82 0x171c30a86950cf6) (w 0x203c21689d5009a 0x21e3988c0715b2 0x114c1bb813b008d 0x9240e584f70432)))))) (q (q (q (q (q (w 0x9ac239839500d2 0x10b428e852309fa 0x5a4401821d03fa 0x199c37a853d08ee) (w 0x2af433b85df0b86 0xb0c4004731980e 0x18ac0888905002a 0x13f4557803913b6)) (q (w 0x170c28e852309fe 0x2ce40fe860d0bbe 0x195437a86910cce 0x301c34886770e62) (w 0x9c45db4015810e 0xd1c0c785f50a9e 0x114c22886d3058a 0x14cc2bb856d02ae))) (q (q (w 0x50c27b83770a6a 0x1c445e281fd0276 0x10b40b481c10016 0xc645da418f8946) (w 0xa4c14a85f308e6 0x1474291866509fa 0x63c32d88030972 0x2b5c3854271843a)) (q (w 0xa4c14a83950be6 0x1a3c28e852309fa 0x9c433787d51076 0x14f40438c0708ee) (w 0x5600a842d0dea 0xe52138cae30669 0x9c458382c38fca 0x9c628e852309fa)))) (q (q (q (w 0x4ec1bd4335901e 0x21c00a8334868f 0x108200ac6f50a7a 0x64229831f0736) (w 0xc2b8858902ae 0x4ec27b83770a72 0x11045e281fd0fae 0x1fac0e0873b0e22)) (q (w 0x10b423a82e306fa 0x2bd437a821d0946 0x5423a8b9b0946 0xe37a8c070a7a) (w 0xc40787d50585 0x5429e83c1085a 0x1bd429e8a630dea 0x11d452f86728007))) (q (q (w 0x1a0435186f51216 0x560018663180e 0x1a34043ca0d0d01 0x2d7c23a86731602) (w 0xc00a86630dea 0x1bd45318c0c802b 0xc35380150cc6 0x198c0fe8270866b)) (q (w 0xcd437a80150006 0x19ec49387b28007 0x9c64858662802b 0xcd632289d10c5d) (w 0x191c13887cf1695 0xf221bdc90b0c66 0x1a3a1cdc509016a 0x1a8a239c6390eee))))) (q (q (q (q (w 0x188a29cc667174a 0x2fd432e453d8ed6 0x1b4e600866a8ae3 0x1bd63448c0b0cf9) (w 0x1964493842d14ad 0x19ac3a586468e17 0x198c60686a68e63 0x1cc6398865e8f27)) (q (w 0x16ec2fe85d70251 0x302415b838106de 0x226c1fc853c8f9f 0x1d9c30e480184e6) (w 0x1a243ce8620920b 0x694487857893ab 0x92412586f309aa 0xdcc50882830a2a))) (q (q (w 0x15e6139880f09ee 0x1f3a55ec76b0c5d 0x1bd400a86f504e6 0x13dc1b787aa8f9f) (w 0x187c2f28bda8f57 0x7f42aa87630b96 0x282430e4ad793aa 0x2b5e56b865d15c3)) (q (w 0x275237ac6f50cb9 0x275632e8aed047e 0x15e432c88d30edd 0x2754485823b085a) (w 0x203c52982128af3 0x1874499823f15c7 0xf344ea85791412 0x27563b1862e8af3)))) (q (q (q (w 0xf1c36983c70f9d 0x1f3e0fe87aa8da7 0x1f3a580c6170c5d 0x197a583c6f5085a) (w 0x1b4c5838905920a 0xc28546d38dea 0x2c1c11f890a960f 0xfe451e888c960f)) (q (w 0xc583865f0cd6 0x20043854b078da6 0x242c482470b8e62 0x2c1c385850b0476) (w 0x1b4e36986f50006 0x9f42c6893111f9 0xfe4289872709aa 0x17c432f866b158e))) (q (q (w 0x2b5a385c6f50b6a 0x200636983bf0776 0x142c1d780810af1 0x15e636980031002) (w 0x13dc223837f0431 0x8fc285421983fa 0x2914369c3bf088f 0xc3c9868104e2)) (q (w 0x7f44b042718af2 0x1e4e4f583ae8af3 0x142a400c9d50d11 0xefc5fe4905878e) (w 0x203c3b1862a93d7 0x9c63718270958f 0xdbc60889050f55 0x253421347ab89ee)))))))) (q (q (q (q (q (q (q (w 0x4ec2998865115a 0x1dac4aa811d0286 0x13dc310871106ee 0x7f45f2884f120a) (w 0x19f43428c1f085a 0x19742dc85f90baa 0x1c441088382929b 0x1eac27a81fd0cce)) (q (w 0x10b41388003129a 0x189c48286728423 0x1a340fe8763010e 0xc10886630d02) (w 0x26341a387108423 0x7f44f5862109ee 0x16e42ea8685085a 0xe6413883cd0cba))) (q (q (w 0x205c30f47ab8422 0x1eac482ca090c56 0x9c43e98bfd077e 0x189a3d5c2110006) (w 0x198c3e9c6810c2e 0x2ff41df87ab129b 0x1dac31042118422 0x8fc4f5cb370f57)) (q (w 0x2c1e32e8c1f0476 0x282459cc7cf0c39 0x244c3f54b4b885a 0x2d2c11f823d101e) (w 0x18f25a5cb07085a 0x198c4a6859f047e 0x8541bf87da974b 0x203c2168ac709ee)))) (q (q (q (w 0x24141dd830114fa 0x8fc3c483ae86ff 0x8445d28933077e 0xdfc583478984e2) (w 0x28fc3c48ba51696 0x2e940018b4b1476 0x283a108c2710422 0x9c64c5872f026a)) (q (w 0xdfe160835705ed 0x1a223c4c2030f15 0x2abc291478b972a 0x283e56488b6920b) (w 0x21c251fc23f0a19 0xfe452e4871878e 0x2b1e1bb852c94bb 0x2b82564cb010cd5))) (q (q (w 0x2b245a684c9100a 0x20ec3414b01929a 0x2b243444b078d0a 0x2d361108b609593) (w 0x1a0c5b0c2731421 0x2b244a68b010cba 0x18ac4e886409603 0x2b361398acc93a3)) (q (w 0x19ca5a3cb470ca1 0x2e5635186a100a2 0x2fc2566cacd0ccd 0x1a1c0fe86a5085a) (w 0x2e9610886690422 0x14625dac3f910ad 0x1aea28cc27b09aa 0x5442284bdb8982))))) (q (q (q (q (w 0x4542114be98986 0x23f25fac3fb17e3 0x14b220fc115083e 0x15142a186bb17d2) (w 0xa60dc802891fb 0x2efa185c31d0615 0x91c5d04bbf863a 0x2c660868b189743)) (q (w 0x52a126c1fd0499 0x112c60b414b886a 0xff601783fc886b 0x2c3a5f4c1fd0429) (w 0xfc0d74b0f8876 0x21061e38840835f 0xe3a5c3c50f170d 0x12c20f4b239646))) (q (q (w 0x107e1a4854c8097 0x12421eac00b07a9 0x11842f981d90552 0x1c9428e84130bd6) (w 0x10d22a6c4370a3e 0x4340d7443589b2 0x129c0a186ec835f 0x2fde03b83828ddb)) (q (w 0x30063b5826b0a3d 0x2d52603c5250c42 0x13bc24987e110b6 0x11c42b84b5589d2) (w 0x27ac14b81d516aa 0x15c6292851f153e 0x19bc2cf885b1309 0x17f42dd85d70252)))) (q (q (q (w 0x1f3c13588b706de 0x103c2b885250a3e 0x226c3444129881a 0x226c34a457187da) (w 0xfb4094857117ce 0x13a43f686328253 0x1eec32d846f10b6 0x14942f9851f03aa)) (q (w 0x1d9c30e840d081e 0x197c32e870b07da 0x22b421341298252 0x188408e895510ca) (w 0x1102385c5d50b72 0x62c56385870d96 0x125c25c88950dce 0x1a145078b070d06))) (q (q (w 0x62e2ea85b90cfa 0x2f944cb81430e15 0x7da385c3ed0946 0xbf41808a37065a) (w 0x308c1e3801d0562 0x307c251884f0882 0x62c38586851696 0x62e20681290d0a)) (q (w 0x128c10c8bd30881 0xdbc1b985fd0bae 0x62c10cc8b71596 0x15c20c5c12907da) (w 0x4a41f6818b0432 0x29344988bde8317 0x197448885f10ba2 0x2e941f681290316)))))) (q (q (q (q (q (w 0x62e23a8a328253 0x157210cc4b90d05 0xcb63ee82150276 0x198a2aec99d1441) (w 0x4a4346868117ce 0x13bc3f084e88253 0xe7c19c82ba8ae3 0xfb42df84f10842)) (q (w 0x4a4216868d0d02 0x11c451f4129974a 0x1a4c5f386688673 0x2a5a385c1290d0e) (w 0x10b438547bb8472 0x2d6a094c1290d4a 0x292c311470b8526 0x56c04b82348f9f))) (q (q (w 0x142c28d85f3078e 0x1f8623a818b0476 0x6040be81d302cd 0x192c3a5868882cf) (w 0x14cc5e647ed8cfa 0x23141c28981119a 0x1962427c3f906de 0x261649388cd8f7a)) (q (w 0x2e4a3c1cbf90f05 0x4a4507c6e3081e 0xf1c237850a9467 0x19ec51fc23d146f) (w 0x7ec15b862f0cb2 0x249c27b8abb1412 0x2a5e353842d0d12 0x1fb455dc20d1105)))) (q (q (q (w 0x4a433e86810f06 0x108a3c1ca33152e 0x24c428c84210096 0xfe41b7858d0aaa) (w 0xadc13d884e8097 0x10143d889310e4e 0x2a5c1b784d90b1a 0x2322427c7831466)) (q (w 0x88428a871900c6 0x7ec13c87bd10ce 0x19bc15b8bd8960f 0x2c1c326823d146e) (w 0x1a342168a090c46 0x213c2dd85fd0bae 0x17f65198a970f06 0x14d422784c10a9d))) (q (q (w 0x1dc427b83770eae 0x293c60d478383f6 0x18340d487dc909f 0x254c5ef4a338caa) (w 0x2fcc3884a978946 0x185449386b112da 0x25b635386890bc6 0x1e82025c04b1611)) (q (w 0x21c313867310b6 0x1a3435187670946 0x14a44b68b2d0096 0x280c20787e08097) (w 0x1cbc162866d13fa 0xa3411d802d0292 0x18dc09d87830c96 0x16e45f289990e22))))) (q (q (q (q (w 0x10b433e85d50bf2 0x95c24640878946 0x1b1c1f18a4f1836 0x1d9e2068a030632) (w 0x10ec4b6c31b0921 0x1a125a5c199165b 0x21e0948681010e 0xe9432083fb027d)) (q (w 0x142c0408475122e 0xf1c106828d0462 0x18ac5198677047a 0xe0c5fb8931056e) (w 0x170c3d88a09118a 0x2e8a09fc60d0bbe 0x2b2c09f43a58636 0x260454b413f8d22))) (q (q (w 0x26061b78bf71262 0xf1c519c475088d 0x304431c8623152f 0x128c3eb8a091302) (w 0xfc20783a49303 0x4fe4c0813e96ab 0x8f428584750f41 0x19cc3ee83c70ca2)) (q (w 0x29143d182b70352 0x1a3435184a30f62 0x4a409f85db0c0a 0x17f402585fd010e) (w 0x21e0f084de8097 0x148208cc1190845 0x17f6207813f8522 0x17ca302c1c70339)))) (q (q (q (w 0x2916501898196aa 0x2bbc3224b939696 0x2bbe35886ad0cb2 0x1a025d2c3130069) (w 0x2bbc353478b8f16 0x81c102853495df 0x27242a24bcd89ee 0x219e13c88670d76)) (q (w 0x2f4e55985fd0be5 0x1b3a5ecc3f916ed 0xadc3b984a5094e 0x129e2f58232894b) (w 0x27ea367c4750a09 0x2f7e1068093047a 0x24cc4788289120d 0x27864f089069267))) (q (q (w 0xc6c40f884f101a 0xf8a40fc43b0096 0xeb41d782a91326 0x29603a80a49327) (w 0x194a3c9c2790f25 0x1e4e3c98b7196e2 0x269610682891349 0x1aa433a88090c51)) (q (w 0x2fce3bb863c97cf 0x18fa5fcc2a705f9 0x1a12604c6a10fae 0x2c6c5ca4b999732) (w 0x2162520caeb1482 0x2ddc56f48598476 0x290442c8bc707da 0x2b7e40f85290096))))))) (q (q (q (q (q (q (w 0x1b3a4eac1fb13a9 0x303640f8a410a52 0x2bba3c9c79315c9 0x30343c983ed1766) (w 0x1e4e40f804b15be 0x290256fc19d04bd 0x12c40f87930776 0xaa415584908f27)) (q (w 0x24c3dd83b103b2 0x2bbe25f8512903f 0x2b345778b49159d 0xfb4483881f1592) (w 0x207e02587930422 0xa64577c1d912d9 0x8ce119823509f2 0x207c140c3ab0502))) (q (q (w 0x84420584070476 0x187240fc04b0f26 0x242c606c65b1012 0x7f419a4acd959a) (w 0x2b36566866b0d12 0x11dc566823d0e99 0x8441f6804b103e 0x8ec4d8481f8f26)) (q (w 0x24c11e807e959b 0x8f43a688431823 0x1422421c3bb0126 0x29040ad82330756) (w 0x101c11d88590be6 0x12c3c982110816 0x207c52042338a52 0xec417a850c8757)))) (q (q (q (w 0xeec049823d1822 0x207c5b1894c903f 0x12c29482330756 0x10b425242338f26) (w 0x16d42e885f10cb6 0x199a1d5c89b097e 0x2c5c1d584a59136 0xeac44d865c8757)) (q (w 0x12fe4698abc8757 0xeac3538c130d61 0x1e4c10883ed0466 0x207e23a86d28757) (w 0x12fa42cc2790441 0x12c1d5881f1666 0x8cc3c9821107da 0x8cc3c9837a8757))) (q (q (w 0xeac3c98b0b0756 0xbf419481f68467 0x7ec3b141f785fe 0xbf634086510c4e) (w 0xbfe5c78b6f0a2d 0xca611d820d1265 0xdee30f8a6f0c51 0xeae2e985b70035)) (q (w 0xdec1d58a6f0145 0x29c17387948147 0x1884336811d0852 0xecc04080a30d06) (w 0x2aec155832902d2 0x241a051c04b0f32 0x12c051823b134a 0x28e02583291492))))) (q (q (q (q (w 0x17942e58b070c35 0x1b4c1cc842d1412 0x219a173c04b08e2 0x262c26a81430892) (w 0x10b413c87190a2a 0x1754310864b0cda 0x1b4c17385b90bf2 0x1b4c17e84710096)) (q (w 0x1c0a173c4710096 0x8ca17ec1fb04f2 0x1962051c0a305ce 0x1b4c55d82e793aa) (w 0x28c3448ae90096 0x186a051c23308e2 0x25442a43299412 0x1b4c55d89930816))) (q (q (w 0x8cc23880a30776 0xbf419443ab8096 0x1e4c5c786808f27 0x1b4c566899307da) (w 0x8cc23880a30776 0xb9a1d5c3ab0096 0x11c41dd86d3159a 0x12c05183ab0d12)) (q (w 0x33c55640a38466 0x293c15483e30876 0x12c1df8c1d075a 0xadc0a0899485cf) (w 0x1d241d5c6490c62 0x1e4c3a4864a8f27 0x28c5ef82e707da 0x262a173c2330096)))) (q (q (q (w 0x17e42ea86211712 0x1f1c41c45f98b72 0x17e455d832903f6 0xeaa173c0a305ce) (w 0x12c5ef83bf05fa 0x12c5ef8a5b0146 0x189a1d5c2e70146 0x28c2fc8a0906f6)) (q (w 0x1962173c3ab05ce 0x282431743ab93e2 0x1a2432283ab17be 0xb9e051804b05ce) (w 0x1e6453e82cf17f1 0xeec119846f0a16 0x2eaa2fcc04b05ce 0xc6c4f047939476))) (q (q (w 0x12c17387930876 0x98646f82608f27 0x2b945e383ed05fd 0xb9c02580a30f26) (w 0x282431440a38bf2 0xb9e52488570d06 0x2c042fcc3bf1821 0x1e4e051804b0046)) (q (w 0x11c411d82810a15 0x2532140c40b080e 0x12c01185f915ae 0x242c57045f98146) (w 0xa042fc884315da 0x12c05182110466 0x11c43698b008503 0x210c1738ac88bf3)))))) (q (q (q (q (q (w 0x12c14085f90f26 0x28c10883ed0466 0xb9e4468ac88503 0x2c2a2fcc4710da5) (w 0xa0417385f9111a 0x28c10883ed0466 0x56c0bf40a38096 0x129c478423383de)) (q (w 0x26c2140c093047a 0xbc25b42e78776 0x27f410844a78062 0x1e4e02580a30812) (w 0x207e2f9828f10a1 0x102410888398dc2 0xb62421c04b0146 0xb6602186d3012a))) (q (q (w 0x214442ac26b0edd 0xebe20483af0102 0x2ad41d784fd17c5 0x84442187670f26) (w 0x219e02580a30812 0x1bc45ab876306f5 0x1e6c340437b83f6 0xebc1df81fb06f6)) (q (w 0x1d9c43382d9156a 0x8443c986e11086 0x1b8c02580a30812 0xb6602580a30812) (w 0xeec58982d31071 0x28c204821105b2 0x1041d2404b8096 0x2cbc32840a3807e)))) (q (q (q (w 0x13431542118cb2 0x2c2434642d98c4e 0xe963c8864c86f7 0x51a1d7c4770a09) (w 0x126c5ba46f1836e 0x1e4e0c181dc8f23 0x26923cdc4330901 0x2fec33948398476)) (q (w 0x219e41c85f29087 0x237e148828f0be5 0x1922499c8110ce9 0x8ec43c494d8ee6) (w 0x11cc3a5894c934b 0x25365cc833513a2 0xcd619a84bb13a1 0xcd434284bb0d11))) (q (q (w 0x5219ac94d137e 0x1a42499c9330976 0x1a0a499c933181e 0x1a14344894d8976) (w 0x57422e49339266 0xdb41cd49d188d6 0x2744011887f066a 0x344555885d0be6)) (q (w 0xf7c01781f901fa 0x12c187879909f6 0x3f640688890a52 0x3f607e82a907b9) (w 0x11a4187c2d108b1 0x3f602580fd066b 0xdb60518a1f0be5 0x297c3f6439b8096))))) (q (q (q (q (w 0x1e645c38abf04fe 0x3f4427839b15d6 0x12c21c804b066a 0x19341fc889681fb) (w 0x247c33a427f8e9e 0x2e9c51d82ae866b 0x12c16d80430082 0x12c21c80fd0737)) (q (w 0x1e6416e8afe81fb 0x28a23f6c3df0872 0xabc19383eb171a 0xdb444bca4f05ba) (w 0x10e451d87ed109e 0x225a1b6c04b01fa 0x28ec21c836d10e6 0x12c07e87ed109e))) (q (q (w 0xdb621c804a81fb 0x97a360c2db0d81 0x118c22c47ed90ee 0x116248fc04b112f) (w 0x27561ee89d18552 0x74c199832b09d5 0xf8c067845b07d6 0x275448f82a91746)) (q (w 0x43a195c04b08c6 0x11621f5c099024a 0x10e419582db85b6 0x3f607e804b08c6) (w 0x116a195c1db08c1 0xaa41f1491f8bd6 0x247c22c80d113c3 0x292607e804b1483)))) (q (q (q (w 0x95c406884f0da1 0x2bc252dc0fd0dfe 0x21dc4ef82a90656 0x296c1f183df149e) (w 0x277e02580fd1492 0xb0416e893304fd 0x17cc2f5828908c2 0x2bac07e89df01a2)) (q (w 0x12c524846914b6 0x2eb427d427f86da 0x12c21c80fd04fe 0x1ab4217898484ff) (w 0x12c2318a4086db 0x118c16d827f01fa 0x21d207ec04b04fe 0x21dc1ef427f8062))) (q (q (w 0x12c21c80fc90eb 0x24ce18d85a881fb 0x261633b84bb0ce9 0x122a19ac7a70669) (w 0x1a124efc197095e 0x11cc348494d929a 0x11ac3cc81629483 0x10c5b9835308b2)) (q (w 0x116a524c0fd0096 0x2e1c5754a5b83ae 0x25b60cc896c94df 0xdb2302c60504c5) (w 0x17cc20581af170e 0xdb652480fd07da 0x11641b682dd0831 0x12221b6c0fd0096)))))))))) (q (q (q (q (q (w 0x106618d895b109e 0x1d6c20e436d86da 0x3f4025836d109f 0x834537436d9492) (w 0xcac15783db04c6 0x12c07e83ed1716 0x3f420e85f305ba 0xcae02584691492)) (q (w 0x223c19581af14dd 0x11a407e83ed0962 0x17ca195c04b06da 0x2924195896d0832) (w 0x1a44565839e8657 0xf6e1a9845886db 0xcaa20cc463109e 0x270a427c04b112e))) (q (q (w 0x256c5278877033a 0x106401f884f0552 0x1066025832b01fa 0xe7a427c96d0be5) (w 0x25b63a4864d074a 0x25b434a8927073d 0x256c43b886f041a 0xb04427840b0636)) (q (w 0xf6c1f684190592 0x12c07e832b08c6 0xcae2f5845e81fb 0xec428580af003d) (w 0x2be16b83bb17f2 0x3f2205c02909d5 0x148a07ec04b0872 0x10e420cc2db123e)))) (q (q (q (w 0x209a427c0fd0096 0x48405b486f8792 0x2d243bc0cf10ba 0xe6c2f9496d8a02) (w 0x12c21c80fd1462 0x2926168887e8737 0x269c4b64a6f8096 0x2176067885d10ee)) (q (w 0x21ba3f6c7ed07c1 0x57401187ed10ba 0x10e4154845b14b6 0x17cc147887f0a3e) (w 0x29bc04d840d0096 0x1fb607e839b0812 0x1e0419a81410c69 0x202431043359112))) (q (q (w 0x2df44df83350cda 0x147c27e84ff00fe 0xfb42f9828f1696 0x11a42358023081a) (w 0x102404d804b0fda 0x116a19ac0fd0736 0x17cc0b087ed8872 0x3f4025884f081a)) (q (w 0x13fc28f4809866a 0xe6c20685f3150e 0xa34106804b1012 0x2fb219ac0fd066a) (w 0x3f419a852516f6 0x21d45278ade866b 0xa44207803f07be 0xa44291439b81a2))))) (q (q (q (q (w 0x3f44d683349013 0xf740708314866b 0xb143c3431587c6 0x2176258888e909f) (w 0x1a3c437c84f0c7d 0x21d63b984971622 0x1dbc36d809f113d 0x2ad44ed8a4304da)) (q (w 0xf04367409f96b2 0x1024407809e8d9f 0x141442e8394813f 0x21de4db84fa8db7) (w 0x141428484750481 0xa4c147809f0782 0x1f9640787e4813f 0xa4c04f83c50db6))) (q (q (w 0x27e28e851f051e 0x1b6e3f78ad11809 0x189c3318a4b0ca1 0x153a4b6cad1113f) (w 0xe9c211853501e2 0x132c02983770092 0x2f145ff872f0eca 0x1265cb800b058a)) (q (w 0x1fbc495896d113e 0xdac2498a8c913f 0x227e0de83e5113e 0xdac1cb8325164d) (w 0xc962b884ed111e 0x1a3433187890ca1 0x1f4423496d8c4e 0x227c19284b501a6)))) (q (q (w 0x11c437183ed007e 0x2f8c5ad81d50ae2 0x27c53b882f0e16 0x1b6c024892a864b) (w 0x2a342498c050fde 0xf1459183e506d6 0xfb42b88471064a 0x2d6c3718be303aa)) (w 0x27c53b882f0e16 0x49837a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1049465171914481850),(2,145138219417609),(4,22971103372340579086237702),(5,884741),(10,9371909876326364856405),(12,1459212463857270853),(13,3136270773695704776708),(15,11275534473),(16,13423018121),(17,13423149193),(19,15089778950057228369924),(20,15906611389),(21,8523669583),(22,1148520721666203814),(26,13691617436),(27,14942214005766452543494),(28,47832917008409),(29,8523669551),(30,8670987650769654341845),(34,140202699612334),(35,133711428365661822899751796740),(36,5192928283219129555656182192521391),(37,136904634491092),(38,8523751527),(39,1085496717511139515),(40,62129789821001),(41,7248076835),(42,1369155862324903968),(43,17114316832),(60,10182981046451145187346),(63,7969948304128867483784),(67,62129789829167),(68,423386199232012319),(69,10256632915856673923090),(70,10256777031044749778962),(80,423386199433158681),(81,1058467972921122975),(82,46730922082312),(84,17113276448),(86,990909029164458135),(87,75264192600717190279798952),(97,1117025214377279707),(116,118761551593629),(123,85232627959588627222331413),(124,69822679760927),(126,1144051209248342203),(127,7969853728537095381128),(140,6308470809),(144,10805821596),(145,65289410679062857648423062),(146,10805805208),(148,1035948325181489338),(151,1144050660432199899),(152,319523),(159,1153061707239088287),(165,56627667738659),(166,8892389113699948421276),(169,2089323424080785363364228173529092),(171,10846928735012546469922),(172,10847144907794660253730),(179,70126183868684796863742088),(183,2751774728),(184,62125158744072),(197,1153058407294886057),(199,60452526489191761144406070),(205,8707921659766834151596),(209,1342104578082299938),(210,1342130966160039973),(212,3136257261247286870022),(213,97318457401512),(214,1400997),(215,1053964920902049951),(216,129207784521901),(218,9445818460806795608232),(221,71335109706308876678520996),(223,131953275027624),(224,62129655570479),(226,8523538512),(227,855786745484386458),(230,90068884536773368699199514),(241,4161118249),(244,11216124826914795126824),(249,97318457409704),(250,131953275027628),(251,72544109439018734414512264),(263,15168127158),(264,1144046262183968822),(267,6644072468),(268,8634031051746929598548),(281,72846340749794557503545480),(294,3959767066),(295,5172608731484995086513283458728100),(304,846779546229661850),(306,1548474),(307,149742188193616512539712136254334768824324),(312,38551344259594472778238386253263323140),(319,1679549),(320,75263565298804501731590297),(321,8523309087),(322,8523413684433464967336),(345,46734747738185),(349,3652847186496551706628),(353,118761551593522),(356,129208187412678),(357,138849496527483489941546202082566601834502),(358,129208120066218),(364,1080990364607701016),(365,127558852821199),(371,1121514518205628585),(373,46734143701000),(380,2088985),(382,118761685246007),(383,1053968768856744030),(387,145655974592827369775372087065332959723524),(389,1486237360290619461),(391,127558852821193),(393,1058470172078858445),(394,999919527692681402),(400,62129789575237),(404,100065759371318),(405,8560329694978141315230),(406,207990551174764108690074157060),(410,136903896236219),(412,9445854494552153727129),(413,62129655504975),(414,8523489359),(418,3800452665382795665433),(419,222855202075916987503548088324),(435,12396716465226540220488),(437,114912791199944),(438,8855401042256591568966),(445,1080990368768450646),(447,8560262138234816569415),(450,5839167493),(461,9408893440315427872927),(466,963886880704323638),(469,139650191573033),(471,77380440014875343441166504),(474,999917329072120009),(487,33249445018061266142060594),(490,18777536133840748833604084854390128646),(493,1044962122311393487),(501,549710061984640715279513632920),(510,1085496716369977517),(514,69824827506767),(517,8892375600151548895408),(522,139652943790294),(524,9408884439714182709406),(527,2251582701816766806387677150183430),(538,1144042955796766823),(547,1121523865060974745),(548,6577299529),(554,14462751801482010001480),(569,1053959971824083030),(579,67103500542409780936302778),(583,8707921672961711890605),(590,7181344845),(591,876589),(594,1080966173674045534),(595,16108069021),(598,132507057873052),(600,16108069098),(601,7382818854),(607,1144016572148547710),(624,463918595677020185),(625,62129655382057),(652,69825901346863),(662,1751918947952803844),(663,5704925209),(664,8523571280),(665,1769933346462285828),(666,1787947744971767812),(667,1805962143481249796),(668,8855473085561676562544),(669,968391031027605652),(670,117657945423934),(671,2292105426830165765949484571869188),(672,3252489),(673,14315015698961427202052),(674,14499483139698522718212),(675,14794640053176776130566),(676,3186987),(677,14351918195407746891782),(678,1153061708111864023),(679,14610172612439680614406),(680,3219733),(681,3219755),(682,696325),(684,3219787),(685,3252501),(686,77380661222655998209228824),(688,3252503),(690,3186971),(691,3219739),(695,3252519),(696,9445818460806661603504),(697,1274576973897236555),(698,3285329),(700,6912884795),(706,15571149015),(709,14647124667723489001476),(710,671779),(711,2711877),(712,3318091),(714,56628808704041),(715,129207314727108),(717,71032730830600308826693819),(718,3959873584),(719,483369),(720,1121523314298650777),(721,1121523315104096440),(723,981903480318427332),(724,1080993118353457354),(725,131957167661253),(726,69822948237350),(736,15704367109),(740,1220663),(755,47834259382342),(757,113262516822174),(759,1116993324109840424),(761,13825851550),(763,8560329705973458780318),(764,1121528812796190873),(765,900819986737152054),(766,1153061707037761695),(767,102266125508775),(769,1582161660512826952449269436645382),(770,8633932013241554550938),(771,1148521271623344298),(773,6308487193),(775,69826169856070),(777,569483248557709473859642834972),(779,5704736793),(858,8560329690579088072873),(859,972895730301067417),(860,15839617221),(861,14462598659850004201478),(862,193132550029958606017521565700),(863,255039224175588326885526994948),(864,1040455773435060420),(865,1121523315708190921),(866,69826370822199),(867,1148538865957069002),(868,2271830445472209030955562512285702),(869,1459212463790161989),(870,188180185409898270404082974724),(871,1153058408100339881),(872,129758144454826),(873,1121523864993865881),(874,140202632208559),(875,53882177364018),(876,15772475570),(878,8154316667325106069658),(879,8523571255),(880,140202162479263),(881,140204444623070),(882,7382851658),(883,508967238213845034),(884,62129789820970),(885,1121518367436087446),(886,7584145453),(887,53881774612516),(888,1941669),(889,483364),(890,1144031967324880980),(891,409605),(892,136354878259268),(893,1148538315932745878),(894,118761684787223),(895,129207516225690),(896,986406529182982294),(897,7969961783585560518706),(898,8523571259),(899,1153058408234655928),(900,1121523864994226360),(901,1148554810351870127),(902,1058466323385409690),(903,9445854489053589078169),(904,7584145444),(905,4161200166),(906,8523276326),(907,5),(908,8523472958),(909,1153058409979510985),(910,109408789782626),(911,1153058409979633880),(912,255039223659079492821659549700),(913,1044962122311327945),(914,140754602877135),(915,8523538494),(916,1148521271623344282),(917,1044962122311065769),(918,11275329595),(919,6912786470),(920,1144031965580017722),(921,843781),(922,69826572312638),(923,69825901346895),(924,140200483880992),(925,136904835670021),(926,828762946816958503),(927,62128715800608),(928,495452590436966473),(929,140202632011931),(930,1157564758922961065),(931,136905372803077),(932,8523595831),(933,8523538487),(934,1121523864993988761),(935,8523726903),(936,11208220727),(937,127008760193063),(938,968391031162069145),(939,2089303612203088261587729672962052),(940,9372067505057135509588),(941,127558852821207),(942,1044962122311327951),(943,70126220762173494508462216),(944,59380205264969),(945,5704663065),(946,463922444504809545),(947,77077876496054313656377531),(948,40134926082070),(949,507929),(950,3355680793),(951,4161200150),(952,5838921759),(953,62129789829193),(954,3020202016),(955,7584178217),(956,391858252256043033),(957,8560329629548071542806),(958,3691298838),(959,393241),(960,62129588314185),(961,18777434771313656692680125741801717764),(962,210472778778042695788045320196),(963,463924642386993193),(964,47832715681817),(965,1144046262184214612),(966,1044962122311000233),(967,34087612244005),(968,1053942376886542399),(969,855780697969049643),(970,15435915332),(971,62129655324720),(972,15168135351),(973,495455339820146730),(974,8523309081),(975,7583637536),(976,126455112368230),(977,5839167508),(978,9187302805307043135638),(979,876580),(980,69826572542046),(981,116558433779774),(982,6107619408),(983,62128514588745),(984,5839167556),(985,5704925257),(986,62129789829161),(987,423386199232012313),(988,770073),(989,7010587002960048496790),(990,6577340471),(991,60480052191267),(992,140204377506014),(993,65289927183393321821347976),(994,129758144553162),(995,409641),(996,9187564043225441697945),(997,7584071753),(998,495452590436704297),(999,963853888912842807),(1000,819738700769837106),(1001,1035944472729141307),(1002,15637979234),(1003,7248601129),(1004,118761550553109),(1005,7584104516),(1006,450596),(1007,9187446923243293974664),(1008,5172631010476250655314609458978974),(1009,1144051210657792216),(1010,12483739797),(1011,981904030073307208),(1012,8523595807),(1013,1080981569588224086),(1014,15571148966),(1015,15705358435),(1016,57430765657770605566156870),(1017,109411541172311),(1018,972894627433381986),(1019,999917328065355935),(1020,1153061706769293471),(1021,6107619353),(1022,655385),(1023,7583899673),(1024,1144030863786229810),(1025,60480052453449),(1026,8523726907),(1027,8560329705966277419090),(1028,140202632241311),(1029,1121517267924459668),(1030,129207516233947),(1031,12483739699),(1032,62128111820870),(1033,5704851476),(1034,62128984334409),(1035,62129319878729),(1036,1040415),(1037,1153058409979502793),(1038,7584202832),(1039,9408825884121591406750),(1040,1040453574143418569),(1041,972894627433340969),(1042,6107603017),(1043,9187523502580377649304),(1044,7583637529),(1045,8523276310),(1046,3959873558),(1047,140754602647727),(1048,51681946034245),(1049,3959873574),(1050,59380540809289),(1051,9187383865151929393302),(1052,1121499123834806441),(1053,62129588461641),(1054,1148554810352271576),(1055,1144036913717919918),(1056,75264229422133447861936277),(1057,9371999958214516793416),(1058,1121514519010992287),(1059,990912328840200340),(1060,8523251547150365376681),(1061,981901272838471763),(1062,7584202800),(1063,3800470679781305147433),(1064,140202431144126),(1065,1053958868621434964),(1066,12818243606),(1067,69826169856094),(1068,69822679760918),(1069,1153058407294771353),(1070,131957100716229),(1071,508965588677877833),(1072,47832447107097),(1073,51683154124870),(1074,483359),(1075,9187406393047214530718),(1076,508966135212163119),(1077,14026522656),(1078,140754602672223),(1079,579406717181155451348080730167),(1080,9187383865151929393300),(1081,1062978720179642575),(1082,39881586487288079815543614753840316489),(1083,1851412),(1084,8523251548799699968169),(1085,7584104484),(1086,8043600154838470156311),(1087,15571148998),(1088,122609909039255),(1089,1925298),(1090,9482711950605160300746),(1091,69825297080375),(1092,16108044397),(1093,7248633924),(1094,102266796236894),(1095,15839600837),(1096,70124745022643199228035208),(1097,8228238769202763743418),(1098,508966138702258250),(1099,1121528813870399686),(1100,139653681234029),(1101,8523595835),(1102,6308888601),(1104,1058456975590187182),(1105,1058470172212977850),(1106,1085496717980811420),(1107,128655075156022),(1108,423386198426705945),(1109,3959873562),(1110,279798931323641768027426439172),(1111,8560293671679284551816),(1112,140202699579566),(1113,118761685819542),(1114,972895731307430036),(1115,6577340475),(1116,34088820334630),(1117,139652608213087),(1118,51683154124822),(1119,981902380738797652),(1120,126458199302230),(1121,126458065084500),(1122,5704925261),(1123,30830375736082308503060484),(1124,151099661696032835897648551077282467414022),(1125,3652793136153727483908),(1126,1144014369366753362),(1127,1153058409308422345),(1128,1153058409308397769),(1129,1144016572148334655),(1130,1845887458651552692312483112730628),(1131,1153058408301519001),(1132,1153058408100192409),(1133,1153058409979633848),(1134,1022421581367271574),(1135,140201558532283),(1136,62129655324713),(1137,69822948237334),(1138,222854595620511116751668420626),(1139,7583809577),(1140,13459975101205300746142956716715720708),(1141,1080992566852010065),(1142,15121652085187000624538223610226065412),(1143,3959791657),(1144,7932955736791659724953),(1145,6308864073),(1146,1153054011328692318),(1147,131956563591277),(1148,999917878961954969),(1149,999917329071923353),(1150,1260132316336776798638204528431916502032105476),(1151,1153058409375523029),(1152,1121514519010205719),(1153,900812292034904104),(1154,1148539964663218358),(1155,122610245099694),(1156,7584202829),(1157,17047027771),(1158,5704663069),(1159,5704736797),(1160,770077),(1161,53881908928562),(1162,17114316895),(1163,51682885672982),(1164,1153058409308299417),(1165,62128715833376),(1166,1153058409308414153),(1167,8560329705973794463902),(1168,1040463),(1169,16644915299),(1170,1153058408234410137),(1171,1144031967324389459),(1172,14499523693536048365572),(1173,8486466146493447602262),(1174,1769969080590188548),(1175,1085494518957662409),(1176,696339),(1177,1080993118353580236),(1178,633898146602668144122588954794),(1179,51682885197843),(1180,129208120033446),(1181,75263823580189798806503448),(1182,127558852436134),(1183,1121515618521759768),(1184,9150544397105931665432),(1185,69824290562080),(1186,1117021365884412015),(1187,51682885148691),(1188,75263565060082927369904178),(1189,1153058408100200601),(1190,8855491114250145751124),(1191,1751949734949642263),(1192,6912581673),(1193,17),(1194,3959660569),(1195,10403119253),(1196,1040455772025577647),(1197,120960977551519),(1198,990912328101986453),(1199,423388398255300637),(1200,6912884786),(1201,70126220681059766974955570),(1202,1121523315976626377),(1203,51682885673030),(1204,10805821589),(1205,900812292034797608),(1206,8486466146493447471206),(1207,10256777031044749778965),(1208,12961514578031085517010171115945902084),(1209,10182981049200192692242),(1210,8191340774156578160792),(1211,8191345281055881461912),(1212,6912884791),(1213,1121528813870317752),(1214,495452590168531014),(1215,69826572542014),(1216,9408897943914652590254),(1217,7181320242),(1218,8855491107653075984456),(1219,990910679572381794),(1220,70125667436420724566597785),(1221,162143331554476036),(1222,204819),(1223,9187518980837935972488),(1224,30239925592086),(1225,8191340775807120752792),(1226,557092),(1227,884772),(1228,884777),(1229,9371630605862884007959),(1230,140754602614959),(1231,8855495625552529318092),(1232,6107602969),(1233,12684984469),(1234,9187518984687434784937),(1235,14966595740),(1236,120960977592474),(1237,423386199433338905),(1239,1724175665335251857456874462953476),(1240,1121515067961442473),(1241,21103583754033739709358545163446697988),(1242,62126366842921),(1243,1466388),(1244,5704851481),(1245,7584145449),(1246,1153058408301404313),(1248,1751954682080706564),(1249,1004406083547381919),(1250,69822679760934),(1251,954863186761891894),(1252,507933),(1253,17113538623),(1254,6936818042710168133714),(1255,127008022913199),(1256,127558852821195),(1257,9187564044323074261144),(1258,8560329705974868443355),(1259,409875400349900825),(1260,1121523315305283753),(1262,188179278826214023874459254788),(1263,1085496717980688557),(1264,122060489154714),(1265,17114579007),(1266,495452590437032015),(1267,8670825501388973662362),(1268,1085494518957285542),(1269,954863186761908283),(1270,1044962120431952041),(1271,385063),(1272,450601),(1273,6107602964),(1274,1148554810351927391),(1275,1148554810352263384),(1276,12396716472922987364384),(1277,8486331036855090610326),(1278,140202632241335),(1279,131954214576300),(1280,8191322751511396016295),(1281,140202431078590),(1282,1062978719844098255),(1283,6107619350),(1284,696345),(1285,1564697),(1286,5839167561),(1287,1148554810352165051),(1288,69826169856062),(1289,1148538315932655799),(1290,986407080079646870),(1291,6107619398),(1292,56630956449865),(1293,1085494518957400233),(1294,117658147291287),(1295,1062978720179380399),(1296,927837191354384408),(1297,990909029500354716),(1298,12684820629),(1299,508966138702258249),(1300,995399983804268701),(1301,1085494518957334697),(1302,7382851626),(1303,1121517267924459716),(1304,140202632241327),(1305,1121515067961319577),(1306,1153058409979240617),(1307,1121528811856789657),(1308,534854781291855223646099546248),(1309,122060489261253),(1310,1121523865061089433),(1311,1121528811856781465),(1312,1080992567792042070),(1313,450580),(1314,9408897943913578848430),(1315,7248601156),(1316,15571149001),(1317,3959873561),(1318,131953878474810),(1319,14832795821),(1320,999919527357005982),(1321,102265856147493),(1322,1080990366889738298),(1323,53881573171255),(1324,572015983461064777),(1326,69824827531289),(1327,7583998025),(1328,14027415752),(1329,9187478468235586347194),(1330,1121523315976249510),(1331,2285845),(1332,8191322753161133211806),(1333,75264155603631956639121576),(1334,1144046258962169919),(1336,7932955736241568293017),(1337,121510733455532),(1338,1044962121036144806),(1339,1148554810352115913),(1340,1121513418693992617),(1341,1121518367436087494),(1342,136901614297225),(1343,8670969634171584471212),(1344,8523224525002509721750),(1345,8892393620597372215465),(1346,1040442027123564713),(1347,9408879910273146044591),(1348,1040449724912836774),(1349,72544109294885952004866184),(1351,127008761372838),(1352,105015575642279),(1353,7010591510957521100953),(1354,140201625706686),(1355,136902687924377),(1356,631416825582943192566702874774),(1357,77076954059755491511574681),(1358,118761551593624),(1359,140201558532279),(1360,8523395679932774727833),(1361,1058473471284797641),(1362,10182981076687983411221),(1363,119861129420868),(1364,120960977510554),(1365,117659959255191),(1367,113812272791734),(1368,62129588461609),(1369,140754602909903),(1370,8855491124150649929782),(1371,122060556427461),(1372,139654621479007),(1373,15772115127),(1375,1144046261109653599),(1376,1035945570563047519),(1377,136355147202628),(1378,876585),(1379,14351958748145626693636),(1380,1144030866068144254),(1381,1080981572541087827),(1382,1121515067961434281),(1383,126454038577214),(1385,1035920280856084542),(1386,4161232922),(1388,1144046259230531642),(1389,1144046262184001594),(1390,1144046262184001704),(1393,102266796572730),(1395,139654621692134),(1397,9372026982012110307454),(1399,1058470171944411311),(1400,75264229494204786802081966),(1401,8707709976289488486568),(1402,102265856557114),(1403,16644915368),(1404,75263712913305982071062686),(1405,128653061865505),(1406,136351924600858),(1409,121508854186139),(1410,8191349784654770593978),(1413,139650460352638),(1414,1058467972921155770),(1415,8670965130570480697518),(1418,1053968771004227646),(1420,1148540515224379579),(1421,1080992568865448047),(1422,1053959973032157290),(1423,16644374587),(1424,16644522152),(1426,100066832859173),(1427,990912328102264981),(1428,837769594772381754),(1429,140204377505982),(1430,15772377258),(1431,1080963974650716214),(1432,1062978719843737773),(1434,136351656140851),(1435,954863182198333499),(1436,7896044216647840079896),(1437,1117019163639373865),(1438,69521130789177803707940946),(1439,69520614145177476433330230),(1440,90068884536773368699174938),(1441,1035920280856084512),(1442,954855490180751444),(1443,69521130654043427144712274),(1444,1035930177400258623),(1445,129207314636975),(1446,8855256902875904098326),(1447,927842140230459543),(1448,990912328102264988),(1449,963872580543479866),(1450,9408897943914652590239),(1453,140204444623038),(1454,131952670539835),(1455,126455112319035),(1456,69826169856059),(1458,8523251547150365376687),(1459,8117553799512148492474),(1460,131953878958138),(1461,139654621216831),(1462,126454038577246),(1463,1035927978377003071),(1464,1080992565644558390),(1466,1053942376886517823),(1467,1080992568865448030),(1468,8634112146777865838632),(1469,1148554810351902895),(1471,1053942376886517854),(1472,69823805015482680128946344),(1473,1117019164847726677),(1474,7010587003510207103145),(1475,1080992565644222558),(1476,116559507521573),(1477,1040455772025512107),(1480,9408961006404063682718),(1481,1148547112294138043),(1482,8855491124150649340006),(1485,131953878958192),(1486,1062978719374074029),(1487,954873079749312593),(1488,139650191056955),(1490,8670987649670008111260),(1491,120410147766430),(1492,67405768890801585246396594),(1495,999919528095088794),(1496,986405430275440794),(1497,9372026979811073187934),(1498,69826169856087),(1499,4161232938),(1500,1148606808948921627166063907110251610928889860),(1501,8855491107651935109226),(1502,8634112156673470488634),(1503,1486240109874995269),(1504,72544183289034426704298042),(1505,6308888605),(1506,6913015815),(1508,102266796236910),(1509,495452590436917327),(1510,14647156192372534067204),(1511,990909029500354713),(1512,136355147202728),(1513,1153061707037761710),(1514,15772377261),(1515,972895725535346743),(1516,1080992568865448023),(1517,970579147049783329211019296774),(1518,990912329042010264),(1520,8117553797862142804154),(1521,140754602909911),(1522,7584145455),(1523,8855491107654753665118),(1524,483348),(1525,116559507521595),(1527,1153061707037794487),(1528,770079),(1529,1035920280856125542),(1530,712735),(1531,5704925213),(1534,999919528296767674),(1536,17181958169),(1537,59380809244745),(1538,126456320819302),(1539,9408961006404466049108),(1540,1053968767917064298),(1541,8523538491),(1542,7379535382584979341370),(1546,1144030867007455301),(1548,4766935776379677450950546204082332),(1549,131957301944492),(1554,1080980472224153687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2227489,get4 s2227489 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2227489 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8c28f840f052d 0x147420785f2813f 0xf144de40498092 0x1265598048864b) (w 0x12d615282a70921 0x25b43b587d70c31 0x29cc25a838f078a 0x75449a8493095e)) (q (w 0x2f8c559809f03b2 0x12453b851f04d6 0x23643b5855c813f 0x1b8c2078ab3013e) (w 0x2acc5c8851f04d6 0x17ca04fc6e3081e 0x27c238857103de 0x2acc53b86e3081e))) (q (q (w 0x90423b8506813f 0x15741e283ae8abb 0x16c07a88e4875f 0x2b545f48b4d01b2) (w 0x142452a8241013a 0xf3413583af0782 0x147c04f880f06fa 0x3d458c851c81eb)) (q (w 0x3d602480f51726 0x3d41d7cbef0a3d 0x1576407821481eb 0x1b6e25a87e50729) (w 0x1b423f2c43b0079 0x140c0bd8147036e 0x227e01080f50092 0x6dc598842b0885)))) (q (q (q (w 0x227c0bc8135028e 0x5e601080f50092 0x18ac32a87890d21 0x1b6c0bc8a4d0946) (w 0x17ac0ec81d5013e 0x103c14b8be3155e 0xc9407a86cf0092 0x84a04fc51f01ea)) (q (w 0x1b6e09a8179901e 0x2f4a04fc09f0a39 0xa024c0491696 0x267411d8507008a) (w 0x12607a8049013e 0x199a04fc9b50ca1 0x3d631586551496 0x15762ae80690fe9))) (q (q (w 0x292c08e873f0c91 0x196c1a2861c8feb 0x227e32f86630c8e 0x10b44cb813b0f05) (w 0x16bc2e58a21037a 0x189c30d86230bca 0x3d23fac89f0fea 0x10b42ae489f8946)) (q (w 0x1fd41e087b90c4e 0xfb429280f5113e 0x124207840d0812 0x195442f86528abb) (w 0x19241f687ca8feb 0x17241ca48e58caa 0x8fc28584b1111e 0x155a4b6c3c50a72))))) (q (q (q (q (w 0x36403c882d129e 0xf34455821500b6 0x20b6101809d06fa 0x198c332885f0cb5) (w 0x23944b6882d0cbe 0x22ac06c832c905b 0x1f941f0494f842a 0x239418d88ab0182)) (q (w 0x199c3e5865a91cb 0x20b641683ed11ca 0x239632889bb0c61 0x22ac5a68061129d) (w 0x2b4c2ca85b10b9a 0x14e452a88e504da 0x20b45198061901e 0x14e61e2809d06fa))) (q (q (w 0x6560ca81eb03b9 0x149420485390ab9 0x17ac44841dd8092 0x5ea0f5caaf052e) (w 0x7043c1417b8db6 0x188c2e5813b085a 0x84c37b89530c36 0x9ac4078acf0ed6)) (q (w 0x774291889f01ea 0x77453180490a4a 0x2741be80608a73 0x142c11f80490a4a) (w 0x14e40ee8003078a 0x776216884e80c3 0x195434886770c82 0x21bc33a45398d46)))) (q (q (q (w 0x18d22aec6530d1e 0x15743eb84b910ea 0x14e43f788890f42 0x1122aec0490a4a) (w 0x128c4cc46db9696 0x882416c6310f07 0x18e404281fb13c6 0x1b6e36d89bb0c32)) (q (w 0x213e5c9808510a9 0x20b436d86270d1a 0x12429285390aba 0x1fd4326453980c2) (w 0x4ec563455d8c92 0x265c27b85430db7 0x1e5410a82b500e2 0x1a4433b86a9093e))) (q (q (w 0x18342ef85c30c56 0x272c11047f58fde 0x7ec42f808517ce 0x21be25c84dc90ab) (w 0x21bc31488550d1d 0xd7c29f485586ca 0x213426e827700e2 0x12e411082151212)) (q (w 0x187c3378675010a 0x21542db85d30bea 0x15740fd87f503f6 0x213602485251112) (w 0x19ca42ac3650851 0x21be31386a30ffe 0x21360248525109a 0x7ec110826b1489)))))) (q (q (q (q (q (w 0x19543488875810a 0x1922448cb4b0c56 0xbb244fc61b0ffe 0x4542a78541000a) (w 0x1304261842906ca 0x188c162842d0e82 0xd943ff85e50b96 0x187c43a866e800b)) (q (w 0x165a5889f000a 0x189c346884f0ca1 0x5a44268891000a 0x18402485250a72) (w 0xbb63ec8214800b 0x1aa429cc1fb0f2a 0x217c31f45418caa 0x22243f587d70c6a))) (q (q (w 0x142c44782c28bcb 0x12c41e285e5047e 0xf142a0855d03f6 0x1a8429c86508abb) (w 0x2d5229cc3c50aba 0x3941c9455d8082 0x166a2f2c12101c6 0x2d2c2f9840d0876)) (q (w 0x1842aec55d0b37 0x12400285250a72 0xf0415e8a9c800b 0xbb60fd82ec8a73) (w 0x1e845b8884d948e 0xf0444485391466 0x18402485250aba 0x289c3294005800a)))) (q (q (q (w 0x194229cca430c92 0x22242a085391486 0xedc151853b00d2 0x290c32a453994f6) (w 0xedc29c89928a83 0x12429286e10b36 0x14e603080050812 0x1b8429c83b5103d)) (q (w 0x1603080050812 0x18d431e883b0c7d 0x18644489990c82 0x17cc0ad88810469) (w 0x8d6206840f0a36 0x14e633381fd0fe9 0xf741f18b030a45 0x19d457d88548b37))) (q (q (w 0xc0c4378539112a 0x8ec11a88890b36 0x124002852500c2 0x18411d823513fa) (w 0x1860248525000a 0x8bc29cc4f9055d 0xf5c17085f302b6 0x166e206840f0a36)) (q (w 0x166c3d0c9fd0005 0x142c23b888f071e 0x12c403083c5047a 0x1860248525000a) (w 0x29ca2cdc28d1725 0x17cc5b3815b032a 0x1034207851b0636 0x8f428584770006))))) (q (q (q (q (w 0x142cd8525078a 0x8d4001415b8092 0xbc60c419588ee 0x142cd815b12ea) (w 0x8d41c5880c846b 0x166c0ad81950a16 0x124292800500c2 0xb842d58596832b)) (q (w 0x1242928195081a 0x124c523419580c2 0x9340c186d1046b 0x3041098a5316be) (w 0xa9444183e303f2 0x56c2cd8a9d0562 0x124002823b0a02 0x1fd65f48af482b7))) (q (q (w 0x56c18d87e516cd 0x1242cd81950a02 0x2ea2030c00500c2 0x1f5c023415b841a) (w 0xb041bb845300a6 0x7e45e282af09ee 0x6ec3f5822f09f2 0x5141328b5f0e76)) (q (w 0x6f453987ef043a 0x12c4447838f1782 0x22241e0850b14f2 0x1841e08a9c808f) (w 0x17cc0ad8046832b 0x1034207851b07ae 0x142c447838f0f42 0x12c400280610782)))) (q (q (q (w 0x652023c0490a4a 0x184023823d057a 0x1f941c74047800a 0xf0428587a1057a) (w 0x6ee0028061008e 0x140dd823d0329 0x7de15181f6832b 0x2b5414f811d0c39)) (q (w 0x9ac20683e30182 0x6540fb8a030632 0x6ec11e84ff14fa 0x1841e080470b36) (w 0x11e00280490a4a 0x10240028a1314c5 0x2ea42914005808e 0x1a43fa828d041a))) (q (q (w 0x12c4447838f072a 0x25ec4ec850b1112 0x1812023c005078a 0x8341188a87143a) (w 0x2a7c2904049851a 0x2a2a030c4fd1566 0x2e9c528419582be 0x25d40cf8af28377)) (q (w 0x6540cfc1bf04ca 0x18428385250962 0x112030c0050daa 0x2d920dfc4fd133a) (w 0x146c2f98161127a 0x103420781bf0a0e 0x1240108a9d00c2 0x142a024c005008e))))))) (q (q (q (q (q (q (w 0x7de4bd806190ba 0x141c22c851b11b9 0xf7450e81bf0546 0xa940fb838b1552) (w 0x11e00280470092 0x8f454e8501075d 0x6fe21c87988093 0x13fc22e41f7800a)) (q (w 0x2a7c27d8521044e 0xa941518439062a 0xa9c4ac8044844f 0x1240fb82270546) (w 0x2f82023c047000a 0x6c43858a730b56 0x1b643cc831b1142 0x11e0028047086e))) (q (q (w 0x148a024c5e51471 0x2764011804901fe 0x1260238005078a 0x7de2a08a431059) (w 0x106414880d107d5 0xf9c4ea42278872 0x1423582270872 0x148c21c824e844f)) (q (w 0x28e20a2c4b1028a 0x3a42078023134e 0x141e2804913b2 0x5144ba4049808e) (w 0x11c0248227000a 0x10e453241458dc6 0x93e2f9822782ba 0x18aa132c7771205)))) (q (q (q (w 0xfb45f382650f72 0x14206840f049e 0x103c5c88049028a 0x196a0a2c145081a) (w 0x79c3cb8649136a 0x11c44480f51206 0x103c12783ed028a 0x9960028049081a)) (q (w 0x247a18ac52511b5 0x147427e83af8872 0x1402389050a46 0x67e258819e87d7) (w 0x106626e87b512d5 0xfac01f8049033d 0x514002831504ca 0x10e41548af08093))) (q (q (w 0xfc291810507c6 0x222403487f4833f 0xc540a28049072a 0xaa443f4049800a) (w 0x1176291810507c6 0x12423589d907d6 0x514002831504ca 0x147c27e887e8093)) (q (w 0xa8c0028045051e 0xc54030838b156e 0x30320a2c049000a 0xfb407a882d1156) (w 0xf742068315049e 0x2aa44ad80c1028a 0xa9403083c50716 0x1240028315008e))))) (q (q (q (q (w 0x18641785f28093 0x516207840d0a02 0x93e28d89b71751 0x1a41278b190a3d) (w 0x1240a2838f072a 0x1242808bd2828b 0x51454e824f9462 0x99411f81f684cb)) (q (w 0x514127839500d2 0x1820a2c049008e 0x5120fbcab30bfa 0x103c1d74145941e) (w 0x93e559851d0a3e 0x12400285010a06 0x1fd21d7ca9d04cb 0x222403483af047e))) (q (q (w 0x5140248265072a 0x1494231824e828b 0x7da0a2c005028a 0x21fa024c0490a02) (w 0x217400281f78546 0x1402489f7028a 0x51621c820e8093 0x11e0248047000a)) (q (w 0x1261cb831b164d 0x15740028437007a 0x2c34291420f808e 0xa8c5c584b4849f) (w 0x1034207820f0be6 0x11c21b855d049e 0xb7453d4047800a 0x11e00280470812)))) (q (q (q (w 0x1402384691491 0x11e21b830e800b 0x1034207852b00c1 0x102c12f420f800a) (w 0xf640c981ed06d6 0x1aaa132ca7307ca 0x10e443b430f8936 0x13aa1d7c39700d2)) (q (w 0x9941d743eb86d6 0x83c03085f30a36 0x1f02030c40d081e 0x10e416d4265800a) (w 0x28c429182910be6 0x2caa030c1f700c2 0x83c3e041f7851e 0x1b042f942db800a))) (q (q (w 0x119c57b43af8872 0x1574002806105b6 0x19e43e586ae80c3 0x18d216dc00507da) (w 0x1fb2205c649136a 0x184590452182ba 0x166e00282db08ce 0x10845fa811b11d1)) (q (w 0x1aac21784490846 0x178430886790d26 0x2d22fec1bd0b8a 0x2aac12183cb01b6) (w 0xa8c0b0839101a6 0x21fc22d8b2707c2 0x34e011843913a2 0x17cc002852100c2)))))) (q (q (q (q (q (w 0x36e207840d0b36 0x36c53981a10bf9 0x103c20683ed0be6 0x143e080db800a) (w 0x13dc1ce82208723 0x19a432b842f0406 0x1b542fe86930d56 0xa121cec52304d6)) (q (w 0xa541f184390552 0xe740dd8285820a 0x223c2438a730342 0x148c233851d09ca) (w 0x36c03080050722 0xa9424385228723 0xe7606d806107ba 0x2c121e5c521052d))) (q (q (w 0x121e06d852300c2 0x57c2f9834f08bd 0x121c29183cb0526 0x36c1c8845d00c2) (w 0xe7400280611642 0xc6c449893281b7 0x36c21b803d00c2 0x22140ec851e869f)) (q (w 0xe4618d84370922 0xf41a78a2b01a6 0x184002840f008a 0x18412780db086e) (w 0x10243e0403d81b6 0x2a3a069c005007a 0x36e21c88510bd6 0x36c20480430375)))) (q (q (q (w 0xa12030c03d00c2 0x18401f845d08ce 0xf420480d310a2 0x18614987ba807b) (w 0x7c40c081b709d5 0x49c1bb8bb881a7 0x1d941d384530996 0x17144cc897d0f4e)) (q (w 0x1aac21986110bc2 0x19e4352830f058a 0x17cc0de80db8d26 0x10241f6803d000a) (w 0xfaa093c40f081a 0x8c05a41b783da 0x1cbc26586be816b 0x17c3b882c51006))) (q (q (w 0x17140fd8a4309ee 0x195c35584330c22 0x1a9433c812713fa 0x6ee002803d0d26) (w 0x4ec26684cb0d79 0xddc5fa87a71006 0x17842e281fd09ee 0x1a9421986790c22)) (q (w 0x19a401e86930d56 0xd1a0ddc0050376 0x290c10984f700be 0x10cc2f085c503f6) (w 0xf344fe86570d4a 0xf4355812706fa 0xa160dd8399000a 0x304428826b15f9))))) (q (q (q (q (w 0x25c21a3c00507be 0x1dac432835b06c2 0x7f410a80710852 0x19a430885e10b8a) (w 0xd1c53981a1023a 0xa145fe83b90c5a 0x6ec0028679024e 0xd5c54186f8824f)) (q (w 0x19e4061823505d2 0xb842cb82b10d4a 0x1a9433c8693058a 0xb6c01e80450812) (w 0x6ee0028127081a 0x1f0211ac55d024d 0x2032142c0050376 0x17ca16dc1270376))) (q (q (w 0x9ac5db41b7836e 0xc6424681831406 0x29cc1f284ad036e 0xf400182db07ce) (w 0x6ec14282350cd2 0x2c7a0c1c005024e 0x12b41b584eb03e2 0x20341f38a7307ca)) (q (w 0xf400181830082 0x6ec14282350cd2 0xaba01ec005024e 0xc7c210412785a2) (w 0x6de2368a488307 0x6ee21786db116d 0xf2093c439024d 0x6ec2c341b7836e)))) (q (q (q (w 0x110c25c83210032 0x17842e286a50f2a 0x1abc24a842f0d26 0x19a43bb8643036e) (w 0xf4171837d041e 0x1435586af0812 0x44e08988ac836f 0x25da0dbc1b704c9)) (q (w 0x1e2431641bb979e 0x8d633486570d26 0x14142cbe90cd1 0x83e107839700d2) (w 0x6da16dc0311265 0xf20dbc20f0fca 0x6dc13241bb8376 0x83e15e803c836f))) (q (q (w 0x1dfc30e41b7836e 0x1a44db826084cb 0x7bc5c24261872e 0x374130828483df) (w 0xe5c1e18069144a 0xf4002838f1446 0x13ac17882c281bb 0x49c15780290186)) (q (w 0x2ea412f84f903f2 0xf4002828f0326 0x29cc0f683d707b2 0x8ca014c1b701ba) (w 0x253a0c9c239003a 0x18b20f6c1fd0f12 0x195c0c982618f72 0xddc3eb864303da)))))))) (q (q (q (q (q (q (q (w 0xc3c35281fd09ee 0x17142f086690d26 0x10241f6837d0052 0x49c3f780050186) (w 0xf40db80dd07ae 0xa601e82bd008a 0x6ea061c4650185 0x290c32b40dd8052)) (q (w 0x64e0148a30824f 0x8d20ddc3c31311 0x2f440dd80950df6 0x2944154887f0daa) (w 0x30c01f80290326 0x64e002803d036e 0xf741ef80d1174d 0x1a404d80b883db))) (q (q (w 0x7409383b50486 0x4842f983690602 0x7b44fe83e70786 0xf400280c30326) (w 0xa44048029036e 0x2e60ce86068137 0x34c1798ba706a9 0xb545e8412786d2)) (q (w 0x8d600f82fb03db 0xda411a81271539 0x91453980c30be6 0x27f404d81931012) (w 0xf40db802901ba 0xa5c291409b800a 0x49e014852281bb 0x49c11ac10513c1)))) (q (q (q (w 0x37422e8bd10376 0xa400281b70186 0x26e01e809b0326 0xc0417b801d03d9) (w 0xa5429140dd86d2 0x30c04d80dd0be6 0x64c0148005036e 0x29d204dc03d0786)) (q (w 0x1dac31640c382be 0x26c002826b01bb 0x1610780290a46 0x1402481b7009e) (w 0xf5c1fe80448053 0x6dc002802914e6 0x247a014c03d057a 0xfc0218523086e))) (q (q (w 0x14014880c807b 0x29cc5ea80048053 0x2e7c34240058052 0x19dc418836c8053) (w 0x12623689ec808b 0x260a027c42f116d 0x7f4349809b86de 0x7dc35586690d0e)) (q (w 0x18da093c0050812 0x12c32e859f044e 0x64e0028127066a 0x1e0432d859f0c69) (w 0x2a5c30e41b7844e 0xfb43f086471356 0x294c22141bb8cbe 0x6ee21784950376))))) (q (q (q (q (w 0x14f20f6ca970fa1 0x10ac0f6826d1226 0x5745328a97101e 0x1ddc31c415d8fc2) (w 0xe8204dc80f0136 0x167c31c41ed86de 0x8dc04081ed03ef 0x116c22f84f90582)) (q (w 0x57404d81610526 0xfb40db84690376 0x259c21587528137 0x5761b784f7043e) (w 0x103c19a809b0325 0x140258409081a 0x167c31f409b824e 0xcd4332804b044e))) (q (q (w 0x26e093809b000a 0x2b2c333804f0d51 0x1419a84090136 0x119c290409b824e) (w 0x36a093c09b15ee 0x102409381bd07da 0x2fd416386c881b7 0xdbc46289670842)) (q (w 0x184434986a50d0e 0x13640de83ed0bc2 0x1024093809b000a 0x13ba06dc0db05c6) (w 0x1c7c22f857105e2 0x149423181db03aa 0x26c06d804b16b6 0x1e9a04dc40d000a)))) (q (q (q (w 0x52445c40098012 0xe7c13682c11272 0x1a1a06dc6930cae 0x24e4160869312ce) (w 0xfb4295851f03b6 0x49e04d80050812 0x36c0b0839108b5 0x1a4c343866906de)) (q (w 0x2d2c1f68437024e 0x36e00284090136 0x36c04d8b4b0251 0x2bba06dc0050812) (w 0x49e002804b086e 0x64e21b846b0f19 0x180a0dbcbeb0cb9 0x306c5a841bb801e))) (q (q (w 0xc6c5ea82db0912 0x49c5ad84371696 0x26c06d80050096 0x26e206840f0be6) (w 0x10e423082a914a1 0xf61c8803c81b7 0x195c1b7842f14ad 0xf434386690d56)) (q (w 0x148c3e08a310526 0x22201ec0050136 0x1d5c2f3408987f6 0x8145e680890a9e) (w 0x17842e28913040e 0x1aac219836f0c22 0x2d2c36a86570113 0xf435281290d0e)))))) (q (q (q (q (q (w 0x6f404d80050732 0x49e1678a68807b 0x7b632e88110cb5 0x2c405981eb0c85) (w 0x1bec1d680031676 0x76c01f82a901b6 0x18b41f1828f0cd2 0x80c1258a4b0182)) (q (w 0x19a4349826b0cae 0x26c01e8523051e 0xf604d85230526 0xcd429181db01b5) (w 0xfc002803d0096 0xadc33c403d8136 0x1994136865281b7 0x7ae1fb896683b7))) (q (q (w 0x83e0f2849909bd 0x1af20f5c2c703d5 0x57409889ef07ee 0x195c13581fb0e26) (w 0x17842e289fd0a46 0x1a4c04d8bf50c22 0x4c600286871262 0xdbc098804f0cd1)) (q (w 0x1434986870d56 0x164c18586e4809f 0x2242668bcd0f62 0x10cc1b785e10b8a) (w 0x1a940f583cd0d56 0x1402786870d26 0x2244fe86568113 0x26c002804f0252)))) (q (q (q (w 0xd421d8312809f 0x1b1c1f18a4f019e 0x26c00289810632 0x93a044c04f007a) (w 0x13e02780890136 0xf4002839b0be5 0x4144f086fa8113 0x7b433341058212)) (q (w 0x4a63b7864a8213 0x1b42098caaf10a1 0x28ec1d7415d895a 0x14044804103db) (w 0x19e2121c09b007a 0x90c3528835024e 0x26c18780890082 0x1060028687009e))) (q (q (w 0x1d9c067825702b9 0x1044c0870d1406 0x27f4027803d000a 0x41442840418136) (w 0x13c01e809b0be6 0xb4c16f8b828113 0x22435580050d0e 0x24c06e4105809e)) (q (w 0x9ac08286fb0262 0x104027808910a2 0x20345878522809f 0xf402780410136) (w 0xf404d81ec8083 0xf600280410096 0x14025819f08b9 0xf404d8523052a))))) (q (q (q (q (w 0x127400440058082 0xf6103852c8013 0x1ed431f87810c69 0x13e06d86868083) (w 0x22607980f10441 0x271204dc37513ad 0x36e13c82130f1e 0x3ce1cc88bb0f6d)) (q (w 0x8fc082c1fb1001 0x12a093c23b0cb2 0x1a7a098c12713b2 0xdec34a415d86e2) (w 0xdc41b7868a833f 0x4ba121c38303db 0x1420e412f800a 0x93e0858245882e))) (q (q (w 0x10dc12bc46b0e55 0xb0e2358506855f 0x2a62163c2f50045 0x266c3ac42d38a36) (w 0x18ba16ac37d078a 0x13c41c042db952e 0x1a241718c150dde 0xefc4dc862e85c3)) (q (w 0x249c1b8869f0262 0x50432283810d12 0xb8c60a868905c2 0xeac32242e18d66) (w 0xbc611f823d05d3 0x1914179c4710a15 0x7ec17882130282 0xa8c53d42f18d66)))) (q (q (q (w 0xedc45942fb8216 0x29b43b786548617 0x186c3ce86468627 0xc864078859063f) (w 0x196217dc2fb0129 0x250c2a543479486 0x15413e827b0afa 0x192430d811d0ed6)) (q (w 0x86c0fd81430b9e 0x13640b48953042a 0x23fc03483470a52 0x25408583ac869f) (w 0xd3c1ca82a3116a 0xfcc327434f876e 0x1bac040832086c3 0x972190c88d07da))) (q (q (w 0x188a12ec1c71346 0x7b4425437b8f72 0xe6e13c864e8723 0x1a621cec87d0d15) (w 0x2e8459443a18936 0x7b433e43ab91a6 0x249c00281ed8722 0xebe20089668723)) (q (w 0x3ce34f837501e5 0xfa21dacafb0845 0x141d043b9805e 0xcc0f943c39132) (w 0x14327436b86d6 0xf2e1fc83ef0cb2 0xf5e30080050c29 0xf6618484cb08fd))))))) (q (q (q (q (q (q (w 0x6d21f5ca5f0cfd 0x28ca1b5c57106d6 0xcbc40543f7878a 0x1d1428543fb872a) (w 0x102611f89bd07fb 0x13da1fec3fd0a11 0x45c02a440d86ea 0x153c26a8450822f)) (q (w 0x7fc10085350e42 0xdd43db440f89e6 0x105e31486990ca6 0xe3a20ec2b70c3d) (w 0x2abc28f445d8662 0x86610c868488ff 0x121e31f823b0ca5 0x74628981d10a2d))) (q (q (w 0x24c3e181010245 0x1242091c01d11f2 0x30c2f944998bfe 0x267a061c293052a) (w 0x256c1228a050662 0x148a149c2a507ba 0x1242f9419b8336 0x126208841305ae)) (q (w 0x1a6c34887fb0c55 0x188c414863885af 0x127623381628663 0x306a265c43708b5) (w 0x10dc43981b1029a 0xc6420383dd01c2 0x119c265414d8e1a 0x12ec357431982be)))) (q (q (q (w 0x133608687f6880f 0x274226ac0290841 0x126449c44f3886e 0x2e042f94499886e) (w 0x18bc25d86288a43 0x1acc40286688a7b 0xbde15e82f68abb 0x90e0f682431679)) (q (w 0x147a2b8c3e70095 0x165e392859391be 0x108406583370ae5 0x209433b457397ea) (w 0x179e1f5869a8b37 0x17ae33b804d0ce5 0x279a2fec6b51501 0x2f2c26e46018512))) (q (q (w 0x14a428346038982 0x1ad623686118476 0x142c284846f0a51 0x1b063d7869e8d7b) (w 0x1b1e3af81df0541 0x1a9c364c2c504e1 0x142c3ac811d0d8e 0x29e411d867b0042)) (q (w 0xdf430a85e30b8e 0x2a4a363c471013a 0x57c3f646db8472 0x17ca37dc4670df3) (w 0x17ca385c3530216 0x1c36392899d0ff2 0x44e21181130841 0x18fa20ec41d0c41))))) (q (q (q (q (w 0x100c5df473b8936 0x6342bd8591006e 0x258460245918682 0x2d41e44745901e) (w 0x5760ae8688816b 0x1b8a3a9c10d0a3d 0x25e43314767848a 0x18d452c86388f03)) (q (w 0xdd43c047898c7e 0xdd434f47818cbe 0xdd4327478f8d2a 0xfcc33f47a18c9a) (w 0x1eee48586328f4f 0x147408688a30489 0xc1a3e0c4370a3e 0x1cd416543078612))) (q (q (w 0x268430e42cb86ca 0x1cd633083098cba 0xe0c1c080750839 0x14144e98508883b) (w 0x1f4647386188f87 0x14bc31747e18ed6 0x36e0fd80da8fcb 0x25da3f5c23f0585)) (q (w 0xf761f683dd054a 0x1fd633d885f0d4d 0x2b223fbc23b13b1 0x18823fcc00501fa) (w 0x282437a48019672 0x3f458e842f1002 0x51a37ac7f9000a 0x51e4c7875f0366)))) (q (q (q (w 0x11ac11d82e70042 0x2b2410f831e85cf 0xb9c1d5880f0292 0x1407e804b0dea) (w 0xb9c235817a863f 0x1407e804b0dea 0xa720bdc021063e 0xb9c1d5817b03be)) (q (w 0x1407e804b0dea 0x12c37a831f1512 0x17f441f823482f7 0x140af808f0db6) (w 0x285211ac23f08d6 0x512048c3bf0122 0x516002804b01fa 0x1cac14c84f91091))) (q (q (w 0x3f41138145046a 0x8fc025846b000a 0x8fc4ec40fd82f6 0x2a720bdc3c5028b) (w 0x10e422c82278546 0x8d607e846b02f6 0x1df214cc3cb0c99 0xb56002871505aa)) (q (w 0x186c18fc2990f71 0x57c1db82d50797 0x8d407e817b0292 0x11ac11d8146846b) (w 0x11ac11a87ec828f 0xb561db83fc846b 0x17f61f682c114f5 0x1ac236dc52911fd)))))) (q (q (q (q (q (w 0x1bd65ec86ad0fea 0x14123f6c005033e 0x1b6c29487ed0782 0x1fb611a800501fa) (w 0x1a8c42b85fd0c1d 0x2c6c2f58bbb0ee6 0x289c33d45eb9112 0x17ac35686b10d4e)) (q (w 0x1444486f5033e 0x8d407e87ed08ea 0x19d43a0868e8bd7 0x17e454e45fd8d42) (w 0x121c39e460f876e 0x114c39380810ca6 0x5a41fc83a71152 0xf1422346f5858a))) (q (q (w 0x132437a8629088f 0x17ac23887ef01fa 0x1bd600282351086 0x2dbc11d820d0fe1) (w 0x226c331851704d6 0x2f0c309473d87f2 0x1e5413e82b505ca 0x133c39e849f0a2e)) (q (w 0x8d426483f909a2 0x29e43a5865085cb 0x1344172884289a3 0x8d400284c901fa) (w 0x19445b78bd685cb 0x1a341db850b0476 0x17ac23880fd05ca 0x1af2172c2350992)))) (q (q (q (w 0x17ac23b44d18782 0xfd41bc895e8c27 0x152c29680270346 0x9e2c385890a92) (w 0x1a122c4c28d11e1 0xf1c1e0862b1342 0x4ec2c584f68d7b 0x7a43518581085a)) (q (w 0x84c5518275034e 0xb5c0fd829f0542 0x8ec3158655023a 0x177c2e18169047e) (w 0x142c002869b08ea 0x1a6c33b86bd08ea 0x1af44d841a7800a 0x1af6002869b0cee))) (q (q (w 0x270409d81a30905 0x7a4183857d0a92 0xa843ba827704ea 0x1f74038806b053e) (w 0x19542a0811d1496 0x1af411f823b0c56 0x1434d81a70d52 0x18342ef85c302d2)) (q (w 0x1ac43a586908347 0x5340c985f2834f 0x24602580910bd6 0x1ada0a6c10d123d) (w 0x19020c9c3bf05ba 0x10e439144838f8e 0x120a35ec4690a93 0x1c8e32a848383f6))))) (q (q (q (q (w 0x1f1a39ec6d30326 0x10e432084fb03f2 0x13da39ec73d08d6 0x20943d881a3087a) (w 0x167c320817b0d0a 0x7f439e869106ea 0x68e002869b0cce 0x17cc21c8a9508b1)) (q (w 0xa340b08231011e 0x29aa047c02d041a 0x1ec41588045106e 0x204160811106ae) (w 0x281c1b684230842 0x1a6c34883ef0d0a 0x5ec24140458e7a 0x2662022c0450caa))) (q (q (w 0x1904127835111ee 0x115c0af82310a46 0xb4106828d011e 0x1cf40d18045047a) (w 0x2b14320402d800a 0x195401681a6808b 0x1c3c612408f8e7a 0x1a44047823d11b2)) (q (w 0xb4294408f8e7a 0x1ec090402d811e 0x8c405e80bb01fe 0x23c163874c811f) (w 0x24c11e820d0d6e 0x586001869a811f 0x68e1e980d90d99 0xfbc35885890d21)))) (q (q (q (w 0x86c25481a307e6 0x7fc100899912a2 0x177c2e1821309ea 0xdb60a0820d0c1a) (w 0x1a6c00284d10095 0x190401686a306da 0x86a1b6c23d1736 0xdb4391443d935e)) (q (w 0x3de18280f686db 0xdb222bc58100a9 0xf14285436d952e 0x146c54d84768907) (w 0x236447c850b0a52 0x1a45218655047a 0xdb401685ab072a 0x10040b04589878a))) (q (q (w 0xc2a0b0c4a507da 0x1e640b044a58126 0x1ac425286910876 0xb41e2823d0a16) (w 0x58458d880282c3 0x1a4433b86a30d62 0x586016836d094a 0x18360028a190d35)) (q (w 0x1a4433b86a302c2 0x5861b6802d094a 0x19dc016860d0d45 0x14a446c44a586da) (w 0x1f7a252c4a50c1b 0x183416989a70046 0x1a4404988f901d2 0x8f41e2836d094a))))))))) (q (q (q (q (q (q (q (q (w 0x15040b0c16111b2 0x1506002869a894b 0xf141ca80690949 0x162450c8690894b) (w 0xb435187950d52 0x1294158836d0cee 0x53c11f86408b13 0x29b429487130a1a)) (q (w 0x1a8c2c4869b000a 0xf140b08655005a 0x58421687d482c3 0x58601686a3094a) (w 0x24c11e802300fd 0x1a141b6859a80ff 0xb40b0804b0d36 0xdb627c89fa82c3))) (q (q (w 0x6c621b81b10931 0xe641f78541157d 0x12963c685f68933 0x187a205c40b0cb5) (w 0x2cfc1d18765010a 0xf1405b450d968e 0x275c32440b780f6 0x17ca2a0c6710c3e)) (q (w 0xeb209fc8b1027e 0x238432445899162 0x1f74327459b8c62 0x1b360b0862a8c1b) (w 0x1b52391c16105ad 0x1cf6021803f048a 0x18023c6c7d10c55 0x140984601841a)))) (q (q (q (w 0xf6621983d88263 0x1d0a097c613025d 0x1d2c0794107820e 0x10ce216860281e7) (w 0xaea286c3990a19 0x243c20f42bb870a 0x68e00381a2883f 0x1a02301cbc511f9)) (q (w 0x14ca309c673102a 0x1d0e49684430276 0x48e11c83bd0245 0x14521dec3ff0c15) (w 0x206a1ffc4c704f6 0xfbc335865f0a4a 0x15d42b5460b87e6 0x1084065833706ce))) (q (q (w 0xf4402d80d917e2 0xae432d860b07a6 0x13644f98381056e 0xeaa19bc65d06e2) (w 0x108c07a826b13ea 0x4743b587ff028e 0x19740bd861d0042 0x10dc11a8661104a)) (q (w 0x23fa2bac65b0cd2 0xfcc32f866b0a4a 0x187408e842307de 0x11ac412865d02f6) (w 0x5244e2460b8cd2 0xc642658647101e 0x11ac00282350cd6 0x1e5430586608f2b))))) (q (q (q (q (w 0x1872305c65b0cd2 0xb04084817b0ffa 0x182c333836508b2 0x196c334846b0aea) (w 0x104420982808213 0x12240cd864709f2 0xcc19983271486 0x14ec07483e900d2)) (q (w 0x197c30e893f145e 0x20ec50c86650ffe 0x196c40b865d0cc2 0x199c52382b115b2) (w 0x1aea0cdc663149a 0x191c13b84330e86 0x1cd43b5898d14f2 0x16d42f885d10c3a))) (q (q (w 0x2f94319819b152e 0x198c3338a4d0f06 0x12c1e283fc8337 0x66c140c23f000a) (w 0x28dc412865a8823 0x10441408661047e 0xa04241865c8503 0xa0611f841108e2)) (q (w 0x12c33083370335 0x2d9c2b888a4866f 0xedc56d843b0636 0x1c7453d4411866e) (w 0x2ef4216851307da 0xcdc331866b0822 0xfcc446866a8823 0x15c620886610cd6)))) (q (q (q (w 0x86a190c5f90641 0x13d410081ff0346 0x294c4cc82130952 0x25440b485f10ba2) (w 0xff22bac66b07e6 0x1c76319860b8476 0x19842b883b70aea 0x104633183370822)) (q (w 0x294c4ca87d90435 0x15c638e833702d2 0x18cc238823b04e1 0x1cbc03180830e42) (w 0xb1439b839f074e 0x187432d802107f2 0x17442b883c50782 0x19ac19b85b50be2))) (q (q (w 0x104432f8adb0cc6 0x18c208873080c7 0x18c002819a80c7 0x1bac04080a68107) (w 0x66c1f684228337 0x47400b8a190cbe 0x196c31986630c3a 0x19845b4833714ee)) (q (w 0x191a0cdc063000a 0x14940cd88d913e2 0x18cc031833716d2 0x11c447f87808337) (w 0xcdc32380830a4a 0x66c03180050cc2 0x9c62928a348107 0x199c14087ff0c39)))))) (q (q (q (q (q (w 0x20c53c865b04e2 0x18e19b80630336 0x1fa041c1110fbd 0xf043f1407f877e) (w 0x1444165419b88d2 0x5ec57141c5838a 0x1e0c319428180c6 0x8f43e48b688597)) (q (w 0xa06031817b0502 0x16d42f885d11315 0xcde52982810c3a 0x197c44e83ed1041) (w 0x1984333809b115a 0x1db40a1800514ee 0x203c0bc83ab04ee 0x70c0848a790c8e))) (q (q (w 0x16d42e882650ed6 0xcdc140861d00c6 0x5e4504865c82f3 0x1972132c61d0387) (w 0xefc32f8179141a 0x992140c65b04ca 0x191a132c281078e 0x9940318463147a)) (q (w 0x27c40a286328503 0x70c30e828104ca 0x1af4084414580c6 0x18cc0d48b5300c6) (w 0x17443c18a430426 0x199c0bc865d0be2 0xb2a084c1fb028a 0x191c0a28667055e)))) (q (q (q (w 0x424031842f0cca 0x9962a687c08387 0x199c0bc88150cb9 0x70e32d81c3028a) (w 0x1682140c529119d 0x70c18482af847a 0x5e403181090c8e 0xeec52e865e8597)) (q (w 0xabc30e865d0502 0x18c08486470386 0x143358179028a 0x18c165866080c7) (w 0x42620187e880c7 0x5e639b84d313c9 0x35202fc05f12e5 0x126c31441038206))) (q (q (w 0xa0624d86748387 0x1eca165c49b0d05 0x1a3a184c04b03da 0x242c03143378936) (w 0x1046292890a8807 0x139c14a834d0be5 0x14944ce86e30a3e 0x17e4444451188c6)) (q (w 0x226411d83208ae3 0xb2c1db883d0a16 0x91c2b881c30c2e 0x1c4a2b8c88908e2) (w 0x286c0a488a703b6 0x10ac3f7847b13d2 0xdd41f784f707a2 0xcdc00283a11112))))) (q (q (q (q (w 0x76e0fe82470ae2 0x22646058571066d 0x126c35041db83b6 0x76c2cf873a88f7) (w 0x15c61fc889883b7 0x117a2bac1db0289 0x11822dac46702be 0xc3a230c22d0872)) (q (w 0x144644484930a22 0x5122e8c6fb1111 0x144444481bf1216 0x164a0a2c30f0ba2) (w 0x6fe292851d069a 0x124c29284e70aea 0x1446444830f08c6 0xcda2bac3c50e3d))) (q (q (w 0x229c231874b0b0a 0x22242888899028a 0x11ee23d8145861e 0x144644485250ae1) (w 0x11ec16287ef08a5 0xc241654571828a 0x13d43b24309828a 0x236428885d18426)) (q (w 0x11ec1cc81410612 0x18244c543098e76 0x70c2e0849b0282 0x1cec2b880110612) (w 0xe8443688628613 0x22240028525051a 0x76c031847b058a 0x1bd443183a08ae3)))) (q (q (q (w 0x15c444c85fd07f2 0xb8c0a287ef0936 0xc2423d82c50732 0xfe41f783c28613) (w 0xf0e23d82c510c6 0xe84002874b1131 0xc2618488a70786 0xd3e23885f9069d)) (q (w 0x53c3c386fd0449 0x12c1db87ef0e76 0x11ec1848337028a 0x1444c8791114e) (w 0xcdc1718889069e 0x51402580050612 0x18c15387988787 0xedc002860b1216))) (q (q (w 0xcdc1e181450096 0x23c031447b8612 0x183c1db890b153a 0x12c23d83c31112) (w 0xc2419b8145000a 0x2a744d082ca8787 0x11ee1e183a10386 0x2f405d810112d1)) (q (w 0x23e411e80930046 0xb8c444847b0bf2 0x70a23dc309066e 0xedc1df82cb1342) (w 0xf0c1d08309066e 0xfcc4fe88988ae3 0x76c031842307da 0x70c1e183a1023a))))))) (q (q (q (q (q (q (w 0x76c15186b683b7 0xc2419b857108f6 0x5042fc873a83b7 0xcdc3f78889088a) (w 0x1f72222c1450612 0x76c4538445087e 0x2dec392813e887f 0x1e44381413f8a4a)) (q (w 0x1fbc27b4445914e 0x11ee45381fb028a 0x1f0c22285251131 0x11ec1b882cb076e) (w 0x76c453843f03f6 0xc2419b83c30742 0x73c22741db9112 0x76c18741cf88a6))) (q (q (w 0xb3e16782f683b7 0xbde15081df09d9 0xdf402589a10741 0x1c6a184c30f028a) (w 0x22240ed82810782 0x77c3bf43c3861e 0xa04237849309d6 0x21ac187888903b6)) (q (w 0xf0c08e83370a22 0x77e18783090596 0xbbc4f089570729 0xfb41f98a7b0742) (w 0x22641e0809d113a 0x22240ed828114ee 0xc2416581df061e 0xf040ef82cf06ae)))) (q (q (q (w 0xc3c23783090596 0x77e0ed82811112 0x22242378a3d114d 0x70c0ed8281078e) (w 0xdc43de830f03be 0x1fbc165804b0742 0x1cea165c145061e 0x76c14089f107ee)) (q (w 0xc3c16581df0386 0xb2c51f88a68597 0xa0418781df0386 0x18d20e1c88903b6) (w 0x23c3c441db9332 0x266431e87bb0c8a 0x149423881c3078a 0x23643e4850b146e))) (q (q (w 0x18c2047c3c5047a 0x70c19c81df9332 0x77a140c08f078a 0x13243a0864d0bf2) (w 0x194414085250cb2 0x194c21781c30f92 0x77a140c08f0c92 0x70c14082cb847e)) (q (w 0xb2c51b4281811e 0xa060e1808f0502 0xa044bd83b70795 0x192401086c88597) (w 0x142c1db83c10c9a 0x77c23882cb0ca2 0x173c2d985ed0386 0x15f20efc2810c36))))) (q (q (q (q (w 0x263409d80550a5a 0xb2e08e849f132e 0x194c26c81c302d2 0xa0430d85cf0b66) (w 0x77e14081df0482 0xdd41e8847d09ed 0xbbe21b8798859f 0x187a184c72d00c5)) (q (w 0x1862187c66d0c2e 0x2f6a1e1c6370c2e 0x39c12f43f78986 0x1ac43c1864481cf) (w 0x10fe3c1863e84bf 0x1c4444581a913e5 0x17a42e686370c76 0x111621f84971562))) (q (q (w 0x113e34d89a10d99 0x2e6a229c46d0e55 0x3d60b080f50476 0x97223dc95704b9) (w 0x71a23ec9571416 0xcd44238a731416 0x2afc21144c389f2 0xa9c1ca44eb876e)) (q (w 0x5844ab84eb0a23 0x1b3408e8335000a 0x13ac23e84c289d7 0x11f6366816109f2) (w 0xc4c0d389010e91 0x1ac423e87990caa 0xc320d3c335000a 0x27c432843138b1e)))) (q (q (q (w 0x19140a0887a88fb 0x10d4353842f08d6 0x18f2261c6ad0d62 0x11a423a84b9158a) (w 0x222423484751812 0x1904444899889d7 0xb2a275c4eb08ea 0x1aa42e185df1112)) (q (w 0x5a423b45718d9a 0x19d22b8c4eb0ae2 0x23ea2c7c6730972 0x2ad42e0c09305a6) (w 0x1a3429d80691486 0x252c3ed82b10f5e 0x1a5c313823f0c26 0x163c3ff87ef0d4e))) (q (q (w 0x170432945e99636 0x1a3c29d80691486 0x864158894b1432 0x18a411f88150fb6) (w 0x17a425c84350d32 0x4bc3f7858f0ffe 0x15c6275857108ee 0x1a4221ac4350d4d)) (q (w 0x2041f684990dd6 0x1d8434280a70846 0x190408e8017085e 0x166a00bc6cd0cee) (w 0x18e40c9853b0b92 0xac43ff87af0c32 0x10bc40a87db0c6e 0x5c3bb863b0c6a)))))) (q (q (q (q (q (w 0x15c4444846b09d6 0x19d4470863e802f 0x11ac27580170d52 0x21ea00bc5711112) (w 0xe540a08069042e 0x297c341863f078a 0xef40e240a78d52 0x1774053853d0f96)) (q (w 0x1ab4263863f0c12 0x112c47586a9000a 0x13ac33a84b1111e 0x29e00b857108d6) (w 0x29c23584bb0089 0x5c00284c30ae2 0x1a4404d8654802f 0x1a02053c6cd0d36))) (q (q (w 0x12ec34c41c58432 0x1d2c24342178d36 0x253447f85070d1e 0x12ec00b81691412) (w 0x12ec21f850f0a52 0x261210cc50f0a7a 0x8641e383bd94be 0x85c2008b7e890f)) (q (w 0x1a3c24387f70bd6 0xef2200c4bb1636 0x10fc58d84010d7a 0x5ec21f43bd8976) (w 0x12ec10c83bd129a 0x143c3f142199636 0x3d428343bd802e 0xedc16b8529034e)))) (q (q (q (w 0x5842878017077a 0x27cc10b40f58432 0x1d430b8667066a 0x3d44a682190d9a) (w 0x69e3dc86cc81eb 0x3d435882f90d99 0x9ac26d8738842f 0x86608e829f0542)) (q (w 0x5c2c242d7842e 0x71652f81c485f3 0x189c07a82d70869 0x85a16bc2170972) (w 0x100631e83bd8f06 0x85c00b84830389 0x121c54b858e890f 0xb5c10b8401047e))) (q (q (w 0x71410b42d78d42 0x71454b8674838b 0x12e410c8629088a 0x3d410b8435000a) (w 0x120c11f843e838b 0x5c10c8629038a 0x85c25c80f5086a 0xb5e17c81c585ae)) (q (w 0x1b0a17cc3b70a21 0x2e7c3fe40498092 0x3d457544018c42 0x8bc0d989fe886b) (w 0x57c11d875f09f2 0x109a117c98f04ae 0x4742f584279176 0xd940e2817b0c5e))))) (q (q (q (q (w 0x3d433d82d7042e 0x1ddc3564435886a 0x85c07a84350c8a 0x10fe11e8482886b) (w 0x1892222c7ff042d 0x85c22286230f5e 0x10d421f800505ae 0x1fec3384445802e)) (q (w 0x10fc222861f0cde 0x10d400282d7002e 0x244402d8008888b 0x19c41f787a307a6) (w 0x17d4336866f0c6a 0x1e5a004c6750ba6 0x18ea0f3c1e7092e 0x79e0f386390f5e))) (q (q (w 0x240f387b30d05 0x13e405887a48013 0x95c0af822f0792 0x2410b40b18fee) (w 0x3d41c88435000a 0x71416b84450162 0x5ec3114009802e 0x125c27187ff0c72)) (q (w 0x57e347866f06ca 0xd940bd84e30c75 0x79e34c84970ce2 0x4743bd826b0e71) (w 0xd940f38625073a 0x1e840af83750ce2 0x2400280f50722 0x85c0e282d7086a)))) (q (q (q (w 0x1ffc312422f802e 0x150400287af073b 0x85c21a8009000a 0x1ecc33f4445845e) (w 0x8bc22287af03ce 0x85c0e28435000a 0x814463839e83cf 0xfbc16783d1040e)) (q (w 0x16dc3248671040b 0x1422581e70cea 0x8bc0e284350012 0x79e3d9867c8013) (w 0x8bc004866f02be 0x2610b81c505ae 0x186a0afc1e70cdd 0x81431241e78f72))) (q (q (w 0x81620b87b70b5e 0x21408e80a90ef5 0xfbc0fd82ce8153 0xabc3dc8618840f) (w 0x18ec1f782070c62 0xef431f8645000a 0x8be00481c501ea 0x30c11d8a851091)) (q (w 0xfbc05486248187 0xe4454b83cb040a 0xb5c22580f50b46 0x8bc061800505c6) (w 0x81600b81c50012 0x2a431482070c49 0x8bc102823f000a 0x8fc1e58017038a)))))))) (q (q (q (q (q (q (w 0x71400b80c3040a 0x5e117800905ae 0x14a4468885b0209 0x8bc00b86b50cb2) (w 0x5e00481c501ea 0x2a5c34a82190c45 0x5c07a82170012 0xef431c400985ae)) (q (w 0x2616b80170012 0x1ac200bc7730d61 0xb6a054c6ad0eee 0x1a242f5869f1342) (w 0x13da07ac0a90c8a 0x17ac0fd842f0f1e 0x3d436d8a790cb2 0x1ab4054864508ea))) (q (q (w 0x2a400b867a8153 0x1ab435884970012 0xec40858094802f 0x1ac204ac3b714f6) (w 0xb8433d40a98e7e 0x416178825e81eb 0x5c21b87990805 0x2c2a0e2c43f08ee)) (q (w 0x3d40e2808f1576 0x3d41e28104838b 0x262a082c1c50cb2 0x18bc30a85c70bc6) (w 0x4163228141020a 0x26520e2c3e50b51 0x12ac10081ff087a 0x8160a089990426)))) (q (q (q (w 0x1a2430a85c70bc6 0xa2c2f942078c8a 0x255c1b4825d0c02 0x85e10683950602) (w 0x50410b82b11329 0x85e237843f0782 0x2c2a10cc8991331 0x10fc00f8219042e)) (q (w 0x81c12f846f05d2 0x259a00fc1050c8a 0x1ec4158842106fe 0x81e1f9869a820b) (w 0x81c1f9804d0d2d 0x85e1e38104840f 0x235449683050d75 0x2d3c11842198192))) (q (q (w 0x82427b422f96ca 0xfd45f8425d8862 0xd7c1f8842084bf 0x14308801e859f) (w 0x7c44185ea85b7 0xc6c0e242e1800a 0x11ac02582e109f2 0x1400f85eb05b6)) (q (w 0x10fc363862e838b 0x71423886fb0096 0x1f720e2c005003e 0x120c0108181026a) (w 0x1400f81f108e2 0x1ab444c82ca83e3 0x2e72165c5c70bc6 0x292c33582cb095e))))) (q (q (q (q (w 0x5a40f8823f0c5e 0x7c53984d90cb2 0xbca0f8c005038a 0xb2e002801f0782) (w 0xb6e15e807d0729 0x7c41e082cb047e 0x7c600283e7003e 0x1fe41e383bf0029)) (q (w 0x7c0f886890262 0xf1c00a41f1800a 0x4c40f886890122 0x12fa00ac005003e) (w 0x540028335038a 0xd8c13b83d4802b 0x10a43b7807106be 0x6842f180851486))) (q (q (w 0x252048c11d0946 0x2443ac8695044e 0x1ac4317837d0cb2 0x6861e089b08123) (w 0x7141e683d70121 0x140f8801514e6 0x5ec42686a68123 0x542518091078a)) (q (w 0x71432c81f10d62 0x259a00ac005003e 0x1762048c3d11196 0x15dc5a041c5800a) (w 0xb2e21b848a83e3 0x54a0a6c3db0299 0x1df43bc834509c2 0x1d6433d82c5010a)))) (q (q (q (w 0x171c30a837d0782 0x54e353862f0cb2 0xeec1e383910fc9 0x1a7a170c68901ea) (w 0x47405442e99432 0x1a9c174801507ba 0xdf43ac83c10cf6 0xf1431781530d8e)) (q (w 0x2572054c01f05c2 0x5414983970636 0x5c1b28437084e 0xf0433d83b70d62) (w 0xf14317811d0152 0x524430401785c2 0x196407982350996 0x2a423580170d8e))) (q (q (w 0xdf41e287590c5e 0xd1a00bc01f05c2 0x2aec00b839300d2 0x102431740a9802a) (w 0x2a418d8b6682a7 0xd1a054c017002a 0xa4e00f862f0d8e 0x7c00b80690812)) (q (w 0x7c00b840885c3 0x27042c588cc85d3 0x7a42be85810276 0x7ec10982a10eea) (w 0x1b1c14f865904ea 0x18bc149811d00d6 0x178c054869f05d2 0x7c26c81690b8e)))))) (q (q (q (q (q (w 0xd6425083228153 0x15f42bf854b0a8a 0xe540f483070562 0x9d413b82a10eea) (w 0xa4c14f821300e2 0x178c30a869f05c2 0x1ab426c81690b8e 0x7ec00b811d0152)) (q (w 0x7c31786c70cb2 0x1c400a8bdc80e3 0x7c00b8409002e 0x57417487e480e3) (w 0x7c03886890262 0x11d407a4071802e 0x49c28540a9803e 0x2a60548017003e))) (q (q (w 0x54a07ac8bb0209 0x11d433d80170ffe 0x1ac400f80a90db6 0x544c3412780e2) (w 0x1a9c21680a9002e 0x5603886b10946 0x29e42c3803d0cb1 0x1f6c33d86cb0256)) (q (w 0x22ec38883d109ee 0x5434f878f0d82 0xdf400f85c70bc6 0x10b409386950152) (w 0x5603886b10d4e 0x1c400a846b0fc5 0x108a00ac01f002e 0x10dc497401793f2)))) (q (q (q (w 0x1f7c08085e4803f 0x2a8201ec3c511f6 0x10dc3ad40719162 0x188c50b86248153) (w 0x116416080a9000a 0x148a093c46b086e 0x26c1bd83ed1416 0xc7c093846b0152)) (q (w 0x11ac21b82570152 0x2184327412b824e 0x2a4002812b0d16 0x10dc12b845b0292) (w 0x19c2093c12708d6 0xe7c3d882b707de 0x10dc22c82c1000a 0x19b2095c50f0722))) (q (q (w 0x14095867f0f5e 0x1684287839102be 0xc5436680a902f6 0x49c04e846b047e) (w 0x6b4378848a8153 0x1b1414c8512824f 0x4c61cf815e8257 0x10dc22c82a90b51)) (q (w 0x13bc0ea851e82a7 0x126c186415d88ca 0x10b45e241ad8ab2 0x44006817084af) (w 0x175405486da8527 0x13643b98a5f05ae 0x95c2ed846b0946 0x174c024852885af))))) (q (q (q (w 0x136414985cd05ae 0x5ba149c2570bb6 0x173a0b7c011001a 0x5bc2e687f71056) (w 0xa4c2ef85250bc6 0x5be12b85db001e 0xefc2e58a090ba9 0x173a0b7c16f076e)) (q (w 0x4400781930efa 0x1752149c2570bb6 0x3c23588ff014a 0x95c2ed816f001a) (w 0x177a052c2930b96 0x341db871f02e2 0x95c2ed816f0022 0x1752008c0a50b9a))) (q (q (w 0x24742e9801105d6 0x176c006801302de 0x7142f1400d84ae 0x4c1d38a0707f2) (w 0x3600685d7001e 0x1782007c46d0a91 0x10dc252400d801a 0x2cd4334401188da)) (w 0x29623e863c8027 0x36e31c80db0c99 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1049465171914481850),(2,2089179),(4,136905305702511),(5,884741),(6,7),(7,127008023060649),(8,1058472919515340958),(9,136351925583923),(10,17047691390),(11,1513271052548505632),(12,1459212463857270853),(13,3136270773695704776708),(15,1085496718316462281),(16,13423018121),(17,13423149193),(19,3623994970504300025465090295826789875994116100),(20,1080980472223924305),(21,8523669583),(22,1121528264113987696),(26,13691617436),(27,14942214005766452543494),(28,47832917008409),(29,8523669551),(30,9187446939737511895176),(32,70729539901752157729030229),(34,131952670539883),(35,129208187412681),(36,9408961000907109638313),(37,136904634491092),(38,8523751527),(39,136353670561861),(40,62129789821001),(41,7248076835),(42,1369155862324903968),(43,17114316832),(47,10182981076688318988309),(48,9408663732542290206870),(49,16711630906),(56,9408879927867479539865),(60,10182981046451145187346),(63,75263565325835445680275609),(65,9187446923242824073249),(67,62129789829167),(68,30239925477407),(69,10256632915856673923090),(70,10256777031044749778962),(71,9187564044874709131417),(72,2008191310995173536015151234433028),(74,9187446939738518765720),(77,50033617985561),(79,8486321991167827730473),(80,423386199433158681),(81,1058467972921122975),(82,126456052383846),(83,9187559532479055839344),(84,1148554809949610153),(86,990909029164458135),(87,75264192600717190279798952),(88,5050914272654343815392245008752809),(90,4401812786409674590713741585858708),(91,75263491304648328705392776),(92,77077654923438652522873004),(97,77078208523943437877567657),(105,72846340857881498182033544),(109,963870387090743382),(110,16644243518),(115,7010605014608973611157),(116,118761551593629),(121,1144034157958455321),(122,628943665698264139458998362197),(123,698225688244972562650849574933),(124,69822679760927),(126,1121524964774281385),(127,7969853728537095381128),(129,119857237680279),(130,8560262138227971514453),(131,17114063003),(132,8523571231),(137,279802860332555514472531279876),(139,11216124824165613281305),(140,6308470809),(144,10805821596),(145,968384433085554841),(146,10805805208),(147,15772434597),(148,954863182198325270),(149,963870384339140667),(151,8855491125801930940616),(152,7896161336626162319430),(159,1148554810352132283),(162,15705366637),(163,1121523313090568328),(165,56627667738659),(166,1044962122311393471),(169,1080993118756331724),(171,10846928735012546469922),(172,10847144907794660253730),(173,67405768890801585246396599),(174,77380661380308376802107567),(175,963886881912307794),(176,136905305038960),(179,70126183868684796863742088),(188,69825901379663),(189,1121523315103834265),(193,6308864069),(197,1153058407294886057),(199,60452526489191761144406070),(201,1121523315238166681),(202,594281345077744705445953872008),(205,9372067517708566700233),(207,1144046262184230998),(208,1121513418694000809),(209,15620274852791831465469967615788187654),(210,1342130966160039973),(211,136905304703070),(212,3136257261247286870022),(213,97318457401512),(214,1769974582175432779),(215,1053964920902049951),(216,1058472919582687418),(218,9445818460806795608232),(219,116560716169300),(221,193134968324319696343904960528),(223,1148554810352083131),(224,62129655570479),(225,1917037),(227,855786745484386458),(230,90068884536773368699199514),(231,56631426072623),(232,8523595823),(237,109962437951560),(238,463918595274367017),(239,9187564044874709123126),(241,4161118249),(243,100065759445046),(244,11216124826914795126824),(245,56630687998031),(246,119861130461267),(247,8892186428074263658665),(248,119687567117331783479476250),(249,97318457409704),(250,131953275027628),(251,117659019165755),(258,382828509388652548),(259,1080990369036886111),(263,62129789820973),(264,1144046262183968822),(267,75264192465568511407349845),(268,1104010762571534303660703532665869193321693188),(275,118761551618200),(279,69823066997088299727077529),(281,72846340749794557503545480),(282,1121524965579645097),(289,69521278372144196822482964),(290,122609909481630),(294,3959767066),(295,122609909481623),(302,5503410211),(303,745503),(304,16644243550),(306,1153061708111863994),(307,149742188193616512539712136254334768824324),(312,1148554810351870121),(319,1679549),(320,9187564044874708885558),(321,8523309087),(322,16644522004),(332,117659958763574),(343,1121523314298642585),(345,46734747738185),(349,445904197570379847),(353,1153058409308160169),(355,128106460676233),(356,129208187412678),(357,129758144553130),(358,129208120066218),(359,7584047183),(361,636378257441902125869734109334),(362,9372067503963463155881),(364,1080990364607701016),(365,972894630990545048),(370,75264266333618397846036587),(371,9187518998431061581976),(374,118761550553143),(375,129208119943351),(379,1153054011597389856),(380,1121521116215156884),(381,75263565330337395972964503),(382,118761685246007),(383,1053968768856744030),(387,17780270328602092265278209970992627716),(388,136901681283199),(389,1121514519011041430),(391,954873082366459963),(393,1463728158246797387),(394,1148554810352263352),(396,1085496718316200105),(399,117659958427673),(400,616566985277810478990073602175),(402,1153058408100077721),(404,100065759371318),(405,8560329694978141315230),(406,207990551174764108690074157060),(408,963862689435492438),(410,136903896236219),(411,128657222639702),(412,9445854494552153727129),(413,62129655504975),(414,8523489359),(418,3800452665382795665433),(423,628948804481543224874180722857),(432,981884782848499766),(435,12396716465226540220488),(437,77380144830928171855888552),(438,8486524692189158899862),(445,117657945489494),(450,5839167493),(461,981884782848458815),(462,981868289234518089),(464,128657491075162),(466,963886880704323638),(469,139650460467263),(471,572007186294284358),(474,128653061865566),(476,121510666272941),(481,954855490180309032),(487,33249445018061266142060594),(492,486447590541058127),(501,981901274583351369),(507,118478899786350502980222982),(509,9187451444438664585364),(510,1144051209046786217),(511,8523751471),(512,954873082366795860),(513,139654688358568),(514,69824827506767),(515,1117024657506951275),(517,7379535399081344901192),(518,53882177380402),(519,2576121058887790167222795884347396),(520,1157562009606488123),(522,139652943790294),(524,900812292035035244),(526,954873082366566482),(527,274851404030367041795370647558),(537,62129655570511),(543,1121523864859762841),(547,1121523864859648153),(548,6577299529),(551,1121528263241236565),(553,1040455772226904233),(554,14462751801482010001480),(555,1783487028042989600),(558,1067474072463122637),(560,1040440378393026711),(569,1053959971824083030),(573,855786745484214421),(575,1153061706232447158),(583,8707921672961711890605),(588,131948912304215),(590,8892380109246989451431),(591,876589),(595,16108069021),(598,132507057873052),(601,7382818854),(602,15772197034),(613,129208187412646),(614,118210789105823),(616,1144051208845598904),(618,1080980472224006228),(633,129208187412683),(646,69520614145209362740338770),(652,69825901346863),(656,69823805015468935696679070),(662,1751918947952803844),(663,5704925209),(664,8523571280),(665,1769933346462285828),(666,1787947744971767812),(667,1805962143481249796),(668,111063963566259),(671,2292105426830165765949484571869188),(673,14315015698961427202052),(674,14499483139698522718212),(675,14794640053176776130566),(677,14351918195407746891782),(678,1153061708111864023),(679,14610172612439680614406),(680,3219733),(681,3219755),(682,696325),(684,3219787),(685,3252501),(686,139654621249646),(688,3252503),(690,3186971),(691,3219739),(695,3252519),(697,2150168177011403535949337842638866),(698,9445854494553160720537),(700,6912884795),(706,15571149015),(708,1148536666665304238),(709,14647124667723489001476),(710,671779),(712,172879228499638258845803380607088704225286),(713,140754602803387),(714,56628808704041),(715,140754602877115),(718,3959873584),(719,483369),(723,981903480318427332),(725,131957167661253),(726,69822948237350),(730,1085494517078352041),(740,1220663),(744,463922444504735780),(755,1080983771564163145),(757,1121528264315855017),(759,1116993324109840424),(761,13825851550),(763,8560329705973458780318),(764,1121528812796190873),(765,900819986737152054),(767,102266125508775),(768,1058448729051619482),(769,153824745646579199052515201224599182376964),(770,8633932013241554550938),(771,1148521271623344298),(773,1144051209046778025),(774,119858981978148),(860,15839617221),(861,14462598659850004201478),(862,136904701567177),(863,255039224175588326885526994948),(869,1459212463790161989),(870,136905304703000),(871,1153058408100339881),(872,129758144454826),(873,1121523864993865881),(874,140202632208559),(875,53882177364018),(876,15772475570),(877,9372067517708633825493),(878,8154316667325106069658),(879,8523571255),(880,140202162479263),(881,140204444623070),(882,7382851658),(883,508967238213845034),(884,62129789820970),(886,7584145453),(887,53881774612516),(889,483364),(891,409605),(892,127558852468905),(895,129207516225690),(896,986406529182982294),(897,7969961783585560518706),(898,8523571259),(899,1153058408234655928),(900,1121523864994226360),(901,122608902586519),(902,140754602877111),(903,9445854489053589078169),(904,7584145444),(905,4161200166),(906,8523276326),(907,5),(908,8523472958),(911,1153058409979633880),(913,1121528263242072176),(914,140754602877135),(915,8523538494),(916,1148521271623344282),(919,6912786470),(921,843781),(926,140202095337647),(929,1769974028392513540),(930,1035930181091786834),(931,136905372803077),(932,8523595831),(933,8523538487),(934,1121523864993988761),(935,8523726903),(936,11208220727),(937,140754602942623),(938,968391031162069145),(939,2089303612203088261587729672962052),(942,1044962122311327951),(945,5704663065),(947,9408961006404600709278),(948,40134926082070),(949,507929),(950,3355680793),(951,4161200150),(952,5838921759),(953,62129789829193),(961,925737),(962,210472778778042695788045320196),(965,1144046262184214612),(966,1080956279746707480),(969,855780697969049643),(971,62129655324720),(972,15168135351),(973,495455339820146730),(974,8523309081),(975,7583637536),(979,981901275522916436),(980,69826572542046),(981,116558433779774),(982,6107619408),(984,5839167556),(986,62129789829161),(987,423386199232012313),(988,770073),(989,139650460352552),(990,6577340471),(991,60480052191267),(993,9445854494552153833624),(994,129758144553162),(997,7584071753),(998,495452590436704297),(999,963853888912842807),(1001,1035944472729141307),(1003,7248601129),(1005,7584104516),(1006,450596),(1008,92369178206270),(1011,981904030073307208),(1013,1153058409308037273),(1015,15705358435),(1017,109411541172311),(1019,1121523315305275561),(1023,7583899673),(1025,60480052453449),(1026,8523726907),(1027,8560329705966277419090),(1030,129207516233947),(1031,12483739699),(1033,5704851476),(1036,1040415),(1038,7584202832),(1041,972894627433340969),(1042,6107603017),(1043,9187523502580377649304),(1044,7583637529),(1046,100066833342518),(1048,51681946034245),(1049,3959873574),(1050,59380540809289),(1052,1121499123834806441),(1053,62129588461641),(1054,1148554810352271576),(1056,75264229422133447861936277),(1058,1121514519010992287),(1059,990912328840200340),(1065,1053958868621434964),(1066,7583899680),(1067,69826169856094),(1069,1153058407294771353),(1073,51683154124870),(1074,483359),(1075,9187406393047214530718),(1076,508966135212163119),(1080,9187383865151929393300),(1084,8523251548799699968169),(1087,15571148998),(1089,1925298),(1091,69825297080375),(1092,16108044397),(1093,7248633924),(1094,102266796236894),(1098,508966138702258250),(1099,1121528813870399686),(1101,8523595835),(1102,6308888601),(1104,1058456975590187182),(1107,128655075156022),(1109,3959873562),(1110,279798931323641768027426439172),(1111,8560293671679284551816),(1112,140202699579566),(1115,6577340475),(1116,34088820334630),(1117,139652608213087),(1118,51683154124822),(1119,981902380738797652),(1120,126458199302230),(1121,126458065084500),(1122,5704925261),(1123,30830375736082308503060484),(1124,151099661696032835897648551077282467414022),(1125,3652793136153727483908),(1131,1153058408301519001),(1132,1153058408100192409),(1135,140201558532283),(1136,62129655324713),(1137,69822948237334),(1139,7583809577),(1142,15121652085187000624538223610226065412),(1143,3959791657),(1145,6308864073),(1146,1153054011328692318),(1147,131956563591277),(1148,999917878961954969),(1149,999917329071923353),(1151,1153058409375523029),(1152,1121514519010205719),(1155,122610245099694),(1156,7584202829),(1157,17047027771),(1158,5704663069),(1160,770077),(1161,53881908928562),(1162,17114316895),(1163,51682885672982),(1164,1153058409308299417),(1165,62128715833376),(1168,1040463),(1169,16644915299),(1170,1153058408234410137),(1172,14499523693536048365572),(1173,8486466146493447602262),(1176,696339),(1178,633898146602668144122588954794),(1179,51682885197843),(1180,129208120033446),(1181,75263823580189798806503448),(1183,1121515618521759768),(1184,9150544397105931665432),(1186,1117021365884412015),(1187,51682885148691),(1188,75263565060082927369904178),(1193,17),(1194,3959660569),(1195,10403119253),(1197,120960977551519),(1199,423388398255300637),(1200,6912884786),(1201,70126220681059766974955570),(1202,1121523315976626377),(1203,51682885673030),(1207,10256777031044749778965),(1213,1121528813870317752),(1215,69826572542014),(1217,7181320242),(1221,162143331554476036),(1222,204819),(1224,30239925592086),(1225,8191340775807120752792),(1227,884772),(1228,884777),(1234,9187518984687434784937),(1236,120960977592474),(1241,21103583754033739709358545163446697988),(1242,62126366842921),(1248,1751954682080706564),(1249,1004406083547381919),(1251,954863186761891894),(1252,507933),(1254,6936818042710168133714),(1255,127008022913199),(1262,188179278826214023874459254788),(1263,1085496717980688557),(1264,122060489154714),(1268,1085494518957285542),(1269,954863186761908283),(1272,450601),(1273,6107602964),(1278,140202632241335),(1280,8191322751511396016295),(1283,6107619350),(1284,696345),(1286,5839167561),(1288,69826169856062),(1292,56630956449865),(1294,117658147291287),(1295,1062978720179380399),(1300,995399983804268701),(1302,7382851626),(1303,1121517267924459716),(1304,140202632241327),(1305,1121515067961319577),(1306,1153058409979240617),(1307,1121528811856789657),(1308,534854781291855223646099546248),(1312,1080992567792042070),(1313,450580),(1315,7248601156),(1317,3959873561),(1327,7583998025),(1328,14027415752),(1331,2285845),(1333,75264155603631956639121576),(1336,7932955736241568293017),(1337,121510733455532),(1339,1148554810352115913),(1340,1121513418693992617),(1341,1121518367436087494),(1343,8670969634171584471212),(1344,8523224525002509721750),(1352,105015575642279),(1355,136902687924377),(1358,118761551593624),(1359,140201558532279),(1361,1058473471284797641),(1362,10182981076687983411221),(1363,119861129420868),(1367,113812272791734),(1372,139654621479007),(1373,15772115127),(1375,1144046261109653599),(1376,1035945570563047519),(1377,136355147202628),(1378,876585),(1382,1121515067961434281),(1383,126454038577214),(1386,4161232922),(1390,1144046262184001704),(1395,139654621692134),(1404,75263712913305982071062686),(1418,1053968771004227646),(1424,16644522152),(1426,100066832859173),(1429,140204377505982),(1430,15772377258),(1431,1080963974650716214),(1435,954863182198333499),(1438,69521130789177803707940946),(1441,1035920280856084512),(1442,954855490180751444),(1444,1035930177400258623),(1453,140204444623038),(1454,131952670539835),(1456,69826169856059),(1461,139654621216831),(1462,126454038577246),(1466,1053942376886517823),(1467,1080992568865448030),(1468,8634112146777865838632),(1469,1148554810351902895),(1471,1053942376886517854),(1475,1080992565644222558),(1476,116559507521573),(1482,8855491124150649340006),(1485,131953878958192),(1490,8670987649670008111260),(1495,999919528095088794),(1496,986405430275440794),(1497,9372026979811073187934),(1498,69826169856087),(1501,8855491107651935109226),(1508,102266796236910),(1514,15772377261),(1522,7584145455),(1523,8855491107654753665118),(1525,116559507521595),(1529,1035920280856125542),(1531,5704925213),(1536,17181958169),(1537,59380809244745),(1539,9408961006404466049108),(1541,8523538491),(1549,131957301944492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2227489 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5be06d83f905fd 0x150a0b8c9530d7d 0x254c2a241c592a6 0x344a9803684af) (w 0x344a98546806f 0x254c006854a8527 0x344a9854e85af 0x344a986ba85c3)) (q (w 0xbae006852c85d3 0x23b2178c00d0a69 0x14ca179c00d12a6 0x3429b4301801a) (w 0x344a988c8860b 0xd1e00688ac8647 0xd664a9800d083d 0x1d5a1b4c00d1251))) (q (q (w 0x254c4c5437f92a6 0x344d94391801a 0x342c543a792a6 0x344a98266877b) (w 0xf2e00689c084cf 0xf364a9800d0f09 0x6a64a9800d0351 0xf5600689530a7d)) (q (w 0x180a00dc00d0035 0x3419643d792a6 0x6ee4a981ba865b 0xf6e4a9800d081d) (w 0xf764a9800d13b9 0x1642089c00d0225 0x68a1f2c00d12a6 0x1d0a0d1c00d12a6)))) (q (q (q (w 0x341834409801a 0x254c013430792a6 0x254c1fb4027801a 0x3410243f7801a) (w 0x254c10c420592a6 0x53c31a400d801a 0x7ec0428223068a 0x187c0ee8618810b)) (q (w 0xb5c0e24085810a 0x86617581c483bb 0x1a72111c3050ad5 0x1a4c55c83ef000a) (w 0x103e00984f6868b 0x18604980611161 0x1aaa20bc1fb1649 0x290c14c4407880e))) (q (q (w 0x2cc0558394883f 0xd145b585168157 0x1812059c0050d66 0xfc059820d0516) (w 0x6e44e140b381a2 0x256c5398197091e 0x28e051831b0876 0x20432b8b6b0edd)) (q (w 0xab43cc80050e02 0x2cc48383e313c2 0x2ce05180d1007e 0x6e648389e114f5) (w 0x1424294897b02dd 0x2641e280ab07fa 0x225c5c340ab802a 0x107c002801505fe))))) (q (q (q (q (w 0x21fa0b7c39500d2 0x145458a800908c6 0xf14092810f04d6 0xab43cc80ab02de) (w 0xf8c4f083e7054a 0x6e4002801507be 0xfc06880a30166 0x58c231845a8157)) (q (w 0xbfc5c3851305ca 0x13e4002801516fe 0xfb408681af0c0a 0x34401f80b30156) (w 0x2420340a38146 0x2ce08a83d48157 0x194203dc07b01d9 0x34631386970136))) (q (q (w 0x18c139879d0f19 0x51c53c802082df 0x6be24c8690828f 0x6d217fc0330771) (w 0x1494371836b069a 0x221c48088e2869b 0xbee17d830a86d7 0xee63248a4b0c3d)) (q (w 0x31c0c48187060d 0x15bc0ab4187818a 0xfc122415785c2 0x53428f40438086) (w 0xa3428f414d8a3a 0xc1e09e81c48313 0x19c21efc37d07d5 0x282431283df152e)))) (q (q (q (w 0xf9e17e864e87bf 0x28da07ac0f50d15 0x1a6c5048625047e 0x4ec1e643eb87be) (w 0x12ac25482b70dde 0x10b41f58671106a 0x64c1f343cd8b7a 0x189415b8aa7077e)) (q (w 0x541e686971412 0xf9e1ef869b0a4a 0x19c41e3800f01e9 0x14941e6869707ce) (w 0x18941ef869b08e2 0x1ec434540f59412 0xdf42f38339077e 0x3d442d8671056e))) (q (q (w 0xfa207aca090c4a 0xf361db8a2f01d2 0x45408d825707ed 0x10b442a84491006) (w 0xf9e21d848887bf 0xf3417f8c1b064e 0xf7c34c868b145e 0xf7e34d85bd1076)) (q (w 0xc0413b843305d1 0x1894327898d0ed6 0x19c43f38a3314f2 0x70409d82b107be) (w 0x16f43768711148e 0x1a6c25180f50cfe 0x22741a0803687bf 0x6343b683470af6)))))) (q (q (q (q (q (w 0x7ec52582770276 0x183421786e70dca 0x29e434c80090c9e 0x19c405481e103ca) (w 0x1ffc294876b0542 0x189434d85bd023a 0x19fc1ef869702f6 0x22ec211434181ea)) (q (w 0x1dac1cd823b0e12 0x542238625023a 0x19fc1a084710a4a 0x3004079434181ea) (w 0x28d447f864f0d16 0xd04192862508e2 0xe72079c0f50cfe 0x19c4079869b064a))) (q (q (w 0x3d433f83410d9e 0x3d62d58a2e81e7 0x3cc31d85bd0409 0xd1e3c1869a8683) (w 0x17421cdc4c505d1 0x27c4327439d87f2 0x26621efc0f30c76 0x18ec1ef8abb0742)) (q (w 0xe86079840301e6 0x18321efc0df0c01 0x147c2cf8063051a 0x18ec0a083a10a4a) (w 0x3cc31d834701e6 0x11940ae81b481e7 0x91408080bc82bb 0x5fa05ec8af049e)))) (q (q (q (w 0x1b2a080c17d0366 0x1e6c48484df004e 0x17da013c4b9112a 0x2f5453f417d88d2) (w 0x6ce1f6851c82ff 0x18e40bf83371331 0x118c23880030096 0x541fc88bb07da)) (q (w 0x17ac239424f8366 0x22ec0d7801507f2 0x10dc3cc80da866f 0xfe419b819f08d6) (w 0x23843374337802a 0xc23584690c72 0xfe445d83ed066e 0x6bc25181af002a))) (q (q (w 0x3ca001c1b3049e 0xfe41f78015000a 0x22ea19bc68f049f 0xe861f683478a3a) (w 0x18e21f5c4bb0e9d 0xfac14c823b0f3e 0x2afc127893f023a 0x5419a85050a0e)) (q (w 0x2b021f5c3a1000a 0x29fc019804d02a6 0x5455f83eb066e 0xfb41d08005066a) (w 0x6cc0cf41538006 0x1fac31c419f849e 0x543ce87830c46 0x6bc0a98063000a))))) (q (q (q (q (w 0xfb41a3819f049e 0x67e127863882a7 0x14520d9c24f0d19 0x28d414c827905ca) (w 0x1400a815308f2 0x70c4cc43478742 0xd1c562819e8743 0x132c0a485ac868f)) (q (w 0x93c525896e87d7 0x5541708a430ac2 0x238c41980f90e32 0xa6410183eb1582) (w 0x1b8c00a82730006 0x54c1f68347066e 0x1b8c51a890a8007 0xe0a9800307da))) (q (q (w 0xc031817f0669 0xd1c19b86e31176 0x5fa001c3ed02a6 0x284419b40f987da) (w 0xa6413c833501f2 0x67a0a9c005002a 0x54c560823513e2 0x5419a80f90532)) (q (w 0xd2c0694153800a 0x2c52069c3e3175e 0x2874540823104d6 0x29e4433802101a6) (w 0xfb4238823b088e 0x8340518005002a 0xe840cf40d3866a 0xcd407c815301a6)))) (q (q (q (w 0x34e00180050a52 0x3e60028a110029 0x5407c82351581 0x228207cc337000a) (w 0x3e421d84fb0636 0x111c53c80210466 0x54069806304e6 0xc002852908e2)) (q (w 0xc6411a40f98476 0xc29480f90096 0x34c18440f9800a 0x3e40a9c005002a) (w 0x111c12787ce81f3 0xa6406980630096 0x14a40a9847101f2 0xcda0bfc003000a))) (q (q (w 0x4ac0a484cb05ca 0x54c238817f0e2a 0x34c03180f90532 0xc0028529002a) (w 0x841e280b081a7 0x1b543fb80c3032a 0x3e623585250476 0x4ae03780770431)) (q (w 0xf3a0a9c3d50541 0x149400480f3085e 0xcdc00180d31176 0x1494391849703f6) (w 0x3e414c80a9066e 0xfb400180d31176 0xc0410084f682ff 0xfd417082e9077a))))))) (q (q (q (q (q (q (w 0x1c44399833b0276 0x10b439184a317ca 0x3cc00188bb0a4a 0x5fe0bf81b301a6) (w 0x6ba0cac55305d1 0x67c00185250f06 0x34e06988bb02fe 0x12220d7c0430a45)) (q (w 0x28bc01983271836 0x10ec2d58005079a 0x8662d583cc8067 0x2a72119c009000a) (w 0x3d41198279865e 0x9e2119c009076e 0x1407a8219076e 0xea419540f59112))) (q (q (w 0x2d6c37187250826 0x86629284630e3e 0x9e637180430699 0x58a057c0af12c9) (w 0x83c01342e583ae 0x7043df820f8866 0xf4a184c42d0882 0xc64294432b80b6)) (q (w 0x12c11d80fd0586 0x4240e882e881fb 0x4960718124866f 0x9e20a2c7c50289) (w 0x27cc079434788c6 0xca43a586228697 0xca21a6c0151412 0x85c32643298dbe)))) (q (q (q (w 0x34c44383a5138e 0x85e00a837d08ea 0x25921d0c88d0029 0xd040258235086e) (w 0x18c10b83a107e6 0xca210bc01506fa 0xfcc5d980150bf2 0xdf410b833501e6)) (q (w 0xd3210bc00f002a 0x231a10bc217152e 0xf444f9806f0b1a 0xcd407983af0e2e) (w 0x34c06d888d06de 0x85c171801506fa 0x11a410b80af0896 0x7ec102863081b7))) (q (q (w 0x816216837109ee 0x8140038a430b65 0xdf402580f3014a 0x192206dc21701b6) (w 0x81600a88250dbe 0x72c066856705d1 0xdcc125824901b2 0xa0c1c0838909ea)) (q (w 0x18c15b89211792 0xd041be83350756 0x33600a80db040a 0x80c52589490c3d) (w 0x18c00a86490cde 0x1c9c06683350756 0x8141a083350756 0x33606d801506fa))))) (q (q (q (q (w 0x192206dc0090a25 0x36406541cb904a 0x260c186420580b6 0xe1c065831d0402) (w 0x156401a820501ae 0x9fc17481c70ace 0x273413583430182 0x74408483d107a6)) (q (w 0xfcc1b885130a2e 0x18c07e890a8183 0x3f6066837d066a 0x226c031820d0181) (w 0x5407e80f307e6 0x64c17340c1819a 0x4dc15981a2819b 0x186430f806f027a))) (q (q (w 0xdc429789f30426 0x4de292818881fb 0xf7207ec1fd01f9 0xacc379893117ee) (w 0xf0c18783710aaa 0xb1c1d8413d86fa 0x24c54b88410176 0x2ee11e874d077e)) (q (w 0x2ec03f82d311f1 0x24c11e837d124a 0x107205dc0c1077e 0xdc41dd818986fa) (w 0x2ec060800501e6 0x3cc1b88188842f 0x62606080bb000a 0x2824124c7830c31)))) (q (q (q (w 0x9fe0608005089e 0x85c05d8189159a 0x11bc09e80628313 0x624138883d026e) (w 0x1407980bb042e 0x11bc07e40bb8182 0x3cc138883d11ae 0x149403180d3000a)) (q (w 0x30409b80bb0182 0x8f411d827e81fb 0x3bc37683d6827b 0xb3c0c188c10d1a) (w 0x24c45fb8a0707a6 0xdc421185550702 0x232a0c4c2310102 0x23044b38385126e))) (q (q (w 0xa3409e8188842f 0x22dc27b806303f2 0xf4439187cb042e 0x34c1b880fd07a6) (w 0x30400280f30176 0x1441280f281fb 0x15e4031413d8182 0x3cc1b88161026e)) (q (w 0x4f433980c1000a 0x7020c4c0fd078e 0x22c0dd855f035a 0x251c1e8831d01e2) (w 0x90c1c0891703d6 0xdc41be81890846 0x874060800501e6 0x19bc339809d01a6)))))) (q (q (q (q (q (w 0x2ec07e83c7027a 0x141c237827e827b 0xdf407e83c90316 0x1f4a07ec0bb027a) (w 0x9fc09b80630af2 0xdf400280f306e2 0x3f411d80c1027a 0x6ec5f2862681fb)) (q (w 0x16c07780a1122e 0x108c1bd81a7059e 0x3f4292838307a6 0xdc405d80d3027a) (w 0x874060800501e6 0x11a40618a6a8177 0x2844b3861f0582 0x3cc1b883810562))) (q (q (w 0x30405d8365000a 0xdec21083570846 0x5741e440a181a6 0x1494231883d04e2) (w 0x2ec06080a1034e 0xdf4069842106ae 0xb7c23083b28143 0x284061c523153e)) (q (w 0x22c2077c0c10176 0x28407780fd939e 0x302050c0bb0182 0x239c31a40ef8a46) (w 0x1f2c14a826b02fa 0x58405d819301a6 0x4f605080c10a4a 0x57600481c30831)))) (q (q (q (w 0x58409e8437055e 0x1b540c9852501f2 0x30407780bb0142 0x302077c0c10a3a) (w 0x24413340f98a3e 0x16c3378675092e 0x15541c183d30f96 0x1407983710012)) (q (w 0x304292816101a6 0x18c05d80a10326 0x6c438580b48123 0x1a41818111017e) (w 0xdc41c183d10846 0x244011837d0086 0x34c11e800501e6 0x3bc06080f90326))) (q (q (w 0x24605080bb055e 0x108c0348111017d 0xd4c43f84fd0706 0x8c048820d045e) (w 0x8f400280f306e2 0x30407c80ef01a6 0x2ec0508193055e 0x24423580b08123)) (q (w 0x2840c9837d055e 0x30407c85250176 0x58400480408123 0x9940e183150586) (w 0x244146851b0e1e 0x2ec050823d01de 0x15340ae40418182 0x5840868aaf048a))))) (q (q (q (q (w 0x2423c85728123 0xf4c488805b063a 0xf441c183810832 0x30400280f306e2) (w 0x28424981448143 0x165c2f9835102be 0xdf40488247051e 0x30400280f306e2)) (q (w 0xfb43f589190082 0x9e2048c161021a 0x244231883d077e 0x14743f589190182) (w 0x11ac0ae40918182 0x2c625184188143 0x28e205ac3170f89 0x2d4253812100e2))) (q (q (w 0x102a038ca310be6 0x3fc0508071104a 0x11ac27f84fd0046 0x146c020800501e6) (w 0x304048852502c2 0x10dc548845a80e3 0x14940b0804102ba 0x24603880c10122)) (q (w 0xb0405ac37d0261 0x1b4c069843908b2 0x3cc1b880710122 0x117a038c0c1000a) (w 0x11a454b8a9105a2 0xaea038c04100e2 0x7ec1e88913067e 0xdc405a815f0bf6)))) (q (q (q (w 0x13640ae409186fa 0x1b4c0698090816b 0x10400280f3016a 0x6bc0b140918182) (w 0x2a421b845b0b0a 0x30403880410122 0xc0c47b81da8123 0x148c1f683d10f96)) (q (w 0x24423580a1086e 0x30400280f306e2 0x582048c4d900e2 0x1c4060809116b6) (w 0x11c08284728123 0x11a41e3883d02c2 0x11e06980c10122 0x8fc00e80bd0a45))) (q (q (w 0x11a41e38071008e 0x2ba023c0c10122 0x2442348047001e 0x271c0d487dc801f) (w 0x3cc1b883830702 0x3c1be8041000a 0x23043de400f8182 0x159410240478c9a)) (q (w 0x85c1b388b70b32 0x1eb44188183067e 0x4543d883d107a6 0xdc41a588630846) (w 0x34c060800501e6 0x3cc1b88047001e 0x10400780c1000a 0x259c49888ca80e3)))))))) (q (q (q (q (q (q (q (w 0x8140ff82228123 0x24407884f7116e 0xf441e987cb0846 0x15541c18931140e) (w 0x34c038804706e2 0x30400280f306e2 0x3ca023c00f0082 0x1c606080050dae)) (q (w 0x764248830307a1 0x1b8c1f688b10a3e 0x14079842b0fde 0x4fc40740918a4a) (w 0x3cc1b8809100e2 0x3c02080c1000a 0x105c27b4091808e 0x18aa050c42d0e22))) (q (q (w 0xdc405081610a5e 0x104060800501e6 0x13dc0fd81ca8143 0x2642057c42d06e2) (w 0xfc41fa82e9011a 0x740b340b58abe 0x1c4409a89c7047e 0x11d403881fb0caa)) (q (w 0xdf421680a1015e 0x104007809106e2 0x76060800501e6 0x4ac08880b51235) (w 0x10c40a188710812 0x18f4034806f0c4e 0x1d8c03886730426 0x297c25187831486)))) (q (q (q (w 0x19442df86a303f6 0x11c1cc8091003a 0x140798041001e 0x1d4c3b3400f8182) (w 0x12ca00ec52508fe 0x92436640418012 0x1c63c18638808f 0x24624581ab09d9)) (q (w 0x71202cc0590441 0x4ec175857d022e 0x10b41c884490286 0xf6a050c98d0fae) (w 0x10b410981790212 0xbf43a386310282 0xfa407086dc815f 0x1d240f340b5865e))) (q (q (w 0x2f63d387488177 0x52060c04b0c96 0x89c1d640bb8176 0x30405d83ed01a6) (w 0x30600a800f0c16 0x32e10a82010195 0x11ec1c980b50729 0xf4c10280ca816b)) (q (w 0xcdc1708567077a 0x32e28b827d03a2 0x7fc10a87b900f1 0xcdc2a880cb0002) (w 0x3be140804a8003 0xc9414089f10c79 0x1a02078c00f0d02 0x9d410f40f9801e))))) (q (q (q (q (w 0x1432240ff82aa 0x1b6405241058c76 0xa0410d80691046 0x1e0c109865503f2) (w 0xf0451986310282 0x1952084c00f0c96 0x192c53b810d8f06 0x47402b4117801e)) (q (w 0xf6401340578c36 0xa7c1358056804f 0x20b202bc61b023a 0x486007864b02f6) (w 0x192409087ff0c35 0x2864019864c8243 0x1432787730012 0x128c09086510422))) (q (q (w 0x1924007864b09b2 0x4ae23884468243 0x4c626582e50595 0x6640cb890714fd) (w 0x193403181358da2 0x4c4328839d1216 0x5044cb849303be 0x1964324812b0c62)) (q (w 0x3c32583c5107a 0x8040d1821a8263 0xd8410984f503fe 0x12ac25481310c9e) (w 0x4ac3188141132e 0x192c1e2883d0cb2 0xd0c0654131801e 0xf4c1e8851301b2)))) (q (q (q (w 0x1bcc10d84f503fe 0x133c065413d8426 0x4f2065c89b0a26 0x20f432c83610282) (w 0x18c41e2864f0b66 0x434007864b0256 0x4c20a2c23f0c62 0x51400285290212)) (q (w 0x192a084c3c50a0a 0x1e0c0164131801e 0xc94318850508c6 0x3ca016c131078a) (w 0x193403180af026a 0x143c057c39d1216 0x11dc14081410ca2 0x2664249802d05c6))) (q (q (w 0xf1428283250c62 0xb1443141358262 0xfb42cb864d028b 0x167c371864f00c6) (w 0x11dc09a8659000a 0xf1428283250c62 0xb432882e30262 0x1924237810c805b)) (q (w 0xc942828631005a 0x142a016c131078a 0x42609883c50212 0x196432880af0c91) (w 0x1954292846308de 0x26643c18493114e 0xb409883c50282 0x1952057c6310212)))))) (q (q (q (q (q (w 0x11c40d0810d8242 0x42427f8131015e 0x2be0f3802d805a 0xedc01680570181) (w 0x42609880af01a6 0x186c2d982e30035 0x6e3258169005a 0x1d400d88130c91)) (q (w 0x11ac26c86db0c96 0x143c016861b0212 0xd3c00f81de8037 0x1954007864b0212) (w 0x43200dc50f0036 0x6c32c80490432 0xb430d831f0212 0x1c2414c80ae8037))) (q (q (w 0x118c007864b0482 0x66a03ac01b005a 0x1954016812100ae 0x15e03a800f0c96) (w 0x1d6162824f074d 0xd82057c02d0175 0xedc05783ed1326 0x186c2d980750c9a)) (q (w 0x143c00d8631005a 0x1d609880570ca2 0x19241e0846f104d 0x2cbc00d802d00ea) (w 0x1d609880570ca2 0x48432a85250f85 0x6c318802d022e 0x192200dc0750cb2)))) (q (q (q (w 0xedc1e0864d1432 0x1964002864f0036 0x15c328813100ea 0xb621b814c8037) (w 0x10b439781cf02ad 0x1d600d865680af 0xba2057c05302b1 0x12a412b40bb84ee)) (q (w 0xd7426084dc8213 0x3ce079869c821b 0x181c4fe81991161 0x48616f845e822f) (w 0x122a098c20105e1 0x16209ac48d055a 0xc1c0b6405980ba 0x108c490829b05ae))) (q (q (w 0x298202ec27b1032 0x7cc04884e908ca 0xc6450f89df0912 0x95c22a414d886e) (w 0x21e25e808682ab 0x19a20abc0150d65 0x281c33e415d80c6 0xcd407989fd1162)) (q (w 0xa3411880811072 0x57e007823b041a 0x57c29482c30f15 0x20afc00f0476) (w 0x144c21184d30236 0x4dc34080150f4e 0xcd42dc80f3048e 0x11c437c800f02be))))) (q (q (q (q (w 0x1ffc310400182be 0x59e200868482bf 0x1a1400087830c6d 0x4f209bc00f026e) (w 0xcd407987a71712 0x54000800f0b72 0xfcc06d4001826e 0x4de00a80f305de)) (q (w 0xa2411481210be5 0x118c00087090516 0x10fc10683b7016a 0x32a090c00108c6) (w 0x4ec31f86190232 0x34c38b813d0282 0x118c21f81470242 0x3cc00a8001026e))) (q (q (w 0x2db2065c20d0db2 0xfcc1da801510ae 0x410e8abb0502 0x46600a80cb01e6) (w 0x14a446c87b905b1 0x540008119040e 0x5ec0a340cb8196 0x2d4280851e8233)) (q (w 0x8341468231047a 0x181205ac0cb0002 0xa9c0564121835e 0x28ba056c121143a) (w 0x13ec05a80ad054e 0x32c1468001041a 0x9a2056c20d1106 0x1b640ce40b581d6)))) (q (q (q (w 0x40c11b81d702ca 0x834303872901c2 0x32c17f80b5051a 0x37c05c40ad815a) (w 0x1814081802f805e 0x8ec41c82311576 0x834065828d015a 0x2be40778a1c815b)) (q (w 0x8c430282ab0bd6 0x13ec051821d134a 0x8ec056820d0002 0x11ac09740b59072) (w 0x4045d840b988e2 0x2c52065c22d143a 0x1c2401080cb1502 0x2d413580b9087e))) (q (q (w 0x83453c823b10ce 0x1400a80010146 0x145c00a40b5815a 0x23c09740b981a6) (w 0x28c1b68097087e 0x2b4106800109f6 0x83427d8439016a 0x29ec144815a811f)) (q (w 0x405680a315f2 0x23c1538a2f0556 0x1344106800109f6 0x23e0568001000a) (w 0x6e404bc0d30a2d 0x25a065c005002a 0xa24065895705f2 0x13ec002801504d6))))))) (q (q (q (q (q (q (w 0x2b411e820d0002 0x23d406d4097811e 0xe540e985010a06 0x8dc21c82a702ca) (w 0x1405a8015143a 0x25c23d82f901a6 0x427d808f047a 0x211a05ac0ad041a)) (q (w 0x11ec05a81c714e6 0x834047823d012e 0x83444180ad0002 0x23e5ea8a728003) (w 0x23e047831b07c1 0x2e204bc3b707f5 0x1244135831711be 0x2b644182530876))) (q (q (w 0xc5c53d88df0835 0x2b442284910552 0x23c441843b04a6 0x2b625a8396811f) (w 0x23e04782551105 0x2b451483e90159 0xc9c24640b5811e 0x2b405a80b98666)) (q (w 0x28a405c83e8815b 0x255c07340b5811e 0xa941c783c500fa 0x2b404784f90922) (w 0x2b65968883016a 0x17cc4d482591105 0x6640cb80a314e6 0x2d61ba850c8147)))) (q (q (q (w 0x2e600087490035 0x169c19983270911 0xd5c29840cb871e 0x54079841506aa) (w 0x28c29c85ab16b6 0x2b42428883011e 0x386069874881b7 0x36c1a98523002a)) (q (w 0x36e04780010036 0x34c07681110845 0x105408740e7871a 0x1f0c1c9852501c6) (w 0x1ea073c09901ce 0x5203dc0e7023e 0x42c29180e78e92 0x6c0958023016e))) (q (q (w 0x43c2928414816f 0x34c05b80990f86 0x16ac03d838b01ca 0x14e415e82bf006a) (w 0x23c05181970002 0x1214441825904a2 0x2b40cc80db0be6 0x10545ad8c1a80f7)) (q (w 0xf140728099021e 0x419980cb006a 0x13e404780a3032e 0x66406d85f304b2) (w 0x220c03d82a3015a 0x10545ad84b6816f 0x1f4092810f0062 0xe5c1c783c50132))))) (q (q (q (q (w 0x28c0cb8001016e 0x36c2f98259011e 0x1ec15180ad0332 0x21406840319106) (w 0x1c8c0c0887f00e2 0x149428084fd03ea 0x84000801b0a3e 0x39407183968043)) (q (w 0x34c0108415021e 0x3a41e083c50132 0xc5c09380350be6 0x122435c83110552) (w 0x6640cb80010062 0x96427c808f0146 0xd2010c0ad1106 0x122435c831101d2))) (q (q (w 0x1ee199845c8063 0x17e42908a470149 0x25408582b10b56 0x3a415183b1075a) (w 0xc4249807b006a 0x220c27c8021076e 0x405681970332 0xc628980148043)) (q (w 0x5201ac31d0ae5 0xcd4000801b017a 0x1f6007802100f7 0xf4c02d82230409) (w 0x84c27b8771025a 0x34c33e81fb1486 0x400d824703da 0x842dc833501e6)))) (q (q (q (w 0x2a45c4405b801e 0x22413b829e810b 0x1e4533808c8113 0x4a44e480590ed6) (w 0x155c16782d6811b 0x13c40b88450811f 0xa841e9835f09b6 0x25608d80d9084a)) (q (w 0x54a03cc08f00f1 0x227408e836306be 0xcaa03cc09500f2 0x9ac48a807906f2) (w 0x1a0407f8089011a 0x7ec5218213010a 0xcd407980010036 0x4fc34283990b72))) (q (q (w 0x84007807d00b6 0x66427984908043 0x5cc22f405b886e 0x6d418a84ef06a6) (w 0x14945bd8593037e 0x188203cc4630dc6 0x19f406987b7152e 0x1ed431b804903da)) (q (w 0x1a1424b87730cda 0x6c03d80790012 0x8434183350002 0x10bc3144049801e) (w 0xdec1ba809b09ee 0x6c06981fb01e6 0x5ec010800100f7 0x1f601082350092)))))) (q (q (q (q (q (w 0x2161db82fb0729 0x5ec000801b0b92 0x2eea024c04900fa 0x12435e8419008a) (w 0xc2022c0210012 0x1ed431f40318012 0xdd40fd84f7085e 0x400d87231482)) (q (w 0x11401080090092 0x14018404981e6 0x11401080d30092 0x11636f80148063) (w 0x54231858501c1 0x4018801b00f2 0x6a018c0210386 0x400a83b705fa))) (q (q (w 0x1e600781668093 0x1a14014885309b9 0x112014c0210012 0x116000801b027e) (w 0x214c01482e30611 0x6c02280090d0a 0x16e419a80f30002 0xc434080210d06)) (q (w 0x11615e8029801e 0x5dc240851b0f25 0x2eec1d6858902ea 0xc9411f82a3017e) (w 0x39402280850da6 0x25c1ca839307d2 0x1fbc024821500d2 0x7ec01881c3076e)))) (q (q (q (w 0x2401480010036 0x302022c0210bd6 0xc4022812b027e 0x1ed2022c029076e) (w 0x3c342863710a6 0x1260108009008a 0x400d82ed0881 0x1fbc02481c3076e)) (q (w 0x6a024c0210062 0x409f80150e9e 0x24045bf40698092 0x13240a78b75044a) (w 0x2de401480010036 0x4fc00a803100d2 0x29402280210092 0xa602280310002))) (q (q (w 0xa4292800306f5 0x149407880d0808b 0x1a340108001000a 0x6cc07380290062) (w 0xc401480010036 0x6cc0108b770093 0x2e52034c0310052 0x1f601880210012)) (q (w 0x41e08a3301a1 0x1401880290d1a 0x12403e806902ae 0x1a8402486a317e6) (w 0x412024c0310042 0x16c43b9804d0612 0x400d87b50c7e 0x1a6024837d0042))))) (q (q (q (q (w 0x6c03487cd0c81 0x2402487ef0002 0x8444480310042 0x1f6010888880d3) (w 0x2160148001014d 0x1ef2044c1950319 0x1fbc000801b06ea 0x1a42f580f30062)) (q (w 0x14c107408f8042 0x1dcc02087db0382 0x241be80310fde 0x17ac042807d01e6) (w 0x84347804900d2 0x106014808f0b76 0x6c029c74b0029 0x286407940698002))) (q (q (w 0x124034807d800a 0x70c53b81da8093 0x6c02480530042 0x2e2024c0410002) (w 0x2d2029c02901a6 0x55c00280f314ee 0x34c018800100a6 0x104024812b0052)) (q (w 0x6c02280e68093 0x10409580d30002 0x18e2020c0490052 0x70c02480411332) (w 0x6a020c0290042 0xcd40f680010f7a 0x10401887ef0052 0x165403140018042)))) (q (q (q (w 0x3a425640218002 0x7640ea84b5126a 0x1c9428f83b71162 0x43718525003a) (w 0x240288690803b 0x4ac3e740298d1e 0x18c33786390052 0xcb2014c0210002)) (q (w 0x22ac27b811b00ce 0x16c41368a4b053e 0xdf441e87ef08e2 0xedc00080630406) (w 0x1dcc52586cc8063 0x24444800100c6 0x61c12540418062 0x125c13688950f36))) (q (q (w 0x10433a85b70cee 0x80c01480310012 0x4031800501e6 0x7401940218042) (w 0x13041ea87968053 0x1dcc15a80c7018a 0x230425187db1156 0x4031800501e6)) (q (w 0xa4348866f0b76 0x8400e821d0042 0x1494386401d843a 0x4031859f0f76) (w 0x149401480f08043 0x9041b58157003a 0x18c1cc80210036 0x104438340218002))))))))) (q (q (q (q (q (q (q (w 0x2fac00080630042 0x86007800100c6 0x18f4000809f00c5 0x189a014c0210d46) (w 0x18f44148b430106 0x8401186a30052 0x8411980b08053 0x8403f80788063)) (q (w 0xcc01e80308067 0x1da433b40238046 0x8401186410d9a 0xe64014801d0036) (w 0xedc54e830b0102 0xfbc3dc861e8053 0x1407983ef028a 0x149400184228063))) (q (q (w 0xcc19886908067 0xc60188623023a 0xc601881b316d9 0xdd42928003073d) (w 0x100a001c00501e6 0x27ac03140338002 0x2f9a020c00f0002 0x2ca022c419092a)) (q (w 0x34c21140498236 0x1460078621023a 0x3ca029ca4b0c4d 0xce45f54067800a) (w 0x1494007800100c6 0x7b445f8b3c80d3 0x3c03483bf078e 0x1c140ab8c070096)))) (q (q (q (w 0x12c000806301e6 0x23640184069801e 0x1d141ba892a80f3 0x20f4238802100f2) (w 0x14940348a770002 0xa010c00501e6 0xee4029801d058a 0xf140188a350036)) (q (w 0x29dc2928021076e 0xe034800100c6 0x226c03140218066 0x302018c0d30002) (w 0x840958031076e 0xe0348003002a 0x5400083210061 0xbf2010c0030232))) (q (q (w 0xfb40bf893b077e 0x1eac3ce889b0e4e 0x4031802104e6 0x18c4858015001e) (w 0x1403d40218002 0x149447f8575005a 0xb600184630042 0x23fc0168271068d)) (q (w 0x84292846314ee 0x864028402d8006 0xc0108315047a 0x8fc0b5863680a7) (w 0x6c02088330b3a 0x18c01686f300a6 0x8418a800f0002 0x34c02240038006))))) (q (q (q (q (w 0xc00480050e46 0x116415488a08043 0x421b873d0db2 0x1062010c43f0042) (w 0x2400287231112 0xa9406540098006 0x1b6413288a109fa 0x400484370e7a)) (q (w 0x44a004c021000a 0x1bdc3f0814304de 0x18c0fe8213008e 0xdd44af80010006) (w 0xabc39180d300e2 0x18c00280f30012 0x2601980030002 0x8600081f700c5))) (q (q (w 0xb6000859f00c5 0x4031889b0029 0xdd44b0863c8083 0x10400280f3005a) (w 0x24000806303fa 0x19ca004c021049e 0x5ec010c1b30f96 0x29e408c8020805b)) (q (w 0x46400186a30012 0x12421240218012 0x1e5c08682b506ca 0x1ccc25187db0cde) (w 0x18c069842d031e 0x8453c821d0002 0x1f40ab40418012 0x10433b86911816)))) (q (q (q (w 0x29e4001800100c6 0x144004c0210012 0xc26a4021855e 0x3c33e824f0042) (w 0x230c27b40218012 0x12c0f681fd001e 0x403180090042 0x2b3400081b68013)) (q (w 0x86004866d0776 0x2400180230ced 0xf417a87548083 0xb6a01ec009087e) (w 0x10b43ed82b101d2 0x2b74020803d1736 0x40018009076e 0x9c0f840418896))) (q (q (w 0x50c21983bd05e6 0x128c27b87db0276 0x7f42168be50e22 0x19dc2db800501e6) (w 0x10411d8a7907fa 0x40318021076e 0x1a12010c0090006 0xc01181610052)) (q (w 0x84171844b0012 0x8e00080631216 0xb54025870501e5 0x112c0008063002a) (w 0x9e011823b0012 0xefc47c82d30a11 0x57c014c23b0126 0x240108023004e)))))) (q (q (q (q (q (w 0x3d411987728083 0x11600480290006 0x9c01180210082 0x1a1407a80a08083) (w 0xa402086cd0b86 0xc0108023004e 0x4645ae40218012 0x403186a30d0a)) (q (w 0x5ba011c0210006 0xc00081190326 0x11da013c0150012 0x10fc11e803d05aa) (w 0x540138b49159e 0x8400480030002 0xf40148476802b 0x9e0048003087e))) (q (q (w 0x2d0c53c80450ce5 0x840138627023a 0x30a013c0150046 0x54013802981fa) (w 0x3345a240158012 0x8c00a86810326 0x2600780090042 0x1c56a80c90659)) (q (w 0x55c00280f31486 0x203c381876b1392 0x18c13683b706fa 0x1e004801b0002) (w 0x2cdc52188650119 0x2400d8399001e 0x1e0008063000e 0x22ac1e884310019)))) (q (q (q (w 0x7940f0837509ee 0xa7431c819f0b62 0x3cc4078865136a 0x14053801b04da) (w 0x1c00080630012 0xc2006c0330006 0x11ac4b14015800e 0xdd4127800d101e)) (q (w 0x540ab800501e6 0x6c13688b90292 0x8600080630012 0xb2011c24f073d) (w 0x13dc22680f90342 0x34407823f0046 0xdd40018007014e 0x540ab800501e6))) (q (q (w 0x2400d826d1172 0xe010800100c6 0x8400189610c4d 0x9b4407803906ea) (w 0x540ab800501e6 0x2400d800100c6 0x243e7801a8007 0xc003800100c6)) (q (w 0x68400e868c8003 0x8fc007867d02f6 0x540ab80030002 0x3400380090036) (w 0x7ba001c0dd0003 0x2e92003c1990512 0x2caa004c43b17aa 0xbc06a400d8002))))) (q (q (q (q (w 0x8340028605020e 0x4561400f851a 0x3c02189fc802b 0x24c1f682608037) (w 0x6e000801b13fa 0x96c13180df01a9 0xfc00d823703ae 0xa341068005001e)) (q (w 0x6e000852a801f 0xe291826b0005 0x18b400183ed0f71 0xa1c0f140038002) (w 0xa4c0e2858311de 0x23cc210835b05ae 0x190c211811b022a 0xfb44588061037a))) (q (q (w 0x410e850f0b8a 0xdc40278380803b 0x19e400e88fb0d0e 0x76000800501e6) (w 0x1a4c1ba834507a1 0x86000800501e6 0x1a4c1a280350881 0x12b406b84790002)) (q (w 0xf4c0328021048e 0x1427b80f3068a 0x22c2011c0010926 0x9e4fe811707be) (w 0x8c01381fb0cad 0x8e00084ad09ee 0x50c08e83bd08ad 0x27c43ee832d0276)))) (q (q (q (w 0xde41b884f50b8a 0x9c016c0010cae 0x1407983750d26 0x17ca013c00101ae) (w 0x1394017c05b0eba 0x1a9421586e10b2e 0x12b40138023085a 0x1a4a018c00109b2)) (q (w 0xce0008345100e 0x19e449b88f30ae5 0x841e9803308ca 0x1a940188693068a) (w 0x9c011842b085a 0x14079847909b2 0x412384ad01ae 0x9e21b802e8047))) (q (q (w 0x743eb81230c85 0x103a017c0010926 0x1a94216802f005a 0x1407984d90006) (w 0x401184ad01ae 0x4c216840c805f 0x4e00086a50d26 0x22f404583050ac5)) (q (w 0x13dc12e81150416 0xd1421683750846 0x171433486a50d26 0xbc009821d013a) (w 0x400280f30046 0x18b41a287b88027 0x4e01780130002 0x13cc26585ff0599))))))) (q (q (q (q (q (q (w 0x8c009826509ca 0x27a45904013895e 0x148a011c001086e 0x58c01088b11402) (w 0x75c15482c908ce 0xc0c21b848b0046 0x82011c0130f8a 0x4c3e2802f8606)) (q (w 0x27f424e89388063 0x1b8445882dd004e 0x4c0118a1f0062 0xecc11588828047) (w 0x133414b40278a46 0x9e4588523004e 0xecc040876f00e9 0x148c135802713fa))) (q (q (w 0xaac24440279162 0x9e01382a90026 0x4d2018c0011641 0x4c01380310332) (w 0x4e40a88132804f 0xb5c17581850412 0x10a41f8859902aa 0x1ee4039806d002e)) (q (w 0x97c46289f3023a 0xdc420781230c5a 0x1a9421685c50d0e 0x5e00082e30cd2) (w 0x195c016826d1391 0x19a4352842d081e 0x18447d40318002 0x3cc26c80310006)))) (q (q (q (w 0xc600280270046 0x9c4fe80071161 0xef408d8456800f 0x13dc09d8143005a) (w 0x171432b81fb0fba 0xb600086a5085a 0xc400180170039 0x3cc26c802d000e)) (q (w 0x9c0b48023000a 0x1600086a48007 0x4c21d802f0911 0x7440dd40038006) (w 0xe0c1d189470e92 0x108c08e8115080a 0x1a4c1a2800786de 0x4343800302ae))) (q (q (w 0x190c0a4805c8027 0x18b40498a71046e 0x24442e28423023a 0x195c106851704d6) (w 0x444d815d0e92 0x190c0a58368802f 0x18b40c18a710702 0x42e28423023a)) (q (w 0x135c00b80250322 0xdc174857b0b4a 0x195c135820d1242 0x2064289851703a2) (w 0x136444d815d0e92 0x1a1c001815708f2 0x33c00440178002 0xd62004c80d0dfe))))) (q (q (q (q (w 0xc0ab827307e6 0x242ae80010cd2 0x55c1f980f307da 0xc3438013002e) (w 0x431640098002 0x5e00086868027 0x19e200ec0010d25 0x429340238002)) (q (w 0x9e00086ae804b 0x190a016c0010d55 0x44a0402f8002 0xce00085ee8063) (w 0x2daa01ac00115cd 0x414240398002 0xfe0008922807b 0x2512020c0010689))) (q (q (w 0xf8c07940018002 0x2e00584088087 0x3ca022c31b01e5 0x4540ee4047819e) (w 0x290c03a40498236 0x13e23285848097 0x7ec0ae800f00e9 0x1460e48088801f)) (q (w 0x8c01380410f95 0x16e263839a80a7 0x2ea02ec04507cd 0xfd4174406184ea) (w 0x14602886e880c7 0x8a02fc11b00bd 0x4c2032c0130ffe 0x3ec028406983fe)))) (q (q (q (w 0x1ea44bf84bb0676 0x1b6233809080a3 0x8a038c0390a29 0x18a027c04f1806) (w 0x11b4551406387e2 0x661b2801880e7 0x11e02384ad00b9 0x72007c1fd001d)) (q (w 0x13c0ab8041000e 0x5c004802d0386 0xbc091801c800f 0x1f5c5da80710046) (w 0x1c0028001106a 0x2401681c302ae 0x1e00b8a090026 0x1c033800f0dad))) (q (q (w 0x1e00b8009007e 0xba402d833d1039 0x13e0a189968013 0x2c15c806f070d) (w 0x804180405b84ae 0x16e1b4805b121a 0x16c1ff88190011 0x1c5c4cb813b0286)) (q (w 0x1c01384a3002e 0x3c27b400982ae 0x283400e405d807e 0xa622980290046) (w 0xbc4030856901ed 0xf2c4198713038a 0x1dc03786d702b2 0x1d402581fb10d2)))))) (q (q (q (q (q (w 0x10dc3c1802f0052 0x163402d856d00ba 0x13c1b8844b0e2e 0x128c00b800900ce) (w 0x5a004c007004e 0x1c440d4806713e6 0x5c002842d0fb6 0x1c0048035004e)) (q (w 0x139c5308488800f 0x44148800c8013 0x462558108801b 0x4401e806b0015) (w 0x2e0ae871712aa 0x85410980d90399 0x460fe84ab0022 0x13dc12680d91549))) (q (q (w 0x4401e8997034a 0xba42ad857b0016 0xec14182e1006e 0x1c5c0ae81fd02f2) (w 0x2e0ae8b61085a 0x124212835705ed 0x12ac249802b0a32 0x11402140118952)) (q (w 0x441f683f3008e 0x29c200bc1570e2e 0x9ac01c8013041a 0x7a402a829d023a) (w 0x50c01d82d70afa 0x5c4cc8997005e 0x13640ab802b1032 0xec1f288568027)))) (q (q (q (w 0x127c3728a2d0276 0xb40008015132e 0x2c12380130386 0x55c003837d000a) (w 0xc402c83228003 0x226c1a4876b042a 0x20640fe880504e6 0x24530806c8017)) (q (w 0x2621b8a1f0912 0xc64265875100e9 0x124c4cc802f08ce 0x1612004c01f0012) (w 0x70c4cc802f08ce 0x1c005815d0012 0x94000839902ae 0x1a41bb84f68003))) (q (q (w 0x265c09d805706fe 0x74400882e11332 0x10b401588190e92 0x124c0a681c28013) (w 0x16d43f982368023 0x444cc802f0066 0x9ac01c815d041a 0x940ab87271136)) (q (w 0x24002801d0082 0x1c5c0008041003a 0x1d2000c02502ae 0x15bc057871505de) (w 0x8c3b984c505c2 0x574028802d00e6 0xbc02683990016 0x13c1ff88190f06))))) (q (q (q (q (w 0x55c25189970276 0x8e422980648013 0x9ac0558879086e 0x145c289807502ba) (w 0x2402087491136 0x55c0138783005e 0x60008035000e 0x155c10a805f00a9)) (q (w 0x4ec1de82eb0b02 0xdf40278443158a 0xde401684d90e2e 0xc0e1800f09ee) (w 0x1c001803f00ce 0xbcc0f840038002 0x260fe84f7077a 0x1f2c18e83130d95))) (q (q (w 0x5742cb80410042 0x2f9452384330012 0x19c2518717085a 0x34029400988f2) (w 0x2400282650a9a 0x62002c01b004e 0x18c02f842506c6 0xbac18085570b0e)) (q (w 0x222c043821506f2 0x14016800f00ba 0x26644cb802f0276 0x1c5c003837d009e) (w 0x19c00180270946 0x2 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u30 := (R u62 (R u32 (R u26 Z1494 26) 32) 62)
  have u96 := (R u32 Z1587 32)
  have u33 := (R u97 Z1640 97)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u190 := (R (R u62 (R (R (R (R Z3181 u30 30) u46 46) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3433 u208 208)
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
  have good : Claims4 f s2227489 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u26 Z1226 26) 57),Z2394,Z3997⟩,⟨Z474,Z1549,(R (R Z2722 u61 61) u181 181),Z4117⟩,⟨(R u71 Z721 71),Z1851,Z3097,(R u71 Z721 71)⟩,⟨Z1003,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3547,Z1003⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R (R (R Z1345 u28 28) u59 59) u155 155),(R (R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64) u176 176),Z4021⟩,⟨Z532,(R (R (R u32 (R (R Z1613 u28 28) u30 30) 32) u64 64) u160 160),(R u62 Z2761 62),Z4153⟩,⟨(R (R Z789 u96 96) u112 112),(R u6 Z1924 6),(R (R Z3260 u123 123) u125 125),(R (R Z789 u96 96) u112 112)⟩,⟨Z1057,(R (R Z2192 u44 44) u171 171),Z3756,Z1057⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1422 u90 90) u96 96),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z4044⟩,⟨Z580,Z1746,Z2812,Z580⟩,⟨(R u50 (R u26 Z860 26) 50),(R u7 Z1973 7),Z3353,(R u50 (R u26 Z860 26) 50)⟩,⟨(R u7 Z1116 7),Z2263,Z3929,(R u7 Z1116 7)⟩⟩,⟨⟨(R u1 Z379 1),(R Z1479 u125 125),(R (R Z2646 u119 119) u123 123),Z4081⟩,⟨(R u70 Z668 70),(R Z1797 u67 67),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u70 Z668 70)⟩,⟨Z942,(R u48 Z2022 48),Z3425,Z942⟩,⟨(R u32 Z1172 32),(R (R Z2327 u105 105) u125 125),(R Z3973 u60 60),(R u32 Z1172 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z1234 57),Z2420,Z4005⟩,⟨Z493,Z1571,(R (R Z2747 u119 119) u125 125),Z4122⟩,⟨(R u71 Z729 71),Z1866,(R (R Z3101 u122 122) u123 123),(R u71 Z729 71)⟩,⟨Z1019,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3641,Z1019⟩⟩,⟨⟨(R u70 Z271 70),Z1353,(R (R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64) u176 176),Z4027⟩,⟨(R (R (R Z553 u28 28) u44 44) u140 140),(R u97 (R u65 Z1679 65) 97),(R u62 (R u50 Z2770 50) 62),Z4158⟩,⟨(R u1 Z798 1),(R u70 Z1944 70),(R (R (R Z3314 u96 96) u112 112) u126 126),(R u1 Z798 1)⟩,⟨(R u6 Z1073 6),Z2201,Z3866,(R u6 Z1073 6)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z1450 u30 30) u61 61) u157 157),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4065⟩,⟨Z599,(R Z1768 u33 33),Z2817,Z599⟩,⟨Z898,(R u7 Z1978 7),Z3380,Z898⟩,⟨(R u7 Z1124 7),(R Z2271 u112 112),Z3940,(R u7 Z1124 7)⟩⟩,⟨⟨Z421,(R (R (R Z1533 u90 90) u96 96) u126 126),Z2681,(R Z4087 u60 60)⟩,⟨(R u70 Z677 70),(R (R (R Z1820 u44 44) u52 52) u164 164),(R Z2907 u119 119),(R u70 Z677 70)⟩,⟨Z951,Z2043,Z3445,Z951⟩,⟨Z1186,(R (R Z2379 u112 112) u126 126),Z3981,Z1186⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u26 Z1277 26),Z2425,(R Z4009 u60 60)⟩,⟨Z507,Z1576,(R (R Z2752 u119 119) u125 125),Z4128⟩,⟨Z739,(R u97 Z1884 97),Z3231,Z739⟩,⟨(R Z1028 u5 5),(R Z2165 u105 105),Z3663,(R Z1028 u5 5)⟩⟩,⟨⟨(R u70 Z278 70),(R Z1371 u123 123),(R u57 (R u50 Z2497 50) 57),Z4033⟩,⟨Z562,Z1693,(R (R Z2800 u114 114) u126 126),Z4164⟩,⟨(R u1 Z806 1),(R u70 Z1950 70),Z3319,(R u1 Z806 1)⟩,⟨(R u70 Z1093 70),(R (R Z2220 u105 105) u123 123),Z3905,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1459,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4071⟩,⟨Z622,(R u97 Z1775 97),Z2821,Z622⟩,⟨Z911,(R u71 Z1999 71),Z3386,Z911⟩,⟨(R u7 Z1130 7),(R (R (R Z2297 u46 46) u61 61) u173 173),Z3951,(R u7 Z1130 7)⟩⟩,⟨⟨(R u26 Z433 26),(R u32 Z1537 32),Z2691,Z4104⟩,⟨(R u7 Z691 7),Z1830,(R u57 Z2926 57),(R u7 Z691 7)⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),(R u57 Z2070 57),Z3505,(R (R (R Z976 u28 28) u52 52) u148 148)⟩,⟨Z1202,(R u48 Z2384 48),Z3987,Z1202⟩⟩⟩,⟨⟨⟨Z162,(R (R (R (R u26 Z1294 26) u30 30) u58 58) u154 154),(R Z2431 u112 112),Z4015⟩,⟨(R (R Z524 u67 67) u73 73),(R Z1584 u96 96),Z2757,Z4135⟩,⟨(R u48 Z752 48),Z1892,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u48 Z752 48)⟩,⟨Z1045,Z2170,Z3689,Z1045⟩⟩,⟨⟨(R u71 Z301 71),Z1409,(R u121 (R u97 Z2528 97) 121),Z4038⟩,⟨Z576,(R u50 Z1710 50),Z2807,Z576⟩,⟨(R u50 Z852 50),(R u7 Z1965 7),Z3325,(R u50 Z852 50)⟩,⟨(R u70 Z1103 70),Z2253,Z3917,(R u70 Z1103 70)⟩⟩,⟨⟨(R u1 Z370 1),Z1471,(R (R Z2641 u119 119) u123 123),Z4076⟩,⟨(R u6 Z638 6),(R u97 Z1783 97),Z2859,(R u6 Z638 6)⟩,⟨Z921,(R u48 Z2013 48),Z3413,Z921⟩,⟨(R u71 Z1150 71),Z2306,Z3961,(R u71 Z1150 71)⟩⟩,⟨⟨Z443,(R u32 Z1541 32),Z2700,(R Z4110 u60 60)⟩,⟨(R u7 Z704 7),Z1847,(R u121 Z2943 121),(R u7 Z704 7)⟩,⟨Z998,(R u57 Z2083 57),Z3522,Z998⟩,⟨Z1216,(R u48 Z2388 48),Z3993,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u57 Z1229 57),Z2398,Z3998⟩,⟨Z481,Z1550,(R (R Z2725 u61 61) u181 181),Z4118⟩,⟨(R u71 Z723 71),Z1852,Z3098,(R u71 Z723 71)⟩,⟨Z1004,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3610,Z1004⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R (R (R Z1346 u28 28) u59 59) u155 155),(R (R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64) u176 176),Z4022⟩,⟨(R (R (R Z550 u28 28) u44 44) u140 140),(R u97 (R u65 Z1670 65) 97),(R u62 (R u50 Z2764 50) 62),Z4154⟩,⟨(R (R Z790 u96 96) u112 112),(R (R Z1926 u46 46) u166 166),(R (R (R Z3263 u119 119) u123 123) u125 125),(R (R Z790 u96 96) u112 112)⟩,⟨(R u6 Z1060 6),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3823,(R u6 Z1060 6)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1423 u90 90) u96 96),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R Z4045 u60 60)⟩,⟨Z583,Z1751,Z2813,Z583⟩,⟨(R u50 (R u26 Z863 26) 50),(R u7 Z1974 7),Z3372,(R u50 (R u26 Z863 26) 50)⟩,⟨(R u7 Z1118 7),Z2264,Z3931,(R u7 Z1118 7)⟩⟩,⟨⟨(R u1 Z383 1),(R Z1480 u125 125),Z2678,Z4084⟩,⟨(R u70 Z670 70),Z1799,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u70 Z670 70)⟩,⟨(R (R Z945 u67 67) u81 81),(R u48 Z2025 48),Z3427,(R (R Z945 u67 67) u81 81)⟩,⟨(R u32 Z1174 32),(R (R Z2328 u105 105) u125 125),Z3977,(R u32 Z1174 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z1235 57),Z2421,Z4006⟩,⟨Z495,Z1572,(R (R Z2748 u119 119) u125 125),Z4123⟩,⟨(R u71 Z730 71),(R (R Z1874 u5 5) u33 33),(R (R Z3102 u122 122) u123 123),(R u71 Z730 71)⟩,⟨Z1022,Z2154,Z3645,Z1022⟩⟩,⟨⟨(R u70 Z272 70),Z1360,Z2488,Z4028⟩,⟨Z556,(R u97 (R u65 Z1682 65) 97),(R u62 (R u50 Z2771 50) 62),(R Z4159 u60 60)⟩,⟨(R u1 Z800 1),(R u70 Z1946 70),(R (R (R Z3316 u96 96) u112 112) u126 126),(R u1 Z800 1)⟩,⟨(R u70 Z1086 70),Z2203,Z3868,(R u70 Z1086 70)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z1451 u30 30) u61 61) u157 157),Z2594,Z4066⟩,⟨(R Z601 u5 5),(R Z1769 u33 33),Z2818,(R Z601 u5 5)⟩,⟨Z902,(R u71 Z1988 71),Z3382,Z902⟩,⟨(R u7 Z1126 7),(R Z2274 u112 112),Z3943,(R u7 Z1126 7)⟩⟩,⟨⟨(R u26 Z424 26),Z1534,Z2682,Z4089⟩,⟨(R u70 Z679 70),(R (R (R Z1823 u44 44) u52 52) u164 164),(R Z2908 u119 119),(R u70 Z679 70)⟩,⟨Z952,(R Z2059 u112 112),Z3446,Z952⟩,⟨Z1190,(R (R Z2381 u112 112) u126 126),Z3982,Z1190⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R (R u26 Z1291 26) u28 28) u30 30) u58 58) u154 154),Z2427,(R Z4010 u60 60)⟩,⟨Z510,Z1578,Z2753,(R Z4129 u60 60)⟩,⟨(R u48 Z746 48),Z1886,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u48 Z746 48)⟩,⟨Z1032,(R (R Z2166 u105 105) u122 122),Z3665,Z1032⟩⟩,⟨⟨(R u70 Z279 70),(R Z1372 u123 123),(R u57 Z2499 57),Z4034⟩,⟨Z563,Z1704,(R (R Z2801 u114 114) u126 126),(R Z4166 u60 60)⟩,⟨(R Z814 u145 145),(R u70 Z1951 70),Z3320,(R Z814 u145 145)⟩,⟨(R u70 Z1095 70),(R (R Z2222 u105 105) u123 123),Z3909,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1465,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4072⟩,⟨(R (R Z627 u69 69) u73 73),Z1777,Z2823,(R (R Z627 u69 69) u73 73)⟩,⟨Z913,(R u71 Z2002 71),Z3388,Z913⟩,⟨(R u71 Z1142 71),(R (R (R Z2299 u46 46) u61 61) u173 173),Z3955,(R u71 Z1142 71)⟩⟩,⟨⟨Z434,(R u32 Z1538 32),Z2692,Z4107⟩,⟨(R u7 Z694 7),Z1834,(R u57 Z2927 57),(R u7 Z694 7)⟩,⟨Z982,(R u57 Z2074 57),Z3517,Z982⟩,⟨(R Z1210 u96 96),(R u48 Z2385 48),Z3988,(R Z1210 u96 96)⟩⟩⟩,⟨⟨⟨Z164,(R (R (R (R (R u26 Z1295 26) u28 28) u30 30) u58 58) u154 154),(R Z2432 u112 112),Z4017⟩,⟨(R (R Z526 u67 67) u73 73),(R u32 Z1595 32),(R u62 (R u50 Z2758 50) 62),Z4136⟩,⟨(R u48 (R u32 Z755 32) 48),(R u97 Z1895 97),Z3247,(R u48 (R u32 Z755 32) 48)⟩,⟨(R (R Z1051 u69 69) u81 81),Z2181,Z3690,(R (R Z1051 u69 69) u81 81)⟩⟩,⟨⟨(R u71 Z302 71),Z1410,(R u121 (R u97 Z2531 97) 121),Z4039⟩,⟨Z577,(R Z1715 u33 33),Z2808,Z577⟩,⟨(R u50 (R u26 Z854 26) 50),(R u7 Z1967 7),Z3327,(R u50 (R u26 Z854 26) 50)⟩,⟨Z1105,Z2257,Z3919,Z1105⟩⟩,⟨⟨(R u1 Z373 1),(R Z1476 u125 125),(R (R Z2642 u119 119) u123 123),Z4078⟩,⟨(R u70 Z661 70),(R u97 Z1784 97),Z2869,(R u70 Z661 70)⟩,⟨Z929,(R u48 Z2016 48),Z3415,Z929⟩,⟨(R u71 Z1153 71),Z2317,Z3967,(R u71 Z1153 71)⟩⟩,⟨⟨Z460,(R u32 Z1543 32),Z2706,Z4112⟩,⟨(R u7 Z706 7),Z1848,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u7 Z706 7)⟩,⟨Z1000,(R Z2086 u33 33),Z3524,Z1000⟩,⟨(R u57 (R u26 Z1220 26) 57),(R u48 Z2389 48),Z3994,(R u57 (R u26 Z1220 26) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z1231 57),Z2399,Z4003⟩,⟨Z484,Z1553,Z2736,Z4119⟩,⟨(R u71 Z726 71),Z1854,(R (R Z3099 u122 122) u123 123),(R u71 Z726 71)⟩,⟨Z1006,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3613,Z1006⟩⟩,⟨⟨(R u6 Z263 6),(R (R (R Z1347 u28 28) u59 59) u155 155),(R (R (R u48 (R Z2459 u46 46) 48) u64 64) u176 176),Z4023⟩,⟨(R (R (R Z551 u28 28) u44 44) u140 140),(R u97 (R u65 Z1673 65) 97),(R u50 Z2765 50),(R Z4155 u60 60)⟩,⟨(R (R Z791 u96 96) u112 112),(R u70 Z1935 70),Z3295,(R (R Z791 u96 96) u112 112)⟩,⟨(R u6 Z1063 6),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3824,(R u6 Z1063 6)⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R (R Z1424 u90 90) u96 96),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z4047⟩,⟨Z590,Z1754,Z2814,Z590⟩,⟨(R (R (R (R Z895 u66 66) u81 81) u90 90) u114 114),(R u7 Z1976 7),Z3373,(R (R (R (R Z895 u66 66) u81 81) u90 90) u114 114)⟩,⟨(R u7 Z1120 7),Z2265,(R Z3933 u60 60),(R u7 Z1120 7)⟩⟩,⟨⟨(R u1 Z385 1),(R (R (R Z1529 u90 90) u96 96) u126 126),Z2679,Z4085⟩,⟨(R u70 Z674 70),Z1800,Z2896,(R u70 Z674 70)⟩,⟨(R (R Z947 u67 67) u81 81),(R u48 Z2028 48),Z3441,(R (R Z947 u67 67) u81 81)⟩,⟨(R u32 Z1178 32),Z2360,Z3979,(R u32 Z1178 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1255 121),Z2422,Z4007⟩,⟨Z496,Z1573,(R (R Z2750 u119 119) u125 125),Z4126⟩,⟨(R u71 Z732 71),(R (R Z1875 u5 5) u33 33),(R Z3103 u123 123),(R u71 Z732 71)⟩,⟨(R Z1025 u5 5),Z2158,Z3651,(R Z1025 u5 5)⟩⟩,⟨⟨(R u70 Z273 70),Z1365,(R u57 (R u50 Z2490 50) 57),(R Z4029 u60 60)⟩,⟨Z557,(R u97 (R u65 Z1685 65) 97),Z2782,Z4161⟩,⟨(R u1 Z802 1),(R u70 Z1947 70),Z3317,(R u1 Z802 1)⟩,⟨(R u70 Z1089 70),(R (R Z2217 u105 105) u123 123),Z3900,(R u70 Z1089 70)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z1453 u30 30) u61 61) u157 157),Z2610,Z4067⟩,⟨(R Z602 u5 5),(R Z1772 u33 33),Z2819,(R Z602 u5 5)⟩,⟨Z905,(R u71 Z1993 71),Z3384,Z905⟩,⟨(R u7 Z1127 7),Z2276,Z3945,(R u7 Z1127 7)⟩⟩,⟨⟨Z425,(R u32 Z1535 32),Z2683,Z4102⟩,⟨Z682,(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z2909 u119 119),Z682⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),(R Z2061 u112 112),Z3500,(R (R (R Z973 u28 28) u52 52) u148 148)⟩,⟨Z1193,Z2382,Z3985,Z1193⟩⟩⟩,⟨⟨⟨Z141,(R (R (R (R (R u26 Z1292 26) u28 28) u30 30) u58 58) u154 154),(R Z2429 u112 112),Z4013⟩,⟨(R (R Z521 u67 67) u73 73),Z1579,(R u50 Z2754 50),Z4131⟩,⟨(R u48 (R u32 Z749 32) 48),(R u97 Z1889 97),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u48 (R u32 Z749 32) 48)⟩,⟨Z1034,(R (R Z2167 u105 105) u122 122),Z3666,Z1034⟩⟩,⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R Z1373 u123 123),(R u57 Z2503 57),Z4036⟩,⟨Z574,(R u50 Z1705 50),(R (R Z2804 u114 114) u126 126),Z574⟩,⟨Z845,Z1958,Z3321,Z845⟩,⟨(R u70 Z1099 70),Z2251,Z3911,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1466,Z2623,Z4073⟩,⟨(R (R Z628 u69 69) u73 73),Z1778,Z2824,(R (R Z628 u69 69) u73 73)⟩,⟨Z916,(R Z2005 u119 119),Z3390,Z916⟩,⟨(R u71 Z1144 71),(R (R (R Z2301 u46 46) u61 61) u173 173),Z3957,(R u71 Z1144 71)⟩⟩,⟨⟨(R u26 Z437 26),(R u32 Z1539 32),Z2693,Z4108⟩,⟨(R u7 Z697 7),Z1835,(R u57 Z2928 57),(R u7 Z697 7)⟩,⟨Z987,(R u57 Z2076 57),Z3519,Z987⟩,⟨(R Z1213 u96 96),(R u48 Z2386 48),Z3991,(R Z1213 u96 96)⟩⟩⟩,⟨⟨⟨Z187,Z1322,(R Z2433 u112 112),Z4018⟩,⟨Z527,(R (R (R u32 (R (R Z1609 u28 28) u30 30) 32) u64 64) u160 160),(R u50 Z2759 50),(R Z4137 u60 60)⟩,⟨(R u48 (R u32 Z758 32) 48),(R u6 Z1912 6),(R (R (R Z3258 u119 119) u123 123) u125 125),(R u48 (R u32 Z758 32) 48)⟩,⟨(R (R Z1053 u69 69) u81 81),Z2183,Z3692,(R (R Z1053 u69 69) u81 81)⟩⟩,⟨⟨(R u71 Z303 71),Z1411,(R u50 Z2547 50),Z4042⟩,⟨Z578,(R u97 Z1721 97),Z2810,Z578⟩,⟨(R u26 Z856 26),(R u7 Z1968 7),Z3328,(R u26 Z856 26)⟩,⟨Z1110,Z2258,Z3921,Z1110⟩⟩,⟨⟨(R u1 Z376 1),(R Z1477 u125 125),(R Z2644 u123 123),Z4079⟩,⟨(R u70 Z664 70),(R u97 Z1786 97),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u70 Z664 70)⟩,⟨Z931,Z2017,Z3417,Z931⟩,⟨(R Z1158 u119 119),(R (R Z2323 u105 105) u125 125),Z3969,(R Z1158 u119 119)⟩⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),(R u32 Z1544 32),Z2712,Z4113⟩,⟨(R u71 Z714 71),Z1849,Z3095,(R u71 Z714 71)⟩,⟨Z1001,Z2117,Z3545,Z1001⟩,⟨(R u57 (R u26 Z1223 26) 57),(R u48 Z2390 48),Z3995,(R u57 (R u26 Z1223 26) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z1232 57),Z2419,Z4004⟩,⟨Z490,Z1560,Z2745,(R Z4120 u60 60)⟩,⟨(R u71 Z727 71),Z1860,(R (R Z3100 u122 122) u123 123),(R u71 Z727 71)⟩,⟨Z1013,(R (R (R Z2142 u46 46) u58 58) u170 170),Z3632,Z1013⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1350,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z4026⟩,⟨(R (R (R Z552 u28 28) u44 44) u140 140),(R u97 (R u65 Z1676 65) 97),(R u50 Z2766 50),Z4157⟩,⟨(R u1 Z795 1),(R u70 Z1940 70),(R (R (R Z3313 u96 96) u112 112) u126 126),(R u1 Z795 1)⟩,⟨(R u6 Z1069 6),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3854,(R u6 Z1069 6)⟩⟩,⟨⟨Z315,Z1428,(R (R (R u50 Z2566 50) u58 58) u178 178),Z4063⟩,⟨Z596,Z1763,Z2815,Z596⟩,⟨(R (R (R (R Z896 u66 66) u81 81) u90 90) u114 114),(R u7 Z1977 7),Z3375,(R (R (R (R Z896 u66 66) u81 81) u90 90) u114 114)⟩,⟨(R u7 Z1122 7),Z2269,Z3937,(R u7 Z1122 7)⟩⟩,⟨⟨(R u1 Z386 1),(R (R (R Z1530 u90 90) u96 96) u126 126),Z2680,Z4086⟩,⟨(R u70 Z676 70),Z1812,(R Z2906 u119 119),(R u70 Z676 70)⟩,⟨(R (R Z950 u67 67) u81 81),Z2034,Z3443,(R (R Z950 u67 67) u81 81)⟩,⟨(R u32 Z1181 32),Z2362,Z3980,(R u32 Z1181 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1263 u73 73) u81 81) u90 90),Z2424,Z4008⟩,⟨Z506,Z1575,(R Z2751 u125 125),Z4127⟩,⟨Z735,(R u97 Z1883 97),Z3211,Z735⟩,⟨(R Z1027 u5 5),(R (R Z2164 u105 105) u122 122),Z3661,(R Z1027 u5 5)⟩⟩,⟨⟨(R u70 Z277 70),(R Z1370 u123 123),(R u57 (R u50 Z2493 50) 57),Z4031⟩,⟨Z561,(R (R u97 Z1687 97) u105 105),Z2783,(R Z4162 u60 60)⟩,⟨(R u1 Z804 1),(R u70 Z1949 70),Z3318,(R u1 Z804 1)⟩,⟨(R u70 Z1091 70),(R (R Z2219 u105 105) u123 123),Z3903,(R u70 Z1091 70)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1455,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4068⟩,⟨Z616,(R u97 Z1774 97),Z2820,Z616⟩,⟨Z907,(R u71 Z1997 71),Z3385,Z907⟩,⟨(R u7 Z1129 7),Z2287,Z3949,(R u7 Z1129 7)⟩⟩,⟨⟨(R u26 Z431 26),(R u32 Z1536 32),Z2690,Z4103⟩,⟨(R u7 Z688 7),Z1826,(R Z2910 u119 119),(R u7 Z688 7)⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),(R u57 Z2067 57),Z3501,(R (R (R Z975 u28 28) u52 52) u148 148)⟩,⟨Z1196,(R u48 Z2383 48),Z3986,Z1196⟩⟩⟩,⟨⟨⟨Z161,(R (R (R (R u26 Z1293 26) u28 28) u58 58) u154 154),(R Z2430 u112 112),Z4014⟩,⟨(R (R Z522 u67 67) u73 73),(R Z1581 u96 96),(R u62 Z2755 62),Z4134⟩,⟨(R u32 Z751 32),(R u97 Z1890 97),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u32 Z751 32)⟩,⟨Z1039,(R (R Z2168 u105 105) u122 122),Z3668,Z1039⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1374 u123 123),(R u121 Z2525 121),Z4037⟩,⟨Z575,(R u50 Z1707 50),(R (R Z2805 u114 114) u126 126),Z575⟩,⟨(R u26 Z847 26),(R u7 Z1962 7),Z3323,(R u26 Z847 26)⟩,⟨(R u70 Z1102 70),Z2252,Z3915,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1468,Z2624,(R Z4074 u60 60)⟩,⟨Z633,Z1780,Z2829,Z633⟩,⟨Z919,Z2011,Z3412,Z919⟩,⟨(R u71 Z1148 71),Z2304,Z3959,(R u71 Z1148 71)⟩⟩,⟨⟨(R u26 Z440 26),(R u32 Z1540 32),(R Z2696 u114 114),Z4109⟩,⟨(R u7 Z701 7),Z1846,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 Z701 7)⟩,⟨Z996,(R u57 Z2080 57),Z3521,Z996⟩,⟨(R Z1214 u96 96),(R u48 Z2387 48),Z3992,(R Z1214 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z1344 u28 28) u59 59) u155 155),(R u48 Z2444 48),Z4020⟩,⟨Z528,(R (R (R u32 (R (R Z1610 u28 28) u30 30) 32) u64 64) u160 160),(R u50 Z2760 50),Z4139⟩,⟨Z766,(R u6 Z1918 6),(R (R (R Z3259 u119 119) u123 123) u125 125),Z766⟩,⟨(R (R Z1056 u69 69) u81 81),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3706,(R (R Z1056 u69 69) u81 81)⟩⟩,⟨⟨(R u71 Z311 71),Z1421,(R u50 Z2560 50),Z4043⟩,⟨Z579,(R u97 Z1724 97),Z2811,Z579⟩,⟨(R u50 Z858 50),(R u7 Z1971 7),Z3352,(R u50 Z858 50)⟩,⟨(R u7 Z1113 7),Z2259,Z3927,(R u7 Z1113 7)⟩⟩,⟨⟨(R u1 Z377 1),(R Z1478 u125 125),(R (R Z2645 u119 119) u123 123),Z4080⟩,⟨(R u70 Z667 70),Z1789,(R (R (R Z2881 u52 52) u64 64) u184 184),(R u70 Z667 70)⟩,⟨Z933,(R u48 Z2019 48),Z3424,Z933⟩,⟨Z1163,(R (R Z2325 u105 105) u125 125),Z3971,Z1163⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z1547,(R (R Z2721 u61 61) u181 181),Z4114⟩,⟨(R u71 Z720 71),Z1850,Z3096,(R u71 Z720 71)⟩,⟨Z1002,Z2126,Z3546,Z1002⟩,⟨(R u57 (R u26 Z1225 26) 57),(R u48 Z2392 48),Z3996,(R u57 (R u26 Z1225 26) 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
