import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s2195390 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3506559) (lf 548899) (lf 548899)) (lf 128104984289445) (lf 6241755205) (lf 61030076833839)) (node (node (lf 139273) (lf 12215001142) (lf 139273) (lf 139273)) (lf 11215841098488869093392) (lf 16711950553) (lf 1121530463204868280)) (node (node (lf 7969822186296669536392) (lf 126458870415456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297241) (lf 8523604047) (lf 3408153)) (node (lf 10805829785) (lf 13356277955) (lf 16712016103) (lf 3359063))) (node (node (node (lf 565253) (lf 14630469637) (lf 565253) (lf 565253)) (lf 102815948431523) (lf 5436465223) (lf 131407411994831)) (node (node (lf 14161191059) (lf 16912621692) (lf 14161191059) (lf 14161191059)) (lf 417811) (lf 122610245066907) (lf 2089087)) (node (node (lf 102815008776339) (lf 138554572243056) (lf 102815008776339) (lf 102815008776339)) (lf 103916399648923) (lf 1585320401457348688) (lf 3457321)) (node (lf 15235113123) (lf 6912860231) (lf 131407546245323) (lf 3490145))) (node (node (node (lf 11342651529) (lf 1187847) (lf 11342651529) (lf 11342651529)) (lf 4094009381) (lf 16040714439) (lf 1657386792662171728)) (node (node (lf 85771907383428) (lf 119858042454056) (lf 85771907383428) (lf 85771907383428)) (lf 4094107669) (lf 8389402717) (lf 3219847)) (node (lf 10805813403) (lf 12685107373) (lf 1013431976714764448) (lf 3408183)) (node (lf 30239724216359) (lf 15638143185) (lf 8389533805) (lf 3457387))) (node (node (node (lf 253969) (lf 15436144742) (lf 253969) (lf 253969)) (lf 4228259887) (lf 8855446076609906966672) (lf 3031090)) (node (node (lf 819738705199775878) (lf 139650191573046) (lf 819738705199775878) (lf 819738705199775878)) (lf 101167352135846) (lf 1135030266232520860) (lf 3244301)) (node (lf 6375596059) (lf 11732696719070832476190) (lf 196819964190790) (lf 3547567)) (node (lf 127005875298467) (lf 129206375243971) (lf 1135039063399415980) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 1106053) (lf 1597573) (lf 1597573)) (lf 8560118009301034123428) (lf 13758980293) (lf 69826438291503)) (node (node (lf 1187977) (lf 14630920282) (lf 1187977) (lf 1187977)) (lf 132503030849709) (lf 136354476007576) (lf 208915598770236)) (node (node (lf 32437539397651) (lf 138553498501216) (lf 32437539397651) (lf 32437539397651)) (lf 136901614182553) (lf 140202833862875) (lf 3162395)) (node (lf 15100813469) (lf 13624729795) (lf 136905372803241) (lf 3490135))) (node (node (node (lf 1613957) (lf 15435874309) (lf 1613957) (lf 1613957)) (lf 129204361715875) (lf 7449731147) (lf 140203773452495)) (node (node (lf 12013756563) (lf 100065759117336) (lf 12013756563) (lf 12013756563)) (lf 3959840803) (lf 999920078253867162) (lf 210015244501054)) (node (node (lf 837756402579759250) (lf 139654889193596) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366643826842) (lf 1585320401457250336) (lf 3244331)) (node (lf 303139) (lf 15503843527) (lf 1071986469458690250) (lf 3424613))) (node (node (node (lf 630801) (lf 10201653272) (lf 630801) (lf 630801)) (lf 11611234469) (lf 62128917192783) (lf 1657386792527724592)) (node (node (lf 1677910035) (lf 131952670539816) (lf 1677910035) (lf 1677910035)) (lf 1387139474911428628) (lf 8389369933) (lf 3350935)) (node (lf 12684894365) (lf 139100906021021) (lf 15772475619) (lf 3522871)) (node (lf 56628540137507) (lf 1044953874094915720) (lf 68727060930605) (lf 3375473))) (node (node (node (lf 9961593105864873607174) (lf 16107233392) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 22817767492) (lf 1859795)) (node (node (lf 18143619768341) (lf 128655343566906) (lf 18143619768341) (lf 18143619768341)) (lf 100617260679318) (lf 6510338139) (lf 3211535)) (node (lf 10805829787) (lf 12685025441) (lf 131407277777123) (lf 3244363)) (node (lf 8486322024707295297670) (lf 129207314800843) (lf 1957999) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 10200743941) (lf 1335443) (lf 1335443)) (lf 8560118009301034107016) (lf 14832771277) (lf 132507192090831)) (node (node (lf 1204243) (lf 15436226662) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 1558297154291458074) (lf 139104664527069)) (node (node (lf 10404224882845128286226) (lf 16644882534) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638710399003) (lf 140202699612367) (lf 3178785)) (node (lf 2617548835) (lf 5167947843) (lf 1925227) (lf 3440987))) (node (node (node (lf 319495) (lf 16107044869) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 14027448523) (lf 8855513644349823500462)) (node (node (lf 1677893651) (lf 126454038577176) (lf 1677893651) (lf 1677893651)) (lf 12282388627) (lf 1810525) (lf 2089198)) (node (lf 2214830107) (lf 1548349) (lf 123710025212065) (lf 3309873)) (node (lf 368677) (lf 13356277897) (lf 1071985919098699946) (lf 3359079))) (node (node (node (lf 1679505) (lf 12214919222) (lf 1679505) (lf 1679505)) (lf 15906250925) (lf 14027448525) (lf 132507057660081)) (node (node (lf 2080563219) (lf 102266795671606) (lf 2080563219) (lf 2080563219)) (lf 34638441930775) (lf 139103322218715) (lf 3514795)) (node (lf 14832607389) (lf 34638576148527) (lf 15772442787) (lf 3440955)) (node (lf 96218610196643) (lf 58829979623499) (lf 139104396091627) (lf 3482023))) (node (node (node (lf 1302663) (lf 16912539772) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 186923151294484) (lf 16980582645)) (node (node (lf 10330428896601853558792) (lf 139650460008506) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339772715033) (lf 8523620447) (lf 3326223)) (node (lf 14966579355) (lf 12617973920) (lf 1071984270166999238) (lf 3244369)) (node (lf 10920724719606218145828) (lf 1679437) (lf 62129856929839) (lf 3473789)))) (node (node (node (node (lf 1089541) (lf 12214255621) (lf 1089541) (lf 1089541)) (lf 58827831861283) (lf 15906611405) (lf 132507192058031)) (node (node (lf 3422740499) (lf 16107315312) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 122610379350219) (lf 139104597409980)) (node (node (lf 102815008792731) (lf 16644915306) (lf 102815008792731) (lf 102815008792731)) (lf 11584834534455804051482) (lf 1144037465621479582) (lf 3227943)) (node (lf 11476967587) (lf 112163408068740) (lf 1630363545496281162) (lf 3342687))) (node (node (node (lf 1368199) (lf 16912449541) (lf 1368199) (lf 1368199)) (lf 4094009387) (lf 13893198023) (lf 1974385)) (node (node (lf 204821) (lf 138548666662936) (lf 204821) (lf 204821)) (lf 3825623077) (lf 6241869901) (lf 17114710238)) (node (lf 2214830101) (lf 68723570860077) (lf 123709890961569) (lf 3473717)) (node (lf 94569074278532) (lf 14564253833) (lf 8389501035) (lf 3539303))) (node (node (node (lf 1417373) (lf 14630838362) (lf 1417373) (lf 1417373)) (lf 8707709976289488486564) (lf 15101206733) (lf 8892402629997261095088)) (node (node (lf 100615582834835) (lf 128655075131446) (lf 100615582834835) (lf 100615582834835)) (lf 11437260579666835947558) (lf 139103322218701) (lf 3211529)) (node (lf 4228128799) (lf 69823216705567) (lf 23891640356) (lf 3162431)) (node (lf 127005338443943) (lf 12175328513094859710530) (lf 139104127639725) (lf 3424627))) (node (node (node (lf 1695903) (lf 10201735192) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 22952001558) (lf 136904835801273)) (node (node (lf 119309428007061) (lf 131956025983066) (lf 119309428007061) (lf 119309428007061)) (lf 12416639129) (lf 6376087631) (lf 3162391)) (node (lf 53328528793625) (lf 1597507) (lf 1071983720075411622) (lf 3424597)) (node (lf 128104447402149) (lf 7315497035) (lf 69826572574799) (lf 3383707))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 57349) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521160357) (lf 7315497029) (lf 69826438324303)) (node (node (lf 270353) (lf 12482723857) (lf 270353) (lf 270353)) (lf 11216124826914795126800) (lf 15101272217) (lf 136904768684216)) (node (node (lf 7969822190145161576584) (lf 128657893703776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416524441) (lf 8523603999) (lf 3424537)) (node (lf 123705863954585) (lf 13624713411) (lf 136904835915945) (lf 3408215))) (node (node (node (lf 1122437) (lf 14630821978) (lf 1122437) (lf 1122437)) (lf 129204227498147) (lf 6376005711) (lf 131407411994799)) (node (node (lf 10403111059) (lf 17046683665) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 122610245001371) (lf 69826438225983)) (node (node (lf 120407194820755) (lf 139654083887216) (lf 120407194820755) (lf 120407194820755)) (lf 103916399583387) (lf 12986944728738600452128) (lf 3522857)) (node (lf 8338730055520019054755) (lf 12027736546106338197510) (lf 131407546245291) (lf 3514795))) (node (node (node (lf 6198790635083801870468) (lf 1105937) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315365933) (lf 16040845519) (lf 1657386792662171696)) (node (node (lf 85772108734596) (lf 123156577386536) (lf 85772108734596) (lf 85772108734596)) (lf 3825508373) (lf 6510321693) (lf 3227907)) (node (lf 12684861595) (lf 12685107357) (lf 1013431976714698912) (lf 3424567)) (node (lf 56628003282983) (lf 1044953874766020804) (lf 7584194637) (lf 3342701))) (node (node (node (lf 385041) (lf 15704342535) (lf 385041) (lf 385041)) (lf 7449485359) (lf 14698569923) (lf 2007267)) (node (node (lf 819742003801809030) (lf 119859250413626) (lf 819742003801809030) (lf 819742003801809030)) (lf 101167352135830) (lf 1135028616763637916) (lf 3260685)) (node (lf 4228112407) (lf 11732696719070564040734) (lf 196819964190758) (lf 3342663)) (node (lf 127005875364007) (lf 129207314784459) (lf 1080994218401956012) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 1187845) (lf 1204359) (lf 1204359)) (lf 8560081976655523119240) (lf 14832738507) (lf 110620845065368920025317422)) (node (node (lf 1319057) (lf 15033171985) (lf 1319057) (lf 1319057)) (lf 11879702697) (lf 1794139) (lf 208915598639164)) (node (node (lf 50031738724379) (lf 139653010145376) (lf 50031738724379) (lf 50031738724379)) (lf 1116994424628641944) (lf 123710025195679) (lf 3195163)) (node (lf 15100813465) (lf 15235342531) (lf 16175145129) (lf 3539287))) (node (node (node (lf 1105927) (lf 15436128358) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 6375989319) (lf 140203773452463)) (node (node (lf 14161240211) (lf 102264782405656) (lf 14161240211) (lf 14161240211)) (lf 3959840787) (lf 999920078253801626) (lf 1720444884026638398)) (node (lf 981871590655615122) (lf 103366643761306) (lf 1585320401323032608) (lf 3375405)) (node (lf 3020234789) (lf 127007486173379) (lf 1071986469458690218) (lf 3457381))) (node (node (node (lf 9887797121271134814212) (lf 11274616839) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992683) (lf 62128917192781) (lf 132507192107241)) (node (node (lf 30238650343447) (lf 16644374568) (lf 30238650343447) (lf 30238650343447)) (lf 1387141673934684180) (lf 8389369885) (lf 3416479)) (node (lf 14832378013) (lf 16980091053) (lf 15504007363) (lf 3178809)) (node (lf 56628540203047) (lf 1044953874766020744) (lf 8389501005) (lf 3408241))) (node (node (node (lf 1302673) (lf 2031623) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 22817767444) (lf 1859763)) (node (node (lf 13745439023113) (lf 131953878499386) (lf 13745439023113) (lf 13745439023113)) (lf 1515577) (lf 53332690034767) (lf 3244303)) (node (lf 10805829783) (lf 12416589985) (lf 128108608643239) (lf 3293515)) (node (lf 1384489) (lf 129207314768067) (lf 62129856929895) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 10201636888) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 15906513101) (lf 132507192090799)) (node (node (lf 1812111379) (lf 15704342545) (lf 1812111379) (lf 1812111379)) (lf 16174686381) (lf 1558296054712582170) (lf 139104664527037)) (node (node (lf 10404368998033204142098) (lf 138553901154406) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638576115755) (lf 140202699612319) (lf 3211553)) (node (lf 3422871587) (lf 565315) (lf 61030211084363) (lf 3490139))) (node (node (node (lf 581639) (lf 16107217008) (lf 581639) (lf 581639)) (lf 1053944579064430763) (lf 14027448519) (lf 9372026984762365821102)) (node (node (lf 1946329107) (lf 128653061865496) (lf 1946329107) (lf 1946329107)) (lf 12550824099) (lf 6510321755) (lf 2089182)) (node (lf 1946378261) (lf 4094124077) (lf 123710025179297) (lf 3375413)) (node (lf 95119098552483) (lf 14564335815) (lf 1941613) (lf 3408231))) (node (node (node (lf 1286277) (lf 12482723847) (lf 1286277) (lf 1286277)) (lf 12684992677) (lf 15101206735) (lf 132506789224625)) (node (node (lf 3691175955) (lf 119858981978166) (lf 3691175955) (lf 3691175955)) (lf 31339772698647) (lf 123709890977949) (lf 3547567)) (node (lf 8117414157133615939732) (lf 34638576148511) (lf 1053968771877191842) (lf 3522875)) (node (lf 100616656707747) (lf 58829979639883) (lf 132507057873101) (lf 3506545))) (node (node (node (lf 1433735) (lf 17046683655) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 6375923735) (lf 16913465589)) (node (node (lf 10330428900450345582600) (lf 123159932829786) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3825541145) (lf 6510338079) (lf 3391763)) (node (lf 14966579351) (lf 12617908384) (lf 1071984270166999206) (lf 3342673)) (node (lf 10920688686960707141640) (lf 5436448843) (lf 69826572574823) (lf 3506557)))) (node (node (node (node (lf 73733) (lf 12214902838) (lf 73733) (lf 73733)) (lf 10994520702001000833058) (lf 8707854109071898132676) (lf 140203907735759)) (node (node (lf 3422773267) (lf 2031633) (lf 3422773267) (lf 3422773267)) (lf 450611) (lf 122610379350171) (lf 139104597278908)) (node (node (lf 120407194837147) (lf 138554169589866) (lf 120407194837147) (lf 120407194837147)) (lf 11584825526706189451290) (lf 1144037465621381278) (lf 3375401)) (node (lf 11476983971) (lf 1630279) (lf 1630363545496281130) (lf 3375457))) (node (node (node (lf 1630343) (lf 16912523388) (lf 1630343) (lf 1630343)) (lf 7315234859) (lf 14966972619) (lf 62129856946257)) (node (node (lf 237589) (lf 139648178307096) (lf 237589) (lf 237589)) (lf 4094058533) (lf 8389369947) (lf 3162371)) (node (lf 4093911069) (lf 8389107757) (lf 123709890896033) (lf 3506485)) (node (lf 94569275629700) (lf 15638077637) (lf 7315742797) (lf 3359083))) (node (node (node (lf 1679517) (lf 15033171975) (lf 1679517) (lf 1679517)) (lf 1433647) (lf 16174948557) (lf 1085498367919390896)) (node (node (lf 100615985504407) (lf 131953610063926) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579666835947542) (lf 139103322218653) (lf 3227913)) (node (lf 6375612447) (lf 69823216672815) (lf 23891312676) (lf 3277119)) (node (lf 127005875314855) (lf 120410416455883) (lf 139104396091597) (lf 3473779))) (node (node (node (lf 1695919) (lf 11274616849) (lf 1695919) (lf 1695919)) (lf 1071953480082866342) (lf 22951804950) (lf 136905574121688)) (node (node (lf 6789122479188201341064) (lf 16644784218) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16711622839) (lf 8523604059) (lf 3227927)) (node (lf 10625473221738958618640) (lf 4765294659) (lf 136905372803303) (lf 3473749)) (node (lf 97318121824393) (lf 5436448837) (lf 69826572574767) (lf 3408255))))) (node (node (node (node (node (lf 1204357) (lf 1105925) (lf 1204357) (lf 1204357)) (lf 128105521225897) (lf 7315628109) (lf 69826438324271)) (node (node (lf 401425) (lf 12483436602) (lf 401425) (lf 401425)) (lf 97318524526761) (lf 136904298930329) (lf 2072701)) (node (node (lf 7969822190145161560200) (lf 131956428636256) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16711622825) (lf 105785658228184424664121374) (lf 3490073)) (node (lf 15100813471) (lf 14161584323) (lf 15638257833) (lf 3424599))) (node (node (node (lf 1220741) (lf 15033171973) (lf 1220741) (lf 1220741)) (lf 129205167038635) (lf 7449747535) (lf 140203773485263)) (node (node (lf 12013723795) (lf 17046839422) (lf 12013723795) (lf 12013723795)) (lf 3691405347) (lf 120410684874907) (lf 210015244632158)) (node (node (lf 120409073901723) (lf 16913465468) (lf 120409073901723) (lf 120409073901723)) (lf 102816351084699) (lf 1585320401457348640) (lf 3162411)) (node (lf 1351717) (lf 13893165251) (lf 130307900137643) (lf 3375461))) (node (node (node (lf 237585) (lf 1187975) (lf 237585) (lf 237585)) (lf 90673421238059478307651620) (lf 8781650092566125297862) (lf 13577312605488510795824)) (node (node (lf 1237015) (lf 126455112319016) (lf 1237015) (lf 1237015)) (lf 1387141674337452068) (lf 68725987057741) (lf 3260675)) (node (lf 14832345243) (lf 16980091067) (lf 1013431976446263456) (lf 3473719)) (node (lf 56628540153895) (lf 972891882010476680) (lf 7584194605) (lf 3285391))) (node (node (node (lf 647185) (lf 15704580202) (lf 647185) (lf 647185)) (lf 4228243499) (lf 14698569875) (lf 2007251)) (node (node (lf 819742003734659206) (lf 123157785346106) (lf 819742003734659206) (lf 819742003734659206)) (lf 828762948696850582) (lf 1135030266232406172) (lf 3326221)) (node (lf 6375596055) (lf 12685090993) (lf 196819494158374) (lf 3162443)) (node (lf 6715398561535624495238) (lf 120410416439491) (lf 1135037413930401964) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 1089553) (lf 1335431) (lf 1335431)) (lf 8560118005452542083208) (lf 15906480331) (lf 132507192090855)) (node (node (lf 1450129) (lf 15033573472) (lf 1450129) (lf 1450129)) (lf 16174686383) (lf 52233044189211) (lf 1711436585126035516)) (node (node (lf 50031738740763) (lf 128658296356966) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 140202833862863) (lf 3244315)) (node (lf 8264866511433774596240) (lf 8338874188302428700867) (lf 16712016041) (lf 3359067))) (node (node (node (lf 73735) (lf 15704342533) (lf 73735) (lf 73735)) (lf 129205167022243) (lf 7449731143) (lf 9372026984762366017742)) (node (node (lf 7748434236364146507923) (lf 119856968712216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550856883) (lf 990912328639266970) (lf 1720444884026638398)) (node (lf 981886983818403986) (lf 846779546229620890) (lf 123710025212121) (lf 3178801)) (node (lf 3020234789) (lf 1035941177349128326) (lf 1071986469458493610) (lf 3506533))) (node (node (node (lf 1286289) (lf 11275395112) (lf 1286289) (lf 1286289)) (lf 15906218155) (lf 12396644407632502292496) (lf 132507192107185)) (node (node (lf 2080579607) (lf 138549740404776) (lf 2080579607) (lf 2080579607)) (lf 1387141674337337364) (lf 105181121531399715726917660) (lf 3449251)) (node (lf 12684861589) (lf 16980091037) (lf 15504007331) (lf 3359035)) (node (lf 88858040197222780681601030) (lf 1044953874766004360) (lf 8389500973) (lf 3441009))) (node (node (node (lf 1433745) (lf 2031751) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 22817570836) (lf 1728691)) (node (node (lf 10330320810210796666888) (lf 16644522042) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3825655849) (lf 69825498701915) (lf 3260687)) (node (lf 14966595743) (lf 103366442483872) (lf 131407277777063) (lf 3178833)) (node (lf 26940786663461) (lf 981897982156300482) (lf 69826572574827) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 11274616837) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 14832738501) (lf 140203907735783)) (node (node (lf 3422724115) (lf 15704662122) (lf 3422724115) (lf 3422724115)) (lf 16174686377) (lf 1558297154224209946) (lf 139104127525053)) (node (node (lf 10404369013426501156891) (lf 139653412798566) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638576050203) (lf 1144037465621479630) (lf 3244321)) (node (lf 3422904355) (lf 630853) (lf 61030211084331) (lf 3342685))) (node (node (node (lf 1122439) (lf 2031621) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 14966989007) (lf 9372026984762097385646)) (node (node (lf 172051) (lf 131951596797976) (lf 172051) (lf 172051)) (lf 12550824083) (lf 68725987057755) (lf 17114710238)) (node (lf 4093878299) (lf 4094124061) (lf 123710025113761) (lf 3391797)) (node (lf 774711505958748292) (lf 14027382921) (lf 7584194667) (lf 3424615))) (node (node (node (lf 1417349) (lf 12483354682) (lf 1417349) (lf 1417349)) (lf 15906218149) (lf 16174948559) (lf 1085498367919587536)) (node (node (lf 3691241495) (lf 123157516910646) (lf 3691241495) (lf 3691241495)) (lf 34638307680279) (lf 139103053766861) (lf 3383707)) (node (lf 1302559) (lf 69823216705591) (lf 7315431461) (lf 3178813)) (node (lf 127004935774371) (lf 58829979607107) (lf 132507057873069) (lf 3359091))) (node (node (node (lf 1695879) (lf 17046757502) (lf 1695879) (lf 1695879)) (lf 11745452199) (lf 22952001606) (lf 136905641238713)) (node (node (lf 119307817394327) (lf 126458467762266) (lf 119307817394327) (lf 119307817394327)) (lf 1405154423445192728) (lf 69825498701903) (lf 3490067)) (node (lf 999887088878043286) (lf 12349472928) (lf 1044962122311188646) (lf 3375445)) (node (lf 10920724715757726105608) (lf 5167996997) (lf 62129856897103) (lf 3539325)))) (node (node (node (node (lf 172037) (lf 12482723845) (lf 172037) (lf 172037)) (lf 102816082665643) (lf 1695823) (lf 140203907735727)) (node (node (lf 10109040946669330530323) (lf 2031761) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 483379) (lf 121510733439179) (lf 139104060407996)) (node (node (lf 102814874558611) (lf 139653681234026) (lf 102814874558611) (lf 102814874558611)) (lf 11584834533905444192282) (lf 1843297) (lf 3408169)) (node (lf 12013854883) (lf 5302181955) (lf 1630363545428901930) (lf 3408225))) (node (node (node (lf 1122313) (lf 17046683653) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 16040714443) (lf 62129856946225)) (node (node (lf 86321931657363) (lf 100066832859176) (lf 86321931657363) (lf 86321931657363)) (lf 4094058517) (lf 6241869853) (lf 3187075)) (node (lf 4093878293) (lf 8389107741) (lf 1013431976714764496) (lf 3522869)) (node (lf 1368103) (lf 15638143173) (lf 7315742765) (lf 3391851))) (node (node (node (lf 1679533) (lf 15033491552) (lf 1679533) (lf 1679533)) (lf 3288719403) (lf 132506252353741) (lf 1085498367650955440)) (node (node (lf 100615985488019) (lf 16644489270) (lf 100615985488019) (lf 100615985488019)) (lf 11437233557518980268054) (lf 1135030266232520908) (lf 3178765)) (node (lf 2080595991) (lf 69823216672799) (lf 195720318058532) (lf 3309887)) (node (lf 100617059360931) (lf 129206509478091) (lf 139104396091565) (lf 3506547))) (node (node (node (lf 927837191354318982) (lf 11275477032) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 188022797156374) (lf 136905574121656)) (node (node (lf 7969714099905612644488) (lf 138553095848026) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107875993) (lf 69825364451407) (lf 3277079)) (node (lf 10625756950164884652048) (lf 5033730115) (lf 16175145191) (lf 3490133)) (node (lf 101716168335497) (lf 6241787981) (lf 69826438324327) (lf 3441023))))) (node (node (node (node (node (lf 1335429) (lf 1089543) (lf 1335429) (lf 1335429)) (lf 6789194545579406164104) (lf 14027432139) (lf 69826438291535)) (node (node (lf 663569) (lf 14630469649) (lf 663569) (lf 663569)) (lf 11879702701) (lf 16711884953) (lf 208915598770268)) (node (node (lf 1269787) (lf 16644833376) (lf 1269787) (lf 1269787)) (lf 16711622809) (lf 123710025195727) (lf 3522841)) (node (lf 10805813401) (lf 15235326147) (lf 16712081641) (lf 3473751))) (node (node (node (lf 1351813) (lf 15033475168) (lf 1351813) (lf 1351813)) (lf 102816082649251) (lf 5302214727) (lf 140203773485231)) (node (node (lf 14161207443) (lf 92369177608216) (lf 14161207443) (lf 14161207443)) (lf 3691405331) (lf 999920078253867210) (lf 210015244632126)) (node (node (lf 120409073868947) (lf 17047683198) (lf 120409073868947) (lf 120409073868947)) (lf 103366643826858) (lf 12986944728738600452128) (lf 3195179)) (node (lf 2751766563) (lf 15503777987) (lf 131407411765419) (lf 3391845))) (node (node (node (lf 368657) (lf 10200743943) (lf 368657) (lf 368657)) (lf 11879686315) (lf 1712209) (lf 1657386792661942320)) (node (node (lf 30238247673875) (lf 128654135607336) (lf 30238247673875) (lf 30238247673875)) (lf 1387141674337452052) (lf 68725987057693) (lf 3326211)) (node (lf 10805813397) (lf 139100906021037) (lf 1013430876934635680) (lf 3506487)) (node (lf 56628003266595) (lf 1044949476048404616) (lf 68727060930637) (lf 3309935))) (node (node (node (lf 253959) (lf 16107044871) (lf 253959) (lf 253959)) (lf 7449468971) (lf 6241689621) (lf 2007219)) (node (node (lf 1253401) (lf 126456320278586) (lf 1253401) (lf 1253401)) (lf 101167352037526) (lf 1826911) (lf 3162383)) (node (lf 6375858207) (lf 12685090977) (lf 1612349146650951718) (lf 3195211)) (node (lf 8486285992611741450374) (lf 129206509461699) (lf 1135039063399170220) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 1187973) (lf 1597575) (lf 1597575)) (lf 8560118009301034123400) (lf 14027432133) (lf 140203907735787)) (node (node (lf 1712273) (lf 15435874321) (lf 1712273) (lf 1712273)) (lf 11879686313) (lf 1558297154291458122) (lf 1711436585126035516)) (node (node (lf 50031738707987) (lf 131956831289446) (lf 50031738707987) (lf 50031738707987)) (lf 34638710399019) (lf 140202833862815) (lf 3277083)) (node (lf 1335331) (lf 1613893) (lf 1117024664621465768) (lf 3391835))) (node (node (node (lf 188423) (lf 15704563818) (lf 188423) (lf 188423)) (lf 837765199746654370) (lf 7449862223) (lf 9372026984762366017710)) (node (node (lf 1220629) (lf 123155503644696) (lf 1220629) (lf 1220629)) (lf 12282388643) (lf 999919527894007962) (lf 17114710238)) (node (lf 1286173) (lf 102816283967642) (lf 123710025212113) (lf 3211569)) (node (lf 335909) (lf 15637995717) (lf 1062978719843958954) (lf 3539301))) (node (node (node (lf 1417361) (lf 12214255623) (lf 1417361) (lf 1417361)) (lf 12685025453) (lf 12396716465226540220432) (lf 132507057856689)) (node (node (lf 3691192343) (lf 139649252048936) (lf 3691192343) (lf 3691192343)) (lf 1499191) (lf 123709890977997) (lf 3482023)) (node (lf 14832345237) (lf 1135011022429847708) (lf 15772442819) (lf 3391803)) (node (lf 88859811084653856798556166) (lf 1663051) (lf 110016824881924623630434348) (lf 3457393))) (node (node (node (lf 1695889) (lf 16912449543) (lf 1695889) (lf 1695889)) (lf 11879702699) (lf 186923151294484) (lf 134155586912434)) (node (node (lf 10330428900450345598996) (lf 138550948364346) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3825655833) (lf 6510338127) (lf 3293455)) (node (lf 10671579287) (lf 12617973936) (lf 131407143297191) (lf 3211601)) (node (lf 22542605918217) (lf 1053955576194228418) (lf 62129856929871) (lf 3441021)))) (node (node (node (node (lf 873787397950718084) (lf 11275378728) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831894059) (lf 15906480325) (lf 132507192058063)) (node (node (lf 1812127763) (lf 16107044881) (lf 1812127763) (lf 1812127763)) (lf 8855234388183685070992) (lf 122610379350227) (lf 139104597410012)) (node (node (lf 87421711769747) (lf 131957099724906) (lf 87421711769747) (lf 87421711769747)) (lf 11584834534455804051498) (lf 1008928926708908190) (lf 3277089)) (node (lf 11208532131) (lf 13758931139) (lf 59930564976683) (lf 3318163))) (node (node (node (lf 1237127) (lf 2031749) (lf 1237127) (lf 1237127)) (lf 3288703019) (lf 16040730831) (lf 9372022478413690945710)) (node (node (lf 1946361877) (lf 16644243480) (lf 1946361877) (lf 1946361877)) (lf 837769598262853778) (lf 53332555816989) (lf 17114710238)) (node (lf 6241361947) (lf 8389107771) (lf 123709890961617) (lf 3424565)) (node (lf 92370051022980) (lf 15638143175) (lf 68727060930667) (lf 3457383))) (node (node (node (lf 1679493) (lf 14630469639) (lf 1679493) (lf 1679493)) (lf 15906349229) (lf 132506252353743) (lf 1085498367919587504)) (node (node (lf 84022336846697872777953286) (lf 126456051843126) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34638307581975) (lf 139103053766813) (lf 3178761)) (node (lf 2214846487) (lf 69823216705583) (lf 23891640388) (lf 3277117)) (node (lf 100617059377319) (lf 12175256455500821782594) (lf 139104127639757) (lf 3391859))) (node (node (node (lf 1433759) (lf 10200743953) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 188022797156374) (lf 136905641107641)) (node (node (lf 119309428007063) (lf 128657491050586) (lf 119309428007063) (lf 119309428007063)) (lf 12416639145) (lf 69825498701855) (lf 3522835)) (node (lf 1318945) (lf 103366442483872) (lf 1071984270166769830) (lf 3391829)) (node (lf 10920724719606218129416) (lf 6241755211) (lf 62129856897071) (lf 3359103)))) (node (node (node (node (lf 303109) (lf 12483338298) (lf 303109) (lf 303109)) (lf 129204361732267) (lf 5436465227) (lf 140203773485287)) (node (node (lf 10134659219) (lf 16912449553) (lf 10134659219) (lf 10134659219)) (lf 417827) (lf 121510733373595) (lf 1139544861982818492)) (node (node (lf 120409073885339) (lf 16644964464) (lf 120409073885339) (lf 120409073885339)) (lf 103916399648939) (lf 53332690051153) (lf 3424553)) (node (lf 12013887651) (lf 6912794691) (lf 131407546245347) (lf 3440993))) (node (node (node (lf 9739988966106397196292) (lf 17046741118) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315267629) (lf 14966972615) (lf 62129856716849)) (node (node (lf 83572884127876) (lf 102265856147496) (lf 83572884127876) (lf 83572884127876)) (lf 3422855189) (lf 6510321741) (lf 3195139)) (node (lf 6241624093) (lf 11658900734477227884572) (lf 8302034753247350751392) (lf 3359031)) (node (lf 56627600613411) (lf 15637979273) (lf 68726792478765) (lf 3441003))) (node (node (node (lf 918828892453732484) (lf 15435874311) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719399) (lf 16175079633) (lf 1085497268139327664)) (node (node (lf 711652314142883974) (lf 138550679928886) (lf 711652314142883974) (lf 711652314142883974)) (lf 101717107859607) (lf 1008927827197264028) (lf 3195149)) (node (lf 4228112411) (lf 11732412989545260630046) (lf 1892455) (lf 3350935)) (node (lf 127005338427555) (lf 120410282221763) (lf 1135039063399416012) (lf 3539315))) (node (node (node (lf 1187857) (lf 12214255633) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 188022797156374) (lf 136905573990584)) (node (node (lf 7969822190145161576596) (lf 139652607492186) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297257) (lf 69825364451359) (lf 3375385)) (node (lf 10805829789) (lf 5033746499) (lf 132506789404841) (lf 3539285)) (node (lf 128105521160359) (lf 7315529805) (lf 61030076833871) (lf 3473791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a2495c1db0ae9 0x1fba496c3870706 0x24c6343892f8d9a 0x1ba2499c6e900d1) (w 0xc03486bf0fce 0x24de0e481cb126b 0x1a9a49cc3e50719 0x19ac495493b86aa)) (q (w 0x17642eb805e9257 0x1cfe3fc873e927b 0x12c35d87e50db9 0x16ba4a0c003127f) (w 0xa4a1c54f07d6 0x17ac2b146bb8d76 0x1b7e36086de928b 0x1ba637489478096))) (q (q (w 0x16c412b840d00bd 0xd2449e49498b56 0x253626a805e9297 0x24fe00181b1127d) (w 0xa4a7c6d50ee9 0x152433749518d7e 0x1b2c39a82c692a7 0xca4333869892ab)) (q (w 0x253c3c049578b46 0x2e423c846b12b3 0x257606782da92b7 0x155c4afc6cf0f55) (w 0x258e09384a892c3 0x1d144b2c7d10f6d 0x259e05c88ae8e8b 0x25a606a80d3126d)))) (q (q (q (w 0xcaa4b5c61b0d5d 0x103434b496d843a 0x1a6c333832692df 0x25ce2a6801692e3) (w 0x1fa43ddc7f90f75 0x25de2dc859892eb 0x15d24bcc60d0b61 0x166a4bdc1d50b06)) (q (w 0x8b42d8497d8b6a 0x18ac220807c92ff 0x260e12e821a9303 0x19fa4b7c40b12dd) (w 0x1fe43d84985890a 0x15944c4c733130f 0xa6c17681c50592 0xa7419b82c49317))) (q (q (w 0x263e2bd867a931b 0x19824c8c6150cb9 0x1ccc4c9c6d50faa 0x13e41d08474932b) (w 0x265e3f187fc89f3 0x10bc2b049998f0a 0xb9a4cdc3a108ea 0xbec33f499d85f6)) (q (w 0x7c00e82c8933f 0x268e14c86609343 0x1d324d2c2ad05d1 0x269e18b874d8daa) (w 0x19c44d4c2fb0cf9 0x1c663f087189357 0x1ce24d6c7f90fed 0x1fb43bb49af92be))))) (q (q (q (q (w 0x26c63d1873a8eef 0x26ce23682c90efa 0x26d63d587d10ef5 0x1b443be49b788da) (w 0x26ee1a5805e9373 0x26f61828295041d 0x19f239ec6d30e79 0xe9c49549bf8b1a)) (q (w 0x270e1f584ae9383 0x158c4e2c6cb0f65 0x7423649c78f4e 0x1fb43f549c98042) (w 0x273630a86b09397 0x1ccc36a87f70d49 0x27462608470939f 0x160c4e9c3050cf9))) (q (q (w 0x1c86367872093ab 0x1fdc36a87c90c85 0x276615682e293af 0x1a924edc29506e9) (w 0xca24eec475085a 0x17042ac49df868a 0x277e15689de93c3 0x1a6a385c7e70e15)) (q (w 0x1a9a4f1c4b10662 0x1c224f2c6a9085e 0x161c33d47098fca 0x27a64cb86a693cf) (w 0x17a382c7a30e09 0x1fb43d349eb8bba 0x1cd63f6873493db 0x1a923aac755067d)))) (q (q (q (w 0x253c3fb49ef884a 0x27c627886a8929f 0x15ca4f9c2ad0651 0x17cc2b149f583b6) (w 0x27e62f9856093ef 0x1b543ea829d0cc1 0x27f6497877893f7 0x27aa4ffc92f0e6d)) (q (w 0x176c32f49eb8bb6 0x8400f855a9403 0x28164ff868a9407 0x1c7a503c9ad0f49) (w 0x181c352471f8fc6 0x1b4e36987229413 0x1a1a391c127065d 0x19ac2d54a0b8b82))) (q (q (w 0x283e3d58a02941b 0x26ca508c4e90921 0x2074010801f053a 0x33c40c82fb13b2) (w 0x1a924d9c01d018a 0xcdc18c4a13940e 0x285e33382e2942b 0xbac1798815137e)) (q (w 0x33c40c80c51366 0x1a436486f09367 0x8400e89d08d93 0x274621189ee8de3) (w 0x1be637c87e50e21 0x1d6a4f7c5c10d11 0xd7c3adc6ed0f8a 0x26cc41a4a1980d2)))))) (q (q (q (q (q (w 0x286e4c387a49367 0x11d250ec7f90f01 0x1b3c5074a1f92b2 0x1e12507c9c90ef6) (w 0x266423a4a218fc6 0x289627889f11447 0x289e36a87f713e1 0x1fa2514c4c11261)) (q (w 0x15242b84a2b935a 0x1b3c3d5855a945b 0x1b443d64a2f8ef6 0x28ce1aa89f09463) (w 0x195251ac18b0205 0xdba51bc65f04e6 0x17a43524a39852a 0x28f62be85729477))) (q (q (w 0x151251fc3a90ae1 0xc0c51a4a418906 0x186c22a865c946b 0x1ade30e86b69487) (w 0x2532522c9930fd1 0x5ac1b9494d89ae 0x1a641a5894c948f 0xd3434d4a498d2e)) (q (w 0x176c4a6805f1497 0x197a526ca490bba 0x13c028808f0bca 0x294630c865c949f) (w 0x1792529c4150731 0x295620c805f09b6 0x15ca52bc2f705c1 0x26ea52cc61903be)))) (q (q (q (w 0x76c10749bb869a 0xbac198837694b7 0xe6252ec2c90596 0x1d9252fc3830812) (w 0xf444a047658fca 0x123c085810f07aa 0x298610a82190922 0x182c37787970f8d)) (q (w 0x26d4234460b80d2 0x155c49887a88f8f 0x299605c82c694c7 0x1fcc533c9b908d5) (w 0x29ae32f889894d3 0x1aea536c5b90d0d 0xe3c1e346bb8d7a 0x1af623a846d0736))) (q (q (w 0x22724dbc9b70aad 0x2e42354a6f8902 0x29ce243887914e3 0x1fbc53ac6cd0ef2) (w 0x22542dc889d0d0e 0x29bc44688a10982 0x234045837294ef 0x29ee273854294f3)) (q (w 0xa7453ec7d70cc1 0x1b740254a7f8d96 0x2a06338889c8dbb 0x2344c84a7794ee) (w 0x541d64991811e 0x2274541c2ff03d2 0x162c10583c70422 0x224037806d108a))))) (q (q (q (q (w 0xe3c2af808f011a 0x2a163d381a50aae 0xdd2543c0b908d9 0x197a544c08d0116) (w 0x2a142d98a8b8b16 0xf1a542c08f011a 0x163410582111506 0x224037806d108a)) (q (w 0xe3c2af808f011a 0x1e9c0d28557113a 0x225454288990b6a 0x2a0e06782dc8f4f) (w 0x1ae2542c39b08f5 0xa6c16e4a8d8ada 0x1ba63748068951f 0x1b06360839312a1))) (q (q (w 0x155a35fc7e70d7d 0x27a43a149518b6a 0xc1410849e985b2 0x1e9c448889d0b06) (w 0x1e9e0d2808d0112 0x1982548c6971141 0x16e43444a938546 0x16cc2da8a6a952b)) (q (w 0x21f2535c08f011a 0x1e9e3d38a97835e 0x2a662dd83950aad 0x223454dc4c10d0d) (w 0x2a7e2fe8562953b 0xd541b983451109 0x24be49787a89543 0x25144484aa38d1a)))) (q (q (q (w 0x6f42c485831132 0x23404482070422 0x7b60f68642954b 0x2a5a553c0cf10f1) (w 0x1b2c3d9889d154a 0x1e9e44a81a50f4e 0x17b4552c4f10d49 0x1e9c1828a969553)) (q (w 0x24bc54a47a7913a 0x2ab64fe868c9557 0x2abe36687a90ab1 0x17f42b04ab18fde) (w 0x13440780c29567 0x2ade3d28558956b 0x2ad255cc7f70daa 0xfbc2564ab581ce))) (q (q (w 0x2af62a9866e9577 0x1a9255fc3ef095d 0x1a6a560c5ed1572 0x13426f4ac389a2) (w 0x7842ba4ac580a2 0x2b260f08578958f 0x14a251dca3b0cb9 0x1fbc54d417982f2)) (q (w 0x28a651487a89597 0x1a1a566c4f11149 0x121c44e4a6994d2 0x220255acab510f2) (w 0xb8c4404acf85f6 0x2b062da8ac095a3 0x1b343ba87850d79 0x2243fb87fd0daa))))))) (q (q (q (q (q (q (w 0x119409446bd811e 0x23c0468a3a95a7 0x120444684f10d7a 0x17b43524a3b914a) (w 0x1af451d889915ab 0x223444a88a509e2 0x287439946bd8902 0x22417f8a5a9477)) (q (w 0x17a42b04a5b811a 0x178c4c8865d1122 0x22841e3839b0d2e 0x11b425884c1071e) (w 0x1b3c3d8877b08d6 0x15643d287ab0daa 0x224028804f14d6 0x225453b808f011a))) (q (q (w 0x1af4240888d0f4e 0x12c42608a908d7b 0x1eac367877b08d6 0x22642f185b50ab2) (w 0x120444686bd0b0e 0x225453b8051009e 0x1dec53946bd8f4e 0x1b3e25887ab0d9e)) (q (w 0x1a5a3d5c4e90a41 0x13c02885e30d9e 0x2262367c58714ee 0x15642da8ad78b0e) (w 0x1b3e3d388950d9e 0x1b343f784811539 0x22842dc85590f52 0x1b3e3d388950d9e)))) (q (q (q (w 0x197454ec5e91549 0x15643d286d50fee 0x13c4560889914d6 0x1b3c3d3808f011a) (w 0x21e2560c8a5112a 0x2b0444684850172 0x268c3374ac18d7a 0xf1c1cc8385070e)) (q (w 0x22442f485610736 0x14440789910cba 0x29dc047808d0112 0x1b543ea87b11582) (w 0x1b3c53585590f4a 0x196a367c8950f4e 0x23c046860f0ba2 0x28ee51d82c69347))) (q (q (w 0x33c36a878108f1 0x2840604a6b8eea 0x2272050c04d101e 0x29c06f4a778602) (w 0x11e256cc06b108a 0x1dd45384adb819e 0xe6256ec7810daa 0x11d41cd83c5070a)) (q (w 0x23c0448051101e 0x1dd436a878109ce 0x2b7e2d98558870b 0x3f21c2c38514e1) (w 0x2241c288790142 0x29dc08243858116 0x2b6404580890142 0x14b41c280a701ca))))) (q (q (q (q (w 0x144026849709be 0x286258806b108a 0x412053c95908f1 0x2114072809f060e) (w 0xe16045808900d6 0x36418080c10209 0x224026880f070a 0x256c43c43858116)) (q (w 0x12c427380c5070a 0x33c5674385913a 0x1dd436a878108f2 0x256e05c846b092f) (w 0x1cec53bc1af0591 0x11ac14d877d0da2 0xc24057888110fa 0x256c43c80fd0602))) (q (q (w 0x12c4175808b0112 0x156a07ec38509ce 0xf141c786d1835e 0x256e1cd808f0112) (w 0x1cea50fca1f08d5 0x2b42533c2c914ce 0x1dd436a878115b6 0x19fc33380b908d6)) (q (w 0x40c43c84e70962 0x2241c2808b01fa 0xe1629680fd913a 0x2114407854b12e5) (w 0xeb41cc83c68a5b 0x1bc4228051101e 0xf1a3c0c08f0112 0x2243c0838b070e)))) (q (q (q (w 0x25642344973811e 0xc1c43c495988ea 0x2b4635e867d0172 0x2b4424480f71511) (w 0x1e0c3f687d681ef 0x3dc2b486b08913 0x254c2968ab5015a 0x4c2a940f78cde)) (q (w 0xa6c4c9452d8022 0x2ad618183748aa7 0x25cc44e867906e9 0x3dc07e808d0116) (w 0xe1428b849b01fa 0x284337806b00de 0x1e243d1874681ef 0x2b465358a7292e7))) (q (q (w 0x29ca56cc2b11102 0x125e2438879092e 0xe3443c8ad9002d 0x203c1db8487077a) (w 0x19f433584b1108a 0x3ec5688878876f 0xabc060888101ca 0x203c24b83b70022)) (q (w 0x2240358845009a 0x158a1dbc4b10116 0x1f5454941c98392 0xedc44e47d58daa) (w 0x3f405084e701ee 0x1bc1c285170932 0x138a050ca8100d6 0x13405084e50a12)))))) (q (q (q (q (q (w 0xe1428d40a180a2 0x1ae037806b0142 0x18da050c5490b51 0x26e423440f78ba2) (w 0x1f8c3da40fd9002 0x1d0a1dbc7fd070b 0x29ce3fe87438fc6 0x27143eb4a8185b2)) (q (w 0x1f5e0e286610ac6 0x7142b149c58536 0x2b6605c82c895a3 0x1a92570c5b30aad) (w 0x1ed43668ae38ffa 0x1ed62f986a48d9b 0x2b96047808d0cb9 0x19ba573c1af0ab1))) (q (q (w 0x15444bf452d8a5a 0x2ba62f5856092ff 0x1a2c575c9cb0f39 0x28ac3524aed8a4a) (w 0x1a2a578c68715df 0x18d42d44af39456 0x1f263fc87c895eb 0x2bde32087f78fee)) (q (w 0x1b2e36587eb0d0d 0x196a3f5c19b0461 0x1a1a57cc8950c1e 0x1b563d886d50fd2) (w 0x293a57dca1d0f35 0x31423c4a4f811a 0x2bfe19b868a95fb 0x23404582fb06e9)))) (q (q (q (w 0xc1c55382da9603 0x28141624aa785d6 0x250c19284ae940b 0x166a192c66d07d6) (w 0x16d42ac497592ea 0x4c0938abe9607 0x2c162db8686957f 0x5ea3d0c7a30f41)) (q (w 0x1a437687c50e2e 0x1f443db8560960f 0x1a23dbc4750f0e 0x25a416c46eb8dd6) (w 0x1acc4524b0985b6 0x2c364b982da9617 0x2c0a587ca230d49 0x2b123d3c8950f4e))) (q (q (w 0x26c41634a6f94de 0x1f443e749b18efa 0x2b163ff86470f9f 0x2252588c1d50ae5) (w 0x16cc2dc86590c1a 0x1f6244ac08f011a 0x265e33086a5132e 0x2a86046808b1541)) (q (w 0x22c5508acf06e9 0x3dc32f4aa1811a 0x234036806f15ca 0x25943c340f7811e) (w 0x29bc2a284de959f 0x23c045804d00a2 0x28c1944a6f80d6 0x2c4e181836c95cb))))) (q (q (q (q (w 0x1aca58ac0a90251 0x17043204b1780d6 0x1d263b087489633 0x27e209dc13b0a49) (w 0x1c0a36ac5c10daa 0x200435247038fc6 0x2b0258dc7890f46 0x1f8c3d449919322)) (q (w 0x2b0655886868f53 0x19ba58ec6710cf5 0x26d42ab4b1f855a 0x24c64988778936b) (w 0xe623bcc7e30ef1 0x12041e583cd074e 0x23c044880f00a2 0x2b3424b4b218b02))) (q (q (w 0x12c458b867b0cfa 0x125e590888d0b02 0x2c8424b867109c9 0x151224bc04d00a2) (w 0x13402884e50902 0x2b36035808f0116 0x23c044839b0789 0xcdc3f7868c962f)) (q (w 0x2b342c38b1c9643 0x125c2c380f69647 0x1b3c59140f7959a 0x3de56680f71346) (w 0x1ff2591c0e908d5 0x22642f986a514ea 0x223407b88a509e2 0x2b3453784b109a2)))) (q (q (q (w 0x156253ac4971122 0x1d1416c4b25834a 0x1ac3598a748e8b 0x2c9e567847494eb) (w 0x21f43be8a3112b5 0xf2c1c7858d08d2 0x17cc3db839b162e 0x2c2c047808909e2)) (q (w 0x1344446806b0962 0x224453a8a6f159a 0x3de07b8899092e 0xb1224bca2f08d1) (w 0x1f1437e495b853a 0x1bf603480d70dda 0x11d2517c0f71139 0x155a518c6610912))) (q (q (w 0xfba537c5611436 0x26bc1624a758706 0x25864b087da959b 0x2b6a373c7e50dcd) (w 0x1f2244ca930912 0x2b345734a9390da 0xd1434d4acd835e 0x25864b086609617)) (q (w 0x2c5e14e829b11a1 0x1ac24e9c58913a5 0x1e8c3ee4b298c3a 0x11a43bec77d0cc2) (w 0x29f63f68a7c9657 0xb8a596c2990cdd 0x136c02f4b2f81b6 0x15345634b3189b2)))))))) (q (q (q (q (q (q (q (w 0x2bde57b893a958f 0x2cce1ae85030d51 0x1e7c263813b0d15 0x25bc02f413b8fde) (w 0x2cd625382570286 0x2cde02d80590bc5 0xc6259cc1e105d1 0xb8259dc2a306aa)) (q (w 0x2ac2964b3d83b6 0x177c02e85e08a5b 0xc9c0a189488bbf 0x31417345e1865e) (w 0x19725a0c1bd167f 0x16343414b4388be 0x1ec63e487b0968b 0x5d23e4c4470789))) (q (q (w 0x6325a3c185024a 0x1f225a4c1690282 0xad457247c98736 0x2d2e116832695cb) (w 0xd825a6c5fd0d49 0x17d42fb80690eb6 0x17d64cc8ada86c3 0x40a3adc4b50d0d)) (q (w 0xc9a4ccc041090e 0x3ea0cec19d0336 0x6640dc4b4f8082 0x2d4e243868296a3) (w 0x1e1423c4b558b1a 0xd1434c47858fc6 0x2836506832696af 0x1b7e02586df0e5d)))) (q (q (q (w 0x1afc0014b598502 0x2d6e0c483728d7f 0x11f216bc2d701dd 0x33c17782dd12e6) (w 0x5b41ba447d8536 0x195c209865c96bb 0x2d862db868896bf 0xb1a5b1c4fb08e9)) (q (w 0x1aa205bc0b7067a 0x2d9e1ae8b6589ee 0x2da6136826b05b1 0x131e263833d0d15) (w 0x8c25b5c5090d65 0x1b9c0344b6d849a 0x2dbe11283268dcf 0x2dc62e985d500bd))) (q (q (w 0x11f25b9c1710651 0x5041b8447d89e2 0x1ef63f687bc96eb 0x12b239bc7e30e6d) (w 0x1040824b778b4a 0x2dee0a584de96f3 0x25723e0c7d10f81 0x18842d447d185de)) (q (w 0x2d5a5bec3e90a92 0x10dc32f4b7f8ce2 0x10d432e4b818cae 0x61c1bb4b838886) (w 0x2e1e2e88698970b 0x2b0a5c4c4fb0d51 0x1040814b8b868a 0x2e3e1568b3c971b))))) (q (q (q (q (w 0x29d252fc02914bd 0x22c5a44a758812 0x6d601381b49693 0x6e20dbc027036d) (w 0xa41cc41b9804e 0x79e01c81e68733 0x6ea0f4c03903d1 0x9406141bb804e)) (q (w 0x39601b80e48187 0x3820f2c03903c9 0xdc07140e1806e 0x37e01b80de81c7) (w 0x260a0c6c08b0319 0xd40214237846e 0xa5e04682968087 0x2fa060c0250181))) (q (q (w 0x23c23040bf804a 0xeb601d83ac88c3 0x296a4c1c02914a5 0x9245a84a538b06) (w 0x113e043844e94b7 0x25ea01fc01b007d 0x21c226497b8a9a 0xe8e01983a2889b)) (q (w 0x73a0e6c0310399 0xbc06b41cf8062 0xa06042828081af 0x5ea0bec08302f9) (w 0x15244bc417b8106 0xa0e042828292f3 0x29624c0c03b1301 0xbe45974a598a9a)))) (q (q (q (w 0x26661848998965f 0x2d5259cc2af1671 0x19c434b4b518612 0x2afe2328abe96ab) (w 0x24da296c0a90a59 0xbc4b449378062 0x2b062e08ac092d3 0xa1b0c5f306c1)) (q (w 0x1b1400146c38d86 0xe36380028d8b 0x12a363c6e30095 0x1b9402546e18dc2) (w 0x1b8e37680688097 0x272034c6ef00d1 0x1bdc04e46e58dea 0x276379809c8ddb))) (q (q (w 0x1982122c72b0489 0x1f6433046ef8fb6 0x1bd63ee86608de7 0x1e22330c7df0cc1) (w 0x1e8c3c946f78f46 0x1b963d186e48e57 0x1d4a383c7610e0d 0x1d8437647538ec2)) (q (w 0x1d863fc878c8ddb 0x1e3a3a7c7ed0e9d 0x1fb404e47898fda 0x1bce3f186f2813b) (w 0x1d62392c7e50e49 0x1f9c39347598fca 0x1d9e3f387668e4f 0x1bea36dc7e10db5)))))) (q (q (q (q (q (w 0x1f8436146fb8fc2 0x1b163e286c48d87 0x1b8a363c7c50d8d 0x1e5c3b546e38f8a) (w 0x1a63cb80688ed7 0x12a001c75f0005 0xdc00b404b8ebe 0x1d603a8016806f)) (q (w 0x5a3afc805002d 0xd400b402b8056 0xe601c8016806b 0x5a01dc03b002d) (w 0x1cc00b407180e2 0x1e36421801680e7 0x5a3c7c845002d 0x215400b479390b2))) (q (q (w 0x1e8e42680168f2f 0x5a3e2c861002d 0x219400b47d99092 0x1f7643a80168fb7) (w 0x5a3efc86d002d 0x21c400b47e190ba 0x1f9642880168fc7 0x1f200bc869002d)) (q (w 0x3403e400b8016 0x3e007807c801b 0xfa03ec80900f9 0x10a01fc081005a) (w 0x9c52d40438046 0x1d7e00c875e8fcf 0xd2015c8070055 0x20343c640358046)))) (q (q (q (w 0x1e3e407878e8f1b 0x1e4a03ec80f00f9 0x207c3cb47939046 0x1e8e40b87a28f2f) (w 0x1f623e2c82b0f89 0x20bc3ed47d99026 0x1f7641f87dc8fb7 0x1f823efc8370fbd)) (q (w 0x20ec3f147e1904e 0x1f9640d87e48fc7 0x156200bc833002d 0x9240da41ad835a) (w 0x16a412685b0836b 0x1fe60d7898c8fdb 0x179a0dac1990369 0x15e2402c5a90fda))) (q (q (w 0x4a2404c03b0072 0xe4173480f80b6 0x1a22421c2b7006e 0x17043fc884593fe) (w 0x91c2d54849866e 0x214614b8251109b 0x39242ac54b0ae1 0x25cc16e485982e6)) (q (w 0x21860b980de90bb 0x145628c80790a29 0x1aa228cc0770a35 0x16e448b486586aa) (w 0x16e42ab48698b82 0x21c60b8812890db 0x236243ac5eb0b31 0x296e43288db15aa))))) (q (q (q (q (w 0x155c5c8c5b91239 0x2e5621f83ac9727 0x2e5e21f843b0719 0x16a25ccc57d0ae1) (w 0x2a5448c4b9b96e2 0x23b44328926973b 0x77c2bc4b9f91ba 0x9dc13c81a29743)) (q (w 0x2e960b6818c9747 0x17825d3c5b911b1 0x10fc1e54ba9845a 0x12d447d4435886a) (w 0xa8c16c4bab920e 0x242c27488fe975b 0x13c427d88f2975f 0xc442484baf975e))) (q (q (w 0x6f457e82e68623 0x24ca5d8c27d03e2 0x26544ad4bb38e16 0x5dc1b88bb58662) (w 0x256a5dbc29d0a4a 0x1e7439b87890622 0xc463548bb70f3e 0x124423587790f21)) (q (w 0x1c5c0bd81310272 0x148429289d10dc6 0x1bcc3cf4bb78966 0xc441798bb71773) (w 0x6bc354835906ae 0x5ea188c29d0966 0x1bcc3fe4bb78e22 0x2ef6259846a9777)))) (q (q (q (w 0x299a53bc0b914ed 0xbe445b8a678172 0x21ac5cf831105d6 0xa7425981af1136) (w 0x23b414e8bbb11da 0x249c48388cb11f6 0x11a2188c6b3175e 0x2f0625f8bbf872a)) (q (w 0x14a41f8863f089d 0xdd41b781771376 0x1dcc0de81f104fa 0x10b417d86c905ce) (w 0x314469835906ae 0x11e443286a90d4a 0x1e0c3ce87fb08ea 0x221c42b8a7f0e3a))) (q (q (w 0x18fe0d788891046 0x22b45e1c4870cfd 0x19c431f82eb05e6 0x23fc47988c111fa) (w 0xc3b1463f975e 0xe01984270746 0x5ec5e2c6c70e2d 0xfcc05c8333178f)) (q (w 0x123c235895b0216 0x1e444dc873d0922 0xa7437986f50cc2 0x35a1f9c087035e) (w 0x42c087817b0df2 0x1bcc3c846f982ae 0xbcc37c8bc98922 0x283c0ab83f305da))))))) (q (q (q (q (q (q (w 0x1e7423c85210a4a 0xa742598a7f0f06 0x105c20a869687e7 0xdc237cc96f071a) (w 0x1be44dd869b16f6 0x19b415782b11086 0x235417d82e30cd6 0x11e4432839b018a)) (q (w 0x29fc3c187fb08ea 0x2424413888d0ce2 0xfce5d783f31216 0x79a37ccbbb10c9) (w 0x9c42c08843855e 0xdd433e82e705c6 0x3140bb88bd05f6 0x1fec23c852510ca))) (q (q (w 0x230c25987830f3a 0x233c466867114fa 0xa745d7863f07e6 0x18fe1ab86fc87e7) (w 0x1a5c34d834d1279 0x11a41c983a296f7 0xe8e47188e50966 0x55c04b81310221)) (q (w 0xe542f9844e8263 0x1e443bc84690746 0x1dcc38781310922 0x9b436486e30ec6) (w 0x1aa4352842102ae 0x11d423c85210a4a 0x214c3c1879d0ff6 0x239447184b31106)))) (q (q (q (w 0xa7c361870c8263 0x11e40ae8a7d0222 0x9b45d981108747 0x1a9429281590852) (w 0x2874400879b0d52 0x2ec05a83a30dee 0x11ac248848f0726 0x4c43bb878908d2)) (q (w 0x214c44188e30966 0xfcc47288f1103a 0x29842cd4131975e 0x4c21d1c7610f76) (w 0x2eea098c3110d66 0xfce3548311853a 0x3c005800d0f25 0xc045e144219112))) (q (q (w 0x1d8e175867e8e1b 0x222649e89bb0d31 0x2ece04380830a51 0x25025e5c5810cf5) (w 0x3141714bcd821e 0x2f4617d82e2979f 0x2f4e1ac83570dd1 0x4c628a830d0261)) (q (w 0x265a5eacadb11b5 0xd5416d4bd78bfa 0x7145398bac97b3 0x29ce432835505da) (w 0x1b725dec0b91779 0x71454f4bdb8eca 0xccc0d582c497bb 0x2f7e22385208667))))) (q (q (q (q (w 0x2f860e181bf1269 0x1ba25f1c2930cb5 0x1f0a5f2c88f10be 0x299a5f3c5cf0096) (w 0xa741994be985e6 0x130c25f89468667 0x2fb6306857097d7 0x29d25f7c4b9177d)) (q (w 0x24f434c4bf18876 0x135426b888897e7 0x2cd4254488996f6 0x2b259ac69b0d2e) (w 0x88c404800b148e 0xfa41f58247043e 0x25342d485ab093e 0x199c33286630d22))) (q (q (w 0x2fde2dd859a97eb 0xe25fcc0930225 0xdca5fdc00f0016 0x2ec1634bfd82da) (w 0x1a925ffc29d066a 0x22244634c018622 0x301605d846a9807 0x17b46014c078986)) (q (w 0x205c43e8a4d1192 0x16aa601c6711802 0x300a604c5510446 0x121c5e54c0389e2) (w 0x303626b8a4a9817 0x303e18382fb1151 0xdd2608c5490b55 0xbec29281771762)))) (q (q (q (w 0x26b43d088651036 0x1ccc39d8721143a 0x3dc4ad894d0e72 0x1a5c198834b0962) (w 0x2ae25d8c6710d32 0x29fc3ce4ab98b66 0x303c1b881770a4a 0xa74258869517d2)) (q (w 0x300c5d88ab910ca 0x1ce44af85589573 0x2ae434d833112b6 0x300c5d885b30ce2) (w 0x2ae660181af09e2 0x2ec640d870d1025 0x25325f4c5811351 0x1a6434b834b1762))) (q (q (w 0x264c3d24c138ce2 0x304c56fcadf182b 0x300c17982ed035e 0x1c3443c4c13853a) (w 0xbb43388c131102 0x2ae655c8c0305e6 0x11a2601c9d10a41 0x174448f43918722)) (q (w 0x1a7430285fb1232 0x256c5f583311266 0x226c43588350666 0x9ac0f84c138962) (w 0x41c254426384c6 0x306618889f0982f 0xe5406b80a708d1 0x304c36e80b50172)))))) (q (q (q (q (q (w 0xa745ff83330592 0x1bec4ca889b106a 0x21ac14e86e70dd6 0xc4427886a51136) (w 0xbe41b740a7835e 0x25345fa82930186 0xf8c4dd869d09ae 0x29342e885490b52)) (q (w 0x180c488891f1232 0x17a40538a090bf2 0x20dc18884f10d4a 0xd541ab88dd113a) (w 0x7da053cc1906b2 0x232a06bc081010a 0x2462053cab9014e 0x292448f893d0bda))) (q (q (w 0x227441b8c0d149a 0x11e453e878283ef 0x199c17180c50df7 0x13c45dd86a503ee) (w 0x2ae417688dd053a 0x2ae446580a705d6 0x6bc4c98ab6814f 0x20fc52485b303ef)) (q (w 0x2ae633888cf114a 0x2ae25fac9b108d5 0xb2255cc927053a 0x29c55c4c13932a) (w 0x1c740f840a78262 0x3d417381bd14fe 0xdc446f827d133e 0xfcc183835506de)))) (q (q (q (w 0x11e21f9c33109e2 0x13c40628a7f0f06 0xd5446f8ab985c6 0xc1c1f98c190cce) (w 0x1cca1f9c8cd124a 0xfcc4ad4c1993f6 0xfce46681af1832 0x18fa60dcbbb13e1)) (q (w 0x199c55c463f86b2 0xbb446f89251786 0xfce46683f305d6 0x3ba55cc19b045d) (w 0x9f40bb81f11682 0x237c17d836f06e2 0x1c8419889f106aa 0x1c1439989ad0e72))) (q (q (w 0x2e414e82c90e76 0x1ed25a0c1af05e6 0x161c489892109e2 0x7c260ec9a90b02) (w 0x3bc0bb837504fa 0xb8417181bd018a 0x237c17d8c1d0cce 0x1c844f882f306aa)) (q (w 0x1c1439989ad0e72 0x24945a082c70e76 0x2d0605c829d05e6 0x2d0260ecbeb14e1) (w 0x24a41f988b9035e 0x240a053c0a7119a 0x29221f9c9050bda 0x6bc483867115be))))) (q (q (q (q (w 0x230c4468827053a 0x29e09880a71212 0x314098c4f108f1 0x156c15486c095bf) (w 0x3a423c46c19326 0x1b741c886be81d3 0x300a1c8c6e71266 0xe461c88b4189ea)) (q (w 0x69c05a886b1136 0x2ffc19989a1058e 0xd6414e833712b6 0x1fbc39b877906ae) (w 0x1fcc3d087e9135a 0x5ea4d0c4c115fe 0x93c388834f025e 0x10941b883750dce))) (q (q (w 0x1494352852102ee 0xbcc435889b09e2 0x26b43d089a105d6 0x130457f87e90fe6) (w 0xd5c1ac8685061a 0x1fe2212c8cb120e 0x2bfc3f787118e6e 0xbc31f49a18982)) (q (w 0x2d427884791766 0xd5414e81af0596 0x2d043f78a210e6e 0x1fa44d687f30f42) (w 0xbcc2608aff066e 0x6c41c8463f9342 0xb1c05a89ad0352 0xd6414e895b17fe)))) (q (q (q (w 0x212c40a887b06ae 0x1d2c53882f48723 0x212c43d8b410dce 0x26b43d0863f0722) (w 0x1fa43f987790e6e 0xcdc2608aff0fde 0xbd61ab835506b2 0xe462808a231411)) (q (w 0x1b9c31fc50113b9 0x132426585cd0dba 0x26b43fa8aff0d12 0x1fe4399873d143a) (w 0x222c412885b066e 0x161c341474b9186 0x256e2c08682902b 0x291457f49a1890e))) (q (q (w 0x22ba511c29d13bb 0x7740064c038e1a 0x146c25383eb006e 0xb8c1708b2f01b2) (w 0x107460186650cce 0x173448186dd0dce 0x209442d8689152a 0xbec44688271116)) (q (w 0x13242658a45115e 0xa7419b8a230962 0x25943774c0391aa 0x300a610c9f7183f) (w 0xbd4461874b05e6 0xd641aa8357084a 0x2d423542f5814e 0x2ffc5fc82c6884b))))))))) (q (q (q (q (q (q (q (q (w 0x2ec165474b853a 0x2bfc51387e897f3 0x269c3994a278982 0x1b724d3c3330476) (w 0xc64264874b0e12 0x1d3c5ff833315fe 0x1ff43fd87371396 0x300e14e8a448e97)) (q (w 0x132426585cd0db9 0x1b9c6018aff0d12 0x2094445833713ca 0x308e14e8bbb10b6) (w 0x99c18b87110ea1 0x1a9a388c29d066e 0xa7419b87110e96 0x1952388c88b104a))) (q (q (w 0x2cbc2d98bfb0866 0x7843fa86670d12 0x15c42b987530cfa 0x240418b85490af6) (w 0x182413389051206 0xcdc2f485fb0c0a 0x96c4468827053a 0x1d2c5dd86a68e97)) (q (w 0xbb417988d5115e 0xa74611871105d6 0x1c4648388c30916 0x140c3a5cbbb0d51) (w 0x29c17a8a270e22 0x56429242f5853a 0x13044ee471182ce 0xa7405382f51216)))) (q (q (q (w 0x308e04b847885eb 0x3c20d3c1a71281 0x6e00e801b1366 0x27442628bc70a51) (w 0x8ba262c4f51682 0x16ac138829303c2 0x15f42a486570ae6 0x1a9450485e91222)) (q (w 0x30962fe89109367 0x24ca613c2930cbd 0x1a22262c947098a 0x1e842924c29925e) (w 0xa744d34c2b8fe6 0x30b600687de934f 0x44a617c00d0f45 0x2eda04bc15d012e))) (q (q (w 0x1492089c6e70272 0x130451140e981d2 0x2772618c0a7176f 0x29c61888f30976) (w 0x1a22053c2f5053a 0xffc37442f58b9a 0x1a1c2908b410672 0x1aa41ab83590d16)) (q (w 0x2f661518bd893bb 0x24ca618c5cd0359 0xc5a619c35906ae 0x30d619c86890476) (w 0x12b261bc1af03e9 0x42c2484c3982e2 0xabc2a8866e9877 0x30fe1aa895c987b))))) (q (q (q (q (w 0x55c0bd844b1789 0x30ea225c5250a42 0xac433744b7896e 0x30e42534bc588ca) (w 0x30ee21984609873 0x27ba620cafd05c5 0x130457f49ef866e 0x27fe4ff82c69887)) (q (w 0x2bfa532c2f314c9 0x6fc2b14c2b9856 0x2b1656286a6837f 0xa0c11f83390d11) (w 0x2bae57586868673 0x3a42354c458a42 0x3a63bc8a210f42 0x27dc2e081ed0ab1))) (q (q (w 0x1de4591847883db 0x17243444b239442 0x17ec13f8ac48b93 0x6bc2e18558958b) (w 0x11e406486c0988f 0x1ce4399895f143a 0x30cc05c81af0592 0x20d4179829d0bf2)) (q (w 0xa744cb889b10d6 0x2fe2360c29d0e96 0x1dca19ac29d066a 0x9bc428474b8096) (w 0x15241ba834d1292 0x246417c83711222 0x2b545cf85e90be6 0xc4444e88370d4a)))) (q (q (q (w 0xc3436088b70316 0x1b0648f8925014e 0x265e019802f08f5 0x2e7e045808f0a89) (w 0x2dec5f9834b1661 0xbcc05c8c1297f3 0x15040c58c49916e 0x120c6244c4b835e)) (q (w 0x23ec26881af1896 0x1b0449284e709f6 0x151a360c29d014e 0x2e7c045808f00d6) (w 0x62c17c837080d7 0x31260d780d6973f 0x312e1ab85fb0d4d 0x313604380850c8d))) (q (q (w 0x313e4a38c15188d 0x314614e833317fe 0x151231ec63d03e1 0x281c56a4c53888e) (w 0x2fe262bc95118ab 0x232a5fccb7b09b6 0x267c46d46c18d82 0x12045e5890f14e6)) (q (w 0x243262cc9210ce2 0x316e3528ad50be6 0x31764158a731035 0x16d44868a7311b1) (w 0x316c3fe87a90ab2 0x267c0d78c5d17f2 0x19c42408bcb00d6 0x2c0e0d78b0294e7)))))) (q (q (q (q (q (w 0x19fc18380cf1171 0x21943fe874305b6 0x267c46f835505da 0x92c4a44c5d853a) (w 0xdd41b78189069e 0x244c17081e310a2 0x17a42f9891b05f6 0x21943528ad511be)) (q (w 0x198c450883b061a 0xa7462e8bbb0cce 0x3164539848118b2 0x2b62539c6c1014e) (w 0xc1c45a8995053a 0x6bc338829d0cfe 0x19c44cf88db05da 0x104c4dd4c598902))) (q (q (w 0x1344524869b0a7a 0x3176035881b11a6 0x2fe434d84d11045 0x208c56188f69047) (w 0x24ec2f681af176a 0x31745dd84fb053a 0x1ac273829d09f6 0x2ed660a8b029047)) (q (w 0x1ac40d8bf911b2 0x19c44cf882298bb 0xa744cf8c5d05da 0x1eec4be48238ce2) (w 0x2c0a62ec7a5061e 0x12044114c5f8f52 0x314c562482398b2 0x24cc61988b90316)))) (q (q (q (w 0xa741648c510172 0x6bc41c889f10de 0x314e258846a98a3 0x314614e899518a1) (w 0x2b164998c331589 0x2b1462789950669 0x133c223805f046a 0x62c2a0854509a6)) (q (w 0x23f462882f31172 0xa74281850109f6 0x20ec44f886f09ce 0x12040d788a11072) (w 0x29c53988231242 0x1d8c16d48238d82 0x29ce5dd8ad49077 0x21f414e8bf9118e))) (q (q (w 0x2b164648671102e 0x229c268818b0a81 0x139c27d80cf1182 0x20ec338899f117a) (w 0xd5435387fd0e86 0x267c46388bd0bda 0x205c43e829d17f2 0x232456284810ce2)) (q (w 0x29c3608823119a 0x1fa43b0848e8d83 0x25e04b84788e87 0x208e18b85950d4d) (w 0x247c41dcc0313dd 0x132436f4ac58d82 0x1a2411f83390996 0x1c843fa81f115fe))))) (q (q (q (q (w 0xcdc3fc87390e7a 0x93c14b4339835e 0x62c1ba837104e2 0x6f419c82f3116a) (w 0xbec4cf866705c2 0x20c41aa835711b6 0x12ec04b4339912e 0x4dc20286c70e1e)) (q (w 0x2bfc3448c350632 0x1fec51089cb0e9e 0x225c19c86a90ffa 0x25e19b829d1062) (w 0x1ea409bc1af13c1 0x1ce64f787ef0dbf 0x26545324097812e 0x2656383878a8e9f))) (q (q (w 0xce204bc481012d 0x1ff441143398902 0x99c49948238ea2 0xc6435389e502c2) (w 0x1ccc3a689ad062e 0x132c4d389470ff2 0xa7457f86890992 0x99e14e8a45066e)) (q (w 0x62c2a084b11445 0x139c13382f3116a 0x269e44b883110ce 0x121445a82f304cd) (w 0x20c444b8339134e 0x234a04bc09710ce 0x2e40784267933e 0x269e55886888673)))) (q (q (q (w 0x1ce404b4a238b82 0x25e36080a7158a 0x1b0404b883b1191 0x1ce627d88fc8d83) (w 0x151a41dc45d0a8d 0xd3c0a88ab188be 0x62c17c8375049e 0x300e0d78c12958b)) (q (w 0x2e7c45b80b905e6 0x273c5324c3591ba 0x62c32d88b70bd2 0x14f42a384e706d2) (w 0x26ec26c845d0bb6 0x22744928c350662 0x1b0414e80a7106e 0xa7461a49cf86aa))) (q (q (w 0x120c45b4c3586aa 0x264c3998a65189f 0x273c61a8331053a 0xc5424949cf814e) (w 0x251c25c83d117ee 0x30cc3b1833317fe 0x13f439987910f7e 0x17f45eb89930de6)) (q (w 0x29345fc826711b2 0x213c40c887f11ae 0xd5414e899f1036 0x1204338898f00d6) (w 0x120417d881484cf 0x99c1aa88df0ec7 0x2fde60a855a84cf 0x1b040538267139d))))))) (q (q (q (q (q (q (w 0x23745cf88b684cf 0x2e7e3068572939f 0x14f45e984e71365 0x132426585b30b9a) (w 0x2bfc3448b9d0962 0x1cf44d687f508be 0x21ac44d88dd0e66 0xa741868a65106a)) (q (w 0x273a3fac33706aa 0xa74053874f06aa 0xd3a4d9c267066e 0x62c08249cf82a2) (w 0x2b1656288b6973b 0x99c36087f5014d 0x26cc1aa88dd158a 0x29c18682670d0a))) (q (q (w 0x3c01b47f58d82 0xa743a749b3801a 0x29c3fa8c4f066e 0xa84163426784ce) (w 0xbfc106474f8162 0x9a416e47f583b6 0x59c4994ac585b6 0x1f6a627c42b186b)) (q (w 0x190a628c54b0a9a 0x9a413089f70f62 0x313a130c5f30b82 0x4fc5ac47b1928e) (w 0x190c120840104be 0x7b43438689189a 0x15642ab8a0313ee 0x1ea41c289cb0f9e)))) (q (q (q (w 0x17043fe87fb0ffe 0x13c422641ed8be6 0x1132501c42b07f6 0x1fc434383fd0a3e) (w 0x1db4501855712be 0x170462686410dce 0xcc353826102ce 0x17cc0f686a50856)) (q (w 0x1ec601987b084c3 0x156434482bb0de5 0x1f343e587a91396 0x1132130c5c104c2) (w 0x12c4e8851f0ee6 0x3134320813f0482 0x272c3e685590d12 0xe14010840113da))) (q (q (w 0x158453786d50f66 0x17cc0f686a504c2 0xa7c53e41ed8b82 0xbd619d82f484c3) (w 0x24fa226c54917d9 0xa7c37946d58352 0x544205805e927f 0x280e33284a9095e)) (q (w 0x2234006800b0fc1 0x2d5e3338b5694df 0xd824e3c1c5138d 0x158c16e82d902c6) (w 0x7143d289870e7e 0xcba1b0c29b15ce 0x1d025acc3290496 0x2fb616d895592aa))))) (q (q (q (q (w 0x313e3f787a90aad 0xf2a62cc3810759 0xe8449a4c6188be 0x161c1e64c63873e) (w 0x11ec567856498cb 0x319e0d88558959f 0xb6c3a386f715b5 0xd1415b4c69819e)) (q (w 0x31ae34d8007000a 0x9e414b4c6d8cce 0x2e9417383750b1a 0x154029800510c2) (w 0x60403e405385f6 0x8c17380fb04f2 0x9cc1ba4c6f804a 0x31bc06d80f500fa))) (q (q (w 0x1ac4325844300a6 0x1acc17d89a9133e 0x14e333869718da 0x8c0c080db01f5) (w 0x1634053464b804a 0xab440f80531352 0x5dc29240538cce 0x14c6354c6d8966)) (q (w 0xc1c5e140538cce 0x2b6a638c66718df 0x31c44094c7395ba 0x206c2608c7198e6) (w 0x9cc03e4c7589e2 0xc1c07d836f0302 0x21642218c731026 0x20fc35986b109ce)))) (q (q (q (w 0x94011800518ea 0x2aea63ac81b0982 0x60403e85170c4e 0x110c639881301f6) (w 0x1acc35884e710b2 0x8c0048057000a 0x216640d866d004a 0x2aee26084f118e1)) (q (w 0x139c1838c730fb1 0x2aec41f86b310b2 0x206c26082b70642 0x2402987e318ea) (w 0x21664138005000e 0x250255dca450d15 0x31d61ca8c718726 0x31de243858d0d01))) (q (q (w 0x31e617d86670cf9 0xcdc26082991575 0x1f8c42c82ad103e 0x24003800500a6) (w 0x1acc41f4053904e 0x1ac242cc4e709e2 0x31cc40d4abb8c3e 0x26e45384c7b855a)) (q (w 0xa6463fc6f518fb 0xbfc0d787a29903 0x1f6463d82b714ce 0x240038005060e) (w 0xbac42c84b10532 0x30ec1e642b7904e 0xa401180570792 0xade15b805280af)))))) (q (q (q (q (q (w 0x1f6242cc5870cf9 0x142438c3b9902 0x19f263dc009000e 0x12c463d4c818b02) (w 0x199c15b867f00a6 0xade240867e80a7 0x20fa63dc0530cce 0x206c0e286b31842)) (q (w 0xc0461d4c218532 0x2400380051842 0x30ee5ca83c49843 0xa401180090a5e) (w 0x1f1400b87a31842 0x19ec5e585870b1a 0x142588c7b0902 0x14c3338009000e))) (q (q (w 0xa617d866718d6 0x14be05c8a3b15b5 0x14c3338029056d 0x28ee2c689a88053) (w 0xbbc17987e5102e 0x1400380090cce 0x31ae0f687c49843 0x12145ce4c7b8b06)) (q (w 0x8c61088131907 0x30861758053004a 0x1b02642c5811055 0x199c33f4c7b98f6) (w 0x163456687a2990f 0x32260048007000a 0x14341b7828b00f9 0x205c35983050a1e)))) (q (q (q (w 0x201c0f68361107e 0xcc42e08c21101a 0x1e5c156881b00a6 0x1c01487e3066e) (w 0x322464280050012 0x1f8c2e08c210532 0x1400380090052 0x3086240867a8053)) (q (w 0xa601480530cce 0x3082422c845058d 0x14c01488330b0e 0x31ac00b40298cce) (w 0x31ae14a821080a7 0x322650e84e708f1 0x1f7a645c1710655 0x2400380050052))) (q (q (w 0x8c0138c6a8053 0x11c62aa847098d7 0xb9a2aac22b0b55 0x18ac03e4c8d83ae) (w 0x324619b8688991f 0x324e0c584830a81 0x3ba64ac28b04f5 0xc7c1174c97819e)) (q (w 0x4fc09e846a863f 0xfec1fe84689933 0x2d961ac8b6487fb 0x1f5a64dc273052d) (w 0x16341064c9d8bd6 0x327464fc817060a 0x1aca650c023004e 0xc9a651c07d0886))))) (q (q (q (q (w 0x328441b4ca5868a 0x1c3e280171036 0x20bc14d8009000a 0x187431582790c4e) (w 0x3ea650c81b1946 0x9401180fb860e 0x5c5da882e9947 0x71441586150c3e)) (q (w 0x1c00280090536 0xbbc16e81bd193e 0x33c01180270536 0x1f6456d878b0e92) (w 0x139c0b9816d1946 0x2400380050d66 0x2400380050fbe 0x327e28786b2905f))) (q (q (w 0x32822d3c5a7065d 0x12ba417c81b105e 0x11e22d3c1250b4e 0xc1c4c24ca181aa) (w 0x20be41786b0930b 0xf5a651c74905b9 0x289c4134ca786fa 0x20fc40f881b06aa)) (q (w 0x320c41b4a27905e 0x8c17582ef1026 0x8c5ce4c83804a 0x31ec00b4b9d804a) (w 0x20fc0048007000a 0x1fe263dc6830b0e 0xb6c654c7410e6a 0x1e8c64182a3019e)))) (q (q (q (w 0x1f640048007000a 0x1c0028305060e 0x20fc1aa8c7b0012 0x33c05c8bec98f7) (w 0x1463d84850fb2 0xd541518009000e 0x1f7c6418337107e 0x2fb60048007000a)) (q (w 0x289a63dc4c90d0d 0x207c417881b17da 0x2e761838b9c944f 0x12143ec84fb18d1) (w 0xa8c0048007000a 0x1a6a5f6c81f06aa 0x1ccc163833118a6 0x2e437a89931372))) (q (q (w 0x19c46418b9d0fb2 0x32ae00380050012 0x2b0c16d833112a9 0x1f643c980cf0172) (w 0x320c655848517da 0x19c440f83550546 0x2fb600380050012 0x414080818101c9)) (q (w 0x940118005060e 0xd541518c1a804b 0x20fc5f68827103e 0x289c3f1881b105e) (w 0x207e00280070012 0x1400380090fbd 0x25a423c481f903e 0xcfc3638756944f)))))))) (q (q (q (q (q (q (q (w 0x12440838328867f 0x1cfc541475789da 0xd7406582da9507 0x172619d85c88197) (w 0x4425f6c29b14f9 0x5943544c1b8126 0x1b9a0b2c35d05b6 0x7942bc4c838c06)) (q (w 0x32b60f285729957 0x25f2657c22b0c1a 0xa6c6014cb18bda 0x31aa601c0b905de) (w 0x205c1828cb38b12 0x300e0f688331806 0x1a0a541ca830e65 0x13044138cb58902))) (q (q (w 0x31ac00b85c114d2 0x1c00283050b06 0x2792534c0b90012 0x1c5c499817d05ae) (w 0x130426486c7128e 0x211434381c1067a 0x201c00c8a8305ea 0x1cec38289ad101a)) (q (w 0x1cfc06587370fde 0x2e40d782c90e66 0x16aa00cc29b05de 0x1f6c3068549195e) (w 0x16cc2e085b91066 0x29a43d185810032 0x20bc41f8c031056 0x14004881f106e)))) (q (q (q (w 0x321200cc81b000e 0x205400b805703da 0x1c0028487173a 0x2e7202bc3070012) (w 0x15c40940cb890a 0x20dc417883f0032 0x70626084688033 0x14a16bc4f118e5)) (q (w 0x142c388078b02 0x204a406c009000e 0x1a6c25882d7090e 0x20ce41383450ce2) (w 0x20cc01282d70fb1 0x20bc41f881b104e 0x20dc338869b0962 0x2400c87e3068a))) (q (q (w 0x9640f8005000e 0xb5e53884fb14d5 0x2b0c06587930fb2 0x19c434d84b1004a) (w 0x20dc00c87e3068a 0x14417883f103e 0x6640d8009000e 0x9605c89b114e1)) (q (w 0x1b0a065c4e915b5 0x139c35747938726 0x207e13b86b09037 0xcba0d5c1ab034d) (w 0x1c640e7482f8456 0x20ce13a85aa839f 0x1bb24d8c629191d 0x12ec23549e5816a))))) (q (q (q (q (w 0x2a0e25d868a94d3 0x113a53dc17714f5 0x29f25cec52b0846 0x59c50c4c03854e) (w 0x323e0f382e8990b 0xdb2657c1bd05d1 0x9e40f34cb78316 0x3d607a80de9973)) (q (w 0x1aa265dc07701bd 0x1ae20acc15902b6 0x16a265ec6250a22 0x33062538cbf8886) (w 0x8c01385830fe9 0x18442d440238032 0xbac635402787d2 0x31ae338867c8feb))) (q (q (w 0x1fd400b81ed0fc6 0x1459e858d0f8a 0xbac0148009000e 0x2ec23fac019106e) (w 0x204c02b87e30ce2 0xb3c3fa87a305e6 0x1400488370032 0x110c03e47f5800e)) (q (w 0x75c35986b100fb 0x64175802905c2 0x1c4d88cb89027 0xb8432588130d62) (w 0x192e00c82eb0052 0x205c40981730d65 0xb8c32587d905e6 0x6401487f5107e)))) (q (q (q (w 0x1c002800905d6 0x1fd627484788c97 0x11e2409c581078d 0x17f4353481789f6) (w 0xdd40b580f49363 0x78c14b80050d06 0x257c36840f585c2 0x2ec605c846d0ef6)) (q (w 0x32e600c802905c1 0x79c1ba857b052d 0x1406f807702d6 0x20ca661c055000e) (w 0x9e403e483384f2 0xa435982e10d62 0x5cc171407d8032 0x1f6359807d198b))) (q (q (w 0x2762663c0190052 0x25c65c87971986 0x19c43d1867f090e 0x6441b85870b1a) (w 0x20fc00380050012 0x31ac3ef4cb9998e 0x1c00287e31972 0x13040124cb98012)) (q (w 0x120414e8337104e 0x32e43258837102a 0x130456e81309987 0x1f7c40a8481104e) (w 0x330c3cb89d9018a 0x2400380050fb2 0x1f7a413ccb90032 0x1c002882700ae)))))) (q (q (q (q (q (w 0x79a02bccb90012 0x3d44ec48279066 0x20dc40688490f2e 0x15c00b81ed1056) (w 0x2400380050f46 0x192c00c802900aa 0x7b400b40559972 0x8c659805280af)) (q (w 0x1f7c0048007000a 0x24003800500aa 0x1f441f40239972 0x8e00c80290046) (w 0x1ac2014c5011411 0xa7456640538c1e 0x1f6657856280ab 0x1f7a07ac4e908e9))) (q (q (w 0x24003800505f6 0x37a002c0230032 0x188c2aa400782de 0x162434140098a92) (w 0x8e24088148033 0xb9a280c4811795 0xa7c164464b85ee 0xbdc5c7480d8352)) (q (w 0x1b0c12186e09057 0xb341508c990ab2 0x6bc40683930592 0x29ec077483388da) (w 0x56c077483788f2 0x158a0adc0cd08f2 0x251a131c1c304c6 0x2f8449981f1047e)))) (q (q (q (w 0x15640d681a6907f 0x11ec2158478834f 0x117c2be83c6835b 0x69c131883e94f7) (w 0xe4c36a483f8356 0x13c429046d5872a 0x2e3e0028bf895bb 0x17a42f988090f89)) (q (w 0x152430f857897f3 0x30d62118c349933 0x8ba5fcc00517f1 0x50c09442498492) (w 0xc7e125831e995f 0xd82659c4fb0d49 0x514195436185da 0x144a54cb982a2))) (q (q (w 0x24f6002893c9297 0x17a4a4c0051291 0x144a6405f800a 0x29360028a4c929b) (w 0x27aa4ddc0051375 0x1452a49eb800a 0x2dc60028b7094ab 0x2cc22f0c0050bc1)) (q (w 0x144044b31800a 0xee002803a9013 0x1d201cc0050071 0x1401b4075800a) (w 0x1c60028070806f 0x1ca5cdc0051735 0x145d44073800a 0x2dee0028b7a9753))))) (q (q (q (q (w 0x29225fdc00517f5 0x144444a49800a 0x2cd60028b349113 0x26ca5f9c00517e5) (w 0x1450149b3800a 0xdee1bd8474800b 0x1f62501c29b1461 0x21e4006800f0016)) (q (w 0xe9c0f0803a8fb3 0x197a661c5730ae2 0x3c3f24cc7852a 0x3326440800d0016) (w 0x1b72665c62b0d61 0xcdc19d835f0eb2 0x1d66149836e86bf 0x1d641b8817f00bd))) (q (q (w 0x1d660ec857282ff 0x1a6c34b834913d5 0x27ac1a38698999b 0x333e66684db1662) (w 0x1b0c08882a914f9 0x9b437186eb0e1e 0x10a40af80930266 0x1e2424784910d52)) (q (w 0x334e0a0812a99a3 0x335620c815100bd 0xf1a66bca71181d 0x47c0a94cd98086) (w 0xad43f24cdb8686 0x8b42d74cdd8566 0x33862da859899bf 0x195a671c34d1279)))) (q (q (q (w 0x31641e64ce5852a 0xe041cc4c598796 0x392673c3cb079a 0x3960828103013e) (w 0x2b6a674c19d03c9 0x16241074ceb8f06 0x6f40e2887d060a 0x2572676c08d0112)) (q (w 0x2b32677ca7d0e82 0x2b32678c29d05e6 0x167c3584cf385da 0x13c31c80510bc6) (w 0x167e33180f70d2e 0xc34440836110f9 0x17041a78b01060a 0x13435885691122))) (q (q (w 0x19ec420807f009e 0x167c45086630cfe 0x16e457c456994f2 0x167e047808d0b66) (w 0x198c33d856915ad 0x29e633189e68ad3 0x198c0f68bcb1121 0x15a44528a791132)) (q (w 0x2b9c50d89f895af 0x16341e2887d0736 0x153c04780890732 0x1442f185491122) (w 0x16cc2b488a5009e 0x3dc56b88a10d2e 0x198c33d8a791132 0x15a609384ac809f))))))) (q (q (q (q (q (q (w 0x2c1250dc3870731 0xcc41664a798982 0x1b5443e869b05e6 0x1e3c3c080910b1a) (w 0x22842a485510a9e 0x130c260846d0d7a 0x21e44468a710172 0x26e439e84870902)) (q (w 0x1fc40587ad0f5e 0x13c07b86631082 0x16cc2e08a908123 0x1e042c6887d15ce) (w 0x1a5a07bc0f70cc6 0x153c07b478f8cc6 0x2443d385490122 0x3de58088808123))) (q (q (w 0x1e063c0838b078d 0x13c2a4857b1321 0x1e02027c0911132 0x2240288a1b0b0e) (w 0x13c0488899011e 0x24625d8686809f 0x298a3c0c5b714c5 0x1d2c227480b8b82)) (q (w 0x19ac17b82e28e97 0x3e607c80c29323 0xcb2531c5b90ab1 0xe2c1d64a91824e) (w 0x13e027889c8717 0x29f2035c48100d5 0x1ac44e4ad78576 0x2be61f584a680d7)))) (q (q (q (w 0x108e211842f0c81 0x18fa217c46512c5 0x2cf231fca1d135a 0x140c23c496385ee) (w 0x1e642824b3d819a 0xd6c35345058d92 0x118c33746c98bf6 0xb8c42182e68f33)) (q (w 0x40c04f80c09087 0x22c044804d020a 0x27e265868a809b 0x11e2365c6cb0f05) (w 0x24ca67ac6a902c6 0x65c0dc4cf784d6 0x1ff267cc211041e 0x15ec44a47858f0a))) (q (q (w 0x11d244ac5c11132 0x1b2e27884c10d96 0x197267dcaeb0a49 0x17a42f988990b0e) (w 0x158a67ec08f011a 0x33b44c4cad91312 0x21f443c829b035e 0xbec18283071102)) (q (w 0x7b444c8a8905d6 0x1d142b14a8999fa 0xbec4408ced0536 0x19c467e885905d6) (w 0x33b654488a11542 0x221433e858d0d81 0x2340458377068a 0x1a8454488a10ce2))))) (q (q (q (q (w 0x6bc4c44a8999da 0x21f443c81c50536 0xbec18283071102 0x262667e8a8905d6) (w 0x2b64399873f154d 0xc1c44088790536 0x2a260d782eb05f6 0xddc1a286c11109)) (q (w 0x1a84046808b1512 0x22444ea887d1542 0x19f2045c6711312 0x21f4045857b1512) (w 0x22443388aa113aa 0x2c8c089408b9312 0x14945a0871104da 0x13c44f88aa508d6))) (q (q (w 0x1fcc3bc89ad0f42 0x130434387ef0fd2 0x224404588a1112a 0x2234420807f1312) (w 0xedc355407f80d6 0x44e14d87d08117 0x158a03fc07f1139 0x9a630486a704d2)) (q (w 0x1e9a3e8c6151479 0xe6c23d878313da 0x16042b985750c3e 0x1fc45287d11132) (w 0x33c0de889d009e 0x2204580889c8f4f 0x1cfc5d647a78f4e 0x130440547d18e66)))) (q (q (q (w 0x160435e8ce69083 0x2274047808900a2 0x206c23a40518172 0x2e41648733143a) (w 0x1af414d80f68d7b 0x15c41cd82f3035e 0x187c027889d0b02 0x3de03f88a500a2)) (q (w 0xa6c16e89731509 0x294c44082ef019e 0x16042b880f710fa 0x13c028861f113a) (w 0x13e3d3807f114a 0x14658082ef1101 0x7fc00a83ad078d 0x224036806f03d2))) (q (q (w 0x13e1c7804f011e 0x234044858d0415 0x1b417f804e80db 0x21f40d2804f937e) (w 0x16cc57385590aae 0x28bc44e86710d2e 0x2b9c027887c80db 0x17042ab89e1034a)) (q (w 0x13e44e806d1142 0x2a5a037c58d0799 0xf3444e80f78b1a 0xe3c4f0808f0112) (w 0x1b445085c10aae 0x844573887c83ff 0x7fc44e867701ee 0x6942e0808d0112)))))) (q (q (q (q (q (w 0x13c03688a113c2 0x19743078a4e809f 0x1fc452808f011a 0x13c44c889d0b0e) (w 0x19c436789e680db 0x227403f88a51346 0x13e027889900da 0x21f4036c305137d)) (q (w 0xd145808b17159a 0x1a6c02883310b66 0x227451786710d2e 0x2262e0836080a3) (w 0x22942e0859f1131 0x28a4027407f80fe 0x228403f806b111a 0x44060404f80a2))) (q (q (w 0x1ae0e982e080a3 0x1fd203fc22d0b55 0x121c026408d818a 0x22740278879060e) (w 0x13e18489be809b 0xa6c047cca30f71 0x2e417782c681ef 0xd8619b884483ff)) (q (w 0x3a63f780e90fe5 0x14822cfc2ad05c1 0x2eb235ec4ed096a 0x13bc23a46cf86aa) (w 0x1ee6383877e8f4f 0x2fea40dc1311251 0x19c446e4845801a 0x34404487991be)))) (q (q (q (w 0x21f6026800b001e 0x21f2003c0a3000d 0x3c3e24881947e 0x2216026800d0016) (w 0x3142446c38f0785 0x66412448918a92 0x67e0cf831e8493 0xc9a18fc2751571)) (q (w 0xbdc6464895855a 0x22762a88cde9133 0x30d2450c54d1741 0xdfc00148a5810e) (w 0x26264148be48007 0x14ba4d1c083160d 0xc45f0452f85de 0x28be35080a6937f))) (q (q (w 0x1b5251ec03318c5 0x7c0d546d5803e 0x25e3508096803f 0xd7a0d5c1eb04cd) (w 0x2ecc2254267867a 0x137402d84e086bf 0x18b403d862e8897 0x13862de8c6689bb)) (q (w 0x1b02297c29b0a5d 0x7ac04b462d8d42 0x18be0268844812f 0x10410746c184f2) (w 0x28fe0208210908b 0xe62527c1af14cd 0xf261e483cb081e 0x10c4308013075a))))) (q (q (q (q (w 0xbfc33b86750602 0x13433382e105d2 0x3c00587e2881f 0x289a33bc04d001a) (w 0x1e0c2b085630742 0x1bbc53e839312ca 0x248448d85b512c2 0xa6c33b861d0c4e)) (q (w 0x143c360840f10f2 0x1acc2f484e70a1a 0x244c44f88390d62 0x25544ae48618ce2) (w 0x11ac258883692ab 0x1d1c3bb87050dee 0x2e4177895d0e82 0x1512382c29b019e))) (q (q (w 0x33cc46647478316 0xa6c29788b916a2 0x22e4183836e906f 0xcc419388ef0912) (w 0x21e441b86710cce 0x9dc13c8273081e 0x1acc27384430c62 0x248448d85b50d62)) (q (w 0x12cc21248378ce2 0x554289893711fa 0x189c31285630cee 0x1e0c3bb86b10bd2) (w 0x2b9a513c89f1072 0x233417681af0c7a 0x22e44b48b510ac6 0x25945138adb08f2)))) (q (q (w 0x227c41c895f0e42 0xe841cf86ef09ce 0x1acc14d84e71406 0x289e31386b08c7b) (w 0x18f2357c6250d5d 0x5cc5e8463d8ce2 0x1ac435986250cee 0x18f446f8a270cce)) (q (w 0x21844848921106e 0x2c2231ec6711226 0x19841d0839f0e92 0x2b6c45c48379462) (w 0x1e0c4dc830719ae 0xa7453e86f506e2 0x294e198832911de 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3763473600043745951748),(2,74054897792156997778620560),(3,10403119255),(4,1062978720179380399),(5,927837191354343568),(6,927837191689978000),(7,927848737300267152),(11,1080970574069645424),(12,1121528812863422633),(13,153935386189829),(15,188186834760201105790816354310),(17,136905372737720),(18,414364154825424921),(19,8892393622247847977167),(20,210015244574799),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,17716936713),(33,92369178460297),(37,15089778950057228369924),(38,145),(39,136905573605529),(40,10940022933),(41,17114734827),(42,486421749064728617),(43,72542707243241762295095399),(47,112161730035856),(52,14942214005766452543494),(53,828762948696875171),(54,16712106153),(55,9187451440589232742536),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,13208693013374449860711),(63,8781713157805590405283),(68,309519165776039700200842985478),(69,1616862092597116990),(70,188026622582875),(71,13245014476742516326422),(72,208915598770267),(75,131949918642217),(78,15384809751750262292499),(79,208915598376989),(80,1071986469458731210),(83,139653010489403),(91,11363757330148186365977),(95,10201768082),(96,10470203538),(97,10470228117),(101,1540284404982013977),(107,1333096278779002897),(111,86871620378770),(112,100065759912082),(113,100066162573463),(114,65288783480752204265234568),(116,1715924790651093017),(122,188022998655046),(123,1616823056242884630),(124,119309428031637),(125,9187199208770443051144),(126,25703448644),(137,170428463505433),(152,188025011970070),(155,195721459277865),(157,1891580569482674205),(172,210015244001311),(173,12618833985101403201556),(178,115463853326510728799469599),(188,12986944728737794744345),(189,1297054836638056472),(190,1297089471455674396),(191,8892249481218429804688),(198,1008894837821505688),(206,103366643736739),(207,103915862737067),(211,59152836500852785484785768382091804676),(213,9372062951975256809513),(214,22951878678),(218,11476992165),(219,11275640994),(220,11544076450),(221,11544101029),(223,1612349146650714147),(224,186925366124612),(228,1612349146650828835),(230,10846928735012546469922),(231,14647174186978827886626),(242,819750800968704162),(243,1035923583082487970),(244,1035927981531652258),(246,69827377897575),(251,7248166953),(255,1387141674270343193),(283,1342104578082299938),(290,124523344187269095199424548),(292,102266259726501),(304,3416099),(305,108209781791902498289950756),(307,2535489386385262585722263803396100),(308,1720571878760570927),(320,1369121227842879528),(321,1369155862660497452),(331,1080961229026328744),(347,136905574064312),(363,572007736318287897),(378,25502392365),(392,3137595),(399,102266125508775),(402,71335294326897291684176051),(409,1387141124581597225),(410,169328750395421),(412,1261038683667218440),(415,307032101584110996091390001156),(431,58488323967010291819049217148701564932),(432,4612172439626495442964),(445,188022797148227),(450,3449191),(453,126459072594119),(456,69825901224006),(460,13691822274),(465,562164749229097569010686127702842412154884),(470,126457663250626),(475,3137895),(484,1044953874094899336),(505,8855491120847215517792),(510,22817677389),(519,75264672211557307473387686),(528,981897980142665818),(529,1657386792527847503),(530,22817767443),(535,999920078253678739),(538,1044957723593662600),(549,138553499295962),(550,1085496718383702214),(551,1513271052884099148),(560,1080987069898670284),(568,1531283802864001044),(574,4685909882372679319577),(580,51681006379033),(587,6174572580),(603,12765583799854018551837),(610,285878490688016073626736040033316445072090396727754756),(611,208915598680093),(622,1144046262788374758),(624,23891632173),(636,188023401308239),(640,136905574113505),(642,2555821323262962247516906628186118),(650,139653010940122),(652,1144037465621381295),(662,1099006967375159443),(663,51681073487897),(681,3383351),(682,8781713157805590405295),(692,8117553796212875288723),(719,102816686727334),(723,591806371361654903372502155423),(740,208915598811181),(751,138554573168874),(752,71939757254701411453976720),(762,210562785402905),(773,2271904730338006148787891343589382),(790,131952670662715),(791,113261375971486),(798,9408961008605368991868),(799,27717001295),(805,100616656699542),(816,3538994),(827,1135020367473262716),(855,140203504943311),(859,140203907596463),(861,14351864145614343290884),(862,12987079853770187432016),(863,14499438098204019703812),(864,131405465313438),(865,14647012050793696116740),(866,14794586003383372529668),(867,14794631044877875544068),(868,1720444884227645487),(869,572025879401340998),(870,197370860912734),(871,11437553315291949621286),(872,23891312681),(873,3547433),(874,2545817330752501710854),(877,3252489),(878,14315015698961427202052),(879,231455587180585),(880,14610163604140780027908),(881,14794640053176776130566),(882,15827531609519291531283),(883,14351918195407746891782),(884,1582216129875072045039775274549252),(885,14610172612439680614406),(886,15975105562108967944211),(887,3473458),(888,186925366124549),(889,3448882),(890,3506226),(891,3514711),(892,572008833682432050),(893,6308642838),(894,1582161660512826952449269436645382),(897,3449113),(898,1013424269528850457),(899,3547417),(900,3186971),(901,3219739),(902,136905573720217),(904,1585320401322893343),(908,3252519),(911,3449129),(912,3481897),(913,986391134678106259),(914,3186987),(915,3219755),(917,3514715),(922,3416373),(923,3449141),(924,1135026961388634207),(926,3547445),(927,3383607),(929,1715923141249425482),(930,13245041498890372005926),(931,1013431976446263449),(932,3547447),(933,277323052425806751079696826372),(934,3383611),(935,1387141674337247251),(937,3547451),(938,14315231881091403317276),(939,856711333598889031927948083291),(940,8781695141208057569449),(941,1711436585126076507),(943,106663500726277),(944,3383643),(945,136905372737719),(946,3187019),(947,3219787),(949,3318091),(955,3416405),(956,3449173),(958,2793522),(960,563012083009683524),(962,25703464982),(964,3416411),(966,106663500726289),(967,139104060465372),(969,14647025561592578228228),(971,873800593164091450),(972,1099002568590778546),(976,3514721),(977,873790697559441448),(979,188022998556742),(980,3449189),(981,1585320401323122768),(984,1927017100693637863179502787624964),(986,1720444884228038750),(987,60480052510790),(988,2793753),(989,3383659),(990,3416427),(992,3481963),(994,1035934577795940454),(995,23958618180),(996,972885280779018311),(999,3481969),(1000,11400367093168751435814),(1002,27716444215),(1003,495452587550982185),(1004,927837191354384408),(1005,1053948976305422442),(1006,1144020968852832382),(1007,136352462291090),(1008,1008912980031717472),(1009,1135013769598091388),(1010,873798394140835894),(1011,1400997),(1013,1053937981860438183),(1014,1071985919098699949),(1018,188022998654998),(1019,3137905),(1020,1387177408666730537),(1026,76171182144862937689981130),(1027,616566683710352780396847947901),(1028,8781690634857503539346),(1029,68727060791364),(1030,169328549060628),(1031,923340188796805266),(1033,9187518994583777738888),(1034,136905372663992),(1035,188025011920918),(1037,12618716999269472804886),(1039,17114194091),(1041,1039908020416364322709259640882),(1043,71335294362929935181734050),(1045,127006143865001),(1047,1058448728716075162),(1049,59157542594288033768750478376474558468),(1051,2089320940643924192246723965403140),(1053,8892344074404938490016),(1055,2194800032385321308686015562851482927395126465505192361988),(1056,68727060832324),(1057,8486331036854822174870),(1058,8560118009301034123417),(1060,563012079788163113),(1062,8781713157805590323373),(1064,72544330885527005354639528),(1066,1071984270166769859),(1068,136905574195384),(1070,12654718666383810674710),(1072,9408961008604697862268),(1074,1720444882952609847),(1076,131957099831405),(1078,195721459228740),(1080,1004404981955256466),(1082,13355951675504417628234),(1084,134702389231670),(1086,8781690634858308944030),(1088,8781695141208057561246),(1090,1035941175671111782),(1092,1139544861915701392),(1094,1044953874766020677),(1096,127008827916394),(1098,103366643867818),(1100,100617059377302),(1102,1062978718233223331),(1104,1071983718196175011),(1106,14462675240287337824262),(1173,8560329690579088072873),(1174,1071986469458452675),(1175,3121509),(1176,187475122028636),(1177,14462598659850004201478),(1178,1582191371073917402547305542893572),(1179,2089281327771555914135819929124868),(1180,68312389428000567644946627),(1181,1720444884026351671),(1182,1139541013624488080),(1183,3448867),(1184,1541626551262151142884897198227460),(1185,1062978719374139562),(1186,1612350796187099174),(1187,14499483139698522718212),(1188,71939757254702510428618896),(1189,9335119983614021296272),(1190,1139532216457855120),(1191,3137877),(1192,195720653922372),(1193,1099007517198532786),(1194,18740564065547416412299284),(1195,76473376692741807541674138),(1196,51683221094468),(1197,136904701575352),(1198,11437260579666835947545),(1199,3481957),(1200,7248314418),(1201,127005875388585),(1202,3481959),(1203,123155503644693),(1204,255039224581488759049312927748),(1205,140203907596495),(1206,846779546028318874),(1207,139104597156043),(1208,1139531664621789354),(1209,2810167),(1210,1715931938416320554),(1211,1630371791967707210),(1212,1085496718316355754),(1213,1121523314097201315),(1214,1630365194897940522),(1215,1071985917487964323),(1216,9408915964909761839248),(1217,14832672962),(1218,136905574064281),(1219,3383655),(1220,569483248557709473859642834972),(1221,3800344561397405089812),(1222,1387177408666730532),(1223,1121530463808970968),(1224,124806852059286),(1225,3383346),(1226,2810137),(1227,2801671),(1228,1121489226686472342),(1229,196835533447247),(1230,136901479940246),(1231,136905573990583),(1232,136904701313177),(1233,23575750731575332442406918),(1234,102816619479190),(1235,68726724984868),(1236,136905574121655),(1237,139104932921527),(1238,3383679),(1239,2924853),(1240,1720444883825385534),(1241,7600842271575050961040),(1242,22885007428),(1243,7248314388),(1244,3514709),(1245,139101912670352),(1246,9187564043772244574344),(1247,2089281327771039405301756061679620),(1248,8560329688929820631209),(1249,8670969634171383210138),(1250,60480052191273),(1251,1607845547023458345),(1252,2785285),(1253,3416445),(1254,17114734823),(1255,1135028614817333420),(1256,210015244394575),(1257,136905574195369),(1258,136905574113449),(1259,1724940787072729136),(1260,102816686727318),(1261,132503500562592),(1262,34897589212001704645165698500718249831840373325828),(1263,139100771770522),(1264,195721459277860),(1265,139104596238397),(1266,1950086128187129875),(1267,136905574195416),(1268,38387453335714659312222246),(1269,1139543212781961360),(1270,3416421),(1271,208915598811195),(1272,210015244525630),(1273,103366643867802),(1274,8781695141208057634985),(1275,1612358493171146790),(1276,1612358493171146822),(1277,3383355),(1278,3121493),(1279,1715904447135498260),(1280,9335137996364538552496),(1281,6308806711),(1282,4612100382582213328932),(1283,3137893),(1284,1720444883556876367),(1285,208915598811228),(1286,8781713157803040268458),(1287,5),(1288,1558298803558899738),(1289,196271349284958),(1290,11585118262331840020506),(1291,134702523932822),(1292,193137688850243785514731831302),(1293,15235383493),(1294,3383639),(1295,51683221094420),(1296,3449175),(1297,68727060529188),(1298,69825498497086),(1299,17114685615),(1300,196271215050849),(1301,3137917),(1302,1071985919501590726),(1303,123156577640507),(1304,6308806706),(1305,1720444883153936439),(1306,8302007703607811686536),(1307,1085497268139327663),(1308,132503769120937),(1309,136905573720233),(1310,255037108223340089959562477572),(1311,8560118009301034107033),(1312,1013431975908999321),(1313,1148550411701575856),(1314,3121202),(1315,103365905473687),(1316,1139544861982810256),(1317,139104597278877),(1318,1139544862318354576),(1319,414361955399442457),(1320,8892375605649106927791),(1321,5111783768062887690788711063846973),(1322,8744810656961022754960),(1323,100617260703910),(1324,1085495069048692899),(1325,115461271264294843655635003),(1326,11363987070903786962964),(1327,1663173),(1328,57491281268285738268900803298793144324),(1329,195721459228708),(1330,1387141673934725145),(1331,414361955399401497),(1332,186925366075412),(1333,187473041219609),(1334,208915598762076),(1335,8265069193209423577184),(1336,22817767449),(1337,572019282264440882),(1338,128656686538949),(1339,1387139474911469593),(1340,1711436585461702753),(1341,8892371098750273749128),(1342,3416114),(1343,3416123),(1344,14130485214428430483494),(1345,208915598630972),(1347,22817570841),(1349,1085497266528452777),(1350,1148546013588078759),(1351,1396146674501730326),(1352,8080520683831013228691),(1353,1117005968963780752),(1354,208915598762044),(1356,23891632205),(1357,208915598770273),(1358,210022760964193),(1359,1612358492768493606),(1361,1607853793696514108),(1362,210015244632161),(1364,1720444884228071521),(1365,196271215042620),(1366,1535796199658586172),(1367,28253716516),(1368,1085491220020134048),(1369,1612358492768493638),(1370,96768365953177),(1371,27649736740),(1373,17114685671),(1374,73753109108662251763941538),(1375,70730351788226115544768659),(1376,68727060791332),(1377,1139544861244612796),(1378,11437233557518980341782),(1379,1044962120432017571),(1380,8781690634857772146851),(1381,230905831325793),(1382,486421748863352873),(1383,56629546762262),(1384,1612349146650828841),(1385,8080624266071344644251),(1386,1720444884228071518),(1387,27984896037),(1388,1387139474911428633),(1389,188022797033497),(1390,1585336894333091920),(1391,188026622828641),(1392,23892697156),(1393,230905965559902),(1394,103366643605651),(1395,23891640361),(1396,1612350796187099206),(1397,194072191795292),(1398,4612122919274463854624),(1399,209465488818270),(1400,4686036005156035477596),(1401,210564866080828),(1402,5152326321881675633144491138433198),(1403,38387564232380472663433271),(1404,8670969634721743126723),(1405,2892119),(1406,22952468574),(1407,208915598639163),(1409,195720653922345),(1410,1711436585461702748),(1413,139104597278907),(1414,12654745688531666354198),(1415,69826371108934),(1416,8781695141208057520291),(1417,846773498311606425),(1418,837767947586076827),(1419,12483739699),(1420,1657393389933281360),(1421,188574767890526),(1422,139104932921560),(1423,1099002567986733239),(1424,1891580570220855355),(1425,1896067126343770137),(1426,23892107372),(1427,24092852294),(1428,17114734767),(1429,6174572594),(1430,134155586912307),(1431,100617260621977),(1432,1139534415615328400),(1433,210015244181535),(1434,76473561101653343815221392),(1435,131957302050973),(1436,127005875265686),(1437,11585127268431583174682),(1438,188025011429401),(1439,101167352037399),(1440,14094897809208430526543),(1441,1085498367651094704),(1442,136903694680233),(1443,8302034752695648379030),(1444,123156108107928),(1445,1058449279075893411),(1446,1720444883825385566),(1447,6789163015433339715732),(1448,16711491737),(1449,136904768422041),(1450,139104932954332),(1451,139104060137651),(1452,102816283992218),(1453,123707676033181),(1454,122607895969951),(1455,1085498367650930864),(1456,1711436585461702716),(1457,188025011920966),(1458,1720444883153936415),(1459,1720444883153903647),(1460,11437481256048577101871),(1461,17114603739),(1462,1067481766225600674),(1463,1058449279075893421),(1464,1085497818096042128),(1465,1004406083547447455),(1466,103366442328219),(1467,71637525772793750729613466),(1468,7969822195093433688212),(1469,1139544861915709584),(1470,1062978720179642575),(1471,139104932954299),(1472,1085497268139319472),(1473,1085495068512084144),(1474,846777896827855001),(1475,1139544862318485692),(1476,210015244476478),(1477,1139544861244612795),(1478,7969822195093433688214),(1479,1139544861915750544),(1480,1144042956669296749),(1481,13135225823437870047300),(1482,126458804101314),(1483,8338932739496235008195),(1484,1085498367583994054),(1485,72846562340430664325890192),(1486,871611341558262916287430230048),(1487,8892389116999288766630),(1489,8818561578617231671459),(1490,1008928922883293336),(1491,1053942376752324662),(1492,71939757254701411453919376),(1493,1117015867520950365),(1494,11437260581316170539046),(1495,139653010899039),(1496,4563738649),(1497,193520556818449),(1498,62129588027433),(1499,8389402683),(1500,2891826),(1501,3137586),(1502,186923487027225),(1503,22817767501),(1504,22817808461),(1505,136905573728409),(1506,1099002568590680211),(1507,188180185373013794954013704196),(1508,423388948615020570),(1509,136905574113496),(1510,123875410563966681466545386598760192196612),(1511,101167352135703),(1513,21103076649220553042591711637287256068),(1514,12618653910390977314841),(1515,572015983461122098),(1516,11437553315291949621270),(1517,12212086874558538317828),(1518,13208440772759499759657),(1519,1585381974309847132),(1521,1085498367919390893),(1523,2515296122368746694291070814126084),(1524,136905574113463),(1525,14499577742229806120964),(1526,3416119),(1527,22817759309),(1528,128657827389637),(1529,9335151508811345526928),(1530,414364154825424916),(1531,4563812388),(1532,68311466874590560183525487),(1534,122608164405407),(1535,169328750559261),(1536,69826371108923),(1537,27984846867),(1538,22817767453),(1539,22817808413),(1540,1071986469458256035),(1541,136905574113433),(1542,139104597270685),(1543,136901613240344),(1544,1071986469458731178),(1545,30789681315860),(1546,2924594),(1547,999920078253867035),(1548,2531387),(1549,10404224882845128286229),(1550,118789505999980793698582532),(1551,2940978),(1552,136905574121697),(1553,188022796804115),(1554,1117019159948812395),(1555,1085497268139327661),(1556,196271215050812),(1557,4612122919274463846432),(1558,74961001748459372992938128),(1559,510089935508051612032952303656),(1560,195721458720809),(1561,118479416146543790858043398),(1563,1333096278779019272),(1564,990912328639266975),(1565,69521462848589933881868424),(1566,1099007515789025443),(1567,93696436758871651297673241),(1568,1540332239912845406),(1569,208915598680123),(1570,4612172460519766851664),(1571,195720653676585),(1572,162731479343121),(1573,1720444884227678255),(1574,202317723713553),(1575,25569361988),(1577,22818824212),(1578,1607854893543809118),(1579,572019282264440900),(1580,8560325196876743295112),(1581,14094366441079263076446),(1582,107900798860221099312390203),(1583,231454781825065),(1584,8892375602351109095560),(1586,9187564034978769043592),(1587,23891640365),(1588,3468267139824309649433),(1589,139104932921528),(1590,1585355586030780507),(1591,16712106137),(1592,1541633978902386855166546592972804),(1593,51683220971545),(1594,170849024859902946555495235588),(1595,1121530459983257753),(1596,136904768413875),(1597,208915598770253),(1598,28790456345),(1599,6174425113),(1600,136905574113464),(1601,963155738054457713162245505030),(1602,235232183842255729255432454150),(1603,136903694680243),(1604,27717787670),(1605,1004406083547381919),(1607,69519986937908557700677782),(1608,208915598770235),(1609,123709958095001),(1610,1071952929991499942),(1611,10330428913095199105044),(1612,1148547113099509926),(1613,1080995314088116392),(1614,4169446102447027535913),(1615,17114603679),(1616,188022797033503),(1618,139100771729578),(1619,12175256455500821782597),(1620,1400688207548842025),(1621,589329282504743889796995547298),(1622,589329584920792334980951113890),(1623,851282594758877330),(1624,1630372891680661546),(1625,210015244632155),(1626,136904768757944),(1627,1013413282600845465),(1628,121508585619613),(1629,96217469214866),(1630,140203504918735),(1631,8707921672963121340618),(1632,584378731273521082861757259978),(1633,8781695141208057634962),(1634,1004403884255756447),(1635,1085497268139327657),(1636,927841590474686518),(1637,17114652847),(1638,9335151512112028147856),(1639,9335151512112363692176),(1640,4650225346454036132294450151119633031211565060),(1641,981873240057274514),(1642,1067474620406661264),(1643,1531360774919520310),(1644,70125372275003644940845200),(1645,8117553783565672751252),(1646,873801144262352950),(1648,1630365194897940554),(1649,1139541013624758416),(1650,1085498367919587497),(1652,6936818044912346136743),(1653,228704727261209),(1655,279253966913945625),(1656,486421749064605721),(1657,486421748796244009),(1658,1720563082667474975),(1659,118478825850720236066701318),(1660,8560118009301235474568),(1661,4612172460519766851616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2195390,get4 s2195390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2195390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfc197819b03cd 0x23bc20782e3150b 0x199c14d829d11be 0x19c433b817102e6) (w 0xb1417580fe881f 0x2bc05d86d5090e 0x11ac23484251172 0x1bd439e89b914e2)) (q (w 0x12cc529840f0cc2 0x5b4289817111fa 0x1874273867702e6 0x18f435886b30886) (w 0x242444f886f0cce 0x178207fc67110c2 0x13433386630456 0x178660f8ae8881f))) (q (q (w 0x129c0a2841509c9 0x118231eca5f095e 0x1392218c431080e 0x12bc25381450822) (w 0x89c19348618862 0xec41da841a94a7 0x130425d88f28763 0x13400589b2876b)) (q (w 0x2a5e05181289513 0x1392550c5c111d5 0x5140944aa780b2 0x2ae633284af094e) (w 0x222574c1af117d 0x239c44188d110a6 0x1a1a580c8eb117e 0x102c1f74a45948a)))) (q (q (q (w 0xf2c1c08982960f 0xc1c182804318ca 0x117c24088150a7a 0xb82584c04d0b0e) (w 0x32540dd4ba185f6 0x2bbc5364bd1832e 0x29f43fd86ac95df 0x2bba5f2c35517c3)) (q (w 0x78c2b94bfb8bd2 0x30d60eb8a56983f 0xbec628c6671989 0x199c33285a698c7) (w 0x31960b485428b4f 0x2c361aa82a31619 0x195c22385b31889 0x17343a54c458cba))) (q (q (w 0x2b741ca813d0742 0x11ac23a86870d16 0x28844e587a108d2 0x1ff43fd88010ef2) (w 0x1a723a5c4c109e2 0xa4c22e8b311376 0x323602686570caa 0xdca64ac29306ed)) (q (w 0x306a651c6b30a62 0x586249848f02c2 0x2112249c2951705 0x47c1964c1b8b16) (w 0x5bc54b4cc58cce 0x2cc08486ec952f 0x12a2059c9470d7e 0xf8c02f84d30236))))) (q (q (q (q (w 0xf9c1184109809a 0xe241f643e7802a 0xc1400c46ed8872 0xff412189468033) (w 0x4ec34586871266 0x2d9c01486090a42 0x1e7c2788aa50982 0x3c3cb43fd8ffa)) (q (w 0x337e026800d0016 0x8ba673c0e102e9 0x33b62d785a904ee 0x22e2f9808b13ed) (w 0x441cc805d0371 0x9e40f24cfd8026 0x4f4373875499ff 0xb242168163047a))) (q (q (w 0xb7413181f1058a 0x1cf42b1856505b2 0x1ebc4c3873f0da6 0x7140d7855b0f4a) (w 0x3c617423d85da 0x24f42d54263809a 0x121c021442d809a 0x1342c083c70786)) (q (w 0x30be2608a6c8eab 0x340646a81c51201 0x340e35886c105d1 0x13428885131525) (w 0x1340078c2c9527 0x3401d8576985b 0x134317800b001e 0x185c1d485769a0b)))) (q (q (q (w 0x47c02f4d078afa 0x199c1938329044a 0x121c00c4d09809a 0x19c449088b9119a) (w 0x252e026894a9a17 0x252249ec04d1279 0x13402f4949809a 0x10e026804280bf)) (q (w 0x25324c0c04d1301 0x134526494d809a 0x26ee02689ba949b 0x29524f5c04d13d5) (w 0x1345b84a55809a 0x2cc60268b3096e3 0x2a007c04d001d 0x134006400b809a))) (q (q (w 0x2e6e0268b9a801b 0x2dea5d4c04d1751 0x1345244b7b809a 0x222602688889493) (w 0x2fca59ac04d1669 0x1344d94bf3809a 0x1602680049367 0x33325c7c04d171d)) (q (w 0x1346674ccd809a 0x33660268cd8999f 0x5fa66ac04d19a9 0x134671417f809a) (w 0x338e1108326809b 0x18a435c843f0af1 0x16e44ba4d0d8cd2 0xf443744975952a)))))) (q (q (q (q (q (w 0xd241a3805e9a1f 0xd0c1a0805e9a23 0x8a6114800c9a27 0x2a7a68ac0430789) (w 0x1fe2366c5fd0d9a 0x27d24d7cb03135e 0x36c335892b1302 0x24ae0ed864b14ae)) (q (w 0x1f124c0c34716dd 0x17a4fac46308ca 0x12a4253811f07c6 0x345e0ed82e496df) (w 0x2ca4358861b1511 0x320e3028c829a33 0xdc4147814b00bd 0x8c268dc30506de))) (q (q (w 0x9bc15982970ba2 0x17c0a28cb90652 0x4aa68ec41904a2 0x2d240b482b509a2) (w 0x17c126832b064e 0xdcc1b7814b060e 0xa5a126c4191a3a 0x6c419f4d1d84e2)) (q (w 0x14bc26084c3097e 0x42219fcc7315b2 0x18ac54441098a16 0x78c44044bf8c52) (w 0x272c3ad4d1f8ae6 0x348e1f58cec9a43 0x3496005800f0fb9 0x345a693c9bb0d39)))) (q (q (q (w 0x1b042ba4d2985ee 0x34b606d82e69a57 0x2d824e0c5851381 0x297c1e34d2f866e) (w 0x2f360858bcc9a63 0x1a6034875d06c5 0x2a221b1c45f1481 0x6323aec6110c26)) (q (w 0x4941b7837305f2 0xd2c26b84d113be 0x15fc1074a41929a 0xa2c1ba4d33852a) (w 0x34960068d249a6b 0x18060e186010ac5 0xd3a57cc46315f1 0x2e6a1a7c05b00ba))) (q (q (w 0xb625cdc05f07c6 0x22443e24d37926e 0x1f165fc85f30bda 0x1e025fcc34900bd) (w 0x1e0448c4d398982 0x315c48d4d3b8982 0x19ba69ec9211252 0xd1434f4d3f8ce6)) (q (w 0x350e50385569a83 0x11126a2c4f1120d 0x241a6a3c89d09ba 0x242a6a4c9191a72) (w 0x352448f4d4b8382 0x316e62d8d4a9a93 0x155c6a6ca071551 0x246c4848d4f8b6a))))) (q (q (q (q (w 0x19ba6a8c9211252 0x13c44824d538a9a 0x2244704d559246 0x228c43988cf122a) (w 0x356627889009aaf 0x356e49484f11211 0x237c11ec29b0479 0x21bc44f8913119a)) (q (w 0x357e43689189abb 0x21b2612cc251231 0x244449289b1140e 0x6bc4634a079232) (w 0x12aa6b0c55b10da 0x34044614d638a22 0x40c0a380c09a03 0x254448d40c18202))) (q (q (w 0x51e14e8a148203 0x248250ac8690aad 0x285650a81018202 0x23aa6b2c0a711dd) (w 0x23c44738d6783da 0x35966b28d69814e 0x6ea503ca07124d 0x261c4a24d6b8b1a)) (q (w 0x23845c981c50f4a 0x24a448a891d1246 0x16d44904d6d919e 0x28526b7c8691236) (w 0x68a50ac7fd0f52 0x2e4c4944d71844e 0x35d60f6891e9ae7 0x1ca6bbc8690d11)))) (q (q (q (w 0x24926bcc46308ca 0xa8c64e4d499a92 0x24644a8891e9af7 0x1aa43fe87a912a3) (w 0x203c1cc4d7d924e 0x1d2407c00f0016 0x1a5a6bfc46308ca 0x201c3ee4d818cca)) (q (w 0x160c65548078fc6 0x360e05388ec9957 0x23aa6c2c0a301bd 0x353c4754d8786c2) (w 0x146a6a7c8e911ca 0xe0c03a4d8980f6 0x2eec4d84d8b94ea 0x23b448c8911053a))) (q (q (w 0x363656d88aa9777 0x363e48e85b71245 0x248a00dc01b1021 0x2332697c91d1a5e) (w 0x36464778929012e 0x23b449380971195 0x3656319887c9b27 0x34be4788d2f1251)) (q (w 0x239c45f8c9d11d5 0x2c5c31688e911a2 0x24546bd88e0993b 0x23c448e8923119e) (w 0x15a623285689af7 0x129a6cbc00b0876 0x33b26c5c42f1b16 0x12b41cc866900ba))))))) (q (q (q (q (q (q (w 0x366652f880f001e 0x249c4928d751221 0x366e0058c2c9aeb 0x36762c385810c69) (w 0x4026abcd571245 0x367e4f689cb0d0e 0x247a6d0c2a312c1 0x367a6d1c9251016)) (q (w 0x13c45784d9f9ade 0x3696505892295e3 0x1c1646e8705116d 0x249a6d3c0cf1155) (w 0x36a63f489ad0d4e 0x36a66d4868b1249 0x11a46d5c29d0ef9 0x1cc6cd4dad91da))) (q (q (w 0x36c6269805e9b5f 0x18d26d9c0a711e1 0x36d624c85a90886 0x16ac2d783e90c69) (w 0x36e615981b69b6f 0x25426ddc2250b5d 0x12c41c789518f8e 0x36fe28384449b7b)) (q (w 0x370648785fd122d 0x37042f985ed1219 0x370e00581289b83 0x18746e2c28d0cb5) (w 0x1acc5948a929b8f 0x23741aa8a069b93 0x2e9c2ab4a0791da 0xef41dd853c9b97)))) (q (q (q (w 0x35cc4978a6c9b9b 0x37326b9c91d1252 0x237a6e7c63d1306 0x23726e8c8ef06aa) (w 0x162c6c14dd386aa 0x26cc31782e89bab 0x350c43249b38016 0x246449288dd0b72)) (q (w 0x17f45094dd791da 0x2464492891110da 0x284e1c7892709ce 0x24a45c88da111c1) (w 0x15f45094dd991e2 0x129a509cdc91b9e 0x15ac1744dcf94be 0x14b4438456b8cde))) (q (q (w 0x1ec6474ddb895a 0x440b88a970a36 0xe6402d88710152 0x323e4c18a5f095a) (w 0x2c5c1768355106d 0x23b446588dd1222 0x249c41a886b1136 0x37242c584e7191e)) (q (w 0x323e4c18dcf0afa 0x23b446e83550e09 0x62c1b382e3124e 0x2a464785470d3a) (w 0x16c2568871152e 0xef41dd839914be 0x372450989831b9e 0x5a429f8d828153))))) (q (q (q (q (w 0x2a22382c4ab0252 0xb8c170803703ba 0x77406f82e89427 0x284c3ef8c2d05f2) (w 0x30b66c1850b0a0e 0x1c146168a071bb1 0x15f42c58a4d00b6 0xe641dd8a5f077a)) (q (w 0x199433684651306 0x2a61c78dc90152 0x48c02f8c0900e1 0x371411747058236) (w 0x1742d485ad0aa2 0x2a41dd839914be 0x18440068d98940f 0x281e0548a070c26))) (q (q (w 0x30e2604c1851561 0x281e4c18a0714be 0x8a46c1850b1b99 0x16bc676860f0c22) (w 0x297c02e858b0b52 0x281c33489830732 0x332c54940a98152 0x163c4c18a5f094e)) (q (w 0x29c6a7460f8152 0x15ac6eb8926940f 0x30e42738a97162a 0x297c02d84a7095a) (w 0x163c1c789830732 0x30b621e8a748ad7 0x15ae054860f0ad5 0x1a92307c4b11b45)))) (q (q (q (w 0x323e4938dc11a86 0x16c2c28ddb094d 0x236a6a1c39914be 0x183c6a14d8383da) (w 0x15ae054838f0ad6 0x297c25385091a91 0x30b4253460f871e 0x19cc2b54d438d72)) (q (w 0xba417e8d848ad7 0x32420ebc1d705c2 0x75c4d942fd925e 0x5a429f8d489367) (w 0x2e8a6c2c4ab0252 0x36546bc88a10376 0x3524284850b0a0e 0x19b4334858f1b0a))) (q (q (w 0x5a40944d8588ca 0x323a29fc4ab0a7e 0x352429f84e70a12 0x1741de8d850b0a) (w 0xeec52f83af00b6 0x15ac23289830732 0x15ae054838f1ade 0x16bc61c822919d9)) (q (w 0x260c1cc8a5f00ba 0x23aa647c54916fa 0x18d43824d8595fe 0x6cc0d1470580ee) (w 0x241c2608da29b33 0x2a1c45c4da3924a 0x2a41c78da29b8b 0x3402b8d249baf)))))) (q (q (q (q (q (w 0x15e0058677110a 0x3766473886511ad 0x17cc46d886511d5 0x14246e74dd99bb2) (w 0x323c2b54ddb9306 0x16a413b85ae991f 0x376c6478d749bbb 0x12aa647c0a91bae)) (q (w 0x8a609482290886 0x24026ebc5851b25 0x142c29f4ddb8982 0x16bc67682291b46) (w 0x16c02e83bd0b52 0x260c1cc83bb14be 0x15ac647866908ca 0x203a114c0a9071e))) (q (q (w 0x144453a84ad1996 0x249a29fc9831b9e 0x2a41c78585140e 0x315c46d453f8a7e) (w 0x14bc45b456b91b2 0x9e4103830310f2 0xa2c34e86b10662 0x14b44d98cfd0d0a)) (q (w 0x2c5427385111b86 0x1f4488480f8252 0x1ff41aa83850ad6 0x35f46e086a51a9e) (w 0x2c5454b880f124e 0xe6452f805b095a 0xe3c29f858f077e 0x260c6e784e70152)))) (q (q (q (w 0x315c475407d8452 0x35f42b5835511d2 0x163c58a89b3124e 0x12b41cc8dd700b6) (w 0x1f4284850714ea 0x2a41c78dcf09ce 0x1e3c676407d9306 0x17425681290022)) (q (w 0x260c1cc8a5f00b6 0x234203ec07d0452 0x2b6c45d40a99b1a 0xf8c1cc43bf91c2) (w 0x1f403c8c3914ea 0x2284404407d9306 0xa8c46e453f90fa 0x260c6c0807c8f1f))) (q (q (w 0xc0c5a4407d8452 0x36ba114c36f06e6 0x2ecc445480f8a22 0x19b45d18d789143) (w 0x281e1518a309367 0x22ba5bac14316e9 0x30b42554c8f950e 0x2b6c4584c2d8d72)) (q (w 0x12b42888a7499fb 0x141c2534a758952 0x1c142544d4f87d2 0x32fa382cd4f0a16) (w 0xe43254cbf87d2 0xa1c12c4d4f806e 0x33061f48cc09afb 0x8161b8820506e5))))) (q (q (q (q (w 0x1a926c0cad511d5 0x31942554d8d9bb2 0x5bc2554c658a16 0x36be6a289269b47) (w 0x23926d1c1731b45 0xda6ecc8ef0982 0x18b44744ddf8146 0x378e31688ea9bc3)) (q (w 0x296e52d8d8111d1 0xb9a6c0c5b70c85 0x240a6f2c62f1512 0x14f26f3c91b0382) (w 0x36c5444de98a0e 0xbe45d286b29bd7 0x12b461c8b149bdb 0x376c4894b158cda))) (q (q (w 0x248426089049bb7 0xdcc183818c9bdf 0xd3c2898c9b06de 0x161c2c686b30d62) (w 0x2dac1cc805b00ba 0x260c34b434f80fa 0xd3c03e8df18ce2 0x37746608af4869f)) (q (w 0x24ec1768a8095eb 0x237c6e881c50be6 0x23bc4898921119a 0x17046d04a81962e) (w 0x23c4494892311c2 0x141c2328a129b43 0x368c54b84ab095a 0x37ce17d8b1505c6)))) (q (q (q (w 0x2a06540862d1601 0xd3c1c78df31b42 0xe6402d8a5f1306 0x1f42c0858d0b0e) (w 0x161c2c685811aca 0xb821a7c34f00fa 0x1c402b4da183c6 0x14626f9c07300ea)) (q (w 0x368c06f4df580f6 0x1f46f8834e9b47 0x16a46ee863480fb 0x18d644e8075069f) (w 0x326f8c5090a79 0x26cc6ca4df78a26 0x35c40064df98a7e 0x30b46b18df69ae3))) (q (q (w 0x12aa6b1c323044e 0x241a6fbc1250a16 0x156c3e389250982 0x2e8c138865a9bf7) (w 0x21b26fec00d1ae2 0x66c2bc4aab9556 0x1dc0928633065e 0x1f826ffc54d00f2)) (q (w 0x210600b87e31082 0x30b609285131859 0x380600681d11ae1 0x338a701c22d065d) (w 0x19a47004e058682 0x12845464e018cda 0x19a46b1832f0346 0x34346b84a8d8cda)))))))) (q (q (q (q (q (q (q (w 0x19a46168a8d033a 0x34ec00b4a8d8cda 0x2dac54687e10fc6 0x119403e838f1576) (w 0x16140dd857d14be 0x3652546c39900ba 0x3436039807500e2 0x352269dc29b1769)) (q (w 0x34346ff8df91bd2 0x358e232866d0cd2 0x358c6fcc89d0fbd 0x119403e838f151a) (w 0xef41d78a5f0776 0x1742c281bb0afa 0x199403e8d410732 0x358e23287de951b))) (q (q (w 0x37c60d28df11bf5 0x37c470085110d65 0x37e41c78c2d1ac6 0x9ea616ca5f08ca) (w 0x380411381d10402 0x35246fb8dbf00ae 0x30b46f9863509ba 0x19a403e838f0b1e)) (q (w 0xebc52f83bb08ca 0x37f20e8ca8d077a 0x80633686691bd2 0x2aaa31ac1af1199) (w 0x264c4dc8de70576 0x18d46b087a50f5a 0x37dc1004a8d9bf6 0xeec1c78d63151a)))) (q (q (q (w 0x162c0dd83bd14be 0x1f40e8839900ba 0x297c232807d1bf2 0x7e60fc827a83a3) (w 0x199403e8d4103a1 0x14445d1863083a3 0x35c2100c6b30d62 0xca40ce84a11a8e)) (q (w 0x210213dc66d0cd2 0x119433686690402 0xe3c34b8b6b0376 0xe6402e85810cca) (w 0x30b60e8858d0b0e 0x89c19784a11b99 0x1f46fb8dbf00ae 0xebc52f83bb0cda))) (q (q (w 0x16042c38df309ba 0x1286616846503a2 0x1ea4379829b1b95 0xcc4344899f0fde) (w 0xca4092827a9a8f 0x37cc2508d511a8e 0x199403e838f1ade 0x297c1dd84650cda)) (q (w 0x6ec2c383bd075e 0x30b41cc805d0b1a 0x22f213dc1d10b02 0x128614d88db1606) (w 0x74403e8b7f04f5 0x3324044823c84f7 0x27d400b87a305d2 0xac3c6807500e2))))) (q (q (q (q (w 0x22746ee8039006e 0x297c2c3858d04f6 0x19b423281d10b02 0x1f4186838f0cd2) (w 0x19bc159880e8057 0x8f61598d0c83a3 0x14fa110c2210345 0x1f7c2a68d710ada)) (q (w 0x19ac33381d084f7 0x1f720e8c51104f6 0x9ee00b87db18ae 0x15346b881df0019) (w 0x15e41a2819c8f47 0x153428384431a92 0x1e8e15987a2901f 0x139c0e8827b101e))) (q (q (w 0x15a461c84a70376 0x297c1d7805d0b0a 0xac03e838f0732 0x2b542f689d683a3) (w 0x7462be81d084f7 0x203e3ef8a5f0ad1 0xac25384090731 0x27d6407807c93af)) (q (w 0x34616c125065d 0x244fa82b3045a 0x74603e81d116fa 0x12a4204811f00bd) (w 0xd1434e49f5894e 0x2fc42b487de98af 0x351e015807d1b16 0x341138ca50c1d)))) (q (q (q (w 0x351c1598d430a22 0x1f40158a75024a 0x350e0158d429ac7 0x35746e5caab1231) (w 0x1444594800c9b9b 0x29d40928d471a86 0x350e6b1807d0056 0xacc6b1ce0513e9)) (q (w 0x37a66e086a49bcf 0x1fa43d489ad1726 0x141c6a44df18fde 0xc9c113800d1a93) (w 0x34f46f88d770662 0xd1427382b3071e 0x350c6f38bf11872 0x1f401581d11a8e))) (q (q (w 0x246414d8bd69a7b 0x249c52b856b1222 0x379c2738d3d033a 0x351c159802b071e) (w 0x7442c78d4300fa 0xacc0158d628ad7 0x373269ec07d1a8e 0x141c41d83671426)) (q (w 0x372c31a483b8662 0xcc4008883b1bf6 0xc341c7834100be 0x12b408f8c390566) (w 0x141c546483b97e2 0x6740da81a11ae2 0xe3c1de883b064e 0x15ac0e88d470566)))))) (q (q (q (q (q (w 0xac69e8bf11872 0x2aac49441b580fa 0x162c0da41d1923a 0x315c03e41b58ad6) (w 0x20bc6cb41b5836a 0x15ae28982b5024e 0x16ba41dc2b31c05 0x1f7a191c4ad0646)) (q (w 0xacc5a54a13856a 0x2274251883a951b 0x6d44eb880f1557 0x203e2c381b580fa) (w 0xca42c082b51be5 0x15a44034b4b8946 0x2a340da8b4b100f 0x21025a5c80f00fa))) (q (q (w 0xe3c5a58b6b0ad6 0x2106407807d151a 0x36725a5c6710d3d 0x1d41128a0d0d66) (w 0x21042178b6f00e6 0xac03e8a8d1696 0x15246f94841836a 0xac52f85690646)) (q (w 0x155a69ec07d1556 0x5c3f185c11852 0xcc41c78d3d0ad6 0x1f4555880f1082) (w 0x15ae4eb81b516aa 0x316a403cbf1100d 0x1e943d689ad1372 0x37c43438def1ac2)))) (q (q (q (w 0x15e46b7858d1aa2 0x3421f84430a0e 0x67419382270342 0xe3c2c388070566) (w 0x6865f88c3909ce 0x1f842c38d39002d 0x32403c7db0fc6 0x144440382b314a6)) (q (w 0x15a461c81a116d6 0x338a0d0c38f17e2 0x6846c589f50566 0x6d4015807d1696) (w 0x16dc62741a18ad6 0x1f8c2c380171aee 0x2fc42b4838f0fb6 0x236429788b2900f))) (q (q (w 0x272c6bb81009083 0x1a943fe87fb0f52 0xe3c40781d11b82 0x15ac198858109ce) (w 0x35aa080c1b50342 0x7462c0820104a6 0x267c6ae8c4f1aed 0xc341c783bd0b1a)) (q (w 0x198c5948d6f0662 0x14440068b2903a2 0x6d440385810202 0x12b41908c390662) (w 0x684015856b17e2 0x6d403e8b7f00fa 0x22d2015c02b1b9e 0x1f66f788db18e6))))) (q (q (q (q (w 0x30e46608ddd001d 0x80c1b7410188c6 0x6d668982588343 0x9620e8c44317c5) (w 0x744007821d0512 0x17c6898015036e 0x47c1dd83970b16 0xe0c23184ad1872)) (q (w 0x7e412c41d18056 0x8746be41f9843a 0x802101c3410403 0x8a4283800f0342) (w 0x31542ab41a1851e 0xc9a2b5c919123e 0x874403c2011b72 0xe5c02f41a18342))) (q (q (w 0x47c6a4800f0342 0xc8469f41a1871e 0x7441c384630342 0x40423184ad1872) (w 0x6860158383070e 0x6860d083450d3a 0x246448f85b50ad5 0xdcc146800e83a3)) (q (w 0x30e46578dd50a0e 0x12b400988710282 0xac0d0838308c6 0x32bc1028d928ad7) (w 0x15ac00988710282 0x118c25681a11872 0x3a102c02b0706 0x118c1c18c391b8e)))) (q (q (q (w 0x81428883bb0056 0x203e56d88ae8ad7 0x8142b584630c1d 0xac1c383830202) (w 0x2eec0d588ca840b 0x32bc34e456b91da 0x68410284ad1872 0xac1c184630026)) (q (w 0xac1c18463094e 0x21c2102c5870343 0xa341b9460f96ea 0x344c100805e93af) (w 0xa641c789608403 0x27d61c38d6f0cde 0x294e193826f06dd 0x35dc48d8ad51241))) (q (q (w 0x1e944af89ad0fe2 0x19d452983310aae 0x139c1c789f50cce 0x2cb437749f59ade) (w 0x2cb64948b9312be 0x2cb4333867514a5 0x257c3f88d770662 0xe3c4fa89291726)) (q (w 0x6845b58205070e 0x141c00783870202 0xac23183831872 0x236c29788b493eb) (w 0xe3c50a8de8965b 0x541c78cab1ada 0x79a1c0c3870702 0xab417d82e10b02))))))) (q (q (q (q (q (q (w 0x110c2c680150702 0x240a1c0c4e7001e 0x130446a4a158982 0x6846c483809697) (w 0x30e410283870202 0x27d4015838308c6 0x6dc1cb82008703 0x3c2c689f5802a)) (q (w 0x30e40d083810a22 0xe0c23184ad023e 0x142c00743818056 0x110c3194b938a0e) (w 0x35442c08d689777 0x2e4c2c68bf1871e 0x50433c85469853 0xeec25688710c1e))) (q (q (w 0x146c1c184630026 0x684614807b00ee 0xac1c183870202 0x1ac2307c381040a) (w 0x19e62c683731936 0x21c465780590282 0xe043078a750a26 0x4040d084630026)) (q (w 0x8140158383070e 0x8161808da28283 0x6845aa8141094d 0xae01584630706) (w 0x3f435241419306 0x144c27384b1124e 0x32fc6ee85e9001e 0xac24c838f125a)))) (q (q (q (w 0xcaa07ec141070e 0x1f1c6af41419a26 0x686258838f124a 0x29321c0c02b01fa) (w 0xe3c6d68b590cce 0xe044a6849b0962 0xd1c4b643818056 0xe0407e8dbc8707)) (q (w 0x332c00740fd8056 0x3f21c0c5110a26 0x367c3fd460f8b0e 0x37742c08d731bd2) (w 0xe3c4c183871726 0xac24c84e70962 0x2fc21c3c60f01fa 0x1646da82311972))) (q (q (w 0x139400a858d0b02 0xe1c6fa83991436 0x183c07e802b082a 0x12663388a48870f) (w 0x19e21c3c0fd070e 0x139402c814b02a2 0x2dac307802b082a 0x3f424c838701fa)) (q (w 0x6dc14981b481fb 0x6d66898225151a 0x6820dbc53b06e5 0x18f4269805f1b76) (w 0x297c1cc846301fa 0x68601584151436 0x4a609481690a89 0x4c1de83bb0342))))) (q (q (q (q (w 0x18f42698a5f095e 0x10541cc846301fa 0x27d400743878056 0x17c6dd84dd088a) (w 0x18f425784d3024a 0x286c52f83af01fa 0x161c1cc84630776 0xac20a83870b1a)) (q (w 0x12bc2698128870f 0xeec52f80fd0c7a 0xe642318013077a 0x4a61c3802b082a) (w 0x3f40948b6b0c79 0xac20a839908c6 0xe1e36888ca8253 0x12c41c7858b0f8e))) (q (q (w 0xa140fc460f8056 0x163c26e8445001e 0xd1c6dd81250c1e 0x25341dd8a1b075e) (w 0x118c07e8129095e 0x297c01584150732 0x12c41c78dac83f3 0x3f4359802b03f2)) (q (w 0x2542094c1290932 0x15f46eb41f98afa 0x7e20d0c1290342 0xe3c52f8a1b1b76) (w 0x253409484150962 0x15f46c9802b0342 0x12ba015c1290b0a 0x686231800f024a)))) (q (q (q (w 0x160407e86b30055 0x2acc48c402b8252 0x17455340fd9222 0xa161f2800e83f3) (w 0xa0e373872d0505 0x15521ccc4cf1b61 0xab466e43af8c26 0xf96336832e8777)) (q (w 0x1116231846500e1 0x15562a183c10a81 0x1633380050651 0x8861a0819d0441) (w 0x12307c3990aa9 0x1392002c66716b2 0x12bc1cc81510816 0x49c2178b590652))) (q (q (w 0x1b4617582e08cf3 0x129c08f83df00bd 0xd3a396c4630952 0xfac1c685a90882) (w 0x2a423e3c463069f 0x14444b54871856a 0x19b42d2832c925b 0xca24a8cb6f0956)) (q (w 0x5024b5c4ad0cda 0x25ae689896b0b4a 0xc5a4b6cd1313e5 0x209a4fac337053a) (w 0x7746db4a1b8336 0x2aca0eec8271436 0x108c21587cd070a 0x286e0d78a628847)))))) (q (q (q (q (q (w 0x272c5318ad71529 0xa8441f4a4993da 0xd8e0c5836294bf 0x4fc2138bdb194d) (w 0x2a544bb84010482 0x1ea45778a6310da 0x1fec3de89cb0ffa 0x172c2ab413f8d4a)) (q (w 0x2b840944241872a 0xcf404f4129871e 0x10061f1841a813f 0x29d601980310ac9) (w 0x174c1f184cf0835 0x2a56112805e9523 0x2a9e02f81890c1d 0x117c55385d517c5))) (q (q (w 0x2b86304856295af 0xac54841c38386 0x47c54a4a918ba6 0x1aa254ac329064e) (w 0x2fe25edca0917a6 0x155a5f8ca951302 0x1db4227839507fe 0x149429081590dce)) (q (w 0x116c26a841a87ff 0x98a3b6c5d107c6 0x47c4b542638016 0x172c514824092d7) (w 0x30c42e68a2897f3 0x24cc22781789853 0x181c1d0856082f3 0x251c3b9817898ab)))) (q (q (q (w 0x12c46d441798096 0x61419b81ab0aaa 0x184c0da8d9b11da 0x2b5c55385e90c22) (w 0x2494465845f1522 0xad433c4c5b89ce 0x2a341f18d128cf3 0x316c6d74cab913a)) (q (w 0xa345c98a1298b7 0x196c56b8aab152a 0x2a4468986a50bd2 0x27c6384a1388be) (w 0x1bcc4e583870542 0x1ff43fd87a9127e 0x2a4644d886b106a 0x1aa450981ab11d9))) (q (q (w 0x30c41208a908357 0x232c0d587fd0f52 0x149a0d5cc5b124a 0x113e499844f02b2) (w 0x12c4a386090ee6 0x1ff42638a090d4a 0x2ea2263c79f0fde 0x28f23b9c5510566)) (q (w 0x109449f86a902c6 0x70c3a5813108ea 0x131c3bc8a21070a 0x241c2608bf91852) (w 0x20d431c8c5b0356 0x2444465889b10d6 0x132c0d341ab924a 0x21b41208a6d0726))))) (q (q (q (q (w 0x1ecc4f689cb1806 0x32120d3c5b917ba 0x3f430089b10856 0x226c43587b30ff6) (w 0xc3452489191222 0x24444658919034e 0x69e41a886b1136 0x69c47682fd15cd)) (q (w 0x249448c85b91196 0x1a941db80fc834f 0x17f444d8835027e 0x4fe0d389111232) (w 0x69e24589250356 0x134451781b511d9 0x1db44dd869d129a 0x36ba0d5c1a70056))) (q (q (w 0x69c1a2869d09a2 0x25341498a40836b 0x71446e83450d3a 0x69c46581b50d9a) (w 0x15ac48881ab1232 0x5244a841a78356 0x52608f83990c1e 0x251c1c281c31265)) (q (w 0x2a6c5fc8c290fde 0x52448384f509ee 0x226c435883509ce 0x25aa0a4c12f0b66) (w 0x282422741ab8732 0x26b43d0876f0386 0x1fa43f98947070a 0x13045fc8c290fde)))) (q (q (q (w 0x20d40d589071536 0x4bc2d9889b10d6 0x244446589250292 0x18e42ea8b710ba6) (w 0x2494245813f034e 0x6ae19b8cf08293 0x6245588483116e 0x29c47688cb0732)) (q (w 0x69c2d985d516e2 0x4fc0a488ed124a 0x12a209fc48b124a 0x15ac666811f0cca) (w 0x25344f585d109ce 0x52609f81a70bba 0x1a943fe87a915cd 0x174448c85fd0292))) (q (q (w 0x232c0d385b3027e 0x12746dd413f9222 0x47c25741498cd2 0x6d626087e0834f) (w 0x32da17ec3e31139 0x88c12c444f8606 0x2bfc47242238366 0x542a78d22893b)) (q (w 0x21c411187de898f 0x24bc17a44f5844a 0x162c09f44f789c2 0x15ae15f846c827f) (w 0x1aa300cd131529 0x20c295406b855e 0xa74472460f810e 0xf8c2e88d268edb))))))))) (q (q (q (q (q (q (q (q (w 0x21b668983728edf 0x1a72438c00f14dd 0x3452497c5dd0696 0x370a49fc5330316) (w 0x30e41918ddd069a 0x9c3b7869d095a 0x293433286630ba2 0x1dbe3a082d88647)) (q (w 0x12ae2538ad30955 0x249a4b5c2b30659 0x8a4194413f827e 0x116429e4229868a) (w 0x1f9c10349b1899e 0x12c3ca84cc9427 0x1e560f68904899b 0x1002520c13f1ae9))) (q (q (w 0x1f243204a4988b2 0x27b44c387cb0ac2 0x1f262f985590f4a 0x199408f8b771989) (w 0x142c69a8a8894db 0x120c51a85550a0e 0xc0c02084d10316 0x1a7c2008d08946b)) (q (w 0x29fc11288ec8803 0x2b7421b879d0b5a 0xf14223843108c2 0x13544a687b70736) (w 0x247c2f989070962 0x1f1c3ef44619a8a 0x35042b4889d0cc6 0x16b660088ec8ad3)))) (q (q (q (w 0xe6c1e284310ad2 0x247c2f984610f6e 0xd3a230cd451222 0xa3c0a484f50a9e) (w 0x10040a4c345129a 0xf0460088ed068a 0x17cc020802b08c2 0x28d46a28911123e)) (q (w 0x100609f858f1482 0x28840af87fd0d55 0x2743878131022a 0x6c436a86c701a6) (w 0xa6c60089ed0ab2 0x25a44fb409d872a 0x2743c187b308f2 0x25b405788dd136e))) (q (q (w 0xe84476811f19b6 0x61c3db8c01073e 0x175c49e812f09ae 0x122c6a284010b66) (w 0x163c5208a35120e 0x17cc44d886b106a 0x456488813f123e 0x100613a819b03d1)) (q (w 0x9f43d48b25040d 0x1b3413d87fd037a 0xdba230c5b51bd2 0x118227ac94d051e) (w 0x247c08a89191b5e 0x1041818a351222 0x456520813f0b1e 0x2292230c3e31a4d))))) (q (q (q (q (w 0x75c46e46ab8ece 0x1fec273893b0952 0x2fc44768a7f1802 0x1f1c66087051b36) (w 0x2e3c33186650cce 0x17cc2c7802b1492 0x1344488813f123e 0x139c2d641d79482)) (q (w 0x2e3c1a68aa714da 0x17642eb84d10be6 0x247c52081d7127a 0x30020ebc911027e) (w 0x5242d6c8ed1a8a 0x247c2f98a410b1e 0x75c0158911027e 0x118623085688293))) (q (q (w 0x15a62ac86d50aad 0x29040a484610b59 0x244409f891f0be6 0x1e0a0a4c02b03ae) (w 0x23744db8adb013a 0x47c4a889f309ce 0x226c43588350916 0x27605c812f0b66)) (q (w 0x1dd4320851f14e1 0x300453f89930f96 0x17cc04e88ed053a 0x176426b804d0b66) (w 0x75c4838149127a 0x247c08a88b71482 0x29c2026c911027e 0x3074397409d8ef2)))) (q (q (q (w 0x1ea43bc84e10502 0x2d3413d87fd04be 0x226c41a8daf0d9a 0x3ba0a4c9070b6a) (w 0x156407e82b908e6 0x1ea438183850de6 0x329c12e86aa81df 0x25f432186410d4e)) (q (w 0x1efc3e687fd19c2 0x5dc4db839501de 0x122c27384230aaa 0x16d448885f310d6) (w 0x4fc48f804d1232 0x45445b80b909a2 0x1dac39840ef9482 0x1904140841f194e))) (q (q (w 0x1ef43e784e119c2 0x1fec3ff825f0f52 0x2d3413d83950ffa 0x122c07781d10d9a) (w 0x24442f9858f03d6 0x247c02689190b6a 0x13448c8149027e 0x454488891f116e)) (q (w 0x13609f858f03d6 0x2d436a40ef924e 0x4561af847881fb 0x41209fc1c70ac5) (w 0x97c32141058782 0x25943e785f70ac6 0x71e28986b48293 0x4062a783eb0201)))))) (q (q (q (q (q (w 0x150a0e8c77300e5 0x285448d41d78312 0xab468c8d0284bb 0x9e5b8802684bf) (w 0xa06151833719e5 0x19e215cc40b095d 0xf06038835f88ca 0x108e02d84190955)) (q (w 0x118647787d511bd 0xdb2239caa10d0d 0x1acc077451f851e 0x15561f487ec81df) (w 0x4261cc8109094d 0x163e03c80770c61 0xfba2d6ca711151 0x13045224641887a))) (q (q (w 0x3f605d80fc8c87 0xb7233cc29d0bc1 0x71a16ec0cf05e2 0x161c07741c78b1e) (w 0x1aae6b388f08d4f 0xf8c26781090955 0x2472084c05b00ba 0x3592366cdc10bd6)) (q (w 0x3bc15b87038d4e 0x6141258376856f 0x367442880570b56 0x1c1414383748e0b) (w 0x24a431a87c88e0b 0x3bc17d82b68e5f 0x9601288ba856f 0x262a140c5c10501)))) (q (q (q (w 0x179a398c1af0172 0x29c445c476b8832 0x24842f989288f93 0x1f7e240899e8fab) (w 0x23823f6cc9d1af5 0x214654088cf0502 0x1f1c2a284530e09 0x1a3445a85b30316)) (q (w 0x1bcc39e87ef14ca 0x26c455388c90cc2 0x7dc46745458902 0x1c1614e81ed0b82) (w 0x1f1e4fd87e90d19 0x4a42a2489d9ade 0x1c14377889d12be 0x1c0c3558337053a))) (q (q (w 0xadc33186a705f6 0x140c373412981de 0x311c5e986dd0d5a 0x1e940e18c55066a) (w 0x264c3d987fb0e7a 0x1f5414e8a7f0cc2 0x248446689290c6a 0x23bc41c886f113e)) (q (w 0x12a454b82e28a8b 0x12044d88aa700b2 0x2276333866505f6 0x2a9c11a81290a89) (w 0x227425884811362 0x3bc3538703056e 0xade53f876e8253 0x236c17681c506aa))))) (q (q (q (q (w 0x1aac38289231192 0x26c455382350a8a 0x1c0c07786a70902 0x1aaa094c129162e) (w 0x1634094470390a2 0x2c82094c6b301de 0xbcc45447058de6 0x1634316476f85da)) (q (w 0x4a447386a701de 0x4a63598129122a 0x1e9457385b30931 0x23ac464829d1326) (w 0x1a9e09480ef0b0e 0x2394428cd4d1605 0x18e40538de1117e 0x229614e8bb4913b))) (q (q (w 0x227447888cf123a 0x2226338888892a3 0x29c473495192a2 0x3bc4a886a6942b) (w 0x1a9e077858d0252 0x25bc2098c650955 0x2b0c2688c0d1376 0x1a9c2688b5512a3)) (q (w 0x3be07781290ce2 0x632094c6711499 0x1acc07746a7890e 0x13444a8869681df) (w 0x356c176883692a3 0x21bc44f88df119a 0x24a46e88b171072 0x2ba453388aa946b)))) (q (q (q (w 0x197a520cb17014e 0x52c1bb4a498822 0x3bc33e415182a2 0x292620c8a4894db) (w 0x546524815109c9 0xc14272c3071481 0x3bc4d48a6d05d6 0x1e740bc4a6d8962)) (q (w 0x29c45cd8777025e 0x22ac47485e90c12 0x2fe45a68aa50052 0x13c4614874b090e) (w 0x23bc42988e5117e 0x29c40e888311e2 0x198c0fc84b10c72 0x1a0c0a88295142a))) (q (q (w 0xc1417d84e48053 0x12c4077802905d6 0x276c053402994da 0x2dd41498b9a82f3) (w 0x1a9447485e906ea 0x220c278874b169a 0x198c31c8179103a 0x139614e8c7e82f3)) (q (w 0x2d240bc88f11176 0x23bc6d587c882f3 0x19f4341848702f2 0xbcc14a88cc82f3) (w 0x32436a8ad914ba 0x1dd4399881b150e 0x2e453f89930f06 0x21bc44f88b90986))))))) (q (q (q (q (q (q (w 0xa742438b490982 0x199425481791bb2 0x3bc34180290cfa 0x5e617788368053) (w 0x29f462287fb1539 0x28546ac829d052a 0x239c48989151bb6 0x3b2014c0ef0052)) (q (w 0x32401e871302fa 0x1b5414a8211128e 0xb2c46181a50362 0x323c05c8b3d14ca) (w 0x132c2648487115e 0x1fbc3ba8733093a 0x1bcc4c987010f06 0x242c3b6833714fe))) (q (q (w 0x209442d888b11ca 0x3bc34180291212 0x28d42608a408053 0x1fe41aa87d082fb) (w 0x242c46188d51a02 0x28540be890911ca 0xbac18282fb060e 0x21841e640298052)) (q (w 0x1a040bec6650c7a 0x1fba24ec4870082 0x22d46c28c2b1646 0x130435581ed09e2) (w 0xa743214713893a 0x1c4c49185c10fa3 0xa46b280ef0d56 0x24a46ad8c008e27)))) (q (q (q (w 0x23bc50ac7d513b7 0x239a389c0290e26 0x244c48785c10fa2 0x3592389c7130052) (w 0x1e5448547d1860a 0x1c4c3cac9091202 0x1acc01487d10052 0xf0a389cb090053)) (q (w 0x23223e8c39b088e 0x1984381873d0ff2 0xbac1828b1716d6 0x1c4c07784810d06) (w 0xbec65a47038052 0xa40778703146b 0xbec1828a808e07 0x12045b58683122a))) (q (q (w 0xc1c3414a4181de 0x2902536c48514bb 0x1c0e01487130e06 0x1c0c4738b6b0d55) (w 0xcca381c0290e26 0x11842a288cd0e66 0x1a0c17582fb060a 0x2dac4778b090902)) (q (w 0x1c0c489802901de 0x377412485ae8053 0xcce2788bd68493 0x23a2230c93b11a9) (w 0xbbc4aa43338666 0x27f453847038172 0x22324aacaff0e27 0x3064163488d8736))))) (q (q (q (q (w 0x29be09480289483 0x13544dd830509e9 0x1acc53780290fda 0xc1c1828cd889eb) (w 0x104c2558079075a 0x2cdc2f1896f082e 0x1a6c12b846314de 0x3bc59a867d16aa)) (q (w 0x26a427a80290ce2 0xeb6014867101de 0xcce473833311c9 0x2aa2255ccfd11ad) (w 0x234447484f10bea 0x13d647288eb1156 0x17d645a8d5517a9 0xa601488890759))) (q (q (w 0x158a1d6c4f11699 0x16d42b441cb8396 0x1fb648f889b10d6 0x28fa09fc5f7027d) (w 0x33467b4a3f8606 0x22dc2b2856108f6 0xa5435d8a3f073e 0x6c446589470dba)) (q (w 0x20d40d281a9035e 0x3364cd889b10d6 0x13844a683231231 0x130c5e941a9846a) (w 0x27c4352860907fe 0x6a435989271b5e 0x266c4dc895f1782 0x1ecc3fd86f50dde)))) (q (q (q (w 0x247c53f87830f3a 0xa7444d886b106a 0x130e4838bb7124a 0x2d94537c6b3124d) (w 0x4fc35d4a818ff6 0x4fe4a386dd1266 0x334a548c25719a9 0x1ec1f3416982d2)) (q (w 0x26ce33489b287cf 0x2f8a54ac54d1591 0x157c3664a978bba 0x74631381d08d9b) (w 0x1eaa1b0c29d06c1 0x1a5412647ab8966 0x15e0078056849b 0x8f2110c2b30441))) (q (q (w 0x214141423d8cd6 0x1a5629a893e8507 0x2f421c8c3a10721 0xa2c114493f8fce) (w 0xff637883fc8453 0x20ca19fc2ef067d 0x7466848339392 0x27765d989dc953b)) (q (w 0xb6c06a80d31a6d 0x1b3631c86cc85b7 0x2dfa4f2c2a113c9 0xad411e424d849a) (w 0x1c0e14d8702847b 0x29ba49fc93f0371 0x17146334a6f9896 0x266c53789328b8b)))))) (q (q (q (q (q (w 0x226c3c187fb1502 0x2fac602499b90d6 0x29be5e085c5128e 0x36bc540c5f31801) (w 0x29bc4cd4aab924e 0x1dd42618a7f0f66 0x226c41a89fb0f4a 0x15a2261c9071222)) (q (w 0x18242e7893301a2 0x12c35687c30bfa 0x20d40d48bd3128e 0x1a1448f886b1136) (w 0x6a622d8a008097 0x130e01484c311d9 0x60e24181830a81 0x8440bb803d01d9))) (q (q (w 0x33414a85430192 0x12c426582eb034a 0xb1c16588cb072a 0x2e45328a8714e2) (w 0x1dd41b1845f116e 0x25944c986ff0e66 0xf653e87830dde 0xcdc01e86b31ae9)) (q (w 0xf614e8911124a 0x16cc34e83690cbd 0xf3c22f85990a86 0x246425387bf0bfa) (w 0xc8c33286f3124e 0x3362688a4d0d66 0x3384076c7c10ddd 0x244435989190d9a)))) (q (q (q (w 0xe5426645cf923e 0x24f45438a71025e 0x26ec649869d116e 0x129c1e785cf0212) (w 0x247c2e289510cca 0x27ec3d28775019a 0x122c01e868509a2 0x244444d883501de)) (q (w 0x147401488ed053a 0xdac32f40298986 0x3361cf8a30807b 0x31ca077c4870cf5) (w 0x2662084c52f13c6 0x10d428d817302da 0x4be24380410b1a 0x3792261c6710e19))) (q (q (w 0x1f642448cc905f6 0x139c28885131652 0x37440bc88de899b 0x227c43789291172) (w 0x5e614e8bb71072 0x242446a83370a5d 0x22ea0bcc179115e 0x124c46645cf94e2)) (q (w 0x2b6463182f30a36 0x161c06486d51352 0x1dd440d8dc5180e 0x19844c987830e7a) (w 0x227c43788b914fe 0x1b52249c29d176e 0x2a1c53880c90996 0x1cf43ba84790596))))) (q (q (q (q (w 0xcdc33089930f06 0x22bc48480b914fe 0x139c249885b1116 0x139c2668179053a) (w 0x121c40a41798252 0x5e60bc8493860e 0xbec23c8299179d 0x1dd44688a1d1326)) (q (w 0x22aa266ca7118e6 0x5e46ec84cd0926 0x230a0bcc12909ce 0x2b6c53288d51132) (w 0x3145db88af10e2 0x19843c1873d08f2 0x182614e833714fa 0x237c23c82fb167d))) (q (q (w 0x1b0453e84890f06 0xa7430488b90d62 0x12b42968cae8c13 0x2a440dd840d1366) (w 0xdcc18289bb0696 0x19c4358827306ea 0x1ac2296c4991112 0x30345d2852d0c62)) (q (w 0x139c30486711112 0x2f0a304c5130a22 0x1c361838bb701fe 0x1fa43138b611205) (w 0x21c419b89930d62 0xa7438689051212 0x1f0e4fd8ab68e1b 0x1c344a8c6711785)))) (q (q (q (w 0x14442898609060e 0x24c4538470d82f2 0x23bc6ec85b71263 0x30340c6499991d2) (w 0x22ac4cc86710a5a 0x33ea296c6b10c4e 0x23944778dd90b6e 0xdd40bb895111d2)) (q (w 0x9cc313852d060e 0x1c344758cdf0d62 0x144c288817909ce 0x2414540890a8a5b) (w 0x210a386ca15176e 0xefa4a8c2fb1476 0x25442fa86cd1802 0x19c44448a7d0f06))) (q (q (w 0x29a386c29d0e1a 0x3143864951825e 0xa7453e878308f2 0x37d40bc84e712a2) (w 0x3764266470d8a5a 0x13d451d889c899b 0x22ac26686711112 0x23ba266c8eb11e2)) (q (w 0x2c5c19944f58d56 0x133427a88890986 0x5e4273870d11e2 0x23120bcc0290a5a) (w 0x182414e8bb516a2 0x2434594890f11ce 0x144c44286b10c4e 0x2aa448743338a22)))))))) (q (q (q (q (q (q (q (w 0x130e4448129121a 0x130c6ed89dd1225 0x1fec3f789b9180e 0x29fc37986f50f3a) (w 0x239c14e8333122a 0x5e442f89011052 0x337a0bcc02909ce 0x146a199c8e9144e)) (q (w 0xc1414a8b8316ba 0x161c22f8a368987 0x2ac401e8814899b 0x12c42d9848108be) (w 0x264c3f48aff1922 0x316201ec587053a 0x117c00c852d8086 0x2f6c49146098902))) (q (q (w 0x17044338831112e 0x27c64882f50992 0x29f43f487fb15fe 0x139c01e829d1326) (w 0x161c304403d8a12 0x17142a2470d8926 0x374417d86830b1a 0x1c3449087d50d5a)) (q (w 0x29f43d287fb0902 0x139c01e89291326 0xa40bc85090a0e 0x1204558403d853a) (w 0x151c1b3867e8a8b 0x1a6c4dd84130902 0x227633884d116aa 0x359a01ec179007a)))) (q (q (q (w 0x23c444e88ef0e1a 0x5e42848507007a 0x17e45e9403d8052 0x27c2e486a9080a) (w 0x243c6488c010d16 0x1fec447882910be 0xa744c987e914fe 0x1c344738337122a)) (q (w 0x101444e8912880b 0x142428384e7007a 0x2d1201ec02902f2 0x2edc4924179860a) (w 0x1fb45138918880b 0x11e4537893301a2 0x1bdc3d283a1180e 0x1bd44c98a311372))) (q (q (w 0x2444435889b106a 0x2a4c594891f04b6 0x241a2e4c29d09ce 0x2f040254405880a) (w 0x12e60383a10c72 0x10140258aab123d 0x1fec4dc87a50262 0x1bd44c98a310f06)) (q (w 0x139c2e4892714fe 0x23b414e89110052 0x2f4a025c03d120e 0x1324265821518aa) (w 0x1ab448c868d0b36 0x197c2f486130b66 0x20d4146845f1686 0x1fec3d9886b1136))))) (q (q (q (q (w 0x247a202c33714fe 0x139c49284051502 0x249c28585071b36 0x1a4c5ad44058a12) (w 0xa3422f865f13d6 0x142c2838d9b149a 0x338454c83d68b93 0xe540df80b28d27)) (q (w 0xba41c388cb018a 0x24645c7866714ae 0xd543b388dd0d26 0x1ab40de839f1866) (w 0x27dc4fc85c518aa 0x10142e4891f0be6 0x1fec3df87ef0f4a 0x1bcc4c986610f66))) (q (q (w 0x20d4273848b14fe 0xa74488886b1136 0x12c2848927009a 0xa6014803d11da) (w 0x27da025c2b101bd 0x2c5a026c78712ca 0x2342059c2991742 0x33c42e43879352)) (q (w 0x22ec1df81c505e2 0x148a1dfc8e1119e 0x10161e38177088e 0x392284c2a30df1) (w 0x360c46f4485890a 0x172614d8a448a47 0x69c01346938982 0xafc2ac41a787d2)))) (q (q (q (w 0x1e1e2a787988df3 0xd6c3cf87a507fd 0xe4414d86f31326 0x1dca1ffc9f109e2) (w 0xba23f6c6a50bd2 0x20a615682e3150a 0x135c68889eb0d31 0x1daa42ecccd09aa)) (q (w 0xfac2d8489d83f2 0x189c11581d10a9e 0x25461f581a083a3 0x20ec03b85130782) (w 0x49c41743c1824a 0x19da0e8c1d1056a 0x266665e81d10782 0x266e4f6877714dd))) (q (q (w 0x1b8449980d10d85 0x301c09881c3037e 0xe142e28c4714de 0xe843d487791442) (w 0x2b8c27887b7073e 0x277628986b281a3 0x22d4594892d0fb2 0x280614d88e093c7)) (q (w 0x8c250ac39f0ac1 0xeec1744a3796b2 0x3c5448cc90777 0x127c1954a4d8c5e) (w 0x37746da863c94df 0x118c1f58af5069e 0x30e45cb851a869f 0x179c3b5841715f2)))))) (q (q (q (q (q (w 0xd3e1f58463069e 0xf060e883c10019 0x11a415382a50f25 0x2d323c9c7790de6) (w 0x31cc46c47858f0a 0xbec2cf4a819166 0x2aae2db8692950b 0x37a24a7c94f08d5)) (q (w 0x1fbc3438d8f09e2 0x11ac3ba8779135a 0x13440d4ab78982 0x27642cf80c5037a) (w 0xcfa026c92905f6 0xa6c56d87830e6a 0x1634097849c867f 0xc1c06888cd1587))) (q (q (w 0x134291833f1172 0x227c43789210faa 0x244c41c89291ab6 0x1363ca8029061a) (w 0x27c40ac826d04cd 0x1a2c4508525154a 0x272c3cf87fd1392 0x4c43c18a210eee)) (q (w 0x29c2068c4c109e2 0x2b9445d8331155a 0x27640358d4f01b2 0x13cc19d813e81b3) (w 0x11e460384250d1e 0x261c50e89b90fe2 0x2b9c3d287ad12be 0xe7c1d080d9119e)))) (q (q (q (w 0x228c49185c1159e 0x34448a883d10e6 0x180406281bd07e2 0xbec4ec859f0f0e) (w 0x1e5426082cf055a 0x1d2c1ff42679112 0x7b444b88671062 0x190a1ffc4c11b06)) (q (w 0x243c46b829b0b82 0x52437443ff87fe 0x1dec1ca833d0676 0x26dc5fa84ef09e6) (w 0x2e41778c7314e2 0xc1463b81499176 0x248c470829b0b82 0x355c41e88731146))) (q (q (w 0xc3413383ff122a 0x1e5402684c10052 0xfc406842679112 0xbec4ec8601018a) (w 0x22243ca83ff059e 0x1e9464484a687ff 0x233c0ee8ae70ed6 0x1741f1834f01b2)) (q (w 0x27642cf8601018a 0x1e54260802905f6 0x36649185c11112 0xc1414d8ac30291) (w 0x170406c8d5711c2 0x20f443988a31246 0x199433383ff122a 0x13426082670cc6))))) (q (q (q (q (w 0x2224014830d0f2a 0xc1c24380c081b3 0x2c63980350fb2 0x21c45448a4d0982) (w 0x277427383c1001e 0x1acc65e81d11332 0x306014888901b2 0x93206cc34506dd)) (q (w 0x19c458580d9060a 0x233c52788ba81b3 0x253412880d88293 0xa406ccb0b0932) (w 0x1ea437c41d18ce2 0x2adc26086870fde 0x35bc3ca804d0c86 0x932026c0c103a2))) (q (q (w 0x19c406c41d19a36 0xdd41a186a681b3 0x22e20eec67f06de 0x99e44f88df067e) (w 0x236466b89fd185d 0x31cc459434f8982 0x99c260834f1556 0xc1c03e8307141e)) (q (w 0x235a0eec30d03ba 0x268a1a7c9130d26 0x11d429281570742 0x301c538899708f2) (w 0x1fcc3bc8a210f42 0xcc4260868f0fde 0x77433380ff064e 0x35bc35984e7069e)))) (q (q (q (w 0x2d443c1880e83bb 0x22414d88c314fa 0x222c482890911aa 0x3640ee890110b6) (w 0x2a1412d827304ee 0x139c28886c10c62 0x13435981c70d62 0x136014830d0182)) (q (w 0x170423589fd1535 0x1e5448789131bb6 0x71e2c389a88183 0x1d742c484c30b4d) (w 0x71c3318b9b104e 0x16c02e85d305fa 0xbec2cf82e30c02 0x99a0eec029055a))) (q (q (w 0x99e41c8d5b0926 0x1de4379829b0b59 0xefa17ecaa50ffa 0xe7c52f434f9402) (w 0x1e7409d8bf90e22 0x261c4c9895f0e42 0x1ddc3bc89f1143e 0x1d2c05c87750ef6)) (q (w 0x20646078cd7117a 0xe44260887f109e 0x1fa41fe43bf85d6 0x1bcc43b88470eea) (w 0xefc14d8c731326 0x124c2c3834f0cfa 0xd3e26089d30c72 0xa6c53384931175))))))) (q (q (w 0x233c47081af05da 0x274c1a784f1077f 0xa418682670982 0xd3e02681dd0252) (w 0xb6462a835d0505 0xb660e18c3103e2 0x230c68081af05da 0x1d043d987a513a6)) (w 0xa6c53e89930e3a 0x216c485890911aa 0x7740948639069e 0x34f809a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,3763473600043745951748),(2,1103503969194827930),(3,10403119255),(4,1062978720179380399),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,136905372663977),(13,153941828894725),(15,188186834760201105790816354310),(17,136905372737720),(18,76772397923231494908084274),(19,8892389113699948421276),(20,15436832954),(21,129758010237125),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(30,136904634491066),(31,17716936713),(33,11275534473),(37,824257148703932567),(38,1121528264047460571),(39,136905573605529),(40,10940022933),(41,17114734827),(42,486421749064728617),(43,76776087785532470439821470),(47,13691617436),(52,311984466277931287501548421126),(53,101167352062115),(54,16712106153),(55,9187451440589232742536),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,76171182081783400881848414),(63,8781713157805590405283),(68,309519165776039700200842985478),(69,4685981958111276548134),(70,188026622582875),(71,13245014476742516326422),(72,208915598770267),(75,131949918642217),(78,28253585433),(79,25502392349),(80,1071986469458731210),(83,139653010489403),(84,12618410716013783662650),(89,136901681266739),(91,11363757330148186365977),(95,10201768082),(96,76776087785532471647191060),(97,10470228117),(101,1540284404982013977),(102,56631157612594),(104,67704531934417240845631510),(107,1333096278779002897),(108,139104932815035),(111,86871620378770),(112,100065759912082),(113,100066162573463),(114,65288783480752204265234568),(116,1715924790651093017),(118,2973746),(119,136905574121625),(122,188022998655046),(123,1616823056242884630),(124,119309428031637),(125,9187199208770443051144),(126,310768716663095302),(127,1148554810620690556),(128,1062978719441445059),(130,70427640560325262654472328),(132,1139544852452007961),(137,170428463505433),(138,58492968678424516077076338711212523524),(148,139104932995291),(151,9372067508911936446617),(152,188025011970070),(155,195721459277865),(157,1891580569482674205),(159,32702359267591966461027046038783956510260336836612),(160,112162736783514),(163,1414199006632304666),(164,76772988336154137770524722),(168,76171219011323439695200432),(172,210015244001311),(173,12618833985101403201556),(176,856739739850376759401481732117),(178,115463853326510728799469599),(180,119857573224594),(188,16711876777),(189,1297054836638056472),(190,5111773883283580258225736629551240),(191,1085479673000296607),(193,1013431976714297497),(198,1008894837821505688),(206,103366643736739),(207,103915862737067),(208,67103463590368790980288686),(211,596758131666383892810003243195),(212,1139543212446818480),(213,563009331008970777),(214,22951878678),(218,8265015132419829768285),(219,1013431426220523696),(220,11544076450),(221,11544101029),(223,1612349146650714147),(224,186925366124612),(225,1612358492499599401),(227,136905574195383),(228,1612349146650828835),(229,1612349146650828847),(230,10846928735012546469922),(231,14647174186978827886626),(232,9335174019113974988987),(235,1013431976714698909),(238,628948804481633306214187884727),(242,819750800968704162),(243,1035923583082487970),(244,1035927981531652258),(246,69827377897575),(251,7248166953),(252,138553499295917),(255,1387141674270343193),(256,8707782039930974535836),(257,1062952328142102692),(258,616560638564781914630992879762),(272,1017916331734106275),(273,71335294173751263377039523),(276,9335061410429848117417),(283,1342104578082299938),(286,76775645036653652596973747),(288,23891779661),(290,124523344187269095199424548),(292,8707921672961711882405),(294,1139547609754984616),(302,1135035763991068765),(303,9408924958364316131486),(304,3416099),(305,927837192025522216),(307,5152356036371848729901725526007866),(308,1720571878760570927),(317,4685981960860928294960),(320,563012079788154921),(321,33852800861986789043453958),(322,986399931912011934),(331,1080961229026328744),(347,2287662008308016234534),(348,8191349784655307579546),(363,572007736318287897),(364,2194800033666287329965700192498199467442068647256869076998),(365,51509674117993261889267651377434329092),(366,11437229051169969848345),(378,25502392365),(382,6715299459800008237148),(392,3137595),(399,102266125508775),(401,1139543212648267995),(402,71335294326897291684176051),(409,9408767321380295098426),(410,169328750395421),(412,1261038683667218440),(415,29319919374779631517433860),(423,628948804592313770656445194343),(431,1135029166586421395),(432,563009331009093652),(433,132506252460185),(445,188022797148227),(448,1148544913539555523),(449,1139513521807401114),(450,3449191),(451,9187577554572266651702),(453,126459072594119),(456,8523669583),(460,123709890977964),(465,562164749229097569010686127702842412154884),(470,1720444883825385569),(471,8892393622247847714991),(472,8707854107422429339785),(474,123159933067357),(475,3137895),(477,7158178974346079551542),(479,76775977109545236980285532),(484,1044953874094899336),(498,116011027480730),(499,932356736383549611),(505,8855491120847215517792),(512,126456052408487),(514,7139982644512676325432337246175324),(519,1103512766361591983),(528,981897980142665818),(529,71637046152936537535758494),(530,22817767443),(534,9335124487216131555484),(535,999920078253678739),(536,131956429430987),(538,1044957723593662600),(546,120410684539039),(549,138553499295962),(550,1085496718383702214),(551,1013413282063917209),(560,115460680734267066616119355),(568,1531283802864001044),(569,14020606462192798892090),(574,4685909882372679319577),(578,616562148430694262019672187016),(580,51681006379033),(585,16712081561),(587,6174572580),(588,139104932954331),(590,41875732781497504082066930256141688985),(592,13135162744458602962995),(597,12618608874397388030046),(603,12765583799854018551837),(607,1148549312122437783),(609,76775977109572728529871017),(610,285878490688016073626736040033316445072090396727754756),(611,8707921669112951423148),(614,1121528814205935791),(622,1144046262788374758),(624,23891632173),(626,6174498841),(634,9372081028504428011578),(635,8389484589),(636,188023401308239),(640,136905574113505),(642,2555821323262962247516906628186118),(644,69825297080375),(650,139653010940122),(652,1144037465621381295),(655,846777896626626720),(657,9298239977124264730678),(662,70126184012814281073819800),(663,51681073487897),(671,589329282504779927391449628818),(674,1121528813467697312),(681,3383351),(682,8781708649257691111597),(692,13134568184635327643654),(693,186921540542501),(711,1080995317913796767),(719,102816686727334),(726,1531323939065397302),(738,23891681325),(740,68726725247031),(743,1531363521484275804),(751,138554573168874),(752,508965588677738546),(762,103372529604027306975887472),(768,1058466322647048370),(772,75264524646615766617669784),(773,2271904730338006148787891343589382),(775,193520556802065),(790,131952670662715),(791,113261375971486),(794,138549740404773),(798,9298167941526634250437),(799,27717001295),(800,1076488967493869762),(801,68726725287986),(805,100616656699542),(816,3538994),(827,1135020367473262716),(828,508965588677738555),(841,68726725287991),(842,8302039244751007711393),(853,9372026955617991974970),(855,140203504943311),(859,140203907596463),(861,14351864145614343290884),(862,12987079853770187432016),(863,14499438098204019703812),(864,131405465313438),(865,14647012050793696116740),(866,14794586003383372529668),(867,14794631044877875544068),(868,1720444884227645487),(869,572025879401340998),(870,1144042955796766823),(871,11437553315291949621286),(872,100617260679225),(873,3547433),(874,2545817330752501710854),(877,3252489),(878,14315015698961427202052),(879,231455587180585),(880,14610163604140780027908),(881,14794640053176776130566),(882,15827531609519291531283),(883,14351918195407746891782),(884,1582216129875072045039775274549252),(885,14610172612439680614406),(886,119860459299015),(887,3473458),(888,186925366124549),(889,3448882),(890,3506226),(891,3514711),(893,6308642838),(894,1582161660512826952449269436645382),(897,34088887443481),(898,563009333223710770),(899,3547417),(900,3186971),(901,3219739),(902,1121528813803282638),(904,1585320401322893343),(905,25569230873),(908,3252519),(911,3449129),(912,3481897),(913,986391134678106259),(914,3186987),(915,3219755),(917,3514715),(918,8191345281054673428652),(919,42208100568240539720806670950244122727),(920,463909248217456665),(922,3416373),(923,3449141),(924,1135026961388634207),(926,3547445),(927,3383607),(929,1715923141249425482),(930,13245041498890372005926),(931,1013431976446263449),(932,3547447),(933,948300458099564533266037997572),(934,3383611),(935,1387141674337247251),(937,3547451),(938,9187518994583777738920),(939,856711333598889031927948083291),(940,8781695141208057569449),(941,1711436585126076507),(943,106663500726277),(944,3383643),(945,136905372737719),(946,3187019),(947,3219787),(949,1135039063399309484),(950,123157785346099),(951,100065759141929),(953,130857655820451),(955,3416405),(956,3449173),(958,2793522),(960,563012083009683524),(962,572015983461122070),(963,1099007516393103538),(964,3416411),(966,106663500726289),(967,136351656140851),(969,15533946489696734461956),(970,9372081028507381792864),(971,873800593164091450),(972,1099002568590778546),(976,3514721),(977,8523323606392395554974),(979,188022998556742),(980,3449189),(981,193520556793936),(984,1927017100693637863179502787624964),(986,1720444884228038750),(987,60480052510790),(988,2793753),(989,3383659),(990,3416427),(992,3481963),(993,7248240676),(994,7158066364011812626543),(995,563009333223718971),(996,1531362421972631644),(999,3481969),(1000,1044953873959755847),(1002,9372081028500267327591),(1003,495452587550982185),(1004,927837191354384408),(1005,1053948976305422442),(1006,1144020968852832382),(1007,136905574064311),(1008,1008912980031717472),(1009,1135013769598091388),(1010,873798394140835894),(1011,1400997),(1013,1053937981860438183),(1014,14094370921041806483550),(1018,188022998654998),(1019,3137905),(1020,1387177408666730537),(1026,76171182144862937689981130),(1027,71333560175304185296011432),(1028,8781690634857503539346),(1029,68727060791364),(1030,169328549060628),(1033,9187518994583777738888),(1034,136905372663992),(1035,188025011920918),(1037,12618716999269472804886),(1039,17114194091),(1041,1039908020416364322709259640882),(1044,75264118615558319829631126),(1045,127006143865001),(1047,1058448728716075162),(1049,7221379711216800997161923629940742),(1051,2089320940643924192246723965403140),(1053,129205166956698),(1055,2194800032385321308686015562851482927395126465505192361988),(1056,8633895965198249607228),(1057,8486331036854822174870),(1058,8560118009301034123417),(1060,563012079788163113),(1062,8781713157805590323373),(1064,572019282264465449),(1066,1071984270166769859),(1068,136905574195384),(1070,1139544862318354619),(1072,76171182081805395611500753),(1074,1720444882952609847),(1076,131957099831405),(1078,112162736832672),(1080,1008919577906888800),(1082,13355951675504417628234),(1084,134702389231670),(1086,8781690634858308944030),(1088,8781695141208057561246),(1090,1035941175671111782),(1092,139104932946139),(1094,1044953874764980293),(1096,127008827916394),(1098,103366643867818),(1100,100617059377302),(1102,1135039063399334109),(1106,62129588101161),(1173,9408884439711296594073),(1174,140203907571919),(1175,139104395952301),(1176,68726725247001),(1177,14462598659850004201478),(1178,1582191371073917402547305542893572),(1179,2089281327771555914135819929124868),(1180,68312389428000567644946627),(1181,1720444884026351671),(1182,139104127639708),(1183,130853629165733),(1184,1541626551262151142884897198227460),(1185,1062978719374139562),(1186,1612350796187099174),(1187,14499483139698522718212),(1188,8781708649255677542556),(1189,1139541013624758459),(1190,139103053766828),(1191,25703448596),(1192,71032583243129772234465454),(1193,1099007517198532786),(1194,68725651234841),(1195,76473376692741807541674138),(1196,51683221094468),(1197,136904701575352),(1198,11437260579666835947545),(1199,3481957),(1200,7248314418),(1201,127005875388585),(1202,3481959),(1203,123155503644693),(1204,255039224581488759049312927748),(1205,846779545692692634),(1206,112162736890010),(1207,139104597156043),(1208,1139531664621789354),(1209,2810167),(1210,563010433741979690),(1211,1630371791967707210),(1212,1085496718316355754),(1213,1121523314097201315),(1214,1630365194897940522),(1215,1071985917487964323),(1216,1139539910891815085),(1217,14832672962),(1218,136905574064281),(1219,3383655),(1220,569483248557709473859642834972),(1221,3800344561397405089812),(1222,1387177408666730532),(1223,1121530463808970968),(1224,124806852059286),(1225,3383346),(1226,2810137),(1227,2801671),(1229,15386354534256239312900),(1230,136901479940246),(1231,136905573990583),(1232,136904701313177),(1233,23575750731575332442406918),(1234,102816619479190),(1235,68726724984868),(1236,136905574121655),(1237,139104932921527),(1238,3383679),(1239,4612194984013112737833),(1240,1013431976647655629),(1241,1076480721626194084),(1242,22885007428),(1244,3514709),(1245,16980213949),(1246,9187564043772244574344),(1247,2089281327771039405301756061679620),(1248,1040438728588681385),(1249,8670969634171383210138),(1250,60480052191273),(1251,1607845547023458345),(1252,2785285),(1253,3416445),(1254,17114734823),(1255,1135028614817333420),(1256,210015244394575),(1257,136905574195369),(1258,136905574113449),(1259,132503769047200),(1260,102816686727318),(1261,9372081019704174297147),(1262,17114554527),(1263,139100771770522),(1264,195721459277860),(1265,1148538311704182808),(1266,238046012424211),(1267,136905574195416),(1268,38387453335714659312222246),(1269,139104396091548),(1270,3416421),(1271,208915598811195),(1272,210015244525630),(1273,103366643867802),(1274,1414199006632304682),(1275,1612358493171146790),(1276,1612358493171146822),(1277,3383355),(1278,3121493),(1279,1715904447135498260),(1281,6308806711),(1282,4612100382582213328932),(1283,51681744609335),(1284,1720444883556876367),(1285,208915598811228),(1286,8781713157803040268458),(1287,5),(1288,1558298803558899738),(1289,6789194546679119134856),(1290,196819964190787),(1291,134702523932822),(1292,193137688850243785514731831302),(1293,195721459228713),(1294,3383639),(1295,51683221094420),(1296,3449175),(1297,68727060529188),(1298,69825498497086),(1299,17114685615),(1300,196271215050849),(1301,3137917),(1302,1071985919501590726),(1303,123156577640507),(1304,6308806706),(1305,1720444883153936439),(1306,136904768757943),(1307,70729060331475776753123482),(1308,132503769120937),(1309,136905573720233),(1310,255037108223340089959562477572),(1311,1044931881915941017),(1312,270248416993755156),(1313,1148550411701575856),(1314,68726725247026),(1315,103365905473687),(1316,1085495068377850032),(1317,139104597278877),(1318,927844339253755958),(1320,8892375605649106927791),(1321,846779546632339631),(1322,1067481769648562348),(1323,100617260703910),(1324,1085495069048692899),(1325,115461271264297046370148446),(1326,136904768684185),(1328,57491281268285738268900803298793144324),(1329,195721459228708),(1330,1387141673934725145),(1331,414361955399401497),(1332,186925366075412),(1333,187473041219609),(1334,136904768757913),(1335,8154447280511064170666),(1336,22817767449),(1337,572019282264440882),(1338,24025817095),(1339,1387139474911469593),(1340,1711436585461702753),(1341,8892371098750273749128),(1342,3416114),(1343,3416123),(1344,8633895965198249607260),(1345,208915598630972),(1346,136901748514982),(1347,22817570841),(1348,113261375897751),(1349,1085497266528452777),(1350,129205234262179),(1351,1396146674501730326),(1352,15906611389),(1353,1148554259388391598),(1354,1071983718196240547),(1355,1139543212849496237),(1356,23891632205),(1357,208915598770273),(1358,567654461237064957555474871962845829005318),(1359,1612358492768493606),(1360,1080966173539803194),(1361,1607853793696514108),(1362,210015244632161),(1363,8597196170325298610348),(1364,1720444884228071521),(1366,1535796199658586172),(1367,28253716516),(1368,1085491220020134048),(1369,1612358492768493638),(1370,96768365953177),(1372,74054897792164145543757970),(1373,17114685671),(1374,73753109108662251763941538),(1375,70730351788226115544768659),(1376,68727060791332),(1378,11437233557518980341782),(1379,1044962120432017571),(1381,230905831325793),(1382,486421748863352873),(1383,56629546762262),(1384,1612349146650828841),(1386,1720444884228071518),(1388,1387139474911428633),(1389,188022797033497),(1390,1585336894333091920),(1391,188026622828641),(1392,1612358492499599398),(1395,23891640361),(1396,102265856147493),(1397,194072191795292),(1398,4612122919274463854624),(1399,4686036005155968368732),(1400,4686036005156035502172),(1401,210564866080828),(1402,42207857228854686786719679103767298250),(1403,38387564232380472663433271),(1404,1058467972988494019),(1405,2892119),(1406,22952468574),(1408,72544035516921254400467002),(1409,195720653922345),(1410,1711436585461702748),(1411,1053963822665654466),(1412,136905372737758),(1413,139104597278907),(1414,12655038424156780027926),(1415,69826371108934),(1416,8781695141208057520291),(1417,846773498311606425),(1418,8117553791813754970268),(1419,12483739699),(1420,1657393389933281360),(1421,188574767890526),(1422,139104932921560),(1423,1099002567986733239),(1425,1896067126343770137),(1427,24092852294),(1428,17114734767),(1429,6174572594),(1430,8855256894083166879804),(1431,100617260621977),(1432,139103322218668),(1433,210015244181535),(1434,9335151501666667946194),(1435,131957302050973),(1436,127005875265686),(1437,11585127268431583174682),(1438,188025011429401),(1440,14094897809208430526543),(1441,1085498367651094704),(1443,8302034752695648379030),(1444,123156108107928),(1445,1008906380478488630),(1447,6789163015433339715732),(1448,16711491737),(1449,136904768422041),(1451,139104060137651),(1452,102816283992218),(1453,123707676033181),(1454,122607895969951),(1455,1085498367650930864),(1456,1711436585461702716),(1457,188025011920966),(1459,1720444883153903647),(1460,11437481256048577101871),(1461,17114603739),(1462,1067481766225600674),(1463,71032583247640519694049452),(1464,132507057873052),(1465,1004406083547447455),(1466,12349317275),(1468,7969822195093433688212),(1469,139104597401820),(1470,1062978720179642575),(1471,139104932954299),(1472,1085497268139319472),(1474,846777896827855001),(1475,1139544862318485692),(1476,210015244476478),(1477,1139544861244612795),(1478,7969822195093433688214),(1479,139104597401825),(1480,1144042956669296749),(1481,1013432526403297454),(1482,126458804101314),(1484,1085498367583994054),(1485,72846562340430665466871964),(1486,871611341558262916287430230048),(1487,8892389116999288766630),(1489,8818561578617231671459),(1491,1053942376752324662),(1493,1117015867520950365),(1494,11437260581316170539046),(1495,139653010899039),(1496,4563738649),(1498,62129588027433),(1499,8389402683),(1500,2891826),(1501,9372026984762365960366),(1502,186923487027225),(1503,22817767501),(1504,22817808461),(1506,1099002568590680211),(1507,188180185373013794954013704196),(1508,423388948615020570),(1509,136905574113496),(1510,15121510078609214046209153087049875460),(1511,101167352135703),(1513,21103076649220553042591711637287256068),(1515,572015983461122098),(1516,11437553315291949621270),(1518,13208440772759499759657),(1519,1585381974309847132),(1520,572017632124321842),(1522,4685968442362243244082),(1523,2515296122368746694291070814126084),(1524,136905574113463),(1526,3416119),(1527,22817759309),(1529,1139544861915447452),(1530,414364154825424916),(1531,4563812388),(1533,8818115693112499880028),(1534,122608164405407),(1535,169328750559261),(1536,69826371108923),(1538,22817767453),(1539,22817808413),(1540,1085491220020134047),(1541,136905574113433),(1544,1071986469458731178),(1545,30789681315860),(1546,2924594),(1547,999920078253867035),(1549,8892159402627806052505),(1551,8781695141208057634991),(1552,136905574121697),(1553,188022796804115),(1554,1117021365884412015),(1555,1085497268139327661),(1558,986391134678106271),(1560,195721458720809),(1562,100617260753065),(1563,1333096278779019272),(1564,990912328639266975),(1565,69521462848589933881868424),(1566,1099007515789025443),(1567,93696436758871651297673241),(1568,1540332239912845406),(1569,208915598680123),(1570,596759038581902315398909116508),(1571,195720653676585),(1572,162731479343121),(1574,202317723713553),(1575,25569361988),(1576,1103504516601798815),(1577,22818824212),(1578,196821105041487),(1579,139104060407995),(1582,107900798860221099312390203),(1583,231454781825065),(1584,8892375602351109095560),(1585,1121531012356432031),(1586,8302025745497803276447),(1588,3468267139824309649433),(1589,139104932921528),(1590,1585355586030780507),(1591,16712106137),(1593,51683220971545),(1594,170849024859902946555495235588),(1596,136904768413875),(1597,208915598770253),(1598,28790456345),(1599,6174425113),(1600,136905574113464),(1601,117572721930475793989894150),(1603,136903694680243),(1605,1004406083547381919),(1606,9335137999664952705249),(1607,1531347028809613380),(1608,208915598770235),(1609,123709958095001),(1610,1085470876638748832),(1611,10330428913095199105044),(1612,1148547113099509926),(1613,1080995314088116392),(1615,17114603679),(1616,188022797033503),(1617,1148541614870200496),(1618,139100771729578),(1620,1400688207548842025),(1621,1062978719374074019),(1622,589329584920792334980951113890),(1624,1630372891680661546),(1625,210015244632155),(1628,121508585619613),(1629,96217469214866),(1633,8781695141208057634962),(1635,1085497268139327657),(1636,927841590474686518),(1637,17114652847),(1639,1139544862318403771),(1643,1531360774919520310),(1644,8560226107788530876568),(1645,8117553783565672751252),(1647,927843789497942074),(1648,1630365194897940554),(1650,1085498367919587497),(1651,67102098324118111362678930),(1652,6936818044912346136743),(1653,228704727261209),(1654,71335294344902343740719266),(1655,279253966913945625),(1658,1720563082667474975),(1660,8560118009301235474568),(1663,1076460377775333538),(1664,8486511180289757937703),(1665,9408767319732370260118),(1666,8781695141206715383966),(1667,132506654990502),(1668,9039963062440327348411),(1669,9187581998793299918872),(1670,628946084140266739667064602770),(1671,145655974592827369775372087065332959723524),(1672,139101912670395),(1673,13691756731),(1675,8523224525002509721750),(1677,1121517816941871273),(1678,1080961228892078247),(1679,8781695141208057634974),(1680,1878069771338784859),(1682,1144027566728003710),(1683,139104060408012),(1684,1040432131183288470),(1685,72241878051680066983215262),(1686,828762947891486873),(1687,114857324944418279247003774),(1688,1044949476383965320),(1689,8892371076208338976904),(1692,563012083009724484),(1693,62129588068393),(1696,1139544861982818491),(1701,12544930007581606256708),(1705,1099005316765728931),(1706,1144046261780742239),(1707,628946083992472078805246124090),(1709,1144052858850607199),(1710,76170812957743043880452154),(1716,76775645018635405259767933),(1719,138554573144173),(1722,1144052860462170342),(1723,1711499815500619836),(1724,120410684645538),(1727,120410684907682),(1728,13577366650333441122352),(1731,594267438519785093171243270164),(1733,579423041886100376784526074018),(1734,115461271246282647860666462),(1735,9372026982006338330733),(1736,9372081028504428544124),(1737,1144050660901601448),(1738,628946084140266739667870007454),(1740,68310876628332994337489059),(1741,136353267695774),(1742,9372067517158945046702),(1744,1040432681274720431),(1746,14020669542274463408220),(1747,837753097467387927),(1749,2793531),(1751,139654621560927),(1753,1144037463138041982),(1756,102816351060133),(1757,8707921672961711890605),(1759,71939388288306286689861830),(1760,1080992568865448047),(1763,1148550411970019503),(1764,140204377514203),(1769,1116992771669352507),(1772,1135030263882686522),(1773,1135033564967780445),(1774,1062978719843958959),(1775,106663500800151),(1776,8855491099959246184554),(1777,1080966176425631856),(1778,927842690590425246),(1781,927842140230459543),(1782,9408848385625510125724),(1785,76776087785532469634416786),(1786,139653010940079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2195390 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c41688b690c15 0x4c45a08aa516ce 0x1d043c1879d0ff6 0x376c46b829b14fa) (w 0x217c4478901122a 0x18bc60d818c8783 0xd0409283af06ee 0x2dbc25480590baa)) (q (w 0xc142618151034e 0x69e09482950b12 0x2e6c02d83431a11 0xbf42f48c450526) (w 0x198c27884930b0e 0x99c26083bf0982 0x198c33281a7061a 0x16440ee83c1069e))) (q (q (w 0xa402686390252 0x1ecc4af82d8875f 0x29f4377871d0e82 0x340414d81af05da) (w 0x242c48488d51186 0x19940d383af10b6 0x7741e0834f0cc6 0x13431c81290b22)) (q (w 0x1ddc5e041a78052 0x34609880d10f06 0xcbc5ac8df50fd5 0x161c00389a9000a) (w 0xbec171859f0926 0xa402681a7055a 0xbf42fe8a8083bb 0xb6626084f10926)))) (q (q (q (w 0x264c3ba84930b9d 0x130416c88e10536 0xcec3d8426784ce 0x257405b8ac508f6) (w 0xbbc0678adb03fe 0x25dc64788af07ea 0x1f0439e87750926 0x19844c987410f06)) (q (w 0x17f414d8a7d0dde 0x242c481890911aa 0x77413388251116 0x1340948029061a) (w 0x335c5e740b7834e 0xa6c3bc88d701a2 0x1a1c32187ef0532 0x24344898ddb0b72))) (q (q (w 0x69c05b8901122a 0x278a05bc04d0252 0x21c42608c730926 0x277433b84e7149a) (w 0x2dc594892d0d66 0x13409486390052 0x2de4ff868a809b 0x36ea068c6650cf9)) (q (w 0xe4172412994de 0x94c0dd41a7806e 0x23642da88da83bb 0x12bc58384a884cf) (w 0x1a242dc825c85b3 0x47c19442e58d16 0xd3e51582e485fb 0x936338824d1615))))) (q (q (q (q (w 0x684118840b0281 0x1e403b812500e2 0xebe1778ad88343 0x237c14d88df1172) (w 0x218c44986e8877f 0x53407c43c1905a 0xad409380ad0652 0xd3e1a786a481f3)) (q (w 0x25421fec0b90595 0x1c21ffc07700f2 0xffc092835f1076 0x238429188d687ff) (w 0x148e1cc8b6e89df 0x169e45881ed1169 0x37920ffc29b03fd 0x14cc1ba859f04e2))) (q (q (w 0x1212299c99f05f6 0x21b2242c3070316 0x1cb40394287850e 0x182e2178227043a) (w 0x190e470852f1175 0xf9630583e50951 0x6e2347c3990e59 0xdac33e46a784aa)) (q (w 0x1be614983990a86 0xffa391c2b50e45 0xa146df475d8a16 0x27a21d2c453074a) (w 0x106a3d8c29b038a 0x1cba407c45907be 0x244c4908d5d071e 0x355c49885a68e5f)))) (q (q (q (w 0x16cc397c0430e5e 0x2be419283070962 0x18045468df30cfe 0xc341af89b11a26) (w 0x12044cf8179049a 0x250c6f94325809a 0x30ea40cc7231956 0x18043c38459082e)) (q (w 0x18d4233898a8f0f 0x20964898d5d119a 0x2e423f8995192d 0x20946ab85a7019e) (w 0x29ac543447f89de 0xe3c6ae8d570b4e 0x5dc23f839b0d2a 0x16c4190827306e6))) (q (q (w 0xacc6f983eb095a 0x12c43c3866b0cda 0xbac18380430e5e 0x267c277830d0cfe) (w 0x20642d9872309ce 0xc9428380570456 0x12040bc824d0eba 0x169c45c4321809a)) (q (w 0x11fe321852f064b 0x114c02b860b100d 0x3842588b470a7a 0x19fc55383070e5e) (w 0x35bc4cf830d0cf6 0x9341af83210bbe 0x12044d88d1302f2 0xe9402b4787809a)))))) (q (q (q (q (q (w 0x17c11082031be6 0x9bc19342218fce 0x1164689886d074b 0x1e6234ac695078a) (w 0x141c34a8b950716 0x8040c48cda8717 0x36e405f8df3101e 0x12c41c582b3056a)) (q (w 0xac183872f0086 0x267c186867b0cfe 0x15c19085df1ade 0x12040bc824d0a0e) (w 0x2fe02687870a16 0x344c14382fd00bd 0x14b2143c4590a6a 0xbf6240817914da))) (q (q (w 0x161c30485071611 0xf402680bf0926 0x1742678b6e817f 0x1400382e28643) (w 0x62c003438b8cce 0x9d4138832f06ea 0x344c1b8452d8cce 0xe2c0c584831362)) (q (w 0x37921c5c2fb009a 0x14b41c585070a16 0x13417d89d90b3e 0x199419086008717) (w 0x177c110452d8cce 0xc9c092811f09ba 0x198c002835f0a5a 0x2c244d88d130cce)))) (q (q (q (w 0x2fc02686710902 0x151c0c5847e8443 0x294c1988d13099e 0x15c14382fd0cea) (w 0x142c240870d09de 0xe2c11084e70a0e 0x2fc3388667009a 0x16341848844817f)) (q (w 0xf605f803c8443 0xf601e8b6b0099 0x2fe2b984410ae9 0xa1e21e84390ae1) (w 0xc262ba86c10ae1 0xe2e34083b9041d 0x4a223fcd551659 0x253426b893d044a))) (q (q (w 0xf1a094c4d51a22 0x362c01d80350862 0x32ea26ec42f094e 0x2ce417086330602) (w 0x14b62c08cc303c2 0x77c0cd8c2d1a09 0xfcc48546098ae6 0xec218875487e7)) (q (w 0x19a421784a71b16 0xf42a4854d0a96 0x14fe695853e8d2b 0x1c363b986230019) (w 0x1cbe2c181d90ae9 0x15d42b882790c65 0x3401d853e8f0f 0xd7c1ff8009001e))))) (q (q (q (q (w 0xec01a88128f33 0x152c2a6863d10c2 0x1dcc03a48078cd2 0x203e217862115f2) (w 0x2ce4170843d0409 0x129a102c1e1152a 0x1ec03c8463050a 0x2df4094889c850b)) (q (w 0x247469c89289027 0x2c2a40cc90b1246 0x36742ba48258ce2 0xe401d880900e6) (w 0x2be45b78341151a 0x80a413c42f007a 0x1cbc1938db90bbe 0x209439683890682))) (q (q (w 0x1b2c48d42038c16 0x35dc1df472d9206 0x1efc3e087370fe2 0x35bc670872c877f) (w 0x20b4670891c905b 0x12741cd847f077e 0x295c2c1897b0bd2 0x6940dd893f060a)) (q (w 0x1e8c0ef805d0662 0x8f468683ef064e 0x209c6ca860b0406 0x129c25483cf024a) (w 0x80e412842f007a 0xec4048d9d0a7d 0x1c34231803d1af2 0x2094217803d07fe)))) (q (q (q (w 0x14bc45c43bf8406 0x16b224ecd5b11be 0x7fc457460b9696 0x26b456a860b09e2) (w 0x1fbc3f487790e6e 0x182e396849d16c2 0xec40dd8305041d 0xc9c2528d130682)) (q (w 0x9cc4d9827707ca 0x1e1c304856f0c66 0xefc68685df0b02 0xf4101866d08c6) (w 0x1372101c825085e 0x15342a486950b06 0xefe01e86690a96 0x160c6898ce90af1))) (q (q (w 0xa1c1ed8439152a 0x15c21edc07b087a 0x344c20d84370866 0x2bc21f2c0bf033a) (w 0x10e6481891b04ba 0x248446f8d3b1199 0x129462782e4894b 0xcc440c8d6f0872)) (q (w 0x25ec2f4819d071e 0x220405f83e5040a 0x177c1ed85810752 0x203c1428d0d047a) (w 0xefc101807900f6 0x80e01e842f104a 0x81633889d50499 0x81444e85810f31))))))) (q (q (q (q (q (q (w 0x1e1a142c203007a 0x34342c082e5874e 0xefe01e820506be 0x2e445d43db850a) (w 0x1fbc3bc846b0c16 0x88423f849d0d0e 0x14b419383310376 0x18cc1398ba304ee)) (q (w 0x1e1c304839b0ade 0x8140fc8d6f0962 0xf6c2c082b3007a 0xf4102835f050a) (w 0x201c01e42218406 0xf6e1d58938850b 0xf46bf8d0d0c7a 0xea43aa43e5850a))) (q (q (w 0x754689841108ff 0x137600a8983033a 0xf9426e8581017d 0xa1410182211026) (w 0x80e01e820506be 0x270a110c67110b9 0x21f4404811f1af2 0xffc3cc860d16e2)) (q (w 0xe2401d428586be 0x129c25481250612 0xe401d857487cb 0x6841d3830889bb) (w 0x137423183e503f2 0xd7c01e857b050a 0xd9c67341a18442 0xca44d4867d060e)))) (q (q (q (w 0x29640068125000a 0xf42bd81a10566 0x15da002c22106be 0x1f8c26084f117f6) (w 0x1f743f080390076 0x6862a5854d1122 0x10641b280d1094d 0x67468986550cba)) (q (w 0x15c41d5843300ea 0x1430b80bf050e 0xd7c01e857b0342 0x1372002c2030442) (w 0x2afa068c46308ca 0x18844bf41a18572 0x684217420387d2 0x19c45c541a1824e))) (q (q (w 0x3c3118804850b 0x1d741af84dd07d6 0xa1401e80d10642 0xae601e8581000a) (w 0xa1415c83ff0e19 0xefc15cc03d000a 0x83c1dc86828643 0xc9c12981bb060a)) (q (w 0xacc3c3860904e6 0x340ef82270f46 0x89e00a82d9024a 0x19d40dd825314a5) (w 0x343d182270b06 0xf46a982d9024a 0xc8415980150572 0x89e33285008377))))) (q (q (q (q (w 0x6ee002803d0376 0xae611285d50b55 0x148c190c6651841 0xae62bd860d0572) (w 0x19ea1dfc29b0ef9 0x87429b83270cce 0xa262bd828914a2 0xa240078a47168d)) (q (w 0x1a3c2678d130526 0x3440d084dd07ca 0x140dd82b90af6 0xc8416c4289807a) (w 0x5452c800d024a 0x6ec2bd82b90512 0x129a0ddc005007a 0x18842aa8d7f0732))) (q (q (w 0x1bca101c20307d2 0xa263d4855d057e 0x12041e581fd0d01 0xf2c0bc804283fb) (w 0x10dc15cca6d0902 0x49c03a83ab0ae2 0x35fc01e8287095e 0xf6c1af8d0c857f)) (q (w 0x35fc15f85df0056 0x140dd8203050a 0x114c23f402b807a 0x75425382039306) (w 0xac00a80bf050e 0x1604002803d0376 0xf40028227007a 0x129c33286f88057)))) (q (q (q (w 0x197432a82510732 0x15ec30b8457050e 0x1401e81bb0056 0x1d4101842e8057) (w 0x160468241bb807a 0x68403980710c66 0x19a433189d50376 0xac2a4854d0a96)) (q (w 0x30820d0c005007a 0xac33181a10af6 0x15ca002c03d000a 0x15ca015c27504ee) (w 0x13720d0c27304e2 0x6ee2858b930016 0x16c439183eb0075 0xcba101c6230456))) (q (q (w 0x110c2b84227946e 0xe9c01d4271887e 0x365401587230612 0xa1601e800504e2) (w 0x77418283b1041d 0x126c2518d130bbe 0x1e8c0ef832f064e 0x68418482850566)) (q (w 0x141388d950056 0x81401e8581007a 0x80c0dd4285807a 0x141c184870d0a0e) (w 0x146a101c03d0b02 0xa14101858104e2 0xb92101c03d000a 0x494113823d00f2)))))) (q (q (q (q (q (w 0x8f6101803d00ee 0x8f2142c2470461 0x182211ec03d0b02 0x1e431982b30b02) (w 0x80c01e823d00ee 0x272c50587c8847b 0x1a943fe87fb0ef2 0x238463988ba857f)) (q (w 0x302c03e82bf05cb 0x1054689896d1a12 0x49427383a7071a 0x1dac2d485e90962) (w 0xf41028c3903f2 0xfac00282030a16 0x314458f42bf847a 0x2bcc352432185f6))) (q (q (w 0x1d541cd8a1e86bf 0x4bc25889830822 0x5341f180c31872 0x2b45b98601015e) (w 0x139c15f8071056a 0x20ec01e850b02e6 0x141018125047a 0x49411e883b088a)) (q (w 0x14d443640ad8406 0x18641468a5116be 0x30c00681ba8187 0x15ec138851b04e2) (w 0x30e01e8005015a 0x540f283a70ae9 0xad4113414d8af6 0x12720ddc07700e2)))) (q (q (q (w 0xcc42498643069e 0xacc3048b730bd2 0x9c411084e70376 0x15ec2618321029a) (w 0x1dc002850b024a 0x53601e80ad0186 0x534306883b1959 0x130c09280770642)) (q (w 0x142c01e80ad0af6 0x1cb20a6c0050186 0xe6c32f85b312ea 0x190c24e857508b6) (w 0x344c109819b0bd2 0x182418383650662 0x19f45b9832f1076 0x199433680d11352))) (q (q (w 0x30c2858125029a 0x2b42bd822104e2 0x2b600284e7007a 0x2eec13b872300e5) (w 0x1cc13a87228187 0x30e0618d050aee 0x19ec07180f90075 0x19a453680c30cfa)) (q (w 0xf42a4854d0a96 0x198c00285070a66 0x30e01e8581015a 0x110c2bb89d503c9) (w 0x1428d8df5087e 0xf4056854d0cc6 0x30e01e85810186 0x36840d38127044d))))) (q (q (q (q (w 0x152c33580c305f6 0xf405685490a9a 0x2b43318c208187 0x38e01e80c30af6) (w 0x146c6fa81e51a0d 0x198c00280e313a6 0xf406180ad0a9a 0x38e0f18576800b)) (q (w 0x30c2bd89a90009 0x160568663007a 0x152400281250375 0xf4056854b0a9a) (w 0x1f640bb80fa800b 0x11ac56d8525015e 0x1fcc3bc8a210f42 0x19dc2608b050fde))) (q (q (w 0x2c00b80350fb6 0x12fc5268871001a 0xe0455d84e70a22 0x1acc3588ccb16d6) (w 0x2b6002803d01b2 0x24b4061c6151a09 0xf4056857b1652 0x2b600289dd000a)) (q (w 0x13742bb85490c65 0xe601d803900e6 0x36614383890611 0x2fc1d4845303f9) (w 0x3ee311875881f3 0x210a061c57b0185 0x1ea44f0414d85f6 0x1444289800e83fb)))) (q (q (q (w 0x8861c488548407 0x8f648c85b91249 0x239215fc1811625 0x153403843099922) (w 0x48c16c43218a96 0xd3e2c786b88247 0xe062a5854d00e5 0xe66490833711d5)) (q (w 0x244a1d5c3031719 0x312443d43b18ac2 0x253424d838287b7 0x25a44d288dc8707) (w 0x11e44a280c5037a 0x226c41a87830f66 0x17ac3db839f0742 0xffe24488b687cb))) (q (q (w 0x7e1c9801f14c5 0xd141c1881f12e1 0x10be54883728707 0x247c53c89cb07c9) (w 0x372448c8925120e 0x332c48880290706 0x332c01e438389ce 0x3ea1c1ca270706)) (q (w 0x1bf21f2c5490b06 0x2f7c1e34433805e 0x11161c18a92886f 0x19c44ea88a504c5) (w 0x32643ed80c3002e 0xf40568cdf0c5e 0x80c005803b088a 0x144c2888383001a)))))))) (q (q (q (q (q (q (q (w 0x1e842c084368937 0x2c143c087f3071e 0x1f6c24d8677036a 0xf40618c99002e) (w 0x3401a803b088a 0x80c317800b10e2 0x139c28885130706 0x6d62188d308187)) (q (w 0x3282061c0c30d65 0x75405f420389e6 0x2c4406843838a9a 0x10de4fd8cde81a3) (w 0x24da222c3a10f4d 0x65c0f4449b942a 0x17dc0e54197947e 0x7a60578b4e8397))) (q (q (w 0x128e0fc876b098d 0x2ad2257c2a31489 0x2dac06144bf8302 0x131e2e38c7a8187) (w 0x3c005800d0fb5 0x2a6400f855689bb 0x84c2cd401f8b6e 0x94412b83728a23)) (q (w 0x175442686568a27 0x14b62f68ce08a47 0x1a0a299c6d508d9 0x145c35a4535860a) (w 0x12cc47e45378186 0x11441e34555876a 0xa2c10745798752 0x155423541d983b2)))) (q (q (q (w 0x24444a289188aab 0x106426f45c7923e 0x145c061851a8bab 0x1040cb820e8a2f) (w 0x19b41c641978606 0x7540dc45f78cd6 0xa541818d33147e 0x94c1bb46018082)) (q (w 0x28fc31781810c02 0xc0c0ec82951a66 0xa3c0dc42538082 0x145a107c20f041a) (w 0xa1c1f7437782e6 0x239423e88aa850f 0x1a2a1f7c8f111a2 0x199c4b1447d857a))) (q (q (w 0x18262c1867c8c03 0x1a6434b83471661 0x23f42598908868f 0x3ac164460b876a) (w 0x1b4c39e8a8f03ea 0xa6c3d287af0e7e 0x1a6c2ec8b3081d7 0x188e3388b8e83eb)) (q (w 0x2942334c7b901e5 0x16e447b41a18342 0x2e44494468f91fa 0x1b4e5d388de8d2b) (w 0x12a4256843b06ed 0x1d4682443b9a2e 0xc862a683210702 0x1be649484ed11f9))))) (q (q (q (q (w 0x234a37ec33106bd 0x13c427488e10186 0x2a0c15e8a7c8e1b 0x30c45147239396) (w 0x14c47b472d910e 0x5e23acc0c311f2 0x17fc2cc475d8902 0x19c433f45ff87a6)) (q (w 0x1e8e67f85748f33 0x24a23d3ca9d0d49 0x89421647b78982 0x161c630442d80b2) (w 0x199c0e347b98902 0x3400582fb034e 0x71415b41a7801e 0x98c176829b110a))) (q (q (w 0x69c6648d2506aa 0x2b6421b8732856f 0x19f40d783070fb2 0xbb414d82b70af6) (w 0x1e5c0d38cc904c6 0xade006800f0016 0x714442857b0a7d 0x2634399873f175a)) (q (w 0x198c3388677035e 0x98c176803b056e 0x2c006879706aa 0x69c6648d25001e) (w 0x10de4b98a8e856f 0x21c43ec84b305ad 0xec01a87b90926 0x3c00581a71992)))) (q (q (q (w 0x34940028421001a 0x16244de42b7856e 0x340058035056e 0x31ca15bc62f001e) (w 0x21c43ec84b309d2 0xec01a87b90926 0x3324006800f0016 0xadc0618421034e)) (q (w 0xe458e8df2834f 0x10863bc8bbc856f 0x18bc64c8bb509b9 0x2c01d81a7002e) (w 0x14fe14d800f001a 0x1f9453e829905d1 0x288423c856312d2 0x1a941c887fd0ff6))) (q (q (w 0x1e343af8a890c5e 0x13c4006800b001e 0x1a943fe8385142a 0xe233bcd2509e2) (w 0x19dc44240398b02 0x3400781a70072 0xe444285f30016 0x3c0d380171a4a)) (q (w 0x1aca01cc00d0016 0xe601c851d0a2e 0x19de01c848110e1 0x69c3cc858100ad) (w 0x71407b856280af 0x2c6a07bcbcb110a 0x3da3afc81709f6 0x98c66487d9019e)))))) (q (q (q (q (q (w 0x19d418282fb060e 0x5c3e2805705d6 0x34005800f034e 0x69c15b8d250cee) (w 0x19dc006800b001e 0xec01a83c880af 0xee006800f0016 0x1f8c07f8b8f09b9)) (q (w 0x1f6407589e11606 0x332424282ed038a 0x1d74131814d035e 0x69c00b80351512) (w 0x2214006800b001e 0x14fc4ce87e4802f 0xec00b858304c6 0x18bc005867700ae))) (q (q (w 0x21c4544800f001a 0x2c9c2b3400b8072 0x1d3c372873a801b 0xa7408780c90162) (w 0x5e4a581f4801f 0xd614a858b1685 0x299a005c00b1b35 0x268c29240398966)) (q (w 0x15e49e869e8077 0xc8c34f866315e9 0x2c61f185d709aa 0xd1a075c2470415) (w 0x2b843754017802e 0xa7c15086c3137e 0x181c215856681ef 0x17043ad41a79412)))) (q (q (q (w 0x82e3b0875683eb 0x226a037c04100dd 0x98e43b887b16a2 0xade45a8b511191) (w 0x2c191c50d0d5d 0x1aa21a3cc9f144e 0x213a1e4c6a504da 0x10ae0178031151e)) (q (w 0x2e7a242c247052d 0x26ec1b844dd8a92 0x159e22f85428a7f 0x181e30c86170015) (w 0xeae0c584830755 0x18be2e9845d0ca9 0x15c233ac6871251 0x1cc00546778b42))) (q (q (w 0x247a038c07100ea 0x12cc46a40738bda 0x118c038407591a6 0x5cc07246af88ca) (w 0x29a425d8aac8e9f 0x19da3c6c92111f2 0x19de2a4840d0dda 0x1bb645d85ed1165)) (q (w 0x15340ef8ba30ae5 0x6cc0758d9883bf 0x235443288e481d7 0x12d43a1875a8367) (w 0x1f16116896a8f2f 0x1f6604889fd14d1 0x346a1d7c29b075d 0x20945bf824d0bae))))) (q (q (q (q (w 0x344c0e847db868a 0x1f7663988ac83a3 0xd145bf84191a35 0x22ba225c0ad0896) (w 0x255c64547e198e6 0x1f962f98cb28fc7 0x9ec4be8a61046d 0x1ca43b483d90b6a)) (q (w 0x313404d84270d86 0x1ef43e78491091e 0x64c3fd87ff0f12 0x27e43798a750d4a) (w 0x841c289f70be6 0x31aa0c9c393072a 0x23fa11bc3050b1a 0xc1c3cc427b8966))) (q (q (w 0x1f3e17b89d8870b 0x16ac2d8840d07d9 0x16ac21e85ae87db 0x1d0e3a186868fff) (w 0x184630886130015 0x2a15ac2b500e1 0x110c28b48058a1e 0x1ac4404c58f100f)) (q (w 0x1434402480f8d66 0x204e5988696900b 0x33c1788b0d15b5 0x1a6c2ea869885e3) (w 0x20664ef88dc8bab 0x151a3d1c7a30ae1 0x2a40fc18b0906 0x327c358850d04e6)))) (q (q (q (w 0x2014359450d8d66 0x20b61a58c94904f 0x2116241818b1561 0x233a416c82d1661) (w 0xe9414b484d8d62 0x91c19343a5855a 0xe96156836d074a 0x231a427c8070d61)) (q (w 0x2ca4413485d8b72 0x19f41b28a4890c7 0x1a5c34c89bb0ce2 0x52c21748718ce2) (w 0xda217c87113d6 0xa74478403781ba 0x2c28b86b681bb 0xa641948b168d6f))) (q (q (w 0x2b9c24388a690fb 0x26e4377895f14e2 0x12c443e867b0dea 0x2a442d986711356) (w 0xa5443889eb028a 0x6bc01c442f885e 0x1e403b863690fb 0x27ac2178a4a910b)) (q (w 0x22ca217c67110e2 0x236447488c705e2 0x223e308865a90e3 0x17402c84df125d) (w 0x2c06d88429123 0x228626c89ba9127 0x1bd2217c587085d 0xf4c68748a5853a))))))) (q (q (q (q (q (q (w 0x238c5de88aa87a7 0xe614d80389203 0x24b631286270015 0x258a192c3251175) (w 0xe4470466d8cda 0xe648588ff1176 0xcbc1a480a30255 0x18c46818277112a)) (q (w 0x1acc35884430b1e 0x10640e84349855a 0x18c65858b7f03a3 0x14a62948afb15b5) (w 0x190403b838101b1 0xa1a06cc43d0c66 0x36606c82210642 0x10342f182570d35))) (q (q (w 0x88624c842f0ce2 0xa1e2a5854d00e1 0xc8603c82710845 0x24744918bb5119d) (w 0x319405383ee8703 0xc843c3800b0736 0x77c11981a3037a 0xd2c4ea81dd1352)) (q (w 0x1c434d89bb0826 0x2cdc58a866f08c6 0x88406180050932 0x10bc01e8671050e) (w 0x146a0d1c03d0b02 0x30e44ea847f0a02 0x26ec4b784170826 0x19c424c869b166a)))) (q (q (q (w 0x68c232803d0186 0xf43388c0a8347 0x22fa0d1c1a303bb 0xe040538de1176a) (w 0x88663f88b483bf 0x2c5c1108b1703bd 0x9444ea836f05f6 0x1433884991376)) (q (w 0x12c4217803d0186 0x68c26a84d1129a 0x118447241a383ba 0x1fa44d684f107e6) (w 0x237a0eecd5b0d12 0x2a46bb88b90912 0x1ff43fd8a211396 0x2a66b781dd14b6))) (q (q (w 0x238449487b7095d 0x35bc054890b11e2 0x7766ad84888153 0x36606183df01b1) (w 0x7542b985190c65 0xf42c183830186 0xf403882870eba 0x2d2433282d883bf)) (q (w 0xcc4182836d0716 0x1d7406f8b390152 0x18cc139807703be 0xe0c0ea897b0ae6) (w 0x160c061800500e2 0x77e01e82870346 0x8864558dd918fd 0x276c4774233866e))))) (q (q (q (q (w 0x17a458b80a90466 0xb662ba885503b6 0x8ce58b82330151 0x160c00283a705b1) (w 0x30c0ef803d050e 0x2ae407c42d98346 0x145c9863300f2 0x160c06c82870186)) (q (w 0xe9c39740d9807a 0x77c16c828701b2 0xe9c42a40d9807a 0xf42c181df01b2) (w 0x146c0b6837081b3 0x1e409140f984e2 0xf1a091c4650026 0x2c1d480bf03f6))) (q (q (w 0x3e431e88610246 0x18043ae80a90662 0x140d189d50cc6 0x119401e85830186) (w 0x2a6145830501b2 0x23bc45c81dd11bd 0x7e421d40bf8466 0x34a410480070372)) (q (w 0x68c05f81db0562 0xf42c180c3000a 0xc1406c84650022 0xdd2002c75d0152) (w 0x130c0a884a91692 0xc1414a86650eba 0x68c061800513a6 0x5f2002c03d0b06)))) (q (q (q (w 0x302c0208487025e 0x29b40d180c30926 0x1601e8583000a 0x233a003c70d11a9) (w 0x2a62c68923026e 0x24143bb87230aa9 0x268205fc8f91242 0x160453640d9860e)) (q (w 0x48e14d81f681f3 0x15b43148d2d1bc9 0xf2401d412f8d62 0x18fc3ce813b1666) (w 0x1dd43bb8779135a 0xc044d0403b89e2 0x4cc1be8940826f 0x1ba20a8c491091e))) (q (q (w 0xcd46188241021a 0x1e940e18c550922 0x264c3d9872b0e7a 0xa7453f88a50cc2) (w 0x5f625d84fb035e 0xb841ba83411a39 0x321c0be86ab074a 0x225c43388310316)) (q (w 0xc1c3cc8921121e 0x121c5a889231192 0x2fc3c1417d81b2 0x276406289050262) (w 0x122c491817d1ad2 0x121c18387991242 0x1b0205fc0d916a2 0x1acc3588b2f0886)))))) (q (q (q (q (q (w 0xc1c33f866705c2 0x2fe24380bf02fb 0x6e60e282ed186d 0x1b8436d803f056e) (w 0x1fbc2e585cd013e 0x29f43798a450e3a 0x20c433889210976 0xa0a0eec29b112e)) (q (w 0x7c40b281c3034e 0x1c743a087b30ff6 0x77433f41a7838a 0x243c07380bf11b6) (w 0x2fe183848701b2 0x36405f803d11f1 0x77606188f8817f 0x2f1a0efc72308d5))) (q (q (w 0x332c09741fb8486 0x13a40ee8d54825f 0x94402f41dd8a3a 0x10641b8836f0296) (w 0xd1458586990413 0x175c09481008467 0x28c038823102d2 0x8cc33189d900d6)) (q (w 0x2dd4242824700be 0xd14529836f06e2 0x2202035cca513be 0xad2051c00b0c42) (w 0x3ec05141018566 0x272c34387c881f7 0x1a943fe87fb0ef2 0x22ec0d588ce8253)))) (q (q (q (w 0x1304538416991e2 0x2f1461e80708357 0x90e3db890a8467 0x22d2138c4bb05ad) (w 0x13a44844283817e 0x12ec460428791fa 0x37e00880de8517 0x4b215ac0110255)) (q (w 0x4c07040118022 0x4e009812a81c3 0x1c2095c2b100e1 0x2ac03840a5814a) (w 0x49e09380708157 0x1c205ec0bd00e1 0x45c03841218242 0x1c608e8070822f))) (q (q (w 0x68a08ec2af0255 0x270408e412b9112 0x28630f80a0825b 0x6ea157c2ad105d) (w 0xb3c1dd41bb8242 0xade1518c3e8563 0x2c216cc171069d 0x7b43a540b18186)) (q (w 0xd2606183488643 0x4fa0a8c01d02a1 0x19a4235413f94ea 0xc8e1918332869f) (w 0xcce15080b50591 0x23bc1b6c67111d9 0x77e3bb81de86fb 0x31020acc15902f5))))) (q (q (q (q (w 0x29c43ba82fb143a 0x31d21c1c4f10cce 0x10940e082f50276 0x28843bb89cb04c2) (w 0xb8c06281310f06 0x13c41c188ab0602 0x199c40e888310a6 0x376447288d111e2)) (q (w 0xdf61be868511da 0x1acc3588c63100d 0xdf647688d106fa 0x124c35589a111cd) (w 0x19c447788d10602 0x1fbc3b184728603 0xc044558a710ef2 0x19c4477837d11a2))) (q (q (w 0x6840b68cde8603 0x117c2a283a90a7a 0x198c02187b90902 0x12044ad43838af6) (w 0x12ec471803d05f6 0x23bc1be88d10602 0x9e417043018ce2 0x199c17d88270d62)) (q (w 0xdf446883010717 0xe960f080368603 0x162c32f8b5b13d5 0xc8a1ddc29508be) (w 0xdd2191c591193e 0x23421bac18b05f2 0x120445f899f0246 0x23ac2da88ed0eba)))) (q (q (q (w 0xdb61b688e910c6 0x121c355879911dd 0xdb21efc3070926 0x31442143238646) (w 0x287417d8a3b0fea 0x29c4084877511a2 0xdb601e88e30966 0x22ac1c2c4870709)) (q (w 0x1acc51384e706da 0x22fa1b6c32311ca 0x1dec4af8b0300da 0x10bc47583851202) (w 0xc8c1b688e911ca 0x279c580406d807a 0x7d2191c99f02f2 0x3a627484bb01d2))) (q (q (w 0x161c4d48b170441 0x23bc28e80e911d6 0x120447242219156 0x23bc19184870442) (w 0x1b601e88e300da 0x88618083bf14e1 0xc04044849311d5 0x8844558b51117e)) (q (w 0x214c03680ff0976 0xf447188e71106 0x1b41ef88e680db 0xc8e58b8c7e8443) (w 0x27921b6cae9075d 0x14cc6c680c7091a 0x1ccc47783af085e 0x12ec25e87fd0eea))))))))) (q (q (q (q (q (q (q (q (w 0x2e437989930cc2 0x220c4298b170646 0x23c411088ab059e 0x31e01e88e300da) (w 0xbec338802309e9 0x1b44738481133e 0x11a2110c0c711a2 0x1f943fe87790326)) (q (w 0x23aa0c9c4ed0966 0xbec478819310b2 0x31c1be88d111ce 0x238c036822111ca) (w 0x4ac471406d807a 0xc045508122818f 0x1d7428088bf0706 0x120458e88ef14da))) (q (q (w 0x160447284b100da 0x4b44b1422180da 0x12cc0638dd8825b 0x8ca063c2210a3a) (w 0xdb446842218a92 0x1dfc39e89a913a6 0x22ac036857b14e2 0x23c2119c0c7090e)) (q (w 0xcfc27384f10d66 0x239445582330602 0x20744418481090e 0xebc63e873a8467) (w 0xc1c17d88ab11a2 0x31c00c868315d2 0x8ce119806d0af6 0xc8e18389a100d9)))) (q (q (q (w 0x64437581ef039d 0x6b4078815b075e 0x1c1c39e8a8f158a 0x1dd43bf873f143a) (w 0x2c5c05c82ef14e2 0x1b42af888310a6 0x22ac6d382cf018e 0xbec34140c78646)) (q (w 0x1604063838681e3 0x1b6063830100da 0x117c0d086071101 0x1b447640c78cc6) (w 0xa4c289865e8323 0x73e2bf8ce48343 0x198c26e8523063d 0xa4454541ef8c1a))) (q (q (w 0x1d1c6e388048523 0x377c0b780128603 0xc8c0b782b48647 0x15f422a865482df) (w 0xdb62dc88b28647 0xdf646682f31171 0xdf41b682f310b9 0x35bc249823c86fb)) (q (w 0x140c67a437d86fa 0x1ac440386b28707 0xefe2dc8902870f 0x195a1efc6070cb1) (w 0xfbe303800b051a 0x1b2211c2fb13b1 0x30c0568005014e 0x10f625d81de8877))))) (q (q (q (q (w 0x18da1a7c0b9069d 0x2a230c6571702 0x181c2bb81e30646 0x118e434857d0b66) (w 0x197c1278d13139d 0x29ec1cb83710ace 0x8f2127c57d08be 0x93c3af868f0876)) (q (w 0x17a430a82df0d2a 0x10c2a588550aea 0x36c0b58173006e 0x15f42d98ac708c6) (w 0x314342812d10d2 0xfbc1d282e081b7 0x16cc11e811d05f6 0xea434288690afa))) (q (q (w 0xba206dc0db074e 0x16cc32a80db0ade 0x21a422f811d0afa 0x2d8c4e6869482d7) (w 0x6ac3478775143a 0x1b44348685015a 0x5ac11e83bf176e 0x5ae1cd868506da)) (q (w 0xbe408e80db05c5 0x6ea0b5c16b049f 0x6ee434857d158e 0x1ee41198bb7077d) (w 0x1a140dd823d10d2 0x6ee096824f0086 0x6ec30380e30015 0x38e434857d02d6)))) (q (q (q (w 0x10a0b5c6850479 0x1b209bc7b9026e 0x5ac09b80a70846 0x38c1d388550c2a) (w 0x36c09688690afa 0x38e30b832281b7 0x36e43485b301b6 0x4de17f86010c11)) (q (w 0x1a3a0b5c4bb143d 0x1c0c36941bb89f6 0x8ce342833701b6 0xefc1198a6d06d9) (w 0x1ac434a8355176e 0x8f42bd80db0da6 0x29b2119c8690d0a 0x1a1411e88690af6))) (q (q (w 0xb7e3be8a68849f 0xa6c127836d0172 0x36c36980ad0d1e 0x1a1411e823300da) (w 0x1e7c51080ca849f 0x1a1406d86d30d7a 0xc8c056868e8647 0xdb41df8685047a)) (q (w 0x8f2191c6850d2a 0xc8c52e8685090e 0x111c119806d049e 0x8f42bd85b30caa) (w 0x8ce34286b110d2 0x17a453e87fb1965 0xa6c11986150d2a 0x36c36988690d1e)))))) (q (q (q (q (q (w 0x2b4036424f8d0a 0x17a411e893b0647 0x21a411986150d2a 0x93c34280db0da6) (w 0xdf453b885c8467 0x1ff439b824f000a 0x1b4c11e829b0466 0x10ea06dc68501b6)) (q (w 0x93c06d836d14da 0x1a14434823d0af6 0xa5422f8a8a81b7 0x30c274868e8467) (w 0x2c241df424f8d0a 0x1a1411e84e7049e 0xf40dd424f90d2 0x8f406d824f0d2a))) (q (q (w 0x10d431b41bb8d0a 0x13342408b090caa 0x16cc021858708be 0x1a1411e80db10d2) (w 0x8f42498868849f 0x1d74127437d8d0a 0x93e342823d06fa 0x1de437982bd14d1)) (q (w 0x12ec352835f0ffa 0x1af40ef879c857b 0x17a432a84470976 0x6ec43485b3057a) (w 0x8f406d803d0d1e 0x93c1df85870d0a 0x1a1411e88690d42 0x31cc249836c83bf)))) (q (q (q (w 0xddc0b888290da6 0x2ca4359861b0d6e 0x14745db806d0d62 0x1a3c25d81bb10d2) (w 0x77c34a80db007a 0xefa06dc685047a 0x77c34a80db10c6 0x158206dc68510d2)) (q (w 0x29120ddc56504d6 0x1fdc65941df896a 0x9ae316806c849f 0xaf6240858d0cf5) (w 0x22b21b6cccb104d 0x2ac55e437d8172 0xc9c0a18013056a 0x23c56840ab865e))) (q (q (w 0x26bc47b408f838a 0xefe46088fd11f2 0x17fc00783530935 0xcdc67785eb128a) (w 0x229c45e88c9118e 0xf6c0d78635118a 0x1efc4b280210ab2 0x1bbc4b087a50e36)) (q (w 0xefc6b789930de6 0xbac03680c3130a 0x120433d85870cfe 0x1a341d8400f857a) (w 0x1bbc4c989650fd2 0x151c1e284b10736 0x11641cb833106ce 0x80600982010656))))) (q (q (q (q (w 0x80402d818910d9 0x2ac14c81011b72 0x2cc00740ab8086 0x30c6b785df0156) (w 0x9e430e850f0bd2 0x5e4313827704e6 0x12044cf867f130a 0x1ac435988050c56)) (q (w 0x43c06486e4801f 0x6bc36a88c1114e 0x1bd44b0855901fa 0x204a055c6ef12be) (w 0x2ac2d986990696 0x1ccc1ed8bff0856 0x29f44c987210e82 0x18c403680b30dde))) (q (q (w 0x26144cf82eb001e 0x201413c80c30cfe 0x12040bc86b10d66 0xcdc193806c801f) (w 0xa6c46c40ab8662 0x2ce3d486f30942 0xa2c09184bb11a5 0x2ac05987ef0d1a)) (q (w 0x19c41c580ff1ade 0x30c0bc800f0cce 0x18ac13b861d0902 0x1ac435988050c4e) (w 0x2ce2608a66801f 0x3263f283b713ed 0x7fa087c9cb03e9 0x19c44cf4179866e)))) (q (q (q (w 0x5e338801683ff 0x2452100c7d51225 0x9ce49186cd0b02 0x7d43f787a91435) (w 0xaf62f486b08517 0x1b3448a432b9246 0xd4e3b084908697 0x238448e8d3b1245)) (q (w 0x17a4358827286cf 0x9cc2c08dc084e7 0x23e42f688f684e7 0x21c425888248717) (w 0x1bb446c84fb05ae 0x31ac4d489d5060e 0x17b46e086a104e6 0xe5e0d1838b0ce2))) (q (q (w 0x2b2a1d8c39b16c5 0x2b74292863b1646 0x35bc54d43b789e2 0x9741db879d1396) (w 0x14742f683971236 0x231a12ec6a10dda 0x17b412e89030eba 0x9742408902876f)) (q (w 0x1cdc1d7425d8bda 0x236434381af0fde 0x97434182fb1ade 0x1bb41cb891b04e6) (w 0x97635083b70bda 0x141b082f3118d 0x23dc056806d1ade 0x246c05c825d0976))))))) (q (q (q (q (q (q (w 0x17b435086ed072e 0x9721dbc48704bb 0x29b448143bf860e 0x35bc2b8839b0d96) (w 0xedc1df86810cc6 0x246c6e082730bd2 0x97612e85ed072e 0x29a43ba8a1d102d)) (q (w 0x2b44ec838b018a 0xbec12e82830172 0x35bc002878c872f 0x1a141cb8de30732) (w 0xe5e12e82830172 0x5e41aa87371045 0x1a1403683991b0e 0xa0c177829b0172))) (q (q (w 0x2b416f838a82f3 0xe5c46d829b02f2 0x97414180b9122e 0x248413989aa82f3) (w 0x23aa1cbc25d02f2 0x31ac1758bd9040a 0x13ec23c878b0e92 0xe2c1cb88db019e)) (q (w 0xa0c0bc89210346 0x5e61398dc104ba 0xaf41a542058656 0x238212ec20502f2) (w 0xc23a42dd85ba 0x1fbc15382a51442 0x13a43ad81df0f2e 0x30c1438a30854b)))) (q (q (q (w 0x15c4494829b0736 0xa9e331867110f2 0x31cc252804f1171 0x974153860b11be) (w 0xa1c0bc85e904e6 0x34ec467404f9236 0x5e448e88e1046e 0x17a402786b1040a)) (q (w 0x30c0d18928809f 0x9cc4d589288347 0x1ac40bc81a3009e 0x17a4426404f8bd2) (w 0xcae14d81de854f 0x23821a5c6b111fd 0x17a41a5832b0d62 0x36ca195c04f02f2))) (q (q (w 0x5e419580c3015a 0x24c099801e8657 0x17a41a58baf0922 0x2f3a00fc8a310e6) (w 0xe6c1d38477023a 0xbec29084470eaa 0xb8c1d2800a8697 0xe9c08e8da105c2)) (q (w 0xe2e17d875508fe 0x4e40bd80e702d1 0x1c5c1c584470a56 0x2b41a584f30dc6) (w 0x1e841c7846b003e 0x1ea43bc8a210ec2 0x1fbc3f487f30f02 0x21cc45182430cea))))) (q (q (q (q (w 0x17a42f885ef0d62 0x1ac448e401f8d0a 0xa9c2f4832b003e 0x5e4102825d009e) (w 0x7c35883f2803f 0x7e02785e910d2 0x23fa09cc2bd07e5 0x4e42af82a5000a)) (q (w 0x4b44708d8f107a 0x5e412e804f003e 0x19c4280401f857a 0x7c007825d1252) (w 0x28d4470404f82f2 0x7c007817904e6 0xa6c3ae83808273 0x5e400f800f0272))) (q (q (w 0x23fc0568d2e803f 0x16dc34286870976 0x238209cc91d1246 0x233c34182fb0246) (w 0x1f7a0b4c75d0902 0x163446783670ce2 0x5ec2da816882f7 0x4e4494891d1246)) (q (w 0x5a61c288ba8273 0x5ee3d689b914e2 0x24744918a790345 0x24a20d1c1391216) (w 0x816485892314f2 0x8dc467817b1605 0x242c13d891d1246 0x247409c81a3040a)))) (q (q (q (w 0x4e462f87ee8273 0x1ba0bdc91d1246 0x352c3d5838f088e 0x23fc5de88bb090e) (w 0x1e843f78779000a 0x242c49481390fe6 0x233a037c17b119e 0x233a0bdcb030eba)) (q (w 0x5ec49141a39606 0x4e43f787a9123a 0x8dc0d1406f80de 0x4e43f787a900de) (w 0x191a037c923123a 0x32a416e4139849e 0xbb40e280dd00da 0x1ba0bdc8cf11c2))) (q (q (w 0x24a42178671171e 0x5c037417b82f6 0x355c4944017885e 0x1ee41cd87308347) (w 0x5ec18680170346 0x10c47088cf0abe 0x260c60440179176 0x10c06383a7079a)) (q (w 0x117c249898f0572 0x173a063c5810902 0xebc25d873b1372 0x29b40d788ff1176) (w 0x2c7449488cf015a 0x5ee47084810b02 0xd4450e81ad0a09 0x1ccc06784bb02ce)))))) (q (q (q (q (q (w 0x22ec01286430e06 0x1b45368337131a 0x23840bd829b05da 0x24a428e88a310e6) (w 0x6bc2408581163a 0x12042c080f1119e 0x29b40788016804b 0x5e01289150902)) (q (w 0x233c49482810345 0x5ee4708923004a 0x6244ec816f13e5 0xcc419b837100da) (w 0xf447f84bb0d1a 0x17044af82fb0fe2 0x188c49480a902f6 0x161c0378923004a))) (q (q (w 0x6144364017802e 0x2a62a988e0804b 0x2de0368337016d 0x23fa0bdc1fd0fdd) (w 0x212403680ad01d2 0xbcc00b890b1252 0xe2074c923119e 0x5c074812b1356)) (q (w 0x22ec1798581035e 0x2344ec4039919e 0x287447f82fb011b 0xa6c3ba80ad11c2) (w 0x24a405981ab01ba 0x22ec1798039085e 0x233c0d780171216 0x24a41218ac08073)))) (q (q (q (w 0xe424983851246 0xe646781af002e 0x1c84383815b107d 0xe844c38a1d12be) (w 0x1de41ca83930276 0x287c3ba877b0efe 0x2ef424b8baf0542 0x22ec17980b30172)) (q (w 0x9ec47f81af0926 0x228c48a890b007a 0x7d2059c873107a 0x2cc49140e982f6) (w 0xf447f81af01d2 0xe140a440b39216 0x2cc494890b04f6 0x233c01c803d002e))) (q (q (w 0x3a43ed80dc81d3 0x2cc494842f00de 0x1be46780170072 0x24a403782f302d1) (w 0xe400b88cf0166 0x14843e88474802f 0x236a01cc469071e 0x1be14188f904e2)) (q (w 0x1ed4059c60b129d 0xf62060cbaf0182 0x1d9c40583f50726 0xf242fc815f1266) (w 0x1fa44d686a50d52 0x3a624885c10d0e 0x5e46b78aef0871 0x56e24380388293))))) (q (q (q (q (w 0x184c2d5821f1735 0x230404b88e282d3 0x36846f582e2812f 0x1a5c4a5869a82f3) (w 0x1124275852082f7 0x7f609283288347 0x22ec05c82ef016d 0x10bc49480ad01ba)) (q (w 0x58423740b78186 0x1c244a383f90806 0x228a06ec6d70db2 0xbbc453416183da) (w 0x14da102c76f117a 0xa5c64d807b00ee 0x18941bb421f86e6 0x19520a6c6b1029a))) (q (q (w 0x20d449a424f88be 0x234478425d90d6 0xf445288ff0152 0x23650e8017060a) (w 0x238417280b7175d 0x369400b89d50c02 0x1de44dc87ef011a 0x22ec48581ab0eea)) (q (w 0x8dc1218929090e 0x163400b408d802e 0x23429a80168153 0x5e00b875d0152) (w 0x223a046c28f00bd 0x1492054c1850a76 0x2d8c47e40b7973a 0x9c62c0889a8487)))) (q (q (q (w 0x514333832903dd 0x26ec02f8b870d3a 0x16a432a8523080e 0x152430685d10b56) (w 0x9ce0de84dc83df 0x21fc43b829b10f9 0xbac183888b110e 0x31ac311812b1356)) (q (w 0x137213dc2711136 0x2040f9428184e2 0x19da141c1af010a 0x25e42d58b71023e) (w 0x1c7453f8883065a 0x152414081bd0506 0x1c72140c2710c1a 0x404141888314fe))) (q (q (w 0x13744bc8389037a 0x2522152c271089a 0x1c7453f88830686 0xa9c1398282854f) (w 0x9c42a482a50502 0x2a0c44342738c1a 0x1c744e5889b015a 0xcc426e81bd0506)) (q (w 0xc7c138827b113e 0x9cc125827109ba 0xa065ba816e8497 0x226c05682fb13b2) (w 0x1c7453f888313e6 0x9c426e81bd0506 0x1374015819b03ca 0x9cc138854903d6)))))))) (q (q (q (q (q (q (w 0x167c43f424b8496 0x220c17582ed037a 0x1c7c53f8c4903e6 0x21404087cd0f96) (w 0x225c2e08649035e 0x227c04280870496 0x16d432241f384f6 0x7c04280870497)) (q (w 0x11403083c10c72 0x11c032804900c6 0x220c056888684e3 0x1c043bb8a7f14d2) (w 0x29b443b80b901e6 0x3ce2bd80810106 0x9ce2608aeb0c1d 0x21dc13980f91115))) (q (q (w 0x317c3e640f985e6 0x225c00f864504f7 0x3e4042808701e6 0x1840f983c10b72) (w 0x1940248063008a 0x9cc44540f3808e 0x1841e085b901e6 0x1940248063008a)) (q (w 0x9c2079c1f3008e 0x11403083c104f6 0x11c032804900c6 0x227c217889703e6) (w 0x92a079c89b01e6 0x227c2178897003e 0x1c7c4f687cd14c6 0x21404380d70e3a)))) (q (q (q (w 0x18c02280610782 0x35e02380650092 0x124c43b82f3069d 0x20c01e88870976) (w 0x1f2a07cc0f30102 0x21c2e08649021e 0x222c350872d010a 0x26240b080f9112e)) (q (w 0x194022804901e6 0x225c0308063008e 0x3c0b0410f81f2 0x1240798989021e) (w 0x18c0238065008a 0x3e607c889700c2 0x4e2087c03d110d 0x2162f98085010e))) (q (q (w 0xbac0d78b8f01ad 0x3e444f86710cfe 0x16cc5bf40d78902 0x7ac3168ae71106) (w 0x17cc62687cd0f52 0x3e444f842f112e 0x11402480f31312 0x184031804700ca)) (q (w 0x21c259852a81e7 0x31343e987a10106 0x35c445842f112e 0x3e444f80f30e5a) (w 0x35e07988a3057a 0x20404184b3069d 0x35e06b889a8103 0x139c35984f11145))))) (q (q (q (q (w 0x1c6038805e81e7 0x26ea07cc3031835 0x4e611983bb0bb6 0x20207cc29501f1) (w 0x4dc131887f05de 0x228c007888b0e5a 0x20644d80d710f6 0x35c43d83051135)) (q (w 0x21ec44d858318d6 0x2ee43d5416181ae 0xb5c43b8a6d1116 0x226c2c180870976) (w 0x227c04080d710f6 0x222a0f9c29b02c2 0x1c0c519887714da 0x29fc19b83550ff6))) (q (q (w 0x7cc44380ad1106 0x35c43d889b0b06 0x2060b0889f0102 0x226c040813710fd) (w 0x21fa040c0d710f6 0x1d7443d41379476 0x4da0b0c89b01ae 0x58444580f30a52)) (q (w 0x35c43d8083010e 0x35c131889b0ce2 0x2040428988826f 0x11c03280450092) (w 0x11644b806100c6 0x228a023c0d704c5 0x11c44d800f05ae 0x21fc17f86828093)))) (q (q (q (w 0x226c06b887b0092 0x21ec2c480448093 0x228c024889b01ae 0x227c25d889b001e) (w 0x11644d8481026e 0x12d429384210f3d 0x21c022888b01e6 0x11c09b889f0106)) (q (w 0x11644d8081021e 0x16aa023c4c9177d 0x5aa024c7e70d4e 0x234c05c806189f6) (w 0xcec08a40639152 0x1c35240658d16 0x20603683111276 0xecc32e4083815a))) (q (q (w 0x183440a844d052a 0xdf2042c3050b06 0x1d842aa8087891e 0x1fbc3f487e10ef2) (w 0xcc424e868b00c6 0x4845d7860b0652 0x16ac1e7831f015a 0x180433380170b52)) (q (w 0x19c455d83e50146 0x7541d3839b0eba 0x35e2c185490ae6 0x127403186cb0fc1) (w 0x182c09083290662 0x16c461c831f175e 0x16cc3b585e7081a 0x124108828f01ae)))))) (q (q (q (q (w 0x199400b857303aa 0x28c30083050cce 0x2142c183e50a92 0xe6c3ae86711576) (w 0x182c0944049874e 0x16843b58c39175e 0x21a031c5e90b66 0x1a943fd80b30f12)) (q (w 0xf3c0418baf0c16 0x3ac0cc80630b5e 0x17a42b7820f041a 0x199400b83b90092) (w 0x152405186010cce 0x1d7455d808507ca 0xc143418b510ce2 0x7d43e440498b06))) (q (q (w 0x1de44e5837d12ce 0x1a943fe87fb0166 0x2b45d7860b00fa 0x1242b885e90102) (w 0x5c2a4858316a2 0x1d7455d80850c02 0x2fb42d640498ce2 0x10bc47d40638c16)) (q (w 0x15f40f7408191f2 0x21e2c58ce48107 0x8fc09e846701b9 0x1b3c16282c9007e) (w 0x1ccc56d81b903e2 0x1bdc395871d0e82 0x1bd453e89931372 0xa6c17681af0246)))) (q (q (w 0xfe02281c509f6 0x11e418b81630865 0x31545f380b50476 0xcd453282cb0386) (w 0x1ecc27d803f0ab2 0x2043d287330f06 0xa44c98a7f0ea2 0x20d431c86850de6)) (q (w 0x23b40d7855f053a 0xcc42c88045085e 0x2fdc4dd834507e2 0xd14476829d035e) (w 0xfe2178053124e 0xfc465858b198d 0x10bc22d80831222 0x1fc9bb0ba2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,3763473600043745951748),(2,136904902926505),(3,123157516902454),(4,1062978720179380399),(5,13825851550),(6,495452590168391718),(7,17114800353),(8,981886984288174235),(9,981891931754954907),(11,17047691390),(12,136905372663977),(13,153941828894725),(15,136905305702511),(17,136905372737720),(18,1013422078895194271),(19,8892389113699948421276),(20,15436832954),(21,1044962122311000235),(26,132507124900009),(27,873798943896756375),(28,871613163359315688313232015452),(29,844313494799525030129968545798),(30,16711991515),(31,139104396075197),(33,11275534473),(34,17),(35,22818037837),(36,1121531013162131625),(37,824257148703932567),(38,136904634532059),(39,1121528264315076719),(40,10940022933),(41,17114734827),(42,486421749064728617),(43,9335151508813493272732),(47,13691617436),(48,572025878260269076),(49,126043061615825479989117080),(50,517287690688534604377163296718142962860036),(52,311984466277931287501548421126),(53,9335133468024288764082),(54,16711630906),(55,75264487690050829558980720),(56,7527145383217088184475),(57,1117024657506951275),(58,1008926175512993846),(62,76171182081783400881848414),(63,8781713157805590405283),(64,139102851563610),(65,139104396075239),(66,1121528814138876073),(67,132507124990121),(68,309519165776039700200842985478),(69,4685981958111276548134),(70,112162065686684),(71,33249260320913305530343446),(72,208915598770267),(75,8855419042365208256602),(78,28253585433),(79,25502392349),(80,1148547663124029642),(81,8671014676765800251550),(82,106664641708183),(83,139653010489403),(84,72846488553453821007102113),(85,1121494175159656509),(86,16711901371),(88,76473229096288263702421692),(89,1725017210782171156),(91,106397868842561390946910240),(94,873787398689071253),(95,136905305038960),(96,5152356033651359807418979683541012),(97,2089179),(99,1121528813870391464),(100,572019281995980838),(101,1540284404982013977),(102,56631157612594),(104,71939646596776410562060457),(108,16711999641),(109,15704498285),(111,89620802109591),(112,107214598766743),(113,132506990731471),(114,65288783480752204265234568),(116,470971899848592925918132725612911823814662),(118,2973746),(119,136905574121625),(120,136904768684215),(122,188022998655046),(123,487305453014498292990443134969803402428420),(124,132502493905049),(125,8671014676765800210590),(126,310768716663095302),(127,1148554810620690556),(128,13020651699),(130,70427640560325262654472328),(132,1139544852452007961),(137,170428463505433),(139,873787398823321755),(142,13020618931),(144,873801142920011931),(145,7248207913),(147,986394983572717723),(149,16980582619),(150,15503646889),(151,9408888943310991188121),(152,188025011970070),(156,139104395993257),(157,1891580569482674205),(159,3991987215282222468387090580906244691193888772),(160,112162736783514),(163,1414199006632304666),(164,5111783786803968328191997549199452),(166,5172631014103618491045743609364648),(168,3858156880803727915336147895655687836254994438),(172,14094609578827983323160),(173,7140255034240141380048883360186460),(178,115463853326510728799469599),(180,72846488553454370628690076),(181,563001636575297556),(183,119857237680279),(188,8523323604744403304601),(189,1139544861915709627),(190,1148554808674148505),(191,1085479673000296607),(193,1013431976714297497),(198,1008894837821505688),(200,1523770),(201,572019281996030043),(203,70126183859674299409703065),(206,103366643736739),(207,103915862737067),(208,1085495067505172640),(209,12987016787981905911887),(211,566250962322759596926608412179355490615302),(212,1139543212446818480),(213,186925366124569),(214,22951878678),(217,115460680752311702836215902),(218,8855482113653061763208),(219,1013431426220523696),(221,196819494158383),(223,1612349146650714147),(224,186925366124612),(225,1612358492499599401),(227,136905574195383),(228,1612349146650828835),(229,1612350795918270511),(230,10846928735012546469922),(231,1085498367919579305),(232,1139547610829004987),(235,1013431976714698909),(236,8560329682881969725576),(238,131948912320607),(239,563009333559517234),(242,819750800968704162),(243,1035923583082487970),(244,6789163015433339715605),(246,69827377897575),(250,1711436585461620827),(251,7248166953),(252,138553499295917),(253,2210970832121339823367378396381188),(254,986391685037965471),(255,139104932790455),(256,9372081028507380973679),(257,188022998360095),(258,100066833662009),(260,130306960490680),(261,1022595298863129988764430729307),(271,77077876446497672640397472),(272,73753146006658947686613175),(273,71335294173751263377039523),(275,8633918497494601580698),(276,9335061410429848117417),(281,132506990682281),(283,16980582569),(286,138555110015085),(288,23891779661),(289,12618707973378721939526),(290,124523344187269095199424548),(292,8707921672961711882405),(294,139104932552872),(295,1085498367919587553),(297,8892375605648972652697),(302,614041835974208503625103327248),(303,9408924958364316131486),(304,3416099),(307,1080992565644075062),(308,1720571878760570927),(309,1121528261094211711),(320,119859116728471),(322,1053939631262097570),(323,1135030266030424159),(324,231454445961237),(325,4612194984015663161385),(328,1085497266528428201),(331,1080961229026328744),(343,1058448729051619482),(344,873801144329355414),(346,981874339568910491),(347,11437553315291949621273),(348,1121523865665274054),(351,846773498311598233),(363,572007736318287897),(364,9408920470160737034395),(365,51509674117993261889267651377434329092),(367,68725584052244),(376,4685896365526483279897),(378,25502392365),(382,9187523510279845052622),(384,77077913394049359506178201),(388,14020534404598761095264),(399,102266125508775),(400,115759333264102050484060164),(401,16711901242),(402,9372081028507381202968),(409,169328549068819),(412,1261038683667218440),(415,29319919374779631517433860),(419,17114685665),(420,77078356133926475786576055),(425,1860038329325281306),(431,4686036005155095937084),(432,563009331009093652),(433,132506252460185),(438,17114652897),(442,123707340488857),(443,123160269275287),(445,188022797148227),(449,210029673177119),(450,16980582553),(451,17114595486),(456,8523669583),(465,562164749229097569010686127702842412154884),(469,123706400776342),(470,1720444883825385569),(471,169328481959961),(472,188029844054107),(474,123159933067357),(484,210015244501039),(489,17780270328602092265278209970992627716),(495,72846488539946319787458718),(499,932356736383549611),(502,71939757254718455763452074),(510,1387141673934684185),(511,1116976276780310583),(512,126456052408487),(514,7139982644512676325432337246175324),(519,1103512766361591983),(528,231453707952153),(529,136901748514966),(530,22817767443),(533,170436516577287),(534,9335124487216131694765),(535,16980582641),(536,131956429430987),(537,193134968324319696343904960528),(539,1544765462204956694),(542,27985420379),(546,188023401357391),(549,1121519467350155433),(550,1085496718383702214),(551,1013413282063917209),(560,628946386445522133719029514414),(568,1531283802864001044),(574,1711436584051957781),(578,1080961229026320552),(580,51681006379033),(585,16712081561),(587,6174572580),(593,623994324019987178770394538170),(597,12618608874397388030046),(603,12765583799854018551837),(607,96768365944985),(610,285878490688016073626736040033316445072090396727754756),(611,208915598811213),(622,1085496718383702182),(624,23891632173),(626,6174498841),(631,9372081028507381448758),(635,8389484589),(636,188023401308239),(640,136905574113505),(644,69825297080375),(646,17114603697),(648,1630397080735154283),(649,15906218144),(650,139653010940122),(651,123160269275294),(655,846777896626626720),(657,8892402629447505428653),(662,1630372891680661578),(663,51681073487897),(671,139101912629408),(682,12544921000388525301780),(691,1085491220154384544),(692,13134568184635327643654),(693,186921540542501),(700,8560329695528366932104),(711,1080995317913796767),(719,102816686727334),(723,8855473066866287550488),(726,1531323939065397302),(738,23891681325),(739,13208985781440727531558),(740,68726725247031),(746,9335151502766045102236),(751,138554573168874),(752,508965588677738546),(762,103372529604027306975887472),(763,909835989534924979),(767,13355929156956256428111),(768,134705678049449),(771,132507192058014),(773,138553499271261),(776,132507192090782),(790,131952670662715),(791,8892402629447505420493),(792,139104933019835),(794,138549740404773),(805,100616656699542),(816,3538994),(822,127007754477737),(828,508965588677738555),(841,68726725287991),(855,14698569890),(861,14351864145614343290884),(863,14499438098204019703812),(865,14647012050793696116740),(866,14794586003383372529668),(867,14794631044877875544068),(868,1720444884227645487),(869,572025879401340998),(872,100617260679225),(878,14315015698961427202052),(879,231455587180585),(883,14351918195407746891782),(885,14610172612439680614406),(887,3473458),(888,186925366124549),(889,3448882),(890,3506226),(891,3514711),(892,9372081016405639307359),(893,6308642838),(894,6973441285741746045020),(898,563009333223710770),(899,3547417),(901,3219739),(904,1585320401322893343),(905,25569230873),(908,3252519),(914,3186987),(915,3219755),(917,3514715),(922,3416373),(923,3449141),(924,1135026961388634207),(926,3547445),(929,4612172458870365184074),(930,13245041498890372005926),(931,1013431976446263449),(932,3547447),(934,3383611),(935,552186546304760354808939077768),(937,3547451),(938,9187518994583777738920),(939,856711333598889031927948083291),(940,140195249602650),(941,1711436585126076507),(942,16711950505),(943,69826371084310),(944,3383643),(945,136905372737719),(946,3187019),(947,3219787),(949,1135039063399309484),(950,123157785346099),(951,100065759141929),(953,130857655820451),(955,3416405),(956,3449173),(958,2793522),(962,572015983461122070),(964,3416411),(967,136351656140851),(969,15533946489696734461956),(970,9372081028507381792864),(976,3514721),(977,70126220951332925597876386),(979,69293757475222517943071197891028713478),(980,3449189),(981,193520556793936),(984,38387453520365542636445737),(989,3383659),(990,3416427),(992,3481963),(993,7248240676),(994,1058449279075770522),(995,563009333223718971),(996,1531362421972631644),(999,102816619503766),(1003,495452587550982185),(1004,68726725238804),(1006,8043465014963946078263),(1008,8264825944948106559543),(1009,626469901867098513919182102682),(1013,1053937981860438183),(1014,14094370921041806483550),(1018,188022998654998),(1020,1387177408666730537),(1023,1062978719843999914),(1026,140202833862830),(1027,131406673731742),(1028,8855513644349823647967),(1029,68727060791364),(1030,169328549060628),(1031,1148549862080168160),(1035,188025011920918),(1036,1139547057717198902),(1037,12618716999269472804886),(1039,123709823778969),(1042,139104932823227),(1043,17114603694),(1044,75264118615558319829631126),(1045,127006143865001),(1046,9335137992517120098464),(1049,7221379711216800997161923629940742),(1051,2089320940643924192246723965403140),(1053,129205166956698),(1055,2194800032385321308686015562851482927395126465505192361988),(1056,8633895965198249607228),(1058,132506252443801),(1060,563012079788163113),(1063,140202766753950),(1064,572019282264465449),(1073,17114734817),(1074,1720444882952609847),(1082,13355951675504417628234),(1084,134702389231670),(1090,1144045712696983711),(1094,1044953874764980293),(1096,1139543211910054061),(1097,69520835515162494309302425),(1100,100617059377302),(1102,1135039063399334109),(1104,139103322218685),(1106,3506235),(1173,9408884439711296594073),(1174,140203773485214),(1176,68726725247001),(1177,14462598659850004201478),(1181,1720444884026351671),(1182,139104127639708),(1186,1612350796187099174),(1187,14499483139698522718212),(1193,1099007517198532786),(1194,68725651234841),(1196,51683221094468),(1199,3481957),(1200,7248314418),(1201,127005875388585),(1203,123155503644693),(1204,255039224581488759049312927748),(1207,139104597156043),(1208,1139531664621789354),(1211,1630371791967707210),(1214,1630365194897940522),(1216,1139539910891815085),(1217,14832672962),(1219,3383655),(1221,3800344561397405089812),(1222,1387177408666730532),(1224,124806852059286),(1225,3383346),(1227,2801671),(1229,15386354534256239312900),(1231,136905573990583),(1232,136904701313177),(1233,23575750731575332442406918),(1235,68726724984868),(1236,136905574121655),(1237,139104932921527),(1238,3383679),(1242,22885007428),(1244,3514709),(1245,16980213949),(1247,2089281327771039405301756061679620),(1250,60480052191273),(1251,1607845547023458345),(1252,2785285),(1253,3416445),(1254,17114734823),(1256,210015244394575),(1257,136905574195369),(1258,136905574113449),(1259,132503769047200),(1260,102816686727318),(1263,139100771770522),(1264,195721459277860),(1269,139104396091548),(1270,3416421),(1271,208915598811195),(1272,210015244525630),(1273,103366643867802),(1274,1414199006632304682),(1275,1612358493171146790),(1277,3383355),(1281,6308806711),(1282,4612100382582213328932),(1283,51681744609335),(1285,208915598811228),(1286,8781713157803040268458),(1287,5),(1288,1558298803558899738),(1289,6789194546679119134856),(1291,134702523932822),(1292,193137688850243785514731831302),(1293,195721459228713),(1294,3383639),(1295,51683221094420),(1296,3449175),(1297,68727060529188),(1298,69825498497086),(1299,17114685615),(1300,196271215050849),(1301,3137917),(1302,1071985919501590726),(1303,123156577640507),(1304,6308806706),(1305,1720444883153936439),(1308,132503769120937),(1309,136905573720233),(1310,255037108223340089959562477572),(1312,270248416993755156),(1313,1148550411701575856),(1314,68726725247026),(1317,139104597278877),(1321,846779546632339631),(1322,1067481769648562348),(1323,100617260703910),(1328,57491281268285738268900803298793144324),(1329,195721459228708),(1330,1387141673934725145),(1331,414361955399401497),(1332,186925366075412),(1334,136904768757913),(1336,22817767449),(1337,572019282264440882),(1342,3416114),(1343,3416123),(1345,208915598630972),(1346,136901748514982),(1350,129205234262179),(1352,15906611389),(1355,1139543212849496237),(1357,208915598770273),(1359,1612358492768493606),(1361,1607853793696514108),(1364,1720444884228071521),(1367,28253716516),(1369,1612358492768493638),(1373,17114685671),(1382,486421748863352873),(1383,56629546762262),(1384,1612349146650828841),(1386,1720444884228071518),(1388,1387139474911428633),(1389,188022797033497),(1390,1585336894333091920),(1391,188026622828641),(1395,23891640361),(1398,4612122919274463854624),(1403,38387564232380472663433271),(1404,1058467972988494019),(1405,2892119),(1406,22952468574),(1409,195720653922345),(1410,1711436585461702748),(1412,136905372737758),(1415,69826371108934),(1419,12483739699),(1420,1657393389933281360),(1422,139104932921560),(1428,17114734767),(1429,6174572594),(1430,8855256894083166879804),(1431,100617260621977),(1432,139103322218668),(1435,131957302050973),(1436,127005875265686),(1437,11585127268431583174682),(1438,188025011429401),(1440,14094897809208430526543),(1441,1085498367651094704),(1444,123156108107928),(1447,6789163015433339715732),(1448,16711491737),(1449,136904768422041),(1451,139104060137651),(1452,102816283992218),(1453,123707676033181),(1454,122607895969951),(1456,1711436585461702716),(1459,1720444883153903647),(1462,1067481766225600674),(1464,132507057873052),(1465,1004406083547447455),(1468,7969822195093433688212),(1469,139104597401820),(1471,139104932954299),(1472,1085497268139319472),(1474,846777896827855001),(1476,210015244476478),(1479,139104597401825),(1484,1085498367583994054),(1493,1117015867520950365),(1495,139653010899039),(1496,4563738649),(1498,62129588027433),(1499,8389402683),(1502,186923487027225),(1504,22817808461),(1508,423388948615020570),(1510,15121510078609214046209153087049875460),(1513,21103076649220553042591711637287256068),(1515,572015983461122098),(1518,13208440772759499759657),(1520,572017632124321842),(1522,4685968442362243244082),(1524,136905574113463),(1526,3416119),(1527,22817759309),(1529,1139544861915447452),(1530,414364154825424916),(1534,122608164405407),(1536,69826371108923),(1538,22817767453),(1539,22817808413),(1541,136905574113433),(1544,1071986469458731178),(1545,30789681315860),(1546,2924594),(1547,999920078253867035),(1551,8781695141208057634991),(1553,188022796804115),(1554,1117021365884412015),(1555,1085497268139327661),(1562,100617260753065),(1569,208915598680123),(1570,596759038581902315398909116508),(1571,195720653676585),(1576,1103504516601798815),(1577,22818824212),(1579,139104060407995),(1582,107900798860221099312390203),(1588,3468267139824309649433),(1589,139104932921528),(1590,1585355586030780507),(1591,16712106137),(1593,51683220971545),(1594,170849024859902946555495235588),(1596,136904768413875),(1599,6174425113),(1600,136905574113464),(1601,117572721930475793989894150),(1603,136903694680243),(1606,9335137999664952705249),(1609,123709958095001),(1615,17114603679),(1617,1148541614870200496),(1618,139100771729578),(1624,1630372891680661546),(1625,210015244632155),(1628,121508585619613),(1639,1139544862318403771),(1644,8560226107788530876568),(1650,1085498367919587497),(1652,6936818044912346136743),(1653,228704727261209),(1654,71335294344902343740719266),(1655,279253966913945625),(1660,8560118009301235474568),(1665,9408767319732370260118),(1669,9187581998793299918872),(1673,13691756731),(1679,8781695141208057634974),(1680,1878069771338784859),(1683,139104060408012),(1693,62129588068393),(1696,1139544861982818491),(1709,1144052858850607199),(1722,1144052860462170342),(1728,13577366650333441122352),(1736,9372081028504428544124),(1737,1144050660901601448),(1749,2793531),(1751,139654621560927),(1757,8707921672961711890605),(1769,1116992771669352507),(1774,1062978719843958959),(1775,106663500800151),(1782,9408848385625510125724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2195390 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c014c1fd0051 0x1a7426b802702d2 0xfc34c86670cc6 0xdca013c5d10106) (w 0x2a614988910152 0x35e2e8803f0d3a 0x229414d881911d9 0x123c3c8872b0de6)) (q (w 0x17c483814509da 0x9c04080d71662 0x1a742588639079e 0x174401f8053124e) (w 0x139445b4027885e 0x35e4ef8b2f11da 0x2f841aa832911d9 0x13b406b88dd0536))) (q (q (w 0x2cc402f8907028a 0x18e404080a90962 0x14c49386670d3a 0x9c2d486110bd2) (w 0x10bc01f86990cc6 0x16a430880290ba2 0x1a643338663004e 0x9e2e88083007e)) (q (w 0x445f080d71ba5 0x46476822f053a 0x1e441cd8a2101e9 0x41c0908491071a) (w 0x13b4008822d0652 0x377448385e90c22 0x105404085a90b5e 0x174058840b09b2)))) (q (q (q (w 0x12c4493802700b6 0x198c332866700a6 0x20c01f86990d3a 0x462e8842f0c72) (w 0x48408c83e100bd 0x20ca013c22d044a 0x12e44f687770e6a 0x11423a8a1f0f06)) (q (w 0xbc0198ace8053 0x28744cb40318062 0x14941fd81fa807f 0x1b2c0d58add0d16) (w 0xcc43784c10382 0x1e6c3f480671006 0x1dd4603887309e2 0xbac2154067808a))) (q (q (w 0x1d240338c6b1356 0x160401984750f16 0x21cc278803110be 0x364423403390b6) (w 0xcc0618857177a 0x1dd4018885f10b6 0x211c3b783388067 0x1204536884b01e2)) (q (w 0xbc37f80330eba 0xc442f8581005a 0x347a016c86b007e 0x3a2017cb2f0c0e) (w 0x1fa44d6876115aa 0x12ec2e087430d0e 0x11e2018c045005a 0xce27889f105aa))))) (q (q (q (q (w 0x3ea01fc26f0909 0x2372033c5850a92 0x20e49388ed0a12 0x298a054c78f11d9) (w 0x249448c823d1546 0x35e2418cd88163 0x3761c18afb0e21 0x2982074c04512d1)) (q (w 0x26fa075c02d008a 0x11436e40f3808a 0x3ee022894681eb 0x1b9a087c0450d8d) (w 0x1baa08ac045005a 0x24ca094c02d008a 0x1aea09bc02d008a 0xb4361413d805a))) (q (q (w 0x5a601686be82c3 0x268a0ccc02d0d89 0x11426241ab805a 0xb45e941b9805a) (w 0x11404441d5808a 0x11451e4089805a 0x114016883e83df 0xb4022883283e7)) (q (w 0xb402283a283f7 0x83e022832083fb 0x8be022802d106d 0x8ee01680451905) (w 0x8fe01680451799 0x1a6022802d00d1 0x92e022802d0ad1 0x3f6022802d01f9)))) (q (q (q (w 0x4fa131c02d0f25 0x114219413f808a 0x9c602282da84df 0x266a139c045067d) (w 0x11463a427b808a 0xb407b4283805a 0x1143d340f7808a 0xb401d42a5805a)) (q (w 0xb402281508077 0xb40228a1882a3 0x69e01681a6854f 0xaf6022802d07a5) (w 0xa2022c04504b9 0x4f407a4029805a 0x4f60cc870e805b 0x23720ccc7a10071))) (q (q (w 0xaf212ec8cb05da 0x30c47d42c9896e 0xb564838daf09d2 0x2462054c0a91325) (w 0x36c343407380e6 0x1ce00f807285b7 0x4da16ec5e91822 0x10dc06542e58ece)) (q (w 0xb941ec40cb819e 0x85c10a82bc85cb 0x4a438c81cc8623 0x232c18188b6839b) (w 0xc8646e812318fe 0xc8451382f7052d 0x23b414e837106e6 0x32e42d186b0852f)))))) (q (q (q (q (q (w 0x2fcc2ec814b052e 0x1a6c25886990b66 0x163c5fe86b4852f 0x232c4e38ae68643) (w 0x2374190818d0606 0x178c12885131bda 0x24442f585b3166e 0x82420c8919123e)) (q (w 0x144c29886b284a3 0x1752128c2511662 0xcae0618321966e 0x1a6c34c829704a1) (w 0x4342f882bc84a3 0x12dc07584910b36 0x1bbc39587c1091e 0x1a6215ec835114a))) (q (q (w 0x9441b682970656 0x82417b821e84a3 0xa5e2fb8100843f 0x23ec5bf81d11049) (w 0x3c217880e83a3 0x289c007814c8657 0x5cc0b88828829b 0x1ac42218b2904be)) (q (w 0x274c50588f884bf 0xcd653887790fde 0xcd447e830518d5 0x1c4c34543358b1a) (w 0xce619a867111fa 0x1a1c2e08a3911f1 0x2743f7830511fa 0xcd433883390662)))) (q (q (q (w 0x2745a888ac813b 0x2743ae860a813b 0x74404b409d846e 0x23e219ac09d085e) (w 0xcd447e81ed038e 0x71e00b8be911ea 0x6663bc8a210331 0x272c53e847d0aa9)) (q (w 0x31409887830eee 0x29c03682fb13b2 0x71c33888fd0c16 0x71e00b851d013a) (w 0x234c63984931159 0x14745d7860b038e 0x23e42e081228673 0x27446088fd0672))) (q (q (w 0x5c19a81c711a6 0xcd62fc8136838f 0x1d9410d800107ad 0x9fc20f80f50e4a) (w 0x360458c83f7067a 0x25f42968b0516c2 0x27b43dd87f10f96 0x2c0c27b87a512be)) (q (w 0x27446088210bda 0x74447e830d002e 0x9fe04e80c68003 0x2a7c46981bd1509) (w 0x5c13f88f517ba 0x23e450d87a5130e 0x23040e388f30002 0x23dc0e888fd013a))))) (q (q (q (q (w 0xac090800a8003 0x2ac19483a9074e 0x14042c086670f46 0x17040d789a7151a) (w 0x5c0f688f50a92 0x74447e88f90002 0x71c479809d1182 0x276414089f28057)) (q (w 0xae01580ab85f6 0x115c22e80250015 0x29f438e40258cb6 0xa6c0d781c503e2) (w 0x230405588d305da 0x15ec12741ed813a 0x9413e81ed11ea 0x9601581c711e6))) (q (q (w 0x23d41b9827d03d9 0x4308860d030a 0x7c60e388f30056 0x7c4012822b1419) (w 0x137447a40258002 0xdcc13e864f03da 0x6244eb809d19d2 0x23cc000802516e2)) (q (w 0x96055802b038e 0x174c22e85870cbd 0x1cd42e681a68057 0xa6c17682c5159a) (w 0xd9401141a7835e 0x71c47980010056 0x23e2000c0251a26 0x74447e80011446)))) (q (q (q (w 0xcc404e88c1035e 0x27404b4001804a 0x8e31c8001002e 0x5c0d3876311a5) (w 0x230447c81c711e6 0x20447e8337013a 0x6000806d0046 0x23cc000827f11e9)) (q (w 0x601188f9038e 0x23d42f48ad111a5 0x1acc4e686b104be 0x261c39e898d00da) (w 0x450d87a50f5e 0xbcc0d7842f11fa 0x2744608493115a 0x8e00086390eb2))) (q (q (w 0x2744608a291605 0x1704000800f11e6 0x9601188f711f2 0x23d40a6808911a5) (w 0x230418686b10c3e 0x1acc01188f9013a 0x5f2012c0250002 0x22b4469802b890e)) (q (w 0x1b4424895505da 0x23e404e88c1004a 0x3c342860b0046 0x4bc19540258002) (w 0xbb44568c6b11a6 0x6bc16283fd05d6 0x1cf40e8806d053a 0x230447b8b030f5e))))))) (q (q (q (q (q (q (w 0x274000802511fa 0x1a62040c02311f2 0x20419880898642 0x23f43388023001e) (w 0x1f72040c001004a 0x87c1b888d3060e 0x1a642ea85d90296 0x2dec2588023001e)) (q (w 0x139c01288fd0ce2 0x8e00080810d66 0x234c63983851159 0x26ec4b780a1029a) (w 0x12c427380231522 0x2740408b7b0d66 0x401288fd0ce2 0xea422a83ca8047))) (q (q (w 0x7e418f82dc804b 0x305c0a34081913a 0x25e3508baf09ce 0x27605a80bb0059) (w 0x2412050c14302dd 0x1c9c09b412f83ba 0x52e2518af8828f 0x1a845d78005014d)) (q (w 0x5f63508baf0646 0x3420d3ca2f00d9 0xd5449d80970bd2 0x1b453f87fb0a92) (w 0x1342c18017015a 0x25e27386b3175e 0x346024866d0441 0x25c2f480810ae5)))) (q (q (q (w 0x1d3406880071276 0x69c4f785830fd2 0x1342a486850296 0x1b453f87fb025e) (w 0x1acc00b8baf015a 0x214053408189ce 0x134056806d0102 0x13627386b3175e)) (q (w 0x5c040c4e70d65 0x89a026c04d02fa 0x3c407409780ee 0x3440a686b281a3) (w 0x16042c3858d01a3 0x182c63988b8825f 0x4bc46f800f090e 0x32c45c414b8186))) (q (q (w 0x52c33f82ed060e 0x24240618023050e 0x237c0e280ff001e 0x23342c08913025e) (w 0xddc17140cb8b1a 0x1ac433386290d66 0x31cc46f89a905f6 0x182c14380d91172)) (q (w 0x4be065800f0186 0x4bc07f80cb01dd 0x31cc4d488de81df 0x3bc45c82870c16) (w 0x3fc065800f0186 0x80404740cb825e 0x4b401e408f9226 0x17a4516804e81df))))) (q (q (q (q (w 0x486090832881ff 0x244c0e282e111bd 0xc1c46689a1190e 0x2c3a097c1bd090e) (w 0x15d42b9839b0bd2 0x24a42c08c0b0cc6 0x324489414b8196 0x1ce4000814b0193)) (q (w 0x4bc06589211252 0x32c06489288297 0x66440040c99242 0x5e40f2414d8ffa) (w 0x3fc3b9840f0752 0x53465985e9009e 0x199c484860b034e 0x3242c08c0b14da))) (q (q (w 0xc1c243812f0296 0x32c49487390002 0x120407888de809f 0x1a943af80b3019e) (w 0x32c49487390002 0xa41cd858101fe 0x4494873905e6 0x13c45c80b9119a)) (q (w 0xa6c04740b38196 0x7ea047c2f3019e 0x27b43bb8735188e 0xb8c06288170f06) (w 0x23c46f82fb190e 0xbcc05980c10902 0x233402788b90172 0x32c49480011242)))) (q (q (q (w 0x11ac1c982a4809f 0x28843bb87fd08d2 0x534352408f8f06 0xe6c45c80ff090e) (w 0x237c047824315b6 0x182c0c98913025a 0x13c2c6875d1212 0x24a449080010e72)) (q (w 0x3bc135404f8196 0x142446f40b3815a 0x32c4948d5b0166 0x30602780ad00da) (w 0x2b4065875d1b21 0x2aa027c0c1009e 0x29fc16688ef0662 0x31e417140c18e6a))) (q (q (w 0x326027858705fe 0x237c56d8d0b13a5 0x23c40d80c50192 0x402786391252) (w 0x32c48486f90c16 0x3da064c1eb007a 0x261c50e83a1167a 0x2e463f8775143e)) (q (w 0x124c41c88b90f92 0x233431a84970726 0x244c02789290192 0x32c48486f90c16) (w 0xe6c4c540c9807a 0xae4466863511be 0x22e405c801901e2 0x324249845f0902)))))) (q (q (q (q (q (w 0x6602785871226 0x31ca063c75d018d 0x180400288df0c16 0x124c45c89d3010a) (w 0x13c06580c71ab6 0xbc413940058032 0x3143c1881a810b 0x23bc05689d90182)) (q (w 0x237c17d8c13053a 0x233431a82f3010a 0x31c4848d5b000a 0x20e424988b90172) (w 0x32c02780191252 0x243c69d890c800b 0x1ab200cc8d7118a 0x2c0c3d289ad09f6))) (q (q (w 0x2e3c00f8001002e 0x19c4280803d001e 0x13ec00b404f885e 0x140401e800f0002) (w 0x22f414d8be10ce2 0x2e3c00f8017009e 0x12040078b1d0b1a 0x2362000c42f0ce2)) (q (w 0x5c00088c70f62 0xbac5c78019003e 0x3c58e858d0cfe 0x10bc33885010902) (w 0x71414d87448003 0x245c46488db17ba 0x2e3c00c80170002 0x2c742c6867f05d6)))) (q (q (q (w 0x19c42808481001e 0x31745664001885e 0x236413388bd15ce 0x1b458b835511b6) (w 0x2e3c00f8001049a 0x16340078017085e 0x120433f82eb163a 0x58439440018ce2)) (q (w 0x12040ff80008033 0x13fc09b401f800a 0xaac18981690d5a 0x26a417d8a16809f) (w 0x124c4578adb11aa 0x11e4060c0c50b0e 0x2b40368a7f0f06 0x30440b40c9809a))) (q (q (w 0x1dd44e68a1d002e 0x134249896714d2 0x108a060c0c90046 0x264c23c876d018a) (w 0x29c446a8775143a 0x124c02688af0fc2 0x306060803d076a 0x6cc3fd89cb0611)) (q (w 0x24142e0804d0166 0x3040618017015a 0x17042e488d48167 0x2cc1da80c1120a) (w 0x24c445740c981e2 0x2cc1da80c9090e 0x2ce06089050b82 0x1fbc4f082bb0d19))))) (q (q (q (q (w 0x1dec3bc899312be 0x22ba064c5c10eea 0x24140648a710056 0x48c46a402b8182) (w 0x230c48285c10056 0x30434287950b1a 0x2cc2c0803d076a 0x272c0fa85f48057)) (q (w 0x2ce3fe87fb1442 0x134432815b0b59 0x1e743c1858d0982 0x1fbc3bc8a7f0ff6) (w 0x1b401580171886 0x1fec3bc80628183 0x31142f486a50ffa 0x1a1426082950926))) (q (q (w 0x2b401184ed0b1a 0x18e01580170182 0x23c53e879d0071 0xb5c01d85a7090e) (w 0x130403184ef0536 0x8c276858d0d0a 0xac00b80c1015a 0x130434281488073)) (q (w 0x12433e40cb8056 0x163418280630196 0x304056802309da 0xe601c802b002e) (w 0x7942a4819b07d9 0x36c00484dd0c1a 0xea41d386cb0b66 0xcc0ef40498736)))) (q (q (q (w 0x1de451089ad0b5a 0x36c16d87ef0fd2 0x2b40118049089a 0x130424980a700da) (w 0x160401c802b002e 0x17a437e83268067 0x15c42ba82b30336 0x2fa024c5490f46)) (q (w 0x1fec05989cb03ea 0xcc0d380ad0046 0x18e01580170072 0x15cc1f6822b03c9) (w 0x18c35287ed0bd2 0x2b402483a9074e 0xcc0658549034e 0xac00b84c1009a))) (q (q (w 0xc92019c5810072 0x13bc14d84c118fe 0xc405f40498d0a 0xf401184ed0092) (w 0x10f43fd4049802e 0xca407080a480c7 0x17c005811902ea 0x2a3432a845b08aa)) (q (w 0x29634382db0b66 0x2d045b382630251 0x1de43d085ad1392 0x13b41e487ef0fe6) (w 0xdac0bf800a8167 0x1954052845b08aa 0x1a1c54185b30662 0x3114149828d0166)))))))) (q (q (q (q (q (q (q (w 0x1b403186a50bd2 0x13b42608493014e 0x1242c380170046 0xf428a802b0072) (w 0x4cc08840338066 0x2edc01540398126 0x57c21482a68093 0x1aa41e4848f0922)) (q (w 0xd7c3f489ad0ec2 0xb3c05583311506 0x13b403680ad0046 0x12403680ad0046) (w 0xcc01580170982 0x1acc628884e8067 0x28ec2c380d08093 0xbec02482fb0cfa))) (q (q (w 0x1d52052c03300c7 0x12464040b38736 0x29601980a505f6 0x1fbc3bc86930b59) (w 0x29401584c11536 0xcc55d80db01b2 0xccc60381f28183 0x1cf43ba83950406)) (q (w 0x1c743c187b312be 0x19844c98b2b0742 0x280c0d78a7d0dde 0x814065c29b019a) (w 0x22c440880d1914e 0x130406840d99152 0x294454804d0056 0x34640880c11162)))) (q (q (q (w 0x290c3598b5d0a2d 0x7d403e8295060a 0x3442c686f30fde 0xac34288a90536) (w 0x13401980c30046 0x2d7440340d1814a 0x1f414a86b30d62 0x130418286850192)) (q (w 0xac5de804d014a 0xcc061802301a2 0xe7c079856280fb 0x111461188bd0193) (w 0x201c0aa8adb143e 0x6c35886b30bd2 0x12ac248807d040a 0x261c50e87610e0e))) (q (q (w 0x2e45de87750efe 0x30c011802b0982 0x294060804d0066 0x4ec032401b81a2) (w 0xbb406540658fde 0x6c24980be80fb 0xe414f813c8037 0xdec0ab86f3176e)) (q (w 0x10943fa84910a4a 0x1e84378846b0382 0x1fcc3bc8a210ec2 0x13040fa87ef0fd2) (w 0x8c015804d0036 0x1faa00dc0330186 0xd0c0b7832f04ea 0x2ac17182e10682))))) (q (q (q (q (w 0x79a015c66705f6 0xd0c0b7883b055e 0xbec05582e305c2 0xae421f82fc8067) (w 0x161c22f80c71612 0xc627d8030809b 0x3c011801700de 0x1604019406f8036)) (q (w 0x267c15680f10056 0x134037875d0902 0x18b2015c01b015a 0x6c00780170eba) (w 0x6c026802b00da 0xae1aa8cee8037 0x113a019c1610ed1 0x2a5c598404d852a))) (q (q (w 0x2961818b8480df 0x2ae00d887918dd 0x237a05fc01b10f1 0x7a060c01b046e) (w 0xe3c05940c78036 0x2e40d7855b0052 0x257c3ce87ab088e 0x1dbc538877b0eee)) (q (w 0x1d446980c1117a 0x22a446a88df0256 0x6c00f80070156 0x16b46d588d0800f) (w 0xf403a80bf0c62 0x6c46f801f0156 0x6ec0e64007800e 0x8ac00540298aca)))) (q (q (q (w 0x2ae00d800480eb 0x232059c0a1064d 0x26ec29f836f0312 0x1c2046c2f708b2) (w 0x9c00583dd07ce 0x27aa013c22b044a 0x1c6037869d03ae 0x32346938653036d)) (q (w 0x19445ad40bf88ba 0x2fe03880bf13d6 0x176c2a183690cb5 0x2fc4dd84d908ba) (w 0x27ac4dd8b5a817f 0x5e2060c64d0bb6 0xcba065c2f9055a 0xab419380a18142))) (q (q (w 0x58c0b3847881a3 0xb9c0b9838681c3 0x50c15a40ef83b6 0x3ce11d893a81e3) (w 0x1ac440381710fc5 0x2d5a07bc3450d66 0x201c5b98bfd0c9a 0x3fe1a286b30d62)) (q (w 0x582011c02311f5 0xcc1eb41298542 0x1fe2a8807e8067 0xb61ea83d10059) (w 0x254a095c017124d 0x2840ce412f855a 0x112c12640a18336 0x31c055867102f6)))))) (q (q (q (q (q (w 0x31c1a28088818f 0x10bc338801f015a 0x86a056c01b000a 0xc442cc40c7828e) (w 0x30c011413d8b36 0x51e28480068287 0x1b200fc01f014d 0x2ebc00b80ad028e)) (q (w 0x60558001007a 0x19c428089d5014d 0x405580ad00da 0x16344d580aa8003) (w 0x2ac342801e802f 0x400b80ad00da 0xb3c08480d88003 0x12c43f080178ce2))) (q (q (w 0xc143388abb16f6 0x3c00d800518d6 0x14bc5da88a6803f 0xcc459682cf1082) (w 0x31ac182801f0112 0x6c0028671085e 0xa8c167800f0186 0x2d4a002c0ad00da)) (q (w 0x204002401b860e 0x12cc00b40058036 0x30c0118109115e 0xe1400780810ce2) (w 0x142c0858d0156 0x160403140058002 0x12417d800f0cfa 0x3c002800705f6)))) (q (q (q (w 0xb9424740018002 0x1cac1ca81cb128a 0x2cac06a82d30f66 0x1bec53e86f5045e) (w 0x2a002c0cd0966 0x449240078c3a 0x5e0808120801f 0x6e19380f1065d)) (q (w 0x29f409d809b0059 0x3484248848f0b7e 0x11e43c18a210f12 0x24645d582d5120e) (w 0x40618023106a 0x5ba00fc18f018a 0xb6113823100b2 0x241a01ec459078d))) (q (q (w 0x249448c88cb0516 0xb405940598002 0x9dc068402d844e 0xab406186b11a06) (w 0x79a031c07700f6 0x18c15682e90f9e 0x232c0d780b080db 0xb64431800f1756)) (q (w 0x74c197801b0662 0x30c036819b033a 0x6e00082ad05d2 0x1d6c27383530fd1) (w 0x18544838bab0d72 0x4061802310c6 0x8c402805880db 0x1b448f81db0186))))) (q (q (q (q (w 0x89c0838925047a 0xab417481e31672 0x6e35980010036 0x3c031801f0059) (w 0x6c43182ad0186 0x295c4138058803f 0x28400f8023123e 0xab400d8063005a)) (q (w 0x123a00dc0010186 0x8c16a89251756 0x23b200fc0010186 0xb600088dd07fe) (w 0xf3c37a872b091d 0x2646118bc880b3 0x4488406388f2 0x1de00088b680db))) (q (q (w 0x247a040c0010ce5 0x446e40898002 0x286000830a8137 0x241a053c0011231) (w 0x446540ab8002 0x2c60008d92815b 0x8f2059c0011ae9 0x42e340c38002)) (q (w 0x20e0008082819b 0xaf2022c0010089 0x405440d18002 0x36600082508153) (w 0x972078c00105a9 0x461241098002 0x48625380228003 0x9a09dc0530035)))) (q (q (q (w 0x2a441044027845a 0x962be8024828f 0xa0a07fc86301fd 0x161412940218042) (w 0x28e2a480a28293 0xf0a035c2ad00d5 0x7404e40d781ae 0x27617c8892803b)) (q (w 0x212017c57d005d 0x2aec00d408589e2 0x66c13a81e713be 0x1f3c15682e9065e) (w 0x53635780228297 0x8a0abc3e30045 0xfa4011415b87d6 0x58e267802282c3))) (q (q (w 0x8a0b3c4d10045 0x141c011416989a6 0x5e6285802282df 0x8a0bdc4d50045) (w 0x47c0114125824a 0x46e08d8022823f 0x8a0bec49f0045 0x49c011417f89ae)) (q (w 0x6662548022824f 0x4a011c4ad0045 0x122c15a40138916 0x69e24584de8337) (w 0x23a0d9c48b09c5 0xa74520408f89f6 0x29c2da8088836f 0x1244154823e8377))))))) (q (q (q (q (q (q (w 0x25620e0c78914fa 0x123a0e3c39f0726 0x7063c481c107aa 0x6f4074864b0135) (w 0x1ecc2f48a0f0ac6 0xe7c23c80c509f2 0x50c078878308ea 0x3a60dd861500da)) (q (w 0x544083818f012d 0x124414c8191012a 0x29f40e0846b08d2 0x29c50787770f12) (w 0x32405640958286 0x3a423a806309f2 0x55404a87830f66 0x185430d806d0016))) (q (q (w 0x3c450785e90c3a 0x29c0dd85bd0b76 0x1ac405581430966 0x25658b8be480c7) (w 0x25e18d85970929 0xc6c18b810b03a9 0xd64164848e8193 0x1bcc5f0879106ae)) (q (w 0x301c0ea40e98966 0x1bdc0558a0f088a 0x1b44528be11372 0x4ac2dd829d0002) (w 0x605385bd00c6 0x54609585090135 0x5562ca8be10255 0x1a6434b817b1375)))) (q (q (q (w 0x7541ce801c8383 0x26e439e8c070596 0x28c40d788a50cc2 0x7043338963015a) (w 0x8640aa830f01d2 0x2ac50785b30b2a 0x54409585bd0b76 0x301c21381d481d3)) (q (w 0x2f843df89b90b3a 0x283c51886f3114a 0x16f42dd812b0156 0x57418e415581d2) (w 0x11e407d81d5026e 0x1d444dc86f7180e 0x180c30286f3114a 0x2ac50780e902aa))) (q (q (w 0x409585bd0b76 0x29c0618063053a 0x494194400181e2 0x18640a481e481d3) (w 0x38c0c7802f0aea 0x8403b857d1732 0x301c2348a71084a 0x315c0e084b10cc6)) (q (w 0x264c1cd877516ae 0x2ac2d980f11462 0x29c0dd80c30b7a 0x1ab2017c0010322) (w 0x164c049811102be 0x1e443fe848f0922 0x4cc087870f0de6 0x11ac37987910922))))) (q (q (q (q (w 0x13b42de85bb141e 0x2ac3be84b30256 0x40538063005e 0x24e0788bd6805f) (w 0xbc09580a700da 0x8a4230402f80c6 0x17a087cb57052a 0x674142411182f6)) (q (w 0xc9c2cf8a5306de 0x5ec27684908267 0x1dd4123876100be 0x1dc5a48a7106e6) (w 0x514193813305f2 0xa6c04d89df020e 0xa641a28c570962 0x4ac0008191005e))) (q (q (w 0x2ac2d980c300c6 0x64400d809a8003 0x5fc088402f8536 0x31e13280c680c7) (w 0x3d435684fd0229 0x4340858595042e 0x1d443fe8319062e 0x1ff42ca893a8217)) (q (w 0x120c18041118de6 0x4ac089807708be 0x19843a485b30222 0x2cc41498ca28223) (w 0x3cc09541138d3a 0x43419880f50226 0x44418e8317026a 0x16f42dd8a0f0b66)))) (q (q (q (w 0x1bcc3fe86610ea6 0xd54431812a81e7 0x662079c0f30223 0x16540838be109ce) (w 0x19843a983171676 0x4ac332869d0662 0x3cc0a181c102ce 0x26c05385b30222)) (q (w 0x40dd8b170322 0x446177807681e7 0xeba079c0f30185 0x62c03b80b908e2) (w 0x264c3ba873306e6 0x12c4598829b0526 0x16cc1a2869d0376 0x36c007809b0002))) (q (q (w 0x5bc2a140db81e6 0x6142b340f388ae 0x9e432d411382f2 0x76c3254135851a) (w 0x199c36881b6828b 0x117426c81350d2e 0xcc41a289bb0322 0xa341ba80770172)) (q (w 0x14c41498372826b 0x25a0aac69d1662 0x5bc064810b062a 0x6da04bc4e7083a) (w 0x314403b82eb0172 0x4d404b800b165e 0x1bcc39586670ea6 0xa7445286970cc2)))))) (q (q (q (q (q (w 0xd144dd819109b2 0x16f409581550662 0x16cc06188630b76 0x406d80a7141e) (w 0x1dc53280ac812f 0x13642a1818b0466 0x30c19889bb08ba 0x16cc14e89fb0e66)) (q (w 0x30a064c0970002 0x3260648191068a 0x42e0b1816900bd 0x2cc414980c906e5) (w 0xac209ac0010186 0x4c10e81e71bbe 0x6444ef8ca50336 0x6bc6098299053a))) (q (q (w 0xbac17b80ad0172 0x1dc038860706de 0x4d40c2818b0a76 0x59c59884db0526) (w 0x25c00080db0186 0x1a7406140018192 0x606485b30002 0x47c01140718376)) (q (w 0x27ac4dd80a4812f 0x2cc42a340a58bb6 0x11541ef81968187 0x1ee2c5829500f6) (w 0x9e40cb86170291 0x32607c858b052a 0x36e081874f0a81 0x48207cc1570241)))) (q (q (q (w 0x16a2081c16102de 0x2e04003412182c2 0x113a003c29519ca 0x8a09ac28f04ae) (w 0x54c0a680bd02b6 0x30a011c11f0f8a 0x2f609a85e30826 0x1504548851f0ed5)) (q (w 0x120c1d580e502e6 0x4c209ac0410316 0x1e0c3fd89f105a2 0x61c0bf80228263) (w 0xa6c53e81308047 0x4c604d812b0156 0x2f60c580bd0bbd 0x62c5c7869101b5))) (q (q (w 0x120c05e813502a7 0x1041758131026b 0x10409a41318212 0x11ac06281e8826b) (w 0x50c0aac4b308f2 0x1e7c3ba878318da 0x3c4379899314fa 0x4d4055809b0536)) (q (w 0x4c40a182eb0212 0x4d6522800e8263 0x842088c1110135 0x1042c58cf904aa) (w 0x29614a80a482bb 0x444098829502b9 0x1572098c2eb0212 0xd740dc415f8586))))) (q (q (q (q (w 0x324043416386b6 0x960128148810f 0x113c34e828f1661 0x52403c807a8193) (w 0x1524310812080f7 0x1a942fc81aa8243 0x1a920a4c6c916ce 0x5a63648b67066a)) (q (w 0x5a0b7c5fb0669 0x56c0ab800b1a26 0x152403f85a902c2 0x3a400540178012) (w 0x5c00486670c42 0x502004c3451a82 0x1fe1128dbb02fa 0x26ea074c07112c1))) (q (q (w 0x324450881f08b2 0x50607881508193 0x264c10a81b10489 0x12fc259827d01a2) (w 0x29c03881410286 0x2ac044809b0536 0x1a741a281910662 0x42409880c901e2)) (q (w 0xc7c10640d18222 0x5062a482490b5e 0x16140ec800b01a2 0x1a741a2804105d6) (w 0x44409880c90862 0x41410640d18212 0x16bc676840100a2 0x1045bd86630492)))) (q (q (q (w 0x1a741a2805d00b6 0x1ac42c78516820b 0x64457b812b0d66 0x17ac038869d068a) (w 0x546053806d0112 0x26c17580d1020a 0x324218844700ba 0x114408481110262)) (q (w 0x3240a8809a820b 0x54609881090222 0x5445bd86631bb9 0x34408281810016) (w 0x324223843108a2 0x17408481110262 0x1cac078848e81a3 0x2ac0ab84b3114a))) (q (q (w 0x3b443a4105879e 0x1b408280a700e2 0x324044809b0536 0xd140c881090222) (w 0x34420d83cf0d3a 0x280c04d41058262 0xf1c078839b02a3 0x32402081050b0a)) (q (w 0x34409881090222 0x1e940af846c81a3 0x1c445289931372 0xa6c17585850282) (w 0x44409880410136 0x3a2082c1910212 0x2de2074c09b0536 0x83410383bd06d2))))))))) (q (q (q (q (q (q (q (q (w 0x16bc676840100a2 0x3a45bd86630492 0x3441c78409020a 0x424088804105d6) (w 0x1a741a2805d00b6 0xe8400240518262 0x3c437d8a0305a2 0x26c14d8a0f00da)) (q (w 0x4c406480ab0112 0x1440bd81090222 0x6441aa8a24800b 0xdc435983450256) (w 0x6040578b4f06ee 0x3c41cd800b143e 0x16140ec83c70af2 0x12c42088415000a))) (q (q (w 0x10404d82eb00a2 0x44409880c90156 0x100450940058212 0xa6c53980a680a3) (w 0x23c3fa405b8136 0x61c0a78b4f018a 0x17625880ab034e 0x76409082bf0015)) (q (w 0xcb2057c0410b0a 0x1fc335854f024e 0x2bc041805101a3 0xbac078805b0446) (w 0x4c406480410112 0xa3c35089bb0222 0x424002817f00be 0x4c406482eb00ba)))) (q (q (q (w 0x14600281090222 0x2d3c06280f10df5 0x50c0d38187029e 0x144095405b8192) (w 0x26c14d82eb00b6 0x1408481110262 0x4c400289bb0d3a 0x1a2c5158148800b)) (q (w 0x11ac60382c115da 0x39c04d84c10076 0x1400780890222 0xa6c09a40518156) (w 0x2242e080050136 0x60a02dc005001e 0x3940b9805b0962 0x1440c584830756))) (q (q (w 0x444084804105d6 0x44464980f080a3 0x16c258805109ce 0x143c22c874680a3) (w 0x36c072814f0366 0x1040c5848316f2 0x1e74032405b8286 0x1dd43bb8779143a)) (q (w 0x5dc3c1815480bb 0xb043458aed1396 0x39c078805d14d2 0x3c25d8089141e) (w 0x4ac02d80ab0286 0xbac084811100a2 0x162c0034005800a 0x442003c295097e))))) (q (q (q (q (w 0x4240028131010e 0x17cc00b806c800b 0x5e2f4808900e6 0xb8417482f901bd) (w 0x5600a810103c2 0xa6c056882b0135 0x6443d486f31606 0x1cc5548c010ffa)) (q (w 0x1462c880890256 0x16e22e84d9103d 0x20b417c89c50135 0x13405688450316) (w 0x1362fe805b1376 0x26c02789df0321 0x70c5ee81bf0b36 0x1e944d689870f76))) (q (q (w 0x155c4b083790026 0x11041e2838f1306 0x16440388a0f083a 0x32940c840138bfa) (w 0xa641bf804f00b7 0x6fc2cc859b0bfe 0x261c3dd89931566 0x6942ac87a5135a)) (q (w 0x18dc12d827704b2 0x22141b985390026 0x1bc26d82930bba 0x283c0b38b311142) (w 0x17f4350859100e2 0x4e402180ad08be 0x642009c06d009a 0x315c179833100aa)))) (q (q (q (w 0x13e09c80ad0d3a 0x144202ac29d0321 0x2b9c3d289710f76 0x4e405685fd00aa) (w 0x1dc02789eb069a 0x2f5c2c88071009a 0x13c4f581d709ce 0x1644038845f0026)) (q (w 0x4e036804d00ee 0x2b42c8807103ed 0x2cc42ee845f0522 0x86c1bf8018809b) (w 0x70c55985990b36 0x2b9c3d289870f76 0x283c186829f0542 0x1542fe859100e2))) (q (q (w 0x117c14880ad009a 0x6659885dd046a 0x117c59885dd184d 0x6600c806d0afa) (w 0x13604d80950321 0x166c09e84bd01d5 0x2f843e0879106b2 0x1c450786ef0de6)) (q (w 0xa7c094404f8b22 0x17659e807680ab 0x2a032c11f0f89 0x12f4602406f82f2) (w 0x842b5855a812b 0x5ec07c40218542 0x11ac01c8490815f 0x65401940398f12)))))) (q (q (q (q (q (w 0x11d42cd8599073e 0x1de451087bd1782 0xe4404c87fd0ff6 0x3c40498785075a) (w 0xe2019c0ab141e 0xe6c06b40398eee 0xe544da8bee8127 0x2fb404d40998b86)) (q (w 0x35e076859a818b 0x664693811b1279 0x24f206dc179015e 0xd1434e83290232) (w 0x2e3c33280da81bf 0x3964b1862c81b7 0xa9a073cb5b1279 0xe0c5c483c901ca))) (q (q (w 0x40a072c2cf09f6 0x3a65c7866502ce 0x39a03ac0df00e9 0x329434e82f7007e) (w 0x2e3c333834500d6 0x32945988074807f 0x1d65c786671302 0x1884229842d0185)) (q (w 0x2f2061c54900ea 0xc0c02080c902a6 0x16940808ca4817b 0x1a7c02b809702b6) (w 0x88c06840c9868a 0x24f402f8225051e 0x3461a2817f02f6 0x32402b80650299)))) (q (q (q (w 0x5840054057868a 0x24f411480df012e 0x34402b86670cca 0x15e1a280d10d3a) (w 0xe2032c4b30415 0x12cc5b381690e16 0x8e1a280228073 0x240bd807f00bd)) (q (w 0x2ba004c93d0a92 0x17c2a785a90886 0x49c0a6800b127a 0x8ac0138125023e) (w 0xab45468981194a 0x512013c34513be 0x3bc359407f95fa 0x102c4dd409785ee))) (q (q (w 0x26441b8819f0b5e 0xddc0b6814705c6 0x110c513892d16f6 0xbdc02486b30d62) (w 0x1acc35880971012 0x22641ba804a8093 0x209c2868c9f186a 0x18c52540498092)) (q (w 0x12e0e085dd13d6 0x4ca009c013014d 0x13ec37d4097868a 0x13ec62980da815f) (w 0xd543a08c690eee 0x1e403a8191056e 0xdb409580b900ce 0x1dc04d829b000a))))) (q (q (q (q (w 0xb1c11c80c680cf 0x3841aa81ad101a 0x33bc06b87830e7a 0xa6c05c8a7d0cc2) (w 0x1cc03cc077019e 0x4ac0338071014e 0x19e04d800506da 0x19c05ec4830179)) (q (w 0x14240c84067825a 0xe402b40c780ae 0x28843fe8a330322 0x3c405580890f06) (w 0xa5c1a287568073 0x14241c787910322 0xe6c2598b2b0de6 0x6d414d80c70193))) (q (q (w 0x11d403b839b0082 0x3c4055803915b6 0x2aec09585850136 0x1a84028403980ce) (w 0x10140aa40518156 0x26e41c783030082 0xe6c03b87830f3a 0x31fc53e86f51656)) (q (w 0x50c259829b02a2 0x3c405580510256 0xe405385850136 0x1e0c03f403980ce) (w 0x20ac0c880f114fe 0x64201cc0670072 0x2bc07480750056 0x2f414d8077019e)))) (q (q (q (w 0x20a015c09b000a 0x2ac078819300ae 0xe403680890056 0x25409f402b8d42) (w 0x1ecc06a80d30b8a 0x1bec1d087a50eea 0x281c0e380a914fa 0x64458b80990966)) (q (w 0xd1c07b80ab01e2 0x224015812b0286 0x26c01c806d141e 0x26c00280788057) (w 0x2f4053807100a3 0xe403680a70bd6 0xca033c02b0112 0x19c019c0ab0326))) (q (q (w 0xac05385eb00e2 0x19e044803900da 0x3640c886671949 0x741638331061e) (w 0xe540e4827109c2 0xe7c4af873d0426 0x25843a087b30742 0x1784377866101ae)) (q (w 0x1b42f58a0f018a 0x26c14d80050112 0x29c033812b003b 0xae01c802b00e2) (w 0x1ecc2b181bd14ad 0x1ac333819114fe 0x17cc01582f7171e 0x19e044803900da))))))) (q (q (q (q (q (q (w 0x64c02b8c010321 0x17cc03380ab01e2 0x15e044803900da 0x13e27d829d009d) (w 0x85c02e81cd0199 0x1e0c3d983a10432 0xa7453f867901ae 0x6440278167103e)) (q (w 0xb3c0f5808d00d6 0x1c4053802b05ee 0xe403685f300ae 0x1c405380330112) (w 0xe403685f300ae 0x12409540338112 0x28e2015c02b0066 0xa542c581a91376))) (q (q (w 0x142019c2f70056 0x162c026810f014a 0x157c2fe801301e2 0x4405380010d42) (w 0x29403d40398056 0x44053800100a2 0x12601c806d0056 0x29403b848904e5)) (q (w 0x3c402485e9039e 0x26c0158a0f0156 0xcc09c803900da 0x29400340398056) (w 0x4ac07880ff005a 0x4e401580390066 0x64c01340078056 0x68c3fd80e48057)))) (q (q (q (w 0x23c508879b0f12 0xac03684b300ca 0xab41a280ab0112 0x9c09589df020e) (w 0x29a013c0070162 0x2b4044802710a2 0x9e09580ab000e 0x644179829d14cd)) (q (w 0x27407b80770966 0x1c0568a271576 0x1ac422181430156 0x52c0c8402b8d66) (w 0xe1c1bb89fb02e2 0x15643d286b10886 0x1acc0d7802b00e2 0x9e00380ad004e))) (q (q (w 0x6bc00880010f85 0x60138007015a 0x315c1b9829300c5 0x49417c89eb031a) (w 0xd144ef8097023e 0x642015c04b0cce 0x9c008802b0002 0x1dc21087908057)) (q (w 0x25c25982f91422 0x6444ef82ad020e 0x9c00880ab0002 0x1c409140018056) (w 0x404d8007015a 0x11d402c80c8804f 0xae14d84b3011e 0x1ecc1d0827b026d))))) (q (q (q (q (w 0x27dc006835b06ba 0x5c03681c50116 0xac011893d0012 0x3c4058808500ee) (w 0x4ac01380110112 0x2b4000809b141e 0x1f2004c0ab000e 0x9c55d806d01e2)) (q (w 0x283c00481430966 0x1c05680010136 0x17cc3eb40018156 0x3642280768013) (w 0xa744fd873315b2 0x545b64017835e 0x277c65280bf02e2 0x275c0608ccf0cce))) (q (q (w 0x561a289eb0312 0x315c00a81230135 0x4c00c80170322 0x1c400380ad0002) (w 0x218c0004013814e 0x4c179800c802b 0x400a812b0032 0x440538007015a)) (q (w 0x27ec14c805a801b 0x2b458187a5176a 0x1cc4be8213000e 0x29c58187a50f76) (w 0x460448007015a 0x744fd83490321 0x1e94008812b06da 0x403880a71606)))) (q (q (q (w 0x3400380ad0112 0x4ac003862c8023 0x340008011068e 0x28424180c28027) (w 0x240c4837100da 0x1a7404d893d0536 0x1c0568089007e 0x1e1a283470256)) (q (w 0x2cc434882250ffd 0x4c0c88075000e 0x445c78663001a 0x2d6408540018002) (w 0x25da003c1250226 0x1eec14f82a10006 0x12ec3ba8a67143e 0xbcc0d784fb14d2))) (q (q (w 0x68408540038172 0x61400181790ace 0xe2af85e90c0e 0xab40058061000d) (w 0xf40c885790736 0x29542f28017082e 0x197432a8293051a 0xbcc2be845f0006)) (q (w 0x3c5078043015a 0x405380770172 0x139c0b581788007 0xdc08b818502ea) (w 0x19540f080a316e2 0xe6c1d384dd183e 0x18345cc857d08be 0x2e409680030a92)))))) (q (q (q (q (q (w 0x400780770256 0x75c079806e8007 0xa3402f810b0312 0x117c5a1862f0a46) (w 0x1e30685490afa 0x29f467786a319d5 0x1dc03880a700f2 0x12ec00340098536)) (q (w 0xa6c00781af14ce 0xd405640078002 0x26c004860d000e 0xc00280770256) (w 0x5344a94003939a 0x13741d381e1023a 0x18342a4857d1732 0x1c1d88b98800f))) (q (q (w 0x1fe2004c60d0a92 0x38a005c9fb0e66 0x211417c80cb028e 0x2b40058191001b) (w 0x28c2005c001001e 0x1574273838f0126 0xa6c377895f06c6 0x2b40d7800b0136)) (q (w 0x92005c45f0afa 0xc241800b0082 0xcdc3e3400b80e2 0x211400684b10322) (w 0x2c0028001001e 0x23a005c00300e2 0x3600380090976 0x139c518888d1655)))) (q (q (q (w 0x15f442283630962 0x26c14d845f0906 0x3c0018081001a 0x2734000800b0256) (w 0xbd404f80208007 0x1ddc4e5826114fa 0x2ec4137400b93da 0x11423d80290726)) (q (w 0xa6c14f82a103de 0x90407a400d941e 0x1fbc3d282f5013e 0x45400686f31326) (w 0x1ecc3fd838304d2 0x283c1c8800b0f06 0x4095806d001e 0x132c05d8bf4801b))) (q (q (w 0xc0064011867a 0xa54181815c8007 0x414e802e8027 0x2d460a824a802b) (w 0x50c16f800e802f 0x5c0008053002a 0x54038800f0022 0x64200bc00100a6)) (q (w 0x1400d80198e0a 0x12ec0388015002e 0x3c001814300a6 0x23c00440038002) (w 0x56405b4007800e 0x29c460387150ee2 0xe542608a4500aa 0x26b43d0855d0726))))) (q (q (q (q (w 0x1fa43f987a90ef2 0x1c03882db0fde 0x2ac2608a0f0c72 0x26000812b001e) (w 0x1e743fd81630d51 0x21401d8a7d1782 0x2ac2608a0f01e2 0x414d812b001e)) (q (w 0xa6c0088a050676 0x13040d780090136 0x26000800f0156 0x5e096801300f5) (w 0x2ac26080f118e5 0x5c03b8001001e 0x24056812d0136 0x62004c00d139a))) (q (q (w 0x54038800f0276 0x21a006c00100a6 0x1e9457380ad0026 0x3463f899300ee) (w 0x240298071002a 0x400780ab0982 0x2600080030102 0x1fbc4ec8a2115bd)) (q (w 0x1c51782db0322 0x2ac2608081025a 0xc09582eb001e 0x1e0008009000a) (w 0x1aa41e480dd054d 0x3c41078391176e 0x3c05584c1141e 0x2400282cf0002)))) (q (q (q (w 0x1c03680030256 0x4341368068800f 0x7f4248842913ea 0x1d84078801f01d6) (w 0xcdc34687e90e9a 0x4ec03880a70322 0x1c350814300a6 0xc05584c1141e)) (q (w 0x2400282cf001e 0x2a340a640038002 0x286c0534007825e 0x3c4158007015a) (w 0x2c00740098002 0x3f4557400b8002 0x1f643f7877908d2 0x32c2006c4bb0122))) (q (q (w 0x1e9405382130f76 0xab40048007064e 0x27bc34481910662 0x1e000800f0b82) (w 0x26341b080fd0511 0x2b2004c7370b82 0x4007882b0dbe 0x4c00481908027)) (q (w 0x170400680070fde 0x2c62004c001001e 0x3609b816f13a2 0x4e17a84c701f5) (w 0x3ea00bc1b1155d 0x1fbc3bc8017008e 0x1b24008800d0026 0x2404d829b02ca)))))))) (q (q (q (q (w 0x4ac00785c1141e 0x1d043e587fb0002 0x20400180890016 0x27ec0c840098002) (w 0x544c9400b9056 0x12ec34387e91576 0x2242e080090286 0x26000800f0006)) (q (w 0x3c2e08091000d 0xc400740078002 0xc000812b0112 0x254c0f0814c801b) (w 0x286c2cf82ad014e 0xbac00780ad0162 0x340058001000a 0x1c3f787e90f52))) (q (q (w 0x1400180890102 0xdb4003c0010256 0x1614495400b8012 0x1e0038008801b) (w 0x1dc0068ae70159 0x140038143177a 0x1fbc3d487790012 0x2c05584c10d0e)) (q (w 0x3c00180890b82 0x29a40a140058002 0x278407e8001001e 0x1a1c3f787a90ef2) (w 0x50c25d85c11016 0x2cc0448001001e 0x8003000a 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h42 h43 h44 h49 h50 h52 h58 h59 h60 h61 h64 h90 h95 h96 h100 h107 h114 h123 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2195390 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R u1 Z17 1),(R u1 Z17 1)⟩,Z990,(R u6 Z1923 6),Z2819⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3986,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1184 u32 32),(R u100 Z2266 100),(R Z3102 u123 123)⟩,⟨⟨Z577,Z4141,Z577,Z577⟩,Z1411,(R u43 Z2399 43),Z3433⟩,⟨(R u96 Z771 96),(R u65 Z1670 65),(R u100 Z2681 100),Z3716⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3921,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1035,(R u7 Z1965 7),Z2844⟩,⟨⟨(R u65 Z403 65),Z4012,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 (R u26 Z1226 26) 57),Z2315,Z3211⟩,⟨⟨Z618,Z4163,Z618,Z618⟩,Z1460,(R (R Z2456 u44 44) u64 64),Z3512⟩,⟨(R u65 Z837 65),(R u43 Z1763 43),Z2729,Z3762⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3940,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u6 Z1074 6),(R u71 Z2003 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z4039,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R u26 Z1281 26),(R u42 Z2341 42),Z3320⟩,⟨(R u70 Z661 70),(R u96 Z1509 96),(R Z2484 u128 128),Z3574⟩,⟨Z903,(R u100 Z1842 100),(R u50 Z2764 50),Z3806⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3968,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1118 7),Z2061,(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z524 u107 107),Z4076,(R Z524 u107 107),(R Z524 u107 107)⟩,(R (R Z1370 u95 95) u123 123),(R Z2378 u106 106),Z3375⟩,⟨(R u7 Z701 7),(R Z1558 u32 32),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3620⟩,⟨Z939,Z1884,(R Z2801 u114 114),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3898,(R u65 Z23 65),(R u65 Z23 65)⟩,Z999,(R u70 Z1938 70),Z2824⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3998,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1193,(R (R Z2272 u106 106) u107 107),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z586,Z4145,Z586,Z586⟩,Z1421,Z2411,Z3441⟩,⟨(R u96 Z781 96),(R u65 Z1679 65),Z2691,Z3722⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3927,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1043,(R u7 Z1974 7),Z2849⟩,⟨⟨(R u65 Z411 65),Z4017,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1234 57),(R Z2325 u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4167,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1477 u95 95) u125 125),(R (R Z2460 u44 44) u64 64),Z3521⟩,⟨(R u50 (R u26 Z854 26) 50),(R u100 Z1778 100),(R Z2747 u125 125),Z3778⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3944,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1089 70),Z2019,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u43 Z478 43),Z4044,(R u43 Z478 43),(R u43 Z478 43)⟩,(R (R u26 Z1293 26) u58 58),(R u42 Z2346 42),Z3328⟩,⟨(R u70 Z673 70),Z1517,(R u121 Z2525 121),Z3579⟩,⟨Z913,(R u100 Z1849 100),Z2768,Z3826⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3972,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1127 7),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨Z528,Z4085,Z528,Z528⟩,(R (R Z1374 u95 95) u123 123),(R u43 Z2383 43),Z3384⟩,⟨(R u71 Z714 71),(R u96 Z1627 96),Z2621,Z3665⟩,⟨Z950,Z1892,Z2806,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3903,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1003,(R u70 Z1946 70),Z2835⟩,⟨⟨Z368,Z4004,Z368,Z368⟩,Z1202,(R (R Z2299 u41 41) u61 61),Z3201⟩,⟨⟨(R Z601 u5 5),(R Z4155 u60 60),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1431,Z2422,Z3469⟩,⟨(R u1 Z795 1),(R u42 Z1698 42),Z2700,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3931,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1053 u69 69),(R u71 Z1988 71),Z2855⟩,⟨⟨(R u26 Z424 26),Z4026,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u121 Z1258 121),Z2329,(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128)⟩,⟨(R u6 Z635 6),Z1481,Z2465,Z3550⟩,⟨(R u50 (R u26 Z863 26) 50),(R u100 Z1829 100),(R Z2752 u125 125),Z3784⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3950,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1099 70),(R u100 Z2038 100),Z2901⟩,⟨⟨(R u43 Z487 43),Z4063,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1328,Z2358,Z3337⟩,⟨(R u70 Z679 70),Z1545,(R u121 Z2532 121),Z3593⟩,⟨Z925,Z1860,Z2781,Z3830⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3976,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1142 71),(R (R (R u42 Z2143 42) u44 44) u58 58),(R u121 Z2973 121)⟩,⟨⟨(R Z551 u44 44),Z4089,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1383,(R u43 Z2388 43),Z3390⟩,⟨(R u71 Z727 71),(R (R u96 (R Z1636 u95 95) 96) u128 128),(R Z2641 u123 123),Z3691⟩,⟨(R Z973 u52 52),Z1905,Z2810,Z3877⟩⟩⟩,⟨⟨⟨⟨Z35,Z3909,Z35,Z35⟩,Z1022,(R u70 Z1951 70),Z2839⟩,⟨⟨(R u1 Z382 1),Z4008,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1216,Z2304,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z609,(R Z4159 u60 60),Z609,Z609⟩,(R Z1451 u61 61),(R Z2431 u107 107),Z3501⟩,⟨(R u65 Z824 65),(R (R Z1744 u106 106) u114 114),(R (R Z2721 u49 49) u61 61),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3935,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1065 6),(R u71 Z1997 71),Z2859⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z4030,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u26 Z1271 26),(R u42 Z2334 42),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨(R u6 Z644 6),Z1490,Z2474,Z3568⟩,⟨(R (R Z896 u90 90) u114 114),(R u100 Z1834 100),(R u50 Z2758 50),Z3792⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3962,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1105,(R u100 Z2048 100),Z2908⟩,⟨⟨Z503,Z4072,Z503,Z503⟩,(R Z1344 u59 59),Z2369,Z3352⟩,⟨(R u7 Z694 7),Z1550,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3606⟩,⟨Z931,(R Z1875 u5 5),Z2788,Z3837⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3980,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3098⟩,⟨⟨Z569,Z4136,Z569,Z569⟩,(R u96 Z1407 96),(R u43 Z2393 43),Z3422⟩,⟨Z746,Z1640,(R Z2646 u123 123),Z3710⟩,⟨Z981,(R u6 Z1915 6),Z2814,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z992,(R u6 Z1924 6),Z2820⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3987,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1187 u32 32),(R u100 Z2267 100),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z578,Z4142,Z578,Z578⟩,(R u96 Z1418 96),(R u43 Z2401 43),Z3434⟩,⟨Z772,(R u65 Z1673 65),Z2682,Z3718⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3922,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1037,(R u7 Z1967 7),Z2845⟩,⟨⟨(R u65 Z405 65),Z4013,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1229 57),Z2317,Z3231⟩,⟨⟨Z619,Z4164,Z619,Z619⟩,Z1462,(R Z2457 u44 44),Z3515⟩,⟨Z840,(R Z1769 u36 36),Z2730,Z3763⟩⟩,⟨⟨⟨Z188,Z3941,Z188,Z188⟩,(R u6 Z1077 6),(R u71 Z2004 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z4040,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R u26 Z1283 26),(R u42 Z2342 42),Z3321⟩,⟨(R u70 Z667 70),(R u96 Z1510 96),(R Z2485 u128 128),Z3575⟩,⟨Z905,(R u100 Z1846 100),(R u50 Z2765 50),Z3817⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3969,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1120 7),(R u121 Z2107 121),(R u121 Z2932 121)⟩,⟨⟨(R Z525 u107 107),Z4081,(R Z525 u107 107),(R Z525 u107 107)⟩,(R (R Z1371 u95 95) u123 123),(R Z2380 u106 106),Z3376⟩,⟨(R u7 Z703 7),(R Z1559 u32 32),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3651⟩,⟨Z942,Z1886,(R Z2802 u114 114),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1000,(R u70 Z1940 70),Z2829⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3999,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u96 Z1194 96),Z2276,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z590,Z4146,Z590,Z590⟩,(R Z1425 u90 90),Z2412,Z3443⟩,⟨(R u96 Z784 96),(R u65 Z1682 65),(R u100 Z2692 100),Z3724⟩⟩,⟨⟨⟨Z88,Z3928,Z88,Z88⟩,Z1045,(R u7 Z1976 7),Z2850⟩,⟨⟨(R u65 Z412 65),Z4018,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1235 57),(R Z2326 u125 125),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z628 u69 69),(R (R Z1478 u95 95) u125 125),(R (R Z2461 u44 44) u64 64),Z3527⟩,⟨(R u26 Z856 26),Z1784,(R Z2748 u125 125),Z3780⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3945,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1091 70),Z2025,Z2886⟩,⟨⟨Z480,(R Z4045 u60 60),Z480,Z480⟩,(R (R u26 Z1294 26) u58 58),(R u42 Z2348 42),Z3331⟩,⟨(R u70 Z674 70),(R u96 Z1522 96),(R u121 Z2528 121),Z3581⟩,⟨Z916,(R u100 Z1850 100),(R u50 Z2770 50),Z3827⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3973 u60 60),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1129 7),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z529,Z4086,Z529,Z529⟩,Z1375,Z2384,Z3385⟩,⟨(R u71 Z717 71),(R u96 Z1630 96),Z2624,Z3668⟩,⟨Z951,Z1895,Z2807,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3904,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,(R u70 Z1947 70),Z2836⟩,⟨⟨(R u1 Z373 1),Z4005,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u96 Z1204 96),(R (R Z2301 u41 41) u61 61),Z3202⟩,⟨⟨(R Z602 u5 5),Z4156,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1439,Z2424,Z3470⟩,⟨(R u1 Z806 1),(R u50 (R u42 Z1701 42) 50),Z2703,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3932,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1054 u69 69),(R u71 Z1991 71),Z2856⟩,⟨⟨(R u42 Z428 42),Z4027,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u121 Z1260 121),(R u42 Z2330 42),(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128)⟩,⟨(R u6 Z638 6),(R u26 Z1486 26),Z2468,Z3563⟩,⟨Z872,(R u100 Z1830 100),Z2753,Z3786⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3951,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1100 70),(R u100 Z2042 100),Z2904⟩,⟨⟨(R u43 Z490 43),Z4068,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1330,Z2359,Z3339⟩,⟨Z682,Z1546,(R Z2537 u114 114),Z3596⟩,⟨Z926,Z1866,Z2782,Z3831⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3977,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1146 71),(R u43 Z2188 43),(R (R (R Z2998 u90 90) u106 106) u114 114)⟩,⟨⟨(R Z553 u44 44),Z4132,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u26 Z1389 26),(R u43 Z2389 43),Z3403⟩,⟨(R u71 Z730 71),(R (R u96 (R Z1637 u95 95) 96) u128 128),(R Z2642 u123 123),Z3696⟩,⟨(R Z974 u52 52),(R u6 Z1909 6),Z2811,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3910,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1025 u5 5),Z1952,Z2840⟩,⟨⟨(R u1 Z385 1),(R Z4009 u60 60),(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 (R u26 Z1220 26) 57),Z2306,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z610,Z4160,Z610,Z610⟩,(R Z1453 u61 61),(R Z2433 u107 107),Z3508⟩,⟨(R u65 Z830 65),Z1746,(R (R Z2722 u49 49) u61 61),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3936,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1067 6),(R u71 Z1999 71),Z2862⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z4031,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R u26 Z1274 26),(R u42 Z2335 42),Z3317⟩,⟨(R u6 Z647 6),(R u26 Z1499 26),Z2476,Z3569⟩,⟨(R (R Z897 u90 90) u114 114),(R u100 Z1837 100),(R u50 Z2759 50),Z3801⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3963,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1110,(R u100 Z2049 100),(R Z2909 u128 128)⟩,⟨⟨Z506,Z4073,Z506,Z506⟩,(R Z1345 u59 59),Z2371,Z3353⟩,⟨(R u7 Z695 7),Z1552,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3610⟩,⟨Z933,Z1880,Z2793,Z3839⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3981,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1158 u95 95),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),(R (R Z3099 u123 123) u128 128)⟩,⟨⟨Z574,(R Z4137 u60 60),Z574,Z574⟩,(R u96 Z1408 96),(R u43 Z2394 43),Z3425⟩,⟨(R Z760 u32 32),(R u1 Z1644 1),Z2678,Z3712⟩,⟨Z983,(R u6 Z1918 6),Z2815,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3896,(R u65 Z21 65),(R u65 Z21 65)⟩,Z995,(R u6 Z1925 6),Z2821⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3988,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1190,Z2268,Z3158⟩,⟨⟨Z579,Z4143,Z579,Z579⟩,(R u96 Z1419 96),Z2406,Z3437⟩,⟨(R u96 Z775 96),(R u65 Z1675 65),(R u100 Z2683 100),Z3719⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3923,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1039,(R u7 Z1968 7),Z2846⟩,⟨⟨(R u65 Z408 65),Z4014,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1231 57),Z2320,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z622,(R Z4165 u60 60),Z622,Z622⟩,Z1471,(R (R Z2458 u44 44) u64 64),Z3517⟩,⟨Z845,(R u100 Z1773 100),Z2736,Z3775⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3942,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1079,Z2005,(R Z2883 u64 64)⟩,⟨⟨Z474,Z4042,Z474,Z474⟩,(R (R u26 Z1291 26) u58 58),Z2343,Z3323⟩,⟨(R u70 Z668 70),(R u96 Z1511 96),(R Z2486 u128 128),Z3577⟩,⟨Z907,(R u100 Z1847 100),(R u50 Z2766 50),Z3823⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3970,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1124 7),(R u121 Z2109 121),(R u121 Z2933 121)⟩,⟨⟨(R Z526 u107 107),Z4082,(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1372 u123 123),(R Z2381 u106 106),Z3380⟩,⟨(R u7 Z704 7),(R u96 Z1624 96),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3661⟩,⟨Z945,Z1889,(R Z2804 u114 114),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3901,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,(R u70 Z1941 70),Z2833⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4000,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 Z1198 96),Z2280,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z596,Z4153,Z596,Z596⟩,Z1428,Z2416,Z3445⟩,⟨Z787,Z1687,(R u100 Z2693 100),Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3929,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1048,(R u7 Z1977 7),Z2853⟩,⟨⟨Z417,Z4023,Z417,Z417⟩,(R u121 Z1255 121),(R Z2327 u125 125),(R (R Z3237 u59 59) u61 61)⟩,⟨(R Z631 u69 69),(R Z1479 u125 125),Z2462,Z3545⟩,⟨(R u50 Z858 50),(R Z1798 u107 107),(R Z2750 u125 125),Z3782⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3946,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1093 70),(R Z2033 u36 36),Z2889⟩,⟨⟨(R u43 Z481 43),Z4046,(R u43 Z481 43),(R u43 Z481 43)⟩,(R (R u26 Z1295 26) u58 58),Z2353,Z3333⟩,⟨(R u70 Z676 70),(R u96 Z1523 96),(R u121 Z2529 121),Z3589⟩,⟨Z919,(R u100 Z1851 100),(R u50 Z2771 50),Z3828⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3974 u60 60),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1130 7),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨(R Z549 u44 44),(R Z4087 u60 60),(R Z549 u44 44),(R Z549 u44 44)⟩,(R u26 Z1377 26),Z2385,Z3386⟩,⟨(R u71 Z721 71),(R u96 (R Z1634 u95 95) 96),Z2627,Z3689⟩,⟨Z952,(R Z1900 u69 69),Z2808,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3905,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1013,(R u70 Z1949 70),Z2837⟩,⟨⟨(R u1 Z376 1),Z4006,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u96 Z1207 96),(R (R Z2302 u41 41) u61 61),Z3204⟩,⟨⟨(R Z604 u5 5),Z4157,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1442,(R Z2429 u107 107),Z3471⟩,⟨(R u1 Z809 1),(R u50 (R u42 Z1710 42) 50),Z2704,Z3749⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3933 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1057,(R u71 Z1993 71),Z2857⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z4028,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u121 Z1261 121),Z2332,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨(R u6 Z641 6),(R u26 Z1487 26),Z2470,Z3564⟩,⟨(R Z892 u90 90),(R u100 Z1832 100),(R u50 Z2754 50),Z3787⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3952,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1102 70),(R u100 Z2043 100),(R Z2906 u128 128)⟩,⟨⟨(R u43 Z493 43),Z4069,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1334,Z2363,Z3341⟩,⟨Z686,Z1547,(R u50 Z2560 50),Z3598⟩,⟨Z928,Z1869,Z2783,Z3833⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3978,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1148 71),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3093⟩,⟨⟨Z560,Z4134,Z560,Z560⟩,(R (R Z1400 u32 32) u60 60),Z2390,Z3408⟩,⟨(R Z735 u95 95),(R (R u96 (R Z1638 u95 95) 96) u128 128),(R Z2644 u123 123),Z3707⟩,⟨(R Z975 u52 52),(R u6 Z1912 6),Z2812,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3911,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1032,Z1958,Z2841⟩,⟨⟨(R Z391 u41 41),(R Z4010 u60 60),(R Z391 u41 41),(R Z391 u41 41)⟩,(R u57 (R u26 Z1223 26) 57),Z2307,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z612,Z4161,Z612,Z612⟩,(R Z1454 u61 61),Z2435,Z3509⟩,⟨(R u65 Z832 65),(R u43 Z1757 43),(R (R Z2726 u49 49) u61 61),Z3759⟩⟩,⟨⟨⟨Z141,Z3937,Z141,Z141⟩,(R u6 Z1071 6),(R u71 Z2000 71),Z2863⟩,⟨⟨Z448,Z4033,Z448,Z448⟩,(R u26 Z1275 26),(R u42 Z2336 42),Z3318⟩,⟨(R u6 Z650 6),(R u26 Z1500 26),(R Z2482 u128 128),Z3570⟩,⟨Z898,(R u100 Z1839 100),(R u50 Z2760 50),Z3803⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3964,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1113 7),Z2051,(R Z2910 u128 128)⟩,⟨⟨Z512,(R Z4074 u60 60),Z512,Z512⟩,(R Z1346 u59 59),(R Z2376 u106 106),Z3372⟩,⟨(R u7 Z697 7),Z1553,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3611⟩,⟨Z935,Z1881,Z2794,Z3840⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3982,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1163,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R Z3100 u123 123) u128 128)⟩,⟨⟨Z575,Z4138,Z575,Z575⟩,Z1409,Z2396,Z3427⟩,⟨(R Z763 u32 32),(R u1 Z1647 1),(R u100 Z2679 100),Z3713⟩,⟨Z985,(R u6 Z1920 6),Z2817,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3897,(R u65 Z22 65),(R u65 Z22 65)⟩,Z998,(R u70 Z1935 70),Z2823⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3997,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u96 Z1191 96),(R u100 Z2269 100),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z580,(R Z4144 u60 60),Z580,Z580⟩,(R u96 Z1420 96),Z2410,Z3439⟩,⟨(R u96 Z777 96),(R u65 Z1676 65),(R u100 Z2690 100),Z3721⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3924,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1041,(R u7 Z1971 7),Z2847⟩,⟨⟨(R u65 Z409 65),Z4015,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1232 57),(R Z2323 u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z625,(R Z4166 u60 60),Z625,Z625⟩,(R (R Z1476 u95 95) u125 125),(R Z2459 u64 64),Z3519⟩,⟨(R u26 Z847 26),(R u100 Z1775 100),Z2742,Z3776⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3943,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1086 70),Z2011,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z477,Z4043,Z477,Z477⟩,(R (R u26 Z1292 26) u58 58),Z2345,Z3327⟩,⟨(R u70 Z670 70),Z1516,(R Z2487 u128 128),Z3578⟩,⟨Z911,(R u100 Z1848 100),Z2767,Z3824⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3971,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1126 7),(R u42 Z2135 42),(R u121 Z2934 121)⟩,⟨⟨Z527,Z4084,Z527,Z527⟩,(R (R Z1373 u95 95) u123 123),Z2382,Z3382⟩,⟨(R u7 Z706 7),(R u96 Z1625 96),(R (R Z2619 u52 52) u59 59),Z3663⟩,⟨Z947,Z1890,(R Z2805 u114 114),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3902,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1002,(R u70 Z1944 70),Z2834⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4003,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 Z1200 96),(R (R Z2297 u41 41) u61 61),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z599,Z4154,Z599,Z599⟩,Z1430,Z2418,Z3446⟩,⟨Z792,Z1693,(R Z2695 u114 114),Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3930,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1051 u69 69),(R u7 Z1978 7),Z2854⟩,⟨⟨Z421,Z4024,Z421,Z421⟩,(R u121 Z1257 121),(R Z2328 u125 125),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z633,(R (R Z1480 u95 95) u125 125),Z2463,Z3546⟩,⟨(R u50 (R u26 Z860 26) 50),(R u100 Z1828 100),(R Z2751 u125 125),Z3783⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3949,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1097 70),(R Z2034 u36 36),Z2898⟩,⟨⟨(R u43 Z484 43),Z4047,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1322,Z2357,Z3335⟩,⟨(R u70 Z677 70),(R Z1532 u90 90),(R u121 Z2531 121),Z3591⟩,⟨Z921,Z1852,Z2777,Z3829⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3975,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1139 71),(R (R u42 (R Z2142 u41 41) 42) u58 58),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R Z550 u44 44),Z4088,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u26 Z1378 26),(R u43 Z2387 43),Z3388⟩,⟨(R u71 Z723 71),(R (R u96 (R Z1635 u95 95) 96) u128 128),Z2639,Z3690⟩,⟨Z954,(R Z1901 u69 69),Z2809,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3906,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1019,(R u70 Z1950 70),Z2838⟩,⟨⟨(R u1 Z379 1),Z4007,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1212,Z2303,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z607,Z4158,Z607,Z607⟩,(R Z1450 u61 61),(R Z2430 u107 107),Z3472⟩,⟨(R u65 Z821 65),(R u100 Z1720 100),Z2710,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3934 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1060 6),(R u71 Z1994 71),Z2858⟩,⟨⟨(R u26 Z433 26),(R Z4029 u60 60),(R u26 Z433 26),(R u26 Z433 26)⟩,(R Z1263 u90 90),Z2333,(R (R (R Z3262 u95 95) u123 123) u128 128)⟩,⟨(R u6 Z642 6),(R u26 Z1488 26),Z2472,Z3566⟩,⟨(R (R Z895 u90 90) u114 114),(R u100 Z1833 100),Z2755,Z3789⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3961,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1103 70),Z2045,(R Z2907 u128 128)⟩,⟨⟨Z495,Z4071,Z495,Z495⟩,Z1339,Z2365,Z3351⟩,⟨(R u7 Z691 7),Z1549,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3602⟩,⟨Z929,(R Z1874 u5 5),Z2787,Z3835⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3979,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1152 71),(R (R u43 (R Z2192 u41 41) 43) u44 44),Z3094⟩,⟨⟨Z563,Z4135,Z563,Z563⟩,(R u96 Z1406 96),Z2392,Z3410⟩,⟨Z739,(R (R u96 Z1639 96) u128 128),(R Z2645 u123 123),Z3708⟩,⟨(R Z977 u52 52),(R u6 Z1914 6),Z2813,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3912,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1034,(R u7 Z1962 7),Z2843⟩,⟨⟨(R u65 Z396 65),Z4011,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 (R u26 Z1225 26) 57),Z2311,(R Z3209 u125 125)⟩,⟨⟨Z616,(R Z4162 u60 60),Z616,Z616⟩,Z1459,Z2437,Z3510⟩,⟨(R u65 Z835 65),(R u43 Z1760 43),Z2727,Z3760⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3938,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u6 Z1073 6),(R u71 Z2002 71),Z2869⟩,⟨⟨(R (R Z471 u90 90) u106 106),Z4034,(R (R Z471 u90 90) u106 106),(R (R Z471 u90 90) u106 106)⟩,(R u26 Z1277 26),(R u42 Z2340 42),Z3319⟩,⟨(R u6 Z653 6),(R Z1505 u32 32),Z2483,Z3572⟩,⟨Z902,(R u100 Z1841 100),Z2762,Z3805⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3967,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1116 7),(R u100 Z2054 100),(R Z2911 u128 128)⟩,⟨⟨(R Z522 u107 107),Z4075,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1356,(R Z2377 u106 106),Z3373⟩,⟨(R u7 Z700 7),(R Z1555 u32 32),Z2594,Z3613⟩,⟨Z937,Z1883,(R Z2800 u114 114),Z3841⟩⟩,⟨⟨⟨Z315,Z3985,Z315,Z315⟩,Z1170,(R (R u43 (R Z2196 u41 41) 43) u59 59),(R (R Z3101 u123 123) u128 128)⟩,⟨⟨Z576,Z4139,Z576,Z576⟩,Z1410,Z2398,Z3432⟩,⟨(R u96 Z768 96),(R u1 Z1653 1),Z2680,Z3715⟩,⟨Z986,(R u6 Z1921 6),Z2818,Z3884⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
