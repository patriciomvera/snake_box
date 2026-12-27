import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 11879686315) (lf 188022327394326) (lf 3522881)) (node (lf 927837191354318982) (lf 846776247694688404) (lf 2105567) (lf 3441021)) (node (lf 50029725442067) (lf 139100905971885) (lf 1974385) (lf 16643981319)) (node (lf 801734203301724323) (lf 129206375243971) (lf 3547567) (lf 119858981978166))) (node (node (lf 1122437) (lf 11879702695) (lf 1558297154291458074) (lf 3391829)) (node (lf 14161191059) (lf 101717107974313) (lf 132506789404873) (lf 10200743941)) (node (lf 837756402579759250) (lf 21475229728) (lf 9445818464106941382832) (lf 14630469649)) (node (lf 1324083581899038726) (lf 15906513101) (lf 3326223) (lf 15436677192))) (node (node (lf 110512261243017) (lf 7583703085) (lf 6241869901) (lf 3162463)) (node (lf 99516339658901) (lf 1414163272302936090) (lf 130307900137643) (lf 1884165)) (node (lf 12684894365) (lf 1630279) (lf 25502392412) (lf 109961363914776)) (node (lf 26940786663461) (lf 16040714443) (lf 3211559) (lf 1917158))) (node (node (lf 918828892453732484) (lf 12550824083) (lf 6376087639) (lf 3457393)) (node (lf 118208171532435) (lf 8389107771) (lf 1135037413930401964) (lf 12080701492)) (node (lf 14966579355) (lf 40136939708425) (lf 141304224751857) (lf 131952670539816)) (node (lf 1400875) (lf 8855378520966094717072) (lf 3522869) (lf 1400875)))) (node (node (node (lf 1204359) (lf 11879686309) (lf 2040023) (lf 3227975)) (node (lf 401425) (lf 20804198422) (lf 1712289) (lf 3359103)) (node (lf 10404224882845128286226) (lf 1135011022429913244) (lf 1657386792661942320) (lf 10201735192)) (node (lf 3557105701) (lf 129207314800843) (lf 3227913) (lf 136351656640566))) (node (node (lf 73735) (lf 12819226795) (lf 121510733439131) (lf 3539285)) (node (lf 7748434236364146507923) (lf 136901614297257) (lf 128108608430249) (lf 12080021509)) (node (lf 1946378261) (lf 13624729795) (lf 2039929) (lf 1916945)) (node (lf 127004935774371) (lf 8707854109071898132676) (lf 3424537) (lf 138551887888456))) (node (node (lf 630801) (lf 132503030849705) (lf 8389369933) (lf 3514795)) (node (lf 30238247673875) (lf 103916399583387) (lf 129758144315562) (lf 16107044869)) (node (lf 8117414157133615939732) (lf 127007083520195) (lf 141304224653501) (lf 15704719384)) (node (lf 1333088032240467976) (lf 8781650092566125297862) (lf 3424553) (lf 16108044400))) (node (node (lf 385055) (lf 169328817643556) (lf 6376054863) (lf 3375481)) (node (lf 7895918115861830975622) (lf 4094074925) (lf 7584210991) (lf 13422362631)) (node (lf 8191210140627843104918) (lf 1477224663142154248) (lf 141304157634800) (lf 102266661453876)) (node (lf 129204227498147) (lf 14698569923) (lf 3473719) (lf 129204227498147)))) (node (node (node (lf 1597587) (lf 15906218149) (lf 2040009) (lf 3457353)) (node (lf 1450129) (lf 101717107859607) (lf 131407277777063) (lf 3473791)) (node (lf 120407194837147) (lf 105015911309471) (lf 132507192074449) (lf 12080783412)) (node (lf 99517413499043) (lf 1679437) (lf 3244301) (lf 119859250413626))) (node (node (lf 1122439) (lf 16040583343) (lf 122610245001371) (lf 3473751)) (node (lf 3556941843) (lf 136901614280857) (lf 136904835670185) (lf 12482723845)) (node (lf 4093878293) (lf 1613893) (lf 3080313) (lf 16643981329)) (node (lf 100617059360931) (lf 6375989323) (lf 3277083) (lf 131955757547606))) (node (node (lf 1286289) (lf 12282405043) (lf 16980353243) (lf 3457381)) (node (lf 47832447000599) (lf 855787295844221082) (lf 132507057873069) (lf 16912449541)) (node (lf 6375612447) (lf 127008023044291) (lf 140754468700348) (lf 98967321215016)) (node (lf 101716705222823) (lf 12396576851988690042896) (lf 3309867) (lf 138554572243056))) (node (node (lf 1433745) (lf 1387141674136010772) (lf 14967070927) (lf 3473785)) (node (lf 18143619768329) (lf 8389107741) (lf 132507192090799) (lf 14630469639)) (node (lf 10625473221738958618640) (lf 15638012101) (lf 3219847) (lf 15436513332)) (node (lf 129205167055019) (lf 22817767492) (lf 3440955) (lf 129205167055019)))) (node (node (node (lf 73733) (lf 3288719399) (lf 136353804779672) (lf 3178833)) (node (lf 1812127763) (lf 855785096552530070) (lf 127558852591782) (lf 1106053)) (node (lf 102815008776339) (lf 105015575691422) (lf 9445818464107210014928) (lf 12483436602)) (node (lf 810742502000967812) (lf 6241755205) (lf 3211535) (lf 136351925076026))) (node (node (lf 40134926082057) (lf 62125695688745) (lf 999920078253801626) (lf 3178845)) (node (lf 83417800140907063963435012) (lf 1116994424494424216) (lf 1117020816129196200) (lf 14362001413)) (node (lf 10537361557) (lf 630853) (lf 17249018041) (lf 92369177608216)) (node (lf 6715398561535624495238) (lf 14027448523) (lf 3277089) (lf 15705260122))) (node (node (lf 1417349) (lf 12550856883) (lf 16980353229) (lf 3342703)) (node (lf 84023517438318590189256710) (lf 1548349) (lf 139104396091565) (lf 10201653272)) (node (lf 10805829787) (lf 8486466157489772093574) (lf 3129454) (lf 117659019165736)) (node (lf 8560081976655523119240) (lf 16174948559) (lf 3391797) (lf 8560081976655523119240))) (node (node (lf 1695879) (lf 6936804533563976614036) (lf 122610245099727) (lf 3219847)) (node (lf 1261025489527668744) (lf 103916399665309) (lf 131407411994799) (lf 1916935)) (node (lf 11208532131) (lf 181424653697099) (lf 3416479) (lf 138550545711156)) (node (lf 3020251173) (lf 186923151294484) (lf 3408193) (lf 3020251173))))) (node (node (node (node (lf 1204357) (lf 11611234469) (lf 14430134471) (lf 3547567)) (node (lf 1187857) (lf 846777897163456660) (lf 1810641) (lf 3473789)) (node (lf 50031738724379) (lf 139100905971869) (lf 62129856716849) (lf 16644104312)) (node (lf 1351717) (lf 129207314784459) (lf 3383707) (lf 15436529718))) (node (node (lf 1220741) (lf 12819243183) (lf 1558296054712582170) (lf 3424597)) (node (lf 10403111059) (lf 101717107974297) (lf 132506789404841) (lf 10201636888)) (node (lf 981871590655615122) (lf 175925887369248) (lf 9445818463007429755056) (lf 14630920282)) (node (lf 1324087980348203014) (lf 14832738501) (lf 3490067) (lf 15705112648))) (node (node (lf 7379382255801213173892) (lf 7583703081) (lf 8389369947) (lf 3277151)) (node (lf 702645114753925252) (lf 172627285327898) (lf 131407411765419) (lf 1884293)) (node (lf 12684861589) (lf 47834058006599) (lf 25502392380) (lf 117657945423896)) (node (lf 26940786647049) (lf 14966972615) (lf 3227943) (lf 16108011632))) (node (node (lf 253969) (lf 6863008549520194945170) (lf 52232909938719) (lf 3482023)) (node (lf 118209782145171) (lf 33539064504349) (lf 1135039063399170220) (lf 12214919222)) (node (lf 12819095703) (lf 44535120437257) (lf 17249050873) (lf 136350717116456)) (node (lf 163830319906859) (lf 14698602707) (lf 3359031) (lf 163830319906859)))) (node (node (node (lf 1335431) (lf 12685025453) (lf 1761433) (lf 3375433)) (node (lf 663569) (lf 170427993604118) (lf 1153043565163184288) (lf 3383707)) (node (lf 10404368998033204142098) (lf 1135011022429847708) (lf 202317723467824) (lf 11274616849)) (node (lf 3557138469) (lf 129207314768067) (lf 3293449) (lf 138550679928886))) (node (node (lf 188423) (lf 16040452267) (lf 121510733373595) (lf 3359063)) (node (lf 1220629) (lf 136901614297241) (lf 136905372803273) (lf 12080685108)) (node (lf 2214830101) (lf 14161600707) (lf 3080313) (lf 1917073)) (node (lf 100617059377319) (lf 5436465223) (lf 3490073) (lf 119861129461846))) (node (node (lf 630789) (lf 132503030833321) (lf 8389369885) (lf 3375461)) (node (lf 47830433718291) (lf 105015911211163) (lf 130857655943338) (lf 16107217008)) (node (lf 1302559) (lf 127007486189767) (lf 139104127525053) (lf 131951596797976)) (node (lf 1333091880732508168) (lf 1712209) (lf 3457321) (lf 16644915320))) (node (node (lf 647215) (lf 169328817643540) (lf 6376054815) (lf 3408249)) (node (lf 7896026202252887867526) (lf 4094074909) (lf 1648379043718479918) (lf 13422878792)) (node (lf 1318945) (lf 1477224663142137864) (lf 3162371) (lf 109963242962996)) (node (lf 129205167038635) (lf 14698569875) (lf 3506487) (lf 129205167038635)))) (node (node (node (lf 1597603) (lf 15906349229) (lf 1646745) (lf 3490121)) (node (lf 1712273) (lf 105015642841239) (lf 130857454854342) (lf 3506559)) (node (lf 102814874558611) (lf 105015844192430) (lf 141303419347177) (lf 12214255633)) (node (lf 99517413531813) (lf 6241755211) (lf 3260685) (lf 15436562490))) (node (node (lf 1237127) (lf 8781505959783715651750) (lf 120410684874907) (lf 3490135)) (node (lf 1946361877) (lf 136901614182553) (lf 1117024664621465800) (lf 12483338298)) (node (lf 6241361941) (lf 5167980613) (lf 3080313) (lf 16644186232)) (node (lf 127005338427555) (lf 6375989319) (lf 3522847) (lf 136353804124246))) (node (node (lf 1417361) (lf 12550840499) (lf 14832853149) (lf 3506533)) (node (lf 47830836371475) (lf 855787295844155546) (lf 139104127639757) (lf 16912523388)) (node (lf 6375596059) (lf 127008023109831) (lf 1153060608667254972) (lf 100066832859176)) (node (lf 128105521160359) (lf 12396716465226540220432) (lf 3211569) (lf 138555109113976))) (node (node (lf 1695889) (lf 101716973740197) (lf 14967070879) (lf 3506553)) (node (lf 1261025489527685140) (lf 68723570810925) (lf 132507192058063) (lf 14630838362)) (node (lf 10805829789) (lf 15638077641) (lf 3227907) (lf 15704948788)) (node (lf 129205167022243) (lf 22817767444) (lf 3522875) (lf 129205167022243)))) (node (node (node (lf 172037) (lf 7449485359) (lf 1794139) (lf 3211601)) (node (lf 1234000593027235859) (lf 828762948696850582) (lf 1071984270166769830) (lf 1187845)) (node (lf 120407194820755) (lf 21475328048) (lf 9445818464107210014896) (lf 13422362641)) (node (lf 810742502202318980) (lf 14027432139) (lf 3244303) (lf 138550948364346))) (node (node (lf 79790579942186610048679940) (lf 7583703087) (lf 990912328639266970) (lf 3195229)) (node (lf 86321931657363) (lf 1531963) (lf 1117024664621220008) (lf 14362386518)) (node (lf 12684861595) (lf 112713432342723) (lf 16712016057) (lf 98966247473176)) (node (lf 8486285992611741450374) (lf 14027448519) (lf 3195173) (lf 131956025983066))) (node (node (lf 1417373) (lf 12282388643) (lf 16980353181) (lf 3375473)) (node (lf 100615582834835) (lf 4094124085) (lf 1135039063399416012) (lf 11274616839)) (node (lf 12819112095) (lf 8486466157489704943750) (lf 3129438) (lf 119858042454056)) (node (lf 8560118005452542083208) (lf 14027432137) (lf 3424565) (lf 8560118005452542083208))) (node (node (lf 1433759) (lf 846777897163571364) (lf 122610245099679) (lf 3375485)) (node (lf 12416393365) (lf 139100906021045) (lf 1080995317913600174) (lf 1917063)) (node (lf 11476967587) (lf 120410416455883) (lf 3449251) (lf 102266795671606)) (node (lf 4094009387) (lf 1761367) (lf 3440961) (lf 4094009387))))) (node (node (node (node (lf 1335429) (lf 12684992683) (lf 999917328870719638) (lf 3162439)) (node (lf 139273) (lf 1499191) (lf 2105565) (lf 3506557)) (node (lf 50031738740763) (lf 851282596235411612) (lf 202317723713616) (lf 16912539772)) (node (lf 29140078370853) (lf 120410416439491) (lf 3178761) (lf 15704965174))) (node (node (lf 1351813) (lf 16040468655) (lf 1558297154224209946) (lf 3473749)) (node (lf 14161207443) (lf 136901614297269) (lf 136904835915977) (lf 11274616837)) (node (lf 1286173) (lf 13356277955) (lf 1728691) (lf 1884177)) (node (lf 96218610196643) (lf 15906480325) (lf 3227925) (lf 131954818023496))) (node (node (lf 237585) (lf 91882494582086001678942224) (lf 6241869853) (lf 3318163)) (node (lf 810733705035423876) (lf 105016045559963) (lf 130857723322570) (lf 1916933)) (node (lf 14832345237) (lf 1468216364308684806) (lf 208915598639164) (lf 119856968712216)) (node (lf 1333091880732508196) (lf 16040714439) (lf 3309863) (lf 16644882552))) (node (node (lf 385041) (lf 1482805) (lf 6376087631) (lf 3506545)) (node (lf 118209782210711) (lf 68723570860085) (lf 1957999) (lf 12482723847)) (node (lf 14966579351) (lf 1477224663142154308) (lf 17249050865) (lf 138549740404776)) (node (lf 102816082665643) (lf 14430134467) (lf 3408183) (lf 102816082665643)))) (node (node (node (lf 1597575) (lf 15906250925) (lf 16711868617) (lf 3408201)) (node (lf 1187977) (lf 170427993604118) (lf 565285) (lf 3408255)) (node (lf 10404369013426501156891) (lf 1135011022027194524) (lf 132507192107241) (lf 11275477032)) (node (lf 10773132750418941878276) (lf 981897982156300482) (lf 3178765) (lf 109963645616186))) (node (node (lf 319495) (lf 12819226791) (lf 122610245066955) (lf 3408215)) (node (lf 29138736029715) (lf 101716973658265) (lf 136905372803241) (lf 12214255621)) (node (lf 4093911069) (lf 14161633475) (lf 3080313) (lf 16107044881)) (node (lf 127005338443943) (lf 6376005711) (lf 3522841) (lf 15436791894))) (node (node (lf 630829) (lf 797232803100295312) (lf 12839492372788972978204) (lf 3391845)) (node (lf 30238650343447) (lf 102816351084699) (lf 139104396091627) (lf 16643981317)) (node (lf 2214846491) (lf 127008023060679) (lf 140754468831452) (lf 136349643374616)) (node (lf 1333091880732491784) (lf 62127843434569) (lf 3506473) (lf 16913350780))) (node (node (lf 9961593105864873607174) (lf 169328347742228) (lf 12913148743045081579550) (lf 3424633)) (node (lf 1253401) (lf 8389107765) (lf 132507192090855) (lf 14362001415)) (node (lf 2214846489) (lf 14027399367) (lf 3187075) (lf 117659824472116)) (node (lf 102816082649251) (lf 981902380672499858) (lf 3359035) (lf 102816082649251)))) (node (node (node (lf 873787397950718084) (lf 8707709976289488486564) (lf 2039961) (lf 3195211)) (node (lf 1543675923) (lf 105015642742935) (lf 130857454854310) (lf 3539327)) (node (lf 120407060603027) (lf 105015844192414) (lf 132507057856721) (lf 12215001142)) (node (lf 774711505958748292) (lf 5436448837) (lf 3326221) (lf 15704997946))) (node (node (lf 1368199) (lf 1450033) (lf 999920078253867210) (lf 3359067)) (node (lf 3556974613) (lf 833265998702641304) (lf 1117024664621465768) (lf 13422362629)) (node (lf 6241624093) (lf 5167980613) (lf 3080313) (lf 16912449553)) (node (lf 127005875298467) (lf 7449731143) (lf 3178785) (lf 138552827412566))) (node (node (lf 1679505) (lf 12148170915) (lf 139103053766861) (lf 3285391)) (node (lf 47832446984211) (lf 846779546229620890) (lf 139104127639725) (lf 1187847)) (node (lf 6375596055) (lf 7896134315035445444742) (lf 139104060407996) (lf 102265856147496)) (node (lf 101716705222821) (lf 14027448525) (lf 3244337) (lf 101716705222821))) (node (node (lf 1302663) (lf 103916265447573) (lf 14967038159) (lf 3539321)) (node (lf 1261021641035644936) (lf 68723570810909) (lf 132507192058031) (lf 1884167)) (node (lf 10805813401) (lf 8560226109437932765320) (lf 3293443) (lf 131953475846196)) (node (lf 837765199746654370) (lf 22817570836) (lf 3350935) (lf 837765199746654370)))) (node (node (node (lf 303109) (lf 7449468971) (lf 52233044189211) (lf 3342673)) (node (lf 10134659219) (lf 855785096552431766) (lf 130857387475110) (lf 1089553)) (node (lf 120409073901723) (lf 21475328032) (lf 8892402629997261095088) (lf 13422960712)) (node (lf 1368103) (lf 14832738507) (lf 3260687) (lf 117661166649416))) (node (node (lf 79791760533807327459983364) (lf 3288703017) (lf 999919527894007962) (lf 3277149)) (node (lf 99516071190675) (lf 172627352576042) (lf 131407546245323) (lf 14630469637)) (node (lf 14832345243) (lf 109964384813188) (lf 140754200363192) (lf 100065759117336)) (node (lf 8486322024707295297670) (lf 16040730831) (lf 3227941) (lf 136354072559706))) (node (node (lf 1679517) (lf 12282388627) (lf 1135028616763637916) (lf 3408241)) (node (lf 100615985504407) (lf 4094124077) (lf 1135039063399415980) (lf 11275395112)) (node (lf 10671579287) (lf 1646665) (lf 25636487262) (lf 15436415016)) (node (lf 8560118009301034123400) (lf 16174948557) (lf 3473717) (lf 8560118009301034123400))) (node (node (lf 1695903) (lf 846777897163571348) (lf 1004422578034032798) (lf 3391869)) (node (lf 6789122479188201341064) (lf 139100906021037) (lf 1080995317645164718) (lf 16107044871)) (node (lf 11476983971) (lf 129206509478091) (lf 3482023) (lf 109963377180726)) (node (lf 3288703013) (lf 188022797295686) (lf 3473729) (lf 3288703013))))) (node (node (node (node (lf 1597573) (lf 15906218155) (lf 1761481) (lf 3211591)) (node (lf 270353) (lf 20804198438) (lf 1810593) (lf 3539325)) (node (lf 50031738707987) (lf 1135011022429913260) (lf 202317723713584) (lf 10200743953)) (node (lf 3020234789) (lf 129206509461699) (lf 3211529) (lf 131953610063926))) (node (node (lf 1613957) (lf 11745452199) (lf 121510733439179) (lf 3490133)) (node (lf 12013756563) (lf 101717107875993) (lf 136904835915945) (lf 11275378728)) (node (lf 2214830107) (lf 13624713411) (lf 1720498) (lf 1884305)) (node (lf 100616656707747) (lf 15906611405) (lf 3227927) (lf 136352864600136))) (node (node (lf 368657) (lf 132503030849709) (lf 68725718605853) (lf 3342687)) (node (lf 1237015) (lf 103916399648923) (lf 130857723322538) (lf 1917061)) (node (lf 14832607389) (lf 1468220762757849094) (lf 141304224653533) (lf 15436283928)) (node (lf 10920688686960707141640) (lf 16040845519) (lf 3408169) (lf 16913318012))) (node (node (lf 647185) (lf 33538661720085) (lf 6376087583) (lf 3252619)) (node (lf 6715326495144419672198) (lf 68723570860077) (lf 7584211023) (lf 12483354682)) (node (lf 14966841503) (lf 1477220814650114056) (lf 17249018097) (lf 100067638165556)) (node (lf 102815948431523) (lf 14430134419) (lf 3424567) (lf 102815948431523)))) (node (node (node (lf 1335443) (lf 12684992677) (lf 14430052505) (lf 3424585)) (node (lf 1319057) (lf 105015777091735) (lf 23891312676) (lf 3441023)) (node (lf 102815008792731) (lf 105015911309487) (lf 132507192107217) (lf 12080021521)) (node (lf 99517145063587) (lf 1053955576194228418) (lf 3195149) (lf 117660227125306))) (node (node (lf 581639) (lf 16040452263) (lf 122610245066907) (lf 3424599)) (node (lf 1677893651) (lf 136901614280873) (lf 132506789159081) (lf 12214902838)) (node (lf 6241394717) (lf 945866985711370435) (lf 3080313) (lf 16107315312)) (node (lf 127005875314855) (lf 7449747535) (lf 3195163) (lf 15705227350))) (node (node (lf 9887797121271134814212) (lf 1080961229026328720) (lf 14832853197) (lf 3424613)) (node (lf 47830836387863) (lf 855787295844221098) (lf 132507057873101) (lf 16644087928)) (node (lf 2214846487) (lf 127007486173379) (lf 140754468831420) (lf 138548666662936)) (node (lf 128104447402149) (lf 62127843418185) (lf 3195179) (lf 136355548954736))) (node (node (lf 1302673) (lf 1387141674136010772) (lf 14967070935) (lf 3449251)) (node (lf 18143619768341) (lf 8389107757) (lf 132507192090831) (lf 14362402902)) (node (lf 2214830105) (lf 15638012103) (lf 3195139) (lf 119858847760436)) (node (lf 129204361715875) (lf 6241689621) (lf 3391803) (lf 129204361715875)))) (node (node (node (lf 1089541) (lf 1433647) (lf 16711753881) (lf 3342667)) (node (lf 1812111379) (lf 855785096552530086) (lf 1071984270166769830) (lf 1089543)) (node (lf 120409073885339) (lf 105015844126878) (lf 132507057856689) (lf 12482723857)) (node (lf 810740302977712260) (lf 6241787981) (lf 3162383) (lf 131953878499386))) (node (node (lf 1630343) (lf 3288719401) (lf 999920078253867162) (lf 3391835)) (node (lf 3557007381) (lf 1116994424628641944) (lf 1080992019110232232) (lf 13422862408)) (node (lf 10805813403) (lf 598085) (lf 17249018089) (lf 16912621692)) (node (lf 127005875364007) (lf 7449862223) (lf 3211553) (lf 15436824666))) (node (node (lf 1286277) (lf 12148170899) (lf 139103053766813) (lf 3309935)) (node (lf 47832447049751) (lf 855786745484361882) (lf 139104396091597) (lf 1187975)) (node (lf 10551960966121102983190) (lf 8486430125394151096454) (lf 25636487262) (lf 109962437656616)) (node (lf 6789194545579406164104) (lf 14027448521) (lf 3375413) (lf 6789194545579406164104))) (node (node (lf 1433735) (lf 103915996881045) (lf 14967038111) (lf 3187075)) (node (lf 1261025489527685128) (lf 103916399665325) (lf 131407411994831) (lf 1884295)) (node (lf 725166411895472272) (lf 1663051) (lf 3350935) (lf 136351522422836)) (node (lf 1053937981860438178) (lf 186923151294484) (lf 3375425) (lf 1053937981860438178)))) (node (node (node (lf 565253) (lf 7449468967) (lf 1558297154291458122) (lf 3375445)) (node (lf 10403094675) (lf 855784546461073558) (lf 136905372803303) (lf 1187973)) (node (lf 120409073868947) (lf 175925887369248) (lf 9445818464107209818288) (lf 14362484822)) (node (lf 30239724216359) (lf 15906480331) (lf 3293455) (lf 119860189937736))) (node (node (lf 79791760605864921497911300) (lf 62125695672361) (lf 1810525) (lf 3342685)) (node (lf 99516339626131) (lf 172627352576026) (lf 131407546245291) (lf 14630821978)) (node (lf 10805813397) (lf 112163609419908) (lf 2072701) (lf 102264782405656)) (node (lf 1384489) (lf 13893198023) (lf 3162407) (lf 138553095848026))) (node (node (lf 1679533) (lf 12550824099) (lf 1826911) (lf 3441009)) (node (lf 118209782161559) (lf 4094124061) (lf 1080994218401956012) (lf 12080021511)) (node (lf 12819095707) (lf 44535120453701) (lf 25636487262) (lf 15704850472)) (node (lf 8560118009301034107016) (lf 16174948553) (lf 3506485) (lf 8560118009301034107016))) (node (node (lf 1695919) (lf 828761849185206420) (lf 1827025) (lf 3416479)) (node (lf 1269787) (lf 139100906021021) (lf 1076488969238724782) (lf 16107233392)) (node (lf 12013854883) (lf 120410282221763) (lf 3514795) (lf 117659958689846)) (node (lf 4094009381) (lf 188022797295638) (lf 3506497) (lf 4094009381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a023eac1af0931 0x1f662a087d78af6 0x16623edc59900d9 0x4036856f0cf2) (w 0xe161c2832e8fbb 0x1823efc2ed0a85 0x14aa3f0c4d509a6 0x1f962c187e38cd2)) (q (w 0x1a2c2f147e78c56 0x16323f5c6690fd3 0x1fb6027856b0cee 0xe2c26447ef8002) (w 0x15ae2b580008fe3 0x163a3f9c56d0162 0x16642c7c04f0ae2 0x1fde11681808feb))) (q (q (w 0x132c109839f00c1 0xbfc3f047f9898e 0x1ff622a80608ff7 0x1fb6000818b0fd9) (w 0x1ffe2bc85d904d5 0xa22400c66b0162 0x15f4328480381a2 0x201e08f8436900b)) (q (w 0x1934404c67f0cd5 0x20360f282d29017 0x203e29282c7086d 0x10ea408c39f0a99) (w 0x81c0304813873e 0x8c40404815873e 0x206627684ca902f 0x206e0d484a70931)))) (q (q (q (w 0x205a40ec1f30995 0x15bc0004817878a 0xe74408456f8ae2 0x204617282688ae3) (w 0x207e12882a50535 0x14c4404c8090bb1 0x160c34485589043 0x14d4412c6691047)) (q (w 0x160c344855a904f 0x14d4415c6691053 0x18263338608905b 0x1a3a417c34d0931) (w 0x20ce31788318cde 0x20d62be86710a69 0x172a309c57f0c25 0x160c2f64835906a))) (q (q (w 0x170e33385c28bdb 0x20de30886630ce1 0x20e6336866f0cbd 0x19a441dc68b0d11) (w 0x20fe33f8620907b 0x19242ef48418c1a 0x1892422c6271087 0x211e1fa86510cc6)) (q (w 0xa6a424c57f0c4d 0x9b2425c2510542 0x14c4335867f0bb2 0x213e41e852e909b) (w 0x21462bc866b0a5d 0x16042f048538c42 0x215627284948bc3 0xfd23f2c7e50bc5))))) (q (q (q (q (w 0x19ac42bc5790c42 0x216e00f801b10b3 0xfd241ac8350391 0x19f242ec01f0036) (w 0x2186335885f8cfe 0x15122bec57d0b95 0xa9414c45cb85c2 0x6bc360486384a2)) (q (w 0x15e42e381c90d4a 0x6440f83f50c42 0x72600f801d0036 0x176c2bd86810a85) (w 0x160c32d850690cb 0x139c2ab45838d12 0xff41da855690cf 0x21ae41485d690d3))) (q (q (w 0x16642d7c6790b5d 0xb422ccc06d0216 0xedc2ac486d84a6 0x19b4296486f8ab6) (w 0x19bc2fd48718af6 0x15ec33648738cda 0x178c34585f68af7 0x20c641885588bc7)) (q (w 0x1822d5c6490b55 0x19fc326487589b2 0x21de42785568c9b 0x155a2ecc67f0bb1) (w 0x17642fc4879875e 0x21f6116808090f7 0x124a425c1af1095 0x6740e4487f869a)))) (q (q (q (w 0x6bc24a41c9903e 0x220e3eb86229103 0x172243ac4d710e9 0x47c16b45c98cde) (w 0x221e1bb8422910b 0x9b2444c4090d71 0x222e313857f0bbe 0x6c0e486a910ba)) (q (w 0x34435680c7003a 0x15dc2d041c99112 0x1686323857780da 0x190242dc85b0a5d) (w 0x216c36646418cee 0xeb443c41c98392 0x216642c852e90f3 0x213600e801b1099))) (q (q (w 0xea2444c2e10a85 0x90c0e643d587aa 0x223e345862a911b 0xff2317c66f0c5d) (w 0x90c18d48919066 0x225641d867a9127 0xac429e48978a82 0x226e0ce84949133)) (q (w 0x127244ec21b0641 0x198c308489f833a 0x22860d3829a8c23 0x124a451c4e50aad) (w 0x115c3fe48a58696 0x229e01c80f88ffb 0x1482454c4090e3d 0x10243ce48ab89ea)))))) (q (q (q (q (q (w 0x116c27048ad8822 0x1252457c3a700c2 0x772458c4f50366 0x16c18348b3835e) (w 0x191432b43078612 0xc2603684eb0b3e 0x195e2a088510cf9 0x1512428c0b504d5)) (q (w 0x21241f948b585da 0x19ca342c685116f 0x15b42b548b7916e 0x15e433e87de8ad7) (w 0x14c445cc66b0adb 0x22f605a83f29177 0x1cca336c7d90cd9 0x117c24548bf8a56))) (q (q (w 0x16362c6804e9183 0x9a2461c1af053d 0x2d41fa48c585b6 0x232606b8288918f) (w 0x1002465c0d10801 0x7f418d48cd8682 0x1b2467c1ff03fb 0xd8407a47f58fea)) (q (w 0x20c42f343618802 0x1fba468c2871063 0x20c469c0af0166 0x1c7246ac6d50d36) (w 0x10fc1f848d78822 0xa0c12b80c291b3 0x236e028869f04f6 0x5246ec33707e9)))) (q (q (q (w 0xa2246fc25504ae 0x15942a647eb8fd6 0x238e401871491c3 0x2396152825104f5) (w 0x1cca3ebc7d70c9d 0x1f5c2a148e78812 0x16062c086008faf 0x10f2300c82104e1)) (q (w 0x11442a848e9871e 0x23b60da849891d7 0x14f2477c1b50939 0xfac09048f1855e) (w 0x23d644785d691e7 0x24404682a91165 0x117c21f848a91ef 0x218c38a48f98a82))) (q (q (w 0xcdc1f848fb818e 0x23fe121850691fb 0xffa47ac8f504d5 0x29407449018fce) (w 0xffa052c06f0dae 0x223c334490381a2 0x15fc31983fe920b 0x241e12181ca8aff)) (q (w 0x242601c81891119 0x242e31986490bd5 0x20b2486c2db057d 0x22dc298490f88be) (w 0x179e33785e6916f 0x24462ad82870d1e 0x23f2489c0b504d9 0x9a2310c5790c42))))) (q (q (q (q (w 0x20a433d49158312 0x24661768545122f 0x196a48dc8950a89 0x141448ec6890d16) (w 0x15e433e8540923f 0x4408f88e88af3 0x166e2cd806c91d3 0x188629586210cd5)) (q (w 0x1c8c490c4611059 0x24963f4861e9247 0x249e007801307d9 0x344481890b0511) (w 0x224644885569217 0x123c0c488db0e21 0x1c340ca84c50a96 0x127429d84a7036a))) (q (q (w 0x1c9c451872b0926 0x107c1a0871506ee 0x194423083fd1206 0x198c31586350d12) (w 0xfc430f86250d16 0x1174384871d066e 0x248c39984150822 0x14434f8055087e)) (q (w 0xfc2029c72300a6 0x210c135405590a6 0x188438e43778c4e 0x1c7c45484070e66) (w 0x1982029c43f00a6 0x13942ac441f8cc6 0x152e0d4849488bb 0xd92313c45100a5)))) (q (q (q (w 0xcdc1fc462b866e 0xd4407384048ca3 0x29c09046618022 0x183e337860e814f) (w 0x16a2331c2430641 0x19bc32745a98cde 0x1a2612c85268c9f 0xcdc1f887d90c45)) (q (w 0x188a421c7370fb3 0x10fc3ec46238cde 0x235c02984510e6e 0x1a7c36b88de80a7) (w 0x228e121850a90a7 0xe3a2cbc6770b2d 0xcb621b8439065a 0xd9a43ec03510f9))) (q (q (w 0x12b447848419082 0x235e17087949153 0x9fc13d81430185 0x17402f830491b7) (w 0x248e1d583fc91bf 0x24a622c845b00c1 0x1562495c311102d 0x11ac2ad491f923e)) (q (w 0xc5403d8312925b 0x4ec2b880608627 0x137a18ac4350426 0xa7a497c05d00b6) (w 0x6bc14b4931836a 0x181633b86049267 0x136e26d805f09b9 0xb5c167813b0ff1))))))) (q (q (q (q (q (q (w 0x1fe6063829c89bb 0x141c2a1885f0cb9 0x24d61f185268cbb 0x150a49bc1f3059d) (w 0x150a33ec67f0cfa 0x5f41674939912a 0x7c4167493b82fe 0x24fe10c8286927b)) (q (w 0x250628d83a10a41 0x197a4a1c52505a1 0x11841fe487190e2 0x251e10f8286928b) (w 0x1b24a4c20703ed 0x134403045978b2e 0x584168494b899e 0x253e33e866a929b))) (q (q (w 0x9a42edc66f0bb5 0x25464a7852e8cdf 0x254e28d83bd0a45 0x12724aac91d0ab1) (w 0x964499495786a6 0x674466849a92b3 0x940cb48cd8516 0x6560128194832f)) (q (w 0xcfa0ccc0250331 0xd40dd433f804e 0x6f601a81bc8377 0x93a0cdc0250335) (w 0x8c062424f8122 0x6e601a81b8818b 0x3a2075c03301d5 0xcc07340e98066)))) (q (q (q (w 0x205e01b881681cf 0x5da018c0310085 0x2441264043811e 0x30e01180c282ef) (w 0xcf2126c09307c1 0xdc1ab433d804e 0xd6601b835886af 0xd6a1aac03706a9)) (q (w 0x129c47b435b806e 0x2e600d80b887c3 0xf4a01fc019007d 0x6401d43d38116) (w 0xf600c803c8077 0xd121e8c08b07a1 0xbc1a34345805e 0x68e01681a2868f))) (q (q (w 0x632016c02d0341 0x21c0b8418d803a 0x686044824482e3 0x24c206cc02b01b1) (w 0xdc495424584b6 0x23a61f588e891ef 0x2330c00d0cc1 0x15d400045738ae6)) (q (w 0x15d62c9804e8003 0x13a2c8c591009d 0x1674036404f8b2a 0x1b62cf806c8b27) (w 0x55a04dc5a30135 0x192431941578b66 0x26e324809a8b2b 0x17ca2cec6030b59))))) (q (q (q (q (w 0x180c0ab459f8c06 0x168e345863482af 0x18da2d6c67f0bdd 0x19dc2df45b38cfe) (w 0x16ee33c85ba8b7f 0x18522e7c6790b9d 0x19e431d45ef8cf2 0x162633385888be7)) (q (w 0x169a2d2c6670b49 0x199c2de45a78cce 0x15ce33385728b7b 0x164a2bac6550ae9) (w 0x19142c545938caa 0x632280008b17 0x13a036c64500d9 0xcc00a404f8bea))) (q (q (w 0x1e603c80148067 0x5201ac0350029 0x1d400a4037806e 0x1de03b801480eb) (w 0x522fac6d70029 0x1b9c00a46038de6 0x18ce36e80148c2b 0x5231ac6f70029)) (q (w 0x1b8400a46378db2 0x191637580148c77 0x52324c6fb0029 0x1c1400a46558e06) (w 0x19de37180148ccf 0x5233cc6ef0029 0x2404040158dfe 0x2e00580808013)))) (q (q (q (w 0x202006c00d0101 0xa401f40818d32 0xee014803a807f 0xfa01ec0290079) (w 0x21401d403f810a 0xf6042803c8077 0x17d2018c0210061 0x1a7c04045f58d3e)) (q (w 0x180e35f86028103 0x18ca30ac6b30c29 0x1b0c31a46338d4e 0x18de35186368c6b) (w 0x191231dc6ab0c75 0x1b1c32446458d6e 0x195636786548c93 0x19da333c6d30ccd))) (q (q (w 0x1aec33c46778d5e 0x5636580148cf3 0xc6a330c3e50cc1 0x81c26545e38bc6) (w 0xe2c197467f898a 0x9f410781948d17 0x624408469984fe 0x131433f84e28d3f)) (q (w 0xdc01a849c8d7f 0x9401182828d9f 0x48602e81208da7 0x1a7e17288650d3d) (w 0x125424e836f0975 0x1b5e10084c686df 0x1b663a280d10f01 0x9f414182550329)))))) (q (q (q (q (q (w 0x1b8612a85268dbb 0x1b8e012802304fd 0x131a373c4a10925 0x1272375c1f31296) (w 0xe40e646ef8366 0x1bde0f984dc8de7 0x245237dc2e10635 0x1c0e43586ff85b6)) (q (w 0x72a382c33907e1 0x169c2cd4811833a 0x2400586028b4f 0x14f2391c723001a) (w 0xf141aa486b893e 0x24c60d181ca9257 0xa624adc18504d1 0x224c3e7495d81be))) (q (q (w 0x1bd43fa495f8ec6 0x13b424949618e4a 0x2596220870492c7 0x10da4b3c7e10a9d) (w 0xc562a8854d062a 0x123a2ccc21d0b31 0x208413449698312 0xe41b548218312)) (q (w 0x25b601c81ca92d7 0x25be00680090069 0xb8c4b8c0b704d5 0x25ce0f484c685c7) (w 0x3624bac337091d 0x36614489470b4e 0x169e10d821f0389 0x25de04280890399)))) (q (q (q (w 0x25e60da835312dd 0x7d24bdc37707e5 0xe641fa497d82fa 0x16340b880b507e6) (w 0x49c11e85970b6a 0xc6c0a9821d076e 0xaf42ac855b063a 0x20ec42485f9057e)) (q (w 0x175c2ef85d90bda 0x128443f45b585b6 0x260619b836692ff 0x21a24c1c3b507f9) (w 0x2c41f9486988d2 0x640e480f4930b 0x2541ff41c98036 0x26260058654930f))) (q (q (w 0x42a4c5c00b0c65 0x2c31d498d8b5e 0x263e3888009001a 0x131a173c2e70a85) (w 0xda438d499183c2 0x173c0f149938682 0x54c2cc49958fb6 0x9ac15f82bd0162)) (q (w 0x265e0db849c8b33 0x10ea4ccc5930b71 0xe41b3416182c2 0x10841c984249337) (w 0x109612d85268727 0x26761f5825d0a4d 0xe3a0b0c1610869 0x25c161499f877e))))) (q (q (q (q (w 0x268e16d88929343 0x182a4d2c2e50a85 0xb9449c49a7911e 0x26664cc81709273) (w 0x72a4d4c9a706c9 0x257a4d5c21b043e 0x19d42fc852d05b6 0x257e37f85e10bb2)) (q (w 0x163c199844107e1 0x164c3ed864308da 0x26be19c8968935b 0x18723f9c7f30b19) (w 0x10024d8c3d1009e 0x25da4d9c02f0056 0x13a42ac49b58312 0x22c0448508936f))) (q (q (w 0x26ee05583f49373 0x26f623b847512dd 0x26524dfc61907a1 0xaf415f818b02a6) (w 0x19ac2ec85ad118a 0x26dc43782db0a5a 0x1d8c3b0884f0ab6 0x23164af870b0db6)) (q (w 0xd52422c84507e9 0x11b24afc329077e 0x2d446e45a18b42 0x270601c8980932b) (w 0x21424e1c2130609 0xb6c20a874b0b6a 0x16d637e86c90e5a 0x268a37ec8230bed)))) (q (q (q (w 0x16d437f85d90bf2 0x122c1dc824c8b6b 0xc1409d81410872 0x15342a888df0426) (w 0x16d446249a388a2 0x105442887388b6b 0xb6c2ad868f0bb6 0x271e11d831a938b)) (q (w 0x1d6423089a30eb5 0x271422f84090822 0x23142da87650ac6 0x167c34345b58576) (w 0x22c044850a8b3f 0x54c10e87da918b 0x208e411867a9347 0x22424e2c69f0b69))) (q (q (w 0x78a448c4e70686 0x202413541f983f2 0x15ba404c0b50a5e 0x17440fc826f0162) (w 0xafc0a9806d0fb6 0x19ec2ed85ed057a 0x26dc43789a50d02 0x1c2c17289390ab6)) (q (w 0x27143b086db0d4a 0xdac38d426f8b6a 0x1252172c08b010a 0x3401945b589da) (w 0x2b413546a58016 0x6bc15481da815b 0x39e0ae80e68db7 0x150a49cc2a5052d)))))))) (q (q (q (q (q (q (q (w 0xe5c4d842f385e6 0x150c2a082f105de 0xbc40b783229363 0xbb40c4866e9393) (w 0xb5411489489397 0x21c4282494990da 0xb4410282d690e3 0x1ffe3ff85e4939b)) (q (w 0xddc1fa49cf8512 0xa224e8c0b506ef 0x275630f89d38fd2 0x275e180830300c1) (w 0x276602e805b09c1 0x276e35582530c29 0x277612882590609 0x2dc4efc3390fdd))) (q (q (w 0xac418586d293c3 0x278e02c805704a6 0x12744f2c4a506a9 0x11842ad49e7892a) (w 0x187c4f5c83b13d3 0x1144301833707e2 0x1aec0018007000a 0x104432249ed887e)) (q (w 0x1400189ed13df 0x118448549ed800e 0x2d447a890293e3 0x203c230860291eb) (w 0x99447a826308be 0xb6400380050006 0x3fc15f48f5850a 0x179430185ad086e)))) (q (q (q (w 0x242c144846108be 0x23d435582530d66 0x1c002800301a2 0x180e2a882d90a4a) (w 0x18dc30189dd0ced 0x158c4f68551082a 0x15c00380050006 0x192a301c6bb00b2)) (q (w 0x274a47ac0d113a6 0x274e12886af01a2 0x2cc05784490fdd 0x123c0c383f507e2) (w 0x1b0c253863311ea 0x1400b8003066e 0x187c34e8697000e 0x14f420886b713a6))) (q (q (w 0x199c12886af0d76 0xc00280070c06 0x126427c81b891eb 0x14ec36186490926) (w 0xd0400380050006 0x17ac2ca82af0802 0x1abc06888f50512 0x224a47ac6bb04a2)) (q (w 0xabc2f386330bf6 0x5417086d30512 0x34447a85670616 0x180c333805900ae) (w 0x1acc0018005000e 0x1aec12886af04a6 0x23d44f186a291eb 0x219413548f58c06))))) (q (q (q (q (w 0x274e29b848a90cb 0xcdc4eec2ed13a1 0x105431b84110d6e 0x180c33388f50c76) (w 0x102400380050006 0x23d612181c48c07 0x14001849f0c69 0x211413649e3800e)) (q (w 0x93a422c189066e 0x940ed81df0442 0xdaa4f6c0590042 0x19f42fc49f38c1e) (w 0xb8412186fb13eb 0x126427a81b88df7 0x184c2ff49f78926 0x180c41686548bff))) (q (q (w 0x27e600380050006 0x54c10e80990fb9 0xaf42ac886f0512 0x16b441d87e9057e) (w 0x5c297866b0cd2 0x180c32a869d0d2e 0x27e400380050006 0x1b4c35986af05b2)) (q (w 0x3f2369c25304a2 0xa2418e80c702d6 0x19a433a87e90b02 0x195401180210a5e) (w 0x1c00280030c06 0x8740a987dc81fb 0x15642ad886f0162 0x20ec13582bd057e)))) (q (q (q (w 0x19ac33485d90b5a 0x1a7434b80170a5e 0x1400186030caa 0x96435989fb800e) (w 0x202435180fd0cee 0x1400186030caa 0x1c369863b000e 0x1b0a07ec0050006)) (q (w 0x133436349fd869a 0xb6417686670a9e 0xc369863b01fa 0x195207ec007000a) (w 0xc30186d38a56 0x25fa4ffc007000a 0xfbc136497f89da 0x280e24683f49403))) (q (q (w 0x1a8a412c4e51049 0x1bfc3538809054e 0x96431d86b305b6 0xc301865504a2) (w 0x18d2404c007000a 0x14042754a058946 0x15dc32c87e9128e 0x15644378155128e)) (q (w 0x202435782890ab6 0x19ac2ec869d0d2e 0x27fc33487e91076 0x7c426340fd81fa) (w 0x281e4a385589013 0x4bc224858f1345 0x21bc15f82bd063a 0xb842ac85cb05ce)))))) (q (q (q (q (q (w 0x268e34e8697002e 0x185412987df0c75 0x1c00280031346 0x20ec33585ad10be) (w 0x27fc33a85810cd2 0xba413449a393f2 0xb6c4fd49f98316 0x268c2b2866693f7)) (q (w 0x1c002800301fa 0x19e420586a281fb 0x28263f589fe9347 0x354505c40b0cf1) (w 0x1a8c0018007000a 0x14d2504ca090192 0xb6c30186551002 0x94431d82590d66))) (q (q (w 0xc0038a090cee 0x11a44484603800a 0x8ec4a385069003 0xb7417489da9123) (w 0xc6c00380050006 0x160407e80150482 0x1400189ff0cea 0x3344d149db800e)) (q (w 0x1c002800301ae 0x4d409883f29347 0x4bc09583f29413 0xfc2506ca09063a) (w 0x248a507c395072e 0x283c2c68597075a 0x1a7434b8017141a 0x1604447866b107e)))) (q (q (q (w 0xa244d189db0cea 0x28464ff86690fd2 0x3e409a836307f1 0x163c0b780b3063a) (w 0x1adc1e783cd0fb6 0x19e420584070c6e 0x1a7434b80171422 0x19ac41f80fd002a)) (q (w 0x19d42c086730b56 0x1fa414489a313b6 0x1400189ff0cd2 0x3f400a8891000e) (w 0x19a43f48671083e 0x1c002800313fe 0x8ec4a3850886c7 0x3f427380148a13))) (q (q (w 0x224600380050006 0x276e34b80170add 0x141444887db0c06 0xa244d1869d0d2e) (w 0x19a43f483630a12 0x544ff8671083e 0x1c002800301fa 0xc84096831a81fb)) (q (w 0x139c234855c86c7 0x180e21f83f28a13 0x1c12889fb0c75 0x96435980050006) (w 0x1c00280fd0cee 0xfc07a40fd8006 0x22462248540807f 0x10024d1c83f1405))))) (q (q (q (q (w 0xa22482c52f120a 0x5542ad49fb819a 0x6e424e49ff8512 0x284e2b185509423) (w 0xc16c82ed0cce 0xd8250ac007000a 0x175c2ef888f0b56 0xd8605a89d104d6)) (q (w 0x34450a89d50c05 0x102435d80b50d5e 0x180c1b089ee8c07 0xc20486bb01a2) (w 0x180e3578007000a 0x16824eac4070c89 0x9b250ac55b10de 0x19ac2ec80b51346))) (q (q (w 0x180c32a89a38a5a 0x180e0018007000a 0x285e234834307f9 0x286629788730639) (w 0x176413580b113b5 0x123a4edc5310cd6 0x163c19983f504ce 0x1a7400b89db05d2)) (q (w 0x14c4335883f0c9a 0x25c6175897093b7 0x17644b889db0d6d 0x1a8c20985310cd6) (w 0x1400186550c06 0xeb43154a1b800e 0x286c3ed834307fa 0x184435b869d0d2e)))) (q (q (q (w 0x14c4334888f0ce2 0x195430186a30826 0xd0e00380050006 0xc840b889db0b6d) (w 0x25c44648343127e 0x19d42ec87e90b02 0x1adc298866b0cd2 0x1400186550826)) (q (w 0x1abc30186a3000e 0x24fe23089108687 0x180c35184150685 0x110c23089188687) (w 0x276e11883189233 0x282a50dc5c30059 0xc00380050686 0xb5a1a1c6030d46))) (q (q (w 0x7f4134460383e2 0xba44ad41fd85d2 0x282e22183f292b7 0xa0250ec4430a89) (w 0x3441454a1f85b2 0x288e17d82809443 0x289607e8023004a 0x23362f3862f1199)) (q (w 0x10fc1e5816b1181 0xfc44b580f707fe 0x20fc30885ab0b2a 0xe42f285e90bd6) (w 0x289e20486789183 0x1adc19b88c10511 0x18cc29c80d10822 0x9fc1588637055e))))))) (q (q (q (q (q (q (w 0x1aac07e8023004a 0x1c00180050686 0xc0028a270d5e 0x6741454539800e) (w 0x101c46e86b68517 0x18dc06880ef0cf2 0xc7412186a7055a 0x1fa42c082890636)) (q (w 0x19ac3348675107e 0x9fc140853505b2 0x1aac07e8023004a 0x14e432a86af0686) (w 0x3be00380050006 0x3f40118025143d 0xd0e1a18a278d56 0xc29c86210ca9))) (q (q (w 0xf4a514c007000a 0xa1a1e9c3670756 0x195429786690fd2 0x1c00280030a72) (w 0x7044ba46af8d5e 0x4bc2c785d30342 0x3bc34e80171452 0x86418e866b0c9a)) (q (w 0x16041a1831b0d5e 0x14e432a852f0cea 0x28a600380050006 0x1a9c36184a303b1) (w 0x1b2c0108025047a 0x160418d823501de 0x1abc0ce852f0cea 0xc29c86550686)))) (q (q (q (w 0x1752515c007000a 0x70401681a10b86 0x28ac5148335091e 0x193407786af0432) (w 0x16041a1831b0cd6 0x14e432a852f0cea 0x70600380050006 0x199c1b684cd0a39)) (q (w 0x19242768951092e 0x1abc0ce86c30942 0xc6c11a80ef0d96 0x14bc33a85810686) (w 0x70432285390caa 0x3be0038003000a 0x1aea0e0c4070cf1 0x27d418d42198802))) (q (q (w 0x90c176865c866b 0xdb611681ba8687 0x156a28ec223049d 0xf1c262453982a2) (w 0x9fc35545d5886a 0x24cc28e81d68d5f 0xd4c10c46bb835e 0xa6c24e80c70682)) (q (w 0x1b6a10cc0ef01fa 0x8401286db894e 0x158c2a64a2981de 0x28b62b3853c9457) (w 0x1312371c0fd0dc5 0xffa517c38909de 0x1a043ef4a3188c2 0x10544ee86369467))))) (q (q (q (q (w 0x1c371863b066e 0xc4f780050006 0x18d24eec007000a 0x5448486a71452) (w 0xfd4312857d13c6 0x18dc35b80b5066e 0x158c29e84150822 0x1b8c31d89dd0cce)) (q (w 0x189600380050006 0x16401080250d75 0xc31a80ef01fa 0x1aee2808007000a) (w 0xc3c04084f70431 0x18540ce82970622 0x90c37f81c50c92 0x1aec31984b50312))) (q (q (w 0x176407780fd0a02 0x223c338857d0cd6 0x189432a85350cd2 0x86600380050006) (w 0x18d230ac33712d1 0xc30a86450942 0x1a9a324c007000a 0x8643658649140a)) (q (w 0x195429a866b0c9a 0x1c00280030c4a 0x3f401180250d5e 0x15c13f830c8433) (w 0x3f4011802500b2 0xf14276835a80af 0xf7c20383750a32 0x1660138021000e)))) (q (q (q (w 0x8d60ef82350635 0x16435b86150d4e 0x16042b286c7099a 0x14bc33586750c9a) (w 0x189432a8021004a 0x1c512863b0432 0xb6402b80050006 0x841ef837480af)) (q (w 0xc440404059804e 0xa6414d81b70696 0xd0420080c70d86 0x86407780fd00b2) (w 0x19542978669111e 0x1c00280030c4a 0x76c0d7863480b3 0x1adc1adc6150d4e))) (q (q (w 0x14bc335864d00b2 0x189432a80ef0042 0x8c13c863b0432 0xc003802501fa) (w 0xd6a02cc057000a 0x9429a866b0c9a 0x189432a80ef0042 0x86400380050006)) (q (w 0xc44187808086b7 0xd6c4ea408181de 0x9e431d80590cf2 0x14001802500ae) (w 0x15e07e8023000e 0x19d435385810469 0x84012852f1042 0xb6c10c86250caa)))))) (q (q (q (q (q (w 0xc00386e30c76 0x15c02cc6b3000a 0xa64040805880af 0x100436180c70696) (w 0x223c07780fd0682 0x189432a85350cd2 0x16600380050006 0x841ba83cb0a15)) (q (w 0x19e2010c243004e 0x107c010805913fa 0x27b431985350ce2 0x195410c8057002a) (w 0x1c00280030c4a 0x1adc1ad86ae8043 0x3f401180250042 0x9e233855a8043))) (q (q (w 0x289a02bc5810635 0x61c0e2405985b6 0x118c1ff4081847a 0x41608281568433) (w 0x19520abc0cf0431 0x62c13842199432 0x32c01f423585d2 0x16342c7856b0b0e)) (q (w 0x70434e8697002e 0x215c19c83370c8a 0x1400185d912e2 0x1b4a01fc0b5000e) (w 0xc07780210552 0xfa0e0c007000a 0x70433586730b56 0xcdc4f7403f8d4e)))) (q (q (q (w 0xae400380050006 0x8413280ed037e 0x222c05a83f5007e 0xfe05a803f0312) (w 0x18cc15c884513dd 0x8d42ec866b0382 0x1c0028003007e 0x2d413280ed0042)) (q (w 0x7062518880807f 0x150a13cc15d01d1 0x254432a435b85de 0x3bc01f86ab054a) (w 0x1400186670042 0xf4c4b543df800e 0x118e30d83d38072 0x8c0128a1f07bd))) (q (q (w 0x8e01f86ab01fa 0x1400182a50431 0x28943598059000e 0x3bc01f86ab0046) (w 0x196427540258042 0xc6c10d85770486 0x1a7434b886f0ab2 0x19d42c086691076)) (q (w 0x195415086330a6a 0x1c0028003054a 0x8c51286b300b2 0xfc355802502da) (w 0x202011c02101de 0xce43f94025833a 0x256c134826d05d6 0x1a7434b8017091e))))) (q (q (q (q (w 0x13e440440178312 0x17643268016807f 0xaac32a85350cd6 0xa8c31d82a70c66) (w 0x3bc01080230d46 0xe0018007000a 0x2112002c0e50531 0x61c3f74007816a)) (q (w 0x10041d983fe802f 0x8e27684968043 0x157202cc3390fd9 0x24a42a8408188d6) (w 0x17d43f083030ac6 0x652077c00309aa 0x3f613e8281055e 0xc27286cf0c69))) (q (q (w 0x3bc32a88270433 0x4f609e812281df 0x155a127c20b049d 0x1f9c1fe43b388c2) (w 0x125e00187fa87bf 0x1822abc0030fc1 0xc40a40618006 0x185600187fc8abb)) (q (w 0x22ba312c00310e9 0xc46d463b8006 0x1956001894a8c93 0x24a226ec00309b9) (w 0xc36746978006 0xde00180368d3b 0x1e201ac0030069 0xc01940798006)))) (q (q (q (w 0x1d600180748067 0x1bda03bc00300ed 0xc37546a38006 0x1aae001896e8d4f) (w 0xc52357c00312f1 0xc4b343158006 0x1a9600186a48d67 0x275a35bc0031379)) (q (w 0x9043fa40038006 0x9fc05086488d77 0xa2406887468d87 0x58c07446c78f5a) (w 0x1b2e29282970536 0x2c00680090c6d 0x139444f46378e12 0xda367c559050e))) (q (q (w 0x12542498349036a 0x7c00e848e8da7 0x14e410d87da8dc7 0x19da375c55910de) (w 0x1c540058009001a 0x1bde0d684948cef 0xc0c2a847e18946 0xbfc31247e78aae)) (q (w 0x153a3f6c5510a9a 0x116c34b862505fa 0x51c03047ed8fda 0x20e428347fb874e) (w 0x13723fec2430a5a 0x1fde25e82110fee 0x18240ac21300c1 0x2052410c2f705f2))))))))) (q (q (q (q (q (q (q (q (w 0x205613f827b0286 0x30a42bc1f30991 0xdb414c48758022 0x15c34a436d8536) (w 0x222e154853c80af 0xb843bd489f895a 0x236e1298526915f 0x1502433c83b10cd)) (q (w 0x47c16a49098886 0x238626688e09253 0x27613f809d0c91 0x13a418e8a0d1331) (w 0x11a423586d50106 0x283411d89989297 0x1b54041831b063a 0x231c0c6848e92b7))) (q (q (w 0x5bc2dd858f0672 0xc7412082430dd6 0x20c34d87090636 0x19a441d883f0daa) (w 0x19ac32686750b02 0x252c38f49678a56 0xb644b380ed0816 0x19d42c0866b107e)) (q (w 0x252e31385550a56 0x12ea4b3c6270aa9 0x25be24e849303a6 0x1c524bcc6270a99) (w 0x274438882a51216 0x90c02b855a937b 0xc5c431405785b2 0x1c5405a871105f6)))) (q (q (q (w 0xffc48183f5018e 0x192c329888f1092 0x77a329c07100de 0x60c393870d094e) (w 0x26f4329848f00ae 0xcdc39584cd0e5e 0x1cc23e88eb05b2 0x117c048808d00de)) (q (w 0x24c04786270916 0x1c24208871d12f2 0x15e204871f082a 0x189c245845f1051) (w 0x132a046c093011e 0x2343f1409183ea 0x256a02bc0570e66 0xe2c21a408d84ce))) (q (q (w 0xa04292885303eb 0x60c04686538e22 0x2374076848f0156 0xfec38e8419066e) (w 0x1cac33a8581107e 0x1ccc295866b0c9a 0x2ac05a8652811b 0x1cac41f81831406)) (q (w 0x104c384852b0cd6 0x11843918549011a 0x11a4037807100e6 0x20b422f872f08d6) (w 0x158c39986270aca 0x6741b7465380ae 0x1ff412184e5038a 0x1cbc39982a10e1a))))) (q (q (q (q (w 0x714489898e838b 0x194c39388030e2a 0x19c42be866b0bb2 0x1c2429586690fd2) (w 0x1c8c2a4808d0826 0x1bc038807308c2 0x117c397846b08d2 0x1ccc3138565105a)) (q (w 0x30a0e2c0570ac6 0x94413e852707d6 0x280c489465380a2 0x1cc329898f016a) (w 0x238c384807100de 0x2342098709038a 0x20fc234846b0a92 0x19a43f4866b0bb2))) (q (q (w 0x1184391872f0a56 0x117c037807100e6 0x158c3998565105a 0x1562046c0570c4e) (w 0x14ac334883b1296 0x1594416808d0e5e 0x23602b85630e66 0xa0442982510cc1)) (q (w 0x2d40c187270e22 0x152446e848f0156 0x71619b870900de 0x5440b782411359) (w 0x26dc437831d0636 0x1a6c0e2896705b2 0x101c38e86d50106 0x20ec335883f0c9a)))) (q (q (q (w 0x14c433a85810cd2 0x23438f840b0e12 0x158c399882d08be 0x15e02b85650e5e) (w 0x2361d683b70a09 0xa020e2c2ef0635 0xeb629283e70186 0x123c22481ff11a9)) (q (w 0xcdc46e85430a82 0x19ac326883f10be 0x1cdc203871d0a6a 0x239c384871f00ae) (w 0x19b439b46278e3e 0xe4446466180ae 0x1cae02b88428cdb 0x1c7429584110e65))) (q (q (w 0x201a330c6610e56 0x20ec434472b87d6 0xedc4c147fd911e 0x33c23583fe9053) (w 0x9c605a8270819f 0x163c421c2ef12a1 0x112422580830d36 0x214e02b87370cc2)) (q (w 0xb841f588070e31 0x1394250831b0da6 0x1f6c2ac87270436 0x33c240841910a6) (w 0xfec36a80830ad2 0x19842218723087e 0x14a4037807100e6 0x1604334888f1076)))))) (q (q (q (q (q (w 0x1cdc384852f0cea 0x19a43fe862700ae 0x1fa447186270a5e 0x189c384852f0cd2) (w 0xcd416c86528da7 0x19842218723054a 0x1cdc037807100e6 0xf84386824300ae)) (q (w 0x1ccc2b3872f0e4e 0x272c34046538da6 0x194c4c7872f8fbe 0x1cdc39383e10e1a) (w 0x1bc038807300ae 0x200a329c6d30e66 0x2d417686d38ffe 0x3442f282888fff))) (q (q (w 0xfa429348078cfa 0xa040bd85f510a7 0xb44167811f0186 0xb64170871904a6) (w 0xc643ff8711100e 0x110c39186530e2a 0x1bc02880730cc2 0x1c2402b873700e2)) (q (w 0x207c18c46538c4e 0x1bc0bd817905ae 0xb5a330c25300e2 0x1264388c31902fa) (w 0x198413f853b054a 0x10bc06185f506aa 0x149c1f583e9014a 0x11f4038805104a6)))) (q (q (q (w 0xffa028c07300de 0x1a3c317890311f6 0x1bc02883170ab6 0x117c1fd870900e2) (w 0xf84422870c80a3 0x263c05a87ff0e2a 0x1cc037807100a2 0x122c384871d0e4e)) (q (w 0x24c04780530822 0x15c39b86270ca6 0x20ec47c855a80a3 0x14ac335866910be) (w 0x24c04780510e66 0x14602b87370ca6 0xc82029c23b0d75 0x1c62dc806f82e2))) (q (q (w 0x144235840b0e3d 0x23e20a805080e7 0x23c39980731059 0x112419983f080e7) (w 0x1a6c421858c8127 0x1ccc02b87370106 0xbbc4a740a5811e 0x23e04788be87c3)) (q (w 0x16e40b8889d0ab1 0x2941f085750b2e 0x3b436a80830d36 0x19a43fe883b00e6) (w 0x102c38f80570e6e 0x23c33a858100a2 0x20e225854480e7 0x24c03940a585e2))))) (q (q (q (q (w 0x19ac42f80a5107e 0x144209871d011e 0xc72028c0570e6e 0x13342a64057825e) (w 0x23e194835680e7 0x24e21abc95511fd 0x246c2ac43e184a2 0x17d60d3829688fb)) (q (w 0x131a313c83f07e1 0xbec2aa465383e6 0x1a6e0bd81948cc3 0x21920dec17f0379) (w 0x67442a46bb85da 0x5fe0bf81b88dab 0xdb2384c2e11125 0x944324809d001e))) (q (q (w 0x37c151829a86db 0x5e424c470d84a2 0x16762ce86288e2b 0x21f2355c00b0d55) (w 0x2c34e471980a2 0x1c760288009001a 0x1c7213cc0a304f1 0x1f643be471f914a)) (q (w 0x2400686348e47 0x39a393c0510016 0xefc04740a38146 0x39e113897c811f) (w 0x2582399c4f50fc1 0x99413747378d82 0x16600e805884df 0x18200bc01d002d)))) (q (q (q (w 0x27123f0c0510272 0x1443554807837e 0x205a42ac22f0d57 0x24333486982c6) (w 0x21f6028800b001a 0xaa416b817d0375 0x22360d582968377 0x1a9602880090d49)) (q (w 0xe3a44ec1890ea9 0xe2c1aa48a5873a 0x245c44448bf8712 0x238e4c882c091ab) (w 0x2222473c1a903b5 0x210244ac559112a 0x8040bb48418072 0x150247dc51b11f3))) (q (q (w 0x58c054491b922e 0x38607080749273 0x252e17782410635 0xb524a7c85f1111) (w 0x12a44174955822e 0x256e2538494905f 0x1842298111086d 0x7da4b0c0510706)) (q (w 0x15321c3c013070e 0x10023f3c0510fce 0x8bc0dc49679352 0x25360b3894c92f3) (w 0xa6c24c88690929 0x344c5486980a2 0x155c263497d80a2 0x844141498380a2))))))) (q (q (q (q (q (q (w 0x144410498b8426 0x14400689889043 0x153c10882809313 0x6624c8c0510006) (w 0xdc24d49a9841e 0x1aac004800d0016 0x27a43df49ad80a2 0xb3c0af813c937b)) (q (w 0x14424b413d85aa 0x155e0288556892f 0x205a030c05100c1 0x144018481780a2) (w 0x1576028855c8063 0x189230ac0510c29 0x14431d462580a2 0x195602886548c77))) (q (q (w 0x1a5a26ec05109b9 0x14447b469780a2 0x36028800c91ef 0x2a004c0510011) (w 0x144351400b80a2 0x1a9e02886a68d47 0xc52357c0510d5d 0x144359431580a2)) (q (w 0x1ade02886b68d67 0x1fb2001c0510005 0x14440a47ed80a2 0x1fee02887fa902b) (w 0xc22028c0510fed 0x1fb2184c55910de 0xe7c27147ed8aca 0x207426384970426)))) (q (q (q (w 0xbfc17e80608fef 0x7be0f7800a938b 0x24ae24a892b0931 0x15442a684d70005) (w 0xa84128881493ab 0xc6c43d826893af 0xfa41f5863484d3 0x132c33f80e690f7)) (q (w 0x45c1c1806093bb 0x108a4f1c437086a 0x6bc14d49ed8886 0x2586239896093df) (w 0xd522e5c8610b95 0xe441a43bb8776 0x218602d8194906b 0x34004800b0cf1))) (q (q (w 0xd4c00480368cf3 0xa8449949fd86a2 0x16f42c84a0384a2 0x146410681768b7b) (w 0x13dc3524a058a42 0x8f40e64a1989f2 0xd4424e4a1f919e 0xc3c188871c944b)) (q (w 0xda47bc35311ee 0xd243ea4a2786a2 0x167c15f47d58952 0x28a60c982828b3f) (w 0x288a473c18f11cd 0x13642a74a2384a6 0xfa40fa4a358602 0x28de116831883eb))))) (q (q (q (q (w 0x19544aac82112a9 0x28e612984c7099e 0x155251dc3a70989 0xdc419e4a3d938a) (w 0x290629587ca947f 0x290e03e807f062d 0x29160b3815f0871 0x131a523c8070eed)) (q (w 0x602524c2310452 0x97c2934a4b83da 0x17402f830a949b 0xcfc0088120949f) (w 0xfac03b4121867a 0xfac03c4a5187d2 0x15ec5204a5387d2 0x2842520c55b0d1e))) (q (q (w 0xab413e4a11894e 0x227644e876894ab 0xd9a52bc25104fd 0x72435045ff8bfe) (w 0x94404e829a8d43 0x296e15f879894b3 0x1e6c3b288070ef1 0x1e64523876294bb)) (q (w 0x297e27d871c948f 0x57c03a83eb086d 0x298e410828094c3 0x1cfa532c49d0f81) (w 0x295a533c78f01a2 0x51c1404a698542 0x114c0304a6b828a 0x298e1298a6294db)))) (q (q (q (w 0x29be11482230429 0x1d2538c1890ef1 0x231c3a7411b8236 0x6940c04a738ef2) (w 0x131411584c894eb 0x29e615b869894ef 0x1ecc3c4890b0e99 0x1bbc34e4a7b905a)) (q (w 0x4cc02a4a7d8e3a 0x16f40c64a7f90b2 0x2a0605a88588b7b 0x6c629281b1053d) (w 0x7a421c811100c1 0x6c401a41e98986 0x6c6292829f0d56 0x9ea261c13b014d))) (q (q (w 0x1752541c2510542 0x56424545d58712 0x10e2542c4730872 0x19920aec16502ba) (w 0x9bc3ba41658c26 0x20dc4b546658f2e 0x1aac352829c906f 0x4be09783228d57)) (q (w 0x25ae17082ed0ed1 0x29a2e5c5cb0a55 0x29e292843b02c2 0xa0413d82b10185) (w 0x2a261288526950f 0x2a2e3ae86ff0ee1 0x3a2546c1b7052d 0x29dc27e415d82ba)))))) (q (q (q (q (q (w 0x2a3e42b8079098a 0x10e2525ca4b0015 0x1272548c11d08e6 0x7cc16b4a9382fa) (w 0x1e403a8a5e952b 0x29c43b24a9780ee 0x2a66252833c94e3 0x60254dc25f152d)) (q (w 0x6cc0054a9d83ce 0x1272525c25f1496 0x149a54fc3c3078e 0x47416b4aa184c2) (w 0x2a5612f8a949547 0x3249bc25f126d 0xfa40b085d514ee 0x28fc1938a410bab))) (q (q (w 0x88424e4a4188be 0x2a9e41082ce954b 0x10d2554c5db10a1 0x28fc19383e91482) (w 0x486090843a9483 0x1d7c3b980070e91 0x25a43af4aab8f46 0x2a961128aa4955b)) (q (w 0x193c556caad0ee5 0x149c129855b0d1e 0xcc61f4833108be 0x290419884a70f81) (w 0xcc651f83270baa 0x2abe23884730019 0x1f02090c07b0241 0xfa40908ab1894a)))) (q (q (q (w 0x1a62090caaf064e 0x4845204ab38186 0xcc451f83270baa 0xcc647f87648243) (w 0x10d22eac5671509 0x28fc1f483270242 0xc9e252833e8243 0x298c1298203154d)) (q (w 0x20841298a86947f 0x149421489cc9483 0xe8c1b8833e954f 0x47421e41218242) (w 0xc321b8c3e9001a 0x113c53643a3841e 0x24f6524893c94db 0xb5a404c4f11011))) (q (q (w 0x244c44a498a4a 0x2ad61b9848a9313 0x47c39589cd14d9 0x45c1bf8060956f) (w 0x2ae61f48437086a 0x24a244bc8970ab1 0xc3c005492984c2 0x130416a4abb8622)) (q (w 0x2af64f184390a4a 0x3da55fc16f0fe9 0x269207bc15502a2 0x30414149a590be) (w 0x36e06d80329583 0x2b0e22584490b19 0x2b1603e84730659 0x56409bc1370085))))) (q (q (q (q (w 0x112c504854482b3 0x11ac3ed858f158f 0x1a6e101869a9593 0x712041c2f50105) (w 0xe0c1d441c5847a 0xbd622888e0847b 0x217c17880570a89 0x15e33a85810cd6)) (q (w 0x133c1c1844f0751 0x2b2e0f5806091c3 0x2b3604480870641 0x2b3e19c844900a9) (w 0x3c607883451209 0x15640b8821f0396 0x16dc30382370642 0x11ac567858f1592))) (q (q (w 0x1bd439287ad08d2 0x19c42be883f0d82 0x19d42c086691076 0x19ac42f835b014a) (w 0x1562568c35d080e 0x2b442954ad38b4e 0xbd425c875d0f8e 0x45c56544b98f82)) (q (w 0x208412982d1059e 0x12e625c882c95a3 0x25f256ac0030aa9 0xc3c4c4497d8012) (w 0x12e43e24ad78622 0x2b662ed8a328973 0x1a8a56dc261156d 0x64c10a46a384be)))) (q (q (q (w 0x2b7617b824b03d6 0x131a470c3dd11c1 0x2362412c1f3104a 0x2366295866b107e) (w 0x1cac31a845d12e5 0xcdc0f587f111b2 0x1e8429586691076 0x1cac412863488bb)) (q (w 0x14ac22e8a6d03ea 0x117622f84b9095e 0x12be129895500c1 0xe2c517880906e1) (w 0x12bc1c184c88973 0x2adc49c8008895f 0xe0c42b47f184c2 0x20960a0848a9013))) (q (q (w 0x215e08b8a6d157a 0x150c21f82d91579 0x19ac42f87c70a82 0x134432a81170a56) (w 0xdaa22ec45f08ba 0x253c33548d98076 0x1f1c295845d0f26 0x134456e445d8f82)) (q (w 0x117622e87c49273 0x2556267812111c1 0x18aa22ec45d1059 0x1f121dac3b5075e) (w 0x96c2fa445d88ba 0x25ce16d831a8beb 0x236217ac2f508b9 0x224191445d8b0e)))))))) (q (q (q (q (q (q (q (w 0xbd43e048d9810e 0x28be00780c285eb 0x23ce21a88f30871 0x189255bc22905a1) (w 0xb52412c515104a 0x97c54e4add84be 0x6540bd84ae953b 0x12be2678808832b)) (q (w 0x14142748ac90ab5 0x20ec3fe835b1362 0x19a441f885f083e 0x14ac3d6866b0ce2) (w 0x101c36086f50e4a 0x1f0c3e386570892 0xbd43e284b306ba 0x2b7e0f981809593))) (q (q (w 0x18fe027863f0899 0x2b8617a84070965 0x155452a80c10aad 0x15241ed823c95c7) (w 0x155422887e70006 0x8f622885570242 0x3bc21c84c10301 0xa040e980bf0272)) (q (w 0x17456a830304f6 0x95407740bf83ea 0x117c0fa80bf04ae 0x2b541818a8314f6) (w 0x45407740bf80ba 0x156c22f81f5086e 0x2b5405f818f10f6 0x20ec228823d00ba)))) (q (q (q (w 0x2b24209852b0cd2 0x2b8417a84b50966 0x104c25940bf8f82 0x2fc3e240ef85ea) (w 0x74e2ab8554817f 0x8f622a89c50a9d 0x1d1a17ac1eb1251 0x2fc3b884559346)) (q (w 0x154205fc7c501de 0x3be2ab8457092e 0x1a2a0a7c14f02e1 0x1144039445787d2) (w 0x12d637f875e8967 0x1de21cec39d0879 0xe9c47944c1917a 0xe0c51d468b80ba))) (q (q (w 0x268e1c486be90f7 0x10d251dc3890cfd 0x1e253dca6d12c2 0x2b261e283c1065e) (w 0x182570c34108ad 0x2b9e1078ae58276 0x2ba63d788030e91 0x1d52575c3c1071d)) (q (w 0x2222576c79711fe 0x1afa2cfc2e10b3e 0x273a213c42710f6 0xd243dc0d50162) (w 0xdb436589cf82f2 0x2a2420a83eb07d2 0x20fc4dd436d854a 0x34446086c69377))))) (q (q (q (q (w 0x1e0c20a87ad0e8e 0x1d742b3840906da 0x12ac3d08337095a 0x2b64545436d817e) (w 0x12b4363c7710f26 0xdb63e3836d017e 0x23060c180ab14ad 0xe0c2278a7b11e5)) (q (w 0x207a479c05d00be 0xe6c1264a8b8066 0xe9c2714ad98772 0x1306260874e95df) (w 0x252a2f1c5e3050d 0x11ac34387370b02 0x112c224880109d2 0x1f6444a88d51112))) (q (q (w 0x1bec3ae4af18f42 0xfd2579c7c70f86 0x166c3118573012e 0x222427481530d02) (w 0x200444a859f11aa 0x1f0c39286f50d82 0x2bcc25887a1066e 0x2fc1b687930f8e)) (q (w 0xdb420487ac86db 0x18544ea436d817e 0x1a2a30ac561146a 0xc1cf83a1150a) (w 0x158c22888eb0a9a 0x1bd61b680bf0d17 0x122c1c48ab50499 0x137c09d81410872)))) (q (q (q (w 0x209410988df060a 0x158c22888eb0a9a 0x2fe05f836d0dea 0xcb421c83b90915) (w 0x30a1b6c13b0282 0x192237ac09f0272 0xfac1f486cb139e 0x293c573464984a2)) (q (w 0x9fe37a827d04fe 0x28b2365c0b510c9 0x19f42f240bf817e 0xacc363467d85c2) (w 0x19f440187470562 0x1e4c05f87830f5a 0x1c20887a08d8f 0xa943b8875d0e8e))) (q (q (w 0x2fc36382ab0552 0x1c3d040bf8812 0xaae3b8875d0e8e 0x1cfc363c0070f19) (w 0xa9429e47258eaa 0x1f0c57887ac90cb 0x10243c980bf0822 0xacc29e40bf8f8e)) (q (w 0x122c09b8438939f 0x1b4e05a86d2826f 0xcb2542c3990c7d 0x50409d848b07b2) (w 0x23ac2a688df0c4a 0x2fc30a856108a2 0xcb605f85610966 0x84c46f836d0609)))))) (q (q (q (q (q (w 0x114434588eb0a9a 0xe7c26f4305817e 0x2fc2b1830486db 0x9361c4824c860b) (w 0x50421c848b0822 0x153446f85570276 0x158c228868b11d6 0x2fe05f832d060a)) (q (w 0x130a182c2130ff5 0x1fc1c342c7858e 0xe1e0db86ae865b 0x28fa259c16714c1) (w 0x99440344c380be 0x1abe12989488c2b 0x2642028c1f300a1 0x7cc3fb47fb80be))) (q (q (w 0x201e18288248fef 0x215a412c46910cd 0x224375485780b6 0x1fc608f87f08dd7) (w 0x1662433c08b1361 0x1a5c4ea4599876e 0x1424a4c565146a 0x98454d405184be)) (q (w 0x144e28988069323 0x1b2a324c3e30c91 0x2fc3e246cb85da 0x26c6256851a900f) (w 0x98e008801304c5 0x158451ac4ad139d 0x12c6258888a947f 0x24006800b0c89)))) (q (q (q (w 0x222e12489b08c8b 0x1f1a4d8c9170fbd 0x1d1a530c45f11aa 0x176c4288a9b882a) (w 0x23ac16c855b0d1e 0x1e4c22f8a610ac6 0x117c46a4807900e 0x1f9c3e040bf817e)) (q (w 0x2fc3e384510ac6 0x1d205fc7930ee2 0xa7a530c38b03e6 0x6ee12c82990376) (w 0xdc2010c0210689 0x8f42a643458716 0xf40c281cc847b 0xa5a0c2c5850b1a))) (q (q (w 0x8ec1904ab584b2 0x214c01a8a8a95cf 0x2bbc4094a8b933a 0x7c451c481389c6) (w 0x12bc4104aef89e2 0x13bc005811d05aa 0x94c0f98aef1472 0xcc619887d0895f)) (q (w 0xb3a51cc6231179 0xd414d4af18d36 0x3bc11e4af38066 0x2bd61d2833e81df) (w 0x204a450c0df1141 0x84c18648138426 0x2be6107819a95ef 0x2bee18783110e4d))))) (q (q (q (q (w 0x223612c830f1119 0x229621e88a5086d 0x218e40f871910c5 0x77257ec0b501f1) (w 0x3943524aff8492 0x146411281768d4b 0x2adc16a4b018a46 0x1aae18b86aa956f)) (q (w 0x1b1437c87290fe9 0x2a4420a80429607 0x27141d085710916 0x1144475823d05fe) (w 0x174186423d8ac6 0x29840be8ac507c2 0x29b455c815d00ea 0x273456d82d101ba))) (q (q (w 0x96418881bb05ae 0xd120ddc11d00f6 0x1d2186c07b00fa 0xc3408e8adb152a) (w 0xe863fb82d4868b 0x10dc2598a610a4a 0xc3408e872b148a 0x1fc441080c487c3)) (q (w 0x29340f586351252 0x109c227845314da 0xc341a2841507c2 0x1f403d84fd047a) (w 0xcc0d843e18f82 0x2aec31a4033952a 0x14e418e40338066 0x109e3ef87708363)))) (q (q (q (w 0x2b6c21e838915f5 0x214c5268635023e 0x105432444fd84b2 0x2a3c57b87f1854a) (w 0x2a5449b81170866 0x109a522c3eb0c6a 0x1fc42ac868d10be 0x2bec1c484cb09ca)) (q (w 0xfac31a81f3148a 0x8f43e3885309fa 0xd62213c7c104b2 0xcfc35f84571592) (w 0x18d41c581f5089e 0x150a27eca4d1542 0x139416c87f19046 0x2ada411c6a3126e))) (q (q (w 0xc6426587f70866 0x18d40f9882313b6 0x13f429283e907d6 0x8f421387c10f8e) (w 0x29b44f143e187c2 0x214c2178032884f 0x11c412c8689133a 0x3ba019c3e108e6)) (q (w 0xcc3e040ef8ac6 0x18bc4818a9a8067 0x1eb43c1855b0d1e 0xce1f0845f0066) (w 0xcc05fc807017d 0x1ffc4c740338a52 0x21f433c86770c6e 0x79455c807687c3))))))) (q (q (q (q (q (q (w 0x250a27ec72b03da 0x56402184370282 0xe7c28c40438916 0x121c24485d5158a) (w 0xd1407584ff02d2 0x12b44e7889f15b6 0x122608e807d0ace 0x1ed43bc86d30e9d)) (q (w 0x1dc436587468bab 0x201e19b89668c6b 0xb643c186350ba9 0x7a429282d50c6b) (w 0x148c24184370966 0x238408e85670a36 0x6020f4c30d067a 0x2a44259852514c2))) (q (q (w 0x7445368a7b0e56 0x14f40f4824b03aa 0x12b44e7889f0fda 0x122418680330ace) (w 0x18d455e41d58066 0x7542688a6d03d3 0x12b44e7889f0fda 0x756019811d0ace)) (q (w 0x18d61ee84831589 0x1464290820d14d9 0x75427f86350916 0x1f408e848902b6) (w 0x75601984ad0ace 0x2bdc0ec81bd059d 0x92c4a982070422 0xf64021845314da)))) (q (q (q (w 0x1fb40ea831907c2 0x12b44e78031113e 0x159c45480330ace 0x45c1d141bd8066) (w 0x215416b82cf03b2 0x75603d807f0456 0x754241880f05a5 0x159c44585230456)) (q (w 0x10da1d1c249095a 0x20321f0c4fd1492 0xe8c1f08a6d060a 0x222c27887c08747) (w 0x179414343e18ace 0xf8432a87c08913 0xc43f683a3022e 0x6f42b384ad139e))) (q (q (w 0x45c0f443a38066 0x844536806109c2 0x28dc445894103b2 0x227c3f683a313b6) (w 0x159c25689cf0062 0xcc0de824900f6 0xe8e5368ab883d3 0x6940c98adb00ee)) (q (w 0xabc0ee81df146e 0x6f403d824903d2 0x12b44e78031113e 0x6620d2c0330ace) (w 0x7540ec825f0422 0x11fc290852310aa 0x11c425687ed0ace 0x14820dec24908e6))))) (q (q (q (q (w 0x6f44ed81d588fe 0x11cc39382490062 0x12b44e781a508e2 0x6f60198567113e) (w 0x77423f822f0a41 0x1c9c12481bd055e 0xc40d2847108e6 0xcc2b384ad139e)) (q (w 0x1f41a284fe834b 0x80410582ce837b 0x1c4c741df82ee 0x7a631b897d0c8a) (w 0x1de43b280070e9d 0xbb43b842018f52 0xf0409b843f08fa 0x7a41ec8a0509ca))) (q (q (w 0x105410085670376 0x4de01987ed034a 0x105409b82b50a79 0x4de0d280330ace) (w 0x13844ec8211150d 0x250428d882115a2 0x30c26141bb84a6 0x13bc02189d914da)) (q (w 0x6f439383d912a6 0x1fb456d81df0376 0x4dc44c8253034a 0x13820ddc0330ace) (w 0x23ec1038a6d157a 0x28141ee882105aa 0x208417a41e984a6 0x12cc03a88e114da)))) (q (q (q (w 0x13fc18684af067a 0xc6403e811d03d2 0x159c09b88650376 0x4de0d280330fda) (w 0x6ee23884730e4d 0x11f20f4c8570ca9 0x1054021424985da 0xaae20a82aa8087)) (q (w 0x2a445628a61098d 0xaaa19ec11d0e56 0x192434442ab834a 0x1d21f0c415054a) (w 0x12e418c817705ea 0x7a44108ad10a3e 0x2a420bbc4af12aa 0x147c17c8a6d0aba))) (q (q (w 0x77c43689cd05ae 0x2aca0f4c11d04a6 0x14ec4748a410322 0x113c2298a6d082a) (w 0x1f40f4815b13a6 0x29020f4c2530ace 0x113c2298a6d0422 0x2b6c0ef80430a3e)) (q (w 0x159c0bb81e90632 0x23a4543417784a6 0x114c536869b03d6 0x94c08e833d05aa) (w 0xf6428a87271042 0x6ec09b817707ba 0xcc0d282ab07c2 0x1d417a8a6c82ef)))))) (q (q (q (q (q (w 0x255422b89d31042 0xd6427f815b095e 0x484288807d037a 0x2bc452041bd8a1a) (w 0x10c22784531042 0x14440de831915b6 0xaac12983e102ee 0xcc2b381bb026e)) (q (w 0x159c0ea4043834a 0x47c34d8a86826f 0x94c43682cf022e 0xc141cf843882ef) (w 0x5620d2c821058a 0x2bbc3e041bb882a 0x2fc01980430556 0x98444240338a52))) (q (q (w 0x1db4481873a8087 0x200a05fc7df0ece 0x2a1453941bd924a 0xba42f2883f0982) (w 0x1d3c2ea880305d6 0x1b4439a878b0ef2 0x97c03b41d58f6a 0xca0efcab71252)) (q (w 0x278a019c4090822 0x22320f4c05f089e 0x159c51a42ab8552 0xd5401a8498858b) (w 0x12541e28498867b 0xf041df849286b3 0xd5440d833c878b 0x2154249433d894e)))) (q (q (q (w 0x5f455143e18932 0x26b222bc49d14fa 0x12540d9817d1546 0x12ce27d8a10895f) (w 0x12e635184f90015 0x1264249822f09f5 0x13064ba87a2845f 0x1f243af82430bc5)) (q (w 0xe161a783848987 0x4741f08329006d 0x1262270c435086e 0x2a8201ac035006e) (w 0x130c3c244fd87d6 0x13fe11884fa8987 0xf8438c88170929 0xfa41f580348a1b))) (q (q (w 0xfa41f58a968a23 0xe761ce88e88a2b 0x15761e083bf11dd 0x178e1c484f71039) (w 0xe7608f839d0e55 0xc361868aa100e9 0x1afa322c0330a22 0xd41c5800d09f2)) (q (w 0x7a4322850d15b6 0x191611e80330a22 0x192634e838b0d7d 0x344be83430029) (w 0x139427c898f10fa 0xc1401f46498c92 0x192439582f50012 0x7a421388db061a))))) (q (q (q (q (w 0xcc32284a7047a 0x197416c817683d3 0x29441a18243131e 0xfa41f580750c66) (w 0x18cc272835685eb 0xfa41f5869d002a 0xcc32284a703d2 0x12e2186ca4d03d3)) (q (w 0x4741d04345868a 0x7cc12f83450a1a 0x10543f882008743 0x75225cc033067a) (w 0x106c25c84170fe2 0x208220bc013001e 0x139420b81a51012 0x47416a82d90742))) (q (q (w 0xc341f1850d0622 0x7a41a281f304be 0x652186c033047a 0x12e40c081a505ee) (w 0xb643fb84e50922 0x4c007811d05aa 0x8f41a281f304be 0x29341f184a5094e)) (q (w 0x65601981e9061a 0x65400584f914f9 0x129452683e306aa 0x7a40078013061a) (w 0xcdc3d141958066 0xb1c29341a5955a 0x136c0cb821503d3 0x1ec46d8221035a)))) (q (q (q (w 0x1ec0f4430d83ca 0x11f42ea878a83d3 0x7541768772868b 0xb3c12c8415068a) (w 0x144446d841b03d2 0x139453681e5087e 0xc3411e8033092a 0xdc421e807b0a1a)) (q (w 0xdc270832914da 0x1444117839d144e 0x7a60ca823d0066 0x696340864f0349) (w 0x203c21f87cd0a8a 0x129425382d90a4e 0x8f401988db032a 0x79453782d2861b))) (q (q (w 0x10dc1948a6d0966 0x65c11e84db087a 0xe7454b84a711b6 0x8541948aa483cb) (w 0x1502169cab9086a 0x297c169843f034a 0x1f340f2811d059a 0x1294186852704b2)) (w 0x129c46d819709b6 0x6541ce8a9703d2 0xcc28a823d0066 0x1a5832a)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222652312633348),(1,139101912670389),(2,7932955736791659724959),(3,40135731519513),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,22971103372340579086237702),(16,12619041167729444315158),(17,8892389116999288537254),(18,162738928459817),(19,25636331551),(22,161631296618535),(24,13423018121),(25,16711991515),(26,1044962120163410066),(27,109414427410578),(29,145138219417609),(30,145140366901257),(31,1062978720179380399),(33,986392784549527699),(39,15089778950057228369924),(40,71637525696214962529476771),(41,2292105426830165765949484571869188),(42,8120926276),(43,25301065757),(44,20855925909872747059740678),(48,13691617436),(54,14942214005766452543494),(55,11807213270257088299032),(56,14758836437238692413464),(57,1153060609002922204),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,210014103592991),(65,208915598319645),(70,202317723590735),(71,126457461932231),(72,71939757146614470372851874),(73,186925365960777),(77,1932058535269662739),(78,6789217068525211025559),(81,100065961246871),(82,25502392349),(83,8117553791813754970268),(86,1387141674135920659),(92,10182836931263069331474),(95,940937800910492277363889381470),(97,85772108734610),(98,98966516727957),(103,188022327074841),(108,51509836397080758250284443574531653638),(109,873798943896707223),(112,968380583385489559),(115,102266125508775),(116,963857191877664914),(117,963870386017198226),(119,1139547610694770875),(120,807173478830196070947794133001),(123,1261060124546637832),(126,75262569062031781549850772),(130,130869688371029469389119510),(141,986394981894971547),(144,129758010237125),(151,1441203012076175389),(155,9187564047075007783088),(158,66801195160903945496641682),(167,1297054836503805975),(171,1540281106178498585),(172,10805797016),(174,66499000716590270525923474),(176,990912328639266975),(178,3023177),(184,1297054836638056472),(187,75263712800702246753312936),(191,819753550150434983),(194,528167416438781946445677060562803386089476),(198,1315079681447624741),(202,75264487766634019631513787),(203,98967322140834),(204,98967590576290),(205,98967590600869),(208,11216124826914795126824),(209,161631833538599),(210,75264487708085574335684770),(216,210028196233247),(220,819750800968704162),(221,16711426203),(222,187472571457561),(224,1085498367583641769),(226,175930249420841),(228,18790686725),(233,1139539913106489500),(234,76170222661939284124074074),(239,66195846807381092649484442),(247,1058459173606678686),(250,1058467972988494019),(252,163830319898661),(254,175942530408493),(256,9298059832042410147964),(268,106663500726383),(279,8855491125252242129094),(282,169328347815956),(286,1139547609822355643),(290,1040435979809480854),(292,68726859464757),(294,72544220132995625022742728),(295,131954080358574),(305,878304194133917875),(308,32988905996324),(311,131952670105653),(312,1387141674136010777),(316,117658147291287),(319,76169189653278907144822936),(325,170435509936150),(341,1121499123834806441),(354,136905372278937),(355,103915862605979),(369,169328750534685),(370,180333329285137),(371,208915598368813),(377,208915598319661),(378,338957629349737836779106157518704174047342),(386,15906611389),(387,138551150198964),(388,14093816900763143766022),(393,12819316918),(394,9445872498505571590354),(403,1121524415823708357),(406,932356736383549611),(408,13577938677308997992558),(410,8389099568),(414,616563962926336436769712840850),(415,13691846853),(417,563012083210690601),(419,179226167328839),(426,963883583378350274),(427,7584202793),(428,127558852665510),(429,25502392365),(432,3210062264587165835286),(433,21475229725),(438,1080994218401947820),(439,9150666055327893749926),(440,67103463590368790980288686),(443,37387422310420),(450,8523382165834821042371),(451,8523364145387386757278),(457,1558297154224234522),(462,70730351788228314702241939),(465,999919526887252140),(470,64987548177061670326337688),(473,210014103625815),(474,180327356686409),(477,963885232645791938),(482,127558852665547),(488,1513254010252525640),(489,831994842449396930543895257113),(490,8707854108522142318788),(495,66526762426438),(496,1044962120969011358),(527,3481969),(530,14094360739),(531,8670969634171383144620),(554,126454038732853),(555,323987199209469501007850386633104341360786),(558,118486831746674119514849304),(561,970644126849359521332597170201),(580,27917738022),(587,1139541013624758459),(599,4827787959670872661842108016378019),(600,1153058407294886057),(602,1387237339365335093),(608,195728774856740),(609,8855491097760222380070),(621,138554573168874),(622,8781708629464334090410),(624,38552297664092880293485756691776815250),(638,14698373267),(639,1080995317913600191),(644,210014304919631),(646,1044962120968954014),(648,1044962121841533090),(649,9335137999114995482813),(654,131954214576300),(668,25635856415),(677,1071984270166532259),(683,139104127639708),(686,1040445327000658083),(693,213856219611140),(694,27985420341),(695,216055242866692),(696,140754468577483),(697,218254266122244),(698,14794631044877875544068),(699,15089787958356128956422),(700,27985420380),(701,3449209),(702,3481897),(703,235851553103894),(704,3547457),(705,210564060921904),(708,3252489),(709,3318025),(710,14315015698961427202052),(711,14499483139698522718212),(712,14610163604140780027908),(713,14794640053176776130566),(714,3514711),(715,14351918195407746891782),(716,427445830382119131186949759176015922462726),(717,14610172612439680614406),(718,2793753),(719,8389091354),(720,235235811468354868127023104006),(721,3383643),(722,3252501),(723,1333126515751460900),(724,3449113),(725,3514649),(726,3416379),(727,3219739),(729,3416411),(730,1085496718383702182),(733,3219749),(734,188182603630526434778317717508),(735,3186983),(737,3252519),(740,3449129),(741,68727597662267),(743,3219755),(748,3416373),(749,3449141),(752,3547445),(753,8671010166567828152483),(755,3449143),(758,3383611),(759,3219787),(761,3219805),(762,855785096552456355),(767,1445695617258520584),(768,544968543817728020),(769,8670825501388973662362),(770,3187015),(772,3252551),(775,3449161),(776,3481929),(777,3514697),(778,131945355190313),(784,8120926281),(785,3449173),(786,139104396091548),(787,27985150020),(789,180325276262470),(791,3449175),(794,8892384606251358871706),(795,927837191354384408),(797,130307833176236),(799,307037240588836579333829165060),(800,3187039),(806,3416421),(807,3449189),(808,186923151335444),(809,1071986469458370723),(810,132507057873052),(811,8389599324),(814,563012083210747952),(816,1139540462862295221),(817,175929444081696),(818,1080966177231274096),(819,1135013769598091388),(822,10920981438528873594905),(823,231451224612900),(827,927841590474686518),(828,963883581633183830),(830,20871880763),(831,130857655943341),(834,25569230868),(836,14094393527),(837,9335174019664737419445),(843,16980353196),(844,6789217068525479542932),(845,11476992165),(846,1071983717927633042),(847,68723436593193),(848,18791727109),(849,1071985916682657955),(850,968387181864665239),(851,8892402629444485013660),(853,7600896329066378281118),(855,71637488735172821102379162),(857,1153060608599883932),(859,1004420926081917090),(861,8389042196),(863,9298240007917838893258),(865,7785354760954615988376),(867,7379535330903905869849),(869,8389042201),(871,1720545497461604407),(873,391846156621488153),(874,127558851878951),(875,1071986469458288813),(876,8043600154838470156311),(877,9187518980837935972488),(878,6936804533563573993620),(880,14094344355),(881,2916357),(883,1085498367583789254),(885,1765621063938744326),(887,1071983718196175011),(889,10920801280799883427865),(890,10403119253),(891,1071984270166581417),(893,68727060521001),(894,2629742),(895,169328750534697),(897,51681006362665),(898,22817767501),(900,1441220607819079721),(902,968374537346662553),(904,463044587385349296835645391002),(906,1044962120431870115),(910,1071983718733037726),(911,8781695141206379839646),(913,900819989421588534),(914,7379535391383689314357),(915,126457663045790),(919,8389042217),(921,132506654728361),(923,69516112662215539636289564),(1002,1040442027928903849),(1003,23958888508),(1004,8389361737),(1005,14462598659850004201478),(1006,23575750718057935685074948),(1007,25502392373),(1008,112161730027669),(1009,3375225),(1010,2547833),(1011,1153060608600146101),(1012,3383607),(1013,25300492310),(1014,16980517051),(1015,22971214012267127004774404),(1017,188182905861927286443184537604),(1018,1582216129875072045039775274549252),(1020,855785096552431639),(1021,9445872475962764271764),(1022,27716673615),(1023,562997785868541977),(1024,62128246087753),(1025,170430141227033),(1026,3481957),(1027,391857152945864726),(1029,3088741),(1032,1333157302144147464),(1033,76171182140350540895723674),(1034,8744675526429528965284),(1036,1085496718316355754),(1038,1071985917487964323),(1039,1121496924677259414),(1040,112162871140533),(1042,227056735150159),(1043,991342),(1044,188023938146383),(1045,3088478),(1046,991326),(1047,1040449724912836774),(1048,2547822),(1049,3137879),(1050,4464440851153048338457),(1051,13909205359683929710617),(1052,3088753),(1053,3383679),(1054,3137913),(1055,3416405),(1056,12581008259530182959129),(1057,8389599277),(1058,40135731519508),(1059,23958421524),(1060,3514709),(1061,1040432131384615062),(1062,8120606725),(1063,3137657),(1064,169328817643545),(1066,131405465313438),(1068,8120729620),(1069,991237),(1070,2785285),(1071,3416445),(1072,92370051023005),(1073,9187406390848056967318),(1074,1153058409375260853),(1075,14020088490508136546308),(1076,70126220793699242125705382),(1077,1153058409979633848),(1078,855787295844245658),(1079,3129423),(1080,66528037683280),(1081,3088705),(1082,107212853936277),(1083,8121073758),(1084,25636249679),(1085,391846156621488147),(1086,1135020367473262716),(1087,1071984270166909129),(1088,1071984270166646953),(1089,3121493),(1091,1558357077675171866),(1092,25502392379),(1094,842274297670394025),(1095,3383639),(1096,25502392397),(1097,175929444237353),(1098,8389509179),(1099,8389509212),(1100,1153058409375244441),(1101,130857454854183),(1102,837768498012176421),(1103,1153058409979240617),(1104,64986552030362042941857945),(1105,202317723467817),(1106,70730351788228314702299290),(1107,10330505466592283009044),(1109,77380144830941916288123055),(1110,16710811720),(1111,837769594638147638),(1112,1085495069048692899),(1113,70126220762173494508462216),(1114,208915598639157),(1115,8120926228),(1116,25301065781),(1117,8389599285),(1118,186923151171609),(1119,8670956120623252308167),(1120,828762948897120277),(1121,8523251546600273944726),(1122,24696987665),(1123,186921540558873),(1124,170430141227039),(1125,1540278906014588953),(1126,127248224209580919366279190),(1127,21475205157),(1128,7382425638),(1129,22971213998757977390104580),(1130,8389378107),(1131,128655343722557),(1132,21475328017),(1133,14094393525),(1134,22817611796),(1135,112712626946228),(1137,94909458552906184663719962),(1138,1121499673590669476),(1139,70126220762172394527023240),(1141,140754468692156),(1142,1044962120432017571),(1143,1071983718196240547),(1144,1153058409375244457),(1145,8670969634171383292090),(1146,1333127614860410916),(1147,8523364145387923792055),(1148,97318457401512),(1150,22817767497),(1151,202317723713577),(1152,66526762426390),(1153,1540282755446136857),(1154,66526292525078),(1155,1333127614860410888),(1156,25502392411),(1157,51682885427225),(1158,172627285418010),(1159,1826937),(1160,6308683814),(1161,169328347742233),(1162,169328817643561),(1163,3121246),(1164,68725584355381),(1165,8389378140),(1166,3137905),(1167,7584202832),(1168,8120918103),(1169,1540282755446349903),(1171,119861130453155),(1173,8560329699376322068646),(1174,25636298783),(1175,131957302050973),(1176,89471357580218671389024264),(1177,8523251547150365376681),(1178,14698602674),(1179,1058450378654703779),(1180,8892389092256921264297),(1181,855787295844130979),(1182,8707921652069984256175),(1183,50033617985574),(1184,9445818464106941358256),(1186,188022595969094),(1187,170431751839791),(1188,16980517045),(1189,175930249977901),(1190,1004406083547447455),(1191,27985420347),(1192,8389599292),(1195,1071983719337287846),(1196,8523251548799699968169),(1197,1121527164602491046),(1198,7932955736791659724953),(1199,117661368910023),(1200,8670956118424228823199),(1201,1085496718383702214),(1202,22817759309),(1204,195717633581097),(1205,102266662002749),(1206,10920801280799883444249),(1207,74962256325246107747139769),(1208,20669964317),(1209,175925820301360),(1210,23891353636),(1211,162730472669201),(1212,1076460377775333538),(1213,50581561843732),(1214,927837192025522216),(1215,1085496718316462281),(1216,180324806475784),(1217,1139541563380416668),(1218,186923151171603),(1219,1540282755445858323),(1220,1117005968963780728),(1221,1067454278904684692),(1222,14499546182396724600850),(1223,927840490963058740),(1224,8855491124700003131571),(1225,12101964941685715771400),(1226,186921876103193),(1227,1071983718196240559),(1228,193132549993065123368197554182),(1229,12101392913613734617113),(1230,14698340499),(1231,1053954476615459010),(1232,1414162721406099475),(1233,76171182144862937220243660),(1234,229256563482677),(1235,2810185),(1236,103915929772194),(1237,1333126515751460872),(1239,195718237560873),(1240,8389378101),(1241,22951944199),(1242,162731278016529),(1243,25636511791),(1244,202317723713553),(1245,27985616964),(1246,1720513610751377495),(1247,1747441190875791432),(1248,1477220814649892889),(1249,1067457028019355804),(1250,139101912670395),(1251,175929444237359),(1252,1441220603456757785),(1253,231455586689065),(1255,1153058409375146137),(1256,37387422310425),(1258,1153060609002799285),(1259,8744675525879773077668),(1260,138554371817629),(1261,131404458803358),(1262,1071985917487956135),(1263,20855593827941525949038596),(1264,170851745311900435747937763332),(1266,75264229494198190269325506),(1267,75264413961638927364800678),(1268,25636331607),(1269,27716706391),(1270,1558314196654440474),(1271,8523224525002509721750),(1272,50033617985561),(1273,1896059428487593992),(1274,21542969404),(1275,72846340961471986796920994),(1276,20669964333),(1277,170427993546777),(1278,8523364145386782736542),(1279,210027525103647),(1280,1387159817151750180),(1281,1040435979809628329),(1282,77380144857964063808143528),(1283,210027525103663),(1284,22817513501),(1285,186925366075412),(1286,22819635229),(1287,22817677389),(1289,139104932823228),(1290,115455736574465212638429190),(1291,188022327468105),(1292,1076489519061254295),(1293,218256145448999),(1294,208915598630972),(1295,1441314611499704328),(1296,1396163716931960857),(1297,1139513522209980564),(1298,1071983719337189542),(1299,1040449724778561682),(1300,6936804533563641110676),(1301,139104932954332),(1302,136905372795064),(1303,89620667891861),(1304,188022595969046),(1305,28186746933),(1308,231453372096537),(1309,1071985918628978861),(1310,1139540462862434491),(1311,1139547611097014425),(1312,75263159384865386750247058),(1313,13893099706),(1315,9150666026737168875640),(1317,8523323606392395554974),(1318,14094393507),(1319,138552223965370),(1320,120410684645538),(1321,120410684907682),(1322,6936791021115222990996),(1323,828762948898160788),(1324,6789226077373867524248),(1325,11585672273259821236250),(1326,9298239979326845288572),(1327,8855491124700808331422),(1329,918837140468826260),(1330,130857588801702),(1331,7896044216645155479575),(1332,824258248953856148),(1333,995395035397914781),(1334,14832853164),(1336,1135006073419169829),(1337,12544920976194840526916),(1338,6567829113645221314723),(1339,129758144315567),(1340,614073272288864169763793993876),(1342,71939609590682877617750162),(1343,8120729629),(1344,66525017317401),(1345,846777347407683748),(1347,75262569062031781012930706),(1348,14094360757),(1349,9187464937643212947618),(1350,8523251547150365376687),(1353,1071983718196142243),(1354,1058450378587398298),(1355,8855491124700002926738),(1356,1121524415823651010),(1358,842268249215500451),(1359,127008559980710),(1363,8154447284909244899501),(1364,231451224612889),(1365,1053952276048445592),(1367,122610244935854),(1368,136904903041225),(1370,855786745887121574),(1371,846779546229661850),(1373,927846539149631651),(1375,12961514535936590303655315639092953092),(1376,6936804533563037032601),(1377,14315236402282276978692),(1379,208930027315229),(1381,1058458075168858268),(1382,2621457),(1383,8389599309),(1385,1720537788530892836),(1386,1139540462862434485),(1387,9150512907099087233144),(1388,131955422748872),(1390,846779545692692634),(1391,8670811985641483829411),(1392,1058466322110242887),(1393,626468692387718947242868285593),(1394,112162871017627),(1395,175929444130848),(1396,1396244541707845687),(1397,1076488967493869762),(1398,13577884604426655481914),(1401,7158165463548002844818),(1402,15906439365),(1404,103915929796773),(1406,1261037034869563400),(1407,72846340749790159054356616),(1408,77380144848956864553386152),(1409,70725038481830168810995740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471401 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x796340864f0981 0xd520f4ca4d0349 0x65411782cd8822 0xcc1f181a50026) (w 0x13fc167422f83d2 0x1f340f2854285a7 0x129411e81950306 0xc3616c8033045e)) (q (w 0x1274477819d0985 0xc34525807b09f6 0xd540ca84a705b2 0x4c019822f094a) (w 0xc360f483e3034a 0x5e40bd82d30939 0x2a4c16a417984be 0x292c03d811d09f6))) (q (q (w 0x12941aa830d02f2 0x4c0ca8033045e 0x7a41f181a504be 0x7ac26884c682f3) (w 0xe8c1f182cc832b 0x13b44b18195084e 0x23443b341a5893e 0x5fc16281d50492)) (q (w 0x13d40ce852704b2 0x106c249849909ca 0x10fc204823d11b6 0x14440d2839d09c2) (w 0x7a60198179093e 0x127c12384831155 0xca40f4422f8ace 0xe8c270822f06e2)))) (q (q (q (w 0x694288839d006a 0x7a60198179093e 0xad4245844f1041 0x5f416a82d702b6) (w 0xcf41aa849911da 0x14f420884150c6a 0x2c08e88a507c6 0x3c009825f1162)) (q (w 0x127c2b381a503d2 0x10d20adc03302f2 0x13dc51d8a5314da 0xcfa0bcc5e30712) (w 0x1e41a7832f0822 0x10d421e844f023e 0xcc0ad8a53078a 0xe144c88526834b))) (q (q (w 0x8f40d284db0242 0xcc0ad8a5302f2 0x130a0f4ca4d034b 0xc64117c93b05b2) (w 0xd640ce81a9036a 0x56c0bc807f00fa 0x2a72123c1a50066 0xb5418c820f036a)) (q (w 0x29b421481e7154e 0x674117420f84be 0x10cc1ea8060845f 0xb3c16881e7022e) (w 0xf0424e41e784be 0x6041648439077e 0xc6411781e715f2 0x4c54c84a704be))))) (q (q (q (q (w 0x8f40bc824709b6 0x1fc0d281e9041e 0x79e019815b00fa 0x8be0da853b1569) (w 0x1f343b981e50fbd 0x8bc16581810306 0x79c0da855d0872 0x129412f8179047a)) (q (w 0x6940f4820f048e 0xcc0ad807d00fe 0x79e1bd83d483cb 0x9ec13e81910fc1) (w 0xc642ae82a50872 0x7940f3882102ee 0x129c54c84db041e 0x1fc03e823d048e))) (q (q (w 0x4c019815b02f2 0x5de0f481a504be 0x29b424581bb0871 0xf142908519041a) (w 0x127c2b384f307b2 0x56e019815b02ee 0x294c21781b50e21 0x5de03f807d0a4a)) (q (w 0x5dc293868902fd 0xf0c1e38493094e 0x56c019807f153e 0x18bc42f80be82ef) (w 0x7542ad868f0d1a 0x117c20d8481139e 0x2fe0ad846f11b6 0x5e6113822b0929)))) (q (q (q (w 0x5fe11282210929 0x5dc52f82ab017d 0x2fe019815b08e6 0x45c030847f0751) (w 0x10fc16c843b042a 0x245c3e685410a86 0x65c26d815b08be 0xc94194817f017e)) (q (w 0x297c0bc8043006e 0x11cc28683e111b6 0x2fe019817702b6 0x2abc0cbc0090069) (w 0xe2c01b41a588e6 0x13e40f884cb0086 0xf8428681a5017e 0xcc0bb815b08e6))) (q (q (w 0x1dcc4d887cc817f 0x6960ad88db08be 0x25f400a84e50685 0x244c7871d10fa) (w 0x77a0ddc473155e 0x132c218838b1026 0x6ec01f84f903e2 0x236c0bb815b034a)) (q (w 0x293401980bf094e 0xbd45458318817f 0x5425384e50376 0x144434e866700ea) (w 0x5dc0ad803314a2 0x2fc1f583e90a4a 0x12941aa86ee834b 0x7b416b850d0462)))))) (q (q (q (q (q (w 0x13ec4f341bb8016 0x59c16b8a9502fa 0x10bc0d281bb00f6 0x2fc29283e907c6) (w 0x2fe0bb815b0066 0x2714163837f0875 0x6962b1845111d6 0x2a5a0eac3a5064d)) (q (w 0xcc27e8527034a 0x2fc0ad847301de 0xfa40778a96834b 0xcc05f84fd034a) (w 0x12bc4f28456817f 0x1ec0b38a9509f6 0x149c49a842f0376 0x13f405f801304be))) (q (q (w 0x2fe0ad803302ee 0x3be1e183c70925 0x3427a817f026d 0x10a09bc49f01de) (w 0x4dc01a800902f2 0x11cc24f80ef0a1a 0x10e01980bf02b6 0x10c45884730015)) (q (w 0xcc05f849f01de 0x13e4265404382b6 0xcc0ea8120817f 0xf1419483e08243) (w 0x5de3ec87a2826f 0x1da43bd87ff0e7d 0xaa44348932834b 0xd541f041bb835e)))) (q (q (q (w 0x77e27c86f683ab 0x270a0f2c3290925 0xa8c14c41e7925e 0x7b61a4832e83d3) (w 0x1c2a106c18314c5 0x1532107c70f136a 0x77a0f3c55103ce 0xb742c74215894e)) (q (w 0x163c16e831a8443 0x1e9a112cacd00a6 0xcdc42c422b866e 0x60c0558a22845f) (w 0xac48286ec847b 0x3740f4402b805e 0x283c02941e984a2 0x26e442e85070a0a))) (q (q (w 0x7de10181f6848f 0x16442b980d50511 0x5f60be81b88407 0x9261738ac30a81) (w 0x2a1a155c32906a9 0x129c47842c994d6 0xb3644d82868597 0x90c0cf89990641)) (q (w 0xb5e43388a285a7 0xb7639f88510ed1 0x49e0a681271331 0x53626886d70a35) (w 0xa02cc05907e9 0x153c2a682f588b2 0x69c0ed430d8ac6 0x14941974325831e))))) (q (q (q (q (w 0xc7411b8abe864f 0xf141c7433d8636 0xd1625381ba8687 0x1a5a1acc4a70a79) (w 0xbf62a7854d05fa 0xdc62a884d50d2d 0xa1a1bdc17f1155 0x28121c2c6810bce)) (q (w 0xfb4293439d89e6 0x84c18580430743 0x95400789d9150e 0x179c14387848617) (w 0x122c22f855f0d1e 0xc2c312845b02e6 0x159c43284090a1e 0x154a0b9c4e5093e))) (q (q (w 0x9d613a80c3028a 0xc0400183dd1601 0x1ea213ac2750502 0x282c1fa830b866e) (w 0xea636c87aa8747 0x3c12a84090741 0x30c09f81688743 0x121c0b440c38dea)) (q (w 0x1e6a09fc4730872 0x217c2d682bf0a86 0x1dea1e1c2870bca 0x3fc1e1878b112a) (w 0xb645278343027e 0x56c18980c30502 0x5cc13a83a108e6 0x13942798855033a)))) (q (q (q (w 0x95407584930932 0x21942048899001e 0x258c2b3853d11e2 0x23c443289f7093e) (w 0xe72061c49f0ace 0x3ae1aa83bb00fe 0xb54167815f13b5 0x104407589f6827f)) (q (w 0x159c43288f10812 0x3ac0618715093e 0x159c20888f10812 0x299c40340c3893e) (w 0x1e2a075c78d0f1e 0xb84075415b915e 0x179c57440eb82b6 0x5ce3c285590d1e))) (q (q (w 0xcac29e82730a4d 0x2194478801313ee 0x9ce061849f0ace 0xe446589a706cd) (w 0x1d943c587b50616 0x150a13ac7a90e9e 0x29040758785070a 0x250428d83cb13b2)) (q (w 0x6740dc817f06f6 0x9d40b984e5092a 0xd0400884111132 0x23c4061801313ee) (w 0x10242b3886504e6 0x5e426540eb893e 0x3ac27684950372 0x30c00989f70652))))))) (q (q (q (q (q (q (w 0x127c2b3886511e2 0x6a449540c39292 0xd61f483eb006a 0xde2075c2df0441) (w 0x25c4f684210762 0x5fe4bc849882f3 0xbac4d787f304d9 0x9a432785db05d2)) (q (w 0x90c0c4855b0d1e 0x88644188b48373 0x9a602d81eb1305 0x2457982590d55) (w 0x18da139c00d0016 0x340cb4275882a 0x1c9a0cbc7270016 0x9ca0cbc197093e))) (q (q (w 0x20c440142738552 0x9d4204867905bf 0x2c004800d0432 0xd5a139c2730cee) (w 0x340cb80150432 0x9cc4be800b0012 0x65e24b8370802b 0xbf2011c4a30045)) (q (w 0x22442c74197832e 0x15642728a7c8433 0xdc29586691076 0x2624005800d0012) (w 0x1262004c727002a 0x3f2006c92b0656 0x184164814502f6 0xe9c129813d040e)))) (q (q (q (w 0x5617d854f0aa2 0xde02d814501f9 0x184357809f0ff5 0x94c00780370d66) (w 0xbec2a78551074e 0xdc0218014806f 0xcdc3a040158ac6 0x27e03f8318806f)) (q (w 0x3f62a8845b0d65 0x23743be88031159 0x21242eb87e9016a 0x3f416c88510bbe) (w 0x1e1209ec4110ac6 0x9ba0a2c75f0552 0x28c2103c49f094e 0x2572139c9e91066))) (q (q (w 0xe5c45142758546 0xba635b84048593 0xbae0d784a30b69 0xbf626783dd0a31) (w 0x1ed21b8c67d050d 0x1dc004437b937a 0xfa403ac07500f2 0x73c24e407787d6)) (q (w 0x13e400440798926 0x13dc04841cf89ee 0x1494361409180fe 0x3be07783e0870b) (w 0x6cc0f784f90465 0x7cc56e42338012 0x282c04988d2873b 0x24244418a0a8743))))) (q (q (q (q (w 0xb3c0af8318874f 0xbd407e415f85aa 0x14dc3e083198fce 0xc3c30143b1894e) (w 0x9c617682708787 0xf2e1f383e500e9 0xa940af81f30a4e 0x1bd416a43d584a6)) (q (w 0xf5413d827d0d36 0xe7c1c643d584a6 0xf941f184c70996 0xb3c1188527071b) (w 0xf54129807f03e2 0xf5627b895680ff 0x246a16ac25305a9 0x1db41ecc4610886))) (q (q (w 0x1f404f43e18ede 0x1e1c4f887b0813f 0x179c40143e58e96 0x8621f4c68f07cf) (w 0x17ec340894b014a 0x5864b081608433 0xfb627784f10011 0x1d220bc0131255)) (q (w 0xa8c13e426184c2 0x95c03a44278182 0x158c4e7442984aa 0x3f4182830c88af) (w 0xc143f3447d8fce 0xab45604305861a 0x5fe0bf8492861b 0x148a248c9e90f61)))) (q (q (q (w 0x1164030820b0906 0x15842a6854f028e 0x1d9c48a8752828f 0x1364266863a8417) (w 0x21443a44459828e 0x1fa457444838ee6 0x102424185d70f0a 0x133451f89d505b2)) (q (w 0x158422c8551113e 0x2a403a4483828e 0x51c2668aaa8153 0x158422c89d50906) (w 0x1d220a3c411082a 0x1ebc22cc7851216 0x1da436387548907 0x51c24f8032895f))) (q (q (w 0x1d7438187928967 0x12b43d684610ee2 0x12e63f68147093e 0x1c261c4150e89) (w 0x12b425c875b0ede 0x252420484b3028e 0x12cc24f87a08967 0x1ce20a3c1470956)) (q (w 0xaac05f44ab932a 0x5fa114c229132e 0x5fe1288257144e 0xd12259c1a9105d) (w 0x27c1c644b98a4a 0xe360ce8286813f 0x13ec575807b026d 0xd4424944d98782)))))) (q (q (q (q (q (w 0x13640f2834289b7 0x137c1098a1283cb 0xd0e5158147073e 0x11c423988630905) (w 0x24d40ae868b08be 0x29e1a18043014e 0x29c02e892f15a9 0x158c0f3405d828e)) (q (w 0x1760a3804300ba 0x1a342d682bf0f29 0xc5422f82d90ab6 0x84c1b6843b01fe) (w 0x10c1f5854d0aa2 0x10542b1814700ba 0x9540bf405d88a2 0x121413f8436814f))) (q (q (w 0x1741f582570902 0xcc25388f10086 0xdfc0f2415d855e 0xd44738075086a) (w 0x104424284090062 0x129c47880c30902 0x5760ae82af0066 0x5fe24a81d10a41)) (q (w 0x1dcc3e686cb0e91 0x796104819883a3 0x5760ae805d03a1 0x74636d81e51165) (w 0x6620aec41502b9 0x7740ed84170496 0x129c15481d08333 0x7963eb848e83a3)))) (q (q (q (w 0x19ba0f3c1830db5 0x1b72125ca3305da 0x13dc38f42558606 0x97c13042578012) (w 0x2c0f780be84c3 0x2fe08a80748017 0x4564db82390b05 0x95a0b0ca6d02c1)) (q (w 0xe2404841ef83be 0x267421280748473 0xd0e1f287ba84ff 0x10543ba86cb0e95) (w 0xccc02a437f8fa2 0x19b43d443338882 0x3a21cfc7d10eca 0x3c09140e9801e))) (q (q (w 0x460088122801f 0x1d2091c25d00e9 0x47c03a40a18142 0x2f605e8074823f) (w 0x1d205dc0bb00e9 0x46403a40e381c6 0x1d608980748233 0x1f54089c25b0245)) (q (w 0x97612882748247 0x109a13ac2590785 0x96c45043c384a2 0xd61f1803487cb) (w 0x1662174c3cb05d1 0x171401642e385c6 0x109e058826c87d7 0x120e4db892d0fe9))))) (q (q (q (q (w 0x25d226cc0b3116d 0x86c2cb44df830e 0x10243c744e1876e 0x176c44e827089df) (w 0x79c13844f18ed2 0x1da43c985db09e2 0x1da401881a51466 0x27c43c841a58e7e)) (q (w 0x3441b082d911d6 0x14f425782a90ef6 0x1da40d2879b0ac6 0x105439f84110f1a) (w 0x105439241a589de 0x69425384a503cf 0x3d20d2c7930ed2 0x2bc07ac3f50b3a))) (q (q (w 0x1f9c02e43618196 0x1124220879b0f22 0x1b9400b44af887e 0x137c3f744ef8e2e) (w 0x13bc33685c70c9a 0x1c5c37280f50266 0xd8406187970d62 0x1e4c20a873f0072)) (q (w 0x694257878f066e 0x1a644dd85c6895f 0x207c0ce81b50396 0x3443bd82a504a2) (w 0x1cfc01c84af018e 0x1d54121878f082a 0x1e4c0d280c30f2e 0xd6c24140c7866e)))) (q (q (q (w 0x1a4a241c6830d22 0x11ac49680d30afe 0x163427487db0ad6 0x107c26f8aed0b1e) (w 0x11244008483100a 0x31c2b1879b0896 0x1e5c35887170dca 0x1e3c3c981a50186)) (q (w 0x8643ed40c78eaa 0x31e063878c81a7 0x7d4257c4290a4d 0x110c3c8815d00ee) (w 0x158c018879b11ce 0x129c16584150902 0x69421f80c7055e 0x862063c4090f26))) (q (q (w 0x14243ed84e5119a 0x1b9449689b70ab2 0x1dec3c986b10e2e 0x104406341a587d2) (w 0xb2e0918344818f 0xa5c40f816301d1 0x3a61528251036a 0xb72240c16d0641)) (q (w 0x22f431485e112d6 0x1e4c39f80c30ed2 0x10540a3879b018e 0x4f4182876885bb) (w 0xa142b1879501fa 0x1e5a182c4150e7e 0xb74182879b034a 0x1cfc3c78a67050a)))))))) (q (q (q (q (q (q (q (w 0x1f643c641a5882a 0x1e6c0d280c7081a 0x31c3ec41a5860a 0x1e4c0d284a50f1a) (w 0x188c06383f0860b 0x3f416c831b0bf6 0x1e54182879b0ac6 0x90c252878d066e)) (q (w 0x129c3aa82dd0f2e 0x7420d2c793034a 0x105412d82510062 0x6ee25381bb0596) (w 0xc620f3c1e70ed1 0x15043cd825b8ac6 0x79c1f886230d02 0x1dec3ca81bb018e))) (q (q (w 0x1e3419b8793034a 0x26144f040c78822 0x28020d2c3f307e2 0xbb450e41e7891a) (w 0x15bc4b4845c8597 0x21a414b42dd872e 0xc660c5848e860b 0x24243dc445d8b1a)) (q (w 0x13c6221857889df 0x126a279c4430c41 0x2227ac4a3035e 0x127223ac47508ee) (w 0x6841904477852a 0x5bc09988a68343 0x68629c81a089f7 0x30c15481af0331)))) (q (q (q (w 0x23fc48e83b28333 0x16044b5889289fb 0x199413787510d0e 0x31c52e8889018e) (w 0x284430887489ff 0x2862938699070a 0xf2c0f9809f0d45 0x10243b6409f91b6)) (q (w 0x127c48387748a1b 0x139424e8493033a 0x1a3c20085590682 0x17ac2f3857d0b2a) (w 0x34401c82890bd2 0x1cec3b384110ed6 0x143e22187d88803 0x1dc43a884010a19))) (q (q (w 0x1f6c075833c8803 0x9841d783950ed2 0xd041a8836906ce 0x27ec50f819d093a) (w 0x1fa42c08287128e 0x19a433a857d0c22 0x1b7c01c85350ce2 0xe56272870f0d52)) (q (w 0x24d41ca84070ed5 0x1d9c3b788270e76 0x1db420087770ea2 0x1d9c401873a872b) (w 0x10043bb83950fca 0x10043f28776872b 0xa1c10f83088a1b 0x14b4334883b004e))))) (q (q (q (q (w 0x1d9c280870f0dbe 0xe542008777104e 0x12ec24a450d8a1a 0x1dac01c8907033a) (w 0x14b4338857d080e 0x1d4439d882709ca 0x10043bb850d0eea 0x14344f8876c8a1b)) (q (w 0x1dc41ca873b0ece 0x140c408849c872b 0x119443b450d89ca 0x12a4440446589ce) (w 0x145625488b28a23 0xe2c1a88121064d 0x29e49a8429014e 0x1eba090c563032d))) (q (q (w 0xd7c4a283278812 0x404211435f8f46 0x1f6c30b856f06f2 0x1be40138b030aee) (w 0x2c0a080c7290d8a 0x61c0808447004e 0x228c1e7835f091e 0x18bc20f883b0b46)) (q (w 0x1a04341867b0c9e 0x13a427787c90f46 0x1f343af87b909ce 0x1f042538ab10f92) (w 0x11ac0c38b028203 0x112c46b88d503ca 0x10243d781770892 0x139c0218337018e)))) (q (q (q (w 0x1f343d1875f09d2 0x40455884a70f92 0xd0428641018f82 0x171c306836b06ce) (w 0x1d2401c83370f92 0x1d7c25287a3082a 0x16421afc7c1094e 0x15cc1f880b30882)) (q (w 0x20fc26f83f5015e 0x1d2419b835f0c9a 0x1ca43dc875f0f46 0x17420a86f90d8a) (w 0x1f0425284a70202 0x2aac15284588203 0x242c0a2435f8f5e 0x1184208835f037e))) (q (q (w 0x40429e84090f5e 0x158c3a4805d0f72 0x1a1445a4101882a 0x12043ed435f816a) (w 0xde612185fb0432 0x11843d1840d0f5d 0x11243dc891b0742 0x252c0638b030086)) (q (w 0x90c24087091392 0x1f343a483790c46 0x1be436287290202 0x2c0a1d0c4e909ce) (w 0x29444889fb06b6 0x179c1d085f910be 0x139c274878506f2 0x1f3439486c50df2)))))) (q (q (q (q (q (w 0x24c21bcc7490202 0x1f6c2e282190b92 0x33a1d0c24300da 0xe84206c92d1066) (w 0x10243d187af0072 0x13a41bc82850822 0x1ca436286f909ce 0xde63a481010f9a)) (q (w 0x5740bb84430f71 0x1f341bc875f0822 0x4063e484150202 0x5de3ce87d90f69) (w 0x221bccab70011 0xe861678311061e 0x4fc0af822d0929 0x18741e84423859e))) (q (q (w 0x94407480a0888f 0x98429340a1854a 0x120603b852688b3 0x1ed224ac6630eb1) (w 0xb7e3a7878b05be 0x233435e872101a5 0x34e37887810752 0x3e6096813101f1)) (q (w 0x4b629588390a15 0x181406580211209 0x7fc2de858d002e 0x4c61f7848e8043) (w 0xea638086cd0fb9 0x14d2277c0e30151 0x158c29e450d906e 0xefc33f80908a33)))) (q (q (q (w 0x149c1e5832b06aa 0x127450c829a8123 0x1284451872c8657 0x20fc20f88dd0e36) (w 0x22c298866b0ce2 0x4b439643bf8156 0x22c46e871b0942 0x14c4335883f0112)) (q (w 0x21cc46c451b8156 0x264c24e45218a5a 0x21404584ed0942 0x10a41a486ce8a47) (w 0x148616c85208a6f 0x148c25d85370502 0x19a4308883b0fd2 0x60c28d85310ce2))) (q (q (w 0x83c0e58977033a 0x14a40df8089010a 0x14841df82808a37 0x146c0c1871304a2) (w 0x19c42be820f12ee 0xb921dfc1bf0a5a 0x139448f42e5866e 0x22c1b48341093a)) (q (w 0x3f21b4c71b010a 0x197c462451b8ac6 0x127c39683690c1e 0xda61df8731094a) (w 0x72c2e6861305c9 0x2240428369033a 0xefc39884a50e36 0x816102869686d3))))) (q (q (q (q (w 0x16d2172c2e50e35 0x19c42be81cb033a 0x22404283bf8a5a 0x12960a3873106d2) (w 0x72e4dc86d50395 0x14b4338841f0afa 0x1cb41b48089010a 0x197c2854521894a)) (q (w 0x224045820f0b92 0x83e252872d037e 0x17f42e4841f0395 0xda404480850bf6) (w 0x1cc412d820e8397 0x2140e3420f8a42 0x23620e3c1890112 0x71c176857d0bfa))) (q (q (w 0x1cd41b485b5033a 0x197a0e3c70f041e 0x83c39a870f1396 0x22c0e3872d0a16) (w 0x72c56641c78112 0x71e0e380c30e5a 0x1cc40428369077d 0x1cb20e5c089038e)) (q (w 0x19c420f81cb0a16 0x1cc4044808b0a5a 0x160456641c7838e 0x23620e5c52b0cea) (w 0x83e39a82ed13ea 0x11403181c71605 0x11c033804900ca 0x19c02280490e6e)))) (q (q (q (w 0x71e0318065008e 0x2bf212dc07500c1 0x1c1c19085fb0b52 0x21c15782b30e1e) (w 0x72c3988089010a 0x129c28c81c70e16 0x71c38581cb0e62 0x5942854085841e)) (q (w 0x224045841105ca 0x21438780c30e5a 0x1cda042c1cb0e62 0x11c03380450092) (w 0x116042806300ca 0x1e2a023c4490e09 0xaac35f40498e46 0x34a031c4931346))) (q (q (w 0x110c3d58745081a 0x1eec0a387bc80cb 0x1f41d0815e80cf 0xe04030407b80f6) (w 0x7cc0f58119021e 0x280c150886880fb 0x8a2042c251035e 0x21e52183170462)) (q (w 0x26ca044c2a707c9 0xcdc1b3860b111e 0x10243768029005e 0x22c20886e88117) (w 0x101c4c086e88117 0xa43388611005e 0xac04587010a5a 0x78a014c08b0e02))))))) (q (q (q (q (q (q (w 0x174415f82c303f6 0xedc06c806d0132 0x156c1448a0713fe 0x11401485ad0ab2) (w 0xbe25481ee8057 0x22e3cc83df0f1d 0x163a04cc0450b19 0x1142c840d3808a)) (q (w 0x13e022804e82cb 0x1b20e3c0450ae9 0x164a036c029008a 0x15da0e5c029008a) (w 0x165a0f7c029008a 0x166a0fdc0450052 0x1f6a107c029008a 0x15aa114c029008a))) (q (q (w 0xa42b942b38052 0xb96014856e857f 0x362000c0290001 0xb8a06cc029008a) (w 0x5a171c0450052 0x1baa00bc029008a 0xa418443678052 0xa42d04309808a)) (q (w 0x11431f4369808a 0xa40228052876f 0x616022818480a7 0x91a124c0450491) (w 0xa416942478052 0xa411242d3808a 0xa40228202844b 0xefe02285bc8407)))) (q (q (q (w 0x49e0148045024d 0x6e602280290371 0xcf601480450679 0x166022802900b1) (w 0xf7e014804513bd 0x3aa10cc0450431 0xa427040eb808a 0x11424143e5808a)) (q (w 0xa40d244838052 0x11450a41a5808a 0x11422e44a58052 0xb7601482dc88bb) (w 0x8601480450041 0x262014c0450751 0xea6224804583f6 0x3443ff82730edd))) (q (q (w 0x1486159809889c3 0x148e1ad80a50131 0x26fa29bc821156d 0xa44054453b83f6) (w 0x6a420b40a98226 0x360da800c8523 0x28a229ec4f70995 0x63c534454f855a)) (q (w 0xe7e1cf874e8abf 0x26226bc4d70aa5 0xbd4359456187ca 0x2bc00b42f58fce) (w 0x1e042b184b08ad7 0x1fa420487ab1006 0xd7c3df88bd0c3e 0x146c16c826a86bf))))) (q (q (q (q (w 0x178411087bf0f72 0xd7c3cf86510c52 0x10443cf435f816a 0xec428c44b18fb2) (w 0x1dbc15784b10f7e 0x1292157c4c306be 0x1ffc3c0435f936e 0x10443d580310332)) (q (w 0xb143b787450812 0x1edc25387bf0186 0x13a436d80648333 0x25d4283818309ca) (w 0x14c2418805083e 0x1e7c018840d1002 0x1d1420484110f56 0x112c22486bd082a))) (q (q (w 0x1eec15787b7094e 0x231a032c7bf0332 0x1dbc3c08337037a 0xaa43a2879f0f56) (w 0x115c208840911e2 0x129c03285630a32 0x10940e840658f6e 0x139c11441998972)) (q (w 0x74609087b8837b 0x4e400780110179 0x1a6c16a807b0dea 0x3e129827d04f6) (w 0x105443a838508b1 0x19400782f904ee 0x1b8420489268023 0x19412980110d32)))) (q (q (q (w 0x1ee06187b68023 0x1eea09cc2430669 0xaa609c827780f6 0x7443df875b05b2) (w 0xea43ec42af80ca 0xbbc178886f136e 0x103409c83e90f3e 0x1eac03d87bb0822)) (q (w 0x1d143c082af00fe 0x1af400882b1054a 0x7443df80650eb6 0x1cbc3df40118f72) (w 0x1d6c008876f03a2 0x40447f401180ca 0x107c37f876f08fa 0xc6c2fd85fd0bb6))) (q (q (w 0x19c0a385630486 0x1efc154830680f7 0x1943ad801105b2 0x1943ad852900f6) (w 0x1ee16c8011018e 0x1efa03fc4e90229 0x1d6c3dc851b0df6 0x1ec00880c700ca)) (q (w 0x1dba08ac27700f7 0x19c3df81150d3e 0x1943ad852900f6 0x1ef2008c011018e) (w 0x1ef2033c0110a56 0x13a03dc011105a 0x11b432381c51122 0x19d42c086bd00f6)))))) (q (q (q (q (q (w 0x14bc335885f014a 0x1ef203dc0110f7a 0x1ef208ac011159e 0x3a0e2c0110cae) (w 0x70c098400f8546 0x3c3a280f701e6 0x16ac32681bf0f02 0x15ec519876f0ce6)) (q (w 0xb64190855b02aa 0x14e418e82e10f22 0x19ac334883b038a 0x1ef429786750b02) (w 0x156c0aa82890022 0x14bc33487e91076 0x1ec007c0110f7a 0x76c10481dc80f7))) (q (q (w 0x14b4405848e81e7 0xa9c06d829a8263 0x70e1c189dc81b7 0x1482000c00107d5) (w 0x25d20e2c0b1016e 0x5f20e8c337108e 0x21041fa417d844e 0x7760e585b883b7)) (q (w 0xd8427482e50451 0x1ed416f8801081a 0x1f4418586d1014e 0x1d9401c80c30f9a) (w 0x76a104c74f0f52 0x18241728347015e 0x2342113c229041e 0x247a13bc4e9033e)))) (q (q (q (w 0x1a52154c4e7079a 0x9c0b680cd020a 0x9dc154822708ce 0x139437e40cd93e2) (w 0x89e4f887b4820b 0xaa600889f10e9d 0x24b40eec1dd02e1 0x1ed2157c32106c6)) (q (w 0x1e2c01984090552 0x89c3c542a9882a 0x2b8421442278e9e 0x23cc53988cb067e) (w 0x17ac22f883f0b2a 0xc2c144890b0bca 0x149c3a787b501a2 0x1efc0ae8043006a))) (q (q (w 0x10543c58409044e 0x1de2113c2a9094e 0x1ea43e380070412 0x8263a782270eca) (w 0xfc42208017073d 0x18b4318883f0afa 0x30c10480111462 0xd8407a87c70166)) (q (w 0x1de420487b501a2 0xc2c3a78039000e 0x1ea411387650f16 0x3a424040b3882a) (w 0xcc0598251082a 0x3d405387cc81eb 0xcc05981bb0066 0x3d60dd8032814f))))) (q (q (q (q (w 0x1bfc2ee880512d1 0x10c06387790616 0x2cc07a8765014e 0x20ec174837a814f) (w 0xfd40ed861f0682 0x2ac0a18a2f036e 0x239452b8a59013a 0x29c152874f0616)) (q (w 0x1f1c1a287650f52 0x25d204ec0b304a2 0xe7c2e380a78c9a 0x30c1a2809d0306) (w 0x1ea405982510f8e 0x50e0d38ade813b 0x27410081990f8d 0x27620a80b30062))) (q (q (w 0x11141f981290841 0x1a342d9868f0c46 0x76e08c82d08167 0x1d2204ec4110139) (w 0x1a3c31187a3132a 0x48408087730ab2 0x104420a8147002a 0x12ac3ab4015813a)) (q (w 0x114401a83148243 0x244449f845f00ca 0x93c4d481d9033a 0xc410382150522) (w 0x158c07e8265082a 0x1d0c3a3814704de 0x31c20a813d0e7a 0x1a3c554874680cb)))) (q (q (q (w 0xcc00887ad13d2 0x9ba09ec2db082a 0x1024032813d0376 0x512032c0c7028e) (w 0x1a3c1ac874907ce 0xc9c4f4826f0c2a 0x4420a8563028e 0x31c03287c100ba)) (q (w 0x19600a809d0822 0x1dd423e81470f91 0x19404e8563028e 0x10542048172827b) (w 0x158c23e81470202 0x1a6405588dc828b 0x10541d884b701d2 0x102412882a5028e))) (q (q (w 0x1a3c311856310ca 0x11f40a381010ab2 0x1d9a074c1450ac6 0x117c1c5890b04fe) (w 0x2a0a2c3150876 0x1dc2388473085a 0x122c12684388017 0x4ec0a081450016)) (q (w 0x23ac51588df0aae 0x51c228803300ba 0x2e20a873b0ac6 0xb6402ec0530635) (w 0x188c2c080fd12ca 0x2cc34786950ee6 0x2c008846113d2 0x10243b6840d1002))))))))) (q (q (q (q (q (q (q (q (w 0x158c07486a90e76 0x11f43d1400b882a 0x4f42b1800b0ed6 0x274208801500ca) (w 0x42c2d782288017 0x25c0948108802b 0x1dac05a874080cb 0x3a62d18420813b)) (q (w 0x1a02084c6f50739 0x42e22182cb1472 0x42e08589190e85 0x1db439d84e10ecd) (w 0x28b2085c41b0216 0xe5415a826f040e 0xcc021815d018e 0x1054204810b0022))) (q (q (w 0x1024401876c827b 0x1a3c2f384150e76 0x7520a0c7670ab2 0x2440b0823904c6) (w 0xd44b18291029a 0x42c00880330086 0x104420084ad0812 0x5042728567027a)) (q (w 0x14c18f4035882a 0x13a423581270b02 0x225446a859f0d0e 0x1124063896b1112) (w 0x1f6440080430896 0x3b4204876d07c2 0xdfc208876b0d52 0x256a01ac53f006a)))) (q (q (q (w 0xdc4048c4e5033a 0x143c0084127912a 0x49c06380430283 0x1d9c3b880350802) (w 0x42a01ac4110ed6 0x1cf2093c0110812 0x24413741458d96 0x1a340a282870ab2)) (q (w 0x10c063856d0bca 0xd420a81270066 0x11fc0fa83ba806b 0xad40a6817f14da) (w 0x127c43584ed12c6 0x102408580110066 0x4f401a8567082a 0x22fc40c40358822))) (q (q (w 0x16d44b1814d01ce 0x8841d1409189da 0x1d1c3b88443016a 0x14fc07a81990022) (w 0x104420a8031006a 0x50404e83a68217 0x27620884150022 0x42c04e804309fd)) (q (w 0x244555409d8a7e 0xcc021849f0812 0x159c44f84150822 0x2422048c09d006a) (w 0xcdc1f886230d02 0x4422184110ed6 0xb2c008410b8122 0x23f41388740824f))))) (q (q (q (q (w 0x188c2ed81210312 0x105420881270d02 0x27401a8567113e 0x42c04880110886) (w 0x131c47c851e806b 0xfc419b87a08123 0x110c48486810c46 0x30c01980110822)) (q (w 0x19f4144409d806a 0x1ec402180d1018e 0x10543a587870686 0x70c03140c3813a) (w 0x1d62031c4a712b6 0x1c2403187391006 0x13944a785e50bf2 0x274208853f112a))) (q (q (w 0x10c06380330186 0x11242c0805c80c7 0x200420686870896 0x1dfc0ad88890fb2) (w 0x18c356877d0e7a 0x31c20880c30a7e 0x40444a405d8086 0x27402180c700ba)) (q (w 0x188c01b83f08087 0x156c139868f01a2 0x110c0bb804908c2 0x104429f80430022) (w 0x10e04a8288806f 0x28201bc415006d 0xcc01b8035082a 0xf64008803381ea)))) (q (q (q (w 0xcc01b4049806e 0x25d446083f68067 0x110c340864f0c46 0xcc19b80111212) (w 0xdc15280490f3a 0xce20480350822 0x1d2201ac3c50555 0x129201bc773016a)) (q (w 0x1e043a2880313f6 0x7ec17780988093 0x25b202ec3af0a86 0x90c0b8805d043e) (w 0x19c42be866b10be 0x732031c5390a5a 0x4ba00cc019003a 0x18c1e8409d85e2))) (q (q (w 0x228c2db861b075e 0x252c19080d311fe 0x160400c82c9013a 0x19d420f857d1076) (w 0x14b412186710cd2 0xf942db806e80c7 0x20ec04c80d30ab2 0x1be33a85810cd2)) (q (w 0x21a204ec19d1069 0xf2c20240a1852a 0x2b7a061c4b3069a 0x2b3c02240f584be) (w 0x11629786690ffa 0x2e61fa8a7f0171 0x20a4046892310e1 0x19a44478671083e)))))) (q (q (q (q (q (w 0x4442187bc811b 0x24b43fe81fa8203 0x14ac334883b136e 0x40404c80110f7a) (w 0x20fc56380470d7a 0x1eac295866b10be 0xefa080c0110f7a 0xfc453f826700c6)) (q (w 0x150c19b88dd03fe 0x217c41f86bd0126 0x1ef2031c0110f7a 0x2632085c01112a2) (w 0x24340958367012e 0x16b4235831b063a 0x19d42c086691076 0xb6c33585d904d6))) (q (q (w 0x52090c82b0f22 0x8740a980970252 0x16b413582bd121a 0xb6c2fd85f90bb6) (w 0x19c090846c802b 0x14e410d81cb0c86 0x21bc00a831d0636 0x1ef442785590ab6)) (q (w 0x5616d82bb0022 0x29a033ca1b041d 0x922031c66b00c6 0x14aa04bc9b703f6) (w 0x11dc174406380c6 0x8408540a791de 0x8600887bd0d7a 0x241be832d04b5)))) (q (q (q (w 0x1f60f881eb00fa 0x8c40b383c70011 0x543f687908217 0x49e4a4876e8243) (w 0x4a600888bb0f79 0x1eac35e80a50089 0x49a097c0110f7a 0x563f68791002a)) (q (w 0x1eec09481210f7d 0x11b403481a08243 0x26406986410ba6 0x156c35e807b022a) (w 0x2942a182ef10de 0x19a441d86750b02 0x1ef4297866b10be 0x87c51040698022))) (q (q (w 0x24b4567812f00de 0x150c177806907f6 0x1af405285590ab6 0x1fa441d866b10be) (w 0x443de852f0cd2 0x1a44a487be80d3 0x1a63dd81210ede 0x26200ac0150f75)) (q (w 0x8d41fa839912e2 0x543df407b87e6 0xb94231875a802b 0x21643dc80af05d6) (w 0x1edc203879f066e 0x1eac08a840b0e8a 0x14bc33886110d7a 0x1eec0348781002a))))) (q (q (q (q (w 0x1ba04cc0110f7a 0x4bc2ad8ad30042 0x48435e800f06b6 0x223c41d86710afa) (w 0xfec42f80a50cd2 0x19ac41f8099008e 0x1ef43ad80150a5e 0xbac3ad896d0022)) (q (w 0x87c3dc83e500de 0x4bc2ad85590f6e 0x11c1ad8523125a 0x20ec052809907f6) (w 0x19a441f885f0afa 0x1af4297866b0ce2 0x4403487810f7a 0x404007c7bb002a))) (q (q (w 0x8635e82e4802b 0x20ec57385090452 0x1fa414480d51192 0x14bc33a85810cd2) (w 0x443de800f0f56 0x53c01085b680d3 0xa2440180d500d2 0x160450686690fd2)) (q (w 0x14bc335883f0cea 0x8600887bd0f56 0x220416e84a90f3d 0x216427287b70162) (w 0x1d6c43886271502 0x1af450789af0672 0x20fc33886110c9a 0x1ef4007852f0cd6)))) (q (q (q (w 0x8601087810022 0x1af44fc83b70349 0x160450685d9002a 0x14bc335883f0cea) (w 0x8601080110f7a 0x1a63c088030e89 0x2bc065810d0135 0xafc112832102e2)) (q (w 0x8a402985b10b72 0x26dc49681cb041e 0x19a441d86730d7a 0x1604335883f141a) (w 0x3c295808d0cea 0x1be00887bd0f56 0x74c541830d00d1 0x123c3ad87b90306))) (q (q (w 0x193420f87e91146 0x19c4334843f072e 0xce429580550cd6 0x443de87ab001e) (w 0x1efc03783910006 0x56010876f002a 0x26dc18689d70091 0x134c2a489750306)) (q (w 0x19a43f4883b0aae 0x14ac335864d0f72 0x8600780110f7a 0xd7c0a984e511c5) (w 0x1e4416c855b0ab2 0x1f9c01086610aaa 0x20ec2d6801507f6 0x14ac33587b90cd2))))))) (q (q (q (q (q (q (w 0x8600780110f7a 0x8422d848505e9 0x54203879f0f72 0x4403187bc8043) (w 0x1e7c01087bf001e 0x1a5a010c015080e 0x14e4190404983d6 0x541fd835f00c7)) (q (w 0x1604334883b0486 0x1ef4007852d0cea 0x3e010875b0022 0x6d40f983d50741) (w 0x8612888db0796 0x15405882dd076d 0x1a619b8a8110b2 0x19ac2ec864d13f2))) (q (q (w 0x1be29686710c22 0x1e7c007876f0d7a 0x8ba04cc0110f7a 0x22ec3b7409b816e) (w 0x40600887bd001e 0x1ef43cf809b0131 0x404007876f0022 0x3c2038014801f)) (q (w 0xf7c2d280b8801f 0x123442c401182ca 0x2a408c8386802b 0x257414f824501f6) (w 0x964202835111ee 0x23dc477409981be 0x37c04c83cb048a 0x57c1e083a08133)))) (q (q (q (w 0x2a649e84c9098e 0x7da05cc0c70f31 0xcc00540c782f6 0x21bc01381dc8017) (w 0x17ec34783630642 0x16c06082548067 0x3ee25a877280b7 0x1312080c1ef0cb1)) (q (w 0x76a03ec4c700fa 0xf6c1ba410d84c2 0xd601a8492822b 0x12ea08cc18f14e9) (w 0x2c3e241218016 0x4a6005874c824f 0x1062097c00b0eed 0x2c3d9413d8016))) (q (q (w 0x51600587a68283 0x1f3a0a3c00b0fa5 0x2c3c4414d8016 0x58600587ca82bb) (w 0x1d8a0b3c00b0d99 0x2c2b441718016 0x5de00582b882e7 0xdba0bdc00b056d)) (q (w 0x2c4b7417f8016 0x6860058a468333 0x2b5a0d2c00b14b5 0x2c11541bb8016) (w 0x22e005808a8387 0x29e2014c00b0051 0x1474499400b8016 0x6bc091851501e6))))) (q (q (q (q (w 0x75621e800e81e7 0xd44512810b0809 0x6bc4f7829d0226 0x76621c800e8217) (w 0x3ca0edc435001d 0x42a079c0410952 0x22606f80890796 0x59a085c85b02cd)) (q (w 0xa9c04441dd909a 0x7d615083248113 0x50a0fbc2590741 0x14ac0a3414384be) (w 0x8262968140840f 0xf7a00ec01d077d 0x44c06d401f803e 0x6e00d81c481b7))) (q (q (w 0x5e2050c2930141 0x1b8c17241798886 0x6600c8184838b 0x3a0c2c39905b9) (w 0x1dc007421587c6 0x8861c1800e80ef 0x3a113c38b001d 0xe24007422b88f2)) (q (w 0x8e6227800e8463 0x3a124c451001d 0x11bc007424d88a6 0x956238800e849f) (w 0x3a12dc473001d 0x10cc007425f88f6 0x47608e800e84c7 0x3a08bc117001d)))) (q (q (q (w 0x4440074267885e 0x9ae218800e8223 0x3a137c42b001d 0x47c00740bf817e) (w 0x46e08d800e823f 0x3a138c437001d 0xa3c050400f8876 0x1f6329807c8143)) (q (w 0x972025c04b0309 0x283a0c2c70d045a 0x8b6295866b107e 0x97625082510609) (w 0x8ae12f822b0011 0x31e16a8ab7018d 0x31a074c0e90c3d 0x9fe13e827b0dea))) (q (q (w 0x267a147c07703b5 0x92433042938652 0xb442928270852b 0x18214ec11d04b6) (w 0xcba152c239049a 0x4e00983510796 0xa62154c11f04e1 0xa3a14cca8d0d4a)) (q (w 0x3a41f8428f8492 0xb1a074c4450206 0x3c293855504b6 0x76a081c249051e) (w 0x9540ed42ab8442 0xa9403b82b18462 0x1dc15281da856b 0xd601a82910cfe)))))) (q (q (q (q (q (w 0xa46030811704e1 0x3a15bc2310989 0x1dc05d82b9844e 0x2ee08b839d0292) (w 0xafe06b80d50051 0xb1624781ff0039 0x20ec3fe892d0451 0x13141108060858f)) (q (w 0xade27b82b68593 0x13120dec4e90379 0x1a9c08f42cb844e 0x132216ec1170596) (w 0x67c15f42df8442 0x1a3c2f382870512 0x8c40ed419f8ab6 0x9c42b88ae485e3))) (q (q (w 0x15342a8821303b6 0xbd60b780528427 0x75c0b18223062d 0x63c0d385f50536) (w 0x64c00541a784a2 0x2e14081910502 0xbd20c9c55d0a79 0x5b618d831d02da)) (q (w 0x3ca06ec0dd010d 0x11843d740f3854e 0x156c23087ac83af 0x14bc334883b0447) (w 0xb7408e83ec8537 0xbd61c084c485bb 0x1aba154c0770551 0x4a217cca2f0dea)))) (q (q (q (w 0x15740ec40cf819e 0xc1e1688abb04aa 0x288c18ac18312e9 0x19ac326822f0156) (w 0x8a218bc7a30a56 0x9c23280d3136e 0x26c4fc806f0666 0x1b1429f83170ee6)) (q (w 0x19a441d866b0bb2 0x5843e487a30a56 0xc7e10a81da862f 0x1362192c24f0492) (w 0x9242aa4327888a 0xcb64d082e48653 0x8a42e8897503f2 0x26dc496885900da))) (q (q (w 0xb920fcc33710de 0x27fc01582290192 0x21bc36287850512 0xccc53f82248193) (w 0x21bc4db84a50452 0x18ac1a08a64866b 0xcd429c83210a06 0x156427286c5035e)) (q (w 0xcd219fc33702c2 0xcfc3af824300c6 0x1b1419b81f90192 0x184433585ad0c9a) (w 0x19d42c087e90ce2 0x14ac334883b136e 0x1f243ca87c102c2 0x13aa064c3170f46))))) (q (q (q (q (w 0x23244a381018202 0x1ec450b83178ab2 0x19a444787e91076 0x74a19fc7a50a5e) (w 0x9c41108117138a 0x93c1248215064a 0xed40804343804e 0x19c430889470686)) (q (w 0x14bc33487e91076 0x20ec19f85590f4a 0xcfe3c3852f0cd2 0xaa2147c81d051d) (w 0xa3c113895f11de 0x9242ad87c308be 0x7cc08643458922 0x289400481f70622))) (q (q (w 0x25b43b081af07aa 0xc6c04c82d90e96 0x86c10f84750f86 0x1604338857d042e) (w 0xd0c08084e50cea 0x1394334883b068a 0x1e943388611076a 0x14ac334883b0ab2)) (q (w 0x40219fc0c9067e 0x1e1c144894702aa 0x21bc2ac87e9105a 0xd1629586691076) (w 0xb6407f814903a5 0xc8418d82c302d6 0x2ac080821b043a 0x1244235822f0492)))) (q (q (q (w 0x19ac2d6882d0f62 0x21bc2ac86750b02 0x1e9429586691076 0x188420e82c282d7) (w 0x1dd41288527042a 0x20b410d821d12e6 0x149a1acc5590f4a 0xc94113835f8226)) (q (w 0xd640808027042a 0x160433585ad02d6 0x20ec43785590cea 0x1e5c1a2852b0cd2) (w 0xe720b5c0c9067e 0x271403082a9022e 0x9241478221044e 0xb40df8120851f))) (q (q (w 0x137219fc287059a 0x95400481f1061e 0x9a412c828f04b6 0xb262ab82c8868b) (w 0x42c117804305c9 0xc6c26f82c486b3 0x29fc02980d308ba 0x7ec35c84a50666)) (q (w 0xe441064367866e 0x11343b380ab12ea 0x27a41ac822f00de 0xd9c0858a0d00aa) (w 0x83619b85f30a7e 0x27a4134890f051d 0x13940de820d0f3a 0x20fc32684e909ce)))))))) (q (q (q (q (q (q (w 0x19a43f4883b0cd6 0x83629586750b02 0x35e23580d71201 0x1bc0f882d50ed9) (w 0x49417f81170012 0x9a414782c904aa 0x52c496853f0d72 0x35c3be436f804e)) (q (w 0x1394106836f0f3a 0x83629586691076 0x42c1ac81f90ef5 0xb4c016435986ce) (w 0x1df44018287141a 0x83c2e183590f3a 0x193427484e7037a 0x20ec33585ad107e))) (q (q (w 0x19d42c086690fd2 0x24b43bf42d38a56 0x834169835993fe 0x14ac33487e91076) (w 0xb4e4f48344841b 0xb4c1b3c3670f39 0x19a441d866b0c9a 0xb4e29586750b02)) (q (w 0xf3c1b7c8a30319 0x1bc4ba844d119e 0x107c335864d0c42 0x16ec33a85810ce2) (w 0xcb442c406f8be6 0x894026833903c6 0x27a4506806f0f1a 0x19ac2d6883f0216)))) (q (q (q (w 0x19d42c086691076 0x19341b385cf0a56 0x1604334883b0cd6 0x21a037c52b0cea) (w 0x78e501884b02c6 0x14fc0de82d300dd 0x83427484e709ca 0x20ec013834480df)) (q (w 0x105a169c52b0cd2 0x280c03b8121036a 0x54c486876d1512 0x1e3c3d6855b010e) (w 0x52c01382d3125a 0x19ac2d684e500de 0x83429586691076 0x25d2037c0c902d6))) (q (q (w 0xccc53f80d3119e 0x193419b84a510ba 0x19d42c0866b107e 0xcfc3be40878a5a) (w 0x19a43f480870f42 0x6f41fd84e50a5a 0x139c274820f0b86 0xf44029850a8297)) (q (w 0x14c09a84d880a7 0x2643a0896502da 0x16041a2855b08be 0x1ad43d0883f083e) (w 0x21c33586710cea 0x7bc30e83fb0a5a 0x111409588b682db 0x25940758225063a))))) (q (q (q (q (w 0x19d42c0866b107e 0x1e34095c4a50a5a 0x5b41fd80870d6a 0x139c0de84e50296) (w 0x2bc172408789d2 0xdac46e803b015f 0x18c19b85030486 0x19c4308866b107e)) (q (w 0x19a441d86750b02 0xac358414b8b0a 0xae1fd86ad0392 0x5b628183470c55) (w 0x5b430386050295 0xfec273802b0642 0x1fa433886110cd6 0x19d42c086730b56))) (q (q (w 0xae334883b0a72 0x55401582890ef9 0x20ec1a187e90ab6 0xc94113835f0cd2) (w 0x20ec0438027042a 0x432015c52b0cd2 0xac03740878622 0x28f2015c16b0192)) (q (w 0x4740ec8221097a 0x1be27c84f70012 0x9240378269051d 0xae0158826821b) (w 0x91a0a5c25b0011 0x220aac82514fe 0xcdc0aa416b84ea 0x13dc0a5806e82ab)))) (q (q (q (w 0x394461406f89f2 0xa64004840b02ee 0x82072c4f909ee 0x93c086402185f6) (w 0xc941108ad482db 0xf3c28541778492 0x95408b83788393 0x92408681d304b6)) (q (w 0xa02106c2fb04a6 0x188c1fa80ab062a 0x8344f4868f0c9e 0x982106c25305f6) (w 0x7c455b84cb044e 0xb2400482ff022e 0x1bc12d825504d2 0x1172037c249021a))) (q (q (w 0x25944c3810d8566 0x193c311862f07ea 0x27a4230868f0166 0x59c106812f00de) (w 0x247c20681bc841b 0xc341e785bb0252 0x9940c1801d031a 0xa32130c1bf024a)) (q (w 0x83c15f85c3005a 0x20ec3f4892d136e 0x25d4467826084eb 0x57413a864b0bee) (w 0x1da130c1bf1002 0x9845418a89031e 0x107c0e4844c84c3 0x17942f485f30c4e)))))) (q (q (q (q (q (w 0xafc2358289037a 0x20040ae8357033e 0x1fe0b8807f0486 0x1fc544800d00ed) (w 0x74c09282610242 0x5340e181410a7e 0xb02006c249028a 0x1a340ec85ad01fe)) (q (w 0x1394004855904b6 0xb7c1648a7703c2 0xc0c18082b70442 0x3416c85490006) (w 0x50410680b90fce 0xe12481450386 0xacc1f8804b08b9 0x21ec325861f0c16))) (q (q (w 0x59c0ae86d304ea 0x2e409782db1002 0x6c1db897a801b 0xec4f985f080ff) (w 0xb9407f8587034a 0xddc05580b10292 0x4a40ba807f079e 0x494097816713a2)) (q (w 0x2e409782db0316 0x156449681bc8077 0x192c058883b05ca 0x155c01d897503a2) (w 0x4bc12481670a7e 0x27bc06e82968077 0x2dc00681af054e 0x5044e883770252)))) (q (q (q (w 0x2e409782db028a 0x83401d832880ff 0x44a01dc1450282 0x3403f85250572) (w 0x9242ab81250276 0xec0a28141041a 0x109411381028077 0x3403f85250226)) (q (w 0x4bc16d8377016e 0x5140a0820d0172 0x4bc0d086150076 0x50410680b90006) (w 0x3240a2814d0386 0x233c00e40038056 0x193c1328975002e 0x2544b286950b02))) (q (q (w 0x27a4347862307ea 0x4ba006c14104e6 0x259404a800d021a 0x3a4327862307ea) (w 0x27a413984610d1e 0x32410680b90006 0x5140a081c302ce 0xe01581270056)) (q (w 0x124c0cc89590241 0x12fc0f88009069e 0xb44167810f00ea 0x9642ab8497126e) (w 0xf2c0f9813e801b 0xbec01088db013e 0x19c143401d84a6 0x21bc4db80270043))))) (q (q (q (w 0x6a01dc83b0fd2 0x175c1fa896503fa 0xa203ac61f0bee 0x9c1448845012a) (w 0x1fa401d886f136e 0xca01dc0751076 0xec0ae4075936e 0x29c1ea403b825e)) (q (w 0xc3c0dd84f706a6 0x31417a84ee80ff 0xb4404c89c505fe 0x194c03e84750796) (w 0x1fc00680e5007e 0x5b400e803b04b2 0xac0e1814d028a 0x155a006c0c90006))) (q (w 0x1b841388227017e 0x854192824f02ee 0x100c0cc401d8492 0x63c0c08815097e) (w 0xee29383cb0352 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207187575708991492),(1,139104328794312),(2,7932955736791659724959),(3,40135731519513),(4,13825851550),(5,56826228951979802187989140),(6,1139542662623854779),(7,990907380299677786),(8,6896318869702584238403989515943940),(9,1040449724980166851),(10,8120475668),(11,342296114151784466),(12,7870307809692352212156013556760600),(13,41784998985749),(14,1139539912770887770),(15,37936104177682),(16,11437332636710513999902),(17,8892389116447317893286),(18,162738928459817),(19,25636331551),(20,540474839325196306),(21,139104328679545),(22,161631296618535),(23,1058472919515340958),(24,13423018121),(25,1891561874496274456),(26,4827795387613782622955972783841370),(27,128654941290517),(29,39881647386525183496234957326794506409),(30,145140366901257),(31,1062978720179380399),(33,170427993464851),(34,309521583037329069856906248196),(35,22818037837),(36,1139539913173590187),(37,881512443319840370337517862930),(39,1842014031989407748),(40,71637525696214962529476771),(41,7464758664005246930059249672486916),(42,8120926276),(43,25301065757),(44,12544024681245590061074),(45,9334881263145547178137),(46,7707625167948136315313443276292100),(48,13691617436),(49,210028196134943),(50,1270046982769172501),(51,351306062387011614),(52,59157298749824457161678844768943308804),(54,222656339492894),(55,1139539913844678746),(56,14758836437238692413464),(57,1153060609002922204),(58,15496985459102193156120),(59,14161297498),(60,1071983718196125861),(61,14316204794400265633796),(64,210014103592991),(65,208915598319645),(66,1044962119425368233),(67,7158183480145871126687),(68,1040449723704877209),(69,963872581147476026),(70,1697923587556171855),(71,126457461932231),(72,633898146676459639960509989032),(73,186925365960777),(75,945901042579088887864721915908),(77,66525352861725),(78,6161757496308828241945),(80,1044962119962255511),(81,100065961246871),(82,25502392349),(84,8707921652069984256170),(86,1387141674135920659),(87,216055712751620),(89,210562785697821),(92,12483231802),(93,581898316321025566623774482522),(94,873797844385079445),(95,873787398689087578),(97,8523395679382079348886),(99,70729097265500169579045018),(100,139104328958152),(102,2292137612365193928019695309627396),(103,1540314643498197023),(105,1769956437951479812),(107,66526292402207),(108,767556375221621368084616118290),(109,7158160952250988773529),(112,968380583385489559),(113,968380584794800279),(115,102266125508775),(117,1769956439092584452),(119,1044962122109862046),(120,807173478830196070947794133001),(121,8855477597407708258457),(122,1058448727910678691),(123,1261060124546637832),(124,1261041432714747912),(125,1387237340171534395),(126,140754468823228),(128,504464186395705374),(130,2629871),(132,8670816494188712099989),(133,5),(136,87421711769690),(137,13020618931),(138,8560212598639050653832),(139,102814874558554),(140,6678523091635206955171),(141,873787398823305306),(142,102815008776282),(143,873801142919979098),(144,131957033337000),(145,1040442027123564713),(147,1884280),(148,10201530392),(149,65306073473018232029158903373694746628),(150,66528037437488),(151,12080578612),(152,8120729636),(155,1044962120767660190),(156,68727060529193),(158,14362935448),(160,14362280022),(161,8670811988390464225443),(162,13422755912),(163,16912449656),(165,122609372348506),(166,16107110512),(167,1297054836503805975),(170,8377546392940213213249094969532446),(171,1540281106178498585),(172,10805797016),(173,1135009372893061174),(174,12214796342),(175,6936818044912614621354),(176,1917048),(178,1783467236833591300),(179,983045),(181,8670897558983346995354),(184,11275272232),(185,17249042672),(188,104584258810754058216972307),(189,101717040758936),(190,100067035119783),(191,1080994767956148390),(194,968374537346736281),(198,1315079681447624741),(201,8671010159969147633827),(202,1085498367852109997),(203,140754468823227),(204,8855509139098915356857),(205,98967590600869),(208,1080966177231274104),(209,161631833538599),(211,56221839838157630692679816),(216,210028196233247),(220,508958438496477188),(221,927846539149631608),(222,215511863255070),(224,1085498367583641769),(225,13422755909),(226,26376699922),(227,1805985234970443780),(229,220457316237342),(231,131407411994782),(233,1139539913106489500),(234,999914579554418778),(235,128657222525019),(237,999920077649821786),(238,434181),(239,1058473471284469929),(241,581901641826318759777453645993),(242,68724040630308),(243,169331032367157),(244,855784546662342809),(246,8523341629039725543619),(247,224855362748446),(250,8560113508450185797768),(251,927844889882189994),(252,7748761976808050753472397641736196),(253,213860246470686),(256,9298059832042410147964),(257,93694961095906397704650756),(258,139103053521067),(259,25234997372),(260,25234686038),(261,11364014103504586506294),(263,217708537167902),(265,9445872498505571516506),(266,14430134362),(268,1891727905920000004),(272,129206375243866),(273,210022157697115),(274,7971779290015281558481987357081604),(275,129206240960602),(276,215509513912350),(277,122609976328282),(278,8120836173),(279,8120770580),(280,129206509461594),(281,71032915225967506482290846),(282,169328347815956),(284,14832738394),(286,1139513522208940053),(290,1040435979809480854),(291,111233719699483242835197980),(292,16980353114),(293,8389042212),(294,14832345178),(295,14967038042),(298,14966972506),(299,8671014676764122529950),(301,14966579290),(302,72846303932868154042523814),(303,122609976205402),(305,116012101099610),(307,122609707737178),(308,1139541563380555949),(309,122609170866266),(311,121509659238490),(312,999920077649428570),(314,124826018602742744464416808),(315,62126098341929),(316,117658147291287),(319,70729097265501819047919768),(325,170435509936150),(327,76473339799272351820251226),(328,67103500501872435883507802),(329,128656552321223),(330,1139540460647653466),(333,126458199482459),(334,8117423179728046776410),(338,14832468058),(340,8191345267310241005658),(341,8670969634721139105882),(343,115464222081260312053792792),(344,1058466872805679194),(346,1058459723429593178),(347,1062978720179544154),(351,4427610433742518468631),(354,107597202157079513656524828),(355,227075458523182),(356,9335124487212507562074),(357,1071986469458436186),(358,1396246741939707959),(362,846779546430947482),(363,940945655644488522878473805828),(366,8892393622245230207066),(367,1062978718434410586),(369,777519436054934214893273309237),(370,26373931012),(371,208915598368813),(372,7932991760090046677142),(373,1085496718316200105),(376,8670969634721139122266),(377,208915598319661),(380,586854307718535750470287425685),(382,9445818464107142906061),(386,8560329682882506670246),(387,4685781368887234863680508528902234),(388,210014237474846),(389,138551887888453),(393,12819316918),(395,14094708649777072554039),(396,195717633581101),(399,999920077985366106),(402,139102650974298),(403,66526560624665),(405,581901641235950890175106957470),(408,13577938677308997992558),(410,63477127469418546300327370886767427588),(414,6490564214786467435133729746657284),(415,767611689260186584780712108078),(419,179226167328839),(426,963883583378350274),(427,7584202793),(428,1720545496320622623),(429,25502392365),(432,391850552654454792),(433,21475229725),(436,3505286745255513014302),(438,1080994218401947820),(439,111231948812035672299110437),(450,950360688592978072),(451,8523364145387386757278),(454,20805115959),(457,1558297154224234522),(458,819754099503464500),(462,1058449279075770522),(465,1531362425193586708),(470,64987548177061670326337688),(473,210014103625815),(481,846777347407585433),(485,14430134434),(489,831994842449396930543895257113),(492,8389353559),(518,5838725145),(527,3481969),(529,70126220780190092443926698),(531,169328347742227),(532,13020602547),(547,1837513183423201352),(554,126454038732853),(562,66528037527631),(570,14967038126),(580,27917738022),(584,1720507013413077083),(586,11806880069860931059744),(594,1720424541450518558),(599,14094450869),(601,1040449724912836771),(608,195728774856740),(619,9445872508950931939516),(621,1071984270166909123),(622,8781708629464334090410),(632,27985420379),(633,68727597654089),(634,8892402627246200119465),(637,10330595556177620475929),(638,508967237140013097),(644,210014304919631),(646,4464472393944639283225),(647,8389353545),(648,1071983718397567145),(649,9335137999114995482813),(667,7527113854721564467354),(668,25635856415),(669,2988723862498156331038),(677,1071984270166532259),(679,6936791018366443921556),(683,139104127639708),(687,824258248953847956),(688,274851403513696068247367155716),(693,2804089767131418402837),(701,3449209),(702,3481897),(704,3547457),(708,3252489),(709,3318025),(719,8389091354),(721,3383643),(723,1333126515751460900),(725,3514649),(726,3416379),(727,3219739),(729,3416411),(730,1085496718383702182),(733,3219749),(735,3186983),(737,3252519),(740,3449129),(741,68727597662267),(748,3416373),(749,3449141),(755,3449143),(758,3383611),(759,3219787),(767,1445695617258520584),(768,544968543817728020),(770,3187015),(775,3449161),(776,3481929),(784,8120926281),(785,3449173),(787,27985150020),(791,3449175),(806,3416421),(807,3449189),(810,132507057873052),(811,8389599324),(814,563012083210747952),(816,1139540462862295221),(830,20871880763),(831,130857655943341),(836,14094393527),(843,16980353196),(845,11476992165),(848,18791727109),(849,1071985916682657955),(861,8389042196),(869,8389042201),(878,6936804533563573993620),(881,2916357),(883,1085498367583789254),(889,10920801280799883427865),(890,10403119253),(893,68727060521001),(902,968374537346662553),(914,7379535391383689314357),(921,132506654728361),(1004,8389361737),(1007,25502392373),(1008,112161730027669),(1009,3375225),(1012,3383607),(1013,25300492310),(1014,16980517051),(1020,855785096552431639),(1022,27716673615),(1023,562997785868541977),(1025,170430141227033),(1036,1085496718316355754),(1038,1071985917487964323),(1040,112162871140533),(1043,991342),(1046,991326),(1050,4464440851153048338457),(1053,3383679),(1054,3137913),(1055,3416405),(1057,8389599277),(1061,1040432131384615062),(1063,3137657),(1068,8120729620),(1070,2785285),(1071,3416445),(1076,70126220793699242125705382),(1078,855787295844245658),(1079,3129423),(1080,66528037683280),(1084,25636249679),(1087,1071984270166909129),(1091,1558357077675171866),(1092,25502392379),(1094,842274297670394025),(1096,25502392397),(1097,175929444237353),(1098,8389509179),(1099,8389509212),(1105,202317723467817),(1116,25301065781),(1117,8389599285),(1123,186921540558873),(1124,170430141227039),(1128,7382425638),(1130,8389378107),(1131,128655343722557),(1133,14094393525),(1134,22817611796),(1135,112712626946228),(1139,70126220762172394527023240),(1142,1044962120432017571),(1143,1071983718196240547),(1146,1333127614860410916),(1151,202317723713577),(1152,66526762426390),(1153,1540282755446136857),(1154,66526292525078),(1156,25502392411),(1161,169328347742233),(1168,8120918103),(1174,25636298783),(1175,131957302050973),(1176,89471357580218671389024264),(1179,1058450378654703779),(1180,8892389092256921264297),(1188,16980517045),(1190,1004406083547447455),(1192,8389599292),(1196,8523251548799699968169),(1199,117661368910023),(1201,1085496718383702214),(1202,22817759309),(1205,102266662002749),(1209,175925820301360),(1210,23891353636),(1215,1085496718316462281),(1217,1139541563380416668),(1221,1067454278904684692),(1229,12101392913613734617113),(1234,229256563482677),(1237,1333126515751460872),(1239,195718237560873),(1243,25636511791),(1248,1477220814649892889),(1250,139101912670395),(1251,175929444237359),(1256,37387422310425),(1268,25636331607),(1269,27716706391),(1276,20669964333),(1278,8523364145386782736542),(1279,210027525103647),(1281,1040435979809628329),(1283,210027525103663),(1284,22817513501),(1286,22819635229),(1287,22817677389),(1297,1139513522209980564),(1298,1071983719337189542),(1303,89620667891861),(1304,188022595969046),(1305,28186746933),(1322,6936791021115222990996),(1336,1135006073419169829),(1343,8120729629),(1344,66525017317401),(1348,14094360757),(1371,846779546229661850),(1373,927846539149631651),(1379,208930027315229),(1381,1058458075168858268),(1383,8389599309),(1386,1139540462862434485),(1388,131955422748872),(1391,8670811985641483829411),(1393,626468692387718947242868285593),(1395,175929444130848),(1396,1396244541707845687),(1402,15906439365),(1407,72846340749790159054356616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471401 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2ac1fa883f0911 0x12740cc819d0506 0xd4400984bd00f2 0xb3203cc03b0852) (w 0x33401984e50bce 0x5c4121835704ee 0x59c0ae80790242 0x2e40e1814d028a)) (q (w 0x48420184988067 0x9441e5803b036a 0x2bd418180331512 0x34015855709a6) (w 0xce0648003003a 0xa433f8107110d 0x21bc4db802709ca 0x187c41d85a30ab2))) (q (q (w 0xa621f869707e2 0xd9418d85030ab1 0xd0430785f90d1a 0xaf424e85f10b5a) (w 0xee26381e101ce 0xfd44e380430001 0x1a5431185e70b02 0x139446885590d1e)) (q (w 0xea03cc1bf0076 0x5c4121831b020a 0x155416c830100f2 0x2e40b3815d0052) (w 0x6441d6401d803a 0xf2c2aa869708b6 0xd042ff831a8053 0x5c447682430072)))) (q (q (q (w 0xc0c517855f0242 0x1c34094802905b2 0x7454483cb036a 0x5340a280c90066) (w 0x34001802b0386 0x102c4e88128803b 0x7409782db025e 0xac0e1800d0172)) (q (w 0xe01581270006 0xbec33080490151 0xcec08a400d84a6 0x84405e87e10692) (w 0x10413d88e7018e 0x12a412982ad14aa 0xe9403b81ec803b 0xdb43d789e9023e))) (q (q (w 0x20ec063818f00c2 0xbe43348a230016 0x12a4042801d0a5a 0x2e49782fb04a6) (w 0x7ec00ec61900a5 0x35c45184e9141e 0x28343c2875f11fe 0x20fc20f8581011a)) (q (w 0x14b433586710cea 0x5fa014c7af0216 0x1a24015c077036a 0x27a43af88ff09ca) (w 0x19c4334841f1076 0x2c3d780290a56 0x584001835d0f92 0x58449087ae8017))))) (q (q (q (q (w 0x14ea005c00b052a 0x2042848a0f0476 0x107c41d85050a0e 0x19ac3388669107e) (w 0x2c3e040298a56 0x1ec05881c48017 0x139c49681bd03f6 0x19a441d883f09d2)) (q (w 0x14ac335864d0bb2 0xa408587730067 0x5843d787c906ba 0xa005c0030016) (w 0x4c2005c00b080e 0x13419c8a0f06de 0x8a42dd8a0d044a 0x1ff42c0846b136e))) (q (q (w 0x20b441f841f1076 0x19ac33886690cea 0x1b143d787950a56 0x58400587c904ca) (w 0x228c120818c8053 0xb8c2ac403b825a 0x11842ec85ad1076 0xb6c416866b0cd2)) (q (w 0x1ebc3b987950a56 0x101c005802902c2 0x1244037400b8006 0x14ac334883b0f86) (w 0x253412a80088053 0x135408b828f156e 0x94c124829503a6 0xa4005404185f6)))) (q (q (q (w 0x12fc08b82d48053 0x92414a804103a6 0x8f41fb404185f6 0x7419c84410262) (w 0x193441f841f0dc6 0x7ec296866b0ce2 0x49427484e7004e 0xd740068557109e)) (q (w 0xa400580410006 0xb4143877e8093 0xb92030c1bf0a22 0x1843ac8189084e) (w 0x19ac33485d90fd2 0x27a435c876d0a5a 0x9c0de806d0b8a 0x13a427384e500de))) (q (q (w 0x1b04019877080c3 0x19a441d80610f5a 0x2c00180490a56 0xfda014c8270052) (w 0xce4220839300ca 0x6f40fd85af003a 0x572024c4e909ce 0x55c09483c31192)) (q (w 0x11840b382bb0092 0x572030c12505f6 0x74a032c1291206 0x188c1ae82fb00c2) (w 0x16cc347862f0bce 0x27a4348841f0d1a 0x49c03782690d2e 0xa40a084e5029a)))))) (q (q (q (q (q (w 0x122030c0030016 0x5340b3835d0166 0x1a3c311814108c2 0x1a4420f868d0b66) (w 0x642df81a28093 0x6244d7836311ea 0x57428881710486 0xd7402488c902ae)) (q (w 0x53409384e909ca 0x18bc2f385c90c9e 0x1a3c09786950b02 0x1bc4f480610282) (w 0xaec0058003024e 0x19200cc0290282 0x5c457184a9010a 0xc006854711fe))) (q (q (w 0x65c17d8253029a 0x360a0804108c2 0x4a2020c23b0a0d 0x3409340498826) (w 0x1a3c348862f083e 0x64014800b0ab2 0xecc0378126801b 0x2cc12340618016)) (q (w 0x1a4420f868f0c46 0x1960a6814108c2 0x4a407984fd02e1 0x194464815702ba) (w 0x18bc2f38141029a 0x35400040658d1e 0x57414482870372 0x8d400f407982ce)))) (q (q (q (w 0x2cc05a88c70196 0x176c31181291462 0x504230868f0c5e 0xf42c585c4803f) (w 0x62447a81cd0346 0xa1407981710486 0xd74032806b00f2 0x1a3c2f385c9029a)) (q (w 0x50400f80ed08c2 0x4bc005800300de 0x50400c800d00c2 0x33c0a0400d8052) (w 0xa400681268033 0x14440158526801b 0x25cc3c3877504a2 0x87c3f48581050e))) (q (q (w 0xc2433486750436 0x24b427287970a56 0xa60158a88803f 0xce4116803b0261) (w 0x42c506802b80a6 0x7ec30c81bd0b76 0x19ac41f84e909ce 0x19d42c08671083e)) (q (w 0x24b4001835d0a56 0x2b5201dc003003e 0x14e2ab82c900be 0xae0fd86190055) (w 0xc00f80330075 0x7e42789e90216 0xd6429c85110929 0xec09581bc8077))))) (q (q (q (q (w 0x19a433a87e90b02 0x139c35c84e50a5a 0x14b441e878f09d2 0x34001801f0f62) (w 0x2834019802a803f 0x19c420f866b107e 0x13a429586750b02 0x1f0c0de85bb08d2)) (q (w 0x42c1ae892d0ab6 0x1eb429586691076 0x7e4138003003e 0x632015c27502b9) (w 0xfd424782e50162 0x2834112804d0672 0x187c2fb803b8b76 0x2e40b3802b0c96))) (q (q (w 0x17e15f82888057 0x228a030c15d0fd2 0x187c32d801d141e 0x684029812500c2) (w 0xc1ae802b037e 0x9240de84e502ce 0x139c49681fb13d2 0x682015c14d09d2)) (q (w 0x49c00185110052 0x27a4272800b0056 0x179c02f815c8053 0x74507850a8057) (w 0x1a6c4c1405383f6 0x64151805b04f6 0xc6c1b182d900a6 0x6840b882510486)))) (q (q (q (w 0x59c1ae802b0a22 0x18bc3118141029a 0x1a4434a841f0b02 0x13a409380290d1e) (w 0x2c00184e509ce 0x7c0a0814d001a 0x2b9c1b1814e8017 0x23fc00040298476)) (q (w 0x35417285b70052 0x57446882891006 0x107c34785e702ce 0x156434a85810d22) (w 0x11a401d82288003 0x126400c834107fa 0x59c25481af01e6 0x188c3278141029a))) (q (q (w 0x1a3c09381bf0c5e 0x662ac86950b02 0x1a4420f88ff02e1 0x62014c14d0ab2) (w 0xc00080290082 0x1564348841f0282 0x53400680b90016 0x48c1824001803e)) (q (w 0x2005c4a9035e 0x2524000c003080e 0x363f680008007 0x924109854b00ed) (w 0x156427285650946 0x42ad81d708be 0x6629786691076 0xb6428982cd0415))))))) (q (q (q (q (q (q (w 0x17642b285510a9a 0x92433487e90cd6 0x139422f81d70032 0x20ec00085590ab6) (w 0x66001852f0cd2 0x1e4c14d82db05c5 0x156c2ac800d0ee2 0x19ac2d685d90032)) (q (w 0xc29786691076 0x47412d82708033 0xbf42518090803f 0x1a5c2a989c507ba) (w 0x13342b2803f032a 0xb6c3bd402989da 0x86c503831b0ece 0x156443783590202))) (q (q (w 0x19d441d87e90b02 0x1404014852d0cd2 0xa600080191292 0xae2b2824900e5) (w 0x4334883b0446 0x6600c80290a5a 0x28a014ca070611 0x23c01dc4050816)) (q (w 0x93c1928271080e 0x14e46f84d68083 0x9c402982930075 0x92410a824f064a) (w 0xa201dc5651292 0x14e41d87e9004e 0x1e1429685010cd2 0x3400c80010076)))) (q (q (q (w 0x92410a8040801b 0x1cc10280fc8077 0x133427684c70aca 0x36000800d0083) (w 0x14043f180530f05 0x400c800d0076 0x49a00cc161001b 0x3400c803b8082)) (q (w 0xcdc1e9400d8002 0x156427281c08033 0x14e29786691076 0x19ac2ec80fb0f29) (w 0x1fb400180530a5a 0xe3e0800d0002 0x1802006c0010082 0x10605a80ad00b2))) (q (q (w 0xc242ac821b12e5 0xac01387930ee2 0x19a433a883b0b02 0x1fb44a485010a56) (w 0xe0008003001a 0x4001803b02c2 0xb942e0833e8003 0x20fc1ae88dd0086)) (q (w 0x360ee86a88007 0xae129817b04fd 0x27e400d801504d9 0x19ac2ec883f12ca) (w 0x354172403b8a5e 0x156414484a5037a 0x20ec4db87e913fe 0x1daa029c52f0cd2))))) (q (q (q (q (w 0x16639d87511382 0xde3d1803711b9 0x2202dc4a910fd 0x17e1788271023a) (w 0x28c070822703a9 0x85425980c3005e 0x18621f8270805f 0x19610a822b00bd)) (q (w 0x12a41a6825f01dd 0x5c04e402f805e 0xcdc1a08361093a 0x1640498039158e) (w 0x1cec3b6876b0ea2 0x19ac42f883f0402 0x429586710c22 0x1d3c538891280d7))) (q (q (w 0x43e6406f8002 0x19ac42f87df00e7 0x25aa03cc7730a5e 0x95c0da82d9010e) (w 0x85c2da8349067a 0x2b3c02284a10dce 0xd6c052840d0ffa 0x1cec3b6875100d6)) (q (w 0x19ac42f86690ef2 0x16ac35086750b02 0x13b4175852f0ce6 0x22e4037406b8002) (w 0x14bc33585d905d6 0x106176804080df 0x1ae03c806f00d5 0x51c09786cb0251)))) (q (q (q (w 0x1ae000806b00df 0x20fc05a81e707e9 0x1d24297866b0bb2 0x14bc335885f0a82) (w 0x1f63b9807300f7 0x1fa41ca828b0045 0x241429783410cd2 0x1cec3b6876701a2)) (q (w 0x14b2011c06b00fa 0x1e2c3a780d10fd6 0x80a03ec0010f6a 0x1fe3a1873d159e) (w 0x20c2ec883f0081 0x1fc297866b10be 0x217c3f4808305e6 0x34297866b0cd2))) (q (q (w 0x36011806b00fa 0x4a40a087ff02b9 0x1ac0068147025e 0x18141a3400d8002) (w 0x14341e983ab0c32 0x1dcc175875100b2 0x19c441f86110126 0x1dac19b852b0cd6)) (q (w 0xfec28087790e76 0x8e000800d080e 0x43a7830b1501 0x1d92020c40700f6) (w 0x43a787a9000e 0x66c0da80f480d7 0xbac34481950796 0x2694392407b89da)))))) (q (q (q (q (q (w 0x14c4335807b00d6 0x8c203804105d6 0x29fc0694023801a 0x12740ce8835030e) (w 0x1641e983410c36 0xcdc39d86a90ea2 0xe342da40418ed6 0x1dac04980410946)) (q (w 0x1fa43b984ed12fe 0x19c4334883f0c22 0x1de43b3852f0cd6 0x4011800d0a02) (w 0x20fc20380368047 0xde006852f0cd6 0xfe44fe811b00c1 0x136c23a83cb0746))) (q (q (w 0x77c2a5883f12c6 0x14bc3b2866b0946 0xc2c3d480b5000e 0x44bf84ed0e9e) (w 0x4e1138012800f 0xdc01188bb000d 0x89c1544007801a 0x854344400d83b6)) (q (w 0x4003806e8047 0xde278866a800f 0x44c020c0770a4d 0x1b9c2da8349036a) (w 0x10202cc4ed0942 0xb2c1aa811311de 0x2ec4b54041856e 0x19542a1817505b2)))) (q (q (q (w 0x1dac310843f0082 0x43bc84ed00b2 0x80c0c3848e80c3 0x1d9c209876b066e) (w 0x1aa4278864d00c2 0x1db442f8ac70fd2 0x43bc883f008e 0xb142a140618ea2)) (q (w 0x6fc209876b066e 0x1934563804700c2 0x43bc885f107e 0x14ac33586690816) (w 0x1a030c079000e 0xc6400d406b8826 0x18441fa80b10096 0x19ac338864d107e))) (q (q (w 0x1ea4185852f00aa 0x18400380ed00d6 0x22ec03040078002 0x24b40224007800e) (w 0x12e29786691076 0x188c0c580470035 0x51c35d8a330496 0x40038047825e)) (q (w 0xde01b852a800f 0x1f1a02ac0070ee1 0x1c22a40618002 0x6a035c41300aa) (w 0x217c117809305e6 0x1e84295866b107e 0x1c02a806b00c2 0x45c32a82dc8037))))) (q (q (q (q (w 0x1ae235882c80ab 0x1e00d8007024d 0x24dc0f981931575 0x1daa00dc68900ee) (w 0x1db427284070006 0x6c3b382c70ab2 0x1da416c80d30ee6 0x22242a1835b136e)) (q (w 0x19a442f883b0fd2 0x1124221844b0cd6 0x1dd435486570a5a 0xe0008779000e) (w 0x21c40f7822d088d 0xcc3fe892d02aa 0x19ac41f86d10f6a 0x20ec4db8671083e))) (q (q (w 0xce000852d0cd2 0x1ea404d803b00d1 0x18443688033080e 0x19342ec89f90ce2) (w 0x1c3e8852d0cd6 0xc45d80030002 0x15ec51980608007 0xe00187710a5a)) (q (w 0x8a40de88790a09 0x40018046800f 0xa64ff80288007 0x1e6a019c2270995) (w 0x43b2403b8002 0x1a600084e2808f 0x1ea2037c0010f69 0x43e840798002)))) (q (q (q (w 0x1f6000874e80f7 0x1e2a03fc001028d 0x40b940818002 0x21600086d08107) (w 0xcc2043c001040d 0x40ad408d8002 0x246000830a811f 0xa1a000c0010745)) (q (w 0x5aa016c4e9005a 0x25600f80550562 0x266004834f0655 0x1204dc1ad15fd) (w 0x27a403740058622 0x27e490806e813b 0x22053c2150555 0x1432056c01f0562))) (q (q (w 0x2c61e786570732 0x8fc2a181ff0de5 0x2d606981bc8167 0x19a441d81bd0ab1) (w 0x1ae058806b01a6 0x1ac07c84fb0a89 0x19ac42f80b30072 0x19cc2d586710afa)) (q (w 0x29c148406b8a6a 0x29e10a824f054a 0x294058c9b70095 0x2de03b80ac8167) (w 0xf2205dc2650005 0x158418d40bd8462 0xb9c2ad85590362 0x112442f883b0b02)))))))) (q (q (q (q (q (q (q (w 0x19ac334867500ae 0x15e170852d0b96 0x1952061c6c10f26 0x30c03040c5849a) (w 0x31e37a82708187 0x972064c1590915 0x32e00181af0542 0x2542066c90900b1)) (q (w 0x217c06680cf91ae 0x336061852f0cd6 0xa1c10f89ff0611 0x1564334808f0fd2) (w 0x1404427852f12a2 0x2a24001408f819a 0xc150800a819b 0x20fc42e80568017))) (q (q (w 0x1e5a068c52f0cd6 0x2c202bc08f00ae 0x20ec444878f1086 0x195c2a181350cd2) (w 0x15c296866b10be 0x14b4335864d0dc6 0x103c0174057880e 0x23e0be849c805f)) (q (w 0x46c0b4848704e1 0x152c4fe822b01c2 0x85424984db0e66 0xd2058c4a309da) (w 0x19a441d855b08be 0x128c18980b10a5e 0x30c276805705d6 0xc16584ae806b)))) (q (q (q (w 0x2bd400984ae81ab 0x15c276821501aa 0x102009c0030186 0x30c276801300ae) (w 0x1314263895f011e 0x30c01a805709da 0x15ac39f408f8026 0xf0c04988dd12ea)) (q (w 0x494170878d0eaa 0x126a06ac00305b2 0x2fc0d982330a2e 0x44400484ed06aa) (w 0xb0c04540098caa 0x76c0f0834108be 0x241138819065e 0x5d4060814901fe))) (q (q (w 0x195412682b115ea 0x117c06340098006 0x240bd882d0dba 0xb6412684d10b5a) (w 0x19542a180d50626 0x30c42f8013011e 0x14b4335864d107e 0x260018057006a)) (q (w 0xa04131869b1031 0x9340ba80c10292 0x2409e80030a4a 0x23c32a854305b2) (w 0x14b4335885f0026 0x2602b80c3006a 0x562009c3370589 0x76c56c848b0816))))) (q (q (q (q (w 0x20c10a824f04e2 0x78c0014035887e 0x1e3c1ad80b28117 0xd442e80d10f2e) (w 0x1504334883b107e 0x15c296866b10be 0x13cc3c640098012 0x14b4335885f1112)) (q (w 0x26067800900ae 0x2ec3d180930025 0xd602c80728027 0xd4014c0290101) (w 0x14bc334883b0fd2 0xd600485010186 0x15e490840700dd 0x129201ac009006a))) (q (q (w 0x23e01c80f71356 0x26c0fa816313f9 0xa8427a8a031096 0xc404780470946) (w 0x1e41fd840b00fa 0xa0a047c00309ca 0xe416c807d0546 0x169c4d5831b0306)) (q (w 0x22c1848047046e 0x24b42ac80790186 0x1cc001800900de 0x1404047822f0156) (w 0x19cc2d586710afa 0x156c2ac86750b02 0x1e429686691076 0xa40618009006a)))) (q (q (q (w 0x19a43f4883b0a02 0xb0a014c0090a5a 0x1884184841d043a 0x15642ad8029004e) (w 0x19ac33485ad1076 0xec01a80790a5a 0x189a014c5010012 0x3ac19c88a3072e)) (q (w 0x21bc19081510452 0x11c2ad82431126 0x107c04280c30016 0x26dc33a85810ce2) (w 0x19ac334883b0076 0x24014807b0a5a 0xd40298080806b 0x24014807b010a))) (q (q (w 0xd40048056806b 0xc40d380e2806b 0x6bc4258089144a 0xcd2018c0030542) (w 0x11c121832102a2 0x7e4272806f0062 0x21404885590ab6 0x19ac2d6864d0076)) (q (w 0x19d42c086691076 0x1ec01a80790a5a 0xee06180090052 0x139403685c5067d) (w 0x2042ac89ff10de 0x20ec3f489b70076 0xd4061852d0cd2 0x26004802900f6)))))) (q (q (q (q (q (w 0x280a014c2550295 0x94425181af10d2 0x8c433f40358006 0xa4138403b89ee) (w 0x208426782de80a7 0x50a02bc1f3073a 0x15a044c003031e 0x212a02bc00300aa)) (q (w 0xab425189590142 0x93c18f408f8006 0x2b411085368137 0xa94007c077001e) (w 0x94c49c805500ae 0xfbc00a40a18006 0x254409a82c50982 0x150400ac0bb0892))) (q (q (w 0x14ac335864d10be 0x104c00480a1037e 0x2cc05080728167 0x2ce01b80a18012) (w 0x362047c08f00c1 0x24842ac886f0086 0x1fa4013808f0102 0x216429586691076)) (q (w 0x28405984130122 0x252047c0ed0012 0x3a04ac05700ee 0xc129805500ae) (w 0x1d7c4d584ea801f 0x196401e855910de 0xd6c0b2804f0b12 0x4d4224883b01da)))) (q (q (q (w 0x2421f800f12a2 0x19c42be885f0a02 0x19ac41f885d0cd2 0x23743d1404f8a5e) (w 0x13040c182830156 0x2542a1800305b2 0x19340048657087e 0x14ac335883f10be)) (q (w 0x15e00182a30826 0x2560da838705d1 0x237202bc03700ad 0x4402787850086) (w 0x1fa441f80ed06b6 0x112409a86e30cd2 0x10fc007885f0a86 0x14b4335864d0012))) (q (q (w 0x19ac42f85410176 0x23c02b80370a5a 0x10fc00780728023 0x272021c6210012) (w 0x1e441d80430816 0x4429686690826 0x10e15180028023 0xa027c2a10005)) (q (w 0xbdc0014057831e 0x2861298002811f 0x632059c27d0005 0x21b400140bf8176) (w 0x30e41080028183 0xa063c70d0005 0x280c00140cf9316 0x356425800281a3))))) (q (q (q (q (w 0xa06bc1e90005 0xe1400140d985aa 0x386214800281bb 0xa071c54f0005) (w 0x46400140e591b6 0x3a60c2800281cf 0xa05dc0bb0589 0xc4406b40038056)) (q (w 0x2ae05580e28057 0x11206bc0110f85 0x20ec49689b705de 0x19ac41f8a090cd2) (w 0x1eb4022c9510a56 0x35e06b810b0816 0x4d40098089016d 0x20fc42f8541087e))) (q (q (w 0x14ac33589510c9a 0x6fc20980d1061e 0xc5a009c0d70012 0x19a4234883b0fd2) (w 0x1e1c3d8852b105a 0x35e009840b0022 0x8642ac85c10059 0x19a42bd883b0fd2)) (q (w 0x102c35c877f0a66 0x1160858044805b 0x4c0df80d7005a 0x24b411b80708027) (w 0x20ec2c0804b038e 0x19a433a844b05de 0x14ac32b8acf12a2 0x3b43b086c90f62)))) (q (q (q (w 0xb6009840b0022 0x228c4db806300b9 0x107c41d858111fe 0x19d4224844b10be) (w 0x90c33586710cd2 0x1ae410487590cae 0xb400980450816 0x8c0044013806e)) (q (w 0xb600980608047 0xac446809901b5 0x284044802d035e 0x1132015c0430012) (w 0xf431088dd0266 0x90c4518a0f1262 0x170c31e802b008e 0x24b410781cb0b12))) (q (q (w 0x15f441d8073136e 0x19a43fe883f083e 0x1bc043866b0ce2 0x4403d80ed0046) (w 0x182011c013050a 0x37c0748005012a 0x2402180a1018e 0x4c011809f0026)) (q (w 0x237404780aa800b 0x20fc02d8079014e 0x1cc030855909ca 0x14b433586691076) (w 0x82011c0090026 0x21bc011806f125a 0x20ec040807b136e 0x1429686690fd2))))))) (q (q (q (q (q (q (w 0x860df80110026 0x13942e28407067d 0x11942ac806d00c2 0x20403d8027136e) (w 0x14b433487e91076 0x840098011000a 0x19a441d8021013a 0xda2002c0130a5a)) (q (w 0x26dc2ad83210a72 0x90c07683fb00ea 0x86009801100f6 0x8403789b7055d) (w 0x90c04688a3075e 0x20ec2c08005008e 0x19a433a857b083e 0x1ec076852d0ce2))) (q (q (w 0x32002c0130022 0x1940f8824f01ce 0x28410a8541087e 0x14b4335885f0012) (w 0x14b4335885f1212 0xc3c0d587f88023 0x3422f80ad1202 0x22403b804f087e)) (q (w 0x200c3c140138012 0x1eb432b84430026 0x14ac33487e90e8e 0x4e3e080050022) (w 0xa9404781eb01b1 0x24007c055001e 0x1440064021806e 0x10fc05480650136)))) (q (q (q (w 0x93c04781eb0cae 0x240508215014e 0x142403582d68047 0x19c420f87c30eba) (w 0x1b0442f86691076 0x1d1c3d6852b0cd6 0x840098023000a 0x2ba2009c7c1006e)) (q (w 0x19a43f48785000a 0x101c06580238a56 0x6fc00a80210026 0x19ac42f85410c9a) (w 0x1e8a015c0210a56 0x143a4875f0032 0x184428084070033 0xbbc069861b0ce2))) (q (q (w 0x254422481350056 0x1934371885f0a82 0xb6010852b0cd6 0x156419080f11355) (w 0x1ebc02587fd046e 0x20ec00287490ebe 0x254417780d30c0e 0x19a4338857d06ba)) (q (w 0x193437186750b02 0x217c2a08449026a 0xac4a8852b0cd6 0x186c00c802d0042) (w 0xac22482ef01a6 0x1b8c33886110a02 0x217c2a081350c9a 0x844a8852b0cd6))))) (q (q (q (q (w 0x193420380148033 0x14ac335885f0a82 0x4f2008c1bf0022 0x2b7a00ac0050016) (w 0x8605080570352 0x132a015c2a50019 0x2b40f88ab704d6 0x34016c94d039e)) (q (w 0x25442a082d9087e 0x19ac42f80a100ee 0x2400980210a56 0x54011403d806e) (w 0x46009803d0022 0x4c4a882d90035 0x33c03440158012 0x76c37a803f0442))) (q (q (w 0x24002827100be 0x10fc00480a1005a 0x1dc08480b28037 0x25442a082d90036) (w 0x24050801502f6 0x14ac335885f0032 0xdc00880050026 0x6e04180c8802b)) (q (w 0x93c04d8ad904e2 0x10fc0028215080e 0x28455b80528047 0xdcc09b838e805b) (w 0x6c56c839b0772 0xc3c14f403783b6 0x9e401b8029036e 0x14050801f005a)))) (q (q (q (w 0xc1a00fc009087e 0xef40bf402d8142 0x99c122801b1576 0x1dc0da802d04f2) (w 0x2421f8005003e 0x4400480030046 0x150400c854305b2 0x14ac335885f002a)) (q (w 0x150422180050026 0xe295866b10be 0x20fc04280af0001 0x1403e852b0cd6) (w 0x281c04040018006 0x9c3f482eb0612 0x14c433485011076 0xc004800f00c2))) (q (q (w 0x127401280d28023 0x266c1e983410c36 0x24453f8011008e 0x1bc276897f00f2) (w 0x3c4b289eb00c2 0x19a404280090a02 0x18442be866b107e 0x1403e85310ce2)) (q (w 0x9bc06c40118006 0xa9404781eb0cfe 0x1dc272845f001a 0x2401085590ab6) (w 0xec0fb84228027 0x29c090808f03d6 0xc8a00ac0a1080e 0x7200cc16f1412)))))) (q (q (q (q (q (w 0x228c507844d0c42 0x24b40fd86390032 0x90c00a806f0ffa 0x20fc0428013008e) (w 0x1ec4db86750b02 0x19a441d801100c2 0x14c43358671083e 0x24001800500fa)) (q (w 0xd74193801c8013 0x25940fd82290002 0x26dc004802708ca 0x20fc042801100f6) (w 0x20ec338841f0cd6 0x1403e85310cd2 0x600180730006 0x30416781171595))) (q (q (w 0x1fa001c0c30142 0x409340058002 0x2402780348013 0x9c406284c68023) (w 0x101424e80a302fa 0x242768215049e 0x17b410e82bc8027 0x54c33d84690202)) (q (w 0x167c44488d5112a 0x140400780b905c2 0x5600080050282 0x5400cc00102c1) (w 0x85406640158816 0x3c18980b08037 0x400d81610012 0xd440708526803b)))) (q (q (q (w 0x58400482150026 0x400a801b003a 0x2427680408027 0x188c04980168037) (w 0x22240f281250d02 0xe41b0801b0caa 0x2e40a281c305c2 0x504004800f00b2)) (q (w 0x4a4009801102e2 0x5840008005002a 0x19f440140118002 0x3c0b04017800a) (w 0x440ae80170172 0x4c0a080150252 0x70c1f8400f8002 0x150434084070c46))) (q (q (w 0x14000800f0886 0x4e1ec81408023 0x4002800f0022 0x3c000814c801f) (w 0x1a3c49680968023 0x44002810b0d02 0x179c4018048802b 0x2e44448681002f)) (q (w 0x2c017814102ba 0x6e00280010012 0xd6c448892d0169 0x44340868f014a) (w 0x57400b80050216 0x4005802f0282 0x240c02440178012 0x1a3c006862f08be))))) (q (q (q (q (w 0x5c44b8559087e 0x50400d802100ee 0x4005815d005e 0x22a005c0050012) (w 0x3440b181cf0062 0x36004800b01aa 0xffc146846b00cd 0x542f3862f057e)) (q (w 0x427384e9037e 0x2ec2a140158022 0x1a3c346864f10be 0x225c2ac84490896) (w 0xda200bc005037e 0x5446a859f02a6 0x70c00b84e909ce 0x2c05c800d02ba))) (q (q (w 0x2e0088001000a 0x2c010807701c9 0xec15a400b8012 0x101c0a0400d8012) (w 0x242433d883b13d2 0x5600280010016 0xb9405f804d02f1 0x1c1fb85bb0bde)) (q (w 0x540a281c312ea 0x20ec2d189b7004e 0x19ec3278623083e 0x110c48486810d06) (w 0x42c00281bf0016 0x5c2003c0010022 0x405c80070df6 0x2da005c011000a)))) (q (q (q (w 0x28426e86a303e2 0xa7200ac0030472 0x13940e7865d05b2 0x90c0018239002a) (w 0x44002800702e2 0x2f2001c0010012 0xa41a584f707ae 0x4004830f0376)) (q (w 0x8840288068802b 0x2adc01984cb023e 0x3c050803f03e2 0x3e00484f90012) (w 0x7cc0bd80dd0055 0x57c209869b03d6 0x4e416c800f0052 0x1c0b88003002a))) (q (q (w 0x44002800b0142 0x400280130002 0x20740064013880e 0x2600484f70462) (w 0xa402f81f300ed 0x4e416c800f02be 0x1f6421f80090376 0x28400381710006)) (w 0x1400981450016 0x51428780010022 0x6400080050026 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h32 h41 h42 h44 h48 h49 h50 h52 h54 h58 h59 h61 h63 h64 h108 h112 h114 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := posOk (f:=f) (i:=49) ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mpr h49)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u106 := (R u42 Z2117 42)
  have u113 := (R u49 Z2488 49)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R u57 (R u49 Z2927 49) 57)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u51 := (R u57 (R u50 (R u49 Z2490 49) 50) 57)
  have u53 := (R u57 (R u50 (R u49 Z2493 49) 50) 57)
  have u33 := (R u57 (R u50 (R u49 Z2496 49) 50) 57)
  have u17 := (R u57 (R u50 (R u49 Z2497 49) 50) 57)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u70 Z1086 70),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3619⟩,⟨(R u71 (R Z314 u69 69) 71),(R Z1320 u122 122),(R u112 (R u108 Z2467 108) 112),Z3876⟩,⟨Z587,Z1525,Z2859,Z3973⟩,⟨(R Z840 u113 113),Z1884,Z3339,Z4068⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u71 Z1142 71),(R (R Z2299 u41 41) u61 61),Z3708⟩,⟨(R u65 Z403 65),Z1403,Z2679,Z3903⟩,⟨(R Z627 u69 69),(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),Z2910,Z3997⟩,⟨(R (R Z921 u17 17) u51 51),(R u70 Z1947 70),Z3390,(R Z4107 u51 51)⟩⟩,⟨⟨Z187,(R u32 Z1178 32),(R u42 Z2334 42),Z3750⟩,⟨Z459,(R (R Z1452 u31 31) u61 61),Z2736,(R Z3927 u51 51)⟩,⟨(R u70 Z673 70),Z1746,(R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64),Z4020⟩,⟨Z952,(R u71 Z2000 71),Z3500,(R (R Z4153 u51 51) u53 53)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z1261 121),(R u63 Z2394 63),Z3829⟩,⟨Z513,(R u32 Z1485 32),(R Z2804 u114 114),Z3948⟩,⟨(R u71 Z727 71),Z1803,Z3301,Z4044⟩,⟨Z1004,Z2060,Z3570,Z1004⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u70 Z1095 70),(R u112 (R u108 Z2255 108) 112),Z3645⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R (R (R Z1345 u25 25) u28 28) u31 31) u59 59),(R u112 (R u108 Z2479 108) 112),Z3880⟩,⟨(R Z601 u5 5),(R Z1530 u96 96),(R (R Z2884 u52 52) u64 64),Z3980⟩,⟨(R u50 Z860 50),Z1892,Z3353,Z4074⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1150 71),Z2309,Z3715⟩,⟨Z417,Z1410,Z2683,Z3907⟩,⟨(R u6 Z638 6),(R u65 Z1679 65),Z3052,(R Z4005 u53 53)⟩,⟨Z928,Z1952,Z3434,Z4111⟩⟩,⟨⟨(R u6 Z257 6),Z1196,(R u42 Z2346 42),Z3763⟩,⟨Z477,Z1462,(R (R Z2751 u113 113) u125 125),Z3931⟩,⟨Z682,Z1775,Z3199,(R Z4027 u53 53)⟩,⟨(R (R Z975 u28 28) u52 52),Z2005,Z3510,(R Z4158 u53 53)⟩⟩,⟨⟨(R u7 Z295 7),(R (R (R Z1291 u25 25) u28 28) u58 58),(R u63 Z2399 63),Z3858⟩,⟨Z522,(R u32 Z1492 32),(R u63 Z2815 63),Z3955⟩,⟨Z735,(R (R Z1824 u44 44) u52 52),(R (R Z3312 u96 96) u127 127),Z4049⟩,⟨Z1037,(R u121 Z2107 121),Z3577,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u70 Z1102 70),(R u112 (R u108 Z2266 108) 112),Z3656⟩,⟨(R u71 (R u70 Z344 70) 71),Z1356,Z2627,Z3884⟩,⟨Z610,Z1572,Z2891,Z3984⟩,⟨Z876,Z1905,Z3375,Z4081⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1156 71),Z2317,Z3721⟩,⟨(R u42 Z431 42),Z1417,Z2693,Z3911⟩,⟨(R u6 Z650 6),Z1693,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4009⟩,⟨Z935,(R u7 Z1973 7),Z3446,Z4128⟩⟩,⟨⟨(R u70 Z271 70),(R u121 Z1246 121),(R u112 Z2358 112),Z3780⟩,⟨Z484,(R Z1477 u125 125),Z2783,Z3935⟩,⟨(R u7 Z695 7),Z1786,(R (R Z3207 u122 122) u125 125),Z4032⟩,⟨Z982,(R Z2033 u48 48),Z3524,Z4163⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1295 u28 28) u58 58),(R u112 Z2410 112),Z3862⟩,⟨Z532,(R u32 Z1497 32),Z2836,Z3961⟩,⟨(R Z761 u48 48),(R u108 Z1839 108),Z3320,(R Z4057 u51 51)⟩,⟨Z1045,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3593,Z1045⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u7 Z1116 7),(R u108 (R Z2273 u106 106) 108),Z3689⟩,⟨(R u1 Z379 1),(R Z1371 u123 123),(R (R Z2644 u113 113) u123 123),Z3898⟩,⟨Z618,(R (R Z1585 u96 96) u127 127),Z2906,Z3988⟩,⟨(R Z896 u114 114),(R u6 Z1923 6),Z3384,Z4087⟩⟩,⟨⟨Z161,Z1170,(R Z2326 u125 125),Z3742⟩,⟨Z442,(R Z1427 u96 96),(R Z2697 u114 114),Z3919⟩,⟨(R u70 Z664 70),(R u50 (R u42 Z1710 42) 50),(R u108 Z3097 108),Z4015⟩,⟨Z945,(R u71 Z1988 71),Z3472,(R Z4135 u53 53)⟩⟩,⟨⟨(R u70 Z275 70),(R u121 Z1255 121),(R u112 Z2369 112),Z3825⟩,⟨Z496,Z1481,Z2794,Z3944⟩,⟨(R u71 Z714 71),Z1797,(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),Z4038⟩,⟨Z1000,(R u112 Z2045 112),Z3564,Z1000⟩⟩,⟨⟨(R u71 Z310 71),Z1316,Z2419,Z3868⟩,⟨(R (R Z553 u28 28) u44 44),Z1513,Z2845,(R Z3969 u53 53)⟩,⟨(R u65 Z821 65),(R (R (R Z1875 u5 5) u33 33) u53 53),Z3331,Z4061⟩,⟨(R u6 Z1063 6),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3615,(R u6 Z1063 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u70 Z1089 70),(R u108 Z2198 108),Z3620⟩,⟨Z315,(R Z1321 u122 122),(R u112 (R u108 Z2472 108) 112),Z3877⟩,⟨Z590,Z1526,Z2869,Z3974⟩,⟨Z845,Z1886,Z3341,(R Z4071 u51 51)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u71 Z1144 71),(R (R Z2301 u41 41) u61 61),Z3710⟩,⟨(R u65 Z405 65),Z1404,Z2680,Z3904⟩,⟨(R Z628 u69 69),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2911,Z3998⟩,⟨(R (R Z924 u17 17) u51 51),(R u70 Z1949 70),Z3408,(R Z4108 u53 53)⟩⟩,⟨⟨Z189,(R u32 Z1181 32),(R u42 Z2335 42),Z3754⟩,⟨(R Z469 u106 106),(R (R (R Z1454 u25 25) u31 31) u61 61),Z2742,(R Z3928 u51 51)⟩,⟨(R u70 Z676 70),Z1751,(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64),Z4022⟩,⟨Z963,(R u71 Z2002 71),Z3501,(R Z4154 u51 51)⟩⟩,⟨⟨(R u7 Z285 7),Z1263,Z2395,Z3830⟩,⟨Z516,Z1487,(R Z2805 u114 114),Z3950⟩,⟨(R u71 Z729 71),Z1812,(R u112 Z3302 112),Z4045⟩,⟨(R (R (R Z1027 u5 5) u17 17) u53 53),(R u121 Z2102 121),Z3572,(R (R (R Z1027 u5 5) u17 17) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u70 Z1097 70),(R u112 (R u108 Z2256 108) 112),Z3652⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z1347 u28 28) u31 31) u59 59),(R u112 Z2485 112),Z3881⟩,⟨(R Z602 u5 5),(R Z1531 u96 96),(R (R (R Z2885 u52 52) u54 54) u64 64),Z3981⟩,⟨(R u50 Z863 50),Z1895,Z3357,Z4075⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1152 71),Z2311,Z3716⟩,⟨Z421,Z1411,Z2690,Z3908⟩,⟨(R u6 Z644 6),(R u65 Z1681 65),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4006 u53 53)⟩,⟨Z929,(R u7 Z1965 7),Z3437,Z4123⟩⟩,⟨⟨(R u6 Z260 6),Z1202,(R u42 Z2348 42),Z3775⟩,⟨Z478,Z1468,(R (R Z2752 u113 113) u125 125),Z3932⟩,⟨Z686,Z1778,Z3204,Z4028⟩,⟨(R (R Z976 u28 28) u52 52),Z2011,Z3512,(R Z4159 u53 53)⟩⟩,⟨⟨(R u7 Z297 7),(R (R (R Z1292 u25 25) u28 28) u58 58),(R u63 Z2401 63),Z3859⟩,⟨Z524,(R u32 Z1493 32),(R (R Z2829 u51 51) u53 53),Z3956⟩,⟨Z739,(R (R Z1825 u44 44) u52 52),Z3317,Z4051⟩,⟨Z1039,(R u121 Z2109 121),Z3578,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u70 Z1103 70),(R u112 (R u108 Z2267 108) 112),Z3658⟩,⟨(R u71 (R u70 Z345 70) 71),Z1360,(R (R Z2641 u113 113) u123 123),Z3885⟩,⟨Z612,(R (R Z1582 u96 96) u127 127),Z2896,Z3985⟩,⟨Z882,(R u6 Z1914 6),Z3376,(R Z4084 u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1158,Z2320,Z3722⟩,⟨(R u42 Z434 42),Z1421,(R Z2694 u114 114),Z3912⟩,⟨(R u6 Z651 6),(R u42 Z1704 42),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4010⟩,⟨Z937,(R u7 Z1976 7),Z3467,Z4129⟩⟩,⟨⟨(R u70 Z272 70),(R u121 Z1249 121),(R u112 Z2359 112),Z3782⟩,⟨Z487,(R Z1478 u125 125),Z2787,Z3936⟩,⟨(R u7 Z701 7),Z1789,(R Z3208 u125 125),Z4033⟩,⟨Z986,(R Z2035 u48 48),Z3546,Z4165⟩⟩,⟨⟨(R u71 Z303 71),Z1297,(R u112 Z2412 112),Z3863⟩,⟨(R (R Z550 u28 28) u44 44),Z1499,Z2838,Z3962⟩,⟨(R u112 Z769 112),(R u108 Z1842 108),Z3321,(R Z4058 u53 53)⟩,⟨Z1048,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3596,Z1048⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u7 Z1120 7),Z2276,Z3690⟩,⟨(R (R Z391 u25 25) u41 41),(R Z1372 u123 123),(R Z2645 u123 123),Z3900⟩,⟨Z619,(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),Z2907,Z3991⟩,⟨(R Z897 u114 114),(R u70 Z1935 70),Z3385,Z4088⟩⟩,⟨⟨Z162,(R u32 Z1172 32),(R Z2327 u125 125),Z3743⟩,⟨Z448,Z1428,(R Z2699 u114 114),Z3920⟩,⟨(R u70 Z667 70),Z1720,(R u108 Z3098 108),Z4016⟩,⟨Z947,(R u71 Z1991 71),Z3489,Z4136⟩⟩,⟨⟨(R u70 Z277 70),(R u121 Z1257 121),(R u112 Z2371 112),Z3826⟩,⟨Z503,(R u32 Z1482 32),(R Z2800 u114 114),Z3945⟩,⟨(R u71 Z720 71),Z1798,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),Z4039⟩,⟨Z1001,(R u112 Z2048 112),Z3566,Z1001⟩⟩,⟨⟨(R u71 Z311 71),(R Z1317 u122 122),Z2421,Z3873⟩,⟨(R u108 Z569 108),Z1514,(R Z2856 u127 127),(R Z3970 u53 53)⟩,⟨(R u65 Z824 65),Z1880,Z3333,Z4063⟩,⟨(R u6 Z1065 6),Z2170,Z3616,(R u6 Z1065 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u70 Z1091 70),(R Z2222 u123 123),Z3642⟩,⟨(R u7 (R u6 Z316 6) 7),Z1322,(R u112 (R u108 Z2473 108) 112),Z3878⟩,⟨Z596,(R Z1528 u96 96),(R (R (R Z2880 u52 52) u54 54) u64 64),Z3976⟩,⟨Z856,Z1889,Z3351,(R Z4072 u53 53)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u71 Z1146 71),(R (R Z2302 u41 41) u61 61),Z3712⟩,⟨(R u65 Z409 65),Z1405,Z2681,Z3905⟩,⟨Z633,(R u65 Z1670 65),(R u121 Z2944 121),(R Z4003 u51 51)⟩,⟨Z925,(R u70 Z1950 70),Z3415,Z4109⟩⟩,⟨⟨(R u6 Z255 6),Z1186,(R u42 Z2336 42),Z3756⟩,⟨(R Z473 u106 106),Z1457,(R (R Z2747 u113 113) u125 125),(R Z3929 u53 53)⟩,⟨(R u70 Z677 70),(R (R Z1769 u33 33) u51 51),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4023⟩,⟨(R (R Z973 u28 28) u52 52),(R u71 Z2003 71),Z3505,(R Z4155 u51 51)⟩⟩,⟨⟨(R u7 Z286 7),Z1269,(R u63 Z2396 63),Z3831⟩,⟨Z519,Z1488,Z2806,Z3951⟩,⟨(R u71 Z730 71),(R (R Z1820 u44 44) u52 52),(R u112 Z3304 112),Z4046⟩,⟨Z1032,(R u121 Z2104 121),Z3574,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u70 Z1099 70),(R u108 Z2257 108),Z3653⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z1348 u25 25) u31 31) u59 59),(R u50 (R u49 Z2551 49) 50),Z3882⟩,⟨(R Z604 u5 5),(R Z1533 u96 96),Z2886,Z3982⟩,⟨(R Z866 u17 17),(R Z1900 u69 69),Z3372,Z4078⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1153 71),Z2313,Z3718⟩,⟨Z424,Z1415,Z2691,Z3909⟩,⟨(R u6 Z647 6),(R u65 Z1684 65),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4007⟩,⟨Z931,(R u7 Z1967 7),Z3439,(R Z4126 u51 51)⟩⟩,⟨⟨(R u6 Z263 6),(R Z1210 u96 96),(R Z2353 u48 48),Z3776⟩,⟨Z480,Z1471,Z2781,Z3933⟩,⟨(R u7 Z688 7),Z1780,(R (R Z3205 u122 122) u125 125),Z4029⟩,⟨(R (R Z977 u28 28) u52 52),Z2017,Z3514,(R Z4160 u53 53)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z1293 u25 25) u28 28) u58 58),(R Z2404 u48 48),Z3860⟩,⟨Z527,(R u32 Z1494 32),Z2833,Z3959⟩,⟨(R u32 Z745 32),(R u108 Z1830 108),Z3318,Z4053⟩,⟨Z1041,(R Z2112 u106 106),Z3589,Z1041⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1105,(R u112 (R u108 Z2268 108) 112),Z3663⟩,⟨(R u1 Z370 1),Z1365,(R (R Z2642 u113 113) u123 123),Z3886⟩,⟨Z613,(R (R Z1583 u96 96) u127 127),Z2897,Z3986⟩,⟨(R Z894 u114 114),(R u6 Z1918 6),Z3380,(R Z4085 u53 53)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1163,(R Z2323 u125 125),Z3733⟩,⟨(R u42 Z437 42),(R Z1422 u96 96),(R Z2695 u114 114),Z3915⟩,⟨(R u6 Z653 6),(R u50 Z1705 50),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4011⟩,⟨Z939,(R u7 Z1977 7),Z3469,Z4130⟩⟩,⟨⟨(R u70 Z273 70),(R u121 Z1251 121),Z2363,Z3823⟩,⟨Z490,(R Z1479 u125 125),Z2788,Z3940⟩,⟨(R u7 Z704 7),Z1794,(R (R Z3209 u122 122) u125 125),Z4034⟩,⟨Z988,(R u112 Z2039 112),Z3547,Z988⟩⟩,⟨⟨(R u71 Z308 71),Z1307,(R u112 Z2413 112),Z3864⟩,⟨(R (R Z551 u28 28) u44 44),Z1500,Z2839,(R Z3967 u51 51)⟩,⟨(R u112 Z778 112),Z1848,Z3325,Z4059⟩,⟨(R Z1051 u69 69),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3613,(R Z1051 u69 69)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u7 Z1126 7),Z2280,Z3696⟩,⟨(R u65 Z396 65),(R Z1373 u123 123),(R (R Z2646 u113 113) u123 123),Z3901⟩,⟨Z622,(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),Z2908,Z3992⟩,⟨Z898,(R u70 Z1940 70),Z3386,Z4103⟩⟩,⟨⟨Z163,(R u32 Z1174 32),(R Z2328 u125 125),Z3746⟩,⟨Z450,(R (R (R Z1450 u25 25) u31 31) u61 61),Z2729,Z3921⟩,⟨(R u70 Z668 70),(R (R Z1743 u106 106) u114 114),(R (R Z3100 u122 122) u123 123),Z4017⟩,⟨Z950,(R u71 Z1994 71),Z3491,Z4137⟩⟩,⟨⟨(R u70 Z278 70),(R u121 Z1258 121),(R Z2380 u106 106),Z3827⟩,⟨Z506,(R u32 Z1483 32),(R Z2801 u114 114),Z3946⟩,⟨(R u71 Z723 71),Z1799,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),(R Z4042 u51 51)⟩,⟨Z1002,(R u112 Z2051 112),Z3568,Z1002⟩⟩,⟨⟨(R u71 Z312 71),(R Z1318 u122 122),(R Z2434 u127 127),Z3874⟩,⟨Z574,Z1516,(R Z2857 u127 127),Z3971⟩,⟨(R u65 Z830 65),Z1881,Z3335,Z4065⟩,⟨(R u6 Z1069 6),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3617,(R u6 Z1069 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u70 Z1093 70),(R u112 (R u108 Z2254 108) 112),Z3644⟩,⟨(R u7 (R u6 Z317 6) 7),(R (R (R (R Z1344 u25 25) u28 28) u31 31) u59 59),(R u112 (R u108 Z2474 108) 112),Z3879⟩,⟨Z599,(R Z1529 u96 96),(R (R (R Z2881 u52 52) u54 54) u64 64),Z3979⟩,⟨(R u50 Z858 50),Z1890,Z3352,Z4073⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u71 Z1148 71),Z2307,Z3713⟩,⟨(R u65 Z411 65),Z1409,Z2682,Z3906⟩,⟨(R u6 Z635 6),(R u65 Z1673 65),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R Z4004 u51 51)⟩,⟨Z926,(R u70 Z1951 70),Z3425,Z4110⟩⟩,⟨⟨(R u6 Z256 6),Z1193,Z2339,Z3757⟩,⟨Z474,Z1460,(R (R Z2748 u113 113) u125 125),(R Z3930 u53 53)⟩,⟨(R u70 Z679 70),(R (R Z1772 u33 33) u51 51),Z3198,(R Z4026 u51 51)⟩,⟨(R Z974 u52 52),(R u71 Z2004 71),Z3509,(R Z4156 u51 51)⟩⟩,⟨⟨(R u7 Z287 7),Z1286,(R u63 Z2398 63),Z3854⟩,⟨Z521,Z1490,(R u63 Z2814 63),Z3952⟩,⟨(R u71 Z732 71),(R (R Z1823 u44 44) u52 52),(R u112 Z3307 112),Z4048⟩,⟨Z1035,(R u121 Z2106 121),Z3575,Z1035⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u70 Z1100 70),(R u108 Z2258 108),Z3654⟩,⟨(R u71 (R u70 Z343 70) 71),Z1354,(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3883⟩,⟨Z609,Z1571,Z2888,Z3983⟩,⟨Z873,(R Z1901 u69 69),Z3373,Z4080⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1155 71),Z2315,Z3719⟩,⟨(R u42 Z425 42),Z1416,Z2692,Z3910⟩,⟨(R u6 Z648 6),(R Z1687 u113 113),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4008⟩,⟨Z933,(R u7 Z1968 7),Z3443,(R Z4127 u53 53)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1213 u96 96),(R u112 Z2357 112),Z3778⟩,⟨Z481,(R Z1476 u125 125),Z2782,Z3934⟩,⟨(R u7 Z691 7),Z1784,(R (R Z3206 u122 122) u125 125),Z4030⟩,⟨Z981,Z2023,Z3519,Z4162⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1294 u25 25) u58 58),(R u112 Z2409 112),Z3861⟩,⟨Z528,(R u32 Z1496 32),Z2835,Z3960⟩,⟨(R u32 Z751 32),(R u108 Z1833 108),Z3319,Z4054⟩,⟨Z1043,(R u42 Z2135 42),Z3591,Z1043⟩⟩⟩,⟨⟨⟨Z35,Z1110,(R u108 Z2269 108),Z3670⟩,⟨(R u1 Z373 1),(R Z1370 u123 123),(R Z2643 u113 113),Z3897⟩,⟨Z616,(R (R Z1584 u96 96) u127 127),Z2898,Z3987⟩,⟨(R Z895 u114 114),(R u6 Z1920 6),Z3382,Z4086⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u32 Z1168 32),(R Z2325 u125 125),Z3735⟩,⟨(R u42 Z440 42),(R Z1426 u96 96),(R Z2696 u114 114),Z3916⟩,⟨(R u70 Z661 70),(R u50 (R u42 Z1707 42) 50),(R u108 Z3095 108),Z4012⟩,⟨Z942,(R u7 Z1978 7),Z3470,(R Z4134 u51 51)⟩⟩,⟨⟨(R u70 Z274 70),(R u121 Z1252 121),Z2365,Z3824⟩,⟨Z493,(R Z1480 u125 125),Z2793,Z3942⟩,⟨(R Z709 u31 31),Z1795,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4036⟩,⟨Z998,(R u112 Z2042 112),Z3563,Z998⟩⟩,⟨⟨(R u71 Z309 71),Z1312,(R u112 Z2415 112),Z3866⟩,⟨(R (R Z552 u28 28) u44 44),Z1512,Z2844,(R Z3968 u51 51)⟩,⟨(R Z786 u96 96),Z1852,Z3328,Z4060⟩,⟨(R Z1053 u69 69),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3614,(R Z1053 u69 69)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u7 Z1129 7),(R (R Z2297 u41 41) u61 61),Z3707⟩,⟨(R u65 Z399 65),(R Z1374 u123 123),Z2678,Z3902⟩,⟨Z625,(R (R u32 (R Z1611 u31 31) 32) u64 64),Z2909,Z3996⟩,⟨Z903,(R u70 Z1941 70),Z3388,Z4104⟩⟩,⟨⟨Z164,Z1176,Z2329,Z3749⟩,⟨Z453,(R (R (R Z1451 u25 25) u31 31) u61 61),Z2730,Z3922⟩,⟨(R u70 Z670 70),(R (R Z1745 u106 106) u114 114),Z3158,Z4018⟩,⟨Z951,(R u71 Z1997 71),Z3498,Z4138⟩⟩,⟨⟨(R u70 Z279 70),(R u121 Z1260 121),Z2382,Z3828⟩,⟨Z510,(R u32 Z1484 32),(R Z2802 u114 114),Z3947⟩,⟨(R u71 Z726 71),Z1800,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R Z4043 u53 53)⟩,⟨Z1003,(R u112 Z2054 112),Z3569,Z1003⟩⟩,⟨⟨(R u71 Z313 71),(R Z1319 u122 122),(R u112 (R u108 Z2466 108) 112),Z3875⟩,⟨Z580,Z1517,(R Z2858 u127 127),Z3972⟩,⟨(R u65 Z832 65),Z1883,Z3337,Z4067⟩,⟨(R u6 Z1074 6),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3618,(R u6 Z1074 6)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
