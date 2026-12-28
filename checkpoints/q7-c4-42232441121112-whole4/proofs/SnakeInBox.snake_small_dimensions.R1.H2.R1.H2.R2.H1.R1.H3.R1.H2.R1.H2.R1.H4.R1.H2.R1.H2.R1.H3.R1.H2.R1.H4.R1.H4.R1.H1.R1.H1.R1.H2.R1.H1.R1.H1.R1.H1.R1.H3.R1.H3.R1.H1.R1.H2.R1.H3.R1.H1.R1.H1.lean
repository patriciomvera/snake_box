import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2474167 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (lf 100616656707747) (lf 6644359235) (lf 132507057873101)) (node (node (lf 1695889) (lf 1736711) (lf 1695889) (lf 1695889)) (lf 15906250925) (lf 15906513101) (lf 25233924152)) (node (node (lf 711652314142883974) (lf 136351522422836) (lf 711652314142883974) (lf 711652314142883974)) (lf 11363464596172608782372) (lf 990910679573102740) (lf 3195157)) (node (lf 6375596059) (lf 33539064504365) (lf 139652943790286) (lf 3195205))) (node (node (node (lf 1122437) (lf 3506559) (lf 1122437) (lf 1122437)) (lf 10920688686960707141640) (lf 113263121064070) (lf 13503584176538449985582)) (node (node (lf 1712273) (lf 12080021521) (lf 1712273) (lf 1712273)) (lf 12819243183) (lf 14027448523) (lf 210015244632126)) (node (node (lf 119307280507029) (lf 139650460008506) (lf 119307280507029) (lf 119307280507029)) (lf 11437260579666835947558) (lf 136354006204568) (lf 3522847)) (node (lf 1318945) (lf 1564735) (lf 811043) (lf 3178833))) (node (node (node (lf 79791760605864921497911300) (lf 12214255621) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1400875) (lf 128107132035269) (lf 17114718383)) (node (node (lf 7748434236364146507923) (lf 16643981329) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702697) (lf 62127843418185) (lf 141304291852528)) (node (node (lf 120407194837147) (lf 131957099724906) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136297) (lf 999920078253801626) (lf 3162411)) (node (lf 12013838499) (lf 17114325167) (lf 130857454813382) (lf 3490145))) (node (node (node (lf 1286277) (lf 17046683653) (lf 1286277) (lf 1286277)) (lf 837765199746654370) (lf 129207314800843) (lf 9445818464107209818288)) (node (node (lf 117110136348821) (lf 100066832859176) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 14698586323) (lf 3178765)) (node (lf 10537361557) (lf 11584834534455803985946) (lf 778331) (lf 3506487)) (node (lf 88253503491431971867082756) (lf 12685025441) (lf 1925227) (lf 3375473)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375485) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12282306727) (lf 5167947843) (lf 130307833036972)) (node (node (lf 1433759) (lf 15704342535) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 8707854109071898132676) (lf 17181909208)) (node (node (lf 1253401) (lf 14228570166) (lf 1253401) (lf 1253401)) (lf 11363464596172608667668) (lf 188022797254726) (lf 3211543)) (node (lf 86441664369572614550798358) (lf 4094124061) (lf 6376104017) (lf 3211591))) (node (node (node (lf 1105927) (lf 1089543) (lf 1105927) (lf 1105927)) (lf 97318121824421) (lf 1477224663142154308) (lf 132507192090799)) (node (node (lf 1812127763) (lf 12482723857) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 13893198023) (lf 141304358756543)) (node (node (lf 972865490711134356) (lf 131954818023496) (lf 972865490711134356) (lf 972865490711134356)) (lf 11437260579116744491030) (lf 12765570287955625000986) (lf 3293473)) (node (lf 10805829789) (lf 69823216705583) (lf 15772442787) (lf 3424599))) (node (node (node (lf 7379454313395251101828) (lf 13422362629) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 58827831861283) (lf 8560226109437932765320) (lf 202317723713616)) (node (node (lf 29139004465171) (lf 92369177608216) (lf 29139004465171) (lf 29139004465171)) (lf 132503030833321) (lf 114912858317001) (lf 3219847)) (node (node (lf 120409073901723) (lf 139654083887216) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119897) (lf 6241869901) (lf 3211569)) (node (lf 15235080355) (lf 140200551866551) (lf 130857454583974) (lf 3424613))) (node (node (node (lf 1679517) (lf 1187975) (lf 1679517) (lf 1679517)) (lf 1417261) (lf 5436448843) (lf 811059)) (node (node (lf 1237015) (lf 119858042454056) (lf 1237015) (lf 1237015)) (lf 12148170915) (lf 121510599237843) (lf 3293453)) (node (lf 12684894365) (lf 103916399648939) (lf 778319) (lf 3359035)) (node (lf 99517413531813) (lf 104466222547104) (lf 1630363545428901930) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 112163609419908) (lf 62129856929871)) (node (node (lf 1187857) (lf 16643981319) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 6376005711) (lf 3113020)) (node (node (lf 31338296188951) (lf 136351656640566) (lf 31338296188951) (lf 31338296188951)) (lf 103366241173668) (lf 188022797156374) (lf 3408153)) (node (lf 14966595743) (lf 12685107381) (lf 193520355475536) (lf 3408201))) (node (node (node (lf 581639) (lf 1089553) (lf 581639) (lf 581639)) (lf 97318121808009) (lf 119310502125765) (lf 140203907735759)) (node (node (lf 10403094675) (lf 1736721) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 16040714439) (lf 140754602934462)) (node (node (lf 1269787) (lf 15705210986) (lf 1269787) (lf 1269787)) (lf 104465887019158) (lf 122610379350171) (lf 3162407)) (node (lf 1335331) (lf 11732412989545260630046) (lf 195719646969892) (lf 3391835))) (node (node (node (lf 237573) (lf 14630469637) (lf 237573) (lf 237573)) (lf 129204361732267) (lf 1663051) (lf 1657386792661942320)) (node (node (lf 86321931657363) (lf 109961363914776) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 941365585509941392) (lf 3350935)) (node (lf 1286173) (lf 34638710399019) (lf 6241869853) (lf 3391797)) (node (lf 1351717) (lf 140200551833759) (lf 16175145129) (lf 3391851))) (node (node (node (lf 385041) (lf 11275395112) (lf 385041) (lf 385041)) (lf 4094042157) (lf 6241787981) (lf 1859763)) (node (node (lf 3691192343) (lf 139649252048936) (lf 3691192343) (lf 3691192343)) (lf 12282388627) (lf 121510599237781) (lf 3244303)) (node (lf 8117414157133615939732) (lf 105015911211163) (lf 8523603999) (lf 3178813)) (node (lf 810742502202318980) (lf 140750240481440) (lf 130307900137643) (lf 3424627)))) (node (node (node (node (lf 73733) (lf 3383707) (lf 73733) (lf 73733)) (lf 31339370061861) (lf 4899528771) (lf 69826438324303)) (node (node (lf 663569) (lf 10200743953) (lf 663569) (lf 663569)) (lf 7449468967) (lf 7449731147) (lf 25502122044)) (node (node (lf 10330428900450345598996) (lf 119859250413626) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103366241058964) (lf 136903762026649) (lf 3522841)) (node (lf 12819095703) (lf 103916399665309) (lf 193520221159456) (lf 3539273))) (node (node (node (lf 1630343) (lf 11274616837) (lf 1630343) (lf 1630343)) (lf 8560081976655523119240) (lf 114912455614601) (lf 16040943791)) (node (node (lf 12013723795) (lf 15704342545) (lf 12013723795) (lf 12013723795)) (lf 11215841098488869093392) (lf 5436465225) (lf 141304358969585)) (node (node (lf 50031738707987) (lf 128657491050586) (lf 50031738707987) (lf 50031738707987)) (lf 31339772813353) (lf 122610245001371) (lf 3408169)) (node (lf 2886000675) (lf 17114325179) (lf 16040927399) (lf 3375457))) (node (node (node (lf 9887797121271134814212) (lf 16107044869) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 102816082649251) (lf 12175256455500821782594) (lf 141303419347121)) (node (node (lf 117110136283283) (lf 131951596797976) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 745555) (lf 3514795)) (node (lf 6241394717) (lf 34638576115739) (lf 121510733455517) (lf 3359031)) (node (lf 29140078370853) (lf 17248542909) (lf 136905372803241) (lf 3211631))) (node (node (node (lf 647215) (lf 12482723847) (lf 647215) (lf 647215)) (lf 12684992683) (lf 14832738507) (lf 3080313)) (node (node (lf 87421443301523) (lf 14228553780) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 8117540287063797563540) (lf 3358995)) (node (lf 4228128799) (lf 855787295844155546) (lf 8523604047) (lf 3309887)) (node (lf 30239724199971) (lf 5570601027) (lf 1071986469458690218) (lf 3408249))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 286725) (lf 286725)) (lf 11342766243) (lf 5570650179) (lf 132507057873069)) (node (node (lf 1302663) (lf 1736839) (lf 1302663) (lf 1302663)) (lf 12684992677) (lf 14832738501) (lf 141303956185305)) (node (node (lf 819738705199775878) (lf 139650057355316) (lf 819738705199775878) (lf 819738705199775878)) (lf 11363464596172608782356) (lf 6376022039) (lf 3227925)) (node (lf 4228112407) (lf 33539064504349) (lf 122610177917086) (lf 3227973))) (node (node (node (lf 1220741) (lf 3539327) (lf 1220741) (lf 1220741)) (lf 10920724715757726105608) (lf 1646665) (lf 16175194347)) (node (node (lf 1204243) (lf 12080783412) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 14027448519) (lf 210015244501054)) (node (node (lf 119307817394327) (lf 14228717640) (lf 119307817394327) (lf 119307817394327)) (lf 11437260579666835947542) (lf 136354006106264) (lf 3178785)) (node (lf 2214846489) (lf 34638576148527) (lf 7181459523) (lf 3342673))) (node (node (node (lf 110512261243017) (lf 12214902838) (lf 110512261243017) (lf 110512261243017)) (lf 58827831877675) (lf 128107668906181) (lf 9372026984762365821102)) (node (node (lf 1220629) (lf 16644186232) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 7583965261) (lf 3162371)) (node (node (lf 120409073885339) (lf 136355146301546) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136281) (lf 990912328639266970) (lf 3195179)) (node (lf 15235063971) (lf 17114325151) (lf 130857454813350) (lf 3514795))) (node (node (node (lf 1417349) (lf 17046741118) (lf 1417349) (lf 1417349)) (lf 1053937981860438178) (lf 119860593524939) (lf 9445818464106941382832)) (node (node (lf 6641530511650192507012) (lf 102265856147496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840787) (lf 14295916691) (lf 3195149)) (node (lf 12684861595) (lf 11584825526706189451290) (lf 6376087631) (lf 3522871)) (node (lf 95119098552483) (lf 17248526513) (lf 61030076801099) (lf 3408241)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (lf 11745419427) (lf 5167980613) (lf 131957301805228)) (node (node (lf 1695903) (lf 15704580202) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 1695823) (lf 16712007896)) (node (node (lf 18143619768341) (lf 119858981978166) (lf 18143619768341) (lf 18143619768341)) (lf 103915996995733) (lf 1540282755110715414) (lf 3227927)) (node (lf 10805829787) (lf 4094074925) (lf 6376103969) (lf 3227975))) (node (node (node (lf 73735) (lf 1106053) (lf 73735) (lf 73735)) (lf 92919941079177) (lf 1477220814650114056) (lf 17114734831)) (node (node (lf 5570224147) (lf 12483436602) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 14966972619) (lf 140203773386943)) (node (node (lf 972861642219094152) (lf 136352864600136) (lf 972861642219094152) (lf 972861642219094152)) (lf 100617327796375) (lf 12765570287955624935450) (lf 3424547)) (node (lf 10805829785) (lf 69823216705567) (lf 23891558468) (lf 3473751))) (node (node (node (lf 237585) (lf 13422862408) (lf 237585) (lf 237585)) (lf 10994520702001000833058) (lf 8560262138234951729288) (lf 202317723713584)) (node (node (lf 29139004497941) (lf 98966247473176) (lf 29139004497941) (lf 29139004497941)) (lf 16174686381) (lf 132505178595533) (lf 3227907)) (node (node (lf 120409073868947) (lf 139654620758136) (lf 120409073868947) (lf 120409073868947)) (lf 66524279021593) (lf 761947) (lf 3244337)) (node (lf 12013887651) (lf 140200551866543) (lf 130857051930790) (lf 3457381))) (node (node (node (lf 1679533) (lf 10200743943) (lf 1679533) (lf 1679533)) (lf 3288703019) (lf 5167996997) (lf 679987)) (node (node (lf 1677910035) (lf 128654135607336) (lf 1677910035) (lf 1677910035)) (lf 12148170899) (lf 121510330785941) (lf 3326221)) (node (lf 12684861589) (lf 103916399648923) (lf 1040479) (lf 3391803)) (node (lf 774711505958748292) (lf 140750240579760) (lf 1630361895557480490) (lf 3506545)))) (node (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 116561655931012) (lf 62129856929839)) (node (node (lf 139273) (lf 16644104312) (lf 139273) (lf 139273)) (lf 7449485359) (lf 7449747535) (lf 25502122044)) (node (node (lf 31337759301641) (lf 139650191573046) (lf 31337759301641) (lf 31337759301641)) (lf 103366241173652) (lf 1540282755110715414) (lf 3424537)) (node (lf 10671579287) (lf 12685107373) (lf 193520355475488) (lf 3424585))) (node (node (node (lf 1122439) (lf 1187973) (lf 1122439) (lf 1122439)) (lf 128104984289445) (lf 128106595147973) (lf 140203907735727)) (node (node (lf 12013707411) (lf 1736849) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 16040845519) (lf 1153061708313116862)) (node (node (lf 32437539397651) (lf 16107864176) (lf 32437539397651) (lf 32437539397651)) (lf 100617260679318) (lf 121510733439131) (lf 3211559)) (node (lf 2617548835) (lf 12819325111) (lf 23891312676) (lf 3440987))) (node (node (node (lf 368669) (lf 14630821978) (lf 368669) (lf 368669)) (lf 102815948431523) (lf 58829979623499) (lf 202317723467824)) (node (node (lf 99516071190675) (lf 14228324376) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 1080978823360118928) (lf 3416479)) (node (lf 2214830107) (lf 34638710399003) (lf 761933) (lf 3424565)) (node (lf 29139809902627) (lf 9371806279240076607646) (lf 16712016073) (lf 3441003))) (node (node (node (lf 647185) (lf 12080021511) (lf 647185) (lf 647185)) (lf 4094009381) (lf 6241755205) (lf 1728691)) (node (node (lf 3691175955) (lf 100067638165556) (lf 3691175955) (lf 3691175955)) (lf 12550824099) (lf 119311307415701) (lf 3260687)) (node (lf 1302559) (lf 102816351084699) (lf 8523604059) (lf 3277117)) (node (lf 1368103) (lf 140750106263712) (lf 131407411962027) (lf 3473779)))) (node (node (node (node (lf 172037) (lf 3408255) (lf 172037) (lf 172037)) (lf 26940786647049) (lf 5302198343) (lf 69826438324271)) (node (node (lf 1187977) (lf 10201735192) (lf 1187977) (lf 1187977)) (lf 7449600047) (lf 6375989319) (lf 2089087)) (node (node (lf 10330428896601853558792) (lf 128655343566906) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1499191) (lf 136903761928345) (lf 3162395)) (node (lf 14966579351) (lf 12685058221) (lf 1859683) (lf 3162443))) (node (node (node (lf 1122313) (lf 11275378728) (lf 1122313) (lf 1122313)) (lf 1044928033423917192) (lf 128107668906183) (lf 140203773485263)) (node (node (lf 14161207443) (lf 15704662122) (lf 14161207443) (lf 14161207443)) (lf 11216124826914795126800) (lf 62127843434569) (lf 17249067257)) (node (node (lf 10404224882845128286226) (lf 131956025983066) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813337) (lf 120410684874907) (lf 3424553)) (node (lf 87650737709102135901454371) (lf 12819292335) (lf 15637995687) (lf 3408225))) (node (node (node (lf 1286289) (lf 16107217008) (lf 1286289) (lf 1286289)) (lf 129204361715875) (lf 12175328513094859710530) (lf 9445818464107210014928)) (node (node (lf 99516339658901) (lf 136349643374616) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 680003) (lf 3383707)) (node (lf 4093878293) (lf 34638576050203) (lf 121510666272924) (lf 3408183)) (node (lf 3020234789) (lf 12819243169) (lf 132506789159081) (lf 3285391))) (node (node (node (lf 9961593105864873607174) (lf 12483354682) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218155) (lf 15906480331) (lf 25233924152)) (node (node (lf 100615582834835) (lf 119858847760436) (lf 100615582834835) (lf 100615582834835)) (lf 33538661834789) (lf 990910679573217428) (lf 3424531)) (node (lf 6375612447) (lf 846779546229620890) (lf 8523603999) (lf 3350935)) (node (lf 10846892702916925472774) (lf 6644342851) (lf 1071986469458493610) (lf 3424633))))) (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (lf 100617059377319) (lf 1613893) (lf 131957302051020)) (node (node (lf 1433735) (lf 14630469639) (lf 1433735) (lf 1433735)) (lf 15906218149) (lf 15906480325) (lf 140754200363224)) (node (node (lf 819742003801809030) (lf 102266795671606) (lf 819742003801809030) (lf 819742003801809030)) (lf 11363446580124630417428) (lf 5570617367) (lf 3277077)) (node (lf 6375596055) (lf 4094124085) (lf 139652943790238) (lf 3342661))) (node (node (node (lf 1351813) (lf 57349) (lf 1351813) (lf 1351813)) (lf 10920724719606218145800) (lf 44535120453701) (lf 140203907735787)) (node (node (lf 1543675923) (lf 12214255633) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 14966989007) (lf 1720444884026638398)) (node (node (lf 119307817394313) (lf 119860189937736) (lf 119307817394313) (lf 119307817394313)) (lf 11437233557518980268054) (lf 1794139) (lf 3211553)) (node (lf 2214830105) (lf 34638576148511) (lf 1925347) (lf 3359063))) (node (node (node (lf 6198790635083801870468) (lf 12482723845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 58827026554915) (lf 8560262142083443769540) (lf 1974385)) (node (node (lf 15944596496403) (lf 17046683665) (lf 15944596496403) (lf 15944596496403)) (lf 16174686383) (lf 7583965257) (lf 3187075)) (node (node (lf 102815008776339) (lf 139653681234026) (lf 102815008776339) (lf 102815008776339)) (lf 31339638497305) (lf 999919527894007962) (lf 3309867)) (node (lf 11476983971) (lf 105015911309487) (lf 1071984269831225510) (lf 3375461))) (node (node (node (lf 1679493) (lf 1187847) (lf 1679493) (lf 1679493)) (lf 1053944578930204834) (lf 128656686547147) (lf 9445818463007429755056)) (node (node (lf 7822122132367603810436) (lf 109962437656616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282405043) (lf 14698569875) (lf 3244301)) (node (lf 14832345243) (lf 11584834533905444192282) (lf 8523604059) (lf 3178809)) (node (lf 99517145063587) (lf 17248526497) (lf 1630363545429098570) (lf 3441009)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (lf 12282290339) (lf 11953832472922519257092) (lf 1957999)) (node (node (lf 1695919) (lf 16107044871) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 5436465227) (lf 140754200363224)) (node (node (lf 13745439023113) (lf 128655075131446) (lf 13745439023113) (lf 13745439023113)) (lf 103915996881045) (lf 188022797254678) (lf 3293463)) (node (lf 10805829783) (lf 4094074909) (lf 6376005665) (lf 3342663))) (node (node (node (lf 188423) (lf 139269) (lf 188423) (lf 188423)) (lf 128104447402149) (lf 1477224663142154248) (lf 16175194319)) (node (node (lf 82814444134824463330082835) (lf 13422362641) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452263) (lf 16040714443) (lf 140754603065566)) (node (node (lf 972865490711134344) (lf 139651399532616) (lf 972865490711134344) (lf 972865490711134344)) (lf 105015642742935) (lf 12765570287405265141786) (lf 3457315)) (node (lf 10805813401) (lf 69823216672815) (lf 23891558436) (lf 3490135))) (node (node (node (lf 368657) (lf 1736709) (lf 368657) (lf 368657)) (lf 10994736874783114616866) (lf 8560262142083443769480) (lf 1657386792661942320)) (node (node (lf 10182728842672787832836) (lf 100065759117336) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16174686377) (lf 132505178595529) (lf 3260675)) (node (lf 837756402579759250) (lf 11511308765289750265880) (lf 6241869853) (lf 3309873)) (node (lf 15235113123) (lf 140200551866527) (lf 16712081641) (lf 3506533))) (node (node (node (lf 918828892453732484) (lf 10201653272) (lf 918828892453732484) (lf 918828892453732484)) (lf 3020251173) (lf 6241755211) (lf 203416228479026)) (node (node (lf 30238650343447) (lf 131952670539816) (lf 30238650343447) (lf 30238650343447)) (lf 12550856883) (lf 117112149942421) (lf 3162383)) (node (lf 14832345237) (lf 103916399583387) (lf 778271) (lf 3440955)) (node (lf 810740302977712260) (lf 140750240579744) (lf 131407546245323) (lf 3359091)))) (node (node (node (node (lf 89070240841860) (lf 3539325) (lf 89070240841860) (lf 89070240841860)) (lf 26940786663461) (lf 116561924366468) (lf 69826572574799)) (node (node (lf 270353) (lf 17046683655) (lf 270353) (lf 270353)) (lf 4228243499) (lf 5302214727) (lf 25502122044)) (node (node (lf 31338296188949) (lf 109963645616186) (lf 31338296188949) (lf 31338296188949)) (lf 99517749035156) (lf 136903762026697) (lf 3473689)) (node (lf 12819095707) (lf 12685107357) (lf 1585318752055590944) (lf 3457353))) (node (node (node (lf 1237127) (lf 10200743941) (lf 1237127) (lf 1237127)) (lf 792726454291169416) (lf 110514274869385) (lf 17114718443)) (node (node (lf 14161191059) (lf 14630469649) (lf 14161191059) (lf 14161191059)) (lf 62125695688745) (lf 8781650092566125297862) (lf 1153061708313116862)) (node (node (lf 50031738724379) (lf 16644735096) (lf 50031738724379) (lf 50031738724379)) (lf 104465886920854) (lf 121510733373595) (lf 3227943)) (node (lf 2885984291) (lf 12819325103) (lf 16040927459) (lf 3490139))) (node (node (node (lf 630813) (lf 15704342533) (lf 630813) (lf 630813)) (lf 129204227498147) (lf 58829979639883) (lf 141303419363561)) (node (node (lf 117108257235091) (lf 119856968712216) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 1080978823360086160) (lf 3449251)) (node (lf 2214830101) (lf 33539064487979) (lf 761885) (lf 3473717)) (node (lf 2751766563) (lf 12819341489) (lf 16712016041) (lf 3457387))) (node (node (node (lf 385055) (lf 12080701492) (lf 385055) (lf 385055)) (lf 11879686315) (lf 14027432139) (lf 15168323762)) (node (node (lf 3691241495) (lf 102266661453876) (lf 3691241495) (lf 3691241495)) (lf 12550824083) (lf 121510330671253) (lf 3293455)) (node (lf 2214846491) (lf 855787295844221098) (lf 69825364451407) (lf 3162431)) (node (lf 30239321546787) (lf 4765294659) (lf 129207851638955) (lf 3252619)))) (node (node (node (node (lf 303109) (lf 3441023) (lf 303109) (lf 303109)) (lf 89462576903014139050622984) (lf 12027628456416746422278) (lf 13503521126143666798638)) (node (node (lf 1319057) (lf 11274616849) (lf 1319057) (lf 1319057)) (lf 11879702699) (lf 7449731143) (lf 69826438225983)) (node (node (lf 10330428900450345598984) (lf 131953878499386) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 34638441930775) (lf 136354006204616) (lf 3195163)) (node (lf 14966841503) (lf 12685058205) (lf 876643) (lf 3195211))) (node (node (node (lf 40134926082057) (lf 12080021509) (lf 40134926082057) (lf 40134926082057)) (lf 1044931881915957384) (lf 119310502125705) (lf 140203773485231)) (node (node (lf 12013756563) (lf 16107044881) (lf 12013756563) (lf 12013756563)) (lf 11216124826914660876304) (lf 7583965263) (lf 17249067249)) (node (node (lf 10404368998033204142098) (lf 136354072559706) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136309) (lf 999920078253867210) (lf 3457321)) (node (lf 11208532131) (lf 12819292319) (lf 16040878247) (lf 3440993))) (node (node (node (lf 1417361) (lf 16643981317) (lf 1417361) (lf 1417361)) (lf 129205167055019) (lf 120410416455883) (lf 9445818464107210014896)) (node (node (lf 117108525703317) (lf 139648178307096) (lf 117108525703317) (lf 117108525703317)) (lf 3691405347) (lf 679955) (lf 3178761)) (node (lf 6241624093) (lf 11584834534455804051498) (lf 121510263619740) (lf 3424567)) (node (lf 3557105701) (lf 17248542897) (lf 136904835670185) (lf 3309935))) (node (node (node (lf 1302673) (lf 13422362631) (lf 1302673) (lf 1302673)) (lf 11879686309) (lf 14027432133) (lf 25233924152)) (node (node (lf 100615985504407) (lf 128654940913716) (lf 100615985504407) (lf 100615985504407)) (lf 33538930286629) (lf 972894631594852500) (lf 3522835)) (node (lf 2080595991) (lf 855786745484361882) (lf 140202699612367) (lf 3547567)) (node (lf 10846928735012479320070) (lf 5033746499) (lf 1062978719843958954) (lf 3449251))))) (node (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (lf 11745435815) (lf 4899512387) (lf 131957302050988)) (node (node (lf 1695879) (lf 14630838362) (lf 1695879) (lf 1695879)) (lf 15906349229) (lf 15906611405) (lf 17181909224)) (node (node (lf 819742003734659206) (lf 109963377180726) (lf 819742003734659206) (lf 819742003734659206)) (lf 11363464594523139899412) (lf 6375923735) (lf 3162391)) (node (lf 6375858207) (lf 4094124077) (lf 139652943691934) (lf 3162439))) (node (node (node (lf 1613957) (lf 1105925) (lf 1613957) (lf 1613957)) (lf 10920724719606218129416) (lf 40136939708425) (lf 132507192090831)) (node (node (lf 5570207763) (lf 12215001142) (lf 5570207763) (lf 5570207763)) (lf 12819226795) (lf 16040730831) (lf 141304358887647)) (node (node (lf 720660063086346376) (lf 128656283091016) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437260579666835849238) (lf 12765570287955625001034) (lf 3277089)) (node (lf 10625473221738958618640) (lf 69823216705591) (lf 1859747) (lf 3408215))) (node (node (node (lf 7379382255801213173892) (lf 12483338298) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 58827831894059) (lf 7969930299079227113608) (lf 62129856716849)) (node (node (lf 29138736029715) (lf 17046839422) (lf 29138736029715) (lf 29138736029715)) (lf 11879686313) (lf 101553901283135817486237712) (lf 3195139)) (node (node (lf 120407194820755) (lf 136355548954736) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119913) (lf 1810525) (lf 3178801)) (node (lf 12013854883) (lf 105015911309471) (lf 127558517047462) (lf 3391845))) (node (node (node (lf 1417373) (lf 1105937) (lf 1417373) (lf 1417373)) (lf 1053944579064422562) (lf 1679437) (lf 811091)) (node (node (lf 7822230220957683957892) (lf 14228455464) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550840499) (lf 119860996235410) (lf 3260685)) (node (lf 10805813397) (lf 105016045559963) (lf 6376087583) (lf 3211577)) (node (lf 99517413499043) (lf 17248428193) (lf 1630363545429098538) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (lf 12282355879) (lf 117111747322053) (lf 69826572574827)) (node (node (lf 927837191354318982) (lf 16107233392) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 5436465223) (lf 3113052)) (node (node (lf 18143619768329) (lf 131953610063926) (lf 18143619768329) (lf 18143619768329)) (lf 846776247694688404) (lf 188021991850006) (lf 3375385)) (node (lf 12819112095) (lf 11658617006051033448476) (lf 6241787937) (lf 3375433))) (node (node (node (lf 319495) (lf 1187845) (lf 319495) (lf 319495)) (lf 128104984289447) (lf 1477224663142137864) (lf 16175194287)) (node (node (lf 10134659219) (lf 13422960712) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 14966972615) (lf 140754603065534)) (node (node (lf 972865490711117960) (lf 14631469146) (lf 972865490711117960) (lf 972865490711117960)) (lf 104465887019174) (lf 122610379350219) (lf 3227941)) (node (lf 725166411895472272) (lf 69823216672799) (lf 195719646969892) (lf 3359067))) (node (node (node (lf 630801) (lf 1736837) (lf 630801) (lf 630801)) (lf 102816082665643) (lf 8560262142083443753096) (lf 1657386792661942320)) (node (node (lf 10182836931262867980292) (lf 102264782405656) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8855234388183685070992) (lf 132505178579145) (lf 3326211)) (node (lf 981871590655615122) (lf 1531963) (lf 6241869901) (lf 3375413)) (node (lf 8338730055520019054755) (lf 140200551833775) (lf 16175145161) (lf 3359083))) (node (node (node (lf 253969) (lf 11274616839) (lf 253969) (lf 253969)) (lf 3288703013) (lf 5436448837) (lf 1859795)) (node (node (lf 2080579607) (lf 136350717116456) (lf 2080579607) (lf 2080579607)) (lf 12282388643) (lf 121510599237829) (lf 3211535)) (node (lf 14832607389) (lf 105015911276699) (lf 8523604047) (lf 3522875)) (node (lf 810742502000967812) (lf 1153025970829394080) (lf 131407546245291) (lf 3391859)))) (node (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 1630279) (lf 69826572574767)) (node (node (lf 401425) (lf 17046757502) (lf 401425) (lf 401425)) (lf 4228243495) (lf 6375989323) (lf 25502122044)) (node (node (lf 10330320810210796666888) (lf 14228602938) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 846776247694688404) (lf 119311307448473) (lf 3490073)) (node (lf 14966579355) (lf 103916399665325) (lf 193520355377184) (lf 3490121))) (node (node (node (lf 1368199) (lf 10201636888) (lf 1368199) (lf 1368199)) (lf 1044931881915957412) (lf 119311039013063) (lf 16040943823)) (node (node (lf 10403111059) (lf 14630920282) (lf 10403111059) (lf 10403111059)) (lf 62125695672361) (lf 1712209) (lf 140203706269886)) (node (node (lf 50031738740763) (lf 17047388286) (lf 50031738740763) (lf 50031738740763)) (lf 855784546461073558) (lf 122610245066907) (lf 3375401)) (node (lf 6644080675) (lf 12819325087) (lf 15638225063) (lf 3318163))) (node (node (node (lf 630829) (lf 15704563818) (lf 630829) (lf 630829)) (lf 129205167038635) (lf 58829979607107) (lf 141303419347177)) (node (node (lf 117108525670547) (lf 128653061865496) (lf 117108525670547) (lf 117108525670547)) (lf 3557187619) (lf 1728595) (lf 3482023)) (node (lf 4093911069) (lf 33539064422427) (lf 121510733455565) (lf 3506485)) (node (lf 3557072931) (lf 12819341473) (lf 15638012073) (lf 3162479))) (node (node (node (lf 647199) (lf 12214919222) (lf 647199) (lf 647199)) (lf 11611234469) (lf 13758980293) (lf 2039929)) (node (node (lf 84022336846697872777953286) (lf 109963242962996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 6863008549520194945170) (lf 990910679573217476) (lf 3326223)) (node (lf 2214846487) (lf 855787295844221082) (lf 69825364451359) (lf 3277119)) (node (lf 30239724216359) (lf 5033730115) (lf 1071986469458690250) (lf 3375481)))) (node (node (node (node (lf 565253) (lf 3473791) (lf 565253) (lf 565253)) (lf 10920724719606218145828) (lf 13893181639) (lf 13503584177088541343790)) (node (node (lf 1450129) (lf 11275477032) (lf 1450129) (lf 1450129)) (lf 11879702695) (lf 7449862223) (lf 210015244632158)) (node (node (lf 10330428900450345582600) (lf 136351925076026) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 34638307680279) (lf 119311240331416) (lf 3277083)) (node (lf 8191210140627843104918) (lf 851282596235411612) (lf 811075) (lf 3342667))) (node (node (node (lf 79791760533807327459983364) (lf 12080685108) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1044931881915941000) (lf 119311039013061) (lf 17114718415)) (node (node (lf 14161240211) (lf 16107315312) (lf 14161240211) (lf 14161240211)) (lf 97318524526761) (lf 5436448841) (lf 17249018097)) (node (node (lf 10404369013426501156891) (lf 139652607492186) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 31339772715033) (lf 999920078253867162) (lf 3506473)) (node (lf 11476967587) (lf 17114325175) (lf 16040648871) (lf 3473761))) (node (node (node (lf 1679505) (lf 16644087928) (lf 1679505) (lf 1679505)) (lf 129205167022243) (lf 129207314784459) (lf 8892402629997261095088)) (node (node (lf 117110136316053) (lf 98967321215016) (lf 117110136316053) (lf 117110136316053)) (lf 3691405331) (lf 6107586579) (lf 3227913)) (node (lf 10805813403) (lf 11584834534455804051482) (lf 1826911) (lf 3473719)) (node (lf 3557138469) (lf 17248542881) (lf 1117024664621220008) (lf 3342703))) (node (node (node (lf 1433745) (lf 13422878792) (lf 1433745) (lf 1433745)) (lf 12685025453) (lf 14832771277) (lf 25233924152)) (node (node (lf 100615985488019) (lf 131953475846196) (lf 100615985488019) (lf 100615985488019)) (lf 33538661720085) (lf 990909030104334484) (lf 3178773)) (node (lf 4228112411) (lf 1548349) (lf 140202699612319) (lf 3178821)) (node (lf 96218610196643) (lf 5570617411) (lf 1071985919098699946) (lf 3473785))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25360a6800b00d9 0xc524a7c0df09f9 0x20643fb495183ca 0x254e336867b0fda) (w 0x1a3c4aac6d5101d 0x2566377807a92af 0x1ec36388070ddd 0xe9c350495b8012)) (q (w 0xb9c1c8837692bb 0x11842be853c92bf 0x258e36887a292c3 0x259636d87f70cf1) (w 0x20643ac49678f4a 0x1b824b5c7f712d3 0x2402c86c3100a 0x25be361800892db))) (q (q (w 0x1644b8c6c90dc5 0x1b24bac6ef12e7 0x17e42ff828708f6 0xbcc17a801492ef) (w 0x25ee272801492f3 0x23a4bec5a50ce9 0x14f24bfc57f0afa 0x3c419149818966)) (q (w 0x1f2e36b87ca9307 0x14fa4c2c97f0d6d 0x20343fc49878296 0x14fa4c5c7c71313) (w 0x150a4c6c67306d6 0x97c00a498f88f6 0x1b422e808e9323 0x52400a825304b2)))) (q (q (q (w 0x1ab24c9c1430296 0xabc04749958d72 0x1f3a4ccc4ad132f 0x266e40487cf9032) (w 0x17fa4cec59d0bc9 0x17542e3499f8c46 0x16742f349a18406 0x269612f85fe9347)) (q (w 0x1dfa4cbc4b1132d 0x92a4d3c79b100a 0x167c004424b851a 0xc02146c6c90d8e) (w 0x10ba4d4c2d5070a 0xcca247c42b091e 0x26243a849ab85ca 0x1fd43c549898cfe))) (q (q (w 0x26b635f86868f17 0x1ea44d7c7fd1039 0x26ce33385ae9363 0x26d636b87ff0d01) (w 0x1cf24dbc6d90f2d 0x6c18249b5936a 0x26ee16a89b9803a 0x26f62e7862b0b91)) (q (w 0x1cd24dfc6db0ed1 0xbbc00a47358fea 0x209c00b89c185e2 0x27162a586929387) (w 0x1fec4e3c7fd0fc9 0x272e4c5867e9393 0x1fdc4e6c819102d 0x1d563e58754939f))))) (q (q (q (q (w 0x274640687510609 0xcca4e9c9cf0cf9 0x275642081f31386 0x27524ebc9890601) (w 0xfca4eac0e901e2 0x26d411149d9859a 0x2776172833093b7 0x257a4efc5650d45)) (q (w 0x1aec34349e18772 0x1b4c405869293c7 0x202a4f3c54b13cb 0x1a4c3fc89e9901a) (w 0x175434349eb8d02 0x27be111883893db 0x20e24f8c6d70e79 0x1f8432549f38412))) (q (q (w 0xcc24fac8170db6 0x87441c49f785da 0x27ee16683f093f3 0x1a7a4fec6150d3d) (w 0x1a8a4ffc509093a 0x27e2500c67d139e 0x270c19849f9845e 0x15ac50049c39082)) (q (w 0x27be10489ee9403 0x644d4883d1356 0x280e1d98845003a 0x88c502c9ed1071) (w 0x280a503c01d0032 0x205c36d87370e9e 0x2184501c56b0d46 0x21044e183a1077e)))) (q (q (q (w 0x3a408889d501e2 0x2756403871c9387 0x282603d813d0dde 0x1a82505c2e706ed) (w 0x1a2a506c6a3093e 0x1fec33d4a0f8bba 0x1c6a509c6d51423 0x1b543fd471b900a)) (q (w 0x26be4d786a0942b 0x200450bc7c30e2d 0x286e33e811f1433 0x1e4450ec80d0f8d) (w 0x10bc2628858943f 0x288600f80190b9a 0x1d424e9c9d30d3d 0x124c34f4a23901a))) (q (q (w 0x289e2b78597144b 0x23a514c6d50f79 0x288c3884a2b8556 0x6c00c811f0612) (w 0x27343dc4309803a 0x28be10489aa945b 0x286e00d80191435 0x1a844b2c965102d)) (q (w 0x28ce31f86ac9463 0x15e42b982931411 0x441286a30d42 0x1a8a504c051105a) (w 0x1aec4308a358ad6 0x26ac0f989ee946f 0x170a4f7c01d0032 0x20e42e685a50412)))))) (q (q (q (q (q (w 0x186c10e885910aa 0x1bbc03d82990c2e 0x183409e871d0d92 0x282435085790ae6) (w 0x6400088250d46 0x6028882d003a 0x210ec3b313ed 0x1cf438786db102e)) (q (w 0x6c08f87150dae 0x27e434340018032 0xfac19a82b303e6 0xdfc0008861077e) (w 0x28dc4f7883d0612 0x1b6c36b88170e7a 0x6408f870f0e2a 0x16ca000c01d0036))) (q (q (w 0x1a8c40b86db0f8a 0x1b2600f801d0ad6 0x1c7600f801d0b65 0xd14502473d8f8a) (w 0xd144f94825907a 0x277419a883d105b 0x43648861077e 0x21044e1817d01d2)) (q (w 0x25543a9400181e2 0xd4c41683088d93 0x20f410e8335108a 0x3a400083a113ba) (w 0x64e180f11082 0x20f2184c3bf13b9 0xd2c1a48839145e 0x442e8a1b06a7)))) (q (q (q (w 0x270c07480f11082 0x20b636486928003 0x1cea4e1c9cd0f89 0x52c1be473b8ffa) (w 0x27ce2af859693df 0x27de42484c5085d 0x10ba4fcc7911441 0x203c3484a05943e)) (q (w 0x286e3a986d51413 0x287e00e83851352 0x26ac1d081f31405 0x211450f883d13ba) (w 0x210435d821d10c2 0x1a8c283842a9407 0x1b6c36c88170f2e 0x7c00c87370e7e))) (q (q (w 0x13642b085288857 0x174c21588488f2f 0x21844f688390446 0x26ac1d083bf03e6) (w 0x1a1c00c801d13ba 0x3c442080e91406 0xe841c2835e8857 0x1ce450381f3066a)) (q (w 0x1d4436d86d30ed2 0x7400d83050e9e 0x20f410e884505aa 0x21040008a030856) (w 0x27da000c0e901e2 0x205c36d85d30f1e 0x1afc4308859146a 0x644ee83a10d76))))) (q (q (q (q (w 0x20e2215c68b003e 0x20f41a2874f8baa 0x2132215c68b0856 0x165c26288490a2a) (w 0x28d440b86db0f72 0x1afc43088590ad6 0x10ac4ee83a10d76 0x280e26285968ed3)) (q (w 0x145436988490f76 0xe14183884d0ea2 0x2164422856b05aa 0x1aec35f821d10c2) (w 0x6c2158769107a 0xe8451a442b803a 0x27741df88610ed3 0x210439e86db102e))) (q (q (w 0x10ac41280e901e2 0x210407480010222 0x1b4437b400181e2 0xb341f4442b80f6) (w 0xb9c1c883108da3 0x20962488a248e7b 0x281e38388050e45 0x26ee4dd821d1089)) (q (w 0x1b6c40b876913b9 0x20f250fc67d0fee 0x1b4c3a88a1f1376 0xcc24ddc67d0ff2) (w 0x1b4c3a8830505a2 0x20f400e801b0ff2 0x218433e83bf13ba 0x442e80e91376)))) (q (q (q (w 0x1dda4ddc0f11082 0x1ec1d886f30fb6 0x21041a989ba8eef 0x3a4000885d01e2) (w 0xd4e28c884c8003 0x12409580df1099 0x1a2c4ddc5d50ba6 0x20bc413801706a6)) (q (w 0x287e000883501d2 0x1ea2510c8190f49 0x26c42844a258ffa 0x28e640c87c4946f) (w 0x6c16989d113f1 0x205c51a49d1803a 0x1d444d449f98db6 0x8743c888450da6))) (q (q (w 0x27442628841085e 0x6434585d31092 0x21641a9801f003a 0x441a80e90d7e) (w 0x274642e8a1f107a 0x1a2250fc6251329 0x28ee000883506a6 0x1a2a4e8c85d13a2)) (q (w 0xd4e000883506a6 0x20bc41380171375 0x1a0c000883501d2 0x26ee41e885d06a6) (w 0x1a3c51ec9cd1011 0x1d3e19c874e947f 0x1b4c3c885d313ed 0xb541c283070ea2))))))) (q (q (q (q (q (q (w 0x1d3c420821d108a 0x641a986bf10b2 0x3a400f801d0036 0xd4e4e8885d1376) (w 0x28ea3a7c1f30665 0x17021a9c85d06a6 0xe9c51a49bb8b4a 0x27de0f985ca93a3)) (q (w 0x274a51dc5d10cbd 0x1fa43ca4a418c1a 0x290e50a86788f2b 0x15ac522c9650d45) (w 0x29263fc8678948f 0x262c33c4a4b8da6 0x293e2e785c2949b 0x1ac2528c41f0b81))) (q (q (w 0x13343314a53877e 0x18cc35a4a558c62 0x128433146b58782 0x18243324a57895a) (w 0x296602e805f0142 0x170a52dc4830829 0x297e3178a5d8416 0x250a530c2090479)) (q (w 0x14fa531c59d0c46 0x6f418a4a6589c2 0x29a623b841494cf 0x25b23cdc8050f35) (w 0x4d409c845708a6 0x90c12485290a4e 0x1bd43db87dc94d7 0x202a536c07b0c3a)))) (q (q (q (w 0x29c63478a6f9496 0x255e2d589570f91 0x229c539c3bf07e1 0x1b4c405868e94eb) (w 0x25ba53cc7f914ef 0xd2c44f496f8d8a 0x8244534a7b8bae 0xee41f74a7d847a)) (q (w 0x2a061a4867c94ff 0x162541c6791185 0x32c1814a858dc2 0x27419e8a74950f) (w 0x3c41924a75813e 0x2a2e20b850e9513 0xfa4546c37f0d21 0x19ac19483a1151f))) (q (q (w 0xca2548c09f013a 0x1adc33a83a105a2 0x80c2dc85b712f6 0x21a44198235047e) (w 0x231c45b809f0136 0x14342af856b0ac2 0x1cf44514a919522 0x74416d82d31156)) (q (w 0x2a561bf83e89527 0x147406f88a30606 0x8fc09385d70186 0xe8404f809d0136) (w 0x25d64ba807a952f 0x1d445498a970641 0x3c444d80e90cee 0x1b6c3ac87a51522))))) (q (q (q (q (w 0x74440586790fee 0x175c06f851c9527 0xcf411f81271146 0x3a4078889b1526) (w 0x27c04e809b1522 0x1d6433b880b03a2 0x19e43fb86db0f4a 0x2a4e0f982349523)) (q (w 0x74404f809b1522 0x2a5e30889749523 0x8d2363c8070d8d 0x2a444538a998412) (w 0x2a460e8809f0136 0x1d7254dc59d0b55 0x8fa4d7c321135e 0x2a444618a9d8baa))) (q (q (w 0x2a460e8809f0136 0xc424e3c9c70e25 0x1a441688a9f86fe 0xb6c3364aa18cda) (w 0x1642aa868e9547 0x2436186c50dc2 0x2194417809109ba 0x22ec2ce8aa08d87)) (q (w 0x74420584070d86 0x7540ed880b0fde 0x2a4444f81dd1146 0x22bc28a88b28d87) (w 0x2a6c45d46c38d86 0x1d6440c870e9543 0x1f1c3618aa0954b 0xba417580148d87)))) (q (q (q (w 0xbac17281069543 0x21a406f8315024e 0x2a9e04e809b00fa 0xdfc554c80b0d21) (w 0xc9410b811a9557 0xb9406188a701e2 0x2aac188831905a2 0x1b6c36c87590e2e)) (q (w 0xd2c33f87f71002 0x228c0e88aa71136 0x230c548889f03ba 0x14f210bc8b30d86) (w 0x136c4b746c38abe 0x2a4620585aa8db3 0x2a62553c34b0d01 0x85a54cc09f0136))) (q (q (w 0x13143294a4b9496 0x2ab626286489557 0x1f22557c2e50621 0x26c54e495592aa) (w 0x8543254a9d813e 0xc8410c864a9563 0x1a844634ab385b6 0x2ac455988a7077e)) (q (w 0x14644594ab18742 0x2aaa559c33f1136 0xb6c5598321042a 0x183c46383bf114e) (w 0x174c45f88af1562 0x1a0c1f883a10b9a 0x1f8c3ad809f013a 0x228c39e88ab1036)))))) (q (q (q (q (q (w 0x230c54e889f03ba 0x74410b86d31496 0x15ac34f4a9d9176 0x22fa559c60f1563) (w 0x1aec4638ab30d7e 0x230c40d8a9d0d0e 0x22ec10b86d31496 0x183455888c6842f)) (q (w 0x1b543e485ac953b 0x16b255bc80f156b 0x205c36d8ab98f8a 0x2af623285449577) (w 0x16b255fc59d0b59 0x19f43fc86d30f8e 0x2b0e10685ca9583 0x1674562ca4d0b59))) (q (q (w 0x29f2564c8bb158f 0x29f604f809b0686 0x296604f85cd14b1 0x1ec565c1a30b2d) (w 0x1b1435686ed0abe 0x183c02c88c70dc2 0xa4c138860d0c22 0x22fc2628aab0c92)) (q (w 0x2194417809114b2 0x1aec46346c59176 0x296626286490c1e 0x22fc32f86b91539) (w 0x22bc362868314b2 0x5742a988b30a2a 0x1f8c40786910d1e 0x1b4c36a88170f76)))) (q (q (q (w 0x1f143e387c90db6 0x1824050809f0b5a 0x167410b805f00ba 0x2b2446186c59176) (w 0x2b144614a59842e 0x226c2ce88b30a32 0x296610b88bb14b2 0x226a54ec3a10d45)) (q (w 0x1b1645985190d8a 0x1a7a564c4e50299 0x70c33a4acd8c1e 0x13142b08590959f) (w 0x2b4e078850c95a3 0xc1256aca210fed 0xdfc3494ad783ba 0x28a651487fa95b3))) (q (q (w 0x1fba56dc12d1135 0x19b256ec7a7101a 0x1d8236dc6db0fda 0x17da3f6c7ad0f86) (w 0x1ff43ae4adf8b4a 0x1642571c81d15c3 0x28a433c4ae5898a 0x198a574cae515cf)) (q (w 0x259434f4aeb8b9a 0x2bbe2f9837c95db 0x1d62578c405088d 0x18343574a399472) (w 0x1b5c3df859095e7 0xbb41ba46d78fce 0x26962d489a495eb 0x203a57bc9e90f75))))) (q (q (q (q (w 0x29e433d4a139426 0x1a3c51e869e95f3 0x2bf651e869295f7 0x1f8257fc0df025d) (w 0x192440bc8171032 0x2c0e57488ae9603 0x2c16040807d0b0d 0x29ce04f809d14e5)) (q (w 0x1fe433c85cd1185 0x198c34a880b0da6 0xfc41f986ab06fe 0x151c050809f013a) (w 0x1a5658286bd160a 0xfa2583c0e90a19 0x29d43548b0995b2 0x2c142a3809f013a))) (q (q (w 0x19e43fc86d31016 0xe143494a759146 0x151c53a8af89617 0x4bc28b8b0294eb) (w 0x151c04e809b01be 0x1a5445f88b30abe 0x1aa41f94a7594ea 0x2c0e04f809d07d2)) (q (w 0x27c04e83bf1611 0x151c1a18af89613 0x229a53aca751136 0x1b544078a751612) (w 0x2c142a386790ff6 0x29ce35d8a728dab 0x1aec04f809d07e1 0x145457288ae94eb)))) (q (q (q (w 0x202c36987bb0d12 0x1a4c1bf8b028da7 0x22cc2af85470da6 0x230c35d8695117e) (w 0xc0234acb050daa 0x136456946d3905a 0x26c28c8afe8dab 0x3a4191482d813a)) (q (w 0x2c260a58abc960b 0x227a3e0c7c30f81 0x19d253ec34b14fa 0x1c9c0d34b0d85ca) (w 0x2c3e03d86f30fb6 0x2c4602d805f0ab5 0x2afa378c6f100f5 0x139a525c8bb1496))) (q (q (w 0x28dc34f44e78026 0x22ec10b8abe9627 0x25e41304b158c6a 0x2c663f487e6962f) (w 0x2b3258dc4170a11 0x170a58ec60f1602 0x151c5384b1f8406 0x2c8e4e7869e9643)) (q (w 0x1ab2592c0b706ed 0x21a44e04b278c6a 0x2f40a649c19066 0x2cae03e805b1653) (w 0xdf2596c3a107dd 0x1af435645f58bea 0x17e40e58b16965f 0x1df43b14b178cea)))))))) (q (q (q (q (q (q (q (w 0x2cce06c83129663 0x2cd64078ae10645 0x2c1259bc1570b25 0x1ff43c94b058742) (w 0x2cee216880f1673 0x1ab259ec6bf0d11 0x1aec3584b3f8d76 0x2d0e3fe87129683)) (q (w 0x1eb43e188210d3d 0x2d1e3fe87c8968b 0x2b3255bcab70d1d 0x22fc463856b147e) (w 0x2d2645d85470d76 0x2d225a5c2ed0ce9 0x2d2636286850d7e 0x86408d85070859))) (q (q (w 0x2b9455580c3007a 0x20b427e889b098a 0x77445988a309c2 0x1eec2d585ad080a) (w 0x1f2438987930fce 0x202c3fe87e9101a 0x151c347880f1022 0x22fc457859d1622)) (q (w 0x17542e685d3113e 0x1b1645d86c51692 0x1c4e3248a770fc5 0x15742708b170c1a) (w 0x20cc4348547098a 0x1694588807f00b6 0x182c2e988af0d8a 0x173445f805d00be)))) (q (q (q (w 0x1f2653b87ba8f27 0x2c5e2b58b1195ca 0x231a5a4c635167d 0x188c31a88bf162e) (w 0x20445784210b82 0x1a2a5a6c5a510d2 0x15745a68b4f8a2a 0x1b1402d805f0a8e)) (q (w 0x21a455046c58f26 0xb9418947939066 0x2d3640786969543 0xcda5a8c36f0299) (w 0xb541804b538792 0x1f5e40287d696ab 0x2d5e02c861d0dc2 0x2d663628b211185))) (q (q (w 0x1ada5adc62b165d 0x9c27f4b5d8772 0x14544924b5f8046 0x20143764b61927a) (w 0x2a8c56e8ad296c7 0x2b76449808e9547 0x2d9616a82d31209 0x13f25b3c5d90d0d)) (q (w 0x1aba5b4c023004e 0x2db63198b6b8782 0x18cc5b7c3cb0d5d 0x28ae01b8a2a96e3) (w 0x19b25b9c4250b21 0x3f419847ef8fde 0x3925bbc3bd16eb 0x2de618a831102d6))))) (q (q (q (q (w 0x197a5bdc3d9065d 0x2df621084a30962 0x1a8a5bfcb0112b9 0x2e0e1d78b818af6) (w 0x1ef42aa8b370d25 0x2b542884b37901e 0x69c1a180f10cfa 0xebc03d8a27093a)) (q (w 0x1a8c34f829b0f7a 0x1b8440286ed103a 0x1b8637387db0e4e 0xcba376c20d066d) (w 0x167c2064b858412 0x1e1a5c3c5ad0b66 0x26441be4b89900a 0x264629f867309ca))) (q (q (w 0x1816302806b0c0d 0x181e03d8b630db9 0xcf447c839107d1 0xdd40b189769717) (w 0x3a419a4b8d86fa 0x2e464f487e2971f 0x2e563258b938d22 0x24ba5cbc2ed1709)) (q (w 0x66c0474b9989b2 0x2e6e35786b10966 0x2e760c5815f035d 0x8da592c2f51649) (w 0xdfc1f1830103a2 0x2e860588376973f 0x2e8e1bb8b9d07d1 0x24c25d2c25f06e9)))) (q (q (q (w 0x169449849bb9376 0x183430789ba974f 0x24d42b58aec9377 0x2eae31a86b69753) (w 0x6341f28b25020d 0x1fe4406880b151e 0x9dc1ba4bad8cf2 0x2ec628d868a975f)) (q (w 0x1ff40f9875d0649 0x1a440f7880f046e 0xdfc1c982d30676 0x6344af83e911f2) (w 0x40c0828013016e 0x220c4278bb111a6 0x4160748b971212 0x24d2554c80d1551))) (q (q (w 0x4144418b97175a 0x25e41bb41058bae 0x41c0c98883109e 0xf8c4418b97164a) (w 0x28f43484105820a 0x3c41a1811c964b 0x2eb601d804311a6 0x2b4a5d1c9791745)) (q (w 0x2ec45d14bb39362 0x175c44188b3109e 0x18d44c2892e9747 0x167434789310a96) (w 0x220c45985ad040e 0x1fe4406880b0f8e 0x169431b85c0930b 0x15ac20f8acd1262)))))) (q (q (q (q (q (w 0x220c45981ab011e 0xfd43c3841c976b 0x143428788050af2 0x19a433586dd0b5e) (w 0xd0c08e83250082 0x81c5da88d301e2 0x84c458884d1102 0x20343e381a10846)) (q (w 0x1fec3fe881d0ff2 0x1fdc40c87a50eb2 0x19e440087c30e2e 0x258c263478783e6) (w 0x164c03d85530dee 0x2e0c51a829b0b2e 0x1e1c558856b144e 0x8f40e88985126e))) (q (q (w 0x207438b8bad047e 0x20043fe87c30f7a 0x2e8c49a86790ff6 0x22c444083e90342) (w 0x175c5cb89090846 0x7440f982368def 0x1d4c3ae8301064a 0xcec348880f0ffa)) (q (w 0xb4c5d888d301e2 0x234a3c3cb971212 0xc94021896381e2 0x2e7c0e881f3047e) (w 0x20643a887590602 0x19e43fc87f7101a 0xb4c3c389351716 0xdfc1c883e511f2)))) (q (q (q (w 0x2e5c48485d70dee 0x10430b86068def 0x4745588b83097a 0x1ee438788230b2e) (w 0x1d643b188190efa 0x1a3a303c0f10ad6 0x1e1e49787638a96 0x192c30686b712fe)) (q (w 0x203440588831166 0x1ffc3f487e70ff2 0x10c28d812c930b 0x1a3c2c786529717) (w 0x20343f4880b0fce 0xc943ad875f0c0e 0x1cf447c82d30676 0x213444081f30452))) (q (q (w 0x24cc15982131162 0x2ac22c7c0f1059a 0x2e9c2e1460793ea 0x163c303860d0c1e) (w 0x1aec49b8b8b11a6 0x24cc1f382b30846 0x105c2e0458f859a 0x2ea4288860d1717)) (q (w 0x19e43fb88190f4a 0x523d2c56b126a 0x1b025cfc9791742 0x24cc16082b3130a) (w 0x163c49a8679059a 0x242408286f70bae 0x16943d24105972e 0x163e5d4860f1262))))) (q (q (q (q (w 0x98c1ba46f7926e 0x71c0e283748f4b 0x2e860218126930b 0x39a5d1c1bf03dd) (w 0x14425d3c0b102c2 0x17745d84ba9882e 0x7442eb823e9763 0x1fe440687510602)) (q (w 0x2ec449a833d0cf2 0xdfc1c888f905a6 0x4145cb890907d6 0x146c3464bb18086) (w 0x175c2c74bb78bba 0x22cc0748b9b126e 0x163e0828bb71106 0x2e6e357860d0c95))) (q (q (w 0x39c17a80b50ce9 0x24c41c883950b4a 0x2ed456683ed1742 0x175c5cd89370ad6) (w 0x1fa43fe87e7103a 0x163c33c87ff0ff6 0xb044998bb7126a 0x213c5d882b3059a)) (q (w 0x1774343458f820a 0x2eb40e88a929763 0x1d6438b8301064a 0x203440c87c30ea2) (w 0x19fc3fc87f71002 0xb4c19d8bb1126a 0xdfc1c881a111f2 0x3c408283eb07e2)))) (q (q (q (w 0x2e5c484858f11a6 0x1d460828bb08e2f 0x1f9c2eb8b9b0ded 0xd0c33f87ff0fd2) (w 0xb344998751126a 0x234c07887170566 0x4145cb89090b1e 0x163e4038780820b)) (q (w 0x1bde148828f0641 0x1b8c40387490572 0x1fd43c1471780b2 0x16420686e50ea3) (w 0x1e062a983f90eb3 0x1e0e02c89710e91 0x1b1c00449718572 0x2a4e5c986488d8f))) (q (q (w 0xe441738b9f0625 0xddc05f86749727 0x220c4278979002a 0xec59d40bf8b4a) (w 0xf8c0f7823f0d22 0x1314427837f0726 0x144259dc6bf1266 0x3c419d83250fda)) (q (w 0x2cec05f47ed85a6 0x170c20b82031726 0x24c42ea85a50b82 0x220c427860d0c1e) (w 0x41449186bf1266 0x192205fc6bb126e 0x2ac259dc7e90fce 0x131405f8b939602))))))) (q (q (q (q (q (q (w 0x1aec35f89371266 0x175434381051246 0x1f9c3f487be817f 0x2e4e2628b929737) (w 0x120632e84810cc5 0x2a3a5cfc54b125d 0x684497897f0582 0x157c57485970a96)) (q (w 0x131444188b30d6e 0x1ef43fc880d1016 0x248c33c87fb0ffa 0x25fe05f8935020a) (w 0x1922547c6351261 0x1f9c4bf84c50c1a 0x248c33c87ff0fd2 0x25fe05f8935020a))) (q (q (w 0x28463fe833d1421 0x15cc5d6c4d90a11 0x2fc4bf86c09763 0x1edc374497f8c8a) (w 0x25e45c646e980b2 0x24bc29e89911326 0x16642af85650a8e 0x220c459884f0b2e)) (q (w 0x26462b5859692f3 0x264e065838d0605 0xc825dac5a50b95 0x1625dbc29b0532) (w 0x1a3c1c6838b0aa6 0xe343494bb98d22 0x1b8c5dc4bbb8aaa 0x1b8e03d86ef100e)))) (q (q (q (w 0x1bbe1f481a10b31 0x2ef62d6859d0c39 0x1643db82730fba 0x1ec25f86910dea) (w 0x1b440d08a270b2e 0x202c3e3884d0722 0x2e0c3de87f9101a 0x15ac59b86e11562)) (q (w 0x28d41d688b11102 0x19e43fd87fd103a 0x2fc49a81051246 0x1af449b8b971212) (w 0x23e23e3c97f1266 0x2cdc37087c71772 0x22c442688810ad6 0x203440586bd126e))) (q (q (w 0x19e43fd87fd0ff2 0x2fc49a897f1266 0x1aca370cb971212 0x165c30687c78abe) (w 0x1ff43f387bd0ca2 0x19e43ff87fb0fd2 0xb340d08933098a 0xe441f583ed0566)) (q (w 0x24d437081051246 0x6844f9497f817e 0xacc30683f10d66 0x27ce2628aab0c92) (w 0x24cc1668a8d07d5 0x202c37089f31773 0x1fa43f387f9101a 0x1fec3fe87bd0ffe))))) (q (q (q (q (w 0x25fc47c833d0cf6 0x2fc49a8b971212 0x165a4bfc1051246 0x25fc49b49f3896e) (w 0x2efe159865292ff 0x25e42a5897b125d 0x25dc0d0825f0b32 0x213c1f583f1072a)) (q (w 0x16945df88831166 0x1b84306860f1262 0x1fec3fe87bd12fe 0x1ffc3f487e7098a) (w 0x24d408289230cf2 0x1f9c2628649017e 0x248c33c87ff0fd2 0x41605f8935020a))) (q (q (w 0x2ee23f3cb6300f5 0x1fe4406880b020a 0x2fc49a86e10cf2 0x1804301806c817f) (w 0x1b860cb8376820b 0x1b8a4bccaa90ff1 0x15ac3f646e38c32 0x25fe0af83ec92f7)) (q (w 0x24ba3e8c80d0fa1 0x1ff43a94b638ae6 0x2ee6021812e8ea7 0x1f525dfc9790cf9) (w 0x28b42cb47d58fd2 0x2f0619d8982945b 0x28d25e1c4610969 0xe845234bc5903a)))) (q (q (q (w 0x17244cc8980978f 0x135c335832903e6 0x146c46980f115a6 0x107c1d088831166) (w 0x151c2a5892f0d16 0x1d743d4880b0d1e 0x207440d87fd101a 0x17541d0856b146a)) (q (w 0x13642a0892e8ebb 0x95c3058509090e 0x17fc2fb856b06e2 0x105c25484af0b4a) (w 0x183430789bb1262 0x2c04350480b9266 0x2f143fe87a91016 0xe843ae8923098a))) (q (q (w 0x22cc1da83b7011e 0xecc48485d51106 0xee449b86bf1266 0x135c284475d817e) (w 0xee43b489368f53 0x18dc2fb40bf817e 0x2fa405c4610b4a 0x19e43fd87fd103a)) (q (w 0x1d763ae80bf926a 0x199632e84a70cc9 0x27b23fdc1ad07e5 0x17f205fc0bf0eba) (w 0x10c096475d88c2 0x26660138a689303 0x2e9a4ddc47708c9 0x2745ce4a698046)))))) (q (q (q (q (q (w 0x7b601281ec973b 0x7ba0f5c02503d5 0x9c20841ef804a 0x105601384148823) (w 0x41a0f8c02503e1 0xdc1084107806a 0x40e01a81028423 0x265a080c0350201)) (q (w 0x2740d749978072 0x92e135824a835f 0x112023c033008d 0x27c16740458066) (w 0x39e01180e684d7 0x38a072c02301c9 0x28426940e38046 0x134605084d0859f))) (q (q (w 0x104a024c0330091 0xe42104413804e 0x134e05084d48843 0x2e8a26ac02714b5) (w 0x640204a5b84ee 0x131e04c84c68083 0x268201fc019007d 0x7c20649a18b4e)) (q (w 0x1076018841c881b 0x7ea0fec02f03f9 0xb407b402f805e 0x78600e81e081ef) (w 0x33a0fdc0970571 0x6c06640cf8036 0x69e04a81a6819b 0x267a15cc0970579)))) (q (q (q (w 0x25c15d42bd8b4a 0x267e2d38a5e8577 0x1bb235ac6bd0d69 0xbbc53346ed85de) (w 0x299e2728b0894bf 0x22584c03916f9 0x1b3400446cb8d96 0x2636780088d9b)) (q (w 0x162367c6e700b1 0x1bac02c46e58dca 0x1b9e379807a80b3 0x2b203dc6f500f5) (w 0x1bf405646eb8df2 0x2b637d80ac8de7 0x6ea0c4c7210311 0x1cb40dd46f58e56))) (q (q (w 0x1be63f9866c8377 0x6ea336c7f10cd9 0x1f0c3d641bb8fd2 0x1bf63e187b48df7) (w 0x1dba38cc77d0e31 0x1df437947218efa 0x6263be81888de7 0x1baa395c8190f5d)) (q (w 0x20343b546eb9032 0x1dae40687b08e5b 0x2b23b7c80d0fdd 0x1ff437a40ad8ffa) (w 0x19b63fe866c8deb 0x1cc2383c8050e0d 0x20143a04731900a 0x1dd640287748e83))))) (q (q (q (q (w 0x1d0a380c8070e01 0x201c3ce4743900e 0x1b7e3fa86de8efb 0x1c2a381c7f50e05) (w 0x1fd4397470b8fea 0x1b2e3fa86ca8e5f 0x1b3a366c7db0d99 0x1f6c37346cf8fb6)) (q (w 0x1c363db870c8dcf 0x1ea394c7b70e51 0x1dec004407b8f6e 0x1663bd80588013) (w 0x5201ac0350029 0x209c00a4087810e 0xa601480148ef7 0x52019c0330029))) (q (q (w 0xe400a4037806e 0x20e04180148073 0x52042c0850029 0x21a400a479d90ce) (w 0x1ebe44380148f5b 0x523d8c87b0029 0x21b400a47b590e2 0x1f0e43a80148f6f)) (q (w 0x523edc87f0029 0x225c00a47e99116 0x1fc644980148fdf 0x523f9c8770029) (w 0x223c00a47f59106 0x3e007808e802b 0x23a008c011011d 0xac020408f9056)))) (q (q (q (w 0xfe015803e8083 0xfa020c0930081 0x84023403f8126 0x1160108044808f) (w 0x296a024c0210091 0x5c3bd47fd804a 0xa641480288ef7 0x1e72019c0210065)) (q (w 0x20cc3d6479d9062 0x23e419808e8f5b 0x1ec23d7c8530f5d 0x20ec3da47b1908e) (w 0x1ede41b87b68f6b 0x1f6a3e1c83f0f85 0x215c3f447db9096 0x1fbe43187ee8fd3))) (q (q (w 0x1fca3f8c85f0fe1 0x213c3fa47f39086 0x5642d80148feb 0x1654402cb9b0ca5) (w 0x20362a58918900f 0x9ee2fb827b0bfd 0x145440cc5d30d15 0x20ae406868e904f)) (q (w 0x7aa429c41109ed 0xc54189885b8506 0x1b2434c0d910cf 0x21b6297855904f6) (w 0x182a438c1dd1351 0xc9243ac5f704f6 0xdc2e548778a0a 0x1a40a6487b8072))))))))) (q (q (q (q (q (q (q (q (w 0xd401b833490ff 0x286c43842f785ee 0x10ec2ef4883870a 0x21a2443c5c30b96) (w 0x1eba434c01305d6 0x37c094488b8a96 0xa0413a85f8911f 0x152c47d428184d6)) (q (w 0x224e3478691070a 0x1a5634a855710d9 0x21b617584e30ce9 0x225e27e816d09ed) (w 0x17fa415c8931055 0x242a52dc1cb08c6 0x1d7a5bec8d501e2 0x75412483250376))) (q (q (w 0x6ee16d859d03ea 0x7aa024c09b0091 0x2e6e189831905d2 0xba433a81c30621) (w 0x2e9e0cd81069747 0x17da5e2c19b0201 0x161a5e4c6550cae 0x16025e5c0870106)) (q (w 0x19d22c0c5850116 0x2f362d4858585d2 0x2f3e01280230629 0x1fa25e8c3a70d45) (w 0x2a6c4a24bd39536 0x2f5e0cb814c97ab 0x2f444878acd1219 0x2f6e2a5893897b3)))) (q (q (q (w 0x2f7604180870b05 0x9825efc5cf0b81 0x23425585ff04f6 0x97c08285f897c3) (w 0x2f9610585ca97c7 0x2f9e15482ad039d 0x24fa5f4c191035d 0xf41134beb8a96)) (q (w 0x65c0a74bed8696 0xd0c1a088c897df 0x23841a588cc97e3 0x3c42884bf197e2) (w 0x3841ce831297e7 0x130c25e897497eb 0x2fe612f8b8c97ef 0x129625284af0899))) (q (q (w 0x17ea5fdc54b1279 0xb6c190425184a2 0x15ac2b0893e97fb 0x237c19e88e097ff) (w 0xd041a388f29803 0x300e33d8c019802 0x256a602c4d90a19 0x1c8c0d34c078b42)) (q (w 0x301e2cf8c069813 0x23ea605c561125d 0x243c64c0d8ac2 0x260188495083a) (w 0x69c24ac6cf0e4d 0x69c50380f68f1b 0x281e0bb81350272 0x4ea607c76f1035))))) (q (q (q (q (w 0x4ee0bb80a902a6 0x1cac3e78a6b0bcd 0x2a3e2ce8a8e9823 0x22dc00780110f5d) (w 0x26404a8596916f 0x14542e986849827 0x305e262842c982b 0x1a2260cc7030dc9)) (q (w 0x173447f4c1b8a32 0x1a1a60fcacd183b 0x1e0c15d4c218b9a 0x33436687048f07) (w 0x308e1a3867a8d9b 0x30961d583a912e9 0x1082613c2b50ca1 0xe9c1914c298962))) (q (q (w 0x1ecc535835c9857 0x1314493476d8eda 0x6cc0fe4a6b9282 0x1642616c227044a) (w 0x15262a484bf897e 0x30be262860f0c91 0x273e33d89cf17a1 0x14aa58ec4c51639)) (q (w 0x23b21abc5eb06ae 0xc12295cacd1842 0x199c2d64c218eaa 0x30ce307895c9863) (w 0x26ea61ac6230b81 0x7742d94c378956 0x30ee3fc8a1d1873 0x2d5261ec4050b65)))) (q (q (q (w 0x16524c4c1dd1312 0x130c3244c3f834e 0x10be01e842e9883 0x17e2621c00f006d) (w 0x2fda622c5a904aa 0x311e3258649056a 0x3126609878d0b25 0x1642625c4250b2d)) (q (w 0xfec3b74c4d904a 0xa4c14c821e87f7 0x313e2ce89428533 0x31460498097044d) (w 0x314e17782f10fdd 0x98255cc6db1571 0x16841464c55838a 0x23f430788fe851b))) (q (q (w 0x31362b78c4c98af 0x1c8c1cf8151034d 0xfb41f887e704fe 0x1a7c2c881a10926) (w 0x1d4c43841518b26 0x27fa13fcb0b101e 0x27e440447238af2 0x26224ffcb0b13f3)) (q (w 0x69c2cb4989868e 0x1ef43928959104a 0x2a42864c59903a 0xe143484c5b89ba) (w 0x1d5c50b811a98bb 0x29c052850c98bf 0x3172631c0cd18c3 0x306c4354c65901e)))))) (q (q (q (q (q (w 0x408d4c679102 0x165a634c01b0032 0x2094635c5530f1a 0x165a636c56f189a) (w 0x25640d38c6f8972 0x7641834c718e4a 0x1c044b98c6318e7 0x145c4958c7118eb)) (q (w 0xc1c06184fa98ef 0xd1c49a84e103ba 0x151c2a9855518ee 0x204c4e687c102a2) (w 0x1d4c5128c5d1012 0xe8416a838518ca 0x224442e83a90756 0xd1446d856b1182))) (q (q (w 0xd3c4418347126a 0x31e60ee830698ef 0x31b64b98c6d12b1 0x1f9c07b849d0a21) (w 0x318406686ff0e0e 0x155463681d9060e 0x1f0434f81510aa6 0x204c3a98a25139a)) (q (w 0xd3c62e880f1012 0xeac1d082d5070a 0x21341d38c670752 0x220c1a2856b1162) (w 0x1c1e63183068dff 0x31b463881d90e02 0x1f040a885530aaa 0x204c3a98a25139a)))) (q (q (q (w 0x15ac62e880f1012 0x145444c883511a2 0xe141a786890a32 0xea41d583a105aa) (w 0x31dc37f834518ce 0xe145df41d99106 0x142405580f68dff 0x289424e80f78a22)) (q (w 0x1c263848c5912b2 0x23b262cca6f18b9 0x1442638c6150b9a 0x2894181842d021a) (w 0x1a7c40e87531672 0x15ac20d84b918e2 0x9b4295824c98ef 0x31c09e8363036a))) (q (q (w 0x26fc4e68b550606 0x317440788090ea6 0x2cda295c2d5070a 0x1d1429589930ea6) (w 0x31dc373807b0e3e 0x21bc44e82d5070a 0x44c288452b8ad6 0x207459c8a25085a)) (q (w 0x106c25c8c710d3e 0x154c25f41138ad6 0xd8c121861c897f 0x31c2cb813d098a) (w 0xc1a08ac2d5022a 0x12fc4b9811503be 0x26fc4e687c10d3e 0x203c40488130ea6))))) (q (q (q (q (w 0x20e416a838518ba 0x1b9c38f89590ad6 0x2274089807b0fba 0x1f042c9411390de) (w 0x2eec0d281159026 0x15ac29581130aaa 0x306c28a88c911ca 0x316447786870d12)) (q (w 0xeac1d481d911ce 0x306406641138a4a 0x90e5928a3483b3 0x443f8452b870a) (w 0x264e4f48c5c8e3f 0x443da4b559036 0x31c659286a29833 0x44e1c281130485))) (q (q (w 0x31de25c841b0859 0x44c63dc88311e1 0x5f4054813c98fb 0x252c60d88dc8153) (w 0x31f40bec347068a 0x44e08988f1126e 0x2c2c63eca3d0d45 0x32062a5856518ff)) (q (w 0x164c3f381551811 0x3012604cc13189a 0x306c46485930216 0xc0c33e88ef11ce) (w 0x1d4c5128a150f82 0x1594585880f1026 0xe1444188e90a96 0x542085c11305aa)))) (q (q (q (w 0x320e44288b517fe 0x1594458888102a1 0x204c4e687c11906 0xd3c5cf8b0b1012) (w 0x320e1d483ab0742 0x204c4e687c102a1 0x22444608b0b1012 0xeac1d0834f17f6)) (q (w 0xd14089856b0752 0x2352642c10b068e 0x304c0a84c879836 0xea41d583a1069e) (w 0x204c3e08809139a 0x319c643854b1616 0x44c641856b190a 0x31fa633c10b068a))) (q (q (w 0x24f46438bff173e 0xd1c1a28c671902 0x542633c10b0226 0x1594437889d0692) (w 0x444602486f91d2 0x23bc60d88c90b26 0x27343e088e710de 0x203c4048813144a)) (q (w 0x2c2c1d083ab0752 0x23a42a585651902 0x44c1a7810b18ce 0x23c45f5827e8217) (w 0x42c478893702fa 0x443e1410b8226 0x1342088c8a3001e 0x301c336411388ea))))))) (q (q (q (q (q (q (w 0x149c09c83590932 0x203c404872b0a52 0x9fe1c3869082fb 0xea4384886f92e6) (w 0x2f44351869f0756 0x1a3c2a985550ad6 0x29bc4508873107a 0x21bc4ac4c059202)) (q (w 0x21cc41e83a910df 0x35c0b84c079142 0x17e408281410106 0x144407486ed04c2) (w 0xfbc16282cb0222 0x2a342d288a3107e 0x18540d088fd11fe 0x122c513849d0c32))) (q (q (w 0x1a7c30686a30742 0x151c2a9886f1206 0x23cc1d583a90d1e 0x15ac5e886a3166e) (w 0x28544f48a210f82 0x19f43fc87f71002 0x20f446f8c050696 0x240c47c88a110e6)) (q (w 0x35e0858901069e 0x28541f7c6791201 0x42c06b886f903a 0x301616d8c2a81af) (w 0x1ec57287dd0c39 0x1a2428a8c4d11ee 0x1a1c1d583a9183e 0x1f042b586a30d3e)))) (q (q (q (w 0x2284439868f1026 0x6442c34c2b91f2 0x2e744ac8a650916 0xdfc1c383ed12e6) (w 0x209424e842c98cf 0x320e15b8aaa98ff 0x1ec4b987dd0c3a 0x2ce458c8c7f12b2)) (q (w 0x319c348880f1022 0x1a2428a88f7007a 0xea460f8c1b1196 0x1a7c34383a10756) (w 0x154c2aa856b0d46 0x20f446f8c2b0a8e 0x23e406b88a110e6 0x307260fc10b1206))) (q (q (w 0x1a2428a88f715ca 0x256260ec56b0d0e 0x309a615c3ab0752 0x23fc2628c678c2e) (w 0x316c0674c858b9a 0x3bc0d18189022e 0x1c0c6158c8512b2 0x31dc13f89730dca)) (q (w 0x1a2428a88f7007a 0x20f460d88cb0d0e 0x15ac47c88a110e6 0x1f0460e85530aaa) (w 0x2ce451289e91632 0x207c41088231686 0x35c60f881d1036 0x42c48188f911be))))) (q (q (q (q (w 0x22844398150819f 0x1f0455386a30742 0x224c4078813142a 0xd3c35183ab0752) (w 0x240447d85650a96 0x35e46f890112ca 0xea426c817d1055 0xd3c351869f0756)) (q (w 0x152c4508873107a 0x307208bc8fb0aca 0x35c08b88210f82 0x23e406788fb0a96) (w 0x2b5a067c10b1206 0x2a1a06bc7f91446 0x22b2085c2d50706 0x308a08bc417085a))) (q (q (w 0x33418240d781ae 0xac60b887c82a3 0x2c407141898062 0x83c2e5438382c2) (w 0x2a1e01e8c7e9047 0x2a9e2cb84710b25 0x2fdc61f4c17834e 0x307e0cb8542983b)) (q (w 0x19d261fc1350a51 0x32161778c7f8b52 0x165a643c3a71305 0x5662628ae502b2) (w 0x5dc0d384c30929 0x30fa24ac5930b22 0xbc433a4c3f8a9a 0x259449a4c8989ca)))) (q (q (q (w 0x323644188ee9917 0x1c243a98a2518e9 0x21741c282d518ca 0xeac34f88c11122) (w 0x154c2b586a30752 0x323419c83450aaa 0x31e2384cc5911de 0xeac44882d51812)) (q (w 0x1d4c3e086a30752 0x1c24585880f1026 0x32341a2856b070a 0x1c265aa8c5911de) (w 0x14f20bec4d902f9 0x10cc2084c09983e 0xb541c08c72983f 0x31ce25182ce8703))) (q (q (w 0x69a63ac1a312e9 0x31e6262859702b2 0x2062200c4010839 0x1e540c448198a36) (w 0x1eae28881898f56 0x1432646c3451105 0x13f407484051366 0x77418380c30256)) (q (w 0x31945a38753144a 0xe1416a88190092 0x26ce46c851909c2 0x30ac38081dd0e0d) (w 0x1eea383c38505aa 0x2e1a647cc131552 0x1f045728c9183ba 0x1542aa8bbb1026)))))) (q (q (q (q (q (w 0x30ac383858f00a2 0x3da028c385191e 0x2d1c0284707882e 0x18546328a250ea6) (w 0x1afc4d986a30d3e 0xd8c0e9824c80a3 0xb540aa8153060e 0x28843c7415580a6)) (q (w 0x21f4262842d0a22 0xac435888d1032 0x1afc0288031005a 0x14604c8bf68057) (w 0xe146468b250055 0x224a015c709019e 0x1a7a0e9c81b13d2 0xea440489cd02fa))) (q (q (w 0x152c6408b0b0756 0x223442c88bd1276 0x33c384802b0d7e 0x24943938c7882fb) (w 0x152c45a88270dce 0x204c3e083a90756 0x2542ca486b9126 0x55458749b38132)) (q (w 0x26cc61587430b26 0x1d4c4df87c110d6 0x224c40788091026 0x1c240158c8d070a) (w 0x1a8c1d483ab159a 0x5560be869f0c2a 0x13644078a250a25 0xb4442854b1616)))) (q (q (q (w 0x74c01581550062 0x74183402b8056 0xadc32541558036 0xae2b5802a82fb) (w 0x2ffa0e9c4db0a11 0x1854499474389c2 0x21ae2aa8553184a 0x307457280551921)) (q (w 0x30ac373858f0e4e 0xea41d589330c2a 0x21ac34f82d502aa 0x203c3a98155168e) (w 0x273434f82d5070a 0x204c3e088b11012 0x1c04631405598ba 0xe0449986151856))) (q (q (w 0x28943a9805500a6 0x20244e6869f101e 0x32344408c5d1162 0x556364830280ab) (w 0x15635f856b00a9 0x14aa1c0c6c91615 0x1c24067802b00aa 0xbc417782f68057)) (q (w 0x2b3447585a50cea 0x2c9427088ed1076 0xe841a7854b11d2 0x239202ac3a711c2) (w 0x204c3e08ae5104e 0x23b41c280551616 0x1c2406786bf0ad6 0xac473852b0056))))) (q (q (q (q (w 0x15663086cc8057 0x262217bc41903a5 0x138427d452b870a 0x2c2a364c54717d6) (w 0x2bdc2ca46cd822a 0x24b43a18ae48b2b 0x146441386c909fa 0xc1c20280c3126e)) (q (w 0x2d1c3a987c11872 0x774348880f1026 0xd1446e86bf1292 0xe14295894b18f6) (w 0x33c16a802b11e2 0x14fc1c184fe8d93 0x1c0623b84108dcf 0x43c112470989ee))) (q (q (w 0x16942e181f30a22 0x289c30c849d11fa 0x9fc612486b8c1a 0x88c13787829127) (w 0x170c0f98511021e 0x127443588fd0b4a 0x173c4498a270c32 0x27c430683a90c8a)) (q (w 0x154c3fb8a210ffe 0x2cdc3fc89e90d1e 0x20043e08873142a 0x1e0e41e88a10cf6) (w 0x21ec62182f116ed 0x16942e1820d041e 0x20fc245861911fa 0x21ae2e7860d1146)))) (q (q (q (w 0xaec02980571125 0x1d1c39a803f185a 0x21ac3f386f10dba 0x19144508873107a) (w 0xe9c47983a90756 0x27c43c188cb11ee 0x19ec3fc87ff13d2 0x31b202bc8f71202)) (q (w 0x1a3c2a986dd84fe 0x28544f487c1166e 0xd2c33c87f91002 0x2284439883d00ae) (w 0x1a7c1d483ab1202 0x237c1f787f7139a 0xeac5438c0680af 0x12fc34f87ff0f2a))) (q (q (w 0x1fdc4e687f913d2 0x20043e08a15166e 0x2cdc25f86dd0cf2 0x28544f489cd0f82) (w 0x19e43fc87f71002 0x21cc41e88df00ae 0xea41d589011142 0x21bc35140578ad6)) (q (w 0x33c360856b00ae 0x164202bc6c91206 0x209c47c43ef8f92 0x12fc54246dd91ee) (w 0x30923c1c7bd166e 0x9fc34785530aaa 0x21cc4508615107a 0x21ae15b86528f93)))))))) (q (q (q (q (q (q (q (w 0x1f040ac84bf184a 0x1f2440888131632 0x13144508873107a 0x15c47f86dd0c2a) (w 0x1f26364890311be 0x13143e48b010d3d 0x240c02b88ff0dba 0xcac08347c98d92)) (q (w 0x105c09685cb0172 0x232c28886750a32 0x5cc0d1817709c2 0x6843f388f911f6) (w 0x12fc2cb8a850a96 0x21cc41e815915ca 0xcae2d284c51142 0x12fc2cb855518e9))) (q (q (w 0x23f2437c4c515ca 0x185c30786150656 0x207451286dd0c1a 0x27a413f88210f82) (w 0x192447f86a31036 0x1f24351881f1632 0x1b7421184c50092 0x1b2447f80571206)) (q (w 0x15541c486928657 0x1f262a9868e8dbb 0x21ce13f86dd150a 0x1b24481856b0655) (w 0x15e06780570d7e 0x33e20b85df0b81 0x89c111828f0575 0xcae30786a0844f)))) (q (q (q (w 0x3142383c70b0e0d 0x185c350489383ba 0x19421d4c3a91313 0x1be2328c099012e) (w 0x167433646f98f96 0x2a6c4e18acc9367 0x301e0ee8abe97ef 0x1b6a60ec4a90841)) (q (w 0x2d1c6034c63851a 0x1c86390881498cb 0x2056404872b0a4d 0x31d62a785511849) (w 0x31e604c80970ca5 0xd4c4dc8c5f1069 0x2c4a00cc01b0032 0x9321a9c6150836))) (q (q (w 0x1a7a0dac1b504da 0x9c280424d8aea 0x188c2e1426d8046 0x26e600880348aeb) (w 0x143a589c2090475 0xc9262fc4db0832 0x256263dc323052e 0x1fa2646c49b030e)) (q (w 0x25cc6464c8f8b4e 0x16243244c8d8062 0x168416b876e9923 0x32561c586909927) (w 0x103261ac5a51869 0x19a41804c9788d6 0x2d1c3a985ad1933 0x167437c8c069937))))) (q (q (q (q (w 0x327650e87e28df3 0x19d405982f30071 0x19244e4867a993f 0x2cd60788b349943) (w 0x9e61bb827906f9 0x2fca651c0f111b9 0x2d1c2d54ca58ad2 0x19c3044ca7901e)) (q (w 0x37c1894ca980d2 0x32b60ef8abe9957 0x840d580fd024d 0x12ac2a14caf8046) (w 0x32ce0d085929963 0x213a65ac6db1011 0x32e63398cb796be 0x119404781950a89))) (q (q (w 0x1ac431986311977 0x19cc0328995143e 0x18fc3208cba932b 0x218c35686b10c6a) (w 0x19cc032855f0ad6 0x1a0c2e680151622 0x287e425800d0016 0x2c3158b110029)) (q (w 0x2d442a24cbb801a 0x22c2be84a90d6e 0x2c65d85c10842 0x212c339867100c2) (w 0x1f0c3f6884296a3 0x15140a682e705da 0x108404584af0952 0x170c2e081f3082e)))) (q (q (q (w 0x19c4030800d0016 0x28fc5584cbb8ce6 0x218c65d860d197b 0x14643db8a1f16a2) (w 0x2da428a800b001a 0x1942ad86730aba 0x287e65c854700c2 0x26525a0c3b91681)) (q (w 0x183459f49958d72 0x1a3c4088b190c92 0x218c4ca8015098a 0x212c50f855f0ad6) (w 0x156c2ae8b690a2a 0x18400680650016 0x265665c85470ce6 0x1aba50fc5d30841))) (q (q (w 0x31cc2274b3f8c6a 0x286c1814b518896 0x167c2d0896e9437 0x171c317821096d3) (w 0x151c65b4c738b82 0x32e6166823e996f 0x32ee0ce819706f1 0x32e265fc1dd1581)) (q (w 0x2b0265cc021004a 0xd1c660c1dd0b3a 0x33160bc89749987 0x32da663c1a50b31) (w 0x9742fc4cc98ce6 0x2cdc66285929997 0x20a400b869d0536 0x2edc3504cc59062)))))) (q (q (q (q (q (w 0x333e4ac8ccd875a 0x1a42668c5f106f1 0x33245384cd394de 0x3400589950fe2) (w 0x332616082b0932b 0x3c408c4cd5840e 0xd4e2bc835299af 0x1a7a66cc127106d)) (q (w 0x2e0266dc6150ade 0x157c35b4b818756 0x337e26c87ae99bb 0x2c2a3853d1115) (w 0xe441ba4ce1801a 0x339631f808e99c7 0x265419e8bcf107d 0x33a61bf8bbe99cf))) (q (q (w 0x3392675c4d70ce9 0x1b6c3fb4ce58c82 0x2c2bf8cde99db 0x33845384cdf801a) (w 0x1fc4032863508ca 0x3400586b10d76 0x337c26b83c30116 0x26545e74cdf99ca)) (q (w 0x18d437c8856979f 0x2c5e787c305a6 0x27b441d4857801a 0x215e35d885719c3) (w 0x2c006888b15f1 0x19d42cd876e99df 0x19fc3fc82d3132a 0x3400587f1067a)))) (q (q (q (w 0x33c42708cee99e3 0x2c42b87f1067a 0x166c33a4857801a 0x337c42b884e99df) (w 0x1dcc1c748579086 0x2f3c41f47738d9e 0x33c64b4832499bf 0xc3a42bc85719bd)) (q (w 0x9435b86ad07b2 0x222a679c9950046 0x1fd457c854714ca 0x1aec4a687f1067a) (w 0x1adc35683b90786 0x20cc031806100ca 0x340058cf30f86 0x222c2708b5e9067))) (q (q (w 0x2c2c4a6c7f50a8e 0x1432679c00d0016 0x306c4274cf581ea 0xcf419d885f106e) (w 0x215c419884299ef 0x254e2ce89529067 0x1aba67cc6bb0d5d 0x32dc57c4cfb90ae)) (q (w 0x2b4c1f28cd899fb 0x8429b8ba706ee 0x28842af89950046 0x1ec467e84d70fee) (w 0x19ec3fc89e919e6 0x339c67d8bcf0f86 0x210c42b8cf90fe2 0x2e9e419800b001a))))) (q (q (q (q (w 0x222c56ccad906ed 0x33cc3d88ba717de 0x1f0c33d87f913d2 0x33e43f88ce7179e) (w 0x215c421899500c2 0x2e9e005800d1066 0x27da5f7c3f708b1 0x2b8433683210b36)) (q (w 0x20c441480170eda 0x19b45a6476d85b6 0x1db43f48be10b36 0xb6c2af8cf7070a) (w 0x136444584af108e 0x2c006857d0f5e 0x1db418a883e8edb 0xee41e083c3011e))) (q (q (w 0x20cc5d383a10d52 0x2654011802510ae 0x13843fa476d9086 0x27fc006800b196e) (w 0x2f3c3e18c810f5e 0x210c1d3800d0016 0x20ce3b68863108e 0x215e09581ab020d)) (q (w 0x14a41d0813106ed 0x13fa4ffc5650d46 0xcf457c4b4d89c2 0x25a45444ba79086) (w 0x25325f0c67d0fee 0x143a4a6c00d0016 0xc8a640c67d15aa 0x2e9a65bc3af01da)))) (q (q (q (w 0x11cc3474ba7929a 0x6143514cd99872 0x1f9a0c2c3af0646 0x8442e54ce78c32) (w 0x33de30789a299e7 0x2e9c41f8391062d 0x20cc4ca8023004a 0x17662ec8cb8907f)) (q (w 0x2e9e19289690f71 0x2a9608d8aa50649 0x13f413684e10ab5 0x184013802300ca) (w 0x33840ee8ab6804f 0x265434186750b36 0x7cc5d38ae480cb 0x942ec823b002a))) (q (q (w 0x156e010800d0016 0x317c05381f512b5 0xc9463d8c770a1a 0x2ce4512811b196e) (w 0x20a400b8b4315c2 0xf42b580f11062 0x2ac41c58cc4814f 0x12fc6268693146a)) (q (w 0x29c3de880f103a 0x13a4032855b0f6a 0x145442582d30a8e 0x1edc19d856b01e2) (w 0x1cf43e180270a32 0x196006800b004a 0x2074349837f13fd 0x1e9c51289e90ed6))))))) (q (q (q (q (q (q (w 0x138428687af1116 0x15ac0328b5f09ae 0x9c28c87b701e2 0x1db443189950fea) (w 0x20cc41f885f1086 0x2b4a032c00d0016 0x175434540a78ac2 0x156e2cf86ca89d3)) (q (w 0x17662bc841b0a11 0x1db612e83cb06f9 0x170a419c25d06f9 0xf2435b483f8ba2) (w 0x1adc32a86b09087 0x5e40bd86a28cab 0x18ec2be86b682f3 0x14f425985f693ff))) (q (q (w 0xefc51a886296bf 0x32e60328ba78742 0x94662c5d51625 0x17da670c0650042) (w 0x9a67dc4610c4e 0x338441d4cfd8a32 0x1f0c67e87b7068a 0x33fe006800b179e)) (q (w 0x26545c289651971 0x1f0c1a3883b00ca 0x1fd467f87f1179e 0x143265cc00d0016) (w 0x143267fc4d90ac2 0x3a43a74d018ae6 0x9ac09183e88e9f 0xcbc063820f106e)))) (q (q (q (w 0xecc10e896f04da 0x2be43d88a850a8e 0x18c00b8385192a 0x1944ca88311052) (w 0x340058bcf0f86 0xc04182815b06fe 0x101c20586690b42 0x288c4f485b30b5a)) (q (w 0x2f3c3e181dd0426 0x1a043fc8a1d0fea 0x9b6006800b1972 0x20de203859f0b5d) (w 0x105c4b780a50a1d 0x1fa40ad8c35150a 0x16842ce8301060a 0x5c00586670cd2))) (q (q (w 0x32544188829001a 0x20dc61c840b0b5a 0x288c4f48a1d03ba 0x1a043fb8a210ff2) (w 0x337c425826d1972 0x9b4589883a84db 0x9b60328021004a 0x1aec672818d07e1)) (q (w 0x337c5c9886299bf 0x183403289950662 0x17045128a8a99bf 0x1a3c2cd8667101e) (w 0x3a40ee894d156e 0xcbc107826b19be 0x8741d98063132a 0x32e400a88830f62))))) (q (q (q (q (w 0x2f3c3e18ce10f6a 0x26b4005800d00ca 0x9b6425826d10be 0xcbc19983bd0201) (w 0x1944ca800b129b 0xfc42e6826a99bf 0x4041968089031a 0x339603280630016)) (q (w 0xcc442383bf0d91 0x338466f8ce5043a 0x1fd467e80270d06 0x340058bcf0f86) (w 0x9e1368065132a 0x26545d3cba70661 0x1a043fb89cd00ca 0x2c01387f11972))) (q (q (w 0x13646804ce1801a 0xfa4117883a99cb 0x184423839f10e2 0x2f3c3e18cb900c6) (w 0x1ada030c00d0016 0x151c56c40638b72 0x218c67287af14ca 0x64c0c6806100c6)) (q (w 0x3a40808bc5065a 0x1944ca8cdf19c2 0x28843fc8a2313d2 0x32e413686810fee) (w 0x3400580270fe2 0x1c140eb815080c3 0x1b3c33584dd12de 0x2eec2868783097e)))) (q (q (q (w 0x20a400b8c950ad6 0x317c0848cb91062 0x1941df806282a3 0x15f4107808e80c7) (w 0x33fc3d7806300ca 0x54443183bf065e 0x27a450a884b132a 0x1fdc51087f91446)) (q (w 0x9b434088010f82 0x1fc45e787c31972 0x32bc006800b004e 0x2e9a030c06100ca) (w 0x1944ca806101d2 0x1fc434087f7139a 0x32e4006800b004e 0x945894027909e))) (q (q (w 0x1032010c0650042 0x30e402c859f0f0a 0x1f0c64a8cd9197e 0x57450e89e9061e) (w 0x2be45df87f906fe 0x8c00b80250d02 0x108c65c89951062 0x3400587b5004e)) (q (w 0x217c413884e8017 0x82005c0270016 0x2e013800b0bae 0x15a006c3bf1709) (w 0x15dc35140178d36 0x8e2a886928043 0x332a012c1930201 0x26a2013c5a50c72)))))) (w 0xefc19a40618702 0xc7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(4,22670015768712770910044164),(5,133),(6,140200014921897),(7,927837191354343568),(8,927837191689978000),(10,131952268165232),(11,98967321829435),(12,5608350661152870907909),(16,1720444882751307807),(17,208913316675613),(18,85222352937106),(19,129758144192687),(20,10872832007),(21,9371756729744878952501),(23,1324083581899038754),(25,10872832137),(26,89070576484484),(27,91820093751428),(28,109412279795844),(31,145140366901257),(32,145140367032329),(34,92369178460297),(35,109961364504713),(36,13423149193),(40,279798931323641768027426439172),(42,6936816837124787464834019722575876),(43,139650057699387),(44,15089778950057228369924),(48,414363605069635620),(49,140200014823574),(61,14942214005766452543494),(65,89071113355396),(66,96218140262532),(67,113810326306948),(83,1540281105843150873),(84,1270064574820999191),(86,127242468005662085500534803),(95,14228611241),(102,1243008891927830546),(103,74962256325243358967824455),(107,4464364296557258154004),(113,810733705035423890),(114,954848893111279762),(115,954862087519248530),(123,103373414390132628451999768),(128,86871620378770),(129,100065759912082),(130,8892398125842777112708),(131,100066162565266),(133,11363460092572981239833),(136,927840490963058740),(137,114912791191752),(138,209463274078240),(139,12101964941685715771400),(157,1270046982970499095),(170,14056689230934203318292),(172,1585329197550215197),(188,210015244001311),(190,1657386792661655593),(194,115463853326510728799469599),(196,188579666862087),(211,1297054836638056472),(215,88521290514584),(218,1342130966160039973),(221,32340942642723846604742678),(233,188022797156419),(236,188180185188519328770460614660),(240,10773132750418941878306),(245,94569275629730),(246,98967322140834),(247,98967590576290),(248,98967590600869),(253,1369121227842879528),(254,1324087980348203042),(264,819750800968704162),(267,128657424261157),(270,12550856854),(275,752757008528485587979675664392),(289,8523333692),(293,1342104578082299938),(294,1720444884026613839),(296,8781713157803979694253),(309,1080961229026328744),(316,855786745484386458),(317,1071985919098699949),(319,25501851693),(320,72544330885527005354639528),(326,1769969080590188548),(332,10920972421984172711972),(348,1369155862660481064),(349,1369155862660497452),(350,132506923385002),(359,131955422773452),(379,188022797180995),(388,140200014946454),(405,1720444884228071486),(425,572019280586596425),(427,60154584787939097284918159525682847803),(449,98966449619093),(468,1720444884227678255),(503,6308986960),(509,1878046129221296178),(512,1468227909583437895),(518,1459208065542299714),(520,13691846853),(521,14228717765),(522,14228750533),(526,1468216364308684866),(528,13826064583),(533,15089787958356128956422),(535,12101424440460393652249),(576,9445818464106941358256),(583,1477224113386323976),(586,58488323959582045349467637315474161668),(594,8560293671679284551816),(607,193520355352649),(611,12396716465226540220488),(616,114912791199944),(617,131955422773448),(618,14832795845),(627,119860996235427),(628,16711876777),(661,66524413337641),(676,1585318751988457545),(685,14647160669581399343108),(698,1085496718383661222),(704,17047478490),(706,124258908283043),(711,3219781),(714,1715923141249335328),(748,1540300897052647497),(762,71032767638504118662086810),(770,16108069098),(771,69826572566576),(808,202317723713553),(810,1148550411768807614),(818,9445818463007429746864),(822,231453774987314),(842,589330491430676115860351524996),(858,140203907596463),(865,990912328639266911),(866,16711917713),(867,14499438098204019703812),(868,1144013272673378357),(869,14647012050793696116740),(870,423388946467561504),(871,14794631044877875544068),(872,1085471976418779296),(873,3394471156330082484260),(874,1540282755714572313),(875,202866204311632),(876,14351940706808008589316),(877,227055728476210),(878,25501851677),(879,3252489),(880,8228103644170304241823),(881,63140905940658197167665842912078381060),(882,14610163604140780027908),(883,549711876443420933127109247128),(884,14942204997467551956996),(885,124824616366432827151122451),(886,104465886896278),(887,12987363615186629656656),(888,14610172612439680614406),(889,130869245464505973024653331),(890,127243058301481241373081635),(891,11437233557518980358191),(892,481930243662561321),(893,3514711),(894,3514715),(895,66524413362229),(896,13624737989),(897,3252501),(899,119998506065966369440251928),(900,8117540287063797620936),(901,3252503),(902,3318039),(905,62129789698128),(907,421962763783874777717572759236214157082628),(908,3547417),(909,3186971),(910,2916357),(911,74961001658378583547183224),(912,3121467),(913,1720563082667376719),(916,3318049),(917,3383643),(918,3416379),(919,3252517),(920,3186983),(922,3252519),(925,3449129),(926,12550840484),(928,3186987),(929,139652272644191),(935,100617259638807),(936,3252549),(937,3449141),(938,2924853),(940,188188649182078809048271159300),(942,8707921672962852905130),(945,3113051),(948,25637150847),(949,3416411),(950,9408897926320587399322),(951,229254751731762),(953,188185324230183448801647394820),(954,3187007),(955,193137688850243785514731831302),(957,10872832005),(958,3219787),(960,230281935174479653866211246084),(961,126951526156315762056364036),(963,25503154388),(965,3252551),(966,188180185373013794954013704196),(969,12148170897),(970,3481929),(971,190221686366234),(973,3187019),(974,10872832017),(978,579413369298807706251911594146),(980,188030649090118),(981,7379206587923457818631),(982,10872832145),(983,119857640259674),(984,102265454215226),(986,92369849565224),(987,89070643593240),(992,3514721),(993,98966919331892),(995,1153061708312854623),(996,3113037),(997,3481957),(999,3383659),(1000,3416427),(1002,3481963),(1003,3187055),(1005,109962035609672),(1011,14351918195407746891782),(1012,128653733281898),(1014,3468303168071438483481),(1015,139648849559678),(1016,136350314676344),(1017,100066430959670),(1018,14228406418),(1021,1153024870512304281),(1022,12080996517),(1026,194071386259504),(1027,4169387549606235471904),(1029,129758144454863),(1030,119859250438202),(1034,14056842373115293614154),(1035,3137905),(1036,16711753881),(1041,1071980969417171119),(1042,210015244394575),(1043,16711852233),(1045,208921840533684),(1046,1121513417351569553),(1049,8670825501388973662362),(1051,195717969240100),(1055,1085498367247982758),(1057,1148548761762881719),(1065,8117540287063797629128),(1067,65288709599196468290404488),(1069,103915124465826),(1075,815249400364548244),(1076,117110136438931),(1077,1657386790648389673),(1078,124259109609619),(1079,479136349876861461947115259306474276438020),(1080,1387141124581662761),(1081,1747605566588583940),(1082,8855509141299683492042),(1083,93694813499436360385576998),(1085,1071980967000948868),(1087,923340188796805266),(1089,32439351549993),(1091,74962256325243360108675238),(1093,119857640259677),(1095,7969952806079697199254),(1097,1333096279584350225),(1099,972894631594852509),(1115,981897980142665818),(1190,824256599484989586),(1191,7969952822025031950489),(1192,815249400431665300),(1193,544994384287301682),(1194,3121509),(1195,6577422404),(1196,14462598659850004201478),(1197,1582191371073917402547305542893572),(1198,1720444884026351671),(1199,104466155479194),(1200,9408897944465281007823),(1201,116558433542167),(1202,3137657),(1203,2809977),(1204,3383607),(1205,3088695),(1206,1541626551262151142884897198227460),(1207,14351864145614343290884),(1208,188181697009966716149051817988),(1209,14499483139698522718212),(1210,1582216129875072045039775274549252),(1211,589330491430522965431245996164),(1212,3088444),(1213,4685788276936268890137),(1214,15772303538),(1215,1153025970829238427),(1216,7969898756287098986646),(1217,11437260579666835947545),(1218,855787295844130979),(1219,8191345281055680061587),(1220,1720444884227702831),(1221,3088741),(1222,8191345281054270775475),(1223,8744747603266966757530),(1224,193522569969696),(1225,27984879669),(1227,1076469725167599760),(1228,14228742341),(1229,3121515),(1230,199018987479114),(1231,132506721837219),(1232,136902486597795),(1233,199018987479082),(1234,1071985917487964323),(1235,2711877),(1237,100617462005910),(1238,16712081640),(1239,38387453335714659312222246),(1240,3137879),(1241,231454378967090),(1242,19932323896),(1243,3514697),(1244,62266099888742817472839812),(1245,128656686538949),(1246,1148550409621127334),(1247,3383611),(1248,12282388625),(1249,3137893),(1250,25502113852),(1251,3023129),(1252,3088753),(1253,23958855736),(1254,3383679),(1255,4686017981958144327735),(1256,210015244214327),(1257,572023680512278584),(1258,3219739),(1259,4464382312605236477988),(1260,1153054008375845024),(1261,4464364289959383040008),(1262,104465887043734),(1263,210015244476478),(1264,140200283381914),(1265,17114800360),(1266,27985150012),(1267,27985141820),(1268,3416445),(1269,66526627987512),(1270,17181909161),(1271,8080529691030267969683),(1272,3481897),(1273,193528073011232),(1274,210564060921904),(1275,130857051930663),(1276,25569517630),(1277,1153054008510062752),(1278,1720444884227965007),(1279,1148547112294277310),(1280,69827109044280),(1281,1585329197550215200),(1282,1607829052335882248),(1283,27505239355246035083657239),(1284,3440700),(1285,855787295844245658),(1286,210015244378174),(1287,136903694819497),(1288,231455318270005),(1289,25569468472),(1290,3449209),(1291,3514649),(1292,3088665),(1293,270246767524986900),(1294,3416421),(1295,136904835711175),(1296,3383639),(1297,3416373),(1298,3449175),(1299,1720568580225490976),(1300,3088737),(1301,927846537807249552),(1302,210562785607712),(1303,100617462030486),(1304,69827109437502),(1305,140754602934479),(1306,25636626494),(1307,210562785624134),(1308,2924855),(1309,8892402629995650220201),(1310,3137917),(1311,3137628),(1312,1076430138050854968),(1313,3448953),(1314,69827109306430),(1315,8523817022),(1316,3407993),(1317,1603410124768157817),(1318,2924665),(1319,1085498367248244902),(1320,1071984269831299273),(1321,140754602934455),(1322,77380661380308926490812592),(1323,9445818460806728736944),(1324,15705251985),(1325,589330491430653589614870552739),(1326,1071984269831037091),(1327,824258248819630228),(1328,1044935730676441224),(1329,1117025214779031651),(1330,999920078253891738),(1331,70730351788226115544768659),(1332,116560313409685),(1333,1080992566852010065),(1334,277332120402480537225142599686),(1335,3121273),(1336,991324),(1337,140204444147857),(1338,140204444205201),(1339,3416156),(1340,3088476),(1341,8597088041596466176025),(1342,1044914836263608345),(1343,9445881487010913714336),(1344,206716306628633),(1345,25234964625),(1346,14315015698961427202052),(1347,945885326617211867331729629209),(1348,11437233557518980268057),(1349,188029843685398),(1350,3113149),(1351,140203773296739),(1352,195719647043657),(1353,62129789599804),(1354,104465417109565),(1355,153826075057111709574152350216366183202820),(1356,100616656683153),(1357,23891632196),(1358,210019539738718),(1359,99517749035069),(1360,103366375415956),(1361,3615985221895981555737),(1362,138665908974827849842021269512),(1363,193520355352608),(1364,3416124),(1365,202317723410480),(1366,202317723713609),(1367,103366375415972),(1368,25636626542),(1369,210015244656747),(1370,28253634596),(1371,6577422372),(1372,53881573097508),(1373,25703497764),(1374,70730351788228314702381210),(1375,23891632164),(1376,66527030607908),(1377,1071980969417171107),(1378,8120975396),(1379,8121049124),(1380,8080624266071344644251),(1381,1585318751249883161),(1382,1720444884228071518),(1383,115460667646115),(1384,1585329197416144969),(1385,1540282755110592537),(1386,3088727),(1387,11363446580124630458388),(1389,7969714098256009560088),(1390,9150512897751291920504),(1391,130857723322570),(1392,3449143),(1393,3137847),(1394,1585329197550370889),(1395,2891897),(1396,544997683627786313),(1397,9445854494553630441648),(1398,69827109437534),(1399,72241988714110318246510746),(1400,7969930299079226622021),(1401,140754602672239),(1402,855787295844262058),(1403,3121505),(1404,8120926264),(1405,69826371108956),(1406,25703448636),(1407,7969952806079697199240),(1408,210564060921936),(1409,140202699358353),(1410,11437841596245636210738),(1411,188026622558290),(1412,8892393620596835541168),(1413,208913383776309),(1414,124258908299445),(1415,193132549993065123368197554182),(1416,62128715956297),(1418,1603421671117234321),(1419,69826572419145),(1420,3481969),(1421,188029843783762),(1422,572019282264440905),(1423,1071984269830987939),(1424,1810553),(1425,207266465562718),(1426,3137596),(1427,140754603040990),(1428,837767947586076827),(1429,102266595139729),(1430,1153024870512328767),(1431,140203907727582),(1432,3547447),(1433,959370086871089299),(1434,14056698238133592277017),(1435,28186492957),(1436,3449161),(1437,233653805105232),(1438,16712081624),(1439,140754603040958),(1440,140204444467387),(1441,3449113),(1442,188574767890526),(1443,3449189),(1444,140204444573918),(1445,124258908332215),(1446,990912328840544404),(1447,136904768659657),(1448,72544109439017634902868104),(1449,9408681751339450286230),(1450,25703178293),(1451,18611443550921692742165749514184556548),(1452,1810577),(1453,17114734814),(1454,140203706269883),(1455,584378731273521082861757259978),(1456,8043757814362546061384),(1457,119860995547231),(1458,102266795630643),(1459,140754200436905),(1460,1751954682080706564),(1461,140754603065519),(1462,140754603090095),(1463,1153061708312830127),(1464,1153061708514156719),(1465,12986931216838931570757),(1466,855784546461016217),(1467,100617260621977),(1468,64079746962660932944281732),(1469,1157529020365422758),(1470,981884784526180375),(1471,4685981961958627696695),(1472,210015244214303),(1473,210015244181535),(1474,104465887019177),(1475,13135540988546742779908),(1476,3187015),(1477,130857454813255),(1478,4827795385798881102874204657811588),(1479,104465886920727),(1480,3121521),(1481,69826572566601),(1482,62129789435952),(1483,104466155495593),(1484,14631469139),(1485,846776247292067988),(1486,10805797016),(1487,14631469149),(1488,7416352313939464470676),(1489,115461338865827),(1490,8670825501939333480611),(1492,188029843783702),(1493,140203504943294),(1494,188022797328454),(1495,7010609527555859259557),(1496,188025011920966),(1497,1724930339832782873),(1498,130857655910566),(1499,11437481256048577101871),(1500,7969898756287098986644),(1501,25501802525),(1502,110629847080983237082071076),(1503,8120664120),(1504,11437260579116945915929),(1505,71939757236704607144108230),(1506,122605748281490),(1507,12818833529),(1508,9482711950605160300746),(1509,1144036911771435140),(1510,129206710608035),(1512,1720444882952609847),(1513,1603410121077178436),(1514,1603421121025130564),(1515,1004404981955256466),(1516,115461271264294843655635003),(1517,128657491050589),(1518,1004422574543880324),(1519,1085498367248244934),(1520,4464364297656769757209),(1521,4888650044971483086125671260487812),(1522,1071980969417105571),(1523,8818561578617231671459),(1524,122606352302232),(1525,139652607492189),(1526,89464975092337560468619289),(1527,12175256455500821782597),(1528,819747501359702073),(1529,1540282754305286169),(1530,117110136520861),(1531,572019282264440900),(1532,4827795385798881102874204188049540),(1533,136354072559709),(1534,11437260581316170539046),(1535,17047437407),(1536,819754099503210553),(1537,1693453527530406009),(1538,11437553315291949621270),(1539,195720250826793),(1540,990912328639266975),(1541,14631469151),(1542,119858847801396),(1543,210563054059570),(1544,4605253625518431244175993409098500064176816132),(1545,23623090193),(1546,140754200207561),(1547,106396097874054522259865624),(1548,62266099933782662037241896),(1549,140754200207513),(1550,13624737991),(1551,128106796474565),(1552,13171227499348166475796),(1553,206716306628649),(1554,21103076649220553042591711637287256068),(1555,13577312605486631477289),(1556,16040657095),(1557,118479416146543790858043398),(1558,732949361370965355011336642568),(1559,1657394489444884553),(1560,23891435556),(1561,14093884491596361588791),(1562,132506923630790),(1563,128657827389637),(1564,195717633581097),(1565,207262505672745),(1566,23892369444),(1567,12765570287405265018909),(1568,202317723713613),(1569,62266099929281262238433412),(1570,1071986469458256035),(1571,61146779990751451131900589638261194756),(1572,7139640941020871595131666516082692),(1573,12986931206393436872736),(1574,1720568580225597519),(1575,136355146301539),(1576,1333096278779002897),(1577,139650259116158),(1578,837765199746654375),(1579,8855491096657959706676),(1580,8120655925),(1581,188022796804115),(1582,25501851701),(1584,188022796754963),(1585,124836090385375056439066628),(1586,231454378729513),(1587,13577375657530682105897),(1588,153935386189829),(1589,58487938591320069111708987278722465796),(1590,4259921471595009711509078536024762669326188548),(1591,1585318751183118368),(1592,69825297104956),(1593,72846340938953988660068514),(1594,21103380922507342615674549332615413764),(1595,180325209153544),(1596,24696987665),(1597,11437233557518980341782),(1598,209465488687166),(1599,129206710583459),(1600,544980639586648086),(1601,1657386790178627625),(1602,129206710624419),(1603,93696436758871651297673241),(1604,124259512279187),(1605,25704726740),(1606,1927017100693637863179502787624964),(1607,128658095358058),(1608,1657386792662065245),(1609,229253677752355),(1610,25501802541),(1611,1459207515786485826),(1612,11363640238757300838436),(1613,1896048432230342692),(1614,3023205),(1615,8338874186652422676612),(1616,544997684701429816),(1617,1143997876691984407),(1618,1540274507968077849),(1619,25569280068),(1620,15906717853),(1621,959370086871089305),(1622,195720250826797),(1624,8228238769203099328666),(1625,193524851785820),(1626,209463542431794),(1627,93696436745360302324047897),(1629,1004406083547381919),(1630,8523726940),(1631,544989434740121641),(1632,544994382542446633),(1633,66527634563113),(1634,1121496923871936648),(1635,1585317651738239001),(1636,8781505959233624285350),(1638,115463853326510728799469615),(1639,533626228256691677921618624800606904254470),(1640,71637525696216612669448346),(1641,991292),(1642,1071961176664260777),(1643,10330428913095199105044),(1644,1711563576638349353),(1645,210015244656719),(1646,140203706007647),(1649,855786745685754026),(1650,188025011920918),(1651,963155738054457713162245505030),(1652,12684566584),(1653,15168061523),(1654,207264519176242),(1655,14094319715),(1656,15237262836703147900950),(1657,71939425087204546068152482),(1658,1540282755110592543),(1659,1630372891680661546),(1660,140204444598462),(1661,8892393622247847977167),(1663,22951976982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474167,get4 s2474167 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474167 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1960eb82d70609 0xb543f98b530f61 0xdc01a82d105a6 0xecc5cb408f8016) (w 0x76c0ea896c82a3 0x14340bd8118845f 0x126c286411981de 0x188c2e2417b8a1e)) (q (w 0x15ac2c8426d8b4a 0xd940dc802e861f 0xe06306887a865b 0x126e2d286350b95) (w 0x171619e82d313ad 0x1fdc382c9cd13a1 0x2c1c048298cf2 0x20c613b82608703))) (q (q (w 0x118a41dc1630299 0x33b433c484788ee 0x213e28b80e29097 0x1a7a42fc59d1095) (w 0x2cec3ff48638ae6 0x26a62428410932b 0x1dbc3478bbb0f01 0x2c4bb478193d2)) (q (w 0x1b6005806c92ef 0x4124ebc00b16f1 0x2c5c641058016 0x21ee005887a95b3) (w 0xda01cc00b0071 0x2c04340378016 0xd60058034810f 0x1a52041c00b0105)))) (q (q (q (w 0x2c5e546958016 0x2cee0058bdc9627 0x2fe2042c00b0109 0x2c5f14b798016) (w 0x2e9e0058c42971b 0x26e25e5c00b193d 0x158445b400b8016 0x20426b84e10a12)) (q (w 0x74a4dcc07f00fa 0x2d44eb41d387ea 0x5ac07143f5862a 0x2536339894c979f) (w 0x226c008800f0f6d 0x13846588a6497bb 0xc8430689f697c7 0x2a6a4fbc3a712ba))) (q (q (w 0x21ea5fcc67b1316 0x310e17585a505d2 0x229c008800f0fe5 0x327e35d89ec98bf) (w 0x1ac2657c64116d5 0x55c4ba4cb18786 0x12fc2c885930972 0xec43ba8a849973)) (q (w 0x170a665c3850716 0xa444c44cdf840e 0xbcc17a87f29313 0x142424e841c99c3) (w 0x1f7a676c56b0d3e 0xe640364cfd8856 0x97c2fe4397872e 0x21de33588769a03))))) (q (q (q (q (w 0xfa2681c2cd0cb9 0x7140af81eb0452 0xc64197837506ee 0x257a0afc0670766) (w 0x57e1d9815f02c2 0x34162d786690609 0x1bc2683c0df09f5 0x29f444d4d098306)) (q (w 0xd1c44f4d0b825a 0x1eb41068111047a 0x4bc057810701be 0x20453e889b025a) (w 0x27404d807f00fa 0x26c0964d0d813e 0x199c2d54d0f813a 0x1fdc50e8a210a12))) (q (q (w 0x1054686867d0ff2 0x11342278417080a 0x15ac050809b00be 0x77443688a29a1b) (w 0x83414687ad0b5e 0x185c30a85cb12b2 0x2194048882f0c1a 0x1014219869f0b4a)) (q (w 0x2b3445d85d7113e 0xcda688c5cf117e 0x2a762dd89c1153a 0x2a742238d110829) (w 0x3c407780eb114e 0x15ac050809b00be 0x343c44d40ef81d2 0x1fe450e80e901de)))) (q (q (q (w 0x343433c87f7139a 0x16bc0ea86c681df 0x111c20e84050f12 0x199c26e84db0c2a) (w 0x14442868b23082e 0x1fdc50e8a2101de 0x19e444f88bf0ff2 0x15ac68685d70b9e)) (q (w 0x28404d882f0846 0xb9c33a40ef90ca 0x2b5e1a38ad6953b 0x135c591c8531165) (w 0x19e43fb8a210a1a 0x3bc02f8b590ad6 0x4b405781069a1b 0x26c6854d0f825e))) (q (q (w 0x7cc2e34d0b813a 0x344e21085c09a23 0x15ac34f8d158c1a 0x19f43fb89cd0102) (w 0x3bc68680e91a16 0x19bc5ac8b229a17 0x3bc02f8d0b1647 0x3bc02f8b229a17)) (q (w 0x1a8c1d089dc9647 0xe8407489dc9a2f 0x27342b58d0d0d46 0x318a68cc6790fee) (w 0x219441780f3063e 0x29416c830498c7 0x227c365834703ba 0x172c08882091926)))))) (q (q (q (q (q (w 0x106463188a71a32 0x14244ac86f1082e 0x1f441780810bb2 0x288c432809100fe) (w 0x1a7c14d860d0306 0x22bc6868a210d46 0x15ac07787f91646 0x29633c87f7139a)) (q (w 0x101403280c309f1 0x75c07b85af0692 0x256437886c70e16 0x10664328091105e) (w 0x13e444f80c315ad 0x10a445f84050ba2 0x44420c84930c2a 0x1f404088a71a32))) (q (q (w 0xa6c0c18a2300fe 0x288445986a30d3e 0x287445787ff0f2a 0x2d642b580ef0ff2) (w 0x342c33c87f7139a 0x1374335866709ae 0x3434052850509b6 0x2940788ada814b)) (q (w 0x3434074809d0136 0x3be4e689fc814b 0x10661d686170d49 0xbb433a84e30f59) (w 0x26c03e8d0e8853 0x26141084493813a 0x136460789de8a0b 0xfc41dc839e8d4b)))) (q (q (q (w 0x1dbc3ad89828e17 0x2b5e0a5854293fb 0x22cc27b88270821 0x2b6e362866f00be) (w 0x2b6c52cc5a514b1 0x2c8e10b85ac95b7 0x230a631c0d50a45 0x153c34740a5814a)) (q (w 0x10142cd85aa9a17 0x19bc52c88b309ee 0x296656d88c3149a 0x296256dc14b06f5) (w 0x262c2d74a5996b2 0x68c2c94d0d8cf2 0x3b40d1811c9a33 0xc5405789d69a37))) (q (q (w 0x17e412f84289a3b 0x19d2214ca590c1a 0x127c32447938f26 0xbcc3d644918922) (w 0x2caa68fc0bd1656 0x296429f867505ce 0x261e27289869657 0x1c8e51089cd0e45)) (q (w 0x348634882710c95 0x348e30b83ad0d41 0x28404f862b15d5 0x34960c1850c95d7) (w 0x4c0a64d278d46 0x15442a789729a53 0x118c4d287ac9a57 0x20402f84e109c6))))) (q (q (q (q (w 0xc0c06f88a29a5b 0x29ec53e43038186 0x8f40de81ee94f7 0x26c11e4d2f847e) (w 0xdcc33a4d31813e 0x34d60de81ea9a67 0x16b41bf81d10621 0xcba69bc59d0d22)) (q (w 0x138445b4d3985ca 0x34f60f881ce9a77 0x2cf2637c56f18dd 0x209c4594d3f8a32) (w 0x214e27188529a83 0x2e4a5e0c2d31781 0x1a0c45f85c10c1a 0x35044578a590d7e))) (q (q (w 0x350e6a080810842 0xfcc1d0837f0485 0x350c04f809d07e2 0x229c4e68bd08487) (w 0x1a444ee88ab1012 0x350e1bf83d90722 0x1a44555827110dd 0x20844f48b190f82)) (q (w 0xe8451a881b103e 0x185430b8d4307d2 0x20bc2b58b930202 0x27c04e809100fa) (w 0x226c35f88bf10ca 0x22cc1218853105a 0x3504457805f0d8a 0x308619c8c209a87)))) (q (q (q (w 0x175436484291155 0x44434d868b0926 0x22ec040807f00fa 0x104428044298c1e) (w 0x38c2148b928927 0x1afc6a188bf0c16 0x90c42984930d12 0x1b1402e805b00be)) (q (w 0x90e6a088af1166 0x74456240a5814a 0x124e1218a828853 0x274362c76907d1) (w 0x124c3fb89cd013e 0x214e4f4869306fe 0x22dc2708a590f25 0x1fc04088530a96))) (q (q (w 0x230c52488b300fa 0x2c1409347938486 0xc141bf80c307d2 0x27c04e809b0b8a) (w 0xdfc18145c585a6 0xe8407483e9024e 0x8d40f98321064a 0x17140e881dd113e)) (q (w 0x27c04e809b05a6 0x1e4c08882431186 0x288c040807f00fa 0x124c3fb89690ff2) (w 0x6c40ad80548607 0x7440f78301060a 0x444432805d105e 0x156040807f00fa))))))) (q (q (q (q (q (q (w 0x22ac18083b31529 0x2a6444f86c903ba 0x1a6c04f809d00aa 0x1fc03e87930222) (w 0x28843fc8a230102 0x1562b584930fee 0x1434365829b1a11 0xb5c51a869f0e46)) (q (w 0x244417866b05b2 0x15ac51089cd10ca 0xc0c02a88a68b8b 0x22bc17b85c50212) (w 0x2942b58a210a2e 0x1e4c08884930fee 0x156040807f00fa 0x2444178c950f05))) (q (q (w 0x1fc03e87930222 0x1fe44f48a150102 0x2194417896f0926 0x288428b88af05ee) (w 0x2942b584930fee 0xccc0e081ee8607 0x1bac07482091532 0x17426e8c6118b6)) (q (w 0x7bc54c46c99442 0x227c36483030362 0x15419e8347114e 0x22bc2b582f70b8a) (w 0x230c02e80a50a2e 0x1f43c981110486 0x1fdc510808100fe 0xfa202ac8b30926)))) (q (q (q (w 0x29604f809d0766 0x229c1698cb7199d 0xdfc2a980a512e6 0x2444178bbf0d1e) (w 0x27345dd834910ca 0x27a464a87f712d2 0x15444d84930ff2 0x1fc03e87930222)) (q (w 0x29612188c30102 0x1ba43bc8bf30761 0x313434f8553093a 0x1dc03c856f141a) (w 0x22ac5dd8c95014a 0x1fe44f48091105e 0x1f043fb8a21139a 0x15444d84931002))) (q (q (w 0x1fc03e87930222 0x174445f40798102 0x1a7c453861514c2 0x27c04d856f17a2) (w 0xea4063895a814b 0x22fc18288370362 0x17440e881ef115e 0x20bc5308a990bae)) (q (w 0x27c04d809100ba 0x1fe45118a1d10ca 0xb5402a889b0692 0x1fc03e87930222) (w 0x1e40528b810102 0x230c24987f7139a 0x2a419643038486 0x256437889d50e6a))))) (q (q (q (q (w 0xc8c5fe8565176e 0x229c1d38bd112ba 0x1cb443280910606 0x2e0416a821312d2) (w 0x1e4c08883490216 0x288c040807f00fa 0x29402a889b0ff2 0x124c3fb89cd00f2)) (q (w 0x156a03cc2431186 0x2194182876f018e 0x1b9464981dd1446 0x287403c889f19b2) (w 0x1fe44f48c951776 0x15444d83490926 0x1fc03e87930222 0x24412188c30102))) (q (q (w 0x19a465f40a5905e 0x15444d8349014a 0x1e444f82431186 0x1fc03e87930222) (w 0x199c65f40a58102 0xd2403c889f014a 0x90c46180551136 0x1fc03e87930222)) (q (w 0x18ac52740558102 0x157c20b8bf280f3 0x29631a86b70b96 0x14542e986bb0d09) (w 0x13da054c055118e 0x101422384171372 0x26c45d8a4b17f2 0x1fe450e8b590142)))) (q (q (q (w 0x29434087f71442 0x230c34087f71442 0x231c19183a10152 0x1e9a052ca5900aa) (w 0x29445940a98ede 0x327c46140a583e6 0x42e19f8343113e 0x2c8c2d58405089d)) (q (w 0x105c28787a7143a 0x174c2e185c70c6a 0x15446380a10136 0x2bc45fc424394b2) (w 0x172c31a88bb1496 0x1fdc50e8a211516 0x90c46186810ff2 0x26c05286690cd6))) (q (q (w 0x42c52c81f30142 0x1b0a052c055118e 0x22dc5f9846509ae 0x33fc31a84171516) (w 0x230c2e985c30b8e 0x2cc437d88030cfa 0x42c07880a50ec2 0x1fc03e808100be)) (q (w 0x15446381f316b2 0x29cc46340a594b2 0x33ac545424380aa 0x2a6a181ca591382) (w 0x18d445d8a4b15e2 0x231c050809b0b96 0xcda196ca5900aa 0xc0c4e080e9077e)))))) (q (q (q (q (q (w 0x1fdc50e8a21065a 0x90c461867d0ff2 0x230c53d8055118e 0x29445382438486) (w 0xb945c240a583e6 0x227c45183bf0607 0xcba196c34b0692 0x1544638447877e)) (q (w 0x7bc11a449383e6 0x124a2adc2e505de 0x30c5a644939382 0x3c467f811b116e) (w 0x289421788b3080a 0x1f40408b431672 0x10be01e84c500fe 0x227c46185d51a61))) (q (q (w 0x1f9450a842f0cfa 0x18ac45f84c50c92 0x22bc0f98b590c1a 0x124c453810b014a) (w 0x1082217c055118e 0x7cc52c85cb0102 0x1882052c0a5085e 0x165c248842f99fa)) (q (w 0x219404880ed021e 0x2194048842e81db 0x16840d985ac885f 0x17163a381fa8927) (w 0x3c45f9858d0239 0x1b0e35c8aea8d0b 0x10b2364c97d042d 0x1e545108a170d0a)))) (q (q (q (w 0x19fc3ff87f71002 0x1a1620b803d0696 0x26e40ee8b0d1145 0x1fdc4f88a210446) (w 0x1bae52c867f0ffe 0x1b265ac86c909ed 0x229c20b86eb1165 0xf41a580a50d0a)) (q (w 0x1bae1df8b3e8d0b 0x154463859d1176 0x138c59d86ac8e47 0x228c17286c909c2) (w 0x16ac0ee84051166 0x227c10687230b5a 0x231c31586630ba2 0x1c8e04f80a100aa))) (q (q (w 0x1b2427085830d59 0x154463807d0102 0x1ffc4f882231166 0x8440e3867f0822) (w 0x1a142e589cb0e46 0x174444f834b007a 0x27c03f805f0cc6 0x108c0528a590142)) (q (w 0x231c36188c30c56 0x26e44be468580aa 0x231c35e86848d93 0x15544b8468580aa) (w 0x20bc563868f04de 0x345432440918122 0x29f434087ff1632 0x13142118a590102))))) (q (q (q (q (w 0x1b22391c685117e 0x3b4213832505a2 0x231c08585e1098a 0x127468d842e884f) (w 0x109c459442f885a 0x3b419286690b56 0x288450b87c1085e 0x200450e879512d2)) (q (w 0x19f43fc87ff0fee 0x29402a88c70216 0x178434288bf098a 0x2e1405c810081db) (w 0x1f410483bf00c6 0x194c14980ec8173 0x19f43ff8b191942 0x231c05c88a70216))) (q (q (w 0x22fc262810900aa 0x108c34287230bbe 0x24432940b98cee 0x102c30989e91632) (w 0x2fe465087f90ffe 0x154463810b0cfa 0x177c10988bf098a 0x19dc21186850e46)) (q (w 0x2e12048c0b91176 0x229c10483bf0ab6 0x27c04d805d0122 0x1c8c2ef8055118e) (w 0x24633b84230d0a 0x172c10b8c550bf1 0x88c21684170d12 0x29452c807f007a)))) (q (q (q (w 0x42c35d88bf098a 0x2444618a73114e 0x17c3058055118e 0x231a05cc05d0d0a) (w 0x2e2076c055193e 0x2d1c39d8b39162a 0xfcc1bf8691101e 0x27c04e83b90d12)) (q (w 0x227c02a88c70d76 0x2e604888c301da 0x2e402a8a75118d 0x19d2048c0911186) (w 0x22dc27085431a3e 0x26ec2ce89570a96 0x1fc03e80811176 0x113c2028b5914b2))) (q (q (w 0x174c28a80a10136 0x13ea05cc091115e 0x170c62a8d2d1796 0x182c05c86350bf2) (w 0x174c3618515089a 0x26c03f805d00be 0x1544638a590142 0x26e04888af16b2)) (q (w 0x2704453810b17c1 0x1e443a40a185a2 0x118c3d685ff038a 0x2844be84e109c6) (w 0x29452c808100be 0x26c4618091115e 0x17e02a88c70c6a 0x3c403cc2d30649)))))))) (q (q (q (q (q (q (q (w 0x231c085867c8143 0x33fc45b40b980aa 0xc94168867509c2 0x2e43fb89691442) (w 0x204453810b01e2 0x231c52c807f00fa 0x26c46180a500aa 0x296443687ac814b)) (q (w 0x2e466081108173 0xcb41068209113e 0x17c45d80a50486 0x1f4040809b1186) (w 0x22bc02a88c700fe 0x275a02fc8b30122 0x1aba048c013037a 0x189435e809b8772))) (q (q (w 0x2e666e8592814b 0x2042a58d3b1165 0x33fa076c07f00fa 0xfca085c67915aa) (w 0x27402e805b0e16 0x85e02a88c7013e 0x17e2121c37f19a5 0x2c0c595432d84be)) (q (w 0x152c076837f116e 0x27a453886910a8e 0x1f404086790ff2 0x230c02a88c700fe) (w 0x203c50888a681db 0xe141f48691077e 0x17402d88ab073e 0x154463809f013a)))) (q (q (q (w 0x1f407681111186 0x2a0a02dc08100fe 0xee41f4837f12f2 0x231c04f809d00b6) (w 0x6fc0f5405b80aa 0x231c35d821680bb 0x22ca02ac05b00aa 0x17c44d805b105a)) (q (w 0x1aec60d405580aa 0x17e43b8ad280b7 0x286a03ec0df0629 0x139c33a407f870a) (w 0x14444d88a348103 0xbb41e4832e813b 0x15942a58590813f 0x85e1d38bfc81db))) (q (q (w 0x2e9a213c2db0649 0x154515442f8022 0x156e10488ee89cf 0x154007801110f5) (w 0x9605b80248d0b 0x323a361ca510d09 0x6fc41846c98b4a 0x1c8e1528c548e17)) (q (w 0x34023c9c3f7192d 0x169c5f247ad8b52 0x261fe8008905b 0x2c3a417c67114b5) (w 0xd1c65f4831812a 0xae34d802a90a7 0x8ba432c2f900ad 0xe34665422f803a))))) (q (q (q (q (w 0x125660984949137 0x227e02a816100d9 0x5a015c2f90055 0xb6c4fb48a38426) (w 0x10be02a842e914f 0x10c11e48ab855a 0x22ce021823e915f 0x105245dc199132d)) (q (w 0x22fe225844d08fa 0x22aa461c63d16d5 0x81419748c78336 0x594241855c92f3) (w 0x26e64cc85450a7a 0x27062508475059d 0x14f40b2847f0ab9 0xdd24eac9c10a8a))) (q (q (w 0x10e424449f784b2 0x3c0054a11886a 0x2dc0a6400b80aa 0x28ae033855c9437) (w 0x151429e81650299 0x293e0ee88e29497 0x1192528ccb50d1d 0xb6c4794a5988f2)) (q (w 0x12645364a5b91ea 0x1a8c34f85270536 0x193a539c9cd0e56 0x33240f84a7584e2) (w 0x11444ce4a7b837a 0x2a0e101823a94fb 0x20a545c05711e9 0xb6c1944a9581f2)))) (q (q (q (w 0x206c4ae4a99874e 0x44e250811295ab 0x1ab2250c1990181 0xd0c4794aeb8c62) (w 0x22be2ed88ae95e3 0x286a581c14306f5 0x190435b4a1b8326 0xbd417987c2960b)) (q (w 0x2c562ea85c2961f 0x982591c4a908c5 0x17ec2d48b2b854e 0x3c3d84b318bee) (w 0x98259dc0550022 0x2d662fe85f70552 0x33b25b5c5570a85 0x1fdc3c489cd1442))) (q (q (w 0x19e4333828d0b3e 0x1ac0f747899a1a 0x2ede0098415174f 0x286a370c19d0dc1) (w 0x22ec2e14bcb82ca 0x22ee02a83330b8e 0x2e6a5f0c0551831 0xa1418c4b9b81b6)) (q (w 0x1541cb4be5850e 0x121424384fe872f 0x15f42bf8adc9833 0x15438f4add80aa) (w 0x31562d387f08e3f 0x1b262dc28303dd 0x323e02a85590aae 0x3c00880390b91)))))) (q (q (q (q (q (w 0x1722649c055085e 0x173c3168c97883e 0x25de02a8976996b 0x265a036c05500d9) (w 0x154023499780aa 0x11602a8044808f 0x2b62082c0550209 0x1540074ad980aa)) (q (w 0x4602a8010801f 0x2e325bcc05516f1 0x18a4007405580aa 0xc546004b8d8c4e) (w 0x332e1298374996f 0x29b63508a0d14d9 0x333e1ca839300d9 0x4266ec6410d5d))) (q (q (w 0x96c0084ceb8782 0x2564695868e84b7 0x9fc3518a0d0aee 0x27341d487f913d2) (w 0x31d434745778fee 0x18541264c7584fe 0x27a44e6857718ea 0x179a126c7f90fee)) (q (w 0x206c3e8866d06aa 0x30a42e34355903a 0x79418845778b86 0xe241c3896c9853) (w 0xd941b082e105c6 0x301c3aa887085c3 0x2534100803686c3 0x17762ee8b4e8eab)))) (q (q (q (w 0x1b2438c27b0e45 0x25b629e814308be 0x14fa5a7c4e114ca 0xe6c036496d92da) (w 0x8241994c75873a 0x33f61e186ae99db 0x8e2673c61b19cd 0x239a11cc1c70382)) (q (w 0x340648b890902a2 0x2a684c1eb0631 0x108268ac63f0c82 0x83c3614d1b8946) (w 0xf44ed4d1f8b86 0x286408d4d2b8696 0x28661a5803d0d02 0x7aa696c9e90ec5))) (q (q (w 0x34c64eb80e500ce 0x25e269dc5a70069 0x5b40724d4185ca 0x35161ce81ae9a87) (w 0x351e31586bd0d65 0x2a397c72f0dc9 0x2a6a4c62d0c5e 0xcca6a5c6390c6e)) (q (w 0x139c17283bb0016 0x3c3f74d4d877a 0x354645d8b849a9f 0x165a6a9c3b306ed) (w 0x35560d088010f82 0x172c316862f0021 0x22ac2e34d578b4e 0x20fe315883e9ab3))))) (q (q (q (q (w 0x356e1e880fd0669 0x8d26aec63f192d 0x225c0714d5f8582 0x1c841af40e389fa) (w 0x311a390c38518ba 0x27a458c8bbb192a 0x1aba44bc7f90ffe 0x26642244c478d7a)) (q (w 0x358e0f483189ac3 0x2a541c1e51505 0x150a6b2c6270c52 0x359e2708be31376) (w 0x17e3d3875b00bd 0x35a616685d10479 0x25626a7c0111a9d 0xe7a6b5c3a3074a))) (q (q (w 0x41a6b6c06900d6 0x2c0a6b7c193016e 0x18040828b03872e 0x17da6b8c2e70bf2) (w 0xccc62f4d73890e 0x183c3644d75867a 0x10cc25a43818702 0x138420a841308fa)) (q (w 0x2f0446d4d778a7a 0x35ee60388e69af3 0x24ca6bec6a317a9 0x35fe49b893117ee) (w 0x35fa6c0c59d1a19 0x1eb429e8d7f8abe 0x273455889369b07 0x73c0e885b30f8a)))) (q (q (q (w 0x35dc1b8860d0b72 0x360c33782f30a82 0x35fc20283b91332 0xee420289990f5a) (w 0x250c195894a9aef 0x1f2c4e687ff0cf2 0x183c5c94d7f8f8a 0x36162d386749b07)) (q (w 0x36126c3cb470b65 0x35dc2708d8985e6 0x273451a89369aef 0x362e49a86790fee) (w 0x104a6c6c56b1291 0x36466bb8d8f8b9e 0x1a8a6c9c6791269 0x262c5ea4c8b9916))) (q (q (w 0xa226cac94b0cf2 0x1b417982cb159e 0xdc4270853d08ba 0x36445f183670286) (w 0x2a6c4a143679aee 0x1eb46c8c679159f 0x20745a38a15080a 0x36542af83a10d46)) (q (w 0x12ac3d684050772 0xd9e6bb85cd06ce 0x362a6bbc57d0a81 0x1a40a68d770742) (w 0x22c4cc8013082a 0x362e20985d306ce 0x19d26cbcc750621 0x16aa6ccc5cb038e))))))) (q (q (q (q (q (q (w 0x110c27d4d9b943a 0x1a40a68be29b3b 0xd9c6c580130822 0x5840a64d9f8116) (w 0x4c5f184fb1b43 0x367c221808b09c2 0x15021b3c3671b16 0x252a6c5c19d032a)) (q (w 0x1ffc3518d9f8cf6 0x368e3e287cb139a 0x5342a08ceb0b0d 0x26646c580690026) (w 0x17e2675c367082a 0x247a6d2c2af054e 0x426d3c0571806 0x15040a48da9876a))) (q (q (w 0x36ac0ce8da89b57 0x33ae67583671332 0x36ae1e583cd0021 0x10426d6c259039d) (w 0x36c60348daf9b3a 0x4c6b3814d1b42 0x36ce0448ceb09c2 0x36ce6d985a91b49)) (q (w 0x1314502c03d1409 0x6740ca8a649b6b 0x36dc6d980109b6f 0x2afa6d9c36719d6) (w 0x36dc6d44db99386 0xd9e6d9836719d6 0x1fe2675c4e50109 0x36826cdc6791b36)))) (q (q (q (w 0x2342c34da18162 0xf046ddc0891b67 0x26641b38ceb0a7a 0x36fe1e085869b7b) (w 0x37062af8c8b1b29 0x10526e1c057122d 0x1fd243fc00f10fe 0x21a6bbcd77001e)) (q (w 0x15f429e8dc589ca 0x371c43f8d769b8f 0x13945894d779332 0x37264cc85430a82) (w 0x371429e85d31b81 0x35dc6e4841310fe 0x26646c583a1080a 0x2b3a6bbc3671b7a))) (q (q (w 0x1a8c40e8a150cf6 0x35da567cda317aa 0x174c38f4da3876a 0x2f4c3e587ff0cf2) (w 0x10146e3800f0826 0x2a6a6dec9991b16 0x261c3f480151afe 0xe842028d8f1b82)) (q (w 0x174c2094d7f9b7a 0x370600780149b7b 0x35dc1b38dbd1afd 0x7b41444d779b46) (w 0x14f423b8dae9aff 0x359c0ca8da109c2 0x247a6d7cd771b47 0x5326e3c91b17f2))))) (q (q (q (q (w 0x15f41e0800f1b62 0x359c0ca8da11b5e 0x23d26d7cd7709c2 0x246c48f88e31986) (w 0x361c4074cc380ae 0xdfc0e88d878d22 0x23f26d8c313062a 0x14f26e4c6ff17f2)) (q (w 0x35dc270808d1376 0x13ec6d08d669b97 0x373e21984209b9b 0x36426e8c7010a79) (w 0x1a8c40e8b47142a 0x157c2e68d919b2a 0x35dc1d084051b46 0xcf44814da39b5e))) (q (q (w 0x31744804dd39226 0x15ac5fb4dd5923e 0x15a6ebc91b123a 0x1c0404385d710d2) (w 0x36546eb853d1376 0x37426ecc4e1080a 0x37462708dd90ba6 0x25244788db517a9)) (q (w 0x23d26dac92d11ba 0x376602b8a4f949e 0x37366db84e11b99 0x37646edc2e50629) (w 0x20745a385b303a2 0x14642ea8db50d46 0x373422184f31b22 0x37442af83a1080a)))) (q (q (q (w 0x36d46d983d29b6b 0x36d41e98dcb1b6e 0x36dc1b38daf1b46 0x21c4dd4da39aee) (w 0xe842028d909b5f 0x14f41dc8b129b23 0x368c6b3814b1b5e 0x35de1b38d7709c2)) (q (w 0xc5a634cc691069 0x31744814da398ea 0x240416a87209b6b 0x315c4814721923e) (w 0x252c45188ee98af 0x190c3424dcb923e 0x1a8c6da89209b9b 0x1fe43fb89e9139a))) (q (q (w 0x2b5e2728ad69b6b 0x14f26e8c00f0956 0x1fba6ecc9871b5e 0x2cc26eec7f1148a) (w 0x2d62128c2af04a2 0x150c20a866f00d6 0x2cc243fc99910fe 0x12cc20a8b3180d6)) (q (w 0x94443f8dc50a7a 0x29926c5c9991b16 0x110c27d8da11b7e 0x138404682510e02) (w 0xd9c6bb8d8b1b6e 0x1c046d08d9c84a3 0x36fe270853d0a7e 0x2cc63808b310821)))))) (q (q (q (q (q (w 0x139c6efc0390935 0x9442708961001e 0xd9c6bb8d8b1b6e 0x378e522871e9bc3) (w 0x37861b38de11625 0x12cc6d08d9d1661 0x36fc6f0800f17c6 0x35dc6c58db709c2)) (q (w 0x14fa128c25106ce 0x2cc60ca808309ca 0x150433783710bf9 0xdc42a14d8b8a7a) (w 0x36762fb85fb0cde 0x157c20985d31bb9 0x2b5c6c58d9d0d56 0x35dc1b383a11332))) (q (q (w 0xee41284d8b84a2 0x174c518871e9b3b 0x21404383a10c1a 0x16942fc4ddd8fde) (w 0x95c3808d9d1bba 0xd9c4c38b4f0a7a 0x36dc27082511aee 0xed41284ddd9b16)) (q (w 0xdc42d285fc9bc3 0x379627087010a86 0x1fbc043855f1bc5 0xd9c1d08de50ba6) (w 0x37746f08dd11aee 0x36746c58db704a2 0xd9e1cb831684a3 0x5960b281950299)))) (q (q (q (w 0x364a6bbc4d504a1 0x15126c5c7cb0ffe 0x364e04581951376 0x26ec00781650a89) (w 0x366467941659b26 0x255c2cd863f0bae 0x21a679c547077e 0x5926cec2ef05e2)) (q (w 0x104421983c119e6 0x13841288483080a 0x166c2e54cf39aee 0x29365268a9a9bbb) (w 0x3786008800f0fd2 0x37744ab4de395ba 0x15f46e784e71bcb 0x1014679819d0d56))) (q (q (w 0xf4a679c2510a8e 0xabc6f24de7811a 0x307c2a384050556 0x172a6f2c2510906) (w 0x120c2084de98412 0xc4a6f6c2511bd7 0x120c63a81651b3a 0x37be6c983d282cb)) (q (w 0x13d42ed8cc302ca 0x33cc12884e11bca 0x37ba0b2cd771bda 0x175c02b8c751542) (w 0x36546f681651bae 0x138467984f5080a 0x379412884831aee 0x5942e98dec82cb))))) (q (q (q (q (w 0x2d1c4e68d7c82cb 0x375e347880f1012 0x5942af8cf31b21 0x33ce63a831282cb) (w 0x5946c8c5d30821 0x20a0b2c2510906 0x29c43f84de5979a 0x31146f7c00f1bdb)) (q (w 0x446f74df19786 0x174c6f8863b1bdf 0x307c2a383c30782 0x135464784410906) (w 0x37c612881651bd6 0x65404182f10181 0x219a6f9cc850332 0x139c5da4df585ca))) (q (q (w 0x16a43ae4bc39786 0x3a3aec2550022 0x1d763ae8ded1016 0x174c2a38bc3055e) (w 0x16946d24bc39be6 0x32f44904df387a6 0x18342eb8bcd00ae 0x1e244904cbd988a)) (q (w 0x15c4228879149e 0x30417585d71b96 0x65465e80830146 0x108c2a38df30332) (w 0x2f0c2e98c8f09c2 0x138427a8c8f1be2 0x10146f5844109aa 0x5941288483183e)))) (q (q (q (w 0x1a542cd89568883 0x161a355c5470d56 0x135420286ab1016 0x5941288441033a) (w 0x1106175831482cb 0x233a355c2e51b2d 0x22c6f3478981e2 0x32f602b89209787)) (q (w 0x19d45e682eb0105 0x379e35d86889b2f 0x5921b3c2e706cd 0x173c2084df18772) (w 0x6746c94df38906 0x375c2b58d949b27 0x151c1d084050eba 0x35dc64783b7076a))) (q (q (w 0x5966f8816504a2 0x10423aec5db0821 0x95c2fe4d778bae 0x37c62ce89569baf) (w 0x2a6c4984df79286 0x37e62028d8b9b16 0x9442418d9102c9 0x9460ee8d8082cb)) (q (w 0x1fc404280831bc1 0x36066ce82ef05e2 0x14f46df808b1375 0x37ee007814c9b3b) (w 0x37f62be857f1bc5 0x311a330c2c50cc1 0x101432a8dfd0c66 0x120c29e4dff82ca))))))))) (q (q (q (q (q (q (q (q (w 0x2432700c7010822 0x2a6c48d4e039536 0x4bc43488569c0b 0x381e2e78e0090af) (w 0x287470183a71c09 0x17444348cc29c07 0x104c0348b6b17ae 0x37fc2e787010822)) (q (w 0x83c19b4cc39c0e 0x19ec70187f89bff 0x270c54d4acf959e 0x247c4a1891117a2) (w 0x19d42db83369387 0x381e0cb8da09c0b 0x363a704c673065d 0x330e6618d8f89c2))) (q (q (w 0x20a52dcb6514b5 0x227c0588b65988a 0x311a622c53f1b7e 0x311e661862502ca) (w 0x382e380862315bd 0x383629e8e070a85 0x1b2707c56b13a5 0x2d960a0814716ca)) (q (w 0x982708c2eb0181 0x17ec2d48db39b66 0x2664035853d0bee 0x11842c34e13882a) (w 0x384c6df84fb1c1a 0x330c7058443188e 0xd0419a8c5e9c27 0x21fc6df855f13a6)))) (q (q (q (w 0x446a787b50fe2 0x2e3431388ab1aca 0x594709860d0c52 0xd8a43fcc471986) (w 0x36cc2fd4363870a 0x150c5eb8013171a 0x1a403584771c02 0x330c43f875d0bb6)) (q (w 0x173c380475d988e 0x363c6f9875d1812 0xf8c18b8dc88ebb 0x16dc65b82b11b8e) (w 0x19d4357826503d6 0x24d4320882d1c0a 0x37f45eb80b71652 0x14f42a18e0d1812))) (q (q (w 0x10544cc806900d6 0x177c219840509aa 0x13ec2bf8da090ff 0x300a5c6cd9d1ace) (w 0x21ec1758c0394f2 0x166c33a8d811b32 0x371a623cdf712ae 0x20c1748c011b92)) (q (w 0x26ec2a28b29017a 0x311c320863f1bfa 0x255c2cd86751b02 0x2e342a385591bee) (w 0x110c0b2840510fe 0x21fe3ae85df0866 0x36544e18cb7159d 0x2ca40098e0503d6))))) (q (q (q (q (w 0x30242af8bd71436 0x1ac29e85431c1a 0x135420a899900d2 0x12b44dd4acf880a) (w 0x359c70384fa988f 0xba46c24cb79b3a 0x37b42cd886c9987 0x246a6b2ccc312ae)) (q (w 0x151c6b280571be2 0x110c43f8acf196e 0x1d740b284050bbe 0x2b3e2eb841290ff) (w 0x1ac41682651991 0x37f42088641040e 0x2e342be84430842 0x99656784051b3a))) (q (q (w 0x9945c6c4831aed 0x1fe47018db484cb 0x270e4e18db10cf2 0x3652664c1e90621) (w 0x286c5948e051386 0x110c279841100d2 0x359c65b855f032e 0x9942028acf1b3a)) (q (w 0x9960b2887f171a 0x21fe35b8c470a79 0x270e32082070b95 0x994567c4e11b15) (w 0x96c5ac4265880a 0x266403585fd1812 0x169440584d5082a 0x293c50e85b2971b)))) (q (q (q (w 0x2f346d380570ff2 0x64c04186350dda 0x13ec6df8c450162 0x2e342078165080a) (w 0x14fc3ae85df0886 0xd1c4e54bcd84ca 0x238c52788f50b66 0x1a124e5c0571b96)) (q (w 0x1a9c24d85f9054a 0x16944058b3f0afe 0x161c2d28d968d4f 0x2f3435389cb1016) (w 0x177c2198165080a 0x37b25e6c2650eba 0x16944e58cc310da 0x1a9e3538baa9397))) (q (q (w 0x2e345e685471396 0x59420285df0866 0x37ea4e5c2650eba 0x2dac0348639032e) (w 0x1c042088e010bee 0x175c40585a5171a 0x78c0e38234971b 0x51c04141e3858e)) (q (w 0x31160d68bb8979b 0x272e1328b8d1395 0x2e3619e83491199 0x330e2fb82a90bf9) (w 0x1a7c6c68c9114e1 0x1ffc3fb8b19139a 0xe9c6454d658cf2 0x359448f856b1222)))))) (q (q (q (q (q (w 0x138431a8e09126e 0x17f45ac81c50c1a 0x10544cc806b0bee 0x9944e5866f09c2) (w 0xd2132c75d02ca 0x20b443d475d815e 0xb6c48849cb8d0a 0x78639781e09917)) (q (w 0x26ec623857d0d65 0x35961c288f88e5f 0x35de3398be719d5 0x25fa6b2cd65122d) (w 0x2b4c46b497f82c6 0x150c2be89ba9b03 0x22ac19a4d8b8a7e 0x36565e8890e9b1f))) (q (q (w 0x365e01a80370669 0x24725afc46116bd 0x64c2a04d9d959a 0x36c62b5894a9b4f) (w 0xd26d3c19b1b4d 0xac47f4db3816e 0x367448d4db5923a 0x3f40054bd997b2)) (q (w 0x150c6048b289b3b 0x70c4334dc78ce6 0x37261728ddb0cea 0x359c4dd808b1b41) (w 0x9926f6c4e11c1a 0x83c1974df19b7a 0x380e5a38a9a9be7 0x38162708e0d09f5)))) (q (q (q (w 0x38142798d8510cd 0x120c6e385d509c2 0x174c380841100d2 0x9ac04481ae9c27) (w 0x1a0c28c83eb07da 0x120c7098d6d1c0a 0x1c04208806900d6 0x37c42e985cd0baa)) (q (w 0x42132c26502ca 0x16744984d6d9b5a 0xdd40df83109b5b 0x2b5c3fa839105ce) (w 0x135413281651332 0x1fc40438de09be3 0x94c12b824f0292 0xe5c03683751416))) (q (q (w 0x384e1738405081e 0x378270ac2e71b09 0x21404385870d4e 0x101470a87f10072) (w 0x384c70087011812 0x3840b2826501b2 0x384e6f884e109f6 0x385e17383911955)) (q (w 0x338a70ac4e11c29 0x25f470a808504c6 0x1c042088ad700d6 0xb9c0b28e130886) (w 0x384e1328df109c2 0x1edc2628a0517a5 0x543da85a50fb6 0x17342ea86751b0a))))) (q (q (q (q (w 0x13ec68380d90ba6 0x138470982e7080a 0x7aa502c2651be2 0x19d403581c30baa) (w 0x110c2798411062a 0x9941738e13140a 0xd9a0e1cdf109c2 0x13d46478397175e)) (q (w 0xb9c6f881c30906 0xdf20e1c26502ca 0x20c6e64a0584be 0x19e25d7c085010e) (w 0x1fc43e187b51876 0x101456787ad1877 0x175c4cc84e504ca 0x2b3e27081c30826))) (q (q (w 0x20c3f48d7517f1 0xdc01a8085010e 0x1fa25fcc7f10f86 0x1fc43e187b504a2) (w 0x13846de8ace84a3 0x37c61798bae959f 0x543f48bf70fdd 0x35b4105801097ef)) (q (w 0x37f26b6c2f30b4e 0x19044e54e13810a 0x373c70985a70022 0x21fe202887f0afa) (w 0x10146ec855f17ed 0x12bc25985ca97ef 0x2b3430789f49c2b 0x21fc6c48bf693eb)))) (q (q (q (w 0x37e46b381490296 0x21fe567826502ca 0x2b5c6c4840504a1 0x173c38081c30ba2) (w 0x946567826510fe 0x202c0b28dcf0d4d 0x21fe4c38c3a8d4f 0x1ed41c0834713a5)) (q (w 0x1fc43e180150fde 0x30ee17a867497ef 0x101443f855f17ee 0x9942d28acf0386) (w 0x274a43fc2510d4e 0x1fbc30683731aea 0x1fc43e18037006a 0x30242fb85fd0abe))) (q (q (w 0x10447008b6b15ae 0x21fc2eb84130e02 0x16944058acf0386 0x9443538265004e) (w 0xdce2e78e0a8387 0x44353c14906f9 0xdcc0e182f304be 0x594128880b004e)) (q (w 0xcd43f941c384ca 0x94601a8037067a 0x14fc23b814300d9 0x1af433043738a7a) (w 0xbcc50246618c66 0x300452085f890ff 0xbb41b487f10fde 0xbcc5d2436985ea))))))) (q (q (q (q (q (q (w 0x19c429c85f4940b 0x1eb429c887e8beb 0x29062e987008f5b 0x150c2d28d330bf9) (w 0x9940e18acf1482 0x2dae0e686749483 0x28743ed87e3185d 0x543f78bd30ba6)) (q (w 0x30dc56b84050fd2 0x73470a8010974b 0xbcc4c2837504b2 0x30dc60485cd174a) (w 0x16c5ce83ec839b 0x425d2c7f50d76 0x15f45d282f313ee 0x2b5c2a18c09039a))) (q (q (w 0xbcc66541cd986e 0x5940e68dd906e6 0x29040e18acf04ca 0x1a444aa8bd28387) (w 0x361461b8ad7080a 0x30dc2a1836b06fe 0x9940e18acf1482 0x37644c68d84839b)) (q (w 0x99452081c3039a 0x84470a41c3959e 0xdae1cb8374839b 0x239a1b9c9c30bbd) (w 0x234a4c6c8f903ba 0x24224fbc9091512 0x30e44754a418682 0x2a6c47e4a899536)))) (q (q (q (w 0x2a264078b471512 0xdf412b8c8f09a9 0x323c3fa4acf8a62 0x19c417a85fd04ae) (w 0x99429787ad159e 0x2c4a297c1c302ca 0xdf23d6c0851bfa 0x1eb2567c2f304a6)) (q (w 0x323c567827905ea 0x120c20a8531080a 0x70c0b282650a5e 0x1eb666783788a5f) (w 0x29c449a4ba5849e 0x70c2418d9097ef 0x182297c52f185f 0x23fc46c81dd068a))) (q (q (w 0x1fba665c8ed123a 0xde417a83690ad6 0x17f429a8acf04f2 0xbd46d74369991e) (w 0x2b3e2a28acf04f2 0xdaa699cde10e3d 0xd9e1b382e704ee 0x248a1b5c1e90629)) (q (w 0x13540e14d91898a 0xda612b83689bf3 0x37da701ce03101d 0x2fe26ebcdd714e2) (w 0x375c33885a50b4e 0x151c20285450296 0x59464784f506ce 0x138429781c30906))))) (q (q (q (q (w 0x19c41b44bf99bf2 0x1c0413c8acf0bae 0x323c1b38bf90a6a 0x5946fc84e109ea) (w 0x9940e184830a5e 0x15140a48d3286cf 0x101453384d509c2 0x2c140e182650906)) (q (w 0x2eac35b8c470c7e 0x30bc0b2852f06ce 0xdec153826282cb 0x1ac51541c39416) (w 0xd9e13c8c8e84cb 0x13dc27f80df0a45 0x13561c5869286d3 0xdf2297c2ed19c1))) (q (q (w 0x13940414a2b8ce6 0x1c7e007871e959f 0x323c0b784790ab9 0x261c13c83770a8a) (w 0x323c27f4bf98296 0x28fe51f86a0985f 0x2baa56dc2f515b5 0x37444c34aeb8afa)) (q (w 0x34ce6478a6499c3 0x333c6a9c2ed1aa5 0x238c1a089049ba3 0xd1c1a588ca9baf) (w 0xe1416a835c9bef 0x13840708c2e86bb 0x37e601e88dc985f 0x382e47c833d1211)))) (q (q (q (w 0x386647b833d120d 0xc624a7c4e1129d 0x3ec01a4e1b81b6 0x387e28b894e9c3b) (w 0x243a710c7d5103d 0x1922711c91d12ba 0x2d32712c94114d6 0xd2c46b4e2781b2)) (q (w 0x38ae6a683309c53 0xd5640d83551551 0x1a3c2a38a7d0a79 0x34da53ec7d113d2) (w 0x29f2716ca1d13d2 0x172717ce2d0ce6 0x95c036405d84ee 0xa4414b821e9c63))) (q (q (w 0x38c2148c2990d42 0xa5e1bb83750286 0x131a14cc39705ce 0x30923d0c5970f42) (w 0x3c5f04e318dba 0x26404a85989c67 0x38d61d083ea8b33 0x10325a7cc8f169d)) (q (w 0x131c5654e3783a6 0x1644b987a312b2 0x1e8e17a8bf8898f 0x2b2e2d482f316f1) (w 0x1b25bcc1e90511 0x1512581c2e71606 0x12840074e398286 0x14fa250c2f517f2)))))) (q (q (q (q (q (w 0x255464a4bf989ae 0x9fc7184955995a 0xa5e66782969c63 0x8d271dc2ed0766) (w 0x1f3c3e24e3d83d2 0x14f456485409c7f 0x390616a86da9593 0xdea721c2a706ed)) (q (w 0x145c6834e4585e6 0x59c0b483129c8f 0x7fe0ff8d5e9c93 0x1e026afcbe5191d) (w 0x1e064f4869105f6 0x13da725c27b169d 0x52c0434e4d8a2e 0x394612b8ada9c9f))) (q (q (w 0x394e47a8349119d 0x1f4a72ac38309f5 0x39443f747d39486 0xa661dc82989ca3) (w 0x2f82617c067185d 0x3c59d81110a56 0xf2c56580848a57 0x2af66fd8abc97c3)) (q (w 0x2db21b3c53106cd 0x443fa4b6d8d7a 0xee432a4e57801e 0x3966575871e8cab) (w 0x33ea72dc6330d5d 0xf0472c4cfb820a 0x11847254e598786 0x397617a83669c97)))) (q (q (q (w 0x397e5328da11699 0x29945a681951b41 0x4441c28b3a94cb 0x398e23c85449cc3) (w 0x2b223d1c4e50f45 0x397a564c069090e 0xb1c1f44dbf9b7e 0x35ce22f8d729ccb)) (q (w 0xc62733c2730ee5 0x6640964e6983ca 0x118443a418f831e 0x39b61df86b69cd7) (w 0x1dca737c46104f5 0x11cc2d54e719152 0x39d625684649ce7 0x39de1e083c30e3d))) (q (q (w 0x39e6078833f0649 0x2f2e29e8bcb0a89 0xda73dc3391201 0x146442b4e7d837a) (w 0x1aec529485781be 0x2b265648e6a9cff 0x3702740c75d10cd 0xdac6474dc18022)) (q (w 0xdae71382eb01b2 0x20c04380851579 0x3a16243860a9d07 0x13da743c3391105) (w 0xd144664e8982ca 0x39d42a24e8b8672 0x29a40934e8d89ca 0x23c460288e094d3))))) (q (q (q (q (w 0x2c40b080e49d1f 0x253473e89d69d23 0x1b24a6c2e509ca 0x15b44ac49d78506) (w 0x23e444188e69d27 0x330c38585fc9d2b 0x330e40d86a08e17 0x2c3a36cc4dd0db1)) (q (w 0x11ac5f74b0f85ce 0x35de3378d7697df 0x57a02ac5a900a9 0x169c561415f85ca) (w 0x30a61748c289587 0x38f21b1c2d506c5 0x18f45f04e3d858e 0x1fe16a807e97c3))) (q (q (w 0x37b2598c19d1661 0xbe445144f589ea 0x2e6e0338b9a9147 0x70a6ccc5a71b31) (w 0x19c46f841c385ce 0x37c64228e709bdb 0x29ea077c57901dd 0x10bc6ba45798ffa)) (q (w 0x2e1e38e8b8694f7 0x13da250c14b0941 0x304c65c4cb7996e 0x131e60984c69973) (w 0x2e6a0afc39902bd 0xbd46f64b9b873a 0x15e62bc81ee9aeb 0x32da53dc00b14f5)))) (q (q (q (w 0x186c3714cb789c2 0x1e0600e87808dc7 0x1f6e00780110fb5 0x1ae61e086b91cb5) (w 0x37b646e8ad31225 0x1ac2738caf715c9 0x396a72cc6bd1cb2 0x39645758add1cee)) (q (w 0x38e467d4e598d7a 0x18345654cfb88c2 0x38e6351869f0742 0x107272dc2651d09) (w 0x52c3b64e9782f6 0x164a3b6cbe105ea 0xbb41974be1834a 0x3a6e13c82629d33))) (q (q (w 0x2c62f852f16a5 0x50c0e1452f885e 0x263a0e1c39700da 0x150a4c7c60b1d0a) (w 0x2d9a5a9c4611b8a 0x5543494b678d7e 0xd401b833282ab 0x3a76143898e9b8b)) (q (w 0x1d7a74fc28303e1 0x296429f4ea19632 0x11f41674a598a8a 0x31fa167c44d0896) (w 0x390c1bd4c7f85e6 0x816102823c9c87 0x22e44ba4ea38586 0x182a752c8551112)))))))) (q (q (q (q (q (q (q (w 0x1ac2753c06900ce 0x21fc0414ea98772 0x212755c1490f46 0x14fa756c98704b2) (w 0x7ba515cead1456 0xbd44f74eaf850a 0x3ac61698c0e93df 0x390c56d82f30109)) (q (w 0x108401b85c69d67 0x170c25885c69d6b 0x12b425485c08963 0x171c45585c09d6f) (w 0x3ae62d387f49157 0x3aee345843d0479 0xe401989c10891 0x3af64c3853d1bb2))) (q (q (w 0x172c4e581c50d4d 0x7143538c929d7f 0x24c2105c5c30416 0x261c75c46a78c1e) (w 0x272c31c8e569d83 0x35644e54ec38842 0x2b2c31c80109ab3 0xdd424489d69d8b)) (q (w 0x3ab46bb81430a76 0x19d475f86431456 0x275e6ba8baf0826 0x171c2e082ad0c85) (w 0x4401c8d58855b 0x35663d18eab004e 0x261c31b8acb010d 0x3b1e72d880a9d5b)))) (q (q (q (w 0x171c764c5d31d85 0x2814765c0370072 0x5244c3896d0726 0x2fc0f8496d8a7e) (w 0x25b46ba86749d9b 0x3aac7628eca92db 0x10844eb4ec5930e 0x3b14302898709a6)) (q (w 0x284411e81f089a7 0x14ec1c88ccf0726 0x35dc1548a2b06ea 0x82c2df86430546) (w 0x181426985d3055a 0x25b43398ec5175e 0x14142e541f1930e 0x12a456185d5199e))) (q (q (w 0x2342568eb708ba 0x129c25185c089a7 0x12c44c28ccf0912 0x24a455989268a0b) (w 0x24cc559893092db 0x1a4440489cd13af 0x128c2e54a1186fe 0x1b4253c489094e)) (q (w 0x28444c2837504a6 0x18146ba89370826 0xdfc54486908827 0x39f44c284050e7a) (w 0x107c25885051342 0x15040a184130ba6 0x3ab45d7860509a6 0x7c64c38ec103e2))))) (q (q (q (q (w 0x3aac72d8ec91ab1 0x2eba209c1f10f46 0x3b32269c4130f46 0x2f9c15483750722) (w 0xbcc132820b0c86 0xdd415486428a0b 0x24dc2108a111d7e 0x134c17985050ba6)) (q (w 0x104e0f887a30826 0x24da269ceb9175d 0x14cc33a45059422 0x134c179850506ee) (w 0x3ae40f884131d8e 0xe42e341f18f46 0x17344d64413806e 0x30ea0f8c1f109a7))) (q (q (w 0x388435047a389ca 0x26b6307859d0bca 0x22ac27389970b85 0x28ae2728412932f) (w 0x5b425080831d85 0x11e472d855d1b4a 0x174c0f885450a7e 0x5240a58ec282db)) (q (w 0x3b2a0b6c5d302da 0x37340b684e50106 0x7c41db83b5132e 0x5b41db8da882db) (w 0x398c533416d83e2 0x3ae4760814b0943 0x5b60b6866f0b4a 0x14f23d1c7a3010d)))) (q (q (q (w 0x299e40584611cb6 0x2b0a3d1c7a302d9 0x34f2544c4ad0952 0x14f42a2826506e2) (w 0x2692561c2f3153a 0x27e43474be78c6e 0x14f42a389f9926e 0x16e425a4c3b9d6e)) (q (w 0x16ee2ea8ac30b76 0x114449989ad1261 0x299c61d89370b76 0x1e8c0b683a113aa) (w 0x11845f345bb83e2 0x1a8475888f894cf 0x24c4484859d0c1e 0x1cf4561c9371266))) (q (q (w 0x299c26b84b1037a 0x14ec29984a697cf 0x6f40df837b1606 0x1414561873d03ce) (w 0x299c5f38dbd0c0a 0xbcc1d985bb09ae 0x5b40f883a10f46 0x98c0b78ada894f)) (q (w 0x11e4132816f8aba 0x21c0a589870a8a 0x129c33785a70b4a 0x265a0b6c16d011a) (w 0x5b40f885cd076e 0x3adc7278544894f 0x5b42e68a2b094e 0xdec534851e8a67)))))) (q (q (q (q (q (w 0x198c1ed83d50d1a 0x124083873d0d7e 0x8340de81c51a36 0x12c436185c10406) (w 0x267c253808b0c5a 0x7c4299801305e6 0x261a0b6c16d0b9a 0x5ba0f8c14b0942)) (q (w 0x1514132808d08ba 0x3ae40a5898703e2 0x5b433785a70b4a 0x24a4307892682db) (w 0xedc3218ebe82df 0xf6e17980130112 0x2372250c6a71265 0x129e48189131782))) (q (q (w 0x14ce15282a90b85 0x3aca2aece9b06f9 0x9742ff85391d3a 0x20b22ddc0270c72) (w 0x265c15785d30842 0x1a36008825906fa 0x1a9e25784b30b81 0x267e0b687a38b0e)) (q (w 0x284470a8d530421 0x52c49b85871b76 0x267c2ea816d175e 0x14141bd499f9b12) (w 0x2ebc3468e15038a 0x267c33984e50a6e 0x2d2c108453782da 0x1a362dd85d51c2a)))) (q (q (q (w 0x395a4cfc4c50e25 0x14dc3d185bb0d1a 0x299c008468d82da 0x14dc0b685bb0d1a) (w 0x2c4c53385868b77 0x5b429b85bb09ca 0xfa413a82628a6f 0x64404485051976)) (q (w 0x14160b68537033a 0xbcc1ed8a1f0415 0x1414044808b0c86 0xf6e0b68537033a) (w 0x24dc282cafd0d3d 0x30242fb85470c1a 0x9e41bf845f131e 0x20c17a86e1052e))) (q (q (w 0x5241ed887f0abe 0x2b3c0b68537033a 0x5240ce83db10fe 0x157214bc16d0a6e) (w 0xf6e044808305ea 0x27e214bc4d3052d 0x33842ae85470742 0x5b46dd8b130296)) (q (w 0xa5c2d285a70ce2 0x37140a5855c8a6f 0x6741ed45bb9be6 0x169c2d285370292) (w 0x2c120b6c16d052e 0x190410542978796 0x169c17980111b56 0x1084320882c8417))))) (q (q (q (q (w 0x15f472b45378022 0x1aec1dc8b4119ba 0x18ac649468d82da 0x1a342bf8b408f47) (w 0x1694321468d82da 0xdc04284130b92 0x18e42ff498f8072 0x2846698886693f3)) (q (w 0x22aa533c2091aa1 0x18dc7354a698842 0x2b3e31c8cde9587 0x2b6e35d857f1961) (w 0x2bac35c85cd0f45 0x192235ccadb0d76 0x1e8e2628c07193a 0xefc3578bc51b1d))) (q (q (w 0x2bae56d86bb1cfe 0x1a1a57ec60502c9 0x30c08d4b038b6a 0x151c3f28b4d1686) (w 0x131401e87130c92 0x174c30287db02ca 0x543068b030826 0x1d6a581c00f0022)) (q (w 0xb6c3e183231c5a 0xe841dc8b3b06c2 0x2c0c43d86af0ce2 0x2bac62f80f1067e) (w 0x445ee8e330fd2 0x1ae456d805b001e 0x1ae635d8caf193e 0x1ae2575c57d1465)))) (q (q (q (w 0x3c21780111bbe 0x1aec56d8caf15d6 0x13846c58b4c8d73 0x2c4e5e783789607) (w 0x2fca5a0c9a902c9 0x203c4f48a2500be 0x253c0b2868a9783 0x341c06f8d5f0a32)) (q (w 0x13f24a7c51909c2 0x1c047024bc581aa 0x3c0194bcf89ee 0x2f9e1338d7e8067) (w 0x296261dc2ef1b09 0x324a64ec6b7032a 0x155c2084b6f96de 0x15f42bf8a689977))) (q (q (w 0x29640348a1a94d3 0x3ad250dcbcb08ca 0x82c1b3867105ea 0x33761dc857d0afe) (w 0x131430682511941 0x1f6c6498111002a 0x148c06a808515ba 0x15fc2be8b4d09ee)) (q (w 0x337e35c84e106d2 0xee42be857f0416 0x1af45b74cdd99ba 0x15f42bf8cdd0c56) (w 0x24ac4cf894696df 0x33760d583e8933f 0x9d466e852301c5 0xe4c6f781490f5a))))))) (q (q (q (q (q (w 0xa5c2a38c8f0aae 0x1ae45ae863f03e2 0x38e1dc84e116de 0x5412884c51941) (w 0x82c3ed871f0222 0xa5c071853f0292 0x2d7431f81f10c1a 0x2dbc35c83b909c2)) (q (w 0x151c0a48dee81c7 0xee4071836912be 0xa5c2708b5d0c7e 0x21a071c6b916de) (w 0x26720f8ceb70b4e 0x38a1c9c71f0fa6 0x384a071cb6f16b6 0x30dc1058cbb15ae))) (q (q (w 0x101435c857d0afe 0x13840718e0101c6 0x155c2988ba481c7 0x318c27b420b991e) (w 0x82c042814b1606 0x15f429b84e10796 0x1c5a105c6b90afe 0x564047833d03be)) (q (w 0x1f040888e730ca6 0xda450e8b1912d2 0x1fe43ff87f71002 0x2ba42ce86790a8e) (w 0x1e743bd84c5158e 0x3c3ed80150fd2 0x13841058add0a5e 0x15fc2be85370abe)))) (q (q (q (w 0x38c35c85df0426 0x1fa2047c0e31682 0x183431f85370726 0x261c228814916ba) (w 0xa5c270853d0a7e 0x267a105c6b9011e 0x14c6306852f94e2 0x23c105854716ba)) (q (w 0x1af45b8408f8d72 0x214c1b487c28417 0x10bc7198ddd1682 0x10841058add001e) (w 0x174431586b909c2 0x15f429b80e3011e 0x3974042420b8afe 0x29c456e47178796))) (q (q (w 0x82c2a387170fa7 0x1ae42be857f0a6e 0x23e071808f0caa 0x38e2be857f0d09) (w 0x392c5d583cd0d09 0x169431a876d01c6 0x318c5a6408f811e 0x1ae45a08cb7010a)) (q (w 0x15f42bf8537011e 0x19564ca86788417 0x1c5e35c8add0c1a 0x1f0c0618a7b00fd) (w 0x19c45a08369169a 0x54262871701c6 0x2cec56e87db001e 0x14dc04784e10416))))) (q (q (q (w 0x82e35c857d0afe 0x29c44958b11128d 0x82c4cac5470f87 0x29a4105c6b90abe) (w 0x54262871694d3 0x15f43ed8c93001e 0x3a1c48047178afe 0x366c477891f1222)) (q (w 0x83c66f840510d2 0x2142e484e7040e 0x166c21087170c82 0x15fc29b808f14d2) (w 0x265410586b90afa 0x2db4105c6b90abe 0x359c654814c8a6f 0xda4295471782ca))) (q (q (w 0x14dc56e800f0e2e 0x15fc04786b909c2 0x14ae10585d10afa 0x14ac2a38b6d0fa5) (w 0x324a295c20b0d72 0x15f4315852b16da 0x2c12105c20b0afe 0x2674712452b8782)) (q (w 0x1fe43ff87d11632 0x13141c28a928a6f 0x24ac4a3891f1202 0x1ada29bc5370cf2) (w 0xda429b860d14ca 0x1c0422886b9011e 0x1c5e270820b0a7a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(4,2767335909264548052996),(5,113261375897751),(6,140200014921897),(7,113261375897747),(8,113261375938718),(10,131952268165232),(11,98967321829435),(12,5608350661152870907909),(16,1720444882751307807),(17,208913316675613),(18,10403119255),(19,129758144192687),(20,10872832007),(21,92367500042293),(23,1324083581899038754),(25,927837191622869129),(26,10872873106),(27,11208507538),(28,13355991186),(31,145140366901257),(32,145140367032329),(34,11275534473),(35,13423018121),(36,13423149193),(40,279798931323641768027426439172),(42,8892402629444485013660),(43,139650057699387),(44,15089778950057228369924),(45,140204444393625),(46,11476992165),(47,125731753547593655125327897),(48,414363605069635620),(49,140200014823574),(50,1387139475112747028),(54,13691617436),(60,11437233557519181594646),(61,14942214005766452543494),(62,959366238378950809),(63,32439351549972),(64,1017933376781697187),(65,10872938642),(66,11745378450),(67,13892862098),(71,1148538315798544571),(72,7822234736653147332760),(77,140754603065531),(78,572008834420686870),(79,140200283398310),(80,11437233557519181594649),(82,140203907702971),(83,1540281105843150873),(84,188572821504050),(86,127242468005662085500534803),(92,12987656376651138957344),(95,14228611241),(102,1243008891927830546),(103,74962256325243358967824455),(107,4464364296557258154004),(113,9408911458562966511790),(114,954848893111279762),(115,954862087519248530),(118,193522570059856),(119,227057674887247),(123,103373414390132628451999768),(128,86871620378770),(129,100065759912082),(130,132507057873052),(131,100066162565266),(133,8120918038),(136,927840490963058740),(137,14027415752),(138,209463274078240),(139,12101964941685715771400),(140,103373488123058029636821012),(157,1270046982970499095),(168,12550856873),(170,3394471156330082484244),(172,1585329197550215197),(175,102816619602077),(178,129758010237125),(182,1144051209248342203),(183,8855491107653075984456),(188,210015244001311),(189,188021991923734),(190,1657386792661655593),(194,115463853326510728799469599),(196,188579666862087),(199,972882533544042632),(211,1297054836638056472),(215,88521290514584),(218,1342130966160039973),(221,32340942642723846604742678),(225,70730241040197231972810914),(230,68312536988428612933058722),(233,188022797148227),(236,188180185188519328770460614660),(240,1541591888941272553707278082113540),(241,806239452397854856),(245,94569275629730),(246,98967322140834),(247,98967590576290),(248,127557242019986),(253,1369121227842879528),(254,1324087980348203042),(255,788222854529573000),(258,8560113505701809430664),(261,9408893442514921103560),(264,819750800968704162),(267,11437553315291949621286),(270,12550856854),(275,752757008528485587979675664392),(279,188186834760201105790816354310),(284,8560095491302897246344),(289,1548409),(293,1342104578082299938),(294,933445177185323512411352776708),(296,7010492411421733101621),(301,1058459173606678686),(306,14832795821),(309,1080961229026328744),(310,1085496718383431846),(316,855786745484386458),(317,1071985919098699949),(319,25501851693),(320,72544330885527005354639528),(326,1769969080590188548),(328,115463336817676664395079716),(331,140202632241327),(332,9408897943914518372533),(342,76775645036654204500426950),(348,1369155862660481064),(349,1369155862660497452),(350,132506923385002),(359,72544109439018734414512264),(368,52173740461114651251205836322795208708),(379,188022797180995),(385,104465887043753),(388,140200014946454),(391,193522570068048),(405,1720444884228071486),(406,8781713157805590405283),(425,572019280586596425),(426,14130701415250976718907),(427,60154584787939097284918159525682847803),(430,1414164371814653994),(432,481917599480193065),(433,1414162722144469018),(435,67405768890801585246396594),(436,74961518342881623808704693),(437,8080633278769701134483),(441,631424382291846665559384572079),(448,729663412506599535),(449,98966449619093),(457,74961001658378581130960970),(459,112162871140533),(468,1720444884227678255),(493,8633932013240480686234),(503,6308986960),(506,7822369846291974095000),(509,1878046129221296178),(512,1468227909583437895),(518,1459208065542299714),(520,13691846853),(521,127558516752530),(522,14228750533),(524,14093884491595489140783),(526,1468216364308684866),(528,13826064583),(531,11437247068867953737750),(532,11073953890),(533,15089787958356128956422),(535,113261375971486),(544,99516809379987),(547,140200014921894),(576,9445818464106941358256),(583,1477224113386323976),(584,202317723590735),(585,23891075107),(586,7139687983347417645198686195736580),(589,140203504746662),(592,1080992567657488495),(594,8560293671679284551816),(595,93701122785877303921459262),(600,127558517121190),(607,193520355352649),(611,3925083617061781419952412678152535570640846852),(616,114912791199944),(617,2040049),(618,208913383727149),(627,113262516822174),(628,16711876777),(634,8634062631925674623125),(642,572017632124567612),(661,17114579119),(663,1117024662405890140),(664,1117024665023873116),(665,127558516859051),(667,614090803668702542788654121034),(676,1585318751988457545),(685,1116993324109987880),(686,70729171052474814881349786),(698,1085496718383661222),(699,127558517063846),(700,8781505961982738923685),(704,17047478490),(706,124258908283043),(711,3219781),(714,1715923141249335328),(716,23623073809),(733,70730240977146837323890850),(738,1747423596542001192),(748,1540300897052647497),(750,136903493492905),(762,71032767728592055201939643),(770,16108069098),(771,69826572566576),(808,202317723713553),(810,66528037683280),(816,1148550411970019503),(818,9445818463007429746864),(822,231453774987314),(834,1071980969953968286),(838,136903896236219),(842,71939757254721205549359317),(850,572011034853228594),(851,127558517252303),(853,112162468438180),(858,140203907596463),(860,140204444442837),(865,8781695138457600770206),(866,1720478423561011327),(867,14499438098204019703812),(868,15234908266),(869,14647012050793696116740),(870,423388946467561504),(871,14794631044877875544068),(872,1085471976418779296),(873,3394471156330082484260),(874,1540282755714572313),(875,202866204311632),(876,1751945887061426180),(877,227055728476210),(878,25501851677),(879,3252489),(880,1004406083547447455),(881,7707630119709252583934787307225092),(882,14610163604140780027908),(883,549711876443420933127109247128),(884,14942204997467551956996),(885,140754603040951),(886,104465886896278),(887,12987363615186629656656),(888,14610172612439680614406),(889,130869245464505973024653331),(890,127243058301481241373081635),(891,11437233557518980358191),(892,481930243662561321),(893,3514711),(894,3514715),(895,66524413362229),(896,13624737989),(897,3252501),(898,227057674444855),(899,119998506065966369440251928),(900,8117540287063797620936),(901,8707921672961711882405),(902,3318039),(905,62129789698128),(907,77077876491551264254632136),(908,3547417),(909,3186971),(910,2916357),(911,1117005968963780728),(912,9150422829054728585242),(913,102266125508775),(916,3318049),(917,3383643),(918,3416379),(919,77380661348776582005170366),(920,3186983),(922,3252519),(925,3449129),(926,12550840484),(928,3186987),(929,139652272644191),(935,100617259638807),(936,3252549),(937,3449141),(938,950360138031759506),(940,188188649182078809048271159300),(942,10872873109),(945,3113051),(948,25637150847),(949,3416411),(950,1148547112294113455),(951,229254751731762),(953,188185324230183448801647394820),(954,3187007),(955,193137688850243785514731831302),(957,10872832005),(958,3219787),(960,1032471614103229631809125130256),(961,126951526156315762056364036),(963,25503154388),(964,837753097467387927),(965,3252551),(966,188180185373013794954013704196),(969,178125917454405),(970,3481929),(971,190221686366234),(973,3187019),(974,10872832017),(976,960747860090075234451061276704),(977,4169459615446140887081),(978,579413369298807706251911594146),(980,188030649090118),(981,7379206587923457818631),(982,918838790138970266),(983,119857640259674),(984,102265454215226),(986,92369849565224),(987,89070643593240),(992,3514721),(993,1117024662405759068),(995,1153061708312854623),(996,3113037),(997,3481957),(999,3383659),(1000,3416427),(1002,3481963),(1003,3187055),(1005,927851486079336520),(1011,14351918195407746891782),(1012,128653733281898),(1014,3468303168071438483481),(1015,139648849559678),(1016,136350314676344),(1017,100066430959670),(1018,14228406418),(1021,1153024870512304281),(1022,12080996517),(1026,194071386259504),(1027,4169387549606235471904),(1029,129758144454863),(1030,119859250438202),(1034,14056842373115293614154),(1035,3137905),(1036,16711753881),(1041,1071980969417171119),(1042,210015244394575),(1043,16711852233),(1044,69827109019703),(1045,208921840533684),(1046,130855172694179),(1047,71939757218683061540380835),(1048,23575750731575332442406918),(1049,8670825501388973662362),(1051,195717969240100),(1053,851282594758877330),(1055,1148550411298611366),(1057,1148548761762881719),(1059,119860593516741),(1061,66527030820914),(1063,65592084932391524614971538),(1065,66527030583337),(1067,75263491403740715653734536),(1069,103915124465826),(1071,66527634800690),(1073,210015244632155),(1074,139649251500085),(1075,815249400364548244),(1076,117110136438931),(1077,1657386790648389673),(1078,124259109609619),(1079,479136349876861461947115259306474276438020),(1080,71939757254709658328064167),(1081,1747605566588583940),(1082,8855509141299683492042),(1083,11437355163505415086118),(1085,130857051635858),(1087,1058450378587398298),(1089,32439351549993),(1091,74962256325243360108675238),(1093,119857640259677),(1095,7969952806079697199254),(1097,1333096279584350225),(1099,7646748228272973824708434924191748),(1101,1541619128760588146333754964705284),(1103,112161730027669),(1105,69822948220969),(1107,945879890103870767649855569975),(1109,1044959372189941918),(1111,8892235963821471350937),(1113,8560194570494699405465),(1115,981897980142665818),(1117,8560307168732660514982),(1119,8560262144282467025032),(1121,140754603040943),(1123,1076482920313839767),(1190,8080628783416545288344),(1191,1121516718034165913),(1192,815249400431665300),(1193,544994384287301682),(1194,7181082669),(1195,6577422404),(1196,14462598659850004201478),(1197,1582191371073917402547305542893572),(1198,1720444884026351671),(1199,104466155479194),(1200,9408897944465281007823),(1201,116558433542167),(1202,3137657),(1203,2809977),(1204,3383607),(1205,3088695),(1206,14094393464880949616712),(1207,14351864145614343290884),(1208,188181697009966716149051817988),(1209,14499483139698522718212),(1210,1582216129875072045039775274549252),(1211,8781708649255677542556),(1212,855784546461147305),(1213,4685788276936268890137),(1214,15772303538),(1215,140750240325787),(1216,7969898756287098986646),(1217,11437260579666835947545),(1218,855787295844130979),(1219,999920078253678739),(1220,1720444884227596335),(1221,3088741),(1222,116560313516069),(1223,9372026980912195715218),(1224,193522569969696),(1225,27984879669),(1227,1044959372189884574),(1228,14228742341),(1229,3121515),(1230,199018987479114),(1231,9150666034429723263068),(1232,136902486597795),(1233,199018987479082),(1234,1071985917487964323),(1235,2711877),(1236,15906439365),(1237,100617462005910),(1238,572019282264277054),(1239,38387453335714659312222246),(1240,3137879),(1241,231454378967090),(1242,19932323896),(1243,3514697),(1244,999919528028291269),(1245,128656686538949),(1246,1148550409621127334),(1247,3383611),(1248,16107839691),(1249,1148542163082404009),(1250,25502113852),(1251,3023129),(1252,3088753),(1253,8781668105864518811794),(1254,3383679),(1255,4686017981958144327735),(1256,210015244214327),(1257,572023680512278584),(1258,8855437074908613066961),(1259,1720507014756073599),(1260,1153054008375845024),(1261,4464364289959383040008),(1262,104465887043734),(1263,210015244476478),(1264,140200283381914),(1265,17114800360),(1266,27985150012),(1267,27985141820),(1268,3416445),(1269,66526627987512),(1270,17181909161),(1271,986392784549527699),(1272,3481897),(1273,193528073011232),(1274,572019282264440880),(1275,93699573259359712713261094),(1276,1058470170803429546),(1277,1153054008510062752),(1278,29621708125840470060711961),(1279,1148547112294277310),(1280,69827109044280),(1281,1585329197550215200),(1282,1058450378654703779),(1283,27505239355246035083657239),(1284,3440700),(1285,855787295844245658),(1286,210015244378174),(1287,136903694819497),(1288,64079746962663132638675090),(1289,25569468472),(1290,3449209),(1291,3514649),(1292,4464440851152175808532),(1293,70730351788228314702233751),(1294,3416421),(1295,136904835711175),(1296,3383639),(1297,3416373),(1298,3449175),(1299,1720568580225490976),(1300,3088737),(1301,1044959373062463650),(1302,210562785607712),(1303,100617462030486),(1304,69827109437502),(1305,140754602934479),(1306,25636626494),(1307,210562785624134),(1308,2924855),(1309,8892402629995650220201),(1310,3137917),(1311,69826371092542),(1312,954863184681312297),(1313,3448953),(1314,69827109306430),(1315,8523817022),(1316,3407993),(1317,67103463608383188885553298),(1318,8121049156),(1319,837768498012176421),(1320,53882244448306),(1321,140754602934455),(1322,77380661380308926490812592),(1323,9445818460806728736944),(1324,8634076146023964197018),(1325,102266796671027),(1326,1071984269831037091),(1327,824258248819630228),(1328,1044935730676441224),(1329,1117025214779031651),(1330,67103500542409780936302778),(1331,1044959370646274217),(1333,1080992566852010065),(1334,7748194939218750526739385363333126),(1335,3121273),(1336,991324),(1337,562167573919715774491444159240730038108166),(1338,13577312605486631591981),(1339,3416156),(1340,3088476),(1342,15385584477001659301995),(1343,9445881487010913714336),(1344,206716306628633),(1345,1044934630695002248),(1346,14315015698961427202052),(1347,945885326617211867331729629209),(1348,113813078073507),(1349,1144016572014460980),(1350,3113149),(1351,140203773296739),(1352,195719647043657),(1353,62129789599804),(1354,89071113412759),(1355,153826075057111709574152350216366183202820),(1356,11437553315291882373142),(1357,23891632196),(1358,124258908332213),(1359,99517749035069),(1360,103366375415956),(1361,3615985221895981555737),(1362,138665908974827849842021269512),(1363,193520355352608),(1364,3416124),(1365,202317723410480),(1366,202317723713609),(1367,103366375415972),(1368,25636626542),(1369,210015244656747),(1370,28253634596),(1371,6577422372),(1372,53881573097508),(1373,25703497764),(1374,38884422113922013366774196199052525724),(1375,23891632164),(1376,66527030607908),(1377,8855495625552529318092),(1378,8120975396),(1379,8121049124),(1380,326710621584488502368468679596648783364254),(1381,1071985916682657955),(1382,1720444884228071518),(1383,1058473470948925609),(1384,1585329197416144969),(1385,1540282755110592537),(1386,1873567271356948535),(1387,990912328102273171),(1388,71939757254703061325463722),(1389,140204444442783),(1390,9408956492909703970936),(1391,130857723322570),(1392,3449143),(1393,3137847),(1394,1585329197550370889),(1395,2891897),(1396,544997683627786313),(1397,140754602909903),(1398,69827109437534),(1399,72241988714110318246510746),(1400,6715425557287482589209),(1401,140754602672239),(1402,855787295844262058),(1403,3121505),(1404,8120926264),(1405,69826371108956),(1406,1080992569067528389),(1407,7969952806079697199240),(1408,210564060921936),(1411,188026622558290),(1412,8892393620596835541168),(1413,208913383776309),(1414,124258908299445),(1415,12550823988),(1416,62128715956297),(1417,470473738852105051520273391762),(1418,1121527164266946726),(1419,69826572419145),(1420,3481969),(1421,188029843783762),(1422,572019282264440905),(1423,1071984269830987939),(1424,1810553),(1425,119860459299015),(1426,3137596),(1427,140754603040990),(1428,837767947586076827),(1429,860289794953273506),(1430,1153024870512328767),(1431,140203907727582),(1432,990912327363870879),(1433,959370086871089299),(1434,14056698238133592277017),(1435,28186492957),(1436,3449161),(1437,927843789497942074),(1438,16712081624),(1439,140754603040958),(1441,3449113),(1442,188574767890526),(1443,3449189),(1444,140204444573918),(1445,124258908332215),(1446,990912328840544404),(1447,8670969634171584471212),(1448,72544109439017634902868104),(1449,8670960626971926872218),(1450,25703178293),(1451,18611443550921692742165749514184556548),(1452,71335294344902343740719266),(1453,17114734814),(1454,140203706269883),(1455,71335294344912241560273103),(1456,8043757814362546061384),(1457,119860995547231),(1458,71939794188739549450199195),(1459,16712081577),(1460,1751954682080706564),(1461,115460667695267),(1462,17114734767),(1465,12986931216838931570757),(1466,855784546461016217),(1467,100617260621977),(1468,71333560148283137287602345),(1469,1157529020365422758),(1470,981884784526180375),(1471,4685981961958627696695),(1472,210015244214303),(1473,210015244181535),(1474,104465887019177),(1475,1603459593328459812),(1476,3187015),(1477,130857454813255),(1478,819738703185780789),(1479,104465886920727),(1480,3121521),(1481,69826572566601),(1482,62129789435952),(1483,104466155495593),(1484,14631469139),(1485,99517077889177),(1486,10805797016),(1487,14631469149),(1488,7416352313939464470676),(1489,115461338865827),(1491,112712022794402),(1492,188029843783702),(1493,140203504943294),(1494,188022797328454),(1495,9372026982013049520274),(1496,188025011920966),(1497,1724930339832782873),(1498,130857655910566),(1499,954871434978828435),(1500,7969898756287098986644),(1501,25501802525),(1502,110629847080983237082071076),(1503,8120664120),(1504,14056842353321668034585),(1505,1144028117624897718),(1506,7969952822025031721107),(1507,12818833529),(1508,9482711950605160300746),(1509,8191340772507713486999),(1510,120407396180123),(1511,66499000725603520987332794),(1512,1720444882952609847),(1513,1603410121077178436),(1514,1603421121025130564),(1515,1004404981955256466),(1516,115461271264297046370148446),(1517,128657491050589),(1518,927837191354384408),(1519,1085498367248244934),(1520,1585318752055173145),(1521,990912328840634522),(1522,130304276013204),(1523,39216972425023949205077171292744253602),(1524,122606352302232),(1525,139652607492189),(1526,89464975092337560468619289),(1527,1486237360290619461),(1528,819747501359702073),(1529,1540282754305286169),(1530,117110136520861),(1531,16644735068),(1532,999920078253408339),(1533,136354072559709),(1534,11437260581316170539046),(1535,17047437407),(1536,819754099503210553),(1537,819754099503210588),(1538,11437553315291949621270),(1539,195720250826793),(1540,990912328639266975),(1541,14631469151),(1542,119858847801396),(1543,210563054059570),(1544,4605253625518431244175993409098500064176816132),(1545,23623090193),(1546,140754200207561),(1547,106396097874054522259865624),(1548,1067470223769706644),(1549,140754200207513),(1550,13624737991),(1551,128106796474565),(1552,107898658781172032686293012),(1553,206716306628649),(1554,21103076649220553042591711637287256068),(1555,13577312605486631477289),(1556,103366241099939),(1557,118479416146543790858043398),(1558,732949361370965355011336642568),(1559,986405429537317021),(1560,23891435556),(1561,14093884491596361588791),(1562,132506923630790),(1563,128657827389637),(1564,195717633581097),(1565,14094360739),(1566,23892369444),(1567,12765570287405265018909),(1568,202317723713613),(1569,130857655771315),(1570,7969898756286897660052),(1571,131407344656581),(1572,7139640941020871595131666516082692),(1573,12986931206393436872736),(1574,1720568580225597519),(1575,136355146301539),(1576,1333096278779002897),(1577,139650259116158),(1578,136354676752504),(1579,9372026982009962094644),(1580,8120655925),(1581,103915929772194),(1582,25501851701),(1583,927841590474686518),(1584,188022796754963),(1586,231454378729513),(1587,13577375657530682105897),(1588,153941828894725),(1589,58487938591320069111708987278722465796),(1590,4259921471595009711509078536024762669326188548),(1591,1585336893124976672),(1592,69825297104956),(1593,72846340938953988660068514),(1594,13691756725),(1595,180325209153544),(1596,24696987665),(1597,11437233557518980341782),(1598,209465488687166),(1599,129206710657187),(1600,544980639586648086),(1601,1657386790178627625),(1602,129206710624419),(1603,93696436758871651297673241),(1604,124259512279187),(1605,1116992771199557683),(1606,1927017100693637863179502787624964),(1607,121510733455532),(1608,1657386792662065245),(1609,1071984268488851614),(1610,25501802541),(1611,1071984268556181670),(1612,11363640238757300838436),(1613,1896048432230342692),(1614,631421359755887156658412568735),(1615,17114800297),(1616,544997684701429816),(1617,1143997876691984407),(1618,1540274507968077849),(1619,25569280068),(1620,15906717853),(1621,959370086871089305),(1622,195720250826797),(1623,17181958319),(1624,140754602934431),(1625,193524851785820),(1626,132505044328614),(1628,58487938588842074040215266024526757892),(1630,1144016572014461054),(1631,544989434740121641),(1632,544994382542446633),(1633,228706942304318),(1634,1121496923871936648),(1635,1585317651738239001),(1636,846776247694762153),(1637,72542412176413472540459100),(1638,115463853326510728799469615),(1639,13691756731),(1640,71637525696216612669448346),(1641,991292),(1642,1071961176664260777),(1643,10330428913095199105044),(1644,1711563576638349353),(1645,210015244656719),(1646,855787295105867929),(1649,855786745685754026),(1650,188025011920918),(1651,117572721930475793989894150),(1652,12684566584),(1653,120410684645538),(1654,100617260703894),(1655,14094319715),(1656,15237262836703147900950),(1657,112162334195860),(1658,1540282755110592543),(1659,1630372891680661546),(1660,140204444598462),(1661,596758131666383892810003243195),(1662,140754603065503),(1663,22951976982),(1664,116552125300776),(1665,9445818464107210014889),(1666,107605761446326966176481300),(1668,6936791017816621072532),(1669,25502113869),(1670,66527030706212),(1671,7969813182946242404488),(1672,127558517047335),(1673,1071984269831291080),(1674,140203772854423),(1675,14094136730561775919198),(1676,1585318752055189529),(1677,14027391175),(1678,7822234736652945916055),(1679,8781695138457600843934),(1680,1711570176124502061),(1681,1720444884227645487),(1682,1540282755110658079),(1683,14094852773211955413023),(1684,837759151493054619),(1685,4464440851153048338457),(1686,3416155),(1687,8560099994902725992584),(1689,999919528095088794),(1690,94569275646117),(1691,1711563583618695275),(1692,104465887043750),(1693,15234949266),(1695,136905372639385),(1696,855784546662473897),(1697,995412076083191954),(1698,851279846181159064),(1699,140203907596478),(1700,132507191459991),(1701,131407411396759),(1702,113262516953269),(1703,1144027566728003710),(1704,8560307164334278385830),(1705,103366643867802),(1706,207268747133008),(1707,1085476372988846238),(1709,1148518521434792089),(1710,1148545462221480102),(1712,70125519893996081396629640),(1713,846776247359185044),(1714,116560716267581),(1715,8634067138824910708890),(1716,132502493905032),(1717,118477608298068373619736582),(1718,927844338582708382),(1719,12215083159),(1720,596759038692808011505621967018),(1721,8781708649257825427661),(1724,93700901289807439196512309),(1725,1603398026851606581),(1726,115465550999020521906536510),(1728,103371791337882714293026871),(1729,69826572542025),(1731,4563894308),(1732,14094393507),(1734,139654083772511),(1736,116561655242833),(1737,8634062630276407222431),(1738,115461271030077425455972411),(1739,104465886888082),(1740,130855978188963),(1741,8120975428),(1742,927842140230459543),(1743,1693493114512064568),(1744,102265185853589),(1745,918833841732616340),(1747,990912328102043799),(1749,1148531167496462499),(1750,15705210979),(1751,1053953926456688786),(1752,139654620708959),(1753,10872905879),(1754,8855274923878597517424),(1755,990912328840503455),(1756,25703571492),(1759,70428120337833205308014750),(1760,1080977171944816752),(1761,1144030866068373672),(1763,8117553791813754970268),(1764,945856539209826452),(1765,9372062984418702459000),(1767,128106930692293),(1768,112162736890010),(1769,9371765743541136859193),(1770,1711504210326356088),(1771,6863008542919232012345),(1772,579423041886100376784526074018),(1773,100617461989524),(1775,1148547108737138834),(1776,8634004063687424286788),(1777,5172628537921050188437159993917508),(1778,1058461373300990098),(1779,17114800344),(1780,1071980969417171113),(1781,14832697541),(1782,103372529342778942411227218),(1784,56217854791930927072509980),(1785,104465887019183),(1786,824258248886730900),(1787,810731503931039785),(1788,9371630605861944369161),(1789,7600896323567142273179),(1790,77078171639458092874580036),(1791,855784546461147286),(1792,999919527893991621),(1793,25569353796),(1794,8117553799512148492474),(1795,122608030015637),(1796,116011228913830),(1797,954863188641259577),(1798,8117553796212875280533),(1799,69827109437496),(1800,7748447747163028619411),(1802,124259780911270),(1803,117110539198617),(1804,7379517383580169338937),(1805,846776246755106969),(1806,100616186830999),(1807,8080633281519486935193),(1809,115461271048122061541998702),(1811,8117553797861740028051),(1812,8633760840166997958697),(1813,927842140700426390),(1814,229260322553963),(1815,15385584476999713144939),(1816,7707630109734470919033465816006660),(1817,927837192025522216),(1818,140750106263615),(1819,12619032164378748715077),(1820,14094370921041806483550),(1821,1058466322647048375),(1822,815246651652620424),(1823,2974053),(1824,1860040527677186101),(1825,846779546229661850),(1826,846779545692692634),(1827,8117526774615043907737),(1828,99517749010589),(1830,8117526774615044030617),(1832,628944572429396222943446712446),(1833,6862999526923884249145),(1834,66498890031626628566835352),(1835,116562058395806),(1836,1148554260596351096),(1839,67103500542409780936261790),(1840,7600896326866750914621),(1842,855787294904623264),(1843,188185324230183444953356697604),(1844,846776247090700436),(1845,72544330885527008173482188),(1846,140203706269879),(1847,8781708649257691111597),(1848,1715933586744115273),(1849,195719647174733),(1850,131407344664779),(1851,1148554258247311480),(1852,11437229051169969848345),(1853,9150395774467387613225),(1854,11208532114),(1856,815249400364548247),(1857,4746633558828370763294206776803474),(1858,131957301944492),(1860,71335220530913799000727762),(1861,819738698890780713),(1862,72241951798120116749811859),(1863,767599597861852779397077336086),(1864,116558635663509),(1865,14462675238636929286150),(1866,954862088323817528),(1867,103375185223521609693282326),(1868,104466155495590),(1871,103915929796773),(1872,3023159),(1873,8892375579258613211272),(1874,579387977797812130688010534940),(1875,16108069021),(1876,140754602934459),(1877,8670969634170040967327),(1879,130304208838818),(1883,127558517121227),(1885,75264192465593805678387366),(1886,39881586531866012406952271150409277602)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474167 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c643e9c1fb1555 0x1a3c3f388110e8e 0x251c4cf856d0c26 0x2244460892b1286) (w 0x2af42458a790cf2 0x84c27086b70786 0x323c13485590bbe 0x23c2a387c30aae)) (q (w 0x1ae410587170a56 0x1ae438b85470a62 0x20a298c20b16b6 0x18ac29b47178b4e) (w 0xda453286b70c1a 0x138429e84510e02 0x14de35c820b011e 0x4c41b58a710e41))) (q (q (w 0x1f0e27085451496 0x99c14481d1156d 0x1f0c75b859b0b4e 0x21a45f347c38c0a) (w 0x7c452549958026 0xf7464987c3132a 0x181429583c307b2 0xe8435686b909c2)) (q (w 0x22c64e47c38d6e 0x1ab435e87c2932b 0x151c298820b011e 0x14ba047c537191e) (w 0x23c306862b0d72 0x138470085370a8e 0xdcc455408f8416 0x18d407186b90842)))) (q (q (q (w 0x15f42bf808f0b4a 0x18d42d280e316da 0x654342420b811e 0x13844b0853f0a56) (w 0xdce5d586350b4a 0x14ac297c3c30d09 0x2eac2d28c8f1cde 0x82c1b985318c6a)) (q (w 0x51c52c408f811e 0xdce6008bbe8417 0x4412c8dab06e9 0xa1432f425985e6) (w 0xc62164c2c9047e 0xee46a3453781be 0x22ae35c8e588f87 0x267e72f83c31a8d))) (q (q (w 0x1b9a534c7e710e5 0x2c841b446e789c2 0x4145b24a79880a 0x14f429f845f0282) (w 0x2b5c12c80848283 0x2c0e2eb823694f7 0xa741bf8b7b06e6 0x52c4f78e43054a)) (q (w 0x15e46b6808505ea 0x333c53d437380d6 0x23c357837308ca 0xdce1e5857f0afa) (w 0x138427b884f1699 0x35428b84f88af3 0x213e2d3808489f3 0xb9c2078e270cea))))) (q (q (q (q (w 0x70a53dc4e1011e 0xe5c12c8375049e 0xf2c1b982e714f6 0x1e020e1c57f0afa) (w 0x23c2118111195a 0x3c3f4859d0f3a 0x28742bf857d0022 0x1fe450e8bd30e7a)) (q (w 0x1fa4563867903a2 0x15f40e1800f0022 0x103c2bc41c38afe 0x1194706424f80d2) (w 0x93c0e184e1169a 0x3662127c57d011e 0x13d404284fb0862 0x70c04784e1049e))) (q (q (w 0xe1c1c588f4849f 0x1a3c34885550dca 0xfe4609840d0ea2 0x7c4f4876f0f82) (w 0x19e46cd87f91002 0x166c1e08dff14b6 0x119423384230cea 0x2d3470680b3015e)) (q (w 0x23c2be855f09c2 0x2f46778d9a86e7 0x93c1b984051ace 0x164205ec1c309c2) (w 0x170a127c47308de 0x175c10380850b4e 0x221c174803686e7 0x13841b9884f0cea)))) (q (q (q (w 0x2f427b808f0d72 0x33bc2144a7b89c2 0x21441d82e9062e 0x15fc53d84f51ace) (w 0x10a60e184e1017a 0x389c67784051b35 0x138405e842905d6 0x1b6420e8508817b)) (q (w 0x17ac2f282490c22 0x2e245a68e0d08a2 0x74c127840d0efe 0x28843e085ab080a) (w 0x1fdc4008a1d0fa2 0xa42ce86790ff2 0x2cec00a87e90ef6 0x70c05e800f0022))) (q (q (w 0x157c047842309c2 0x297205ec57f0afa 0x2c8405e41c3909e 0xf3c6a08df4817b) (w 0x145c1c18b128853 0x20ee27084f7169a 0x2f252ec39704b1 0x269c5f74a7b8c82)) (q (w 0x37f425e8b058f26 0x543f486550726 0x183453d800f0022 0x108c35c8525017a) (w 0x2f62bf857d011e 0xdcc12c8e9f1ad9 0x204434843938fe2 0xddc2f5837f0faa)))))) (q (q (q (q (q (w 0xbd40a5824108a2 0x27be2ce89ef15ae 0x15fc2be8393011d 0xf2c4f786b915ba) (w 0x20ea1c9c6b915ba 0xf2c4f783930552 0x2f44a18add011e 0xf3c19b43938d72)) (q (w 0x2fcc5a68911015e 0x170c46d84170ce2 0x175c10384f90b92 0x157c04784e106e6) (w 0x23bc32086b915ba 0x203c5a38a25180e 0x250c56e83931baa 0xe4e35c80bd1202))) (q (q (w 0x22cc4888bf311b5 0xafc1588277170a 0x170c33885c9082e 0x39dc32085d7040e) (w 0x2d1c5128c0711de 0x151c647868f101e 0x15f42af808f0726 0x2f4480894315ba)) (q (w 0xa0c6b642778d72 0x50c3f8806d04b2 0x9662bf857d15ae 0xd8c477824119a9) (w 0xe845a389bf180e 0x3754390880f1012 0x4c44808add0c82 0x30dc6b38259123e)))) (q (q (q (w 0x250c13b808f081e 0x255a158c6b9017a 0x101415882bf8a8e 0x2f44a1859d04ee) (w 0xc2c1f442778d72 0x221c33a84e7053e 0x2d34320837318aa 0x15f42708e2709ee)) (q (w 0x6bc05e86b915ba 0x9dc617808f1c3e 0x68c028429f8afe 0x1f042c88593034a) (w 0x323c134868f1026 0x387c46d829f0a8e 0x224442e855f011e 0x2f456e828b128e))) (q (q (w 0x21ca0d2c2770d72 0x2a8c0dd8bc10db2 0x244447780f1067e 0x172421481f3040e) (w 0x224442e86411b32 0x192a14fc59d1182 0x110c14f42b18566 0x247c27a8e050862)) (q (w 0x391c6b388db04b2 0x250c56e855f09c2 0x103c13b86b9017a 0xafc0d28c37011e) (w 0x250c2ce81a5080a 0x366205ec6b9017a 0x26ec62381a58952 0x261c04785791bb2))))) (q (q (q (q (w 0x2f429f81430a7a 0x267212ccb2109c2 0x151c228868f1336 0x1c7c0a4853f0a8a) (w 0xa5c5ae860d0c7e 0x250c13bc6b909c2 0x96605e86b904b2 0x2d742da8b211d79)) (q (w 0x23c27086750b4e 0x96605e825905ce 0x9644a180bd04ed 0x393437342598d72) (w 0x20c0a6427789c2 0x2f413b414d80d2 0xa7e5908297811e 0x6962328e750349))) (q (q (w 0x193a15fc4a914b1 0x1d2c37881fb097a 0x92435b86cb0c1a 0xd8c1d083a3074a) (w 0x2304448885d0e42 0x247c48089471286 0x145c1ad8d7886c7 0x11444e084450bd6)) (q (w 0xd8c0988545057e 0x244472084dd09b6 0x247c647826909c2 0x1f5458c8ae10b3a) (w 0x175c40489bf1022 0x203c5a38c0711de 0x250c14b82591baa 0xa7c04780bd1202)))) (q (q (q (w 0x2f2c19a42978d72 0x179438f845107a2 0x39b42ad860d0c7e 0x2f4270852b052e) (w 0x301c40887d50b3a 0x9646ea880f168e 0x1ae414f89011286 0xa7e2cd8d9a852f)) (q (w 0x18140b284050b82 0xa5c4dd84a9188e 0xd6e27080bd0a7a 0x13844ca829f0d85) (w 0x14ac3028165080a 0xa7e0478297017a 0x80c0f184350b8d 0x51c38b8e830cea))) (q (q (w 0xa7c31f8abd14b2 0x96420784e11806 0x15642a3860502ca 0x14ac14b835b191e) (w 0x3a0a0f1c08f017a 0x286c6c981470dda 0x39b431f8abd14b2 0x2f4270852b03c6)) (q (w 0x23c14b840f04b2 0x37520f1c35b0ab2 0x78c4a1859d194e 0x96435c8297080a) (w 0x192c717894083c7 0x19e43fc87ff1632 0x183418583e90566 0x2e7438b86b70cea))))))) (q (q (q (q (q (q (w 0x389c72f8a65169a 0x387c05e84e10a7e 0xa5e12c81e3011e 0x2e8c741836b10d1) (w 0x138435686b707b2 0xba4741429f985e 0x15140a387170cea 0x2fc41f38b7886b7)) (q (w 0x1fe4081867d033e 0x69453b8e8d04ce 0xf0c358835b0a6a 0xa7c31f8abd0736) (w 0xa5c2a38c8f0aae 0x387c05e84e10a56 0x9640f18c2f011e 0x6546fd41038c0a))) (q (q (w 0x16f452c8a1b066e 0x39b4270852b0c7e 0x40c1728675033f 0x96405e84e1185e) (w 0xbac189410383c6 0x26ec0f88c75052f 0x2ca467941f18a7a 0x20a1b1c4e10a8a)) (q (w 0xd8c0a387170b0a 0x8420a3c4e10a8a 0x36bc22684410456 0x26ec0d282bf1aba) (w 0x13bc0a389c10a6a 0x13d427081f10ab2 0x103c295860502ca 0x15640cf4147811e)))) (q (q (q (w 0xb9462386750a7a 0x51e27081471cda 0x40c05e825903c6 0xfa43f182b08207) (w 0x19d4306830b14fa 0x2d345ce8c550d6e 0x138429f8e2714ca 0x1ae40478e1f128e)) (q (w 0x1794228835a833f 0x183431f87d50e3e 0x155c347829f1022 0x14ac2ce819f0a8e) (w 0x30bc12c894309c2 0x78c35c80bd0206 0x2f412c81e3028e 0x40e0078dde817b))) (q (q (w 0x2141b981c7110d 0x13dc5a6897d0166 0x169404786b909c2 0x18d407180bd0c6a) (w 0x232a0a3c0bd0b4a 0x1a520cfcb8d15e2 0x69605e863d0b4a 0x69421780110205)) (q (w 0x2f42be857f028e 0x51e04782770207 0x397a0d2c2990179 0x51c71381a51bca) (w 0x2f4270853d08be 0x2f408185310206 0x21ec21981c28207 0x169431a89cb01c6))))) (q (q (q (q (w 0x40c047857f0afa 0x307c4e540e3817a 0x18d44b08db7132e 0x13842988bab0b4a) (w 0x38c047840f017a 0x110c2e040e38206 0x1a5405984fb0862 0x23c27085a512fa)) (q (w 0x15f42bf800f0c7a 0x2ce05e80e30206 0x139c4cb8c1f0b95 0x18d44b08db701c7) (w 0x13842988bab0b4a 0x2cc047840f017a 0x224c44e40b38206 0x2db405940bd9142))) (q (q (w 0x1af41668a7e8207 0xdfc73085970342 0xd244008bbf0f82 0x145c25b8bdd1502) (w 0x1ed42ed844b0892 0xe4088859d10a6 0x443f480110066 0x23c35c810315ba)) (q (w 0x15fc2be855f0166 0x10140818de28067 0x15fc2be86b90066 0xb141e083f08067) (w 0x387c0d780b30d7a 0xcc617857f011e 0x4401c89bc828f 0x2cc0478147085e)))) (q (q (q (w 0x19820a3c57f0afa 0x2f5c7028ca9087e 0x297461b80b31ace 0x15fc047840f010a) (w 0x79c6d141a58afa 0x297427a81a5191e 0x15fc2be808505d2 0x23c0a3840f0066)) (q (w 0x1ae40a384051bc6 0x3a019c57f0afa 0x15f42bf803316da 0x2cc35a80338166) (w 0xcc3e180b2828f 0x70e1058abc834b 0x2ca0e3cb2f0165 0x32c455e41e3933e))) (q (q (w 0x18c40f185590aae 0x51c0d286bd038e 0x51e01980b309c2 0x18c42a281491bc1) (w 0x22ac1dc86b30e5e 0x1af435a840509c2 0xb2c30441a58166 0x26ec2668a550cb6)) (q (w 0x1ac20e3c6bd188e 0xb2c52a8dfb1b26 0x14f42a28559191e 0x1ad435e81a5038e) (w 0x173c2708147081e 0xce019808f0166 0x51e05986bd1185 0x324a0d2c2cb0cb9)))))) (q (q (q (q (q (w 0x18942be857f028e 0x23c05985cf0066 0x25840a08c92828f 0x173c019862509c2) (w 0x40c0a3808f0166 0x41435e81a48207 0x173c0818559191e 0x2cc0198625011e)) (q (w 0x23e6c889328067 0x399a059c59d1545 0x1a442a98ac7180e 0x28744f48b370d1e) (w 0x239c33c87f9142a 0x21344588931017e 0xd3c019855f126a 0xacc0d083e88207))) (q (q (w 0x1a44555859706fe 0x20044f48b190f82 0x364433c87f90ffe 0x38dc54d41419246) (w 0x1a3c2a986e50ea2 0x27a45108b3704fe 0x1fe43fb8a15143a 0xcc458884d0abe)) (q (w 0x245c0a086790846 0x157c49a89311266 0x40c0198b6d0782 0xa1c0b4839e8207) (w 0xfac1f88ccf18ea 0x40c35d8cae8283 0x12540288c6a8207 0x51e2888bf301ea)))) (q (q (q (w 0x3a447c80d31c21 0x27dc19286ff1396 0x239c2ff83410a72 0x270c67581f3054a) (w 0x51c20b882d0936 0x15f42af890905b6 0x169431e828b0afe 0x245c44088b1109a)) (q (w 0x14420a3c0330eda 0x83c4118417171e 0x1f0459b827f028e 0x28544f489691442) (w 0x19e43fc87f71002 0x1db42af8933122e 0x2db401983c10c7a 0xcc49a81030b4a))) (q (q (w 0x265c50f849a828f 0x16942bf857d0556 0x16942ea8ace82d3 0x5a435d8b3e834b) (w 0x395a081c103028e 0x40c72b41478066 0x40e019857d0afe 0x35820b4c4210b95)) (q (w 0x40c29541c79382 0x7c62b68cf483c7 0x82e49a8d910ca9 0x83e2d382030961) (w 0x1f9c4b780f302f5 0x8ae3098c2682f7 0xdda12cc2e516e9 0x219a13bc149079a))))) (q (q (q (q (w 0x5cc44b42878b4e 0x24cc306863f1cae 0x2fc6a386b711ce 0x2204458884d0772) (w 0x19f437f89170517 0x395a14cc8f91c16 0xe44173863f04ee 0x40c0f1803316ba)) (q (w 0x29f426b876e84ef 0xcc54786790ff2 0xf0c35b829f8c1a 0x24c408181e31cae) (w 0x36845fc42ab8066 0x7443fc83190ede 0x29c456285470cf2 0x2bac35b83d90b3a))) (q (q (w 0xb6c155808b0c7e 0x242414c8277122e 0xcc498810303c6 0xa2c6118d0084ef) (w 0xb5414f428b869e 0xc6c019828b122e 0x2754224820a8517 0x1142dc85bf1372)) (q (w 0xc0c12c832f129a 0x395c14588f905ca 0xefc736860d0c7e 0x78c498893304ee) (w 0x82e0818b5b0066 0x1b2c0bd80f318f5 0x23fa12cc6e5150a 0x24d213bc90f067a)))) (q (q (q (w 0x51a105c0330416 0x82c75581e313fe 0x8420a3c3b90206 0x1694297428b838a) (w 0x78c0818bab0c6a 0x2d6c56442998416 0x18ec04585a51016 0x82c0a3829908c2)) (q (w 0x1c8c2e141478206 0x169415e8e6f1792 0x80c41f420b88c2 0xa7e0a48a588533) (w 0x292c007814d08c9 0x395a0a6c00f14b2 0xcc0f181031466 0x1c4a019c1470d76))) (q (q (w 0xca081c933011e 0x245a019c14715b6 0x6ac1f841479d2a 0x3c00887e883c7) (w 0xac61e486b08557 0x172215fc033126d 0x183c4ce430b83e6 0x247c03f890086b7)) (q (w 0x29e26c80a686c7 0x20bc2fc847b0bfd 0x37a21b5c1cb0ce2 0x31c18243738ce2) (w 0x2e821c9c34905b2 0x325a07cc0f90356 0xb045ca8d4f0c1a 0x35a411e89490566)))))))) (q (q (q (q (q (q (q (w 0x145c49b439f8bae 0x353c264841f089a 0x33cc1bf839f040e 0x10c17580f90626) (w 0x6641e9439f8bae 0x2a0c1cf87ee8747 0x1b21cfc0430bae 0x11f41e5cc751ac6)) (q (w 0x2ee4226844b035a 0x2e7c34943cd8086 0xf463fc89e9079f 0xf4e0198b9f17ed) (w 0x24f21f3ccff1275 0x203c5128a7119fe 0xf4a1e7cb9f079e 0xf3a1e9c51b0a2e))) (q (q (w 0x26641bf80e90a86 0xbac05d80b70626 0x145c28d8483006a 0x4842eb80431506) (w 0x107c2648448816f 0x81c160823c879f 0x10c05b83ce87e3 0x133436040b78bae)) (q (w 0x107c20a83f30892 0x31d42eb83f10016 0x171c3388cf2882b 0x31d420a83190452) (w 0x146c005841f016e 0xf4c09081230a2e 0x2a5402185d707e2 0x2de02185d71506)))) (q (q (q (w 0x175c0218a831529 0xf3406f88be8247 0xfc4091800b083e 0x2de05b80430bae) (w 0x252a091c2c10409 0x36c62242058cf2 0x160c0198586879b 0x7940ff801087a7)) (q (w 0x7a416388b283ff 0x1134264806d082b 0xf3402185d7083e 0xf340ff8038879b) (w 0x4ac06989810356 0x22fa0ffc0b70086 0x10c09580df0bae 0x22ba0ffc1ff016e))) (q (q (w 0x2e821e6c2cd006e 0x10a605b80db035a 0x2e8418c83e11165 0x222c5384431816e) (w 0x175c20a44338fe2 0xacc3038d4e882b 0x324c11e80330c1a 0x20c01b80150866)) (q (w 0x7fc28d85d7010e 0x10c2eb8a8307e2 0xf861f083128867 0xa5e21980d3052d) (w 0x18dc49a8ac71261 0x7440ff851b0a2e 0x34c07c800f0862 0x10c2eb83f10866))))) (q (q (q (q (w 0x1a4451e8bd88863 0x157c357839f086b 0x1c8c21885fb096a 0xdfc1c883d707ca) (w 0x12141f0823d052e 0x132420f83cf038e 0x34c07c800f1742 0x175c1f8843305d6)) (q (w 0x1b405b8a2f0086 0x7fc28b8429082a 0x18b4242865e81f3 0xf320ffc4cf079e) (w 0x10bc0d5812701a6 0x3e41668d6903fe 0xfc4541841500da 0x10c05b84290bae))) (q (q (w 0x22cc10181ee816f 0x10c05b82cd1ad2 0x1f045cf859081f3 0x70c5ff86a31042) (w 0x112425b8c35126e 0xb220e1c19d0742 0x2edc0e185bf086e 0x145c09380e7016a)) (q (w 0x63c0cc83b70786 0x3e403382831cca 0x80c21781ab174e 0x2dc1668d691166) (w 0x7ba073c04307e2 0x3e611e823b058e 0x11920c7c19b07a5 0x25ec46741c39d6e)))) (q (q (q (w 0x7fe490890511ea 0x1a8c1d08b0713b9 0x206c3d384d90ac2 0x33fc0748308852f) (w 0xa5e3d382971292 0x27a41728a1d1a6d 0x17545334297852e 0x219c06f8932873f)) (q (w 0x149404043cd85ca 0x2dea040c5a905ca 0x306c06f83151cfa 0xf3400980811956) (w 0x20614b894105ca 0x1f4345822d16f5 0xb946558c1b0a32 0x2f82040c0811266))) (q (q (w 0x1464651422d8a9a 0xf360ee8c9a852f 0xf3e28c84e31789 0xf5e2a58e710ec5) (w 0x1eda1f0ccc900d9 0x151c2a588d5130e 0x104c1018576882b 0x63a214c66f09ca)) (q (w 0x33b429f85430956 0x219c0578a108863 0x213c0438c928867 0x282221bc5a70e2e) (w 0x120c27d443f9936 0xcc48544118822 0x11062b585611226 0x110e45a80331189)))))) (q (q (q (q (q (w 0x34e44ee820d0865 0xbdc4ad444585ca 0x112e59c8a2518ee 0x1e0c6368a870fcd) (w 0x1052232c4bf166e 0x1a3c70b827117da 0x32540ed8111177e 0x2e0c1a087b108ca)) (q (w 0x1e743bd802917a2 0x27a450a800f0022 0x1ffc3ca89f10ff2 0x15ac33c88010f82) (w 0x10565588a350536 0x1fcc19b86711395 0x17443ed8e33082a 0xe8430685c90b9e))) (q (q (w 0x10bc2c38a351562 0x3c00880390016 0x336c19bcdc10d36 0xcde30b8336882b) (w 0x9cc1388aab1779 0x1ec4b987dd0d22 0x29c42a9855512b2 0x1e743bd80291706)) (q (w 0x2c643fc89e9143a 0x3c72b8337082a 0xcde33c87ff0022 0x105626d85a30edd) (w 0x2c02232c5cd1869 0x3c2698015098a 0x541c0869f0022 0x15ac008800f09a6)))) (q (q (q (w 0x2f7402d8d4f0907 0x12d6008800f0fea 0x29c08883090fe5 0x2c5a38a25180e) (w 0xcc45b8011001e 0x8ac0d18a9689cf 0x165c2a4864910d6 0x1ecc3de87e5187e)) (q (w 0x1aec75487b109ce 0x22dc15584d90ac2 0x120c6a780330936 0x1dec014842f096a) (w 0xe426283d30f3a 0x4400784d3002a 0x175464f898e8457 0x3c269822b0f6a))) (q (q (w 0x174c4c7422b8022 0x44269822b0fb6 0x174c4f14483801e 0x8ac3ed8483096b) (w 0x33942b98b448457 0x9b62e8826c8907 0x1c7c273c54b14e1 0x13be01988b70456)) (q (w 0x13d662688310b25 0x4400787691b2d 0xe0227cc4ef1a9e 0x13bc6a78011001e) (w 0xe041368dc08703 0x3c0088039085e 0x37042e885c88703 0x18341c082ab0c1e))))) (q (q (q (q (w 0x440078039085e 0x1c7a1c0c4ef1a9e 0x13bc6a7822b1c1e 0x273427c43818702) (w 0x19e419e87f70fe6 0x4400781110702 0x395a1c0c22b0e3e 0x2572295c3811c2e)) (q (w 0x1f6c29587b1066e 0x273427c8c5f016e 0x441c086790fee 0x1c7c2778d4f001e) (w 0x274462f43378456 0x19e43fb89cd09f2 0x8ac38f84ef1a9e 0xfb436886c089f3))) (q (q (w 0x395c1d08bf5035e 0x19e43fb89cd0d46 0x8ac38f84ef1a9e 0xbe45878391066e) (w 0x3c1c084f90f62 0x13bc6a7856b0022 0xe42d289ca866f 0x1e921c0c011001e)) (q (w 0x15740a780670732 0x440078111161e 0xd0403187f28733 0x2c008842f001e) (w 0xcdc719822b0e3e 0x18e30683808017 0x4433785a50299 0x157c2b987af1396)))) (q (q (q (w 0xe435086a30c1a 0x1c7c33c87f7139a 0x53600780110456 0xe841d38d970fe5) (w 0x4400787b1029a 0x5747398772829b 0x98c348868f04d2 0x1a142cd85a506ea)) (q (w 0x27a450e879d0ef6 0x8ac38f86790ff2 0x5341c88b0f069e 0x3c08880110742) (w 0x19bc53e83988223 0x8ac38f86790ff2 0x76c3b943818556 0x2afc2ce8a9102ba))) (q (q (w 0x173c3ed86910d1e 0xaac321838118e6 0x38cc01c879d0ef6 0x1fe44f48a1d066e) (w 0xd3c115871f0cf2 0x183400780111b2e 0x57423887728073 0x1dec53886911942)) (q (w 0xd3c3fc89e90f3a 0x5f46cb8c5f0682 0x157c01c8623002a 0xe843fb89cd0d3e) (w 0x44007869b029a 0x44430683371c66 0x1c7c33c87ff1632 0x76c1c740158456))))))) (q (q (q (q (q (q (w 0x1a443478abf02ba 0x1e740148ce70ee2 0x27a450e83371c66 0x3c0a6834f0ff2) (w 0x1a8c350857b0022 0x19e43fb89cd002a 0x1a12008c22b0e3e 0x1a8430680110d92)) (q (w 0x1fdc4e6800f002a 0x3e115871f0cf2 0x18c3fb89cd1561 0x46115871f0cf2) (w 0x3c0088c070555 0x1fe450e83371c66 0x3e115871f0cf2 0x27a40198763116d))) (q (q (w 0x353c005867f0ff2 0x2e115871f001e 0x1c4a007c4d90a51 0xaa008c4c50a96) (w 0xa6c35140158baa 0x1c8c2ff40298d3e 0xc040ad81d88073 0x160eb800500ca)) (q (w 0x277a031cc8f1c8d 0x3392032c573146e 0x842088c9df1362 0xa465c414d837a) (w 0x2b0a0ecc5651706 0x30241e98b5f090a 0x9aa155c7010a7a 0x1744108427584ea)))) (q (q (q (w 0xc060468e150d4e 0x2f7a19bc5a50ae9 0x21c415e4381883e 0x2c9c05284ab1c2a) (w 0x2962d2862d0d7a 0xe3e317862d0015 0xe6610485d1066d 0x180432f84750bed)) (q (w 0x35a2217c6230b4a 0x9b425184d10872 0x188c2e8865f085e 0x19ac678426d859a) (w 0x3c43408c810fee 0x11d607388dd0686 0x170420b84a309a2 0x252c32f826d03e6))) (q (q (w 0xe6448986230b4a 0x9b62e882cd085e 0x244c4a5838108e9 0x105c19b81f30732) (w 0x174431185a50b82 0xc0467d820a88eb 0x1d8c49f8a2b0842 0x11d433c87f913d2)) (q (w 0x252c19b85c10406 0x17441cc86230b4a 0xc0650987628417 0x151c49b84e10a85) (w 0x11d63b1893f0d1e 0x35c41bc83a1094d 0x295c2f8811301ce 0x1d8c49f814308ea))))) (q (q (q (q (w 0x1fe43fb89e912d2 0x333c08283990b4a 0x188c16686630c02 0x82c4a586790ba2) (w 0x31d44ec447584da 0xd0c6e988dd035a 0x2f0c07144a39226 0x27641f58c2f0352)) (q (w 0x240c1bf8937059a 0x1d8c62e8691127e 0x128c6cf87f913d2 0x180408284751242) (w 0x188c1cc820b04da 0x1402071c5a51296 0x138c43d41a98a46 0x121418a84ff03ca))) (q (q (w 0x1694742860b1886 0x5a2105c5d117ca 0x16940468639040e 0x794041426d8bae) (w 0x2c4368673062a 0x82c242863709fe 0x2f942d28e850c16 0x310a105c26d0ba2)) (q (w 0x2f94679860b0c46 0xc540f2841284db 0x9b223ac67309c6 0x169410584751832) (w 0x9b62f685c08417 0x15cc26c8bb317a1 0x236c49e8911123e 0x19cc1b444759296)))) (q (q (q (w 0x11c01b8e3c8947 0x82c07080df00da 0x18142eb82eb05d2 0x21400540378ba2) (w 0x121c2514085810e 0xde2ea85d7006e 0x104c01b85d71351 0xde33882e905d6)) (q (w 0x21e5fa8c7507c1 0x25244968beb1621 0x20c042420b97fe 0xc4406c81e50107) (w 0x11d2042c0370626 0x353418143e199a6 0x36427184fe8827 0x1744166823688eb))) (q (q (w 0xf5459f83e08947 0x175c023823507c6 0x19d427087550b86 0x128c30285ef162a) (w 0x7942d3807d039e 0xdfc1c880830406 0x12142438475010a 0x24e201bc037010e)) (q (w 0x13640324085958e 0x73e307894680cb 0x19c417482eb175d 0xf561d08a44846b) (w 0x244a1f0c4e50105 0x190a23ac8dd0686 0x40a277c5c30962 0x17fc3068103973e)))))) (q (q (q (q (q (w 0x16941738dc71656 0x14ae1db800a89f3 0xc4a297cb2b054e 0xfa473480b709f2) (w 0x14bc4fc800a89f3 0x369c081452f8b4a 0x12c4093860d0016 0x8cc11482310b86)) (q (w 0x2dc2d284f90582 0xc645f28e85006e 0x49e75383cb08f6 0xfac36083d31755) (w 0x2c29782c1034a 0x310c18941a59cd2 0x11ec5f281a50c6e 0x49c0d58ea70796))) (q (q (w 0x34c6148082824f 0xbac0414127824e 0x11ec591826c834b 0x388c4a442318b4a) (w 0x18d401c849a8467 0x19cc1fa40398b4a 0xb0614281ea84db 0x235a0e6c1cd0015)) (q (w 0x1d8a1fac8dd0c1e 0x14be2a584f9902a 0x6ba298c25f1c89 0x23c07641af9c92) (w 0xcc229ac937125e 0x261c041453981f6 0x15d62b88a688a9b 0x20ca2bcc56515f5)))) (q (q (q (w 0x12a42ff457d878a 0x17fc23d84628aff 0x12b42fe45838bf2 0xb9c1bd45858bf2) (w 0x1b1c20489728b0f 0x189c314800a8813 0x1d8c57b8ad08b6b 0x16f649f8beb0b73)) (q (w 0x11a2dfc5a70aed 0x3ec6b48413083e 0x22ec6a48d3b0b92 0x174451783030332) (w 0x17ee62985ef8412 0x2c0c21c8eaf0cbd 0x32d400582c31d46 0xb0e10485d10b92))) (q (q (w 0x11c16481ef0475 0x172407d82c31a36 0x22ec6a48d3b0b4e 0x17445c28ced0332) (w 0x314c2fd82c38412 0x12bc0cd800a8873 0xbd617a80828bf7 0xfb41f982a104d5)) (q (w 0x15ac074809c84d7 0x182625983d28543 0x240a0d2c2e90349 0x189e606856b0066) (w 0x280a314c9b311d5 0x942317c6791452 0x289407b4639940a 0x1ec0d3849d166e))))) (q (q (q (q (w 0xec43bc870d0e52 0x2ac451a802902f2 0x83413140f78ad6 0x94231fcdf3065e) (w 0xdd431c863f04a6 0x238c1d982ed0486 0xcc60088df00ae 0x238c17683b30a72)) (q (w 0x2324600803300ae 0x42a128c8df0692 0x944474821d01d2 0x281c294410b9802) (w 0x2024512872b19fe 0x152c3668b0b101e 0x238c129c4d90ac2 0xcf412888e90216))) (q (q (w 0x1f92085c8df0692 0x1aec04d4251956a 0xd607f80348a73 0x20a07fc4170615) (w 0x136405940c18182 0x18e626c893e8167 0x2a31fcb430239 0xe7a31dc63b0c7a)) (q (w 0x70a1cfc6730cde 0x20a0e1ce75086e 0x12845bf44378b4e 0x24cc49b808f1212) (w 0x15ac21a463d922e 0xdfc5178435926e 0xcc0b683111a3a 0xc0c21a464189a6)))) (q (q (q (w 0x1a1c0b6837f07b2 0x195601984d30baa 0x207432dc4a112b9 0x234c6528b048cbb) (w 0x16c4124801f0012 0x24c42ce8cf7135a 0x196c40d87d1074e 0x19745a38a251266)) (q (w 0x134c292851f0846 0x19040e880a309d2 0x167455b40a385d6 0x242405189168493) (w 0x2bc517803302da 0x24dc17586550626 0x254404140a38066 0x3a44057c4d3046a))) (q (q (w 0x2ba320c0a30066 0xcc0e1806901ca 0x350c05740e58baa 0x39401986410a82) (w 0x2a0c04140af8146 0x1a9c156851f087a 0x13a40518437015e 0x28e2ea803309a6)) (q (w 0x190c15180470479 0x175410782030b86 0x190c1518ebb0066 0x83c10189a10b86) (w 0x10dc2ea80330106 0x3966b28434815f 0x3942ea82f114cd 0x2bc051803302da))))))))) (q (q (q (q (q (q (q (q (w 0x19c45c280e48387 0x5b44f683dd0386 0x10c20e1c0a30066 0x8dc01281ef04ca) (w 0x39410482f119da 0x28c2ea803302da 0x70c05784e50026 0x298413e81ee8147)) (q (w 0x2d9c05140af998a 0x175410485768147 0x396019816d0c7a 0x19c421b80fb19d9) (w 0xcc0b6863d01ca 0x28c40c80a316ce 0x39628c84e88147 0x2512057c5d5015d))) (q (q (w 0xe3c2e4416d957e 0x3e62df80f88387 0x2aac19d8ea100f1 0x240c4968913052e) (w 0x83e28a894911ba 0x25046c686e30d3d 0x2aac11bc88d117a 0x2c6440e896d1706)) (q (w 0x1d6c3af8ae113d2 0xb4c00c80a10547 0x360c48740198066 0x27d2050c90d120e) (w 0x6446b88d90ad6 0x6628a86770142 0x23fc62b8b9311ed 0x23446c188d8855b)))) (q (q (q (w 0x1454050833b11ae 0x145415680190143 0x2d9c1598033041e 0x39402380f903e6) (w 0x28c27485d50a2a 0x2b34648868e8033 0x28744e688110fc6 0x183c55f87c50f96)) (q (w 0xa8c2a98970841f 0x1e430b868f1776 0x15ac0788b931782 0x215446b890d0142) (w 0x28610785151172 0x83e4938db912d9 0x2afc3f68a1d00bd 0x23646c6890f0676))) (q (q (w 0x145410780a11282 0x17e0198515055a 0xcec55f8a3900f1 0x23744818913052e) (w 0x7bc134805f128a 0xcc00c823f03a2 0x80c0f98b670426 0x1454072804701f2)) (q (w 0x8242ea80a309d2 0x145402385d501f2 0x6605180e509d2 0x17e53083dd0605) (w 0x2863388b33086d 0x13bc11482350621 0x7be01983e30142 0x83e04182eb1665))))) (q (q (q (q (w 0xc345a684051b0d 0x7a4647820f06fe 0xfc40f7823f03a2 0x6426986871506) (w 0x3942748515008e 0x21ba00cc0a30baa 0x11446e340a38836 0x1a3c2f282e70a8e)) (q (w 0x7be3e889e91c5a 0x13ec6b3840f113d 0x83e2708c8f09ee 0x92c2b384df187d) (w 0x1d043f3896f00b2 0xfa2114c77f0f0a 0xee41f64235873a 0xab602d89328547))) (q (q (w 0x2ae2175cc0711d9 0xc362ce82d303ba 0x1dc30e439d89b2 0x2a1463687d707bb) (w 0x301c64a8ab10052 0x27a43de881d166e 0x21643d38a25143a 0xf72218c8bd111a)) (q (w 0x1ea427b43dd80ea 0x164c2cb8547084a 0x135c5a54435880a 0x5cc0bb81070a1a) (w 0x4240d081a7025a 0x176400286d882e7 0xec430e82d30672 0x2ac451a802907ba)))) (q (q (q (w 0x5cc21a87b9139a 0x25cc3ba87d70e4a 0x301c64a8bbb150a 0x216450e89e91446) (w 0xbe46da88bd111a 0x10141e780490056 0x209c494840b0862 0x252407288ed0a32)) (q (w 0x8da0b9c109055a 0xf9c7558753101e 0x3a4083819b060a 0xc6c16983390186) (w 0x3dc1d0812f025a 0x10d451a81a102f2 0x10c40b987bb1036 0x2164202840b079e))) (q (q (w 0x363408488bd111a 0x252401582f91b6a 0x209c4948049055a 0x146407288ed03ba) (w 0x16bc610890e81ef 0x135c333866b1696 0x4b406180e90a1a 0x7741568d8d025e)) (q (w 0x13dc1558afc820f 0x151c2a5893b09c2 0x2a140bd889a82e7 0x28d401486670b42) (w 0x336464a8bbb0d26 0x27a44e688370b5e 0x1eec3dc8b47144a 0x41a0bdc1dd0f7a)))))) (q (q (q (q (q (w 0x12fc2c984310342 0xab46c689490212 0x2eec5ab8ab0820f 0x1dc6038cd9192a) (w 0x2d1c4f489cd00ea 0x1ef43dd87b902f6 0x216407b8173020e 0x1a2c6c688bd111a)) (q (w 0x252417c8db511da 0x209c4948049055a 0x104207bc51901ca 0x19bc21b83cf01aa) (w 0x24cc28c882701ee 0x24ec040885681ef 0x2064072894f0092 0x20607b893311fe))) (q (q (w 0x15e207bc9a90bed 0x1c0407b41078a96 0x5ce28c868a81ef 0x215a0bdc0df1bb5) (w 0xcc49d42378092 0x94e12988fe855b 0x1fe21e7c679128d 0x24ec1e784119a5a)) (q (w 0xdca1e7c0810066 0x1fdc3068a211752 0x3a44a3867915da 0x87468b8db486e7) (w 0x10dc30680ce8863 0x3a407d8aed0a22 0x1fdc4e68a210862 0x15ac04089470cf2)))) (q (q (q (w 0xc24129891c819f 0x24ec1f380e9043a 0x1fdc4a48a210066 0x251c0848679019e) (w 0x217a067c90f0102 0x9ec01c40fb89b2 0xab46c640398b4a 0x18dc36142538ac2)) (q (w 0xbcc17a42ad8016 0xbd6074898085e7 0x20a21acacf0559 0xc9221bcc89190a) (w 0x1cec19f8223021a 0x21b4041410d95c2 0x23ec03f8918887b 0x137e04088d880ff))) (q (q (w 0x53a080c0130201 0x2ec04140138026 0x53e17880828177 0x20a058c0b10105) (w 0x2d404142f189c6 0x52e0a58082816b 0x20a069c0d30105 0x34404140d581aa)) (q (w 0x5160a2808281a3 0x53a041c0d90105 0x18d456f40d985de 0x138e176857c829f) (w 0x3762031c4e100c5 0x5141ed44e587c2 0x13be16d8c8687b7 0x3a0201cc6350071))))) (q (q (q (q (w 0xcc7284577834a 0x2762b5809c8af3 0x8342bec2f10ce9 0x169c3ae45b78b6e) (w 0x16ac0eb84088c7b 0x3462204c28d0b5a 0x5e42c946418ae2 0x5e40d346438ae2)) (q (w 0x196e1df83ea8cab 0x196c4fd818d1a89 0xb3435e83bf0612 0x127c14987e68cbb) (w 0x19864e68b82893f 0x29c342cd2d0f4d 0x105c0f981fe8d2b 0x246c2d285c10b86))) (q (q (w 0x7fe34d860d0c1e 0x31ec2888c950145 0x2b8451289e90f82 0x2ac440e881b1042) (w 0x23d452d833b03fe 0x233c42288a910f2 0x28e48287890ad6 0xca20ffca750d21)) (q (w 0x21bc36583ad03f2 0x19ac26e81ff0dca 0xbdc288850d0836 0x28944f48b190f82) (w 0x206c40f882115c2 0x13142b58ab1103a 0x16944058d1283ff 0x7fc306860f1236)))) (q (q (q (w 0x24143c480a3006e 0x233c42288a910f2 0x175441380e5122a 0x17c10480f88d4f) (w 0x11c2a589190d4e 0x17544f680e5104e 0x169421b46a7922e 0x13846c1891b086f)) (q (w 0x245448b854b1232 0x19142a382aa8d5b 0x152c48c84e10b4a 0x7cc0b446af922e) (w 0x30c7068aa508c2 0x19d416886af169a 0x7fc48d860d0b4a 0x241419f87891b06))) (q (q (w 0x21e448a803d0d5a 0x238c2a388451152 0x152c48c84e10d4e 0x245a0b4c8cf122e) (w 0x14645e741ff904e 0x246427081ff02d2 0x5a648b85470a96 0x5a20ffc0331019)) (q (w 0x7fc49085550aa6 0x7fe269891c82d3 0x664080416982d2 0x1a9e19789ab0203) (w 0xb9427b82f10b6e 0x2dec18946ad8d16 0x13ae17284eb0b6e 0x13f42dbcc3b0105))))))) (q (q (q (q (q (q (w 0x1a2c34486ad09d6 0x16444f287ba8d5b 0xa0c64789190ac2 0x13c41898ddb06fe) (w 0x247426282e502d2 0x13c6413891509a6 0x1a9e172820d0d4d 0x1a9c17885b709fd)) (q (w 0x13f2278c6ad09e2 0x37c345850109d6 0x13ae27885191836 0x32ac02483e515fd) (w 0xb9407285191836 0x17c4f644f1904e 0x376c353885b0baa 0x13c402382e50626))) (q (q (w 0x13b42db46ad904e 0xc3a275c4eb0d5a 0xc3e34788130f82 0x245448e84c502d2) (w 0x1a5448c44ed9242 0x241426984ed0066 0x1ab6467882709d6 0x394357c819046d)) (q (w 0x13ae27586ad0d63 0x245402d8b171241 0x5a469f8827123a 0x246c35d86ea8d5b) (w 0x209c55b859d09da 0x13ac527864502d2 0x18342e985c289db 0x11bc2058713122a)))) (q (q (q (w 0x4345b481f3150a 0x16b4182859b018e 0xe345a387530b66 0x1a3c369880f0716) (w 0x5a442288a910f2 0x233c27588f5068a 0x13b44828a5b0d5a 0x43627588e3149e)) (q (w 0x11c07c82090145 0x327c4138921122a 0x1ab4275810d0baa 0x1a8a051c91703fe) (w 0x44c32f410d8306 0xcba089c5d1059a 0x64c00941699176 0x8744af81839b66))) (q (q (w 0x24f20afc15f0766 0x273433e86a30aca 0x7fe4078809142a 0x26e35e862b0135) (w 0x13ae16d834112a5 0x2a276c2e51c55 0x349a356c3bb077a 0x83470e457b8af6)) (q (w 0x1ae61c7865e8d6b 0x2742361c1e50945 0x1b3627786c995c6 0x1c362e882090b91) (w 0x1c5e25784a90a79 0x17441668b090e19 0x1c7e0ee82908e1b 0x27aa390c0d50255))))) (q (q (q (q (w 0xecc74c47298aaa 0x14bc2f18a508e5f 0x1b8a2f1c54b09b2 0x1d2e407881d1706) (w 0x23ca00bc0170145 0x1d5674588cb067e 0x1d7e33a80b510cd 0xdfc1c283750145)) (q (w 0x1dc60d286748edb 0x34aa26ac54b09a9 0x2a623a7ca190e9e 0x1de607884171a22) (w 0x1dee34684e10ce9 0x194c137829312e1 0x277c4a4426f8c92 0x8245c284470742))) (q (q (w 0xcd23c1ca43103a 0xf3c4a48bc706e6 0x2044a382090f06 0x33a1e7c31b019e) (w 0xdcc19740cf8636 0x33c1048bc7066a 0xf3c49d80331292 0x116a067c081128e)) (q (w 0x203c3474373934e 0x2c59885f4879f 0x52c271854317c6 0x13845a58c850a9a) (w 0x1536270843689c7 0x138e27185571c75 0xecc74c81c90b75 0x15342708b4b05da)))) (q (q (q (w 0x15362db8dc88393 0x1bba2dbc2491281 0xa241748267054e 0xe6c159873d0622) (w 0x2c643e08c571556 0x204440981d103ba 0x323c34784c5156e 0x23c43028547057e)) (q (w 0x24b44a2859d0032 0xa2601989490ba6 0x57410a8c8d064d 0x2aac435842d10de) (w 0x2a442d686910d1e 0x2c643ca89690f7a 0x1c3c5a18a1d13d2 0xcfc08d87110e2a))) (q (q (w 0x146426288dd007a 0x2d3427b80c3052e 0x59448982bf09c2 0x231443088950c0a) (w 0x18442ce801911e2 0x174c49689450c26 0x85614480331292 0x21ac4b98e9310dd)) (q (w 0x1f3450e87c10fc6 0xa5e2a98555098a 0xa5c603854d18ad 0x23c44628861112a) (w 0x251430986110032 0xa9e27080331292 0x2b9410c85070235 0x2c643e0842d1556)))))) (q (q (q (q (q (w 0x20444098b431672 0xa9c3478ab7101e 0x146426288dd007a 0x13845a684f70186) (w 0x64478860502ca 0x174c49689450b3a 0x85414480331292 0x174c49689370b7a)) (q (w 0xefc67c42159292 0xa262e9820a8433 0x2a44320822d12e9 0x204c5a381db0f82) (w 0x1d8c2b283cf0b6e 0x22f442c888d0a96 0x137c49488ed1276 0xa24307861b0c32))) (q (q (w 0x8b62ea85d30b3a 0x159c2a5872b001d 0x183429c80a3026e 0x76c1c486e8801f) (w 0x202455f8a910d2e 0x1f7403d800f0f8a 0x14e4051869b0c3e 0x22f442c888d0c1a)) (q (w 0xd5c34b400f8a96 0x1e444f4876b0fa2 0x158c22a849d085a 0x15da09bc54b0972) (w 0xa9e18482898d4e 0x158426c8aa3121e 0xc9e08485390146 0x301c1ae89bf0f89)))) (q (q (q (w 0x91c14d832711fe 0x28c49d8137001e 0x3e01e860d0a72 0xd8209bc54b0b71) (w 0x35ac59a4327868a 0x137436c86c710e6 0x1f1a1abc2db09b6 0xd5c4fe8aa30742)) (q (w 0x2df419f82db0376 0xc9c47d82a71216 0x4dc45a8851110a 0x1754084800f0c22) (w 0x183429c80a30d76 0x235402d892e801f 0x3c26f8137826e 0x16c491400f845a))) (q (q (w 0xa9c05389068377 0x301c47b81bb11a2 0x1d8c4078b47144a 0x17542e9800f124a) (w 0x9ba007c59d045a 0x16c20588c9198e 0x2adc4ab8b190f82 0x152c408881311ce)) (q (w 0x23942ce8763098a 0x20e444e88ed11d2 0x17542e9822d001e 0x24e45ed85b8801f) (w 0x1a3c2b28e708377 0x6ec493422d8a96 0x3c467241bb9282 0x174c00781ba854f))))) (q (q (q (q (w 0xcc1878944801f 0x2aac15b886e861f 0x20444098b190f82 0x684134826a856f) (w 0x38d2135c59710de 0x27345558a350566 0x9ac3df87b91632 0xfd415b869106fe)) (q (w 0x13dc2b586830a32 0xc3c2a3893109c2 0x2224302816514d6 0x174c49388b910aa) (w 0x185430b85d511d6 0x25040078033128a 0x28d425f8e3082cb 0x1f2c4e687c11022))) (q (q (w 0x303a135c7c50f9a 0x2a1435182d10db2 0x167436e8e311a6e 0xb8c09980ac861f) (w 0x112c07484dd018a 0x2e045ec8431184a 0x203c40489cd146a 0x2a440ea81db061e)) (q (w 0x36d46c6826b157e 0x186430d859d069e 0xcc45e8859111a 0x1754476803d001e) (w 0x183c26f85d31252 0x74439e40ad82ca 0x3166038abf11fe 0x23fc06182e710cd)))) (q (q (q (w 0x2d1c50b874b0236 0xcfc07880c50f9a 0x13840e48d89121e 0x3c056891d0d1a) (w 0xf445e8859111a 0x174c49485d511da 0x8540b2860f09be 0x23da007c00f0066)) (q (w 0x249c4728907073a 0x183c49c40ad924a 0x20c25040c59276 0x170433885a7050e) (w 0x3c306842d082e 0x4ce3078a6b02de 0x1efc0b2c56b10dd 0x1e5459c87e51906))) (q (q (w 0x185c0b7803d0266 0x22e442a88890c2a 0x84c34d83f50c1e 0x1a2c28a84a08267) (w 0x6449c416f801e 0x1ef451280a7042b 0x4cc475805f121a 0x3c0b780470d0e)) (q (w 0x9ae307869b07ea 0x9ac10ac0ed0429 0x5bc535813311d6 0x29ac10a41338c1e) (w 0x5920b7c60f104e 0x215444486150c2e 0x249a0b2c60f1172 0x10fc1c58165104e)))))))) (q (q (q (q (q (w 0x5bc475834503ba 0x4cc62b83f50c1e 0x354a0b2c4a10d36 0x2e0c486821d004a) (w 0x154c051837f1d4a 0x32543478c5d0d22 0x1ee44f489cd1776 0x4cc62b81650f76)) (q (w 0x1a6c30786150c2e 0x5962d380828267 0x3c09981730941 0x1e407f85108267) (w 0xcec0788ae1144a 0xbaa07fc60d0e96 0x3c30685c90412 0x36d20b7c1331282))) (q (q (w 0x3a449d821d0032 0x5bc20b85111762 0x3fc4878b47144a 0x250434d8d8d18ae) (w 0x223442c88bd09be 0x24ea0b7c133001e 0x2e042a5891d0392 0x203c40e86e30c82)) (q (w 0x3fc487816f0f7a 0x22f442c888d18ae 0x1a6c0078d8d1282 0xa2207fc13309be) (w 0x11c34389dd00be 0xe8407f88270102 0x3c6c6881d0d46 0x3120b7c69b0266)))) (q (q (q (w 0xb9c050877b0ec6 0x20740b78bd90722 0x4cc34d8d8d101e 0x20c43340c581fe) (w 0x5be33885a70032 0x2fcc1f384170b82 0x3634007860d01e2 0x72609984df0d36)) (q (w 0x11c343805f0a99 0x243c35382f1104e 0x3c0628a250392 0x1284099808101fe) (w 0x252400789e2818b 0x37ac27e40ff818a 0x726179877a8267 0x16746038297156d))) (q (q (w 0x225443086130c22 0x220c0518539128a 0x110c0ee83450c1a 0x152c12481ba842b) (w 0x3fc06282150a4a 0x20c14341bb83ba 0x244a10ac6710b4e 0xb4417282499cf2)) (q (w 0x1e443c78e2d12d2 0x170c20b81f3085a 0x240c26282150b82 0xf40dd89e3128a) (w 0x3fc062800f0c1a 0x3c4f1892c8377 0x278c478426b818a 0x9ac062800f0376))))) (q (q (q (q (w 0x237401981368377 0x9ac07f80c50376 0x16f209bc00f02e6 0x4dc64f892d0032) (w 0x24da07fc0ff018a 0x31400780ff13c6 0x28940048508801f 0x14bc40782df05ba)) (q (w 0x262b087630bc6 0x28c29c88191bd9 0x178c40782db144a 0x158426c860d0f0e) (w 0x108c430800881ff 0x3fc60a86bb09b2 0x1aec60a892e8013 0x305448440ff927e))) (q (q (w 0x24c209bc9130d76 0x244a286bb182a 0x3c06280ff026e 0x2441382be8013) (w 0x24da004c00f018a 0x2430688270432 0x7ba004c0c5001e 0x2a6c4818405185e)) (q (w 0x1f943f18b47180e 0x3812007c59d155a 0x1164003824b069e 0x16425e87450f3e) (w 0x192c32484510dd2 0x1f8c4ce89a302fa 0x2a6c3e28a1d0f9e 0x24b428a84f7080a)))) (q (q (w 0x138400c88f1001e 0x24fc2a385550aa6 0x218400487630d1e 0x25144a48937118a) (w 0x3fe2ee8936801f 0x252209bc0190416 0x8a43c9417d955a 0x192c32484bd160a)) (q (w 0x1cf4051824702fa 0x7540ed83f708d6 0x267455f8bd503a2 0x2409b88f11346) (w 0x218444a89451292 0x2c644078b47118a 0x202439588110faa 0x137801e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1677910021),(2,51176819439514443145693861434781466628),(4,136905305702511),(5,13825851550),(6,140200014921897),(7,14020669547229917036670),(8,62129789689929),(9,981874339568910491),(10,1121524408843198517),(11,1121498573877608575),(12,136904902926505),(16,1720444882751307807),(17,208913316675613),(18,10403119255),(19,129758144192687),(20,210015244501039),(21,92367500042293),(23,1324083581899038754),(25,2089179),(26,100616186880151),(27,130306423562409),(28,1148547111153352890),(31,145140366901257),(32,145140367032329),(34,11275534473),(35,13423018121),(36,13423149193),(40,279798931323641768027426439172),(42,8892402629444485013660),(43,139650057699387),(44,15089778950057228369924),(45,140204444393625),(46,11476992165),(47,9482671389617721516168),(48,414363605069635620),(49,8080633281518480228505),(50,69825095843902),(54,13691617436),(60,11437233557519181594646),(61,14942214005766452543494),(62,959366238378950809),(63,8043618184630142173204),(64,136905305038960),(65,117110136389781),(66,1053962167693033508),(67,959378882964111529),(71,131955624050769),(72,7822234736653147332760),(77,17114734779),(78,69823686492182),(79,140200283398310),(80,124808865480885),(81,16711630906),(82,140203907702991),(83,188022595706905),(84,188572821504050),(86,70730204128691937198014536),(87,9187302806406554730632),(88,10872905877),(89,3948026620170555809817),(90,14161297557),(91,110513066680473),(92,12987656376651138957344),(93,14161297559),(94,1333164457022914577),(95,14228611241),(96,7748434240762461470868),(98,1121528264315101295),(102,1243008891927830546),(103,8855337975921641390174),(104,89070979195029),(105,99516675203221),(106,117108861247637),(107,4464364296557258154004),(108,1499315),(113,9372063014658963218558),(114,136903493230745),(115,8892375591904741761177),(118,193522570059856),(119,227057674887247),(123,1071985919098683589),(124,8560190069094095306888),(125,66527634874418),(127,1144051208040030334),(128,105014300442775),(129,1080983771565064302),(130,132507057873052),(131,8523726939),(133,810740300024061992),(134,1720444882952380439),(136,69825095778326),(137,8892402629995314872489),(138,209463274078240),(139,12101964941685715771400),(140,103373488123058029636821012),(145,1044935730609332360),(147,72544293992017967483003033),(153,8154433775211216699540),(155,9372067517708767764606),(157,1270046982970499095),(160,1153051810426503344),(162,102815210135707),(163,954865387664900152),(165,120409073926299),(166,819750800968704165),(167,140203572158666),(168,12550856873),(170,3394471156330082484244),(172,1585329197550215197),(175,119859318284469),(178,124808865423509),(180,1044959370646274214),(182,1603421121025130532),(183,9187532515829429739701),(185,136904768659609),(188,210015244001311),(189,959367338091905177),(190,13577947684505434046537),(193,119857237680279),(194,115463853326510728799469599),(196,188579666862087),(199,14966964375),(207,819754098429468729),(210,1482931),(211,1297054836638056472),(212,74961518342876125981769876),(215,815249399894753432),(218,1342130966160039973),(225,1085495066834026654),(227,72544109421002686637588616),(228,136904366055611),(230,68312536875834223799582878),(231,9150665994297548857451),(233,188022797148227),(236,520009945263102336607190717095668625752068),(240,1541591888941272553707278082113540),(241,1153025970023948441),(245,94569275629730),(246,98967322140834),(248,188021991727135),(253,1369121227842879528),(254,1324087980348203042),(255,14057535996729556975672),(258,206725233705086),(263,8634062633576015929516),(264,819750800968704162),(266,124808865423528),(267,11437553315291949621286),(270,12550856854),(275,752757008528485587979675664392),(277,136903023509662),(278,69826572410953),(279,188186834760201105790816354310),(280,1067482319874113739),(281,115461787800152708001693806),(282,855783446815178909),(283,75263491484806059574755481),(284,8560095491302897246344),(289,1548409),(292,767599597861663623263918800921),(294,933445177185323512411352776708),(295,193520355352645),(296,24763973668),(297,16107044959),(300,2096685876935456528627668220226119086246789859548002828292),(301,1058459173606678686),(306,14832795821),(310,954879131627323544),(311,7464206532774013689510830960410628),(314,1080961229026320552),(315,8855256909476933795897),(316,855786745484386458),(317,1071985919098699949),(319,25501851693),(320,72544330885527005354639528),(323,1022416633162170516),(325,819750801170038951),(326,1769969080590188548),(328,115463336817676664395079716),(332,1148550411298611363),(335,70730351788228314702241951),(336,83021651296318),(337,1153061704957386912),(339,1540300897656430617),(341,594282251587804125060950196421),(342,8671014674015343460510),(344,1153061707239088311),(347,518609104439690323708866700257760506855428),(348,1369155862660481064),(349,1369155862660497452),(350,132506923385002),(351,14698578046),(352,130303403532450),(353,1085468127591284905),(356,72846562326909967893078152),(359,72544109439018734414512264),(368,52173740461114651251205836322795208708),(376,14295916706),(377,1532083),(378,7969898756287098986519),(379,188022797180995),(384,8120918072),(385,104465887043753),(388,140200014946454),(389,130857454583847),(390,481930243796803625),(405,1720444884228071486),(406,8781713157805590405283),(411,132506923630758),(425,572019280586596425),(426,14130701415250976718907),(429,1630372891680661578),(433,9150422829054728536084),(435,67405768890801585246396594),(436,74961518342881623808704693),(437,8781708644858771955875),(441,11990861072357764194370),(448,1085498367248294089),(449,98966449619093),(455,16175194270),(457,11363739314099469885459),(459,112162871140533),(460,132506923229353),(462,481935191599128617),(463,136903359127721),(465,9371806279240076607639),(468,1720444884227678255),(485,918833841128571028),(486,1896048432230342697),(487,3440732),(488,207272573304892),(489,14966964382),(490,105011884269662),(491,62128715948105),(493,1053946778960019615),(494,1648379043718709279),(496,14698569890),(503,6308986960),(504,127555094257800),(506,9371999915327724838936),(509,1878046129221296178),(512,1468227909583437895),(516,7971868403562968216850007182065668),(518,1459208065542299714),(520,3088475),(521,113261980065961),(522,229255355588658),(524,14093884491595489140783),(526,1468216364308684866),(528,13826064583),(531,11437247068867953737750),(532,1044955524234805417),(533,15089787958356128956422),(535,1085496718383489200),(537,64079746962663132638675095),(538,8671014674015343419550),(539,129207314825399),(540,1144046808785559678),(542,124259109609634),(543,32989107363876),(544,12214591542),(545,8456454161),(546,7822275271799512301720),(547,140200014921894),(562,136905372819654),(570,9371765728147974070329),(576,9445818464106941358256),(577,69826371084310),(583,1477224113386323976),(584,202317723590735),(585,23891075107),(586,7139687983347417645198686195736580),(589,140203504746662),(591,117572131562575955409108998),(593,132502493905060),(594,8560293671679284551816),(595,93701122785877303921459262),(600,127558517121190),(602,17114800329),(607,193520355352649),(611,3925083617061781419952412678152535570640846852),(616,114912791199944),(617,2040049),(618,208913316618285),(623,136905304703000),(625,1058466323251028151),(626,70730351792736861527957666),(627,991323),(628,16711876777),(629,4464593996081776746537),(630,113261980065942),(631,11437553315291949621273),(632,1121513417486016665),(634,63477776521375401448801641810792480774),(636,423388948615282762),(642,572017632124567612),(661,113262516986030),(663,51683154083914),(664,1058449279075770522),(665,127558516859051),(666,12987651874152903246024),(667,959370086870974617),(668,140204444598459),(676,1585318751988457545),(678,959382181633237160),(685,1116993324109987880),(686,70729171052474814881349786),(698,7707630114872479421350389311651844),(699,99517077930135),(700,71032472423043294691606654),(701,1720563082667376671),(702,124259109585058),(703,8781708649256885739690),(704,17047478490),(705,8781708649257623994538),(706,1062978719843999914),(707,846779546430947482),(711,3219781),(714,1715923141249335328),(716,23623073809),(730,132507192090782),(732,62128581730377),(734,1144034160576176201),(735,127556771954851),(738,1747423596542001192),(748,1540300897052647497),(750,136903493492905),(759,1085468127658393769),(765,122608902586519),(770,16108069098),(771,69826572566576),(772,16040845470),(787,12080373812),(788,15533212444740727226408),(791,544997683627630624),(796,139652607492179),(797,140203773485214),(798,15234949269),(799,15532410729236439154696),(801,1720568580225597471),(808,202317723713553),(810,14094609578827983323160),(813,1153061704957354160),(814,9408924945719529644184),(816,227057674412063),(818,9445818463007429746864),(822,231453774987314),(834,2809947),(838,136903896236219),(842,6107357209),(850,572011034853228594),(851,100617461981336),(853,112162468438180),(854,13825990839),(855,9187437915495692828825),(856,1121513417418907801),(858,100616522375319),(860,8892393620597372223646),(865,1085467027341361315),(866,1720478423561011327),(867,14499438098204019703812),(868,170982581428279),(869,14647012050793696116740),(870,571989592027619353),(871,14794631044877875544068),(872,1085471976418779296),(873,3394471156330082484260),(874,1540282755714572313),(875,202866204311632),(876,1751945887061426180),(877,227055728476210),(878,25501851677),(879,3252489),(880,1004406083547447455),(881,7707630119709252583934787307225092),(882,14610163604140780027908),(883,67103500542409780936212632),(884,14942204997467551956996),(885,140754603040951),(886,104465886896278),(888,14610172612439680614406),(889,130869245464505973024653331),(890,127243058301481241373081635),(891,11437233557518980358191),(892,481930243662561321),(893,3514711),(894,3514715),(895,66524413362229),(896,13624737989),(897,3252501),(898,227057674444855),(899,119998506065966369440251928),(900,8117540287063797620936),(901,8707921672961711882405),(902,8892402629995113406633),(905,62129789698128),(907,990912328639307975),(908,3547417),(909,3186971),(910,2916357),(911,115463336817676664797782057),(912,7969952795633866948744),(913,102266125508775),(916,66524480471069),(917,3383643),(918,3416379),(919,12550856870),(920,3186983),(922,3252519),(925,3449129),(926,12550840484),(928,3186987),(929,139652272644191),(933,8518926503855319409912520997126148),(935,453139856041862882764267921428),(936,3252549),(937,3449141),(938,819754098428944425),(940,188188649182078809048271159300),(942,10872873109),(943,1017913033534800034),(945,3113051),(948,25637150847),(949,3416411),(950,9187334330504500977717),(951,229254751731762),(952,15168323765),(953,188185324230183448801647394820),(954,3187007),(955,193137688850243785514731831302),(956,767592950392973736435606020121),(957,1121520566727565490),(958,3219787),(960,1032471614103229631809125130256),(963,25503154388),(965,3252551),(966,188180185373013794954013704196),(969,178125917454405),(970,3481929),(971,190221686366234),(973,3187019),(976,960747860090075234451061276704),(977,4169459615446140887081),(981,7379206587923457818631),(982,918838790138970266),(992,3514721),(996,3113037),(997,3481957),(999,3383659),(1000,3416427),(1001,111232391533889592634998824),(1003,3187055),(1011,14351918195407746891782),(1014,3468303168071438483481),(1021,1153024870512304281),(1022,12080996517),(1026,194071386259504),(1027,4169387549606235471904),(1035,3137905),(1036,16711753881),(1042,210015244394575),(1043,16711852233),(1044,69827109019703),(1045,208921840533684),(1048,23575750731575332442406918),(1051,195717969240100),(1057,1148548761762881719),(1059,119860593516741),(1061,66527030820914),(1065,66527030583337),(1073,210015244632155),(1074,139649251500085),(1075,815249400364548244),(1079,479136349876861461947115259306474276438020),(1081,1747605566588583940),(1082,8855509141299683492042),(1083,11437355163505415086118),(1087,1058450378587398298),(1089,32439351549993),(1095,7969952806079697199254),(1097,1333096279584350225),(1101,1541619128760588146333754964705284),(1105,69822948220969),(1107,945879890103870767649855569975),(1113,8560194570494699405465),(1115,981897980142665818),(1117,8560307168732660514982),(1123,1076482920313839767),(1191,1121516718034165913),(1194,7181082669),(1196,14462598659850004201478),(1197,1582191371073917402547305542893572),(1198,1720444884026351671),(1199,104466155479194),(1201,116558433542167),(1202,3137657),(1203,2809977),(1204,3383607),(1205,3088695),(1207,14351864145614343290884),(1208,188181697009966716149051817988),(1209,14499483139698522718212),(1211,8781708649255677542556),(1212,855784546461147305),(1214,15772303538),(1215,140750240325787),(1216,7969898756287098986646),(1217,11437260579666835947545),(1218,855787295844130979),(1220,1720444884227596335),(1221,3088741),(1222,116560313516069),(1224,193522569969696),(1225,27984879669),(1230,199018987479114),(1233,199018987479082),(1234,1071985917487964323),(1236,15906439365),(1237,100617462005910),(1238,572019282264277054),(1239,38387453335714659312222246),(1242,19932323896),(1243,3514697),(1248,16107839691),(1250,25502113852),(1251,3023129),(1252,3088753),(1254,3383679),(1255,4686017981958144327735),(1256,210015244214327),(1257,572023680512278584),(1259,1720507014756073599),(1261,4464364289959383040008),(1262,104465887043734),(1263,210015244476478),(1264,140200283381914),(1265,17114800360),(1267,27985141820),(1268,3416445),(1269,66526627987512),(1270,17181909161),(1272,3481897),(1273,193528073011232),(1276,1058470170803429546),(1277,1153054008510062752),(1280,69827109044280),(1281,1585329197550215200),(1282,1058450378654703779),(1285,855787295844245658),(1286,210015244378174),(1287,136903694819497),(1290,3449209),(1291,3514649),(1292,4464440851152175808532),(1294,3416421),(1296,3383639),(1297,3416373),(1298,3449175),(1299,1720568580225490976),(1302,210562785607712),(1303,100617462030486),(1304,69827109437502),(1306,25636626494),(1309,8892402629995650220201),(1311,69826371092542),(1312,954863184681312297),(1314,69827109306430),(1315,8523817022),(1316,3407993),(1318,8121049156),(1320,53882244448306),(1321,140754602934455),(1325,102266796671027),(1327,824258248819630228),(1328,1044935730676441224),(1329,1117025214779031651),(1334,7748194939218750526739385363333126),(1335,3121273),(1336,991324),(1337,562167573919715774491444159240730038108166),(1340,74961260074948294159048773),(1345,1044934630695002248),(1346,14315015698961427202052),(1347,945885326617211867331729629209),(1348,113813078073507),(1349,1144016572014460980),(1350,3113149),(1352,195719647043657),(1353,62129789599804),(1354,89071113412759),(1356,11437553315291882373142),(1357,23891632196),(1358,124258908332213),(1359,99517749035069),(1360,103366375415956),(1363,193520355352608),(1364,3416124),(1365,202317723410480),(1366,202317723713609),(1367,103366375415972),(1368,25636626542),(1369,210015244656747),(1372,53881573097508),(1373,25703497764),(1375,23891632164),(1376,66527030607908),(1378,8120975396),(1379,8121049124),(1381,1071985916682657955),(1382,1720444884228071518),(1383,1058473470948925609),(1384,1585329197416144969),(1385,1540282755110592537),(1386,1873567271356948535),(1388,71939757254703061325463722),(1391,130857723322570),(1392,3449143),(1394,1585329197550370889),(1395,2891897),(1396,544997683627786313),(1398,69827109437534),(1399,72241988714110318246510746),(1401,140754602672239),(1402,855787295844262058),(1403,3121505),(1404,8120926264),(1405,69826371108956),(1408,210564060921936),(1414,124258908299445),(1416,62128715956297),(1420,3481969),(1421,188029843783762),(1422,572019282264440905),(1423,1071984269830987939),(1424,1810553),(1425,119860459299015),(1426,3137596),(1427,140754603040990),(1428,837767947586076827),(1430,1153024870512328767),(1435,28186492957),(1436,3449161),(1438,16712081624),(1439,140754603040958),(1441,3449113),(1443,3449189),(1444,140204444573918),(1445,124258908332215),(1446,990912328840544404),(1447,8670969634171584471212),(1448,72544109439017634902868104),(1449,8670960626971926872218),(1450,25703178293),(1452,71335294344902343740719266),(1453,17114734814),(1456,8043757814362546061384),(1457,119860995547231),(1459,16712081577),(1460,1751954682080706564),(1461,115460667695267),(1465,12986931216838931570757),(1467,100617260621977),(1468,71333560148283137287602345),(1469,1157529020365422758),(1470,981884784526180375),(1471,4685981961958627696695),(1472,210015244214303),(1473,210015244181535),(1474,104465887019177),(1475,1603459593328459812),(1476,3187015),(1477,130857454813255),(1480,3121521),(1481,69826572566601),(1482,62129789435952),(1483,104466155495593),(1484,14631469139),(1485,99517077889177),(1486,10805797016),(1487,14631469149),(1493,140203504943294),(1494,188022797328454),(1498,130857655910566),(1501,25501802525),(1503,8120664120),(1505,1144028117624897718),(1508,9482711950605160300746),(1510,120407396180123),(1512,1720444882952609847),(1514,1603421121025130564),(1516,115461271264297046370148446),(1521,990912328840634522),(1524,122606352302232),(1525,139652607492189),(1526,89464975092337560468619289),(1527,1486237360290619461),(1528,819747501359702073),(1529,1540282754305286169),(1530,117110136520861),(1533,136354072559709),(1534,11437260581316170539046),(1535,17047437407),(1536,819754099503210553),(1538,11437553315291949621270),(1539,195720250826793),(1540,990912328639266975),(1541,14631469151),(1544,4605253625518431244175993409098500064176816132),(1545,23623090193),(1546,140754200207561),(1547,106396097874054522259865624),(1549,140754200207513),(1550,13624737991),(1553,206716306628649),(1554,21103076649220553042591711637287256068),(1557,118479416146543790858043398),(1558,732949361370965355011336642568),(1560,23891435556),(1561,14093884491596361588791),(1563,128657827389637),(1564,195717633581097),(1565,14094360739),(1566,23892369444),(1568,202317723713613),(1570,7969898756286897660052),(1572,7139640941020871595131666516082692),(1573,12986931206393436872736),(1574,1720568580225597519),(1575,136355146301539),(1576,1333096278779002897),(1579,9372026982009962094644),(1580,8120655925),(1581,103915929772194),(1582,25501851701),(1584,188022796754963),(1586,231454378729513),(1587,13577375657530682105897),(1588,153941828894725),(1590,4259921471595009711509078536024762669326188548),(1591,1585336893124976672),(1592,69825297104956),(1594,13691756725),(1595,180325209153544),(1596,24696987665),(1597,11437233557518980341782),(1598,209465488687166),(1599,129206710657187),(1600,544980639586648086),(1601,1657386790178627625),(1602,129206710624419),(1605,1116992771199557683),(1606,1927017100693637863179502787624964),(1607,121510733455532),(1610,25501802541),(1612,11363640238757300838436),(1613,1896048432230342692),(1615,17114800297),(1620,15906717853),(1621,959370086871089305),(1622,195720250826797),(1625,193524851785820),(1626,132505044328614),(1628,58487938588842074040215266024526757892),(1630,1144016572014461054),(1631,544989434740121641),(1632,544994382542446633),(1633,228706942304318),(1637,72542412176413472540459100),(1638,115463853326510728799469615),(1639,13691756731),(1640,71637525696216612669448346),(1641,991292),(1642,1071961176664260777),(1643,10330428913095199105044),(1644,1711563576638349353),(1645,210015244656719),(1646,855787295105867929),(1649,855786745685754026),(1650,188025011920918),(1651,117572721930475793989894150),(1652,12684566584),(1654,100617260703894),(1659,1630372891680661546),(1662,140754603065503),(1663,22951976982),(1665,9445818464107210014889),(1666,107605761446326966176481300),(1668,6936791017816621072532),(1669,25502113869),(1670,66527030706212),(1671,7969813182946242404488),(1674,140203772854423),(1677,14027391175),(1679,8781695138457600843934),(1680,1711570176124502061),(1681,1720444884227645487),(1682,1540282755110658079),(1684,837759151493054619),(1686,3416155),(1687,8560099994902725992584),(1689,999919528095088794),(1690,94569275646117),(1692,104465887043750),(1695,136905372639385),(1701,131407411396759),(1704,8560307164334278385830),(1705,103366643867802),(1706,207268747133008),(1707,1085476372988846238),(1709,1148518521434792089),(1716,132502493905032),(1718,927844338582708382),(1719,12215083159),(1721,8781708649257825427661),(1725,1603398026851606581),(1726,115465550999020521906536510),(1728,103371791337882714293026871),(1729,69826572542025),(1731,4563894308),(1732,14094393507),(1738,115461271030077425455972411),(1740,130855978188963),(1742,927842140230459543),(1745,918833841732616340),(1750,15705210979),(1752,139654620708959),(1754,8855274923878597517424),(1759,70428120337833205308014750),(1761,1144030866068373672),(1765,9372062984418702459000),(1767,128106930692293),(1768,112162736890010),(1769,9371765743541136859193),(1771,6863008542919232012345),(1773,100617461989524),(1779,17114800344),(1784,56217854791930927072509980),(1785,104465887019183),(1786,824258248886730900),(1787,810731503931039785),(1788,9371630605861944369161),(1791,855784546461147286),(1793,25569353796),(1795,122608030015637),(1796,116011228913830),(1797,954863188641259577),(1799,69827109437496),(1802,124259780911270),(1803,117110539198617),(1804,7379517383580169338937),(1805,846776246755106969),(1806,100616186830999),(1807,8080633281519486935193),(1812,8633760840166997958697),(1814,229260322553963),(1815,15385584476999713144939),(1816,7707630109734470919033465816006660),(1819,12619032164378748715077),(1820,14094370921041806483550),(1823,2974053),(1827,8117526774615043907737),(1833,6862999526923884249145),(1834,66498890031626628566835352),(1845,72544330885527008173482188),(1846,140203706269879),(1847,8781708649257691111597),(1849,195719647174733),(1851,1148554258247311480),(1853,9150395774467387613225),(1858,131957301944492),(1860,71335220530913799000727762),(1863,767599597861852779397077336086),(1864,116558635663509),(1867,103375185223521609693282326),(1868,104466155495590),(1874,579387977797812130688010534940),(1875,16108069021),(1876,140754602934459),(1879,130304208838818),(1883,127558517121227)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474167 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c0ddcc65101d 0x4de09b8903128a 0x3fe09b80ff11e1 0x2407f817d1259) (w 0x3e00788111632 0xdd41e383c50015 0x17f4256846281ff 0x65400941378bf2)) (q (w 0x35606a84fa83df 0x13844a78b4b1979 0x252400785a50b7a 0x24dc60d892d0d7e) (w 0x16940e485bc8417 0x24dc11b892d197a 0x34fc00789490416 0x31c365420b926e))) (q (q (w 0x168420586e5060a 0x30e46418bbb0cd2 0x1fac3ab88370b5a 0x7741a287cd1026) (w 0x28c2d281c88433 0xd144a488830b7a 0x8a620b84648393 0x25a412482ed1979)) (q (w 0xb440f982230e6e 0x16942e68675066e 0xd1417c892d007a 0x23c40ee820b11ba) (w 0x82c46e81c909c2 0x1422124c92d11e2 0x8a41248bff0c72 0x23c410588dd0392)))) (q (q (q (w 0xcda114c6fb125a 0x1cfc11181f30b9a 0xf40ee81c90452 0x82c46e8345125a) (w 0x134c00741c991e2 0x1dc20e4c9370392 0x25242de820b89c2 0x134c00785a5125a)) (q (w 0x240c114c9370447 0x103c1cb41c98392 0x92606f8cab09fa 0x7260e48827126d) (w 0x19d2125c2f30ce9 0x2e7c57d426b87c2 0xa260e480c517fe 0x72214bc3a10889))) (q (q (w 0x38b449842d18d3e 0x314168881b05bf 0x9942a042e38392 0x107c1888d35038e) (w 0x1ab41ec8e911356 0x1a9c2228df50866 0xb7c40d895d0882 0x1a3405182e30abe)) (q (w 0x69434380450512 0x3160e480c51032 0x71e168856b0391 0x18342e180910ebd) (w 0x1694345851b038e 0x27a43c341c7834a 0x1ab422242659036 0x135c58d85c68513))))) (q (q (q (q (w 0x99413586750122 0x15ac40e8a250b4a 0x3140e481a5038e 0x2462e9868b0a36) (w 0x23a447d88a31231 0x55c0ad811e818b 0x37cc6ce833082af 0xf840b580c082b7)) (q (w 0x19e44e4865282d7 0x30241e9853c838f 0x2afc2ce878084cb 0x2874462894517aa) (w 0x154c1c5875884d7 0x1a3c348859f0aaa 0x962168cac50b66 0xbf40a8891303e2))) (q (q (w 0x167c53886910aa6 0x218444a86670cd2 0x77c62e8921118a 0x162471b42df83ae) (w 0x154c372826f0ea2 0x23742eb88b285c7 0x16345a7811f058e 0x10420681d30abe)) (q (w 0x1b9413786df0ea2 0x108c58c88c510c2 0x1712020c1d10426 0x71c2b6849f0526) (w 0x1042378c41049e 0xb8c34c82ff05fa 0x2c6444a82df0b56 0x31744908763127e)))) (q (q (q (w 0x108c16881df0426 0x23c41358861118a 0x218416881dd03be 0x108c50e894b118a) (w 0x25244f489031776 0x28844b487ff0ff2 0x20043e08a170fee 0xad40e34041840a)) (q (w 0x46424885890fce 0x75420686d903a6 0xb8c06187510696 0x9cc27f8a850dca) (w 0x1a442a385550aa6 0x101470f88dd14e2 0x218444a8ac50b56 0x1d8c49f84e1118a))) (q (q (w 0x3a5c64041198846 0xd2c1178b8901d6 0x8be13981e1150a 0x1bcc2868181027d) (w 0x16406180eb070e 0x1e1427f871b16d2 0x16cc5c384050efe 0x154c72388dd045e)) (q (w 0x29c434885470aaa 0x199c33485a10b3e 0x108c02082f90232 0x252c4628861112a) (w 0x1ffc58c8a1d1006 0x200450b87f71442 0x27a43b1893f09c2 0x1064a482050ff2)))))) (q (q (q (q (q (w 0x25142a382ab06d1 0x13842cd859d14e2 0x1fe44f48763127e 0x3ae4a58041040a) (w 0x28740758a790b55 0x27a43b1893f09c2 0x8144a580410ff2 0x12440d38a0281d7)) (q (w 0x774310839300ee 0x25c43eb8b690e4e 0x32542a98a850d9e 0x2aac149859d14e2) (w 0x214c548826e8233 0x240c5dd8119158a 0x24b4262817d01d6 0x231443088950082))) (q (q (w 0x288c4f48a1d1296 0x1f043ff8b190ff2 0x24dc4a482051002 0x3ae28b888e8083) (w 0x175c10480d91aa1 0x139461b85428233 0xd04478413f87c2 0x2d9c0e4417d9226)) (q (w 0x321402380ae8303 0x6427081730bba 0x1aaa0d3c0330392 0x323c2ab81a703d2) (w 0x175401981c9057e 0x24820d3c0330392 0xa0c19d80610af2 0x8fc11c890303a2)))) (q (q (q (w 0xb1c41380470452 0x323c0d389130a8e 0x138433a85d511ba 0x72400c85a5057e) (w 0x72415f80e50066 0xfe41fd40618066 0x7a60198884834f 0x340a102c56b1825)) (q (w 0x21744ad42298ba2 0x2f8c1e9422f9122 0x9ae4e68b808473 0xad649f8beb15a1) (w 0x14f40d2845f010d 0x145411142bf89c2 0xaac5a642d1926e 0xc1415a80c300c2))) (q (q (w 0x1d6c3b08a230f82 0x240c169833b064a 0x7cc07882f105a2 0x8f448981d1037a) (w 0x11c46e8a61047e 0x252428a892d0a32 0x3c2d281c90baa 0xc92007c9370302)) (q (w 0x2b8407882d30676 0x7cc10487e51226 0x237417c80f91556 0x14544968519008e) (w 0x175449b81811292 0x3e00782b30392 0x145400782231205 0x3e0e484e9126e))))) (q (q (q (q (w 0x7ea030c1a5010d 0x352c19941819312 0x22c20e4c5a50b96 0x88e08f889901be) (w 0xaae04b8099038d 0x188c2e781170b95 0x45e2d280930132 0x45c155c2ab1179)) (q (w 0x27c43ca822503e6 0x25c049867b0ffe 0x4845bd8688822f 0x1e6438c811d1132) (w 0x3a40e48417085a 0x34e44d58199062a 0x25404c82e5155e 0x1c64111411d8126))) (q (q (w 0x30c04980950f32 0x19344e3811e8243 0x172c11b860d1132 0x48421684171162) (w 0x24c04a80990186 0x74408e85a5012e 0x173445e8315115a 0x4760d285d303a2)) (q (w 0x31e2090c56b001d 0x47462841998fca 0x47608b88c10426 0x105c2e5860d0ca1) (w 0x1cec4db87e5085a 0x24c04c811d0e7e 0x22b42e688bd0b4a 0x47608b88c10ba6)))) (q (q (q (w 0x89439d87e50ca5 0x24c04c811d03e6 0x23042e688bd012e 0x1cec0cc411d822e) (w 0x22f4109811d017a 0x2f608b88c10b9a 0x22d44588e171b7d 0x16642af85470a96)) (q (w 0x19e440087c11826 0x229445082e516ee 0xd2c1a083471132 0x229417688a8822f) (w 0x69445083391326 0x22d445884e10cea 0x2aac3f189e90ec6 0x17342e988bd115a))) (q (q (w 0x169404b81171182 0x26d444940bd817a 0xcda08bc8c1068e 0x2f419b411d83e6) (w 0x25c04982208333 0x50c118422383ba 0xdec15e85f9020a 0x88c39c89931152)) (q (w 0x22842d2819903e6 0x1ce20ccc0bd0c46 0xbcc11188a91326 0x89605e833703e6) (w 0x264c454839512ed 0x47411142b58e72 0x16941128199056a 0x47631188a1017a))))))) (q (q (q (q (q (q (w 0x7cc1118aa90e71 0x228405e837f066e 0x8744bf81828333 0x308c460877b0d7e) (w 0x1ffc2d283b31aa6 0x264c45482ed13e2 0xcdc0f982230e72 0x14cc0e28211017a)) (q (w 0x2f42d28213066e 0x4760cc811d1142 0x229425886ad1d31 0x884454833903e6) (w 0x1f8c39d89931126 0x169404b80930fca 0x194c45081dd017a 0x25c04c811d117a))) (q (q (w 0x66610288c4823b 0x278c26988bd100a 0x22c2102c0970132 0x16642a588b50416) (w 0x230433c88010f82 0x4742d280bd040a 0x47654f8cd2817b 0x1f8c4f48a8d0621)) (q (w 0x19140048650840b 0x88c26988bc8447 0x47446080bd040a 0x193c63287e4823b) (w 0x26426988bd0012 0x12c0378ea5012e 0x134039804f00e2 0x474102c0bd1142)))) (q (q (q (w 0x47608e88a1022e 0x1e44111ca1d157d 0x228414488a4844b 0x206444c8345067e) (w 0x89421688ad104e 0x2642e384b1082e 0x2f475282130126 0x1cc025811d03a2)) (q (w 0x134027806f00e2 0x226419f88a4844b 0x219c2bb80d31356 0x7cc11285a703da) (w 0x84c04b80930442 0x1ce20f6c11d03a2 0x3a940f682218446 0x12c08e81d1017a))) (q (q (w 0x13c037807100e6 0x94432641ed809a 0x7b42e688bd0012 0x4740e880970132) (w 0x1bc05e8ea50b3a 0x1cc02780710096 0x8846284097809a 0x1c4025806f1d4a)) (q (w 0x25c0268073009e 0x25e05e811d03a2 0x74405e8ac71d49 0x12c04b88c1023a) (w 0x13c037807100e6 0x814025c1a5009a 0x12e02588a1022e 0x152c026cae70b31))))) (q (q (q (q (w 0xb94223404f8886 0x15ac573859680df 0xbc2038c0950132 0x104a039c07d03ca) (w 0x385c458407d8c5a 0x25c41488a8812f 0xe841814097918a 0x12c44e80bd948e)) (q (w 0x25e4628097114a 0x22e42cb855f057d 0x1fe44008e2d0f82 0x152c45a88b10cf2) (w 0x25404c804d0a8e 0x22641a188a505ca 0x136025889d012e 0x136026869b009d))) (q (q (w 0xdfc2a585950d25 0x294c32d84430abe 0x25404c869b0d7a 0x13e025889d059a) (w 0x229402780711189 0xaac02688a1067a 0x15ac221404d8cfa 0x1f04609804f8ac2)) (q (w 0x2642026c04d1002 0x327c44e40718f82 0x231402688c10096 0x13c5168a34812f) (w 0x1ef204cc0950132 0x664078833b0c7e 0x25445880e51132 0x227402688c10126)))) (q (q (q (w 0x24e04b869b0096 0xe844c98b971151 0x1a6c0cc80990f76 0x227404988a5012e) (w 0x2d418940938096 0x2a7417383911596 0x18341d385a51152 0x2b3434f88a51172)) (q (w 0x1ee41d089cd0606 0x22f40cc804f0132 0x230404988a109a6 0x1a6c025889d009a) (w 0x3abc2fc404b812e 0x80c62d404d8ffa 0x13e1f1823d047e 0x24e4ae84410d3d))) (q (q (w 0x16942e08e6b0841 0x22ec31e8312812b 0xb941048303145e 0x2660f48894812f) (w 0x142a05ac4d31119 0x221426c85610312 0x108c01680310066 0x15ac3d54117816a)) (q (w 0x2d4211802d0062 0x26205ac117112a 0xc42888cff0ad6 0x209c43e402d805a) (w 0x347a018c881016a 0xb204ccb77071e 0xb6018889112ce 0x203a018c9e70f4d)))))) (q (q (q (q (q (w 0x11e4349870b0c52 0x13643378547090e 0x103c47484fd0a02 0xa0c63a82db00c6) (w 0x32ac18a88e306fe 0x2dc28b80df1c2e 0x2d405b88e6816b 0x277a05ac0b711c2)) (q (w 0x2d208bcce5063a 0x2afc48640b5834a 0x62652080b4823b 0x3a4485803119fd) (w 0xe6c1bf80eb00c6 0x2712018c0b50682 0x242c0d08547022a 0x18c01884410a02))) (q (q (w 0xe6c0c480df081e 0x2d41a0837f18ea 0x3ae65589088063 0x2d41a081a50062) (w 0xc428b89088063 0x3aa018c0b50682 0xc44f5837f034a 0x391c270890a816b)) (q (w 0x2d42a3854b1212 0x3ae0d28caa816b 0x103c280854713d5 0x37c075837f18ea) (w 0x62601881158a2e 0xb40148b3709e9 0x1f0435183af0333 0x1fdc4008a15139a)))) (q (q (q (w 0x4245ff8b9f0cfa 0x2d40188189126e 0x19842b581988313 0x52c1bb41e9939a) (w 0x245c1d082e71c72 0x27342b589d10d46 0x15020f6c67d0fee 0x273c1af855f0262)) (q (w 0x151c48b82db074e 0x7a433e87f90e5a 0xdfc63a839108be 0x1f0450a87f703da) (w 0x7a20f6c67d1002 0x20043e087f7142a 0xc7c28641e98cfa 0x2734335856b146a))) (q (q (w 0x20c43d042059442 0x15542a9861919ce 0x3334559856b1c1e 0x7a44988b83040a) (w 0x27344b487c103da 0x24dc33e87f71002 0x2d401881090846 0x7a6025802d0312)) (q (w 0x7a4031839b01d5 0xe4415140638312 0x143442684948313 0x2e7c5cc827f0712) (w 0x1fdc51087f913d2 0x302c1e888010f82 0x7b60198c0a83d3 0xfa2102c29d04e9))))) (q (q (q (q (w 0xee41ba82051966 0x7b448b839105ce 0xcc5cf893303d2 0x7a633e88010f82) (w 0xb2c00980d31a11 0x6244bf83eb0356 0xcc1c889e10772 0x157c2c941898d7a)) (q (w 0xb1400586310d66 0xfb41f581a10356 0x1af440087c1173e 0x7b601983d106fe) (w 0x25a45fe81f31969 0x2c48b867d0fee 0x7b41d083c10786 0x42433e81e90312))) (q (q (w 0x2d40318115016e 0x169421a40318062 0x12ac2c140638bae 0x322c48f40b58bfe) (w 0x7a60cb8608822b 0x4061998101065d 0x7b6025802d0dc5 0x25ca110c04b1509)) (q (w 0x12c37242238096 0x1660258058844b 0x1ea128c04b0dd1 0x10aa03dc02d0096) (w 0x1f9a13ac02d0096 0x1bc2141c04b005a 0x2562144c02d0096 0x25ba14ec02d0096)))) (q (q (q (w 0xb436542a3805a 0xad601686c68557 0x20c2028c02d00a1 0x12c63642bf805a) (w 0xb461242c5805a 0x12c61542cb8096 0xb414642d1805a 0xb4025886e851b)) (q (w 0xb8e0258c8c85bf 0x32e2175c04b10e5 0x12c44d42ff805a 0xb40258c10861f) (w 0xb40258a72862b 0x12c016824c863f 0xb40258ce6849b 0xcde0168b68864f))) (q (q (w 0xb86025802d05c1 0xd5e025802d14d9 0x1e021aec02d098d 0x12c3b9435f8096) (w 0x12c0168e3086c3 0xf060258970872f 0x9621e3c02d0db1 0x78212cc02d0096)) (q (w 0x12c2ba41e18096 0xb40ec43d1805a 0x16025800483b3 0xf8e016804b0eed) (w 0xf9e025802d0811 0x866016804b0431 0xfe6016804b0e95 0xb6016804b056d)))))))) (q (q (q (q (q (q (q (w 0x1e32137c04b04dd 0x12c11742b78096 0x8be15182208097 0x6621fdc4d911f5) (w 0x1e9c3dd881b014e 0x1a943b7866d075e 0xa4144440989b2 0x6663de81988857)) (q (w 0x3264182838d0199 0x1d4c38182ab036e 0xa40cc831d0512 0x33607982d3146a) (w 0x2eec26a85491891 0x206c41089e90f82 0x176467f81f1019a 0x152c20484d905ee))) (q (q (w 0x13540ec40cd85a6 0x27a43de881d0d26 0x152c06687a7144a 0x6de12a806c819b) (w 0x146446888350199 0x39ec48840cd8a2a 0x24f20eccc0111de 0x10b66d885610066)) (q (w 0x117c43f816b00d9 0x5ae0a4837704f2 0xf6a0e7c1cf1285 0x6740a4837d16d6) (w 0x1384179808b053e 0xd9c0b58c08853f 0xbcc270819d0336 0xedc13c416b853e)))) (q (q (q (w 0x524179816b1a66 0x23f419e890c82d7 0x79439e42799286 0x73e00481ce853f) (w 0x140209fc14b027d 0x3740b843678a2e 0x10c610185be87b7 0x1df414e443385e2)) (q (w 0x110e3398072886b 0x111605785dd008d 0x111e26286d71559 0xbc2225c6370bfd) (w 0x112a22ac54d0d4e 0x20c27d444b8b4a 0x11961728caa88c7 0x116a237c79b0441))) (q (q (w 0x97c2be4435886a 0x15542c9445b85ce 0x40617781008923 0x40224ac0590f09) (w 0x15045ff449f837a 0x158446a44a18abe 0x12ac2578038895b 0x2cfc1dc8e770073)) (q (w 0x2241e944b9964e 0xb9c67144bd811a 0x24ec0048aac898f 0xe9c20b809c89ab) (w 0x319c40b83a889cb 0x24945b08a0e89eb 0x30ec22244fd8cee 0xf1c110439f873e))))) (q (q (q (q (w 0x1fb42d28b8a888b 0x2e4c0f9860d0012 0x3c5ff804701f2 0x24ec35d84fd104e) (w 0xbe41cf890b0baa 0x28a07cc6bf0212 0x169454e85c109ca 0x3c5c9860d0012)) (q (w 0x134c49d85d50d76 0x175454182f116fa 0x23ec2ee804709fa 0x1396485810901f2) (w 0x11c27285d500bd 0x42407c88fb0bba 0x39446a40f993da 0x24e207cc92f01f2))) (q (q (w 0x185414e44e59b06 0x320c5c8827e89fb 0x8de27882368a0f 0xbac3dc826b0505) (w 0x8dc46a802d05be 0x2e4c27a86150a0e 0x23a442880a317fe 0x131407c800f125e)) (q (w 0x2fd40f7402d924a 0xb9c21e84c706f6 0x1394016845b0722 0x3e410a8827124a) (w 0xada016c00f125e 0x2eec2cb82df02ee 0x1f042868c9519b2 0x20845a38a2513d2)))) (q (q (q (w 0x38e430b881d1036 0x135c3a18b9306a6 0x3e4474885118fe 0x1394262802d11f6) (w 0xfba11bc00f125e 0x183407b84f70a8e 0x3de262856b1726 0x1694492892f0a32)) (q (w 0x185c16f426b801e 0x1f045ff8b9318ee 0x235410c803d136e 0xce421f838b04d6) (w 0x8dc1788b4b1216 0x214449284e50b4a 0x23ec0ee800f125e 0x209c07c88e9005a))) (q (q (w 0x3e401680c5125e 0x134c49d402d801e 0x19cc72a402d805a 0x145460d854706f2) (w 0x9041dc837f0eda 0x20ac34887870d1e 0x24943e788111346 0x1e8c3e287cb0d76)) (q (w 0x3e447482f9180e 0x2449c893b005a 0x7a429c40c589a6 0x7a635d89e11d52) (w 0x31dc2f2879b17dd 0x2ce43e882211536 0xe241c38553168e 0x2a4c38987e50fc6)))))) (q (q (q (q (q (w 0x235426284d5007a 0x19dc4288c1b16c2 0x2449d80f911d2 0x1aec49c859d09a6) (w 0x23ec0f480a31bce 0x316497802d018a 0x2cfc1e1803907a5 0xe65a486bb03d2)) (q (w 0x28c11bc6350a71 0xe447d83451106 0x3e44748c1b11aa 0x24bc062802d0d76) (w 0xb433c893c805b 0xf4c0c8812c818b 0x113a07cc4a5031e 0x8f20c8c40f0992))) (q (q (w 0x1c8211dc23b04fa 0x1b411d82011c3a 0x26020c8c0430322 0x48c00540fd81fa) (w 0x4b2091c0430322 0x1132096c18b0326 0x16ca0c5c41f099a 0xcca0c8c67b1316)) (q (w 0x19bc27d41939c3a 0x35e1a380d68403 0x78a11dc0dd1889 0xcc01641e38786) (w 0x8f62b58561001e 0x60a135c5470d1d 0x2d2409042df82c6 0xa9414541218abe)))) (q (q (q (w 0xa9615f85968517 0x2ba1a9c6c91809 0x2a7202fc5d500be 0xa82057c3910142) (w 0x7dc4d742a18742 0x219405141f78c2e 0xfbe014829c86f3 0xdda226cc61066d)) (q (w 0xe24165445b828a 0x87425988c6894b 0x14e435d82b10e5e 0x175421487708563) (w 0x2457d44d58b4a 0x5fc24c83e289cb 0x1a7c01485270a52 0x13d64e6872b0d46))) (q (q (w 0xc56404859d0629 0x13de24684990e25 0x13ee40489cd10c5 0xa1e2d380d3050d) (w 0xfb2285ceb70841 0x19e21f6c3e90cb2 0x2734321451b9aaa 0x14e640087c10fee)) (q (w 0x15060fe87350449 0x1526474803311e1 0x24222b0c2e512f9 0x39448445639836) (w 0x14ba2b3c9090d5e 0xbc44d2890b08a2 0x3dc30684d709c2 0x244c2d284411726))))) (q (q (q (q (w 0x146440c890700b6 0x158c35f890f1212 0x243400487a281ef 0x23842b186bf121e) (w 0x159c4798819120e 0x14bc07b83788a5f 0x159c479890900b6 0x3de484851909d2)) (q (w 0xde601680331225 0x2422132c71704c9 0x35cc132452f8bba 0x16942e080950a16) (w 0x2e4c016860d0012 0x10cc64f8913045a 0x1754484852f120e 0x2d9c48740958c8a))) (q (q (w 0x441bc4095812a 0x243c48680091b06 0x8b4105802c84cb 0x85413280391226) (w 0x82e269890f012a 0x169401684e10495 0x110457282650a96 0x233442082190f82)) (q (w 0x23cc48788830146 0x25447080f70eaa 0x209c26989070416 0x10bc03040959212) (w 0x14e40cc40f7859a 0x31341f1420b942a 0x85640087c10a72 0x20aa10cc2f108c5)))) (q (q (q (w 0x1fe41bf89e906ea 0x12b2116c67d177e 0x2884284850f01e2 0x138426b867d0fee) (w 0x273435184a684cb 0xde6407880915c2 0xba1f1c2df06e9 0xb7419044638926)) (q (w 0x316448c42dd8926 0x16b417e86908927 0x24f40a88492894f 0x3f2249c02d1216) (w 0x145c11d81230356 0x124c47d40fd8bae 0x23ec1a3833d11d2 0x242a091c02d127a))) (q (q (w 0xb449e834302a2 0x145c03982488927 0x48c173849311aa 0x2abc0e88b868493) (w 0x1a44112837f0ea2 0x155450e89e904fe 0x246433c8a710ff2 0x119c21188510492)) (q (w 0xd0c48582e5010e 0x24f409180b711aa 0xe6449c4249805a 0x24f433c87f91c5a) (w 0x12b609182e5005a 0x14be0918a8d1955 0x1924555829303f5 0x119c128874d098a))))))) (q (q (q (q (q (q (w 0x21c36e827f0527 0x14bc46a84931232 0x1fe43ff89e91632 0xb94256893b0cf2) (w 0x84c016893d10a2 0x92612489250246 0x19cc0e88c3d09fd 0x151c1bf83130a6e)) (q (w 0x27a406f868f0d22 0x235433c87f9143a 0x24f4124890b0686 0x926497802d0246) (w 0x9fc5c080290589 0x27a44e687c1166e 0x1fe43fb8801142a 0x1bc49f8bff0cf2))) (q (q (w 0x246463a81bd08ce 0x37c655817b1bea 0xb9446a88511c2e 0x24bc249c02d127a) (w 0x23a41a583411216 0x48c016893d0492 0x6bc0c684ec8247 0x63617286ad07d2)) (q (w 0x24fc0d7c769065d 0xb9404181bd00de 0x48c33e87f7139a 0xbc2124c02d127a) (w 0x103c2a384ff093e 0x2a841bf8c750d26 0x1fe44f481090492 0xb449e81230cfa)))) (q (q (q (w 0x40610681008493 0x9246ed80830212 0x1a7c54383968493 0x162c184893f0d46) (w 0x1a4c50c811f01d2 0xdfc48c80c308ce 0xc4439e8ddb0d56 0x1fe44f482e510a2)) (q (w 0x1fdc4e687ff0f2a 0x48c33e8801142e 0x47e01e802d127a 0x200450b81570e51) (w 0x9c42a041578cfa 0x21440f581b1177e 0xa3c016893d0246 0x2fb418d846700d6))) (q (q (w 0x55c33e87ff13e2 0xf408f81d113b6 0x48c4748249124a 0x20a0abc02d127a) (w 0x31d40368aa103ce 0x924492811f02ae 0x124c1728bf511d2 0x2e7c1e7411f925e)) (q (w 0x24f20abc67d142a 0x2df20f3c02d0cf6 0xed4295424981be 0x125c2378458851f) (w 0x179c2f485a308da 0x333214ac29508df 0x12cc005449385a6 0xdf2157c2af033a))))) (q (q (q (q (w 0xbb407f82df85be 0xefc5c2811e81ff 0x38540c7411f85ca 0x264c08f88fa86fb) (w 0x24f4091867d0ff2 0x48c57c4497805a 0x2b1224fc02d127a 0x7741108393066e)) (q (w 0x1fe451189e9192a 0x24f442884ad8cfa 0x2e14474802d0246 0x47c47d82ed0792) (w 0x154c2aa84971232 0x1ad404f411f893e 0x246408f88d5043a 0x2a6c49c411f892e))) (q (q (w 0x154c262826e892f 0x2b044928b190aaa 0x24ec2eb87ff15f2 0x80c14c85c303ce) (w 0x24e42ce885311d2 0x169c49e88511596 0x14220f3c02d0246 0x1e6c22c840307fa)) (q (w 0x154c2f582690442 0xdd4347824104c6 0x27a43e88a21166e 0x1fe43fb8a1506fe) (w 0x2144091867d177e 0x24e42ce802d127a 0x18d41dc8aca84df 0x25a44c188d48533)))) (q (q (q (w 0x19ec03f87f701be 0x30c016893d0246 0x242c14c891905b6 0x96a03fc3a1023e) (w 0x2d40ce81c51c2a 0x23ec1248510833b 0x23a43fb80d71442 0x105c21085d70cf2)) (q (w 0x71470a85cb0b86 0x1fc5d5855f016a 0x242c14c891905b6 0xb449e811f0c6a) (w 0xf4203fc0c30b52 0x1fdc4e68969199a 0x273c0ff867d0ade 0x48c016893d10a2))) (q (q (w 0xcba06bc2db074e 0x92617781ff841a 0x24644f48a8d1409 0x48c33e80d70ff2) (w 0x924485802d127a 0x2ffc35140d7927e 0x48c33e87f7139a 0x24f449f80d70742)) (q (w 0x15fc1b540d7805a 0x16a44be8d990396 0xa6448c41cb8c6a 0x1a043fb896917fa) (w 0x7cc10188e90682 0x242c016893d0936 0x1402124c0d7023e 0x7142e1807f0876)))))) (q (q (q (q (q (w 0x160c210884708f2 0x18d42d484a91646 0x32ac47d429981ae 0x48c37f83d904ca) (w 0x105c14c89a51232 0x2c9c0e586730492 0x242c31a802d127a 0x6741d080d7023e)) (q (w 0x67606b86350b52 0x10ec03f8e850a01 0x10846e7814f1792 0x126c2e18e150532) (w 0x2cfc05a81c504aa 0x35c31a819d1756 0x58c009407f8b52 0x2d6502887f032e))) (q (q (w 0x48c0168a011279 0x6f41bf853681af 0x1bb42e5869116fa 0xe84074841711f6) (w 0x1434284860d03da 0x1d0c70780d70af6 0x19bc49c8851127e 0x1fe44f4807f09ae)) (q (w 0x19f43fb8a21139a 0x35e016893d0246 0x385c47484eb1231 0xc244858b7d00e6) (w 0x24f433984d71272 0x3a406b807f005a 0x9643928c1680e7 0xb4c20a8c95056a)))) (q (q (q (w 0x27a40f88ad301e6 0x20043e089690ff2 0x28842868a15166e 0x242a0b1c67d0fee) (w 0x1cc47d8163023e 0x24e40d888510a1a 0x1fdc510807f09ae 0xb449e81230cfa)) (q (w 0x904237407381ae 0x18343478c95045a 0x2eec48c83b90d6e 0x27a442888fb1326) (w 0x48c33e87f90fa2 0x58e2af802d127a 0x30c66b858b0d1d 0x242c0df88d5062e))) (q (q (w 0x57c2638e170722 0x285c3fc89e90772 0x24f4091867d1002 0x35c0398163005a) (w 0x57e03f89390ce6 0xa0c309824708dd 0x1b74175827f0d1e 0x58c5ad893a82c7)) (q (w 0x15a42b6815f1232 0x24e442880730abe 0x1fe43e889e900fe 0xb449e81230cfa) (w 0xa6c14a407381ae 0x57e1c38bbe81af 0x9620b1c55315f1 0x2be45df855504e6))))) (q (q (q (q (w 0x9cc5df419d83e2 0x1b740af82588363 0x88416d83c703e2 0xc940d986dd02be) (w 0x2df448582db082a 0x74429b8361155e 0x58c5cf855506fe 0x1a3c3488abf0362)) (q (w 0x27a44b48a210246 0x19e43fc87f7143a 0xb449e82f910a2 0x6f60d2897c8363) (w 0x6c449c807f05e2 0xb449e812302ae 0xe44173831280ff 0x51412e88b682af))) (q (q (w 0x2814179837706ea 0x6fe15b85968363 0x126c49c41cb80a2 0x23ec0f38c070422) (w 0x23a41dc811f00fe 0x8b6179826e823f 0x18c43a82931249 0x84c5dd822d0b4a)) (q (w 0x24ec0f3811f192a 0x2c6448c809b0772 0x1ffc50e89e91326 0x122c25784ab0ff2) (w 0x12f430483d30cfa 0x1fc47d88510b02 0x157c0168123127a 0xdfc17986e0823f)))) (q (q (q (w 0x47c091893d177e 0x3143fc89931232 0x31603f88fb005a 0x27a44e681ed0d3d) (w 0xfba08fc7f90fee 0x1fdc4e6893f19b6 0xb449e81230cfa 0x8b61dc8baa83cf)) (q (w 0x14411185530b21 0x20043e0885103ce 0x1fe44f48c951776 0x24fc014807f11f6) (w 0x48c33e87f7139a 0xfa0f3c02d127a 0x1b7c39a8c2d095a 0x544112864711d2))) (q (q (w 0x242c55385971406 0xa40f38b8302f2 0x1ffc4f888510d3e 0x20043e087f7139a) (w 0x2eec49f89931232 0x19f43fc89e9192a 0x23ec016893d0246 0x58a0f3cbff00fe)) (q (w 0x91e016893d0246 0x1fdc4e68bff0051 0x264c48c822d127e 0x48c062867d0ff2) (w 0x1fc47d802d127a 0x122c1d081b08493 0x1a7a0d8c29d06ae 0x6c212ac57107ba))))))))) (q (q (q (q (q (q (q (q (w 0x88c3ee82550492 0x1a441bf838b04a2 0x24fc5dd81e7048e 0x27a442885e1045a) (w 0x264c48c87f7139a 0x48c062867d0ff2 0x1fc47d802d127a 0x47c2b7829c8363)) (q (w 0x54460388e8823f 0x47c5c181e79216 0x24643fb89cd143a 0x1f2464a82231326) (w 0x6c45dd88511272 0x1fe44f4807f11f6 0xb449e81230cfa 0x47c24981e6823f))) (q (q (w 0x1fdc4b489cd143a 0x19f43fc89931232 0x23ec016893d0246 0x47e0d8893900fe) (w 0x21424b859d06bd 0x24ec3068c95155a 0x24fc5ad83b90d6e 0x24640d88939023e)) (q (w 0x28744f489931632 0x31433e87f90ffe 0x24f403f88fb0246 0xb64155402d805a) (w 0x2160eb82aa80ff 0xbc2062c24f0819 0x16a4196407380e6 0x115c229822e823f)))) (q (q (q (w 0x6c6007894a8247 0x1a3a0f3c0a3123d 0x2e7c18d84f51012 0x3c5b18b99005a) (w 0x8b6158834f0d1a 0x1392117c2ed12f9 0x91e007854b0aca 0x134c10682f1045e)) (q (w 0x926016822d0e5e 0x4ec234871b0441 0x31a42c9859102a6 0x1f0440e8b430906) (w 0x208437e85270a52 0x4ee2b284d910c6 0x3520a9c0e5073d 0x261206ac2f10a32))) (q (q (w 0x9220e2c1c505be 0x37cc2ae42498562 0x31f4347424f85da 0xf141158be30a8e) (w 0x169c0a5824f0742 0x19d4019800f02d6 0x8f4176822d09c2 0x8b412484e30492)) (q (w 0xdec3388e6e8457 0x15146678257055e 0x2d4c2308557191e 0x138463f84e1051e) (w 0xbc42d2824a845b 0x93e3118ea68493 0x3c4bb860d020d 0x16a401683b9072a))))) (q (q (q (q (w 0x8b4124853104be 0x1dac40d8e38845b 0x26942288bff0a5a 0x8b403984d70262) (w 0x31fc1dc84e1001e 0x7bc0348137049e 0xdc463f85a909c2 0x16942be4069845a)) (q (w 0x8b41b7806900e7 0x1364054850c80d3 0x3c406688ca8153 0x1a45658072819b) (w 0x2bbc125407385e6 0x334241413185e6 0x1cc0348130819b 0x254066800e8263))) (q (q (w 0x2ffc016822b0c1a 0x52c03981450c76 0x4c4058824b0402 0x2c40ab8c7f01aa) (w 0x1412058cc7f0262 0x151c1bf800f17fe 0x17cc31d83750162 0xbcc125814b028a)) (q (w 0x18340348c7f0262 0x2c9471c407380e6 0x2d40908b49001e 0xbc42708a0506fe) (w 0x34a034c06900e6 0xdd4748816103de 0x1cf4189805d0b0e 0x2fc34682e70722)))) (q (q (q (w 0x1f2412c407380d2 0x3d45708a2513d2 0x1a8c088881d1036 0xbfc69687ba8163) (w 0x167c05883ad075e 0x213449184090b42 0x9c11889f88163 0x174c15685a504ba)) (q (w 0x2d62d280690d1a 0x12c42e68b111265 0x3562d2800b0422 0x9744fc845109f1) (w 0x8ac5cc812101aa 0x2fc346802d173e 0x1a405a89230b4a 0x170c306813a816b))) (q (q (w 0xe3405885d31032 0xd3c00786d30716 0x26342d2802d173e 0x1cc47c833905a6) (w 0x1a345cc88e7012a 0x2d404482110242 0x8dc034822b017e 0x226696881a80e7)) (q (w 0x2d8c01680731c72 0x1a43468237001e 0x24c418688f880d3 0x2e6405f88e700d2) (w 0x1ce11580950d1a 0x134c0078d831265 0x24c4491807303d2 0x134c048407380d2)))))) (q (q (q (q (q (w 0x1be449840b183d2 0x1a345cc88e700d2 0x1cc05888f905a6 0x1ce1158095017e) (w 0x25400c80cd0059 0x2d9c00484e901ca 0x327c0078069047a 0x2ba058c0730456)) (q (w 0x2c42ea85dd0866 0x41c01640af80e6 0x134c05080090ef6 0x1a40f48391001e) (w 0x23b2058c07305ce 0x4447f8941073a 0x146474481728023 0xe0c11c40b589c2))) (q (q (w 0x2d409f84ff0dce 0x1a4270816b1b12 0xb205ac0b100e6 0x13942a380b5048e) (w 0x8f40348605001e 0xb400880ac816b 0x8ac04a80b50066 0x2c40348009015e)) (q (w 0x1aec083800e8023 0x30540348009005a 0x4fa056c0730022 0x13940228b510a8e) (w 0x3c40c8d8900d6 0x2b401984e1041e 0x8f400885150ba6 0x134c057807300d2)))) (q (q (q (w 0x1a607880a88023 0x1ce40e83f91561 0xa1a054c4f10d61 0xcc01640ad8ce2) (w 0xcc1a9800e815f 0x2d63428cfe8163 0x10741b280770279 0x1c6c5c483c70372)) (q (w 0x137426d82eb0dba 0x27a43968a990a1a 0x207440d8ae1144a 0x3c1d386a3013a) (w 0x3c405a802d0066 0x8f42ee88d11092 0x1de00880a305b6 0x2c600880b10145))) (q (q (w 0xcfc05880b50059 0x1dc47288d101e2 0x23da03bc827012a 0x206c4c988190152) (w 0x16c00783a70d46 0x44051809500ee 0x2a402b4077847a 0x16e00880a300b6)) (q (w 0x28c015845511ed 0xae02d80770022 0x2cfc49383150ec5 0xefc26c854b15e6) (w 0x28c019802d0d76 0x16e424823d0022 0x27b4218804700bd 0x3c01580e50baa))))) (q (q (q (q (w 0x2942015c07700b6 0xb4409c8359051a 0x206c3958a350a52 0xae413802a80b7) (w 0x16c203bc56f07a1 0x199c1e3840d0366 0x14445698a9907fe 0x20643a888d312c6)) (q (w 0x9fc3e482250442 0x2b8451289e90dba 0x274440e881b168e 0x3c00880a3047a) (w 0x2c604a802b109a 0x82406c881b035d 0x28c47c80571326 0x2dea05ac00f0022))) (q (q (w 0xb9434380970412 0x174c05a84d30122 0x51a048c02b0162 0x12d404840b18022) (w 0x2fca015c02b1246 0x28944c988cb0ef2 0x2f4440e881b15c2 0x24611e80110146)) (q (w 0x6c401983d70059 0x4433b8017047a 0x152c66540178056 0x6c4019802d0102) (w 0x5c33b80111b6a 0xe141fd401789a6 0x1a4440d876f0032 0xde4351859b0b4a)))) (q (q (q (w 0x296c1d38091047a 0x327c0a9800f012a 0x28c00b80e50baa 0x108c08140178022) (w 0x2bcc26980170056 0x24635d8033077e 0x23e447383390161 0x5c64f8091012a)) (q (w 0x24c421b80948123 0x545668bd10852 0x206c11e85351b86 0x23e449989930f76) (w 0xac21180110146 0x24400784d3002e 0x13a414b8094802b 0x8f428f8bd10d46))) (q (q (w 0xac21180110146 0x319c1414017802a 0x68c473803d18ee 0x8f428f859709d2) (w 0x27a458c87c105d6 0x206c40f88211672 0x440518017103a 0x23c49988d3109a)) (q (w 0x379a00bc02b0846 0x19dc00b81b10a3e 0x2cf200bc02b0846 0x5c01584230a3e) (w 0x1e1c57b8534802f 0xb2a048c02b0846 0x1f043518159097e 0x28c4048813139a))))))) (q (q (q (q (q (q (w 0x30c2058c02b0022 0x5dc170850d036a 0x1f0417b859702ea 0x20845a38a250e5a) (w 0xa0c51a881d1036 0xbac3e484a50e82 0x239c28380b10d22 0x183c30a809109aa)) (q (w 0x1a6c5c980090c2e 0x213400a80110146 0x108c00b8081011e 0x16e2047c23d0056) (w 0x6c4019802d173e 0x2040158677011e 0x1b3200bc4d3002e 0x245c94081867e))) (q (q (w 0xac019800f09a6 0x5400b84e1037a 0x13840de8014811f 0x5bc00a4091802e) (w 0x30240e640b1802e 0xb9417484bd08a2 0x38b4717899d0a8e 0x2c427080190d1e)) (q (w 0x206c3e889e91282 0x134c00a80090d3e 0x8f40198017001e 0x1152007c091011e) (w 0x6600a80170152 0x1a9c00c805f13d9 0x137c05989408033 0x8f4051854b088e)))) (q (q (q (w 0x134c004800f005a 0x6404a80110056 0x5400b80a9008e 0x15f2004c02b0846) (w 0x5405482e50d4e 0x5e00b80090b4a 0x152c0538ae509bd 0x2894007802d0056)) (q (w 0x1a8c41087c1103a 0x8f400880a3074e 0x3e00b809509a6 0x2400780390361) (w 0x48a004c677002a 0x247c4a18139026a 0x2a007c00910ba 0x9d43ef40118c66))) (q (q (w 0x5e179845a802b 0x157413180670305 0xbb41e483308033 0x157400c83e28057) (w 0x640e2809e8033 0xbb401983c90056 0xaa425e88428033 0xcc04683c901fe)) (q (w 0xbb400c8dff0032 0x175c29940198792 0x10b45fd85268057 0x24019802d09b2) (w 0x29467e83d28067 0xe635e862516b6 0x86202fc50b0b81 0x19e17880830266))))) (q (q (q (q (w 0x236a047c0090bbd 0x2448040918012 0x27e0048934812b 0x24aa051c0090a45) (w 0x2436040a58012 0x2c600489468153 0x250a059c0091221 0x2429040b58012)) (q (w 0x356004885c819b 0x1472072c00911dd 0x2453140ff8012 0x486004855a8207) (w 0xda2091c0091b95 0x241b141318012 0x38e00480e28267 0x12a09ac009189d))) (q (q (w 0x2408a404b8012 0x1060048040822b 0x6a209bc0090971 0x2421641398012) (w 0x4f600481d88277 0x2f42004c00904f1 0x1514016413f96aa 0x51e29e802c828b)) (q (w 0x325401481790589 0x154c4f489cd0f82 0x1fe43fb88010aaa 0x54e33c8ae90c5e) (w 0x6c2085c10b01c9 0x375c0f341619ba6 0x5be705809e82d7 0x79a0b9ce190149)))) (q (q (q (w 0xe407141759ca6 0x5de2d289f881c7 0xe020bcc5a5159d 0x173c0c541838c5a) (w 0x68e28b823a8317 0x7820d4c3bb12f1 0x175c07341af803a 0x64e06c819281cf)) (q (w 0xb0a0d9ca71013d 0x173c04c41b581b2 0x6e61c384a48133 0xe5a07bc5db01ed) (w 0x1c741f341c58f92 0x7661d681f6839b 0x120f0c33d0925 0x138401640038006))) (q (q (w 0x7a61f0802c800b 0xb20f7c45f0059 0x118401641f788ba 0x84629d802c841f) (w 0xb20a4c1490059 0x156401641438286 0x8ae2ab802c8433 0xb20a5c14b0059)) (q (w 0x14fc016422d979a 0xb62a1802c8463 0xa009c5250025 0x60415c400385ae) (w 0x169c10681688303 0xbe44c9817482d3 0x19e420880ae82eb 0x2b211cc095046f)))))) (q (q (q (q (q (w 0x169c1728e1d19da 0x51c703802c815b 0x8f61a280908477 0x9140eb81f90de9) (w 0xc9c35041f98b3a 0x4e00980d2848b 0x2ca123c451028d 0x92616981e70032)) (q (w 0x242125c241098d 0xeb4141424f8676 0x996104833484c7 0x42a137c28f06ed) (w 0xb213ac2f9068e 0x145c0b742798286 0xa4e11b80b2850f 0x176c16684cd0d71))) (q (q (w 0xb2426680e6852b 0x39a14bc0430bb6 0xa5c69742998c5a 0xa642ed8043059a) (w 0xa5e09e80b3033e 0x145c687808b059d 0x175c14b804302de 0xa66059819f027a)) (q (w 0x2424288851705e9 0x1fdc5108299082e 0x67c09e84410cf2 0x18c00442998166) (w 0x19e43fb89cd1566 0x9dc1498161027a 0x67c14c81ab052e 0x334c05942978166)))) (q (q (q (w 0x2734362429986fe 0x4f416686790fee 0x2ca154c0b30532 0x44c0a342ad9642) (w 0x12dc51d42af8abe 0x1c9432a82af0b2e 0x1f244208c950446 0x27341a489e91776)) (q (w 0xab440087c10fee 0xb3433c87f911e6 0xab60598297027a 0x240c380d70761) (w 0x18342da86a10d3e 0x264c3fb89cd0fa2 0x32545dd82210eea 0x27a43e4884111e6))) (q (q (w 0x2cc2a586790ff2 0x2417e8abe81af 0xab447981050d22 0x19e43fc8a1d13d2) (w 0x140b742ad8166 0x152c10542ad855a 0x82e3fb89cd0aca 0x6b415680d70d1d)) (q (w 0x82c3fc89e90356 0x23cc1a4819f0cf2 0x241206bc2a90166 0x1af41f583b918b2) (w 0x4f416680d71226 0x35e14c80b311e6 0x71a154c69d0c91 0x280c0d083e90566))))) (q (q (q (q (w 0x1ffc58c84c50552 0xaa633c88010f82 0x5842208a450165 0xe8415442ad8526) (w 0xa6414b8173055a 0x35c13b829302c2 0x83c2fb40d78166 0x340c33280108527)) (q (w 0xf6a008c6bd059a 0x1a3c04f81430a8e 0xdfc1c289e903ce 0x4ec3518c711036) (w 0xfa466781e6852f 0x2ab214cc3a1074e 0xfca154c6791392 0x1fe415989e9151a))) (q (q (w 0x13140548679038e 0x7c60f882a4855b 0x27a41e082710d21 0x29c43fc85550aa6) (w 0xaa433c81c70c2e 0x3440b841c7898a 0x30c2068c1430a62 0x1434138c69104e6)) (q (w 0x27a451087c10396 0xc741d683af143a 0x1fdc40085550aa6 0x19e45388a450ff2) (w 0x8e4481883d0c4e 0x42406b833d04ee 0x28744f484a68397 0x12dc242844e854b)))) (q (q (q (w 0xacc16386530c16 0xe84565804d047e 0x274451a860d03ce 0xa943f1881b0d3e) (w 0x254058809f0a2e 0x144a026c6050086 0xa2418e878b0802 0x336c5c18a350832)) (q (w 0xaa633387a71036 0x16417e8785170d 0x325434887c91776 0x1341548a1d13d2) (w 0x2c4211809501aa 0x1e1420685b0809b 0x2eec26d805905fa 0x1dbc64a86910f92))) (q (q (w 0x132154ca1d13d2 0x18142eb85a50276 0x5840e580d7027a 0xabe26c8a50809b) (w 0x343c1e1819b1755 0x2e20cdc0431302 0x6840d583df0c76 0x4dc3b188130f82)) (q (w 0x66a05cc0af0a96 0x4f402680b9050e 0xf5a026c6050396 0x2e605280b10276) (w 0x72c026819b815e 0x2e0c2338434850f 0x167c22889cd10ea 0x202430686170c2a)))))))) (q (q (q (q (q (w 0x1a3c57d8a5109f2 0x15cc26c85e10162 0x1d2430b81fa8563 0x102c1118b931556) (w 0x1a4417e838d0b66 0x1f1440487e1192a 0x12c06482208567 0xc1c2d080d50506)) (q (w 0x203c5a387530b5a 0x354110838d0d22 0x131403840c98506 0x14c64a82bf1026) (w 0x42420584070192 0x194a029c0a50162 0x60411187e30982 0x16cc1c5838d143a))) (q (q (w 0x29406a80531b0e 0x336c1418747053a 0x1a7428640538162 0x199c14680f30652) (w 0x136c26e804a80e3 0x203c5ca80710cda 0x77c348802f0302 0x1cd402982fd03ae)) (q (w 0xa0c144829d0e8e 0x28845c18cdb1a46 0x35415989cd12d2 0x13405282d30162) (w 0x4f410980d7012a 0x1360e5828702c2 0x12ec30a8b0119b5 0x3d4079804a80a7)))) (q (q (q (w 0x2c12d81768097 0x67c127809480e3 0xa1411f40c981ae 0x5de02185db1a5e) (w 0x208433187c113e5 0x4ec51a85d1071e 0xfac0d081ab0742 0x32402682cd07e6)) (q (w 0x684625419f827a 0xe8418e89fb0a22 0x27343e0813b146a 0x203c4048813144a) (w 0x2940cf837f0d22 0x13406b82cd02ee 0x67e0b0813d0192 0x2dcc65685550589))) (q (q (w 0x27343e085110012 0xebc3008b47144a 0x2024409831d075a 0x1a446388299101e) (w 0x354084837f07ca 0xb340bb80a50816 0x32402680d7012a 0x4ec0cf8161027a)) (q (w 0x41409a82a4833f 0xe8451a82971036 0x3b42cb81a107da 0x7e414140ed884a) (w 0xadc155800918de 0x3cc1128221020a 0xe3440e829701ea 0x28d4032809d0716))))) (q (q (q (q (w 0x4241f683a118e2 0x3b4203840b01aa 0xb4c0b0813b033e 0xb340bb80a501ae) (w 0x324026813d012a 0x137404285ac80cb 0x25543368b47044a 0x414004813500e6)) (q (w 0x1940d081ad0922 0x294203840b01aa 0x25416982cd02ee 0x4f4064804d01ae) (w 0x1442032c13b02c2 0x88c18e829d0836 0x32545dd8a350052 0x28944f489cd0cc2))) (q (q (w 0x1943de87bb0f72 0x29420580d50276 0x35c04a82cd02ee 0x58409e80c9009a) (w 0x152c09a82ae80cb 0xb4c03280af0072 0x32402680d7012a 0x273451a816080cb)) (q (w 0x1a3c1578809015e 0x21606b809505a6 0x31c45a382fd0b61 0x152c057816100e6) (w 0x35c1d0813b010a 0x24032809501aa 0x17446974085826a 0x27ec0a0812500d6)))) (q (q (q (w 0x32402682cd010a 0x4ec6384085827a 0x6b43fd829906fe 0xe4300810502c2) (w 0x13416680d7010a 0x28d2042c13d0192 0x6b414c82970112 0xa7204ec601020a)) (q (w 0xec1d683af091e 0x75c11f8c71056a 0x13742d881d105fa 0x19b45a38b3909b6) (w 0x2409a80730077 0x195c0b0813b013a 0xb4c06a80850d7a 0x5dc05280d7012a))) (q (q (w 0x4f4064804d059a 0x174401d408580ca 0xb4c06a813b00e6 0xebc162403b814a) (w 0x1f245dd86a1075a 0x1f0440883f9192a 0x1f343e58b47139a 0x35c0048a9b0f8a)) (w 0x19404a80d50212 0x140204ec0c902c2 0x1d0c10c81470e02 0x76c55f0aca)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1677910021),(1,93090092267656369448181784),(2,14295916634),(4,1053942380443287609),(5,13825851550),(6,140200014921897),(7,579412157863798495400436187163),(8,9408924974860010332318),(9,54709723211336026663592027),(10,201765618565150),(11,855787295844090015),(12,140203437547703),(16,1720444882751307807),(17,208913316675613),(18,10403119255),(19,129758144192687),(20,210015244501039),(21,1017924028449775785),(22,990907380299677786),(23,1324083581899038754),(24,905323592807555193),(25,190232625348682),(26,100616186880151),(27,130306423562409),(28,17114734827),(29,2687512051562920788290032788845126011840815157),(31,145140366901257),(32,17047617662),(34,11275534473),(35,13423018121),(36,13423149193),(37,36270652577782188994740247),(38,8855504608559910559801),(39,9482671392916189290632),(40,34155142983842989261160452),(41,69826572312649),(42,8892402629444485013660),(43,139650057699387),(44,1842014031989407748),(45,69128232730447116660741373173202116612),(46,11476992165),(47,1071984269831266504),(48,117111680049321),(49,129206106529950),(50,8744576445034609025081),(51,972894630923640994),(52,3615985226843515404313),(54,13691617436),(55,140200014946470),(56,1058459175687053470),(57,15495837037896262918148),(59,14020097505402697400324),(60,11437233557519181594646),(61,222656339492894),(62,1085498914118213801),(63,14647012061241271402500),(64,571989591960395801),(65,117110136389781),(66,8744734072125105569849),(67,959378882964111529),(68,3137627),(71,131957033337000),(72,10201530392),(73,1720475121737383995),(74,12080578612),(75,1044938479925371049),(76,8892348567556990582937),(77,17114734779),(78,76775534356162271364710457),(79,1736824),(80,124808865480885),(81,14564262040),(82,13422755912),(83,188022595706905),(84,17249059056),(86,124806852157593),(87,2089050),(88,16107110512),(89,12214796342),(90,15704457322),(91,110513066680473),(92,131954818089051),(93,14161297559),(94,824258248953553017),(95,14228611241),(96,7748434240762461470868),(98,12987967045852671287362),(100,100067638968377),(102,14564360344),(103,8855337975921641390174),(104,581898316321025566623774482522),(105,99516675203221),(106,983045),(107,100067638190134),(108,1499315),(113,132506923114622),(114,11275272232),(115,1085480773384216729),(117,117110606307481),(118,628938829810446151271528259679),(119,227057674887247),(123,8892389106551914668201),(124,8560293671678881505416),(125,66527634874418),(126,959377233830813849),(127,14564360392),(128,12282257560),(129,132507191148643),(130,132507057873052),(131,8523726939),(133,98967321255976),(134,1720444882952380439),(136,69825095778326),(137,8892402629995314872489),(138,102266796179507),(139,14094852773211753881655),(140,124258304319657),(142,1603410122418602020),(143,1071986469458370723),(144,100616522104872),(145,1144016572014461048),(147,72544293992017967483003033),(150,972864941089562760),(152,8117526774614976921781),(153,837768494790934548),(154,15704457315),(155,140754603040888),(156,8117526769117149986964),(157,983135),(158,100067639099449),(159,572008833682432053),(161,102814874558554),(162,999914579554418778),(163,999920077649821786),(164,102815008776282),(165,102815210102874),(166,819750800968704165),(167,140203572158666),(168,12550856873),(169,314473344153917471515975286788),(170,3394471156330082484244),(171,12550840468),(172,1585329197550215197),(173,927845989125341337),(175,66524413362221),(176,1144014372990861369),(177,8120803384),(178,124808865423509),(180,127555631202467),(181,837769597523804217),(182,1603421121025130532),(183,116560447832121),(185,900819993112412217),(186,1878103309395894325),(187,72846525293794839064027289),(188,129208186953897),(189,959367338091905177),(190,9371765736944067092537),(192,14094681636423095124008),(193,132506319446217),(194,115463853326510728799469599),(196,9408924947918552891545),(197,1085486271345270920),(198,7600905335715743006872),(199,14966964375),(200,66525017341988),(201,100616455340185),(204,126951304944017213338402840),(205,140203840307320),(206,3813849399189955302918489737465435562749214724),(209,959377232891191449),(210,1482931),(211,229252805451826),(212,100617260753065),(215,22971509232241996432949276),(216,17046683768),(217,1736796),(218,132503433543849),(219,1058458074095050908),(220,38386272807148185377529860),(221,209464146173993),(222,15772303541),(223,7139640937394094136287778991964164),(225,1085495066834026654),(226,14020097496057117106180),(227,4686017992404444184580),(228,8670861527986969297054),(230,14500744152543062622226),(231,1080992561953177711),(233,188022797148227),(236,38387563989156953713926185),(240,115463853326546462927396911),(241,1153061704151851161),(243,12483231802),(244,14161297498),(245,94569275629730),(246,114852638836342879890423812),(247,129206375243866),(248,58492968631378260595836454995511967768),(251,113813212455002),(253,1369121227842879528),(254,1324087980348203042),(255,104465887019171),(256,1022438076189417620),(258,131953275003048),(261,207266465407000),(263,129206509461594),(264,116012101099610),(266,945900135958416569349100191790),(267,11437553315291949621286),(268,121510330343514),(270,12550856854),(272,1747438439814627332),(273,1769956437951479812),(274,1783467236833591300),(275,752757008528485587979675664392),(276,1153054011731837097),(277,121510330736730),(278,89071113429082),(279,129206710657207),(280,999920077649428570),(281,115461787800152708001693806),(282,855783446815178909),(283,2089081),(284,17114234932),(285,8117513259417108389978),(286,684613117883621417),(289,1548409),(290,14353287334229856206878),(291,999920077648904267),(292,9408893385879266435123),(293,104466155479083),(294,13909417050858192330756),(296,1823999633479925764),(297,16107044959),(298,14094960859604220461087),(300,31243054225079067477996173802407370302778331332612),(305,14352138889383889002526),(306,104465886945430),(309,3113181),(310,954879131627323544),(311,927844889882149018),(312,208931100713005),(314,92367097372725),(315,8855256909476933795897),(316,8117513259417175564378),(317,1071985919098699949),(319,25501851693),(320,72544330885527005354639528),(321,213860246470686),(324,217708537167902),(325,100067035119783),(326,216060678782980),(327,13825990843),(328,115463336817676664395079716),(329,8781713157805590569050),(330,8892393606853007057054),(332,61661710774905801093406775),(334,215509513912350),(335,102816485286051),(336,105013494931526),(337,1751936541212688388),(338,229254751526965),(339,1540300897656430617),(340,126034132580954051344482308),(341,1787965338231652356),(342,9372026941324072460361),(343,53882244522034),(344,4868360205003859852180352420732978),(346,1769950939722170372),(347,22971214034791723016847364),(349,1369155862660497452),(350,132506923385002),(351,2877899259225504448536),(352,130303403532450),(354,63477776521369959585503913998972813316),(357,314460346836157933512206548996),(360,1765480878152605755),(366,13135477930454304612387),(369,235231579674516340720154148868),(376,14295916706),(377,1532083),(379,188022797180995),(384,8120918072),(385,104465887043753),(388,140200014946454),(389,130857454583847),(391,188185928803782732706757197828),(399,8376949636931952454022231090675742),(403,1751970081485447198),(405,1720444884228071486),(411,213861655527428),(426,14130701415250976718907),(427,115457101750653244953444382),(429,1630372891680661578),(430,479136183723361989740284750751041939775492),(431,126034132580960648414199845),(432,22971841336692315527544836),(435,8117526769666905809044),(441,11990861072357764194370),(446,124259780575383),(455,16175194270),(457,11363739314099469885459),(460,132506923229353),(465,9371806279240076607639),(468,1720444884227678255),(483,213860581916676),(485,918833841128571028),(486,1896048432230342697),(487,3440732),(490,105011884269662),(502,1085497815076405408),(504,127555094257800),(506,9371999915327724838936),(518,1459208065542299714),(520,3088475),(521,113261980065961),(531,11437247068867953737750),(533,14611541751260917645342),(535,1085496718383489200),(540,1144046808785559678),(542,124259109609634),(543,32989107363876),(544,12214591542),(545,959382731254735001),(546,3062501813999003467780),(549,129206509453482),(550,14353107174850725847044),(561,1603443098640515111),(562,959370087005331609),(567,60149798139271728759430875815153467396),(570,9371765728147974070329),(576,9445818464106941358256),(586,1463711663290286084),(589,140203504746662),(592,1144035265188413535),(593,132502493905060),(607,193520355352649),(611,104466155479210),(616,114912791199944),(627,991323),(629,4464593996081776746537),(630,113261980065942),(631,11437553315291949621273),(635,62128581632075),(637,209465488818267),(638,14462819373070820950046),(653,88518806978640),(664,1058449279075770522),(667,959370086870974617),(676,92367433187368),(678,959382181633237160),(688,129206710624437),(699,99517077930135),(701,1720563082667376671),(706,1062978719843999914),(711,3219781),(730,132507192090782),(748,1540300897052647497),(759,1085468127658393769),(765,122608902586519),(770,16108069098),(771,69826572566576),(772,16040845470),(787,12080373812),(791,544997683627630624),(798,15234949269),(814,9408924945719529644184),(816,227057674412063),(822,231453774987314),(842,6107357209),(854,13825990839),(858,100616522375319),(865,1085467027341361315),(872,1085471976418779296),(874,1540282755714572313),(877,227055728476210),(878,25501851677),(879,3252489),(880,1004406083547447455),(885,140754603040951),(891,11437233557518980358191),(895,66524413362229),(896,13624737989),(898,227057674444855),(899,119998506065966369440251928),(900,8117540287063797620936),(902,8892402629995113406633),(910,2916357),(911,115463336817676664797782057),(913,102266125508775),(917,3383643),(919,12550856870),(920,3186983),(922,3252519),(935,453139856041862882764267921428),(936,3252549),(937,3449141),(942,10872873109),(945,3113051),(951,229254751731762),(952,15168323765),(969,178125917454405),(971,190221686366234),(982,918838790138970266),(992,3514721),(996,3113037),(999,3383659),(1000,3416427),(1001,111232391533889592634998824),(1022,12080996517),(1027,4169387549606235471904),(1042,210015244394575),(1061,66527030820914),(1073,210015244632155),(1082,8855509141299683492042),(1083,11437355163505415086118),(1107,945879890103870767649855569975),(1194,7181082669),(1198,1720444884026351671),(1199,104466155479194),(1202,3137657),(1204,3383607),(1205,3088695),(1217,11437260579666835947545),(1222,116560313516069),(1225,27984879669),(1233,199018987479082),(1236,15906439365),(1238,572019282264277054),(1248,16107839691),(1254,3383679),(1255,4686017981958144327735),(1256,210015244214327),(1257,572023680512278584),(1259,1720507014756073599),(1262,104465887043734),(1263,210015244476478),(1264,140200283381914),(1268,3416445),(1272,3481897),(1282,1058450378654703779),(1285,855787295844245658),(1286,210015244378174),(1290,3449209),(1291,3514649),(1292,4464440851152175808532),(1294,3416421),(1296,3383639),(1297,3416373),(1298,3449175),(1299,1720568580225490976),(1304,69827109437502),(1306,25636626494),(1311,69826371092542),(1312,954863184681312297),(1314,69827109306430),(1316,3407993),(1318,8121049156),(1320,53882244448306),(1327,824258248819630228),(1328,1044935730676441224),(1335,3121273),(1348,113813078073507),(1349,1144016572014460980),(1350,3113149),(1352,195719647043657),(1354,89071113412759),(1357,23891632196),(1360,103366375415956),(1366,202317723713609),(1367,103366375415972),(1368,25636626542),(1369,210015244656747),(1372,53881573097508),(1373,25703497764),(1375,23891632164),(1381,1071985916682657955),(1382,1720444884228071518),(1384,1585329197416144969),(1385,1540282755110592537),(1386,1873567271356948535),(1388,71939757254703061325463722),(1391,130857723322570),(1392,3449143),(1394,1585329197550370889),(1396,544997683627786313),(1398,69827109437534),(1402,855787295844262058),(1403,3121505),(1404,8120926264),(1405,69826371108956),(1414,124258908299445),(1420,3481969),(1422,572019282264440905),(1423,1071984269830987939),(1428,837767947586076827),(1430,1153024870512328767),(1441,3449113),(1443,3449189),(1452,71335294344902343740719266),(1467,100617260621977),(1468,71333560148283137287602345),(1471,4685981961958627696695),(1472,210015244214303),(1473,210015244181535),(1474,104465887019177),(1475,1603459593328459812),(1481,69826572566601),(1485,99517077889177),(1486,10805797016),(1494,188022797328454),(1498,130857655910566),(1501,25501802525),(1503,8120664120),(1505,1144028117624897718),(1512,1720444882952609847),(1514,1603421121025130564),(1516,115461271264297046370148446),(1524,122606352302232),(1528,819747501359702073),(1529,1540282754305286169),(1538,11437553315291949621270),(1539,195720250826793),(1550,13624737991),(1558,732949361370965355011336642568),(1561,14093884491596361588791),(1564,195717633581097),(1574,1720568580225597519),(1579,9372026982009962094644),(1580,8120655925),(1582,25501851701),(1588,153941828894725),(1592,69825297104956),(1594,13691756725),(1597,11437233557518980341782),(1600,544980639586648086),(1601,1657386790178627625),(1602,129206710624419),(1610,25501802541),(1613,1896048432230342692),(1620,15906717853),(1621,959370086871089305),(1626,132505044328614),(1631,544989434740121641),(1632,544994382542446633),(1633,228706942304318),(1638,115463853326510728799469615),(1639,13691756731),(1640,71637525696216612669448346),(1641,991292),(1642,1071961176664260777),(1644,1711563576638349353),(1645,210015244656719),(1646,855787295105867929),(1652,12684566584),(1654,100617260703894),(1659,1630372891680661546),(1663,22951976982),(1666,107605761446326966176481300),(1668,6936791017816621072532),(1669,25502113869),(1670,66527030706212),(1674,140203772854423),(1677,14027391175),(1680,1711570176124502061),(1681,1720444884227645487),(1682,1540282755110658079),(1684,837759151493054619),(1686,3416155),(1690,94569275646117),(1692,104465887043750),(1705,103366643867802),(1707,1085476372988846238),(1709,1148518521434792089),(1716,132502493905032),(1718,927844338582708382),(1719,12215083159),(1725,1603398026851606581),(1726,115465550999020521906536510),(1728,103371791337882714293026871),(1738,115461271030077425455972411),(1745,918833841732616340),(1750,15705210979),(1768,112162736890010),(1784,56217854791930927072509980),(1785,104465887019183),(1786,824258248886730900),(1787,810731503931039785),(1788,9371630605861944369161),(1793,25569353796),(1796,116011228913830),(1799,69827109437496),(1803,117110539198617),(1805,846776246755106969),(1806,100616186830999),(1812,8633760840166997958697),(1814,229260322553963),(1820,14094370921041806483550),(1823,2974053),(1846,140203706269879),(1849,195719647174733),(1863,767599597861852779397077336086),(1875,16108069021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2474167 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79c696821901a1 0x1a8c1bf83851036 0x37414c80ed18e2 0x2743008105035a) (w 0x254166817701ae 0x3240268161010a 0x1d8a042c16f027a 0x2bc01c80091c06)) (q (w 0x3240268065010a 0x168413981ae80cb 0x13fa042c5ab0b66 0x27441b0409d81ba) (w 0x4140048abf04e6 0x140428405013a 0x1f242a3855502de 0x27a44e6868f0d22))) (q (q (w 0x1fe43fb820b143a 0x20f408482130cf2 0x8e448180c9009a 0x19409e80d7067a) (w 0x1b423b844e809b 0x17e42fb82571382 0x1963068c570b4a 0xcf411c89d11205)) (q (w 0xa52042c96501ae 0x2bb2045c0e70116 0x5bc0d1851700ca 0x23d411c89030c4e) (w 0xcf42eb8043010a 0x324026808b01ae 0x18dc1494065827a 0xf54481409d8b4a)))) (q (q (q (w 0x35c19e86270472 0x37428d83e881bb 0x134316865f096e 0xcf43138cd306fe) (w 0x4f42e882cd01ae 0x33543fe84a281bb 0x33741c7800b040e 0x32416680dd051e)) (q (w 0x23d4669837f027a 0x21606b833d010a 0xeb41d780ef057d 0x18bc52287f70aaa) (w 0x21413b867915d2 0x240c03281730c4e 0x42406b833d0472 0x348c15f40658192))) (q (q (w 0x2164e680ef0cc2 0xadc3a480750fa5 0x1f8464a84bf0446 0x15ac04288090f72) (w 0x56457b8bba80eb 0x6042a98806810b 0x1ec14e874d0446 0x3bc3308c951a46)) (q (w 0x1eec3dc89e9139a 0x21426280750b2e 0x35408482130ad6 0x1a7a03ac0b1014a) (w 0x1ee6918b8309fa 0x5a042c61709f9 0x7bc147800b199e 0x169408f85f7041e))))) (q (q (q (q (w 0x1d409e40dd804e 0x19406b80950192 0x1d6032819b02c2 0x1c2073c20f051d) (w 0x2d640168147032e 0x2a038c09d03de 0x1404e8231025a 0x79a076c5470a96)) (q (w 0x18344e680dd17a2 0x1a3c1588afb1012 0xfc42d280f901da 0x1340b785170bae) (w 0x10c06b809505a6 0x194064813d00ea 0x3b4032813a81db 0x2ac4154881a81db))) (q (q (w 0x35407681cf026a 0x108c06b809505a6 0x53a03ac06500ea 0xabc019813508a2) (w 0x202439580af0a96 0x254169804d0ec6 0x1d40d880af01ae 0x264c56a407580ca)) (q (w 0x3be2d38b1e81db 0x4207cc3b719b9 0xb3435e81e30ba2 0x152c5c181988023) (w 0x45a08fc81d0ae6 0x58408f8a250112 0x13406481090022 0x4609e807501ae)))) (q (q (q (w 0x40c044c1130bed 0x194026813d026a 0x4f4045859b00ea 0x40e03a804d0192) (w 0x4f4089c11315bd 0x6fa08bc075009a 0x20841c5838d0f82 0xc7407a8a3518e2)) (q (w 0xaac5c1842a81eb 0x16b415281d71036 0x102c07a85110836 0x289417b8b470076) (w 0x19b426e813b014a 0x12dc16980d500e6 0xb3404a85d10cbe 0x35c09e81170012))) (q (q (w 0x1d402680c90212 0x40c00880af02c2 0xdfc07c400980ca 0x27a4076869103ce) (w 0x35c1c7869f1036 0x1d416680950192 0x440578161027a 0x2430680650276)) (q (w 0x1d402680c90116 0x1540a54009827a 0x52450540118286 0x274013828f0016) (w 0x65c59440278722 0x7fa01dc02d028e 0x51a026c2f30766 0x4ec58e4055841e)))))) (q (q (q (q (q (w 0x61c6924065816a 0x1d6207836680e7 0xb2045c18f0461 0x26a409c40c983de) (w 0x3b606f807481af 0x3ea07aca890895 0x244c490894505b6 0x14384814681f3)) (q (w 0x29403280b081f7 0x440a485b480cb 0x40e0f7802d0023 0x2eb208bc1d71a19) (w 0x2bc090849b082e 0xb5c03f411f8276 0x486146884a80ff 0x46200ac0150c39))) (q (q (w 0x33341ab41258b4a 0x74682883c825b 0x16b200dc01f0036 0x80200ec59d03b6) (w 0x36408c8ced0c7a 0x27342b98bd8803f 0x51a09cc6790fee 0x273c453855f183a)) (q (w 0x3cc2818120827b 0x273c4ae8c05010a 0x1fdc4e68969030a 0x157c12341218cfa) (w 0x1520a0cacd06b6 0x6a40e486ad0bf6 0x51e1048ced170a 0x24c447c80bf1af5)))) (q (q (q (w 0x5866fb810a82b3 0x243c12989cf1239 0x5ce26e82b482df 0x15411881490015) (w 0x61e2a3823082ef 0x183c1d0824b1345 0x385c05f41978656 0x67e1a8832a8333)) (q (w 0x1742c280f50581 0x1ab40ad40f58b4a 0x33a07ac0f502b7 0x70416040cf84a6) (w 0x4ba0d1c5371956 0x246a097c1ad01b6 0x274a0d4c90d139e 0x65a0d7c56f0c32))) (q (q (w 0x6fe55d85ad1c7e 0x7064788cc11289 0x72616685d114c1 0x239c37f80bf122d) (w 0x23820e5cdad197e 0x45a0f0c1e10e3e 0x8843c282a3081a 0x136c26e811780b2)) (q (w 0x7be05f827483c7 0x3720fcc2d50491 0xb4c0fe41ff8c46 0x16bc08b8007034e) (w 0xfc10f8393066e 0x263414882270576 0x288c50e80bf11ce 0x1fdc4e687ff13e2))))) (q (q (q (q (w 0x1b7c1108993122e 0x88c3a482250e6a 0x2eec3e4884d192a 0x23e433e87f913d2) (w 0x19140e58039126e 0x245a003c8f90846 0xfe13a80bf18b2 0xb12003c00711f2)) (q (w 0x89c148803d04aa 0x27c405f88e7131a 0x1f043fb89cd0ffe 0x1d244c989171002) (w 0x21343e482230fb2 0x1fe44f48c951776 0xe449b88f90cf2 0x248c32281cb0bc2))) (q (q (w 0x245c0f788f9000e 0x23e433c87f91326 0x28140f44007813e 0x330a01ec3b3045e) (w 0x23740ba88d907ea 0x169c5c281930742 0x46406c8209024a 0x2413a834902a2)) (q (w 0x7845c1829c822f 0x56405f803d1212 0x245c66d822306fe 0x25a449b8c950d22) (w 0x27a44c989f1139a 0x1ffc3fb80af143a 0x154c2a585550ff2 0x24cc4268af90cf6)))) (q (q (q (w 0x23e401f88f9000e 0x39460380b4800f 0x33da01fc151007a 0x1f1405a82410f9e) (w 0xbb401f803d06ea 0x1a440f3837f0766 0x2094324403f98ba 0x326a092c29d010a)) (q (w 0x1b6a0acc38b03be 0x27a0c9c13503f2 0xa6c00a4007800e 0x277c431857b0bb2) (w 0x5651089cd09b2 0xddc00e801111f9 0x1d8c2aa837f06c2 0xbb41d98af90d22))) (q (q (w 0x237c02b8a8b0f92 0x27a450e88ff107a 0x23fc0da867b0ff2 0x78619388628397) (w 0x52a00ac9cd002a 0x354c0a088fd140a 0x1f442a38a8b0766 0x1a441bf87f7139a)) (q (w 0x2be433d87f913d2 0x240c0e58301000a 0x7143514141800e 0x23d41d4807719b6) (w 0x27340a0883d02a2 0x19ec3fc87f713d2 0x4b203bc9030396 0x9e2096c3a7030a))))))) (q (q (q (q (q (q (w 0x374082814319a2 0x23f41ab86230742 0xd84139801d0522 0x15c47a85531706) (w 0x1a442a3837f02ba 0x23cc481883d15f2 0x1fe44f48a1d00ee 0x1fdc4e687ff13e2)) (q (w 0x1447f88df0cf6 0x2e1a00ec0070602 0xd843a882731906 0x336c5c180570512) (w 0x1ffc58c8a1d0aa6 0x240c3fb89cd1a46 0x27a4348815d107a 0x2be446f867b0ff2))) (q (q (w 0x7603b88f3003a 0x85c66682dd005d 0xd8439982db074e 0x27343fc8a1d0446) (w 0xbe33d87f712d2 0x9e41d085f10f59 0x37403683570286 0x19a4311842f199a)) (q (w 0x2afc2d688f511fa 0xbc134827304fe 0x151c0ae85531706 0x27344b4868f0d22) (w 0x1fe43fb8a1d13d2 0x23fc479883d0cf6 0x84c1668007000a 0x240c18088ff0ba2)))) (q (q (q (w 0x2e1a06ec01d00ee 0xbc09282730b1e 0x28740e385531706 0x273469187ff1632) (w 0x27a4348815d0fee 0x37457c867b0ff2 0x1dc479801d0426 0x277a00ec83d1206)) (q (w 0x273426c801500e6 0x74c06240159442 0x11cc112856b0ea2 0xa6c187402f82ba) (w 0x28d4707857b04b2 0xbec333859f0f92 0xbc0c885ab03ae 0x28844b489cd143a))) (q (q (w 0x325440087c10fee 0x27a4348868f02ba 0x287400d867d0ff2 0xbe33e87f91446) (w 0x1ce17d83c70edd 0xf1c0ce857b061d 0x383c51a829b03ae 0x16b4226830480ef)) (q (w 0x15ac17b807f00ee 0x288c50e8221044a 0x1fdc5108969139a 0x1a44347815d192a) (w 0x1f2433e87f913d2 0x27a4511802f0036 0x7433e87f9143a 0x8640d680d08037))))) (q (q (q (q (w 0x7fc3008105199e 0x8943a88b86805f 0x27a464a8bbb19b2 0x77433d87f9143a) (w 0x6c430801d11e2 0x1a3c2a981e280ef 0x27a41c5838d0ede 0x1fe45df859d05a6)) (q (w 0x10e433e89451226 0x74211807701c6 0x1de00d88611292 0x1d34113802f1bf1) (w 0x7040ee8cd904a2 0x3254430894911e2 0x7cc0558078805f 0x7440eb84a30546))) (q (q (w 0x101c169876f0442 0x244c2ce8163157e 0x38c21c894517aa 0x32545dd8921005e) (w 0x27a44c989f112d2 0x1fe43ff87f7143a 0x218403b892d0cf2 0x1c180801b1292)) (q (w 0x153c57c401d803a 0x6c3228040805f 0x1af4114401b803a 0xc04057401d8c56) (w 0x16b200dc01b00ef 0x374203cc69104e6 0xc6c10a85470192 0x40a03fc7f7139a)))) (q (q (q (w 0x75c03940ab8456 0x333c179837680e7 0xb2055c0ab0022 0x1400880ab01ce) (w 0x15540658154818b 0x732064c38505aa 0x203c06381df168e 0x3243488133087e)) (q (w 0x32604a81e7070a 0x1cac18f817f0a51 0x1a842b782628197 0x3465c181ed0d3e) (w 0x2c6454d8aad06bd 0x206c40f8abb168e 0x31206ec955103a 0x1a3c062c7630a8e))) (q (q (w 0x15c0da80b281cf 0x40e0d88095027e 0x2ac2a584d90195 0x1a8c71c83a105e2) (w 0x17840738809139a 0x1340a540ab8c8a 0xdfc06880b31aa6 0x2eec11087630d22)) (q (w 0x2ac05a895501aa 0x1363e48095000e 0x206c5a38073157d 0x2eec110804d103a) (w 0x4d406a86910f92 0x1c05580b512aa 0x136c0b9404d812a 0xb4c5c186db053a)))))) (q (q (q (q (q (w 0x39430c81b50166 0x301c014869f03ae 0x20245a389cd157e 0x2d409a804d101e) (w 0x1c08181e70156 0x4ec0d8809501aa 0x1c1a039c01b009b 0x2d43068bb50192)) (q (w 0x336c104829d0512 0x2e041d48acd0d3e 0x4fc3d3881b0166 0x2540f381231326) (w 0x2ae058813b0362 0x88c03d803f0165 0x325406a87c91776 0xc8201fc0b10ec6))) (q (q (w 0x185c0428463075e 0x192c37b81fa810b 0x1432042c749010a 0x199c2d080530096) (w 0x7642d68b87034e 0xb4c04281dd1872 0x289458c803d0166 0x206c40f8b4715c2)) (q (w 0x1cc43c2803f103a 0x884111805906fe 0x1f245dd86910ec6 0xfe05880d5192a) (w 0xf34102837f07d5 0x54417680e515b2 0x136c528404b8b4a 0x1554001828d0556)))) (q (q (q (w 0x130c02880f101e6 0x6042318653064a 0x1cd4141874705a6 0xe66d8b830512) (w 0xa3402880c703e1 0x16b4182838d0cce 0x2e0c00181dd079a 0x12c05982d300f6)) (q (w 0x1a7c66d83a10c1a 0x27343e086a30052 0x2b8451281591632 0x20244098b470ea6) (w 0x35401f880f1022 0x2c4054813b0362 0x73c06e8ab28007 0x2ac00180b5026a))) (q (q (w 0x6c404a80730162 0x3645c240038036 0x4fc63880b30742 0x2eec111403f870a) (w 0xaba025cc950f92 0x254057854b03f2 0xc01c81350072 0x10c02740518036)) (q (w 0x98405380170122 0xac05980ef0786 0x39408f85d700c6 0x4dc31a85a5015e) (w 0x2e1c1c68494802f 0x119c00b81dd079a 0x114413d85ff10ea 0x4ec01980b915ca))))) (q (q (q (q (w 0x152c06a85a50c6a 0x20243958a25168e 0x203c0ac88130f82 0x14405880af0ec6) (w 0x5e00d80950006 0x202400b84d90325 0x25400180af0ec6 0xdcc3c940038036)) (q (w 0x2bd200bc46b07ee 0x441a402b8766 0x83c179826e8003 0x882021c011028a) (w 0x286446b404f9a16 0x5d45244051924e 0x8e1c4802280c7 0x28944e6810d0a21))) (q (q (w 0xa0c025880f1012 0x872025c7650ece 0x23d4039c72f0d6a 0x6d413a816100ae) (w 0x9d411c80030012 0x1ee0018009036a 0x6ec34b404d809a 0x152c05a81e7070a)) (q (w 0x13405780390032 0x6d4085807b012a 0x25200cc0030012 0x88a026cdf7047a) (w 0x1ee66d829d0f92 0x2162b581531229 0x212053c019019d 0x1fe40538993108a)))) (q (q (q (w 0xd2400c81170082 0x6c004827502a2 0x9d40a880630cf2 0xf2042c01b0012) (w 0x2a2c56c807f06da 0x7c06c85a500ae 0x143068c570742 0x1a8c01485470a2e)) (q (w 0x27341e788f91562 0x1043fb8a150416 0x189c00d80090032 0x7e33c8109010a) (w 0x23dc31781a10559 0x189c00c88ff003e 0xf545c2401f810a 0x189c00f816101b2))) (q (q (w 0x10400d8009010a 0x2400d401f8032 0x34541be8e6c807b 0x2e141328d5b0ce2) (w 0xefc00d82750412 0x15e01e801f0472 0x6c13a815100c5 0xf402b801f0472)) (q (w 0x2364153890e8037 0x861d58020803f 0x2407e80730245 0x1e00d80070006) (w 0xd345da84170095 0xc6c06a82130412 0x8745658e1c807b 0x185c01e81230766)))))))) (q (q (q (q (q (q (q (w 0x1940298b930c1a 0x2540848007014a 0x6405880030012 0x1e00d813b0362) (w 0x3940a8803f03cd 0x6c409d8007009a 0x6c0018009012a 0x30e427b8016800f)) (q (w 0x2c404a80e5180e 0x36400640178032 0x1f040198ad1002e 0x20244098b470e56) (w 0x2bc2a58763101e 0xc00480b1000e 0xbe4001c01b0032 0x260418df4800f))) (q (q (w 0xf3a006c003190a 0x157c02a40178a96 0x661d086ad0d46 0x6e340896b09dd) (w 0x243a01ec05111d5 0x13fa01fc841049a 0x57c165404b8106 0x1e41b0404d8d42)) (q (w 0x246a029c00700a3 0xa02ac0031c5a 0x297c6fa4057816e 0x18e037800301be) (w 0xc240748cff015d 0x2b404c40658006 0x632039c00305ca 0x2abc0c181eb04fa)))) (q (q (q (w 0xb940b480970142 0x33a400180730b9e 0x105c185887680ff 0x1a7c5698bf30c1a) (w 0x2484467856b120a 0x23744e888cc810b 0x43c61688e0812b 0x6a428882bb01ee)) (q (w 0x289c24e87330e92 0xa41ae82230c32 0x9fc04987c90dba 0x191421189130882) (w 0x1ffc4f887f913d2 0x288404280950f82 0x173c3fb89cd12d2 0x19f44008a1718d2))) (q (q (w 0xa6001807f0062 0xf1c33380790441 0x58c20b81f51902 0x188c07185c91d1e) (w 0x25a421381f3143a 0x1fe44f486dd0fee 0x126414e40998cfa 0xd4411185e70bd6)) (q (w 0x154c348859d02be 0x1b7404c868f128a 0x6c4c18c7b074a 0x25401480f105b6) (w 0x288450b8c69010a 0x27a43e889cd12d2 0x19f43fc87f71002 0xc2e7807f0062))))) (q (q (q (q (w 0x1fe04b80028053 0x62c27680250115 0x7a41bf807f008a 0x1a3c2a387630d22) (w 0x3342e782e502d2 0x27a403fc00300e6 0x2422045c67d0ff2 0x21404a89370036)) (q (w 0x1fdc4e689691442 0xa404580310cfa 0xa603b80030b9e 0x2160018ce901d5) (w 0x24cc49b824d122d 0x19ec426809d0117 0x275c02040958052 0x21433d87f7139a))) (q (q (w 0x56c04280950052 0x216001803105ca 0x1044006c0050019 0x2562d281190cf6) (w 0x37cc10680350015 0x27435684ed1a72 0x19f201ac00305ca 0x31a401a80290116)) (q (w 0x25433e8801142e 0x8ac0384097810a 0x1ae00285a500d6 0x9fc1d48b8100f5) (w 0x1fdc4e687f913d2 0x19ec4008a1718d2 0x2b4c333805280e3 0x233c2b589050f92)))) (q (q (q (w 0x2be4348815d00e2 0x2874020816f18d2 0x1fdc51087f913d2 0x1c633d8801142e) (w 0xc2d280050ee1 0x7a40f2826c8133 0x6c469409d8006 0x6e48b89371212)) (q (w 0x2960428099012e 0x29e46782a71209 0x31ec191827f05c5 0xb6c36a850f0aa2) (w 0x136457c802f01e2 0x218449088dd1226 0x28844b487f913d2 0x3012017c67b0fee))) (q (q (w 0x29c01f824d0002 0x25a4510802f003e 0x6014867b0fee 0x7e0528097010a) (w 0x103c264822b0911 0xb94209808703ee 0x21408080090006 0x21401480710006)) (q (w 0x19d467480a08013 0xc172810105e2 0xfc09c802e807f 0x7c04280290012) (w 0x24c40cf8cf68013 0xbe34889171266 0x2b34195835108dd 0x1fe43e889310c1e)))))) (q (q (q (q (q (w 0x57433e87f7139a 0x1544998937070e 0x285c634868f0d22 0x1fe44f482e51002) (w 0x7c00480850cfa 0x21400d80030052 0x285c634808b0012 0x214004867d1002)) (q (w 0x6f430240098052 0xc0048029000a 0xb9407a8310803f 0x83c276403f8006) (w 0x7a418c823b0eba 0xdfc01f81010582 0x1fe42a389e90d22 0x169408c867b15f2))) (q (q (w 0x6a02ac0030012 0xc00f80550062 0x6e00480290c0a 0x287438e80950115) (w 0x181400d867b0ff2 0x6a004c0290012 0xc00480310002 0x1584001400180ee)) (q (w 0x6e16d812c8013 0x188c2d280370111 0x6dc041401f8006 0x1740d28da301c2) (w 0xc2d2806b0bf2 0x8645cd80d68053 0x7c014810501c2 0x44a02ac0030c46)))) (q (q (q (w 0x7a409e40858c46 0x386c0f28909122e 0x19f43fb8969139a 0x22600185470002) (w 0x35a4391805f0579 0x180c3478089008e 0x1fe44f48085020a 0x38c2178c750cfa)) (q (w 0x16941cc85d1059a 0xc00080550c46 0x307414585ca8113 0x16942fb85f9006a) (w 0x22e00080890c46 0x342400c816707d9 0x4bc2a3810103d2 0x2bc07f89370d1e))) (q (q (w 0x31d430181050092 0x245a00cc0030c02 0x25a44e689090036 0x24dc33f86450fee) (w 0x27a44e6808b0032 0x22433f87f90fee 0x2bc2f0800100aa 0x1ae035806080ab)) (q (w 0x24c02040898006 0x1a44238815d1be2 0x8cc57c86491a42 0x27a404480290c1a) (w 0x27343ff8b190ff2 0x2bc02a867b0fee 0x243a014c007006a 0xb6c09040898036))))) (q (q (q (q (w 0x25a44e680891212 0x2134044c917126e 0x1fdc2f080350052 0xa605780550cf6) (w 0xb9418183bd028d 0x49c04e80890006 0x1c743fb85e1006e 0x151c348837f143a)) (q (w 0x1fe44f480290d1e 0xc05780550cf6 0x68c00480708117 0xa4348837f000a) (w 0x15433d87f913d2 0x26001808b015e 0xc6411d85ed00bd 0xb940b481e90582))) (q (q (w 0x2404480030b4a 0xdfc2a3808b011e 0xa438e86910d1e 0x1fe44f48a1d0bc2) (w 0x154000867b0fee 0x246a004c301015e 0x85c08e4029957e 0x25a40b680090052)) (q (w 0x19f43fc87f7143a 0x35a411f81f303a2 0x242e882cd0392 0x14a014c001008e) (w 0x57448d859d1ce6 0x11e38e868f0d22 0x249c46b874f11d5 0x30c55f800305ca)))) (q (q (q (w 0xc5578aa103a2 0x6e00d890c80a7 0x6bc11083270099 0x5742ce8e731702) (w 0x1fdc4e687f9143a 0x273400d83870cf6 0x287438e87f712d2 0x136004867b0ff2)) (q (w 0x1a441bf80eb0051 0xc33d87f913d2 0xc03e870c8053 0xc232805280ab) (w 0x13fc380803a80a7 0x1406f8b9b1956 0x13457c403b8006 0x11cc0ea8444809b))) (q (q (w 0x15245ea8abf09d6 0x14c02689451226 0x11c1bf815d070e 0x1c744f48bbf15f2) (w 0x2433f87f9143a 0x13632280290002 0x3e401081e10035 0xdfc1c380530442)) (q (w 0x25a438e80470d22 0x153c50e89e9139a 0x2be43fc87f70aa2 0x13432280090cf6) (w 0x91200dc0010052 0x6bc5c082210372 0x24dc498859d1ce6 0x287438e87f7139a))))))) (q (q (q (q (q (q (w 0x27a434883870712 0x11c57c867b0ff2 0x19ec3fc8a1d13d2 0x4c200dc01b0012) (w 0x1454d8021880a 0x249a014c0030a8e 0x14a026c941038e 0x2f641d082e5170a)) (q (w 0xdfc020856b146a 0x1fe450e8009177e 0x433d87f7139a 0xa000c0030036) (w 0xbc49b4053961a 0x27a43fb89cd0fa2 0x24000867b0ff2 0xdc00e40018036))) (q (q (w 0x1dc00040098006 0x6e2a680028003 0x6e00d810105e1 0x7611082cb0489) (w 0x154c1c38b81109a 0x1a3c34889371262 0xd0c469405f8dba 0xd2c46e40719212)) (q (w 0xdc02a407791e2 0x38a447540558006 0xb942088e2d001a 0x3600186790ff2) (w 0x8242098cb500a9 0x90c23240558006 0x402a800d0006 0xc17285ee80fb)))) (q (q (q (w 0x34e435a89dc8113 0xa045c0030742 0x3874095409381a6 0x9ac25040938126) (w 0x2ddc0498a891a52 0x3fc09782e502b6 0xc04480730092 0x1fe44f4808b148a)) (q (w 0x1fa024c07d0cf2 0x63c0c3407f94de 0x27742458c4d004a 0xc0f483a105a2) (w 0x17c00c8034804b 0x9fc1118025141a 0x1f0442686dd0f92 0x245c20889e9139a))) (q (q (w 0x19e43fc87f71002 0x224024810100fe 0x2a34232401980fa 0x1fe44f489370006) (w 0x22400c80770cf2 0x9fc02740198002 0x21340118923002a 0x19e43fc87f713d2)) (q (w 0x239a00ac645122e 0x80c36140238696 0x132c32f40258006 0x8ac02540358c5a) (w 0x103c32f860d020e 0x18400182f1099e 0x9416685d1006e 0x6403840498006))))) (q (q (q (q (w 0xc423a80490002 0x12e00180190002 0xc23f847d0261 0x6b45e18234809f) (w 0x37c02783cb09a2 0x3e2027c0030886 0x5c42a38219147e 0xf2c66e83a1032a)) (q (w 0xc0d580df18ea 0x8b427d869080bf 0x2a5465580c106fe 0x18600180df034a) (w 0x3e4526822b0041 0x110c02f8061128a 0x197c306838f0006 0x174401b801f009e))) (q (q (w 0x640258025059a 0x5e41d140218006 0x36c0d682350252 0xb342e88085020a) (w 0x2de4036404f8006 0x2f0c13386d1035a 0xb3432f84d1011a 0xf2a02fc00318ea)) (q (w 0x174402f8ca901a6 0x8407f804f004a 0x13e00180190096 0x2c1038d1b0385) (w 0x2a54094400b8ba2 0x2c0d5800301a6 0x12c012802101fe 0xb342e8865f006a)))) (q (q (q (w 0xf94189400b809e 0xb202fc0030252 0x17c6b780bb002a 0x120401281a501a6) (w 0x121c23d82cd0ba2 0x6407f89370016 0xc027804b0042 0xe841218cdc8017)) (q (w 0x2c306838f1462 0x2e1668021126e 0x1c400ac0670005 0x64025800b0146) (w 0xea005c001004a 0x1a3c2a3869106fe 0x19e43fc841113d2 0x1fdc38289088043))) (q (q (w 0x8433c802d82fa 0x45f8803102d6 0x2e001800b0032 0xc00580bd0081) (w 0x15bc00e804c8033 0x1c7436e827f1702 0x1043e4804717b2 0xdc035401d8016)) (q (w 0x15ac02040218006 0x27340108bd90016 0x10433c87f70822 0xc403880190016) (w 0x8600180190002 0x10448b89d11211 0x2c33c87f7139a 0xdc208806a8077)))))) (q (q (q (q (q (w 0x27a44e6801d0076 0x19e43fc87f7143a 0xc00c82130042 0x3a41d081108033) (w 0xccc197822b0082 0x31d41cd8d3500ea 0xc407581a502f6 0x37d200ec00301be)) (q (w 0x8600182e502d2 0x1ea01dc2531b29 0xec38e83a904fe 0x840b586dd1702) (w 0x2874020808f01be 0x1fdc4e687f913d2 0x64000801d0cf2 0x2fc200ec0030016))) (q (q (w 0x64000801d001a 0x334c1bf803e801b 0x1f444f48041005e 0xb43fb89cd0ff2) (w 0x2c48b80190cf2 0x234a005c001001a 0x4005801d8046 0x239a000c019001a)) (q (w 0x8dc000400b9482 0x3603180028003 0x7a4522855f0085 0x257c29889370742) (w 0xc00083910022 0xc0cc80008023 0xc03980308033 0x1e454883608043)))) (q (q (q (w 0x248c0ae89310b3a 0x1c34786910e3a 0x8c00b80108047 0x27a450e8001069e) (w 0x8433c87f9142a 0x400c81891c2e 0x81401540178006 0xc1c883b307d6)) (q (w 0x15541b08cd28043 0x6cc4998c8302c6 0x2134473800b1246 0x1ffc58c8001069e) (w 0x8401880070cf2 0x640008e170152 0x4a005c003002e 0xc641f480db0356))) (q (q (w 0xee4263805d040a 0xc1c880af13c2 0x5c00c800b0027 0x39cc028400b8002) (w 0x574000834f0e3a 0x5e003859d0d1e 0x1fe450e89e91262 0x861cd80028033)) (q (w 0xa011c3910005 0x257c001402d862e 0xc606f8002805f 0xa01dc3090005) (w 0x385c001403f9bea 0x11e09880028087 0xa025c5770005 0x1c1b0404d9c5a))))) (q (q (q (q (w 0x13e0438002800f 0xa01bc0370005 0x5ec00140518cba 0x186041800280bf) (w 0xa031c4650005 0x3ac0014067955e 0x1b6037800280d7 0xa037c4c70005)) (q (w 0xa7c001407182ca 0x1d669c800280e7 0xa03bc1570005 0x10f4001407981ee) (w 0x9e013800280f7 0xa03ec0ed0005 0x6fc001407f832e 0xbcc00286748007))) (q (q (w 0x2165ce86d08107 0x186039806100ed 0x97403740738002 0x2fc0004087876a) (w 0xac02e80668113 0x1e400f402b8046 0x27a40628af8803f 0xac5f8867b0ff2)) (q (w 0x7e000800b003e 0xd4147808506ed 0x174402782cd006e 0x4011800b05e6) (w 0x32d46b6814a806b 0x3c401e40378292 0xa400588d7121a 0xa2c01680c3006e)))) (q (q (q (w 0xbcc017806f00ba 0x27a43478a1d0046 0xd401586790ff2 0x13cc01640298002) (w 0x133420f814d0892 0xbe2e78cb50316 0x3ec202855f1af9 0xed401780a3008e)) (q (w 0xac01483a1051e 0x401182f3000a 0x1fdc4e68a1d008a 0x1fe44f4868f0a8e) (w 0x7c01a800b0cf2 0x19e43fc89e90ec6 0x142738010800b 0x334c00c86788023))) (q (q (w 0x20a002c0050022 0x6600080118b4a 0x2fa452282811659 0x3a9c2af86e10c12) (w 0xbcc043802702ee 0x7e2d280010016 0x9e0058bf10601 0x1694005810100f5)) (q (w 0x6600c8073004e 0x3602013c02b0001 0x154c2b5800704e2 0x2c000834f121a) (w 0x287457c801702ba 0x1fdc51087f913d2 0x287438e8bbf0cf6 0x2fc4020867b0ff2))))))))) (q (q (q (q (q (w 0x140058073004e 0x13440d40078032 0x660038088802f 0x2814108844b051d) (w 0x8c0f4825f0a62 0x24dc054801e804f 0x8c3478547004e 0x19e43fc89e9000a)) (q (w 0x7e0008019000e 0x1c00f801d0601 0x24ca005c0190016 0x1449b893100fe) (w 0x1fdc4e687f90fa2 0x400580070cf2 0x30c0164001846e 0x1e00080d4800b))) (q (q (w 0xca005c001013d 0x76c0ea8797001e 0x4543368ab90f66 0x4057854b09b2) (w 0x6c420b82a0801f 0x346ab80750666 0xfc5bb80211a6a 0x364031805f00aa)) (q (w 0x1aa006c0010062 0xe9c09d8c7106fe 0x2cc02181e70362 0x39200cc001001a) (w 0xe40048135001e 0x4021800d0032 0x12405180148013 0x2400081b1004a)))) (q (q (q (w 0x34004801a801b 0x3c04080b2801f 0x79c0d880090122 0x36000800d01ca) (w 0x34041807100ed 0x2cc00480910d2a 0x12006c001001e 0x2d0c55f811b03a2)) (q (w 0x8340254005968e 0x24028803b00da 0x4ec034400f801a 0x45400080b30122) (w 0xe409a800f0136 0x40068009015e 0x2c2004c001013e 0x242006c0090002))) (q (q (w 0x452007c0570d2a 0x1a5415780910026 0x2405980af0a96 0x2bc05c800f0002) (w 0x3e00480010166 0x34b4404861500b5 0x15cc3b1854b020e 0x6c4006800709b2)) (q (w 0x404c81e70002 0x44009c001013e 0x38e403d400b8016 0x40d885650b4a) (w 0x4c696881b013e 0x3822005c00b0002 0x1bac03d86a9041a 0x18d42d280531cda))))) (q (q (q (q (w 0x21d4243807c8023 0x1a542288091029e 0x169400880b30066 0x1d8c404872b0c6a) (w 0x4004800b015e 0x2a008c001013e 0x4400480010336 0x2c00080b48017)) (q (w 0x6c400b8ab28023 0x4006801101b2 0x11642468b7e8027 0x9fc1c480590f3e) (w 0x27a4201846d0d22 0x206c1aa8a3f135a 0x6c40e78c33074e 0x2409a80130166))) (q (q (w 0x1c00680010022 0x86c00240078016 0x73c5598607103a 0x400680110122) (w 0xcfc00180090016 0x24403080f101ca 0x4c05981b10086 0x79c01182f3026a)) (q (w 0x40058011000e 0x41c000809f001a 0x400481b1039e 0x1d8c05780038016) (w 0x3c0328002800b 0x40018a25026a 0x2880f0016 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h42 h43 h44 h48 h50 h52 h54 h58 h59 h61 h62 h64 h92 h96 h97 h107 h112 h114 h115 h122 h123 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474167 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,Z926,(R u1 Z1656 1),Z2782⟩,⟨⟨(R u71 Z303 71),(R Z3957 u42 42),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1099 70),(R u70 Z1947 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z522 u107 107),Z4060,(R Z522 u107 107),(R Z522 u107 107)⟩,(R Z1291 u58 58),(R Z2169 u122 122),Z3413⟩,⟨(R u7 Z701 7),Z1486,(R (R Z2429 u107 107) u112 112),Z3633⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3885,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z974 u52 52),(R (R Z1794 u97 97) u107 107),(R Z2832 u51 51)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3983,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1144 71),(R u71 Z1988 71),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z557,Z4089,Z557,Z557⟩,(R Z1344 u59 59),(R (R Z2272 u107 107) u112 112),Z3467⟩,⟨Z739,Z1534,(R u57 (R u50 Z2497 50) 57),Z3689⟩⟩,⟨⟨⟨Z164,Z3909,Z164,Z164⟩,Z1004,Z1837,(R u115 Z2850 115)⟩,⟨⟨Z417,Z4009,Z417,Z417⟩,(R u96 Z1194 96),Z2023,(R (R Z3311 u112 112) u126 126)⟩,⟨⟨Z610,Z4158,Z610,Z610⟩,Z1384,(R Z2326 u125 125),Z3517⟩,⟨(R u65 Z826 65),(R u96 Z1569 96),(R (R u115 Z2641 115) u123 123),Z3762⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3937,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1051 u69 69),Z1892,Z2909⟩,⟨⟨Z466,Z4033,Z466,Z466⟩,(R u57 Z1234 57),(R u121 Z2096 121),Z3372⟩,⟨(R u70 Z664 70),(R Z1452 u61 61),(R u48 (R u43 Z2383 43) 48),Z3578⟩,⟨Z866,(R u96 Z1627 96),Z2700,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3873,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u115 Z933 115),(R u50 Z1699 50),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u71 Z311 71),Z3969,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,Z1952,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z527,(R Z4066 u42 42),Z527,Z527⟩,(R Z1295 u58 58),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3424⟩,⟨Z709,(R u62 Z1491 62),(R u48 Z2437 48),Z3644⟩⟩,⟨⟨⟨Z88,Z3897,Z88,Z88⟩,Z978,(R (R Z1820 u44 44) u52 52),Z2836⟩,⟨⟨(R u1 Z379 1),Z3987,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1152 71),(R u71 Z1997 71),Z3247⟩,⟨⟨(R Z576 u92 92),Z4109,(R Z576 u92 92),(R Z576 u92 92)⟩,(R Z1348 u59 59),(R Z2299 u61 61),Z3473⟩,⟨(R u96 Z768 96),Z1549,(R u121 Z2532 121),Z3719⟩⟩,⟨⟨⟨Z190,Z3915,Z190,Z190⟩,Z1022,Z1848,(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨⟨Z427,Z4015,Z427,Z427⟩,Z1202,Z2038,Z3320⟩,⟨⟨Z622,Z4164,Z622,Z622⟩,Z1391,(R u48 Z2331 48),Z3546⟩,⟨(R u65 Z834 65),Z1573,(R (R u115 Z2645 115) u123 123),Z3778⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3942,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1057,(R u6 Z1909 6),(R u57 Z2927 57)⟩,⟨⟨Z474,Z4039,Z474,Z474⟩,(R u121 Z1251 121),Z2144,Z3378⟩,⟨(R u70 Z673 70),Z1459,(R u48 (R u43 Z2387 43) 48),Z3589⟩,⟨Z882,(R u96 (R Z1634 u92 92) 96),(R (R Z2724 u54 54) u61 61),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,Z945,(R (R Z1742 u97 97) u114 114),Z2809⟩,⟨⟨Z315,Z3973,Z315,Z315⟩,(R u7 Z1118 7),(R u7 Z1967 7),(R (R u62 (R (R (R Z3180 u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z533,Z4074,Z533,Z533⟩,(R (R Z1317 u92 92) u122 122),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3433⟩,⟨(R u71 Z721 71),(R u96 Z1508 96),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3901,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z989,Z1827,Z2840⟩,⟨⟨(R u65 Z399 65),(R Z3993 u42 42),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1158,(R u71 Z2003 71),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z580,(R Z4118 u42 42),Z580,Z580⟩,(R (R Z1371 u92 92) u123 123),Z2306,Z3498⟩,⟨Z792,(R Z1555 u32 32),(R (R (R u50 Z2566 50) u54 54) u58 58),Z3735⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3921,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1034,Z1852,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z448,Z4020,Z448,Z448⟩,Z1216,(R Z2059 u112 112),Z3328⟩,⟨Z633,Z1430,(R u62 Z2339 62),Z3564⟩,⟨Z845,Z1579,(R u115 Z2680 115),Z3803⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3946,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1071 6),(R u6 Z1920 6),(R u121 Z2943 121)⟩,⟨⟨(R u43 Z484 43),Z4047,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u121 Z1258 121),Z2156,Z3385⟩,⟨Z682,Z1468,(R u48 Z2392 48),Z3598⟩,⟨(R Z897 u114 114),(R u96 (R Z1638 u92 92) 96),Z2736,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3881,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z962,(R u43 Z1748 43),Z2820⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3979,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1129 7),(R u7 Z1974 7),(R (R u62 (R (R Z3184 u54 54) u58 58) 62) u64 64)⟩,⟨⟨(R Z550 u44 44),Z4081,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1321 u92 92) u122 122),Z2265,Z3439⟩,⟨(R u71 Z729 71),Z1513,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3905,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1000,Z1832,(R u115 Z2845 115)⟩,⟨⟨(R u65 Z408 65),Z4005,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1184 u32 32),(R u48 Z2016 48),Z3295⟩,⟨⟨Z599,Z4135,Z599,Z599⟩,Z1377,Z2317,Z3509⟩,⟨(R u1 Z804 1),(R u96 Z1564 96),(R u115 Z2627 115),Z3758⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3931,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1041,(R Z1874 u5 5),Z2900⟩,⟨⟨Z457,Z4028,Z457,Z457⟩,(R u57 Z1226 57),(R u57 (R u43 Z2076 43) 57),Z3337⟩,⟨(R u6 Z648 6),Z1440,Z2362,Z3572⟩,⟨Z856,(R u96 Z1617 96),Z2691,Z3820⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3951,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1091 70),(R u70 Z1940 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z501,(R Z4052 u42 42),Z501,Z501⟩,Z1269,Z2165,Z3401⟩,⟨(R u7 Z694 7),(R Z1478 u125 125),(R u43 Z2399 43),Z3611⟩,⟨Z909,(R u1 Z1649 1),(R Z2748 u125 125),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u115 Z928 115),(R u1 Z1658 1),Z2783⟩,⟨⟨(R u71 Z308 71),(R Z3958 u42 42),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1100 70),(R u70 Z1949 70),Z3095⟩,⟨⟨(R Z524 u107 107),Z4062,(R Z524 u107 107),(R Z524 u107 107)⟩,(R Z1292 u58 58),(R u43 Z2183 43),Z3415⟩,⟨(R u7 Z703 7),Z1487,(R (R Z2430 u107 107) u112 112),Z3635⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3886,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z975 u52 52),Z1799,(R u115 Z2833 115)⟩,⟨⟨Z368,Z3984,Z368,Z368⟩,(R u71 Z1146 71),(R u71 Z1991 71),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z560,(R Z4102 u42 42),Z560,Z560⟩,(R Z1345 u59 59),(R (R Z2274 u107 107) u112 112),Z3469⟩,⟨(R u48 Z746 48),Z1545,(R u57 Z2505 57),Z3696⟩⟩,⟨⟨⟨Z187,Z3910,Z187,Z187⟩,Z1013,Z1839,Z2856⟩,⟨⟨Z421,Z4010,Z421,Z421⟩,Z1196,(R u48 Z2025 48),Z3317⟩,⟨⟨Z616,Z4159,Z616,Z616⟩,Z1385,(R Z2327 u125 125),Z3519⟩,⟨(R u65 Z828 65),(R u96 Z1570 96),(R (R u115 Z2642 115) u123 123),Z3763⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3938,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1053 u69 69),(R (R Z1900 u69 69) u97 97),Z2910⟩,⟨⟨Z468,Z4034,Z468,Z468⟩,(R u57 Z1235 57),(R u121 Z2100 121),Z3373⟩,⟨(R u70 Z667 70),(R Z1453 u61 61),(R u48 Z2384 48),Z3579⟩,⟨Z872,(R u96 Z1628 96),Z2712,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u115 Z937 115),(R u50 Z1705 50),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u71 Z312 71),Z3970,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,Z1958,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z528,Z4068,Z528,Z528⟩,Z1301,(R (R u43 Z2192 43) u44 44),Z3425⟩,⟨(R u71 Z714 71),(R u62 Z1499 62),(R u48 Z2439 48),Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3898,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z980,(R (R Z1823 u44 44) u52 52),(R u115 Z2837 115)⟩,⟨⟨(R u1 Z383 1),Z3988,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1153 71),(R u71 Z1999 71),Z3257⟩,⟨⟨(R Z577 u92 92),Z4110,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1362,(R Z2300 u61 61),Z3481⟩,⟨(R u96 Z771 96),Z1550,(R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58),Z3721⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3916,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1025 u5 5),Z1849,(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨Z433,Z4016,Z433,Z433⟩,(R u96 Z1204 96),Z2040,Z3321⟩,⟨⟨Z625,Z4166,Z625,Z625⟩,Z1395,(R u62 (R u48 Z2332 48) 62),Z3547⟩,⟨(R u65 Z835 65),Z1575,(R (R u115 Z2646 115) u123 123),Z3780⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3943,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1060 6),(R u6 Z1912 6),(R u57 Z2928 57)⟩,⟨⟨(R u43 Z478 43),Z4043,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u121 Z1252 121),Z2150,Z3380⟩,⟨(R u70 Z676 70),Z1460,(R u48 (R u43 Z2388 43) 48),Z3591⟩,⟨(R Z894 u114 114),(R u96 (R Z1635 u92 92) 96),(R (R Z2725 u54 54) u61 61),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,Z951,(R (R Z1743 u97 97) u114 114),Z2810⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3974,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1120 7),(R u7 Z1968 7),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z535,Z4076,Z535,Z535⟩,(R (R Z1318 u92 92) u122 122),(R (R u43 Z2196 43) u59 59),Z3434⟩,⟨(R u71 Z723 71),(R u96 Z1509 96),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3902,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z990,Z1828,Z2841⟩,⟨⟨(R u65 Z402 65),(R Z3994 u42 42),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1163,(R u71 Z2004 71),(R Z3261 u125 125)⟩,⟨⟨Z586,(R Z4119 u42 42),Z586,Z586⟩,(R (R Z1372 u92 92) u123 123),Z2309,Z3500⟩,⟨(R u1 Z795 1),(R u96 Z1561 96),(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3737⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3922,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1035,Z1860,(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨Z450,(R Z4021 u42 42),Z450,Z450⟩,(R u57 Z1220 57),(R Z2061 u112 112),Z3331⟩,⟨(R u6 Z635 6),Z1431,(R u62 (R u48 Z2343 48) 62),Z3566⟩,⟨Z847,Z1586,(R u115 Z2681 115),Z3805⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3947,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1074 6),(R u6 Z1923 6),(R u121 Z2944 121)⟩,⟨⟨(R u43 Z490 43),Z4048,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u121 Z1260 121),Z2158,Z3386⟩,⟨Z686,Z1471,(R u43 Z2394 43),Z3602⟩,⟨Z898,(R u96 (R Z1639 u92 92) 96),Z2739,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3882,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z963,(R u43 Z1751 43),Z2821⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3980,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1130 7),(R u7 Z1976 7),Z3211⟩,⟨⟨(R Z551 u44 44),Z4085,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1322,Z2269,Z3441⟩,⟨(R u71 Z730 71),(R u96 Z1518 96),Z2488,Z3661⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,(R Z1001 u92 92),Z1833,Z2846⟩,⟨⟨(R u65 Z409 65),Z4006,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1187 u32 32),Z2017,(R u96 Z3297 96)⟩,⟨⟨(R Z601 u5 5),Z4136,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1378,Z2320,Z3510⟩,⟨Z814,(R u96 Z1565 96),(R u115 Z2630 115),Z3759⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3932,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1043,(R Z1875 u5 5),Z2906⟩,⟨⟨Z459,Z4029,Z459,Z459⟩,(R u57 Z1229 57),(R u57 (R u43 Z2078 43) 57),Z3341⟩,⟨(R u6 Z650 6),Z1442,(R (R Z2379 u112 112) u126 126),Z3574⟩,⟨(R u50 Z858 50),(R u96 Z1621 96),Z2692,Z3823⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3952,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1093 70),(R u70 Z1941 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z503,Z4054,Z503,Z503⟩,Z1274,(R Z2166 u122 122),Z3405⟩,⟨(R u7 Z695 7),(R Z1479 u125 125),(R u43 Z2401 43),Z3613⟩,⟨(R Z921 u51 51),(R u1 Z1650 1),(R Z2750 u125 125),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,Z929,Z1693,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u71 Z309 71),Z3961,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1102 70),(R u70 Z1950 70),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z525 u107 107),Z4063,(R Z525 u107 107),(R Z525 u107 107)⟩,(R Z1293 u58 58),(R u43 Z2185 43),Z3417⟩,⟨(R u7 Z704 7),(R u62 Z1488 62),(R (R Z2431 u107 107) u112 112),Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3895,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z976 u52 52),Z1800,Z2834⟩,⟨⟨(R u1 Z370 1),Z3985,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1148 71),(R u71 Z1993 71),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z571,Z4104,Z571,Z571⟩,(R Z1346 u59 59),Z2276,Z3470⟩,⟨(R u48 Z752 48),Z1546,(R u121 (R u115 Z2525 115) 121),Z3716⟩⟩,⟨⟨⟨Z188,Z3911,Z188,Z188⟩,Z1017,Z1846,Z2859⟩,⟨⟨Z422,Z4013,Z422,Z422⟩,(R u96 Z1198 96),(R u48 Z2028 48),Z3318⟩,⟨⟨Z618,Z4161,Z618,Z618⟩,Z1389,(R Z2328 u125 125),Z3524⟩,⟨(R u65 Z830 65),Z1571,(R u115 Z2643 115),Z3775⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3940,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1055 u69 69),(R (R Z1901 u69 69) u97 97),Z2911⟩,⟨⟨Z469,Z4036,Z469,Z469⟩,(R u121 Z1246 121),(R u121 Z2109 121),Z3375⟩,⟨(R u70 Z668 70),(R Z1454 u61 61),(R u48 Z2385 48),Z3581⟩,⟨Z873,(R u96 Z1629 96),(R (R Z2721 u54 54) u61 61),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u115 Z939 115),(R Z1715 u42 42),Z2806⟩,⟨⟨(R u71 Z313 71),Z3971,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),(R u7 Z1962 7),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z529,Z4072,Z529,Z529⟩,Z1312,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3428⟩,⟨(R u71 Z717 71),(R u62 Z1500 62),(R u48 Z2444 48),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3899,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z981,(R (R Z1824 u44 44) u52 52),(R u115 Z2838 115)⟩,⟨⟨Z391,Z3991,Z391,Z391⟩,(R u71 Z1155 71),(R u71 Z2000 71),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z578 u92 92),Z4112,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1365,(R Z2302 u61 61),Z3483⟩,⟨(R u96 Z777 96),Z1552,(R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58),Z3722⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3917 u42 42),(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1027 u5 5),Z1850,(R (R Z2882 u52 52) u54 54)⟩,⟨⟨(R Z443 u42 42),Z4017,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u96 Z1207 96),Z2043,Z3323⟩,⟨(R Z627 u69 69),(R Z1400 u32 32),(R u48 Z2333 48),Z3550⟩,⟨(R u65 Z837 65),Z1576,(R u115 Z2678 115),Z3782⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3944,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1063 6),(R u6 Z1914 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z480,Z4044,Z480,Z480⟩,(R u121 Z1255 121),Z2152,Z3382⟩,⟨(R u70 Z677 70),Z1462,(R u48 (R u43 Z2389 43) 48),Z3593⟩,⟨(R Z895 u114 114),(R u96 (R Z1636 u92 92) 96),Z2729,Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3879,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z952,(R (R Z1744 u97 97) u114 114),Z2814⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3977,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1124 7),(R u7 Z1971 7),(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z539,Z4078,Z539,Z539⟩,(R (R Z1319 u92 92) u122 122),Z2263,Z3436⟩,⟨(R u71 Z726 71),(R u96 Z1510 96),(R (R u48 Z2459 48) u64 64),Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3903,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z998 u92 92),Z1829,(R u115 Z2843 115)⟩,⟨⟨(R u65 Z403 65),Z3997,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1170,Z2005,(R Z3262 u123 123)⟩,⟨⟨Z590,(R Z4120 u42 42),Z590,Z590⟩,(R (R Z1373 u92 92) u123 123),Z2311,Z3501⟩,⟨(R u1 Z798 1),(R u96 Z1562 96),(R u115 Z2621 115),Z3739⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3929,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1037,Z1866,Z2890⟩,⟨⟨Z451,Z4023,Z451,Z451⟩,(R u57 Z1223 57),(R Z2062 u112 112),Z3333⟩,⟨(R u6 Z644 6),Z1433,(R u62 (R u48 Z2345 48) 62),Z3568⟩,⟨(R u50 Z849 50),(R u96 Z1615 96),(R u115 Z2682 115),Z3806⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3948,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1086 70),(R u70 Z1935 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u43 Z493 43),Z4049,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u121 Z1261 121),Z2161,Z3388⟩,⟨(R u7 Z688 7),(R Z1476 u125 125),Z2396,Z3606⟩,⟨Z900,(R u1 Z1644 1),Z2745,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3883,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z972,(R Z1769 u51 51),(R Z2829 u51 51)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3981,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1139 71),(R u7 Z1977 7),Z3231⟩,⟨⟨(R Z552 u44 44),Z4086,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1328,(R (R Z2270 u107 107) u112 112),Z3443⟩,⟨(R u71 Z732 71),(R u96 Z1519 96),(R u57 (R u50 Z2493 50) 57),Z3663⟩⟩,⟨⟨⟨Z161,Z3907,Z161,Z161⟩,(R Z1002 u92 92),Z1834,Z2847⟩,⟨⟨(R u65 Z411 65),Z4007,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1189 u32 32),(R u48 Z2019 48),(R u96 Z3299 96)⟩,⟨⟨(R Z602 u5 5),Z4137,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1379,(R Z2323 u125 125),Z3512⟩,⟨(R u65 Z821 65),(R u96 Z1566 96),(R u115 Z2633 115),Z3760⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3933,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1045,Z1880,Z2907⟩,⟨⟨Z460,Z4031,Z460,Z460⟩,(R u57 Z1231 57),(R u57 (R u43 Z2080 43) 57),Z3351⟩,⟨(R u6 Z653 6),(R Z1450 u61 61),(R (R Z2381 u112 112) u126 126),Z3575⟩,⟨(R u50 Z860 50),(R u96 Z1622 96),Z2693,Z3824⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3955,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1095 70),(R u70 Z1944 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z506,Z4058,Z506,Z506⟩,Z1280,(R Z2167 u122 122),Z3410⟩,⟨(R u7 Z697 7),(R Z1480 u125 125),Z2422,Z3620⟩,⟨(R Z924 u51 51),(R u1 Z1653 1),(R Z2751 u125 125),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u115 Z931 115),(R u50 Z1696 50),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u71 Z310 71),Z3962,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1103 70),(R u70 Z1951 70),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z526 u107 107),Z4065,(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1294 u58 58),(R u43 Z2188 43),Z3422⟩,⟨(R u7 Z706 7),(R u62 Z1490 62),(R (R Z2433 u107 107) u112 112),Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3896,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z977 u52 52),Z1803,Z2835⟩,⟨⟨(R u1 Z377 1),Z3986,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1150 71),(R u71 Z1994 71),Z3245⟩,⟨⟨(R Z574 u92 92),Z4108,(R Z574 u92 92),(R Z574 u92 92)⟩,(R Z1347 u59 59),(R Z2297 u61 61),Z3472⟩,⟨(R Z760 u32 32),Z1547,(R u121 (R u115 Z2529 115) 121),Z3718⟩⟩,⟨⟨⟨Z189,Z3912,Z189,Z189⟩,Z1019,Z1847,Z2869⟩,⟨⟨Z424,Z4014,Z424,Z424⟩,(R u96 Z1200 96),Z2034,Z3319⟩,⟨⟨Z619,Z4162,Z619,Z619⟩,Z1390,Z2329,Z3545⟩,⟨(R u65 Z832 65),Z1572,(R (R u115 Z2644 115) u123 123),Z3776⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3941,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1056 u69 69),Z1905,(R u57 Z2926 57)⟩,⟨⟨Z472,(R Z4037 u42 42),Z472,Z472⟩,(R u121 Z1249 121),(R (R Z2112 u97 97) u107 107),Z3376⟩,⟨(R u70 Z670 70),Z1457,(R u48 Z2386 48),Z3582⟩,⟨Z876,(R u96 Z1633 96),(R (R Z2722 u54 54) u61 61),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u115 Z942 115),Z1730,Z2808⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3972,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1116 7),(R u7 Z1965 7),(R (R u62 (R (R (R Z3179 u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z532,Z4073,Z532,Z532⟩,(R Z1316 u92 92),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3432⟩,⟨(R u71 Z720 71),(R Z1502 u32 32),(R u48 Z2450 48),Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3900,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z984,(R (R Z1825 u44 44) u52 52),(R u115 Z2839 115)⟩,⟨⟨(R u65 Z396 65),Z3992,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1156 71),(R u71 Z2002 71),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z579 u92 92),(R Z4114 u42 42),(R Z579 u92 92),(R Z579 u92 92)⟩,(R (R Z1370 u92 92) u123 123),Z2304,Z3491⟩,⟨(R Z787 u112 112),Z1553,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3733⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3918 u42 42),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1032,Z1851,(R (R Z2883 u54 54) u64 64)⟩,⟨⟨(R Z446 u42 42),Z4018,(R Z446 u42 42),(R Z446 u42 42)⟩,Z1212,Z2049,Z3327⟩,⟨(R Z628 u69 69),Z1428,(R u62 Z2337 62),Z3563⟩,⟨Z840,Z1578,(R u115 Z2679 115),Z3801⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3945,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1069 6),(R u6 Z1918 6),(R u121 Z2942 121)⟩,⟨⟨(R u43 Z481 43),Z4045,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u121 Z1257 121),Z2154,Z3384⟩,⟨(R u70 Z679 70),Z1466,(R u48 Z2390 48),Z3596⟩,⟨(R Z896 u114 114),(R u96 Z1637 96),Z2730,Z3835⟩⟩⟩,⟨⟨⟨⟨Z35,Z3880,Z35,Z35⟩,Z954,Z1746,Z2815⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3978,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1127 7),(R u7 Z1973 7),(R u62 (R (R (R Z3183 u54 54) u58 58) u61 61) 62)⟩,⟨⟨(R Z549 u44 44),(R Z4079 u42 42),(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1320 u122 122),Z2264,Z3437⟩,⟨(R u71 Z727 71),Z1512,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3904,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z999 u92 92),Z1830,(R u115 Z2844 115)⟩,⟨⟨(R u65 Z405 65),Z3998,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1176,Z2011,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z596,(R Z4122 u42 42),Z596,Z596⟩,(R Z1374 u123 123),Z2315,Z3508⟩,⟨(R u1 Z802 1),(R u96 Z1563 96),(R u115 Z2624 115),Z3756⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3930,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1039,Z1869,Z2896⟩,⟨⟨Z454,Z4027,Z454,Z454⟩,(R u57 Z1225 57),Z2064,Z3335⟩,⟨(R u6 Z647 6),Z1436,Z2360,Z3569⟩,⟨(R u50 Z854 50),(R u96 Z1616 96),(R u115 Z2683 115),Z3818⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3950,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1089 70),(R u70 Z1938 70),Z3052⟩,⟨⟨Z495,Z4051,Z495,Z495⟩,Z1263,(R Z2164 u122 122),Z3390⟩,⟨(R u7 Z691 7),(R Z1477 u125 125),Z2398,Z3610⟩,⟨Z903,(R u1 Z1647 1),(R Z2747 u125 125),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3884,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z973 u52 52),(R u115 Z1778 115),(R Z2831 u51 51)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3982,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1142 71),(R u7 Z1978 7),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z553 u44 44),Z4087,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1334,(R (R Z2271 u107 107) u112 112),Z3446⟩,⟨Z735,(R Z1532 u126 126),(R u57 (R u50 Z2496 50) 57),Z3670⟩⟩,⟨⟨⟨Z163,Z3908,Z163,Z163⟩,(R Z1003 u92 92),Z1836,(R u115 Z2849 115)⟩,⟨⟨(R u65 Z412 65),Z4008,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1190,(R u48 Z2022 48),(R u96 Z3308 96)⟩,⟨⟨(R Z604 u5 5),Z4139,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1383,(R Z2325 u125 125),Z3514⟩,⟨(R u65 Z824 65),(R u96 Z1567 96),(R u115 Z2639 115),Z3761⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3934,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1048,Z1886,Z2908⟩,⟨⟨Z463,Z4032,Z463,Z463⟩,(R u57 Z1232 57),(R u57 Z2083 57),Z3353⟩,⟨(R u70 Z661 70),(R Z1451 u61 61),Z2382,Z3577⟩,⟨(R u50 Z863 50),(R u96 Z1623 96),(R Z2699 u114 114),Z3825⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3956,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1097 70),(R u70 Z1946 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z512,Z4059,Z512,Z512⟩,Z1286,(R Z2168 u122 122),Z3412⟩,⟨(R u7 Z700 7),Z1481,Z2424,Z3632⟩,⟨Z925,(R u1 Z1655 1),(R Z2752 u125 125),Z3862⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
